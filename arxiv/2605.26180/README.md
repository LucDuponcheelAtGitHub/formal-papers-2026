# Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yu Zhang, Jia-Yin Peng, and Bing-Zhao Li**, *Graph Fractional Fourier
Transform: A Unified and Efficient Sampling Theory* (`arXiv:2605.26180v1`).

## Formalization Notes

### Statement and Derivation Notes (`arXiv:2605.26180v1`)

Source: Yu Zhang, Jia-Yin Peng, and Bing-Zhao Li, *Graph Fractional Fourier Transform: A Unified
and Efficient Sampling Theory*, `arXiv:2605.26180v1` (`elsarticle-template.tex`).

All counterexamples and amended statements below are formalized under standard Lean axioms inside
`namespace Papers.arxiv_2605_26180`.

1. **Section 3.2, Definition 1 (`elsarticle-template.tex` lines 309–315) — strict inequality
   `< |\mathcal{F}|` versus `≤ |\mathcal{F}|`:**
   - *Source text*: Line 309 states that a graph fractional bandlimited signal satisfies
     $\hat{\bm{x}}_k = 0$ for all $k \ge |\mathcal{F}|$, whereas Definition 1 (line 314) defines a
     signal as bandwidth-limited if the number of nonzero entries in its GFRFT spectrum
     $\hat{\bm{x}}$ is strictly less than $|\mathcal{F}| < N$.
   - *Note & counterexample*: On the connected 4-cycle graph $C_4$ with $\mathcal{F} = \{0, 1\}$
     ($|\mathcal{F}| = 2 < 4$), the signal $\bm{x} = (1, 1, 0, 0)^{\top}$ has
     $\hat{\bm{x}} = (1, 1, 0, 0)^{\top}$, so it belongs to `IsFracBandlimited cycle4Gft F x` with
     spectral support cardinality $2 = |\mathcal{F}|$ and therefore violates strict
     `< |\mathcal{F}|` (`errata_def1_strict_lt_counterexample` in `SamplingErrata.lean`).
   - *Formalized alignment*: `Operators.lean` keeps `IsBandwidthLimited` faithful to Definition 1
     (`k < Fintype.card V ∧ Nat.card ... < k`) while proving
     `card_spectrum_support_le_of_isFracBandlimited` (`≤ F.card`) and
     `isBandwidthLimited_succ_of_isFracBandlimited` (`IsBandwidthLimited Fα (F.card + 1) x` when
     `F.card + 1 < Fintype.card V`).

2. **Section 3.3, Equation (16) `\eqref{Talpha}` (lines 376–380), lines 466–468, lines 497–499,
   and Appendix C line 1392 — column indexing, square-root sign, and projection typos:**
   - *Source text*: Lines 376–378 define $T^{\alpha}_{h,i}(n) = \sum_{\ell=0}^{N-1} h(\delta^{\alpha}_\ell)(F^{\alpha}_\ell)^{\mathrm{H}}(i)F^{\alpha}_\ell(n)$
     while describing $\bm{F}^{\alpha}_\ell$ as the $\ell$-th *column* of $\mathbf{F}^{\alpha}$
     (yielding $\mathbf{F}^{\alpha} h(\mathbf{\Delta}^{\alpha}) \mathbf{F}^{-\alpha}$), whereas Eq.
     (16) `\eqref{Talpha}` (line 380) sets $\mathbf{T}^{\alpha} := \mathbf{F}^{-\alpha} h(\mathbf{\Delta}^{\alpha}) \mathbf{F}^{\alpha}$.
     In addition, lines 466 and 468 write $((\mathbf{T}^{\alpha})^{-1/2}_{\mathcal{S}\mathcal{V}}(\mathbf{T}^{\alpha})^{1/2}_{\mathcal{S}\mathcal{V}})^{\dagger}$
     instead of $((\mathbf{T}^{\alpha})^{1/2}_{\mathcal{S}\mathcal{V}})^{\mathrm{H}}(\mathbf{T}^{\alpha})^{1/2}_{\mathcal{S}\mathcal{V}}$,
     lines 497–499 write $\mathbf{F}^{-\alpha}_{\mathcal{S}\mathcal{V}}\mathbf{F}^{\alpha}_{\mathcal{S}\mathcal{V}}$
     and $\mathbf{F}^{\alpha}_{\mathcal{S}\mathcal{F}}\mathbf{F}^{-\alpha}_{\mathcal{S}\mathcal{F}}$
     rather than transposing the outer factor to $(\cdot)_{\mathcal{V}\mathcal{S}}$ /
     $(\cdot)_{\mathcal{F}\mathcal{S}}$, and Appendix C line 1392 writes
     $\mathbf{F}^{-\alpha}_{\mathcal{V}\mathcal{F}}(\mathbf{F}^{-\alpha}_{\mathcal{S}\mathcal{F}})^{\dagger}\bm{x}_{\mathcal{S}} = \mathbf{D}_{\mathcal{S}}\mathbf{F}^{-\alpha}_{\mathcal{V}}\mathbf{\Sigma}_{\mathcal{F}}\mathbf{F}^{\alpha}_{\mathcal{V}}\bm{x}_{\mathcal{S}}$.
   - *Note & counterexamples*: On the connected complete graph $K_4$ with asymmetric unitary
     Laplacian eigenbasis `k4GftB` and $w = (4, 3, 2, 1)$, entry $(0, 1)$ of Eq. (16)
     $\mathbf{F}^{-\alpha}\mathrm{diag}(w)\mathbf{F}^{\alpha}$ is $12/49$ whereas the
     column-indexed $\mathbf{F}^{\alpha}\mathrm{diag}(w)\mathbf{F}^{-\alpha}$ is $-2/7$; on $C_4$
     with $\mathcal{F} = \{0\}$, $\mathcal{S} = \{0, 2\}$, and $\bm{x} = (1, 1, 1, 1)^{\top} \in \mathcal{B}^1_{\mathcal{F}}$,
     $(\mathbf{R}\bm{x}_{\mathcal{S}})_1 = 1$ whereas $(\mathbf{D}_{\mathcal{S}}\mathbf{B}^1_{\mathcal{F}}\bm{x}_{\mathcal{S}})_1 = 0$
     (`errata_eq_talpha_column_vs_row_and_appC_counterexample` in `SamplingErrata.lean`).
   - *Formalized repair*: `Operators.lean` adopts the primary matrix identity Eq. (16)
     `\eqref{Talpha}` (`fracLocalizationMatrix`), and `LocalizationError.lean` uses
     `Cᴴ * C` in `locErrorCov_eq_sqrt_mul_gram_pinv` / `l2_opNorm_locErrorCov_le` and proves
     `locReconFull_eq_mpReconMatrix` directly without equating $\mathbf{R}\bm{x}_{\mathcal{S}}$
     to $\mathbf{D}_{\mathcal{S}}\mathbf{B}^{\alpha}\bm{x}_{\mathcal{S}}$.

3. **Theorem 3 (`\label{thm3}`, Eq. (17) `\eqref{xR=TTxS}`, lines 384–397), Eq. (18) (line 400),
   and Appendix C (Eqs. (39)–(40) `\eqref{xR}`, `\eqref{approximation}`, lines 1338–1394) —
   spectral support hypothesis on the localization kernel:**
   - *Source statement*: Theorem 3 asserts exact reconstruction
     $\bm{x}_{\mathcal{R}} = \mathbf{T}^{\alpha}_{\mathcal{V}\mathcal{S}}(\mathbf{T}^{\alpha}_{\mathcal{S}})^{\dagger}\bm{x}_{\mathcal{S}} = \bm{x}$
     for any $\bm{x} \in \mathcal{B}^{\alpha}$ with $|\mathcal{S}| \ge |\mathcal{F}|$ when
     $\mathcal{S}$ permits perfect recovery, where $\mathbf{T}^{\alpha} = \mathbf{F}^{-\alpha}h(\boldsymbol{\Delta}^{\alpha})\mathbf{F}^{\alpha}$
     is Hermitian. Appendix C divides by $\rho = \min_{0 \le i \le |\mathcal{F}|-1}[h(\boldsymbol{\Delta}^{\alpha})]_{ii}$
     (line 1369) and treats out-of-band responses ($i \ge |\mathcal{F}|$) as negligible via an
     approximation $\approx$ in Eq. (40) `\eqref{approximation}` (line 1381).
   - *Note & counterexample*: When $h$ has nonzero out-of-band weights, Eq. (17) `\eqref{xR=TTxS}`
     is only an approximation (as noted in Eq. (18) at lines 400–405) rather than an exact identity.
     On the connected 4-cycle graph $C_4$ with Laplacian GFT ($\alpha = 1$), $\mathcal{F} = \{0\}$,
     recoverable set $\mathcal{S} = \{0, 2\}$ ($|\mathcal{S}| = 2 \ge |\mathcal{F}| = 1$),
     strictly positive rational low-pass Laplacian filter $h(\delta) = (1 + \delta)^{-1}$, and
     nonzero bandlimited signal $\bm{x} = (1, 1, 1, 1)^{\top} \in \mathcal{B}^1_{\mathcal{F}}$,
     the reconstructed vector satisfies $x_{\mathcal{R}}(1) = 2/3 \ne 1 = x(1)$
     (`errata_thm3_out_of_band_counterexample` in `WitnessesAndErrata.lean`).
   - *Formalized repair*: Under `∀ i ∈ F, 0 < w i` and `∀ i ∉ F, w i = 0` (including the indicator
     kernel $h(\boldsymbol{\Delta}^{\alpha}) = \boldsymbol{\Sigma}_{\mathcal{F}}$ used throughout
     Section 4), $\mathbf{T}^{\alpha}_{\mathcal{V}\mathcal{S}}(\mathbf{T}^{\alpha}_{\mathcal{S}})^{\dagger}$
     coincides identically with $\mathbf{F}^{-\alpha}_{\mathcal{V}\mathcal{F}}(\mathbf{F}^{-\alpha}_{\mathcal{S}\mathcal{F}})^{\dagger}$
     and reconstructs every $\bm{x} \in \mathcal{B}^{\alpha}_{\mathcal{F}}$ without error
     (`locReconMatrix_eq_submatrixSlice_pinv` and `thm3_localization_reconstruct_eq` in
     `LocalizationError.lean`).

4. **Section 3.3, Equation (22) `\eqref{maxtrace}` (`elsarticle-template.tex` lines 488–492) —
   spectral norm versus Frobenius trace objective:**
   - *Source equation*: Lines 489–492 write
     $\argmax_{\mathcal{S}\subseteq\mathcal{V}}\|(\mathbf{T}^{\alpha})^{1/2}_{\mathcal{S}\mathcal{V}}\|_2 = \argmax_{\mathcal{S}\subseteq\mathcal{V}}\sqrt{\mathrm{tr}[\mathbf{T}^{\alpha}_{\mathcal{S}}]}$.
   - *Note & counterexample*: Here $\sqrt{\mathrm{tr}[\mathbf{T}^{\alpha}_{\mathcal{S}}]} = \|(\mathbf{T}^{\alpha})^{1/2}_{\mathcal{S}\mathcal{V}}\|_F$
     is the Frobenius norm rather than the spectral norm $\|(\mathbf{T}^{\alpha})^{1/2}_{\mathcal{S}\mathcal{V}}\|_2$.
     On the connected complete graph $K_4$ with a rational unitary Laplacian eigenbasis and
     indicator localization operator on $|\mathcal{F}| = 2$, 2-vertex subsets $\mathcal{S}_1 = \{0, 1\}$
     and $\mathcal{S}_2 = \{1, 3\}$ satisfy $\sqrt{\mathrm{tr}[\mathbf{T}^{\alpha}_{\mathcal{S}_2}]} < \sqrt{\mathrm{tr}[\mathbf{T}^{\alpha}_{\mathcal{S}_1}]}$
     while $\|(\mathbf{T}^{\alpha})^{1/2}_{\mathcal{S}_1\mathcal{V}}\|_2 < \|(\mathbf{T}^{\alpha})^{1/2}_{\mathcal{S}_2\mathcal{V}}\|_2$
     (`errata_eq_maxtrace_spectral_vs_trace_counterexample` in `WitnessesAndErrata.lean`).
   - *Formalized repair*: `LocalizationError.lean` proves the universal upper bound
     $\|(\mathbf{T}^{\alpha})^{1/2}_{\mathcal{S}\mathcal{V}}\|_2 \le \sqrt{\mathrm{tr}[\mathbf{T}^{\alpha}_{\mathcal{S}}]}$
     (`l2_opNorm_locSqrtRowSlice_le_sqrt_trace`) alongside the exact Frobenius-norm identity
     $\|(\mathbf{T}^{\alpha})^{1/2}_{\mathcal{S}\mathcal{V}}\|_F^2 = \mathrm{tr}[\mathbf{T}^{\alpha}_{\mathcal{S}}]$
     (`trace_locSqrtRowSlice_mul_conjTranspose`).

5. **Section 3.3, display lines 495–522 and Equation (23) `\eqref{det}` (`elsarticle-template.tex`
   lines 494–525) — full-ambient determinant versus spectral-subspace determinant:**
   - *Source derivation*: Lines 496–525 factor the $N \times N$ error covariance $\mathbf{E}$
     through rectangular $|\mathcal{F}|$-dimensional blocks and equate $\argmin_{\mathcal{S}}\det[\mathbf{E}]$
     with $\argmin_{\mathcal{S}}\det[(\mathbf{T}^{\alpha}_{\mathcal{S}})^{-1}]$.
   - *Note & counterexample*: For every proper sampling set $|\mathcal{S}| < N$, $\mathbf{E} \in \mathbb{C}^{N \times N}$
     has rank at most $|\mathcal{S}| < N$, so $\det[\mathbf{E}] = 0$ identically
     (`det_locErrorCov_eq_zero_of_card_lt` in `LocalizationError.lean`), whereas on $K_4$ with
     $|\mathcal{F}| = |\mathcal{S}| = 2 < 4$ recoverable subsets $\mathcal{S}_1 = \{0, 1\}$ and
     $\mathcal{S}_2 = \{1, 3\}$ have distinct positive values
     $0 < \det[(\mathbf{T}^{\alpha}_{\mathcal{S}_1})^{-1}] < \det[(\mathbf{T}^{\alpha}_{\mathcal{S}_2})^{-1}]$
     (`errata_eq_det_full_cov_zero_counterexample` in `WitnessesAndErrata.lean`).
   - *Formalized repair*: Restricting $\mathbf{E}$ to the $|\mathcal{F}| \times |\mathcal{F}|$
     in-band covariance $\mathbf{E}_{\mathcal{F}} = (\mathbf{F}^{-\alpha}_{\mathcal{V}\mathcal{F}})^{\mathrm{H}}\mathbf{E}\mathbf{F}^{-\alpha}_{\mathcal{V}\mathcal{F}}$
     for $|\mathcal{S}| = |\mathcal{F}|$ yields the exact identity
     $\det[\mathbf{E}_{\mathcal{F}}] = (\prod_{i \in \mathcal{F}} w_i)\det[(\mathbf{T}^{\alpha}_{\mathcal{S}})^{-1}]$
     (`det_bandErrorCov_eq` and `re_det_bandErrorCov_eq` in `LocalizationError.lean`).

6. **Section 4.1 (`MaxCut`), Equation (26) `\eqref{y0}` (`elsarticle-template.tex` lines 606,
   614–624) and Table 1 Row 1 (line 971) — greedy rule notation and boundary singularities:**
   - *Source text*: Line 606 selects the vertex maximizing $|\phi^\ast_k(i)|^2$ (maximal energy of
     the worst-case ambiguity mode on $\mathcal{S}_m^c$), Eq. (26) `\eqref{y0}` (line 615) writes
     $y^{\mathrm{opt}} = \argmax_{y \in \mathcal{S}_m^c}\lambda_{\min}((\mathbf{L}^{\alpha})^{2k}_{\mathcal{S}_m^c})(y)$
     (evaluating the scalar $\lambda_{\min}$ at $y$ without inserting $y$ into $\mathcal{S}_m$),
     and lines 622–623 / Table 1 Row 1 (line 971) equate $\argmax_{\mathcal{S}}\lambda_{\min}((\mathbf{T}^{\alpha})^{2k}_{\mathcal{S}^c})$
     with $\argmin_{\mathcal{S}}\|((\mathbf{T}^{\alpha})^{2k}_{\mathcal{S}^c})^{-1}\|_2$.
   - *Note & counterexample*: For the unnormalized Laplacian ($\delta_0 = 0$) on connected $C_4$ with
     $k = 1$, at $\mathcal{S} = \emptyset$ the constant vector $\bm{1}$ lies in the kernel of
     $(\mathbf{L}^1)^2$, so `cutoffSubmatrix` is singular (`¬ IsUnit`) with `cutoffMinEig = 0`
     and `cutoffFreq = 0`; at $\mathcal{S} = \mathcal{V}$ the complement $\mathcal{S}^c$ is empty
     (`cutoffMinEig = 0`); while on $\mathcal{S} = \{0, 2\}$ `cutoffSubmatrix` is positive definite
     with `0 < cutoffFreq` (`errata_maxcut_boundary_and_greedy_counterexample` in
     `SamplingErrata.lean`).
   - *Formalized repair*: `CutoffAndErrorCriteria.lean` and `UnifiedAlgorithm.lean` formalize both
     the line-606 ambiguity-energy rule (`maxCutEnergyScore`, `maxCutEnergyGreedySample`) and the
     lookahead $\mathcal{S}_m \cup \{y\}$ criterion (`maxCutFreqGreedySample`), restricting the
     E-optimal inverse-norm equivalence `maxCut_greedy_le_iff_inv_l2_opNorm_le` and
     `maxCutFreqGreedyStep_eq_localized` to steps where each lookahead submatrix is positive
     definite with nonempty complement.

7. **Section 4.2 (`MaxSigMin`), Equation (28) `\eqref{y1}` (`elsarticle-template.tex` lines 673–678)
   and line 689 — maximization direction and ambient `N × N` smallest singular value:**
   - *Source text*: Equation (27) `\eqref{S1}` defines `MaxSigMin` via
     $\argmax_{\mathcal{S}}\sigma_{\min}(\mathbf{F}^{-\alpha}_{\mathcal{S}\mathcal{F}})$, whereas
     the greedy update rule Eq. (28) `\eqref{y1}` writes $\argmin_{y \in \mathcal{S}_m^c}\sigma_{\min}(\mathbf{F}^{-\alpha}_{(\mathcal{S}_m \cup y)\mathcal{F}})$
     and line 689 equates $\sigma_{\min}(\mathbf{F}^{-\alpha}_{\mathcal{S}\mathcal{F}})$ with
     the ambient $N \times N$ smallest singular value $\sigma_{\min}(\mathbf{F}^{-\alpha}\boldsymbol{\Sigma}\mathbf{F}^{\alpha}\mathbf{D})$.
   - *Note & counterexamples*: Minimizing $\sigma_{\min}$ maximizes $\|(\mathbf{F}^{-\alpha}_{\mathcal{S}\mathcal{F}})^{\dagger}\|_2 = \sigma_{\min}^{-1}$
     rather than minimizing it: on $K_4$ at $m = 0$ with $|\mathcal{F}| = 1$, `\argmin` selects a
     vertex with pseudoinverse norm $18$ whereas `\argmax` selects a vertex with pseudoinverse norm
     $6/5$ (`errata_eq_y1_argmin_vs_argmax_counterexample` in `WitnessesAndErrata.lean`). Moreover,
     whenever $|\mathcal{F}| < N$, $\mathbf{B}^{\alpha}_{\mathcal{F}}\mathbf{D}_{\mathcal{S}} \in \mathbb{C}^{N \times N}$
     has rank at most $|\mathcal{F}| < N$, so its smallest singular value vanishes identically: on
     connected $C_4$ with $\mathcal{F} = \{0, 1\}$ and recoverable $\mathcal{S} = \{0, 2\}$,
     `(B_F^α * D_S).minPosSingularValue = (F^{-α}_{SF}).minSingularValue > 0`, yet
     `(B_F^α * D_S).minSingularValue = 0` (`errata_maxsigmin_ambient_minSingularValue_zero` in
     `SamplingErrata.lean`).
   - *Formalized repair*: `CutoffAndErrorCriteria.lean` replaces the ambient smallest singular value
     with `minPosSingularValue` (`minPosSingularValue_spectralLimiting_mul_vertexLimiting_eq`) and
     uses $\argmax$ in `maxSigMin_greedy_le_iff_pinv_l2_opNorm_le` and `maxSigMinGreedySample`
     (`UnifiedAlgorithm.lean`).

8. **Section 4.2–4.3 (`MinTrac`, `MinPinv`, `MaxSig`, `MaxVol`), Equations (29)–(36)
   (`\eqref{SJ2}`–`\eqref{y5}`), Table 1 Rows 3–6, and Algorithm 1 (`elsarticle-template.tex`
   lines 704–976, 1055–1072) — factor order, squared singular values, and oversampled singularity:**
   - *Source equations*:
     - Equations (29)–(30) (`\eqref{SJ2}`, `\eqref{y2}`, lines 718–754) and Table 1 Row 3 (line 973)
       write $\mathbf{F}^{\alpha}_{\mathcal{S}\mathcal{F}}\mathbf{F}^{-\alpha}_{\mathcal{S}\mathcal{F}}$
       (incompatible when $|\mathcal{S}| \ne |\mathcal{F}|$) instead of
       $\mathbf{F}^{\alpha}_{\mathcal{F}\mathcal{S}}\mathbf{F}^{-\alpha}_{\mathcal{S}\mathcal{F}}$,
       and write $(\mathbf{T}^{\alpha}_{\mathcal{S}})^{-1}$ for general $|\mathcal{S}| \ge |\mathcal{F}|$.
     - Equations (31)–(34) (`\eqref{SJ3}`, `\eqref{y3}`, `\eqref{S3}`, `\eqref{SJ4}`, `\eqref{y4}`,
       `\eqref{S4}`, lines 798–911) and Table 1 Rows 4–5 expand Frobenius norms as unsquared sums
       $\sum_{i=1}^{|\mathcal{F}|}\sigma_i^{-1}$ and $\sum_{i=1}^{|\mathcal{F}|}\sigma_i$, and write
       $\mathrm{tr}[(\mathbf{T}^{\alpha}_{\mathcal{S}})^{-1}]$ in the regime $|\mathcal{F}| \le |\mathcal{S}|$.
     - Equation (35) `\eqref{SJ5}` (lines 922–923) writes $\mathbf{F}^{-\alpha}_{\mathcal{S}\mathcal{F}}\mathbf{F}^{\alpha}_{\mathcal{S}\mathcal{F}}$
       instead of $\mathbf{F}^{-\alpha}_{\mathcal{S}\mathcal{F}}\mathbf{F}^{\alpha}_{\mathcal{F}\mathcal{S}}$,
       and Eq. `\eqref{S5}` / Table 1 Row 6 (lines 952–954, 976) maximize $\det[\mathbf{T}^{\alpha}_{\mathcal{S}}]$
       and compare with D-optimality without restricting to $|\mathcal{S}| = |\mathcal{F}|$.
     - Algorithm 1 initializes $\mathcal{S} \leftarrow \emptyset$, so at early iterations
       $m + 1 < |\mathcal{F}|$ the Gram matrices for `MinTrac`/`MinPinv`/`MaxSigMin` are singular
       and at oversampled iterations $m + 1 > |\mathcal{F}|$ both `not_isUnit` and $\det[\mathbf{T}^{\alpha}_{\mathcal{S}}] = 0$ hold.
   - *Note & counterexamples*: Squared Frobenius norms equal sums of *squared* singular values
     ($\sum \sigma_i^{-2}$ and $\sum \sigma_i^2$), and when $|\mathcal{S}| > |\mathcal{F}|$ the
     $|\mathcal{S}| \times |\mathcal{S}|$ submatrix $\mathbf{T}^{\alpha}_{\mathcal{S}}$ has rank at
     most $|\mathcal{F}| < |\mathcal{S}|$. On $K_4$ with $|\mathcal{F}| = 2$, recoverable 2-vertex
     subsets reverse order between $\sum \sigma_i^{-1}$ and
     $\|(\boldsymbol{\Sigma}_{\mathcal{F}}\mathbf{F}^{\alpha}\mathbf{D}_{\mathcal{S}})^{\dagger}\|_F$,
     and between $\sum \sigma_i$ and $\|\boldsymbol{\Sigma}_{\mathcal{F}}\mathbf{F}^{\alpha}\mathbf{D}_{\mathcal{S}}\|_F$,
     while on $C_4$ with $|\mathcal{F}| = 2 < 3 = |\mathcal{S}|$, $\mathbf{T}^{\alpha}_{\mathcal{S}}$
     is non-invertible (`errata_sec4_3_unsquared_singularValues_and_oversampled_pinv` in
     `WitnessesAndErrata.lean`) with determinant zero (`errata_maxvol_oversampled_det_zero` in
     `SamplingErrata.lean`).
   - *Formalized repair*: `CutoffAndErrorCriteria.lean`, `LocalizedBasisCriteria.lean`, and
     `UnifiedAlgorithm.lean` transpose the outer rectangular factor to $\mathbf{F}^{\alpha}_{\mathcal{F}\mathcal{S}}$,
     use squared singular-value sums (`minPinv_frobNorm_sq_chain`, `maxSig_frobNorm_sq_chain`), use
     $(\mathbf{T}^{\alpha}_{\mathcal{S}})^{\dagger}$ for all recoverable $|\mathcal{S}| \ge |\mathcal{F}|$,
     and use $(\mathbf{T}^{\alpha}_{\mathcal{S}})^{-1}$ / D-optimal determinant equivalences strictly
     when $|\mathcal{S}| = |\mathcal{F}|$ (`minTrac_greedy_le_iff_inv_trace_le`,
     `maxVol_greedy_le_iff`, `maxVolGreedyStep_eq_dOpt`).

9. **Section 5.1 (`MaxCov`), Equations (37)–(38) `\eqref{yopt}` and line 1039 (`elsarticle-template.tex`
   lines 991–1012, 1039) — set-dependent threshold `\epsilon(\mathcal{S})`, non-submodularity, and
   positive-part marginal gap:**
   - *Source text*: Line 1000 sets $\epsilon = \frac{1}{N}\sum_{i \in \mathcal{V}}\sum_{j \in \mathcal{S}}|T^{\alpha}_{h,j}(i)|$
     (`maxCovParam T S`), line 1039 asserts that this sampling strategy exhibits submodular behavior
     with diminishing marginal gains as $\mathcal{S}$ grows, and Eq. (38) `\eqref{yopt}` takes the
     positive part $(\cdot)_+$ of the residual weight vector whereas Eq. (37) omits $(\cdot)_+$.
   - *Note & counterexamples*: Substituting the dynamic formula `maxCovParam T S` on connected $C_4$
     with $\mathbf{T} = \mathbf{T}^{\alpha}(1) = \mathbf{I}_4$ gives `maxCovParam T ∅ = 0`, so
     `maxCovGain T (maxCovParam T ∅) ∅ y = 0` vanishes identically for all $y \in \mathcal{V}$ at
     iteration $0$. Moreover, `maxCovDynamicObjective T S = (S.card)^2 / 4` fails
     `TauCeti.IsSubmodular` on $\{0, 1\}, \{1, 2\}$ ($1 + 1 < 9/4 + 1/4 = 5/2$) and exhibits strictly
     increasing marginal gains ($1/4 < 3/4$). Separately, for $\mathbf{T}_1 = \mathbf{B}^1_{\{0, 1\}}$
     and fixed $\epsilon = 1/4$, the unclipped marginal gain in Eq. (37) is $-3/4 < 0 =$ clipped
     `maxCovGain` in Eq. (38) (`errata_maxcov_dynamic_param_counterexample` in `SamplingErrata.lean`).
   - *Formalized repair*: `FastSampling.lean` separates the fixed-threshold objective
     `maxCovObjective T ε` — proving `TauCeti.IsSubmodular` (`isSubmodular_maxCovObjective`,
     `isSubmodular_maxCovObjective_of_ref` for any reference set $S_0$), diminishing unclipped and
     clipped marginal gains (`maxCovObjective_antitone_marginal`, `maxCovGain_antitone`), and the
     upper bound `maxCovObjective_insert_sub_le_maxCovGain` — from the dynamic objective
     `maxCovDynamicObjective`.

## Source & Attribution

- **Title**: *Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory*
- **Author(s)**: Yu Zhang, Jia-Yin Peng, Bing-Zhao Li
- **Copyright**: Copyright © 2026 Yu Zhang, Jia-Yin Peng, Bing-Zhao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.26180 (`arXiv:2605.26180v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, theorems, derivations, design-criterion equivalences, Table 2
operation-count bounds, and Algorithm 1 greedy instantiations in Sections 2–5 and Appendices A–C of
`arXiv:2605.26180v1` are formalized inside `namespace Papers.arxiv_2605_26180` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Unconditional multi-step trajectory
equivalences cover `MaxCut` (`cutoffFreq`/`cutoffMinEig`), `MaxSig`, `MaxVol` (determinant), and
fixed-`ε` `MaxCov`, while single-step (`greedySampleStep`) and arbitrary-start (`greedySampleFrom`)
equivalences formalize Strategies 1–4 and `MaxVol` D-optimality under lookahead invertibility and
perfect-recovery hypotheses (since Algorithm 1 starts from `∅`, where `S = ∅` or `|S| < |F|` can be
singular).

- **Formalized deductive content (Sections 2–5, Appendices A–C)**:
  - **Section 2**: Weighted undirected graphs (`SimpleGraph.WeightedGraph`), unnormalized graph
    Laplacians (`L = D^{deg} - W`), Hermitian shift spectral decomposition, unitary Graph Fourier
    Transform (`GFT`), unitary spectral diagonalization of `F = Uᴴ`, Graph Fractional Fourier
    Transform (`GFRFT`) with unitarity, inversion, and index additivity, vertex-limiting sampling,
    and spectral/vertex localization operators.
  - **Section 3.1–3.2 & Appendices A–B**: Simultaneous vertex and fractional spectral localization
    characterization (`Theorem 1`), rank obstruction for unconstrained signals, bandwidth-limited
    signals (`Definition 1`), necessary and sufficient condition for exact recovery of fractional
    bandlimited signals (`Theorem 2`), Neumann-series reconstruction, and Moore–Penrose
    submatrix reconstruction (`Eq. (14)`).
  - **Section 3.3 & Appendix C**: Exact fractional localization reconstruction (`Theorem 3`, with
    explicit in-band kernel positivity and out-of-band vanishing hypotheses matching Appendix C),
    positive-semidefinite square-root factorization, noisy reconstruction error and error
    covariance identities, and spectral, Frobenius, trace, and band-restricted determinant
    characterizations.
  - **Section 4 & Table 1**: Cutoff-frequency Rayleigh quotient, explicit worst-case ambiguity
    signal (`φ*_k`), and largest-energy vertex score (`MaxCut`), minimum positive and ambient
    singular value (`MaxSigMin`), error-covariance trace (`MinTrac`), Frobenius pseudoinverse
    (`MinPinv`), Frobenius singular-value energy (`MaxSig`), and parallelepiped volume (`MaxVol`),
    together with their equivalences to localized E-optimal, A-optimal, T-optimal, and D-optimal
    criteria.
  - **Section 5, Table 2 & Algorithm 1**: Localization coverage objective (`MaxCov`), `TauCeti.IsSubmodular`
    and diminishing clipped marginal gains for fixed threshold `ε`, dynamic `maxCovParam` analysis,
    sparse support bound in terms of nonzero entries of `T^α`, Algorithm 1 instantiations for all
    seven strategies (`MaxCut` through `MaxCov`), and Table 2 arithmetic/nonzero-entry operation
    counts.
- **Empirical boundary (Section 6)**: Section 6 reports numerical experiments and runtime/SNR plots
  on synthetic random sensor and Erdős–Rényi graphs, Rome vehicular traffic data, and radar
  sea-clutter measurements, without additional mathematical theorem statements.
- **Formalization notes**: Nine statement, equation, and threshold discrepancies encountered when
  formalizing Definition 1, Sections 3.3 and 4–5, and Appendix C are recorded with compiling
  connected simple-graph counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_26180/Defs.lean` | Section 2.1–2.2: `SimpleGraph.WeightedGraph` Laplacian decomposition, unitary GFT, unitary spectral diagonalization, and GFRFT calculus |
| `Papers/arxiv_2605_26180/Operators.lean` | Section 2.3–2.4, 3.1–3.3: subset inclusions, submatrix slices, vertex/spectral limiting projectors, bandlimited spaces, fractional shift, and localization operators |
| `Papers/arxiv_2605_26180/SamplingRecovery.lean` | Section 3.1–3.2 & Appendices A–B: Theorem 1, rank bound, Theorem 2, Neumann series, and Moore–Penrose reconstruction |
| `Papers/arxiv_2605_26180/LocalizationError.lean` | Section 3.3 & Appendix C: amended Theorem 3, square-root factorization, error covariance `E`, and norm/trace/determinant identities |
| `Papers/arxiv_2605_26180/CutoffAndErrorCriteria.lean` | Section 4.1–4.2 & Table 1 Rows 1–3: `MaxCut` Rayleigh quotient and ambiguity mode `φ*_k`, `MaxSigMin` (`minPosSingularValue` vs ambient), and `MinTrac` |
| `Papers/arxiv_2605_26180/LocalizedBasisCriteria.lean` | Section 4.3 & Table 1 Rows 4–6: localized-basis error bound, `MinPinv`, `MaxSig`, and `MaxVol` |
| `Papers/arxiv_2605_26180/FastSampling.lean` | Section 5.1–5.2: `MaxCov` `TauCeti.IsSubmodular` (fixed `ε`), dynamic `maxCovParam` objective, diminishing marginal gains, sparse support bound, and generic greedy selector |
| `Papers/arxiv_2605_26180/UnifiedAlgorithm.lean` | Section 5.2, Table 2 & Algorithm 1: concrete greedy instantiations for Strategies 1–7, trajectory/step equivalences, and Table 2 operation-count bounds |
| `Papers/arxiv_2605_26180/WitnessesAndErrata.lean` | Joint non-vacuity witnesses on the 4-cycle `C₄` and connected simple-graph counterexamples (`C₄`, `K₄`) for `## Formalization Notes` |
| `Papers/arxiv_2605_26180/SamplingErrata.lean` | Additional connected simple-graph counterexamples for Definition 1, Eq. (16) / Appendix C, `MaxCut`, `MaxSigMin`, `MaxVol`, and `MaxCov` |
| `Papers/arxiv_2605_26180.lean` | Root umbrella re-exporting all modules |
