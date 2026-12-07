# `arxiv-2603.23424`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oleg Alekseev, *"Spectral Structure of the Mixed Hessian of the Dispersionless Toda $\tau$-Function"*, `arXiv:2603.23424v2` (`math-ph` / `math.MP` / `nlin.SI`, submitted 2026-04-16, updated 2026-04-20).

All declarations live in `namespace Papers.arxiv_2603_23424` and are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Main Results

* **Theorem A (`Papers.arxiv_2603_23424.thm_A` in `SoftSpectrum.lean`):**
  For the $s$-fold symmetric one-harmonic map $f(w) = r w + a w^{1-s}$ ($s \ge 2$, $\zeta = a/r > 0$), each symmetry block $q \ge 1$ of the weighted Gram and Hessian operators $\widetilde G^{(q)}(\zeta), \widetilde H^{(q)}(\zeta)$ on $\ell^2(\mathbb{N}_0; \mathbb{C})$ decomposes as
  $$\widetilde G^{(q)}(\zeta) = L(\zeta)\,\widetilde{\bm d}^{(q)} \otimes \widetilde{\bm d}^{(q)*} + \widetilde C^{(q)}(\zeta), \qquad L(\zeta) = \log\!\left(\frac{1}{1 - \zeta^2 / \zeta_c^2}\right),$$
  where $\widetilde{\bm d}^{(q)} \neq 0$ and $\widetilde C^{(q)}(\zeta)$ converges in operator norm to a compact self-adjoint limit $R_*^{(q)}$ as $\zeta \uparrow \zeta_c = (s-1)^{s-1}/s^s$. Consequently, the leading eigenvalue diverges logarithmically as $\mu_1^{(q)}(\zeta) = \|\widetilde{\bm d}^{(q)}\|_{\ell^2}^2 L(\zeta) + \Lambda_{\mathrm{fin}}^{(q)} + o(1)$, its unit eigenvector aligns with $\widehat{\bm d}^{(q)}$, and each soft eigenvalue converges ($\mu_{n+2}^{(q)}(\zeta) \to \mu_{n+2,*}^{(q)} \ge 0$).
* **Theorem B (`Papers.arxiv_2603_23424.thm_B` in `MainResults.lean`):**
  For every $s \ge 2$ and $p \ge 1$, the generating function $\mathcal G_p(u) = \sum_{m \ge 0} R_{s,p}(m)^2 u^m$ extends uniquely as a single-valued holomorphic function `gpCont s p` on the slit plane $\mathbb{C} \setminus [\zeta_c^2, \infty)$, agrees with ${}_{2s}F_{2s-1}$ and its reduced form ${}_{q_p+1}F_{q_p}$ solving the Fuchsian hypergeometric ODE on $\mathbb{C} \setminus [1, \infty)$, and admits the resonant expansion
  $$\mathcal G_p(u) = A(u) + B(u)\Bigl(1 - \frac{u}{\zeta_c^2}\Bigr)^2 \log\!\left(1 - \frac{u}{\zeta_c^2}\right), \qquad B(\zeta_c^2) = -\frac{p^2}{4\pi}\frac{s^{2p-1}}{(s-1)^{2p+1}} < 0.$$
  Applying the squared Euler operator yields the continued scalar Gram weight $\sigma_p^{\mathrm{cont}}(u)$ (exhibiting logarithmic blow-up as $\zeta \uparrow \zeta_c$ and positive edge discontinuity density $\rho_p(\zeta_c^2) > 0$), a Cauchy–Stieltjes representation against `gpSignedMeasure s p` supported on $[0, \zeta_c^{-2}]$ with $O(|u|^{-p/s}(1 + \log|u|))$ decay at infinity, and for $1 \le p \le s$ a positive Borel probability measure via Stieltjes–Perron inversion together with a self-adjoint Jacobi operator `gpJacobiOp` realizing $\mathcal G_p(u) = \langle e_0, (I - u J_p)^{-1} e_0 \rangle$ and $\sigma(J_p) = [0, \zeta_c^{-2}]$.
* **Proposition C (`Papers.arxiv_2603_23424.prop_C` in `MainResults.lean`):**
  For all $s \ge 2$, $\zeta_c / \zeta_{\mathrm{univ}} = ((s-1)/s)^s < 1$, so $\zeta_c < \zeta_{\mathrm{univ}} = 1/(s-1)$. Hence the rank-one logarithmic instability of Theorem A occurs while $f(w)$ is still univalent on $\{|w| \ge 1\}$ with smooth boundary, and all lateral boundary limits of $\mathcal G_p$ (with first two derivatives), $\sigma_p^{\mathrm{cont}}$, and $\rho_p$ remain finite at the geometric threshold $u = \zeta_{\mathrm{univ}}^2$ (`prop_univ_regularity`). Joint non-vacuity is verified explicitly at $s = 2, q = 1, p = 1, \beta = 1$ in `prop_C_joint_witness_s2`.

## Formalization Notes

* **Confirmed Formalization notes:**
  Two source statements in `arXiv:2603.23424v2` fail as written and are formally disproved and amended without affecting any downstream theorem:
  1. Lemma A.3 (`appendices/app-raney-asymptotics.tex:135-146`) and the tail error bound in Lemma B.3 (`appendices/app-rankone.tex:185-234`): the claimed uniform $O(1/m)$ relative error bound on $p \le \theta m$ fails along $p = k, m = 2k$ at $s = 2$ (`raneyCoeff_uniform_expansion_erratum_counterexample`). The sharp uniform bound $O(p^2/m)$ (`raneyCoeff_uniform_expansion_repaired`) combined with a tail cutoff at $\max(2p_{j_2}, p_{j_2}^2)$ (`EntrywiseLogTail.lean`) rescues Lemma B.3 (`gtildeEntry_entrywise_log`).
  2. Definition 5.12 (eq. (5.10)) and Theorem 5.13 (eq. (5.11), `sections/regime-ii.tex:516-599, 631-632`): the literal prefactor $-\frac{1}{2\pi i}\,\mathrm{Disc}\,\sigma_p^{\mathrm{cont}}(u)$ together with the principal branch of `Complex.log` yields negative edge limit $+(2s^2/p)B(\zeta_c^2) < 0$ (`rho_edge_erratum_counterexample`, e.g., $-4/\pi$ at $s = 2, p = 1$). Under the standard resolvent sign `rhoDiscontinuity s p u = (1 / π) Im σ_p^{cont}(u + i0) = +(1 / (2πi)) Disc σ_p^{cont}(u)`, `thm_edge_density` holds with positive limit $-(2s^2/p)B(\zeta_c^2) > 0$, matching (5.11), the Stieltjes–Perron formula (Theorem 5.22), and Figure 3.
* **Figures:** The four PDF figures in `fig/` (`fig_eigenvalue_trajectories.pdf`, `fig_soft_spectrum.pdf`, `fig_soft_structure.pdf`, `fig_gp_rho.pdf`) are illustrative numerical plots; `fig_gp_rho.pdf` visually confirms the positive edge density sign convention formalized in `thm_edge_density`.

Source: Oleg Alekseev, *"Spectral Structure of the Mixed Hessian of the Dispersionless Toda $\tau$-Function"*, `arXiv:2603.23424v2` (`math-ph`).

Every source issue documented below has been verified by explicit Lean 4 counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and repaired sharply while proving all downstream results in the paper.

### 1. Uniform Raney Expansion Error Bound (Lemma A.3, Tail Error Bound in Lemma B.3)

* **Location:**
  * `appendices/app-raney-asymptotics.tex:135-146` (Lemma A.3), `arXiv:2603.23424v2`.
  * Downstream invocation in `appendices/app-rankone.tex:185-234` (tail error bound inside Lemma B.3), `arXiv:2603.23424v2`.
* **Literal claim:** Fix `s ≥ 2` and `0 < θ < 1`. There exists `C_{s,θ} > 0` such that for all integers `p ≥ 1` and `m ≥ 1` satisfying `p ≤ θ m`,
  $$R_{s,p}(m) = A_{s,p}\,\zeta_c^{-m}\,m^{-3/2}\bigl(1 + \varepsilon_{s,p}(m)\bigr), \qquad |\varepsilon_{s,p}(m)| \le \frac{C_{s,\theta}}{m}.$$
* **Why it does not hold as stated:** Setting `t := p / m`, the Stirling expansion of $\log R_{s,p}(m)$ contains the linear-in-$m$ convex rate term $-m\,\Phi_s(t)$, where $\Phi_s(0) = \Phi_s'(0) = 0$ and $\Phi_s''(0) = \frac{1}{s(s-1)} > 0$. Along any fixed positive ray $t = \theta > 0$ (e.g., `s = 2`, `θ = 1/2`, `p = k`, `m = 2k`), $\Phi_2(1/2) = \frac{1}{2}\log(3456/3125) > 0$, so the ratio $R_{2,k}(2k) / (A_{2,k}\,\zeta_c^{-2k}\,(2k)^{-3/2})$ decays exponentially like $(3125/3456)^k \to 0$ and $|\varepsilon_{2,k}(2k)| \to 1 \not\le C / (2k)$.
  * Disproved in `Papers.arxiv_2603_23424.raneyCoeff_uniform_expansion_erratum_counterexample` (`Papers/arxiv-2603.23424/RaneyAsymptotics.lean`).
* **Downstream impact and adjusted formulation:**
  1. The sharp uniform error bound across all `p ≥ 1` and `m ≥ 1` is $|\varepsilon_{s,p}(m)| \le C_s\,p^2 / m$ (`Papers.arxiv_2603_23424.raneyCoeff_uniform_expansion_repaired` in `RaneyAsymptotics.lean`), which recovers the `O(1/m)` bound for fixed `p` (`raneyCoeff_isAsymptotic`, `raneyCoeff_sq_isAsymptotic`, Proposition A.1).
  2. In `appendices/app-rankone.tex:185-234`, the tail error bound claims $|E_m^{\mathrm{tail}}(j_1,j_2;\zeta)| \le C \widetilde d_{j_1}^{(q)} \widetilde d_{j_2}^{(q)} \eta^\Delta \eta^{2m} / (m+1)^2$ for all $m \ge 2p_{j_2}$. At $m = 2p_{j_2}$ this cannot hold uniformly in $j_2$ because both $\varepsilon_{s,p_{j_2}}(m)$ and $(p_{j_2} + sm)^2 / (s^2 m^2) - 1$ contribute `O(p_{j_2}^2 / m)` rather than `O(1/m)`. Nevertheless, Lemma B.3 (`gtildeEntry_entrywise_log` and Hilbert--Schmidt remainder convergence `tendsto_remOp_norm_zero`) remains **true**: splitting the series at the repaired cutoff `logCutoff s q j₂ = max (2 * p_{j₂}) (p_{j₂}^2)` in `EntrywiseLogTail.lean` makes the repaired tail error $O(p_{j_2}^2 / m^2)$ sum to $O(1)$ while the middle sum $\sum_{m=2p_{j_2}}^{p_{j_2}^2} \frac{1}{m+1} \asymp \log p_{j_2}$ is bounded by a logarithmic envelope dominated in $\ell^2$ against $p_{j_2}^{-1-\beta}$ (`EntrywiseLogParts.lean`, `EntrywiseLog.lean`).

### 2. Sign Convention for the Discontinuity Density (Definition 5.12, Theorem 5.13)

* **Location:**
  * `sections/regime-ii.tex:516-599, 631-632` (Definition 5.12, (5.10), Theorem 5.13, (5.11), (5.12)), `arXiv:2603.23424v2`.
* **Literal claim:** Definition 5.12 ((5.10)) defines
  $$\rho_p(u) := -\frac{1}{2\pi i}\,\mathrm{Disc}\,\sigma_p^{\mathrm{cont}}(u) = -\frac{1}{2\pi i}\bigl(\sigma_p^{\mathrm{cont}}(u+i0) - \sigma_p^{\mathrm{cont}}(u-i0)\bigr),$$
  while line 558 evaluates the principal-branch logarithm jump across the cut $u > \zeta_c^2$ ($w := 1 - u/\zeta_c^2 < 0$) as $\mathrm{Disc}\,\log w = +2\pi i$, concluding in Theorem 5.13 ((5.11)) that $\lim_{u \downarrow \zeta_c^2} \rho_p(u) = -\frac{2s^2}{p}\,B(\zeta_c^2) > 0$.
* **Why it is inconsistent as stated:** For $w = 1 - u/\zeta_c^2 < 0$, approaching $u + i0$ from the upper half-plane moves $1 - (u + i\varepsilon)/\zeta_c^2$ into the lower half-plane ($\arg \to -\pi$), whereas approaching $u - i0$ moves into the upper half-plane ($\arg \to +\pi$). On the principal branch of the logarithm (`Complex.log`), $\log(w - i0) = \log|w| - \pi i$ and $\log(w + i0) = \log|w| + \pi i$, so $\mathrm{Disc}\,\log(1 - u/\zeta_c^2) = -2\pi i$ (matching the jump identity (5.17) and the Stieltjes--Perron formula in Theorem 5.22 in the same section). Consequently, evaluating the literal formula `rhoDiscontinuityLiteral s p u := -(1 / (2πi)) Disc σ_p^{cont}(u)` with the principal branch yields $\lim_{u \downarrow \zeta_c^2} \rho_p^{\mathrm{lit}}(u) = +\frac{2s^2}{p}\,B(\zeta_c^2) < 0$ (e.g. `-4 / π` at `s = 2, p = 1`, instead of `+4 / π`).
  * Disproved in `Papers.arxiv_2603_23424.rho_edge_erratum_counterexample` (`Papers/arxiv-2603.23424/ResonantExpansion.lean`).
* **Adjusted formulation:** Using the standard resolvent orientation `rhoDiscontinuity s p u := (1 / Real.pi) * (gramWeightUpperVal s p u).im = (1 / (2πi)) * gramWeightDisc s p u` (`ofReal_rhoDiscontinuity_eq`), the edge limit satisfies $\lim_{u \downarrow \zeta_c^2} \rho_p(u) = -\frac{2s^2}{p}\,B(\zeta_c^2) > 0$ (`thm_edge_density`, `cor_B1_rational`), agreeing with (5.11), (5.17), Theorem 5.22, and Figure 3 (`fig/fig_gp_rho.pdf`).

## Module Map

* `Papers/arxiv-2603.23424.lean` — root export module importing all 25 submodules below.
* `InverseMap.lean` — thresholds (`zetaC`, `MVal`, `zetaUniv`, `kappaVal`), `conformalMap`, Raney coefficients `raneyCoeff`, convolution identities, and convergent inverse branch `UFunc`, `wInv` (Section 2).
* `RaneyAsymptotics.lean` — Robbins–Stirling representation, uniform upper bound, exponential gap, sharp $O(p^2/m)$ uniform expansion `raneyCoeff_uniform_expansion_repaired`, counterexample `raneyCoeff_uniform_expansion_erratum_counterexample`, and fixed-$p$ asymptotics (Appendix A, Lemma B.2).
* `UCritical.lean` — critical sum $U(\zeta_c) = M$, radius of convergence $\zeta_c$, boundary analytic continuation off $\zeta_c$, and square-root expansion (Lemma 2.2).
* `Hessian.lean` — bivariate kernel series, `scaleInvariantHessian`, block direct-sum decomposition, `gramVec`, scalar `gramWeight`, and sharp threshold $\zeta < \zeta_c$ (Section 3).
* `WeightedL2.lean` — `L2Nat := lp (fun _ : ℕ ↦ ℂ) 2`, orthonormal basis `l2Basis`, `WeightedL2`, `weightedUnitary`, and subcritical $\sigma_p$ bounds (Section 4.1).
* `WeightedGram.lean` — `weightedSynthOp`, `weightedGramOp`, `weightedHessianOp`, trace-class/compactness, nonzero block isospectrality, and entrywise series (Section 4.1, Lemma B.1).
* `SpikeAndLogKernel.lean` — `kernelOp`, spike vectors `weightedSpikeVec` / `unitSpikeVec`, `logSpike`, and Toeplitz damping removal `tendsto_logSpike_mul_norm_toeplitzKernelOp_sub_zero` (Section 4.2, Lemma B.4).
* `EntrywiseLogTail.lean`, `EntrywiseLogParts.lean`, `EntrywiseLog.lean` — repaired cutoff `logCutoff`, middle/initial harmonic bounds, Hilbert–Schmidt domination `domKernel`, operator-norm convergence `remOp → remLimitOp`, and `gtildeEntry_entrywise_log` (Lemma B.3).
* `RankOneDecomp.lean` — rank-one logarithmic decomposition `weightedGramOp_rankOneDecomp` and compact remainder convergence (Theorem 4.6).
* `SpectralAsymptotics.lean` — Courant minimax eigenvalues `gramEigVal` / `hessianEigVal`, Weyl perturbation bound, simplicity of $\mu_1^{(q)}(\zeta)$, eigenvector alignment, and refined $\mu_1^{(q)}$ asymptotic (Theorem 4.7).
* `SoftSpectrum.lean` — `SpikeOrth`, compressed limit operator `compressedLimitSubOp`, `prop_soft_spectrum_convergence`, and Theorem A (`thm_A`).
* `UnivalenceGeom.lean` — exterior univalence dichotomy `prop_univ_threshold` and threshold separation `prop_separation` (Section 6).
* `HypergeometricParams.lean` — `gpPowerSeries`, `gpAsympConst`, ${}_{2s}F_{2s-1}$ representation, parametric excess `2`, parameter cancellation `gp_reduced_hypergeom_data`, `frobeniusExponentsAtOne`, and $C^2([0,1])$ $\mathrm{Li}_3$ remainder `contDiffOn_gpLogRemainder` (Section 5.1, Appendix C, Appendix D).
* `RaneyDensity.lean` — trigonometric parametrization, Laurent residue proof of `raneyDensity`, and `raneyProbMeasure` (Lemma 5.18).
* `SignedMomentMeasure.lean` — Hausdorff moment bridge, multiplicative-convolution density `gpSpectralDensity`, signed measure `gpSignedMeasure`, and positivity `gpMeasure` / `gpProbMeasure` for $1 \le p \le s$ (Proposition 5.19).
* `StieltjesMeasureUnique.lean` — Cauchy–Stieltjes integral formulas, `Complex.InUnitStieltjesClass` membership, and measure uniqueness (Proposition 5.16).
* `SlitContinuation.lean` — `gpCont` single-valued analytic continuation on `gpSlitPlane s`, `gp_analytic_continuation_unique`, Schwarz reflection, and continued Gram weights `gramWeightCont` (Corollary 5.7, Definition 5.11).
* `SlitGrowth.lean` — canonical `Hypergeometric.generalized` / `Hypergeometric.hypergeometricDiffOp` ODE bridges and global growth bounds `lem_gp_infty` (Proposition 5.4, Lemma 5.15).
* `DensityAnalyticity.lean` — parametric holomorphic integrals and holomorphic endpoint factorization of `gpSpectralDensity` at $\tau_s^2 = \zeta_c^{-2}$ (Section 5, Appendix D).
* `JacobiRealization.lean` — monic orthogonal polynomials `gpMonicOrthPoly`, three-term recurrence, bounded self-adjoint Jacobi operator `gpJacobiOp`, exact spectrum $[0, \zeta_c^{-2}]$, and Weyl identity `gpCont_eq_weyl_resolvent` (Definition 5.20, Theorem 5.21).
* `CutBoundaryValues.lean` — `dslope`–logarithm cut continuation `lem_interior_cut_ordinary`, lateral cut limits, jump formula `prop_stieltjes`, and Stieltjes–Perron inversion `thm_spectral_density`.
* `ResonantExpansion.lean` — resonant expansion `thm_resonant_expansion`, closed-form $B(\zeta_c^2)$ `prop_B1_closed`, rational-over-$\pi$ corollary `cor_B1_rational`, `cor_divergence_mechanism`, repaired `thm_edge_density`, and counterexample `rho_edge_erratum_counterexample`.
* `MainResults.lean` — Frobenius indicial polynomial at $\xi = 1$ and `lem_xi_one_exponents`, `prop_univ_regularity`, `thm_B`, `prop_C`, and joint non-vacuity witness `prop_C_joint_witness_s2`.

## Source & Attribution

* **Title:** *Spectral Structure of the Mixed Hessian of the Dispersionless Toda $τ$-Function*
* **Author / Creator:** Oleg Alekseev
* **Copyright:** Copyright © 2026 Oleg Alekseev (retained under CC BY 4.0).
* **Source:** [`arXiv:2603.23424v2`](https://arxiv.org/abs/2603.23424) (`arXiv` math-ph / math.MP / nlin.SI, 2026).
* **License:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Warranty Disclaimer (CC BY 4.0 §5):** The original work is provided as-is without warranties or representations of any kind, express or implied, as set forth in Section 5 of the CC BY 4.0 legal code.
* **Adaptation & Non-Endorsement Notice:** This directory contains an adapted (AI-generated Lean 4) formalization and documentation derived from the preprint above, translating definitions, mathematical statements, and proofs into Lean 4 and documenting sharp repairs for two source statements in `## Formalization Notes`. No endorsement by the original author is implied.
