# Formalization of *Entanglement-Inducing Quantum Markov Processes*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum Markov
Processes* (`arXiv:2609.21438v1`), verified entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record verified mathematical discrepancies found in the compiled source of
J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum Markov Processes*
(`arXiv:2609.21438v1`, `DSM_Erdos_Kac_main_CURRENT_TO_MODIFY.tex`),
together with mechanized counterexamples and amended statements in `Papers/arxiv_2609_21438/`.

1. **Section 2.1, finite-support maximum-index progression** (compiled source line 228):
   - *Published claim*: For a finitely supported initial distribution $P$ with largest supported
     index $n > 1$, the remotest nonzero indices of the discrete iterates $P^{(k)} = P^{\star k}$
     are stated as $p^{(2)}_{n^2} > 0$, $p^{(3)}_{n^4} > 0$, $p^{(4)}_{n^8} > 0$, etc.
   - *Discrepancy*: Since $P^{(k)} = P \star P^{(k-1)}$ is the $k$-fold Dirichlet convolution of
     $P$ with itself (not repeated squaring $P^{(k)} = P^{(k-1)} \star P^{(k-1)}$), the largest
     supported index of $P^{(k)}$ is $n^k$ with weight $P(n)^k$, and $P^{(k)}(m) = 0$ for all
     $m > n^k$. In particular, $P^{(3)}(n^4) = 0$.
   - *Counterexample & repair*: `Papers.arxiv_2609_21438.erratum_discreteIterate_third_fourth_power`
     witnesses $P = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ ($n = 2$), for which $P^{(3)}(2^3) > 0$
     and $P^{(3)}(2^4) = 0$; `Papers.arxiv_2609_21438.discreteIterate_max_support` proves the
     exact support maximum $n^k$ for all $k \in \mathbb{N}$ (`DirichletMarkov.lean`).

2. **Section 2.2, eq. (13) unshifted logistic bound** (compiled source line 293):
   - *Published claim*: For $t \ge \varepsilon > 0$ and $c = S_N(\varepsilon)^{-1} - 1$,
     $S_N(t) \le \frac{1}{1 + c e^t}$.
   - *Discrepancy*: Integrating the differential inequality $\dot{S}_N \le S_N^2 - S_N$ from
     $t = \varepsilon$ yields the shifted exponent $e^{t - \varepsilon}$ rather than $e^t$. At
     $t = \varepsilon$ the published right-hand side is $\frac{1}{1 + c e^\varepsilon}$, which is
     strictly smaller than $S_N(\varepsilon)$ whenever $0 < S_N(\varepsilon) < 1$.
   - *Counterexample & repair*: `Papers.arxiv_2609_21438.erratum_partialSum_unshifted_bound`
     exhibits $P_0 = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ at $N = 1$, $t = \varepsilon = 1$,
     where $\frac{1}{1 + (S_1(1)^{-1} - 1)e^1} < S_1(1)$;
     `Papers.arxiv_2609_21438.partialSum_contProcess_le_shifted` proves the sharp bound
     $S_N(t) \le \frac{1}{1 + (S_N(\varepsilon)^{-1} - 1)e^{t - \varepsilon}}$ for all
     $t \ge \varepsilon > 0$ (`ContinuousMarkov.lean`).

3. **Section 4.2, eq. (52) swapped indices in the mixed-state gen-boson transform** (compiled
   source lines 780–795):
   - *Published claim*: For $\rho = \sum_{m,n} \rho_{m,n} |m\rangle\langle n|$,
     $\mathcal{B}_\rho = \sum_{m,n} \rho_{m,n} \hat{b}_m \hat{b}_n^\dagger$ is claimed to reduce
     on a pure state $\rho_\psi = |\psi\rangle\langle\psi|$ to
     $\mathcal{B}_{\rho_\psi} = \mathcal{B}_\psi \mathcal{B}_\psi^\dagger$.
   - *Discrepancy*: Because $\mathcal{B}_\psi = \sum_n \overline{x_n}\,\hat{b}_n$ and
     $\mathcal{B}_\psi^\dagger = \sum_m x_m\,\hat{b}_m^\dagger$, expanding
     $\mathcal{B}_\psi \mathcal{B}_\psi^\dagger$ gives
     $\sum_{m,n} x_m \overline{x_n}\,\hat{b}_n \hat{b}_m^\dagger =
     \sum_{m,n} \rho_{m,n}\,\hat{b}_n \hat{b}_m^\dagger$ (equivalently
     $\sum_{m,n} \rho_{n,m}\,\hat{b}_m \hat{b}_n^\dagger$). The literal formula swaps $(m, n)$
     and therefore fails to match $\mathcal{B}_\psi \mathcal{B}_\psi^\dagger$ when $\rho_{m,n}$
     is not real symmetric.
   - *Counterexample & repair*: `Papers.arxiv_2609_21438.erratum_mixedGenBoson_swapped_indices`
     shows that on $|\psi\rangle = \frac{1}{\sqrt{2}}(|2\rangle + i|3\rangle)$ the literal
     operator gives $\frac{1}{2}|\psi\rangle$ instead of $\frac{3}{2}|\psi\rangle$, and on
     $|\phi\rangle = \frac{1}{\sqrt{5}}(|2\rangle + 2i|3\rangle)$ it flips the $(2,3)$ commutator
     matrix element from $-\frac{6i}{25}$ to $+\frac{6i}{25}$. `mixedGenBosonOp` implements the
     amended formula, and `mixedGenBosonOp_pureDensity` and `pureSDE_lifts_to_mixedSDE` prove
     exact pure-state reduction and lifting (`MixedStateSDE.lean`).

4. **Section 4.3 eq. (60), Section 5.5 (tempered Euler--Lagrange equation), and Appendix
   Section 7.4: factor-of-two discrepancy in the variational derivative of the quartic term**
   (compiled source lines 916–919, 1250–1254, 1751–1785):
   - *4a (Untempered energy functional, eq. (60), line 918)*:
     - *Published claim*: Equation (59),
       $i\hbar\dot{x} = \mathcal{H}_o x - t X^\dagger X x$, is stated to be the Euler--Lagrange
       equation of $\mathcal{E} = \langle x \mid \mathcal{H}_o x \rangle - \frac{t}{4}\|Xx\|^2$.
     - *Discrepancy*: Since $\|Xx\|^2 = \|\psi \odot \psi\|^2$ is quartic in $x$ (quadratic in
       $x$ and quadratic in $x^*$), its Wirtinger derivative with respect to $x^*$ is
       $2 X^\dagger X x$, so $\frac{\partial}{\partial x^*}(-\frac{t}{4}\|Xx\|^2) =
       -\frac{t}{2} X^\dagger X x$ rather than $-t X^\dagger X x$. In particular, $\mathcal{E}$ is
       not conserved along the SDE flow, whereas the repaired functional
       $\mathcal{E}_{\mathrm{SDE}} = \langle \psi \mid \mathcal{H}_o \psi \rangle -
       \frac{t}{2}\|\psi \odot \psi\|^2$ (twice the two-site Hamiltonian on line 773) has exact
       Wirtinger gradient $\mathcal{H}_o \psi - t\mathcal{B}_\psi\mathcal{B}_\psi^\dagger\psi$
       and is conserved along every SDE trajectory.
     - *Counterexample & repair*: `Papers.arxiv_2609_21438.erratum_energy_wirtinger_factor`
       (at $|2\rangle$ for any $t \ne 0$) and
       `Papers.arxiv_2609_21438.erratum_energy_not_conserved_twoSite` (on
       $\psi_0 = \frac{1}{\sqrt{3}}(|p^2\rangle + |pq\rangle + i|q^2\rangle)$ with
       $U = t = \hbar = 1, \mu = 0$, where $\frac{d}{d\tau}\mathcal{E}(\psi(\tau))\big|_0 = 2/9
       \ne 0$ while $\frac{d}{d\tau}\mathcal{E}_{\mathrm{SDE}}(\psi(\tau))\big|_0 = 0$), together
       with `hasFDerivAt_energyFunctional`, `hasFDerivAt_sdeEnergyFunctional`, and
       `operatorSDE_sdeEnergy_conserved` (`StationarySolutions.lean`).
   - *4b (Tempered Euler--Lagrange equation, Section 5.5, line 1252, and Appendix Section 7.4)*:
     - *Published claim*: The Euler--Lagrange equation for the tempered energy functional
       $\mathcal{E}_\sigma[\psi] = \langle \psi \mid \mathcal{H}_0 \psi \rangle_{-\sigma} -
       \frac{t}{4}\|\psi \odot \psi\|_{-\sigma}^2$ on the unit sphere is written with nonlinear
       coefficient $-t$ rather than $-t/2$.
     - *Discrepancy*: By the same quartic differentiation factor, the first variation of
       $-\frac{t}{4}\|\psi \odot \psi\|_{-\sigma}^2$ contributes $-\frac{t}{2}$, not $-t$.
     - *Counterexample & repair*: `Papers.arxiv_2609_21438.erratum_tempered_EL_factor_two`
       constructs the explicit unit-norm state $\psi = \frac{2}{\sqrt{5}}|2\rangle +
       \frac{1}{\sqrt{5}}|3\rangle$ at $N = 1, \sigma = 1/2, U = \mu = 1, t = 15$, proving that it
       minimizes $\mathcal{E}_{1/2}$ over the unit sphere of $\mathrm{span}\{|2\rangle,
       |3\rangle\}$, satisfies the amended equation `SatisfiesTemperedEL` (with $-t/2$ and
       $\lambda = -5/2$), and satisfies the literal equation `SatisfiesPaperTemperedEL` (with $-t$)
       for no $\lambda \in \mathbb{R}$. Using this state as a comparison witness,
       `Papers.arxiv_2609_21438.erratum_tempered_EL_global_minimizer` proves that every unit-norm
       global minimizer of $\mathcal{E}_{1/2}$ on $\mathbb{H}_{\mathrm{SP}}$ (whose existence is
       guaranteed by `theorem_minimizer`) satisfies `SatisfiesTemperedEL` and satisfies
       `SatisfiesPaperTemperedEL` for no $\lambda \in \mathbb{R}$. The repaired Euler--Lagrange
       derivation and localization results are proved in `TemperedEulerLagrange.lean` and
       `TemperedLocalization.lean`.

5. **Section 5.1, eq. (70) equality case on the full Fock space** (compiled source lines
   1009–1013):
   - *Published claim*: For a general normalized Fock state $\psi \in \mathbb{H}^\odot$,
     $\|\psi\|^2 \le \|\psi \odot \psi\|$ holds with equality if and only if $\Psi(\vec{\mu}) =
     \exp(2\pi i \vec{n}\cdot\vec{\mu})$ (a monomial).
   - *Discrepancy*: Equality holds iff $|\Psi(\vec{\mu})|$ is constant almost everywhere on
     $\mathbb{T}^\omega$, which on the full Hardy space $H^2(\mathbb{T}^\omega)$ is satisfied by
     every non-monomial inner function (such as a Blaschke factor in a single prime coordinate
     $z_2$). On any fixed-particle subspace $\mathbb{H}_{\mathrm{SP}}^{\odot N}$ (homogeneous
     degree $N$), however, equality does characterize monomials $c|n\rangle$ with $\Omega(n) = N$.
   - *Counterexample & repair*: `Papers.arxiv_2609_21438.erratum_blaschke_nonmonomial_equality`
     constructs the unit-norm Blaschke state $\psi_B = -\frac{1}{2}|1\rangle +
     \sum_{k=1}^\infty \frac{3}{2^{k+1}}|2^k\rangle \in \mathbb{H}^\odot$, proving
     $\|\psi_B\| = 1$, $\|\psi_B \odot \psi_B\|^2 = 1 = \|\psi_B\|^4$, and $\psi_B \ne c|n\rangle$
     for all $c, n$. The sharp fixed-particle monomial characterization is proved in
     `SymmetricEquality.lean`.

6. **Section 5.1, intermediate divisor-sum lower bound for uniform cutoff states** (compiled
   source lines 1014–1019):
   - *Published claim*: For $\psi_n = n^{-1/2} \sum_{k=1}^n |k\rangle$,
     $\|\psi_n \odot \psi_n\|^2 \ge \frac{1}{n}\sum_{k \le n} d(k)^2$.
   - *Discrepancy*: Expanding $\|\psi_n \odot \psi_n\|^2 = \frac{1}{n^2} \sum_{m=1}^{n^2}
     d_{\le n}(m)^2$ gives a factor $\frac{1}{n^2}$ rather than $\frac{1}{n}$, so the intermediate
     inequality with $\frac{1}{n}$ fails already at $n = 2$. The paper's conclusion that
     $\|\psi_n \odot \psi_n\|^2 \to \infty$ as $n \to \infty$ remains true.
   - *Counterexample & repair*: `Papers.arxiv_2609_21438.erratum_divisor_sq_lower_bound_false`
     verifies $\|\psi_2 \odot \psi_2\|^2 = 3/2 < 5/2 = \frac{1}{2}(d(1)^2 + d(2)^2)$, and
     `EnergyFunctional.lean` proves the genuine divergence $\|\psi_n \odot \psi_n\|^2 \to \infty$
     via a direct lower bound.

7. **Appendix Section 7.1, conjugation sign in the Fourier transform definitions and shift laws**
   (compiled source lines 1454–1464, 1493–1496):
   - *Published claim*: The conjugated Fourier transform definition
     $\hat{f}(\chi) = \sum_{w \in \mathbb{Q}_+} f(w)\chi(w)^*$ and the unconjugated series form
     $\hat{f}(\chi) = \sum_{w \in \mathbb{Q}_+} f(w)\chi(w)$ are stated to be equivalent, and the
     conjugated form is claimed to satisfy the multiplication-shift law
     $\widehat{f(u\,\cdot)}(\chi) = \chi(u^{-1})\hat{f}(\chi)$ alongside the torus-translation
     law $\widehat{\chi_\nu f}(\chi) = \hat{f}(\chi \nu^{-1})$.
   - *Discrepancy*: Under the conjugated formula $\hat{f}(\chi) = \sum_w f(w)\chi(w)^*$,
     substituting $v = uw$ yields $\sum_w f(uw)\chi(w)^* = \sum_v f(v)\chi(u^{-1}v)^* =
     \chi(u)\hat{f}(\chi)$, whereas the unconjugated formula $\hat{f}(\chi) = \sum_w f(w)\chi(w)$
     satisfies the multiplication-shift law with $\chi(u^{-1})$ as written. Thus the two Fourier
     transform definitions differ by conjugation of $\chi$, and no single sign convention makes
     both the published multiplication-shift law and the published torus-translation law hold
     unchanged simultaneously: under the unconjugated transform, torus translation
     $F(\chi \nu^{-1})$ corresponds to multiplying Fourier coefficients by the inverse character
     $\chi(\nu^{-1}) = \overline{\chi_\nu(w)}$ rather than $\chi_\nu(w)$.
   - *Counterexample & repair*: `Papers.arxiv_2609_21438.erratum_ft_conjugation_sign` witnesses
     the sign mismatch at $f = \delta_2$, $u = 2$, $\chi(2) = i$. `HarmonicAnalysis.lean` adopts
     the consistent unconjugated Fourier transform throughout, under which Parseval and the
     published multiplication-shift law hold as written while the torus-translation law carries
     the inverse character `ratChar w ν⁻¹` (proved in `fourierTransform_symm_torusTranslate`).

8. **Appendix Section 7.3, direct-maximum auxiliary quarter-circle claim** (compiled source
   line 1597):
   - *Published claim*: On each quarter-circle $r_0^2 + r_2^2 = r^2$, the auxiliary expression
     $g(r_0, r_2) = r_0^4 + 4(1 - r_0^2 - r_2^2)(r_0^2 + r_2^2) + r_2^4$ attains its maximum at
     $r_0 = r_2$.
   - *Discrepancy*: Writing $r_0^4 + r_2^4 = r^4 - 2r_0^2 r_2^2$, the quantity $g(r_0, r_2)$ is
     strictly *minimized* at $r_0 = r_2 = r/\sqrt{2}$ and maximized at the endpoints $(r, 0)$ and
     $(0, r)$. The paper's overall conclusion that $F$ attains its global maximum $15/7$ at
     $r_0 = r_2 = \sqrt{2/7}$, $r_1 = \sqrt{3/7}$ with $2\theta_1 \equiv \theta_0 + \theta_2
     \pmod{2\pi}$ remains completely true (proved directly from the modified form of $F$ without
     that intermediate step).
   - *Counterexample & repair*: `Papers.arxiv_2609_21438.erratum_quarter_circle_not_max` checks
     $g(1/2, 1/2) = 9/8 < 5/4 = g(1/\sqrt{2}, 0)$ on $r^2 = 1/2$,
     `twoSiteQuarterCircleAux_min_at_diag` proves the exact min/max bounds on every quarter-circle,
     and `TwoSiteFunctional.lean` establishes the global maximum $15/7$ and its exact maximizer
     locus.

## Source & Attribution

- **Title**: *Entanglement-Inducing Quantum Markov Processes*
- **Author(s)**: J. Fransson, A. P. Sowa
- **Copyright**: Copyright © 2026 J. Fransson, A. P. Sowa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21438 (`arXiv:2609.21438v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All 20 leaf modules under `Papers/arxiv_2609_21438/` and the umbrella module
`Papers/arxiv_2609_21438.lean` formalize every compiled mathematical definition, lemma, theorem,
corollary, remark, worked example, and appendix derivation in `arXiv:2609.21438v1` strictly inside
`namespace Papers.arxiv_2609_21438` under standard Lean axioms. The two-surface plot
(`Fp_Fm_right.pdf`, Figure 1) illustrating $F_+(r_0, r_2)$ and $F_-(r_0, r_2)$ is represented
analytically by the exact critical-point classification, analytic $2 \times 2$ Hessians, and
anisotropic boundary monotonicity theorems in `TwoSiteAnalysis.lean`. Eight mathematical
discrepancies found in the compiled preprint are documented with mechanized counterexamples and
adjusted formulations in `## Formalization Notes`.

## Main Results Index

| Paper Result (`arXiv:2609.21438v1`) | Lean Declaration (`Papers.arxiv_2609_21438`) | Module |
|---|---|---|
| Lemma 1: entropy of Dirichlet convolution | `pmfShannonEntropy_dirichletConv_ge_max`, `pmfShannonEntropy_dirichletConv_eq_max_iff`, `shannonEntropyReal_dirichletConv_ge_max`, `shannonEntropyReal_dirichletConv_eq_max_iff` | `DirichletMarkov.lean` |
| Theorem 1: strict entropy increase of $P(t)$ | `theorem_entropy_strictly_increasing`, `hasDerivAt_shannonEntropyReal_contProcess` | `ContinuousMarkov.lean` |
| Lemma 2: single-particle gen-boson commutator | `lemma_commut_X`, `lemma_commut_X_bounded` | `GenBoson.lean` |
| Lemma 3: particle-number grading of $\Phi\Psi$ and $P_+(\Phi^*\Psi)$ | `lemma_part_num_mul`, `lemma_part_num_mul_fourier`, `lemma_part_num_adj`, `lemma_part_num_adj_fourier` | `SchrodingerDirichlet.lean` |
| Corollary 1: fixed-particle invariance of $P_+(\lvert\Psi\rvert^2\Psi)$ | `corollary_cubic_preserves_particleSubspace`, `corollary_cubic_preserves_particleHardySubspace` | `SchrodingerDirichlet.lean` |
| Lemma 4: $\lVert\psi \odot \phi\rVert^2 \le \binom{2N}{N}\lVert\psi\rVert^2\lVert\phi\rVert^2$ | `norm_symMulFock_sq_le` | `SymmetricNorm.lean` |
| Lemma 5: weak-to-tempered continuity of $\psi \mapsto \psi \odot \psi$ | `lemma_weak_conv_prod` | `WeightedSobolev.lean` |
| Theorem 2: existence of tempered energy minimizers | `theorem_minimizer`, `theorem_minimizer_le` | `TemperedMinimizer.lean` |

## Module Map

- **`Papers/arxiv_2609_21438.lean`** — Top-level umbrella importing all 20 leaf modules.
- **`DirichletMarkov.lean`** (Sec. 2.1) — Dirichlet convolution on `PMF ℕ+`, Shannon entropy,
  Lemma 1, discrete Markov iterates $P^{(k)}$, partial-sum decay, and Note 1.
- **`ContinuousMarkov.lean`** (Sec. 2.2) — Geometric-mixture continuous-time process $P(t)$,
  ODE (7), shifted logistic partial-sum bound (Note 2), and Theorem 1.
- **`HarmonicAnalysis.lean`** (App. 7.1) — Multiplicative group $\mathbb{Q}_+$, Pontryagin dual
  $\mathbb{T}^\omega$, unitary Fourier transform $\ell^2(\mathbb{Q}_+) \simeq L^2(\mathbb{T}^\omega)$,
  Hardy subspace $H^2(\mathbb{T}^\omega)$, projection $P_+$, convolution theorem, and Note 7.
- **`SemiclassicalDynamics.lean`** (Sec. 2.3, 3.2) — Mollified Fourier representation of $P(t)$,
  single-prime evolution, diagonal mixed state $\rho_{P(t)}$, and Hoyleian matter-creation results.
- **`FockSpace.lean`** (Sec. 3.1, 3.3) — Arithmetic Fock space $\ell^2(\mathbb{N}^+)$, fixed-particle
  subspaces $\mathbb{H}_{\mathrm{SP}}^{\odot N}$, canonical bosonic ladder operators, and diagonal
  Bose--Hubbard Hamiltonian $\mathcal{H}_o$.
- **`GenBoson.lean`** (Sec. 3.4) — Generalized boson operators $\hat{b}_n, \hat{b}_n^\dagger$,
  idempotent operators $\hat{M}_p$, reduced Hamiltonian $\mathcal{H}_o^b$, and Lemma 2.
- **`GenBosonTransform.lean`** (Sec. 3.5, 3.6) — Dirichlet product $\odot$, gen-boson transform
  $\mathcal{B}_\psi$, cubic nonlinearity, and two-site / Euler-product examples.
- **`SchrodingerDirichlet.lean`** (Sec. 4.1, 4.3) — Fourier-dual identities (eqs. (56)–(58)),
  Lemma 3, Corollary 1, and coordinate/operator/Fourier SDE equivalences.
- **`MixedStateSDE.lean`** (Sec. 4.2) — Repaired mixed-state gen-boson transform $\mathcal{B}_\rho$
  (Note 3), pure-state lift to the mixed-state SDE, no-signalling locality, and single-prime
  coherence amplification.
- **`StationarySolutions.lean`** (Sec. 4.1, 4.3, 4.4) — Fréchet derivatives, norm and energy
  conservation, Formalization note 4a, two-site Hamiltonian ODE (eq. (51)), pairwise-coprime
  stationary solutions, and Remarks 1 and 2.
- **`SymmetricNorm.lean`** (Sec. 5.1) — Lemma 4, lower bound $\lVert\psi\rVert^2 \le
  \lVert\psi \odot \psi\rVert$, and autocorrelation identities.
- **`SymmetricEquality.lean`** (Sec. 5.1) — Monomial equality characterization on fixed-particle
  subspaces and Blaschke inner-function counterexample on the full Fock space (Note 5).
- **`EnergyFunctional.lean`** (Sec. 5.1) — Unboundedness of $\lVert\psi \odot \psi\rVert^2$ on
  the unit sphere along uniform cutoff states (Note 6) and non-attainment of the untempered
  single-particle energy infimum.
- **`WeightedSobolev.lean`** (Sec. 5.2) — Weighted Sobolev spaces $h^\sigma$, compact embedding
  $h^0 \hookrightarrow h^{-\sigma}$ ($\sigma > 0$), and Lemma 5.
- **`TemperedMinimizer.lean`** (Sec. 5.3, 5.4) — Tempered energy functional $\mathcal{E}_\sigma$,
  weak sequential compactness of the unit ball, and Theorem 2.
- **`TemperedEulerLagrange.lean`** (Sec. 5.5, App. 7.4) — Formal $h^{-\sigma}$-adjoint
  $A_\sigma^\dagger$, first-variation Euler--Lagrange equation, and $O(n^{-\sigma})$ weak
  localization.
- **`TemperedLocalization.lean`** (Sec. 5.5) — Single-particle finite-support localization and
  Formalization note 4b.
- **`CoprimeVeronese.lean`** (App. 7.2) — Pairwise-coprime sets, Veronese embedding, and
  coprime symmetric-product evaluations.
- **`TwoSiteFunctional.lean`** (App. 7.3) — Two-site two-particle functional $F$, global maximum
  $15/7$, quarter-circle counterexample (Note 8), and critical-point system.
- **`TwoSiteAnalysis.lean`** (App. 7.3) — Exact critical points and analytic $2 \times 2$ Hessians
  of $F_\pm$, complete seven-row critical-point classification on $S^5$, and anisotropic boundary
  behavior.
