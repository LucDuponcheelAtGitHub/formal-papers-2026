# Dynamical Symmetries of the Calogero--Coulomb Model (`arXiv:2603.21325v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of Tigran Hakobyan's paper
*Dynamical symmetries of the Calogero-Coulomb model*.

## Source & Attribution

- **Title**: *Dynamical symmetries of the Calogero-Coulomb model*
- **Author(s)**: Tigran Hakobyan
- **Copyright**: Copyright © 2026 Tigran Hakobyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.21325 (`arXiv:2603.21325v2`); DOI: https://doi.org/10.1016/j.nuclphysb.2026.117522; Nucl. Phys. B 1029, 117522 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source coverage**: Formalizes all compiled mathematical definitions, operator identities,
  symmetry algebras, Casimir evaluations, eigenfunction constructions, lowest-weight $so(1,2)$
  representations, modified-measure Hermiticity theorems, orthogonality, and non-vanishing /
  strict norm positivity across Sections 1–5 and Appendices A–B of
  `dynCoul-archiv-final.tex` (lines 1–1616; zero figures in source).
- **Verification**: Every theorem in `Papers.arxiv_2603_21325` (including all statement-discrepancy
  counterexamples and sharp repairs) is proved with `0` `sorry`s strictly under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Statement discrepancies**: Thirteen grouped sets of routine local sign, factor, and index
  discrepancies in `dynCoul-archiv-final.tex` are formally refuted across 27 explicit
  counterexamples (`ErrataCounterexamples.lean`, `WaveFunctions.lean`) and proved in full using
  the sharply repaired identities; see [Formalization Notes](#formalization-notes).

## Canonical Upstream Carriers & Libraries

- Configuration space and coordinates: `EuclideanSpace ℝ (Fin N)` (`Mathlib.Analysis.InnerProductSpace.PiL2`) and `Equiv.Perm (Fin N)` (`Mathlib.GroupTheory.Perm.Basic`).
- Regular-domain smooth and compactly supported test functions: `SmoothMap` (`PaperLib.Analysis.Distribution.SmoothMap`) and `TestFunction` (`𝓓(regDomainOpens N, ℂ)`, `Mathlib.Analysis.Distribution.TestFunction`).
- Dunkl polynomial algebra and symmetric harmonics: `MvPolynomial.dunklOp`, `MvPolynomial.divDiff`, `MvPolynomial.swapVar`, `MvPolynomial.dunklOp_comm` (`PaperLib.Combinatorics.SymmetricFunction.Jack.Dunkl`).
- Generalized Laguerre polynomials and orthogonality: `Polynomial.genLaguerre`, `Polynomial.genLaguerre_ode`, `Polynomial.derivative_genLaguerre_succ`, `Polynomial.genLaguerre_ne_zero` (`PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre`), `Polynomial.integrableOn_poly_mul_laguerreWeight`, `Polynomial.integral_genLaguerre_mul` (`PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic`).
- Polar/spherical measure disintegration: `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`, `TauCeti.integral_eq_integral_Ioi_integral_toSphere` (`TauCeti.MeasureTheory.Constructions.HaarToSphere`).

## Module Map

All modules live under `namespace Papers.arxiv_2603_21325` and are re-exported by
`Papers/arxiv_2603_21325.lean`:

- `Defs.lean` — Punctured regular configuration space `regDomain N` (`regDomainOpens N`), smooth
  function space `RegFun N := SmoothMap (regDomainOpens N) ℂ`, operator algebra `Op N`, Dunkl
  operators `∇_i`, momenta `π_i`, exchange matrix `S_{ij}`, invariant sum `S`, Calogero–Coulomb
  Hamiltonian `H_γ`, radial momentum `p_r`.
- `RegCalculus.lean` — Regular-domain vector/extension identities (`SmoothMap.extend`),
  commutator algebra, and differential/product rules on `regDomain N`.
- `DunklAlgebra.lean` — Permutation equivariance and centrality `[S, s_{ab}] = 0` (Eq. (7)),
  `S_N`-extended Heisenberg relations `[∇_i, x_j] = S_{ij}` and `[∇_i, ∇_j] = 0` (Eq. (3)).
- `RadialIdentities.lean` — Canonical radial commutator `[r, p_r] = \imath`, Euler identity
  `x · (\imath π) = r ∂_r + S` (Eq. (B1)), and radial/momentum commutators (Appendix A).
- `CoulombReduction.lean` — Potential expansion of `π^2` and `H_γ` (Eq. (4)), bosonic and
  fermionic reductions `\tilde H_γ` (Eq. (1)), and free-coupling limit `g = 0`.
- `SymmetryAlgebra.lean` — Dunkl angular momentum `L_{ij}`, angular Casimir `H_Ω` (Eq. (14)),
  repaired Laplace–Runge–Lenz vector `A^γ_i` (Eq. (6)), `ℋ_g so(N)` and `ℋ_g so(N+1)`
  algebras, crossing relations, `(A^γ)^2` (Eq. (15)), `\tilde H_Ω` (Eq. (19)),
  and repaired Eq. (20).
- `ConformalAlgebra.lean` — `so(1,2)` generators `K_1, K_2, K_3`, Casimir `K^2`, radial form
  (Eqs. (25), (27)), equidistant Hamiltonian `Θ_E` (Eqs. (34), (36)),
  dilation conjugation `U(β) = e^{\imath β K_3}`, and rotated ladder generators `\bar K_±`.
- `LaguerreIdentities.lean` — Rodrigues formula and Laguerre ladder/differential equations
  (Eqs. (108)–(110)).
- `DeformedHarmonics.lean` — Calogero–Jastrow similarity factor `φ(x) = ∏_{i<j}|x_i-x_j|^g`,
  primed Dunkl operators `∇'_i = φ^{-1} ∇_i φ`, deformed spherical harmonics `h_m` and
  `h^{\mathrm{sym}}_k`, linear dependence (Eq. (93)), and harmonicity `π^2(φ h) = 0`.
- `DynamicalSymmetry.lean` — Conformal-angular bridges (Eqs. (29), (30),
  (31)), dynamical symmetry vectors `A_{1i}`, `A_{2i}`, `Γ_i` (Eq. (40), repaired
  Eq. (42)), and all `ℋ_g so(N+1,2)` brackets (Eqs. (44)–(50), Appendix A).
- `WaveFunctions.lean` — Quantum numbers (Eqs. (83)–(90), repaired Eq. (98)),
  angular/Casimir eigenvalues (Eqs. (79), (94), (100)), stationary
  wave functions `Ψ_{m,k}` and `Ψ^{\mathrm{sym}}` (Eqs. (87), (95)), and
  non-vanishing.
- `RotatedSymmetry.lean` — Unified `(N+3)`-dimensional generators `ℒ_{ab}`, structure matrix `𝒮_{ab}`,
  and repaired `ℋ_g so(N+1,2)` algebra (Eqs. (51), (52)), vector squares and
  Casimir `ℋ_Ω = -(N-1)(N+3)/4` (Eqs. (55)–(60)), and `β`-rotated symmetry &
  ladder operators `\bar A_{\pm i}` (Eqs. (61)–(73)).
- `WaveFunctionLadder.lean` — Stationary Schrödinger equations (Eqs. (82), (88),
  (96), (97)) and irreducible lowest-weight `so(1,2)` ladder actions
  (Eqs. (101)–(103), (112)–(114)).
- `MeasureHermiticity.lean` — Full-measure property of `regDomain N`, modified inner product
  `\langle ψ_1 | ψ_2 \rangle = \int r^{-1} ψ_1^*(x) ψ_2(x) d^N x` (Eq. (28)), compactly
  supported smooth test space `𝓓(regDomainOpens N, ℂ)` (`TestFunction`), standard-`L^2`
  Hermiticity, and modified-measure Hermiticity/adjointness of `L_{ij}`, `K_α`, `Θ_E`, `Γ_i`,
  `A_{σ i}`, `\bar K_±`.
- `RotatedHermiticity.lean` — Free-coupling limits, potential expansion of `Θ_E` (repaired
  Eq. (34)), `L^2`-Hermiticity of `r^{-1} K_α` and `r^{-1} Γ_i`, modified-measure Hermiticity
  and adjointness of `\bar A_{1i}, \bar A_{2i}, \bar A_{\pm i}`, iterated `\bar K_+` ladder generation,
  and positivity of lowering weights for `2 ≤ N, 0 ≤ g`.
- `GaussianIntegrability.lean` — Weighted Gaussian–Jastrow integrability on singular loci and Dunkl
  action on Gaussian–Jastrow–polynomial products (`2 ≤ N, 0 ≤ g`).
- `SphericalOrthogonality.lean` — Gaussian integration by parts, `π^2` symmetry on
  `e^{-‖x‖^2/2} φ P`, and unit-sphere orthogonality of `angHarmFun` and `symAngHarmFun` across
  distinct orbital quantum numbers.
- `Orthogonality.lean` — Modified-measure integrability, radial–angular Laguerre factorization,
  mutual orthogonality (`\langle Ψ_{m,k} | Ψ_{m',k'} \rangle = 0` for `l ≠ l'` or `k ≠ k'`), and
  strict norm positivity for nonvanishing stationary states and the full ground multiplet.
- `ErrataCounterexamples.lean` — Concrete `sorry`-free operator and eigenstate counterexamples
  refuting all printed typographical and sign discrepancies in `dynCoul-archiv-final.tex`.

## Building & Auditing

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2603_21325
```

## Formalization Notes

This section documents the minor typographical and sign discrepancies identified in the compiled
LaTeX source `dynCoul-archiv-final.tex` (lines 1–1616) of Tigran
Hakobyan, *Dynamical symmetries of the Calogero-Coulomb model* (`arXiv:2603.21325v2`,
*Nucl. Phys. B* 1029, 117522 (2026), DOI `10.1016/j.nuclphysb.2026.117522`).

Every discrepancy below is a local, routine statement or sign mismatch against the paper's own
defining conventions (`[\nabla_i, x_j] = S_{ij}`, `\pi_i = -\imath \nabla_i`, `L_{ij} = x_i \pi_j - x_j \pi_i`,
`\Theta_E = r(H_\gamma - E) + \gamma`, `\bar{\mathcal{L}}_{ab} = e^{-\imath \beta K_3} \mathcal{L}_{ab} e^{\imath \beta K_3}`).
Each literal printed statement is refuted by an explicit `sorry`-free counterexample theorem in
`namespace Papers.arxiv_2603_21325` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and all downstream theorems are proved in full using the sharply repaired formulas.

---

### 1. Sign on the exchange commutator in Eq. (6) (`dynCoul-archiv-final.tex:264`)

- **Printed statement**:
  `A^\gamma_i = \frac{1}{2} \sum_{j=1}^N \{L_{ij}, \pi_j\} - \frac{\imath}{2}[\pi_i, S] - \frac{\gamma x_i}{r}`
- **Discrepancy and sharp repair**:
  With `S = -g \sum_{i<j} s_{ij}` (Eq. (7)) and `\pi_i = -\imath \nabla_i` (Eq. (4)), the
  printed `-\frac{\imath}{2}[\pi_i, S]` term fails to commute with the Hamiltonian `H_\gamma`.
  Reversing its sign to `+\frac{\imath}{2}[\pi_i, S]` yields the conserved Dunkl Laplace–Runge–Lenz
  vector `lrlVecOp`, restoring `[H_\gamma, A^\gamma_i] = 0` (Eq. (8)), Eqs. (10),
  (11), (13), (15), and (19).
- **Counterexample**: `Papers.arxiv_2603_21325.agamma_printed_not_conserved` (`N = 2`, `g = 1`, `\gamma = 1`, evaluated at `x = (3, 4)`).
- **Repaired theorems**: `Papers.arxiv_2603_21325.lrlVecOp`, `Papers.arxiv_2603_21325.commOp_coulombHam_lrlVecOp`, `Papers.arxiv_2603_21325.commOp_lrlVecOp`, `Papers.arxiv_2603_21325.lrlVecSqOp_eq`.

### 2. Overall commutator sign in Eq. (9) (`dynCoul-archiv-final.tex:292–293`)

- **Printed statement**:
  `[L_{ij}, L_{kl}] = \imath(L_{il} S_{kj} + L_{jk} S_{li} - L_{ik} S_{lj} - L_{jl} S_{ki})`
- **Discrepancy and sharp repair**:
  Under Eqs. (2), (3), and (5), the commutator `[L_{ij}, L_{kl}]` carries
  the opposite overall sign, matching the paper's `(N+1)`-dimensional extension Eq. (17)
  (`dynCoul-archiv-final.tex:368–369`):
  `[L_{ij}, L_{kl}] = \imath(L_{ik} S_{lj} + L_{jl} S_{ki} - L_{il} S_{kj} - L_{jk} S_{li})`.
- **Counterexample**: `Papers.arxiv_2603_21325.comLL_printed_ne` (`N = 3, g = 1`).
- **Repaired theorem**: `Papers.arxiv_2603_21325.commOp_dunklAngMomOp`.

### 3. Overall commutator sign in Eq. (10) (`dynCoul-archiv-final.tex:296, 314–315`)

- **Printed statement**:
  `[L_{ij}, A^\gamma_k] = \imath(A^\gamma_i S_{jk} - A^\gamma_j S_{ik})`, and the same form with
  `A^\gamma` replaced by `x` or `\pi`.
- **Discrepancy and sharp repair**:
  Because `[\pi_i, x_j] = -\imath S_{ij}`, all three commutators carry the opposite sign:
  `[L_{ij}, A^\gamma_k] = -\imath(A^\gamma_i S_{jk} - A^\gamma_j S_{ik})`, and similarly for
  `x_k` and `\pi_k`.
- **Counterexamples**: `Papers.arxiv_2603_21325.comLA_lrlVecOp_ne`,
  `Papers.arxiv_2603_21325.comLA_coordOp_ne`, and
  `Papers.arxiv_2603_21325.comLA_dunklMomOp_ne` (`N = 2, g = 1`).
- **Repaired theorems**: `Papers.arxiv_2603_21325.commOp_dunklAngMomOp_lrlVecOp`,
  `Papers.arxiv_2603_21325.commOp_dunklAngMomOp_coordOp`,
  `Papers.arxiv_2603_21325.commOp_dunklAngMomOp_dunklMomOp`.

### 4. Missing `\imath` factor in crossing relations Eqs. (12) and (18) (`dynCoul-archiv-final.tex:309, 372–373`)

- **Printed statements**:
  `L_{ij}(L_{kl} - S_{kl}) + L_{jk}(L_{il} - S_{il}) + L_{ki}(L_{jl} - S_{jl}) = 0` (`309`) and
  `\tilde L_{ij}(\tilde L_{kl} - \tilde S_{kl}) + \tilde L_{jk}(\tilde L_{il} - \tilde S_{il}) + \tilde L_{ki}(\tilde L_{jl} - \tilde S_{jl}) = 0` (`372–373`).
- **Discrepancy and sharp repair**:
  Replacing `-S_{kl}` (resp. `-\tilde S_{kl}`) by `+\imath S_{kl}` (resp. `+\imath \tilde S_{kl}`) gives
  `L_{ij}(L_{kl} + \imath S_{kl}) + \mathrm{cyc}(i,j,k) = 0` and the corresponding `(N+1)`-dimensional
  identity on every energy-`E` eigenstate (`E < 0`).
- **Counterexamples**: `Papers.arxiv_2603_21325.crosLL_printed_ne` (`N = 3, g = 1`) and
  `Papers.arxiv_2603_21325.crosLLt_printed_ne_on_eigenstate` (on the non-annihilated `l = 1`
  eigenstate `waveFun 3 1 E ![0, 1, 0] 0` of `coulombHam 3 1 2`).
- **Repaired theorems**: `Papers.arxiv_2603_21325.dunklAngMomOp_crossing` and
  `Papers.arxiv_2603_21325.extAngMomOp_crossing_apply`.

### 5. Inverted coupling factor in Eq. (20) (`dynCoul-archiv-final.tex:395`)

- **Printed statement**:
  `H_\gamma = -\frac{2}{\gamma^2}\left[\tilde H_\Omega + \frac{(N-1)^2}{4}\right]^{-1}`
- **Discrepancy and sharp repair**:
  Solving `\tilde H_\Omega = -\frac{\gamma^2}{2 H_\gamma} - \frac{(N-1)^2}{4}` (Eq. (19),
  line `383`) for `H_\gamma` yields prefactor `-\frac{\gamma^2}{2}` rather than `-\frac{2}{\gamma^2}`:
  `H_\gamma = -\frac{\gamma^2}{2}\left[\tilde H_\Omega + \frac{(N-1)^2}{4}\right]^{-1}`.
- **Counterexample**: `Papers.arxiv_2603_21325.hcas_printed_ne` (`N = 2, g = 1, \gamma = 2`,
  ground eigenstate `waveFun 2 1 (-8/9) 0 0`).
- **Repaired theorems**: `Papers.arxiv_2603_21325.coulombHam_apply_eq_neg_half_gamma_sq_div` and
  `Papers.arxiv_2603_21325.coulombHam_apply_eq_of_extAngHamOp_eig`.

### 6. Spurious `1/2` in the potential expansion of Eq. (34) (`dynCoul-archiv-final.tex:540`)

- **Printed statement**:
  `\Theta_E = \frac{r\pi^2}{2} - Er = \frac{rp^2}{2} + \sum_{i<j}\frac{g(g - s_{ij})r}{2(x_i - x_j)^2} - Er`
- **Discrepancy and sharp repair**:
  While the first equality `\Theta_E = \frac{r\pi^2}{2} - Er` matches `r(H_\gamma - E) + \gamma` and
  Eq. (4) (`dynCoul-archiv-final.tex:218–219`), expanding `\frac{r\pi^2}{2}` cancels the `1/2`
  against the coefficient `2g(g - s_{ij})` in `\pi^2`, leaving
  `\sum_{i<j} \frac{g(g - s_{ij})r}{(x_i - x_j)^2}` without the factor of `1/2` in the denominator.
- **Counterexample**: `Papers.arxiv_2603_21325.theta_printed_ne` (`N = 2, g = 2, E = -1/2`).
- **Repaired theorems**: `Papers.arxiv_2603_21325.equidistHam_eq_potential`,
  `Papers.arxiv_2603_21325.equidistHam_apply_of_bosonic`, and
  `Papers.arxiv_2603_21325.equidistHam_apply_of_fermionic`.

### 7. Exponent `(-1)^{\bar\sigma}` in Eq. (42) (`dynCoul-archiv-final.tex:626`)

- **Printed statement**:
  `A_\sigma = \frac{1}{2}x(\pi^2 + (-1)^{\bar\sigma}) - r p_r \pi` (`\sigma = 1, 2`, `\bar 1 = 2`, `\bar 2 = 1`)
- **Discrepancy and sharp repair**:
  From `A_{\sigma i} = \frac{x_i}{r} K_{\bar\sigma} - K_3 \pi_i` (Eq. (40), line `612`) and
  `K_\sigma = \frac{r}{2}(\pi^2 - (-1)^\sigma)` (Eq. (21), lines `416, 419`, i.e., `K_1` has `+1`
  and `K_2` has `-1`), substituting `K_{\bar\sigma}` gives `(-1)^\sigma` rather than `(-1)^{\bar\sigma}`:
  `A_\sigma = \frac{1}{2}x(\pi^2 + (-1)^\sigma) - r p_r \pi`.
- **Counterexamples**: `Papers.arxiv_2603_21325.asig1_printed_ne` (`\sigma = 1`) and
  `Papers.arxiv_2603_21325.asig2_printed_ne` (`\sigma = 2`).
- **Repaired theorems**: `Papers.arxiv_2603_21325.dynVec1_eq` and `Papers.arxiv_2603_21325.dynVec2_eq`.

### 8. Overall commutator sign in Eq. (50) (`dynCoul-archiv-final.tex:698`)

- **Printed statement**:
  `[L_{ij}, A_{\alpha k}] = \imath A_{\alpha i} S_{jk} - \imath A_{\alpha j} S_{ik}` (`\alpha = 1, 2, 3`)
- **Discrepancy and sharp repair**:
  As in Eq. (10), the bracket with `L_{ij}` carries the opposite overall sign:
  `[L_{ij}, A_{\alpha k}] = -\imath(A_{\alpha i} S_{jk} - A_{\alpha j} S_{ik})`.
- **Counterexample**: `Papers.arxiv_2603_21325.comLAs_printed_ne` (for every `\alpha \in \mathrm{Fin}\, 3`).
- **Repaired theorems**: `Papers.arxiv_2603_21325.commOp_dunklAngMomOp_dynVec`,
  `Papers.arxiv_2603_21325.commOp_dunklAngMomOp_dynVec1`,
  `Papers.arxiv_2603_21325.commOp_dunklAngMomOp_dynVec2`,
  `Papers.arxiv_2603_21325.commOp_dunklAngMomOp_dynGamma`.

### 9. Overall commutator signs in Eqs. (52) and (64) (`dynCoul-archiv-final.tex:742, 904`)

- **Printed statements**:
  `[\mathcal{L}_{ab}, \mathcal{L}_{cd}] = \imath(\mathcal{L}_{bc}\mathcal{S}_{ad} + \mathcal{L}_{ad}\mathcal{S}_{bc} - \mathcal{L}_{bd}\mathcal{S}_{ac} - \mathcal{L}_{ac}\mathcal{S}_{bd})` (`742`),
  and the identical sign pattern for `[\bar{\mathcal{L}}_{ab}, \bar{\mathcal{L}}_{cd}]` (`904`).
- **Discrepancy and sharp repair**:
  Consistent with Eq. (17) and all component blocks (Eqs. (22), (46),
  (47), (48), (49)), the unified bracket has the opposite sign:
  `[\mathcal{L}_{ab}, \mathcal{L}_{cd}] = \imath(\mathcal{L}_{ac}\mathcal{S}_{db} + \mathcal{L}_{bd}\mathcal{S}_{ca} - \mathcal{L}_{ad}\mathcal{S}_{cb} - \mathcal{L}_{bc}\mathcal{S}_{da})`,
  and likewise for `\bar{\mathcal{L}}_{ab}`.
- **Counterexamples**: `Papers.arxiv_2603_21325.comLLgen_printed_ne` and
  `Papers.arxiv_2603_21325.comLLgen_rot_printed_ne` (`N = 3, g = 1, E = -1/2`).
- **Repaired theorems**: `Papers.arxiv_2603_21325.commOp_dynGen` and
  `Papers.arxiv_2603_21325.commOp_rotDynGen`.

### 10. Sign of `\eta_{\alpha\alpha}` in Eq. (58) (`dynCoul-archiv-final.tex:830`)

- **Printed statement**:
  `A_\alpha^2 = K_\alpha^2 + \eta_{\alpha\alpha}\left(K^2 - S + \frac{N-1}{2}\right)`
- **Discrepancy and sharp repair**:
  Under the paper's Minkowski metric `\eta = \mathrm{diag}(+1, -1, -1)` (`dynCoul-archiv-final.tex:431`)
  and `K^2 = K_1^2 - K_2^2 - K_3^2` (Eq. (23)), unifying Eqs. (55)–(57)
  (`816, 819, 822`) gives `-\eta_{\alpha\alpha}` rather than `+\eta_{\alpha\alpha}`:
  `A_\alpha^2 = K_\alpha^2 - \eta_{\alpha\alpha}\left(K^2 - S + \frac{N-1}{2}\right)`.
- **Counterexample**: `Papers.arxiv_2603_21325.aalSq_printed_ne` (all `\alpha \in \mathrm{Fin}\, 3`).
- **Repaired theorem**: `Papers.arxiv_2603_21325.dynVecSqOp_eq`.

### 11. Signs of `(-1)^\sigma E` and `+ r p_r \pi` in Eq. (67) (`dynCoul-archiv-final.tex:922`)

- **Printed statement**:
  `\bar A_\sigma = \frac{1}{\sqrt{-2E}}\left[x\left(\frac{\pi^2}{2} + (-1)^\sigma E\right) + r p_r \pi\right]`
- **Discrepancy and sharp repair**:
  Rotating `A_{\sigma i} = \frac{x_i}{r} K_{\bar\sigma} - K_3 \pi_i` (Eq. (40)) by
  `\bar{\mathcal{L}}_{ab} = e^{-\imath\beta K_3} \mathcal{L}_{ab} e^{\imath\beta K_3}` leaves
  `x_i / r` and `K_3 = r p_r` invariant, scales `\pi_i` by `e^\beta = \frac{1}{\sqrt{-2E}}`,
  and replaces `K_{\bar\sigma}` with `\bar K_{\bar\sigma}` (Eq. (66), line `919`).
  The resulting operator has both `(-1)^{\bar\sigma} E` (i.e., `+E` for `\sigma = 1` and `-E` for
  `\sigma = 2`) and `- r p_r \pi`:
  `\bar A_\sigma = \frac{1}{\sqrt{-2E}}\left[x\left(\frac{\pi^2}{2} + (-1)^{\bar\sigma} E\right) - r p_r \pi\right]`.
- **Counterexamples**: `Papers.arxiv_2603_21325.bA1_printed_ne` and
  `Papers.arxiv_2603_21325.bA2_printed_ne` refute the literal printed formula;
  `bA1_partial_radMom_ne`, `bA2_partial_radMom_ne`, `bA1_partial_energy_ne`, and
  `bA2_partial_energy_ne` verify that correcting only one of the two signs still fails.
- **Repaired theorems**: `Papers.arxiv_2603_21325.rotDynVec1_eq` and `Papers.arxiv_2603_21325.rotDynVec2_eq`.

### 12. Duplicated `l +` term in Eq. (98) (`dynCoul-archiv-final.tex:1170`)

- **Printed statement**:
  `n = l + k_1 + k_2 + \sum_{i=3}^N i k_i + 1`
- **Discrepancy and sharp repair**:
  Since the bosonic orbital quantum number is `l = k_1 + \sum_{i=3}^N i k_i` (Eq. (92), line `1124`)
  and `n = l + k_2 + 1` (Eq. (84), line `1059`, with `k = k_2`), substituting Eq. (92) into
  Eq. (84) yields `n = k_1 + k_2 + \sum_{i=3}^N i k_i + 1`, without the extra `l +`.
- **Counterexamples**: `Papers.arxiv_2603_21325.nsym_printed_ne_principalQuantum` (for all `k` with
  `l \neq 0`) and `Papers.arxiv_2603_21325.nsym_printed_counterexample` (`N = 2, k = (1, 0)`).
- **Repaired definitions and theorems**: `Papers.arxiv_2603_21325.symPrincipalQuantum`,
  `Papers.arxiv_2603_21325.symPrincipalQuantum_eq_sum`,
  `Papers.arxiv_2603_21325.coulombHam_symWaveFunIndexed`, and
  `Papers.arxiv_2603_21325.equidistHam_symWaveFunIndexed`.

### 13. Intermediate typographical discrepancies in Appendices A and B (`dynCoul-archiv-final.tex:1470, 1496, 1595`)

- **Appendix A line `1470` (Eq. (A6))**: Printed `r[\pi_i, r]\pi_j - r[\pi_j, r]\pi_j`
  repeats `\pi_j` in the second term instead of `\pi_i`; refuted in
  `Papers.arxiv_2603_21325.appA_comGG_printed_ne` (`N = 2, g = 1`), with the final identity
  Eq. (48) proved in `commOp_dynGamma_dynGamma`.
- **Appendix A line `1496`**: Printed `A_{\sigma i} = x_i b_{\bar\sigma} + K_3 \pi_i` writes `+ K_3 \pi_i`
  instead of `- K_3 \pi_i` (as defined in Eq. (40), line `612`; line `1527` also expands
  with `+ K_3 \pi_i` as `+[K_3\pi_i, x_j b_{\bar\sigma_2}] - [K_3\pi_j, x_i b_{\bar\sigma_1}]`,
  while lines `1531–1534` evaluate using `- K_3 \pi_i`); refuted in `appA_asig1_printed_ne` and
  `appA_asig2_printed_ne`, and proved in `dynVec1_eq_bOp`, `dynVec2_eq_bOp`.
- **Appendix B line `1595` (Eq. (B6))**: Substituting `\frac{2}{r} K_{\bar\sigma} = \pi^2 + (-1)^\sigma`
  into `\frac{2}{r} \imath K_3(\imath K_3 - 1) K_{\bar\sigma}` gives
  `+\imath K_3(\imath K_3 + 1)(\pi^2 + (-1)^\sigma)`, whereas line `1595` writes
  `-\imath K_3(\imath K_3 + 1)(\pi^2 + (-1)^{\bar\sigma})`; refuted in `appB_asq1_printed_ne`, with
  the resulting vector-square identities Eqs. (55)–(56) proved in `dynVec1SqOp_eq` and
  `dynVec2SqOp_eq`.
