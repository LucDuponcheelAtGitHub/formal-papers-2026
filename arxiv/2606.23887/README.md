# Weyl Orbit Particles (`arXiv:2606.23887`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Weyl orbit particles*
- **Author(s)**: Martin T. Luu
- **Copyright**: Copyright © 2026 Martin T. Luu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23887 (`arXiv:2606.23887v1`); DOI: https://doi.org/10.1088/1751-8121/ae02cd; J. Phys. A: Math. Theor. 58 (2025): 375201
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Source record*: compiled from `JPA-Toda-mathematics-revised.tex` (arXiv source archive for `arXiv:2606.23887` without a `vN` revision suffix, corresponding to *J. Phys. A: Math. Theor.* 58 (2025): 375201).

## Scope

All mathematical definitions, lemmas, theorems, examples, and counterexamples across Sections 1–3 and Figure 1 are formalized in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. Every abstract Carter–Weyl result is proved on `RootPairing ι ℂ M N` and specialized to any finite-dimensional simple complex Lie algebra `(L, H)` via `LieAlgebra.IsKilling.rootSystem H` and `TauCeti.rootInvariantForm`.

Two statement discrepancies identified in the source (`JPA-Toda-mathematics-revised.tex:359,424,434` and `JPA-Toda-mathematics-revised.tex:87,560-576`) are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2606_23887/Errata.lean). Specifically:
1. For even $n \ge 2$, the reflection $r_\beta$ belongs to the $\sigma_-$ bipartition factor ($c_\beta = (-1)^{n+1}$, i.e. $c_\beta = -1$ for even $n$) so that same-sign Carter roots remain mutually orthogonal.
2. While the second eigenspace basis vector $\Lambda_2$ ($2\mathbf{v}_2$, $D_{2n}(a_{n-1})_{\mathbf{II}}$) takes Weyl-orbit value `1` on the $2n$ orbits $\alpha_n, \beta, \eta_i, \nu_i$, its exact spectrum across all $4n - 2$ orbits is `Multiset.replicate (n - 1) 0 + Multiset.replicate (2 * n) 1 + typeDTwoSinMultiset n` (`2\sin(m\pi/(2n))` for $1 \le m \le n - 1$); furthermore, no $e^{i\pi/n}$-eigenvector of any conjugate $\sigma' = \mu \sigma \mu^{-1}$ ($n \ge 2$) can have constant nonzero orbit value across all roots.

Section 1 physical Lagrangian background, experimental motivation, and the Figure 1 Coxeter $D_{14}$ comparison curve (cited from earlier Toda literature) are outside the formal scope of this repository; all 26 plotted points of $D_{14}(a_6)_{\mathbf{I}}$ in Figure 1 are verified formally, and Carter's reflection-length lemmas and the 2-dimensional eigenspace of $D_{2n}(a_{n-1})$ are proved directly from first principles.

## Section-to-Module Mapping

| Source section / item (`JPA-Toda-mathematics-revised.tex`) | Module(s) | Key Lean declarations (`Papers.arxiv_2606_23887.*`) |
| :--- | :--- | :--- |
| §1–2, Question `\ref{main-question}` (L107–112) | [`CarterLength.lean`](Papers/arxiv_2606_23887/CarterLength.lean) | `weylOrbitValue`, `weylOrbitValue_weylGroupToPerm_smul`, `weylOrbitValue_conj` |
| §2, Reflection length & Carter Lemmas 2–3 (L115–125,264) | [`CarterLength.lean`](Papers/arxiv_2606_23887/CarterLength.lean) | `weylReflectionLength`, `weylReflectionLength_eq_finrank_range`, `one_notMem_eigenspace_of_weylReflectionLength_eq`, `linearIndependent_of_listProd_ofIdx_eq` |
| §2, Carter roots, matrix $K$, Eqs. `(\ref{opposite-equation})`–`(\ref{square-equation})` (L119–150,180–244) | [`CarterWeyl.lean`](Papers/arxiv_2606_23887/CarterWeyl.lean) | `CarterRoots`, `CarterRoots.carterMatrix`, `CarterRoots.admissibleWeight`, `CarterRoots.isDottedCarterEdge`, `CarterRoots.sigmaPlus_add_sigmaMinus_sq`, `CarterRoots.basis` |
| §2, Theorem `\ref{Carter-Weyl-theorem}` (ii) & Eqs. `(\ref{partial-signed-equatio})`–`(\ref{M-equation})` (L137–140,201–239,266–272) | [`CarterWeylCorrespondence.lean`](Papers/arxiv_2606_23887/CarterWeylCorrespondence.lean) | `CarterRoots.qPlus`, `CarterRoots.qMinus`, `CarterRoots.carterWeylFun`, `CarterRoots.carterWeylFun_mem_eigenspace_iff`, `CarterRoots.carterWeyl_eigenspaceEquiv` |
| §2, Theorem `\ref{Carter-Weyl-theorem}` (i), Corollary `\ref{main-corollary}`, Lie specialization (L127–136,240–290) | [`CarterWeylSpectrum.lean`](Papers/arxiv_2606_23887/CarterWeylSpectrum.lean) | `CarterRoots.carterWeyl_spectrum`, `CarterRoots.carterWeyl_pairing`, `CarterRoots.carterWeyl_pairing_scaled`, `CarterRoots.weylOrbitValue_carterWeyl_scaled`, `lieAlgebra_carterWeyl_spectrum`, `lieAlgebra_carterWeyl_eigenspaceEquiv`, `lieAlgebra_carterWeyl_pairing_scaled` |
| §2, $E_6(a_1)$ examples & 8 orbits (L151–174,300–349) | [`E6Example.lean`](Papers/arxiv_2606_23887/E6Example.lean) | `e6RootSystem`, `e6Sigma1`, `e6Sigma2`, `e6Sigma2_eq_conj_e6Sigma1`, `e6CarterRoots1`, `e6Sigma1_alpha2_same_orbit_neg_alpha4`, `e6CarterRoots2`, `e6OrbitRep_natCard_quotient`, `e6CarterRoots2_distinct_orbits` |
| §3, $D_{2n}$ root system, $\beta$, $\sigma = \sigma_+ \sigma_-$ (L356–365,424–427) | [`TypeDSetup.lean`](Papers/arxiv_2606_23887/TypeDSetup.lean) | `typeDRootSystem`, `typeDSimpleIdx`, `typeDBeta`, `typeDBeta_root_eq_sum`, `typeDSigma` |
| §3, Lemma `\ref{orbit-lemma}` (signed permutations, cycle decomposition $\sigma = \sigma_1 \sigma_2$, $\mathrm{ord}(\sigma) = 2n$, $4n - 2$ distinct orbits) (L356–417) | [`TypeDSignedPerm.lean`](Papers/arxiv_2606_23887/TypeDSignedPerm.lean), [`TypeDCycleDecomp.lean`](Papers/arxiv_2606_23887/TypeDCycleDecomp.lean), [`TypeDCycleOrbits.lean`](Papers/arxiv_2606_23887/TypeDCycleOrbits.lean) | `signedPermToRootPerm`, `typeDCycle1`, `typeDCycle2`, `weylGroupToPerm_typeDSigma_eq`, `orderOf_typeDSigma`, `typeDEta`, `typeDNu`, `typeDOrbitRep`, `typeDOrbitRep_injective_orbits`, `typeDOrbitRepEquivQuotient` |
| §3, Repaired Carter roots, Carter matrix $K$, eigenvectors $\mathbf{v}_1, \mathbf{v}_2$, 2D eigenspace (L423–482) | [`TypeDCarterMatrix.lean`](Papers/arxiv_2606_23887/TypeDCarterMatrix.lean), [`TypeDCarterEigenspace.lean`](Papers/arxiv_2606_23887/TypeDCarterEigenspace.lean) | `typeDSigma_weylReflectionLength`, `typeDCarterRoots`, `typeDCarterRoots_carterMatrix_apply`, `typeDV1`, `typeDV2`, `typeDKBasis`, `typeDSigmaEigenspaceBasis`, `typeDSigma_eigenspace_finrank` |
| §1 & §3, Theorem `\ref{type-D-theorem}` (repaired) & Figure 1 ($D_{14}(a_6)_{\mathbf{I}}$) (L77–90,421–423,482–637) | [`TypeDPairings.lean`](Papers/arxiv_2606_23887/TypeDPairings.lean), [`TypeDLambda2Pairings.lean`](Papers/arxiv_2606_23887/TypeDLambda2Pairings.lean), [`TypeDSpectrum.lean`](Papers/arxiv_2606_23887/TypeDSpectrum.lean) | `typeDLambda1`, `typeDLambda2`, `typeDOrbitSpectrum_typeDLambda1`, `typeDOrbitSpectrum_typeDLambda2`, `typeDSigmaConjBasis`, `typeD_conjugate_spectrum`, `fig1PlottedValue`, `fig1_normalized_spectrum_match` |
| Source discrepancies & counterexamples (L87,359,434,560–576) | [`Errata.lean`](Papers/arxiv_2606_23887/Errata.lean) | `typeD_naive_isPlus_no_carterRoots`, `typeD_naive_lambda2_not_mem_eigenspace`, `typeDLambda2_not_constant_one`, `typeD_no_constant_orbitValue`, `typeD_no_unit_orbitSpectrum` |

## Verification

Build the umbrella module and inspect axiom dependencies on a clean Lean toolchain via:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2606_23887'
```

## Formalization Notes

This document records two statement discrepancies in the compiled source
`JPA-Toda-mathematics-revised.tex` of Martin T. Luu,
*Weyl orbit particles* (`arXiv:2606.23887`, DOI: `10.1088/1751-8121/ae02cd`,
*J. Phys. A: Math. Theor.* 58 (2025): 375201), together with compiling Lean 4 counterexamples
on canonical complex type-$D_{2n}$ root-system carriers (`typeDRootSystem n hn`, $n \ge 2$) and
repaired formal statements proved under standard Lean axioms.

---

### 1. Bipartition Sign $c_\beta$ for Even $n \ge 2$

- **Compiled source location**: `JPA-Toda-mathematics-revised.tex:359,424,434` (`arXiv:2606.23887`).
- **Source statement**: In Section 3, the Weyl group element is written $\sigma = \sigma_+ \sigma_-$
  with $\sigma_+ = r_{\alpha_1} r_{\alpha_3} \cdots r_{\alpha_{2n-1}} r_\beta$ and
  $\sigma_- = r_{\alpha_2} r_{\alpha_4} \cdots r_{\alpha_{2n-2}}$, and at line 434 the Carter-root
  bipartition sign is specified by setting $c_i = +1$ for roots appearing in $\sigma_+$ and
  $c_i = -1$ for roots appearing in $\sigma_-$, which assigns $c_\beta = +1$ for every $n \ge 2$.
- **Discrepancy**: For the Carter–Weyl correspondence (Theorem `\ref{Carter-Weyl-theorem}`) to
  apply, same-sign Carter roots must be pairwise orthogonal so that the factors $\sigma_+$ and
  $\sigma_-$ consist of commuting reflections. In 1-based Bourbaki coordinates for $D_{2n}$,
  $\beta = e_n + e_{n+1}$ while $\alpha_i = e_i - e_{i+1}$ for $1 \le i \le 2n - 1$, so
  $\beta \cdot \alpha_{n-1} = -1 \ne 0$ and $\beta \cdot \alpha_{n+1} = 1 \ne 0$. When $n \ge 2$
  is even, $n - 1$ and $n + 1$ are both odd, so $\alpha_{n-1}$ and $\alpha_{n+1}$ carry $c_i = +1$
  while $\beta$ is orthogonal instead to every even-indexed simple root $\alpha_2, \alpha_4, \dots,
  \alpha_{2n-2}$ in $\sigma_-$. Consequently, $r_\beta$ commutes with $\sigma_-$, leaving the
  product element $\sigma = \sigma_+ \sigma_-$ unchanged as a Weyl group element, while the valid
  orthogonal bipartition requires $c_\beta = (-1)^{n+1}$ (namely $c_\beta = +1$ for odd $n$ and
  $c_\beta = -1$ for even $n$). Keeping $c_\beta = +1$ on even $n$ both violates orthogonality
  and causes the Carter–Weyl formula built from $2\mathbf{v}_2$ to fail to lie in the
  $e^{i\pi / n}$-eigenspace of $\sigma$ (since its $\beta$-component carries the wrong sign in
  $e^{c_\beta i \theta / 4}$).
- **Lean counterexample** ([`Errata.lean`](Papers/arxiv_2606_23887/Errata.lean)):
  - `typeD_naive_isPlus_not_ortho`: for every even $n \ge 2$, the naive assignment
    `typeDCarterNaiveIsPlus` gives $\beta$ and $\alpha_{n-1}, \alpha_{n+1}$ the same `+` sign while
    their pairings are `-1` and `1`.
  - `typeD_naive_isPlus_no_carterRoots`: no `CarterRoots (typeDRootSystem n hn) (typeDSigma n hn)`
    exists with `typeDCarterNaiveIsPlus` when $n \ge 2$ is even.
  - `typeD_naive_lambda2_not_mem_eigenspace`: for every even $n \ge 2$ and every
    `B : (typeDRootSystem n hn).InvariantForm`, `typeDNaiveLambda2 n hn B` does not lie in the
    $e^{i\pi / n}$-eigenspace of `typeDSigma n hn`.
  - `typeD_naive_counterexample_n_two`: concrete $n = 2$ ($D_4$) specialization on
    `typeDRootSystem 2` and `typeDDefaultInvariantForm 2`.
- **Repaired formalization** ([`TypeDCarterMatrix.lean`](Papers/arxiv_2606_23887/TypeDCarterMatrix.lean)):
  `typeDCarterRoots n hn` defines `typeDCarterIsPlus n i` at $\beta$ by `decide (n % 2 = 1)`
  (i.e. $c_\beta = (-1)^{n+1}$), proves orthogonality of same-sign roots and the exact Weyl-group
  factorization `prod_eq` (`typeDSigma n hn`) for all $n \ge 2$, and keeps all downstream $D_{2n}$
  eigenvalues and pairings exact.

---

### 2. Non-Constant Weyl-Orbit Spectrum for $\mathrm{D}_{2n}(a_{n-1})_{\mathbf{II}}$

- **Compiled source location**: `JPA-Toda-mathematics-revised.tex:87,560-576` (`arXiv:2606.23887`).
- **Source statement**: Theorem `\ref{type-D-theorem}` (table row at line 87) and the end of its
  proof (lines 560–576) state that the second basis vector $\mathrm{D}_{2n}(a_{n-1})_{\mathbf{II}}$
  (corresponding to $\mathbf{v}_2$, or $2\mathbf{v}_2$ after scaling) has constant Weyl-orbit
  spectrum $1 \times \mathbf{(4n - 2)}$.
- **Discrepancy**: Lines 560–576 evaluate $|\Lambda \cdot \gamma|$ on $\eta_{n-k}$ ($1 \le k \le n - 1$),
  $\nu_i$ ($2 \le i \le n - 1$), $\nu_0$, and, implicitly via the $\mathbf{v}_2$ entries equal to
  $1/2$, on $\alpha_n$ and $\beta$ — accounting for $2n$ of the $4n - 2$ orbits of Lemma
  `\ref{orbit-lemma}`, all of which indeed yield value `1` (after scaling by $2$). However, the
  remaining $2n - 2$ simple-root orbits from Lemma `\ref{orbit-lemma}` are omitted in that
  verification: the $n - 1$ roots $\alpha_1, \dots, \alpha_{n-1}$ correspond to the nonzero entries
  $2\sin(k\pi / (2n))$ of $2\mathbf{v}_2$ ($1 \le k \le n - 1$), while the $n - 1$ roots
  $\alpha_{n+1}, \dots, \alpha_{2n-1}$ correspond to its zero entries and yield `0`. Moreover, no
  vector $\Lambda$ in the 2-dimensional $e^{i\pi / n}$-eigenspace of any conjugate
  $\sigma' = \mu \sigma \mu^{-1}$ can have constant nonzero Weyl-orbit value across all roots.
- **Lean counterexample** ([`Errata.lean`](Papers/arxiv_2606_23887/Errata.lean)):
  - `typeDLambda2_not_constant_one`: for every $n \ge 2$ and every
    `B : (typeDRootSystem n hn).InvariantForm`, `typeDLambda2 n hn B` evaluates to `0` on
    $\alpha_{n+1}$ and `2 * Real.sin (Real.pi / (2 * n))` on $\alpha_1$, so its orbit spectrum is
    not `Multiset.replicate (4 * n - 2) 1`.
  - `typeDLambda2_counterexample_n_two`: concrete $n = 2$ ($D_4$) specialization on
    `typeDDefaultInvariantForm 2` (where the six orbit values of `typeDLambda2` are
    `[√2, 1, 0, 1, 1, 1]`).
  - `typeD_no_constant_orbitValue` and `typeD_no_unit_orbitSpectrum`: for every $n \ge 2$, every
    `B : (typeDRootSystem n hn).InvariantForm`, every $\mu$ in the Weyl group, and every
    $e^{i\pi / n}$-eigenvector $\Lambda$ of $\sigma' = \mu \sigma \mu^{-1}$, assuming constant
    orbit value `c` across all roots forces `c = 0` and `\Lambda = 0`; in particular, the
    intrinsic quotient spectrum `weylOrbitQuotientSpectrum` can never equal
    `Multiset.replicate (4 * n - 2) 1`.
- **Repaired formalization** ([`TypeDLambda2Pairings.lean`](Papers/arxiv_2606_23887/TypeDLambda2Pairings.lean),
  [`TypeDSpectrum.lean`](Papers/arxiv_2606_23887/TypeDSpectrum.lean)):
  `typeDOrbitSpectrum_typeDLambda2` and `typeD_conjugate_spectrum` establish the exact spectrum
  `Multiset.replicate (n - 1) 0 + Multiset.replicate (2 * n) 1 + typeDTwoSinMultiset n` for
  $\mathrm{D}_{2n}(a_{n-1})_{\mathbf{II}}$ across all $4n - 2$ orbits and for every conjugate
  $\sigma' = \mu \sigma \mu^{-1}$ (note also that `1` occurs with multiplicity $2n + 1$ when
  $3 \mid n$, since $2\sin(\pi / 6) = 1$, and $2n$ otherwise, as verified in
  `typeDOrbitSpectrum_typeDLambda2_count_one`).
