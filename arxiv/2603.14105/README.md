# Vacuum Wannier Functions for First-Principles Scattering and Photoemission

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the analytic mathematical theory in
Tyler Wu and Tomás Arias, *"Vacuum Wannier Functions for First-Principles Scattering and
Photoemission"* (`arXiv:2603.14105v1`), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Vacuum Wannier Functions for First-Principles Scattering and Photoemission*
- **Author(s)**: Tyler Wu, Tomás Arias
- **Copyright**: Copyright © 2026 Tyler Wu, Tomás Arias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14105 (`arXiv:2603.14105v1`); arXiv cond-mat.mtrl-sci (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytic formulas, derivations, variational optimality arguments, Fourier representations,
orthonormality proofs, and projected-position diagonalization results in
`submission.tex` (`arXiv:2603.14105v1`) are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional
axioms.

The paper also discusses an open close-packed lattice ansatz for general $d$-dimensional
disentangled vacuum Wannier functions (supported by 3D fcc/hcp numerical relaxation tests) as well
as first-principles DFT/JDFTx slab calculations and plotted numerical spectra for graphene and
hexagonal boron nitride (Figs. 2–4); those empirical numerical benchmarks and DFT simulations lie
outside analytic mathematical formalization.

One algebraic factor omission found in Eq. (4) (`eq:sinc`, `submission.tex:169-172`) of
`arXiv:2603.14105v1` is documented and refuted with a compiling counterexample in
[Formalization Notes](#formalization-notes), alongside the normalized formula matching Eq. `eq:WR` proved in
[CanonicalSinc1D.lean](Papers/arxiv_2603_14105/CanonicalSinc1D.lean). (In Eq. (21), `submission.tex:291-294`, the
exponential inside the $\theta$-integral omits $\ell\Delta$, leaving the integer-shift equality
true via $\sin(\ell\pi) = 0$; [PositionLocalization1D.lean](Papers/arxiv_2603_14105/PositionLocalization1D.lean) proves
both the general-$\delta$ identity and Eq. (21) with the dimensionally consistent factor $\ell\Delta$
restored.)

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2603_14105.lean](Papers/arxiv_2603_14105/) | Umbrella re-exporting all six paper modules |
| [PhotoemissionModels.lean](Papers/arxiv_2603_14105/PhotoemissionModels.lean) | Effective-mass longitudinal spread $\sigma_{E_\mathrm{L}} = \frac{2}{3\sqrt{5}}E_{\mathrm{excess}}$, multi-band MTE estimate and Dowell–Schmerge $1/3$ limit, graphene/h-BN slope bounds, and inversion-symmetry selection rules across first-Born and full Born-series states |
| [CanonicalSinc1D.lean](Papers/arxiv_2603_14105/CanonicalSinc1D.lean) | 1D canonical sinc vacuum Wannier function (Fourier integral representation, $L^2(\mathbb{R})$ orthonormality via Plancherel, divergent second moment, and Eq. (4) (`eq:sinc`) erratum counterexample) |
| [CanonicalVacuumWannier.lean](Papers/arxiv_2603_14105/CanonicalVacuumWannier.lean) | Arbitrary-dimension $d$ multiband Bravais reconstruction $W_{\bm{\mathcal{R}}}$ (`eq:WR`), symmetric reciprocal-basis primitive cell `reducedBrillouinZone` (coinciding with the Wigner–Seitz first BZ on orthogonal lattices), product evaluation, $d = 1$ reduction to `canonicalSincWannier1D`, $L^2(\mathbb{R}^d)$ orthonormality, reduced Brillouin-zone boundary commutator vanishing, and real-space principal-value convergence of $\langle W_{\bm{\mathcal{R}}} \mid \hat{\bm{r}} \mid W_{\bm{\mathcal{R}}'} \rangle = \bm{\mathcal{R}}'\delta_{\bm{\mathcal{R}},\bm{\mathcal{R}}'}$ |
| [Disentanglement1D.lean](Papers/arxiv_2603_14105/Disentanglement1D.lean) | Plane-wave $\ell^2(\mathbb{Z},\mathbb{C})$ projector discontinuity at $k=0$, smooth two-state mixing ansatz `eq:mix`, $\Omega_I$ trace reduction, Euler–Lagrange commutator $[\partial_k^2 P_\theta, P_\theta] = 0 \iff \theta'' = 0$, interior $C^2$/$C^1$ uniqueness and global optimality witnessed by the clamped piecewise linear $\theta(k)$, and closed-form $W(x)$ with continuity, $O(1/x^2)$ decay, and finite variance |
| [MomentumWannier1D.lean](Papers/arxiv_2603_14105/MomentumWannier1D.lean) | Compactly supported piecewise-smooth $\widetilde{W}(q)$ and translates $\widetilde{W}_\ell(q)$, continuity, parity, link to `optimalMixingAngle`, shoulder derivatives $\partial_q \widetilde{W}$ and $\partial_q \widetilde{W}_\ell$, exact inverse Fourier inversion (Eq. (13)) to $W(x)$ and $W(x - \ell\Delta)$, exact forward Fourier transform (Eq. (14)), and derivative Fourier inversion |
| [PositionLocalization1D.lean](Papers/arxiv_2603_14105/PositionLocalization1D.lean) | Closed-form overlap (Eq. (17)) and momentum-space orthonormality $\langle m \mid n \rangle = \delta_{mn}$ (Eq. (18)), boundary-free integration by parts (`Regularity note`), shift identity, shoulder-integral reduction (Eq. (21) with dimensionally consistent phase $e^{i\frac{4k_0 \ell\Delta}{\pi}\theta}$), momentum-space diagonalization (Eq. (22)) and $\tilde{\Omega}_{\mathrm{off}} = 0$, and real-space Plancherel $L^2(\mathbb{R})$ orthonormality and position diagonalization for `disentangledWannier1D` |

## Formalization Notes

All notes below refer strictly to the compiled source `submission.tex`
of Tyler Wu and Tomás Arias, *"Vacuum Wannier Functions for First-Principles Scattering and
Photoemission"* (`arXiv:2603.14105v1`).

### 1. Normalization factor in 1D canonical sinc Wannier formula (Eq. (4) / `eq:sinc`, `submission.tex:169-172`)

In `submission.tex:169-172` (Eq. (4), `\eqref{eq:sinc}`), the manuscript writes:

$$W(x) = \sqrt{\frac{a}{2\pi}} \int_{-\pi/a}^{\pi/a} dk\, e^{ikx}
= \sqrt{\frac{a}{2\pi}} \frac{\sin(\pi x/a)}{x}.$$

Under the standing convention $a > 0$, evaluating the displayed integral gives
$\int_{-\pi/a}^{\pi/a} e^{ikx}\,dk = \frac{2\sin(\pi x/a)}{x}$ (with limit $\frac{2\pi}{a}$ at
$x = 0$), so $\sqrt{\frac{a}{2\pi}} \int_{-\pi/a}^{\pi/a} e^{ikx}\,dk
= \sqrt{\frac{2a}{\pi}}\,\frac{\sin(\pi x/a)}{x}$ rather than
$\sqrt{\frac{a}{2\pi}}\,\frac{\sin(\pi x/a)}{x}$ (missing a factor of $2$), and neither matches the
$L^2(\mathbb{R})$-normalized canonical sinc Wannier function
$W_a(x) = \frac{\sqrt{a}}{\pi}\frac{\sin(\pi x/a)}{x} = a^{-1/2}\mathrm{sinc}(\pi x/a)$
that follows from Eq. `eq:WR` (Eq. (6), `submission.tex:184`) for $d = 1, N_1 = 1$. In particular,
the displayed expression $W_{\mathrm{src}}(x) = \sqrt{\frac{a}{2\pi}}\frac{\sin(\pi x/a)}{x}$
satisfies $W_{\mathrm{src}}(x) = \sqrt{\pi/2}\,W_a(x)$ and has $L^2(\mathbb{R})$ norm squared
$\pi/2 \neq 1$.

- **Formal counterexample**: `Papers.arxiv_2603_14105.canonicalSincWannier1D_source_formula_erratum`
  in [CanonicalSinc1D.lean](Papers/arxiv_2603_14105/CanonicalSinc1D.lean) proves for every $a > 0$ that
  $W_{\mathrm{src}} = \sqrt{\pi/2}\,W_a$, $\int_{\mathbb{R}} W_{\mathrm{src}}(x)^2\,dx = \pi/2 \neq 1$,
  and $\sqrt{a/(2\pi)} \int_{-\pi/a}^{\pi/a} e^{ik \cdot 0}\,dk \neq W_{\mathrm{src}}(0)$.
- **Repaired formalization**: `canonicalSincWannier1D` and
  `canonicalSincWannier1D_eq_fourierIntegral` normalize with $\frac{\sqrt{a}}{2\pi}$ matching
  Eq. `eq:WR` and prove unit $L^2$ orthonormality in `canonicalSincWannier1D_orthonormal`.
