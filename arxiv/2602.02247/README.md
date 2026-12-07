# Formalization of `arXiv:2602.02247` — Energy Equation Derivation for the Shallow Water Linearized Moment Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor typographical discrepancies in the preliminary displays of Julian Koellermeier's preprint *"A new Energy Equation Derivation for the Shallow Water Linearized Moment Equations"* (`arXiv:2602.02247v1`, `ACOMEN2025_extended_abstract_accepted.tex`, submitted 2026-02-02, updated 2026-02-03), together with their repairs and compiling Lean 4 counterexamples on physical shallow-water states. The main SWLME energy derivation in Section 3 is completely unaffected and holds verbatim as written.

---

### 1. Upper Integration Limit in the Boussinesq Coefficient

- **Source Location**: `ACOMEN2025_extended_abstract_accepted.tex`, Section 1, Eq. (3) (lines 102–103), `arXiv:2602.02247v1`.
- **Source Statement**:
  $$\beta = \frac{1}{h u_m^2} \int_{b(t,x)}^{h(t,x)} u(t,x,z)^2 \, dz.$$
- **Note**: Throughout the paper, $h(t,x) > 0$ denotes the water depth (height) above the bottom topography $b(t,x)$, so that the scaled vertical variable $\zeta = \frac{z - b(t,x)}{h(t,x)}$ (Section 2) maps $z \in [b(t,x), b(t,x) + h(t,x)]$ onto $\zeta \in [0, 1]$. Using $h(t,x)$ instead of the free-surface elevation $b(t,x) + h(t,x)$ as the upper limit integrates over $[b(t,x), h(t,x)]$ rather than the physical water column $[b(t,x), b(t,x) + h(t,x)]$, causing $\beta$ to disagree with Remark 1 ($\beta = 1 + \sum_{i=1}^N \frac{1}{2i+1} \frac{u_i^2}{u_m^2}$) whenever $b(t,x) \neq 0$.
- **Lean Counterexample**: `Papers.arxiv_2602_02247.boussinesq_upper_limit_counterexample` in `Papers/arxiv_2602_02247/LegendreBoussinesq.lean` evaluates the literal `[b, h]` integral (`boussinesqCoeffRaw`) on the uniform physical velocity profile $(b, h, u_m, u_1) = (1, 2, 1, 0)$ ($N = 1$, $0 < h$, $u_m \neq 0$), obtaining $\beta_{\mathrm{raw}} = \frac{1}{2} \neq 1$.
- **Formalized statement**: Integrating over $[b(t,x), b(t,x) + h(t,x)]$ (`boussinesqCoeff`) restores exact agreement with Remark 1 (`boussinesqCoeff_momentVelocityProfile`).

---

### 2. Lower Summation Index in the Vertical Velocity Expansion

- **Source Location**: `ACOMEN2025_extended_abstract_accepted.tex`, Section 2, Eq. (4) (line 113), `arXiv:2602.02247v1`.
- **Source Statement**:
  $$u(t,x,z) = u_m(t,x) + \sum_{i=0}^N u_i(t,x) \phi_i\left(\frac{z - b(t,x)}{h(t,x)}\right).$$
- **Note**: The zeroth shifted Legendre polynomial on $[0, 1]$ is $\phi_0(\zeta) = 1$, which already corresponds to the depth-averaged velocity $u_m(t,x)$, and the accompanying sentence, Remark 1, and the $(N+2)$-equation moment systems all index the higher-order polynomial coefficients by $i = 1, \ldots, N$. Including an additional $i = 0$ term $u_0(t,x)\phi_0(\zeta) = u_0(t,x)$ shifts the depth average $\frac{1}{h}\int_b^{b+h} u(t,x,z)\,dz$ to $u_m(t,x) + u_0(t,x)$ and yields $\beta = \frac{(u_m + u_0)^2}{u_m^2} + \sum_{i=1}^N \frac{1}{2i+1}\frac{u_i^2}{u_m^2}$, disagreeing with Remark 1 whenever $u_0 \neq 0$ (even on flat topography $b = 0$).
- **Lean Counterexample**: `Papers.arxiv_2602_02247.moment_expansion_zero_index_counterexample` in `Papers/arxiv_2602_02247/LegendreBoussinesq.lean` evaluates `boussinesqCoeff` on the $0$-indexed expansion (`momentVelocityProfileRaw`) at $(b, h, u_m, u_0, u_1) = (0, 1, 1, 1, 0)$ ($N = 1$, $0 < h$, $u_m \neq 0$), obtaining $\beta = 4 \neq 1$.
- **Formalized statement**: Indexing the higher-order sum over $i \in \{1, \ldots, N\}$ (`momentVelocityProfile`) yields depth-averaging consistency (`integral_momentVelocityProfile_eq`) and the exact Boussinesq formula of Remark 1 (`boussinesqCoeff_momentVelocityProfile`).

## Source & Attribution

- **Title**: *A new Energy Equation Derivation for the Shallow Water Linearized Moment Equations*
- **Author(s)**: Julian Koellermeier
- **Copyright**: Copyright © 2026 Julian Koellermeier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.02247 (`arXiv:2602.02247v1`, `ACOMEN2025_extended_abstract_accepted.tex`, submitted 2026-02-02, updated 2026-02-03); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

This formalization covers all mathematical definitions, intermediate PDE transformations, orthogonality calculations, and energy conservation theorems of Julian Koellermeier's preprint *"A new Energy Equation Derivation for the Shallow Water Linearized Moment Equations"* (`arXiv:2602.02247`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s or custom axioms.

Specifically, the formalization establishes:

1. **1D Shallow Water Equations (SWE) Energy Conservation** (`Section 1`):
   For any differentiable solution $(h, u_m)$ of the 1D SWE with gravity $g$ and time-independent bottom topography $b(x)$,
   $$\partial_t\left(\frac{h u_m^2}{2} + g\frac{h^2}{2} + g h b\right) + \partial_x\left(\frac{h u_m^3}{2} + g h u_m (h + b)\right) = 0.$$
2. **Shifted Legendre Basis & Dynamic Boussinesq Coefficient** (`Sections 1–2`):
   Using the shifted Legendre polynomials $\phi_i(\zeta)$ on $[0, 1]$ ($\int_0^1 \phi_i(\zeta)\phi_j(\zeta)\,d\zeta = \frac{\delta_{ij}}{2i+1}$), any polynomial velocity expansion
   $$u(t,x,z) = u_m(t,x) + \sum_{i=1}^N u_i(t,x)\phi_i\!\left(\frac{z - b(t,x)}{h(t,x)}\right)$$
   has depth average $u_m$ and Boussinesq momentum correction coefficient
   $$\beta = \frac{1}{h u_m^2}\int_{b}^{b+h} u(z)^2\,dz = 1 + \sum_{i=1}^N \frac{1}{2i+1}\frac{u_i^2}{u_m^2} = 1 + \sum_{i=1}^N \frac{1}{2i+1}(Mu)_i^2.$$
   (Two minor preliminary display discrepancies in the source preprint—the upper integration limit $h$ instead of $b+h$ and lower summation index $i=0$ instead of $i=1$—are documented with compiling Lean counterexamples in `## Formalization Notes`.)
3. **SWME-to-SWLME Reduction & Step-by-Step Skew-Symmetric Energy Derivation** (`Sections 2–3`):
   - Equivalence of the Shallow Water Linearized Moment Equations (SWLME) with the zero-coupling specialization ($A_{ijk} = 0$, $B_{ijk} = 0$) of the Shallow Water Moment Equations (SWME), and reduction to SWE at $N = 0$.
   - Potential energy equation $(\mathrm{P}) = g(h+b)\cdot(\mathrm{C})$.
   - Free-surface gradient momentum reformulation $(\mathrm{M}')$, advective equation $(\mathrm{A}) = (\mathrm{M}') - u_m\cdot(\mathrm{C})$, skew-symmetric momentum equation $(\mathrm{S}) = \frac{1}{2}(\mathrm{A}) + \frac{1}{2}(\mathrm{M}')$, and mean kinetic energy equation $(\mathrm{K}) = u_m\cdot(\mathrm{S})$.
   - Alternative moment equation $(u_i')$, advective moment equation $(\mathrm{A}u_i) = (u_i') - u_i\cdot(\mathrm{C})$, skew-symmetric moment equation $(\mathrm{S}u_i) = \frac{1}{2}(\mathrm{A}u_i) + \frac{1}{2}(u_i')$, and weighted partial kinetic energy equations $(\mathrm{K}u_i)$.
   - Coupling flux recombination and total kinetic energy equation $(\mathrm{K}u) = (\mathrm{K}) + \sum_{i=1}^N (\mathrm{K}u_i)$, yielding the SWLME total energy conservation law $(\mathrm{E}) = (\mathrm{K}u) + (\mathrm{P})$:
     $$\partial_t\left(\frac{h u_m^2}{2} + \frac{h}{2}\sum_{i=1}^N \frac{u_i^2}{2i+1} + g\frac{h^2}{2} + g h b\right) + \partial_x\left(\frac{h u_m^3}{2} + \frac{3 h u_m}{2}\sum_{i=1}^N \frac{u_i^2}{2i+1} + g h u_m (h+b)\right) = 0.$$
4. **Convective & Entropy Variables, Convexity, and Non-Vacuous Witnesses** (`Section 3`):
   - Reformulation of total energy $e$ in convective variables $(h, q, r_i) = (h, h u_m, h u_i)$ and exact partial derivative proofs (`HasDerivAt` / `deriv`) for the entropy variables $q_1 = \partial_h e$, $q_2 = \partial_q e = u_m$, and $q_{u_i} = \partial_{r_i} e = \frac{u_i}{2i+1}$.
   - Exact contraction identity $q_1 \cdot (\mathrm{C}) + q_2 \cdot (\mathrm{M}) + \sum_{i=1}^N q_{u_i} \cdot (u_i) = \partial_t e + \partial_x f$ and the resulting alternative proof of total energy conservation.
   - Convexity of $e(h, q, r)$ on the physical half-space $h > 0$ for $g \ge 0$, plus two concrete classical $1$-moment SWLME solution witnesses (accelerating downslope shear flow on linear bed topography $b(x) = x$, and spatially varying steady flow with nonzero vertical moment $u_1$ on curved topography).

---

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2602_02247.lean` | Top-level umbrella module re-exporting all submodules |
| `Papers/arxiv_2602_02247/Defs.lean` | Space-time partial derivatives (`dt`, `dx`, `DiffTAt`, `DiffXAt`), SWE/SWME/SWLME predicates, shifted Legendre basis, energy densities/fluxes, convective energy, and entropy variables |
| `Papers/arxiv_2602_02247/LegendreBoussinesq.lean` | SWE energy conservation, `[0, 1]` shifted Legendre orthogonality, Boussinesq coefficient formula, formalization notes counterexamples, and $N = 0$ reductions |
| `Papers/arxiv_2602_02247/EnergyDerivation.lean` | Step-by-step skew-symmetric derivation of `(P)`, `(M')`, `(A)`, `(S)`, `(K)`, `(u_i')`, `(Au_i)`, `(Su_i)`, `(Ku_i)`, `(Ku)`, and `(E)` |
| `Papers/arxiv_2602_02247/EntropyVariables.lean` | Convective energy derivatives (`q_1`, `q_2`, `q_{u,i}`), entropy-multiplier energy conservation, convexity on `h > 0`, and non-vacuous classical SWLME witnesses |
| `## Formalization Notes` | Statement discrepancies identified in the source preprint with compiling Lean counterexamples |

---
