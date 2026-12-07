# A density-functional perspective on force fields (`arXiv:2604.25215v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Nan Sheng, *"A density-functional perspective on force fields"* (`arXiv:2604.25215v3`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A density-functional perspective on force fields*
- **Author(s)**: Nan Sheng
- **Copyright**: Copyright © 2026 Nan Sheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25215 (`arXiv:2604.25215v3`); arXiv physics.chem-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The formalization covers every definition, structural relation, variational duality identity, and derivative-hierarchy theorem in `main.tex` (`arXiv:2604.25215v3`):

1. **Nuclear configuration space, Coulomb potential map, and Born–Oppenheimer pullback** ([`Configuration.lean`](Papers/arxiv_2604_25215/Configuration.lean), Sections 2–4):
   - Nuclear configuration space $\mathcal{R} = (\mathbb{R}^3)^M$, open collision-free locus $\{R : \forall I \ne J,\, R_I \ne R_J\}$, scalar force fields $\mathcal{F} : \mathcal{R} \to \mathbb{R}$ (Definition 1), nuclear forces $F_{I,\alpha}(R) = -\partial \mathcal{F}(R) / \partial R_{I,\alpha}$, nuclear Hessians $H_{(I,\alpha),(J,\beta)}(R) = \partial^2 \mathcal{F}(R) / (\partial R_{I,\alpha}\partial R_{J,\beta})$, and Hessian symmetry for $C^2$ force fields.
   - Point-nuclear Coulomb potential $v_R(\mathbf{r}) = -\sum_{I=1}^M Z_I / \|\mathbf{r} - R_I\|$, configuration-to-potential map $\Phi(R) = v_R$, and rigorous proof of injectivity modulo charge-preserving permutation of identical nuclei on collision-free configurations via local pole asymptotics.
   - Nuclear–nuclear repulsion $V_{\mathrm{nn}}(R) = \sum_{I < J} Z_I Z_J / \|R_I - R_J\|$, Born–Oppenheimer pullback $E_{\mathrm{BO}}(R) = E[\Phi(R)] + V_{\mathrm{nn}}(R)$ ($E_{\mathrm{BO}} = \Phi^* E + V_{\mathrm{nn}}$), and explicit Fréchet and coordinate derivatives of $v_R(\mathbf{r})$ and $V_{\mathrm{nn}}(R)$ away from singularities.

2. **Density-functional formulation and Legendre–Fenchel duality** ([`Duality.lean`](Papers/arxiv_2604_25215/Duality.lean), Section 4):
   - Canonical spatial pairing $\langle v, \rho \rangle = \int v(\mathbf{r})\rho(\mathbf{r})\,\mathrm{d}\mathbf{r}$ on Lieb's Banach spaces $X_\rho = L^1(\Omega) \cap L^3(\Omega)$ and $X_v = L^\infty(\Omega) + L^{3/2}(\Omega)$, together with Hölder integrability of the pairing and the induced bilinear map on equivalence classes of almost-everywhere equal functions.
   - Constrained-search (Levy–Lieb) universal functional $F[\rho] = \inf_{\Gamma \mapsto \rho} \mathrm{Tr}(\Gamma(\hat{T} + \hat{W}))$ and two-step variational minimization identity.
   - Source-side concave energy functional $E[v] = \inf_\rho \{F[\rho] + \langle v, \rho \rangle\} = -F^*(-v)$ and Fenchel–Moreau biconjugacy $F[\rho] = \sup_v \{E[v] - \langle v, \rho \rangle\}$ for proper, convex, lower-semicontinuous universal functionals.
   - Concave superdifferential / convex subdifferential reciprocity $\rho \in \partial^+ E[v] \iff -v \in \partial F[\rho]$, and smooth functional-derivative identities $\delta E[v] / \delta v = \rho_v$ and $\delta F[\rho] / \delta \rho = -v$.

3. **First-, second-, and higher-order derivative hierarchy** ([`DerivativeHierarchy.lean`](Papers/arxiv_2604_25215/DerivativeHierarchy.lean), Sections 5–7):
   - Pullback observable convention $A_R := A_{v_R}$ and Fréchet chain rule for $E_{\mathrm{BO}} = \Phi^* E + V_{\mathrm{nn}}$.
   - First-order nuclear gradient and Hellmann–Feynman force formulas $F_{I,\alpha}(R) = -\int \rho_R(\mathbf{r}) \frac{\partial v_R(\mathbf{r})}{\partial R_{I,\alpha}}\,\mathrm{d}\mathbf{r} - \frac{\partial V_{\mathrm{nn}}(R)}{\partial R_{I,\alpha}}$ (both in general measure-integral form and specialized to point-nuclear Coulomb potentials).
   - Second-order density–density response operator $\chi_v = \delta^2 E[v] / \delta v^2$, symmetry on $C^2$ potentials, density response chain rule $\partial \rho_R(\mathbf{r}) / \partial R_{J,\beta} = \int \chi_R(\mathbf{r}, \mathbf{r}') \frac{\partial v_R(\mathbf{r}')}{\partial R_{J,\beta}}\,\mathrm{d}\mathbf{r}'$, intermediate nuclear Hessian identity, and full double-integral nuclear Hessian decomposition into two-point electronic response, potential-map curvature, and nuclear–nuclear repulsion.
   - Higher-order $C^n$ smoothness transfer along $\Phi$, Faà di Bruno expansion of $D^k(\Phi^* E)(R)$, and jet-invariance showing that for every $k \ge 1$, $D^k(\Phi^* E)(R)$ is uniquely determined by the potential-space response tower $\{\delta^m E[v_R] / \delta v^m\}_{1 \le m \le k}$ and potential-map geometry $\{D^m \Phi(R)\}_{1 \le m \le k}$.

4. **Concrete analytical realizations** ([`Examples.lean`](Papers/arxiv_2604_25215/Examples.lean)):
   - Non-degenerate heteronuclear diatomic configuration ($\mathrm{HeH}^+$, $M = 2$, $Z = (1, 2)$) verifying collision-free regularity, exact repulsion energy $2/a$, and repulsive force $2/a^2$.
   - Radial Slater $1s$ electron density $\rho_\alpha(\mathbf{r}) = \exp(-\alpha \|\mathbf{r}\|) \in L^1(\mathbb{R}^3) \cap L^3(\mathbb{R}^3)$ and softened Coulomb external potentials in $L^\infty(\mathbb{R}^3) + L^{3/2}(\mathbb{R}^3)$ with integrable spatial pairing.
   - Hilbert-space quadratic response DFT model coupled to a diatomic nuclear configuration verifying joint satisfiability of Legendre–Fenchel duality, subdifferential reciprocity, and closed-form first-order force and second-order Hessian formulas.

As in Section 9 (*Scope and limitations*) of the preprint, the formalization addresses the ground-state Born–Oppenheimer setting on collision-free configurations, keeping the nonsmooth Legendre–Fenchel subgradient regime and the regular Fréchet-differentiable derivative tower explicitly distinguished.

## Module & Source Correspondence

| Preprint item (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_2604_25215`) |
|:--- |:--- |:--- |
| Sec. 2, Def. 1, Eqs. `(3)`–`(4)` | [`Configuration.lean`](Papers/arxiv_2604_25215/Configuration.lean) | `NuclearConfig`, `IsCollisionFree`, `ForceField`, `nuclearForce`, `nuclearHessian`, `nuclearHessian_symm` |
| Sec. 3, Eqs. `(5)`–`(6)` & permutation uniqueness | [`Configuration.lean`](Papers/arxiv_2604_25215/Configuration.lean) | `coulombPotential`, `nuclearPotentialMap`, `coulombPotential_injective_up_to_perm`, `hasFDerivAt_coulombPotential_point`, `partial_coulombPotential_eq` |
| Sec. 4, Eqs. `(13)`–`(15)` | [`Configuration.lean`](Papers/arxiv_2604_25215/Configuration.lean) | `nuclearRepulsion`, `bornOppenheimerEnergy`, `bornOppenheimerEnergy_eq_pullback_add`, `hasFDerivAt_nuclearRepulsion`, `partial_nuclearRepulsion_eq` |
| Sec. 4, Eqs. `(7)`–`(8)` | [`Duality.lean`](Papers/arxiv_2604_25215/Duality.lean) | `spatialPairing`, `MemLiebDensitySpace`, `MemLiebPotentialSpace`, `integrable_mul_of_memLiebSpaces`, `liebPairingLinear` |
| Sec. 4, Eq. `(9)` | [`Duality.lean`](Papers/arxiv_2604_25215/Duality.lean) | `constrainedSearchFunctional`, `constrainedSearchFunctional_le_of_mapsTo`, `iInf_add_pairing_eq_iInf_constrainedSearchFunctional` |
| Sec. 4, Eqs. `(10)`–`(12)` | [`Duality.lean`](Papers/arxiv_2604_25215/Duality.lean) | `sourceEnergy`, `dualUniversalFunctional`, `dualUniversalFunctional_sourceEnergy_eq`, `superdifferential`, `mem_superdifferential_sourceEnergy_iff_neg_mem_subdifferential`, `hasFDerivAt_eq_pairing_of_mem_superdifferential`, `hasFDerivAt_eq_neg_pairing_of_neg_mem_subdifferential` |
| Sec. 5, Eqs. `(16)`–`(17)` | [`DerivativeHierarchy.lean`](Papers/arxiv_2604_25215/DerivativeHierarchy.lean) | `pullbackObservable`, `hasFDerivAt_bornOppenheimerEnergy`, `partial_bornOppenheimerEnergy_eq`, `nuclearForce_bornOppenheimerEnergy_eq`, `nuclearForce_bornOppenheimerEnergy_coulomb_eq` |
| Sec. 6, Eqs. `(18)`–`(21)` | [`DerivativeHierarchy.lean`](Papers/arxiv_2604_25215/DerivativeHierarchy.lean) | `responseOperator`, `fderiv_pullback_density_eq`, `nuclearHessian_bornOppenheimerEnergy_step1`, `nuclearHessian_bornOppenheimerEnergy_eq_operator`, `nuclearHessian_bornOppenheimerEnergy_eq_integral` |
| Sec. 7, Eq. `(22)` | [`DerivativeHierarchy.lean`](Papers/arxiv_2604_25215/DerivativeHierarchy.lean) | `higherResponseTensor`, `contDiffAt_bornOppenheimerEnergy`, `iteratedFDeriv_bornOppenheimerEnergy_eq`, `iteratedFDeriv_pullbackObservable_eq_taylorComp`, `iteratedFDeriv_pullbackObservable_congr_of_jet_eq` |
| Concrete realizations | [`Examples.lean`](Papers/arxiv_2604_25215/Examples.lean) | `diatomicConfig_isCollisionFree`, `memLiebDensitySpace_slaterDensity`, `integrable_softenedCoulomb_mul_slaterDensity`, `sourceEnergy_quadraticUniversal_eq`, `diatomic_quadraticDFT_force_and_hessian` |
