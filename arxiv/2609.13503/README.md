# Formalization of *A Kinetic Energy Preserving and Entropy Conserving Two-Point Flux for Multi-species Compressible Flow*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Sai Shruthi Srinivasan, Siva Nadarajah
- **Preprint**: `arXiv:2609.13503v2` (https://arxiv.org/abs/2609.13503)
- **Lean umbrella**: `Papers.arxiv_2609_13503` (`Papers/arxiv_2609_13503.lean`)

## Scope

This formalization proves all analytical definitions, algebraic derivations, conservation and preservation properties, uniqueness results, and remarks in `arXiv:2609.13503v2` (`main.tex` and its `\input`ed sections) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or external megatheorems.

- **Formalized**:
  - Section 1 (`introduction.tex`): multi-species compressible Euler conservative state and physical flux, ideal/calorically perfect gas thermodynamics, entropy variables and Tadmor entropy potential, the Chandrashekar ($\mathbf{f}^{\text{MS}_{\text{CH}}}$), Ismail–Roe ($\mathbf{f}^{\text{MS}_{\text{EC}}}$), and Kennedy–Gruber ($\mathbf{f}^{\text{MS}_{\text{KG}}}$) multi-species two-point fluxes, and Remarks 1 and 2 (EC vs. Jameson KEP analysis).
  - Section 2 (`flux-derivation.tex`): Chandrashekar jump-variable Tadmor shuffle expansion, substitution of fixed Jameson density and momentum components, unsimplified Eq. (17) energy flux, the pressure–temperature jump simplification identity, the final calorically perfect gas EC/KEP flux $\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}$ (Eq. 18) with consistency, symmetry, Tadmor EC, Jameson KEP, uniqueness, bridge to `NumericalAnalysis.SummationByParts.IsEntropyConservativeFlux` on conservative states, and single-species reduction to Ranocha's flux.
  - Subsection 2.1 (`flux-derivation.tex:60-82`): thermally perfect gas (TPG) polynomial temperature averaging operators $f_1, \dots, f_5$, TPG thermodynamics and entropy variables, and the TPG EC/KEP flux $\mathbf{f}^{\text{MS}_{\text{EC/KEP}}, \text{TPG}}$ (Eq. 19) with consistency, symmetry, TPG Tadmor EC, and Jameson KEP.
  - Section 3 (`results.tex:3-75`): analytical convective CFL time-step formulas (Eq. 20), 2- and 3-species density-pulse advection and inviscid Taylor–Green vortex initializations, and concrete 2- and 3-species non-vacuity witnesses.
- **Outside formal proof scope**: Empirical numerical simulation plots and timestep convergence tables in Section 3 (Figs. 1–5 and Table 1, produced by a nonlinearly-stable flux reconstruction solver) and prose-only conclusion remarks (`conclusion.tex`).
- **Formalization Notes**: Two localized typographical discrepancies in the printed flux formulas (Eq. 16 in `introduction.tex:125` and Eq. 19 in `flux-derivation.tex:68`) are documented with concrete counterexamples and repaired formulations in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2609_13503.lean` | Public umbrella re-exporting all six paper modules. |
| `Papers/arxiv_2609_13503/Thermodynamics.lean` | Two-point jump/mean/product identities, `msVec` packing on `Fin (s + 3) → ℝ`, multi-species ideal/CPG thermodynamics, entropy variables and potential, and the Chandrashekar jump-variable Tadmor shuffle expansion. |
| `Papers/arxiv_2609_13503/LiteratureFluxes.lean` | Multi-species Chandrashekar and Ismail–Roe entropy-conserving fluxes; consistency, symmetry, EC, and failure of Jameson KEP; and Remark 1. |
| `Papers/arxiv_2609_13503/KennedyGruberFlux.lean` | Multi-species Kennedy–Gruber flux, Remark 2, Eq. (16) diagonal-consistency counterexample, and repaired consistent KG flux (`msKgConsistentFlux`) with full consistency, symmetry, KEP, and non-EC proofs. |
| `Papers/arxiv_2609_13503/EcKepFlux.lean` | Section 2 derivation of $\mathbf{f}^{\text{MS}_{\text{EC/KEP}}}$ (Eqs. 17–18), pressure–temperature jump simplification, consistency, symmetry, EC, KEP, uniqueness, conservative-variable recovery and `IsEntropyConservativeFlux` compatibility, and Ranocha single-species reduction. |
| `Papers/arxiv_2609_13503/ThermallyPerfectFlux.lean` | Subsection 2.1 temperature averaging operators $f_1, \dots, f_5$, TPG thermodynamics, verbatim and repaired Eq. (19) TPG fluxes, CPG reduction, consistency, symmetry, EC, KEP, and single-/two-species errata counterexamples. |
| `Papers/arxiv_2609_13503/TestCases.lean` | Section 3 CFL formulas (Eq. 20), 2- and 3-species density-pulse and Taylor–Green vortex initializations, and 2- and 3-species non-vacuity witnesses. |

## Source & Attribution

- **Title**: *A Kinetic Energy Preserving and Entropy Conserving Two-Point Flux for Multi-species Compressible Flow*
- **Author(s)**: Sai Shruthi Srinivasan, Siva Nadarajah
- **Copyright**: Copyright © 2026 Sai Shruthi Srinivasan, Siva Nadarajah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13503 (`arXiv:2609.13503v2`); arXiv physics.flu-dyn (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records two localized typographical discrepancies found in the compiled LaTeX source of Sai Shruthi Srinivasan and Siva Nadarajah, *A Kinetic Energy Preserving and Entropy Conserving Two-Point Flux for Multi-species Compressible Flow* (`arXiv:2609.13503v2`), together with the formally verified counterexamples and repairs proved under standard Lean axioms.

### 1. Omitted $+(\bar{v})^2$ Term in Thermally Perfect Gas Energy Flux (Subsection 2.1, Eq. 19)

- **Location**: `flux-derivation.tex:68` (Eq. 19, energy component $f_3$ of $\mathbf{f}^{\text{MS}_{\text{EC/KEP}}, \text{TPG}}$).
- **Discrepancy**: In the calorically perfect gas flux Eq. (18) (`flux-derivation.tex:52`), expanding $\bar{v} f_2 = \bar{v}^2 f_1 + \overline{P}\bar{v}$ moves the kinetic-energy contribution $+(\bar{v})^2$ inside the species sum, yielding $-\frac{1}{2}\overline{v^2} + (\bar{v})^2$ (which equals $+\frac{1}{2}v^2$ on identical states). In the thermally perfect gas formula Eq. (19) (`flux-derivation.tex:68`), the $+(\bar{v})^2$ term is omitted inside the species sum while $\bar{v} f_2$ is replaced by $\overline{P}\bar{v} - \frac{1}{4}[P][v]$, leaving only $-\frac{1}{2}\overline{v^2}$.
- **Formal counterexample**:
  - `Papers.arxiv_2609_13503.tpgTadmorShuffleResidual_msEcKepTpgFluxVerbatim` proves that the verbatim printed formula (`msEcKepTpgFluxVerbatim`) has exact TPG Tadmor shuffle residual $[1/T](\bar{v})^2 f_\rho^{\mathrm{num}}$.
  - `Papers.arxiv_2609_13503.msEcKepTpgFluxVerbatim_errata_counterexample` (single-species) and `Papers.arxiv_2609_13503.msEcKepTpgFluxVerbatim_twoSpecies_errata_counterexample` (non-degenerate 2-species mixture with nonzero polynomial specific-heat coefficients $a_{p,k}$, $T_L = 300$, $T_R = 350$, $v_L = 100$, $v_R = 120$) prove that `msEcKepTpgFluxVerbatim` violates both `SatisfiesTpgTadmorShuffle` and diagonal consistency with `tpgEulerPhysicalFlux` (differing on identical states by $-\rho v^3$).
- **Repair**: Restoring $+(\bar{v})^2$ inside the species sum gives `Papers.arxiv_2609_13503.msEcKepTpgFlux`, which reduces to the calorically perfect gas Eq. (18) flux when $a_{p,k} = 0$ (`msEcKepTpgFlux_zero_poly_eq_msEcKepFlux`) and satisfies diagonal consistency (`msEcKepTpgFlux_self`), symmetry (`msEcKepTpgFlux_symm`), TPG Tadmor entropy conservation (`satisfiesTpgTadmorShuffle_msEcKepTpgFlux`), and Jameson kinetic energy preservation (`satisfiesJamesonKEP_msEcKepTpgFlux`).

### 2. Printed Kennedy–Gruber Energy Flux Component (Section 1, Eq. 16)

- **Location**: `introduction.tex:125` (Eq. 16, energy component $f_3$ of $\mathbf{f}^{\text{MS}_{\text{KG}}}$).
- **Discrepancy**: Eq. (16) prints $f_3 = \overline{\rho}(\overline{e} + \overline{P})\bar{v}$, which omits the kinetic-energy contribution $\frac{1}{2}\rho v^2$ and multiplies $\overline{P}$ by $\overline{\rho}$. On identical states $(\rho, v, T)$, this evaluates to $\rho(e + P)v$ rather than the physical Euler energy flux $(\rho e + \frac{1}{2}\rho v^2 + P)v$ (`introduction.tex:6`).
- **Formal counterexample**: `Papers.arxiv_2609_13503.msKgFlux_not_consistent_counterexample` exhibits a concrete 2-species admissible state ($\rho = (1, 1)$, $v = 1$, $T = 1$, $e_0 = (0, 0)$, $c_v = (1, 1)$, $r = (1, 1)$) on which the verbatim printed `msKgFlux` fails diagonal consistency (`msKgFlux ... ≠ eulerPhysicalFlux ...`).
- **Repair and downstream invariance**: Replacing $f_3$ by the standard Kennedy–Gruber energy flux $\overline{\rho}(\overline{e} + \frac{1}{2}(\bar{v})^2)\bar{v} + \overline{P}\bar{v}$ (`Papers.arxiv_2609_13503.msKgConsistentFlux`) restores diagonal consistency (`msKgConsistentFlux_self`, `isConsistentFlux_msKgConsistentFlux`) and symmetry (`msKgConsistentFlux_symm`, `isSymmetricFlux_msKgConsistentFlux`). Because the momentum component $f_2$ is unchanged and the isothermal contact-wave non-EC proof is independent of $f_3$, Remark 2 (universal Jameson KEP and failure of Tadmor entropy conservation across arbitrary species counts and positive $r_k$) holds for both the verbatim `msKgFlux` (`Papers.arxiv_2609_13503.remark_two_kg_kep_not_ec`) and the consistent `msKgConsistentFlux` (`Papers.arxiv_2609_13503.remark_two_kgConsistent_kep_not_ec`).
