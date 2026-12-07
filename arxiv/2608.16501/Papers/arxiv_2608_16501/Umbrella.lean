module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, "Symmetry-Fixed Holonomies
   and Spectral Isolation in Two-Cycle Photonic Geometries A Square Parent Manifold for a Qubit
   and a Hexagonal Qutrit Manifold", arXiv:2608.16501 (v1), https://arxiv.org/abs/2608.16501,
   DOI: https://doi.org/10.3390/quantum8030088. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16501.DeterminantValues
public import Papers.arxiv_2608_16501.PhotonicDevice
public import Papers.arxiv_2608_16501.PhotonicDeviceSpectral
public import Papers.arxiv_2608_16501.PhotonicEncoding
public import Papers.arxiv_2608_16501.ShellsAndSplitting
public import Papers.arxiv_2608_16501.TwoIResponse

/-!
# Symmetry-Fixed Holonomies and Spectral Isolation in Two-Cycle Photonic Geometries

Top-level export module for the Lean 4 formalization of Michel Planat,
*Symmetry-Fixed Holonomies and Spectral Isolation in Two-Cycle Photonic Geometries: A Square
Parent Manifold for a Qubit and a Hexagonal Qutrit Manifold*, `arXiv:2608.16501v1`
(`Quantum Rep.` 2026, 8(3), 88; DOI: `10.3390/quantum8030088`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

- `Papers.arxiv_2608_16501.HolonomySpectrum`:
  Sections 1–2 (`eq:holonomy-variables`, `eq:torus-spectrum`, `prop:rectangular`, `prop:rational`,
  `rem:not-detectable`).
- `Papers.arxiv_2608_16501.LatticeUnits`:
  Section 3.1 (`thm:units`, `rem:delicate`).
- `Papers.arxiv_2608_16501.ThetaProduct`:
  Odd Jacobi theta function $\vartheta_1(\zeta \mid \tau)$, Jacobi triple product identity, and
  special values at $\tau = i$ and $\tau = \rho$.
- `Papers.arxiv_2608_16501.DeterminantResponse`:
  Section 3.2 and Remark 2.3 (`eq:determinant`, `rem:convention`, `thm:response`,
  `rem:not-detectable`).
- `Papers.arxiv_2608_16501.DeterminantValues`:
  Section 3.2 exact determinant values (`prop:square-value`, `prop:hex-value`, `rem:hex-value`).
- `Papers.arxiv_2608_16501.TwoIResponse`:
  Section 3.2 non-isotropy at $\tau = 2i$ (`rem:not-general`).
- `Papers.arxiv_2608_16501.ExceptionalDeepHoles`:
  Exact deep-hole classifications at $\tau = i$ and $\tau = \rho$ (`thm:units`, Part (ii)).
- `Papers.arxiv_2608_16501.ShellsAndSplitting`:
  Sections 4–5 and Appendices A–B (`tab:compare`, `eq:round-spectrum`, `prop:round`,
  `prop:splitting`, `eq:sharp-domain`, `rem:no-signature`).
- `Papers.arxiv_2608_16501.PhotonicEncoding`:
  Section 6 (`sec:qubit`, `rem:fricke`, `fig:cayley-node`).
- `Papers.arxiv_2608_16501.PhotonicDevice`:
  Section 7 and Appendix B (`sec:device`, `eq:device-hamiltonian`, `eq:square-device-spectrum`,
  `eq:triangular-device-spectrum`, `tab:device-numbers`, Lorentzian merging threshold, and
  certified $N = 8$, $j = 16\text{ GHz}$ bounds).
- `Papers.arxiv_2608_16501.PhotonicDeviceSpectral`:
  Section 7 Bloch-mode orthogonality, linear independence, spectral exhaustion, and triangular
  ground-state minimality, shell gap, and centroid average linkage.

## Formalization Notes

None.
-/
