# Formalization of `arXiv:2610.29998v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Parameshwar R. Pasnoori**, *Generalized Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring Model* (`arXiv:2610.29998v1`).

## Formalization Notes

None.

Every equation and mathematical claim in `NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`) formalized in `Papers/arxiv_2610_29998/` is consistent and holds as stated under the paper's standing hypotheses (e.g., $\kappa \ne 0$, $m_* \ne 0$, $L > 0$, $0 < \mu < \pi$).

## Source & Attribution

- **Title**: *Generalized Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring Model*
- **Author(s)**: Parameshwar R. Pasnoori
- **Copyright**: Copyright © 2026 Parameshwar R. Pasnoori (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.29998 (`arXiv:2610.29998v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems and lemmas in `Papers.arxiv_2610_29998` (and the companion `PaperLib` special-function modules listed below) are proven under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no external axiomatized megatheorems, and no conditional conjecture hypotheses.

The formalization covers every mathematical definition, equation, derivation, and proof in Sections 2, 3.1–3.3, 4.1–4.3, and Appendix A of `NewversionMT_JHEP.tex`. Qualitative field-theoretic background and literature surveys (Introduction, operator bosonization prose and Figure 1 in Section 2, Section 4.4 and Figure 2, and Section 5 Conclusion/Outlook) are non-theorem prose and not encoded as ad-hoc operator postulates.

## Module Map

### Paper Modules (`Papers/arxiv_2610_29998/`)

- [`Papers/arxiv_2610_29998/Defs.lean`](Papers/arxiv_2610_29998/Defs.lean): Spinor components (`SpinorComp`), spectral convention (`muOfG0`), step functions (`heaviside`, `signStep`), null coordinates, exponential mass protocol (`expMass`), spectrally normalized and plane-wave spinors (`hatSpinor`, `planeWaveSpinor`, `windingPhaseP`, `staticSpinor`), massive-Thirring scalar S-matrix (`scalarSMatrix`), `qParam` / `rParam` / `rGParam` / `phiP`, and RG scaling exponents.
- [`Papers/arxiv_2610_29998/OneParticle.lean`](Papers/arxiv_2610_29998/OneParticle.lean): One-particle matrix/chiral Dirac PDEs, null-coordinate chain rule, derivation of `expMass` from compatibility of the smooth nonzero rapidity-factorized ansatz, direct compatibility verification, spatial winding & rapidity-lattice invariance, and the sine-Gordon RG / Hoare--Levine--Tseytlin Lax factorization correspondence (Sections 3.1–3.2).
- [`Papers/arxiv_2610_29998/TwoParticle.lean`](Papers/arxiv_2610_29998/TwoParticle.lean): Two-particle coordinate Bethe ansatz wavefunction, off-coincidence Dirac PDE, symmetric Bergknoff--Thacker contact jump equivalence with `scalarSMatrix`, finite-cutoff and analytically damped ($\mathrm{Re}\, z > 0$) periodic rapidity-lattice seam invariance, and discrete zero curvature (Sections 3.3.1–3.3.6).
- [`Papers/arxiv_2610_29998/StaticBetheLimit.lean`](Papers/arxiv_2610_29998/StaticBetheLimit.lean): Plane-wave normalization `planeWaveSpinor`, $\kappa \to 0$ pointwise limit to `staticSpinor`, verification of the static Dirac PDE, winding phase limit $P(\beta) \to e^{\mathrm{i}m_* L \sinh\beta}$, and two- and $N$-particle static Bethe equation limits (Section 3.3.7).
- [`Papers/arxiv_2610_29998/ScalarRecurrence.lean`](Papers/arxiv_2610_29998/ScalarRecurrence.lean): First-order scalar analytic difference equation $\Phi_p(\theta - p) = S_\mu(\theta)\Phi_p(\theta)$, Jackson $q$-gamma and Appendix A $r_g$ forms, $p < 0$ inverse recurrence, and periodic-multiplier constancy on fixed rapidity lattices (Section 4.1 & Appendix A).
- [`Papers/arxiv_2610_29998/NParticleCBA.lean`](Papers/arxiv_2610_29998/NParticleCBA.lean): $N$-particle configuration-space chamber indicators (`orderingIndicator`), total fermionic antisymmetry, open-chamber reduction, and off-coincidence $N$-particle free Dirac PDE (Section 4.2).
- [`Papers/arxiv_2610_29998/NParticleContact.lean`](Papers/arxiv_2610_29998/NParticleContact.lean): Adjacent two-particle coincidence limits and contact jump condition for `nParticlePsi` (Section 4.2).
- [`Papers/arxiv_2610_29998/CoxeterExchange.lean`](Papers/arxiv_2610_29998/CoxeterExchange.lean): Ordering-sector amplitudes (`orderingAmp`), adjacent exchange law, generation of $S_N$ by adjacent transpositions, Coxeter / Yang--Baxter path-independence, and amplitude uniqueness (Section 4.2).
- [`Papers/arxiv_2610_29998/PeriodicTransport.lean`](Papers/arxiv_2610_29998/PeriodicTransport.lean): Periodic transport operator `transportK`, seam equivalence, discrete zero-curvature flatness, explicit pairwise product amplitude `explicitAN` and its $q$-gamma expression, finite-cutoff $N$-particle rapidity-lattice seam identity, and unconditional $\mathbb{Z}^N$ summability and convergent `tsum` seam invariance for the analytically damped ($\mathrm{Re}\, z > 0$) $N$-particle lattice state (Section 4.2).
- [`Papers/arxiv_2610_29998/MomentumDirac.lean`](Papers/arxiv_2610_29998/MomentumDirac.lean): Momentum-space Dirac ODE (`SatisfiesMomentumDirac`), chiral partner combinations $\chi_\pm$, second-order partner ODEs, reconstruction of $\chi_-$ for $k \ne 0$, and $k = 0$ exponential solutions (Section 4.3).
- [`Papers/arxiv_2610_29998/WhittakerReduction.lean`](Papers/arxiv_2610_29998/WhittakerReduction.lean): Reduction of the chiral partner ODEs to Whittaker's ODE along the imaginary ray $y(t) = 2\mathrm{i} m_b(t)/\kappa$ and unique Whittaker basis span (`Complex.whittakerM`, `Complex.whittakerWSlit`) (Section 4.3).
- [`Papers/arxiv_2610_29998/BesselModes.lean`](Papers/arxiv_2610_29998/BesselModes.lean): Convergent rapidity-Fourier transform on $\{\mathrm{Re}\, z > 0\}$ evaluated via `Complex.macdonaldK`, analytic continuation uniqueness on `Complex.slitPlane`, and verification that real-time Bessel modes solve the momentum/spatial Dirac, chiral, and Whittaker equations (Section 4.3).
- [`Papers/arxiv_2610_29998/PoissonLattice.lean`](Papers/arxiv_2610_29998/PoissonLattice.lean): Exponential-cosh $O(|u|^{-2})$ decay and rapidity-lattice Poisson summation formula linking `dampedHatSpinor` and `dampedBesselModeSpinor` on $\{\mathrm{Re}\, z > 0\}$ (Section 4.3).
- [`Papers/arxiv_2610_29998/Main.lean`](Papers/arxiv_2610_29998/Main.lean): Free Luther--Emery specialization ($\mu = \pi/2$), $N$-particle plane-wave static Bethe limit, end-to-end integrability synthesis, and concrete $N = 3$ joint non-vacuity witnesses in both the repulsive ($g_0 = -2$) and attractive ($g_0 = 2$) regimes.

### Supporting Reusable Modules (`PaperLib`)

- `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexOrderExt`: Complex-order Macdonald function `Complex.macdonaldK`, analyticity on `Complex.slitPlane`, ODE, differential recurrences, and identity with `Complex.besselK` on $\{\mathrm{Re}\, z > 0\}$.
- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.WhittakerSlit`: Complex-slit Tricomi confluent hypergeometric and Whittaker solutions `Complex.tricomiUSlit`, `Complex.whittakerWSlit` on `Complex.slitPlane`, compatibility with `Complex.whittakerW`, ODE, nonvanishing Wronskian, and ray basis uniqueness.
