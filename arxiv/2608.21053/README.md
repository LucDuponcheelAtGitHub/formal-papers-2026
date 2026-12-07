# Formalization of *"A counterexample to the bounded mass property"* (`arXiv:2608.21053`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A counterexample to the bounded mass property*
- **Author(s)**: Mingchen Xia, Kewei Zhang
- **Copyright**: Copyright © 2026 Mingchen Xia, Kewei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21053 (`arXiv:2608.21053v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate lemmas, propositions, and main theorem in `main.tex` (`arXiv:2608.21053`, §§1–4) are formalized completely with zero `sorry`s and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom or external axioms.

## Module Map

| File | Mathematical content & paper references |
| :--- | :--- |
| `Defs.lean` | Hopf threefold `HopfThreefold`, elliptic fibration `hopfProjPlane`, fiber `EllipticFiber`, normalized Haar form `dAE`, `ddCForm`, radial weight `muCoord`, `QOp`, `upperVolume` (`\eqref{eq:upper-volume}`), `HasBoundedMassProperty` (§§1–2). |
| `BackgroundForms.lean` | Logarithmic cone potential `uCone`, background Hermitian form `ω₀ = α + β`, and affine trivialization `hopfTrivMap` (`\eqref{eq:affine-trivialization}`, §§2.1–2.2). |
| `HopfIdentities.lean` | Positive definiteness of `ω₀`, identities `\eqref{eq:hopf-identities}` (`α^3 = 0`, `β^2 = 0`, `dα = 0`, `dd^c β = -α^2`, `dd^c(ω₀^2) = 0`), and chart extension lemma (`lem:extension`, §§2.1–2.2). |
| `HeatKernel.lean` | Elliptic fiber heat kernel `heatKernel` (`\eqref{eq:heat-kernel}`), normalized Haar integral `fiberIntegral` (`\eqref{eq:def-dA}`), and characters `χ_{p,q}` (§3.1). |
| `HeatFourier.lean` | Poisson summation Fourier expansion `\eqref{eq:heat-Fourier}`, heat equation `\eqref{eq:heat-equation}`, normalization `∫_E k_t dA_E = 1`, and log-Hessian lower bound `\eqref{eq:log-heat}` (`lem:heat-fiber` `(2)`, §§3.1–3.2). |
| `FiberPotential.lean` | Heat-kernel regularization potentials `F_η` (`\eqref{eq:heat-potential}`), fiberwise identities `\eqref{eq:heat-identity}`, energy asymptotics `\eqref{eq:heat-energy}`, and exponential decay `\eqref{eq:heat-flat-F}` (`lem:heat-fiber` `(1)`, `(3)`, `(4)`, §3.2). |
| `FiberEstimates.lean` | Heat-kernel localization inequality `\eqref{eq:heat-localization}` and transition estimate `lem:heat-transition` (`\eqref{eq:heat-transition}`, §3.3). |
| `PositivityFormulas.lean` | Smooth radial-fiber extension `extendRadialFiberPotential` and explicit Hermitian matrix entries `\eqref{eq:alpha-x}`, `\eqref{eq:omegaV-explicit}` (§§2.2–2.3). |
| `MassStokes.lean` | Global vertical Wirtinger derivative `hopfVertDel`, fiber Dirichlet energy `hopfFiberEnergy`, and Stokes reductions on `HopfThreefold` (§2.4). |
| `MassIdentity.lean` | Exact Monge–Ampère mass identity `mass_identity` (`lem:mass`, `\eqref{eq:mass-identity}`) and lower bound over `baseBall` (§2.4). |
| `PositivityCriterion.lean` | Three-minors positivity criterion `isHermitian_perturbedForm_extendRadialFiberPotential` (`lem:positivity`, `\eqref{eq:three-minors}`, §2.3). |
| `TransportSetup.lean` | Smooth cutoffs, transport trajectory `qTransport`, heat time `tTransport`, base potentials `WTransport`, and exact `Q`-identity `\eqref{eq:direct-Q-identity}` (§4, Steps 1–2). |
| `TransportEstimates.lean` | Pointwise `[Q[W_η]]_-` bounds, strict positivity on `[b_η, x_η^*]`, and uniform negative slope estimate `\eqref{eq:direct-negative-slope}` (§4, Step 2). |
| `TransportMajorant.lean` | Smooth nonnegative majorant `rRaw` and strict majorization `[Q[W_η]]_- < rRaw` on `[0, b_η]` (§4, Steps 2–3). |
| `TransportDecay.lean` | Termwise integral bounds showing total correction mass `mCorr η → 0` as `η → 0+` (§4, Step 3). |
| `TransportConstruction.lean` | Normalized bump `psiBump`, second antiderivative `gCorr`, corrected potential `VTransport`, and `prop_transport` (`prop:transport` `(1)–(3)`, §4). |
| `Main.lean` | Unbounded mass sequence `exists_unbounded_mass_sequence_ω₀`, `upperVolume_ω₀_eq_top`, `not_hasBoundedMassProperty_hopfThreefold`, and `thm_main` (`thm:main`, §§1, 4). |

## Verification

Build and check all modules under `Papers.arxiv_2608_21053` from the repository root:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2608_21053'
```

## Formalization Notes

Compiled source: `main.tex` (`arXiv:2608.21053`),
Mingchen Xia and Kewei Zhang, *"A counterexample to the bounded mass property"*.
