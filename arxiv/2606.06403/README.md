# Second-Jet Equivariant $\eta$ Separations on Lens Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sanchita Sharma, *Second-Jet Equivariant $\eta$ Separations on Lens Spaces* (`arXiv:2606.06403`, staged TeX source without an explicit `vN` version suffix), inside `namespace Papers.arxiv_2606_06403` (`Papers.arxiv_2606_06403`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms and zero `sorry`s.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Second-Jet Equivariant $\eta$ Separations on Lens Spaces*
- **Author(s)**: Sanchita Sharma
- **Copyright**: Copyright © 2026 Sanchita Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06403 (`arXiv:2606.06403v1`, staged TeX source `OP1_submit_cleaned.tex` without an explicit `vN` suffix)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every compiled mathematical definition, construction, lemma, proposition, theorem, corollary, numerical table entry, and explicit example in `OP1_submit_cleaned.tex` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Reused canonical library foundations:
- `TauCeti.LensSpace`, `TauCeti.lensRotation`, `TauCeti.lensGroup`, and `TauCeti.LensSpace.instIsManifold` for the three-dimensional lens spaces `L(p, q)` (`TauCeti.AlgebraicTopology.UniversalCover.LensSpace.Basic`, `TauCeti.Geometry.Manifold.Instances.LensSpace`).
- `CliffordAlgebra.realCliffordSpinGroupZero 2`, `realCliffordSpinDoubleCoverZero 2`, `realCliffordSpinTwoContinuousMulEquivCircle`, and `spinGroup.negOne` for `Spin(2) → SO(2)` (`TauCeti.LinearAlgebra.CliffordAlgebra.Spin.*`, `TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Two`).
- `TauCeti.Cyclotomic 50` and `TauCeti.Cyclotomic.complexEmbedding` (`TauCeti.RingTheory.Cyclotomic.Basic`).
- `PaperLib.Algebra.Polynomial.BivariateLaurent` and `PaperLib.NumberTheory.GaussSum.CotangentSum`.
- `PaperLib.NumberTheory.LSeries.OscillatoryDirichlet` (forward differences, iterated summation by parts, uniform decay, analytic continuation of oscillatory Dirichlet series, and rational generating-function continuation to `{s : ℂ | -1 < s.re}`).
- `PaperLib.Geometry.IndexTheory.SphereThreeDirac.{Basic,Spectrum,Weights}` (differential round Dirac operator on `S³` via left-invariant frame flows, `L^2`-symmetry, polynomial biharmonic spinor realization, spectral completeness, and `Spin(2) × Spin(2)` weight multiplicities).

Section 3 of the paper discusses a perturbative Hessian diagnostic solely as expository motivation and states explicitly that it is not part of the invariant; Section 6.2 contains forward-looking remarks on Higson–Roe analytic surgery. All invariant mathematical claims of Sections 1–2 and 4–6 and Appendices A–C are formalized faithfully without statement modifications or counterexamples (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2606_06403.lean` — Top-level umbrella importing all thirteen paper submodules.
- `Papers/arxiv_2606_06403/SpinTarget.lean` — Lens spaces `L(p, q)`, `T²` and `S¹` coordinate actions, `Spin(2) → SO(2)` double cover, spin-Fourier characters, and reduced target `R̃_spin` (§2.1).
- `Papers/arxiv_2606_06403/CongruenceShells.lean` — Affine spin congruence lattice `ℒ(p, q)`, parity shells, one- and two-variable residues, full 28-row Appendix A table, orientation sign rule, and coordinate-exchange action dependence (§§2.2–2.5, Appendix A).
- `Papers/arxiv_2606_06403/DiracSphereSpaces.lean` — Unique odd-`p` spin deck lift `oddSpinDeckGen`, polynomial and continuous spherical Dirac eigenspaces on `S³` and `L(p, q)`, `C¹` `ℤ_p`-invariant eigenvector completeness, and `T²`/`Spin(2)` representations (§2.2).
- `Papers/arxiv_2606_06403/DiracEigenspaces.lean` — Internal `T²`/`Spin(2)` weight decompositions of `DiracEigenspacePlus`/`Minus`, proof of the spin-Fourier character formula, and `L(25, 4)`/`L(25, 9)` homotopy-equivalence congruences (§§2.2–2.3, §6.1).
- `Papers/arxiv_2606_06403/EquivariantSpinLens.lean` — Finite-level equivariant spin lens-space package `EquivariantSpinLensSpace` bundling `LensSpace3`, its analytic manifold structure, lifted spin-deck generator, coordinate torus/circle actions, spherical Dirac eigenspaces, and Dirac-derived `reducedResidue` (§2.5).
- `Papers/arxiv_2606_06403/CyclotomicTrace.lean` — Cyclotomic trace representation of `S_P(a)`, cyclotomic quotient inverse identity, `D_1(ℓ) = 0`, and cubic convolution polynomial `H_P(m)` (§5.6).
- `Papers/arxiv_2606_06403/SquareFamilyMoments.lean` — Block-residue moments `M_1(N)`, `M_2(N)`, `M_3(N)`, closed form for `D_3(ℓ)`, and strict negativity `C_ℓ < 0` for odd `ℓ ≥ 5` (§5.6, Appendix C).
- `Papers/arxiv_2606_06403/NormalizedResidualGerm.lean` — Cotangent sum identity, ordinary-`η` equality for `L(ℓ², ℓ - 1)` vs `L(ℓ², 2ℓ - 1)`, real-analytic normalized residual-circle `η` germs, second-derivative reduction, and `Φ''(0) = -6080` at `p = 25` (§§4.2–4.3, §§5.2–5.5).
- `Papers/arxiv_2606_06403/L25CyclotomicCheck.lean` — Exact `TauCeti.Cyclotomic 50` verification of `Φ''(0) = -6080` for `L(25, 4)` vs `L(25, 9)` (Appendix B).
- `Papers/arxiv_2606_06403/EquivariantEtaDirichlet.lean` — `T²`-equivariant `η` Dirichlet series, first-differing-shell separation (`Re(s) → +∞` across `s : ℂ`), two-variable refinement of the one-variable `η` shadow (Corollary 5.2) with convergent half-plane witness for `L(7, 5)` vs `L(7, 6)`, and deck-sum rational generating functions (§§5.1–5.2).
- `Papers/arxiv_2606_06403/ResidualEtaContinuation.lean` — Deterministic holomorphic continuation `resEtaCont` to `{s : ℂ | -1 < s.re}` via partial fractions and `OscillatoryDirichlet`, and Donnelly-APS `s = 0` evaluation (`κ_P = 1 / (2 P)`) (§5.2).
- `Papers/arxiv_2606_06403/ScalarEtaShadow.lean` — Separation from same-level scalar multiplicities and ordinary Dirac `η` invariants for `L(11, 2)` vs `L(11, 4)`, `L(25, 4)` vs `L(25, 9)`, and the infinite square family (§4).
- `Papers/arxiv_2606_06403/SquareFamilySeparation.lean` — Donnelly-APS normalization, `ResidualCircleLensSpace` bundles, normalized residual-circle rho germs, pole-free finite-cyclic secondary pairing `G_M = ⟨exp(2πi / M)⟩`, and main second-jet separation theorem `main_residual_circle_second_jet_separation` (Theorem 1.1, §§5.2–5.7).

## Verification

Verified on the frozen repository commit using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `lake build`
- `lake exe runLinter --no-build` and `lake exe module-system` across `'Papers.arxiv_2606_06403'`
- Kernel `#print axioms`, source-option, and static hygiene checks across `Papers.arxiv_2606_06403`
