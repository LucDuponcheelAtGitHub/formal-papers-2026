# Geometric bulk conductances in even dimensions (`arXiv:2610.16208v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexis Drouot, *Geometric bulk conductances in even dimensions*
(`arXiv:2610.16208v1`, `cochain_note.tex`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Geometric bulk conductances in even dimensions*
- **Author(s)**: Alexis Drouot
- **Copyright**: Copyright © 2026 Alexis Drouot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.16208 (`arXiv:2610.16208v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, and theorem in `cochain_note.tex`
  (`def:transverse`, `def:X`, `thm:main`, `def:cochain`, `lem:convergence`, `lem:cochain`,
  `lem:pairing`, `lem:prism`, and `prop:smoothing`), along with the structural properties used in
  their proofs (compact support of $J_U$, mapping of large spheres into $\partial[0, 1]^d$,
  identification of $\mathcal{X}_U$ with the Brouwer degree, integrality $\mathcal{X}_U \in \mathbb{Z}$,
  mollifier independence, and $\mathcal{X}_H = 1$), is proved under standard Lean axioms inside
  `namespace Papers.arxiv_2610_16208`.
- Explicit joint non-vacuity witnesses (`nonvacuity_main_theorem` and
  `nonvacuity_main_theorem_strict`) exhibit a nontrivial infinite-rank short-range projector
  $P \neq 0, \mathrm{Id}$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^2)$ together with a transverse family
  $U \neq H$ having $\mathcal{X}_U = -1$ and satisfying all hypotheses of the main theorem.
- Note on unproved introductory commentary: the heuristic smooth-transversal intersection count
  and curve-flux formulas in `cochain_note.tex:258-270` (`eq:1a`, comparing Definition 1.2 to the
  two-dimensional smooth intersection count) are unproved motivating remarks in the source preprint
  that are not used in the proof of `thm:main` and are not formalized here.

## Module Structure

- `Papers/arxiv-2610.16208.lean` — Root umbrella importing all nine modules below.
- `Papers/arxiv-2610.16208/Defs.lean` — Core definitions (`zToEuc`, `jBracket`, `LatticeHilbert`,
  `opKernel`, `indicatorOp`, `opWedge`, `IsShortRangeProjector`, `geometricKubo`, `IsTransverse`,
  `IsRadialMollifier`, `canonicalMollifier`, `smoothedMap`, `smoothedJacobian`,
  `intersectionNumberWith`, `intersectionNumber`, `Cochain`, `IsAlternating`, `IsControlled`,
  `piKernel`, `tauP`, `coboundary`, `vecG`, `cochainPhi`, `stdVolumeForm`, `simplexAffine`,
  `simplexIntegral`).
- `Papers/arxiv-2610.16208/LatticeTrace.lean` — Lattice summability, orthonormal Hilbert basis,
  trace-class kernel criterion, kernel formulas for `[P, 1_S]`, `lem:convergence`, coboundary
  stability (`eq:peetre`), and `lem:pairing`.
- `Papers/arxiv-2610.16208/Mollifier.lean` — Canonical radial mollifier, $C^\infty$ regularity and
  Lipschitz bounds, compact support of $J_U$, `F_U(S_R) ⊆ ∂[0, 1]^d`, half-space transversality,
  and $\mathcal{X}_H = 1$.
- `Papers/arxiv-2610.16208/DeRhamSimplex.lean` — Pullbacks of `stdVolumeForm`, affine-simplex
  Stokes theorem `I[dβ] = δ I[β]`, controlled bounds for compactly supported forms, and
  top-degree compactly supported Poincaré lemma.
- `Papers/arxiv-2610.16208/CochainKubo.lean` — Product cochain `cochainA`, determinant expansion of
  `cochainPhi`, trace-class membership of the Kubo operator, and `lem:cochain`
  (`c_U(P) = τ_P(φ_U)`).
- `Papers/arxiv-2610.16208/PrismHomotopy.lean` — Straight-line prism homotopy cochain
  `prismCochain`, alternating symmetry, Stokes homotopy identity (`lem:prism`), diameter bounds,
  and vanishing away from $\partial U_j$.
- `Papers/arxiv-2610.16208/IntersectionNumber.lean` — Independence of $\mathcal{X}_U$ from the
  radial mollifier $\eta$, Brouwer degree identification $\mathcal{X}_U = \deg(F_U, B(0, R), p)$,
  and integrality $\mathcal{X}_U \in \mathbb{Z}$.
- `Papers/arxiv-2610.16208/Cochains.lean` — Packaged `lem:prism` theorem and `prop:smoothing`
  (`Q_U` and `I[J_U ω]` controlled, `c_U(P) = τ_P(I[J_U ω])`).
- `Papers/arxiv-2610.16208/MainTheorem.lean` — Main factorization theorem `thm:main`
  (`geometricKubo_eq_intersectionNumberWith_mul_halfSpace`,
  `geometricKubo_eq_intersectionNumber_mul_halfSpace`, `geometricKubo_eq_int_mul_halfSpace`),
  `nonvacuity_main_theorem`, and `nonvacuity_main_theorem_strict`.

## Source Correspondence

| Source Label (`cochain_note.tex`) | Lean Declaration(s) (`Papers.arxiv_2610_16208`) |
| :--- | :--- |
| Short-range projector (`eq:P-decay`, L213–216) | `IsShortRangeProjector` (`Defs.lean`) |
| Geometric Kubo formula (`eq:cU`, L218–220, 402–404) | `opWedge`, `geometricKubo` (`Defs.lean`), `geometricKubo_mem_traceClass` (`CochainKubo.lean`) |
| Half-space family `H` (L226) | `halfSpace`, `halfSpaceFamily` (`Defs.lean`), `isTransverse_halfSpaceFamily` (`Mollifier.lean`) |
| Transversality (`def:transverse`, L231–236) | `psiU`, `IsTransverse` (`Defs.lean`) |
| Intersection number (`def:X`, `eq:X`, L242–251) | `IsRadialMollifier`, `canonicalMollifier`, `smoothedIndicator`, `smoothedMap`, `smoothedJacobian`, `intersectionNumberWith`, `intersectionNumber` (`Defs.lean`) |
| Compact support of `J_U` (L255) | `hasCompactSupport_smoothedJacobian`, `integrable_smoothedJacobian` (`Mollifier.lean`) |
| Sphere image, degree, integrality, independence (L256) | `smoothedMap_mem_frontier_unitCube_of_norm_ge` (`Mollifier.lean`), `intersectionNumberWith_eq_of_isRadialMollifier`, `intersectionNumberWith_eq_brouwerDegree`, `exists_int_intersectionNumber` (`IntersectionNumber.lean`) |
| Half-space intersection number `X_H = 1` (L264) | `intersectionNumberWith_halfSpaceFamily`, `intersectionNumber_halfSpaceFamily` (`Mollifier.lean`) |
| Main Theorem (`thm:main`, `eq:main`, L279–284, 692–716) | `geometricKubo_eq_intersectionNumberWith_mul_halfSpace`, `geometricKubo_eq_intersectionNumber_mul_halfSpace`, `geometricKubo_eq_int_mul_halfSpace` (`MainTheorem.lean`) |
| Cochains & pairing (`def:cochain`, `eq:tauP`, L425–442) | `Cochain`, `IsAlternating`, `cochainDiam`, `IsControlled`, `piKernel`, `tauP` (`Defs.lean`) |
| Convergence (`lem:convergence`, `eq:Pi-decay`, L446–473) | `piKernel_decay`, `summable_norm_mul_piKernel`, `summable_mul_piKernel` (`LatticeTrace.lean`) |
| Cochain formula (`lem:cochain`, `eq:phiU`, L475–528) | `vecG`, `cochainPhi` (`Defs.lean`), `cochainA`, `isControlled_cochainPhi`, `isAlternating_cochainPhi`, `geometricKubo_eq_tauP_cochainPhi` (`CochainKubo.lean`) |
| Coboundary & Peetre stability (`eq:coboundary`, `eq:peetre`, L533–541) | `coboundary`, `jBracket_le_sqrt_two_mul` (`Defs.lean`), `isControlled_coboundary` (`LatticeTrace.lean`) |
| Vanishing pairing (`lem:pairing`, L543–575) | `tauP_coboundary_eq_tauP`, `tauP_eq_zero_of_isAlternating`, `tauP_coboundary_and_self_eq_zero` (`LatticeTrace.lean`) |
| Simplex integral & Stokes (L583–590) | `stdVolumeForm`, `simplexAffine`, `simplexIntegralReal`, `simplexIntegral` (`Defs.lean`), `simplexIntegral_extDeriv`, `isAlternating_simplexIntegral` (`DeRhamSimplex.lean`) |
| Prism homotopy (`lem:prism`, `eq:prism`, L598–633) | `prismCochain`, `isAlternating_prismCochain`, `simplexIntegral_comp_eq_add_coboundary_prism` (`PrismHomotopy.lean`), `exists_isAlternating_simplexIntegral_comp_eq_add_coboundary` (`Cochains.lean`) |
| Smoothing proposition (`prop:smoothing`, L638–688) | `cochainPhi_eq_simplexIntegral_smoothedJacobian_add_coboundary_succ`, `isControlled_prismCochain_smoothed`, `isControlled_simplexIntegral_smoothedJacobian`, `geometricKubo_eq_tauP_simplexIntegral_smoothedJacobian` (`Cochains.lean`) |
| Compactly supported Poincaré lemma (L692–695) | `exists_compactlySupported_primitive_succ`, `exists_compactlySupported_primitive` (`DeRhamSimplex.lean`) |
| Cochain `I[β]` controlled decay (L696–705) | `isControlled_simplexIntegral_of_hasCompactSupport` (`DeRhamSimplex.lean`) |

## Formalization Notes

None.
