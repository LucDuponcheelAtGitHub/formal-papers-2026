# From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.28785` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem*
- **Author(s)**: Andrei Gabrielov, Dmitry Novikov, Tomer Novikov, Boris Shapiro
- **Copyright**: Copyright © 2026 A. Gabrielov, Dm. Novikov, T. Novikov, B. Shapiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28785 (`arXiv:2607.28785v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, intermediate lemmas, propositions, and main
theorem of `arXiv:2607.28785` inside `namespace Papers.arxiv_2607_28785` under standard Lean
axioms, with zero external megatheorem axioms or conditional hypotheses:

1. **Main Theorem (`Theorem 1.1` / `\label{thm:main}`)**:
   For every dimension `n ≥ 2`, every exponent `α > 0`, every triple of positions
   `pos : Fin 3 → EuclideanSpace ℝ (Fin n)`, and every triple of positive charges
   `charge : Fin 3 → ℝ` (`∀ i, 0 < charge i`), the Riesz/Coulomb potential
   $$V_{\alpha}(x) = \sum_{i=0}^{2} \mathrm{charge}_i \, \lVert x - \mathrm{pos}_i \rVert^{-2\alpha}$$
   has finitely many nondegenerate equilibrium points in `ℝⁿ \ {pos 0, pos 1, pos 2}`, and at most
   `6` in total (`maxwell_three_charge_bound`, `finite_isNondegEquilibrium`,
   `ncard_isNondegEquilibrium_le_six`).
2. **Reduction to Normalized Planar Coordinates and Rolle--Khovanskii Bounds (Section 2)**:
   - Orthogonal-projection proof that every equilibrium point lies in the affine span of the three
     charges (`equilibrium_mem_affineSpan`) and, for affinely independent planar charges, in the
     open triangle they span (`equilibrium_mem_interior_convexHull`).
   - Exact rational-power coordinate equivalence `equilibriumEquivGammaInter` between planar
     equilibria of the normalized configuration `(0, 0), (1, 0), (a, b)` with weights `(ζ₁, ζ₂, 1)`
     and positive-quadrant intersections `γ₁ ∩ γ₂ ∩ ℝ_{>0}²` (`\eqref{eq:fg}`–`\eqref{eq:xi3}`).
   - Explicit polynomial construction of `QPoly`, `RPoly`, `RTildePoly`, and `RHatPoly`, the GNS
     identity `GNS_identity` (`\eqref{eq:GNS-identity}`), Newton-polygon containment
     `QPoly_support_mem_NP` (`\eqref{eq:NPQ}`), the two nonreal conjugate common zeros of
     `ξ₁, ξ₂, ξ₃` in `(ℂ*)²` of local intersection multiplicity at least `6` each
     (`exists_conjugate_zeros_mult_ge_six`), the Sylvester-resultant torus intersection bound `≤ 28`
     (`torus_mult_sum_le_28`, `\eqref{eq:BKK}`), the positive-quadrant contact bound `N₄ ≤ 4`
     (`positive_quadrant_contact_mult_le_four`, `\eqref{eq:new-N4}`), and the two
     Rolle--Khovanskii reductions `first_rolle_step_card_le` (`N ≤ 2 + N₂`) and
     `second_rolle_step_card_le` (`N₂ ≤ N₄`), yielding `generic_planar_equilibrium_bound` (`N ≤ 6`).
3. **Separated Saddle and Quadrant Separation (Section 3)**:
   - Single-valued real-analytic primitive `Phi(f, g) = uFunc(f) + sFunc(g)` of the separated
     one-form `η₂ = P(f) df + S(g) dg`, unique nondegenerate saddle `(saddleF, saddleG)` of
     Hessian signature `(+, -)` in every open quadrant (`fderiv_PhiForm_eq_zero_iff`,
     `hasFDerivAt_fderiv_PhiForm_saddle`), one-well / one-hill monotonicity, and `±∞` boundary
     limits (`Lemma 3.1` / `\label{lem:saddle}`).
   - Separation of `{Φ > c₀}` by `{f = f₀}` into two disjoint open path-connected sets `leftAbove`
     and `rightAbove`, and of `{Φ < c₀}` by `{g = g₀}` into `belowSaddle` and `aboveSaddle`
     (`Lemma 3.2` / `\label{lem:separation}`).
4. **Contact Curve Oval and Four Contacts (Section 4)**:
   - Boundedness, axis avoidance, isolated origin, and compactness of the quadrant contact locus
     `contactCurveQuad` and the saddle component `saddleOval` (`isCompact_saddleOval`,
     `saddleOval_subset_quadrant`), together with global real-analytic periodic Hamiltonian
     parametrization of `saddleOval` (`exists_periodic_oval_param`) and the derivative and
     vanishing-order identities `R_on_ham_flow` and `analyticOrderNatAt_REval_eq_deriv_PhiForm`
     (`Lemma 4.1` / `\label{lem:oval}`, `\eqref{eq:R-on-oval}`).
   - The four-contact lemma (`four_contacts_on_saddle_oval`, `Lemma 4.2` /
     `\label{lem:four-contacts}`) and the four-solution proposition (`four_solutions_in_quadrant`,
     `Proposition 2.1` / `\label{prop:four-solutions}`), bridging analytic vanishing order along a
     smooth real curve to algebraic local intersection multiplicity (`localMult_eq_analyticOrderNatAt`).
5. **Genericity and Perturbation Completion (Section 5)**:
   - Construction of the Zariski-open parameter locus `genericParams`, exact arithmetic verification
     at `thetaWitness = (3/10, 7/5, 7/10, 14/5, 1/2)`, finiteness of torus common zeros
     (`genericity_G1`), nonsingularity of `{Q = 0}` in `(ℝ*)²` via subresultants and structural
     divisibility by `f ξ₃(f)` (`genericity_G2`), Euclidean density in the admissible parameter set
     (`genericity_dense`, `genericity_dense_noncritical`), and Banach-space Implicit Function
     Theorem persistence of nondegenerate equilibria (`eventually_exists_finset_nondegEquilibrium`).

*Scope note on expository remarks*: The Morse parity relation `# {equilibria} = 2 m₀ + 2` recalled
in the Introduction (`\eqref{eq:parity}`) from Gabrielov--Novikov--Shapiro (2007) and the numerical
illustrations and open-problem remarks in Sections 6–7 (`\label{sec:checks}` and *Final remarks*)
are contextual background and computational commentary not used in the proof of Theorem 1.1, and are
not formalized here.

## Module Guide

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_28785/Defs.lean` | Parameter carrier `ChargeParams`, admissibility, `potential`, `IsEquilibrium`, `IsNondegEquilibrium`, `normPos`, `normCharge`, polynomials `ξ₁, ξ₂, ξ₃, π, σ, Q, R, \widetilde{R}, \widehat{R}`, `GNS_identity`, Newton-polygon and degree bounds, coercivity | Sections 1–2, 4 |
| `Papers/arxiv_2607_28785/SaddleSeparation.lean` | Separated primitive `Phi = uFunc + sFunc`, saddle roots `saddleF`, `saddleG`, unique 2D critical point `fderiv_PhiForm_eq_zero_iff`, Hessian signature `(+, -)` (`hasFDerivAt_fderiv_PhiForm_saddle`), boundary asymptotics, separation lemma (`leftAbove`, `rightAbove`, `belowSaddle`, `aboveSaddle`) | Section 3 |
| `Papers/arxiv_2607_28785/LocalMultiplicity.lean` | Localized quotient `localQuotient`, `localMult`, jet-order lower bounds, two nonreal conjugate common zeros of `ξ₁, ξ₂, ξ₃` of multiplicity `≥ 6` each (`exists_conjugate_zeros_mult_ge_six`) | Section 2 |
| `Papers/arxiv_2607_28785/CurveMultiplicity.lean` | Equality of algebraic `localMult` and univariate `analyticOrderNatAt` along smooth real-analytic branches (`localMult_eq_analyticOrderNatAt`), invariance under `RTildePoly` | Sections 2, 4 |
| `Papers/arxiv_2607_28785/OvalFourContacts.lean` | Quadrant contact locus `contactCurveQuad`, saddle component `saddleOval`, axis negativity, origin isolation, compactness (`isCompact_contactCurveQuad`, `isCompact_saddleOval`), global Hamiltonian flow (`exists_global_ham_flow`) | Section 4 |
| `Papers/arxiv_2607_28785/FourContacts.lean` | Real-analyticity and periodicity of `saddleOval` (`exists_periodic_oval_param`), `R_on_ham_flow`, `analyticOrderNatAt_REval_eq_deriv_PhiForm`, `four_contacts_on_saddle_oval`, `four_solutions_in_quadrant`, `four_solutions_in_quadrant_of_genericParams` | Sections 2, 4 |
| `Papers/arxiv_2607_28785/GenericityPoly.lean` | Five-parameter polynomial rings, resultants `r₂, r₄`, subresultant polynomial `witnessPoly`, Zariski-open `genericParams`, rational witness `thetaWitness` | Section 5 |
| `Papers/arxiv_2607_28785/GenericityProofs.lean` | Exact modular nonvanishing at `thetaWitness`, torus finiteness `genericity_G1`, real curve smoothness `genericity_G2`, Euclidean density `genericity_dense` | Section 5 |
| `Papers/arxiv_2607_28785/TorusBound.lean` | Resultant `resRHat`, origin valuation `X² ∣ resRHat`, degree `≤ 30`, Smith-normal-form + CRT proof of `torus_mult_sum_le_28` (`≤ 28`), `positive_quadrant_contact_mult_le_four` (`N₄ ≤ 4`) | Section 2 |
| `Papers/arxiv_2607_28785/PlanarBound.lean` | Cardinality bound `positive_quadrant_contact_card_le_four_generic`, noncritical generic density, Rolle--Khovanskii steps `first_rolle_step_card_le` and `second_rolle_step_card_le`, `(f, g)` bijection `equilibriumEquivGammaInter`, `generic_planar_equilibrium_bound` (`N ≤ 6`) | Section 2 |
| `Papers/arxiv_2607_28785/MainTheorem.lean` | Smoothness and explicit gradient of `potential`, similarity invariance, affine-span and open-triangle containment, dimension reduction `n ≥ 2 → 2`, IFT persistence, `maxwell_three_charge_bound` and `ncard_isNondegEquilibrium_le_six` | Sections 1, 5 |
| `Papers/arxiv_2607_28785.lean` | Top-level public export of the formalization | All |
