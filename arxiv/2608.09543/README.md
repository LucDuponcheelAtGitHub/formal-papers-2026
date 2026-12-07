# Separating Abelian and Homomorphic Entropy Cones (`arXiv:2608.09543v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Shahram Khazaei, *Separating Abelian and Homomorphic Entropy Cones* (`arXiv:2608.09543v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

## Formalization Notes

None.

All definitions, lattice identities, error bounds, group constructions, finite certificates, and main separation theorems in the compiled LaTeX source (`paper.tex`, `arXiv:2608.09543v1`) formalized verbatim without statement modifications or counterexamples. In particular, independent verification confirms all twelve edge labels of Figure 2 match Table 1, the sixteen-variable coefficients match Table 2 (`54` nonzero entries: `35` equal to `-1`, `3` equal to `+1`, and `16` equal to `+2`), and the explicit finite subgroup bases, `eq:collision-basis`, and Appendix A dual certificate (`λ = μ + ν`, `e⁻¹ t = s_3 + c_{34}`, `λ(s_3 + c_{34}) = 1`, `N_{y_1} ∩ N_{y_2} ∩ N_{y_3} ∩ N_{y_4} = {1}`) hold verbatim in `WitnessG`.

## Source & Attribution

- **Title**: *Separating Abelian and Homomorphic Entropy Cones*
- **Author(s)**: Shahram Khazaei
- **Copyright**: Copyright © 2026 Shahram Khazaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09543 (`arXiv:2608.09543v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All mathematical definitions, lemmas, propositions, and theorems of `arXiv:2608.09543v1` are formalized inside `namespace Papers.arxiv_2608_09543` and exported by [Papers/arxiv_2608_09543.lean](Papers/arxiv_2608_09543/):

- **Section 2 ([EntropyCones.lean](Papers/arxiv_2608_09543/EntropyCones.lean))**:
  - Group-characterizable entropy vectors `gcEntropyVector` (in nats, using `InformationTheory.subsetEntropyRVReal`) and base-2 scaling `gcEntropyVectorBase2`, matching `log |G : ⋂_{i ∈ A} G_i|` (`eq:gc-entropy`) and conditional entropy/mutual-information formulas.
  - Closed entropy cones `linearEntropyConeChar`, `mixedLinearEntropyCone`, `abelianEntropyCone`, `homomorphicEntropyCone`, and `almostEntropicCone`, together with `eq:mixl-precise`, the inclusion hierarchy `MixL ⊆ Abl ⊆ Hom ⊆ \overline{\Gamma^*}` (`eq:basic-inclusions`, `eq:hierarchy-intro`), and the closure principle `nonneg_on_abelianEntropyCone_of_nonneg_on_abelianEntropySet` (`lem:closure`).
- **Sections 3.1–3.2 ([SixCross.lean](Papers/arxiv_2608_09543/SixCross.lean))**:
  - Order-dual Pálfy–Szabó six-cross identity (`thm:six-cross`, `palfy_szabo_six_cross`, `palfy_szabo_six_cross_add`).
  - Directed and symmetric logarithmic subgroup distances `subgroupRho` and `subgroupDelta`, Pontryagin duality preservation via `CommGroup.subgroupOrderIsoSubgroupMonoidHom` (`subgroupRho_dual`, `subgroupDelta_dual`), triangle inequalities, and non-expansiveness under joins and meets (`lem:distance`).
- **Sections 3.3–3.5 & Appendix B ([Lifting.lean](Papers/arxiv_2608_09543/Lifting.lean))**:
  - Local join error `subgroupLocalDefect`, exact Abelian defect-vs-distance identity `localDefect_sub_delta_eq` (`lem:local-defect`), and vanishing at joins with normal factors (`subgroupLocalDefect_sup_normal_eq_zero`).
  - Expression trees `LatticeTerm`, Figure 1 sanity check `fig1Term`, upward error propagation `subgroupDelta_approxEval_exactEval_le` (`lem:propagation`), and general defect lifting `lifting_subgroupRho_le` (`thm:defect-lift`).
  - Sixteen-variable separating linear functional `abelianSepFunctional` / `abelianSepFunctional16`, nonnegativity on Abelian tuples (`thm:abelian-ineq`) and on `abelianEntropyCone` / `mixedLinearEntropyCone` (`cor:abelian-cone`), and exact equivalence `abelianSepFunctional_eq_sum_coeff54` with the 54 nonzero integer coefficients listed in Table 2 (`coeff54List`, counts `35` of `-1`, `3` of `+1`, and `16` of `+2`).
- **Sections 4.1–4.2 ([WitnessGroup.lean](Papers/arxiv_2608_09543/WitnessGroup.lean))**:
  - Class-two 2-group `GHat` of order `2^44` defined by the cocycle `cocycleF36`, quotient `WitnessG = GHat / ⟨g_6^2⟩` of order `2^43` (`card_witnessG`), explicit coordinate model `GCoord` (`witnessGEquivGCoord`), nilpotency class `≤ 2`, nine relation-graph vertices `vertexW` (`eq:vertices`), twelve edge differences `edgeDiffW` (Figure 2, Table 1), preliminary normal subgroups `Bx1..By4`, and the sixteen witness normal subgroups `Nx1..Na23`.
- **Appendix A & Section 4.2 ([BinaryEchelon.lean](Papers/arxiv_2608_09543/BinaryEchelon.lean), [BinaryCoord.lean](Papers/arxiv_2608_09543/BinaryCoord.lean), [BinaryReduction.lean](Papers/arxiv_2608_09543/BinaryReduction.lean), [BinaryIntersection.lean](Papers/arxiv_2608_09543/BinaryIntersection.lean), [AppendixCert.lean](Papers/arxiv_2608_09543/AppendixCert.lean))**:
  - Verified `BitVec`-accelerated binary echelon and Zassenhaus elimination engine establishing the projection/central-part order formula (`card_subgroup_eq_two_pow_finrank`), normal-closure recipe, and intersection recipe.
  - Certified `NormalRep` models for all subgroups and intersections: containment `B_{x_4} ⊓ B_{y_4} ≤ N_{a_{23}}` (`bx4_inf_by4_le_na23`, `eq:collision`, plus the explicit five generators `collisionBasisBV`), direct relation-graph proof of `e = g_2 g_4 g_6 ∈ N_d ⊓ N_{y_4}` (`eWitness_mem_r`), dual certificate `dualCertLambdaBV`, exclusion `e ∉ N_{x_1}` (`eWitness_not_mem_nx1`), index two `Nx1.relIndex (Nd ⊓ Ny4) = 2` (`prop_certificate`), and trivial four-fold intersection `ny1_inf_ny2_inf_ny3_inf_ny4_eq_bot`.
- **Sections 4.3 & 5 ([MainTheorem.lean](Papers/arxiv_2608_09543/MainTheorem.lean))**:
  - Base-2 witness entropy formula (`witnessEntropy_base2_eq`, `eq:witness-entropy`), vanishing of all eight ordinary join errors and both reused join errors, one-bit endpoint entropy `H(X_{x_1} | X_d, X_{y_4}) = log 2`, and `abelianSepFunctional (gcEntropyVectorBase2 WitnessG witnessSubgroup) = -1`.
  - **Main theorem (`thm:main`)**: `witness_mem_homomorphicEntropyCone_sdiff_abelian`, `witness16_mem_homomorphicEntropyCone_sdiff_abelian`, and `main_theorem_sixteen_variables` (`MixL_{16} ⊆ Abl_{16} ⊊ Hom_{16}`).
  - **Section 5 consequences**: common-information extension incompleteness (`not_nonneg_homomorphic_after_ci_extensions`), trivial total intersection `iInf_witnessSubgroup_eq_bot`, explicit index-two normal dealer subgroup `dealerNormalSubgroup`, perfect reconstruction/privacy dichotomy (`witness_secret_sharing_scheme`), and 17-variable cone exclusion via `marginalProj`.

### Note on the Five-Variable Lower Bound

Section 1 and Section 5 also recall that `6 ≤ n_{AH}` follows from the complete five-variable description of the linear-rank cone in the unrefereed preprint by Dougherty, Freiling, and Zeger (`arXiv:0910.0284v3`, cited in Section 1/5). That external preprint is not claimed or axiomatized here; the constructive main theorem `n_{AH} ≤ 16` (`MixL_{16} ⊆ Abl_{16} ⊊ Hom_{16}`) is proved completely under standard Lean axioms.

## Verification

All modules build cleanly with zero warnings, zero `sorry`s, and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_09543'
lake exe axioms --module 'Papers.arxiv_2608_09543'
```
