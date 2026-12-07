# Global and Local Error Bounds: Characterizations via Directional Derivatives and Tangent Cones

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of every definition, remark, lemma, theorem, corollary, and example in Yu Han, *"Global and local error bounds: characterizations via directional derivatives and tangent cones"* (`arXiv:2607.29004`).

## Source & Attribution

- **Title**: *Global and local error bounds: characterizations via directional derivatives and tangent cones*
- **Author(s)**: Yu Han
- **Copyright**: Copyright © 2026 Yu Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.29004 (`arXiv:2607.29004v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All mathematical statements in Sections 1–4 of `arXiv:2607.29004` are formalized on extended-real-valued functions `θ : X → EReal` over seminormed/normed/Banach spaces `X` (and finite-dimensional normed spaces in the local theory of Section 4), using Mathlib's extended metric distance `Metric.infEDist`, Hausdorff extended distance `Metric.hausdorffEDist`, positive (Bouligand) tangent cone `posTangentConeAt`, and right-hand directional derivatives via `HasDerivWithinAt` / `derivWithin` on `Set.Ioi (0 : ℝ)`.
- **Formalization notes**: None (`## Formalization Notes`).

## Mathematical Overview & Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2607_29004` and are re-exported by the umbrella module `Papers/arxiv_2607_29004.lean`.

| Paper Section | Source Items | Module | Key Lean Declarations |
|:--- |:--- |:--- |:--- |
| **Sections 1–2** (Preliminaries & Carriers) | Eqs. `(1)`–`(2)`, Remark 2.1, Defs. 2.1–2.2, Remarks 2.2–2.3, Lemma 2.1 (Ekeland), Secs. 3–4 carriers | `Papers/arxiv_2607_29004/Preliminaries.lean` | `zeroSet`, `sublevelZeroSet`, `posPartEReal`, `HasClassicalSublevelErrorBound`, `HasErrorBoundOn`, `hasErrorBoundOn_posPartEReal_univ_iff`, `HasLocalErrorBoundAt`, `HasUniformLocalErrorBound`, `hausdorffEDist_eq_max_iSup_infEDist`, `sublevelSet`, `sublevelInv`, `infEDist_zero_sublevelInv_toEReal`, `globalSlope`, `extInfFun`, `mem_posTangentConeAt_iff_exists_seq`, `mem_posTangentConeAt_iff_antitone_seq`, `isClosed_posTangentConeAt_any`, `posTangentConeAt_eq_closure_iUnion_smul_sub_of_convex`, `ekeland_variational_principle_ereal`, `IsLipschitzWith`, `IsConvexOnEReal`, `IsConcaveOnEReal`, `HasDirDerivAt`, `DirDifferentiableAt`, `dirDeriv`, `unitSphereMinDirDeriv`, `HasLocalSharpMinimumAt`, `sharpMinimumModulus`, `optimalLocalErrorBoundConst` |
| **Section 3** (Global Error Bounds & Stability) | Theorem 3.1 (5-way Banach equivalence), Theorem 3.2 (6-way perturbation & Hausdorff/inverse-sublevel stability), Theorem 3.3 (compact local-to-global equivalence) | `Papers/arxiv_2607_29004/GlobalEquivalences.lean` | `HasUniformDescentOn`, `HasStrictDescentOn`, `HasStrengthenedDescentOn`, `HasUniformGlobalSlopeBoundOn`, `hasErrorBoundOn_banach_tfae`, `HasExtInfErrorBound`, `HasPerturbedErrorBound`, `HasAmbientDistErrorBound`, `HasSublevelHausdorffStability`, `HasSublevelInvErrorBound`, `stability_implications_of_nonneg`, `HasErrorBoundOn.perturbed_and_ambientDist_of_lipschitz`, `HasSublevelHausdorffStability.hasErrorBoundOn_of_isBounded`, `HasSublevelInvErrorBound.hasErrorBoundOn_of_isCompact`, `HasLocalErrorBoundAt.hasErrorBoundOn_of_isCompact`, `local_global_errorBound_compact_tfae` |
| **Section 4, Part 1** (Directional Derivatives & Global Slope) | Theorems 4.1–4.2 (concave/convex Lipschitz directional derivatives), Remark 4.1, Theorem 4.3 (`globalSlope` vs. `-φ`), Theorem 4.4 (global error bounds via `sup φ < 0`) | `Papers/arxiv_2607_29004/DirectionalSlope.lean` | `concave_lipschitz_dirDeriv_properties`, `convex_lipschitz_dirDeriv_properties`, `dirDeriv_nonneg_of_mem_zeroSet`, `unitSphereMinDirDeriv_nonneg_of_mem_zeroSet`, `globalSlope_le_neg_unitSphereMinDirDeriv_of_convex`, `neg_unitSphereMinDirDeriv_le_globalSlope_of_lipschitz`, `globalSlope_eq_neg_unitSphereMinDirDeriv_of_convex_lipschitz`, `hasErrorBoundOn_of_iSup_unitSphereMinDirDeriv_lt_zero`, `iSup_unitSphereMinDirDeriv_lt_zero_of_hasErrorBoundOn`, `hasErrorBoundOn_iff_iSup_unitSphereMinDirDeriv_lt_zero` |
| **Section 4, Part 2** (Sharp Local Error Bounds & Counterexample) | Theorem 4.5 (sharp minimum & modulus), Theorem 4.6 (optimal local constant `1 / φ(x̄)` & failure criterion), Example 4.1 (`min(x₁, x₂)` on `[0, 1]²`), Corollary 4.1, Theorem 4.7 | `Papers/arxiv_2607_29004/LocalErrorBounds.lean` | `unitSphereMinDirDeriv_pos_iff_hasLocalSharpMinimumAt`, `sharpMinimumModulus_toEReal_eq_unitSphereMinDirDeriv`, `hasLocalErrorBoundAt_and_optimalConst_of_unitSphereMinDirDeriv_pos`, `not_hasLocalErrorBoundAt_of_mem_sdiff_posTangentConeAt_dirDeriv_zero`, `not_hasLocalErrorBoundAt_of_mem_sdiff_posTangentConeAt_dirDeriv_eq_zero`, `unitSquare2`, `minCoordEReal`, `dirDeriv_eq_zero_subset_posTangentConeAt_zeroSet`, `inv_mul_infDist_posTangentConeAt_le_dirDeriv`, `normEReal2`, `joint_intended_domain_witness_unitSquare2_norm` |
