# Boolean degree one functions on the Grassmann scheme (`arXiv:2606.23465v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuval Filmus, *"Boolean degree one functions on the Grassmann scheme"*
(`arXiv:2606.23465v2`), carried out completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Boolean degree one functions on the Grassmann scheme*
- **Author(s)**: Yuval Filmus
- **Copyright**: Copyright © 2026 Yuval Filmus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23465 (`arXiv:2606.23465`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and
counterexamples of `arXiv:2606.23465v2` (Sections 1–5 and Appendices A–B) under standard Lean axioms:

- **Main Classification Theorem**: For every finite field $F$ of order $q$,
  there exists $N_{\mathrm{main}}(F) \in \mathbb{N}$ (`nMain F`) such that whenever
  $n \ge N_{\mathrm{main}}(F)$ and $\min(k, n - k) \ge 2$, every Boolean degree one function on
  the Grassmann scheme $J_q(n, k)$ is trivial (`grassmann_is_dot`, `exists_nat_dot`).
- **Sharpness for $q = 3$ (Bruen–Drudge Counterexample)**: Constructs the explicit non-trivial
  Boolean degree one function on $J_3(4, 2)$ induced by the elliptic quadric
  $Q(x, y, z, w) = x^2 + y^2 + z^2 - w^2$ (`bruenDrudgeFun`, `not_isDegreeOneTrivial_zmod3_four_two`).
- **Binary Field Threshold $N_{\mathrm{main}}(2) = 4$**:
  Classifies all 128 Boolean functions on $J_2(3, 2)$ (`j232_classification`), proves that
  $J_2(4, 2)$ is degree-one trivial (`isDegreeOneTrivial_zmod2_four_two`), and deduces that
  $J_2(n, k)$ is degree-one trivial for all $n \ge 4$ and $\min(k, n - k) \ge 2$
  (`isDegreeOneTrivial_zmod2`).
- **Johnson Scheme Analog & Vector-Space Ramsey Theorems**:
  Formalizes both the direct proof (`johnson_dot_of_two_le_min`) and the restriction-table proof
  (`johnson_dot_step`) of the Johnson scheme DOT theorem, the Hales–Jewett deduction of the
  affine Ramsey theorem over $\mathbb{F}_q^n$ (`hales_jewett_fin_alphabet`,
  `exists_mono_affine_subspace_submodule`), and the self-contained deduction of the projective
  Ramsey theorem from affine Ramsey via the inductive echelon-coloring lemma
  (`ramsey_projective_helper_fin`, `exists_mono_projective_subspace_fin`,
  `exists_mono_projective_subspace_grassmann`).

## Section-to-Module Map

| Source Section / Label | Module | Key Declarations (`namespace Papers.arxiv_2606_23465`) |
|:--- |:--- |:--- |
| Section 1 | `Papers/arxiv_2606_23465/Defs.lean` | `GrassmannScheme`, `GrassmannPoint`, `xPoint`, `yPoint`, `IsBoolean`, `IsDegreeOne`, `IsTrivial`, `IsDegreeOneTrivial`, `dot_duality`, `restrictToSubspace` |
| Section 1 (Bruen–Drudge example on $J_3(4, 2)$) | `Papers/arxiv_2606_23465/BruenDrudge.lean` | `bruenDrudgeQuad`, `bruenDrudgeFun`, `isBoolean_bruenDrudgeFun`, `isDegreeOne_bruenDrudgeFun`, `not_isTrivial_bruenDrudgeFun`, `not_isDegreeOneTrivial_zmod3_four_two` |
| Section 2 | `Papers/arxiv_2606_23465/Coeffs.lean` | `exists_coeff_mem_quantizationSet`, `exists_homogeneous_subspace`, `exists_mono_subspace_cosets_units`, `exists_mono_subspace_cosets_all`, `exists_coeff_four_values` |
| Section 3 | `Papers/arxiv_2606_23465/Lines.lean` | `IsStep1Coeff`, `linePoints`, `line_coeff_counts`, `zeroOneSubspace`, `isTrivial_of_coeff_mem_four_values`, `isTrivial_of_coeff_mem_four_values'` |
| Section 4 | `Papers/arxiv_2606_23465/Restriction.lean` | `dot_step`, `dot_step_both`, `nMain`, `grassmann_is_dot`, `exists_nat_dot` |
| Section 5 | `Papers/arxiv_2606_23465/FieldTwo.lean`, `Papers/arxiv_2606_23465/Umbrella.lean` | `j232_classification`, `j232_plane_dichotomy`, `isDegreeOneTrivial_zmod2_four_two`, `isDegreeOneTrivial_zmod2` |
| Appendix A | `Papers/arxiv_2606_23465/Johnson.lean` | `JohnsonScheme`, `IsJohnsonDOT`, `johnson_dot_duality`, `johnson_dot_of_two_le_min`, `johnson_dot_step` |
| Appendix B.1 | `Papers/arxiv_2606_23465/AffineRamsey.lean` | `hales_jewett_fin`, `hales_jewett_fin_alphabet`, `exists_mono_affine_subspace_fin`, `exists_mono_affine_subspace_submodule` |
| Appendix B.2 | `Papers/arxiv_2606_23465/ProjectiveRamsey.lean` | `ramsey_projective_helper_submodule`, `ramsey_projective_helper_fin`, `exists_mono_projective_subspace_submodule`, `exists_mono_projective_subspace_fin`, `exists_mono_projective_subspace_grassmann` |
