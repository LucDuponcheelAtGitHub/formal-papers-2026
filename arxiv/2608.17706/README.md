# Formalization of `arXiv:2608.17706`: A Symmetric Counterexample to the Snashall--Solberg Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: `Counterexample.tex` (`arXiv:2608.17706`, Kai Wang and Guodong Zhou, *"A Symmetric Counterexample to the Snashall--Solberg Conjecture"*).

None.

## Source & Attribution

- **Title**: *A Symmetric Counterexample to the Snashall--Solberg Conjecture*
- **Author(s)**: Kai Wang, Guodong Zhou
- **Copyright**: Copyright © 2026 Kai Wang, Guodong Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17706 (`arXiv:2608.17706v1`); arXiv math.KT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, remarks, theorems, and proofs in `Counterexample.tex` (`arXiv:2608.17706`, dated `2026-08-18`), including:

1. Construction of the 7-dimensional Xu--Snashall quiver algebra `A = KQ / (a^2, b^2, ab - ba, ac)` and the graded `K`-algebra isomorphism `HH^*(A) / 𝒩 ≅ K ⊕ K[x, y] y` (`char K = 2`, `deg y = 1`, `deg xy = 2`) and `HH^*(A) / 𝒩 ≅ K ⊕ K[x^2, y^2] y^2` (`char K ≠ 2`, `deg y^2 = 2`, `deg x^2 y^2 = 4`), via an explicit contracting discrete-Morse homotopy between the bar complex and the minimal Koszul resolution (`thm:xu-snashall`).
2. Proof that `K ⊕ K[x, y] y`, `K ⊕ K[x^2, y^2] y^2`, and `HH^*(A) / 𝒩` are neither finitely generated `K`-algebras nor Noetherian rings.
3. Construction of the Hochschild cochain complex `(C•(Λ), δ•)`, signed cup product `⌣`, differential graded `R`-algebra structure (`[Ger63]`), split cochain/cohomology retraction along algebra retractions `p ∘ ι = id` (`prop:cochain-projection`, `[AGST16, Thm. 2.3]`), and explicit counterexamples showing non-preservation of the Gerstenhaber bracket (`rem:gerstenhaber`, `[AGST16, Ex. 2.5]`).
4. Construction of the trivial extension `T(Λ) = Λ ⋉ Hom_K(Λ, K)`, its symmetric Frobenius trace pairing `⟨(a, f), (b, g)⟩ = f(b) + g(a)`, quasi-Frobenius and two-sided self-injective structure, explicit Hochschild cochain section, and surjectivity of `HH^*(T(Λ)) → HH^*(Λ)` and `HH^*(T(Λ))/𝒩 → HH^*(Λ)/𝒩` (`[AGST16, Thm. A]`).
5. Proof of the main theorem (`Theorem: selfinjective counterexample`): over any field `K`, `T(A)` is a 14-dimensional symmetric Frobenius, quasi-Frobenius, two-sided self-injective `K`-algebra with `HH^*(T(A)) / 𝒩` neither finitely generated nor Noetherian, giving a counterexample to the symmetric, self-injective, and general Snashall--Solberg conjectures, with explicit witnesses over `ZMod 2` and `ℚ`.

All declarations compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or unproved conjecture assumptions.

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib/RingTheory/HochschildCohomology/Defs.lean`: `HochschildCochain`, `HochschildComplex`, signed cup product, tensor identification, internal `ℤ`-grading.
- `PaperLib/RingTheory/HochschildCohomology/Cohomology.lean`: `hochschildCoboundaryDeg`, `hochschildDifferential`, `isDGAlgebra_hochschildComplex`, `HochschildCohomology`, `HochschildCohomologyDeg`.
- `PaperLib/RingTheory/HochschildCohomology/LowDegree.lean`: low-degree Hochschild cohomology (`HH^0`, `HH^1`) and ground-ring cohomology `HH^*(R) ≃ₐ[R] R`.
- `PaperLib/RingTheory/HochschildCohomology/NilpotenceIdeal.lean`: homogeneous nilpotence ideal `𝒩` (`homogeneousNilpotentIdeal`), quotient grading `ModHomogeneousNilpotent`, functoriality, and finite-type contrapositive.
- `PaperLib/RingTheory/HochschildCohomology/Retraction.lean`: cochain and cohomology retractions `cochainRetractComplexHom`, `cohomologyRetractHom`, `cohomologyRetractModNilHom`.
- `PaperLib/RingTheory/HochschildCohomology/Gerstenhaber.lean`: Gerstenhaber circle insertion and bracket, `(1, 0)`-descent, and non-preservation counterexample along split projections.
- `PaperLib/RingTheory/HochschildCohomology/TrivialExtension.lean`: `TrivialExtension`, symmetric Frobenius functional `frobeniusFunctional`, quasi-Frobenius and two-sided self-injectivity.
- `PaperLib/RingTheory/HochschildCohomology/TrivialExtensionSection.lean`: explicit cochain section `cochainSection`, surjectivity on `HH^*` and `HH^*/𝒩`, and non-finite-generation transfer.
- `PaperLib/RingTheory/HochschildCohomology/SnashallSolberg.lean`: `SnashallSolbergConjecture`, `SnashallSolbergSelfInjectiveConjecture`, `SnashallSolbergSymmetricConjecture`, hierarchy, universe transfer, and refutation upgrades.

### Paper Modules (`Papers/arxiv_2608_17706/`)

- `Papers/arxiv_2608_17706/XuSnashallAlgebra.lean`: quiver `XuSnashallQuiver`, ideal `xuSnashallIdeal`, quotient `XuSnashallAlgebra`, 7-dimensional model and basis, radical `xuSnashallRad` (`rad^3 = 0`).
- `Papers/arxiv_2608_17706/TargetAlgebra.lean`: graded target subalgebras `XuSnashallTargetCharTwo` (`K ⊕ K[x, y] y`) and `XuSnashallTargetCharNeTwo` (`K ⊕ K[x^2, y^2] y^2`), non-finite-type and non-Noetherian proofs.
- `Papers/arxiv_2608_17706/BarHomomorphism.lean`: `(p, q)`-shuffle sums and coefficients (`shuffleCoeff`), coboundary vanishing, cocycle constraints, signed shuffle cup-product formula, and radical nilpotence.
- `Papers/arxiv_2608_17706/CohomologyToTarget.lean`: graded algebra homomorphisms `cohomologyToTargetCharTwo` and `cohomologyToTargetCharNeTwo`, monomial spans, and homogeneous kernel decomposition.
- `Papers/arxiv_2608_17706/KoszulBimodule.lean`: projective bimodule generators for the minimal Koszul resolution `P_•` of `XuSnashallAlgebra K`.
- `Papers/arxiv_2608_17706/KoszulComplex.lean`: Koszul differentials `koszulDiff`, `d^2 = 0`, and multiplication rules.
- `Papers/arxiv_2608_17706/KoszulMorse.lean`: discrete Morse matching and contracting homotopy on the bar complex (`barHomotopy`).
- `Papers/arxiv_2608_17706/KoszulHomotopy.lean`: `barToKoszul` and `koszulToBar` chain maps and contracting identities.
- `Papers/arxiv_2608_17706/KoszulPullback.lean`: `koszulToHochschild`, `hochschildToKoszul`, and dual Koszul differentials.
- `Papers/arxiv_2608_17706/KoszulMonomials.lean`: explicit evaluation of `barToKoszul` on `(a, b)`-words and `(a, …, a, c)`, Koszul monomial cocycles, and target surjectivity.
- `Papers/arxiv_2608_17706/BarDualOps.lean`: dual bar differential and discrete-Morse dual homotopy operators.
- `Papers/arxiv_2608_17706/BarProjection.lean`: bar-projection cochain retraction identities.
- `Papers/arxiv_2608_17706/BarHomotopy.lean`: contracting cochain homotopy between `koszulToHochschild ∘ hochschildToKoszul` and `id` on `HochschildCochain`.
- `Papers/arxiv_2608_17706/KoszulComparison.lean`: kernel inclusion in `𝒩`, graded algebra isomorphisms `xuSnashallCohomologyModNilEquivCharTwo` and `xuSnashallCohomologyModNilEquivCharNeTwo`, and non-finite-type / non-Noetherianness of `HH^*(A) / 𝒩`.
- `Papers/arxiv_2608_17706/MainTheorems.lean`: faithful top-level theorems for every compiled claim in `Counterexample.tex`, 14-dimensionality of `T(A)`, and concrete witnesses over `ZMod 2` and `ℚ`.
- `Papers/arxiv_2608_17706.lean`: root export module importing all paper modules.

## Source Correspondence

| Source Location (`Counterexample.tex`) | Formal Declaration (`Papers.arxiv_2608_17706.*` / `RingTheory.*`) |
|---|---|
| Quiver & relations (lines 78--85) | `XuSnashallQuiver`, `xuSnashallIdeal`, `XuSnashallAlgebra`, `xuSnashallAlgebra_relations` |
| `thm:xu-snashall` (lines 86--100) | `thm_xu_snashall_charTwo`, `thm_xu_snashall_charNeTwo`, `thm_xu_snashall` |
| Non-Noetherian remark (line 102) | `thm_xu_snashall_nonNoetherian` |
| `Theorem: selfinjective counterexample` (lines 106--114) | `finrank_trivialExtension_xuSnashall`, `theorem_selfinjective_counterexample`, `zmod2_charTwo_xuSnashall_witness`, `rat_charNeTwo_xuSnashall_witness` |
| `Definition`: Hochschild complex (lines 124--140) | `defn_hochschildComplex` |
| `Definition`: cup product (lines 142--149) | `defn_cupProduct` |
| `Proposition` [Ger63]: DGA structure (lines 151--153) | `prop_hochschildComplex_dga` |
| `prop:cochain-projection` [AGST16, Thm. 2.3] (lines 168--180) | `prop_cochain_projection` |
| `rem:gerstenhaber` [AGST16, Ex. 2.5] (lines 184--186) | `rem_gerstenhaber_nonpreservation` |
| Trivial extension symmetric form (lines 190--208) | `thm_trivialExtension_symmetric` |
| `Theorem: surjection of Hochschild cohomology` (lines 212--218) | `thm_surjection_hochschild_cohomology` |
| Proof of main theorem (lines 222--232) | `not_isNoetherianRing_trivialExtension_xuSnashall_modNil`, `theorem_selfinjective_counterexample` |

## Building & Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2608_17706
```
