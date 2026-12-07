# Formalization of `arXiv:2604.16122v1`: Adolf Hurwitz and the Fundamental Theorem of Galois Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Math Dicker, *"Adolf Hurwitz and the Fundamental Theorem of Galois Theorie: The Königsberg Lectures of 1890-1891"* (`arXiv:2604.16122v1`, `artikel1.tex`), reconstructing Adolf Hurwitz's 1 July 1909 diary proof of the fundamental theorem of Galois theory.

All mathematical constructions, intermediate lemmas, Properties I–IV, Footnotes 1–4, the Galois group isomorphism $G \simeq \mathrm{Gal}(L/\mathfrak{R})$, the order-reversing Galois correspondence, and the concrete degree-4 quartic specialization (together with an explicit biquadratic witness over $\mathbb{Q}(\sqrt{2}, \sqrt{3})$) are proved in full under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms. Sections 1 (`artikel1.tex:43-65`) and 3 (`artikel1.tex:483-504`) consist of historical commentary with no mathematical claims.

## Source & Attribution

- **Title**: *Adolf Hurwitz and the Fundamental Theorem of Galois Theorie: The Königsberg Lectures of 1890-1891*
- **Author(s)**: Math Dicker
- **Copyright**: Copyright © 2026 Math Dicker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.16122 (`arXiv:2604.16122v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All paper-specific declarations live strictly in `namespace Papers.arxiv_2604_16122`, building on reusable characteristic-zero Galois/resolvent lemmas in `PaperLib.FieldTheory.Galois.HurwitzResolvent`:

- `Papers/arxiv_2604_16122.lean` — root export module importing the six development modules below.
- `Papers/arxiv_2604_16122/Setup.lean` — primitive linear forms $V_\sigma = \sum_k a_k x_{\sigma(k)}$, Galois's Lemma II over characteristic-zero fields (`exists_nat_injective_hurwitzLinearForm`, `exists_nat_injective_hurwitzLinearForm_four`), rational expressions `evalRatExpr` and substitution invariance `AdmitsSubst`, elementary symmetric descent `esymm_mem_subfield_of_prod_eq_map`, and the degree-4 bridges (`quartic_splitting_bridge`, `quartic_splitting_bridge_of_distinct_roots`).
- `Papers/arxiv_2604_16122/Resolvent.lean` — universal Hurwitz resolvent `hurwitzUnivPoly`, descent to `hurwitzUnivPolySubfield` over $R[u]$ with homogeneity of degree $n! - j$, partial differentiation identity `hurwitzUnivPoly_pderiv_identity`, specialized polynomial `hurwitzSpecPoly`, rational reconstruction functions `hurwitzRatFun` satisfying `R_k(V_σ) = x (σ k)` (`ratFunc_eval_hurwitzRatFun`), distinct $n!$-row tableau (`hurwitzTableau_injective`, `hurwitzTableau_card`), and Footnote 1 primitive-element representation (`adjoin_range_eq_adjoin_hurwitzLinearForm`, `exists_poly_eval₂_eq_of_mem_adjoin_range`, `exists_rat_poly_eval₂_eq_of_mem_adjoin_range`).
- `Papers/arxiv_2604_16122/PrimitiveInvariant.lean` — Footnote 3 subgroup-invariant polynomial construction (`hurwitzSubgroupPoly`, `hurwitzSubgroupShiftedPoly`, `hurwitzSubgroupDiffPoly`, `exists_nat_hurwitzSubgroupDiffPoly_ne_zero`, `exists_invariant_poly_exact_subgroup`), plus the concrete non-vacuity witness $f(X) = (X^2 - 2)(X^2 - 3)$ over $L = \mathbb{Q}(\sqrt{2}, \sqrt{3}) \subseteq \mathbb{R}$ with proper intermediate subfield $R = \mathbb{Q}(\sqrt{2})$ (`nonVacuity_quartic_biquadratic`).
- `Papers/arxiv_2604_16122/GaloisGroup.lean` — irreducible factor $G(v)$ (`hurwitzMinPoly`) and root set $\Gamma$ (`hurwitzGamma`), cleared-denominator evaluation `clearEvalPoly`, Hurwitz's Auxiliary Lemma (`hurwitz_auxiliary_lemma`), symmetric-sum lemma (`sum_eval₂_hurwitzGamma_mem`), Properties I and II (`hurwitz_property_I`, `hurwitz_property_II`), rational-function composition identity (`hurwitz_ratFun_composition_identity`), and Property III (`hurwitzSubgroup`).
- `Papers/arxiv_2604_16122/Correspondence.lean` — Property IV (`hurwitz_property_IV`), Footnote 4 isomorphism `hurwitzSubgroupEquivGal : G ≃* (L ≃ₐ[↥R] L)`, fixed-field recovery `hurwitz_fixedField_eq` ($L^{G(R)} = R$), subgroup recovery `hurwitz_subgroup_fixedField_eq` ($G(L^T) = T$), and Hurwitz's Fundamental Theorem (`hurwitz_fundamental_theorem`, `hurwitz_galois_correspondence`).
- `Papers/arxiv_2604_16122/QuarticSpecialization.lean` — concrete degree-4 quartic theorems (`quartic_hurwitz_galois_theorem`, `quartic_hurwitz_galois_theorem_of_distinct_roots`) and the full biquadratic check `nonVacuity_quartic_biquadratic_galois`.

## Source-to-Lean Correspondence

| Source passage (`artikel1.tex`) | Mathematical content | Main Lean declaration(s) |
| :--- | :--- | :--- |
| `89-123` | Quartic splitting field, $n_i$, $24$ distinct $V_i$, $f \in \mathfrak{R}[x]$ | `exists_nat_injective_hurwitzLinearForm_four`, `quartic_splitting_bridge`, `quartic_splitting_bridge_of_distinct_roots` |
| `125-236` | Universal $F(v)$, homogeneous $A_j$, $\partial/\partial u_k$ identity, $R_k(V_i)$, tableau | `hurwitzUnivPolySubfield`, `hurwitzUnivPolySubfield_coeff_isHomogeneous`, `hurwitzUnivPoly_pderiv_identity`, `ratFunc_eval_hurwitzRatFun`, `hurwitzTableau_card` |
| `241-270` | Irreducible factor $G(v)$ and substitution system $\Gamma$ | `hurwitzMinPoly`, `hurwitzMinPoly_irreducible`, `hurwitzMinPoly_map_eq_prod`, `hurwitzGamma_card_eq_natDegree` |
| `306-324` & Footnote 1 | $R(x_1,\dots,x_n) = R(V_1)$, $\varphi(x) = \Phi(V_1)$, Auxiliary Lemma | `adjoin_range_eq_adjoin_hurwitzLinearForm`, `exists_poly_eval₂_eq_of_mem_adjoin_range`, `exists_rat_poly_eval₂_eq_of_mem_adjoin_range`, `hurwitz_auxiliary_lemma` |
| `275-283, 328-356` & Footnote 2 | Properties I & II ($\Gamma$-invariance $\iff \varphi(x) \in \mathfrak{R}$) | `sum_eval₂_hurwitzGamma_mem`, `hurwitz_property_I`, `hurwitz_property_II` |
| `285-286, 358-430` | Property III ($G$ is a subgroup via $S_k \circ S_i = S_j$) | `hurwitz_mul_eval₂_poly`, `hurwitz_ratFun_composition_identity`, `hurwitzSubgroup` |
| `288-292, 432-472` & Footnote 3 | Subgroup-invariant polynomial & Property IV | `exists_invariant_poly_exact_subgroup`, `hurwitz_property_IV` |
| `295-297, 473-477` & Footnote 4 | $G \simeq \mathrm{Gal}(L/\mathfrak{R})$, $L^G = \mathfrak{R}$, Galois correspondence | `hurwitzSubgroupEquivGal`, `hurwitz_fixedField_eq`, `hurwitz_subgroup_fixedField_eq`, `hurwitz_fundamental_theorem`, `quartic_hurwitz_galois_theorem`, `quartic_hurwitz_galois_theorem_of_distinct_roots`, `nonVacuity_quartic_biquadratic_galois` |

## Formalization Notes

None. All compiled mathematical claims in `artikel1.tex` (`arXiv:2604.16122v1`) hold as stated and are formalized under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```bash
lake build PaperLib.FieldTheory.Galois.HurwitzResolvent
lake exe runLinter --no-build PaperLib.FieldTheory.Galois.HurwitzResolvent
```
