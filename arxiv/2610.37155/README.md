# The existence of the compatible lattice order on the complex field $\mathbb{C}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhengmao He, *"The existence of the compatible lattice order on the complex field $\mathbb{C}$"* (`arXiv:2610.37155`, source file `ordered_filed.tex`).

## Formalization Notes

Formalization target: Zhengmao He, *"The existence of the compatible lattice order on the complex field $\mathbb{C}$"* (`arXiv:2610.37155`, source file `ordered_filed.tex`).

### 1. Lemma 4.1 (`ordered_filed.tex`, lines 383–384): base field in conclusion

- **Compiled text**: *"Let $F$ be an extension of $E$ and $\alpha\in F$. Then $\alpha$ is algebraic over $F$ if and only if $[E(\alpha):E]<\infty$."*
- **Note**: Because $\alpha \in F$, $\alpha$ is always algebraic over $F$ (it is a root of $X - \alpha \in F[X]$), whereas $[E(\alpha):E] < \infty$ holds if and only if $\alpha$ is algebraic over the base field $E$. Whenever $F/E$ is not algebraic and $\alpha \in F$ is transcendental over $E$, the left-hand side holds while the right-hand side fails.
- **Counterexample**: Formalized in `Papers.arxiv_2610_37155.lemma_4_1_counterexample` (`Papers/arxiv_2610_37155/ValuationDegree.lean`), exhibiting a transcendental real number $t \in \mathbb{R}$ inside the extension $\mathbb{R}/\mathbb{Q}$ such that `IsAlgebraic ℝ t` holds while `¬ FiniteDimensional ℚ ℚ⟮t⟯`.
- **Formalized statement**: `Papers.arxiv_2610_37155.isAlgebraic_iff_finiteDimensional_adjoin` formalizes the standard criterion over the base field (`IsAlgebraic F α ↔ FiniteDimensional F F⟮α⟯`), matching the application of Lemma 4.1 in the proof of Lemma 4.3 (`ordered_filed.tex`, line 400).

## Source & Attribution

- **Title**: *The existence of the compatible lattice order on the complex field $\mathbb{C}$*
- **Author(s)**: Zhengmao He
- **Copyright**: Copyright © 2026 Zhengmao He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.37155 (`arXiv:2610.37155v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries in the compiled preprint (`ordered_filed.tex`, 26 numbered items across Sections 1–9) are formalized unconditionally in Lean 4.

## Module Map

| Module | Sections / Results | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_37155.lean` | Umbrella | Re-exports all four formalization modules |
| `Papers/arxiv_2610_37155/ConeBasis.lean` | §§2.1–2.2, §3 (Lemmas 3.1–3.3) | Positive cones (`conePartialOrder`, `coneIsOrderedRing`), rational coordinate cones (`ratCone`, `basisCoord`, `basisPartialOrder`, `basisLattice`, `basisIsOrderedRing`), quotient basis lifting (`basis_union_of_quotient_basis`), and finite positive basis extensions (`exists_finite_positive_basis_extension`) |
| `Papers/arxiv_2610_37155/ValuationDegree.lean` | §4 (Lemmas 4.1–4.6, Prop. 4.7, Lemma 4.8) | Countable algebraically closed subfield `algSubfield t`, valuation ring domination, rational degree map `degMap`, filtration subspaces `degSubspace`, and residue maps `resLinearMap`; plus literal counterexample `lemma_4_1_counterexample` to Lemma 4.1's base-field typo |
| `Papers/arxiv_2610_37155/CountableLatticeOrder.lean` | §§5–6 (Thm. 5.1, Cor. 5.2, Props. 6.1–6.3) | Layered positive multiplicative `ℚ`-basis `posBasis`, cone contraction (`ratCone_posBasis_inter_posSubspace`), coordinate lattice order (`partialOrderK`, `latticeK`, `isOrderedRingK`), explicit lattice identities (`0 ⊔ i = t`, `0 ⊓ i = i - t`, `1 ⊓ t = 0`), and degree positivity / exclusions |
| `Papers/arxiv_2610_37155/ComplexLatticeOrder.lean` | §§7–9, §1 (Lemma 7.1, Props. 7.2–7.4, Lemmas 8.1–8.2, Prop. 8.3, Thm. 9.1, Prop. 9.2, Thm. 1.1) | Nonprincipal ultrafilter `ℕ` ultrapower `ultrapowerField`, field isomorphism `E ≃+* ℂ` fixing `algSubfield t`, transported compatible lattice order on `ℂ`, ultrafilter coordinate formulas, and continuum cardinality lower bound (`continuum_le_cardinalMk_compatibleComplexOrders`) |

## Main Declarations

- `Papers.arxiv_2610_37155.exists_compatible_lattice_order_complex`: for every real `t > 1` transcendental over `ℚ`, produces a lattice order `L : Lattice ℂ` compatible with complex addition and multiplication, extending the usual order on `ℚ`, satisfying `0 < 1`, `0 ⊔ Complex.I = t`, and `1 ⊓ t = 0`, failing to extend the standard order on `ℝ`, and preserving the order and lattice operations of a countable algebraically closed intermediate field `K : IntermediateField ℚ ℂ` containing `t` and `Complex.I`.
- `Papers.arxiv_2610_37155.continuum_le_cardinalMk_compatibleComplexOrders`: proves that `ℂ` admits at least $2^{\aleph_0}$ distinct compatible lattice orders extending the usual order on `ℚ`.
- `Papers.arxiv_2610_37155.exists_compatible_lattice_order_complex_extending_K`, `Papers.arxiv_2610_37155.not_real_order_extension`, `Papers.arxiv_2610_37155.transported_le_iff_ultrafilter_coord`, `Papers.arxiv_2610_37155.transported_sup_eq_ultrafilter_coord`, `Papers.arxiv_2610_37155.transported_inf_eq_ultrafilter_coord`.

## Verification

Build, linter, module-system, and axiom checks for `Papers.arxiv_2610_37155`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2610_37155'
lake exe axioms --module 'Papers.arxiv_2610_37155'
```
