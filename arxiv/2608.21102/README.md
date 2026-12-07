# A Mayer–Vietoris Calculus for Regular Denominators (`arXiv:2608.21102`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Elena Caviglia** and **Amartya Goswami**, *A Mayer-Vietoris calculus for regular denominators* (`arXiv:2608.21102`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, megatheorems, or external hypotheses.

## Formalization Notes

Paper: Elena Caviglia and Amartya Goswami, *A Mayer-Vietoris calculus for regular denominators*, `arXiv:2608.21102`.

None.

## Source & Attribution

- **Title**: *A Mayer-Vietoris calculus for regular denominators*
- **Author(s)**: Elena Caviglia, Amartya Goswami
- **Copyright**: Copyright © 2026 Elena Caviglia, Amartya Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21102 (`arXiv:2608.21102v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a commutative ring $A$ and an ideal $I \subseteq A$, an element $a \in A$ is a *regular denominator* for $I$ (`a ∈ regDenomSet I`) when multiplication by $a$ on $A/I$ (`mulModMap I a`) is injective, equivalently $(I : a) = I$. All results and examples in Sections 1–5 of `arXiv:2608.21102` are formalized inside `namespace Papers.arxiv_2608_21102` under standard Lean axioms:

1. **Algebraic Mayer–Vietoris six-term exact sequence (Section 2)**: Starting from $0 \to A/(I \cap J) \to A/I \oplus A/J \to A/(I + J) \to 0$, multiplication by $a \in A$ induces the exact sequence
   $$0 \to K_a^{I \cap J} \xrightarrow{\eta_a} K_a^I \oplus K_a^J \xrightarrow{\alpha_a} K_a^{I + J} \xrightarrow{\delta_a} C_a^{I \cap J} \xrightarrow{\beta_a} C_a^I \oplus C_a^J \xrightarrow{\gamma_a} C_a^{I + J} \to 0,$$
   the colon-ideal description $\ker(\delta_a) = ((I : a) + (J : a))/(I + J)$, the colon-sum criterion $a \in S_I \cap S_J \iff (I : a) + (J : a) = I + J$ for $a \in S_{I \cap J}$, and the inclusion chain $S_{I \cap J} \cap S_{I + J} \subseteq S_I \cap S_J \subseteq S_{I \cap J}$ with equality $S_I \cap S_J = S_{I \cap J}$ when $I + J = A$.
2. **Associated primes, antichain classification, and local length formula (Section 3)**: Over a Noetherian ring $A$, $S_I = A \setminus \bigcup_{P \in \mathrm{Ass}_A(A/I)} P = A \setminus \bigcup_{P \in \mathrm{MaxAss}_A(A/I)} P$, denominator-equivalence classes of proper ideals are in bijection with finite nonempty antichains in $\mathrm{Spec}(A)$ (`denomEquivClassEquivAntichain`), every class contains a unique radical ideal $I_{\mathcal{P}} = \bigcap_{P \in \mathrm{MaxAss}_A(A/I)} P$ satisfying $\sqrt{I} \subseteq I_{\mathcal{P}}$ (with equality iff $A/I$ has no embedded primes), the Mayer–Vietoris sequence bounds $\mathrm{Ass}_A(A/(I \cap J))$, and over a Noetherian local ring $(A, \mathfrak{m})$ with $(I \cap J) + aA$ $\mathfrak{m}$-primary all eight kernels and cokernels have finite length and satisfy the alternating length identity (`length_mayerVietoris_alternating_sum`).
3. **Flat base change and multiplicative determinant loci (Section 4)**: Flat ring homomorphisms preserve regular denominators, faithfully flat homomorphisms both preserve and reflect them, and for finite locally free quotients $B/I$ over $A$ (`[Module.Finite A (B ⧸ I)] [Module.Projective A (B ⧸ I)]`, equivalently `[Module.FinitePresentation A (B ⧸ I)] [Module.Flat A (B ⧸ I)]`) the fiberwise regular-denominator locus $U_I(b) \subseteq \mathrm{Spec}(A)$ equals the principal open set $D(\det(\mu_b^I))$ defined by `LinearMap.projectiveDet`, satisfying $\det(\mu_b^I)\det(\mu_b^J) = \det(\mu_b^{I \cap J})\det(\mu_b^{I + J})$ and $U_I(b) \cap U_J(b) = U_{I \cap J}(b) \cap U_{I + J}(b)$.
4. **Concrete polynomial, power-series, localization, and family examples (Sections 2–5)**: All sixteen examples across Sections 2–5 are formalized on `MvPolynomial`, `Polynomial`, `MvPowerSeries`, `PowerSeries`, `Localization.Away`, and product algebras.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_21102/Basic.lean` | `mulModMap`, `regDenomKer`, `regDenomCoker`, `regDenomCokerEquivQuot`, `regDenomSet`, and the Mayer–Vietoris short exact sequence (`mvIncl`, `mvProj`, `exact_mvIncl_mvProj`). |
| `Papers/arxiv_2608_21102/MayerVietoris.lean` | Section 2: Theorem 2.1 (`mayerVietoris_exactSequence`), Remark 2.2 (`ker_mvDelta_eq`, `mvDelta_injective_iff`), Proposition 2.3 (`mem_regDenomSet_inter_iff_colon_sup_eq`), and Proposition 2.5 (`regDenomSet_inf_inter_regDenomSet_sup_subset`, `regDenomSet_inter_subset_regDenomSet_inf`, `regDenomSet_inter_eq_regDenomSet_inf_of_isCoprime`). |
| `Papers/arxiv_2608_21102/Noetherian.lean` | Section 3: Theorem 3.1, Corollary 3.3, `DenomEquiv`, Proposition 3.5 (`denomEquivClassEquivAntichain`, `existsUnique_isRadical_denomEquiv`), Corollary 3.7, Remark 3.9, and Proposition 3.10. |
| `Papers/arxiv_2608_21102/LocalLength.lean` | Section 3: Proposition 3.12 (`isFiniteLength_regDenomKer_of_le`, `isFiniteLength_regDenomCoker_of_le`, `length_mayerVietoris_alternating_sum`, `length_mayerVietoris_alternating_sum_of_isPrimary`). |
| `Papers/arxiv_2608_21102/BaseChange.lean` | Section 4: Proposition 4.1, Proposition 4.3 (`fiberRegDenomLocus_eq_basicOpen`, `isOpen_fiberRegDenomLocus`), and Theorem 4.5 (`projectiveDet_mulModMap_mul_eq`, `fiberRegDenomLocus_inter_eq`). |
| `Papers/arxiv_2608_21102/MonomialExamples.lean` | Section 2 Examples 2.4, 2.6, 2.7 and Section 5 Example 5.3 in `k[u, x, y]` and `k[x, y]`. |
| `Papers/arxiv_2608_21102/ComaximalExamples.lean` | Section 5 Examples 5.1 and 5.2 in `ℝ[x, y]` and `ℚ[x, y, z]`. |
| `Papers/arxiv_2608_21102/EmbeddedPrimeExamples.lean` | Section 3 Examples 3.2 and 3.8 on `(x^2, xy)` in `k[x, y]`. |
| `Papers/arxiv_2608_21102/NoetherianExamples.lean` | Section 3 Examples 3.4, 3.6, and 3.11 on `(xy)`, `(x^2 y^3)`, and `(x), (y)` in `k[x, y]`. |
| `Papers/arxiv_2608_21102/PowerSeriesExample.lean` | Section 3 Example 3.13 in `k⟦x, y⟧` (`MvPowerSeries (Fin 2) k`). |
| `Papers/arxiv_2608_21102/BaseChangeExamples.lean` | Section 4 Examples 4.2 and 4.6 (`ℤ → ℤ[t]`, `ℤ → ℤ[1/2]`, `A × A`) plus non-free locally free witness over `ℚ × ℚ`. |
| `Papers/arxiv_2608_21102/QuadraticFamilyExamples.lean` | Section 4 Example 4.4 (`k[t][x] ⧸ (x^2 - t)`) and Section 5 Example 5.4 (`ℚ[t][x]` comaximal quadratics). |
| `Papers/arxiv_2608_21102.lean` | Top-level umbrella re-exporting all modules of the formalization. |
