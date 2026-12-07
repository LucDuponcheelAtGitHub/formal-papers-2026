# The Factorization System of a Radical on a Homological Category (`arXiv:2607.23105`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dali Zangurashvili, *The factorization system of a radical on a homological category* (`arXiv:2607.23105`).

## Formalization Notes

The following minor discrepancy was found in `Factorization_system.tex` (`arXiv:2607.23105`) during formalization:

### 1. Theorem 3.1 (`Factorization_system.tex:281`) — Normality of the Induced Product Map

- **Source statement** (`Factorization_system.tex:275-282`):
  > Let $\mathcal{C}$ be a homological category. ... if $m$ and $m'$ are normal subobjects whose intersection is the zero subobject, then there exists a unique morphism $t : C \times C' \to D$ making the diagram commutative. Moreover, $t$ itself is a **normal subobject**, which is the supremum of $m$ and $m'$ in the partially ordered class of subobjects of $D$.

- **Note**: In an arbitrary homological category (as opposed to a semi-abelian or abelian category), the unique morphism $t : C \times C' \to D$ induced by two disjoint normal subobjects $m : C \rightarrowtail D$ and $m' : C' \rightarrowtail D$ is always a **monomorphism** and the **supremum** of $m$ and $m'$ in the poset of subobjects of $D$ (cf. Borceux–Bourn, *Mal'cev, Protomodular, Homological and Semi-Abelian Categories*, Propositions 3.3.1–3.3.2), but $t$ need **not** be a *normal* monomorphism.

- **Counterexample (verified under standard Lean axioms)**:
  Take $\mathcal{C} = \mathbf{TfAb}$, the full subcategory of torsion-free abelian groups inside $\mathbf{Ab}$ (which is homological by Lemma 4.1 applied to the classical torsion radical on $\mathbf{Ab}$, proved as `Papers.arxiv_2607_23105.isHomological_tfAb`). Inside $D = \mathbb{Z} \times \mathbb{Z}$, consider:
  - $m_1 : \mathbb{Z} \rightarrowtail \mathbb{Z} \times \mathbb{Z}$, $a \mapsto (a, 0)$ (kernel of $(x, y) \mapsto y$, hence normal in $\mathbf{TfAb}$),
  - $m_2 : \mathbb{Z} \rightarrowtail \mathbb{Z} \times \mathbb{Z}$, $b \mapsto (b, 2b)$ (kernel of $(x, y) \mapsto 2x - y$, hence normal in $\mathbf{TfAb}$).
  Their pullback is $0$, and the unique induced morphism $t : \mathbb{Z} \times \mathbb{Z} \to \mathbb{Z} \times \mathbb{Z}$ is $t(a, b) = (a + b, 2b)$ with image $\mathbb{Z} \times 2\mathbb{Z}$. Any morphism $f : \mathbb{Z} \times \mathbb{Z} \to Y$ into a torsion-free abelian group $Y$ vanishing on $\operatorname{im}(t)$ satisfies $2 f(0, 1) = f(0, 2) = 0$, hence $f(0, 1) = 0$ by torsion-freeness, so $f = 0$; therefore $t$ cannot be the kernel of any morphism in $\mathbf{TfAb}$.

  Formalized disproof:
  - `Papers.arxiv_2607_23105.not_isNormalMono_prodDescCounterexample`
  - `Papers.arxiv_2607_23105.not_forall_isNormalMono_prod_desc_in_homological_category`

- **Adjusted formulation and downstream impact**:
  Weakening "normal subobject" in the conclusion of Theorem 3.1 to "monomorphism (subobject)" restores validity in every homological category (`Papers.arxiv_2607_23105.existsUnique_prod_desc_of_disjoint_normalMonos` and `Papers.arxiv_2607_23105.mono_and_isLUB_of_prod_desc_of_disjoint_normalMonos`). No downstream proof in Section 3 or Section 4 uses normality of $t$ (only that $t$ is a monomorphism and the supremum of $m$ and $m'$), so Propositions 3.2–3.4 and all of Section 4 hold verbatim and are formalized in full.

## Source & Attribution

- **Title**: *The factorization system of a radical on a homological category*
- **Author(s)**: Dali Zangurashvili
- **Copyright**: Copyright © 2026 Dali Zangurashvili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23105 (`arXiv:2607.23105v1`); arXiv math.CT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, lemmas, theorems, and corollaries of Sections 2–4 of `Factorization_system.tex` (`arXiv:2607.23105`) are formalized in `namespace Papers.arxiv_2607_23105` on canonical `Mathlib` and `PaperLib` categorical carriers (`CategoryTheory.IsHomological`, `CategoryTheory.IsNormalMono`, `CategoryTheory.MorphismProperty.IsOrthogonalFactorization`, `CategoryTheory.Reflective`, `CategoryTheory.Functor.IsFibered`, `CategoryTheory.WellPowered`). (Expository Example 4.5 and Remark 4.6 in Section 4 are non-theorem commentary and advance the shared LaTeX `[theo]` section counter.)
- **Formalization note**: Theorem 3.1 (`Factorization_system.tex:281`) asserts literally that the induced product morphism `t : C × C' ⟶ D` of two disjoint normal subobjects is a *normal* subobject; this is false in a general homological category (counterexample in torsion-free abelian groups proved in `ExamplesAndErrata.lean`), and the sharp amended statement (`Mono t` and `IsLUB {m, m'} t`) is proved in `HomologicalPrelims.lean` and suffices for all downstream results in Sections 3–4. See [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_23105/Defs.lean` | Product inclusions (`leftIncl`, `rightIncl`), slice adjunction (`sliceRightAdjoint`, `sliceAdjunction`), `IsSemiLeftExact`, `IsTrivialCovering`, `HomologicalRadical`, `TorsionFree`, and `IsIdempotent`. |
| `Papers/arxiv_2607_23105/TransportFactorization.lean` | Section 2 transport of orthogonal factorization systems (Theorems 2.1, 2.3, 2.6; Corollaries 2.2, 2.4; Proposition 2.5; Lemma 2.7; eq. `(2.6)`). |
| `Papers/arxiv_2607_23105/HomologicalPrelims.lean` | Homological category preliminaries (Propositions 2.8, 2.9) and amended Theorem 3.1 (couniversal property of products). |
| `Papers/arxiv_2607_23105/NormalSuprema.lean` | Section 3 suprema of normal subobjects (Propositions 3.2, 3.3, 3.4). |
| `Papers/arxiv_2607_23105/RadicalFactorization.lean` | Section 4 radicals on homological categories (Lemma 4.1; Propositions 4.2, 4.3, 4.7, 4.8; Theorems 4.4, 4.9). |
| `Papers/arxiv_2607_23105/ExamplesAndErrata.lean` | Concrete torsion radical on `AddCommGrpCat.{0}` instantiating Theorems 4.4 and 4.9, plus the `TfAb` counterexample to literal Theorem 3.1. |

## Paper-to-Lean Correspondence

| Paper Result (`Factorization_system.tex`) | Lean Declaration (`Papers.arxiv_2607_23105.*`) |
|:--- |:--- |
| Theorem 2.1 | `isOrthogonalFactorization_of_sliceRightAdjoint_full` |
| Corollary 2.2 | `isOrthogonalFactorization_of_isFibered`, `mem_urlp_inverseImage_iff_isCartesian_of_isFibered` |
| Equation `(2.6)` | `inverseImage_eq_ullp_strictMap`, `inverseImage_eq_ullp_map`, `urlp_inverseImage_eq_urlp_ullp_map` |
| Theorem 2.3 | `isOrthogonalFactorization_of_adjunction_sliceRightAdjoint_full` |
| Semi-left-exact $\iff$ admissible (L175) | `isSemiLeftExact_iff_forall_sliceRightAdjoint_full_faithful` |
| Corollary 2.4 | `isOrthogonalFactorization_of_isSemiLeftExact` |
| Proposition 2.5 | `mem_urlp_ullp_of_isTrivialCovering`, `mem_urlp_ullp_iff_isTrivialCovering_of_isSemiLeftExact` |
| Theorem 2.6 | `isOrthogonalFactorization_of_complete_wellPowered` |
| Lemma 2.7 | `urlp_le_right_of_left_le`, `mem_urlp_iff_isIso_pullback` |
| Proposition 2.8 | `normalMono_hasCokernel_and_isKernel`, `regularEpi_isCokernel_of_kernel` |
| Proposition 2.9 | `mono_right_of_isPullback_left`, `isPullback_right_of_isIso_left`, `isRegularEpi_mid_of_isRegularEpi_outer` |
| Theorem 3.1 (repaired; see [Formalization Notes](#formalization-notes)) | `isNormalMono_leftIncl`, `isNormalMono_rightIncl`, `isZero_pullback_leftIncl_rightIncl`, `existsUnique_prod_desc_of_disjoint_normalMonos`, `mono_and_isLUB_of_prod_desc_of_disjoint_normalMonos`, `not_forall_isNormalMono_prod_desc_in_homological_category` |
| Proposition 3.2 | `intersection_isNormalMono`, `image_quotient_isNormalMono_and_disjoint`, `normalSup_diagram_isLUB`, `exists_normalSup` |
| Proposition 3.3 | `cokernel_of_right_incl_in_normalSup`, `cokernel_of_left_incl_in_normalSup` |
| Proposition 3.4 | `isRegularEpi_comp_cokernel_iff_isIso_sup`, `tfae_normalSup_isIso`, `isRegularEpi_comp_cokernel_iff_sup_eq_top` |
| Lemma 4.1 | `torsionFree_of_mono`, `isRegularEpi_torsionFree_iff`, `isHomological_torsionFree` |
| Proposition 4.2 | `mem_inverseImage_regularEpi_iff`, `mem_inverseImage_regularEpi_iff_sup_eq_top_of_isNormalMono_image`, `mem_inverseImage_regularEpi_iff_sup_eq_top_of_abelian` |
| Proposition 4.3 | `mem_urlp_inverseImage_regularEpi_iff`, `mem_urlp_inverseImage_regularEpi_iff_subobject` |
| Theorem 4.4 | `urlp_ullp_mono_eq_urlp_inverseImage_regularEpi`, `isOrthogonalFactorization_of_complete_wellPowered_radical` |
| Proposition 4.7 | `isSemiLeftExact_iff_isIdempotent` |
| Proposition 4.8 | `mem_urlp_ullp_mono_iff_of_isIdempotent`, `mem_urlp_ullp_mono_iff_subobject_of_isIdempotent` |
| Theorem 4.9 | `isOrthogonalFactorization_of_isIdempotent_radical`, `factorization_system_of_isIdempotent_radical` |
