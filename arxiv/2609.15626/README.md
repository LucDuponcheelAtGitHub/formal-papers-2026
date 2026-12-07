# On Implicit Operations and Balanced Categories (`arXiv:2609.15626v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On implicit operations and balanced categories* by Luca Reggio (`arXiv:2609.15626v1`).

## Source & Attribution

- **Title**: *On implicit operations and balanced categories*
- **Author(s)**: Luca Reggio
- **Copyright**: Copyright © 2026 Luca Reggio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.15626 (`arXiv:2609.15626v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, claims, lemmas, corollaries, and theorems of `arXiv:2609.15626v1` (Sections 1–7) are formalized in `namespace Papers.arxiv_2609_15626` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture or preprint hypotheses.

Foundational results on locally presentable and locally finitely presentable categories cited from Adámek and Rosický (*Locally Presentable and Accessible Categories*, Cambridge University Press, 1994) — well-copoweredness (Theorem 1.58), completeness (Corollary 1.28), closure of finitely generated objects under extremal quotients (Proposition 1.69), representation of objects as directed colimits of finitely generated subobjects (Theorem 1.70), and filtered colimits of regular monomorphisms (Proposition 1.62) — are proved under standard Lean axioms in `PaperLib.CategoryTheory.Presentable.WellCopowered` and `PaperLib.CategoryTheory.Presentable.FinitelyGenerated`.

One minor statement discrepancy in an unnumbered remark in Section 2.1 (where equalizers are needed for the subobject characterisation of extremal generators) is documented with a counterexample (`NoEqualizerCat`) and sharp `[HasEqualizers C]` repair in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2609_15626/Preliminaries.lean` | Section 2 (Defs 2.1–2.3, Lemma 2.4, Remark 2.5, Def 2.6) + `Type v` & `NoEqualizerCat` | `WellCopowered`, `ExtremalMono`, `IsExtremalGenerator`, `isExtremalGenerator_iff_subobject`, `IsExtremalProjective`, `IsExtremalProjectiveGenerator`, `wellPowered_of_isExtremalGenerator`, `exists_extremalEpi_mono_factorisation`, `hasColimits_of_isExtremalGenerator`, `HasESProperty`, `HasSESProperty`, `balanced_tfae`, `NoEqualizerCat`, `not_isExtremalGenerator_noEqualizerGen` |
| `Papers/arxiv_2609_15626/ImplicitOperations.lean` | Section 3 (Def 3.1, Remark 3.2), Section 4 (Defs 4.1, 4.5), Section 5 (Def 5.1, Remark 5.2, Def 5.3) | `functorPower`, `ImplicitPartialOp`, `ImplicitTotalOp`, `ImplicitPartialOp.ExtendsToTotal`, `coyonedaCopowerIso`, `implicitTotalOpEquivHom`, `ImplicitPartialOp.IsRepresentable`, `ImplicitPartialOp.IsContinuous`, `principalSubfunctor`, `Subfunctor.IsPrincipal`, `ImplicitPartialOp.IsPrincipal` |
| `Papers/arxiv_2609_15626/BalancedOperations.lean` | Section 4 (Theorem 4.2, Claim 4.3, Lemma 4.6, Corollary 4.7) & Theorem 1.1(i), (iii) | `deltaToPower`, `extremalEpi_iff_delta_extendsToTotal`, `hasESProperty_tfae`, `hasESProperty_iff_representable_extendsToTotal`, `subfunctor_isCorepresentable_iff_preservesLimits`, `hasESProperty_iff_continuous_extendsToTotal` |
| `Papers/arxiv_2609_15626/ProfiniteCounterexample.lean` | Section 4 (Remark 4.4) | `hasESProperty_addCommGrpCat`, `torsionSubfunctor`, `not_isCorepresentable_torsionSubfunctor`, `torsionNatTransEquivCompatibleZMod`, `torsionParityPartialOp`, `not_extendsToTotal_torsionParityPartialOp`, `implicitTotalOpForgetAbEquivInt` |
| `Papers/arxiv_2609_15626/StrongESOperations.lean` | Section 5 (Theorem 5.4) & Section 1 (Theorem 1.1) | `hasSESProperty_tfae`, `hasSESProperty_iff_principal_extendsToTotal`, `main_characterization`, `main_characterization_balanced` |
| `Papers/arxiv_2609_15626/AmalgamationCoregular.lean` | Section 6 (`AP`, Remark 6.1, Lemma 6.6) | `HasAmalgamationProperty`, `HasEqualizersOfMonos`, `HasPushoutsOfMonos`, `hasAmalgamationProperty_iff_pushout_mono`, `cokernelPairCompMap`, `mono_cokernelPairCompMap`, `epi_of_epi_comp_mono_of_amalgamation`, `exists_epi_isRegularMono_factorisation` |
| `Papers/arxiv_2609_15626/LocallyFinitelyPresentable.lean` | Section 6 (Defs 6.2–6.3, Remark 6.4, Theorem 6.5, Lemma 6.7, Claims 6.8–6.9) | `HasWESProperty`, `hasWESProperty_iff_isIso_of_epi_mono`, `isRegularMono_of_isFinitelyGenerated_dom`, `hasSESProperty_iff_isRegularMono_finitelyGenerated`, `isIso_of_forall_finitelyGenerated_factorisation`, `hasSESProperty_of_hasWESProperty`, `wes_es_ses_tfae` |
| `Papers/arxiv_2609_15626/FinitaryOperations.lean` | Section 7 (Theorem 7.1) & `Type v` specialization | `exists_finite_copower_extremalEpi_of_isFinitelyGenerated`, `hasESProperty_iff_continuous_finitary_extendsToTotal`, `hasESProperty_iff_continuous_fin_extendsToTotal`, `finitary_characterization_tfae` |
| `Papers/arxiv_2609_15626/AlgebraicAndOrderWitnesses.lean` | Intended-domain & sharpness witnesses (`AddCommGrpCat.{0}` and `Bool`) | `isExtremalProjectiveGenerator_int_addCommGrpCat`, `hasSESProperty_addCommGrpCat`, `hasAmalgamationProperty_addCommGrpCat`, `main_characterization_addCommGrpCat`, `isLocallyFinitelyPresentable_bool`, `hasAmalgamationProperty_bool`, `isExtremalProjectiveGenerator_true_bool`, `boolEmptyPartialOp`, `not_extendsToTotal_boolEmptyPartialOp` |

## Formalization Notes

**Paper**: Luca Reggio, *On implicit operations and balanced categories*, `arXiv:2609.15626v1` (`implicit_operations_v1.tex`).

All numbered definitions, lemmas, claims, corollaries, and theorems of `arXiv:2609.15626v1` hold as stated and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). One minor hypothesis omission in an unnumbered remark in Section 2.1 is recorded below together with a counterexample and sharp repair.

---

### 1. Subobject Characterisation of Extremal Generators Requires Equalizers (Section 2.1, lines 190–195)

- **Compiled source location**: `implicit_operations_v1.tex`, Section 2.1 (*Category theory*), lines 190–195 (immediately following the definition of *extremal generator* on lines 182–188, and prior to Lemma 2.4 on lines 207–213 where completeness is introduced).
- **Source statement**: Under the standing assumption of Section 2.1 that $\mathsf{C}$ is a locally small category (line 176), Definition 2.1 defines an object $G$ of $\mathsf{C}$ to be an *extremal generator* if $G$ admits small copowers and, for every object $X$ of $\mathsf{C}$, the canonical morphism $\coprod_{\mathsf{C}(G, X)} G \to X$ is an extremal epimorphism (in particular, an epimorphism; line 180). Lines 190–195 then state that, assuming $G$ admits set-indexed copowers, being an extremal generator is equivalent to the condition that for every object $X$ and every proper subobject $m \colon S \rightarrowtail X$, there exists a morphism $G \to X$ that does not factor through $m$.
- **Statement discrepancy**: In an arbitrary locally small category without equalizers, the proper-subobject condition guarantees the extremal cancellation property ($\varepsilon_X = m \circ p$ with $m$ monic implies $m$ is an isomorphism), but does not by itself imply that $\varepsilon_X \colon \coprod_{\mathsf{C}(G, X)} G \to X$ is an epimorphism (equivalently, that $G$ is a separator); compare F. Borceux, *Handbook of Categorical Algebra 1* (Cambridge University Press, 1994), Proposition 4.5.14, where existence of equalizers is assumed.
- **Counterexample in Lean**: `Papers/arxiv_2609_15626/Preliminaries.lean` constructs a locally small category `Papers.arxiv_2609_15626.NoEqualizerCat` (`instCategoryNoEqualizerCat`) whose objects are sets with no singleton components (`some S`, where every element of $S$ has a distinct companion) together with an additional object `noEqualizerStar` (`none`) having endomorphism group $\mathbb{Z}/2\mathbb{Z}$ (`Bool` under `Bool.xor`), a unique arrow `some S ⟶ none`, and no arrows `none ⟶ some T`. For the distinguished two-element object `noEqualizerGen` (`some Bool`):
  - `hasSmallCopowersOf_noEqualizerGen` proves `HasSmallCopowersOf noEqualizerGen` (with $I$-fold copower $I \times \mathrm{Bool}$);
  - `noEqualizerGen_exists_not_factors` and `noEqualizerGen_exists_not_comp_eq` prove that for every object $X$ and every proper subobject $A \neq \top$ of $X$, there exists $f \colon \mathrm{noEqualizerGen} \to X$ not factoring through $A$;
  - `not_isExtremalGenerator_noEqualizerGen` proves `¬ IsExtremalGenerator noEqualizerGen`, because the canonical copower morphism into `noEqualizerStar` fails to equalize the two distinct automorphisms of `noEqualizerStar`, and hence is not an epimorphism.
- **Formalized repair**: `Papers.arxiv_2609_15626.isExtremalGenerator_iff_subobject` and `Papers.arxiv_2609_15626.isExtremalGenerator_iff_mono` in `Papers/arxiv_2609_15626/Preliminaries.lean` include `[HasEqualizers C]`. Every subsequent result in `arXiv:2609.15626v1` that invokes extremal generators in conjunction with subobjects (Lemma 2.4 onwards) already assumes that $\mathsf{C}$ is complete, where `[HasEqualizers C]` is satisfied automatically.
