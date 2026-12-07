# Logics of Filter Bubbles (`arXiv:2609.21565v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical discrepancies were found in `arXiv:2609.21565v1`. To ensure that effective
constructions and finite decision procedures are kernel/VM-computable rather than `noncomputable`,
the computable grounding translations (`tauProp`, `rhoProp`) take `[FinEnum Ω]`, computable
grounding derivations (`groundingDerivWith`) additionally take an explicit atom witness `p₀ : P`
(with `[Nonempty P]` and `[NeZero m]`), and static decision procedures (`decideStaticSatisfiable`,
`decideStaticValid`, and `DecidablePred` instances) take `[DecidableEq P]` and `[FinEnum Ω]`.
Effective dynamic reduction (`dynRedWith`, `dynRedDerivWith`) and dynamic decision procedures
(`decideDynamicSatisfiableWith`, `decideDynamicValidWith`, `decideDynamicSatisfiable`,
`decideDynamicValid`, and `DecidablePred` instances) take `[Inhabited P]`, `[FinEnum P]`,
`[FinEnum Ω]`, `[EffectiveFeed]` / `[EffectiveFeeds]` (explicitly enumerating feed events), and
`[DecidableGridComparison]`. The strong completeness theorems (`h0Proves_iff_staticConsequence` and
`hdProves_iff_dynamicConsequence`) retain their exact `[Nonempty P]` / `[Fintype]` hypotheses.

## Source & Attribution

- **Title**: *Logics of Filter Bubbles*
- **Author(s)**: Lei Li, Jialiang Yan
- **Copyright**: Copyright © 2026 Lei Li, Jialiang Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21565 (`arXiv:2609.21565v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the compiled content of Lei Li and Jialiang Yan's *Logics of Filter
Bubbles* (`arXiv:2609.21565v1`) inside `namespace Papers.arxiv_2609_21565`, structured across the
modules in `Papers/arxiv_2609_21565/*.lean`. Every definition, lemma, proposition, theorem,
corollary, and worked example (including Figure 1) is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom megatheorems or unproved assumptions.

## Module Overview & Source Correspondence

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `StaticSemantics.lean` | Sections 2.1–2.3 | `ThresholdGrid`, `ThresholdGrid.add` ($\oplus$), `StaticModel`, `IsStaticNetworkModel`, `StaticModel.dist` ($d_M$), `StaticModel.ofGridDist`, `StaticFormula` ($\mathcal{L}_0$), `StaticFormula.IsThresholdFree` ($\mathcal{L}_@$), `StaticModel.Satisfies`, `StaticFormula.StaticConsequence`, `StaticModel.IsBubble`, `StaticFormula.bubbleFormula` ($B_I^{\varepsilon,\eta}$), Proposition 2.2 `modelValid_bubbleFormula_iff` |
| `StaticHilbert.lean` | Section 2.4 | `StaticContext`, `H0DerivTree`, `H0Provable`, `H0Proves`, soundness `h0Proves_sound`, derived rule $(\mathrm{Gen}_@)$ `h0Provable_genAt`, deduction theorem `h0Proves_imp_iff` |
| `StaticCompleteness.lean` | Section 2.4 | `GroundVar`, `tauProp` ($\tau_i$), `rhoProp` ($\rho_\varphi$), Lemma 2.3 `satisfies_iff_tauProp_eval`, `groundingDerivWith` & `h0Provable_grounding`, `frameAxiomProp` ($C_{\mathrm{t}}$), `h0Provable_frameAxiom`, Theorem 2.4 `h0Proves_iff_staticConsequence`, Corollary 2.5 `decideStaticSatisfiable_eq_true_iff` & `decideStaticValid_eq_true_iff` |
| `NetworkFeedUpdate.lean` | Sections 3.1–3.2 | `StaticModel.attitudeSet` ($S_M$), `IsNormalizedPseudometric`, `gridCeil` ($\lceil x \rceil_G$), `gridCeil_le_iff`, `IsNetworkModel`, Proposition 3.2 `isStaticNetworkModel_of_isNetworkModel`, `FeedSpec`, `IsFeedModel`, `FeedModel`, `FeedModel.selectedEvent`, `StaticModel.feedUpdate` ($M \otimes \mathcal{F}$), Proposition 3.5 `isNetworkModel_feedUpdate` |
| `DynamicSemantics.lean` | Sections 4.1–4.3 | `DynamicFormula` ($\mathcal{L}_D$), `StaticFormula.toDynamic`, `StaticModel.DynSatisfies`, `DynamicFormula.DynamicConsequence`, `StaticFormula.profileFormula` ($\mathbb{P}_S^{\mathcal{F}}(i)$), `StaticFormula.updatedSimilarity` ($\mathbb{T}_r^{\mathcal{F}}(i, j)$), Lemma 4.1 `modelValid_updatedSimilarity_iff`, `DynamicFormula.bubbleFormation` ($\mathbb{F}_{\mathcal{F}}$), `DynamicFormula.bubblePersistence` ($\mathbb{R}_{\mathcal{F}}$), `DynamicFormula.bubbleDissolution` ($\mathbb{D}_{\mathcal{F}}$), Proposition 4.2 `dynModelValid_upd_bubbleFormula_iff` |
| `DynamicHilbert.lean` | Section 4.4 | `StaticFormula.exactProfile` ($\pi_S$), `DynamicContext`, `HDDerivTree`, `HDProvable`, `HDProves` ($H_D$ with $(\mathrm{Net}_r)$ and the six $(\mathrm{RA}\text{-}\cdot)$ schemes), soundness `hdProves_sound`, embedding `H0Proves.toHDProves`, deduction theorem `hdProves_imp_iff` |
| `DynamicCompleteness.lean` | Section 4.4 | `EffectiveFeed`, `EffectiveFeeds`, `DecidableGridComparison`, `elimUpdateStep` ($R_{\mathcal{F}}$), `elimUpdates` ($U$), `elimThresholds` ($T$), `dynRed` ($\mathrm{red} = T \circ U$), `dynRedWith`, Lemma 4.3 `isThresholdFree_dynRed`, `dynRedDeriv`, `dynRedDerivWith` & `hdProvable_dynRed`, `StaticModel.toNetworkModel`, Theorem 4.4 `hdProves_iff_dynamicConsequence`, Corollary 4.5 `decideDynamicSatisfiableWith_eq_true_iff`, `decideDynamicValidWith_eq_true_iff`, `decideDynamicSatisfiable_eq_true_iff` & `decideDynamicValid_eq_true_iff` |
| `BubbleExample.lean` | Section 4.3 & Figure 1 | `hammingProfileDist` ($\delta_{\mathrm{H}}$), `instIsNormalizedPseudometricHamming`, `exampleModel`, `not_exampleModel_isBubble`, `exampleFeed`, `exampleModel_feedUpdate_isBubble`, `exampleModel_dynModelValid_bubbleFormation` |
