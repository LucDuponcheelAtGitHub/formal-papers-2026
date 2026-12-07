# Non-Derivability Results in Polymorphic Dependent Type Theory (`arXiv:2603.04014`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Herman Geuvers, *"Non-Derivability Results in Polymorphic Dependent Type Theory"* (`arXiv:2603.04014v1`; EPTCS 441, 2026, pp. 148–165).

All declarations in `Papers/arxiv_2603_04014/` live in `namespace Papers.arxiv_2603_04014` (using sub-namespaces `LambdaP2` and `LambdaP2Ext`), and all proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Non-Derivability Results in Polymorphic Dependent Type Theory*
- **Author(s)**: Herman Geuvers
- **Copyright**: Copyright © 2026 Herman Geuvers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.04014 (`arXiv:2603.04014`); DOI: https://doi.org/10.4204/EPTCS.441.9; EPTCS 441, 2026, pp. 148-165
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Herman Geuvers, *Non-Derivability Results in Polymorphic Dependent Type Theory*, `arXiv:2603.04014v1` (`SBpaper.tex`; EPTCS 441, 2026, pp. 148–165, DOI `10.4204/EPTCS.441.9`).

- **Sections covered (Sections 1–5)**: Every compiled definition, construction, example, lemma, proposition, and theorem in Sections 1–5 of `arXiv:2603.04014v1` is formalized using standard Lean axioms, building on shared combinatory-algebra and polyset infrastructure in `PaperLib/Computability/TypeTheory/WeaklyExtensionalCA.lean` and `PaperLib/Computability/TypeTheory/PolysetModel.lean`. Section 6 (*Conclusion and Discussion*) consists of informal discussion and open research questions with no numbered definitions or theorems.
- **Theorem 5.11 formulation (`HasNatIterator`)**: In $\lambda P2 + \mathrm{Id} + \mathsf{UIP}$, requiring only a bare signature $N : \star,\, z : N,\, s : N \to N$ is insufficient for non-derivability of induction, because taking $N := (\mathsf{true} =^{\mathsf{bool}} \mathsf{true})$, $z := \mathsf{refl}$, and $s := \lambda \_.\,\mathsf{refl}$ admits a closed proof of induction using $\mathsf{UIP}$. Accordingly, `Papers.arxiv_2603_04014.LambdaP2Ext.not_exists_hasType_extIndNatFor_of_iterator` states Theorem 5.11 for any closed representation `(N, z, s)` equipped with a propositionally verified polymorphic iterator (`HasNatIterator`), instantiated non-vacuously on Church numerals (`churchNatIterator`).

Three discrepancies in `arXiv:2603.04014v1` (`SBpaper.tex`) are explicitly checked, refuted under standard Lean axioms, and paired with sharp repairs:

### 1. Typographical Slip in Printed `(var)` and `(weak)` Rules (`SBpaper.tex:500–510`)

- **Location**: `SBpaper.tex:500–510` (`arXiv:2603.04014v1`, Definition 2.1).
- **Discrepancy and formal refutation**: In the displayed inference rules for $\lambda P2$, `(var)` prints the weakening conclusion $\Gamma, v : T \vdash M : U$ (from premises $\Gamma \vdash T : \star/\Box$ and $\Gamma \vdash M : U$) rather than $\Gamma, v : T \vdash v : T$, while `(weak)` prints its own conclusion $\Gamma, v : T \vdash M : U$ as its first premise instead of $\Gamma \vdash M : U$. Under the literal printed rules (`Papers.arxiv_2603_04014.LambdaP2.LiteralPrintedHasType`), no term variable `tvar n` can ever be typed in any context (`Papers.arxiv_2603_04014.LambdaP2.not_literalPrintedHasType_tvar` in [`Typing.lean`](Papers/arxiv_2603_04014/Typing.lean)).
- **Repair**: `Papers.arxiv_2603_04014.LambdaP2.HasType` uses the standard Pure Type System `(var)` and `(weak)` rules indicated by the accompanying prose (`SBpaper.tex:541–550`), under which all Section 2–4 derivations and theorems hold.

### 2. Typographical Period in the Domain of $\mathsf{Ind}^{\mathsf{Quot}}$ (`SBpaper.tex:852`)

- **Location**: `SBpaper.tex:852` (`arXiv:2603.04014v1`, Definition 2.7 item 6).
- **Discrepancy and repair**: The conclusion of $\mathsf{Ind}^{\mathsf{Quot}}$ is printed with a period as $\Pi y : \sigma.\ R.\ P\ y$ instead of $\Pi y : \sigma / R.\, P\ y$ (matching $P : \sigma / R \to \star$ on line 850 and Example 2.8 on line 898). `Papers.arxiv_2603_04014.LambdaP2.StrongParametricQuotientSpec.indQuot_ty` in [`Quotients.lean`](Papers/arxiv_2603_04014/Quotients.lean) uses the well-typed quotient domain `substQuot Q.quotBody σ R` ($\sigma / R$).

### 3. Unrestricted Soundness of $\lambda P2^\Sigma$ in `genIdRefl` (Lemma 5.4, `SBpaper.tex:1380–1383`)

- **Location**: `SBpaper.tex:1380–1383` (`arXiv:2603.04014v1`, Section 5, Lemma 5.4).
- **Discrepancy and counterexample**: Lemma 5.4 asserts without proof that `genIdRefl` is sound for all of $\lambda P2^\Sigma$ ($\lambda P2$ extended with strong $\Sigma$-types). While Lemma 5.3 (`SBpaper.tex:1354–1368`, formalized as `Papers.arxiv_2603_04014.LambdaP2Ext.depSum_mem_genIdRefl`) shows that `genIdRefl` is closed under semantic dependent sums $\Sigma_{t \in X} F(t)$ when the semantic family $F$ is *proper* ($F(\mathsf{refl}) = \emptyset \implies \forall t \in X,\, F(t) = \emptyset$), syntactic type families $x : \sigma \vdash \tau : \star$ in $\lambda P2^\Sigma$ need not interpret to proper families in `genIdRefl`. For the closed type $\Sigma x : \mathsf{bool}.\, x =_{\mathsf{bool}} \mathsf{true}$ (`Papers.arxiv_2603_04014.LambdaP2Ext.sigmaCounterexampleType`), the fiber at `reflVal` is empty whereas the fiber at `kComb` contains `iComb` (`not_isProperFamily_sigmaCounterexample`), so its semantic interpretation is outside `genIdRefl` (`evalExtCtor_sigmaCounterexampleType_notMem_genIdRefl`), and eliminating a boolean variable into this $\Sigma$-type yields a well-typed open term whose interpretation at `reflVal` falls outside the empty interpretation of its type (`term_soundness_counterexample_in_genIdRefl`).
- **Formal refutation and non-vacuity**: Disproved under standard Lean axioms for both conversion modes (`ExtConv` and `ExactExtConv`) in `Papers.arxiv_2603_04014.LambdaP2Ext.not_soundness_cfgSigma_type_in_genIdRefl`, `Papers.arxiv_2603_04014.LambdaP2Ext.not_soundness_cfgSigma_type_in_genIdRefl_exactConv`, `Papers.arxiv_2603_04014.LambdaP2Ext.not_soundness_cfgSigma_term_in_genIdRefl`, and `Papers.arxiv_2603_04014.LambdaP2Ext.not_soundness_cfgSigma_term_in_genIdRefl_exactConv`, alongside the standing-hypothesis non-vacuity witness `Papers.arxiv_2603_04014.LambdaP2Ext.lemma_5_4_hypotheses_nonvacuous` ([`ExtSoundness.lean`](Papers/arxiv_2603_04014/ExtSoundness.lean)).
- **Sharp repairs**: Full $\lambda P2^{\Sigma, =, \mathsf{UIP}}$ is unconditionally sound in `PolysetStructure.full LambdaId` (`Papers.arxiv_2603_04014.LambdaP2Ext.soundness_full`), and $\Sigma$-formation in `genIdRefl` is sound whenever the semantic fiber family satisfies `IsProperFamily` (`Papers.arxiv_2603_04014.LambdaP2Ext.sigmaForm_mem_genIdRefl_of_proper`).
- **Downstream impact**: None on the formal statement of Theorem 5.11, which is stated in $\lambda P2 + \mathrm{Id} + \mathsf{UIP}$ (`cfgIdUIP`, without $\Sigma$-types) and relies solely on Lemmas 5.6, 5.7, 5.8, and 5.10 (`SBpaper.tex:1509–1510`), so every subsequent theorem in Section 5 is formalized in full (note, however, that the paper's abstract and Section 6 conclusion informally mention $\Sigma$-types alongside identity types and $\mathsf{UIP}$).

## Module Map

### Shared `PaperLib/` Prerequisites

- `PaperLib/Computability/TypeTheory/WeaklyExtensionalCA.lean` — Weakly extensional combinatory algebras (`IsWeaklyExtensional`), untyped $\lambda\beta c$-terms (`LambdaTerm`), Church–Rosser confluence (`isChurchRosser_betaCStep`), and quotient models `LambdaQuot` / `LambdaBeta`.
- `PaperLib/Computability/TypeTheory/PolysetModel.lean` — Polyset structures (`PolysetStructure`), canonical models (`full`, `simple`, `proofIrrelevance`, `generated`, `power`), predicative kind/constructor values (`KindVal`, `ConstructorVal`), semantic Leibniz equality (`leibnizSet`), and semantic induction (`semIndNat`).

### Paper Modules (`Papers/arxiv_2603_04014/`)

- `Papers/arxiv_2603_04014.lean` — Root export module re-exporting all 17 paper submodules.
- `Syntax.lean` — Section 2 two-sorted de Bruijn syntax, renaming/substitution, $\beta$-reduction, and confluence for $\lambda P2$.
- `Typing.lean` — Section 2 typing contexts, `HasType`, substitution admissibility, inversion, subject reduction, syntactic classification, and printed `(var)`/`(weak)` disproof (`not_literalPrintedHasType_tvar`).
- `Encodings.lean` — Sections 1 & 2.1 impredicative connectives, Church numerals/booleans, Leibniz equality, relativized natural numbers, and second-order existentials (Examples 2.3–2.4).
- `Streams.lean` — Section 2.1 impredicative streams, existential-coalgebra isomorphism, corecursor, bisimulation, coinduction, and uniqueness formulas (Example 2.5).
- `BoolStreams.lean` — Section 4 boolean streams $s_1, s_2$, closed proof `hasType_s1_bisim_s2` of $s_1 \sim s_2$, and $\beta$-inconvertibility `not_betaConv_s1Stream_s2Stream`.
- `Quotients.lean` — Section 2.2 definable polymorphic quotients (Definition 2.6), parametric/strong quotient specifications (Definition 2.7), and trivial Leibniz quotient on `natType` (Example 2.8).
- `PolysetSemantics.lean` — Section 3 polyset models (`PolysetModel`), interpretations `evalTerm`/`evalKind`/`evalCtor`/`evalType`, conversion invariance, and soundness (`HasType.soundness`).
- `NonDerivability.lean` — Section 4 semantic validity, Leibniz characterization (Lemma 4.2), non-derivability of stream coinduction and corecursor uniqueness (Theorem 4.3), Section 2.2 $\widehat{\mathsf{cls}}\, y = y$ derivation, and non-definability of parametric quotients (Theorem 4.4).
- `LambdaId.lean` — Section 5 untyped calculus $\Lambda\mathsf{id}$ (`IdConst`, `IdTerm`), Church–Rosser theorem (`isChurchRosser_idStep`), WECA quotient `LambdaId`, `genIdRefl`, and $\le_{\mathsf{refl}}$ top-simulation (`LambdaId.ne_reflVal_of_iterator`).
- `ExtSyntax.lean` — Section 2.1/5 two-sorted de Bruijn syntax and substitutions for $\lambda P2^{\Sigma, =, \mathsf{UIP}}$.
- `ExtConfluence.lean` — Left-linear and verbatim reductions (`ExtStep`, `ExactExtStep`) and Church–Rosser theorem (`isChurchRosser_extStep`).
- `ExtTyping.lean` — Configurable typing (`ExtConfig`, `HasType`), `uipType`, `funExtType`, conversion transfer, renaming, and substitution.
- `ExtMetatheory.lean` — Generation lemmas, type correctness, context conversion, subject reduction, and syntactic classification for $\lambda P2^{\Sigma, =, \mathsf{UIP}}$.
- `ExtSemantics.lean` — Configurations (`cfgPure`–`cfgFull`), `Id`/`Leibniz` equivalence (`idToLeibnizTerm`, `leibnizToIdTerm`), proper families & `depSum` closure (Lemma 5.3), and semantic identity sets `semIdSet` (Definition 5.5, Lemma 5.6).
- `ExtEval.lean` — Polyset interpretation `evalExtTerm`/`evalExtKind`/`evalExtCtor`, substitution, and `ExtConv` invariance.
- `ExtSoundness.lean` — Semantic UIP validity (Lemma 5.8), soundness of $\lambda P2 + \mathrm{Id} + \mathsf{UIP}$ (Lemma 5.7), full-model and proper-family $\Sigma$-soundness repairs, and counterexamples/disproofs for Lemma 5.4 (`not_soundness_cfgSigma_type_in_genIdRefl`, `not_soundness_cfgSigma_term_in_genIdRefl`, `_exactConv`, `lemma_5_4_hypotheses_nonvacuous`).
- `ExtNonDerivability.lean` — Section 5 failure of `FunExt` (`not_exists_hasType_funExt_bool`, Lemma 5.9), failure of induction for Church and relativized numerals (Lemma 5.10), and non-derivability of induction for any natural-number type with a verified iterator (`not_exists_hasType_extIndNatFor_of_iterator`, Theorem 5.11, witnessed by `churchNatIterator`).

## Result Correspondence

All paper declarations live in `namespace Papers.arxiv_2603_04014` (`LambdaP2` / `LambdaP2Ext`).

| Source Item (`SBpaper.tex`) | Lean Declaration(s) |
| --- | --- |
| Section 1 relativized numerals (`382–404`) | `LambdaP2.{indPred,depExistsType,relNatType,relZeroTerm,relSuccTerm}` |
| Definition 2.1 (`476–544`, repaired `(var)`/`(weak)`) | `LambdaP2.{PTerm,BetaStep,BetaConv,isChurchRosser_betaStep,HasType,not_literalPrintedHasType_tvar}` |
| Syntactic classification (`555–590`) | `LambdaP2.HasType.{kind_shape,headClass_kind,headClass_ctor,headClass_term}` |
| Definition 2.2 (`606–675`) | `LambdaP2Ext.{ExtConfig,HasType,uipType,funExtType}` |
| Example 2.3 (`681–716`) | `LambdaP2.{natType,indNatType,boolType,indBoolType,leibnizEq}` |
| Example 2.4 (`720–751`) | `LambdaP2.{existsType,packTerm,recExistsTerm,prodType}` |
| Example 2.5 (`754–781`) | `LambdaP2.{streamType,hdStream,tlStream,corecStream,coindStreamType,corecUniqueType}` |
| Definition 2.6 (`790–805`) | `LambdaP2.{respType,polymQuotType,polymClsTerm,polymRecQuotTerm}` |
| Definition 2.7 (`831–855`, repaired item 6) | `LambdaP2.{ParametricQuotientSpec,StrongParametricQuotientSpec}` |
| Section 2.2 remark (`881–883`) | `LambdaP2.{NonParametricEffectiveStrongQuotient,StrongParametricQuotientSpec}.hasType_indQuot_recQuot_cls` |
| Example 2.8 (`889–902`) | `LambdaP2.{natLeibnizRel,trivNatQuotient}` |
| Section 3 models, Theorem 3.11 & Example 3.12 (`905–1199`) | `CombinatoryAlgebra.{IsWeaklyExtensional,PolysetStructure}`, `LambdaP2.{PolysetModel,evalTerm,evalKind,evalCtor,ModelsIn,Models,HasType.soundness}` |
| Definition 4.1 & Lemma 4.2 (`1214–1244`) | `LambdaP2.{IsValid,isValid_leibnizEq_iff,evalTerm_eq_of_hasType_leibnizEq}` |
| Theorem 4.3 (`1254–1290`) | `LambdaP2.{hasType_s1_bisim_s2,not_betaConv_s1Stream_s2Stream,not_exists_hasType_coindStreamType_bool,not_exists_hasType_corecUniqueType_bool}` |
| Theorem 4.4 (`1293–1309`) | `LambdaP2.{isEmpty_parametricQuotientSpec,isEmpty_strongParametricQuotientSpec}` |
| Definition 5.1 (`1323–1330`) | `LambdaP2.{IdConst,IdTerm,IdStep,isChurchRosser_idStep,LambdaId,genIdRefl}` |
| Definition 5.2 & Lemma 5.3 (`1343–1368`) | `LambdaP2Ext.{IsProperFamily,depSum,depSum_mem_genIdRefl}` |
| Lemma 5.4 (`1380–1383`, refuted + repaired) | `LambdaP2Ext.{not_soundness_cfgSigma_type_in_genIdRefl,not_soundness_cfgSigma_type_in_genIdRefl_exactConv,not_soundness_cfgSigma_term_in_genIdRefl,not_soundness_cfgSigma_term_in_genIdRefl_exactConv,lemma_5_4_hypotheses_nonvacuous,soundness_full,sigmaForm_mem_genIdRefl_of_proper}` |
| Definition 5.5 & Lemma 5.6 (`1395–1417`) | `LambdaP2Ext.{semIdSet,HasWellDefinedId,hasWellDefinedId_full,hasWellDefinedId_genIdRefl}` |
| Lemma 5.7 & Lemma 5.8 (`1419–1459`) | `LambdaP2Ext.{soundness_id_uip,uip_holds_in_model}` |
| Lemma 5.9 (`1464–1496`) | `LambdaP2Ext.{evalExtCtor_funExt_bool_eq_empty,not_exists_hasType_funExt_bool}` |
| Lemma 5.10 (`1498–1507`) | `LambdaP2Ext.{not_exists_hasType_extIndNatType,not_exists_hasType_extIndRelNatType}` |
| Theorem 5.11 (`1509–1515`) | `LambdaP2Ext.{HasNatIterator,not_exists_hasType_extIndNatFor_of_iterator,churchNatIterator}` |
