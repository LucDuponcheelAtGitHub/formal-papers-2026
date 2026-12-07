# From Categorized Neural Architectures to Subexponential Proof Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Carlos Ramírez Ovalle, *From Categorized Neural Architectures to Subexponential Proof Theory* (`arXiv:2603.28946`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *From categorized neural architectures to subexponential proof theory*
- **Author(s)**: Carlos Ramírez Ovalle
- **Copyright**: Copyright © 2026 Carlos Ramírez Ovalle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.28946 (`arXiv:2603.28946v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and concrete examples in `main.tex` (`arXiv:2603.28946`):

1. **Architectural category (`ArchitecturalCategory.lean`, Section 2.1):** Typed resource contexts `Arch Z C`, product carriers `ctxCarrier` / `carrier`, the canonical carrier tensor isomorphism `ctxCarrierTensorIso` (`lem:carrier-tensor`), parametrised resource blocks `ParamBlock` modulo reparametrisation equivalence `BlockEquiv` (`lem:block-iso-equiv`), the category structure `instCategoryArch` (`prop:category`), and the full symmetric monoidal structure `instMonoidalCategoryArch` and `instSymmetricCategoryArch` (`lem:tensor-well-defined`, `prop:symm-monoidal`) over any category `C` with finite products (`HasFiniteProducts C`).
2. **Coherent zone disciplines and signature extraction (`ZoneDiscipline.lean`, Section 2.2 & `def:signature`):** The one-zone embedding functor `oneZoneEmbedding` (`J_z`, `lem:Jz-functor`), subexponential signatures `SubexpSignature` (`def:signature`), coherent zone disciplines `ZoneDiscipline` (`def:discipline`), the licensed structural family `licensedFamily` (`Str(Lic)`, `def:licensed-family`), reconstructed structural classes `weakeningZonesReconstructed` / `contractionZonesReconstructed` (`def:reconstructed-classes`), the extracted signature `extractedSignature` (`def:extracted-signature`), faithful reconstruction `faithful_reconstruction` (`thm:recovery`), and `extractedSignature_no_loss` (`cor:no-loss`).
3. **Extracted proof theory and cut elimination (`ProofTheory.lean`, Section 3):** Tensorial formulas `TensorFormula` and multiset zone contexts `ZoneContext` (`def:formulas`), the cut-free calculus `TZCutFree`, the literal unguarded-cut calculus `TZLiteral` (`def:tz`), the preorder-guarded calculus `TZ` and sharp permission-guarded calculus `TZPerm`, structural-equivalence invariance `invariance_of_structural_equivalence` (`thm:invariance`), fragment closure inside cut-free single-conclusion intuitionistic subexponential linear logic `SELLCutFree` via `fragment_closure` (`lem:fragment-closure`), compiling counterexamples `literal_cut_not_admissible_of_weak` / `literal_cut_not_admissible_of_contr` to unguarded `cut`, and direct unconditional cut elimination `cutEliminationPerm` / `cutElimination` (`thm:cut`) plus principal tensor cut reduction `principalCutTensor` (`rem:principal-cut`).
4. **Categorical soundness (`Soundness.lean`, Section 4):** The output-extended zone set `OutputZone Z` and embedding functor `embedOutputFunctor` (`def:output-extension`), formula/context semantics `evalFormula` / `evalCtx` / `outObj` (`def:formula-semantics`), all six canonical semantic interface blocks (`def:semantic-interface`), the licensed diagram class `DiagLic` (`def:licensed-diagrams`), structural stability `diagLic_comp_structural` (`lem:diag-stability`), soundness for both `TZLiteral` and `TZ` (`soundness_literal`, `soundness`, `soundness_weak_step`, `soundness_contr_step`, `thm:soundness`), and `resource_reading` (`cor:resource-reading`).
5. **Examples and non-vacuity witnesses (`Examples.lean`, `TwoBlockCounterexamples.lean`, Section 4 examples):** The minimal three-zone discipline `threeZoneDiscipline` (`exa:three-zones`), a non-discrete chain-ordered discipline `orderedThreeZoneDiscipline` (`ℓ < r < p`), resource separation `threeZone_resource_separation`, the three-zone unguarded-cut counterexample `threeZone_literal_cut_counterexample`, and the two-block neural architecture (`exa:two-block-neural`) instantiated both over real coordinate spaces in `Type 0` (`twoBlockComposite`, `twoBlockComposite_eq_ofCarrierHom`, `twoBlockComposite_apply`, `twoBlockWiring_mem_diagLic`) and for linear layers directly in `FGModuleCat ℝ` (`linearTwoBlockWiring`, `linearTwoBlockWiring_mem_diagLic`, `linearTwoBlockFinVectComposite`, `linearTwoBlockFinVectComposite_eq_ofCarrierHom`), together with counterexamples clarifying the scope of `FinVect_ℝ` and `DiagLic` (`twoBlock_bias_not_linear`, `twoBlock_relu_not_linear`, `neuralBlockF_not_mem_diagLic`, `neuralBlockG_not_mem_diagLic`, `twoBlockComposite_not_mem_diagLic`, `linearTwoBlockFinVectComposite_not_mem_diagLic`).

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2603_28946.*`) |
| :--- | :--- |
| Definition `def:typed-context` (L126–150) | `Arch`, `Arch.empty`, `Arch.singleton`, `Arch.append`, `ctxCarrier`, `carrier` |
| Lemma `lem:carrier-tensor` (L154–159) | `ctxCarrierTensorIso`, `carrierTensorIso` |
| Definition `def:block` (L203–213) | `ParamBlock` |
| Definition `def:block-iso` (L218–233) | `BlockEquiv` |
| Lemma `lem:block-iso-equiv` (L235–237) | `blockEquiv_equivalence` |
| Definition `def:arch` (L296–332) | `ArchHom`, `ParamBlock.comp`, `ParamBlock.id` |
| Proposition `prop:category` (L358–360) | `instCategoryArch` |
| Definition `def:tensor-arch` (L469–506) | `ParamBlock.tensor`, `archTensorHom` |
| Lemma `lem:tensor-well-defined` (L508–510) | `ParamBlock.tensor_respects` |
| Proposition `prop:symm-monoidal` (L568–570) | `instMonoidalCategoryArch`, `instSymmetricCategoryArch` |
| Definition `def:one-zone-embedding` & Lemma `lem:Jz-functor` (L597–622) | `oneZoneEmbedding` |
| Definition `def:discipline` (L678–780) | `ZoneDiscipline` |
| Definition `def:licensed-family` (L789–791) | `licensedFamily` |
| Definition `def:reconstructed-classes` (L793–814) | `weakeningZonesReconstructed`, `contractionZonesReconstructed` |
| Definition `def:extracted-signature` (L816–821) | `extractedSignature` |
| Theorem `thm:recovery` (L825–837) | `weakeningZonesReconstructed_eq`, `contractionZonesReconstructed_eq`, `faithful_reconstruction` |
| Corollary `cor:no-loss` (L1071–1081) | `extractedSignature_no_loss` |
| Definition `def:signature` (L1128–1135) | `SubexpSignature` |
| Definition `def:formulas` (L1139–1154) | `TensorFormula`, `ZoneContext` |
| Definition `def:tz` (L1159–1193) | `TZLiteral`, `TZCutFree`, `TZ`, `TZPerm` (see Formalization Notes) |
| Theorem `thm:invariance` (L1204–1226) | `invariance_of_structural_equivalence` |
| Lemma `lem:fragment-closure` (L1398–1406) | `SELLFormula`, `SELLCutFree`, `fragment_closure` |
| Theorem `thm:cut` (L1551–1554) | `cutAdmissible`, `cutElimination`, `cutAdmissiblePerm`, `cutEliminationPerm`, `cut_elimination_iff` (with counterexamples `literal_cut_not_admissible_of_weak`, `literal_cut_not_admissible_of_contr`) |
| Remark `rem:principal-cut` (L1585–1613) | `principalCutTensor` |
| Definition `def:output-extension` (L1637–1649) | `OutputZone`, `embedOutputObj`, `embedOutputFunctor` |
| Definition `def:formula-semantics` (L1656–1694) | `evalFormula`, `evalCtx`, `outObj` |
| Definition `def:semantic-interface` (L1704–1762) | `readoutBlock`, `inputBlock`, `tensorOutBlock`, `tensorDecompBlock`, `unitOutBlock`, `unitDiscardBlock` |
| Definition `def:licensed-diagrams` (L1772–1802) | `StructuralMorph`, `DiagLic` |
| Lemma `lem:diag-stability` (L1804–1806) | `diagLic_comp_structural` |
| Theorem `thm:soundness` (L1828–1851) | `soundness_literal`, `soundness`, `soundness_perm`, `soundness_weak_step`, `soundness_contr_step` |
| Corollary `cor:resource-reading` (L2233–2235) | `resource_reading` |
| Example `exa:three-zones` (L2252–2349) | `ThreeZone`, `threeZoneDiscipline`, `threeZone_extractedSignature`, `threeZone_resource_separation` |
| Example `exa:two-block-neural` (L2353–2578) | `TwoBlockNeuralData`, `neuralBlockF`, `neuralBlockG`, `twoBlockWiring`, `twoBlockWiring_mem_diagLic`, `twoBlockComposite`, `twoBlockComposite_eq_ofCarrierHom`, `twoBlockComposite_apply`, `linearTwoBlockWiring`, `linearTwoBlockWiring_mem_diagLic`, `linearTwoBlockFinVectComposite`, `linearTwoBlockFinVectComposite_eq_ofCarrierHom` (see Formalization Notes) |

## Formalization Notes

1. **Subexponential side condition on the `cut` rule (`def:tz`, `main.tex:1182`; `thm:cut`, `main.tex:1551–1554`; `rem:principal-cut`, `main.tex:1585–1613`, `arXiv:2603.28946`):**
   In `def:tz` (`main.tex:1159–1193`), the `cut` rule is printed without a side condition relating the zones occurring in `Γ` to the cut zone `z`:
   `(Γ ⊢ A, Δ, z : A ⊢ B) / (Γ, Δ ⊢ B)`.
   Under this literal unguarded rule (formalized as `Papers.arxiv_2603_28946.TZLiteral`), the cut rule is not admissible whenever `W` or `C` is a proper nonempty subset of `Z` (including the three-zone discipline of `exa:three-zones`):
   - `Papers.arxiv_2603_28946.literal_cut_not_admissible_of_weak` proves that whenever `p ∈ Σ.W` and `ℓ ∉ Σ.W`, the sequent `ℓ : a ⊢ I` is derivable in `TZLiteral Σ` (by cutting `ℓ : a ⊢ a` against `p : a ⊢ I`), yet admits no cut-free derivation in `TZCutFree Σ`.
   - `Papers.arxiv_2603_28946.literal_cut_not_admissible_of_contr` proves that whenever `r ∈ Σ.C` and `ℓ ∉ Σ.C`, the sequent `ℓ : a ⊢ a ⊗ a` is derivable in `TZLiteral Σ` (by cutting `ℓ : a ⊢ a` against `r : a ⊢ a ⊗ a`), yet admits no cut-free derivation in `TZCutFree Σ`.
   - `Papers.arxiv_2603_28946.threeZone_literal_cut_counterexample` instantiates both counterexamples on the three-zone discipline `({p, r, ℓ}, =, {p}, {p, r})` of `exa:three-zones`.

   In standard single-conclusion subexponential sequent calculi (such as Nigam–Miller 2009 and Xavier–Olarte–Pimentel 2022, cited in the proof of `thm:cut` at `main.tex:1565–1566`), cutting `Γ ⊢ A` into zone `z` carries the subexponential promotion side condition `∀ x ∈ Γ, z ⪯ x.1` (formalized in `Papers.arxiv_2603_28946.TZ`), which by upward closure of `W` and `C` implies the exact necessary-and-sufficient structural-permission condition `(z ∈ W → ∀ x ∈ Γ, x.1 ∈ W) ∧ (z ∈ C → ∀ x ∈ Γ, x.1 ∈ C)` (formalized in `Papers.arxiv_2603_28946.TZPerm`). Under either guarded `cut` rule, cut elimination holds unconditionally (`Papers.arxiv_2603_28946.cutElimination`, `Papers.arxiv_2603_28946.cutEliminationPerm`, proved directly by lexicographic induction on formula size and derivation height under standard Lean axioms), the principal tensor cut reduction (`Papers.arxiv_2603_28946.principalCutTensor`, `rem:principal-cut`) splits the promotion side condition cleanly across the two subcontext cuts `hpre₁ : ∀ x ∈ Γ, z ⪯ x.1` and `hpre₂ : ∀ x ∈ Δ, z ⪯ x.1`, and all other results of the paper (`thm:invariance`, `lem:fragment-closure`, `thm:soundness`, `cor:resource-reading`, and the resource separation of `exa:three-zones`) hold intact. Soundness (`thm:soundness`) is additionally verified directly for the literal unguarded calculus (`Papers.arxiv_2603_28946.soundness_literal`).

2. **Two-block neural example ambient category and `DiagLic` membership (`exa:two-block-neural`, `main.tex:2353–2578`, `arXiv:2603.28946`):**
   In `exa:two-block-neural` (`main.tex:2359, 2388, 2414, 2494–2498`), the narrative sets the underlying category to `FinVect_ℝ` while forming blocks `f(m, r, x) = σ(W_M m + W_R r + W_X x + b)` and `g(h, m) = τ(V_H h + V_M m + c)` with general componentwise activations `σ, τ` and biases `b, c`, and claims that the resulting composite two-block network morphism lies in `DiagLic`:
   - **Ambient category (`FinVect_ℝ` vs `Type 0`):** Nonzero affine biases (`Papers.arxiv_2603_28946.twoBlock_bias_not_linear`) and nonlinear componentwise activations such as ReLU (`Papers.arxiv_2603_28946.twoBlock_relu_not_linear`) prevent `f` and `g` from being `ℝ`-linear maps in `FinVect_ℝ` (`FGModuleCat ℝ`). Accordingly, the full affine/nonlinear two-block architecture `TwoBlockNeuralData` is formalized in `Arch (OutputZone ThreeZone) (Type 0)` (`neuralBlockF`, `neuralBlockG`, `twoBlockWiring`, `twoBlockComposite`, with explicit carrier and pointwise evaluations `twoBlockComposite_eq_ofCarrierHom` and `twoBlockComposite_apply`), while the purely linear specialization (`σ = τ = id`, `b = c = 0`) is formalized directly in `Arch (OutputZone ThreeZone) (FGModuleCat ℝ)` (`linearTwoBlockWiring`, `linearTwoBlockFinVectComposite`, `linearTwoBlockFinVectComposite_eq_ofCarrierHom`).
   - **Membership in `DiagLic`:** Under `def:licensed-diagrams`, `DiagLic` is generated solely from symmetric monoidal structural isomorphisms, the six semantic interface blocks, licensed coercions/discards/diagonals, composition, and tensor product, and does not include arbitrary computational morphisms. Explicit counterexamples prove that neither `neuralBlockF` (`Papers.arxiv_2603_28946.neuralBlockF_not_mem_diagLic`), nor `neuralBlockG` (`Papers.arxiv_2603_28946.neuralBlockG_not_mem_diagLic`), nor `twoBlockComposite` over `Type 0` (`Papers.arxiv_2603_28946.twoBlockComposite_not_mem_diagLic`), nor even `linearTwoBlockFinVectComposite` over `FGModuleCat ℝ` (`Papers.arxiv_2603_28946.linearTwoBlockFinVectComposite_not_mem_diagLic`) belongs to `DiagLic` (for any subsingleton-valued atom assignment such as `Empty.elim`). What belongs to `DiagLic` in `exa:two-block-neural` is the persistent-memory duplication and routing wiring (`Papers.arxiv_2603_28946.twoBlockWiring_mem_diagLic`, `Papers.arxiv_2603_28946.linearTwoBlockWiring_mem_diagLic`), composed with the ambient computational blocks.
