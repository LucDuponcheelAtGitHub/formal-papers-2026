module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Surace, "Reconstruction of finite
   Quasi-Probability and Probability from Principles: The Role of Syntactic Locality",
   arXiv:2602.12334 (v1), https://arxiv.org/abs/2602.12334v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2602_12334.AdditivityTheorem

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Semantic Frames, Synchronisation, and the Rule of Total Pre-Probability

This module formalizes Sections VI.A–VI.D (and Appendices B.3–B.4) of Jacopo Surace,
*Reconstruction of finite Quasi-Probability and Probability from Principles: The Role of Syntactic
Locality* (`arXiv:2602.12334v1`):

1. **Semantic frames and semantic dimension (`IsSemanticFrame`, `semanticDim`)**: maximal
   `ℚ`-linearly independent finite sets of statements under a valuation `R : L → ℂ`, their
   spanning characterization `isSemanticFrame_iff_span`, and existence `exists_semanticFrame` in
   every finite Boolean universe.
2. **Invariance and structural properties of semantic frames**: non-vanishing on frame elements
   (`IsSemanticFrame.ne_zero`), invariance of frame cardinality
   (`IsSemanticFrame.card_eq_semanticDim`, `IsSemanticFrame.card_eq`), invariance of semantic frames
   and semantic dimension under `a`-function reparametrisations (`isSemanticFrame_comp_aFunction`,
   `semanticDim_comp_aFunction`) and across pre-probability mappings
   (`isSemanticFrame_preProbabilityMapping_iff`, `semanticDim_preProbabilityMapping_eq`),
   existence of atomic semantic frames and the upper bound `semanticDim L R ≤ atomCount L`
   (`exists_atomic_semanticFrame`, `semanticDim_le_atomCount`), and global rigidity of
   `a`-functions determined on a semantic frame (`eq_of_eq_on_semanticFrame`).
3. **Synchronisation of local pre-probabilities (`IsSynchronisedWith`, `AreSynchronised`)**:
   gauge-alignment of local pre-probabilities on syntactic sub-universes with an ambient
   pre-probability, synchronisation from valuation mappings
   (`areSynchronised_of_valuation_mappings`), and synchronisation from agreement on a local
   semantic frame (`synchronise_of_eq_on_semanticFrame`).
4. **Localisation, conditional pre-probabilities, and the rule of total pre-probability
   (`localise`, `condPreProb`, `rule_total_pre_prob`)**: principal-ideal localisation
   `[s]_t = s ⊓ t`, conditional pre-probabilities `R(s | t) = R_t([s]_t)`, and reconstruction of an
   ambient pre-probability from synchronised relative pre-probabilities over a finite partition of
   `⊤`.
5. **Generalised Bayes' theorem (`generalised_bayes_pre_prob`, `generalised_bayes_pre_prob_AB`)**:
   synchronisation identity relating `R(t₂ | t₁)` and `R(t₁ | t₂)` via `a₁⁻¹ ∘ a₂`, instantiated
   on the two-experiment four-atom universe `ABUniverse`.

## Main declarations

- `Papers.arxiv_2602_12334.IsSemanticFrame`
- `Papers.arxiv_2602_12334.isSemanticFrame_iff_span`
- `Papers.arxiv_2602_12334.semanticDim`
- `Papers.arxiv_2602_12334.exists_semanticFrame`
- `Papers.arxiv_2602_12334.IsSemanticFrame.ne_zero`
- `Papers.arxiv_2602_12334.IsSemanticFrame.card_eq_semanticDim`
- `Papers.arxiv_2602_12334.IsSemanticFrame.card_eq`
- `Papers.arxiv_2602_12334.isSemanticFrame_comp_aFunction`
- `Papers.arxiv_2602_12334.semanticDim_comp_aFunction`
- `Papers.arxiv_2602_12334.isSemanticFrame_preProbabilityMapping_iff`
- `Papers.arxiv_2602_12334.semanticDim_preProbabilityMapping_eq`
- `Papers.arxiv_2602_12334.exists_atomic_semanticFrame`
- `Papers.arxiv_2602_12334.semanticDim_le_atomCount`
- `Papers.arxiv_2602_12334.eq_of_eq_on_semanticFrame`
- `Papers.arxiv_2602_12334.IsSynchronisedWith`
- `Papers.arxiv_2602_12334.AreSynchronised`
- `Papers.arxiv_2602_12334.areSynchronised_of_valuation_mappings`
- `Papers.arxiv_2602_12334.synchronise_of_eq_on_semanticFrame`
- `Papers.arxiv_2602_12334.localise`
- `Papers.arxiv_2602_12334.condPreProb`
- `Papers.arxiv_2602_12334.rule_total_pre_prob`
- `Papers.arxiv_2602_12334.generalised_bayes_pre_prob`
- `Papers.arxiv_2602_12334.generalised_bayes_pre_prob_AB`

## Source correspondence

- Jacopo Surace, *"Reconstruction of finite Quasi-Probability and Probability from Principles:
  The Role of Syntactic Locality"*, `arXiv:2602.12334v1`
  (`main.tex`):
  - Section VI.A (`Semantic frames and semantic dimension`, Definition 5, lines 945–960):
    `IsSemanticFrame`, `isSemanticFrame_iff_span`, `semanticDim`, `exists_semanticFrame`.
  - Section VI.A and Appendix B.3 (Lemma 3, lines 966–985; proof, lines 2580–2676):
    - Part 1: `IsSemanticFrame.ne_zero`
    - Part 2: `IsSemanticFrame.card_eq_semanticDim`, `IsSemanticFrame.card_eq`
    - Part 3: `isSemanticFrame_comp_aFunction`, `semanticDim_comp_aFunction`,
      `isSemanticFrame_preProbabilityMapping_iff`, `semanticDim_preProbabilityMapping_eq`
    - Part 4: `exists_atomic_semanticFrame`, `semanticDim_le_atomCount`
    - Part 5: `eq_of_eq_on_semanticFrame`
  - Section VI.B (`Embedding sub-universes in ambient universes`, Definition 6
    `Synchronisation of pre-probability valuations`, lines 1008–1021; Lemma 4, lines 1041–1045):
    `IsSynchronisedWith`, `AreSynchronised`, `areSynchronised_of_valuation_mappings`,
    `synchronise_of_eq_on_semanticFrame`.
  - Section VI.C and Appendix B.4 (`The Rule of Total Pre-Probability`, Proposition 1,
    lines 1053–1095; proof, lines 2678–2724): `localise`, `coe_localise`,
    `condPreProb`, `rule_total_pre_prob`.
  - Section VI.D (`Generalised Bayes' Theorem`, lines 1096–1135): `generalised_bayes_pre_prob`,
    `generalised_bayes_pre_prob_AB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12334

universe u v

/-! ### Semantic frames and semantic dimension -/

section SemanticFrames

/-- A finite set `F : Finset L` is a semantic frame for `(L, R)` if the values `{R s | s ∈ F}`
are `ℚ`-linearly independent in `ℂ` and `F` is maximal in `L` with this property. -/
@[expose]
def IsSemanticFrame (L : Type u) (R : L → ℂ) (F : Finset L) : Prop :=
  LinearIndependent ℚ (fun x : F ↦ R x.1) ∧
    ∀ s : L, s ∉ F → ¬ LinearIndependent ℚ (fun x : ↥(insert s (F : Set L)) ↦ R x.1)

/-- The semantic dimension of `(L, R)`, defined as the `ℚ`-dimension of the `ℚ`-linear span of
`Set.range R` in `ℂ`. -/
@[expose]
noncomputable def semanticDim (L : Type u) (R : L → ℂ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range R))

lemma semanticDim_def (L : Type u) (R : L → ℂ) :
    semanticDim L R = Module.finrank ℚ (Submodule.span ℚ (Set.range R)) := rfl

/-- Maximality of a semantic frame expressed with `Finset.insert` when `[DecidableEq L]` is
available. -/
theorem IsSemanticFrame.not_linearIndependent_insert {L : Type u}
    [DecidableEq L] {R : L → ℂ} {F : Finset L} (hF : IsSemanticFrame L R F)
    {s : L} (hs : s ∉ F) :
    ¬ LinearIndependent ℚ (fun x : ↥(insert s F) ↦ R x.1) := by
  intro hins
  refine hF.2 s hs ?_
  exact hins.comp
    (fun x : ↥(insert s (F : Set L)) ↦
      ⟨x.1, Finset.mem_coe.mp (by rw [Finset.coe_insert]; exact x.2)⟩)
    (fun ⟨_, _⟩ ⟨_, _⟩ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))

/-- Characterization of `IsSemanticFrame` using `Finset.insert` when `[DecidableEq L]` is
available. -/
theorem isSemanticFrame_iff_insert {L : Type u} [DecidableEq L]
    (R : L → ℂ) (F : Finset L) :
    IsSemanticFrame L R F ↔
      LinearIndependent ℚ (fun x : F ↦ R x.1) ∧
        ∀ s : L, s ∉ F → ¬ LinearIndependent ℚ (fun x : ↥(insert s F) ↦ R x.1) := by
  refine ⟨fun hF ↦ ⟨hF.1, fun s hs ↦ hF.not_linearIndependent_insert hs⟩,
    fun ⟨hli, hmax⟩ ↦ ⟨hli, fun s hs hins ↦ hmax s hs ?_⟩⟩
  exact hins.comp
    (fun x : ↥(insert s F) ↦ ⟨x.1, by rw [← Finset.coe_insert]; exact Finset.mem_coe.mpr x.2⟩)
    (fun ⟨_, _⟩ ⟨_, _⟩ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))

/-- A finite set `F : Finset L` is a semantic frame for `(L, R)` if and only if `{R s | s ∈ F}`
is `ℚ`-linearly independent and spans `Submodule.span ℚ (Set.range R)`. -/
theorem isSemanticFrame_iff_span {L : Type u} (R : L → ℂ) (F : Finset L) :
    IsSemanticFrame L R F ↔
      LinearIndependent ℚ (fun x : F ↦ R x.1) ∧
        Submodule.span ℚ (R '' (F : Set L)) = Submodule.span ℚ (Set.range R) := by
  refine ⟨fun ⟨hli, hmax⟩ ↦ ⟨hli, le_antisymm ?_ ?_⟩, fun ⟨hli, hspan⟩ ↦ ⟨hli, ?_⟩⟩
  · exact Submodule.span_mono (Set.image_subset_range R (F : Set L))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    by_cases hs : s ∈ F
    · exact Submodule.subset_span ⟨s, hs, rfl⟩
    · by_contra hnot
      have hli_on : LinearIndepOn ℚ R (F : Set L) := hli
      have hins : LinearIndepOn ℚ R (insert s (F : Set L)) :=
        (linearIndepOn_insert (by simpa using hs)).mpr ⟨hli_on, hnot⟩
      exact hmax s hs hins
  · intro s hs hins
    have hins' : LinearIndepOn ℚ R (insert s (F : Set L)) := hins
    have hnot : R s ∉ Submodule.span ℚ (R '' (F : Set L)) :=
      ((linearIndepOn_insert (by simpa using hs)).mp hins').2
    rw [hspan] at hnot
    exact hnot (Submodule.subset_span (Set.mem_range_self s))

/-- Every finite Boolean universe `L` with valuation `R : L → ℂ` admits a semantic frame. -/
theorem exists_semanticFrame {L : Type u} [Finite L] (R : L → ℂ) :
    ∃ F : Finset L, IsSemanticFrame L R F := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨b, -, -, hb_span, hb_li⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℚ R) (Set.empty_subset (Set.univ : Set L))
  let F : Finset L := b.toFinset
  have hF_coe : (F : Set L) = b := Set.coe_toFinset b
  have hli : LinearIndependent ℚ (fun x : F ↦ R x.1) :=
    hb_li.comp (fun x : F ↦ ⟨x.1, hF_coe ▸ Finset.mem_coe.mpr x.2⟩)
      (fun ⟨_, _⟩ ⟨_, _⟩ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))
  have hspan : Submodule.span ℚ (R '' (F : Set L)) = Submodule.span ℚ (Set.range R) := by
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range R (F : Set L))) ?_
    rw [hF_coe]
    refine Submodule.span_le.mpr ?_
    rw [← Set.image_univ]
    exact hb_span
  exact ⟨F, (isSemanticFrame_iff_span R F).mpr ⟨hli, hspan⟩⟩

/-- Every statement belonging to a semantic frame has nonzero `R`-value. -/
theorem IsSemanticFrame.ne_zero {L : Type u} {R : L → ℂ} {F : Finset L}
    (hF : IsSemanticFrame L R F) {s : L} (hs : s ∈ F) :
    R s ≠ 0 :=
  hF.1.ne_zero (⟨s, hs⟩ : F)

/-- Every semantic frame for `(L, R)` has cardinality equal to `semanticDim L R`. -/
theorem IsSemanticFrame.card_eq_semanticDim {L : Type u}
    {R : L → ℂ} {F : Finset L} (hF : IsSemanticFrame L R F) :
    F.card = semanticDim L R := by
  obtain ⟨hli, hspan⟩ := (isSemanticFrame_iff_span R F).mp hF
  have hcard : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun x : F ↦ R x.1))) =
      Fintype.card F :=
    finrank_span_eq_card hli
  have hrange : Set.range (fun x : F ↦ R x.1) = R '' (F : Set L) := by
    ext z
    simp
  rw [Fintype.card_coe, hrange, hspan] at hcard
  exact hcard.symm

/-- Any two semantic frames for `(L, R)` have the same cardinality. -/
theorem IsSemanticFrame.card_eq {L : Type u}
    {R : L → ℂ} {F₁ F₂ : Finset L}
    (hF₁ : IsSemanticFrame L R F₁) (hF₂ : IsSemanticFrame L R F₂) :
    F₁.card = F₂.card :=
  hF₁.card_eq_semanticDim.trans hF₂.card_eq_semanticDim.symm

/-- Every `a`-function promotes to a `ℚ`-linear automorphism of `ℂ`. -/
@[expose]
noncomputable def IsAFunction.toQLinearEquiv {a : ℂ → ℂ} (ha : IsAFunction a) : ℂ ≃ₗ[ℚ] ℂ :=
  { ha.toAddEquiv with
    map_smul' := fun q z ↦ by
      simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, AddEquiv.coe_toEquiv,
        IsAFunction.coe_toAddEquiv, Rat.smul_def, RingHom.id_apply]
      exact ha.qLinear q z }

@[simp]
theorem IsAFunction.coe_toQLinearEquiv {a : ℂ → ℂ} (ha : IsAFunction a) :
    (ha.toQLinearEquiv : ℂ → ℂ) = a := rfl

/-- Composition with an `a`-function preserves semantic frames. -/
theorem isSemanticFrame_comp_aFunction {L : Type u} (R : L → ℂ)
    {a : ℂ → ℂ} (ha : IsAFunction a) (F : Finset L) :
    IsSemanticFrame L (a ∘ R) F ↔ IsSemanticFrame L R F := by
  let e : ℂ →ₗ[ℚ] ℂ := ha.toQLinearEquiv.toLinearMap
  have hker : LinearMap.ker e = ⊥ := LinearEquiv.ker ha.toQLinearEquiv
  have hF : LinearIndependent ℚ (fun x : F ↦ (a ∘ R) x.1) ↔
      LinearIndependent ℚ (fun x : F ↦ R x.1) :=
    e.linearIndependent_iff (v := fun x : F ↦ R x.1) hker
  have hins : ∀ s : L, LinearIndependent ℚ (fun x : ↥(insert s (F : Set L)) ↦ (a ∘ R) x.1) ↔
      LinearIndependent ℚ (fun x : ↥(insert s (F : Set L)) ↦ R x.1) := fun s ↦
    e.linearIndependent_iff (v := fun x : ↥(insert s (F : Set L)) ↦ R x.1) hker
  exact and_congr hF (forall_congr' fun s ↦ imp_congr_right fun _ ↦ not_congr (hins s))

/-- Composition with an `a`-function preserves the semantic dimension. -/
theorem semanticDim_comp_aFunction {L : Type u} (R : L → ℂ)
    {a : ℂ → ℂ} (ha : IsAFunction a) :
    semanticDim L (a ∘ R) = semanticDim L R := by
  rw [semanticDim, semanticDim, Set.range_comp]
  have hcoe : (a '' Set.range R) = (ha.toQLinearEquiv : ℂ →ₗ[ℚ] ℂ) '' Set.range R := rfl
  rw [hcoe, ← Submodule.map_span]
  exact ha.toQLinearEquiv.finrank_map_eq (Submodule.span ℚ (Set.range R))

/-- Semantic frames depend only on the underlying valuation `V` and not on the choice of
pre-probability mapping `ϕ` (`main.tex:972, 2646`). -/
theorem isSemanticFrame_preProbabilityMapping_iff {sys : ValuationSystem.{u}} {L : Type u}
    (V : L → ℂ) {ϕ₁ ϕ₂ : ℂ → ℂ}
    (h₁ : IsPreProbabilityMapping sys ϕ₁) (h₂ : IsPreProbabilityMapping sys ϕ₂)
    (F : Finset L) :
    IsSemanticFrame L (ϕ₁ ∘ V) F ↔ IsSemanticFrame L (ϕ₂ ∘ V) F := by
  obtain ⟨a, ⟨ha, hϕ₂⟩, -⟩ := unique_preProbabilityMapping_up_to_aFunction h₁ h₂
  have hcomp : ϕ₂ ∘ V = a ∘ (ϕ₁ ∘ V) := funext fun s ↦ hϕ₂ (V s)
  rw [hcomp]
  exact (isSemanticFrame_comp_aFunction (ϕ₁ ∘ V) ha F).symm

/-- The semantic dimension depends only on the underlying valuation `V` and not on the choice
of pre-probability mapping `ϕ` (`main.tex:972, 2646`). -/
theorem semanticDim_preProbabilityMapping_eq {sys : ValuationSystem.{u}} {L : Type u}
    (V : L → ℂ) {ϕ₁ ϕ₂ : ℂ → ℂ}
    (h₁ : IsPreProbabilityMapping sys ϕ₁) (h₂ : IsPreProbabilityMapping sys ϕ₂) :
    semanticDim L (ϕ₁ ∘ V) = semanticDim L (ϕ₂ ∘ V) := by
  obtain ⟨a, ⟨ha, hϕ₂⟩, -⟩ := unique_preProbabilityMapping_up_to_aFunction h₁ h₂
  have hcomp : ϕ₂ ∘ V = a ∘ (ϕ₁ ∘ V) := funext fun s ↦ hϕ₂ (V s)
  rw [hcomp]
  exact (semanticDim_comp_aFunction (ϕ₁ ∘ V) ha).symm

/-- Transport of semantic dimension along a Boolean order isomorphism. -/
theorem semanticDim_comp_orderIso {L₁ : Type u} {L₂ : Type v}
    [BooleanAlgebra L₁] [BooleanAlgebra L₂] (R : L₂ → ℂ) (e : L₁ ≃o L₂) :
    semanticDim L₁ (R ∘ e) = semanticDim L₂ R := by
  rw [semanticDim, semanticDim, e.surjective.range_comp]

/-- Every pre-probability on a finite Boolean universe admits a semantic frame consisting
entirely of atomic statements. -/
theorem exists_atomic_semanticFrame {L : Type u} [BooleanAlgebra L] [Finite L]
    {R : L → ℂ} (hR : IsPreProbability L R) :
    ∃ F : Finset L, (∀ s ∈ F, IsAtom s) ∧ IsSemanticFrame L R F := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let atomsSet : Set L := {a : L | IsAtom a}
  obtain ⟨b, hb_atom, -, hb_span, hb_li⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℚ R) (Set.empty_subset atomsSet)
  let F : Finset L := b.toFinset
  have hF_coe : (F : Set L) = b := Set.coe_toFinset b
  have hli : LinearIndependent ℚ (fun x : F ↦ R x.1) :=
    hb_li.comp (fun x : F ↦ ⟨x.1, hF_coe ▸ Finset.mem_coe.mpr x.2⟩)
      (fun ⟨_, _⟩ ⟨_, _⟩ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))
  have hatom_span : Submodule.span ℚ (R '' atomsSet) ≤ Submodule.span ℚ (R '' (F : Set L)) := by
    rw [hF_coe]
    exact Submodule.span_le.mpr hb_span
  have hspan : Submodule.span ℚ (R '' (F : Set L)) = Submodule.span ℚ (Set.range R) := by
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range R (F : Set L))) ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    rw [isAdditiveValuation_eq_sum_atomsBelow hR.isAdditiveValuation s]
    refine hatom_span (Submodule.sum_mem _ fun a _ ↦ Submodule.subset_span ?_)
    exact ⟨a.1, a.2, rfl⟩
  refine ⟨F, fun s hs ↦ hb_atom ?_, (isSemanticFrame_iff_span R F).mpr ⟨hli, hspan⟩⟩
  rw [← hF_coe]
  exact Finset.mem_coe.mpr hs

/-- The semantic dimension of any pre-probability on a finite Boolean universe `L` is at most
`atomCount L`. -/
theorem semanticDim_le_atomCount {L : Type u} [BooleanAlgebra L] [Finite L]
    {R : L → ℂ} (hR : IsPreProbability L R) :
    semanticDim L R ≤ atomCount L := by
  classical
  obtain ⟨F, hF_atom, hF⟩ := exists_atomic_semanticFrame hR
  rw [← hF.card_eq_semanticDim, atomCount_def]
  let _ : Fintype {a : L // IsAtom a} := Fintype.ofFinite {a : L // IsAtom a}
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe F]
  exact Fintype.card_le_of_injective (fun x : F ↦ (⟨x.1, hF_atom x.1 x.2⟩ : {a : L // IsAtom a}))
    (fun ⟨_, _⟩ ⟨_, _⟩ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))

/-- If an `a`-function agrees with the identity on the values `R s` for `s` in a semantic frame
`F` for `(L, R)`, then `a ∘ R = R` everywhere on `L`. -/
theorem eq_of_eq_on_semanticFrame {L : Type u} {R : L → ℂ} {a : ℂ → ℂ}
    (ha : IsAFunction a) {F : Finset L} (hF : IsSemanticFrame L R F)
    (heq : ∀ s ∈ F, (a ∘ R) s = R s) (s : L) :
    (a ∘ R) s = R s := by
  have hspan : Submodule.span ℚ (R '' (F : Set L)) = Submodule.span ℚ (Set.range R) :=
    ((isSemanticFrame_iff_span R F).mp hF).2
  have hmem : R s ∈ Submodule.span ℚ (R '' (F : Set L)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self s)
  have haux : ∀ z ∈ Submodule.span ℚ (R '' (F : Set L)), a z = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨t, ht, rfl⟩
      exact heq t ht
    | zero => exact ha.map_zero
    | add x y _ _ hx hy => rw [ha.2, hx, hy]
    | smul q x _ hx => rw [Rat.smul_def, ha.qLinear, hx]
  exact haux (R s) hmem

end SemanticFrames

/-! ### Synchronisation of local pre-probabilities -/

section Synchronisation

/-- A local pre-probability `R_S : S → ℂ` on a syntactic sub-universe `S` is synchronised with
an ambient pre-probability `R : L → ℂ` via an `a`-function `a : ℂ → ℂ` when `a ∘ R_S = R|_S`. -/
@[expose]
def IsSynchronisedWith (L : Type u) [BooleanAlgebra L] (R : L → ℂ)
    (S : SyntacticSubuniverse L) (R_S : S → ℂ) (a : ℂ → ℂ) : Prop :=
  IsAFunction a ∧ ∀ x : S, a (R_S x) = R x.1

/-- Two local pre-probabilities `R₁` on `S₁` and `R₂` on `S₂` are synchronised with respect to an
ambient pre-probability `R : L → ℂ` when there exist `a`-functions `a₁, a₂` aligning `R₁` and `R₂`
with the restrictions of `R` to `S₁` and `S₂`. -/
@[expose]
def AreSynchronised (L : Type u) [BooleanAlgebra L] (R : L → ℂ)
    (S₁ S₂ : SyntacticSubuniverse L) (R₁ : S₁ → ℂ) (R₂ : S₂ → ℂ) : Prop :=
  ∃ a₁ a₂ : ℂ → ℂ, IsSynchronisedWith L R S₁ R₁ a₁ ∧ IsSynchronisedWith L R S₂ R₂ a₂

/-- Local pre-probabilities arising from a common admissible universal valuation `V` via any
pre-probability mappings `ϕ, ϕ₁, ϕ₂` of `sys` are synchronised with respect to the ambient
pre-probability `ϕ ∘ V` (`main.tex:1008–1037`). -/
theorem areSynchronised_of_valuation_mappings (sys : ValuationSystem.{u})
    {L : Type u} [BooleanAlgebra L] [Finite L]
    {V : L → ℂ} (hV : V ∈ sys.admissible L)
    (S₁ S₂ : SyntacticSubuniverse L)
    {ϕ ϕ₁ ϕ₂ : ℂ → ℂ}
    (hϕ : IsPreProbabilityMapping sys ϕ)
    (hϕ₁ : IsPreProbabilityMapping sys ϕ₁)
    (hϕ₂ : IsPreProbabilityMapping sys ϕ₂) :
    IsPreProbability L (ϕ ∘ V) ∧
      AreSynchronised L (ϕ ∘ V) S₁ S₂
        (ϕ₁ ∘ fun x : S₁ ↦ V x.1) (ϕ₂ ∘ fun y : S₂ ↦ V y.1) := by
  obtain ⟨a₁, ⟨ha₁, hrel₁⟩, -⟩ := unique_preProbabilityMapping_up_to_aFunction hϕ₁ hϕ
  obtain ⟨a₂, ⟨ha₂, hrel₂⟩, -⟩ := unique_preProbabilityMapping_up_to_aFunction hϕ₂ hϕ
  refine ⟨hϕ.2 L V hV, a₁, a₂, ⟨ha₁, fun x ↦ ?_⟩, ⟨ha₂, fun y ↦ ?_⟩⟩
  · exact (hrel₁ (V x.1)).symm
  · exact (hrel₂ (V y.1)).symm

/-- If `R_S` is synchronisable with `R` on a syntactic sub-universe `S`, then any `a`-function `a`
that agrees with `R` on a semantic frame `F` for `(S, R_S)` synchronises `R_S` with `R` across
all of `S`. -/
theorem synchronise_of_eq_on_semanticFrame {L : Type u} [BooleanAlgebra L]
    (R : L → ℂ) (S : SyntacticSubuniverse L) (R_S : S → ℂ)
    {a₀ : ℂ → ℂ} (ha₀ : IsSynchronisedWith L R S R_S a₀)
    {F : Finset S} (hF : IsSemanticFrame S R_S F)
    {a : ℂ → ℂ} (ha : IsAFunction a) (hmatch : ∀ x ∈ F, a (R_S x) = R x.1) :
    IsSynchronisedWith L R S R_S a := by
  refine ⟨ha, fun x ↦ ?_⟩
  let a' : ℂ → ℂ := (ha₀.1.toAddEquiv.symm : ℂ → ℂ) ∘ a
  have ha' : IsAFunction a' := ha₀.1.symm.comp ha
  have hmatch' : ∀ y ∈ F, (a' ∘ R_S) y = R_S y := by
    intro y hy
    dsimp only [a', Function.comp_apply]
    rw [hmatch y hy, ← ha₀.2 y]
    exact ha₀.1.toAddEquiv.symm_apply_apply (R_S y)
  have hfix := eq_of_eq_on_semanticFrame ha' hF hmatch' x
  dsimp only [a', Function.comp_apply] at hfix
  calc
    a (R_S x) = ha₀.1.toAddEquiv (ha₀.1.toAddEquiv.symm (a (R_S x))) :=
      (ha₀.1.toAddEquiv.apply_symm_apply _).symm
    _ = ha₀.1.toAddEquiv (R_S x) := congrArg ha₀.1.toAddEquiv hfix
    _ = R x.1 := ha₀.2 x

/-- Composing an ambient pre-probability with an `a`-function preserves synchronisation. -/
theorem IsSynchronisedWith.comp_aFunction {L : Type u} [BooleanAlgebra L] {R : L → ℂ}
    {S : SyntacticSubuniverse L} {R_S : S → ℂ} {a₀ : ℂ → ℂ}
    (h : IsSynchronisedWith L R S R_S a₀) {a : ℂ → ℂ} (ha : IsAFunction a) :
    IsSynchronisedWith L (a ∘ R) S R_S (a ∘ a₀) :=
  ⟨ha.comp h.1, fun x ↦ by simp only [Function.comp_apply, h.2 x]⟩

/-- Synchronisation of two local pre-probabilities is symmetric. -/
theorem AreSynchronised.symm {L : Type u} [BooleanAlgebra L] {R : L → ℂ}
    {S₁ S₂ : SyntacticSubuniverse L} {R₁ : S₁ → ℂ} {R₂ : S₂ → ℂ}
    (h : AreSynchronised L R S₁ S₂ R₁ R₂) :
    AreSynchronised L R S₂ S₁ R₂ R₁ :=
  let ⟨a₁, a₂, h₁, h₂⟩ := h
  ⟨a₂, a₁, h₂, h₁⟩

end Synchronisation

/-! ### Localisation, conditional pre-probabilities, and the rule of total pre-probability -/

section RuleOfTotalPreProbability

/-- The localisation map `[\cdot]_t : L → relativeUniverse t`, sending `s` to `s ⊓ t`. -/
@[expose]
def localise {L : Type u} [BooleanAlgebra L] (t s : L) :
    SyntacticSubuniverse.relativeUniverse t :=
  ⟨s ⊓ t, (SyntacticSubuniverse.mem_relativeUniverse_iff_le t (s ⊓ t)).mpr inf_le_right⟩

@[simp, grind =]
theorem coe_localise {L : Type u} [BooleanAlgebra L] (t s : L) :
    (localise t s : L) = s ⊓ t := rfl

@[simp, grind =]
theorem localise_bot {L : Type u} [BooleanAlgebra L] (t : L) :
    localise t ⊥ = ⊥ :=
  Subtype.ext (bot_inf_eq t)

@[simp, grind =]
theorem localise_top {L : Type u} [BooleanAlgebra L] (t : L) :
    localise t ⊤ = ⊤ :=
  Subtype.ext (top_inf_eq t)

@[simp, grind =]
theorem localise_self {L : Type u} [BooleanAlgebra L] (t : L) :
    localise t t = ⊤ :=
  Subtype.ext (inf_idem t)

/-- Conditional pre-probability `R(s | t) := R_t([s]_t)` induced by a relative pre-probability
`R_t` on `relativeUniverse t`. -/
@[expose]
def condPreProb {L : Type u} [BooleanAlgebra L] {t : L}
    (R_t : SyntacticSubuniverse.relativeUniverse t → ℂ) (s : L) : ℂ :=
  R_t (localise t s)

lemma condPreProb_def {L : Type u} [BooleanAlgebra L] {t : L}
    (R_t : SyntacticSubuniverse.relativeUniverse t → ℂ) (s : L) :
    condPreProb R_t s = R_t (localise t s) := rfl

/-- When `s ≤ t`, `condPreProb R_t s` evaluates `R_t` directly at `s` in `relativeUniverse t`. -/
theorem condPreProb_of_le {L : Type u} [BooleanAlgebra L] {t s : L}
    (R_t : SyntacticSubuniverse.relativeUniverse t → ℂ) (h : s ≤ t) :
    condPreProb R_t s =
      R_t ⟨s, (SyntacticSubuniverse.mem_relativeUniverse_iff_le t s).mpr h⟩ :=
  congrArg R_t (Subtype.ext (inf_eq_left.mpr h))

/-- The conditional pre-probability of the conditioning event itself equals `R_t ⊤`. -/
@[simp]
theorem condPreProb_self {L : Type u} [BooleanAlgebra L] {t : L}
    (R_t : SyntacticSubuniverse.relativeUniverse t → ℂ) :
    condPreProb R_t t = R_t ⊤ :=
  congrArg R_t (Subtype.ext (inf_idem t))

/-- Rule of total pre-probability: for any finite pairwise-disjoint cover `I.sup s = ⊤` and
relative pre-probabilities `R_rel i` synchronised with `R` via `a i`, `R u` decomposes as
`∑ i ∈ I, a i (condPreProb (R_rel i) u)`. -/
theorem rule_total_pre_prob {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {R : L → ℂ} (hR : IsPreProbability L R) {ι : Type*} (I : Finset ι) (s : ι → L)
    (hdisj : (I : Set ι).PairwiseDisjoint s) (hcover : I.sup s = ⊤)
    (R_rel : ∀ i : ι, SyntacticSubuniverse.relativeUniverse (s i) → ℂ)
    (a : ι → ℂ → ℂ)
    (hsync : ∀ i ∈ I, IsSynchronisedWith L R
      (SyntacticSubuniverse.relativeUniverse (s i)) (R_rel i) (a i))
    (u : L) :
    R u = ∑ i ∈ I, a i (condPreProb (R_rel i) u) := by
  have hu_sup : u = I.sup (fun i ↦ u ⊓ s i) := by
    calc
      u = u ⊓ ⊤ := (inf_top_eq u).symm
      _ = u ⊓ I.sup s := by rw [hcover]
      _ = I.sup (fun i ↦ u ⊓ s i) := Finset.sup_inf_distrib_left I s u
  have hdisj_u : (I : Set ι).PairwiseDisjoint (fun i ↦ u ⊓ s i) := by
    intro i hi j hj hij
    exact (hdisj hi hj hij).mono inf_le_right inf_le_right
  conv_lhs => rw [hu_sup]
  rw [hR.finset_sup I (fun i ↦ u ⊓ s i) hdisj_u]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact ((hsync i hi).2 (localise (s i) u)).symm

/-- Binary special case of the rule of total pre-probability for a complementary pair
`s₁, s₂ : L` (`Disjoint s₁ s₂`, `s₁ ⊔ s₂ = ⊤`). -/
theorem rule_total_pre_prob_pair {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {R : L → ℂ} (hR : IsPreProbability L R) {s₁ s₂ : L}
    (hdisj : Disjoint s₁ s₂) (hcover : s₁ ⊔ s₂ = ⊤)
    (R₁ : SyntacticSubuniverse.relativeUniverse s₁ → ℂ)
    (R₂ : SyntacticSubuniverse.relativeUniverse s₂ → ℂ)
    {a₁ a₂ : ℂ → ℂ}
    (h₁ : IsSynchronisedWith L R (SyntacticSubuniverse.relativeUniverse s₁) R₁ a₁)
    (h₂ : IsSynchronisedWith L R (SyntacticSubuniverse.relativeUniverse s₂) R₂ a₂)
    (u : L) :
    R u = a₁ (condPreProb R₁ u) + a₂ (condPreProb R₂ u) := by
  have hu : u = (u ⊓ s₁) ⊔ (u ⊓ s₂) := by
    calc
      u = u ⊓ ⊤ := (inf_top_eq u).symm
      _ = u ⊓ (s₁ ⊔ s₂) := by rw [hcover]
      _ = (u ⊓ s₁) ⊔ (u ⊓ s₂) := inf_sup_left u s₁ s₂
  have hdisj_u : Disjoint (u ⊓ s₁) (u ⊓ s₂) := hdisj.mono inf_le_right inf_le_right
  conv_lhs => rw [hu]
  rw [hR.map_sup_of_disjoint hdisj_u]
  exact congrArg₂ (· + ·) (h₁.2 (localise s₁ u)).symm (h₂.2 (localise s₂ u)).symm

end RuleOfTotalPreProbability

/-! ### Generalised Bayes' theorem -/

section GeneralisedBayes

/-- Generalised Bayes' theorem for synchronised relative pre-probabilities on `relativeUniverse t₁`
and `relativeUniverse t₂`. -/
theorem generalised_bayes_pre_prob {L : Type u} [BooleanAlgebra L]
    (R : L → ℂ) (t₁ t₂ : L)
    (R₁ : SyntacticSubuniverse.relativeUniverse t₁ → ℂ)
    (R₂ : SyntacticSubuniverse.relativeUniverse t₂ → ℂ)
    {a₁ a₂ : ℂ → ℂ}
    (h₁ : IsSynchronisedWith L R (SyntacticSubuniverse.relativeUniverse t₁) R₁ a₁)
    (h₂ : IsSynchronisedWith L R (SyntacticSubuniverse.relativeUniverse t₂) R₂ a₂) :
    a₁ (condPreProb R₁ t₂) = a₂ (condPreProb R₂ t₁) ∧
      condPreProb R₁ t₂ = h₁.1.toAddEquiv.symm (a₂ (condPreProb R₂ t₁)) := by
  have heq : a₁ (condPreProb R₁ t₂) = a₂ (condPreProb R₂ t₁) := by
    dsimp only [condPreProb]
    rw [h₁.2 (localise t₁ t₂), h₂.2 (localise t₂ t₁), coe_localise, coe_localise, inf_comm]
  refine ⟨heq, ?_⟩
  exact (h₁.1.toAddEquiv.symm_apply_eq.mpr heq.symm).symm

/-- Generalised Bayes' theorem in the two-experiment four-atom universe `ABUniverse`, relating
the conditional pre-probabilities `R(B = 1 | A = 0)` and `R(A = 0 | B = 1)`. -/
theorem generalised_bayes_pre_prob_AB (R : ABUniverse → ℂ)
    (R_A0 : SyntacticSubuniverse.relativeUniverse (eventA 0) → ℂ)
    (R_B1 : SyntacticSubuniverse.relativeUniverse (eventB 1) → ℂ)
    {a_A a_B : ℂ → ℂ}
    (hA : IsSynchronisedWith ABUniverse R
      (SyntacticSubuniverse.relativeUniverse (eventA 0)) R_A0 a_A)
    (hB : IsSynchronisedWith ABUniverse R
      (SyntacticSubuniverse.relativeUniverse (eventB 1)) R_B1 a_B) :
    a_A (condPreProb R_A0 (eventB 1)) = a_B (condPreProb R_B1 (eventA 0)) ∧
      condPreProb R_A0 (eventB 1) = hA.1.toAddEquiv.symm (a_B (condPreProb R_B1 (eventA 0))) :=
  generalised_bayes_pre_prob R (eventA 0) (eventB 1) R_A0 R_B1 hA hB

/-- Benchmark sanity check on `ABUniverse`: the point-mass pre-probability `R₀` concentrated on
`abAtom 0 0` is a pre-probability with semantic frame `{abAtom 0 0}` and semantic dimension `1`,
and satisfies `generalised_bayes_pre_prob_AB` even though `R₀ (eventB 1) = 0`. -/
theorem abPointMass_semanticFrame_and_bayes :
    let R₀ : ABUniverse → ℂ := fun s ↦ if (0, 0) ∈ s then 1 else 0
    IsPreProbability ABUniverse R₀ ∧
      IsSemanticFrame ABUniverse R₀ {abAtom 0 0} ∧
      semanticDim ABUniverse R₀ = 1 ∧
      R₀ (eventB 1) = 0 ∧
      condPreProb (fun x : SyntacticSubuniverse.relativeUniverse (eventA 0) ↦ R₀ x.1)
        (eventB 1) = 0 ∧
      id (condPreProb (fun x : SyntacticSubuniverse.relativeUniverse (eventA 0) ↦ R₀ x.1)
        (eventB 1)) =
      id (condPreProb (fun y : SyntacticSubuniverse.relativeUniverse (eventB 1) ↦ R₀ y.1)
        (eventA 0)) := by
  intro R₀
  have hadd : IsAdditiveValuation ABUniverse R₀ := by
    refine ⟨by simp [R₀], fun {s t} hst ↦ ?_⟩
    have hnot_both : ¬ ((0, 0) ∈ s ∧ (0, 0) ∈ t) := fun ⟨hs, ht⟩ ↦
      Finset.disjoint_left.mp hst hs ht
    dsimp only [R₀]
    by_cases hs : (0, 0) ∈ s <;> by_cases ht : (0, 0) ∈ t
    · exact False.elim (hnot_both ⟨hs, ht⟩)
    · have hun : (0, 0) ∈ s ⊔ t := Finset.mem_union_left t hs
      simp [hs, ht, hun]
    · have hun : (0, 0) ∈ s ⊔ t := Finset.mem_union_right s ht
      simp [hs, ht, hun]
    · have hun : (0, 0) ∉ s ⊔ t := by
        rw [Finset.mem_union]
        tauto
      simp [hs, ht, hun]
  have hR₀ : IsPreProbability ABUniverse R₀ := hadd.isPreProbability
  have hatom_val : R₀ (abAtom 0 0) = 1 := by simp [R₀, mem_abAtom]
  have hli : LinearIndependent ℚ (fun x : ({abAtom 0 0} : Finset ABUniverse) ↦ R₀ x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    rw [Finset.univ_unique, Finset.sum_singleton] at hg
    have hx_eq : x = default := Subsingleton.elim x default
    rw [hx_eq]
    have hval : R₀ (default : ({abAtom 0 0} : Finset ABUniverse)).1 = 1 := hatom_val
    rw [hval] at hg
    exact (smul_eq_zero.mp hg).resolve_right one_ne_zero
  have hspan : Submodule.span ℚ (R₀ '' (({abAtom 0 0} : Finset ABUniverse) : Set ABUniverse)) =
      Submodule.span ℚ (Set.range R₀) := by
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range R₀ _)) ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    by_cases hs : (0, 0) ∈ s
    · have h1 : R₀ s = (1 : ℚ) • R₀ (abAtom 0 0) := by simp [R₀, hs, hatom_val]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨abAtom 0 0, by simp, rfl⟩)
    · have h0 : R₀ s = 0 := by simp [R₀, hs]
      rw [h0]
      exact Submodule.zero_mem _
  have hframe : IsSemanticFrame ABUniverse R₀ {abAtom 0 0} :=
    (isSemanticFrame_iff_span R₀ {abAtom 0 0}).mpr ⟨hli, hspan⟩
  have hdim : semanticDim ABUniverse R₀ = 1 := by
    rw [← hframe.card_eq_semanticDim, Finset.card_singleton]
  have hB1 : R₀ (eventB 1) = 0 := by
    have hnot : (0, 0) ∉ eventB 1 := by decide
    simp [R₀, hnot]
  have hcond : condPreProb (fun x : SyntacticSubuniverse.relativeUniverse (eventA 0) ↦ R₀ x.1)
      (eventB 1) = 0 := by
    dsimp only [condPreProb, R₀]
    simp
  have hbayes :
      id (condPreProb (fun x : SyntacticSubuniverse.relativeUniverse (eventA 0) ↦ R₀ x.1)
        (eventB 1)) =
      id (condPreProb (fun y : SyntacticSubuniverse.relativeUniverse (eventB 1) ↦ R₀ y.1)
        (eventA 0)) :=
    (generalised_bayes_pre_prob_AB R₀ _ _
      ⟨isAFunction_id, fun _ ↦ rfl⟩ ⟨isAFunction_id, fun _ ↦ rfl⟩).1
  exact ⟨hR₀, hframe, hdim, hB1, hcond, hbayes⟩

end GeneralisedBayes

end Papers.arxiv_2602_12334
