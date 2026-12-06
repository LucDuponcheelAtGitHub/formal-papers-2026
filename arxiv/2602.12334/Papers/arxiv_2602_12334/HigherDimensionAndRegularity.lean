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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2602_12334.QuasiAndClassicalProb

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Higher Semantic Dimension, Regularity Collapse, and Irrational Pre-Probabilities

This module formalizes Section X, Section X.A, the Section XI (Conclusions) remarks on regularity,
and Appendix G of Jacopo Surace, *Reconstruction of finite Quasi-Probability and Probability from
Principles: The Role of Syntactic Locality* (`arXiv:2602.12334v1`):

1. **Rational coordinates and semantic decomposition (Section X, Appendices B.7–B.8)**:
   - Unique rational coordinates `frameCoord hF s : F → ℚ` relative to a semantic frame
     (`existsUnique_frame_coords`, `frameCoord_spec`, `frameCoord_unique`, `frameCoord_self`).
   - Semantic components `semanticComponent hF k s := (frameCoord hF s k : ℂ) * R k.1`, proving
     `sum_semanticComponent`, `isPreProbability_semanticComponent`, and
     `semanticDim_semanticComponent`.
   - Normalised semantic frames (`exists_normalised_semanticFrame`) for quasi-probabilities
     `Q ⊤ = 1`: extending `{⊤}` to a frame forces `Q^{(1)}(⊤) = 1` and `Q^{(k)}(⊤) = 0` for
     every other frame direction `k ≠ ⊤`.
2. **Regularity collapse of `a`-functions (Section X.A and Section XI)**:
   - Complex differentiability at `0` collapses Cauchy-additive maps to complex multiplication
     `a z = deriv a 0 * z` (`cauchyAdditive_differentiableAt_zero_eq_mul`), and
     `IsAFunction a ∧ Differentiable ℂ a ↔ ∃ c ≠ 0, ∀ z, a z = c * z`
     (`isAFunction_differentiable_iff`), so a single canonical normalisation `R ⊤ = 1` fixes
     `c = 1` and eliminates all residual `a`-freedom (`eq_of_differentiable_aFunction_top_one`).
   - Real continuity at a single point collapses Cauchy-additive maps `ℝ → ℝ` to `a x = a 1 * x`
     (`cauchyAdditive_real_continuousAt_eq_mul`) and complex continuity at a single point collapses
     Cauchy-additive maps `ℂ → ℂ` to `ℝ`-linear maps
     (`cauchyAdditive_complex_continuousAt_realLinear`).
3. **Irrational probabilities and continued-fraction magnification (Appendix G)**:
   - Two-atom irrational probability `irrationalExProb = irrationalExRat + irrationalExIrr` on
     `StdUniverse.{0} 2`, proving positivity, `semanticDim = 2` (`irrationalExProb_properties`,
     `irrationalExProb_decomp`), construction of an explicit `a`-function fixing `1` and
     doubling `√2` (`exists_irrationalEx_aFunction`), and uniqueness under holomorphicity
     (`eq_of_differentiable_aFunction_irrationalExProb`).
   - Arbitrary magnification of the continued-fraction errors `sqrtTwoCFError n` of `√2` by
     `a`-functions fixing `1` (`sqrtTwoCFError_ne_zero`, `tendsto_sqrtTwoCFError`,
     `exists_aFunction_of_irrational`, `exists_aFunction_magnify_sqrtTwoCFError`).

## Main declarations

- `Papers.arxiv_2602_12334.existsUnique_frame_coords`
- `Papers.arxiv_2602_12334.frameCoord`
- `Papers.arxiv_2602_12334.frameCoord_spec`
- `Papers.arxiv_2602_12334.frameCoord_unique`
- `Papers.arxiv_2602_12334.frameCoord_self`
- `Papers.arxiv_2602_12334.semanticComponent`
- `Papers.arxiv_2602_12334.sum_semanticComponent`
- `Papers.arxiv_2602_12334.isPreProbability_semanticComponent`
- `Papers.arxiv_2602_12334.semanticDim_semanticComponent`
- `Papers.arxiv_2602_12334.exists_normalised_semanticFrame`
- `Papers.arxiv_2602_12334.cauchyAdditive_differentiableAt_zero_eq_mul`
- `Papers.arxiv_2602_12334.isAFunction_differentiable_iff`
- `Papers.arxiv_2602_12334.eq_of_differentiable_aFunction_top_one`
- `Papers.arxiv_2602_12334.cauchyAdditive_real_continuousAt_eq_mul`
- `Papers.arxiv_2602_12334.cauchyAdditive_complex_continuousAt_realLinear`
- `Papers.arxiv_2602_12334.irrationalExProb`, `Papers.arxiv_2602_12334.irrationalExRat`,
  `Papers.arxiv_2602_12334.irrationalExIrr`
- `Papers.arxiv_2602_12334.irrationalExProb_properties`
- `Papers.arxiv_2602_12334.irrationalExProb_decomp`
- `Papers.arxiv_2602_12334.exists_irrationalEx_aFunction`
- `Papers.arxiv_2602_12334.eq_of_differentiable_aFunction_irrationalExProb`
- `Papers.arxiv_2602_12334.sqrtTwoCFStep`, `Papers.arxiv_2602_12334.sqrtTwoCF`,
  `Papers.arxiv_2602_12334.sqrtTwoCFError`
- `Papers.arxiv_2602_12334.sqrtTwoCFError_ne_zero`
- `Papers.arxiv_2602_12334.tendsto_sqrtTwoCFError`
- `Papers.arxiv_2602_12334.exists_aFunction_of_irrational`
- `Papers.arxiv_2602_12334.exists_aFunction_magnify_sqrtTwoCFError`

## Source correspondence

- Jacopo Surace, *"Reconstruction of finite Quasi-Probability and Probability from Principles:
  The Role of Syntactic Locality"*, `arXiv:2602.12334v1`
  (`main.tex`):
  - Section X (`Higher semantic dimension: normalised and top-zero semantic frames`,
    lines 1643–1739) and Appendices B.7–B.8 (lines 2799–2840):
    - Lemma 7: `existsUnique_frame_coords`, `frameCoord`,
      `frameCoord_spec`, `frameCoord_unique`, `frameCoord_self`.
    - Definition 12: `semanticComponent`,
      `sum_semanticComponent`, `isPreProbability_semanticComponent`,
      `semanticDim_semanticComponent`.
    - Proposition 4: `exists_normalised_semanticFrame`.
  - Section X.A (`What happens with regularity conditions on a-functions?`, lines 1756–1780) and
    Section XI (line 1825):
    `cauchyAdditive_differentiableAt_zero_eq_mul`, `isAFunction_differentiable_iff`,
    `eq_of_differentiable_aFunction_top_one`, `cauchyAdditive_real_continuousAt_eq_mul`,
    `cauchyAdditive_complex_continuousAt_realLinear`.
  - Appendix G (`The case for rational probabilities`, lines 3201–3285):
    - Example 5 (lines 3220–3253): `irrationalExProb`,
      `irrationalExRat`, `irrationalExIrr`, `irrationalExProb_properties`,
      `irrationalExProb_decomp`, `exists_irrationalEx_aFunction`,
      `eq_of_differentiable_aFunction_irrationalExProb`.
    - Continued-fraction magnification (lines 3257–3278): `sqrtTwoCFStep`, `sqrtTwoCF`,
      `sqrtTwoCFError`, `sqrtTwoCFError_ne_zero`, `tendsto_sqrtTwoCFError`,
      `exists_aFunction_of_irrational`, `exists_aFunction_magnify_sqrtTwoCFError`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12334

universe u

/-! ### Higher semantic dimension and semantic components -/

section HigherSemanticDimension

private lemma complex_ratCast_mul (q : ℚ) (z : ℂ) : q • z = (q : ℂ) * z :=
  Rat.smul_def q z

/-- Every statement's valuation `R s` admits a unique expansion as a `ℚ`-linear combination of the
values `R x` over a semantic frame `F`. -/
theorem existsUnique_frame_coords {L : Type u} {R : L → ℂ} {F : Finset L}
    (hF : IsSemanticFrame L R F) (s : L) :
    ∃! q : F → ℚ, R s = ∑ x : F, (q x : ℂ) * R x.1 := by
  classical
  obtain ⟨hli, hspan⟩ := (isSemanticFrame_iff_span R F).mp hF
  have hmem : R s ∈ Submodule.span ℚ (R '' (F : Set L)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self s)
  have hrange : R '' (F : Set L) = Set.range (fun x : F ↦ R x.1) := by
    ext z
    simp
  rw [hrange, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨q, hq⟩ := hmem
  refine ⟨q, ?_, fun q' hq' ↦ ?_⟩
  · simpa only [complex_ratCast_mul] using hq.symm
  · have hsum : ∑ x : F, q' x • R x.1 = ∑ x : F, q x • R x.1 := by
      simp only [complex_ratCast_mul, ← hq', ← hq]
    have hinj := hli.fintypeLinearCombination_injective
    have hlc : Fintype.linearCombination ℚ (fun x : F ↦ R x.1) q' =
        Fintype.linearCombination ℚ (fun x : F ↦ R x.1) q := by
      simpa only [Fintype.linearCombination_apply] using hsum
    exact funext (congrFun (hinj hlc))

/-- The unique rational coordinate vector of `R s` with respect to a semantic frame `F`. -/
@[expose]
noncomputable def frameCoord {L : Type u} {R : L → ℂ} {F : Finset L}
    (hF : IsSemanticFrame L R F) (s : L) : F → ℚ :=
  (existsUnique_frame_coords hF s).choose

/-- Expansion of `R s` in terms of `frameCoord hF s`. -/
theorem frameCoord_spec {L : Type u} {R : L → ℂ} {F : Finset L}
    (hF : IsSemanticFrame L R F) (s : L) :
    R s = ∑ x : F, (frameCoord hF s x : ℂ) * R x.1 :=
  (existsUnique_frame_coords hF s).choose_spec.1

/-- Uniqueness of rational coordinates with respect to a semantic frame `F`. -/
theorem frameCoord_unique {L : Type u} {R : L → ℂ} {F : Finset L}
    (hF : IsSemanticFrame L R F) {s : L} {q : F → ℚ}
    (hq : R s = ∑ x : F, (q x : ℂ) * R x.1) :
    q = frameCoord hF s :=
  (existsUnique_frame_coords hF s).choose_spec.2 q hq

/-- On any frame element `x : F`, the rational coordinate vector `frameCoord hF x.1` is the
standard unit basis vector at `x`. -/
theorem frameCoord_self {L : Type u} {R : L → ℂ} {F : Finset L}
    (hF : IsSemanticFrame L R F) [DecidableEq L] (x y : F) :
    frameCoord hF x.1 y = if y = x then 1 else 0 := by
  let e : F → ℚ := fun z ↦ if z = x then 1 else 0
  have he : R x.1 = ∑ z : F, (e z : ℂ) * R z.1 := by
    have hsum : (∑ z : F, (e z : ℂ) * R z.1) = ∑ z : F, if z = x then R z.1 else 0 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hzx : z = x <;> simp [e, hzx]
    rw [hsum, Finset.sum_ite_eq']
    simp
  have huniq : e = frameCoord hF x.1 := frameCoord_unique hF he
  exact (congrFun huniq y).symm

/-- The `k`-th semantic component of `R` relative to a semantic frame `F`:
`R^{(k)}(s) := q_k(s) * R(s_k)`. -/
@[expose]
noncomputable def semanticComponent {L : Type u} {R : L → ℂ} {F : Finset L}
    (hF : IsSemanticFrame L R F) (k : F) (s : L) : ℂ :=
  (frameCoord hF s k : ℂ) * R k.1

lemma semanticComponent_def {L : Type u} {R : L → ℂ} {F : Finset L}
    (hF : IsSemanticFrame L R F) (k : F) (s : L) :
    semanticComponent hF k s = (frameCoord hF s k : ℂ) * R k.1 := rfl

@[simp, grind =]
lemma semanticComponent_apply {L : Type u} {R : L → ℂ} {F : Finset L}
    (hF : IsSemanticFrame L R F) (k : F) (s : L) :
    semanticComponent hF k s = (frameCoord hF s k : ℂ) * R k.1 := rfl

/-- Reconstruction of `R` as the sum of its semantic components relative to `F`. -/
theorem sum_semanticComponent {L : Type u} {R : L → ℂ} {F : Finset L}
    (hF : IsSemanticFrame L R F) (s : L) :
    R s = ∑ k : F, semanticComponent hF k s :=
  frameCoord_spec hF s

/-- Every semantic component `semanticComponent hF k` of a pre-probability `R` is itself a
pre-probability on `L`. -/
theorem isPreProbability_semanticComponent {L : Type u} [BooleanAlgebra L]
    {R : L → ℂ} {F : Finset L} (hF : IsSemanticFrame L R F)
    (hR : IsPreProbability L R) (k : F) :
    IsPreProbability L (semanticComponent hF k) where
  map_sup_atoms I := by
    let q : F → ℚ := fun x ↦ ∑ a ∈ I, frameCoord hF a.1 x
    have hsum : R (I.sup Subtype.val) = ∑ x : F, (q x : ℂ) * R x.1 := by
      rw [hR.map_sup_atoms]
      calc ∑ a ∈ I, R a.1
          = ∑ a ∈ I, ∑ x : F, (frameCoord hF a.1 x : ℂ) * R x.1 := by
              refine Finset.sum_congr rfl fun a _ ↦ frameCoord_spec hF a.1
        _ = ∑ x : F, ∑ a ∈ I, (frameCoord hF a.1 x : ℂ) * R x.1 := Finset.sum_comm
        _ = ∑ x : F, (q x : ℂ) * R x.1 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp only [q, Rat.cast_sum, Finset.sum_mul]
    have hcoord := congrFun (frameCoord_unique hF hsum).symm k
    dsimp only [semanticComponent]
    rw [hcoord]
    simp only [q, Rat.cast_sum, Finset.sum_mul]
  map_bot := by
    have hbot : R ⊥ = ∑ x : F, ((0 : ℚ) : ℂ) * R x.1 := by
      rw [hR.map_bot]
      simp
    have hcoord := congrFun (frameCoord_unique hF hbot).symm k
    dsimp only [semanticComponent]
    rw [hcoord, Rat.cast_zero, zero_mul]
  map_compl s := by
    let q : F → ℚ := fun x ↦ frameCoord hF ⊤ x - frameCoord hF s x
    have hcompl : R sᶜ = ∑ x : F, (q x : ℂ) * R x.1 := by
      rw [hR.map_compl, frameCoord_spec hF ⊤, frameCoord_spec hF s, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [q, Rat.cast_sub]
      ring
    have hcoord := congrFun (frameCoord_unique hF hcompl).symm k
    dsimp only [semanticComponent]
    rw [hcoord]
    simp only [q, Rat.cast_sub]
    ring

/-- Every semantic component `semanticComponent hF k` has semantic dimension `1`. -/
theorem semanticDim_semanticComponent {L : Type u}
    {R : L → ℂ} {F : Finset L} (hF : IsSemanticFrame L R F) (k : F) :
    semanticDim L (semanticComponent hF k) = 1 := by
  classical
  have hne : R k.1 ≠ 0 := hF.ne_zero k.2
  have hval : semanticComponent hF k k.1 = R k.1 := by
    dsimp only [semanticComponent]
    rw [frameCoord_self hF k k]
    simp
  have hspan : Submodule.span ℚ (Set.range (semanticComponent hF k)) = ℚ ∙ R k.1 := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨frameCoord hF s k, complex_ratCast_mul _ _⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨k.1, hval⟩
  rw [semanticDim_def, hspan, finrank_span_singleton hne]

/-- For any pre-probability `Q : L → ℂ` with `Q ⊤ = 1` on a finite Boolean universe `L`, there
exists a semantic frame `F` containing `⊤` such that the `⊤`-component is a normalised
quasi-probability of semantic dimension `1`, while every other semantic component `k ≠ ⊤` is a
top-zero pure pre-probability of semantic dimension `1` (not a quasi-probability). -/
theorem exists_normalised_semanticFrame {L : Type u} [BooleanAlgebra L] [Finite L]
    {Q : L → ℂ} (hQ : IsPreProbability L Q) (hTop : Q ⊤ = 1) :
    ∃ (F : Finset L) (hF : IsSemanticFrame L Q F) (hTopMem : ⊤ ∈ F),
      IsQuasiProbability L (semanticComponent hF ⟨⊤, hTopMem⟩) ∧
      semanticComponent hF ⟨⊤, hTopMem⟩ ⊤ = 1 ∧
      semanticDim L (semanticComponent hF ⟨⊤, hTopMem⟩) = 1 ∧
      ∀ k : F, k.1 ≠ ⊤ →
        IsPreProbability L (semanticComponent hF k) ∧
        semanticDim L (semanticComponent hF k) = 1 ∧
        semanticComponent hF k ⊤ = 0 ∧
        ¬ IsQuasiProbability L (semanticComponent hF k) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  have hsing : LinearIndepOn ℚ Q ({⊤} : Set L) :=
    (linearIndepOn_singleton_iff ℚ).mpr (by rw [hTop]; exact one_ne_zero)
  obtain ⟨b, -, htop_b, hb_span, hb_li⟩ :=
    exists_linearIndepOn_extension hsing (Set.subset_univ ({⊤} : Set L))
  let F : Finset L := b.toFinset
  have hF_coe : (F : Set L) = b := Set.coe_toFinset b
  have hli : LinearIndependent ℚ (fun x : F ↦ Q x.1) :=
    hb_li.comp (fun x : F ↦ ⟨x.1, hF_coe ▸ Finset.mem_coe.mpr x.2⟩)
      (fun ⟨_, _⟩ ⟨_, _⟩ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))
  have hspan : Submodule.span ℚ (Q '' (F : Set L)) = Submodule.span ℚ (Set.range Q) := by
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range Q (F : Set L))) ?_
    rw [hF_coe]
    refine Submodule.span_le.mpr ?_
    rw [← Set.image_univ]
    exact hb_span
  have hF : IsSemanticFrame L Q F := (isSemanticFrame_iff_span Q F).mpr ⟨hli, hspan⟩
  have hTopMem : ⊤ ∈ F := Finset.mem_coe.mp (hF_coe ▸ htop_b (Set.mem_singleton (⊤ : L)))
  have htop_val : semanticComponent hF ⟨⊤, hTopMem⟩ ⊤ = 1 := by
    dsimp only [semanticComponent]
    rw [frameCoord_self hF ⟨⊤, hTopMem⟩ ⟨⊤, hTopMem⟩]
    simp [hTop]
  have htop_qp : IsQuasiProbability L (semanticComponent hF ⟨⊤, hTopMem⟩) := by
    refine ⟨isPreProbability_semanticComponent hF hQ ⟨⊤, hTopMem⟩, fun s ↦ ?_, Or.inl htop_val⟩
    refine ⟨frameCoord hF s ⟨⊤, hTopMem⟩, ?_⟩
    simp [semanticComponent, hTop]
  refine ⟨F, hF, hTopMem, htop_qp, htop_val, semanticDim_semanticComponent hF ⟨⊤, hTopMem⟩,
    fun k hk ↦ ?_⟩
  have hk_top_zero : semanticComponent hF k ⊤ = 0 := by
    dsimp only [semanticComponent]
    have hkne : k ≠ ⟨⊤, hTopMem⟩ := fun heq ↦ hk (congrArg Subtype.val heq)
    rw [frameCoord_self hF ⟨⊤, hTopMem⟩ k, ite_eq_right_iff.mpr (fun h ↦ False.elim (hkne h)),
      Rat.cast_zero, zero_mul]
  have hk_not_qp : ¬ IsQuasiProbability L (semanticComponent hF k) := by
    intro hqp
    rcases hqp.2.2 with h1 | hzero
    · rw [hk_top_zero] at h1
      exact zero_ne_one h1
    · have hk_val : semanticComponent hF k k.1 = Q k.1 := by
        dsimp only [semanticComponent]
        rw [frameCoord_self hF k k]
        simp
      exact hF.ne_zero k.2 (hk_val.symm.trans (hzero k.1))
  exact ⟨isPreProbability_semanticComponent hF hQ k, semanticDim_semanticComponent hF k,
    hk_top_zero, hk_not_qp⟩

end HigherSemanticDimension

/-! ### Regularity collapse of `a`-functions -/

section RegularityCollapse

private lemma cauchyAdditive_map_zero {M : Type*} [AddCommGroup M] {a : M → M}
    (hadd : ∀ x y : M, a (x + y) = a x + a y) : a 0 = 0 := by
  have h : a 0 + a 0 = a 0 + 0 := by
    rw [← hadd 0 0, zero_add, add_zero]
  exact add_left_cancel h

private def cauchyAdditive_toAddMonoidHom {M : Type*} [AddCommGroup M] {a : M → M}
    (hadd : ∀ x y : M, a (x + y) = a x + a y) : M →+ M :=
  AddMonoidHom.mk' a hadd

private lemma cauchyAdditive_qLinear {a : ℂ → ℂ}
    (hadd : ∀ x y : ℂ, a (x + y) = a x + a y) (q : ℚ) (z : ℂ) :
    a ((q : ℂ) * z) = (q : ℂ) * a z := by
  have h := map_ratCast_smul (cauchyAdditive_toAddMonoidHom hadd) ℚ ℚ q z
  simpa only [cauchyAdditive_toAddMonoidHom, AddMonoidHom.mk'_apply, Rat.cast_id,
    Rat.smul_def] using h

/-- Any Cauchy-additive map `a : ℂ → ℂ` that is complex differentiable at `0` is complex
multiplication by `deriv a 0`. -/
theorem cauchyAdditive_differentiableAt_zero_eq_mul {a : ℂ → ℂ}
    (hadd : ∀ x y : ℂ, a (x + y) = a x + a y) (hd : DifferentiableAt ℂ a 0) (z : ℂ) :
    a z = deriv a 0 * z := by
  by_cases hz : z = 0
  · subst hz
    rw [cauchyAdditive_map_zero hadd, mul_zero]
  · let u : ℕ → ℂ := fun n ↦ ((1 / ((n : ℚ) + 1) : ℚ) : ℂ) * z
    have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n ↦ by
      have hq : (1 / ((n : ℚ) + 1) : ℚ) ≠ 0 := by positivity
      exact mul_ne_zero (Rat.cast_ne_zero.mpr hq) hz
    have hslope_eq : ∀ n : ℕ, (u n)⁻¹ • (a (0 + u n) - a 0) = z⁻¹ * a z := fun n ↦ by
      have hq : ((1 / ((n : ℚ) + 1) : ℚ) : ℂ) ≠ 0 :=
        Rat.cast_ne_zero.mpr (by positivity)
      rw [zero_add, cauchyAdditive_map_zero hadd, sub_zero]
      dsimp only [u]
      rw [cauchyAdditive_qLinear hadd, smul_eq_mul, mul_inv_rev, mul_assoc]
      congr 1
      rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    have hu_tendsto_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
      have hq_tendsto :
          Filter.Tendsto (fun n : ℕ ↦ ((1 / ((n : ℚ) + 1) : ℚ) : ℂ)) Filter.atTop (nhds 0) := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Filter.Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1)) Filter.atTop (nhds 0))
      simpa only [zero_mul] using hq_tendsto.mul_const z
    have hu_nhdsNE : Filter.Tendsto u Filter.atTop (nhdsWithin 0 ({0}ᶜ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto_zero
        (Filter.Eventually.of_forall fun n ↦ hu_ne n)
    have hderiv_lim :
        Filter.Tendsto (fun n : ℕ ↦ (u n)⁻¹ • (a (0 + u n) - a 0))
          Filter.atTop (nhds (deriv a 0)) :=
      (hd.hasDerivAt.tendsto_slope_zero).comp hu_nhdsNE
    have hconst_lim :
        Filter.Tendsto (fun n : ℕ ↦ (u n)⁻¹ • (a (0 + u n) - a 0))
          Filter.atTop (nhds (z⁻¹ * a z)) := by
      simp only [hslope_eq]
      exact tendsto_const_nhds
    have hval : z⁻¹ * a z = deriv a 0 := tendsto_nhds_unique hconst_lim hderiv_lim
    calc a z
        = z * (z⁻¹ * a z) := by rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      _ = z * deriv a 0 := by rw [hval]
      _ = deriv a 0 * z := mul_comm _ _

/-- A complex-differentiable `a`-function is precisely multiplication by a nonzero complex
constant `c ≠ 0`. -/
theorem isAFunction_differentiable_iff {a : ℂ → ℂ} :
    (IsAFunction a ∧ Differentiable ℂ a) ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, a z = c * z := by
  refine ⟨fun ⟨ha, hd⟩ ↦ ⟨deriv a 0, ?_, cauchyAdditive_differentiableAt_zero_eq_mul ha.2 (hd 0)⟩,
    ?_⟩
  · intro hc0
    have h1 : a 1 = 0 := by
      rw [cauchyAdditive_differentiableAt_zero_eq_mul ha.2 (hd 0) 1, hc0, zero_mul]
    have h01 : (1 : ℂ) = 0 := ha.1.1 (h1.trans ha.map_zero.symm)
    exact one_ne_zero h01
  · rintro ⟨c, hc0, ha_eq⟩
    have hadd : ∀ x y : ℂ, a (x + y) = a x + a y := fun x y ↦ by
      simp only [ha_eq, mul_add]
    have hinj : Function.Injective a := fun x y hxy ↦ by
      simp only [ha_eq] at hxy
      exact mul_left_cancel₀ hc0 hxy
    have hsurj : Function.Surjective a := fun w ↦ ⟨c⁻¹ * w, by
      rw [ha_eq, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]⟩
    have hd : Differentiable ℂ a := by
      have ha_fun : a = fun z ↦ c * z := funext ha_eq
      rw [ha_fun]
      exact (differentiable_id (𝕜 := ℂ)).const_mul c
    exact ⟨⟨⟨hinj, hsurj⟩, hadd⟩, hd⟩

/-- Under holomorphicity, a single canonical normalisation `R ⊤ = 1` fixes the global complex
scaling factor `c = 1` and eliminates all residual `a`-freedom even in higher semantic
dimension (`main.tex:1775`). -/
theorem eq_of_differentiable_aFunction_top_one {L : Type u} [BooleanAlgebra L]
    {R : L → ℂ} (htop : R ⊤ = 1) {a : ℂ → ℂ} (ha : IsAFunction a)
    (hd : Differentiable ℂ a) (hatop : (a ∘ R) ⊤ = 1) (s : L) :
    (a ∘ R) s = R s := by
  obtain ⟨c, _, hc⟩ := isAFunction_differentiable_iff.mp ⟨ha, hd⟩
  have hc1 : c = 1 := by
    have h1 : a (R ⊤) = c * R ⊤ := hc (R ⊤)
    rw [show a (R ⊤) = 1 from hatop, htop, mul_one] at h1
    exact h1.symm
  simp [hc, hc1]

/-- A Cauchy-additive map `a : ℝ → ℝ` that is continuous at a single point `x₀` is real-linear:
`a x = a 1 * x`. -/
theorem cauchyAdditive_real_continuousAt_eq_mul {a : ℝ → ℝ}
    (hadd : ∀ x y : ℝ, a (x + y) = a x + a y) {x₀ : ℝ} (hc : ContinuousAt a x₀) (x : ℝ) :
    a x = a 1 * x := by
  have hcont : Continuous a := by
    rw [continuous_iff_continuousAt]
    intro y
    have heq : a = fun z ↦ a (z - y + x₀) + (a y - a x₀) := by
      ext z
      have h1 : a ((z - y + x₀) + (y - x₀)) = a (z - y + x₀) + a (y - x₀) :=
        hadd (z - y + x₀) (y - x₀)
      have hz_eq : (z - y + x₀) + (y - x₀) = z := by ring
      have h2 : a ((y - x₀) + x₀) = a (y - x₀) + a x₀ := hadd (y - x₀) x₀
      have hy_eq : (y - x₀) + x₀ = y := sub_add_cancel y x₀
      rw [hz_eq] at h1
      rw [hy_eq] at h2
      linarith
    rw [heq]
    have hshift : ContinuousAt (fun z ↦ z - y + x₀) y :=
      (continuousAt_id.sub continuousAt_const).add continuousAt_const
    have hc' : ContinuousAt (fun z ↦ a (z - y + x₀)) y := by
      refine hc.comp_of_eq hshift ?_
      ring
    exact hc'.add continuousAt_const
  let f : ℝ →+ ℝ := cauchyAdditive_toAddMonoidHom hadd
  have hf_cont : Continuous f := hcont
  let L : ℝ →L[ℝ] ℝ := f.toRealLinearMap hf_cont
  calc a x
      = L (x • (1 : ℝ)) := by simp [L, f, cauchyAdditive_toAddMonoidHom]
    _ = x • L 1 := L.map_smul x 1
    _ = a 1 * x := by
        simp only [L, f, cauchyAdditive_toAddMonoidHom, smul_eq_mul,
          AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.mk'_apply]
        exact mul_comm x (a 1)

/-- A Cauchy-additive map `a : ℂ → ℂ` that is continuous at a single point `z₀` is
`ℝ`-linear. -/
theorem cauchyAdditive_complex_continuousAt_realLinear {a : ℂ → ℂ}
    (hadd : ∀ x y : ℂ, a (x + y) = a x + a y) {z₀ : ℂ} (hc : ContinuousAt a z₀)
    (r : ℝ) (z : ℂ) :
    a ((r : ℂ) * z) = (r : ℂ) * a z := by
  have hcont : Continuous a := by
    rw [continuous_iff_continuousAt]
    intro y
    have heq : a = fun w ↦ a (w - y + z₀) + (a y - a z₀) := by
      ext w
      have h1 : a ((w - y + z₀) + (y - z₀)) = a (w - y + z₀) + a (y - z₀) :=
        hadd (w - y + z₀) (y - z₀)
      have hw_eq : (w - y + z₀) + (y - z₀) = w := by ring
      have h2 : a ((y - z₀) + z₀) = a (y - z₀) + a z₀ := hadd (y - z₀) z₀
      have hy_eq : (y - z₀) + z₀ = y := sub_add_cancel y z₀
      rw [hw_eq] at h1
      rw [hy_eq] at h2
      calc a w
          = a (w - y + z₀) + a (y - z₀) := h1
        _ = a (w - y + z₀) + (a y - a z₀) := by
            have hy_sub : a (y - z₀) = a y - a z₀ := eq_sub_of_add_eq h2.symm
            rw [hy_sub]
    rw [heq]
    have hshift : ContinuousAt (fun w ↦ w - y + z₀) y :=
      (continuousAt_id.sub continuousAt_const).add continuousAt_const
    have hc' : ContinuousAt (fun w ↦ a (w - y + z₀)) y := by
      refine hc.comp_of_eq hshift ?_
      ring
    exact hc'.add continuousAt_const
  let f : ℂ →+ ℂ := cauchyAdditive_toAddMonoidHom hadd
  have hf_cont : Continuous f := hcont
  let L : ℂ →L[ℝ] ℂ := f.toRealLinearMap hf_cont
  simpa only [L, f, cauchyAdditive_toAddMonoidHom, Complex.real_smul,
    AddMonoidHom.coe_toRealLinearMap, AddMonoidHom.mk'_apply] using L.map_smul r z

end RegularityCollapse

/-! ### Irrational probabilities and continued-fraction magnification -/

section IrrationalExamples

private lemma twoAtomProb_isPreProbability (w₀ w₁ : ℂ) :
    IsPreProbability (StdUniverse.{0} 2)
      (fun s ↦ ∑ i : Fin 2, if ULift.up i ∈ s then (if i = 0 then w₀ else w₁) else 0) := by
  refine IsAdditiveValuation.isPreProbability ⟨?_, fun {s t} hst ↦ ?_⟩
  · simp
  · simp only [Finset.mem_union]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : ¬ (ULift.up i ∈ s ∧ ULift.up i ∈ t) := fun ⟨hs, ht⟩ ↦
      Finset.disjoint_left.mp hst hs ht
    by_cases hs : ULift.up i ∈ s <;> by_cases ht : ULift.up i ∈ t
    · exact False.elim (hnot ⟨hs, ht⟩)
    · simp [hs, ht]
    · simp [hs, ht]
    · simp [hs, ht]

private lemma one_sqrt_two_real_linIndep (β : ℝ) (hβ : Irrational β) :
    LinearIndependent ℚ ![(1 : ℂ), (β : ℂ)] := by
  rw [LinearIndependent.pair_iff' one_ne_zero]
  intro q hq
  have hre : (q • (1 : ℂ)).re = (β : ℂ).re := congrArg Complex.re hq
  simp only [Rat.smul_def, Complex.ofReal_re, mul_one, Complex.ratCast_re] at hre
  exact hβ ⟨q, hre⟩

/-- The two-atom irrational probability assigning `1 / 2 - √2 / 10` to `0` and
`1 / 2 + √2 / 10` to `1` on `StdUniverse.{0} 2`. -/
@[expose]
noncomputable def irrationalExProb (s : StdUniverse.{0} 2) : ℂ :=
  ∑ i : Fin 2,
    if ULift.up i ∈ s then
      (if i = 0 then 1 / 2 - (Real.sqrt 2 : ℂ) / 10 else 1 / 2 + (Real.sqrt 2 : ℂ) / 10)
    else 0

/-- The rational part of `irrationalExProb`, assigning `1 / 2` to both atoms. -/
@[expose]
noncomputable def irrationalExRat (s : StdUniverse.{0} 2) : ℂ :=
  ∑ i : Fin 2, if ULift.up i ∈ s then (1 / 2 : ℂ) else 0

/-- The irrational top-zero part of `irrationalExProb`, assigning `-√2 / 10` to `0` and
`+√2 / 10` to `1`. -/
@[expose]
noncomputable def irrationalExIrr (s : StdUniverse.{0} 2) : ℂ :=
  ∑ i : Fin 2,
    if ULift.up i ∈ s then
      (if i = 0 then -(Real.sqrt 2 : ℂ) / 10 else (Real.sqrt 2 : ℂ) / 10)
    else 0

lemma irrationalExProb_def (s : StdUniverse.{0} 2) :
    irrationalExProb s =
      ∑ i : Fin 2,
        if ULift.up i ∈ s then
          (if i = 0 then 1 / 2 - (Real.sqrt 2 : ℂ) / 10 else 1 / 2 + (Real.sqrt 2 : ℂ) / 10)
        else 0 := rfl

private lemma sqrt_two_div_ten_lt_half : Real.sqrt 2 / 10 < 1 / 2 := by
  have hsq : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    norm_num
  linarith

/-- `irrationalExProb` is a normalised nonnegative real-valued probability on
`StdUniverse.{0} 2` of semantic dimension `2`. -/
theorem irrationalExProb_properties :
    IsPreProbability (StdUniverse.{0} 2) irrationalExProb ∧
      irrationalExProb ⊤ = 1 ∧
      (∀ s : StdUniverse.{0} 2, (irrationalExProb s).im = 0 ∧ 0 ≤ (irrationalExProb s).re) ∧
      semanticDim (StdUniverse.{0} 2) irrationalExProb = 2 := by
  have hpre : IsPreProbability (StdUniverse.{0} 2) irrationalExProb :=
    twoAtomProb_isPreProbability (1 / 2 - (Real.sqrt 2 : ℂ) / 10) (1 / 2 + (Real.sqrt 2 : ℂ) / 10)
  have htop : irrationalExProb ⊤ = 1 := by
    dsimp only [irrationalExProb]
    rw [Fin.sum_univ_two]
    simp only [Finset.top_eq_univ, Finset.mem_univ, ↓reduceIte, Fin.isValue]
    norm_num
  have hpos : ∀ s : StdUniverse.{0} 2,
      (irrationalExProb s).im = 0 ∧ 0 ≤ (irrationalExProb s).re := by
    intro s
    have hlt := sqrt_two_div_ten_lt_half
    have h0 : 0 ≤ 1 / 2 - Real.sqrt 2 / 10 := by linarith
    have h1 : 0 ≤ 1 / 2 + Real.sqrt 2 / 10 := by
      have hsq_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      linarith
    dsimp only [irrationalExProb]
    rw [Fin.sum_univ_two]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    by_cases hs0 : ULift.up (0 : Fin 2) ∈ s <;> by_cases hs1 : ULift.up (1 : Fin 2) ∈ s
    · simp only [hs0, hs1, ↓reduceIte, Complex.add_im, Complex.sub_im, Complex.div_ofNat_im,
        Complex.one_im, Complex.ofReal_im, Complex.add_re, Complex.sub_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.ofReal_re]
      norm_num
    · simp [hs0, hs1]
      linarith
    · simp [hs0, hs1]
      linarith
    · simp [hs0, hs1]
  have hdim_le : semanticDim (StdUniverse.{0} 2) irrationalExProb ≤ 2 := by
    simpa [atomCount_stdUniverse] using semanticDim_le_atomCount hpre
  have hli : LinearIndependent ℚ ![irrationalExProb ⊤, irrationalExProb (stdAtom.{0} 2 1)] := by
    rw [LinearIndependent.pair_iff' (by rw [htop]; exact one_ne_zero)]
    intro q hq
    have ha1 : irrationalExProb (stdAtom.{0} 2 1) = 1 / 2 + (Real.sqrt 2 : ℂ) / 10 := by
      dsimp only [irrationalExProb]
      rw [Fin.sum_univ_two]
      simp [mem_stdAtom]
    rw [htop, ha1] at hq
    have hre : (q • (1 : ℂ)).re = (1 / 2 + (Real.sqrt 2 : ℂ) / 10).re :=
      congrArg Complex.re hq
    simp only [Rat.smul_def, Complex.one_re, mul_one, Complex.add_re, Complex.div_ofNat_re,
      Complex.ofReal_re, Complex.ratCast_re] at hre
    have hsqrt_rat : Real.sqrt 2 = ((10 * q - 5 : ℚ) : ℝ) := by
      push_cast
      linarith
    exact irrational_sqrt_two ⟨10 * q - 5, hsqrt_rat.symm⟩
  have hspan_le :
      Submodule.span ℚ (Set.range ![irrationalExProb ⊤, irrationalExProb (stdAtom.{0} 2 1)]) ≤
        Submodule.span ℚ (Set.range irrationalExProb) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨⊤, rfl⟩
    · exact Submodule.subset_span ⟨stdAtom.{0} 2 1, rfl⟩
  have hdim_ge : 2 ≤ semanticDim (StdUniverse.{0} 2) irrationalExProb := by
    have _ : Module.Finite ℚ (Submodule.span ℚ (Set.range irrationalExProb)) :=
      Module.Finite.span_of_finite ℚ (Set.finite_range irrationalExProb)
    have h2 : Module.finrank ℚ
        (Submodule.span ℚ
          (Set.range ![irrationalExProb ⊤, irrationalExProb (stdAtom.{0} 2 1)])) = 2 := by
      simpa using finrank_span_eq_card hli
    have hle := Submodule.finrank_mono hspan_le
    rw [h2] at hle
    exact hle
  exact ⟨hpre, htop, hpos, le_antisymm hdim_le hdim_ge⟩

/-- Decomposition `irrationalExProb = irrationalExRat + irrationalExIrr` where
`irrationalExRat ⊤ = 1` and `irrationalExIrr ⊤ = 0`. -/
theorem irrationalExProb_decomp :
    (∀ s : StdUniverse.{0} 2, irrationalExProb s = irrationalExRat s + irrationalExIrr s) ∧
      irrationalExRat ⊤ = 1 ∧ irrationalExIrr ⊤ = 0 := by
  refine ⟨fun s ↦ ?_, ?_, ?_⟩
  · dsimp only [irrationalExProb, irrationalExRat, irrationalExIrr]
    simp only [Fin.sum_univ_two, Fin.isValue]
    split_ifs <;> ring
  · dsimp only [irrationalExRat]
    rw [Fin.sum_univ_two]
    simp only [Finset.top_eq_univ, Finset.mem_univ, ↓reduceIte]
    norm_num
  · dsimp only [irrationalExIrr]
    rw [Fin.sum_univ_two]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Finset.top_eq_univ, Finset.mem_univ, ↓reduceIte,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    ring

private noncomputable def qLinearExtensionOfIrrationalW (β : ℝ) (hβ : Irrational β) (c : ℚ)
    (hc : c ≠ 0) :
    let W : Submodule ℚ ℂ := Submodule.span ℚ (Set.range ![(1 : ℂ), (β : ℂ)])
    W ≃ₗ[ℚ] W := by
  classical
  let v : Fin 2 → ℂ := ![1, (β : ℂ)]
  have hv_li : LinearIndependent ℚ v := one_sqrt_two_real_linIndep β hβ
  let W : Submodule ℚ ℂ := Submodule.span ℚ (Set.range v)
  let bW : Module.Basis (Fin 2) ℚ W := Module.Basis.span hv_li
  let w : Fin 2 → W := fun i ↦ if i = 0 then bW 0 else c • bW 1
  have hw_li : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    rw [Fin.sum_univ_two] at hf
    have h0 : w 0 = bW 0 := rfl
    have h1 : w 1 = c • bW 1 := ite_eq_right_iff.mpr (fun h ↦ False.elim (one_ne_zero h))
    rw [h0, h1, smul_smul] at hf
    have hc0 : f 0 = 0 := by
      have hbw := bW.linearIndependent
      rw [Fintype.linearIndependent_iff] at hbw
      have hcoord := hbw ![f 0, f 1 * c] (by simpa [Fin.sum_univ_two] using hf) 0
      simpa using hcoord
    have hc1 : f 1 * c = 0 := by
      have hbw := bW.linearIndependent
      rw [Fintype.linearIndependent_iff] at hbw
      have hcoord := hbw ![f 0, f 1 * c] (by simpa [Fin.sum_univ_two] using hf) 1
      simpa using hcoord
    have hf1 : f 1 = 0 := (mul_eq_zero.mp hc1).resolve_right hc
    fin_cases i
    · exact hc0
    · exact hf1
  have hw_span : Submodule.span ℚ (Set.range w) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← bW.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · have hw1 : w 1 = c • bW 1 := ite_eq_right_iff.mpr (fun h ↦ False.elim (one_ne_zero h))
      have hmem : bW 1 = c⁻¹ • w 1 := by
        rw [hw1, smul_smul, inv_mul_cancel₀ hc, one_smul]
      change bW 1 ∈ Submodule.span ℚ (Set.range w)
      rw [hmem]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  exact bW.equiv (Module.Basis.mk hw_li (le_of_eq hw_span.symm)) (Equiv.refl (Fin 2))

private noncomputable def qLinearExtensionOfIrrational (β : ℝ) (hβ : Irrational β) (c : ℚ)
    (hc : c ≠ 0) : ℂ ≃ₗ[ℚ] ℂ :=
  let W : Submodule ℚ ℂ := Submodule.span ℚ (Set.range ![(1 : ℂ), (β : ℂ)])
  let Q : Submodule ℚ ℂ := (Submodule.exists_isCompl W).choose
  let hQ : IsCompl W Q := (Submodule.exists_isCompl W).choose_spec
  let eW : W ≃ₗ[ℚ] W := qLinearExtensionOfIrrationalW β hβ c hc
  let eProd : (W × Q) ≃ₗ[ℚ] ℂ := Submodule.prodEquivOfIsCompl W Q hQ
  eProd.symm.trans ((eW.prodCongr (LinearEquiv.refl ℚ Q)).trans eProd)

private lemma qLinearExtensionOfIrrationalW_apply_zero (β : ℝ) (hβ : Irrational β) (c : ℚ)
    (hc : c ≠ 0) :
    let W : Submodule ℚ ℂ := Submodule.span ℚ (Set.range ![(1 : ℂ), (β : ℂ)])
    let bW : Module.Basis (Fin 2) ℚ W := Module.Basis.span (one_sqrt_two_real_linIndep β hβ)
    qLinearExtensionOfIrrationalW β hβ c hc (bW 0) = bW 0 := by
  dsimp only [qLinearExtensionOfIrrationalW]
  rw [Module.Basis.equiv_apply]
  simp

private lemma qLinearExtensionOfIrrationalW_apply_one (β : ℝ) (hβ : Irrational β) (c : ℚ)
    (hc : c ≠ 0) :
    let W : Submodule ℚ ℂ := Submodule.span ℚ (Set.range ![(1 : ℂ), (β : ℂ)])
    let bW : Module.Basis (Fin 2) ℚ W := Module.Basis.span (one_sqrt_two_real_linIndep β hβ)
    qLinearExtensionOfIrrationalW β hβ c hc (bW 1) = c • bW 1 := by
  dsimp only [qLinearExtensionOfIrrationalW]
  rw [Module.Basis.equiv_apply]
  simp

private lemma qLinearExtensionOfIrrational_apply_one (β : ℝ) (hβ : Irrational β) (c : ℚ)
    (hc : c ≠ 0) :
    qLinearExtensionOfIrrational β hβ c hc 1 = 1 := by
  dsimp only [qLinearExtensionOfIrrational]
  set W : Submodule ℚ ℂ := Submodule.span ℚ (Set.range ![(1 : ℂ), (β : ℂ)])
  set bW : Module.Basis (Fin 2) ℚ W := Module.Basis.span (one_sqrt_two_real_linIndep β hβ)
  set Q : Submodule ℚ ℂ := (Submodule.exists_isCompl W).choose
  set hQ : IsCompl W Q := (Submodule.exists_isCompl W).choose_spec
  have hx1 : (1 : ℂ) = ((bW 0 : W) : ℂ) := by
    rw [Module.Basis.span_apply]
    rfl
  calc (((Submodule.prodEquivOfIsCompl W Q hQ).symm.trans
        ((qLinearExtensionOfIrrationalW β hβ c hc).prodCongr (LinearEquiv.refl ℚ Q) ≪≫ₗ
          Submodule.prodEquivOfIsCompl W Q hQ)) 1)
      = ((Submodule.prodEquivOfIsCompl W Q hQ)
          (((qLinearExtensionOfIrrationalW β hβ c hc).prodCongr (LinearEquiv.refl ℚ Q))
            ((Submodule.prodEquivOfIsCompl W Q hQ).symm ((bW 0 : W) : ℂ)))) := by
          rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← hx1]
    _ = ((Submodule.prodEquivOfIsCompl W Q hQ)
          (((qLinearExtensionOfIrrationalW β hβ c hc) (bW 0), 0))) := by
          rw [Submodule.prodEquivOfIsCompl_symm_apply_left (p := W) (q := Q) hQ (bW 0)]
          simp
    _ = ((bW 0 : W) : ℂ) := by
          rw [qLinearExtensionOfIrrationalW_apply_zero]
          simp [hx1]
    _ = 1 := hx1.symm

private lemma qLinearExtensionOfIrrational_apply_beta (β : ℝ) (hβ : Irrational β) (c : ℚ)
    (hc : c ≠ 0) :
    qLinearExtensionOfIrrational β hβ c hc (β : ℂ) = (c : ℂ) * (β : ℂ) := by
  dsimp only [qLinearExtensionOfIrrational]
  set W : Submodule ℚ ℂ := Submodule.span ℚ (Set.range ![(1 : ℂ), (β : ℂ)])
  set bW : Module.Basis (Fin 2) ℚ W := Module.Basis.span (one_sqrt_two_real_linIndep β hβ)
  set Q : Submodule ℚ ℂ := (Submodule.exists_isCompl W).choose
  set hQ : IsCompl W Q := (Submodule.exists_isCompl W).choose_spec
  have hxb : (β : ℂ) = ((bW 1 : W) : ℂ) := by
    rw [Module.Basis.span_apply]
    rfl
  calc (((Submodule.prodEquivOfIsCompl W Q hQ).symm.trans
        ((qLinearExtensionOfIrrationalW β hβ c hc).prodCongr (LinearEquiv.refl ℚ Q) ≪≫ₗ
          Submodule.prodEquivOfIsCompl W Q hQ)) (β : ℂ))
      = ((Submodule.prodEquivOfIsCompl W Q hQ)
          (((qLinearExtensionOfIrrationalW β hβ c hc).prodCongr (LinearEquiv.refl ℚ Q))
            ((Submodule.prodEquivOfIsCompl W Q hQ).symm ((bW 1 : W) : ℂ)))) := by
          rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← hxb]
    _ = ((Submodule.prodEquivOfIsCompl W Q hQ)
          (((qLinearExtensionOfIrrationalW β hβ c hc) (bW 1), 0))) := by
          rw [Submodule.prodEquivOfIsCompl_symm_apply_left (p := W) (q := Q) hQ (bW 1)]
          simp
    _ = ((c • bW 1 : W) : ℂ) := by
          rw [qLinearExtensionOfIrrationalW_apply_one]
          simp [hxb]
    _ = (c : ℂ) * (β : ℂ) := by
          rw [SetLike.val_smul, ← hxb, complex_ratCast_mul]

/-- For any irrational real number `β` and any nonzero rational scaling factor `M : ℚ`, there
exists an `a`-function `a : ℂ → ℂ` fixing `1` and multiplying `β` by `M`. -/
theorem exists_aFunction_of_irrational (β : ℝ) (hβ : Irrational β) (M : ℚ) (hM : M ≠ 0) :
    ∃ a : ℂ → ℂ, IsAFunction a ∧ a 1 = 1 ∧ a (β : ℂ) = (M : ℂ) * (β : ℂ) := by
  let e : ℂ ≃ₗ[ℚ] ℂ := qLinearExtensionOfIrrational β hβ M hM
  refine ⟨e, AddEquiv.isAFunction e.toAddEquiv, qLinearExtensionOfIrrational_apply_one β hβ M hM,
    qLinearExtensionOfIrrational_apply_beta β hβ M hM⟩

/-- There exists an `a`-function fixing `1` and doubling `√2`, so `a ∘ irrationalExProb`
remains a normalised nonnegative probability on `StdUniverse.{0} 2` while changing the atomic
values to `1 / 2 ± √2 / 5`. -/
theorem exists_irrationalEx_aFunction :
    ∃ a : ℂ → ℂ,
      IsAFunction a ∧
        (∀ x y : ℚ, a ((x : ℂ) + (y : ℂ) * (Real.sqrt 2 : ℂ)) =
          (x : ℂ) + 2 * (y : ℂ) * (Real.sqrt 2 : ℂ)) ∧
        IsPreProbability (StdUniverse.{0} 2) (a ∘ irrationalExProb) ∧
        (a ∘ irrationalExProb) ⊤ = 1 ∧
        (∀ s : StdUniverse.{0} 2,
          ((a ∘ irrationalExProb) s).im = 0 ∧ 0 ≤ ((a ∘ irrationalExProb) s).re) ∧
        (a ∘ irrationalExProb) (stdAtom.{0} 2 0) = 1 / 2 - (Real.sqrt 2 : ℂ) / 5 ∧
        (a ∘ irrationalExProb) (stdAtom.{0} 2 1) = 1 / 2 + (Real.sqrt 2 : ℂ) / 5 := by
  obtain ⟨a, ha, ha1, hasqrt⟩ :=
    exists_aFunction_of_irrational (Real.sqrt 2) irrational_sqrt_two 2 two_ne_zero
  have hformula : ∀ x y : ℚ,
      a ((x : ℂ) + (y : ℂ) * (Real.sqrt 2 : ℂ)) =
        (x : ℂ) + 2 * (y : ℂ) * (Real.sqrt 2 : ℂ) := fun x y ↦ by
    rw [ha.2, ← mul_one (x : ℂ), ha.qLinear x 1, ha1, ha.qLinear y (Real.sqrt 2 : ℂ), hasqrt]
    push_cast
    ring
  have hpre : IsPreProbability (StdUniverse.{0} 2) (a ∘ irrationalExProb) :=
    irrationalExProb_properties.1.comp_aFunction ha
  have htop : (a ∘ irrationalExProb) ⊤ = 1 := by
    change a (irrationalExProb ⊤) = 1
    rw [irrationalExProb_properties.2.1, ha1]
  have ha0 : (a ∘ irrationalExProb) (stdAtom.{0} 2 0) = 1 / 2 - (Real.sqrt 2 : ℂ) / 5 := by
    change a (irrationalExProb (stdAtom.{0} 2 0)) = _
    have hval : irrationalExProb (stdAtom.{0} 2 0) =
        ((1 / 2 : ℚ) : ℂ) + ((-1 / 10 : ℚ) : ℂ) * (Real.sqrt 2 : ℂ) := by
      dsimp only [irrationalExProb]
      simp [mem_stdAtom]
      ring
    rw [hval, hformula (1 / 2) (-1 / 10)]
    push_cast
    ring
  have ha1_atom : (a ∘ irrationalExProb) (stdAtom.{0} 2 1) = 1 / 2 + (Real.sqrt 2 : ℂ) / 5 := by
    change a (irrationalExProb (stdAtom.{0} 2 1)) = _
    have hval : irrationalExProb (stdAtom.{0} 2 1) =
        ((1 / 2 : ℚ) : ℂ) + ((1 / 10 : ℚ) : ℂ) * (Real.sqrt 2 : ℂ) := by
      dsimp only [irrationalExProb]
      simp [mem_stdAtom]
      ring
    rw [hval, hformula (1 / 2) (1 / 10)]
    push_cast
    ring
  have hpos : ∀ s : StdUniverse.{0} 2,
      ((a ∘ irrationalExProb) s).im = 0 ∧ 0 ≤ ((a ∘ irrationalExProb) s).re := by
    intro s
    have hsqrt_lt : Real.sqrt 2 / 5 < 1 / 2 := by
      have hsq : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by positivity)]
        norm_num
      linarith
    have h0 : 0 ≤ 1 / 2 - Real.sqrt 2 / 5 := by linarith
    have h1 : 0 ≤ 1 / 2 + Real.sqrt 2 / 5 := by
      have hsq_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      linarith
    have hs_atoms : s = (BooleanAlgebra.atomsBelow s).sup Subtype.val :=
      (BooleanAlgebra.sup_atomsBelow s).symm
    have hsum : (a ∘ irrationalExProb) s =
        ∑ at_ ∈ BooleanAlgebra.atomsBelow s, (a ∘ irrationalExProb) at_.1 := by
      conv_lhs => rw [hs_atoms]
      exact hpre.map_sup_atoms (BooleanAlgebra.atomsBelow s)
    have hterm : ∀ at_ : {a : StdUniverse.{0} 2 // IsAtom a},
        ((a ∘ irrationalExProb) at_.1).im = 0 ∧ 0 ≤ ((a ∘ irrationalExProb) at_.1).re := by
      intro at_
      let i : Fin 2 := (stdAtomEquiv.{0} 2).symm at_
      have hat_eq : at_.1 = stdAtom.{0} 2 i := by
        have h := (stdAtomEquiv.{0} 2).apply_symm_apply at_
        exact congrArg Subtype.val h.symm
      rw [hat_eq]
      match i with
      | ⟨0, _⟩ =>
        have hz : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
        rw [hz, ha0]
        simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.one_im, Complex.ofReal_im,
          Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re]
        constructor
        · norm_num
        · linarith
      | ⟨1, _⟩ =>
        have ho : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
        rw [ho, ha1_atom]
        simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, Complex.ofReal_im,
          Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re]
        constructor
        · norm_num
        · linarith
    rw [hsum]
    refine ⟨?_, ?_⟩
    · rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun at_ _ ↦ (hterm at_).1
    · rw [Complex.re_sum]
      exact Finset.sum_nonneg fun at_ _ ↦ (hterm at_).2
  exact ⟨a, ha, hformula, hpre, htop, hpos, ha0, ha1_atom⟩

/-- Contrast with `exists_irrationalEx_aFunction`: on the two-dimensional example
`irrationalExProb`, any holomorphic `a`-function preserving `⊤ ↦ 1` must fix `irrationalExProb`
pointwise (`main.tex:1775`). -/
theorem eq_of_differentiable_aFunction_irrationalExProb {a : ℂ → ℂ} (ha : IsAFunction a)
    (hd : Differentiable ℂ a) (hatop : (a ∘ irrationalExProb) ⊤ = 1) (s : StdUniverse.{0} 2) :
    (a ∘ irrationalExProb) s = irrationalExProb s :=
  eq_of_differentiable_aFunction_top_one irrationalExProb_properties.2.1 ha hd hatop s

/-- The fractional part `1 / (2 + 1 / (2 + ...))` at depth `n` in the continued-fraction
expansion of `√2`. -/
@[expose]
def sqrtTwoCFStep : ℕ → ℚ
  | 0 => 0
  | n + 1 => 1 / (2 + sqrtTwoCFStep n)

/-- The `n`-th continued-fraction convergent `1 + sqrtTwoCFStep n` to `√2`. -/
@[expose]
def sqrtTwoCF (n : ℕ) : ℚ :=
  1 + sqrtTwoCFStep n

/-- The `n`-th continued-fraction error `β_n = √2 - sqrtTwoCF n`. -/
@[expose]
noncomputable def sqrtTwoCFError (n : ℕ) : ℝ :=
  Real.sqrt 2 - (sqrtTwoCF n : ℝ)

private lemma sqrtTwoCFStep_nonneg (n : ℕ) : 0 ≤ sqrtTwoCFStep n := by
  induction n with
  | zero => simp [sqrtTwoCFStep]
  | succ n ih =>
    rw [sqrtTwoCFStep]
    positivity

private lemma sqrtTwoCFError_succ (n : ℕ) :
    sqrtTwoCFError (n + 1) =
      -sqrtTwoCFError n / ((2 + (sqrtTwoCFStep n : ℝ)) * (1 + Real.sqrt 2)) := by
  have h2_pos : (0 : ℝ) < 2 + (sqrtTwoCFStep n : ℝ) := by
    have := Rat.cast_nonneg (K := ℝ).mpr (sqrtTwoCFStep_nonneg n)
    linarith
  have hs_pos : (0 : ℝ) < 1 + Real.sqrt 2 := by
    have := Real.sqrt_nonneg 2
    linarith
  have h2_ne : (2 + (sqrtTwoCFStep n : ℝ)) ≠ 0 := h2_pos.ne'
  have hs_ne : (1 + Real.sqrt 2) ≠ 0 := hs_pos.ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  dsimp only [sqrtTwoCFError, sqrtTwoCF, sqrtTwoCFStep]
  push_cast
  field_simp
  nlinarith [hsq]

private lemma abs_sqrtTwoCFError_le (n : ℕ) :
    |sqrtTwoCFError n| ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    have hsq1 : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsq2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h0 : sqrtTwoCFError 0 = Real.sqrt 2 - 1 := by
      simp [sqrtTwoCFError, sqrtTwoCF, sqrtTwoCFStep]
    rw [h0, pow_zero, abs_of_pos (by linarith)]
    linarith
  | succ n ih =>
    rw [sqrtTwoCFError_succ, abs_div, abs_neg]
    have hden_ge : 2 ≤ |(2 + (sqrtTwoCFStep n : ℝ)) * (1 + Real.sqrt 2)| := by
      have h1 : (0 : ℝ) ≤ (sqrtTwoCFStep n : ℝ) :=
        Rat.cast_nonneg (K := ℝ).mpr (sqrtTwoCFStep_nonneg n)
      have hsq_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hprod : 2 ≤ (2 + (sqrtTwoCFStep n : ℝ)) * (1 + Real.sqrt 2) := by nlinarith
      rwa [abs_of_nonneg (by positivity)]
    calc |sqrtTwoCFError n| / |(2 + (sqrtTwoCFStep n : ℝ)) * (1 + Real.sqrt 2)|
        ≤ |sqrtTwoCFError n| / 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
      _ ≤ (1 / 2 : ℝ) ^ n / 2 := div_le_div_of_nonneg_right ih (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 1) := by ring

/-- Every continued-fraction approximation error `sqrtTwoCFError n` is nonzero (in fact
irrational). -/
theorem sqrtTwoCFError_ne_zero (n : ℕ) : sqrtTwoCFError n ≠ 0 :=
  (irrational_sqrt_two.sub_ratCast (sqrtTwoCF n)).ne_zero

/-- The continued-fraction approximation errors `sqrtTwoCFError n` converge to `0`. -/
theorem tendsto_sqrtTwoCFError :
    Filter.Tendsto sqrtTwoCFError Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n ↦ abs_nonneg _) abs_sqrtTwoCFError_le

/-- For every continued-fraction stage `n` and every nonzero rational magnification factor `M`,
there exists an `a`-function fixing `1` and scaling `sqrtTwoCFError n` by `M`. -/
theorem exists_aFunction_magnify_sqrtTwoCFError (n : ℕ) (M : ℚ) (hM : M ≠ 0) :
    ∃ a : ℂ → ℂ,
      IsAFunction a ∧ a 1 = 1 ∧ a (sqrtTwoCFError n : ℂ) = (M : ℂ) * (sqrtTwoCFError n : ℂ) :=
  exists_aFunction_of_irrational (sqrtTwoCFError n)
    (irrational_sqrt_two.sub_ratCast (sqrtTwoCF n)) M hM

end IrrationalExamples

end Papers.arxiv_2602_12334
