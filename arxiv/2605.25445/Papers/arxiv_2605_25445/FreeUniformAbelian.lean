module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Gong, Dekui Peng, "Cofinal types of
   topological groups", arXiv:2605.25445, https://arxiv.org/abs/2605.25445. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.RevInclusionDedekind
public import PaperLib.Order.Filter.TukeyTop
public import PaperLib.Order.Filter.Tukey.Additivity
public import PaperLib.Topology.Algebra.Group.FreeUniformTopological
public import Papers.arxiv_2605_25445.FinenessIndex

import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Tukey Type of Free Uniform Abelian Topological Groups

This module formalizes Section 3 (`Lemma \ref{3eq}` and its fineness-index corollary,
`CofTypeTopG_revised.tex:788–809`) of Gong and Peng (`arXiv:2605.25445` v2):

1. **Bounded Uniformly Continuous Pseudometrics (`UniformPseudometric X`)**: the poset
   $\mathcal{P}(X, \mathcal{U})$ of uniformly continuous pseudometrics on a uniform space
   $(X, \mathcal{U})$ bounded above by $1$, ordered pointwise (`CofTypeTopG_revised.tex:788`).
2. **Gartside–Nickolas–Tkachenko Equivalence (`\label{3eq}`, `CofTypeTopG_revised.tex:792–797`)**:
   $\mathcal{N}_0(A(X, \mathcal{U})) =_T (\mathcal{U}^\omega, \le) =_T \mathcal{P}(X, \mathcal{U})$
   via the Graev pseudometric on `FreeUniformAbelianTopologicalGroup X`, together with all four
   exact formulas for $\mathfrak{fi}(A(X, \mathcal{U}))$ (`CofTypeTopG_revised.tex:801–809`).

## Main declarations

- `Papers.arxiv_2605_25445.UniformPseudometric`: bounded-by-$1$ uniformly continuous
  pseudometrics $\mathcal{P}(X, \mathcal{U})$ with scoped `PartialOrder`, `OrderBot`,
  `Inhabited`, and `SemilatticeSup` (`IsDirectedOrder`) instances.
- `Papers.arxiv_2605_25445.freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow`,
  `Papers.arxiv_2605_25445.freeUniformAbelian_nhds_zero_tukeyEquiv_uniformPseudometric`:
  Lemma `3eq` (`\label{3eq}`).
- `Papers.arxiv_2605_25445.finenessIndex_freeUniformAbelian_cases`: fineness-index corollary for
  $A(X, \mathcal{U})$ (`CofTypeTopG_revised.tex:801–809`).

## Source correspondence

In `CofTypeTopG_revised.tex` (`arXiv:2605.25445` v2):

- Definition (`CofTypeTopG_revised.tex:788`): `UniformPseudometric`.
- Lemma `3eq` (`\label{3eq}`, `CofTypeTopG_revised.tex:792–797`):
  `freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow`,
  `freeUniformAbelian_nhds_zero_tukeyEquiv_uniformPseudometric`.
- Corollary (`CofTypeTopG_revised.tex:801–809`): `finenessIndex_freeUniformAbelian_cases`.

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

@[expose] public section

open Filter Order PaperLib PaperLib.Order PaperLib.UniformSpace Set Topology UniformSpace
open scoped Cardinal NNReal Ordinal Pointwise SetRel Uniformity

namespace Papers.arxiv_2605_25445

universe u

/-! ### Bounded uniformly continuous pseudometrics $\mathcal{P}(X, \mathcal{U})$ -/

section UniformPseudometrics

/-- The poset $\mathcal{P}(X, \mathcal{U})$ of uniformly continuous pseudometrics on a uniform
space `(X, 𝒰)` bounded above by `1`, ordered pointwise. -/
structure UniformPseudometric (X : Type u) [UniformSpace X] where
  /-- The underlying pseudometric distance function `X → X → ℝ`. -/
  dist : X → X → ℝ
  /-- Nonnegativity `0 ≤ dist x y`. -/
  nonneg : ∀ x y, 0 ≤ dist x y
  /-- Diagonal vanishing `dist x x = 0`. -/
  self : ∀ x, dist x x = 0
  /-- Symmetry `dist x y = dist y x`. -/
  symm : ∀ x y, dist x y = dist y x
  /-- Triangle inequality `dist x z ≤ dist x y + dist y z`. -/
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  /-- Uniform upper bound `dist x y ≤ 1`. -/
  le_one : ∀ x y, dist x y ≤ 1
  /-- Uniform continuity `{p : X × X | dist p.1 p.2 < ε} ∈ uniformity X` for every `ε > 0`. -/
  uniformContinuous : ∀ ε : ℝ, 0 < ε → {p : X × X | dist p.1 p.2 < ε} ∈ uniformity X

namespace UniformPseudometric

variable {X : Type u} [UniformSpace X]

/-- Extensionality for `UniformPseudometric X` by pointwise equality of `dist`. -/
@[ext]
theorem ext {d₁ d₂ : UniformPseudometric X} (h : ∀ x y, d₁.dist x y = d₂.dist x y) : d₁ = d₂ := by
  cases d₁; cases d₂; congr; exact funext fun x ↦ funext fun y ↦ h x y

/-- Pointwise partial order `d₁ ≤ d₂ ↔ ∀ x y, d₁.dist x y ≤ d₂.dist x y` on
`UniformPseudometric X`. -/
scoped instance instPartialOrder : PartialOrder (UniformPseudometric X) where
  le d₁ d₂ := ∀ x y, d₁.dist x y ≤ d₂.dist x y
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ x y := (h₁₂ x y).trans (h₂₃ x y)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun x y ↦ le_antisymm (h₁₂ x y) (h₂₁ x y)

/-- Pointwise order characterization on `UniformPseudometric X`. -/
@[simp, grind =]
lemma le_iff {d₁ d₂ : UniformPseudometric X} : d₁ ≤ d₂ ↔ ∀ x y, d₁.dist x y ≤ d₂.dist x y :=
  Iff.rfl

/-- Zero pseudometric forming the bottom element `⊥` of `UniformPseudometric X`. -/
scoped instance instOrderBot : OrderBot (UniformPseudometric X) where
  bot :=
    { dist := fun _ _ ↦ 0
      nonneg := fun _ _ ↦ le_rfl
      self := fun _ ↦ rfl
      symm := fun _ _ ↦ rfl
      triangle := fun _ _ _ ↦ by norm_num
      le_one := fun _ _ ↦ zero_le_one
      uniformContinuous := fun _ hε ↦ Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ hε }
  bot_le d x y := d.nonneg x y

/-- Pointwise evaluation of `(⊥ : UniformPseudometric X).dist`. -/
@[simp, grind =]
lemma dist_bot (x y : X) : (⊥ : UniformPseudometric X).dist x y = 0 := rfl

/-- `UniformPseudometric X` is inhabited by `⊥`. -/
scoped instance instInhabited : Inhabited (UniformPseudometric X) := ⟨⊥⟩

/-- Pointwise maximum join-semilattice structure on `UniformPseudometric X` (providing
`IsDirectedOrder (UniformPseudometric X)`). -/
scoped instance instSemilatticeSup : SemilatticeSup (UniformPseudometric X) where
  sup d₁ d₂ :=
    { dist := fun x y ↦ max (d₁.dist x y) (d₂.dist x y)
      nonneg := fun x y ↦ le_max_of_le_left (d₁.nonneg x y)
      self := fun x ↦ by simp [d₁.self, d₂.self]
      symm := fun x y ↦ by simp [d₁.symm, d₂.symm]
      triangle := fun x y z ↦ max_le
        (by linarith [d₁.triangle x y z, le_max_left (d₁.dist x y) (d₂.dist x y),
          le_max_left (d₁.dist y z) (d₂.dist y z)])
        (by linarith [d₂.triangle x y z, le_max_right (d₁.dist x y) (d₂.dist x y),
          le_max_right (d₁.dist y z) (d₂.dist y z)])
      le_one := fun x y ↦ max_le (d₁.le_one x y) (d₂.le_one x y)
      uniformContinuous := fun ε hε ↦ by
        refine Filter.mem_of_superset
          (Filter.inter_mem (d₁.uniformContinuous ε hε) (d₂.uniformContinuous ε hε)) ?_
        rintro ⟨x, y⟩ ⟨(h₁ : d₁.dist x y < ε), (h₂ : d₂.dist x y < ε)⟩
        exact max_lt h₁ h₂ }
  le_sup_left _ _ x y := le_max_left _ _
  le_sup_right _ _ x y := le_max_right _ _
  sup_le _ _ _ h₁ h₂ x y := max_le (h₁ x y) (h₂ x y)

/-- Pointwise evaluation of `(d₁ ⊔ d₂).dist`. -/
@[simp, grind =]
lemma dist_sup (d₁ d₂ : UniformPseudometric X) (x y : X) :
    (d₁ ⊔ d₂).dist x y = max (d₁.dist x y) (d₂.dist x y) := rfl

end UniformPseudometric

end UniformPseudometrics

open scoped UniformPseudometric

/-! ### Lemma `3eq` (`\label{3eq}`) and Fineness Index of $A(X, \mathcal{U})$ -/

section FreeUniformAbelianTukey

private noncomputable def uniformPseudometricToSeq {X : Type u} [UniformSpace X]
    (d : UniformPseudometric X) : ℕ → (uniformity X).RevInclusionPoset :=
  fun n ↦ Filter.RevInclusionPoset.ofMem {p : X × X | d.dist p.1 p.2 < 1 / ((n : ℝ) + 1)}
    (d.uniformContinuous _ (by positivity))

private lemma tukeyGe_uniformity_pow_uniformPseudometric (X : Type u) [UniformSpace X] :
    Order.TukeyGe (ℕ → (uniformity X).RevInclusionPoset) (UniformPseudometric X) := by
  classical
  rw [Order.tukeyGe_iff_exists_isTukeyMap]
  refine ⟨uniformPseudometricToSeq (X := X), fun B ⟨f, hf⟩ ↦ ?_⟩
  let ℱ : Set (UniformPseudometric X) := uniformPseudometricToSeq ⁻¹' B
  rcases ℱ.eq_empty_or_nonempty with hℱ_emp | hℱ_ne
  · exact ⟨⊥, by dsimp [ℱ] at hℱ_emp; rw [hℱ_emp]; simp⟩
  · have : Nonempty ℱ := hℱ_ne.to_subtype
    have hbdd : ∀ x y : X, BddAbove (Set.range fun d : ℱ ↦ d.1.dist x y) := fun x y ↦
      ⟨1, by rintro _ ⟨d, rfl⟩; exact d.1.le_one x y⟩
    let dSup : UniformPseudometric X :=
      { dist := fun x y ↦ ⨆ d : ℱ, d.1.dist x y
        nonneg := fun x y ↦
          le_ciSup_of_le (hbdd x y) (Classical.arbitrary ℱ) ((Classical.arbitrary ℱ).1.nonneg x y)
        self := fun x ↦ by simp [UniformPseudometric.self]
        symm := fun x y ↦ by simp only [UniformPseudometric.symm]
        triangle := fun x y z ↦ ciSup_le fun d ↦
          (d.1.triangle x y z).trans
            (add_le_add (le_ciSup (hbdd x y) d) (le_ciSup (hbdd y z) d))
        le_one := fun x y ↦ ciSup_le fun d ↦ d.1.le_one x y
        uniformContinuous := fun ε hε ↦ by
          rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
          refine Filter.mem_of_superset (f n).elem.2 fun p hp ↦ ?_
          have hle : (⨆ d : ℱ, d.1.dist p.1 p.2) ≤ 1 / ((n : ℝ) + 1) := by
            refine ciSup_le fun d ↦ ?_
            have hd_le : uniformPseudometricToSeq d.1 ≤ f := hf d.2
            exact le_of_lt (hd_le n hp)
          exact hle.trans_lt hn }
    exact ⟨dSup, fun d hd x y ↦ le_ciSup (hbdd x y) ⟨d, hd⟩⟩

private def graevRepCosts {X : Type u} [UniformSpace X] (d : UniformPseudometric X)
    (w : FreeUniformAbelianTopologicalGroup X) : Set ℝ :=
  {r : ℝ | ∃ (k : ℕ) (a b : Fin k → X),
    w = ∑ i : Fin k,
      (FreeUniformAbelianTopologicalGroup.of (a i) - FreeUniformAbelianTopologicalGroup.of (b i)) ∧
    r = ∑ i : Fin k, d.dist (a i) (b i)}

private noncomputable def graevNorm {X : Type u} [UniformSpace X] (d : UniformPseudometric X)
    (w : FreeUniformAbelianTopologicalGroup X) : ℝ := by
  classical
  exact if (graevRepCosts d w).Nonempty then min 1 (sInf (graevRepCosts d w)) else 1

private lemma graevRepCosts_bddBelow {X : Type u} [UniformSpace X] (d : UniformPseudometric X)
    (w : FreeUniformAbelianTopologicalGroup X) : BddBelow (graevRepCosts d w) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨k, a, b, -, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ d.nonneg (a i) (b i)

private lemma graevRepCosts_sInf_nonneg {X : Type u} [UniformSpace X] (d : UniformPseudometric X)
    (w : FreeUniformAbelianTopologicalGroup X) : 0 ≤ sInf (graevRepCosts d w) := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨k, a, b, -, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ d.nonneg (a i) (b i)

private lemma graevNorm_nonneg {X : Type u} [UniformSpace X] (d : UniformPseudometric X)
    (w : FreeUniformAbelianTopologicalGroup X) : 0 ≤ graevNorm d w := by
  classical
  simp only [graevNorm]
  split_ifs
  · exact le_min zero_le_one (graevRepCosts_sInf_nonneg d w)
  · exact zero_le_one

private lemma graevNorm_le_one {X : Type u} [UniformSpace X] (d : UniformPseudometric X)
    (w : FreeUniformAbelianTopologicalGroup X) : graevNorm d w ≤ 1 := by
  classical
  simp only [graevNorm]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

private lemma graevNorm_zero {X : Type u} [UniformSpace X] (d : UniformPseudometric X) :
    graevNorm d 0 = 0 := by
  classical
  have h0 : (0 : ℝ) ∈ graevRepCosts d 0 := ⟨0, Fin.elim0, Fin.elim0, by simp, by simp⟩
  have hne : (graevRepCosts d 0).Nonempty := ⟨0, h0⟩
  have hle : sInf (graevRepCosts d 0) ≤ 0 := csInf_le (graevRepCosts_bddBelow d 0) h0
  have hge : 0 ≤ sInf (graevRepCosts d 0) := graevRepCosts_sInf_nonneg d 0
  simp [graevNorm, hne, le_antisymm hle hge]

private lemma graevRepCosts_neg {X : Type u} [UniformSpace X] (d : UniformPseudometric X)
    (w : FreeUniformAbelianTopologicalGroup X) :
    graevRepCosts d (-w) = graevRepCosts d w := by
  ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨k, a, b, hw, hr⟩
    refine ⟨k, b, a, ?_, ?_⟩
    · rw [← neg_neg w, hw, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by abel
    · rw [hr]
      exact Finset.sum_congr rfl fun i _ ↦ d.symm (a i) (b i)
  · rintro ⟨k, a, b, hw, hr⟩
    refine ⟨k, b, a, ?_, ?_⟩
    · rw [hw, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by abel
    · rw [hr]
      exact Finset.sum_congr rfl fun i _ ↦ d.symm (a i) (b i)

private lemma graevNorm_neg {X : Type u} [UniformSpace X] (d : UniformPseudometric X)
    (w : FreeUniformAbelianTopologicalGroup X) : graevNorm d (-w) = graevNorm d w := by
  classical
  simp only [graevNorm, graevRepCosts_neg]

private lemma graevNorm_add {X : Type u} [UniformSpace X] (d : UniformPseudometric X)
    (w₁ w₂ : FreeUniformAbelianTopologicalGroup X) :
    graevNorm d (w₁ + w₂) ≤ graevNorm d w₁ + graevNorm d w₂ := by
  classical
  by_cases h₁ : (graevRepCosts d w₁).Nonempty
  · by_cases h₂ : (graevRepCosts d w₂).Nonempty
    · have hadd_mem : ∀ r₁ ∈ graevRepCosts d w₁, ∀ r₂ ∈ graevRepCosts d w₂,
          r₁ + r₂ ∈ graevRepCosts d (w₁ + w₂) := by
        rintro r₁ ⟨k₁, a₁, b₁, hw₁, rfl⟩ r₂ ⟨k₂, a₂, b₂, hw₂, rfl⟩
        refine ⟨k₁ + k₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_, ?_⟩
        · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right, hw₁, hw₂]
        · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
      rcases h₁ with ⟨r₁₀, hr₁₀⟩
      rcases h₂ with ⟨r₂₀, hr₂₀⟩
      have hne₁ : (graevRepCosts d w₁).Nonempty := ⟨r₁₀, hr₁₀⟩
      have hne₂ : (graevRepCosts d w₂).Nonempty := ⟨r₂₀, hr₂₀⟩
      have hne₁₂ : (graevRepCosts d (w₁ + w₂)).Nonempty := ⟨r₁₀ + r₂₀, hadd_mem r₁₀ hr₁₀ r₂₀ hr₂₀⟩
      have hinf_le : sInf (graevRepCosts d (w₁ + w₂)) ≤
          sInf (graevRepCosts d w₁) + sInf (graevRepCosts d w₂) := by
        have hstep1 : ∀ r₁ ∈ graevRepCosts d w₁,
            sInf (graevRepCosts d (w₁ + w₂)) - r₁ ≤ sInf (graevRepCosts d w₂) := by
          intro r₁ hr₁
          refine le_csInf hne₂ fun r₂ hr₂ ↦ ?_
          linarith [csInf_le (graevRepCosts_bddBelow d (w₁ + w₂)) (hadd_mem r₁ hr₁ r₂ hr₂)]
        have hstep2 : sInf (graevRepCosts d (w₁ + w₂)) - sInf (graevRepCosts d w₂) ≤
            sInf (graevRepCosts d w₁) := by
          refine le_csInf hne₁ fun r₁ hr₁ ↦ ?_
          linarith [hstep1 r₁ hr₁]
        linarith
      simp only [graevNorm, hne₁, hne₂, hne₁₂, ↓reduceIte]
      by_cases hm₁ : (1 : ℝ) ≤ sInf (graevRepCosts d w₁)
      · rw [min_eq_left hm₁]
        have hn₂ : 0 ≤ min 1 (sInf (graevRepCosts d w₂)) :=
          le_min zero_le_one (graevRepCosts_sInf_nonneg d w₂)
        linarith [min_le_left (1 : ℝ) (sInf (graevRepCosts d (w₁ + w₂)))]
      · by_cases hm₂ : (1 : ℝ) ≤ sInf (graevRepCosts d w₂)
        · rw [min_eq_left hm₂]
          have hn₁ : 0 ≤ min 1 (sInf (graevRepCosts d w₁)) :=
            le_min zero_le_one (graevRepCosts_sInf_nonneg d w₁)
          linarith [min_le_left (1 : ℝ) (sInf (graevRepCosts d (w₁ + w₂)))]
        · push Not at hm₁ hm₂
          rw [min_eq_right hm₁.le, min_eq_right hm₂.le]
          exact (min_le_right _ _).trans hinf_le
    · have h2eq : graevNorm d w₂ = 1 := by simp [graevNorm, h₂]
      linarith [graevNorm_le_one d (w₁ + w₂), graevNorm_nonneg d w₁]
  · have h1eq : graevNorm d w₁ = 1 := by simp [graevNorm, h₁]
    linarith [graevNorm_le_one d (w₁ + w₂), graevNorm_nonneg d w₂]

private lemma graevNorm_of_sub_of_le {X : Type u} [UniformSpace X] (d : UniformPseudometric X)
    (x y : X) :
    graevNorm d
      (FreeUniformAbelianTopologicalGroup.of x - FreeUniformAbelianTopologicalGroup.of y) ≤
      d.dist x y := by
  classical
  let w := FreeUniformAbelianTopologicalGroup.of x - FreeUniformAbelianTopologicalGroup.of y
  have hmem : d.dist x y ∈ graevRepCosts d w := ⟨1, fun _ ↦ x, fun _ ↦ y, by simp [w], by simp⟩
  have hne : (graevRepCosts d w).Nonempty := ⟨_, hmem⟩
  change graevNorm d w ≤ d.dist x y
  simp only [graevNorm, hne, ↓reduceIte]
  exact (min_le_right _ _).trans (csInf_le (graevRepCosts_bddBelow d w) hmem)

private lemma graevNorm_mono {X : Type u} [UniformSpace X] {d₁ d₂ : UniformPseudometric X}
    (hle : d₁ ≤ d₂) (w : FreeUniformAbelianTopologicalGroup X) :
    graevNorm d₁ w ≤ graevNorm d₂ w := by
  classical
  by_cases h₂ : (graevRepCosts d₂ w).Nonempty
  · rcases h₂ with ⟨r₂₀, k₀, a₀, b₀, hw₀, rfl⟩
    have hne₂ : (graevRepCosts d₂ w).Nonempty := ⟨_, k₀, a₀, b₀, hw₀, rfl⟩
    have hne₁ : (graevRepCosts d₁ w).Nonempty :=
      ⟨∑ i : Fin k₀, d₁.dist (a₀ i) (b₀ i), k₀, a₀, b₀, hw₀, rfl⟩
    simp only [graevNorm, hne₁, hne₂, ↓reduceIte]
    refine min_le_min le_rfl (le_csInf hne₂ ?_)
    rintro _ ⟨k, a, b, hw, rfl⟩
    have hmem₁ : (∑ i : Fin k, d₁.dist (a i) (b i)) ∈ graevRepCosts d₁ w := ⟨k, a, b, hw, rfl⟩
    exact (csInf_le (graevRepCosts_bddBelow d₁ w) hmem₁).trans
      (Finset.sum_le_sum fun i _ ↦ hle (a i) (b i))
  · have h2eq : graevNorm d₂ w = 1 := by simp [graevNorm, h₂]
    exact h2eq ▸ graevNorm_le_one d₁ w

private lemma smul_dist_le_graevNorm {X : Type u} [UniformSpace X] (d : UniformPseudometric X)
    (m : ℕ) (x y : X)
    (hlt : graevNorm d
      (m • (FreeUniformAbelianTopologicalGroup.of x -
        FreeUniformAbelianTopologicalGroup.of y)) < 1) :
    (m : ℝ) * d.dist x y ≤
      graevNorm d
        (m • (FreeUniformAbelianTopologicalGroup.of x -
          FreeUniformAbelianTopologicalGroup.of y)) := by
  classical
  let w : FreeUniformAbelianTopologicalGroup X :=
    m • (FreeUniformAbelianTopologicalGroup.of x - FreeUniformAbelianTopologicalGroup.of y)
  change (m : ℝ) * d.dist x y ≤ graevNorm d w
  have hne : (graevRepCosts d w).Nonempty := by
    by_contra hempty
    have heq : graevNorm d w = 1 := by simp [graevNorm, hempty]
    linarith
  have hlt' : graevNorm d w < 1 := hlt
  have hinf_lt : sInf (graevRepCosts d w) < 1 := by
    simp only [graevNorm, hne, ↓reduceIte, min_lt_iff] at hlt'
    exact hlt'.resolve_left (lt_irrefl 1)
  have hnorm_eq : graevNorm d w = sInf (graevRepCosts d w) := by
    simp [graevNorm, hne, min_eq_right hinf_lt.le]
  rw [hnorm_eq]
  refine le_csInf hne ?_
  rintro _ ⟨k, a, b, hw, rfl⟩
  let φ : FreeUniformAbelianTopologicalGroup X →+ ℝ :=
    (FreeAbelianGroup.lift (fun z : X ↦ d.dist x z)).comp
      FreeUniformAbelianTopologicalGroup.toFreeAbelianGroup.toAddMonoidHom
  have hφ_of : ∀ z : X, φ (FreeUniformAbelianTopologicalGroup.of z) = d.dist x z := fun z ↦
    FreeAbelianGroup.lift_apply_of (fun z : X ↦ d.dist x z) z
  have hφ_w : φ w = -((m : ℝ) * d.dist x y) := by
    simp [w, map_nsmul, map_sub, hφ_of, d.self, nsmul_eq_mul]
  have hφ_sum : φ w = ∑ i : Fin k, (d.dist x (a i) - d.dist x (b i)) := by
    rw [hw, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [map_sub, hφ_of]
  have hle_sum : (m : ℝ) * d.dist x y ≤ ∑ i : Fin k, d.dist (a i) (b i) := by
    have heq : (m : ℝ) * d.dist x y = ∑ i : Fin k, (d.dist x (b i) - d.dist x (a i)) := by
      have : -((m : ℝ) * d.dist x y) = ∑ i : Fin k, (d.dist x (a i) - d.dist x (b i)) :=
        hφ_w.symm.trans hφ_sum
      calc (m : ℝ) * d.dist x y = -(-((m : ℝ) * d.dist x y)) := by ring
        _ = -∑ i : Fin k, (d.dist x (a i) - d.dist x (b i)) := by rw [this]
        _ = ∑ i : Fin k, (d.dist x (b i) - d.dist x (a i)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    linarith [d.triangle x (a i) (b i), d.symm (a i) (b i)]
  exact hle_sum

@[instance_reducible]
private noncomputable def graevPseudoMetric {X : Type u} [UniformSpace X]
    (d : UniformPseudometric X) : PseudoMetricSpace (FreeUniformAbelianTopologicalGroup X) where
  dist u v := graevNorm d (u - v)
  dist_self u := by simp [graevNorm_zero]
  dist_comm u v := by rw [← neg_sub, graevNorm_neg]
  dist_triangle u v w := by
    calc graevNorm d (u - w) = graevNorm d ((u - v) + (v - w)) := by rw [sub_add_sub_cancel]
      _ ≤ graevNorm d (u - v) + graevNorm d (v - w) := graevNorm_add d _ _

private def graevBall {X : Type u} [UniformSpace X] (d : UniformPseudometric X) :
    Set (FreeUniformAbelianTopologicalGroup X) :=
  {w | graevNorm d w < 1 / 2}

private lemma graevBall_mem_nhds_zero {X : Type u} [UniformSpace X]
    (d : UniformPseudometric X) :
    graevBall d ∈ nhds (0 : FreeUniformAbelianTopologicalGroup X) := by
  let A := FreeUniformAbelianTopologicalGroup X
  let m : PseudoMetricSpace A := graevPseudoMetric d
  let τ : TopologicalSpace A := m.toUniformSpace.toTopologicalSpace
  have hadd : @Continuous (A × A) A (@instTopologicalSpaceProd A A τ τ) τ
      (fun p : A × A ↦ p.1 + p.2) := by
    rw [@continuous_iff_continuousAt (A × A) A (@instTopologicalSpaceProd A A τ τ) τ]
    rintro ⟨u₀, v₀⟩
    rw [@Metric.continuousAt_iff (A × A) A (@Prod.pseudoMetricSpaceMax A A m m) m]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun {p} hp ↦ ?_⟩
    have hp1 : graevNorm d (p.1 - u₀) < ε / 2 := (le_max_left _ _).trans_lt hp
    have hp2 : graevNorm d (p.2 - v₀) < ε / 2 := (le_max_right _ _).trans_lt hp
    change graevNorm d ((p.1 + p.2) - (u₀ + v₀)) < ε
    have heq : (p.1 + p.2) - (u₀ + v₀) = (p.1 - u₀) + (p.2 - v₀) := by abel
    rw [heq]
    linarith [graevNorm_add d (p.1 - u₀) (p.2 - v₀)]
  have hneg : @Continuous A A τ τ (fun u : A ↦ -u) := by
    rw [@continuous_iff_continuousAt A A τ τ]
    intro u₀
    rw [@Metric.continuousAt_iff A A m m]
    intro ε hε
    refine ⟨ε, hε, fun {u} hu ↦ ?_⟩
    change graevNorm d (-u - -u₀) < ε
    rw [show -u - -u₀ = -(u - u₀) by abel, graevNorm_neg]
    exact hu
  have htA : @IsTopologicalAddGroup A τ _ :=
    { continuous_add := hadd, continuous_neg := hneg }
  have hof : @UniformContinuous X A ‹UniformSpace X›
      (@IsTopologicalAddGroup.twoSidedUniformSpace A _ τ htA)
      FreeUniformAbelianTopologicalGroup.of := by
    refine Filter.tendsto_def.mpr fun s hs ↦ ?_
    rcases (@IsTopologicalAddGroup.mem_uniformity_twoSided_iff A _ τ htA s).mp hs with
      ⟨U, hU, hUs⟩
    rcases (@Metric.mem_nhds_iff A m 0 U).mp hU with ⟨ε, hε, hball⟩
    refine Filter.mem_of_superset (d.uniformContinuous ε hε) ?_
    rintro ⟨x, y⟩ hxy
    apply hUs
    have hmemU : FreeUniformAbelianTopologicalGroup.of y -
        FreeUniformAbelianTopologicalGroup.of x ∈ U := by
      apply hball
      change graevNorm d ((FreeUniformAbelianTopologicalGroup.of y -
        FreeUniformAbelianTopologicalGroup.of x) - 0) < ε
      rw [sub_zero]
      exact (graevNorm_of_sub_of_le d y x).trans_lt ((d.symm x y) ▸ hxy)
    refine ⟨?_, ?_⟩
    · simpa [sub_eq_neg_add] using hmemU
    · simpa [sub_eq_add_neg] using hmemU
  have hle_top : FreeUniformAbelianTopologicalGroup.instTopologicalSpace ≤ τ :=
    FreeUniformAbelianTopologicalGroup.topologicalSpace_le τ htA hof
  have hball_τ : graevBall d ∈ @nhds A τ 0 := by
    refine (@Metric.mem_nhds_iff A m 0 (graevBall d)).mpr ⟨1 / 2, by norm_num, ?_⟩
    intro w hw
    change graevNorm d (w - 0) < 1 / 2 at hw
    rw [sub_zero] at hw
    exact hw
  exact nhds_mono hle_top hball_τ

private lemma exists_symm_three_shrinking_nhds_zero {G : Type u} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {V : Set G} (hV : V ∈ nhds (0 : G)) :
    ∃ W : ℕ → Set G,
      W 0 ⊆ V ∧ (∀ n, W n ∈ nhds (0 : G)) ∧ (∀ n, -W n = W n) ∧
        (∀ n, W (n + 1) + W (n + 1) + W (n + 1) ⊆ W n) := by
  have hstep : ∀ U : Set G, U ∈ nhds (0 : G) →
      ∃ U' : Set G, U' ∈ nhds (0 : G) ∧ -U' = U' ∧ U' + U' + U' ⊆ U := by
    intro U hU
    have hcont : ContinuousAt (fun p : (G × G) × G ↦ p.1.1 + p.1.2 + p.2) ((0, 0), 0) :=
      ((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst) |>.add
        continuous_snd).continuousAt
    have hpre : (fun p : (G × G) × G ↦ p.1.1 + p.1.2 + p.2) ⁻¹' U ∈
        nhds (((0 : G), (0 : G)), (0 : G)) :=
      hcont (by simpa using hU)
    rw [nhds_prod_eq, nhds_prod_eq, Filter.mem_prod_iff] at hpre
    rcases hpre with ⟨A₁₂, hA₁₂, A₃, hA₃, hsub⟩
    rw [Filter.mem_prod_iff] at hA₁₂
    rcases hA₁₂ with ⟨A₁, hA₁, A₂, hA₂, hsub₁₂⟩
    let B : Set G := A₁ ∩ A₂ ∩ A₃
    have hB : B ∈ nhds (0 : G) := Filter.inter_mem (Filter.inter_mem hA₁ hA₂) hA₃
    let U' : Set G := B ∩ -B
    refine ⟨U', Filter.inter_mem hB (neg_mem_nhds_zero G hB), ?_, ?_⟩
    · ext x; simp [U', and_comm]
    · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
      exact hsub (Set.mk_mem_prod (hsub₁₂ (Set.mk_mem_prod hx.1.1.1 hy.1.1.2)) hz.1.2)
  let W0 : Set G := V ∩ -V
  have hW0_mem : W0 ∈ nhds (0 : G) := Filter.inter_mem hV (neg_mem_nhds_zero G hV)
  have hW0_symm : -W0 = W0 := by ext x; simp [W0, and_comm]
  let recSeq : ℕ → {U : Set G // U ∈ nhds (0 : G) ∧ -U = U} :=
    Nat.rec ⟨W0, hW0_mem, hW0_symm⟩ fun _ prev ↦
      let h := hstep prev.1 prev.2.1
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  refine ⟨fun n ↦ (recSeq n).1, Set.inter_subset_left, fun n ↦ (recSeq n).2.1,
    fun n ↦ (recSeq n).2.2, fun n ↦ (hstep (recSeq n).1 (recSeq n).2.1).choose_spec.2.2⟩

private lemma addGroupDyadicPreNNDist_four_point {G : Type u} [AddCommGroup G]
    {W : ℕ → Set G} (hthree : ∀ n, W (n + 1) + W (n + 1) + W (n + 1) ⊆ W n)
    (u₁ u₂ u₃ u₄ : G) :
    let d : G → G → ℝ≥0 := fun u v ↦
      by classical exact if h : ∃ n, v - u ∉ W n then (1 / 2 : ℝ≥0) ^ Nat.find h else 0
    d u₁ u₄ ≤ 2 * max (d u₁ u₂) (max (d u₂ u₃) (d u₃ u₄)) := by
  classical
  intro d
  by_cases H : ∃ n, u₄ - u₁ ∉ W n
  · have hd14 : d u₁ u₄ = (1 / 2 : ℝ≥0) ^ Nat.find H := dite_eq_left H
    rw [hd14]
    have hnot : (1 / 2 : ℝ≥0) ^ (Nat.find H + 1) ≤
        max (d u₁ u₂) (max (d u₂ u₃) (d u₃ u₄)) := by
      by_contra! hlt
      simp only [max_lt_iff] at hlt
      have hmem : ∀ x y : G, d x y < (1 / 2 : ℝ≥0) ^ (Nat.find H + 1) →
          y - x ∈ W (Nat.find H + 1) := by
        intro x y hxy
        by_contra hnout
        have hex : ∃ n, y - x ∉ W n := ⟨Nat.find H + 1, hnout⟩
        have hfind : Nat.find hex ≤ Nat.find H + 1 := Nat.find_le hnout
        have hpow : (1 / 2 : ℝ≥0) ^ (Nat.find H + 1) ≤ (1 / 2 : ℝ≥0) ^ Nat.find hex :=
          pow_le_pow_of_le_one (zero_le : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num) hfind
        have hdeq : d x y = (1 / 2 : ℝ≥0) ^ Nat.find hex := dite_eq_left hex
        exact (hpow.trans_eq hdeq.symm).not_gt hxy
      have h12 := hmem u₁ u₂ hlt.1
      have h23 := hmem u₂ u₃ hlt.2.1
      have h34 := hmem u₃ u₄ hlt.2.2
      have hsum_eq : u₄ - u₁ = (u₂ - u₁) + (u₃ - u₂) + (u₄ - u₃) := by abel
      have hmemW := hthree (Nat.find H) (Set.add_mem_add (Set.add_mem_add h12 h23) h34)
      rw [← hsum_eq] at hmemW
      exact Nat.find_spec H hmemW
    calc (1 / 2 : ℝ≥0) ^ Nat.find H
        = 2 * ((1 / 2 : ℝ≥0) ^ (Nat.find H + 1)) := by rw [pow_succ']; ring
      _ ≤ 2 * max (d u₁ u₂) (max (d u₂ u₃) (d u₃ u₄)) :=
          mul_le_mul_of_nonneg_left hnot (zero_le : (0 : ℝ≥0) ≤ 2)
  · have hd14 : d u₁ u₄ = 0 := dite_eq_right H
    rw [hd14]
    exact zero_le

private lemma tukeyGe_uniformPseudometric_nhds_zero (X : Type u) [UniformSpace X] :
    Order.TukeyGe (UniformPseudometric X)
      (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset := by
  classical
  rw [Filter.tukeyGe_revInclusionPoset_iff_exists_monotone]
  refine ⟨fun d ↦ Filter.RevInclusionPoset.ofMem (graevBall d) (graevBall_mem_nhds_zero d),
    fun d₁ d₂ hle w hw ↦ (graevNorm_mono hle w).trans_lt hw, fun A ↦ ?_⟩
  rcases exists_symm_three_shrinking_nhds_zero A.elem.2 with ⟨W, hW0, hW_mem, hW_symm, hW_three⟩
  have hW_zero : ∀ n, (0 : FreeUniformAbelianTopologicalGroup X) ∈ W n :=
    fun n ↦ mem_of_mem_nhds (hW_mem n)
  have hW_anti : Antitone W := antitone_nat_of_succ_le fun n w hw ↦ by
    have hmem : w + 0 + 0 ∈ W (n + 1) + W (n + 1) + W (n + 1) :=
      Set.add_mem_add (Set.add_mem_add hw (hW_zero (n + 1))) (hW_zero (n + 1))
    simpa using hW_three n hmem
  let ρ : FreeUniformAbelianTopologicalGroup X → FreeUniformAbelianTopologicalGroup X → ℝ≥0 :=
    fun u v ↦ if h : ∃ n, v - u ∉ W n then (1 / 2 : ℝ≥0) ^ Nat.find h else 0
  have hρ_self : ∀ u, ρ u u = 0 := fun u ↦ by simp [ρ, hW_zero]
  have hρ_comm : ∀ u v, ρ u v = ρ v u := fun u v ↦ by
    have hiff : ∀ n, v - u ∈ W n ↔ u - v ∈ W n := fun n ↦ by
      nth_rw 1 [← hW_symm n]
      simp [Set.mem_neg]
    simp only [ρ, hiff]
  have hρ_add : ∀ u v g, ρ (u + g) (v + g) = ρ u v := fun u v g ↦ by
    simp only [ρ, add_sub_add_right_eq_sub]
  let mA : PseudoMetricSpace (FreeUniformAbelianTopologicalGroup X) :=
    PseudoMetricSpace.ofPreNNDist ρ hρ_self hρ_comm
  have hmA_add : ∀ u v g, @dist _ mA.toDist (u + g) (v + g) = @dist _ mA.toDist u v := by
    intro u v g
    simp only [mA, PseudoMetricSpace.dist_ofPreNNDist, NNReal.coe_inj]
    have hsurj : Function.Surjective
        (List.map (· + g) : List (FreeUniformAbelianTopologicalGroup X) →
          List (FreeUniformAbelianTopologicalGroup X)) :=
      fun l ↦ ⟨l.map (· + -g), by simp [List.map_map]⟩
    refine (hsurj.iInf_congr _ fun l ↦ ?_).symm
    have hcons : (u + g) :: l.map (· + g) = (u :: l).map (· + g) := rfl
    have happ : l.map (· + g) ++ [v + g] = (l ++ [v]).map (· + g) := by simp
    rw [hcons, happ, List.zipWith_map]
    simp only [hρ_add]
  let d : UniformPseudometric X :=
    { dist := fun x y ↦ @dist _ mA.toDist
        (FreeUniformAbelianTopologicalGroup.of x) (FreeUniformAbelianTopologicalGroup.of y)
      nonneg := fun _ _ ↦ @dist_nonneg _ mA _ _
      self := fun _ ↦ mA.dist_self _
      symm := fun _ _ ↦ mA.dist_comm _ _
      triangle := fun _ _ _ ↦ mA.dist_triangle _ _ _
      le_one := fun x y ↦ by
        refine (PseudoMetricSpace.dist_ofPreNNDist_le ρ hρ_self hρ_comm _ _).trans ?_
        dsimp only [ρ]
        split_ifs
        · exact_mod_cast pow_le_one₀ (zero_le : (0 : ℝ≥0) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        · exact zero_le_one
      uniformContinuous := fun ε hε ↦ by
        rcases exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1) with ⟨n, hn⟩
        have huc := (IsTopologicalAddGroup.mem_uniformity_twoSided_iff
          (G := FreeUniformAbelianTopologicalGroup X)).mpr ⟨W n, hW_mem n, Set.Subset.rfl⟩
        refine Filter.mem_of_superset
          (FreeUniformAbelianTopologicalGroup.uniformContinuous_of huc) ?_
        rintro ⟨x, y⟩ ⟨hxy, -⟩
        have hsubW : FreeUniformAbelianTopologicalGroup.of y -
            FreeUniformAbelianTopologicalGroup.of x ∈ W n := by
          simpa [sub_eq_neg_add] using hxy
        have hleρ : (@dist _ mA.toDist (FreeUniformAbelianTopologicalGroup.of x)
            (FreeUniformAbelianTopologicalGroup.of y)) ≤
            ρ (FreeUniformAbelianTopologicalGroup.of x) (FreeUniformAbelianTopologicalGroup.of y) :=
          PseudoMetricSpace.dist_ofPreNNDist_le ρ hρ_self hρ_comm _ _
        refine hleρ.trans_lt ?_
        dsimp only [ρ]
        split_ifs with hex
        · have hlt_find : n < Nat.find hex := by
            by_contra! hle
            exact Nat.find_spec hex (hW_anti hle hsubW)
          have hpow : (1 / 2 : ℝ) ^ Nat.find hex ≤ (1 / 2 : ℝ) ^ n :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt_find.le
          exact_mod_cast hpow.trans_lt hn
        · exact hε }
  refine ⟨Filter.RevInclusionPoset.ofMem (graevBall d) (graevBall_mem_nhds_zero d),
    Set.mem_range_self d, ?_⟩
  intro w hw
  have hlt : graevNorm d w < 1 / 2 := hw
  have hne : (graevRepCosts d w).Nonempty := by
    by_contra hempty
    have heq : graevNorm d w = 1 := by simp [graevNorm, hempty]
    linarith
  have hinf_lt : sInf (graevRepCosts d w) < 1 / 2 := by
    simp only [graevNorm, hne, ↓reduceIte, min_lt_iff] at hlt
    exact hlt.resolve_left (by norm_num)
  rcases (csInf_lt_iff (graevRepCosts_bddBelow d w) hne).mp hinf_lt with
    ⟨r, ⟨k, a, b, hw_eq, rfl⟩, hr⟩
  have hdist_le : @dist _ mA.toDist w 0 ≤ ∑ i : Fin k, d.dist (a i) (b i) := by
    rw [hw_eq]
    clear hw_eq hr
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have htri := mA.dist_triangle
        ((∑ i : Fin k, (FreeUniformAbelianTopologicalGroup.of (a i.castSucc) -
          FreeUniformAbelianTopologicalGroup.of (b i.castSucc))) +
          (FreeUniformAbelianTopologicalGroup.of (a (Fin.last k)) -
            FreeUniformAbelianTopologicalGroup.of (b (Fin.last k))))
        (FreeUniformAbelianTopologicalGroup.of (a (Fin.last k)) -
          FreeUniformAbelianTopologicalGroup.of (b (Fin.last k))) 0
      have hshift : @dist _ mA.toDist
          ((∑ i : Fin k, (FreeUniformAbelianTopologicalGroup.of (a i.castSucc) -
            FreeUniformAbelianTopologicalGroup.of (b i.castSucc))) +
            (FreeUniformAbelianTopologicalGroup.of (a (Fin.last k)) -
              FreeUniformAbelianTopologicalGroup.of (b (Fin.last k))))
          (FreeUniformAbelianTopologicalGroup.of (a (Fin.last k)) -
            FreeUniformAbelianTopologicalGroup.of (b (Fin.last k))) =
          @dist _ mA.toDist
            (∑ i : Fin k, (FreeUniformAbelianTopologicalGroup.of (a i.castSucc) -
              FreeUniformAbelianTopologicalGroup.of (b i.castSucc))) 0 := by
        simpa using hmA_add
          (∑ i : Fin k, (FreeUniformAbelianTopologicalGroup.of (a i.castSucc) -
            FreeUniformAbelianTopologicalGroup.of (b i.castSucc))) 0
          (FreeUniformAbelianTopologicalGroup.of (a (Fin.last k)) -
            FreeUniformAbelianTopologicalGroup.of (b (Fin.last k)))
      have hlast : @dist _ mA.toDist
          (FreeUniformAbelianTopologicalGroup.of (a (Fin.last k)) -
            FreeUniformAbelianTopologicalGroup.of (b (Fin.last k))) 0 =
          d.dist (a (Fin.last k)) (b (Fin.last k)) := by
        rw [sub_eq_add_neg]
        simpa using hmA_add (FreeUniformAbelianTopologicalGroup.of (a (Fin.last k)))
          (FreeUniformAbelianTopologicalGroup.of (b (Fin.last k)))
          (-FreeUniformAbelianTopologicalGroup.of (b (Fin.last k)))
      linarith [ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)]
  have h2mul : (ρ 0 w : ℝ) ≤ 2 * @dist _ mA.toDist 0 w :=
    PseudoMetricSpace.le_two_mul_dist_ofPreNNDist ρ hρ_self hρ_comm
      (addGroupDyadicPreNNDist_four_point hW_three) 0 w
  have hρ_lt : (ρ 0 w : ℝ) < 1 := by
    rw [mA.dist_comm 0 w] at h2mul
    linarith
  apply hW0
  by_contra hw_not
  have hex : ∃ n, w - 0 ∉ W n := ⟨0, by simpa using hw_not⟩
  have hfind0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_le (by simpa using hw_not))
  have hρ_eq : ρ 0 w = 1 := by
    simp only [ρ, dite_eq_left hex, hfind0]
    norm_num
  rw [hρ_eq, NNReal.coe_one] at hρ_lt
  exact lt_irrefl 1 hρ_lt

private lemma entourage_four_point {X : Type u} {W : ℕ → Set (X × X)}
    (hthree : ∀ n, W (n + 1) ○ W (n + 1) ○ W (n + 1) ⊆ W n) (x₁ x₂ x₃ x₄ : X) :
    let d : X → X → ℝ≥0 := fun x y ↦
      by classical exact if h : ∃ n, (x, y) ∉ W n then (1 / 2 : ℝ≥0) ^ Nat.find h else 0
    d x₁ x₄ ≤ 2 * max (d x₁ x₂) (max (d x₂ x₃) (d x₃ x₄)) := by
  classical
  intro d
  by_cases H : ∃ n, (x₁, x₄) ∉ W n
  · have hd14 : d x₁ x₄ = (1 / 2 : ℝ≥0) ^ Nat.find H := dite_eq_left H
    rw [hd14]
    have hnot : (1 / 2 : ℝ≥0) ^ (Nat.find H + 1) ≤
        max (d x₁ x₂) (max (d x₂ x₃) (d x₃ x₄)) := by
      by_contra! hlt
      simp only [max_lt_iff] at hlt
      have hmem : ∀ x y : X, d x y < (1 / 2 : ℝ≥0) ^ (Nat.find H + 1) →
          (x, y) ∈ W (Nat.find H + 1) := by
        intro x y hxy
        by_contra hnout
        have hex : ∃ n, (x, y) ∉ W n := ⟨Nat.find H + 1, hnout⟩
        have hfind : Nat.find hex ≤ Nat.find H + 1 := Nat.find_le hnout
        have hpow : (1 / 2 : ℝ≥0) ^ (Nat.find H + 1) ≤ (1 / 2 : ℝ≥0) ^ Nat.find hex :=
          pow_le_pow_of_le_one (zero_le : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num) hfind
        have hdeq : d x y = (1 / 2 : ℝ≥0) ^ Nat.find hex := dite_eq_left hex
        exact (hpow.trans_eq hdeq.symm).not_gt hxy
      have h12 := hmem x₁ x₂ hlt.1
      have h23 := hmem x₂ x₃ hlt.2.1
      have h34 := hmem x₃ x₄ hlt.2.2
      exact Nat.find_spec H (hthree (Nat.find H) ⟨x₃, ⟨x₂, h12, h23⟩, h34⟩)
    calc (1 / 2 : ℝ≥0) ^ Nat.find H
        = 2 * ((1 / 2 : ℝ≥0) ^ (Nat.find H + 1)) := by rw [pow_succ']; ring
      _ ≤ 2 * max (d x₁ x₂) (max (d x₂ x₃) (d x₃ x₄)) :=
          mul_le_mul_of_nonneg_left hnot (zero_le : (0 : ℝ≥0) ≤ 2)
  · have hd14 : d x₁ x₄ = 0 := dite_eq_right H
    rw [hd14]
    exact zero_le

private lemma tukeyGe_nhds_zero_uniformity_pow (X : Type u) [UniformSpace X] :
    Order.TukeyGe (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset
      (ℕ → (uniformity X).RevInclusionPoset) := by
  classical
  let A := FreeUniformAbelianTopologicalGroup X
  let φ : (nhds (0 : A)).RevInclusionPoset → (ℕ → (uniformity X).RevInclusionPoset) := fun V n ↦
    let U : Set A := (fun a : A ↦ 2 ^ (n + 1) • a) ⁻¹' V.elem.1
    have hU : U ∈ nhds (0 : A) :=
      (continuous_nsmul (2 ^ (n + 1))).continuousAt.preimage_mem_nhds
        (by rw [nsmul_zero]; exact V.elem.2)
    Filter.RevInclusionPoset.ofMem
      {p : X × X | -FreeUniformAbelianTopologicalGroup.of p.1 +
        FreeUniformAbelianTopologicalGroup.of p.2 ∈ U ∧
        FreeUniformAbelianTopologicalGroup.of p.2 +
          -FreeUniformAbelianTopologicalGroup.of p.1 ∈ U}
      (FreeUniformAbelianTopologicalGroup.uniformContinuous_of
        ((IsTopologicalAddGroup.mem_uniformity_twoSided_iff (G := A)).mpr ⟨U, hU, Set.Subset.rfl⟩))
  rw [Order.tukeyGe_iff_exists_forall_exists_le]
  refine ⟨φ, fun f ↦ ?_⟩
  have hstepW : ∀ (n : ℕ) (Wprev : Set (X × X)), Wprev ∈ uniformity X →
      ∃ Wnext : Set (X × X), Wnext ∈ uniformity X ∧ SetRel.inv Wnext = Wnext ∧
        Wnext ⊆ (f (n + 1)).elem.1 ∧ Wnext ○ Wnext ○ Wnext ⊆ Wprev := by
    intro n Wprev hWprev
    rcases comp_mem_uniformity_sets hWprev with ⟨E₁, hE₁, hE₁_sub⟩
    rcases comp_mem_uniformity_sets hE₁ with ⟨E₂, hE₂, hE₂_sub⟩
    let E₃ := E₁ ∩ E₂ ∩ (f (n + 1)).elem.1
    have hE₃ : E₃ ∈ uniformity X :=
      Filter.inter_mem (Filter.inter_mem hE₁ hE₂) (f (n + 1)).elem.2
    let Wnext := SetRel.symmetrize E₃
    refine ⟨Wnext, symmetrize_mem_uniformity hE₃, ?_, ?_, ?_⟩
    · ext ⟨x, y⟩; exact and_comm
    · rintro ⟨x, y⟩ hxy
      exact hxy.1.2
    · rintro ⟨x, z⟩ ⟨w, ⟨y, hxy, hyw⟩, hwz⟩
      exact hE₁_sub ⟨w, hE₂_sub ⟨y, hxy.1.1.2, hyw.1.1.2⟩, hwz.1.1.1⟩
  let W0 := SetRel.symmetrize (f 0).elem.1
  have hW0_mem : W0 ∈ uniformity X := symmetrize_mem_uniformity (f 0).elem.2
  have hW0_symm : SetRel.inv W0 = W0 := by
    ext ⟨x, y⟩; exact and_comm
  have hW0_sub : W0 ⊆ (f 0).elem.1 := fun _ h ↦ h.1
  let recW : ∀ n : ℕ, {W : Set (X × X) // W ∈ uniformity X ∧ SetRel.inv W = W ∧ W ⊆ (f n).elem.1} :=
    fun n ↦ Nat.recOn n ⟨W0, hW0_mem, hW0_symm, hW0_sub⟩ fun k prev ↦
      let h := hstepW k prev.1 prev.2.1
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩
  let W : ℕ → Set (X × X) := fun n ↦ (recW n).1
  have hW_mem : ∀ n, W n ∈ uniformity X := fun n ↦ (recW n).2.1
  have hW_symm : ∀ n, SetRel.inv (W n) = W n := fun n ↦ (recW n).2.2.1
  have hW_sub_f : ∀ n, W n ⊆ (f n).elem.1 := fun n ↦ (recW n).2.2.2
  have hW_three : ∀ n, W (n + 1) ○ W (n + 1) ○ W (n + 1) ⊆ W n :=
    fun n ↦ (hstepW n (recW n).1 (recW n).2.1).choose_spec.2.2.2
  have hW_refl : ∀ n (x : X), (x, x) ∈ W n := fun n x ↦ refl_mem_uniformity (hW_mem n)
  have hW_anti : Antitone W := antitone_nat_of_succ_le fun n p hp ↦
    hW_three n ⟨p.2, ⟨p.2, hp, hW_refl (n + 1) p.2⟩, hW_refl (n + 1) p.2⟩
  let ρ : X → X → ℝ≥0 := fun x y ↦
    if h : ∃ n, (x, y) ∉ W n then (1 / 2 : ℝ≥0) ^ Nat.find h else 0
  have hρ_self : ∀ x, ρ x x = 0 := fun x ↦ by simp [ρ, hW_refl]
  have hρ_comm : ∀ x y, ρ x y = ρ y x := fun x y ↦ by
    have hiff : ∀ n, (x, y) ∈ W n ↔ (y, x) ∈ W n := fun n ↦ by
      nth_rw 1 [← hW_symm n]
      rfl
    simp only [ρ, hiff]
  let mX : PseudoMetricSpace X := PseudoMetricSpace.ofPreNNDist ρ hρ_self hρ_comm
  let d : UniformPseudometric X :=
    { dist := fun x y ↦ @dist _ mX.toDist x y
      nonneg := fun _ _ ↦ @dist_nonneg _ mX _ _
      self := fun _ ↦ mX.dist_self _
      symm := fun _ _ ↦ mX.dist_comm _ _
      triangle := fun _ _ _ ↦ mX.dist_triangle _ _ _
      le_one := fun x y ↦ by
        refine (PseudoMetricSpace.dist_ofPreNNDist_le ρ hρ_self hρ_comm x y).trans ?_
        dsimp only [ρ]
        split_ifs
        · exact_mod_cast pow_le_one₀ (zero_le : (0 : ℝ≥0) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        · exact zero_le_one
      uniformContinuous := fun ε hε ↦ by
        rcases exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1) with ⟨n, hn⟩
        refine Filter.mem_of_superset (hW_mem n) fun p hp ↦ ?_
        have hleρ : @dist _ mX.toDist p.1 p.2 ≤ ρ p.1 p.2 :=
          PseudoMetricSpace.dist_ofPreNNDist_le ρ hρ_self hρ_comm p.1 p.2
        refine hleρ.trans_lt ?_
        dsimp only [ρ]
        split_ifs with hex
        · have hlt_find : n < Nat.find hex := by
            by_contra! hle
            exact Nat.find_spec hex (hW_anti hle hp)
          have hpow : (1 / 2 : ℝ) ^ Nat.find hex ≤ (1 / 2 : ℝ) ^ n :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt_find.le
          exact_mod_cast hpow.trans_lt hn
        · exact hε }
  have hd_lt_mem_W : ∀ (n : ℕ) (x y : X), d.dist x y < (1 / 2 : ℝ) ^ (n + 1) → (x, y) ∈ W n := by
    intro n x y hxy
    have h2mul : (ρ x y : ℝ) ≤ 2 * d.dist x y :=
      PseudoMetricSpace.le_two_mul_dist_ofPreNNDist ρ hρ_self hρ_comm
        (entourage_four_point hW_three) x y
    have hρ_lt : (ρ x y : ℝ) < (1 / 2 : ℝ) ^ n := by
      have hpow : 2 * (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by rw [pow_succ']; ring
      linarith
    by_contra hnot
    have hex : ∃ m, (x, y) ∉ W m := ⟨n, hnot⟩
    have hfind : Nat.find hex ≤ n := Nat.find_le hnot
    have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ Nat.find hex :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hfind
    have hρ_eq : ρ x y = (1 / 2 : ℝ≥0) ^ Nat.find hex := dite_eq_left hex
    rw [hρ_eq, NNReal.coe_pow] at hρ_lt
    norm_num at hρ_lt
    linarith
  refine ⟨Filter.RevInclusionPoset.ofMem (graevBall d) (graevBall_mem_nhds_zero d),
    fun V hV n p hp ↦ ?_⟩
  rcases p with ⟨x, y⟩
  have hsmul_V : (2 ^ (n + 1)) • (FreeUniformAbelianTopologicalGroup.of y -
      FreeUniformAbelianTopologicalGroup.of x) ∈ V.elem.1 := by
    have hp1 : -FreeUniformAbelianTopologicalGroup.of x +
        FreeUniformAbelianTopologicalGroup.of y ∈
          (fun a : A ↦ 2 ^ (n + 1) • a) ⁻¹' V.elem.1 := hp.1
    simpa [sub_eq_neg_add] using hp1
  have hsmul_ball : graevNorm d ((2 ^ (n + 1)) • (FreeUniformAbelianTopologicalGroup.of y -
      FreeUniformAbelianTopologicalGroup.of x)) < 1 / 2 := hV hsmul_V
  have hmul_le : ((2 ^ (n + 1) : ℕ) : ℝ) * d.dist y x ≤
      graevNorm d ((2 ^ (n + 1)) • (FreeUniformAbelianTopologicalGroup.of y -
        FreeUniformAbelianTopologicalGroup.of x)) :=
    smul_dist_le_graevNorm d (2 ^ (n + 1)) y x (hsmul_ball.trans (by norm_num))
  have hd_lt : d.dist x y < (1 / 2 : ℝ) ^ (n + 1) := by
    rw [d.symm x y]
    have hpos : (0 : ℝ) < ((2 ^ (n + 1) : ℕ) : ℝ) := by positivity
    have h1 : ((2 ^ (n + 1) : ℕ) : ℝ) * d.dist y x < 1 / 2 := hmul_le.trans_lt hsmul_ball
    have h2 : d.dist y x < (1 / 2) / ((2 ^ (n + 1) : ℕ) : ℝ) := (lt_div_iff₀' hpos).mpr h1
    have h3 : (1 / 2) / ((2 ^ (n + 1) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      push_cast
      rw [div_eq_mul_inv, one_div, ← inv_pow]
      have hpow_le : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
      have hpow_eq : (1 / 2 : ℝ) ^ (n + 2) = 2⁻¹ * (2⁻¹) ^ (n + 1) := by
        rw [one_div, pow_succ']
      linarith
    exact h2.trans_le h3
  exact hW_sub_f n (hd_lt_mem_W n x y hd_lt)

/-- Gartside–Nickolas–Tkachenko Tukey equivalence: for every uniform space `(X, 𝒰)`,
$\mathcal{N}_0(A(X, \mathcal{U})) =_T (\mathcal{U}^\omega, \le) =_T \mathcal{P}(X, \mathcal{U})$. -/
theorem freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow (X : Type u) [UniformSpace X] :
    Order.TukeyEquiv (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset
      (ℕ → (uniformity X).RevInclusionPoset) ∧
    Order.TukeyEquiv (ℕ → (uniformity X).RevInclusionPoset) (UniformPseudometric X) := by
  have hab : Order.TukeyGe (ℕ → (uniformity X).RevInclusionPoset) (UniformPseudometric X) :=
    tukeyGe_uniformity_pow_uniformPseudometric X
  have hbc : Order.TukeyGe (UniformPseudometric X)
      (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset :=
    tukeyGe_uniformPseudometric_nhds_zero X
  have hca : Order.TukeyGe (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset
      (ℕ → (uniformity X).RevInclusionPoset) :=
    tukeyGe_nhds_zero_uniformity_pow X
  exact ⟨⟨hca, hab.trans hbc⟩, ⟨hab, hbc.trans hca⟩⟩

/-- Standalone Tukey equivalence $\mathcal{N}_0(A(X, \mathcal{U})) =_T \mathcal{P}(X, \mathcal{U})$
between the neighborhood filter at `0` in $A(X, \mathcal{U})$ and bounded uniformly continuous
pseudometrics on `(X, 𝒰)`. -/
theorem freeUniformAbelian_nhds_zero_tukeyEquiv_uniformPseudometric (X : Type u) [UniformSpace X] :
    Order.TukeyEquiv (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset
      (UniformPseudometric X) :=
  (freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow X).1.trans
    (freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow X).2

/-- Exact formulas for the fineness index of the neighborhood filter at `0` in $A(X, \mathcal{U})$:
- $\mathfrak{fi}(\mathcal{N}_0(A(X, \mathcal{U}))) = 1$ if $\mathrm{cof}(\mathcal{U}) = 1$,
- $\mathfrak{fi}(\mathcal{N}_0(A(X, \mathcal{U}))) = \mathfrak{fi}(\mathcal{U})$ if
  $\mathrm{add}(\mathcal{U}) > \aleph_0$,
- $\mathfrak{fi}(\mathcal{N}_0(A(X, \mathcal{U}))) =
  \min\{\mathfrak{b}, \mathfrak{fi}(\mathcal{U})\}$ if
  $\mathrm{add}(\mathcal{U}) = \aleph_0 < \mathrm{cof}(\mathcal{U})$, and
- $\mathfrak{fi}(\mathcal{N}_0(A(X, \mathcal{U}))) = \mathfrak{b}$ if
  $\mathrm{cof}(\mathcal{U}) = \aleph_0$. -/
theorem finenessIndex_freeUniformAbelian_cases (X : Type u) [UniformSpace X] :
    (Order.cof (uniformity X).RevInclusionPoset = 1 →
      finenessIndex (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset = 1) ∧
    (ℵ₀ < Order.additivity (uniformity X).RevInclusionPoset →
      finenessIndex (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset =
        finenessIndex (uniformity X).RevInclusionPoset) ∧
    (Order.additivity (uniformity X).RevInclusionPoset = ℵ₀ →
      ℵ₀ < Order.cof (uniformity X).RevInclusionPoset →
      finenessIndex (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset =
        min (Cardinal.lift.{u} Order.boundingNumber)
          (finenessIndex (uniformity X).RevInclusionPoset)) ∧
    (Order.cof (uniformity X).RevInclusionPoset = ℵ₀ →
      finenessIndex (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset =
        Cardinal.lift.{u} Order.boundingNumber) := by
  let P := (uniformity X).RevInclusionPoset
  let N := (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset
  have hEq : Order.TukeyEquiv N (ℕ → P) :=
    (freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow X).1
  have hpow_P : Order.TukeyGe (ℕ → P) P :=
    Order.tukeyGe_iff_exists_forall_exists_le.mpr
      ⟨fun f ↦ f 0, fun p ↦ ⟨fun _ ↦ p, fun _ hf ↦ hf 0⟩⟩
  have hfi_eq_of_cof_gt : ℵ₀ < Order.cof (ℕ → P) →
      finenessIndex N = finenessIndex (ℕ → P) := fun hcof_pow ↦ by
    have hcof_N : ℵ₀ < Order.cof N := by rwa [hEq.cof_congr]
    exact le_antisymm
      (finenessIndex_le_of_tukeyGe hEq.1 hcof_pow)
      (finenessIndex_le_of_tukeyGe hEq.2 hcof_N)
  refine ⟨fun hcof1 ↦ ?_, fun hadd ↦ ?_, fun hadd hcof ↦ ?_, fun hcof ↦ ?_⟩
  · rcases Order.cof_eq_one_iff.mp hcof1 with ⟨t, ht⟩
    have hcof_pow : Order.cof (ℕ → P) = 1 :=
      Order.cof_eq_one_iff.mpr ⟨fun _ ↦ t, fun f n ↦ ht (f n)⟩
    exact finenessIndex_eq_one_of_cof_eq_one (hEq.cof_congr.trans hcof_pow)
  · have hcof : ℵ₀ < Order.cof P := hadd.trans_le (Order.additivity_le_cof P)
    have hcof_pow : ℵ₀ < Order.cof (ℕ → P) := hcof.trans_le hpow_P.cof_le
    exact (hfi_eq_of_cof_gt hcof_pow).trans
      (finenessIndex_fun_nat_of_aleph0_lt_additivity P hadd)
  · have hcof_pow : ℵ₀ < Order.cof (ℕ → P) := hcof.trans_le hpow_P.cof_le
    exact (hfi_eq_of_cof_gt hcof_pow).trans
      (finenessIndex_fun_nat_of_additivity_eq_aleph0 P hadd hcof)
  · have hnat_cof : ℵ₀ < Order.cof (ℕ → ℕ) := by
      rw [Order.cof_fun_nat_eq_dominatingNumber]
      exact Order.aleph0_lt_boundingNumber.trans_le Order.boundingNumber_le_dominatingNumber
    have hP_nat : Order.TukeyGe P ℕ :=
      Order.tukeyGe_nat_iff_not_isCountablyDirected.mpr fun hcd ↦ by
        rcases Order.exists_cof_eq P with ⟨C, hC_cof, hC_mk⟩
        rcases IsCountablyDirected.bddAbove
          (Cardinal.le_aleph0_iff_set_countable.mp (hC_mk.trans hcof).le) with ⟨t, ht⟩
        have hcof1 : Order.cof P = 1 := Order.cof_eq_one_iff.mpr ⟨t, fun p ↦
          let ⟨c, hc, hpc⟩ := hC_cof p; hpc.trans (ht hc)⟩
        exact (ne_of_lt Cardinal.one_lt_aleph0) (hcof1.symm.trans hcof)
    have hpow_nat : Order.TukeyGe (ℕ → P) (ℕ → ℕ) := Order.TukeyGe.pi fun _ ↦ hP_nat
    have hcof_pow : ℵ₀ < Order.cof (ℕ → P) := by
      rw [← Cardinal.lift_lt.{u, 0}, Cardinal.lift_aleph0]
      exact (Cardinal.aleph0_lt_lift.mpr hnat_cof).trans_le hpow_nat.cof_le_lift
    exact (hfi_eq_of_cof_gt hcof_pow).trans
      (finenessIndex_fun_nat_of_cof_eq_aleph0 P hcof)

end FreeUniformAbelianTukey


end Papers.arxiv_2605_25445
