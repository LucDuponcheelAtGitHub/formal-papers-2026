module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Alexa, "The Discrete Harmonic Center
   of a Quadrilateral", arXiv:2609.00917, https://arxiv.org/abs/2609.00917. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2609_00917.HigherDimPolytopeCofactors
public import Papers.arxiv_2609_00917.HigherDimPolytopes

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# General-Dimension `(d + 2)`-Polytope Strict Convexity and Uniqueness (`d ≥ 2`)

Generalization of the Section 9 uniqueness results from `d = 3` (`BipyramidPolytope.lean`) to
arbitrary dimension `d ≥ 2` (`rippa_insertion.tex`, Section 9 Discussion line `889`):

* **Strict convexity and unique minimizer (`d ≥ 2`)**: Under standard convex `(d + 2)`-polytope
  boundary-cycle hypotheses (supporting facets, ridge-connectedness, kernel contained in the
  convex hull, and every vertex incident to at least one facet), `optStarPolytopeEnergy C · f` is
  strictly convex on `polytopeKernel C` for every non-affine datum `f`
  (`strictConvexOn_optStarPolytopeEnergy`) and admits at most one global minimizer
  (`unique_min_optStarPolytopeEnergy_of_nonAffine`).

## Main declarations

* `Papers.arxiv_2609_00917.IsConnectedCycle`
* `Papers.arxiv_2609_00917.strictConvexOn_optStarPolytopeEnergy`
* `Papers.arxiv_2609_00917.unique_min_optStarPolytopeEnergy_of_nonAffine`

## Source correspondence

* `rippa_insertion.tex` (Section 9, Discussion line `889`): general-`d` strict convexity and
  uniqueness on convex `(d + 2)`-polytopes.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_00917

/-- Combinatorial ridge-connectedness of a closed boundary cycle `C`: any two facets are connected
by a chain of ridge-adjacent facets along `C.partner`. -/
@[nolint defsWithUnderscore]
def IsConnectedCycle {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) : Prop :=
  ∀ k₁ k₂ : Fin C.numFacets,
    Relation.ReflTransGen (fun a b ↦ ∃ r : Fin d, (C.partner (a, r)).1 = b) k₁ k₂

/-- Characterization of `IsConnectedCycle`. -/
theorem isConnectedCycle_iff {d : ℕ} [NeZero d] {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (C : BoundaryCycle d V) :
    IsConnectedCycle C ↔ ∀ k₁ k₂ : Fin C.numFacets,
      Relation.ReflTransGen (fun a b ↦ ∃ r : Fin d, (C.partner (a, r)).1 = b) k₁ k₂ := by
  have _ := C.numFacets_pos
  exact Iff.rfl

/-- Strict convexity of `x ↦ optStarPolytopeEnergy C x f` on `polytopeKernel C` in arbitrary
dimension `d ≥ 2`, under standard convex `(d + 2)`-polytope hypotheses (supporting facets,
ridge-connectedness, kernel containment in the convex hull, and every vertex used by a facet)
for every non-affine boundary datum `f`. -/
theorem strictConvexOn_optStarPolytopeEnergy {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (hspan : affineSpan ℝ (Set.range V) = ⊤)
    (hconv : ∀ (i : Fin (d + 2)) (k : Fin C.numFacets), 0 ≤ coneDet C (V i) k)
    (hconn : IsConnectedCycle C)
    (hker : polytopeKernel C ⊆ convexHull ℝ (Set.range V))
    (hused : ∀ i : Fin (d + 2), ∃ k : Fin C.numFacets, i ∈ Set.range (C.facets k))
    {f : Fin (d + 2) → ℝ} (hf : WithLp.toLp 2 f ∉ affineSubspaceHD d V) :
    StrictConvexOn ℝ (polytopeKernel C) (fun x ↦ optStarPolytopeEnergy C x f) := by
  refine ⟨(convexOn_optStarPolytopeEnergy C f).1, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hne s t hs ht hst
  refine lt_of_le_of_ne ((convexOn_optStarPolytopeEnergy C f).2 hx₁ hx₂ hs.le ht.le hst) ?_
  intro heq
  have hd2 : 2 ≤ d := two_le_of_boundaryCycle C
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let α : Fin (d' + 1 + 2) → ℝ := fun i ↦ optStarPolytopeValue C x₁ (Pi.single i 1)
  let β : Fin (d' + 1 + 2) → ℝ := fun i ↦ optStarPolytopeValue C x₂ (Pi.single i 1)
  obtain ⟨hα_lin, hα_sum, hα_pt⟩ := sum_optBasisWeights C hx₁
  obtain ⟨hβ_lin, hβ_sum, hβ_pt⟩ := sum_optBasisWeights C hx₂
  let lam : Fin C.numFacets → ℝ := fun k ↦ coneDet C x₂ k / coneDet C x₁ k
  have hβ_miss : ∀ {k : Fin C.numFacets} {i : Fin (d' + 1 + 2)},
      i ∉ Set.range (C.facets k) → β i = lam k * α i := fun {k i} hi ↦
    beta_eq_ratio_mul_alpha C hspan hf hx₁ hx₂ hs ht hst heq hi
  have hZ_ne : ∃ i : Fin (d' + 1 + 2), α i = 0 := by
    by_contra hno
    push Not at hno
    have hlam_adj : ∀ k₁ k₂ : Fin C.numFacets,
        (∃ r : Fin (d' + 1), (C.partner (k₁, r)).1 = k₂) → lam k₁ = lam k₂ := by
      rintro k₁ k₂ ⟨r, hr⟩
      let U := Finset.univ.image (C.facets k₁) ∪ Finset.univ.image (C.facets k₂)
      have hinter : (Finset.univ.image (C.facets k₁) ∩ Finset.univ.image (C.facets k₂)).card ≥
          d' := by
        let R := Finset.univ.image (fun j : Fin d' ↦ C.facets k₁ (r.succAbove j))
        have hRsub : R ⊆ Finset.univ.image (C.facets k₁) ∩ Finset.univ.image (C.facets k₂) := by
          intro v hv
          rw [Finset.mem_image] at hv
          obtain ⟨j, _, rfl⟩ := hv
          refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          let j' := (C.perm (k₁, r)).symm j
          have hgl := C.partner_gluing (k₁, r) j'
          simp only [Fin.cast_refl, id_eq, hr] at hgl
          rw [(C.perm (k₁, r)).apply_symm_apply j] at hgl
          rw [← hgl]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hRcard : R.card = d' := by
          dsimp only [R]
          have hinjR : Function.Injective (fun j : Fin d' ↦ C.facets k₁ (r.succAbove j)) :=
            (facets_injective_of_mem_kernel hx₁ k₁).comp Fin.succAbove_right_injective
          rw [Finset.card_image_of_injective _ hinjR, Finset.card_fin]
        have hleR := Finset.card_le_card hRsub
        omega
      have hU_card : U.card ≤ d' + 2 := by
        have hinc := Finset.card_union_add_card_inter
          (Finset.univ.image (C.facets k₁)) (Finset.univ.image (C.facets k₂))
        dsimp only [U]
        have hc1 : (Finset.univ.image (C.facets k₁)).card = d' + 1 := by
          rw [Finset.card_image_of_injective _ (facets_injective_of_mem_kernel hx₁ k₁),
            Finset.card_fin]
        have hc2 : (Finset.univ.image (C.facets k₂)).card = d' + 1 := by
          rw [Finset.card_image_of_injective _ (facets_injective_of_mem_kernel hx₁ k₂),
            Finset.card_fin]
        omega
      have hmiss_both : ∃ i₀ : Fin (d' + 1 + 2), i₀ ∉ U := by
        by_contra hall
        push Not at hall
        have hle : (Finset.univ : Finset (Fin (d' + 1 + 2))).card ≤ U.card :=
          Finset.card_le_card fun i _ ↦ hall i
        rw [Finset.card_fin] at hle
        omega
      obtain ⟨i₀, hi₀U⟩ := hmiss_both
      have hi₁ : i₀ ∉ Set.range (C.facets k₁) := fun ⟨j, hj⟩ ↦
        hi₀U (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))
      have hi₂ : i₀ ∉ Set.range (C.facets k₂) := fun ⟨j, hj⟩ ↦
        hi₀U (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))
      have h1 := hβ_miss hi₁
      have h2 := hβ_miss hi₂
      exact mul_right_cancel₀ (hno i₀) (h1.symm.trans h2)
    have hlam_const : ∀ k₁ k₂ : Fin C.numFacets, lam k₁ = lam k₂ := fun k₁ k₂ ↦ by
      induction hconn k₁ k₂ with
      | refl => rfl
      | tail _ hadj ih => exact ih.trans (hlam_adj _ _ hadj)
    let k₀ : Fin C.numFacets := ⟨0, C.numFacets_pos⟩
    have hc_eq : ∀ k : Fin C.numFacets, coneDet C x₂ k = lam k₀ * coneDet C x₁ k := fun k ↦ by
      have hlam := hlam_const k k₀
      dsimp only [lam] at hlam
      change coneDet C x₂ k = (coneDet C x₂ k₀ / coneDet C x₁ k₀) * coneDet C x₁ k
      rw [← hlam]
      field_simp [(mem_polytopeKernel_iff.mp hx₁ k).ne']
    have hvol_eq : ∑ k : Fin C.numFacets, coneVol C x₂ k =
        lam k₀ * ∑ k : Fin C.numFacets, coneVol C x₁ k := by
      simp only [coneVol_def, hc_eq, mul_div_assoc, Finset.mul_sum]
    have hsum_pos : 0 < ∑ k : Fin C.numFacets, coneVol C x₁ k := by
      refine Finset.sum_pos (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀⟩
      rw [coneVol_def]
      exact div_pos (mem_polytopeKernel_iff.mp hx₁ k) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    rw [sum_coneVol_eq C x₂ x₁] at hvol_eq
    have hlam1 : lam k₀ = 1 := by
      have : (lam k₀ - 1) * ∑ k : Fin C.numFacets, coneVol C x₁ k = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    have hdet_eq : ∀ k : Fin C.numFacets, coneDet C x₂ k = coneDet C x₁ k := fun k ↦ by
      rw [hc_eq k, hlam1, one_mul]
    exact kernel_bounded_line_absurd hker hx₁ hne hdet_eq
  have h_all_pos_coneDet :
      ∀ i : Fin (d' + 1 + 2), ∃ k : Fin C.numFacets, 0 < coneDet C (V i) k := by
    intro i
    have hsum : 0 < ∑ k : Fin C.numFacets, coneVol C (V i) k := by
      rw [sum_coneVol_eq C (V i) x₁]
      refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, C.numFacets_pos⟩, Finset.mem_univ _⟩
      rw [coneVol_def]
      exact div_pos (mem_polytopeKernel_iff.mp hx₁ k) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have ⟨k, _, hk⟩ : ∃ k ∈ (Finset.univ : Finset (Fin C.numFacets)),
        0 < coneVol C (V i) k := by
      by_contra hle; push Not at hle
      have := Finset.sum_nonpos fun k hk ↦ hle k hk
      linarith
    rw [coneVol_def] at hk
    have hfac : (0 : ℝ) < Nat.factorial (d' + 1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact ⟨k, (div_pos_iff_of_pos_right hfac).mp hk⟩
  have hβ_zero_of_α_zero : ∀ {i : Fin (d' + 1 + 2)}, α i = 0 → β i = 0 := fun {i} hi ↦ by
    obtain ⟨k, hk⟩ := h_all_pos_coneDet i
    have hnot : i ∉ Set.range (C.facets k) := fun ⟨j, hj⟩ ↦ by
      rw [← hj, coneDet_eq_zero_of_mem_facets] at hk; exact lt_irrefl _ hk
    rw [hβ_miss hnot, hi, mul_zero]
  have hno_two_N : ∀ k : Fin C.numFacets, ∀ m₁ m₂ : Fin (d' + 1 + 2),
      m₁ ≠ m₂ → α m₁ ≠ 0 → α m₂ ≠ 0 →
      m₁ ∉ Set.range (C.facets k) → m₂ ∉ Set.range (C.facets k) → False := by
    intro k m₁ m₂ hm_ne hm₁ hm₂ hnm₁ hnm₂
    have hρ1 : β m₁ / α m₁ = lam k := by
      rw [hβ_miss hnm₁]; field_simp [hm₁]
    have hρ2 : β m₂ / α m₂ = lam k := by
      rw [hβ_miss hnm₂]; field_simp [hm₂]
    have hmiss_all : ∀ j : Fin (d' + 1 + 2),
        j ∉ Set.range (C.facets k) → j = m₁ ∨ j = m₂ := by
      intro j hj
      let M := Finset.univ.filter (fun i : Fin (d' + 1 + 2) ↦ i ∉ Set.range (C.facets k))
      have hM2 : M.card = 2 := missed_finset_card_eq_two hx₁ k
      have hsub : ({m₁, m₂} : Finset (Fin (d' + 1 + 2))) ⊆ M := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnm₁⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnm₂⟩
      have hc2 : ({m₁, m₂} : Finset (Fin (d' + 1 + 2))).card = 2 := Finset.card_pair hm_ne
      have heqM : ({m₁, m₂} : Finset (Fin (d' + 1 + 2))) = M :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hjM : j ∈ ({m₁, m₂} : Finset (Fin (d' + 1 + 2))) := by
        rw [heqM]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      simpa using hjM
    have hβ_all : ∀ j : Fin (d' + 1 + 2), β j = lam k * α j := by
      intro j
      by_cases hjα : α j = 0
      · rw [hβ_zero_of_α_zero hjα, hjα, mul_zero]
      · by_cases hj_miss : j ∉ Set.range (C.facets k)
        · exact hβ_miss hj_miss
        · push Not at hj_miss
          obtain ⟨r, hr⟩ := hj_miss
          set q := C.partner (k, r)
          have hjq : j ∉ Set.range (C.facets q.1) := by
            rw [← hr]; exact (partner_missed_mem hx₁ k r).2
          have h_one_missed : m₁ ∉ Set.range (C.facets q.1) ∨
              m₂ ∉ Set.range (C.facets q.1) := by
            by_contra hboth
            push Not at hboth
            obtain ⟨j₁, hj₁⟩ := hboth.1
            obtain ⟨j₂, hj₂⟩ := hboth.2
            have hinj_q := facets_injective_of_mem_kernel hx₁ q.1
            have hmem_gl : ∀ i : Fin d', C.facets k (r.succAbove i) ∈ Set.range (C.facets q.1) :=
              fun i ↦ by
                let i' := (C.perm (k, r)).symm i
                have hgl := C.partner_gluing (k, r) i'
                simp only [Fin.cast_refl, id_eq] at hgl
                rw [(C.perm (k, r)).apply_symm_apply i] at hgl
                exact ⟨q.2.succAbove i', hgl⟩
            let S₁ := Finset.univ.image (fun i : Fin d' ↦ C.facets k (r.succAbove i))
            have hS1_sub : S₁ ⊆ Finset.univ.image (C.facets q.1) := by
              intro v hv
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
              obtain ⟨u, hu⟩ := hmem_gl i
              exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩
            have hm1_not_S1 : m₁ ∉ S₁ := fun hv ↦ by
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
              exact hnm₁ ⟨r.succAbove i, hi⟩
            have hm2_not_S1 : m₂ ∉ S₁ := fun hv ↦ by
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
              exact hnm₂ ⟨r.succAbove i, hi⟩
            let T := insert m₁ (insert m₂ S₁)
            have hT_sub : T ⊆ Finset.univ.image (C.facets q.1) := by
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, hj₁⟩
              · rcases Finset.mem_insert.mp hv' with rfl | hv''
                · exact Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, hj₂⟩
                · exact hS1_sub hv''
            have hm1_ins : m₁ ∉ insert m₂ S₁ := fun h ↦ by
              rcases Finset.mem_insert.mp h with rfl | hS
              · exact hm_ne rfl
              · exact hm1_not_S1 hS
            have hS1_card : S₁.card = d' := by
              dsimp only [S₁]
              have hinjS : Function.Injective (fun i : Fin d' ↦ C.facets k (r.succAbove i)) :=
                (facets_injective_of_mem_kernel hx₁ k).comp Fin.succAbove_right_injective
              rw [Finset.card_image_of_injective _ hinjS, Finset.card_fin]
            have hT_card : T.card = d' + 2 := by
              dsimp only [T]
              rw [Finset.card_insert_of_notMem hm1_ins,
                Finset.card_insert_of_notMem hm2_not_S1, hS1_card]
            have hq_card : (Finset.univ.image (C.facets q.1)).card = d' + 1 := by
              rw [Finset.card_image_of_injective _ (facets_injective_of_mem_kernel hx₁ q.1),
                Finset.card_fin]
            have := Finset.card_le_card hT_sub
            omega
          have hlamq : lam q.1 = lam k := by
            rcases h_one_missed with hm1q | hm2q
            · have := hβ_miss hm1q
              have hdiv : lam q.1 = β m₁ / α m₁ := by field_simp [hm₁]; linarith
              rw [hdiv, hρ1]
            · have := hβ_miss hm2q
              have hdiv : lam q.1 = β m₂ / α m₂ := by field_simp [hm₂]; linarith
              rw [hdiv, hρ2]
          rw [hβ_miss hjq, hlamq]
    have hsum1 : lam k = 1 := by
      have h := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦ hβ_all j)
      rw [hβ_sum, ← Finset.mul_sum, hα_sum, mul_one] at h
      exact h.symm
    have hpt : x₂ = x₁ := by
      rw [← hβ_pt, ← hα_pt]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change β j • V j = α j • V j
      rw [hβ_all j, hsum1, one_mul]
    exact hne hpt.symm
  obtain ⟨μ, hμ_pos, hμ_sum, hμ_pt⟩ := exists_pos_convex_comb_of_interior C hker hx₁
  let δ : EuclideanSpace ℝ (Fin (d' + 1 + 2)) := WithLp.toLp 2 (fun i ↦ μ i - α i)
  have hδ_sum : ∑ j : Fin (d' + 1 + 2), δ j = 0 := by
    change ∑ i : Fin (d' + 1 + 2), (μ i - α i) = 0
    rw [Finset.sum_sub_distrib, hμ_sum, hα_sum, sub_self]
  have hδ_pt : ∑ j : Fin (d' + 1 + 2), δ j • V j = 0 := by
    change ∑ i : Fin (d' + 1 + 2), (μ i - α i) • V i = 0
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [hμ_pt, hα_pt, sub_self]
  have hδ_mem : δ ∈ (affineSubspaceHD (d' + 1) V)ᗮ := by
    rw [mem_ortho_affineSubspaceHD_iff]
    exact ⟨hδ_sum, hδ_pt⟩
  obtain ⟨i₀, hi₀⟩ := hZ_ne
  have hδ_ne : δ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (d' + 1 + 2)) ↦ v i₀) h
    simp only [δ, PiLp.zero_apply, hi₀, sub_zero] at this
    linarith [hμ_pos i₀]
  have horth_rank := (finrank_ortho_affineEvalHD (d' + 1) hspan).2.1
  have hspan_δ : Submodule.span ℝ ({(⟨δ, hδ_mem⟩ : (affineSubspaceHD (d' + 1) V)ᗮ)} :
      Set (affineSubspaceHD (d' + 1) V)ᗮ) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [horth_rank, finrank_span_singleton (fun h ↦ hδ_ne (congrArg Subtype.val h))])
  let Z : Finset (Fin (d' + 1 + 2)) := Finset.univ.filter (fun i ↦ α i = 0)
  let N : Finset (Fin (d' + 1 + 2)) := Finset.univ.filter (fun i ↦ α i ≠ 0)
  have hZ_eq_pos : ∀ i : Fin (d' + 1 + 2), α i = 0 ↔ 0 < δ i := by
    intro i
    constructor
    · intro hi; simp [δ, hi, hμ_pos i]
    · intro hpos
      by_contra hαi
      obtain ⟨k, hk⟩ := h_all_pos_coneDet i
      have hnot_i : i ∉ Set.range (C.facets k) := fun ⟨j, hj⟩ ↦ by
        rw [← hj, coneDet_eq_zero_of_mem_facets] at hk; exact lt_irrefl _ hk
      have hsum_δ : ∑ j : Fin (d' + 1 + 2), δ j * coneDet C (V j) k = 0 := by
        rw [coneDet_sum_weights, hδ_sum, zero_mul, hδ_pt, inner_zero_left, sub_zero]
      have hterm_pos : 0 < δ i * coneDet C (V i) k := mul_pos hpos hk
      have hneg_exists : ∃ b : Fin (d' + 1 + 2), δ b * coneDet C (V b) k < 0 := by
        by_contra hge
        push Not at hge
        have h1 : δ i * coneDet C (V i) k ≤
            ∑ j : Fin (d' + 1 + 2), δ j * coneDet C (V j) k :=
          Finset.single_le_sum (fun j _ ↦ hge j) (Finset.mem_univ i)
        linarith
      obtain ⟨b, hb⟩ := hneg_exists
      have hb_ne : b ≠ i := fun h ↦ by rw [h] at hb; linarith
      have hcb_pos : 0 < coneDet C (V b) k := by
        rcases lt_or_eq_of_le (hconv b k) with hlt | heq0
        · exact hlt
        · rw [← heq0, mul_zero] at hb; exact False.elim (lt_irrefl _ hb)
      have hδb_neg : δ b < 0 := by
        by_contra hnn
        push Not at hnn
        have := mul_nonneg hnn (hconv b k)
        linarith
      have hαb_ne : α b ≠ 0 := by
        have : μ b - α b < 0 := hδb_neg
        linarith [hμ_pos b]
      have hnot_b : b ∉ Set.range (C.facets k) := fun ⟨j, hj⟩ ↦ by
        rw [← hj, coneDet_eq_zero_of_mem_facets] at hcb_pos; exact lt_irrefl _ hcb_pos
      exact hno_two_N k i b hb_ne.symm hαi hαb_ne hnot_i hnot_b
  have hfacet_split : ∀ k : Fin C.numFacets,
      ∃ a ∈ Z, ∃ b ∈ N, (∀ i : Fin (d' + 1 + 2), i ∉ Set.range (C.facets k) ↔ i = a ∨ i = b) := by
    intro k
    let M := Finset.univ.filter (fun i : Fin (d' + 1 + 2) ↦ i ∉ Set.range (C.facets k))
    have hM2 : M.card = 2 := missed_finset_card_eq_two hx₁ k
    rw [Finset.card_eq_two] at hM2
    obtain ⟨m₁, m₂, hm_ne, hmM⟩ := hM2
    have hmiss_iff : ∀ i, i ∉ Set.range (C.facets k) ↔ i = m₁ ∨ i = m₂ := fun i ↦ by
      have : i ∈ M ↔ i ∈ ({m₁, m₂} : Finset (Fin (d' + 1 + 2))) := by rw [hmM]
      simpa [M] using this
    have hsum_δ : δ m₁ * coneDet C (V m₁) k + δ m₂ * coneDet C (V m₂) k = 0 := by
      have hfull : ∑ j : Fin (d' + 1 + 2), δ j * coneDet C (V j) k = 0 := by
        rw [coneDet_sum_weights, hδ_sum, zero_mul, hδ_pt, inner_zero_left, sub_zero]
      have hsub : ∑ j : Fin (d' + 1 + 2), δ j * coneDet C (V j) k =
          ∑ j ∈ M, δ j * coneDet C (V j) k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ M) fun j _ hj ↦ ?_
        have hmem : j ∈ Set.range (C.facets k) := by simpa [M] using hj
        obtain ⟨u, hu⟩ := hmem
        rw [← hu, coneDet_eq_zero_of_mem_facets, mul_zero]
      rw [hsub, hmM, Finset.sum_pair hm_ne] at hfull
      exact hfull
    have hpos_μ : 0 < μ m₁ * coneDet C (V m₁) k + μ m₂ * coneDet C (V m₂) k := by
      have hdet_pos := mem_polytopeKernel_iff.mp hx₁ k
      rw [← hμ_pt, coneDet_convex_comb C hμ_sum k] at hdet_pos
      have hsub : ∑ j : Fin (d' + 1 + 2), μ j * coneDet C (V j) k =
          ∑ j ∈ M, μ j * coneDet C (V j) k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ M) fun j _ hj ↦ ?_
        have hmem : j ∈ Set.range (C.facets k) := by simpa [M] using hj
        obtain ⟨u, hu⟩ := hmem
        rw [← hu, coneDet_eq_zero_of_mem_facets, mul_zero]
      rw [hsub, hmM, Finset.sum_pair hm_ne] at hdet_pos
      exact hdet_pos
    have h_not_both_Z : ¬ (α m₁ = 0 ∧ α m₂ = 0) := by
      rintro ⟨hm1, hm2⟩
      have h1 : 0 < δ m₁ := (hZ_eq_pos m₁).mp hm1
      have h2 : 0 < δ m₂ := (hZ_eq_pos m₂).mp hm2
      have hd1 : δ m₁ * coneDet C (V m₁) k = 0 := by
        have := mul_nonneg h1.le (hconv m₁ k)
        have := mul_nonneg h2.le (hconv m₂ k)
        linarith
      have hd2 : δ m₂ * coneDet C (V m₂) k = 0 := by linarith
      have hc1 : coneDet C (V m₁) k = 0 := (mul_eq_zero.mp hd1).resolve_left h1.ne'
      have hc2 : coneDet C (V m₂) k = 0 := (mul_eq_zero.mp hd2).resolve_left h2.ne'
      rw [hc1, hc2, mul_zero, mul_zero, add_zero] at hpos_μ
      exact lt_irrefl _ hpos_μ
    have h_not_both_N : ¬ (α m₁ ≠ 0 ∧ α m₂ ≠ 0) := fun ⟨hm1, hm2⟩ ↦
      hno_two_N k m₁ m₂ hm_ne hm1 hm2 ((hmiss_iff m₁).mpr (Or.inl rfl))
        ((hmiss_iff m₂).mpr (Or.inr rfl))
    by_cases hm1 : α m₁ = 0
    · have hm2 : α m₂ ≠ 0 := fun h ↦ h_not_both_Z ⟨hm1, h⟩
      refine ⟨m₁, by simp [Z, hm1], m₂, by simp [N, hm2], hmiss_iff⟩
    · have hm2 : α m₂ = 0 := by
        by_contra h; exact h_not_both_N ⟨hm1, h⟩
      refine ⟨m₂, by simp [Z, hm2], m₁, by simp [N, hm1], fun i ↦ ?_⟩
      rw [hmiss_iff, or_comm]
  have hZ_two : 2 ≤ Z.card := by
    have hZ_nonempty : Z.Nonempty := ⟨i₀, by simp [Z, hi₀]⟩
    by_contra hlt
    have hcard1 : Z.card = 1 := by
      have := hZ_nonempty.card_pos; omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hcard1
    obtain ⟨k, j, hk⟩ := hused a₀
    obtain ⟨a, haZ, _, _, hmiss⟩ := hfacet_split k
    have ha_eq : a = a₀ := by rw [ha₀] at haZ; exact Finset.mem_singleton.mp haZ
    subst ha_eq
    have : a ∈ Set.range (C.facets k) := ⟨j, hk⟩
    exact ((hmiss a).mpr (Or.inl rfl)) ⟨j, hk⟩
  have hN_nonempty : N.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have h0 : ∑ i : Fin (d' + 1 + 2), α i = 0 := Finset.sum_eq_zero fun i _ ↦ by
      by_contra hi
      have : i ∈ N := by simp [N, hi]
      rw [hE] at this; exact Finset.notMem_empty _ this
    linarith [hα_sum]
  have hZ_compl : N = Zᶜ := by ext i; simp [N, Z]
  have hN_le_d : N.card ≤ d' + 1 := by
    have : Z.card + N.card = d' + 1 + 2 := by
      rw [hZ_compl, Finset.card_add_card_compl, Fintype.card_fin]
    omega
  let fZ : Fin (d' + 1 + 2) → ℝ := fun i ↦ if i ∈ Z then 1 else 0
  have hvalZ1 : optStarPolytopeValue C x₁ fZ = 0 := by
    rw [hα_lin]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ Z
    · have hαi : α i = 0 := (Finset.mem_filter.mp hi).2
      change α i * fZ i = 0
      rw [hαi, zero_mul]
    · simp [fZ, hi]
  have hvalZ2 : optStarPolytopeValue C x₂ fZ = 0 := by
    rw [hβ_lin]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ Z
    · have hαi : α i = 0 := (Finset.mem_filter.mp hi).2
      change β i * fZ i = 0
      rw [hβ_zero_of_α_zero hαi, zero_mul]
    · simp [fZ, hi]
  have hgradZ : ∀ k : Fin C.numFacets,
      coneSimplexGrad C x₁ 0 fZ k = coneSimplexGrad C x₂ 0 fZ k := fun k ↦ by
    have h := jensen_eq_transfers_to_all C hspan hf hx₁ hx₂ hs ht hst heq fZ k
    rwa [hvalZ1, hvalZ2] at h
  obtain ⟨n₀, hn₀⟩ := hN_nonempty
  let N'' := N.erase n₀
  let SN : Submodule ℝ (Fin (d' + 1) → ℝ) :=
    Submodule.span ℝ (Set.range fun n : N'' ↦ (V n.1 - V n₀).ofLp)
  have hSN_fin : Module.finrank ℝ SN ≤ N.card - 1 := by
    have hc : Module.finrank ℝ SN ≤
        (Set.range fun n : N'' ↦ (V n.1 - V n₀).ofLp).toFinset.card :=
      finrank_span_le_card (R := ℝ) (Set.range fun n : N'' ↦ (V n.1 - V n₀).ofLp)
    have hr : (Set.range fun n : N'' ↦ (V n.1 - V n₀).ofLp).toFinset.card ≤ Fintype.card N'' := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    have hcard_N'' : Fintype.card N'' = N.card - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem hn₀]
    omega
  have hVN_mem : ∀ n ∈ N, (V n - x₁).ofLp ∈ SN := fun n hn ↦ by
    have h_sub_mem : ∀ m ∈ N, (V m - V n₀).ofLp ∈ SN := fun m hm ↦ by
      by_cases hmn : m = n₀
      · subst hmn; simp
      · refine Submodule.subset_span ⟨⟨m, Finset.mem_erase.mpr ⟨hmn, hm⟩⟩, rfl⟩
    have hx1_eq : x₁ = ∑ m ∈ N, α m • V m := by
      rw [← hα_pt]
      symm
      refine Finset.sum_subset (Finset.subset_univ N) fun i _ hi ↦ ?_
      have hi0 : α i = 0 := by simpa [N] using hi
      rw [hi0, zero_smul]
    have hsum_N : ∑ m ∈ N, α m = 1 :=
      (Finset.sum_subset (Finset.subset_univ N) fun i _ hi ↦
        by_contra fun hne0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩)).trans hα_sum
    have hdiff_eq : (V n - x₁).ofLp =
        (V n - V n₀).ofLp - ∑ m ∈ N, α m • (V m - V n₀).ofLp := by
      have h1 : V n - x₁ = (V n - V n₀) - ∑ m ∈ N, α m • (V m - V n₀) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_N, one_smul, ← hx1_eq]
        abel
      ext c; simp [h1]
    rw [hdiff_eq]
    exact Submodule.sub_mem _ (h_sub_mem n hn)
      (Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ (h_sub_mem m hm))
  have h_eq_of_inner : ∀ {u w : EuclideanSpace ℝ (Fin (d' + 1))},
      (∀ i : Fin (d' + 1 + 2), ⟪u, V i - x₁⟫ = ⟪w, V i - x₁⟫) → u = w := fun {u w} huw ↦ by
    have hzero : ∀ y : EuclideanSpace ℝ (Fin (d' + 1)), ⟪u - w, y⟫ = 0 := fun y ↦ by
      have hy : V 0 +ᵥ y ∈ affineSpan ℝ (Set.range V) := by rw [hspan]; trivial
      have hdir : y ∈ (affineSpan ℝ (Set.range V)).direction := by
        simpa [vadd_vsub] using
          AffineSubspace.vsub_mem_direction hy (subset_affineSpan ℝ (Set.range V) ⟨0, rfl⟩)
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self 0)] at hdir
      refine Submodule.span_induction ?_ (inner_zero_right _)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hdir
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      dsimp only
      rw [vsub_eq_sub, show V i - V 0 = (V i - x₁) - (V 0 - x₁) by abel, inner_sub_right,
        inner_sub_left, inner_sub_left, huw i, huw 0, sub_self, sub_self, sub_zero]
    exact sub_eq_zero.mp (by
      have := hzero (u - w); rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this)
  have hk_inner : ∀ a ∈ Z, ∀ k : Fin C.numFacets, a ∉ Set.range (C.facets k) →
      ∀ i : Fin (d' + 1 + 2), i ≠ a →
        ⟪coneSimplexGrad C x₁ 0 fZ k, V i - x₁⟫ = fZ i := by
    intro a haZ k hak
    obtain ⟨ak, hakZ, bk, hbkN, hmiss⟩ := hfacet_split k
    have hak_eq : ak = a := by
      rcases (hmiss a).mp hak with rfl | h_eq
      · rfl
      · exact False.elim ((Finset.mem_filter.mp hbkN).2
          (by rw [← h_eq]; exact (Finset.mem_filter.mp haZ).2))
    subst hak_eq
    have h_mem_k : ∀ i : Fin (d' + 1 + 2), i ≠ ak → i ≠ bk → i ∈ Set.range (C.facets k) :=
      fun i hia hib ↦ by
        by_contra hnot
        rcases (hmiss i).mp hnot with rfl | rfl <;> contradiction
    have h_on_all_but_bk : ∀ i ≠ ak, i ≠ bk →
        ⟪coneSimplexGrad C x₁ 0 fZ k, V i - x₁⟫ = fZ i := fun i hia hib ↦ by
      obtain ⟨j, hj⟩ := h_mem_k i hia hib
      rw [← hj]
      simpa using inner_coneSimplexGrad_sub C 0 fZ (mem_polytopeKernel_iff.mp hx₁ k).ne' j
    have hbk_inner : ⟪coneSimplexGrad C x₁ 0 fZ k, V bk - x₁⟫ = 0 := by
      have hsum0 : ∑ i : Fin (d' + 1 + 2), α i *
          ⟪coneSimplexGrad C x₁ 0 fZ k, V i - x₁⟫ = 0 := by
        simp_rw [← real_inner_smul_right, ← inner_sum]
        have hvec0 : ∑ i : Fin (d' + 1 + 2), α i • (V i - x₁) = 0 := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          rw [show ∑ i : Fin (d' + 1 + 2), α i • V i = x₁ from hα_pt,
            show ∑ i : Fin (d' + 1 + 2), α i = 1 from hα_sum, one_smul, sub_self]
        rw [hvec0, inner_zero_right]
      have hterms : ∀ i ∈ Finset.univ, i ≠ bk →
          α i * ⟪coneSimplexGrad C x₁ 0 fZ k, V i - x₁⟫ = 0 := fun i _ hib ↦ by
        by_cases hia : i = ak
        · subst hia; have := (Finset.mem_filter.mp haZ).2; rw [this, zero_mul]
        · rw [h_on_all_but_bk i hia hib]
          by_cases hiZ : i ∈ Z
          · rw [(Finset.mem_filter.mp hiZ).2, zero_mul]
          · simp [fZ, hiZ]
      have hsingle : ∑ i : Fin (d' + 1 + 2),
          α i * ⟪coneSimplexGrad C x₁ 0 fZ k, V i - x₁⟫ =
          α bk * ⟪coneSimplexGrad C x₁ 0 fZ k, V bk - x₁⟫ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ bk)]
        have hrest : ∑ i ∈ Finset.univ.erase bk,
            α i * ⟪coneSimplexGrad C x₁ 0 fZ k, V i - x₁⟫ = 0 :=
          Finset.sum_eq_zero fun i hi ↦ hterms i (Finset.mem_univ i) (Finset.ne_of_mem_erase hi)
        rw [hrest, add_zero]
      rw [hsingle] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_left (Finset.mem_filter.mp hbkN).2
    intro i hia
    by_cases hib : i = bk
    · subst i
      have hnfZ : fZ bk = 0 := by
        have : bk ∉ Z := fun hz ↦ (Finset.mem_filter.mp hbkN).2 (Finset.mem_filter.mp hz).2
        simp [fZ, this]
      rw [hbk_inner, hnfZ]
    · exact h_on_all_but_bk i hia hib
  have hsum_δ_sub : ∑ j : Fin (d' + 1 + 2), δ j • (V j - x₁) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hδ_sum, hδ_pt, zero_smul,
      sub_zero]
  have h_uniq_ga : ∀ a ∈ Z, ∀ k₁ k₂ : Fin C.numFacets,
      a ∉ Set.range (C.facets k₁) → a ∉ Set.range (C.facets k₂) →
      coneSimplexGrad C x₁ 0 fZ k₁ = coneSimplexGrad C x₁ 0 fZ k₂ := by
    intro a haZ k₁ k₂ ha1 ha2
    have hδa_ne : δ a ≠ 0 := ((hZ_eq_pos a).mp (Finset.mem_filter.mp haZ).2).ne'
    refine h_eq_of_inner fun i ↦ ?_
    by_cases hia : i = a
    · subst i
      have h0 : ∑ j : Fin (d' + 1 + 2), δ j *
          (⟪coneSimplexGrad C x₁ 0 fZ k₁, V j - x₁⟫ -
            ⟪coneSimplexGrad C x₁ 0 fZ k₂, V j - x₁⟫) = 0 := by
        simp_rw [← inner_sub_left, ← real_inner_smul_right, ← inner_sum, hsum_δ_sub,
          inner_zero_right]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h0
      have hrest : ∑ j ∈ Finset.univ.erase a, δ j *
          (⟪coneSimplexGrad C x₁ 0 fZ k₁, V j - x₁⟫ -
            ⟪coneSimplexGrad C x₁ 0 fZ k₂, V j - x₁⟫) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj_ne : j ≠ a := Finset.ne_of_mem_erase hj
          rw [hk_inner a haZ k₁ ha1 j hj_ne, hk_inner a haZ k₂ ha2 j hj_ne, sub_self, mul_zero]
      rw [hrest, add_zero] at h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hδa_ne)
    · rw [hk_inner a haZ k₁ ha1 i hia, hk_inner a haZ k₂ ha2 i hia]
  let Fa : Fin (d' + 1 + 2) → Finset (Fin C.numFacets) := fun a ↦
    Finset.univ.filter (fun k : Fin C.numFacets ↦ a ∉ Set.range (C.facets k))
  have hFa_pos : ∀ a ∈ Z, (Fa a).Nonempty →
      0 < ∑ k ∈ Fa a, ⟪baseCofactor C k, coneSimplexGrad C x₁ 0 fZ k⟫ := by
    intro a haZ ⟨ka, hka⟩
    have hka_miss : a ∉ Set.range (C.facets ka) := (Finset.mem_filter.mp hka).2
    let ga := coneSimplexGrad C x₁ 0 fZ ka
    have h_const : ∀ k ∈ Fa a, coneSimplexGrad C x₁ 0 fZ k = ga := fun k hk ↦
      h_uniq_ga a haZ k ka (Finset.mem_filter.mp hk).2 hka_miss
    let wa : EuclideanSpace ℝ (Fin (d' + 1)) := ∑ k ∈ Fa a, baseCofactor C k
    let ca : ℝ := ∑ k ∈ Fa a, coneDet C x₁ k
    have hsum_eq : ∑ k ∈ Fa a, ⟪baseCofactor C k, coneSimplexGrad C x₁ 0 fZ k⟫ = ⟪wa, ga⟫ := by
      calc ∑ k ∈ Fa a, ⟪baseCofactor C k, coneSimplexGrad C x₁ 0 fZ k⟫
          = ∑ k ∈ Fa a, ⟪baseCofactor C k, ga⟫ :=
            Finset.sum_congr rfl fun k hk ↦ by rw [h_const k hk]
        _ = ⟪wa, ga⟫ := by
            dsimp only [wa]
            rw [sum_inner]
    have h_wa_eq : wa = ca • ga := by
      have hδa_ne : δ a ≠ 0 := ((hZ_eq_pos a).mp (Finset.mem_filter.mp haZ).2).ne'
      have hne_a : ∀ i : Fin (d' + 1 + 2), i ≠ a → ⟪wa, V i - x₁⟫ = ⟪ca • ga, V i - x₁⟫ := by
        intro i hia
        by_cases hiZ : i ∈ Z
        · have hga_i : ⟪ga, V i - x₁⟫ = 1 := by
            rw [hk_inner a haZ ka hka_miss i hia]; simp [fZ, hiZ]
          rw [real_inner_smul_left, hga_i, mul_one]
          dsimp only [wa, ca]
          rw [sum_inner]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hka' : a ∉ Set.range (C.facets k) := (Finset.mem_filter.mp hk).2
          obtain ⟨ak, hakZ, bk, hbkN, hmiss⟩ := hfacet_split k
          have hak_eq : ak = a := by
            rcases (hmiss a).mp hka' with rfl | h_eq
            · rfl
            · exact False.elim ((Finset.mem_filter.mp hbkN).2
                (by rw [← h_eq]; exact (Finset.mem_filter.mp haZ).2))
          have hi_mem : i ∈ Set.range (C.facets k) := by
            by_contra hnot
            rcases (hmiss i).mp hnot with h1 | h2
            · exact hia (h1.trans hak_eq)
            · exact (Finset.mem_filter.mp hbkN).2
                (by rw [← h2]; exact (Finset.mem_filter.mp hiZ).2)
          obtain ⟨j, hj⟩ := hi_mem
          have h1 := coneDet_add_smul C 0 x₁ 1 k
          have h2 := coneDet_add_smul C 0 (V (C.facets k j)) 1 k
          rw [zero_add, one_smul] at h1 h2
          rw [coneDet_eq_zero_of_mem_facets] at h2
          rw [← hj, real_inner_comm, inner_sub_left]; linarith
        · have hiN : i ∈ N :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
              hiZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
          have hga_i : ⟪ga, V i - x₁⟫ = 0 := by
            rw [hk_inner a haZ ka hka_miss i hia]; simp [fZ, hiZ]
          rw [real_inner_smul_left, hga_i, mul_zero]
          rw [real_inner_comm]
          have hsum_ridge : ⟪V i - x₁, wa⟫ =
              ∑ p ∈ (Fa a ×ˢ (Finset.univ : Finset (Fin (d' + 1)))),
                (-1 : ℝ) ^ (p.2 : ℕ) * (ridgeMatrix C x₁ (V i - x₁) p.1 p.2).det := by
            dsimp only [wa]
            rw [inner_sum]
            simp_rw [inner_baseCofactor_eq_sum_ridgeDet C x₁ (V i - x₁)]
            rw [Finset.sum_product]
          rw [hsum_ridge]
          let PN := (Fa a ×ˢ (Finset.univ : Finset (Fin (d' + 1)))).filter
            (fun p : Fin C.numFacets × Fin (d' + 1) ↦ C.facets p.1 p.2 ∈ N)
          let PZ := (Fa a ×ˢ (Finset.univ : Finset (Fin (d' + 1)))).filter
            (fun p : Fin C.numFacets × Fin (d' + 1) ↦ C.facets p.1 p.2 ∉ N)
          have hsplit :
              ∑ p ∈ (Fa a ×ˢ (Finset.univ : Finset (Fin (d' + 1)))),
                (-1 : ℝ) ^ (p.2 : ℕ) * (ridgeMatrix C x₁ (V i - x₁) p.1 p.2).det =
              (∑ p ∈ PN, (-1 : ℝ) ^ (p.2 : ℕ) * (ridgeMatrix C x₁ (V i - x₁) p.1 p.2).det) +
              (∑ p ∈ PZ, (-1 : ℝ) ^ (p.2 : ℕ) * (ridgeMatrix C x₁ (V i - x₁) p.1 p.2).det) :=
            (Finset.sum_filter_add_sum_filter_not (Fa a ×ˢ Finset.univ)
              (fun p ↦ C.facets p.1 p.2 ∈ N) _).symm
          rw [hsplit]
          have hPN_zero : ∑ p ∈ PN,
              (-1 : ℝ) ^ (p.2 : ℕ) * (ridgeMatrix C x₁ (V i - x₁) p.1 p.2).det = 0 := by
            refine Finset.sum_involution (fun p _ ↦ C.partner p) ?_ ?_ ?_ ?_
            · intro p hp
              rw [ridgeDet_partner_eq_neg]
              linarith
            · intro p _ _ hpeq
              exact (partner_missed_mem hx₁ p.1 p.2).2 ⟨p.2, by rw [hpeq]⟩
            · intro p hp
              rw [Finset.mem_filter, Finset.mem_product] at hp
              rcases hp with ⟨⟨hkFa, _⟩, hkrN⟩
              have hka' : a ∉ Set.range (C.facets p.1) := (Finset.mem_filter.mp hkFa).2
              set q := C.partner p
              have hkr_miss : C.facets p.1 p.2 ∉ Set.range (C.facets q.1) :=
                (partner_missed_mem hx₁ p.1 p.2).2
              obtain ⟨aq, haqZ, bq, hbqN, hmiss_q⟩ := hfacet_split q.1
              have hbq_eq : bq = C.facets p.1 p.2 := by
                rcases (hmiss_q (C.facets p.1 p.2)).mp hkr_miss with h1 | h2
                · exact False.elim ((Finset.mem_filter.mp hkrN).2
                    (by rw [h1]; exact (Finset.mem_filter.mp haqZ).2))
                · exact h2.symm
              have hq_miss_a : a ∉ Set.range (C.facets q.1) := by
                rintro ⟨jq, hjq⟩
                have hjq_eq : jq = q.2 := by
                  by_contra hjq_ne
                  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hjq_ne
                  have hgl := C.partner_gluing q ((C.perm q).symm j')
                  simp only [Fin.cast_refl, id_eq,
                    show C.partner q = p from C.partner_involutive p,
                    Equiv.apply_symm_apply, hj', hjq] at hgl
                  exact hka' ⟨p.2.succAbove ((C.perm q).symm j'), hgl⟩
                have ha_new : C.facets q.1 q.2 = a := by rw [← hjq_eq]; exact hjq
                obtain ⟨ak, hakZ, bk, hbkN, hmiss_k⟩ := hfacet_split p.1
                have hak_eq : ak = a := by
                  rcases (hmiss_k a).mp hka' with rfl | h_eq
                  · rfl
                  · exact False.elim ((Finset.mem_filter.mp hbkN).2
                      (by rw [← h_eq]; exact (Finset.mem_filter.mp haZ).2))
                have hbk_in_q : bk ∉ Set.range (C.facets q.1) := by
                  rintro ⟨ju, hju⟩
                  have hju_ne : ju ≠ q.2 := fun h ↦ by
                    rw [h, ha_new] at hju
                    exact (Finset.mem_filter.mp hbkN).2
                      (by rw [← hju]; exact (Finset.mem_filter.mp haZ).2)
                  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hju_ne
                  have hgl := C.partner_gluing q ((C.perm q).symm j')
                  simp only [Fin.cast_refl, id_eq,
                    show C.partner q = p from C.partner_involutive p,
                    Equiv.apply_symm_apply, hj', hju] at hgl
                  exact ((hmiss_k bk).mpr (Or.inr rfl))
                    ⟨p.2.succAbove ((C.perm q).symm j'), hgl⟩
                have hbk_eq_bq : bk = bq := by
                  rcases (hmiss_q bk).mp hbk_in_q with h1 | h2
                  · exact False.elim ((Finset.mem_filter.mp hbkN).2
                      (by rw [h1]; exact (Finset.mem_filter.mp haqZ).2))
                  · exact h2
                have : bk = C.facets p.1 p.2 := hbk_eq_bq.trans hbq_eq
                exact ((hmiss_k bk).mpr (Or.inr rfl)) ⟨p.2, this.symm⟩
              have hq_mem_N : C.facets q.1 q.2 ∈ N := by
                by_contra hnot
                have hqz : C.facets q.1 q.2 ∈ Z :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by_contra fun hne0 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩)⟩
                obtain ⟨ak, hakZ, bk, hbkN, hmiss_k⟩ := hfacet_split p.1
                have hq_miss_k : C.facets q.1 q.2 ∉ Set.range (C.facets p.1) :=
                  (partner_missed_mem hx₁ p.1 p.2).1
                have hq_eq_ak : C.facets q.1 q.2 = ak := by
                  rcases (hmiss_k (C.facets q.1 q.2)).mp hq_miss_k with h1 | h2
                  · exact h1
                  · exact False.elim ((Finset.mem_filter.mp hbkN).2
                      (by rw [← h2]; exact (Finset.mem_filter.mp hqz).2))
                have hak_eq : ak = a := by
                  rcases (hmiss_k a).mp hka' with rfl | h_eq
                  · rfl
                  · exact False.elim ((Finset.mem_filter.mp hbkN).2
                      (by rw [← h_eq]; exact (Finset.mem_filter.mp haZ).2))
                exact hq_miss_a ⟨q.2, hq_eq_ak.trans hak_eq⟩
              rw [Finset.mem_filter, Finset.mem_product]
              exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_miss_a⟩, Finset.mem_univ _⟩,
                hq_mem_N⟩
            · intro p _; exact C.partner_involutive p
          have hPZ_zero : ∑ p ∈ PZ,
              (-1 : ℝ) ^ (p.2 : ℕ) * (ridgeMatrix C x₁ (V i - x₁) p.1 p.2).det = 0 := by
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            rw [Finset.mem_filter, Finset.mem_product] at hp
            rcases hp with ⟨⟨hkFa, _⟩, hkrnN⟩
            obtain ⟨ak, hakZ, bk, hbkN, hmiss_k⟩ := hfacet_split p.1
            let J := Finset.univ.filter (fun j : Fin d' ↦ C.facets p.1 (p.2.succAbove j) ∈ N)
            let I : Finset (Fin (d' + 1)) := insert 0 (J.image Fin.succ)
            have hJ_card : J.card = N.card - 1 := by
              have himg : J.image (fun j : Fin d' ↦ C.facets p.1 (p.2.succAbove j)) =
                  N.erase bk := by
                ext v
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase, J]
                constructor
                · rintro ⟨j, hjN, rfl⟩
                  refine ⟨fun h ↦ ((hmiss_k bk).mpr (Or.inr rfl)) ⟨_, h⟩, hjN⟩
                · rintro ⟨hvne, hvN⟩
                  have hv_mem : v ∈ Set.range (C.facets p.1) := by
                    by_contra hnot
                    rcases (hmiss_k v).mp hnot with rfl | rfl
                    · exact (Finset.mem_filter.mp hvN).2 (Finset.mem_filter.mp hakZ).2
                    · exact hvne rfl
                  obtain ⟨u, hu⟩ := hv_mem
                  have hur : u ≠ p.2 := fun h ↦ by rw [← h, hu] at hkrnN; exact hkrnN hvN
                  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hur
                  exact ⟨j, by rwa [hj, hu], by rw [hj, hu]⟩
              have hinj_j :
                  Function.Injective (fun j : Fin d' ↦ C.facets p.1 (p.2.succAbove j)) :=
                (facets_injective_of_mem_kernel hx₁ p.1).comp Fin.succAbove_right_injective
              rw [← Finset.card_erase_of_mem hbkN, ← himg,
                Finset.card_image_of_injective _ hinj_j]
            have hI_card : I.card = N.card := by
              have h0not : (0 : Fin (d' + 1)) ∉ J.image Fin.succ := by
                simp only [Finset.mem_image]
                rintro ⟨j, _, hj⟩
                exact Fin.succ_ne_zero j hj
              rw [Finset.card_insert_of_notMem h0not,
                Finset.card_image_of_injective _ (Fin.succ_injective d'), hJ_card]
              have hpos : 0 < N.card := Finset.Nonempty.card_pos ⟨n₀, hn₀⟩
              omega
            have hdet0 : (ridgeMatrix C x₁ (V i - x₁) p.1 p.2).det = 0 := by
              have hposN : 0 < N.card := Finset.Nonempty.card_pos ⟨n₀, hn₀⟩
              refine det_eq_zero_of_row_subset_finrank_lt _ I SN (by omega) fun row hrow ↦ ?_
              rcases Finset.mem_insert.mp hrow with rfl | hrow'
              · exact hVN_mem i hiN
              · obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp hrow'
                exact hVN_mem _ (Finset.mem_filter.mp hjJ).2
            rw [hdet0, mul_zero]
          rw [hPN_zero, hPZ_zero, add_zero]
      refine h_eq_of_inner fun i ↦ ?_
      by_cases hia : i = a
      · subst i
        have h0 : ∑ j : Fin (d' + 1 + 2), δ j *
            (⟪wa, V j - x₁⟫ - ⟪ca • ga, V j - x₁⟫) = 0 := by
          simp_rw [← inner_sub_left, ← real_inner_smul_right, ← inner_sum, hsum_δ_sub,
            inner_zero_right]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h0
        have hrest : ∑ j ∈ Finset.univ.erase a, δ j *
            (⟪wa, V j - x₁⟫ - ⟪ca • ga, V j - x₁⟫) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj_ne : j ≠ a := Finset.ne_of_mem_erase hj
            rw [hne_a j hj_ne, sub_self, mul_zero]
        rw [hrest, add_zero] at h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hδa_ne)
      · exact hne_a i hia
    rw [hsum_eq, h_wa_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hca_pos : 0 < ca := Finset.sum_pos (fun k _ ↦ mem_polytopeKernel_iff.mp hx₁ k) ⟨ka, hka⟩
    have ⟨z, hzZ, hza⟩ : ∃ z ∈ Z, z ≠ a := by
      obtain ⟨z₁, hz₁, z₂, hz₂, hne12⟩ := Finset.one_lt_card.mp hZ_two
      by_cases hz1 : z₁ = a
      · exact ⟨z₂, hz₂, hz1 ▸ hne12.symm⟩
      · exact ⟨z₁, hz₁, hz1⟩
    have hga_ne : ga ≠ 0 := fun h0 ↦ by
      have := hk_inner a haZ ka hka_miss z hza
      change ⟪ga, V z - x₁⟫ = fZ z at this
      rw [h0, inner_zero_left] at this
      simp [fZ, hzZ] at this
    exact mul_pos hca_pos (pow_pos (norm_pos_iff.mpr hga_ne) 2)
  let ak_fn : Fin C.numFacets → Fin (d' + 1 + 2) := fun k ↦ (hfacet_split k).choose
  have hak_mem : ∀ k : Fin C.numFacets, ak_fn k ∈ Z := fun k ↦ (hfacet_split k).choose_spec.1
  have hfib : ∀ a ∈ Z, Finset.univ.filter (fun k : Fin C.numFacets ↦ ak_fn k = a) = Fa a := by
    intro a haZ
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fa]
    constructor
    · rintro rfl
      have hs := (hfacet_split k).choose_spec.2.choose_spec.2 (ak_fn k)
      exact hs.mpr (Or.inl rfl)
    · intro hnot
      obtain ⟨hbkN, hmiss⟩ := (hfacet_split k).choose_spec.2.choose_spec
      rcases (hmiss a).mp hnot with h1 | h2
      · exact h1.symm
      · exact False.elim ((Finset.mem_filter.mp hbkN).2
          (by rw [← h2]; exact (Finset.mem_filter.mp haZ).2))
  have hsum_pos : 0 < ∑ k : Fin C.numFacets, ⟪baseCofactor C k, coneSimplexGrad C x₁ 0 fZ k⟫ := by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Z) (g := ak_fn)
      (fun k _ ↦ hak_mem k) (fun k ↦ ⟪baseCofactor C k, coneSimplexGrad C x₁ 0 fZ k⟫)
    rw [← hpart]
    have h_rewrite : ∑ a ∈ Z, ∑ k ∈ Finset.univ.filter (fun k ↦ ak_fn k = a),
          ⟪baseCofactor C k, coneSimplexGrad C x₁ 0 fZ k⟫ =
        ∑ a ∈ Z, ∑ k ∈ Fa a, ⟪baseCofactor C k, coneSimplexGrad C x₁ 0 fZ k⟫ :=
      Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr (hfib a ha) fun _ _ ↦ rfl
    rw [h_rewrite]
    let k₀ : Fin C.numFacets := ⟨0, C.numFacets_pos⟩
    have ha0_nonempty : (Fa (ak_fn k₀)).Nonempty := by
      refine ⟨k₀, ?_⟩
      rw [← hfib (ak_fn k₀) (hak_mem k₀)]
      simp
    refine Finset.sum_pos' (fun a ha ↦ ?_)
      ⟨ak_fn k₀, hak_mem k₀, hFa_pos _ (hak_mem k₀) ha0_nonempty⟩
    by_cases hne_a : (Fa a).Nonempty
    · exact (hFa_pos a ha hne_a).le
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_a
      rw [hne_a, Finset.sum_empty]
  have hsum_zero : ∑ k : Fin C.numFacets, ⟪baseCofactor C k, coneSimplexGrad C x₁ 0 fZ k⟫ = 0 := by
    have hval := hvalZ1
    rw [optStarPolytopeValue_def] at hval
    have hnum0 : ∑ k : Fin C.numFacets,
        ⟪baseCofactor C k, gradNum C x₁ 0 fZ k⟫ /
          ((Nat.factorial (d' + 1) : ℝ) * coneDet C x₁ k) = 0 := by
      have hdiv := div_eq_zero_iff.mp hval
      exact hdiv.resolve_right (polytopeWeightSum_pos hx₁).ne'
    have hterm : ∀ k : Fin C.numFacets,
        ⟪baseCofactor C k, gradNum C x₁ 0 fZ k⟫ /
          ((Nat.factorial (d' + 1) : ℝ) * coneDet C x₁ k) =
        ⟪baseCofactor C k, coneSimplexGrad C x₁ 0 fZ k⟫ / (Nat.factorial (d' + 1) : ℝ) := by
      intro k
      have hdk := (mem_polytopeKernel_iff.mp hx₁ k).ne'
      have hg : gradNum C x₁ 0 fZ k = coneDet C x₁ k • coneSimplexGrad C x₁ 0 fZ k := by
        rw [coneSimplexGrad_def, smul_smul, mul_inv_cancel₀ hdk, one_smul]
      rw [hg, real_inner_smul_right]
      have hdf : (Nat.factorial (d' + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hdk, hdf]
    simp_rw [hterm, ← Finset.sum_div] at hnum0
    have hdf : (Nat.factorial (d' + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (div_eq_zero_iff.mp hnum0).resolve_right hdf
  linarith

/-- Uniqueness of the optimal star-triangulation center on `(d + 2)`-polytopes in arbitrary
dimension `d ≥ 2`: under the same convex `(d + 2)`-polytope hypotheses as
`strictConvexOn_optStarPolytopeEnergy`, for every non-affine boundary datum `f`,
`optStarPolytopeEnergy C · f` has at most one global minimizer in `polytopeKernel C`. -/
theorem unique_min_optStarPolytopeEnergy_of_nonAffine {d : ℕ} [NeZero d]
    {V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)} (C : BoundaryCycle d V)
    (hspan : affineSpan ℝ (Set.range V) = ⊤)
    (hconv : ∀ (i : Fin (d + 2)) (k : Fin C.numFacets), 0 ≤ coneDet C (V i) k)
    (hconn : IsConnectedCycle C)
    (hker : polytopeKernel C ⊆ convexHull ℝ (Set.range V))
    (hused : ∀ i : Fin (d + 2), ∃ k : Fin C.numFacets, i ∈ Set.range (C.facets k))
    {f : Fin (d + 2) → ℝ} (hf : WithLp.toLp 2 f ∉ affineSubspaceHD d V)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x₁ ∈ polytopeKernel C) (hx₂ : x₂ ∈ polytopeKernel C)
    (hmin₁ : IsMinOn (fun x ↦ optStarPolytopeEnergy C x f) (polytopeKernel C) x₁)
    (hmin₂ : IsMinOn (fun x ↦ optStarPolytopeEnergy C x f) (polytopeKernel C) x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hsc := strictConvexOn_optStarPolytopeEnergy C hspan hconv hconn hker hused hf
  have hxm : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ polytopeKernel C :=
    convex_polytopeKernel C hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt := hsc.2 hx₁ hx₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 : optStarPolytopeEnergy C x₁ f ≤
      optStarPolytopeEnergy C ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) f :=
    hmin₁ hxm
  have hle2 : optStarPolytopeEnergy C x₁ f ≤ optStarPolytopeEnergy C x₂ f := hmin₁ hx₂
  have hle3 : optStarPolytopeEnergy C x₂ f ≤ optStarPolytopeEnergy C x₁ f := hmin₂ hx₁
  simp only [smul_eq_mul] at hlt
  linarith

end Papers.arxiv_2609_00917
