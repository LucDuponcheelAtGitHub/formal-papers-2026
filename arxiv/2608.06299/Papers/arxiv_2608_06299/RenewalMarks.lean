module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanghoon Kwon, "Exact renewal laws for
   minimal common-denominator profiles in simultaneous Laurent-series approximation",
   arXiv:2608.06299 (v1), https://arxiv.org/abs/2608.06299. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06299.Plateaux

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Renewal Marks, Uniform Law, and Sequence Independence

This module proves that the projective renewal marks
$\Xi_j = [\rho_{S_j - 1}^{(r)}] \in \mathbb{P}^{r-1}(\mathbb{F}_q)$ ($j \ge 1$) are mutually
independent, uniformly distributed on $\mathbb{P}^{r-1}(\mathbb{F}_q)$, and independent as an
entire sequence $(\Xi_{k+1})_{k \ge 0}$ from the inter-renewal plateau-length sequence
$(H_{k+1})_{k \ge 0}$, and records that $\mathbb{P}^0(F)$ has cardinality $1$ for $r = 1$, adapted
from Sanghoon Kwon, *Exact Renewal Laws for Minimal Common-Denominator Profiles in Simultaneous
Laurent-Series Approximation* (`arXiv:2608.06299v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Projective mark cylinder and marginal uniform probabilities**:
  `haarProd_renewalMark_cylinder` and `haarProd_renewalMark_eq`.
- **Mutual independence, uniform law, and full sequence independence**:
  `iIndepFun_renewalMark_prod_plateauLen`, `iIndepFun_renewalMark`, `hasLaw_renewalMark`,
  `identDistrib_renewalMark`, and `indepFun_renewalMark_plateauLen`.
- **One-series projective space ($r = 1$)**: `subsingleton_projectivization_fin_one` and
  `natCard_projectivization_fin_one`.

## Source correspondence (`arXiv:2608.06299v1`)

- Section 4 (`\label{cor:plateaux}`): i.i.d. uniformity of the projective renewal marks
  $\Xi_1, \Xi_2, \dots \in \mathbb{P}^{r-1}(\mathbb{F}_q)$ (`haarProd_renewalMark_cylinder`,
  `haarProd_renewalMark_eq`, `iIndepFun_renewalMark`, `hasLaw_renewalMark`,
  `identDistrib_renewalMark`), full independence between $(\Xi_j)_{j \ge 1}$ and $(H_j)_{j \ge 1}$
  (`iIndepFun_renewalMark_prod_plateauLen`, `indepFun_renewalMark_plateauLen`), and one-element
  projective space for $r = 1$ (`subsingleton_projectivization_fin_one`,
  `natCard_projectivization_fin_one`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_06299

section RenewalMarkLaws

private theorem measure_eq_inter_of_compl_null {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s t : Set Ω) (ht : μ tᶜ = 0) : μ s = μ (s ∩ t) := by
  refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
  have hsub : s ⊆ (s ∩ t) ∪ tᶜ := by
    intro x hx
    by_cases hxt : x ∈ t
    · exact Or.inl ⟨hx, hxt⟩
    · exact Or.inr hxt
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [ht]))

private theorem measurableSet_renewalMark_eq {F : Type*} [Field F] [Finite F] {r : ℕ}
    (hr : 1 ≤ r) (j : ℕ) (ξ : Projectivization F (Fin r → F)) :
    MeasurableSet
      {α : Fin r → LaurentSeries.FracIdeal F | renewalMark hr (toLaurentVec α) j = ξ} := by
  let _ : MeasurableSpace F := ⊤
  have _ : DiscreteMeasurableSpace F := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin r → F) := discreteMeasurableSpace_fin_pi r
  exact measurable_renewalMark (F := F) hr j (t := {ξ}) MeasurableSet.of_discrete

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

private theorem tsum_geom_jumpProb (hr : 1 ≤ r) :
    (∑' d : ℕ, (1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
      (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ d) = 1 := by
  have hq_gt_one : 1 < Fintype.card F := Fintype.one_lt_card
  have hinv_lt_one : ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr (by exact_mod_cast one_lt_pow₀ hq_gt_one (by omega))
  have h1_sub_ne_zero : 1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ ≠ 0 :=
    (tsub_pos_iff_lt.mpr hinv_lt_one).ne'
  have h1_sub_ne_top : 1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.mul_inv_cancel h1_sub_ne_zero h1_sub_ne_top]

/-- For $r \ge 1$, the projective renewal marks $(\Xi_1, \dots, \Xi_m)$ have uniform product
cylinder probabilities $(\#\mathbb{P}^{r-1}(\mathbb{F}_q))^{-m}$. -/
theorem haarProd_renewalMark_cylinder (hr : 1 ≤ r) (m : ℕ)
    (ξ : Fin m → Projectivization F (Fin r → F)) :
    haarProd F r
        {α | ∀ k : Fin m, renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} =
      ((Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹) ^ m := by
  have hae : haarProd F r
      ({α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin m, 1 ≤ plateauLen (toLaurentVec α) (k.1 + 1)}ᶜ) = 0 := by
    have hcompl : ({α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin m, 1 ≤ plateauLen (toLaurentVec α) (k.1 + 1)}ᶜ) =
        ⋃ k : Fin m, {α | plateauLen (toLaurentVec α) (k.1 + 1) = 0} := by
      ext α; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Nat.lt_one_iff,
        Set.mem_iUnion]
    rw [hcompl]
    exact measure_iUnion_null fun k ↦ haarProd_plateauLen_eq_zero hr (Nat.le_add_left 1 k.1)
  rw [measure_eq_inter_of_compl_null _ _ hae]
  have hunion : {α : Fin r → LaurentSeries.FracIdeal F |
      ∀ k : Fin m, renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} ∩
      {α | ∀ k : Fin m, 1 ≤ plateauLen (toLaurentVec α) (k.1 + 1)} =
      ⋃ u : Fin m → ℕ, {α | ∀ k : Fin m,
        plateauLen (toLaurentVec α) (k.1 + 1) = u k + 1 ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} := by
    ext α
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun ⟨hξ, hpos⟩ ↦ ⟨fun k ↦ plateauLen (toLaurentVec α) (k.1 + 1) - 1, fun k ↦
      ⟨by dsimp only; have := hpos k; omega, hξ k⟩⟩, fun ⟨u, hu⟩ ↦ ⟨fun k ↦ (hu k).2, fun k ↦ by
        have := (hu k).1; omega⟩⟩
  have hdisj : Pairwise fun u₁ u₂ : Fin m → ℕ ↦ Disjoint
      {α : Fin r → LaurentSeries.FracIdeal F | ∀ k : Fin m,
        plateauLen (toLaurentVec α) (k.1 + 1) = u₁ k + 1 ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k}
      {α | ∀ k : Fin m,
        plateauLen (toLaurentVec α) (k.1 + 1) = u₂ k + 1 ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} := by
    intro u₁ u₂ hne
    refine Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (funext fun k ↦ ?_)
    have e₁ := (h₁ k).1; have e₂ := (h₂ k).1; omega
  have hmeas : ∀ u : Fin m → ℕ, MeasurableSet
      {α : Fin r → LaurentSeries.FracIdeal F | ∀ k : Fin m,
        plateauLen (toLaurentVec α) (k.1 + 1) = u k + 1 ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} := by
    intro u
    have hi : {α : Fin r → LaurentSeries.FracIdeal F | ∀ k : Fin m,
        plateauLen (toLaurentVec α) (k.1 + 1) = u k + 1 ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} =
        ⋂ k : Fin m, ({α | plateauLen (toLaurentVec α) (k.1 + 1) = u k + 1} ∩
          {α | renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k}) := by
      ext α; simp
    rw [hi]
    exact MeasurableSet.iInter fun k ↦
      (measurable_plateauLen (k.1 + 1) (measurableSet_singleton _)).inter
        (measurableSet_renewalMark_eq hr (k.1 + 1) (ξ k))
  have hstep : ∀ (n : ℕ),
      (∑' u : Fin n → ℕ, ∏ i : Fin n,
        ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
          (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ u i)) = 1 := by
    intro n
    induction n with
    | zero =>
      rw [tsum_eq_single (fun _ ↦ 0)]
      · simp
      · intro u hu
        exact absurd (Subsingleton.elim u (fun _ ↦ 0)) hu
    | succ n ih =>
      let e : (Fin n → ℕ) × ℕ ≃ (Fin (n + 1) → ℕ) :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2
          invFun := fun f ↦ (fun i ↦ f (Fin.castSucc i), f (Fin.last n))
          left_inv := fun ⟨f, x⟩ ↦ Prod.ext
            (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℕ) x f i)
            (Fin.snoc_last (α := fun _ ↦ ℕ) x f)
          right_inv := fun f ↦ funext fun i ↦ Fin.lastCases
            (Fin.snoc_last (α := fun _ ↦ ℕ) _ _)
            (fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ ℕ) _ _ j) i }
      rw [← e.tsum_eq]
      simp_rw [show ∀ p : (Fin n → ℕ) × ℕ, e p = Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2 from fun _ ↦ rfl,
        Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rw [tsum_prod (f := fun (u : Fin n → ℕ) (d : ℕ) ↦
        (∏ x : Fin n, ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
          (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ u x)) *
        ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) * (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ d)),
        tsum_congr fun _ ↦ by rw [ENNReal.tsum_mul_left, tsum_geom_jumpProb (F := F) hr, mul_one]]
      exact ih
  rw [hunion, measure_iUnion hdisj hmeas]
  have hterm : ∀ u : Fin m → ℕ,
      haarProd F r {α | ∀ k : Fin m,
        plateauLen (toLaurentVec α) (k.1 + 1) = u k + 1 ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} =
      (∏ k : Fin m, ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
        (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ u k)) *
      ((Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹) ^ m := by
    intro u
    rw [haarProd_plateauLen_renewalMark_cylinder hr m (fun k ↦ u k + 1)
      (fun k ↦ Nat.le_add_left 1 (u k)) ξ, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    simp_rw [Nat.add_sub_cancel]
  simp_rw [hterm, ENNReal.tsum_mul_right, hstep m, one_mul]

/-- Unconditional uniform point mass
$\mathbb{P}(\Xi_j = \xi) = (\#\mathbb{P}^{r-1}(\mathbb{F}_q))^{-1}$ for $r \ge 1$ and $j \ge 1$. -/
theorem haarProd_renewalMark_eq {j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j)
    (ξ : Projectivization F (Fin r → F)) :
    haarProd F r {α | renewalMark hr (toLaurentVec α) j = ξ} =
      (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
  classical
  let _ : Fintype (Projectivization F (Fin r → F)) :=
    Fintype.ofFinite (Projectivization F (Fin r → F))
  have hunion : {α : Fin r → LaurentSeries.FracIdeal F |
      renewalMark hr (toLaurentVec α) (k + 1) = ξ} =
      ⋃ ζ ∈ (Finset.univ : Finset (Fin k → Projectivization F (Fin r → F))),
        {α | ∀ i : Fin (k + 1),
          renewalMark hr (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) ζ ξ i} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    refine ⟨fun hξ ↦ ⟨fun i ↦ renewalMark hr (toLaurentVec α) (i.1 + 1), fun i ↦ ?_⟩,
      fun ⟨ζ, hζ⟩ ↦ by simpa [Fin.snoc_last] using hζ (Fin.last k)⟩
    refine Fin.lastCases (by simpa [Fin.snoc_last] using hξ)
      (fun _ ↦ by simp [Fin.snoc_castSucc]) i
  have hdisj : ((Finset.univ : Finset (Fin k → Projectivization F (Fin r → F))) :
      Set (Fin k → Projectivization F (Fin r → F))).PairwiseDisjoint
      (fun ζ ↦ {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ i : Fin (k + 1),
          renewalMark hr (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) ζ ξ i}) := by
    intro ζ₁ _ ζ₂ _ hne
    refine Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (funext fun i ↦ ?_)
    have e₁ := h₁ (Fin.castSucc i); simp only [Fin.val_castSucc, Fin.snoc_castSucc] at e₁
    have e₂ := h₂ (Fin.castSucc i); simp only [Fin.val_castSucc, Fin.snoc_castSucc] at e₂
    exact e₁.symm.trans e₂
  have hmeas : ∀ ζ : Fin k → Projectivization F (Fin r → F),
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ i : Fin (k + 1),
          renewalMark hr (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) ζ ξ i} := by
    intro ζ
    have hi : {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ i : Fin (k + 1),
          renewalMark hr (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) ζ ξ i} =
        ⋂ i : Fin (k + 1),
          {α | renewalMark hr (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) ζ ξ i} := by
      ext α; simp
    rw [hi]
    exact MeasurableSet.iInter fun i ↦ measurableSet_renewalMark_eq hr (i.1 + 1) _
  have hpcard_pos : 0 < Nat.card (Projectivization F (Fin r → F)) :=
    natCard_projectivization_pos (F := F) hr
  have hcard_univ : (Finset.univ : Finset (Fin k → Projectivization F (Fin r → F))).card =
      Nat.card (Projectivization F (Fin r → F)) ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_eq_nat_card]
  rw [hunion, measure_biUnion_finset hdisj (fun ζ _ ↦ hmeas ζ)]
  simp_rw [haarProd_renewalMark_cylinder hr (k + 1), Finset.sum_const, nsmul_eq_mul,
    hcard_univ, Nat.cast_pow]
  rw [pow_succ, ← mul_assoc, ← ENNReal.inv_pow,
    ENNReal.mul_inv_cancel (pow_ne_zero k (by positivity))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)), one_mul]

private theorem haarProd_mark_and_plateauLen_eq {j h : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j)
    (ξ : Projectivization F (Fin r → F)) :
    haarProd F r
        {α | renewalMark hr (toLaurentVec α) j = ξ ∧
          plateauLen (toLaurentVec α) j = h} =
      haarProd F r {α | renewalMark hr (toLaurentVec α) j = ξ} *
        haarProd F r {α | plateauLen (toLaurentVec α) j = h} := by
  cases h with
  | zero =>
    have hlhs : haarProd F r
        {α | renewalMark hr (toLaurentVec α) j = ξ ∧
          plateauLen (toLaurentVec α) j = 0} = 0 :=
      measure_mono_null (fun _ hall ↦ hall.2) (haarProd_plateauLen_eq_zero hr hj)
    rw [hlhs, haarProd_plateauLen_eq_zero hr hj, mul_zero]
  | succ d =>
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    classical
    let _ : Fintype (Projectivization F (Fin r → F)) :=
      Fintype.ofFinite (Projectivization F (Fin r → F))
    have hae : haarProd F r
        ({α : Fin r → LaurentSeries.FracIdeal F |
          ∀ i : Fin k, 1 ≤ plateauLen (toLaurentVec α) (i.1 + 1)}ᶜ) = 0 := by
      have hcompl : ({α : Fin r → LaurentSeries.FracIdeal F |
          ∀ i : Fin k, 1 ≤ plateauLen (toLaurentVec α) (i.1 + 1)}ᶜ) =
          ⋃ i : Fin k, {α | plateauLen (toLaurentVec α) (i.1 + 1) = 0} := by
        ext α; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
          Nat.lt_one_iff, Set.mem_iUnion]
      rw [hcompl]
      exact measure_iUnion_null fun i ↦ haarProd_plateauLen_eq_zero hr (Nat.le_add_left 1 i.1)
    rw [measure_eq_inter_of_compl_null _ _ hae]
    let Idx := (Fin k → ℕ) × (Fin k → Projectivization F (Fin r → F))
    have hunion : {α : Fin r → LaurentSeries.FracIdeal F |
        renewalMark hr (toLaurentVec α) (k + 1) = ξ ∧
          plateauLen (toLaurentVec α) (k + 1) = d + 1} ∩
        {α | ∀ i : Fin k, 1 ≤ plateauLen (toLaurentVec α) (i.1 + 1)} =
        ⋃ p : Idx, {α | ∀ i : Fin (k + 1),
          plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ p.1 i + 1) (d + 1) i ∧
            renewalMark hr (toLaurentVec α) (i.1 + 1) =
              Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) p.2 ξ i} := by
      ext α
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Idx]
      constructor
      · rintro ⟨⟨hξ, hd⟩, hpos⟩
        refine ⟨(fun i ↦ plateauLen (toLaurentVec α) (i.1 + 1) - 1,
          fun i ↦ renewalMark hr (toLaurentVec α) (i.1 + 1)), fun i ↦ ?_⟩
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp [Fin.snoc_last, hd, hξ]
        · have hi' := hpos i'
          simp only [Fin.val_castSucc, Fin.snoc_castSucc, and_true]; omega
      · rintro ⟨p, hp⟩
        refine ⟨⟨?_, ?_⟩, fun i' ↦ ?_⟩
        · simpa [Fin.snoc_last] using (hp (Fin.last k)).2
        · simpa [Fin.snoc_last] using (hp (Fin.last k)).1
        · have hi' := (hp (Fin.castSucc i')).1
          simp only [Fin.val_castSucc, Fin.snoc_castSucc] at hi'; omega
    have hdisj : Pairwise fun p₁ p₂ : Idx ↦ Disjoint
        {α : Fin r → LaurentSeries.FracIdeal F | ∀ i : Fin (k + 1),
          plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ p₁.1 i + 1) (d + 1) i ∧
            renewalMark hr (toLaurentVec α) (i.1 + 1) =
              Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) p₁.2 ξ i}
        {α | ∀ i : Fin (k + 1),
          plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ p₂.1 i + 1) (d + 1) i ∧
            renewalMark hr (toLaurentVec α) (i.1 + 1) =
              Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) p₂.2 ξ i} := by
      intro p₁ p₂ hne
      refine Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (Prod.ext (funext fun i ↦ ?_)
        (funext fun i ↦ ?_))
      · have e₁ := (h₁ (Fin.castSucc i)).1; simp only [Fin.val_castSucc, Fin.snoc_castSucc] at e₁
        have e₂ := (h₂ (Fin.castSucc i)).1; simp only [Fin.val_castSucc, Fin.snoc_castSucc] at e₂
        omega
      · have e₁ := (h₁ (Fin.castSucc i)).2; simp only [Fin.val_castSucc, Fin.snoc_castSucc] at e₁
        have e₂ := (h₂ (Fin.castSucc i)).2; simp only [Fin.val_castSucc, Fin.snoc_castSucc] at e₂
        exact e₁.symm.trans e₂
    have hmeas : ∀ p : Idx, MeasurableSet
        {α : Fin r → LaurentSeries.FracIdeal F | ∀ i : Fin (k + 1),
          plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ p.1 i + 1) (d + 1) i ∧
            renewalMark hr (toLaurentVec α) (i.1 + 1) =
              Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) p.2 ξ i} := by
      intro p
      have hi : {α : Fin r → LaurentSeries.FracIdeal F | ∀ i : Fin (k + 1),
          plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ p.1 i + 1) (d + 1) i ∧
            renewalMark hr (toLaurentVec α) (i.1 + 1) =
              Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) p.2 ξ i} =
          ⋂ i : Fin (k + 1),
            ({α | plateauLen (toLaurentVec α) (i.1 + 1) =
                Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ p.1 i + 1) (d + 1) i} ∩
              {α | renewalMark hr (toLaurentVec α) (i.1 + 1) =
                Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) p.2 ξ i}) := by
        ext α; simp
      rw [hi]
      exact MeasurableSet.iInter fun i ↦
        (measurable_plateauLen (i.1 + 1) (measurableSet_singleton _)).inter
          (measurableSet_renewalMark_eq hr (i.1 + 1) _)
    rw [hunion, measure_iUnion hdisj hmeas,
      haarProd_renewalMark_eq hr (Nat.le_add_left 1 k) ξ,
      haarProd_plateauLen_eq hr (Nat.le_add_left 1 k) (Nat.le_add_left 1 d),
      Nat.add_sub_cancel]
    have hterm : ∀ p : Idx,
        haarProd F r {α | ∀ i : Fin (k + 1),
          plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ p.1 i + 1) (d + 1) i ∧
            renewalMark hr (toLaurentVec α) (i.1 + 1) =
              Fin.snoc (α := fun _ ↦ Projectivization F (Fin r → F)) p.2 ξ i} =
        haarProd F r {α | ∀ i : Fin k,
          plateauLen (toLaurentVec α) (i.1 + 1) = p.1 i + 1 ∧
            renewalMark hr (toLaurentVec α) (i.1 + 1) = p.2 i} *
        ((Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹ *
          ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
            (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ d)) := by
      intro p
      rw [haarProd_plateauLen_renewalMark_cylinder hr (k + 1) _ (fun i ↦ by
        refine Fin.lastCases (by simp) (fun _ ↦ by simp) i) _,
        haarProd_plateauLen_renewalMark_cylinder hr k (fun i ↦ p.1 i + 1)
          (fun i ↦ Nat.le_add_left 1 (p.1 i)) p.2, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.add_sub_cancel]
      ring
    simp_rw [hterm, ENNReal.tsum_mul_right]
    have htotal : (∑' p : Idx, haarProd F r {α | ∀ i : Fin k,
        plateauLen (toLaurentVec α) (i.1 + 1) = p.1 i + 1 ∧
          renewalMark hr (toLaurentVec α) (i.1 + 1) = p.2 i}) = 1 := by
      have hdisj_k : Pairwise fun p₁ p₂ : Idx ↦ Disjoint
          {α : Fin r → LaurentSeries.FracIdeal F | ∀ i : Fin k,
            plateauLen (toLaurentVec α) (i.1 + 1) = p₁.1 i + 1 ∧
              renewalMark hr (toLaurentVec α) (i.1 + 1) = p₁.2 i}
          {α | ∀ i : Fin k,
            plateauLen (toLaurentVec α) (i.1 + 1) = p₂.1 i + 1 ∧
              renewalMark hr (toLaurentVec α) (i.1 + 1) = p₂.2 i} := by
        intro p₁ p₂ hne
        refine Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (Prod.ext (funext fun i ↦ ?_)
          (funext fun i ↦ ?_))
        · have e₁ := (h₁ i).1; have e₂ := (h₂ i).1; omega
        · exact (h₁ i).2.symm.trans (h₂ i).2
      have hmeas_k : ∀ p : Idx, MeasurableSet
          {α : Fin r → LaurentSeries.FracIdeal F | ∀ i : Fin k,
            plateauLen (toLaurentVec α) (i.1 + 1) = p.1 i + 1 ∧
              renewalMark hr (toLaurentVec α) (i.1 + 1) = p.2 i} := by
        intro p
        have hi : {α : Fin r → LaurentSeries.FracIdeal F | ∀ i : Fin k,
            plateauLen (toLaurentVec α) (i.1 + 1) = p.1 i + 1 ∧
              renewalMark hr (toLaurentVec α) (i.1 + 1) = p.2 i} =
            ⋂ i : Fin k, ({α | plateauLen (toLaurentVec α) (i.1 + 1) = p.1 i + 1} ∩
              {α | renewalMark hr (toLaurentVec α) (i.1 + 1) = p.2 i}) := by
          ext α; simp
        rw [hi]
        exact MeasurableSet.iInter fun i ↦
          (measurable_plateauLen (i.1 + 1) (measurableSet_singleton _)).inter
            (measurableSet_renewalMark_eq hr (i.1 + 1) _)
      rw [← measure_iUnion hdisj_k hmeas_k]
      have hunion_k : (⋃ p : Idx, {α : Fin r → LaurentSeries.FracIdeal F | ∀ i : Fin k,
          plateauLen (toLaurentVec α) (i.1 + 1) = p.1 i + 1 ∧
            renewalMark hr (toLaurentVec α) (i.1 + 1) = p.2 i}) =
          {α | ∀ i : Fin k, 1 ≤ plateauLen (toLaurentVec α) (i.1 + 1)} := by
        ext α
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Idx]
        exact ⟨fun ⟨p, hp⟩ i ↦ by have := (hp i).1; omega,
          fun hpos ↦ ⟨(fun i ↦ plateauLen (toLaurentVec α) (i.1 + 1) - 1,
            fun i ↦ renewalMark hr (toLaurentVec α) (i.1 + 1)), fun i ↦
              ⟨by dsimp only; have := hpos i; omega, rfl⟩⟩⟩
      rw [hunion_k, ← Set.univ_inter {α | ∀ i : Fin k, 1 ≤ plateauLen (toLaurentVec α) (i.1 + 1)},
        ← measure_eq_inter_of_compl_null Set.univ _ hae, measure_univ]
    rw [htotal, one_mul]

/-- Mutual independence of the renewal pairs $((\Xi_{k+1}, H_{k+1}))_{k \ge 0}$ under
`haarProd F r` (for $r \ge 1$). -/
theorem iIndepFun_renewalMark_prod_plateauLen [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (hr : 1 ≤ r) :
    iIndepFun (fun (k : ℕ) α ↦
      (renewalMark hr (toLaurentVec α) (k + 1), plateauLen (toLaurentVec α) (k + 1)))
      (haarProd F r) := by
  have _ : DiscreteMeasurableSpace (Fin r → F) := discreteMeasurableSpace_fin_pi r
  have _ : Countable (Projectivization F (Fin r → F)) := Finite.to_countable
  refine iIndepFun_of_cylinder_countable _
    (fun k ↦ (measurable_renewalMark hr (k + 1)).prodMk (measurable_plateauLen (k + 1)))
    fun M p ↦ ?_
  by_cases hh : ∀ k : Fin M, 1 ≤ (p k).2
  · have heq : {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin M, (renewalMark hr (toLaurentVec α) (k.1 + 1),
          plateauLen (toLaurentVec α) (k.1 + 1)) = p k} =
        {α | ∀ k : Fin M, plateauLen (toLaurentVec α) (k.1 + 1) = (p k).2 ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = (p k).1} := by
      ext α; simp only [Set.mem_ofPred_eq, Prod.ext_iff, and_comm]
    rw [heq, haarProd_plateauLen_renewalMark_cylinder hr M (fun k ↦ (p k).2) hh
      (fun k ↦ (p k).1)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk_eq : {α : Fin r → LaurentSeries.FracIdeal F |
        (renewalMark hr (toLaurentVec α) (k.1 + 1),
          plateauLen (toLaurentVec α) (k.1 + 1)) = p k} =
        {α | renewalMark hr (toLaurentVec α) (k.1 + 1) = (p k).1 ∧
          plateauLen (toLaurentVec α) (k.1 + 1) = (p k).2} := by
      ext α; simp only [Set.mem_ofPred_eq, Prod.ext_iff]
    rw [hk_eq, haarProd_mark_and_plateauLen_eq hr (Nat.le_add_left 1 k.1) (p k).1,
      haarProd_renewalMark_eq hr (Nat.le_add_left 1 k.1) (p k).1,
      haarProd_plateauLen_eq hr (Nat.le_add_left 1 k.1) (hh k)]
    ring
  · push Not at hh
    rcases hh with ⟨k₀, hk₀⟩
    have hk₀_zero : (p k₀).2 = 0 := by omega
    have hlhs : haarProd F r {α | ∀ k : Fin M,
        (renewalMark hr (toLaurentVec α) (k.1 + 1),
          plateauLen (toLaurentVec α) (k.1 + 1)) = p k} = 0 :=
      measure_mono_null (fun _ hall ↦ hk₀_zero ▸ (Prod.ext_iff.mp (hall k₀)).2)
        (haarProd_plateauLen_eq_zero hr (Nat.le_add_left 1 k₀.1))
    rw [hlhs]; symm
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    exact measure_mono_null (fun _ hα ↦ hk₀_zero ▸ (Prod.ext_iff.mp hα).2)
      (haarProd_plateauLen_eq_zero hr (Nat.le_add_left 1 k₀.1))

/-- Mutual independence of the projective renewal marks $(\Xi_{k+1})_{k \ge 0}$ under
`haarProd F r` (for $r \ge 1$). -/
theorem iIndepFun_renewalMark [MeasurableSpace F] [DiscreteMeasurableSpace F] (hr : 1 ≤ r) :
    iIndepFun (fun (k : ℕ) α ↦ renewalMark hr (toLaurentVec α) (k + 1)) (haarProd F r) :=
  (iIndepFun_renewalMark_prod_plateauLen (F := F) hr).comp (fun _ ↦ Prod.fst)
    (fun _ ↦ measurable_fst)

/-- Each projective renewal mark $\Xi_j$ ($j \ge 1$, $r \ge 1$) is uniformly distributed on
$\mathbb{P}^{r-1}(\mathbb{F}_q)$ under `haarProd F r`. -/
theorem hasLaw_renewalMark [MeasurableSpace F] [DiscreteMeasurableSpace F] {j : ℕ}
    (hr : 1 ≤ r) (hj : 1 ≤ j) :
    HasLaw (fun α ↦ renewalMark hr (toLaurentVec α) j)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Projectivization F (Fin r → F))))
      (haarProd F r) := by
  have _ : DiscreteMeasurableSpace (Fin r → F) := discreteMeasurableSpace_fin_pi r
  have _ : Countable (Projectivization F (Fin r → F)) := Finite.to_countable
  have hm := measurable_renewalMark (F := F) hr j
  refine ⟨hm.aemeasurable, measure_eq_of_singleton_countable fun ξ ↦ ?_⟩
  classical
  let _ : Fintype (Projectivization F (Fin r → F)) :=
    Fintype.ofFinite (Projectivization F (Fin r → F))
  rw [Measure.map_apply hm MeasurableSet.of_discrete,
    ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_eq_nat_card, one_div]
  exact haarProd_renewalMark_eq hr hj ξ

/-- Identical distribution of any two projective renewal marks $\Xi_i$ and $\Xi_j$ ($i, j \ge 1$,
$r \ge 1$). -/
theorem identDistrib_renewalMark [MeasurableSpace F] [DiscreteMeasurableSpace F] {i j : ℕ}
    (hr : 1 ≤ r) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    IdentDistrib (fun α ↦ renewalMark hr (toLaurentVec α) i)
      (fun α ↦ renewalMark hr (toLaurentVec α) j) (haarProd F r) (haarProd F r) :=
  ⟨(measurable_renewalMark hr i).aemeasurable, (measurable_renewalMark hr j).aemeasurable,
    (hasLaw_renewalMark hr hi).map_eq.trans (hasLaw_renewalMark hr hj).map_eq.symm⟩

/-- Full independence between the entire sequence of projective renewal marks
$(\Xi_{k+1})_{k \ge 0}$ and the entire sequence of plateau lengths $(H_{k+1})_{k \ge 0}$ under
`haarProd F r` ($r \ge 1$). -/
theorem indepFun_renewalMark_plateauLen [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (hr : 1 ≤ r) :
    IndepFun (fun α (k : ℕ) ↦ renewalMark hr (toLaurentVec α) (k + 1))
      (fun α (k : ℕ) ↦ plateauLen (toLaurentVec α) (k + 1)) (haarProd F r) := by
  classical
  have _ : DiscreteMeasurableSpace (Fin r → F) := discreteMeasurableSpace_fin_pi r
  have _ : Countable (Projectivization F (Fin r → F)) := Finite.to_countable
  let Ξ : ℕ → (Fin r → LaurentSeries.FracIdeal F) → Projectivization F (Fin r → F) :=
    fun k α ↦ renewalMark hr (toLaurentVec α) (k + 1)
  let H : ℕ → (Fin r → LaurentSeries.FracIdeal F) → ℕ :=
    fun k α ↦ plateauLen (toLaurentVec α) (k + 1)
  let Z : ℕ → (Fin r → LaurentSeries.FracIdeal F) →
      Projectivization F (Fin r → F) × ℕ := fun k α ↦ (Ξ k α, H k α)
  have hZ := iIndepFun_renewalMark_prod_plateauLen (F := F) hr
  have hΞ := iIndepFun_renewalMark (F := F) hr
  have hH := iIndepFun_plateauLen (F := F) hr
  have hsingle_indep : ∀ (k : ℕ) (U : Set (Projectivization F (Fin r → F))) (V : Set ℕ),
      haarProd F r (Z k ⁻¹' (U ×ˢ V)) =
        haarProd F r (Ξ k ⁻¹' U) * haarProd F r (H k ⁻¹' V) := by
    intro k U V
    have hUV : Z k ⁻¹' (U ×ˢ V) =
        ⋃ p : ↥U × ↥V, {α | Ξ k α = p.1.1 ∧ H k α = p.2.1} := by
      ext α
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_iUnion, Set.mem_ofPred_eq, Prod.exists,
        Subtype.exists, exists_prop, Z]
      exact ⟨fun ⟨hU, hV⟩ ↦ ⟨_, hU, _, hV, rfl, rfl⟩,
        fun ⟨_, hU, _, hV, e₁, e₂⟩ ↦ ⟨e₁.symm ▸ hU, e₂.symm ▸ hV⟩⟩
    have hdisj : Pairwise fun p₁ p₂ : ↥U × ↥V ↦ Disjoint
        {α : Fin r → LaurentSeries.FracIdeal F | Ξ k α = p₁.1.1 ∧ H k α = p₁.2.1}
        {α | Ξ k α = p₂.1.1 ∧ H k α = p₂.2.1} := by
      intro p₁ p₂ hne
      refine Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Prod.ext
        (Subtype.ext (h₁.1.symm.trans h₂.1)) (Subtype.ext (h₁.2.symm.trans h₂.2)))
    have hmeas : ∀ p : ↥U × ↥V, MeasurableSet
        {α : Fin r → LaurentSeries.FracIdeal F | Ξ k α = p.1.1 ∧ H k α = p.2.1} :=
      fun p ↦ (measurable_renewalMark (F := F) hr (k + 1) (t := {p.1.1})
        MeasurableSet.of_discrete).inter
        (measurable_plateauLen (k + 1) (t := {p.2.1}) MeasurableSet.of_discrete)
    have hU_union : Ξ k ⁻¹' U = ⋃ x : ↥U, {α | Ξ k α = x.1} := by
      ext α; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists,
        exists_prop]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hx, heq⟩ ↦ heq ▸ hx⟩
    have hU_disj : Pairwise fun x₁ x₂ : ↥U ↦ Disjoint
        {α : Fin r → LaurentSeries.FracIdeal F | Ξ k α = x₁.1} {α | Ξ k α = x₂.1} :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ e₁ e₂ ↦ hne (Subtype.ext (e₁.symm.trans e₂))
    have hV_union : H k ⁻¹' V = ⋃ y : ↥V, {α | H k α = y.1} := by
      ext α; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists,
        exists_prop]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hy, heq⟩ ↦ heq ▸ hy⟩
    have hV_disj : Pairwise fun y₁ y₂ : ↥V ↦ Disjoint
        {α : Fin r → LaurentSeries.FracIdeal F | H k α = y₁.1} {α | H k α = y₂.1} :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ e₁ e₂ ↦ hne (Subtype.ext (e₁.symm.trans e₂))
    rw [hUV, measure_iUnion hdisj hmeas,
      tsum_congr fun p : ↥U × ↥V ↦
        haarProd_mark_and_plateauLen_eq (h := p.2.1) hr (Nat.le_add_left 1 k) p.1.1,
      tsum_prod (f := fun (x : ↥U) (y : ↥V) ↦
        haarProd F r {α | Ξ k α = x.1} * haarProd F r {α | H k α = y.1}),
      tsum_congr fun _ ↦ ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      ← measure_iUnion hU_disj (fun x ↦ measurable_renewalMark (F := F) hr (k + 1)
        (t := {x.1}) MeasurableSet.of_discrete), ← hU_union,
      ← measure_iUnion hV_disj (fun y ↦ measurable_plateauLen (k + 1)
        (t := {y.1}) MeasurableSet.of_discrete), ← hV_union]
  rw [IndepFun_iff_Indep]
  let m₁ : ℕ → MeasurableSpace (Fin r → LaurentSeries.FracIdeal F) :=
    fun k ↦ MeasurableSpace.comap (Ξ k) inferInstance
  let m₂ : ℕ → MeasurableSpace (Fin r → LaurentSeries.FracIdeal F) :=
    fun k ↦ MeasurableSpace.comap (H k) inferInstance
  have hcomap₁ : MeasurableSpace.comap (fun α k ↦ Ξ k α) MeasurableSpace.pi = ⨆ k, m₁ k := by
    rw [show (MeasurableSpace.pi :
        MeasurableSpace (ℕ → Projectivization F (Fin r → F))) =
        ⨆ k : ℕ, MeasurableSpace.comap (fun f ↦ f k) inferInstance from rfl,
      MeasurableSpace.comap_iSup]
    refine iSup_congr fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    rfl
  have hcomap₂ : MeasurableSpace.comap (fun α k ↦ H k α) MeasurableSpace.pi = ⨆ k, m₂ k := by
    rw [show (MeasurableSpace.pi : MeasurableSpace (ℕ → ℕ)) =
        ⨆ k : ℕ, MeasurableSpace.comap (fun f ↦ f k) inferInstance from rfl,
      MeasurableSpace.comap_iSup]
    refine iSup_congr fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [hcomap₁, hcomap₂]
  let π₁ := piiUnionInter (fun k ↦ {s | MeasurableSet[m₁ k] s}) Set.univ
  let π₂ := piiUnionInter (fun k ↦ {s | MeasurableSet[m₂ k] s}) Set.univ
  have hm₁_le : (⨆ k, m₁ k) ≤
      inferInstanceAs (MeasurableSpace (Fin r → LaurentSeries.FracIdeal F)) :=
    iSup_le fun k ↦ (measurable_renewalMark hr (k + 1)).comap_le
  have hm₂_le : (⨆ k, m₂ k) ≤
      inferInstanceAs (MeasurableSpace (Fin r → LaurentSeries.FracIdeal F)) :=
    iSup_le fun k ↦ (measurable_plateauLen (k + 1)).comap_le
  have hgen₁ : ⨆ k, m₁ k = MeasurableSpace.generateFrom π₁ := by
    simpa [π₁] using (generateFrom_piiUnionInter_measurableSet m₁ Set.univ).symm
  have hgen₂ : ⨆ k, m₂ k = MeasurableSpace.generateFrom π₂ := by
    simpa [π₂] using (generateFrom_piiUnionInter_measurableSet m₂ Set.univ).symm
  refine IndepSets.indep hm₁_le hm₂_le
    (isPiSystem_piiUnionInter _ (fun k ↦ @MeasurableSpace.isPiSystem_measurableSet _ (m₁ k)) _)
    (isPiSystem_piiUnionInter _ (fun k ↦ @MeasurableSpace.isPiSystem_measurableSet _ (m₂ k)) _)
    hgen₁ hgen₂ ?_
  rw [IndepSets_iff]
  rintro t₁ t₂ ⟨S₁, -, f₁, hf₁, rfl⟩ ⟨S₂, -, f₂, hf₂, rfl⟩
  choose U _ hU_eq using fun k (hk : k ∈ S₁) ↦ hf₁ k hk
  choose V _ hV_eq using fun k (hk : k ∈ S₂) ↦ hf₂ k hk
  let S := S₁ ∪ S₂
  let U' : ℕ → Set (Projectivization F (Fin r → F)) :=
    fun k ↦ if hk : k ∈ S₁ then U k hk else Set.univ
  let V' : ℕ → Set ℕ :=
    fun k ↦ if hk : k ∈ S₂ then V k hk else Set.univ
  have ht₁_eq : (⋂ k ∈ S₁, f₁ k) = ⋂ k ∈ S, Ξ k ⁻¹' U' k := by
    ext α; simp only [Set.mem_iInter, S, Finset.mem_union]
    constructor
    · intro h k _
      by_cases hk₁ : k ∈ S₁
      · simp only [U', hk₁, ↓reduceDIte]; rw [hU_eq k hk₁]; exact h k hk₁
      · simp [U', hk₁]
    · intro h k hk₁
      have hk := h k (Or.inl hk₁)
      simp only [U', hk₁, ↓reduceDIte] at hk
      rwa [hU_eq k hk₁] at hk
  have ht₂_eq : (⋂ k ∈ S₂, f₂ k) = ⋂ k ∈ S, H k ⁻¹' V' k := by
    ext α; simp only [Set.mem_iInter, S, Finset.mem_union]
    constructor
    · intro h k _
      by_cases hk₂ : k ∈ S₂
      · simp only [V', hk₂, ↓reduceDIte]; rw [hV_eq k hk₂]; exact h k hk₂
      · simp [V', hk₂]
    · intro h k hk₂
      have hk := h k (Or.inr hk₂)
      simp only [V', hk₂, ↓reduceDIte] at hk
      rwa [hV_eq k hk₂] at hk
  have hinter_Z : (⋂ k ∈ S, Ξ k ⁻¹' U' k) ∩ (⋂ k ∈ S, H k ⁻¹' V' k) =
      ⋂ k ∈ S, Z k ⁻¹' (U' k ×ˢ V' k) := by
    ext α; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Z]
    exact ⟨fun ⟨h₁, h₂⟩ k hk ↦ ⟨h₁ k hk, h₂ k hk⟩,
      fun h ↦ ⟨fun k hk ↦ (h k hk).1, fun k hk ↦ (h k hk).2⟩⟩
  rw [ht₁_eq, ht₂_eq, hinter_Z,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hZ) S (fun _ _ ↦ MeasurableSet.of_discrete),
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hΞ) S (fun _ _ ↦ MeasurableSet.of_discrete),
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hH) S (fun _ _ ↦ MeasurableSet.of_discrete),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ hsingle_indep k (U' k) (V' k)

end RenewalMarkLaws

section OneSeriesProjective

/-- For $r = 1$, the projective space $\mathbb{P}^0(F)$ has at most one element over any field
`F`. -/
theorem subsingleton_projectivization_fin_one (F : Type*) [Field F] :
    Subsingleton (Projectivization F (Fin 1 → F)) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using Projectivization.ind with | h v _ =>
  induction y using Projectivization.ind with | h w hw =>
  rw [Projectivization.mk_eq_mk_iff']
  have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by fin_cases i; exact h0)
  refine ⟨v 0 * (w 0)⁻¹, ?_⟩
  ext i; fin_cases i
  simp [mul_assoc, inv_mul_cancel₀ hw0]

/-- For $r = 1$, the projective space $\mathbb{P}^0(F)$ has cardinality $1$ over any field `F`. -/
@[simp, grind =] theorem natCard_projectivization_fin_one (F : Type*) [Field F] :
    Nat.card (Projectivization F (Fin 1 → F)) = 1 := by
  have _ : Subsingleton (Projectivization F (Fin 1 → F)) :=
    subsingleton_projectivization_fin_one F
  have _ : Nonempty (Projectivization F (Fin 1 → F)) :=
    ⟨Projectivization.mk F (fun _ ↦ 1) (fun h0 ↦ one_ne_zero (congrFun h0 0))⟩
  exact Nat.card_unique

end OneSeriesProjective

end Papers.arxiv_2608_06299
