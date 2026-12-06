module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2605_05388.HybridSequence

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Multilinearity of Product Integrals and Finite-Support Measure Bridges

Product-measure multilinearity over finite convex combinations of marginal laws together with
measure-preserving uniform product helpers and the finite-support joint-law restriction bridge,
supporting the finite-support Efron--Stein theorem in
`Efron-Stein.tex` (*The Efron-Stein inequality for identically
distributed pairs*, Jnaneshwar Baslingker and Bálint Virág, `arXiv:2605.05388`, lines 196--205).

## Main declarations

* `Papers.arxiv_2605_05388.integral_pi_sum_smul`:
  multilinearity of integration under `Measure.pi ν` when each marginal `ν i` is a finite convex
  combination of probability measures.
* `Papers.arxiv_2605_05388.bijective_measurePreserving_uniformOn`:
  bijections preserve `ProbabilityTheory.uniformOn Set.univ` on finite measurable spaces.
* `Papers.arxiv_2605_05388.integral_pi_uniformOn_fin`:
  expectation over `Measure.pi (fun i ↦ uniformOn (Set.univ : Set (Fin (L i))))` as a scaled
  finite sum.
* `Papers.arxiv_2605_05388.exists_finset_measure_bridge`:
  restriction of an identically distributed pair `(X, Y)` with finite almost-sure support `S` to a
  balanced probability measure on `↥S × ↥S` preserving symmetry under exchangeability.

## Source correspondence

* `Efron-Stein.tex`:
  - Proof of Theorem 5, Part 2 (line 196, multilinearity of the inequality in
    each joint pair law): `Papers.arxiv_2605_05388.integral_pi_sum_smul`,
    `Papers.arxiv_2605_05388.exists_finset_measure_bridge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section ProductMultilinearity

private lemma isProbabilityMeasure_sum_ofReal_smul {γ : Type*} [MeasurableSpace γ]
    {R : ℕ} {w : Fin R → ℝ} {σ : Fin R → Measure γ}
    (hσ : ∀ r, IsProbabilityMeasure (σ r))
    (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r, w r = 1) :
    IsProbabilityMeasure (∑ r : Fin R, ENNReal.ofReal (w r) • σ r) := by
  refine ⟨?_⟩
  rw [_root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ hw_nonneg r), hw_sum, ENNReal.ofReal_one]

private lemma integrable_of_bounded_measurable {γ : Type*} [MeasurableSpace γ]
    {μ : Measure γ} [IsFiniteMeasure μ] {G : γ → ℝ}
    (hG_meas : Measurable G) (hG_bdd : ∃ C : ℝ, ∀ x, |G x| ≤ C) :
    Integrable G μ := by
  rcases hG_bdd with ⟨C, hC⟩
  exact (integrable_const C).mono' hG_meas.aestronglyMeasurable
    (ae_of_all μ fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

/-- **Product-measure multilinearity over finite convex combinations**: if each marginal `ν i` of a
`Fin n`-indexed product measure is a finite convex combination of probability measures `σ i r`, then
the integral of any bounded measurable real-valued function `G` against `Measure.pi ν` expands as
the multilinear convex combination of the integrals against `Measure.pi (fun i ↦ σ i (r i))`. -/
theorem integral_pi_sum_smul {n : ℕ} {γ : Fin n → Type*}
    [∀ i, MeasurableSpace (γ i)]
    {ν : ∀ i, Measure (γ i)} {R : Fin n → ℕ}
    {w : ∀ i, Fin (R i) → ℝ} {σ : ∀ i, Fin (R i) → Measure (γ i)}
    (hσ : ∀ i r, IsProbabilityMeasure (σ i r))
    (hw_nonneg : ∀ i r, 0 ≤ w i r)
    (hw_sum : ∀ i, ∑ r, w i r = 1)
    (hν : ∀ i, ν i = ∑ r : Fin (R i), ENNReal.ofReal (w i r) • σ i r)
    {G : (∀ i, γ i) → ℝ} (hG_meas : Measurable G) (hG_bdd : ∃ C : ℝ, ∀ x, |G x| ≤ C) :
    ∫ x, G x ∂(Measure.pi ν) =
      ∑ r : (∀ i, Fin (R i)), (∏ i, w i (r i)) * ∫ x, G x ∂(Measure.pi fun i ↦ σ i (r i)) := by
  induction n with
  | zero =>
    have hν_empty : Measure.pi ν = Measure.dirac (isEmptyElim : ∀ i : Fin 0, γ i) :=
      Measure.pi_of_empty ν
    have hσ_empty : ∀ r : (∀ i : Fin 0, Fin (R i)),
        Measure.pi (fun i ↦ σ i (r i)) = Measure.dirac (isEmptyElim : ∀ i : Fin 0, γ i) :=
      fun r ↦ Measure.pi_of_empty _
    rw [hν_empty, integral_dirac' G _ hG_meas.stronglyMeasurable, Fintype.sum_unique]
    simp [hσ_empty, integral_dirac' G _ hG_meas.stronglyMeasurable]
  | succ n ih =>
    have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ by
      rw [hν i]
      exact isProbabilityMeasure_sum_ofReal_smul (hσ i) (hw_nonneg i) (hw_sum i)
    let e : (∀ i, γ i) ≃ᵐ γ 0 × (∀ j : Fin n, γ ((0 : Fin (n + 1)).succAbove j)) :=
      MeasurableEquiv.piFinSuccAbove γ 0
    let ν' : ∀ j : Fin n, Measure (γ ((0 : Fin (n + 1)).succAbove j)) :=
      fun j ↦ ν ((0 : Fin (n + 1)).succAbove j)
    let σ' : ∀ j : Fin n, Fin (R ((0 : Fin (n + 1)).succAbove j)) →
        Measure (γ ((0 : Fin (n + 1)).succAbove j)) :=
      fun j ↦ σ ((0 : Fin (n + 1)).succAbove j)
    have hmp := (measurePreserving_piFinSuccAbove ν 0).symm
    have hG_prod_meas : Measurable (fun p ↦ G (e.symm p)) := hG_meas.comp e.symm.measurable
    have hG_prod_int : Integrable (fun p ↦ G (e.symm p)) ((ν 0).prod (Measure.pi ν')) := by
      rcases hG_bdd with ⟨C, hC⟩
      exact integrable_of_bounded_measurable hG_prod_meas ⟨C, fun p ↦ hC (e.symm p)⟩
    have h_step1 :
        ∫ x, G x ∂(Measure.pi ν) =
          ∫ a : γ 0, ∫ y, G (e.symm (a, y)) ∂(Measure.pi ν') ∂(ν 0) := by
      rw [← hmp.integral_comp' G]
      exact integral_prod _ hG_prod_int
    have h_inner : ∀ a : γ 0,
        ∫ y, G (e.symm (a, y)) ∂(Measure.pi ν') =
          ∑ r' : (∀ j : Fin n, Fin (R ((0 : Fin (n + 1)).succAbove j))),
            (∏ j : Fin n, w ((0 : Fin (n + 1)).succAbove j) (r' j)) *
              ∫ y, G (e.symm (a, y)) ∂(Measure.pi fun j ↦ σ' j (r' j)) := by
      intro a
      rcases hG_bdd with ⟨C, hC⟩
      exact ih (fun j ↦ hσ _) (fun j ↦ hw_nonneg _) (fun j ↦ hw_sum _) (fun j ↦ hν _)
        (hG_prod_meas.comp measurable_prodMk_left) ⟨C, fun y ↦ hC (e.symm (a, y))⟩
    let H : (∀ j : Fin n, Fin (R ((0 : Fin (n + 1)).succAbove j))) → γ 0 → ℝ :=
      fun r' a ↦ ∫ y, G (e.symm (a, y)) ∂(Measure.pi fun j ↦ σ' j (r' j))
    have hH_meas : ∀ r', Measurable (H r') := fun r' ↦
      (hG_prod_meas.stronglyMeasurable.integral_prod_right).measurable
    have hH_bdd : ∀ r' a, |H r' a| ≤ hG_bdd.choose := fun r' a ↦ by
      have _ : IsProbabilityMeasure (Measure.pi fun j ↦ σ' j (r' j)) :=
        Measure.pi.instIsProbabilityMeasure _
      have hC := hG_bdd.choose_spec
      calc |H r' a|
          = ‖∫ y, G (e.symm (a, y)) ∂(Measure.pi fun j ↦ σ' j (r' j))‖ := by
              rw [Real.norm_eq_abs]
        _ ≤ ∫ y, ‖G (e.symm (a, y))‖ ∂(Measure.pi fun j ↦ σ' j (r' j)) :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ _y, hG_bdd.choose ∂(Measure.pi fun j ↦ σ' j (r' j)) := by
              refine integral_mono ?_ (integrable_const _) fun y ↦ ?_
              · exact (integrable_of_bounded_measurable
                  (hG_prod_meas.comp measurable_prodMk_left)
                  ⟨hG_bdd.choose, fun y ↦ hC (e.symm (a, y))⟩).norm
              · rw [Real.norm_eq_abs]; exact hC (e.symm (a, y))
        _ = hG_bdd.choose := by
              rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h_outer :
        ∫ a : γ 0,
            ∑ r' : (∀ j : Fin n, Fin (R ((0 : Fin (n + 1)).succAbove j))),
              (∏ j : Fin n, w ((0 : Fin (n + 1)).succAbove j) (r' j)) * H r' a ∂(ν 0) =
          ∑ r' : (∀ j : Fin n, Fin (R ((0 : Fin (n + 1)).succAbove j))),
            (∏ j : Fin n, w ((0 : Fin (n + 1)).succAbove j) (r' j)) *
              ∫ a : γ 0, H r' a ∂(ν 0) := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun r' _ ↦ integral_const_mul _ _
      · intro r' _
        exact (integrable_of_bounded_measurable (hH_meas r')
          ⟨hG_bdd.choose, hH_bdd r'⟩).const_mul _
    have h_nu0 : ∀ r',
        ∫ a : γ 0, H r' a ∂(ν 0) =
          ∑ r₀ : Fin (R 0), w 0 r₀ * ∫ a : γ 0, H r' a ∂(σ 0 r₀) := by
      intro r'
      rw [hν 0, integral_finsetSum_measure]
      · refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nonneg 0 r₀), smul_eq_mul]
      · intro r₀ _
        have _ : IsProbabilityMeasure (σ 0 r₀) := hσ 0 r₀
        exact (integrable_of_bounded_measurable (hH_meas r')
          ⟨hG_bdd.choose, hH_bdd r'⟩).smul_measure ENNReal.ofReal_ne_top
    let eR :
        Fin (R 0) × (∀ j : Fin n, Fin (R ((0 : Fin (n + 1)).succAbove j))) ≃
          (∀ i, Fin (R i)) :=
      { toFun := fun p ↦ Fin.insertNth 0 p.1 p.2
        invFun := fun r ↦ (r 0, fun j ↦ r ((0 : Fin (n + 1)).succAbove j))
        left_inv := fun p ↦ by
          apply Prod.ext
          · exact Fin.insertNth_apply_same (α := fun i ↦ Fin (R i)) 0 p.1 p.2
          · funext j
            exact Fin.insertNth_apply_succAbove (α := fun i ↦ Fin (R i)) 0 p.1 p.2 j
        right_inv := fun r ↦ by
          funext i
          cases i using Fin.cases with
          | zero => exact Fin.insertNth_apply_same (α := fun k ↦ Fin (R k)) 0 _ _
          | succ j =>
            change Fin.insertNth (α := fun k ↦ Fin (R k)) 0 (r 0)
                (fun k ↦ r ((0 : Fin (n + 1)).succAbove k)) ((0 : Fin (n + 1)).succAbove j) =
              r ((0 : Fin (n + 1)).succAbove j)
            exact Fin.insertNth_apply_succAbove (α := fun k ↦ Fin (R k)) 0 _ _ j }
    have eR_zero : ∀ p, eR p 0 = p.1 := fun p ↦
      Fin.insertNth_apply_same (α := fun k ↦ Fin (R k)) 0 p.1 p.2
    have eR_succAbove : ∀ p j, eR p ((0 : Fin (n + 1)).succAbove j) = p.2 j := fun p j ↦
      Fin.insertNth_apply_succAbove (α := fun k ↦ Fin (R k)) 0 p.1 p.2 j
    have h_pair : ∀ (r₀ : Fin (R 0))
        (r' : ∀ j : Fin n, Fin (R ((0 : Fin (n + 1)).succAbove j))),
        ∫ a : γ 0, H r' a ∂(σ 0 r₀) =
          ∫ x, G x ∂(Measure.pi fun i ↦ σ i (eR (r₀, r') i)) := by
      intro r₀ r'
      let τ : ∀ i, Measure (γ i) := fun i ↦ σ i (eR (r₀, r') i)
      have hτ_prob : ∀ i, IsProbabilityMeasure (τ i) := fun i ↦ hσ i _
      have hmp_τ := (measurePreserving_piFinSuccAbove τ 0).symm
      have hτ0 : τ 0 = σ 0 r₀ := congrArg (σ 0) (eR_zero (r₀, r'))
      have hτ' : (fun j : Fin n ↦ τ ((0 : Fin (n + 1)).succAbove j)) =
          fun j ↦ σ' j (r' j) := funext fun j ↦
        congrArg (σ ((0 : Fin (n + 1)).succAbove j)) (eR_succAbove (r₀, r') j)
      have h_int_τ : Integrable (fun p ↦ G (e.symm p))
          ((τ 0).prod (Measure.pi fun j ↦ τ ((0 : Fin (n + 1)).succAbove j))) :=
        integrable_of_bounded_measurable hG_prod_meas ⟨hG_bdd.choose, fun p ↦ hG_bdd.choose_spec _⟩
      rw [← hmp_τ.integral_comp' G, integral_prod _ h_int_τ, hτ0, hτ']
    rw [h_step1]
    simp_rw [h_inner]
    change ∫ a : γ 0,
        ∑ r' : (∀ j : Fin n, Fin (R ((0 : Fin (n + 1)).succAbove j))),
          (∏ j : Fin n, w ((0 : Fin (n + 1)).succAbove j) (r' j)) * H r' a ∂(ν 0) = _
    rw [h_outer]
    simp_rw [h_nu0, h_pair, Finset.mul_sum]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Fintype.sum_equiv eR]
    intro p
    have hprod : ∏ i : Fin (n + 1), w i (eR p i) =
        w 0 p.1 * ∏ j : Fin n, w ((0 : Fin (n + 1)).succAbove j) (p.2 j) := by
      rw [Fin.prod_univ_succAbove (fun i ↦ w i (eR p i)) 0, eR_zero]
      simp_rw [eR_succAbove]
    rw [hprod]
    ring

/-- Any bijection on a finite measurable space with measurable singletons preserves the uniform
probability measure `ProbabilityTheory.uniformOn Set.univ`. -/
theorem bijective_measurePreserving_uniformOn {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {b : β → β} (hb : Function.Bijective b) :
    MeasurePreserving b (uniformOn (Set.univ : Set β)) (uniformOn Set.univ) := by
  have _ : Fintype β := Fintype.ofFinite β
  have hb_meas : Measurable b := measurable_of_countable b
  refine ⟨hb_meas, ?_⟩
  ext s hs
  let e : β ≃ β := Equiv.ofBijective b hb
  have hpre : b ⁻¹' s = e.symm '' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, e]
    constructor
    · intro hx; exact ⟨b x, hx, Equiv.ofBijective_symm_apply_apply b hb x⟩
    · rintro ⟨y, hy, rfl⟩; simpa [Equiv.ofBijective_apply_symm_apply] using hy
  rw [Measure.map_apply hb_meas hs, uniformOn_univ, uniformOn_univ,
    Measure.count_apply (hs.preimage hb_meas), Measure.count_apply hs, hpre,
    e.symm.injective.encard_image]

/-- Bochner expectation under `Measure.pi (fun i ↦ uniformOn (Set.univ : Set (Fin (L i))))`
expressed as the scaled finite sum `(∏ i, L i)⁻¹ * ∑ x, h x`. -/
theorem integral_pi_uniformOn_fin {n : ℕ} (L : Fin n → ℕ) (hL : ∀ i, 1 ≤ L i)
    (h : (∀ i, Fin (L i)) → ℝ) :
    ∫ x, h x ∂(Measure.pi fun i ↦ uniformOn (Set.univ : Set (Fin (L i)))) =
      (∏ i : Fin n, (L i : ℝ))⁻¹ * ∑ x : ∀ i, Fin (L i), h x := by
  have hne : ∀ i, NeZero (L i) := fun i ↦ ⟨Nat.ne_of_gt (hL i)⟩
  have hprob : ∀ i, IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (L i)))) :=
    fun i ↦ instIsProbabilityMeasure_uniformOn_univ
  have h_sing : ∀ x : ∀ i, Fin (L i),
      (Measure.pi fun i ↦ uniformOn (Set.univ : Set (Fin (L i)))).real {x} =
        (∏ i : Fin n, (L i : ℝ))⁻¹ := by
    intro x
    rw [measureReal_def, Measure.pi_singleton]
    have hfac : ∀ i : Fin n,
        (uniformOn (Set.univ : Set (Fin (L i))) {x i}).toReal = (L i : ℝ)⁻¹ := fun i ↦ by
      rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [ENNReal.toReal_prod]
    simp_rw [hfac, Finset.prod_inv_distrib]
  rw [integral_fintype Integrable.of_finite]
  simp_rw [h_sing, smul_eq_mul, ← Finset.mul_sum]

private lemma ae_snd_mem_of_identDistrib {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} {X Y : Ω → α}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hident : IdentDistrib X Y P P)
    {S : Finset α} (hS : ∀ᵐ ω ∂P, X ω ∈ S) :
    ∀ᵐ ω ∂P, Y ω ∈ S := by
  rw [ae_iff] at hS ⊢
  have hSm : MeasurableSet (S : Set α) := S.measurableSet
  have hYpre : {ω | ¬ Y ω ∈ S} = Y ⁻¹' (S : Set α)ᶜ := rfl
  have hXpre : {ω | ¬ X ω ∈ S} = X ⁻¹' (S : Set α)ᶜ := rfl
  rw [hYpre, ← Measure.map_apply_of_aemeasurable hY hSm.compl, ← hident.map_eq,
    Measure.map_apply_of_aemeasurable hX hSm.compl, ← hXpre, hS]

/-- Restriction bridge for an identically distributed pair `(X, Y)` taking values almost surely in
a finite set `S`: constructs a probability measure `μS` on `↥S × ↥S` with equal marginals,
pushforward matching `P.map (fun ω ↦ (X ω, Y ω))`, exact singleton masses, and symmetry under
`Prod.swap` whenever `(X, Y)` is exchangeable. -/
theorem exists_finset_measure_bridge {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → α}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hident : IdentDistrib X Y P P)
    {S : Finset α} (hS : ∀ᵐ ω ∂P, X ω ∈ S) :
    ∃ μS : Measure (↥S × ↥S),
      IsProbabilityMeasure μS ∧
      μS.map Prod.fst = μS.map Prod.snd ∧
      P.map (fun ω ↦ (X ω, Y ω)) = μS.map (Prod.map Subtype.val Subtype.val) ∧
      (∀ u v : ↥S, μS.real {(u, v)} = P.real {ω | X ω = u.1 ∧ Y ω = v.1}) ∧
      (IsExchangeablePair X Y P → μS.map Prod.swap = μS) := by
  classical
  have hYS : ∀ᵐ ω ∂P, Y ω ∈ S := ae_snd_mem_of_identDistrib hX hY hident hS
  have h_exists_ω : ∃ ω, X ω ∈ S := hS.exists
  rcases h_exists_ω with ⟨ω₀, hω₀⟩
  let x₀ : ↥S := ⟨X ω₀, hω₀⟩
  let proj : α → ↥S := fun a ↦ if h : a ∈ S then ⟨a, h⟩ else x₀
  have hproj_meas : Measurable proj := by
    refine measurable_to_countable' fun y ↦ ?_
    have hset : proj ⁻¹' {y} = if y = x₀ then ({y.1} ∪ (S : Set α)ᶜ) else {y.1} := by
      ext a
      split_ifs with hy
      · subst hy
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
          Finset.mem_coe, proj]
        by_cases ha : a ∈ S
        · simp [ha, Subtype.ext_iff]
        · simp [ha]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, proj]
        by_cases ha : a ∈ S
        · simp [ha, Subtype.ext_iff]
        · simp only [ha, ↓reduceDIte]
          constructor
          · intro hxy; exact absurd hxy.symm hy
          · intro hay; subst hay; exact absurd y.2 ha
    rw [hset]
    split_ifs
    · exact (measurableSet_singleton _).union S.measurableSet.compl
    · exact measurableSet_singleton _
  let μ : Measure (α × α) := P.map (fun ω ↦ (X ω, Y ω))
  let μS : Measure (↥S × ↥S) := μ.map (Prod.map proj proj)
  have hXY_ae : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.prodMk hY
  have hproj2 : Measurable (Prod.map proj proj) := hproj_meas.prodMap hproj_meas
  have hμS_prob : IsProbabilityMeasure μS := inferInstance
  have h_marg : μS.map Prod.fst = μS.map Prod.snd := by
    have hμ_marg : μ.map Prod.fst = μ.map Prod.snd := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY_ae,
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY_ae]
      exact hident.map_eq
    rw [Measure.map_map measurable_fst hproj2, Measure.map_map measurable_snd hproj2,
      show Prod.fst ∘ Prod.map proj proj = proj ∘ Prod.fst from rfl,
      show Prod.snd ∘ Prod.map proj proj = proj ∘ Prod.snd from rfl,
      ← Measure.map_map hproj_meas measurable_fst,
      ← Measure.map_map hproj_meas measurable_snd,
      hμ_marg]
  have h_push : μ = μS.map (Prod.map Subtype.val Subtype.val) := by
    have hval2 : Measurable (Prod.map (Subtype.val : ↥S → α) (Subtype.val : ↥S → α)) :=
      measurable_subtype_coe.prodMap measurable_subtype_coe
    rw [show μS = P.map (Prod.map proj proj ∘ fun ω ↦ (X ω, Y ω)) from
        AEMeasurable.map_map_of_aemeasurable hproj2.aemeasurable hXY_ae,
      AEMeasurable.map_map_of_aemeasurable hval2.aemeasurable (hproj2.comp_aemeasurable hXY_ae)]
    refine Measure.map_congr ?_
    filter_upwards [hS, hYS] with ω hωX hωY
    simp [proj, hωX, hωY]
  have h_real : ∀ u v : ↥S, μS.real {(u, v)} = P.real {ω | X ω = u.1 ∧ Y ω = v.1} := by
    intro u v
    rw [show μS = P.map (Prod.map proj proj ∘ fun ω ↦ (X ω, Y ω)) from
        AEMeasurable.map_map_of_aemeasurable hproj2.aemeasurable hXY_ae,
      map_measureReal_apply_of_aemeasurable (hproj2.comp_aemeasurable hXY_ae)
        (measurableSet_singleton (u, v))]
    simp only [measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [hS, hYS] with ω hωX hωY
    simp only [Set.mem_preimage, Function.comp_apply, Prod.map_apply, Set.mem_singleton_iff,
      Prod.ext_iff, proj, hωX, ↓reduceDIte, hωY, Subtype.ext_iff]
  have h_swap : IsExchangeablePair X Y P → μS.map Prod.swap = μS := by
    intro hexch
    rw [show μS = μ.map (Prod.map proj proj) from rfl,
      Measure.map_map measurable_swap hproj2,
      show Prod.swap ∘ Prod.map proj proj = Prod.map proj proj ∘ Prod.swap from rfl,
      ← Measure.map_map hproj2 measurable_swap,
      AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hXY_ae]
    have hsw : (Prod.swap ∘ fun ω ↦ (X ω, Y ω)) = fun ω ↦ (Y ω, X ω) := rfl
    rw [hsw, ← hexch.map_eq]
  exact ⟨μS, hμS_prob, h_marg, h_push, h_real, h_swap⟩

end ProductMultilinearity

end Papers.arxiv_2605_05388
