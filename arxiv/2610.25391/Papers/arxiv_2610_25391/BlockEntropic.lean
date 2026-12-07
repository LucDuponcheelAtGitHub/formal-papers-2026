module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_25391.CouplingSpectral
public import Papers.arxiv_2610_25391.EntropicContraction
public import Papers.arxiv_2610_25391.EntropicFactorization
public import Papers.arxiv_2610_25391.MarkovComparison
public import Papers.arxiv_2610_25391.SpinPrimitives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Block Entropic Factorization and Relaxation Time from Spectral Independence

Downward induction and local-to-global spectral independence entropy contraction (`[CLV26]`),
block entropic factorization (`thm:entropic-factorization`, `eq:block-entropic-factorization`),
explicit product and asymptotic bounds, and the Poincaré / relaxation-time implication
(`prop:entropic-factorization-to-relaxation-time`, `[CLV26, Fact 3.5]`) for `arXiv:2610.25391v2`.
All declarations reside in `namespace Papers.arxiv_2610_25391`.

* Source correspondence: `section/rapid-mixing.tex`, lines 191--224.
* Source discrepancies: None.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_25391

/-! ### 3. Downward induction and block entropic factorization (`thm:entropic-factorization`) -/

section DownwardInduction
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Explicit block entropic factorization product constant
`∏ i ∈ Icc 1 R₀, ((N - i : ℝ) / (r - i : ℝ))`, equal to `1` when `R₀ = 0`. -/
noncomputable def blockEntropicConstant (N r R₀ : ℕ) : ℝ :=
  ∏ i ∈ Icc 1 R₀, ((N - i : ℝ) / (r - i : ℝ))

lemma blockEntropicConstant_def (N r R₀ : ℕ) :
    blockEntropicConstant N r R₀ = ∏ i ∈ Icc 1 R₀, ((N - i : ℝ) / (r - i : ℝ)) := rfl

lemma blockEntropicConstant_zero (N r : ℕ) : blockEntropicConstant N r 0 = 1 := by
  simp [blockEntropicConstant_def]

lemma blockEntropicConstant_pos {N r R₀ : ℕ} (hRr : R₀ < r) (hrN : r ≤ N) :
    0 < blockEntropicConstant N r R₀ := by
  rw [blockEntropicConstant_def]; refine prod_pos fun i hi ↦ div_pos ?_ ?_
  · have : (i : ℝ) < N := by exact_mod_cast (mem_Icc.mp hi).2.trans_lt (hRr.trans_le hrN)
    linarith
  · have : (i : ℝ) < r := by exact_mod_cast (mem_Icc.mp hi).2.trans_lt hRr
    linarith

private lemma spinEnt_of_unique {ν : (V → Fin q) → ℝ} (hν : IsProbDist ν) {x₀ : V → Fin q}
    (hsupp : ∀ x, x ≠ x₀ → ν x = 0) (f : (V → Fin q) → ℝ) : spinEnt ν f = 0 := by
  have hx₀ : ν x₀ = 1 := by
    have hs := hν.sum_eq_one
    rwa [sum_eq_single x₀ (fun x _ hne ↦ hsupp x hne) (fun h ↦ absurd (mem_univ x₀) h)] at hs
  rw [spinEnt_def, show spinExpect ν f = f x₀ by
      rw [spinExpect_def, sum_eq_single x₀ (fun x _ hne ↦ by rw [hsupp x hne, zero_mul])
        (fun h ↦ absurd (mem_univ x₀) h), hx₀, one_mul],
    sum_eq_single x₀ (fun x _ hne ↦ by rw [hsupp x hne, zero_mul])
      (fun h ↦ absurd (mem_univ x₀) h), hx₀, one_mul, sub_self]

private lemma condSpinEnt_empty {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (f : (V → Fin q) → ℝ) :
    condSpinEnt μ ∅ f = 0 := by
  rw [condSpinEnt_def]; refine sum_eq_zero fun τ _ ↦ ?_
  rcases eq_or_lt_of_le (pinMass_nonneg hμ.nonneg ∅ᶜ τ) with h0 | hτ
  · rw [marginalSpinDist_def, ← h0, zero_mul]
  · rw [spinEnt_of_unique (isProbDist_condSpinDist hμ hτ) (x₀ := fun v ↦ τ ⟨v, by simp⟩)
      (fun x hx ↦ condSpinDist_apply_of_not μ ∅ᶜ τ fun h ↦ hx (funext fun v ↦ h ⟨v, by simp⟩)),
      mul_zero]

private noncomputable def avgCondEnt (μ : (V → Fin q) → ℝ) (j : ℕ) (f : (V → Fin q) → ℝ) : ℝ :=
  (1 / (Nat.choose (Fintype.card V) j : ℝ)) * ∑ Λ ∈ univ.powersetCard j, condSpinEnt μ Λᶜ f

private lemma avgCondEnt_zero {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (f : (V → Fin q) → ℝ) :
    avgCondEnt μ 0 f = spinEnt μ f := by simp [avgCondEnt, condSpinEnt_univ hμ]

private lemma avgCondEnt_card {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (f : (V → Fin q) → ℝ) :
    avgCondEnt μ (Fintype.card V) f = 0 := by
  rw [avgCondEnt, Nat.choose_self, Nat.cast_one, div_one, one_mul]
  exact sum_eq_zero fun Λ hΛ ↦ by
    rw [eq_univ_of_card Λ (mem_powersetCard.mp hΛ).2, compl_univ, condSpinEnt_empty hμ]

private lemma avgCondEnt_sub (μ : (V → Fin q) → ℝ) {r : ℕ} (hr : r ≤ Fintype.card V)
    (f : (V → Fin q) → ℝ) : avgCondEnt μ (Fintype.card V - r) f =
      (1 / (Nat.choose (Fintype.card V) r : ℝ)) * ∑ S ∈ univ.powersetCard r, condSpinEnt μ S f := by
  rw [avgCondEnt, Nat.choose_symm hr]; congr 1
  refine sum_bij (fun Λ _ ↦ Λᶜ) (fun Λ hΛ ↦ mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_compl, (mem_powersetCard.mp hΛ).2]; omega⟩) (fun _ _ _ _ h ↦ compl_injective h)
    (fun S hS ↦ ⟨Sᶜ, mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_compl, (mem_powersetCard.mp hS).2]⟩, compl_compl S⟩) (fun _ _ ↦ rfl)

private lemma sum_powersetCard_insert (j : ℕ) (g : Finset V → ℝ) :
    ((j + 1 : ℕ) : ℝ) * ∑ B ∈ univ.powersetCard (j + 1), g B =
      ∑ Λ ∈ univ.powersetCard j, ∑ v ∈ Λᶜ, g (insert v Λ) := by
  have hL : ((j + 1 : ℕ) : ℝ) * ∑ B ∈ univ.powersetCard (j + 1), g B =
      ∑ p ∈ (univ.powersetCard (j + 1)).sigma (fun B ↦ B), g p.1 := by
    rw [Finset.sum_sigma (univ.powersetCard (j + 1)) (fun B ↦ B) (fun p ↦ g p.1), mul_sum]
    exact sum_congr rfl fun B hB ↦ by
      dsimp only; rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hB).2]
  rw [hL, Finset.sum_sigma' (univ.powersetCard j) (fun Λ ↦ Λᶜ) (fun Λ v ↦ g (insert v Λ))]
  refine sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun q hq ↦ ⟨⟨insert q.2 q.1, q.2⟩, ?_, ?_⟩)
    (fun p hp ↦ congrArg g (insert_erase (mem_sigma.mp hp).2).symm)
  · obtain ⟨hB, hv⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_erase_of_mem hv, (mem_powersetCard.mp hB).2]; rfl⟩,
      mem_compl.mpr (notMem_erase _ _)⟩
  · have hv : p₁.2 = p₂.2 := by simpa using congrArg Sigma.snd h
    have her : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := by simpa using congrArg Sigma.fst h
    exact Sigma.ext (by rw [← insert_erase (mem_sigma.mp hp₁).2, her, hv,
      insert_erase (mem_sigma.mp hp₂).2]) (heq_of_eq hv)
  · obtain ⟨hΛ, hv⟩ := mem_sigma.mp hq
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_insert_of_notMem (mem_compl.mp hv), (mem_powersetCard.mp hΛ).2]⟩,
      mem_insert_self _ _⟩
  · exact Sigma.ext (erase_insert (mem_compl.mp (mem_sigma.mp hq).2)) (heq_of_eq rfl)

private lemma avgCondEnt_antitone_step {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) {j : ℕ}
    (hj : j < Fintype.card V) {f : (V → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    avgCondEnt μ (j + 1) f ≤ avgCondEnt μ j f := by
  have h1 : ((j + 1 : ℕ) : ℝ) * ∑ B ∈ univ.powersetCard (j + 1), condSpinEnt μ Bᶜ f ≤
      ((Fintype.card V - j : ℕ) : ℝ) * ∑ Λ ∈ univ.powersetCard j, condSpinEnt μ Λᶜ f := by
    rw [sum_powersetCard_insert, mul_sum]; refine sum_le_sum fun Λ hΛ ↦
      (sum_le_sum fun v _ ↦ condSpinEnt_mono hμ
        (compl_subset_compl.mpr (subset_insert v Λ)) hf).trans_eq
        (by rw [sum_const, nsmul_eq_mul, card_compl, (mem_powersetCard.mp hΛ).2])
  have hch : ((Nat.choose (Fintype.card V) (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      ((Nat.choose (Fintype.card V) j : ℕ) : ℝ) * ((Fintype.card V - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (Fintype.card V) j
  have hc1 : (0 : ℝ) < Nat.choose (Fintype.card V) j := Nat.cast_pos.mpr (Nat.choose_pos hj.le)
  have hc2 : (0 : ℝ) < Nat.choose (Fintype.card V) (j + 1) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  rw [avgCondEnt, avgCondEnt, one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hc2 hc1]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (Nat.succ_pos j) : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))
  linear_combination mul_le_mul_of_nonneg_left h1 hc1.le -
    (∑ Λ ∈ univ.powersetCard j, condSpinEnt μ Λᶜ f) * hch

private lemma sum_marginalSpinDist_condSpinEnt_compl {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (Λ S : Finset V) (hS : S ⊆ Λᶜ) (f : (V → Fin q) → ℝ) :
    ∑ τ : (Λᶜᶜ : Finset V) → Fin q, marginalSpinDist μ Λᶜᶜ τ *
      condSpinEnt (condSpinDist μ Λᶜᶜ τ) S f = condSpinEnt μ S f :=
  sum_marginalSpinDist_mul_condSpinEnt hμ
    (disjoint_right.mpr fun w hw hS' ↦ (mem_compl.mp (hS hS')) (by simpa using hw)) f

private lemma map_compl_singleton_eq (Λ : Finset V) (u : ↥(Λᶜ : Finset V)) :
    ({u}ᶜ : Finset ↥(Λᶜ : Finset V)).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (insert u.1 Λ)ᶜ := by
  ext w; simp only [mem_map, mem_compl, mem_singleton, Function.Embedding.coeFn_mk, mem_insert,
    not_or]
  exact ⟨fun ⟨a, ha, haw⟩ ↦ haw ▸ ⟨fun h ↦ ha (Subtype.ext h), mem_compl.mp a.2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨w, mem_compl.mpr h2⟩, fun h ↦ h1 (congrArg Subtype.val h), rfl⟩⟩

private lemma map_compl_pair_eq (Λ : Finset V) (u v : ↥(Λᶜ : Finset V)) :
    ({u, v}ᶜ : Finset ↥(Λᶜ : Finset V)).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (insert v.1 (insert u.1 Λ))ᶜ := by
  ext w; simp only [mem_map, mem_compl, mem_insert, mem_singleton, Function.Embedding.coeFn_mk,
    not_or]
  exact ⟨fun ⟨a, ⟨ha1, ha2⟩, haw⟩ ↦
      haw ▸ ⟨fun h ↦ ha2 (Subtype.ext h), fun h ↦ ha1 (Subtype.ext h), mem_compl.mp a.2⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨w, mem_compl.mpr h3⟩,
      ⟨fun h ↦ h2 (congrArg Subtype.val h), fun h ↦ h1 (congrArg Subtype.val h)⟩, rfl⟩⟩

private lemma avgCondEnt_step_contraction {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {γ b : ℝ} (hγ : 0 ≤ γ) (hsi : IsSpectrallyIndependent μ γ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hmb : IsMarginallyBounded μ b) {j : ℕ} (hj : j + 2 ≤ Fintype.card V)
    {f : (V → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    max 0 (1 - 4 * γ / (b ^ 2 * ((Fintype.card V - j : ℕ) - 1 : ℝ))) *
        (avgCondEnt μ j f - avgCondEnt μ (j + 1) f) ≤
      avgCondEnt μ (j + 1) f - avgCondEnt μ (j + 2) f := by
  let N := Fintype.card V; let m : ℕ := N - j; have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  let α : ℝ := max 0 (1 - 4 * γ / (b ^ 2 * ((m : ℝ) - 1)))
  have hLambda (Λ : Finset V) (hΛ : Λ ∈ univ.powersetCard j) :
      α * (condSpinEnt μ Λᶜ f - (1 / (m : ℝ)) * ∑ v ∈ Λᶜ, condSpinEnt μ (insert v Λ)ᶜ f) ≤
        (1 / (m : ℝ)) * ∑ v ∈ Λᶜ, condSpinEnt μ (insert v Λ)ᶜ f -
          (1 / ((m : ℝ) * ((m : ℝ) - 1))) *
            ∑ u ∈ Λᶜ, ∑ v ∈ Λᶜ.erase u, condSpinEnt μ (insert v (insert u Λ))ᶜ f := by
    have hcard_c : Fintype.card ↥(Λᶜ : Finset V) = m := by
      rw [Fintype.card_coe, card_compl, (mem_powersetCard.mp hΛ).2]
    have hsum := sum_le_sum fun (τ : (Λᶜᶜ : Finset V) → Fin q) (_ : τ ∈ univ) ↦
      show marginalSpinDist μ Λᶜᶜ τ * (α * (spinEnt (condSpinDist μ Λᶜᶜ τ) f -
              (1 / (m : ℝ)) * ∑ v ∈ Λᶜ, condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v Λ)ᶜ f)) ≤
          marginalSpinDist μ Λᶜᶜ τ * ((1 / (m : ℝ)) *
              ∑ v ∈ Λᶜ, condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v Λ)ᶜ f -
            (1 / ((m : ℝ) * ((m : ℝ) - 1))) * ∑ u ∈ Λᶜ, ∑ v ∈ Λᶜ.erase u,
                condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v (insert u Λ))ᶜ f) by
        rcases eq_or_lt_of_le (pinMass_nonneg hμ.nonneg Λᶜᶜ τ) with h0 | hτ
        · simp [marginalSpinDist_def, ← h0]
        · refine mul_le_mul_of_nonneg_left ?_ hτ.le
          have hstep := oneStep_entropic_contraction (isProbDist_restrictDist hμ Λᶜ hτ)
            (hcard_c ▸ hm2) hγ ((isSpectrallyIndependent_condSpinDist hμ hγ hsi hτ).marginal Λᶜ)
            hb0 hb1 (isMarginallyBounded_restrictDist hμ hmb Λᶜ hτ)
            (f := fun σ ↦ f (extendPin Λᶜ τ σ)) (fun _ ↦ hf _)
          dsimp only at hstep; rw [hcard_c, spinEnt_restrictDist] at hstep
          have h1 : (∑ u : ↥(Λᶜ : Finset V),
              condSpinEnt (restrictDist μ Λᶜ τ) {u}ᶜ (fun σ ↦ f (extendPin Λᶜ τ σ))) =
              ∑ v ∈ Λᶜ, condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v Λ)ᶜ f := by
            rw [← sum_attach Λᶜ]; exact sum_congr rfl fun u _ ↦ by
              rw [condSpinEnt_restrictDist hμ Λᶜ hτ, map_compl_singleton_eq]
          have h2 : (∑ u : ↥(Λᶜ : Finset V), ∑ v ∈ univ.erase u,
              condSpinEnt (restrictDist μ Λᶜ τ) {u, v}ᶜ (fun σ ↦ f (extendPin Λᶜ τ σ))) =
              ∑ u ∈ Λᶜ, ∑ v ∈ Λᶜ.erase u,
                condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v (insert u Λ))ᶜ f := by
            rw [← sum_attach Λᶜ]; refine sum_congr rfl fun u _ ↦ ?_
            refine sum_bij (fun v _ ↦ v.1) (fun v hv ↦ mem_erase.mpr
              ⟨fun h ↦ (mem_erase.mp hv).1 (Subtype.ext h), v.2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (mem_erase.mp hv).2⟩,
                mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hv).1 (congrArg Subtype.val h), mem_univ _⟩,
                rfl⟩) fun v _ ↦ by rw [condSpinEnt_restrictDist hμ Λᶜ hτ, map_compl_pair_eq]
          rwa [h1, h2] at hstep
    have h1_sum : (∑ τ : (Λᶜᶜ : Finset V) → Fin q, marginalSpinDist μ Λᶜᶜ τ *
        ((1 / (m : ℝ)) * ∑ v ∈ Λᶜ, condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v Λ)ᶜ f)) =
        (1 / (m : ℝ)) * ∑ v ∈ Λᶜ, condSpinEnt μ (insert v Λ)ᶜ f := by
      simp_rw [mul_left_comm (marginalSpinDist μ Λᶜᶜ _) (1 / (m : ℝ)), ← mul_sum]; congr 1
      simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun v _ ↦
        sum_marginalSpinDist_condSpinEnt_compl hμ Λ _ (compl_subset_compl.mpr (subset_insert v Λ)) f
    have h2_sum : (∑ τ : (Λᶜᶜ : Finset V) → Fin q, marginalSpinDist μ Λᶜᶜ τ *
        ((1 / ((m : ℝ) * ((m : ℝ) - 1))) * ∑ u ∈ Λᶜ, ∑ v ∈ Λᶜ.erase u,
          condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v (insert u Λ))ᶜ f)) =
        (1 / ((m : ℝ) * ((m : ℝ) - 1))) * ∑ u ∈ Λᶜ, ∑ v ∈ Λᶜ.erase u,
          condSpinEnt μ (insert v (insert u Λ))ᶜ f := by
      simp_rw [mul_left_comm (marginalSpinDist μ Λᶜᶜ _) (1 / ((m : ℝ) * ((m : ℝ) - 1))), ← mul_sum]
      congr 1; simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_comm]; exact sum_congr rfl fun v _ ↦ sum_marginalSpinDist_condSpinEnt_compl hμ Λ _
        (compl_subset_compl.mpr ((subset_insert u Λ).trans (subset_insert v (insert u Λ)))) f
    have hsumL : (∑ τ : (Λᶜᶜ : Finset V) → Fin q, marginalSpinDist μ Λᶜᶜ τ * (α *
          (spinEnt (condSpinDist μ Λᶜᶜ τ) f -
            (1 / (m : ℝ)) * ∑ v ∈ Λᶜ, condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v Λ)ᶜ f))) =
        α * (condSpinEnt μ Λᶜ f - (1 / (m : ℝ)) * ∑ v ∈ Λᶜ, condSpinEnt μ (insert v Λ)ᶜ f) := by
      rw [show (∑ τ : (Λᶜᶜ : Finset V) → Fin q, marginalSpinDist μ Λᶜᶜ τ * (α *
            (spinEnt (condSpinDist μ Λᶜᶜ τ) f -
              (1 / (m : ℝ)) * ∑ v ∈ Λᶜ, condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v Λ)ᶜ f))) =
          α * ∑ τ : (Λᶜᶜ : Finset V) → Fin q, (marginalSpinDist μ Λᶜᶜ τ *
            spinEnt (condSpinDist μ Λᶜᶜ τ) f - marginalSpinDist μ Λᶜᶜ τ * ((1 / (m : ℝ)) *
              ∑ v ∈ Λᶜ, condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v Λ)ᶜ f)) by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
        sum_sub_distrib, h1_sum, ← condSpinEnt_def]
    have hsumR : (∑ τ : (Λᶜᶜ : Finset V) → Fin q, marginalSpinDist μ Λᶜᶜ τ *
        ((1 / (m : ℝ)) * ∑ v ∈ Λᶜ, condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v Λ)ᶜ f -
          (1 / ((m : ℝ) * ((m : ℝ) - 1))) * ∑ u ∈ Λᶜ, ∑ v ∈ Λᶜ.erase u,
            condSpinEnt (condSpinDist μ Λᶜᶜ τ) (insert v (insert u Λ))ᶜ f)) =
        (1 / (m : ℝ)) * ∑ v ∈ Λᶜ, condSpinEnt μ (insert v Λ)ᶜ f -
          (1 / ((m : ℝ) * ((m : ℝ) - 1))) * ∑ u ∈ Λᶜ, ∑ v ∈ Λᶜ.erase u,
            condSpinEnt μ (insert v (insert u Λ))ᶜ f := by
      rw [sum_congr rfl fun _ _ ↦ mul_sub _ _ _, sum_sub_distrib, h1_sum, h2_sum]
    rwa [hsumL, hsumR] at hsum
  have htot := sum_le_sum fun Λ hΛ ↦ hLambda Λ hΛ
  simp_rw [← mul_sum, sum_sub_distrib, ← mul_sum] at htot
  have hS1 := (sum_powersetCard_insert j (fun B ↦ condSpinEnt μ Bᶜ f)).symm
  have hS2 : (∑ Λ ∈ univ.powersetCard j, ∑ u ∈ Λᶜ, ∑ v ∈ Λᶜ.erase u,
      condSpinEnt μ (insert v (insert u Λ))ᶜ f) = ((j + 1 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) *
        ∑ C ∈ univ.powersetCard (j + 2), condSpinEnt μ Cᶜ f) := by
    have hinner (Λ : Finset V) : ∑ u ∈ Λᶜ, ∑ v ∈ Λᶜ.erase u,
        condSpinEnt μ (insert v (insert u Λ))ᶜ f =
        ∑ u ∈ Λᶜ, ∑ v ∈ (insert u Λ)ᶜ, condSpinEnt μ (insert v (insert u Λ))ᶜ f :=
      sum_congr rfl fun u _ ↦
        sum_congr (by ext w; simp only [mem_erase, mem_compl, mem_insert]; tauto) fun _ _ ↦ rfl
    simp_rw [hinner, ← sum_powersetCard_insert j (fun B ↦ ∑ v ∈ Bᶜ, condSpinEnt μ (insert v B)ᶜ f),
      ← sum_powersetCard_insert (j + 1) (fun C ↦ condSpinEnt μ Cᶜ f)]
  have hc0 : (0 : ℝ) < Nat.choose N j := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc1 : (0 : ℝ) < Nat.choose N (j + 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2 : (0 : ℝ) < Nat.choose N (j + 2) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch1 : ((Nat.choose N (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      ((Nat.choose N j : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq N j
  have hch2 : ((Nat.choose N (j + 2) : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) =
      ((Nat.choose N (j + 1) : ℕ) : ℝ) * ((m : ℝ) - 1) := by
    have h := Nat.choose_succ_right_eq N (j + 1); rw [show N - (j + 1) = m - 1 by omega] at h
    have h' : ((Nat.choose N (j + 2) : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) =
        ((Nat.choose N (j + 1) : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h'
  rw [hS1, hS2] at htot; have hdiv := mul_le_mul_of_nonneg_left htot (one_div_nonneg.mpr hc0.le)
  have heq1 : (1 / (Nat.choose N j : ℝ)) * ((1 / (m : ℝ)) *
      (((j + 1 : ℕ) : ℝ) * ∑ B ∈ univ.powersetCard (j + 1), condSpinEnt μ Bᶜ f)) =
      avgCondEnt μ (j + 1) f := by
    rw [avgCondEnt]; have hc : (1 / (Nat.choose N j : ℝ)) * (1 / (m : ℝ)) * ((j + 1 : ℕ) : ℝ) =
        1 / (Nat.choose N (j + 1) : ℝ) := by field_simp [hc0.ne', hc1.ne', hm_pos.ne']; linarith
    linear_combination (∑ B ∈ univ.powersetCard (j + 1), condSpinEnt μ Bᶜ f) * hc
  have heq2 : (1 / (Nat.choose N j : ℝ)) * ((1 / ((m : ℝ) * ((m : ℝ) - 1))) *
      (((j + 1 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) *
        ∑ C ∈ univ.powersetCard (j + 2), condSpinEnt μ Cᶜ f))) = avgCondEnt μ (j + 2) f := by
    rw [avgCondEnt]; have hc : (1 / (Nat.choose N j : ℝ)) * (1 / ((m : ℝ) * ((m : ℝ) - 1))) *
        ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) = 1 / (Nat.choose N (j + 2) : ℝ) := by
      field_simp [hc0.ne', hc2.ne', hm_pos.ne', hm1_pos.ne']; nlinarith [hch1, hch2]
    linear_combination (∑ C ∈ univ.powersetCard (j + 2), condSpinEnt μ Cᶜ f) * hc
  have hL : (1 / (Nat.choose N j : ℝ)) * (α * (∑ Λ ∈ univ.powersetCard j, condSpinEnt μ Λᶜ f -
      (1 / (m : ℝ)) * (((j + 1 : ℕ) : ℝ) * ∑ B ∈ univ.powersetCard (j + 1),
        condSpinEnt μ Bᶜ f))) = α * (avgCondEnt μ j f - avgCondEnt μ (j + 1) f) := by
    rw [mul_left_comm]; congr 1; rw [mul_sub, heq1]; rfl
  have hR : (1 / (Nat.choose N j : ℝ)) * ((1 / (m : ℝ)) * (((j + 1 : ℕ) : ℝ) *
      ∑ B ∈ univ.powersetCard (j + 1), condSpinEnt μ Bᶜ f) - (1 / ((m : ℝ) * ((m : ℝ) - 1))) *
      (((j + 1 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) *
        ∑ C ∈ univ.powersetCard (j + 2), condSpinEnt μ Cᶜ f))) =
      avgCondEnt μ (j + 1) f - avgCondEnt μ (j + 2) f := by rw [mul_sub, heq1, heq2]
  rwa [hL, hR] at hdiv

private lemma sum_choose_range (n k : ℕ) :
    ∑ m ∈ range n, (Nat.choose m k : ℝ) = (Nat.choose n (k + 1) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', Nat.cast_add, add_comm]

private lemma sum_Ico_choose_rev {N r R₀ : ℕ} (hrN : r ≤ N) :
    ∑ b ∈ Ico (N - r) N, (Nat.choose (N - 1 - b) R₀ : ℝ) = (Nat.choose r (R₀ + 1) : ℝ) := by
  rw [← sum_choose_range r R₀]; exact sum_bij (fun b _ ↦ N - 1 - b)
    (fun b hb ↦ mem_range.mpr (by have := mem_Ico.mp hb; omega))
    (fun b₁ hb₁ b₂ hb₂ h ↦ by have := mem_Ico.mp hb₁; have := mem_Ico.mp hb₂; omega)
    (fun m hm ↦ ⟨N - 1 - m, mem_Ico.mpr (by have := mem_range.mp hm; omega),
      by have := mem_range.mp hm; omega⟩) (fun _ _ ↦ rfl)

private lemma choose_pred_mul_eq {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    (N : ℝ) * (Nat.choose (N - 1) (r - 1) : ℝ) = (r : ℝ) * (Nat.choose N r : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (N - 1) (r - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hr1] at h
  have h' : (N : ℝ) * (Nat.choose (N - 1) (r - 1) : ℝ) = (Nat.choose N r : ℝ) * (r : ℝ) := by
    exact_mod_cast h
  linarith

private lemma choose_ratio_eq_blockEntropicConstant {N r R₀ : ℕ} (hRr : R₀ < r) (hrN : r ≤ N) :
    ((r : ℝ) / (N : ℝ)) * ((Nat.choose N (R₀ + 1) : ℝ) / (Nat.choose r (R₀ + 1) : ℝ)) =
      blockEntropicConstant N r R₀ := by
  induction R₀ with
  | zero =>
    simp [blockEntropicConstant_zero]; field_simp [(Nat.cast_ne_zero.mpr (by omega : N ≠ 0)),
      (Nat.cast_ne_zero.mpr (by omega : r ≠ 0))]
  | succ k ih =>
    rw [blockEntropicConstant_def, prod_Icc_succ_top (by omega : 1 ≤ k + 1),
      ← blockEntropicConstant_def, ← ih (by omega)]
    have hN1 : ((Nat.choose N (k + 2) : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) =
        ((Nat.choose N (k + 1) : ℕ) : ℝ) * ((N - (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N (k + 1)
    have hr1 : ((Nat.choose r (k + 2) : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) =
        ((Nat.choose r (k + 1) : ℕ) : ℝ) * ((r - (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq r (k + 1)
    rw [Nat.cast_sub (by omega : k + 1 ≤ N)] at hN1
    rw [Nat.cast_sub (by omega : k + 1 ≤ r)] at hr1
    have hcr1 : (Nat.choose r (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hcr2 : (Nat.choose r (k + 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hsub_ne : (r : ℝ) - ((k + 1 : ℕ) : ℝ) ≠ 0 := by
      have hk1 : ((k + 1 : ℕ) : ℝ) < r := by exact_mod_cast hRr
      linarith
    have hratio : (Nat.choose N (k + 2) : ℝ) / (Nat.choose r (k + 2) : ℝ) =
        ((Nat.choose N (k + 1) : ℝ) / (Nat.choose r (k + 1) : ℝ)) *
          (((N : ℝ) - ((k + 1 : ℕ) : ℝ)) / ((r : ℝ) - ((k + 1 : ℕ) : ℝ))) := by
      field_simp [hcr1, hcr2, hsub_ne]; nlinarith [hN1, hr1]
    rw [hratio]; push_cast; ring

/-- **Explicit block entropic factorization for `r > ⌈4γ/b²⌉` (`thm:entropic-factorization`,
Remark)**: for every `r` satisfying `Nat.ceil (4 * γ / b ^ 2) < r ≤ Fintype.card V`, the
block entropic factorization inequality holds with the explicit product constant
`blockEntropicConstant (Fintype.card V) r (Nat.ceil (4 * γ / b ^ 2))`. -/
theorem entropic_factorization_of_gt_ceil {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {γ b : ℝ} (hγ : 0 ≤ γ) (hsi : IsSpectrallyIndependent μ γ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hmb : IsMarginallyBounded μ b) {r : ℕ}
    (hRr : Nat.ceil (4 * γ / b ^ 2) < r) (hrN : r ≤ Fintype.card V)
    {f : (V → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ((r : ℝ) / (Fintype.card V : ℝ)) * spinEnt μ f ≤
      (blockEntropicConstant (Fintype.card V) r (Nat.ceil (4 * γ / b ^ 2)) /
        (Nat.choose (Fintype.card V) r : ℝ)) *
        ∑ S ∈ univ.powersetCard r, condSpinEnt μ S f := by
  let N := Fintype.card V; let R₀ := Nat.ceil (4 * γ / b ^ 2)
  let Δ (k : ℕ) : ℝ := avgCondEnt μ k f - avgCondEnt μ (k + 1) f
  let Γ (k : ℕ) : ℝ := (Nat.choose (N - 1 - k) R₀ : ℝ)
  have hΔ_nn (k) (hk : k < N) : 0 ≤ Δ k := sub_nonneg.mpr (avgCondEnt_antitone_step hμ hk hf)
  have hΓ_nn (k) : 0 ≤ Γ k := Nat.cast_nonneg _
  have hstep_rel (k) (hk : k + 1 < N) : Γ (k + 1) * Δ k ≤ Γ k * Δ (k + 1) := by
    let m := N - 1 - k
    have hΓk1 : Γ (k + 1) = (Nat.choose (m - 1) R₀ : ℝ) := by dsimp only [Γ]; congr 1
    by_cases hmR : m ≤ R₀
    · rw [hΓk1, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      exact mul_nonneg (hΓ_nn k) (hΔ_nn (k + 1) hk)
    · have hRm : R₀ < m := not_le.mp hmR; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hα_le : ((m - R₀ : ℕ) : ℝ) / (m : ℝ) ≤
          max 0 (1 - 4 * γ / (b ^ 2 * ((N - k : ℕ) - 1 : ℝ))) := by
        rw [show ((N - k : ℕ) : ℝ) - 1 = (m : ℝ) by
            rw [show m = N - k - 1 by omega, Nat.cast_sub (by omega : 1 ≤ N - k), Nat.cast_one],
          Nat.cast_sub hRm.le]
        refine le_trans ?_ (le_max_right 0 _)
        rw [sub_div, div_self hm_pos.ne', sub_le_sub_iff_left, div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right (Nat.le_ceil _) hm_pos.le
      have hcontr := (mul_le_mul_of_nonneg_right hα_le (hΔ_nn k (by omega))).trans
        (avgCondEnt_step_contraction hμ hγ hsi hb0 hb1 hmb (by omega) hf)
      have hbin : ((Nat.choose (m - 1) R₀ : ℕ) : ℝ) * (m : ℝ) =
          ((Nat.choose m R₀ : ℕ) : ℝ) * ((m - R₀ : ℕ) : ℝ) := by
        have h := Nat.choose_mul_succ_eq (m - 1) R₀
        rw [show m - 1 + 1 = m by omega] at h; exact_mod_cast h
      have hmul := mul_le_mul_of_nonneg_left hcontr (Nat.cast_nonneg (Nat.choose m R₀))
      rw [hΓk1]; change _ ≤ (Nat.choose m R₀ : ℝ) * Δ (k + 1)
      rwa [show (Nat.choose m R₀ : ℝ) * (((m - R₀ : ℕ) : ℝ) / (m : ℝ) * Δ k) =
          (Nat.choose (m - 1) R₀ : ℝ) * Δ k by
        field_simp [hm_pos.ne']; linear_combination -Δ k * hbin] at hmul
  have hcross (a b) (hab : a ≤ b) (hbN : b < N) : Δ a * Γ b ≤ Γ a * Δ b := by
    by_cases hRb : N - 1 - b < R₀
    · rw [show Γ b = 0 by simp [Γ, Nat.choose_eq_zero_of_lt hRb], mul_zero]
      exact mul_nonneg (hΓ_nn a) (hΔ_nn b hbN)
    · induction b, hab using Nat.le_induction with
      | base => exact le_of_eq (mul_comm _ _)
      | succ c hac ih =>
        have hΓc : 0 < Γ c := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        nlinarith [mul_le_mul_of_nonneg_right (ih (by omega) (by omega)) (hΓ_nn (c + 1)),
          mul_le_mul_of_nonneg_left (hstep_rel c hbN) (hΓ_nn a)]
  have htele : (∑ a ∈ range N, Δ a) * (∑ b ∈ Ico (N - r) N, Γ b) ≤
      (∑ a ∈ range N, Γ a) * (∑ b ∈ Ico (N - r) N, Δ b) := by
    rw [← sum_range_add_sum_Ico Δ (Nat.sub_le N r), ← sum_range_add_sum_Ico Γ (Nat.sub_le N r),
      add_mul, add_mul, mul_comm (∑ b ∈ Ico (N - r) N, Γ b), add_le_add_iff_right]
    simp_rw [sum_mul, mul_sum]; exact sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦
      hcross a b (by have := mem_range.mp ha; have := mem_Ico.mp hb; omega) (mem_Ico.mp hb).2
  have hΔ_all : ∑ a ∈ range N, Δ a = spinEnt μ f := by
    rw [show ∑ a ∈ range N, Δ a = avgCondEnt μ 0 f - avgCondEnt μ N f from
      sum_range_sub' (fun k ↦ avgCondEnt μ k f) N, avgCondEnt_zero hμ, avgCondEnt_card hμ, sub_zero]
  have hΔ_tail : ∑ b ∈ Ico (N - r) N, Δ b =
      (1 / (Nat.choose N r : ℝ)) * ∑ S ∈ univ.powersetCard r, condSpinEnt μ S f := by
    rw [Finset.sum_Ico_eq_sub _ (Nat.sub_le N r),
      show ∑ k ∈ range N, Δ k = avgCondEnt μ 0 f - avgCondEnt μ N f from
        sum_range_sub' (fun k ↦ avgCondEnt μ k f) N,
      show ∑ k ∈ range (N - r), Δ k = avgCondEnt μ 0 f - avgCondEnt μ (N - r) f from
        sum_range_sub' (fun k ↦ avgCondEnt μ k f) (N - r),
      avgCondEnt_card hμ, avgCondEnt_sub μ hrN]; ring
  rw [hΔ_all, hΔ_tail, show ∑ a ∈ range N, Γ a = (Nat.choose N (R₀ + 1) : ℝ) from by
    rw [← Nat.Ico_zero_eq_range, ← Nat.sub_self N]; exact sum_Ico_choose_rev le_rfl,
    sum_Ico_choose_rev hrN] at htele
  have hcr_pos : (0 : ℝ) < Nat.choose r (R₀ + 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htele hcr_pos.le)
    (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg N))
  rw [mul_div_cancel_right₀ _ hcr_pos.ne'] at h1; refine h1.trans_eq ?_
  linear_combination ((1 / (Nat.choose N r : ℝ)) *
    ∑ S ∈ univ.powersetCard r, condSpinEnt μ S f) * choose_ratio_eq_blockEntropicConstant hRr hrN

/-- **Remark after `thm:entropic-factorization`**: when `2 * R₀ ≤ r ≤ N` (`1 ≤ r`), the product
constant `blockEntropicConstant N r R₀` satisfies
`blockEntropicConstant N r R₀ ≤ ((N - R₀ : ℝ) / (r - R₀ : ℝ)) ^ R₀ ≤ (2 * N / r : ℝ) ^ R₀`. -/
theorem block_entropic_factorization_remark {N r R₀ : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hr2 : 2 * R₀ ≤ r) :
    blockEntropicConstant N r R₀ ≤ (((N - R₀ : ℕ) : ℝ) / ((r - R₀ : ℕ) : ℝ)) ^ R₀ ∧
      (((N - R₀ : ℕ) : ℝ) / ((r - R₀ : ℕ) : ℝ)) ^ R₀ ≤ (2 * (N : ℝ) / (r : ℝ)) ^ R₀ := by
  have hrR_pos : (0 : ℝ) < ((r - R₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRr : (R₀ : ℝ) < r := by exact_mod_cast (by omega : R₀ < r)
  have hrN' : (r : ℝ) ≤ N := by exact_mod_cast hrN
  refine ⟨?_, pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hrR_pos.le) ?_ R₀⟩
  · rw [blockEntropicConstant_def]
    calc ∏ i ∈ Icc 1 R₀, ((N - i : ℝ) / (r - i : ℝ))
        ≤ ∏ _i ∈ Icc 1 R₀, (((N - R₀ : ℕ) : ℝ) / ((r - R₀ : ℕ) : ℝ)) :=
          prod_le_prod₀ (fun i hi ↦ by
            have : (i : ℝ) ≤ R₀ := by exact_mod_cast (mem_Icc.mp hi).2
            exact div_nonneg (by linarith) (by linarith)) fun i hi ↦ by
            have : (i : ℝ) ≤ R₀ := by exact_mod_cast (mem_Icc.mp hi).2
            rw [Nat.cast_sub (by omega : R₀ ≤ N), Nat.cast_sub (by omega : R₀ ≤ r),
              div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      _ = _ := by rw [prod_const, Nat.card_Icc]; simp
  · rw [div_le_div_iff₀ hrR_pos (Nat.cast_pos.mpr (by omega)), Nat.cast_sub (by omega : R₀ ≤ N),
      Nat.cast_sub (by omega : R₀ ≤ r)]
    have h2 : 2 * (R₀ : ℝ) ≤ r := by exact_mod_cast hr2
    nlinarith

private lemma condSpinEnt_le_sum_singletons_of_isMarginallyBounded {μ : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 2) (hmb : IsMarginallyBounded μ b)
    (hconn : HasConnectedCondSupports μ) (B : Finset V) {f : (V → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    condSpinEnt μ B f ≤ 4 * b ^ (-(3 * (B.card : ℤ) + 1)) * ∑ v ∈ B, condSpinEnt μ {v} f := by
  rcases Nat.eq_zero_or_pos B.card with hB0 | hB1
  · rw [card_eq_zero.mp hB0, condSpinEnt_empty hμ f, sum_empty, mul_zero]
  · have hsum := sum_le_sum fun (τ : (Bᶜ : Finset V) → Fin q) (_ : τ ∈ univ) ↦
      show marginalSpinDist μ Bᶜ τ * spinEnt (condSpinDist μ Bᶜ τ) f ≤
          marginalSpinDist μ Bᶜ τ * (4 * b ^ (-(3 * (B.card : ℤ) + 1)) *
            ∑ v ∈ B, condSpinEnt (condSpinDist μ Bᶜ τ) {v} f) by
        rcases eq_or_lt_of_le (pinMass_nonneg hμ.nonneg Bᶜ τ) with h0 | hτ
        · simp [marginalSpinDist_def, ← h0]
        · refine mul_le_mul_of_nonneg_left ?_ hτ.le
          have hfac := entropic_factorization_of_isMarginallyBounded
            (isProbDist_restrictDist hμ B hτ) (by rw [Fintype.card_coe]; exact hB1) hb0 hb1
            (isMarginallyBounded_restrictDist hμ hmb B hτ)
            (hasConnectedCondSupports_restrictDist hμ hconn B hτ)
            (f := fun σ ↦ f (extendPin B τ σ)) (fun _ ↦ hf _)
          rw [Fintype.card_coe, spinEnt_restrictDist] at hfac
          refine hfac.trans_eq (congrArg _ ?_); rw [← sum_attach B]
          exact sum_congr rfl fun v _ ↦ by rw [condSpinEnt_restrictDist hμ B hτ, map_singleton]; rfl
    rw [← condSpinEnt_def] at hsum; refine hsum.trans_eq ?_
    simp_rw [mul_left_comm (marginalSpinDist μ Bᶜ _) (4 * b ^ (-(3 * (B.card : ℤ) + 1))),
      ← mul_sum]; congr 1
    simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun v hv ↦
      sum_marginalSpinDist_mul_condSpinEnt hμ (disjoint_singleton_left.mpr (notMem_compl.mpr hv)) f

omit [DecidableEq V] in
private lemma sum_powersetCard_sum_mem (r : ℕ) (g : V → ℝ) :
    ∑ S ∈ univ.powersetCard (r + 1), ∑ v ∈ S, g v =
      (Nat.choose (Fintype.card V - 1) r : ℝ) * ∑ v : V, g v := by
  classical
  trans ∑ S ∈ univ.powersetCard (r + 1), ∑ v : V, if v ∈ S then g v else 0
  · exact sum_congr rfl fun S _ ↦ by rw [← sum_filter (p := (· ∈ S))]; simp
  · rw [sum_comm, mul_sum]; refine sum_congr rfl fun v _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]; congr 1
    have hbij : ((univ.powersetCard (r + 1)).filter (v ∈ ·)).card =
        ((univ.erase v).powersetCard r).card :=
      card_bij (fun S _ ↦ S.erase v)
        (fun S hS ↦ mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ _, notMem_erase v S⟩,
          by rw [card_erase_of_mem (mem_filter.mp hS).2,
            (mem_powersetCard.mp (mem_filter.mp hS).1).2]; rfl⟩)
        (fun S₁ hS₁ S₂ hS₂ h ↦ by
          rw [← insert_erase (mem_filter.mp hS₁).2, h, insert_erase (mem_filter.mp hS₂).2])
        fun T hT ↦ have hvT : v ∉ T := fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hT).1 h)).1 rfl
          ⟨insert v T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
            by rw [card_insert_of_notMem hvT, (mem_powersetCard.mp hT).2]⟩,
            mem_insert_self v T⟩, erase_insert hvT⟩
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ v), card_univ]

private lemma singleSite_le_avg_block {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrN : r ≤ Fintype.card V) {f : (V → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (1 / (Fintype.card V : ℝ)) * ∑ v : V, condSpinEnt μ {v} f ≤
      (1 / (Nat.choose (Fintype.card V) r : ℝ)) *
        ∑ S ∈ univ.powersetCard r, condSpinEnt μ S f := by
  let N := Fintype.card V
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans hr1 hrN)
  have hcN_pos : (0 : ℝ) < Nat.choose N r := Nat.cast_pos.mpr (Nat.choose_pos hrN)
  have hcr1 : (0 : ℝ) < Nat.choose (N - 1) (r - 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmono : (Nat.choose (N - 1) (r - 1) : ℝ) * ∑ v : V, condSpinEnt μ {v} f ≤
      (r : ℝ) * ∑ S ∈ univ.powersetCard r, condSpinEnt μ S f := by
    have hps := sum_powersetCard_sum_mem (r - 1) (fun v : V ↦ condSpinEnt μ {v} f)
    rw [Nat.sub_add_cancel hr1] at hps; rw [← hps, mul_sum]
    exact sum_le_sum fun S hS ↦ (sum_le_sum fun v hv ↦
      condSpinEnt_mono hμ (singleton_subset_iff.mpr hv) hf).trans_eq
      (by rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hS).2])
  have hm := mul_le_mul_of_nonneg_left hmono (one_div_nonneg.mpr (mul_pos hN_pos hcr1).le)
  have hch := choose_pred_mul_eq (N := N) hr1 hrN
  rwa [show (1 / ((N : ℝ) * (Nat.choose (N - 1) (r - 1) : ℝ))) *
      ((Nat.choose (N - 1) (r - 1) : ℝ) * ∑ v : V, condSpinEnt μ {v} f) =
      (1 / (N : ℝ)) * ∑ v : V, condSpinEnt μ {v} f by field_simp [hN_pos.ne', hcr1.ne'],
    show (1 / ((N : ℝ) * (Nat.choose (N - 1) (r - 1) : ℝ))) *
      ((r : ℝ) * ∑ S ∈ univ.powersetCard r, condSpinEnt μ S f) =
      (1 / (Nat.choose N r : ℝ)) * ∑ S ∈ univ.powersetCard r, condSpinEnt μ S f by
      rw [hch]; field_simp [hr_pos.ne', hcN_pos.ne']] at hm

/-- **Single-site entropic factorization (`r = 1` case of `thm:entropic-factorization`)**: under
spectral independence, marginal boundedness, and connected conditional supports, there exists
`C > 0` depending only on `Fintype.card V`, `γ`, `b` with
`spinEnt μ f ≤ C * ∑ v, condSpinEnt μ {v} f` for all `f ≥ 0`. -/
theorem singleSite_entropic_factorization {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {γ b : ℝ} (hγ : 0 ≤ γ) (hsi : IsSpectrallyIndependent μ γ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hmb : IsMarginallyBounded μ b) (hconn : HasConnectedCondSupports μ) :
    ∃ C > 0, ∀ f : (V → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
      spinEnt μ f ≤ C * ∑ v : V, condSpinEnt μ {v} f := by
  let N := Fintype.card V; let R₀ := Nat.ceil (4 * γ / b ^ 2); by_cases hRN : R₀ + 1 ≤ N
  · let C := blockEntropicConstant N (R₀ + 1) R₀ * (4 * b ^ (-(3 * ((R₀ + 1 : ℕ) : ℤ) + 1)))
    refine ⟨C, mul_pos (blockEntropicConstant_pos (Nat.lt_succ_self R₀) hRN)
      (mul_pos (by norm_num) (zpow_pos hb0 _)), fun f hf ↦ ?_⟩
    have hblk :=
      entropic_factorization_of_gt_ceil hμ hγ hsi hb0 hb1 hmb (Nat.lt_succ_self R₀) hRN hf
    have hsum_le : ∑ S ∈ univ.powersetCard (R₀ + 1), condSpinEnt μ S f ≤
        (4 * b ^ (-(3 * ((R₀ + 1 : ℕ) : ℤ) + 1))) *
          ((Nat.choose (N - 1) R₀ : ℝ) * ∑ v : V, condSpinEnt μ {v} f) := by
      rw [← sum_powersetCard_sum_mem R₀, mul_sum]; exact sum_le_sum fun S hS ↦ by
        simpa [(mem_powersetCard.mp hS).2] using
          condSpinEnt_le_sum_singletons_of_isMarginallyBounded hμ hb0 hb1 hmb hconn S hf
    have hch : (Nat.choose (N - 1) R₀ : ℝ) / (Nat.choose N (R₀ + 1) : ℝ) =
        ((R₀ + 1 : ℕ) : ℝ) / (N : ℝ) := by
      have hmul := choose_pred_mul_eq (N := N) (r := R₀ + 1) (Nat.succ_pos R₀) hRN
      rw [show R₀ + 1 - 1 = R₀ by omega] at hmul
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hRN).ne')
        (Nat.cast_ne_zero.mpr (by omega))]; linarith
    have hcomb := hblk.trans (mul_le_mul_of_nonneg_left hsum_le
      (div_nonneg (blockEntropicConstant_pos (Nat.lt_succ_self R₀) hRN).le (Nat.cast_nonneg _)))
    have hrhs : (blockEntropicConstant N (R₀ + 1) R₀ / (Nat.choose N (R₀ + 1) : ℝ)) *
        (4 * b ^ (-(3 * ((R₀ + 1 : ℕ) : ℤ) + 1)) *
          ((Nat.choose (N - 1) R₀ : ℝ) * ∑ v : V, condSpinEnt μ {v} f)) =
        (((R₀ + 1 : ℕ) : ℝ) / (N : ℝ)) * (C * ∑ v : V, condSpinEnt μ {v} f) := by
      dsimp only [C]; linear_combination
        (blockEntropicConstant N (R₀ + 1) R₀ * (4 * b ^ (-(3 * ((R₀ + 1 : ℕ) : ℤ) + 1))) *
          ∑ v : V, condSpinEnt μ {v} f) * hch
    rw [hrhs] at hcomb; exact le_of_mul_le_mul_left hcomb
      (div_pos (Nat.cast_pos.mpr (Nat.succ_pos R₀)) (Nat.cast_pos.mpr (by omega)))
  · rcases Nat.eq_zero_or_pos N with hN0 | hN1
    · refine ⟨1, zero_lt_one, fun f _ ↦ ?_⟩
      have hE : IsEmpty V := Fintype.card_eq_zero_iff.mp hN0
      rw [spinEnt_of_unique hμ (x₀ := hE.elim) fun x hx ↦ absurd (funext fun v ↦ hE.elim v) hx,
        sum_eq_zero fun v _ ↦ hE.elim v, mul_zero]
    · exact ⟨4 * b ^ (-(3 * (N : ℤ) + 1)), mul_pos (by norm_num) (zpow_pos hb0 _), fun _ hf ↦
        entropic_factorization_of_isMarginallyBounded hμ hN1 hb0 hb1 hmb hconn hf⟩

/-- **Theorem (`thm:entropic-factorization`, `eq:block-entropic-factorization`, `[CLV26]`)**:
if `μ` is `γ`-spectrally independent (`0 ≤ γ`), `b`-marginally bounded (`0 < b ≤ 1/2`), and has
connected conditional supports, then for every `1 ≤ r ≤ Fintype.card V` there exists `C_r > 0`
satisfying the `r`-block entropic factorization inequality; moreover, when `2 * R₀ ≤ r`
(`R₀ = ⌈4γ/b²⌉`), one may take `C_r = blockEntropicConstant (Fintype.card V) r R₀ ≤
((N - R₀) / (r - R₀)) ^ R₀ ≤ (2 * N / r) ^ R₀`. -/
theorem exists_block_entropic_factorization {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {γ b : ℝ} (hγ : 0 ≤ γ) (hsi : IsSpectrallyIndependent μ γ) (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hmb : IsMarginallyBounded μ b) (hconn : HasConnectedCondSupports μ)
    {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ Fintype.card V) :
    ∃ C_r > 0,
      (∀ f : (V → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
        ((r : ℝ) / (Fintype.card V : ℝ)) * spinEnt μ f ≤
          (C_r / (Nat.choose (Fintype.card V) r : ℝ)) *
            ∑ S ∈ univ.powersetCard r, condSpinEnt μ S f) ∧
      (2 * Nat.ceil (4 * γ / b ^ 2) ≤ r →
        C_r ≤ (((Fintype.card V - Nat.ceil (4 * γ / b ^ 2) : ℕ) : ℝ) /
            ((r - Nat.ceil (4 * γ / b ^ 2) : ℕ) : ℝ)) ^ Nat.ceil (4 * γ / b ^ 2) ∧
          (((Fintype.card V - Nat.ceil (4 * γ / b ^ 2) : ℕ) : ℝ) /
            ((r - Nat.ceil (4 * γ / b ^ 2) : ℕ) : ℝ)) ^ Nat.ceil (4 * γ / b ^ 2) ≤
            (2 * (Fintype.card V : ℝ) / (r : ℝ)) ^ Nat.ceil (4 * γ / b ^ 2)) := by
  let N := Fintype.card V; let R₀ := Nat.ceil (4 * γ / b ^ 2); by_cases hRr : R₀ < r
  · exact ⟨blockEntropicConstant N r R₀, blockEntropicConstant_pos hRr hrN,
      fun _ hf ↦ entropic_factorization_of_gt_ceil hμ hγ hsi hb0 hb1 hmb hRr hrN hf,
      fun hr2 ↦ block_entropic_factorization_remark hr1 hrN hr2⟩
  · obtain ⟨C₁, hC₁_pos, hC₁⟩ := singleSite_entropic_factorization hμ hγ hsi hb0 hb1 hmb hconn
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans hr1 hrN)
    refine ⟨(r : ℝ) * C₁, mul_pos hr_pos hC₁_pos, fun f hf ↦ ?_, fun hr2 ↦ absurd (by omega) hRr⟩
    calc ((r : ℝ) / (N : ℝ)) * spinEnt μ f
        ≤ ((r : ℝ) / (N : ℝ)) * (C₁ * ∑ v : V, condSpinEnt μ {v} f) :=
          mul_le_mul_of_nonneg_left (hC₁ f hf) (div_nonneg hr_pos.le hN_pos.le)
      _ = ((r : ℝ) * C₁) * ((1 / (N : ℝ)) * ∑ v : V, condSpinEnt μ {v} f) := by ring
      _ ≤ ((r : ℝ) * C₁) *
          ((1 / (Nat.choose N r : ℝ)) * ∑ S ∈ univ.powersetCard r, condSpinEnt μ S f) :=
          mul_le_mul_of_nonneg_left (singleSite_le_avg_block hμ hr1 hrN hf)
            (mul_nonneg hr_pos.le hC₁_pos.le)
      _ = ((r : ℝ) * C₁ / (Nat.choose N r : ℝ)) *
          ∑ S ∈ univ.powersetCard r, condSpinEnt μ S f := by ring

end DownwardInduction

/-! ### 4. Poincaré inequality and relaxation time -/

section RelaxationFromEntropic
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Continuous-time single-site Glauber dynamics generator `L = ∑_{v ∈ V} (K_v - I)`
(`prop:entropic-factorization-to-relaxation-time`). -/
noncomputable def singleSiteContinuousGen (μ : (V → Fin q) → ℝ) :
    Matrix (V → Fin q) (V → Fin q) ℝ :=
  fun x y ↦ ∑ v : V, (blockHeatBathKernel μ {v} x y - if x = y then 1 else 0)

lemma singleSiteContinuousGen_def (μ : (V → Fin q) → ℝ) (x y : V → Fin q) :
    singleSiteContinuousGen μ x y =
      ∑ v : V, (blockHeatBathKernel μ {v} x y - if x = y then 1 else 0) := rfl

/-- The Dirichlet energy of `singleSiteContinuousGen μ` equals `∑ v : V, condSpinVar μ {v} g`. -/
theorem spinDirichletEnergy_singleSiteContinuousGen {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (g : (V → Fin q) → ℝ) :
    spinDirichletEnergy μ (singleSiteContinuousGen μ) g = ∑ v : V, condSpinVar μ {v} g := by
  have hL : singleSiteContinuousGen μ =
      blockDynamicsGen μ (univ.image fun v : V ↦ ({v} : Finset V)) (fun _ ↦ 1) := by
    ext x y; change ∑ v : V, (blockHeatBathKernel μ {v} x y - if x = y then 1 else 0) =
      ∑ S ∈ univ.image (fun v : V ↦ ({v} : Finset V)),
        (1 : ℝ) * (blockHeatBathKernel μ S x y - if x = y then 1 else 0)
    rw [sum_image fun _ _ _ _ h ↦ singleton_injective h]
    exact sum_congr rfl fun _ _ ↦ (one_mul _).symm
  rw [hL, spinDirichletEnergy_blockDynamicsGen hμ,
    sum_image fun _ _ _ _ h ↦ singleton_injective h]
  exact sum_congr rfl fun _ _ ↦ one_mul _

private lemma abs_one_add_mul_log_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |(1 + t) * Real.log (1 + t) - t - t ^ 2 / 2| ≤ |t| ^ 3 := by
  let ψ : ℝ → ℝ := fun s ↦ (1 + s) * Real.log (1 + s) - s - s ^ 2 / 2
  let ψ₁ : ℝ → ℝ := fun s ↦ ψ s + (2 / 3) * s ^ 3
  have h1s {s : ℝ} (hs : -1 / 2 ≤ s) : 0 < 1 + s := by linarith
  have hψd {s : ℝ} (hs : -1 / 2 ≤ s) : HasDerivAt ψ (Real.log (1 + s) - s) s := by
    have h1 : HasDerivAt (fun u ↦ 1 + u) 1 s := by simpa using (hasDerivAt_id' s).const_add 1
    have h2 : HasDerivAt (fun u ↦ (1 + u) * Real.log (1 + u))
        (1 * Real.log (1 + s) + (1 + s) * ((1 + s)⁻¹ * 1)) s :=
      h1.mul ((Real.hasDerivAt_log (h1s hs).ne').comp s h1)
    have hd : HasDerivAt ψ (1 * Real.log (1 + s) + (1 + s) * ((1 + s)⁻¹ * 1) - 1 - s) s :=
      (h2.sub (hasDerivAt_id' s)).sub (by
        convert ((hasDerivAt_id' s).pow 2).div_const 2 using 1; ring)
    rwa [show 1 * Real.log (1 + s) + (1 + s) * ((1 + s)⁻¹ * 1) - 1 - s = Real.log (1 + s) - s by
      field_simp [(h1s hs).ne']; ring] at hd
  have hψ₁d {s : ℝ} (hs : -1 / 2 ≤ s) : HasDerivAt ψ₁ (Real.log (1 + s) - s + 2 * s ^ 2) s :=
    (hψd hs).add (by convert ((hasDerivAt_id' s).pow 3).const_mul (2 / 3 : ℝ) using 1; ring)
  have hanti : AntitoneOn ψ (Set.Ici (-1 / 2)) := antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun s hs ↦ (hψd hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hψd (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hψd (interior_subset hs)).deriv, sub_nonpos]
      linarith [Real.log_le_sub_one_of_pos (h1s (interior_subset hs))]
  have hmono : MonotoneOn ψ₁ (Set.Ici (-1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun s hs ↦ (hψ₁d hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hψ₁d (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      have hs' : -1 / 2 ≤ s := interior_subset hs; rw [(hψ₁d hs').deriv]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (h1s hs')); rw [Real.log_inv] at hinv
      have h1 : 1 - (1 + s)⁻¹ - s + 2 * s ^ 2 = s ^ 2 * (1 + 2 * s) / (1 + s) := by
        field_simp [(h1s hs').ne']; ring
      linarith [div_nonneg (mul_nonneg (sq_nonneg s) (by linarith : 0 ≤ 1 + 2 * s)) (h1s hs').le]
  have hmt : t ∈ Set.Ici (-1 / 2 : ℝ) := by change -1 / 2 ≤ t; linarith [(abs_le.mp ht).1]
  have hm0 : (0 : ℝ) ∈ Set.Ici (-1 / 2 : ℝ) := by norm_num
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ₁0 : ψ₁ 0 = 0 := by simp [ψ₁, ψ]
  rw [abs_le]; rcases le_total 0 t with ht0 | ht0
  · have h1 := hψ0 ▸ hanti hm0 hmt ht0; have h2 := hψ₁0 ▸ hmono hm0 hmt ht0
    rw [abs_of_nonneg ht0]; dsimp only [ψ, ψ₁] at h1 h2 ⊢
    exact ⟨by nlinarith [pow_nonneg ht0 3], by linarith [pow_nonneg ht0 3]⟩
  · have h1 := hψ0 ▸ hanti hmt hm0 ht0; have h2 := hψ₁0 ▸ hmono hmt hm0 ht0
    rw [abs_of_nonpos ht0]; dsimp only [ψ, ψ₁] at h1 h2 ⊢
    have h3 : 0 ≤ (-t) ^ 3 := pow_nonneg (by linarith) 3
    have h4 : t ^ 3 = -((-t) ^ 3) := by ring
    exact ⟨by linarith, by linarith⟩

private lemma abs_spinEnt_one_add_mul_sub_half_sq_var {ν : (V → Fin q) → ℝ} (hν : IsProbDist ν)
    (g : (V → Fin q) → ℝ) {M ε : ℝ} (hM : ∀ x, |g x| ≤ M) (hε0 : 0 ≤ ε) (hεM : ε * M ≤ 1 / 2) :
    |spinEnt ν (fun x ↦ 1 + ε * g x) - (ε ^ 2 / 2) * spinVar ν g| ≤ 2 * (ε * M) ^ 3 := by
  let m := spinExpect ν g; have hm_abs : |m| ≤ M := calc
    |∑ x, ν x * g x| ≤ ∑ x, |ν x * g x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ν x * M := sum_le_sum fun x _ ↦ by
        rw [abs_mul, abs_of_nonneg (hν.nonneg x)]
        exact mul_le_mul_of_nonneg_left (hM x) (hν.nonneg x)
    _ = M := by rw [← sum_mul, hν.sum_eq_one, one_mul]
  let ψ (t : ℝ) : ℝ := (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2
  have hident : spinEnt ν (fun x ↦ 1 + ε * g x) - (ε ^ 2 / 2) * spinVar ν g =
      (∑ x, ν x * ψ (ε * g x)) - ψ (ε * m) := by
    rw [spinEnt_def, spinExpect_add, spinExpect_const hν, spinExpect_smul, spinVar_def,
      spinExpect_def]; dsimp only [ψ]; simp_rw [mul_sub, sum_sub_distrib]
    rw [show ∑ x, ν x * (ε * g x) = ε * m by
          rw [show m = ∑ x, ν x * g x from rfl, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
        show ∑ x, ν x * ((ε * g x) ^ 2 / 2) = (ε ^ 2 / 2) * ∑ x, ν x * g x ^ 2 by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
    change _ - (1 + ε * m) * Real.log (1 + ε * m) -
      ((ε ^ 2 / 2) * (∑ x, ν x * g x ^ 2) - (ε ^ 2 / 2) * m ^ 2) = _; ring
  have hpt {y : ℝ} (hy : |y| ≤ M) : |ψ (ε * y)| ≤ (ε * M) ^ 3 := by
    have hle : |ε * y| ≤ ε * M := by
      rw [abs_mul, abs_of_nonneg hε0]; exact mul_le_mul_of_nonneg_left hy hε0
    exact (abs_one_add_mul_log_sub_le (hle.trans hεM)).trans (pow_le_pow_left₀ (abs_nonneg _) hle 3)
  rw [hident]; calc |(∑ x, ν x * ψ (ε * g x)) - ψ (ε * m)|
      ≤ (∑ x, |ν x * ψ (ε * g x)|) + |ψ (ε * m)| :=
        (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ (∑ x, ν x * (ε * M) ^ 3) + (ε * M) ^ 3 := add_le_add (sum_le_sum fun x _ ↦ by
        rw [abs_mul, abs_of_nonneg (hν.nonneg x)]
        exact mul_le_mul_of_nonneg_left (hpt (hM x)) (hν.nonneg x)) (hpt hm_abs)
    _ = 2 * (ε * M) ^ 3 := by rw [← sum_mul, hν.sum_eq_one, one_mul]; ring

private lemma poincare_weighted_of_entropic_factorization {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {B : Finset (Finset V)} {w : Finset V → ℝ} (hw : ∀ b ∈ B, 0 ≤ w b) {C : ℝ} (hC : 0 ≤ C)
    (hent : ∀ f : (V → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
      spinEnt μ f ≤ C * ∑ b ∈ B, w b * condSpinEnt μ b f) (g : (V → Fin q) → ℝ) :
    spinVar μ g ≤ C * ∑ b ∈ B, w b * condSpinVar μ b g := by
  let M : ℝ := 1 + ∑ x : V → Fin q, |g x|
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (by positivity))
  have hM (x) : |g x| ≤ M :=
    (single_le_sum (fun y _ ↦ abs_nonneg (g y)) (mem_univ x)).trans (by linarith)
  have hcond_err (b : Finset V) {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ 1 / 2) :
      condSpinEnt μ b (fun x ↦ 1 + ε * g x) ≤
        (ε ^ 2 / 2) * condSpinVar μ b g + 2 * (ε * M) ^ 3 := by
    rw [condSpinEnt_def, condSpinVar_def]
    calc _ ≤ ∑ τ : (bᶜ : Finset V) → Fin q, marginalSpinDist μ bᶜ τ *
            ((ε ^ 2 / 2) * spinVar (condSpinDist μ bᶜ τ) g + 2 * (ε * M) ^ 3) :=
          sum_le_sum fun τ _ ↦ by
            rcases eq_or_lt_of_le (pinMass_nonneg hμ.nonneg bᶜ τ) with h0 | hτ
            · simp [marginalSpinDist_def, ← h0]
            · have herr := (abs_le.mp (abs_spinEnt_one_add_mul_sub_half_sq_var
                (isProbDist_condSpinDist hμ hτ) g hM hε0 hεM)).2
              exact mul_le_mul_of_nonneg_left (by linarith) hτ.le
      _ = _ := by
          simp_rw [mul_add, sum_add_distrib, ← sum_mul,
            (isProbDist_marginalSpinDist hμ bᶜ).sum_eq_one, one_mul,
            mul_left_comm _ (ε ^ 2 / 2), ← mul_sum]
  have hbound (ε : ℝ) (hε : 0 < ε) (hεM : ε * M ≤ 1 / 2) :
      spinVar μ g ≤ C * ∑ b ∈ B, w b * condSpinVar μ b g +
        4 * M ^ 3 * (1 + C * ∑ b ∈ B, w b) * ε := by
    have hf : ∀ x, 0 ≤ 1 + ε * g x := fun x ↦ by
      have : |ε * g x| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hε.le]; exact (mul_le_mul_of_nonneg_left (hM x) hε.le).trans hεM
      linarith [(abs_le.mp this).1]
    have hL := (abs_le.mp (abs_spinEnt_one_add_mul_sub_half_sq_var hμ g hM hε.le hεM)).1
    have hR : ∑ b ∈ B, w b * condSpinEnt μ b (fun x ↦ 1 + ε * g x) ≤
        (ε ^ 2 / 2) * ∑ b ∈ B, w b * condSpinVar μ b g + (∑ b ∈ B, w b) * (2 * (ε * M) ^ 3) :=
      (sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hcond_err b hε.le hεM) (hw b hb)).trans_eq
        (by simp_rw [mul_add, sum_add_distrib, ← sum_mul, mul_left_comm _ (ε ^ 2 / 2), ← mul_sum])
    have hcomb : (ε ^ 2 / 2) * spinVar μ g ≤ (ε ^ 2 / 2) * (C * ∑ b ∈ B, w b * condSpinVar μ b g) +
        (2 * (ε * M) ^ 3) * (1 + C * ∑ b ∈ B, w b) := by
      have h1 := (hent _ hf).trans (mul_le_mul_of_nonneg_left hR hC); linarith
    have hdiv := div_le_div_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ ε ^ 2 / 2)
    rwa [show (ε ^ 2 / 2) * spinVar μ g / (ε ^ 2 / 2) = spinVar μ g by field_simp [hε.ne'],
      show ((ε ^ 2 / 2) * (C * ∑ b ∈ B, w b * condSpinVar μ b g) +
        2 * (ε * M) ^ 3 * (1 + C * ∑ b ∈ B, w b)) / (ε ^ 2 / 2) =
        C * ∑ b ∈ B, w b * condSpinVar μ b g + 4 * M ^ 3 * (1 + C * ∑ b ∈ B, w b) * ε by
        field_simp [hε.ne']; ring] at hdiv
  by_contra hlt; push Not at hlt; let K : ℝ := 4 * M ^ 3 * (1 + C * ∑ b ∈ B, w b)
  have hK_pos : 0 < K := mul_pos (mul_pos (by norm_num) (pow_pos hM_pos 3))
    (by linarith [mul_nonneg hC (sum_nonneg hw)])
  let δ : ℝ := spinVar μ g - C * ∑ b ∈ B, w b * condSpinVar μ b g
  have hδ : 0 < δ := sub_pos.mpr hlt
  let ε : ℝ := min (1 / (2 * M)) (δ / (2 * K))
  have hεM : ε * M ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le).trans_eq
    (by field_simp [hM_pos.ne'])
  have hεK : K * ε ≤ δ / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_eq
    (by field_simp [hK_pos.ne'])
  linarith [hbound ε (lt_min (by positivity) (by positivity)) hεM]

private lemma spectralGap_pos_and_relaxationTime_le_of_poincare {ν : (V → Fin q) → ℝ}
    {L : Matrix (V → Fin q) (V → Fin q) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hPoin : ∀ g : (V → Fin q) → ℝ, markovVar ν g ≤ C * spinDirichletEnergy ν L g)
    (hne : ∃ f : (V → Fin q) → ℝ, 0 < spinVar ν f) :
    0 < spinSpectralGap ν L ∧ discRelaxationTime ν L ≤ C := by
  obtain ⟨f₀, hf₀⟩ := hne; have hC_pos : 0 < C := by
    by_contra hC0; have hP := hPoin f₀
    rw [le_antisymm (not_lt.mp hC0) hC, zero_mul] at hP; change spinVar ν f₀ ≤ 0 at hP; linarith
  have hgap : 1 / C ≤ spinSpectralGap ν L := le_csInf ⟨_, f₀, hf₀, rfl⟩ fun _ ⟨g, hg, hr⟩ ↦
    hr ▸ (div_le_div_iff₀ hC_pos hg).mpr (by rw [one_mul, mul_comm]; exact hPoin g)
  exact ⟨lt_of_lt_of_le (div_pos one_pos hC_pos) hgap, discRelaxationTime_le_of_poincare hC hPoin⟩

/-- **Proposition (`prop:entropic-factorization-to-relaxation-time`, Poincaré inequality,
`[CLV26, Fact 3.5]`)**: if `spinEnt μ f ≤ C * ∑ v ∈ S, condSpinEnt μ {v} f` holds for all
nonnegative observables `f ≥ 0` on `S : Finset V`, then the corresponding Poincaré
inequality `spinVar μ g ≤ C * ∑ v ∈ S, condSpinVar μ {v} g` holds for every `g`. -/
theorem poincare_subset_of_entropic_factorization {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (S : Finset V) {C : ℝ} (hC : 0 ≤ C) (hent : ∀ f : (V → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
      spinEnt μ f ≤ C * ∑ v ∈ S, condSpinEnt μ {v} f) (g : (V → Fin q) → ℝ) :
    spinVar μ g ≤ C * ∑ v ∈ S, condSpinVar μ {v} g := by
  have h := poincare_weighted_of_entropic_factorization hμ (B := S.image fun v ↦ ({v} : Finset V))
    (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hC (fun f hf ↦ by
      rw [sum_image fun _ _ _ _ heq ↦ singleton_injective heq]; simpa using hent f hf) g
  rw [sum_image fun _ _ _ _ heq ↦ singleton_injective heq] at h; simpa using h

/-- **Proposition (`prop:entropic-factorization-to-relaxation-time`, `[CLV26, Fact 3.5]`)**:
single-site entropic factorization `spinEnt μ f ≤ C * ∑ v : V, condSpinEnt μ {v} f` implies the
Poincaré inequality `spinVar μ g ≤ C * ∑ v : V, condSpinVar μ {v} g =
C * spinDirichletEnergy μ (singleSiteContinuousGen μ) g`. -/
theorem poincare_of_entropic_factorization {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {C : ℝ} (hC : 0 ≤ C) (hent : ∀ f : (V → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
      spinEnt μ f ≤ C * ∑ v : V, condSpinEnt μ {v} f) (g : (V → Fin q) → ℝ) :
    spinVar μ g ≤ C * ∑ v : V, condSpinVar μ {v} g ∧
      C * ∑ v : V, condSpinVar μ {v} g = C * spinDirichletEnergy μ (singleSiteContinuousGen μ) g :=
  ⟨poincare_subset_of_entropic_factorization hμ univ hC hent g,
    by rw [spinDirichletEnergy_singleSiteContinuousGen hμ.nonneg]⟩

/-- **Proposition (`prop:entropic-factorization-to-relaxation-time`, relaxation time bound)**:
single-site entropic factorization with constant `C ≥ 0` implies
`discRelaxationTime μ (singleSiteContinuousGen μ) ≤ C`. -/
theorem discRelaxationTime_le_of_entropic_factorization {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {C : ℝ} (hC : 0 ≤ C) (hent : ∀ f : (V → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
      spinEnt μ f ≤ C * ∑ v : V, condSpinEnt μ {v} f) :
    discRelaxationTime μ (singleSiteContinuousGen μ) ≤ C :=
  discRelaxationTime_le_of_poincare hC fun g ↦
    let h := poincare_of_entropic_factorization hμ hC hent g; h.1.trans_eq h.2

/-- Within-block relaxation-time bound matching the `hwithin` interface of
`markov_chain_comparison`: if `condSpinDist μ bᶜ τ` satisfies single-site entropic factorization
on `b` with constant `R ≥ 0`, then whenever `condSpinDist μ bᶜ τ` has a non-constant observable,
`0 < spinSpectralGap (condSpinDist μ bᶜ τ) (withinBlockGen μ b τ)` and
`discRelaxationTime (condSpinDist μ bᶜ τ) (withinBlockGen μ b τ) ≤ R`. -/
theorem withinBlockGen_spectralGap_pos_and_relaxationTime_le {μ : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) (b : Finset V) {τ : (bᶜ : Finset V) → Fin q} (hτ : 0 < pinMass μ bᶜ τ)
    {R : ℝ} (hR : 0 ≤ R) (hent : ∀ f : (V → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
      spinEnt (condSpinDist μ bᶜ τ) f ≤ R * ∑ v ∈ b, condSpinEnt (condSpinDist μ bᶜ τ) {v} f)
    (hne : ∃ f : (V → Fin q) → ℝ, 0 < spinVar (condSpinDist μ bᶜ τ) f) :
    0 < spinSpectralGap (condSpinDist μ bᶜ τ) (withinBlockGen μ b τ) ∧
      discRelaxationTime (condSpinDist μ bᶜ τ) (withinBlockGen μ b τ) ≤ R :=
  spectralGap_pos_and_relaxationTime_le_of_poincare hR (fun g ↦ by
    rw [spinDirichletEnergy_withinBlockGen hμ b hτ g]
    exact poincare_subset_of_entropic_factorization (isProbDist_condSpinDist hμ hτ) b hR hent g) hne

/-- Block-dynamics spectral gap positivity and relaxation-time bound from block entropic
factorization, matching the `hTB` interface of `markov_chain_comparison`. -/
theorem blockDynamicsGen_spectralGap_pos_and_relaxationTime_le {μ : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) {B : Finset (Finset V)} {w : Finset V → ℝ} (hw : ∀ b ∈ B, 0 ≤ w b)
    {C : ℝ} (hC : 0 ≤ C) (hent : ∀ f : (V → Fin q) → ℝ, (∀ x, 0 ≤ f x) →
      spinEnt μ f ≤ C * ∑ b ∈ B, w b * condSpinEnt μ b f)
    (hne : ∃ f : (V → Fin q) → ℝ, 0 < spinVar μ f) :
    0 < spinSpectralGap μ (blockDynamicsGen μ B w) ∧
      discRelaxationTime μ (blockDynamicsGen μ B w) ≤ C :=
  spectralGap_pos_and_relaxationTime_le_of_poincare hC (fun g ↦ by
    rw [spinDirichletEnergy_blockDynamicsGen hμ.nonneg]
    exact poincare_weighted_of_entropic_factorization hμ hw hC hent g) hne

end RelaxationFromEntropic

end Papers.arxiv_2610_25391
