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
public import Papers.arxiv_2610_25391.EntropicFactorization
public import Papers.arxiv_2610_25391.MarkovComparison
public import Papers.arxiv_2610_25391.SpinPrimitives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# One-Step Entropy Contraction from Spectral Independence

Conditional pinning transfer, subset restriction, and the one-step local-to-global entropy
contraction bound (`[CLV26, Lemma 2.4]`) used in the downward induction for block entropic
factorization (`thm:entropic-factorization`, `arXiv:2610.25391v2`).
All declarations reside in `namespace Papers.arxiv_2610_25391`.

* Source correspondence: `section/rapid-mixing.tex`, lines 191--211.
* Source discrepancies: None.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_25391

/-! ### 1. Conditional pinning transfer and subset restriction -/

section ConditionalTransfer
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Conditional spin probability vanishes outside configs agreeing with the pinning. -/
lemma condSpinDist_apply_of_not (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q)
    {x : V → Fin q} (hx : ¬ ∀ v : Λ, x v.1 = τ v) : condSpinDist μ Λ τ x = 0 :=
  condSpinDist_def μ Λ τ ▸ ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma condSpinDist_nonneg {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V)
    (τ : Λ → Fin q) (x : V → Fin q) : 0 ≤ condSpinDist μ Λ τ x := by
  rw [condSpinDist_def]; dsimp only
  split_ifs <;> [exact div_nonneg (hμ x) (pinMass_nonneg hμ Λ τ); exact le_rfl]

private lemma agree_of_condSpinDist_pos {μ : (V → Fin q) → ℝ} {Λ : Finset V} {τ : Λ → Fin q}
    {x : V → Fin q} (hx : 0 < condSpinDist μ Λ τ x) : ∀ w : Λ, x w.1 = τ w :=
  by_contra fun h ↦ lt_irrefl 0 (condSpinDist_apply_of_not μ Λ τ h ▸ hx)

private lemma pos_of_condSpinDist_pos {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) {Λ : Finset V}
    {τ : Λ → Fin q} {x : V → Fin q} (hx : 0 < condSpinDist μ Λ τ x) : 0 < μ x := by
  by_contra hle; have hx0 := le_antisymm (not_lt.mp hle) (hμ x)
  rw [condSpinDist_def] at hx; dsimp only at hx; simp [hx0] at hx

private lemma pinMass_empty {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (τ : (∅ : Finset V) → Fin q) :
    pinMass μ ∅ τ = 1 := by
  rw [pinMass_def, filter_true_of_mem fun _ _ v ↦ False.elim (notMem_empty v.1 v.2), hμ.sum_eq_one]

private lemma condSpinDist_empty {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (τ : (∅ : Finset V) → Fin q) : condSpinDist μ ∅ τ = μ := by
  ext x; rw [condSpinDist_def, pinMass_empty hμ τ]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun v ↦ False.elim (notMem_empty v.1 v.2)) h, div_one]

private lemma condSpinDist_condSpinDist_eq {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {Λ₁ Λ₂ : Finset V} {τ₁ : Λ₁ → Fin q} {τ₂ : Λ₂ → Fin q}
    (hτ₁ : 0 < pinMass μ Λ₁ τ₁) (hτ₂ : 0 < pinMass (condSpinDist μ Λ₁ τ₁) Λ₂ τ₂) :
    let τ : ↥(Λ₁ ∪ Λ₂) → Fin q := fun v ↦
      if hv : v.1 ∈ Λ₁ then τ₁ ⟨v.1, hv⟩ else τ₂ ⟨v.1, (mem_union.mp v.2).resolve_left hv⟩
    0 < pinMass μ (Λ₁ ∪ Λ₂) τ ∧
      condSpinDist (condSpinDist μ Λ₁ τ₁) Λ₂ τ₂ = condSpinDist μ (Λ₁ ∪ Λ₂) τ := by
  intro τ
  obtain ⟨x₀, hx₀, hx₀₂⟩ : ∃ x, 0 < condSpinDist μ Λ₁ τ₁ x ∧ ∀ v : Λ₂, x v.1 = τ₂ v := by
    by_contra hno; exact hτ₂.ne' (sum_eq_zero fun x hx ↦ le_antisymm
      (not_lt.mp fun hp ↦ hno ⟨x, hp, (mem_filter.mp hx).2⟩) (condSpinDist_nonneg hμ Λ₁ τ₁ x))
  have hagree (v : Λ₁) (hv : v.1 ∈ Λ₂) : τ₁ v = τ₂ ⟨v.1, hv⟩ :=
    (agree_of_condSpinDist_pos hx₀ v).symm.trans (hx₀₂ ⟨v.1, hv⟩)
  have hiff (x : V → Fin q) :
      (∀ v : ↥(Λ₁ ∪ Λ₂), x v.1 = τ v) ↔ (∀ v : Λ₁, x v.1 = τ₁ v) ∧ (∀ v : Λ₂, x v.1 = τ₂ v) :=
    ⟨fun h ↦ ⟨fun v ↦ by simpa [τ, v.2] using h ⟨v.1, mem_union_left Λ₂ v.2⟩, fun v ↦ by
        have h0 := h ⟨v.1, mem_union_right Λ₁ v.2⟩
        by_cases hv : v.1 ∈ Λ₁ <;>
          [simpa [τ, hv, hagree ⟨v.1, hv⟩ v.2] using h0; simpa [τ, hv] using h0]⟩,
      fun ⟨h1, h2⟩ v ↦ by by_cases hv : v.1 ∈ Λ₁ <;> [simpa [τ, hv] using h1 ⟨v.1, hv⟩;
        simpa [τ, hv] using h2 ⟨v.1, (mem_union.mp v.2).resolve_left hv⟩]⟩
  have hmass : pinMass (condSpinDist μ Λ₁ τ₁) Λ₂ τ₂ =
      pinMass μ (Λ₁ ∪ Λ₂) τ / pinMass μ Λ₁ τ₁ := by
    rw [pinMass_def, pinMass_def, sum_filter, sum_filter, sum_div]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [condSpinDist_def]; dsimp only; simp only [hiff x]; split_ifs <;> simp_all [zero_div]
  refine ⟨by have hm := mul_pos hτ₂ hτ₁; rwa [hmass, div_mul_cancel₀ _ hτ₁.ne'] at hm, ?_⟩
  funext x; rw [condSpinDist_def (condSpinDist μ Λ₁ τ₁), hmass, condSpinDist_def, condSpinDist_def]
  dsimp only; simp only [hiff x]
  split_ifs <;> simp_all [div_div_div_cancel_right₀ hτ₁.ne', zero_div]

private lemma singleSiteMarginal_eq_one_of_agree {ν : (V → Fin q) → ℝ} (hν : IsProbDist ν)
    {v : V} {c : Fin q} (hsupp : ∀ x : V → Fin q, 0 < ν x → x v = c) :
    singleSiteMarginal ν v c = 1 := by
  rw [singleSiteMarginal_def, sum_filter, ← hν.sum_eq_one]; exact sum_congr rfl fun x _ ↦ by
    by_cases hx : x v = c <;>
      [simp [hx]; simp [hx, le_antisymm (not_lt.mp fun hp ↦ hx (hsupp x hp)) (hν.nonneg x)]]

/-- Spectral independence (`0 ≤ γ`) is preserved by passing to a feasible conditional
distribution `condSpinDist μ Λ₀ τ₀`. -/
theorem isSpectrallyIndependent_condSpinDist {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hsi : IsSpectrallyIndependent μ γ)
    {Λ₀ : Finset V} {τ₀ : Λ₀ → Fin q} (hτ₀ : 0 < pinMass μ Λ₀ τ₀) :
    IsSpectrallyIndependent (condSpinDist μ Λ₀ τ₀) γ := by
  let ν := condSpinDist μ Λ₀ τ₀; change IsSpectrallyIndependent ν γ
  rw [isSpectrallyIndependent_iff_quadForm] at hsi ⊢; intro Λ τ hτ w
  obtain ⟨hpos, heq⟩ := condSpinDist_condSpinDist_eq hμ.nonneg hτ₀ hτ
  let τ' : ↥(Λ₀ ∪ Λ) → Fin q := fun v ↦
    if hv : v.1 ∈ Λ₀ then τ₀ ⟨v.1, hv⟩ else τ ⟨v.1, (mem_union.mp v.2).resolve_left hv⟩
  have heq' : condSpinDist ν Λ τ = condSpinDist μ (Λ₀ ∪ Λ) τ' := heq
  have hνΛ := heq'.symm ▸ isProbDist_condSpinDist hμ hpos
  have hsupp {u : V} (hu : u ∈ Λ₀) {x} (hx : 0 < condSpinDist ν Λ τ x) : x u = τ₀ ⟨u, hu⟩ := by
    rw [heq'] at hx; simpa [τ', hu] using agree_of_condSpinDist_pos hx ⟨u, mem_union_left Λ hu⟩
  have hcol (a : ↥(activePairs ν Λ τ)) (ha₀ : a.1.1 ∈ Λ₀) : a.1.2 = τ₀ ⟨a.1.1, ha₀⟩ :=
    by_contra fun hne ↦ (mem_activePairs.mp a.2).2.ne' (by
      rw [singleSiteMarginal_def]; exact sum_eq_zero fun x hx ↦ le_antisymm (not_lt.mp fun hp ↦
        hne ((mem_filter.mp hx).2.symm.trans (hsupp ha₀ hp))) (hνΛ.nonneg x))
  have hinf0 (a b : ↥(activePairs ν Λ τ)) (ha : a.1.1 ∈ Λ₀ ∨ b.1.1 ∈ Λ₀) :
      influenceMatrix ν Λ τ a b = 0 := by
    rw [influenceMatrix_def]; by_cases huv : a.1.1 = b.1.1
    · simp [huv]
    · simp only [huv, ↓reduceIte]; rcases ha with ha₀ | hb₀
      · have hac := hcol a ha₀
        have hm1 := (pinMass_singleton (condSpinDist ν Λ τ) a.1.1 a.1.2).trans
          (hac ▸ singleSiteMarginal_eq_one_of_agree hνΛ fun _ ↦ hsupp ha₀)
        rw [show condSpinDist (condSpinDist ν Λ τ) {a.1.1} (fun _ ↦ a.1.2) = condSpinDist ν Λ τ by
          ext x; rw [condSpinDist_def, hm1]; dsimp only
          by_cases hx : ∀ v : ({a.1.1} : Finset V), x v.1 = a.1.2
          · simp [hx]
          · simp [le_antisymm (not_lt.mp fun hp ↦ hx fun v ↦ by
              rw [mem_singleton.mp v.2, hac]; exact hsupp ha₀ hp) (hνΛ.nonneg x)], sub_self]
      · have hνΛa := isProbDist_condSpinDist hνΛ
          (pinMass_singleton (condSpinDist ν Λ τ) a.1.1 a.1.2 ▸ (mem_activePairs.mp a.2).2)
        rw [hcol b hb₀, singleSiteMarginal_eq_one_of_agree hνΛa fun _ hx ↦
          hsupp hb₀ (pos_of_condSpinDist_pos hνΛ.nonneg hx),
          singleSiteMarginal_eq_one_of_agree hνΛ fun _ ↦ hsupp hb₀, sub_self]
  let res : ↥(activePairs μ (Λ₀ ∪ Λ) τ') → ↥(activePairs ν Λ τ) := fun p ↦
    ⟨p.1, mem_activePairs.mpr ⟨fun hpΛ ↦ (mem_activePairs.mp p.2).1 (mem_union_right Λ₀ hpΛ),
      heq'.symm ▸ (mem_activePairs.mp p.2).2⟩⟩
  have hres_inj : Function.Injective res :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : ↥(activePairs ν Λ τ) ↦ x.1) h)
  classical
  let w' : ↥(activePairs μ (Λ₀ ∪ Λ) τ') → ℝ := fun p ↦ w (res p)
  have hdot_le : dotProduct w' w' ≤ dotProduct w w := by
    simp only [dotProduct]; rw [← sum_image (f := fun a ↦ w a * w a) fun _ _ _ _ h ↦ hres_inj h]
    exact sum_le_univ_sum_of_nonneg fun a ↦ mul_self_nonneg (w a)
  have hmem_im (a : ↥(activePairs ν Λ τ)) (ha : a ∉ univ.image res) : a.1.1 ∈ Λ₀ :=
    by_contra fun hnot ↦ ha (mem_image.mpr ⟨⟨a.1, mem_activePairs.mpr
      ⟨fun hmem ↦ (mem_union.mp hmem).elim hnot (mem_activePairs.mp a.2).1,
        heq' ▸ (mem_activePairs.mp a.2).2⟩⟩, mem_univ _, Subtype.ext rfl⟩)
  rw [show dotProduct w (Matrix.symmetrizedMarkov (influenceMatrix ν Λ τ)
        (fun a ↦ singleSiteMarginal (condSpinDist ν Λ τ) a.1.1 a.1.2) *ᵥ w) =
      dotProduct w' (Matrix.symmetrizedMarkov (influenceMatrix μ (Λ₀ ∪ Λ) τ')
        (fun p ↦ singleSiteMarginal (condSpinDist μ (Λ₀ ∪ Λ) τ') p.1.1 p.1.2) *ᵥ w') by
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    rw [← sum_subset (subset_univ _) fun a _ ha ↦ sum_eq_zero fun b _ ↦ by
        simp [Matrix.symmetrizedMarkov_apply, hinf0 a b (Or.inl (hmem_im a ha))],
      sum_image fun _ _ _ _ h ↦ hres_inj h]
    refine sum_congr rfl fun p _ ↦ ?_; rw [← sum_subset (subset_univ _) fun b _ hb ↦ by
        simp [Matrix.symmetrizedMarkov_apply, hinf0 (res p) b (Or.inr (hmem_im b hb))],
      sum_image fun _ _ _ _ h ↦ hres_inj h]
    exact sum_congr rfl fun _ _ ↦ by
      simp only [w', Matrix.symmetrizedMarkov_apply, influenceMatrix_def, res, heq']]
  exact (hsi (Λ₀ ∪ Λ) τ' hpos w').trans (mul_le_mul_of_nonneg_left hdot_le hγ)

/-- Extend a configuration `σ` on `U` by a fixed pinning `τ` on `Uᶜ`. -/
def extendPin (U : Finset V) (τ : (Uᶜ : Finset V) → Fin q) (σ : ↥U → Fin q) :
    V → Fin q := fun v ↦ if hv : v ∈ U then σ ⟨v, hv⟩ else τ ⟨v, mem_compl.mpr hv⟩

private lemma extendPin_mem (U : Finset V) (τ : (Uᶜ : Finset V) → Fin q) (σ : ↥U → Fin q)
    {v : V} (hv : v ∈ U) : extendPin U τ σ v = σ ⟨v, hv⟩ := by
  simp only [extendPin, hv, ↓reduceDIte]

private lemma extendPin_compl (U : Finset V) (τ : (Uᶜ : Finset V) → Fin q) (σ : ↥U → Fin q)
    (v : (Uᶜ : Finset V)) : extendPin U τ σ v.1 = τ v := by
  have hv : v.1 ∉ U := mem_compl.mp v.2; simp only [extendPin, hv, ↓reduceDIte]

/-- Conditional spin distribution restricted to coordinates in `U`. -/
noncomputable def restrictDist (μ : (V → Fin q) → ℝ) (U : Finset V)
    (τ : (Uᶜ : Finset V) → Fin q) : (↥U → Fin q) → ℝ := marginalSpinDist (condSpinDist μ Uᶜ τ) U

/-- The restricted conditional distribution `restrictDist` is a probability distribution. -/
lemma isProbDist_restrictDist {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (U : Finset V)
    {τ : (Uᶜ : Finset V) → Fin q} (hτ : 0 < pinMass μ Uᶜ τ) : IsProbDist (restrictDist μ U τ) :=
  isProbDist_marginalSpinDist (isProbDist_condSpinDist hμ hτ) U

private lemma restrictDist_apply (μ : (V → Fin q) → ℝ) (U : Finset V) (τ : (Uᶜ : Finset V) → Fin q)
    (σ : ↥U → Fin q) : restrictDist μ U τ σ = condSpinDist μ Uᶜ τ (extendPin U τ σ) := by
  rw [restrictDist, marginalSpinDist_def, pinMass_def]
  refine sum_eq_single (extendPin U τ σ) (fun x hx hne ↦ ?_) fun hnot ↦
    absurd (mem_filter.mpr ⟨mem_univ _, fun u ↦ extendPin_mem U τ σ u.2⟩) hnot
  by_cases hcompl : ∀ v : (Uᶜ : Finset V), x v.1 = τ v
  · exfalso; refine hne (funext fun v ↦ ?_); by_cases hv : v ∈ U
    · exact (extendPin_mem U τ σ hv).symm ▸ (mem_filter.mp hx).2 ⟨v, hv⟩
    · exact (hcompl ⟨v, mem_compl.mpr hv⟩).trans (extendPin_compl U τ σ ⟨v, mem_compl.mpr hv⟩).symm
  · exact condSpinDist_apply_of_not μ Uᶜ τ hcompl

private lemma sum_condSpinDist_mul_eq_restrictDist (μ : (V → Fin q) → ℝ) (U : Finset V)
    (τ : (Uᶜ : Finset V) → Fin q) (g : (V → Fin q) → ℝ) :
    ∑ x : V → Fin q, condSpinDist μ Uᶜ τ x * g x =
      ∑ σ : ↥U → Fin q, restrictDist μ U τ σ * g (extendPin U τ σ) := by
  have hinj : Function.Injective (extendPin U τ) := fun σ₁ σ₂ h ↦ funext fun u ↦ by
    have h1 := congrFun h u.1; rwa [extendPin_mem U τ σ₁ u.2, extendPin_mem U τ σ₂ u.2] at h1
  rw [← sum_subset (subset_univ (univ.image (extendPin U τ))) fun x _ hx ↦ ?_,
    sum_image fun _ _ _ _ h ↦ hinj h]
  · exact sum_congr rfl fun σ _ ↦ by rw [restrictDist_apply]
  · rw [condSpinDist_apply_of_not μ Uᶜ τ fun hcompl ↦ hx (mem_image.mpr ⟨fun u ↦ x u.1, mem_univ _,
      funext fun v ↦ by
        by_cases hv : v ∈ U <;> [exact extendPin_mem U τ _ hv; exact (extendPin_compl U τ _
          ⟨v, mem_compl.mpr hv⟩).trans (hcompl ⟨v, mem_compl.mpr hv⟩).symm]⟩), zero_mul]

/-- Entropy equality between `restrictDist` and `condSpinDist` on `Uᶜ`. -/
lemma spinEnt_restrictDist (μ : (V → Fin q) → ℝ) (U : Finset V)
    (τ : (Uᶜ : Finset V) → Fin q) (f : (V → Fin q) → ℝ) :
    spinEnt (restrictDist μ U τ) (fun σ ↦ f (extendPin U τ σ)) =
      spinEnt (condSpinDist μ Uᶜ τ) f := by
  simp only [spinEnt_def, spinExpect_def]; rw [← sum_condSpinDist_mul_eq_restrictDist μ U τ f,
    ← sum_condSpinDist_mul_eq_restrictDist μ U τ (fun x ↦ f x * Real.log (f x))]

/-- Conditional entropy transfer between `restrictDist` and `condSpinDist` on `Uᶜ`. -/
lemma condSpinEnt_restrictDist {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (U : Finset V)
    {τ : (Uᶜ : Finset V) → Fin q} (hτ : 0 < pinMass μ Uᶜ τ) (S : Finset ↥U) (f : (V → Fin q) → ℝ) :
    condSpinEnt (restrictDist μ U τ) S (fun σ ↦ f (extendPin U τ σ)) =
      condSpinEnt (condSpinDist μ Uᶜ τ) (S.map ⟨Subtype.val, Subtype.val_injective⟩) f := by
  let S_V := S.map ⟨Subtype.val, Subtype.val_injective⟩; have hagree (σ σ' : ↥U → Fin q) :
      (∀ v : (S_Vᶜ : Finset V), extendPin U τ σ' v.1 = extendPin U τ σ v.1) ↔
        (∀ u : (Sᶜ : Finset ↥U), σ' u.1 = σ u.1) :=
    ⟨fun h u ↦ by
      have h0 := h ⟨u.1.1, mem_compl.mpr fun hm ↦
        let ⟨_, hu', hu''⟩ := mem_map.mp hm; mem_compl.mp u.2 (Subtype.ext hu'' ▸ hu')⟩
      rwa [extendPin_mem U τ σ' u.1.2, extendPin_mem U τ σ u.1.2] at h0, fun h v ↦ by
      by_cases hv : v.1 ∈ U
      · rw [extendPin_mem U τ σ' hv, extendPin_mem U τ σ hv]
        exact h ⟨⟨v.1, hv⟩, mem_compl.mpr fun hm ↦ mem_compl.mp v.2 (mem_map.mpr ⟨_, hm, rfl⟩)⟩
      · rw [extendPin_compl U τ σ' ⟨v.1, mem_compl.mpr hv⟩,
          extendPin_compl U τ σ ⟨v.1, mem_compl.mpr hv⟩]⟩
  have hfilt (σ : ↥U → Fin q) (g : (V → Fin q) → ℝ) :
      ∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : (S_Vᶜ : Finset V), x v.1 = extendPin U τ σ v.1),
        condSpinDist μ Uᶜ τ x * g x =
      ∑ σ' ∈ univ.filter (fun σ' : ↥U → Fin q ↦ ∀ u : (Sᶜ : Finset ↥U), σ' u.1 = σ u.1),
        restrictDist μ U τ σ' * g (extendPin U τ σ') := by
    rw [sum_filter, sum_filter, sum_congr rfl fun x _ ↦ show (if ∀ v : (S_Vᶜ : Finset V),
        x v.1 = extendPin U τ σ v.1 then condSpinDist μ Uᶜ τ x * g x else 0) =
        condSpinDist μ Uᶜ τ x * (if ∀ v : (S_Vᶜ : Finset V), x v.1 = extendPin U τ σ v.1 then g x
          else 0) by split_ifs <;> ring, sum_condSpinDist_mul_eq_restrictDist]
    exact sum_congr rfl fun _ _ ↦ by simp only [hagree]; split_ifs <;> [rfl; exact mul_zero _]
  rw [condSpinEnt_eq_sum_sub_blockHeatBath (isProbDist_restrictDist hμ U hτ) S,
    condSpinEnt_eq_sum_sub_blockHeatBath (isProbDist_condSpinDist hμ hτ) S_V,
    sum_condSpinDist_mul_eq_restrictDist μ U τ]; refine sum_congr rfl fun σ _ ↦ ?_
  rw [show blockHeatBath (restrictDist μ U τ) S (fun σ' ↦ f (extendPin U τ σ')) σ =
      blockHeatBath (condSpinDist μ Uᶜ τ) S_V f (extendPin U τ σ) by
    rw [blockHeatBath_def, blockHeatBath_def, spinExpect_condSpinDist_eq_div,
      spinExpect_condSpinDist_eq_div, hfilt σ f, pinMass_def, pinMass_def]
    have h1 := hfilt σ (fun _ ↦ 1); simp only [mul_one] at h1; rw [h1]]

private lemma sum_filter_restrictDist {μ : (V → Fin q) → ℝ} (U : Finset V)
    (τ₀ : (Uᶜ : Finset V) → Fin q) (P : (↥U → Fin q) → Prop) [DecidablePred P] :
    ∑ τ ∈ univ.filter P, restrictDist μ U τ₀ τ =
      ∑ x ∈ univ.filter (fun x : V → Fin q ↦ P (fun u : U ↦ x u.1)), condSpinDist μ Uᶜ τ₀ x := by
  refine (sum_congr rfl fun τ hτ ↦ sum_congr ?_ fun _ _ ↦ rfl).trans
    (Finset.sum_fiberwise_of_maps_to
      (s := univ.filter (fun x : V → Fin q ↦ P (fun u : U ↦ x u.1))) (t := univ.filter P)
      (g := fun x (u : U) ↦ x u.1)
      (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩) (condSpinDist μ Uᶜ τ₀))
  ext x; simp only [mem_filter, mem_univ, true_and, funext_iff]
  exact ⟨fun hx ↦ ⟨by rw [funext hx]; exact (mem_filter.mp hτ).2, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩

omit [Fintype V] [DecidableEq V] in
private def liftSubsetPin {U : Finset V} (Λ : Finset ↥U) (σ : Λ → Fin q) :
    ↥(Λ.map ⟨Subtype.val, Subtype.val_injective⟩) → Fin q := fun v ↦
  let hv : v.1 ∈ U := let ⟨w, _, hw⟩ := mem_map.mp v.2; hw ▸ w.2
  σ ⟨⟨v.1, hv⟩,
    let ⟨w, hw, hw'⟩ := mem_map.mp v.2; (Subtype.ext hw'.symm : (⟨v.1, hv⟩ : ↥U) = w) ▸ hw⟩

omit [Fintype V] [DecidableEq V] in
private lemma liftSubsetPin_iff {U : Finset V} (Λ : Finset ↥U) (σ : Λ → Fin q) (x : V → Fin q) :
    (∀ v : Λ, x v.1.1 = σ v) ↔
      (∀ v : ↥(Λ.map ⟨Subtype.val, Subtype.val_injective⟩), x v.1 = liftSubsetPin Λ σ v) :=
  ⟨fun h v ↦ h ⟨⟨v.1, _⟩, _⟩, fun h v ↦
    (h ⟨v.1.1, mem_map.mpr ⟨v.1, v.2, rfl⟩⟩).trans (congrArg σ (Subtype.ext (Subtype.ext rfl)))⟩

private lemma pinMass_restrictDist_eq (μ : (V → Fin q) → ℝ) (U : Finset V)
    (τ₀ : (Uᶜ : Finset V) → Fin q) (Λ : Finset ↥U) (σ : Λ → Fin q) :
    pinMass (restrictDist μ U τ₀) Λ σ =
      pinMass (condSpinDist μ Uᶜ τ₀) (Λ.map ⟨Subtype.val, Subtype.val_injective⟩)
        (liftSubsetPin Λ σ) := by
  rw [pinMass_def, sum_filter_restrictDist, pinMass_def]
  exact sum_congr (by ext x; simp only [mem_filter, mem_univ, true_and]
                      exact liftSubsetPin_iff Λ σ x) fun _ _ ↦ rfl

/-- Marginal boundedness is preserved under restriction to `U`. -/
lemma isMarginallyBounded_restrictDist {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) {b : ℝ}
    (hmb : IsMarginallyBounded μ b) (U : Finset V) {τ₀ : (Uᶜ : Finset V) → Fin q}
    (hτ₀ : 0 < pinMass μ Uᶜ τ₀) : IsMarginallyBounded (restrictDist μ U τ₀) b := by
  intro Λ σ hσ u hu c
  let Λ' := Λ.map ⟨Subtype.val, Subtype.val_injective⟩; let σ' := liftSubsetPin Λ σ
  have hpin := pinMass_restrictDist_eq μ U τ₀ Λ σ
  rw [show singleSiteMarginal (condSpinDist (restrictDist μ U τ₀) Λ σ) u c =
      singleSiteMarginal (condSpinDist (condSpinDist μ Uᶜ τ₀) Λ' σ') u.1 c by
    rw [singleSiteMarginal_def, singleSiteMarginal_def, sum_filter, sum_filter]
    have hL (τ : ↥U → Fin q) : (if τ u = c then condSpinDist (restrictDist μ U τ₀) Λ σ τ else 0) =
        (if τ u = c ∧ ∀ v : Λ, τ v.1 = σ v then restrictDist μ U τ₀ τ else 0) /
          pinMass (condSpinDist μ Uᶜ τ₀) Λ' σ' := by
      rw [condSpinDist_def]; dsimp only; rw [← hpin]; split_ifs <;> simp_all [zero_div]
    have hR (x : V → Fin q) :
        (if x u.1 = c then condSpinDist (condSpinDist μ Uᶜ τ₀) Λ' σ' x else 0) =
          (if x u.1 = c ∧ ∀ v : Λ', x v.1 = σ' v then condSpinDist μ Uᶜ τ₀ x else 0) /
            pinMass (condSpinDist μ Uᶜ τ₀) Λ' σ' := by
      rw [condSpinDist_def]; dsimp only; split_ifs <;> simp_all
    simp_rw [hL, hR, ← sum_div]; congr 1
    rw [← sum_filter (fun τ : ↥U → Fin q ↦ τ u = c ∧ ∀ v : Λ, τ v.1 = σ v),
      ← sum_filter (fun x : V → Fin q ↦ x u.1 = c ∧ ∀ v : Λ', x v.1 = σ' v),
      sum_filter_restrictDist]
    exact sum_congr (by ext x; simp only [mem_filter, mem_univ, true_and]
                        exact and_congr_right fun _ ↦ liftSubsetPin_iff Λ σ x) fun _ _ ↦ rfl]
  exact isMarginallyBounded_condSpinDist hμ hmb hτ₀ Λ' σ' (hpin ▸ hσ) u.1
    (fun hm ↦ let ⟨_, hvΛ, hv⟩ := mem_map.mp hm; hu (Subtype.ext hv ▸ hvΛ)) c

/-- Connected conditional supports are preserved under restriction to `U`. -/
lemma hasConnectedCondSupports_restrictDist {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (hconn : HasConnectedCondSupports μ) (U : Finset V) {τ₀ : (Uᶜ : Finset V) → Fin q}
    (hτ₀ : 0 < pinMass μ Uᶜ τ₀) : HasConnectedCondSupports (restrictDist μ U τ₀) := by
  have hν := isProbDist_condSpinDist hμ hτ₀; intro Λ σ hσ σ₁ σ₂ hσ₁ hσ₂
  let Λ' := Λ.map ⟨Subtype.val, Subtype.val_injective⟩; let σ' := liftSubsetPin Λ σ
  have hpin := pinMass_restrictDist_eq μ U τ₀ Λ σ
  have hcond (τ : ↥U → Fin q) : condSpinDist (restrictDist μ U τ₀) Λ σ τ =
      condSpinDist (condSpinDist μ Uᶜ τ₀) Λ' σ' (extendPin U τ₀ τ) := by
    rw [condSpinDist_def, condSpinDist_def]; dsimp only; rw [← hpin, restrictDist_apply]
    have hiff : (∀ v : Λ', extendPin U τ₀ τ v.1 = σ' v) ↔ (∀ v : Λ, τ v.1 = σ v) :=
      (liftSubsetPin_iff Λ σ _).symm.trans
        (forall_congr' fun v ↦ by rw [extendPin_mem U τ₀ τ v.1.2])
    simp only [hiff]
  have hext (x : V → Fin q) (hx : 0 < condSpinDist (condSpinDist μ Uᶜ τ₀) Λ' σ' x) :
      extendPin U τ₀ (fun u ↦ x u.1) = x := by
    have hνx := pos_of_condSpinDist_pos hν.nonneg hx; funext v; by_cases hv : v ∈ U
    · exact extendPin_mem U τ₀ _ hv
    · exact (extendPin_compl U τ₀ _ ⟨v, mem_compl.mpr hv⟩).trans
        (agree_of_condSpinDist_pos hνx ⟨v, mem_compl.mpr hv⟩).symm
  have hrt := hasConnectedCondSupports_condSpinDist hμ.nonneg hconn hτ₀ Λ' σ' (hpin ▸ hσ)
    (extendPin U τ₀ σ₁) (extendPin U τ₀ σ₂) (hcond σ₁ ▸ hσ₁) (hcond σ₂ ▸ hσ₂)
  have hlift : ∀ {y : V → Fin q},
      Relation.ReflTransGen (fun a b ↦ 0 < condSpinDist (condSpinDist μ Uᶜ τ₀) Λ' σ' a ∧
        0 < condSpinDist (condSpinDist μ Uᶜ τ₀) Λ' σ' b ∧ RecoloringAdj a b)
        (extendPin U τ₀ σ₁) y →
      Relation.ReflTransGen (fun a b ↦ 0 < condSpinDist (restrictDist μ U τ₀) Λ σ a ∧
        0 < condSpinDist (restrictDist μ U τ₀) Λ σ b ∧ RecoloringAdj a b)
        σ₁ (fun u : ↥U ↦ y u.1) := fun hy ↦ by
    induction hy with
    | refl => rw [show (fun u : ↥U ↦ extendPin U τ₀ σ₁ u.1) = σ₁ from
        funext fun u ↦ extendPin_mem U τ₀ σ₁ u.2]
    | @tail c d _ hcd ih =>
      refine Relation.ReflTransGen.tail ih ⟨(hext c hcd.1 ▸ hcond _).symm ▸ hcd.1,
        (hext d hcd.2.1 ▸ hcond _).symm ▸ hcd.2.1, ?_⟩
      obtain ⟨v, hv, huniq⟩ := recoloringAdj_iff_existsUnique.mp hcd.2.2
      have hvU : v ∈ U := by_contra fun hvC ↦ hv (by
        have hae := congrFun (hext c hcd.1) v; have hbe := congrFun (hext d hcd.2.1) v
        rw [extendPin_compl U τ₀ _ ⟨v, mem_compl.mpr hvC⟩] at hae hbe; exact hae.symm.trans hbe)
      exact recoloringAdj_iff_existsUnique.mpr ⟨⟨v, hvU⟩, hv, fun u hu ↦ Subtype.ext (huniq u.1 hu)⟩
  have hfin := hlift hrt; rwa [show (fun u : ↥U ↦ extendPin U τ₀ σ₂ u.1) = σ₂ from
    funext fun u ↦ extendPin_mem U τ₀ σ₂ u.2] at hfin

end ConditionalTransfer

/-! ### 2. One-step spectral independence entropy contraction -/

section OneStepContraction
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ}

private lemma sq_sub_one_le_mul_log_sub {b x : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hx0 : 0 ≤ x) (hxM : x ≤ 1 / b) : (b / 2) * (x - 1) ^ 2 ≤ x * Real.log x - x + 1 := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp; linarith
  · let φ : ℝ → ℝ := fun t ↦ t * Real.log t - t + 1 - (b / 2) * (t - 1) ^ 2
    have hφd (t : ℝ) (ht : 0 < t) : HasDerivAt φ (Real.log t - b * (t - 1)) t := by
      have h2 : HasDerivAt (fun s ↦ (b / 2) * (s - 1) ^ 2) (b * (t - 1)) t := by
        convert (((hasDerivAt_id' t).sub_const 1).pow 2).const_mul (b / 2) using 1; ring
      convert (((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.ne')).sub
        (hasDerivAt_id' t)).add_const 1 |>.sub h2 using 1
      field_simp [ht.ne']; ring
    have hφ_nn : 0 ≤ φ x := by
      rcases le_total x 1 with hx1 | hx1
      · refine (show φ 1 = 0 by simp [φ]) ▸ (antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (fun t ht ↦ (hφd t ht.1).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hφd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
          fun t ht ↦ by
            have ht' := interior_subset ht; rw [(hφd t ht'.1).deriv, sub_nonpos]
            exact (Real.log_le_sub_one_of_pos ht'.1).trans (by nlinarith [ht'.2]))
          ⟨hx_pos, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
      · refine (show φ 1 = 0 by simp [φ]) ▸ (monotoneOn_of_deriv_nonneg (convex_Icc 1 (1 / b))
          (fun t ht ↦ (hφd t (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hφd t (lt_of_lt_of_le zero_lt_one
            (interior_subset ht).1)).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            have ht' := interior_subset ht; have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht'.1
            rw [(hφd t ht_pos).deriv, sub_nonneg]
            have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos); rw [Real.log_inv] at hinv
            have hbt := mul_le_mul_of_nonneg_left ht'.2 hb0.le
            rw [mul_one_div_cancel hb0.ne'] at hbt
            have hle : b * (t - 1) ≤ 1 - t⁻¹ := le_of_mul_le_mul_right (by
              rw [sub_mul, one_mul, inv_mul_cancel₀ ht_pos.ne']; nlinarith [ht'.1]) ht_pos
            linarith) ⟨le_rfl, (one_le_div hb0).mpr hb1⟩ ⟨hx1, hxM⟩ hx1
    dsimp only [φ] at hφ_nn; linarith

private lemma spinEnt_smul (ν : (W → Fin q) → ℝ) {c : ℝ} (hc : 0 ≤ c) (f : (W → Fin q) → ℝ) :
    spinEnt ν (fun x ↦ c * f x) = c * spinEnt ν f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [spinEnt_def, spinExpect_def]
  · simp only [spinEnt_def, spinExpect_smul ν c f]
    have hlog (a : ℝ) : (c * a) * Real.log (c * a) = c * (a * Real.log a) + (c * Real.log c) * a :=
      by by_cases ha : a = 0 <;> [simp [ha]; (rw [Real.log_mul hc_pos.ne' ha]; ring)]
    rw [hlog (spinExpect ν f)]; simp_rw [hlog, mul_add, sum_add_distrib, ← mul_assoc]
    rw [show ∑ x, ν x * c * f x * Real.log (f x) = c * ∑ x, ν x * f x * Real.log (f x) by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
      show ∑ x, ν x * c * Real.log c * f x = (c * Real.log c) * spinExpect ν f by
        rw [spinExpect_def, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]; ring

private lemma spinExpect_condSpinDist_singleton {ν : (W → Fin q) → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (u : W) (c : Fin q) (f : (W → Fin q) → ℝ) :
    singleSiteMarginal ν u c * spinExpect (condSpinDist ν {u} (fun _ ↦ c)) f =
      ∑ x ∈ univ.filter (fun x : W → Fin q ↦ x u = c), ν x * f x := by
  by_cases hc : singleSiteMarginal ν u c = 0
  · rw [hc, zero_mul]; symm; exact sum_eq_zero fun x hx ↦ by
      rw [(sum_eq_zero_iff_of_nonneg fun y _ ↦ hν y).mp hc x hx, zero_mul]
  · rw [spinExpect_condSpinDist_eq_div, pinMass_singleton, mul_div_cancel₀ _ hc]
    exact sum_congr (by ext x; simp) fun _ _ ↦ rfl

private def singletonPinEquiv (u : W) : (({u} : Finset W) → Fin q) ≃ Fin q :=
  ⟨fun τ ↦ τ ⟨u, mem_singleton_self u⟩, fun c _ ↦ c,
    fun τ ↦ funext fun ⟨_, hw⟩ ↦ congrArg τ (Subtype.ext (mem_singleton.mp hw).symm), fun _ ↦ rfl⟩

private lemma condSpinEnt_compl_singleton_sum (ν : (W → Fin q) → ℝ) (u : W)
    (f : (W → Fin q) → ℝ) : condSpinEnt ν {u}ᶜ f =
      ∑ c : Fin q, singleSiteMarginal ν u c * spinEnt (condSpinDist ν {u} (fun _ ↦ c)) f := by
  rw [condSpinEnt_def]; let e' : (({u}ᶜ : Finset W)ᶜ : Finset W) ≃ ({u} : Finset W) :=
    ⟨fun w ↦ ⟨w.1, by simpa using w.2⟩, fun w ↦ ⟨w.1, by simp [mem_singleton.mp w.2]⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp (Equiv.arrowCongr e' (Equiv.refl (Fin q))).symm,
    ← Equiv.sum_comp (singletonPinEquiv (q := q) u).symm]; refine sum_congr rfl fun c _ ↦ ?_
  have hpin : pinMass ν ({u}ᶜ)ᶜ ((Equiv.arrowCongr e' (Equiv.refl (Fin q))).symm
      ((singletonPinEquiv (q := q) u).symm c)) = singleSiteMarginal ν u c := by
    rw [← pinMass_singleton, pinMass_def, pinMass_def]
    exact sum_congr (by ext x; simp [e', singletonPinEquiv, mem_singleton]) fun _ _ ↦ rfl
  have hdist : condSpinDist ν ({u}ᶜ)ᶜ ((Equiv.arrowCongr e' (Equiv.refl (Fin q))).symm
      ((singletonPinEquiv (q := q) u).symm c)) = condSpinDist ν {u} (fun _ ↦ c) := by
    ext x; rw [condSpinDist_def, condSpinDist_def, hpin, pinMass_singleton]; dsimp only
    simp only [show (∀ w : (({u}ᶜ : Finset W)ᶜ : Finset W), x w.1 =
        (Equiv.arrowCongr e' (Equiv.refl (Fin q))).symm ((singletonPinEquiv (q := q) u).symm c) w) ↔
        (∀ w : ({u} : Finset W), x w.1 = c) by simp [e', singletonPinEquiv, mem_singleton]]
  rw [marginalSpinDist_def, hpin, hdist]

private lemma condSpinEnt_compl_pair_eq {ν : (W → Fin q) → ℝ} (hν : IsProbDist ν) (u v : W)
    (f : (W → Fin q) → ℝ) : condSpinEnt ν {u, v}ᶜ f = ∑ c : Fin q,
      singleSiteMarginal ν u c * condSpinEnt (condSpinDist ν {u} (fun _ ↦ c)) {v}ᶜ f := by
  have hdisj : Disjoint {u, v}ᶜ ({u} : Finset W) :=
    disjoint_left.mpr fun w hw₁ hw₂ ↦ mem_compl.mp hw₁ (by simp [mem_singleton.mp hw₂])
  rw [← sum_marginalSpinDist_mul_condSpinEnt hν hdisj f,
    ← Equiv.sum_comp (singletonPinEquiv (q := q) u).symm]; refine sum_congr rfl fun c _ ↦ ?_
  rw [show (singletonPinEquiv (q := q) u).symm c = (fun _ ↦ c) from rfl,
    marginalSpinDist_def, pinMass_singleton]
  rcases eq_or_lt_of_le ((isProbDist_singleSiteMarginal hν u).nonneg c) with h0 | hc_pos
  · simp [← h0]
  · have hνc := isProbDist_condSpinDist hν (pinMass_singleton ν u c ▸ hc_pos)
    congr 1; rw [condSpinEnt_eq_sum_sub_blockHeatBath hνc {u, v}ᶜ f,
      condSpinEnt_eq_sum_sub_blockHeatBath hνc {v}ᶜ f]; refine sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hνc.nonneg x) with hx0 | hx_pos
    · simp [← hx0]
    · have hxu : x u = c := agree_of_condSpinDist_pos hx_pos ⟨u, mem_singleton_self u⟩
      have hfilt (g : (W → Fin q) → ℝ) :
          ∑ y ∈ univ.filter (fun y : W → Fin q ↦ ∀ w : (({u, v}ᶜ)ᶜ : Finset W), y w.1 = x w.1),
            condSpinDist ν {u} (fun _ ↦ c) y * g y =
          ∑ y ∈ univ.filter (fun y : W → Fin q ↦ ∀ w : (({v}ᶜ)ᶜ : Finset W), y w.1 = x w.1),
            condSpinDist ν {u} (fun _ ↦ c) y * g y := by
        rw [sum_filter, sum_filter]; refine sum_congr rfl fun y _ ↦ ?_; by_cases hyu : y u = c
        · simp only [show (∀ w : (({u, v}ᶜ)ᶜ : Finset W), y w.1 = x w.1) ↔
              ∀ w : (({v}ᶜ)ᶜ : Finset W), y w.1 = x w.1 from
            ⟨fun h w ↦ h ⟨w.1, by simpa using Or.inr (by simpa using w.2)⟩, fun h w ↦ by
              rcases (by simpa using w.2 : w.1 = u ∨ w.1 = v) with hwu | hwv
              · rw [hwu, hyu, hxu]
              · exact h ⟨w.1, by simpa using hwv⟩⟩]
        · rw [condSpinDist_apply_of_not ν {u} (fun _ ↦ c)
            (fun h ↦ hyu (h ⟨u, mem_singleton_self u⟩)), zero_mul]; simp
      rw [show blockHeatBath (condSpinDist ν {u} (fun _ ↦ c)) {u, v}ᶜ f x =
          blockHeatBath (condSpinDist ν {u} (fun _ ↦ c)) {v}ᶜ f x by
        rw [blockHeatBath_def, blockHeatBath_def, spinExpect_condSpinDist_eq_div,
          spinExpect_condSpinDist_eq_div, hfilt f, pinMass_def, pinMass_def]
        have h1 := hfilt (fun _ ↦ 1); simp only [mul_one] at h1; rw [h1]]

private lemma spinEnt_sub_condSpinEnt_compl_singleton {ν : (W → Fin q) → ℝ} (hν : IsProbDist ν)
    (u : W) (f : (W → Fin q) → ℝ) : spinEnt ν f - condSpinEnt ν {u}ᶜ f =
      (∑ c : Fin q, singleSiteMarginal ν u c * (spinExpect (condSpinDist ν {u} (fun _ ↦ c)) f *
          Real.log (spinExpect (condSpinDist ν {u} (fun _ ↦ c)) f))) -
        spinExpect ν f * Real.log (spinExpect ν f) := by
  let fbar : Fin q → ℝ := fun c ↦ spinExpect (condSpinDist ν {u} (fun _ ↦ c)) f
  have hbh : blockHeatBath ν {u}ᶜ f = fun x ↦ fbar (x u) := by
    ext x; rw [blockHeatBath_def]; dsimp only [fbar]; congr 1; ext y
    rw [condSpinDist_def, condSpinDist_def, pinMass_def, pinMass_def]; have hiff (z : W → Fin q) :
        (∀ w : (({u}ᶜ)ᶜ : Finset W), z w.1 = x w.1) ↔ ∀ w : ({u} : Finset W), z w.1 = x u :=
      ⟨fun h w ↦ by have h0 := h ⟨u, by simp⟩; dsimp only at h0; rwa [mem_singleton.mp w.2],
       fun h w ↦ by have h0 := h ⟨u, mem_singleton_self u⟩; dsimp only at h0
                    rwa [(by simpa using w.2 : w.1 = u)]⟩
    have hpin : (∑ z ∈ univ.filter (fun z : W → Fin q ↦
        ∀ w : (({u}ᶜ)ᶜ : Finset W), z w.1 = x w.1), ν z) =
        ∑ z ∈ univ.filter (fun z : W → Fin q ↦ ∀ w : ({u} : Finset W), z w.1 = x u), ν z :=
      sum_congr (by ext z; simp only [mem_filter, mem_univ, true_and]; exact hiff z) fun _ _ ↦ rfl
    rw [hpin]; simp only [hiff]
  have hsub : spinEnt ν f - condSpinEnt ν {u}ᶜ f = spinEnt ν (fun x ↦ fbar (x u)) := by
    linarith [hbh ▸ spinEnt_chain_rule hν {u}ᶜ f]
  rw [hsub, spinEnt_def, ← hbh, spinExpect_blockHeatBath hν {u}ᶜ f,
    ← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (W → Fin q)))
      (t := (univ : Finset (Fin q))) (g := fun x ↦ x u) (fun _ _ ↦ mem_univ _)
      (fun x ↦ ν x * (fbar (x u) * Real.log (fbar (x u))))]
  congr 1; refine sum_congr rfl fun c _ ↦ ?_; rw [singleSiteMarginal_def, sum_mul]
  exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]

private lemma pairMarginal_eq_filter {ν : (W → Fin q) → ℝ} (hν : IsProbDist ν) (u v : W)
    (c d : Fin q) :
    singleSiteMarginal ν u c * singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ c)) v d =
      ∑ x ∈ univ.filter (fun x : W → Fin q ↦ x u = c ∧ x v = d), ν x := by
  rcases eq_or_lt_of_le ((isProbDist_singleSiteMarginal hν u).nonneg c) with h0 | hp
  · rw [← h0, zero_mul]; symm; exact sum_eq_zero fun x hx ↦
      (sum_eq_zero_iff_of_nonneg fun y _ ↦ hν.nonneg y).mp h0.symm x
        (mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩)
  · exact mul_singleSiteMarginal_condSpinDist_singleton ν u v c d hp

private lemma pairMarginal_mul_expect {ν : (W → Fin q) → ℝ} (hν : IsProbDist ν) (u v : W)
    (c d : Fin q) (g : (W → Fin q) → ℝ) :
    (singleSiteMarginal ν u c * singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ c)) v d) *
        spinExpect (condSpinDist (condSpinDist ν {u} (fun _ ↦ c)) {v} (fun _ ↦ d)) g =
      ∑ x ∈ univ.filter (fun x : W → Fin q ↦ x u = c ∧ x v = d), ν x * g x := by
  rcases eq_or_lt_of_le ((isProbDist_singleSiteMarginal hν u).nonneg c) with h0 | hc_pos
  · rw [← h0, zero_mul, zero_mul]; symm; exact sum_eq_zero fun x hx ↦ by
      rw [(sum_eq_zero_iff_of_nonneg fun y _ ↦ hν.nonneg y).mp h0.symm x
        (mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩), zero_mul]
  · have hνc := isProbDist_condSpinDist hν (pinMass_singleton ν u c ▸ hc_pos)
    rw [mul_assoc, spinExpect_condSpinDist_singleton hνc.nonneg v d g, mul_sum, sum_filter,
      sum_filter]; refine sum_congr rfl fun x _ ↦ ?_
    rw [condSpinDist_def, pinMass_singleton]; dsimp only
    simp only [show (∀ w : ({u} : Finset W), x w.1 = c) ↔ x u = c by simp]
    split_ifs <;> simp_all [← mul_assoc, mul_div_cancel₀ _ hc_pos.ne']

private lemma sum_singleSiteMarginal_mul_expect {ν : (W → Fin q) → ℝ} (hν : IsProbDist ν) (w : W)
    {g : (W → Fin q) → ℝ} (hEg : spinExpect ν g = 1) :
    ∑ a : Fin q, singleSiteMarginal ν w a * spinExpect (condSpinDist ν {w} (fun _ ↦ a)) g = 1 := by
  simp_rw [spinExpect_condSpinDist_singleton hν.nonneg w _ g]
  exact (Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (W → Fin q)))
    (t := (univ : Finset (Fin q))) (g := fun x ↦ x w) (fun _ _ ↦ mem_univ _)
    (fun x ↦ ν x * g x)).trans hEg

private lemma sum_filter_pair_fiberwise (u v : W) (d : Fin q) (h : (W → Fin q) → ℝ) :
    ∑ c : Fin q, ∑ x ∈ univ.filter (fun x : W → Fin q ↦ x u = c ∧ x v = d), h x =
      ∑ x ∈ univ.filter (fun x : W → Fin q ↦ x v = d), h x :=
  (sum_congr rfl fun _ _ ↦ sum_congr (by ext x; simp [and_comm]) fun _ _ ↦ rfl).trans
    (Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun x : W → Fin q ↦ x v = d))
      (t := (univ : Finset (Fin q))) (g := fun x ↦ x u) (fun _ _ ↦ mem_univ _) h)

private lemma condSpinEnt_pair_drop_bound {ν : (W → Fin q) → ℝ} (hν : IsProbDist ν) (u v : W)
    {g : (W → Fin q) → ℝ} (hg : ∀ x, 0 ≤ g x) (hEg : spinExpect ν g = 1) :
    (∑ d : Fin q, singleSiteMarginal ν v d * (spinExpect (condSpinDist ν {v} (fun _ ↦ d)) g *
        Real.log (spinExpect (condSpinDist ν {v} (fun _ ↦ d)) g))) -
      ∑ c : Fin q, ∑ d : Fin q,
        (singleSiteMarginal ν u c * singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ c)) v d -
          singleSiteMarginal ν u c * singleSiteMarginal ν v d) *
          (spinExpect (condSpinDist ν {u} (fun _ ↦ c)) g - 1) *
          (spinExpect (condSpinDist ν {v} (fun _ ↦ d)) g - 1) ≤
      condSpinEnt ν {u}ᶜ g - condSpinEnt ν {u, v}ᶜ g := by
  let fbar (w a) := spinExpect (condSpinDist ν {w} (fun _ ↦ a)) g
  let huv (c d) := spinExpect (condSpinDist (condSpinDist ν {u} (fun _ ↦ c)) {v} (fun _ ↦ d)) g
  let νuv (c d) :=
    singleSiteMarginal ν u c * singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ c)) v d
  have hfbar_nn (w a) : 0 ≤ fbar w a := spinExpect_nonneg (condSpinDist_nonneg hν.nonneg _ _) hg
  have hhuv_nn (c d) : 0 ≤ huv c d :=
    spinExpect_nonneg (condSpinDist_nonneg (condSpinDist_nonneg hν.nonneg _ _) _ _) hg
  have hνuv_nn (c d) : 0 ≤ νuv c d := by
    dsimp only [νuv]; rw [pairMarginal_eq_filter hν]; exact sum_nonneg fun x _ ↦ hν.nonneg x
  have hνuv_d (c) : ∑ d, νuv c d = singleSiteMarginal ν u c := by
    simp_rw [νuv, ← mul_sum]; rcases eq_or_lt_of_le ((isProbDist_singleSiteMarginal hν u).nonneg c)
      with h0 | hp
    · simp [← h0]
    · rw [(isProbDist_singleSiteMarginal (isProbDist_condSpinDist hν
        (pinMass_singleton ν u c ▸ hp)) v).sum_eq_one, mul_one]
  have hνuv_c (d) : ∑ c, νuv c d = singleSiteMarginal ν v d := by
    simp_rw [νuv, pairMarginal_eq_filter hν]; exact sum_filter_pair_fiberwise u v d ν
  have hsum_d (c) : ∑ d, νuv c d * huv c d = singleSiteMarginal ν u c * fbar u c := by
    simp_rw [νuv, huv, fbar, pairMarginal_mul_expect hν,
      spinExpect_condSpinDist_singleton hν.nonneg u c g]
    exact (sum_congr rfl fun d _ ↦ sum_congr (by ext x; simp) fun _ _ ↦ rfl).trans
      (Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun x : W → Fin q ↦ x u = c))
        (t := (univ : Finset (Fin q))) (g := fun x ↦ x v) (fun _ _ ↦ mem_univ _)
        (fun x ↦ ν x * g x))
  have hsum_c (d) : ∑ c, νuv c d * huv c d = singleSiteMarginal ν v d * fbar v d := by
    simp_rw [νuv, huv, fbar, pairMarginal_mul_expect hν,
      spinExpect_condSpinDist_singleton hν.nonneg v d g]
    exact sum_filter_pair_fiberwise u v d (fun x ↦ ν x * g x)
  have hsum_bar (w) : ∑ a, singleSiteMarginal ν w a * fbar w a = 1 :=
    sum_singleSiteMarginal_mul_expect hν w hEg
  have hdrop1 : condSpinEnt ν {u}ᶜ g - condSpinEnt ν {u, v}ᶜ g =
      (∑ c, ∑ d, νuv c d * (huv c d * Real.log (huv c d))) -
        ∑ c, singleSiteMarginal ν u c * (fbar u c * Real.log (fbar u c)) := by
    rw [condSpinEnt_compl_pair_eq hν u v g, condSpinEnt_compl_singleton_sum ν u g,
      ← sum_sub_distrib, sum_congr rfl fun c _ ↦ show singleSiteMarginal ν u c *
        spinEnt (condSpinDist ν {u} (fun _ ↦ c)) g - singleSiteMarginal ν u c *
        condSpinEnt (condSpinDist ν {u} (fun _ ↦ c)) {v}ᶜ g = (∑ d, νuv c d *
        (huv c d * Real.log (huv c d))) - singleSiteMarginal ν u c *
        (fbar u c * Real.log (fbar u c)) from by
      rcases eq_or_lt_of_le ((isProbDist_singleSiteMarginal hν u).nonneg c) with h0 | hc_pos
      · simp [νuv, ← h0]
      · have hνc := isProbDist_condSpinDist hν (pinMass_singleton ν u c ▸ hc_pos)
        rw [← mul_sub, spinEnt_sub_condSpinEnt_compl_singleton hνc v g]
        change singleSiteMarginal ν u c * ((∑ d, singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ c))
          v d * (huv c d * Real.log (huv c d))) - fbar u c * Real.log (fbar u c)) = _
        rw [mul_sub, mul_sum]; congr 1; exact sum_congr rfl fun _ _ ↦ by dsimp only [νuv]; ring,
      sum_sub_distrib]
  have hkl := sum_le_sum fun c (_ : c ∈ univ) ↦ sum_le_sum fun d (_ : d ∈ univ) ↦
    show νuv c d * (huv c d - fbar u c * fbar v d) ≤
        νuv c d * (huv c d * Real.log (huv c d)) - νuv c d * huv c d * Real.log (fbar u c) -
        νuv c d * huv c d * Real.log (fbar v d) by
      rcases eq_or_lt_of_le (hνuv_nn c d) with h0 | hνpos
      · simp [← h0]
      · rcases eq_or_lt_of_le (hfbar_nn u c) with hfc0 | hfcpos
        · have hh0 : huv c d = 0 := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun d' _ ↦
            mul_nonneg (hνuv_nn c d') (hhuv_nn c d')).mp
            (by rw [hsum_d, ← hfc0, mul_zero]) d (mem_univ d))).resolve_left hνpos.ne'
          simp [hh0, ← hfc0]
        · rcases eq_or_lt_of_le (hfbar_nn v d) with hfd0 | hfdpos
          · have hh0 : huv c d = 0 := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun c' _ ↦
              mul_nonneg (hνuv_nn c' d) (hhuv_nn c' d)).mp
              (by rw [hsum_c, ← hfd0, mul_zero]) c (mem_univ c))).resolve_left hνpos.ne'
            simp [hh0, ← hfd0]
          · have hml := mul_log_sub_mul_log_ge (hhuv_nn c d) (mul_pos hfcpos hfdpos)
            rw [Real.log_mul hfcpos.ne' hfdpos.ne'] at hml
            linarith [mul_le_mul_of_nonneg_left hml hνpos.le]
  simp_rw [sum_sub_distrib] at hkl
  rw [show (∑ c, ∑ d, (νuv c d * huv c d) * Real.log (fbar u c)) =
        ∑ c, singleSiteMarginal ν u c * (fbar u c * Real.log (fbar u c)) from
        sum_congr rfl fun c _ ↦ by rw [← sum_mul, hsum_d]; ring,
      show (∑ c, ∑ d, (νuv c d * huv c d) * Real.log (fbar v d)) =
        ∑ d, singleSiteMarginal ν v d * (fbar v d * Real.log (fbar v d)) from
        sum_comm.trans (sum_congr rfl fun d _ ↦ by rw [← sum_mul, hsum_c]; ring),
      show (∑ c, ∑ d, νuv c d * (huv c d - fbar u c * fbar v d)) =
        1 - ∑ c, ∑ d, νuv c d * (fbar u c * fbar v d) by
        simp_rw [mul_sub, sum_sub_distrib, hsum_d, hsum_bar]] at hkl
  have hcov : (∑ c, ∑ d, (νuv c d - singleSiteMarginal ν u c * singleSiteMarginal ν v d) *
      (fbar u c - 1) * (fbar v d - 1)) = (∑ c, ∑ d, νuv c d * (fbar u c * fbar v d)) - 1 := by
    simp_rw [show ∀ c d, (νuv c d - singleSiteMarginal ν u c * singleSiteMarginal ν v d) *
        (fbar u c - 1) * (fbar v d - 1) = νuv c d * (fbar u c * fbar v d) -
        (singleSiteMarginal ν u c * fbar u c) * (singleSiteMarginal ν v d * fbar v d) -
        (νuv c d - singleSiteMarginal ν u c * singleSiteMarginal ν v d) * fbar u c -
        (νuv c d - singleSiteMarginal ν u c * singleSiteMarginal ν v d) * fbar v d +
        (νuv c d - singleSiteMarginal ν u c * singleSiteMarginal ν v d) from fun _ _ ↦ by ring,
      sum_add_distrib, sum_sub_distrib]
    rw [show (∑ c, ∑ d, (singleSiteMarginal ν u c * fbar u c) *
          (singleSiteMarginal ν v d * fbar v d)) = 1 by
          simp_rw [← mul_sum, hsum_bar, mul_one, hsum_bar],
      show (∑ c, ∑ d, (νuv c d - singleSiteMarginal ν u c * singleSiteMarginal ν v d) * fbar u c) =
          0 from sum_eq_zero fun c _ ↦ by
          rw [← sum_mul, sum_sub_distrib, hνuv_d, ← mul_sum,
            (isProbDist_singleSiteMarginal hν v).sum_eq_one, mul_one, sub_self, zero_mul],
      show (∑ c, ∑ d, (νuv c d - singleSiteMarginal ν u c * singleSiteMarginal ν v d) * fbar v d) =
          0 from sum_comm.trans (sum_eq_zero fun d _ ↦ by
          rw [← sum_mul, sum_sub_distrib, hνuv_c, ← sum_mul,
            (isProbDist_singleSiteMarginal hν u).sum_eq_one, one_mul, sub_self, zero_mul]),
      show (∑ c, ∑ d, νuv c d) = 1 by
          simp_rw [hνuv_d, (isProbDist_singleSiteMarginal hν u).sum_eq_one],
      show (∑ c, ∑ d, singleSiteMarginal ν u c * singleSiteMarginal ν v d) = 1 by
          simp_rw [← mul_sum, (isProbDist_singleSiteMarginal hν v).sum_eq_one, mul_one,
            (isProbDist_singleSiteMarginal hν u).sum_eq_one]]; ring
  rw [hdrop1]; dsimp only [νuv, fbar] at hdrop1 hkl hcov ⊢; linarith

private lemma singleSiteMarginal_eq_zero_of_notMem_activePairs_empty {ν : (W → Fin q) → ℝ}
    (hν : IsProbDist ν) {τ₀ : (∅ : Finset W) → Fin q} {p : W × Fin q}
    (hp : p ∉ activePairs ν ∅ τ₀) : singleSiteMarginal ν p.1 p.2 = 0 :=
  by_contra fun hne ↦ hp (mem_activePairs.mpr ⟨notMem_empty p.1, by
    rw [condSpinDist_empty hν τ₀]
    exact lt_of_le_of_ne ((isProbDist_singleSiteMarginal hν p.1).nonneg p.2) (Ne.symm hne)⟩)

private lemma cov_eq_symmetrizedMarkov_quadForm {ν : (W → Fin q) → ℝ} (hν : IsProbDist ν)
    (g : (W → Fin q) → ℝ) :
    let τ₀ : (∅ : Finset W) → Fin q := fun w ↦ False.elim (notMem_empty w.1 w.2)
    let d_act : ↥(activePairs ν ∅ τ₀) → ℝ := fun a ↦ singleSiteMarginal ν a.1.1 a.1.2
    let w : ↥(activePairs ν ∅ τ₀) → ℝ :=
      fun a ↦ √(d_act a) * (spinExpect (condSpinDist ν {a.1.1} (fun _ ↦ a.1.2)) g - 1)
    ∑ u : W, ∑ v ∈ univ.erase u, ∑ c : Fin q, ∑ d : Fin q,
      (singleSiteMarginal ν u c * singleSiteMarginal (condSpinDist ν {u} (fun _ ↦ c)) v d -
        singleSiteMarginal ν u c * singleSiteMarginal ν v d) *
        (spinExpect (condSpinDist ν {u} (fun _ ↦ c)) g - 1) *
        (spinExpect (condSpinDist ν {v} (fun _ ↦ d)) g - 1) =
    dotProduct w (Matrix.symmetrizedMarkov (influenceMatrix ν ∅ τ₀) d_act *ᵥ w) := by
  intro τ₀ d_act w; have hcond0 := condSpinDist_empty hν τ₀
  let fbar (u c) := spinExpect (condSpinDist ν {u} (fun _ ↦ c)) g
  let F (p r : W × Fin q) : ℝ := if p.1 ≠ r.1 then
    (singleSiteMarginal ν p.1 p.2 * singleSiteMarginal (condSpinDist ν {p.1} (fun _ ↦ p.2)) r.1 r.2
      - singleSiteMarginal ν p.1 p.2 * singleSiteMarginal ν r.1 r.2) *
      (fbar p.1 p.2 - 1) * (fbar r.1 r.2 - 1) else 0
  have hbil : dotProduct w (Matrix.symmetrizedMarkov (influenceMatrix ν ∅ τ₀) d_act *ᵥ w) =
      ∑ a : ↥(activePairs ν ∅ τ₀), ∑ b : ↥(activePairs ν ∅ τ₀), F a.1 b.1 := by
    simp only [dotProduct, Matrix.mulVec, mul_sum]; refine sum_congr rfl fun a _ ↦
      sum_congr rfl fun b _ ↦ ?_
    have ha : 0 < d_act a := by have := (mem_activePairs.mp a.2).2; rwa [hcond0] at this
    have hb : 0 < d_act b := by have := (mem_activePairs.mp b.2).2; rwa [hcond0] at this
    rw [Matrix.symmetrizedMarkov_apply, influenceMatrix_def, hcond0]; by_cases hab : a.1.1 = b.1.1
    · simp [hab, F]
    · simp only [hab, ↓reduceIte, ne_eq, not_false_eq_true, F]; dsimp only [w, fbar, d_act]
      have hsa := Real.mul_self_sqrt ha.le; have hb_ne := (Real.sqrt_pos.mpr hb).ne'
      dsimp only [d_act] at hsa hb_ne
      calc (√(singleSiteMarginal ν a.1.1 a.1.2) * (fbar a.1.1 a.1.2 - 1)) *
            ((√(singleSiteMarginal ν a.1.1 a.1.2) *
              (singleSiteMarginal (condSpinDist ν {a.1.1} (fun _ ↦ a.1.2)) b.1.1 b.1.2 -
                singleSiteMarginal ν b.1.1 b.1.2) /
              √(singleSiteMarginal ν b.1.1 b.1.2)) *
            (√(singleSiteMarginal ν b.1.1 b.1.2) * (fbar b.1.1 b.1.2 - 1)))
          = (√(singleSiteMarginal ν a.1.1 a.1.2) * √(singleSiteMarginal ν a.1.1 a.1.2)) *
              (singleSiteMarginal (condSpinDist ν {a.1.1} (fun _ ↦ a.1.2)) b.1.1 b.1.2 -
                singleSiteMarginal ν b.1.1 b.1.2) *
              (√(singleSiteMarginal ν b.1.1 b.1.2) / √(singleSiteMarginal ν b.1.1 b.1.2)) *
              (fbar a.1.1 a.1.2 - 1) * (fbar b.1.1 b.1.2 - 1) := by ring
        _ = _ := by rw [hsa, div_self hb_ne, mul_one]; ring
  have hF0r (p r) (hr : r ∉ activePairs ν ∅ τ₀) : F p r = 0 := by
    have hm0 := singleSiteMarginal_eq_zero_of_notMem_activePairs_empty hν hr
    have hp0 : singleSiteMarginal ν p.1 p.2 *
        singleSiteMarginal (condSpinDist ν {p.1} (fun _ ↦ p.2)) r.1 r.2 = 0 := by
      have hswap : (∑ x ∈ univ.filter (fun x : W → Fin q ↦ x p.1 = p.2 ∧ x r.1 = r.2), ν x) =
          ∑ x ∈ univ.filter (fun x : W → Fin q ↦ x r.1 = r.2 ∧ x p.1 = p.2), ν x :=
        sum_congr (by ext x; simp only [mem_filter, mem_univ, true_and]; exact and_comm)
          fun _ _ ↦ rfl
      rw [pairMarginal_eq_filter hν, hswap, ← pairMarginal_eq_filter hν, hm0, zero_mul]
    dsimp only [F]; split_ifs <;> simp [hm0, hp0]
  rw [hbil, show (∑ a : ↥(activePairs ν ∅ τ₀), ∑ b : ↥(activePairs ν ∅ τ₀), F a.1 b.1) =
      ∑ p : W × Fin q, ∑ r : W × Fin q, F p r from
    (sum_congr rfl fun a _ ↦ (Finset.sum_attach (activePairs ν ∅ τ₀) (F a.1)).trans
      (sum_subset (subset_univ _) fun r _ hr ↦ hF0r a.1 r hr)).trans
      ((Finset.sum_attach (activePairs ν ∅ τ₀) (fun p ↦ ∑ r : W × Fin q, F p r)).trans
        (sum_subset (subset_univ _) fun p _ hp ↦ sum_eq_zero fun r _ ↦ by
          have hm0 := singleSiteMarginal_eq_zero_of_notMem_activePairs_empty hν hp
          dsimp only [F]; split_ifs <;> simp [hm0])), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]; symm; refine sum_congr rfl fun u _ ↦ ?_; rw [sum_comm]
  refine ((sum_subset (erase_subset u univ) fun v _ hv ↦ sum_eq_zero fun _ _ ↦
    sum_eq_zero fun _ _ ↦ by simp [F, show u = v from
      (not_ne_iff.mp fun h ↦ hv (mem_erase.mpr ⟨h, mem_univ v⟩)).symm]).symm).trans
    (sum_congr rfl fun v hv ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (mem_erase.mp hv).1.symm h)

private lemma dotProduct_le_ent_drop {ν : (W → Fin q) → ℝ} (hν : IsProbDist ν) {b : ℝ}
    (hb0 : 0 < b) (hb1 : b ≤ 1 / 2) (hmb : IsMarginallyBounded ν b)
    {g : (W → Fin q) → ℝ} (hg : ∀ x, 0 ≤ g x) (hEg : spinExpect ν g = 1) :
    let τ₀ : (∅ : Finset W) → Fin q := fun w ↦ False.elim (notMem_empty w.1 w.2)
    let d_act : ↥(activePairs ν ∅ τ₀) → ℝ := fun a ↦ singleSiteMarginal ν a.1.1 a.1.2
    let w : ↥(activePairs ν ∅ τ₀) → ℝ :=
      fun a ↦ √(d_act a) * (spinExpect (condSpinDist ν {a.1.1} (fun _ ↦ a.1.2)) g - 1)
    dotProduct w w ≤ (4 / b ^ 2) * ∑ u : W, (spinEnt ν g - condSpinEnt ν {u}ᶜ g) := by
  intro τ₀ d_act w; have hcond0 := condSpinDist_empty hν τ₀
  have hτ₀ : 0 < pinMass ν ∅ τ₀ := by rw [pinMass_empty hν τ₀]; exact zero_lt_one
  let fbar (u c) := spinExpect (condSpinDist ν {u} (fun _ ↦ c)) g
  let G (p : W × Fin q) : ℝ := singleSiteMarginal ν p.1 p.2 * (fbar p.1 p.2 - 1) ^ 2
  have hdot : dotProduct w w = ∑ u : W, ∑ c : Fin q, G (u, c) :=
    ((sum_congr rfl fun a _ ↦ by
      have ha : 0 < d_act a := by have := (mem_activePairs.mp a.2).2; rwa [hcond0] at this
      dsimp only [w, fbar, G]
      linear_combination (fbar a.1.1 a.1.2 - 1) ^ 2 * Real.mul_self_sqrt ha.le).trans
      ((Finset.sum_attach (activePairs ν ∅ τ₀) G).trans (sum_subset (subset_univ _) fun p _ hp ↦ by
        dsimp only [G]
        rw [singleSiteMarginal_eq_zero_of_notMem_activePairs_empty hν hp, zero_mul]))).trans
      (Fintype.sum_prod_type G)
  rw [hdot, mul_sum]; refine sum_le_sum fun u _ ↦ ?_
  have hsum_bar := sum_singleSiteMarginal_mul_expect hν u hEg
  have hsum_ent : ∑ c, singleSiteMarginal ν u c * (fbar u c * Real.log (fbar u c) - fbar u c + 1) =
      spinEnt ν g - condSpinEnt ν {u}ᶜ g := by
    rw [spinEnt_sub_condSpinEnt_compl_singleton hν u g, hEg, Real.log_one, mul_zero, sub_zero]
    dsimp only [fbar]; simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, hsum_bar,
      mul_one, (isProbDist_singleSiteMarginal hν u).sum_eq_one]; ring
  have hu_le : ∑ c, G (u, c) ≤ (2 / b) * ∑ c, singleSiteMarginal ν u c *
      (fbar u c * Real.log (fbar u c) - fbar u c + 1) := by
    rw [mul_sum]; refine sum_le_sum fun c _ ↦ ?_; dsimp only [G]
    rcases eq_or_lt_of_le ((isProbDist_singleSiteMarginal hν u).nonneg c) with hc0 | hc_pos
    · simp [← hc0]
    · have hmb_c : b ≤ singleSiteMarginal ν u c :=
        (hcond0 ▸ hmb ∅ τ₀ hτ₀ u (notMem_empty u) c).resolve_left hc_pos.ne'
      have hle1 : singleSiteMarginal ν u c * fbar u c ≤ 1 := by
        rw [← hsum_bar]; exact single_le_sum (fun d _ ↦ mul_nonneg
          ((isProbDist_singleSiteMarginal hν u).nonneg d)
          (spinExpect_nonneg (condSpinDist_nonneg hν.nonneg {u} (fun _ ↦ d)) hg)) (mem_univ c)
      have hfbar_le : fbar u c ≤ 1 / b :=
        ((le_div_iff₀ hc_pos).mpr (by linarith)).trans (one_div_le_one_div_of_le hb0 hmb_c)
      have hconv := sq_sub_one_le_mul_log_sub hb0 (by linarith)
        (spinExpect_nonneg (condSpinDist_nonneg hν.nonneg _ _) hg) hfbar_le
      have h2b : (fbar u c - 1) ^ 2 ≤ (2 / b) * (fbar u c * Real.log (fbar u c) - fbar u c + 1) :=
        by have hm := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ 2 / b)
           have hl : (2 / b) * (b / 2 * (fbar u c - 1) ^ 2) = (fbar u c - 1) ^ 2 := by
             field_simp [hb0.ne']
           linarith
      exact (mul_le_mul_of_nonneg_left h2b hc_pos.le).trans_eq (by ring)
  have h24 : 2 / b ≤ 4 / b ^ 2 := by rw [div_le_div_iff₀ hb0 (sq_pos_of_pos hb0)]; nlinarith
  have hdrop_nn : 0 ≤ spinEnt ν g - condSpinEnt ν {u}ᶜ g := by
    rw [spinEnt_chain_rule hν {u}ᶜ g]
    have hbh_nn := spinEnt_nonneg hν (f := blockHeatBath ν {u}ᶜ g) fun x ↦ by
      rw [blockHeatBath_def, spinExpect_condSpinDist_eq_div]
      exact div_nonneg (sum_nonneg fun y _ ↦ mul_nonneg (hν.nonneg y) (hg y))
        (pinMass_nonneg hν.nonneg _ _)
    linarith
  exact hu_le.trans (hsum_ent.symm ▸ mul_le_mul_of_nonneg_right h24 hdrop_nn)

/-- Conditional spin entropy on `univ` equals unconditional spin entropy. -/
lemma condSpinEnt_univ {ν : (W → Fin q) → ℝ} (hν : IsProbDist ν) (f : (W → Fin q) → ℝ) :
    condSpinEnt ν univ f = spinEnt ν f := by
  let τ₀ : ((univ : Finset W)ᶜ : Finset W) → Fin q := fun w ↦ False.elim (by simpa using w.2)
  rw [condSpinEnt_def, sum_eq_single τ₀ (fun _ _ hne ↦ absurd (funext fun w ↦
    False.elim (by simpa using w.2)) hne) (fun h ↦ absurd (mem_univ τ₀) h)]
  have hm : pinMass ν univᶜ τ₀ = 1 := by
    rw [pinMass_def, filter_true_of_mem fun _ _ w ↦ False.elim (by simpa using w.2), hν.sum_eq_one]
  have hc : condSpinDist ν univᶜ τ₀ = ν := by
    ext x; rw [condSpinDist_def, hm]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun w ↦ False.elim (by simpa using w.2)) h, div_one]
  rw [marginalSpinDist_def, hm, one_mul, hc]

/-- **Local-to-global one-step entropy contraction (`[CLV26, Lemma 2.4]`)**: under
`IsSpectrallyIndependent ν γ` (`0 ≤ γ`) and `IsMarginallyBounded ν b` (`0 < b ≤ 1 / 2`) on
`k = Fintype.card W ≥ 2` coordinates, one step of coordinate pinning contracts the entropy
drop by at least `max 0 (1 - 4 * γ / (b ^ 2 * (k - 1)))`. -/
theorem oneStep_entropic_contraction {ν : (W → Fin q) → ℝ} (hν : IsProbDist ν)
    (hk : 2 ≤ Fintype.card W) {γ b : ℝ} (hγ : 0 ≤ γ) (hsi : IsSpectrallyIndependent ν γ)
    (hb0 : 0 < b) (hb1 : b ≤ 1 / 2) (hmb : IsMarginallyBounded ν b)
    {f : (W → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    let k : ℝ := Fintype.card W; max 0 (1 - 4 * γ / (b ^ 2 * (k - 1))) *
        (spinEnt ν f - (1 / k) * ∑ u : W, condSpinEnt ν {u}ᶜ f) ≤
      (1 / k) * ∑ u : W, condSpinEnt ν {u}ᶜ f -
        (1 / (k * (k - 1))) * ∑ u : W, ∑ v ∈ univ.erase u, condSpinEnt ν {u, v}ᶜ f := by
  intro k; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < k - 1 := by
    have hk2 : (2 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast hk
    change 0 < (Fintype.card W : ℝ) - 1; linarith
  have hkk1_pos : 0 < k * (k - 1) := mul_pos hk_pos hk1_pos
  have hcard_erase (u : W) : ((univ.erase u : Finset W).card : ℝ) = k - 1 := by
    rw [card_erase_of_mem (mem_univ u), card_univ, Nat.cast_sub (by omega : 1 ≤ Fintype.card W)]
    push_cast; rfl
  rcases le_total (1 - 4 * γ / (b ^ 2 * (k - 1))) 0 with hneg | hpos_coeff
  · rw [max_eq_left hneg, zero_mul]
    have hsum_le : ∑ u : W, ∑ v ∈ univ.erase u, condSpinEnt ν {u, v}ᶜ f ≤
        (k - 1) * ∑ u : W, condSpinEnt ν {u}ᶜ f := by
      rw [mul_sum]; refine sum_le_sum fun u _ ↦ (sum_le_sum fun v _ ↦
        condSpinEnt_mono hν (compl_subset_compl.mpr
          (singleton_subset_iff.mpr (mem_insert_self u {v}))) hf).trans_eq
        (by rw [sum_const, nsmul_eq_mul, hcard_erase u])
    have hc : (1 / (k * (k - 1))) * ((k - 1) * ∑ u : W, condSpinEnt ν {u}ᶜ f) =
        (1 / k) * ∑ u : W, condSpinEnt ν {u}ᶜ f := by field_simp [hk_pos.ne', hk1_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hkk1_pos.le)]
  · rw [max_eq_right hpos_coeff]
    rcases eq_or_lt_of_le (spinExpect_nonneg hν.nonneg hf) with hE0 | hE_pos
    · have hz (x) : ν x * f x = 0 :=
        (sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg (hν.nonneg y) (hf y)).mp hE0.symm x
          (mem_univ x)
      have hent0 : spinEnt ν f = 0 := by
        rw [spinEnt_def, ← hE0, zero_mul, sub_zero]
        exact sum_eq_zero fun x _ ↦ by rw [← mul_assoc, hz x, zero_mul]
      have hcond0 (S) : condSpinEnt ν S f = 0 := by
        linarith [condSpinEnt_univ hν f ▸ condSpinEnt_mono hν (subset_univ S) hf,
          condSpinEnt_nonneg hν S hf]
      simp [hent0, hcond0]
    · have hnorm (g : (W → Fin q) → ℝ) (hg : ∀ x, 0 ≤ g x) (hEg : spinExpect ν g = 1) :
          (1 - 4 * γ / (b ^ 2 * (k - 1))) *
              (spinEnt ν g - (1 / k) * ∑ u : W, condSpinEnt ν {u}ᶜ g) ≤
            (1 / k) * ∑ u : W, condSpinEnt ν {u}ᶜ g -
              (1 / (k * (k - 1))) * ∑ u : W, ∑ v ∈ univ.erase u, condSpinEnt ν {u, v}ᶜ g := by
        have h1 := sum_le_sum fun u (_ : u ∈ univ) ↦ sum_le_sum fun v (_ : v ∈ univ.erase u) ↦
          condSpinEnt_pair_drop_bound hν u v hg hEg
        simp_rw [sum_sub_distrib] at h1
        have hLHS : (∑ u : W, ∑ v ∈ univ.erase u, ∑ d : Fin q, singleSiteMarginal ν v d *
              (spinExpect (condSpinDist ν {v} (fun _ ↦ d)) g *
                Real.log (spinExpect (condSpinDist ν {v} (fun _ ↦ d)) g))) =
            (k - 1) * ∑ u : W, (spinEnt ν g - condSpinEnt ν {u}ᶜ g) := by
          have hswap : (∑ u : W, ∑ v ∈ univ.erase u, ∑ d : Fin q, singleSiteMarginal ν v d *
                (spinExpect (condSpinDist ν {v} (fun _ ↦ d)) g *
                  Real.log (spinExpect (condSpinDist ν {v} (fun _ ↦ d)) g))) =
              ∑ v : W, ∑ _u ∈ univ.erase v, (spinEnt ν g - condSpinEnt ν {v}ᶜ g) := by
            trans ∑ u : W, ∑ v : W, if v ≠ u then spinEnt ν g - condSpinEnt ν {v}ᶜ g else 0
            · refine sum_congr rfl fun u _ ↦ ?_; rw [← sum_filter (p := (· ≠ u)),
                show univ.filter (fun v : W ↦ v ≠ u) = univ.erase u by ext v; simp]
              exact sum_congr rfl fun v _ ↦ by
                rw [spinEnt_sub_condSpinEnt_compl_singleton hν v g, hEg, Real.log_one, mul_zero,
                  sub_zero]
            · rw [sum_comm]; exact sum_congr rfl fun v _ ↦ by
                rw [← sum_filter (p := fun u ↦ v ≠ u)]; congr 1; ext u; simp [ne_comm]
          rw [hswap, mul_sum]
          exact sum_congr rfl fun v _ ↦ by rw [sum_const, nsmul_eq_mul, hcard_erase v]
        let τ₀ : (∅ : Finset W) → Fin q := fun w ↦ False.elim (notMem_empty w.1 w.2)
        have hτ₀ : 0 < pinMass ν ∅ τ₀ := by rw [pinMass_empty hν τ₀]; exact zero_lt_one
        let d_act : ↥(activePairs ν ∅ τ₀) → ℝ := fun a ↦ singleSiteMarginal ν a.1.1 a.1.2
        let w : ↥(activePairs ν ∅ τ₀) → ℝ :=
          fun a ↦ √(d_act a) * (spinExpect (condSpinDist ν {a.1.1} (fun _ ↦ a.1.2)) g - 1)
        have hquad := (isSpectrallyIndependent_iff_quadForm.mp hsi) ∅ τ₀ hτ₀ w
        simp_rw [condSpinDist_empty hν τ₀] at hquad
        have hquad_le :
            dotProduct w (Matrix.symmetrizedMarkov (influenceMatrix ν ∅ τ₀) d_act *ᵥ w) ≤
              (4 * γ / b ^ 2) * ∑ u : W, (spinEnt ν g - condSpinEnt ν {u}ᶜ g) :=
          hquad.trans ((mul_le_mul_of_nonneg_left
            (dotProduct_le_ent_drop hν hb0 hb1 hmb hg hEg) hγ).trans_eq (by ring))
        have hcov_eq := cov_eq_symmetrizedMarkov_quadForm hν g; dsimp only at hcov_eq hquad_le
        have hcomb : (k - 1 - 4 * γ / b ^ 2) * ∑ u : W, (spinEnt ν g - condSpinEnt ν {u}ᶜ g) ≤
            (∑ u : W, ∑ v ∈ univ.erase u, condSpinEnt ν {u}ᶜ g) -
              ∑ u : W, ∑ v ∈ univ.erase u, condSpinEnt ν {u, v}ᶜ g := by
          rw [← hcov_eq] at hquad_le; rw [hLHS] at h1; linarith
        have hS1 : (∑ u : W, (spinEnt ν g - condSpinEnt ν {u}ᶜ g)) =
            k * (spinEnt ν g - (1 / k) * ∑ u : W, condSpinEnt ν {u}ᶜ g) := by
          rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
          change k * spinEnt ν g - _ = _; field_simp [hk_pos.ne']
        have hS2 : (∑ u : W, ∑ v ∈ univ.erase u, condSpinEnt ν {u}ᶜ g) =
            (k - 1) * ∑ u : W, condSpinEnt ν {u}ᶜ g := by
          simp_rw [sum_const, nsmul_eq_mul, hcard_erase, ← mul_sum]
        rw [hS1, hS2] at hcomb; have hdiv := div_le_div_of_nonneg_right hcomb hkk1_pos.le
        rwa [show (k - 1 - 4 * γ / b ^ 2) * (k * (spinEnt ν g - (1 / k) * ∑ u : W,
              condSpinEnt ν {u}ᶜ g)) / (k * (k - 1)) = (1 - 4 * γ / (b ^ 2 * (k - 1))) *
              (spinEnt ν g - (1 / k) * ∑ u : W, condSpinEnt ν {u}ᶜ g) by
              field_simp [hk_pos.ne', hk1_pos.ne', hb0.ne'],
          show ((k - 1) * ∑ u : W, condSpinEnt ν {u}ᶜ g -
              ∑ u : W, ∑ v ∈ univ.erase u, condSpinEnt ν {u, v}ᶜ g) / (k * (k - 1)) =
              (1 / k) * ∑ u : W, condSpinEnt ν {u}ᶜ g -
                (1 / (k * (k - 1))) * ∑ u : W, ∑ v ∈ univ.erase u, condSpinEnt ν {u, v}ᶜ g by
              field_simp [hk_pos.ne', hk1_pos.ne']] at hdiv
      let E := spinExpect ν f; have hc_nn : 0 ≤ E⁻¹ := inv_nonneg.mpr hE_pos.le
      have hcs (S) : condSpinEnt ν S (fun x ↦ E⁻¹ * f x) = E⁻¹ * condSpinEnt ν S f := by
        simp only [condSpinEnt_def, spinEnt_smul _ hc_nn, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      have hscale := hnorm (fun x ↦ E⁻¹ * f x) (fun x ↦ mul_nonneg hc_nn (hf x))
        (by rw [spinExpect_smul]; exact inv_mul_cancel₀ hE_pos.ne')
      simp_rw [spinEnt_smul ν hc_nn, hcs, ← mul_sum] at hscale
      have hmulE := mul_le_mul_of_nonneg_left hscale hE_pos.le
      have hE1 : E * E⁻¹ = 1 := mul_inv_cancel₀ hE_pos.ne'
      linear_combination hmulE - (1 - 4 * γ / (b ^ 2 * (k - 1))) * (spinEnt ν f -
        (1 / k) * ∑ u : W, condSpinEnt ν {u}ᶜ f) * hE1 + ((1 / k) * ∑ u : W, condSpinEnt ν {u}ᶜ f -
        (1 / (k * (k - 1))) * ∑ u : W, ∑ v ∈ univ.erase u, condSpinEnt ν {u, v}ᶜ f) * hE1

end OneStepContraction

end Papers.arxiv_2610_25391
