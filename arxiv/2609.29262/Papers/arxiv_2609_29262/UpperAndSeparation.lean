module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Lavi, "The Marcus-Minc Transform
   Inequality", arXiv:2609.29262, https://arxiv.org/abs/2609.29262v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_29262.Defs
public import Papers.arxiv_2609_29262.LowerBound
public import Papers.arxiv_2609_29262.SubpermanentBound

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 4–5: Transformed Upper Bound and Separation in Orders at Least Four

This module formalizes Sections 4 and 5 of Yair Lavi's paper
*"The Marcus–Minc Transform Inequality"*, establishing the upper permanent estimate for the
Marcus–Minc transform and separating the upper and lower bounds in every dimension $n \ge 4$:

- `Papers.arxiv_2609_29262.permanent_uniformMatrix_add_smul`: subpermanent expansion
  $\mathrm{per}(J_n + t B) = \sum_{k=0}^n \frac{(n - k)!}{n^{n - k}} t^k \sigma_k(B)$.
- `Papers.arxiv_2609_29262.permanent_uniformMatrix_add_smul_zeroSumProj`: explicit identity
  $\mathrm{per}(J_n + t Q) = d_n T_n(t)$.
- `Papers.arxiv_2609_29262.permanent_marcusMincTransform_div_vdwConstant_le`,
  `Papers.arxiv_2609_29262.marcusMinc_two_scale_bounds`: transformed upper bound
  $\mathrm{per}\,\tau_n(A) / d_n \le 1 + \beta_n \|A - J_n\|_F^2$ and combined two-scale bounds.
- `Papers.arxiv_2609_29262.upperCoeff_lt_one_div_two_mul_of_five_le`,
  `Papers.arxiv_2609_29262.upperCoeff_four_eq`, `Papers.arxiv_2609_29262.quantGapCoeff_pos`:
  strict coefficient separation $\beta_n < a_n$ and positivity of $\epsilon_n$ for $n \ge 4$.
- `Papers.arxiv_2609_29262.marcusMincGap_ge`,
  `Papers.arxiv_2609_29262.marcusMinc_ineq_of_four_le`,
  `Papers.arxiv_2609_29262.marcusMinc_eq_iff_of_four_le`: quantitative Marcus–Minc gap bound
  $G_n(A) \ge d_n \epsilon_n \|A - J_n\|_F^2$ and uniqueness of $J_n$ for $n \ge 4$.

## Source correspondence

Corresponds to `marcus-minc-transform-inequality.tex`, Sections 1, 4,
and 5:
- Section 1, Theorem 1.2 (`(1.6)`), `(1.7)`, `(1.8)`, `(1.9)`: `marcusMinc_two_scale_bounds`,
  `upperPoly_four_eq`, `upperPoly_four_one_third`, `upperCoeff_four_eq`, `lowerCoeff_four_eq`,
  `lowerCoeff_sub_upperCoeff_four`, `quantGapCoeff_pos`, `marcusMincGap_ge`.
- Section 4, equations `(4.1)`–`(4.4)`: `permanent_uniformMatrix_add_smul`,
  `permanent_marcusMincTransform_le_aux`, `permanent_uniformMatrix_add_smul_zeroSumProj`,
  `permanent_marcusMincTransform_div_vdwConstant_le`.
- Section 5, equations `(5.1)`–`(5.7)`: `upperPoly_eq_one_sub_pow_mul_sum`, `upperPoly_lt_exp`,
  `log_one_sub_add_div_eq_integral`, `log_one_sub_add_div_le`, `upperCoeff_lt_of_five_le`,
  `poly_sep_identity_five_le`, `marcusMinc_strict_chain_of_five_le`, `marcusMincGap_ge_sub`,
  `marcusMinc_ineq_of_four_le`, `marcusMinc_eq_iff_of_four_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_29262

/-! ### Private Combinatorial Helpers -/

private lemma card_compl_fin {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k) :
    (Finset.univ \ T).card = n - k := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]

private lemma orderIsoOfFin_symm_eq_of_val_eq {α : Type*} [LinearOrder α] {k : ℕ}
    {S₁ S₂ : Finset α} (h : S₁ = S₂) (h₁ : S₁.card = k) (h₂ : S₂.card = k)
    {x₁ x₂ : α} (hx : x₁ = x₂) (hx₁ : x₁ ∈ S₁) (hx₂ : x₂ ∈ S₂) :
    (S₁.orderIsoOfFin h₁).symm ⟨x₁, hx₁⟩ = (S₂.orderIsoOfFin h₂).symm ⟨x₂, hx₂⟩ := by
  subst h hx
  rfl

private noncomputable def permSplitInv {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k)
    (q : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k} ×
      Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) :
    Equiv.Perm (Fin n) :=
  let eT := T.orderIsoOfFin hT
  have hTc : (Finset.univ \ T).card = n - k := card_compl_fin T hT
  let eTc := (Finset.univ \ T).orderIsoOfFin hTc
  let S : Finset (Fin n) := q.1.1
  have hS : S.card = k := (Finset.mem_powersetCard.mp q.1.2).2
  let eS := S.orderIsoOfFin hS
  have hSc : (Finset.univ \ S).card = n - k := card_compl_fin S hS
  let eSc := (Finset.univ \ S).orderIsoOfFin hSc
  let π := q.2.1
  let ρ := q.2.2
  let f : Fin n → Fin n := fun x ↦
    if hx : x ∈ T then (eS (π (eT.symm ⟨x, hx⟩)) : Fin n)
    else (eSc (ρ (eTc.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)) : Fin n)
  have hf : Function.Injective f := fun x y h ↦ by
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · simp only [f, hx, hy, ↓reduceDIte] at h
      have h1 := π.injective (eS.injective (Subtype.coe_injective h))
      have h2 := congrArg (fun u ↦ (eT u : Fin n)) h1
      simpa using h2
    · simp only [f, hx, hy, ↓reduceDIte] at h
      have hy' : y ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
      have hmemS : (eS (π (eT.symm ⟨x, hx⟩)) : Fin n) ∈ S := (eS _).2
      have hnotS : (eSc (ρ (eTc.symm ⟨y, hy'⟩)) : Fin n) ∉ S :=
        (Finset.mem_sdiff.mp (eSc (ρ (eTc.symm ⟨y, hy'⟩))).2).2
      exact (hnotS (h ▸ hmemS)).elim
    · simp only [f, hx, hy, ↓reduceDIte] at h
      have hx' : x ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      have hmemS : (eS (π (eT.symm ⟨y, hy⟩)) : Fin n) ∈ S := (eS _).2
      have hnotS : (eSc (ρ (eTc.symm ⟨x, hx'⟩)) : Fin n) ∉ S :=
        (Finset.mem_sdiff.mp (eSc (ρ (eTc.symm ⟨x, hx'⟩))).2).2
      exact (hnotS (h.symm ▸ hmemS)).elim
    · simp only [f, hx, hy, ↓reduceDIte] at h
      have h1 := ρ.injective (eSc.injective (Subtype.coe_injective h))
      have h2 := congrArg (fun u ↦ (eTc u : Fin n)) h1
      simpa using h2
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)

private lemma permSplitInv_apply {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k)
    (q : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k} ×
      Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)))
    (x : Fin n) :
    permSplitInv T hT q x =
      if hx : x ∈ T then
        (q.1.1.orderIsoOfFin (Finset.mem_powersetCard.mp q.1.2).2
          (q.2.1 ((T.orderIsoOfFin hT).symm ⟨x, hx⟩)) : Fin n)
      else
        ((Finset.univ \ q.1.1).orderIsoOfFin
            (card_compl_fin q.1.1 (Finset.mem_powersetCard.mp q.1.2).2)
          (q.2.2 (((Finset.univ \ T).orderIsoOfFin (card_compl_fin T hT)).symm
            ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)) : Fin n) := by
  dsimp [permSplitInv]
  exact Equiv.ofBijective_apply _ _ x

private noncomputable def permSplitTo {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k)
    (σ : Equiv.Perm (Fin n)) :
    {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k} ×
      Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)) :=
  let eT := T.orderIsoOfFin hT
  have hTc : (Finset.univ \ T).card = n - k := card_compl_fin T hT
  let eTc := (Finset.univ \ T).orderIsoOfFin hTc
  let S : Finset (Fin n) := T.image σ
  have hS : S.card = k := (Finset.card_image_of_injective T σ.injective).trans hT
  have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
  let eS := S.orderIsoOfFin hS
  have hSc : (Finset.univ \ S).card = n - k := card_compl_fin S hS
  let eSc := (Finset.univ \ S).orderIsoOfFin hSc
  let πFun : Fin k → Fin k := fun ℓ ↦
    eS.symm ⟨σ (eT ℓ), Finset.mem_image_of_mem σ (eT ℓ).2⟩
  have hπ : Function.Injective πFun := fun ℓ₁ ℓ₂ h ↦ by
    have h1 := congrArg (fun u ↦ (eS u : Fin n)) h
    simp only [πFun, OrderIso.apply_symm_apply] at h1
    exact eT.injective (Subtype.coe_injective (σ.injective h1))
  let π : Equiv.Perm (Fin k) :=
    Equiv.ofBijective πFun ((Fintype.bijective_iff_injective_and_card πFun).mpr ⟨hπ, rfl⟩)
  let ρFun : Fin (n - k) → Fin (n - k) := fun m ↦
    eSc.symm ⟨σ (eTc m), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
      obtain ⟨x, hxT, hx⟩ := Finset.mem_image.mp hmem
      exact (Finset.mem_sdiff.mp (eTc m).2).2 (σ.injective hx ▸ hxT)⟩⟩
  have hρ : Function.Injective ρFun := fun m₁ m₂ h ↦ by
    have h1 := congrArg (fun u ↦ (eSc u : Fin n)) h
    simp only [ρFun, OrderIso.apply_symm_apply] at h1
    exact eTc.injective (Subtype.coe_injective (σ.injective h1))
  let ρ : Equiv.Perm (Fin (n - k)) :=
    Equiv.ofBijective ρFun ((Fintype.bijective_iff_injective_and_card ρFun).mpr ⟨hρ, rfl⟩)
  ⟨⟨S, hS_mem⟩, π, ρ⟩

private lemma permSplitTo_fst {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k)
    (σ : Equiv.Perm (Fin n)) :
    (permSplitTo T hT σ).1.1 = T.image σ :=
  rfl

private lemma permSplitTo_snd_fst {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k)
    (σ : Equiv.Perm (Fin n)) (ℓ : Fin k) :
    (permSplitTo T hT σ).2.1 ℓ =
      ((T.image σ).orderIsoOfFin ((Finset.card_image_of_injective T σ.injective).trans hT)).symm
        ⟨σ (T.orderIsoOfFin hT ℓ), Finset.mem_image_of_mem σ (T.orderIsoOfFin hT ℓ).2⟩ := by
  dsimp [permSplitTo]
  exact Equiv.ofBijective_apply _ _ ℓ

private lemma permSplitTo_snd_snd {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k)
    (σ : Equiv.Perm (Fin n)) (m : Fin (n - k)) :
    ((permSplitTo T hT σ).2.2 m : Fin (n - k)) =
      (((Finset.univ \ T.image σ).orderIsoOfFin
        (card_compl_fin (T.image σ)
          ((Finset.card_image_of_injective T σ.injective).trans hT))).symm
        ⟨σ ((Finset.univ \ T).orderIsoOfFin (card_compl_fin T hT) m),
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
            obtain ⟨x, hxT, hx⟩ := Finset.mem_image.mp hmem
            exact (Finset.mem_sdiff.mp
              ((Finset.univ \ T).orderIsoOfFin (card_compl_fin T hT) m).2).2
              (σ.injective hx ▸ hxT)⟩⟩ : Fin (n - k)) := by
  dsimp [permSplitTo]
  exact Equiv.ofBijective_apply _ _ m

private lemma orderIsoOfFin_apply_symm_val {α : Type*} [LinearOrder α] {k : ℕ}
    {S : Finset α} (hS : S.card = k) (y : α) (hy : y ∈ S) :
    ((S.orderIsoOfFin hS ((S.orderIsoOfFin hS).symm ⟨y, hy⟩)) : α) = y :=
  congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨y, hy⟩)

private lemma orderIsoOfFin_symm_apply_val {α : Type*} [LinearOrder α] {k : ℕ}
    {S : Finset α} (hS : S.card = k) (i : Fin k) :
    (S.orderIsoOfFin hS).symm ⟨(S.orderIsoOfFin hS i : α), (S.orderIsoOfFin hS i).2⟩ = i :=
  (S.orderIsoOfFin hS).symm_apply_apply i

private noncomputable def permSplitEquiv {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k) :
    Equiv.Perm (Fin n) ≃
      {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k} ×
        Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)) where
  toFun := permSplitTo T hT
  invFun := permSplitInv T hT
  left_inv σ := by
    refine Equiv.Perm.ext fun x ↦ ?_
    rw [permSplitInv_apply]
    split_ifs with hx
    · rw [permSplitTo_snd_fst]
      have hfst : (permSplitTo T hT σ).1.1 = T.image σ := rfl
      have hcard : (T.image σ).card = k :=
        (Finset.card_image_of_injective T σ.injective).trans hT
      have hsymm :
          ((T.image σ).orderIsoOfFin hcard).symm
              ⟨σ (T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm ⟨x, hx⟩)),
                Finset.mem_image_of_mem σ
                  (T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm ⟨x, hx⟩)).2⟩ =
            ((permSplitTo T hT σ).1.1.orderIsoOfFin
              (Finset.mem_powersetCard.mp (permSplitTo T hT σ).1.2).2).symm
              ⟨σ (T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm ⟨x, hx⟩)),
                hfst ▸ Finset.mem_image_of_mem σ
                  (T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm ⟨x, hx⟩)).2⟩ :=
        orderIsoOfFin_symm_eq_of_val_eq hfst.symm _ _ rfl _ _
      rw [hsymm, orderIsoOfFin_apply_symm_val]
      exact congrArg σ (orderIsoOfFin_apply_symm_val hT x hx)
    · rw [permSplitTo_snd_snd]
      have hx' : x ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      have hfst : Finset.univ \ (permSplitTo T hT σ).1.1 = Finset.univ \ T.image σ := rfl
      have hsymm :
          ((Finset.univ \ T.image σ).orderIsoOfFin
              (card_compl_fin (T.image σ)
                ((Finset.card_image_of_injective T σ.injective).trans hT))).symm
              ⟨σ ((Finset.univ \ T).orderIsoOfFin (card_compl_fin T hT)
                (((Finset.univ \ T).orderIsoOfFin (card_compl_fin T hT)).symm ⟨x, hx'⟩)),
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
                  obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp hmem
                  exact (Finset.mem_sdiff.mp ((Finset.univ \ T).orderIsoOfFin
                    (card_compl_fin T hT) (((Finset.univ \ T).orderIsoOfFin
                      (card_compl_fin T hT)).symm ⟨x, hx'⟩)).2).2
                    (σ.injective hy ▸ hyT)⟩⟩ =
            ((Finset.univ \ (permSplitTo T hT σ).1.1).orderIsoOfFin
              (card_compl_fin (permSplitTo T hT σ).1.1
                (Finset.mem_powersetCard.mp (permSplitTo T hT σ).1.2).2)).symm
              ⟨σ ((Finset.univ \ T).orderIsoOfFin (card_compl_fin T hT)
                (((Finset.univ \ T).orderIsoOfFin (card_compl_fin T hT)).symm ⟨x, hx'⟩)),
                hfst ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
                  obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp hmem
                  exact (Finset.mem_sdiff.mp ((Finset.univ \ T).orderIsoOfFin
                    (card_compl_fin T hT) (((Finset.univ \ T).orderIsoOfFin
                      (card_compl_fin T hT)).symm ⟨x, hx'⟩)).2).2
                    (σ.injective hy ▸ hyT)⟩⟩ :=
        orderIsoOfFin_symm_eq_of_val_eq hfst.symm _ _ rfl _ _
      rw [hsymm, orderIsoOfFin_apply_symm_val]
      exact congrArg σ (orderIsoOfFin_apply_symm_val (card_compl_fin T hT) x hx')
  right_inv q := by
    rcases q with ⟨⟨S, hS_mem⟩, π, ρ⟩
    let σ := permSplitInv T hT ⟨⟨S, hS_mem⟩, π, ρ⟩
    let eT := T.orderIsoOfFin hT
    have hTc : (Finset.univ \ T).card = n - k := card_compl_fin T hT
    let eTc := (Finset.univ \ T).orderIsoOfFin hTc
    have hS : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
    let eS := S.orderIsoOfFin hS
    have hSc : (Finset.univ \ S).card = n - k := card_compl_fin S hS
    let eSc := (Finset.univ \ S).orderIsoOfFin hSc
    have himg : T.image σ = S := by
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        dsimp [σ]
        rw [permSplitInv_apply]
        split_ifs
        exact (eS _).2
      · intro hy
        let x : Fin n := (eT (π.symm (eS.symm ⟨y, hy⟩)) : Fin n)
        have hx : x ∈ T := (eT _).2
        refine ⟨x, hx, ?_⟩
        dsimp [σ]
        rw [permSplitInv_apply]
        split_ifs
        have h1 : (T.orderIsoOfFin hT).symm ⟨x, hx⟩ = π.symm (eS.symm ⟨y, hy⟩) := by
          dsimp [x, eT]
          exact orderIsoOfFin_symm_apply_val hT _
        rw [h1, (π : Fin k ≃ Fin k).apply_symm_apply _]
        exact orderIsoOfFin_apply_symm_val hS y hy
    refine Prod.ext (Subtype.ext himg) (Prod.ext ?_ ?_)
    · refine Equiv.Perm.ext fun ℓ ↦ ?_
      change (permSplitTo T hT σ).2.1 ℓ = π ℓ
      rw [permSplitTo_snd_fst]
      have hval : σ (T.orderIsoOfFin hT ℓ : Fin n) = (S.orderIsoOfFin hS (π ℓ) : Fin n) := by
        dsimp [σ]
        rw [permSplitInv_apply]
        split_ifs with hcond
        · exact congrArg (fun u ↦ (S.orderIsoOfFin hS (π u) : Fin n))
            ((T.orderIsoOfFin hT).symm_apply_apply ℓ)
        · exact absurd (T.orderIsoOfFin hT ℓ).2 hcond
      rw [orderIsoOfFin_symm_eq_of_val_eq himg _ hS hval _ (S.orderIsoOfFin hS (π ℓ)).2]
      exact orderIsoOfFin_symm_apply_val hS (π ℓ)
    · refine Equiv.Perm.ext fun m ↦ ?_
      change (permSplitTo T hT σ).2.2 m = ρ m
      rw [permSplitTo_snd_snd]
      have hval :
          σ ((Finset.univ \ T).orderIsoOfFin (card_compl_fin T hT) m : Fin n) =
            ((Finset.univ \ S).orderIsoOfFin (card_compl_fin S hS) (ρ m) : Fin n) := by
        dsimp [σ]
        rw [permSplitInv_apply]
        split_ifs with hcond
        · exact absurd hcond
            (Finset.mem_sdiff.mp
              ((Finset.univ \ T).orderIsoOfFin (card_compl_fin T hT) m).2).2
        · exact congrArg (fun u ↦ ((Finset.univ \ S).orderIsoOfFin hSc (ρ u) : Fin n))
            (((Finset.univ \ T).orderIsoOfFin hTc).symm_apply_apply m)
      have hcompl : Finset.univ \ T.image σ = Finset.univ \ S := by
        rw [himg]
      rw [orderIsoOfFin_symm_eq_of_val_eq hcompl _ hSc hval _
        ((Finset.univ \ S).orderIsoOfFin (card_compl_fin S hS) (ρ m)).2]
      exact orderIsoOfFin_symm_apply_val hSc (ρ m)

private lemma permSplitEquiv_symm_apply {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k)
    (q : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k} ×
      Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)))
    (x : Fin n) :
    (permSplitEquiv T hT).symm q x = permSplitInv T hT q x :=
  rfl

private lemma permSplitEquiv_symm_prod {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (T : Finset (Fin n)) (hT : T.card = k)
    (S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k})
    (π : Equiv.Perm (Fin k)) (ρ : Equiv.Perm (Fin (n - k))) :
    (∏ j ∈ T, B ((permSplitEquiv T hT).symm ⟨S, π, ρ⟩ j) j) =
      ∏ ℓ : Fin k,
        submatrixOfFinset B S.1 T (Finset.mem_powersetCard.mp S.2).2 hT (π ℓ) ℓ := by
  rw [← Finset.prod_coe_sort T]
  refine (Fintype.prod_equiv (T.orderIsoOfFin hT).toEquiv
    (fun ℓ : Fin k ↦
      submatrixOfFinset B S.1 T (Finset.mem_powersetCard.mp S.2).2 hT (π ℓ) ℓ)
    (fun j : T ↦ B ((permSplitEquiv T hT).symm ⟨S, π, ρ⟩ j.1) j.1)
    fun ℓ ↦ ?_).symm
  symm
  have hℓ : (T.orderIsoOfFin hT ℓ : Fin n) ∈ T := (T.orderIsoOfFin hT ℓ).2
  change B ((permSplitEquiv T hT).symm ⟨S, π, ρ⟩ (T.orderIsoOfFin hT ℓ : Fin n))
      (T.orderIsoOfFin hT ℓ : Fin n) =
    submatrixOfFinset B S.1 T (Finset.mem_powersetCard.mp S.2).2 hT (π ℓ) ℓ
  rw [permSplitEquiv_symm_apply, permSplitInv_apply]
  split_ifs
  rw [orderIsoOfFin_symm_apply_val hT ℓ, submatrixOfFinset_apply]

private lemma sum_perm_prod_over_subset {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (T : Finset (Fin n)) (hT : T.card = k) :
    (∑ σ : Equiv.Perm (Fin n), ∏ j ∈ T, B (σ j) j) =
      ((n - k).factorial : ℝ) *
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
          (submatrixOfFinset B S.1 T
            (Finset.mem_powersetCard.mp S.2).2 hT).permanent := by
  have heq :
      (∑ σ : Equiv.Perm (Fin n), ∏ j ∈ T, B (σ j) j) =
        ∑ q : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k} ×
            Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)),
          ∏ ℓ : Fin k,
            submatrixOfFinset B q.1.1 T
              (Finset.mem_powersetCard.mp q.1.2).2 hT (q.2.1 ℓ) ℓ := by
    refine Fintype.sum_equiv (permSplitEquiv T hT)
      (fun σ ↦ ∏ j ∈ T, B (σ j) j)
      (fun q ↦ ∏ ℓ : Fin k,
        submatrixOfFinset B q.1.1 T
          (Finset.mem_powersetCard.mp q.1.2).2 hT (q.2.1 ℓ) ℓ)
      fun σ ↦ ?_
    nth_rw 1 [← (permSplitEquiv T hT).symm_apply_apply σ]
    exact permSplitEquiv_symm_prod B T hT
      (permSplitEquiv T hT σ).1 (permSplitEquiv T hT σ).2.1
      (permSplitEquiv T hT σ).2.2
  rw [heq, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hconst : ∀ π : Equiv.Perm (Fin k),
      (∑ _ρ : Equiv.Perm (Fin (n - k)),
        ∏ ℓ : Fin k,
          submatrixOfFinset B S.1 T (Finset.mem_powersetCard.mp S.2).2 hT (π ℓ) ℓ) =
        ((n - k).factorial : ℝ) *
          ∏ ℓ : Fin k,
            submatrixOfFinset B S.1 T (Finset.mem_powersetCard.mp S.2).2 hT (π ℓ) ℓ :=
    fun π ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hconst, ← Finset.mul_sum]
  rfl

private lemma permanent_smul_uniformMatrix_add_smul (n : ℕ) (c t : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (c • uniformMatrix n + t • B).permanent =
      ∑ k ∈ Finset.range (n + 1),
        ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) * c ^ (n - k) * t ^ k *
          subpermanentSum B k := by
  rw [Matrix.permanent]
  have hexp : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (c • uniformMatrix n + t • B) (σ i) i) =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
          (c ^ (n - T.card) / (n : ℝ) ^ (n - T.card)) * t ^ T.card *
            ∏ j ∈ T, B (σ j) j := fun σ ↦ by
    have hterm : ∀ i : Fin n,
        (c • uniformMatrix n + t • B) (σ i) i = t * B (σ i) i + c / (n : ℝ) := fun i ↦ by
      simp [uniformMatrix_apply]
      ring
    simp_rw [hterm]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hcard : (Finset.univ \ T).card = n - T.card := card_compl_fin T rfl
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hcard, div_pow]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap :
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∑ σ : Equiv.Perm (Fin n),
            (c ^ (n - T.card) / (n : ℝ) ^ (n - T.card)) * t ^ T.card *
              ∏ j ∈ T, B (σ j) j) =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
          (c ^ (n - T.card) / (n : ℝ) ^ (n - T.card)) * t ^ T.card *
            ∑ σ : Equiv.Perm (Fin n), ∏ j ∈ T, B (σ j) j :=
    Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap, Finset.powerset_card_biUnion, Finset.sum_biUnion,
    Finset.card_univ, Fintype.card_fin]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_attach]
    have hinner :
        (∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
            (c ^ (n - T.1.card) / (n : ℝ) ^ (n - T.1.card)) * t ^ T.1.card *
              ∑ σ : Equiv.Perm (Fin n), ∏ j ∈ T.1, B (σ j) j) =
          ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) * c ^ (n - k) * t ^ k *
            ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
              ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
                (submatrixOfFinset B S.1 T.1
                  (Finset.mem_powersetCard.mp S.2).2
                  (Finset.mem_powersetCard.mp T.2).2).permanent := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hT : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
      have hpow_c :
          (c ^ (n - T.1.card) / (n : ℝ) ^ (n - T.1.card)) * t ^ T.1.card =
            (c ^ (n - k) / (n : ℝ) ^ (n - k)) * t ^ k := by
        rw [hT]
      rw [sum_perm_prod_over_subset B T.1 hT, hpow_c]
      ring
    rw [hinner, Finset.sum_comm, subpermanentSum_def]
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hab ((Finset.mem_powersetCard.mp hx₁).2.symm.trans
        (Finset.mem_powersetCard.mp hx₂).2)

private lemma subpermanentSum_one_matrix (n k : ℕ) :
    subpermanentSum (1 : Matrix (Fin n) (Fin n) ℝ) k = (Nat.choose n k : ℝ) := by
  classical
  rw [subpermanentSum_def]
  have hterm :
      ∀ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
        (∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
          (submatrixOfFinset (1 : Matrix (Fin n) (Fin n) ℝ) S.1 T.1
            (Finset.mem_powersetCard.mp S.2).2
            (Finset.mem_powersetCard.mp T.2).2).permanent) = 1 := fun S _ ↦ by
    have hS : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
    rw [Finset.sum_eq_single S]
    · have hsub_id : submatrixOfFinset (1 : Matrix (Fin n) (Fin n) ℝ) S.1 S.1 hS hS =
          (1 : Matrix (Fin k) (Fin k) ℝ) := by
        ext i j
        simp only [submatrixOfFinset_apply, Matrix.one_apply]
        have hinj : Function.Injective (fun ℓ : Fin k ↦ (S.1.orderIsoOfFin hS ℓ : Fin n)) :=
          Subtype.coe_injective.comp (S.1.orderIsoOfFin hS).injective
        simp
      rw [hsub_id, Matrix.permanent_one]
    · intro T _ hST
      have hT : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
      have hne : S.1 ≠ T.1 := fun h ↦ hST (Subtype.ext h.symm)
      have hnotsub : ¬ S.1 ⊆ T.1 := fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [hS, hT]))
      obtain ⟨x, hxS, hxT⟩ := Finset.not_subset.mp hnotsub
      let i₀ : Fin k := (S.1.orderIsoOfFin hS).symm ⟨x, hxS⟩
      have hi₀_val : (S.1.orderIsoOfFin hS i₀ : Fin n) = x := by
        simp [i₀]
      rw [Matrix.permanent]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) ?_
      rw [submatrixOfFinset_apply, (σ : Fin k ≃ Fin k).apply_symm_apply i₀, hi₀_val]
      have hj_mem : (T.1.orderIsoOfFin hT (σ.symm i₀) : Fin n) ∈ T.1 :=
        (T.1.orderIsoOfFin hT (σ.symm i₀)).2
      have hne_entry : x ≠ (T.1.orderIsoOfFin hT (σ.symm i₀) : Fin n) := fun h ↦
        hxT (h ▸ hj_mem)
      rw [Matrix.one_apply, ite_eq_right]
      intro h
      exact hne_entry h
    · intro h
      exact (h (Finset.mem_attach _ _)).elim
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach,
    Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul, mul_one]

/-! ### 1. Section 4: Subpermanent Expansion and Transformed Upper Bound -/

/-- Subpermanent expansion of $\mathrm{per}(J_n + t B)$ for any $n \times n$ real matrix $B$ and
scalar $t \in \mathbb{R}$:
$\mathrm{per}(J_n + t B) = \sum_{k=0}^n \frac{(n - k)!}{n^{n - k}} t^k \sigma_k(B)$. -/
theorem permanent_uniformMatrix_add_smul (n : ℕ) (t : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (uniformMatrix n + t • B).permanent =
      ∑ k ∈ Finset.range (n + 1),
        ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) * t ^ k * subpermanentSum B k := by
  have h := permanent_smul_uniformMatrix_add_smul n 1 t B
  simp only [one_smul, one_pow, mul_one] at h
  exact h

/-- Explicit permanent formula for $J_n + t Q$:
$\mathrm{per}(J_n + t Q) = \sum_{k=0}^n \binom{n}{k} t^k (n - k)!
\left(\frac{1 - t}{n}\right)^{n - k}$. -/
theorem permanent_uniformMatrix_add_smul_zeroSumProj (n : ℕ) (t : ℝ) :
    (uniformMatrix n + t • zeroSumProj n).permanent =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * t ^ k * ((n - k).factorial : ℝ) *
          ((1 - t) / (n : ℝ)) ^ (n - k) := by
  have hmat : uniformMatrix n + t • zeroSumProj n =
      (1 - t) • uniformMatrix n + t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [zeroSumProj_apply, hij] <;> ring
  rw [hmat, permanent_smul_uniformMatrix_add_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [subpermanentSum_one_matrix, div_pow]
  ring

/-- Normalized permanent formula for $J_n + t Q$ in terms of $d_n$ and $T_n(t)$ for `1 ≤ n`:
$\mathrm{per}(J_n + t Q) = d_n T_n(t)$. -/
theorem permanent_uniformMatrix_add_smul_zeroSumProj_eq_vdwConstant_mul {n : ℕ} (hn : 1 ≤ n)
    (t : ℝ) :
    (uniformMatrix n + t • zeroSumProj n).permanent = vdwConstant n * upperPoly n t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [permanent_uniformMatrix_add_smul_zeroSumProj, upperPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hpow_n : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [vdwConstant_def, div_pow, mul_pow, hpow_n]
  field_simp [hn_ne, hk_ne]
  rw [← hchoose]
  ring

/-- Intermediate subpermanent bound for the Marcus–Minc transform of $A \in \Omega_n$ (`2 ≤ n`),
with $q = \frac{1}{n - 1}$ and $r^2 = \|A - J_n\|_F^2$:
$\mathrm{per}\,\tau_n(A) \le d_n + \frac{r^2}{n - 1} \sum_{k=2}^n
\frac{(n - k)!}{n^{n - k}} q^k \sigma_k(Q)
= d_n + \frac{r^2}{n - 1} \bigl(\mathrm{per}(J_n + q Q) - d_n\bigr)$. -/
theorem permanent_marcusMincTransform_le_aux {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (marcusMincTransform A).permanent ≤
      vdwConstant n +
        ((A - uniformMatrix n).frobNormSq / ((n : ℝ) - 1)) *
          ∑ k ∈ Finset.Ico 2 (n + 1),
            ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) *
              (1 / ((n : ℝ) - 1)) ^ k * subpermanentSum (zeroSumProj n) k ∧
    vdwConstant n +
        ((A - uniformMatrix n).frobNormSq / ((n : ℝ) - 1)) *
          ∑ k ∈ Finset.Ico 2 (n + 1),
            ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) *
              (1 / ((n : ℝ) - 1)) ^ k * subpermanentSum (zeroSumProj n) k =
      vdwConstant n +
        ((A - uniformMatrix n).frobNormSq / ((n : ℝ) - 1)) *
          ((uniformMatrix n + (1 / ((n : ℝ) - 1)) • zeroSumProj n).permanent -
            vdwConstant n) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let q : ℝ := 1 / ((n : ℝ) - 1)
  have hq_nonneg : 0 ≤ q := by positivity
  let B : Matrix (Fin n) (Fin n) ℝ := A - uniformMatrix n
  have hB_margin : HasZeroMargins B := hasZeroMargins_sub_uniformMatrix hn1 hA
  have hB_norm : ‖B‖ ≤ 1 := l2_opNorm_sub_uniformMatrix_le_one hn1 hA
  have htau : marcusMincTransform A = uniformMatrix n + (-q) • B := by
    rw [marcusMincTransform_eq_sub_smul hn A, sub_eq_add_neg, neg_smul]
  have hsplit : ∀ f : ℕ → ℝ,
      (∑ k ∈ Finset.range (n + 1), f k) =
        f 0 + f 1 + ∑ k ∈ Finset.Ico 2 (n + 1), f k := fun f ↦ by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
    norm_num
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1), add_assoc]
  have hQ_eq :
      (∑ k ∈ Finset.Ico 2 (n + 1),
          ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) *
            q ^ k * subpermanentSum (zeroSumProj n) k) =
        (uniformMatrix n + q • zeroSumProj n).permanent - vdwConstant n := by
    rw [permanent_uniformMatrix_add_smul, hsplit]
    have h0 : ((n - 0).factorial : ℝ) / (n : ℝ) ^ (n - 0) *
        q ^ 0 * subpermanentSum (zeroSumProj n) 0 = vdwConstant n := by
      simp [vdwConstant_def]
    have h1 : ((n - 1).factorial : ℝ) / (n : ℝ) ^ (n - 1) *
        q ^ 1 * subpermanentSum (zeroSumProj n) 1 = 0 := by
      rw [subpermanentSum_one_of_hasZeroMargins (hasZeroMargins_zeroSumProj hn1), mul_zero]
    rw [h0, h1, add_zero, add_sub_cancel_left]
  refine ⟨?_, congrArg (fun u ↦ vdwConstant n + (B.frobNormSq / ((n : ℝ) - 1)) * u) hQ_eq⟩
  rw [htau, permanent_uniformMatrix_add_smul, hsplit]
  have h0B : ((n - 0).factorial : ℝ) / (n : ℝ) ^ (n - 0) *
      (-q) ^ 0 * subpermanentSum B 0 = vdwConstant n := by
    simp [vdwConstant_def]
  have h1B : ((n - 1).factorial : ℝ) / (n : ℝ) ^ (n - 1) *
      (-q) ^ 1 * subpermanentSum B 1 = 0 := by
    rw [subpermanentSum_one_of_hasZeroMargins hB_margin, mul_zero]
  rw [h0B, h1B, add_zero]
  gcongr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hk2 : 2 ≤ k := hk.1
  have hkn : k ≤ n := Nat.lt_succ_iff.mp hk.2
  have hsub_le := abs_subpermanentSum_le hk2 hkn hB_margin hB_norm
  have hpref_nonneg : 0 ≤ ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) * q ^ k := by
    positivity
  calc
    ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) * (-q) ^ k * subpermanentSum B k
        ≤ |((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) * (-q) ^ k * subpermanentSum B k| :=
          le_abs_self _
    _ = ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) * q ^ k * |subpermanentSum B k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_neg,
            abs_of_nonneg hq_nonneg]
    _ ≤ ((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) * q ^ k *
          ((subpermanentSum (zeroSumProj n) k / ((n : ℝ) - 1)) * B.frobNormSq) :=
          mul_le_mul_of_nonneg_left hsub_le hpref_nonneg
    _ = (B.frobNormSq / ((n : ℝ) - 1)) *
          (((n - k).factorial : ℝ) / (n : ℝ) ^ (n - k) *
            q ^ k * subpermanentSum (zeroSumProj n) k) := by
          ring

/-- **Normalized Transformed Upper Bound**: for every `2 ≤ n` and
`A ∈ doublyStochastic ℝ (Fin n)`,
`marcusMincTransform A |>.permanent / vdwConstant n ≤`
`1 + upperCoeff n * (A - uniformMatrix n).frobNormSq`. -/
theorem permanent_marcusMincTransform_div_vdwConstant_le {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (marcusMincTransform A).permanent / vdwConstant n ≤
      1 + upperCoeff n * (A - uniformMatrix n).frobNormSq := by
  have hd_pos : 0 < vdwConstant n := vdwConstant_pos n
  have haux := permanent_marcusMincTransform_le_aux hn hA
  have hle : (marcusMincTransform A).permanent ≤
      vdwConstant n +
        ((A - uniformMatrix n).frobNormSq / ((n : ℝ) - 1)) *
          ((uniformMatrix n + (1 / ((n : ℝ) - 1)) • zeroSumProj n).permanent -
            vdwConstant n) :=
    haux.1.trans_eq haux.2
  rw [permanent_uniformMatrix_add_smul_zeroSumProj_eq_vdwConstant_mul (by omega)] at hle
  have hrhs :
      vdwConstant n +
          ((A - uniformMatrix n).frobNormSq / ((n : ℝ) - 1)) *
            (vdwConstant n * upperPoly n (1 / ((n : ℝ) - 1)) - vdwConstant n) =
        vdwConstant n * (1 + upperCoeff n * (A - uniformMatrix n).frobNormSq) := by
    rw [upperCoeff_def]
    ring
  rw [hrhs] at hle
  rwa [div_le_iff₀ hd_pos, mul_comm]

/-- **Transformed Upper Bound**: for every `2 ≤ n` and `A ∈ doublyStochastic ℝ (Fin n)`,
`marcusMincTransform A |>.permanent ≤`
`vdwConstant n * (1 + upperCoeff n * (A - uniformMatrix n).frobNormSq)`. -/
theorem permanent_marcusMincTransform_le_vdwConstant_mul {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (marcusMincTransform A).permanent ≤
      vdwConstant n * (1 + upperCoeff n * (A - uniformMatrix n).frobNormSq) := by
  have h := permanent_marcusMincTransform_div_vdwConstant_le hn hA
  rwa [div_le_iff₀ (vdwConstant_pos n), mul_comm] at h

/-- **Two-Scale Global Permanent Bounds**: for every `2 ≤ n` and
`A ∈ doublyStochastic ℝ (Fin n)`,
`Real.exp (lowerCoeff n * (A - uniformMatrix n).frobNormSq) ≤ A.permanent / vdwConstant n` and
`marcusMincTransform A |>.permanent / vdwConstant n ≤`
`1 + upperCoeff n * (A - uniformMatrix n).frobNormSq`. -/
theorem marcusMinc_two_scale_bounds {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    Real.exp (lowerCoeff n * (A - uniformMatrix n).frobNormSq) ≤
        A.permanent / vdwConstant n ∧
      (marcusMincTransform A).permanent / vdwConstant n ≤
        1 + upperCoeff n * (A - uniformMatrix n).frobNormSq :=
  ⟨exp_le_permanent_div_vdwConstant hn hA,
    permanent_marcusMincTransform_div_vdwConstant_le hn hA⟩

/-! ### 2. Section 5: Analytic Bounds and Separation for `n ≥ 5` -/

/-- Truncated exponential representation of $T_n(q)$ for `3 ≤ n` and `q = 1 / (n - 1)`:
$T_n(q) = (1 - q)^n \sum_{k=0}^n \frac{1}{k!} \left(\frac{n q}{1 - q}\right)^k$. -/
theorem upperPoly_eq_one_sub_pow_mul_sum {n : ℕ} (hn : 3 ≤ n) :
    let q : ℝ := 1 / ((n : ℝ) - 1)
    upperPoly n q =
      (1 - q) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (1 / (k.factorial : ℝ)) * ((n : ℝ) * q / (1 - q)) ^ k := by
  intro q
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hq_lt : q < 1 := by
    dsimp [q]
    rw [div_lt_one hn1_pos]
    linarith
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt.ne'
  rw [upperPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (1 - q) ^ n = (1 - q) ^ (n - k) * (1 - q) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [div_pow, hpow]
  field_simp [h1q_ne]

/-- Strict exponential upper bound for $T_n(q)$ when `3 ≤ n` and `q = 1 / (n - 1)`:
$T_n(q) < \exp\!\left(n \left[\log(1 - q) + \frac{q}{1 - q}\right]\right)$. -/
theorem upperPoly_lt_exp {n : ℕ} (hn : 3 ≤ n) :
    let q : ℝ := 1 / ((n : ℝ) - 1)
    upperPoly n q <
      Real.exp ((n : ℝ) * (Real.log (1 - q) + q / (1 - q))) := by
  intro q
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1q_pos : 0 < 1 - q := by
    have hq_lt : q < 1 := by
      dsimp [q]
      rw [div_lt_one hn1_pos]
      linarith
    linarith
  have hpow_exp : (1 - q) ^ n = Real.exp ((n : ℝ) * Real.log (1 - q)) := by
    rw [← Real.rpow_natCast (1 - q) n, Real.rpow_def_of_pos h1q_pos, mul_comm]
  have hexp_split :
      Real.exp ((n : ℝ) * (Real.log (1 - q) + q / (1 - q))) =
        (1 - q) ^ n * Real.exp ((n : ℝ) * q / (1 - q)) := by
    rw [mul_add, Real.exp_add, hpow_exp, mul_div_assoc']
  rw [upperPoly_eq_one_sub_pow_mul_sum hn, hexp_split]
  refine mul_lt_mul_of_pos_left ?_ (pow_pos h1q_pos n)
  let y : ℝ := (n : ℝ) * q / (1 - q)
  have hy_pos : 0 < y := by
    have hq_pos : 0 < q := by dsimp [q]; positivity
    dsimp [y]
    positivity
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1), (1 / (k.factorial : ℝ)) * y ^ k) =
        ∑ k ∈ Finset.range (n + 1), y ^ k / (k.factorial : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum_eq]
  have hlast_pos : 0 < y ^ (n + 1) / ((n + 1).factorial : ℝ) := by positivity
  have hle_exp := Real.sum_le_exp_of_nonneg hy_pos.le (n + 2)
  rw [Finset.sum_range_succ] at hle_exp
  linarith

/-- Integral identity for the logarithmic remainder on `0 ≤ q < 1`:
$\int_0^q \frac{t}{(1 - t)^2}\,dt = \log(1 - q) + \frac{q}{1 - q}$. -/
theorem log_one_sub_add_div_eq_integral {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∫ t in (0 : ℝ)..q, t / (1 - t) ^ 2 = Real.log (1 - q) + q / (1 - q) := by
  let F : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t / (1 - t)
  let F' : ℝ → ℝ := fun t ↦ t / (1 - t) ^ 2
  have hderiv : ∀ t ∈ Set.uIcc 0 q, HasDerivAt F (F' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hq0, Set.mem_Icc] at ht
    have h1t : 1 - t ≠ 0 := by linarith
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using hid.const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t :=
      hsub.log h1t
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / (1 - x))
        ((1 * (1 - t) - t * (-1)) / (1 - t) ^ 2) t :=
      hid.div hsub h1t
    have hcomb := hlog.fun_add hdiv
    have hval : -1 / (1 - t) + (1 * (1 - t) - t * -1) / (1 - t) ^ 2 = F' t := by
      dsimp [F']
      field_simp [h1t]
      ring
    exact hval ▸ hcomb
  have hint : IntervalIntegrable F' MeasureTheory.volume 0 q := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hq0]
    refine continuousOn_id.div ((continuousOn_const.sub continuousOn_id).pow 2) fun t ht ↦ ?_
    rw [Set.mem_Icc] at ht
    have h1t : 1 - t ≠ 0 := by linarith
    exact pow_ne_zero 2 h1t
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = 0 := by
    simp [F]
  rw [heq, hF0, sub_zero]

/-- Elementary quadratic upper bound for `0 ≤ q < 1`:
$\log(1 - q) + \frac{q}{1 - q} \le \frac{q^2}{2(1 - q)^2}$. -/
theorem log_one_sub_add_div_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Real.log (1 - q) + q / (1 - q) ≤ q ^ 2 / (2 * (1 - q) ^ 2) := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - u + Real.log (1 + u)
  let g' : ℝ → ℝ := fun u ↦ u ^ 2 / (1 + u)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine ((continuousOn_id.pow 2).div_const 2 |>.sub continuousOn_id).add ?_
    exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun u hu ↦ by
      rw [Set.mem_Ici] at hu
      linarith
  have hg_deriv : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt g (g' u) (interior (Set.Ici (0 : ℝ))) u := fun u hu ↦ by
    rw [interior_Ici, Set.mem_Ioi] at hu
    have h1u : 1 + u ≠ 0 := by linarith
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
      convert (hasDerivAt_pow 2 u).div_const (2 : ℝ) using 1
      ring
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using (hid.const_add (1 : ℝ)).log h1u
    have hcomb := (hsq.fun_sub hid).fun_add hlog
    have hval : u - 1 + 1 / (1 + u) = g' u := by
      dsimp [g']
      field_simp [h1u]
      ring
    exact (hval ▸ hcomb).hasDerivWithinAt
  have hg_nonneg : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ g' u := fun u hu ↦ by
    rw [interior_Ici, Set.mem_Ioi] at hu
    dsimp [g']
    positivity
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont hg_deriv hg_nonneg
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  let u : ℝ := q / (1 - q)
  have hu_nonneg : 0 ≤ u := div_nonneg hq0 h1q_pos.le
  have hg0_le : g 0 ≤ g u := hmono Set.self_mem_Ici hu_nonneg hu_nonneg
  have hg0 : g 0 = 0 := by simp [g]
  have h1u_eq : 1 + u = (1 - q)⁻¹ := by
    dsimp [u]
    field_simp [h1q_pos.ne']
    ring
  have hgu : g u = q ^ 2 / (2 * (1 - q) ^ 2) - (Real.log (1 - q) + q / (1 - q)) := by
    have hsq_u : u ^ 2 / 2 = q ^ 2 / (2 * (1 - q) ^ 2) := by
      dsimp [u]
      rw [div_pow, div_div, mul_comm ((1 - q) ^ 2) 2]
    dsimp [g]
    rw [h1u_eq, Real.log_inv, hsq_u]
    dsimp [u]
    ring
  rw [hg0, hgu] at hg0_le
  linarith

/-- Rational upper bound on $T_n(1/(n-1))$ and $\beta_n$ for `5 ≤ n`:
$T_n(1/(n-1)) < \frac{1}{1 - x}$ where $x = \frac{n}{2(n-2)^2}$, and
$\beta_n < \frac{n}{(n - 1)(2(n - 2)^2 - n)}$. -/
theorem upperCoeff_lt_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    upperPoly n (1 / ((n : ℝ) - 1)) <
        1 / (1 - (n : ℝ) / (2 * ((n : ℝ) - 2) ^ 2)) ∧
      upperCoeff n <
        (n : ℝ) / (((n : ℝ) - 1) * (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ))) := by
  have hn3 : 3 ≤ n := by omega
  have hn_real : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  let q : ℝ := 1 / ((n : ℝ) - 1)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one hn1_pos]
    linarith
  have hT_exp := upperPoly_lt_exp hn3
  have hlog_le := log_one_sub_add_div_le hq0 hq1
  let x : ℝ := (n : ℝ) / (2 * ((n : ℝ) - 2) ^ 2)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hdenom_pos : 0 < 2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ) := by
    have hid : 2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ) =
        2 * ((n : ℝ) - 5) ^ 2 + 11 * ((n : ℝ) - 5) + 13 := by
      ring
    have hn5 : (0 : ℝ) ≤ (n : ℝ) - 5 := sub_nonneg.mpr hn_real
    rw [hid]
    positivity
  have h1x_pos : 0 < 1 - x := by
    have hid : 1 - x = (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ)) / (2 * ((n : ℝ) - 2) ^ 2) := by
      dsimp [x]
      have hne : 2 * ((n : ℝ) - 2) ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    rw [hid]
    positivity
  have hq_div : q / (1 - q) = 1 / ((n : ℝ) - 2) := by
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
    have h1q : 1 - q = ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
      dsimp [q]
      nth_rw 1 [← div_self hn1_ne]
      rw [← sub_div]
      ring_nf
    dsimp [q]
    rw [h1q, div_div_div_cancel_right₀ hn1_ne]
  have hnx_eq : (n : ℝ) * (q ^ 2 / (2 * (1 - q) ^ 2)) = x := by
    have hsq : ∀ a b : ℝ, a ^ 2 / (2 * b ^ 2) = (a / b) ^ 2 / 2 := fun a b ↦ by
      rw [div_pow, div_div, mul_comm (b ^ 2) 2]
    rw [hsq q (1 - q), hq_div, one_div, inv_pow, div_eq_mul_inv,
      ← mul_inv, mul_comm (((n : ℝ) - 2) ^ 2) 2, ← div_eq_mul_inv]
  have hexp_le : Real.exp ((n : ℝ) * (Real.log (1 - q) + q / (1 - q))) ≤ Real.exp x := by
    rw [← hnx_eq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_le hn_pos.le)
  have hexp_lt_inv : Real.exp x < 1 / (1 - x) := by
    have hadd := Real.add_one_lt_exp (neg_ne_zero.mpr hx_pos.ne')
    have h1x_lt : 1 - x < (Real.exp x)⁻¹ := by
      rw [Real.exp_neg] at hadd
      linarith
    rw [one_div]
    exact lt_inv_of_lt_inv₀ h1x_pos h1x_lt
  have hT_lt : upperPoly n q < 1 / (1 - x) :=
    (lt_of_lt_of_le hT_exp hexp_le).trans hexp_lt_inv
  refine ⟨hT_lt, ?_⟩
  rw [upperCoeff_def]
  have hsub_lt : upperPoly n q - 1 < 1 / (1 - x) - 1 := sub_lt_sub_right hT_lt 1
  have hdiv_lt : (upperPoly n q - 1) / ((n : ℝ) - 1) < (1 / (1 - x) - 1) / ((n : ℝ) - 1) :=
    div_lt_div_of_pos_right hsub_lt hn1_pos
  have hrhs_eq :
      (1 / (1 - x) - 1) / ((n : ℝ) - 1) =
        (n : ℝ) / (((n : ℝ) - 1) * (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ))) := by
    have h1x_eq : 1 - x = (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ)) / (2 * ((n : ℝ) - 2) ^ 2) := by
      dsimp [x]
      have hne : 2 * ((n : ℝ) - 2) ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    rw [h1x_eq, one_div_div]
    have hd_ne : 2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ) ≠ 0 := hdenom_pos.ne'
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
    field_simp [hd_ne, hn1_ne]
    ring
  exact hdiv_lt.trans_eq hrhs_eq

/-- Algebraic cubic identity separating $\beta_n$ from $1 / (2n)$ for `n ≥ 5`:
$2 n^3 - 13 n^2 + 17 n - 8 = 2 (n - 5)^3 + 17 (n - 5)^2 + 37 (n - 5) + 2$. -/
theorem poly_sep_identity_five_le (n : ℝ) :
    2 * n ^ 3 - 13 * n ^ 2 + 17 * n - 8 =
      2 * (n - 5) ^ 3 + 17 * (n - 5) ^ 2 + 37 * (n - 5) + 2 := by
  ring

/-- Strict separation $\beta_n < \frac{1}{2n}$ for every `5 ≤ n`. -/
theorem upperCoeff_lt_one_div_two_mul_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    upperCoeff n < 1 / (2 * (n : ℝ)) := by
  have hn_real : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hbeta := (upperCoeff_lt_of_five_le hn).2
  have hdenom_pos : 0 < 2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ) := by
    have hid : 2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ) =
        2 * ((n : ℝ) - 5) ^ 2 + 11 * ((n : ℝ) - 5) + 13 := by
      ring
    have hn5 : (0 : ℝ) ≤ (n : ℝ) - 5 := sub_nonneg.mpr hn_real
    rw [hid]
    positivity
  have hpoly_pos : 0 < 2 * (n : ℝ) ^ 3 - 13 * (n : ℝ) ^ 2 + 17 * (n : ℝ) - 8 := by
    rw [poly_sep_identity_five_le]
    have hn5 : (0 : ℝ) ≤ (n : ℝ) - 5 := sub_nonneg.mpr hn_real
    positivity
  have hdiff :
      1 / (2 * (n : ℝ)) -
          (n : ℝ) / (((n : ℝ) - 1) * (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ))) =
        (2 * (n : ℝ) ^ 3 - 13 * (n : ℝ) ^ 2 + 17 * (n : ℝ) - 8) /
          (2 * (n : ℝ) * ((n : ℝ) - 1) * (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ))) := by
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    have hd_ne : 2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ) ≠ 0 := hdenom_pos.ne'
    field_simp [hn_ne, hn1_ne, hd_ne]
    ring
  have hdiff_pos :
      0 < 1 / (2 * (n : ℝ)) -
        (n : ℝ) / (((n : ℝ) - 1) * (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ))) := by
    rw [hdiff]
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  linarith

/-- Strict coefficient separation $\beta_n < a_n$ for every `5 ≤ n`. -/
theorem upperCoeff_lt_lowerCoeff_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    upperCoeff n < lowerCoeff n :=
  (upperCoeff_lt_one_div_two_mul_of_five_le hn).trans
    (one_div_two_mul_lt_lowerCoeff (by omega))

/-- Positivity of the explicit quantitative gap coefficient `quantGapCoeff n` for every `4 ≤ n`. -/
theorem quantGapCoeff_pos {n : ℕ} (hn : 4 ≤ n) : 0 < quantGapCoeff n := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · rw [quantGapCoeff_four]
    norm_num
  · have hn_ge5 : 5 ≤ n := hn5
    have hn_real : (5 : ℝ) ≤ n := by exact_mod_cast hn_ge5
    rw [quantGapCoeff_of_five_le hn_ge5]
    have hdenom_pos : 0 < 2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ) := by
      have hid : 2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ) =
          2 * ((n : ℝ) - 5) ^ 2 + 11 * ((n : ℝ) - 5) + 13 := by
        ring
      have hn5' : (0 : ℝ) ≤ (n : ℝ) - 5 := sub_nonneg.mpr hn_real
      rw [hid]
      positivity
    have hpoly_pos : 0 < 2 * (n : ℝ) ^ 3 - 13 * (n : ℝ) ^ 2 + 17 * (n : ℝ) - 8 := by
      rw [poly_sep_identity_five_le]
      have hn5' : (0 : ℝ) ≤ (n : ℝ) - 5 := sub_nonneg.mpr hn_real
      positivity
    have hdiff :
        1 / (2 * (n : ℝ)) -
            (n : ℝ) / (((n : ℝ) - 1) * (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ))) =
          (2 * (n : ℝ) ^ 3 - 13 * (n : ℝ) ^ 2 + 17 * (n : ℝ) - 8) /
            (2 * (n : ℝ) * ((n : ℝ) - 1) * (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ))) := by
      have hn_ne : (n : ℝ) ≠ 0 := by linarith
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
      have hd_ne : 2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ) ≠ 0 := hdenom_pos.ne'
      field_simp [hn_ne, hn1_ne, hd_ne]
      ring
    rw [hdiff]
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity

/-- Strict separation chain for `5 ≤ n`, `A ∈ doublyStochastic ℝ (Fin n)`, and
`A ≠ uniformMatrix n`:
$\frac{\mathrm{per}\,\tau_n(A)}{d_n} \le 1 + \beta_n r^2 < 1 + \frac{r^2}{2n} < e^{r^2 / (2n)}
\le \frac{\mathrm{per}\,A}{d_n}$. -/
theorem marcusMinc_strict_chain_of_five_le {n : ℕ} (hn : 5 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n))
    (hne : A ≠ uniformMatrix n) :
    (marcusMincTransform A).permanent / vdwConstant n ≤
        1 + upperCoeff n * (A - uniformMatrix n).frobNormSq ∧
      1 + upperCoeff n * (A - uniformMatrix n).frobNormSq <
        1 + (A - uniformMatrix n).frobNormSq / (2 * (n : ℝ)) ∧
      1 + (A - uniformMatrix n).frobNormSq / (2 * (n : ℝ)) <
        Real.exp ((A - uniformMatrix n).frobNormSq / (2 * (n : ℝ))) ∧
      Real.exp ((A - uniformMatrix n).frobNormSq / (2 * (n : ℝ))) ≤
        A.permanent / vdwConstant n := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hr2_pos : 0 < (A - uniformMatrix n).frobNormSq := by
    have hnonneg := PaperLib.Matrix.frobNormSq_nonneg (A - uniformMatrix n)
    have hne0 : (A - uniformMatrix n).frobNormSq ≠ 0 := fun h ↦
      hne (sub_eq_zero.mp (PaperLib.Matrix.frobNormSq_eq_zero_iff.mp h))
    exact lt_of_le_of_ne hnonneg hne0.symm
  have hup := permanent_marcusMincTransform_div_vdwConstant_le hn2 hA
  have hlow := exp_le_permanent_div_vdwConstant hn2 hA
  have hbeta := upperCoeff_lt_one_div_two_mul_of_five_le hn
  have h1 : 1 + upperCoeff n * (A - uniformMatrix n).frobNormSq <
      1 + (A - uniformMatrix n).frobNormSq / (2 * (n : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right hbeta hr2_pos
    rw [one_div, inv_mul_eq_div] at hmul
    linarith
  have harg_ne : (A - uniformMatrix n).frobNormSq / (2 * (n : ℝ)) ≠ 0 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    positivity
  have h2 : 1 + (A - uniformMatrix n).frobNormSq / (2 * (n : ℝ)) <
      Real.exp ((A - uniformMatrix n).frobNormSq / (2 * (n : ℝ))) := by
    linarith [Real.add_one_lt_exp harg_ne]
  have h3 : Real.exp ((A - uniformMatrix n).frobNormSq / (2 * (n : ℝ))) ≤
      A.permanent / vdwConstant n := by
    have hcoeff := one_div_two_mul_lt_lowerCoeff hn1
    have hexp_le : Real.exp ((A - uniformMatrix n).frobNormSq / (2 * (n : ℝ))) ≤
        Real.exp (lowerCoeff n * (A - uniformMatrix n).frobNormSq) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hcoeff.le hr2_pos.le
      rwa [one_div, inv_mul_eq_div] at hmul
    exact hexp_le.trans hlow
  exact ⟨hup, h1, h2, h3⟩

/-! ### 3. Section 5: Order Four Explicit Constants and Quantitative Gap -/

/-- Explicit polynomial formula $T_4(t) = 1 + 2 t^2 + \frac{8}{3} t^3 + 5 t^4$. -/
theorem upperPoly_four_eq (t : ℝ) :
    upperPoly 4 t = 1 + 2 * t ^ 2 + (8 / 3 : ℝ) * t ^ 3 + 5 * t ^ 4 := by
  rw [upperPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial]
  ring

/-- Value $T_4(1 / 3) = \frac{112}{81}$. -/
theorem upperPoly_four_one_third : upperPoly 4 (1 / 3 : ℝ) = 112 / 81 := by
  rw [upperPoly_four_eq]
  norm_num

/-- Explicit rational value $\beta_4 = \frac{31}{243}$. -/
@[simp]
theorem upperCoeff_four_eq : upperCoeff 4 = 31 / 243 := by
  rw [upperCoeff_def, upperPoly_four_eq]
  norm_num

/-- Explicit rational value $a_4 = \frac{7}{48}$. -/
@[simp]
theorem lowerCoeff_four_eq : lowerCoeff 4 = 7 / 48 := by
  rw [lowerCoeff_def]
  norm_num

/-- Explicit separation difference $a_4 - \beta_4 = \frac{71}{3888}$. -/
theorem lowerCoeff_sub_upperCoeff_four : lowerCoeff 4 - upperCoeff 4 = 71 / 3888 := by
  rw [lowerCoeff_four_eq, upperCoeff_four_eq]
  norm_num

/-- Strict ordering $\frac{1}{8} < \beta_4 < a_4$ in order four. -/
theorem one_div_eight_lt_upperCoeff_four_lt_lowerCoeff_four :
    (1 / 8 : ℝ) < upperCoeff 4 ∧ upperCoeff 4 < lowerCoeff 4 := by
  rw [upperCoeff_four_eq, lowerCoeff_four_eq]
  norm_num

/-- Strict coefficient separation $\beta_n < a_n$ for every `4 ≤ n`. -/
theorem upperCoeff_lt_lowerCoeff_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    upperCoeff n < lowerCoeff n := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · exact one_div_eight_lt_upperCoeff_four_lt_lowerCoeff_four.2
  · exact upperCoeff_lt_lowerCoeff_of_five_le hn5

/-- Sharper quantitative gap inequality $G_n(A) \ge d_n (a_n - \beta_n) \|A - J_n\|_F^2$
for all `2 ≤ n` and `A ∈ doublyStochastic ℝ (Fin n)`. -/
theorem marcusMincGap_ge_sub {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    vdwConstant n * (lowerCoeff n - upperCoeff n) * (A - uniformMatrix n).frobNormSq ≤
      marcusMincGap A := by
  have hd_pos : 0 < vdwConstant n := vdwConstant_pos n
  have hlow := permanent_ge_vdwConstant_mul_exp hn hA
  have hup := permanent_marcusMincTransform_le_vdwConstant_mul hn hA
  have hexp : 1 + lowerCoeff n * (A - uniformMatrix n).frobNormSq ≤
      Real.exp (lowerCoeff n * (A - uniformMatrix n).frobNormSq) := by
    linarith [Real.add_one_le_exp (lowerCoeff n * (A - uniformMatrix n).frobNormSq)]
  have hlow' :
      vdwConstant n * (1 + lowerCoeff n * (A - uniformMatrix n).frobNormSq) ≤ A.permanent :=
    (mul_le_mul_of_nonneg_left hexp hd_pos.le).trans hlow
  rw [marcusMincGap_def]
  linarith

/-- Explicit global quantitative Marcus–Minc gap bound for `4 ≤ n` and
`A ∈ doublyStochastic ℝ (Fin n)`:
$G_n(A) \ge d_n \epsilon_n \|A - J_n\|_F^2$. -/
theorem marcusMincGap_ge {n : ℕ} (hn : 4 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    vdwConstant n * quantGapCoeff n * (A - uniformMatrix n).frobNormSq ≤
      marcusMincGap A := by
  have hd_pos : 0 < vdwConstant n := vdwConstant_pos n
  have hr2_nonneg : 0 ≤ (A - uniformMatrix n).frobNormSq :=
    PaperLib.Matrix.frobNormSq_nonneg (A - uniformMatrix n)
  have hcoeff_le : quantGapCoeff n ≤ lowerCoeff n - upperCoeff n := by
    rcases eq_or_lt_of_le hn with rfl | hn5
    · rw [quantGapCoeff_four, lowerCoeff_sub_upperCoeff_four]
    · have hn_ge5 : 5 ≤ n := hn5
      rw [quantGapCoeff_of_five_le hn_ge5, lowerCoeff_def]
      have h1 :
          1 / (2 * (n : ℝ)) -
              (n : ℝ) / (((n : ℝ) - 1) * (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ))) ≤
            1 / (2 * (n : ℝ)) - upperCoeff n :=
        sub_le_sub_left (upperCoeff_lt_of_five_le hn_ge5).2.le _
      have h2 : (0 : ℝ) ≤ 1 / (3 * (n : ℝ) ^ 2) := by positivity
      linarith
  have h1 :
      vdwConstant n * quantGapCoeff n * (A - uniformMatrix n).frobNormSq ≤
        vdwConstant n * (lowerCoeff n - upperCoeff n) * (A - uniformMatrix n).frobNormSq := by
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoeff_le hd_pos.le) hr2_nonneg
  exact h1.trans (marcusMincGap_ge_sub (by omega) hA)

/-- The Marcus–Minc transform inequality for all dimensions `4 ≤ n`. -/
theorem marcusMinc_ineq_of_four_le {n : ℕ} (hn : 4 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (marcusMincTransform A).permanent ≤ A.permanent := by
  have hgap := marcusMincGap_ge hn hA
  have hd_pos : 0 < vdwConstant n := vdwConstant_pos n
  have heps_pos : 0 < quantGapCoeff n := quantGapCoeff_pos hn
  have hr2_nonneg : 0 ≤ (A - uniformMatrix n).frobNormSq :=
    PaperLib.Matrix.frobNormSq_nonneg (A - uniformMatrix n)
  have hnonneg : 0 ≤ vdwConstant n * quantGapCoeff n * (A - uniformMatrix n).frobNormSq := by
    positivity
  rw [marcusMincGap_def] at hgap
  linarith

/-- Characterization of equality in the Marcus–Minc inequality for all dimensions `4 ≤ n`:
$\mathrm{per}\,\tau_n(A) = \mathrm{per}\,A \iff A = J_n$. -/
theorem marcusMinc_eq_iff_of_four_le {n : ℕ} (hn : 4 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (marcusMincTransform A).permanent = A.permanent ↔ A = uniformMatrix n := by
  constructor
  · intro heq
    have hgap := marcusMincGap_ge hn hA
    rw [marcusMincGap_def, heq, sub_self] at hgap
    have hd_pos : 0 < vdwConstant n := vdwConstant_pos n
    have heps_pos : 0 < quantGapCoeff n := quantGapCoeff_pos hn
    have hr2_nonneg : 0 ≤ (A - uniformMatrix n).frobNormSq :=
      PaperLib.Matrix.frobNormSq_nonneg (A - uniformMatrix n)
    have hr2_zero : (A - uniformMatrix n).frobNormSq = 0 := by
      by_contra hne
      have hr2_pos : 0 < (A - uniformMatrix n).frobNormSq :=
        lt_of_le_of_ne hr2_nonneg (Ne.symm hne)
      have hprod_pos :
          0 < vdwConstant n * quantGapCoeff n * (A - uniformMatrix n).frobNormSq := by
        positivity
      linarith
    exact sub_eq_zero.mp (PaperLib.Matrix.frobNormSq_eq_zero_iff.mp hr2_zero)
  · rintro rfl
    rw [marcusMincTransform_uniformMatrix (by omega)]

end Papers.arxiv_2609_29262
