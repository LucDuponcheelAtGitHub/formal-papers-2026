module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_24675.ChannelModel
public import Papers.arxiv_2609_24675.RandomCoding
public import Papers.arxiv_2609_24675.RandomCodingAchievability
public import Papers.arxiv_2609_24675.SecondOrderConverse

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Soft Covering, Two-Stage Expurgation, and PPM Covert Achievability

This module completes the pulse-position modulation (PPM) random-coding achievability reduction
(`arXiv:2609.24675v2`, Section IV.A, Proposition 6, Remark 2, and Appendix F) by proving the
information-spectrum channel-resolvability expectation bound for i.i.d. PPM codebooks, combining
threshold decoding with a two-stage `1 - 2 / n^2` key/message expurgation argument, and
constructing deterministic `(M_n, K_n, n, ε, δ)_V` PPM codes with optimal second-order message
rate and `o(√n)` secret-key rate (including keyless `K_n = 1` codes when `D_Q < D_P`) under
standard Lean axioms.

## Main declarations

* `ppmRandomCoding_resolvability_le`: channel-resolvability (soft-covering) expected variational
  distance bound for random PPM codebooks of size `M * K`.
* `exists_covertCodeV_of_ppm_tv_le`: conditioned PPM achievability theorem (Proposition 6)
  producing deterministic PPM `(M_n, K_n, n, ε, δ)_V` codes from `tvPMF ≤ δ - 1 / √n`.
* `exists_keyless_covertCodeV_of_ppm_tv_le`: keyless `K_n = 1` specialization (Remark 2) when
  `D_Q < D_P`.

## Source correspondence

* Section IV.A, Proposition 6, Remark 2, and Appendix F of `latex_0920.tex`
  (`arXiv:2609.24675v2`), including self-contained proofs of the cited soft-covering and
  expurgation steps (Tahmasbi & Bloch 2019, Theorem 5).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2609_24675

/-! ### 1. Information-spectrum soft covering for random PPM codebooks -/

section SoftCovering

private lemma sum_prodPMF_prod_aux {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (g : ι → α → ℝ) :
    ∑ f : ι → α, (prodPMF p f).toReal * ∏ i : ι, g i (f i) =
      ∏ i : ι, ∑ a : α, (p i a).toReal * g i a := by
  have hpt : ∀ f : ι → α,
      (prodPMF p f).toReal * ∏ i : ι, g i (f i) = ∏ i : ι, (p i (f i)).toReal * g i (f i) :=
    fun f ↦ by rw [toReal_prodPMF_apply, Finset.prod_mul_distrib]
  simp_rw [hpt, ← Fintype.prod_sum (fun i a ↦ (p i a).toReal * g i a)]

private lemma sum_prodPMF_eval_aux {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (i₀ : ι) (g : α → ℝ) :
    ∑ f : ι → α, (prodPMF p f).toReal * g (f i₀) = ∑ a : α, (p i₀ a).toReal * g a := by
  let h : ι → α → ℝ := fun i a ↦ if i = i₀ then g a else 1
  have hprod : ∀ f : ι → α, ∏ i : ι, h i (f i) = g (f i₀) := fun f ↦ by
    rw [Finset.prod_eq_single i₀] <;>
      [simp [h]; (intro i _ hi; simp [h, hi]); (intro hi; exact absurd (Finset.mem_univ i₀) hi)]
  calc ∑ f : ι → α, (prodPMF p f).toReal * g (f i₀)
      = ∑ f : ι → α, (prodPMF p f).toReal * ∏ i : ι, h i (f i) :=
        Finset.sum_congr rfl fun f _ ↦ by rw [hprod f]
    _ = ∏ i : ι, ∑ a : α, (p i a).toReal * h i a := sum_prodPMF_prod_aux p h
    _ = ∑ a : α, (p i₀ a).toReal * g a := by
        rw [Finset.prod_eq_single i₀] <;> [simp [h];
          (intro i _ hi; simp [h, hi, (p i).sum_toReal_eq_one]);
          (intro hi; exact absurd (Finset.mem_univ i₀) hi)]

private lemma sum_prodPMF_mul_eval_ne_aux {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (g₁ g₂ : α → ℝ) :
    ∑ f : ι → α, (prodPMF p f).toReal * (g₁ (f i₁) * g₂ (f i₂)) =
      (∑ a : α, (p i₁ a).toReal * g₁ a) * (∑ a : α, (p i₂ a).toReal * g₂ a) := by
  let h : ι → α → ℝ := fun i a ↦ if i = i₁ then g₁ a else if i = i₂ then g₂ a else 1
  have hmem₂ : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
  have hprod : ∀ f : ι → α, ∏ i : ι, h i (f i) = g₁ (f i₁) * g₂ (f i₂) := fun f ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hmem₂]
    have hrest : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, h i (f i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp [h, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
    rw [hrest, mul_one]; simp [h, hne.symm]
  calc ∑ f : ι → α, (prodPMF p f).toReal * (g₁ (f i₁) * g₂ (f i₂))
      = ∑ f : ι → α, (prodPMF p f).toReal * ∏ i : ι, h i (f i) :=
        Finset.sum_congr rfl fun f _ ↦ by rw [hprod f]
    _ = ∏ i : ι, ∑ a : α, (p i a).toReal * h i a := sum_prodPMF_prod_aux p h
    _ = (∑ a : α, (p i₁ a).toReal * g₁ a) * (∑ a : α, (p i₂ a).toReal * g₂ a) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hmem₂]
        have hrest : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, ∑ a, (p i a).toReal * h i a = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            simp [h, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
              (Finset.mem_erase.mp hi).1, (p i).sum_toReal_eq_one]
        rw [hrest, mul_one]; simp [h, hne.symm]

private lemma sum_prodPMF_centered_avg_sq_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] (q : PMF α) (g : α → ℝ) {N : ℝ} (hN : N = (Fintype.card ι : ℝ)) (hN_pos : 0 < N) :
    let μ := ∑ a : α, (q a).toReal * g a
    ∑ f : ι → α, (prodPMF (fun _ : ι ↦ q) f).toReal * ((1 / N) * ∑ i : ι, (g (f i) - μ)) ^ 2 ≤
      (1 / N) * ∑ a : α, (q a).toReal * g a ^ 2 := by
  intro μ
  have hmean0 : ∑ a : α, (q a).toReal * (g a - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
    exact sub_self μ
  have hvar_le : ∑ a : α, (q a).toReal * (g a - μ) ^ 2 ≤ ∑ a : α, (q a).toReal * g a ^ 2 := by
    have hpt : ∀ a : α, (q a).toReal * (g a - μ) ^ 2 =
        (q a).toReal * g a ^ 2 - 2 * μ * ((q a).toReal * g a) + (q a).toReal * μ ^ 2 :=
      fun _ ↦ by ring
    have hexp : ∑ a : α, (q a).toReal * (g a - μ) ^ 2 =
        (∑ a : α, (q a).toReal * g a ^ 2) - μ ^ 2 := by
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, q.sum_toReal_eq_one]; dsimp only [μ]; ring
    linarith [sq_nonneg μ]
  have hexpand : ∀ f : ι → α, ((1 / N) * ∑ i : ι, (g (f i) - μ)) ^ 2 =
      (1 / N ^ 2) * ∑ i₁ : ι, ∑ i₂ : ι, (g (f i₁) - μ) * (g (f i₂) - μ) := fun f ↦ by
    rw [mul_pow, one_div_pow, sq (∑ i : ι, (g (f i) - μ)), Finset.sum_mul_sum]
  simp_rw [hexpand, Finset.mul_sum]; rw [Finset.sum_comm]
  have hswap : (∑ i₁ : ι, ∑ f : ι → α, ∑ i₂ : ι, (prodPMF (fun _ : ι ↦ q) f).toReal *
      ((1 / N ^ 2) * ((g (f i₁) - μ) * (g (f i₂) - μ)))) =
      ∑ i₁ : ι, ∑ i₂ : ι, (1 / N ^ 2) * ∑ f : ι → α,
        (prodPMF (fun _ : ι ↦ q) f).toReal * ((g (f i₁) - μ) * (g (f i₂) - μ)) := by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring
  rw [hswap]
  have hpair : ∀ i₁ i₂ : ι,
      ∑ f : ι → α, (prodPMF (fun _ : ι ↦ q) f).toReal * ((g (f i₁) - μ) * (g (f i₂) - μ)) =
        if i₁ = i₂ then ∑ a : α, (q a).toReal * (g a - μ) ^ 2 else 0 := fun i₁ i₂ ↦ by
    by_cases hij : i₁ = i₂
    · subst hij; simp only [↓reduceIte, ← sq]
      exact sum_prodPMF_eval_aux (fun _ : ι ↦ q) i₁ (fun a ↦ (g a - μ) ^ 2)
    · simp only [hij, ↓reduceIte]
      rw [sum_prodPMF_mul_eval_ne_aux (fun _ : ι ↦ q) hij (fun a ↦ g a - μ) (fun a ↦ g a - μ),
        hmean0, zero_mul]
  simp_rw [hpair]
  have hinner : ∀ i₁ : ι, (∑ i₂ : ι,
      (1 / N ^ 2) * (if i₁ = i₂ then ∑ a : α, (q a).toReal * (g a - μ) ^ 2 else 0)) =
      (1 / N ^ 2) * ∑ a : α, (q a).toReal * (g a - μ) ^ 2 := fun i₁ ↦ by
    rw [← Finset.mul_sum, Finset.sum_ite_eq Finset.univ i₁,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i₁) h)]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
  rw [← Finset.mul_sum, show N * ((1 / N ^ 2) * ∑ a, (q a).toReal * (g a - μ) ^ 2) =
    (1 / N) * ∑ a, (q a).toReal * (g a - μ) ^ 2 by field_simp [hN_pos.ne']]
  exact mul_le_mul_of_nonneg_left hvar_le (one_div_nonneg.mpr hN_pos.le)

private lemma sum_pmf_abs_le_of_sq_le {β : Type*} [Fintype β] (P : PMF β) (U : β → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hsq : ∑ b : β, (P b).toReal * (U b) ^ 2 ≤ c ^ 2) :
    ∑ b : β, (P b).toReal * |U b| ≤ c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have h0 : ∑ b : β, (P b).toReal * (U b) ^ 2 = 0 :=
      le_antisymm (by simpa using hsq)
        (Finset.sum_nonneg fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))] at h0
    refine le_of_eq (Finset.sum_eq_zero fun b hb ↦ mul_eq_zero.mpr ?_)
    exact (mul_eq_zero.mp (h0 b hb)).imp id fun h ↦ abs_eq_zero.mpr (sq_eq_zero_iff.mp h)
  · have hpt : ∀ b : β, (P b).toReal * |U b| ≤
        ((P b).toReal * (U b) ^ 2) / (2 * c) + (P b).toReal * (c / 2) := fun b ↦ by
      have hamgm : |U b| ≤ (U b) ^ 2 / (2 * c) + c / 2 := by
        rw [show (U b) ^ 2 / (2 * c) + c / 2 = ((U b) ^ 2 + c ^ 2) / (2 * c) by
          field_simp [hc_pos.ne']]
        exact (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (|U b| - c), sq_abs (U b)])
      linarith [mul_le_mul_of_nonneg_left hamgm (ENNReal.toReal_nonneg : 0 ≤ (P b).toReal),
        show (P b).toReal * ((U b) ^ 2 / (2 * c) + c / 2) =
          ((P b).toReal * (U b) ^ 2) / (2 * c) + (P b).toReal * (c / 2) by ring]
    calc ∑ b : β, (P b).toReal * |U b|
        ≤ ∑ b : β, (((P b).toReal * (U b) ^ 2) / (2 * c) + (P b).toReal * (c / 2)) :=
          Finset.sum_le_sum fun b _ ↦ hpt b
      _ = (∑ b : β, (P b).toReal * (U b) ^ 2) / (2 * c) + (∑ b : β, (P b).toReal) * (c / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      _ ≤ c ^ 2 / (2 * c) + 1 * (c / 2) := by
          rw [P.sum_toReal_eq_one]
          linarith [div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * c)]
      _ = c := by field_simp [hc_pos.ne']; ring

/-- Information-spectrum channel-resolvability (soft-covering) expectation bound for i.i.d. PPM
random codebooks of size `M * K`: for any threshold `τ : ℝ`, the expected variational distance
between the codebook's induced warden output distribution and `ppmWardenDist` is at most the
`ppmWardenJointPMF` upper tail above `τ` plus `(1 / 2) * √(exp τ / (M * K))`. -/
theorem ppmRandomCoding_resolvability_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {M K n m l : ℕ} (hM : 0 < M) (hK : 0 < K) (hn : 0 < n)
    (hm : 0 < m) (hl : 0 < l) (hml : m * l ≤ n)
    (dec : (Fin K × Fin M → Fin l → Fin m) → (Fin n → Y) → Fin K → Fin M) (τ : ℝ) :
    (∑ cb : Fin K × Fin M → Fin l → Fin m,
      (prodPMF (fun _ : Fin K × Fin M ↦ constProdPMF (uniformFinPMF m hm) l) cb).toReal *
        tvPMF (CovertCode.inducedWardenDist C
            ⟨hM, hK, hn, fun s w ↦ ppmCodeword n m l hml (cb (s, w)), dec cb⟩)
          (ppmWardenDist C n m l hm hml)) ≤
    (∑ p : (Fin l → Fin m) × (Fin n → Z),
      if τ ≤ wardenPPMLLR C n m l hm hml p.1 p.2
      then (ppmWardenJointPMF C n m l hm hml p).toReal else 0) +
    (1 / 2 : ℝ) * Real.sqrt (Real.exp τ / ((M : ℝ) * (K : ℝ))) := by
  classical
  let qPos : PMF (Fin l → Fin m) := constProdPMF (uniformFinPMF m hm) l
  let Ω : PMF (Fin K × Fin M → Fin l → Fin m) := prodPMF (fun _ : Fin K × Fin M ↦ qPos)
  let codeOf (cb : Fin K × Fin M → Fin l → Fin m) : CovertCode Y Z M K n :=
    ⟨hM, hK, hn, fun s w ↦ ppmCodeword n m l hml (cb (s, w)), dec cb⟩
  let N : ℝ := (K : ℝ) * (M : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_pos : 0 < N := mul_pos hK_pos hM_pos
  have hN_card : N = (Fintype.card (Fin K × Fin M) : ℝ) := by simp [N]
  let W : (Fin l → Fin m) → (Fin n → Z) → ℝ := fun pos z ↦
    (channelProdPMF C.wardenChannel (ppmCodeword n m l hml pos) z).toReal
  let P : (Fin n → Z) → ℝ := fun z ↦ (ppmWardenDist C n m l hm hml z).toReal
  have havg_P : ∀ z : Fin n → Z, ∑ pos : Fin l → Fin m, (qPos pos).toReal * W pos z = P z :=
    fun z ↦ by
      dsimp only [qPos, W, P]
      rw [← ppmInputPMF_bind_wardenChannel C n m l hm hl hml, ppmInputPMF_def, PMF.bind_map,
        PMF.bind_apply, tsum_fintype]
      dsimp only [Function.comp_apply]
      rw [ENNReal.toReal_sum fun pos _ ↦ ENNReal.mul_ne_top
        ((constProdPMF (uniformFinPMF m hm) l).apply_ne_top pos)
        ((channelProdPMF C.wardenChannel (ppmCodeword n m l hml pos)).apply_ne_top z)]
      exact Finset.sum_congr rfl fun pos _ ↦ by rw [ENNReal.toReal_mul]
  let W_lo : (Fin l → Fin m) → (Fin n → Z) → ℝ := fun pos z ↦
    if wardenPPMLLR C n m l hm hml pos z < τ then W pos z else 0
  let W_hi : (Fin l → Fin m) → (Fin n → Z) → ℝ := fun pos z ↦
    if τ ≤ wardenPPMLLR C n m l hm hml pos z then W pos z else 0
  have hW_split : ∀ pos z, W pos z = W_lo pos z + W_hi pos z := fun pos z ↦ by
    dsimp only [W_lo, W_hi]
    by_cases h : wardenPPMLLR C n m l hm hml pos z < τ <;> simp [h, not_le.mpr, not_lt.mp]
  let μ_lo : (Fin n → Z) → ℝ := fun z ↦ ∑ pos : Fin l → Fin m, (qPos pos).toReal * W_lo pos z
  let μ_hi : (Fin n → Z) → ℝ := fun z ↦ ∑ pos : Fin l → Fin m, (qPos pos).toReal * W_hi pos z
  have hP_split : ∀ z, P z = μ_lo z + μ_hi z := fun z ↦ by
    rw [← havg_P z]; simp_rw [hW_split, mul_add, Finset.sum_add_distrib]; rfl
  have hW_lo_le_exp : ∀ pos z, W_lo pos z ≤ Real.exp τ * P z := fun pos z ↦ by
    dsimp only [W_lo]; split_ifs with hlt
    · by_cases hPz : P z = 0
      · have hsum0 : ∑ pos' : Fin l → Fin m, (qPos pos').toReal * W pos' z = 0 := by
          rw [havg_P z, hPz]
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun pos' _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hsum0
        have hq_pos : 0 < (qPos pos).toReal := by
          dsimp only [qPos]; rw [constProdPMF_def, toReal_prodPMF_apply]
          refine Finset.prod_pos fun _ _ ↦ ?_
          rw [toReal_uniformFinPMF_apply]; exact div_pos one_pos (Nat.cast_pos.mpr hm)
        have hW0 : W pos z = 0 :=
          (mul_eq_zero.mp (hsum0 pos (Finset.mem_univ pos))).resolve_left hq_pos.ne'
        rw [hW0, hPz, mul_zero]
      · have hPz_pos : 0 < P z := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hPz)
        by_cases hW0 : W pos z = 0
        · rw [hW0]; exact mul_nonneg (Real.exp_pos τ).le hPz_pos.le
        · have hW_pos : 0 < W pos z := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hW0)
          rw [wardenPPMLLR_def] at hlt
          exact (div_le_iff₀ hPz_pos).mp
            ((Real.exp_log (div_pos hW_pos hPz_pos)) ▸ (Real.exp_lt_exp.mpr hlt).le)
    · exact mul_nonneg (Real.exp_pos τ).le ENNReal.toReal_nonneg
  have hW_lo_le_W : ∀ pos z, W_lo pos z ≤ W pos z := fun pos z ↦ by
    dsimp only [W_lo]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hW_lo_nn : ∀ pos z, 0 ≤ W_lo pos z := fun pos z ↦ by
    dsimp only [W_lo]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hW_hi_nn : ∀ pos z, 0 ≤ W_hi pos z := fun pos z ↦ by
    dsimp only [W_hi]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have htv_pt : ∀ (cb : Fin K × Fin M → Fin l → Fin m) (z : Fin n → Z),
      |((codeOf cb).inducedWardenDist C z).toReal - P z| ≤
        |(1 / N) * ∑ idx : Fin K × Fin M, (W_lo (cb idx) z - μ_lo z)| +
          ((1 / N) * ∑ idx : Fin K × Fin M, W_hi (cb idx) z) + μ_hi z := fun cb z ↦ by
    rw [CovertCode.toReal_inducedWardenDist_apply]; dsimp only [codeOf]
    change |(1 / ((K : ℝ) * (M : ℝ))) * ∑ s : Fin K, ∑ w : Fin M, W (cb (s, w)) z - P z| ≤ _
    rw [(Fintype.sum_prod_type fun idx : Fin K × Fin M ↦ W (cb idx) z).symm,
      show (1 / ((K : ℝ) * (M : ℝ))) * ∑ idx, W (cb idx) z - P z =
        ((1 / N) * ∑ idx, (W_lo (cb idx) z - μ_lo z)) +
          ((1 / N) * ∑ idx, W_hi (cb idx) z - μ_hi z) by
        simp_rw [hW_split, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← hN_card, hP_split z]
        dsimp only [N]; field_simp [hN_pos.ne']; ring]
    have hb_nn : 0 ≤ (1 / N) * ∑ idx : Fin K × Fin M, W_hi (cb idx) z :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun idx _ ↦ hW_hi_nn (cb idx) z)
    have hc_nn : 0 ≤ μ_hi z :=
      Finset.sum_nonneg fun pos _ ↦ mul_nonneg ENNReal.toReal_nonneg (hW_hi_nn pos z)
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le ((1 / N) * ∑ idx, (W_lo (cb idx) z - μ_lo z))],
       by linarith [le_abs_self ((1 / N) * ∑ idx, (W_lo (cb idx) z - μ_lo z))]⟩
  have hz_exp : ∀ z : Fin n → Z,
      ∑ cb, (Ω cb).toReal * |((codeOf cb).inducedWardenDist C z).toReal - P z| ≤
        P z * Real.sqrt (Real.exp τ / ((M : ℝ) * (K : ℝ))) + 2 * μ_hi z := fun z ↦ by
    have hhi_exp : ∑ cb, (Ω cb).toReal * ((1 / N) * ∑ idx, W_hi (cb idx) z) = μ_hi z := by
      simp_rw [← mul_assoc, mul_comm _ (1 / N), mul_assoc, Finset.mul_sum]; rw [Finset.sum_comm]
      have hidx : ∀ idx : Fin K × Fin M,
          ∑ cb, (1 / N) * ((Ω cb).toReal * W_hi (cb idx) z) = (1 / N) * μ_hi z := fun idx ↦ by
        rw [← Finset.mul_sum]; congr 1
        exact sum_prodPMF_eval_aux (fun _ : Fin K × Fin M ↦ qPos) idx (fun pos ↦ W_hi pos z)
      simp_rw [hidx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN_card]
      field_simp [hN_pos.ne']
    have hconst_exp : ∑ cb, (Ω cb).toReal * μ_hi z = μ_hi z := by
      rw [← Finset.sum_mul, Ω.sum_toReal_eq_one, one_mul]
    let c_z : ℝ := P z * Real.sqrt (Real.exp τ / ((M : ℝ) * (K : ℝ)))
    have hlo_sq : ∑ cb, (Ω cb).toReal *
        ((1 / N) * ∑ idx, (W_lo (cb idx) z - μ_lo z)) ^ 2 ≤ c_z ^ 2 := by
      have h1 := sum_prodPMF_centered_avg_sq_le qPos (fun pos ↦ W_lo pos z) hN_card hN_pos
      have h2 : ∑ pos, (qPos pos).toReal * (W_lo pos z) ^ 2 ≤ Real.exp τ * (P z) ^ 2 := by
        calc ∑ pos, (qPos pos).toReal * (W_lo pos z) ^ 2
            ≤ ∑ pos, (qPos pos).toReal * ((Real.exp τ * P z) * W pos z) :=
              Finset.sum_le_sum fun pos _ ↦ mul_le_mul_of_nonneg_left (by
                rw [sq]
                exact mul_le_mul (hW_lo_le_exp pos z) (hW_lo_le_W pos z) (hW_lo_nn pos z)
                  (mul_nonneg (Real.exp_pos τ).le ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg
          _ = Real.exp τ * P z * ∑ pos, (qPos pos).toReal * W pos z := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun pos _ ↦ by ring
          _ = Real.exp τ * (P z) ^ 2 := by rw [havg_P z]; ring
      rw [show c_z ^ 2 = (1 / N) * (Real.exp τ * (P z) ^ 2) by
        dsimp only [c_z, N]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hK_pos.ne', hM_pos.ne']]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr hN_pos.le))
    have hlo_abs := sum_pmf_abs_le_of_sq_le Ω
      (fun cb ↦ (1 / N) * ∑ idx, (W_lo (cb idx) z - μ_lo z))
      (mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) hlo_sq
    calc ∑ cb, (Ω cb).toReal * |((codeOf cb).inducedWardenDist C z).toReal - P z|
        ≤ ∑ cb, (Ω cb).toReal * (|(1 / N) * ∑ idx, (W_lo (cb idx) z - μ_lo z)| +
            ((1 / N) * ∑ idx, W_hi (cb idx) z) + μ_hi z) :=
          Finset.sum_le_sum fun cb _ ↦ mul_le_mul_of_nonneg_left (htv_pt cb z)
            ENNReal.toReal_nonneg
      _ = (∑ cb, (Ω cb).toReal * |(1 / N) * ∑ idx, (W_lo (cb idx) z - μ_lo z)|) +
          (∑ cb, (Ω cb).toReal * ((1 / N) * ∑ idx, W_hi (cb idx) z)) +
          (∑ cb, (Ω cb).toReal * μ_hi z) := by simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ c_z + 2 * μ_hi z := by linarith [hlo_abs, hhi_exp, hconst_exp]
  have hswap_tv : (∑ cb, (Ω cb).toReal *
      tvPMF ((codeOf cb).inducedWardenDist C) (ppmWardenDist C n m l hm hml)) =
      (1 / 2 : ℝ) * ∑ z, ∑ cb, (Ω cb).toReal *
        |((codeOf cb).inducedWardenDist C z).toReal - P z| := by
    simp_rw [tvPMF_def, ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    exact Finset.sum_comm
  have htail_eq : ∑ z : Fin n → Z, μ_hi z =
      ∑ p : (Fin l → Fin m) × (Fin n → Z),
        if τ ≤ wardenPPMLLR C n m l hm hml p.1 p.2
        then (ppmWardenJointPMF C n m l hm hml p).toReal else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun pos _ ↦ ?_
    dsimp only [W_hi, qPos, W]; rw [toReal_ppmWardenJointPMF_apply]; split_ifs <;> ring
  change (∑ cb, (Ω cb).toReal *
      tvPMF ((codeOf cb).inducedWardenDist C) (ppmWardenDist C n m l hm hml)) ≤ _
  rw [hswap_tv]
  calc (1 / 2 : ℝ) * ∑ z, ∑ cb, (Ω cb).toReal * |((codeOf cb).inducedWardenDist C z).toReal - P z|
      ≤ (1 / 2 : ℝ) * ∑ z, (P z * Real.sqrt (Real.exp τ / ((M : ℝ) * (K : ℝ))) + 2 * μ_hi z) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hz_exp z) (by norm_num)
    _ = (1 / 2 : ℝ) * ((∑ z, P z) * Real.sqrt (Real.exp τ / ((M : ℝ) * (K : ℝ))) +
          2 * ∑ z, μ_hi z) := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ p : (Fin l → Fin m) × (Fin n → Z),
          if τ ≤ wardenPPMLLR C n m l hm hml p.1 p.2
          then (ppmWardenJointPMF C n m l hm hml p).toReal else 0) +
        (1 / 2 : ℝ) * Real.sqrt (Real.exp τ / ((M : ℝ) * (K : ℝ))) := by
        rw [htail_eq, (ppmWardenDist C n m l hm hml).sum_toReal_eq_one]; ring

end SoftCovering

/-! ### 2. Two-stage `1 - 2 / n^2` subcode expurgation and random-coding core -/

section SubcodeExpurgation

private lemma measureReal_setOf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (P : α → Prop) [DecidablePred P] :
    p.toMeasure.real {a | P a} = ∑ a : α, if P a then (p a).toReal else 0 := by
  have hE : MeasurableSet {a : α | P a} := (Set.toFinite _).measurableSet
  rw [Measure.real, PMF.toMeasure_apply _ hE, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ by
      rw [Set.indicator_apply]; split_ifs <;> [exact p.apply_ne_top a; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : P a <;> simp [Set.mem_ofPred_eq, ha]

private lemma expurgated_size_props {A n : ℕ} (hA : 0 < A) (hn : 2 ≤ n) :
    0 < A - A / n ^ 2 ∧
      (A : ℝ) * (1 - 1 / (n : ℝ) ^ 2) ≤ ((A - A / n ^ 2 : ℕ) : ℝ) ∧
      ((A - A / n ^ 2 : ℕ) : ℝ) ≤ (A : ℝ) ∧
      (3 / 4 : ℝ) * (A : ℝ) ≤ ((A - A / n ^ 2 : ℕ) : ℝ) := by
  have hn_sq_ge4 : 4 ≤ n ^ 2 := by nlinarith
  have hn_sq_real_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hdiv_mul : (A / n ^ 2) * n ^ 2 ≤ A := Nat.div_mul_le_self A (n ^ 2)
  have hdiv_lt : A / n ^ 2 < A := by
    rcases Nat.eq_zero_or_pos (A / n ^ 2) with h0 | hpos
    · omega
    · have := le_trans (Nat.mul_le_mul_left _ hn_sq_ge4) hdiv_mul; omega
  have hdiv_real : ((A / n ^ 2 : ℕ) : ℝ) ≤ (A : ℝ) / (n : ℝ) ^ 2 :=
    (le_div_iff₀ hn_sq_real_pos).mpr (by exact_mod_cast hdiv_mul)
  have hlo1 : (A : ℝ) * (1 - 1 / (n : ℝ) ^ 2) ≤ ((A - A / n ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hdiv_lt.le]
    linarith [show (A : ℝ) * (1 - 1 / (n : ℝ) ^ 2) = (A : ℝ) - (A : ℝ) / (n : ℝ) ^ 2 by ring]
  have h14 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 4 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hn_sq_ge4)
  exact ⟨Nat.sub_pos_of_lt hdiv_lt, hlo1, by exact_mod_cast Nat.sub_le A (A / n ^ 2),
    by nlinarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]⟩

private lemma exists_both_le_of_sum_pmf_le {α : Type*} [Fintype α] (Ω : PMF α)
    (f g : α → ℝ) (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ g a)
    {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hf : ∑ a : α, (Ω a).toReal * f a ≤ B₁) (hg : ∑ a : α, (Ω a).toReal * g a ≤ B₂) :
    ∃ a : α, f a ≤ 4 * B₁ ∧ g a ≤ 4 * B₂ := by
  by_contra hno
  push Not at hno
  have hpt : ∀ a : α,
      (Ω a).toReal ≤ (Ω a).toReal * (f a / (4 * B₁)) + (Ω a).toReal * (g a / (4 * B₂)) :=
    fun a ↦ by
      have h1 : 1 ≤ f a / (4 * B₁) + g a / (4 * B₂) := by
        by_cases hfa : f a ≤ 4 * B₁
        · linarith [(one_le_div (by positivity)).mpr (hno a hfa).le,
            div_nonneg (hf_nn a) (show 0 ≤ 4 * B₁ by positivity)]
        · linarith [(one_le_div (by positivity)).mpr (not_le.mp hfa).le,
            div_nonneg (hg_nn a) (show 0 ≤ 4 * B₂ by positivity)]
      calc (Ω a).toReal = (Ω a).toReal * 1 := (mul_one _).symm
        _ ≤ (Ω a).toReal * (f a / (4 * B₁) + g a / (4 * B₂)) :=
          mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
        _ = (Ω a).toReal * (f a / (4 * B₁)) + (Ω a).toReal * (g a / (4 * B₂)) := mul_add _ _ _
  have hsum : (1 : ℝ) ≤
      (∑ a : α, (Ω a).toReal * f a) / (4 * B₁) + (∑ a : α, (Ω a).toReal * g a) / (4 * B₂) := by
    calc (1 : ℝ) = ∑ a : α, (Ω a).toReal := Ω.sum_toReal_eq_one.symm
      _ ≤ ∑ a : α, ((Ω a).toReal * (f a / (4 * B₁)) + (Ω a).toReal * (g a / (4 * B₂))) :=
          Finset.sum_le_sum fun a _ ↦ hpt a
      _ = (∑ a : α, (Ω a).toReal * f a) / (4 * B₁) + (∑ a : α, (Ω a).toReal * g a) / (4 * B₂) := by
          rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]; simp_rw [mul_div_assoc]
  have hle1 : (∑ a : α, (Ω a).toReal * f a) / (4 * B₁) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hle2 : (∑ a : α, (Ω a).toReal * g a) / (4 * B₂) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

private lemma exists_embedding_of_sum_le {α : Type*} [Fintype α]
    (f : α → ℝ) (hf_nn : ∀ a, 0 ≤ f a) {B : ℝ} (hB : 0 < B)
    {N K : ℕ} (hN : 0 < N) (hK : K ≤ Fintype.card α - Fintype.card α / N)
    (hsum : ∑ a : α, f a ≤ (Fintype.card α : ℝ) * B) :
    ∃ ι : Fin K ↪ α, ∀ i : Fin K, f (ι i) ≤ (N : ℝ) * B := by
  classical
  let Bad : Finset α := Finset.univ.filter fun a ↦ (N : ℝ) * B < f a
  let Good : Finset α := Badᶜ
  have hBad_le : Bad.card ≤ Fintype.card α / N := by
    rcases Bad.eq_empty_or_nonempty with h0 | hne
    · simp [h0]
    · have hlt : (Bad.card : ℝ) * ((N : ℝ) * B) < ∑ a ∈ Bad, f a := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_lt_sum_of_nonempty hne fun a ha ↦ (Finset.mem_filter.mp ha).2
      have hsub_sum : ∑ a ∈ Bad, f a ≤ ∑ a : α, f a := Finset.sum_le_univ_sum_of_nonneg hf_nn
      have hmul : (Bad.card : ℝ) * (N : ℝ) < (Fintype.card α : ℝ) :=
        (mul_lt_mul_iff_left₀ hB).mp (by linarith)
      exact (Nat.le_div_iff_mul_le hN).mpr (by exact_mod_cast hmul.le)
  have hcard_add : Bad.card + Good.card = Fintype.card α := Finset.card_add_card_compl Bad
  have hK_le : K ≤ Good.card := by omega
  let e : Fin Good.card ≃ {a : α // a ∈ Good} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Good)).symm
  let ι : Fin K ↪ α :=
    ((Fin.castLEEmb hK_le).trans e.toEmbedding).trans (Function.Embedding.subtype _)
  refine ⟨ι, fun i ↦ ?_⟩
  have hnmem : ι i ∉ Bad := Finset.mem_compl.mp (e (Fin.castLEEmb hK_le i)).2
  exact not_lt.mp fun hlt ↦ hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)

private lemma sum_prodPMF_pair_ne_aux {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : PMF α) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (G : α → α → ℝ) :
    ∑ f : ι → α, (prodPMF (fun _ : ι ↦ q) f).toReal * G (f i₁) (f i₂) =
      ∑ a₁ : α, (q a₁).toReal * ∑ a₂ : α, (q a₂).toReal * G a₁ a₂ := by
  classical
  have hexp : ∀ f : ι → α, G (f i₁) (f i₂) =
      ∑ a₁ : α, ∑ a₂ : α, (if f i₁ = a₁ then (1 : ℝ) else 0) *
        (if f i₂ = a₂ then G a₁ a₂ else 0) := fun f ↦ by
    rw [Finset.sum_eq_single (f i₁)]
    · rw [Finset.sum_eq_single (f i₂)]
      · simp
      · intro a₂ _ ha₂; simp [ha₂.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a₁ _ ha₁; simp [ha₁.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [sum_prodPMF_mul_eval_ne_aux (fun _ : ι ↦ q) hne
    (fun x ↦ if x = a₁ then (1 : ℝ) else 0) (fun y ↦ if y = a₂ then G a₁ a₂ else 0)]
  have hs1 : (∑ x : α, (q x).toReal * if x = a₁ then (1 : ℝ) else 0) = (q a₁).toReal := by
    rw [Finset.sum_eq_single a₁] <;>
      [simp; (intro x _ hx; simp [hx]); (intro h; exact absurd (Finset.mem_univ _) h)]
  have hs2 : (∑ y : α, (q y).toReal * if y = a₂ then G a₁ a₂ else 0) =
      (q a₂).toReal * G a₁ a₂ := by
    rw [Finset.sum_eq_single a₂] <;>
      [simp; (intro y _ hy; simp [hy]); (intro h; exact absurd (Finset.mem_univ _) h)]
  rw [hs1, hs2]

private lemma tvPMF_subcode_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {M M' K K' n : ℕ}
    (code' : CovertCode Y Z M' K' n) (hM : 0 < M) (hK : 0 < K)
    (ιK : Fin K ↪ Fin K') (ιM : Fin K → (Fin M ↪ Fin M'))
    (dec : (Fin n → Y) → Fin K → Fin M) :
    let code : CovertCode Y Z M K n :=
      ⟨hM, hK, code'.n_pos, fun s w ↦ code'.encoder (ιK s) (ιM s w), dec⟩
    tvPMF (code.inducedWardenDist C) (code'.inducedWardenDist C) ≤
      1 - ((K : ℝ) * (M : ℝ)) / ((K' : ℝ) * (M' : ℝ)) := by
  classical
  intro code
  let φ : Fin K × Fin M ↪ Fin K' × Fin M' :=
    ⟨fun p ↦ (ιK p.1, ιM p.1 p.2), fun ⟨s₁, w₁⟩ ⟨s₂, w₂⟩ h ↦ by
      have hs : s₁ = s₂ := ιK.injective (congrArg Prod.fst h)
      subst hs
      exact Prod.ext rfl ((ιM s₁).injective (congrArg Prod.snd h))⟩
  let A : Finset (Fin K' × Fin M') := Finset.univ.map φ
  have hA_card : A.card = K * M := by simp [A]
  have hKM_le : K * M ≤ K' * M' := by simpa [hA_card] using Finset.card_le_univ A
  let S : ℝ := (K : ℝ) * (M : ℝ)
  let N : ℝ := (K' : ℝ) * (M' : ℝ)
  have hS_pos : 0 < S := mul_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hM)
  have hN_pos : 0 < N := mul_pos (Nat.cast_pos.mpr code'.K_pos) (Nat.cast_pos.mpr code'.M_pos)
  have hSN_le : S ≤ N := by dsimp only [S, N]; exact_mod_cast hKM_le
  have hinv_diff_nn : 0 ≤ 1 / S - 1 / N := sub_nonneg.mpr (one_div_le_one_div_of_le hS_pos hSN_le)
  let F : Fin K' × Fin M' → (Fin n → Z) → ℝ := fun p z ↦
    (channelProdPMF C.wardenChannel (code'.encoder p.1 p.2) z).toReal
  have hsub_apply : ∀ z : Fin n → Z,
      (code.inducedWardenDist C z).toReal = (1 / S) * ∑ p ∈ A, F p z := fun z ↦ by
    rw [CovertCode.toReal_inducedWardenDist_apply]; dsimp only [code, S, A]; congr 1
    rw [Finset.sum_map]; exact (Fintype.sum_prod_type fun p : Fin K × Fin M ↦ F (φ p) z).symm
  have hfull_apply : ∀ z : Fin n → Z,
      (code'.inducedWardenDist C z).toReal =
        (1 / N) * ∑ p ∈ A, F p z + (1 / N) * ∑ p ∈ Aᶜ, F p z := fun z ↦ by
    rw [CovertCode.toReal_inducedWardenDist_apply]
    change (1 / N) * ∑ s : Fin K', ∑ w : Fin M', F (s, w) z = _
    rw [(Fintype.sum_prod_type fun p : Fin K' × Fin M' ↦ F p z).symm, ← mul_add,
      Finset.sum_add_sum_compl A]
  have hpt : ∀ z : Fin n → Z,
      |(code.inducedWardenDist C z).toReal - (code'.inducedWardenDist C z).toReal| ≤
        (1 / S - 1 / N) * (∑ p ∈ A, F p z) + (1 / N) * ∑ p ∈ Aᶜ, F p z := fun z ↦ by
    rw [hsub_apply z, hfull_apply z,
      show (1 / S) * (∑ p ∈ A, F p z) - ((1 / N) * (∑ p ∈ A, F p z) + (1 / N) * ∑ p ∈ Aᶜ, F p z) =
        (1 / S - 1 / N) * (∑ p ∈ A, F p z) - (1 / N) * ∑ p ∈ Aᶜ, F p z by ring]
    have ha_nn := mul_nonneg hinv_diff_nn (Finset.sum_nonneg fun p (_ : p ∈ A) ↦
      (ENNReal.toReal_nonneg : 0 ≤ F p z))
    have hb_nn := mul_nonneg (one_div_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun p (_ : p ∈ Aᶜ) ↦ (ENNReal.toReal_nonneg : 0 ≤ F p z))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hF_sum1 : ∀ p : Fin K' × Fin M', ∑ z : Fin n → Z, F p z = 1 := fun p ↦
    (channelProdPMF C.wardenChannel (code'.encoder p.1 p.2)).sum_toReal_eq_one
  have hsum_A : ∑ z : Fin n → Z, ∑ p ∈ A, F p z = S := by
    rw [Finset.sum_comm]; simp_rw [hF_sum1, Finset.sum_const, hA_card, nsmul_eq_mul, mul_one]
    simp [S]
  have hcard_compl : (Aᶜ.card : ℝ) = N - S := by
    have hadd_real : (A.card : ℝ) + (Aᶜ.card : ℝ) = N := by
      dsimp only [N]; exact_mod_cast (show A.card + Aᶜ.card = K' * M' by simp)
    have hA_real : (A.card : ℝ) = S := by dsimp only [S]; exact_mod_cast hA_card
    linarith
  have hsum_Ac : ∑ z : Fin n → Z, ∑ p ∈ Aᶜ, F p z = N - S := by
    rw [Finset.sum_comm]; simp_rw [hF_sum1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_compl]
  rw [tvPMF_def]
  calc (1 / 2 : ℝ) * ∑ z : Fin n → Z,
          |(code.inducedWardenDist C z).toReal - (code'.inducedWardenDist C z).toReal|
      ≤ (1 / 2 : ℝ) * ∑ z : Fin n → Z,
          ((1 / S - 1 / N) * (∑ p ∈ A, F p z) + (1 / N) * ∑ p ∈ Aᶜ, F p z) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hpt z) (by norm_num)
    _ = (1 / 2 : ℝ) * ((1 / S - 1 / N) * (∑ z, ∑ p ∈ A, F p z) +
          (1 / N) * ∑ z, ∑ p ∈ Aᶜ, F p z) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1 - S / N := by rw [hsum_A, hsum_Ac]; field_simp [hS_pos.ne', hN_pos.ne']; ring

private lemma exists_ppm_covertCodeV_of_params {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {n m l M' K' : ℕ}
    (hn2 : 2 ≤ n) (hm : 0 < m) (hl : 0 < l) (hml : m * l ≤ n)
    (hM' : 0 < M') (hK' : 0 < K') {γ τ ε δ : ℝ}
    (hrel_sum : ∀ pos : Fin l → Fin m,
      (∑ y : Fin n → Y,
        if mainInfoDensity C (ppmCodeword n m l hml pos) y ≤ γ
        then (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) y).toReal else 0) +
        4 * (n : ℝ) ^ 4 * (M' : ℝ) *
          Real.exp (-γ + (l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ)) ≤ ε)
    (hres_sum :
      2 / (n : ℝ) ^ 2 +
        4 * ((∑ p : (Fin l → Fin m) × (Fin n → Z),
          if τ ≤ wardenPPMLLR C n m l hm hml p.1 p.2
          then (ppmWardenJointPMF C n m l hm hml p).toReal else 0) +
          (1 / 2 : ℝ) * Real.sqrt (Real.exp τ / ((M' : ℝ) * (K' : ℝ)))) ≤
        1 / Real.sqrt (n : ℝ))
    (htv : tvPMF (ppmWardenDist C n m l hm hml) (constProdPMF C.Q₀ n) ≤
      δ - 1 / Real.sqrt (n : ℝ)) :
    let M := M' - M' / n ^ 2
    let K := K' - K' / n ^ 2
    0 < M ∧ 0 < K ∧
      ∃ code : CovertCode Y Z M K n,
        (∀ s w, ∃ pos : Fin l → Fin m, code.encoder s w = ppmCodeword n m l hml pos) ∧
        IsCovertCodeV C code ε δ := by
  classical
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  intro M K
  have hn_pos : 0 < n := by omega
  obtain ⟨hM_pos, hM_lo, _, _⟩ := expurgated_size_props hM' hn2
  obtain ⟨hK_pos, hK_lo, _, _⟩ := expurgated_size_props hK' hn2
  refine ⟨hM_pos, hK_pos, ?_⟩
  let qPos : PMF (Fin l → Fin m) := constProdPMF (uniformFinPMF m hm) l
  let Ω : PMF (Fin K' × Fin M' → Fin l → Fin m) := prodPMF (fun _ : Fin K' × Fin M' ↦ qPos)
  let Bpair : (Fin l → Fin m) → (Fin l → Fin m) → ℝ := fun pos₁ pos₂ ↦
    (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₁)).toMeasure.real
      {y | Real.exp γ * (constProdPMF C.P₀ n y).toReal <
        (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos₂) y).toReal}
  have hBpair_nn : ∀ pos₁ pos₂, 0 ≤ Bpair pos₁ pos₂ := fun _ _ ↦ measureReal_nonneg
  let Conf' : (Fin K' × Fin M' → Fin l → Fin m) → Fin K' → Fin M' → ℝ := fun cb s w ↦
    ∑ w' ∈ Finset.univ.erase w, Bpair (cb (s, w)) (cb (s, w'))
  have hConf'_nn : ∀ cb s w, 0 ≤ Conf' cb s w := fun cb s w ↦
    Finset.sum_nonneg fun _ _ ↦ hBpair_nn _ _
  let avgConf : (Fin K' × Fin M' → Fin l → Fin m) → ℝ := fun cb ↦
    (1 / ((K' : ℝ) * (M' : ℝ))) * ∑ s : Fin K', ∑ w : Fin M', Conf' cb s w
  have havgConf_nn : ∀ cb, 0 ≤ avgConf cb := fun cb ↦
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun w _ ↦ hConf'_nn cb s w)
  let Epair : ℝ := Real.exp (-γ + (l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ))
  let B₁ : ℝ := (M' : ℝ) * Epair
  have hB₁_pos : 0 < B₁ := mul_pos (Nat.cast_pos.mpr hM') (Real.exp_pos _)
  have hConf_exp_sw : ∀ (s : Fin K') (w : Fin M'),
      ∑ cb : Fin K' × Fin M' → Fin l → Fin m, (Ω cb).toReal * Conf' cb s w ≤ B₁ := fun s w ↦ by
    dsimp only [Conf']; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm : ∀ w' ∈ Finset.univ.erase w,
        ∑ cb, (Ω cb).toReal * Bpair (cb (s, w)) (cb (s, w')) ≤ Epair := fun w' hw' ↦ by
      have hne : (s, w) ≠ (s, w') := fun h ↦
        (Finset.ne_of_mem_erase hw') (congrArg Prod.snd h).symm
      rw [sum_prodPMF_pair_ne_aux qPos hne Bpair]
      calc ∑ pos₁, (qPos pos₁).toReal * ∑ pos₂, (qPos pos₂).toReal * Bpair pos₁ pos₂
          ≤ ∑ pos₁, (qPos pos₁).toReal * Epair :=
            Finset.sum_le_sum fun pos₁ _ ↦ mul_le_mul_of_nonneg_left
              (random_ppm_pairwise_confusion_le C n m l hm hl hml pos₁ γ) ENNReal.toReal_nonneg
        _ = Epair := by rw [← Finset.sum_mul, qPos.sum_toReal_eq_one, one_mul]
    calc ∑ w' ∈ Finset.univ.erase w, ∑ cb, (Ω cb).toReal * Bpair (cb (s, w)) (cb (s, w'))
        ≤ ∑ _w' ∈ Finset.univ.erase w, Epair := Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase w).card : ℝ) * Epair := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M' : ℝ) * Epair := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact_mod_cast (Finset.card_erase_le
            (s := (Finset.univ : Finset (Fin M'))) (a := w)).trans (by simp)
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr hK'
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'
  have havgConf_exp : ∑ cb, (Ω cb).toReal * avgConf cb ≤ B₁ := by
    dsimp only [avgConf]
    simp_rw [← mul_assoc, mul_comm _ (1 / ((K' : ℝ) * (M' : ℝ))), mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hs : ∀ s : Fin K',
        ∑ cb, ∑ w : Fin M', (1 / ((K' : ℝ) * (M' : ℝ))) * ((Ω cb).toReal * Conf' cb s w) ≤
          (1 / (K' : ℝ)) * B₁ := fun s ↦ by
      rw [Finset.sum_comm]
      calc ∑ w : Fin M', ∑ cb, (1 / ((K' : ℝ) * (M' : ℝ))) * ((Ω cb).toReal * Conf' cb s w)
          ≤ ∑ _w : Fin M', (1 / ((K' : ℝ) * (M' : ℝ))) * B₁ := Finset.sum_le_sum fun w _ ↦ by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hConf_exp_sw s w) (by positivity)
        _ = (1 / (K' : ℝ)) * B₁ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field_simp [hK'_pos.ne', hM'_pos.ne']
    calc ∑ s : Fin K', ∑ cb, ∑ w : Fin M',
            (1 / ((K' : ℝ) * (M' : ℝ))) * ((Ω cb).toReal * Conf' cb s w)
        ≤ ∑ _s : Fin K', (1 / (K' : ℝ)) * B₁ := Finset.sum_le_sum fun s _ ↦ hs s
      _ = B₁ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hK'_pos.ne']
  let dec' : (Fin K' × Fin M' → Fin l → Fin m) → (Fin n → Y) → Fin K' → Fin M' :=
    fun cb ↦ thresholdDecoder C hM' (fun s w ↦ ppmCodeword n m l hml (cb (s, w))) γ
  let tvFn : (Fin K' × Fin M' → Fin l → Fin m) → ℝ := fun cb ↦
    tvPMF (CovertCode.inducedWardenDist C
        ⟨hM', hK', hn_pos, fun s w ↦ ppmCodeword n m l hml (cb (s, w)), dec' cb⟩)
      (ppmWardenDist C n m l hm hml)
  let B₂ : ℝ :=
    (∑ p : (Fin l → Fin m) × (Fin n → Z),
      if τ ≤ wardenPPMLLR C n m l hm hml p.1 p.2
      then (ppmWardenJointPMF C n m l hm hml p).toReal else 0) +
    (1 / 2 : ℝ) * Real.sqrt (Real.exp τ / ((M' : ℝ) * (K' : ℝ)))
  have hB₂_pos : 0 < B₂ := by
    have htail_nn : 0 ≤ ∑ p : (Fin l → Fin m) × (Fin n → Z),
        if τ ≤ wardenPPMLLR C n m l hm hml p.1 p.2
        then (ppmWardenJointPMF C n m l hm hml p).toReal else 0 :=
      Finset.sum_nonneg fun p _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hsq_pos : 0 < (1 / 2 : ℝ) * Real.sqrt (Real.exp τ / ((M' : ℝ) * (K' : ℝ))) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (Real.exp_pos τ) (mul_pos hM'_pos hK'_pos)))
    dsimp only [B₂]; linarith
  obtain ⟨cb, hcb_conf, hcb_tv⟩ := exists_both_le_of_sum_pmf_le Ω avgConf tvFn havgConf_nn
    (fun _ ↦ tvPMF_nonneg _ _) hB₁_pos hB₂_pos havgConf_exp
    (ppmRandomCoding_resolvability_le C hM' hK' hn_pos hm hl hml dec' τ)
  let keyAvg : Fin K' → ℝ := fun s ↦ (1 / (M' : ℝ)) * ∑ w : Fin M', Conf' cb s w
  have hkeyAvg_nn : ∀ s, 0 ≤ keyAvg s := fun s ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ ↦ hConf'_nn cb s w)
  have hkeyAvg_sum : ∑ s : Fin K', keyAvg s ≤ (Fintype.card (Fin K') : ℝ) * (4 * B₁) := by
    rw [Fintype.card_fin]
    have hrew : ∑ s : Fin K', keyAvg s = (K' : ℝ) * avgConf cb := by
      dsimp only [keyAvg, avgConf]; rw [← Finset.mul_sum]; field_simp [hK'_pos.ne', hM'_pos.ne']
    rw [hrew]; exact mul_le_mul_of_nonneg_left hcb_conf hK'_pos.le
  have hn2_pos : 0 < n ^ 2 := by positivity
  obtain ⟨ιK, hιK⟩ := exists_embedding_of_sum_le (K := K) keyAvg hkeyAvg_nn (by positivity)
    hn2_pos (by simp; rfl) hkeyAvg_sum
  have hmsg_emb : ∀ s : Fin K, ∃ ιM : Fin M ↪ Fin M', ∀ w : Fin M,
      Conf' cb (ιK s) (ιM w) ≤ 4 * (n : ℝ) ^ 4 * B₁ := fun s ↦ by
    have hsum_s : ∑ w : Fin M', Conf' cb (ιK s) w ≤
        (Fintype.card (Fin M') : ℝ) * (((n ^ 2 : ℕ) : ℝ) * (4 * B₁)) := by
      rw [Fintype.card_fin]
      have hmul := mul_le_mul_of_nonneg_left (hιK s) hM'_pos.le
      have hlhs : (M' : ℝ) * keyAvg (ιK s) = ∑ w : Fin M', Conf' cb (ιK s) w := by
        dsimp only [keyAvg]; field_simp [hM'_pos.ne']
      rwa [hlhs] at hmul
    obtain ⟨ιM, hιM⟩ := exists_embedding_of_sum_le (K := M) (fun w ↦ Conf' cb (ιK s) w)
      (fun w ↦ hConf'_nn cb (ιK s) w) (by positivity) hn2_pos (by simp; rfl) hsum_s
    refine ⟨ιM, fun w ↦ ?_⟩
    have hw := hιM w; push_cast at hw
    linarith [show ((n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (4 * B₁)) = 4 * (n : ℝ) ^ 4 * B₁ by ring]
  let ιM : Fin K → (Fin M ↪ Fin M') := fun s ↦ Classical.choose (hmsg_emb s)
  have hιM_spec : ∀ (s : Fin K) (w : Fin M), Conf' cb (ιK s) (ιM s w) ≤ 4 * (n : ℝ) ^ 4 * B₁ :=
    fun s ↦ Classical.choose_spec (hmsg_emb s)
  let enc : Fin K → Fin M → (Fin n → Bool) :=
    fun s w ↦ ppmCodeword n m l hml (cb (ιK s, ιM s w))
  let code : CovertCode Y Z M K n :=
    ⟨hM_pos, hK_pos, hn_pos, enc, thresholdDecoder C hM_pos enc γ⟩
  let code' : CovertCode Y Z M' K' n :=
    ⟨hM', hK', hn_pos, fun s w ↦ ppmCodeword n m l hml (cb (s, w)), dec' cb⟩
  refine ⟨code, fun s w ↦ ⟨cb (ιK s, ιM s w), rfl⟩, ?_⟩
  rw [isCovertCodeV_iff, isReliable_iff, code.maxErrProb_le_iff C]
  refine ⟨fun s w ↦ ?_, ?_⟩
  · have herr := errProb_thresholdDecoder_le C code γ rfl s w
    have hmiss_eq :
        (channelProdPMF C.mainChannel (code.encoder s w)).toMeasure.real
          {y | mainInfoDensity C (code.encoder s w) y ≤ γ} =
        ∑ y : Fin n → Y,
          if mainInfoDensity C (ppmCodeword n m l hml (cb (ιK s, ιM s w))) y ≤ γ
          then (channelProdPMF C.mainChannel
            (ppmCodeword n m l hml (cb (ιK s, ιM s w))) y).toReal
          else 0 := measureReal_setOf_eq_sum _ _
    have hsub_conf :
        (∑ w' ∈ Finset.univ.erase w,
          (channelProdPMF C.mainChannel (code.encoder s w)).toMeasure.real
            {y | Real.exp γ * (constProdPMF C.P₀ n y).toReal <
              (channelProdPMF C.mainChannel (code.encoder s w') y).toReal}) ≤
          Conf' cb (ιK s) (ιM s w) := by
      have hmap_sub : (Finset.univ.erase w).map (ιM s) ⊆ Finset.univ.erase (ιM s w) := by
        intro u hu; rcases Finset.mem_map.mp hu with ⟨w', hw', rfl⟩
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.ne_of_mem_erase hw') ((ιM s).injective h), Finset.mem_univ _⟩
      have hrew : (∑ w' ∈ Finset.univ.erase w,
          (channelProdPMF C.mainChannel (code.encoder s w)).toMeasure.real
            {y | Real.exp γ * (constProdPMF C.P₀ n y).toReal <
              (channelProdPMF C.mainChannel (code.encoder s w') y).toReal}) =
          ∑ u ∈ (Finset.univ.erase w).map (ιM s), Bpair (cb (ιK s, ιM s w)) (cb (ιK s, u)) := by
        rw [Finset.sum_map]
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun u _ _ ↦ hBpair_nn _ _
    have h1 := hrel_sum (cb (ιK s, ιM s w))
    have h2 := hιM_spec s w
    dsimp only [B₁, Epair] at h2
    linarith [herr, hmiss_eq, hsub_conf, h1, h2]
  · have htv_sub : tvPMF (code.inducedWardenDist C) (code'.inducedWardenDist C) ≤
        2 / (n : ℝ) ^ 2 := by
      have h1 := tvPMF_subcode_le C code' hM_pos hK_pos ιK ιM (thresholdDecoder C hM_pos enc γ)
      have h1m_nn : 0 ≤ 1 - 1 / (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
        exact sub_nonneg.mpr (div_le_one_of_le₀ this (by positivity))
      have hprod_lo := mul_le_mul hK_lo hM_lo (mul_nonneg hM'_pos.le h1m_nn) (Nat.cast_nonneg K)
      have hdiv_lo : (1 - 1 / (n : ℝ) ^ 2) ^ 2 ≤
          ((K : ℝ) * (M : ℝ)) / ((K' : ℝ) * (M' : ℝ)) :=
        (le_div_iff₀ (mul_pos hK'_pos hM'_pos)).mpr (by
          linarith [show ((K' : ℝ) * (1 - 1 / (n : ℝ) ^ 2)) * ((M' : ℝ) * (1 - 1 / (n : ℝ) ^ 2)) =
            (1 - 1 / (n : ℝ) ^ 2) ^ 2 * ((K' : ℝ) * (M' : ℝ)) by ring])
      have hsq_ge : 1 - 2 / (n : ℝ) ^ 2 ≤ (1 - 1 / (n : ℝ) ^ 2) ^ 2 := by
        linarith [sq_nonneg (1 / (n : ℝ) ^ 2),
          show (1 - 1 / (n : ℝ) ^ 2) ^ 2 - (1 - 2 / (n : ℝ) ^ 2) = (1 / (n : ℝ) ^ 2) ^ 2 by ring]
      linarith [h1, hsq_ge.trans hdiv_lo]
    have htri1 := tvPMF_triangle (code.inducedWardenDist C) (code'.inducedWardenDist C)
      (constProdPMF C.Q₀ n)
    have htri2 := tvPMF_triangle (code'.inducedWardenDist C) (ppmWardenDist C n m l hm hml)
      (constProdPMF C.Q₀ n)
    have hcb_tv' : tvPMF (code'.inducedWardenDist C) (ppmWardenDist C n m l hm hml) ≤ 4 * B₂ :=
      hcb_tv
    dsimp only [B₂] at hcb_tv'
    linarith [htri1, htri2, htv_sub, hcb_tv', hres_sum, htv]

end SubcodeExpurgation

/-! ### 3. Conditioned PPM achievability (Proposition 6) and keyless specialization (Remark 2) -/

section Proposition6

private lemma log_le_sixteen_rpow_sixteenth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hpow : (x ^ (1 / 16 : ℝ)) ^ (16 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hlog : Real.log x = 16 * Real.log (x ^ (1 / 16 : ℝ)) := by
    conv_lhs => rw [← hpow, Real.log_pow]
    push_cast; rfl
  rw [hlog]; exact mul_le_mul_of_nonneg_left
    (by linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 16 : ℝ))])
    (by norm_num)

private lemma exp_neg_le_eight_pow_div {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ (8 : ℝ) ^ 8 / u ^ 8 := by
  have h8 : (u / 8) ^ 8 ≤ Real.exp u := by
    calc (u / 8) ^ 8 ≤ (Real.exp (u / 8)) ^ 8 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u / 8)]) 8
      _ = Real.exp ((8 : ℕ) * (u / 8)) := (Real.exp_nat_mul (u / 8) 8).symm
      _ = Real.exp u := by push_cast; ring_nf
  rw [Real.exp_neg]
  exact (inv_anti₀ (by positivity) h8).trans_eq (by field_simp [hu.ne'])

private lemma ppm_block_geometry {n m l : ℕ} {c_l0 c_l1 : ℝ}
    (hcl0 : 0 < c_l0) (hcl01 : c_l0 ≤ c_l1) (hm : 0 < m) (hml : m * l ≤ n)
    (hr : n - m * l < l) (hl_lo : c_l0 * Real.sqrt (n : ℝ) ≤ (l : ℝ))
    (hl_hi : (l : ℝ) ≤ c_l1 * Real.sqrt (n : ℝ))
    (hn_ge : max 4 (16 * c_l1 ^ 2) ≤ (n : ℝ)) :
    0 < l ∧ 2 ≤ m ∧ m ≤ n ∧ (l : ℝ) / (m : ℝ) ≤ 2 * c_l1 ^ 2 := by
  have hcl1 : 0 < c_l1 := hcl0.trans_le hcl01
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hn_ge)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hl_pos : 0 < l := Nat.cast_pos.mp ((mul_pos hcl0 hsqn_pos).trans_le hl_lo)
  have hn_lt : n < (m + 1) * l := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hn_lt_real : (n : ℝ) < ((m : ℝ) + 1) * (c_l1 * Real.sqrt (n : ℝ)) :=
    (show (n : ℝ) < ((m : ℝ) + 1) * (l : ℝ) by exact_mod_cast hn_lt).trans_le
      (mul_le_mul_of_nonneg_left hl_hi (by positivity))
  have hdiv_lt : Real.sqrt (n : ℝ) / c_l1 < (m : ℝ) + 1 := by
    have hmul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) <
        ((m : ℝ) + 1) * (c_l1 * Real.sqrt (n : ℝ)) := by rwa [Real.mul_self_sqrt hn_pos.le]
    exact (div_lt_iff₀ hcl1).mpr (lt_of_mul_lt_mul_right (by linarith) hsqn_pos.le)
  have hsqn_ge : 4 * c_l1 ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith [(le_max_right _ _).trans hn_ge,
      show (4 * c_l1) ^ 2 = 16 * c_l1 ^ 2 by ring])
  have hquot_ge4 : 4 ≤ Real.sqrt (n : ℝ) / c_l1 := (le_div_iff₀ hcl1).mpr hsqn_ge
  have hm2 : 2 ≤ m := (Nat.cast_lt.mp (by linarith : (2 : ℝ) < (m : ℝ))).le
  have hm_le_n : m ≤ n := (Nat.mul_le_mul_left m hl_pos).trans' (by simp) |>.trans hml
  have hm_lo : Real.sqrt (n : ℝ) / (2 * c_l1) ≤ (m : ℝ) := by
    linarith [show Real.sqrt (n : ℝ) / c_l1 - Real.sqrt (n : ℝ) / (2 * c_l1) =
      (Real.sqrt (n : ℝ) / c_l1) / 2 by ring]
  refine ⟨hl_pos, hm2, hm_le_n, ?_⟩
  calc (l : ℝ) / (m : ℝ)
      ≤ (c_l1 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) / (2 * c_l1)) :=
        div_le_div₀ (by positivity) hl_hi (by positivity) hm_lo
    _ = 2 * c_l1 ^ 2 := by field_simp [hcl1.ne', hsqn_pos.ne']

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left hx, max_eq_left hy]

private lemma max_mul_zero_eq {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    max (a * x) 0 = a * max x 0 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha hx)]
  · rw [max_eq_left hx, max_eq_left (mul_nonneg ha hx)]

private lemma log_ceil_exp_approx (A : ℝ) :
    let K' : ℕ := max 1 (Nat.ceil (Real.exp A))
    0 < K' ∧ Real.exp A ≤ (K' : ℝ) ∧ |Real.log (K' : ℝ) - max A 0| ≤ Real.log 2 ∧
      (A ≤ 0 → K' = 1) := by
  intro K'
  have hpos : 0 < K' := lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)
  have hexp_le : Real.exp A ≤ (K' : ℝ) :=
    (Nat.le_ceil (Real.exp A)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (Real.exp A)))
  have hK1 : A ≤ 0 → K' = 1 := fun hA ↦
    max_eq_left (Nat.ceil_le.mpr (by exact_mod_cast Real.exp_le_one_iff.mpr hA))
  refine ⟨hpos, hexp_le, ?_, hK1⟩
  rcases le_or_gt A 0 with hA | hA
  · rw [hK1 hA, Nat.cast_one, Real.log_one, max_eq_right hA, sub_zero, abs_zero]
    exact Real.log_nonneg (by norm_num)
  · rw [max_eq_left hA.le]
    have hK'_eq : K' = Nat.ceil (Real.exp A) :=
      max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos A)).ne')
    have hhi : (K' : ℝ) ≤ 2 * Real.exp A := by
      rw [hK'_eq]; linarith [Nat.ceil_lt_add_one (Real.exp_pos A).le, Real.one_lt_exp_iff.mpr hA]
    have hlog_lo : A ≤ Real.log (K' : ℝ) := by
      rw [← Real.log_exp A]; exact Real.log_le_log (Real.exp_pos A) hexp_le
    have hlog_hi : Real.log (K' : ℝ) ≤ A + Real.log 2 := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hpos) hhi
      rw [Real.log_mul (by norm_num) (Real.exp_pos A).ne', Real.log_exp] at h1; linarith
    exact abs_le.mpr ⟨by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)], by linarith⟩

private lemma ppm_em_ge_one {c_l0 c_l1 D_P V_P q_ε C_lip l x E_M : ℝ}
    (hcl0 : 0 < c_l0) (hcl01 : c_l0 ≤ c_l1) (hDP : 0 < D_P) (hVP : 0 < V_P) (hClip : 0 ≤ C_lip)
    (hx1 : 1 ≤ x) (hl_lo : c_l0 * Real.sqrt x ≤ l) (hl_hi : l ≤ c_l1 * Real.sqrt x)
    (hx_EM : ((Real.sqrt (c_l1 * V_P) * |q_ε| + 208 + C_lip + 1) / (c_l0 * D_P)) ^ 4 ≤ x)
    (hEM_lo : l * D_P - Real.sqrt (l * V_P) * q_ε - 13 * Real.log x - C_lip ≤ E_M) :
    1 ≤ E_M := by
  have hcl1 : 0 < c_l1 := hcl0.trans_le hcl01
  have hx_pos : 0 < x := by linarith
  let t : ℝ := x ^ (1 / 4 : ℝ)
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow hx1 (by norm_num)
  have ht_sq : t ^ 2 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_mul hx_pos.le]; norm_num
  have ht_pow4 : t ^ 4 = x := by rw [← Real.rpow_natCast t 4, ← Real.rpow_mul hx_pos.le]; norm_num
  have ht_ge_bound :
      (Real.sqrt (c_l1 * V_P) * |q_ε| + 208 + C_lip + 1) / (c_l0 * D_P) ≤ t := by
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    linarith [ht_pow4 ▸ this]
  have hmul_t : Real.sqrt (c_l1 * V_P) * |q_ε| + 208 + C_lip + 1 ≤ c_l0 * D_P * t := by
    linarith [(div_le_iff₀ (mul_pos hcl0 hDP)).mp ht_ge_bound]
  have h13log : 13 * Real.log x ≤ 208 * t := by
    linarith [log_le_sixteen_rpow_sixteenth hx1,
      Real.rpow_le_rpow_of_exponent_le hx1 (show (1 / 16 : ℝ) ≤ 1 / 4 by norm_num)]
  have hsql_le : Real.sqrt (l * V_P) ≤ Real.sqrt (c_l1 * V_P) * t := by
    have hl_le : l * V_P ≤ (c_l1 * V_P) * t ^ 2 := by
      rw [ht_sq]; linarith [mul_le_mul_of_nonneg_right hl_hi hVP.le]
    calc Real.sqrt (l * V_P) ≤ Real.sqrt ((c_l1 * V_P) * t ^ 2) := Real.sqrt_le_sqrt hl_le
      _ = Real.sqrt (c_l1 * V_P) * t := by
          rw [Real.sqrt_mul (mul_nonneg hcl1.le hVP.le), Real.sqrt_sq (by linarith)]
  have hsq_term : Real.sqrt (l * V_P) * q_ε ≤ Real.sqrt (c_l1 * V_P) * |q_ε| * t :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hsql_le (abs_nonneg _)).trans_eq (by ring))
  have hl_DP : c_l0 * D_P * t ^ 2 ≤ l * D_P := by
    rw [ht_sq]; linarith [mul_le_mul_of_nonneg_right hl_lo hDP.le]
  have hquad : (Real.sqrt (c_l1 * V_P) * |q_ε| + 208 + C_lip + 1) * t ≤ c_l0 * D_P * t ^ 2 :=
    (mul_le_mul_of_nonneg_right hmul_t (by linarith)).trans_eq (by ring)
  nlinarith

private lemma ppm_resolvability_tail_and_var_le {c_l1 c_G2 x l m_r M_r K_r D_Q : ℝ}
    (hcl1 : 0 < c_l1) (hc_G2 : 0 < c_G2) (hx1 : 1 ≤ x) (hm2 : 2 ≤ m_r) (hm_le : m_r ≤ x)
    (hl_pos : 0 < l) (hl_hi : l ≤ c_l1 * Real.sqrt x)
    (hMK : Real.exp (l * D_Q + x ^ (3 / 8 : ℝ)) ≤ M_r * K_r) :
    let c_exp_H := c_G2 / (1024 * c_l1)
    let C_res := 2 + 4 * ((8 : ℝ) ^ 8 / c_exp_H ^ 8 + (1 / 2 : ℝ) * ((8 : ℝ) ^ 8 * 4 ^ 8))
    let τ := l * D_Q + (1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)
    C_res ^ 2 ≤ x →
      2 / x ^ 2 + 4 * (Real.exp (-c_G2 * ((1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) ^ 2 /
          (l * (Real.log m_r) ^ 2)) + (1 / 2 : ℝ) * Real.sqrt (Real.exp τ / (M_r * K_r))) ≤
        1 / Real.sqrt x := by
  intro c_exp_H C_res τ hx_res
  have hx_pos : 0 < x := by linarith
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hc_exp_H_pos : 0 < c_exp_H := by positivity
  have hlogm_pos : 0 < Real.log m_r := Real.log_pos (by linarith)
  have hlogm_le : Real.log m_r ≤ 16 * x ^ (1 / 16 : ℝ) :=
    (Real.log_le_log (by linarith) hm_le).trans (log_le_sixteen_rpow_sixteenth hx1)
  have hden_le : l * (Real.log m_r) ^ 2 ≤ 256 * c_l1 * x ^ (5 / 8 : ℝ) := by
    have hsq_log : (Real.log m_r) ^ 2 ≤ 256 * x ^ (1 / 8 : ℝ) := by
      have := pow_le_pow_left₀ hlogm_pos.le hlogm_le 2
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul hx_pos.le] at this
      norm_num at this ⊢; exact this
    calc l * (Real.log m_r) ^ 2
        ≤ (c_l1 * Real.sqrt x) * (256 * x ^ (1 / 8 : ℝ)) :=
          mul_le_mul hl_hi hsq_log (by positivity) (by positivity)
      _ = 256 * c_l1 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
      _ = 256 * c_l1 * x ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
  let u_H : ℝ := c_exp_H * x ^ (1 / 8 : ℝ)
  have hu_H_pos : 0 < u_H := by positivity
  have htail_le : Real.exp (-c_G2 * ((1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) ^ 2 /
      (l * (Real.log m_r) ^ 2)) ≤ ((8 : ℝ) ^ 8 / c_exp_H ^ 8) / x := by
    have hnum_eq : c_G2 * ((1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) ^ 2 = (c_G2 / 4) * x ^ (3 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (3 / 8 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]
      norm_num; ring
    have hexp_arg : u_H ≤ c_G2 * ((1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) ^ 2 /
        (l * (Real.log m_r) ^ 2) := by
      rw [hnum_eq]
      calc u_H = (c_G2 / 4) * x ^ (3 / 4 : ℝ) / (256 * c_l1 * x ^ (5 / 8 : ℝ)) := by
            dsimp [u_H, c_exp_H]
            rw [show x ^ (3 / 4 : ℝ) = x ^ (1 / 8 : ℝ) * x ^ (5 / 8 : ℝ) by
              rw [← Real.rpow_add hx_pos]; norm_num]
            have hr_ne : x ^ (5 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
            field_simp [hcl1.ne', hr_ne]; ring
        _ ≤ (c_G2 / 4) * x ^ (3 / 4 : ℝ) / (l * (Real.log m_r) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have hexp_le : Real.exp (-c_G2 * ((1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) ^ 2 /
        (l * (Real.log m_r) ^ 2)) ≤ Real.exp (-u_H) := by
      rw [Real.exp_le_exp, show -c_G2 * ((1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) ^ 2 /
          (l * (Real.log m_r) ^ 2) = -(c_G2 * ((1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) ^ 2 /
          (l * (Real.log m_r) ^ 2)) by ring, neg_le_neg_iff]
      exact hexp_arg
    have hu8 : u_H ^ 8 = c_exp_H ^ 8 * x := by
      dsimp [u_H]
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul hx_pos.le]; norm_num
    refine hexp_le.trans ((exp_neg_le_eight_pow_div hu_H_pos).trans_eq ?_)
    rw [hu8]; field_simp [hc_exp_H_pos.ne', hx_pos.ne']
  have hvar_le : (1 / 2 : ℝ) * Real.sqrt (Real.exp τ / (M_r * K_r)) ≤
      ((1 / 2 : ℝ) * ((8 : ℝ) ^ 8 * 4 ^ 8)) / x := by
    have hdiv_le : Real.exp τ / (M_r * K_r) ≤ Real.exp (-(1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) :=
      (div_le_div_of_nonneg_left (Real.exp_pos τ).le (Real.exp_pos _) hMK).trans_eq
        (by rw [← Real.exp_sub]; dsimp [τ]; ring_nf)
    let u_v : ℝ := (1 / 4 : ℝ) * x ^ (3 / 8 : ℝ)
    have hsqrt_exp : Real.sqrt (Real.exp (-(1 / 2 : ℝ) * x ^ (3 / 8 : ℝ))) = Real.exp (-u_v) := by
      have hsq : (Real.exp (-u_v)) ^ 2 = Real.exp (-(1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) := by
        dsimp [u_v]; rw [sq, ← Real.exp_add]; ring_nf
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hu_v8 : x / 4 ^ 8 ≤ u_v ^ 8 := by
      dsimp [u_v]
      rw [mul_pow, ← Real.rpow_natCast (x ^ (3 / 8 : ℝ)) 8, ← Real.rpow_mul hx_pos.le]; norm_num
      linarith [le_self_pow₀ hx1 (by norm_num : 3 ≠ 0)]
    calc (1 / 2 : ℝ) * Real.sqrt (Real.exp τ / (M_r * K_r))
        ≤ (1 / 2 : ℝ) * Real.exp (-u_v) :=
          hsqrt_exp ▸ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((8 : ℝ) ^ 8 / u_v ^ 8) :=
          mul_le_mul_of_nonneg_left (exp_neg_le_eight_pow_div (by positivity)) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((8 : ℝ) ^ 8 / (x / 4 ^ 8)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hu_v8) (by norm_num)
      _ = ((1 / 2 : ℝ) * ((8 : ℝ) ^ 8 * 4 ^ 8)) / x := by field_simp [hx_pos.ne']
  have h2x2 : 2 / x ^ 2 ≤ 2 / x :=
    div_le_div_of_nonneg_left (by norm_num) hx_pos (le_self_pow₀ hx1 (by norm_num))
  have hsum_le : 2 / x ^ 2 + 4 * (Real.exp (-c_G2 * ((1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) ^ 2 /
        (l * (Real.log m_r) ^ 2)) + (1 / 2 : ℝ) * Real.sqrt (Real.exp τ / (M_r * K_r))) ≤
      C_res / x := by
    have : 2 / x + 4 * (((8 : ℝ) ^ 8 / c_exp_H ^ 8) / x +
        ((1 / 2 : ℝ) * ((8 : ℝ) ^ 8 * 4 ^ 8)) / x) = C_res / x := by dsimp [C_res]; ring
    linarith
  refine hsum_le.trans ((div_le_div_iff₀ hx_pos hsqx_pos).mpr ?_)
  linarith [mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hx_res) hsqx_pos.le,
    Real.mul_self_sqrt hx_pos.le]

private lemma ppm_rate_and_keyless_bounds {n M' K' : ℕ} {l c_l1 D_P D_Q V_P q_ε C_lip E_M : ℝ}
    (hn2 : 2 ≤ n) (hM' : 0 < M') (hK' : 0 < K') (hcl1 : 0 < c_l1) (hVP : 0 < V_P)
    (hClip : 0 ≤ C_lip) (hl_pos : 0 < l) (hl_hi : l ≤ c_l1 * Real.sqrt (n : ℝ))
    (hEM_diff : |E_M - ((l * D_P - Real.sqrt (l * V_P) * q_ε) - 13 * Real.log (n : ℝ))| ≤ C_lip)
    (hM'_le : (M' : ℝ) ≤ Real.exp E_M) (hM'_lo : (1 / 2 : ℝ) * Real.exp E_M ≤ (M' : ℝ))
    (hlogK' :
      |Real.log (K' : ℝ) - max (l * D_Q + (n : ℝ) ^ (3 / 8 : ℝ) - Real.log (M' : ℝ)) 0| ≤
        Real.log 2)
    (hK'_eq1 : l * D_Q + (n : ℝ) ^ (3 / 8 : ℝ) - Real.log (M' : ℝ) ≤ 0 → K' = 1) :
    let C_M := (C_lip + Real.log 4) / Real.log 2 + 13
    let C_K := (1 + Real.sqrt (c_l1 * V_P) * |q_ε| + 16 * C_M) + 2 * Real.log 2
    let M_n := M' - M' / n ^ 2
    let K_n := K' - K' / n ^ 2
    |Real.log (M_n : ℝ) - (l * D_P - Real.sqrt (l * V_P) * q_ε)| ≤ C_M * Real.log (n : ℝ) ∧
      |Real.log (K_n : ℝ) - l * max (D_Q - D_P) 0| ≤ C_K * (n : ℝ) ^ (3 / 8 : ℝ) ∧
      (l * (D_Q - D_P) + C_K * (n : ℝ) ^ (3 / 8 : ℝ) ≤ 0 → K_n = 1) := by
  intro C_M C_K M_n K_n
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hCM_nn : 0 ≤ C_M := by positivity
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hconst_le : C_lip + Real.log 4 ≤ ((C_lip + Real.log 4) / Real.log 2) * Real.log (n : ℝ) :=
    (show C_lip + Real.log 4 = ((C_lip + Real.log 4) / Real.log 2) * Real.log 2 by
      field_simp [hlog2_pos.ne']).trans_le (mul_le_mul_of_nonneg_left hlogn_ge (by positivity))
  have hCM_mul : C_M * Real.log (n : ℝ) =
      ((C_lip + Real.log 4) / Real.log 2) * Real.log (n : ℝ) + 13 * Real.log (n : ℝ) := by
    dsimp [C_M]; ring
  let E_target : ℝ := l * D_P - Real.sqrt (l * V_P) * q_ε
  obtain ⟨hM_pos, _, hM_le_M', hM_ge_34⟩ := expurgated_size_props hM' hn2
  obtain ⟨hK_pos, _, hK_le_K', hK_ge_34⟩ := expurgated_size_props hK' hn2
  have hM'_real_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'
  have hK'_real_pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr hK'
  have hlogM_rate : |Real.log (M_n : ℝ) - E_target| ≤ C_M * Real.log (n : ℝ) := by
    have hM_lo_exp : (1 / 4 : ℝ) * Real.exp E_M ≤ (M_n : ℝ) :=
      (show (1 / 4 : ℝ) * Real.exp E_M ≤ (3 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.exp E_M) by
        linarith [Real.exp_pos E_M]).trans
        ((mul_le_mul_of_nonneg_left hM'_lo (by norm_num)).trans hM_ge_34)
    have h1 := Real.log_le_log (by positivity) hM_lo_exp
    rw [Real.log_mul (by norm_num) (Real.exp_pos E_M).ne', Real.log_exp,
      show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv] at h1
    have hlogM_hi : Real.log (M_n : ℝ) ≤ E_M :=
      (Real.log_exp E_M) ▸ Real.log_le_log (Nat.cast_pos.mpr hM_pos) (hM_le_M'.trans hM'_le)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hEM_diff).1, hCM_mul],
      by linarith [(abs_le.mp hEM_diff).2, hCM_mul]⟩
  have hlogM'_diff : |Real.log (M' : ℝ) - E_target| ≤ C_M * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hM'_lo
    rw [Real.log_mul (by norm_num) (Real.exp_pos E_M).ne', Real.log_exp,
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h1
    have hhiM' : Real.log (M' : ℝ) ≤ E_M := (Real.log_exp E_M) ▸ Real.log_le_log hM'_real_pos hM'_le
    have hlog2_le4 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hEM_diff).1, hCM_mul],
      by linarith [(abs_le.mp hEM_diff).2, hCM_mul]⟩
  have hsq_rpow : |Real.sqrt (l * V_P) * q_ε| ≤
      Real.sqrt (c_l1 * V_P) * |q_ε| * (n : ℝ) ^ (3 / 8 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
    have h1 : Real.sqrt (l * V_P) ≤ Real.sqrt ((c_l1 * V_P) * Real.sqrt (n : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hl_hi hVP.le])
    rw [Real.sqrt_mul (mul_nonneg hcl1.le hVP.le), h2] at h1
    have hsql : Real.sqrt (l * V_P) ≤ Real.sqrt (c_l1 * V_P) * (n : ℝ) ^ (3 / 8 : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) (Real.sqrt_nonneg _))
    linarith [mul_le_mul_of_nonneg_right hsql (abs_nonneg q_ε)]
  have hlog_rpow : C_M * Real.log (n : ℝ) ≤ 16 * C_M * (n : ℝ) ^ (3 / 8 : ℝ) := by
    have hlog16 : Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ (3 / 8 : ℝ) :=
      (log_le_sixteen_rpow_sixteenth hn_ge1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) (by norm_num))
    linarith [mul_le_mul_of_nonneg_left hlog16 hCM_nn]
  let A_K : ℝ := l * D_Q + (n : ℝ) ^ (3 / 8 : ℝ) - Real.log (M' : ℝ)
  let C_K0 : ℝ := 1 + Real.sqrt (c_l1 * V_P) * |q_ε| + 16 * C_M
  have hrpow_nn : 0 ≤ (n : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_nonneg hn_pos.le _
  have hCK0_mul : C_K0 * (n : ℝ) ^ (3 / 8 : ℝ) = (n : ℝ) ^ (3 / 8 : ℝ) +
      Real.sqrt (c_l1 * V_P) * |q_ε| * (n : ℝ) ^ (3 / 8 : ℝ) +
      16 * C_M * (n : ℝ) ^ (3 / 8 : ℝ) := by dsimp [C_K0]; ring
  have hCK_mul : C_K * (n : ℝ) ^ (3 / 8 : ℝ) =
      C_K0 * (n : ℝ) ^ (3 / 8 : ℝ) + 2 * Real.log 2 * (n : ℝ) ^ (3 / 8 : ℝ) := by
    dsimp [C_K, C_K0]; ring
  have hAK_diff : |A_K - l * (D_Q - D_P)| ≤ C_K0 * (n : ℝ) ^ (3 / 8 : ℝ) := by
    rw [show A_K - l * (D_Q - D_P) = (n : ℝ) ^ (3 / 8 : ℝ) + Real.sqrt (l * V_P) * q_ε -
        (Real.log (M' : ℝ) - E_target) by dsimp [A_K, E_target]; ring]
    exact abs_le.mpr
      ⟨by linarith [(abs_le.mp hlogM'_diff).2, (abs_le.mp hsq_rpow).1, hCK0_mul, hrpow_nn],
       by linarith [(abs_le.mp hlogM'_diff).1, (abs_le.mp hsq_rpow).2, hCK0_mul]⟩
  refine ⟨hlogM_rate, ?_, ?_⟩
  · have hhi := Real.log_le_log (Nat.cast_pos.mpr hK_pos) hK_le_K'
    have h1 := Real.log_le_log (by positivity)
      (show (1 / 2 : ℝ) * (K' : ℝ) ≤ (K_n : ℝ) by linarith)
    rw [Real.log_mul (by norm_num) hK'_real_pos.ne',
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h1
    have hlogK_diff : |Real.log (K_n : ℝ) - Real.log (K' : ℝ)| ≤ Real.log 2 :=
      abs_le.mpr ⟨by linarith, by linarith [hlog2_pos.le]⟩
    have hmax_diff : |max A_K 0 - l * max (D_Q - D_P) 0| ≤ C_K0 * (n : ℝ) ^ (3 / 8 : ℝ) :=
      (max_mul_zero_eq hl_pos.le (D_Q - D_P)) ▸
        (abs_max_zero_sub_le A_K (l * (D_Q - D_P))).trans hAK_diff
    have h2log2_le : 2 * Real.log 2 ≤ 2 * Real.log 2 * (n : ℝ) ^ (3 / 8 : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left
        (Real.one_le_rpow hn_ge1 (show (0 : ℝ) ≤ 3 / 8 by norm_num))
        (show 0 ≤ 2 * Real.log 2 by positivity)]
    have htri : |Real.log (K_n : ℝ) - l * max (D_Q - D_P) 0| ≤
        |Real.log (K_n : ℝ) - Real.log (K' : ℝ)| + |Real.log (K' : ℝ) - max A_K 0| +
          |max A_K 0 - l * max (D_Q - D_P) 0| := by
      linarith [abs_sub_le (Real.log (K_n : ℝ)) (Real.log (K' : ℝ)) (l * max (D_Q - D_P) 0),
        abs_sub_le (Real.log (K' : ℝ)) (max A_K 0) (l * max (D_Q - D_P) 0)]
    linarith [htri, hlogK_diff, hlogK', hmax_diff, h2log2_le, hCK_mul]
  · intro hAK_neg
    have hAK_le : A_K ≤ l * (D_Q - D_P) + C_K * (n : ℝ) ^ (3 / 8 : ℝ) := by
      linarith [(abs_le.mp hAK_diff).2, mul_nonneg (show 0 ≤ 2 * Real.log 2 by positivity) hrpow_nn,
        hCK_mul]
    have hK'_one : K' = 1 := hK'_eq1 (hAK_le.trans hAK_neg)
    dsimp only [K_n]; rw [hK'_one, Nat.div_eq_of_lt (by nlinarith : 1 < n ^ 2)]

private lemma exists_ppm_covertCodeV_constructed {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {c_l0 c_l1 : ℝ} (hcl0 : 0 < c_l0) (hcl01 : c_l0 ≤ c_l1) :
    ∃ (C_M C_K : ℝ) (n₀ : ℕ), 0 ≤ C_M ∧ 0 ≤ C_K ∧ 2 ≤ n₀ ∧
      ∀ {n m l : ℕ} (hm : 0 < m) (hml : m * l ≤ n),
        n₀ ≤ n → n - m * l < l →
        c_l0 * Real.sqrt (n : ℝ) ≤ (l : ℝ) → (l : ℝ) ≤ c_l1 * Real.sqrt (n : ℝ) →
        ∀ {δ : ℝ},
          tvPMF (ppmWardenDist C n m l hm hml) (constProdPMF C.Q₀ n) ≤ δ - 1 / Real.sqrt (n : ℝ) →
          ∃ (M_n K_n : ℕ) (code : CovertCode Y Z M_n K_n n),
            (∀ s w, ∃ pos : Fin l → Fin m, code.encoder s w = ppmCodeword n m l hml pos) ∧
            IsCovertCodeV C code ε δ ∧
            |Real.log (M_n : ℝ) -
              ((l : ℝ) * C.D_P - Real.sqrt ((l : ℝ) * C.V_P) * gaussianQInv ε)| ≤
              C_M * Real.log (n : ℝ) ∧
            |Real.log (K_n : ℝ) - (l : ℝ) * max (C.D_Q - C.D_P) 0| ≤ C_K * (n : ℝ) ^ (3 / 8 : ℝ) ∧
            ((l : ℝ) * (C.D_Q - C.D_P) + C_K * (n : ℝ) ^ (3 / 8 : ℝ) ≤ 0 → K_n = 1) := by
  classical
  let _ : MeasurableSpace Y := ⊤; have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Z := ⊤; have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have hcl1 : 0 < c_l1 := hcl0.trans_le hcl01
  obtain ⟨c_BE, hc_BE_pos, hBE⟩ := ppmCodeword_infoDensity_berryEsseen C
  obtain ⟨c_G2, hc_G2_pos, hHoeff⟩ := ppmWarden_llr_hoeffding_of_two_le C
  obtain ⟨L_Q, hLQ_pos, hLipQ⟩ := gaussianQInv_lipschitz_on_Icc
    (a := ε / 2) (b := (1 + ε) / 2) (by linarith) (by linarith) (by linarith)
  let κ : ℝ := c_BE + 1; have hκ_pos : 0 < κ := by positivity
  let C_χ : ℝ := Real.exp (2 * c_l1 ^ 2 * chiSqPMF C.P₁ C.P₀)
  let C_res : ℝ :=
    2 + 4 * ((8 : ℝ) ^ 8 / (c_G2 / (1024 * c_l1)) ^ 8 + (1 / 2 : ℝ) * ((8 : ℝ) ^ 8 * 4 ^ 8))
  let C_lip : ℝ := Real.sqrt C.V_P * L_Q * κ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let C_M : ℝ := (C_lip + Real.log 4) / Real.log 2 + 13
  let C_K : ℝ := (1 + Real.sqrt (c_l1 * C.V_P) * |gaussianQInv ε| + 16 * C_M) + 2 * Real.log 2
  let N_max : ℝ := max (max 4 (16 * c_l1 ^ 2))
    (max (((2 * κ / ε) ^ 2 / c_l0) ^ 2)
      (max (((Real.sqrt (c_l1 * C.V_P) * |gaussianQInv ε| + 208 + C_lip + 1) /
          (c_l0 * C.D_P)) ^ 4)
        (max (4 * Real.sqrt c_l1 * C_χ) (C_res ^ 2))))
  refine ⟨C_M, C_K, max 4 (Nat.ceil N_max), by positivity, by positivity,
    le_trans (by norm_num) (le_max_left 4 _), ?_⟩
  intro n m l hm hml hn hm_rem hl_lo hl_hi δ htv
  have hn2_nat : 2 ≤ n := le_trans (by norm_num) ((le_max_left 4 _).trans hn)
  have hn_ge_max : N_max ≤ (n : ℝ) :=
    (Nat.le_ceil N_max).trans (by exact_mod_cast (le_max_right 4 _).trans hn)
  have hn_geom : max 4 (16 * c_l1 ^ 2) ≤ (n : ℝ) := (le_max_left _ _).trans hn_ge_max
  have hn_eps : ((2 * κ / ε) ^ 2 / c_l0) ^ 2 ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn_ge_max)
  have hn_EM : ((Real.sqrt (c_l1 * C.V_P) * |gaussianQInv ε| + 208 + C_lip + 1) /
      (c_l0 * C.D_P)) ^ 4 ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge_max))
  have htail_max := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge_max))
  have hn_conf : 4 * Real.sqrt c_l1 * C_χ ≤ (n : ℝ) := (le_max_left _ _).trans htail_max
  have hn_res : C_res ^ 2 ≤ (n : ℝ) := (le_max_right _ _).trans htail_max
  obtain ⟨hl_pos, hm2, hm_le_n, hratio_lm⟩ :=
    ppm_block_geometry hcl0 hcl01 hm hml hm_rem hl_lo hl_hi hn_geom
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hl_real_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
  have hsql_pos : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr hl_real_pos
  have hκ_div_le : κ / Real.sqrt (l : ℝ) ≤ ε / 2 := by
    have hl_ge : (2 * κ / ε) ^ 2 ≤ (l : ℝ) :=
      ((div_le_iff₀ hcl0).mp (Real.le_sqrt_of_sq_le hn_eps)).trans (by linarith [hl_lo])
    rw [div_le_div_iff₀ hsql_pos (by norm_num)]
    linarith [(div_le_iff₀ hε0).mp (Real.le_sqrt_of_sq_le hl_ge)]
  let ε' : ℝ := ε - κ / Real.sqrt (l : ℝ)
  have hε'_mem : ε' ∈ Set.Icc (ε / 2) ((1 + ε) / 2) :=
    ⟨by dsimp [ε']; linarith, by dsimp [ε']; linarith [div_nonneg hκ_pos.le hsql_pos.le]⟩
  have hε'_oo : ε' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε'_mem.1], by linarith [hε'_mem.2]⟩
  have hQ_lip : Real.sqrt ((l : ℝ) * C.V_P) * |gaussianQInv ε' - gaussianQInv ε| ≤ C_lip := by
    have h1 := hLipQ ε ⟨by linarith, by linarith⟩ (-κ / Real.sqrt (l : ℝ)) (by
      simpa [ε', sub_eq_add_neg, neg_div] using hε'_mem)
    rw [show ε + -κ / Real.sqrt (l : ℝ) = ε' by dsimp [ε']; ring,
      abs_div, abs_neg, abs_of_pos hκ_pos, abs_of_pos hsql_pos] at h1
    rw [Real.sqrt_mul hl_real_pos.le]
    calc Real.sqrt (l : ℝ) * Real.sqrt C.V_P * |gaussianQInv ε' - gaussianQInv ε|
        ≤ Real.sqrt (l : ℝ) * Real.sqrt C.V_P * (L_Q * (κ / Real.sqrt (l : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_lip := by dsimp [C_lip]; field_simp [hsql_pos.ne']
  let E_M : ℝ :=
    (l : ℝ) * C.D_P - Real.sqrt ((l : ℝ) * C.V_P) * gaussianQInv ε' - 13 * Real.log (n : ℝ)
  have hEM_diff : |E_M - (((l : ℝ) * C.D_P - Real.sqrt ((l : ℝ) * C.V_P) * gaussianQInv ε) -
      13 * Real.log (n : ℝ))| ≤ C_lip := by
    rw [show E_M - (((l : ℝ) * C.D_P - Real.sqrt ((l : ℝ) * C.V_P) * gaussianQInv ε) -
      13 * Real.log (n : ℝ)) = -(Real.sqrt ((l : ℝ) * C.V_P) * (gaussianQInv ε' - gaussianQInv ε))
      by dsimp [E_M]; ring, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hQ_lip
  have hEM_ge1 : 1 ≤ E_M := ppm_em_ge_one hcl0 hcl01 C.D_P_pos C.V_P_pos (by positivity) hn_ge1
    hl_lo hl_hi hn_EM (by linarith [(abs_le.mp hEM_diff).1])
  let M' : ℕ := Nat.floor (Real.exp E_M)
  have hexp_EM_ge2 : (2 : ℝ) ≤ Real.exp E_M :=
    (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]).trans
      (Real.exp_le_exp.mpr hEM_ge1)
  have hM'_pos : 0 < M' := lt_of_lt_of_le (by norm_num) (Nat.le_floor hexp_EM_ge2)
  have hM'_real_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'_pos
  have hM'_le_exp : (M' : ℝ) ≤ Real.exp E_M := Nat.floor_le (Real.exp_pos E_M).le
  have hexp_half_le_M' : (1 / 2 : ℝ) * Real.exp E_M ≤ (M' : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.exp E_M), hexp_EM_ge2]
  let γ : ℝ := Real.log ((n : ℝ) ^ 13 * (M' : ℝ))
  have hrel_sum : ∀ pos : Fin l → Fin m,
      (∑ y : Fin n → Y,
        if mainInfoDensity C (ppmCodeword n m l hml pos) y ≤ γ
        then (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos) y).toReal else 0) +
        4 * (n : ℝ) ^ 4 * (M' : ℝ) *
          Real.exp (-γ + (l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ)) ≤ ε := fun pos ↦ by
    rw [← measureReal_setOf_eq_sum]
    have hlogM'_le : Real.log (M' : ℝ) ≤ E_M :=
      (Real.log_exp E_M) ▸ Real.log_le_log hM'_real_pos hM'_le_exp
    have hγ_le : γ ≤ (l : ℝ) * C.D_P - Real.sqrt ((l : ℝ) * C.V_P) * gaussianQInv ε' := by
      have hγ_eq : γ = 13 * Real.log (n : ℝ) + Real.log (M' : ℝ) := by
        dsimp only [γ]; rw [Real.log_mul (by positivity) hM'_real_pos.ne', Real.log_pow]; norm_num
      have hEM_eq : E_M = (l : ℝ) * C.D_P - Real.sqrt ((l : ℝ) * C.V_P) * gaussianQInv ε' -
          13 * Real.log (n : ℝ) := rfl
      linarith
    have hQ_arg_ge : gaussianQInv ε' ≤ ((l : ℝ) * C.D_P - γ) / Real.sqrt ((l : ℝ) * C.V_P) :=
      (le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hl_real_pos C.V_P_pos))).mpr (by linarith)
    have hmiss_le :
        (channelProdPMF C.mainChannel (ppmCodeword n m l hml pos)).toMeasure.real
          {y | mainInfoDensity C (ppmCodeword n m l hml pos) y ≤ γ} ≤
          ε - 1 / Real.sqrt (l : ℝ) := by
      have h1 := hBE hl_pos hml pos γ
      have h2 := (antitone_gaussianQ hQ_arg_ge).trans_eq (gaussianQ_gaussianQInv hε'_oo)
      have h3 : ε' + c_BE / Real.sqrt (l : ℝ) = ε - 1 / Real.sqrt (l : ℝ) := by
        dsimp [ε', κ]; field_simp [hsql_pos.ne']; ring
      linarith
    have hexp_chi_le : Real.exp ((l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ)) ≤ C_χ := by
      dsimp [C_χ]; rw [Real.exp_le_exp, show (l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ) =
        ((l : ℝ) / (m : ℝ)) * chiSqPMF C.P₁ C.P₀ by ring]
      exact mul_le_mul_of_nonneg_right hratio_lm (chiSqPMF_nonneg C.P₁ C.P₀)
    have hstep1 : 4 * (n : ℝ) ^ 4 * (M' : ℝ) *
        Real.exp (-γ + (l : ℝ) * chiSqPMF C.P₁ C.P₀ / (m : ℝ)) ≤ 4 * C_χ / (n : ℝ) ^ 9 := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp_chi_le (by positivity)) (by positivity)).trans_eq ?_
      field_simp [hn_pos.ne', hM'_real_pos.ne']
    have hsqn_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hn_ge1) hsqn_pos.le
      rwa [mul_one, Real.mul_self_sqrt hn_pos.le] at this
    have hsql_le_n : Real.sqrt (l : ℝ) ≤ Real.sqrt c_l1 * (n : ℝ) :=
      (Real.sqrt_le_sqrt hl_hi).trans <|
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsqn_le_n hcl1.le)).trans <|
          (Real.sqrt_mul hcl1.le _).trans_le
            (mul_le_mul_of_nonneg_left hsqn_le_n (Real.sqrt_nonneg _))
    have hstep2 : 4 * C_χ / (n : ℝ) ^ 9 ≤ 1 / Real.sqrt (l : ℝ) := by
      have hn8_ge : 4 * Real.sqrt c_l1 * C_χ ≤ (n : ℝ) ^ 8 :=
        hn_conf.trans (le_self_pow₀ hn_ge1 (by norm_num))
      rw [div_le_div_iff₀ (by positivity) hsql_pos, one_mul]
      linarith [mul_le_mul_of_nonneg_left hsql_le_n (show 0 ≤ 4 * C_χ by positivity),
        mul_le_mul_of_nonneg_right hn8_ge hn_pos.le,
        show (n : ℝ) ^ 8 * (n : ℝ) = (n : ℝ) ^ 9 by ring]
    linarith [hstep1.trans hstep2]
  let A_K : ℝ := (l : ℝ) * C.D_Q + (n : ℝ) ^ (3 / 8 : ℝ) - Real.log (M' : ℝ)
  let K' : ℕ := max 1 (Nat.ceil (Real.exp A_K))
  obtain ⟨hK'_pos, hexp_AK_le_K', hlogK'_approx, hK'_eq1⟩ := log_ceil_exp_approx A_K
  have hK'_real_pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr hK'_pos
  have hMK'_ge : Real.exp ((l : ℝ) * C.D_Q + (n : ℝ) ^ (3 / 8 : ℝ)) ≤ (M' : ℝ) * (K' : ℝ) := by
    rw [show Real.exp ((l : ℝ) * C.D_Q + (n : ℝ) ^ (3 / 8 : ℝ)) = (M' : ℝ) * Real.exp A_K by
      rw [← Real.exp_log hM'_real_pos, ← Real.exp_add]; dsimp [A_K]; ring_nf]
    exact mul_le_mul_of_nonneg_left hexp_AK_le_K' hM'_real_pos.le
  let τ : ℝ := (l : ℝ) * C.D_Q + (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ)
  have hres_sum :
      2 / (n : ℝ) ^ 2 +
        4 * ((∑ p : (Fin l → Fin m) × (Fin n → Z),
          if τ ≤ wardenPPMLLR C n m l hm hml p.1 p.2
          then (ppmWardenJointPMF C n m l hm hml p).toReal else 0) +
          (1 / 2 : ℝ) * Real.sqrt (Real.exp τ / ((M' : ℝ) * (K' : ℝ)))) ≤
        1 / Real.sqrt (n : ℝ) := by
    rw [← measureReal_setOf_eq_sum]
    have h1 := hHoeff hm hm2 hl_pos hml (η := (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ)) (by positivity)
    have h2 := ppm_resolvability_tail_and_var_le (m_r := (m : ℝ)) hcl1 hc_G2_pos hn_ge1
      (by exact_mod_cast hm2) (by exact_mod_cast hm_le_n) hl_real_pos hl_hi hMK'_ge hn_res
    dsimp only [τ] at h2 ⊢; linarith
  obtain ⟨hM_pos, hK_pos, code, hppm_code, hcov⟩ :=
    exists_ppm_covertCodeV_of_params C hn2_nat hm hl_pos hml hM'_pos hK'_pos hrel_sum hres_sum htv
  obtain ⟨hM_rate, hK_rate, hK_one⟩ := ppm_rate_and_keyless_bounds hn2_nat hM'_pos hK'_pos hcl1
    C.V_P_pos (by positivity) hl_real_pos hl_hi hEM_diff hM'_le_exp hexp_half_le_M'
    hlogK'_approx hK'_eq1
  exact ⟨M' - M' / n ^ 2, K' - K' / n ^ 2, code, hppm_code, hcov, hM_rate, hK_rate, hK_one⟩

/-- Conditioned PPM covert achievability under variational distance: for `0 < ε < 1` and pulse
count `l = Θ(√n)` with `n = m * l + r` (`0 ≤ r < l`), whenever `ppmWardenDist` is within
`δ - 1 / √n` of `Q₀^{⊗ n}` in variational distance, for all sufficiently large `n` there exists a
deterministic `(M_n, K_n, n, ε, δ)_V` PPM code achieving
`log M_n = l * D_P - √(l * V_P) * Q⁻¹(ε) + O(log n)` and
`log K_n = l * max (D_Q - D_P) 0 + O(n^{3/8})`. -/
theorem exists_covertCodeV_of_ppm_tv_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {c_l0 c_l1 : ℝ} (hcl0 : 0 < c_l0) (hcl01 : c_l0 ≤ c_l1) :
    ∃ (C_M C_K : ℝ) (n₀ : ℕ), 0 ≤ C_M ∧ 0 ≤ C_K ∧ 2 ≤ n₀ ∧
      ∀ {n m l : ℕ} (hm : 0 < m) (hml : m * l ≤ n),
        n₀ ≤ n → n - m * l < l →
        c_l0 * Real.sqrt (n : ℝ) ≤ (l : ℝ) → (l : ℝ) ≤ c_l1 * Real.sqrt (n : ℝ) →
        ∀ {δ : ℝ},
          tvPMF (ppmWardenDist C n m l hm hml) (constProdPMF C.Q₀ n) ≤
            δ - 1 / Real.sqrt (n : ℝ) →
          ∃ (M_n K_n : ℕ) (code : CovertCode Y Z M_n K_n n),
            (∀ s w, ∃ pos : Fin l → Fin m, code.encoder s w = ppmCodeword n m l hml pos) ∧
            IsCovertCodeV C code ε δ ∧
            |Real.log (M_n : ℝ) -
              ((l : ℝ) * C.D_P - Real.sqrt ((l : ℝ) * C.V_P) * gaussianQInv ε)| ≤
              C_M * Real.log (n : ℝ) ∧
            |Real.log (K_n : ℝ) - (l : ℝ) * max (C.D_Q - C.D_P) 0| ≤
              C_K * (n : ℝ) ^ (3 / 8 : ℝ) := by
  obtain ⟨C_M, C_K, n₀, hCM, hCK, hn₀, hmain⟩ :=
    exists_ppm_covertCodeV_constructed C hε0 hε1 hcl0 hcl01
  refine ⟨C_M, C_K, n₀, hCM, hCK, hn₀, fun {n m l} hm hml hn hr hl_lo hl_hi {δ} htv ↦ ?_⟩
  obtain ⟨M_n, K_n, code, hppm, hcov, hM_rate, hK_rate, _⟩ :=
    hmain hm hml hn hr hl_lo hl_hi htv
  exact ⟨M_n, K_n, code, hppm, hcov, hM_rate, hK_rate⟩

/-- Keyless (`K_n = 1`) conditioned PPM covert achievability when `C.D_Q < C.D_P`: whenever the
warden's channel has strictly smaller single-letter KL divergence than the legitimate receiver's
channel, no secret key (`K_n = 1`) is required in the deterministic PPM covert code. -/
theorem exists_keyless_covertCodeV_of_ppm_tv_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (hDQP : C.D_Q < C.D_P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {c_l0 c_l1 : ℝ} (hcl0 : 0 < c_l0) (hcl01 : c_l0 ≤ c_l1) :
    ∃ (C_M : ℝ) (n₀ : ℕ), 0 ≤ C_M ∧ 2 ≤ n₀ ∧
      ∀ {n m l : ℕ} (hm : 0 < m) (hml : m * l ≤ n),
        n₀ ≤ n → n - m * l < l →
        c_l0 * Real.sqrt (n : ℝ) ≤ (l : ℝ) → (l : ℝ) ≤ c_l1 * Real.sqrt (n : ℝ) →
        ∀ {δ : ℝ},
          tvPMF (ppmWardenDist C n m l hm hml) (constProdPMF C.Q₀ n) ≤
            δ - 1 / Real.sqrt (n : ℝ) →
          ∃ (M_n : ℕ) (code : CovertCode Y Z M_n 1 n),
            (∀ s w, ∃ pos : Fin l → Fin m, code.encoder s w = ppmCodeword n m l hml pos) ∧
            IsCovertCodeV C code ε δ ∧
            |Real.log (M_n : ℝ) -
              ((l : ℝ) * C.D_P - Real.sqrt ((l : ℝ) * C.V_P) * gaussianQInv ε)| ≤
              C_M * Real.log (n : ℝ) := by
  obtain ⟨C_M, C_K, n₀, hCM, hCK, hn₀, hmain⟩ :=
    exists_ppm_covertCodeV_constructed C hε0 hε1 hcl0 hcl01
  have hgap : 0 < C.D_P - C.D_Q := sub_pos.mpr hDQP
  let N_keyless : ℕ := Nat.ceil ((C_K / (c_l0 * (C.D_P - C.D_Q))) ^ 8)
  let n₁ : ℕ := max n₀ N_keyless
  refine ⟨C_M, n₁, hCM, hn₀.trans (le_max_left _ _),
    fun {n m l} hm hml hn hr hl_lo hl_hi {δ} htv ↦ ?_⟩
  have hn₀_le : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn_key_le : N_keyless ≤ n := (le_max_right _ _).trans hn
  obtain ⟨M_n, K_n, code, hppm, hcov, hM_rate, _, hK1_imp⟩ :=
    hmain hm hml hn₀_le hr hl_lo hl_hi htv
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn18_ge : C_K / (c_l0 * (C.D_P - C.D_Q)) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hpow8 : (C_K / (c_l0 * (C.D_P - C.D_Q))) ^ 8 ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul hn_pos.le]; norm_num
      exact (Nat.le_ceil _).trans (by exact_mod_cast hn_key_le)
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 8 ≠ 0)
    linarith
  have hCK_le : C_K ≤ c_l0 * (C.D_P - C.D_Q) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    linarith [(div_le_iff₀ (mul_pos hcl0 hgap)).mp hn18_ge]
  have hneg : (l : ℝ) * (C.D_Q - C.D_P) + C_K * (n : ℝ) ^ (3 / 8 : ℝ) ≤ 0 := by
    have hl_neg : (l : ℝ) * (C.D_Q - C.D_P) ≤ -(c_l0 * (C.D_P - C.D_Q) * Real.sqrt (n : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_right hl_lo hgap.le]
    have hsqn_split : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
    have hmul : C_K * (n : ℝ) ^ (3 / 8 : ℝ) ≤ c_l0 * (C.D_P - C.D_Q) * Real.sqrt (n : ℝ) := by
      rw [hsqn_split, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hCK_le (by positivity)
    linarith
  have hK_eq1 : K_n = 1 := hK1_imp hneg
  subst hK_eq1
  exact ⟨M_n, code, hppm, hcov, hM_rate⟩

end Proposition6

end Papers.arxiv_2609_24675

end
