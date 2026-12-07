module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaku Omiya, Pierre-Louis Poirion, Akiko
   Takeda, "Convergence Analysis of Randomized Subspace Normalized SGD under Heavy-Tailed
   Noise", arXiv:2601.20399 (v2), https://arxiv.org/abs/2601.20399. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20399.HaarQuadratic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic

/-!
# In-Expectation Convergence Analysis of RS-NSGD under Heavy-Tailed Noise

Minibatch `p`-BCM deviation bound via Hilbert-space Rademacher symmetrization, conditional step
alignment lower bound, iterate gradient-growth bound, and Theorem `Lsmoothrnsgd`
(`app:Lsmoothrnsgd`) under standard Lean axioms for the formalization of `arXiv:2601.20399v2`.

## Main declarations

- **Minibatch `p`-BCM bound**: `integral_norm_minibatch_sub_le_of_pBCM`.
- **Conditional alignment and gradient growth**: `integral_inner_rsNSGDDir_minibatch_ge`,
  `norm_gradF_rsIter_rsNSGDPhi_le_of_transpose_mul_self`, `norm_gradF_rsIter_rsNSGDPhi_le`.
- **Main expectation convergence theorem (`Lsmoothrnsgd`)**: `thm_Lsmooth_rsnsgd`.

## Source correspondence

- `arxiv.tex:644-666` (`Lsmoothrnsgd`)
- `arxiv.tex:2283-2626` (`app:Lsmoothrnsgd`)
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2601_20399

/-! ### 1. Minibatch `p`-BCM Deviation Bound via Rademacher Symmetrization -/

section MinibatchPBCM

private lemma rpow_finset_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow hr0.ne']
  | @insert a s ha ih =>
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      calc (f a + ∑ i ∈ s, f i) ^ r
          ≤ f a ^ r + (∑ i ∈ s, f i) ^ r := Real.rpow_add_le_add_rpow hfa hsum_nn hr0.le hr1
        _ ≤ f a ^ r + ∑ i ∈ s, f i ^ r := add_le_add le_rfl (ih hfs)

private lemma rpow_add_le_two_rpow_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  let f : Fin 2 → ℝ := ![a, b]
  have h := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ f hp
  simpa [f, Fin.sum_univ_two, abs_of_nonneg ha, abs_of_nonneg hb] using h

private lemma norm_sub_rpow_le {E : Type*} [SeminormedAddCommGroup E] (u v : E)
    {p : ℝ} (hp : 1 ≤ p) :
    ‖u - v‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖u‖ ^ p + ‖v‖ ^ p) :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le u v) (zero_le_one.trans hp)).trans
    (rpow_add_le_two_rpow_mul_add (norm_nonneg _) (norm_nonneg _) hp)

private lemma expect_norm_sum_units_smul_rpow_le {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (y : ι → H) :
    (Finset.univ.expect fun ε : ι → ℤˣ ↦ ‖∑ i : ι, ε i • y i‖ ^ p) ≤ ∑ i : ι, ‖y i‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h2p_ge : 1 ≤ 2 / p := (one_le_div hp0).mpr hp2
  have hp2_pos : 0 < p / 2 := by positivity
  have hp2_le : p / 2 ≤ 1 := (div_le_one zero_lt_two).mpr hp2
  let a : (ι → ℤˣ) → ℝ := fun ε ↦ ‖∑ i : ι, ε i • y i‖ ^ p
  have ha_nn (ε : ι → ℤˣ) : 0 ≤ a ε := Real.rpow_nonneg (norm_nonneg _) p
  have ha_rpow (ε : ι → ℤˣ) : a ε ^ (2 / p) = ‖∑ i : ι, ε i • y i‖ ^ 2 := by
    dsimp only [a]
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
  set N : ℝ := (Fintype.card (ι → ℤˣ) : ℝ)
  have hN_pos : 0 < N := by
    dsimp only [N]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ a h2p_ge
  simp only [Finset.card_univ, fun ε ↦ abs_of_nonneg (ha_nn ε), ha_rpow] at hsum_le
  have hexp_nn : 0 ≤ Finset.univ.expect a := by
    rw [Fintype.expect_eq_sum_div_card]
    exact div_nonneg (Finset.sum_nonneg fun ε _ ↦ ha_nn ε) hN_pos.le
  have hexp_sq : (Finset.univ.expect a) ^ (2 / p) ≤ ∑ i : ι, ‖y i‖ ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card,
      Real.div_rpow (Finset.sum_nonneg fun ε _ ↦ ha_nn ε) hN_pos.le]
    have hdiv : (N ^ (2 / p - 1) * ∑ ε : ι → ℤˣ, ‖∑ i : ι, ε i • y i‖ ^ 2) / N ^ (2 / p) =
        (∑ ε : ι → ℤˣ, ‖∑ i : ι, ε i • y i‖ ^ 2) / N := by
      have hN_pow : N ^ (2 / p) = N ^ (2 / p - 1) * N := by
        rw [← Real.rpow_add_one hN_pos.ne', sub_add_cancel]
      rw [hN_pow, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hN_pos _).ne']
    calc (∑ ε : ι → ℤˣ, a ε) ^ (2 / p) / N ^ (2 / p)
        ≤ (N ^ (2 / p - 1) * ∑ ε : ι → ℤˣ, ‖∑ i : ι, ε i • y i‖ ^ 2) / N ^ (2 / p) :=
          div_le_div_of_nonneg_right hsum_le (Real.rpow_nonneg hN_pos.le _)
      _ = (∑ ε : ι → ℤˣ, ‖∑ i : ι, ε i • y i‖ ^ 2) / N := hdiv
      _ = Finset.univ.expect (fun ε : ι → ℤˣ ↦ ‖∑ i : ι, ε i • y i‖ ^ 2) := by
          rw [Fintype.expect_eq_sum_div_card]
      _ = ∑ i : ι, ‖y i‖ ^ 2 := TauCeti.expect_norm_sum_units_smul_sq ℝ y
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hexp_nn _) hexp_sq hp2_pos.le
  rw [← Real.rpow_mul hexp_nn, show (2 / p) * (p / 2) = 1 by field_simp, Real.rpow_one] at hpow
  calc Finset.univ.expect a
      ≤ (∑ i : ι, ‖y i‖ ^ 2) ^ (p / 2) := hpow
    _ ≤ ∑ i : ι, (‖y i‖ ^ 2) ^ (p / 2) :=
        rpow_finset_sum_le_sum_rpow Finset.univ (fun i _ ↦ sq_nonneg _) hp2_pos hp2_le
    _ = ∑ i : ι, ‖y i‖ ^ p := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ two_ne_zero]

private def sumPermSign {ι : Type*} (ε : ι → ℤˣ) : ι ⊕ ι ≃ ι ⊕ ι where
  toFun s := match s with
    | Sum.inl j => if ε j = 1 then Sum.inl j else Sum.inr j
    | Sum.inr j => if ε j = 1 then Sum.inr j else Sum.inl j
  invFun s := match s with
    | Sum.inl j => if ε j = 1 then Sum.inl j else Sum.inr j
    | Sum.inr j => if ε j = 1 then Sum.inr j else Sum.inl j
  left_inv s := by
    cases s with
    | inl j => by_cases h : ε j = 1 <;> simp [h]
    | inr j => by_cases h : ε j = 1 <;> simp [h]
  right_inv s := by
    cases s with
    | inl j => by_cases h : ε j = 1 <;> simp [h]
    | inr j => by_cases h : ε j = 1 <;> simp [h]

private lemma integral_comp_measurePreserving {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → E}
    (hf : MeasurePreserving f μ ν) (hg : Integrable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map f) := hf.map_eq.symm ▸ hg.aestronglyMeasurable
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg']

/-- **Minibatch `p`-BCM expected norm bound** (`arxiv.tex:2544-2550`): under unbiased gradients
`ass:unbiased` and `p`-bounded central moment `ass:pBCM` (`1 < p ≤ 2`, `0 ≤ σ`), for any
minibatch size `1 ≤ BBar` and iterate `x`, the minibatch gradient error is integrable with
expectation at most `2 * σ / BBar ^ ((p - 1) / p)`. Proved directly via Hilbert-space Rademacher
symmetrization. -/
theorem integral_norm_minibatch_sub_le_of_pBCM {d BBar : ℕ} (hB : 1 ≤ BBar)
    {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {p σ : ℝ}
    (hunb : IsUnbiasedGrad gradf gradF D)
    (hpbcm : HasBoundedMomentGrad gradf gradF p σ D)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun batch : Fin BBar → Ξ ↦
      ‖(BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf x (batch j) - gradF x‖)
      (Measure.pi fun _ : Fin BBar ↦ D) ∧
    ∫ batch, ‖(BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf x (batch j) - gradF x‖
      ∂(Measure.pi fun _ : Fin BBar ↦ D) ≤
      2 * σ / (BBar : ℝ) ^ ((p - 1) / p) := by
  have hpbcm' := hasBoundedMomentGrad_iff.mp hpbcm
  have hp1 : 1 < p := hpbcm'.1
  have hp2 : p ≤ 2 := hpbcm'.2.1
  have hσ0 : 0 ≤ σ := hpbcm'.2.2.1
  obtain ⟨hg_p_int, hg_p_le⟩ := hpbcm'.2.2.2 x
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hB_pos : (0 : ℝ) < (BBar : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : Ξ → EuclideanSpace ℝ (Fin d) := fun ξ ↦ gradf x ξ - gradF x
  have hg_int : Integrable g D := (hunb.integrable x).sub (integrable_const (gradF x))
  have hg_zero : ∫ ξ, g ξ ∂D = 0 := by
    dsimp only [g]
    rw [integral_sub (hunb.integrable x) (integrable_const _), hunb.integral_eq x,
      integral_const, probReal_univ, one_smul, sub_self]
  let μ : Measure (Fin BBar → Ξ) := Measure.pi fun _ : Fin BBar ↦ D
  let S : (Fin BBar → Ξ) → EuclideanSpace ℝ (Fin d) := fun u ↦ ∑ j : Fin BBar, g (u j)
  have hbatch_eq (u : Fin BBar → Ξ) :
      (BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf x (u j) - gradF x = (BBar : ℝ)⁻¹ • S u := by
    dsimp only [S, g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ BBar (gradF x), smul_sub, smul_smul,
      inv_mul_cancel₀ hB_pos.ne', one_smul]
  have hgj_int (j : Fin BBar) : Integrable (fun u : Fin BBar → Ξ ↦ g (u j)) μ :=
    (measurePreserving_eval (fun _ : Fin BBar ↦ D) j).integrable_comp_of_integrable hg_int
  have hS_int : Integrable S μ := integrable_finsetSum Finset.univ fun j _ ↦ hgj_int j
  have hnorm_int : Integrable (fun u : Fin BBar → Ξ ↦
      ‖(BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf x (u j) - gradF x‖) μ := by
    simp_rw [hbatch_eq]
    exact (hS_int.smul (BBar : ℝ)⁻¹).norm
  refine ⟨hnorm_int, ?_⟩
  have hS_zero : ∫ w, S w ∂μ = 0 := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hgj_int j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_comp_measurePreserving (measurePreserving_eval (fun _ : Fin BBar ↦ D) j) hg_int,
      hg_zero]
  have hg_p_eval (j : Fin BBar) : Integrable (fun u : Fin BBar → Ξ ↦ ‖g (u j)‖ ^ p) μ :=
    (measurePreserving_eval (fun _ : Fin BBar ↦ D) j).integrable_comp_of_integrable hg_p_int
  have hS_p_int : Integrable (fun u : Fin BBar → Ξ ↦ ‖S u‖ ^ p) μ := by
    have hdom : Integrable (fun u : Fin BBar → Ξ ↦
        (BBar : ℝ) ^ (p - 1) * ∑ j : Fin BBar, ‖g (u j)‖ ^ p) μ :=
      (integrable_finsetSum Finset.univ fun j _ ↦ hg_p_eval j).const_mul _
    refine hdom.mono'
      (hS_int.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
      (ae_of_all μ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    calc ‖S u‖ ^ p
        ≤ (∑ j : Fin BBar, ‖g (u j)‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le Finset.univ fun j ↦ g (u j)) hp0.le
      _ ≤ (BBar : ℝ) ^ (p - 1) * ∑ j : Fin BBar, ‖g (u j)‖ ^ p := by
          have h := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun j ↦ ‖g (u j)‖) hp1.le
          simpa using h
  have hdiff_prod_int : Integrable
      (fun q : (Fin BBar → Ξ) × (Fin BBar → Ξ) ↦ ‖S q.1 - S q.2‖ ^ p) (μ.prod μ) := by
    have hdiff1 : Integrable
        (fun q : (Fin BBar → Ξ) × (Fin BBar → Ξ) ↦ S q.1 - S q.2) (μ.prod μ) :=
      (hS_int.comp_fst μ).sub (hS_int.comp_snd μ)
    have hdom : Integrable (fun q : (Fin BBar → Ξ) × (Fin BBar → Ξ) ↦
        (2 : ℝ) ^ (p - 1) * (‖S q.1‖ ^ p + ‖S q.2‖ ^ p)) (μ.prod μ) :=
      ((hS_p_int.comp_fst μ).add (hS_p_int.comp_snd μ)).const_mul _
    refine hdom.mono'
      (hdiff1.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact norm_sub_rpow_le (S q.1) (S q.2) hp1.le
  have hS_symm_pt (u : Fin BBar → Ξ) : ‖S u‖ ^ p ≤ ∫ w, ‖S u - S w‖ ^ p ∂μ := by
    have hsub_eq : S u = ∫ w, (S u - S w) ∂μ := by
      rw [integral_sub (integrable_const (S u)) hS_int, integral_const, probReal_univ, one_smul,
        hS_zero, sub_zero]
    have hnorm_le : ‖S u‖ ≤ ∫ w, ‖S u - S w‖ ∂μ := by
      conv_lhs => rw [hsub_eq]
      exact norm_integral_le_integral_norm _
    have hdiff_u_int : Integrable (fun w ↦ ‖S u - S w‖) μ :=
      ((integrable_const (S u)).sub hS_int).norm
    have hdiff_u_p_int : Integrable (fun w ↦ ‖S u - S w‖ ^ p) μ := by
      have hdom : Integrable (fun w ↦ (2 : ℝ) ^ (p - 1) * (‖S u‖ ^ p + ‖S w‖ ^ p)) μ :=
        ((integrable_const (‖S u‖ ^ p)).add hS_p_int).const_mul _
      refine hdom.mono' (hdiff_u_int.aemeasurable.pow_const p).aestronglyMeasurable
        (ae_of_all μ fun w ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact norm_sub_rpow_le (S u) (S w) hp1.le
    calc ‖S u‖ ^ p
        ≤ (∫ w, ‖S u - S w‖ ∂μ) ^ p := Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp0.le
      _ ≤ ∫ w, ‖S u - S w‖ ^ p ∂μ :=
          (convexOn_rpow hp1.le).map_integral_le
            (Real.continuous_rpow_const hp0.le).continuousOn isClosed_Ici
            (ae_of_all μ fun _ ↦ norm_nonneg _) hdiff_u_int hdiff_u_p_int
  let ν : Measure (Fin BBar ⊕ Fin BBar → Ξ) := Measure.pi fun _ : Fin BBar ⊕ Fin BBar ↦ D
  have hmp_split := measurePreserving_sumPiEquivProdPi (fun _ : Fin BBar ⊕ Fin BBar ↦ D)
  let diff (νz : Fin BBar ⊕ Fin BBar → Ξ) : Fin BBar → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ g (νz (Sum.inl j)) - g (νz (Sum.inr j))
  let Fdiff : (Fin BBar ⊕ Fin BBar → Ξ) → ℝ := fun z ↦ ‖∑ j : Fin BBar, diff z j‖ ^ p
  have hsplit_eq (z : Fin BBar ⊕ Fin BBar → Ξ) :
      (fun q : (Fin BBar → Ξ) × (Fin BBar → Ξ) ↦ ‖S q.1 - S q.2‖ ^ p)
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin BBar ⊕ Fin BBar ↦ Ξ) z) = Fdiff z := by
    dsimp only [Fdiff, diff, S]
    rw [← Finset.sum_sub_distrib]
    rfl
  have hFdiff_int : Integrable Fdiff ν := by
    have hcomp := (hmp_split.integrable_comp_emb
      (MeasurableEquiv.sumPiEquivProdPi _).measurableEmbedding).mpr hdiff_prod_int
    simpa only [Function.comp_def, hsplit_eq] using hcomp
  have hT_eq (ε : Fin BBar → ℤˣ) (z : Fin BBar ⊕ Fin BBar → Ξ) :
      Fdiff (MeasurableEquiv.piCongrLeft (fun _ : Fin BBar ⊕ Fin BBar ↦ Ξ) (sumPermSign ε) z) =
        ‖∑ j : Fin BBar, ε j • diff z j‖ ^ p := by
    dsimp only [Fdiff]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [diff, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      sumPermSign, Equiv.coe_fn_symm_mk]
    rcases Int.units_eq_one_or (ε j) with hε | hε
    · simp [hε]
    · simp [hε, neg_sub]
  have hrad_int (ε : Fin BBar → ℤˣ) :
      Integrable (fun z ↦ ‖∑ j : Fin BBar, ε j • diff z j‖ ^ p) ν := by
    have hmp_ε := measurePreserving_piCongrLeft (fun _ : Fin BBar ⊕ Fin BBar ↦ D) (sumPermSign ε)
    let Tε := MeasurableEquiv.piCongrLeft (fun _ : Fin BBar ⊕ Fin BBar ↦ Ξ) (sumPermSign ε)
    have hcomp : Integrable (Fdiff ∘ Tε) ν :=
      (hmp_ε.integrable_comp_emb Tε.measurableEmbedding).mpr hFdiff_int
    simpa only [Function.comp_def, Tε, hT_eq ε] using hcomp
  have hrad_eq (ε : Fin BBar → ℤˣ) :
      ∫ z, ‖∑ j : Fin BBar, ε j • diff z j‖ ^ p ∂ν = ∫ z, Fdiff z ∂ν := by
    have hmp_ε := measurePreserving_piCongrLeft (fun _ : Fin BBar ⊕ Fin BBar ↦ D) (sumPermSign ε)
    have hint_eq : ∫ z, Fdiff (MeasurableEquiv.piCongrLeft
        (fun _ : Fin BBar ⊕ Fin BBar ↦ Ξ) (sumPermSign ε) z) ∂ν = ∫ z, Fdiff z ∂ν :=
      hmp_ε.integral_comp' Fdiff
    simpa only [hT_eq ε] using hint_eq
  have hdiff_j_int (j : Fin BBar) : Integrable (fun z ↦ ‖diff z j‖ ^ p) ν := by
    have hinl_g := (measurePreserving_eval (fun _ : Fin BBar ⊕ Fin BBar ↦ D)
      (Sum.inl j)).integrable_comp_of_integrable hg_int
    have hinr_g := (measurePreserving_eval (fun _ : Fin BBar ⊕ Fin BBar ↦ D)
      (Sum.inr j)).integrable_comp_of_integrable hg_int
    have hinl_p := (measurePreserving_eval (fun _ : Fin BBar ⊕ Fin BBar ↦ D)
      (Sum.inl j)).integrable_comp_of_integrable hg_p_int
    have hinr_p := (measurePreserving_eval (fun _ : Fin BBar ⊕ Fin BBar ↦ D)
      (Sum.inr j)).integrable_comp_of_integrable hg_p_int
    have hdom : Integrable (fun z ↦ (2 : ℝ) ^ (p - 1) *
        (‖g (z (Sum.inl j))‖ ^ p + ‖g (z (Sum.inr j))‖ ^ p)) ν :=
      (hinl_p.add hinr_p).const_mul _
    have hmeas_j : AEStronglyMeasurable (fun z ↦ ‖diff z j‖ ^ p) ν :=
      ((hinl_g.sub hinr_g).aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
    refine hdom.mono' hmeas_j (ae_of_all ν fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact norm_sub_rpow_le _ _ hp1.le
  have hdiff_j_le (j : Fin BBar) : ∫ z, ‖diff z j‖ ^ p ∂ν ≤ (2 : ℝ) ^ p * σ ^ p := by
    have hinl_p : Integrable (fun z : Fin BBar ⊕ Fin BBar → Ξ ↦ ‖g (z (Sum.inl j))‖ ^ p) ν :=
      (measurePreserving_eval (fun _ : Fin BBar ⊕ Fin BBar ↦ D)
        (Sum.inl j)).integrable_comp_of_integrable hg_p_int
    have hinr_p : Integrable (fun z : Fin BBar ⊕ Fin BBar → Ξ ↦ ‖g (z (Sum.inr j))‖ ^ p) ν :=
      (measurePreserving_eval (fun _ : Fin BBar ⊕ Fin BBar ↦ D)
        (Sum.inr j)).integrable_comp_of_integrable hg_p_int
    calc ∫ z, ‖diff z j‖ ^ p ∂ν
        ≤ ∫ z, (2 : ℝ) ^ (p - 1) *
            (‖g (z (Sum.inl j))‖ ^ p + ‖g (z (Sum.inr j))‖ ^ p) ∂ν :=
          integral_mono (hdiff_j_int j) ((hinl_p.add hinr_p).const_mul _)
            fun z ↦ norm_sub_rpow_le _ _ hp1.le
      _ = (2 : ℝ) ^ (p - 1) *
            ((∫ z, ‖g (z (Sum.inl j))‖ ^ p ∂ν) + ∫ z, ‖g (z (Sum.inr j))‖ ^ p ∂ν) := by
          rw [integral_const_mul, integral_add hinl_p hinr_p]
      _ = (2 : ℝ) ^ (p - 1) * ((∫ ξ, ‖g ξ‖ ^ p ∂D) + ∫ ξ, ‖g ξ‖ ^ p ∂D) := by
          rw [integral_comp_measurePreserving
              (measurePreserving_eval (fun _ : Fin BBar ⊕ Fin BBar ↦ D) (Sum.inl j)) hg_p_int,
            integral_comp_measurePreserving
              (measurePreserving_eval (fun _ : Fin BBar ⊕ Fin BBar ↦ D) (Sum.inr j)) hg_p_int]
      _ ≤ (2 : ℝ) ^ (p - 1) * (σ ^ p + σ ^ p) :=
          mul_le_mul_of_nonneg_left (add_le_add hg_p_le hg_p_le) (by positivity)
      _ = (2 : ℝ) ^ p * σ ^ p := by
          have h2 : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
            rw [← Real.rpow_add_one two_pos.ne', sub_add_cancel]
          calc (2 : ℝ) ^ (p - 1) * (σ ^ p + σ ^ p)
              = ((2 : ℝ) ^ (p - 1) * 2) * σ ^ p := by ring
            _ = (2 : ℝ) ^ p * σ ^ p := by rw [h2]
  have hFdiff_le : ∫ z, Fdiff z ∂ν ≤ (BBar : ℝ) * ((2 : ℝ) ^ p * σ ^ p) := by
    let N : ℝ := (Fintype.card (Fin BBar → ℤˣ) : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hexp_int : Integrable
        (fun z ↦ Finset.univ.expect fun ε : Fin BBar → ℤˣ ↦
          ‖∑ j : Fin BBar, ε j • diff z j‖ ^ p) ν := by
      simp_rw [Fintype.expect_eq_sum_div_card]
      exact (integrable_finsetSum Finset.univ fun ε _ ↦ hrad_int ε).div_const N
    have hexp_eq : ∫ z, Fdiff z ∂ν =
        ∫ z, (Finset.univ.expect fun ε : Fin BBar → ℤˣ ↦
          ‖∑ j : Fin BBar, ε j • diff z j‖ ^ p) ∂ν := by
      simp_rw [Fintype.expect_eq_sum_div_card]
      rw [integral_div, integral_finsetSum Finset.univ fun ε _ ↦ hrad_int ε]
      simp only [hrad_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ hN_pos.ne']
    rw [hexp_eq]
    calc ∫ z, (Finset.univ.expect fun ε : Fin BBar → ℤˣ ↦
            ‖∑ j : Fin BBar, ε j • diff z j‖ ^ p) ∂ν
        ≤ ∫ z, (∑ j : Fin BBar, ‖diff z j‖ ^ p) ∂ν :=
          integral_mono hexp_int (integrable_finsetSum Finset.univ fun j _ ↦ hdiff_j_int j)
            fun z ↦ expect_norm_sum_units_smul_rpow_le hp1 hp2 (diff z)
      _ = ∑ j : Fin BBar, ∫ z, ‖diff z j‖ ^ p ∂ν :=
          integral_finsetSum Finset.univ fun j _ ↦ hdiff_j_int j
      _ ≤ ∑ _j : Fin BBar, ((2 : ℝ) ^ p * σ ^ p) := Finset.sum_le_sum fun j _ ↦ hdiff_j_le j
      _ = (BBar : ℝ) * ((2 : ℝ) ^ p * σ ^ p) := by simp
  have hS_p_le : ∫ u, ‖S u‖ ^ p ∂μ ≤ (BBar : ℝ) * ((2 : ℝ) ^ p * σ ^ p) := by
    calc ∫ u, ‖S u‖ ^ p ∂μ
        ≤ ∫ u, (∫ w, ‖S u - S w‖ ^ p ∂μ) ∂μ :=
          integral_mono hS_p_int hdiff_prod_int.integral_prod_left hS_symm_pt
      _ = ∫ q, ‖S q.1 - S q.2‖ ^ p ∂(μ.prod μ) := (integral_prod _ hdiff_prod_int).symm
      _ = ∫ z, Fdiff z ∂ν := by
          simpa only [hsplit_eq] using
            (hmp_split.integral_comp' fun q ↦ ‖S q.1 - S q.2‖ ^ p).symm
      _ ≤ (BBar : ℝ) * ((2 : ℝ) ^ p * σ ^ p) := hFdiff_le
  have hjensen_S : (∫ u, ‖S u‖ ∂μ) ^ p ≤ ∫ u, ‖S u‖ ^ p ∂μ :=
    (convexOn_rpow hp1.le).map_integral_le
      (Real.continuous_rpow_const hp0.le).continuousOn isClosed_Ici
      (ae_of_all μ fun _ ↦ norm_nonneg _) hS_int.norm hS_p_int
  have hint_S_nn : 0 ≤ ∫ u, ‖S u‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hS_l1_le : ∫ u, ‖S u‖ ∂μ ≤ (BBar : ℝ) ^ (1 / p) * (2 * σ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hint_S_nn p)
      (hjensen_S.trans hS_p_le) (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul hint_S_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
    have hrhs : ((BBar : ℝ) * ((2 : ℝ) ^ p * σ ^ p)) ^ (1 / p) =
        (BBar : ℝ) ^ (1 / p) * (2 * σ) := by
      have h2σ : (2 : ℝ) ^ p * σ ^ p = (2 * σ) ^ p :=
        (Real.mul_rpow two_pos.le hσ0).symm
      rw [h2σ, Real.mul_rpow hB_pos.le (Real.rpow_nonneg (by positivity) p),
        ← Real.rpow_mul (by positivity : 0 ≤ 2 * σ), mul_one_div_cancel hp0.ne', Real.rpow_one]
    rwa [hrhs] at h1
  simp_rw [hbatch_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le)]
  rw [integral_const_mul]
  calc (BBar : ℝ)⁻¹ * ∫ u, ‖S u‖ ∂μ
      ≤ (BBar : ℝ)⁻¹ * ((BBar : ℝ) ^ (1 / p) * (2 * σ)) :=
        mul_le_mul_of_nonneg_left hS_l1_le (inv_nonneg.mpr hB_pos.le)
    _ = 2 * σ * ((BBar : ℝ)⁻¹ * (BBar : ℝ) ^ (1 / p)) := by ring
    _ = 2 * σ / (BBar : ℝ) ^ ((p - 1) / p) := by
        have hexp : (BBar : ℝ)⁻¹ * (BBar : ℝ) ^ (1 / p) =
            ((BBar : ℝ) ^ ((p - 1) / p))⁻¹ := by
          rw [← Real.rpow_neg_one (BBar : ℝ), ← Real.rpow_add hB_pos,
            ← Real.rpow_neg hB_pos.le]
          congr 1
          field_simp [hp0.ne']
          ring
        rw [hexp, ← div_eq_mul_inv]

end MinibatchPBCM

/-! ### 2. Conditional Step Alignment and Iterate Gradient-Growth Bounds -/

section StepAlignmentAndGrowth

/-- **Conditional step alignment lower bound** (`eq:descent_conditional_final`,
`arxiv.tex:2552-2561`): for fixed `x`, integrating `⟪gradF x, rsNSGDDir P gBar⟫_ℝ` over an
independent Haar projection `P` and `BBar`-sample minibatch yields at least
`τ * (‖gradF x‖ - 4 * σ / BBar ^ ((p - 1) / p))`. -/
theorem integral_inner_rsNSGDDir_minibatch_ge {d r BBar : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ d) (hB : 1 ≤ BBar)
    {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {p σ : ℝ}
    (hgradf_meas : Measurable (Function.uncurry gradf))
    (hunb : IsUnbiasedGrad gradf gradF D)
    (hpbcm : HasBoundedMomentGrad gradf gradF p σ D)
    (x : EuclideanSpace ℝ (Fin d)) :
    tauConst d r * (‖gradF x‖ - 4 * σ / (BBar : ℝ) ^ ((p - 1) / p)) ≤
      ∫ z : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ),
        ⟪gradF x, rsNSGDDir z.1 ((BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf x (z.2 j))⟫_ℝ
        ∂((haarSubspaceMeasure d r hr).prod (Measure.pi fun _ : Fin BBar ↦ D)) := by
  let μP : Measure (Matrix (Fin d) (Fin r) ℝ) := haarSubspaceMeasure d r hr
  let μB : Measure (Fin BBar → Ξ) := Measure.pi fun _ : Fin BBar ↦ D
  let gBar : (Fin BBar → Ξ) → EuclideanSpace ℝ (Fin d) :=
    fun batch ↦ (BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf x (batch j)
  have hgBar_meas : Measurable gBar := by
    have hsum : Measurable (fun batch : Fin BBar → Ξ ↦ ∑ j : Fin BBar, gradf x (batch j)) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        hgradf_meas.comp (measurable_const.prodMk (measurable_pi_apply j))
    exact hsum.const_smul (BBar : ℝ)⁻¹
  let f : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ) → ℝ :=
    fun z ↦ ⟪gradF x, rsNSGDDir z.1 (gBar z.2)⟫_ℝ
  have hf_meas : Measurable f :=
    continuous_inner.measurable.comp
      (measurable_const.prodMk (measurable_rsNSGDDir measurable_fst
        (hgBar_meas.comp measurable_snd)))
  have hae_P : ∀ᵐ z ∂(μP.prod μB),
      (z.1)ᵀ * z.1 = ((d : ℝ) / (r : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have hlaw_fst : ProbabilityTheory.HasLaw Prod.fst μP (μP.prod μB) :=
      ⟨measurable_fst.aemeasurable, (measurePreserving_fst (μ := μP) (ν := μB)).map_eq⟩
    exact ae_transpose_mul_self_of_hasLaw hr1 hr hlaw_fst
  have hf_int : Integrable f (μP.prod μB) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable
      (‖gradF x‖ * Real.sqrt ((d : ℝ) / (r : ℝ))) ?_
    filter_upwards [hae_P] with z hz
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_rsNSGDDir_le_of_transpose_mul_self hz (gBar z.2))
        (norm_nonneg _))
  obtain ⟨hmb_int, hmb_le⟩ := integral_norm_minibatch_sub_le_of_pBCM hB hunb hpbcm x
  change Integrable (fun batch ↦ ‖gBar batch - gradF x‖) μB at hmb_int
  change ∫ batch, ‖gBar batch - gradF x‖ ∂μB ≤ 2 * σ / (BBar : ℝ) ^ ((p - 1) / p) at hmb_le
  have htau_pos : 0 < tauConst d r :=
    lt_of_lt_of_le (by positivity) (inv_sqrt_two_le_tauConst hr1 hr)
  have hlb_int : Integrable
      (fun batch ↦ tauConst d r * (‖gradF x‖ - 2 * ‖gBar batch - gradF x‖)) μB :=
    ((integrable_const ‖gradF x‖).sub (hmb_int.const_mul 2)).const_mul (tauConst d r)
  calc tauConst d r * (‖gradF x‖ - 4 * σ / (BBar : ℝ) ^ ((p - 1) / p))
      ≤ tauConst d r * (‖gradF x‖ - 2 * ∫ batch, ‖gBar batch - gradF x‖ ∂μB) := by
        have h2 : 2 * ∫ batch, ‖gBar batch - gradF x‖ ∂μB ≤
            4 * σ / (BBar : ℝ) ^ ((p - 1) / p) := by
          calc 2 * ∫ batch, ‖gBar batch - gradF x‖ ∂μB
              ≤ 2 * (2 * σ / (BBar : ℝ) ^ ((p - 1) / p)) :=
                mul_le_mul_of_nonneg_left hmb_le zero_le_two
            _ = 4 * σ / (BBar : ℝ) ^ ((p - 1) / p) := by ring
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left h2 _) htau_pos.le
    _ = ∫ batch, tauConst d r * (‖gradF x‖ - 2 * ‖gBar batch - gradF x‖) ∂μB := by
        rw [integral_const_mul, integral_sub (integrable_const _) (hmb_int.const_mul 2),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    _ ≤ ∫ batch, (∫ P, f (P, batch) ∂μP) ∂μB :=
        integral_mono hlb_int hf_int.integral_prod_right fun batch ↦
          integral_inner_rsNSGDDir_ge_haarSubspaceMeasure hr1 hr (gradF x) (gBar batch)
    _ = ∫ z, f z ∂(μP.prod μB) := (integral_prod_symm f hf_int).symm

/-- Deterministic trajectory gradient-growth bound (`arxiv.tex:2448-2451, 2900-2904`): along any
projection sequence satisfying `(Pseq m)ᵀ * Pseq m = (d / r) • 1` for `m < k`, `L`-smoothness of
`F` implies `‖gradF x_k‖ ≤ ‖gradF x_0‖ + k * etaBar * L * √(d / r)`. -/
theorem norm_gradF_rsIter_rsNSGDPhi_le_of_transpose_mul_self {d r BBar : ℕ} {Ξ : Type*}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (x0 : EuclideanSpace ℝ (Fin d)) {etaBar : ℝ} (heta : 0 ≤ etaBar)
    (gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    {Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ} (xiSeq : ℕ → Fin BBar → Ξ) (k : ℕ)
    (hP : ∀ m < k, (Pseq m)ᵀ * Pseq m = ((d : ℝ) / (r : ℝ)) • 1) :
    ‖gradF (rsIter x0 etaBar rsNSGDPhi gradf Pseq xiSeq k)‖ ≤
      ‖gradF x0‖ + (k : ℝ) * etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      let xk := rsIter x0 etaBar rsNSGDPhi gradf Pseq xiSeq k
      let gBar := (BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf xk (xiSeq k j)
      let xkp1 := rsIter x0 etaBar rsNSGDPhi gradf Pseq xiSeq (k + 1)
      have hstep : xkp1 - xk = -(etaBar • rsNSGDDir (Pseq k) gBar) := by
        dsimp only [xkp1, xk, gBar]
        rw [rsIter_rsNSGDPhi_succ, sub_sub_cancel_left]
      have htri : ‖gradF xkp1‖ ≤ ‖gradF xk‖ + ‖gradF xkp1 - gradF xk‖ := by
        have heq : gradF xkp1 = gradF xk + (gradF xkp1 - gradF xk) := (add_sub_cancel _ _).symm
        conv_lhs => rw [heq]
        exact norm_add_le _ _
      have hlip : ‖gradF xkp1 - gradF xk‖ ≤ etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ)) := by
        calc ‖gradF xkp1 - gradF xk‖
            ≤ L * ‖xkp1 - xk‖ := hsmooth.lipschitz xkp1 xk
          _ = L * (etaBar * ‖rsNSGDDir (Pseq k) gBar‖) := by
              rw [hstep, norm_neg, norm_smul, Real.norm_of_nonneg heta]
          _ = etaBar * L * ‖rsNSGDDir (Pseq k) gBar‖ := by ring
          _ ≤ etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (norm_rsNSGDDir_le_of_transpose_mul_self (hP k (Nat.lt_succ_self k)) gBar)
                (mul_nonneg heta hsmooth.nonneg)
      have hih := ih fun m hm ↦ hP m (Nat.lt_succ_of_lt hm)
      push_cast
      linarith

/-- Almost-everywhere iterate gradient-growth bound (`arxiv.tex:2448-2451, 2900-2904`) under
`HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P`. -/
theorem norm_gradF_rsIter_rsNSGDPhi_le {d r BBar : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (x0 : EuclideanSpace ℝ (Fin d)) {etaBar : ℝ} (heta : 0 ≤ etaBar)
    {Ξ : Type*} (gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ} (xiSeq : ℕ → Fin BBar → Ω → Ξ)
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P) (k : ℕ) :
    ∀ᵐ ω ∂P,
      ‖gradF (rsIter x0 etaBar rsNSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k)‖ ≤
        ‖gradF x0‖ + (k : ℝ) * etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ)) := by
  have hae_all : ∀ᵐ ω ∂P,
      ∀ m ∈ (Finset.range k : Set ℕ), (Pseq m ω)ᵀ * Pseq m ω = ((d : ℝ) / (r : ℝ)) • 1 :=
    (ae_ball_iff (Finset.range k).countable_toSet).mpr fun m _ ↦
      ae_transpose_mul_self_of_hasLaw hr1 hr (hP_law m)
  filter_upwards [hae_all] with ω hω
  exact norm_gradF_rsIter_rsNSGDPhi_le_of_transpose_mul_self hsmooth x0 heta gradf
    (fun m j ↦ xiSeq m j ω) k fun m hm ↦ hω m (Finset.mem_range.mpr hm)

end StepAlignmentAndGrowth

/-! ### 3. Main In-Expectation Convergence Bound for RS-NSGD (`Lsmoothrnsgd`) -/

section ExpectationConvergence

private lemma integral_step_disintegrate {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → α} {νstep : Measure α}
    [IsProbabilityMeasure νstep]
    (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_law : ∀ k, ProbabilityTheory.HasLaw (Z k) νstep P) (k : ℕ)
    {f : (Fin k → α) → α → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_int : Integrable (fun ω ↦ f (prefixTuple Z k ω) (Z k ω)) P) :
    Integrable (fun ω ↦ ∫ z, f (prefixTuple Z k ω) z ∂νstep) P ∧
      ∫ ω, f (prefixTuple Z k ω) (Z k ω) ∂P =
        ∫ ω, (∫ z, f (prefixTuple Z k ω) z ∂νstep) ∂P := by
  have hdis := integral_step_eq_integral_prefix (ν := fun _ ↦ νstep)
    hZ_meas hZ_indep hZ_law k hf_meas hf_int
  have hlaw_step := hasLaw_prefixTuple_prod_step (ν := fun _ ↦ νstep)
    hZ_meas hZ_indep hZ_law k
  have hf_prod_int : Integrable (Function.uncurry f) ((P.map (prefixTuple Z k)).prod νstep) := by
    rw [← hlaw_step.map_eq]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hlaw_step.aemeasurable).mpr hf_int
  have hcond_int : Integrable (fun ω ↦ ∫ z, f (prefixTuple Z k ω) z ∂νstep) P :=
    (integrable_map_measure hf_prod_int.integral_prod_left.aestronglyMeasurable
      (measurable_prefixTuple hZ_meas k).aemeasurable).mp hf_prod_int.integral_prod_left
  exact ⟨hcond_int, hdis⟩

private lemma abs_quadForm_rsNSGDDir_le {d r : ℕ} {P : Matrix (Fin d) (Fin r) ℝ}
    (hP : Pᵀ * P = ((d : ℝ) / (r : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ))
    (S : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    open scoped Matrix.Norms.L2Operator in
    |⟪rsNSGDDir P v, S.toEuclideanLin (rsNSGDDir P v)⟫_ℝ| ≤ ‖S‖ * ((d : ℝ) / (r : ℝ)) := by
  open scoped Matrix.Norms.L2Operator in
  have hG : ‖rsNSGDDir P v‖ ≤ Real.sqrt ((d : ℝ) / (r : ℝ)) :=
    norm_rsNSGDDir_le_of_transpose_mul_self hP v
  let SL := LinearMap.toContinuousLinearMap S.toEuclideanLin
  calc |⟪rsNSGDDir P v, S.toEuclideanLin (rsNSGDDir P v)⟫_ℝ|
      ≤ ‖rsNSGDDir P v‖ * (‖S‖ * ‖rsNSGDDir P v‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (SL.le_opNorm _) (norm_nonneg _))
    _ = ‖S‖ * (‖rsNSGDDir P v‖ * ‖rsNSGDDir P v‖) := by ring
    _ ≤ ‖S‖ * (Real.sqrt ((d : ℝ) / (r : ℝ)) * Real.sqrt ((d : ℝ) / (r : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hG hG (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg S)
    _ = ‖S‖ * ((d : ℝ) / (r : ℝ)) := by rw [Real.mul_self_sqrt (by positivity)]

private lemma integral_quadForm_step_le {d r BBar : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0)
    {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgradf_meas : Measurable (Function.uncurry gradf))
    (y : EuclideanSpace ℝ (Fin d)) :
    open scoped Matrix.Norms.L2Operator in
    ∫ z : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ),
      ⟪rsNSGDDir z.1 ((BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf y (z.2 j)),
        S.toEuclideanLin (rsNSGDDir z.1 ((BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf y (z.2 j)))⟫_ℝ
      ∂((haarSubspaceMeasure d r hr).prod (Measure.pi fun _ : Fin BBar ↦ D)) ≤
      ellParam r S * ‖S‖ := by
  open scoped Matrix.Norms.L2Operator in
  let μP : Measure (Matrix (Fin d) (Fin r) ℝ) := haarSubspaceMeasure d r hr
  let μB : Measure (Fin BBar → Ξ) := Measure.pi fun _ : Fin BBar ↦ D
  let gBar : (Fin BBar → Ξ) → EuclideanSpace ℝ (Fin d) :=
    fun batch ↦ (BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf y (batch j)
  have hgBar_meas : Measurable gBar := by
    have hsum : Measurable (fun batch : Fin BBar → Ξ ↦ ∑ j : Fin BBar, gradf y (batch j)) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        hgradf_meas.comp (measurable_const.prodMk (measurable_pi_apply j))
    exact hsum.const_smul (BBar : ℝ)⁻¹
  let SL := LinearMap.toContinuousLinearMap S.toEuclideanLin
  have hdir_meas : Measurable (fun z : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ) ↦
      rsNSGDDir z.1 (gBar z.2)) :=
    measurable_rsNSGDDir measurable_fst (hgBar_meas.comp measurable_snd)
  let f : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ) → ℝ :=
    fun z ↦ ⟪rsNSGDDir z.1 (gBar z.2), S.toEuclideanLin (rsNSGDDir z.1 (gBar z.2))⟫_ℝ
  have hf_meas : Measurable f :=
    continuous_inner.measurable.comp (hdir_meas.prodMk (SL.continuous.measurable.comp hdir_meas))
  have hae_P : ∀ᵐ z ∂(μP.prod μB),
      (z.1)ᵀ * z.1 = ((d : ℝ) / (r : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have hlaw_fst : ProbabilityTheory.HasLaw Prod.fst μP (μP.prod μB) :=
      ⟨measurable_fst.aemeasurable, (measurePreserving_fst (μ := μP) (ν := μB)).map_eq⟩
    exact ae_transpose_mul_self_of_hasLaw hr1 hr hlaw_fst
  have hf_int : Integrable f (μP.prod μB) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable (‖S‖ * ((d : ℝ) / (r : ℝ))) ?_
    filter_upwards [hae_P] with z hz
    rw [Real.norm_eq_abs]
    exact abs_quadForm_rsNSGDDir_le hz S (gBar z.2)
  calc ∫ z, f z ∂(μP.prod μB)
      = ∫ batch, (∫ P, f (P, batch) ∂μP) ∂μB := integral_prod_symm f hf_int
    _ ≤ ∫ _batch, ellParam r S * ‖S‖ ∂μB :=
        integral_mono hf_int.integral_prod_right (integrable_const _) fun batch ↦
          integral_quadForm_rsNSGDDir_le_haarSubspaceMeasure hr1 hr hS hS0 (gBar batch)
    _ = ellParam r S * ‖S‖ := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Theorem `Lsmoothrnsgd` (`app:Lsmoothrnsgd`)** (`arxiv.tex:645-663, 2283-2625`):
in-expectation convergence bound for Randomized Subspace Normalized SGD (RS-NSGD) under lower
boundedness (`ass:lower`), scalar and matrix smoothness (`ass:Lsmooth`), unbiased stochastic
gradients (`ass:unbiased`), and `p`-bounded central moment (`ass:pBCM`). -/
theorem thm_Lsmooth_rsnsgd {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {Lmat : Matrix (Fin d) (Fin d) ℝ}
    (hF : BddBelow (Set.range F))
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmat : HasMatrixSmoothness Lmat F gradF)
    {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)} {p σ : ℝ}
    (hgradf_meas : Measurable (Function.uncurry gradf))
    (hunb : IsUnbiasedGrad gradf gradF D)
    (hpbcm : HasBoundedMomentGrad gradf gradF p σ D)
    (x0 : EuclideanSpace ℝ (Fin d))
    (B q : ℝ) {η : ℝ} (hη : 0 < η) (u : ℝ) {T : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ}
    {xiSeq : ℕ → Fin (minibatchSize B q T) → Ω → Ξ}
    (hP_meas : ∀ k, Measurable (Pseq k)) (hxi_meas : ∀ k j, Measurable (xiSeq k j))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P)
    (hxi_law : ∀ k j, ProbabilityTheory.HasLaw (xiSeq k j) D P)
    (hstep_indep :
      ProbabilityTheory.iIndepFun (fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)) P)
    (hPxi_indep : ∀ k, ProbabilityTheory.IndepFun (Pseq k) (fun ω j ↦ xiSeq k j ω) P)
    (hxi_indep : ∀ k, ProbabilityTheory.iIndepFun (fun j ω ↦ xiSeq k j ω) P) :
    open scoped Matrix.Norms.L2Operator in
    let etaBar : ℝ := η * (T : ℝ) ^ (-u)
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ rsIter x0 etaBar rsNSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
    (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P ≤
      deltaZero F x0 / (tauConst d r * η * (T : ℝ) ^ (1 - u)) +
        η * ellParam r Lmat * ‖Lmat‖ / (2 * tauConst d r * (T : ℝ) ^ u) +
        4 * σ / (max 1 (B * (T : ℝ) ^ q)) ^ ((p - 1) / p) := by
  open scoped Matrix.Norms.L2Operator in
  let BBar : ℕ := minibatchSize B q T
  have hBBar : 1 ≤ BBar := one_le_minibatchSize B q T
  have hBBar_ge : max 1 (B * (T : ℝ) ^ q) ≤ (BBar : ℝ) := max_le_minibatchSize B q T
  let etaBar : ℝ := η * (T : ℝ) ^ (-u)
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ rsIter x0 etaBar rsNSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
  change (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P ≤
    deltaZero F x0 / (tauConst d r * η * (T : ℝ) ^ (1 - u)) +
      η * ellParam r Lmat * ‖Lmat‖ / (2 * tauConst d r * (T : ℝ) ^ u) +
      4 * σ / (max 1 (B * (T : ℝ) ^ q)) ^ ((p - 1) / p)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hetaBar_pos : 0 < etaBar := mul_pos hη (Real.rpow_pos_of_pos hT_pos (-u))
  have htau_pos : 0 < tauConst d r :=
    lt_of_lt_of_le (by positivity) (inv_sqrt_two_le_tauConst hr1 hr)
  have hpbcm' := hasBoundedMomentGrad_iff.mp hpbcm
  have hp1 : 1 < p := hpbcm'.1
  have hσ0 : 0 ≤ σ := hpbcm'.2.2.1
  let gBarFn : EuclideanSpace ℝ (Fin d) → (Fin BBar → Ξ) → EuclideanSpace ℝ (Fin d) :=
    fun y batch ↦ (BBar : ℝ)⁻¹ • ∑ j : Fin BBar, gradf y (batch j)
  have hgBarFn_meas : Measurable (Function.uncurry gBarFn) := by
    have hsum : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin BBar → Ξ) ↦
        ∑ j : Fin BBar, gradf q.1 (q.2 j)) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        hgradf_meas.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    exact hsum.const_smul (BBar : ℝ)⁻¹
  let G : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ rsNSGDDir (Pseq k ω) (gBarFn (x k ω) (fun j ↦ xiSeq k j ω))
  have hstep_eq (k : ℕ) (ω : Ω) : x (k + 1) ω - x k ω = -(etaBar • G k ω) := by
    dsimp only [x, G, gBarFn]
    rw [rsIter_rsNSGDPhi_succ, sub_sub_cancel_left]
  have htele_pt (ω : Ω) :
      etaBar * ∑ k ∈ Finset.range T, ⟪gradF (x k ω), G k ω⟫_ℝ ≤
        deltaZero F x0 +
          ∑ k ∈ Finset.range T,
            (etaBar ^ 2 / 2) * ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ := by
    have hstep_le (k : ℕ) :
        etaBar * ⟪gradF (x k ω), G k ω⟫_ℝ ≤
          (F (x k ω) - F (x (k + 1) ω)) +
            (etaBar ^ 2 / 2) * ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ := by
      have hm := hmat.apply_sub_le (x k ω) (x (k + 1) ω)
      rw [hstep_eq k ω, inner_neg_right, inner_smul_right, map_neg, map_smul,
        inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, neg_neg] at hm
      linarith
    have hsum_le : ∑ k ∈ Finset.range T, (etaBar * ⟪gradF (x k ω), G k ω⟫_ℝ) ≤
        ∑ k ∈ Finset.range T,
          ((F (x k ω) - F (x (k + 1) ω)) +
            (etaBar ^ 2 / 2) * ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ) :=
      Finset.sum_le_sum fun k _ ↦ hstep_le k
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ F (x k ω)) T]
      at hsum_le
    have hx0_eq : x 0 ω = x0 := rsIter_zero _ _ _ _ _ _
    rw [hx0_eq] at hsum_le
    linarith [sub_le_deltaZero hF x0 (x T ω)]
  let Z : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ) :=
    fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)
  let νstep : Measure (Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)) :=
    (haarSubspaceMeasure d r hr).prod (Measure.pi fun _ : Fin BBar ↦ D)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    (hP_meas k).prodMk (measurable_pi_iff.mpr fun j ↦ hxi_meas k j)
  have hZ_law : ∀ k, ProbabilityTheory.HasLaw (Z k) νstep P :=
    hasLaw_step_haar_minibatch hr hP_meas hxi_meas hP_law hxi_law hPxi_indep hxi_indep
  let xPref (k : ℕ) := rsIterPrefix (r := r) (BBar := BBar) x0 etaBar rsNSGDPhi gradf k
  have hxPref_meas (k : ℕ) : Measurable (xPref k) :=
    measurable_rsIterPrefix (r := r) (BBar := BBar) x0 etaBar measurable_rsNSGDPhi hgradf_meas k
  have hxPref_eq (k : ℕ) (ω : Ω) : xPref k (prefixTuple Z k ω) = x k ω :=
    rsIterPrefix_prefixTuple_eq x0 etaBar rsNSGDPhi gradf Pseq xiSeq k ω
  have hx_meas (k : ℕ) : Measurable (x k) :=
    measurable_rsIter x0 etaBar measurable_rsNSGDPhi hgradf_meas hP_meas hxi_meas k
  have hgradF_meas : Measurable gradF := hsmooth.continuous_grad.measurable
  let LmatCLM := LinearMap.toContinuousLinearMap Lmat.toEuclideanLin
  have hG_meas (k : ℕ) : Measurable (G k) := by
    have hgB : Measurable (fun ω ↦ gBarFn (x k ω) (fun j ↦ xiSeq k j ω)) :=
      hgBarFn_meas.comp ((hx_meas k).prodMk (measurable_pi_iff.mpr fun j ↦ hxi_meas k j))
    exact measurable_rsNSGDDir (hP_meas k) hgB
  have hgradFx_int (k : ℕ) : Integrable (fun ω ↦ ‖gradF (x k ω)‖) P := by
    refine Integrable.of_bound (hgradF_meas.comp (hx_meas k)).norm.aestronglyMeasurable
      (‖gradF x0‖ + (k : ℝ) * etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ))) ?_
    filter_upwards [norm_gradF_rsIter_rsNSGDPhi_le hr1 hr hsmooth x0 hetaBar_pos.le gradf
      xiSeq hP_law k] with ω hω
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hquad_int (k : ℕ) : Integrable (fun ω ↦ ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ) P := by
    have hm : Measurable (fun ω ↦ ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ) :=
      continuous_inner.measurable.comp
        ((hG_meas k).prodMk (LmatCLM.continuous.measurable.comp (hG_meas k)))
    refine Integrable.of_bound hm.aestronglyMeasurable (‖Lmat‖ * ((d : ℝ) / (r : ℝ))) ?_
    filter_upwards [ae_transpose_mul_self_of_hasLaw hr1 hr (hP_law k)] with ω hω
    rw [Real.norm_eq_abs]
    exact abs_quadForm_rsNSGDDir_le hω Lmat _
  have hinner_int (k : ℕ) : Integrable (fun ω ↦ ⟪gradF (x k ω), G k ω⟫_ℝ) P := by
    have hm : Measurable (fun ω ↦ ⟪gradF (x k ω), G k ω⟫_ℝ) :=
      continuous_inner.measurable.comp ((hgradF_meas.comp (hx_meas k)).prodMk (hG_meas k))
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((‖gradF x0‖ + (k : ℝ) * etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ))) *
        Real.sqrt ((d : ℝ) / (r : ℝ))) ?_
    filter_upwards [ae_transpose_mul_self_of_hasLaw hr1 hr (hP_law k),
      norm_gradF_rsIter_rsNSGDPhi_le hr1 hr hsmooth x0 hetaBar_pos.le gradf xiSeq hP_law k]
      with ω hPω hgω
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hgω (norm_rsNSGDDir_le_of_transpose_mul_self hPω _) (norm_nonneg _)
        (le_trans (norm_nonneg _) hgω))
  let fQuad (k : ℕ)
      (h : Fin k → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ))
      (z : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)) : ℝ :=
    let dir := rsNSGDDir z.1 (gBarFn (xPref k h) z.2)
    ⟪dir, Lmat.toEuclideanLin dir⟫_ℝ
  let fInner (k : ℕ)
      (h : Fin k → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ))
      (z : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)) : ℝ :=
    ⟪gradF (xPref k h), rsNSGDDir z.1 (gBarFn (xPref k h) z.2)⟫_ℝ
  have hdir_uncurry_meas (k : ℕ) :
      Measurable (fun p : (Fin k → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)) ×
          (Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)) ↦
        rsNSGDDir p.2.1 (gBarFn (xPref k p.1) p.2.2)) :=
    measurable_rsNSGDDir (measurable_fst.comp measurable_snd)
      (hgBarFn_meas.comp (((hxPref_meas k).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))
  have hfQuad_meas (k : ℕ) : Measurable (Function.uncurry (fQuad k)) :=
    continuous_inner.measurable.comp
      ((hdir_uncurry_meas k).prodMk (LmatCLM.continuous.measurable.comp (hdir_uncurry_meas k)))
  have hfInner_meas (k : ℕ) : Measurable (Function.uncurry (fInner k)) :=
    continuous_inner.measurable.comp
      ((hgradF_meas.comp ((hxPref_meas k).comp measurable_fst)).prodMk (hdir_uncurry_meas k))
  have hfQuad_apply (k : ℕ) (ω : Ω) :
      fQuad k (prefixTuple Z k ω) (Z k ω) = ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ := by
    dsimp only [fQuad, G, Z]
    rw [hxPref_eq k ω]
  have hfInner_apply (k : ℕ) (ω : Ω) :
      fInner k (prefixTuple Z k ω) (Z k ω) = ⟪gradF (x k ω), G k ω⟫_ℝ := by
    dsimp only [fInner, G, Z]
    rw [hxPref_eq k ω]
  have hquad_exp_le (k : ℕ) :
      ∫ ω, ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ ∂P ≤ ellParam r Lmat * ‖Lmat‖ := by
    have hfQ_int : Integrable (fun ω ↦ fQuad k (prefixTuple Z k ω) (Z k ω)) P :=
      (integrable_congr (ae_of_all P (hfQuad_apply k))).mpr (hquad_int k)
    obtain ⟨hcond_int, hdis⟩ :=
      integral_step_disintegrate hZ_meas hstep_indep hZ_law k (hfQuad_meas k) hfQ_int
    calc ∫ ω, ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ ∂P
        = ∫ ω, fQuad k (prefixTuple Z k ω) (Z k ω) ∂P :=
          integral_congr_ae (ae_of_all P fun ω ↦ (hfQuad_apply k ω).symm)
      _ = ∫ ω, (∫ z, fQuad k (prefixTuple Z k ω) z ∂νstep) ∂P := hdis
      _ ≤ ∫ _ω, ellParam r Lmat * ‖Lmat‖ ∂P :=
          integral_mono hcond_int (integrable_const _) fun ω ↦
            integral_quadForm_step_le hr1 hr hmat.posSemidef hmat.ne_zero hgradf_meas
              (xPref k (prefixTuple Z k ω))
      _ = ellParam r Lmat * ‖Lmat‖ := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  let noiseBnd : ℝ := 4 * σ / (BBar : ℝ) ^ ((p - 1) / p)
  have hinner_exp_ge (k : ℕ) :
      tauConst d r * ((∫ ω, ‖gradF (x k ω)‖ ∂P) - noiseBnd) ≤
        ∫ ω, ⟪gradF (x k ω), G k ω⟫_ℝ ∂P := by
    have hfI_int : Integrable (fun ω ↦ fInner k (prefixTuple Z k ω) (Z k ω)) P :=
      (integrable_congr (ae_of_all P (hfInner_apply k))).mpr (hinner_int k)
    obtain ⟨hcond_int, hdis⟩ :=
      integral_step_disintegrate hZ_meas hstep_indep hZ_law k (hfInner_meas k) hfI_int
    have hlb_int : Integrable (fun ω ↦ tauConst d r * (‖gradF (x k ω)‖ - noiseBnd)) P :=
      ((hgradFx_int k).sub (integrable_const noiseBnd)).const_mul (tauConst d r)
    calc tauConst d r * ((∫ ω, ‖gradF (x k ω)‖ ∂P) - noiseBnd)
        = ∫ ω, tauConst d r * (‖gradF (x k ω)‖ - noiseBnd) ∂P := by
          rw [integral_const_mul, integral_sub (hgradFx_int k) (integrable_const _),
            integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ ω, (∫ z, fInner k (prefixTuple Z k ω) z ∂νstep) ∂P := by
          refine integral_mono hlb_int hcond_int fun ω ↦ ?_
          dsimp only [fInner, gBarFn, noiseBnd]
          rw [hxPref_eq k ω]
          exact integral_inner_rsNSGDDir_minibatch_ge hr1 hr hBBar hgradf_meas hunb hpbcm (x k ω)
      _ = ∫ ω, fInner k (prefixTuple Z k ω) (Z k ω) ∂P := hdis.symm
      _ = ∫ ω, ⟪gradF (x k ω), G k ω⟫_ℝ ∂P := integral_congr_ae (ae_of_all P (hfInner_apply k))
  have htele_exp :
      etaBar * ∑ k ∈ Finset.range T, ∫ ω, ⟪gradF (x k ω), G k ω⟫_ℝ ∂P ≤
        deltaZero F x0 + (T : ℝ) * ((etaBar ^ 2 / 2) * (ellParam r Lmat * ‖Lmat‖)) := by
    have hlhs_int : Integrable
        (fun ω ↦ etaBar * ∑ k ∈ Finset.range T, ⟪gradF (x k ω), G k ω⟫_ℝ) P :=
      (integrable_finsetSum (Finset.range T) fun k _ ↦ hinner_int k).const_mul etaBar
    have hrhs_int : Integrable (fun ω ↦ deltaZero F x0 +
        ∑ k ∈ Finset.range T, (etaBar ^ 2 / 2) * ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ) P :=
      (integrable_const _).add
        (integrable_finsetSum (Finset.range T) fun k _ ↦ (hquad_int k).const_mul _)
    have hint_le := integral_mono hlhs_int hrhs_int htele_pt
    rw [integral_const_mul, integral_finsetSum (Finset.range T) fun k _ ↦ hinner_int k,
      integral_add (integrable_const _)
        (integrable_finsetSum (Finset.range T) fun k _ ↦ (hquad_int k).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum (Finset.range T) fun k _ ↦ (hquad_int k).const_mul _] at hint_le
    have hsum_quad :
        ∑ k ∈ Finset.range T, ∫ ω, (etaBar ^ 2 / 2) * ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ ∂P ≤
          (T : ℝ) * ((etaBar ^ 2 / 2) * (ellParam r Lmat * ‖Lmat‖)) := by
      calc ∑ k ∈ Finset.range T,
              ∫ ω, (etaBar ^ 2 / 2) * ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ ∂P
          = ∑ k ∈ Finset.range T,
              (etaBar ^ 2 / 2) * ∫ ω, ⟪G k ω, Lmat.toEuclideanLin (G k ω)⟫_ℝ ∂P :=
            Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
        _ ≤ ∑ _k ∈ Finset.range T, (etaBar ^ 2 / 2) * (ellParam r Lmat * ‖Lmat‖) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hquad_exp_le k) (by positivity)
        _ = (T : ℝ) * ((etaBar ^ 2 / 2) * (ellParam r Lmat * ‖Lmat‖)) := by simp
    linarith
  have hsum_inner_ge :
      etaBar * tauConst d r *
          ((∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P) - (T : ℝ) * noiseBnd) ≤
        etaBar * ∑ k ∈ Finset.range T, ∫ ω, ⟪gradF (x k ω), G k ω⟫_ℝ ∂P := by
    have hsum1 :
        ∑ k ∈ Finset.range T, tauConst d r * ((∫ ω, ‖gradF (x k ω)‖ ∂P) - noiseBnd) ≤
          ∑ k ∈ Finset.range T, ∫ ω, ⟪gradF (x k ω), G k ω⟫_ℝ ∂P :=
      Finset.sum_le_sum fun k _ ↦ hinner_exp_ge k
    have hrew :
        ∑ k ∈ Finset.range T, tauConst d r * ((∫ ω, ‖gradF (x k ω)‖ ∂P) - noiseBnd) =
          tauConst d r *
            ((∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P) - (T : ℝ) * noiseBnd) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hrew] at hsum1
    have hm := mul_le_mul_of_nonneg_left hsum1 hetaBar_pos.le
    linarith
  have hcomb :
      etaBar * tauConst d r *
          ((∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P) - (T : ℝ) * noiseBnd) ≤
        deltaZero F x0 + (T : ℝ) * ((etaBar ^ 2 / 2) * (ellParam r Lmat * ‖Lmat‖)) :=
    hsum_inner_ge.trans htele_exp
  have hpre_subst :
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P ≤
        deltaZero F x0 / (tauConst d r * etaBar * (T : ℝ)) +
          etaBar * ellParam r Lmat * ‖Lmat‖ / (2 * tauConst d r) + noiseBnd := by
    have hden_pos : 0 < etaBar * tauConst d r * (T : ℝ) := by positivity
    rw [← sub_le_iff_le_add]
    have hlhs_eq :
        ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P - noiseBnd) *
          (etaBar * tauConst d r * (T : ℝ)) =
        etaBar * tauConst d r *
          ((∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P) - (T : ℝ) * noiseBnd) := by
      field_simp [hT_pos.ne']
    have hdiv := (le_div_iff₀ hden_pos).mpr (hlhs_eq.trans_le hcomb)
    have halg :
        (deltaZero F x0 + (T : ℝ) * ((etaBar ^ 2 / 2) * (ellParam r Lmat * ‖Lmat‖))) /
            (etaBar * tauConst d r * (T : ℝ)) =
          deltaZero F x0 / (tauConst d r * etaBar * (T : ℝ)) +
            etaBar * ellParam r Lmat * ‖Lmat‖ / (2 * tauConst d r) := by
      field_simp [hetaBar_pos.ne', htau_pos.ne', hT_pos.ne']
    rwa [halg] at hdiv
  have hterm1 :
      deltaZero F x0 / (tauConst d r * etaBar * (T : ℝ)) =
        deltaZero F x0 / (tauConst d r * η * (T : ℝ) ^ (1 - u)) := by
    congr 1
    dsimp only [etaBar]
    have hpow : (T : ℝ) ^ (-u) * (T : ℝ) = (T : ℝ) ^ (1 - u) := by
      conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos]
      congr 1
      ring
    calc tauConst d r * (η * (T : ℝ) ^ (-u)) * (T : ℝ)
        = tauConst d r * η * ((T : ℝ) ^ (-u) * (T : ℝ)) := by ring
      _ = tauConst d r * η * (T : ℝ) ^ (1 - u) := by rw [hpow]
  have hterm2 :
      etaBar * ellParam r Lmat * ‖Lmat‖ / (2 * tauConst d r) =
        η * ellParam r Lmat * ‖Lmat‖ / (2 * tauConst d r * (T : ℝ) ^ u) := by
    dsimp only [etaBar]
    rw [Real.rpow_neg hT_pos.le]
    field_simp [(Real.rpow_pos_of_pos hT_pos u).ne', htau_pos.ne']
  have hterm3 : noiseBnd ≤ 4 * σ / (max 1 (B * (T : ℝ) ^ q)) ^ ((p - 1) / p) := by
    dsimp only [noiseBnd]
    have hmax_pos : 0 < max 1 (B * (T : ℝ) ^ q) :=
      zero_lt_one.trans_le (le_max_left 1 _)
    have hexp_nn : 0 ≤ (p - 1) / p :=
      div_nonneg (sub_nonneg.mpr hp1.le) (zero_lt_one.trans hp1).le
    exact div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos hmax_pos _)
      (Real.rpow_le_rpow hmax_pos.le hBBar_ge hexp_nn)
  rw [hterm1, hterm2] at hpre_subst
  linarith

end ExpectationConvergence

end Papers.arxiv_2601_20399

end
