module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.ThmKRelativeProduct

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Van der Corput and Weighted Kronecker Averages for Generic Pairs

This module establishes the first half of the proof of Lemma 2.15
(`sections/thmK.tex`, lines 683–755) of Shisheng Li and Yong Su,
*Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`), proved
unconditionally under standard Lean axioms:

1. The finite-window van der Corput inequality `vdc_estimate`, uniform across all unit-modulus
   multiplicative characters `ψ : Γ → ℂ`.
2. Weighted Haar `L²` estimates (`integral_norm_weighted_avg_sq_le`, `integral_weighted_avg_le`)
   and trigonometric-polynomial convergence (`tendsto_trig_weighted`) on
   `AbelianKroneckerGroup α`.
3. `L²` stability of Koopman self-correlations (`norm_koopmanCorr_sub_le`), uniform character-
   twisted van der Corput decay along generic orbits (`eventually_twisted_avg_le`), and the
   unconditional weighted Kronecker `L²` limit (`tendsto_weighted_l2`).

## Main declarations

* `Papers.arxiv_2610_39637.vdc_estimate`: character-uniform van der Corput bound.
* `Papers.arxiv_2610_39637.integral_weighted_avg_le`: Parseval bound for character-weighted
  rotation averages on `AbelianKroneckerGroup α`.
* `Papers.arxiv_2610_39637.tendsto_trig_weighted`: `L²` convergence of weighted averages with
  trigonometric-polynomial weights.
* `Papers.arxiv_2610_39637.eventually_twisted_avg_le`: uniform decay of character-twisted
  orbit averages when Koopman correlations approximate a weakly mixing observable.
* `Papers.arxiv_2610_39637.tendsto_weighted_l2`: unconditional `L²(abelianKroneckerHaar α)`
  convergence of `𝔼_{γ ∈ Φ_N} f(γ +ᵥ y₀) G(z + α(γ))`.

## Source correspondence

* `sections/thmK.tex`:
  * Proof of Lemma 2.15, trigonometric part `f'` (lines 709–721):
    `tendsto_trig_weighted`.
  * Proof of Lemma 2.15, van der Corput & weakly mixing part `f''`
    (lines 723–754): `vdc_estimate`, `norm_koopmanCorr_sub_le`, `eventually_twisted_avg_le`,
    `integral_weighted_avg_le`, `tendsto_weighted_l2`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Character-uniform van der Corput inequality -/

section VdC

/-- Van der Corput inequality uniform in the character `ψ : Γ → ℂ`:
`‖𝔼_{γ ∈ F} u(γ) ψ(γ)‖² ≤ 𝔼_{h, h' ∈ H} ‖𝔼_{γ ∈ F} u(γ + h) conj(u(γ + h'))‖ + 2 B ε + ε²`,
where `ε = 2 B ∑_{h ∈ H} |F \ (h + F)| / |F|` is independent of `ψ`. -/
theorem vdc_estimate {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] (F H : Finset Γ)
    (hF : F.Nonempty) (hH : H.Nonempty) (u ψ : Γ → ℂ) {B : ℝ} (hB : ∀ γ, ‖u γ‖ ≤ B)
    (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (hψ1 : ∀ a, ‖ψ a‖ = 1) :
    ‖folnerSumAvg F (fun γ ↦ u γ * ψ γ)‖ ^ 2 ≤
      (folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦
        ‖folnerSumAvg F fun γ ↦ u (γ + h) * conj (u (γ + h'))‖) +
        (2 * B * (2 * B * ∑ h ∈ H, ((F \ F.image (h + ·)).card : ℝ) / F.card) +
          (2 * B * ∑ h ∈ H, ((F \ F.image (h + ·)).card : ℝ) / F.card) ^ 2) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set v : Γ → ℂ := fun γ ↦ u γ * ψ γ with hv
  have hvB : ∀ γ, ‖v γ‖ ≤ B := fun γ ↦ by
    rw [hv, norm_mul, hψ1, mul_one]; exact hB γ
  set e : ℝ := 2 * B * ∑ h ∈ H, ((F \ F.image (h + ·)).card : ℝ) / F.card with he
  set A : ℂ := folnerSumAvg F fun γ ↦ folnerSumAvg H fun h ↦ v (γ + h) with hA
  have hshift : ‖folnerSumAvg F v - A‖ ≤ e := by
    have e1 : A = folnerSumAvg H fun h ↦ folnerSumAvg F fun γ ↦ v (h + γ) := by
      rw [hA]
      simp only [folnerSumAvg_def, ← Finset.smul_sum]
      rw [Finset.sum_comm, smul_comm]
      exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun h _ ↦
        Finset.sum_congr rfl fun γ _ ↦ by rw [add_comm]))
    have e2 : folnerSumAvg F v = folnerSumAvg H fun _ ↦ folnerSumAvg F v :=
      (folnerSumAvg_const hH _).symm
    rw [e1, e2, ← folnerSumAvg_sub]
    refine (norm_folnerSumAvg_le_folnerSumAvg_norm _ _).trans ?_
    calc (folnerSumAvg H fun h ↦ ‖folnerSumAvg F v - folnerSumAvg F fun γ ↦ v (h + γ)‖)
        ≤ folnerSumAvg H fun h ↦ 2 * B * (((F \ F.image (h + ·)).card : ℝ) / F.card) :=
          folnerSumAvg_mono fun h _ ↦ by
            rw [norm_sub_rev]
            exact norm_folnerSumAvg_shift_sub_le F hF v hvB h
      _ ≤ e := by
          simp only [folnerSumAvg_def, smul_eq_mul, he, ← Finset.mul_sum]
          rw [← mul_assoc, mul_comm _ (2 * B), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hs : 0 ≤ ∑ h ∈ H, ((F \ F.image (h + ·)).card : ℝ) / F.card :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          calc (H.card : ℝ)⁻¹ * ∑ h ∈ H, ((F \ F.image (h + ·)).card : ℝ) / F.card
              ≤ 1 * ∑ h ∈ H, ((F \ F.image (h + ·)).card : ℝ) / F.card :=
                mul_le_mul_of_nonneg_right
                  (inv_le_one_of_one_le₀ (by exact_mod_cast hH.card_pos)) hs
            _ = _ := one_mul _
  have hAsq : ‖A‖ ^ 2 ≤ folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦
      ‖folnerSumAvg F fun γ ↦ u (γ + h) * conj (u (γ + h'))‖ := by
    refine (norm_folnerSumAvg_sq_le F _).trans ?_
    have hexp : ∀ γ, ‖folnerSumAvg H fun h ↦ v (γ + h)‖ ^ 2 =
        (folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦ v (γ + h) * conj (v (γ + h'))).re := by
      intro γ
      rw [← Complex.ofReal_re (‖folnerSumAvg H fun h ↦ v (γ + h)‖ ^ 2), Complex.ofReal_pow,
        ← Complex.mul_conj', folnerSumAvg_mul_conj_folnerSumAvg]
    simp only [hexp]
    have hre : ∀ G : Γ → ℂ, (folnerSumAvg F fun γ ↦ (G γ).re) = (folnerSumAvg F G).re :=
      fun G ↦ by simp [folnerSumAvg_def, Complex.re_sum]
    rw [hre]
    have hswap :
        (folnerSumAvg F fun γ ↦ folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦
          v (γ + h) * conj (v (γ + h'))) =
          folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦ ψ h * conj (ψ h') *
            folnerSumAvg F fun γ ↦ u (γ + h) * conj (u (γ + h')) := by
      simp only [folnerSumAvg_def, Finset.smul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h' _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [hv, hψ, map_mul]
      have hψγ : ψ γ * conj (ψ γ) = 1 := by rw [Complex.mul_conj', hψ1]; simp
      simp only [Complex.real_smul]
      linear_combination (↑(F.card : ℝ)⁻¹ * ↑(H.card : ℝ)⁻¹ * ↑(H.card : ℝ)⁻¹ * u (γ + h) *
        conj (u (γ + h')) * ψ h * conj (ψ h')) * hψγ
    rw [hswap]
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_folnerSumAvg_le_folnerSumAvg_norm _ _).trans (folnerSumAvg_mono fun h _ ↦ ?_)
    refine (norm_folnerSumAvg_le_folnerSumAvg_norm _ _).trans (folnerSumAvg_mono fun h' _ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, hψ1, hψ1, one_mul, one_mul]
  have hAB : ‖A‖ ≤ B :=
    norm_folnerSumAvg_le_bound _
      (fun γ _ ↦ norm_folnerSumAvg_le_bound _ (fun _ _ ↦ hvB _) hB0) hB0
  have h1 : ‖folnerSumAvg F v‖ ≤ ‖A‖ + e := by
    have hsub := norm_sub_norm_le (folnerSumAvg F v) A
    linarith
  have he0 : 0 ≤ e := by
    simp only [he]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  calc ‖folnerSumAvg F v‖ ^ 2 ≤ (‖A‖ + e) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖A‖ ^ 2 + 2 * ‖A‖ * e + e ^ 2 := by ring
    _ ≤ _ := by nlinarith [norm_nonneg A]

end VdC

/-! ### 2. Weighted averages on `AbelianKroneckerGroup α` -/

section Weighted

variable {Γ : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus}

private lemma integral_folnerSumAvg_comp_add {φ : AbelianKroneckerGroup α → ℝ}
    (hφ : Integrable φ (abelianKroneckerHaar α)) {F : Finset Γ} (hF : F.Nonempty) :
    ∫ z, folnerSumAvg F (fun γ ↦ φ (z + abelianKroneckerHom α γ)) ∂abelianKroneckerHaar α =
      ∫ z, φ z ∂abelianKroneckerHaar α := by
  have hshift : ∀ γ : Γ, Integrable (fun z ↦ φ (z + abelianKroneckerHom α γ))
      (abelianKroneckerHaar α) := fun γ ↦ by
    have hmap : (abelianKroneckerHaar α).map (· + abelianKroneckerHom α γ) =
        abelianKroneckerHaar α := map_add_right_abelianKroneckerHaar α _
    have haesm := hφ.aestronglyMeasurable
    have hφ' := hφ
    rw [← hmap] at haesm hφ'
    exact (integrable_map_measure haesm (measurable_add_const _).aemeasurable).mp hφ'
  simp only [folnerSumAvg_def, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ fun γ _ ↦ hshift γ]
  simp only [integral_add_right_abelianKroneckerHaar α φ]
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hF.card_pos.ne'), one_mul]

/-- Mean-square bound `∫ ‖𝔼_F w(γ) H(z + α(γ))‖² dm_K ≤ B² ∫ ‖H‖² dm_K` for weights `‖w‖ ≤ B`. -/
theorem integral_norm_weighted_avg_sq_le {H : AbelianKroneckerGroup α → ℂ}
    (hH : IsBoundedMeasurable H) (F : Finset Γ) (w : Γ → ℂ) {B : ℝ} (hB : ∀ γ, ‖w γ‖ ≤ B) :
    ∫ z, ‖folnerSumAvg F (fun γ ↦ w γ * H (z + abelianKroneckerHom α γ))‖ ^ 2
        ∂abelianKroneckerHaar α ≤
      B ^ 2 * ∫ z, ‖H z‖ ^ 2 ∂abelianKroneckerHaar α := by
  have hH2 : Integrable (fun z ↦ ‖H z‖ ^ 2) (abelianKroneckerHaar α) :=
    (memLp_two_iff_integrable_sq_norm hH.meas.aestronglyMeasurable).mp (hH.memLp 2)
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp only [folnerSumAvg_def, Finset.sum_empty, smul_zero, norm_zero]
    norm_num
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hH2γ : ∀ γ : Γ,
      Integrable (fun z ↦ ‖H (z + abelianKroneckerHom α γ)‖ ^ 2) (abelianKroneckerHaar α) :=
    fun γ ↦ by
      have hbγ := hH.comp (measurable_add_const (abelianKroneckerHom α γ))
      exact (memLp_two_iff_integrable_sq_norm hbγ.meas.aestronglyMeasurable).mp (hbγ.memLp 2)
  have hint : Integrable
      (fun z ↦ folnerSumAvg F fun γ ↦ B ^ 2 * ‖H (z + abelianKroneckerHom α γ)‖ ^ 2)
      (abelianKroneckerHaar α) := by
    simp only [folnerSumAvg_def, smul_eq_mul]
    exact (integrable_finsetSum _ fun γ _ ↦ (hH2γ γ).const_mul _).const_mul _
  calc ∫ z, ‖folnerSumAvg F (fun γ ↦ w γ * H (z + abelianKroneckerHom α γ))‖ ^ 2
          ∂abelianKroneckerHaar α
      ≤ ∫ z, (folnerSumAvg F fun γ ↦ B ^ 2 * ‖H (z + abelianKroneckerHom α γ)‖ ^ 2)
          ∂abelianKroneckerHaar α := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hint
          (.of_forall fun z ↦ ?_)
        refine (norm_folnerSumAvg_sq_le F _).trans (folnerSumAvg_mono fun γ _ ↦ ?_)
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB γ) 2)
          (by positivity)
    _ = B ^ 2 * ∫ z, ‖H z‖ ^ 2 ∂abelianKroneckerHaar α := by
        rw [integral_folnerSumAvg_comp_add (hH2.const_mul (B ^ 2)) hF, integral_const_mul]

/-- Parseval bound on `AbelianKroneckerGroup α`: if all character-weighted averages satisfy
`‖𝔼_F w(γ) χ(α(γ))‖² ≤ M`, then `∫ ‖𝔼_F w(γ) G(z + α(γ))‖² dm_K ≤ 4 M ∫ ‖G‖² dm_K`. -/
theorem integral_weighted_avg_le {G : AbelianKroneckerGroup α → ℂ}
    (hG : IsBoundedMeasurable G) (F : Finset Γ) (w : Γ → ℂ) {B : ℝ} (hB : ∀ γ, ‖w γ‖ ≤ B)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ χ ∈ kroneckerCharSet α,
      ‖folnerSumAvg F (fun γ ↦ w γ * χ (abelianKroneckerHom α γ))‖ ^ 2 ≤ M) :
    ∫ z, ‖folnerSumAvg F (fun γ ↦ w γ * G (z + abelianKroneckerHom α γ))‖ ^ 2
        ∂abelianKroneckerHaar α ≤
      4 * M * ∫ z, ‖G z‖ ^ 2 ∂abelianKroneckerHaar α := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / (2 * B ^ 2 + 4 * M + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨Q, hQtrig, hGQ⟩ := exists_isTrigPoly_l2_approx hG hδ0
  rcases isTrigPoly_iff.mp hQtrig with ⟨t, b, ht, rfl⟩
  have hQb : IsBoundedMeasurable fun z ↦ ∑ χ ∈ t, b χ * χ z := hQtrig.isBoundedMeasurable
  have hGQb : IsBoundedMeasurable fun z ↦ G z - ∑ χ ∈ t, b χ * χ z := hG.sub hQb
  have hχb : ∀ χ ∈ t, IsBoundedMeasurable fun z : AbelianKroneckerGroup α ↦ χ z := fun χ _ ↦
    IsBoundedMeasurable.of_continuous χ
  have hsplit : ∀ z, folnerSumAvg F (fun γ ↦ w γ * G (z + abelianKroneckerHom α γ)) =
      folnerSumAvg F
        (fun γ ↦ w γ *
          (G (z + abelianKroneckerHom α γ) - ∑ χ ∈ t, b χ * χ (z + abelianKroneckerHom α γ))) +
        ∑ χ ∈ t, (b χ * folnerSumAvg F (fun γ ↦ w γ * χ (abelianKroneckerHom α γ))) * χ z := by
    intro z
    have hfun : (fun γ ↦ w γ * G (z + abelianKroneckerHom α γ)) = fun γ ↦
        w γ * (G (z + abelianKroneckerHom α γ) -
          ∑ χ ∈ t, b χ * χ (z + abelianKroneckerHom α γ)) +
          w γ * ∑ χ ∈ t, b χ * χ (z + abelianKroneckerHom α γ) := by
      funext γ; ring
    rw [hfun, folnerSumAvg_add]
    congr 1
    simp only [folnerSumAvg_def, Finset.mul_sum, Finset.smul_sum, Finset.sum_mul,
      Complex.real_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ hχ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [kroneckerCharSet_map_add (ht hχ)]
    ring
  have hm1 : IsBoundedMeasurable fun z ↦ folnerSumAvg F
      (fun γ ↦ w γ *
        (G (z + abelianKroneckerHom α γ) - ∑ χ ∈ t, b χ * χ (z + abelianKroneckerHom α γ))) :=
    IsBoundedMeasurable.folnerSumAvg F fun γ _ ↦
      (IsBoundedMeasurable.const (w γ)).mul (hGQb.comp (measurable_add_const _))
  have hm2 : IsBoundedMeasurable fun z ↦
      ∑ χ ∈ t, (b χ * folnerSumAvg F (fun γ ↦ w γ * χ (abelianKroneckerHom α γ))) * χ z :=
    IsBoundedMeasurable.sum t fun χ hχ ↦ (IsBoundedMeasurable.const _).mul (hχb χ hχ)
  have h1 := integral_norm_add_sq_le (μ := abelianKroneckerHaar α) (hm1.memLp 2) (hm2.memLp 2)
  simp only [← hsplit] at h1
  have h2 := integral_norm_weighted_avg_sq_le hGQb F w hB
  have h3 : ∫ z, ‖∑ χ ∈ t,
        (b χ * folnerSumAvg F (fun γ ↦ w γ * χ (abelianKroneckerHom α γ))) * χ z‖ ^ 2
        ∂abelianKroneckerHaar α ≤
      M * ∫ z, ‖∑ χ ∈ t, b χ * χ z‖ ^ 2 ∂abelianKroneckerHaar α := by
    rw [integral_norm_sum_kroneckerCharSet_sq ht, integral_norm_sum_kroneckerCharSet_sq ht,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun χ hχ ↦ ?_
    rw [norm_mul, mul_pow, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM χ (ht hχ)) (by positivity)
  have h4 : ∫ z, ‖∑ χ ∈ t, b χ * χ z‖ ^ 2 ∂abelianKroneckerHaar α ≤
      2 * ∫ z, ‖G z‖ ^ 2 ∂abelianKroneckerHaar α + 2 * δ := by
    have hadd :=
      integral_norm_add_sq_le (μ := abelianKroneckerHaar α) (hG.memLp 2) ((hGQb.memLp 2).neg)
    have e2 : (∫ y, ‖G y + -(G y - ∑ χ ∈ t, b χ * χ y)‖ ^ 2 ∂abelianKroneckerHaar α) =
        ∫ z, ‖∑ χ ∈ t, b χ * χ z‖ ^ 2 ∂abelianKroneckerHaar α := by
      congr 1; funext y; congr 2; ring
    simp only [Pi.neg_apply, norm_neg] at hadd
    rw [e2] at hadd
    linarith [hGQ.le]
  have hGQ' : ∫ z, ‖G z - ∑ χ ∈ t, b χ * χ z‖ ^ 2 ∂abelianKroneckerHaar α ≤ δ := hGQ.le
  have hfin : 2 * B ^ 2 * δ + 4 * M * δ ≤ ε := by
    rw [hδ, ← add_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hGQ' (sq_nonneg B)]

/-- Trigonometric-polynomial `L²` convergence (`lem_pairs`, part `f'`): for `IsTrigPoly α P` and
bounded Borel `G`, `𝔼_{γ ∈ Φ_N} P(x₀ + α(γ)) G(z + α(γ))` converges in
`L²(abelianKroneckerHaar α)` to `∫ v, P v * G (v + (z - x₀)) ∂abelianKroneckerHaar α`. -/
theorem tendsto_trig_weighted {P : AbelianKroneckerGroup α → ℂ} (hP : IsTrigPoly α P)
    {G : AbelianKroneckerGroup α → ℂ} (hG : IsBoundedMeasurable G) (x0 : AbelianKroneckerGroup α)
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    Tendsto
      (fun N ↦ ∫ z, ‖folnerSumAvg (Φ N)
          (fun γ ↦ P (x0 + abelianKroneckerHom α γ) * G (z + abelianKroneckerHom α γ)) -
        ∫ v, P v * G (v + (z - x0)) ∂abelianKroneckerHaar α‖ ^ 2 ∂abelianKroneckerHaar α)
      atTop (𝓝 0) := by
  rcases isTrigPoly_iff.mp hP with ⟨t, c, ht, rfl⟩
  have hχb : ∀ χ ∈ t, IsBoundedMeasurable fun z : AbelianKroneckerGroup α ↦ χ z := fun χ _ ↦
    IsBoundedMeasurable.of_continuous χ
  set D : C(AbelianKroneckerGroup α, ℂ) → ℕ → AbelianKroneckerGroup α → ℂ := fun χ N z ↦
    folnerSumAvg (Φ N)
      (fun γ ↦ χ (z + abelianKroneckerHom α γ) * G (z + abelianKroneckerHom α γ)) -
      ∫ u, χ u * G u ∂abelianKroneckerHaar α with hD
  have hDl : ∀ χ ∈ t, Tendsto (fun N ↦ ∫ z, ‖D χ N z‖ ^ 2 ∂abelianKroneckerHaar α)
      atTop (𝓝 0) := fun χ hχ ↦
    tendsto_rotation_folnerSumAvg_l2 ((hχb χ hχ).mul hG) hΦ
  have hDb : ∀ χ ∈ t, ∀ N, IsBoundedMeasurable (D χ N) := fun χ hχ N ↦
    (IsBoundedMeasurable.folnerSumAvg _ fun _ _ ↦
      ((hχb χ hχ).mul hG).comp (measurable_add_const _)).sub (.const _)
  have hid : ∀ N z,
      folnerSumAvg (Φ N)
        (fun γ ↦ (∑ χ ∈ t, c χ * χ (x0 + abelianKroneckerHom α γ)) *
          G (z + abelianKroneckerHom α γ)) -
        ∫ v, (∑ χ ∈ t, c χ * χ v) * G (v + (z - x0)) ∂abelianKroneckerHaar α =
        ∑ χ ∈ t, c χ * χ x0 * conj (χ z) * D χ N z := by
    intro N z
    have e1 : ∀ χ ∈ t, ∀ γ,
        χ (x0 + abelianKroneckerHom α γ) * G (z + abelianKroneckerHom α γ) =
          χ x0 * conj (χ z) *
            (χ (z + abelianKroneckerHom α γ) * G (z + abelianKroneckerHom α γ)) := by
      intro χ hχ γ
      rw [kroneckerCharSet_map_add (ht hχ) x0, kroneckerCharSet_map_add (ht hχ) z]
      have h1 := kroneckerCharSet_mul_conj_self (ht hχ) z
      linear_combination (χ x0 * χ (abelianKroneckerHom α γ) *
        G (z + abelianKroneckerHom α γ)) * h1.symm
    have e2 : ∀ χ ∈ t, ∫ v, χ v * G (v + (z - x0)) ∂abelianKroneckerHaar α =
        χ x0 * conj (χ z) * ∫ u, χ u * G u ∂abelianKroneckerHaar α := by
      intro χ hχ
      rw [← integral_add_right_abelianKroneckerHaar α (fun v ↦ χ v * G (v + (z - x0))) (x0 - z),
        ← integral_const_mul]
      congr 1; funext v
      rw [show v + (x0 - z) + (z - x0) = v by abel,
        kroneckerCharSet_map_add (ht hχ) v (x0 - z), sub_eq_add_neg x0 z,
        kroneckerCharSet_map_add (ht hχ) x0 (-z), ← kroneckerCharSet_conj_eq_neg (ht hχ)]
      ring
    have hint : ∀ χ ∈ t,
        Integrable (fun v ↦ c χ * χ v * G (v + (z - x0))) (abelianKroneckerHaar α) := fun χ hχ ↦
      (((IsBoundedMeasurable.const (c χ)).mul (hχb χ hχ)).mul
        (hG.comp (measurable_add_const _))).integrable
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ hint]
    simp only [folnerSumAvg_def, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have e3 : ∫ v, c χ * χ v * G (v + (z - x0)) ∂abelianKroneckerHaar α =
        c χ * (χ x0 * conj (χ z) * ∫ u, χ u * G u ∂abelianKroneckerHaar α) := by
      rw [← e2 χ hχ, ← integral_const_mul]; congr 1; funext v; ring
    rw [e3, hD]
    simp only [folnerSumAvg_def, Finset.smul_sum, mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [mul_assoc (c χ), e1 χ hχ γ]
      simp only [Complex.real_smul]
      ring
    · ring
  have hbound : ∀ N,
      ∫ z, ‖∑ χ ∈ t, c χ * χ x0 * conj (χ z) * D χ N z‖ ^ 2 ∂abelianKroneckerHaar α ≤
        t.card * ∑ χ ∈ t, ‖c χ‖ ^ 2 * ∫ z, ‖D χ N z‖ ^ 2 ∂abelianKroneckerHaar α := by
    intro N
    have hint : ∀ χ ∈ t, Integrable (fun z ↦ ‖D χ N z‖ ^ 2) (abelianKroneckerHaar α) :=
      fun χ hχ ↦
        (memLp_two_iff_integrable_sq_norm (hDb χ hχ N).meas.aestronglyMeasurable).mp
          ((hDb χ hχ N).memLp 2)
    calc _ ≤ ∫ z, (t.card : ℝ) * ∑ χ ∈ t, ‖c χ‖ ^ 2 * ‖D χ N z‖ ^ 2
            ∂abelianKroneckerHaar α := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
            ((integrable_finsetSum _ fun χ hχ ↦ (hint χ hχ).const_mul _).const_mul _)
            (.of_forall fun z ↦ ?_)
          dsimp only
          have h1 := norm_sum_le t fun χ ↦ c χ * χ x0 * conj (χ z) * D χ N z
          have h2 : (∑ χ ∈ t, ‖c χ * χ x0 * conj (χ z) * D χ N z‖) ^ 2 ≤
              (t.card : ℝ) * ∑ χ ∈ t, ‖c χ * χ x0 * conj (χ z) * D χ N z‖ ^ 2 := by
            rcases t.eq_empty_or_nonempty with rfl | htne
            · simp
            · have hcs := norm_folnerSumAvg_sq_le t
                (fun χ ↦ ‖c χ * χ x0 * conj (χ z) * D χ N z‖)
              have hpos : (0 : ℝ) < t.card := Nat.cast_pos.mpr htne.card_pos
              simp only [folnerSumAvg_def, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow] at hcs
              have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (t.card : ℝ))
              have hne : (t.card : ℝ) ≠ 0 := hpos.ne'
              calc (∑ χ ∈ t, ‖c χ * χ x0 * conj (χ z) * D χ N z‖) ^ 2
                  = (t.card : ℝ) ^ 2 *
                      (((t.card : ℝ)⁻¹) ^ 2 *
                        (∑ χ ∈ t, ‖c χ * χ x0 * conj (χ z) * D χ N z‖) ^ 2) := by
                      field_simp
                _ ≤ (t.card : ℝ) ^ 2 *
                      ((t.card : ℝ)⁻¹ * ∑ χ ∈ t, ‖c χ * χ x0 * conj (χ z) * D χ N z‖ ^ 2) := hmul
                _ = (t.card : ℝ) * ∑ χ ∈ t, ‖c χ * χ x0 * conj (χ z) * D χ N z‖ ^ 2 := by
                      field_simp
          have h3 : ∀ χ ∈ t,
              ‖c χ * χ x0 * conj (χ z) * D χ N z‖ ^ 2 = ‖c χ‖ ^ 2 * ‖D χ N z‖ ^ 2 :=
            fun χ hχ ↦ by
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj,
                kroneckerCharSet_norm_eq (ht hχ), kroneckerCharSet_norm_eq (ht hχ)]
              ring
          rw [Finset.sum_congr rfl h3] at h2
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
      _ = _ := by
          rw [integral_const_mul, integral_finsetSum _ fun χ hχ ↦ (hint χ hχ).const_mul _]
          simp only [integral_const_mul]
  have hlim : Tendsto
      (fun N ↦ (t.card : ℝ) * ∑ χ ∈ t, ‖c χ‖ ^ 2 * ∫ z, ‖D χ N z‖ ^ 2 ∂abelianKroneckerHaar α)
      atTop (𝓝 0) := by
    have hs := (tendsto_finsetSum t fun χ hχ ↦ (hDl χ hχ).const_mul (‖c χ‖ ^ 2)).const_mul
      (t.card : ℝ)
    simpa using hs
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun N ↦ ?_) hlim
  simp only [hid]
  exact hbound N

end Weighted

/-! ### 3. Correlation perturbation, orbit van der Corput, and weighted `L²` convergence -/

section PerturbAndOrbit

/-- `L²` perturbation bound for Koopman self-correlations `koopmanCorr`. -/
theorem norm_koopmanCorr_sub_le {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {a b : Y → ℂ} (ha : IsBoundedMeasurable a)
    (hb : IsBoundedMeasurable b) (δ : Γ) :
    ‖koopmanCorr μ a δ - koopmanCorr μ b δ‖ ≤
      Real.sqrt (∫ y, ‖a y - b y‖ ^ 2 ∂μ) *
        (Real.sqrt (∫ y, ‖a y‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖b y‖ ^ 2 ∂μ)) := by
  have hc : IsBoundedMeasurable fun y ↦ a y - b y := ha.sub hb
  have hcδ : IsBoundedMeasurable fun y ↦ a (δ +ᵥ y) - b (δ +ᵥ y) :=
    hc.comp (measurable_const_vadd δ)
  have hbδ : IsBoundedMeasurable fun y ↦ b (δ +ᵥ y) := hb.comp (measurable_const_vadd δ)
  have i1 : Integrable (fun y ↦ (a (δ +ᵥ y) - b (δ +ᵥ y)) * conj (a y)) μ :=
    (hcδ.mul ha.conj).integrable
  have i2 : Integrable (fun y ↦ b (δ +ᵥ y) * conj (a y - b y)) μ := (hbδ.mul hc.conj).integrable
  have i3 : Integrable (fun y ↦ a (δ +ᵥ y) * conj (a y)) μ :=
    ((ha.comp (measurable_const_vadd δ)).mul ha.conj).integrable
  have i4 : Integrable (fun y ↦ b (δ +ᵥ y) * conj (b y)) μ := (hbδ.mul hb.conj).integrable
  have e : koopmanCorr μ a δ - koopmanCorr μ b δ =
      ∫ y, (a (δ +ᵥ y) - b (δ +ᵥ y)) * conj (a y) ∂μ +
        ∫ y, b (δ +ᵥ y) * conj (a y - b y) ∂μ := by
    simp only [koopmanCorr_def]
    rw [← integral_add i1 i2, ← integral_sub i3 i4]
    congr 1; funext y; simp only [map_sub]; ring
  have hshift : ∀ c : Y → ℂ, ∫ y, ‖c (δ +ᵥ y)‖ ^ 2 ∂μ = ∫ y, ‖c y‖ ^ 2 ∂μ :=
    fun c ↦ integral_vadd_eq_self (μ := μ) (g := δ) (fun y ↦ ‖c y‖ ^ 2)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_integral_mul_conj_le (μ := μ) (hcδ.memLp 2) (ha.memLp 2)
  have h2 := norm_integral_mul_conj_le (μ := μ) (hbδ.memLp 2) (hc.memLp 2)
  rw [hshift (fun y ↦ a y - b y)] at h1
  rw [hshift b] at h2
  nlinarith [Real.sqrt_nonneg (∫ y, ‖a y - b y‖ ^ 2 ∂μ), Real.sqrt_nonneg (∫ y, ‖a y‖ ^ 2 ∂μ),
    Real.sqrt_nonneg (∫ y, ‖b y‖ ^ 2 ∂μ)]

/-- Along a generic orbit `y₀ ∈ gen(μ, Φ)`, character-twisted averages of `F''(γ +ᵥ y₀)` are
eventually `≤ ε₁ + η` uniformly in `ψ` whenever `koopmanCorr μ F''` is within `ε₁` of the
self-correlations of a weakly mixing observable `W`. -/
theorem eventually_twisted_avg_le {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [AddAction Γ Y] [ContinuousConstVAdd Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    {y0 : Y} (hy0 : IsFolnerGeneric μ Φ y0) (F'' : C(Y, ℂ)) {W : Y → ℂ}
    (hwm : IsWeaklyMixingFunction Γ μ W) {ε₁ : ℝ}
    (hε₁ : ∀ δ : Γ, ‖koopmanCorr μ F'' δ - koopmanCorr μ W δ‖ ≤ ε₁) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ ψ : Γ → ℂ, (∀ a b, ψ (a + b) = ψ a * ψ b) → (∀ a, ‖ψ a‖ = 1) →
      ‖folnerSumAvg (Φ N) (fun γ ↦ F'' (γ +ᵥ y0) * ψ γ)‖ ^ 2 ≤ ε₁ + η := by
  classical
  obtain ⟨Θ, hΘ⟩ := AddCommGroup.exists_isFolnerSeq (G := Γ)
  have hd := tendsto_double_folnerSumAvg (c := fun β ↦ ‖koopmanCorr μ W β‖)
    (fun _ ↦ norm_nonneg _) hwm hΘ
  obtain ⟨M, hM⟩ := (hd.eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity))).exists
  set H := Θ M
  have hH : H.Nonempty := hΘ.nonempty M
  set B := ‖F''‖
  have hB : ∀ y, ‖F'' y‖ ≤ B := fun y ↦ F''.norm_coe_le_norm y
  have hinner : ∀ h h' : Γ, Tendsto (fun N ↦ folnerSumAvg (Φ N) fun γ ↦
      F'' ((γ + h) +ᵥ y0) * conj (F'' ((γ + h') +ᵥ y0))) atTop
        (𝓝 (koopmanCorr μ F'' (h - h'))) := by
    intro h h'
    let φ : C(Y, ℂ) := ⟨fun y ↦ F'' (h +ᵥ y) * conj (F'' (h' +ᵥ y)),
      (F''.continuous.comp (continuous_const_vadd h)).mul
        (Complex.continuous_conj.comp (F''.continuous.comp (continuous_const_vadd h')))⟩
    have hlim := isFolnerGeneric_tendsto_complex hy0 φ
    rw [show ∫ x, φ x ∂μ = koopmanCorr μ F'' (h - h') from
      integral_shift_mul_conj (μ := μ) F'' h h'] at hlim
    refine hlim.congr fun N ↦ ?_
    congr 1; funext γ
    simp only [φ, ContinuousMap.coe_mk, add_vadd, add_comm γ]
  set V : ℕ → ℝ := fun N ↦ folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦
    ‖folnerSumAvg (Φ N) fun γ ↦ F'' ((γ + h) +ᵥ y0) * conj (F'' ((γ + h') +ᵥ y0))‖ with hV
  have hVlim : Tendsto V atTop
      (𝓝 (folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦ ‖koopmanCorr μ F'' (h - h')‖)) := by
    simp only [hV, folnerSumAvg_def]
    exact tendsto_const_nhds.smul (tendsto_finsetSum _ fun h _ ↦
      tendsto_const_nhds.smul (tendsto_finsetSum _ fun h' _ ↦ (hinner h h').norm))
  have hVbound :
      (folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦ ‖koopmanCorr μ F'' (h - h')‖) <
        ε₁ + η / 3 := by
    calc (folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦ ‖koopmanCorr μ F'' (h - h')‖)
        ≤ folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦ ‖koopmanCorr μ W (h - h')‖ + ε₁ :=
          folnerSumAvg_mono fun h _ ↦ folnerSumAvg_mono fun h' _ ↦ by
            have h1 := hε₁ (h - h')
            have h2 := norm_sub_norm_le (koopmanCorr μ F'' (h - h')) (koopmanCorr μ W (h - h'))
            linarith
      _ = (folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦ ‖koopmanCorr μ W (h - h')‖) + ε₁ := by
          simp only [folnerSumAvg_add, folnerSumAvg_const hH]
      _ < ε₁ + η / 3 := by linarith
  set e : ℕ → ℝ := fun N ↦
    2 * B * (2 * B * ∑ h ∈ H, (((Φ N \ (Φ N).image (h + ·)).card : ℝ) / (Φ N).card)) +
      (2 * B * ∑ h ∈ H, (((Φ N \ (Φ N).image (h + ·)).card : ℝ) / (Φ N).card)) ^ 2 with he
  have helim : Tendsto e atTop (𝓝 0) := by
    have h0 : Tendsto
        (fun N ↦ ∑ h ∈ H, (((Φ N \ (Φ N).image (h + ·)).card : ℝ) / (Φ N).card)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum H fun h _ ↦ tendsto_folner_sdiff_div hΦ h
    have he0 := ((h0.const_mul (2 * B)).const_mul (2 * B)).add ((h0.const_mul (2 * B)).pow 2)
    rw [show (0 : ℝ) = 2 * B * (2 * B * 0) + (2 * B * 0) ^ 2 by ring]
    exact he0
  filter_upwards [hVlim.eventually (gt_mem_nhds hVbound),
    helim.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * η / 3 by positivity))] with N hN1 hN2
  intro ψ hψ hψ1
  have hvdc := vdc_estimate (Φ N) H (hΦ.nonempty N) hH (fun γ ↦ F'' (γ +ᵥ y0)) ψ
    (fun _ ↦ hB _) hψ hψ1
  have hVN : (folnerSumAvg H fun h ↦ folnerSumAvg H fun h' ↦
      ‖folnerSumAvg (Φ N) fun γ ↦ F'' ((γ + h) +ᵥ y0) * conj (F'' ((γ + h') +ᵥ y0))‖) = V N :=
    rfl
  rw [hVN] at hvdc
  linarith

private lemma integral_add3_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f₁ f₂ f₃ : X → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x) ∂μ = ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ := by
  rw [integral_add (f := fun x ↦ f₁ x + f₂ x) (h₁.add h₂) h₃, integral_add h₁ h₂]

private lemma norm_add3_sq_le_three {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

/-- Convolution-type translate `z ↦ ∫ v, F v * G (v + (z - x₀)) ∂abelianKroneckerHaar α`
preserves `IsBoundedMeasurable`. -/
theorem IsBoundedMeasurable.integral_translate {Γ : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} {F G : AbelianKroneckerGroup α → ℂ}
    (hF : IsBoundedMeasurable F) (hG : IsBoundedMeasurable G) (x0 : AbelianKroneckerGroup α) :
    IsBoundedMeasurable fun z ↦ ∫ v, F v * G (v + (z - x0)) ∂abelianKroneckerHaar α := by
  obtain ⟨CF, hCF0, hCF⟩ := hF.exists_bound_nonneg
  obtain ⟨CG, _, hCG⟩ := hG.exists_bound_nonneg
  refine ⟨?_, CF * CG, fun z ↦ IsBoundedMeasurable.norm_integral_le fun v ↦ ?_⟩
  · have hsm : StronglyMeasurable
        fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
          F q.2 * G (q.2 + (q.1 - x0)) :=
      ((hF.meas.comp measurable_snd).mul
        (hG.meas.comp (measurable_snd.add (measurable_fst.sub_const _)))).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := abelianKroneckerHaar α)).measurable
  · rw [norm_mul]; exact mul_le_mul (hCF _) (hCG _) (norm_nonneg _) hCF0

private lemma tendsto_zero_of_forall_eventually_le_local {a : ℕ → ℝ} (ha : ∀ N, 0 ≤ a N)
    (h : ∀ ε > 0, ∀ᶠ N in atTop, a N ≤ ε) : Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (h (ε / 2) (half_pos hε)).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha N)]
  exact (hN₀ N hN).trans_lt (half_lt_self hε)

/-- Unconditional weighted Kronecker `L²` convergence: for a continuous everywhere-equivariant
Kronecker map `π : Y → AbelianKroneckerGroup α` and a generic point `y₀ ∈ gen(μ, Φ)`, the averages
`𝔼_{γ ∈ Φ_N} f(γ +ᵥ y₀) G(z + α(γ))` converge in `L²(abelianKroneckerHaar α)` to
`∫ v, tilde μ π f v * G (v + (z - π y₀)) ∂abelianKroneckerHaar α`. -/
theorem tendsto_weighted_l2 {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    {α : Γ →+ CountableTorus} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [AddAction Γ Y] [ContinuousConstVAdd Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {π : Y → AbelianKroneckerGroup α} (hπc : Continuous π)
    (hπe : ∀ (γ : Γ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ)
    (hπ : IsAbelianKroneckerMap μ α π) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    {y0 : Y} (hy0 : IsFolnerGeneric μ Φ y0) (f : C(Y, ℂ)) {G : AbelianKroneckerGroup α → ℂ}
    (hG : IsBoundedMeasurable G) :
    Tendsto
      (fun N ↦ ∫ z, ‖folnerSumAvg (Φ N)
          (fun γ ↦ f (γ +ᵥ y0) * G (z + abelianKroneckerHom α γ)) -
        ∫ v, tilde μ π f v * G (v + (z - π y0)) ∂abelianKroneckerHaar α‖ ^ 2
          ∂abelianKroneckerHaar α)
      atTop (𝓝 0) := by
  have hfb : IsBoundedMeasurable fun y ↦ f y := .of_continuous f
  set Cf := ‖f‖
  obtain ⟨CG, _, hCG⟩ := hG.exists_bound_nonneg
  have hft : IsBoundedMeasurable (tilde μ π f) := hfb.tilde
  have hftC : ∀ v, ‖tilde μ π f v‖ ≤ Cf := fun v ↦ by
    rw [tilde_apply]
    exact IsBoundedMeasurable.norm_integral_le (μ := dis μ π v) fun y ↦ f.norm_coe_le_norm y
  have hIG : ∫ z, ‖G z‖ ^ 2 ∂abelianKroneckerHaar α ≤ CG ^ 2 := by
    calc ∫ z, ‖G z‖ ^ 2 ∂abelianKroneckerHaar α ≤ ∫ _z, CG ^ 2 ∂abelianKroneckerHaar α :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (integrable_const _)
            (.of_forall fun z ↦ pow_le_pow_left₀ (norm_nonneg _) (hCG z) 2)
      _ = CG ^ 2 := by simp
  refine tendsto_zero_of_forall_eventually_le_local
    (fun _ ↦ integral_nonneg fun _ ↦ by positivity) fun ε hε ↦ ?_
  set K1 : ℝ := Real.sqrt (8 * Cf ^ 2 + 2) + 2 * Cf with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set τ : ℝ := min 1 (ε / (6 * (4 * K1 + 1) * (CG ^ 2 + 1)))
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτε : τ ≤ ε / (6 * (4 * K1 + 1) * (CG ^ 2 + 1)) := min_le_right _ _
  obtain ⟨P, hP, hfP⟩ := exists_isTrigPoly_l2_approx hft (show (0 : ℝ) < τ ^ 2 by positivity)
  have hPc := hP.continuous
  have hPb := hP.isBoundedMeasurable
  set f'' : C(Y, ℂ) := f - ⟨fun y ↦ P (π y), hPc.comp hπc⟩ with hf''
  have hf''b : IsBoundedMeasurable fun y ↦ f'' y := .of_continuous f''
  set fperp : Y → ℂ := fun y ↦ f y - tilde μ π f (π y) with hfperp
  have hfperpb : IsBoundedMeasurable fperp := hfb.sub (hft.comp hπ.measurable)
  have hwm : IsWeaklyMixingFunction Γ μ fperp := isWeaklyMixingFunction_sub_tilde hπ hfb
  have hdiff : ∫ y, ‖f'' y - fperp y‖ ^ 2 ∂μ < τ ^ 2 := by
    have heq : ∀ y, f'' y - fperp y = tilde μ π f (π y) - P (π y) := fun y ↦ by
      simp [hf'', hfperp]
    simp only [heq]
    have hmap := integral_map (μ := μ) hπ.measurable.aemeasurable
      (((hft.sub hPb).meas.norm.pow_const 2).aestronglyMeasurable)
      (f := fun v ↦ ‖tilde μ π f v - P v‖ ^ 2)
    rw [hπ.map_eq] at hmap
    rwa [← hmap]
  have hperp2 : ∫ y, ‖fperp y‖ ^ 2 ∂μ ≤ (2 * Cf) ^ 2 := by
    calc ∫ y, ‖fperp y‖ ^ 2 ∂μ ≤ ∫ _y, (2 * Cf) ^ 2 ∂μ :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (integrable_const _)
            (.of_forall fun y ↦ by
              refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
              linarith [f.norm_coe_le_norm y, hftC (π y)])
      _ = (2 * Cf) ^ 2 := by simp
  have hf''2 : ∫ y, ‖f'' y‖ ^ 2 ∂μ ≤ 8 * Cf ^ 2 + 2 := by
    have hadd := integral_norm_add_sq_le (μ := μ) ((hf''b.sub hfperpb).memLp 2) (hfperpb.memLp 2)
    simp only [sub_add_cancel] at hadd
    nlinarith
  have hε₁ : ∀ δ : Γ, ‖koopmanCorr μ f'' δ - koopmanCorr μ fperp δ‖ ≤ τ * K1 := by
    intro δ
    refine (norm_koopmanCorr_sub_le hf''b hfperpb δ).trans ?_
    have h1 : Real.sqrt (∫ y, ‖f'' y - fperp y‖ ^ 2 ∂μ) ≤ τ := by
      rw [show τ = Real.sqrt (τ ^ 2) from (Real.sqrt_sq hτ0.le).symm]
      exact Real.sqrt_le_sqrt hdiff.le
    have h2 : Real.sqrt (∫ y, ‖f'' y‖ ^ 2 ∂μ) ≤ Real.sqrt (8 * Cf ^ 2 + 2) :=
      Real.sqrt_le_sqrt hf''2
    have h3 : Real.sqrt (∫ y, ‖fperp y‖ ^ 2 ∂μ) ≤ 2 * Cf := by
      rw [show 2 * Cf = Real.sqrt ((2 * Cf) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt hperp2
    calc _ ≤ τ * (Real.sqrt (∫ y, ‖f'' y‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖fperp y‖ ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ τ * K1 := mul_le_mul_of_nonneg_left (by rw [hK1]; linarith) hτ0.le
  set η : ℝ := ε / (48 * (CG ^ 2 + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hev1 := eventually_twisted_avg_le hΦ hy0 f'' hwm hε₁ hη0
  have hev2 := (tendsto_trig_weighted hP hG (π y0) hΦ).eventually
    (ge_mem_nhds (show (0 : ℝ) < ε / 12 by positivity))
  filter_upwards [hev1, hev2] with N hN1 hN2
  have hdec : ∀ z,
      folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) * G (z + abelianKroneckerHom α γ)) -
        ∫ v, tilde μ π f v * G (v + (z - π y0)) ∂abelianKroneckerHaar α =
      (folnerSumAvg (Φ N)
          (fun γ ↦ P (π y0 + abelianKroneckerHom α γ) * G (z + abelianKroneckerHom α γ)) -
        ∫ v, P v * G (v + (z - π y0)) ∂abelianKroneckerHaar α) +
      folnerSumAvg (Φ N) (fun γ ↦ f'' (γ +ᵥ y0) * G (z + abelianKroneckerHom α γ)) +
      ((∫ v, P v * G (v + (z - π y0)) ∂abelianKroneckerHaar α) -
        ∫ v, tilde μ π f v * G (v + (z - π y0)) ∂abelianKroneckerHaar α) := by
    intro z
    have hfun : (fun γ ↦ f (γ +ᵥ y0) * G (z + abelianKroneckerHom α γ)) = fun γ ↦
        P (π y0 + abelianKroneckerHom α γ) * G (z + abelianKroneckerHom α γ) +
          f'' (γ +ᵥ y0) * G (z + abelianKroneckerHom α γ) := by
      funext γ
      simp only [hf'', ContinuousMap.sub_apply, ContinuousMap.coe_mk, hπe]
      ring
    rw [hfun, folnerSumAvg_add]
    ring
  have hΛ : ∀ z, ‖(∫ v, P v * G (v + (z - π y0)) ∂abelianKroneckerHaar α) -
      ∫ v, tilde μ π f v * G (v + (z - π y0)) ∂abelianKroneckerHaar α‖ ^ 2 ≤ τ ^ 2 * CG ^ 2 := by
    intro z
    have hGs : IsBoundedMeasurable fun v ↦ G (v + (z - π y0)) := hG.comp (measurable_add_const _)
    rw [← integral_sub (hPb.mul hGs).integrable (hft.mul hGs).integrable]
    have hfun :
        (fun v ↦ P v * G (v + (z - π y0)) - tilde μ π f v * G (v + (z - π y0))) =
          fun v ↦ (P v - tilde μ π f v) * conj (conj (G (v + (z - π y0)))) := by
      funext v; simp only [Complex.conj_conj]; ring
    rw [hfun]
    have hcs := norm_integral_mul_conj_sq_le (μ := abelianKroneckerHaar α) ((hPb.sub hft).memLp 2)
      (hGs.conj.memLp 2)
    refine hcs.trans ?_
    have e1 : ∫ v, ‖P v - tilde μ π f v‖ ^ 2 ∂abelianKroneckerHaar α ≤ τ ^ 2 := by
      have hrev : ∫ v, ‖P v - tilde μ π f v‖ ^ 2 ∂abelianKroneckerHaar α =
          ∫ v, ‖tilde μ π f v - P v‖ ^ 2 ∂abelianKroneckerHaar α := by
        congr 1; funext v; rw [norm_sub_rev]
      rw [hrev]; exact hfP.le
    have e2 : ∫ v, ‖conj (G (v + (z - π y0)))‖ ^ 2 ∂abelianKroneckerHaar α ≤ CG ^ 2 := by
      simp only [Complex.norm_conj]
      rw [integral_add_right_abelianKroneckerHaar α (fun v ↦ ‖G v‖ ^ 2)]
      exact hIG
    exact mul_le_mul e1 e2 (integral_nonneg fun _ ↦ by positivity) (by positivity)
  have hwp : ∫ z, ‖folnerSumAvg (Φ N)
        (fun γ ↦ f'' (γ +ᵥ y0) * G (z + abelianKroneckerHom α γ))‖ ^ 2
        ∂abelianKroneckerHaar α ≤
      4 * (τ * K1 + η) * CG ^ 2 := by
    have hparseval := integral_weighted_avg_le hG (Φ N) (fun γ ↦ f'' (γ +ᵥ y0)) (B := ‖f''‖)
      (fun _ ↦ f''.norm_coe_le_norm _) (M := τ * K1 + η) (by positivity) fun χ hχ ↦
        hN1 (fun γ ↦ χ (abelianKroneckerHom α γ))
          (fun a b ↦ by rw [(abelianKroneckerHom α).map_add, kroneckerCharSet_map_add hχ])
          (fun _ ↦ kroneckerCharSet_norm_eq hχ _)
    exact hparseval.trans (mul_le_mul_of_nonneg_left hIG (by positivity))
  have hb1 : IsBoundedMeasurable fun z ↦
      folnerSumAvg (Φ N)
        (fun γ ↦ P (π y0 + abelianKroneckerHom α γ) * G (z + abelianKroneckerHom α γ)) -
        ∫ v, P v * G (v + (z - π y0)) ∂abelianKroneckerHaar α :=
    (IsBoundedMeasurable.folnerSumAvg _ fun _ _ ↦
      (IsBoundedMeasurable.const _).mul (hG.comp (measurable_add_const _))).sub
      (hPb.integral_translate hG _)
  have hb2 : IsBoundedMeasurable fun z ↦
      folnerSumAvg (Φ N) (fun γ ↦ f'' (γ +ᵥ y0) * G (z + abelianKroneckerHom α γ)) :=
    IsBoundedMeasurable.folnerSumAvg _ fun _ _ ↦
      (IsBoundedMeasurable.const _).mul (hG.comp (measurable_add_const _))
  have hb3 : IsBoundedMeasurable fun z ↦
      (∫ v, P v * G (v + (z - π y0)) ∂abelianKroneckerHaar α) -
        ∫ v, tilde μ π f v * G (v + (z - π y0)) ∂abelianKroneckerHaar α :=
    (hPb.integral_translate hG _).sub (hft.integral_translate hG _)
  have hsq : ∀ {F : AbelianKroneckerGroup α → ℂ}, IsBoundedMeasurable F →
      Integrable (fun z ↦ ‖F z‖ ^ 2) (abelianKroneckerHaar α) := fun hF ↦
    (memLp_two_iff_integrable_sq_norm hF.meas.aestronglyMeasurable).mp (hF.memLp 2)
  have h3 : ∫ z, ‖(∫ v, P v * G (v + (z - π y0)) ∂abelianKroneckerHaar α) -
      ∫ v, tilde μ π f v * G (v + (z - π y0)) ∂abelianKroneckerHaar α‖ ^ 2
        ∂abelianKroneckerHaar α ≤ τ ^ 2 * CG ^ 2 := by
    calc _ ≤ ∫ _z, τ ^ 2 * CG ^ 2 ∂abelianKroneckerHaar α :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (integrable_const _)
            (.of_forall hΛ)
      _ = τ ^ 2 * CG ^ 2 := by simp
  calc ∫ z, ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y0) * G (z + abelianKroneckerHom α γ)) -
        ∫ v, tilde μ π f v * G (v + (z - π y0)) ∂abelianKroneckerHaar α‖ ^ 2
          ∂abelianKroneckerHaar α
      ≤ ∫ z, 3 * (‖folnerSumAvg (Φ N)
            (fun γ ↦ P (π y0 + abelianKroneckerHom α γ) * G (z + abelianKroneckerHom α γ)) -
          ∫ v, P v * G (v + (z - π y0)) ∂abelianKroneckerHaar α‖ ^ 2 +
          ‖folnerSumAvg (Φ N) (fun γ ↦ f'' (γ +ᵥ y0) * G (z + abelianKroneckerHom α γ))‖ ^ 2 +
          ‖(∫ v, P v * G (v + (z - π y0)) ∂abelianKroneckerHaar α) -
            ∫ v, tilde μ π f v * G (v + (z - π y0)) ∂abelianKroneckerHaar α‖ ^ 2)
          ∂abelianKroneckerHaar α := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          ((((hsq hb1).add (hsq hb2)).add (hsq hb3)).const_mul 3) (.of_forall fun z ↦ ?_)
        dsimp only
        rw [hdec z]
        exact norm_add3_sq_le_three _ _ _
    _ = 3 * ((∫ z, ‖folnerSumAvg (Φ N)
            (fun γ ↦ P (π y0 + abelianKroneckerHom α γ) * G (z + abelianKroneckerHom α γ)) -
          ∫ v, P v * G (v + (z - π y0)) ∂abelianKroneckerHaar α‖ ^ 2
            ∂abelianKroneckerHaar α) +
        (∫ z, ‖folnerSumAvg (Φ N) (fun γ ↦ f'' (γ +ᵥ y0) * G (z + abelianKroneckerHom α γ))‖ ^ 2
          ∂abelianKroneckerHaar α) +
        ∫ z, ‖(∫ v, P v * G (v + (z - π y0)) ∂abelianKroneckerHaar α) -
            ∫ v, tilde μ π f v * G (v + (z - π y0)) ∂abelianKroneckerHaar α‖ ^ 2
          ∂abelianKroneckerHaar α) := by
        rw [integral_const_mul, integral_add3_real (hsq hb1) (hsq hb2) (hsq hb3)]
    _ ≤ 3 * (ε / 12 + 4 * (τ * K1 + η) * CG ^ 2 + τ ^ 2 * CG ^ 2) := by
        gcongr
    _ ≤ ε := by
        have hτ2 : τ ^ 2 ≤ τ := by nlinarith
        have h1 : 12 * η * CG ^ 2 ≤ ε / 4 := by
          rw [hη, show 12 * (ε / (48 * (CG ^ 2 + 1))) * CG ^ 2 =
            ε / 4 * (CG ^ 2 / (CG ^ 2 + 1)) by field_simp; ring]
          exact mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).mpr (by linarith))
        have h2 : 3 * τ * (4 * K1 + 1) * CG ^ 2 ≤ ε / 2 := by
          have hmul := mul_le_mul_of_nonneg_left hτε
            (show (0 : ℝ) ≤ 3 * (4 * K1 + 1) * CG ^ 2 by positivity)
          refine le_trans (by nlinarith) (hmul.trans ?_)
          rw [show 3 * (4 * K1 + 1) * CG ^ 2 * (ε / (6 * (4 * K1 + 1) * (CG ^ 2 + 1))) =
            ε / 2 * (CG ^ 2 / (CG ^ 2 + 1)) by field_simp; ring]
          exact mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).mpr (by linarith))
        nlinarith [sq_nonneg CG]

end PerturbAndOrbit

end Papers.arxiv_2610_39637
