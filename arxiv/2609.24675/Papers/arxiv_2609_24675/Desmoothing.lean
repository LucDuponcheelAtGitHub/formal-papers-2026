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

public import Mathlib.Probability.CDF
public import Papers.arxiv_2609_24675.FourierKernel
public import Papers.arxiv_2609_24675.MidpointAndMoments

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2609_24675.LLRAsymptotics
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Uniform Anti-Concentration and Gaussian Desmoothing Bounds

This module formalizes the Berry–Esseen approximation and uniform anti-concentration bound for the
sum of block log-likelihood ratios $L_{m,\ell}$ under the geometric midpoint distribution
$H_m^{\otimes \ell}$, together with the $O(m^{-1})$ Gaussian desmoothing bounds for both
$L_{m,\ell}$ and the Gaussian proxy $N_{m,\ell}$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_24675.midpoint_llrBlock_variance_bounds`: two-sided asymptotic variance
  sandwich $(\chi_2(Q_1 \| Q_0)/2)/m \le \sigma_m^2 \le (3\chi_2(Q_1 \| Q_0)/2)/m$ for
  sufficiently large block size $m$.
* `Papers.arxiv_2609_24675.llrSum_berryEsseen`: quantitative Berry–Esseen bound for standardized
  $L_{m,\ell}$ under $H_m^{\otimes \ell}$ in the regime $\ell / m \ge c_0 > 0$.
* `Papers.arxiv_2609_24675.llrSum_antiConcentration`: uniform small-ball anti-concentration bound
  $\Pr_{H_m^{\otimes \ell}}\{a \le L_{m,\ell} \le a + s\} \le c_{F,1}(s + m^{-1/2})$ over all
  $m, \ell \ge 1$ with $c_0 \le \ell / m \le c_1$, $a \in \mathbb{R}$, and $s \ge 0$.
* `Papers.arxiv_2609_24675.desmoothing_llrSum_le` and
  `Papers.arxiv_2609_24675.desmoothing_gaussian_le`: $O(m^{-1})$ Gaussian desmoothing bounds
  for $\mathbb{E}[h(L_{m,\ell} + G_m)] - \mathbb{E}[h(L_{m,\ell})]$ and
  $\mathbb{E}[h(N_{m,\ell} + G_m)] - \mathbb{E}[h(N_{m,\ell})]$.

## Source correspondence

`latex_0920.tex` (`arXiv:2609.24675v2`):
* Section III.E and Appendix E:
  uniform anti-concentration bound (Lemma 3) and desmoothing error bounds (Proposition 5).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2609_24675

/-! ### 1. Variance bounds and Berry–Esseen rate for `llrSum` under `H_m^{⊗ l}` -/

section MidpointBerryEsseen

private lemma integral_pmf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (q : PMF α) (f : α → ℝ) :
    ∫ a : α, f a ∂q.toMeasure = ∑ a : α, (q a).toReal * f a := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton q a (measurableSet_singleton a)]

private lemma constProdPMF_eval_integral {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (q : PMF α) (l : ℕ) (i : Fin l) (φ : α → ℝ) :
    ∫ z : Fin l → α, φ (z i) ∂(constProdPMF q l).toMeasure = ∑ a : α, (q a).toReal * φ a := by
  rw [constProdPMF_toMeasure]
  have hm : AEMeasurable (fun z : Fin l → α ↦ z i) (Measure.pi fun _ : Fin l ↦ q.toMeasure) :=
    (measurable_pi_apply i).aemeasurable
  have hmp : Measure.map (fun z : Fin l → α ↦ z i) (Measure.pi fun _ : Fin l ↦ q.toMeasure) =
      q.toMeasure :=
    (measurePreserving_eval (fun _ : Fin l ↦ q.toMeasure) i).map_eq
  have ha : AEStronglyMeasurable φ
      (Measure.map (fun z : Fin l → α ↦ z i) (Measure.pi fun _ : Fin l ↦ q.toMeasure)) :=
    hmp ▸ (measurable_of_finite φ).aestronglyMeasurable
  rw [← integral_map hm ha, hmp, integral_pmf_eq_sum]

private lemma constProdPMF_sum_berryEsseen {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (q : PMF α) (l : ℕ) (f : α → ℝ)
    (hB : 0 < (l : ℝ) * ∑ a : α, (q a).toReal * (f a - ∑ b : α, (q b).toReal * f b) ^ 2)
    (x : ℝ) :
    |(constProdPMF q l).toMeasure.real
        {z : Fin l → α |
          (Real.sqrt ((l : ℝ) *
              ∑ a : α, (q a).toReal * (f a - ∑ b : α, (q b).toReal * f b) ^ 2))⁻¹ *
            (∑ i : Fin l, f (z i) - (l : ℝ) * ∑ b : α, (q b).toReal * f b) ≤ x} -
          cdf (gaussianReal 0 1) x| ≤
      27 * ((l : ℝ) * ∑ a : α, (q a).toReal * |f a - ∑ b : α, (q b).toReal * f b| ^ 3) /
        (Real.sqrt ((l : ℝ) *
          ∑ a : α, (q a).toReal * (f a - ∑ b : α, (q b).toReal * f b) ^ 2)) ^ 3 := by
  let μ : ℝ := ∑ b : α, (q b).toReal * f b
  let ξ : α → ℝ := fun a ↦ f a - μ
  let X : ℕ → (Fin l → α) → ℝ := fun j z ↦ if h : j < l then ξ (z ⟨j, h⟩) else 0
  have hX_meas : ∀ j < l, Measurable (X j) := fun j hj ↦ by
    have hEq : X j = fun z ↦ ξ (z ⟨j, hj⟩) := by
      ext z
      dsimp only [X]
      rw [dite_eq_left hj]
    rw [hEq]
    exact (measurable_of_finite ξ).comp (measurable_pi_apply (⟨j, hj⟩ : Fin l))
  have hind : iIndepFun ((Finset.range l).restrict X) (constProdPMF q l).toMeasure := by
    rw [constProdPMF_toMeasure]
    have hind_pi : iIndepFun (fun (i : Fin l) (z : Fin l → α) ↦ ξ (z i))
        (Measure.pi fun _ : Fin l ↦ q.toMeasure) := by
      exact iIndepFun_pi fun _ ↦ (measurable_of_finite ξ).aemeasurable
    let e : Finset.range l → Fin l := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have he_inj : Function.Injective e := fun j₁ j₂ h ↦ Subtype.ext (congrArg Fin.val h)
    refine (hind_pi.precomp he_inj).congr fun j ↦ ae_of_all _ fun z ↦ ?_
    change ξ (z ⟨j.1, Finset.mem_range.mp j.2⟩) = X j.1 z
    dsimp only [X]
    rw [dite_eq_left (Finset.mem_range.mp j.2)]
  have hcoord_int : ∀ (j : ℕ) (hj : j < l) (φ : ℝ → ℝ),
      ∫ z : Fin l → α, φ (X j z) ∂(constProdPMF q l).toMeasure =
        ∑ a : α, (q a).toReal * φ (ξ a) := fun j hj φ ↦ by
    have hEq : (fun z : Fin l → α ↦ φ (X j z)) = fun z ↦ φ (ξ (z ⟨j, hj⟩)) := by
      ext z
      dsimp only [X]
      rw [dite_eq_left hj]
    rw [hEq]
    exact constProdPMF_eval_integral q l ⟨j, hj⟩ (fun a ↦ φ (ξ a))
  have hmean : ∀ j < l, ∫ z : Fin l → α, X j z ∂(constProdPMF q l).toMeasure = 0 := fun j hj ↦ by
    have h1 := hcoord_int j hj id
    simp only [id_def] at h1
    rw [h1]
    simp_rw [ξ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
    exact sub_self _
  have hvar_eq :
      ∑ j ∈ Finset.range l, ∫ z : Fin l → α, X j z ^ 2 ∂(constProdPMF q l).toMeasure =
        (l : ℝ) * ∑ a : α, (q a).toReal * ξ a ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ z, X j z ^ 2 ∂(constProdPMF q l).toMeasure)]
    have hterm : ∀ i : Fin l, ∫ z, X i.1 z ^ 2 ∂(constProdPMF q l).toMeasure =
        ∑ a : α, (q a).toReal * ξ a ^ 2 := fun i ↦ hcoord_int i.1 i.2 (fun t ↦ t ^ 2)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcube_eq :
      ∑ j ∈ Finset.range l, ∫ z : Fin l → α, |X j z| ^ 3 ∂(constProdPMF q l).toMeasure =
        (l : ℝ) * ∑ a : α, (q a).toReal * |ξ a| ^ 3 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ z, |X j z| ^ 3 ∂(constProdPMF q l).toMeasure)]
    have hterm : ∀ i : Fin l, ∫ z, |X i.1 z| ^ 3 ∂(constProdPMF q l).toMeasure =
        ∑ a : α, (q a).toReal * |ξ a| ^ 3 := fun i ↦ hcoord_int i.1 i.2 (fun t ↦ |t| ^ 3)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_eq : ∀ z : Fin l → α,
      ∑ j ∈ Finset.range l, X j z = ∑ i : Fin l, f (z i) - (l : ℝ) * μ := fun z ↦ by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X j z)]
    have hterm : ∀ i : Fin l, X i.1 z = f (z i) - μ := fun i ↦ by
      dsimp only [X, ξ]
      rw [dite_eq_left i.2]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hB' : 0 < ∑ j ∈ Finset.range l,
      ∫ z : Fin l → α, X j z ^ 2 ∂(constProdPMF q l).toMeasure := by
    rwa [hvar_eq]
  have hsSup := sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div
    (fun j hj ↦ (hX_meas j hj).aemeasurable) hind (fun _ _ ↦ Integrable.of_finite) hmean hB'
  have hbdd : BddAbove (Set.range fun y : ℝ ↦
      |(constProdPMF q l).toMeasure.real
          {z | (Real.sqrt (∑ j ∈ Finset.range l,
              ∫ z', X j z' ^ 2 ∂(constProdPMF q l).toMeasure))⁻¹ *
            ∑ j ∈ Finset.range l, X j z ≤ y} - cdf (gaussianReal 0 1) y|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hm0 : 0 ≤ (constProdPMF q l).toMeasure.real
        {z | (Real.sqrt (∑ j ∈ Finset.range l,
            ∫ z', X j z' ^ 2 ∂(constProdPMF q l).toMeasure))⁻¹ *
          ∑ j ∈ Finset.range l, X j z ≤ y} := measureReal_nonneg
    have hm1 : (constProdPMF q l).toMeasure.real
        {z | (Real.sqrt (∑ j ∈ Finset.range l,
            ∫ z', X j z' ^ 2 ∂(constProdPMF q l).toMeasure))⁻¹ *
          ∑ j ∈ Finset.range l, X j z ≤ y} ≤ 1 := measureReal_le_one
    exact abs_le.mpr
      ⟨by linarith [cdf_le_one (gaussianReal 0 1) y],
       by linarith [cdf_nonneg (gaussianReal 0 1) y]⟩
  have hpt := (le_csSup hbdd ⟨x, rfl⟩).trans hsSup
  rw [hvar_eq, hcube_eq] at hpt
  simpa only [hsum_eq, μ, ξ] using hpt

/-- For all sufficiently large block sizes $m$, the variance $\sigma_m^2 = \mathrm{Var}_{H_m}(C_m)$
of the one-block log-likelihood ratio under $H_m$ lies in
$[\chi_2(Q_1 \| Q_0) / (2m),\, 3 \chi_2(Q_1 \| Q_0) / (2m)]$. -/
theorem midpoint_llrBlock_variance_bounds {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ (m : ℕ) (hm : 0 < m), m₀ ≤ m →
        let μ_m : ℝ :=
          ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * llrBlock C m hm z
        let σ_m_sq : ℝ :=
          ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * (llrBlock C m hm z - μ_m) ^ 2
        (C.chiSqWarden / 2) / (m : ℝ) ≤ σ_m_sq ∧ σ_m_sq ≤ (3 * C.chiSqWarden / 2) / (m : ℝ) := by
  obtain ⟨K₂, _, hK₂⟩ := midpoint_llrBlock_variance_approx C
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max 1 (2 * K₂ / C.chiSqWarden))
  have hm₀_ge1 : 1 ≤ m₀ := by
    have h1 : (1 : ℝ) < (m₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm₀
    exact_mod_cast h1.le
  refine ⟨m₀, hm₀_ge1, fun m hm hm_ge ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_big : 2 * K₂ / C.chiSqWarden < (m : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm₀) (Nat.cast_le.mpr hm_ge)
  have hK₂_le : K₂ / (m : ℝ) ^ 2 ≤ (C.chiSqWarden / 2) / (m : ℝ) := by
    have h2K : 2 * K₂ ≤ (m : ℝ) * C.chiSqWarden :=
      (div_lt_iff₀ C.chiSqWarden_pos).mp hm_big |>.le
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith
  have happrox := abs_le.mp (hK₂ m hm)
  dsimp only
  constructor
  · linarith [happrox.1, show C.chiSqWarden / (m : ℝ) - (C.chiSqWarden / 2) / (m : ℝ) =
      (C.chiSqWarden / 2) / (m : ℝ) by ring]
  · linarith [happrox.2, show C.chiSqWarden / (m : ℝ) + (C.chiSqWarden / 2) / (m : ℝ) =
      (3 * C.chiSqWarden / 2) / (m : ℝ) by ring]

/-- Berry–Esseen Gaussian approximation for the standardized block log-likelihood ratio sum
$L_{m,\ell}$ under $H_m^{\otimes \ell}$ in the regime $\ell / m \ge c_0 > 0$: for sufficiently
large $m$, the variance $\sigma_m^2$ satisfies the two-sided $\chi_2(Q_1 \| Q_0)/m$ bounds and the
Kolmogorov distance to $\Phi$ is at most $C_{\mathrm{BE}} (\ell / m) / \sqrt{m}$. -/
theorem llrSum_berryEsseen {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (m₀ : ℕ) (C_BE : ℝ), 1 ≤ m₀ ∧ 0 < C_BE ∧
      ∀ (m l : ℕ) (hm : 0 < m), 0 < l → m₀ ≤ m → c₀ ≤ (l : ℝ) / (m : ℝ) →
        let μ_m : ℝ :=
          ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * llrBlock C m hm z
        let σ_m_sq : ℝ :=
          ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * (llrBlock C m hm z - μ_m) ^ 2
        (C.chiSqWarden / 2) / (m : ℝ) ≤ σ_m_sq ∧
          σ_m_sq ≤ (3 * C.chiSqWarden / 2) / (m : ℝ) ∧
          ∀ x : ℝ,
            |(constProdPMF (midpointBlockPMF C m hm) l).toMeasure.real
                {z : Fin l → Fin m → Z |
                  (Real.sqrt ((l : ℝ) * σ_m_sq))⁻¹ *
                    (llrSum C m l hm z - (l : ℝ) * μ_m) ≤ x} -
              cdf (gaussianReal 0 1) x| ≤
              C_BE * ((l : ℝ) / (m : ℝ)) / Real.sqrt (m : ℝ) := by
  obtain ⟨m₀, hm₀_ge1, hvar_bounds⟩ := midpoint_llrBlock_variance_bounds C
  obtain ⟨K₃, hK₃_nn, hK₃⟩ := midpoint_llrBlock_abs_cube_bound C
  let v₀ : ℝ := c₀ * C.chiSqWarden / 2
  have hv₀_pos : 0 < v₀ := div_pos (mul_pos hc₀ C.chiSqWarden_pos) two_pos
  have hsqv₀_pos : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hv₀_pos
  let C_BE : ℝ := max 1 (27 * K₃ / (Real.sqrt v₀) ^ 3)
  have hC_BE_pos : 0 < C_BE := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨m₀, C_BE, hm₀_ge1, hC_BE_pos, fun m l hm hl hm_ge hc₀m ↦ ?_⟩
  obtain ⟨hσ_lo, hσ_hi⟩ := hvar_bounds m hm hm_ge
  refine ⟨hσ_lo, hσ_hi, fun x ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hsqm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let μ_m : ℝ := ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * llrBlock C m hm z
  let σ_m_sq : ℝ :=
    ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * (llrBlock C m hm z - μ_m) ^ 2
  let ρ₃ : ℝ :=
    ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * |llrBlock C m hm z - μ_m| ^ 3
  have hv₀_le : v₀ ≤ (l : ℝ) * σ_m_sq := by
    have h1 : v₀ ≤ ((l : ℝ) / (m : ℝ)) * (C.chiSqWarden / 2) := by
      dsimp only [v₀]
      have := mul_le_mul_of_nonneg_right hc₀m (div_nonneg C.chiSqWarden_pos.le two_pos.le)
      linarith
    have h2 : ((l : ℝ) / (m : ℝ)) * (C.chiSqWarden / 2) ≤ (l : ℝ) * σ_m_sq := by
      have hmul := mul_le_mul_of_nonneg_left hσ_lo hl_pos.le
      linarith [show ((l : ℝ) / (m : ℝ)) * (C.chiSqWarden / 2) =
        (l : ℝ) * ((C.chiSqWarden / 2) / (m : ℝ)) by ring]
    exact h1.trans h2
  have hB_pos : 0 < (l : ℝ) * σ_m_sq := lt_of_lt_of_le hv₀_pos hv₀_le
  have hbe := constProdPMF_sum_berryEsseen (midpointBlockPMF C m hm) l (llrBlock C m hm) hB_pos x
  have hcube_le : ρ₃ ≤ K₃ / ((m : ℝ) * Real.sqrt (m : ℝ)) := hK₃ m hm
  have hden_le : (Real.sqrt v₀) ^ 3 ≤ (Real.sqrt ((l : ℝ) * σ_m_sq)) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hv₀_le) 3
  have hnum_le : 27 * ((l : ℝ) * ρ₃) ≤ 27 * ((l : ℝ) * (K₃ / ((m : ℝ) * Real.sqrt (m : ℝ)))) := by
    gcongr
  have hbound : 27 * ((l : ℝ) * ρ₃) / (Real.sqrt ((l : ℝ) * σ_m_sq)) ^ 3 ≤
      C_BE * ((l : ℝ) / (m : ℝ)) / Real.sqrt (m : ℝ) := by
    calc
      27 * ((l : ℝ) * ρ₃) / (Real.sqrt ((l : ℝ) * σ_m_sq)) ^ 3
          ≤ 27 * ((l : ℝ) * (K₃ / ((m : ℝ) * Real.sqrt (m : ℝ)))) / (Real.sqrt v₀) ^ 3 :=
            div_le_div₀ (by positivity) hnum_le (pow_pos hsqv₀_pos 3) hden_le
      _ = (27 * K₃ / (Real.sqrt v₀) ^ 3) * ((l : ℝ) / (m : ℝ)) / Real.sqrt (m : ℝ) := by
            field_simp [hm_pos.ne', hsqm_pos.ne', hsqv₀_pos.ne']
      _ ≤ C_BE * ((l : ℝ) / (m : ℝ)) / Real.sqrt (m : ℝ) := by
            have hC_le : 27 * K₃ / (Real.sqrt v₀) ^ 3 ≤ C_BE := le_max_right _ _
            gcongr
  exact hbe.trans hbound

end MidpointBerryEsseen

/-! ### 2. Uniform anti-concentration bound for `llrSum` -/

section AntiConcentration

/-- Uniform small-ball anti-concentration bound for $L_{m,\ell}$ under $H_m^{\otimes \ell}$:
for any $0 < c_0 \le c_1$, there exists $c_{F,1} > 0$ depending only on $C, c_0, c_1$ such that
for all $m, \ell \ge 1$ with $c_0 \le \ell / m \le c_1$, all $a \in \mathbb{R}$, and all $s \ge 0$,
$\Pr_{H_m^{\otimes \ell}}\{a \le L_{m,\ell} \le a + s\} \le c_{F,1}(s + m^{-1/2})$. -/
theorem llrSum_antiConcentration {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ c₁) :
    ∃ c_F1 : ℝ, 0 < c_F1 ∧
      ∀ (m l : ℕ) (hm : 0 < m), 0 < l →
        c₀ ≤ (l : ℝ) / (m : ℝ) → (l : ℝ) / (m : ℝ) ≤ c₁ →
        ∀ (a s : ℝ), 0 ≤ s →
          (constProdPMF (midpointBlockPMF C m hm) l).toMeasure.real
              {z : Fin l → Fin m → Z | a ≤ llrSum C m l hm z ∧ llrSum C m l hm z ≤ a + s} ≤
            c_F1 * (s + 1 / Real.sqrt (m : ℝ)) := by
  obtain ⟨m₀, C_BE, hm₀_ge1, hC_BE_pos, hBE⟩ := llrSum_berryEsseen C hc₀
  let v₀ : ℝ := c₀ * C.chiSqWarden / 2
  have hv₀_pos : 0 < v₀ := div_pos (mul_pos hc₀ C.chiSqWarden_pos) two_pos
  have hsqv₀_pos : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hv₀_pos
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_ge1
  let c_small : ℝ := Real.sqrt (m₀ : ℝ)
  let c_large : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ / Real.sqrt v₀ + 2 * C_BE * c₁
  let c_F1 : ℝ := max c_small c_large
  have hc_small_pos : 0 < c_small := Real.sqrt_pos.mpr hm₀_pos
  have hc_F1_pos : 0 < c_F1 := lt_of_lt_of_le hc_small_pos (le_max_left _ _)
  refine ⟨c_F1, hc_F1_pos, fun m l hm hl hlm_lo hlm_hi a s hs ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hsqm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let P : Measure (Fin l → Fin m → Z) := (constProdPMF (midpointBlockPMF C m hm) l).toMeasure
  let E : Set (Fin l → Fin m → Z) :=
    {z : Fin l → Fin m → Z | a ≤ llrSum C m l hm z ∧ llrSum C m l hm z ≤ a + s}
  by_cases hm_lt : m < m₀
  · have hsqm_le : Real.sqrt (m : ℝ) ≤ c_small := Real.sqrt_le_sqrt (by exact_mod_cast hm_lt.le)
    have hinv_ge : 1 / c_small ≤ 1 / Real.sqrt (m : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hsqm_pos hsqm_le
    calc
      P.real E ≤ 1 := measureReal_le_one
      _ = c_small * (1 / c_small) := by field_simp [hc_small_pos.ne']
      _ ≤ c_small * (s + 1 / Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_small_pos.le
      _ ≤ c_F1 * (s + 1 / Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hm_lt
    obtain ⟨hσ_lo, _, hkolm⟩ := hBE m l hm hl hm_lt hlm_lo
    let μ_m : ℝ := ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * llrBlock C m hm z
    let σ_m_sq : ℝ :=
      ∑ z : Fin m → Z, (midpointBlockPMF C m hm z).toReal * (llrBlock C m hm z - μ_m) ^ 2
    let σ_tot : ℝ := Real.sqrt ((l : ℝ) * σ_m_sq)
    have hv₀_le : v₀ ≤ (l : ℝ) * σ_m_sq := by
      have h1 : v₀ ≤ ((l : ℝ) / (m : ℝ)) * (C.chiSqWarden / 2) := by
        dsimp only [v₀]
        have := mul_le_mul_of_nonneg_right hlm_lo (div_nonneg C.chiSqWarden_pos.le two_pos.le)
        linarith
      have h2 : ((l : ℝ) / (m : ℝ)) * (C.chiSqWarden / 2) ≤ (l : ℝ) * σ_m_sq := by
        have hmul := mul_le_mul_of_nonneg_left hσ_lo hl_pos.le
        linarith [show ((l : ℝ) / (m : ℝ)) * (C.chiSqWarden / 2) =
          (l : ℝ) * ((C.chiSqWarden / 2) / (m : ℝ)) by ring]
      exact h1.trans h2
    have hsqv₀_le : Real.sqrt v₀ ≤ σ_tot := Real.sqrt_le_sqrt hv₀_le
    have hσ_tot_pos : 0 < σ_tot := lt_of_lt_of_le hsqv₀_pos hsqv₀_le
    let η : ℝ := 1 / Real.sqrt (m : ℝ)
    have hη_pos : 0 < η := div_pos zero_lt_one hsqm_pos
    let x₁ : ℝ := (a - η - (l : ℝ) * μ_m) / σ_tot
    let x₂ : ℝ := (a + s - (l : ℝ) * μ_m) / σ_tot
    have hx₁₂ : x₁ < x₂ := by
      dsimp only [x₁, x₂]
      exact div_lt_div_of_pos_right (by linarith) hσ_tot_pos
    let A₁ : Set (Fin l → Fin m → Z) :=
      {z : Fin l → Fin m → Z | σ_tot⁻¹ * (llrSum C m l hm z - (l : ℝ) * μ_m) ≤ x₁}
    let A₂ : Set (Fin l → Fin m → Z) :=
      {z : Fin l → Fin m → Z | σ_tot⁻¹ * (llrSum C m l hm z - (l : ℝ) * μ_m) ≤ x₂}
    have hA₁₂ : A₁ ⊆ A₂ := fun z hz ↦ le_trans hz hx₁₂.le
    have hEA : E ⊆ A₂ \ A₁ := by
      intro z ⟨hlo, hhi⟩
      refine ⟨?_, ?_⟩
      · dsimp only [A₂, x₂, Set.mem_ofPred_eq]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (by linarith) hσ_tot_pos.le
      · intro hz1
        dsimp only [A₁, x₁, Set.mem_ofPred_eq] at hz1
        rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hσ_tot_pos] at hz1
        linarith
    have hA₁_meas : MeasurableSet A₁ := (Set.toFinite A₁).measurableSet
    have hP_diff : P.real E ≤ P.real A₂ - P.real A₁ := by
      calc
        P.real E ≤ P.real (A₂ \ A₁) := measureReal_mono hEA
        _ = P.real A₂ - P.real A₁ := measureReal_sdiff hA₁₂ hA₁_meas
    have hkolm₂ := abs_le.mp (hkolm x₂)
    have hkolm₁ := abs_le.mp (hkolm x₁)
    have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).continuousAt
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1) hx₁₂ hcdf_cont.continuousOn
      fun t _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
    have hpdf_le : gaussianPDFReal 0 1 ξ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hexp : Real.exp (-ξ ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])
      have hsp_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ξ ^ 2 / 2)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp hsp_nn
        _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
    have hx_diff : x₂ - x₁ = (s + η) / σ_tot := by
      dsimp only [x₁, x₂]
      ring
    have hcdf_diff : cdf (gaussianReal 0 1) x₂ - cdf (gaussianReal 0 1) x₁ ≤
        ((Real.sqrt (2 * Real.pi))⁻¹ / Real.sqrt v₀) * (s + η) := by
      have h_eq : cdf (gaussianReal 0 1) x₂ - cdf (gaussianReal 0 1) x₁ =
          gaussianPDFReal 0 1 ξ * (x₂ - x₁) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hx₁₂.ne')]
      rw [h_eq, hx_diff]
      have hinv_σ : (s + η) / σ_tot ≤ (s + η) / Real.sqrt v₀ :=
        div_le_div_of_nonneg_left (by positivity) hsqv₀_pos hsqv₀_le
      calc
        gaussianPDFReal 0 1 ξ * ((s + η) / σ_tot)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((s + η) / Real.sqrt v₀) :=
              mul_le_mul hpdf_le hinv_σ (by positivity) (by positivity)
        _ = ((Real.sqrt (2 * Real.pi))⁻¹ / Real.sqrt v₀) * (s + η) := by ring
    have hbe_err : 2 * (C_BE * ((l : ℝ) / (m : ℝ)) / Real.sqrt (m : ℝ)) ≤
        (2 * C_BE * c₁) * (s + η) := by
      have h1 : C_BE * ((l : ℝ) / (m : ℝ)) / Real.sqrt (m : ℝ) ≤
          C_BE * c₁ * η := by
        dsimp only [η]
        rw [mul_one_div]
        gcongr
      have h2 : (2 * C_BE * c₁) * η ≤ (2 * C_BE * c₁) * (s + η) := by
        have hc₁_pos : 0 < c₁ := lt_of_lt_of_le hc₀ hc₁
        nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * C_BE * c₁) hs]
      linarith
    calc
      P.real E ≤ P.real A₂ - P.real A₁ := hP_diff
      _ ≤ (cdf (gaussianReal 0 1) x₂ - cdf (gaussianReal 0 1) x₁) +
            2 * (C_BE * ((l : ℝ) / (m : ℝ)) / Real.sqrt (m : ℝ)) := by
          linarith [hkolm₂.2, hkolm₁.1]
      _ ≤ ((Real.sqrt (2 * Real.pi))⁻¹ / Real.sqrt v₀) * (s + η) +
            (2 * C_BE * c₁) * (s + η) := add_le_add hcdf_diff hbe_err
      _ = c_large * (s + 1 / Real.sqrt (m : ℝ)) := by dsimp only [c_large, η]; ring
      _ ≤ c_F1 * (s + 1 / Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end AntiConcentration

/-! ### 3. Gaussian desmoothing error bounds for `L_{m,l}` and `N_{m,l}` -/

section DesmoothingBounds

private lemma integrable_laplaceKernelDeriv_of_isFiniteMeasure (μ : Measure ℝ)
    [IsFiniteMeasure μ] : Integrable laplaceKernelDeriv μ :=
  Integrable.of_bound measurable_laplaceKernelDeriv.aestronglyMeasurable (1 / 2)
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_laplaceKernelDeriv_le_half x)

/-- Gaussian desmoothing bound for the block log-likelihood ratio sum $L_{m,\ell}$ under
$H_m^{\otimes \ell}$: for $0 < c_0 \le c_1$, there exists $C_{5,L} \ge 0$ depending only on
$C, c_0, c_1$ such that for all $m, \ell \ge 1$ with $c_0 \le \ell / m \le c_1$ and
$G_m \sim \mathcal{N}(0, 1/m)$ independent of $L_{m,\ell}$,
$|\mathbb{E}[h(L_{m,\ell} + G_m)] - \mathbb{E}[h(L_{m,\ell})]| \le C_{5,L} / m$. -/
theorem desmoothing_llrSum_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (C : BinaryCovertDMC Y Z) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ c₁) :
    ∃ C_5L : ℝ, 0 ≤ C_5L ∧
      ∀ (m l : ℕ) (hm : 0 < m), 0 < l →
        c₀ ≤ (l : ℝ) / (m : ℝ) → (l : ℝ) / (m : ℝ) ≤ c₁ →
        let μ_L : Measure ℝ :=
          (constProdPMF (midpointBlockPMF C m hm) l).toMeasure.map (llrSum C m l hm)
        |∫ x : ℝ, laplaceKernel x
              ∂(μ_L ∗ ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0))) -
            ∫ x : ℝ, laplaceKernel x ∂μ_L| ≤
          C_5L / (m : ℝ) := by
  obtain ⟨c_F1, hc_F1_pos, hanti⟩ := llrSum_antiConcentration C hc₀ hc₁
  let C_5L : ℝ := 1 + 2 * c_F1 + c_F1 * Real.sqrt (2 / Real.pi)
  have hC_5L_nn : 0 ≤ C_5L := by positivity
  refine ⟨C_5L, hC_5L_nn, fun m l hm hl hlm_lo hlm_hi ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL_meas : Measurable (llrSum C m l hm) := measurable_of_finite _
  let μ_L : Measure ℝ :=
    (constProdPMF (midpointBlockPMF C m hm) l).toMeasure.map (llrSum C m l hm)
  have hμ_L_prob : IsProbabilityMeasure μ_L :=
    (Measure.isProbabilityMeasure_map_iff hL_meas.aemeasurable).mpr inferInstance
  let G : Measure ℝ := ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0))
  have hconv_int : Integrable laplaceKernel (μ_L ∗ G) :=
    integrable_laplaceKernel_of_isFiniteMeasure (μ_L ∗ G)
  have hμ_int : Integrable laplaceKernel μ_L := integrable_laplaceKernel_of_isFiniteMeasure μ_L
  have hprod1 : Integrable (fun p : ℝ × ℝ ↦ laplaceKernel (p.1 + p.2)) (μ_L.prod G) :=
    Integrable.of_bound
      ((continuous_laplaceKernel.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable) 1
      (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (laplaceKernel_nonneg _)]
        exact laplaceKernel_le_one _)
  have hprod2 : Integrable (fun p : ℝ × ℝ ↦ laplaceKernel p.1) (μ_L.prod G) :=
    hμ_int.comp_fst G
  have hG_id : Integrable (fun y : ℝ ↦ y) G := (memLp_id_gaussianReal 1).integrable le_rfl
  have hprod3 : Integrable (fun p : ℝ × ℝ ↦ p.2 * laplaceKernelDeriv p.1) (μ_L.prod G) := by
    have h := (integrable_laplaceKernelDeriv_of_isFiniteMeasure μ_L).mul_prod hG_id
    refine h.congr (.of_forall fun p ↦ ?_)
    dsimp only
    exact mul_comm _ _
  have hlin_zero : ∫ p : ℝ × ℝ, p.2 * laplaceKernelDeriv p.1 ∂(μ_L.prod G) = 0 := by
    rw [integral_prod _ hprod3]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, y * laplaceKernelDeriv x ∂G = 0 := fun x ↦ by
      rw [integral_mul_const, ProbabilityTheory.integral_id_gaussianReal, zero_mul]
    simp_rw [hinner, integral_zero]
  have hdiff_eq :
      (∫ x : ℝ, laplaceKernel x ∂(μ_L ∗ G)) - ∫ x : ℝ, laplaceKernel x ∂μ_L =
        ∫ p : ℝ × ℝ,
          (laplaceKernel (p.1 + p.2) - laplaceKernel p.1 - p.2 * laplaceKernelDeriv p.1)
          ∂(μ_L.prod G) := by
    have hμ_prod :
        ∫ p : ℝ × ℝ, laplaceKernel p.1 ∂(μ_L.prod G) = ∫ x : ℝ, laplaceKernel x ∂μ_L := by
      rw [integral_prod _ hprod2]
      simp only [integral_const, probReal_univ, one_smul]
    calc
      (∫ x : ℝ, laplaceKernel x ∂(μ_L ∗ G)) - ∫ x : ℝ, laplaceKernel x ∂μ_L
          = (∫ p : ℝ × ℝ, laplaceKernel (p.1 + p.2) ∂(μ_L.prod G)) -
              (∫ p : ℝ × ℝ, laplaceKernel p.1 ∂(μ_L.prod G)) -
              ∫ p : ℝ × ℝ, p.2 * laplaceKernelDeriv p.1 ∂(μ_L.prod G) := by
            rw [integral_conv hconv_int, integral_prod _ hprod1, hμ_prod, hlin_zero, sub_zero]
      _ = (∫ p : ℝ × ℝ, (laplaceKernel (p.1 + p.2) - laplaceKernel p.1) ∂(μ_L.prod G)) -
            ∫ p : ℝ × ℝ, p.2 * laplaceKernelDeriv p.1 ∂(μ_L.prod G) := by
            rw [← integral_sub hprod1 hprod2]
      _ = ∫ p : ℝ × ℝ,
            (laplaceKernel (p.1 + p.2) - laplaceKernel p.1 - p.2 * laplaceKernelDeriv p.1)
            ∂(μ_L.prod G) :=
            (integral_sub (hprod1.sub hprod2) hprod3).symm
  have hG_sq : Integrable (fun y : ℝ ↦ y ^ 2) G := by
    have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1 / (m : ℝ≥0)) 2).integrable_sq
    refine h.congr (.of_forall fun y ↦ ?_)
    simp
  have hsq_int : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ_L.prod G) := hG_sq.comp_snd μ_L
  have habs_G_int : Integrable (fun y : ℝ ↦ |y|) G := hG_id.abs
  have hcross_meas : Measurable (fun p : ℝ × ℝ ↦ if |p.1| ≤ |p.2| then |p.2| else 0) :=
    Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have hcross_int : Integrable (fun p : ℝ × ℝ ↦ if |p.1| ≤ |p.2| then |p.2| else 0)
      (μ_L.prod G) := by
    refine (habs_G_int.comp_snd μ_L).mono' hcross_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs <;> simp [abs_nonneg]
  have hbound1 :
      |∫ x : ℝ, laplaceKernel x ∂(μ_L ∗ G) - ∫ x : ℝ, laplaceKernel x ∂μ_L| ≤
        (∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ_L.prod G)) +
          ∫ p : ℝ × ℝ, (if |p.1| ≤ |p.2| then |p.2| else 0) ∂(μ_L.prod G) := by
    rw [hdiff_eq]
    calc
      |∫ p : ℝ × ℝ,
          (laplaceKernel (p.1 + p.2) - laplaceKernel p.1 - p.2 * laplaceKernelDeriv p.1)
          ∂(μ_L.prod G)|
          ≤ ∫ p : ℝ × ℝ,
              |laplaceKernel (p.1 + p.2) - laplaceKernel p.1 - p.2 * laplaceKernelDeriv p.1|
              ∂(μ_L.prod G) := by
            convert norm_integral_le_integral_norm
              (fun p : ℝ × ℝ ↦ laplaceKernel (p.1 + p.2) - laplaceKernel p.1 -
                p.2 * laplaceKernelDeriv p.1) using 1
      _ ≤ ∫ p : ℝ × ℝ, (p.2 ^ 2 + (if |p.1| ≤ |p.2| then |p.2| else 0)) ∂(μ_L.prod G) :=
            integral_mono ((hprod1.sub hprod2).sub hprod3).abs (hsq_int.add hcross_int)
              fun p ↦ laplaceKernel_perturbation_bound p.1 p.2
      _ = (∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ_L.prod G)) +
            ∫ p : ℝ × ℝ, (if |p.1| ≤ |p.2| then |p.2| else 0) ∂(μ_L.prod G) :=
            integral_add hsq_int hcross_int
  have hterm1 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ_L.prod G) = 1 / (m : ℝ) := by
    rw [integral_prod_symm _ hsq_int]
    simp only [integral_const, probReal_univ, one_smul]
    simpa only [NNReal.coe_natCast] using integral_sq_gaussianReal_inv (m : ℝ≥0)
  have hμ_ic : ∀ y : ℝ, μ_L.real (Icc (-|y|) |y|) ≤
      c_F1 * (2 * |y| + 1 / Real.sqrt (m : ℝ)) := by
    intro y
    have hpre : (llrSum C m l hm) ⁻¹' Icc (-|y|) |y| =
        {z : Fin l → Fin m → Z |
          -|y| ≤ llrSum C m l hm z ∧ llrSum C m l hm z ≤ -|y| + 2 * |y|} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [measureReal_def, Measure.map_apply hL_meas measurableSet_Icc, ← measureReal_def, hpre]
    exact hanti m l hm hl hlm_lo hlm_hi (-|y|) (2 * |y|) (by positivity)
  have hterm2 : ∫ p : ℝ × ℝ, (if |p.1| ≤ |p.2| then |p.2| else 0) ∂(μ_L.prod G) ≤
      (2 * c_F1 + c_F1 * Real.sqrt (2 / Real.pi)) / (m : ℝ) := by
    rw [integral_prod_symm _ hcross_int]
    have hinner_eq : ∀ y : ℝ,
        ∫ x : ℝ, (if |x| ≤ |y| then |y| else 0) ∂μ_L = |y| * μ_L.real (Icc (-|y|) |y|) := by
      intro y
      have hind : (fun x : ℝ ↦ if |x| ≤ |y| then |y| else 0) =
          (Icc (-|y|) |y|).indicator (fun _ ↦ |y|) := by
        ext x
        simp [Set.indicator_apply, abs_le]
      rw [hind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm]
    simp_rw [hinner_eq]
    have hint_lhs : Integrable (fun y : ℝ ↦ |y| * μ_L.real (Icc (-|y|) |y|)) G := by
      have h := hcross_int.integral_prod_right
      refine h.congr (.of_forall fun y ↦ ?_)
      dsimp only
      exact hinner_eq y
    have hint_rhs : Integrable
        (fun y : ℝ ↦ (2 * c_F1) * y ^ 2 + (c_F1 / Real.sqrt (m : ℝ)) * |y|) G :=
      (hG_sq.const_mul _).add (habs_G_int.const_mul _)
    have hpt_le : ∀ y : ℝ, |y| * μ_L.real (Icc (-|y|) |y|) ≤
        (2 * c_F1) * y ^ 2 + (c_F1 / Real.sqrt (m : ℝ)) * |y| := fun y ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hμ_ic y) (abs_nonneg y)
      refine h1.trans_eq ?_
      rw [← sq_abs y]
      ring
    have hint_sq : ∫ y : ℝ, y ^ 2 ∂G = 1 / (m : ℝ) := by
      simpa only [NNReal.coe_natCast] using integral_sq_gaussianReal_inv (m : ℝ≥0)
    have hint_abs : ∫ y : ℝ, |y| ∂G = Real.sqrt (2 / Real.pi) / Real.sqrt (m : ℝ) := by
      have h := integral_abs_gaussianReal_inv (m : ℝ≥0)
      rw [NNReal.coe_natCast, show 2 / (Real.pi * (m : ℝ)) = (2 / Real.pi) / (m : ℝ) by ring,
        Real.sqrt_div (by positivity)] at h
      exact h
    calc
      ∫ y : ℝ, |y| * μ_L.real (Icc (-|y|) |y|) ∂G
          ≤ ∫ y : ℝ, ((2 * c_F1) * y ^ 2 + (c_F1 / Real.sqrt (m : ℝ)) * |y|) ∂G :=
            integral_mono hint_lhs hint_rhs hpt_le
      _ = (2 * c_F1) * (∫ y : ℝ, y ^ 2 ∂G) +
            (c_F1 / Real.sqrt (m : ℝ)) * ∫ y : ℝ, |y| ∂G := by
            rw [integral_add (hG_sq.const_mul _) (habs_G_int.const_mul _),
              integral_const_mul, integral_const_mul]
      _ = (2 * c_F1) * (1 / (m : ℝ)) +
            (c_F1 / Real.sqrt (m : ℝ)) * (Real.sqrt (2 / Real.pi) / Real.sqrt (m : ℝ)) := by
            rw [hint_sq, hint_abs]
      _ = (2 * c_F1 + c_F1 * Real.sqrt (2 / Real.pi)) / (m : ℝ) := by
            have hsqm : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) :=
              Real.sq_sqrt hm_pos.le
            field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
            rw [hsqm]
            ring
  calc
    |∫ x : ℝ, laplaceKernel x ∂(μ_L ∗ G) - ∫ x : ℝ, laplaceKernel x ∂μ_L|
        ≤ 1 / (m : ℝ) + (2 * c_F1 + c_F1 * Real.sqrt (2 / Real.pi)) / (m : ℝ) := by
          linarith [hbound1, hterm1, hterm2]
    _ = C_5L / (m : ℝ) := by dsimp only [C_5L]; ring

/-- Gaussian desmoothing bound for the Gaussian approximation $N_{m,\ell} \sim
\mathcal{N}(0, (\ell / m) \chi_2(Q_1 \| Q_0))$: when $\ell / m \ge c_0 > 0$ and
$G_m \sim \mathcal{N}(0, 1/m)$ is independent of $N_{m,\ell}$,
$|\mathbb{E}[h(N_{m,\ell} + G_m)] - \mathbb{E}[h(N_{m,\ell})]| \le
(1 + 2 / \sqrt{2 \pi c_0 \chi_2(Q_1 \| Q_0)}) / m$. -/
theorem desmoothing_gaussian_le {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (hc₀m : c₀ ≤ (l : ℝ) / (m : ℝ)) :
    let v : ℝ≥0 := (((l : ℝ) * C.chiSqWarden / (m : ℝ)) : ℝ).toNNReal
    |∫ x : ℝ, laplaceKernel x
          ∂(ProbabilityTheory.gaussianReal 0 v ∗ ProbabilityTheory.gaussianReal 0 (1 / (m : ℝ≥0))) -
        ∫ x : ℝ, laplaceKernel x ∂(ProbabilityTheory.gaussianReal 0 v)| ≤
      (1 + 2 / Real.sqrt (2 * Real.pi * (c₀ * C.chiSqWarden))) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hv₀ : 0 < c₀ * C.chiSqWarden := mul_pos hc₀ C.chiSqWarden_pos
  have hv_nn : 0 ≤ (l : ℝ) * C.chiSqWarden / (m : ℝ) :=
    div_nonneg (mul_nonneg hl_pos.le C.chiSqWarden_pos.le) hm_pos.le
  have hv_ge : c₀ * C.chiSqWarden ≤
      ((((l : ℝ) * C.chiSqWarden / (m : ℝ)) : ℝ).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ hv_nn, show (l : ℝ) * C.chiSqWarden / (m : ℝ) =
      ((l : ℝ) / (m : ℝ)) * C.chiSqWarden by ring]
    exact mul_le_mul_of_nonneg_right hc₀m C.chiSqWarden_pos.le
  simpa only [NNReal.coe_natCast] using
    integral_laplaceKernel_gaussianReal_desmooth (m := (m : ℝ≥0)) hv₀ hv_ge

end DesmoothingBounds

end Papers.arxiv_2609_24675

end
