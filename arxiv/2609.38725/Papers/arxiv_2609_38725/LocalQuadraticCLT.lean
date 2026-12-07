module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_38725.Defs

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Normal Approximation from a Local Quadratic Expansion

Threshold-uniform $O(k^{-1/2})$ normal approximation for extended-real-valued functions of the
normalized chi-squared energy $\Upsilon \stackrel{d}{=} \chi_k^2 / k$ admitting a local quadratic
expansion near $1$, for `arXiv:2609.38725v2` under standard Lean axioms:

1. **Normalized chi-squared law, Chernoff concentration, and Berry–Esseen**:
   `normalizedChiSquaredMeasure`, `hasLaw_normalizedSourceEnergy`,
   `chernoff_normalizedChiSquaredMeasure`, and `berryEsseen_normalizedChiSquaredMeasure`.
2. **Quadratic envelope bijections and Gaussian CDF stability**:
   `quadEnvelopePos`, `quadEnvelopeNeg`, `quadEnvelopePosOrderIso`, `quadEnvelopeNegOrderIso`,
   slope bounds, identity comparisons, Gaussian CDF perturbation bounds, and envelope normal
   approximations.
3. **Extended-real centering/scaling, local quadratic expansion, and $C^2$ criterion**:
   `erealCenterScale`, `HasLocalQuadraticExpansion`,
   `normal_approximation_of_local_quadratic_expansion`,
   `normal_approximation_of_local_quadratic_expansion_hasLaw`, and
   `hasLocalQuadraticExpansion_of_contDiffOn`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section II, Proposition 1 (`\label{prop:normal-approximation}`, L736–755) and the sufficient $C^2$
  Taylor condition (L786–790),
- Appendix proof of Proposition 1 (`\label{prop:normal-approximation_proof}`, L1931–2060).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

/-! ### 1. Normalized chi-squared law, Chernoff concentration, and Berry–Esseen -/

/-- Distribution of the normalized chi-squared variable $\Upsilon \stackrel{d}{=} \chi_k^2 / k$,
defined as the pushforward of `TauCeti.Probability.chiSquaredMeasure k` under division by `k`. -/
def normalizedChiSquaredMeasure (k : ℕ) : Measure ℝ :=
  (TauCeti.Probability.chiSquaredMeasure k).map (fun x ↦ x / (k : ℝ))

lemma normalizedChiSquaredMeasure_def (k : ℕ) :
    normalizedChiSquaredMeasure k =
      (TauCeti.Probability.chiSquaredMeasure k).map (fun x ↦ x / (k : ℝ)) :=
  rfl

/-- `normalizedChiSquaredMeasure k` is a probability measure for every `k ≥ 1`. -/
theorem isProbabilityMeasure_normalizedChiSquaredMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (normalizedChiSquaredMeasure k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  rw [normalizedChiSquaredMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Almost-everywhere strict positivity of $\Upsilon \sim \chi_k^2 / k$ for `k ≥ 1`. -/
theorem ae_pos_normalizedChiSquaredMeasure {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ υ ∂normalizedChiSquaredMeasure k, 0 < υ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [normalizedChiSquaredMeasure_def, ae_map_iff (by fun_prop) measurableSet_Ioi]
  filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hk_pos] with x hx
  exact div_pos hx hk_pos

/-- Any function measurable on `(0, ∞)` is almost-everywhere measurable with respect to
`normalizedChiSquaredMeasure k` for `k ≥ 1`. -/
theorem aemeasurable_normalizedChiSquaredMeasure_of_measurable_domRestrict {α : Type*}
    [MeasurableSpace α] [Nonempty α] {k : ℕ} (hk : 1 ≤ k) {f : ℝ → α}
    (hf : Measurable ((Ioi (0 : ℝ)).domRestrict f)) :
    AEMeasurable f (normalizedChiSquaredMeasure k) := by
  classical
  let a₀ : α := Classical.arbitrary α
  let g : ℝ → α := fun υ ↦ if 0 < υ then f υ else a₀
  have hg_meas : Measurable g := by
    intro s hs
    have hpre : g ⁻¹' s =
        Subtype.val '' (((Ioi (0 : ℝ)).domRestrict f) ⁻¹' s) ∪
          (if a₀ ∈ s then Iic (0 : ℝ) else ∅) := by
      ext υ
      by_cases hυ : 0 < υ <;> simp [g, hυ, not_le.mpr, le_of_not_gt]
    rw [hpre]
    refine MeasurableSet.union
      ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr (hf hs)) ?_
    split_ifs <;> simp [measurableSet_Iic]
  refine hg_meas.aemeasurable.congr ?_
  filter_upwards [ae_pos_normalizedChiSquaredMeasure hk] with υ hυ
  simp [g, hυ]

/-- Under `gaussianSourceMeasure k σ` with `k ≥ 1` and `σ ≠ 0`, the normalized source energy
`normalizedSourceEnergy σ` has law `normalizedChiSquaredMeasure k`. -/
theorem hasLaw_normalizedSourceEnergy {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : σ ≠ 0) :
    HasLaw (normalizedSourceEnergy (k := k) σ) (normalizedChiSquaredMeasure k)
      (gaussianSourceMeasure k σ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hσ2_ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hmeas_energy : Measurable (normalizedSourceEnergy (k := k) σ) := by
    rw [funext (normalizedSourceEnergy_def σ)]; fun_prop
  refine ⟨hmeas_energy.aemeasurable, ?_⟩
  rw [gaussianSourceMeasure_eq_map_stdGaussian, Measure.map_map hmeas_energy (by fun_prop)]
  have hcomp :
      normalizedSourceEnergy (k := k) σ ∘ (fun z : EuclideanSpace ℝ (Fin k) ↦ σ • z) =
        (fun x : ℝ ↦ x / (k : ℝ)) ∘ (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2) := by
    funext z
    simp only [Function.comp_apply, normalizedSourceEnergy_def, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    field_simp [hk_ne, hσ2_ne]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin,
    normalizedChiSquaredMeasure_def]

/-- Exponential Chernoff concentration for the normalized chi-squared distribution around `1`:
for every `η ∈ (0, 1)`, there exist `C > 0` and `γ > 0` such that
`ℙ[|Υ - 1| > η] ≤ C * exp(-γ * k)` for all `k ≥ 1`. -/
theorem chernoff_normalizedChiSquaredMeasure {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, 1 ≤ k →
      (normalizedChiSquaredMeasure k).real {υ | η < |υ - 1|} ≤
        C * Real.exp (-γ * (k : ℝ)) := by
  have hη0 : 0 < η := hη.1
  have h1pη : 0 < 1 + η := by linarith [hη.1]
  have h1mη : 0 < 1 - η := by linarith [hη.2]
  let γ₁ : ℝ := (1 / 2 : ℝ) * (η - Real.log (1 + η))
  let γ₂ : ℝ := (1 / 2 : ℝ) * (-η - Real.log (1 - η))
  have hγ₁ : 0 < γ₁ := by
    have h := (Real.log_lt_iff_lt_exp h1pη).mpr (by linarith [Real.add_one_lt_exp hη0.ne'])
    dsimp [γ₁]; linarith
  have hγ₂ : 0 < γ₂ := by
    have h := (Real.log_lt_iff_lt_exp h1mη).mpr
      (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hη0.ne')])
    dsimp [γ₂]; linarith
  let γ : ℝ := min γ₁ γ₂
  refine ⟨2, by norm_num, γ, lt_min hγ₁ hγ₂, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let μ : Measure ℝ := TauCeti.Probability.chiSquaredMeasure k
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  have hmeas_out : MeasurableSet {υ : ℝ | η < |υ - 1|} :=
    measurableSet_lt measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  rw [normalizedChiSquaredMeasure_def, map_measureReal_apply (by fun_prop) hmeas_out]
  have hsub :
      (fun x : ℝ ↦ x / (k : ℝ)) ⁻¹' {υ : ℝ | η < |υ - 1|} ⊆
        {x : ℝ | (1 + η) * (k : ℝ) ≤ id x} ∪ {x : ℝ | id x ≤ (1 - η) * (k : ℝ)} := by
    intro x hx
    change η < |x / (k : ℝ) - 1| at hx
    rcases lt_abs.mp hx with hgt | hlt
    · exact Or.inl (show (1 + η) * (k : ℝ) ≤ x by rw [← le_div_iff₀ hk_pos]; linarith)
    · exact Or.inr (show x ≤ (1 - η) * (k : ℝ) by rw [← div_le_iff₀ hk_pos]; linarith)
  have hmono :
      μ.real ((fun x : ℝ ↦ x / (k : ℝ)) ⁻¹' {υ : ℝ | η < |υ - 1|}) ≤
        μ.real {x : ℝ | (1 + η) * (k : ℝ) ≤ id x} +
          μ.real {x : ℝ | id x ≤ (1 - η) * (k : ℝ)} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  let t₁ : ℝ := η / (2 * (1 + η))
  have ht₁_lt : t₁ < 2⁻¹ := by dsimp [t₁]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hint₁ : Integrable (fun x : ℝ ↦ Real.exp (t₁ * id x)) μ := by
    change t₁ ∈ integrableExpSet id μ
    rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos]
    simpa using ht₁_lt
  have hup : μ.real {x : ℝ | (1 + η) * (k : ℝ) ≤ id x} ≤ Real.exp (-γ₁ * (k : ℝ)) := by
    have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf
      ((1 + η) * (k : ℝ)) (by positivity : 0 ≤ t₁) hint₁
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk_pos.le ht₁_lt] at hch
    have h1m2t₁ : 1 - 2 * t₁ = (1 + η)⁻¹ := by dsimp [t₁]; field_simp [h1pη.ne']; ring
    refine hch.trans_eq ?_
    rw [h1m2t₁, Real.rpow_def_of_pos (inv_pos.mpr h1pη), Real.log_inv, ← Real.exp_add]
    congr 1; dsimp [t₁, γ₁]; field_simp [h1pη.ne']; ring
  let t₂ : ℝ := -η / (2 * (1 - η))
  have ht₂_nonpos : t₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have ht₂_lt : t₂ < 2⁻¹ := by linarith
  have hint₂ : Integrable (fun x : ℝ ↦ Real.exp (t₂ * id x)) μ := by
    change t₂ ∈ integrableExpSet id μ
    rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos]
    simpa using ht₂_lt
  have hlow : μ.real {x : ℝ | id x ≤ (1 - η) * (k : ℝ)} ≤ Real.exp (-γ₂ * (k : ℝ)) := by
    have hch := ProbabilityTheory.measure_le_le_exp_mul_mgf ((1 - η) * (k : ℝ)) ht₂_nonpos hint₂
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk_pos.le ht₂_lt] at hch
    have h1m2t₂ : 1 - 2 * t₂ = (1 - η)⁻¹ := by dsimp [t₂]; field_simp [h1mη.ne']; ring
    refine hch.trans_eq ?_
    rw [h1m2t₂, Real.rpow_def_of_pos (inv_pos.mpr h1mη), Real.log_inv, ← Real.exp_add]
    congr 1; dsimp [t₂, γ₂]; field_simp [h1mη.ne']; ring
  have hexp₁ : Real.exp (-γ₁ * (k : ℝ)) ≤ Real.exp (-γ * (k : ℝ)) :=
    Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hk_pos.le
  have hexp₂ : Real.exp (-γ₂ * (k : ℝ)) ≤ Real.exp (-γ * (k : ℝ)) :=
    Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hk_pos.le
  linarith

/-- Equivalent interval-complement form of `chernoff_normalizedChiSquaredMeasure` on
`(Set.Icc (1 - η) (1 + η))ᶜ`. -/
theorem chernoff_normalizedChiSquaredMeasure_compl_Icc {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, 1 ≤ k →
      (normalizedChiSquaredMeasure k).real (Icc (1 - η) (1 + η))ᶜ ≤
        C * Real.exp (-γ * (k : ℝ)) := by
  obtain ⟨C, hC, γ, hγ, hbound⟩ := chernoff_normalizedChiSquaredMeasure hη
  refine ⟨C, hC, γ, hγ, fun k hk ↦ ?_⟩
  have hset : (Icc (1 - η) (1 + η))ᶜ = {υ : ℝ | η < |υ - 1|} := by
    ext υ
    change ¬(1 - η ≤ υ ∧ υ ≤ 1 + η) ↔ η < |υ - 1|
    rw [← not_le, abs_le]
    exact not_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hset]
  exact hbound k hk

/-- Berry–Esseen normal approximation for the standardized chi-squared variable
$U_k = \sqrt{k / 2} (\Upsilon - 1)$: there exists an absolute constant `C > 0` such that
`sup_u |ℙ[U_k ≤ u] - Φ(u)| ≤ C / √k` and `∀ u, |ℙ[U_k ≤ u] - Φ(u)| ≤ C / √k` for all `k ≥ 1`. -/
theorem berryEsseen_normalizedChiSquaredMeasure :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (⨆ u : ℝ,
          |(normalizedChiSquaredMeasure k).real {υ | √((k : ℝ) / 2) * (υ - 1) ≤ u} -
            cdf (gaussianReal 0 1) u|) ≤ C / √(k : ℝ) ∧
      ∀ u : ℝ,
        |(normalizedChiSquaredMeasure k).real {υ | √((k : ℝ) / 2) * (υ - 1) ≤ u} -
          cdf (gaussianReal 0 1) u| ≤ C / √(k : ℝ) := by
  let ρ : Measure ℝ := TauCeti.Probability.chiSquaredMeasure 1
  let _ : IsProbabilityMeasure ρ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp (j : ℕ) : MeasurePreserving (Y j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hind : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (Y j) (Y 0) P P :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hint3_ρ : Integrable (fun x : ℝ ↦ |x| ^ 3) ρ := by
    refine ((TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff zero_lt_one 3).mpr
      (by norm_num)).congr ?_
    filter_upwards [TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1] with x hx
    rw [abs_of_nonneg hx, ← Real.rpow_natCast x 3]; norm_num
  have hint3 : Integrable (fun ω ↦ |Y 0 ω| ^ 3) P :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp ((hmp 0).map_eq ▸ hint3_ρ)
  have hmean : P[Y 0] = 1 := by
    have hm := integral_map (μ := P) (φ := Y 0) (measurable_pi_apply 0).aemeasurable
      (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hm
    exact hm.symm.trans (TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one)
  have hvar_eq : Var[Y 0; P] = 2 := by
    have hv : Var[Y 0; P] = variance id ρ :=
      IdentDistrib.variance_eq
        ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
          (hmp 0).map_eq.trans Measure.map_id.symm⟩
    exact hv.trans ((TauCeti.Probability.variance_id_chiSquaredMeasure zero_le_one).trans
      (by norm_num))
  have hvar_pos : 0 < Var[Y 0; P] := by rw [hvar_eq]; norm_num
  let C : ℝ := max 1 (27 * (∫ ω, |Y 0 ω - P[Y 0]| ^ 3 ∂P) / (√2) ^ 3)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k hk ↦ ?_⟩
  have hpoint : ∀ u : ℝ,
      |(normalizedChiSquaredMeasure k).real {υ | √((k : ℝ) / 2) * (υ - 1) ≤ u} -
        cdf (gaussianReal 0 1) u| ≤ C / √(k : ℝ) := by
    intro u
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsqk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hbe := ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le
      hind hident hint3 hvar_pos hk
    have hind_fin : iIndepFun (fun (i : Fin k) (ω : ℕ → ℝ) ↦ ω i) P :=
      hind.precomp Fin.val_injective
    have hlaw_sum :
        HasLaw (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range k, Y j ω)
          (TauCeti.Probability.chiSquaredMeasure k) P := by
      have hfin :
          HasLaw (fun ω : ℕ → ℝ ↦ ∑ i : Fin k, ω i)
            (TauCeti.Probability.chiSquaredMeasure k) P := by
        simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hind_fin
          (fun i : Fin k ↦ (hmp i).hasLaw)
      exact hfin.congr (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Y] using (Fin.sum_univ_eq_sum_range ω k).symm)
    have hlaw_norm :
        HasLaw (fun ω : ℕ → ℝ ↦ (∑ j ∈ Finset.range k, Y j ω) / (k : ℝ))
          (normalizedChiSquaredMeasure k) P :=
      (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x / (k : ℝ)).aemeasurable).fun_comp hlaw_sum
    have hprob_eq :
        (normalizedChiSquaredMeasure k).real {υ | √((k : ℝ) / 2) * (υ - 1) ≤ u} =
          P.real {ω | (√Var[Y 0; P] * √(k : ℝ))⁻¹ *
            ∑ j ∈ Finset.range k, (Y j ω - P[Y 0]) ≤ u} := by
      have hmeas_ev : MeasurableSet {υ : ℝ | √((k : ℝ) / 2) * (υ - 1) ≤ u} :=
        measurableSet_le (by fun_prop) measurable_const
      rw [← hlaw_norm.measureReal_eq hmeas_ev]
      congr 1; ext ω
      change √((k : ℝ) / 2) * ((∑ j ∈ Finset.range k, Y j ω) / (k : ℝ) - 1) ≤ u ↔
        (√Var[Y 0; P] * √(k : ℝ))⁻¹ * ∑ j ∈ Finset.range k, (Y j ω - P[Y 0]) ≤ u
      simp only [hvar_eq, hmean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      have halg :
          √((k : ℝ) / 2) * ((∑ j ∈ Finset.range k, Y j ω) / (k : ℝ) - 1) =
            (√2 * √(k : ℝ))⁻¹ * ((∑ j ∈ Finset.range k, Y j ω) - (k : ℝ)) := by
        rw [Real.sqrt_div hk_pos.le]
        have hsq2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hk_pos.ne', hsqk_pos.ne', hsq2]
        rw [Real.sq_sqrt hk_pos.le]
      rw [halg]
    let g : ℝ → ℝ := fun x ↦
      |P.real {ω | (√Var[Y 0; P] * √(k : ℝ))⁻¹ *
        ∑ j ∈ Finset.range k, (Y j ω - P[Y 0]) ≤ x} - cdf (gaussianReal 0 1) x|
    have hbdd : BddAbove (range g) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨x, rfl⟩
      have h0p : 0 ≤ P.real {ω | (√Var[Y 0; P] * √(k : ℝ))⁻¹ *
          ∑ j ∈ Finset.range k, (Y j ω - P[Y 0]) ≤ x} := ENNReal.toReal_nonneg
      have h1p : P.real {ω | (√Var[Y 0; P] * √(k : ℝ))⁻¹ *
          ∑ j ∈ Finset.range k, (Y j ω - P[Y 0]) ≤ x} ≤ 1 := measureReal_le_one
      have h0c : 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _ _
      have h1c : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hprob_eq]
    calc g u ≤ sSup (range g) := le_csSup hbdd ⟨u, rfl⟩
      _ ≤ 27 * (∫ ω, |Y 0 ω - P[Y 0]| ^ 3 ∂P) / ((√Var[Y 0; P]) ^ 3 * √(k : ℝ)) := hbe
      _ = (27 * (∫ ω, |Y 0 ω - P[Y 0]| ^ 3 ∂P) / (√2) ^ 3) / √(k : ℝ) := by
            rw [hvar_eq, div_div]
      _ ≤ C / √(k : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hsqk_pos.le
  exact ⟨ciSup_le hpoint, hpoint⟩

/-! ### 2. Quadratic envelope bijections and normal CDF perturbation -/

/-- Upper quadratic envelope $g_{k, +}(u)$ matching $u + a(1 + u^2) / s$ on $[-\eta s, \eta s]$
and extended continuously with unit slope outside $[-\eta s, \eta s]$. -/
def quadEnvelopePos (a η s u : ℝ) : ℝ :=
  u + a * (1 + (max (-(η * s)) (min (η * s) u)) ^ 2) / s

/-- Lower quadratic envelope $g_{k, -}(u)$ matching $u - a(1 + u^2) / s$ on $[-\eta s, \eta s]$
and extended continuously with unit slope outside $[-\eta s, \eta s]$. -/
def quadEnvelopeNeg (a η s u : ℝ) : ℝ :=
  u - a * (1 + (max (-(η * s)) (min (η * s) u)) ^ 2) / s

lemma quadEnvelopePos_def (a η s u : ℝ) :
    quadEnvelopePos a η s u = u + a * (1 + (max (-(η * s)) (min (η * s) u)) ^ 2) / s :=
  rfl

lemma quadEnvelopeNeg_def (a η s u : ℝ) :
    quadEnvelopeNeg a η s u = u - a * (1 + (max (-(η * s)) (min (η * s) u)) ^ 2) / s :=
  rfl

private def quadEnvelopeSign (σ a η s u : ℝ) : ℝ :=
  u + σ * (a * (1 + (max (-(η * s)) (min (η * s) u)) ^ 2) / s)

private lemma quadEnvelopePos_eq_sign (a η s : ℝ) :
    quadEnvelopePos a η s = quadEnvelopeSign 1 a η s := by
  funext u; simp [quadEnvelopePos, quadEnvelopeSign]

private lemma quadEnvelopeNeg_eq_sign (a η s : ℝ) :
    quadEnvelopeNeg a η s = quadEnvelopeSign (-1) a η s := by
  funext u; simp [quadEnvelopeNeg, quadEnvelopeSign, sub_eq_add_neg]

private lemma clamp_of_abs_le {L u : ℝ} (hu : |u| ≤ L) : max (-L) (min L u) = u := by
  rcases abs_le.mp hu with ⟨h1, h2⟩
  rw [min_eq_right h2, max_eq_right h1]

private lemma abs_clamp_le {L : ℝ} (hL : 0 ≤ L) (u : ℝ) : |max (-L) (min L u)| ≤ L :=
  abs_le.mpr ⟨le_max_left (-L) _, max_le (by linarith) (min_le_left L u)⟩

private lemma clamp_sq_le_sq {L : ℝ} (hL : 0 ≤ L) (u : ℝ) :
    (max (-L) (min L u)) ^ 2 ≤ u ^ 2 := by
  rw [sq_le_sq]
  rcases le_or_gt |u| L with hu | hu
  · rw [clamp_of_abs_le hu]
  · exact (abs_clamp_le hL u).trans hu.le

private lemma clamp_sub_bounds {L u v : ℝ} (huv : u ≤ v) :
    0 ≤ max (-L) (min L v) - max (-L) (min L u) ∧
      max (-L) (min L v) - max (-L) (min L u) ≤ v - u := by
  refine ⟨sub_nonneg.mpr (max_le_max_left (-L) (min_le_min_left L huv)), ?_⟩
  grind

theorem quadEnvelopePos_of_abs_le {a η s u : ℝ} (hu : |u| ≤ η * s) :
    quadEnvelopePos a η s u = u + a * (1 + u ^ 2) / s := by
  rw [quadEnvelopePos_def, clamp_of_abs_le hu]

theorem quadEnvelopeNeg_of_abs_le {a η s u : ℝ} (hu : |u| ≤ η * s) :
    quadEnvelopeNeg a η s u = u - a * (1 + u ^ 2) / s := by
  rw [quadEnvelopeNeg_def, clamp_of_abs_le hu]

theorem continuous_quadEnvelopePos (a η s : ℝ) : Continuous (quadEnvelopePos a η s) := by
  rw [funext (quadEnvelopePos_def a η s)]; fun_prop

theorem continuous_quadEnvelopeNeg (a η s : ℝ) : Continuous (quadEnvelopeNeg a η s) := by
  rw [funext (quadEnvelopeNeg_def a η s)]; fun_prop

private lemma quadEnvelopeSign_sub_bounds {σ a η s u v : ℝ} (hσ : |σ| = 1) (ha : 0 ≤ a)
    (hη : 0 ≤ η) (hs : 0 < s) (haη : a * η ≤ 1 / 8) (huv : u ≤ v) :
    (3 / 4 : ℝ) * (v - u) ≤ quadEnvelopeSign σ a η s v - quadEnvelopeSign σ a η s u ∧
      quadEnvelopeSign σ a η s v - quadEnvelopeSign σ a η s u ≤ (5 / 4 : ℝ) * (v - u) := by
  let L : ℝ := η * s
  have hL : 0 ≤ L := mul_nonneg hη hs.le
  let tv : ℝ := max (-L) (min L v)
  let tu : ℝ := max (-L) (min L u)
  obtain ⟨hd0, hd1⟩ := clamp_sub_bounds (L := L) huv
  have hsum : |tv + tu| ≤ 2 * L :=
    (abs_add_le _ _).trans (by linarith [abs_clamp_le hL v, abs_clamp_le hL u])
  have hprod : |tv + tu| * (tv - tu) ≤ (2 * L) * (v - u) :=
    mul_le_mul hsum hd1 hd0 (by positivity)
  have herr : |σ * (a * (tv ^ 2 - tu ^ 2) / s)| ≤ (1 / 4 : ℝ) * (v - u) := by
    have hfac : tv ^ 2 - tu ^ 2 = (tv + tu) * (tv - tu) := by ring
    rw [hfac, abs_mul, hσ, one_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_pos hs,
      abs_of_nonneg hd0]
    calc a * (|tv + tu| * (tv - tu)) / s
        ≤ a * ((2 * (η * s)) * (v - u)) / s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod ha) hs.le
      _ = 2 * (a * η) * (v - u) := by field_simp [hs.ne']
      _ ≤ (1 / 4 : ℝ) * (v - u) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr huv)
  have hdiff : quadEnvelopeSign σ a η s v - quadEnvelopeSign σ a η s u =
      (v - u) + σ * (a * (tv ^ 2 - tu ^ 2) / s) := by
    dsimp [quadEnvelopeSign, tv, tu, L]; ring
  rcases abs_le.mp herr with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-- Difference-quotient bounds $\frac{3}{4}(v - u) \le g_{k, +}(v) - g_{k, +}(u) \le
\frac{5}{4}(v - u)$ for `u ≤ v` whenever `a ≥ 0`, `η ≥ 0`, `s > 0`, and `a * η ≤ 1 / 8`. -/
theorem quadEnvelopePos_sub_bounds {a η s u v : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) (huv : u ≤ v) :
    (3 / 4 : ℝ) * (v - u) ≤ quadEnvelopePos a η s v - quadEnvelopePos a η s u ∧
      quadEnvelopePos a η s v - quadEnvelopePos a η s u ≤ (5 / 4 : ℝ) * (v - u) := by
  simpa [quadEnvelopePos_eq_sign] using
    quadEnvelopeSign_sub_bounds (by norm_num : |(1 : ℝ)| = 1) ha hη hs haη huv

/-- Difference-quotient bounds $\frac{3}{4}(v - u) \le g_{k, -}(v) - g_{k, -}(u) \le
\frac{5}{4}(v - u)$ for `u ≤ v` whenever `a ≥ 0`, `η ≥ 0`, `s > 0`, and `a * η ≤ 1 / 8`. -/
theorem quadEnvelopeNeg_sub_bounds {a η s u v : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) (huv : u ≤ v) :
    (3 / 4 : ℝ) * (v - u) ≤ quadEnvelopeNeg a η s v - quadEnvelopeNeg a η s u ∧
      quadEnvelopeNeg a η s v - quadEnvelopeNeg a η s u ≤ (5 / 4 : ℝ) * (v - u) := by
  simpa [quadEnvelopeNeg_eq_sign] using
    quadEnvelopeSign_sub_bounds (by norm_num : |(-1 : ℝ)| = 1) ha hη hs haη huv

theorem strictMono_quadEnvelopePos {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) : StrictMono (quadEnvelopePos a η s) :=
  fun _ _ huv ↦ by linarith [(quadEnvelopePos_sub_bounds ha hη hs haη huv.le).1]

theorem strictMono_quadEnvelopeNeg {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) : StrictMono (quadEnvelopeNeg a η s) :=
  fun _ _ huv ↦ by linarith [(quadEnvelopeNeg_sub_bounds ha hη hs haη huv.le).1]

private lemma surjective_of_continuous_of_slope_lower {g : ℝ → ℝ} (hcont : Continuous g)
    (hslope : ∀ {u v : ℝ}, u ≤ v → (3 / 4 : ℝ) * (v - u) ≤ g v - g u) :
    Function.Surjective g := by
  intro w
  let u₁ : ℝ := min 0 ((4 / 3 : ℝ) * (w - g 0))
  let u₂ : ℝ := max 0 ((4 / 3 : ℝ) * (w - g 0))
  have hu₁0 : u₁ ≤ 0 := min_le_left _ _
  have h0u₂ : 0 ≤ u₂ := le_max_left _ _
  have hg₁ : g u₁ ≤ w := by linarith [hslope hu₁0, min_le_right 0 ((4 / 3 : ℝ) * (w - g 0))]
  have hg₂ : w ≤ g u₂ := by linarith [hslope h0u₂, le_max_right 0 ((4 / 3 : ℝ) * (w - g 0))]
  obtain ⟨u, -, hgu⟩ := intermediate_value_Icc (hu₁0.trans h0u₂) hcont.continuousOn ⟨hg₁, hg₂⟩
  exact ⟨u, hgu⟩

theorem surjective_quadEnvelopePos {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) : Function.Surjective (quadEnvelopePos a η s) :=
  surjective_of_continuous_of_slope_lower (continuous_quadEnvelopePos a η s)
    fun huv ↦ (quadEnvelopePos_sub_bounds ha hη hs haη huv).1

theorem surjective_quadEnvelopeNeg {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) : Function.Surjective (quadEnvelopeNeg a η s) :=
  surjective_of_continuous_of_slope_lower (continuous_quadEnvelopeNeg a η s)
    fun huv ↦ (quadEnvelopeNeg_sub_bounds ha hη hs haη huv).1

theorem bijective_quadEnvelopePos {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) : Function.Bijective (quadEnvelopePos a η s) :=
  ⟨(strictMono_quadEnvelopePos ha hη hs haη).injective,
    surjective_quadEnvelopePos ha hη hs haη⟩

theorem bijective_quadEnvelopeNeg {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) : Function.Bijective (quadEnvelopeNeg a η s) :=
  ⟨(strictMono_quadEnvelopeNeg ha hη hs haη).injective,
    surjective_quadEnvelopeNeg ha hη hs haη⟩

/-- Order isomorphism `ℝ ≃o ℝ` induced by `quadEnvelopePos a η s`. -/
def quadEnvelopePosOrderIso {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (quadEnvelopePos a η s)
    (strictMono_quadEnvelopePos ha hη hs haη) (surjective_quadEnvelopePos ha hη hs haη)

/-- Order isomorphism `ℝ ≃o ℝ` induced by `quadEnvelopeNeg a η s`. -/
def quadEnvelopeNegOrderIso {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (quadEnvelopeNeg a η s)
    (strictMono_quadEnvelopeNeg ha hη hs haη) (surjective_quadEnvelopeNeg ha hη hs haη)

@[simp]
theorem quadEnvelopePosOrderIso_apply {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) (u : ℝ) :
    quadEnvelopePosOrderIso ha hη hs haη u = quadEnvelopePos a η s u :=
  rfl

@[simp]
theorem quadEnvelopeNegOrderIso_apply {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (haη : a * η ≤ 1 / 8) (u : ℝ) :
    quadEnvelopeNegOrderIso ha hη hs haη u = quadEnvelopeNeg a η s u :=
  rfl

private lemma abs_quadEnvelopeSign_sub_self_le {σ a η s : ℝ} (hσ : |σ| = 1) (ha : 0 ≤ a)
    (hη : 0 ≤ η) (hs : 0 < s) (u : ℝ) :
    |quadEnvelopeSign σ a η s u - u| ≤ a * (1 + u ^ 2) / s := by
  have hsq : (max (-(η * s)) (min (η * s) u)) ^ 2 ≤ u ^ 2 :=
    clamp_sq_le_sq (mul_nonneg hη hs.le) u
  have hsub : quadEnvelopeSign σ a η s u - u =
      σ * (a * (1 + (max (-(η * s)) (min (η * s) u)) ^ 2) / s) := by
    dsimp [quadEnvelopeSign]; ring
  rw [hsub, abs_mul, hσ, one_mul, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ha) hs.le

/-- Pointwise identity comparison $|g_{k, +}(u) - u| \le a(1 + u^2) / s$ on all of `ℝ`. -/
theorem abs_quadEnvelopePos_sub_self_le {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (u : ℝ) :
    |quadEnvelopePos a η s u - u| ≤ a * (1 + u ^ 2) / s := by
  simpa [quadEnvelopePos_eq_sign] using
    abs_quadEnvelopeSign_sub_self_le (by norm_num : |(1 : ℝ)| = 1) ha hη hs u

/-- Pointwise identity comparison $|g_{k, -}(u) - u| \le a(1 + u^2) / s$ on all of `ℝ`. -/
theorem abs_quadEnvelopeNeg_sub_self_le {a η s : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : 0 < s)
    (u : ℝ) :
    |quadEnvelopeNeg a η s u - u| ≤ a * (1 + u ^ 2) / s := by
  simpa [quadEnvelopeNeg_eq_sign] using
    abs_quadEnvelopeSign_sub_self_le (by norm_num : |(-1 : ℝ)| = 1) ha hη hs u

private lemma norm_deriv_stdNormalCDF_le_exp (x : ℝ) :
    ‖deriv (cdf (gaussianReal 0 1)) x‖ ≤ Real.exp (-x ^ 2 / 2) := by
  have hd : deriv (cdf (gaussianReal 0 1)) x = gaussianPDFReal 0 1 x :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).deriv
  rw [hd, ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, Real.norm_eq_abs]
  have h2pi : 1 ≤ √(2 * Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hexp_pos : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
  rw [show -(x ^ 2) / 2 = -x ^ 2 / 2 by ring, abs_of_nonneg (by positivity)]
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
      ≤ 1 * Real.exp (-x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h2pi) hexp_pos.le
    _ = Real.exp (-x ^ 2 / 2) := one_mul _

private lemma abs_stdNormalCDF_sub_of_envelope {g : ℝ → ℝ} {a s u : ℝ}
    (ha : 1 ≤ a) (hs : 1 / √2 ≤ s)
    (hslope : ∀ {x y : ℝ}, x ≤ y → (3 / 4 : ℝ) * (y - x) ≤ g y - g x)
    (hg0 : |g 0| ≤ a / s)
    (hcomp : |g u - u| ≤ a * (1 + u ^ 2) / s) :
    |cdf (gaussianReal 0 1) (g u) - cdf (gaussianReal 0 1) u| ≤ 33 * a ^ 3 / s := by
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hdiff : ∀ x ∈ uIcc u (g u), DifferentiableAt ℝ (cdf (gaussianReal 0 1)) x := fun x _ ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt
  rcases le_or_gt |u| (4 * (a / s)) with hsmall | hlarge
  · have hmvt : ‖cdf (gaussianReal 0 1) (g u) - cdf (gaussianReal 0 1) u‖ ≤ 1 * ‖g u - u‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le hdiff
        (fun x _ ↦ (norm_deriv_stdNormalCDF_le_exp x).trans
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])))
        (convex_uIcc u (g u)) left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs, one_mul] at hmvt
    have hs2 : (1 / 2 : ℝ) ≤ s ^ 2 := by
      have h1 : (1 / √2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
      have h2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      linarith
    have hu2 : u ^ 2 ≤ 32 * a ^ 2 := by
      have h1 : u ^ 2 ≤ (4 * a / s) ^ 2 := by
        have hs' : |u| ≤ 4 * a / s := by linarith [show 4 * (a / s) = 4 * a / s by ring]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hs' 2
      have h2 : (4 * a / s) ^ 2 ≤ 32 * a ^ 2 := by
        rw [div_pow, div_le_iff₀ (pow_pos hs0 2)]; nlinarith [sq_nonneg a]
      exact h1.trans h2
    calc |cdf (gaussianReal 0 1) (g u) - cdf (gaussianReal 0 1) u|
        ≤ a * (1 + u ^ 2) / s := hmvt.trans hcomp
      _ ≤ a * (1 + 32 * a ^ 2) / s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ha0.le) hs0.le
      _ ≤ 33 * a ^ 3 / s :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a]) hs0.le
  · have hx_sq : ∀ x ∈ uIcc u (g u), u ^ 2 / 4 ≤ x ^ 2 := by
      intro x hx
      rcases abs_le.mp hg0 with ⟨hg0_low, hg0_high⟩
      rcases lt_or_ge 0 u with hu_pos | hu_nonpos
      · rw [abs_of_pos hu_pos] at hlarge
        have hgu_ge : u / 2 ≤ g u := by linarith [hslope hu_pos.le]
        have hx_ge : u / 2 ≤ x := by
          rcases Set.mem_uIcc.mp hx with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;> linarith
        nlinarith
      · have hu_neg : u < 0 := lt_of_le_of_ne hu_nonpos (by
          rintro rfl; simp only [abs_zero] at hlarge
          linarith [div_pos ha0 hs0])
        rw [abs_of_neg hu_neg] at hlarge
        have hgu_le : g u ≤ u / 2 := by linarith [hslope hu_neg.le]
        have hx_le : x ≤ u / 2 := by
          rcases Set.mem_uIcc.mp hx with ⟨_, hx2⟩ | ⟨_, hx2⟩ <;> linarith
        nlinarith
    have hmvt :
        ‖cdf (gaussianReal 0 1) (g u) - cdf (gaussianReal 0 1) u‖ ≤
          Real.exp (-u ^ 2 / 8) * ‖g u - u‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le hdiff
        (fun x hx ↦ (norm_deriv_stdNormalCDF_le_exp x).trans <|
          Real.exp_le_exp.mpr (by linarith [hx_sq x hx]))
        (convex_uIcc u (g u)) left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at hmvt
    have hpoly_exp : (1 + u ^ 2) * Real.exp (-u ^ 2 / 8) ≤ 8 := by
      have hlin : 1 + u ^ 2 ≤ 8 * Real.exp (u ^ 2 / 8) := by
        linarith [Real.add_one_le_exp (u ^ 2 / 8)]
      calc (1 + u ^ 2) * Real.exp (-u ^ 2 / 8)
          ≤ (8 * Real.exp (u ^ 2 / 8)) * Real.exp (-u ^ 2 / 8) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
        _ = 8 * Real.exp (u ^ 2 / 8 + (-u ^ 2 / 8)) := by rw [mul_assoc, ← Real.exp_add]
        _ = 8 := by ring_nf; simp
    calc |cdf (gaussianReal 0 1) (g u) - cdf (gaussianReal 0 1) u|
        ≤ Real.exp (-u ^ 2 / 8) * (a * (1 + u ^ 2) / s) :=
          hmvt.trans (mul_le_mul_of_nonneg_left hcomp (Real.exp_pos _).le)
      _ = a * ((1 + u ^ 2) * Real.exp (-u ^ 2 / 8)) / s := by ring
      _ ≤ a * 8 / s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly_exp ha0.le) hs0.le
      _ ≤ 33 * a ^ 3 / s :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a]) hs0.le

private lemma sqrt_half_pos {k : ℕ} (hk : 1 ≤ k) : 0 < √((k : ℝ) / 2) :=
  Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hk) zero_lt_two)

/-- Uniform Gaussian CDF perturbation bound $|\Phi(w) - \Phi(g_{k, +}^{-1}(w))| \le C / \sqrt{k}$
across all `w : ℝ` and `k ≥ 1`. -/
theorem abs_stdNormalCDF_sub_quadEnvelopePosInv_le {a η : ℝ} (ha : 1 ≤ a) (hη : 0 ≤ η)
    (haη : a * η ≤ 1 / 8) {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    |cdf (gaussianReal 0 1) w -
        cdf (gaussianReal 0 1)
          ((quadEnvelopePosOrderIso (by linarith) hη
              (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hk) zero_lt_two)) haη).symm w)| ≤
      (33 * √2 * a ^ 3) / √(k : ℝ) := by
  have ha0 : 0 ≤ a := by linarith
  let sk : ℝ := √((k : ℝ) / 2)
  have hsk : 0 < sk := sqrt_half_pos hk
  let e := quadEnvelopePosOrderIso ha0 hη hsk haη
  let u := e.symm w
  have hgu : quadEnvelopePos a η sk u = w := e.apply_symm_apply w
  have hsk_ge : 1 / √2 ≤ sk := by
    have hsqk : 1 ≤ √(k : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hk)
    dsimp [sk]; rw [Real.sqrt_div (Nat.cast_nonneg k)]
    exact div_le_div_of_nonneg_right hsqk (Real.sqrt_nonneg 2)
  have hg0 : |quadEnvelopePos a η sk 0| ≤ a / sk := by
    rw [quadEnvelopePos_of_abs_le (by simp [mul_nonneg hη hsk.le])]
    simp [abs_of_nonneg (div_nonneg ha0 hsk.le)]
  have hb := abs_stdNormalCDF_sub_of_envelope ha hsk_ge
    (fun hxy ↦ (quadEnvelopePos_sub_bounds ha0 hη hsk haη hxy).1) hg0
    (abs_quadEnvelopePos_sub_self_le ha0 hη hsk u)
  rw [hgu] at hb
  refine hb.trans_eq ?_
  dsimp [sk]; rw [Real.sqrt_div (Nat.cast_nonneg k)]
  have hsq2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqk : (√(k : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  field_simp [hsq2, hsqk]

/-- Uniform Gaussian CDF perturbation bound $|\Phi(w) - \Phi(g_{k, -}^{-1}(w))| \le C / \sqrt{k}$
across all `w : ℝ` and `k ≥ 1`. -/
theorem abs_stdNormalCDF_sub_quadEnvelopeNegInv_le {a η : ℝ} (ha : 1 ≤ a) (hη : 0 ≤ η)
    (haη : a * η ≤ 1 / 8) {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    |cdf (gaussianReal 0 1) w -
        cdf (gaussianReal 0 1)
          ((quadEnvelopeNegOrderIso (by linarith) hη
              (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hk) zero_lt_two)) haη).symm w)| ≤
      (33 * √2 * a ^ 3) / √(k : ℝ) := by
  have ha0 : 0 ≤ a := by linarith
  let sk : ℝ := √((k : ℝ) / 2)
  have hsk : 0 < sk := sqrt_half_pos hk
  let e := quadEnvelopeNegOrderIso ha0 hη hsk haη
  let u := e.symm w
  have hgu : quadEnvelopeNeg a η sk u = w := e.apply_symm_apply w
  have hsk_ge : 1 / √2 ≤ sk := by
    have hsqk : 1 ≤ √(k : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hk)
    dsimp [sk]; rw [Real.sqrt_div (Nat.cast_nonneg k)]
    exact div_le_div_of_nonneg_right hsqk (Real.sqrt_nonneg 2)
  have hg0 : |quadEnvelopeNeg a η sk 0| ≤ a / sk := by
    rw [quadEnvelopeNeg_of_abs_le (by simp [mul_nonneg hη hsk.le])]
    simp [abs_of_nonneg (div_nonneg ha0 hsk.le)]
  have hb := abs_stdNormalCDF_sub_of_envelope ha hsk_ge
    (fun hxy ↦ (quadEnvelopeNeg_sub_bounds ha0 hη hsk haη hxy).1) hg0
    (abs_quadEnvelopeNeg_sub_self_le ha0 hη hsk u)
  rw [hgu] at hb
  refine hb.trans_eq ?_
  dsimp [sk]; rw [Real.sqrt_div (Nat.cast_nonneg k)]
  have hsq2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqk : (√(k : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  field_simp [hsq2, hsqk]

/-- Normal approximation for both upper and lower quadratic envelopes $g_{k, \pm}(U_k)$:
for `a ≥ 1`, `η ≥ 0`, and `a * η ≤ 1 / 8`, there exists `C > 0` depending only on `a` such that
`|ℙ[g_{k, ±}(U_k) ≤ w] - Φ(w)| ≤ C / √k` uniformly in `w : ℝ` and `k ≥ 1`. -/
theorem berryEsseen_quadEnvelopes {a η : ℝ} (ha : 1 ≤ a) (hη : 0 ≤ η) (haη : a * η ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ w : ℝ,
      |(normalizedChiSquaredMeasure k).real
          {υ | quadEnvelopePos a η (√((k : ℝ) / 2)) (√((k : ℝ) / 2) * (υ - 1)) ≤ w} -
        cdf (gaussianReal 0 1) w| ≤ C / √(k : ℝ) ∧
      |(normalizedChiSquaredMeasure k).real
          {υ | quadEnvelopeNeg a η (√((k : ℝ) / 2)) (√((k : ℝ) / 2) * (υ - 1)) ≤ w} -
        cdf (gaussianReal 0 1) w| ≤ C / √(k : ℝ) := by
  obtain ⟨C_be, hC_be, hbe⟩ := berryEsseen_normalizedChiSquaredMeasure
  have ha0 : 0 ≤ a := by linarith
  let C : ℝ := C_be + 33 * √2 * a ^ 3
  refine ⟨C, by positivity, fun k hk w ↦ ?_⟩
  let sk : ℝ := √((k : ℝ) / 2)
  have hsk : 0 < sk := sqrt_half_pos hk
  let ePos := quadEnvelopePosOrderIso ha0 hη hsk haη
  let eNeg := quadEnvelopeNegOrderIso ha0 hη hsk haη
  have hset_pos :
      {υ : ℝ | quadEnvelopePos a η sk (sk * (υ - 1)) ≤ w} =
        {υ : ℝ | sk * (υ - 1) ≤ ePos.symm w} := by
    ext υ; exact ePos.le_symm_apply.symm
  have hset_neg :
      {υ : ℝ | quadEnvelopeNeg a η sk (sk * (υ - 1)) ≤ w} =
        {υ : ℝ | sk * (υ - 1) ≤ eNeg.symm w} := by
    ext υ; exact eNeg.le_symm_apply.symm
  refine ⟨?_, ?_⟩
  · rw [hset_pos]
    have h1 := (hbe k hk).2 (ePos.symm w)
    have h2 := abs_stdNormalCDF_sub_quadEnvelopePosInv_le ha hη haη hk w
    rw [abs_sub_comm] at h2
    calc |(normalizedChiSquaredMeasure k).real {υ | sk * (υ - 1) ≤ ePos.symm w} -
            cdf (gaussianReal 0 1) w|
        ≤ |(normalizedChiSquaredMeasure k).real {υ | sk * (υ - 1) ≤ ePos.symm w} -
            cdf (gaussianReal 0 1) (ePos.symm w)| +
          |cdf (gaussianReal 0 1) (ePos.symm w) - cdf (gaussianReal 0 1) w| := abs_sub_le _ _ _
      _ ≤ C_be / √(k : ℝ) + (33 * √2 * a ^ 3) / √(k : ℝ) := add_le_add h1 h2
      _ = C / √(k : ℝ) := by dsimp [C]; ring
  · rw [hset_neg]
    have h1 := (hbe k hk).2 (eNeg.symm w)
    have h2 := abs_stdNormalCDF_sub_quadEnvelopeNegInv_le ha hη haη hk w
    rw [abs_sub_comm] at h2
    calc |(normalizedChiSquaredMeasure k).real {υ | sk * (υ - 1) ≤ eNeg.symm w} -
            cdf (gaussianReal 0 1) w|
        ≤ |(normalizedChiSquaredMeasure k).real {υ | sk * (υ - 1) ≤ eNeg.symm w} -
            cdf (gaussianReal 0 1) (eNeg.symm w)| +
          |cdf (gaussianReal 0 1) (eNeg.symm w) - cdf (gaussianReal 0 1) w| := abs_sub_le _ _ _
      _ ≤ C_be / √(k : ℝ) + (33 * √2 * a ^ 3) / √(k : ℝ) := add_le_add h1 h2
      _ = C / √(k : ℝ) := by dsimp [C]; ring

/-! ### 3. Extended-real centering/scaling, local quadratic expansion, and $C^2$ criterion -/

/-- Extended-real centering and positive scaling $(z - b) / s$: maps `⊥` to `⊥`, `⊤` to `⊤`,
and any finite `(y : ℝ)` to `(((y - b) / s : ℝ) : EReal)`. -/
def erealCenterScale (z : EReal) (b s : ℝ) : EReal :=
  EReal.rec ⊥ (fun y : ℝ ↦ (((y - b) / s : ℝ) : EReal)) ⊤ z

lemma erealCenterScale_def (z : EReal) (b s : ℝ) :
    erealCenterScale z b s = EReal.rec ⊥ (fun y : ℝ ↦ (((y - b) / s : ℝ) : EReal)) ⊤ z :=
  rfl

@[simp]
theorem erealCenterScale_bot (b s : ℝ) : erealCenterScale ⊥ b s = ⊥ :=
  EReal.rec_bot _ _ _

@[simp]
theorem erealCenterScale_top (b s : ℝ) : erealCenterScale ⊤ b s = ⊤ :=
  EReal.rec_top _ _ _

@[simp]
theorem erealCenterScale_coe (y b s : ℝ) :
    erealCenterScale (y : EReal) b s = (((y - b) / s : ℝ) : EReal) :=
  EReal.rec_coe _ _ _ y

@[simp]
theorem erealCenterScale_le_coe_iff {z : EReal} {b s w : ℝ} (hs : 0 < s) :
    erealCenterScale z b s ≤ (w : EReal) ↔ z ≤ ((b + s * w : ℝ) : EReal) := by
  induction z using EReal.rec with
  | bot => exact iff_of_true bot_le bot_le
  | top =>
    exact iff_of_false (fun h ↦ EReal.coe_ne_top _ (top_le_iff.mp h))
      (fun h ↦ EReal.coe_ne_top _ (top_le_iff.mp h))
  | coe y =>
    simp only [erealCenterScale_coe, EReal.coe_le_coe_iff, div_le_iff₀ hs]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `fun z ↦ erealCenterScale z b s` is measurable on `EReal` for every `b, s : ℝ`. -/
theorem measurable_erealCenterScale (b s : ℝ) :
    Measurable (fun z : EReal ↦ erealCenterScale z b s) := by
  have heq : (fun z : EReal ↦ erealCenterScale z b s) =
      fun z : EReal ↦
        if z = ⊥ then ⊥ else if z = ⊤ then ⊤ else (((z.toReal - b) / s : ℝ) : EReal) := by
    funext z; induction z using EReal.rec <;> simp
  rw [heq]
  refine Measurable.ite (measurableSet_singleton ⊥) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  exact measurable_coe_real_ereal.comp
    ((measurable_ereal_toReal.sub measurable_const).div_const s)

/-- Composition measurability of `erealCenterScale (f x) b s`. -/
theorem measurable_erealCenterScale_comp {α : Type*} [MeasurableSpace α] {f : α → EReal}
    (hf : Measurable f) (b s : ℝ) :
    Measurable (fun x ↦ erealCenterScale (f x) b s) :=
  (measurable_erealCenterScale b s).comp hf

/-- Almost-everywhere composition measurability of `erealCenterScale (f x) b s`. -/
theorem aemeasurable_erealCenterScale_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EReal} (hf : AEMeasurable f μ) (b s : ℝ) :
    AEMeasurable (fun x ↦ erealCenterScale (f x) b s) μ :=
  (measurable_erealCenterScale b s).comp_aemeasurable hf

/-- Predicate asserting that the sequence of extended-real functions `f k : ℝ → EReal` admits the
local quadratic expansion $|f_k(\upsilon) - b_k - \frac{k}{2}(\upsilon - 1)| \le
C_1 (1 + k (\upsilon - 1)^2)$ for all `k ≥ k₁` and `|υ - 1| ≤ η₁`. -/
def HasLocalQuadraticExpansion (f : ℕ → ℝ → EReal) (b : ℕ → ℝ) (η₁ : ℝ) (k₁ : ℕ)
    (C₁ : ℝ) : Prop :=
  ∀ k ≥ k₁, ∀ υ : ℝ, |υ - 1| ≤ η₁ →
    ∃ y : ℝ, f k υ = (y : EReal) ∧
      |y - b k - ((k : ℝ) / 2) * (υ - 1)| ≤ C₁ * (1 + (k : ℝ) * (υ - 1) ^ 2)

lemma hasLocalQuadraticExpansion_def (f : ℕ → ℝ → EReal) (b : ℕ → ℝ) (η₁ : ℝ) (k₁ : ℕ)
    (C₁ : ℝ) :
    HasLocalQuadraticExpansion f b η₁ k₁ C₁ =
      (∀ k ≥ k₁, ∀ υ : ℝ, |υ - 1| ≤ η₁ →
        ∃ y : ℝ, f k υ = (y : EReal) ∧
          |y - b k - ((k : ℝ) / 2) * (υ - 1)| ≤ C₁ * (1 + (k : ℝ) * (υ - 1) ^ 2)) :=
  rfl

@[simp, grind =]
theorem hasLocalQuadraticExpansion_iff {f : ℕ → ℝ → EReal} {b : ℕ → ℝ} {η₁ : ℝ} {k₁ : ℕ}
    {C₁ : ℝ} :
    HasLocalQuadraticExpansion f b η₁ k₁ C₁ ↔
      ∀ k ≥ k₁, ∀ υ : ℝ, |υ - 1| ≤ η₁ →
        ∃ y : ℝ, f k υ = (y : EReal) ∧
          |y - b k - ((k : ℝ) / 2) * (υ - 1)| ≤ C₁ * (1 + (k : ℝ) * (υ - 1) ^ 2) :=
  Iff.rfl

/-- Pointwise probability-space form of the normal approximation from a local quadratic expansion:
there exist `C > 0` and `k₀ ≥ k₁` depending only on `(η₁, k₁, C₁)` such that for every sequence
`(f, b)` satisfying `HasLocalQuadraticExpansion f b η₁ k₁ C₁` and `AEMeasurable` wrt
`normalizedChiSquaredMeasure k`, and every random variable `ϒ` with law
`normalizedChiSquaredMeasure k` on `(Ω, P)`, the standardized variable
`(f_k(ϒ) - b_k) / √(k / 2)` is uniformly within `C / √k` of `cdf (gaussianReal 0 1)`. -/
theorem abs_sub_stdNormalCDF_le_of_local_quadratic_expansion_hasLaw.{u}
    {η₁ : ℝ} (hη₁ : η₁ ∈ Ioo (0 : ℝ) 1) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, k₁ ≤ k₀ ∧
      ∀ (f : ℕ → ℝ → EReal) (b : ℕ → ℝ),
        (∀ k ≥ k₁, AEMeasurable (f k) (normalizedChiSquaredMeasure k)) →
        HasLocalQuadraticExpansion f b η₁ k₁ C₁ →
        ∀ k ≥ k₀, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ϒ : Ω → ℝ},
          HasLaw ϒ (normalizedChiSquaredMeasure k) P →
          ∀ w : ℝ,
            |P.real {ω | erealCenterScale (f k (ϒ ω)) (b k) (√((k : ℝ) / 2)) ≤ (w : EReal)} -
              cdf (gaussianReal 0 1) w| ≤ C / √(k : ℝ) := by
  let a : ℝ := max 1 (2 * C₁)
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha2C₁ : 2 * C₁ ≤ a := le_max_right _ _
  have ha_pos : 0 < a := by linarith
  let η : ℝ := min η₁ (min (1 / 2 : ℝ) (1 / (8 * a)))
  have hη_pos : 0 < η := lt_min hη₁.1 (lt_min (by norm_num) (by positivity))
  have hη_le_η₁ : η ≤ η₁ := min_le_left _ _
  have hη_lt_one : η < 1 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have haη : a * η ≤ 1 / 8 := by
    have hη_le : η ≤ 1 / (8 * a) := (min_le_right _ _).trans (min_le_right _ _)
    calc a * η ≤ a * (1 / (8 * a)) := mul_le_mul_of_nonneg_left hη_le ha_pos.le
      _ = 1 / 8 := by field_simp [ha_pos.ne']
  obtain ⟨C_ch, hC_ch, γ, hγ, hch⟩ := chernoff_normalizedChiSquaredMeasure ⟨hη_pos, hη_lt_one⟩
  obtain ⟨C_env, hC_env, henv⟩ := berryEsseen_quadEnvelopes ha1 hη_pos.le haη
  let C : ℝ := C_env + C_ch / γ
  refine ⟨C, by positivity, k₁, le_rfl, fun f b hf hloc k hk Ω _ P ϒ hϒ w ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₁.trans hk
  let μ : Measure ℝ := normalizedChiSquaredMeasure k
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedChiSquaredMeasure hk1
  let sk : ℝ := √((k : ℝ) / 2)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsk_pos : 0 < sk := sqrt_half_pos hk1
  let S_w : Set ℝ := {υ | erealCenterScale (f k υ) (b k) sk ≤ (w : EReal)}
  have hnull : NullMeasurableSet S_w (P.map ϒ) := by
    rw [hϒ.map_eq]
    exact (aemeasurable_erealCenterScale_comp (hf k hk) (b k) sk).nullMeasurableSet_preimage
      measurableSet_Iic
  have hprob_eq :
      P.real {ω | erealCenterScale (f k (ϒ ω)) (b k) sk ≤ (w : EReal)} = μ.real S_w := by
    change P.real (ϒ ⁻¹' S_w) = μ.real S_w
    rw [Measure.real_def, Measure.real_def, ← Measure.map_apply₀ hϒ.aemeasurable hnull, hϒ.map_eq]
  rw [hprob_eq]
  have hbracket : ∀ υ : ℝ, |υ - 1| ≤ η →
      (quadEnvelopeNeg a η sk (sk * (υ - 1)) : EReal) ≤ erealCenterScale (f k υ) (b k) sk ∧
        erealCenterScale (f k υ) (b k) sk ≤
          (quadEnvelopePos a η sk (sk * (υ - 1)) : EReal) := by
    intro υ hυ
    obtain ⟨y, hfy, hyb⟩ := hloc k hk υ (hυ.trans hη_le_η₁)
    rw [hfy, erealCenterScale_coe, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    let u : ℝ := sk * (υ - 1)
    have hu_abs : |u| ≤ η * sk := by
      dsimp [u]; rw [abs_mul, abs_of_pos hsk_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hυ hsk_pos.le
    change quadEnvelopeNeg a η sk u ≤ (y - b k) / sk ∧
      (y - b k) / sk ≤ quadEnvelopePos a η sk u
    rw [quadEnvelopeNeg_of_abs_le hu_abs, quadEnvelopePos_of_abs_le hu_abs]
    have hsk_sq : sk ^ 2 = (k : ℝ) / 2 := Real.sq_sqrt (by positivity)
    have hsub_eq :
        (y - b k) / sk - u = (y - b k - ((k : ℝ) / 2) * (υ - 1)) / sk := by
      dsimp [u]; rw [← hsk_sq]; field_simp [hsk_pos.ne']
    have hu2_eq : (k : ℝ) * (υ - 1) ^ 2 = 2 * u ^ 2 := by
      dsimp [u]; rw [mul_pow, hsk_sq]; ring
    have habs_diff : |(y - b k) / sk - u| ≤ a * (1 + u ^ 2) / sk := by
      rw [hsub_eq, abs_div, abs_of_pos hsk_pos]
      refine div_le_div_of_nonneg_right ?_ hsk_pos.le
      calc |y - b k - ((k : ℝ) / 2) * (υ - 1)|
          ≤ C₁ * (1 + (k : ℝ) * (υ - 1) ^ 2) := hyb
        _ = C₁ * (1 + 2 * u ^ 2) := by rw [hu2_eq]
        _ ≤ (2 * C₁) * (1 + u ^ 2) := by nlinarith [sq_nonneg u]
        _ ≤ a * (1 + u ^ 2) := mul_le_mul_of_nonneg_right ha2C₁ (by positivity)
    rcases abs_le.mp habs_diff with ⟨hlow, hhigh⟩
    exact ⟨by linarith, by linarith⟩
  have hsub_up :
      S_w ⊆ {υ | quadEnvelopeNeg a η sk (sk * (υ - 1)) ≤ w} ∪ {υ | η < |υ - 1|} := by
    intro υ hυ
    rcases le_or_gt |υ - 1| η with hgood | hbad
    · exact Or.inl (EReal.coe_le_coe_iff.mp ((hbracket υ hgood).1.trans hυ))
    · exact Or.inr hbad
  have hsub_low :
      {υ | quadEnvelopePos a η sk (sk * (υ - 1)) ≤ w} ⊆ S_w ∪ {υ | η < |υ - 1|} := by
    intro υ hυ
    rcases le_or_gt |υ - 1| η with hgood | hbad
    · exact Or.inl ((hbracket υ hgood).2.trans (EReal.coe_le_coe_iff.mpr hυ))
    · exact Or.inr hbad
  have hp_up :
      μ.real S_w ≤
        μ.real {υ | quadEnvelopeNeg a η sk (sk * (υ - 1)) ≤ w} +
          μ.real {υ | η < |υ - 1|} :=
    (measureReal_mono hsub_up).trans (measureReal_union_le _ _)
  have hp_low :
      μ.real {υ | quadEnvelopePos a η sk (sk * (υ - 1)) ≤ w} ≤
        μ.real S_w + μ.real {υ | η < |υ - 1|} :=
    (measureReal_mono hsub_low).trans (measureReal_union_le _ _)
  have htail : μ.real {υ | η < |υ - 1|} ≤ (C_ch / γ) / √(k : ℝ) := by
    have hsqk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsqk_le_k : √(k : ℝ) ≤ (k : ℝ) := by
      have h1 : 1 ≤ √(k : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hk1)
      calc √(k : ℝ) = 1 * √(k : ℝ) := (one_mul _).symm
        _ ≤ √(k : ℝ) * √(k : ℝ) := mul_le_mul_of_nonneg_right h1 hsqk_pos.le
        _ = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    have hexp_bound : Real.exp (-γ * (k : ℝ)) ≤ (1 / γ) / √(k : ℝ) := by
      have h1 : γ * √(k : ℝ) ≤ Real.exp (γ * (k : ℝ)) :=
        (by linarith [mul_le_mul_of_nonneg_left hsqk_le_k hγ.le] :
          γ * √(k : ℝ) ≤ γ * (k : ℝ) + 1).trans (Real.add_one_le_exp (γ * (k : ℝ)))
      have h2 : γ * √(k : ℝ) * Real.exp (-γ * (k : ℝ)) ≤ 1 := by
        calc γ * √(k : ℝ) * Real.exp (-γ * (k : ℝ))
            ≤ Real.exp (γ * (k : ℝ)) * Real.exp (-γ * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (γ * (k : ℝ) + (-γ * (k : ℝ))) := (Real.exp_add _ _).symm
          _ = 1 := by ring_nf; simp
      rw [div_div, le_div_iff₀ (mul_pos hγ hsqk_pos)]; linarith
    calc μ.real {υ | η < |υ - 1|}
        ≤ C_ch * Real.exp (-γ * (k : ℝ)) := hch k hk1
      _ ≤ C_ch * ((1 / γ) / √(k : ℝ)) := mul_le_mul_of_nonneg_left hexp_bound hC_ch.le
      _ = (C_ch / γ) / √(k : ℝ) := by ring
  obtain ⟨henv_pos, henv_neg⟩ := henv k hk1 w
  rcases abs_le.mp henv_pos with ⟨henv_pos_l, _⟩
  rcases abs_le.mp henv_neg with ⟨_, henv_neg_u⟩
  have hdiv_add : C_env / √(k : ℝ) + (C_ch / γ) / √(k : ℝ) = C / √(k : ℝ) := by dsimp [C]; ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Kolmogorov-supremum probability-space form of the normal approximation from a local quadratic
expansion for arbitrary `HasLaw ϒ (normalizedChiSquaredMeasure k) P` carriers. -/
theorem normal_approximation_of_local_quadratic_expansion_hasLaw.{u}
    {η₁ : ℝ} (hη₁ : η₁ ∈ Ioo (0 : ℝ) 1) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, k₁ ≤ k₀ ∧
      ∀ (f : ℕ → ℝ → EReal) (b : ℕ → ℝ),
        (∀ k ≥ k₁, AEMeasurable (f k) (normalizedChiSquaredMeasure k)) →
        HasLocalQuadraticExpansion f b η₁ k₁ C₁ →
        ∀ k ≥ k₀, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ϒ : Ω → ℝ},
          HasLaw ϒ (normalizedChiSquaredMeasure k) P →
          (⨆ w : ℝ,
            |P.real {ω | erealCenterScale (f k (ϒ ω)) (b k) (√((k : ℝ) / 2)) ≤ (w : EReal)} -
              cdf (gaussianReal 0 1) w|) ≤ C / √(k : ℝ) := by
  obtain ⟨C, hC, k₀, hk₀, hpt⟩ :=
    abs_sub_stdNormalCDF_le_of_local_quadratic_expansion_hasLaw.{u} hη₁ hk₁ hC₁
  exact ⟨C, hC, k₀, hk₀, fun f b hf hloc k hk Ω _ P ϒ hϒ ↦
    ciSup_le (hpt f b hf hloc k hk hϒ)⟩

/-- Pointwise canonical-measure form of the normal approximation from a local quadratic expansion
under `AEMeasurable (f k) (normalizedChiSquaredMeasure k)`. -/
theorem abs_sub_stdNormalCDF_le_of_local_quadratic_expansion
    {η₁ : ℝ} (hη₁ : η₁ ∈ Ioo (0 : ℝ) 1) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, k₁ ≤ k₀ ∧
      ∀ (f : ℕ → ℝ → EReal) (b : ℕ → ℝ),
        (∀ k ≥ k₁, AEMeasurable (f k) (normalizedChiSquaredMeasure k)) →
        HasLocalQuadraticExpansion f b η₁ k₁ C₁ →
        ∀ k ≥ k₀, ∀ w : ℝ,
          |(normalizedChiSquaredMeasure k).real
              {υ | erealCenterScale (f k υ) (b k) (√((k : ℝ) / 2)) ≤ (w : EReal)} -
            cdf (gaussianReal 0 1) w| ≤ C / √(k : ℝ) := by
  obtain ⟨C, hC, k₀, hk₀, hpt⟩ :=
    abs_sub_stdNormalCDF_le_of_local_quadratic_expansion_hasLaw.{0} hη₁ hk₁ hC₁
  exact ⟨C, hC, k₀, hk₀, fun f b hf hloc k hk w ↦
    hpt f b hf hloc k hk HasLaw.id w⟩

/-- Threshold-uniform normal approximation from a local quadratic expansion under
`AEMeasurable (f k) (normalizedChiSquaredMeasure k)`: constants `(C, k₀)` depend only on
`(η₁, k₁, C₁)`. -/
theorem normal_approximation_of_local_quadratic_expansion_aemeasurable
    {η₁ : ℝ} (hη₁ : η₁ ∈ Ioo (0 : ℝ) 1) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, k₁ ≤ k₀ ∧
      ∀ (f : ℕ → ℝ → EReal) (b : ℕ → ℝ),
        (∀ k ≥ k₁, AEMeasurable (f k) (normalizedChiSquaredMeasure k)) →
        HasLocalQuadraticExpansion f b η₁ k₁ C₁ →
        ∀ k ≥ k₀,
          (⨆ w : ℝ,
            |(normalizedChiSquaredMeasure k).real
                {υ | erealCenterScale (f k υ) (b k) (√((k : ℝ) / 2)) ≤ (w : EReal)} -
              cdf (gaussianReal 0 1) w|) ≤ C / √(k : ℝ) := by
  obtain ⟨C, hC, k₀, hk₀, hpt⟩ :=
    abs_sub_stdNormalCDF_le_of_local_quadratic_expansion hη₁ hk₁ hC₁
  exact ⟨C, hC, k₀, hk₀, fun f b hf hloc k hk ↦ ciSup_le (hpt f b hf hloc k hk)⟩

/-- Threshold-uniform normal approximation from a local quadratic expansion for extended-real
sequences `f : ℕ → ℝ → EReal` measurable on `(0, ∞)`: for every `η₁ ∈ (0, 1)`, `k₁ ≥ 1`, and
`C₁ ≥ 0`, there exist `C > 0` and `k₀ ≥ k₁` depending only on `(η₁, k₁, C₁)` such that every
sequence `(f, b)` satisfying `HasLocalQuadraticExpansion f b η₁ k₁ C₁` obeys
`⨆ w : ℝ, |ℙ[(f_k(Υ) - b_k) / √(k / 2) ≤ w] - Φ(w)| ≤ C / √k` for all `k ≥ k₀`. -/
theorem normal_approximation_of_local_quadratic_expansion
    {η₁ : ℝ} (hη₁ : η₁ ∈ Ioo (0 : ℝ) 1) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, k₁ ≤ k₀ ∧
      ∀ (f : ℕ → ℝ → EReal) (b : ℕ → ℝ),
        (∀ k ≥ k₁, Measurable ((Ioi (0 : ℝ)).domRestrict (f k))) →
        HasLocalQuadraticExpansion f b η₁ k₁ C₁ →
        ∀ k ≥ k₀,
          (⨆ w : ℝ,
            |(normalizedChiSquaredMeasure k).real
                {υ | erealCenterScale (f k υ) (b k) (√((k : ℝ) / 2)) ≤ (w : EReal)} -
              cdf (gaussianReal 0 1) w|) ≤ C / √(k : ℝ) := by
  obtain ⟨C, hC, k₀, hk₀, hae⟩ :=
    normal_approximation_of_local_quadratic_expansion_aemeasurable hη₁ hk₁ hC₁
  exact ⟨C, hC, k₀, hk₀, fun f b hf hloc k hk ↦
    hae f b
      (fun j hj ↦ aemeasurable_normalizedChiSquaredMeasure_of_measurable_domRestrict
        (hk₁.trans hj) (hf j hj))
      hloc k hk⟩

/-- Sufficient $C^2$ condition for `HasLocalQuadraticExpansion`: if `h : ℝ → ℝ` is $C^2$ on
`[1 - η₁, 1 + η₁]` with `h 1 = 0` and `deriv h 1 = 1`, and `|r k υ| ≤ M` on `[1 - η₁, 1 + η₁]` for
`k ≥ k₁`, then any sequence `f` agreeing with `b k + (k / 2) * h υ + r k υ` on `[1 - η₁, 1 + η₁]`
satisfies `HasLocalQuadraticExpansion f b η₁ k₁ C₁` for a constant `C₁ ≥ 0`. -/
theorem hasLocalQuadraticExpansion_of_contDiffOn
    {η₁ : ℝ} (hη₁ : 0 < η₁) {k₁ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Icc (1 - η₁) (1 + η₁)))
    (hh1 : h 1 = 0) (hdh1 : deriv h 1 = 1)
    {f : ℕ → ℝ → EReal} {b : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
    (hr : ∀ k ≥ k₁, ∀ υ ∈ Icc (1 - η₁) (1 + η₁), |r k υ| ≤ M)
    (hf : ∀ k ≥ k₁, ∀ υ ∈ Icc (1 - η₁) (1 + η₁),
      f k υ = ((b k + ((k : ℝ) / 2) * h υ + r k υ : ℝ) : EReal)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ HasLocalQuadraticExpansion f b η₁ k₁ C₁ := by
  let S : Set ℝ := Icc (1 - η₁) (1 + η₁)
  have huS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by linarith)
  have h1_mem_Ioo : (1 : ℝ) ∈ Ioo (1 - η₁) (1 + η₁) := ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ S := Ioo_subset_Icc_self h1_mem_Ioo
  have hS_nhds : S ∈ nhds (1 : ℝ) := Icc_mem_nhds h1_mem_Ioo.1 h1_mem_Ioo.2
  have hh_succ : ContDiffOn ℝ ((1 : ℕ) + 1) h S := hh
  obtain ⟨hd_h, -, hh'⟩ := (contDiffOn_succ_iff_derivWithin huS).mp hh_succ
  have hh'_succ : ContDiffOn ℝ ((0 : ℕ) + 1) (derivWithin h S) S := hh'
  obtain ⟨hd_h', -, hh''⟩ := (contDiffOn_succ_iff_derivWithin huS).mp hh'_succ
  obtain ⟨y₀, -, hy₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1, h1_mem⟩ hh''.continuousOn.norm
  let K : ℝ := ‖derivWithin (derivWithin h S) S y₀‖
  have hK_nonneg : 0 ≤ K := norm_nonneg _
  have hh'1 : derivWithin h S 1 = 1 := (derivWithin_of_mem_nhds hS_nhds).trans hdh1
  have hderiv_lip : ∀ t ∈ S, ‖derivWithin h S t - 1‖ ≤ K * ‖t - 1‖ := fun t ht ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le hd_h'
      (fun y hy ↦ hy₀_max hy) (convex_Icc (1 - η₁) (1 + η₁)) h1_mem ht
    rwa [hh'1] at hmvt
  have htaylor : ∀ υ ∈ S, |h υ - (υ - 1)| ≤ K * (υ - 1) ^ 2 := by
    intro υ hυ
    rcases eq_or_ne υ 1 with rfl | hυ1
    · simp [hh1]
    · let J : Set ℝ := uIcc 1 υ
      have hJ_sub : J ⊆ S := uIcc_subset_Icc h1_mem hυ
      have huJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (min_lt_max.mpr hυ1.symm)
      let φ : ℝ → ℝ := fun t ↦ h t - (t - 1)
      have hd_φ : DifferentiableOn ℝ φ J :=
        (hd_h.mono hJ_sub).sub (differentiableOn_id.sub_const 1)
      have hbound_φ : ∀ t ∈ J, ‖derivWithin φ J t‖ ≤ K * |υ - 1| := by
        intro t ht
        have hdt_h : DifferentiableWithinAt ℝ h S t := hd_h t (hJ_sub ht)
        have hdt_id : DifferentiableWithinAt ℝ (fun x : ℝ ↦ x - 1) J t :=
          differentiableWithinAt_id.sub_const 1
        have heq_d : derivWithin φ J t = derivWithin h S t - 1 := by
          change derivWithin (h - fun x ↦ x - 1) J t = _
          rw [derivWithin_sub (hdt_h.mono hJ_sub) hdt_id,
            derivWithin_subset hJ_sub (huJ t ht) hdt_h, derivWithin_sub_const]
          change derivWithin h S t - derivWithin id J t = derivWithin h S t - 1
          rw [(hasDerivWithinAt_id t J).derivWithin (huJ t ht)]
        have ht_le : |t - 1| ≤ |υ - 1| := by
          rcases Set.mem_uIcc.mp ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        rw [heq_d]
        exact (hderiv_lip t (hJ_sub ht)).trans
          (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ht_le hK_nonneg)
      have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le hd_φ hbound_φ
        (convex_uIcc 1 υ) left_mem_uIcc right_mem_uIcc
      simpa [φ, hh1, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using hmvt
  refine ⟨M + K / 2, by positivity, fun k hk υ hυ_abs ↦ ?_⟩
  have hυ_S : υ ∈ S := ⟨by linarith [(abs_le.mp hυ_abs).1], by linarith [(abs_le.mp hυ_abs).2]⟩
  refine ⟨b k + ((k : ℝ) / 2) * h υ + r k υ, hf k hk υ hυ_S, ?_⟩
  have hrew :
      (b k + ((k : ℝ) / 2) * h υ + r k υ) - b k - ((k : ℝ) / 2) * (υ - 1) =
        ((k : ℝ) / 2) * (h υ - (υ - 1)) + r k υ := by ring
  rw [hrew]
  have hprod : 0 ≤ M * ((k : ℝ) * (υ - 1) ^ 2) := by positivity
  have halg :
      (M + K / 2) * (1 + (k : ℝ) * (υ - 1) ^ 2) =
        ((k : ℝ) / 2) * (K * (υ - 1) ^ 2) + M + K / 2 + M * ((k : ℝ) * (υ - 1) ^ 2) := by ring
  calc |((k : ℝ) / 2) * (h υ - (υ - 1)) + r k υ|
      ≤ |((k : ℝ) / 2) * (h υ - (υ - 1))| + |r k υ| := abs_add_le _ _
    _ = ((k : ℝ) / 2) * |h υ - (υ - 1)| + |r k υ| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ((k : ℝ) / 2) * (K * (υ - 1) ^ 2) + M :=
        add_le_add (mul_le_mul_of_nonneg_left (htaylor υ hυ_S) (by positivity)) (hr k hk υ hυ_S)
    _ ≤ (M + K / 2) * (1 + (k : ℝ) * (υ - 1) ^ 2) := by linarith

end Papers.arxiv_2609_38725
