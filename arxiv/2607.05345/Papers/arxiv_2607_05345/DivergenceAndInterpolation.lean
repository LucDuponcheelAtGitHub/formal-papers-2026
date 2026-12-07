module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Pedrotti, Justin Salez, "The
   local product condition implies cutoff", arXiv:2607.05345, https://arxiv.org/abs/2607.05345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import PaperLib.InformationTheory.FDivergence.Basic
import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Total Variation, Pearson Chi-Squared Divergence, and Measure Interpolation

This module formalizes the measure-theoretic total-variation, Pearson $\chi^2$-divergence,
semigroup transfer, and measure-interpolation infrastructure for Francesco Pedrotti and Justin
Salez, *The local product condition implies cutoff* (`arXiv:2607.05345v2`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2607_05345.probTvDist_comp_le`,
  `Papers.arxiv_2607_05345.antitoneOn_probTvDist_semigroup`,
  `Papers.arxiv_2607_05345.absolutelyContinuous_comp_of_invariant`: Markov-kernel
  non-expansiveness of normalized total variation `probTvDist`, antitonicity of
  `t ↦ probTvDist ((P t) ∘ₘ μ₀) π` on `[0, ∞)` along an invariant Markov semigroup, and propagation
  of absolute continuity `μ ≪ π` to `κ ∘ₘ μ ≪ π` under `κ.Invariant π`.
* `Papers.arxiv_2607_05345.chiSqDiv_comp_le`,
  `Papers.arxiv_2607_05345.integral_abs_rnDeriv_sub_one_eq_two_mul_probTvDist`,
  `Papers.arxiv_2607_05345.four_mul_probTvDist_sq_le_chiSqDiv`,
  `Papers.arxiv_2607_05345.probTvDist_le_half_sqrt_toReal_chiSqDiv`: data-processing contraction
  of `InformationTheory.chiSqDiv` along Markov kernels, the $L^1$ Radon–Nikodym representation
  of `2 * probTvDist ν μ` under `ν ≪ μ`, and the unconditional Cauchy–Schwarz comparison
  `4 * d_TV(ν, μ)^2 ≤ χ^2(ν ‖ μ)` together with its real square-root corollary.
* `Papers.arxiv_2607_05345.chiSqDiv_eq_sSup_sq_integral_sub`,
  `Papers.arxiv_2607_05345.chiSqDiv_eq_sSup_sq_integral_sub_of_ne_top`,
  `Papers.arxiv_2607_05345.not_chiSqDiv_eq_sSup_of_ac_ref_bool`: exact variational
  representation of `InformationTheory.chiSqDiv ν μ` under `ν ≪ μ` across all three regimes (`0`,
  finite positive, and `⊤`) over `{f ∈ L^2(μ) | Var_μ(f) = 1}`, its `chiSqDiv ν μ ≠ ⊤` corollary,
  and a two-point counterexample on `Bool` showing that the motivational condition `ν ≪ π` in the
  source display does not suffice when `¬ ν ≪ μ`.
* `Papers.arxiv_2607_05345.memLp_two_markovStepOp`,
  `Papers.arxiv_2607_05345.memLp_two_rnDeriv_comp_of_chiSqDiv_ne_top`,
  `Papers.arxiv_2607_05345.toReal_chiSqDiv_comp_eq_variance_rnDeriv`,
  `Papers.arxiv_2607_05345.variance_rnDeriv_comp_eq_integral_markovStepOp_sub`,
  `Papers.arxiv_2607_05345.sq_integral_markovStepOp_rnDeriv_comp_sub_le`,
  `Papers.arxiv_2607_05345.chiSqDiv_comp_le_mul_of_evariance_markovStepOp_le`,
  `Papers.arxiv_2607_05345.chiSqDiv_comp_le_mul_of_evariance_markovStepOp_le_of_ne_zero`: $L^2$
  regularity of the pushed-forward Radon–Nikodym density `d(κ ∘ₘ ν) / d(κ ∘ₘ μ)`, the double
  identity expressing `χ^2(κ ∘ₘ ν ‖ κ ∘ₘ μ)` as both `Var_{κ ∘ₘ μ}(f)` and
  `∫ (P_κ f) dν - ∫ (P_κ f) dμ`, the Cauchy–Schwarz variance transfer to `Var_μ(P_κ f)`, and the
  single-step `evariance` contraction bridge to `χ^2` contraction.
* `Papers.arxiv_2607_05345.interpMeasure`,
  `Papers.arxiv_2607_05345.inf_real_univ_eq_one_sub_probTvDist`,
  `Papers.arxiv_2607_05345.isProbabilityMeasure_interpMeasure`,
  `Papers.arxiv_2607_05345.absolutelyContinuous_interpMeasure_left`,
  `Papers.arxiv_2607_05345.absolutelyContinuous_interpMeasure_right`,
  `Papers.arxiv_2607_05345.max_eLpNorm_rnDeriv_interpMeasure_le`,
  `Papers.arxiv_2607_05345.exists_interpMeasure`,
  `Papers.arxiv_2607_05345.chiSqDiv_le_of_eLpNorm_rnDeriv_top_le`,
  `Papers.arxiv_2607_05345.max_chiSqDiv_interpMeasure_le`: explicit overlap interpolation measure
  `(1 - d_TV(μ, π))⁻¹ • (μ ⊓ π)`, its $L^\infty$ Radon–Nikodym bounds against `μ` and `π`, and the
  resulting uniform `1 / ε` bound on `max (χ^2(ν ‖ π)) (χ^2(ν ‖ μ))` when `d_TV(μ, π) ≤ 1 - ε`.

## Source correspondence

In `main.tex` (`arXiv:2607.05345v2`):
* Section 1 (lines 90–93) and Section 3, Proof of Lemma 1 (lines 356–360):
  `probTvDist_comp_le`, `antitoneOn_probTvDist_semigroup`, `absolutelyContinuous_comp_of_invariant`.
* Section 3, Eq. (17) (lines 338–342): `chiSqDiv_eq_sSup_sq_integral_sub`,
  `chiSqDiv_eq_sSup_sq_integral_sub_of_ne_top`, `not_chiSqDiv_eq_sSup_of_ac_ref_bool`.
* Section 3, Eq. (18) (lines 344–347) and Proof of Theorem 1 (line 434):
  `integral_abs_rnDeriv_sub_one_eq_two_mul_probTvDist`, `four_mul_probTvDist_sq_le_chiSqDiv`,
  `probTvDist_le_half_sqrt_toReal_chiSqDiv`.
* Section 3, Proof of Lemma 1 (Eqs. (21)–(22), lines 356, 383–393): `chiSqDiv_comp_le`,
  `memLp_two_markovStepOp`,
  `memLp_two_rnDeriv_comp_of_chiSqDiv_ne_top`, `toReal_chiSqDiv_comp_eq_variance_rnDeriv`,
  `variance_rnDeriv_comp_eq_integral_markovStepOp_sub`,
  `sq_integral_markovStepOp_rnDeriv_comp_sub_le`,
  `chiSqDiv_comp_le_mul_of_evariance_markovStepOp_le`.
* Section 3, Lemma 2 (lines 397–417) and Proof of Theorem 1 (lines 421–424):
  `interpMeasure`, `inf_real_univ_eq_one_sub_probTvDist`, `isProbabilityMeasure_interpMeasure`,
  `absolutelyContinuous_interpMeasure_left`, `absolutelyContinuous_interpMeasure_right`,
  `max_eLpNorm_rnDeriv_interpMeasure_le`, `exists_interpMeasure`,
  `chiSqDiv_le_of_eLpNorm_rnDeriv_top_le`, `max_chiSqDiv_interpMeasure_le`.

## Formalization Notes

* In Section 3 (`arXiv:2607.05345v2`, `main.tex` line 339, immediately before Eq. (17)), the
  motivational remark writes `for \nu \ll \pi` when stating the variational identity
  `\chi^2(\nu \Vert \mu) = \sup_{f \in L^2(\mu),\, \mathrm{Var}_\mu(f) = 1}
  (\int f\,\mathrm{d}\nu - \int f\,\mathrm{d}\mu)^2`. This is a minor typographical slip for
  `\nu \ll \mu`: when `\nu \ll \pi` and `\mu \ll \pi` hold without `\nu \ll \mu` (for instance on
  `Bool` with uniform reference measure `\pi = \mathrm{Ber}(1/2)` and point masses
  `\mu = \delta_{\mathrm{false}}`, `\nu = \delta_{\mathrm{true}}`), one has
  `\chi^2(\nu \Vert \mu) = +\infty` whereas `{f \in L^2(\mu) : \mathrm{Var}_\mu(f) = 1}` is empty so
  its supremum in `[0, \infty]` vanishes (`not_chiSqDiv_eq_sSup_of_ac_ref_bool`).
  With `\nu \ll \mu`, `chiSqDiv_eq_sSup_sq_integral_sub` holds directly over
  `{f ∈ L^2(μ) | Var_μ(f) = 1}` (since every `f ∈ L^2(μ)` is `\nu`-integrable when
  `\chi^2(\nu \Vert \mu) < \infty`, while when `\chi^2(\nu \Vert \mu) = +\infty` the supremum over
  `L^2(\mu) \cap L^1(\nu)` already equals `+\infty`). Lemma 1 and all subsequent results in the
  paper are unaffected, as Lemma 1 explicitly assumes `\nu \ll \mu \ll \pi` and uses
  Cauchy–Schwarz directly at Eq. (22).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_05345

/-! ### 1. Total-variation contraction, semigroup antitonicity, and absolute continuity -/

section TotalVariationAndSemigroup

/-- Pushing two probability measures forward along a Markov transition kernel does not increase
their normalized total-variation distance `probTvDist`. -/
theorem probTvDist_comp_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (tvDist_comp_le κ (by simp)) (by norm_num)

/-- Along any continuous-time Markov semigroup `P` leaving a probability measure `π` invariant for
all `t ≥ 0`, the distance to equilibrium `t ↦ probTvDist ((P t) ∘ₘ μ₀) π` is antitone on `[0, ∞)`
from any initial probability distribution `μ₀`. -/
theorem antitoneOn_probTvDist_semigroup {X : Type*} [MeasurableSpace X]
    {P : ℝ → Kernel X X} (hP : IsMarkovSemigroup P)
    {π : Measure X} [IsProbabilityMeasure π] (hπ : ∀ t ≥ 0, (P t).Invariant π)
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] :
    AntitoneOn (fun t ↦ probTvDist ((P t) ∘ₘ μ₀) π) (Set.Ici 0) := by
  intro s hs t _ hst
  have hsub : 0 ≤ t - s := sub_nonneg.mpr hst
  have hMs : IsMarkovKernel (P s) := hP.isMarkovKernel hs
  have hMd : IsMarkovKernel (P (t - s)) := hP.isMarkovKernel hsub
  have ht_eq : P t = P (t - s) ∘ₖ P s := by
    conv_lhs => rw [show t = s + (t - s) by ring]
    exact hP.add_eq_comp hs hsub
  calc probTvDist ((P t) ∘ₘ μ₀) π
      = probTvDist ((P (t - s)) ∘ₘ ((P s) ∘ₘ μ₀)) ((P (t - s)) ∘ₘ π) := by
        rw [ht_eq, ← Measure.comp_assoc, (hπ (t - s) hsub).def]
    _ ≤ probTvDist ((P s) ∘ₘ μ₀) π := probTvDist_comp_le (P (t - s)) ((P s) ∘ₘ μ₀) π

/-- If a transition kernel `κ` leaves `π` invariant (`κ.Invariant π`), then pushing forward any
measure `μ ≪ π` along `κ` preserves absolute continuity with respect to `π`. -/
theorem absolutelyContinuous_comp_of_invariant {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} {π μ : Measure X} (hπ : κ.Invariant π) (hμπ : μ ≪ π) :
    κ ∘ₘ μ ≪ π := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hπs ↦ ?_
  have hbind_π : ∫⁻ x, κ x s ∂π = 0 := by
    rw [← Measure.bind_apply hs κ.aemeasurable, hπ.def, hπs]
  have hae_π : ∀ᵐ x ∂π, κ x s = 0 :=
    (lintegral_eq_zero_iff (κ.measurable_coe hs)).mp hbind_π
  have hae_μ : ∀ᵐ x ∂μ, κ x s = 0 := hμπ.ae_le hae_π
  rw [Measure.bind_apply hs κ.aemeasurable]
  exact (lintegral_eq_zero_iff (κ.measurable_coe hs)).mpr hae_μ

end TotalVariationAndSemigroup

/-! ### 2. Pearson $\chi^2$-divergence data processing and Cauchy–Schwarz total-variation bound -/

section ChiSqAndTotalVariation

private lemma convexOn_sub_one_sq : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
  have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
    (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
  simp only [smul_eq_mul] at h ⊢
  rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h

/-- **Data-processing inequality for Pearson $\chi^2$-divergence**: pushing two probability measures
`ν` and `μ` forward along a Markov kernel `κ` does not increase `InformationTheory.chiSqDiv`. -/
theorem chiSqDiv_comp_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    InformationTheory.chiSqDiv (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ InformationTheory.chiSqDiv ν μ := by
  rw [← InformationTheory.fDiv_sub_one_sq (κ ∘ₘ ν) (κ ∘ₘ μ),
    ← InformationTheory.fDiv_sub_one_sq ν μ]
  exact InformationTheory.fDiv_comp_right_le convexOn_sub_one_sq (by simp) ν μ κ

/-- For probability measures `μ` and `ν` with `ν ≪ μ`, the $L^1(\mu)$ distance of the
Radon–Nikodym density `(ν.rnDeriv μ x).toReal` from `1` equals `2 * probTvDist ν μ`. -/
theorem integral_abs_rnDeriv_sub_one_eq_two_mul_probTvDist {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) :
    ∫ x, |(ν.rnDeriv μ x).toReal - 1| ∂μ = 2 * probTvDist ν μ := by
  have htv : tvDist ν μ = ∫ x, |(ν.rnDeriv μ x).toReal - 1| ∂μ := by
    rw [tvDist_eq_integral_abs_rnDeriv_of_ac hνμ]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ abs_sub_comm _ _)
  rw [probTvDist_def, ← htv]
  ring

/-- **Cauchy–Schwarz total-variation lower bound on $\chi^2$-divergence**: for any two probability
measures `μ` and `ν`, `4 * ENNReal.ofReal (probTvDist ν μ ^ 2) ≤ InformationTheory.chiSqDiv ν μ`. -/
theorem four_mul_probTvDist_sq_le_chiSqDiv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    4 * ENNReal.ofReal (probTvDist ν μ ^ 2) ≤ InformationTheory.chiSqDiv ν μ := by
  by_cases hχ : InformationTheory.chiSqDiv ν μ = ⊤
  · rw [hχ]; exact le_top
  have hνμ : ν ≪ μ := InformationTheory.absolutelyContinuous_of_chiSqDiv_ne_top hχ
  set g : X → ℝ := fun x ↦ |(ν.rnDeriv μ x).toReal - 1|
  have hg_lp : MemLp g 2 μ :=
    (InformationTheory.memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top hχ).abs
  have hg_sq_eq : (fun x ↦ g x ^ 2) = fun x ↦ ((ν.rnDeriv μ x).toReal - 1) ^ 2 := by
    ext x; exact sq_abs _
  have hcs : (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
    have hvar := variance_nonneg g μ
    rw [variance_eq_sub hg_lp] at hvar
    change 0 ≤ (∫ x, g x ^ 2 ∂μ) - (∫ x, g x ∂μ) ^ 2 at hvar
    linarith
  rw [integral_abs_rnDeriv_sub_one_eq_two_mul_probTvDist hνμ, hg_sq_eq,
    InformationTheory.integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv hχ] at hcs
  have h4 : 4 * ENNReal.ofReal (probTvDist ν μ ^ 2) =
      ENNReal.ofReal ((2 * probTvDist ν μ) ^ 2) := by
    rw [show (2 * probTvDist ν μ) ^ 2 = 4 * probTvDist ν μ ^ 2 by ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [h4, ← ENNReal.ofReal_toReal hχ]
  exact ENNReal.ofReal_le_ofReal hcs

/-- Real square-root form of the Cauchy–Schwarz bound: whenever
`InformationTheory.chiSqDiv ν μ ≠ ⊤`, the normalized total-variation distance satisfies
`probTvDist ν μ ≤ (1 / 2) * √((InformationTheory.chiSqDiv ν μ).toReal)`. -/
theorem probTvDist_le_half_sqrt_toReal_chiSqDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : InformationTheory.chiSqDiv ν μ ≠ ⊤) :
    probTvDist ν μ ≤ (1 / 2 : ℝ) * √((InformationTheory.chiSqDiv ν μ).toReal) := by
  have hle := ENNReal.toReal_mono hχ (four_mul_probTvDist_sq_le_chiSqDiv μ ν)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (sq_nonneg _)] at hle
  have hdiv : probTvDist ν μ ^ 2 ≤ (InformationTheory.chiSqDiv ν μ).toReal / 4 := by linarith
  have hsqrt := Real.sqrt_le_sqrt hdiv
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_sq (probTvDist_nonneg ν μ), Real.sqrt_div ENNReal.toReal_nonneg, h4] at hsqrt
  linarith

end ChiSqAndTotalVariation

/-! ### 3. Variational formulation of $\chi^2$-divergence and reference-measure counterexample -/

section VariationalChiSq

private lemma sSup_sq_integral_sub_eq_top_of_chiSqDiv_eq_top {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) (htop : InformationTheory.chiSqDiv ν μ = ⊤) :
    sSup ((fun f : X → ℝ ↦ ENNReal.ofReal ((∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2)) ''
      {f : X → ℝ | MemLp f 2 μ ∧ Integrable f ν ∧ variance f μ = 1}) = ⊤ := by
  set r : X → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
  have hr_meas : Measurable r := (ν.measurable_rnDeriv μ).ennreal_toReal
  have hr_nn : ∀ x, 0 ≤ r x := fun _ ↦ ENNReal.toReal_nonneg
  have hr_int : Integrable r μ := Measure.integrable_toReal_rnDeriv
  have hr_mean : ∫ x, r x ∂μ = 1 := by
    rw [Measure.integral_toReal_rnDeriv hνμ, probReal_univ]
  have hr2_top : ∫⁻ x, ENNReal.ofReal (r x ^ 2) ∂μ = ⊤ := by
    rw [InformationTheory.chiSqDiv_of_ac hνμ] at htop
    have hpt : ∀ x, ENNReal.ofReal ((r x - 1) ^ 2) ≤ ENNReal.ofReal (r x ^ 2) + 1 := fun x ↦ by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sq_nonneg _) zero_le_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [hr_nn x])
    have hle : (⊤ : ℝ≥0∞) ≤ (∫⁻ x, ENNReal.ofReal (r x ^ 2) ∂μ) + 1 := by
      calc (⊤ : ℝ≥0∞)
          = ∫⁻ x, ENNReal.ofReal ((r x - 1) ^ 2) ∂μ := htop.symm
        _ ≤ ∫⁻ x, (ENNReal.ofReal (r x ^ 2) + 1) ∂μ := lintegral_mono hpt
        _ = (∫⁻ x, ENNReal.ofReal (r x ^ 2) ∂μ) + 1 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul]
    rcases eq_top_or_lt_top (∫⁻ x, ENNReal.ofReal (r x ^ 2) ∂μ) with h | hlt
    · exact h
    · exact absurd (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.one_lt_top⟩)) (lt_irrefl ⊤)
  let g : ℕ → X → ℝ := fun n x ↦ min (r x) (n : ℝ)
  have hg_nn : ∀ n x, 0 ≤ g n x := fun n x ↦ le_min (hr_nn x) (Nat.cast_nonneg n)
  have hg_le_r : ∀ n x, g n x ≤ r x := fun n x ↦ min_le_left _ _
  have hg_bm : ∀ n, IsBoundedMeasurable (g n) := fun n ↦
    ⟨hr_meas.min measurable_const, n, fun x ↦ by
      rw [abs_of_nonneg (hg_nn n x)]; exact min_le_right _ _⟩
  have hg_sq_mono : Monotone (fun n x ↦ ENNReal.ofReal (g n x ^ 2)) := fun m n hmn x ↦
    ENNReal.ofReal_le_ofReal <| pow_le_pow_left₀ (hg_nn m x)
      (min_le_min_left (r x) (Nat.cast_le.mpr hmn)) 2
  have hg_sq_iSup : ∀ x, (⨆ n : ℕ, ENNReal.ofReal (g n x ^ 2)) = ENNReal.ofReal (r x ^ 2) := by
    intro x
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (hg_nn n x) (hg_le_r n x) 2)) ?_
    have hceil : g (Nat.ceil (r x)) x = r x := min_eq_left (Nat.le_ceil (r x))
    exact le_iSup_of_le (Nat.ceil (r x)) (by rw [hceil])
  have hiSup_M : (⨆ n : ℕ, ENNReal.ofReal (∫ x, g n x ^ 2 ∂μ)) = ⊤ := by
    have hlint : ∀ n, ENNReal.ofReal (∫ x, g n x ^ 2 ∂μ) = ∫⁻ x, ENNReal.ofReal (g n x ^ 2) ∂μ :=
      fun n ↦ ofReal_integral_eq_lintegral_ofReal ((hg_bm n).pow 2).integrable_finite
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    simp_rw [hlint]
    rw [← lintegral_iSup (fun n ↦ by fun_prop) hg_sq_mono]
    simp_rw [hg_sq_iSup]
    exact hr2_top
  refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
  set K : ℝ := max (c : ℝ) 2
  have hK2 : 2 ≤ K := le_max_right _ _
  have hcK : (c : ℝ) ≤ K := le_max_left _ _
  have hlt_sup : ENNReal.ofReal (K + 2) < ⨆ n : ℕ, ENNReal.ofReal (∫ x, g n x ^ 2 ∂μ) := by
    rw [hiSup_M]; exact ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt_sup
  have hMn_nn : 0 ≤ ∫ x, g n x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hMn_gt : K + 2 < ∫ x, g n x ^ 2 ∂μ :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp hn
  set M := ∫ x, g n x ^ 2 ∂μ
  set m := ∫ x, g n x ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg (hg_nn n)
  have hm_le : m ≤ 1 := (integral_mono (hg_bm n).integrable_finite hr_int (hg_le_r n)).trans_eq
    hr_mean
  have hgn_lp : MemLp (g n) 2 μ :=
    (memLp_two_iff_integrable_sq (hg_bm n).measurable.aestronglyMeasurable).mpr
      ((hg_bm n).pow 2).integrable_finite
  set v := variance (g n) μ
  have hv_eq : v = M - m ^ 2 := variance_eq_sub hgn_lp
  have hv_ge : M - 1 ≤ v := by rw [hv_eq]; nlinarith
  have hv_le : v ≤ M := by rw [hv_eq]; nlinarith
  have hv_pos : 0 < v := by linarith
  have hsqrt_pos : 0 < √v := Real.sqrt_pos.mpr hv_pos
  have hν_ge : M ≤ ∫ x, g n x ∂ν := by
    rw [← integral_toReal_rnDeriv_mul hνμ]
    have hrg_int : Integrable (fun x ↦ r x * g n x) μ :=
      (integrable_toReal_rnDeriv_mul_iff hνμ).mpr (hg_bm n).integrable_finite
    exact integral_mono ((hg_bm n).pow 2).integrable_finite hrg_int fun x ↦ by
      nlinarith [hg_nn n x, hg_le_r n x]
  let f : X → ℝ := fun x ↦ (√v)⁻¹ * g n x
  have hf_mem : f ∈ {h : X → ℝ | MemLp h 2 μ ∧ Integrable h ν ∧ variance h μ = 1} := by
    refine ⟨hgn_lp.const_mul (√v)⁻¹, ((hg_bm n).integrable_finite).const_mul (√v)⁻¹, ?_⟩
    rw [variance_const_mul, inv_pow, Real.sq_sqrt hv_pos.le]
    exact inv_mul_cancel₀ hv_pos.ne'
  have hf_diff : (√v)⁻¹ * (M - 1) ≤ ∫ x, f x ∂ν - ∫ x, f x ∂μ := by
    dsimp [f]
    rw [integral_const_mul, integral_const_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hsqrt_pos.le)
  have hf_sq : K ≤ (∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2 := by
    have hpos_lhs : 0 ≤ (√v)⁻¹ * (M - 1) :=
      mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (by linarith)
    have hsq1 : ((√v)⁻¹ * (M - 1)) ^ 2 ≤ (∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2 :=
      pow_le_pow_left₀ hpos_lhs hf_diff 2
    have hsq_eq : ((√v)⁻¹ * (M - 1)) ^ 2 = (M - 1) ^ 2 / v := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hv_pos.le, div_eq_inv_mul]
    have hKv : K ≤ (M - 1) ^ 2 / v := (le_div_iff₀ hv_pos).mpr (by nlinarith)
    linarith
  calc (c : ℝ≥0∞)
      = ENNReal.ofReal (c : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal hcK
    _ ≤ ENNReal.ofReal ((∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2) := ENNReal.ofReal_le_ofReal hf_sq
    _ ≤ sSup ((fun h : X → ℝ ↦ ENNReal.ofReal ((∫ x, h x ∂ν - ∫ x, h x ∂μ) ^ 2)) ''
          {h : X → ℝ | MemLp h 2 μ ∧ Integrable h ν ∧ variance h μ = 1}) :=
        le_sSup ⟨f, hf_mem, rfl⟩

/-- **Variational formulation of Pearson $\chi^2$-divergence**: for any probability measures `μ` and
`ν` with `ν ≪ μ`, `InformationTheory.chiSqDiv ν μ` equals the supremum in `ℝ≥0∞` of
`(∫ f ∂ν - ∫ f ∂μ) ^ 2` over all observables `f ∈ L^2(μ)` of unit `μ`-variance. -/
theorem chiSqDiv_eq_sSup_sq_integral_sub {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) :
    InformationTheory.chiSqDiv ν μ =
      sSup ((fun f : X → ℝ ↦ ENNReal.ofReal ((∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2)) ''
        {f : X → ℝ | MemLp f 2 μ ∧ variance f μ = 1}) := by
  rcases eq_top_or_lt_top (InformationTheory.chiSqDiv ν μ) with htop | hlt
  · rw [htop]
    refine le_antisymm ?_ le_top
    rw [← sSup_sq_integral_sub_eq_top_of_chiSqDiv_eq_top hνμ htop]
    exact sSup_le_sSup (Set.image_mono fun _ hf ↦ ⟨hf.1, hf.2.2⟩)
  have hχ : InformationTheory.chiSqDiv ν μ ≠ ⊤ := hlt.ne
  apply le_antisymm
  · rcases eq_or_lt_of_le (zero_le : 0 ≤ InformationTheory.chiSqDiv ν μ) with h0 | hpos
    · rw [← h0]; exact zero_le
    set r : X → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
    set v : ℝ := (InformationTheory.chiSqDiv ν μ).toReal
    have hv_pos : 0 < v := ENNReal.toReal_pos hpos.ne' hχ
    have hsqrt_pos : 0 < √v := Real.sqrt_pos.mpr hv_pos
    have hr_lp : MemLp r 2 μ := InformationTheory.memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ
    let f : X → ℝ := fun x ↦ (√v)⁻¹ * r x
    have hf_lp : MemLp f 2 μ := hr_lp.const_mul (√v)⁻¹
    have hf_mem : f ∈ {h : X → ℝ | MemLp h 2 μ ∧ variance h μ = 1} := by
      refine ⟨hf_lp, ?_⟩
      rw [variance_const_mul, InformationTheory.variance_rnDeriv_eq_toReal_chiSqDiv hχ,
        inv_pow, Real.sq_sqrt hv_pos.le]
      exact inv_mul_cancel₀ hv_pos.ne'
    have hf_diff : ∫ x, f x ∂ν - ∫ x, f x ∂μ = √v := by
      dsimp [f]
      rw [InformationTheory.integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top hχ]
      have hmul : (fun x ↦ r x * ((√v)⁻¹ * r x)) = fun x ↦ (√v)⁻¹ * r x ^ 2 := by ext x; ring
      rw [hmul, integral_const_mul, integral_const_mul,
        InformationTheory.integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ,
        Measure.integral_toReal_rnDeriv hνμ, probReal_univ]
      change (√v)⁻¹ * (v + 1) - (√v)⁻¹ * 1 = √v
      calc (√v)⁻¹ * (v + 1) - (√v)⁻¹ * 1
          = (√v)⁻¹ * v := by ring
        _ = (√v)⁻¹ * (√v * √v) := by rw [Real.mul_self_sqrt hv_pos.le]
        _ = √v := inv_mul_cancel_left₀ hsqrt_pos.ne' (√v)
    calc InformationTheory.chiSqDiv ν μ
        = ENNReal.ofReal ((∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2) := by
          rw [hf_diff, Real.sq_sqrt hv_pos.le, ENNReal.ofReal_toReal hχ]
      _ ≤ sSup ((fun h : X → ℝ ↦ ENNReal.ofReal ((∫ x, h x ∂ν - ∫ x, h x ∂μ) ^ 2)) ''
            {h : X → ℝ | MemLp h 2 μ ∧ variance h μ = 1}) :=
          le_sSup ⟨f, hf_mem, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨f, ⟨hf_lp, hf_var⟩, rfl⟩
    have hcs := InformationTheory.abs_integral_sub_integral_le_sqrt_variance_mul_sqrt_chiSqDiv
      hf_lp hχ
    rw [hf_var, Real.sqrt_one, one_mul] at hcs
    have hsq : (∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2 ≤ (InformationTheory.chiSqDiv ν μ).toReal := by
      calc (∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2
          = |∫ x, f x ∂ν - ∫ x, f x ∂μ| ^ 2 := (sq_abs _).symm
        _ ≤ (√(InformationTheory.chiSqDiv ν μ).toReal) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = (InformationTheory.chiSqDiv ν μ).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hχ]
    exact ENNReal.ofReal_le_ofReal hsq

/-- Finite-`χ²` corollary of `chiSqDiv_eq_sSup_sq_integral_sub`, where `ν ≪ μ` follows
automatically from `InformationTheory.chiSqDiv ν μ ≠ ⊤`. -/
theorem chiSqDiv_eq_sSup_sq_integral_sub_of_ne_top {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : InformationTheory.chiSqDiv ν μ ≠ ⊤) :
    InformationTheory.chiSqDiv ν μ =
      sSup ((fun f : X → ℝ ↦ ENNReal.ofReal ((∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2)) ''
        {f : X → ℝ | MemLp f 2 μ ∧ variance f μ = 1}) :=
  chiSqDiv_eq_sSup_sq_integral_sub (InformationTheory.absolutelyContinuous_of_chiSqDiv_ne_top hχ)

/-- **Counterexample to replacing `ν ≪ μ` by `ν ≪ π` in the variational formula**: on `Bool` with
uniform reference measure `π = Ber(1 / 2)` and point masses `μ = Measure.dirac false` and
`ν = Measure.dirac true`, both `ν ≪ π` and `μ ≪ π` hold, yet `chiSqDiv ν μ = ⊤` while the
variational supremum over `{f | MemLp f 2 μ ∧ variance f μ = 1}` equals `0`. -/
theorem not_chiSqDiv_eq_sSup_of_ac_ref_bool :
    let π : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let μ : Measure Bool := Measure.dirac false
    let ν : Measure Bool := Measure.dirac true
    IsProbabilityMeasure π ∧
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧
      ν ≪ π ∧
      μ ≪ π ∧
      InformationTheory.chiSqDiv ν μ = ⊤ ∧
      sSup ((fun f : Bool → ℝ ↦ ENNReal.ofReal ((∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2)) ''
        {f : Bool → ℝ | MemLp f 2 μ ∧ variance f μ = 1}) = 0 ∧
      InformationTheory.chiSqDiv ν μ ≠
        sSup ((fun f : Bool → ℝ ↦ ENNReal.ofReal ((∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2)) ''
          {f : Bool → ℝ | MemLp f 2 μ ∧ variance f μ = 1}) := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let π : Measure Bool := bernoulliMeasure true false q
  let μ : Measure Bool := Measure.dirac false
  let ν : Measure Bool := Measure.dirac true
  have hπ_ne_zero : ∀ b : Bool, π {b} ≠ 0 := by
    intro b
    have hreal : π.real {b} = 1 / 2 := by
      cases b
      · rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
          (by simp) rfl]
        norm_num [q]
      · exact bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true)
          rfl (by simp)
    rw [← ofReal_measureReal (μ := π) (s := {b}), hreal]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hνπ : ν ≪ π := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hπ_ne_zero
  have hμπ : μ ≪ π := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hπ_ne_zero
  have hnot_ac : ¬ ν ≪ μ := by
    intro hac
    have hμ_true : μ {true} = 0 := by
      rw [Measure.dirac_apply' false (measurableSet_singleton true)]; simp
    have hν_true : ν {true} = 1 := by
      rw [Measure.dirac_apply' true (measurableSet_singleton true)]; simp
    exact one_ne_zero (hν_true ▸ hac hμ_true)
  have hχ_top : InformationTheory.chiSqDiv ν μ = ⊤ := InformationTheory.chiSqDiv_of_not_ac hnot_ac
  have hempty : {f : Bool → ℝ | MemLp f 2 μ ∧ variance f μ = 1} = ∅ := by
    ext f
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _
    rw [variance_dirac]
    norm_num
  have hsup_zero :
      sSup ((fun f : Bool → ℝ ↦ ENNReal.ofReal ((∫ x, f x ∂ν - ∫ x, f x ∂μ) ^ 2)) ''
        {f : Bool → ℝ | MemLp f 2 μ ∧ variance f μ = 1}) = 0 := by
    rw [hempty, image_empty, sSup_empty, bot_eq_zero']
  refine ⟨inferInstance, inferInstance, inferInstance, hνπ, hμπ, hχ_top, hsup_zero, ?_⟩
  rw [hχ_top, hsup_zero]
  exact ENNReal.top_ne_zero

end VariationalChiSq

/-! ### 4. Double identity and Cauchy–Schwarz semigroup transfer -/

section SemigroupChiSqTransfer

private lemma integral_comp_eq_integral_markovStepOp {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} {μ : Measure X} {g : X → ℝ} (hg : Integrable g (κ ∘ₘ μ)) :
    ∫ y, g y ∂(κ ∘ₘ μ) = ∫ x, markovStepOp κ g x ∂μ := by
  have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  rw [hcomp] at hg ⊢
  simpa only [Kernel.const_apply, markovStepOp_apply] using Kernel.integral_comp hg

/-- Jensen $L^2$ contraction for `markovStepOp`: for a Markov kernel `κ` and probability measure
`μ`, if `g ∈ L^2(κ ∘ₘ μ)` then `markovStepOp κ g ∈ L^2(μ)`. -/
theorem memLp_two_markovStepOp {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℝ} (hg : MemLp g 2 (κ ∘ₘ μ)) :
    MemLp (markovStepOp κ g) 2 μ := by
  have hg_int : Integrable g (κ ∘ₘ μ) := hg.integrable one_le_two
  have hg_sq : Integrable (fun y ↦ g y ^ 2) (κ ∘ₘ μ) := hg.integrable_sq
  have hPg_int : Integrable (markovStepOp κ g) μ := by
    have h' : Integrable g ((κ ∘ₖ Kernel.const Unit μ) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    simpa only [Kernel.const_apply, markovStepOp_def] using h'.integral_comp
  have hdom : Integrable (fun x ↦ ∫ y, ‖g y ^ 2‖ ∂κ x) μ :=
    Measure.integrable_integral_norm_of_integrable_comp hg_sq
  refine (memLp_two_iff_integrable_sq hPg_int.aestronglyMeasurable).mpr ?_
  refine hdom.mono' (hPg_int.aestronglyMeasurable.pow 2) ?_
  filter_upwards [Measure.ae_integrable_of_integrable_comp hg_int,
    Measure.ae_integrable_of_integrable_comp hg_sq] with x hx_int hx_sq
  have hx_lp : MemLp g 2 (κ x) :=
    (memLp_two_iff_integrable_sq hx_int.aestronglyMeasurable).mpr hx_sq
  have hvar := variance_nonneg g (κ x)
  rw [variance_eq_sub hx_lp] at hvar
  change 0 ≤ (∫ y, g y ^ 2 ∂κ x) - (∫ y, g y ∂κ x) ^ 2 at hvar
  rw [Real.norm_of_nonneg (sq_nonneg _), markovStepOp_apply]
  have hnorm_sq : ∫ y, g y ^ 2 ∂κ x = ∫ y, ‖g y ^ 2‖ ∂κ x :=
    integral_congr_ae (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm)
  linarith

/-- Under `InformationTheory.chiSqDiv ν μ ≠ ⊤`, the pushed-forward Radon–Nikodym density
`x ↦ (((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ)) x).toReal` lies in `L^2(κ ∘ₘ μ)` for any Markov kernel `κ`. -/
theorem memLp_two_rnDeriv_comp_of_chiSqDiv_ne_top {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : InformationTheory.chiSqDiv ν μ ≠ ⊤) :
    MemLp (fun x ↦ (((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ)) x).toReal) 2 (κ ∘ₘ μ) :=
  InformationTheory.memLp_two_rnDeriv_of_chiSqDiv_ne_top
    (ne_top_of_le_ne_top hχ (chiSqDiv_comp_le κ μ ν))

/-- First half of the pushed-forward $\chi^2$ double identity: when `chiSqDiv ν μ ≠ ⊤`,
`(chiSqDiv (κ ∘ₘ ν) (κ ∘ₘ μ)).toReal` equals the `(κ ∘ₘ μ)`-variance of
`x ↦ (((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ)) x).toReal`. -/
theorem toReal_chiSqDiv_comp_eq_variance_rnDeriv {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : InformationTheory.chiSqDiv ν μ ≠ ⊤) :
    (InformationTheory.chiSqDiv (κ ∘ₘ ν) (κ ∘ₘ μ)).toReal =
      variance (fun x ↦ (((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ)) x).toReal) (κ ∘ₘ μ) :=
  (InformationTheory.variance_rnDeriv_eq_toReal_chiSqDiv
    (ne_top_of_le_ne_top hχ (chiSqDiv_comp_le κ μ ν))).symm

/-- Second half of the pushed-forward $\chi^2$ double identity: for
`f x = (((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ)) x).toReal` under `chiSqDiv ν μ ≠ ⊤`,
`variance f (κ ∘ₘ μ) = ∫ x, markovStepOp κ f x ∂ν - ∫ x, markovStepOp κ f x ∂μ`. -/
theorem variance_rnDeriv_comp_eq_integral_markovStepOp_sub {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : InformationTheory.chiSqDiv ν μ ≠ ⊤) :
    let f := fun x ↦ (((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ)) x).toReal
    variance f (κ ∘ₘ μ) = ∫ x, markovStepOp κ f x ∂ν - ∫ x, markovStepOp κ f x ∂μ := by
  intro f
  have hχ_comp : InformationTheory.chiSqDiv (κ ∘ₘ ν) (κ ∘ₘ μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hχ (chiSqDiv_comp_le κ μ ν)
  have hac_comp : κ ∘ₘ ν ≪ κ ∘ₘ μ :=
    InformationTheory.absolutelyContinuous_of_chiSqDiv_ne_top hχ_comp
  have hf_lp : MemLp f 2 (κ ∘ₘ μ) := memLp_two_rnDeriv_comp_of_chiSqDiv_ne_top κ hχ
  have hf_int_μ : Integrable f (κ ∘ₘ μ) := hf_lp.integrable one_le_two
  have hf_int_ν : Integrable f (κ ∘ₘ ν) :=
    InformationTheory.integrable_of_memLp_two_of_chiSqDiv_ne_top hf_lp hχ_comp
  have hf_mean : ∫ y, f y ∂(κ ∘ₘ μ) = 1 := by
    dsimp [f]
    rw [Measure.integral_toReal_rnDeriv hac_comp, probReal_univ]
  have hf_sq : ∫ y, f y ^ 2 ∂(κ ∘ₘ μ) = ∫ y, f y ∂(κ ∘ₘ ν) := by
    dsimp [f]
    rw [InformationTheory.integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top hχ_comp]
    congr 1 with y
    ring
  rw [variance_eq_sub hf_lp]
  change (∫ y, f y ^ 2 ∂(κ ∘ₘ μ)) - (∫ y, f y ∂(κ ∘ₘ μ)) ^ 2 =
    ∫ x, markovStepOp κ f x ∂ν - ∫ x, markovStepOp κ f x ∂μ
  rw [hf_sq, integral_comp_eq_integral_markovStepOp hf_int_ν,
    ← integral_comp_eq_integral_markovStepOp hf_int_μ, hf_mean]
  ring

/-- Cauchy–Schwarz semigroup transfer bound: for `f x = (((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ)) x).toReal`
under `chiSqDiv ν μ ≠ ⊤`, the squared expectation gap of `markovStepOp κ f` between `ν` and `μ` is
at most `(chiSqDiv ν μ).toReal * variance (markovStepOp κ f) μ`. -/
theorem sq_integral_markovStepOp_rnDeriv_comp_sub_le {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : InformationTheory.chiSqDiv ν μ ≠ ⊤) :
    let f := fun x ↦ (((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ)) x).toReal
    (∫ x, markovStepOp κ f x ∂ν - ∫ x, markovStepOp κ f x ∂μ) ^ 2 ≤
      (InformationTheory.chiSqDiv ν μ).toReal * variance (markovStepOp κ f) μ := by
  intro f
  have hPf_lp : MemLp (markovStepOp κ f) 2 μ :=
    memLp_two_markovStepOp κ (memLp_two_rnDeriv_comp_of_chiSqDiv_ne_top κ hχ)
  have hcs := InformationTheory.abs_integral_sub_integral_le_sqrt_variance_mul_sqrt_chiSqDiv
    hPf_lp hχ
  calc (∫ x, markovStepOp κ f x ∂ν - ∫ x, markovStepOp κ f x ∂μ) ^ 2
      = |∫ x, markovStepOp κ f x ∂ν - ∫ x, markovStepOp κ f x ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (√(variance (markovStepOp κ f) μ) * √(InformationTheory.chiSqDiv ν μ).toReal) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = (InformationTheory.chiSqDiv ν μ).toReal * variance (markovStepOp κ f) μ := by
        rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt ENNReal.toReal_nonneg,
          mul_comm]

/-- **Variance-contraction to $\chi^2$-contraction bridge**: for probability measures `μ` and `ν`
with `ν ≪ μ`, a Markov kernel `κ`, and any `c : ℝ≥0∞` (including `c = 0` and `c = ⊤`, and allowing
`chiSqDiv ν μ = ⊤`), if `evariance (markovStepOp κ g) μ ≤ c * evariance g (κ ∘ₘ μ)` for all
measurable `g ∈ L^2(κ ∘ₘ μ)`, then
`InformationTheory.chiSqDiv (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ InformationTheory.chiSqDiv ν μ * c`. -/
theorem chiSqDiv_comp_le_mul_of_evariance_markovStepOp_le {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) {c : ℝ≥0∞}
    (hvar : ∀ g : X → ℝ, Measurable g → MemLp g 2 (κ ∘ₘ μ) →
      evariance (markovStepOp κ g) μ ≤ c * evariance g (κ ∘ₘ μ)) :
    InformationTheory.chiSqDiv (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ InformationTheory.chiSqDiv ν μ * c := by
  rcases eq_or_ne c 0 with rfl | hc0
  · suffices heq : κ ∘ₘ ν = κ ∘ₘ μ by rw [heq, InformationTheory.chiSqDiv_self]; exact zero_le
    ext B hB
    let g : X → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
    have hg_meas : Measurable g := measurable_const.indicator hB
    have hg_bm : IsBoundedMeasurable g :=
      ⟨hg_meas, 1, fun x ↦ by dsimp [g]; by_cases hx : x ∈ B <;> simp [hx]⟩
    have hg_lp : MemLp g 2 (κ ∘ₘ μ) := (memLp_const (1 : ℝ)).indicator hB.nullMeasurableSet
    have hPg_meas : Measurable (markovStepOp κ g) :=
      hg_meas.stronglyMeasurable.integral_kernel.measurable
    have hevar0 : evariance (markovStepOp κ g) μ = 0 := by
      have hle := hvar g hg_meas hg_lp
      rwa [zero_mul, nonpos_iff_eq_zero] at hle
    have hae_μ : markovStepOp κ g =ᵐ[μ] fun _ ↦ ∫ x, markovStepOp κ g x ∂μ :=
      (evariance_eq_zero_iff hPg_meas.aemeasurable).mp hevar0
    have hae_ν : markovStepOp κ g =ᵐ[ν] fun _ ↦ ∫ x, markovStepOp κ g x ∂μ := hνμ.ae_le hae_μ
    have hint_eq : ∫ x, markovStepOp κ g x ∂ν = ∫ x, markovStepOp κ g x ∂μ := by
      rw [integral_congr_ae hae_ν, integral_const, probReal_univ, one_smul]
    have hreal_eq : (κ ∘ₘ ν).real B = (κ ∘ₘ μ).real B := by
      rw [← integral_indicator_one hB, ← integral_indicator_one hB]
      change ∫ y, g y ∂(κ ∘ₘ ν) = ∫ y, g y ∂(κ ∘ₘ μ)
      rw [integral_comp_eq_integral_markovStepOp hg_bm.integrable_finite,
        integral_comp_eq_integral_markovStepOp hg_bm.integrable_finite, hint_eq]
    rw [← ofReal_measureReal (μ := κ ∘ₘ ν) (s := B),
      ← ofReal_measureReal (μ := κ ∘ₘ μ) (s := B), hreal_eq]
  rcases eq_top_or_lt_top (InformationTheory.chiSqDiv ν μ) with hχ_top | hχ_lt
  · rw [hχ_top, ENNReal.top_mul hc0]; exact le_top
  have hχ : InformationTheory.chiSqDiv ν μ ≠ ⊤ := hχ_lt.ne
  rcases eq_or_ne (InformationTheory.chiSqDiv ν μ) 0 with hχ0 | hχ_pos
  · have hν_eq : ν = μ := InformationTheory.chiSqDiv_eq_zero_iff.mp hχ0
    rw [hν_eq, InformationTheory.chiSqDiv_self]; exact zero_le
  rcases eq_top_or_lt_top c with rfl | hc_lt
  · rw [ENNReal.mul_top hχ_pos]; exact le_top
  have hc_ne_top : c ≠ ⊤ := hc_lt.ne
  have hχ_comp : InformationTheory.chiSqDiv (κ ∘ₘ ν) (κ ∘ₘ μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hχ (chiSqDiv_comp_le κ μ ν)
  set f : X → ℝ := fun x ↦ (((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ)) x).toReal
  have hf_meas : Measurable f := ((κ ∘ₘ ν).measurable_rnDeriv (κ ∘ₘ μ)).ennreal_toReal
  have hf_lp : MemLp f 2 (κ ∘ₘ μ) := memLp_two_rnDeriv_comp_of_chiSqDiv_ne_top κ hχ
  have hPf_lp : MemLp (markovStepOp κ f) 2 μ := memLp_two_markovStepOp κ hf_lp
  have hvar_f := hvar f hf_meas hf_lp
  rw [← ofReal_variance hPf_lp, ← ofReal_variance hf_lp] at hvar_f
  have hvar_real : variance (markovStepOp κ f) μ ≤ c.toReal * variance f (κ ∘ₘ μ) := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hc_ne_top ENNReal.ofReal_ne_top) hvar_f
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (variance_nonneg _ _),
      ENNReal.toReal_ofReal (variance_nonneg _ _)] at htr
  set V : ℝ := (InformationTheory.chiSqDiv (κ ∘ₘ ν) (κ ∘ₘ μ)).toReal
  have hV_var : V = variance f (κ ∘ₘ μ) := toReal_chiSqDiv_comp_eq_variance_rnDeriv κ hχ
  have hV_int : V = ∫ x, markovStepOp κ f x ∂ν - ∫ x, markovStepOp κ f x ∂μ :=
    hV_var.trans (variance_rnDeriv_comp_eq_integral_markovStepOp_sub κ hχ)
  have hsq : V ^ 2 ≤ (InformationTheory.chiSqDiv ν μ).toReal * (c.toReal * V) := by
    calc V ^ 2
        = (∫ x, markovStepOp κ f x ∂ν - ∫ x, markovStepOp κ f x ∂μ) ^ 2 := by rw [← hV_int]
      _ ≤ (InformationTheory.chiSqDiv ν μ).toReal * variance (markovStepOp κ f) μ :=
          sq_integral_markovStepOp_rnDeriv_comp_sub_le κ hχ
      _ ≤ (InformationTheory.chiSqDiv ν μ).toReal * (c.toReal * V) := by
          rw [hV_var]
          exact mul_le_mul_of_nonneg_left hvar_real ENNReal.toReal_nonneg
  have hV_le : V ≤ (InformationTheory.chiSqDiv ν μ).toReal * c.toReal := by
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    rcases hV_nn.eq_or_lt with hV0 | hV_pos
    · rw [← hV0]; positivity
    · nlinarith
  rw [← ENNReal.ofReal_toReal hχ_comp, ← ENNReal.ofReal_toReal hχ,
    ← ENNReal.ofReal_toReal hc_ne_top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hV_le

/-- Unconditional variant of `chiSqDiv_comp_le_mul_of_evariance_markovStepOp_le` for nonzero
contraction factor `c ≠ 0` (requiring no absolute continuity hypothesis `ν ≪ μ`). -/
theorem chiSqDiv_comp_le_mul_of_evariance_markovStepOp_le_of_ne_zero {X : Type*}
    [MeasurableSpace X] {κ : Kernel X X} [IsMarkovKernel κ]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0∞} (hc : c ≠ 0)
    (hvar : ∀ g : X → ℝ, Measurable g → MemLp g 2 (κ ∘ₘ μ) →
      evariance (markovStepOp κ g) μ ≤ c * evariance g (κ ∘ₘ μ)) :
    InformationTheory.chiSqDiv (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ InformationTheory.chiSqDiv ν μ * c := by
  by_cases hνμ : ν ≪ μ
  · exact chiSqDiv_comp_le_mul_of_evariance_markovStepOp_le hνμ hvar
  · rw [InformationTheory.chiSqDiv_of_not_ac hνμ, ENNReal.top_mul hc]
    exact le_top

end SemigroupChiSqTransfer

/-! ### 5. Overlap interpolation measure and uniform Radon–Nikodym / $\chi^2$ bounds -/

section InterpolationMeasure

/-- **Overlap interpolation measure** between two measures `μ` and `π` on `X`:
`(ENNReal.ofReal (1 - probTvDist μ π))⁻¹ • (μ ⊓ π)`. When `μ` and `π` are probability measures with
`probTvDist μ π < 1`, this normalizes their lattice meet `μ ⊓ π` into a probability measure
dominated by `(1 - probTvDist μ π)⁻¹` times both `μ` and `π`. -/
noncomputable def interpMeasure {X : Type*} [MeasurableSpace X] (μ π : Measure X) : Measure X :=
  (ENNReal.ofReal (1 - probTvDist μ π))⁻¹ • (μ ⊓ π)

/-- Definitional unfolding of `ProbabilityTheory.interpMeasure`. -/
theorem interpMeasure_def {X : Type*} [MeasurableSpace X] (μ π : Measure X) :
    interpMeasure μ π = (ENNReal.ofReal (1 - probTvDist μ π))⁻¹ • (μ ⊓ π) := by
  rfl

/-- Set evaluation of `ProbabilityTheory.interpMeasure`. -/
@[simp, grind =]
theorem interpMeasure_apply {X : Type*} [MeasurableSpace X] (μ π : Measure X) (s : Set X) :
    interpMeasure μ π s = (ENNReal.ofReal (1 - probTvDist μ π))⁻¹ * (μ ⊓ π) s := by
  rw [interpMeasure_def, _root_.smul_apply, smul_eq_mul]

/-- Symmetry of `ProbabilityTheory.interpMeasure` in its two arguments. -/
theorem interpMeasure_comm {X : Type*} [MeasurableSpace X] (μ π : Measure X) :
    interpMeasure μ π = interpMeasure π μ := by
  rw [interpMeasure_def, interpMeasure_def, probTvDist_comm, inf_comm]

/-- For probability measures `μ` and `π`, the real total mass of their lattice meet `μ ⊓ π` equals
`1 - probTvDist μ π`. -/
theorem inf_real_univ_eq_one_sub_probTvDist {X : Type*} [MeasurableSpace X]
    (μ π : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure π] :
    (μ ⊓ π).real Set.univ = 1 - probTvDist μ π := by
  have h := two_mul_inf_real_univ_add_tvDist (μ := μ) (ν := π)
  rw [probReal_univ (μ := μ), probReal_univ (μ := π)] at h
  rw [probTvDist_def]
  linarith

/-- For probability measures `μ` and `π`, the `ℝ≥0∞` total mass of `μ ⊓ π` equals
`ENNReal.ofReal (1 - probTvDist μ π)`. -/
theorem inf_univ_eq_ofReal_one_sub_probTvDist {X : Type*} [MeasurableSpace X]
    (μ π : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure π] :
    (μ ⊓ π) Set.univ = ENNReal.ofReal (1 - probTvDist μ π) := by
  have : IsFiniteMeasure (μ ⊓ π) := isFiniteMeasure_of_le μ inf_le_left
  rw [← inf_real_univ_eq_one_sub_probTvDist μ π, ofReal_measureReal]

/-- Whenever `μ` and `π` are probability measures with `probTvDist μ π < 1`, `interpMeasure μ π` is
a probability measure. -/
theorem isProbabilityMeasure_interpMeasure {X : Type*} [MeasurableSpace X]
    {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (h : probTvDist μ π < 1) :
    IsProbabilityMeasure (interpMeasure μ π) := by
  refine ⟨?_⟩
  rw [interpMeasure_apply, inf_univ_eq_ofReal_one_sub_probTvDist]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' ENNReal.ofReal_ne_top

/-- `interpMeasure μ π` is always absolutely continuous with respect to `μ`. -/
theorem absolutelyContinuous_interpMeasure_left {X : Type*} [MeasurableSpace X]
    (μ π : Measure X) :
    interpMeasure μ π ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ ?_
  have hinf : (μ ⊓ π) s = 0 :=
    le_antisymm ((Measure.measure_mono_left inf_le_left s).trans_eq hμs) zero_le
  rw [interpMeasure_apply, hinf, mul_zero]

/-- `interpMeasure μ π` is always absolutely continuous with respect to `π`. -/
theorem absolutelyContinuous_interpMeasure_right {X : Type*} [MeasurableSpace X]
    (μ π : Measure X) :
    interpMeasure μ π ≪ π := by
  rw [interpMeasure_comm]
  exact absolutelyContinuous_interpMeasure_left π μ

/-- Left $L^\infty$ Radon–Nikodym bound for `interpMeasure μ π`: when `probTvDist μ π < 1`,
`eLpNorm (fun x ↦ ((interpMeasure μ π).rnDeriv μ x).toReal) ⊤ μ ≤
ENNReal.ofReal (1 / (1 - probTvDist μ π))`. -/
theorem eLpNorm_rnDeriv_interpMeasure_left_le {X : Type*} [MeasurableSpace X]
    {μ π : Measure X} [IsProbabilityMeasure μ]
    (h : probTvDist μ π < 1) :
    eLpNorm (fun x ↦ ((interpMeasure μ π).rnDeriv μ x).toReal) ⊤ μ ≤
      ENNReal.ofReal (1 / (1 - probTvDist μ π)) := by
  have hpos : 0 < 1 - probTvDist μ π := sub_pos.mpr h
  set c : ℝ≥0∞ := (ENNReal.ofReal (1 - probTvDist μ π))⁻¹
  have hc_eq : c = ENNReal.ofReal (1 / (1 - probTvDist μ π)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hpos]
  have hc_ne_top : c ≠ ⊤ := hc_eq ▸ ENNReal.ofReal_ne_top
  have hfin_inf : IsFiniteMeasure (μ ⊓ π) := isFiniteMeasure_of_le μ inf_le_left
  have hrn_smul : (interpMeasure μ π).rnDeriv μ =ᵐ[μ] c • (μ ⊓ π).rnDeriv μ := by
    rw [interpMeasure_def]
    exact Measure.rnDeriv_smul_left_of_ne_top (μ ⊓ π) μ hc_ne_top
  have hrn_le_one : (μ ⊓ π).rnDeriv μ ≤ᵐ[μ] 1 := Measure.rnDeriv_le_one_of_le inf_le_left
  have hae_bound : ∀ᵐ x ∂μ,
      ‖((interpMeasure μ π).rnDeriv μ x).toReal‖ ≤ 1 / (1 - probTvDist μ π) := by
    filter_upwards [hrn_smul, hrn_le_one] with x hx_smul hx_le
    have hle_enn : (interpMeasure μ π).rnDeriv μ x ≤ ENNReal.ofReal (1 / (1 - probTvDist μ π)) := by
      rw [hx_smul, Pi.smul_apply, smul_eq_mul, ← hc_eq]
      exact mul_le_of_le_one_right' hx_le
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (div_pos one_pos hpos).le)
  have hf_asm : AEStronglyMeasurable (fun x ↦ ((interpMeasure μ π).rnDeriv μ x).toReal) μ :=
    (((interpMeasure μ π).measurable_rnDeriv μ).ennreal_toReal).aestronglyMeasurable
  rw [eLpNorm_exponent_top hf_asm]
  exact eLpNormEssSup_le_of_ae_bound hae_bound

/-- Right $L^\infty$ Radon–Nikodym bound for `interpMeasure μ π`: when `probTvDist μ π < 1`,
`eLpNorm (fun x ↦ ((interpMeasure μ π).rnDeriv π x).toReal) ⊤ π ≤
ENNReal.ofReal (1 / (1 - probTvDist μ π))`. -/
theorem eLpNorm_rnDeriv_interpMeasure_right_le {X : Type*} [MeasurableSpace X]
    {μ π : Measure X} [IsProbabilityMeasure π]
    (h : probTvDist μ π < 1) :
    eLpNorm (fun x ↦ ((interpMeasure μ π).rnDeriv π x).toReal) ⊤ π ≤
      ENNReal.ofReal (1 / (1 - probTvDist μ π)) := by
  have h' : probTvDist π μ < 1 := by rwa [probTvDist_comm]
  simpa only [interpMeasure_comm π μ, probTvDist_comm π μ] using
    eLpNorm_rnDeriv_interpMeasure_left_le h'

/-- Simultaneous $L^\infty$ Radon–Nikodym bound for `interpMeasure μ π` against both `μ` and `π`
when `probTvDist μ π < 1`. -/
theorem max_eLpNorm_rnDeriv_interpMeasure_le {X : Type*} [MeasurableSpace X]
    {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (h : probTvDist μ π < 1) :
    max (eLpNorm (fun x ↦ ((interpMeasure μ π).rnDeriv μ x).toReal) ⊤ μ)
      (eLpNorm (fun x ↦ ((interpMeasure μ π).rnDeriv π x).toReal) ⊤ π) ≤
        ENNReal.ofReal (1 / (1 - probTvDist μ π)) :=
  max_le (eLpNorm_rnDeriv_interpMeasure_left_le h) (eLpNorm_rnDeriv_interpMeasure_right_le h)

/-- **Measure interpolation theorem**: for any two probability measures `μ` and `π` on `X` with
`probTvDist μ π < 1`, there exists a probability measure `ν` on `X` absolutely continuous with
respect to both `μ` and `π` whose Radon–Nikodym derivatives `dν / dμ` and `dν / dπ` both have
$L^\infty$ norm at most `1 / (1 - probTvDist μ π)`. -/
theorem exists_interpMeasure {X : Type*} [MeasurableSpace X]
    {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (h : probTvDist μ π < 1) :
    ∃ ν : Measure X,
      IsProbabilityMeasure ν ∧
      ν ≪ μ ∧
      ν ≪ π ∧
      max (eLpNorm (fun x ↦ (ν.rnDeriv μ x).toReal) ⊤ μ)
        (eLpNorm (fun x ↦ (ν.rnDeriv π x).toReal) ⊤ π) ≤
          ENNReal.ofReal (1 / (1 - probTvDist μ π)) :=
  ⟨interpMeasure μ π, isProbabilityMeasure_interpMeasure h,
    absolutelyContinuous_interpMeasure_left μ π,
    absolutelyContinuous_interpMeasure_right μ π,
    max_eLpNorm_rnDeriv_interpMeasure_le h⟩

/-- **$L^\infty$ Radon–Nikodym bound implies $\chi^2$-divergence bound**: for probability measures
`μ` and `ν` with `ν ≪ μ`, if `eLpNorm (fun x ↦ (ν.rnDeriv μ x).toReal) ⊤ μ ≤ M` then
`InformationTheory.chiSqDiv ν μ ≤ M`. -/
theorem chiSqDiv_le_of_eLpNorm_rnDeriv_top_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) {M : ℝ≥0∞}
    (hM : eLpNorm (fun x ↦ (ν.rnDeriv μ x).toReal) ⊤ μ ≤ M) :
    InformationTheory.chiSqDiv ν μ ≤ M := by
  rcases eq_top_or_lt_top M with rfl | hM_lt
  · exact le_top
  have hM_ne_top : M ≠ ⊤ := hM_lt.ne
  set r : X → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
  have hr_meas : Measurable r := (ν.measurable_rnDeriv μ).ennreal_toReal
  have hr_int : Integrable r μ := Measure.integrable_toReal_rnDeriv
  have hr_mean : ∫ x, r x ∂μ = 1 := by
    rw [Measure.integral_toReal_rnDeriv hνμ, probReal_univ]
  rw [eLpNorm_exponent_top hr_meas.aestronglyMeasurable] at hM
  have hae_enorm : ∀ᵐ x ∂μ, ‖r x‖ₑ ≤ M :=
    (ae_le_essSup (f := fun x ↦ ‖r x‖ₑ)).mono fun x hx ↦ hx.trans hM
  have hae_real : ∀ᵐ x ∂μ, r x ≤ M.toReal := by
    filter_upwards [hae_enorm] with x hx
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hM_ne_top).mp hx
  have hbm_sq : Integrable (fun x ↦ (r x - 1) ^ 2) μ := by
    refine (integrable_const ((M.toReal + 1) ^ 2)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hae_real] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hr0 : 0 ≤ r x := ENNReal.toReal_nonneg
    have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    nlinarith
  have hlin_int : Integrable (fun x ↦ (M.toReal - 2) * r x + 1) μ :=
    (hr_int.const_mul (M.toReal - 2)).add (integrable_const 1)
  have hint_le : ∫ x, (r x - 1) ^ 2 ∂μ ≤ M.toReal := by
    calc ∫ x, (r x - 1) ^ 2 ∂μ
        ≤ ∫ x, ((M.toReal - 2) * r x + 1) ∂μ := by
          refine integral_mono_ae hbm_sq hlin_int ?_
          filter_upwards [hae_real] with x hx
          have hr0 : 0 ≤ r x := ENNReal.toReal_nonneg
          nlinarith
      _ = (M.toReal - 2) * (∫ x, r x ∂μ) + 1 := by
          rw [integral_add (hr_int.const_mul (M.toReal - 2)) (integrable_const 1),
            integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one]
      _ = M.toReal - 1 := by rw [hr_mean]; ring
      _ ≤ M.toReal := by linarith
  rw [InformationTheory.chiSqDiv_of_ac hνμ,
    ← ofReal_integral_eq_lintegral_ofReal hbm_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_toReal hM_ne_top]
  exact ENNReal.ofReal_le_ofReal hint_le

/-- When `0 < ε` and `probTvDist μ π ≤ 1 - ε`, the overlap interpolation measure
`interpMeasure μ π` satisfies both `chiSqDiv (interpMeasure μ π) π ≤ ENNReal.ofReal (1 / ε)` and
`chiSqDiv (interpMeasure μ π) μ ≤ ENNReal.ofReal (1 / ε)`. -/
theorem max_chiSqDiv_interpMeasure_le {X : Type*} [MeasurableSpace X]
    {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    {ε : ℝ} (hε : 0 < ε) (h : probTvDist μ π ≤ 1 - ε) :
    max (InformationTheory.chiSqDiv (interpMeasure μ π) π)
      (InformationTheory.chiSqDiv (interpMeasure μ π) μ) ≤
        ENNReal.ofReal (1 / ε) := by
  have htv : probTvDist μ π < 1 := by linarith
  have hprob : IsProbabilityMeasure (interpMeasure μ π) := isProbabilityMeasure_interpMeasure htv
  have hdiv : ENNReal.ofReal (1 / (1 - probTvDist μ π)) ≤ ENNReal.ofReal (1 / ε) :=
    ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hε (by linarith))
  have hmax := (max_eLpNorm_rnDeriv_interpMeasure_le htv).trans hdiv
  refine max_le ?_ ?_
  · exact chiSqDiv_le_of_eLpNorm_rnDeriv_top_le (absolutelyContinuous_interpMeasure_right μ π)
      ((le_max_right _ _).trans hmax)
  · exact chiSqDiv_le_of_eLpNorm_rnDeriv_top_le (absolutelyContinuous_interpMeasure_left μ π)
      ((le_max_left _ _).trans hmax)

end InterpolationMeasure

end Papers.arxiv_2607_05345

end
