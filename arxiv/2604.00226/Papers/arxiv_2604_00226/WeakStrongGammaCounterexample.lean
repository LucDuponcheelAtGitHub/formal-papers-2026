module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_00226.ConstrainedRockafellians
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.SmoothingStability

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.Preliminaries
import Papers.arxiv_2604_00226.Smoothing
import Papers.arxiv_2604_00226.UncorruptedObjectives

/-!
# Counterexample for Eq. (4.17) Under a Non-Even Penalty

This module constructs an explicit `L²` counterexample showing that the sign discrepancy in eq.
(4.17) of Antil, Bustos, Carney, and Venegas (`arXiv:2604.00226v2`) breaks weak-strong
`Γ`-convergence (`TendstoWeakStrongGamma`) when the penalty functional `H` is not even in the
support-corruption argument.

## Main declarations

* `Papers.«arxiv-2604.00226».not_weakStrongGamma_of_nonEven_penalty`: genuine `L²` counterexample
  satisfying all standing hypotheses of Theorem 4.3 together with `θ_n * H (ρ - ρ_n, η_n - idT)
  → 0`, while `θ_n * H (ρ - ρ_n, idT - η_n) ↛ 0` and `TendstoWeakStrongGamma` fails.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Theorem 4.3 and eq. (4.17):
  `Papers.«arxiv-2604.00226».not_weakStrongGamma_of_nonEven_penalty`.

## Source notes

* In `arXiv:2604.00226v2`, eq. (4.17) assumes
  `θ_ε * H(ρ - ρ_ε, η_ε - I) → 0`, whereas the recovery sequence in the proof of
  Theorem 4.3 evaluates `H(ρ - ρ_ε, I - η_ε)`.
  `not_weakStrongGamma_of_nonEven_penalty` demonstrates on `(ℝ, Measure.dirac 0)` with
  `H(t, tb) = ‖t‖² + ‖tb‖² + (∫ tb dμ)_+` that eq. (4.17) alone does not imply weak-strong
  `Γ`-convergence when `H` is not even.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

section NonEvenPenaltyCounterexample

/-- **Sharpness of eq. (4.17) (non-even penalty counterexample on `L²`)**: on the genuine
Dirac probability space `(ℝ, dirac 0)` (`ℙ = μ = Measure.dirac 0`, `q = q' = 2`), with
`Z_ad = {0}`, `f₀ = 0`, `s ξ _ = ξ`, `g u = if u = 0 then 0 else M` (`M > 0` large),
`ζ = chenMangasarianKernel`, `δ = κ = 1`, `ρ = ρ_n = 1`, `idT = 0`,
`η_n n = -(n + 1)⁻¹ • 1`, `θ n = n + 1`, and non-even penalty
`H (t, tb) = ‖t‖ ^ 2 + ‖tb‖ ^ 2 + posPart (∫ ξ, tb ξ ∂μ)`, all standing hypotheses of
Theorem 4.3 together with eq. (4.17) `θ_n * H (ρ - ρ_n, η_n - idT) → 0` hold (and `ρ_n ∈ P_n`,
`η_n ∈ Q_n` eventually via `eventually_mem_spanningSets`), yet `θ_n * H (ρ - ρ_n, idT - η_n) ↛ 0`
and weak-strong `Γ`-convergence `TendstoWeakStrongGamma` fails at `((0, 0), (0, 0))`. -/
theorem not_weakStrongGamma_of_nonEven_penalty : (
    let μ : Measure ℝ := Measure.dirac 0
    let Z_ad : Set ℝ := {0}
    let f₀ : ℝ → EReal := fun _ ↦ 0
    let s : ℝ → ℝ → ℝ := fun ξ _ ↦ ξ
    let M : ℝ := 2 * smoothPosPart chenMangasarianKernel 1 0 +
      smoothingLowerConst chenMangasarianKernel + 4
    let g : ℝ → ℝ := fun u ↦ by classical exact if u = 0 then 0 else M
    let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + posPart (∫ ξ, p.2 ξ ∂μ)
    let Ξtilde : ℕ → Set ℝ := fun _ ↦ univ
    let θ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    let ρ : Lp ℝ 2 μ := oneLp
    let ρ_n : ℕ → Lp ℝ 2 μ := fun _ ↦ oneLp
    let idT : Lp ℝ 2 μ := 0
    let η_n : ℕ → Lp ℝ 2 μ := fun n ↦ -(((n : ℝ) + 1)⁻¹) • oneLp
    let D_t : ℕ → Set (Lp ℝ 2 μ) := fun n ↦ {t | ρ_n n + t ∈ probDensitySet μ 2}
    let D_tb : ℕ → Set (Lp ℝ 2 μ) := fun _ ↦ univ
    MeasureChangeAssump μ μ ∧
      ApproxSubspacesAssump μ Ξtilde ∧
      SmoothingKernelAssump chenMangasarianKernel ∧
      IsClosed Z_ad ∧ Convex ℝ Z_ad ∧ Z_ad.Nonempty ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧
      SolutionMapAssump s ∧
      ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) ∧
      PenaltyAssump H ∧
      Tendsto θ atTop atTop ∧
      Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, η_n n - idT)) atTop (𝓝 0) ∧
      (ρ : ℝ → ℝ) =ᵐ[μ] rnDensity μ μ ∧
      (idT : ℝ → ℝ) =ᵐ[μ] id ∧
      ρ ∈ probDensitySet μ 2 ∧
      (∀ᶠ n in atTop,
        ρ_n n ∈ probDensitySubSet μ 2 (finiteMeasureApprox μ Ξtilde n) ∧
        η_n n ∈ corruptionMapSubSet μ 2 (finiteMeasureApprox μ Ξtilde n)) ∧
      (∀ n t, t ∈ D_t n → 0 ≤ᵐ[μ] (ρ_n n + t)) ∧
      (∀ n, ρ - ρ_n n ∈ D_t n) ∧
      (∀ n, idT - η_n n ∈ D_tb n) ∧
      ¬ Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0) ∧
      ¬ TendstoWeakStrongGamma
          (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ 2 2 (finiteMeasureApprox μ Ξtilde n)
            chenMangasarianKernel 1 1 (θ n) f₀ g s (ρ_n n) (η_n n) H (D_t n) (D_tb n))
          (smoothedRockafellianOn Z_ad μ μ 2 2 chenMangasarianKernel 1 1 f₀ g s)) := by
  classical
  dsimp only
  let μ : Measure ℝ := Measure.dirac 0
  let Z_ad : Set ℝ := {0}
  let f₀ : ℝ → EReal := fun _ ↦ 0
  let s : ℝ → ℝ → ℝ := fun ξ _ ↦ ξ
  let s₀ : ℝ := smoothPosPart chenMangasarianKernel 1 0
  let M : ℝ := 2 * s₀ + smoothingLowerConst chenMangasarianKernel + 4
  let g : ℝ → ℝ := fun u ↦ if u = 0 then 0 else M
  let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + posPart (∫ ξ, p.2 ξ ∂μ)
  let Ξtilde : ℕ → Set ℝ := fun _ ↦ univ
  let θ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let ρ : Lp ℝ 2 μ := oneLp
  let ρ_n : ℕ → Lp ℝ 2 μ := fun _ ↦ oneLp
  let idT : Lp ℝ 2 μ := 0
  let η_n : ℕ → Lp ℝ 2 μ := fun n ↦ -(((n : ℝ) + 1)⁻¹) • oneLp
  let D_t : ℕ → Set (Lp ℝ 2 μ) := fun n ↦ {t | ρ_n n + t ∈ probDensitySet μ 2}
  let D_tb : ℕ → Set (Lp ℝ 2 μ) := fun _ ↦ univ
  have hζ := smoothingKernelAssump_chenMangasarian
  have hs₀_nonneg : 0 ≤ s₀ := smoothPosPart_nonneg hζ zero_lt_one 0
  have hΔ₁_nonneg : 0 ≤ smoothingLowerConst chenMangasarianKernel := by
    rw [smoothingLowerConst_def]; exact le_max_right _ _
  have hM_nonneg : 0 ≤ M := by dsimp [M]; linarith
  have hnorm_dirac : ∀ f : Lp ℝ 2 μ, ‖f‖ = |f 0| := fun f ↦ by
    rw [Lp.norm_def, eLpNorm_dirac (f : ℝ → ℝ) 0 two_ne_zero, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  have honeLp_ae : (oneLp : ℝ → ℝ) =ᵐ[μ] fun _ ↦ 1 :=
    MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have honeLp_zero : (oneLp : ℝ → ℝ) 0 = 1 := by
    have h := honeLp_ae
    rw [Filter.EventuallyEq, ae_dirac_eq] at h
    exact h
  have honeLp_norm : ‖oneLp‖ = 1 := by
    rw [hnorm_dirac, honeLp_zero, abs_one]
  have hadd_zero : ∀ a b : Lp ℝ 2 μ, ((a + b : Lp ℝ 2 μ) : ℝ → ℝ) 0 = a 0 + b 0 := fun a b ↦ by
    have h := Lp.coeFn_add a b
    rw [Filter.EventuallyEq, ae_dirac_eq] at h
    exact h
  have hsmul_zero : ∀ (c : ℝ) (a : Lp ℝ 2 μ), ((c • a : Lp ℝ 2 μ) : ℝ → ℝ) 0 = c * a 0 :=
    fun c a ↦ by
      have h := Lp.coeFn_smul c a
      rw [Filter.EventuallyEq, ae_dirac_eq] at h
      exact h
  have hzero_zero : ((0 : Lp ℝ 2 μ) : ℝ → ℝ) 0 = 0 := by
    have h := Lp.coeFn_zero ℝ 2 μ
    rw [Filter.EventuallyEq, ae_dirac_eq] at h
    exact h
  have hidT_zero : (idT : ℝ → ℝ) 0 = 0 := hzero_zero
  have hη_zero : ∀ n : ℕ, (η_n n : ℝ → ℝ) 0 = -(((n : ℝ) + 1)⁻¹) := fun n ↦ by
    dsimp [η_n]
    rw [hsmul_zero, honeLp_zero, mul_one]
  have hμ : MeasureChangeAssump μ μ := ⟨inferInstance, Measure.AbsolutelyContinuous.rfl⟩
  have hΞ : ApproxSubspacesAssump μ Ξtilde :=
    ⟨fun _ ↦ MeasurableSet.univ, Eventually.of_forall fun _ ↦ by simp [Ξtilde]⟩
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun _ ↦ measurable_id
      weak_tendsto := fun hξ _ ↦ ((toWeakSpaceCLM ℝ ℝ).continuous.tendsto _).comp hξ }
  have hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) :=
    { proper_f₀ := TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
      weakLsc_f₀ := TauCeti.isWeakSeqLowerSemicontinuous_const 0
      weakLsc_g := by
        rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
        intro u v hv
        have hv' : Tendsto v atTop (𝓝 u) := tendsto_toWeakSpace_real_iff.mp hv
        by_cases hu0 : u = 0
        · subst hu0
          have hg0 : g 0 = 0 := by
            dsimp [g]
            split_ifs with h
            · rfl
            · exact absurd rfl h
          rw [hg0, EReal.coe_zero]
          refine le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
          dsimp [g]
          split_ifs <;> simp [hM_nonneg]
        · have hev : ∀ᶠ n in atTop, v n ≠ 0 := hv'.eventually_ne hu0
          have heq : ∀ᶠ n in atTop, (g (v n) : EReal) = (g u : EReal) :=
            hev.mono fun n hn ↦ by
              dsimp [g]
              rw [ite_eq_right hn, ite_eq_right hu0]
          rw [liminf_congr heq, liminf_const] }
  have hH : PenaltyAssump H := by
    let intCLM : Lp ℝ 2 μ →L[ℝ] ℝ :=
      Set.setIntegralLp (𝕜 := ℝ) (p := 2) univ (measure_lt_top μ univ)
    have hint_eq : ∀ p : Lp ℝ 2 μ, ∫ ξ, p ξ ∂μ = intCLM p := fun p ↦ by
      simp [intCLM]
    have hconv_norm_sq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
        ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ 2) := fun {E} _ _ ↦ by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
      have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
      dsimp only
      rw [smul_eq_mul, smul_eq_mul]
      nlinarith
    have hconv1 : ConvexOn ℝ univ (fun p : Lp ℝ 2 μ × Lp ℝ 2 μ ↦ ‖p.1‖ ^ 2) :=
      ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ by
        simpa only [Prod.fst_add, Prod.smul_fst] using
          hconv_norm_sq.2 (mem_univ p.1) (mem_univ q.1) ha hb hab⟩
    have hconv2 : ConvexOn ℝ univ (fun p : Lp ℝ 2 μ × Lp ℝ 2 μ ↦ ‖p.2‖ ^ 2) :=
      ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ by
        simpa only [Prod.snd_add, Prod.smul_snd] using
          hconv_norm_sq.2 (mem_univ p.2) (mem_univ q.2) ha hb hab⟩
    have hconv3 : ConvexOn ℝ univ
        (fun p : Lp ℝ 2 μ × Lp ℝ 2 μ ↦ posPart (∫ ξ, p.2 ξ ∂μ)) := by
      refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
      dsimp only
      rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, hint_eq, hint_eq, hint_eq, map_add,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, posPart_def, posPart_def, posPart_def]
      refine max_le ?_ ?_
      · have h0 : 0 ≤ max 0 (intCLM p.2) := le_max_left _ _
        have h1 : 0 ≤ max 0 (intCLM q.2) := le_max_left _ _
        positivity
      · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    have hconvH : ConvexOn ℝ univ H := (hconv1.add hconv2).add hconv3
    have hcontH : Continuous H := by
      have hc3 : Continuous (fun p : Lp ℝ 2 μ × Lp ℝ 2 μ ↦ posPart (∫ ξ, p.2 ξ ∂μ)) := by
        simp_rw [hint_eq]
        exact continuous_posPart.comp (intCLM.continuous.comp continuous_snd)
      exact (((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2)).add hc3
    refine
      { nonneg := fun p ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (posPart_nonneg _)
        map_zero := by
          dsimp only [H]
          rw [Prod.fst_zero, Prod.snd_zero, norm_zero, zero_pow two_ne_zero, zero_add,
            integral_dirac, hzero_zero, posPart_def, max_self, add_zero]
        weakLsc := TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp <|
          hconvH.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
            (hcontH.lowerSemicontinuous.lowerSemicontinuousOn univ)
        coercive := by
          refine TauCeti.isNormCoercive_of_rpow_norm_le zero_lt_one (p := 2) (by norm_num) (β := 0)
            fun p ↦ EReal.coe_le_coe_iff.mpr ?_
          rw [one_mul, sub_zero, Real.rpow_two, Prod.norm_def]
          have hp : max ‖p.1‖ ‖p.2‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
            rcases max_cases ‖p.1‖ ‖p.2‖ with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]; linarith [sq_nonneg ‖p.2‖]
            · rw [h]; linarith [sq_nonneg ‖p.1‖]
          exact hp.trans (le_add_of_nonneg_right (posPart_nonneg _))
        tendsto_zero_of_tendsto_zero := fun u hu ↦ by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hsq : Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 0) := by
            refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hu
            rw [Prod.norm_def]
            have hp : max ‖(u n).1‖ ‖(u n).2‖ ^ 2 ≤ ‖(u n).1‖ ^ 2 + ‖(u n).2‖ ^ 2 := by
              rcases max_cases ‖(u n).1‖ ‖(u n).2‖ with ⟨h, _⟩ | ⟨h, _⟩
              · rw [h]; linarith [sq_nonneg ‖(u n).2‖]
              · rw [h]; linarith [sq_nonneg ‖(u n).1‖]
            exact hp.trans (le_add_of_nonneg_right (posPart_nonneg _))
          have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖u n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
            (Real.continuous_sqrt.tendsto 0).comp hsq
          simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt }
  have hθ : Tendsto θ atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hpen_eq_inv : ∀ n : ℕ, θ n * H (ρ - ρ_n n, η_n n - idT) = ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have h1 : ρ - ρ_n n = 0 := sub_self oneLp
    have h2 : η_n n - idT = η_n n := sub_zero (η_n n)
    rw [h1, h2]
    dsimp [H, θ]
    have hnorm_η : ‖η_n n‖ = ((n : ℝ) + 1)⁻¹ := by
      dsimp [η_n]
      rw [norm_smul, honeLp_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hint_η : ∫ ξ, (η_n n) ξ ∂μ = -((n : ℝ) + 1)⁻¹ := by
      rw [integral_dirac, hη_zero n]
    have hpos_η : posPart (-((n : ℝ) + 1)⁻¹) = 0 := by
      rw [posPart_def, max_eq_left]
      exact neg_nonpos.mpr (inv_nonneg.mpr (by positivity))
    rw [norm_zero, zero_pow two_ne_zero, zero_add, hnorm_η, hint_η, hpos_η, add_zero]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  have hpen : Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, η_n n - idT)) atTop (𝓝 0) := by
    simp_rw [hpen_eq_inv]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
  have hρ_eq : (ρ : ℝ → ℝ) =ᵐ[μ] rnDensity μ μ := by
    filter_upwards [honeLp_ae, Measure.rnDeriv_self μ] with ξ h1 h2
    rw [h1, rnDensity_def, h2, ENNReal.toReal_one]
  have hidT_eq : (idT : ℝ → ℝ) =ᵐ[μ] id := by
    rw [Filter.EventuallyEq, ae_dirac_eq]
    exact hidT_zero
  have hρ_P : ρ ∈ probDensitySet μ 2 := by
    rw [mem_probDensitySet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [honeLp_ae] with ξ hξ
      rw [Pi.zero_apply, hξ]
      exact zero_le_one
    · exact (memLp_const (1 : ℝ)).ae_eq honeLp_ae.symm
    · exact (integrable_const (1 : ℝ)).congr honeLp_ae.symm
    · rw [integral_dirac, honeLp_zero]
  have hsub_ev : ∀ᶠ n in atTop,
      ρ_n n ∈ probDensitySubSet μ 2 (finiteMeasureApprox μ Ξtilde n) ∧
      η_n n ∈ corruptionMapSubSet μ 2 (finiteMeasureApprox μ Ξtilde n) := by
    filter_upwards [eventually_mem_spanningSets μ (0 : ℝ)] with n hn0
    have hS0 : (0 : ℝ) ∈ finiteMeasureApprox μ Ξtilde n := by
      rw [finiteMeasureApprox_def]
      exact ⟨mem_univ 0, hn0⟩
    have hμSc : μ.restrict (finiteMeasureApprox μ Ξtilde n)ᶜ = 0 := by
      rw [Measure.restrict_eq_zero]
      simp [μ, hS0]
    have hSmeas : MeasurableSet (finiteMeasureApprox μ Ξtilde n) :=
      measurableSet_finiteMeasureApprox hΞ n
    refine ⟨?_, ?_⟩
    · rw [mem_probDensitySet_iff] at hρ_P
      rw [mem_probDensitySubSet_iff]
      refine ⟨hρ_P.1, hρ_P.2.1, ?_, hρ_P.2.2.1.integrableOn, ?_⟩
      · rw [Filter.EventuallyEq, ae_iff]
        simp [hμSc]
      · rw [← integral_indicator hSmeas, integral_dirac, indicator_of_mem hS0, honeLp_zero]
    · rw [mem_corruptionMapSubSet_iff, Filter.EventuallyEq, ae_iff]
      simp [hμSc]
  have hD_t_sub : ∀ n t, t ∈ D_t n → 0 ≤ᵐ[μ] (ρ_n n + t) := fun _ _ ht ↦
    (mem_probDensitySet_iff.mp ht).1
  have hD_t_mem : ∀ n, ρ - ρ_n n ∈ D_t n := fun n ↦ by
    dsimp [D_t, ρ_n, ρ]
    rw [sub_self, add_zero]
    exact hρ_P
  have hD_tb_mem : ∀ n, idT - η_n n ∈ D_tb n := fun _ ↦ mem_univ _
  have hnot_pen : ¬ Tendsto (fun n ↦ θ n * H (ρ - ρ_n n, idT - η_n n)) atTop (𝓝 0) := by
    intro hlim
    have hge : ∀ n : ℕ, 1 ≤ θ n * H (ρ - ρ_n n, idT - η_n n) := fun n ↦ by
      have h1 : ρ - ρ_n n = 0 := sub_self oneLp
      have h2 : idT - η_n n = (((n : ℝ) + 1)⁻¹) • oneLp := by
        dsimp [idT, η_n]
        rw [zero_sub, neg_smul, neg_neg]
      rw [h1, h2]
      dsimp [H, θ]
      have hint_pos : ∫ ξ, ((((n : ℝ) + 1)⁻¹ • oneLp : Lp ℝ 2 μ) ξ) ∂μ = ((n : ℝ) + 1)⁻¹ := by
        rw [integral_dirac, hsmul_zero, honeLp_zero, mul_one]
      have hpos_val : posPart (((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ := by
        rw [posPart_def, max_eq_right (inv_nonneg.mpr (by positivity))]
      rw [hint_pos, hpos_val]
      have hH_ge : ((n : ℝ) + 1)⁻¹ ≤
          ‖(0 : Lp ℝ 2 μ)‖ ^ 2 + ‖(((n : ℝ) + 1)⁻¹) • oneLp‖ ^ 2 + ((n : ℝ) + 1)⁻¹ := by
        linarith [sq_nonneg ‖(0 : Lp ℝ 2 μ)‖, sq_nonneg ‖(((n : ℝ) + 1)⁻¹) • oneLp‖]
      have hθ_nn : 0 ≤ (n : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hH_ge hθ_nn
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [mul_inv_cancel₀ hne] at hmul
      exact hmul
    have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge)
    linarith
  have hnot_ws : ¬ TendstoWeakStrongGamma
      (fun n ↦ smoothedCorruptedRockafellianOn Z_ad μ 2 2 (finiteMeasureApprox μ Ξtilde n)
        chenMangasarianKernel 1 1 (θ n) f₀ g s (ρ_n n) (η_n n) H (D_t n) (D_tb n))
      (smoothedRockafellianOn Z_ad μ μ 2 2 chenMangasarianKernel 1 1 f₀ g s) := by
    intro hws
    obtain ⟨u, hu_lim, hsup⟩ := hws.exists_tendsto_limsup_le ((0, 0), (0, 0))
    have hΦ0 :
        smoothedRockafellianOn Z_ad μ μ 2 2 chenMangasarianKernel 1 1 f₀ g s ((0, 0), (0, 0)) =
          (s₀ : EReal) := by
      have h0mem : (0 : ℝ) ∈ Z_ad := mem_singleton 0
      rw [smoothedRockafellianOn_of_mem (p := ((0, 0), (0, 0))) h0mem, smoothedRockafellian_zero,
        smoothedObj_eq_probIntegral hμ, controlObj_mk]
      have hf₀0 : f₀ 0 = 0 := rfl
      have hreduced0 : reducedObj g s 0 0 0 = 0 := by
        rw [reducedObj_apply]
        dsimp [s, g]
        split_ifs with h
        · exact sub_zero 0
        · exact absurd rfl h
      have hlint : ∫⁻ ξ, ENNReal.ofReal
          (smoothPosPart chenMangasarianKernel 1 (reducedObj g s 0 0 ξ)) ∂μ =
          ENNReal.ofReal s₀ := by
        rw [lintegral_dirac, hreduced0]
      rw [hf₀0, zero_add, EReal.coe_zero, zero_add, EReal.coe_one, one_mul, hlint,
        EReal.coe_ennreal_ofReal, max_eq_left hs₀_nonneg]
    rw [hΦ0] at hsup
    have hz_lim : Tendsto (fun n ↦ (u n).1.1) atTop (𝓝 0) :=
      continuous_fst.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hu_lim)
    have hγ_lim : Tendsto (fun n ↦ (u n).1.2) atTop (𝓝 0) :=
      continuous_snd.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hu_lim)
    have ht_lim : Tendsto (fun n ↦ (u n).2.1) atTop (𝓝 0) :=
      continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hu_lim)
    have htb_lim : Tendsto (fun n ↦ (u n).2.2) atTop (𝓝 0) :=
      continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hu_lim)
    have hlt_top : ∀ᶠ n in atTop,
        smoothedCorruptedRockafellianOn Z_ad μ 2 2 (finiteMeasureApprox μ Ξtilde n)
          chenMangasarianKernel 1 1 (θ n) f₀ g s (ρ_n n) (η_n n) H (D_t n) (D_tb n) (u n) <
          ⊤ :=
      eventually_lt_of_limsup_lt (hsup.trans_lt (EReal.coe_lt_top s₀))
    have hz_mem_ev : ∀ᶠ n in atTop, (u n).1.1 ∈ Z_ad := by
      filter_upwards [hlt_top] with n hn
      by_contra hnot
      rw [smoothedCorruptedRockafellianOn_of_notMem (p := u n) hnot _ chenMangasarianKernel 1
        zero_le_one (θ n) hfg.proper_f₀ g s (ρ_n n) (η_n n) H (D_t n) (D_tb n)] at hn
      exact lt_irrefl (⊤ : EReal) hn
    have ht_mem_ev : ∀ᶠ n in atTop, (u n).2.1 ∈ D_t n := by
      filter_upwards [hlt_top, hz_mem_ev] with n hn hzn
      by_contra hnot
      have htop' :
          smoothedCorruptedRockafellianOn Z_ad μ 2 2 (finiteMeasureApprox μ Ξtilde n)
            chenMangasarianKernel 1 1 (θ n) f₀ g s (ρ_n n) (η_n n) H (D_t n) (D_tb n) (u n) =
            ⊤ := by
        rw [smoothedCorruptedRockafellianOn_of_mem (p := u n) hzn,
          smoothedCorruptedRockafellian_def, TauCeti.erealIndicator_of_notMem hnot]
        have h1 : f₀ (u n).1.1 + ((u n).1.2 : EReal) +
            ((1 : ℝ) : EReal) * ((∫⁻ ξ in finiteMeasureApprox μ Ξtilde n, ENNReal.ofReal
              (smoothPosPart chenMangasarianKernel 1
                (g (s ((η_n n + (u n).2.2) ξ) (u n).1.1) - (u n).1.2) *
                ((ρ_n n + (u n).2.1) ξ)) ∂μ : ℝ≥0∞) : EReal) +
            ((θ n * H (u n).2 : ℝ) : EReal) ≠ ⊥ :=
          ereal_add_ne_bot_gamma
            (ereal_ne_bot_add_nonneg
              (ereal_add_ne_bot_gamma (EReal.coe_ne_bot _) (EReal.coe_ne_bot _))
              (mul_nonneg (EReal.coe_nonneg.mpr zero_le_one) (EReal.coe_ennreal_nonneg _)))
            (EReal.coe_ne_bot _)
        rw [EReal.add_top_of_ne_bot h1]
        exact EReal.top_add_of_ne_bot
          (lt_of_lt_of_le (EReal.bot_lt_coe 0) (TauCeti.erealIndicator_nonneg _ _)).ne'
      rw [htop'] at hn
      exact lt_irrefl (⊤ : EReal) hn
    have hγ_bd : ∀ᶠ n in atTop, |(u n).1.2| ≤ 1 / 4 := by
      have hmem : Icc (-(1 / 4 : ℝ)) (1 / 4) ∈ 𝓝 (0 : ℝ) :=
        Icc_mem_nhds (by norm_num) (by norm_num)
      exact (hγ_lim.eventually hmem).mono fun _ h ↦ abs_le.mpr h
    have ht0_bd : ∀ᶠ n in atTop, |((u n).2.1 : ℝ → ℝ) 0| ≤ 1 / 4 := by
      have ht_norm : Tendsto (fun n ↦ ‖(u n).2.1‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp ht_lim
      have hmem : Iio (1 / 4 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
      exact (ht_norm.eventually hmem).mono fun n hn ↦ by
        rw [← hnorm_dirac]
        exact hn.le
    have hcont_sm : Continuous (smoothPosPart chenMangasarianKernel 1) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_smoothPosPart hζ zero_lt_one x).continuousAt
    have hcase1_lim : Tendsto
        (fun n ↦ (u n).1.2 + smoothPosPart chenMangasarianKernel 1 (-(u n).1.2) *
          (1 + ((u n).2.1 : ℝ → ℝ) 0)) atTop (𝓝 s₀) := by
      have ht0_zero : Tendsto (fun n ↦ ((u n).2.1 : ℝ → ℝ) 0) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa only [Real.norm_eq_abs, ← hnorm_dirac] using
          tendsto_zero_iff_norm_tendsto_zero.mp ht_lim
      have h1 : Tendsto (fun n ↦ smoothPosPart chenMangasarianKernel 1 (-(u n).1.2))
          atTop (𝓝 s₀) :=
        (hcont_sm.tendsto 0).comp (by simpa using hγ_lim.neg)
      have h2 : Tendsto (fun n ↦ 1 + ((u n).2.1 : ℝ → ℝ) 0) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add ht0_zero
      simpa only [add_zero, mul_one, zero_add] using hγ_lim.add (h1.mul h2)
    have hcase1_ev : ∀ᶠ n in atTop,
        s₀ - 1 / 4 ≤ (u n).1.2 + smoothPosPart chenMangasarianKernel 1 (-(u n).1.2) *
          (1 + ((u n).2.1 : ℝ → ℝ) 0) :=
      hcase1_lim.eventually (Ici_mem_nhds (by linarith : s₀ - 1 / 4 < s₀))
    have hlow_ev : ∀ᶠ n in atTop,
        ((s₀ + 3 / 4 : ℝ) : EReal) ≤
          smoothedCorruptedRockafellianOn Z_ad μ 2 2 (finiteMeasureApprox μ Ξtilde n)
            chenMangasarianKernel 1 1 (θ n) f₀ g s (ρ_n n) (η_n n) H (D_t n) (D_tb n) (u n) := by
      filter_upwards [eventually_mem_spanningSets μ (0 : ℝ), hz_mem_ev, ht_mem_ev, hγ_bd, ht0_bd,
        hcase1_ev] with n hn0 hzn htn hγn ht0n hc1n
      have hz0 : (u n).1.1 = 0 := mem_singleton_iff.mp hzn
      have hS0 : (0 : ℝ) ∈ finiteMeasureApprox μ Ξtilde n := by
        rw [finiteMeasureApprox_def]
        exact ⟨mem_univ 0, hn0⟩
      have hSmeas : MeasurableSet (finiteMeasureApprox μ Ξtilde n) :=
        measurableSet_finiteMeasureApprox hΞ n
      have hρt_nn : 0 ≤ ((ρ_n n + (u n).2.1 : Lp ℝ 2 μ) : ℝ → ℝ) 0 := by
        have h := (mem_probDensitySet_iff.mp htn).1
        rw [Filter.EventuallyLE, ae_dirac_eq] at h
        exact h
      have hρt_val : ((ρ_n n + (u n).2.1 : Lp ℝ 2 μ) : ℝ → ℝ) 0 =
          1 + ((u n).2.1 : ℝ → ℝ) 0 := by
        rw [hadd_zero]
        exact congrArg (· + _) honeLp_zero
      have hsm_nn : 0 ≤ smoothPosPart chenMangasarianKernel 1
          (g (((η_n n + (u n).2.2 : Lp ℝ 2 μ) : ℝ → ℝ) 0) - (u n).1.2) :=
        smoothPosPart_nonneg hζ zero_lt_one _
      have hprod_nn : 0 ≤ smoothPosPart chenMangasarianKernel 1
          (g (((η_n n + (u n).2.2 : Lp ℝ 2 μ) : ℝ → ℝ) 0) - (u n).1.2) *
          ((ρ_n n + (u n).2.1 : Lp ℝ 2 μ) : ℝ → ℝ) 0 :=
        mul_nonneg hsm_nn hρt_nn
      have hlint_eq : ∫⁻ ξ in finiteMeasureApprox μ Ξtilde n, ENNReal.ofReal
          (smoothPosPart chenMangasarianKernel 1
            (g (s ((η_n n + (u n).2.2) ξ) (u n).1.1) - (u n).1.2) *
            ((ρ_n n + (u n).2.1) ξ)) ∂μ =
          ENNReal.ofReal (smoothPosPart chenMangasarianKernel 1
            (g (((η_n n + (u n).2.2 : Lp ℝ 2 μ) : ℝ → ℝ) 0) - (u n).1.2) *
            (1 + ((u n).2.1 : ℝ → ℝ) 0)) := by
        rw [← lintegral_indicator hSmeas, lintegral_dirac, indicator_of_mem hS0]
        simp only [s, hz0]
        rw [hρt_val]
      have hval_eq :
          smoothedCorruptedRockafellianOn Z_ad μ 2 2 (finiteMeasureApprox μ Ξtilde n)
            chenMangasarianKernel 1 1 (θ n) f₀ g s (ρ_n n) (η_n n) H (D_t n) (D_tb n) (u n) =
            (((u n).1.2 + smoothPosPart chenMangasarianKernel 1
              (g (((η_n n + (u n).2.2 : Lp ℝ 2 μ) : ℝ → ℝ) 0) - (u n).1.2) *
              (1 + ((u n).2.1 : ℝ → ℝ) 0) + θ n * H (u n).2 : ℝ) : EReal) := by
        rw [smoothedCorruptedRockafellianOn_of_mem (p := u n) hzn,
          smoothedCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem htn,
          TauCeti.erealIndicator_of_mem (mem_univ _), add_zero, add_zero, hlint_eq]
        have hf0' : f₀ (u n).1.1 = 0 := rfl
        rw [hf0', zero_add, EReal.coe_one, one_mul, EReal.coe_ennreal_ofReal,
          max_eq_left (by rwa [← hρt_val]), EReal.coe_add, EReal.coe_add]
      rw [hval_eq, EReal.coe_le_coe_iff]
      by_cases hηtb : ((η_n n + (u n).2.2 : Lp ℝ 2 μ) : ℝ → ℝ) 0 = 0
      · have htb0_val : ((u n).2.2 : ℝ → ℝ) 0 = ((n : ℝ) + 1)⁻¹ := by
          have hsum := hadd_zero (η_n n) (u n).2.2
          rw [hηtb, hη_zero n] at hsum
          linarith
        have hH_ge : ((n : ℝ) + 1)⁻¹ ≤ H (u n).2 := by
          dsimp [H]
          rw [integral_dirac, htb0_val, posPart_def,
            max_eq_right (inv_nonneg.mpr (by positivity))]
          linarith [sq_nonneg ‖(u n).2.1‖, sq_nonneg ‖(u n).2.2‖]
        have hθH_ge : 1 ≤ θ n * H (u n).2 := by
          have hθ_nn : 0 ≤ θ n := by dsimp [θ]; positivity
          have hmul := mul_le_mul_of_nonneg_left hH_ge hθ_nn
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          dsimp [θ] at hmul ⊢
          rwa [mul_inv_cancel₀ hne] at hmul
        have hg_eq : g (((η_n n + (u n).2.2 : Lp ℝ 2 μ) : ℝ → ℝ) 0) = 0 := by
          dsimp [g]
          split_ifs with h
          · rfl
          · exact absurd hηtb h
        rw [hg_eq, zero_sub]
        linarith
      · have hg_eq : g (((η_n n + (u n).2.2 : Lp ℝ 2 μ) : ℝ → ℝ) 0) = M := by
          dsimp [g]
          split_ifs with h
          · exact absurd h hηtb
          · rfl
        have hγ_le : (u n).1.2 ≤ 1 / 4 := (abs_le.mp hγn).2
        have hγ_ge : -(1 / 4 : ℝ) ≤ (u n).1.2 := (abs_le.mp hγn).1
        have ht_ge : 3 / 4 ≤ 1 + ((u n).2.1 : ℝ → ℝ) 0 := by linarith [(abs_le.mp ht0n).1]
        have hlo := (smoothPosPart_sub_posPart_bounds hζ zero_lt_one (M - (u n).1.2)).1
        rw [one_mul] at hlo
        have hmax :
            2 * s₀ + 15 / 4 ≤ M - (u n).1.2 - smoothingLowerConst chenMangasarianKernel := by
          dsimp [M]; linarith
        have hsm_ge : 2 * s₀ + 15 / 4 ≤ smoothPosPart chenMangasarianKernel 1 (M - (u n).1.2) := by
          have h0 : M - (u n).1.2 ≤ max 0 (M - (u n).1.2) := le_max_right _ _
          linarith
        have hmul_ge : (2 * s₀ + 15 / 4) * (3 / 4) ≤
            smoothPosPart chenMangasarianKernel 1 (M - (u n).1.2) *
              (1 + ((u n).2.1 : ℝ → ℝ) 0) :=
          mul_le_mul hsm_ge ht_ge (by positivity) (by linarith)
        have hθ_nn : 0 ≤ θ n := by dsimp [θ]; positivity
        have hpen_nn : 0 ≤ θ n * H (u n).2 := mul_nonneg hθ_nn (hH.nonneg _)
        rw [hg_eq]
        linarith
    have hge_sup := (Filter.le_limsup_of_frequently_le hlow_ev.frequently
      (hu_le := by isBoundedDefault)).trans hsup
    rw [EReal.coe_le_coe_iff] at hge_sup
    linarith
  exact ⟨hμ, hΞ, hζ, isClosed_singleton, convex_singleton 0, singleton_nonempty 0,
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional, hs, hfg, hH, hθ, hpen, hρ_eq,
    hidT_eq, hρ_P, hsub_ev, hD_t_sub, hD_t_mem, hD_tb_mem, hnot_pen, hnot_ws⟩

end NonEvenPenaltyCounterexample

end Papers.arxiv_2604_00226
