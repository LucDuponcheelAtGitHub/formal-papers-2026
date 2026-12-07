module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.Puiseux
public import PaperLib.FieldTheory.RealClosure.PuiseuxHahnSeries
public import TauCeti.Algebra.Polynomial.RealClosed.Map
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff
public import Papers.arxiv_2603_15532.ArcDistance
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Convergent Real Puiseux Evaluation and Real-Closed Root Bridge

Connects convergent real Puiseux functions (`Real.IsPuiseuxAtZero`) at `0⁺` to formal real and
complex Puiseux series (`TauCeti.puiseuxField ℝ` and `PuiseuxSeries`) for Phi-Dung Hoang and
Hong-Duc Nguyen, *On the separation Łojasiewicz exponents of real analytic sets in the real plane*
(`arXiv:2603.15532v2`), proves that the subfield of convergent real Puiseux series is real closed
(`IsRealClosed`), and deduces that formal real Newton–Puiseux roots of a monic real-analytic
polynomial coincide near `0⁺` with convergent Lipschitz real root branches satisfying
`HasPuiseuxOrderAsymptotic` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.15532».realToComplexPuiseux`
* `Papers.«arxiv-2603.15532».toRealPuiseuxOfConv`, `Papers.«arxiv-2603.15532».toPuiseuxOfConv`
* `Papers.«arxiv-2603.15532».hasPuiseuxOrderAsymptotic_toPuiseuxOfConv`
* `Papers.«arxiv-2603.15532».exists_lipschitz_of_one_le_puiseuxOrder_toPuiseuxOfConv`
* `Papers.«arxiv-2603.15532».ConvPuiseuxSubfield`
* `Papers.«arxiv-2603.15532».instIsRealClosedConvPuiseuxSubfield`
* `Papers.«arxiv-2603.15532».exists_convergent_real_roots_monicOfCoeff`

## Source correspondence

* `Separation_Loj_8.tex`, Subsections `\label{subsection-key-lemmas}`
  (Lemma `\label{distance}`, lines 209–235) and `\label{Section3}` (convergent Puiseux arcs, lines
  273–286).
-/

public section

open Filter HahnSeries Metric Set Topology
open Real (IsPuiseuxAtZero isPuiseuxAtZero_const isPuiseuxAtZero_zero
  isPuiseuxAtZero_of_analyticAt exists_normalized_of_isPuiseuxAtZero
  exists_common_ramification exists_finset_puiseux_roots)
open TauCeti (puiseuxField mem_puiseuxField_iff_exists_den_dvd)
open TauCeti.Polynomial (monicOfCoeff eval_monicOfCoeff map_monicOfCoeff
  monic_monicOfCoeff natDegree_monicOfCoeff monicOfCoeff_coeff)
open scoped Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Embedding Formal Real Puiseux Series into Complex Puiseux Series -/

/-- Canonical ring embedding of `TauCeti.puiseuxField ℝ` into `PuiseuxSeries`. -/
noncomputable def realToComplexPuiseux : puiseuxField ℝ →+* PuiseuxSeries :=
  puiseuxField.mapRingHom (algebraMap ℝ ℂ)
theorem realToComplexPuiseux_def :
    realToComplexPuiseux = puiseuxField.mapRingHom (algebraMap ℝ ℂ) := by rfl
@[simp] theorem puiseuxCoeff_realToComplexPuiseux (φ : puiseuxField ℝ) (q : ℚ) :
    puiseuxCoeff (realToComplexPuiseux φ) q = (((φ : HahnSeries ℚ ℝ).coeff q : ℝ) : ℂ) := by
  rw [puiseuxCoeff_def, realToComplexPuiseux_def, puiseuxField.coe_mapRingHom,
    HahnSeries.coeff_mapRingHom]; rfl
@[simp] theorem realToComplexPuiseux_single (q : ℚ) (c : ℝ) :
    realToComplexPuiseux (puiseuxField.single ℝ q c) = puiseuxField.single ℂ q (c : ℂ) := by
  rw [realToComplexPuiseux_def, puiseuxField.mapRingHom_single]; rfl
theorem realToComplexPuiseux_injective : Function.Injective realToComplexPuiseux :=
  realToComplexPuiseux.injective
@[simp] theorem puiseuxOrder_realToComplexPuiseux (φ : puiseuxField ℝ) :
    puiseuxOrder (realToComplexPuiseux φ) = puiseuxField.addVal ℝ φ := by
  by_cases hφ : φ = 0
  · subst hφ; simp
  · have hne : (φ : HahnSeries ℚ ℝ) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hφ
    have hsupp : (φ : HahnSeries ℚ ℝ).support.Nonempty := support_nonempty_iff.mpr hne
    rw [puiseuxField.addVal_apply, orderTop_of_ne_zero hne, puiseuxOrder_eq_coe_iff]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [puiseuxCoeff_realToComplexPuiseux, Complex.ofReal_ne_zero]
      exact (mem_support _ _).mp ((φ : HahnSeries ℚ ℝ).isWF_support.min_mem hsupp)
    · rw [puiseuxCoeff_realToComplexPuiseux, Complex.ofReal_eq_zero]; by_contra hne_r
      exact not_lt_of_ge ((φ : HahnSeries ℚ ℝ).isWF_support.min_le hsupp
        ((mem_support (φ : HahnSeries ℚ ℝ) r).2 hne_r)) hr
theorem isRealPuiseux_realToComplexPuiseux (φ : puiseuxField ℝ) :
    IsRealPuiseux (realToComplexPuiseux φ) := fun _ ↦ by simp

/-- The range of `realToComplexPuiseux` is precisely `{ϕ : PuiseuxSeries | IsRealPuiseux ϕ}`. -/
theorem range_realToComplexPuiseux :
    range realToComplexPuiseux = {ϕ | IsRealPuiseux ϕ} := by
  ext ϕ; refine ⟨by rintro ⟨φ, rfl⟩; exact isRealPuiseux_realToComplexPuiseux φ, fun hϕ ↦ ?_⟩
  have hsupp_eq : Function.support (fun q : ℚ ↦ (puiseuxCoeff ϕ q).re) =
      (ϕ : HahnSeries ℚ ℂ).support := by
    ext q; rw [Function.mem_support, mem_support, ← puiseuxCoeff_def]
    exact ⟨fun hre hc ↦ hre (by simp [hc]), fun hc hre ↦ hc (Complex.ext hre (hϕ q))⟩
  let x : HahnSeries ℚ ℝ :=
    ⟨fun q ↦ (puiseuxCoeff ϕ q).re, hsupp_eq ▸ (ϕ : HahnSeries ℚ ℂ).isPWO_support⟩
  have hx_mem : x ∈ puiseuxField ℝ := by
    obtain ⟨n, hn⟩ := mem_puiseuxField_iff_exists_den_dvd.mp ϕ.2
    refine mem_puiseuxField_iff_exists_den_dvd.mpr ⟨n, fun q hq ↦ hn q ?_⟩
    have hq' : q ∈ Function.support (fun r : ℚ ↦ (puiseuxCoeff ϕ r).re) := (mem_support x q).1 hq
    rwa [hsupp_eq] at hq'
  exact ⟨⟨x, hx_mem⟩, puiseuxSeries_ext fun q ↦ by
    rw [puiseuxCoeff_realToComplexPuiseux]; exact Complex.ext rfl (hϕ q).symm⟩

/-! ### 2. Taylor Series at `0` and Convergent Real Puiseux Series Map -/

private theorem exists_Ioo_of_eventually_nhdsGT {P : ℝ → Prop} (h : ∀ᶠ y : ℝ in 𝓝[>] 0, P y) :
    ∃ δ > 0, ∀ y ∈ Ioo 0 δ, P y := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, hδ, fun y hy ↦ hb ?_ hy.1⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2
private theorem tendsto_pow_nhdsGT {p : ℕ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝[>] 0) := by
  have hcont : Continuous (fun t : ℝ ↦ t ^ p) := continuous_pow p
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [zero_pow hp.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ pow_pos ht p)
private theorem tendsto_rpow_inv_nhdsGT {p : ℕ} (hp : 0 < p) :
    Tendsto (fun y : ℝ ↦ y ^ ((p : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hp_inv : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp)
  have hcont : ContinuousAt (fun y : ℝ ↦ y ^ ((p : ℝ)⁻¹)) 0 :=
    continuousAt_id.rpow_const (Or.inr hp_inv.le)
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [Real.zero_rpow hp_inv.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hy ↦ Real.rpow_pos_of_pos hy _)
private theorem rpow_inv_pow_eq {p : ℕ} (hp : 0 < p) {y : ℝ} (hy : 0 < y) :
    (y ^ ((p : ℝ)⁻¹)) ^ p = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]
private theorem rpow_inv_lt_of_lt_pow {p : ℕ} (hp : 0 < p) {r y : ℝ} (hr : 0 < r)
    (hy0 : 0 < y) (hy : y < r ^ p) : y ^ ((p : ℝ)⁻¹) < r := by
  by_contra hge; push Not at hge
  linarith [pow_le_pow_left₀ hr.le hge p, rpow_inv_pow_eq hp hy0, hy]
private noncomputable def taylorSeries (h : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ iteratedDeriv k h 0 / k.factorial
private theorem coeff_taylorSeries (h : ℝ → ℝ) (k : ℕ) :
    (PowerSeries.coeff k) (taylorSeries h) = iteratedDeriv k h 0 / k.factorial :=
  PowerSeries.coeff_mk k _
private theorem taylorSeries_congr_nhdsGT {h₁ h₂ : ℝ → ℝ} (hh₁ : AnalyticAt ℝ h₁ 0)
    (hh₂ : AnalyticAt ℝ h₂ 0) (h : h₁ =ᶠ[𝓝[>] 0] h₂) : taylorSeries h₁ = taylorSeries h₂ := by
  have hev : h₁ =ᶠ[𝓝 0] h₂ := (hh₁.frequently_eq_iff_eventually_eq hh₂).mp
    (h.frequently.filter_mono (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx))
  ext k; simp only [coeff_taylorSeries, hev.iteratedDeriv_eq]
private theorem analyticAt_pow_zero (d : ℕ) : AnalyticAt ℝ (fun t : ℝ ↦ t ^ d) 0 :=
  analyticAt_id.fun_pow d
private theorem taylorSeries_const (c : ℝ) : taylorSeries (fun _ : ℝ ↦ c) = PowerSeries.C c := by
  ext (_ | k) <;> simp [coeff_taylorSeries, PowerSeries.coeff_C, iteratedDeriv_const]
private theorem taylorSeries_id : taylorSeries (fun t : ℝ ↦ t) = PowerSeries.X := by
  ext (_ | _ | k)
  · simp [coeff_taylorSeries]
  · simp [coeff_taylorSeries]
  · rw [coeff_taylorSeries, PowerSeries.coeff_X, iteratedDeriv_succ',
      show deriv (fun t : ℝ ↦ t) = fun _ : ℝ ↦ 1 from funext fun _ ↦ deriv_id _]
    simp [iteratedDeriv_const]
private theorem taylorSeries_fun_add {h₁ h₂ : ℝ → ℝ} (hh₁ : AnalyticAt ℝ h₁ 0)
    (hh₂ : AnalyticAt ℝ h₂ 0) :
    taylorSeries (fun t ↦ h₁ t + h₂ t) = taylorSeries h₁ + taylorSeries h₂ := by
  ext k; rw [map_add, coeff_taylorSeries, coeff_taylorSeries, coeff_taylorSeries]
  change iteratedDeriv k (h₁ + h₂) 0 / k.factorial = _
  rw [iteratedDeriv_add (hh₁.contDiffAt.of_le le_top) (hh₂.contDiffAt.of_le le_top), add_div]
private theorem taylorSeries_fun_mul {h₁ h₂ : ℝ → ℝ} (hh₁ : AnalyticAt ℝ h₁ 0)
    (hh₂ : AnalyticAt ℝ h₂ 0) :
    taylorSeries (fun t ↦ h₁ t * h₂ t) = taylorSeries h₁ * taylorSeries h₂ := by
  ext n; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_taylorSeries]; change iteratedDeriv n (h₁ * h₂) 0 / n.factorial = _
  rw [iteratedDeriv_mul (hh₁.contDiffAt.of_le le_top) (hh₂.contDiffAt.of_le le_top),
    Finset.sum_div]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range_succ_iff] at hi; rw [coeff_taylorSeries, coeff_taylorSeries]
  have hchoose : (n.choose i : ℝ) * i.factorial * (n - i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))]
  linear_combination (iteratedDeriv i h₁ 0 * iteratedDeriv (n - i) h₂ 0) * hchoose
private theorem taylorSeries_fun_pow (d : ℕ) :
    taylorSeries (fun t : ℝ ↦ t ^ d) = PowerSeries.X ^ d := by
  induction d with
  | zero => simpa using taylorSeries_const 1
  | succ d ih =>
    have hid : AnalyticAt ℝ (fun t : ℝ ↦ t) 0 := analyticAt_id
    rw [show (fun t : ℝ ↦ t ^ (d + 1)) = fun t ↦ t ^ d * t from funext fun t ↦ pow_succ t d,
      taylorSeries_fun_mul (analyticAt_pow_zero d) hid, ih, taylorSeries_id, pow_succ]
private theorem taylorSeries_comp_pow {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) (q : ℕ) (hq : 0 < q) :
    taylorSeries (fun t : ℝ ↦ h (t ^ q)) = PowerSeries.expand q hq.ne' (taylorSeries h) := by
  obtain ⟨r, hr⟩ := hh.hasFPowerSeriesAt
  have hr' := hr.mono (lt_min hr.r_pos zero_lt_one) (min_le_left r 1)
  have hcomp1 : HasFPowerSeriesAt (fun t : ℝ ↦ h (t ^ q)) (FormalMultilinearSeries.ofScalars ℝ
      fun n ↦ if q ∣ n then iteratedDeriv (n / q) h 0 / (n / q).factorial else 0) 0 :=
    ⟨min r 1, hr'.comp_pow_ofScalars (min_le_right r 1) hq⟩
  have hcomp2 := (hh.comp_of_eq (analyticAt_pow_zero q) (zero_pow hq.ne') :
    AnalyticAt ℝ (fun t ↦ h (t ^ q)) 0).hasFPowerSeriesAt
  ext n; have hn := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p n fun _ ↦ (1 : ℝ))
    (hcomp2.eq_formalMultilinearSeries hcomp1)
  simpa [Function.comp_def, coeff_taylorSeries, PowerSeries.coeff_expand,
    FormalMultilinearSeries.ofScalars_apply_eq] using hn

private noncomputable def rawRealPuiseux (p : ℕ+) (m : ℤ) (h : ℝ → ℝ) : puiseuxField ℝ :=
  puiseuxField.levelEmbedding ℝ p (HahnSeries.single m 1 * ofPowerSeries ℤ ℝ (taylorSeries h))
private theorem rawRealPuiseux_ramify (p q : ℕ+) (m : ℤ) {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) :
    rawRealPuiseux (p * q) (m * (q : ℤ)) (fun t ↦ h (t ^ (q : ℕ))) = rawRealPuiseux p m h := by
  dsimp only [rawRealPuiseux]; rw [taylorSeries_comp_pow hh (q : ℕ) q.pos,
    ← LaurentSeries.expand_coe, mul_comm m (q : ℤ), ← LaurentSeries.expand_single (R := ℝ) q m 1,
    ← map_mul, puiseuxField.levelEmbedding_expand]
private theorem rawRealPuiseux_eq_of_eventuallyEq {g₁ g₂ : ℝ → ℝ} (hg₁₂ : g₁ =ᶠ[𝓝[>] 0] g₂)
    {p₁ p₂ : ℕ+} {m₁ m₂ : ℤ} {h₁ h₂ : ℝ → ℝ} (hh₁ : AnalyticAt ℝ h₁ 0) (hh₂ : AnalyticAt ℝ h₂ 0)
    (hev₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, g₁ (t ^ (p₁ : ℕ)) = t ^ m₁ * h₁ t)
    (hev₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, g₂ (t ^ (p₂ : ℕ)) = t ^ m₂ * h₂ t) :
    rawRealPuiseux p₁ m₁ h₁ = rawRealPuiseux p₂ m₂ h₂ := by
  rw [← rawRealPuiseux_ramify p₁ p₂ m₁ hh₁, ← rawRealPuiseux_ramify p₂ p₁ m₂ hh₂, mul_comm p₂ p₁]
  let P : ℕ+ := p₁ * p₂; let M₁ : ℤ := m₁ * (p₂ : ℤ); let M₂ : ℤ := m₂ * (p₁ : ℤ)
  let H₁ : ℝ → ℝ := fun t ↦ h₁ (t ^ (p₂ : ℕ)); let H₂ : ℝ → ℝ := fun t ↦ h₂ (t ^ (p₁ : ℕ))
  have hH₁ : AnalyticAt ℝ H₁ 0 := hh₁.comp_of_eq (analyticAt_pow_zero p₂) (zero_pow p₂.ne_zero)
  have hH₂ : AnalyticAt ℝ H₂ 0 := hh₂.comp_of_eq (analyticAt_pow_zero p₁) (zero_pow p₁.ne_zero)
  have hev₁' := (IsPuiseuxAtZero.ramify p₂.pos hh₁ hev₁).2
  have hev₂' : ∀ᶠ t : ℝ in 𝓝[>] 0, g₂ (t ^ (P : ℕ)) = t ^ M₂ * H₂ t :=
    ((IsPuiseuxAtZero.ramify p₁.pos hh₂ hev₂).2).mono fun t ht ↦ by
      rwa [show (P : ℕ) = (p₂ : ℕ) * (p₁ : ℕ) from mul_comm _ _]
  let K : ℕ := (-min M₁ M₂).toNat
  have hK₁ : 0 ≤ M₁ + (K : ℤ) := by
    have := Int.self_le_toNat (-min M₁ M₂); have := min_le_left M₁ M₂; omega
  have hK₂ : 0 ≤ M₂ + (K : ℤ) := by
    have := Int.self_le_toNat (-min M₁ M₂); have := min_le_right M₁ M₂; omega
  let d₁ : ℕ := (M₁ + (K : ℤ)).toNat; let d₂ : ℕ := (M₂ + (K : ℤ)).toNat
  have hd₁ : (d₁ : ℤ) = M₁ + (K : ℤ) := Int.toNat_of_nonneg hK₁
  have hd₂ : (d₂ : ℤ) = M₂ + (K : ℤ) := Int.toNat_of_nonneg hK₂
  have heq_poly : (fun t : ℝ ↦ t ^ d₁ * H₁ t) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ t ^ d₂ * H₂ t := by
    filter_upwards [hev₁', hev₂', (tendsto_pow_nhdsGT P.pos).eventually hg₁₂, self_mem_nhdsWithin]
      with t ht₁ ht₂ hg_eq ht0
    have h1 : t ^ M₁ * H₁ t = t ^ M₂ * H₂ t := ht₁.symm.trans (hg_eq.trans ht₂)
    calc t ^ d₁ * H₁ t = t ^ (K : ℤ) * (t ^ M₁ * H₁ t) := by
          rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0.ne', hd₁, add_comm]
      _ = t ^ (K : ℤ) * (t ^ M₂ * H₂ t) := by rw [h1]
      _ = t ^ d₂ * H₂ t := by
          rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0.ne', hd₂, add_comm]
  have hts := taylorSeries_congr_nhdsGT ((analyticAt_pow_zero d₁).fun_mul hH₁)
    ((analyticAt_pow_zero d₂).fun_mul hH₂) heq_poly
  rw [taylorSeries_fun_mul (analyticAt_pow_zero d₁) hH₁,
    taylorSeries_fun_mul (analyticAt_pow_zero d₂) hH₂,
    taylorSeries_fun_pow, taylorSeries_fun_pow] at hts
  have hcoe_eq : HahnSeries.single (d₁ : ℤ) (1 : ℝ) * ofPowerSeries ℤ ℝ (taylorSeries H₁) =
      HahnSeries.single (d₂ : ℤ) (1 : ℝ) * ofPowerSeries ℤ ℝ (taylorSeries H₂) := by
    simpa only [map_mul, ofPowerSeries_X_pow] using congrArg (ofPowerSeries ℤ ℝ) hts
  have hmulK := congrArg (fun x ↦ HahnSeries.single (-(K : ℤ)) (1 : ℝ) * x) hcoe_eq
  have hk₁ : -(K : ℤ) + (d₁ : ℤ) = M₁ := by omega
  have hk₂ : -(K : ℤ) + (d₂ : ℤ) = M₂ := by omega
  exact congrArg (puiseuxField.levelEmbedding ℝ P)
    (by simpa only [← mul_assoc, single_mul_single, one_mul, hk₁, hk₂] using hmulK)
private theorem coeff_rawRealPuiseux_add_nat (p : ℕ+) (m : ℤ) (h : ℝ → ℝ) (k : ℕ) :
    ((rawRealPuiseux p m h : puiseuxField ℝ) : HahnSeries ℚ ℝ).coeff
      (((m + (k : ℤ) : ℤ) : ℚ) / (p : ℚ)) = iteratedDeriv k h 0 / k.factorial := by
  rw [rawRealPuiseux, puiseuxField.coe_levelEmbedding,
    LaurentSeries.coeff_ramifiedEmbedding_intCast_div, add_comm m (k : ℤ),
    coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff, coeff_taylorSeries]
private theorem coeff_rawRealPuiseux_lead (p : ℕ+) (m : ℤ) (h : ℝ → ℝ) :
    ((rawRealPuiseux p m h : puiseuxField ℝ) : HahnSeries ℚ ℝ).coeff ((m : ℚ) / p) = h 0 := by
  simpa using coeff_rawRealPuiseux_add_nat p m h 0
private theorem coeff_rawRealPuiseux_eq_zero_of_lt (p : ℕ+) (m : ℤ) (h : ℝ → ℝ) {q : ℚ}
    (hq : q < (m : ℚ) / (p : ℚ)) :
    ((rawRealPuiseux p m h : puiseuxField ℝ) : HahnSeries ℚ ℝ).coeff q = 0 := by
  rw [rawRealPuiseux, puiseuxField.coe_levelEmbedding]
  by_cases hdvd : q.den ∣ (p : ℕ)
  · obtain ⟨r, hr⟩ := hdvd; have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr p.pos
    have hr_ne : (r : ℚ) ≠ 0 := fun hr0 ↦
      hp_pos.ne' (by rw [hr]; push_cast; simp [hr0] : ((p : ℕ) : ℚ) = 0)
    let j : ℤ := q.num * (r : ℤ)
    have hq_eq : q = (j : ℚ) / (p : ℚ) := by
      dsimp only [j]; push_cast; rw [hr]; push_cast
      rw [mul_div_mul_right _ _ hr_ne, Rat.num_div_den]
    rw [hq_eq] at hq ⊢
    have hj_lt : j < m := by exact_mod_cast (div_lt_div_iff_of_pos_right hp_pos).mp hq
    rw [LaurentSeries.coeff_ramifiedEmbedding_intCast_div, show j = (j - m) + m by ring,
      coeff_single_mul_add, one_mul, ofPowerSeries_apply]
    refine embDomain_of_notMem_range ?_; rintro ⟨k, hk⟩; have hk_eq : (k : ℤ) = j - m := hk; omega
  · exact LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd p _ hdvd

/-- Formal real Puiseux series at `0⁺` associated to a convergent real Puiseux function `g`. -/
noncomputable def toRealPuiseuxOfConv (g : ℝ → ℝ) (hg : IsPuiseuxAtZero g) : puiseuxField ℝ :=
  rawRealPuiseux ⟨hg.choose, hg.choose_spec.1⟩ hg.choose_spec.2.choose
    hg.choose_spec.2.choose_spec.choose

/-- Formal complex Puiseux series at `0⁺` associated to a convergent real Puiseux function `g`. -/
noncomputable def toPuiseuxOfConv (g : ℝ → ℝ) (hg : IsPuiseuxAtZero g) : PuiseuxSeries :=
  realToComplexPuiseux (toRealPuiseuxOfConv g hg)
theorem toPuiseuxOfConv_def (g : ℝ → ℝ) (hg : IsPuiseuxAtZero g) :
    toPuiseuxOfConv g hg = realToComplexPuiseux (toRealPuiseuxOfConv g hg) := by rfl
private theorem toRealPuiseuxOfConv_eq_raw {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g) (p : ℕ+)
    {m : ℤ} {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0)
    (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ (p : ℕ)) = t ^ m * h t) :
    toRealPuiseuxOfConv g hg = rawRealPuiseux p m h := by
  obtain ⟨hh₀, hev₀⟩ := hg.choose_spec.2.choose_spec.choose_spec
  exact rawRealPuiseux_eq_of_eventuallyEq EventuallyEq.rfl hh₀ hh hev₀ hev
private theorem puiseuxOrder_toPuiseuxOfConv_of_repr {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g)
    {p : ℕ} (hp : 0 < p) {m : ℤ} {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) (hh0 : h 0 ≠ 0)
    (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ p) = t ^ m * h t) :
    puiseuxOrder (toPuiseuxOfConv g hg) = (((m : ℚ) / (p : ℚ) : ℚ) : WithTop ℚ) := by
  let P : ℕ+ := ⟨p, hp⟩
  rw [toPuiseuxOfConv_def, toRealPuiseuxOfConv_eq_raw hg P hh hev, puiseuxOrder_eq_coe_iff]
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [puiseuxCoeff_realToComplexPuiseux, Complex.ofReal_ne_zero]
    exact (coeff_rawRealPuiseux_lead P m h).symm ▸ hh0
  · rw [puiseuxCoeff_realToComplexPuiseux, Complex.ofReal_eq_zero]
    exact coeff_rawRealPuiseux_eq_zero_of_lt P m h hr
theorem toRealPuiseuxOfConv_congr {g₁ g₂ : ℝ → ℝ} (hg₁ : IsPuiseuxAtZero g₁)
    (hg₂ : IsPuiseuxAtZero g₂) (heq : g₁ =ᶠ[𝓝[>] 0] g₂) :
    toRealPuiseuxOfConv g₁ hg₁ = toRealPuiseuxOfConv g₂ hg₂ :=
  rawRealPuiseux_eq_of_eventuallyEq heq hg₁.choose_spec.2.choose_spec.choose_spec.1
    hg₂.choose_spec.2.choose_spec.choose_spec.1 hg₁.choose_spec.2.choose_spec.choose_spec.2
    hg₂.choose_spec.2.choose_spec.choose_spec.2
theorem toPuiseuxOfConv_congr {g₁ g₂ : ℝ → ℝ} (hg₁ : IsPuiseuxAtZero g₁)
    (hg₂ : IsPuiseuxAtZero g₂) (heq : g₁ =ᶠ[𝓝[>] 0] g₂) :
    toPuiseuxOfConv g₁ hg₁ = toPuiseuxOfConv g₂ hg₂ :=
  congrArg realToComplexPuiseux (toRealPuiseuxOfConv_congr hg₁ hg₂ heq)
theorem isRealPuiseux_toPuiseuxOfConv (g : ℝ → ℝ) (hg : IsPuiseuxAtZero g) :
    IsRealPuiseux (toPuiseuxOfConv g hg) := isRealPuiseux_realToComplexPuiseux _
@[simp] theorem toRealPuiseuxOfConv_const (c : ℝ) (hc : IsPuiseuxAtZero (fun _ : ℝ ↦ c)) :
    toRealPuiseuxOfConv (fun _ : ℝ ↦ c) hc = algebraMap ℝ (puiseuxField ℝ) c := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, c = t ^ (0 : ℤ) * c := Eventually.of_forall fun _ ↦ by simp
  rw [toRealPuiseuxOfConv_eq_raw hc 1 analyticAt_const hev]
  have hraw : rawRealPuiseux 1 0 (fun _ : ℝ ↦ c) = puiseuxField.single ℝ 0 (c * 1) := by
    apply Subtype.ext; dsimp only [rawRealPuiseux]
    rw [taylorSeries_const, ofPowerSeries_C, single_zero_one, one_mul,
      puiseuxField.coe_levelEmbedding, puiseuxField.coe_single, mul_one]
    exact (LaurentSeries.ramifiedEmbedding_single 1 0 c).trans (by simp)
  have hs1 : puiseuxField.single ℝ 0 (1 : ℝ) = 1 :=
    Subtype.ext ((puiseuxField.coe_single 0 (1 : ℝ)).trans single_zero_one)
  rw [hraw, ← puiseuxField.algebraMap_mul_single, hs1, mul_one]
theorem toRealPuiseuxOfConv_zero (h0 : IsPuiseuxAtZero (0 : ℝ → ℝ)) :
    toRealPuiseuxOfConv (0 : ℝ → ℝ) h0 = 0 := by
  have hc : (0 : ℝ → ℝ) = fun _ : ℝ ↦ (0 : ℝ) := rfl; simp [hc]
theorem toRealPuiseuxOfConv_one (h1 : IsPuiseuxAtZero (fun _ : ℝ ↦ (1 : ℝ))) :
    toRealPuiseuxOfConv (fun _ : ℝ ↦ (1 : ℝ)) h1 = 1 := by simp
theorem toRealPuiseuxOfConv_add {f g : ℝ → ℝ} (hf : IsPuiseuxAtZero f) (hg : IsPuiseuxAtZero g)
    (hfg : IsPuiseuxAtZero (fun t ↦ f t + g t)) :
    toRealPuiseuxOfConv (fun t ↦ f t + g t) hfg =
      toRealPuiseuxOfConv f hf + toRealPuiseuxOfConv g hg := by
  obtain ⟨p, hp, m, h, hh, hev⟩ := exists_common_ramification
    (fun b : Bool ↦ if b then f else g) (fun b ↦ by cases b <;> assumption)
  let m₀ : ℤ := min (m true) (m false)
  let d₁ : ℕ := (m true - m₀).toNat; let d₂ : ℕ := (m false - m₀).toNat
  have hd₁ : (d₁ : ℤ) = m true - m₀ := Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_left _ _))
  have hd₂ : (d₂ : ℤ) = m false - m₀ := Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_right _ _))
  have hev_add : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (f (t ^ p) + g (t ^ p)) = t ^ m₀ * (t ^ d₁ * h true t + t ^ d₂ * h false t) := by
    filter_upwards [hev true, hev false, self_mem_nhdsWithin] with t ht₁ ht₂ ht0
    simp only [↓reduceIte, Bool.false_eq_true] at ht₁ ht₂
    rw [ht₁, ht₂, mul_add]; congr 1 <;>
      simp only [← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0.ne', hd₁, hd₂, add_sub_cancel]
  rw [toRealPuiseuxOfConv_eq_raw hf ⟨p, hp⟩ (hh true) (by simpa using hev true),
    toRealPuiseuxOfConv_eq_raw hg ⟨p, hp⟩ (hh false) (by simpa using hev false),
    toRealPuiseuxOfConv_eq_raw hfg ⟨p, hp⟩ (((analyticAt_pow_zero d₁).fun_mul (hh true)).fun_add
      ((analyticAt_pow_zero d₂).fun_mul (hh false))) hev_add]
  dsimp only [rawRealPuiseux]; rw [← map_add]; congr 1
  rw [taylorSeries_fun_add ((analyticAt_pow_zero d₁).fun_mul (hh true))
      ((analyticAt_pow_zero d₂).fun_mul (hh false)),
    taylorSeries_fun_mul (analyticAt_pow_zero d₁) (hh true),
    taylorSeries_fun_mul (analyticAt_pow_zero d₂) (hh false),
    taylorSeries_fun_pow, taylorSeries_fun_pow, map_add, map_mul, map_mul,
    ofPowerSeries_X_pow, ofPowerSeries_X_pow, mul_add]
  have hk₁ : m₀ + (d₁ : ℤ) = m true := by omega
  have hk₂ : m₀ + (d₂ : ℤ) = m false := by omega
  congr 1 <;> simp only [← mul_assoc, single_mul_single, one_mul, hk₁, hk₂]
theorem toRealPuiseuxOfConv_mul {f g : ℝ → ℝ} (hf : IsPuiseuxAtZero f) (hg : IsPuiseuxAtZero g)
    (hfg : IsPuiseuxAtZero (fun t ↦ f t * g t)) :
    toRealPuiseuxOfConv (fun t ↦ f t * g t) hfg =
      toRealPuiseuxOfConv f hf * toRealPuiseuxOfConv g hg := by
  obtain ⟨p, hp, m, h, hh, hev⟩ := exists_common_ramification
    (fun b : Bool ↦ if b then f else g) (fun b ↦ by cases b <;> assumption)
  have hev_mul : ∀ᶠ t : ℝ in 𝓝[>] 0,
      f (t ^ p) * g (t ^ p) = t ^ (m true + m false) * (h true t * h false t) := by
    filter_upwards [hev true, hev false, self_mem_nhdsWithin] with t ht₁ ht₂ ht0
    simp only [↓reduceIte, Bool.false_eq_true] at ht₁ ht₂; rw [ht₁, ht₂, zpow_add₀ ht0.ne']; ring
  rw [toRealPuiseuxOfConv_eq_raw hf ⟨p, hp⟩ (hh true) (by simpa using hev true),
    toRealPuiseuxOfConv_eq_raw hg ⟨p, hp⟩ (hh false) (by simpa using hev false),
    toRealPuiseuxOfConv_eq_raw hfg ⟨p, hp⟩ ((hh true).fun_mul (hh false)) hev_mul]
  dsimp only [rawRealPuiseux]; rw [← map_mul]; congr 1
  rw [taylorSeries_fun_mul (hh true) (hh false), map_mul,
    show HahnSeries.single (m true + m false) (1 : ℝ) =
      HahnSeries.single (m true) 1 * HahnSeries.single (m false) 1 by simp [single_mul_single]]
  ring
theorem toRealPuiseuxOfConv_neg {f : ℝ → ℝ} (hf : IsPuiseuxAtZero f)
    (hnf : IsPuiseuxAtZero (fun t ↦ -f t)) :
    toRealPuiseuxOfConv (fun t ↦ -f t) hnf = -toRealPuiseuxOfConv f hf := by
  rw [toRealPuiseuxOfConv_congr hnf ((isPuiseuxAtZero_const (-1)).mul hf)
      (Eventually.of_forall fun t ↦ (neg_one_mul (f t)).symm),
    toRealPuiseuxOfConv_mul (isPuiseuxAtZero_const (-1)) hf, toRealPuiseuxOfConv_const (-1)]; simp
theorem toRealPuiseuxOfConv_sub {f g : ℝ → ℝ} (hf : IsPuiseuxAtZero f) (hg : IsPuiseuxAtZero g)
    (hfg : IsPuiseuxAtZero (fun t ↦ f t - g t)) :
    toRealPuiseuxOfConv (fun t ↦ f t - g t) hfg =
      toRealPuiseuxOfConv f hf - toRealPuiseuxOfConv g hg := by
  rw [toRealPuiseuxOfConv_congr hfg (hf.add hg.neg)
      (Eventually.of_forall fun t ↦ sub_eq_add_neg (f t) (g t)),
    toRealPuiseuxOfConv_add hf hg.neg, toRealPuiseuxOfConv_neg hg hg.neg, sub_eq_add_neg]
theorem toRealPuiseuxOfConv_pow {f : ℝ → ℝ} (hf : IsPuiseuxAtZero f) (k : ℕ)
    (hfk : IsPuiseuxAtZero (fun t ↦ f t ^ k)) :
    toRealPuiseuxOfConv (fun t ↦ f t ^ k) hfk = toRealPuiseuxOfConv f hf ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [toRealPuiseuxOfConv_congr hfk ((hf.pow k).mul hf)
        (Eventually.of_forall fun t ↦ pow_succ (f t) k),
      toRealPuiseuxOfConv_mul (hf.pow k) hf, ih (hf.pow k), pow_succ]
theorem toRealPuiseuxOfConv_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i, IsPuiseuxAtZero (f i)) (hs : IsPuiseuxAtZero (fun t ↦ ∑ i ∈ s, f i t)) :
    toRealPuiseuxOfConv (fun t ↦ ∑ i ∈ s, f i t) hs =
      ∑ i ∈ s, toRealPuiseuxOfConv (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact toRealPuiseuxOfConv_zero hs
  | @insert a s ha ih =>
    have hs_p : IsPuiseuxAtZero (fun t ↦ ∑ i ∈ s, f i t) := IsPuiseuxAtZero.sum s fun i _ ↦ hf i
    rw [toRealPuiseuxOfConv_congr hs ((hf a).add hs_p)
        (Eventually.of_forall fun _ ↦ Finset.sum_insert ha),
      toRealPuiseuxOfConv_add (hf a) hs_p, Finset.sum_insert ha, ih hs_p]
theorem toPuiseuxOfConv_sub {f g : ℝ → ℝ} (hf : IsPuiseuxAtZero f) (hg : IsPuiseuxAtZero g)
    (hfg : IsPuiseuxAtZero (fun t ↦ f t - g t)) :
    toPuiseuxOfConv (fun t ↦ f t - g t) hfg = toPuiseuxOfConv f hf - toPuiseuxOfConv g hg := by
  rw [toPuiseuxOfConv_def, toPuiseuxOfConv_def, toPuiseuxOfConv_def,
    toRealPuiseuxOfConv_sub hf hg hfg, map_sub]
theorem toRealPuiseuxOfConv_eq_zero_iff {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g) :
    toRealPuiseuxOfConv g hg = 0 ↔ g =ᶠ[𝓝[>] 0] 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rcases exists_normalized_of_isPuiseuxAtZero hg with hz | ⟨p, hp, m, h, hh, hh0, hev⟩
    · exact hz
    · rw [toRealPuiseuxOfConv_eq_raw hg ⟨p, hp⟩ hh hev] at h0
      have hc := coeff_rawRealPuiseux_lead ⟨p, hp⟩ m h
      simp only [h0, ZeroMemClass.coe_zero, coeff_zero] at hc; exact absurd hc.symm hh0
  · rw [toRealPuiseuxOfConv_congr hg isPuiseuxAtZero_zero h0, toRealPuiseuxOfConv_zero]
theorem toPuiseuxOfConv_eq_zero_iff {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g) :
    toPuiseuxOfConv g hg = 0 ↔ g =ᶠ[𝓝[>] 0] 0 := by
  rw [toPuiseuxOfConv_def, map_eq_zero_iff _ realToComplexPuiseux_injective,
    toRealPuiseuxOfConv_eq_zero_iff]
theorem toPuiseuxOfConv_eq_iff {g₁ g₂ : ℝ → ℝ} (hg₁ : IsPuiseuxAtZero g₁)
    (hg₂ : IsPuiseuxAtZero g₂) :
    toPuiseuxOfConv g₁ hg₁ = toPuiseuxOfConv g₂ hg₂ ↔ g₁ =ᶠ[𝓝[>] 0] g₂ := by
  rw [← sub_eq_zero, ← toPuiseuxOfConv_sub hg₁ hg₂ (hg₁.sub hg₂), toPuiseuxOfConv_eq_zero_iff]
  exact ⟨fun h ↦ h.mono fun _ ht ↦ sub_eq_zero.mp ht,
    fun h ↦ h.mono fun _ ht ↦ sub_eq_zero.mpr ht⟩
theorem toRealPuiseuxOfConv_inv {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g)
    (hinv : IsPuiseuxAtZero (fun t ↦ (g t)⁻¹)) :
    toRealPuiseuxOfConv (fun t ↦ (g t)⁻¹) hinv = (toRealPuiseuxOfConv g hg)⁻¹ := by
  by_cases h0 : g =ᶠ[𝓝[>] 0] 0
  · rw [toRealPuiseuxOfConv_congr hg isPuiseuxAtZero_zero h0,
      toRealPuiseuxOfConv_congr hinv isPuiseuxAtZero_zero (h0.mono fun _ ht ↦ by simp [ht]),
      toRealPuiseuxOfConv_zero, inv_zero]
  · have hev_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ≠ 0 := by
      rcases hg.eventually_sign_const with hz | hp | hn
      · exact absurd hz h0
      · exact hp.mono fun _ ht ↦ ht.ne'
      · exact hn.mono fun _ ht ↦ ht.ne
    have hser_ne : toRealPuiseuxOfConv g hg ≠ 0 := (toRealPuiseuxOfConv_eq_zero_iff hg).not.mpr h0
    have hprod : toRealPuiseuxOfConv g hg * toRealPuiseuxOfConv (fun t ↦ (g t)⁻¹) hinv = 1 := by
      rw [← toRealPuiseuxOfConv_mul hg hinv (hg.mul hinv),
        toRealPuiseuxOfConv_congr (hg.mul hinv) (isPuiseuxAtZero_const 1)
          (hev_ne.mono fun _ ht ↦ mul_inv_cancel₀ ht), toRealPuiseuxOfConv_one]
    exact mul_left_cancel₀ hser_ne (hprod.trans (mul_inv_cancel₀ hser_ne).symm)
private theorem lead_pos_iff_eventually_pos {g : ℝ → ℝ} {p : ℕ} (hp : 0 < p) {m : ℤ} {h : ℝ → ℝ}
    (hh : AnalyticAt ℝ h 0) (hh0 : h 0 ≠ 0) (hev : ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ p) = t ^ m * h t) :
    0 < h 0 ↔ ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g t := by
  refine ⟨fun hh_pos ↦ ?_, fun hg_pos ↦ ?_⟩
  · filter_upwards [(tendsto_rpow_inv_nhdsGT hp).eventually hev, (tendsto_rpow_inv_nhdsGT hp
      ).eventually ((hh.continuousAt.eventually (Ioi_mem_nhds hh_pos)).filter_mono
        nhdsWithin_le_nhds), self_mem_nhdsWithin] with y hy_eq hy_h hy0
    rw [rpow_inv_pow_eq hp hy0] at hy_eq; rw [hy_eq]
    exact mul_pos (zpow_pos (Real.rpow_pos_of_pos hy0 _) m) hy_h
  · by_contra hle; push Not at hle
    obtain ⟨t, ⟨⟨ht_g, ht_eq⟩, ht_h⟩, ht0⟩ := (((((tendsto_pow_nhdsGT hp).eventually hg_pos).and
      hev).and ((hh.continuousAt.eventually (Iio_mem_nhds (lt_of_le_of_ne hle hh0))).filter_mono
        nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    exact not_lt_of_gt ht_g (ht_eq ▸ mul_neg_of_pos_of_neg (zpow_pos ht0 m) ht_h)

/-- Order preservation: `0 < toRealPuiseuxOfConv g hg` iff `0 < g t` eventually on `𝓝[>] 0`. -/
theorem pos_toRealPuiseuxOfConv_iff {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g) :
    0 < toRealPuiseuxOfConv g hg ↔ ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g t := by
  rcases exists_normalized_of_isPuiseuxAtZero hg with h0 | ⟨p, hp, m, h, hh, hh0, hev⟩
  · rw [(toRealPuiseuxOfConv_eq_zero_iff hg).mpr h0]
    exact ⟨fun hlt ↦ absurd hlt (lt_irrefl 0),
      fun hpos ↦ let ⟨_, ht1, ht0⟩ := (hpos.and h0).exists; absurd ht0 (ne_of_gt ht1)⟩
  · let P : ℕ+ := ⟨p, hp⟩; let q₀ : ℚ := (m : ℚ) / (P : ℚ)
    rw [toRealPuiseuxOfConv_eq_raw hg P hh hev, puiseuxField.lt_iff_toLex_lt,
      HahnSeries.lt_iff, ← lead_pos_iff_eventually_pos hp hh hh0 hev]
    have hcq₀ := coeff_rawRealPuiseux_lead P m h
    have hlt_q₀ := fun j (hj : j < q₀) ↦ coeff_rawRealPuiseux_eq_zero_of_lt P m h hj
    refine ⟨fun ⟨i, hi_lt, hi_pos⟩ ↦ ?_, fun hh_pos ↦ ⟨q₀, fun j hj ↦ ?_, ?_⟩⟩
    · simp only [ofLex_toLex, ZeroMemClass.coe_zero, coeff_zero] at hi_lt hi_pos
      rcases lt_trichotomy i q₀ with hlt | rfl | hgt
      · exact absurd (hlt_q₀ i hlt) (ne_of_gt hi_pos)
      · rwa [hcq₀] at hi_pos
      · exact absurd (hi_lt q₀ hgt).symm (hcq₀ ▸ hh0)
    · simp only [ofLex_toLex, ZeroMemClass.coe_zero, coeff_zero, hlt_q₀ j hj]
    · simp only [ofLex_toLex, ZeroMemClass.coe_zero, coeff_zero]; rwa [hcq₀]

/-- Every convergent real Puiseux function `g` satisfies `HasPuiseuxOrderAsymptotic` with respect
to its formal series `toPuiseuxOfConv g hg`. -/
theorem hasPuiseuxOrderAsymptotic_toPuiseuxOfConv (g : ℝ → ℝ) (hg : IsPuiseuxAtZero g) :
    HasPuiseuxOrderAsymptotic (toPuiseuxOfConv g hg) g := by
  rcases exists_normalized_of_isPuiseuxAtZero hg with h0 | ⟨p, hp, m, h, hh, hh0, hev⟩
  · rw [(toPuiseuxOfConv_eq_zero_iff hg).mpr h0, hasPuiseuxOrderAsymptotic_zero_iff]; exact h0
  · let q₀ : ℚ := (m : ℚ) / (p : ℚ)
    rw [hasPuiseuxOrderAsymptotic_of_order_eq
      (puiseuxOrder_toPuiseuxOfConv_of_repr hg hp hh hh0 hev)]
    have habs0 : 0 < |h 0| := abs_pos.mpr hh0
    have hb_h : ∀ᶠ t : ℝ in 𝓝[>] 0, |h 0| / 2 ≤ |h t| ∧ |h t| ≤ 2 * |h 0| :=
      ((hh.continuousAt.abs.eventually (Ioo_mem_nhds (half_lt_self habs0) (by linarith))
        ).filter_mono nhdsWithin_le_nhds).mono fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩
    obtain ⟨r, hr, hr_b⟩ := exists_Ioo_of_eventually_nhdsGT (hev.and hb_h)
    refine ⟨|h 0| / 2, 2 * |h 0|, r ^ p, half_pos habs0, by linarith, pow_pos hr p, fun y hy ↦ ?_⟩
    let t : ℝ := y ^ ((p : ℝ)⁻¹)
    obtain ⟨hgy, hlo, hhi⟩ := hr_b t ⟨Real.rpow_pos_of_pos hy.1 _,
      rpow_inv_lt_of_lt_pow hp hr hy.1 hy.2⟩
    have htm_eq : t ^ m = y ^ (q₀ : ℝ) := by
      dsimp only [t, q₀]; rw [← Real.rpow_intCast, ← Real.rpow_mul hy.1.le]
      congr 1; push_cast; ring
    rw [rpow_inv_pow_eq hp hy.1] at hgy
    rw [hgy, htm_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy.1 _)]
    exact ⟨by nlinarith [Real.rpow_pos_of_pos hy.1 (q₀ : ℝ)],
      by nlinarith [Real.rpow_pos_of_pos hy.1 (q₀ : ℝ)]⟩

private theorem pow_den_rpow_rat (q : ℚ) {t : ℝ} (ht : 0 < t) :
    (t ^ q.den) ^ (q : ℝ) = t ^ q.num * (1 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_one, ← Real.rpow_intCast]; congr 1
  have hq_div : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
  rw [hq_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
theorem isPuiseuxAtZero_rpow_rat (q : ℚ) : IsPuiseuxAtZero (fun y : ℝ ↦ y ^ (q : ℝ)) :=
  ⟨q.den, q.den_pos, q.num, fun _ ↦ 1, analyticAt_const,
    eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ pow_den_rpow_rat q ht⟩
@[simp] theorem toRealPuiseuxOfConv_rpow_rat (q : ℚ) :
    toRealPuiseuxOfConv (fun y : ℝ ↦ y ^ (q : ℝ)) (isPuiseuxAtZero_rpow_rat q) =
      puiseuxField.single ℝ q 1 := by
  let D : ℕ+ := ⟨q.den, q.den_pos⟩
  rw [toRealPuiseuxOfConv_eq_raw (isPuiseuxAtZero_rpow_rat q) D analyticAt_const
    (eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ pow_den_rpow_rat q ht)]
  apply Subtype.ext; ext r; dsimp only [rawRealPuiseux]
  rw [taylorSeries_const, ofPowerSeries_C, C_one, mul_one, puiseuxField.coe_levelEmbedding,
    LaurentSeries.ramifiedEmbedding_single, puiseuxField.coe_single,
    show ((q.num : ℚ) / (D : ℚ)) = q from Rat.num_div_den q]

/-- Every real Puiseux series with finite support is realized by an explicit finite real Puiseux
sum `y ↦ ∑ q ∈ s, (puiseuxCoeff ϕ q).re * y ^ (q : ℝ)`. -/
theorem exists_conv_of_isRealPuiseux_of_finite_support {ϕ : PuiseuxSeries}
    (hreal : IsRealPuiseux ϕ) (hfin : (ϕ : HahnSeries ℚ ℂ).support.Finite) :
    ∃ g : ℝ → ℝ, ∃ hg : IsPuiseuxAtZero g, toPuiseuxOfConv g hg = ϕ := by
  let s : Finset ℚ := hfin.toFinset
  let f : ℚ → ℝ → ℝ := fun q y ↦ (puiseuxCoeff ϕ q).re * y ^ (q : ℝ)
  have hf : ∀ q : ℚ, IsPuiseuxAtZero (f q) := fun q ↦
    (isPuiseuxAtZero_const _).mul (isPuiseuxAtZero_rpow_rat q)
  have hg : IsPuiseuxAtZero (fun y ↦ ∑ q ∈ s, f q y) := IsPuiseuxAtZero.sum s fun q _ ↦ hf q
  refine ⟨fun y ↦ ∑ q ∈ s, f q y, hg, ?_⟩
  rw [toPuiseuxOfConv_def, toRealPuiseuxOfConv_sum s hf hg, map_sum]; ext r
  rw [puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, coeff_sum]
  have hterm : ∀ q ∈ s, ((realToComplexPuiseux
      (toRealPuiseuxOfConv (f q) (hf q)) : PuiseuxSeries) : HahnSeries ℚ ℂ).coeff r =
      if q = r then puiseuxCoeff ϕ q else 0 := by
    intro q _; dsimp only [f]
    rw [toRealPuiseuxOfConv_mul (isPuiseuxAtZero_const _) (isPuiseuxAtZero_rpow_rat q),
      toRealPuiseuxOfConv_const, toRealPuiseuxOfConv_rpow_rat, puiseuxField.algebraMap_mul_single,
      mul_one, realToComplexPuiseux_single, puiseuxField.coe_single, coeff_single]
    by_cases hqr : q = r
    · subst hqr; simp only [↓reduceIte]; exact Complex.ext rfl (by simp [hreal q])
    · have hrq : r ≠ q := Ne.symm hqr; simp [hqr, hrq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s r]
  split_ifs with hmem
  · exact rfl
  · symm; by_contra hne
    exact hmem (hfin.mem_toFinset.mpr ((mem_support (ϕ : HahnSeries ℚ ℂ) r).mpr hne))
theorem exists_conv_of_isRealPuiseux_rhoApprox {ϕ : PuiseuxSeries} {ρ : ℚ} {c : ℝ}
    (hreal : IsRealPuiseux (rhoApprox ϕ ρ c)) :
    ∃ g : ℝ → ℝ, ∃ hg : IsPuiseuxAtZero g, toPuiseuxOfConv g hg = rhoApprox ϕ ρ c := by
  classical
  refine exists_conv_of_isRealPuiseux_of_finite_support hreal
    ((insert ρ (supportLtFinset ϕ ρ)).finite_toSet.subset fun q hq ↦ ?_)
  rw [mem_support, ← puiseuxCoeff_def, puiseuxCoeff_rhoApprox] at hq
  rw [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, mem_supportLtFinset_iff]
  rcases lt_trichotomy q ρ with hlt | rfl | hgt
  · exact Or.inr ⟨by simpa [hlt] using hq, hlt⟩
  · exact Or.inl rfl
  · simp [hgt.not_gt, hgt.ne'] at hq

/-- **Local Lipschitzness for order `≥ 1`**: if `(1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv g
hg)`, then `g` is Lipschitz on `Set.Ioo 0 δ₁` for some `δ₁ > 0`. -/
theorem exists_lipschitz_of_one_le_puiseuxOrder_toPuiseuxOfConv {g : ℝ → ℝ}
    (hg : IsPuiseuxAtZero g) (hord : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv g hg)) :
    ∃ δ₁ L : ℝ, 0 < δ₁ ∧ 0 ≤ L ∧
      ∀ y₁ ∈ Ioo 0 δ₁, ∀ y₂ ∈ Ioo 0 δ₁, |g y₁ - g y₂| ≤ L * |y₁ - y₂| := by
  rcases exists_normalized_of_isPuiseuxAtZero hg with h0 | ⟨p, hp, m, h, hh, hh0, hev⟩
  · obtain ⟨δ₁, hδ₁, hb⟩ := exists_Ioo_of_eventually_nhdsGT h0
    exact ⟨δ₁, 0, hδ₁, le_rfl, fun y₁ hy₁ y₂ hy₂ ↦ by simp [hb y₁ hy₁, hb y₂ hy₂]⟩
  · have hpm_int : (p : ℤ) ≤ m := by
      have h1 : (1 : ℚ) ≤ (m : ℚ) / p := WithTop.coe_le_coe.mp
        (puiseuxOrder_toPuiseuxOfConv_of_repr hg hp hh hh0 hev ▸ hord)
      exact_mod_cast (one_mul (p : ℚ) ▸ (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp h1 : (p : ℚ) ≤ m)
    let d : ℕ := m.toNat; have hd_int : (d : ℤ) = m := Int.toNat_of_nonneg (by omega)
    let u : ℝ → ℝ := fun z ↦ z ^ d * h z; have hpd : p ≤ d := by omega
    let v : ℝ → ℝ := fun z ↦
      ((d : ℝ) * z ^ (d - p) * h z + z ^ (d - p + 1) * deriv h z) / (p : ℝ)
    have hv_an : AnalyticAt ℝ v 0 :=
      (((analyticAt_const.fun_mul (analyticAt_pow_zero (d - p))).fun_mul hh).fun_add
        ((analyticAt_pow_zero (d - p + 1)).fun_mul hh.deriv)).fun_div analyticAt_const
        (Nat.cast_ne_zero.mpr hp.ne')
    have hv_bdd : ∀ᶠ z : ℝ in 𝓝 0, |v z| ≤ |v 0| + 1 :=
      (hv_an.continuousAt.abs.eventually (Iio_mem_nhds (lt_add_one |v 0|))).mono fun _ hz ↦ hz.le
    obtain ⟨r, hr, hr_h⟩ := exists_Ioo_of_eventually_nhdsGT
      (hev.and ((hh.eventually_analyticAt.and hv_bdd).filter_mono nhdsWithin_le_nhds))
    let δ₁ : ℝ := r ^ p; let L : ℝ := |v 0| + 1
    have hderiv_on : ∀ y ∈ Ioo 0 δ₁,
        HasDerivWithinAt g (v (y ^ ((p : ℝ)⁻¹))) (Ioo 0 δ₁) y ∧ ‖v (y ^ ((p : ℝ)⁻¹))‖ ≤ L := by
      intro y hy; let z : ℝ := y ^ ((p : ℝ)⁻¹); have hz_pos : 0 < z := Real.rpow_pos_of_pos hy.1 _
      obtain ⟨_, hh_z, hv_z⟩ := hr_h z ⟨hz_pos, rpow_inv_lt_of_lt_pow hp hr hy.1 hy.2⟩
      have hdu : HasDerivAt u ((p : ℝ) * z ^ (p - 1) * v z) z := by
        convert (hasDerivAt_pow d z).mul hh_z.differentiableAt.hasDerivAt using 1; dsimp only [v]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        have hexp1 : z ^ (p - 1) * z ^ (d - p) = z ^ (d - 1) := by rw [← pow_add]; congr 1; omega
        have hexp2 : z ^ (p - 1) * z ^ (d - p + 1) = z ^ d := by rw [← pow_add]; congr 1; omega
        field_simp [hp_ne]; linear_combination (d : ℝ) * h z * hexp1 + deriv h z * hexp2
      have hpz_ne : (p : ℝ) * z ^ (p - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (pow_ne_zero _ hz_pos.ne')
      have hdrpow : HasDerivAt (fun x : ℝ ↦ x ^ ((p : ℝ)⁻¹)) (((p : ℝ) * z ^ (p - 1))⁻¹) y :=
        HasDerivAt.of_local_left_inverse (continuousAt_id.rpow_const (Or.inl hy.1.ne'))
          (hasDerivAt_pow p z) hpz_ne
          (eventually_of_mem (Ioi_mem_nhds hy.1) fun _ hx ↦ rpow_inv_pow_eq hp hx)
      have hcomp_raw : HasDerivAt (u ∘ fun x : ℝ ↦ x ^ ((p : ℝ)⁻¹))
          ((p : ℝ) * z ^ (p - 1) * v z * ((p : ℝ) * z ^ (p - 1))⁻¹) y := hdu.comp y hdrpow
      rw [show (p : ℝ) * z ^ (p - 1) * v z * ((p : ℝ) * z ^ (p - 1))⁻¹ = v z by
        rw [mul_right_comm, mul_inv_cancel₀ hpz_ne, one_mul]] at hcomp_raw
      have hcongr_nhd : g =ᶠ[𝓝 y] (u ∘ fun x : ℝ ↦ x ^ ((p : ℝ)⁻¹)) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
        have hgx := (hr_h (x ^ ((p : ℝ)⁻¹))
          ⟨Real.rpow_pos_of_pos hx.1 _, rpow_inv_lt_of_lt_pow hp hr hx.1 hx.2⟩).1
        rw [rpow_inv_pow_eq hp hx.1, ← hd_int, zpow_natCast] at hgx; exact hgx
      exact ⟨(hcomp_raw.congr_of_eventuallyEq hcongr_nhd).hasDerivWithinAt,
        by rwa [Real.norm_eq_abs]⟩
    refine ⟨δ₁, L, pow_pos hr p, by positivity, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (hderiv_on y hy).1) (fun y hy ↦ (hderiv_on y hy).2) (convex_Ioo 0 δ₁) hy₂ hy₁

/-! ### 3. Real-Closed Subfield of Convergent Puiseux Series and Root Extraction -/

/-- Subfield of `TauCeti.puiseuxField ℝ` consisting of convergent real Puiseux series at `0⁺`. -/
noncomputable def ConvPuiseuxSubfield : Subfield (puiseuxField ℝ) where
  carrier := {φ | ∃ g : ℝ → ℝ, ∃ hg : IsPuiseuxAtZero g, toRealPuiseuxOfConv g hg = φ}
  mul_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨_, hf.mul hg,
    toRealPuiseuxOfConv_mul hf hg (hf.mul hg)⟩
  one_mem' := ⟨fun _ ↦ 1, isPuiseuxAtZero_const 1, toRealPuiseuxOfConv_one _⟩
  add_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨_, hf.add hg,
    toRealPuiseuxOfConv_add hf hg (hf.add hg)⟩
  zero_mem' := ⟨0, isPuiseuxAtZero_zero, toRealPuiseuxOfConv_zero _⟩
  neg_mem' := by rintro _ ⟨f, hf, rfl⟩; exact ⟨_, hf.neg, toRealPuiseuxOfConv_neg hf hf.neg⟩
  inv_mem' := by rintro _ ⟨f, hf, rfl⟩; exact ⟨_, hf.inv, toRealPuiseuxOfConv_inv hf hf.inv⟩
@[simp] theorem mem_convPuiseuxSubfield_iff {φ : puiseuxField ℝ} :
    φ ∈ ConvPuiseuxSubfield ↔
      ∃ g : ℝ → ℝ, ∃ hg : IsPuiseuxAtZero g, toRealPuiseuxOfConv g hg = φ := Iff.rfl
private theorem analyticAt_real_sqrt {c : ℝ} (hc : 0 < c) : AnalyticAt ℝ Real.sqrt c := by
  have hpow : AnalyticAt ℝ (fun x : ℝ ↦ √c * (1 + (x - c) / c) ^ ((1 : ℝ) / 2)) c :=
    analyticAt_const.fun_mul
      ((Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1 : ℝ) / 2)).analyticAt.comp_of_eq
        ((analyticAt_id.sub analyticAt_const).fun_div analyticAt_const hc.ne') (by simp))
  refine hpow.congr (eventually_of_mem (Ioi_mem_nhds hc) fun x hx ↦ ?_); dsimp only
  rw [show 1 + (x - c) / c = x / c by field_simp [hc.ne']; ring, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, Real.div_rpow hx.le hc.le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc _).ne']
private theorem exists_puiseux_roots_monic {d : ℕ} (hd : 0 < d) {c : Fin d → ℝ → ℝ}
    (hc : ∀ i, IsPuiseuxAtZero (c i)) :
    ∃ (M : ℕ) (r : Fin M → ℝ → ℝ), (∀ j, IsPuiseuxAtZero (r j)) ∧
      ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ x : ℝ,
        ((monicOfCoeff (fun i ↦ c i y)).eval x = 0 ↔ ∃ j : Fin M, x = r j y) := by
  let c_ext : Fin (d + 1) → ℝ → ℝ := Fin.snoc c (fun _ ↦ 1)
  have hc_ext : ∀ i : Fin (d + 1), IsPuiseuxAtZero (c_ext i) := fun i ↦
    Fin.lastCases (by dsimp only [c_ext]; rw [Fin.snoc_last]; exact isPuiseuxAtZero_const 1)
      (fun j ↦ by dsimp only [c_ext]; rw [Fin.snoc_castSucc]; exact hc j) i
  have hlead_ext : ¬ c_ext (Fin.last d) =ᶠ[𝓝[>] 0] 0 := by
    dsimp only [c_ext]; rw [Fin.snoc_last]; exact fun h0 ↦ one_ne_zero h0.exists.choose_spec
  obtain ⟨M, r, hr, hroots⟩ := exists_finset_puiseux_roots d hd c_ext hc_ext hlead_ext
  refine ⟨M, r, hr, hroots.mono fun y hy x ↦ ?_⟩
  rw [eval_monicOfCoeff, ← hy x, Fin.sum_univ_castSucc]; simp [c_ext, add_comm]
private theorem toRealPuiseuxOfConv_monicEval {d : ℕ} {c : Fin d → ℝ → ℝ}
    (hc : ∀ i, IsPuiseuxAtZero (c i)) {g : ℝ → ℝ} (hg : IsPuiseuxAtZero g) :
    toRealPuiseuxOfConv (fun y ↦ g y ^ d + ∑ i : Fin d, c i y * g y ^ (i : ℕ))
      ((hg.pow d).add (IsPuiseuxAtZero.sum Finset.univ fun i _ ↦ (hc i).mul (hg.pow (i : ℕ)))) =
      (monicOfCoeff (fun i ↦ toRealPuiseuxOfConv (c i) (hc i))).eval
        (toRealPuiseuxOfConv g hg) := by
  rw [eval_monicOfCoeff, toRealPuiseuxOfConv_add (hg.pow d)
      (IsPuiseuxAtZero.sum Finset.univ fun i _ ↦ (hc i).mul (hg.pow (i : ℕ))) _,
    toRealPuiseuxOfConv_pow hg d _,
    toRealPuiseuxOfConv_sum Finset.univ (fun i ↦ (hc i).mul (hg.pow (i : ℕ))) _]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toRealPuiseuxOfConv_mul (hc i) (hg.pow (i : ℕ)) _, toRealPuiseuxOfConv_pow hg (i : ℕ) _]

/-- The subfield `ConvPuiseuxSubfield` of convergent real Puiseux series is real closed. -/
instance instIsRealClosedConvPuiseuxSubfield : IsRealClosed ConvPuiseuxSubfield := by
  refine IsRealClosed.of_linearOrderedField ?_ ?_
  · intro x hx; rcases eq_or_lt_of_le hx with rfl | hx_pos
    · exact ⟨0, by simp⟩
    · obtain ⟨g, hg, hxg⟩ := x.2
      have hg_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g t :=
        (pos_toRealPuiseuxOfConv_iff hg).mp (by rwa [hxg])
      rcases exists_normalized_of_isPuiseuxAtZero hg with h0 | ⟨p, hp, m, h, hh, hh0, hev⟩
      · exact let ⟨_, ht1, ht0⟩ := (hg_pos.and h0).exists; absurd ht0 (ne_of_gt ht1)
      · have hh0_pos : 0 < h 0 := (lead_pos_iff_eventually_pos hp hh hh0 hev).mpr hg_pos
        let r : ℝ → ℝ := fun y ↦ Real.sqrt (g y)
        have hsqrt_an : AnalyticAt ℝ (fun t : ℝ ↦ Real.sqrt (h (t ^ 2))) 0 :=
          (analyticAt_real_sqrt hh0_pos).comp_of_eq
            (hh.comp_of_eq (analyticAt_pow_zero 2) (by simp)) (by simp)
        have hr_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, r (t ^ (2 * p)) = t ^ m * Real.sqrt (h (t ^ 2)) := by
          filter_upwards [(tendsto_pow_nhdsGT two_pos).eventually hev, self_mem_nhdsWithin]
            with t ht_eq ht0
          have hpow2 : (t ^ 2) ^ m = (t ^ m) ^ 2 := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]; congr 1; omega
          dsimp only [r]; rw [pow_mul, ht_eq, hpow2, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (zpow_pos ht0 m).le]
        have hr_puis : IsPuiseuxAtZero r := ⟨2 * p, Nat.mul_pos two_pos hp, m, _, hsqrt_an, hr_ev⟩
        refine ⟨⟨toRealPuiseuxOfConv r hr_puis, ⟨r, hr_puis, rfl⟩⟩, Subtype.ext ?_⟩
        symm; change toRealPuiseuxOfConv r hr_puis * toRealPuiseuxOfConv r hr_puis = x.1
        rw [← toRealPuiseuxOfConv_mul hr_puis hr_puis (hr_puis.mul hr_puis),
          toRealPuiseuxOfConv_congr (hr_puis.mul hr_puis) hg
            (hg_pos.mono fun y hy ↦ by dsimp only [r]; rw [← sq, Real.sq_sqrt hy.le]), hxg]
  · intro f hf_odd; let d : ℕ := f.natDegree; have hd_pos : 0 < d := Odd.pos hf_odd
    have hf_ne : f ≠ 0 := fun h0 ↦ by subst h0; simp [d] at hd_pos
    let P : ConvPuiseuxSubfield[X] := f * Polynomial.C f.leadingCoeff⁻¹
    have hP_monic : P.Monic := Polynomial.monic_mul_leadingCoeff_inv hf_ne
    have hP_deg : P.natDegree = d := Polynomial.natDegree_mul_leadingCoeff_inv f hf_ne
    classical
    choose c hc hc_eq using fun i : Fin d ↦ (P.coeff (i : ℕ)).2
    obtain ⟨M, r, hr, hroots⟩ := exists_puiseux_roots_monic hd_pos hc
    let E : Fin M → ℝ → ℝ := fun j t ↦ r j t ^ d + ∑ i : Fin d, c i t * r j t ^ (i : ℕ)
    have hE : ∀ j : Fin M, IsPuiseuxAtZero (E j) := fun j ↦ ((hr j).pow d).add
      (IsPuiseuxAtZero.sum Finset.univ fun i _ ↦ (hc i).mul ((hr j).pow (i : ℕ)))
    have hex_j : ∃ j₀ : Fin M, E j₀ =ᶠ[𝓝[>] 0] 0 := by
      by_contra hnone; push Not at hnone
      have hE_ne : ∀ j : Fin M, ∀ᶠ t : ℝ in 𝓝[>] 0, E j t ≠ 0 := fun j ↦ by
        rcases (hE j).eventually_sign_const with h0 | hpos | hneg
        · exact absurd h0 (hnone j)
        · exact hpos.mono fun _ ht ↦ ht.ne'
        · exact hneg.mono fun _ ht ↦ ht.ne
      obtain ⟨t, ht_iff, ht_ne⟩ := (hroots.and (eventually_all.mpr hE_ne)).exists
      have hQ_odd : Odd (monicOfCoeff (fun i : Fin d ↦ c i t)).natDegree := by
        rwa [natDegree_monicOfCoeff]
      obtain ⟨u, hu⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hQ_odd
      obtain ⟨j, rfl⟩ := (ht_iff u).mp hu
      rw [Polynomial.IsRoot.def, eval_monicOfCoeff] at hu; exact ht_ne j hu
    obtain ⟨j₀, hj₀⟩ := hex_j
    let x₀ : ConvPuiseuxSubfield := ⟨toRealPuiseuxOfConv (r j₀) (hr j₀), ⟨r j₀, hr j₀, rfl⟩⟩
    have hP_root : P.IsRoot x₀ := by
      rw [Polynomial.IsRoot.def]; apply Subtype.ext
      rw [ZeroMemClass.coe_zero, ← Subfield.subtype_apply, ← Polynomial.eval_map_apply,
        ← monicOfCoeff_coeff hP_monic hP_deg, map_monicOfCoeff]
      simp_rw [Subfield.subtype_apply, ← hc_eq]; rw [← toRealPuiseuxOfConv_monicEval hc (hr j₀)]
      exact (toRealPuiseuxOfConv_eq_zero_iff (hE j₀)).mpr hj₀
    have hf_eq : f = P * Polynomial.C f.leadingCoeff := by
      dsimp only [P]; rw [mul_assoc, ← Polynomial.C_mul,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf_ne), map_one, mul_one]
    exact ⟨x₀, by rw [Polynomial.IsRoot.def, hf_eq, Polynomial.eval_mul, hP_root, zero_mul]⟩

private theorem eq_toPuiseuxOfConv_of_analyticAt {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    {C : PuiseuxSeries}
    (hnat : ∀ j : ℕ, puiseuxCoeff C (j : ℚ) = ((iteratedDeriv j f 0 / j.factorial : ℝ) : ℂ))
    (hsupp : ∀ q : ℚ, (∀ j : ℕ, q ≠ (j : ℚ)) → puiseuxCoeff C q = 0) :
    C = toPuiseuxOfConv f (isPuiseuxAtZero_of_analyticAt hf) := by
  rw [toPuiseuxOfConv_def, toRealPuiseuxOfConv_eq_raw (isPuiseuxAtZero_of_analyticAt hf) 1
    (m := 0) hf (Eventually.of_forall fun _ ↦ by simp)]
  ext q; by_cases hq : ∃ j : ℕ, q = (j : ℚ)
  · obtain ⟨j, rfl⟩ := hq; rw [hnat j, puiseuxCoeff_realToComplexPuiseux]
    simpa using congrArg (algebraMap ℝ ℂ) (coeff_rawRealPuiseux_add_nat 1 0 f j).symm
  · push Not at hq; rw [hsupp q hq]; symm
    rw [puiseuxCoeff_realToComplexPuiseux, Complex.ofReal_eq_zero]
    rcases lt_or_ge q 0 with hq0 | hq0
    · exact coeff_rawRealPuiseux_eq_zero_of_lt 1 0 f (by simpa using hq0)
    · have hdvd : ¬ q.den ∣ (1 : ℕ) := fun hd ↦ hq q.num.toNat (by
        conv_lhs => rw [← Rat.num_div_den q]
        rw [Nat.dvd_one.mp hd, Nat.cast_one, div_one]
        exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)).symm)
      rw [rawRealPuiseux, puiseuxField.coe_levelEmbedding]
      exact LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd 1 _ hdvd

/-- **Master Real-Closed Convergent Root Bridge**:
For any monic polynomial `x^m + ∑_{i < m} c_i(y) x^i` (`1 ≤ m`) with coefficients `c_i`
real-analytic at `0`, if `W : PuiseuxSeries[X]` is the corresponding formal monic polynomial and
`R` is the `Finset` of formal real roots of `W` (`puiseuxOrder ≥ 1`), then all elements of `R`
come from convergent Lipschitz real Puiseux root branches `β_eval β` on `Set.Ioo 0 δ₀` that are
pairwise distinct on `(0, δ₀)`, satisfy `HasPuiseuxOrderAsymptotic`, and exhaust all real roots of
`x^m + ∑_{i < m} c_i(y) x^i = 0` for `y ∈ (0, δ₀)`. -/
theorem exists_convergent_real_roots_monicOfCoeff {m : ℕ} (hm : 1 ≤ m) {c : Fin m → ℝ → ℝ}
    (hc : ∀ i, AnalyticAt ℝ (c i) 0) {C_ser : Fin m → PuiseuxSeries}
    (hC_coeff : ∀ (i : Fin m) (j : ℕ),
      puiseuxCoeff (C_ser i) (j : ℚ) = ((iteratedDeriv j (c i) 0 / j.factorial : ℝ) : ℂ))
    (hC_supp : ∀ (i : Fin m) (q : ℚ), (∀ j : ℕ, q ≠ (j : ℚ)) → puiseuxCoeff (C_ser i) q = 0)
    {W : PuiseuxSeries[X]} (hW : W = monicOfCoeff C_ser) {R : Finset PuiseuxSeries}
    (hR : ∀ β, β ∈ R ↔ IsRealPuiseux β ∧ W.eval β = 0)
    (hR_ord : ∀ β ∈ R, (1 : WithTop ℚ) ≤ puiseuxOrder β) :
    ∃ (β_eval : PuiseuxSeries → ℝ → ℝ) (δ₀ L : ℝ), 0 < δ₀ ∧ 0 ≤ L ∧
      (∀ β ∈ R, ∃ hg : IsPuiseuxAtZero (β_eval β), toPuiseuxOfConv (β_eval β) hg = β) ∧
      (∀ (g : ℝ → ℝ) (hg : IsPuiseuxAtZero g) (β : PuiseuxSeries), β ∈ R →
        HasPuiseuxOrderAsymptotic (toPuiseuxOfConv g hg - β) (fun y ↦ g y - β_eval β y)) ∧
      (∀ β ∈ R, ∀ y₁ ∈ Ioo 0 δ₀, ∀ y₂ ∈ Ioo 0 δ₀, |β_eval β y₁ - β_eval β y₂| ≤ L * |y₁ - y₂|) ∧
      (∀ β₁ ∈ R, ∀ β₂ ∈ R, β₁ ≠ β₂ → ∀ y ∈ Ioo 0 δ₀, β_eval β₁ y ≠ β_eval β₂ y) ∧
      (∀ x y : ℝ, 0 < y → y < δ₀ →
        ((monicOfCoeff (fun i ↦ c i y)).eval x = 0 ↔ ∃ β ∈ R, x = β_eval β y)) := by
  classical
  have hc_puis : ∀ i, IsPuiseuxAtZero (c i) := fun i ↦ isPuiseuxAtZero_of_analyticAt (hc i)
  have hC_eq : ∀ i, C_ser i = toPuiseuxOfConv (c i) (hc_puis i) := fun i ↦
    eq_toPuiseuxOfConv_of_analyticAt (hc i) (hC_coeff i) (hC_supp i)
  let P_conv : ConvPuiseuxSubfield[X] := monicOfCoeff
    fun i ↦ ⟨toRealPuiseuxOfConv (c i) (hc_puis i), ⟨c i, hc_puis i, rfl⟩⟩
  have hP_ne : P_conv ≠ 0 := (monic_monicOfCoeff _).ne_zero
  have hP_map_W : (P_conv.map ConvPuiseuxSubfield.subtype).map realToComplexPuiseux = W := by
    rw [hW, map_monicOfCoeff, map_monicOfCoeff]
    exact congrArg monicOfCoeff (funext fun i ↦ (hC_eq i).symm)
  have hβ_conv : ∀ β ∈ R, ∃ g : ℝ → ℝ, ∃ hg : IsPuiseuxAtZero g, toPuiseuxOfConv g hg = β := by
    intro β hβ; obtain ⟨hβ_real, hβ_root⟩ := (hR β).mp hβ
    obtain ⟨φ, rfl⟩ := range_realToComplexPuiseux.ge hβ_real
    have hφ_root : (P_conv.map ConvPuiseuxSubfield.subtype).IsRoot φ :=
      realToComplexPuiseux_injective
        (by rw [map_zero, ← Polynomial.eval_map_apply, hP_map_W]; exact hβ_root)
    obtain ⟨⟨_, ⟨g, hg, rfl⟩⟩, hsub_eq⟩ :=
      Polynomial.mem_range_of_isRoot_map_of_isRealClosed hP_ne hφ_root
    exact ⟨g, hg, congrArg realToComplexPuiseux hsub_eq⟩
  let β_eval : PuiseuxSeries → ℝ → ℝ := fun β ↦ if h : β ∈ R then (hβ_conv β h).choose else 0
  have hβ_spec : ∀ β (hβ : β ∈ R),
      ∃ hg : IsPuiseuxAtZero (β_eval β), toPuiseuxOfConv (β_eval β) hg = β := by
    intro β hβ; dsimp only [β_eval]; split_ifs; exact (hβ_conv β hβ).choose_spec
  have hβ_asymp : ∀ (g : ℝ → ℝ) (hg : IsPuiseuxAtZero g) (β : PuiseuxSeries), β ∈ R →
      HasPuiseuxOrderAsymptotic (toPuiseuxOfConv g hg - β) (fun y ↦ g y - β_eval β y) := by
    intro g hg β hβ; obtain ⟨hβp, hβeq⟩ := hβ_spec β hβ
    rw [show toPuiseuxOfConv g hg - β =
      toPuiseuxOfConv (fun y ↦ g y - β_eval β y) (hg.sub hβp) by
      rw [toPuiseuxOfConv_sub hg hβp (hg.sub hβp), hβeq]]
    exact hasPuiseuxOrderAsymptotic_toPuiseuxOfConv _ (hg.sub hβp)
  have hβ_lip_each : ∀ β : R, ∃ δ₁ L₁ : ℝ, 0 < δ₁ ∧ 0 ≤ L₁ ∧
      ∀ y₁ ∈ Ioo 0 δ₁, ∀ y₂ ∈ Ioo 0 δ₁, |β_eval β.1 y₁ - β_eval β.1 y₂| ≤ L₁ * |y₁ - y₂| := by
    rintro ⟨β, hβ⟩; obtain ⟨hβp, hβeq⟩ := hβ_spec β hβ
    exact exists_lipschitz_of_one_le_puiseuxOrder_toPuiseuxOfConv hβp (hβeq.symm ▸ hR_ord β hβ)
  choose δ_lip L_lip hδ_lip _ hlip_b using hβ_lip_each
  let L_all : ℝ := R.attach.fold max 0 L_lip
  have hL_all_nonneg : 0 ≤ L_all := (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
  let δ_L : ℝ := if h : R.Nonempty then R.attach.inf' h.attach δ_lip else 1
  have hδ_L : 0 < δ_L := by
    dsimp only [δ_L]; split_ifs with h
    · exact (Finset.lt_inf'_iff h.attach).mpr fun x _ ↦ hδ_lip x
    · exact one_pos
  have hlip_all : ∀ β ∈ R, ∀ y₁ ∈ Ioo 0 δ_L, ∀ y₂ ∈ Ioo 0 δ_L,
      |β_eval β y₁ - β_eval β y₂| ≤ L_all * |y₁ - y₂| := by
    intro β hβ y₁ hy₁ y₂ hy₂; let x : R := ⟨β, hβ⟩
    have hx_le : δ_L ≤ δ_lip x := by
      dsimp only [δ_L]; split_ifs with h
      · exact Finset.inf'_le δ_lip (Finset.mem_attach _ x)
      · exact absurd ⟨β, hβ⟩ h
    have hL_le : L_lip x ≤ L_all :=
      (Finset.le_fold_max (L_lip x)).mpr (Or.inr ⟨x, Finset.mem_attach _ x, le_rfl⟩)
    exact (hlip_b x y₁ ⟨hy₁.1, hy₁.2.trans_le hx_le⟩ y₂ ⟨hy₂.1, hy₂.2.trans_le hx_le⟩).trans
      (mul_le_mul_of_nonneg_right hL_le (abs_nonneg _))
  have hsep_ev : ∀ᶠ y : ℝ in 𝓝[>] 0,
      ∀ β₁ ∈ R, ∀ β₂ ∈ R, β₁ ≠ β₂ → β_eval β₁ y ≠ β_eval β₂ y := by
    rw [Finset.eventually_all]; intro β₁ hβ₁; rw [Finset.eventually_all]; intro β₂ hβ₂
    by_cases hne : β₁ = β₂
    · exact Eventually.of_forall fun _ h ↦ absurd hne h
    · obtain ⟨hp₁, heq₁⟩ := hβ_spec β₁ hβ₁; obtain ⟨hp₂, heq₂⟩ := hβ_spec β₂ hβ₂
      have hnot0 : ¬ (fun y ↦ β_eval β₁ y - β_eval β₂ y) =ᶠ[𝓝[>] 0] 0 := by
        rw [← toPuiseuxOfConv_eq_zero_iff (hp₁.sub hp₂), toPuiseuxOfConv_sub hp₁ hp₂,
          heq₁, heq₂, sub_eq_zero]; exact hne
      rcases (hp₁.sub hp₂).eventually_sign_const with h0 | hpos | hneg
      · exact absurd h0 hnot0
      · exact hpos.mono fun _ hy _ heq ↦ hy.ne' (sub_eq_zero.mpr heq)
      · exact hneg.mono fun _ hy _ heq ↦ hy.ne (sub_eq_zero.mpr heq)
  obtain ⟨M, r, hr, hroots_ext⟩ := exists_puiseux_roots_monic hm hc_puis
  have hpoly_eval_eq : ∀ (g : ℝ → ℝ) (hg : IsPuiseuxAtZero g),
      toPuiseuxOfConv (fun y ↦ g y ^ m + ∑ i : Fin m, c i y * g y ^ (i : ℕ))
        ((hg.pow m).add (IsPuiseuxAtZero.sum Finset.univ fun i _ ↦
          (hc_puis i).mul (hg.pow (i : ℕ)))) = W.eval (toPuiseuxOfConv g hg) := fun g hg ↦ by
    rw [toPuiseuxOfConv_def, toRealPuiseuxOfConv_monicEval hc_puis hg,
      ← Polynomial.eval_map_apply, map_monicOfCoeff, hW]
    simp_rw [← toPuiseuxOfConv_def, ← hC_eq]
  have hβ_is_root_ev : ∀ᶠ y : ℝ in 𝓝[>] 0,
      ∀ β ∈ R, (monicOfCoeff (fun i ↦ c i y)).eval (β_eval β y) = 0 := by
    rw [Finset.eventually_all]; intro β hβ; obtain ⟨hβp, hβeq⟩ := hβ_spec β hβ
    have h0_sum : (fun y ↦ β_eval β y ^ m + ∑ i : Fin m, c i y * β_eval β y ^ (i : ℕ)) =ᶠ[𝓝[>] 0]
        0 := by
      rw [← toPuiseuxOfConv_eq_zero_iff ((hβp.pow m).add (IsPuiseuxAtZero.sum Finset.univ
        fun i _ ↦ (hc_puis i).mul (hβp.pow (i : ℕ)))), hpoly_eval_eq (β_eval β) hβp, hβeq]
      exact ((hR β).mp hβ).2
    exact h0_sum.mono fun y hy ↦ by rwa [eval_monicOfCoeff]
  have hr_dichot : ∀ j : Fin M, ∀ᶠ y : ℝ in 𝓝[>] 0,
      (monicOfCoeff (fun i ↦ c i y)).eval (r j y) = 0 → ∃ β ∈ R, r j y = β_eval β y := fun j ↦ by
    let Ej : ℝ → ℝ := fun y ↦ r j y ^ m + ∑ i : Fin m, c i y * r j y ^ (i : ℕ)
    have hEj : IsPuiseuxAtZero Ej := ((hr j).pow m).add
      (IsPuiseuxAtZero.sum Finset.univ fun i _ ↦ (hc_puis i).mul ((hr j).pow (i : ℕ)))
    rcases hEj.eventually_sign_const with h0 | hpos | hneg
    · let βj : PuiseuxSeries := toPuiseuxOfConv (r j) (hr j)
      have hβj_mem : βj ∈ R := (hR βj).mpr ⟨isRealPuiseux_toPuiseuxOfConv _ _,
        hpoly_eval_eq (r j) (hr j) ▸ (toPuiseuxOfConv_eq_zero_iff hEj).mpr h0⟩
      obtain ⟨hβjp, hβjeq⟩ := hβ_spec βj hβj_mem
      exact ((toPuiseuxOfConv_eq_iff (hr j) hβjp).mp hβjeq.symm).mono
        fun _ hy _ ↦ ⟨βj, hβj_mem, hy⟩
    · exact hpos.mono fun y hy hzero ↦ absurd ((eval_monicOfCoeff ..).symm.trans hzero) hy.ne'
    · exact hneg.mono fun y hy hzero ↦ absurd ((eval_monicOfCoeff ..).symm.trans hzero) hy.ne
  obtain ⟨δ_ev, hδ_ev, hball_ev⟩ := exists_Ioo_of_eventually_nhdsGT
    (hsep_ev.and (hroots_ext.and (hβ_is_root_ev.and (eventually_all.mpr hr_dichot))))
  refine ⟨β_eval, min δ_L δ_ev, L_all, lt_min hδ_L hδ_ev, hL_all_nonneg,
    fun β hβ ↦ hβ_spec β hβ, hβ_asymp,
    fun β hβ y₁ hy₁ y₂ hy₂ ↦ hlip_all β hβ y₁ ⟨hy₁.1, hy₁.2.trans_le (min_le_left _ _)⟩
      y₂ ⟨hy₂.1, hy₂.2.trans_le (min_le_left _ _)⟩,
    fun β₁ hβ₁ β₂ hβ₂ hne y hy ↦
      (hball_ev y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩).1 β₁ hβ₁ β₂ hβ₂ hne,
    fun x y hy_pos hy_lt ↦ ?_⟩
  obtain ⟨_, hrt_y, hβ_rt_y, hr_dic_y⟩ := hball_ev y ⟨hy_pos, hy_lt.trans_le (min_le_right _ _)⟩
  exact ⟨fun hx0 ↦ let ⟨j, hj⟩ := (hrt_y x).mp hx0; hj ▸ hr_dic_y j (hj ▸ hx0),
    fun ⟨β, hβ, hxeq⟩ ↦ hxeq ▸ hβ_rt_y β hβ⟩

end Papers.arxiv_2603_15532
