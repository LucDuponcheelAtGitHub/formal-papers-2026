module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Ana Foulquié-Moreno,
   Manuel Mañas, "Spectral theory for Markov chains with transition matrix admitting a
   stochastic bidiagonal factorization", arXiv:2601.10890, https://arxiv.org/abs/2601.10890.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Order.ProjIcc

/-!
# Weak-* Compactness and Spectral Integral Limits on `[0, 1]`

Measure-theoretic and functional-analytic compactness and integral limit lemmas for positive
finite Borel measures supported on `[0, 1]`, supporting the Favard spectral representation and
Markov-chain recurrence / positive-recurrence criteria in
*Spectral theory for Markov chains with transition matrix admitting a stochastic bidiagonal
factorization* (`arXiv:2601.10890`). All declarations are proved under standard Lean axioms.

## Main declarations

* `exists_weakStar_limit_measure_matrix`: sequential weak-* compactness for a uniformly bounded
  sequence of finite families of positive Borel measures supported on `[0, 1]`.
* `tendsto_integral_polynomial_of_tendsto_continuous`: polynomial integral convergence from
  weak-* convergence against continuous functions.
* `integral_eq_setIntegral_Icc`, `lintegral_eq_setLIntegral_Icc`: identification of full and
  `[0, 1]`-restricted integrals for measures supported on `[0, 1]`.
* `summable_integral_mul_pow_mul_pow`, `tsum_integral_mul_pow_eq_integral_inv_one_sub`:
  generating-function power-series representation `∑' k, (∫ g x * x ^ k) * s ^ k = ∫ g / (1 - s x)`.
* `invOneSubENN`, `tendsto_integral_inv_one_sub_atTop_iff_lintegral_eq_top`,
  `lintegral_invOneSubENN_eq_top_of_measure_singleton_one_pos`: monotone-convergence criterion for
  divergence of `∫ (1 - s x)⁻¹ dψ` as `s → 1⁻`.
* `tendsto_integral_mul_pow_eq_mass_at_one`, `tendsto_integral_pow_eq_mass_at_one`,
  `tendsto_integral_pow_two_mul_eq_mass_at_one`: dominated-convergence mass-at-`1` limits.
-/

open Filter MeasureTheory Topology
open scoped ENNReal Polynomial CompactlySupported

namespace Papers.arxiv_2601_10890

public section

/-! ### Support restriction helpers on `[0, 1]` -/

/-- A measure assigning zero mass to `[0, 1]ᶜ` coincides with its restriction to `[0, 1]`. -/
private lemma measure_restrict_Icc_eq_self {ψ : Measure ℝ} (hsupp : ψ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ψ.restrict (Set.Icc (0 : ℝ) 1) = ψ :=
  Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hsupp)

/-- For a measure supported on `[0, 1]`, the Bochner integral over `ℝ` equals the set integral
over `[0, 1]`. -/
theorem integral_eq_setIntegral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : Measure ℝ} (hsupp : ψ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (f : ℝ → E) :
    ∫ x, f x ∂ψ = ∫ x in Set.Icc (0 : ℝ) 1, f x ∂ψ := by
  rw [measure_restrict_Icc_eq_self hsupp]

/-- For a measure supported on `[0, 1]`, the Lebesgue integral over `ℝ` equals the set Lebesgue
integral over `[0, 1]`. -/
theorem lintegral_eq_setLIntegral_Icc {ψ : Measure ℝ} (hsupp : ψ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂ψ = ∫⁻ x in Set.Icc (0 : ℝ) 1, f x ∂ψ := by
  rw [measure_restrict_Icc_eq_self hsupp]

/-! ### Sequential weak-* compactness for finite families of positive measures on `[0, 1]` -/

/-- Extend a continuous function on `[0, 1]` to a globally continuous bounded function on `ℝ`
via projection onto `[0, 1]`. -/
private noncomputable def extIcc (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ → ℝ :=
  fun x ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one x)

private lemma continuous_extIcc (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : Continuous (extIcc f) :=
  f.continuous.comp continuous_projIcc

private lemma extIcc_of_mem (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extIcc f x = f ⟨x, hx⟩ := by
  simp [extIcc, Set.projIcc_of_mem zero_le_one hx]

private lemma norm_extIcc_le (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : ℝ) :
    ‖extIcc f x‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm _

private lemma integrable_extIcc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : Integrable (extIcc f) μ :=
  (integrable_const ‖f‖).mono' (continuous_extIcc f).aestronglyMeasurable
    (ae_of_all μ fun x ↦ norm_extIcc_le f x)

private lemma abs_integral_extIcc_sub_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {M : ℝ} (hbound : (μ Set.univ).toReal ≤ M) (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    |∫ x, extIcc f x ∂μ - ∫ x, extIcc g x ∂μ| ≤ ‖f - g‖ * M := by
  have hsub : ∫ x, extIcc f x ∂μ - ∫ x, extIcc g x ∂μ = ∫ x, extIcc (f - g) x ∂μ := by
    rw [← integral_sub (integrable_extIcc f) (integrable_extIcc g)]
    rfl
  rw [hsub, ← Real.norm_eq_abs]
  calc
    ‖∫ x, extIcc (f - g) x ∂μ‖ ≤ ∫ x, ‖extIcc (f - g) x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, ‖f - g‖ ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all μ fun _ ↦ norm_nonneg _)
        (integrable_const _) (ae_of_all μ fun x ↦ norm_extIcc_le (f - g) x)
    _ = (μ Set.univ).toReal * ‖f - g‖ := by simp [Measure.real]
    _ = ‖f - g‖ * (μ Set.univ).toReal := mul_comm _ _
    _ ≤ ‖f - g‖ * M := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)

private lemma integral_pow_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {M : ℝ}
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hbound : (μ Set.univ).toReal ≤ M) (k : ℕ) :
    ∫ x, x ^ k ∂μ ∈ Set.Icc (0 : ℝ) M := by
  have hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.mpr hsupp
  have hint : Integrable (fun x : ℝ ↦ x ^ k) μ := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_pow k).aestronglyMeasurable ?_
    filter_upwards [hmem] with x hx
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
    exact pow_le_one₀ hx.1 hx.2
  refine ⟨?_, ?_⟩
  · refine integral_nonneg_of_ae ?_
    filter_upwards [hmem] with x hx
    exact pow_nonneg hx.1 k
  · calc
      ∫ x, x ^ k ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ := by
        refine integral_mono_ae hint (integrable_const 1) ?_
        filter_upwards [hmem] with x hx
        exact pow_le_one₀ hx.1 hx.2
      _ = (μ Set.univ).toReal := by simp [Measure.real]
      _ ≤ M := hbound

private lemma integral_sum_range_eq {μ : Measure ℝ} {f : ℕ → ℝ → ℝ}
    (hint : ∀ k, Integrable (f k) μ) (n : ℕ) :
    ∫ x, (∑ k ∈ Finset.range n, f k x) ∂μ = ∑ k ∈ Finset.range n, ∫ x, f k x ∂μ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsum_int : Integrable (fun x ↦ ∑ k ∈ Finset.range m, f k x) μ := by
      clear ih
      induction m with
      | zero => simp
      | succ j ihj =>
        have hfun : (fun x ↦ ∑ k ∈ Finset.range (j + 1), f k x) =
            (fun x ↦ ∑ k ∈ Finset.range j, f k x) + f j := by
          ext x
          exact Finset.sum_range_succ (fun k ↦ f k x) j
        rw [hfun]
        exact ihj.add (hint j)
    simp only [Finset.sum_range_succ]
    rw [integral_add hsum_int (hint m), ih]

private lemma tendsto_sum_range {f : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hlim : ∀ k, Tendsto (fun r ↦ f k r) atTop (𝓝 (c k))) (n : ℕ) :
    Tendsto (fun r ↦ ∑ k ∈ Finset.range n, f k r) atTop
      (𝓝 (∑ k ∈ Finset.range n, c k)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simpa [Finset.sum_range_succ] using ih.add (hlim m)

private lemma integral_eval_eq_sum {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (P : ℝ[X]) :
    ∫ x, P.eval x ∂μ = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ∫ x, x ^ k ∂μ := by
  have hmem : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.mpr hsupp
  have hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ P.coeff k * x ^ k) μ := fun k ↦ by
    refine (integrable_const |P.coeff k|).mono'
      (continuous_const.mul (continuous_pow k)).aestronglyMeasurable ?_
    filter_upwards [hmem] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
  have heval : (fun x : ℝ ↦ P.eval x) =
      fun x ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * x ^ k := by
    ext x
    exact P.eval_eq_sum_range x
  rw [heval, integral_sum_range_eq hpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact integral_const_mul _ _

private lemma tendsto_integral_poly_of_moments {μ : ℕ → Measure ℝ} {c : ℕ → ℝ}
    (hfin : ∀ r, IsFiniteMeasure (μ r))
    (hsupp : ∀ r, μ r (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ k, Tendsto (fun r ↦ ∫ x, x ^ k ∂(μ r)) atTop (𝓝 (c k)))
    (P : ℝ[X]) :
    Tendsto (fun r ↦ ∫ x, P.eval x ∂(μ r)) atTop
      (𝓝 (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * c k)) := by
  have heq : (fun r ↦ ∫ x, P.eval x ∂(μ r)) =
      fun r ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ∫ x, x ^ k ∂(μ r) := by
    ext r
    have := hfin r
    exact integral_eval_eq_sum (hsupp r) P
  rw [heq]
  exact tendsto_sum_range (fun k ↦ (hmom k).const_mul (P.coeff k)) (P.natDegree + 1)

private lemma cauchySeq_integral_extIcc {μ : ℕ → Measure ℝ} {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hfin : ∀ r, IsFiniteMeasure (μ r))
    (hsupp : ∀ r, μ r (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hbound : ∀ r, (μ r Set.univ).toReal ≤ M)
    (hmom : ∀ k, Tendsto (fun r ↦ ∫ x, x ^ k ∂(μ r)) atTop (𝓝 (c k)))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    CauchySeq (fun r ↦ ∫ x, extIcc f x ∂(μ r)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hM1 : 0 < M + 1 := by linarith
  have hδ : 0 < ε / (3 * (M + 1)) := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 f (ε / (3 * (M + 1))) hδ
  have hP_cauchy : CauchySeq (fun r ↦ ∫ x, P.eval x ∂(μ r)) :=
    (tendsto_integral_poly_of_moments hfin hsupp hmom P).cauchySeq
  rw [Metric.cauchySeq_iff] at hP_cauchy
  obtain ⟨N, hN⟩ := hP_cauchy (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  set g : C(Set.Icc (0 : ℝ) 1, ℝ) := P.toContinuousMapOn (Set.Icc (0 : ℝ) 1)
  have hPg : ∀ r, ∫ x, extIcc g x ∂(μ r) = ∫ x, P.eval x ∂(μ r) := fun r ↦ by
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.mpr (hsupp r)] with x hx
    rw [extIcc_of_mem g hx]
    rfl
  have hfg : ‖f - g‖ ≤ ε / (3 * (M + 1)) := by
    rw [norm_sub_rev]
    exact le_of_lt hP
  have hterm : ∀ r, |∫ x, extIcc f x ∂(μ r) - ∫ x, P.eval x ∂(μ r)| ≤ ε / 3 := fun r ↦ by
    have := hfin r
    rw [← hPg r]
    calc
      |∫ x, extIcc f x ∂(μ r) - ∫ x, extIcc g x ∂(μ r)| ≤ ‖f - g‖ * M :=
        abs_integral_extIcc_sub_le (hbound r) f g
      _ ≤ (ε / (3 * (M + 1))) * M := mul_le_mul_of_nonneg_right hfg hM
      _ ≤ (ε / (3 * (M + 1))) * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ)
      _ = ε / 3 := by field_simp
  rw [Real.dist_eq]
  have hmn : |∫ x, P.eval x ∂(μ m) - ∫ x, P.eval x ∂(μ n)| < ε / 3 := by
    simpa [Real.dist_eq] using hN m hm n hn
  set a := ∫ x, extIcc f x ∂(μ m) - ∫ x, P.eval x ∂(μ m)
  set b := ∫ x, P.eval x ∂(μ m) - ∫ x, P.eval x ∂(μ n)
  set d := ∫ x, P.eval x ∂(μ n) - ∫ x, extIcc f x ∂(μ n)
  have habd : ∫ x, extIcc f x ∂(μ m) - ∫ x, extIcc f x ∂(μ n) = a + (b + d) := by
    simp only [a, b, d]
    ring
  have htri : |a + (b + d)| ≤ |a| + |b| + |d| := by
    have h1 := abs_add_le a (b + d)
    have h2 := abs_add_le b d
    linarith
  have hd : |d| ≤ ε / 3 := by
    rw [show d = -(∫ x, extIcc f x ∂(μ n) - ∫ x, P.eval x ∂(μ n)) by simp only [d]; ring, abs_neg]
    exact hterm n
  rw [habd]
  linarith [hterm m]

/-- From a sequence of uniformly bounded finite measures on `[0, 1]` whose monomial moments
converge, extract a finite Borel measure on `[0, 1]` realizing the weak-* limit. -/
private lemma exists_limit_measure_of_moments {μ : ℕ → Measure ℝ} {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hfin : ∀ r, IsFiniteMeasure (μ r))
    (hsupp : ∀ r, μ r (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hbound : ∀ r, (μ r Set.univ).toReal ≤ M)
    (hmom : ∀ k, Tendsto (fun r ↦ ∫ x, x ^ k ∂(μ r)) atTop (𝓝 (c k))) :
    ∃ ψ : Measure ℝ, IsFiniteMeasure ψ ∧ ψ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (ψ Set.univ).toReal ≤ M ∧
      ∀ f : ℝ → ℝ, Continuous f →
        Tendsto (fun r ↦ ∫ x, f x ∂(μ r)) atTop (𝓝 (∫ x, f x ∂ψ)) := by
  classical
  have hconv : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ),
      ∃ L : ℝ, Tendsto (fun r ↦ ∫ x, extIcc f x ∂(μ r)) atTop (𝓝 L) := fun f ↦
    cauchySeq_tendsto_of_complete (cauchySeq_integral_extIcc hM hfin hsupp hbound hmom f)
  choose L hL using hconv
  let Λ : CompactlySupportedContinuousMap (Set.Icc (0 : ℝ) 1) ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ L f.toContinuousMap
      map_add' := fun f g ↦ by
        have h1 : Tendsto (fun r ↦ ∫ x, extIcc (f + g).toContinuousMap x ∂(μ r)) atTop
            (𝓝 (L (f + g).toContinuousMap)) := hL _
        have h2 : Tendsto (fun r ↦ ∫ x, extIcc f.toContinuousMap x ∂(μ r) +
            ∫ x, extIcc g.toContinuousMap x ∂(μ r)) atTop
            (𝓝 (L f.toContinuousMap + L g.toContinuousMap)) := (hL _).add (hL _)
        have heq : (fun r ↦ ∫ x, extIcc (f + g).toContinuousMap x ∂(μ r)) =
            fun r ↦ ∫ x, extIcc f.toContinuousMap x ∂(μ r) +
              ∫ x, extIcc g.toContinuousMap x ∂(μ r) := by
          ext r
          have := hfin r
          exact integral_add (integrable_extIcc _) (integrable_extIcc _)
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      map_smul' := fun a f ↦ by
        have h1 : Tendsto (fun r ↦ ∫ x, extIcc (a • f).toContinuousMap x ∂(μ r)) atTop
            (𝓝 (L (a • f).toContinuousMap)) := hL _
        have h2 : Tendsto (fun r ↦ a * ∫ x, extIcc f.toContinuousMap x ∂(μ r)) atTop
            (𝓝 (a * L f.toContinuousMap)) := (hL _).const_mul a
        have heq : (fun r ↦ ∫ x, extIcc (a • f).toContinuousMap x ∂(μ r)) =
            fun r ↦ a * ∫ x, extIcc f.toContinuousMap x ∂(μ r) := by
          ext r
          exact integral_const_mul a _
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      monotone' := fun f g hfg ↦ by
        have hle : ∀ r, ∫ x, extIcc f.toContinuousMap x ∂(μ r) ≤
            ∫ x, extIcc g.toContinuousMap x ∂(μ r) := fun r ↦ by
          have := hfin r
          exact integral_mono (integrable_extIcc _) (integrable_extIcc _)
            (fun x ↦ hfg (Set.projIcc (0 : ℝ) 1 zero_le_one x))
        exact le_of_tendsto_of_tendsto (hL _) (hL _) (Eventually.of_forall hle) }
  let ν : Measure (Set.Icc (0 : ℝ) 1) := RealRMK.rieszMeasure Λ
  let ψ : Measure ℝ := ν.map Subtype.val
  have hν_fin : IsFiniteMeasure ν := inferInstance
  have hψ_fin : IsFiniteMeasure ψ := Measure.isFiniteMeasure_map ν Subtype.val
  have hψ_supp : ψ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe isClosed_Icc.measurableSet.compl]
    have hempty : (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext x
      simp
    rw [hempty, measure_empty]
  have hψ_cont : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun r ↦ ∫ x, f x ∂(μ r)) atTop (𝓝 (∫ x, f x ∂ψ)) := by
    intro f hf
    let fK : CompactlySupportedContinuousMap (Set.Icc (0 : ℝ) 1) ℝ :=
      ⟨⟨fun x ↦ f x.1, hf.comp continuous_subtype_val⟩, HasCompactSupport.of_compactSpace _⟩
    have hψ_int : ∫ x, f x ∂ψ = L fK.toContinuousMap := by
      rw [integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
      exact RealRMK.integral_rieszMeasure Λ fK
    have hμ_int : ∀ r, ∫ x, f x ∂(μ r) = ∫ x, extIcc fK.toContinuousMap x ∂(μ r) := fun r ↦ by
      refine integral_congr_ae ?_
      filter_upwards [mem_ae_iff.mpr (hsupp r)] with x hx
      rw [extIcc_of_mem fK.toContinuousMap hx]
      rfl
    simpa only [hψ_int, hμ_int] using hL fK.toContinuousMap
  have hψ_bound : (ψ Set.univ).toReal ≤ M := by
    have h1 := hψ_cont (fun _ ↦ (1 : ℝ)) continuous_const
    have h1' : Tendsto (fun r ↦ (μ r Set.univ).toReal) atTop (𝓝 (ψ Set.univ).toReal) := by
      simpa [Measure.real] using h1
    exact le_of_tendsto h1' (Eventually.of_forall hbound)
  exact ⟨ψ, hψ_fin, hψ_supp, hψ_bound, hψ_cont⟩

/-- Sequential weak-* compactness for a countable (in particular, finite) family of positive
Borel measures supported on `[0, 1]` with uniformly bounded total mass. -/
theorem exists_weakStar_limit_measure_matrix {ι : Type*} [Countable ι]
    (μ : ℕ → ι → Measure ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hfin : ∀ N idx, IsFiniteMeasure (μ N idx))
    (hsupp : ∀ N idx, μ N idx (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hbound : ∀ N idx, (μ N idx Set.univ).toReal ≤ M) :
    ∃ (ψ : ι → Measure ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ idx, IsFiniteMeasure (ψ idx)) ∧
      (∀ idx, ψ idx (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
      (∀ idx, (ψ idx Set.univ).toReal ≤ M) ∧
      (∀ (idx : ι) (f : ℝ → ℝ), Continuous f →
        Tendsto (fun r ↦ ∫ x, f x ∂(μ (φ r) idx)) atTop (𝓝 (∫ x, f x ∂(ψ idx)))) := by
  let seq : ℕ → (ι × ℕ → Set.Icc (0 : ℝ) M) := fun N p ↦
    ⟨∫ x, x ^ p.2 ∂(μ N p.1), by
      have := hfin N p.1
      exact integral_pow_mem_Icc (hsupp N p.1) (hbound N p.1) p.2⟩
  obtain ⟨c, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := seq) (fun _ ↦ Set.mem_univ _)
  have hmom : ∀ idx k,
      Tendsto (fun r ↦ ∫ x, x ^ k ∂(μ (φ r) idx)) atTop (𝓝 ((c (idx, k) : ℝ))) := by
    intro idx k
    have hcoord := (tendsto_pi_nhds.mp hφ_lim) (idx, k)
    exact continuous_subtype_val.continuousAt.tendsto.comp hcoord
  have hex : ∀ idx, ∃ ψ : Measure ℝ, IsFiniteMeasure ψ ∧ ψ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (ψ Set.univ).toReal ≤ M ∧
      ∀ f : ℝ → ℝ, Continuous f →
        Tendsto (fun r ↦ ∫ x, f x ∂(μ (φ r) idx)) atTop (𝓝 (∫ x, f x ∂ψ)) := fun idx ↦
    exists_limit_measure_of_moments hM (fun r ↦ hfin (φ r) idx) (fun r ↦ hsupp (φ r) idx)
      (fun r ↦ hbound (φ r) idx) (hmom idx)
  choose ψ hψ_fin hψ_supp hψ_bound hψ_conv using hex
  exact ⟨ψ, φ, hφ_mono, hψ_fin, hψ_supp, hψ_bound, hψ_conv⟩

/-- Weak-* convergence against continuous functions specializes to convergence of all polynomial
integrals. -/
theorem tendsto_integral_polynomial_of_tendsto_continuous {μ : ℕ → Measure ℝ} {ψ : Measure ℝ}
    (hconv : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun r ↦ ∫ x, f x ∂(μ r)) atTop (𝓝 (∫ x, f x ∂ψ)))
    (P : ℝ[X]) :
    Tendsto (fun r ↦ ∫ x, P.eval x ∂(μ r)) atTop (𝓝 (∫ x, P.eval x ∂ψ)) :=
  hconv (fun x ↦ P.eval x) P.continuous

/-! ### Generating-function power-series integral identity on `[0, 1]` -/

/-- Summability of the weighted moment power series `∑' k, (∫_{[0,1]} g(x) x^k dψ) s^k` for
`|s| < 1` and continuous `g`. -/
theorem summable_integral_mul_pow_mul_pow {ψ : Measure ℝ} [IsFiniteMeasure ψ]
    {g : ℝ → ℝ} (hg : Continuous g) {s : ℝ} (hs : |s| < 1) :
    Summable (fun k : ℕ ↦ (∫ x in Set.Icc (0 : ℝ) 1, g x * x ^ k ∂ψ) * s ^ k) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hC_nn : 0 ≤ max C 0 := le_max_right C 0
  set B : ℝ := max C 0
  have hbound : ∀ k : ℕ, ‖(∫ x in Set.Icc (0 : ℝ) 1, g x * x ^ k ∂ψ) * s ^ k‖ ≤
      (B * (ψ (Set.Icc (0 : ℝ) 1)).toReal) * |s| ^ k := by
    intro k
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    have hint_le : ‖∫ x in Set.Icc (0 : ℝ) 1, g x * x ^ k ∂ψ‖ ≤
        B * (ψ (Set.Icc (0 : ℝ) 1)).toReal := by
      calc
        ‖∫ x in Set.Icc (0 : ℝ) 1, g x * x ^ k ∂ψ‖ ≤
            ∫ x in Set.Icc (0 : ℝ) 1, ‖g x * x ^ k‖ ∂ψ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x in Set.Icc (0 : ℝ) 1, B ∂ψ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const B) ?_
          filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with x hx
          rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1]
          have hgx : |g x| ≤ B := by
            rw [← Real.norm_eq_abs]
            exact (hC x hx).trans (le_max_left C 0)
          calc
            |g x| * x ^ k ≤ B * 1 :=
              mul_le_mul hgx (pow_le_one₀ hx.1 hx.2) (pow_nonneg hx.1 k) hC_nn
            _ = B := mul_one B
        _ = (ψ (Set.Icc (0 : ℝ) 1)).toReal * B := by simp [Measure.real]
        _ = B * (ψ (Set.Icc (0 : ℝ) 1)).toReal := mul_comm _ _
    exact mul_le_mul_of_nonneg_right hint_le (pow_nonneg (abs_nonneg s) k)
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg s) hs).mul_left _)
    hbound

/-- For a finite measure `ψ`, continuous `g`, and `|s| < 1`,
`∑' k, (∫_{[0,1]} g(x) x^k dψ) * s^k = ∫_{[0,1]} g(x) * (1 - s * x)⁻¹ dψ`. -/
theorem tsum_integral_mul_pow_eq_integral_inv_one_sub {ψ : Measure ℝ} [IsFiniteMeasure ψ]
    {g : ℝ → ℝ} (hg : Continuous g) {s : ℝ} (hs : |s| < 1) :
    ∑' k : ℕ, (∫ x in Set.Icc (0 : ℝ) 1, g x * x ^ k ∂ψ) * s ^ k =
      ∫ x in Set.Icc (0 : ℝ) 1, g x * (1 - s * x)⁻¹ ∂ψ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  set B : ℝ := max C 0
  have hB_nn : 0 ≤ B := le_max_right C 0
  let F : ℕ → ℝ → ℝ := fun k x ↦ g x * x ^ k * s ^ k
  have hF_bound : ∀ k, ∀ᵐ x ∂(ψ.restrict (Set.Icc (0 : ℝ) 1)), ‖F k x‖ ≤ B * |s| ^ k := by
    intro k
    filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with x hx
    change ‖g x * x ^ k * s ^ k‖ ≤ B * |s| ^ k
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hx.1]
    have hgx : |g x| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (hC x hx).trans (le_max_left C 0)
    have h1 : |g x| * x ^ k ≤ B := by
      simpa using mul_le_mul hgx (pow_le_one₀ hx.1 hx.2) (pow_nonneg hx.1 k) hB_nn
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg s) k)
  have hF_int : ∀ k : ℕ, Integrable (F k) (ψ.restrict (Set.Icc (0 : ℝ) 1)) := fun k ↦
    (integrable_const (B * |s| ^ k)).mono'
      ((hg.mul (continuous_pow k)).mul continuous_const).aestronglyMeasurable (hF_bound k)
  have hF_sum : Summable (fun k : ℕ ↦ ∫ x in Set.Icc (0 : ℝ) 1, ‖F k x‖ ∂ψ) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (abs_nonneg s) hs).mul_left
        (B * (ψ (Set.Icc (0 : ℝ) 1)).toReal))
    calc
      ∫ x in Set.Icc (0 : ℝ) 1, ‖F k x‖ ∂ψ ≤
          ∫ _x in Set.Icc (0 : ℝ) 1, B * |s| ^ k ∂ψ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const _) (hF_bound k)
      _ = (ψ (Set.Icc (0 : ℝ) 1)).toReal * (B * |s| ^ k) := by simp [Measure.real]
      _ = B * (ψ (Set.Icc (0 : ℝ) 1)).toReal * |s| ^ k := by ring
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hterm : (fun k : ℕ ↦ (∫ x in Set.Icc (0 : ℝ) 1, g x * x ^ k ∂ψ) * s ^ k) =
      fun k : ℕ ↦ ∫ x in Set.Icc (0 : ℝ) 1, F k x ∂ψ := by
    ext k
    exact (integral_mul_const (s ^ k) _).symm
  rw [hterm, hswap]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with x hx
  have hsx : |s * x| < 1 := by
    rw [abs_mul, abs_of_nonneg hx.1]
    calc
      |s| * x ≤ |s| * 1 := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg s)
      _ = |s| := mul_one _
      _ < 1 := hs
  have hpow : (fun k : ℕ ↦ F k x) = fun k : ℕ ↦ g x * (s * x) ^ k := by
    ext k
    simp only [F, mul_pow]
    ring
  rw [hpow, tsum_mul_left, tsum_geometric_of_abs_lt_one hsx]

/-! ### Monotone convergence recurrence criterion at `s → 1⁻` -/

/-- Extended-real reciprocal `(1 - x)⁻¹` on `[0, 1]`, taking value `⊤` at `x = 1` and
`ENNReal.ofReal (1 - x)⁻¹` for `x < 1`. -/
noncomputable def invOneSubENN (x : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - x))⁻¹

/-- Definitional formula for `invOneSubENN`. -/
theorem invOneSubENN_def : invOneSubENN = fun x : ℝ ↦ (ENNReal.ofReal (1 - x))⁻¹ := by
  rfl

/-- Pointwise evaluation of `invOneSubENN`. -/
@[simp]
theorem invOneSubENN_apply (x : ℝ) : invOneSubENN x = (ENNReal.ofReal (1 - x))⁻¹ := by
  rfl

/-- At `x = 1`, `invOneSubENN` takes the value `⊤`. -/
theorem invOneSubENN_one : invOneSubENN 1 = ⊤ := by
  simp

/-- For `x < 1`, `invOneSubENN x` coincides with `ENNReal.ofReal (1 - x)⁻¹`. -/
theorem invOneSubENN_of_lt_one {x : ℝ} (hx : x < 1) :
    invOneSubENN x = ENNReal.ofReal (1 - x)⁻¹ := by
  rw [invOneSubENN_apply, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hx)]

/-- Measurability of `invOneSubENN`. -/
theorem measurable_invOneSubENN : Measurable invOneSubENN :=
  (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).inv

private lemma integral_inv_one_sub_mono {ψ : Measure ℝ} [IsFiniteMeasure ψ]
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (hs₂ : s₂ < 1) :
    ∫ x in Set.Icc (0 : ℝ) 1, (1 - s₁ * x)⁻¹ ∂ψ ≤
      ∫ x in Set.Icc (0 : ℝ) 1, (1 - s₂ * x)⁻¹ ∂ψ := by
  have hint : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      Integrable (fun x : ℝ ↦ (1 - s * x)⁻¹) (ψ.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro s hs
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 - s * x)⁻¹) (Set.Icc (0 : ℝ) 1) := by
      refine ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
      intro x hx
      have : s * x ≤ s := by simpa using mul_le_mul_of_nonneg_left hx.2 hs.1
      linarith [hs.2]
    exact hcont.integrableOn_compact isCompact_Icc
  refine integral_mono_ae (hint s₁ ⟨hs₁, h12.trans_lt hs₂⟩) (hint s₂ ⟨hs₁.trans h12, hs₂⟩) ?_
  filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with x hx
  have hpos2 : 0 < 1 - s₂ * x := by
    have : s₂ * x ≤ s₂ := by simpa using mul_le_mul_of_nonneg_left hx.2 (hs₁.trans h12)
    linarith
  have hle : 1 - s₂ * x ≤ 1 - s₁ * x := by
    have : s₁ * x ≤ s₂ * x := mul_le_mul_of_nonneg_right h12 hx.1
    linarith
  exact inv_anti₀ hpos2 hle

private lemma ofReal_integral_inv_one_sub {ψ : Measure ℝ} [IsFiniteMeasure ψ]
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ENNReal.ofReal (∫ x in Set.Icc (0 : ℝ) 1, (1 - s * x)⁻¹ ∂ψ) =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (1 - s * x)⁻¹ ∂ψ := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 - s * x)⁻¹) (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
    intro x hx
    have : s * x ≤ s := by simpa using mul_le_mul_of_nonneg_left hx.2 hs0
    linarith
  have hint : Integrable (fun x : ℝ ↦ (1 - s * x)⁻¹) (ψ.restrict (Set.Icc (0 : ℝ) 1)) :=
    hcont.integrableOn_compact isCompact_Icc
  have hnn : 0 ≤ᵐ[ψ.restrict (Set.Icc (0 : ℝ) 1)] fun x : ℝ ↦ (1 - s * x)⁻¹ := by
    filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with x hx
    have : s * x ≤ s := by simpa using mul_le_mul_of_nonneg_left hx.2 hs0
    exact inv_nonneg.mpr (by linarith)
  exact ofReal_integral_eq_lintegral_ofReal hint hnn

private lemma tendsto_one_sub_inv_add_two :
    Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hadd
    simpa only [one_div] using hinv
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub h0
  simpa only [sub_zero] using hsub

private lemma lintegral_invOneSubENN_eq_iSup {ψ : Measure ℝ} [IsFiniteMeasure ψ] :
    ∫⁻ x in Set.Icc (0 : ℝ) 1, invOneSubENN x ∂ψ =
      ⨆ n : ℕ, ENNReal.ofReal
        (∫ x in Set.Icc (0 : ℝ) 1, (1 - (1 - 1 / ((n : ℝ) + 2)) * x)⁻¹ ∂ψ) := by
  let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hs0 : ∀ n, 0 ≤ s n := fun n ↦ by
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
    linarith
  have hs1 : ∀ n, s n < 1 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hs_mono : Monotone s := fun m n hmn ↦ by
    have hcast : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hcast
    linarith
  have hs_lim : Tendsto s atTop (𝓝 1) := tendsto_one_sub_inv_add_two
  let f : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
    Set.indicator (Set.Icc (0 : ℝ) 1) (fun y ↦ ENNReal.ofReal (1 - s n * y)⁻¹) x
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    (ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (measurable_const.mul measurable_id)).inv)).indicator
      isClosed_Icc.measurableSet
  have hf_mono : Monotone f := fun m n hmn x ↦ by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [f, Set.indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : 0 < 1 - s n * x := by
        have : s n * x ≤ s n := by simpa using mul_le_mul_of_nonneg_left hx.2 (hs0 n)
        linarith [hs1 n]
      have hle : 1 - s n * x ≤ 1 - s m * x := by
        have : s m * x ≤ s n * x := mul_le_mul_of_nonneg_right (hs_mono hmn) hx.1
        linarith
      exact inv_anti₀ hpos hle
    · simp [f, Set.indicator_of_notMem hx]
  have hsup : ∀ x ∈ Set.Icc (0 : ℝ) 1, (⨆ n : ℕ, f n x) = invOneSubENN x := by
    intro x hx
    have hmono_x : Monotone (fun n ↦ f n x) := fun m n hmn ↦ hf_mono hmn x
    have hlim_sup : Tendsto (fun n ↦ f n x) atTop (𝓝 (⨆ n, f n x)) :=
      tendsto_atTop_iSup hmono_x
    have hlim_val : Tendsto (fun n ↦ f n x) atTop (𝓝 (invOneSubENN x)) := by
      have heq : (fun n ↦ f n x) = fun n ↦ ENNReal.ofReal (1 - s n * x)⁻¹ := by
        ext n
        simp [f, Set.indicator_of_mem hx]
      rw [heq]
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · rw [invOneSubENN_one]
        have heq1 : (fun n : ℕ ↦ ENNReal.ofReal (1 - s n * 1)⁻¹) =
            fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 2) := by
          ext n
          have hsub : 1 - s n * 1 = 1 / ((n : ℝ) + 2) := by simp [s]
          rw [hsub, one_div, inv_inv]
        rw [heq1]
        exact ENNReal.tendsto_ofReal_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      · rw [invOneSubENN_of_lt_one hlt]
        have hpos : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
        have hlim_r : Tendsto (fun n ↦ (1 - s n * x)⁻¹) atTop (𝓝 (1 - x)⁻¹) := by
          refine ((tendsto_const_nhds.sub (hs_lim.mul_const x)).inv₀ ?_).trans ?_
          · simpa using hpos
          · simp
        exact (ENNReal.continuous_ofReal.tendsto _).comp hlim_r
    exact tendsto_nhds_unique hlim_sup hlim_val
  have hcongr : ∫⁻ x in Set.Icc (0 : ℝ) 1, invOneSubENN x ∂ψ =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ⨆ n, f n x ∂ψ := by
    refine setLIntegral_congr_fun isClosed_Icc.measurableSet fun x hx ↦ (hsup x hx).symm
  rw [hcongr, lintegral_iSup hf_meas hf_mono]
  refine iSup_congr fun n ↦ ?_
  rw [ofReal_integral_inv_one_sub (hs0 n) (hs1 n)]
  refine setLIntegral_congr_fun isClosed_Icc.measurableSet fun x hx ↦ ?_
  simp [f, Set.indicator_of_mem hx]

/-- Monotone-convergence recurrence criterion: for a finite Borel measure `ψ` on `ℝ`, the
integral `∫_{[0,1]} (1 - s * x)⁻¹ dψ` diverges to `+∞` as `s → 1⁻` if and only if
`∫⁻_{[0,1]} invOneSubENN x dψ = ⊤`. -/
theorem tendsto_integral_inv_one_sub_atTop_iff_lintegral_eq_top
    {ψ : Measure ℝ} [IsFiniteMeasure ψ] :
    Tendsto (fun s : ℝ ↦ ∫ x in Set.Icc (0 : ℝ) 1, (1 - s * x)⁻¹ ∂ψ) (𝓝[<] 1) atTop ↔
      ∫⁻ x in Set.Icc (0 : ℝ) 1, invOneSubENN x ∂ψ = ⊤ := by
  let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hs0 : ∀ n, 0 ≤ s n := fun n ↦ by
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
    linarith
  have hs1 : ∀ n, s n < 1 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hs_lim : Tendsto s atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_sub_inv_add_two
      (Eventually.of_forall fun n ↦ hs1 n)
  rw [lintegral_invOneSubENN_eq_iSup]
  constructor
  · intro htop
    have hcomp : Tendsto (fun n ↦ ∫ x in Set.Icc (0 : ℝ) 1, (1 - s n * x)⁻¹ ∂ψ) atTop atTop :=
      htop.comp hs_lim
    have hmono : Monotone (fun n ↦ ENNReal.ofReal
        (∫ x in Set.Icc (0 : ℝ) 1, (1 - s n * x)⁻¹ ∂ψ)) := fun m n hmn ↦ by
      refine ENNReal.ofReal_le_ofReal (integral_inv_one_sub_mono (hs0 m) ?_ (hs1 n))
      have hcast : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) hcast
      linarith
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) (ENNReal.tendsto_ofReal_atTop.comp hcomp)
  · intro hsup
    rw [tendsto_atTop]
    intro B
    have hlt : ENNReal.ofReal B <
        ⨆ n : ℕ, ENNReal.ofReal (∫ x in Set.Icc (0 : ℝ) 1, (1 - s n * x)⁻¹ ∂ψ) := by
      rw [hsup]
      exact ENNReal.ofReal_lt_top
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
    have hBn : B ≤ ∫ x in Set.Icc (0 : ℝ) 1, (1 - s n * x)⁻¹ ∂ψ := by
      by_contra hnot
      push Not at hnot
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hnot.le) hn
    have hIoo : Set.Ioo (s n) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (hs1 n)
    filter_upwards [hIoo] with t ht
    exact hBn.trans (integral_inv_one_sub_mono (hs0 n) ht.1.le ht.2)

/-- If a measure gives strictly positive mass to `{1}`, then `∫⁻_{[0,1]} invOneSubENN x dψ = ⊤`. -/
theorem lintegral_invOneSubENN_eq_top_of_measure_singleton_one_pos
    {ψ : Measure ℝ} (hpos : 0 < ψ {1}) :
    ∫⁻ x in Set.Icc (0 : ℝ) 1, invOneSubENN x ∂ψ = ⊤ := by
  have hsub : ({1} : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨zero_le_one, le_rfl⟩
  have hle : ⊤ ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1, invOneSubENN x ∂ψ := by
    calc
      (⊤ : ℝ≥0∞) = ⊤ * ψ {1} := (ENNReal.top_mul (ne_of_gt hpos)).symm
      _ = ∫⁻ x in ({1} : Set ℝ), invOneSubENN x ∂ψ := by
        rw [lintegral_singleton, invOneSubENN_one]
      _ ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1, invOneSubENN x ∂ψ :=
        lintegral_mono_set hsub
  exact top_unique hle

/-! ### Dominated convergence mass-at-`1` limits -/

/-- Dominated-convergence mass-at-`1` criterion: for any finite Borel measure `ψ` and continuous
`g : ℝ → ℝ`, `∫_{[0,1]} g(x) * x^k dψ → g(1) * (ψ {1}).toReal` as `k → ∞`. -/
theorem tendsto_integral_mul_pow_eq_mass_at_one {ψ : Measure ℝ} [IsFiniteMeasure ψ]
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun k : ℕ ↦ ∫ x in Set.Icc (0 : ℝ) 1, g x * x ^ k ∂ψ)
      atTop (𝓝 (g 1 * (ψ {1}).toReal)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  set B : ℝ := max C 0
  have hB_nn : 0 ≤ B := le_max_right C 0
  let F : ℕ → ℝ → ℝ := fun k x ↦ g x * x ^ k
  let limFn : ℝ → ℝ := Set.indicator ({1} : Set ℝ) (fun _ ↦ g 1)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (ψ.restrict (Set.Icc (0 : ℝ) 1)) := fun k ↦
    (hg.mul (continuous_pow k)).aestronglyMeasurable
  have hbound : ∀ k, ∀ᵐ x ∂(ψ.restrict (Set.Icc (0 : ℝ) 1)), ‖F k x‖ ≤ B := fun k ↦ by
    filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with x hx
    change ‖g x * x ^ k‖ ≤ B
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1]
    have hgx : |g x| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (hC x hx).trans (le_max_left C 0)
    simpa using mul_le_mul hgx (pow_le_one₀ hx.1 hx.2) (pow_nonneg hx.1 k) hB_nn
  have hlim : ∀ᵐ x ∂(ψ.restrict (Set.Icc (0 : ℝ) 1)),
      Tendsto (fun k ↦ F k x) atTop (𝓝 (limFn x)) := by
    filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · simp [F, limFn]
    · have hne : x ∉ ({1} : Set ℝ) := by simp [ne_of_lt hlt]
      simp only [F, limFn, Set.indicator_of_notMem hne]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hlt).const_mul (g x)
  have hconv := tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    hF_meas (integrable_const B) hbound hlim
  have hlim_int : ∫ x in Set.Icc (0 : ℝ) 1, limFn x ∂ψ = g 1 * (ψ {1}).toReal := by
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hinter : ({1} : Set ℝ) ∩ Set.Icc (0 : ℝ) 1 = {1} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h1_mem)
    rw [integral_indicator (measurableSet_singleton 1), Measure.restrict_restrict
      (measurableSet_singleton 1), hinter, integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ, mul_comm]
  rwa [hlim_int] at hconv

/-- Mass-at-`1` limit for pure powers: `∫_{[0,1]} x^k dψ → (ψ {1}).toReal` as `k → ∞`. -/
theorem tendsto_integral_pow_eq_mass_at_one {ψ : Measure ℝ} [IsFiniteMeasure ψ] :
    Tendsto (fun k : ℕ ↦ ∫ x in Set.Icc (0 : ℝ) 1, x ^ k ∂ψ)
      atTop (𝓝 (ψ {1}).toReal) := by
  simpa using tendsto_integral_mul_pow_eq_mass_at_one (ψ := ψ) (g := fun _ ↦ (1 : ℝ))
    continuous_const

/-- Mass-at-`1` limit for even powers: `∫_{[0,1]} x^(2*k) dψ → (ψ {1}).toReal` as `k → ∞`. -/
theorem tendsto_integral_pow_two_mul_eq_mass_at_one {ψ : Measure ℝ} [IsFiniteMeasure ψ] :
    Tendsto (fun k : ℕ ↦ ∫ x in Set.Icc (0 : ℝ) 1, x ^ (2 * k) ∂ψ)
      atTop (𝓝 (ψ {1}).toReal) :=
  (tendsto_integral_pow_eq_mass_at_one (ψ := ψ)).comp
    (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
      fun b ↦ ⟨b, by omega⟩)

end

end Papers.arxiv_2601_10890
