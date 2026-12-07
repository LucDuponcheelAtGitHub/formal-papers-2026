module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katelynn Huneycutt, Samantha
   Sandberg-Clark, Liz Vivas, "A Non-Autonomous Model for Parabolic Implosion",
   arXiv:2601.16311, https://arxiv.org/abs/2601.16311. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16311.ChebyshevRecurrence
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Moments.Azuma
import TauCeti.Probability.Independence.CondExp

/-!
# Random Perturbation Martingale and Azuma-Hoeffding Bounds

This module formalizes the first half of Section 7 of `arXiv:2601.16311v1`: the complex
perturbation martingale `\label{lem:martingale}`, the repaired two-sided Azuma-Hoeffding bounds
`\label{lem:applyAzuma}` (plus a general split Azuma helper for downstream random-perturbation
analysis), and an explicit counterexample refuting the literal bound in `\label{lem:applyAzuma}`.

## Main declarations

* `pertDelta`: the complex partial sum `δ_n = ∑ k ∈ Finset.range n, (d k * q k : ℂ) * exp (I k θ)`
  and `sin_mul_realPertQ_sub_chebU_eq_pertDelta`.
* `genFiltration`: the filtration `ℱ_n = σ(ξ_0, …, ξ_{n-1})`, adaptedness
  `realPertQ_stronglyMeasurable_genFiltration`, and independence conditioning
  `iIndepFun.condExp_mul_genFiltration_ae_eq_zero`.
* `martingale_pertDelta` and `martingale_pertDelta_rpow`: `\label{lem:martingale}` for general
  and `N^(-(2 + δ))`-scaled perturbations.
* `measureReal_abs_martingale_sum_ge_le`, `measureReal_pertDelta_ge_le`, and
  `measureReal_abs_realPertQ_sub_chebU_ge_le`: general and repaired Azuma-Hoeffding tail bounds.
* `exists_counterexample_applyAzuma_literal`: Rademacher counterexample on `ℕ → Bool` (`n = 2`,
  `N = 2`, `M = 1`, `δ = 1`, `θ = π / 2`, `λ = 1 / 8`) refuting both literal bounds in
  `\label{lem:applyAzuma}`.

## Source correspondence

* `\label{lem:martingale}`: `martingale_pertDelta_rpow` (generalized by `martingale_pertDelta`).
* `\label{lem:applyAzuma}`: repaired by `measureReal_pertDelta_ge_le` and
  `measureReal_abs_realPertQ_sub_chebU_ge_le`; literal statement disproved by
  `exists_counterexample_applyAzuma_literal`.

## Formalization Notes

* In `\label{lem:applyAzuma}`, the literal inequality omits the two-sided Azuma-Hoeffding
  prefactor `2` for real martingale differences (and for complex `δ_n`, needs prefactor `4` and
  denominator `4 M^2 n` from the real/imaginary union bound). On a symmetric Rademacher
  sequence (`M = 1`, `N = 2`, `n = 2`, `δ = 1`, `θ = π / 2`, `λ_2 = 1 / 8`), all hypotheses
  hold while `‖δ_2‖ = |q_2 - U_2| = 1 / 8` everywhere, giving probability `1 > exp (-1 / 16)`.
-/

public section

namespace Papers.arxiv_2601_16311

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-! ### Section 1: Complex Perturbation Sum `pertDelta` -/

/-- Complex perturbation sum `δ_n = ∑ k ∈ Finset.range n, (d k * q k : ℂ) * exp (I * k * θ)`. -/
noncomputable def pertDelta (x : ℝ) (d : ℕ → ℝ) (θ : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n,
    ((d k * realPertQ x d k : ℝ) : ℂ) * Complex.exp (Complex.I * k * θ)

theorem pertDelta_def (x : ℝ) (d : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    pertDelta x d θ n =
      ∑ k ∈ Finset.range n,
        ((d k * realPertQ x d k : ℝ) : ℂ) * Complex.exp (Complex.I * k * θ) :=
  by rfl

@[simp]
theorem pertDelta_zero (x : ℝ) (d : ℕ → ℝ) (θ : ℝ) : pertDelta x d θ 0 = 0 := by
  simp [pertDelta_def]

theorem pertDelta_succ (x : ℝ) (d : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    pertDelta x d θ (n + 1) =
      pertDelta x d θ n +
        ((d n * realPertQ x d n : ℝ) : ℂ) * Complex.exp (Complex.I * n * θ) := by
  simp [pertDelta_def, Finset.sum_range_succ]

/-- Rewrite `pertDelta` from `Finset.range n` to `Finset.Icc 1 (n - 1)`, since `q_0 = 0`. -/
theorem pertDelta_eq_sum_Icc (x : ℝ) (d : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    pertDelta x d θ n =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        ((d k * realPertQ x d k : ℝ) : ℂ) * Complex.exp (Complex.I * k * θ) := by
  cases n with
  | zero => simp [pertDelta_def]
  | succ m =>
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext k; simp; omega
    rw [pertDelta_def, hrange, Finset.sum_insert (by simp)]
    simp [realPertQ_zero]

/-- Identity `sin θ * (q_n - U_n) = -Im(δ_n * exp (-I * n * θ))` expressed via `pertDelta`. -/
theorem sin_mul_realPertQ_sub_chebU_eq_pertDelta (θ : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    Real.sin θ * (realPertQ (2 * Real.cos θ) d n - chebU (2 * Real.cos θ) n) =
      -(pertDelta (2 * Real.cos θ) d θ n * Complex.exp (-Complex.I * n * θ)).im := by
  rw [pertDelta_eq_sum_Icc]
  exact (sin_mul_realPertQ_sub_chebU θ d n).2

/-- Real part of `pertDelta x d θ n`. -/
theorem pertDelta_re (x : ℝ) (d : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    (pertDelta x d θ n).re =
      ∑ k ∈ Finset.range n, d k * realPertQ x d k * Real.cos ((k : ℝ) * θ) := by
  rw [pertDelta_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      Complex.exp (((((k : ℝ) * θ : ℝ) : ℂ)) * Complex.I) := by
    congr 1; push_cast; ring
  rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `pertDelta x d θ n`. -/
theorem pertDelta_im (x : ℝ) (d : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    (pertDelta x d θ n).im =
      ∑ k ∈ Finset.range n, d k * realPertQ x d k * Real.sin ((k : ℝ) * θ) := by
  rw [pertDelta_def, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      Complex.exp (((((k : ℝ) * θ : ℝ) : ℂ)) * Complex.I) := by
    congr 1; push_cast; ring
  rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

/-! ### Section 2: Generated Filtration and Conditioning -/

/-- Natural filtration `ℱ_n = σ(ξ_0, …, ξ_{n - 1})` generated by `ξ : ℕ → Ω → ℝ`,
with `ℱ_0 = ⊥`. -/
noncomputable def genFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ k, Measurable (ξ k)) : Filtration ℕ mΩ where
  seq n := ⨆ k ∈ {k | k < n}, MeasurableSpace.comap (ξ k) inferInstance
  mono' _ _ hij := iSup_le fun k ↦ iSup_le fun hk ↦
    le_iSup₂_of_le k (lt_of_lt_of_le hk hij) le_rfl
  le' _ := iSup₂_le fun k _ ↦ (hξ k).comap_le

theorem genFiltration_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ k, Measurable (ξ k)) (n : ℕ) :
    genFiltration ξ hξ n =
      ⨆ k ∈ {k | k < n}, MeasurableSpace.comap (ξ k) inferInstance :=
  by rfl

@[simp]
theorem genFiltration_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ k, Measurable (ξ k)) :
    genFiltration ξ hξ 0 = ⊥ := by
  simp [genFiltration_def]

/-- For `k < n`, the coordinate `ξ k` is measurable with respect to `genFiltration ξ hξ n`. -/
theorem measurable_coord_genFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ k, Measurable (ξ k)) {k n : ℕ} (hk : k < n) :
    Measurable[genFiltration ξ hξ n] (ξ k) := by
  refine measurable_iff_comap_le.2 ?_
  rw [genFiltration_def]
  exact le_iSup₂_of_le k hk le_rfl

/-- Since `realPertQ x d n` only depends on `d 1, …, d (n - 1)`,
`realPertQ x (fun k ↦ f k (ξ k)) n` is `genFiltration ξ hξ n`-strongly measurable whenever each
`f k` is measurable. -/
theorem realPertQ_stronglyMeasurable_genFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ξ : ℕ → Ω → ℝ) (hξ : ∀ k, Measurable (ξ k)) (x : ℝ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ k, Measurable (f k)) (n : ℕ) :
    StronglyMeasurable[genFiltration ξ hξ n]
      (fun ω ↦ realPertQ x (fun k ↦ f k (ξ k ω)) n) := by
  suffices h : ∀ m ≤ n, StronglyMeasurable[genFiltration ξ hξ n]
      (fun ω ↦ realPertQ x (fun k ↦ f k (ξ k ω)) m) from h n le_rfl
  intro m hm
  induction m using Nat.twoStepInduction with
  | zero =>
    simpa only [realPertQ_zero] using
      (stronglyMeasurable_const : StronglyMeasurable[genFiltration ξ hξ n] fun _ ↦ (0 : ℝ))
  | one =>
    simpa only [realPertQ_one] using
      (stronglyMeasurable_const : StronglyMeasurable[genFiltration ξ hξ n] fun _ ↦ (1 : ℝ))
  | more k ih0 ih1 =>
    have h0 := ih0 (by omega)
    have h1 := ih1 (by omega)
    have hd : StronglyMeasurable[genFiltration ξ hξ n] (fun ω ↦ x + f (k + 1) (ξ (k + 1) ω)) :=
      stronglyMeasurable_const.add
        ((hf (k + 1)).comp (measurable_coord_genFiltration hξ (by omega))).stronglyMeasurable
    simp_rw [realPertQ_add_two]
    exact (hd.mul h1).sub h0

private lemma indep_comap_genFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ) (hξ : ∀ k, Measurable (ξ k)) (n : ℕ) :
    Indep (MeasurableSpace.comap (ξ n) inferInstance) (genFiltration ξ hξ n) μ := by
  have hdisj : Disjoint {k : ℕ | k < n} {n} :=
    Set.disjoint_left.2 fun k hk1 hk2 ↦ by simp_all
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (fun k ↦ (hξ k).comap_le) hξ_indep.iIndep hdisj
  have hle : MeasurableSpace.comap (ξ n) inferInstance ≤
      ⨆ k ∈ ({n} : Set ℕ), MeasurableSpace.comap (ξ k) inferInstance :=
    le_iSup₂_of_le n rfl le_rfl
  exact (ProbabilityTheory.indep_of_indep_of_le_right hind hle).symm

/-- Conditioning `ξ n * X` on `genFiltration ξ hξ n` vanishes a.e. when `ξ` is independent,
`ξ n` is a.e. bounded with mean zero, and `X` is `genFiltration ξ hξ n`-strongly measurable and
integrable. -/
theorem iIndepFun.condExp_mul_genFiltration_ae_eq_zero_of_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ) (hξ : ∀ k, Measurable (ξ k))
    {n : ℕ} {M : ℝ} (hM : ∀ᵐ ω ∂μ, |ξ n ω| ≤ M) (hmean : ∫ ω, ξ n ω ∂μ = 0)
    {X : Ω → ℝ} (hX : StronglyMeasurable[genFiltration ξ hξ n] X) (hX_int : Integrable X μ) :
    μ[fun ω ↦ ξ n ω * X ω | genFiltration ξ hξ n] =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := hξ_indep.isProbabilityMeasure
  have hm : genFiltration ξ hξ n ≤ mΩ := (genFiltration ξ hξ).le n
  have hind : Indep (MeasurableSpace.comap (ξ n) inferInstance) (genFiltration ξ hξ n) μ :=
    indep_comap_genFiltration hξ_indep hξ n
  have hint_prod : Integrable (fun ω ↦ X ω * ξ n ω) μ := by
    simpa only [mul_comm] using
      hX_int.bdd_mul (hξ n).aestronglyMeasurable
        (hM.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)
  have hf_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
    (continuous_fst.mul continuous_snd).stronglyMeasurable
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hX.measurable (hξ n) hind hf_sm hint_prod
  have hcomm : (fun ω ↦ ξ n ω * X ω) = (fun ω ↦ X ω * ξ n ω) := by
    ext ω; ring
  rw [hcomm]
  refine hcond.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hid : ∫ y, y ∂(μ.map (ξ n)) = ∫ ω', ξ n ω' ∂μ :=
    integral_map (μ := μ) (hξ n).aemeasurable aestronglyMeasurable_id
  dsimp only
  rw [integral_const_mul, hid, hmean, mul_zero]; rfl

/-- Conditioning `ξ n * X` on `genFiltration ξ hξ n` vanishes a.e. when `ξ` is independent,
`ξ n` is a.e. bounded with mean zero, and `X` is `genFiltration ξ hξ n`-strongly measurable and
a.e. bounded. -/
theorem iIndepFun.condExp_mul_genFiltration_ae_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ) (hξ : ∀ k, Measurable (ξ k))
    {n : ℕ} {M B : ℝ} (hM : ∀ᵐ ω ∂μ, |ξ n ω| ≤ M) (hmean : ∫ ω, ξ n ω ∂μ = 0)
    {X : Ω → ℝ} (hX : StronglyMeasurable[genFiltration ξ hξ n] X)
    (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) :
    μ[fun ω ↦ ξ n ω * X ω | genFiltration ξ hξ n] =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := hξ_indep.isProbabilityMeasure
  have hX_int : Integrable X μ := Integrable.of_bound
    (hX.mono ((genFiltration ξ hξ).le n)).aestronglyMeasurable B
    (hB.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)
  exact iIndepFun.condExp_mul_genFiltration_ae_eq_zero_of_integrable
    hξ_indep hξ hM hmean hX hX_int

/-- Expectation of `ξ n * X` vanishes when `ξ` is independent, `ξ n` is a.e. bounded with mean
zero, and `X` is `genFiltration ξ hξ n`-strongly measurable and a.e. bounded. -/
theorem iIndepFun.integral_mul_eq_zero_of_genFiltration
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ) (hξ : ∀ k, Measurable (ξ k))
    {n : ℕ} {M B : ℝ} (hM : ∀ᵐ ω ∂μ, |ξ n ω| ≤ M) (hmean : ∫ ω, ξ n ω ∂μ = 0)
    {X : Ω → ℝ} (hX : StronglyMeasurable[genFiltration ξ hξ n] X)
    (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) :
    ∫ ω, ξ n ω * X ω ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hξ_indep.isProbabilityMeasure
  rw [← integral_condExp ((genFiltration ξ hξ).le n),
    integral_congr_ae (iIndepFun.condExp_mul_genFiltration_ae_eq_zero
      hξ_indep hξ hM hmean hX hB)]
  simp

/-! ### Section 3: Complex Perturbation Martingale -/

/-- General `\label{lem:martingale}`: the partial sums
`∑ k ∈ Finset.range n, (c * ξ k ω * q k ω : ℂ) * exp (I * k * θ)` form a martingale with
respect to `genFiltration ξ hξ`, where `q k ω = realPertQ x (fun j ↦ f j (ξ j ω)) k`. -/
theorem martingale_pertDelta
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ) (hξ : ∀ k, Measurable (ξ k))
    {M : ℝ} (hM : ∀ k, ∀ᵐ ω ∂μ, |ξ k ω| ≤ M) (hmean : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (x θ c : ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ k, Measurable (f k)) {B : ℕ → ℝ}
    (hq_bdd : ∀ k, ∀ᵐ ω ∂μ, |realPertQ x (fun j ↦ f j (ξ j ω)) k| ≤ B k) :
    MeasureTheory.Martingale
      (fun n ω ↦ ∑ k ∈ Finset.range n,
        ((c * ξ k ω * realPertQ x (fun j ↦ f j (ξ j ω)) k : ℝ) : ℂ) *
          Complex.exp (Complex.I * k * θ))
      (genFiltration ξ hξ) μ := by
  have : IsProbabilityMeasure μ := hξ_indep.isProbabilityMeasure
  let q : ℕ → Ω → ℝ := fun k ω ↦ realPertQ x (fun j ↦ f j (ξ j ω)) k
  let term : ℕ → Ω → ℂ := fun k ω ↦
    ((c * ξ k ω * q k ω : ℝ) : ℂ) * Complex.exp (Complex.I * k * θ)
  have hterm_sm : ∀ k, StronglyMeasurable[genFiltration ξ hξ (k + 1)] (term k) := fun k ↦ by
    have hξk : StronglyMeasurable[genFiltration ξ hξ (k + 1)] (ξ k) :=
      (measurable_coord_genFiltration hξ (Nat.lt_succ_self k)).stronglyMeasurable
    have hqk : StronglyMeasurable[genFiltration ξ hξ (k + 1)] (q k) :=
      (realPertQ_stronglyMeasurable_genFiltration ξ hξ x f hf k).mono
        ((genFiltration ξ hξ).mono (Nat.le_succ k))
    exact (Complex.continuous_ofReal.comp_stronglyMeasurable
      ((stronglyMeasurable_const.mul hξk).mul hqk)).mul stronglyMeasurable_const
  have hadp : StronglyAdapted (genFiltration ξ hξ) (fun n ω ↦ ∑ k ∈ Finset.range n, term k ω) :=
    fun n ↦ Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      (hterm_sm k).mono ((genFiltration ξ hξ).mono (Finset.mem_range.mp hk))
  have hterm_int : ∀ k, Integrable (term k) μ := fun k ↦ by
    refine Integrable.of_bound
      ((hterm_sm k).mono ((genFiltration ξ hξ).le (k + 1))).aestronglyMeasurable
      (|c| * M * B k) ?_
    filter_upwards [hM k, hq_bdd k] with ω hωM hωq
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (((((k : ℝ) * θ : ℝ) : ℂ)) * Complex.I) := by
      congr 1; push_cast; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, Complex.norm_exp_ofReal_mul_I,
      mul_one, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hωM (abs_nonneg c)) hωq
      (abs_nonneg _) (mul_nonneg (abs_nonneg c) (le_trans (abs_nonneg _) hωM))
  have hint : ∀ n, Integrable (fun ω ↦ ∑ k ∈ Finset.range n, term k ω) μ := fun n ↦ by
    have hsum_fn : (fun ω ↦ ∑ k ∈ Finset.range n, term k ω) = ∑ k ∈ Finset.range n, term k := by
      ext ω; simp
    rw [hsum_fn]
    exact integrable_finsetSum' _ fun k _ ↦ hterm_int k
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun n ↦ ?_
  have hdiff : (fun ω ↦ ∑ k ∈ Finset.range (n + 1), term k ω) -
      (fun ω ↦ ∑ k ∈ Finset.range n, term k ω) = term n := by
    ext ω; simp [Finset.sum_range_succ]
  rw [hdiff]
  let X : Ω → ℝ := fun ω ↦ c * q n ω
  have hX_sm : StronglyMeasurable[genFiltration ξ hξ n] X :=
    stronglyMeasurable_const.mul (realPertQ_stronglyMeasurable_genFiltration ξ hξ x f hf n)
  have hX_bdd : ∀ᵐ ω ∂μ, |X ω| ≤ |c| * B n := by
    filter_upwards [hq_bdd n] with ω hω
    simpa only [X, abs_mul] using mul_le_mul_of_nonneg_left hω (abs_nonneg c)
  have hreal_int : Integrable (fun ω ↦ ξ n ω * X ω) μ := by
    have hX_ae : AEStronglyMeasurable (fun ω ↦ ξ n ω * X ω) μ :=
      ((hξ n).stronglyMeasurable.mul
        (hX_sm.mono ((genFiltration ξ hξ).le n))).aestronglyMeasurable
    refine Integrable.of_bound hX_ae (M * (|c| * B n)) ?_
    filter_upwards [hM n, hX_bdd] with ω hωM hωX
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hωM hωX (abs_nonneg _) (le_trans (abs_nonneg _) hωM)
  have hreal0 := iIndepFun.condExp_mul_genFiltration_ae_eq_zero
    hξ_indep hξ (hM n) (hmean n) hX_sm hX_bdd
  let T : ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).flip (Complex.exp (Complex.I * n * θ)) ∘L Complex.ofRealCLM
  have hT := T.comp_condExp_comm (m := genFiltration ξ hξ n) hreal_int
  have hT_eq : (fun ω ↦ T (ξ n ω * X ω)) = term n := by
    ext ω
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply, term, X]
    congr 1; push_cast; ring
  have h0 : (fun ω ↦ T (μ[fun ω' ↦ ξ n ω' * X ω' | genFiltration ξ hξ n] ω)) =ᵐ[μ] 0 := by
    filter_upwards [hreal0] with ω hω
    simp [hω]
  rw [← hT_eq]
  exact hT.symm.trans h0

private lemma realPertQ_ae_bounded_of_ae_bounded
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (x : ℝ) (d : ℕ → Ω → ℝ) {C : ℝ} (hd : ∀ k, ∀ᵐ ω ∂μ, |d k ω| ≤ C) :
    ∀ k, ∃ B : ℝ, ∀ᵐ ω ∂μ, |realPertQ x (fun j ↦ d j ω) k| ≤ B := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨0, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  | one => exact ⟨1, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  | more m ih0 ih1 =>
    obtain ⟨B0, hB0⟩ := ih0
    obtain ⟨B1, hB1⟩ := ih1
    refine ⟨(|x| + C) * B1 + B0, ?_⟩
    filter_upwards [hd (m + 1), hB0, hB1] with ω hωd hω0 hω1
    have hxC_nonneg : 0 ≤ |x| + C := add_nonneg (abs_nonneg x) (le_trans (abs_nonneg _) hωd)
    calc
      |realPertQ x (fun j ↦ d j ω) (m + 2)|
        = |(x + d (m + 1) ω) * realPertQ x (fun j ↦ d j ω) (m + 1) -
            realPertQ x (fun j ↦ d j ω) m| := by rw [realPertQ_add_two]
      _ ≤ |(x + d (m + 1) ω) * realPertQ x (fun j ↦ d j ω) (m + 1)| +
            |realPertQ x (fun j ↦ d j ω) m| := abs_sub _ _
      _ ≤ (|x| + |d (m + 1) ω|) * |realPertQ x (fun j ↦ d j ω) (m + 1)| +
            |realPertQ x (fun j ↦ d j ω) m| := by rw [abs_mul]; gcongr; exact abs_add_le _ _
      _ ≤ (|x| + C) * B1 + B0 :=
          add_le_add (mul_le_mul (by linarith) hω1 (abs_nonneg _) hxC_nonneg) hω0

/-- `\label{lem:martingale}`: for `d_k = ξ_k / N^(2 + δ)`, the complex sum `pertDelta` is a
martingale with respect to `genFiltration ξ hξ` (valid for all `n : ℕ`, hence for `n ≥ 1`). -/
theorem martingale_pertDelta_rpow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ) (hξ : ∀ k, Measurable (ξ k))
    {M : ℝ} (hM : ∀ k, ∀ᵐ ω ∂μ, |ξ k ω| ≤ M) (hmean : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (N : ℕ) (x θ δ : ℝ) :
    MeasureTheory.Martingale
      (fun n ω ↦ pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n)
      (genFiltration ξ hξ) μ := by
  have hd_bdd : ∀ k, ∀ᵐ ω ∂μ, |ξ k ω / (N : ℝ) ^ (2 + δ)| ≤ |M| / |(N : ℝ) ^ (2 + δ)| := by
    intro k
    filter_upwards [hM k] with ω hω
    rw [abs_div]
    exact div_le_div_of_nonneg_right (le_trans hω (le_abs_self M)) (abs_nonneg _)
  have hB := realPertQ_ae_bounded_of_ae_bounded x (fun j ω ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) hd_bdd
  choose B hBq using hB
  have hmart := martingale_pertDelta hξ_indep hξ hM hmean x θ ((N : ℝ) ^ (2 + δ))⁻¹
    (fun _ y ↦ y / (N : ℝ) ^ (2 + δ)) (fun _ ↦ measurable_id.div_const _) hBq
  refine hmart.congr (fun n ↦ ?_) (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
  · have hq_sm : ∀ k < n, StronglyMeasurable[genFiltration ξ hξ n]
        (fun ω ↦ realPertQ x (fun j ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) k) := fun k hk ↦
      (realPertQ_stronglyMeasurable_genFiltration ξ hξ x
        (fun _ y ↦ y / (N : ℝ) ^ (2 + δ)) (fun _ ↦ measurable_id.div_const _) k).mono
        ((genFiltration ξ hξ).mono (le_of_lt hk))
    rw [show (fun ω ↦ pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n) =
        fun ω ↦ ∑ k ∈ Finset.range n,
          ((ξ k ω / (N : ℝ) ^ (2 + δ) *
            realPertQ x (fun j ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) k : ℝ) : ℂ) *
            Complex.exp (Complex.I * k * θ) by ext ω; rw [pertDelta_def]]
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have hξk : StronglyMeasurable[genFiltration ξ hξ n] (fun ω ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) :=
      ((measurable_coord_genFiltration hξ hk').div_const _).stronglyMeasurable
    exact (Complex.continuous_ofReal.comp_stronglyMeasurable (hξk.mul (hq_sm k hk'))).mul
      stronglyMeasurable_const
  · simp only [pertDelta_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inv_mul_eq_div]

/-! ### Section 4: Split Azuma Helper and Repaired `\label{lem:applyAzuma}` -/

/-- General split two-sided Azuma-Hoeffding tail bound for sums
`∑ k ∈ Finset.range n, c * ξ k ω * q k ω * a k` where `q k` is `genFiltration ξ hξ k`-strongly
measurable and bounded a.e. by `B`, `|ξ k| ≤ M` a.e. with mean zero, and `|a k| ≤ 1`. -/
theorem measureReal_abs_martingale_sum_ge_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ) (hξ : ∀ k, Measurable (ξ k))
    {q : ℕ → Ω → ℝ} (hq_meas : ∀ k, StronglyMeasurable[genFiltration ξ hξ k] (q k))
    {n : ℕ} (c : ℝ) {M B : ℝ}
    (hM : ∀ k < n, ∀ᵐ ω ∂μ, |ξ k ω| ≤ M)
    (hmean : ∀ k < n, ∫ ω, ξ k ω ∂μ = 0)
    (hq_bdd : ∀ k < n, ∀ᵐ ω ∂μ, |q k ω| ≤ B)
    (a : ℕ → ℝ) (ha : ∀ k < n, |a k| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ k ∈ Finset.range n, c * ξ k ω * q k ω * a k|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * n * (|c| * M * B) ^ 2)) := by
  have : IsProbabilityMeasure μ := hξ_indep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.range_zero, Finset.sum_empty, abs_zero, Nat.cast_zero, mul_zero,
      zero_mul, div_zero, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  have hM0 : 0 ≤ M := by obtain ⟨_, h⟩ := (hM 0 hn).exists; exact le_trans (abs_nonneg _) h
  have hB0 : 0 ≤ B := by obtain ⟨_, h⟩ := (hq_bdd 0 hn).exists; exact le_trans (abs_nonneg _) h
  let ℱA : Filtration ℕ mΩ :=
    { seq := fun k ↦ genFiltration ξ hξ (k + 1)
      mono' := fun _ _ hij ↦ (genFiltration ξ hξ).mono (Nat.add_le_add_right hij 1)
      le' := fun k ↦ (genFiltration ξ hξ).le (k + 1) }
  let Y : ℕ → Ω → ℝ := fun k ω ↦ c * ξ k ω * q k ω * a k
  let b : ℕ → ℝ≥0 := fun _ ↦ ⟨|c| * M * B, by positivity⟩
  have h_adapted : StronglyAdapted ℱA Y := fun k ↦ by
    have hξk : StronglyMeasurable[ℱA k] (ξ k) :=
      (measurable_coord_genFiltration hξ (Nat.lt_succ_self k)).stronglyMeasurable
    have hqk : StronglyMeasurable[ℱA k] (q k) :=
      (hq_meas k).mono ((genFiltration ξ hξ).mono (Nat.le_succ k))
    exact ((stronglyMeasurable_const.mul hξk).mul hqk).mul stronglyMeasurable_const
  have hbound : ∀ i < n, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ) := fun i hi ↦ by
    filter_upwards [hM i hi, hq_bdd i hi] with ω hωM hωq
    simp only [Y, b, abs_mul]
    calc
      |c| * |ξ i ω| * |q i ω| * |a i| ≤ |c| * M * B * 1 := by gcongr; exact ha i hi
      _ = |c| * M * B := mul_one _
  have hmean0 : ∫ ω, Y 0 ω ∂μ = 0 := by
    have hX0 : StronglyMeasurable[genFiltration ξ hξ 0] (fun ω ↦ c * q 0 ω * a 0) :=
      (stronglyMeasurable_const.mul (hq_meas 0)).mul stronglyMeasurable_const
    have hB0' : ∀ᵐ ω ∂μ, |c * q 0 ω * a 0| ≤ |c| * B * 1 := by
      filter_upwards [hq_bdd 0 hn] with ω hωq
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hωq (abs_nonneg c)) (ha 0 hn)
        (abs_nonneg _) (mul_nonneg (abs_nonneg c) hB0)
    simpa only [Y, mul_assoc, mul_left_comm] using
      iIndepFun.integral_mul_eq_zero_of_genFiltration
        hξ_indep hξ (hM 0 hn) (hmean 0 hn) hX0 hB0'
  have hmean_step : ∀ i < n - 1, μ[Y (i + 1) | ℱA i] =ᵐ[μ] 0 := fun i hi ↦ by
    have hi1 : i + 1 < n := by omega
    have hXi : StronglyMeasurable[genFiltration ξ hξ (i + 1)]
        (fun ω ↦ c * q (i + 1) ω * a (i + 1)) :=
      (stronglyMeasurable_const.mul (hq_meas (i + 1))).mul stronglyMeasurable_const
    have hBi : ∀ᵐ ω ∂μ, |c * q (i + 1) ω * a (i + 1)| ≤ |c| * B * 1 := by
      filter_upwards [hq_bdd (i + 1) hi1] with ω hωq
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hωq (abs_nonneg c)) (ha (i + 1) hi1)
        (abs_nonneg _) (mul_nonneg (abs_nonneg c) hB0)
    simpa only [Y, ℱA, mul_assoc, mul_left_comm] using
      iIndepFun.condExp_mul_genFiltration_ae_eq_zero
        hξ_indep hξ (hM (i + 1) hi1) (hmean (i + 1) hi1) hXi hBi
  have haz :=
    TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
      (μ := μ) (ℱ := ℱA) (Y := Y) (b := b) h_adapted n hbound hmean0 hmean_step hε
  have hsum_b : 2 * ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2 = 2 * n * (|c| * M * B) ^ 2 := by
    change 2 * ∑ _i ∈ Finset.range n, (|c| * M * B) ^ 2 = 2 * n * (|c| * M * B) ^ 2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  simpa only [Y, hsum_b] using haz

private lemma rpow_azuma_denom_eq (N n : ℕ) (δ M : ℝ) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 0 < M) :
    (2 * (n : ℝ) * (|((N : ℝ) ^ (2 + δ))⁻¹| * M * (N : ℝ)) ^ 2) =
      2 * M ^ 2 * (n : ℝ) / (N : ℝ) ^ (2 * (1 + δ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrpos : 0 < (N : ℝ) ^ (2 + δ) := Real.rpow_pos_of_pos hNpos _
  have hr1pos : 0 < (N : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hNpos _
  have hc_abs : |((N : ℝ) ^ (2 + δ))⁻¹| = ((N : ℝ) ^ (2 + δ))⁻¹ :=
    abs_of_pos (inv_pos.mpr hrpos)
  have hrpow_split : (N : ℝ) ^ (2 + δ) = (N : ℝ) * (N : ℝ) ^ (1 + δ) := by
    rw [show (2 + δ : ℝ) = 1 + (1 + δ) by ring, Real.rpow_add hNpos, Real.rpow_one]
  have hrpow_sq : ((N : ℝ) ^ (1 + δ)) ^ 2 = (N : ℝ) ^ (2 * (1 + δ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
  rw [hc_abs, hrpow_split]
  have hmul : ((N : ℝ) * (N : ℝ) ^ (1 + δ))⁻¹ * M * (N : ℝ) = M / (N : ℝ) ^ (1 + δ) := by
    field_simp [hNpos.ne', hr1pos.ne']
  rw [hmul, div_pow, hrpow_sq]
  field_simp [hM.ne', hn_pos.ne', (Real.rpow_pos_of_pos hNpos (2 * (1 + δ))).ne']

/-- Repaired `\label{lem:applyAzuma}` for the complex sum `pertDelta`: splitting into real and
imaginary parts yields prefactor `4` and denominator `4 M^2 n`. -/
theorem measureReal_pertDelta_ge_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ) (hξ : ∀ k, Measurable (ξ k))
    {n N : ℕ} {x θ δ M lam : ℝ}
    (hM : ∀ k < n, ∀ᵐ ω ∂μ, |ξ k ω| ≤ M)
    (hmean : ∀ k < n, ∫ ω, ξ k ω ∂μ = 0)
    (hq_bdd : ∀ k < n, ∀ᵐ ω ∂μ,
      |realPertQ x (fun j ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) k| ≤ N)
    (hM_pos : 0 < M) (hn : 1 ≤ n) (hN : 1 ≤ N) (hlam : 0 ≤ lam) :
    μ.real {ω | lam ≤ ‖pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n‖} ≤
      4 * Real.exp (-lam ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) / (4 * M ^ 2 * n)) := by
  have : IsProbabilityMeasure μ := hξ_indep.isProbabilityMeasure
  let q : ℕ → Ω → ℝ := fun k ω ↦ realPertQ x (fun j ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) k
  let c : ℝ := ((N : ℝ) ^ (2 + δ))⁻¹
  have hq_sm : ∀ k, StronglyMeasurable[genFiltration ξ hξ k] (q k) := fun k ↦
    realPertQ_stronglyMeasurable_genFiltration ξ hξ x
      (fun _ y ↦ y / (N : ℝ) ^ (2 + δ)) (fun _ ↦ measurable_id.div_const _) k
  have hsub :
      {ω | lam ≤ ‖pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n‖} ⊆
        {ω | lam / Real.sqrt 2 ≤
            |(pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n).re|} ∪
          {ω | lam / Real.sqrt 2 ≤
            |(pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n).im|} := by
    intro ω hω
    change lam ≤ ‖pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n‖ at hω
    set z := pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hre_sq : z.re ^ 2 < (lam / Real.sqrt 2) ^ 2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ hnot.1 (abs_nonneg _) two_ne_zero
    have him_sq : z.im ^ 2 < (lam / Real.sqrt 2) ^ 2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ hnot.2 (abs_nonneg _) two_ne_zero
    have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hlam_sq : lam ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hlam hω 2
    have htwo : 2 * (lam / Real.sqrt 2) ^ 2 = lam ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    linarith
  have hre_eq : ∀ ω, (pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n).re =
      ∑ k ∈ Finset.range n, c * ξ k ω * q k ω * Real.cos ((k : ℝ) * θ) := fun ω ↦ by
    rw [pertDelta_re]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [c, q, div_eq_inv_mul]
  have him_eq : ∀ ω, (pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n).im =
      ∑ k ∈ Finset.range n, c * ξ k ω * q k ω * Real.sin ((k : ℝ) * θ) := fun ω ↦ by
    rw [pertDelta_im]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [c, q, div_eq_inv_mul]
  have hre := measureReal_abs_martingale_sum_ge_le hξ_indep hξ hq_sm c hM hmean hq_bdd
    (fun k ↦ Real.cos ((k : ℝ) * θ)) (fun k _ ↦ Real.abs_cos_le_one _)
    (div_nonneg hlam (Real.sqrt_nonneg 2))
  have him := measureReal_abs_martingale_sum_ge_le hξ_indep hξ hq_sm c hM hmean hq_bdd
    (fun k ↦ Real.sin ((k : ℝ) * θ)) (fun k _ ↦ Real.abs_sin_le_one _)
    (div_nonneg hlam (Real.sqrt_nonneg 2))
  have hexp_eq : -(lam / Real.sqrt 2) ^ 2 / (2 * (n : ℝ) * (|c| * M * (N : ℝ)) ^ 2) =
      -lam ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) / (4 * M ^ 2 * (n : ℝ)) := by
    rw [rpow_azuma_denom_eq N n δ M hN hn hM_pos, div_pow, Real.sq_sqrt (by positivity),
      div_div_eq_mul_div]
    ring
  calc
    μ.real {ω | lam ≤ ‖pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n‖}
      ≤ μ.real ({ω | lam / Real.sqrt 2 ≤
          |(pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n).re|} ∪
          {ω | lam / Real.sqrt 2 ≤
          |(pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n).im|}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | lam / Real.sqrt 2 ≤
          |(pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n).re|} +
          μ.real {ω | lam / Real.sqrt 2 ≤
          |(pertDelta x (fun k ↦ ξ k ω / (N : ℝ) ^ (2 + δ)) θ n).im|} :=
        measureReal_union_le _ _
    _ = μ.real {ω | lam / Real.sqrt 2 ≤ |∑ k ∈ Finset.range n,
          c * ξ k ω * q k ω * Real.cos ((k : ℝ) * θ)|} +
          μ.real {ω | lam / Real.sqrt 2 ≤ |∑ k ∈ Finset.range n,
          c * ξ k ω * q k ω * Real.sin ((k : ℝ) * θ)|} := by
        simp_rw [hre_eq, him_eq]
    _ ≤ 2 * Real.exp (-(lam / Real.sqrt 2) ^ 2 /
          (2 * (n : ℝ) * (|c| * M * (N : ℝ)) ^ 2)) +
          2 * Real.exp (-(lam / Real.sqrt 2) ^ 2 /
          (2 * (n : ℝ) * (|c| * M * (N : ℝ)) ^ 2)) := add_le_add hre him
    _ = 4 * Real.exp (-lam ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) / (4 * M ^ 2 * (n : ℝ))) := by
        rw [hexp_eq]; ring

/-- Repaired `\label{lem:applyAzuma}` for `|q_n - U_n|`: applying Azuma-Hoeffding directly to
the real martingale-difference sum `sin θ * (q_n - U_n)` yields prefactor `2`. -/
theorem measureReal_abs_realPertQ_sub_chebU_ge_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ) (hξ : ∀ k, Measurable (ξ k))
    {n N : ℕ} {θ δ M lam : ℝ}
    (hM : ∀ k < n, ∀ᵐ ω ∂μ, |ξ k ω| ≤ M)
    (hmean : ∀ k < n, ∫ ω, ξ k ω ∂μ = 0)
    (hq_bdd : ∀ k < n, ∀ᵐ ω ∂μ,
      |realPertQ (2 * Real.cos θ) (fun j ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) k| ≤ N)
    (hsin : 0 < Real.sin θ) (hM_pos : 0 < M) (hn : 1 ≤ n) (hN : 1 ≤ N) (hlam : 0 ≤ lam) :
    μ.real {ω | lam / Real.sin θ ≤
      |realPertQ (2 * Real.cos θ) (fun j ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) n -
        chebU (2 * Real.cos θ) n|} ≤
      2 * Real.exp (-lam ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) / (2 * M ^ 2 * n)) := by
  let q : ℕ → Ω → ℝ :=
    fun k ω ↦ realPertQ (2 * Real.cos θ) (fun j ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) k
  let c : ℝ := ((N : ℝ) ^ (2 + δ))⁻¹
  have hq_sm : ∀ k, StronglyMeasurable[genFiltration ξ hξ k] (q k) := fun k ↦
    realPertQ_stronglyMeasurable_genFiltration ξ hξ (2 * Real.cos θ)
      (fun _ y ↦ y / (N : ℝ) ^ (2 + δ)) (fun _ ↦ measurable_id.div_const _) k
  have hset_eq :
      {ω | lam / Real.sin θ ≤ |q n ω - chebU (2 * Real.cos θ) n|} =
        {ω | lam ≤ |∑ k ∈ Finset.range n,
          c * ξ k ω * q k ω * Real.sin (((n - k : ℕ) : ℝ) * θ)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hsin, mul_comm _ (Real.sin θ), ← abs_of_pos hsin, ← abs_mul,
      (sin_mul_realPertQ_sub_chebU θ (fun j ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) n).1]
    have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsum_eq :
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (ξ j ω / (N : ℝ) ^ (2 + δ)) * q j ω * Real.sin (((n - j : ℕ) : ℝ) * θ) =
          ∑ k ∈ Finset.range n, c * ξ k ω * q k ω * Real.sin (((n - k : ℕ) : ℝ) * θ) := by
      rw [hrange, Finset.sum_insert (by simp)]
      have hq0 : q 0 ω = 0 := realPertQ_zero _ _
      simp only [hq0, mul_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [c, div_eq_inv_mul]
    rw [hsum_eq]
  have haz := measureReal_abs_martingale_sum_ge_le hξ_indep hξ hq_sm c hM hmean hq_bdd
    (fun k ↦ Real.sin (((n - k : ℕ) : ℝ) * θ)) (fun k _ ↦ Real.abs_sin_le_one _) hlam
  have hexp_eq : -lam ^ 2 / (2 * (n : ℝ) * (|c| * M * (N : ℝ)) ^ 2) =
      -lam ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) / (2 * M ^ 2 * (n : ℝ)) := by
    rw [rpow_azuma_denom_eq N n δ M hN hn hM_pos, div_div_eq_mul_div]
  rw [hset_eq, ← hexp_eq]
  exact haz

/-! ### Section 5: Rademacher Space and Literal `\label{lem:applyAzuma}` Counterexample -/

private noncomputable def rademacherStepMeasure : Measure Bool :=
  Measure.uniformOfFinset (Finset.univ : Finset Bool)

private lemma isProbabilityMeasure_rademacherStepMeasure :
    IsProbabilityMeasure rademacherStepMeasure := by
  refine ⟨?_⟩
  rw [rademacherStepMeasure, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_bool,
    Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private noncomputable def rademacherMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ ↦ rademacherStepMeasure)

private lemma isProbabilityMeasure_rademacherMeasure :
    IsProbabilityMeasure rademacherMeasure := by
  have : IsProbabilityMeasure rademacherStepMeasure := isProbabilityMeasure_rademacherStepMeasure
  rw [rademacherMeasure]
  infer_instance

private def rademacherVal (b : Bool) : ℝ :=
  if b then 1 else -1

private def rademacherRV (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  rademacherVal (ω k)

private lemma measurable_rademacherRV (k : ℕ) : Measurable (rademacherRV k) :=
  Measurable.of_discrete.comp (measurable_pi_apply k)

private lemma iIndepFun_rademacherRV : iIndepFun rademacherRV rademacherMeasure := by
  have : IsProbabilityMeasure rademacherStepMeasure := isProbabilityMeasure_rademacherStepMeasure
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) ↦ rademacherVal) fun _ ↦ Measurable.of_discrete

private lemma abs_rademacherRV (k : ℕ) (ω : ℕ → Bool) : |rademacherRV k ω| = 1 := by
  simp only [rademacherRV, rademacherVal]
  cases ω k <;> norm_num

private lemma integral_rademacherRV (k : ℕ) :
    ∫ ω, rademacherRV k ω ∂rademacherMeasure = 0 := by
  have : IsProbabilityMeasure rademacherStepMeasure := isProbabilityMeasure_rademacherStepMeasure
  have hmap : rademacherMeasure.map (fun ω : ℕ → Bool ↦ ω k) = rademacherStepMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherStepMeasure) k
  have hstep : rademacherStepMeasure =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false := by
    rw [rademacherStepMeasure, Measure.uniformOfFinset]
    simp
  change ∫ ω, rademacherVal ((fun ω : ℕ → Bool ↦ ω k) ω) ∂rademacherMeasure = 0
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, hmap, hstep,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [rademacherVal]

/-- Disproof of literal `\label{lem:applyAzuma}`: on symmetric Rademacher variables with `n = 2`,
`N = 2`, `M = 1`, `δ = 1`, `θ = π / 2`, and `λ = 1 / 8`, all standing hypotheses hold while
`‖δ_2‖ = |q_2 - U_2| = 1 / 8` identically (`μ.real = 1 > exp (-1 / 16)`). -/
theorem exists_counterexample_applyAzuma_literal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ξ : ℕ → Ω → ℝ) (n N : ℕ) (M δ θ lam : ℝ),
      iIndepFun ξ μ ∧ (∀ k, Measurable (ξ k)) ∧
      (∀ k, ∀ᵐ ω ∂μ, |ξ k ω| ≤ M) ∧ (∀ k, ∫ ω, ξ k ω ∂μ = 0) ∧
      0 < M ∧ 0 < δ ∧ 1 ≤ n ∧ 1 ≤ N ∧ 0 < Real.sin θ ∧ 0 < lam ∧
      (∀ k ≤ n, ∀ᵐ ω ∂μ,
        |realPertQ (2 * Real.cos θ) (fun j ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) k| ≤ N) ∧
      Real.exp (-lam ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) / (2 * M ^ 2 * n)) <
        μ.real {ω | lam ≤ ‖pertDelta (2 * Real.cos θ)
          (fun j ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) θ n‖} ∧
      Real.exp (-lam ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) / (2 * M ^ 2 * n)) <
        μ.real {ω | lam / Real.sin θ ≤
          |realPertQ (2 * Real.cos θ) (fun j ↦ ξ j ω / (N : ℝ) ^ (2 + δ)) n -
            chebU (2 * Real.cos θ) n|} := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  have hexp_val : -(1 / 8 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ (2 * (1 + (1 : ℝ))) /
      (2 * 1 ^ 2 * ((2 : ℕ) : ℝ)) = -1 / 16 := by
    norm_num
  have hmeas_univ : rademacherMeasure.real Set.univ = 1 := by simp
  refine ⟨ℕ → Bool, inferInstance, rademacherMeasure, this, rademacherRV,
    2, 2, 1, 1, Real.pi / 2, 1 / 8, iIndepFun_rademacherRV, measurable_rademacherRV,
    fun k ↦ Filter.Eventually.of_forall fun ω ↦ by rw [abs_rademacherRV],
    integral_rademacherRV, zero_lt_one, zero_lt_one, by decide, by decide,
    by simp [Real.sin_pi_div_two], by norm_num, ?_, ?_, ?_⟩
  · have hq2 : ∀ ω : ℕ → Bool,
        realPertQ (2 * Real.cos (Real.pi / 2))
          (fun j ↦ rademacherRV j ω / ((2 : ℕ) : ℝ) ^ (2 + (1 : ℝ))) 2 =
          rademacherRV 1 ω / 8 := fun ω ↦ by
      have hpow : ((2 : ℕ) : ℝ) ^ (2 + (1 : ℝ)) = 8 := by norm_num
      simp only [Real.cos_pi_div_two, mul_zero, hpow, realPertQ_add_two, realPertQ_one,
        realPertQ_zero, zero_add, mul_one, sub_zero]
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact Filter.Eventually.of_forall fun _ ↦ by norm_num
    · exact Filter.Eventually.of_forall fun _ ↦ by norm_num
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [hq2 ω, abs_div, abs_rademacherRV]; norm_num
  · have hnorm : ∀ ω : ℕ → Bool,
        ‖pertDelta (2 * Real.cos (Real.pi / 2))
          (fun j ↦ rademacherRV j ω / ((2 : ℕ) : ℝ) ^ (2 + (1 : ℝ))) (Real.pi / 2) 2‖ =
          1 / 8 := fun ω ↦ by
      have hpow : ((2 : ℕ) : ℝ) ^ (2 + (1 : ℝ)) = 8 := by norm_num
      have hexp : Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
          Complex.I := by
        rw [Nat.cast_one, mul_one, mul_comm]; push_cast; exact Complex.exp_pi_div_two_mul_I
      rw [pertDelta_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Real.cos_pi_div_two, mul_zero, hpow, realPertQ_zero, realPertQ_one, mul_zero,
        Complex.ofReal_zero, zero_mul, zero_add, mul_one, hexp, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I, abs_div, abs_rademacherRV]
      norm_num
    have hset : {ω : ℕ → Bool | (1 / 8 : ℝ) ≤ ‖pertDelta (2 * Real.cos (Real.pi / 2))
        (fun j ↦ rademacherRV j ω / ((2 : ℕ) : ℝ) ^ (2 + (1 : ℝ))) (Real.pi / 2) 2‖} =
        Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; rw [hnorm ω]
    rw [hset, hmeas_univ, hexp_val]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  · have hdiff : ∀ ω : ℕ → Bool,
        |realPertQ (2 * Real.cos (Real.pi / 2))
          (fun j ↦ rademacherRV j ω / ((2 : ℕ) : ℝ) ^ (2 + (1 : ℝ))) 2 -
            chebU (2 * Real.cos (Real.pi / 2)) 2| = 1 / 8 := fun ω ↦ by
      have hpow : ((2 : ℕ) : ℝ) ^ (2 + (1 : ℝ)) = 8 := by norm_num
      have hU2 : chebU (0 : ℝ) 2 = 0 := by rw [chebU_add_two]; simp
      simp only [Real.cos_pi_div_two, mul_zero, hpow, realPertQ_add_two, realPertQ_one,
        realPertQ_zero, zero_add, mul_one, sub_zero, hU2, abs_div, abs_rademacherRV]
      norm_num
    have hset : {ω : ℕ → Bool | (1 / 8 : ℝ) / Real.sin (Real.pi / 2) ≤
        |realPertQ (2 * Real.cos (Real.pi / 2))
          (fun j ↦ rademacherRV j ω / ((2 : ℕ) : ℝ) ^ (2 + (1 : ℝ))) 2 -
            chebU (2 * Real.cos (Real.pi / 2)) 2|} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hdiff ω, Real.sin_pi_div_two, div_one]
    rw [hset, hmeas_univ, hexp_val]
    exact Real.exp_lt_one_iff.mpr (by norm_num)

end Papers.arxiv_2601_16311

end
