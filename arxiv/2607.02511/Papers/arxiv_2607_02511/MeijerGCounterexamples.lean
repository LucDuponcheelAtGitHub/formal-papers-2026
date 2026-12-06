module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02511.MeijerGDensity
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Explicit $q = 1$ Beta Density and Subsection 3.2 Meijer-$G$ Counterexamples

This module proves the closed-form $q = 1$ Beta evaluation of `meijerGDensity 1 ![a₀] ![b₀]`
on $(0, 1)$ under $a_0 > 0$ and $0 < b_0 - a_0$, and constructs genuine strictly-positive-density
counterexamples (built via the left-bent Mellin–Barnes contour `bentMellinInv` and differential
descent `bentMellinInv_shift_const` / `bentMellinInv_shift_step`) for the two unguarded claims in
Subsection 3.2 (Corollary 3.1 and Proposition 3.3) of `arXiv:2607.02511` under standard Lean
axioms.

## Main declarations

All declarations live in `Papers.arxiv_2607_02511`:

* `meijerGDensity_one_eq_beta`: explicit Beta evaluation of `meijerGDensity 1 ![a₀] ![b₀]` on
  $(0, 1)$ via Lerch's uniqueness theorem for $a_0 > 0$ and $0 < b_0 - a_0$.
* `cor_stieltjes_meijer_relaxation_counterexample`: strictly positive density counterexample on
  $(0, 1)$ ($q = 1$, $\mathbf{a} = (2)$, $\mathbf{b} = (1/2)$, $b_1 - a_1 = -3/2 \le 0$) with
  quotient derivative $-2 < 0$ at $x = 0$.
* `prop_stieltjes_bounds_counterexample`: strictly positive density counterexample on $(0, 1)$
  ($q = 2$, $\mathbf{a} = (3, 1/4)$, $\mathbf{b} = (1, 1)$, $\mu_0 = 3/4 \in (0, 1)$,
  $\sum (b_i - a_i) = -5/4 \le 0$) violating the upper bound at $\sigma = 1, x = 1/2$.

## Source correspondence

* Subsection 3.2, Corollary 3.1:
  `cor_stieltjes_meijer_relaxation_counterexample`.
* Subsection 3.2, Proposition 3.3:
  `prop_stieltjes_bounds_counterexample`.
* See `README.md#formalization-notes` for details and `MeijerGStieltjes.lean` for the repaired
  theorems under $0 < \sum_{i=1}^q (b_i - a_i)$.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

/-- Closed-form Beta evaluation of `meijerGDensity 1 ![a₀] ![b₀]` on $(0, 1)$ when $a_0 > 0$
and $0 < b_0 - a_0$, proved via `integral_exp_neg_mul_meijerGDensity`,
`Real.betaIntegral_eq_gamma_div`, and Lerch's uniqueness theorem
(`eq_of_laplace_eq_of_continuousOn`). -/
theorem meijerGDensity_one_eq_beta {a₀ b₀ : ℝ} (ha : 0 < a₀) (hab : 0 < b₀ - a₀)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    meijerGDensity 1 ![a₀] ![b₀] s =
      s ^ a₀ * (1 - s) ^ (b₀ - a₀ - 1) / Real.Gamma (b₀ - a₀) := by
  have hb : 0 < b₀ := by linarith
  have ha' : ∀ i : Fin 1, 0 < (![a₀] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr ha
  have hb' : ∀ i : Fin 1, 0 < (![b₀] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr hb
  have hsum' : 0 < ∑ i : Fin 1, ((![b₀] : Fin 1 → ℝ) i - (![a₀] : Fin 1 → ℝ) i) := by
    simpa using hab
  let f : ℝ → ℝ := fun t ↦ if 0 < t then meijerGDensity 1 ![a₀] ![b₀] (Real.exp (-t)) else 0
  let g : ℝ → ℝ := fun t ↦
    (Real.exp (-t)) ^ a₀ * (1 - Real.exp (-t)) ^ (b₀ - a₀ - 1) / Real.Gamma (b₀ - a₀)
  have hexp_mem : ∀ {t : ℝ}, 0 < t → Real.exp (-t) ∈ Ioo (0 : ℝ) 1 := fun ht ↦
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  have hf_cont : ContinuousOn f (Ioi 0) :=
    ((meijerGDensity_continuousOn_Ioo ha' hb').comp (Continuous.continuousOn (by fun_prop))
      fun t ht ↦ hexp_mem ht).congr fun t ht ↦ by simp [f, mem_Ioi.mp ht]
  have hg_cont : ContinuousOn g (Ioi 0) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (Real.exp (-t)) ^ a₀) (Ioi 0) :=
      (Continuous.continuousOn (by fun_prop)).rpow_const fun t _ ↦ Or.inl (Real.exp_pos _).ne'
    have h2 : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ (b₀ - a₀ - 1)) (Ioi 0) :=
      (Continuous.continuousOn (by fun_prop)).rpow_const fun t ht ↦
        Or.inl (sub_pos.mpr (hexp_mem ht).2).ne'
    exact (h1.mul h2).div_const _
  have hf_int : IntegrableOn (fun t ↦ Real.exp (-((1 : ℝ) * t)) * f t) (Ioi 0) :=
    ((integrable_exp_neg_mul_meijerGDensity ha' hb' hsum' (μ := 1)
      zero_lt_one).integrableOn (s := Ioi 0)).congr_fun
      (fun t _ ↦ by dsimp only [f]; rw [show -((1 : ℝ) * t) = -1 * t by ring]) measurableSet_Ioi
  have hg_lap : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun t ↦ Real.exp (-(r * t)) * g t) (Ioi 0) ∧
        ∫ t in Ioi 0, Real.exp (-(r * t)) * g t = Real.Gamma (a₀ + r) / Real.Gamma (b₀ + r) := by
    intro r hr
    have hβ_pos : 0 < b₀ - a₀ := by linarith
    have hαr : 0 < a₀ + r := by linarith
    let ψ : ℝ → ℝ := fun u ↦ u ^ (a₀ + r - 1) * (1 - u) ^ (b₀ - a₀ - 1) / Real.Gamma (b₀ - a₀)
    have hψ_int : IntegrableOn ψ (Ioo (0 : ℝ) 1) := by
      have hl := Real.lintegral_beta_eq_gamma_div hαr hβ_pos
      have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (a₀ + r - 1) * (1 - u) ^ (b₀ - a₀ - 1))
          (Ioo (0 : ℝ) 1) := by
        refine ⟨((measurable_id.pow_const _).mul
          ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hae : (fun u : ℝ ↦ ‖u ^ (a₀ + r - 1) * (1 - u) ^ (b₀ - a₀ - 1)‖ₑ) =ᵐ[
            volume.restrict (Ioo (0 : ℝ) 1)]
            fun u : ℝ ↦ ENNReal.ofReal (u ^ (a₀ + r - 1) * (1 - u) ^ (b₀ - a₀ - 1)) :=
          (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
            dsimp only
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
              (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))]
        rw [lintegral_congr_ae hae, hl]; exact ENNReal.ofReal_lt_top
      exact h1.div_const _
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-t)) (Ioi 0) t := fun t _ ↦ by
      simpa using ((hasDerivAt_neg t).exp).hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) :=
      fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)
    have himg : (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext u; simp only [mem_image, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ hexp_mem ht,
        fun ⟨hu0, hu1⟩ ↦ ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), by
          rw [neg_neg, Real.exp_log hu0]⟩⟩
    have hsubst : ∀ t ∈ Ioi (0 : ℝ),
        |-Real.exp (-t)| • ψ (Real.exp (-t)) = Real.exp (-(r * t)) * g t := fun t _ ↦ by
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
      rw [abs_neg, abs_of_pos hexp_pos, smul_eq_mul]
      dsimp only [ψ, g]
      have hpow : Real.exp (-t) * (Real.exp (-t)) ^ (a₀ + r - 1) =
          Real.exp (-(r * t)) * (Real.exp (-t)) ^ a₀ := by
        rw [show Real.exp (-t) * (Real.exp (-t)) ^ (a₀ + r - 1) =
            (Real.exp (-t)) ^ (1 : ℝ) * (Real.exp (-t)) ^ (a₀ + r - 1) by rw [Real.rpow_one],
          ← Real.rpow_add hexp_pos, show 1 + (a₀ + r - 1) = r + a₀ by ring,
          Real.rpow_add hexp_pos, Real.rpow_def_of_pos hexp_pos r, Real.log_exp]; congr 2; ring
      rw [mul_div_assoc', ← mul_assoc, hpow]; ring
    rw [← himg] at hψ_int
    refine ⟨((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hderiv hinj _).mp hψ_int).congr_fun hsubst measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi hsubst,
      ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj, himg]
    dsimp only [ψ]
    rw [integral_div, Real.betaIntegral_eq_gamma_div hαr hβ_pos,
      show a₀ + r + (b₀ - a₀) = b₀ + r by ring]
    field_simp [(Real.Gamma_pos_of_pos hβ_pos).ne']
  have hlap : ∀ r : ℝ, 1 ≤ r →
      ∫ t in Ioi 0, Real.exp (-(r * t)) * f t = ∫ t in Ioi 0, Real.exp (-(r * t)) * g t := by
    intro r hr; have hr_pos : 0 < r := by linarith
    have hf_full : ∫ t in Ioi 0, Real.exp (-(r * t)) * f t =
        ∫ t : ℝ, Real.exp (-r * t) * f t := by
      rw [show (fun t : ℝ ↦ Real.exp (-(r * t)) * f t) = fun t ↦ Real.exp (-r * t) * f t from
        funext fun t ↦ by rw [neg_mul]]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        simp only [mem_Ioi] at ht; simp [f, ht]
    have hf_val := integral_exp_neg_mul_meijerGDensity ha' hb' hsum' hr_pos
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at hf_val
    rw [hf_full, ← hf_val, (hg_lap hr_pos).2]
  have heq := _root_.eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int (hg_lap zero_lt_one).1
    hlap
  have ht_pos : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs.1 hs.2)
  have hres := heq ht_pos
  simp only [f, g, ht_pos, ↓reduceIte, neg_neg, Real.exp_log hs.1] at hres
  exact hres

private theorem summable_generalized_add_one {q : ℕ} (a : Fin (q + 1) → ℝ)
    {b : Fin q → ℝ} (hb : ∀ j : Fin q, 0 < b j) {x : ℝ} (hx : |x| < 1) :
    Summable (fun m : ℕ ↦ Hypergeometric.generalizedCoeff a b x m) := by
  let aC : Fin (q + 1) → ℂ := fun i ↦ (a i : ℂ)
  let bC : Fin q → ℂ := fun j ↦ (b j : ℂ)
  have hnr : Hypergeometric.NonResonantLower bC := by
    rw [Hypergeometric.nonResonantLower_iff]; intro j m hzero
    exact (add_pos_of_pos_of_nonneg (hb j) (Nat.cast_nonneg m)).ne'
      (Complex.ofReal_eq_zero.mp (by simpa [bC] using hzero))
  exact Complex.summable_ofReal.mp ((Hypergeometric.summable_generalizedCoeff_of_norm_lt_one le_rfl
    aC hnr (z := (x : ℂ)) (by simpa using hx)).congr fun k ↦
      (Hypergeometric.map_generalizedCoeff (algebraMap ℝ ℂ) a b x k).symm)

private theorem ascPochhammer_eval_pos {u : ℝ} (hu : 0 < u) (m : ℕ) :
    0 < (_root_.ascPochhammer ℝ m).eval u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [_root_.ascPochhammer_succ_eval]
    exact mul_pos ih (add_pos_of_pos_of_nonneg hu (Nat.cast_nonneg m))

private theorem generalized_neg_zero_eval {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) :
    Hypergeometric.generalized a b (-0) = 1 := by
  simp only [neg_zero, Hypergeometric.generalized_def]
  exact (tsum_eq_single 0 fun m hm ↦ by
    simp [Hypergeometric.generalizedCoeff_def, zero_pow hm]).trans
    (by simp [Hypergeometric.generalizedCoeff_def])

private theorem hasDerivAt_generalized_neg_zero {q : ℕ} {a : Fin (q + 1) → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i : Fin (q + 1), 0 < a i) (hb : ∀ j : Fin q, 0 < b j) :
    HasDerivAt (fun t : ℝ ↦ Hypergeometric.generalized a b (-t))
      (-((∏ i : Fin (q + 1), a i) / ∏ j : Fin q, b j)) 0 := by
  let d₀ : ℝ := (∏ i : Fin (q + 1), a i) / ∏ j : Fin q, b j
  let f : ℝ → ℝ := fun t ↦ Hypergeometric.generalized a b (-t)
  have hf0 : f 0 = 1 := generalized_neg_zero_eval a b
  have hcoeff_nn : ∀ {u : ℝ}, 0 ≤ u → ∀ m : ℕ, 0 ≤ Hypergeometric.generalizedCoeff a b u m :=
    fun hu m ↦ by
      rw [Hypergeometric.generalizedCoeff_def]
      exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦
        (ascPochhammer_eval_pos (ha i) m).le) (pow_nonneg hu m))
        (mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun j _ ↦ (ascPochhammer_eval_pos (hb j) m).le))
  have hsum_half := summable_generalized_add_one a hb (x := 1 / 2) (by norm_num)
  let C : ℝ := 4 * Hypergeometric.generalized a b (1 / 2)
  have hbound : ∀ t : ℝ, |t| ≤ 1 / 2 → |f t - (f 0 + t * (-d₀))| ≤ C * t ^ 2 := by
    intro t ht
    have hsum_t := summable_generalized_add_one a hb (x := -t) (by rw [abs_neg]; linarith)
    have hsplit : f t = (Hypergeometric.generalizedCoeff a b (-t) 0 +
          Hypergeometric.generalizedCoeff a b (-t) 1) +
        ∑' k : ℕ, Hypergeometric.generalizedCoeff a b (-t) (k + 2) := by
      dsimp only [f]; rw [Hypergeometric.generalized_def, ← hsum_t.sum_add_tsum_nat_add 2,
        Finset.sum_range_succ, Finset.sum_range_one]
    have hc1 : Hypergeometric.generalizedCoeff a b (-t) 1 = -d₀ * t := by
      simp only [Hypergeometric.generalizedCoeff_def, _root_.ascPochhammer_one, Polynomial.eval_X,
        pow_one, Nat.factorial_one, Nat.cast_one, one_mul]
      dsimp only [d₀]; ring
    have hterm_le : ∀ k : ℕ, ‖Hypergeometric.generalizedCoeff a b (-t) (k + 2)‖ ≤
        4 * t ^ 2 * Hypergeometric.generalizedCoeff a b (1 / 2) (k + 2) := by
      intro k
      have hfac : ∀ u : ℝ, Hypergeometric.generalizedCoeff a b u (k + 2) =
          u ^ (k + 2) * Hypergeometric.generalizedCoeff a b 1 (k + 2) := fun u ↦ by
        simp only [Hypergeometric.generalizedCoeff_def, one_pow, mul_one]; ring
      rw [hfac (-t), hfac (1 / 2), Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
        abs_of_nonneg (hcoeff_nn zero_le_one (k + 2))]
      have hp : |t| ^ (k + 2) ≤ 4 * t ^ 2 * (1 / 2 : ℝ) ^ (k + 2) := by
        rw [pow_add, pow_add, sq_abs, mul_comm (|t| ^ k)]
        calc t ^ 2 * |t| ^ k ≤ t ^ 2 * (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht k) (sq_nonneg t)
          _ = 4 * t ^ 2 * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2) := by norm_num; ring
      exact (mul_le_mul_of_nonneg_right hp (hcoeff_nn zero_le_one (k + 2))).trans_eq (by ring)
    have htail_le : ∑' k : ℕ, Hypergeometric.generalizedCoeff a b (1 / 2) (k + 2) ≤
        Hypergeometric.generalized a b (1 / 2) := by
      rw [Hypergeometric.generalized_def, ← hsum_half.sum_add_tsum_nat_add 2]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun m _ ↦ hcoeff_nn (by norm_num) m)
    rw [show f t - (f 0 + t * (-d₀)) =
        ∑' k : ℕ, Hypergeometric.generalizedCoeff a b (-t) (k + 2) by
      rw [hsplit, hf0, hc1]; simp; ring, ← Real.norm_eq_abs]
    calc ‖∑' k : ℕ, Hypergeometric.generalizedCoeff a b (-t) (k + 2)‖
        ≤ ∑' k : ℕ, ‖Hypergeometric.generalizedCoeff a b (-t) (k + 2)‖ :=
          norm_tsum_le_tsum_norm ((summable_nat_add_iff 2).mpr hsum_t).norm
      _ ≤ ∑' k : ℕ, 4 * t ^ 2 * Hypergeometric.generalizedCoeff a b (1 / 2) (k + 2) :=
          Summable.tsum_le_tsum hterm_le ((summable_nat_add_iff 2).mpr hsum_t).norm
            (((summable_nat_add_iff 2).mpr hsum_half).mul_left (4 * t ^ 2))
      _ = 4 * t ^ 2 * ∑' k : ℕ, Hypergeometric.generalizedCoeff a b (1 / 2) (k + 2) :=
          tsum_mul_left
      _ ≤ C * t ^ 2 := by
          dsimp only [C]; rw [mul_comm (4 * t ^ 2), mul_comm 4 _]; nlinarith [sq_nonneg t]
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((continuous_abs.const_mul C).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left nhdsWithin_le_nhds)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with t ht ht0
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ht0' : t ≠ 0 := ht0
  rw [zero_add, smul_eq_mul, show t⁻¹ * (f t - f 0) - (-d₀) =
      t⁻¹ * (f t - (f 0 + t * (-d₀))) by field_simp [ht0']; ring,
    Real.norm_eq_abs, abs_mul, abs_inv]
  calc |t|⁻¹ * |f t - (f 0 + t * (-d₀))| ≤ |t|⁻¹ * (C * t ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound t ht.le) (by positivity)
    _ = C * |t| := by rw [← sq_abs, sq]; field_simp [abs_ne_zero.mpr ht0]

/-- **Genuine positive-density counterexample for Corollary 3.1**:
for $q = 1$, $\mathbf{a} = (2)$, $\mathbf{b} = (1/2)$ ($b_1 - a_1 = -3/2 \le 0$), $\sigma = 1$,
$\delta = 1$, and $x = 0$, the left-bent Mellin–Barnes contour density is strictly positive and
explicit on $(0, 1)$,
$$\rho_{(2), (1/2)}(s) = \frac{3}{4\sqrt{\pi}}\,s^2 (1 - s)^{-5/2} > 0,$$
yet $-\mathrm{sgn}(1)\,\partial_x [{}_2F_1(1, 3; 3/2; -x) / {}_2F_1(1, 2; 1/2; -x)]|_{x=0} = -2 < 0$
(the Mellin integral $\int_0^1 s^r \rho_{(2), (1/2)}(s)\,\frac{\mathrm{d}s}{s}$ diverges at
$s = 1$ because $b_1 - a_1 \le 0$). -/
theorem cor_stieltjes_meijer_relaxation_counterexample :
    (∀ i : Fin 1, 0 < (![2] : Fin 1 → ℝ) i ∧ 0 < (![1 / 2] : Fin 1 → ℝ) i) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, meijerGDensity 1 ![2] ![1 / 2] s =
        (3 / (4 * Real.sqrt Real.pi)) * s ^ 2 * (1 - s) ^ (-(5 / 2 : ℝ))) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < meijerGDensity 1 ![2] ![1 / 2] s) ∧
      -sgn (1 : ℝ) * deriv (fun t : ℝ ↦
        Hypergeometric.generalized (![1, 3] : Fin 2 → ℝ) (![3 / 2] : Fin 1 → ℝ) (-t) /
          Hypergeometric.generalized (![1, 2] : Fin 2 → ℝ) (![1 / 2] : Fin 1 → ℝ) (-t)) 0 =
        -(2 : ℝ) := by
  have ha0 : ∀ i : Fin 1, 0 < (![2] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr (by norm_num)
  have hb0 : ∀ i : Fin 1, 0 < (![9 / 2] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr (by norm_num)
  let F₀ : ℂ → ℂ := meijerGMellinKernel 1 ![2] ![9 / 2]
  have hbase : Set.EqOn (fun t : ℝ ↦ t ^ (2 : ℝ) * (1 - t) ^ (3 / 2 : ℝ) *
      (Real.Gamma (5 / 2))⁻¹) (bentMellinInv F₀) (Ioo (0 : ℝ) 1) := fun s hs ↦ by
    have hb_eq := meijerGDensity_one_eq_beta (a₀ := 2) (b₀ := 9 / 2) (by norm_num) (by norm_num) hs
    rw [meijerGDensity_eq_of_mem_Ioo hs] at hb_eq
    dsimp only [F₀]; rw [hb_eq]; norm_num [div_eq_mul_inv]
  have h1 := bentMellinInv_shift_const (meijerGMellinKernel_continuous_bent ha0 hb0)
    (meijerGMellinKernel_bent_poly_bound ha0 hb0) hbase
  have h2 := bentMellinInv_shift_const h1.1 h1.2.1 h1.2.2
  have h3 := bentMellinInv_shift_const h2.1 h2.2.1 h2.2.2
  have h4 := bentMellinInv_shift_const h3.1 h3.2.1 h3.2.2
  have hΓ52 : Real.Gamma (5 / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hρ_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, meijerGDensity 1 ![2] ![1 / 2] s =
      (3 / (4 * Real.sqrt Real.pi)) * s ^ 2 * (1 - s) ^ (-(5 / 2 : ℝ)) := by
    intro s hs
    have hker : bentMellinInv (fun z : ℂ ↦
        (((2 + (3 / 2 - 1 - 1 - 1 : ℝ) : ℝ) : ℂ) + z) *
          ((((2 + (3 / 2 - 1 - 1 : ℝ) : ℝ) : ℂ) + z) *
            ((((2 + (3 / 2 - 1 : ℝ) : ℝ) : ℂ) + z) *
              ((((2 + (3 / 2 : ℝ) : ℝ) : ℂ) + z) * F₀ z)))) s =
        meijerGDensity 1 ![2] ![1 / 2] s := by
      rw [meijerGDensity_eq_of_mem_Ioo hs]; refine bentMellinInv_congr s fun τ ↦ ?_
      set z : ℂ := ((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I
      have h12 : ((1 / 2 : ℝ) : ℂ) + z ≠ 0 := add_bentContour_ne_zero (by norm_num) τ
      have h32 : ((3 / 2 : ℝ) : ℂ) + z ≠ 0 := add_bentContour_ne_zero (by norm_num) τ
      have h52 : ((5 / 2 : ℝ) : ℂ) + z ≠ 0 := add_bentContour_ne_zero (by norm_num) τ
      have h72 : ((7 / 2 : ℝ) : ℂ) + z ≠ 0 := add_bentContour_ne_zero (by norm_num) τ
      have hg12 : Complex.Gamma (((1 / 2 : ℝ) : ℂ) + z) ≠ 0 :=
        gamma_add_bentContour_ne_zero (by norm_num) τ
      have hΓ32 : Complex.Gamma (((3 / 2 : ℝ) : ℂ) + z) =
          (((1 / 2 : ℝ) : ℂ) + z) * Complex.Gamma (((1 / 2 : ℝ) : ℂ) + z) := by
        rw [show ((3 / 2 : ℝ) : ℂ) + z = (((1 / 2 : ℝ) : ℂ) + z) + 1 by push_cast; ring,
          Complex.Gamma_add_one _ h12]
      have hΓ52' : Complex.Gamma (((5 / 2 : ℝ) : ℂ) + z) =
          (((3 / 2 : ℝ) : ℂ) + z) * Complex.Gamma (((3 / 2 : ℝ) : ℂ) + z) := by
        rw [show ((5 / 2 : ℝ) : ℂ) + z = (((3 / 2 : ℝ) : ℂ) + z) + 1 by push_cast; ring,
          Complex.Gamma_add_one _ h32]
      have hΓ72 : Complex.Gamma (((7 / 2 : ℝ) : ℂ) + z) =
          (((5 / 2 : ℝ) : ℂ) + z) * Complex.Gamma (((5 / 2 : ℝ) : ℂ) + z) := by
        rw [show ((7 / 2 : ℝ) : ℂ) + z = (((5 / 2 : ℝ) : ℂ) + z) + 1 by push_cast; ring,
          Complex.Gamma_add_one _ h52]
      have hΓ92 : Complex.Gamma ((9 : ℂ) / 2 + z) =
          (((7 / 2 : ℝ) : ℂ) + z) * Complex.Gamma (((7 / 2 : ℝ) : ℂ) + z) := by
        rw [show (9 : ℂ) / 2 + z = (((7 / 2 : ℝ) : ℂ) + z) + 1 by push_cast; ring,
          Complex.Gamma_add_one _ h72]
      dsimp only [F₀]
      simp only [meijerGMellinKernel_apply, Fin.prod_univ_one, Matrix.cons_val_zero,
        Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one]
      rw [hΓ92, hΓ72, hΓ52', hΓ32,
        show (1 : ℂ) / 2 + z = ((1 / 2 : ℝ) : ℂ) + z by push_cast; ring,
        show ((2 + (3 / 2 - 1 - 1 - 1 : ℝ) : ℝ) : ℂ) + z = ((1 / 2 : ℝ) : ℂ) + z by
          push_cast; norm_num,
        show ((2 + (3 / 2 - 1 - 1 : ℝ) : ℝ) : ℂ) + z = ((3 / 2 : ℝ) : ℂ) + z by
          push_cast; norm_num,
        show ((2 + (3 / 2 - 1 : ℝ) : ℝ) : ℂ) + z = ((5 / 2 : ℝ) : ℂ) + z by push_cast; norm_num,
        show ((2 + (3 / 2 : ℝ) : ℝ) : ℂ) + z = ((7 / 2 : ℝ) : ℂ) + z by push_cast; norm_num]
      field_simp [h12, h32, h52, h72, hg12]
    have hs4 := h4.2.2 hs; dsimp only at hs4; rw [Real.rpow_two] at hs4
    rw [← hker, ← hs4, hΓ52]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    norm_num; field_simp [hpi]; ring
  have hρ_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < meijerGDensity 1 ![2] ![1 / 2] s := fun s hs ↦ by
    rw [hρ_eq s hs]
    exact mul_pos (mul_pos (div_pos (by norm_num) (mul_pos (by norm_num)
      (Real.sqrt_pos.mpr Real.pi_pos))) (sq_pos_of_pos hs.1))
      (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)
  refine ⟨Fin.forall_fin_one.mpr (by norm_num), hρ_eq, hρ_pos, ?_⟩
  have hnum : HasDerivAt (fun t : ℝ ↦
      Hypergeometric.generalized (![1, 3] : Fin 2 → ℝ) (![3 / 2] : Fin 1 → ℝ) (-t)) (-2) 0 := by
    convert hasDerivAt_generalized_neg_zero (a := (![1, 3] : Fin 2 → ℝ))
      (b := (![3 / 2] : Fin 1 → ℝ)) (fun i ↦ by fin_cases i <;> norm_num)
      (Fin.forall_fin_one.mpr (by norm_num)) using 1
    simp [Fin.prod_univ_succ]
  have hden : HasDerivAt (fun t : ℝ ↦
      Hypergeometric.generalized (![1, 2] : Fin 2 → ℝ) (![1 / 2] : Fin 1 → ℝ) (-t)) (-4) 0 := by
    convert hasDerivAt_generalized_neg_zero (a := (![1, 2] : Fin 2 → ℝ))
      (b := (![1 / 2] : Fin 1 → ℝ)) (fun i ↦ by fin_cases i <;> norm_num)
      (Fin.forall_fin_one.mpr (by norm_num)) using 1
    simp [Fin.prod_univ_succ]; norm_num
  rw [(hnum.fun_div hden (by rw [generalized_neg_zero_eval]; norm_num)).deriv,
    generalized_neg_zero_eval, generalized_neg_zero_eval, sgn_of_pos zero_lt_one]
  norm_num

private theorem ascPochhammer_eval_eq_gamma_div_real {u : ℝ} (hu : 0 < u) (m : ℕ) :
    (_root_.ascPochhammer ℝ m).eval u = Real.Gamma (u + m) / Real.Gamma u := by
  induction m with
  | zero => simp [(Real.Gamma_pos_of_pos hu).ne']
  | succ m ih =>
    rw [_root_.ascPochhammer_succ_eval, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity), mul_div_assoc, mul_comm (u + m)]

private theorem generalized_prop33_closed_form {x : ℝ} (hx : |x| < 1) :
    Hypergeometric.generalized (![1, 3, 1 / 4] : Fin 3 → ℝ) (![1, 1] : Fin 2 → ℝ) (-x) =
      (1 + x) ^ (-(9 / 4 : ℝ)) * (1 + (3 / 2 : ℝ) * x + (21 / 32 : ℝ) * x ^ 2) := by
  have habs : |-x| < 1 := by rwa [abs_neg]
  have hsum := ((Real.hasSum_negBinom_of_abs_lt_one (a := 1 / 4) (by norm_num) habs).mul_left
    (21 / 32 : ℝ) |>.add ((Real.hasSum_negBinom_of_abs_lt_one (a := 5 / 4) (by norm_num)
      habs).mul_left (3 / 16 : ℝ))).add
    ((Real.hasSum_negBinom_of_abs_lt_one (a := 9 / 4) (by norm_num) habs).mul_left (5 / 32 : ℝ))
  rw [show 1 - (-x) = 1 + x by ring] at hsum
  have hterm : ∀ m : ℕ, Hypergeometric.generalizedCoeff (![1, 3, 1 / 4] : Fin 3 → ℝ)
        (![1, 1] : Fin 2 → ℝ) (-x) m =
      (21 / 32 : ℝ) * (Real.Gamma (1 / 4 + m) / (Real.Gamma (1 / 4) * (Nat.factorial m : ℝ)) *
          (-x) ^ m) +
        (3 / 16 : ℝ) * (Real.Gamma (5 / 4 + m) / (Real.Gamma (5 / 4) * (Nat.factorial m : ℝ)) *
          (-x) ^ m) +
        (5 / 32 : ℝ) * (Real.Gamma (9 / 4 + m) / (Real.Gamma (9 / 4) * (Nat.factorial m : ℝ)) *
          (-x) ^ m) := by
    intro m
    have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h14ne : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hev1 : (_root_.ascPochhammer ℝ m).eval 1 = (Nat.factorial m : ℝ) := by
      rw [ascPochhammer_eval_eq_gamma_div_real zero_lt_one m, Real.Gamma_one, div_one, add_comm,
        Real.Gamma_nat_eq_factorial]
    have hev3 : (_root_.ascPochhammer ℝ m).eval 3 =
        ((m : ℝ) + 1) * ((m : ℝ) + 2) * (Nat.factorial m : ℝ) / 2 := by
      rw [ascPochhammer_eval_eq_gamma_div_real (by norm_num : (0 : ℝ) < 3) m,
        show (3 : ℝ) + m = (2 + m) + 1 by ring, Real.Gamma_add_one (by positivity),
        show (2 : ℝ) + m = (1 + m) + 1 by ring, Real.Gamma_add_one (by positivity),
        show (1 : ℝ) + m = m + 1 by ring, Real.Gamma_nat_eq_factorial,
        show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]; ring
    have h54' : Real.Gamma (5 / 4) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have h94' : Real.Gamma (9 / 4) = (5 / 4 : ℝ) * Real.Gamma (5 / 4) := by
      rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have h54m : Real.Gamma (5 / 4 + m) = (1 / 4 + m) * Real.Gamma (1 / 4 + m) := by
      rw [show (5 / 4 : ℝ) + m = (1 / 4 + m) + 1 by ring, Real.Gamma_add_one (by positivity)]
    have h94m : Real.Gamma (9 / 4 + m) = (5 / 4 + m) * Real.Gamma (5 / 4 + m) := by
      rw [show (9 / 4 : ℝ) + m = (5 / 4 + m) + 1 by ring, Real.Gamma_add_one (by positivity)]
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    rw [hev1, hev3, ascPochhammer_eval_eq_gamma_div_real (by norm_num : (0 : ℝ) < 1 / 4) m,
      h94m, h54m, h94', h54']
    field_simp [hfac, h14ne]; ring
  rw [Hypergeometric.generalized_def, (hsum.congr_fun fun m ↦ hterm m).tsum_eq]
  have h1x : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  have hp1 : (1 + x) ^ (-(1 / 4 : ℝ)) = (1 + x) ^ (-(9 / 4 : ℝ)) * (1 + x) ^ 2 := by
    rw [← Real.rpow_natCast (1 + x) 2, ← Real.rpow_add h1x]; norm_num
  have hp2 : (1 + x) ^ (-(5 / 4 : ℝ)) = (1 + x) ^ (-(9 / 4 : ℝ)) * (1 + x) := by
    calc (1 + x) ^ (-(5 / 4 : ℝ)) = (1 + x) ^ (-(9 / 4 : ℝ) + 1) := by norm_num
      _ = (1 + x) ^ (-(9 / 4 : ℝ)) * (1 + x) := by rw [Real.rpow_add h1x, Real.rpow_one]
  rw [hp1, hp2]; ring

/-- **Genuine positive-density counterexample for Proposition 3.3 (Meijer-$G$ branch)**:
for $q = 2$, $\mathbf{a} = (3, 1/4)$, $\mathbf{b} = (1, 1)$ ($\sum (b_i - a_i) = -5/4 \le 0$),
$\mu_0 = 3/4 \in (0, 1)$, $\sigma = 1$, and $x = 1/2$, the left-bent Mellin–Barnes contour
density is explicit and strictly positive everywhere on $(0, 1)$,
$$\rho_{(3, 1/4), (1, 1)}(s) = \frac{s^{1/4} (1 - s)^{-9/4}}{\Gamma(3/4)}
  \left(2(1 - s)^2 - \frac{3}{4}(1 - s) + \frac{1}{4}\left(\frac{1}{4} + s\right)\right) > 0,$$
yet the asserted upper bound fails strictly:
$$(1 - \mu_0) + \mu_0 (1 + x)^{-\sigma} = \frac{3}{4} <
  {}_3F_2\left(1, 3, \frac{1}{4}; 1, 1; -\frac{1}{2}\right).$$ -/
theorem prop_stieltjes_bounds_counterexample :
    (∀ i : Fin 2, 0 < (![3, 1 / 4] : Fin 2 → ℝ) i ∧ 0 < (![1, 1] : Fin 2 → ℝ) i) ∧
      (∏ i : Fin 2, (![3, 1 / 4] : Fin 2 → ℝ) i / (![1, 1] : Fin 2 → ℝ) i) = 3 / 4 ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, meijerGDensity 2 ![3, 1 / 4] ![1, 1] s =
        (s ^ (1 / 4 : ℝ) * (1 - s) ^ (-(9 / 4 : ℝ)) / Real.Gamma (3 / 4)) *
          (2 * (1 - s) ^ 2 - (3 / 4) * (1 - s) + (1 / 4) * (1 / 4 + s))) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < meijerGDensity 2 ![3, 1 / 4] ![1, 1] s) ∧
      (1 - (3 / 4 : ℝ)) + (3 / 4 : ℝ) * (1 + (1 / 2 : ℝ)) ^ (-(1 : ℝ)) = 3 / 4 ∧
      (3 / 4 : ℝ) < Hypergeometric.generalized (![1, 3, 1 / 4] : Fin 3 → ℝ)
        (![1, 1] : Fin 2 → ℝ) (-(1 / 2 : ℝ)) := by
  have ha0 : ∀ i : Fin 1, 0 < (![1 / 4] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr (by norm_num)
  have hb0 : ∀ i : Fin 1, 0 < (![4] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr (by norm_num)
  let F₀ : ℂ → ℂ := meijerGMellinKernel 1 ![1 / 4] ![4]
  have hbase : Set.EqOn (fun t : ℝ ↦ t ^ (1 / 4 : ℝ) * (1 - t) ^ (11 / 4 : ℝ) *
      (Real.Gamma (15 / 4))⁻¹) (bentMellinInv F₀) (Ioo (0 : ℝ) 1) := fun s hs ↦ by
    have hb_eq := meijerGDensity_one_eq_beta (a₀ := 1 / 4) (b₀ := 4) (by norm_num) (by norm_num) hs
    rw [meijerGDensity_eq_of_mem_Ioo hs] at hb_eq
    dsimp only [F₀]; rw [hb_eq]; norm_num [div_eq_mul_inv]
  have h1 := bentMellinInv_shift_const (meijerGMellinKernel_continuous_bent ha0 hb0)
    (meijerGMellinKernel_bent_poly_bound ha0 hb0) hbase
  have h2 := bentMellinInv_shift_const h1.1 h1.2.1 h1.2.2
  have h3 := bentMellinInv_shift_const h2.1 h2.2.1 h2.2.2
  have hΓ154 : Real.Gamma (15 / 4) = (231 / 64 : ℝ) * Real.Gamma (3 / 4) := by
    rw [show (15 / 4 : ℝ) = 11 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (11 / 4 : ℝ) = 7 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; ring
  have hΓ34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h3' : Set.EqOn (fun t : ℝ ↦ t ^ (1 / 4 : ℝ) * (1 - t) ^ (-(1 / 4 : ℝ)) *
      (Real.Gamma (3 / 4))⁻¹) (bentMellinInv (fun z ↦ (((1 / 4 + (11 / 4 - 1 - 1 : ℝ) : ℝ) : ℂ)
        + z) * ((((1 / 4 + (11 / 4 - 1 : ℝ) : ℝ) : ℂ) + z) *
          ((((1 / 4 + (11 / 4 : ℝ) : ℝ) : ℂ) + z) * F₀ z)))) (Ioo (0 : ℝ) 1) := by
    intro s hs; have he := (h3.2.2 hs).symm; dsimp only at he ⊢
    rw [he, hΓ154, show (11 / 4 - 1 - 1 - 1 : ℝ) = -(1 / 4 : ℝ) by norm_num]
    have h_cst : (11 / 4 - 1 - 1 : ℝ) * ((11 / 4 - 1 : ℝ) *
        (11 / 4 * ((231 / 64 : ℝ) * Real.Gamma (3 / 4))⁻¹)) = (Real.Gamma (3 / 4))⁻¹ := by
      field_simp [hΓ34]; ring
    rw [h_cst]
  have h4 := bentMellinInv_shift_step h3.1 h3.2.1 (c := 2)
    (Q := fun _ ↦ (Real.Gamma (3 / 4))⁻¹) (Q' := fun _ ↦ 0) (fun s _ ↦ hasDerivAt_const s _) h3'
    (R := fun s ↦ (Real.Gamma (3 / 4))⁻¹ * (7 / 4 - 2 * s)) (fun _ ↦ by ring)
  have h5 := bentMellinInv_shift_step h4.1 h4.2.1 (c := 1)
    (Q := fun s ↦ (Real.Gamma (3 / 4))⁻¹ * (7 / 4 - 2 * s))
    (Q' := fun _ ↦ (Real.Gamma (3 / 4))⁻¹ * (-2))
    (fun s _ ↦ (((hasDerivAt_const s (7 / 4 : ℝ)).fun_sub
      ((hasDerivAt_id' s).const_mul 2)).const_mul _).congr_deriv (by ring)) h4.2.2
    (R := fun s ↦ (Real.Gamma (3 / 4))⁻¹ *
      (2 * (1 - s) ^ 2 - (3 / 4) * (1 - s) + (1 / 4) * (1 / 4 + s))) (fun _ ↦ by ring)
  have hρ_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, meijerGDensity 2 ![3, 1 / 4] ![1, 1] s =
      (s ^ (1 / 4 : ℝ) * (1 - s) ^ (-(9 / 4 : ℝ)) / Real.Gamma (3 / 4)) *
        (2 * (1 - s) ^ 2 - (3 / 4) * (1 - s) + (1 / 4) * (1 / 4 + s)) := by
    intro s hs
    have hker : bentMellinInv (fun z : ℂ ↦ (((1 : ℝ) : ℂ) + z) * ((((2 : ℝ) : ℂ) + z) *
        ((((1 / 4 + (11 / 4 - 1 - 1 : ℝ) : ℝ) : ℂ) + z) *
          ((((1 / 4 + (11 / 4 - 1 : ℝ) : ℝ) : ℂ) + z) *
            ((((1 / 4 + (11 / 4 : ℝ) : ℝ) : ℂ) + z) * F₀ z))))) s =
        meijerGDensity 2 ![3, 1 / 4] ![1, 1] s := by
      rw [meijerGDensity_eq_of_mem_Ioo hs]; refine bentMellinInv_congr s fun τ ↦ ?_
      set z : ℂ := ((1 - |τ| : ℝ) : ℂ) + (τ : ℂ) * Complex.I
      have h1 : (1 : ℂ) + z ≠ 0 := by simpa [z] using add_bentContour_ne_zero zero_lt_one τ
      have h2' : (2 : ℂ) + z ≠ 0 := by simpa [z] using add_bentContour_ne_zero zero_lt_two τ
      have h3'' : (3 : ℂ) + z ≠ 0 := by
        simpa [z] using add_bentContour_ne_zero (by norm_num : (0 : ℝ) < 3) τ
      have hg1' : Complex.Gamma ((1 : ℂ) + z) ≠ 0 := by
        simpa [z] using gamma_add_bentContour_ne_zero zero_lt_one τ
      have hΓ3 : Complex.Gamma ((3 : ℂ) + z) =
          ((2 : ℂ) + z) * (((1 : ℂ) + z) * Complex.Gamma ((1 : ℂ) + z)) := by
        rw [show (3 : ℂ) + z = ((2 : ℂ) + z) + 1 by ring, Complex.Gamma_add_one _ h2',
          show (2 : ℂ) + z = ((1 : ℂ) + z) + 1 by ring, Complex.Gamma_add_one _ h1]
      have hΓ4 : Complex.Gamma ((4 : ℂ) + z) = ((3 : ℂ) + z) * Complex.Gamma ((3 : ℂ) + z) := by
        rw [show (4 : ℂ) + z = ((3 : ℂ) + z) + 1 by ring, Complex.Gamma_add_one _ h3'']
      dsimp only [F₀]; simp only [meijerGMellinKernel_apply, Fin.prod_univ_two, Fin.prod_univ_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_ofNat, Complex.ofReal_div,
        Complex.ofReal_one]
      rw [hΓ4, hΓ3,
        show ((1 / 4 + (11 / 4 - 1 - 1 : ℝ) : ℝ) : ℂ) + z = (1 : ℂ) + z by push_cast; norm_num,
        show ((1 / 4 + (11 / 4 - 1 : ℝ) : ℝ) : ℂ) + z = (2 : ℂ) + z by push_cast; norm_num,
        show ((1 / 4 + (11 / 4 : ℝ) : ℝ) : ℂ) + z = (3 : ℂ) + z by push_cast; norm_num]
      field_simp [h1, h2', h3'', hg1']
    have hs5 := h5.2.2 hs; dsimp only at hs5
    rw [← hker, ← hs5]; norm_num [div_eq_mul_inv]; ring
  have hρ_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < meijerGDensity 2 ![3, 1 / 4] ![1, 1] s := fun s hs ↦ by
    rw [hρ_eq s hs]
    have hpoly : 0 < 2 * (1 - s) ^ 2 - (3 / 4 : ℝ) * (1 - s) + (1 / 4) * (1 / 4 + s) := by
      nlinarith [sq_nonneg (s - 3 / 4)]
    exact mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hs.1 _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)) (Real.Gamma_pos_of_pos (by norm_num))) hpoly
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.prod_univ_two]; norm_num, hρ_eq,
    hρ_pos, by rw [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num, Real.rpow_neg_one]; norm_num, ?_⟩
  rw [generalized_prop33_closed_form (x := 1 / 2) (by norm_num),
    show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num,
    show 1 + (3 / 2 : ℝ) * (1 / 2) + (21 / 32 : ℝ) * (1 / 2) ^ 2 = 245 / 128 by norm_num,
    Real.rpow_neg (by norm_num), ← div_eq_inv_mul, lt_div_iff₀ (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
  rw [mul_pow, show ((3 / 2 : ℝ) ^ (9 / 4 : ℝ)) ^ 4 = (3 / 2 : ℝ) ^ 9 by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
  norm_num

end Papers.arxiv_2607_02511
