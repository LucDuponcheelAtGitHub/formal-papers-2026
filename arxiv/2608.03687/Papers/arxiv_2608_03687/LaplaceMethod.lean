module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the dependence of
   the zero-free region of a partition function on the external field", arXiv:2608.03687 (v2),
   https://arxiv.org/abs/2608.03687v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03687.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Exponential Moment and Laplace Transform Tail Bounds on Biased Boolean Cubes

Moment generating function bounds and Laplace-method concentration inequalities for real-valued
Hamming-Lipschitz functions under homogeneous biased Bernoulli product measures
`ProbabilityTheory.bernoulliHomMeasure` with parameters $0 < p \le q$ and $p + q = 1$, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03687.integral_exp_le_bernoulliMeasure`,
  `Papers.arxiv_2608_03687.integral_exp_le_bernoulliHomMeasure_fin_one`: sharp two-point
  exponential moment inequality $\mathbb{E} e^f \le (p e^{Lq} + q e^{-Lp}) \exp(\mathbb{E} f)$
  for $L$-Lipschitz functions on $\mathrm{Bool}$ and $\mathrm{Fin}\, 1 \to \mathrm{Bool}$.
* `Papers.arxiv_2608_03687.integral_exp_le_pow_of_isHammingLipschitz`,
  `Papers.arxiv_2608_03687.integral_exp_le_pow_of_isHammingLipschitz_fin`: martingale product
  bound $\mathbb{E} e^f \le (p e^{Lq} + q e^{-Lp})^n$ for mean-zero $L$-Lipschitz functions on
  biased Boolean cubes.
* `Papers.arxiv_2608_03687.integral_exp_le_exp_quadratic`,
  `Papers.arxiv_2608_03687.integral_exp_le_exp_quadratic_fin`,
  `Papers.arxiv_2608_03687.integral_exp_le_exp_mul_exp`,
  `Papers.arxiv_2608_03687.integral_exp_le_exp_mul_exp_fin`: sub-Gaussian ($L \le 1/q$) and
  sparse-regime ($p = \alpha / n$) exponential moment corollaries (the sparse regime holds for
  all $\alpha$ with $p = \alpha / n$, generalizing $0 < \alpha \le 1$).
* `Papers.arxiv_2608_03687.measureReal_ge_le_exp_neg_sq_div`,
  `Papers.arxiv_2608_03687.measureReal_ge_le_exp_neg_sq_div_fin`,
  `Papers.arxiv_2608_03687.measureReal_gt_le_exp_neg_sq_div`,
  `Papers.arxiv_2608_03687.measureReal_gt_le_exp_neg_sq_div_fin`,
  `Papers.arxiv_2608_03687.measureReal_ge_le_exp_mul_one_add_log`,
  `Papers.arxiv_2608_03687.measureReal_ge_le_exp_mul_one_add_log_fin`,
  `Papers.arxiv_2608_03687.measureReal_gt_le_exp_mul_one_add_log`,
  `Papers.arxiv_2608_03687.measureReal_gt_le_exp_mul_one_add_log_fin`: upper-tail concentration
  bounds for mean-zero $1$-Lipschitz functions via the Laplace transform method.

## Source correspondence

* `fields.tex` (`\proclaim{(3.2) Lemma}`,
  `\proclaim{(3.3) Lemma}`, `\proclaim{(3.4) Corollary}`, `\proclaim{(3.5) Lemma}`),
  `arXiv:2608.03687v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03687

open MeasureTheory ProbabilityTheory

section TwoPointBound

/-- On `(0, ∞)`, the hyperbolic tangent satisfies `tanh t < t`. -/
private lemma tanh_lt_self {t : ℝ} (ht : 0 < t) : Real.tanh t < t := by
  let g : ℝ → ℝ := fun x ↦ x - Real.tanh x
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (continuous_id.sub Real.continuous_tanh).continuousOn
  have hg_deriv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv g x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hd : HasDerivAt g (1 - 1 / Real.cosh x ^ 2) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_tanh x)
    rw [hd.deriv, ← Real.one_sub_tanh_sq x]
    have htx : 0 < Real.tanh x := by
      simpa only [Real.tanh_zero] using Real.tanh_strictMono hx
    have hsq : 0 < Real.tanh x ^ 2 := sq_pos_of_pos htx
    linarith
  have hmono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont hg_deriv
  have h0t : g 0 < g t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
  simp only [g, Real.tanh_zero, sub_zero] at h0t
  linarith

/-- The function `t ↦ log t - log (exp t - exp (-t))` is strictly decreasing on `(0, ∞)`. -/
private lemma strictAntiOn_log_sub_log_exp_sub_exp_neg :
    StrictAntiOn (fun t : ℝ ↦ Real.log t - Real.log (Real.exp t - Real.exp (-t)))
      (Set.Ioi 0) := by
  let u : ℝ → ℝ := fun t ↦ Real.log t - Real.log (Real.exp t - Real.exp (-t))
  have hdiff_pos : ∀ t : ℝ, 0 < t → 0 < Real.exp t - Real.exp (-t) := by
    intro t ht
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hu_deriv_at : ∀ t > (0 : ℝ),
      HasDerivAt u (t⁻¹ - (Real.exp t + Real.exp (-t)) / (Real.exp t - Real.exp (-t))) t := by
    intro t ht
    have hexp_sub : HasDerivAt (fun s : ℝ ↦ Real.exp s - Real.exp (-s))
        (Real.exp t + Real.exp (-t)) t := by
      have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id t).neg.exp
      convert (Real.hasDerivAt_exp t).sub hneg using 1
      ring
    have hlog_sub : HasDerivAt (fun s : ℝ ↦ Real.log (Real.exp s - Real.exp (-s)))
        ((Real.exp t + Real.exp (-t)) / (Real.exp t - Real.exp (-t))) t :=
      hexp_sub.log (hdiff_pos t ht).ne'
    exact (Real.hasDerivAt_log ht.ne').sub hlog_sub
  have hu_cont : ContinuousOn u (Set.Ioi 0) := by
    intro t ht
    exact (hu_deriv_at t ht).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hu_cont ?_
  intro t ht
  rw [interior_Ioi, Set.mem_Ioi] at ht
  rw [(hu_deriv_at t ht).deriv]
  have htanh : Real.tanh t < t := tanh_lt_self ht
  have htanh_eq : Real.tanh t =
      (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp
  rw [htanh_eq] at htanh
  have hsum_pos : 0 < Real.exp t + Real.exp (-t) := by positivity
  have hsub_pos : 0 < Real.exp t - Real.exp (-t) := hdiff_pos t ht
  have hmul : Real.exp t - Real.exp (-t) < t * (Real.exp t + Real.exp (-t)) :=
    (div_lt_iff₀ hsum_pos).mp htanh
  have hinv : t⁻¹ < (Real.exp t + Real.exp (-t)) / (Real.exp t - Real.exp (-t)) := by
    rw [inv_eq_one_div, div_lt_div_iff₀ ht hsub_pos]
    linarith
  linarith

/-- For `0 < p ≤ q` and `0 < L`, the asymmetric tilted moment generating function satisfies
`p e^{-Lq} + q e^{Lp} ≤ p e^{Lq} + q e^{-Lp}`. -/
private lemma tilted_mgf_neg_le_pos {L p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hL : 0 < L) :
    p * Real.exp (-L * q) + q * Real.exp (L * p) ≤
      p * Real.exp (L * q) + q * Real.exp (-L * p) := by
  have hq : 0 < q := hp.trans_le hpq
  have hLp : 0 < L * p := mul_pos hL hp
  have hLq : 0 < L * q := mul_pos hL hq
  have hsub_p : 0 < Real.exp (L * p) - Real.exp (-(L * p)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hsub_q : 0 < Real.exp (L * q) - Real.exp (-(L * q)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hu_le :
      Real.log (L * q) - Real.log (Real.exp (L * q) - Real.exp (-(L * q))) ≤
        Real.log (L * p) - Real.log (Real.exp (L * p) - Real.exp (-(L * p))) := by
    rcases hpq.eq_or_lt with rfl | hpq_lt
    · exact le_rfl
    · exact (strictAntiOn_log_sub_log_exp_sub_exp_neg hLp hLq
        (mul_lt_mul_of_pos_left hpq_lt hL)).le
  rw [← Real.log_div hLq.ne' hsub_q.ne', ← Real.log_div hLp.ne' hsub_p.ne'] at hu_le
  have hdiv_le :
      (L * q) / (Real.exp (L * q) - Real.exp (-(L * q))) ≤
        (L * p) / (Real.exp (L * p) - Real.exp (-(L * p))) := by
    have hexp := Real.exp_le_exp.mpr hu_le
    rwa [Real.exp_log (div_pos hLq hsub_q), Real.exp_log (div_pos hLp hsub_p)] at hexp
  have hcross :
      L * q * (Real.exp (L * p) - Real.exp (-(L * p))) ≤
        L * p * (Real.exp (L * q) - Real.exp (-(L * q))) :=
    (div_le_div_iff₀ hsub_q hsub_p).mp hdiv_le
  have hcancel :
      q * (Real.exp (L * p) - Real.exp (-(L * p))) ≤
        p * (Real.exp (L * q) - Real.exp (-(L * q))) := by
    refine le_of_mul_le_mul_left ?_ hL
    calc L * (q * (Real.exp (L * p) - Real.exp (-(L * p))))
        = L * q * (Real.exp (L * p) - Real.exp (-(L * p))) := by ring
      _ ≤ L * p * (Real.exp (L * q) - Real.exp (-(L * q))) := hcross
      _ = L * (p * (Real.exp (L * q) - Real.exp (-(L * q)))) := by ring
  have hneg_p : -(L * p) = -L * p := by ring
  have hneg_q : -(L * q) = -L * q := by ring
  rw [hneg_p, hneg_q] at hcancel
  linarith

/-- On `[-L, L]` with `0 < L` and `0 < p ≤ q`, `p + q = 1`, the function
`lam ↦ p e^{lam q} + q e^{-lam p}` attains its maximum at `lam = L`. -/
private lemma tilted_mgf_le_at_bound {L p q lam : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hL : 0 < L) (hlam : |lam| ≤ L) :
    p * Real.exp (lam * q) + q * Real.exp (-lam * p) ≤
      p * Real.exp (L * q) + q * Real.exp (-L * p) := by
  have hq : 0 < q := hp.trans_le hpq
  let h : ℝ → ℝ := fun x ↦ p * Real.exp (x * q) + q * Real.exp (-x * p)
  have hh_deriv : ∀ x : ℝ,
      HasDerivAt h (p * q * (Real.exp (x * q) - Real.exp (-x * p))) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ ↦ p * Real.exp (s * q))
        (p * (Real.exp (x * q) * q)) x := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s * q) q x := by
        simpa using (hasDerivAt_id x).mul_const q
      exact ((Real.hasDerivAt_exp (x * q)).comp x hlin).const_mul p
    have h2 : HasDerivAt (fun s : ℝ ↦ q * Real.exp (-s * p))
        (q * (Real.exp (-x * p) * (-p))) x := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s * p) (-p) x := by
        simpa using (hasDerivAt_neg x).mul_const p
      exact ((Real.hasDerivAt_exp (-x * p)).comp x hlin).const_mul q
    convert h1.add h2 using 1
    ring
  have hh_diff : Differentiable ℝ h := fun x ↦ (hh_deriv x).differentiableAt
  have hbounds := abs_le.mp hlam
  by_cases hlam0 : 0 ≤ lam
  · have hmono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hh_diff.continuous.continuousOn
        hh_diff.differentiableOn ?_
      intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hh_deriv x).deriv]
      have hexp : Real.exp (-x * p) ≤ Real.exp (x * q) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_nonneg (mul_nonneg hp.le hq.le) (sub_nonneg.mpr hexp)
    exact hmono hlam0 hL.le hbounds.2
  · push Not at hlam0
    have hanti : AntitoneOn h (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hh_diff.continuous.continuousOn
        hh_diff.differentiableOn ?_
      intro x hx
      rw [interior_Iic, Set.mem_Iio] at hx
      rw [(hh_deriv x).deriv]
      have hexp : Real.exp (x * q) ≤ Real.exp (-x * p) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le hq.le) (sub_nonpos.mpr hexp)
    have hle_neg : h lam ≤ h (-L) :=
      hanti (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr hlam0.le) hbounds.1
    have hneg_eq : h (-L) = p * Real.exp (-L * q) + q * Real.exp (L * p) := by
      simp only [h]
      ring_nf
    calc h lam
        ≤ h (-L) := hle_neg
      _ = p * Real.exp (-L * q) + q * Real.exp (L * p) := hneg_eq
      _ ≤ p * Real.exp (L * q) + q * Real.exp (-L * p) := tilted_mgf_neg_le_pos hp hpq hL

/-- Two-point exponential moment inequality: if `0 < p ≤ q`, `p + q = 1`, `0 ≤ L`, and
`f : Bool → ℝ` satisfies `|f true - f false| ≤ L`, then under the Bernoulli measure assigning
mass `p` to `true` and `q` to `false`,
`∫ b, exp (f b) ∂μ ≤ (p * exp (L * q) + q * exp (-L * p)) * exp (∫ b, f b ∂μ)`. -/
theorem integral_exp_le_bernoulliMeasure {L p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hsum : p + q = 1) (hL : 0 ≤ L) {f : Bool → ℝ} (hf : |f true - f false| ≤ L) :
    ∫ b, Real.exp (f b) ∂bernoulliMeasure true false (probParam hp hpq hsum) ≤
      (p * Real.exp (L * q) + q * Real.exp (-L * p)) *
        Real.exp (∫ b, f b ∂bernoulliMeasure true false (probParam hp hpq hsum)) := by
  let pI : unitInterval := probParam hp hpq hsum
  have hpI : (pI : ℝ) = p := coe_probParam hp hpq hsum
  have h1mp : 1 - p = q := by linarith
  have hint_f : ∫ b, f b ∂bernoulliMeasure true false pI = p * f true + q * f false := by
    rw [integral_bernoulliMeasure, hpI, h1mp, smul_eq_mul, smul_eq_mul]
  have hint_exp :
      ∫ b, Real.exp (f b) ∂bernoulliMeasure true false pI =
        p * Real.exp (f true) + q * Real.exp (f false) := by
    rw [integral_bernoulliMeasure, hpI, h1mp, smul_eq_mul, smul_eq_mul]
  rw [hint_f, hint_exp]
  rcases hL.eq_or_lt with rfl | hLpos
  · have heq : f true = f false := sub_eq_zero.mp (abs_nonpos_iff.mp hf)
    rw [heq]
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
    have harg : p * f false + q * f false = f false := by
      linear_combination f false * hsum
    have hexp_sum : p * Real.exp (f false) + q * Real.exp (f false) = Real.exp (f false) := by
      linear_combination Real.exp (f false) * hsum
    rw [harg, hexp_sum, hsum, one_mul]
  · let m : ℝ := p * f true + q * f false
    let lam : ℝ := f true - f false
    have htrue : f true = lam * q + m := by
      simp only [lam, m]
      linear_combination -(f true) * hsum
    have hfalse : f false = -lam * p + m := by
      simp only [lam, m]
      linear_combination -(f false) * hsum
    have hsplit :
        p * Real.exp (f true) + q * Real.exp (f false) =
          (p * Real.exp (lam * q) + q * Real.exp (-lam * p)) * Real.exp m := by
      rw [htrue, hfalse, Real.exp_add (lam * q) m, Real.exp_add (-lam * p) m]
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (tilted_mgf_le_at_bound hp hpq hLpos hf)
      (Real.exp_pos m).le

/-- One-dimensional Boolean-cube exponential moment inequality on `Fin 1 → Bool` under
`bernoulliHomMeasure`. -/
theorem integral_exp_le_bernoulliHomMeasure_fin_one {L p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hsum : p + q = 1) {f : (Fin 1 → Bool) → ℝ} (hf : IsHammingLipschitz L f) :
    ∫ x, Real.exp (f x) ∂bernoulliHomMeasure (Fin 1) (probParam hp hpq hsum) ≤
      (p * Real.exp (L * q) + q * Real.exp (-L * p)) *
        Real.exp (∫ x, f x ∂bernoulliHomMeasure (Fin 1) (probParam hp hpq hsum)) := by
  let pI : unitInterval := probParam hp hpq hsum
  let g : Bool → ℝ := fun b ↦ f (fun _ ↦ b)
  have hhd : hammingDist (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ false) = 1 := by decide
  have hg_lip : |g true - g false| ≤ L := by
    have h := hf.norm_sub_le (fun _ ↦ true) (fun _ ↦ false)
    rwa [Real.norm_eq_abs, hhd, Nat.cast_one, mul_one] at h
  have hint1 :
      ∫ x, f x ∂bernoulliHomMeasure (Fin 1) pI =
        ∫ b, g b ∂bernoulliMeasure true false pI := by
    rw [integral_bernoulliHomMeasure_fin_one, integral_bernoulliMeasure]
  have hint2 :
      ∫ x, Real.exp (f x) ∂bernoulliHomMeasure (Fin 1) pI =
        ∫ b, Real.exp (g b) ∂bernoulliMeasure true false pI := by
    rw [integral_bernoulliHomMeasure_fin_one, integral_bernoulliMeasure]
  rw [hint1, hint2]
  exact integral_exp_le_bernoulliMeasure hp hpq hsum hf.nonneg hg_lip

end TwoPointBound

section MartingaleBound

/-- Prepending an identical zeroth bit via `Fin.cons` preserves `hammingDist`. -/
private lemma hammingDist_fin_cons_same {n : ℕ} (b : Bool) (y₁ y₂ : Fin n → Bool) :
    hammingDist (Fin.cons b y₁ : Fin (n + 1) → Bool)
      (Fin.cons b y₂ : Fin (n + 1) → Bool) = hammingDist y₁ y₂ := by
  simp only [hammingDist]
  rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
  simp only [Fin.cons_zero, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [Finset.filter_map, Finset.card_map]
  rfl

/-- `Fin.cons true y` and `Fin.cons false y` lie at Hamming distance `1`. -/
private lemma hammingDist_fin_cons_true_false {n : ℕ} (y : Fin n → Bool) :
    hammingDist (Fin.cons true y : Fin (n + 1) → Bool)
      (Fin.cons false y : Fin (n + 1) → Bool) = 1 := by
  simp only [hammingDist]
  rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
  simp only [Fin.cons_zero, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
  have hempty :
      (Finset.map { toFun := Fin.succ, inj' := Fin.succ_injective n } Finset.univ).filter
        (fun i : Fin (n + 1) ↦
          (Fin.cons true y : Fin (n + 1) → Bool) i ≠
            (Fin.cons false y : Fin (n + 1) → Bool) i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨j, -, rfl⟩
    simp
  rw [hempty]
  rfl

/-- Fixing the zeroth coordinate of an `L`-Lipschitz function on `Fin (n + 1) → Bool` yields an
`L`-Lipschitz function on `Fin n → Bool`. -/
private lemma isHammingLipschitz_fin_cons {n : ℕ} {L : ℝ}
    {f : (Fin (n + 1) → Bool) → ℝ} (hf : IsHammingLipschitz L f) (b : Bool) :
    IsHammingLipschitz L (fun y : Fin n → Bool ↦ f (Fin.cons b y)) := by
  rw [isHammingLipschitz_iff]
  refine ⟨hf.nonneg, fun y₁ y₂ ↦ ?_⟩
  simpa only [hammingDist_fin_cons_same] using hf.norm_sub_le (Fin.cons b y₁) (Fin.cons b y₂)

/-- Martingale exponential moment bound on `Fin n → Bool`: for `0 < p ≤ q`, `p + q = 1`, and
any mean-zero `L`-Lipschitz function `f : (Fin n → Bool) → ℝ`,
`∫ x, exp (f x) ∂μ ≤ (p * exp (L * q) + q * exp (-L * p)) ^ n`. -/
theorem integral_exp_le_pow_of_isHammingLipschitz_fin {n : ℕ} {L p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (Fin n → Bool) → ℝ}
    (hf : IsHammingLipschitz L f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) = 0) :
    ∫ x, Real.exp (f x) ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) ≤
      (p * Real.exp (L * q) + q * Real.exp (-L * p)) ^ n := by
  let pI : unitInterval := probParam hp hpq hsum
  have hpI : (pI : ℝ) = p := coe_probParam hp hpq hsum
  have h1mp : 1 - p = q := by linarith
  have hq_pos : 0 < q := hp.trans_le hpq
  have hbase_nn : 0 ≤ p * Real.exp (L * q) + q * Real.exp (-L * p) := by positivity
  induction n with
  | zero =>
    have hdep : DependsOnlyOn f ∅ := by
      rw [dependsOnlyOn_iff]
      intro x y _
      exact congrArg f (funext fun i ↦ Fin.elim0 i)
    have hf0 : f (fun _ ↦ false) = 0 := by
      have h := integral_bernoulliHomMeasure_of_dependsOnlyOn_empty pI hdep
      linarith
    have hdep_exp : DependsOnlyOn (fun x : Fin 0 → Bool ↦ Real.exp (f x)) ∅ := by
      rw [dependsOnlyOn_iff]
      intro x y _
      exact congrArg (fun z ↦ Real.exp (f z)) (funext fun i ↦ Fin.elim0 i)
    rw [integral_bernoulliHomMeasure_of_dependsOnlyOn_empty pI hdep_exp, hf0, Real.exp_zero,
      pow_zero]
  | succ n ih =>
    let g : (Fin n → Bool) → ℝ :=
      fun y ↦ p * f (Fin.cons true y) + q * f (Fin.cons false y)
    have hg_mean : ∫ y, g y ∂bernoulliHomMeasure (Fin n) pI = 0 := by
      have hsucc := integral_bernoulliHomMeasure_fin_succ n pI f
      simp only [hpI, h1mp, smul_eq_mul] at hsucc
      rw [← hsucc]
      exact hmean
    have hg_lip : IsHammingLipschitz L g := by
      have hconv := (isHammingLipschitz_fin_cons hf true).convex_comb
        (isHammingLipschitz_fin_cons hf false) hq_pos.le (by linarith : q ≤ 1)
      have hp_eq : 1 - q = p := by linarith
      simpa only [hp_eq, smul_eq_mul] using hconv
    have hih :
        ∫ y, Real.exp (g y) ∂bernoulliHomMeasure (Fin n) pI ≤
          (p * Real.exp (L * q) + q * Real.exp (-L * p)) ^ n :=
      ih hg_lip hg_mean
    have hptwise : ∀ y : Fin n → Bool,
        p * Real.exp (f (Fin.cons true y)) + q * Real.exp (f (Fin.cons false y)) ≤
          (p * Real.exp (L * q) + q * Real.exp (-L * p)) * Real.exp (g y) := by
      intro y
      let φ : Bool → ℝ := fun b ↦ f (Fin.cons b y)
      have hφ_lip : |φ true - φ false| ≤ L := by
        have h := hf.norm_sub_le (Fin.cons true y) (Fin.cons false y)
        rwa [Real.norm_eq_abs, hammingDist_fin_cons_true_false, Nat.cast_one, mul_one] at h
      have h1d := integral_exp_le_bernoulliMeasure hp hpq hsum hf.nonneg hφ_lip
      rw [integral_bernoulliMeasure, integral_bernoulliMeasure] at h1d
      simpa only [coe_probParam, h1mp, smul_eq_mul, φ, g] using h1d
    have hsucc_exp := integral_bernoulliHomMeasure_fin_succ n pI (fun x ↦ Real.exp (f x))
    simp only [hpI, h1mp, smul_eq_mul] at hsucc_exp
    calc ∫ x, Real.exp (f x) ∂bernoulliHomMeasure (Fin (n + 1)) pI
        = ∫ y, (p * Real.exp (f (Fin.cons true y)) + q * Real.exp (f (Fin.cons false y)))
            ∂bernoulliHomMeasure (Fin n) pI := hsucc_exp
      _ ≤ ∫ y, (p * Real.exp (L * q) + q * Real.exp (-L * p)) * Real.exp (g y)
            ∂bernoulliHomMeasure (Fin n) pI :=
          integral_mono Integrable.of_finite Integrable.of_finite hptwise
      _ = (p * Real.exp (L * q) + q * Real.exp (-L * p)) *
            ∫ y, Real.exp (g y) ∂bernoulliHomMeasure (Fin n) pI :=
          integral_const_mul _ _
      _ ≤ (p * Real.exp (L * q) + q * Real.exp (-L * p)) *
            (p * Real.exp (L * q) + q * Real.exp (-L * p)) ^ n :=
          mul_le_mul_of_nonneg_left hih hbase_nn
      _ = (p * Real.exp (L * q) + q * Real.exp (-L * p)) ^ (n + 1) := by
          rw [pow_succ']

/-- Martingale exponential moment bound on a finite Boolean cube `ι → Bool`: for `0 < p ≤ q`,
`p + q = 1`, and any mean-zero `L`-Lipschitz function `f : (ι → Bool) → ℝ`,
`∫ x, exp (f x) ∂μ ≤ (p * exp (L * q) + q * exp (-L * p)) ^ Fintype.card ι`. -/
theorem integral_exp_le_pow_of_isHammingLipschitz {ι : Type*} [Fintype ι] {L p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (ι → Bool) → ℝ}
    (hf : IsHammingLipschitz L f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure ι (probParam hp hpq hsum) = 0) :
    ∫ x, Real.exp (f x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≤
      (p * Real.exp (L * q) + q * Real.exp (-L * p)) ^ Fintype.card ι := by
  let pI : unitInterval := probParam hp hpq hsum
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f' : (Fin (Fintype.card ι) → Bool) → ℝ := fun x ↦ f (fun i ↦ x (e i))
  have hf'_lip : IsHammingLipschitz L f' := hf.comp_equiv e
  have hf'_mean : ∫ x, f' x ∂bernoulliHomMeasure (Fin (Fintype.card ι)) pI = 0 := by
    rw [integral_bernoulliHomMeasure_equiv e pI f, hmean]
  have hf'_exp :
      ∫ x, Real.exp (f' x) ∂bernoulliHomMeasure (Fin (Fintype.card ι)) pI =
        ∫ y, Real.exp (f y) ∂bernoulliHomMeasure ι pI :=
    integral_bernoulliHomMeasure_equiv e pI (fun y ↦ Real.exp (f y))
  rw [← hf'_exp]
  exact integral_exp_le_pow_of_isHammingLipschitz_fin hp hpq hsum hf'_lip hf'_mean

end MartingaleBound

section MomentCorollaries

/-- Quadratic upper bound `exp x ≤ 1 + x + (3 / 4) * x ^ 2` for `x ∈ [0, 1]`. -/
private lemma exp_le_quadratic_three_quarters {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + (3 / 4 : ℝ) * x ^ 2 := by
  have hbound := Real.exp_bound' hx0 hx1 (by decide : 0 < 4)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one, zero_add] at hbound
  norm_num at hbound
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx3 : x ^ 3 ≤ x ^ 2 := by
    calc x ^ 3 = x ^ 2 * x := by ring
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx1 hx2
      _ = x ^ 2 := mul_one _
  have hx4 : x ^ 4 ≤ x ^ 2 := by
    have hx2_le : x ^ 2 ≤ 1 := by nlinarith
    calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2_le hx2
      _ = x ^ 2 := mul_one _
  linarith

/-- Quadratic upper bound `exp (-x) ≤ 1 - x + (3 / 4) * x ^ 2` for `0 ≤ x`. -/
private lemma exp_neg_le_quadratic_three_quarters {x : ℝ} (hx0 : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + (3 / 4 : ℝ) * x ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ 1 - t + (3 / 4 : ℝ) * t ^ 2 - Real.exp (-t)
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (-1 + (3 / 2 : ℝ) * t + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (0 - 1) t :=
      HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (3 / 4 : ℝ) * s ^ 2)
        ((3 / 4 : ℝ) * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul (3 / 4 : ℝ)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    convert (h1.add h2).sub hexp using 1
    norm_num
    ring
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_deriv t).differentiableAt
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_diff.continuous.continuousOn
      hφ_diff.differentiableOn ?_
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hφ_deriv t).deriv]
    have hexp_ge : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
    linarith
  have h0x : φ 0 ≤ φ x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0) hx0
  simp only [φ, neg_zero, Real.exp_zero] at h0x
  linarith

/-- Sub-Gaussian exponential moment bound on `ι → Bool`: if `0 < p ≤ q`, `p + q = 1`, `L ≤ 1 / q`,
and `f : (ι → Bool) → ℝ` is mean-zero and `L`-Lipschitz, then
`∫ x, exp (f x) ∂μ ≤ exp (3 * L ^ 2 * p * q * Fintype.card ι / 4)`. -/
theorem integral_exp_le_exp_quadratic {ι : Type*} [Fintype ι] {L p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (ι → Bool) → ℝ}
    (hf : IsHammingLipschitz L f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure ι (probParam hp hpq hsum) = 0)
    (hLq : L ≤ 1 / q) :
    ∫ x, Real.exp (f x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≤
      Real.exp (3 * L ^ 2 * p * q * (Fintype.card ι : ℝ) / 4) := by
  have hq : 0 < q := hp.trans_le hpq
  have hL : 0 ≤ L := hf.nonneg
  have hLq_le_one : L * q ≤ 1 := (le_div_iff₀ hq).mp (by simpa only [one_div] using hLq)
  have hLq_nn : 0 ≤ L * q := mul_nonneg hL hq.le
  have hLp_nn : 0 ≤ L * p := mul_nonneg hL hp.le
  have h1 : Real.exp (L * q) ≤ 1 + L * q + (3 / 4 : ℝ) * (L * q) ^ 2 :=
    exp_le_quadratic_three_quarters hLq_nn hLq_le_one
  have h2 : Real.exp (-L * p) ≤ 1 - L * p + (3 / 4 : ℝ) * (L * p) ^ 2 := by
    have hneg : -L * p = -(L * p) := by ring
    rw [hneg]
    exact exp_neg_le_quadratic_three_quarters hLp_nn
  have hstep :
      p * Real.exp (L * q) + q * Real.exp (-L * p) ≤
        Real.exp (3 * L ^ 2 * p * q / 4) := by
    calc p * Real.exp (L * q) + q * Real.exp (-L * p)
        ≤ p * (1 + L * q + (3 / 4 : ℝ) * (L * q) ^ 2) +
            q * (1 - L * p + (3 / 4 : ℝ) * (L * p) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hp.le) (mul_le_mul_of_nonneg_left h2 hq.le)
      _ = 3 * L ^ 2 * p * q / 4 + 1 := by
          linear_combination (1 + 3 * L ^ 2 * p * q / 4) * hsum
      _ ≤ Real.exp (3 * L ^ 2 * p * q / 4) := Real.add_one_le_exp _
  have hbase_nn : 0 ≤ p * Real.exp (L * q) + q * Real.exp (-L * p) := by positivity
  calc ∫ x, Real.exp (f x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum)
      ≤ (p * Real.exp (L * q) + q * Real.exp (-L * p)) ^ Fintype.card ι :=
        integral_exp_le_pow_of_isHammingLipschitz hp hpq hsum hf hmean
    _ ≤ (Real.exp (3 * L ^ 2 * p * q / 4)) ^ Fintype.card ι :=
        pow_le_pow_left₀ hbase_nn hstep _
    _ = Real.exp (3 * L ^ 2 * p * q * (Fintype.card ι : ℝ) / 4) := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-- Sub-Gaussian exponential moment bound on `Fin n → Bool` when `L ≤ 1 / q`. -/
theorem integral_exp_le_exp_quadratic_fin {n : ℕ} {L p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (Fin n → Bool) → ℝ}
    (hf : IsHammingLipschitz L f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) = 0)
    (hLq : L ≤ 1 / q) :
    ∫ x, Real.exp (f x) ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) ≤
      Real.exp (3 * L ^ 2 * p * q * (n : ℝ) / 4) := by
  simpa only [Fintype.card_fin] using
    integral_exp_le_exp_quadratic hp hpq hsum hf hmean hLq

/-- Sparse-regime exponential moment bound on `ι → Bool`: if `0 < p ≤ q`, `p + q = 1`,
`p = α / Fintype.card ι`, and `f : (ι → Bool) → ℝ` is mean-zero and `L`-Lipschitz, then
`∫ x, exp (f x) ∂μ ≤ exp (α * exp L)`. -/
theorem integral_exp_le_exp_mul_exp {ι : Type*} [Fintype ι] {L p q α : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (ι → Bool) → ℝ}
    (hf : IsHammingLipschitz L f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure ι (probParam hp hpq hsum) = 0)
    (hpα : p = α / (Fintype.card ι : ℝ)) :
    ∫ x, Real.exp (f x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum) ≤
      Real.exp (α * Real.exp L) := by
  have hq_pos : 0 < q := hp.trans_le hpq
  have hq_le_one : q ≤ 1 := by linarith
  have hL : 0 ≤ L := hf.nonneg
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hpα
    linarith
  have hexp_Lq : Real.exp (L * q) ≤ Real.exp L :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_neg_Lp : Real.exp (-L * p) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hstep :
      p * Real.exp (L * q) + q * Real.exp (-L * p) ≤
        Real.exp ((α / (Fintype.card ι : ℝ)) * Real.exp L) := by
    calc p * Real.exp (L * q) + q * Real.exp (-L * p)
        ≤ p * Real.exp L + q * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_Lq hp.le)
            (mul_le_mul_of_nonneg_left hexp_neg_Lp hq_pos.le)
      _ ≤ (α / (Fintype.card ι : ℝ)) * Real.exp L + 1 := by
          rw [← hpα]
          linarith
      _ ≤ Real.exp ((α / (Fintype.card ι : ℝ)) * Real.exp L) := Real.add_one_le_exp _
  have hbase_nn : 0 ≤ p * Real.exp (L * q) + q * Real.exp (-L * p) := by positivity
  calc ∫ x, Real.exp (f x) ∂bernoulliHomMeasure ι (probParam hp hpq hsum)
      ≤ (p * Real.exp (L * q) + q * Real.exp (-L * p)) ^ Fintype.card ι :=
        integral_exp_le_pow_of_isHammingLipschitz hp hpq hsum hf hmean
    _ ≤ (Real.exp ((α / (Fintype.card ι : ℝ)) * Real.exp L)) ^ Fintype.card ι :=
        pow_le_pow_left₀ hbase_nn hstep _
    _ = Real.exp (α * Real.exp L) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hcard_ne]

/-- Sparse-regime exponential moment bound on `Fin n → Bool` when `p = α / n`. -/
theorem integral_exp_le_exp_mul_exp_fin {n : ℕ} {L p q α : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (Fin n → Bool) → ℝ}
    (hf : IsHammingLipschitz L f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) = 0)
    (hpα : p = α / (n : ℝ)) :
    ∫ x, Real.exp (f x) ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) ≤
      Real.exp (α * Real.exp L) := by
  simpa only [Fintype.card_fin] using
    integral_exp_le_exp_mul_exp hp hpq hsum hf hmean (by simpa only [Fintype.card_fin] using hpα)

end MomentCorollaries

section TailBounds

/-- Chernoff–Markov tail inequality `μ.real {x | t ≤ f x} ≤ exp (-lam * t) * ∫ exp (lam * f)`
for any `lam > 0` on a finite probability space. -/
private lemma measureReal_ge_le_exp_neg_mul_integral_exp {ι : Type*} [Finite ι]
    (p : unitInterval) (f : (ι → Bool) → ℝ) {t lam : ℝ} (hlam : 0 < lam) :
    (bernoulliHomMeasure ι p).real {x | t ≤ f x} ≤
      Real.exp (-lam * t) * ∫ x, Real.exp (lam * f x) ∂bernoulliHomMeasure ι p := by
  let μ := bernoulliHomMeasure ι p
  have hset : {x : ι → Bool | t ≤ f x} =
      {x : ι → Bool | Real.exp (lam * t) ≤ Real.exp (lam * f x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp, mul_le_mul_iff_right₀ hlam]
  have hmarkov :
      Real.exp (lam * t) * μ.real {x | Real.exp (lam * t) ≤ Real.exp (lam * f x)} ≤
        ∫ x, Real.exp (lam * f x) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
      Integrable.of_finite (Real.exp (lam * t))
  rw [hset]
  calc μ.real {x | Real.exp (lam * t) ≤ Real.exp (lam * f x)}
      = Real.exp (-lam * t) *
          (Real.exp (lam * t) * μ.real {x | Real.exp (lam * t) ≤ Real.exp (lam * f x)}) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ Real.exp (-lam * t) * ∫ x, Real.exp (lam * f x) ∂μ :=
        mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le

/-- Sub-Gaussian upper-tail bound on `ι → Bool`: for `0 < p ≤ q`, `p + q = 1`, any mean-zero
`1`-Lipschitz function `f : (ι → Bool) → ℝ`, and `0 < t ≤ 3 * p * Fintype.card ι / 2`,
`μ.real {x | t ≤ f x} ≤ exp (-t ^ 2 / (3 * p * q * Fintype.card ι))`. -/
theorem measureReal_ge_le_exp_neg_sq_div {ι : Type*} [Fintype ι] {p q t : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (ι → Bool) → ℝ}
    (hf : IsHammingLipschitz 1 f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure ι (probParam hp hpq hsum) = 0)
    (ht : 0 < t) (htp : t ≤ 3 * p * (Fintype.card ι : ℝ) / 2) :
    (bernoulliHomMeasure ι (probParam hp hpq hsum)).real {x | t ≤ f x} ≤
      Real.exp (-t ^ 2 / (3 * p * q * (Fintype.card ι : ℝ))) := by
  let pI : unitInterval := probParam hp hpq hsum
  have hq : 0 < q := hp.trans_le hpq
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
    have hpos : 0 < 3 * p * (Fintype.card ι : ℝ) / 2 := ht.trans_le htp
    have hp3 : 0 < 3 * p := by positivity
    nlinarith
  have hdenom_pos : 0 < 3 * p * q * (Fintype.card ι : ℝ) := by positivity
  let lam : ℝ := 2 * t / (3 * p * q * (Fintype.card ι : ℝ))
  have hlam_pos : 0 < lam := div_pos (by positivity) hdenom_pos
  have hlam_le : lam ≤ 1 / q := by
    rw [div_le_div_iff₀ hdenom_pos hq]
    have h2t : 2 * t ≤ 3 * p * (Fintype.card ι : ℝ) := by linarith
    calc 2 * t * q ≤ (3 * p * (Fintype.card ι : ℝ)) * q :=
          mul_le_mul_of_nonneg_right h2t hq.le
      _ = 1 * (3 * p * q * (Fintype.card ι : ℝ)) := by ring
  have hlip_lam : IsHammingLipschitz lam (fun x ↦ lam * f x) := by
    have h := hf.const_mul_real lam
    rwa [abs_of_pos hlam_pos, mul_one] at h
  have hmean_lam : ∫ x, lam * f x ∂bernoulliHomMeasure ι pI = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hmgf := integral_exp_le_exp_quadratic hp hpq hsum hlip_lam hmean_lam hlam_le
  calc (bernoulliHomMeasure ι pI).real {x | t ≤ f x}
      ≤ Real.exp (-lam * t) * ∫ x, Real.exp (lam * f x) ∂bernoulliHomMeasure ι pI :=
        measureReal_ge_le_exp_neg_mul_integral_exp pI f hlam_pos
    _ ≤ Real.exp (-lam * t) * Real.exp (3 * lam ^ 2 * p * q * (Fintype.card ι : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-t ^ 2 / (3 * p * q * (Fintype.card ι : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        simp only [lam]
        have hp_ne : p ≠ 0 := hp.ne'
        have hq_ne : q ≠ 0 := hq.ne'
        have hc_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
        field_simp
        ring

/-- Sub-Gaussian upper-tail bound on `Fin n → Bool` for `{x | t ≤ f x}` when
`0 < t ≤ 3 * p * n / 2`. -/
theorem measureReal_ge_le_exp_neg_sq_div_fin {n : ℕ} {p q t : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (Fin n → Bool) → ℝ}
    (hf : IsHammingLipschitz 1 f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) = 0)
    (ht : 0 < t) (htp : t ≤ 3 * p * (n : ℝ) / 2) :
    (bernoulliHomMeasure (Fin n) (probParam hp hpq hsum)).real {x | t ≤ f x} ≤
      Real.exp (-t ^ 2 / (3 * p * q * (n : ℝ))) := by
  simpa only [Fintype.card_fin] using
    measureReal_ge_le_exp_neg_sq_div hp hpq hsum hf hmean ht
      (by simpa only [Fintype.card_fin] using htp)

/-- Strict sub-Gaussian upper-tail bound on `ι → Bool` for `{x | t < f x}` when
`0 < t ≤ 3 * p * Fintype.card ι / 2`. -/
theorem measureReal_gt_le_exp_neg_sq_div {ι : Type*} [Fintype ι] {p q t : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (ι → Bool) → ℝ}
    (hf : IsHammingLipschitz 1 f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure ι (probParam hp hpq hsum) = 0)
    (ht : 0 < t) (htp : t ≤ 3 * p * (Fintype.card ι : ℝ) / 2) :
    (bernoulliHomMeasure ι (probParam hp hpq hsum)).real {x | t < f x} ≤
      Real.exp (-t ^ 2 / (3 * p * q * (Fintype.card ι : ℝ))) :=
  (measureReal_mono
      (fun _ hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; exact le_of_lt hx)
      (measure_ne_top _ _)).trans
    (measureReal_ge_le_exp_neg_sq_div hp hpq hsum hf hmean ht htp)

/-- Strict sub-Gaussian upper-tail bound on `Fin n → Bool` for `{x | t < f x}` when
`0 < t ≤ 3 * p * n / 2`. -/
theorem measureReal_gt_le_exp_neg_sq_div_fin {n : ℕ} {p q t : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (Fin n → Bool) → ℝ}
    (hf : IsHammingLipschitz 1 f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) = 0)
    (ht : 0 < t) (htp : t ≤ 3 * p * (n : ℝ) / 2) :
    (bernoulliHomMeasure (Fin n) (probParam hp hpq hsum)).real {x | t < f x} ≤
      Real.exp (-t ^ 2 / (3 * p * q * (n : ℝ))) := by
  simpa only [Fintype.card_fin] using
    measureReal_gt_le_exp_neg_sq_div hp hpq hsum hf hmean ht
      (by simpa only [Fintype.card_fin] using htp)

/-- Poisson-regime upper-tail bound on `ι → Bool`: for `0 < p ≤ q`, `p + q = 1`, any mean-zero
`1`-Lipschitz function `f : (ι → Bool) → ℝ`, `p = α / Fintype.card ι`, and `α < t`,
`μ.real {x | t ≤ f x} ≤ exp (t * (1 + log (α / t)))`. -/
theorem measureReal_ge_le_exp_mul_one_add_log {ι : Type*} [Fintype ι] {p q α t : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (ι → Bool) → ℝ}
    (hf : IsHammingLipschitz 1 f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure ι (probParam hp hpq hsum) = 0)
    (hpα : p = α / (Fintype.card ι : ℝ)) (hαt : α < t) :
    (bernoulliHomMeasure ι (probParam hp hpq hsum)).real {x | t ≤ f x} ≤
      Real.exp (t * (1 + Real.log (α / t))) := by
  let pI : unitInterval := probParam hp hpq hsum
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hpα
    linarith
  have hcard_pos : 0 < (Fintype.card ι : ℝ) :=
    lt_of_le_of_ne (Nat.cast_nonneg _) hcard_ne.symm
  have hα_pos : 0 < α := by
    have hp' := hp
    rwa [hpα, div_pos_iff_of_pos_right hcard_pos] at hp'
  have ht_pos : 0 < t := hα_pos.trans hαt
  let lam : ℝ := Real.log t - Real.log α
  have hlam_pos : 0 < lam := sub_pos.mpr (Real.log_lt_log hα_pos hαt)
  have hlip_lam : IsHammingLipschitz lam (fun x ↦ lam * f x) := by
    have h := hf.const_mul_real lam
    rwa [abs_of_pos hlam_pos, mul_one] at h
  have hmean_lam : ∫ x, lam * f x ∂bernoulliHomMeasure ι pI = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hmgf := integral_exp_le_exp_mul_exp hp hpq hsum hlip_lam hmean_lam hpα
  have hexp_lam : α * Real.exp lam = t := by
    simp only [lam]
    rw [Real.exp_sub, Real.exp_log ht_pos, Real.exp_log hα_pos]
    exact mul_div_cancel₀ t hα_pos.ne'
  calc (bernoulliHomMeasure ι pI).real {x | t ≤ f x}
      ≤ Real.exp (-lam * t) * ∫ x, Real.exp (lam * f x) ∂bernoulliHomMeasure ι pI :=
        measureReal_ge_le_exp_neg_mul_integral_exp pI f hlam_pos
    _ ≤ Real.exp (-lam * t) * Real.exp (α * Real.exp lam) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (t * (1 + Real.log (α / t))) := by
        rw [hexp_lam, ← Real.exp_add]
        congr 1
        simp only [lam]
        rw [Real.log_div hα_pos.ne' ht_pos.ne']
        ring

/-- Poisson-regime upper-tail bound on `Fin n → Bool` for `{x | t ≤ f x}` when `p = α / n` and
`α < t`. -/
theorem measureReal_ge_le_exp_mul_one_add_log_fin {n : ℕ} {p q α t : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (Fin n → Bool) → ℝ}
    (hf : IsHammingLipschitz 1 f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) = 0)
    (hpα : p = α / (n : ℝ)) (hαt : α < t) :
    (bernoulliHomMeasure (Fin n) (probParam hp hpq hsum)).real {x | t ≤ f x} ≤
      Real.exp (t * (1 + Real.log (α / t))) := by
  simpa only [Fintype.card_fin] using
    measureReal_ge_le_exp_mul_one_add_log hp hpq hsum hf hmean
      (by simpa only [Fintype.card_fin] using hpα) hαt

/-- Strict Poisson-regime upper-tail bound on `ι → Bool` for `{x | t < f x}` when
`p = α / Fintype.card ι` and `α < t`. -/
theorem measureReal_gt_le_exp_mul_one_add_log {ι : Type*} [Fintype ι] {p q α t : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (ι → Bool) → ℝ}
    (hf : IsHammingLipschitz 1 f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure ι (probParam hp hpq hsum) = 0)
    (hpα : p = α / (Fintype.card ι : ℝ)) (hαt : α < t) :
    (bernoulliHomMeasure ι (probParam hp hpq hsum)).real {x | t < f x} ≤
      Real.exp (t * (1 + Real.log (α / t))) :=
  (measureReal_mono
      (fun _ hx ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; exact le_of_lt hx)
      (measure_ne_top _ _)).trans
    (measureReal_ge_le_exp_mul_one_add_log hp hpq hsum hf hmean hpα hαt)

/-- Strict Poisson-regime upper-tail bound on `Fin n → Bool` for `{x | t < f x}` when
`p = α / n` and `α < t`. -/
theorem measureReal_gt_le_exp_mul_one_add_log_fin {n : ℕ} {p q α t : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1) {f : (Fin n → Bool) → ℝ}
    (hf : IsHammingLipschitz 1 f)
    (hmean : ∫ x, f x ∂bernoulliHomMeasure (Fin n) (probParam hp hpq hsum) = 0)
    (hpα : p = α / (n : ℝ)) (hαt : α < t) :
    (bernoulliHomMeasure (Fin n) (probParam hp hpq hsum)).real {x | t < f x} ≤
      Real.exp (t * (1 + Real.log (α / t))) := by
  simpa only [Fintype.card_fin] using
    measureReal_gt_le_exp_mul_one_add_log hp hpq hsum hf hmean
      (by simpa only [Fintype.card_fin] using hpα) hαt

end TailBounds

end Papers.arxiv_2608_03687
