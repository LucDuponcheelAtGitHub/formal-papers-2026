module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2608_27326.CrystalFloquet
public import Papers.arxiv_2608_27326.TransferOperators

import PaperLib.Analysis.Fourier.AnalyticSublevel
import PaperLib.Analysis.Fourier.OscillatoryDerivativeBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Large-Lacunarity Dolgopyat Estimates and Arbitrarily Fast Dispersion

Formalization of §2.3 (`sec:fasdi`) and Theorem 1.2(2) of Leclerc–Sabri–Sahlsten,
*Arbitrarily Fast Quantum Dispersion in Long-Range Crystals*, under standard Lean axioms.
-/

public section
open MeasureTheory Set
namespace Papers.arxiv_2608_27326

/-! ### 1. Large-`λ` word sums and Dolgopyat step counts -/

/-- Normalized second-derivative word sum `∑_{j=0}^{n-1} φ''(g_{a_0...a_j}(θ)) / (μ λ²)^j`. -/
@[nolint defsWithUnderscore]
noncomputable def largeWordSum (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam)
    (θ : ℝ) : ℝ := ∑ j : Fin n, iteratedDeriv 2 φ
  (wordBranch lam (wordPrefix a (j.1 + 1) (by omega)) θ) / (μ * (lam : ℝ) ^ 2) ^ j.1
/-- Definitional unfolding of `largeWordSum`. -/
theorem largeWordSum_def (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam) :
    largeWordSum φ μ lam a = fun θ ↦ ∑ j : Fin n, iteratedDeriv 2 φ
      (wordBranch lam (wordPrefix a (j.1 + 1) (by omega)) θ) / (μ * (lam : ℝ) ^ 2) ^ j.1 := by rfl
/-- Pointwise evaluation formula for `largeWordSum`. -/
@[simp] theorem largeWordSum_apply (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam)
    (θ : ℝ) : largeWordSum φ μ lam a θ = ∑ j : Fin n, iteratedDeriv 2 φ
      (wordBranch lam (wordPrefix a (j.1 + 1) (by omega)) θ) / (μ * (lam : ℝ) ^ 2) ^ j.1 := by rfl
/-- `largeWordSum` vanishes on the empty word. -/
theorem largeWordSum_zero (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (a : Fin 0 → Fin lam) (θ : ℝ) :
    largeWordSum φ μ lam a θ = 0 := by simp
/-- `largeWordSum` on a single-letter word equals `φ''(g_a(θ))`. -/
theorem largeWordSum_one (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (a : Fin lam) (θ : ℝ) :
    largeWordSum φ μ lam (fun _ : Fin 1 ↦ a) θ = iteratedDeriv 2 φ (invBranch lam a θ) := by
  simp [show wordPrefix (fun _ : Fin 1 ↦ a) 1 (by omega) = fun _ ↦ a from
    funext fun i ↦ wordPrefix_apply _ _ _ i, wordBranch_one]
/-- Self-similarity identity for `largeWordSum` under word concatenation. -/
theorem largeWordSum_append (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) {m n : ℕ}
    (u : Fin m → Fin lam) (v : Fin n → Fin lam) (θ : ℝ) :
    largeWordSum φ μ lam (Fin.append u v) θ = largeWordSum φ μ lam u θ +
      largeWordSum φ μ lam v (wordBranch lam u θ) / (μ * (lam : ℝ) ^ 2) ^ m := by
  simp only [largeWordSum_apply, Fin.sum_univ_add, Finset.sum_div]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun i _ ↦ ?_)
  · rw [show wordPrefix (Fin.append u v) ((Fin.castAdd n i).1 + 1) (by omega) =
      wordPrefix u (i.1 + 1) (by omega) from funext fun ⟨k, hk⟩ ↦ by
        simp only [wordPrefix_apply] at hk ⊢; exact Fin.append_left u v ⟨k, by
          have := i.2; simp only [Fin.val_castAdd] at hk; omega⟩]; rfl
  · have hp : wordPrefix (Fin.append u v) ((Fin.natAdd m i).1 + 1) (by omega) =
        Fin.append u (wordPrefix v (i.1 + 1) (by omega)) := funext fun ⟨k, hk⟩ ↦ by
      simp only [wordPrefix_apply] at hk ⊢; by_cases hkm : k < m
      · exact (Fin.append_left u v ⟨k, hkm⟩).trans (Fin.append_left u _ ⟨k, hkm⟩).symm
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hkm)
        simp only [Fin.val_natAdd] at hk; exact (Fin.append_right u v ⟨r, by have := i.2; omega⟩
          ).trans ((Fin.append_right u _ ⟨r, by omega⟩).trans (wordPrefix_apply _ _ _ _)).symm
    rw [hp, wordBranch_append lam (v i).pos u _ θ, Fin.val_natAdd, pow_add,
      mul_comm _ ((μ * (lam : ℝ) ^ 2) ^ i.1), ← div_div]
/-- Cons decomposition of `largeWordSum`. -/
theorem largeWordSum_cons (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) {n : ℕ} (a : Fin lam)
    (b : Fin n → Fin lam) (θ : ℝ) :
    largeWordSum φ μ lam (Fin.cons a b) θ = iteratedDeriv 2 φ (invBranch lam a θ) +
      largeWordSum φ μ lam b (invBranch lam a θ) / (μ * (lam : ℝ) ^ 2) := by
  simp only [largeWordSum_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, div_one, Fin.val_succ,
    Finset.sum_div]; refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [show wordPrefix (Fin.cons a b) 1 (by omega) = fun _ ↦ a from
      funext fun i ↦ by rw [wordPrefix_apply, Fin.eq_zero i]; rfl, wordBranch_one]
  · rw [show wordPrefix (Fin.cons a b) (j.1 + 1 + 1) (by omega) =
      Fin.cons a (wordPrefix b (j.1 + 1) (by omega)) from funext <| Fin.cases
        (by simp [wordPrefix_apply]) fun k ↦ by
          rw [wordPrefix_apply, Fin.cons_succ, wordPrefix_apply]
          exact Fin.cons_succ (α := fun _ ↦ Fin lam) a b ⟨k.1, Nat.lt_of_lt_of_le k.2 j.2⟩,
      wordBranch_cons, pow_succ', ← div_div, div_right_comm]
/-- Exact link between `largeWordSum` and the second derivative of `wordBirkhoffPhase`. -/
theorem mul_iteratedDeriv_two_wordBirkhoffPhase_weierstrass (φ : ℝ → ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (lam : ℕ) {t : ℝ} (ht : t ≠ 0) (m : ℤ) {n : ℕ} (hφ : ContDiff ℝ 2 φ)
    (a : Fin n → Fin lam) (θ : ℝ) : (μ * (lam : ℝ) ^ 2) / (t * μ ^ n) *
      iteratedDeriv 2 (wordBirkhoffPhase lam (weierstrassPhaseSeq φ μ lam t m) a) θ =
    largeWordSum φ μ lam a θ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show wordBirkhoffPhase lam (weierstrassPhaseSeq φ μ lam t m) a = fun _ ↦ 0 from
      funext fun _ ↦ wordBirkhoffPhase_zero _ _ _ _]
  · have hlam0 : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (a ⟨0, hn⟩).pos.ne'
    rw [iteratedDeriv_wordBirkhoffPhase_weierstrass φ μ hμ lam t m le_rfl hφ a θ,
      largeWordSum_apply, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero ht (pow_ne_zero n hμ)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ' _ j.1]; field_simp [hμ, hlam0]
/-- Number of Dolgopyat iterations `n_β(t) = ⌊β ln t / |ln μ|⌋`. -/
@[nolint defsWithUnderscore]
noncomputable def dolgopyatSteps (μ β t : ℝ) : ℕ := Nat.floor (β * Real.log t / |Real.log μ|)
/-- Definitional unfolding of `dolgopyatSteps`. -/
theorem dolgopyatSteps_def (μ β t : ℝ) :
    dolgopyatSteps μ β t = Nat.floor (β * Real.log t / |Real.log μ|) := by rfl
private lemma dolgopyatSteps_mono {μ β₁ β₂ t : ℝ} (hβ : β₁ ≤ β₂) (ht : 1 ≤ t) :
    dolgopyatSteps μ β₁ t ≤ dolgopyatSteps μ β₂ t := Nat.floor_mono <|
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβ (Real.log_nonneg ht)) (abs_nonneg _)
/-- Lower bound `t ^ (-β) ≤ μ ^ dolgopyatSteps μ β t`. -/
theorem rpow_neg_le_pow_dolgopyatSteps {μ β t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hβ : 0 < β) (ht : 1 ≤ t) : t ^ (-β) ≤ μ ^ dolgopyatSteps μ β t := by
  have hl := Real.log_neg hμ0 hμ1
  have hm : (dolgopyatSteps μ β t : ℝ) * (-Real.log μ) ≤ β * Real.log t := abs_of_neg hl ▸
    (le_div_iff₀ (abs_pos.mpr hl.ne)).mp (Nat.floor_le (by positivity [Real.log_nonneg ht]))
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans_le ht), Real.rpow_def_of_pos hμ0]
  exact Real.exp_le_exp.mpr (by linarith)
/-- Upper bound `μ ^ dolgopyatSteps μ β t ≤ μ⁻¹ * t ^ (-β)`. -/
theorem pow_dolgopyatSteps_le_inv_mul_rpow_neg {μ β t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (_hβ : 0 < β) (ht : 1 ≤ t) : μ ^ dolgopyatSteps μ β t ≤ μ⁻¹ * t ^ (-β) := by
  have hl := Real.log_neg hμ0 hμ1
  have hm : β * Real.log t < ((dolgopyatSteps μ β t : ℝ) + 1) * (-Real.log μ) :=
    abs_of_neg hl ▸ (div_lt_iff₀ (abs_pos.mpr hl.ne)).mp (Nat.lt_floor_add_one _)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans_le ht), Real.rpow_def_of_pos hμ0]
  exact (Real.exp_le_exp.mpr (by linarith : Real.log μ * (dolgopyatSteps μ β t : ℝ) ≤ -Real.log μ +
    Real.log t * -β)).trans_eq (by rw [Real.exp_add, Real.exp_neg, Real.exp_log hμ0])
private lemma rpow_one_sub {x c : ℝ} (hx : 0 < x) : x ^ (1 - c) = x * x ^ (-c) := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
private lemma rpow_mul_rpow_le {t a b c : ℝ} (ht : 1 ≤ t) (h : a + b ≤ c) : t ^ a * t ^ b ≤ t ^ c :=
  (Real.rpow_add (zero_lt_one.trans_le ht) a b).symm ▸ Real.rpow_le_rpow_of_exponent_le ht h
private lemma rpow_absorb_le {K t a b c : ℝ} (ht : 1 ≤ t) (hKa : K ≤ t ^ a) (h : a + b ≤ c) :
    K * t ^ b ≤ t ^ c :=
  (mul_le_mul_of_nonneg_right hKa (by positivity)).trans (rpow_mul_rpow_le ht h)
private lemma rpow_le_self_of_one_le {x p : ℝ} (hx : 1 ≤ x) (hp : p ≤ 1) : x ^ p ≤ x :=
  (Real.rpow_le_rpow_of_exponent_le hx hp).trans_eq (Real.rpow_one x)
private lemma wordBranch_sub_eq (lam : ℕ) {m : ℕ} (w : Fin m → Fin lam) (x y : ℝ) :
    wordBranch lam w x - wordBranch lam w y = (x - y) / (lam : ℝ) ^ m := by
  rw [wordBranch_eq_add, wordBranch_eq_add lam w y, add_sub_add_left_eq_sub, sub_div]
private lemma inv_lam_pow_le_of_pow_le {μ δ κ t : ℝ} {lam d : ℕ} (hμ0 : 0 < μ) (hδ : 0 < δ)
    (hκ : 0 < κ) (ht0 : 0 < t) (hμd : μ ^ d ≤ μ⁻¹ * t ^ (-δ))
    (hlam : μ ^ (-(κ / δ)) ≤ (lam : ℝ)) : ((lam : ℝ) ^ d)⁻¹ ≤ μ ^ (-(κ / δ)) * t ^ (-κ) := by
  have hi : (lam : ℝ)⁻¹ ≤ μ ^ (κ / δ) := by
    simpa [← Real.rpow_neg hμ0.le] using inv_anti₀ (Real.rpow_pos_of_pos hμ0 _) hlam
  refine ((inv_pow (lam : ℝ) d).symm ▸ pow_le_pow_left₀ (by positivity) hi d).trans ?_
  rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hμ0.le, mul_comm, Real.rpow_mul hμ0.le,
    Real.rpow_natCast]; refine (Real.rpow_le_rpow (by positivity) hμd (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one, ← Real.rpow_mul hμ0.le,
    ← Real.rpow_mul ht0.le, neg_one_mul]; congr 2; field_simp [hδ.ne']
private lemma inv_lam_pow_dolgopyatSteps_sub_le {μ β₁ β₂ κ t : ℝ} {lam : ℕ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hκ : 0 < κ) (ht : 1 ≤ t)
    (hlam : μ ^ (-(κ / (β₂ - β₁))) ≤ (lam : ℝ)) :
    ((lam : ℝ) ^ (dolgopyatSteps μ β₂ t - dolgopyatSteps μ β₁ t))⁻¹ ≤
      μ ^ (-(κ / (β₂ - β₁))) * t ^ (-κ) :=
  inv_lam_pow_le_of_pow_le hμ0 (sub_pos.mpr hβ) hκ (zero_lt_one.trans_le ht)
    ((eq_div_of_mul_eq (pow_ne_zero _ hμ0.ne') (by rw [← pow_add,
      Nat.sub_add_cancel (dolgopyatSteps_mono hβ.le ht)])).trans_le <| (div_le_div₀ (by positivity)
      (pow_dolgopyatSteps_le_inv_mul_rpow_neg hμ0 hμ1 (hβ₁.trans hβ) ht)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _)
      (rpow_neg_le_pow_dolgopyatSteps hμ0 hμ1 hβ₁ ht)).trans_eq
      (by rw [mul_div_assoc, ← Real.rpow_sub (zero_lt_one.trans_le ht)]; congr 2; ring)) hlam
private lemma norm_exp_I_mul_real_eq_one (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private lemma le_rpow_of_div_rpow_le {a t c γ : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hγ : 0 < γ)
    (h : a ^ (c / γ) ≤ t) : a ≤ t ^ (γ / c) :=
  (by rw [← Real.rpow_mul ha, show (c / γ) * (γ / c) = 1 by field_simp [hc.ne', hγ.ne'],
    Real.rpow_one] : a = (a ^ (c / γ)) ^ (γ / c)) ▸
      Real.rpow_le_rpow (by positivity) h (by positivity)
private lemma le_rpow_inv_of_pow_le {a t : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : n ≠ 0) (h : a ^ n ≤ t) :
    a ≤ t ^ (1 / (n : ℝ)) := le_rpow_of_div_rpow_le ha
  (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) zero_lt_one (by rwa [div_one, Real.rpow_natCast])

/-! ### 2. Non-concentration, large-`λ` separation, and tree lemma -/

/-- Lemma 2.7 (`lem:analfro`): Non-concentration of non-constant periodic real-analytic maps. -/
theorem periodic_analytic_nonconcentration {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hper : Function.Periodic f 1) (hnc : ∃ x y : ℝ, f x ≠ f y) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ L ∈ Set.Ioo (0 : ℝ) 1, ∀ {u v : ℝ}, u ≤ v → v - u ≤ L →
      MeasureTheory.volume.real (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc u v) ≤
        (1 / 10 : ℝ) * (v - u) ^ γ :=
  let ⟨γ, hγ, L, hL, hbd⟩ := MeasureTheory.exists_frostman_sublevel_of_periodic_analytic hf hper hnc
  ⟨γ, hγ, L, hL, fun huv hvu ↦ (hbd huv hvu).1⟩
private lemma periodic_deriv {f : ℝ → ℝ} (hp : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := fun x ↦ by
  simpa [(funext hp : (fun y ↦ f (y + 1)) = f)] using (deriv_comp_add_const f (1 : ℝ) x).symm
private lemma periodic_iteratedDeriv {f : ℝ → ℝ} (hp : Function.Periodic f 1) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) 1 := Nat.rec (by simpa using hp)
  (fun _ ih ↦ by simpa only [iteratedDeriv_succ] using periodic_deriv ih) k
private lemma analyticOnNhd_iteratedDeriv {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (k : ℕ) :
    AnalyticOnNhd ℝ (iteratedDeriv k f) Set.univ :=
  Nat.rec (by simpa using hf) (fun _ ih ↦ by simpa only [iteratedDeriv_succ] using ih.deriv) k
private lemma abs_sub_iteratedDeriv2_le {φ : ℝ → ℝ} {M₃ : ℝ} (hφ : AnalyticOnNhd ℝ φ Set.univ)
    (hM₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ M₃) (x y : ℝ) :
    |iteratedDeriv 2 φ x - iteratedDeriv 2 φ y| ≤ M₃ * |x - y| := by
  have hd z : HasDerivAt (iteratedDeriv 2 φ) (iteratedDeriv 3 φ z) z := by
    simpa [iteratedDeriv_succ] using
      ((analyticOnNhd_iteratedDeriv hφ 2) z (Set.mem_univ z)).differentiableAt.hasDerivAt
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦
    (hd z).differentiableAt) (fun z _ ↦ by simpa [Real.norm_eq_abs, (hd z).deriv] using hM₃ z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
/-- If `φ` is `C²`, `1`-periodic, and non-constant, then `φ''` is non-constant. -/
theorem iteratedDeriv_two_nonconstant_of_periodic {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper : Function.Periodic φ 1) (hnc : ∃ x y : ℝ, φ x ≠ φ y) :
    ∃ x y : ℝ, iteratedDeriv 2 φ x ≠ iteratedDeriv 2 φ y := by
  by_contra hall; push Not at hall
  have hφ1 := hφ.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ 2)
  have hφd1 : ContDiff ℝ 1 (deriv φ) := ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2
  have hrolle {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f 1) : ∃ ξ, deriv f ξ = 0 :=
    let ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f (deriv f) zero_lt_one hf.continuous.continuousOn
      fun z _ ↦ (hf.differentiable one_ne_zero z).hasDerivAt
    ⟨ξ, by simpa [show f 1 = f 0 by simpa using hp 0] using hξ⟩
  obtain ⟨ξ, hξ⟩ := hrolle hφd1 (periodic_deriv hper); obtain ⟨η, hη⟩ := hrolle hφ1 hper
  exact hnc.elim fun x ⟨y, hne⟩ ↦ hne <| is_const_of_deriv_eq_zero (hφ1.differentiable one_ne_zero)
    (fun z ↦ (is_const_of_deriv_eq_zero (hφd1.differentiable one_ne_zero) (fun w ↦ by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ', hall w ξ, iteratedDeriv_succ',
        iteratedDeriv_one, hξ]) z η).trans hη) x y
private lemma exists_abs_bound_of_continuous_periodic {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f 1) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M :=
  let ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hf.abs).bddAbove
  ⟨max M 0, le_max_right _ _, fun x ↦ let ⟨y, hy, hyx⟩ := hper.exists_mem_Ico₀ zero_lt_one x
    hyx ▸ (hM ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩).trans (le_max_left _ _)⟩
private lemma geom_inv_sum_le_two {r : ℝ} (hr2 : 2 ≤ r) (n : ℕ) : ∑ j : Fin n, (r⁻¹) ^ j.1 ≤ 2 := by
  have hr0 : 0 < r := by linarith
  have htel (m : ℕ) : (1 - r⁻¹) * ∑ k ∈ Finset.range m, (r⁻¹) ^ k = 1 - (r⁻¹) ^ m :=
    Nat.rec (by simp) (fun k ih ↦ by rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring) m
  rw [Fin.sum_univ_eq_sum_range]
  nlinarith [htel n, inv_anti₀ (by norm_num : (0 : ℝ) < 2) hr2,
    pow_nonneg (inv_nonneg.mpr hr0.le) n]
private lemma card_sdiff_univ_add (lam : ℕ) (D : Finset (Fin lam)) :
    (D.card : ℝ) + ((Finset.univ \ D).card : ℝ) = lam := by exact_mod_cast
  (by simpa [add_comm] using Finset.card_sdiff_add_card_inter Finset.univ D :
    D.card + (Finset.univ \ D).card = lam)
/-- Lemma 2.8 (`lem:sep`): Large-`λ` separation lemma. -/
theorem large_separation_lemma {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ Set.univ)
    (hφ_per : Function.Periodic φ 1) (hφ_nc : ∃ x y : ℝ, φ x ≠ φ y) :
    ∃ C₁ ≥ (4 : ℝ), ∃ γ_sep ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {μ : ℝ}, 0 < μ → μ < 1 → ∀ {lam : ℕ}, C₁ ≤ (lam : ℝ) → 2 ≤ μ * (lam : ℝ) →
      ∀ (target : ℝ → ℝ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
        ∃ D : Finset (Fin lam), (1 - (lam : ℝ) ^ (-γ_sep)) * (lam : ℝ) ≤ (D.card : ℝ) ∧
          ∀ a ∈ D, ∀ {m : ℕ} (b : Fin m → Fin lam), (lam : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            |largeWordSum φ μ lam (Fin.cons a b) θ - target θ| := by
  let φ2 := iteratedDeriv 2 φ
  have hφ2a := analyticOnNhd_iteratedDeriv hφ_anal 2; have hφ2p := periodic_iteratedDeriv hφ_per 2
  obtain ⟨γ_f, hγ_f, L, hL, hfro⟩ := periodic_analytic_nonconcentration hφ2a hφ2p
    (iteratedDeriv_two_nonconstant_of_periodic hφ_anal.contDiff hφ_per hφ_nc)
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_abs_bound_of_continuous_periodic hφ2a.continuous hφ2p
  obtain ⟨M₃, _, hM₃⟩ := exists_abs_bound_of_continuous_periodic
    (analyticOnNhd_iteratedDeriv hφ_anal 3).continuous (periodic_iteratedDeriv hφ_per 3)
  refine ⟨max 4 (max (M₂ ^ 2) (max (M₃ ^ 2) ((6 / L) ^ 2))), le_max_left _ _, γ_f / 2,
    ⟨half_pos hγ_f.1, by linarith [hγ_f.2]⟩, fun {μ} hμ0 _ {lam} hlamC hμlam target θ hθ ↦ ?_⟩
  simp only [max_le_iff] at hlamC; obtain ⟨hlam4, hM₂_sq, hM₃_sq, hL_sq⟩ := hlamC
  have hlam0 : (0 : ℝ) < lam := by linarith
  have hsqrt0 := Real.sqrt_pos.mpr hlam0; let δ : ℝ := (lam : ℝ) ^ (-(1 / 2 : ℝ))
  have hrp : δ = (Real.sqrt lam)⁻¹ := by dsimp [δ]; rw [Real.rpow_neg hlam0.le, ← Real.sqrt_eq_rpow]
  have hsqrt_div : Real.sqrt lam / lam = δ := by
    rw [hrp]; field_simp [hsqrt0.ne']; linarith [Real.mul_self_sqrt hlam0.le]
  let D := Finset.univ.filter fun a : Fin lam ↦ 2 * δ < |φ2 (invBranch lam a θ) - target θ|
  refine ⟨D, ?_, fun a haD m b ↦ ?_⟩
  · let u := target θ - 3 * δ; let v := target θ + 3 * δ
    let I_of (a : Fin lam) := Set.Ioo ((a : ℝ) / lam) (((a : ℝ) + 1) / lam)
    have hsub_bad : (⋃ a ∈ Finset.univ \ D, I_of a) ⊆ Icc (0 : ℝ) 1 ∩ φ2 ⁻¹' Icc u v := by
      rintro ν hν; obtain ⟨a, ha, hνa⟩ := Set.mem_iUnion₂.mp hν; dsimp only [I_of] at hνa
      have ha_le : |φ2 (invBranch lam a θ) - target θ| ≤ 2 * δ := by
        simpa [D] using (Finset.mem_sdiff.mp ha).2
      have hinv : invBranch lam a θ ∈ Icc ((a : ℝ) / lam) (((a : ℝ) + 1) / lam) := by
        rw [invBranch_apply]; exact ⟨div_le_div_of_nonneg_right (by linarith [hθ.1]) hlam0.le,
          div_le_div_of_nonneg_right (by linarith [hθ.2]) hlam0.le⟩
      rw [add_div] at hνa hinv
      have hdif := (abs_sub_iteratedDeriv2_le hφ_anal hM₃ ν (invBranch lam a θ)).trans <|
        (mul_le_mul (Real.le_sqrt_of_sq_le hM₃_sq) (abs_le.mpr ⟨by linarith [hνa.1, hinv.2],
          by linarith [hνa.2, hinv.1]⟩ : |ν - invBranch lam a θ| ≤ 1 / lam) (abs_nonneg _)
          hsqrt0.le).trans (by rw [mul_one_div, hsqrt_div])
      have hlr := abs_le.mp <| (abs_sub_le (φ2 ν) (φ2 (invBranch lam a θ)) (target θ)).trans
        (by dsimp only [φ2] at hdif ⊢; linarith : _ ≤ 3 * δ)
      exact ⟨⟨le_trans (by positivity) hνa.1.le, hνa.2.le.trans (by
        rw [← add_div]
        exact (div_le_one hlam0).mpr (by exact_mod_cast Nat.succ_le_of_lt a.2))⟩,
        ⟨by linarith [hlr.1], by linarith [hlr.2]⟩⟩
    have hvu_L : v - u ≤ L := by
      rw [show v - u = 6 / Real.sqrt lam by dsimp [u, v]; rw [hrp]; ring, div_le_iff₀ hsqrt0]
      exact ((div_le_iff₀ hL.1).mp (Real.le_sqrt_of_sq_le hL_sq)).trans_eq (mul_comm _ _)
    have hvu_rpow : (1 / 10 : ℝ) * (v - u) ^ γ_f ≤ (lam : ℝ) ^ (-(γ_f / 2)) := by
      rw [show v - u = 6 * δ by dsimp [u, v]; ring, Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul hlam0.le, show -(1 / 2 : ℝ) * γ_f = -(γ_f / 2) by ring]
      nlinarith [rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 6) hγ_f.2.le,
        Real.rpow_nonneg hlam0.le (-(γ_f / 2))]
    have hdisj : (↑(Finset.univ \ D) : Set (Fin lam)).PairwiseDisjoint I_of := fun a _ b _ h ↦ by
      rw [Function.onFun, Set.disjoint_iff]; rintro x ⟨ha, hb⟩
      have hs {p q : Fin lam} (hpq : p.1 < q.1) : ((p : ℝ) + 1) / lam ≤ (q : ℝ) / lam :=
        div_le_div_of_nonneg_right (by exact_mod_cast hpq) hlam0.le
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hpq | hpq <;>
        linarith [ha.1, ha.2, hb.1, hb.2, hs hpq]
    have hvol : volume.real (⋃ a ∈ Finset.univ \ D, I_of a) =
        ((Finset.univ \ D).card : ℝ) / lam := by
      rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)
        (fun _ _ ↦ measure_Ioo_lt_top.ne)]
      simp_rw [fun a : Fin lam ↦ (by rw [Real.volume_real_Ioo, show ((a : ℝ) + 1) / lam -
        (a : ℝ) / lam = (lam : ℝ)⁻¹ by ring, max_eq_left (inv_nonneg.mpr hlam0.le)] :
        volume.real (I_of a) = (lam : ℝ)⁻¹)]; simp [div_eq_mul_inv]
    have hbad : ((Finset.univ \ D).card : ℝ) ≤ (lam : ℝ) ^ (-(γ_f / 2)) * lam :=
      (div_le_iff₀ hlam0).mp <| hvol ▸ (measureReal_mono hsub_bad ((measure_mono
        Set.inter_subset_left).trans_lt measure_Icc_lt_top).ne).trans
        ((hfro (by dsimp [u, v]; linarith [show 0 ≤ δ by positivity]) hvu_L).trans hvu_rpow)
    linarith [card_sdiff_univ_add lam D]
  · have ha_gt : 2 * δ < |φ2 (invBranch lam a θ) - target θ| := by
      simpa [D] using (Finset.mem_filter.mp haD).2
    have hws : |largeWordSum φ μ lam b (invBranch lam a θ)| ≤ 2 * M₂ := by
      set r := μ * (lam : ℝ) ^ 2; have hr2 : 2 ≤ r := by dsimp [r]; nlinarith
      rw [largeWordSum_apply]; refine ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum
        (g := fun j : Fin m ↦ M₂ * (r⁻¹) ^ j.1) fun j _ ↦ by
          rw [abs_div, abs_of_nonneg (pow_nonneg (show 0 ≤ μ * (lam : ℝ) ^ 2 by positivity) j.1),
            div_eq_mul_inv, ← inv_pow]
          exact mul_le_mul_of_nonneg_right (hM₂ _) (by positivity)).trans ?_
      rw [← Finset.mul_sum]; linarith [mul_le_mul_of_nonneg_left (geom_inv_sum_le_two hr2 m) hM₂_nn]
    have htail : |largeWordSum φ μ lam b (invBranch lam a θ) / (μ * (lam : ℝ) ^ 2)| ≤ δ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < μ * (lam : ℝ) ^ 2)]
      exact ((div_le_div₀ (by positivity) hws (by positivity : 0 < 2 * (lam : ℝ))
        (by nlinarith)).trans_eq (by field_simp [hlam0.ne'])).trans
        ((div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le hM₂_sq) hlam0.le).trans_eq hsqrt_div)
    have htri := abs_sub_le (φ2 (invBranch lam a θ)) (largeWordSum φ μ lam (Fin.cons a b) θ)
      (target θ)
    rw [largeWordSum_cons, sub_add_cancel_left, abs_neg] at htri
    rw [largeWordSum_cons]; dsimp only [φ2] at ha_gt; linarith
private lemma card_filter_div_le_one {lam m : ℕ} (hlam : 0 < (lam : ℝ))
    (p : (Fin m → Fin lam) → Prop) [DecidablePred p] :
    ((lam : ℝ) ^ m)⁻¹ * ((Finset.univ.filter p).card : ℝ) ≤ 1 := by
  rw [inv_mul_le_iff₀ (pow_pos hlam m), mul_one]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
/-- Lemma 2.9: Large-`λ` tree lemma. -/
theorem large_tree_lemma {φ : ℝ → ℝ} {μ γ_sep : ℝ} {lam : ℕ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlam : 1 ≤ lam) (hγ : γ_sep ∈ Set.Ioo (0 : ℝ) 1)
    (hsep : ∀ (target : ℝ → ℝ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
      ∃ D : Finset (Fin lam), (1 - (lam : ℝ) ^ (-γ_sep)) * (lam : ℝ) ≤ (D.card : ℝ) ∧
        ∀ a ∈ D, ∀ {m : ℕ} (b : Fin m → Fin lam),
          (lam : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |largeWordSum φ μ lam (Fin.cons a b) θ - target θ|) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (target : ℝ → ℝ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 → ∀ {σ : ℝ}, 0 < σ →
      ((lam : ℝ) ^ n)⁻¹ * ((Finset.univ.filter fun a : Fin n → Fin lam ↦
        |largeWordSum φ μ lam a θ - target θ| < σ).card : ℝ) ≤
        (lam : ℝ) * (σ ^ (γ_sep / 2) + (lam : ℝ) ^ (-(γ_sep * (n : ℝ)))) := by
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hlam0 : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr hlam
  intro n hn; induction n, hn using Nat.le_induction with
  | base =>
    intro target θ _ σ hσ
    have h1 : (1 : ℝ) ≤ (lam : ℝ) * (lam : ℝ) ^ (-γ_sep * 1) := by
      rw [mul_one, ← rpow_one_sub hlam0]; exact Real.one_le_rpow hlam1 (by linarith [hγ.2])
    rw [mul_add, show -(γ_sep * ((1 : ℕ) : ℝ)) = -γ_sep * 1 by simp]
    linarith [card_filter_div_le_one hlam0 (fun a : Fin 1 → Fin lam ↦
      |largeWordSum φ μ lam a θ - target θ| < σ),
      mul_nonneg hlam0.le (Real.rpow_nonneg hσ.le (γ_sep / 2))]
  | succ n hn ih =>
    intro target θ hθ σ hσ
    by_cases hσ_big : (lam : ℝ) ^ (-(1 / 2 : ℝ)) < σ
    · have h1 : 1 ≤ (lam : ℝ) * σ ^ (γ_sep / 2) := (Real.one_le_rpow hlam1
        (by linarith [hγ.2])).trans <| (rpow_one_sub hlam0).symm ▸ mul_le_mul_of_nonneg_left ((by
          rw [← Real.rpow_mul hlam0.le]; congr 1; ring : (lam : ℝ) ^ (-(γ_sep / 4)) =
            ((lam : ℝ) ^ (-(1 / 2 : ℝ))) ^ (γ_sep / 2)) ▸ Real.rpow_le_rpow (by positivity)
          hσ_big.le (half_pos hγ.1).le) hlam0.le
      rw [mul_add]; linarith [card_filter_div_le_one hlam0 (fun a : Fin (n + 1) → Fin lam ↦
        |largeWordSum φ μ lam a θ - target θ| < σ),
        mul_nonneg hlam0.le (Real.rpow_nonneg hlam0.le (-(γ_sep * ((n + 1 : ℕ) : ℝ))))]
    · push Not at hσ_big; obtain ⟨D, _, hDsep⟩ := hsep target θ hθ
      let r := μ * (lam : ℝ) ^ 2; have hr : 0 < r := mul_pos hμ0 (pow_pos hlam0 2)
      let S := Finset.univ.filter fun w : Fin (n + 1) → Fin lam ↦
        |largeWordSum φ μ lam w θ - target θ| < σ
      let T (a : Fin lam) := Finset.univ.filter fun b : Fin n → Fin lam ↦
        |largeWordSum φ μ lam (Fin.cons a b) θ - target θ| < σ
      have hS_card : S.card ≤ ∑ a ∈ Finset.univ \ D, (T a).card :=
        (Finset.card_le_card fun w hw ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine Finset.mem_biUnion.mpr ⟨w 0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun haD ↦
            not_lt.mpr (hDsep (w 0) haD (Fin.tail w)) ((Fin.cons_self_tail w).symm ▸
              hw.trans_le hσ_big)⟩, Finset.mem_image.mpr ⟨Fin.tail w, by
            simpa [T, Fin.cons_self_tail] using hw, Fin.cons_self_tail w⟩⟩).trans <|
          Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      have hterm a (_ : a ∈ Finset.univ \ D) : ((lam : ℝ) ^ n)⁻¹ * ((T a).card : ℝ) ≤
          (lam : ℝ) * ((σ * r) ^ (γ_sep / 2) + (lam : ℝ) ^ (-(γ_sep * (n : ℝ)))) := by
        let target' : ℝ → ℝ := fun _ ↦ (target θ - iteratedDeriv 2 φ (invBranch lam a θ)) * r
        have heq : T a = Finset.univ.filter fun b : Fin n → Fin lam ↦
            |largeWordSum φ μ lam b (invBranch lam a θ) - target' (invBranch lam a θ)| < σ * r :=
          Finset.ext fun b ↦ by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, target', largeWordSum_cons]
            rw [show iteratedDeriv 2 φ (invBranch lam a θ) + largeWordSum φ μ lam b
              (invBranch lam a θ) / r - target θ = (largeWordSum φ μ lam b (invBranch lam a θ) -
              (target θ - iteratedDeriv 2 φ (invBranch lam a θ)) * r) / r by
              rw [sub_div, mul_div_cancel_right₀ _ hr.ne']; ring, abs_div, abs_of_pos hr,
              div_lt_iff₀ hr]
        exact heq ▸ ih target' (invBranch lam a θ) (invBranch_mem_Icc lam hlam a hθ) (mul_pos hσ hr)
      have hbad_div : (lam : ℝ)⁻¹ * ((Finset.univ \ D).card : ℝ) ≤ (lam : ℝ) ^ (-γ_sep) := by
        rw [inv_mul_le_iff₀ hlam0, mul_comm]; linarith [card_sdiff_univ_add lam D]
      have hterm1 : (lam : ℝ) ^ (-γ_sep) * (σ * r) ^ (γ_sep / 2) ≤ σ ^ (γ_sep / 2) := by
        have hr_bd : (lam : ℝ) ^ (-γ_sep) * r ^ (γ_sep / 2) ≤ 1 := by
          rw [Real.mul_rpow hμ0.le (by positivity), ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul hlam0.le, show (2 : ℕ) * (γ_sep / 2) = γ_sep by norm_num; ring,
            mul_left_comm, ← Real.rpow_add hlam0, neg_add_cancel, Real.rpow_zero, mul_one]
          exact Real.rpow_le_one hμ0.le hμ1.le (half_pos hγ.1).le
        rw [Real.mul_rpow hσ.le hr.le, mul_left_comm]
        exact (mul_le_mul_of_nonneg_left hr_bd (by positivity)).trans_eq (mul_one _)
      refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS_card) (by positivity)).trans ?_
      rw [pow_succ', mul_inv, mul_assoc, Nat.cast_sum, Finset.mul_sum]
      refine ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])) (inv_nonneg.mpr hlam0.le)).trans_eq
        (mul_assoc _ _ _).symm).trans ((mul_le_mul_of_nonneg_right hbad_div (by positivity)).trans
        ?_)
      rw [show (lam : ℝ) ^ (-γ_sep) * ((lam : ℝ) * ((σ * r) ^ (γ_sep / 2) + (lam : ℝ) ^
        (-(γ_sep * (n : ℝ))))) = (lam : ℝ) * ((lam : ℝ) ^ (-γ_sep) * (σ * r) ^ (γ_sep / 2) +
        (lam : ℝ) ^ (-γ_sep) * (lam : ℝ) ^ (-(γ_sep * (n : ℝ)))) by ring,
        ← Real.rpow_add hlam0, show -γ_sep + -(γ_sep * (n : ℝ)) = -(γ_sep * ((n + 1 : ℕ) : ℝ)) by
          push_cast; ring]
      exact mul_le_mul_of_nonneg_left (add_le_add hterm1 le_rfl) hlam0.le

/-! ### 3. Large-`λ` `L²`-Dolgopyat estimate (Theorem 2.10) -/

private lemma supNormIcc_le_c1 {t : ℝ} (ht : 0 ≤ t) (h : ℝ → ℂ) :
    supNormIcc h ≤ c1WeightedNorm t h := by
  rw [c1WeightedNorm_def]; linarith [div_nonneg (supNormIcc_nonneg (deriv h)) ht]
private lemma supNormIcc_deriv_le_c1 {t : ℝ} (ht : 0 < t) (h : ℝ → ℂ) :
    supNormIcc (deriv h) ≤ t * c1WeightedNorm t h := by
  rw [c1WeightedNorm_def]; exact (div_le_iff₀' ht).mp (by linarith [supNormIcc_nonneg h])
private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := Real.sqrt_le_iff.mpr ⟨by positivity, by
  nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
private lemma contDiff_wordBirkhoffPhase {φ : ℝ → ℝ} {μ t : ℝ} {lam n : ℕ} {m : ℤ} {k : ℕ}
    (hφ : ContDiff ℝ k φ) (w : Fin n → Fin lam) :
    ContDiff ℝ k (wordBirkhoffPhase lam (weierstrassPhaseSeq φ μ lam t m) w) :=
  (wordBirkhoffPhase_def _ _ _).symm ▸ ContDiff.sum fun _ _ ↦
    (weierstrassPhaseSeq_contDiff φ μ lam t m hφ _).comp (contDiff_wordBranch lam _)
private lemma two_le_mul_of_max {C₁ μ β : ℝ} {lam : ℕ} (hC₁ : 4 ≤ C₁) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hlam : max C₁ (μ ^ (-(2 / β))) ≤ (lam : ℝ)) : 2 ≤ μ * (lam : ℝ) := by
  have hlam4 : (4 : ℝ) ≤ lam := hC₁.trans ((le_max_left _ _).trans hlam)
  by_cases hμ_half : 1 / 2 ≤ μ; · nlinarith
  have h1 := (Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1.le (neg_le_neg ((le_div_iff₀ hβ0).mpr
    (by linarith) : (4 : ℝ) ≤ 2 / β))).trans ((le_max_right C₁ _).trans hlam)
  rw [show -(4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hμ0.le, Real.rpow_natCast] at h1
  have hμ3 : (8 : ℝ) ≤ μ * (μ ^ 4)⁻¹ := ((le_inv_comm₀ (by norm_num) (pow_pos hμ0 3)).mpr
    ((pow_le_pow_left₀ hμ0.le (by linarith : μ ≤ 1 / 2) 3).trans_eq (by norm_num))).trans_eq
    (by field_simp [hμ0.ne'])
  linarith [mul_le_mul_of_nonneg_left h1 hμ0.le]
private lemma exists_frakN_bounds {lam : ℕ} (hlam : 4 ≤ lam) {t : ℝ} (ht : 1 ≤ t) :
    let frakN := Nat.floor (Real.log t / (16 * Real.log (lam : ℝ)))
    (lam : ℝ) ^ frakN ≤ t ^ (1 / 16 : ℝ) ∧ t ^ (1 / 16 : ℝ) / (lam : ℝ) ≤ (lam : ℝ) ^ frakN := by
  intro frakN; have ht0 := zero_lt_one.trans_le ht
  have hpos : 0 < 16 * Real.log lam :=
    mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < lam) : (1 : ℝ) < lam))
  have hfl := (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg (Real.log_nonneg ht) hpos.le))
  have hlt := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one (Real.log t / (16 * Real.log lam)))
  simp only [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < lam),
    Real.rpow_def_of_pos ht0]
  exact ⟨Real.exp_le_exp.mpr (by linarith), (div_le_iff₀ (by positivity)).mpr <|
    (Real.exp_le_exp.mpr (by linarith : Real.log t * (1 / 16 : ℝ) ≤
      Real.log lam * ((frakN : ℝ) + 1))).trans_eq
      (by rw [mul_add, mul_one, Real.exp_add, Real.exp_log (by positivity)])⟩
private lemma largeWordSum_lipschitz {φ : ℝ → ℝ} {M₃ : ℝ} (hφ : AnalyticOnNhd ℝ φ Set.univ)
    (hM₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ M₃) (hM₃_nn : 0 ≤ M₃) {μ : ℝ} {lam : ℕ} (hlam : 1 ≤ lam)
    (hμlam2 : 2 ≤ μ * (lam : ℝ) ^ 2) {n : ℕ} (a : Fin n → Fin lam) (x y : ℝ) :
    |largeWordSum φ μ lam a x - largeWordSum φ μ lam a y| ≤ 2 * M₃ * |x - y| := by
  have hlam0 : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam
  set r := μ * (lam : ℝ) ^ 2; have hr0 : 0 < r := by linarith
  rw [largeWordSum_apply, largeWordSum_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| ((Finset.sum_le_sum
    (g := fun j : Fin n ↦ M₃ * |x - y| * (r⁻¹) ^ j.1) fun j _ ↦ by
      rw [← sub_div, abs_div, abs_of_pos (pow_pos hr0 _), div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_right ((abs_sub_iteratedDeriv2_le hφ hM₃ _ _).trans
        (mul_le_mul_of_nonneg_left (by
          rw [wordBranch_sub_eq, abs_div, abs_of_pos (pow_pos hlam0 _)]
          exact div_le_self (abs_nonneg _) (one_le_pow₀ (by exact_mod_cast hlam))) hM₃_nn))
        (by positivity)).trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left (geom_inv_sum_le_two hμlam2 n)
      (mul_nonneg hM₃_nn (abs_nonneg (x - y)))).trans_eq (by ring))
private noncomputable def phaseDiffExp (φ : ℝ → ℝ) (μ t : ℝ) (lam : ℕ) (m : ℤ) {n k : ℕ}
    (a b : Fin n → Fin lam) (c : Fin k → Fin lam) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((wordBirkhoffPhase lam (weierstrassPhaseSeq φ μ lam t m) a
    (wordBranch lam c θ) - wordBirkhoffPhase lam (weierstrassPhaseSeq φ μ lam t m) b
    (wordBranch lam c θ) : ℝ) : ℂ))
private lemma l2_triple_term_re_le {φ : ℝ → ℝ} {μ t β : ℝ} {lam n frakN : ℕ} {m : ℤ}
    {h : ℝ → ℂ} (hlam1 : 1 ≤ lam) (ht0 : 0 < t) (hφ_c2 : ContDiff ℝ 2 φ) (hh : ContDiff ℝ 1 h)
    (hlam_neg_n : ((lam : ℝ) ^ n)⁻¹ ≤ μ ^ (-(2 / β)) * t ^ (-2 : ℝ))
    (a b : Fin n → Fin lam) (c : Fin (2 * frakN) → Fin lam) :
    (∫ θ in (0 : ℝ)..1, phaseDiffExp φ μ t lam m a b c θ * h (wordBranch lam (Fin.append c a) θ)
      * starRingEnd ℂ (h (wordBranch lam (Fin.append c b) θ))).re ≤ (c1WeightedNorm t h) ^ 2 *
      (‖∫ θ in (0 : ℝ)..1, phaseDiffExp φ μ t lam m a b c θ‖ + 2 * μ ^ (-(2 / β)) / t) := by
  set N := c1WeightedNorm t h; have hN_nn := c1WeightedNorm_nonneg ht0.le h
  have hlam0 : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam1
  let wb (w : Fin n → Fin lam) := wordBranch lam (Fin.append c w)
  have h_app (w : Fin n → Fin lam) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
      ‖h (wb w θ) - h (wb w 0)‖ ≤ N * (μ ^ (-(2 / β)) / t) := by
    have h1 : ‖h (wb w θ) - h (wb w 0)‖ ≤ (t * N) * |wb w θ - wb w 0| := by
      simpa [Real.norm_eq_abs] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hh.differentiable one_ne_zero z) (fun z hz ↦ (norm_le_supNormIcc
          (hh.continuous_deriv le_rfl).continuousOn hz).trans (supNormIcc_deriv_le_c1 ht0 h))
        (wordBranch_mem_Icc lam hlam1 _ ⟨le_rfl, zero_le_one⟩) (wordBranch_mem_Icc lam hlam1 _ hθ)
    have h2 : |wb w θ - wb w 0| ≤ ((lam : ℝ) ^ n)⁻¹ := by
      dsimp only [wb]; rw [wordBranch_sub_eq, sub_zero, abs_div, abs_of_pos (pow_pos hlam0 _),
        abs_of_nonneg hθ.1, pow_add]
      exact (div_le_div₀ (by norm_num) hθ.2 (by positivity) (mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by exact_mod_cast hlam1)) (pow_nonneg hlam0.le _))).trans_eq (by ring)
    exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans hlam_neg_n) (by positivity))).trans_eq <|
      by rw [div_eq_mul_inv (μ ^ (-(2 / β))) t, show (-2 : ℝ) = -1 + -1 by norm_num,
        Real.rpow_add ht0, Real.rpow_neg_one]; field_simp
  let E := phaseDiffExp φ μ t lam m a b c; let z₁ := h (wb a 0); let z₂ := h (wb b 0)
  let F := fun θ ↦ E θ * h (wb a θ) * starRingEnd ℂ (h (wb b θ))
  let G := fun θ ↦ E θ * z₁ * starRingEnd ℂ z₂
  have hE : Continuous E := Complex.continuous_exp.comp <| continuous_const.mul <|
    Complex.continuous_ofReal.comp <| ((contDiff_wordBirkhoffPhase hφ_c2 a).comp
      (contDiff_wordBranch lam c)).continuous.sub ((contDiff_wordBirkhoffPhase hφ_c2 b).comp
        (contDiff_wordBranch lam c)).continuous
  have hwb (w : Fin n → Fin lam) : Continuous (fun θ ↦ h (wb w θ)) :=
    hh.continuous.comp (contDiff_wordBranch lam (Fin.append c w) (m := 1)).continuous
  have hz w {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : ‖h (wb w θ)‖ ≤ N :=
    (norm_le_supNormIcc hh.continuous.continuousOn
      (wordBranch_mem_Icc lam hlam1 _ hθ)).trans (supNormIcc_le_c1 ht0.le h)
  have hdiff : ‖(∫ θ in (0 : ℝ)..1, F θ) - (∫ θ in (0 : ℝ)..1, G θ)‖ ≤
      2 * N ^ 2 * (μ ^ (-(2 / β)) / t) := by
    have hi1 : IntervalIntegrable F volume 0 1 :=
      ((hE.mul (hwb a)).mul (Complex.continuous_conj.comp (hwb b))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable G volume 0 1 :=
      ((hE.mul_const z₁).mul_const (starRingEnd ℂ z₂)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * N ^ 2 *
      (μ ^ (-(2 / β)) / t)) fun θ hθ ↦ ?_).trans_eq (by simp)
    rw [Set.uIoc_of_le zero_le_one] at hθ; have hθ' : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
    rw [show F θ - G θ = E θ * (h (wb a θ) * starRingEnd ℂ (h (wb b θ) - z₂) +
      (h (wb a θ) - z₁) * starRingEnd ℂ z₂) by dsimp only [F, G]; rw [map_sub]; ring, norm_mul,
      show ‖E θ‖ = 1 from norm_exp_I_mul_real_eq_one _, one_mul]
    refine (norm_add_le _ _).trans ?_; simp only [norm_mul, Complex.norm_conj]
    exact (add_le_add (mul_le_mul (hz a hθ') (h_app b hθ') (norm_nonneg _) hN_nn) (mul_le_mul
      (h_app a hθ') (hz b ⟨le_rfl, zero_le_one⟩) (norm_nonneg _) ((norm_nonneg _).trans
        (h_app a hθ')))).trans_eq (by ring)
  have hG : ‖∫ θ in (0 : ℝ)..1, G θ‖ ≤ N ^ 2 * ‖∫ θ in (0 : ℝ)..1, E θ‖ := by
    rw [show (∫ θ in (0 : ℝ)..1, G θ) = (∫ θ in (0 : ℝ)..1, E θ) * (z₁ * starRingEnd ℂ z₂) by
        rw [show G = fun θ ↦ E θ * (z₁ * starRingEnd ℂ z₂) from funext fun _ ↦ by dsimp [G]; ring,
          intervalIntegral.integral_mul_const], norm_mul, norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hz a ⟨le_rfl, zero_le_one⟩)
      (hz b ⟨le_rfl, zero_le_one⟩) (norm_nonneg _) hN_nn) (norm_nonneg _)).trans_eq (by ring)
  exact ((Complex.re_le_norm _).trans (norm_le_norm_add_norm_sub' _ _)).trans
    ((add_le_add hG hdiff).trans_eq (by ring))
private lemma vdc_wordBirkhoffPhase_le {φ : ℝ → ℝ} {M₃ μ β t : ℝ} {lam n frakN : ℕ} {m : ℤ}
    (hφ_anal : AnalyticOnNhd ℝ φ Set.univ) (hM₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ M₃)
    (hM₃_nn : 0 ≤ M₃) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hlam4 : 4 ≤ lam) (hμlam2 : 2 ≤ μ * (lam : ℝ) ^ 2) (ht1 : 1 ≤ t)
    (ht_lam32 : (lam : ℝ) ^ 32 ≤ t) (ht_lip : (4 * M₃ * (lam : ℝ)) ^ 16 ≤ t)
    (hn_eq : n = dolgopyatSteps μ β t) (hn1 : 1 ≤ n)
    (hfrak_up : (lam : ℝ) ^ frakN ≤ t ^ (1 / 16 : ℝ))
    (hfrak_dn : t ^ (1 / 16 : ℝ) / (lam : ℝ) ≤ (lam : ℝ) ^ frakN)
    (a b : Fin n → Fin lam) (c : Fin (2 * frakN) → Fin lam)
    (hgap : 2 * (lam : ℝ) ^ (-(frakN : ℝ)) ≤
      |largeWordSum φ μ lam a (wordBranch lam c 0) - largeWordSum φ μ lam b (wordBranch lam c 0)|) :
    ‖∫ θ in (0 : ℝ)..1, phaseDiffExp φ μ t lam m a b c θ‖ ≤ 6 * t ^ (-(1 / 16 : ℝ)) := by
  have ht0 := zero_lt_one.trans_le ht1; have hlam1 : 1 ≤ lam := by omega
  have hlam0 : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam1
  have hφ_c2 : ContDiff ℝ 2 φ := hφ_anal.contDiff
  let T := t * μ ^ (n - 1) / (lam : ℝ) ^ (5 * frakN + 2); have hT_pos : 0 < T := by positivity
  have hT_ge : t ^ (1 / 8 : ℝ) ≤ T := by
    have hμ_ge := (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith : (-1 / 2 : ℝ) ≤ -β)).trans <|
      (hn_eq ▸ rpow_neg_le_pow_dolgopyatSteps hμ0 hμ1 hβ0 ht1).trans <| (by rw [← pow_succ,
        Nat.sub_add_cancel hn1] : μ ^ n = μ ^ (n - 1) * μ) ▸ mul_le_of_le_one_right
          (pow_nonneg hμ0.le (n - 1)) hμ1.le
    have hden5 : (lam : ℝ) ^ (5 * frakN) ≤ t ^ (5 / 16 : ℝ) := ((by rw [mul_comm, pow_mul] :
      (lam : ℝ) ^ (5 * frakN) = ((lam : ℝ) ^ frakN) ^ 5).symm ▸ (pow_le_pow_left₀ (by positivity)
        hfrak_up 5)).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num)
    have hden2 : (lam : ℝ) ^ 2 ≤ t ^ (1 / 16 : ℝ) := (le_rpow_inv_of_pow_le (by positivity)
      (by omega : 16 ≠ 0) ((pow_mul (lam : ℝ) 2 16).symm ▸ ht_lam32)).trans_eq (by norm_num)
    rw [show (1 / 8 : ℝ) = 1 + (-1 / 2) - 6 / 16 by norm_num, Real.rpow_sub ht0, Real.rpow_add ht0,
      Real.rpow_one]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hμ_ge ht0.le) (pow_pos hlam0 _)
      (pow_add (lam : ℝ) _ 2 ▸ (mul_le_mul hden5 hden2 (by positivity) (by positivity)).trans_eq
        (by rw [← Real.rpow_add ht0]; norm_num))
  let Φ := weierstrassPhaseSeq φ μ lam t m; let wb := wordBranch lam c
  let ph (w : Fin n → Fin lam) (θ : ℝ) := wordBirkhoffPhase lam Φ w (wb θ)
  let L (w : Fin n → Fin lam) (θ : ℝ) := largeWordSum φ μ lam w (wb θ)
  let ψ := fun θ ↦ (ph a θ - ph b θ) / T
  have hwc_c2 (w : Fin n → Fin lam) : ContDiff ℝ 2 (ph w) :=
    (contDiff_wordBirkhoffPhase hφ_c2 w).comp (contDiff_wordBranch lam c)
  have hψ_d2 (θ : ℝ) : iteratedDeriv 2 ψ θ = (lam : ℝ) ^ frakN * (L a θ - L b θ) := by
    have hwb_d2 w : iteratedDeriv 2 (ph w) θ =
        ((lam : ℝ) ^ (4 * frakN))⁻¹ * ((t * μ ^ n) / (μ * (lam : ℝ) ^ 2)) * L w θ := by
      rw [iteratedDeriv_wordBranch_comp lam c (contDiff_wordBirkhoffPhase hφ_c2 w) θ,
        show 2 * frakN * 2 = 4 * frakN by ring, mul_assoc]; congr 1; dsimp only [Φ, L, wb]
      rw [← mul_iteratedDeriv_two_wordBirkhoffPhase_weierstrass φ hμ0.ne' lam ht0.ne' m hφ_c2 w
        (wordBranch lam c θ)]; field_simp [hμ0.ne', hlam0.ne', ht0.ne']
    rw [show ψ = fun x ↦ T⁻¹ * (ph a x - ph b x) from funext fun _ ↦ by dsimp [ψ]; ring,
      iteratedDeriv_const_mul _ ((hwc_c2 a).sub (hwc_c2 b)).contDiffAt,
      _root_.iteratedDeriv_fun_sub (hwc_c2 a).contDiffAt (hwc_c2 b).contDiffAt,
      hwb_d2 a, hwb_d2 b, ← mul_sub, ← mul_assoc]
    congr 1; dsimp only [T]
    rw [show μ ^ n = μ ^ (n - 1) * μ by rw [← pow_succ, Nat.sub_add_cancel hn1],
      show 5 * frakN + 2 = 4 * frakN + frakN + 2 by omega, pow_add, pow_add]
    field_simp [ht0.ne', hμ0.ne', hlam0.ne']
  have hψ_ge θ (hθ : θ ∈ Icc (0 : ℝ) 1) : 1 ≤ |iteratedDeriv 2 ψ θ| := by
    rw [hψ_d2 θ]
    have h0 := (by rw [Real.rpow_neg hlam0.le, Real.rpow_natCast]; field_simp [hlam0.ne'] :
      (2 : ℝ) = (lam : ℝ) ^ frakN * (2 * (lam : ℝ) ^ (-(frakN : ℝ)))).trans_le
      (mul_le_mul_of_nonneg_left hgap (by positivity))
    have hdx : |wb θ - wb 0| ≤ ((lam : ℝ) ^ (2 * frakN))⁻¹ := by
      dsimp only [wb]; rw [wordBranch_sub_eq, sub_zero, abs_div, abs_of_pos (pow_pos hlam0 _),
        abs_of_nonneg hθ.1, div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) hθ.2
    have herr_w (w : Fin n → Fin lam) := (largeWordSum_lipschitz hφ_anal hM₃ hM₃_nn hlam1
      hμlam2 w (wb θ) (wb 0)).trans (mul_le_mul_of_nonneg_left hdx (by positivity))
    have h4M : 4 * M₃ ≤ (lam : ℝ) ^ frakN := (by field_simp [hlam0.ne'] :
      4 * M₃ = 4 * M₃ * lam / lam).trans_le <| (div_le_div_of_nonneg_right ((le_rpow_inv_of_pow_le
        (by positivity) (by omega : 16 ≠ 0) ht_lip).trans_eq (by norm_num)) hlam0.le).trans hfrak_dn
    have herr_tot : (lam : ℝ) ^ frakN * |(L a 0 - L b 0) - (L a θ - L b θ)| ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm, show (L a θ - L b θ) - (L a 0 - L b 0)
        = (L a θ - L a 0) - (L b θ - L b 0) by ring]; exact (abs_sub _ _).trans (by
          linarith [herr_w a, herr_w b]) : _ ≤ 4 * M₃ * ((lam : ℝ) ^ (2 * frakN))⁻¹)
        (by positivity)).trans ?_
      rw [two_mul frakN, pow_add]; field_simp [hlam0.ne']; exact h4M
    have htri := abs_sub_abs_le_abs_sub ((lam : ℝ) ^ frakN * (L a 0 - L b 0))
      ((lam : ℝ) ^ frakN * (L a θ - L b θ))
    rw [← mul_sub] at htri; simp_rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0.le _)] at htri ⊢
    linarith
  rw [intervalIntegral.integral_congr fun θ _ ↦ show phaseDiffExp φ μ t lam m a b c θ =
    Complex.exp (Complex.I * ((T * ψ θ : ℝ) : ℂ)) from by
      dsimp [phaseDiffExp, ψ, ph, Φ, wb]; rw [mul_div_cancel₀ _ hT_pos.ne']]
  refine (MeasureTheory.norm_integral_exp_I_le_of_two_le_iteratedDeriv_ge (k := 2) le_rfl
    zero_le_one zero_lt_one hT_pos.ne' (ContDiff.div_const ((hwc_c2 a).sub (hwc_c2 b)) T)
    hψ_ge).trans ?_
  rw [MeasureTheory.higherVanDerCorputConst_two, abs_of_pos hT_pos, mul_one,
    show -(1 / ((2 : ℕ) : ℝ)) = -(1 / 2 : ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht0 _) hT_ge
    (by norm_num)).trans_eq (by rw [← Real.rpow_mul ht0.le]; norm_num)) (by norm_num)
/-- Theorem 2.10: Large-`λ` `L²`-Dolgopyat estimate. -/
theorem large_L2_dolgopyat {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ Set.univ)
    (hφ_per : Function.Periodic φ 1) (hφ_nc : ∃ x y : ℝ, φ x ≠ φ y) :
    ∃ C₁ ≥ (4 : ℝ), ∃ γ_sep ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {μ : ℝ}, 0 < μ → μ < 1 → ∀ {β : ℝ}, 0 < β → β ≤ 1 / 2 →
      ∀ {lam : ℕ}, max C₁ (μ ^ (-(2 / β))) ≤ (lam : ℝ) →
      ∃ t₀ ≥ (1 : ℝ), ∀ t ≥ t₀, ∀ m : ℤ, ∀ h : ℝ → ℂ, ContDiff ℝ 1 h →
        ∫ θ in (0 : ℝ)..1, ‖iterTwistedTransferOp lam (weierstrassPhaseSeq φ μ lam t m)
          (dolgopyatSteps μ β t) h θ‖ ^ 2 ≤ (c1WeightedNorm t h) ^ 2 / t ^ (γ_sep / 33) := by
  obtain ⟨C₁, hC₁, γ_sep, hγ, hsep⟩ := large_separation_lemma hφ_anal hφ_per hφ_nc
  have hφ_c2 : ContDiff ℝ 2 φ := hφ_anal.contDiff
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_abs_bound_of_continuous_periodic
    (analyticOnNhd_iteratedDeriv hφ_anal 3).continuous (periodic_iteratedDeriv hφ_per 3)
  refine ⟨C₁, hC₁, γ_sep, hγ, fun {μ} hμ0 hμ1 {β} hβ0 hβ1 {lam} hlam ↦ ?_⟩
  have hlamC := (le_max_left C₁ (μ ^ (-(2 / β)))).trans hlam
  have hlam4 : 4 ≤ lam := by exact_mod_cast hC₁.trans hlamC
  have hlam1 : 1 ≤ lam := by omega
  have hlam0 : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam1
  have hμlam := two_le_mul_of_max hC₁ hμ0 hμ1 hβ0 hβ1 hlam
  have hμlam2 : 2 ≤ μ * (lam : ℝ) ^ 2 := by nlinarith
  let B := 6 + 2 * (lam : ℝ) ^ 2 + (lam : ℝ) * μ ^ (-(2 * γ_sep / β))
  let K := 2 * μ ^ (-(2 / β)) + B
  let t₀ := max 1 (max (μ ^ (-(1 / β))) (max ((lam : ℝ) ^ 32)
    (max ((4 * M₃ * lam) ^ 16) (max 1 K ^ (1056 / γ_sep)))))
  refine ⟨t₀, le_max_left _ _, fun t ht m h hh ↦ ?_⟩
  simp only [t₀, max_le_iff] at ht; obtain ⟨ht1, ht_step, ht_lam32, ht_lip, ht_K⟩ := ht
  have ht0 := zero_lt_one.trans_le ht1; set n := dolgopyatSteps μ β t
  have hn1 : 1 ≤ n := Nat.le_floor <| by
    have hl := Real.log_neg hμ0 hμ1
    have hle := Real.log_le_log (Real.rpow_pos_of_pos hμ0 _) ht_step
    rw [Real.log_rpow hμ0, show -(1 / β) * Real.log μ = |Real.log μ| / β by
      rw [abs_of_neg hl]; ring] at hle
    rw [Nat.cast_one, le_div_iff₀ (abs_pos.mpr hl.ne), one_mul, mul_comm]
    exact (div_le_iff₀ hβ0).mp hle
  set frakN := Nat.floor (Real.log t / (16 * Real.log (lam : ℝ)))
  obtain ⟨hfrak_up, hfrak_dn⟩ := exists_frakN_bounds hlam4 ht1
  let Φ := weierstrassPhaseSeq φ μ lam t m
  have hexp := integral_norm_sq_iterTwistedTransferOp_eq_sum lam hlam1 Φ n frakN
    (fun j _ ↦ (weierstrassPhaseSeq_contDiff φ μ lam t m
      (hφ_c2.of_le (by norm_cast)) j).continuous.continuousOn) hh.continuous.continuousOn
  simp only [Complex.re_sum] at hexp
  have hlam_neg_n := inv_lam_pow_le_of_pow_le hμ0 hβ0 (by norm_num : (0 : ℝ) < 2) ht0
    (pow_dolgopyatSteps_le_inv_mul_rpow_neg hμ0 hμ1 hβ0 ht1) ((le_max_right _ _).trans hlam)
  let Ival (a b : Fin n → Fin lam) (c : Fin (2 * frakN) → Fin lam) :=
    ‖∫ θ in (0 : ℝ)..1, phaseDiffExp φ μ t lam m a b c θ‖
  let bad (b : Fin n → Fin lam) (c : Fin (2 * frakN) → Fin lam) :=
    Finset.univ.filter fun (a : Fin n → Fin lam) ↦
      |largeWordSum φ μ lam a (wordBranch lam c 0) -
        largeWordSum φ μ lam b (wordBranch lam c 0)| < 2 * (lam : ℝ) ^ (-(frakN : ℝ))
  have hbad_bd b c : ((lam : ℝ) ^ n)⁻¹ * ((bad b c).card : ℝ) ≤
      (2 * (lam : ℝ) ^ 2 + (lam : ℝ) * μ ^ (-(2 * γ_sep / β))) * t ^ (-(γ_sep / 32)) := by
    have hpow_le : (lam : ℝ) ^ (-(frakN : ℝ) * (γ_sep / 2)) ≤ (lam : ℝ) * t ^ (-(γ_sep / 32)) := by
      rw [show (lam : ℝ) ^ (-(frakN : ℝ) * (γ_sep / 2)) = (((lam : ℝ) ^ frakN)⁻¹) ^ (γ_sep / 2) by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hlam0.le, ← Real.rpow_mul hlam0.le]]
      refine ((Real.rpow_le_rpow (by positivity) ((inv_anti₀ (div_pos (Real.rpow_pos_of_pos ht0 _)
        hlam0) hfrak_dn).trans_eq (by rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg ht0.le]))
        (half_pos hγ.1).le).trans_eq (by rw [Real.mul_rpow hlam0.le (by positivity),
          ← Real.rpow_mul ht0.le, show -(1 / 16 : ℝ) * (γ_sep / 2) = -(γ_sep / 32) by ring])).trans
        (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by linarith) (by linarith [hγ.2]))
          (by positivity))
    have hterm1 : (lam : ℝ) * (2 * (lam : ℝ) ^ (-(frakN : ℝ))) ^ (γ_sep / 2) ≤
        2 * (lam : ℝ) ^ 2 * t ^ (-(γ_sep / 32)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hlam0.le]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (rpow_le_self_of_one_le (by norm_num)
        (by linarith [hγ.2])) hpow_le (by positivity) (by norm_num)) hlam0.le).trans_eq (by ring)
    have hterm2 : (lam : ℝ) * (lam : ℝ) ^ (-(γ_sep * (n : ℝ))) ≤
        (lam : ℝ) * μ ^ (-(2 * γ_sep / β)) * t ^ (-(γ_sep / 32)) := by
      rw [show -(γ_sep * (n : ℝ)) = -(n : ℝ) * γ_sep by ring, Real.rpow_mul hlam0.le,
        Real.rpow_neg hlam0.le, Real.rpow_natCast]
      exact (mul_le_mul_of_nonneg_left (((Real.rpow_le_rpow (by positivity) hlam_neg_n
        hγ.1.le).trans_eq (by rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hμ0.le, ← Real.rpow_mul ht0.le,
          show -(2 / β) * γ_sep = -(2 * γ_sep / β) by ring])).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hγ.1] : -2 * γ_sep ≤ -(γ_sep / 32)))
        (by positivity))) hlam0.le).trans_eq (by ring)
    exact (large_tree_lemma hμ0 hμ1 hlam1 hγ (hsep hμ0 hμ1 hlamC hμlam) hn1
      (fun _ ↦ largeWordSum φ μ lam b (wordBranch lam c 0)) (wordBranch lam c 0)
      (wordBranch_mem_Icc lam hlam1 c ⟨le_rfl, zero_le_one⟩)
      (σ := 2 * (lam : ℝ) ^ (-(frakN : ℝ))) (by positivity)).trans (by rw [mul_add]; linarith)
  have hbc_bound b c : ((lam : ℝ) ^ n)⁻¹ * ∑ a : Fin n → Fin lam, Ival a b c ≤
      B * t ^ (-(γ_sep / 32)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (bad b c)), mul_add]
    have hgood : ((lam : ℝ) ^ n)⁻¹ * ∑ a ∈ Finset.univ \ bad b c, Ival a b c ≤
        6 * t ^ (-(1 / 16 : ℝ)) := (mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _
      (6 * t ^ (-(1 / 16 : ℝ))) fun a ha ↦ vdc_wordBirkhoffPhase_le hφ_anal hM₃ hM₃_nn hμ0 hμ1
        hβ0 hβ1 hlam4 hμlam2 ht1 ht_lam32 ht_lip rfl hn1 hfrak_up hfrak_dn a b c (by
          simpa [bad] using (Finset.mem_sdiff.mp ha).2)).trans ((nsmul_eq_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp) :
        ((Finset.univ \ bad b c).card : ℝ) ≤ (lam : ℝ) ^ n) (by positivity))))
      (by positivity)).trans_eq (by field_simp [pow_ne_zero n hlam0.ne'])
    have hbad : ((lam : ℝ) ^ n)⁻¹ * ∑ a ∈ bad b c, Ival a b c ≤
        ((lam : ℝ) ^ n)⁻¹ * ((bad b c).card : ℝ) := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_card_nsmul _ _ 1 fun a _ ↦
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun θ _ ↦
          (norm_exp_I_mul_real_eq_one _).le).trans_eq (by simp)).trans_eq (by simp)) (by positivity)
    dsimp only [B]; rw [add_mul, add_mul]
    linarith [hgood, hbad, hbad_bd b c, mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      ht1 (by linarith [hγ.2] : -(1 / 16 : ℝ) ≤ -(γ_sep / 32))) (by norm_num : (0 : ℝ) ≤ 6)]
  have hsum_Ival : ((lam : ℝ) ^ (2 * n + 2 * frakN))⁻¹ * ∑ a, ∑ b, ∑ c, Ival a b c ≤
      B * t ^ (-(γ_sep / 32)) := by
    have hbc_inner (b : Fin n → Fin lam) :
        ∑ c : Fin (2 * frakN) → Fin lam, ∑ a : Fin n → Fin lam, Ival a b c ≤
          (lam : ℝ) ^ (n + 2 * frakN) * (B * t ^ (-(γ_sep / 32))) := by
      have h1 : ∀ c : Fin (2 * frakN) → Fin lam, ∑ a : Fin n → Fin lam, Ival a b c ≤
          (lam : ℝ) ^ n * (B * t ^ (-(γ_sep / 32))) := fun c ↦
        (inv_mul_le_iff₀ (pow_pos hlam0 n)).mp (hbc_bound b c)
      refine (Finset.sum_le_sum fun c _ ↦ h1 c).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← pow_add, add_comm (2 * frakN) n]
    have hbc_sum : ∑ b : Fin n → Fin lam, ∑ c : Fin (2 * frakN) → Fin lam,
        ∑ a : Fin n → Fin lam, Ival a b c ≤
        (lam : ℝ) ^ (2 * n + 2 * frakN) * (B * t ^ (-(γ_sep / 32))) := by
      refine (Finset.sum_le_sum fun b _ ↦ hbc_inner b).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← pow_add]
      congr 2; ring
    rw [show ∑ a, ∑ b, ∑ c, Ival a b c = ∑ b, ∑ c, ∑ a, Ival a b c by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    exact (inv_mul_le_iff₀ (pow_pos hlam0 _)).mpr hbc_sum
  have htriple : ∑ a : Fin n → Fin lam, ∑ b : Fin n → Fin lam, ∑ c : Fin (2 * frakN) → Fin lam,
      (∫ θ in (0 : ℝ)..1, phaseDiffExp φ μ t lam m a b c θ * h (wordBranch lam (Fin.append c a) θ)
        * starRingEnd ℂ (h (wordBranch lam (Fin.append c b) θ))).re ≤ (c1WeightedNorm t h) ^ 2 *
          ((∑ a, ∑ b, ∑ c, Ival a b c) + (lam : ℝ) ^ (2 * n + 2 * frakN) *
            (2 * μ ^ (-(2 / β)) / t)) :=
    (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
      l2_triple_term_re_le hlam1 ht0 hφ_c2 hh hlam_neg_n a b c).trans_eq (by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        rw [two_mul n, pow_add, pow_add]; ring)
  have hrem : 2 * μ ^ (-(2 / β)) / t ≤ 2 * μ ^ (-(2 / β)) * t ^ (-(γ_sep / 32)) := by
    calc 2 * μ ^ (-(2 / β)) / t = 2 * μ ^ (-(2 / β)) * t ^ (-1 : ℝ) := by
          rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ ≤ 2 * μ ^ (-(2 / β)) * t ^ (-(γ_sep / 32)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hγ.2] : (-1 : ℝ) ≤ -(γ_sep / 32)))
            (by positivity)
  exact ((hexp ▸ mul_le_mul_of_nonneg_left htriple (by positivity)).trans_eq (by
    rw [mul_left_comm, mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hlam0.ne'),
      one_mul])).trans <| (mul_le_mul_of_nonneg_left ((add_le_add hsum_Ival hrem).trans_eq
    (by dsimp [K]; ring)) (sq_nonneg _)).trans <| (mul_le_mul_of_nonneg_left (rpow_absorb_le ht1
      ((le_max_right 1 K).trans (le_rpow_of_div_rpow_le (by positivity) (by norm_num) hγ.1 ht_K))
      (by linarith : γ_sep / 1056 + -(γ_sep / 32) ≤ -(γ_sep / 33))) (sq_nonneg _)).trans_eq
      (by rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv])

/-! ### 4. Reduction from `L²` to `C¹_t` and Dolgopyat's estimate -/

private lemma norm_sq_eq_re_im (g : ℝ → ℂ) :
    (fun x ↦ ‖g x‖ ^ 2) = fun x ↦ (Complex.reCLM (g x)) ^ 2 + (Complex.imCLM (g x)) ^ 2 :=
  funext fun x ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]; rfl
private lemma abs_deriv_norm_sq_le {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    |deriv (fun y ↦ ‖g y‖ ^ 2) x| ≤ 2 * ‖g x‖ * ‖deriv g x‖ := by
  have hgx := (hg.differentiable one_ne_zero x).hasDerivAt
  have hsq : HasDerivAt (fun y ↦ ‖g y‖ ^ 2)
      (2 * ((g x).re * (deriv g x).re + (g x).im * (deriv g x).im)) x := by
    rw [norm_sq_eq_re_im g, show (fun y ↦ (Complex.reCLM (g y)) ^ 2 + (Complex.imCLM (g y)) ^ 2) =
      (Complex.reCLM ∘ g) ^ 2 + (Complex.imCLM ∘ g) ^ 2 from rfl]
    convert ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hgx).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hgx).pow 2) using 1
    simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply]; ring
  rw [hsq.deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((show (g x).re * (deriv g x).re + (g x).im * (deriv g x).im =
    (g x * starRingEnd ℂ (deriv g x)).re by simp [Complex.mul_re]) ▸
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])) (by norm_num)
/-- Lemma 2.6: Reduction from `L²`-Dolgopyat estimate to `C¹_t`-Dolgopyat estimate. -/
theorem dolgopyat_of_L2_dolgopyat {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {C₁ γ_sep : ℝ} (hC₁ : 2 ≤ C₁)
    (hγ : γ_sep ∈ Set.Ioo (0 : ℝ) 1) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hL2 : ∀ {β : ℝ}, 0 < β → β ≤ 1 / 2 → ∀ {lam : ℕ}, max C₁ (μ ^ (-(2 / β))) ≤ (lam : ℝ) →
      ∃ t₀ ≥ (1 : ℝ), ∀ t ≥ t₀, ∀ m : ℤ, ∀ h : ℝ → ℂ, ContDiff ℝ 1 h →
        ∫ θ in (0 : ℝ)..1, ‖iterTwistedTransferOp lam (weierstrassPhaseSeq φ μ lam t m)
          (dolgopyatSteps μ β t) h θ‖ ^ 2 ≤ (c1WeightedNorm t h) ^ 2 / t ^ (γ_sep / 33)) :
    ∀ {β : ℝ}, 0 < β → β ≤ 1 → ∀ {lam : ℕ}, max C₁ (μ ^ (-(500 / (β * γ_sep)))) ≤ (lam : ℝ) →
    ∃ t_star ≥ (1 : ℝ), ∀ t ≥ t_star, ∀ m : ℤ, ∀ h : ℝ → ℂ, ContDiff ℝ 1 h →
      c1WeightedNorm (t * μ ^ (dolgopyatSteps μ β t)) (iterTwistedTransferOp lam
        (weierstrassPhaseSeq φ μ lam t m) (dolgopyatSteps μ β t) h) ≤
        c1WeightedNorm t h / t ^ (γ_sep / 132) := by
  intro β hβ0 hβ1 lam hlam
  let ρ := γ_sep / 33; let ε := ρ / 5; let β' := β * (1 - ε); let β'' := β' / 2
  have hε0 : 0 < ε := by dsimp [ε, ρ]; linarith [hγ.1]
  have hε1 : ε < 1 / 165 := by dsimp [ε, ρ]; linarith [hγ.2]
  have hβ'0 : 0 < β' := mul_pos hβ0 (by linarith); have hβ''0 : 0 < β'' := half_pos hβ'0
  have hβ'lt := mul_lt_of_lt_one_right hβ0 (by linarith : 1 - ε < 1)
  have hlam_nat : 2 ≤ lam := by exact_mod_cast hC₁.trans ((le_max_left _ _).trans hlam)
  have hlam0 : (0 : ℝ) < lam := by positivity
  have hlam_full := (le_max_right C₁ (μ ^ (-(500 / (β * γ_sep))))).trans hlam
  have hpow_le {x : ℝ} (hx : x ≤ 500 / (β * γ_sep)) : μ ^ (-x) ≤ (lam : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1.le (neg_le_neg hx)).trans hlam_full
  have hdiv_le {a : ℝ} (ha : a ≤ 500 * (1 - ε)) : (a / (1 - ε)) / β ≤ 500 / (β * γ_sep) := by
    rw [show 500 / (β * γ_sep) = (500 / γ_sep) / β by ring]
    exact div_le_div_of_nonneg_right ((div_le_div_iff₀ (by linarith) hγ.1).mpr
      (by nlinarith [hγ.1, hγ.2])) hβ0.le
  obtain ⟨t₀, _, hL2_bd⟩ := hL2 hβ''0 (by dsimp [β'', β']; linarith) <| max_le
    ((le_max_left _ _).trans hlam) <| hpow_le <| (by dsimp [β'', β']; field_simp; norm_num :
      2 / β'' = (4 / (1 - ε)) / β).symm ▸ hdiv_le (by linarith)
  obtain ⟨M_φ, hM_φ0, hM_φ⟩ : ∃ M_φ, 0 ≤ M_φ ∧ ∀ θ ∈ Icc (0 : ℝ) 1, |deriv φ θ| ≤ M_φ :=
    let ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (hφ.continuous_deriv le_rfl).abs.continuousOn).bddAbove
    ⟨max M 0, le_max_right _ _, fun θ hθ ↦ (hM ⟨θ, hθ, rfl⟩).trans (le_max_left _ _)⟩
  let K_φ := M_φ + 2 * Real.pi * (lam : ℝ); let κ₁ : ℝ := 100 / 33; let κ₂ : ℝ := 3
  let dK := (2 / (lam : ℝ)) * K_φ; let μ₁ := μ ^ (-(κ₁ / (β - β')))
  let μ₂ := μ ^ (-(κ₂ / (β' - β'')))
  have hlam_κ₁ : μ₁ ≤ (lam : ℝ) := hpow_le <| le_of_eq
    (by dsimp [κ₁, β', ε, ρ]; field_simp [hβ0.ne', hγ.1.ne']; ring)
  have hlam_κ₂ : μ₂ ≤ (lam : ℝ) := hpow_le <| (by dsimp [β'', β']; field_simp; ring :
    κ₂ / (β' - β'') = (2 * κ₂ / (1 - ε)) / β).symm ▸ hdiv_le (by dsimp [κ₂]; linarith)
  let A₁ := 1 + dK * μ⁻¹; let A₂ := dK * μ⁻¹ * μ₁ + μ⁻¹ * μ ^ (-(500 / (β * γ_sep)))
  let A₃ := 2 * (dK + 1) * μ₂; let C_tot := A₁ * (1 + Real.sqrt A₃) + A₂
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot, A₁, A₂, A₃, dK, K_φ]; positivity
  refine ⟨max t₀ (max 1 (C_tot ^ (660 / γ_sep))), (le_max_left 1 _).trans (le_max_right _ _),
    fun t ht m h hh ↦ ?_⟩
  simp only [max_le_iff] at ht; obtain ⟨ht_t0, ht1, ht_C⟩ := ht
  have ht0 := zero_lt_one.trans_le ht1
  set n := dolgopyatSteps μ β t; set n' := dolgopyatSteps μ β' t; set n'' := dolgopyatSteps μ β'' t
  have hn'' := dolgopyatSteps_mono (μ := μ) (show β'' ≤ β' by dsimp [β'']; linarith) ht1
  have hn' := dolgopyatSteps_mono (μ := μ) (show β' ≤ β by dsimp [β']; linarith) ht1
  set d₁ := n - n'; set d₂ := n' - n''
  let Φ := weierstrassPhaseSeq φ μ lam t m; let t' := t * μ ^ n'; let t'' := t * μ ^ n''
  have ht'_ge : 1 ≤ t' := (Real.one_le_rpow ht1 (sub_nonneg.mpr (hβ'lt.le.trans hβ1))).trans <|
    (rpow_one_sub ht0).symm ▸ mul_le_mul_of_nonneg_left
      (rpow_neg_le_pow_dolgopyatSteps hμ0 hμ1 hβ'0 ht1) ht0.le
  have ht'_pos := zero_lt_one.trans_le ht'_ge
  let Φ' := weierstrassPhaseSeq φ μ lam t' (baseQuot lam m n')
  let Φ'' := weierstrassPhaseSeq φ μ lam t'' (baseQuot lam m n'')
  let g₁ := iterTwistedTransferOp lam Φ n'' h; let g₂ := iterTwistedTransferOp lam Φ n' h
  have hΦ_c1 s m₀ k := weierstrassPhaseSeq_contDiff φ μ lam s m₀ hφ k
  have hg₁_c1 := contDiff_iterTwistedTransferOp lam Φ n'' (hΦ_c1 t m) hh
  have hshift a b (hab : a ≤ b) : iterTwistedTransferOp lam Φ b h = iterTwistedTransferOp lam
      (weierstrassPhaseSeq φ μ lam (t * μ ^ a) (baseQuot lam m a)) (b - a)
      (iterTwistedTransferOp lam Φ a h) := by
    conv_lhs => rw [show b = a + (b - a) by omega, iterTwistedTransferOp_add]
    exact congrArg (fun ps ↦ iterTwistedTransferOp lam ps _ _)
      (funext fun k ↦ weierstrassPhaseSeq_shift φ μ lam t m k a)
  have hΦ_bd s (hs : 1 ≤ s) m₀ k θ (hθ : θ ∈ Icc (0 : ℝ) 1) :
      |deriv (weierstrassPhaseSeq φ μ lam s m₀ k) θ| ≤ K_φ * s := by
    linarith [weierstrassPhaseSeq_deriv_le φ μ lam s m₀ hμ0.le hμ1.le (by omega) (by linarith)
      hφ hM_φ k hθ, le_mul_of_one_le_right (by positivity : 0 ≤ 2 * Real.pi * (lam : ℝ)) hs,
      show K_φ * s = s * M_φ + 2 * Real.pi * (lam : ℝ) * s by dsimp [K_φ]; ring]
  have h_c1w : c1WeightedNorm (t * μ ^ n) (iterTwistedTransferOp lam Φ n h) ≤
      (1 + dK * t' / (t * μ ^ n)) * supNormIcc g₂ +
      (μ ^ d₁ * (lam : ℝ) ^ d₁)⁻¹ * (supNormIcc (deriv g₂) / t') := by
    rw [hshift n' n hn', show t * μ ^ n = t' * μ ^ d₁ by
      dsimp [t']; rw [mul_assoc, ← pow_add, show n' + d₁ = n by omega]]
    exact (c1WeightedNorm_iterTwistedTransferOp_le lam hlam_nat Φ' d₁ ht'_pos hμ0 (hΦ_c1 t' _)
      (fun k θ hθ ↦ hΦ_bd t' ht'_ge _ k θ hθ) (contDiff_iterTwistedTransferOp lam Φ n'
        (hΦ_c1 t m) hh)).trans_eq (by dsimp [dK]; ring)
  set N := c1WeightedNorm t h; have hN_nn := c1WeightedNorm_nonneg ht0.le h
  have h_sup := supNormIcc_le_c1 ht0.le h
  have h_dsup := (div_le_iff₀' ht0).mpr (supNormIcc_deriv_le_c1 ht0 h)
  have h_d₁_lam := inv_lam_pow_dolgopyatSteps_sub_le hμ0 hμ1 hβ'0 hβ'lt (by norm_num) ht1 hlam_κ₁
  have h_d₂_lam := inv_lam_pow_dolgopyatSteps_sub_le hμ0 hμ1 hβ''0 (by dsimp [β'']; linarith)
    (by positivity) ht1 hlam_κ₂
  have h_inv_μd₁ : (μ ^ d₁)⁻¹ ≤ μ⁻¹ * t ^ (ε * β) := by
    have hge : μ * t ^ (-(ε * β)) ≤ μ ^ d₁ := (eq_div_of_mul_eq (pow_ne_zero _ hμ0.ne')
      (by rw [← pow_add, show d₁ + n' = n by omega])).symm ▸ (div_le_div₀ (by positivity)
        (rpow_neg_le_pow_dolgopyatSteps hμ0 hμ1 hβ0 ht1) (by positivity)
        (pow_dolgopyatSteps_le_inv_mul_rpow_neg hμ0 hμ1 hβ'0 ht1)).trans_eq' (by
          rw [div_eq_mul_inv, mul_inv, inv_inv, mul_left_comm, ← div_eq_mul_inv,
            ← Real.rpow_sub ht0, show -β - -β' = -(ε * β) by dsimp [β']; ring])
    simpa [mul_inv, mul_comm _ μ⁻¹, ← Real.rpow_neg ht0.le] using
      inv_anti₀ (by positivity : 0 < μ * t ^ (-(ε * β))) hge
  have hcoeff1 : 1 + dK * t' / (t * μ ^ n) ≤ A₁ * t ^ (ε * β) := by
    rw [mul_div_assoc, show t' / (t * μ ^ n) = (μ ^ d₁)⁻¹ by
      dsimp [t']
      rw [show n = n' + d₁ by omega, pow_add, div_eq_mul_inv, mul_inv, mul_inv]
      calc t * μ ^ n' * (t⁻¹ * ((μ ^ n')⁻¹ * (μ ^ d₁)⁻¹))
          = (t * t⁻¹) * (μ ^ n' * (μ ^ n')⁻¹) * (μ ^ d₁)⁻¹ := by ring
        _ = (μ ^ d₁)⁻¹ := by
            rw [mul_inv_cancel₀ ht0.ne', mul_inv_cancel₀ (pow_ne_zero n' hμ0.ne'),
              one_mul, one_mul]]
    exact (add_le_add (Real.one_le_rpow ht1 (mul_pos hε0 hβ0).le)
      (mul_le_mul_of_nonneg_left h_inv_μd₁ (by positivity))).trans_eq (by dsimp [A₁]; ring)
  have hly_g₂ := lasota_yorke lam hlam_nat Φ n' (hΦ_c1 t m) (fun k θ hθ ↦ hΦ_bd t ht1 m k θ hθ) hh
  have hterm2 : (μ ^ d₁ * (lam : ℝ) ^ d₁)⁻¹ * (supNormIcc (deriv g₂) / t') ≤
      A₂ * N * t ^ (-(γ_sep / 110)) := by
    have h_inv_μn : (μ ^ n)⁻¹ ≤ μ⁻¹ * t ^ β := ((inv_anti₀ (Real.rpow_pos_of_pos ht0 _)
      (rpow_neg_le_pow_dolgopyatSteps hμ0 hμ1 hβ0 ht1)).trans_eq (by rw [Real.rpow_neg ht0.le,
        inv_inv])).trans (le_mul_of_one_le_left (by positivity) ((one_le_inv₀ hμ0).mpr hμ1.le))
    have h_inv_lamn : ((lam : ℝ) ^ n)⁻¹ ≤ μ ^ (-(500 / (β * γ_sep))) * t ^ (-(500 / γ_sep)) := by
      simpa [div_div, mul_comm β γ_sep] using inv_lam_pow_le_of_pow_le hμ0 hβ0
        (div_pos (by norm_num) hγ.1) ht0 (pow_dolgopyatSteps_le_inv_mul_rpow_neg hμ0 hμ1 hβ0 ht1)
        (by simpa [div_div, mul_comm β γ_sep] using hlam_full)
    have h2a := (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul h_inv_μn h_d₁_lam (by positivity)
      (by positivity)) (by positivity : 0 ≤ dK)) h_sup (supNormIcc_nonneg h) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (rpow_mul_rpow_le ht1 (by dsimp [κ₁]; linarith : β + -κ₁ ≤ -1))
        (by positivity : 0 ≤ dK * (μ⁻¹ * μ₁) * N)).trans_eq' (by ring))
    have h2b := (mul_le_mul (mul_le_mul h_inv_μn h_inv_lamn (by positivity) (by positivity)) h_dsup
      (div_nonneg (supNormIcc_nonneg _) ht0.le) (by positivity)).trans ((mul_le_mul_of_nonneg_left
      (rpow_mul_rpow_le ht1 (by linarith [le_div_self (by norm_num : (0 : ℝ) ≤ 500) hγ.1 hγ.2.le] :
        β + -(500 / γ_sep) ≤ -1)) (by positivity : 0 ≤ μ⁻¹ * μ ^ (-(500 / (β * γ_sep))) * N)
      ).trans_eq' (by ring))
    have hsplit : (μ ^ d₁ * (lam : ℝ) ^ d₁)⁻¹ * (supNormIcc (deriv g₂) / t') ≤
        dK * ((μ ^ n)⁻¹ * ((lam : ℝ) ^ d₁)⁻¹) * supNormIcc h +
          ((μ ^ n)⁻¹ * ((lam : ℝ) ^ n)⁻¹) * (supNormIcc (deriv h) / t) := by
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (supNormIcc_le hly_g₂.2.2)
        ht'_pos.le) (by positivity : 0 ≤ (μ ^ d₁ * (lam : ℝ) ^ d₁)⁻¹)).trans_eq ?_
      dsimp [dK, t']; rw [show n = n' + d₁ by omega, pow_add, pow_add]
      field_simp [ht0.ne', hlam0.ne', pow_ne_zero n' hμ0.ne', pow_ne_zero d₁ hμ0.ne',
        pow_ne_zero n' hlam0.ne', pow_ne_zero d₁ hlam0.ne']
    exact (hsplit.trans ((add_le_add h2a h2b).trans_eq (by dsimp [A₂]; ring))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1
        (by linarith [hγ.2] : (-1 : ℝ) ≤ -(γ_sep / 110))) (by positivity))
  have hg₂_sup : supNormIcc g₂ ≤ (t ^ (-(ρ / 2)) + Real.sqrt A₃ * t ^ (-1 : ℝ)) * N := by
    have hly_g₁ := lasota_yorke lam hlam_nat Φ n'' (hΦ_c1 t m)
      (fun k θ hθ ↦ hΦ_bd t ht1 m k θ hθ) hh
    have hsq_deriv x (hx : x ∈ Icc (0 : ℝ) 1) :
        |deriv (fun y ↦ ‖g₁ y‖ ^ 2) x| ≤ 2 * (dK + 1) * t * N ^ 2 :=
      (abs_deriv_norm_sq_le hg₁_c1 x).trans <| (mul_le_mul (mul_le_mul_of_nonneg_left
        ((hly_g₁.2.1 x hx).trans h_sup) (by norm_num)) ((hly_g₁.2.2 x hx).trans <| add_le_add
          (mul_le_mul_of_nonneg_left h_sup (by positivity)) (mul_le_mul ((inv_le_one₀
            (by positivity)).mpr (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ lam))))
            (supNormIcc_deriv_le_c1 ht0 h) (supNormIcc_nonneg _) (by positivity)))
        (norm_nonneg _) (by positivity)).trans_eq (by dsimp [dK]; ring)
    refine supNormIcc_le fun θ hθ ↦ ?_
    have hlam_d₂ : 2 * (dK + 1) * t * N ^ 2 / (lam : ℝ) ^ d₂ ≤ A₃ * t ^ (-2 : ℝ) * N ^ 2 := by
      rw [div_eq_mul_inv]; refine (mul_le_mul_of_nonneg_left h_d₂_lam (by positivity)).trans_eq ?_
      rw [show 2 * (dK + 1) * t * N ^ 2 * (μ₂ * t ^ (-κ₂)) = A₃ * (t ^ (1 : ℝ) * t ^ (-κ₂)) * N ^ 2
        by dsimp [A₃]; rw [Real.rpow_one]; ring, ← Real.rpow_add ht0]; dsimp [κ₂]; norm_num
    have hsq_le : ‖g₂ θ‖ ^ 2 ≤ (t ^ (-ρ) + A₃ * t ^ (-2 : ℝ)) * N ^ 2 := by
      have h2 : ∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2 ≤ t ^ (-ρ) * N ^ 2 := by
        simpa [g₁, Φ, ρ, N, div_eq_mul_inv, Real.rpow_neg ht0.le, mul_comm] using
          hL2_bd t ht_t0 m h hh
      linarith [hshift n'' n' hn'' ▸ norm_sq_iterTwistedTransferOp_le_iterTransferOpReal lam
        (by omega) Φ'' d₂ g₁ θ, (abs_le.mp (abs_iterTransferOpReal_sub_integral_le_of_deriv lam d₂
        (by omega) ((norm_sq_eq_re_im g₁).symm ▸ ((Complex.reCLM.contDiff.comp hg₁_c1).pow 2).add
          ((Complex.imCLM.contDiff.comp hg₁_c1).pow 2)) hsq_deriv hθ)).2, h2, hlam_d₂]
    refine (Real.le_sqrt_of_sq_le hsq_le).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN_nn]
    refine mul_le_mul_of_nonneg_right ((sqrt_add_le_add_sqrt (by positivity)
      (by positivity)).trans_eq ?_) hN_nn
    rw [Real.sqrt_mul (by positivity), show t ^ (-ρ) = (t ^ (-(ρ / 2))) ^ (2 : ℕ) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]; congr 1; ring,
      show t ^ (-2 : ℝ) = (t ^ (-1 : ℝ)) ^ (2 : ℕ) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]; norm_num,
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hterm1 : (1 + dK * t' / (t * μ ^ n)) * supNormIcc g₂ ≤
      A₁ * (1 + Real.sqrt A₃) * N * t ^ (-(γ_sep / 110)) := by
    have hεβ := mul_le_of_le_one_right hε0.le hβ1
    have h2 : A₁ * t ^ (ε * β) * ((t ^ (-(ρ / 2)) + Real.sqrt A₃ * t ^ (-1 : ℝ)) * N) =
        A₁ * N * (t ^ (ε * β) * t ^ (-(ρ / 2))) +
          A₁ * Real.sqrt A₃ * N * (t ^ (ε * β) * t ^ (-1 : ℝ)) := by ring
    exact ((mul_le_mul hcoeff1 hg₂_sup (supNormIcc_nonneg g₂) (by positivity)).trans_eq h2).trans <|
      (add_le_add (mul_le_mul_of_nonneg_left (rpow_mul_rpow_le ht1 (by
        dsimp [ε, ρ] at hεβ ⊢; linarith : ε * β + -(ρ / 2) ≤ -(γ_sep / 110))) (by positivity))
        (mul_le_mul_of_nonneg_left (rpow_mul_rpow_le ht1 (by
          linarith [hε1, hγ.2] : ε * β + -1 ≤ -(γ_sep / 110))) (by positivity))).trans_eq (by ring)
  exact ((h_c1w.trans (add_le_add hterm1 hterm2)).trans_eq (by dsimp [C_tot]; ring)).trans <|
    (mul_le_mul_of_nonneg_left (rpow_absorb_le ht1
      (le_rpow_of_div_rpow_le hC_tot_pos.le (by norm_num) hγ.1 ht_C)
      (by linarith : γ_sep / 660 + -(γ_sep / 110) ≤ -(γ_sep / 132))) hN_nn).trans_eq
      (by rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv])
/-- Theorem 2.5 (`thm:trueDolgopyat`): Uniform large-`λ` Dolgopyat estimate on `C¹_t`. -/
theorem dolgopyat_estimate {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ Set.univ)
    (hφ_per : Function.Periodic φ 1) (hφ_nc : ∃ x y : ℝ, φ x ≠ φ y) :
    ∃ C₁ ≥ (1 : ℝ), ∃ γ_sep ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {μ : ℝ}, 0 < μ → μ < 1 → ∀ {β : ℝ}, 0 < β → β ≤ 1 →
      ∀ {lam : ℕ}, max C₁ (μ ^ (-(500 / (β * γ_sep)))) ≤ (lam : ℝ) →
      ∃ t_star ≥ (1 : ℝ), ∀ t ≥ t_star, ∀ m : ℤ, ∀ h : ℝ → ℂ, ContDiff ℝ 1 h →
        c1WeightedNorm (t * μ ^ (dolgopyatSteps μ β t)) (iterTwistedTransferOp lam
          (weierstrassPhaseSeq φ μ lam t m) (dolgopyatSteps μ β t) h) ≤
          c1WeightedNorm t h / t ^ (γ_sep / 132) :=
  let ⟨C₁, hC₁, γ_sep, hγ, hL2⟩ := large_L2_dolgopyat hφ_anal hφ_per hφ_nc
  ⟨C₁, by linarith, γ_sep, hγ, fun {μ} hμ0 hμ1 ↦
    dolgopyat_of_L2_dolgopyat (hφ_anal.contDiff (n := 1)) (by linarith) hγ hμ0 hμ1 (@hL2 μ hμ0 hμ1)⟩

/-! ### 5. Fast dispersion for large `λ` (Theorem 1.2(2)) -/

private noncomputable def oscInt (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (t : ℝ) (m : ℤ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
    Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))
private lemma norm_oscInt_neg (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (t : ℝ) (m : ℤ) :
    ‖oscInt φ μ lam t m‖ = ‖oscInt φ μ lam (-t) (-m)‖ := by
  rw [← Complex.norm_conj]; congr 1; dsimp [oscInt]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
  simp only [map_mul, Int.cast_neg, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]
  congr 2 <;> · push_cast; ring
/-- Theorem 1.2(2) (strict exponent slack version for Corollary 1.3):
polynomial Fourier decay uniformly in `m ∈ ℤ` with rate `β > c * (ln λ / |ln μ|)`. -/
theorem main_part2_strict {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ Set.univ)
    (hφ_per : Function.Periodic φ 1) (hφ_nc : ∃ x y : ℝ, φ x ≠ φ y) :
    ∃ c > 0, ∀ {μ : ℝ}, 0 < μ → μ < 1 →
      ∃ lam_star ≥ (2 : ℝ), ∀ {lam : ℕ}, lam_star ≤ (lam : ℝ) →
        ∃ C > 0, ∃ β > c * (Real.log (lam : ℝ) / |Real.log μ|), ∀ t : ℝ, 1 ≤ |t| →
          ⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1,
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))‖ ≤ C * |t| ^ (-β) := by
  obtain ⟨C₁, hC₁, γ_sep, hγ, hdol⟩ := dolgopyat_estimate hφ_anal hφ_per hφ_nc
  let ρ := γ_sep / 132; let C₂ := 500 / γ_sep; let c := γ_sep ^ 2 / 132000
  have hC₂_pos : 0 < C₂ := div_pos (by norm_num) hγ.1
  refine ⟨c, div_pos (pow_pos hγ.1 2) (by norm_num), fun {μ} hμ0 hμ1 ↦ ?_⟩
  have hlogμ := Real.log_neg hμ0 hμ1; have hlogμ_pos := abs_pos.mpr hlogμ.ne
  refine ⟨max C₁ (max 2 (μ ^ (-C₂))), (le_max_left 2 _).trans (le_max_right _ _),
    fun {lam} hlam ↦ ?_⟩
  simp only [max_le_iff] at hlam; obtain ⟨hlamC₁, hlam2, hlam_pow⟩ := hlam
  have hlam1 : 1 ≤ lam := by exact_mod_cast (by linarith : (1 : ℝ) ≤ lam)
  have hlam0 : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam1
  let N := Nat.floor (Real.log (lam : ℝ) / (C₂ * |Real.log μ|))
  have hN_ge1 : 1 ≤ N := Nat.le_floor <| by
    rw [Nat.cast_one, one_le_div (mul_pos hC₂_pos hlogμ_pos)]
    simpa [Real.log_rpow hμ0, abs_of_neg hlogμ, neg_mul] using
      Real.log_le_log (Real.rpow_pos_of_pos hμ0 _) hlam_pow
  have hN_le := Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ lam))
    (mul_pos hC₂_pos hlogμ_pos).le)
  let β_step (j : Fin N) : ℝ := 1 / ((N - j.1 : ℕ) : ℝ)
  have hstep_ok (j : Fin N) : 0 < β_step j ∧ β_step j ≤ 1 ∧
      max C₁ (μ ^ (-(500 / (β_step j * γ_sep)))) ≤ (lam : ℝ) := by
    have hNj := Nat.sub_pos_of_lt j.2; have hNj_pos : (0 : ℝ) < ((N - j.1 : ℕ) : ℝ) := by positivity
    refine ⟨div_pos zero_lt_one hNj_pos, (div_le_one hNj_pos).mpr (by exact_mod_cast hNj),
      max_le hlamC₁ ?_⟩
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hμ0 _) hlam0, Real.log_rpow hμ0,
      show -(500 / (β_step j * γ_sep)) * Real.log μ = C₂ * ((N - j.1 : ℕ) : ℝ) * |Real.log μ|
        by dsimp [β_step, C₂]; rw [abs_of_neg hlogμ]; field_simp [hNj_pos.ne', hγ.1.ne'],
      ← le_div_iff₀ hlogμ_pos]
    exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (Nat.sub_le N j.1)).trans hN_le)
      hC₂_pos.le).trans_eq (by field_simp [hC₂_pos.ne'])
  choose T_j hT_j_ge1 hT_j using
    fun j : Fin N ↦ hdol hμ0 hμ1 (hstep_ok j).1 (hstep_ok j).2.1 (hstep_ok j).2.2
  let T_max : ℝ := 1 + ∑ j : Fin N, (T_j j) ^ N
  have hT_max_ge1 : 1 ≤ T_max := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      pow_nonneg (zero_le_one.trans (hT_j_ge1 j)) N]
  let β := ρ * (((N : ℝ) + 1) / 2)
  have hβ_pos : 0 < β := mul_pos (div_pos hγ.1 (by norm_num)) (by positivity)
  have hβ_strict : c * (Real.log (lam : ℝ) / |Real.log μ|) < β :=
    (by dsimp [c, ρ, C₂]; field_simp [hγ.1.ne']; ring : c * (Real.log (lam : ℝ) / |Real.log μ|) =
      ρ * (Real.log (lam : ℝ) / (C₂ * |Real.log μ|) / 2)).symm ▸ mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (Nat.lt_floor_add_one _) (by norm_num)) (div_pos hγ.1 (by norm_num))
  let C := T_max ^ β; have hC_ge1 := Real.one_le_rpow hT_max_ge1 hβ_pos.le
  refine ⟨C, by linarith, β, hβ_strict, fun t ht ↦ ciSup_le fun m ↦ ?_⟩
  have hpos_all s (hs : 1 ≤ s) (m₀ : ℤ) : ‖oscInt φ μ lam s m₀‖ ≤ C * s ^ (-β) := by
    by_cases hsT : T_max ≤ s
    · refine le_trans ?_ (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hC_ge1)
      have hs1 := hT_max_ge1.trans hsT; have hs0 := zero_lt_one.trans_le hs1
      let β_at (k : ℕ) : ℝ := 1 / ((N - k : ℕ) : ℝ); let Φ := weierstrassPhaseSeq φ μ lam s m₀
      let stepTime : ℕ → ℝ := Nat.rec s fun k tk ↦ tk * μ ^ (dolgopyatSteps μ (β_at k) tk)
      let stepCount : ℕ → ℕ := Nat.rec 0 fun k sk ↦ sk + dolgopyatSteps μ (β_at k) (stepTime k)
      let op (k : ℕ) := iterTwistedTransferOp lam Φ (stepCount k) (fun _ ↦ 1)
      have h_rec k (hk : k ≤ N) : stepTime k = s * μ ^ (stepCount k) ∧
          s ^ (1 - (k : ℝ) / (N : ℝ)) ≤ stepTime k ∧ ContDiff ℝ 1 (op k) ∧
          c1WeightedNorm (stepTime k) (op k) ≤
            s ^ (-ρ * ∑ i ∈ Finset.range k, (1 - (i : ℝ) / (N : ℝ))) := by
        induction k with
        | zero =>
          dsimp [op, stepTime, stepCount]; rw [iterTwistedTransferOp_zero]
          exact ⟨by simp, by simp, contDiff_const, by simp [c1WeightedNorm_def, supNormIcc_const,
            show deriv (fun _ : ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _]⟩
        | succ k ih =>
          obtain ⟨ih_time, ih_ge, ih_c1, ih_norm⟩ := ih (Nat.le_of_succ_le hk)
          have hkN : k < N := hk; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
          have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkN)
          have h_ge_next : s ^ (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ stepTime (k + 1) := by
            have h1k : 1 ≤ stepTime k := (Real.one_le_rpow hs1 (sub_nonneg.mpr
              ((div_le_one hN_pos).mpr (by exact_mod_cast hkN.le)))).trans ih_ge
            refine ((Real.rpow_le_rpow (Real.rpow_nonneg hs0.le _) ih_ge (sub_nonneg.mpr
              ((div_le_one hNk_pos).mpr (by exact_mod_cast Nat.sub_pos_of_lt hkN)))).trans <|
              (rpow_one_sub (zero_lt_one.trans_le h1k)).symm ▸ mul_le_mul_of_nonneg_left
              (rpow_neg_le_pow_dolgopyatSteps hμ0 hμ1 (div_pos zero_lt_one hNk_pos) h1k)
              (by linarith)).trans_eq' ?_
            have hne : (N : ℝ) - k ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hkN).ne'
            rw [← Real.rpow_mul hs0.le]; congr 1
            rw [Nat.cast_sub hkN.le]; push_cast; field_simp [hN_pos.ne', hne]; ring
          have h_stk_ge_Tj : T_j ⟨k, hkN⟩ ≤ stepTime k := ((le_rpow_inv_of_pow_le
            (zero_le_one.trans (hT_j_ge1 ⟨k, hkN⟩)) (by omega) ((Finset.single_le_sum (f :=
              fun j : Fin N ↦ (T_j j) ^ N) (fun j _ ↦ pow_nonneg (zero_le_one.trans
              (hT_j_ge1 j)) N) (Finset.mem_univ ⟨k, hkN⟩)).trans
              (by dsimp [T_max] at hsT; linarith))).trans
            (Real.rpow_le_rpow_of_exponent_le hs1 (by rw [sub_eq_add_neg, le_add_neg_iff_add_le,
              ← add_div, div_le_one hN_pos, add_comm]; exact_mod_cast Nat.succ_le_of_lt hkN))
            ).trans ih_ge
          have h_step_op : op (k + 1) = iterTwistedTransferOp lam (weierstrassPhaseSeq φ μ lam
              (stepTime k) (baseQuot lam m₀ (stepCount k)))
              (dolgopyatSteps μ (β_at k) (stepTime k)) (op k) := by
            dsimp [op, stepCount]; rw [iterTwistedTransferOp_add, ih_time]
            exact congrArg (fun ps ↦ iterTwistedTransferOp lam ps _ _)
              (funext fun r ↦ weierstrassPhaseSeq_shift φ μ lam s m₀ r (stepCount k))
          have h_ns := hT_j ⟨k, hkN⟩ (stepTime k) h_stk_ge_Tj (baseQuot lam m₀ (stepCount k))
            (op k) ih_c1
          change c1WeightedNorm (stepTime (k + 1)) (iterTwistedTransferOp lam _ _ (op k)) ≤
            c1WeightedNorm (stepTime k) (op k) / (stepTime k) ^ ρ at h_ns
          rw [← h_step_op, div_eq_mul_inv,
            ← Real.rpow_neg (by linarith [hT_j_ge1 ⟨k, hkN⟩])] at h_ns
          refine ⟨by change stepTime k * μ ^ _ = s * μ ^ _; rw [ih_time, mul_assoc, ← pow_add],
            h_ge_next, contDiff_iterTwistedTransferOp lam Φ _ (fun r ↦ weierstrassPhaseSeq_contDiff
              φ μ lam s m₀ (hφ_anal.contDiff (n := 1)) r) contDiff_const,
            (h_ns.trans (mul_le_mul ih_norm ((Real.rpow_le_rpow_of_nonpos
              (Real.rpow_pos_of_pos hs0 _) ih_ge (neg_nonpos.mpr (div_nonneg hγ.1.le
              (by norm_num)))).trans_eq (by rw [← Real.rpow_mul hs0.le, mul_comm]))
              (Real.rpow_nonneg (by linarith [hT_j_ge1 ⟨k, hkN⟩]) _)
              (Real.rpow_nonneg hs0.le _))).trans (rpow_mul_rpow_le hs1
              (by rw [Finset.sum_range_succ]; dsimp [ρ]; linarith [hγ.1]))⟩
      obtain ⟨_, h_time_N_ge, _, h_norm_N⟩ := h_rec N le_rfl
      have h_stN_ge1 : (1 : ℝ) ≤ stepTime N := by
        simpa [div_self (Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)] using h_time_N_ge
      have h_osc := norm_oscIntegral_le_supNorm_iterTwisted lam hlam1 φ (weierstrassFun φ μ lam) μ
        (weierstrassFun_periodic hφ_per μ lam) (weierstrassFun_continuous hφ_anal.continuous hφ_per
          (abs_lt.mpr ⟨by linarith, hμ1⟩) lam) hφ_anal.continuous (weierstrassFun_autosimilar
          hφ_anal.continuous hφ_per (abs_lt.mpr ⟨by linarith, hμ1⟩) lam) s m₀ (stepCount N)
      have hsum_i (k : ℕ) : 2 * ∑ i ∈ Finset.range k, (i : ℝ) = (k : ℝ) * ((k : ℝ) - 1) :=
        Nat.rec (by simp) (fun r ih ↦ by rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring) k
      have hsum_N : ∑ i ∈ Finset.range N, (1 - (i : ℝ) / (N : ℝ)) = ((N : ℝ) + 1) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ← Finset.sum_div, show (∑ i ∈ Finset.range N, (i : ℝ)) / N = (N - 1) / 2 by
            rw [div_eq_iff (Nat.cast_ne_zero.mpr (by omega))]; linarith [hsum_i N]]; ring
      dsimp [oscInt]; rw [intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _]
      exact h_osc.trans ((supNormIcc_le_c1 (by linarith) _).trans (h_norm_N.trans_eq <| by
        rw [hsum_N]; congr 1; dsimp [β]; ring))
    · push Not at hsT
      have h1 : ‖oscInt φ μ lam s m₀‖ ≤ 1 := (intervalIntegral.norm_integral_le_of_norm_le_const
        fun θ _ ↦ by rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (m₀ : ℂ) * (θ : ℂ) =
          Complex.I * ((2 * Real.pi * (m₀ : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_mul, norm_exp_I_mul_real_eq_one, norm_exp_I_mul_real_eq_one,
          mul_one]).trans_eq (by simp)
      exact h1.trans <| (by dsimp [C]; rw [← Real.rpow_add (by linarith), add_neg_cancel,
        Real.rpow_zero] : (1 : ℝ) = C * T_max ^ (-β)).trans_le <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) hsT.le (neg_nonpos.mpr hβ_pos.le)) (by linarith)
  rcases le_or_gt 0 t with ht_nn | ht_neg
  · rw [abs_of_nonneg ht_nn] at ht ⊢; exact hpos_all t ht m
  · rw [abs_of_neg ht_neg] at ht ⊢; change ‖oscInt φ μ lam t m‖ ≤ _
    rw [norm_oscInt_neg φ μ lam t m]; exact hpos_all (-t) ht (-m)
/-- Theorem 1.2(2) (`thm:main` part 2): Uniform polynomial Fourier decay for large `λ`. -/
theorem main_part2 {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ Set.univ)
    (hφ_per : Function.Periodic φ 1) (hφ_nc : ∃ x y : ℝ, φ x ≠ φ y) :
    ∃ c > 0, ∀ {μ : ℝ}, 0 < μ → μ < 1 →
      ∃ lam_star ≥ (2 : ℝ), ∀ {lam : ℕ}, lam_star ≤ (lam : ℝ) →
        ∃ C > 0, ∀ t : ℝ, 1 ≤ |t| →
          ⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1,
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))‖ ≤
            C * |t| ^ (-(c * (Real.log (lam : ℝ) / |Real.log μ|))) :=
  let ⟨c, hc, hs⟩ := main_part2_strict hφ_anal hφ_per hφ_nc
  ⟨c, hc, fun hμ0 hμ1 ↦ let ⟨ls, hls, hbd⟩ := hs hμ0 hμ1; ⟨ls, hls, fun hlam ↦
    let ⟨C, hC, _, hβ, hm⟩ := hbd hlam; ⟨C, hC, fun t ht ↦ (hm t ht).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hβ.le)) hC.le)⟩⟩⟩

end Papers.arxiv_2608_27326

