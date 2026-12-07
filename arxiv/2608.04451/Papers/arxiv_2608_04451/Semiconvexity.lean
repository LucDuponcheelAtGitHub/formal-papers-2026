module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.ClarkeCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Semiconvexity, Hypomonotonicity, and Gronwall Uniqueness (`arXiv:2608.04451`)

Local semiconvexity around positive-slope ReLU kinks, hypomonotonicity of Clarke subdifferentials,
and Gronwall uniqueness for Clarke differential inclusion solutions (`lem:app-semiconvex`,
`lem:app-hypomonotone`, `lem:app-local-uniqueness`).

## Main declarations

* `IsSemiconvexOn`, `isSemiconvexOn_comp_affine`
* `isSemiconvexOn_oneExampleLoss_ball`, `isSemiconvexOn_oneExampleReluLoss_nhds`,
  `isSemiconvexOn_nhds_lossFun`
* `hypomonotone_of_isSemiconvexOn`, `eqOn_of_isSemiconvexOn_diffInclusionSolOn`

## Source correspondence

* `appendix.tex` (`\label{lem:app-semiconvex}`, `\label{lem:app-hypomonotone}`,
  `\label{app:hypomonotonicity}`, `\label{lem:app-local-uniqueness}`)

## Formalization notes

None.
-/

namespace Papers.arxiv_2608_04451

open Filter Function MeasureTheory ODE Set VariationalAnalysis
open Metric (ball ball_mem_nhds ball_subset_ball isOpen_ball mem_ball mem_ball_self)
open scoped InnerProductSpace NNReal Topology

public section

section SemiconvexityDefs

variable {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Semiconvexity on `S : Set H` with constant `C`: `x ↦ f x + (C / 2) * ‖x‖ ^ 2` is convex. -/
def IsSemiconvexOn (S : Set H) (C : ℝ) (f : H → ℝ) : Prop :=
  ConvexOn ℝ S (fun x : H ↦ f x + (C / 2) * ‖x‖ ^ 2)
/-- Definitional formula for `IsSemiconvexOn`. -/
theorem isSemiconvexOn_def (S : Set H) (C : ℝ) (f : H → ℝ) :
    IsSemiconvexOn S C f ↔ ConvexOn ℝ S (fun x : H ↦ f x + (C / 2) * ‖x‖ ^ 2) := by rfl
/-- Equivalence characterization for `IsSemiconvexOn`. -/
@[simp, grind =] theorem isSemiconvexOn_iff {S : Set H} {C : ℝ} {f : H → ℝ} :
    IsSemiconvexOn S C f ↔ ConvexOn ℝ S (fun x : H ↦ f x + (C / 2) * ‖x‖ ^ 2) := by rfl
/-- Extract the underlying `ConvexOn` property from `IsSemiconvexOn`. -/
theorem IsSemiconvexOn.convexOn_add {S : Set H} {C : ℝ} {f : H → ℝ}
    (hf : IsSemiconvexOn S C f) : ConvexOn ℝ S (fun x ↦ f x + (C / 2) * ‖x‖ ^ 2) := hf
/-- Restrict `IsSemiconvexOn` to a convex subset. -/
theorem IsSemiconvexOn.mono_set {S T : Set H} {C : ℝ} {f : H → ℝ}
    (hf : IsSemiconvexOn S C f) (hTS : T ⊆ S) (hT : Convex ℝ T) : IsSemiconvexOn T C f :=
  ⟨hT, fun _ hx _ hy _ _ ha hb hab ↦ hf.2 (hTS hx) (hTS hy) ha hb hab⟩
/-- A constant function is `0`-semiconvex on any convex set. -/
theorem isSemiconvexOn_const {S : Set H} (hS : Convex ℝ S) (c : ℝ) :
    IsSemiconvexOn S 0 (fun _ ↦ c) := by rw [isSemiconvexOn_iff]; simpa using convexOn_const c hS
private lemma convexCombo_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hat : a + t = 1) (u v : E) :
    a * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - ‖a • u + t • v‖ ^ 2 = a * t * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg ht,
    real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  nlinarith [show a - a ^ 2 = a * t by nlinarith, show t - t ^ 2 = a * t by nlinarith, mul_comm a t]
/-- Increasing the semiconvexity constant preserves `IsSemiconvexOn`. -/
theorem IsSemiconvexOn.mono_const {S : Set H} {C₁ C₂ : ℝ} {f : H → ℝ}
    (hf : IsSemiconvexOn S C₁ f) (hC : C₁ ≤ C₂) : IsSemiconvexOn S C₂ f :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    have h1 := hf.2 hx hy ha hb hab; simp only [smul_eq_mul] at h1 ⊢
    have h2 : 0 ≤ (C₂ - C₁) / 2 * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2) := by
      rw [convexCombo_norm_sq ha hb hab]; positivity
    linarith⟩
/-- Semiconvexity is closed under addition on convex sets. -/
theorem IsSemiconvexOn.add {S : Set H} {C₁ C₂ : ℝ} {f₁ f₂ : H → ℝ}
    (h₁ : IsSemiconvexOn S C₁ f₁) (h₂ : IsSemiconvexOn S C₂ f₂) :
    IsSemiconvexOn S (C₁ + C₂) (fun x ↦ f₁ x + f₂ x) :=
  ⟨h₁.1, fun x hx y hy a b ha hb hab ↦ by
    have ha1 := h₁.2 hx hy ha hb hab; have ha2 := h₂.2 hx hy ha hb hab
    simp only [smul_eq_mul] at ha1 ha2 ⊢; linarith⟩
/-- Semiconvexity scales under multiplication by a nonnegative scalar. -/
theorem IsSemiconvexOn.smul_of_nonneg {S : Set H} {C c : ℝ} {f : H → ℝ}
    (hc : 0 ≤ c) (hf : IsSemiconvexOn S C f) : IsSemiconvexOn S (c * C) (fun x ↦ c * f x) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    have h := mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hc
    simp only [smul_eq_mul] at h ⊢; linarith⟩
/-- Semiconvexity is preserved under precomposition by an affine map `x ↦ A x + b`. -/
theorem isSemiconvexOn_comp_affine {S : Set H₂} {C : ℝ} {f : H₂ → ℝ}
    (hf : IsSemiconvexOn S C f) (A : H₁ →L[ℝ] H₂) (b : H₂) :
    IsSemiconvexOn {x : H₁ | A x + b ∈ S} (max C 0 * ‖A‖ ^ 2) (fun x ↦ f (A x + b)) := by
  refine ⟨hf.1.affine_preimage ⟨fun x ↦ A x + b, A.toLinearMap, fun _ _ ↦ by
    simp [vadd_eq_add]; abel⟩, fun x hx y hy a t ha ht hat ↦ ?_⟩
  have haff : A (a • x + t • y) + b = a • (A x + b) + t • (A y + b) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, ← add_smul, hat,
      one_smul]
  have h1 := hf.2 hx hy ha ht hat; rw [← haff] at h1
  have hnorm_A := convexCombo_norm_sq ha ht hat (A x + b) (A y + b)
  rw [← haff, show (A x + b) - (A y + b) = A (x - y) by rw [map_sub]; abel] at hnorm_A
  have hq : C / 2 * (a * ‖A x + b‖ ^ 2 + t * ‖A y + b‖ ^ 2 - ‖A (a • x + t • y) + b‖ ^ 2) ≤
      max C 0 * ‖A‖ ^ 2 / 2 * (a * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - ‖a • x + t • y‖ ^ 2) := by
    rw [hnorm_A, convexCombo_norm_sq ha ht hat x y]
    have h1' := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
      (A.le_opNorm (x - y)) 2).trans_eq (mul_pow _ _ _)) (mul_nonneg ha ht)
    rcases le_total C 0 with hC | hC
    · rw [max_eq_right hC, zero_mul, zero_div, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hC zero_le_two)
        (by positivity)
    · rw [max_eq_left hC]
      exact (mul_le_mul_of_nonneg_left h1' (div_nonneg hC zero_le_two)).trans_eq (by ring)
  simp only [smul_eq_mul] at h1 ⊢; linarith

end SemiconvexityDefs


private lemma ereal_limsup_le_of_eventually_le' {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (limsup_const (f := l) b); rw [limsup_eq, limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

section SemiconvexityAndUniqueness

private lemma abs_exp_sub_exp_le {M x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | huv; · simp
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp huv
    Real.continuous_exp.continuousOn fun t _ ↦ Real.hasDerivAt_exp t
  rw [eq_div_iff (sub_pos.mpr huv).ne'] at hsl; rw [abs_sub_comm (Real.exp x),
    abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr huv)), abs_sub_comm x y,
    abs_of_pos (sub_pos.mpr huv), ← hsl]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hc.2.le.trans ((le_abs_self y).trans hy))) (sub_pos.mpr huv).le

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ da db B₁ B₂ : ℝ} (ha : |a₁ - a₂| ≤ da)
    (hb : |b₁ - b₂| ≤ db) (hb₁ : |b₁| ≤ B₁) (ha₂ : |a₂| ≤ B₂) :
    |a₁ * b₁ - a₂ * b₂| ≤ da * B₁ + B₂ * db := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hb₁ (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul ha₂ hb (abs_nonneg _) ((abs_nonneg _).trans ha₂))

section ParamSemiconvexity

variable {p : ℕ} [NeZero p]

private lemma abs_softmaxProb_sub_ite_le_one (h : ℝ) (w : VecSpace p) (c y : ZMod p) :
    |softmaxProb p h w c - if c = y then 1 else 0| ≤ 1 := by
  have h0 := (softmaxProb_pos h w c).le; have h1 := softmaxProb_le_one h w c
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma oneExampleGrad_lipschitzOn_ball (y : ZMod p) (q₀ : WithLp 2 (ℝ × VecSpace p))
    (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ q₁ ∈ ball q₀ R, ∀ q₂ ∈ ball q₀ R,
      ‖oneExampleGrad p y q₁ - oneExampleGrad p y q₂‖ ≤ L * ‖q₁ - q₂‖ := by
  let B : ℝ := ‖q₀‖ + max R 0; have hB : 0 ≤ B := by positivity
  have hbdd : ∀ q ∈ ball q₀ R, ‖q‖ ≤ B := fun q hq ↦
    by linarith [norm_sub_norm_le q q₀, le_max_left R 0, show ‖q - q₀‖ < R from hq]
  have hfst : ∀ q : WithLp 2 (ℝ × VecSpace p), |q.ofLp.1| ≤ ‖q‖ := fun q ↦ by
    simpa [Real.norm_eq_abs] using WithLp.norm_fst_le ℝ q
  have hsnd : ∀ (q : WithLp 2 (ℝ × VecSpace p)) (c : ZMod p), |q.ofLp.2 c| ≤ ‖q‖ := fun q c ↦ by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q.ofLp.2 c).trans (WithLp.norm_snd_le ℝ q)
  let Ke : ℝ := 2 * B * Real.exp (B * B); let Kq : ℝ := Real.exp (B * B) * ((1 + p) * Ke)
  let K₁ : ℝ := p * (B * Kq + 1) + 1; let K₂ : ℝ := Real.sqrt p * (1 + B * Kq)
  refine ⟨K₁ + K₂, by positivity, fun q₁ h₁ q₂ h₂ ↦ ?_⟩
  let h₁s := q₁.ofLp.1; let w₁ := q₁.ofLp.2; let h₂s := q₂.ofLp.1; let w₂ := q₂.ofLp.2
  let P₁ := softmaxProb p h₁s w₁; let P₂ := softmaxProb p h₂s w₂
  have hq₁B := hbdd q₁ h₁; have hq₂B := hbdd q₂ h₂
  have hmul : ∀ q ∈ ball q₀ R, ∀ c : ZMod p, |q.ofLp.1 * q.ofLp.2 c| ≤ B * B := fun q hq c ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hfst q).trans (hbdd q hq)) ((hsnd q c).trans (hbdd q hq)) (abs_nonneg _) hB
  have hexp : ∀ c : ZMod p, |Real.exp (h₁s * w₁ c) - Real.exp (h₂s * w₂ c)| ≤ Ke * ‖q₁ - q₂‖ :=
    fun c ↦ by
      have hd : |h₁s * w₁ c - h₂s * w₂ c| ≤ 2 * B * ‖q₁ - q₂‖ := (abs_mul_sub_mul_le
        (hfst (q₁ - q₂)) (hsnd (q₁ - q₂) c) ((hsnd q₁ c).trans hq₁B)
        ((hfst q₂).trans hq₂B)).trans_eq (by ring)
      exact (abs_exp_sub_exp_le (hmul q₁ h₁ c) (hmul q₂ h₂ c)).trans
        ((mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans_eq (by dsimp [Ke]; ring))
  have hS_inv : (∑ c : ZMod p, Real.exp (h₁s * w₁ c))⁻¹ ≤ Real.exp (B * B) := by
    have hlo := (Real.exp_le_exp.mpr (neg_le_of_abs_le (hmul q₁ h₁ 0))).trans (Finset.single_le_sum
      (fun c _ ↦ (Real.exp_pos (h₁s * w₁ c)).le) (Finset.mem_univ (0 : ZMod p)))
    simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) hlo
  have hq₂1 : ∀ c : ZMod p, |P₂ c| ≤ 1 := fun c ↦ by
    rw [abs_of_nonneg (softmaxProb_pos h₂s w₂ c).le]; exact softmaxProb_le_one h₂s w₂ c
  have hprob : ∀ c : ZMod p, |P₁ c - P₂ c| ≤ Kq * ‖q₁ - q₂‖ := fun c ↦ by
    set S₁ := ∑ d : ZMod p, Real.exp (h₁s * w₁ d); set S₂ := ∑ d : ZMod p, Real.exp (h₂s * w₂ d)
    have hS₁ : 0 < S₁ := sum_exp_pos h₁s w₁; have hS₂ : 0 < S₂ := sum_exp_pos h₂s w₂
    have hSdiff : |S₁ - S₂| ≤ (p : ℝ) * (Ke * ‖q₁ - q₂‖) := by
      rw [← Finset.sum_sub_distrib]; exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun d _ ↦ hexp d).trans_eq (by simp [ZMod.card]))
    have hid : P₁ c - P₂ c =
        ((Real.exp (h₁s * w₁ c) - Real.exp (h₂s * w₂ c)) - P₂ c * (S₁ - S₂)) / S₁ := by
      simp only [P₁, P₂, softmaxProb_def]; change Real.exp (h₁s * w₁ c) / S₁ -
        Real.exp (h₂s * w₂ c) / S₂ = _ / S₁; field_simp [hS₁.ne', hS₂.ne']; ring
    rw [hid, abs_div, abs_of_pos hS₁, div_eq_inv_mul]
    have hnum : |Real.exp (h₁s * w₁ c) - Real.exp (h₂s * w₂ c) - P₂ c * (S₁ - S₂)| ≤
        (1 + p) * Ke * ‖q₁ - q₂‖ := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul]
      exact (add_le_add (hexp c) (mul_le_mul (hq₂1 c) hSdiff (abs_nonneg _) zero_le_one)).trans_eq
        (by ring)
    exact (mul_le_mul hS_inv hnum (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by dsimp [Kq]; ring)
  have hd₁ : |(oneExampleGrad p y q₁ - oneExampleGrad p y q₂).ofLp.1| ≤ K₁ * ‖q₁ - q₂‖ := by
    rw [WithLp.ofLp_sub, Prod.fst_sub, oneExampleGrad_def, oneExampleGrad_def]
    change |lossSlope p y h₁s w₁ - lossSlope p y h₂s w₂| ≤ _
    rw [lossSlope_def, lossSlope_def, show (∑ c : ZMod p, P₁ c * w₁ c - w₁ y) -
        (∑ c : ZMod p, P₂ c * w₂ c - w₂ y) = (∑ c : ZMod p, (P₁ c * w₁ c - P₂ c * w₂ c)) -
          (w₁ y - w₂ y) by rw [Finset.sum_sub_distrib]; ring]
    have hterm : ∀ c : ZMod p, |P₁ c * w₁ c - P₂ c * w₂ c| ≤ (B * Kq + 1) * ‖q₁ - q₂‖ := fun c ↦
      (abs_mul_sub_mul_le (hprob c) (hsnd (q₁ - q₂) c) ((hsnd q₁ c).trans hq₁B)
        (hq₂1 c)).trans_eq (by ring)
    have hsum_t : |∑ c : ZMod p, (P₁ c * w₁ c - P₂ c * w₂ c)| ≤ (p : ℝ) * ((B * Kq + 1) *
        ‖q₁ - q₂‖) := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ ↦
      hterm c).trans_eq (by simp [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]))
    exact ((abs_sub _ _).trans (add_le_add hsum_t (hsnd (q₁ - q₂) y))).trans_eq
      (by dsimp [K₁]; ring)
  have hd₂ : ‖(oneExampleGrad p y q₁ - oneExampleGrad p y q₂).ofLp.2‖ ≤ K₂ * ‖q₁ - q₂‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ c : ZMod p, ‖(oneExampleGrad p y q₁ - oneExampleGrad p y q₂).ofLp.2 c‖ ^ 2 ≤
        ((1 + B * Kq) * ‖q₁ - q₂‖) ^ 2 := fun c ↦ by
      rw [Real.norm_eq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [WithLp.ofLp_sub, Prod.snd_sub, PiLp.sub_apply, oneExampleGrad_def, oneExampleGrad_def]
      change |h₁s * (P₁ c - if c = y then 1 else 0) - h₂s * (P₂ c - if c = y then 1 else 0)| ≤ _
      exact (abs_mul_sub_mul_le (hfst (q₁ - q₂)) (by simpa [sub_sub_sub_cancel_right] using hprob c)
        (abs_softmaxProb_sub_ite_le_one h₁s w₁ c y) ((hfst q₂).trans hq₂B)).trans_eq (by ring)
    exact (Finset.sum_le_sum fun c _ ↦ hcoord c).trans_eq (by
      simp only [K₂, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg p)]; ring)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖(oneExampleGrad p y q₁ - oneExampleGrad p y q₂).fst‖ ≤ K₁ * ‖q₁ - q₂‖ := hd₁
  have h2 : ‖(oneExampleGrad p y q₁ - oneExampleGrad p y q₂).snd‖ ≤ K₂ * ‖q₁ - q₂‖ := hd₂
  nlinarith [norm_nonneg (oneExampleGrad p y q₁ - oneExampleGrad p y q₂).fst,
    norm_nonneg (oneExampleGrad p y q₁ - oneExampleGrad p y q₂).snd, norm_nonneg (q₁ - q₂)]
/-- Smooth single-example loss `oneExampleLoss p y` is semiconvex on every metric ball. -/
theorem isSemiconvexOn_oneExampleLoss_ball (y : ZMod p) (q₀ : WithLp 2 (ℝ × VecSpace p))
    (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ IsSemiconvexOn (ball q₀ R) C (oneExampleLoss p y) := by
  obtain ⟨L, hL0, hL⟩ := oneExampleGrad_lipschitzOn_ball y q₀ R
  refine ⟨L, hL0, (strongConvexOn_iff_convex.mp ?_).congr fun q _ ↦ by
    change oneExampleLoss p y q - (-L) / 2 * ‖q‖ ^ 2 = _; ring⟩
  refine (strongConvexOn_iff_monotone_clarkeGradSubdiff isOpen_ball (convex_ball q₀ R)
    fun q _ ↦ isLocallyLipschitzAt_oneExampleLoss y q).mpr fun x hx z hz gx hgx gz hgz ↦ ?_
  rw [(hasStrictFDerivAt_oneExampleLoss y x).clarkeGradSubdiff_eq_singleton, mem_singleton_iff]
    at hgx
  rw [(hasStrictFDerivAt_oneExampleLoss y z).clarkeGradSubdiff_eq_singleton, mem_singleton_iff]
    at hgz; subst hgx hgz
  nlinarith [(abs_le.mp <| (abs_real_inner_le_norm (oneExampleGrad p y x - oneExampleGrad p y z)
    (x - z)).trans (mul_le_mul_of_nonneg_right (hL x hx z hz) (norm_nonneg _))).1]
/-- Local semiconvexity of `oneExampleReluLoss p y` near a positive-slope kink `(0, w₀)`
(`lem:app-semiconvex`). -/
theorem isSemiconvexOn_oneExampleReluLoss_nhds (y : ZMod p) {w₀ : VecSpace p}
    (hγ : 0 < kinkSlope p y w₀) : ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧
      IsSemiconvexOn (ball (WithLp.toLp 2 (0, w₀)) r) C (oneExampleReluLoss p y) := by
  let q₀ : WithLp 2 (ℝ × VecSpace p) := WithLp.toLp 2 (0, w₀)
  obtain ⟨r, hr, hpos_ball⟩ := Metric.mem_nhds_iff.mp <| ((continuous_lossSlope y).continuousAt
    (x := q₀)).eventually (lt_mem_nhds (by simpa [q₀, lossSlope_zero] using hγ))
  obtain ⟨C, hC0, hsem⟩ := isSemiconvexOn_oneExampleLoss_ball y q₀ r; refine ⟨r, hr, C, hC0, ?_⟩
  have hmax : ∀ q ∈ ball q₀ r, oneExampleReluLoss p y q = max (Real.log p) (oneExampleLoss p y q) :=
    fun q hq ↦ by
      have hball : ∀ {s : ℝ}, |s| ≤ |q.ofLp.1| → WithLp.toLp 2 (s, q.ofLp.2) ∈ ball q₀ r :=
        fun {s} hs ↦ by
          rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
            WithLp.prod_norm_sq_eq_of_L2] at hq ⊢
          have hs2 : s ^ 2 ≤ q.ofLp.1 ^ 2 := sq_le_sq.mpr hs
          change ‖s - 0‖ ^ 2 + ‖q.ofLp.2 - w₀‖ ^ 2 < r ^ 2
          change ‖q.ofLp.1 - 0‖ ^ 2 + ‖q.ofLp.2 - w₀‖ ^ 2 < r ^ 2 at hq
          simp only [sub_zero, Real.norm_eq_abs, sq_abs] at hq ⊢; linarith
      have hsl_pos : ∀ {a b : ℝ}, a < b → |a| ≤ |q.ofLp.1| → |b| ≤ |q.ofLp.1| →
          exampleLoss p y a q.ofLp.2 < exampleLoss p y b q.ofLp.2 := fun hab ha hb ↦ by
        obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope _ _ hab
          (continuous_iff_continuousAt.mpr fun t ↦
            (hasDerivAt_exampleLoss y t q.ofLp.2).continuousAt).continuousOn
          fun t _ ↦ hasDerivAt_exampleLoss y t q.ofLp.2
        have hlc : 0 < lossSlope p y c q.ofLp.2 := hpos_ball <| hball <| abs_le.mpr
          ⟨by linarith [(abs_le.mp ha).1, hc.1], by linarith [(abs_le.mp hb).2, hc.2]⟩
        rw [eq_div_iff (sub_pos.mpr hab).ne'] at hsl; nlinarith [sub_pos.mpr hab]
      rcases lt_trichotomy q.ofLp.1 0 with hneg | hz | hpos
      · rw [oneExampleReluLoss_of_nonpos hneg.le, oneExampleLoss_def, max_eq_left
          (by simpa using (hsl_pos hneg le_rfl (by simp)).le)]
      · rw [oneExampleReluLoss_of_nonpos hz.le, oneExampleLoss_def, hz, exampleLoss_zero, max_self]
      · rw [oneExampleReluLoss_of_nonneg hpos.le, oneExampleLoss_def, max_eq_right
          (by simpa using (hsl_pos hpos (by simp) le_rfl).le)]
  have hsup := ((isSemiconvexOn_const (convex_ball q₀ r) (Real.log p)).mono_const
    hC0).convexOn_add.sup hsem.convexOn_add
  rw [isSemiconvexOn_iff]; refine hsup.congr fun q hq ↦ ?_
  change max (Real.log p + C / 2 * ‖q‖ ^ 2) (oneExampleLoss p y q + C / 2 * ‖q‖ ^ 2) = _
  rw [hmax q hq, max_add_add_right]
private lemma isSemiconvexOn_finset_sum {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} (hS : Convex ℝ S) (s : Finset ι) {C : ι → ℝ} {f : ι → H → ℝ}
    (hf : ∀ i ∈ s, IsSemiconvexOn S (C i) (f i)) :
    IsSemiconvexOn S (∑ i ∈ s, C i) (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSemiconvexOn_const hS 0
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
/-- Local semiconvexity of `lossFun p` around any point whose zero-preactivation gates all have
positive kink slopes (`lem:app-semiconvex`, `prop:app-uniqueness`). -/
theorem isSemiconvexOn_nhds_lossFun {θ₀ : ParamSpace p}
    (hθ₀ : ∀ a b : ZMod p, preact p θ₀ a b = 0 → 0 < kinkSlope p (a + b) (wPart p θ₀)) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ IsSemiconvexOn (ball θ₀ r) C (lossFun p) := by
  have hgate : ∀ a b : ZMod p, ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧
      IsSemiconvexOn (ball θ₀ r) C (gateLoss p a b) := fun a b ↦ by
    let A := gateAffineMap p a b
    rcases lt_trichotomy (preact p θ₀ a b) 0 with hneg | hz | hpos
    · obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_lt (continuous_preact a b) continuous_const).mem_nhds hneg)
      exact ⟨r, hr, 0, le_rfl, (isSemiconvexOn_const (convex_ball θ₀ r)
        (Real.log p)).convexOn_add.congr fun θ hθ ↦ by rw [gateLoss_eq_log_of_nonpos (hb hθ).le]⟩
    · obtain ⟨ρ, hρ, C₀, hC₀, hsem⟩ := isSemiconvexOn_oneExampleReluLoss_nhds (a + b) (hθ₀ a b hz)
      have hpre := isSemiconvexOn_comp_affine hsem A 0; rw [max_eq_left hC₀] at hpre
      have hcA : Continuous fun θ ↦ A θ + 0 := by fun_prop
      have hmem : (fun θ ↦ A θ + 0) ⁻¹' ball (WithLp.toLp 2 (0, wPart p θ₀)) ρ ∈ 𝓝 θ₀ := by
        refine hcA.continuousAt.preimage_mem_nhds ?_
        simpa [A, gateAffineMap_apply, hz] using ball_mem_nhds (WithLp.toLp 2 (0, wPart p θ₀)) hρ
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hmem
      exact ⟨r, hr, C₀ * ‖A‖ ^ 2, by positivity, (hpre.mono_set hb (convex_ball θ₀ r)).convexOn_add
        |>.congr fun θ _ ↦ by simp [A, gateLoss_eq_oneExampleReluLoss_comp]⟩
    · obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_lt continuous_const (continuous_preact a b)).mem_nhds hpos)
      obtain ⟨C₀, hC₀, hsem⟩ := isSemiconvexOn_oneExampleLoss_ball (a + b) (A θ₀) (‖A‖ * r + 1)
      have hpre := isSemiconvexOn_comp_affine hsem A 0; rw [max_eq_left hC₀] at hpre
      have hsub : ball θ₀ r ⊆ {θ | A θ + 0 ∈ ball (A θ₀) (‖A‖ * r + 1)} := fun θ hθ ↦ by
        rw [mem_ofPred_eq, add_zero, mem_ball, dist_eq_norm, ← map_sub]
        exact (A.le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_left
          (show ‖θ - θ₀‖ < r from hθ).le (norm_nonneg _)).trans_lt (lt_add_one _))
      exact ⟨r, hr, C₀ * ‖A‖ ^ 2, by positivity, (hpre.mono_set hsub (convex_ball θ₀ r))
        |>.convexOn_add.congr fun θ hθ ↦ by
          simp [A, gateLoss_eq_of_nonneg (hb hθ).le, oneExampleLoss_def, gateAffineMap_apply]⟩
  choose r_ab hr_ab C_ab hC_ab hsem_ab using fun k : ZMod p × ZMod p ↦ hgate k.1 k.2
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty r_ab
  have hsum := isSemiconvexOn_finset_sum (convex_ball θ₀ r) Finset.univ fun k _ ↦
    (hsem_ab k).mono_set (ball_subset_ball (Finset.inf'_le r_ab (Finset.mem_univ k)))
      (convex_ball θ₀ r)
  exact ⟨r, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hr_ab k,
    ((p : ℝ) ^ 2)⁻¹ * ∑ k : ZMod p × ZMod p, C_ab k, mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ hC_ab k), (hsum.smul_of_nonneg (by positivity :
        0 ≤ ((p : ℝ) ^ 2)⁻¹)).convexOn_add.congr fun θ _ ↦ by
      dsimp only; rw [lossFun_eq_sum_gateLoss, Fintype.sum_prod_type]⟩

end ParamSemiconvexity

private lemma clarkeGradSubdiff_le_of_convexOn_open' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hS : IsOpen S) {φ : H → ℝ} (hφ : ConvexOn ℝ S φ)
    (hc : ContinuousOn φ S) {x y g : H} (hx : x ∈ S) (hy : y ∈ S)
    (hg : g ∈ clarkeGradSubdiff φ x) : φ x + ⟪g, y - x⟫_ℝ ≤ φ y := by
  suffices hsub : ⟪g, y - x⟫_ℝ ≤ φ y - φ x by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 ((hg (y - x)).trans ?_)
  have hv : x + (y - x) = y := add_sub_cancel x y
  have ha : ContinuousAt (fun z : H ↦ z + (y - x)) x :=
    (continuous_id.add continuous_const).continuousAt
  have hn : ∀ᶠ z in 𝓝 x, φ (z + (y - x)) - φ z < φ y - φ x + ε := ((ContinuousAt.comp (g := φ)
    (f := fun z : H ↦ z + (y - x)) (by rw [hv]; exact hc.continuousAt (hS.mem_nhds hy)) ha).sub
      (hc.continuousAt (hS.mem_nhds hx))).tendsto.eventually
      (gt_mem_nhds (by change φ (x + (y - x)) - φ x < _; rw [hv]; linarith))
  have hzS : ∀ᶠ z in 𝓝 x, z ∈ S := hS.mem_nhds hx
  have hzyS : ∀ᶠ z in 𝓝 x, z + (y - x) ∈ S :=
    ha.tendsto.eventually (hS.mem_nhds (by simpa [hv] using hy))
  rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le' ?_
  filter_upwards [prod_mem_prod (hn.and (hzS.and hzyS)) (Ioo_mem_nhdsGT zero_lt_one)]
    with p ⟨⟨hd, hpS, hpyS⟩, ht₀, ht₁⟩
  rw [EReal.coe_le_coe_iff, div_le_iff₀ ht₀]
  have hc1 : p.1 + p.2 • (y - x) = (1 - p.2) • p.1 + p.2 • (p.1 + (y - x)) := by
    rw [sub_smul, one_smul, smul_add]; abel
  have hcv := hφ.2 hpS hpyS (sub_nonneg.2 ht₁.le) ht₀.le (sub_add_cancel 1 p.2)
  rw [← hc1, smul_eq_mul, smul_eq_mul] at hcv; linarith [mul_lt_mul_of_pos_left hd ht₀]
/-- Hypomonotonicity of the Clarke subdifferential of a `C`-semiconvex locally Lipschitz function
on an open convex set (`lem:app-hypomonotone`). -/
theorem hypomonotone_of_isSemiconvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {V : Set H} (hV : IsOpen V) {C : ℝ} {f : H → ℝ}
    (hf : IsSemiconvexOn V C f) (hlip : ∀ x ∈ V, IsLocallyLipschitzAt f x)
    {x₁ x₂ ξ₁ ξ₂ : H} (hx₁ : x₁ ∈ V) (hx₂ : x₂ ∈ V)
    (hξ₁ : ξ₁ ∈ clarkeGradSubdiff f x₁) (hξ₂ : ξ₂ ∈ clarkeGradSubdiff f x₂) :
    -C * ‖x₁ - x₂‖ ^ 2 ≤ ⟪ξ₁ - ξ₂, x₁ - x₂⟫_ℝ := by
  let q : H → ℝ := fun z ↦ (C / 2) * ‖z‖ ^ 2; let φ : H → ℝ := fun z ↦ f z + (C / 2) * ‖z‖ ^ 2
  have hq : ∀ z : H, HasStrictFDerivAt q (innerSL ℝ (C • z)) z := fun z ↦ by
    convert (hasStrictFDerivAt_norm_sq z).const_mul (C / 2) using 1
    ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring
  have hφc : ContinuousOn φ V := fun z hz ↦ ((hlip z hz).continuousAt.add
    ((continuous_const.mul (continuous_norm.pow 2)).continuousAt)).continuousWithinAt
  have hmem : ∀ x ∈ V, ∀ ξ ∈ clarkeGradSubdiff f x, ξ + C • x ∈ clarkeGradSubdiff φ x :=
    fun x _ ξ hξ ↦ by
      rw [show φ = f + q from rfl, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt (hq x)]
      exact add_mem_add hξ rfl
  have h1 :=
    clarkeGradSubdiff_le_of_convexOn_open' hV hf.convexOn_add hφc hx₁ hx₂ (hmem _ hx₁ _ hξ₁)
  have h2 :=
    clarkeGradSubdiff_le_of_convexOn_open' hV hf.convexOn_add hφc hx₂ hx₁ (hmem _ hx₂ _ hξ₂)
  rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at h1
  have hs : 0 ≤ ⟪(ξ₁ + C • x₁) - (ξ₂ + C • x₂), x₁ - x₂⟫_ℝ := by rw [inner_sub_left]; linarith
  rw [show (ξ₁ + C • x₁) - (ξ₂ + C • x₂) = (ξ₁ - ξ₂) + C • (x₁ - x₂) by rw [smul_sub]; abel,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hs; linarith
/-- Gronwall local uniqueness for differential inclusion solutions of a `C`-semiconvex locally
Lipschitz potential on an open convex set (`lem:app-local-uniqueness`). -/
theorem eqOn_of_isSemiconvexOn_diffInclusionSolOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {V : Set H} (hV : IsOpen V) {C : ℝ} {f : H → ℝ}
    (hf : IsSemiconvexOn V C f) (hlip : ∀ x ∈ V, IsLocallyLipschitzAt f x)
    {T : ℝ} (hT : 0 ≤ T) {x₁ x₂ : ℝ → H}
    (hx₁ : IsDiffInclusionSolOn (clarkeGradSubdiff f) T x₁)
    (hx₂ : IsDiffInclusionSolOn (clarkeGradSubdiff f) T x₂)
    (hx₁V : ∀ t ∈ Icc 0 T, x₁ t ∈ V) (hx₂V : ∀ t ∈ Icc 0 T, x₂ t ∈ V) (h0 : x₁ 0 = x₂ 0) :
    ∀ t ∈ Icc 0 T, x₁ t = x₂ t := by
  classical
  obtain ⟨v₁, hv₁, hr₁, hae₁⟩ := hx₁; obtain ⟨v₂, hv₂, hr₂, hae₂⟩ := hx₂
  let K : Set H := x₁ '' Icc 0 T ∪ x₂ '' Icc 0 T
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn
    (IsAbsolutelyContinuousOn.continuousOn hT ⟨v₁, hv₁, hr₁⟩)).union
    (isCompact_Icc.image_of_continuousOn (IsAbsolutelyContinuousOn.continuousOn hT ⟨v₂, hv₂, hr₂⟩))
  have hloc : ∀ y : H, ∃ r > 0, ∃ My : ℝ, 0 ≤ My ∧ (y ∈ K →
      ∀ z ∈ ball y r, ∀ g ∈ clarkeGradSubdiff f z, ‖g‖ ≤ My) := fun y ↦ if hy : y ∈ K then by
    obtain ⟨Ky, hKy0, U, hU, hlipU⟩ := hlip y (union_subset (image_subset_iff.mpr hx₁V)
      (image_subset_iff.mpr hx₂V) hy)
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨r, hr, Ky, hKy0, fun _ z hz g hg ↦
      IsLocallyLipschitzWithAt.norm_le_of_mem_clarkeGradSubdiff ⟨hKy0, ball y r,
        isOpen_ball.mem_nhds hz, fun a ha b hb' ↦ hlipU a (hb ha) b (hb hb')⟩ hg⟩
  else ⟨1, zero_lt_one, 0, le_rfl, fun h ↦ absurd h hy⟩
  choose r hr My hMy0 hMy using hloc
  obtain ⟨_, hts, htf, hcov⟩ := hK.elim_finite_subcover_image (b := K) (c := fun y ↦ ball y (r y))
    (fun _ _ ↦ isOpen_ball) fun y hy ↦ mem_biUnion hy (mem_ball_self (hr y))
  let M := ∑ z ∈ htf.toFinset, My z; have hM0 : 0 ≤ M := Finset.sum_nonneg fun z _ ↦ hMy0 z
  have hgb : ∀ y ∈ K, ∀ g ∈ clarkeGradSubdiff f y, ‖g‖ ≤ M := fun y hy g hg ↦ by
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcov hy); exact (hMy z (hts hz) y hyz g hg).trans
      (Finset.single_le_sum (fun w _ ↦ hMy0 w) (htf.mem_toFinset.mpr hz))
  let D : ℝ → H := fun s ↦ x₁ s - x₂ s
  have hD_lip : LipschitzOnWith (⟨M, hM0⟩ + ⟨M, hM0⟩) D (Icc 0 T) := by
    have hl : ∀ {x v : ℝ → H}, IntervalIntegrable v volume 0 T →
        (∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, v s) →
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)), -v t ∈ clarkeGradSubdiff f (x t)) →
        (∀ t ∈ Icc 0 T, x t ∈ K) → LipschitzOnWith ⟨M, hM0⟩ x (Icc 0 T) := fun hv hrep hae hxK ↦
      IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep <| by
        filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsm
        change ‖_‖ ≤ M; rw [← norm_neg]; exact hgb _ (hxK s hsm) _ hs
    exact (hl hv₁ hr₁ hae₁ fun s hs ↦ Or.inl ⟨s, hs, rfl⟩).sub
      (hl hv₂ hr₂ hae₂ fun s hs ↦ Or.inr ⟨s, hs, rfl⟩)
  let B : ℝ := 2 * M * T; have hB : 0 ≤ B := by positivity
  have hD_bdd : ∀ s ∈ Icc 0 T, ‖D s‖ ≤ B := fun s hs ↦ by
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hD_lip) s hs 0 ⟨le_rfl, hT⟩
    rw [dist_eq_norm, show D 0 = 0 from sub_eq_zero.mpr h0, sub_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg hs.1] at hd; calc ‖D s‖ ≤ (M + M) * s := hd
      _ ≤ 2 * M * T := by nlinarith [hs.2]
  intro t ht; let E : ℝ → ℝ := fun s ↦ Real.exp (-2 * C * s); let φ : ℝ → ℝ := E * fun s ↦ ‖D s‖ ^ 2
  have hsub : uIcc 0 t ⊆ Icc 0 T := uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2
  have hEd : ∀ s : ℝ, HasDerivAt E (-2 * C * E s) s := fun s ↦
    ((hasDerivAt_id s).const_mul (-2 * C) |>.congr_deriv (by simp)).exp.congr_deriv (mul_comm _ _)
  let KE : ℝ≥0 := ⟨2 * |C| * Real.exp (2 * |C| * T), by positivity⟩
  have h2C : |-2 * C| = 2 * |C| := by rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  have hE_lip : LipschitzOnWith KE E (uIcc 0 t) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun s₁ hs₁ s₂ hs₂ ↦ by
      have hb : ∀ s ∈ uIcc 0 t, |-2 * C * s| ≤ 2 * |C| * T := fun s hs ↦ by
        rw [abs_mul, h2C, abs_of_nonneg (hsub hs).1]; exact mul_le_mul_of_nonneg_left (hsub hs).2
          (by positivity)
      rw [Real.dist_eq, Real.dist_eq]
      exact (abs_exp_sub_exp_le (hb s₁ hs₁) (hb s₂ hs₂)).trans <| by
        rw [show (-2 * C * s₁) - (-2 * C * s₂) = (-2 * C) * (s₁ - s₂) by ring, abs_mul, h2C]
        exact le_of_eq (by rw [show (KE : ℝ) = 2 * |C| * Real.exp (2 * |C| * T) from rfl]; ring)
  have hftc := (hE_lip.absolutelyContinuousOnInterval.mul (lipschitzOnWith_norm_sq hB
    (hD_lip.mono hsub) fun s hs ↦ hD_bdd s (hsub hs)).absolutelyContinuousOnInterval
    ).integral_deriv_eq_sub
  have hae_deriv : 0 ≤ᵐ[volume.restrict (Icc 0 t)] (fun s ↦ -deriv φ s) := by
    have hsub_icc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc
        (IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv₁ hr₁),
      ae_restrict_of_ae_restrict_of_subset hsub_icc
        (IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv₂ hr₂),
      ae_restrict_of_ae_restrict_of_subset hsub_icc hae₁,
      ae_restrict_of_ae_restrict_of_subset hsub_icc hae₂,
      ae_restrict_mem measurableSet_Icc] with s hs₁ hs₂ hm₁ hm₂ hsm
    have hφd : HasDerivAt φ ((-2 * C * E s) * ‖D s‖ ^ 2 + E s * (2 * ⟪D s, v₁ s - v₂ s⟫_ℝ)) s :=
      (hEd s).mul (hs₁.sub hs₂).norm_sq
    have hhyp := hypomonotone_of_isSemiconvexOn hV hf hlip
      (hx₁V s (hsub_icc hsm)) (hx₂V s (hsub_icc hsm)) hm₁ hm₂
    have hin : -⟪-v₁ s - -v₂ s, x₁ s - x₂ s⟫_ℝ = ⟪D s, v₁ s - v₂ s⟫_ℝ := by
      rw [show -v₁ s - -v₂ s = -(v₁ s - v₂ s) by abel, inner_neg_left, neg_neg, real_inner_comm]
    have hmul : (2 * E s) * (-C * ‖D s‖ ^ 2 + ⟪D s, v₁ s - v₂ s⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (Real.exp_pos _).le) (by linarith)
    rw [hφd.deriv]; change 0 ≤ -(-2 * C * E s * ‖D s‖ ^ 2 + E s * (2 * ⟪D s, v₁ s - v₂ s⟫_ℝ))
    linarith
  have hint := intervalIntegral.integral_nonneg_of_ae_restrict ht.1 hae_deriv
  rw [intervalIntegral.integral_neg, hftc] at hint; have hφ0 : φ 0 = 0 := by simp [φ, D, h0]
  have hnorm_le : ‖D t‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by change φ t ≤ 0; linarith) (Real.exp_pos (-2 * C * t))
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _))))

end SemiconvexityAndUniqueness


end

end Papers.arxiv_2608_04451
