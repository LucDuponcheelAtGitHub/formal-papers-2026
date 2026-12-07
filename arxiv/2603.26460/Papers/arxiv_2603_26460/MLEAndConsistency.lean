module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentinian Lungu, Anish Dhir, Mark van der
   Wilk, Ioannis Kontoyiannis, "The relative value of interventional and observational samples
   in Bayesian Causal Linear Gaussian Models", arXiv:2603.26460,
   https://arxiv.org/abs/2603.26460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2603_26460.Model
public import TauCeti.Probability.StrongLaw

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Maximum Likelihood Estimators and Almost-Sure Consistency

Formalizes the KL divergence kernel, closed-form frequentist MLEs, global optimality and
log-likelihood ratio decompositions, i.i.d. product probability measures, moments, strong laws of
large numbers, and almost-sure MLE consistency for `arXiv:2603.26460`.

## Main declarations

- **KL kernel & embeddings**: `phi`, `phi_nonneg`, `phi_eq_zero_iff`, `phi_strictAntiOn`,
  `phi_strictMonoOn`, `phi_ge_mul_sq_sub_one`, `abs_phi_sub_half_sq_div`, `toVec3`, `toVec2`,
  `swap12Vec3`.
- **MLEs & global optimality**: `obsMLE1`, `obsMLE2`, `obsMLE3`, `obsMLE1Vec`, `obsMLE2Vec`,
  `obsMLE3Vec`, `obsMLE2_eq_gamma_obsMLE1`, `mixMLE1`, `mixMLE2`, `mixMLE3`, `mixMLE1Vec`,
  `mixMLE2Vec`, `mixMLE3Vec`, `phase3`, `phase2`, log-likelihood decompositions, global maximality,
  and exact MLE log-likelihood differences.
- **Product laws, moments, strong laws & consistency**: `obsProductLaw`, `intProductLaw`,
  `mixProductLaw`, moment formulas for `obsLaw` and `intervLaw`, `ae_tendsto_obsSuffStats`,
  `ae_tendsto_intSuffStats`, `ae_tendsto_mixSuffStats`, `ae_tendsto_obsMLE1`/`2`/`3`,
  `ae_tendsto_mixMLE1`/`2`/`3`.

## Source correspondence

Corresponds to `arXiv:2603.26460` Appendix A (Lemmas A.1, A.2, A.4;
`uai2026-template.tex:476–520, 671–689`) and Appendices C--F (MLE convergence and log-likelihood
ratio identities).

## Formalization Notes

- In Appendix F (Eq. (58), `uai2026-template.tex:1095`), the source adds an extra
  `+ (n_N / 2) log(1 - (S_{12}^X)^2 / (S_1^X S_2^X))` term that cancels between `mixMLE1` and
  `mixMLE3`; `mixLogLik_S1_sub_S3_at_MLE` proves the exact identity.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators Matrix NNReal ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_26460

/-! ### 1. Divergence Kernel `phi`, Coordinate Embeddings, and Closed-Form MLEs -/

/-- The scalar KL-type divergence kernel $\phi(u) = u - 1 - \log u$ for $u > 0$. -/
def phi (u : ℝ) : ℝ := u - 1 - Real.log u

theorem phi_def (u : ℝ) : phi u = u - 1 - Real.log u := by rfl
@[simp] theorem phi_one : phi 1 = 0 := by simp [phi_def]

theorem phi_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ phi u := by
  rw [phi_def]; linarith [Real.log_le_sub_one_of_pos hu]

theorem phi_eq_zero_iff {u : ℝ} (hu : 0 < u) : phi u = 0 ↔ u = 1 := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by subst h; simp⟩
  have hlog : Real.log u ≠ 0 := fun h0 ↦ by
    rcases Real.log_eq_zero.mp h0 with rfl | rfl | hneg
    · exact hu.ne' rfl
    · exact hne rfl
    · linarith
  have hexp := Real.add_one_lt_exp hlog; rw [Real.exp_log hu] at hexp; rw [phi_def] at h; linarith

theorem phi_pos_of_ne_one {u : ℝ} (hu : 0 < u) (hne : u ≠ 1) : 0 < phi u :=
  lt_of_le_of_ne (phi_nonneg hu) (Ne.symm fun h ↦ hne ((phi_eq_zero_iff hu).mp h))

private lemma hasDerivAt_phi {u : ℝ} (hu : u ≠ 0) : HasDerivAt phi (1 - u⁻¹) u := by
  have h : (fun t : ℝ ↦ t - 1 - Real.log t) = phi := funext fun t ↦ (phi_def t).symm
  rw [← h]; exact ((hasDerivAt_id u).sub_const 1).sub (Real.hasDerivAt_log hu)

private lemma continuousOn_phi_Ici {a : ℝ} (ha : 0 < a) : ContinuousOn phi (Set.Ici a) :=
  (continuousOn_id.sub continuousOn_const).sub
    (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt (lt_of_lt_of_le ha ht))

/-- `phi` is strictly decreasing on $(0, 1]$. -/
theorem phi_strictAntiOn : StrictAntiOn phi (Set.Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    ((continuousOn_id.sub continuousOn_const).sub (Real.continuousOn_log.mono fun _ h ↦ h.1.ne'))
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx; rw [(hasDerivAt_phi hx.1.ne').deriv]; linarith [one_lt_inv_iff₀.mpr hx]

/-- `phi` is strictly increasing on $[1, \infty)$. -/
theorem phi_strictMonoOn : StrictMonoOn phi (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) (continuousOn_phi_Ici one_pos) fun x hx ↦ ?_
  rw [interior_Ici] at hx; rw [(hasDerivAt_phi (lt_trans one_pos hx).ne').deriv]
  linarith [inv_lt_one_of_one_lt₀ hx]

/-- Uniform quadratic lower bound on `phi u` for $0 < u \le M$ (with $1 \le M$). -/
theorem phi_ge_mul_sq_sub_one {u M : ℝ} (hu : 0 < u) (hM : 1 ≤ M) (huM : u ≤ M) :
    (1 / (2 * M)) * (u - 1) ^ 2 ≤ phi u := by
  let g : ℝ → ℝ := fun t ↦ phi t - (1 / (2 * M)) * (t - 1) ^ 2
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM
  have hgd : ∀ t : ℝ, t ≠ 0 → HasDerivAt g ((t - 1) * (t⁻¹ - M⁻¹)) t := fun t ht ↦ by
    have hq0 := (((hasDerivAt_id t).sub_const (1 : ℝ)).pow 2).const_mul (1 / (2 * M))
    have hq : HasDerivAt (fun s : ℝ ↦ (1 / (2 * M)) * (s - 1) ^ 2)
        ((1 / (2 * M)) * (2 * (t - 1))) t :=
      hq0.congr_deriv (by simp only [id_eq, Nat.cast_ofNat, mul_one]; ring)
    refine ((hasDerivAt_phi ht).sub hq).congr_deriv ?_; field_simp [ht, hM0.ne']
  rcases le_or_gt u 1 with hu1 | hu1
  · have hanti : AntitoneOn g (Set.Icc u 1) := antitoneOn_of_deriv_nonpos (convex_Icc u 1)
      (((continuousOn_phi_Ici hu).mono Set.Icc_subset_Ici_self).sub
        (by fun_prop : ContinuousOn _ _))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hgd t (lt_trans hu ht.1).ne').differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; have ht0 : 0 < t := lt_trans hu ht.1; rw [(hgd t ht0.ne').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le) (sub_nonneg.mpr
          (by simpa [one_div] using one_div_le_one_div_of_le ht0 (ht.2.le.trans hM)))
    simpa [g] using hanti ⟨le_rfl, hu1⟩ ⟨hu1, le_rfl⟩ hu1
  · have hmono : MonotoneOn g (Set.Icc 1 u) := monotoneOn_of_deriv_nonneg (convex_Icc 1 u)
      (((continuousOn_phi_Ici one_pos).mono Set.Icc_subset_Ici_self).sub
        (by fun_prop : ContinuousOn _ _))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hgd t (lt_trans one_pos ht.1).ne').differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; have ht0 : 0 < t := lt_trans one_pos ht.1
        rw [(hgd t ht0.ne').deriv]
        exact mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr
          (by simpa [one_div] using one_div_le_one_div_of_le ht0 (ht.2.le.trans huM)))
    simpa [g] using hmono ⟨le_rfl, hu1.le⟩ ⟨hu1.le, le_rfl⟩ hu1.le

/-- Cubic Taylor remainder bound for `phi` around $u = 1$ on $u \ge m$ with $0 < m \le 1$. -/
theorem abs_phi_sub_half_sq_div {u m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hmu : m ≤ u) :
    |phi u - (u - 1) ^ 2 / 2| ≤ |u - 1| ^ 3 / (3 * m) := by
  let h : ℝ → ℝ := fun t ↦ phi t - (t - 1) ^ 2 / 2
  let k : ℝ → ℝ := fun t ↦ h t + (t - 1) ^ 3 / (3 * m)
  have hhd : ∀ t : ℝ, t ≠ 0 → HasDerivAt h (-(t - 1) ^ 2 / t) t := fun t ht ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / 2) (t - 1) t :=
      ((((hasDerivAt_id t).sub_const (1 : ℝ)).pow 2).div_const (2 : ℝ)).congr_deriv
        (by simp only [id_eq, Nat.cast_ofNat, mul_one]; ring)
    refine ((hasDerivAt_phi ht).sub hq).congr_deriv ?_; field_simp [ht]; ring
  have hkd : ∀ t : ℝ, t ≠ 0 → HasDerivAt k ((t - 1) ^ 2 * (m⁻¹ - t⁻¹)) t := fun t ht ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 3 / (3 * m)) ((t - 1) ^ 2 / m) t :=
      ((((hasDerivAt_id t).sub_const (1 : ℝ)).pow 3).div_const (3 * m)).congr_deriv
        (by simp only [id_eq, Nat.cast_ofNat, mul_one]; field_simp [hm.ne'])
    refine ((hhd t ht).add hc).congr_deriv ?_; field_simp [ht, hm.ne']; ring
  have hch : ContinuousOn h (Set.Ici m) :=
    (continuousOn_phi_Ici hm).sub (by fun_prop : ContinuousOn _ _)
  have hanti : AntitoneOn h (Set.Ici m) := antitoneOn_of_deriv_nonpos (convex_Ici m) hch
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact (hhd t (lt_trans hm ht).ne').differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Ici] at ht; have ht0 : 0 < t := lt_trans hm ht; rw [(hhd t ht0.ne').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht0.le
  have hmono : MonotoneOn k (Set.Ici m) := monotoneOn_of_deriv_nonneg (convex_Ici m)
    (hch.add (by fun_prop : ContinuousOn _ _))
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact (hkd t (lt_trans hm ht).ne').differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Ici] at ht; have ht0 : 0 < t := lt_trans hm ht; rw [(hkd t ht0.ne').deriv]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
        (by simpa [one_div] using one_div_le_one_div_of_le hm ht.le))
  rcases le_or_gt 1 u with h1u | hu1
  · have hle1 : h u ≤ 0 := by simpa [h] using hanti hm1 hmu h1u
    have hle2 : 0 ≤ k u := by simpa [k, h] using hmono hm1 hmu h1u
    rw [abs_of_nonneg (sub_nonneg.mpr h1u), abs_of_nonpos hle1]; dsimp [k] at hle2; linarith
  · have hle1 : 0 ≤ h u := by simpa [h] using hanti hmu hm1 hu1.le
    have hle2 : k u ≤ 0 := by simpa [k, h] using hmono hmu hm1 hu1.le
    rw [show |u - 1| = 1 - u by rw [abs_of_neg (sub_neg.mpr hu1)]; ring, abs_of_nonneg hle1,
      show (1 - u) ^ 3 = -((u - 1) ^ 3) by ring, neg_div]
    dsimp [k] at hle2; linarith

lemma exists_phi_gt_Ioo_zero_one (M : ℝ) : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ M < phi u := by
  refine ⟨Real.exp (-(|M| + 2)), Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith [abs_nonneg M]), ?_⟩
  rw [phi_def, Real.log_exp]; linarith [Real.exp_pos (-(|M| + 2)), le_abs_self M]

lemma exists_phi_gt_one_lt (M : ℝ) : ∃ u : ℝ, 1 < u ∧ M < phi u := by
  refine ⟨2 * (|M| + 2), by linarith [abs_nonneg M], ?_⟩
  have hpos : 0 < |M| + 2 := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : Real.log (2 * (|M| + 2)) ≤ |M| + 2 := by
    rw [Real.log_mul (by norm_num) hpos.ne']; linarith [Real.log_le_sub_one_of_pos hpos]
  rw [phi_def]; linarith [le_abs_self M]

lemma phi_div_sub_phi_div {a a₀ t : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀) (ht : 0 < t) :
    phi (a / t) - phi (a₀ / t) = (a - a₀) / t - (Real.log a - Real.log a₀) := by
  rw [phi_def, phi_def, Real.log_div ha.ne' ht.ne', Real.log_div ha₀.ne' ht.ne']; ring

/-- Canonical embedding of $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ into
`EuclideanSpace ℝ (Fin 3)`. -/
def toVec3 (θ : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![θ.1, θ.2.1, θ.2.2]
/-- Canonical embedding of $\mathbb{R} \times \mathbb{R}$ into `EuclideanSpace ℝ (Fin 2)`. -/
def toVec2 (θ : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ.1, θ.2]

theorem toVec3_def (θ : ℝ × ℝ × ℝ) : toVec3 θ = WithLp.toLp 2 ![θ.1, θ.2.1, θ.2.2] := by rfl
theorem toVec2_def (θ : ℝ × ℝ) : toVec2 θ = WithLp.toLp 2 ![θ.1, θ.2] := by rfl
@[simp] theorem toVec3_apply_zero (θ : ℝ × ℝ × ℝ) : toVec3 θ 0 = θ.1 := by rfl
@[simp] theorem toVec3_apply_one (θ : ℝ × ℝ × ℝ) : toVec3 θ 1 = θ.2.1 := by rfl
@[simp] theorem toVec3_apply_two (θ : ℝ × ℝ × ℝ) : toVec3 θ 2 = θ.2.2 := by rfl
@[simp] theorem toVec2_apply_zero (θ : ℝ × ℝ) : toVec2 θ 0 = θ.1 := by rfl
@[simp] theorem toVec2_apply_one (θ : ℝ × ℝ) : toVec2 θ 1 = θ.2 := by rfl
theorem euclideanFinThreeProdEquiv_toVec3 (θ : ℝ × ℝ × ℝ) :
    Asymptotics.euclideanFinThreeProdEquiv (toVec3 θ) = θ := by rcases θ with ⟨a, b, c⟩; simp
theorem euclideanFinTwoProdEquiv_toVec2 (θ : ℝ × ℝ) :
    Asymptotics.euclideanFinTwoProdEquiv (toVec2 θ) = θ := by rcases θ with ⟨a, b⟩; simp
theorem toVec3_mem_paramDomain3 {θ : ℝ × ℝ × ℝ} :
    toVec3 θ ∈ paramDomain3 ↔ 0 < θ.2.1 ∧ 0 < θ.2.2 := by simp [mem_paramDomain3]
theorem toVec2_mem_paramDomain2 {θ : ℝ × ℝ} :
    toVec2 θ ∈ paramDomain2 ↔ 0 < θ.1 ∧ 0 < θ.2 := by simp [mem_paramDomain2]

@[fun_prop] theorem continuous_toVec3 : Continuous toVec3 := by
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> fun_prop

@[fun_prop] theorem continuous_toVec2 : Continuous toVec2 := by
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> fun_prop

lemma suffS1X_pos_of_det_pos {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) : 0 < suffS1X x n :=
  pos_of_mul_pos_right (by linarith [sq_nonneg (suffS12X x n)]) (suffS2X_nonneg x n)

lemma suffS2X_pos_of_det_pos {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) : 0 < suffS2X x n :=
  pos_of_mul_pos_left (by linarith [sq_nonneg (suffS12X x n)]) (suffS1X_nonneg x n)

/-- Observational MLE for `S1`:
$\hat{\theta}^1 = [S_{12}^X / S_2^X, (S_1^X S_2^X - (S_{12}^X)^2)/(n S_2^X), S_2^X / n]^\top$. -/
def obsMLE1 (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : ℝ × ℝ × ℝ :=
  (suffS12X x n / suffS2X x n,
    (suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) / ((n : ℝ) * suffS2X x n),
    suffS2X x n / (n : ℝ))

/-- Observational MLE for `S2`:
$\hat{\theta}^2 = [S_{12}^X / S_1^X, S_1^X / n, (S_1^X S_2^X - (S_{12}^X)^2)/(n S_1^X)]^\top$. -/
def obsMLE2 (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : ℝ × ℝ × ℝ :=
  (suffS12X x n / suffS1X x n, suffS1X x n / (n : ℝ),
    (suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) / ((n : ℝ) * suffS1X x n))

/-- Observational MLE for `S3`: $\hat{\theta}^3 = [S_1^X / n, S_2^X / n]^\top$. -/
def obsMLE3 (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : ℝ × ℝ :=
  (suffS1X x n / (n : ℝ), suffS2X x n / (n : ℝ))

/-- `EuclideanSpace ℝ (Fin 3)` embedding of `obsMLE1`. -/
def obsMLE1Vec (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  toVec3 (obsMLE1 x n)
/-- `EuclideanSpace ℝ (Fin 3)` embedding of `obsMLE2`. -/
def obsMLE2Vec (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  toVec3 (obsMLE2 x n)
/-- `EuclideanSpace ℝ (Fin 2)` embedding of `obsMLE3`. -/
def obsMLE3Vec (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  toVec2 (obsMLE3 x n)

theorem obsMLE1_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : obsMLE1 x n =
    (suffS12X x n / suffS2X x n, (suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) /
      ((n : ℝ) * suffS2X x n), suffS2X x n / (n : ℝ)) := by rfl
theorem obsMLE2_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) : obsMLE2 x n =
    (suffS12X x n / suffS1X x n, suffS1X x n / (n : ℝ),
      (suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) / ((n : ℝ) * suffS1X x n)) := by rfl
theorem obsMLE3_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    obsMLE3 x n = (suffS1X x n / (n : ℝ), suffS2X x n / (n : ℝ)) := by rfl
theorem obsMLE1Vec_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    obsMLE1Vec x n = toVec3 (obsMLE1 x n) := by rfl
theorem obsMLE2Vec_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    obsMLE2Vec x n = toVec3 (obsMLE2 x n) := by rfl
theorem obsMLE3Vec_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    obsMLE3Vec x n = toVec2 (obsMLE3 x n) := by rfl

theorem obsMLE1_pos {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    0 < (obsMLE1 x n).2.1 ∧ 0 < (obsMLE1 x n).2.2 :=
  ⟨div_pos hdet (mul_pos (Nat.cast_pos.mpr hn) (suffS2X_pos_of_det_pos hdet)),
    div_pos (suffS2X_pos_of_det_pos hdet) (Nat.cast_pos.mpr hn)⟩

theorem obsMLE2_pos {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    0 < (obsMLE2 x n).2.1 ∧ 0 < (obsMLE2 x n).2.2 :=
  ⟨div_pos (suffS1X_pos_of_det_pos hdet) (Nat.cast_pos.mpr hn),
    div_pos hdet (mul_pos (Nat.cast_pos.mpr hn) (suffS1X_pos_of_det_pos hdet))⟩

theorem obsMLE3_pos {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    0 < (obsMLE3 x n).1 ∧ 0 < (obsMLE3 x n).2 :=
  ⟨div_pos (suffS1X_pos_of_det_pos hdet) (Nat.cast_pos.mpr hn),
    div_pos (suffS2X_pos_of_det_pos hdet) (Nat.cast_pos.mpr hn)⟩

theorem obsMLE1Vec_mem_paramDomain3 {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsMLE1Vec x n ∈ paramDomain3 := toVec3_mem_paramDomain3.mpr (obsMLE1_pos hn hdet)
theorem obsMLE2Vec_mem_paramDomain3 {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsMLE2Vec x n ∈ paramDomain3 := toVec3_mem_paramDomain3.mpr (obsMLE2_pos hn hdet)
theorem obsMLE3Vec_mem_paramDomain2 {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsMLE3Vec x n ∈ paramDomain2 := toVec2_mem_paramDomain2.mpr (obsMLE3_pos hn hdet)

/-- Observational MLE equivalence (Lemma A.1, `uai2026-template.tex:476–484`):
$\hat{\theta}^2 = \gamma(\hat{\theta}^1)$. -/
theorem obsMLE2_eq_gamma_obsMLE1 {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : n ≠ 0)
    (hs1 : suffS1X x n ≠ 0) (hs2 : suffS2X x n ≠ 0) : obsMLE2 x n = gamma (obsMLE1 x n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [obsMLE2_def, obsMLE1_def, gamma_def]; dsimp only
  have hden : (suffS12X x n / suffS2X x n) ^ 2 * (suffS2X x n / n) +
      (suffS1X x n * suffS2X x n - suffS12X x n ^ 2) / (n * suffS2X x n) =
      suffS1X x n / n := by field_simp; ring
  rw [hden]; exact Prod.ext (by field_simp) (Prod.ext rfl (by field_simp))

/-- Mixed observational-plus-interventional MLE for causal structure `S1`. -/
def mixMLE1 (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    ℝ × ℝ × ℝ :=
  let s1 := suffS1X x n + suffS1Y y₁ m; let s2 := suffS2X x n + suffS2Y y m
  let s12 := suffS12X x n + suffS12Y y₁ y m
  (s12 / s2, (s1 * s2 - s12 ^ 2) / (((n : ℝ) + m) * s2), suffS2X x n / (n : ℝ))

/-- Mixed observational-plus-interventional MLE for causal structure `S2`. -/
def mixMLE2 (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) : ℝ × ℝ × ℝ :=
  (suffS12X x n / suffS1X x n, (suffS1X x n + suffS1Y y₁ m) / ((n : ℝ) + m),
    (suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) / ((n : ℝ) * suffS1X x n))

/-- Mixed observational-plus-interventional MLE for `S3`. -/
def mixMLE3 (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) : ℝ × ℝ :=
  ((suffS1X x n + suffS1Y y₁ m) / ((n : ℝ) + m), suffS2X x n / (n : ℝ))

/-- `EuclideanSpace ℝ (Fin 3)` embedding of `mixMLE1`. -/
def mixMLE1Vec (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin 3) := toVec3 (mixMLE1 x n y₁ y m)
/-- `EuclideanSpace ℝ (Fin 3)` embedding of `mixMLE2`. -/
def mixMLE2Vec (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin 3) := toVec3 (mixMLE2 x n y₁ m)
/-- `EuclideanSpace ℝ (Fin 2)` embedding of `mixMLE3`. -/
def mixMLE3Vec (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin 2) := toVec2 (mixMLE3 x n y₁ m)

theorem mixMLE1_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    mixMLE1 x n y₁ y m = ((suffS12X x n + suffS12Y y₁ y m) / (suffS2X x n + suffS2Y y m),
      ((suffS1X x n + suffS1Y y₁ m) * (suffS2X x n + suffS2Y y m) -
          (suffS12X x n + suffS12Y y₁ y m) ^ 2) / (((n : ℝ) + m) * (suffS2X x n + suffS2Y y m)),
      suffS2X x n / (n : ℝ)) := by rfl
theorem mixMLE2_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) :
    mixMLE2 x n y₁ m = (suffS12X x n / suffS1X x n, (suffS1X x n + suffS1Y y₁ m) / ((n : ℝ) + m),
      (suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) / ((n : ℝ) * suffS1X x n)) := by rfl
theorem mixMLE3_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) :
    mixMLE3 x n y₁ m = ((suffS1X x n + suffS1Y y₁ m) / ((n : ℝ) + m), suffS2X x n / (n : ℝ)) := by
  rfl
theorem mixMLE1Vec_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (y : ℝ) (m : ℕ) :
    mixMLE1Vec x n y₁ y m = toVec3 (mixMLE1 x n y₁ y m) := by rfl
theorem mixMLE2Vec_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) :
    mixMLE2Vec x n y₁ m = toVec3 (mixMLE2 x n y₁ m) := by rfl
theorem mixMLE3Vec_def (x : ℕ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (y₁ : ℕ → ℝ) (m : ℕ) :
    mixMLE3Vec x n y₁ m = toVec2 (mixMLE3 x n y₁ m) := by rfl

lemma mix_det_ge_obs_det {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    {y₁ : ℕ → ℝ} {y : ℝ} {m : ℕ} :
    suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2 ≤
      (suffS1X x n + suffS1Y y₁ m) * (suffS2X x n + suffS2Y y m) -
        (suffS12X x n + suffS12Y y₁ y m) ^ 2 := by
  have hcsY : (suffS12Y y₁ y m) ^ 2 ≤ suffS1Y y₁ m * suffS2Y y m := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) y₁ (fun _ ↦ y)
    rwa [show (∑ j ∈ Finset.range m, y₁ j * y) ^ 2 = (suffS12Y y₁ y m) ^ 2 by
        rw [suffS12Y_def, ← Finset.sum_mul, mul_comm _ y],
      show ∑ _j ∈ Finset.range m, y ^ 2 = suffS2Y y m by simp [suffS2Y_def], ← suffS1Y_def] at h
  have hcross : 2 * suffS12X x n * suffS12Y y₁ y m ≤
      suffS1X x n * suffS2Y y m + suffS1Y y₁ m * suffS2X x n := by
    have h1 := suffS12X_sq_le x n; have ha := suffS1X_nonneg x n; have hb := suffS2X_nonneg x n
    have hc := suffS1Y_nonneg y₁ m; have hd := suffS2Y_nonneg y m
    by_cases hsign : suffS12X x n * suffS12Y y₁ y m ≤ 0
    · linarith [mul_nonneg ha hd, mul_nonneg hc hb]
    · push Not at hsign
      have hsq : (2 * suffS12X x n * suffS12Y y₁ y m) ^ 2 ≤
          (suffS1X x n * suffS2Y y m + suffS1Y y₁ m * suffS2X x n) ^ 2 := by
        nlinarith [sq_nonneg (suffS1X x n * suffS2Y y m - suffS1Y y₁ m * suffS2X x n),
          mul_nonneg (mul_nonneg ha hb) (mul_nonneg hc hd)]
      nlinarith [mul_nonneg ha hd, mul_nonneg hc hb]
  nlinarith

theorem mixMLE1_pos {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {y : ℝ} {m : ℕ}
    (hn : 0 < n) (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    0 < (mixMLE1 x n y₁ y m).2.1 ∧ 0 < (mixMLE1 x n y₁ y m).2.2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨div_pos (lt_of_lt_of_le hdet mix_det_ge_obs_det) (mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg (suffS2X_pos_of_det_pos hdet) (suffS2Y_nonneg y m))),
    div_pos (suffS2X_pos_of_det_pos hdet) hn_pos⟩

theorem mixMLE2_pos {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {m : ℕ}
    (hn : 0 < n) (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    0 < (mixMLE2 x n y₁ m).2.1 ∧ 0 < (mixMLE2 x n y₁ m).2.2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨div_pos (add_pos_of_pos_of_nonneg (suffS1X_pos_of_det_pos hdet) (suffS1Y_nonneg y₁ m))
    (by positivity), div_pos hdet (mul_pos hn_pos (suffS1X_pos_of_det_pos hdet))⟩

theorem mixMLE3_pos {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {m : ℕ}
    (hn : 0 < n) (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    0 < (mixMLE3 x n y₁ m).1 ∧ 0 < (mixMLE3 x n y₁ m).2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨div_pos (add_pos_of_pos_of_nonneg (suffS1X_pos_of_det_pos hdet) (suffS1Y_nonneg y₁ m))
    (by positivity), div_pos (suffS2X_pos_of_det_pos hdet) hn_pos⟩

theorem mixMLE1Vec_mem_paramDomain3 {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ}
    {y : ℝ} {m : ℕ} (hn : 0 < n) (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixMLE1Vec x n y₁ y m ∈ paramDomain3 := toVec3_mem_paramDomain3.mpr (mixMLE1_pos hn hdet)
theorem mixMLE2Vec_mem_paramDomain3 {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ}
    {m : ℕ} (hn : 0 < n) (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixMLE2Vec x n y₁ m ∈ paramDomain3 := toVec3_mem_paramDomain3.mpr (mixMLE2_pos hn hdet)
theorem mixMLE3Vec_mem_paramDomain2 {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ}
    {m : ℕ} (hn : 0 < n) (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixMLE3Vec x n y₁ m ∈ paramDomain2 := toVec2_mem_paramDomain2.mpr (mixMLE3_pos hn hdet)

/-! ### 2. Unified Phase Formulations, Global Optimality, and MLE Likelihood Ratios -/

/-- Canonical 3-parameter moving-phase difference function. -/
def phase3 (α β γ : ℝ) (c : ℝ × ℝ × ℝ) (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (α * (θ 0 - c.1) ^ 2 / θ 1 + β * phi (c.2.1 / θ 1) + γ * phi (c.2.2 / θ 2))

/-- Canonical 2-parameter moving-phase difference function. -/
def phase2 (β γ : ℝ) (c : ℝ × ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (β * phi (c.1 / θ 0) + γ * phi (c.2 / θ 1))

theorem phase3_def (α β γ : ℝ) (c : ℝ × ℝ × ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    phase3 α β γ c θ = (1 / 2 : ℝ) * (α * (θ 0 - c.1) ^ 2 / θ 1 + β * phi (c.2.1 / θ 1) +
      γ * phi (c.2.2 / θ 2)) := by rfl
theorem phase2_def (β γ : ℝ) (c : ℝ × ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    phase2 β γ c θ = (1 / 2 : ℝ) * (β * phi (c.1 / θ 0) + γ * phi (c.2 / θ 1)) := by rfl
@[simp] theorem phase3_self {α β γ : ℝ} {c : ℝ × ℝ × ℝ} (h1 : c.2.1 ≠ 0) (h2 : c.2.2 ≠ 0) :
    phase3 α β γ c (toVec3 c) = 0 := by simp [phase3_def, div_self h1, div_self h2]
@[simp] theorem phase2_self {β γ : ℝ} {c : ℝ × ℝ} (h1 : c.1 ≠ 0) (h2 : c.2 ≠ 0) :
    phase2 β γ c (toVec2 c) = 0 := by simp [phase2_def, div_self h1, div_self h2]

theorem phase3_nonneg {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {c : ℝ × ℝ × ℝ} (hc1 : 0 < c.2.1) (hc2 : 0 < c.2.2)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ paramDomain3) : 0 ≤ phase3 α β γ c θ := by
  rw [mem_paramDomain3] at hθ; rw [phase3_def]
  have := div_nonneg (mul_nonneg hα (sq_nonneg (θ 0 - c.1))) hθ.1.le
  have := mul_nonneg hβ (phi_nonneg (div_pos hc1 hθ.1))
  have := mul_nonneg hγ (phi_nonneg (div_pos hc2 hθ.2)); linarith

theorem phase2_nonneg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {c : ℝ × ℝ} (hc1 : 0 < c.1) (hc2 : 0 < c.2)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ paramDomain2) : 0 ≤ phase2 β γ c θ := by
  rw [mem_paramDomain2] at hθ; rw [phase2_def]
  have := mul_nonneg hβ (phi_nonneg (div_pos hc1 hθ.1))
  have := mul_nonneg hγ (phi_nonneg (div_pos hc2 hθ.2)); linarith

theorem phase3_eq_zero_iff {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {c : ℝ × ℝ × ℝ} (hc1 : 0 < c.2.1) (hc2 : 0 < c.2.2)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ paramDomain3) :
    phase3 α β γ c θ = 0 ↔ θ = toVec3 c := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact phase3_self hc1.ne' hc2.ne'⟩
  rw [mem_paramDomain3] at hθ; rw [phase3_def] at h
  have hq : 0 ≤ α * (θ 0 - c.1) ^ 2 / θ 1 := div_nonneg (mul_nonneg hα.le (sq_nonneg _)) hθ.1.le
  have hp1 : 0 ≤ β * phi (c.2.1 / θ 1) := mul_nonneg hβ.le (phi_nonneg (div_pos hc1 hθ.1))
  have hp2 : 0 ≤ γ * phi (c.2.2 / θ 2) := mul_nonneg hγ.le (phi_nonneg (div_pos hc2 hθ.2))
  have h0 : θ 0 = c.1 := by
    have := (mul_eq_zero.mp ((div_eq_zero_iff.mp (by linarith :
      α * (θ 0 - c.1) ^ 2 / θ 1 = 0)).resolve_right hθ.1.ne')).resolve_left hα.ne'
    linarith [sq_eq_zero_iff.mp this]
  have h1 : θ 1 = c.2.1 := ((div_eq_one_iff_eq hθ.1.ne').mp ((phi_eq_zero_iff (div_pos hc1 hθ.1)).mp
    ((mul_eq_zero.mp (by linarith : β * phi (c.2.1 / θ 1) = 0)).resolve_left hβ.ne'))).symm
  have h2 : θ 2 = c.2.2 := ((div_eq_one_iff_eq hθ.2.ne').mp ((phi_eq_zero_iff (div_pos hc2 hθ.2)).mp
    ((mul_eq_zero.mp (by linarith : γ * phi (c.2.2 / θ 2) = 0)).resolve_left hγ.ne'))).symm
  ext i; fin_cases i <;> simp [h0, h1, h2]

theorem phase2_eq_zero_iff {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {c : ℝ × ℝ} (hc1 : 0 < c.1) (hc2 : 0 < c.2)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ paramDomain2) :
    phase2 β γ c θ = 0 ↔ θ = toVec2 c := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact phase2_self hc1.ne' hc2.ne'⟩
  rw [mem_paramDomain2] at hθ; rw [phase2_def] at h
  have hp1 : 0 ≤ β * phi (c.1 / θ 0) := mul_nonneg hβ.le (phi_nonneg (div_pos hc1 hθ.1))
  have hp2 : 0 ≤ γ * phi (c.2 / θ 1) := mul_nonneg hγ.le (phi_nonneg (div_pos hc2 hθ.2))
  have h0 : θ 0 = c.1 := ((div_eq_one_iff_eq hθ.1.ne').mp ((phi_eq_zero_iff (div_pos hc1 hθ.1)).mp
    ((mul_eq_zero.mp (by linarith : β * phi (c.1 / θ 0) = 0)).resolve_left hβ.ne'))).symm
  have h1 : θ 1 = c.2 := ((div_eq_one_iff_eq hθ.2.ne').mp ((phi_eq_zero_iff (div_pos hc2 hθ.2)).mp
    ((mul_eq_zero.mp (by linarith : γ * phi (c.2 / θ 1) = 0)).resolve_left hγ.ne'))).symm
  ext i; fin_cases i <;> simp [h0, h1]

/-- Coordinate swap `(w, τ₁², τ₂²) ↦ (w, τ₂², τ₁²)` as a linear isometry on
`EuclideanSpace ℝ (Fin 3)`. -/
def swap12Vec3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.mk
    { toFun := fun θ ↦ WithLp.toLp 2 ![θ 0, θ 2, θ 1]
      invFun := fun θ ↦ WithLp.toLp 2 ![θ 0, θ 2, θ 1]
      left_inv := fun θ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun θ ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
    (fun θ ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [Real.norm_eq_abs]; ring)

@[simp] theorem swap12Vec3_apply_zero (θ : EuclideanSpace ℝ (Fin 3)) :
    swap12Vec3 θ 0 = θ 0 := by simp [swap12Vec3]
@[simp] theorem swap12Vec3_apply_one (θ : EuclideanSpace ℝ (Fin 3)) :
    swap12Vec3 θ 1 = θ 2 := by simp [swap12Vec3]
@[simp] theorem swap12Vec3_apply_two (θ : EuclideanSpace ℝ (Fin 3)) :
    swap12Vec3 θ 2 = θ 1 := by simp [swap12Vec3]
theorem swap12Vec3_mem_paramDomain3 {θ : EuclideanSpace ℝ (Fin 3)} :
    swap12Vec3 θ ∈ paramDomain3 ↔ θ ∈ paramDomain3 := by simp [mem_paramDomain3, and_comm]

theorem obsLogLik_S1_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n =
      -(n : ℝ) * Real.log (2 * π) - (n : ℝ) / 2 * Real.log ((obsMLE1 x n).2.1 * (obsMLE1 x n).2.2)
        - (n : ℝ) := by
  obtain ⟨h1, h2⟩ := obsMLE1_pos hn hdet; have hs2 := suffS2X_pos_of_det_pos hdet
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hq : (suffS1X x n - 2 * (obsMLE1 x n).1 * suffS12X x n +
      (obsMLE1 x n).1 ^ 2 * suffS2X x n) / (2 * (obsMLE1 x n).2.1) +
      suffS2X x n / (2 * (obsMLE1 x n).2.2) = n := by
    rw [obsMLE1_def]; dsimp only; field_simp [hs2.ne', hn', hdet.ne']; ring
  rw [obsLogLik_S1_eq _ h1 h2]; linarith

theorem obsLogLik_S2_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n =
      -(n : ℝ) * Real.log (2 * π) - (n : ℝ) / 2 * Real.log ((obsMLE2 x n).2.1 * (obsMLE2 x n).2.2)
        - (n : ℝ) := by
  obtain ⟨h1, h2⟩ := obsMLE2_pos hn hdet; have hs1 := suffS1X_pos_of_det_pos hdet
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hq : suffS1X x n / (2 * (obsMLE2 x n).2.1) +
      (suffS2X x n - 2 * (obsMLE2 x n).1 * suffS12X x n +
      (obsMLE2 x n).1 ^ 2 * suffS1X x n) / (2 * (obsMLE2 x n).2.2) = n := by
    rw [obsMLE2_def]; dsimp only; field_simp [hs1.ne', hn', hdet.ne']; ring
  rw [obsLogLik_S2_eq _ h1 h2]; linarith

theorem obsLogLik_S3_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n =
      -(n : ℝ) * Real.log (2 * π) - (n : ℝ) / 2 * Real.log ((obsMLE3 x n).1 * (obsMLE3 x n).2)
        - (n : ℝ) := by
  obtain ⟨h1, h2⟩ := obsMLE3_pos hn hdet; have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hq : suffS1X x n / (2 * (obsMLE3 x n).1) + suffS2X x n / (2 * (obsMLE3 x n).2) = n := by
    rw [obsMLE3_def]; dsimp only; field_simp [hn', (suffS1X_pos_of_det_pos hdet).ne',
      (suffS2X_pos_of_det_pos hdet).ne']; ring
  rw [obsLogLik_S3_eq _ h1 h2]; linarith

theorem obsLogLik_S1_sub_MLE_eq {w τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    -(n : ℝ)⁻¹ * (obsLogLik .S1 w τ₁Sq τ₂Sq x n -
        obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n) =
      phase3 (obsMLE1 x n).2.2 1 1 (obsMLE1 x n) (toVec3 (w, τ₁Sq, τ₂Sq)) := by
  obtain ⟨h1, h2⟩ := obsMLE1_pos hn hdet; have hs2 := suffS2X_pos_of_det_pos hdet
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hq : (suffS1X x n - 2 * w * suffS12X x n + w ^ 2 * suffS2X x n) / (2 * τ₁Sq) +
      suffS2X x n / (2 * τ₂Sq) = (n : ℝ) / 2 * ((obsMLE1 x n).2.2 * (w - (obsMLE1 x n).1) ^ 2 / τ₁Sq
        + (obsMLE1 x n).2.1 / τ₁Sq + (obsMLE1 x n).2.2 / τ₂Sq) := by
    rw [obsMLE1_def]; dsimp only; field_simp [hn', hs2.ne', hτ₁.ne', hτ₂.ne']; ring
  rw [obsLogLik_S1_eq w hτ₁ hτ₂, obsLogLik_S1_at_MLE hn hdet, phase3_def, phi_def, phi_def,
    Real.log_mul hτ₁.ne' hτ₂.ne', Real.log_mul h1.ne' h2.ne']
  simp only [toVec3_apply_zero, toVec3_apply_one, toVec3_apply_two, one_mul]
  rw [Real.log_div h1.ne' hτ₁.ne', Real.log_div h2.ne' hτ₂.ne', sub_sub _ _ (suffS2X x n / _), hq]
  field_simp [hn']; ring

theorem obsLogLik_S2_sub_MLE_eq {w τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    -(n : ℝ)⁻¹ * (obsLogLik .S2 w τ₁Sq τ₂Sq x n -
        obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n) =
      phase3 (obsMLE2 x n).2.1 1 1 ((obsMLE2 x n).1, (obsMLE2 x n).2.2, (obsMLE2 x n).2.1)
        (swap12Vec3 (toVec3 (w, τ₁Sq, τ₂Sq))) := by
  obtain ⟨h1, h2⟩ := obsMLE2_pos hn hdet; have hs1 := suffS1X_pos_of_det_pos hdet
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hq : suffS1X x n / (2 * τ₁Sq) + (suffS2X x n - 2 * w * suffS12X x n +
      w ^ 2 * suffS1X x n) / (2 * τ₂Sq) = (n : ℝ) / 2 * ((obsMLE2 x n).2.1 *
      (w - (obsMLE2 x n).1) ^ 2 / τ₂Sq + (obsMLE2 x n).2.2 / τ₂Sq + (obsMLE2 x n).2.1 / τ₁Sq) := by
    rw [obsMLE2_def]; dsimp only; field_simp [hn', hs1.ne', hτ₁.ne', hτ₂.ne']; ring
  rw [obsLogLik_S2_eq w hτ₁ hτ₂, obsLogLik_S2_at_MLE hn hdet, phase3_def, phi_def, phi_def,
    Real.log_mul hτ₁.ne' hτ₂.ne', Real.log_mul h1.ne' h2.ne']
  simp only [swap12Vec3_apply_zero, swap12Vec3_apply_one, swap12Vec3_apply_two,
    toVec3_apply_zero, toVec3_apply_one, toVec3_apply_two, one_mul]
  rw [Real.log_div h2.ne' hτ₂.ne', Real.log_div h1.ne' hτ₁.ne',
    sub_sub _ (suffS1X x n / (2 * τ₁Sq)) _, hq]
  field_simp [hn']; ring

theorem obsLogLik_S3_sub_MLE_eq {w τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    -(n : ℝ)⁻¹ * (obsLogLik .S3 w τ₁Sq τ₂Sq x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) =
      phase2 1 1 (obsMLE3 x n) (toVec2 (τ₁Sq, τ₂Sq)) := by
  obtain ⟨h1, h2⟩ := obsMLE3_pos hn hdet; have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hq : suffS1X x n / (2 * τ₁Sq) + suffS2X x n / (2 * τ₂Sq) =
      (n : ℝ) / 2 * ((obsMLE3 x n).1 / τ₁Sq + (obsMLE3 x n).2 / τ₂Sq) := by
    rw [obsMLE3_def]; dsimp only; field_simp [hn', hτ₁.ne', hτ₂.ne']
  rw [obsLogLik_S3_eq w hτ₁ hτ₂, obsLogLik_S3_at_MLE hn hdet, phase2_def, phi_def, phi_def,
    Real.log_mul hτ₁.ne' hτ₂.ne', Real.log_mul h1.ne' h2.ne']
  simp only [toVec2_apply_zero, toVec2_apply_one, one_mul]
  rw [Real.log_div h1.ne' hτ₁.ne', Real.log_div h2.ne' hτ₂.ne', sub_sub _ _ (suffS2X x n / _), hq]
  field_simp [hn']; ring

theorem obsLogLik_S1_le_MLE {w τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsLogLik .S1 w τ₁Sq τ₂Sq x n ≤
      obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n := by
  obtain ⟨h1, h2⟩ := obsMLE1_pos hn hdet
  have hp := phase3_nonneg h2.le zero_le_one zero_le_one h1 h2
    ((toVec3_mem_paramDomain3 (θ := (w, τ₁Sq, τ₂Sq))).mpr ⟨hτ₁, hτ₂⟩)
  rw [← obsLogLik_S1_sub_MLE_eq hτ₁ hτ₂ hn hdet] at hp
  have h0 := mul_nonneg (Nat.cast_nonneg n) hp
  rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul] at h0
  linarith

theorem obsLogLik_S2_le_MLE {w τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsLogLik .S2 w τ₁Sq τ₂Sq x n ≤
      obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n := by
  obtain ⟨h1, h2⟩ := obsMLE2_pos hn hdet
  have hp := phase3_nonneg h1.le zero_le_one zero_le_one
    (c := ((obsMLE2 x n).1, (obsMLE2 x n).2.2, (obsMLE2 x n).2.1)) h2 h1
    (swap12Vec3_mem_paramDomain3.mpr ((toVec3_mem_paramDomain3 (θ := (w, τ₁Sq, τ₂Sq))).mpr
      ⟨hτ₁, hτ₂⟩))
  rw [← obsLogLik_S2_sub_MLE_eq hτ₁ hτ₂ hn hdet] at hp
  have h0 := mul_nonneg (Nat.cast_nonneg n) hp
  rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul] at h0
  linarith

theorem obsLogLik_S3_le_MLE {w τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsLogLik .S3 w τ₁Sq τ₂Sq x n ≤ obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n := by
  obtain ⟨h1, h2⟩ := obsMLE3_pos hn hdet
  have hp := phase2_nonneg zero_le_one zero_le_one h1 h2
    ((toVec2_mem_paramDomain2 (θ := (τ₁Sq, τ₂Sq))).mpr ⟨hτ₁, hτ₂⟩)
  rw [← obsLogLik_S3_sub_MLE_eq (w := w) hτ₁ hτ₂ hn hdet] at hp
  have h0 := mul_nonneg (Nat.cast_nonneg n) hp
  rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul] at h0
  linarith

theorem obsLogLik_S1_eq_S2_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n =
      obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n := by
  obtain ⟨h1, h2⟩ := obsMLE1_pos hn hdet
  rw [obsMLE2_eq_gamma_obsMLE1 hn.ne' (suffS1X_pos_of_det_pos hdet).ne'
    (suffS2X_pos_of_det_pos hdet).ne']
  exact (obsLogLik_S2_gamma h1 h2 x n).symm

theorem obsLogLik_S1_sub_S3_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n =
      -((n : ℝ) / 2) * Real.log (1 - (suffS12X x n) ^ 2 / (suffS1X x n * suffS2X x n)) := by
  obtain ⟨h11, h21⟩ := obsMLE1_pos hn hdet; obtain ⟨h13, h23⟩ := obsMLE3_pos hn hdet
  have hs1 := suffS1X_pos_of_det_pos hdet; have hs2 := suffS2X_pos_of_det_pos hdet
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [obsLogLik_S1_at_MLE hn hdet, obsLogLik_S3_at_MLE hn hdet]
  have hrat : (obsMLE1 x n).2.1 * (obsMLE1 x n).2.2 / ((obsMLE3 x n).1 * (obsMLE3 x n).2) =
      1 - (suffS12X x n) ^ 2 / (suffS1X x n * suffS2X x n) := by
    rw [obsMLE1_def, obsMLE3_def]; dsimp only; field_simp [hs1.ne', hs2.ne', hn']
  rw [← hrat, Real.log_div (mul_pos h11 h21).ne' (mul_pos h13 h23).ne']; ring

theorem obsLogLik_S2_sub_S3_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n -
        obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n =
      -((n : ℝ) / 2) * Real.log (1 - (suffS12X x n) ^ 2 / (suffS1X x n * suffS2X x n)) := by
  rw [← obsLogLik_S1_eq_S2_at_MLE hn hdet]; exact obsLogLik_S1_sub_S3_at_MLE hn hdet

theorem mixLogLik_S1_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {y : ℝ}
    {m : ℕ} (hn : 0 < n) (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixLogLik .S1 (mixMLE1 x n y₁ y m).1 (mixMLE1 x n y₁ y m).2.1 (mixMLE1 x n y₁ y m).2.2
        y x n y₁ m =
      -((n : ℝ) + (m : ℝ) / 2) * Real.log (2 * π) -
        ((n : ℝ) + (m : ℝ)) / 2 * Real.log (mixMLE1 x n y₁ y m).2.1 -
        (n : ℝ) / 2 * Real.log (mixMLE1 x n y₁ y m).2.2 - ((n : ℝ) + (m : ℝ) / 2) := by
  obtain ⟨h1, h2⟩ := mixMLE1_pos (y₁ := y₁) (y := y) (m := m) hn hdet
  have hs2X := suffS2X_pos_of_det_pos hdet
  have hs2 : 0 < suffS2X x n + suffS2Y y m := add_pos_of_pos_of_nonneg hs2X (suffS2Y_nonneg y m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (n : ℝ) + m ≠ 0 := by positivity
  have hq : (suffS1X x n + suffS1Y y₁ m - 2 * (mixMLE1 x n y₁ y m).1 *
      (suffS12X x n + suffS12Y y₁ y m) + (mixMLE1 x n y₁ y m).1 ^ 2 *
      (suffS2X x n + suffS2Y y m)) / (2 * (mixMLE1 x n y₁ y m).2.1) +
      suffS2X x n / (2 * (mixMLE1 x n y₁ y m).2.2) = (n : ℝ) + (m : ℝ) / 2 := by
    have hdetm : 0 < (suffS1X x n + suffS1Y y₁ m) * (suffS2X x n + suffS2Y y m) -
        (suffS12X x n + suffS12Y y₁ y m) ^ 2 := lt_of_lt_of_le hdet mix_det_ge_obs_det
    rw [mixMLE1_def]; dsimp only; field_simp [hs2.ne', hs2X.ne', hN, hn_pos.ne', hdetm.ne']; ring
  rw [mixLogLik_S1_eq _ h1 h2]; linarith

theorem mixLogLik_S2_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {y : ℝ}
    {m : ℕ} (hn : 0 < n) (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixLogLik .S2 (mixMLE2 x n y₁ m).1 (mixMLE2 x n y₁ m).2.1 (mixMLE2 x n y₁ m).2.2
        y x n y₁ m =
      -((n : ℝ) + (m : ℝ) / 2) * Real.log (2 * π) -
        ((n : ℝ) + (m : ℝ)) / 2 * Real.log (mixMLE2 x n y₁ m).2.1 -
        (n : ℝ) / 2 * Real.log (mixMLE2 x n y₁ m).2.2 - ((n : ℝ) + (m : ℝ) / 2) := by
  obtain ⟨h1, h2⟩ := mixMLE2_pos (y₁ := y₁) (m := m) hn hdet
  have hs1 := suffS1X_pos_of_det_pos hdet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (n : ℝ) + m ≠ 0 := by positivity
  have hq : (suffS1X x n + suffS1Y y₁ m) / (2 * (mixMLE2 x n y₁ m).2.1) +
      (suffS2X x n - 2 * (mixMLE2 x n y₁ m).1 * suffS12X x n +
      (mixMLE2 x n y₁ m).1 ^ 2 * suffS1X x n) / (2 * (mixMLE2 x n y₁ m).2.2) =
      (n : ℝ) + (m : ℝ) / 2 := by
    have hs1y : suffS1X x n + suffS1Y y₁ m ≠ 0 :=
      (add_pos_of_pos_of_nonneg hs1 (suffS1Y_nonneg y₁ m)).ne'
    rw [mixMLE2_def]; dsimp only; field_simp [hs1.ne', hs1y, hN, hn_pos.ne', hdet.ne']; ring
  rw [mixLogLik_S2_eq _ h1 h2]; linarith

theorem mixLogLik_S3_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {y : ℝ}
    {m : ℕ} (hn : 0 < n) (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixLogLik .S3 0 (mixMLE3 x n y₁ m).1 (mixMLE3 x n y₁ m).2 y x n y₁ m =
      -((n : ℝ) + (m : ℝ) / 2) * Real.log (2 * π) -
        ((n : ℝ) + (m : ℝ)) / 2 * Real.log (mixMLE3 x n y₁ m).1 -
        (n : ℝ) / 2 * Real.log (mixMLE3 x n y₁ m).2 - ((n : ℝ) + (m : ℝ) / 2) := by
  obtain ⟨h1, h2⟩ := mixMLE3_pos (y₁ := y₁) (m := m) hn hdet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (n : ℝ) + m ≠ 0 := by positivity
  have hq : (suffS1X x n + suffS1Y y₁ m) / (2 * (mixMLE3 x n y₁ m).1) +
      suffS2X x n / (2 * (mixMLE3 x n y₁ m).2) = (n : ℝ) + (m : ℝ) / 2 := by
    have hs1y : suffS1X x n + suffS1Y y₁ m ≠ 0 :=
      (add_pos_of_pos_of_nonneg (suffS1X_pos_of_det_pos hdet) (suffS1Y_nonneg y₁ m)).ne'
    rw [mixMLE3_def]; dsimp only
    field_simp [hN, hn_pos.ne', hs1y, (suffS2X_pos_of_det_pos hdet).ne']; ring
  rw [mixLogLik_S3_eq _ h1 h2]; linarith

theorem mixLogLik_S1_sub_MLE_eq {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {m : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    -((n : ℝ) + m)⁻¹ * (mixLogLik .S1 w τ₁Sq τ₂Sq y x n y₁ m -
        mixLogLik .S1 (mixMLE1 x n y₁ y m).1 (mixMLE1 x n y₁ y m).2.1 (mixMLE1 x n y₁ y m).2.2
          y x n y₁ m) =
      phase3 ((suffS2X x n + suffS2Y y m) / ((n : ℝ) + m)) 1 ((n : ℝ) / ((n : ℝ) + m))
        (mixMLE1 x n y₁ y m) (toVec3 (w, τ₁Sq, τ₂Sq)) := by
  obtain ⟨h1, h2⟩ := mixMLE1_pos (y₁ := y₁) (y := y) (m := m) hn hdet
  have hs2 : 0 < suffS2X x n + suffS2Y y m :=
    add_pos_of_pos_of_nonneg (suffS2X_pos_of_det_pos hdet) (suffS2Y_nonneg y m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (n : ℝ) + m ≠ 0 := by positivity
  have hq : (suffS1X x n + suffS1Y y₁ m - 2 * w * (suffS12X x n + suffS12Y y₁ y m) +
      w ^ 2 * (suffS2X x n + suffS2Y y m)) / (2 * τ₁Sq) + suffS2X x n / (2 * τ₂Sq) =
      ((n : ℝ) + m) / 2 * (((suffS2X x n + suffS2Y y m) / ((n : ℝ) + m)) *
      (w - (mixMLE1 x n y₁ y m).1) ^ 2 / τ₁Sq + (mixMLE1 x n y₁ y m).2.1 / τ₁Sq +
      ((n : ℝ) / ((n : ℝ) + m)) * ((mixMLE1 x n y₁ y m).2.2 / τ₂Sq)) := by
    rw [mixMLE1_def]; dsimp only; field_simp [hN, hn_pos.ne', hs2.ne', hτ₁.ne', hτ₂.ne']; ring
  rw [mixLogLik_S1_eq w hτ₁ hτ₂, mixLogLik_S1_at_MLE hn hdet, phase3_def, phi_def, phi_def]
  simp only [toVec3_apply_zero, toVec3_apply_one, toVec3_apply_two, one_mul]
  rw [Real.log_div h1.ne' hτ₁.ne', Real.log_div h2.ne' hτ₂.ne', sub_sub _ _ (suffS2X x n / _), hq]
  field_simp [hN]; ring

theorem mixLogLik_S2_sub_MLE_eq {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {m : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    -((n : ℝ) + m)⁻¹ * (mixLogLik .S2 w τ₁Sq τ₂Sq y x n y₁ m -
        mixLogLik .S2 (mixMLE2 x n y₁ m).1 (mixMLE2 x n y₁ m).2.1 (mixMLE2 x n y₁ m).2.2
          y x n y₁ m) =
      phase3 (suffS1X x n / ((n : ℝ) + m)) ((n : ℝ) / ((n : ℝ) + m)) 1
        ((mixMLE2 x n y₁ m).1, (mixMLE2 x n y₁ m).2.2, (mixMLE2 x n y₁ m).2.1)
        (swap12Vec3 (toVec3 (w, τ₁Sq, τ₂Sq))) := by
  obtain ⟨h1, h2⟩ := mixMLE2_pos (y₁ := y₁) (m := m) hn hdet
  have hs1 := suffS1X_pos_of_det_pos hdet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (n : ℝ) + m ≠ 0 := by positivity
  have hq : (suffS1X x n + suffS1Y y₁ m) / (2 * τ₁Sq) + (suffS2X x n - 2 * w * suffS12X x n +
      w ^ 2 * suffS1X x n) / (2 * τ₂Sq) = ((n : ℝ) + m) / 2 * ((suffS1X x n / ((n : ℝ) + m)) *
      (w - (mixMLE2 x n y₁ m).1) ^ 2 / τ₂Sq + ((n : ℝ) / ((n : ℝ) + m)) *
      ((mixMLE2 x n y₁ m).2.2 / τ₂Sq) + (mixMLE2 x n y₁ m).2.1 / τ₁Sq) := by
    rw [mixMLE2_def]; dsimp only; field_simp [hN, hn_pos.ne', hs1.ne', hτ₁.ne', hτ₂.ne']; ring
  rw [mixLogLik_S2_eq w hτ₁ hτ₂, mixLogLik_S2_at_MLE hn hdet, phase3_def, phi_def, phi_def]
  simp only [swap12Vec3_apply_zero, swap12Vec3_apply_one, swap12Vec3_apply_two,
    toVec3_apply_zero, toVec3_apply_one, toVec3_apply_two, one_mul]
  rw [Real.log_div h2.ne' hτ₂.ne', Real.log_div h1.ne' hτ₁.ne',
    sub_sub _ ((suffS1X x n + suffS1Y y₁ m) / (2 * τ₁Sq)) _, hq]
  field_simp [hN]; ring

theorem mixLogLik_S3_sub_MLE_eq {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {m : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    -((n : ℝ) + m)⁻¹ * (mixLogLik .S3 w τ₁Sq τ₂Sq y x n y₁ m -
        mixLogLik .S3 0 (mixMLE3 x n y₁ m).1 (mixMLE3 x n y₁ m).2 y x n y₁ m) =
      phase2 1 ((n : ℝ) / ((n : ℝ) + m)) (mixMLE3 x n y₁ m) (toVec2 (τ₁Sq, τ₂Sq)) := by
  obtain ⟨h1, h2⟩ := mixMLE3_pos (y₁ := y₁) (m := m) hn hdet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (n : ℝ) + m ≠ 0 := by positivity
  have hq : (suffS1X x n + suffS1Y y₁ m) / (2 * τ₁Sq) + suffS2X x n / (2 * τ₂Sq) =
      ((n : ℝ) + m) / 2 * ((mixMLE3 x n y₁ m).1 / τ₁Sq +
      ((n : ℝ) / ((n : ℝ) + m)) * ((mixMLE3 x n y₁ m).2 / τ₂Sq)) := by
    rw [mixMLE3_def]; dsimp only; field_simp [hN, hn_pos.ne', hτ₁.ne', hτ₂.ne']
  rw [mixLogLik_S3_eq w hτ₁ hτ₂, mixLogLik_S3_at_MLE hn hdet, phase2_def, phi_def, phi_def]
  simp only [toVec2_apply_zero, toVec2_apply_one, one_mul]
  rw [Real.log_div h1.ne' hτ₁.ne', Real.log_div h2.ne' hτ₂.ne', sub_sub _ _ (suffS2X x n / _), hq]
  field_simp [hN]; ring

theorem mixLogLik_S1_le_MLE {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {m : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixLogLik .S1 w τ₁Sq τ₂Sq y x n y₁ m ≤
      mixLogLik .S1 (mixMLE1 x n y₁ y m).1 (mixMLE1 x n y₁ y m).2.1 (mixMLE1 x n y₁ y m).2.2
        y x n y₁ m := by
  obtain ⟨h1, h2⟩ := mixMLE1_pos (y₁ := y₁) (y := y) (m := m) hn hdet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (0 : ℝ) < (n : ℝ) + m := by positivity
  have hp := phase3_nonneg (div_nonneg (add_nonneg (suffS2X_nonneg x n) (suffS2Y_nonneg y m)) hN.le)
    zero_le_one (div_nonneg (Nat.cast_nonneg n) hN.le) h1 h2
    ((toVec3_mem_paramDomain3 (θ := (w, τ₁Sq, τ₂Sq))).mpr ⟨hτ₁, hτ₂⟩)
  rw [← mixLogLik_S1_sub_MLE_eq hτ₁ hτ₂ hn hdet] at hp
  have h0 := mul_nonneg hN.le hp
  rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at h0; linarith

theorem mixLogLik_S2_le_MLE {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {m : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixLogLik .S2 w τ₁Sq τ₂Sq y x n y₁ m ≤
      mixLogLik .S2 (mixMLE2 x n y₁ m).1 (mixMLE2 x n y₁ m).2.1 (mixMLE2 x n y₁ m).2.2
        y x n y₁ m := by
  obtain ⟨h1, h2⟩ := mixMLE2_pos (y₁ := y₁) (m := m) hn hdet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (0 : ℝ) < (n : ℝ) + m := by positivity
  have hp := phase3_nonneg (div_nonneg (suffS1X_nonneg x n) hN.le)
    (div_nonneg (Nat.cast_nonneg n) hN.le) zero_le_one
    (c := ((mixMLE2 x n y₁ m).1, (mixMLE2 x n y₁ m).2.2, (mixMLE2 x n y₁ m).2.1)) h2 h1
    (swap12Vec3_mem_paramDomain3.mpr ((toVec3_mem_paramDomain3 (θ := (w, τ₁Sq, τ₂Sq))).mpr
      ⟨hτ₁, hτ₂⟩))
  rw [← mixLogLik_S2_sub_MLE_eq (y := y) hτ₁ hτ₂ hn hdet] at hp
  have h0 := mul_nonneg hN.le hp
  rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at h0; linarith

theorem mixLogLik_S3_le_MLE {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ} {y₁ : ℕ → ℝ} {m : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixLogLik .S3 w τ₁Sq τ₂Sq y x n y₁ m ≤
      mixLogLik .S3 0 (mixMLE3 x n y₁ m).1 (mixMLE3 x n y₁ m).2 y x n y₁ m := by
  obtain ⟨h1, h2⟩ := mixMLE3_pos (y₁ := y₁) (m := m) hn hdet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (0 : ℝ) < (n : ℝ) + m := by positivity
  have hp := phase2_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg n) hN.le) h1 h2
    ((toVec2_mem_paramDomain2 (θ := (τ₁Sq, τ₂Sq))).mpr ⟨hτ₁, hτ₂⟩)
  rw [← mixLogLik_S3_sub_MLE_eq (w := w) (y := y) hτ₁ hτ₂ hn hdet] at hp
  have h0 := mul_nonneg hN.le hp
  rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at h0; linarith

theorem mixLogLik_S1_sub_S3_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    {y₁ : ℕ → ℝ} {y : ℝ} {m : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixLogLik .S1 (mixMLE1 x n y₁ y m).1 (mixMLE1 x n y₁ y m).2.1 (mixMLE1 x n y₁ y m).2.2
        y x n y₁ m -
      mixLogLik .S3 0 (mixMLE3 x n y₁ m).1 (mixMLE3 x n y₁ m).2 y x n y₁ m =
      -(((n : ℝ) + m) / 2) * Real.log (1 - (suffS12X x n + suffS12Y y₁ y m) ^ 2 /
        ((suffS1X x n + suffS1Y y₁ m) * (suffS2X x n + suffS2Y y m))) := by
  obtain ⟨h11, _⟩ := mixMLE1_pos (y₁ := y₁) (y := y) (m := m) hn hdet
  obtain ⟨h13, _⟩ := mixMLE3_pos (y₁ := y₁) (m := m) hn hdet
  have hs1 : 0 < suffS1X x n + suffS1Y y₁ m :=
    add_pos_of_pos_of_nonneg (suffS1X_pos_of_det_pos hdet) (suffS1Y_nonneg y₁ m)
  have hs2 : 0 < suffS2X x n + suffS2Y y m :=
    add_pos_of_pos_of_nonneg (suffS2X_pos_of_det_pos hdet) (suffS2Y_nonneg y m)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : (n : ℝ) + m ≠ 0 := by positivity
  rw [mixLogLik_S1_at_MLE hn hdet, mixLogLik_S3_at_MLE hn hdet]
  have h2eq : (mixMLE1 x n y₁ y m).2.2 = (mixMLE3 x n y₁ m).2 := by simp [mixMLE1_def, mixMLE3_def]
  have hrat : (mixMLE1 x n y₁ y m).2.1 / (mixMLE3 x n y₁ m).1 =
      1 - (suffS12X x n + suffS12Y y₁ y m) ^ 2 /
        ((suffS1X x n + suffS1Y y₁ m) * (suffS2X x n + suffS2Y y m)) := by
    rw [mixMLE1_def, mixMLE3_def]; dsimp only; field_simp [hs1.ne', hs2.ne', hN]
  rw [h2eq, ← hrat, Real.log_div h11.ne' h13.ne']; ring

theorem mixLogLik_S2_sub_S3_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    {y₁ : ℕ → ℝ} {y : ℝ} {m : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixLogLik .S2 (mixMLE2 x n y₁ m).1 (mixMLE2 x n y₁ m).2.1 (mixMLE2 x n y₁ m).2.2
        y x n y₁ m -
      mixLogLik .S3 0 (mixMLE3 x n y₁ m).1 (mixMLE3 x n y₁ m).2 y x n y₁ m =
      -((n : ℝ) / 2) * Real.log (1 - (suffS12X x n) ^ 2 / (suffS1X x n * suffS2X x n)) := by
  obtain ⟨_, h22⟩ := mixMLE2_pos (y₁ := y₁) (m := m) hn hdet
  obtain ⟨_, h23⟩ := mixMLE3_pos (y₁ := y₁) (m := m) hn hdet
  have hs1 := suffS1X_pos_of_det_pos hdet; have hs2 := suffS2X_pos_of_det_pos hdet
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [mixLogLik_S2_at_MLE hn hdet, mixLogLik_S3_at_MLE hn hdet]
  have h1eq : (mixMLE2 x n y₁ m).2.1 = (mixMLE3 x n y₁ m).1 := by simp [mixMLE2_def, mixMLE3_def]
  have hrat : (mixMLE2 x n y₁ m).2.2 / (mixMLE3 x n y₁ m).2 =
      1 - (suffS12X x n) ^ 2 / (suffS1X x n * suffS2X x n) := by
    rw [mixMLE2_def, mixMLE3_def]; dsimp only; field_simp [hs1.ne', hs2.ne', hn']
  rw [h1eq, ← hrat, Real.log_div h22.ne' h23.ne']; ring

theorem mixLogLik_S1_sub_S2_at_MLE {x : ℕ → EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    {y₁ : ℕ → ℝ} {y : ℝ} {m : ℕ} (hn : 0 < n)
    (hdet : 0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) :
    mixLogLik .S1 (mixMLE1 x n y₁ y m).1 (mixMLE1 x n y₁ y m).2.1 (mixMLE1 x n y₁ y m).2.2
        y x n y₁ m -
      mixLogLik .S2 (mixMLE2 x n y₁ m).1 (mixMLE2 x n y₁ m).2.1 (mixMLE2 x n y₁ m).2.2
        y x n y₁ m =
      -(((n : ℝ) + m) / 2) * Real.log (1 - (suffS12X x n + suffS12Y y₁ y m) ^ 2 /
          ((suffS1X x n + suffS1Y y₁ m) * (suffS2X x n + suffS2Y y m))) +
        ((n : ℝ) / 2) * Real.log (1 - (suffS12X x n) ^ 2 / (suffS1X x n * suffS2X x n)) := by
  have h13 := mixLogLik_S1_sub_S3_at_MLE (y := y) (y₁ := y₁) (m := m) hn hdet
  have h23 := mixLogLik_S2_sub_S3_at_MLE (y := y) (y₁ := y₁) (m := m) hn hdet; linarith

/-! ### 3. Product Probability Measures, Moments, Strong Laws, and MLE Consistency -/

/-- Countable i.i.d. observational product probability measure. -/
def obsProductLaw (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) :
    Measure (ℕ → EuclideanSpace ℝ (Fin 2)) := Measure.infinitePi fun _ : ℕ ↦ obsLaw S w τ₁Sq τ₂Sq

/-- Countable i.i.d. interventional product probability measure under $\mathrm{do}(Y(2) = y)$. -/
def intProductLaw (S : CausalStructure) (w τ₁Sq y : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ intervLaw S w τ₁Sq y

/-- Joint product probability measure on pairs of observational and interventional sequences. -/
def mixProductLaw (S : CausalStructure) (w τ₁Sq τ₂Sq y : ℝ) :
    Measure ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) :=
  (obsProductLaw S w τ₁Sq τ₂Sq).prod (intProductLaw S w τ₁Sq y)

theorem obsProductLaw_def (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) :
    obsProductLaw S w τ₁Sq τ₂Sq = Measure.infinitePi fun _ : ℕ ↦ obsLaw S w τ₁Sq τ₂Sq := by rfl
theorem intProductLaw_def (S : CausalStructure) (w τ₁Sq y : ℝ) :
    intProductLaw S w τ₁Sq y = Measure.infinitePi fun _ : ℕ ↦ intervLaw S w τ₁Sq y := by rfl
theorem mixProductLaw_def (S : CausalStructure) (w τ₁Sq τ₂Sq y : ℝ) :
    mixProductLaw S w τ₁Sq τ₂Sq y =
      (obsProductLaw S w τ₁Sq τ₂Sq).prod (intProductLaw S w τ₁Sq y) := by rfl

instance instIsProbabilityMeasureObsProductLaw (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) :
    IsProbabilityMeasure (obsProductLaw S w τ₁Sq τ₂Sq) := by rw [obsProductLaw_def]; infer_instance
instance instIsProbabilityMeasureIntProductLaw (S : CausalStructure) (w τ₁Sq y : ℝ) :
    IsProbabilityMeasure (intProductLaw S w τ₁Sq y) := by rw [intProductLaw_def]; infer_instance
instance instIsProbabilityMeasureMixProductLaw (S : CausalStructure) (w τ₁Sq τ₂Sq y : ℝ) :
    IsProbabilityMeasure (mixProductLaw S w τ₁Sq τ₂Sq y) := by
  rw [mixProductLaw_def]; infer_instance

private lemma integrable_coord_mul_obsLaw (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 ≤ τ₁Sq) (hτ₂ : 0 ≤ τ₂Sq) (i j : Fin 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j) (obsLaw S w τ₁Sq τ₂Sq) := by
  rw [obsLaw_eq_multivariateGaussian S w hτ₁ hτ₂]
  have hm := integrable_prod_pow_sub_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 0
    (obsCov S w τ₁Sq τ₂Sq) (fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0))
  refine hm.congr (ae_of_all _ fun x ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp [Fin.prod_univ_two, pow_two]; ring

lemma integral_coord_mul_obsLaw (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 ≤ τ₁Sq) (hτ₂ : 0 ≤ τ₂Sq) (i j : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), x i * x j ∂obsLaw S w τ₁Sq τ₂Sq =
      obsCov S w τ₁Sq τ₂Sq i j := by
  rw [obsLaw_eq_multivariateGaussian S w hτ₁ hτ₂]
  simpa [covariance, integral_eval_multivariateGaussian] using
    covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
      (obsCov_posSemidef S w hτ₁ hτ₂) i j

theorem integral_sq_zero_obsLaw (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 ≤ τ₁Sq) (hτ₂ : 0 ≤ τ₂Sq) :
    ∫ x : EuclideanSpace ℝ (Fin 2), (x 0) ^ 2 ∂obsLaw S w τ₁Sq τ₂Sq =
      obsCov S w τ₁Sq τ₂Sq 0 0 := by simpa [pow_two] using integral_coord_mul_obsLaw S w hτ₁ hτ₂ 0 0

theorem integral_sq_one_obsLaw (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 ≤ τ₁Sq) (hτ₂ : 0 ≤ τ₂Sq) :
    ∫ x : EuclideanSpace ℝ (Fin 2), (x 1) ^ 2 ∂obsLaw S w τ₁Sq τ₂Sq =
      obsCov S w τ₁Sq τ₂Sq 1 1 := by simpa [pow_two] using integral_coord_mul_obsLaw S w hτ₁ hτ₂ 1 1

theorem integral_mul_obsLaw (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 ≤ τ₁Sq) (hτ₂ : 0 ≤ τ₂Sq) :
    ∫ x : EuclideanSpace ℝ (Fin 2), x 0 * x 1 ∂obsLaw S w τ₁Sq τ₂Sq =
      obsCov S w τ₁Sq τ₂Sq 0 1 := integral_coord_mul_obsLaw S w hτ₁ hτ₂ 0 1

lemma integrable_id_intervLaw (S : CausalStructure) (w τ₁Sq y : ℝ) :
    Integrable (fun z : ℝ ↦ z) (intervLaw S w τ₁Sq y) := by
  rw [intervLaw_def]; exact (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

lemma integrable_sq_intervLaw (S : CausalStructure) (w τ₁Sq y : ℝ) :
    Integrable (fun z : ℝ ↦ z ^ 2) (intervLaw S w τ₁Sq y) := by
  rw [intervLaw_def]
  simpa [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm
    aestronglyMeasurable_id).mp (memLp_id_gaussianReal' 2 (by simp))

theorem integral_id_intervLaw (S : CausalStructure) (w τ₁Sq y : ℝ) :
    ∫ z : ℝ, z ∂intervLaw S w τ₁Sq y = if S = .S1 then w * y else 0 := by
  rw [intervLaw_def]; exact integral_id_gaussianReal

theorem integral_sq_intervLaw (S : CausalStructure) (w : ℝ) {τ₁Sq : ℝ} (hτ₁ : 0 ≤ τ₁Sq) (y : ℝ) :
    ∫ z : ℝ, z ^ 2 ∂intervLaw S w τ₁Sq y = τ₁Sq + if S = .S1 then (w * y) ^ 2 else 0 := by
  rw [intervLaw_def, integral_sq_gaussianReal, Real.coe_toNNReal _ hτ₁]; split_ifs <;> ring

/-- Almost-sure strong law for observational sufficient statistics (Lemma A.2). -/
theorem ae_tendsto_obsSuffStats (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 ≤ τ₁Sq) (hτ₂ : 0 ≤ τ₂Sq) :
    ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq,
      Tendsto (fun n : ℕ ↦ suffS1X x n / n) atTop (𝓝 (obsCov S w τ₁Sq τ₂Sq 0 0)) ∧
      Tendsto (fun n : ℕ ↦ suffS2X x n / n) atTop (𝓝 (obsCov S w τ₁Sq τ₂Sq 1 1)) ∧
      Tendsto (fun n : ℕ ↦ suffS12X x n / n) atTop (𝓝 (obsCov S w τ₁Sq τ₂Sq 0 1)) := by
  rw [obsProductLaw_def]
  have h1 := strong_law_ae_infinitePi (obsLaw S w τ₁Sq τ₂Sq)
    ((integrable_coord_mul_obsLaw S w hτ₁ hτ₂ 0 0).congr (ae_of_all _ fun _ ↦ (pow_two _).symm))
  have h2 := strong_law_ae_infinitePi (obsLaw S w τ₁Sq τ₂Sq)
    ((integrable_coord_mul_obsLaw S w hτ₁ hτ₂ 1 1).congr (ae_of_all _ fun _ ↦ (pow_two _).symm))
  have h12 := strong_law_ae_infinitePi (obsLaw S w τ₁Sq τ₂Sq)
    (integrable_coord_mul_obsLaw S w hτ₁ hτ₂ 0 1)
  rw [integral_sq_zero_obsLaw S w hτ₁ hτ₂] at h1; rw [integral_sq_one_obsLaw S w hτ₁ hτ₂] at h2
  rw [integral_mul_obsLaw S w hτ₁ hτ₂] at h12
  filter_upwards [h1, h2, h12] with x hx1 hx2 hx12
  exact ⟨by simpa [suffS1X_def, smul_eq_mul, div_eq_inv_mul] using hx1,
    by simpa [suffS2X_def, smul_eq_mul, div_eq_inv_mul] using hx2,
    by simpa [suffS12X_def, smul_eq_mul, div_eq_inv_mul] using hx12⟩

/-- Almost-sure strong law for interventional sufficient statistics along a diverging schedule. -/
theorem ae_tendsto_intSuffStats (S : CausalStructure) (w : ℝ) {τ₁Sq : ℝ} (hτ₁ : 0 ≤ τ₁Sq)
    (y : ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∀ᵐ y₁ ∂intProductLaw S w τ₁Sq y,
      Tendsto (fun k : ℕ ↦ suffS1Y y₁ (m k) / m k) atTop
        (𝓝 (τ₁Sq + if S = .S1 then (w * y) ^ 2 else 0)) ∧
      Tendsto (fun k : ℕ ↦ suffS2Y y (m k) / m k) atTop (𝓝 (y ^ 2)) ∧
      Tendsto (fun k : ℕ ↦ suffS12Y y₁ y (m k) / m k) atTop
        (𝓝 (if S = .S1 then w * y ^ 2 else 0)) := by
  rw [intProductLaw_def]
  have h1 := strong_law_ae_infinitePi (intervLaw S w τ₁Sq y) (integrable_sq_intervLaw S w τ₁Sq y)
  have h12 := strong_law_ae_infinitePi (intervLaw S w τ₁Sq y) (integrable_id_intervLaw S w τ₁Sq y)
  rw [integral_sq_intervLaw S w hτ₁ y] at h1; rw [integral_id_intervLaw S w τ₁Sq y] at h12
  filter_upwards [h1, h12] with y₁ hy1 hy12
  refine ⟨?_, ?_, ?_⟩
  · have := hy1.comp hm
    simpa [Function.comp_def, suffS1Y_def, smul_eq_mul, div_eq_inv_mul] using this
  · exact (tendsto_const_nhds (x := y ^ 2)).congr' ((hm.eventually_gt_atTop 0).mono fun k hk ↦ by
      dsimp only; rw [suffS2Y_def]; field_simp [(Nat.cast_pos.mpr hk).ne'])
  · have hmul := (hy12.comp hm).const_mul y
    have heq : (fun k ↦ y * ((fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, y₁ j) ∘ m) k) =
        fun k ↦ suffS12Y y₁ y (m k) / m k := by
      ext k; simp [suffS12Y_def, smul_eq_mul, div_eq_mul_inv]; ring
    rw [heq] at hmul
    rwa [show y * (if S = .S1 then w * y else 0) = if S = .S1 then w * y ^ 2 else 0 by
      split_ifs <;> ring] at hmul

/-- Combined almost-sure strong law on `mixProductLaw` for diverging schedules `n` and `m`. -/
theorem ae_tendsto_mixSuffStats (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 ≤ τ₁Sq) (hτ₂ : 0 ≤ τ₂Sq) (y : ℝ) {n m : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ suffS1X ω.1 (n k) / n k) atTop (𝓝 (obsCov S w τ₁Sq τ₂Sq 0 0)) ∧
      Tendsto (fun k ↦ suffS2X ω.1 (n k) / n k) atTop (𝓝 (obsCov S w τ₁Sq τ₂Sq 1 1)) ∧
      Tendsto (fun k ↦ suffS12X ω.1 (n k) / n k) atTop (𝓝 (obsCov S w τ₁Sq τ₂Sq 0 1)) ∧
      Tendsto (fun k ↦ suffS1Y ω.2 (m k) / m k) atTop
        (𝓝 (τ₁Sq + if S = .S1 then (w * y) ^ 2 else 0)) ∧
      Tendsto (fun k ↦ suffS2Y y (m k) / m k) atTop (𝓝 (y ^ 2)) ∧
      Tendsto (fun k ↦ suffS12Y ω.2 y (m k) / m k) atTop
        (𝓝 (if S = .S1 then w * y ^ 2 else 0)) := by
  rw [mixProductLaw_def]
  have hobs := (measurePreserving_fst (μ := obsProductLaw S w τ₁Sq τ₂Sq)
    (ν := intProductLaw S w τ₁Sq y)).quasiMeasurePreserving.ae (ae_tendsto_obsSuffStats S w hτ₁ hτ₂)
  have hint := (measurePreserving_snd (μ := obsProductLaw S w τ₁Sq τ₂Sq)
    (ν := intProductLaw S w τ₁Sq y)).quasiMeasurePreserving.ae
      (ae_tendsto_intSuffStats S w hτ₁ y hm)
  filter_upwards [hobs, hint] with ω ⟨ho1, ho2, ho12⟩ ⟨hi1, hi2, hi12⟩
  exact ⟨ho1.comp hn, ho2.comp hn, ho12.comp hn, hi1, hi2, hi12⟩

theorem tendsto_obsMLE1_of_stats {x : ℕ → EuclideanSpace ℝ (Fin 2)} {m₁ m₂ m₁₂ : ℝ} (hm₂ : m₂ ≠ 0)
    (h1 : Tendsto (fun n : ℕ ↦ suffS1X x n / n) atTop (𝓝 m₁))
    (h2 : Tendsto (fun n : ℕ ↦ suffS2X x n / n) atTop (𝓝 m₂))
    (h12 : Tendsto (fun n : ℕ ↦ suffS12X x n / n) atTop (𝓝 m₁₂)) :
    Tendsto (obsMLE1 x) atTop (𝓝 (m₁₂ / m₂, (m₁ * m₂ - m₁₂ ^ 2) / m₂, m₂)) := by
  have hcomb := (h12.div h2 hm₂).prodMk ((((h1.mul h2).sub (h12.pow 2)).div h2 hm₂).prodMk h2)
  rw [← nhds_prod_eq, ← nhds_prod_eq] at hcomb
  refine hcomb.congr' ((eventually_gt_atTop 0).mono fun n hn0 ↦ ?_)
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn0).ne'
  simp only [Pi.div_apply]; rw [obsMLE1_def]
  exact Prod.ext (by field_simp [hn]) (Prod.ext (by field_simp [hn]) rfl)

theorem tendsto_obsMLE2_of_stats {x : ℕ → EuclideanSpace ℝ (Fin 2)} {m₁ m₂ m₁₂ : ℝ} (hm₁ : m₁ ≠ 0)
    (h1 : Tendsto (fun n : ℕ ↦ suffS1X x n / n) atTop (𝓝 m₁))
    (h2 : Tendsto (fun n : ℕ ↦ suffS2X x n / n) atTop (𝓝 m₂))
    (h12 : Tendsto (fun n : ℕ ↦ suffS12X x n / n) atTop (𝓝 m₁₂)) :
    Tendsto (obsMLE2 x) atTop (𝓝 (m₁₂ / m₁, m₁, (m₁ * m₂ - m₁₂ ^ 2) / m₁)) := by
  have hcomb := (h12.div h1 hm₁).prodMk (h1.prodMk (((h1.mul h2).sub (h12.pow 2)).div h1 hm₁))
  rw [← nhds_prod_eq, ← nhds_prod_eq] at hcomb
  refine hcomb.congr' ((eventually_gt_atTop 0).mono fun n hn0 ↦ ?_)
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn0).ne'
  simp only [Pi.div_apply]; rw [obsMLE2_def]
  exact Prod.ext (by field_simp [hn]) (Prod.ext rfl (by field_simp [hn]))

theorem tendsto_obsMLE3_of_stats {x : ℕ → EuclideanSpace ℝ (Fin 2)} {m₁ m₂ : ℝ}
    (h1 : Tendsto (fun n : ℕ ↦ suffS1X x n / n) atTop (𝓝 m₁))
    (h2 : Tendsto (fun n : ℕ ↦ suffS2X x n / n) atTop (𝓝 m₂)) :
    Tendsto (obsMLE3 x) atTop (𝓝 (m₁, m₂)) := by
  have h := h1.prodMk h2; rw [← nhds_prod_eq] at h; exact h

private lemma tendsto_one_sub_ratio {n m : ℕ → ℕ} {η : ℝ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    Tendsto (fun k ↦ (m k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 (1 - η)) := by
  refine (tendsto_const_nhds.sub hη).congr'
    (((hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)).mono fun k ⟨hk1, _⟩ ↦ ?_)
  have h1' : (0 : ℝ) < n k := Nat.cast_pos.mpr hk1
  have hN : (n k : ℝ) + m k ≠ 0 := by positivity
  field_simp [hN]; ring

private lemma tendsto_mix_avg {n m : ℕ → ℕ} {η a b : ℝ} {A B : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (hA : Tendsto (fun k ↦ A k / n k) atTop (𝓝 a))
    (hB : Tendsto (fun k ↦ B k / m k) atTop (𝓝 b)) :
    Tendsto (fun k ↦ (A k + B k) / ((n k : ℝ) + m k)) atTop (𝓝 (η * a + (1 - η) * b)) := by
  refine ((hη.mul hA).add ((tendsto_one_sub_ratio hn hm hη).mul hB)).congr'
    (((hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)).mono fun k ⟨hk1, hk2⟩ ↦ ?_)
  have h1' : (0 : ℝ) < n k := Nat.cast_pos.mpr hk1
  have h2' : (0 : ℝ) < m k := Nat.cast_pos.mpr hk2
  have hN : (n k : ℝ) + m k ≠ 0 := by positivity
  field_simp [h1'.ne', h2'.ne', hN]

theorem tendsto_mixMLE1_of_stats {x : ℕ → EuclideanSpace ℝ (Fin 2)} {y₁ : ℕ → ℝ} {y : ℝ}
    {n m : ℕ → ℕ} {η m1X m2X m12X m1Y m12Y : ℝ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (hS2_ne : η * m2X + (1 - η) * y ^ 2 ≠ 0)
    (h1X : Tendsto (fun k ↦ suffS1X x (n k) / n k) atTop (𝓝 m1X))
    (h2X : Tendsto (fun k ↦ suffS2X x (n k) / n k) atTop (𝓝 m2X))
    (h12X : Tendsto (fun k ↦ suffS12X x (n k) / n k) atTop (𝓝 m12X))
    (h1Y : Tendsto (fun k ↦ suffS1Y y₁ (m k) / m k) atTop (𝓝 m1Y))
    (h12Y : Tendsto (fun k ↦ suffS12Y y₁ y (m k) / m k) atTop (𝓝 m12Y)) :
    Tendsto (fun k ↦ mixMLE1 x (n k) y₁ y (m k)) atTop
      (𝓝 ((η * m12X + (1 - η) * m12Y) / (η * m2X + (1 - η) * y ^ 2),
        ((η * m1X + (1 - η) * m1Y) * (η * m2X + (1 - η) * y ^ 2) -
          (η * m12X + (1 - η) * m12Y) ^ 2) / (η * m2X + (1 - η) * y ^ 2), m2X)) := by
  have hs1 := tendsto_mix_avg hn hm hη h1X h1Y
  have hs2Y : Tendsto (fun k ↦ suffS2Y y (m k) / m k) atTop (𝓝 (y ^ 2)) :=
    (tendsto_const_nhds (x := y ^ 2)).congr' ((hm.eventually_gt_atTop 0).mono fun k hk ↦ by
      dsimp only; rw [suffS2Y_def]; field_simp [(Nat.cast_pos.mpr hk).ne'])
  have hs2 := tendsto_mix_avg hn hm hη h2X hs2Y
  have hs12 := tendsto_mix_avg hn hm hη h12X h12Y
  have hcomb := (hs12.div hs2 hS2_ne).prodMk
    ((((hs1.mul hs2).sub (hs12.pow 2)).div hs2 hS2_ne).prodMk h2X)
  rw [← nhds_prod_eq, ← nhds_prod_eq] at hcomb
  refine hcomb.congr' ((hn.eventually_gt_atTop 0).mono fun k hk ↦ ?_)
  have h1' : (0 : ℝ) < n k := Nat.cast_pos.mpr hk
  have hN : (n k : ℝ) + m k ≠ 0 := by positivity
  simp only [Pi.div_apply]; rw [mixMLE1_def]
  exact Prod.ext (by field_simp [hN]) (Prod.ext (by field_simp [hN]) rfl)

theorem tendsto_mixMLE2_of_stats {x : ℕ → EuclideanSpace ℝ (Fin 2)} {y₁ : ℕ → ℝ}
    {n m : ℕ → ℕ} {η m1X m2X m12X m1Y : ℝ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) (hm1X_ne : m1X ≠ 0)
    (h1X : Tendsto (fun k ↦ suffS1X x (n k) / n k) atTop (𝓝 m1X))
    (h2X : Tendsto (fun k ↦ suffS2X x (n k) / n k) atTop (𝓝 m2X))
    (h12X : Tendsto (fun k ↦ suffS12X x (n k) / n k) atTop (𝓝 m12X))
    (h1Y : Tendsto (fun k ↦ suffS1Y y₁ (m k) / m k) atTop (𝓝 m1Y)) :
    Tendsto (fun k ↦ mixMLE2 x (n k) y₁ (m k)) atTop
      (𝓝 (m12X / m1X, η * m1X + (1 - η) * m1Y, (m1X * m2X - m12X ^ 2) / m1X)) := by
  have hs1 := tendsto_mix_avg hn hm hη h1X h1Y
  have hv2 := ((h1X.mul h2X).sub (h12X.pow 2)).div h1X hm1X_ne
  have hcomb := (h12X.div h1X hm1X_ne).prodMk (hs1.prodMk hv2)
  rw [← nhds_prod_eq, ← nhds_prod_eq] at hcomb
  refine hcomb.congr' ((hn.eventually_gt_atTop 0).mono fun k hk ↦ ?_)
  have h1' : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  simp only [Pi.div_apply]; rw [mixMLE2_def]
  exact Prod.ext (by field_simp [h1']) (Prod.ext rfl (by field_simp [h1']))

theorem tendsto_mixMLE3_of_stats {x : ℕ → EuclideanSpace ℝ (Fin 2)} {y₁ : ℕ → ℝ}
    {n m : ℕ → ℕ} {η m1X m2X m1Y : ℝ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (h1X : Tendsto (fun k ↦ suffS1X x (n k) / n k) atTop (𝓝 m1X))
    (h2X : Tendsto (fun k ↦ suffS2X x (n k) / n k) atTop (𝓝 m2X))
    (h1Y : Tendsto (fun k ↦ suffS1Y y₁ (m k) / m k) atTop (𝓝 m1Y)) :
    Tendsto (fun k ↦ mixMLE3 x (n k) y₁ (m k)) atTop (𝓝 (η * m1X + (1 - η) * m1Y, m2X)) := by
  have h := (tendsto_mix_avg hn hm hη h1X h1Y).prodMk h2X; rw [← nhds_prod_eq] at h; exact h

theorem ae_det_pos_obsSuffStats (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop,
      0 < suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2 := by
  filter_upwards [ae_tendsto_obsSuffStats S w hτ₁.le hτ₂.le] with x ⟨h1, h2, h12⟩
  have hdet : obsCov S w τ₁Sq τ₂Sq 0 0 * obsCov S w τ₁Sq τ₂Sq 1 1 -
      (obsCov S w τ₁Sq τ₂Sq 0 1) ^ 2 = τ₁Sq * τ₂Sq := by cases S <;> simp <;> ring
  have hlim : Tendsto (fun n : ℕ ↦ (suffS1X x n / n) * (suffS2X x n / n) -
      (suffS12X x n / n) ^ 2) atTop (𝓝 (τ₁Sq * τ₂Sq)) := by
    simpa [hdet] using (h1.mul h2).sub (h12.pow 2)
  filter_upwards [hlim (Ioi_mem_nhds (mul_pos hτ₁ hτ₂)), eventually_gt_atTop 0] with n hn_det hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  change 0 < suffS1X x n / n * (suffS2X x n / n) - (suffS12X x n / n) ^ 2 at hn_det
  have hpos : 0 < (suffS1X x n * suffS2X x n - (suffS12X x n) ^ 2) / (n : ℝ) ^ 2 := by
    convert hn_det using 1; field_simp [hn'.ne']
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos hn')).mp hpos

theorem ae_tendsto_obsMLE1 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq,
      Tendsto (obsMLE1 x) atTop (𝓝 (match S with
        | .S1 => (w, τ₁Sq, τ₂Sq) | .S2 => gammaInv (w, τ₁Sq, τ₂Sq) | .S3 => (0, τ₁Sq, τ₂Sq))) := by
  filter_upwards [ae_tendsto_obsSuffStats S w hτ₁.le hτ₂.le] with x ⟨h1, h2, h12⟩
  cases S
  · have h := tendsto_obsMLE1_of_stats (by simp [hτ₂.ne']) h1 h2 h12
    simp only [obsCov_S1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    rwa [show (w * τ₂Sq / τ₂Sq, ((w ^ 2 * τ₂Sq + τ₁Sq) * τ₂Sq - (w * τ₂Sq) ^ 2) / τ₂Sq, τ₂Sq) =
        (w, τ₁Sq, τ₂Sq) from
      Prod.ext (by field_simp [hτ₂.ne']) (Prod.ext (by field_simp [hτ₂.ne']; ring) rfl)] at h
  · have hv : w ^ 2 * τ₁Sq + τ₂Sq ≠ 0 := by positivity
    have h := tendsto_obsMLE1_of_stats (by simp [hv]) h1 h2 h12
    simp only [obsCov_S2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    rwa [show (w * τ₁Sq / (w ^ 2 * τ₁Sq + τ₂Sq), (τ₁Sq * (w ^ 2 * τ₁Sq + τ₂Sq) -
        (w * τ₁Sq) ^ 2) / (w ^ 2 * τ₁Sq + τ₂Sq), w ^ 2 * τ₁Sq + τ₂Sq) =
        gammaInv (w, τ₁Sq, τ₂Sq) from by
      simp only [gammaInv_def]
      exact Prod.ext (by field_simp [hv]) (Prod.ext (by field_simp [hv]; ring) rfl)] at h
  · have h := tendsto_obsMLE1_of_stats (by simp [hτ₂.ne']) h1 h2 h12
    simp only [obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    rwa [show (0 / τ₂Sq, (τ₁Sq * τ₂Sq - 0 ^ 2) / τ₂Sq, τ₂Sq) = (0, τ₁Sq, τ₂Sq) from
      Prod.ext (by ring) (Prod.ext (by field_simp [hτ₂.ne']; ring) rfl)] at h

theorem ae_tendsto_obsMLE2 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq,
      Tendsto (obsMLE2 x) atTop (𝓝 (match S with
        | .S1 => gamma (w, τ₁Sq, τ₂Sq) | .S2 => (w, τ₁Sq, τ₂Sq) | .S3 => (0, τ₁Sq, τ₂Sq))) := by
  filter_upwards [ae_tendsto_obsSuffStats S w hτ₁.le hτ₂.le] with x ⟨h1, h2, h12⟩
  cases S
  · have hv : w ^ 2 * τ₂Sq + τ₁Sq ≠ 0 := by positivity
    have h := tendsto_obsMLE2_of_stats (by simp [hv]) h1 h2 h12
    simp only [obsCov_S1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    rwa [show (w * τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq), w ^ 2 * τ₂Sq + τ₁Sq,
        ((w ^ 2 * τ₂Sq + τ₁Sq) * τ₂Sq - (w * τ₂Sq) ^ 2) / (w ^ 2 * τ₂Sq + τ₁Sq)) =
        gamma (w, τ₁Sq, τ₂Sq) from by
      simp only [gamma_def]
      exact Prod.ext (by field_simp [hv]) (Prod.ext rfl (by field_simp [hv]; ring))] at h
  · have h := tendsto_obsMLE2_of_stats (by simp [hτ₁.ne']) h1 h2 h12
    simp only [obsCov_S2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    rwa [show (w * τ₁Sq / τ₁Sq, τ₁Sq, (τ₁Sq * (w ^ 2 * τ₁Sq + τ₂Sq) - (w * τ₁Sq) ^ 2) / τ₁Sq) =
        (w, τ₁Sq, τ₂Sq) from
      Prod.ext (by field_simp [hτ₁.ne']) (Prod.ext rfl (by field_simp [hτ₁.ne']; ring))] at h
  · have h := tendsto_obsMLE2_of_stats (by simp [hτ₁.ne']) h1 h2 h12
    simp only [obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    rwa [show (0 / τ₁Sq, τ₁Sq, (τ₁Sq * τ₂Sq - 0 ^ 2) / τ₁Sq) = (0, τ₁Sq, τ₂Sq) from
      Prod.ext (by ring) (Prod.ext rfl (by field_simp [hτ₁.ne']; ring))] at h

theorem ae_tendsto_obsMLE3 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq,
      Tendsto (obsMLE3 x) atTop (𝓝 (obsCov S w τ₁Sq τ₂Sq 0 0, obsCov S w τ₁Sq τ₂Sq 1 1)) := by
  filter_upwards [ae_tendsto_obsSuffStats S w hτ₁.le hτ₂.le] with x ⟨h1, h2, _⟩
  exact tendsto_obsMLE3_of_stats h1 h2

theorem ae_tendsto_mixMLE1 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ mixMLE1 ω.1 (n k) ω.2 y (m k)) atTop (𝓝 (match S with
        | .S1 => (w, τ₁Sq, τ₂Sq)
        | .S2 =>
            let s2 := η * (w ^ 2 * τ₁Sq + τ₂Sq) + (1 - η) * y ^ 2
            (η * w * τ₁Sq / s2,
              (η * τ₁Sq * τ₂Sq + η * (1 - η) * w ^ 2 * τ₁Sq ^ 2 + (1 - η) * y ^ 2 * τ₁Sq) / s2,
              w ^ 2 * τ₁Sq + τ₂Sq)
        | .S3 => (0, τ₁Sq, τ₂Sq))) := by
  filter_upwards [ae_tendsto_mixSuffStats S w hτ₁.le hτ₂.le y hn hm]
    with ω ⟨h1X, h2X, h12X, h1Y, _, h12Y⟩
  have h1mη : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  cases S
  · have hden : η * τ₂Sq + (1 - η) * y ^ 2 ≠ 0 := by positivity
    have h := tendsto_mixMLE1_of_stats hn hm hη (by simpa using hden) h1X h2X h12X h1Y h12Y
    simp only [obsCov_S1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte] at h
    rwa [show ((η * (w * τ₂Sq) + (1 - η) * (w * y ^ 2)) / (η * τ₂Sq + (1 - η) * y ^ 2),
        ((η * (w ^ 2 * τ₂Sq + τ₁Sq) + (1 - η) * (τ₁Sq + (w * y) ^ 2)) *
          (η * τ₂Sq + (1 - η) * y ^ 2) - (η * (w * τ₂Sq) + (1 - η) * (w * y ^ 2)) ^ 2) /
          (η * τ₂Sq + (1 - η) * y ^ 2), τ₂Sq) = (w, τ₁Sq, τ₂Sq) from
      Prod.ext (by field_simp [hden]) (Prod.ext (by field_simp [hden]; ring) rfl)] at h
  · have hden : η * (w ^ 2 * τ₁Sq + τ₂Sq) + (1 - η) * y ^ 2 ≠ 0 := by positivity
    have h := tendsto_mixMLE1_of_stats hn hm hη (by simpa using hden) h1X h2X h12X h1Y h12Y
    simp only [obsCov_S2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, reduceCtorEq, ↓reduceIte] at h
    rwa [show ((η * (w * τ₁Sq) + (1 - η) * 0) / (η * (w ^ 2 * τ₁Sq + τ₂Sq) + (1 - η) * y ^ 2),
        ((η * τ₁Sq + (1 - η) * (τ₁Sq + 0)) * (η * (w ^ 2 * τ₁Sq + τ₂Sq) + (1 - η) * y ^ 2) -
          (η * (w * τ₁Sq) + (1 - η) * 0) ^ 2) / (η * (w ^ 2 * τ₁Sq + τ₂Sq) + (1 - η) * y ^ 2),
        w ^ 2 * τ₁Sq + τ₂Sq) =
        (let s2 := η * (w ^ 2 * τ₁Sq + τ₂Sq) + (1 - η) * y ^ 2
         (η * w * τ₁Sq / s2, (η * τ₁Sq * τ₂Sq + η * (1 - η) * w ^ 2 * τ₁Sq ^ 2 +
           (1 - η) * y ^ 2 * τ₁Sq) / s2, w ^ 2 * τ₁Sq + τ₂Sq)) from
      Prod.ext (by field_simp [hden]; ring) (Prod.ext (by field_simp [hden]; ring) rfl)] at h
  · have hden : η * τ₂Sq + (1 - η) * y ^ 2 ≠ 0 := by positivity
    have h := tendsto_mixMLE1_of_stats hn hm hη (by simpa using hden) h1X h2X h12X h1Y h12Y
    simp only [obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, reduceCtorEq, ↓reduceIte] at h
    rwa [show ((η * 0 + (1 - η) * 0) / (η * τ₂Sq + (1 - η) * y ^ 2),
        ((η * τ₁Sq + (1 - η) * (τ₁Sq + 0)) * (η * τ₂Sq + (1 - η) * y ^ 2) -
          (η * 0 + (1 - η) * 0) ^ 2) / (η * τ₂Sq + (1 - η) * y ^ 2), τ₂Sq) = (0, τ₁Sq, τ₂Sq) from
      Prod.ext (by ring) (Prod.ext (by field_simp [hden]; ring) rfl)] at h

theorem ae_tendsto_mixMLE2 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ mixMLE2 ω.1 (n k) ω.2 (m k)) atTop (𝓝 (match S with
        | .S1 =>
            (w * τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq),
              η * (w ^ 2 * τ₂Sq + τ₁Sq) + (1 - η) * (w ^ 2 * y ^ 2 + τ₁Sq),
              τ₁Sq * τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq))
        | .S2 => (w, τ₁Sq, τ₂Sq)
        | .S3 => (0, τ₁Sq, τ₂Sq))) := by
  filter_upwards [ae_tendsto_mixSuffStats S w hτ₁.le hτ₂.le y hn hm]
    with ω ⟨h1X, h2X, h12X, h1Y, _, _⟩
  cases S
  · have hv : w ^ 2 * τ₂Sq + τ₁Sq ≠ 0 := by positivity
    have h := tendsto_mixMLE2_of_stats hn hm hη (by simpa using hv) h1X h2X h12X h1Y
    simp only [obsCov_S1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte] at h
    rwa [show (w * τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq),
        η * (w ^ 2 * τ₂Sq + τ₁Sq) + (1 - η) * (τ₁Sq + (w * y) ^ 2),
        ((w ^ 2 * τ₂Sq + τ₁Sq) * τ₂Sq - (w * τ₂Sq) ^ 2) / (w ^ 2 * τ₂Sq + τ₁Sq)) =
        (w * τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq),
          η * (w ^ 2 * τ₂Sq + τ₁Sq) + (1 - η) * (w ^ 2 * y ^ 2 + τ₁Sq),
          τ₁Sq * τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq)) from
      Prod.ext rfl (Prod.ext (by ring) (by field_simp [hv]; ring))] at h
  · have h := tendsto_mixMLE2_of_stats hn hm hη (by simp [hτ₁.ne']) h1X h2X h12X h1Y
    simp only [obsCov_S2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, reduceCtorEq, ↓reduceIte] at h
    rwa [show (w * τ₁Sq / τ₁Sq, η * τ₁Sq + (1 - η) * (τ₁Sq + 0),
        (τ₁Sq * (w ^ 2 * τ₁Sq + τ₂Sq) - (w * τ₁Sq) ^ 2) / τ₁Sq) = (w, τ₁Sq, τ₂Sq) from
      Prod.ext (by field_simp [hτ₁.ne']) (Prod.ext (by ring) (by field_simp [hτ₁.ne']; ring))] at h
  · have h := tendsto_mixMLE2_of_stats hn hm hη (by simp [hτ₁.ne']) h1X h2X h12X h1Y
    simp only [obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, reduceCtorEq, ↓reduceIte] at h
    rwa [show (0 / τ₁Sq, η * τ₁Sq + (1 - η) * (τ₁Sq + 0), (τ₁Sq * τ₂Sq - 0 ^ 2) / τ₁Sq) =
        (0, τ₁Sq, τ₂Sq) from
      Prod.ext (by ring) (Prod.ext (by ring) (by field_simp [hτ₁.ne']; ring))] at h

theorem ae_tendsto_mixMLE3 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η)) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y,
      Tendsto (fun k ↦ mixMLE3 ω.1 (n k) ω.2 (m k)) atTop (𝓝 (match S with
        | .S1 => (η * (w ^ 2 * τ₂Sq + τ₁Sq) + (1 - η) * (w ^ 2 * y ^ 2 + τ₁Sq), τ₂Sq)
        | .S2 => (τ₁Sq, w ^ 2 * τ₁Sq + τ₂Sq)
        | .S3 => (τ₁Sq, τ₂Sq))) := by
  filter_upwards [ae_tendsto_mixSuffStats S w hτ₁.le hτ₂.le y hn hm]
    with ω ⟨h1X, h2X, _, h1Y, _, _⟩
  have h := tendsto_mixMLE3_of_stats hn hm hη h1X h2X h1Y
  cases S
  · simp only [obsCov_S1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte] at h
    rwa [show (η * (w ^ 2 * τ₂Sq + τ₁Sq) + (1 - η) * (τ₁Sq + (w * y) ^ 2), τ₂Sq) =
        (η * (w ^ 2 * τ₂Sq + τ₁Sq) + (1 - η) * (w ^ 2 * y ^ 2 + τ₁Sq), τ₂Sq) from
      Prod.ext (by ring) rfl] at h
  · simp only [obsCov_S2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, reduceCtorEq, ↓reduceIte] at h
    rwa [show (η * τ₁Sq + (1 - η) * (τ₁Sq + 0), w ^ 2 * τ₁Sq + τ₂Sq) =
        (τ₁Sq, w ^ 2 * τ₁Sq + τ₂Sq) from Prod.ext (by ring) rfl] at h
  · simp only [obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, reduceCtorEq, ↓reduceIte] at h
    rwa [show (η * τ₁Sq + (1 - η) * (τ₁Sq + 0), τ₂Sq) = (τ₁Sq, τ₂Sq) from
      Prod.ext (by ring) rfl] at h

end Papers.arxiv_2603_26460
