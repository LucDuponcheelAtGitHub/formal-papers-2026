module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Sur Richard Park, Auroni Huque Hashim,
   Siu Wun Cheung, Youngsoo Choi, Yeonjong Shin, "WGFINNs: Weak formulation-based GENERIC
   formalism informed neural networks", arXiv:2604.02601 (v2), https://arxiv.org/abs/2604.02601.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2604_02601.WeakFormBasic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Asymptotic Analysis of the $m = 1$ Weak-Form Estimator

This module formalizes the variance profile bounds $1 / 2 < V(z) < 1$, exact probabilistic
variance identities, long-support consistency ($S \to \infty$), short-support divergence
($S \to 0^+$) under Gaussian noise, and joint non-vacuity for the $m = 1$ weak-form estimator of
$\dot{x} = \lambda x$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_02601.thetaWeakStarL1`,
  `Papers.arxiv_2604_02601.thetaWeakStar_one_eq_thetaWeakStarL1`: explicit $m = 1$ estimator
  formula and its equality with `thetaWeakStar 1`.
* `Papers.arxiv_2604_02601.weakRatio`, `Papers.arxiv_2604_02601.weakVarianceProfile`,
  `Papers.arxiv_2604_02601.weakVarianceProfile_gt_half`,
  `Papers.arxiv_2604_02601.weakVarianceProfile_lt_one`: hyperbolic ratio and variance profile
  $V(z)$ satisfying $1 / 2 < V(z) < 1$ for $z \ne 0$, with limits $1$ as $|z| \to \infty$ and
  $1 / 2$ as $z \to 0$.
* `Papers.arxiv_2604_02601.variance_symmInner_psiComb_one_zero`,
  `Papers.arxiv_2604_02601.variance_symmInner_psiComb_one_inv`: exact probabilistic variance
  identities for $\langle \bm{E}, \Psi_{1,0} \rangle$ and
  $\langle \bm{E}, \Psi_{1,\lambda^{-1}} \rangle$.
* `Papers.arxiv_2604_02601.prop_weak_form_L1_tendsto_atTop`,
  `Papers.arxiv_2604_02601.prop_weak_form_L1_diverge_ae_atZero`,
  `Papers.arxiv_2604_02601.prop_weak_form_L1_diverge_in_prob_atZero`,
  `Papers.arxiv_2604_02601.prop_weak_form_L1_nonvacuity`: consistency, divergence directly for
  `thetaWeakStar 1`, and a product-Gaussian joint non-vacuity witness.

## Source correspondence

* Section 4.2, Theorem 4.3 (`Analysis.tex:158-175`) and Appendix A.3
  (`Appendix.tex:206-272`) $\leftrightarrow$ `thetaWeakStarL1`, `weakVarianceProfile`,
  `weakVarianceProfile_gt_half`, `weakVarianceProfile_lt_one`,
  `variance_symmInner_psiComb_one_zero`, `variance_symmInner_psiComb_one_inv`,
  `prop_weak_form_L1_tendsto_atTop`, `prop_weak_form_L1_diverge_ae_atZero`,
  `prop_weak_form_L1_diverge_in_prob_atZero`, `prop_weak_form_L1_nonvacuity`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Papers.arxiv_2604_02601

/-! ### 1. Explicit $m = 1$ Estimator Formula, Variance Profile Bounds, and Variance Identities -/

/-- The $m = 1$ weak-form estimator $\theta^*_{\mathrm{weak}}(S)$ as a function of support length
$S = 2h$ and standardized noise $E$: $$\theta^*_{\mathrm{weak}}(S) =
\lambda - \lambda \frac{\langle \bm{E}, \Psi_{1,\lambda^{-1}} \rangle}{
\frac{x_0}{\sigma}\left(1 + \frac{e_\lambda(S/2)}{\lambda (S/2)}\right) +
\langle \bm{E}, \Psi_{1,0} \rangle}.$$ -/
noncomputable def thetaWeakStarL1 (x₀ lam S σ : ℝ) (E : ℤ → ℝ) : ℝ :=
  let w0 : ℤ → ℝ := fun _ ↦ 1
  lam -
    lam * symmInner 1 E (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 lam⁻¹) /
      ((x₀ / σ) * (1 + eLambda lam (S / 2) / (lam * (S / 2))) +
        symmInner 1 E (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 0))
@[simp, grind =] theorem thetaWeakStarL1_def (x₀ lam S σ : ℝ) (E : ℤ → ℝ) :
    thetaWeakStarL1 x₀ lam S σ E = let w0 : ℤ → ℝ := fun _ ↦ 1
      lam - lam * symmInner 1 E
          (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 lam⁻¹) /
        ((x₀ / σ) * (1 + eLambda lam (S / 2) / (lam * (S / 2))) +
          symmInner 1 E (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 0)) := by
  rfl

/-- For any quadrature weights $w$ with $w_0 \ne 0$, $w_1 \ne 0$, and $w_{-1} = w_1$,
`thetaWeakStarL1` coincides with the representation using `psi w (phiL1 lam S w)` and
`psi w (phiDerivL1 S w)`. -/
theorem thetaWeakStarL1_eq (x₀ lam S σ : ℝ) (E w : ℤ → ℝ)
    (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1) : thetaWeakStarL1 x₀ lam S σ E = lam -
        lam * symmInner 1 E (psiComb (psi w (phiL1 lam S w)) (psi w (phiDerivL1 S w)) 1 lam⁻¹) /
          ((x₀ / σ) * (1 + eLambda lam (S / 2) / (lam * (S / 2))) +
            symmInner 1 E (psiComb (psi w (phiL1 lam S w)) (psi w (phiDerivL1 S w)) 1 0)) := by
  rw [thetaWeakStarL1_def]; dsimp only
  rw [psi_phiL1_eq_unit lam S hw0 hw1 hwsym, psi_phiDerivL1_eq_unit S hw1 hwsym]

/-- The $m = 1$ weak-form minimizer `thetaWeakStar 1` with test function `phiL1` and `phiDerivL1`
equals `thetaWeakStarL1`. -/
theorem thetaWeakStar_one_eq_thetaWeakStarL1 (x₀ lam S σ : ℝ) (E w : ℤ → ℝ)
    (hlam : lam ≠ 0) (hS : 0 < S) (hσ : σ ≠ 0)
    (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1) (hden : ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
      (x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + σ * E i) * psi w (phiL1 lam S w) i ≠ 0) :
    thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + σ * E i)
        (psi w (phiL1 lam S w)) (psi w (phiDerivL1 S w)) = thetaWeakStarL1 x₀ lam S σ E := by
  rcases phiL1_satisfies_thm_weak_form lam S w hlam hS hw0 hw1 hwsym with
    ⟨hw, hphi, hphiD, hphiD0, hsum, hcond4, hcond5⟩
  have hinter := thm_weak_form_intermediate 1 x₀ lam (S / 2) σ w (phiL1 lam S w) (phiDerivL1 S w)
      (fun i ↦ σ * E i) hlam hσ hw hphi hphiD hphiD0 hsum hcond4 hden
  have hE : (fun i ↦ σ⁻¹ * (σ * E i)) = E := by ext i; exact inv_mul_cancel_left₀ hσ (E i)
  have heD_ne := eLambdaDeriv_ne_zero hlam (div_ne_zero hS.ne' two_ne_zero)
  have hdet : 2 * lam⁻¹ * ∑ k ∈ Finset.Icc (1 : ℕ) 1,
            psi w (phiL1 lam S w) (k : ℤ) * eLambdaDeriv lam ((k : ℝ) * (S / 2)) =
        eLambda lam (S / 2) / (lam * (S / 2)) := by
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Nat.cast_one, one_mul,
      psi_phiL1_one lam S hw1]; field_simp [hlam, hS.ne', heD_ne]
  rw [hinter, hcond5, mul_zero, zero_add, hE, hdet, thetaWeakStarL1_eq x₀ lam S σ E w hw0 hw1 hwsym]

/-- The hyperbolic ratio $r(z) = (\sinh z - z) / (z (\cosh z - 1))$. -/
noncomputable def weakRatio (z : ℝ) : ℝ := (Real.sinh z - z) / (z * (Real.cosh z - 1))
@[simp, grind =] theorem weakRatio_def (z : ℝ) :
    weakRatio z = (Real.sinh z - z) / (z * (Real.cosh z - 1)) := by rfl

/-- The variance profile function
$$V(z) = \left(1 - \frac{\sinh(z) - z}{z(\cosh(z) - 1)}\right)^2 +
\frac{1}{2}\left(\frac{\sinh(z) - z}{z(\cosh(z) - 1)}\right)^2.$$ -/
noncomputable def weakVarianceProfile (z : ℝ) : ℝ :=
  (1 - (Real.sinh z - z) / (z * (Real.cosh z - 1))) ^ 2 +
    2⁻¹ * ((Real.sinh z - z) / (z * (Real.cosh z - 1))) ^ 2
@[simp, grind =] theorem weakVarianceProfile_def (z : ℝ) : weakVarianceProfile z =
      (1 - (Real.sinh z - z) / (z * (Real.cosh z - 1))) ^ 2 +
        2⁻¹ * ((Real.sinh z - z) / (z * (Real.cosh z - 1))) ^ 2 := by rfl
private theorem weakVarianceProfile_eq_weakRatio (z : ℝ) :
    weakVarianceProfile z = (1 - weakRatio z) ^ 2 + 2⁻¹ * (weakRatio z) ^ 2 := by rfl

/-- Even symmetry of the hyperbolic ratio: $r(-z) = r(z)$. -/
theorem weakRatio_neg (z : ℝ) : weakRatio (-z) = weakRatio z := by
  rw [weakRatio_def, weakRatio_def, Real.sinh_neg, Real.cosh_neg]
  rw [show -Real.sinh z - -z = -(Real.sinh z - z) by ring,
    show -z * (Real.cosh z - 1) = -(z * (Real.cosh z - 1)) by ring, neg_div_neg_eq]

/-- For every $z \ne 0$, the hyperbolic ratio satisfies $r(z) > 0$. -/
theorem weakRatio_pos {z : ℝ} (hz : z ≠ 0) : 0 < weakRatio z := by
  have hpos : ∀ {u : ℝ}, 0 < u → 0 < weakRatio u := fun hu ↦
    div_pos (sub_pos.mpr (lt_sinh_of_pos hu)) (mul_pos hu (cosh_sub_one_pos_of_ne_zero hu.ne'))
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [← weakRatio_neg]; exact hpos (neg_pos.mpr hlt)
  · exact hpos hgt

private theorem pos_of_hasDerivAt_pos_on_Ioi {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0) (hf' : ∀ t, 0 < t → 0 < f' t)
    {t : ℝ} (ht : 0 < t) : 0 < f t := by
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s _ ↦ (hf s).continuousAt.continuousWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs; rw [(hf s).deriv]; exact hf' s hs)
  have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
  rwa [hf0] at hlt

/-- For every $z \ne 0$, the hyperbolic ratio satisfies $r(z) < 1 / 3$. -/
theorem weakRatio_lt_one_third {z : ℝ} (hz : z ≠ 0) : weakRatio z < 1 / 3 := by
  have hpos : ∀ {u : ℝ}, 0 < u → weakRatio u < 1 / 3 := fun {u} hu ↦ by
    let f2 : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
    let f1 : ℝ → ℝ := fun t ↦ t * Real.sinh t - 2 * Real.cosh t + 2
    let f0 : ℝ → ℝ := fun t ↦ t * Real.cosh t - 3 * Real.sinh t + 2 * t
    have hf2 : ∀ t, HasDerivAt f2 (t * Real.sinh t) t := fun t ↦
      (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).congr_deriv
        (by ring)
    have hf1 : ∀ t, HasDerivAt f1 (f2 t) t := fun t ↦
      ((((hasDerivAt_id' t).mul (Real.hasDerivAt_sinh t)).sub
        ((Real.hasDerivAt_cosh t).const_mul 2)).add_const 2).congr_deriv (by dsimp only [f2]; ring)
    have hf0 : ∀ t, HasDerivAt f0 (f1 t) t := fun t ↦
      ((((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub
        ((Real.hasDerivAt_sinh t).const_mul 3)).add
        ((hasDerivAt_id' t).const_mul 2)).congr_deriv (by dsimp only [f1]; ring)
    have hf2_pos : ∀ t, 0 < t → 0 < f2 t := fun t ht ↦ pos_of_hasDerivAt_pos_on_Ioi hf2
      (by simp [f2]) (fun s hs ↦ mul_pos hs (lt_trans hs (lt_sinh_of_pos hs))) ht
    have hf0_pos : 0 < f0 u := pos_of_hasDerivAt_pos_on_Ioi hf0 (by simp [f0])
      (fun t ht ↦ pos_of_hasDerivAt_pos_on_Ioi hf1 (by simp [f1]) hf2_pos ht) hu
    rw [weakRatio_def, div_lt_iff₀ (mul_pos hu (cosh_sub_one_pos_of_ne_zero hu.ne'))]
    dsimp only [f0] at hf0_pos; linarith
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · rw [← weakRatio_neg]; exact hpos (neg_pos.mpr hlt)
  · exact hpos hgt

/-- For every $z \ne 0$, the variance profile satisfies $1 / 2 < V(z)$. -/
theorem weakVarianceProfile_gt_half {z : ℝ} (hz : z ≠ 0) : 1 / 2 < weakVarianceProfile z := by
  rw [weakVarianceProfile_eq_weakRatio]
  have h1 := weakRatio_pos hz; have h2 := weakRatio_lt_one_third hz; nlinarith

/-- For every $z \ne 0$, the variance profile satisfies $V(z) < 1$. -/
theorem weakVarianceProfile_lt_one {z : ℝ} (hz : z ≠ 0) : weakVarianceProfile z < 1 := by
  rw [weakVarianceProfile_eq_weakRatio]
  have h1 := weakRatio_pos hz; have h2 := weakRatio_lt_one_third hz; nlinarith

/-- Helper identity expressing `eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2))` in terms of
$z = \lambda S / 2$. -/
theorem eLambda_div_S_eLambdaDeriv_eq (lam S : ℝ) (hlam : lam ≠ 0) (hS : S ≠ 0) :
    eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2)) =
      2⁻¹ * ((Real.sinh (lam * (S / 2)) - lam * (S / 2)) /
        ((lam * (S / 2)) * (Real.cosh (lam * (S / 2)) - 1))) := by
  have hcosh := cosh_sub_one_ne_zero_of_ne_zero (mul_ne_zero hlam (div_ne_zero hS two_ne_zero))
  rw [eLambda_def, eLambdaDeriv_def]; field_simp [hlam, hS, hcosh]
private theorem eLambda_div_S_eLambdaDeriv_eq_weakRatio (lam S : ℝ) (hlam : lam ≠ 0) (hS : S ≠ 0) :
    eLambda lam (S / 2) / (S * eLambdaDeriv lam (S / 2)) = 2⁻¹ * weakRatio (lam * (S / 2)) :=
  eLambda_div_S_eLambdaDeriv_eq lam S hlam hS

/-- The Euclidean squared norm $\sum_{i=-1}^1 (\Psi_{1,0})_i^2$ of the denominator test vector for
$m = 1$ equals $V(\lambda S / 2)$. -/
theorem sum_sq_psiComb_one_zero_eq_weakVarianceProfile (lam S : ℝ) (w : ℤ → ℝ)
    (hlam : lam ≠ 0) (hS : S ≠ 0) (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1) :
    ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
        (psiComb (psi w (phiL1 lam S w)) (psi w (phiDerivL1 S w)) 1 0 i) ^ 2 =
      weakVarianceProfile (lam * (S / 2)) := by
  rw [sum_Icc_neg_one_one]
  simp only [psiComb_one_zero, psi_phiL1_neg_one lam S hw1 hwsym,
    psi_phiL1_zero lam S hw0, psi_phiL1_one lam S hw1,
    eLambda_div_S_eLambdaDeriv_eq_weakRatio lam S hlam hS, weakVarianceProfile_eq_weakRatio]; ring

/-- The Euclidean squared norm $\sum_{i=-1}^1 (\Psi_{1,\lambda^{-1}})_i^2$ of the numerator test
vector for $m = 1$ equals $V(\lambda S / 2) + \frac{1}{2(\lambda S / 2)^2}$. -/
theorem sum_sq_psiComb_one_inv_eq_weakVarianceProfile (lam S : ℝ) (w : ℤ → ℝ)
    (hlam : lam ≠ 0) (hS : S ≠ 0) (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1) :
    ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
        (psiComb (psi w (phiL1 lam S w)) (psi w (phiDerivL1 S w)) 1 lam⁻¹ i) ^ 2 =
      weakVarianceProfile (lam * (S / 2)) + 1 / (2 * (lam * (S / 2)) ^ 2) := by
  rw [sum_Icc_neg_one_one]
  simp only [psiComb_apply, one_mul,
    psi_phiL1_neg_one lam S hw1 hwsym, psi_phiL1_zero lam S hw0, psi_phiL1_one lam S hw1,
    psi_phiDerivL1_neg_one S hw1 hwsym, psi_phiDerivL1_zero S w, psi_phiDerivL1_one S hw1,
    eLambda_div_S_eLambdaDeriv_eq_weakRatio lam S hlam hS, weakVarianceProfile_eq_weakRatio]
  field_simp [hlam, hS]; ring

/-- For pairwise independent unit-variance square-integrable random variables $E_i$, the variance
of the symmetric inner product $\langle \bm{E}, c \rangle$ equals $\sum_{i=-m}^m c_i^2$. -/
theorem variance_symmInner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (m : ℕ) {E : ℤ → Ω → ℝ} (c : ℤ → ℝ)
    (hmem : ∀ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), MemLp (E i) 2 μ)
    (hindep : Set.Pairwise (↑(Finset.Icc (-(m : ℤ)) (m : ℤ))) fun i j ↦ IndepFun (E i) (E j) μ)
    (hvar : ∀ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), variance (E i) μ = 1) :
    variance (fun ω ↦ symmInner m (fun i ↦ E i ω) c) μ =
      ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (c i) ^ 2 := by
  have hfun : (fun ω ↦ symmInner m (fun i ↦ E i ω) c) =
      ∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), fun ω ↦ E i ω * c i := by
    ext ω; simp [symmInner_def, Finset.sum_apply]
  rw [hfun, IndepFun.variance_sum (fun i hi ↦ (hmem i hi).mul_const (c i))
    (fun i hi j hj hij ↦ (hindep hi hj hij).comp (measurable_id.mul_const _)
      (measurable_id.mul_const _))]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [variance_mul_const, hvar i hi, one_mul]

/-- Exact variance of the denominator noise inner product $\langle \bm{E}, \Psi_{1,0} \rangle$
for $m = 1$: $\mathrm{Var}(\langle \bm{E}, \Psi_{1,0} \rangle) = V(\lambda S / 2)$. -/
theorem variance_symmInner_psiComb_one_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {lam S : ℝ} {w : ℤ → ℝ} {E : ℤ → Ω → ℝ}
    (hlam : lam ≠ 0) (hS : S ≠ 0) (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1)
    (hmem : ∀ i ∈ Finset.Icc (-1 : ℤ) 1, MemLp (E i) 2 μ)
    (hindep : Set.Pairwise (↑(Finset.Icc (-1 : ℤ) 1)) fun i j ↦ IndepFun (E i) (E j) μ)
    (hvar : ∀ i ∈ Finset.Icc (-1 : ℤ) 1, variance (E i) μ = 1) :
    variance (fun ω ↦ symmInner 1 (E · ω)
        (psiComb (psi w (phiL1 lam S w)) (psi w (phiDerivL1 S w)) 1 0)) μ =
      weakVarianceProfile (lam * (S / 2)) := by
  rw [variance_symmInner 1 _ (by simpa using hmem) (by simpa using hindep) (by simpa using hvar)]
  simpa using sum_sq_psiComb_one_zero_eq_weakVarianceProfile lam S w hlam hS hw0 hw1 hwsym

/-- Exact variance of the numerator noise inner product
$\langle \bm{E}, \Psi_{1,\lambda^{-1}} \rangle$ for $m = 1$:
$\mathrm{Var}(\langle \bm{E}, \Psi_{1,\lambda^{-1}} \rangle) =
V(\lambda S / 2) + \frac{1}{2(\lambda S / 2)^2}$. -/
theorem variance_symmInner_psiComb_one_inv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {lam S : ℝ} {w : ℤ → ℝ} {E : ℤ → Ω → ℝ}
    (hlam : lam ≠ 0) (hS : S ≠ 0) (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1)
    (hmem : ∀ i ∈ Finset.Icc (-1 : ℤ) 1, MemLp (E i) 2 μ)
    (hindep : Set.Pairwise (↑(Finset.Icc (-1 : ℤ) 1)) fun i j ↦ IndepFun (E i) (E j) μ)
    (hvar : ∀ i ∈ Finset.Icc (-1 : ℤ) 1, variance (E i) μ = 1) :
    variance (fun ω ↦ symmInner 1 (E · ω)
        (psiComb (psi w (phiL1 lam S w)) (psi w (phiDerivL1 S w)) 1 lam⁻¹)) μ =
      weakVarianceProfile (lam * (S / 2)) + 1 / (2 * (lam * (S / 2)) ^ 2) := by
  rw [variance_symmInner 1 _ (by simpa using hmem) (by simpa using hindep) (by simpa using hvar)]
  simpa using sum_sq_psiComb_one_inv_eq_weakVarianceProfile lam S w hlam hS hw0 hw1 hwsym

/-! ### 2. Asymptotic Limits of Hyperbolic Ratios and Variance Profile -/

private theorem tendsto_weakRatio_atTop : Tendsto weakRatio atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    (by filter_upwards [eventually_ge_atTop (3 : ℝ)] with z hz
        exact (weakRatio_pos (by linarith)).le) ?_
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with z hz
  have hcosh_ge : 2 ≤ Real.cosh z := by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp z, (Real.exp_pos (-z)).le]
  have hsinh_le : Real.sinh z ≤ Real.cosh z := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [(Real.exp_pos (-z)).le]
  rw [weakRatio_def, div_le_iff₀ (mul_pos (by linarith : (0 : ℝ) < z) (by linarith))]
  calc Real.sinh z - z ≤ 2 * (Real.cosh z - 1) := by linarith
    _ = 2 / z * (z * (Real.cosh z - 1)) := by field_simp [(by linarith : z ≠ 0)]
private theorem tendsto_weakRatio_atBot : Tendsto weakRatio atBot (𝓝 0) :=
  (tendsto_weakRatio_atTop.comp tendsto_neg_atBot_atTop).congr fun z ↦ weakRatio_neg z

/-- As $z \to +\infty$, $V(z) \to 1$. -/
theorem tendsto_weakVarianceProfile_atTop : Tendsto weakVarianceProfile atTop (𝓝 1) := by
  have h1 : Tendsto (fun z : ℝ ↦ (1 - weakRatio z) ^ 2 + 2⁻¹ * (weakRatio z) ^ 2)
      atTop (𝓝 ((1 - 0) ^ 2 + 2⁻¹ * (0 : ℝ) ^ 2)) :=
    ((tendsto_const_nhds.sub tendsto_weakRatio_atTop).pow 2).add
      (tendsto_const_nhds.mul (tendsto_weakRatio_atTop.pow 2))
  rw [(by norm_num : ((1 - 0 : ℝ) ^ 2 + 2⁻¹ * (0 : ℝ) ^ 2) = 1)] at h1; exact h1

/-- As $z \to -\infty$, $V(z) \to 1$. -/
theorem tendsto_weakVarianceProfile_atBot : Tendsto weakVarianceProfile atBot (𝓝 1) :=
  (tendsto_weakVarianceProfile_atTop.comp tendsto_neg_atBot_atTop).congr fun z ↦ by
    rw [Function.comp_apply, weakVarianceProfile_eq_weakRatio, weakVarianceProfile_eq_weakRatio,
      weakRatio_neg]

private theorem lhopital_nhdsNE_zero {f g f' g' : ℝ → ℝ} {l : ℝ}
    (hf : ∀ z, HasDerivAt f (f' z) z) (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg' : ∀ z ≠ 0, g' z ≠ 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hlim : Tendsto (fun z ↦ f' z / g' z) (𝓝[≠] 0) (𝓝 l)) :
    Tendsto (fun z ↦ f z / g z) (𝓝[≠] 0) (𝓝 l) :=
  HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hf) (Eventually.of_forall hg)
    (eventually_nhdsWithin_of_forall hg')
    (by have h : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) :=
          (hf 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds; rwa [hf0] at h)
    (by have h : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
          (hg 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds; rwa [hg0] at h) hlim
private theorem tendsto_sinh_div_id_nhdsNE_zero :
    Tendsto (fun z : ℝ ↦ Real.sinh z / z) (𝓝[≠] 0) (𝓝 1) :=
  lhopital_nhdsNE_zero Real.hasDerivAt_sinh hasDerivAt_id (fun _ _ ↦ one_ne_zero) Real.sinh_zero rfl
    (by simpa using (Real.continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds)
private theorem tendsto_cosh_sub_one_div_sq_nhdsNE_zero :
    Tendsto (fun z : ℝ ↦ (Real.cosh z - 1) / z ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  refine lhopital_nhdsNE_zero (fun z ↦ by simpa using (Real.hasDerivAt_cosh z).sub_const 1)
    (fun z ↦ by simpa using hasDerivAt_pow 2 z) (fun z hz ↦ mul_ne_zero two_ne_zero hz)
    (by simp) (by simp) ?_
  have h := tendsto_const_nhds (x := (1 / 2 : ℝ)).mul tendsto_sinh_div_id_nhdsNE_zero
  rw [mul_one] at h; exact h.congr fun z ↦ by ring
private theorem tendsto_sinh_sub_div_cube_nhdsNE_zero :
    Tendsto (fun z : ℝ ↦ (Real.sinh z - z) / z ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
  refine lhopital_nhdsNE_zero (fun z ↦ (Real.hasDerivAt_sinh z).sub (hasDerivAt_id z))
    (fun z ↦ by simpa using hasDerivAt_pow 3 z)
    (fun z hz ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 hz)) (by simp) (by simp) ?_
  have h := tendsto_const_nhds (x := (1 / 3 : ℝ)).mul tendsto_cosh_sub_one_div_sq_nhdsNE_zero
  rw [(by norm_num : (1 / 3 : ℝ) * (1 / 2) = 1 / 6)] at h; exact h.congr fun z ↦ by ring
private theorem tendsto_cosh_taylor2_div_pow4_nhdsNE_zero :
    Tendsto (fun z : ℝ ↦ (Real.cosh z - 1 - z ^ 2 / 2) / z ^ 4) (𝓝[≠] 0) (𝓝 (1 / 24)) := by
  refine lhopital_nhdsNE_zero (fun z ↦ ((Real.hasDerivAt_cosh z).sub_const 1).sub
      ((hasDerivAt_pow 2 z).div_const 2)) (fun z ↦ by simpa using hasDerivAt_pow 4 z)
    (fun z hz ↦ mul_ne_zero (by norm_num) (pow_ne_zero 3 hz)) (by simp) (by simp) ?_
  have h := tendsto_const_nhds (x := (1 / 4 : ℝ)).mul tendsto_sinh_sub_div_cube_nhdsNE_zero
  rw [(by norm_num : (1 / 4 : ℝ) * (1 / 6) = 1 / 24)] at h; exact h.congr fun z ↦ by simp; ring
private theorem tendsto_sinh_taylor3_div_pow5_nhdsNE_zero :
    Tendsto (fun z : ℝ ↦ (Real.sinh z - z - z ^ 3 / 6) / z ^ 5) (𝓝[≠] 0) (𝓝 (1 / 120)) := by
  refine lhopital_nhdsNE_zero (fun z ↦ ((Real.hasDerivAt_sinh z).sub (hasDerivAt_id z)).sub
      ((hasDerivAt_pow 3 z).div_const 6)) (fun z ↦ by simpa using hasDerivAt_pow 5 z)
    (fun z hz ↦ mul_ne_zero (by norm_num) (pow_ne_zero 4 hz)) (by simp) (by simp) ?_
  have h := tendsto_const_nhds (x := (1 / 5 : ℝ)).mul tendsto_cosh_taylor2_div_pow4_nhdsNE_zero
  rw [(by norm_num : (1 / 5 : ℝ) * (1 / 24) = 1 / 120)] at h; exact h.congr fun z ↦ by simp; ring
private theorem tendsto_cosh_taylor4_div_pow6_nhdsNE_zero :
    Tendsto (fun z : ℝ ↦ (Real.cosh z - 1 - z ^ 2 / 2 - z ^ 4 / 24) / z ^ 6)
      (𝓝[≠] 0) (𝓝 (1 / 720)) := by
  refine lhopital_nhdsNE_zero (fun z ↦ (((Real.hasDerivAt_cosh z).sub_const 1).sub
      ((hasDerivAt_pow 2 z).div_const 2)).sub ((hasDerivAt_pow 4 z).div_const 24))
    (fun z ↦ by simpa using hasDerivAt_pow 6 z)
    (fun z hz ↦ mul_ne_zero (by norm_num) (pow_ne_zero 5 hz)) (by simp) (by simp) ?_
  have h := tendsto_const_nhds (x := (1 / 6 : ℝ)).mul tendsto_sinh_taylor3_div_pow5_nhdsNE_zero
  rw [(by norm_num : (1 / 6 : ℝ) * (1 / 120) = 1 / 720)] at h; exact h.congr fun z ↦ by simp; ring
private theorem tendsto_sinh_taylor5_div_pow7_nhdsNE_zero :
    Tendsto (fun z : ℝ ↦ (Real.sinh z - z - z ^ 3 / 6 - z ^ 5 / 120) / z ^ 7)
      (𝓝[≠] 0) (𝓝 (1 / 5040)) := by
  refine lhopital_nhdsNE_zero (fun z ↦ (((Real.hasDerivAt_sinh z).sub (hasDerivAt_id z)).sub
      ((hasDerivAt_pow 3 z).div_const 6)).sub ((hasDerivAt_pow 5 z).div_const 120))
    (fun z ↦ by simpa using hasDerivAt_pow 7 z)
    (fun z hz ↦ mul_ne_zero (by norm_num) (pow_ne_zero 6 hz)) (by simp) (by simp) ?_
  have h := tendsto_const_nhds (x := (1 / 7 : ℝ)).mul tendsto_cosh_taylor4_div_pow6_nhdsNE_zero
  rw [(by norm_num : (1 / 7 : ℝ) * (1 / 720) = 1 / 5040)] at h
  exact h.congr fun z ↦ by simp; ring
private theorem tendsto_weakRatio_nhdsNE_zero : Tendsto weakRatio (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  have h := tendsto_sinh_sub_div_cube_nhdsNE_zero.div
    tendsto_cosh_sub_one_div_sq_nhdsNE_zero (by norm_num)
  rw [(by norm_num : (1 / 6 : ℝ) / (1 / 2) = 1 / 3)] at h; refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  dsimp only [Pi.div_apply]; rw [weakRatio_def]
  field_simp [hz, cosh_sub_one_ne_zero_of_ne_zero hz]
private theorem tendsto_weakRatio_sub_div_sq_nhdsNE_zero :
    Tendsto (fun z : ℝ ↦ (weakRatio z - 1 / 3) / z ^ 2) (𝓝[≠] 0) (𝓝 (-1 / 90)) := by
  have hdiv := (tendsto_sinh_taylor3_div_pow5_nhdsNE_zero.sub
      (tendsto_const_nhds (x := (1 / 3 : ℝ)).mul tendsto_cosh_taylor2_div_pow4_nhdsNE_zero)).div
    tendsto_cosh_sub_one_div_sq_nhdsNE_zero (by norm_num)
  rw [(by norm_num : ((1 / 120 : ℝ) - 1 / 3 * (1 / 24)) / (1 / 2) = -1 / 90)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  dsimp only [Pi.div_apply]; rw [weakRatio_def]
  field_simp [hz, cosh_sub_one_ne_zero_of_ne_zero hz]; ring
private theorem tendsto_weakRatio_taylor2_div_pow4_nhdsNE_zero :
    Tendsto (fun z : ℝ ↦ (weakRatio z - 1 / 3 + z ^ 2 / 90) / z ^ 4) (𝓝[≠] 0) (𝓝 (1 / 2520)) := by
  have hdiv := ((tendsto_sinh_taylor5_div_pow7_nhdsNE_zero.sub
      (tendsto_const_nhds (x := (1 / 3 : ℝ)).mul tendsto_cosh_taylor4_div_pow6_nhdsNE_zero)).add
      (tendsto_const_nhds (x := (1 / 90 : ℝ)).mul tendsto_cosh_taylor2_div_pow4_nhdsNE_zero)).div
    tendsto_cosh_sub_one_div_sq_nhdsNE_zero (by norm_num)
  rw [(by norm_num : ((1 / 5040 : ℝ) - 1 / 3 * (1 / 720) + 1 / 90 * (1 / 24)) / (1 / 2) =
    1 / 2520)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  dsimp only [Pi.div_apply]; rw [weakRatio_def]
  field_simp [hz, cosh_sub_one_ne_zero_of_ne_zero hz]; ring

/-- As $z \to 0$ ($z \ne 0$), $V(z) \to 1 / 2$. -/
theorem tendsto_weakVarianceProfile_nhdsNE_zero :
    Tendsto weakVarianceProfile (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun z : ℝ ↦ (1 - weakRatio z) ^ 2 + 2⁻¹ * (weakRatio z) ^ 2)
      (𝓝[≠] 0) (𝓝 ((1 - 1 / 3) ^ 2 + 2⁻¹ * (1 / 3 : ℝ) ^ 2)) :=
    ((tendsto_const_nhds.sub tendsto_weakRatio_nhdsNE_zero).pow 2).add
      (tendsto_const_nhds.mul (tendsto_weakRatio_nhdsNE_zero.pow 2))
  rw [(by norm_num : ((1 - 1 / 3 : ℝ) ^ 2 + 2⁻¹ * (1 / 3 : ℝ) ^ 2) = 1 / 2)] at h1; exact h1

/-! ### 3. Long-Support Convergence ($S \to \infty$) for $m = 1$ -/

private noncomputable def denL1 (x₀ lam S σ : ℝ) (E : ℤ → ℝ) : ℝ :=
  let w0 : ℤ → ℝ := fun _ ↦ 1
  (x₀ / σ) * (1 + eLambda lam (S / 2) / (lam * (S / 2))) +
    symmInner 1 E (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 0)
private theorem sum_yTilde_psi_phiL1_eq_denL1 (x₀ lam S : ℝ) (ε w : ℤ → ℝ)
    (hlam : lam ≠ 0) (hS : 0 < S) (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1) :
    ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
      (x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i) * psi w (phiL1 lam S w) i =
      denL1 x₀ lam S 1 ε := by
  rcases phiL1_satisfies_thm_weak_form lam S w hlam hS hw0 hw1 hwsym with
    ⟨hw, hphi, _, _, hsum, _, _⟩
  have hpsi_even : ∀ k ∈ Finset.Icc (1 : ℕ) 1,
      psi w (phiL1 lam S w) (-(k : ℤ)) = psi w (phiL1 lam S w) (k : ℤ) :=
    fun k hk ↦ by simp only [psi_apply, hw k hk, hphi k hk]
  have hsum' : ∑ i ∈ Finset.Icc (-1 : ℤ) 1, psi w (phiL1 lam S w) i = 1 := by
    rw [← hsum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [psi_apply, mul_comm]
  have hdeq := weak_denominator_sum_eq 1 x₀ lam (S / 2) ε (psi w (phiL1 lam S w)) hlam hpsi_even
  change ∑ i ∈ Finset.Icc (-1 : ℤ) 1, _ = x₀ * ∑ i ∈ Finset.Icc (-1 : ℤ) 1, _ +
    2 * x₀ / lam * ∑ k ∈ Finset.Icc (1 : ℕ) 1, _ + ∑ i ∈ Finset.Icc (-1 : ℤ) 1, _ at hdeq
  have hε_eq : ∑ i ∈ Finset.Icc (-1 : ℤ) 1, ε i * psi w (phiL1 lam S w) i =
      symmInner 1 ε (psiComb (psi (fun _ ↦ 1) (phiL1 lam S (fun _ ↦ 1)))
        (psi (fun _ ↦ 1) (phiDerivL1 S (fun _ ↦ 1))) 1 0) := by
    rw [symmInner_def, ← psi_phiL1_eq_unit lam S hw0 hw1 hwsym]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have heD := eLambdaDeriv_ne_zero hlam (div_ne_zero hS.ne' two_ne_zero)
  rw [hdeq, hsum', hε_eq, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Nat.cast_one,
    one_mul, psi_phiL1_one lam S hw1]; unfold denL1; dsimp only; field_simp [hlam, hS.ne', heD]
private theorem thetaWeakStar_one_eq_of_denL1_ne_zero {x₀ lam S : ℝ} {ε w : ℤ → ℝ}
    (hlam : lam ≠ 0) (hS : 0 < S) (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) (hwsym : w (-1) = w 1)
    (hden : denL1 x₀ lam S 1 ε ≠ 0) :
    thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i)
      (psi w (phiL1 lam S w)) (psi w (phiDerivL1 S w)) = thetaWeakStarL1 x₀ lam S 1 ε := by
  have hden' : ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
      (x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + 1 * ε i) * psi w (phiL1 lam S w) i ≠ 0 := by
    simp only [one_mul]; rw [sum_yTilde_psi_phiL1_eq_denL1 x₀ lam S ε w hlam hS hw0 hw1 hwsym]
    exact hden
  simpa only [one_mul] using
    thetaWeakStar_one_eq_thetaWeakStarL1 x₀ lam S 1 ε w hlam hS one_ne_zero hw0 hw1 hwsym hden'
private theorem symmInner_psiComb_one_zero_eq (lam S : ℝ) (E : ℤ → ℝ)
    (hlam : lam ≠ 0) (hS : S ≠ 0) :
    let w0 : ℤ → ℝ := fun _ ↦ 1
    symmInner 1 E (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 0) =
      E 0 + ((E 1 + E (-1)) / 2 - E 0) * weakRatio (lam * (S / 2)) := by
  intro w0; rw [symmInner_one]
  simp only [psiComb_one_zero, psi_phiL1_neg_one lam S (w := w0) one_ne_zero rfl,
    psi_phiL1_zero lam S (w := w0) one_ne_zero, psi_phiL1_one lam S (w := w0) one_ne_zero,
    eLambda_div_S_eLambdaDeriv_eq_weakRatio lam S hlam hS]; ring
private theorem symmInner_psiComb_one_inv_eq (lam S : ℝ) (E : ℤ → ℝ)
    (hlam : lam ≠ 0) (hS : S ≠ 0) :
    let w0 : ℤ → ℝ := fun _ ↦ 1
    lam * symmInner 1 E (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 lam⁻¹) =
      lam * (E 0 + ((E 1 + E (-1)) / 2 - E 0) * weakRatio (lam * (S / 2))) -
        (E 1 - E (-1)) * S⁻¹ := by
  intro w0; rw [symmInner_one]
  simp only [psiComb_apply, one_mul, psi_phiL1_neg_one lam S (w := w0) one_ne_zero rfl,
    psi_phiL1_zero lam S (w := w0) one_ne_zero, psi_phiL1_one lam S (w := w0) one_ne_zero,
    psi_phiDerivL1_neg_one S (w := w0) one_ne_zero rfl, psi_phiDerivL1_zero S w0,
    psi_phiDerivL1_one S (w := w0) one_ne_zero,
    eLambda_div_S_eLambdaDeriv_eq_weakRatio lam S hlam hS]
  field_simp [hlam]; ring
private theorem tendsto_sinh_div_id_atTop : Tendsto (fun u : ℝ ↦ Real.sinh u / u) atTop atTop := by
  have hexp := Real.tendsto_exp_div_pow_atTop 1; simp only [pow_one] at hexp
  have hlin : Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.exp u / u) + (-1 / 2)) atTop atTop :=
    (hexp.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hdiv_le : Real.exp (-u) / (2 * u) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
  have hident : Real.sinh u / u = (1 / 2 : ℝ) * (Real.exp u / u) - Real.exp (-u) / (2 * u) := by
    rw [Real.sinh_eq]; field_simp [(by linarith : u ≠ 0)]
  linarith

/-- For any $\lambda \ne 0$, $\lim_{h \to \infty} \frac{e_\lambda(h)}{\lambda h} = \infty$. -/
theorem tendsto_eLambda_div_mul_atTop {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto (fun h : ℝ ↦ eLambda lam h / (lam * h)) atTop atTop := by
  have hcomp : Tendsto (fun h : ℝ ↦ Real.sinh (|lam| * h) / (|lam| * h) + (-1)) atTop atTop :=
    (tendsto_sinh_div_id_atTop.comp (tendsto_id.const_mul_atTop (abs_pos.mpr hlam))).atTop_add
      tendsto_const_nhds
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  rw [eLambda_def]; have hne : lam * h ≠ 0 := mul_ne_zero hlam hh.ne'
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · rw [abs_of_neg hneg, show -lam * h = -(lam * h) by ring, Real.sinh_neg]; field_simp [hne]; ring
  · rw [abs_of_pos hpos]; field_simp [hne]; ring
private theorem tendsto_weakRatio_mul_half_atTop {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto (fun S : ℝ ↦ weakRatio (lam * (S / 2))) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun S : ℝ ↦ S / 2) atTop atTop := tendsto_id.atTop_div_const zero_lt_two
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · exact tendsto_weakRatio_atBot.comp (tendsto_const_nhds.neg_mul_atTop hneg hhalf)
  · exact tendsto_weakRatio_atTop.comp (hhalf.const_mul_atTop hpos)

/-- As $S \to \infty$, the weighted test value $\psi_1(S) = w_1 \phi_1(S)$ converges to $0$. -/
theorem tendsto_psi_phiL1_one_atTop {lam : ℝ} (hlam : lam ≠ 0) {w : ℤ → ℝ} (hw1 : w 1 ≠ 0) :
    Tendsto (fun S : ℝ ↦ psi w (phiL1 lam S w) 1) atTop (𝓝 0) := by
  have h := tendsto_const_nhds (x := (2 : ℝ)⁻¹).mul (tendsto_weakRatio_mul_half_atTop hlam)
  rw [mul_zero] at h; refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  rw [psi_phiL1_one lam S hw1, eLambda_div_S_eLambdaDeriv_eq_weakRatio lam S hlam hS.ne']

/-- As $S \to \infty$, the weighted test value $\psi_0(S) = w_0 \phi_0(S)$ converges to $1$. -/
theorem tendsto_psi_phiL1_zero_atTop {lam : ℝ} (hlam : lam ≠ 0) {w : ℤ → ℝ} (hw0 : w 0 ≠ 0) :
    Tendsto (fun S : ℝ ↦ psi w (phiL1 lam S w) 0) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_weakRatio_mul_half_atTop hlam)
  rw [sub_zero] at h; refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  rw [psi_phiL1_zero lam S hw0, eLambda_div_S_eLambdaDeriv_eq_weakRatio lam S hlam hS.ne']; ring

/-- As $S \to \infty$, the weighted test derivative $\psi'_1(S) = w_1 \phi'_1(S) = -S^{-1}$
converges to $0$. -/
theorem tendsto_psi_phiDerivL1_one_atTop {w : ℤ → ℝ} (hw1 : w 1 ≠ 0) :
    Tendsto (fun S : ℝ ↦ psi w (phiDerivL1 S w) 1) atTop (𝓝 0) := by
  have h : Tendsto (fun S : ℝ ↦ -S⁻¹) atTop (𝓝 (-0)) := tendsto_inv_atTop_zero.neg
  simpa only [psi_phiDerivL1_one _ hw1, neg_zero] using h

private theorem tendsto_denL1_noise_atTop {lam : ℝ} (hlam : lam ≠ 0) (E : ℤ → ℝ) :
    let w0 : ℤ → ℝ := fun _ ↦ 1
    Tendsto (fun S : ℝ ↦ symmInner 1 E
      (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 0)) atTop (𝓝 (E 0)) := by
  have h := tendsto_const_nhds (x := E 0).add
    (tendsto_const_nhds (x := (E 1 + E (-1)) / 2 - E 0).mul (tendsto_weakRatio_mul_half_atTop hlam))
  rw [mul_zero, add_zero] at h; refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  exact (symmInner_psiComb_one_zero_eq lam S E hlam hS.ne').symm
private theorem tendsto_abs_denL1_atTop {x₀ lam σ : ℝ} (hx₀ : x₀ ≠ 0) (hlam : lam ≠ 0)
    (hσ : σ ≠ 0) (E : ℤ → ℝ) :
    Tendsto (fun S : ℝ ↦ denL1 x₀ lam S σ E) atTop atTop ∨
      Tendsto (fun S : ℝ ↦ -denL1 x₀ lam S σ E) atTop atTop := by
  have he_atTop : Tendsto (fun S : ℝ ↦ 1 + eLambda lam (S / 2) / (lam * (S / 2))) atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_eLambda_div_mul_atTop hlam).comp (tendsto_id.atTop_div_const zero_lt_two))
  have hnoise := tendsto_denL1_noise_atTop hlam E
  rcases lt_or_gt_of_ne (div_ne_zero hx₀ hσ) with hneg | hpos
  · exact Or.inr (((he_atTop.const_mul_atTop (neg_pos.mpr hneg)).atTop_add hnoise.neg).congr
      fun S ↦ by unfold denL1; dsimp only; ring)
  · exact Or.inl ((he_atTop.const_mul_atTop hpos).atTop_add hnoise)

/-- Deterministic long-support consistency for the reduced $m = 1$ formula `thetaWeakStarL1`:
for every noise vector $E : \mathbb{Z} \to \mathbb{R}$ and any $x_0 \ne 0$, $\lambda \ne 0$,
$\sigma \ne 0$, $\lim_{S \to \infty} \theta^*_{\mathrm{weak}}(S) = \lambda$. -/
theorem thetaWeakStarL1_tendsto_atTop {x₀ lam σ : ℝ} (hx₀ : x₀ ≠ 0) (hlam : lam ≠ 0) (hσ : σ ≠ 0)
    (E : ℤ → ℝ) : Tendsto (fun S : ℝ ↦ thetaWeakStarL1 x₀ lam S σ E) atTop (𝓝 lam) := by
  let w0 : ℤ → ℝ := fun _ ↦ 1
  have hnum_lim : Tendsto (fun S : ℝ ↦
        lam * symmInner 1 E (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 lam⁻¹))
        atTop (𝓝 (lam * E 0)) := by
    have h := (tendsto_const_nhds (x := lam).mul (tendsto_const_nhds (x := E 0).add
      (tendsto_const_nhds (x := (E 1 + E (-1)) / 2 - E 0).mul
        (tendsto_weakRatio_mul_half_atTop hlam)))).sub
      (tendsto_const_nhds (x := E 1 - E (-1)).mul tendsto_inv_atTop_zero)
    rw [mul_zero, add_zero, mul_zero, sub_zero] at h; refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    exact (symmInner_psiComb_one_inv_eq lam S E hlam hS.ne').symm
  have hratio_zero : Tendsto (fun S : ℝ ↦
        lam * symmInner 1 E (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 lam⁻¹) /
          denL1 x₀ lam S σ E) atTop (𝓝 0) := by
    rcases tendsto_abs_denL1_atTop hx₀ hlam hσ E with htop | hbot
    · exact hnum_lim.div_atTop htop
    · exact (hnum_lim.neg.div_atTop hbot).congr fun S ↦ neg_div_neg_eq _ _
  have hfinal := tendsto_const_nhds (x := lam).sub hratio_zero
  rw [sub_zero] at hfinal; exact hfinal

/-- Deterministic long-support consistency directly for the actual $m = 1$ weak-form minimizer
`thetaWeakStar 1` with any $S$-dependent symmetric non-vanishing quadrature weights $w(S)$. -/
theorem thetaWeakStar_one_tendsto_atTop {x₀ lam : ℝ} (hx₀ : x₀ ≠ 0) (hlam : lam ≠ 0)
    {w : ℝ → ℤ → ℝ} (hw0 : ∀ S > 0, w S 0 ≠ 0) (hw1 : ∀ S > 0, w S 1 ≠ 0)
    (hwsym : ∀ S > 0, w S (-1) = w S 1) (ε : ℤ → ℝ) :
    Tendsto (fun S : ℝ ↦
      thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i)
        (psi (w S) (phiL1 lam S (w S))) (psi (w S) (phiDerivL1 S (w S)))) atTop (𝓝 lam) := by
  have hden_ev : ∀ᶠ S in atTop, denL1 x₀ lam S 1 ε ≠ 0 := by
    rcases tendsto_abs_denL1_atTop hx₀ hlam one_ne_zero ε with htop | hbot
    · filter_upwards [htop.eventually_gt_atTop 0] with S hS; exact hS.ne'
    · filter_upwards [hbot.eventually_gt_atTop 0] with S hS; linarith
  refine (thetaWeakStarL1_tendsto_atTop hx₀ hlam one_ne_zero ε).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hden_ev] with S hS hden
  exact (thetaWeakStar_one_eq_of_denL1_ne_zero hlam hS (hw0 S hS) (hw1 S hS)
    (hwsym S hS) hden).symm

/-- Almost sure long-support consistency directly for the $m = 1$ weak-form minimizer
`thetaWeakStar 1`: $\lim_{S \to \infty} \theta^*_{\mathrm{weak}}(S) = \lambda$ almost surely
for any $S$-dependent symmetric non-vanishing quadrature weights $w(S)$. -/
theorem prop_weak_form_L1_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {x₀ lam : ℝ} (hx₀ : x₀ ≠ 0) (hlam : lam ≠ 0)
    {w : ℝ → ℤ → ℝ} (hw0 : ∀ S > 0, w S 0 ≠ 0) (hw1 : ∀ S > 0, w S 1 ≠ 0)
    (hwsym : ∀ S > 0, w S (-1) = w S 1) (ε : ℤ → Ω → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun S : ℝ ↦
      thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i ω)
        (psi (w S) (phiL1 lam S (w S))) (psi (w S) (phiDerivL1 S (w S)))) atTop (𝓝 lam) :=
  ae_of_all μ fun ω ↦ thetaWeakStar_one_tendsto_atTop hx₀ hlam hw0 hw1 hwsym (fun i ↦ ε i ω)

/-! ### 4. Short-Support Divergence ($S \to 0^+$) under Gaussian Noise and Joint Non-Vacuity -/

private theorem aemeasurable_of_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hmap : Measure.map X μ = gaussianReal m v) : AEMeasurable X μ := by
  by_contra hnot
  have hdirac := Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero μ)
  rw [hmap] at hdirac
  have h0 : (gaussianReal m v) {Classical.ofNonempty} = 0 :=
    @measure_singleton _ _ _ (nullSingletonClass_gaussianReal hv) Classical.ofNonempty
  rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
    Pi.one_apply] at h0
  exact one_ne_zero h0

/-- Two independent real Gaussian random variables with non-zero variance $v \ne 0$ are almost
surely distinct. -/
theorem ae_ne_of_indep_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : Measure.map X μ = gaussianReal 0 v) (hY : Measure.map Y μ = gaussianReal 0 v)
    (hindep : IndepFun X Y μ) : ∀ᵐ ω ∂μ, X ω ≠ Y ω := by
  have hX_aem := aemeasurable_of_map_eq_gaussianReal hv hX
  have hY_aem := aemeasurable_of_map_eq_gaussianReal hv hY
  have hmap_sub : Measure.map (X + -Y) μ = gaussianReal (0 + -0) (v + v) :=
    gaussianReal_add_gaussianReal_of_indepFun (hindep.comp measurable_id measurable_neg)
      ⟨hX_aem, hX⟩ (gaussianReal_neg ⟨hY_aem, hY⟩)
  have hnull : μ ((X + -Y) ⁻¹' {(0 : ℝ)}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable (hX_aem.add hY_aem.neg) (measurableSet_singleton 0),
      hmap_sub]
    exact @measure_singleton _ _ _ (nullSingletonClass_gaussianReal (by simp [hv])) 0
  rw [ae_iff]
  refine measure_mono_null (fun ω (hEq : ¬X ω ≠ Y ω) ↦ ?_) hnull
  push Not at hEq; simp [Pi.add_apply, Pi.neg_apply, hEq]

/-- If $\varepsilon_1$ and $\varepsilon_{-1}$ are independent $\mathcal{N}(0, v)$ random variables
with $v \ne 0$ and $E_i = \sigma^{-1} \varepsilon_i$ with $\sigma \ne 0$, then
$E_1 - E_{-1} \ne 0$ almost surely. -/
theorem ae_std_noise_diff_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ} {v : ℝ≥0} {σ : ℝ}
    (hv : v ≠ 0) (hσ : σ ≠ 0) (hε1 : Measure.map (ε 1) μ = gaussianReal 0 v)
    (hε_neg1 : Measure.map (ε (-1)) μ = gaussianReal 0 v)
    (hindep : IndepFun (ε 1) (ε (-1)) μ) : ∀ᵐ ω ∂μ, σ⁻¹ * ε 1 ω - σ⁻¹ * ε (-1) ω ≠ 0 := by
  filter_upwards [ae_ne_of_indep_gaussianReal hv hε1 hε_neg1 hindep] with ω hne
  rw [← mul_sub]; exact mul_ne_zero (inv_ne_zero hσ) (sub_ne_zero.mpr hne)

private theorem denL1_eq_in_terms_of_z (x₀ lam S σ : ℝ) (E : ℤ → ℝ)
    (hlam : lam ≠ 0) (hS : S ≠ 0) : denL1 x₀ lam S σ E =
      (x₀ / σ) * (Real.sinh (lam * (S / 2)) / (lam * (S / 2))) + E 0 +
        ((E 1 + E (-1)) / 2 - E 0) * weakRatio (lam * (S / 2)) := by
  have hz : lam * (S / 2) ≠ 0 := mul_ne_zero hlam (div_ne_zero hS two_ne_zero)
  unfold denL1; dsimp only; rw [symmInner_psiComb_one_zero_eq lam S E hlam hS, eLambda_def]
  field_simp [hz]; ring
private theorem tendsto_mul_half_nhdsNE_zero {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto (fun S : ℝ ↦ lam * (S / 2)) (𝓝[>] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by have h : Continuous (fun S : ℝ ↦ lam * (S / 2)) := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with S (hS : 0 < S)
        exact mul_ne_zero hlam (div_ne_zero hS.ne' two_ne_zero))
private theorem tendsto_denL1_nhdsGT_zero (x₀ lam σ : ℝ) (E : ℤ → ℝ) (hlam : lam ≠ 0) :
    Tendsto (fun S : ℝ ↦ denL1 x₀ lam S σ E) (𝓝[>] 0)
      (𝓝 ((x₀ / σ) + (2 / 3) * E 0 + (1 / 6) * (E 1 + E (-1)))) := by
  have hz := tendsto_mul_half_nhdsNE_zero hlam
  have hcomb := ((tendsto_const_nhds (x := x₀ / σ).mul
      (tendsto_sinh_div_id_nhdsNE_zero.comp hz)).add (tendsto_const_nhds (x := E 0))).add
    (tendsto_const_nhds (x := (E 1 + E (-1)) / 2 - E 0).mul
      (tendsto_weakRatio_nhdsNE_zero.comp hz))
  rw [(by ring : (x₀ / σ) * 1 + E 0 + ((E 1 + E (-1)) / 2 - E 0) * (1 / 3) =
    (x₀ / σ) + (2 / 3) * E 0 + (1 / 6) * (E 1 + E (-1)))] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with S (hS : 0 < S)
  exact (denL1_eq_in_terms_of_z x₀ lam S σ E hlam hS.ne').symm
private theorem eventually_denL1_ne_zero_nhdsGT_zero {x₀ lam σ : ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : lam ≠ 0) (hσ : σ ≠ 0) (E : ℤ → ℝ) :
    ∀ᶠ S in 𝓝[>] (0 : ℝ), denL1 x₀ lam S σ E ≠ 0 := by
  let A : ℝ := x₀ / σ; let B : ℝ := E 0; let C : ℝ := (E 1 + E (-1)) / 2 - E 0
  have hA : A ≠ 0 := div_ne_zero hx₀ hσ; have hz_tendsto := tendsto_mul_half_nhdsNE_zero hlam
  by_cases hL0 : A + (2 / 3) * E 0 + (1 / 6) * (E 1 + E (-1)) ≠ 0
  · exact (tendsto_denL1_nhdsGT_zero x₀ lam σ E hlam).eventually_ne hL0
  · push Not at hL0; have hABC : A + B + C / 3 = 0 := by dsimp only [A, B, C]; linarith
    by_cases hL2 : A / 6 - C / 90 ≠ 0
    · have hlim2 : Tendsto (fun z : ℝ ↦
            A * ((Real.sinh z - z) / z ^ 3) + C * ((weakRatio z - 1 / 3) / z ^ 2))
            (𝓝[≠] 0) (𝓝 (A / 6 - C / 90)) := by
        convert (tendsto_const_nhds (x := A).mul tendsto_sinh_sub_div_cube_nhdsNE_zero).add
          (tendsto_const_nhds (x := C).mul tendsto_weakRatio_sub_div_sq_nhdsNE_zero) using 2; ring
      filter_upwards [self_mem_nhdsWithin, (hlim2.comp hz_tendsto).eventually_ne hL2]
        with S (hS : 0 < S) hne2
      rw [denL1_eq_in_terms_of_z x₀ lam S σ E hlam hS.ne']
      intro hzero; apply hne2; dsimp only [Function.comp_apply]
      set z := lam * (S / 2); have hz : z ≠ 0 := mul_ne_zero hlam (div_ne_zero hS.ne' two_ne_zero)
      have hrel : A * ((Real.sinh z - z) / z ^ 3) + C * ((weakRatio z - 1 / 3) / z ^ 2) =
          ((A * (Real.sinh z / z) + B + C * weakRatio z) - (A + B + C / 3)) / z ^ 2 := by
        field_simp [hz]; ring
      rw [hrel, hzero, hABC, sub_zero, zero_div]
    · push Not at hL2; have hC : C = 15 * A := by linarith
      have hlim4 : Tendsto (fun z : ℝ ↦ A * ((Real.sinh z - z - z ^ 3 / 6) / z ^ 5) +
              C * ((weakRatio z - 1 / 3 + z ^ 2 / 90) / z ^ 4)) (𝓝[≠] 0) (𝓝 (A / 70)) := by
        convert (tendsto_const_nhds (x := A).mul tendsto_sinh_taylor3_div_pow5_nhdsNE_zero).add
          (tendsto_const_nhds (x := C).mul tendsto_weakRatio_taylor2_div_pow4_nhdsNE_zero)
          using 2; rw [hC]; ring
      filter_upwards [self_mem_nhdsWithin,
        (hlim4.comp hz_tendsto).eventually_ne (div_ne_zero hA (by norm_num))]
        with S (hS : 0 < S) hne4
      rw [denL1_eq_in_terms_of_z x₀ lam S σ E hlam hS.ne']
      intro hzero; apply hne4; dsimp only [Function.comp_apply]
      set z := lam * (S / 2); have hz : z ≠ 0 := mul_ne_zero hlam (div_ne_zero hS.ne' two_ne_zero)
      have hrel : A * ((Real.sinh z - z - z ^ 3 / 6) / z ^ 5) +
            C * ((weakRatio z - 1 / 3 + z ^ 2 / 90) / z ^ 4) =
          ((A * (Real.sinh z / z) + B + C * weakRatio z) - (A + B + C / 3) -
            (A / 6 - C / 90) * z ^ 2) / z ^ 4 := by field_simp [hz]; ring
      rw [hrel, hzero, hABC, hL2, sub_zero, zero_mul, sub_zero, zero_div]
private theorem tendsto_abs_numL1_nhdsGT_zero_atTop {lam : ℝ} (hlam : lam ≠ 0)
    (E : ℤ → ℝ) (hE : E 1 - E (-1) ≠ 0) :
    let w0 : ℤ → ℝ := fun _ ↦ 1
    Tendsto (fun S : ℝ ↦
      |lam * symmInner 1 E (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 lam⁻¹)|)
      (𝓝[>] 0) atTop := by
  intro w0
  have hweak := tendsto_weakRatio_nhdsNE_zero.comp (tendsto_mul_half_nhdsNE_zero hlam)
  let L0 : ℝ := lam * (E 0 + ((E 1 + E (-1)) / 2 - E 0) * (1 / 3))
  have hbdd_ev : ∀ᶠ S in 𝓝[>] (0 : ℝ),
        |lam * (E 0 + ((E 1 + E (-1)) / 2 - E 0) * weakRatio (lam * (S / 2)))| < |L0| + 1 :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hweak))).abs.eventually
      (eventually_lt_nhds (lt_add_one |L0|))
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    ((tendsto_inv_nhdsGT_zero.const_mul_atTop (abs_pos.mpr hE)).atTop_add
      (tendsto_const_nhds (x := -(|L0| + 1))))
  filter_upwards [self_mem_nhdsWithin, hbdd_ev] with S (hS : 0 < S) hlt
  rw [symmInner_psiComb_one_inv_eq lam S E hlam hS.ne']
  set a := lam * (E 0 + ((E 1 + E (-1)) / 2 - E 0) * weakRatio (lam * (S / 2)))
  have habs_diff : |(E 1 - E (-1)) * S⁻¹| - |a| ≤ |a - (E 1 - E (-1)) * S⁻¹| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  have habs_mul : |(E 1 - E (-1)) * S⁻¹| = |E 1 - E (-1)| * S⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hS)]
  linarith

/-- Deterministic short-support divergence for the reduced $m = 1$ formula `thetaWeakStarL1`:
for every noise vector $E : \mathbb{Z} \to \mathbb{R}$ with $E_1 - E_{-1} \ne 0$ and any
$x_0 \ne 0$, $\lambda \ne 0$, $\sigma \ne 0$,
$\lim_{S \to 0^+} |\theta^*_{\mathrm{weak}}(S) - \lambda| = \infty$. -/
theorem tendsto_abs_thetaWeakStarL1_sub_lam_nhdsGT_zero_atTop
    {x₀ lam σ : ℝ} (hx₀ : x₀ ≠ 0) (hlam : lam ≠ 0) (hσ : σ ≠ 0)
    (E : ℤ → ℝ) (hE : E 1 - E (-1) ≠ 0) :
    Tendsto (fun S : ℝ ↦ |thetaWeakStarL1 x₀ lam S σ E - lam|) (𝓝[>] 0) atTop := by
  let w0 : ℤ → ℝ := fun _ ↦ 1
  let Lden : ℝ := (x₀ / σ) + (2 / 3) * E 0 + (1 / 6) * (E 1 + E (-1))
  have hden_ub : ∀ᶠ S in 𝓝[>] (0 : ℝ), |denL1 x₀ lam S σ E| < |Lden| + 1 :=
    (tendsto_denL1_nhdsGT_zero x₀ lam σ E hlam).abs.eventually (eventually_lt_nhds (lt_add_one _))
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    ((tendsto_abs_numL1_nhdsGT_zero_atTop hlam E hE).const_mul_atTop
      (inv_pos.mpr (by positivity : (0 : ℝ) < |Lden| + 1)))
  filter_upwards [hden_ub, eventually_denL1_ne_zero_nhdsGT_zero hx₀ hlam hσ E] with S hub hne
  have hsub : |thetaWeakStarL1 x₀ lam S σ E - lam| =
        |lam * symmInner 1 E
          (psiComb (psi w0 (phiL1 lam S w0)) (psi w0 (phiDerivL1 S w0)) 1 lam⁻¹)| /
          |denL1 x₀ lam S σ E| := by
    rw [thetaWeakStarL1_def]; unfold denL1; dsimp only; rw [sub_sub_cancel_left, abs_neg, abs_div]
  rw [hsub, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hne) hub.le

/-- Deterministic short-support divergence directly for the actual $m = 1$ weak-form minimizer
`thetaWeakStar 1` whenever $\varepsilon_1 - \varepsilon_{-1} \ne 0$, for any $S$-dependent
symmetric non-vanishing quadrature weights $w(S)$. -/
theorem tendsto_abs_thetaWeakStar_one_sub_lam_nhdsGT_zero_atTop
    {x₀ lam : ℝ} (hx₀ : x₀ ≠ 0) (hlam : lam ≠ 0)
    {w : ℝ → ℤ → ℝ} (hw0 : ∀ S > 0, w S 0 ≠ 0) (hw1 : ∀ S > 0, w S 1 ≠ 0)
    (hwsym : ∀ S > 0, w S (-1) = w S 1) (ε : ℤ → ℝ) (hε : ε 1 - ε (-1) ≠ 0) :
    Tendsto (fun S : ℝ ↦
      |thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i)
        (psi (w S) (phiL1 lam S (w S))) (psi (w S) (phiDerivL1 S (w S))) - lam|)
      (𝓝[>] 0) atTop := by
  refine (tendsto_abs_thetaWeakStarL1_sub_lam_nhdsGT_zero_atTop
    hx₀ hlam one_ne_zero ε hε).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_denL1_ne_zero_nhdsGT_zero hx₀ hlam one_ne_zero ε] with S (hS : 0 < S) hden
  rw [thetaWeakStar_one_eq_of_denL1_ne_zero hlam hS (hw0 S hS) (hw1 S hS) (hwsym S hS) hden]

/-- Almost sure short-support divergence directly for the $m = 1$ weak-form minimizer
`thetaWeakStar 1` under independent Gaussian observation noise
$\varepsilon_{\pm 1} \sim \mathcal{N}(0, v)$ with $v \ne 0$:
$$\lim_{S \to 0^+} |\theta^*_{\mathrm{weak}}(S) - \lambda| = \infty \quad \text{almost surely}.$$ -/
theorem prop_weak_form_L1_diverge_ae_atZero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x₀ lam : ℝ} {v : ℝ≥0}
    {w : ℝ → ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : lam ≠ 0) (hv : v ≠ 0)
    (hw0 : ∀ S > 0, w S 0 ≠ 0) (hw1 : ∀ S > 0, w S 1 ≠ 0) (hwsym : ∀ S > 0, w S (-1) = w S 1)
    (hε1 : Measure.map (ε 1) μ = gaussianReal 0 v)
    (hε_neg1 : Measure.map (ε (-1)) μ = gaussianReal 0 v)
    (hindep : IndepFun (ε 1) (ε (-1)) μ) : ∀ᵐ ω ∂μ,
      Tendsto (fun S : ℝ ↦
        |thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i ω)
          (psi (w S) (phiL1 lam S (w S))) (psi (w S) (phiDerivL1 S (w S))) - lam|)
        (𝓝[>] 0) atTop := by
  filter_upwards [ae_ne_of_indep_gaussianReal hv hε1 hε_neg1 hindep] with ω hne
  exact tendsto_abs_thetaWeakStar_one_sub_lam_nhdsGT_zero_atTop hx₀ hlam hw0 hw1 hwsym
    (fun i ↦ ε i ω) (sub_ne_zero.mpr hne)

private theorem nullMeasurableSet_abs_thetaWeakStar_one_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (x₀ lam S M : ℝ) (w : ℤ → ℝ) {ε : ℤ → Ω → ℝ}
    (hε_neg1 : AEMeasurable (ε (-1)) μ) (hε0 : AEMeasurable (ε 0) μ) (hε1 : AEMeasurable (ε 1) μ) :
    NullMeasurableSet {ω |
      |thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i ω)
        (psi w (phiL1 lam S w)) (psi w (phiDerivL1 S w)) - lam| ≤ M} μ := by
  have hsum : ∀ c : ℤ → ℝ, AEMeasurable (fun ω ↦ ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
      (x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i ω) * c i) μ := fun c ↦ by
    rw [show (fun ω ↦ ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
        (x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i ω) * c i) = _ from
      funext fun ω ↦ sum_Icc_neg_one_one _]
    exact (((aemeasurable_const.add hε_neg1).mul_const _).add
      ((aemeasurable_const.add hε0).mul_const _)).add ((aemeasurable_const.add hε1).mul_const _)
  have hf : AEMeasurable (fun ω ↦
      |thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i ω)
        (psi w (phiL1 lam S w)) (psi w (phiDerivL1 S w)) - lam|) μ := by
    simp_rw [thetaWeakStar_def]; exact (((hsum _).neg.div (hsum _)).sub_const lam).norm
  exact hf.nullMeasurable measurableSet_Iic

/-- Convergence in probability to $\infty$ as $S \to 0^+$ directly for the $m = 1$ weak-form
minimizer `thetaWeakStar 1` under Gaussian observation noise: for every bound $M \in \mathbb{R}$,
$$\lim_{S \to 0^+} \mathbb{P}\left(|\theta^*_{\mathrm{weak}}(S) - \lambda| \le M\right) = 0.$$ -/
theorem prop_weak_form_L1_diverge_in_prob_atZero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x₀ lam : ℝ} {v : ℝ≥0}
    {w : ℝ → ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    (hx₀ : x₀ ≠ 0) (hlam : lam ≠ 0) (hv : v ≠ 0)
    (hw0 : ∀ S > 0, w S 0 ≠ 0) (hw1 : ∀ S > 0, w S 1 ≠ 0) (hwsym : ∀ S > 0, w S (-1) = w S 1)
    (hε1 : Measure.map (ε 1) μ = gaussianReal 0 v)
    (hε_neg1 : Measure.map (ε (-1)) μ = gaussianReal 0 v)
    (hindep : IndepFun (ε 1) (ε (-1)) μ) (hε0 : AEMeasurable (ε 0) μ) (M : ℝ) :
    Tendsto (fun S : ℝ ↦ μ {ω |
      |thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i ω)
        (psi (w S) (phiL1 lam S (w S))) (psi (w S) (phiDerivL1 S (w S))) - lam| ≤ M})
      (𝓝[>] 0) (𝓝 0) := by
  let As : ℝ → Set Ω := fun S ↦ {ω |
    |thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i ω)
      (psi (w S) (phiL1 lam S (w S))) (psi (w S) (phiDerivL1 S (w S))) - lam| ≤ M}
  have hAs_mble : ∀ S : ℝ, NullMeasurableSet (As S) μ := fun S ↦
    nullMeasurableSet_abs_thetaWeakStar_one_sub_le x₀ lam S M (w S)
      (aemeasurable_of_map_eq_gaussianReal hv hε_neg1) hε0
      (aemeasurable_of_map_eq_gaussianReal hv hε1)
  have hdom : Tendsto (fun S : ℝ ↦ ∫⁻ ω, (As S).indicator (1 : Ω → ℝ≥0∞) ω ∂μ)
        (𝓝[>] 0) (𝓝 (∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ : Ω ↦ (1 : ℝ≥0∞))
      (Eventually.of_forall fun S ↦ aemeasurable_const.indicator₀ (hAs_mble S))
      (Eventually.of_forall fun S ↦ Eventually.of_forall fun ω ↦ Set.indicator_le_self' (by simp) ω)
      (by simp [lintegral_const]) ?_
    filter_upwards [prop_weak_form_L1_diverge_ae_atZero hx₀ hlam hv hw0 hw1 hwsym
      hε1 hε_neg1 hindep] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (eventually_gt_atTop M)] with S hgt
    exact (Set.indicator_of_notMem (not_le.mpr hgt) _).symm
  rw [show ∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂μ = 0 by simp] at hdom
  exact hdom.congr fun S ↦ lintegral_indicator_one₀ (hAs_mble S)

/-- Joint non-vacuity witness on $(\mathbb{R}^3, \mathcal{N}(0, 1)^{\otimes 3})$ with
$S$-dependent trapezoidal quadrature weights $w_0(S) = S/2$, $w_{\pm 1}(S) = S/4$ (satisfying
$w_i(S) > 0$, $w_{-1}(S) = w_1(S)$, and $\sum_{i=-1}^1 w_i(S) = S$ for every $S > 0$),
verifying all hypotheses and conclusions of Theorem 4.3 simultaneously. -/
theorem prop_weak_form_L1_nonvacuity {x₀ lam : ℝ} (hx₀ : x₀ ≠ 0) (hlam : lam ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (w : ℝ → ℤ → ℝ) (ε : ℤ → Ω → ℝ),
      (∀ S > 0, (∀ i ∈ Finset.Icc (-1 : ℤ) 1, 0 < w S i) ∧
        w S (-1) = w S 1 ∧ ∑ i ∈ Finset.Icc (-1 : ℤ) 1, w S i = S) ∧
      (∀ i ∈ Finset.Icc (-1 : ℤ) 1, Measure.map (ε i) μ = gaussianReal 0 1) ∧
      (∀ i ∈ Finset.Icc (-1 : ℤ) 1, MemLp (ε i) 2 μ) ∧
      (∀ i ∈ Finset.Icc (-1 : ℤ) 1, variance (ε i) μ = 1) ∧
      Set.Pairwise (↑(Finset.Icc (-1 : ℤ) 1)) (fun i j ↦ IndepFun (ε i) (ε j) μ) ∧
      AEMeasurable (ε 0) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun S : ℝ ↦
        thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i ω)
          (psi (w S) (phiL1 lam S (w S))) (psi (w S) (phiDerivL1 S (w S)))) atTop (𝓝 lam)) ∧
      (∀ M : ℝ, Tendsto (fun S : ℝ ↦ μ {ω |
        |thetaWeakStar 1 (fun i ↦ x₀ * Real.exp (lam * (i : ℝ) * (S / 2)) + ε i ω)
          (psi (w S) (phiL1 lam S (w S))) (psi (w S) (phiDerivL1 S (w S))) - lam| ≤ M})
        (𝓝[>] 0) (𝓝 0)) := by
  let μ : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)
  let w : ℝ → ℤ → ℝ := fun S i ↦ if i = 0 then S / 2 else S / 4
  let idx : ℤ → Fin 3 := fun i ↦ if i = -1 then 0 else if i = 0 then 1 else 2
  let ε : ℤ → (Fin 3 → ℝ) → ℝ := fun i ω ↦ ω (idx i)
  have hw_props : ∀ S > 0, (∀ i ∈ Finset.Icc (-1 : ℤ) 1, 0 < w S i) ∧
      w S (-1) = w S 1 ∧ ∑ i ∈ Finset.Icc (-1 : ℤ) 1, w S i = S := fun S hS ↦ by
    refine ⟨fun i hi ↦ ?_, by simp [w], ?_⟩
    · simp only [Finset.mem_Icc] at hi
      rcases (by omega : i = -1 ∨ i = 0 ∨ i = 1) with rfl | rfl | rfl <;>
        · dsimp only [w]; split_ifs <;> linarith
    · rw [sum_Icc_neg_one_one]; simp [w]; ring
  have hw0 : ∀ S > 0, w S 0 ≠ 0 := fun S hS ↦ ((hw_props S hS).1 0 (by simp)).ne'
  have hw1 : ∀ S > 0, w S 1 ≠ 0 := fun S hS ↦ ((hw_props S hS).1 1 (by simp)).ne'
  have hwsym : ∀ S > 0, w S (-1) = w S 1 := fun S hS ↦ (hw_props S hS).2.1
  have hmp : ∀ k : Fin 3, MeasurePreserving (fun ω : Fin 3 → ℝ ↦ ω k) μ (gaussianReal 0 1) :=
    fun k ↦ measurePreserving_eval (fun _ : Fin 3 ↦ gaussianReal 0 1) k
  have hindep_coord : iIndepFun (fun k (ω : Fin 3 → ℝ) ↦ ω k) μ :=
    iIndepFun_pi (X := fun (_ : Fin 3) ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  have hmap : ∀ i ∈ Finset.Icc (-1 : ℤ) 1, Measure.map (ε i) μ = gaussianReal 0 1 :=
    fun i _ ↦ (hmp (idx i)).map_eq
  have hmem : ∀ i ∈ Finset.Icc (-1 : ℤ) 1, MemLp (ε i) 2 μ :=
    fun i _ ↦ (memLp_id_gaussianReal 2).comp_measurePreserving (hmp (idx i))
  have hvar : ∀ i ∈ Finset.Icc (-1 : ℤ) 1, variance (ε i) μ = 1 := fun i hi ↦ by
    rw [← variance_id_map (hmp (idx i)).measurable.aemeasurable, hmap i hi,
      variance_id_gaussianReal]; simp
  have hindep : Set.Pairwise (↑(Finset.Icc (-1 : ℤ) 1)) fun i j ↦ IndepFun (ε i) (ε j) μ := by
    intro i hi j hj hij; simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
    refine hindep_coord.indepFun ?_
    rcases (by omega : i = -1 ∨ i = 0 ∨ i = 1) with rfl | rfl | rfl <;>
    rcases (by omega : j = -1 ∨ j = 0 ∨ j = 1) with rfl | rfl | rfl <;> simp [idx] at hij ⊢
  have hε0 : AEMeasurable (ε 0) μ := (hmp (idx 0)).measurable.aemeasurable
  exact ⟨Fin 3 → ℝ, inferInstance, μ, inferInstance, w, ε, hw_props, hmap, hmem, hvar, hindep, hε0,
    prop_weak_form_L1_tendsto_atTop μ hx₀ hlam hw0 hw1 hwsym ε, fun M ↦
    prop_weak_form_L1_diverge_in_prob_atZero hx₀ hlam one_ne_zero hw0 hw1 hwsym
      (hmap 1 (by simp)) (hmap (-1) (by simp)) (hindep (by simp) (by simp) (by decide)) hε0 M⟩

end Papers.arxiv_2604_02601
