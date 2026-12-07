module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30118.TwoPointScale
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Sequences

/-!
# General Phase-Profile Impossibility Upper Bound

This module formalizes the general phase-profile upper bound (`\label{thm:upper}`, Theorem 6) on
arbitrary decay factors $\gamma_t \in [0, 1]$ and asymptotic phase proportions $\lambda_s > 0$
under standard Lean axioms (`upper_bound.tex`, Section 6; `proof_upper_final.tex`, Appendix A.6).

## Main declarations

- `Papers.arxiv_2606_30118.asymptoticCRFun`, `Papers.arxiv_2606_30118.worstCaseEnvelope`,
  `Papers.arxiv_2606_30118.phaseExpCoeff`,
  `Papers.arxiv_2606_30118.worstCaseEnvelope_le_genThresholdBound`,
  `Papers.arxiv_2606_30118.exists_asymptoticCRFun_le_genThresholdBound_add`.
- `Papers.arxiv_2606_30118.tendsto_one_sub_pow_mul_of_tendsto`,
  `Papers.arxiv_2606_30118.tendsto_twoPointThresholdUpperBound_of_mul_tendsto`,
  `Papers.arxiv_2606_30118.tendsto_twoPointCRBound_of_mul_tendsto`.
- `Papers.arxiv_2606_30118.exists_subseq_tendsto_atTop_or_nhds`,
  `Papers.arxiv_2606_30118.thm_upper_general`,
  `Papers.arxiv_2606_30118.thm_upper_general_tieBreak`.

## Source correspondence

- `upper_bound.tex` (Section 6, Theorem 6) & `proof_upper_final.tex` (Appendix A.6):
  all declarations in this module.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_30118

/-! ### Asymptotic functional $f_S(x, y)$, worst-case envelope $H_S(x)$, and minimax bound -/

/-- Asymptotic competitive-ratio functional $f_S(x, y) = (x^{-1} + y) A_S(x) / (y + C_S)$
(`proof_upper.tex`, Eq. (285); `proof_upper_final.tex`, Eq. (330)). -/
noncomputable def asymptoticCRFun (γ lam : ℕ → ℝ) (S : ℕ) (x y : ℝ) : ℝ :=
  (x⁻¹ + y) * phaseWeightedAcceptProb γ lam S x / (y + normEffectiveHorizon γ lam S)

theorem asymptoticCRFun_def (γ lam : ℕ → ℝ) (S : ℕ) (x y : ℝ) : asymptoticCRFun γ lam S x y =
    (x⁻¹ + y) * phaseWeightedAcceptProb γ lam S x / (y + normEffectiveHorizon γ lam S) := by rfl

/-- Worst-case envelope $H_S(x) = \inf_{y > 0} f_S(x, y)$ (`proof_upper_final.tex`, Eq. (381)). -/
noncomputable def worstCaseEnvelope (γ lam : ℕ → ℝ) (S : ℕ) (x : ℝ) : ℝ :=
  if x ≤ (normEffectiveHorizon γ lam S)⁻¹ then phaseWeightedAcceptProb γ lam S x else
    phaseWeightedAcceptProb γ lam S x / (normEffectiveHorizon γ lam S * x)

theorem worstCaseEnvelope_def (γ lam : ℕ → ℝ) (S : ℕ) (x : ℝ) : worstCaseEnvelope γ lam S x =
    if x ≤ (normEffectiveHorizon γ lam S)⁻¹ then phaseWeightedAcceptProb γ lam S x else
      phaseWeightedAcceptProb γ lam S x / (normEffectiveHorizon γ lam S * x) := by rfl

/-- Below $C_S^{-1}$, `worstCaseEnvelope` equals `phaseWeightedAcceptProb`. -/
theorem worstCaseEnvelope_of_le (γ lam : ℕ → ℝ) (S : ℕ) {x : ℝ}
    (hx : x ≤ (normEffectiveHorizon γ lam S)⁻¹) :
    worstCaseEnvelope γ lam S x = phaseWeightedAcceptProb γ lam S x := by
  simp [worstCaseEnvelope_def, hx]

/-- Above $C_S^{-1}$ (when $C_S > 0$), `worstCaseEnvelope` equals $A_S(x) / (C_S x)$. -/
theorem worstCaseEnvelope_of_ge (γ lam : ℕ → ℝ) (S : ℕ)
    (hCS : 0 < normEffectiveHorizon γ lam S) {x : ℝ} (hx : (normEffectiveHorizon γ lam S)⁻¹ ≤ x) :
    worstCaseEnvelope γ lam S x =
      phaseWeightedAcceptProb γ lam S x / (normEffectiveHorizon γ lam S * x) := by
  rw [worstCaseEnvelope_def]; split_ifs with hle
  · rw [le_antisymm hle hx, mul_inv_cancel₀ hCS.ne', div_one]
  · rfl

@[simp]
theorem worstCaseEnvelope_inv_normEffectiveHorizon (γ lam : ℕ → ℝ) (S : ℕ) :
    worstCaseEnvelope γ lam S (normEffectiveHorizon γ lam S)⁻¹ = genThresholdBound γ lam S := by
  simp [worstCaseEnvelope_def, genThresholdBound_def]

/-- Nonnegativity of `phaseWeightedAcceptProb` for $\gamma_t \ge 0$, $\lambda_s \ge 0$, and
$x \ge 0$. -/
theorem phaseWeightedAcceptProb_nonneg {γ lam : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t)
    (hlam : ∀ s, 0 ≤ lam s) (S : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ phaseWeightedAcceptProb γ lam S x := by
  rw [phaseWeightedAcceptProb_def]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (mul_nonneg (cumDecay_nonneg hγ s)
    (Real.exp_pos _).le) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hlam s])))

/-- Step 1(a): for $0 < x \le C_S^{-1}$ and $y \ge 0$, $H_S(x) \le f_S(x, y)$. -/
theorem worstCaseEnvelope_le_asymptoticCRFun_of_le {γ lam : ℕ → ℝ} {S : ℕ}
    (hγ : ∀ t, 0 ≤ γ t) (hlam : ∀ s, 0 ≤ lam s) (hCS : 0 < normEffectiveHorizon γ lam S)
    {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ (normEffectiveHorizon γ lam S)⁻¹) (hy : 0 ≤ y) :
    worstCaseEnvelope γ lam S x ≤ asymptoticCRFun γ lam S x y := by
  rw [worstCaseEnvelope_of_le γ lam S hx1, asymptoticCRFun_def, le_div_iff₀ (by linarith)]
  have hA := phaseWeightedAcceptProb_nonneg hγ hlam S hx0.le
  have hCinv : normEffectiveHorizon γ lam S ≤ x⁻¹ := by
    rw [← inv_inv (normEffectiveHorizon γ lam S)]; exact inv_anti₀ hx0 hx1
  nlinarith

/-- Step 1(a) limit: when $x \le C_S^{-1}$, $\lim_{y \to \infty} f_S(x, y) = H_S(x)$. -/
theorem tendsto_asymptoticCRFun_atTop_of_le (γ lam : ℕ → ℝ) (S : ℕ) {x : ℝ}
    (hx : x ≤ (normEffectiveHorizon γ lam S)⁻¹) :
    Tendsto (fun y ↦ asymptoticCRFun γ lam S x y) atTop (𝓝 (worstCaseEnvelope γ lam S x)) := by
  rw [worstCaseEnvelope_of_le γ lam S hx]
  have hratio : Tendsto (fun y : ℝ ↦ (x⁻¹ + y) / (y + normEffectiveHorizon γ lam S))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun y : ℝ ↦ 1 + (x⁻¹ - normEffectiveHorizon γ lam S) *
          (y + normEffectiveHorizon γ lam S)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)))
    refine h1.congr' ((eventually_gt_atTop (-normEffectiveHorizon γ lam S)).mono fun y hy ↦ ?_)
    have hne : y + normEffectiveHorizon γ lam S ≠ 0 := by linarith
    field_simp; ring
  simpa [asymptoticCRFun_def, mul_div_right_comm] using
    hratio.mul_const (phaseWeightedAcceptProb γ lam S x)

/-- Step 1(b): for $x \ge C_S^{-1}$ and $y \ge 0$, $H_S(x) \le f_S(x, y)$. -/
theorem worstCaseEnvelope_le_asymptoticCRFun_of_ge {γ lam : ℕ → ℝ} {S : ℕ}
    (hγ : ∀ t, 0 ≤ γ t) (hlam : ∀ s, 0 ≤ lam s) (hCS : 0 < normEffectiveHorizon γ lam S)
    {x y : ℝ} (hx : (normEffectiveHorizon γ lam S)⁻¹ ≤ x) (hy : 0 ≤ y) :
    worstCaseEnvelope γ lam S x ≤ asymptoticCRFun γ lam S x y := by
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr hCS) hx
  rw [worstCaseEnvelope_of_ge γ lam S hCS hx, asymptoticCRFun_def,
    div_le_div_iff₀ (mul_pos hCS hx0) (by linarith)]
  have hdiff : 0 ≤ phaseWeightedAcceptProb γ lam S x * y * (normEffectiveHorizon γ lam S * x - 1) :=
    mul_nonneg (mul_nonneg (phaseWeightedAcceptProb_nonneg hγ hlam S hx0.le) hy)
      (sub_nonneg.mpr ((inv_le_iff_one_le_mul₀' hCS).mp hx))
  have hxne : x ≠ 0 := hx0.ne'
  have hident : (x⁻¹ + y) * phaseWeightedAcceptProb γ lam S x * (normEffectiveHorizon γ lam S * x) -
        phaseWeightedAcceptProb γ lam S x * (y + normEffectiveHorizon γ lam S) =
      phaseWeightedAcceptProb γ lam S x * y * (normEffectiveHorizon γ lam S * x - 1) := by
    field_simp; ring
  linarith

/-- Step 1(b) boundary evaluation: when $x \ge C_S^{-1}$, $f_S(x, 0) = H_S(x)$. -/
theorem asymptoticCRFun_zero_of_ge (γ lam : ℕ → ℝ) (S : ℕ)
    (hCS : 0 < normEffectiveHorizon γ lam S) {x : ℝ} (hx : (normEffectiveHorizon γ lam S)⁻¹ ≤ x) :
    asymptoticCRFun γ lam S x 0 = worstCaseEnvelope γ lam S x := by
  have hxne : x ≠ 0 := (lt_of_lt_of_le (inv_pos.mpr hCS) hx).ne'
  have hCne : normEffectiveHorizon γ lam S ≠ 0 := hCS.ne'
  rw [worstCaseEnvelope_of_ge γ lam S hCS hx, asymptoticCRFun_def]; field_simp; ring

/-- Step 1(b) limit: when $x \ge C_S^{-1}$, $\lim_{y \downarrow 0} f_S(x, y) = H_S(x)$. -/
theorem tendsto_asymptoticCRFun_nhdsGT_zero_of_ge (γ lam : ℕ → ℝ) (S : ℕ)
    (hCS : 0 < normEffectiveHorizon γ lam S) {x : ℝ} (hx : (normEffectiveHorizon γ lam S)⁻¹ ≤ x) :
    Tendsto (fun y ↦ asymptoticCRFun γ lam S x y) (𝓝[>] 0) (𝓝 (worstCaseEnvelope γ lam S x)) := by
  rw [← asymptoticCRFun_zero_of_ge γ lam S hCS hx]; simp_rw [asymptoticCRFun_def]
  exact (ContinuousAt.div ((continuousAt_const.add continuousAt_id).mul continuousAt_const)
    (continuousAt_id.add continuousAt_const) (by simpa using hCS.ne')).tendsto.mono_left inf_le_left

/-- Uniform lower bound $H_S(x) \le f_S(x, y)$ for $x > 0$ and $y \ge 0$. -/
theorem worstCaseEnvelope_le_asymptoticCRFun {γ lam : ℕ → ℝ} {S : ℕ}
    (hγ : ∀ t, 0 ≤ γ t) (hlam : ∀ s, 0 ≤ lam s) (hCS : 0 < normEffectiveHorizon γ lam S)
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    worstCaseEnvelope γ lam S x ≤ asymptoticCRFun γ lam S x y :=
  (le_total x (normEffectiveHorizon γ lam S)⁻¹).elim
    (fun h ↦ worstCaseEnvelope_le_asymptoticCRFun_of_le hγ hlam hCS hx h hy)
    (worstCaseEnvelope_le_asymptoticCRFun_of_ge hγ hlam hCS · hy)

/-- Difference-of-exponentials representation of `phaseWeightedAcceptProb`. -/
theorem phaseWeightedAcceptProb_eq_sum_sub (γ lam : ℕ → ℝ) (S : ℕ) (x : ℝ) :
    phaseWeightedAcceptProb γ lam S x = ∑ s ∈ Finset.range S, cumDecay γ s *
        (Real.exp (-x * cumPhaseProp lam s) - Real.exp (-x * cumPhaseProp lam (s + 1))) := by
  rw [phaseWeightedAcceptProb_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [cumPhaseProp_succ, mul_add, Real.exp_add]; ring

/-- Summation-by-parts decomposition of `phaseWeightedAcceptProb` (`proof_upper_final.tex`,
Step 2). -/
theorem phaseWeightedAcceptProb_eq_sum_one_sub_exp (γ lam : ℕ → ℝ) {S : ℕ} (hS : 0 < S) (x : ℝ) :
    phaseWeightedAcceptProb γ lam S x =
      cumDecay γ (S - 1) * (1 - Real.exp (-x * cumPhaseProp lam S)) + ∑ s ∈ Finset.range (S - 1),
          cumDecay γ s * (1 - γ s) * (1 - Real.exp (-x * cumPhaseProp lam (s + 1))) := by
  rcases Nat.exists_eq_succ_of_ne_zero hS.ne' with ⟨m, rfl⟩
  induction m with
  | zero => rw [phaseWeightedAcceptProb_eq_sum_sub]; simp
  | succ m ih =>
    have ih' := ih (Nat.succ_pos m); simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih' ⊢
    rw [phaseWeightedAcceptProb_eq_sum_sub, Finset.sum_range_succ,
      ← phaseWeightedAcceptProb_eq_sum_sub, ih', Finset.sum_range_succ, cumDecay_succ]; ring

/-- Coefficient $m_j$ in $A_S(x) = \sum_{j=0}^S m_j \exp(-x \Lambda_j)$ (`proof_upper_final.tex`,
Eqs. (424)–(432)). -/
def phaseExpCoeff (γ : ℕ → ℝ) (S j : ℕ) : ℝ :=
  if j = 0 then 1 else if j < S then cumDecay γ (j - 1) * (γ (j - 1) - 1)
  else if j = S then -cumDecay γ (S - 1) else 0

theorem phaseExpCoeff_def (γ : ℕ → ℝ) (S j : ℕ) : phaseExpCoeff γ S j =
    if j = 0 then 1 else if j < S then cumDecay γ (j - 1) * (γ (j - 1) - 1)
    else if j = S then -cumDecay γ (S - 1) else 0 := by rfl

@[simp]
theorem phaseExpCoeff_zero (γ : ℕ → ℝ) (S : ℕ) : phaseExpCoeff γ S 0 = 1 := by
  simp [phaseExpCoeff_def]

/-- For $j \ge 1$ and $\gamma_t \in [0, 1]$, `phaseExpCoeff γ S j ≤ 0`. -/
theorem phaseExpCoeff_nonpos {γ : ℕ → ℝ} (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (S : ℕ) {j : ℕ} (hj : 0 < j) : phaseExpCoeff γ S j ≤ 0 := by
  rw [phaseExpCoeff_def]; split_ifs with h0 hlt heq
  · exact absurd h0 hj.ne'
  · exact mul_nonpos_of_nonneg_of_nonpos (cumDecay_nonneg hγ0 _) (sub_nonpos.mpr (hγ1 _))
  · exact neg_nonpos.mpr (cumDecay_nonneg hγ0 _)
  · exact le_rfl

/-- Exponential expansion $A_S(x) = \sum_{j=0}^S m_j \exp(-x \Lambda_j)$
(`proof_upper_final.tex`, Eq. (424)). -/
theorem phaseWeightedAcceptProb_eq_sum_phaseExpCoeff (γ lam : ℕ → ℝ) {S : ℕ} (hS : 0 < S) (x : ℝ) :
    phaseWeightedAcceptProb γ lam S x = ∑ j ∈ Finset.range (S + 1),
        phaseExpCoeff γ S j * Real.exp (-x * cumPhaseProp lam j) := by
  rcases Nat.exists_eq_succ_of_ne_zero hS.ne' with ⟨m, rfl⟩
  rw [phaseWeightedAcceptProb_eq_sum_one_sub_exp γ lam (Nat.succ_pos m) x]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [phaseExpCoeff_zero, cumPhaseProp_zero, mul_zero, Real.exp_zero, mul_one]
  have hmid : ∑ k ∈ Finset.range m,
        phaseExpCoeff γ (m + 1) (k + 1) * Real.exp (-x * cumPhaseProp lam (k + 1)) =
      ∑ k ∈ Finset.range m,
        cumDecay γ k * (γ k - 1) * Real.exp (-x * cumPhaseProp lam (k + 1)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp [phaseExpCoeff_def, Nat.succ_lt_succ (Finset.mem_range.mp hk)]
  have hlast : phaseExpCoeff γ (m + 1) (m + 1) * Real.exp (-x * cumPhaseProp lam (m + 1)) =
      -cumDecay γ m * Real.exp (-x * cumPhaseProp lam (m + 1)) := by simp [phaseExpCoeff_def]
  rw [hmid, hlast]
  have htel : ∀ k, cumDecay γ k + ∑ s ∈ Finset.range k, cumDecay γ s * (1 - γ s) = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, cumDecay_succ]; linear_combination ih
  have hsum_split : ∑ s ∈ Finset.range m,
        cumDecay γ s * (1 - γ s) * (1 - Real.exp (-x * cumPhaseProp lam (s + 1))) =
      (∑ s ∈ Finset.range m, cumDecay γ s * (1 - γ s)) + ∑ s ∈ Finset.range m,
          cumDecay γ s * (γ s - 1) * Real.exp (-x * cumPhaseProp lam (s + 1)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum_split]; linear_combination htel m

private theorem monotone_one_sub_exp_mul {c : ℝ} (hc : 0 ≤ c) :
    Monotone (fun x : ℝ ↦ 1 - Real.exp (-x * c)) := fun _ _ _ ↦
  sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1

private theorem concaveOn_one_sub_exp_mul {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ univ (fun x : ℝ ↦ 1 - Real.exp (-x * c)) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t * c)) (c * Real.exp (-x * c)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t * c) (-c) x := by
      simpa using (hasDerivAt_id x).neg.mul_const c
    convert (hasDerivAt_const x (1 : ℝ)).sub h1.exp using 1; ring
  have hanti : Antitone (deriv (fun t : ℝ ↦ 1 - Real.exp (-t * c))) := fun x y _ ↦ by
    rw [(hderiv x).deriv, (hderiv y).deriv]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc
  exact hanti.concaveOn_univ_of_deriv fun x ↦ (hderiv x).differentiableAt

private theorem cumPhaseProp_nonneg {lam : ℕ → ℝ} (hlam : ∀ s, 0 ≤ lam s) (s : ℕ) :
    0 ≤ cumPhaseProp lam s := Finset.sum_nonneg fun t _ ↦ hlam t

/-- Step 2(a): `phaseWeightedAcceptProb γ lam S` is monotone on $\mathbb{R}$. -/
theorem phaseWeightedAcceptProb_monotone {γ lam : ℕ → ℝ}
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) (hlam : ∀ s, 0 ≤ lam s) (S : ℕ) :
    Monotone (phaseWeightedAcceptProb γ lam S) := fun _ _ hxy ↦ by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [phaseWeightedAcceptProb_def]
  · simp only [phaseWeightedAcceptProb_eq_sum_one_sub_exp γ lam (Nat.pos_of_ne_zero hS)]
    exact add_le_add (mul_le_mul_of_nonneg_left
        (monotone_one_sub_exp_mul (cumPhaseProp_nonneg hlam S) hxy) (cumDecay_nonneg hγ0 _))
      (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (monotone_one_sub_exp_mul (cumPhaseProp_nonneg hlam (s + 1)) hxy)
        (mul_nonneg (cumDecay_nonneg hγ0 s) (sub_nonneg.mpr (hγ1 s))))

/-- Step 2(b): `phaseWeightedAcceptProb γ lam S` is concave on $\mathbb{R}$. -/
theorem phaseWeightedAcceptProb_concaveOn {γ lam : ℕ → ℝ}
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) (hlam : ∀ s, 0 ≤ lam s) (S : ℕ) :
    ConcaveOn ℝ univ (phaseWeightedAcceptProb γ lam S) := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [show phaseWeightedAcceptProb γ lam 0 = fun _ ↦ 0 from by
      ext x; simp [phaseWeightedAcceptProb_def]]
    exact concaveOn_const 0 convex_univ
  · have hfun : phaseWeightedAcceptProb γ lam S =
        (fun x ↦ cumDecay γ (S - 1) * (1 - Real.exp (-x * cumPhaseProp lam S))) +
          ∑ s ∈ Finset.range (S - 1), fun x ↦
            cumDecay γ s * (1 - γ s) * (1 - Real.exp (-x * cumPhaseProp lam (s + 1))) := by
      ext x; simp [phaseWeightedAcceptProb_eq_sum_one_sub_exp γ lam (Nat.pos_of_ne_zero hS) x]
    rw [hfun]
    refine ((concaveOn_one_sub_exp_mul (cumPhaseProp_nonneg hlam S)).smul
      (cumDecay_nonneg hγ0 _)).add ?_
    refine Finset.sum_induction _ (fun f ↦ ConcaveOn ℝ univ f) (fun _ _ ha hb ↦ ha.add hb)
      (concaveOn_const 0 convex_univ) fun s _ ↦
        (concaveOn_one_sub_exp_mul (cumPhaseProp_nonneg hlam (s + 1))).smul
          (mul_nonneg (cumDecay_nonneg hγ0 s) (sub_nonneg.mpr (hγ1 s)))

/-- Step 2(c): the average slope $B_S(x) = A_S(x) / x$ is antitone on $(0, \infty)$. -/
theorem phaseWeightedAcceptProb_div_antitoneOn {γ lam : ℕ → ℝ}
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) (hlam : ∀ s, 0 ≤ lam s) (S : ℕ) :
    AntitoneOn (fun x ↦ phaseWeightedAcceptProb γ lam S x / x) (Ioi 0) := by
  intro a ha b hb hab; have ha0 : 0 < a := ha; have hb0 : 0 < b := hb
  have key := (phaseWeightedAcceptProb_concaveOn hγ0 hγ1 hlam S).2 (mem_univ 0) (mem_univ b)
    (sub_nonneg.mpr ((div_le_one hb0).mpr hab)) (div_nonneg ha0.le hb0.le)
    (sub_add_cancel 1 (a / b))
  have hcomb : (1 - a / b) • (0 : ℝ) + (a / b) • b = a := by
    simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ a hb0.ne'
  rw [hcomb, phaseWeightedAcceptProb_zero, smul_zero, zero_add, smul_eq_mul] at key
  rw [div_le_div_iff₀ hb0 ha0]; have hmul := mul_le_mul_of_nonneg_right key hb0.le
  have hbne : b ≠ 0 := hb0.ne'
  have hcancel : a / b * phaseWeightedAcceptProb γ lam S b * b =
      phaseWeightedAcceptProb γ lam S b * a := by field_simp
  linarith

/-- Step 3: $H_S(x) \le \mathrm{genThresholdBound}\ \gamma\ \mathrm{lam}\ S$ for all $x > 0$
(`upper_bound.tex`, Theorem 6; `proof_upper_final.tex`, lines 481–531). -/
theorem worstCaseEnvelope_le_genThresholdBound {γ lam : ℕ → ℝ} {S : ℕ}
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) (hlam : ∀ s, 0 ≤ lam s)
    (hCS : 0 < normEffectiveHorizon γ lam S) {x : ℝ} (hx : 0 < x) :
    worstCaseEnvelope γ lam S x ≤ genThresholdBound γ lam S := by
  rw [genThresholdBound_def]
  rcases le_total x (normEffectiveHorizon γ lam S)⁻¹ with hle | hge
  · rw [worstCaseEnvelope_of_le γ lam S hle]
    exact phaseWeightedAcceptProb_monotone hγ0 hγ1 hlam S hle
  · rw [worstCaseEnvelope_of_ge γ lam S hCS hge]
    have hslope := phaseWeightedAcceptProb_div_antitoneOn hγ0 hγ1 hlam S (inv_pos.mpr hCS) hx hge
    calc
      phaseWeightedAcceptProb γ lam S x / (normEffectiveHorizon γ lam S * x)
        = (phaseWeightedAcceptProb γ lam S x / x) / normEffectiveHorizon γ lam S := by
          rw [div_div, mul_comm]
      _ ≤ (phaseWeightedAcceptProb γ lam S (normEffectiveHorizon γ lam S)⁻¹ /
            (normEffectiveHorizon γ lam S)⁻¹) / normEffectiveHorizon γ lam S :=
          div_le_div_of_nonneg_right hslope hCS.le
      _ = phaseWeightedAcceptProb γ lam S (normEffectiveHorizon γ lam S)⁻¹ := by
          have hCne : normEffectiveHorizon γ lam S ≠ 0 := hCS.ne'; field_simp

/-- For $x > 0$ and $\varepsilon > 0$, there exists $y > 0$ with $f_S(x, y) \le
\mathrm{genThresholdBound}\ \gamma\ \mathrm{lam}\ S + \varepsilon$. -/
theorem exists_asymptoticCRFun_le_genThresholdBound_add {γ lam : ℕ → ℝ} {S : ℕ}
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) (hlam : ∀ s, 0 ≤ lam s)
    (hCS : 0 < normEffectiveHorizon γ lam S) {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∃ y > 0, asymptoticCRFun γ lam S x y ≤ genThresholdBound γ lam S + ε := by
  have hH := worstCaseEnvelope_le_genThresholdBound hγ0 hγ1 hlam hCS hx
  have hlt : worstCaseEnvelope γ lam S x < worstCaseEnvelope γ lam S x + ε := by linarith
  rcases le_total x (normEffectiveHorizon γ lam S)⁻¹ with hle | hge
  · obtain ⟨y, hy1, hy0⟩ := ((tendsto_asymptoticCRFun_atTop_of_le γ lam S hle).eventually
      (gt_mem_nhds hlt)).and (eventually_gt_atTop 0) |>.exists
    exact ⟨y, hy0, by linarith⟩
  · obtain ⟨y, hy1, hy0⟩ := ((tendsto_asymptoticCRFun_nhdsGT_zero_of_ge γ lam S hCS hge).eventually
      (gt_mem_nhds hlt)).and self_mem_nhdsWithin |>.exists
    exact ⟨y, hy0, by linarith⟩

/-! ### Convergence of `twoPointThresholdUpperBound` and `twoPointCRBound` -/

private theorem tendsto_log_one_sub_div_of_tendsto_zero :
    Tendsto (fun u : ℝ ↦ Real.log (1 - u) / u) (𝓝[≠] 0) (𝓝 (-1)) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).log (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hslope : Tendsto (fun x : ℝ ↦ x⁻¹ * Real.log (1 + x)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope_def_field, Real.log_one] using hderiv.tendsto_slope_zero
  have hneg : Tendsto (fun u : ℝ ↦ -u) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hu ↦ neg_ne_zero.mpr hu)
  refine ((hslope.comp hneg).neg).congr' (eventually_mem_nhdsWithin.mono fun u _ ↦ ?_)
  simp only [Function.comp_apply, sub_eq_add_neg, div_eq_mul_inv]; ring

/-- Exponential scaling limit: if $N_k \to \infty$, $m_k / N_k \to c$, $0 < p_k \le 1$, and
$N_k p_k \to x$, then $(1 - p_k)^{m_k} \to \exp(-x c)$. -/
theorem tendsto_one_sub_pow_mul_of_tendsto {N m : ℕ → ℕ} {p : ℕ → ℝ} {c x : ℝ}
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hm : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 c))
    (hp0 : ∀ k, 0 < p k) (_hp1 : ∀ k, p k ≤ 1)
    (hxp : Tendsto (fun k ↦ (N k : ℝ) * p k) atTop (𝓝 x)) :
    Tendsto (fun k ↦ (1 - p k) ^ (m k)) atTop (𝓝 (Real.exp (-x * c))) := by
  have hp_lim : Tendsto p atTop (𝓝 0) := by
    refine ((by simpa using hxp.mul (tendsto_inv_atTop_zero.comp hN) :
      Tendsto (fun k ↦ (N k : ℝ) * p k * (N k : ℝ)⁻¹) atTop (𝓝 0))).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with k hkN
    have hNne : (N k : ℝ) ≠ 0 := hkN.ne'; field_simp
  have hprod : Tendsto
      (fun k ↦ (Real.log (1 - p k) / p k) * ((N k : ℝ) * p k) * ((m k : ℝ) / (N k : ℝ)))
      atTop (𝓝 (-x * c)) := by
    simpa [mul_assoc] using ((tendsto_log_one_sub_div_of_tendsto_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim
        (Eventually.of_forall fun k ↦ (hp0 k).ne'))).mul hxp).mul hm
  refine ((Real.continuous_exp.tendsto (-x * c)).comp hprod).congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0,
    hp_lim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with k hkN hk1
  have hNne : (N k : ℝ) ≠ 0 := hkN.ne'; have hpne : p k ≠ 0 := (hp0 k).ne'
  have hcancel : (Real.log (1 - p k) / p k) * ((N k : ℝ) * p k) * ((m k : ℝ) / (N k : ℝ)) =
      Real.log (1 - p k) * (m k : ℝ) := by field_simp
  simp only [Function.comp_apply, hcancel, ← Real.rpow_def_of_pos (sub_pos.mpr hk1),
    Real.rpow_natCast]

/-- Convergence of `twoPointThresholdUpperBound` when $N_k \to \infty$, $n_s(k) / N_k \to
\lambda_s$, and $N_k p_k \to x > 0$ (`proof_upper_final.tex`, Eq. (320)). -/
theorem tendsto_twoPointThresholdUpperBound_of_mul_tendsto {γ lam : ℕ → ℝ} {S : ℕ}
    {N : ℕ → ℕ} {n_s : ℕ → ℕ → ℕ} {p : ℕ → ℝ} {x : ℝ}
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hlam : ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (N k : ℝ)) atTop (𝓝 (lam s)))
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k ≤ 1)
    (hxp : Tendsto (fun k ↦ (N k : ℝ) * p k) atTop (𝓝 x)) (hx : 0 < x) (y : ℝ) :
    Tendsto (fun k ↦ twoPointThresholdUpperBound γ (n_s k) S (N k) y (p k)) atTop
      (𝓝 ((x⁻¹ + y) * phaseWeightedAcceptProb γ lam S x)) := by
  have hsum : Tendsto (fun k ↦ ∑ s ∈ Finset.range S, cumDecay γ s *
        (1 - p k) ^ cumPhaseLen (n_s k) s * (1 - (1 - p k) ^ n_s k s))
      atTop (𝓝 (phaseWeightedAcceptProb γ lam S x)) := by
    rw [phaseWeightedAcceptProb_def]; refine tendsto_finsetSum (Finset.range S) fun s hs ↦ ?_
    have hsS : s < S := Finset.mem_range.mp hs
    have hcum : Tendsto (fun k ↦ (cumPhaseLen (n_s k) s : ℝ) / (N k : ℝ))
        atTop (𝓝 (cumPhaseProp lam s)) := by
      rw [show (fun k ↦ (cumPhaseLen (n_s k) s : ℝ) / (N k : ℝ)) = fun k ↦
          ∑ t ∈ Finset.range s, (n_s k t : ℝ) / (N k : ℝ) from by
        ext k; simp [cumPhaseLen_def, Finset.sum_div], cumPhaseProp_def]
      exact tendsto_finsetSum (Finset.range s) fun t ht ↦
        hlam t (lt_of_lt_of_le (Finset.mem_range.mp ht) hsS.le)
    exact (tendsto_const_nhds.mul (tendsto_one_sub_pow_mul_of_tendsto hN hcum hp0 hp1 hxp)).mul
      (tendsto_const_nhds.sub (tendsto_one_sub_pow_mul_of_tendsto hN (hlam s hsS) hp0 hp1 hxp))
  refine (((hxp.inv₀ hx.ne').add tendsto_const_nhds).mul hsum).congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with k hkN
  have hNne : (N k : ℝ) ≠ 0 := hkN.ne'; have hpne : p k ≠ 0 := (hp0 k).ne'
  rw [twoPointThresholdUpperBound_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by field_simp

/-- Convergence of `twoPointCRBound` to `asymptoticCRFun` when $N_k \to \infty$, $n_s(k) / N_k \to
\lambda_s$, and $N_k p_k \to x > 0$ (`proof_upper_final.tex`, Eq. (327)). -/
theorem tendsto_twoPointCRBound_of_mul_tendsto {γ lam : ℕ → ℝ} {S : ℕ}
    {N : ℕ → ℕ} {n_s : ℕ → ℕ → ℕ} {p : ℕ → ℝ} {x : ℝ}
    (hS : 0 < S) (hγ : ∀ t, 0 ≤ γ t) (hlam_pos : ∀ s < S, 0 < lam s)
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hlam : ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (N k : ℝ)) atTop (𝓝 (lam s)))
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k ≤ 1)
    (hxp : Tendsto (fun k ↦ (N k : ℝ) * p k) atTop (𝓝 x)) (hx : 0 < x) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun k ↦ twoPointCRBound γ (n_s k) S (N k) y (p k)) atTop
      (𝓝 (asymptoticCRFun γ lam S x y)) := by
  have hCS : 0 < normEffectiveHorizon γ lam S := normEffectiveHorizon_pos hS hγ hlam_pos
  simp_rw [twoPointCRBound_def, asymptoticCRFun_def]
  exact (tendsto_twoPointThresholdUpperBound_of_mul_tendsto (γ := γ) hN hlam hp0 hp1 hxp hx y).div
    (tendsto_twoPointProphetMax hγ hN hlam hy) (by linarith)

/-! ### Subsequence dichotomy and Probability-space Theorem 6 -/

/-- Any nonnegative real sequence `x` has a strictly monotone subsequence converging either to `∞`
(`atTop`) or to some finite `x₀ ≥ 0`. -/
theorem exists_subseq_tendsto_atTop_or_nhds (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (x ∘ φ) atTop atTop ∨ ∃ x₀ : ℝ, 0 ≤ x₀ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀)) := by
  by_cases hbound : ∃ M : ℝ, ∀ k, x k ≤ M
  · rcases hbound with ⟨M, hM⟩
    rcases (isCompact_Icc (a := (0 : ℝ)) (b := M)).isSeqCompact.subseq_of_frequently_in
        (Frequently.of_forall fun k ↦ ⟨hx k, hM k⟩) with ⟨x₀, hx₀, φ, hφ, hlim⟩
    exact ⟨φ, hφ, Or.inr ⟨x₀, hx₀.1, hlim⟩⟩
  · have hfreq : ∀ n : ℕ, ∃ k ≥ n, (n : ℝ) ≤ x k := fun n ↦ by
      by_contra hnone; push Not at hnone
      refine hbound ⟨(n : ℝ) + ∑ i ∈ Finset.range n, x i, fun k ↦ ?_⟩
      by_cases hk : k < n
      · exact (Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_range.mpr hk)).trans
          (le_add_of_nonneg_left (Nat.cast_nonneg n))
      · exact (hnone k (Nat.le_of_not_lt hk)).le.trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hx i))
    let g : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0)) fun n prev ↦
      Classical.choose (hfreq (max (n + 1) (prev + 1)))
    have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ by
      have hlt : g n + 1 ≤ Classical.choose (hfreq (max (n + 1) (g n + 1))) :=
        (le_max_right _ _).trans (Classical.choose_spec (hfreq (max (n + 1) (g n + 1)))).1
      change g n < Classical.choose (hfreq (max (n + 1) (g n + 1))); omega
    refine ⟨g, hg_mono, Or.inl (tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop)⟩
    rcases n with _ | k
    · exact (Classical.choose_spec (hfreq 0)).2
    · exact le_trans (by exact_mod_cast le_max_left (k + 1) (g k + 1))
        (Classical.choose_spec (hfreq (max (k + 1) (g k + 1)))).2

private theorem exists_tieBreak_canonical_of_mem_Icc {n : ℕ} (hn : 2 ≤ n) {y p : ℝ}
    (hyn : y < (n : ℝ)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ α₁ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧
      (twoPointUniformMeasure (1 / (n : ℝ) ^ 2)).real (tieBreakAcceptEvent
        (twoPointBaseReward twoPointCanonicalRareEvent n y) twoPointCanonicalUnif
        (fun _ ↦ α₁) (fun _ ↦ θ) 0) = p ∧
      IsTwoPointThresholdProcess (twoPointUniformMeasure (1 / (n : ℝ) ^ 2)) n p
        twoPointCanonicalRareEvent (tieBreakAcceptEvent
          (twoPointBaseReward twoPointCanonicalRareEvent n y) twoPointCanonicalUnif
          (fun _ ↦ α₁) (fun _ ↦ θ)) := by
  set q := 1 / (n : ℝ) ^ 2; have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    dsimp [q]; rw [div_lt_one (by linarith)]; linarith
  have hreal : ∃ α₁ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧ (twoPointUniformMeasure q).real
      (tieBreakAcceptEvent (twoPointBaseReward twoPointCanonicalRareEvent n y)
        twoPointCanonicalUnif (fun _ ↦ α₁) (fun _ ↦ θ) 0) = p := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · refine ⟨(n : ℝ) + 1, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [measureReal_tieBreakAcceptEvent_twoPointBaseReward_canonical hq0 hq_lt1.le hyn _
        ⟨le_rfl, zero_le_one⟩]; simp
    · rcases le_or_gt p q with hp_le_q | hq_lt_p
      · have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hp_le_q
        have hθ : p / q ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hp0 hq_pos.le, (div_le_one hq_pos).mpr hp_le_q⟩
        refine ⟨(n : ℝ), p / q, hθ, ?_⟩
        rw [measureReal_tieBreakAcceptEvent_twoPointBaseReward_canonical hq0 hq_lt1.le hyn _ hθ]
        simp [mul_div_cancel₀ _ hq_pos.ne']
      · have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1; let θ := (p - q) / (1 - q)
        have hθ : θ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) h1q_pos.le, (div_le_one h1q_pos).mpr (by linarith)⟩
        refine ⟨y, θ, hθ, ?_⟩
        rw [measureReal_tieBreakAcceptEvent_twoPointBaseReward_canonical hq0 hq_lt1.le hyn _ hθ]
        simp only [not_lt_of_gt hyn, ↓reduceIte, ne_of_lt hyn, lt_irrefl]
        dsimp [θ]; rw [mul_div_cancel₀ _ h1q_pos.ne']; ring
  rcases hreal with ⟨α₁, θ, hθ, hprob⟩; refine ⟨α₁, θ, hθ, hprob, ?_⟩
  have hproc := isTwoPointThresholdProcess_tieBreak_canonical hn hyn α₁ hθ
  change IsTwoPointThresholdProcess (twoPointUniformMeasure q) n p twoPointCanonicalRareEvent _
  rwa [← hprob]

/-- **Theorem 6** (`upper_bound.tex`): for $S \ge 1$, $\gamma_t \in [0, 1]$,
$\lambda_s > 0$, $N_k = \sum_{s < S} n_s(k) \to \infty$ with $n_s(k) / N_k \to \lambda_s$, and
quantiles $p_k \in [0, 1]$, there exists a hard two-point reward family $X_k$ on
`twoPointUniformMeasure (1 / N_k^2)` realizing $p_k$ eventually via a tie-breaking rule and
satisfying $\limsup_{k \to \infty} \mathrm{CR}_{N_k}(A_k) \le \mathrm{genThresholdBound}\ \gamma\
\mathrm{lam}\ S$ for **every** threshold-process sequence $A_k$. By
`competitiveRatio_tieBreakAcceptEvent_decayedReward_eq`, `stageDecay * α₁` has the same CR. -/
theorem thm_upper_general {γ lam : ℕ → ℝ} {S : ℕ} {N : ℕ → ℕ} {n_s : ℕ → ℕ → ℕ} {p : ℕ → ℝ}
    (hS : 0 < S) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1) (hlam_pos : ∀ s < S, 0 < lam s)
    (hN_eq : ∀ k, N k = cumPhaseLen (n_s k) S)
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hlam : ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (N k : ℝ)) atTop (𝓝 (lam s)))
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) :
    ∃ y : ℕ → ℝ, (∀ k, 0 < y k) ∧ (∀ᶠ k in atTop, y k < (N k : ℝ)) ∧
      (let μ := fun k ↦ twoPointUniformMeasure (1 / (N k : ℝ) ^ 2)
       let E := twoPointCanonicalRareEvent
       let X := fun k ↦ twoPointDecayedReward γ (n_s k) S (N k) (y k) E
       (∀ᶠ k in atTop, ∃ α₁ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧
         (μ k).real (tieBreakAcceptEvent (twoPointBaseReward E (N k) (y k))
           twoPointCanonicalUnif (fun _ ↦ α₁) (fun _ ↦ θ) 0) = p k ∧
         IsTwoPointThresholdProcess (μ k) (N k) (p k) E
           (tieBreakAcceptEvent (twoPointBaseReward E (N k) (y k))
             twoPointCanonicalUnif (fun _ ↦ α₁) (fun _ ↦ θ))) ∧
       (∀ A : ℕ → ℕ → Set (ℕ → Bool × ℝ),
         (∀ᶠ k in atTop, IsTwoPointThresholdProcess (μ k) (N k) (p k) E (A k)) →
         Filter.limsup (fun k ↦ competitiveRatio (μ k) (X k) (N k)
           (firstAcceptTime (A k) (N k))) atTop ≤ genThresholdBound γ lam S)) := by
  let S_y : ℕ → Set ℝ := fun k ↦
    (fun z ↦ twoPointCRBound γ (n_s k) S (N k) z (p k)) '' Ioc 0 (Real.sqrt (N k))
  have hS_bdd : ∀ k, BddBelow (S_y k) := fun k ↦ ⟨0, by
    rintro w ⟨z, hz, rfl⟩; dsimp only; rw [twoPointCRBound_def]
    exact div_nonneg (twoPointThresholdUpperBound_nonneg hγ0 (n_s k) S (N k)
      hz.1.le (hp0 k) (hp1 k)) (twoPointProphetMax_nonneg γ (n_s k) S (N k) hz.1.le)⟩
  have h_ex : ∀ k, 2 ≤ N k → ∃ z ∈ Ioc (0 : ℝ) (Real.sqrt (N k)),
      twoPointCRBound γ (n_s k) S (N k) z (p k) < sInf (S_y k) + (k + 1 : ℝ)⁻¹ := fun k hk ↦ by
    have hne : (S_y k).Nonempty :=
      ⟨_, Real.sqrt (N k), ⟨Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)), le_rfl⟩, rfl⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hw⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf (S_y k)) (inv_pos.mpr (by positivity : (0 : ℝ) < k + 1)))
    exact ⟨z, hz, hw⟩
  let y : ℕ → ℝ := fun k ↦ if hk : 2 ≤ N k then Classical.choose (h_ex k hk) else 1
  have hy_pos : ∀ k, 0 < y k := fun k ↦ by
    dsimp [y]; split_ifs with hk; exacts [(Classical.choose_spec (h_ex k hk)).1.1, zero_lt_one]
  have hy_sqrt : ∀ k, 2 ≤ N k → y k ≤ Real.sqrt (N k) := fun k hk ↦ by
    dsimp [y]; simp only [hk, ↓reduceDIte]; exact (Classical.choose_spec (h_ex k hk)).1.2
  have hy_lt : ∀ᶠ k in atTop, y k < (N k : ℝ) :=
    (hN.eventually_ge_atTop 2).mono fun k hkN_r ↦ (hy_sqrt k (by exact_mod_cast hkN_r)).trans_lt
      (by rw [Real.sqrt_lt' (by linarith)]; nlinarith)
  have hy_le : ∀ k, 2 ≤ N k → ∀ z ∈ Ioc (0 : ℝ) (Real.sqrt (N k)),
      twoPointCRBound γ (n_s k) S (N k) (y k) (p k) ≤
        twoPointCRBound γ (n_s k) S (N k) z (p k) + (k + 1 : ℝ)⁻¹ := fun k hk z hz ↦ by
    have hlt : twoPointCRBound γ (n_s k) S (N k) (y k) (p k) < sInf (S_y k) + (k + 1 : ℝ)⁻¹ := by
      dsimp [y]; simp only [hk, ↓reduceDIte]; exact (Classical.choose_spec (h_ex k hk)).2
    linarith [csInf_le (hS_bdd k) ⟨z, hz, rfl⟩]
  refine ⟨y, hy_pos, hy_lt, ?_, fun A hA ↦ ?_⟩
  · filter_upwards [hN.eventually_ge_atTop 2, hy_lt] with k hkN hyn
    exact exists_tieBreak_canonical_of_mem_Icc (by exact_mod_cast hkN) hyn (hp0 k) (hp1 k)
  · let u : ℕ → ℝ := fun k ↦ competitiveRatio (twoPointUniformMeasure (1 / (N k : ℝ) ^ 2))
      (twoPointDecayedReward γ (n_s k) S (N k) (y k) twoPointCanonicalRareEvent) (N k)
      (firstAcceptTime (A k) (N k))
    change Filter.limsup u atTop ≤ genThresholdBound γ lam S
    have hu0 : ∀ k, 0 ≤ u k := fun k ↦ by
      simpa only [u, ← hN_eq k] using competitiveRatio_twoPointDecayedReward_nonneg
        (twoPointUniformMeasure (1 / (N k : ℝ) ^ 2)) hγ0 (n_s k) S (N k) (hy_pos k).le
        twoPointCanonicalRareEvent (firstAcceptTime (A k) (N k))
    have hu_cobdd : atTop.IsCoboundedUnder (· ≤ ·) u :=
      ⟨0, fun _ hb ↦ let ⟨_, hk⟩ := (Filter.eventually_map.mp hb).exists; (hu0 _).trans hk⟩
    by_contra hgt
    let ε := (Filter.limsup u atTop - genThresholdBound γ lam S) / 2
    let b := genThresholdBound γ lam S + ε
    have hε : 0 < ε := by dsimp [ε]; linarith [lt_of_not_ge hgt]
    have hb_lt : b < Filter.limsup u atTop := by dsimp [b, ε]; linarith [lt_of_not_ge hgt]
    rcases Filter.extraction_of_frequently_atTop (Filter.frequently_lt_of_lt_limsup hu_cobdd hb_lt)
        with ⟨ψ, hψ_mono, hψ_lt⟩
    rcases exists_subseq_tendsto_atTop_or_nhds (fun k ↦ (N (ψ k) : ℝ) * p (ψ k))
        (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hp0 (ψ k))) with ⟨η, hη_mono, hφ_dich⟩
    let φ := ψ ∘ η; have hφ_gt : ∀ k, b < u (φ k) := fun k ↦ hψ_lt (η k)
    have hφ_top : Tendsto φ atTop atTop := (hψ_mono.comp hη_mono).tendsto_atTop
    have hN_sub : Tendsto (fun j ↦ (N (φ j) : ℝ)) atTop atTop := hN.comp hφ_top
    have hlam_sub : ∀ s < S, Tendsto (fun j ↦ (n_s (φ j) s : ℝ) / (N (φ j) : ℝ)) atTop
        (𝓝 (lam s)) := fun s hs ↦ (hlam s hs).comp hφ_top
    have hu_le_cr : ∀ᶠ j in atTop,
        u (φ j) ≤ twoPointCRBound γ (n_s (φ j)) S (N (φ j)) (y (φ j)) (p (φ j)) := by
      filter_upwards [hφ_top.eventually hA, hN_sub.eventually_ge_atTop 2,
        (hlam_sub 0 hS).eventually (lt_mem_nhds (hlam_pos 0 hS))] with j hjA hjN hjlam0
      have hjn0_pos : 0 < n_s (φ j) 0 :=
        Nat.cast_pos.mp ((div_pos_iff_of_pos_right (by linarith)).mp hjlam0)
      have : IsProbabilityMeasure (twoPointUniformMeasure (1 / (N (φ j) : ℝ) ^ 2)) :=
        isProbabilityMeasure_twoPointUniformMeasure_inv_sq (N (φ j))
      rcases eq_or_lt_of_le (hp0 (φ j)) with hp_zero | hp_pos
      · have hzero : u (φ j) = 0 := by
          simpa only [u, ← hN_eq (φ j)] using
            competitiveRatio_twoPointDecayedReward_eq_zero_of_accept_zero
              (twoPointUniformMeasure (1 / (N (φ j) : ℝ) ^ 2)) γ (n_s (φ j)) S (N (φ j))
              (y (φ j)) twoPointCanonicalRareEvent fun i _ ↦
                (hjA.measureReal_accept i).trans hp_zero.symm
        rw [hzero, ← hp_zero, twoPointCRBound_zero]
      · have hy_le_N : y (φ j) ≤ (N (φ j) : ℝ) := (hy_sqrt (φ j) (by exact_mod_cast hjN)).trans
          (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
        have hjN_pos : 0 < N (φ j) := by exact_mod_cast (by linarith : (0 : ℝ) < (N (φ j) : ℝ))
        simpa only [u, ← hN_eq (φ j)] using
          competitiveRatio_twoPointDecayedReward_le_twoPointCRBound hjA hjN_pos hS hjn0_pos
            hγ0 hγ1 (hy_pos (φ j)).le hy_le_N hp_pos (hp1 (φ j))
    have hcr_lim_le : ∀ z : ℕ → ℝ, (∀ᶠ j in atTop, z j ∈ Ioc 0 (Real.sqrt (N (φ j)))) →
        ∀ L : ℝ, Tendsto (fun j ↦ twoPointCRBound γ (n_s (φ j)) S (N (φ j)) (z j) (p (φ j)))
          atTop (𝓝 L) → b ≤ L := fun z hz_mem L hL ↦ by
      have hinv : Tendsto (fun j ↦ ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ_top).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      refine ge_of_tendsto (by simpa using hL.add hinv) ?_
      filter_upwards [hu_le_cr, hz_mem, hN_sub.eventually_ge_atTop 2] with j hucr hjz hjN
      have hstep := hy_le (φ j) (by exact_mod_cast hjN) (z j) hjz
      have hgt_j : b < u (φ j) := hφ_gt j; norm_cast at hstep ⊢; linarith
    let lam' : ℕ → ℝ := fun s ↦ if s < S then lam s else 0
    have hlam'_nn : ∀ s, 0 ≤ lam' s := fun s ↦ by
      dsimp [lam']; split_ifs with hs; exacts [(hlam_pos s hs).le, le_rfl]
    have hC_eq : normEffectiveHorizon γ lam' S = normEffectiveHorizon γ lam S := by
      simp only [normEffectiveHorizon_def]
      exact Finset.sum_congr rfl fun s hs ↦ by simp [lam', Finset.mem_range.mp hs]
    have hprob_eq : ∀ x, phaseWeightedAcceptProb γ lam' S x = phaseWeightedAcceptProb γ lam S x :=
      fun x ↦ by
        simp only [phaseWeightedAcceptProb_def]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsS : s < S := Finset.mem_range.mp hs
        have hprop : cumPhaseProp lam' s = cumPhaseProp lam s := by
          simp only [cumPhaseProp_def]; exact Finset.sum_congr rfl fun t ht ↦ by
            simp [lam', lt_trans (Finset.mem_range.mp ht) hsS]
        simp [hprop, lam', hsS]
    have hgen0 : 0 ≤ genThresholdBound γ lam S := by
      rw [genThresholdBound_def, ← hprob_eq]
      exact phaseWeightedAcceptProb_nonneg hγ0 hlam'_nn S
        (inv_nonneg.mpr (normEffectiveHorizon_pos hS hγ0 hlam_pos).le)
    rcases hφ_dich with hxp_top | ⟨x₀, hx₀0, hxp_lim⟩
    · have hxp_top' : Tendsto (fun j ↦ (N (φ j) : ℝ) * p (φ j)) atTop atTop := hxp_top
      have hp_ev : ∀ᶠ j in atTop, 0 < p (φ j) :=
        (hN_sub.eventually_gt_atTop 0).mp <| (hxp_top'.eventually_gt_atTop 0).mono
          fun _ hjxp hjN ↦ pos_of_mul_pos_right hjxp hjN.le
      let pPos : ℕ → ℝ := fun j ↦ if 0 < p (φ j) then p (φ j) else 1
      have h0 : Tendsto (fun j ↦ twoPointCRBound γ (n_s (φ j)) S (N (φ j))
          (1 / (N (φ j) : ℝ)) (p (φ j))) atTop (𝓝 0) :=
        (tendsto_twoPointCRBound_zero_of_mul_tendsto_atTop hS hγ0 hlam_pos hN_sub hlam_sub
          (p := pPos) (fun j ↦ by dsimp [pPos]; split_ifs with h; exacts [h, zero_lt_one])
          (fun j ↦ by dsimp [pPos]; split_ifs with h; exacts [hp1 (φ j), le_rfl])
          (hxp_top'.congr' (hp_ev.mono fun _ hj ↦ by simp only [pPos, hj, ↓reduceIte]))).congr'
          (hp_ev.mono fun _ hj ↦ by simp only [pPos, hj, ↓reduceIte])
      have hmem : ∀ᶠ j in atTop, (1 / (N (φ j) : ℝ)) ∈ Ioc 0 (Real.sqrt (N (φ j))) :=
        (hN_sub.eventually_ge_atTop 2).mono fun j hjN ↦
          ⟨div_pos zero_lt_one (by linarith), (div_le_one_of_le₀ (by linarith) (by linarith)).trans
            (Real.one_le_sqrt.mpr (by linarith))⟩
      linarith [hcr_lim_le _ hmem 0 h0]
    · have hxp_lim' : Tendsto (fun j ↦ (N (φ j) : ℝ) * p (φ j)) atTop (𝓝 x₀) := hxp_lim
      rcases eq_or_lt_of_le hx₀0 with rfl | hx₀_pos
      · let pPos : ℕ → ℝ := fun j ↦ if 0 < p (φ j) then p (φ j) else ((N (φ j) : ℝ) + 1)⁻¹ ^ 2
        have hpPos0 : ∀ j, 0 < pPos j := fun j ↦ by
          dsimp [pPos]; split_ifs with h
          exacts [h, pow_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (N (φ j) : ℝ) + 1)) 2]
        have hpPos1 : ∀ j, pPos j ≤ 1 := fun j ↦ by
          dsimp [pPos]; split_ifs with h
          exacts [hp1 (φ j), pow_le_one₀ (by positivity)
            (inv_le_one_iff₀.mpr (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) (N (φ j))])))]
        have hxpPos : Tendsto (fun j ↦ (N (φ j) : ℝ) * pPos j) atTop (𝓝 0) := by
          have haux : Tendsto (fun j ↦ (N (φ j) : ℝ) * ((N (φ j) : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
            refine squeeze_zero (fun _ ↦ by positivity) (fun j ↦ ?_)
              (tendsto_inv_atTop_zero.comp (hN_sub.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
            have hpos : 0 < (N (φ j) : ℝ) + 1 := by positivity
            rw [sq, ← mul_assoc]
            exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le)
              (mul_inv_le_one_of_le₀ (by linarith) hpos.le)
          refine squeeze_zero (fun j ↦ mul_nonneg (Nat.cast_nonneg _) (hpPos0 j).le)
            (fun j ↦ ?_) (by simpa only [add_zero] using hxp_lim'.add haux)
          dsimp [pPos]; split_ifs with h
          · exact le_add_of_nonneg_right (by positivity)
          · exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hp0 (φ j)))
        have h_lim_0 : Tendsto (fun j ↦ twoPointCRBound γ (n_s (φ j)) S (N (φ j))
            (Real.sqrt (N (φ j))) (p (φ j))) atTop (𝓝 0) := by
          refine squeeze_zero (fun j ↦ ?_) (fun j ↦ ?_)
            (tendsto_twoPointCRBound_zero_of_mul_tendsto_zero (γ := γ) (lam := lam)
              hγ0 hN_sub hlam_sub hpPos0 hpPos1 hxpPos)
          · rw [twoPointCRBound_def]
            exact div_nonneg (twoPointThresholdUpperBound_nonneg hγ0 (n_s (φ j)) S (N (φ j))
              (Real.sqrt_nonneg _) (hp0 (φ j)) (hp1 (φ j)))
              (twoPointProphetMax_nonneg γ (n_s (φ j)) S (N (φ j)) (Real.sqrt_nonneg _))
          · rcases eq_or_lt_of_le (hp0 (φ j)) with hp_zero | hp_pos
            · rw [← hp_zero, twoPointCRBound_zero, twoPointCRBound_def]
              exact div_nonneg (twoPointThresholdUpperBound_nonneg hγ0 (n_s (φ j)) S (N (φ j))
                (Real.sqrt_nonneg _) (hpPos0 j).le (hpPos1 j))
                (twoPointProphetMax_nonneg γ (n_s (φ j)) S (N (φ j)) (Real.sqrt_nonneg _))
            · simp only [pPos, hp_pos, ↓reduceIte, le_rfl]
        have hmem : ∀ᶠ j in atTop, Real.sqrt (N (φ j)) ∈ Ioc 0 (Real.sqrt (N (φ j))) :=
          (hN_sub.eventually_gt_atTop 0).mono fun _ hjN ↦ ⟨Real.sqrt_pos.mpr hjN, le_rfl⟩
        linarith [hcr_lim_le _ hmem 0 h_lim_0]
      · have hCS : 0 < normEffectiveHorizon γ lam' S := by
          rw [hC_eq]; exact normEffectiveHorizon_pos hS hγ0 hlam_pos
        rcases exists_asymptoticCRFun_le_genThresholdBound_add hγ0 hγ1 hlam'_nn hCS
            hx₀_pos (by linarith : 0 < ε / 2) with ⟨y₀, hy₀_pos, hy₀_le⟩
        have hA_eq : asymptoticCRFun γ lam' S x₀ y₀ = asymptoticCRFun γ lam S x₀ y₀ := by
          rw [asymptoticCRFun_def, asymptoticCRFun_def, hprob_eq, hC_eq]
        have hG_eq : genThresholdBound γ lam' S = genThresholdBound γ lam S := by
          rw [genThresholdBound_def, genThresholdBound_def, hprob_eq, hC_eq]
        rw [hA_eq, hG_eq] at hy₀_le
        have hp_ev : ∀ᶠ j in atTop, 0 < p (φ j) :=
          (hN_sub.eventually_gt_atTop 0).mp <| (hxp_lim'.eventually (lt_mem_nhds hx₀_pos)).mono
            fun _ hjxp hjN ↦ pos_of_mul_pos_right hjxp hjN.le
        let pPos : ℕ → ℝ := fun j ↦ if 0 < p (φ j) then p (φ j) else 1
        have hlim_cr : Tendsto (fun j ↦ twoPointCRBound γ (n_s (φ j)) S (N (φ j)) y₀ (p (φ j)))
            atTop (𝓝 (asymptoticCRFun γ lam S x₀ y₀)) :=
          (tendsto_twoPointCRBound_of_mul_tendsto hS hγ0 hlam_pos hN_sub hlam_sub (p := pPos)
            (fun j ↦ by dsimp [pPos]; split_ifs with h; exacts [h, zero_lt_one])
            (fun j ↦ by dsimp [pPos]; split_ifs with h; exacts [hp1 (φ j), le_rfl])
            (hxp_lim'.congr' (hp_ev.mono fun _ hj ↦ by simp only [pPos, hj, ↓reduceIte]))
            hx₀_pos hy₀_pos.le).congr' (hp_ev.mono fun _ hj ↦ by simp only [pPos, hj, ↓reduceIte])
        have hmem : ∀ᶠ j in atTop, y₀ ∈ Ioc 0 (Real.sqrt (N (φ j))) :=
          (hN_sub.eventually_ge_atTop (y₀ ^ 2)).mono fun _ hjN ↦
            ⟨hy₀_pos, Real.le_sqrt_of_sq_le hjN⟩
        linarith [hcr_lim_le _ hmem _ hlim_cr]

/-- Observed-reward tie-breaking corollary of `thm_upper_general`: any phase-scaled policy
`fun i ↦ stageDecay γ (n_s k) S i * α₁ k` realizing `p k` inherits `genThresholdBound`. -/
theorem thm_upper_general_tieBreak {γ lam : ℕ → ℝ} {S : ℕ} {N : ℕ → ℕ} {n_s : ℕ → ℕ → ℕ}
    {p : ℕ → ℝ} (hS : 0 < S) (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ 1)
    (hlam_pos : ∀ s < S, 0 < lam s) (hN_eq : ∀ k, N k = cumPhaseLen (n_s k) S)
    (hN : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop)
    (hlam : ∀ s < S, Tendsto (fun k ↦ (n_s k s : ℝ) / (N k : ℝ)) atTop (𝓝 (lam s)))
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) :
    ∃ y : ℕ → ℝ, (∀ k, 0 < y k) ∧ (∀ᶠ k in atTop, y k < (N k : ℝ)) ∧
      (let μ := fun k ↦ twoPointUniformMeasure (1 / (N k : ℝ) ^ 2)
       let E := twoPointCanonicalRareEvent
       let X := fun k ↦ twoPointDecayedReward γ (n_s k) S (N k) (y k) E
       (∀ᶠ k in atTop, ∃ α₁ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧
         (μ k).real (tieBreakAcceptEvent (twoPointBaseReward E (N k) (y k))
           twoPointCanonicalUnif (fun _ ↦ α₁) (fun _ ↦ θ) 0) = p k) ∧
       ∀ α₁ θ : ℕ → ℝ, (∀ᶠ k in atTop, θ k ∈ Icc (0 : ℝ) 1) →
         (∀ᶠ k in atTop, (μ k).real (tieBreakAcceptEvent (twoPointBaseReward E (N k) (y k))
           twoPointCanonicalUnif (fun _ ↦ α₁ k) (fun _ ↦ θ k) 0) = p k) →
         Filter.limsup (fun k ↦ competitiveRatio (μ k) (X k) (N k)
           (firstAcceptTime (tieBreakAcceptEvent (X k) twoPointCanonicalUnif
             (fun i ↦ stageDecay γ (n_s k) S i * α₁ k) (fun _ ↦ θ k)) (N k))) atTop ≤
           genThresholdBound γ lam S) := by
  obtain ⟨y, hy_pos, hy_lt, hex, hbound⟩ :=
    thm_upper_general hS hγ0 hγ1 hlam_pos hN_eq hN hlam hp0 hp1
  refine ⟨y, hy_pos, hy_lt, hex.mono fun _ ⟨α₁, θ, hθ, hp, _⟩ ↦ ⟨α₁, θ, hθ, hp⟩,
    fun α₁ θ hθ hprob ↦ ?_⟩
  let μ := fun k ↦ twoPointUniformMeasure (1 / (N k : ℝ) ^ 2)
  let E := twoPointCanonicalRareEvent
  let Y := fun k ↦ twoPointBaseReward E (N k) (y k)
  let X := fun k ↦ twoPointDecayedReward γ (n_s k) S (N k) (y k) E
  let A_base : ℕ → ℕ → Set (ℕ → Bool × ℝ) := fun k ↦
    tieBreakAcceptEvent (Y k) twoPointCanonicalUnif (fun _ ↦ α₁ k) (fun _ ↦ θ k)
  have hproc : ∀ᶠ k in atTop, IsTwoPointThresholdProcess (μ k) (N k) (p k) E (A_base k) := by
    filter_upwards [hN.eventually_ge_atTop 2, hy_lt, hθ, hprob] with k hkN hyn hkθ hkprob
    have hbase := isTwoPointThresholdProcess_tieBreak_canonical (by exact_mod_cast hkN)
      hyn (α₁ k) hkθ
    change IsTwoPointThresholdProcess (μ k) (N k) (p k) E (A_base k)
    rwa [← hkprob]
  have heq : (fun k ↦ competitiveRatio (μ k) (X k) (N k)
        (firstAcceptTime (tieBreakAcceptEvent (X k) twoPointCanonicalUnif
          (fun i ↦ stageDecay γ (n_s k) S i * α₁ k) (fun _ ↦ θ k)) (N k))) =
      (fun k ↦ competitiveRatio (μ k) (X k) (N k) (firstAcceptTime (A_base k) (N k))) := by
    ext k
    have hcr := competitiveRatio_tieBreakAcceptEvent_decayedReward_eq (μ k) hγ0 (n_s k) S
      (Y k) twoPointCanonicalUnif (α₁ k) (fun _ ↦ θ k)
    simpa only [← hN_eq k, X, twoPointDecayedReward_def, A_base, Y] using hcr
  rw [heq]; exact hbound A_base hproc

end Papers.arxiv_2606_30118
