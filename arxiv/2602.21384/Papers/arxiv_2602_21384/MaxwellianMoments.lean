module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Josef Málek, Ondřej
   Souček, Umberto Zerbinati, "A kinetic interpretation of thermomechanical restrictions of
   continua", arXiv:2602.21384 (v1), https://arxiv.org/abs/2602.21384. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21384.Defs
public import PaperLib.MeasureTheory.Integral.HomogeneousMoments

/-!
# Three-Dimensional Local Maxwellian Moment Evaluations

Closed-form integrability and moment evaluations of the three-dimensional local Maxwellian
distribution `localMaxwellian` across zeroth, first, second, and third peculiar-velocity orders,
together with equilibrium entropy, hard-sphere mean peculiar speed, and one-dimensional Gaussian
even/odd moment primitives (`arXiv:2602.21384v2`, Sections 2, 5.2, and 6.1).

## Main declarations

- `Papers.arxiv_2602_21384.gaussMoment1D`, `Papers.arxiv_2602_21384.gaussMoment1D_zero`,
  `Papers.arxiv_2602_21384.gaussMoment1D_two`, `Papers.arxiv_2602_21384.gaussMoment1D_four`,
  `Papers.arxiv_2602_21384.gaussMoment1D_six`,
  `Papers.arxiv_2602_21384.gaussMoment1D_eq_zero_of_odd`,
  `Papers.arxiv_2602_21384.integrable_fin3_sum`, `Papers.arxiv_2602_21384.integral_fin3_sum`.
- `Papers.arxiv_2602_21384.integrable_monomial_peculiar_localMaxwellian`,
  `Papers.arxiv_2602_21384.integral_monomial_peculiar_localMaxwellian`,
  `Papers.arxiv_2602_21384.integral_monomial_peculiar_localMaxwellian_eq_zero_of_odd`.
- `Papers.arxiv_2602_21384.integral_localMaxwellian`,
  `Papers.arxiv_2602_21384.integrable_localMaxwellian`,
  `Papers.arxiv_2602_21384.massDensity_localMaxwellian`,
  `Papers.arxiv_2602_21384.integral_peculiar_localMaxwellian`,
  `Papers.arxiv_2602_21384.momentumDensity_localMaxwellian`,
  `Papers.arxiv_2602_21384.bulkVelocity_localMaxwellian`,
  `Papers.arxiv_2602_21384.internalEnergyDensity_localMaxwellian`,
  `Papers.arxiv_2602_21384.specificInternalEnergy_localMaxwellian`,
  `Papers.arxiv_2602_21384.totalEnergyDensity_localMaxwellian`,
  `Papers.arxiv_2602_21384.integral_mul_norm_sq_localMaxwellian_ne`.
- `Papers.arxiv_2602_21384.cauchyStress_localMaxwellian`,
  `Papers.arxiv_2602_21384.heatFlux_localMaxwellian`,
  `Papers.arxiv_2602_21384.entropyDensity_localMaxwellian`,
  `Papers.arxiv_2602_21384.integral_peculiarSpeed_localMaxwellian`.

## Source correspondence

- `paper.tex` (`arXiv:2602.21384v2`), Remark 1
  (`\label{eq:matching_moments}`, `paper.tex:273–293`), Eq. `(9)` (`\label{eq:scalingT}`,
  `paper.tex:326`), Eq. `(36)` (`\label{eq:entropy0}`, `paper.tex:656–658`), and Selection
  Procedure 2 (`\label{selec:CE}`, `paper.tex:812–820`).

## Formalization Notes

- Remark 1 (`\label{eq:matching_moments}`, `paper.tex:273–293`): the third velocity-moment
  integrand writes $m \lvert \vec{v} \rvert^2$ without the factor $\frac{1}{2}$; for $m, \rho,
  e > 0$, `integral_mul_norm_sq_localMaxwellian_ne` proves $\int_{\mathbb{R}^3} m \lVert v
  \rVert^2 f^{(0)}(v)\,dv \neq \frac{1}{2} \rho \lVert u \rVert^2 + \rho e$, while
  `totalEnergyDensity_localMaxwellian` proves the repaired $\frac{1}{2}$-weighted identity.
-/

public section

namespace Papers.arxiv_2602_21384

open MeasureTheory Matrix Real
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### One-Dimensional Standard Gaussian Moments and Coordinate Factorization -/

/-- One-dimensional standard exponential-square moment
$M_n = \int_{-\infty}^{\infty} t^n e^{-\lvert t \rvert^2}\,dt$. -/
noncomputable def gaussMoment1D (n : ℕ) : ℝ :=
  ∫ t : ℝ, t ^ n * Real.exp (-|t| ^ (2 : ℝ))

theorem gaussMoment1D_def (n : ℕ) :
    gaussMoment1D n = ∫ t : ℝ, t ^ n * Real.exp (-|t| ^ (2 : ℝ)) := by rfl

/-- Vanishing of odd one-dimensional Gaussian moments $M_n = 0$. -/
theorem gaussMoment1D_eq_zero_of_odd {n : ℕ} (hn : Odd n) : gaussMoment1D n = 0 := by
  rw [gaussMoment1D_def]
  exact integral_pow_mul_exp_neg_rpow_abs_eq_zero_of_odd hn 2

/-- Zeroth one-dimensional Gaussian moment $M_0 = \sqrt{\pi}$. -/
@[simp]
theorem gaussMoment1D_zero : gaussMoment1D 0 = √Real.pi := by
  rw [gaussMoment1D_def, integral_pow_mul_exp_neg_rpow_abs_eq_of_even (by norm_num) Even.zero]
  norm_num [Real.Gamma_one_half_eq]

/-- First one-dimensional Gaussian moment $M_1 = 0$. -/
@[simp]
theorem gaussMoment1D_one : gaussMoment1D 1 = 0 :=
  gaussMoment1D_eq_zero_of_odd (by decide)

/-- Second one-dimensional Gaussian moment $M_2 = \sqrt{\pi} / 2$. -/
@[simp]
theorem gaussMoment1D_two : gaussMoment1D 2 = √Real.pi / 2 := by
  rw [gaussMoment1D_def,
    integral_pow_mul_exp_neg_rpow_abs_eq_of_even (by norm_num) (by decide : Even 2)]
  rw [show ((1 + (2 : ℕ) : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

/-- Third one-dimensional Gaussian moment $M_3 = 0$. -/
@[simp]
theorem gaussMoment1D_three : gaussMoment1D 3 = 0 :=
  gaussMoment1D_eq_zero_of_odd (by decide)

/-- Fourth one-dimensional Gaussian moment $M_4 = \frac{3}{4} \sqrt{\pi}$. -/
@[simp]
theorem gaussMoment1D_four : gaussMoment1D 4 = (3 / 4 : ℝ) * √Real.pi := by
  rw [gaussMoment1D_def,
    integral_pow_mul_exp_neg_rpow_abs_eq_of_even (by norm_num) (by decide : Even 4)]
  rw [show ((1 + (4 : ℕ) : ℝ) / 2) = (1 / 2 + 1) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

/-- Fifth one-dimensional Gaussian moment $M_5 = 0$. -/
@[simp]
theorem gaussMoment1D_five : gaussMoment1D 5 = 0 :=
  gaussMoment1D_eq_zero_of_odd (by decide)

/-- Sixth one-dimensional Gaussian moment $M_6 = \frac{15}{8} \sqrt{\pi}$. -/
@[simp]
theorem gaussMoment1D_six : gaussMoment1D 6 = (15 / 8 : ℝ) * √Real.pi := by
  rw [gaussMoment1D_def,
    integral_pow_mul_exp_neg_rpow_abs_eq_of_even (by norm_num) (by decide : Even 6)]
  rw [show ((1 + (6 : ℕ) : ℝ) / 2) = ((1 / 2 + 1) + 1) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma norm_sq_eq_lpNormPow_two (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ^ 2 = lpNormPow 2 w := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity),
    lpNormPow_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two]

private lemma integrable_monomial_exp_neg_norm_sq (k : Fin 3 → ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦ monomialEval k z * Real.exp (-‖z‖ ^ 2)) := by
  have h := (integrable_monomialEval_mul_exp_neg_iff_integrableOn (n := 3) (d := 2)
    (by norm_num) (isPositivelyHomogeneous_lpNormPow 2).isPositivelyHomogeneousOffZero
    (continuous_lpNormPow (by norm_num)).measurable (lpNormPow_nonneg 2)
    (lpNormPow_zero (by norm_num)) k).mpr
    ((continuous_monomialEval k).continuousOn.integrableOn_compact
      (isCompact_unitLpBall 3 (by norm_num)))
  exact h.congr (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [norm_sq_eq_lpNormPow_two])

private lemma integral_monomial_exp_neg_norm_sq (k : Fin 3 → ℕ) :
    (∫ z : EuclideanSpace ℝ (Fin 3), monomialEval k z * Real.exp (-‖z‖ ^ 2)) =
      ∏ i : Fin 3, gaussMoment1D (k i) := by
  have hcongr : (fun z : EuclideanSpace ℝ (Fin 3) ↦ monomialEval k z * Real.exp (-‖z‖ ^ 2)) =
      fun z ↦ monomialEval k z * Real.exp (-lpNormPow 2 z) := by
    ext z; rw [norm_sq_eq_lpNormPow_two]
  rw [hcongr, integral_monomialEval_mul_exp_neg_lpNormPow_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (gaussMoment1D_def (k i)).symm

/-- Algebraic identity $x^{-3/2} (\sqrt{x})^3 = 1$ for $x > 0$. -/
theorem rpow_neg_three_halves_mul_sqrt_cube {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) * (√x) ^ 3 = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hx.le,
    ← Real.rpow_add hx]
  norm_num

private lemma s_cube_mul_rpow_pi {e : ℝ} (he : 0 < e) :
    (√((4 / 3 : ℝ) * e)) ^ 3 * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ)) =
      Real.pi ^ (-(3 / 2 : ℝ)) := by
  set s : ℝ := √((4 / 3 : ℝ) * e)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = (4 / 3 : ℝ) * e := Real.sq_sqrt (by positivity)
  have h43 : (4 / 3 : ℝ) * Real.pi * e = Real.pi * s ^ 2 := by rw [hs2]; ring
  have hs3 : s ^ 3 = (s ^ 2) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
      show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [h43, Real.mul_rpow Real.pi_pos.le (by positivity), hs3, mul_comm, mul_assoc,
    ← Real.rpow_add (sq_pos_of_pos hs)]
  norm_num

/-- Integrability of a three-term coordinate sum on $\mathbb{R}^3$. -/
theorem integrable_fin3_sum {F : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : ∀ i : Fin 3, Integrable (F i)) :
    Integrable (fun v ↦ ∑ i : Fin 3, F i v) := by
  have hrew : (fun v ↦ ∑ i : Fin 3, F i v) = fun v ↦ (F 0 v + F 1 v) + F 2 v := by
    ext v; rw [Fin.sum_univ_three]
  rw [hrew]; exact ((hF 0).add (hF 1)).add (hF 2)

/-- Integral linearity for a three-term coordinate sum on $\mathbb{R}^3$. -/
theorem integral_fin3_sum {F : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : ∀ i : Fin 3, Integrable (F i)) :
    (∫ v, ∑ i : Fin 3, F i v) = ∑ i : Fin 3, ∫ v, F i v := by
  have hrew : (fun v ↦ ∑ i : Fin 3, F i v) = fun v ↦ (F 0 + F 1) v + F 2 v := by
    ext v; rw [Fin.sum_univ_three]; rfl
  rw [hrew, integral_add ((hF 0).add (hF 1)) (hF 2)]
  change (∫ a, F 0 a + F 1 a) + ∫ a, F 2 a = _
  rw [integral_add (hF 0) (hF 1), Fin.sum_univ_three]

/-- Integrability of any peculiar-velocity monomial against `localMaxwellian` for $e > 0$. -/
theorem integrable_monomial_peculiar_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      monomialEval k (v - u) * localMaxwellian m ρ u e v) := by
  set s : ℝ := √((4 / 3 : ℝ) * e)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = (4 / 3 : ℝ) * e := Real.sq_sqrt (by positivity)
  have hbase := integrable_monomial_exp_neg_norm_sq k
  have hcomp : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      monomialEval k (s⁻¹ • w) * Real.exp (-‖s⁻¹ • w‖ ^ 2)) := by
    simpa using hbase.comp_smul (inv_ne_zero hs.ne')
  have hshift : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      monomialEval k (s⁻¹ • (v - u)) * Real.exp (-‖s⁻¹ • (v - u)‖ ^ 2)) :=
    hcomp.comp_sub_right u
  set C : ℝ := (ρ / m) * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ)) *
    s ^ (∑ i : Fin 3, k i)
  refine (hshift.const_mul C).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hnorm : ‖s⁻¹ • (v - u)‖ ^ 2 = ‖v - u‖ ^ 2 / ((4 / 3 : ℝ) * e) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow, hs2]
    ring
  rw [monomialEval_smul, inv_pow, hnorm]
  dsimp [C]
  rw [localMaxwellian_apply]
  have hspow : s ^ (∑ i : Fin 3, k i) ≠ 0 := pow_ne_zero _ hs.ne'
  field_simp

/-- Master closed-form evaluation of $\int_{\mathbb{R}^3} (v - u)^k f^{(0)}(v)\,dv$ via
coordinatewise 1D Gaussian moments on $\mathbb{R}^3$. -/
theorem integral_monomial_peculiar_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℕ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), monomialEval k (v - u) * localMaxwellian m ρ u e v) =
      (ρ / m) * (Real.pi ^ (-(3 / 2 : ℝ))) *
        (√((4 / 3 : ℝ) * e)) ^ (∑ i : Fin 3, k i) *
        ∏ i : Fin 3, gaussMoment1D (k i) := by
  set s : ℝ := √((4 / 3 : ℝ) * e)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = (4 / 3 : ℝ) * e := Real.sq_sqrt (by positivity)
  rw [← integral_add_right_eq_self (fun w : EuclideanSpace ℝ (Fin 3) ↦
    monomialEval k (w - u) * localMaxwellian m ρ u e w) u]
  simp only [add_sub_cancel_right]
  have hsmul := (volume : Measure (EuclideanSpace ℝ (Fin 3))).integral_comp_smul
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ monomialEval k w * localMaxwellian m ρ u e (w + u)) s
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hs 3)), smul_eq_mul] at hsmul
  have hrew : (∫ w : EuclideanSpace ℝ (Fin 3),
        monomialEval k w * localMaxwellian m ρ u e (w + u)) =
      s ^ 3 * ∫ z : EuclideanSpace ℝ (Fin 3),
        monomialEval k (s • z) * localMaxwellian m ρ u e (s • z + u) := by
    have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs.ne'
    rw [hsmul]; field_simp
  change (∫ w : EuclideanSpace ℝ (Fin 3),
    monomialEval k w * localMaxwellian m ρ u e (w + u)) = _
  rw [hrew]
  have hpoint : (fun z : EuclideanSpace ℝ (Fin 3) ↦
        monomialEval k (s • z) * localMaxwellian m ρ u e (s • z + u)) =
      fun z ↦ ((ρ / m) * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ)) *
        s ^ (∑ i : Fin 3, k i)) * (monomialEval k z * Real.exp (-‖z‖ ^ 2)) := by
    ext z
    rw [monomialEval_smul, localMaxwellian_apply, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs, mul_pow, hs2]
    have hexp : -(4 / 3 * e * ‖z‖ ^ 2) / (4 / 3 * e) = -‖z‖ ^ 2 := by
      have he43 : (4 / 3 : ℝ) * e ≠ 0 := by positivity
      field_simp
    rw [hexp]; ring
  rw [hpoint, integral_const_mul, integral_monomial_exp_neg_norm_sq]
  have hrpow := s_cube_mul_rpow_pi he
  dsimp only [s] at hrpow ⊢
  linear_combination (ρ / m) * ((√((4 / 3 : ℝ) * e)) ^ (∑ i : Fin 3, k i)) *
    (∏ i : Fin 3, gaussMoment1D (k i)) * hrpow

/-- Vanishing of odd monomial moments $\int_{\mathbb{R}^3} (v - u)^k f^{(0)}(v)\,dv = 0$ whenever
some exponent $k_i$ is odd. -/
theorem integral_monomial_peculiar_localMaxwellian_eq_zero_of_odd {e : ℝ} (he : 0 < e)
    (m ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) {k : Fin 3 → ℕ} (hk : ∃ i : Fin 3, Odd (k i)) :
    (∫ v : EuclideanSpace ℝ (Fin 3), monomialEval k (v - u) * localMaxwellian m ρ u e v) = 0 := by
  rcases hk with ⟨i₀, hi₀⟩
  rw [integral_monomial_peculiar_localMaxwellian he,
    Finset.prod_eq_zero (Finset.mem_univ i₀) (gaussMoment1D_eq_zero_of_odd hi₀), mul_zero]

/-! ### Zeroth, First, Second, and Third Moments of `localMaxwellian` -/

/-- Zeroth velocity moment of `localMaxwellian`: $\int_{\mathbb{R}^3} f^{(0)}(v)\,dv = \rho / m$. -/
theorem integral_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (∫ v : EuclideanSpace ℝ (Fin 3), localMaxwellian m ρ u e v) = ρ / m := by
  have h := integral_monomial_peculiar_localMaxwellian he m ρ u 0
  have hlhs : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        monomialEval 0 (v - u) * localMaxwellian m ρ u e v) =
      localMaxwellian m ρ u e := by
    ext v; rw [monomialEval_zero_exp, one_mul]
  rw [hlhs] at h
  simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, mul_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, gaussMoment1D_zero] at h
  rw [h, mul_assoc, rpow_neg_three_halves_mul_sqrt_cube Real.pi_pos, mul_one]

/-- Integrability of `localMaxwellian` for $e > 0$. -/
theorem integrable_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : Integrable (localMaxwellian m ρ u e) :=
  (integrable_monomial_peculiar_localMaxwellian he m ρ u 0).congr
    (Filter.Eventually.of_forall fun v ↦ by dsimp only; rw [monomialEval_zero_exp, one_mul])

/-- Exact mass-density recovery $\int_{\mathbb{R}^3} m f^{(0)}(v)\,dv = \rho$ for $m \neq 0$ and
$e > 0$. -/
theorem massDensity_localMaxwellian {m e : ℝ} (hm : m ≠ 0) (he : 0 < e) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    massDensity m (localMaxwellian m ρ u e) = ρ := by
  rw [massDensity_apply, integral_const_mul, integral_localMaxwellian he, mul_div_cancel₀ _ hm]

private lemma monomial_single_one_eq (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    monomialEval (Pi.single i 1) w = w i := by
  rw [monomialEval_apply, Fin.prod_univ_three]
  fin_cases i <;> simp

private lemma monomial_single_two_eq (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    monomialEval (Pi.single i 2) w = w i * w i := by
  rw [monomialEval_apply, Fin.prod_univ_three]
  fin_cases i <;> simp [sq]

private lemma monomial_pair_one_eq (w : EuclideanSpace ℝ (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    monomialEval (Pi.single i 1 + Pi.single j 1) w = w i * w j := by
  rw [monomialEval_apply, Fin.prod_univ_three]
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

/-- Vanishing first peculiar moment $\int_{\mathbb{R}^3} (v - u) f^{(0)}(v)\,dv = 0$. -/
theorem integral_peculiar_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (∫ v : EuclideanSpace ℝ (Fin 3), localMaxwellian m ρ u e v • (v - u)) = 0 := by
  have hint : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      localMaxwellian m ρ u e v • (v - u)) := by
    rw [integrable_euclidean3_iff]
    intro i
    refine (integrable_monomial_peculiar_localMaxwellian he m ρ u (Pi.single i 1)).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [monomial_single_one_eq, PiLp.smul_apply, smul_eq_mul, mul_comm]
  ext i
  rw [integral_euclidean3_apply hint i, PiLp.zero_apply]
  have hmon : (fun v : EuclideanSpace ℝ (Fin 3) ↦ (localMaxwellian m ρ u e v • (v - u)) i) =
      fun v ↦ monomialEval (Pi.single i 1) (v - u) * localMaxwellian m ρ u e v := by
    ext v; rw [monomial_single_one_eq, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rw [hmon]
  exact integral_monomial_peculiar_localMaxwellian_eq_zero_of_odd he m ρ u ⟨i, by simp⟩

/-- Momentum density of `localMaxwellian`: $\int_{\mathbb{R}^3} m v f^{(0)}(v)\,dv = \rho u$. -/
theorem momentumDensity_localMaxwellian {m e : ℝ} (hm : m ≠ 0) (he : 0 < e) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    momentumDensity m (localMaxwellian m ρ u e) = ρ • u := by
  have hint_w : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (m * localMaxwellian m ρ u e v) • (v - u)) := by
    rw [integrable_euclidean3_iff]
    intro i
    refine ((integrable_monomial_peculiar_localMaxwellian he m ρ u (Pi.single i 1)).const_mul
      m).congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [monomial_single_one_eq, PiLp.smul_apply, smul_eq_mul]; ring
  have hint_u : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (m * localMaxwellian m ρ u e v) • u) :=
    ((integrable_localMaxwellian he m ρ u).const_mul m).smul_const u
  have hsplit : (fun v : EuclideanSpace ℝ (Fin 3) ↦ (m * localMaxwellian m ρ u e v) • v) =
      fun v ↦ (m * localMaxwellian m ρ u e v) • (v - u) +
        (m * localMaxwellian m ρ u e v) • u := by
    ext v i; simp [smul_eq_mul]; ring
  rw [momentumDensity_apply, hsplit, integral_add hint_w hint_u]
  have hw0 : (∫ v : EuclideanSpace ℝ (Fin 3), (m * localMaxwellian m ρ u e v) • (v - u)) = 0 := by
    have hsmul : (fun v : EuclideanSpace ℝ (Fin 3) ↦ (m * localMaxwellian m ρ u e v) • (v - u)) =
        fun v ↦ m • (localMaxwellian m ρ u e v • (v - u)) := by
      ext v i; simp [smul_eq_mul, mul_assoc]
    rw [hsmul, integral_smul, integral_peculiar_localMaxwellian he, smul_zero]
  rw [hw0, zero_add, integral_smul_const, integral_const_mul, integral_localMaxwellian he,
    mul_div_cancel₀ _ hm]

/-- Bulk velocity of `localMaxwellian`: `bulkVelocity m (localMaxwellian m ρ u e) = u`. -/
theorem bulkVelocity_localMaxwellian {m ρ e : ℝ} (hm : m ≠ 0) (hρ : ρ ≠ 0) (he : 0 < e)
    (u : EuclideanSpace ℝ (Fin 3)) :
    bulkVelocity m (localMaxwellian m ρ u e) = u := by
  rw [bulkVelocity_apply, massDensity_localMaxwellian hm he, momentumDensity_localMaxwellian hm he,
    inv_smul_smul₀ hρ]

/-- Coordinatewise second peculiar moment $\int_{\mathbb{R}^3} (v_i - u_i)(v_j - u_j) f^{(0)}(v)\,dv
= \frac{2}{3} \frac{\rho e}{m} \delta_{ij}$. -/
theorem integral_peculiar_mul_peculiar_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    (∫ v : EuclideanSpace ℝ (Fin 3), (v i - u i) * (v j - u j) * localMaxwellian m ρ u e v) =
      (2 / 3 : ℝ) * (ρ * e / m) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  by_cases hij : i = j
  · subst hij
    have hmon : (fun v : EuclideanSpace ℝ (Fin 3) ↦
          (v i - u i) * (v i - u i) * localMaxwellian m ρ u e v) =
        fun v ↦ monomialEval (Pi.single i 2) (v - u) * localMaxwellian m ρ u e v := by
      ext v; rw [monomial_single_two_eq, PiLp.sub_apply]
    rw [hmon, integral_monomial_peculiar_localMaxwellian he]
    have hsum : (∑ l : Fin 3, (Pi.single i 2 : Fin 3 → ℕ) l) = 2 := by
      fin_cases i <;> decide
    have hprod : (∏ l : Fin 3, gaussMoment1D ((Pi.single i 2 : Fin 3 → ℕ) l)) =
        (√Real.pi) ^ 3 / 2 := by
      fin_cases i <;> simp [Fin.prod_univ_three] <;> ring
    rw [hsum, hprod, Real.sq_sqrt (by positivity), Matrix.one_apply_eq]
    have hpi := rpow_neg_three_halves_mul_sqrt_cube Real.pi_pos
    linear_combination (2 / 3 : ℝ) * (ρ * e / m) * hpi
  · have hmon : (fun v : EuclideanSpace ℝ (Fin 3) ↦
          (v i - u i) * (v j - u j) * localMaxwellian m ρ u e v) =
        fun v ↦ monomialEval (Pi.single i 1 + Pi.single j 1) (v - u) *
          localMaxwellian m ρ u e v := by
      ext v; rw [monomial_pair_one_eq (v - u) hij, PiLp.sub_apply, PiLp.sub_apply]
    rw [hmon, integral_monomial_peculiar_localMaxwellian_eq_zero_of_odd he m ρ u
      ⟨i, by simp [hij]⟩, Matrix.one_apply_ne hij, mul_zero]

/-- Quadratic peculiar speed moment $\int_{\mathbb{R}^3} \lVert v - u \rVert^2 f^{(0)}(v)\,dv =
\frac{2 \rho e}{m}$. -/
theorem integral_norm_peculiar_sq_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) =
      2 * ρ * e / m := by
  have hsum : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) =
      fun v ↦ ∑ i : Fin 3, (v i - u i) * (v i - u i) * localMaxwellian m ρ u e v := by
    ext v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, sq]
  have hint : ∀ i : Fin 3, Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (v i - u i) * (v i - u i) * localMaxwellian m ρ u e v) := fun i ↦ by
    refine (integrable_monomial_peculiar_localMaxwellian he m ρ u (Pi.single i 2)).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [monomial_single_two_eq, PiLp.sub_apply]
  rw [hsum, integral_fin3_sum hint, Fin.sum_univ_three,
    integral_peculiar_mul_peculiar_localMaxwellian he m ρ u 0 0,
    integral_peculiar_mul_peculiar_localMaxwellian he m ρ u 1 1,
    integral_peculiar_mul_peculiar_localMaxwellian he m ρ u 2 2,
    Matrix.one_apply_eq, Matrix.one_apply_eq, Matrix.one_apply_eq]
  ring

/-- Integrability of $\lVert v - u \rVert^2 f^{(0)}(v)$ on $\mathbb{R}^3$. -/
theorem integrable_norm_peculiar_sq_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) := by
  have hsum : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) =
      fun v ↦ ∑ i : Fin 3, (v i - u i) * (v i - u i) * localMaxwellian m ρ u e v := by
    ext v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, sq]
  rw [hsum]
  refine integrable_fin3_sum fun i ↦ ?_
  refine (integrable_monomial_peculiar_localMaxwellian he m ρ u (Pi.single i 2)).congr
    (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [monomial_single_two_eq, PiLp.sub_apply]

/-- Internal energy density of `localMaxwellian`:
$\int_{\mathbb{R}^3} \frac{m}{2} \lVert v - u \rVert^2 f^{(0)}(v)\,dv = \rho e$. -/
theorem internalEnergyDensity_localMaxwellian {m e : ℝ} (hm : m ≠ 0) (he : 0 < e) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    internalEnergyDensity m u (localMaxwellian m ρ u e) = ρ * e := by
  have hrew : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        (m / 2) * ‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) =
      fun v ↦ (m / 2) * (‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) := by
    ext v; ring
  rw [internalEnergyDensity_apply, hrew, integral_const_mul,
    integral_norm_peculiar_sq_localMaxwellian he]
  field_simp

/-- Specific internal energy of `localMaxwellian`:
`specificInternalEnergy m (localMaxwellian m ρ u e) = e`. -/
theorem specificInternalEnergy_localMaxwellian {m ρ e : ℝ} (hm : m ≠ 0) (hρ : ρ ≠ 0) (he : 0 < e)
    (u : EuclideanSpace ℝ (Fin 3)) :
    specificInternalEnergy m (localMaxwellian m ρ u e) = e := by
  rw [specificInternalEnergy_apply, massDensity_localMaxwellian hm he,
    bulkVelocity_localMaxwellian hm hρ he, internalEnergyDensity_localMaxwellian hm he,
    inv_mul_cancel_left₀ hρ]

/-- Total kinetic + internal energy density of `localMaxwellian` (repaired third row of
`\label{eq:matching_moments}` with the $\frac{1}{2}$ factor):
$\int_{\mathbb{R}^3} \frac{1}{2} m \lVert v \rVert^2 f^{(0)}(v)\,dv =
\frac{1}{2} \rho \lVert u \rVert^2 + \rho e$. -/
theorem totalEnergyDensity_localMaxwellian {m e : ℝ} (hm : m ≠ 0) (he : 0 < e) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    totalEnergyDensity m (localMaxwellian m ρ u e) = (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 + ρ * e := by
  set g1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
    (1 / 2 : ℝ) * m * (‖v - u‖ ^ 2 * localMaxwellian m ρ u e v)
  set g2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
    m * ⟪v - u, u⟫_ℝ * localMaxwellian m ρ u e v
  set g3 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
    (1 / 2 : ℝ) * m * ‖u‖ ^ 2 * localMaxwellian m ρ u e v
  have hint1 : Integrable g1 :=
    (integrable_norm_peculiar_sq_localMaxwellian he m ρ u).const_mul ((1 / 2 : ℝ) * m)
  have hint2_term : ∀ i : Fin 3, Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (m * u i) * (monomialEval (Pi.single i 1) (v - u) * localMaxwellian m ρ u e v)) :=
    fun i ↦ (integrable_monomial_peculiar_localMaxwellian he m ρ u (Pi.single i 1)).const_mul
      (m * u i)
  have hg2_sum : g2 = fun v ↦ ∑ i : Fin 3,
      (m * u i) * (monomialEval (Pi.single i 1) (v - u) * localMaxwellian m ρ u e v) := by
    ext v
    dsimp only [g2]
    rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [monomial_single_one_eq (v - u) i]
    change m * (u.ofLp i * (v - u).ofLp i) * localMaxwellian m ρ u e v =
      m * u.ofLp i * ((v - u).ofLp i * localMaxwellian m ρ u e v)
    ring
  have hint2 : Integrable g2 := by rw [hg2_sum]; exact integrable_fin3_sum hint2_term
  have hint3 : Integrable g3 :=
    (integrable_localMaxwellian he m ρ u).const_mul ((1 / 2 : ℝ) * m * ‖u‖ ^ 2)
  have hdecomp : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * localMaxwellian m ρ u e v) =
      fun v ↦ (g1 + g2) v + g3 v := by
    ext v
    have hv : v = (v - u) + u := (sub_add_cancel v u).symm
    have hnsq : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * ⟪v - u, u⟫_ℝ + ‖u‖ ^ 2 := by
      conv_lhs => rw [hv]
      rw [norm_add_sq_real]
    change (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * localMaxwellian m ρ u e v =
      (g1 v + g2 v) + g3 v
    dsimp [g1, g2, g3]; rw [hnsq]; ring
  have hwu0 : ∫ v, g2 v = 0 := by
    rw [hg2_sum, integral_fin3_sum hint2_term]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul,
      integral_monomial_peculiar_localMaxwellian_eq_zero_of_odd he m ρ u ⟨i, by simp⟩, mul_zero]
  rw [totalEnergyDensity_apply, hdecomp, integral_add (hint1.add hint2) hint3]
  change (∫ a, g1 a + g2 a) + ∫ a, g3 a = _
  rw [integral_add hint1 hint2, hwu0, add_zero]
  dsimp [g1, g3]
  rw [integral_const_mul, integral_const_mul, integral_norm_peculiar_sq_localMaxwellian he,
    integral_localMaxwellian he]
  field_simp; ring

/-- Counterexample for Remark 1 (`\label{eq:matching_moments}`, `paper.tex:273–293`): for all
$m > 0$, $\rho > 0$, and $e > 0$, the un-halved moment $\int_{\mathbb{R}^3} m \lVert v \rVert^2
f^{(0)}(v)\,dv$ equals $\rho \lVert u \rVert^2 + 2 \rho e$ and is strictly unequal to
$\frac{1}{2} \rho \lVert u \rVert^2 + \rho e$. -/
theorem integral_mul_norm_sq_localMaxwellian_ne {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (he : 0 < e) (u : EuclideanSpace ℝ (Fin 3)) :
    (∫ v : EuclideanSpace ℝ (Fin 3), m * ‖v‖ ^ 2 * localMaxwellian m ρ u e v) ≠
      (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 + ρ * e := by
  have h2 : (∫ v : EuclideanSpace ℝ (Fin 3), m * ‖v‖ ^ 2 * localMaxwellian m ρ u e v) =
      2 * totalEnergyDensity m (localMaxwellian m ρ u e) := by
    rw [totalEnergyDensity_apply, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)
  rw [h2, totalEnergyDensity_localMaxwellian hm.ne' he]
  have hpos : 0 < ρ * e := mul_pos hρ he
  have hu : 0 ≤ ρ * ‖u‖ ^ 2 := mul_nonneg hρ.le (sq_nonneg _)
  linarith

/-- Equilibrium Cauchy stress tensor of `localMaxwellian`:
$\mathbb{T}^{(0)} = -\frac{2}{3} \rho e \mathbb{I}$. -/
theorem cauchyStress_localMaxwellian {m e : ℝ} (hm : m ≠ 0) (he : 0 < e) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    cauchyStress m u (localMaxwellian m ρ u e) =
      (-((2 / 3 : ℝ) * ρ * e)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  rw [cauchyStress_apply, Matrix.smul_apply, smul_eq_mul]
  have hrew : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        m * (v i - u i) * (v j - u j) * localMaxwellian m ρ u e v) =
      fun v ↦ m * ((v i - u i) * (v j - u j) * localMaxwellian m ρ u e v) := by
    ext v; ring
  rw [hrew, integral_const_mul, integral_peculiar_mul_peculiar_localMaxwellian he]
  field_simp

private lemma monomial_two_add_one_eq (w : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    monomialEval (Pi.single j 2 + Pi.single i 1) w = w j ^ 2 * w i := by
  rw [monomialEval_apply, Fin.prod_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Equilibrium heat flux vector of `localMaxwellian` vanishes by odd symmetry:
$\vec{Q}^{(0)} = 0$. -/
theorem heatFlux_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    heatFlux m u (localMaxwellian m ρ u e) = 0 := by
  have hterm : ∀ i j : Fin 3, Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ((1 / 2 : ℝ) * m) * (monomialEval (Pi.single j 2 + Pi.single i 1) (v - u) *
        localMaxwellian m ρ u e v)) := fun i j ↦
    (integrable_monomial_peculiar_localMaxwellian he m ρ u
      (Pi.single j 2 + Pi.single i 1)).const_mul ((1 / 2 : ℝ) * m)
  have hcoord : ∀ i : Fin 3,
      (fun v : EuclideanSpace ℝ (Fin 3) ↦
        (((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) • (v - u)) i) =
      fun v ↦ ∑ j : Fin 3, ((1 / 2 : ℝ) * m) *
        (monomialEval (Pi.single j 2 + Pi.single i 1) (v - u) *
          localMaxwellian m ρ u e v) := fun i ↦ by
    ext v
    rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by positivity)]
    have hlhs : (1 / 2 : ℝ) * m * (∑ j : Fin 3, ‖(v - u) j‖ ^ 2) *
          localMaxwellian m ρ u e v * (v - u) i =
        ∑ j : Fin 3, ((1 / 2 : ℝ) * m) * (‖(v - u) j‖ ^ 2 * (v - u) i *
          localMaxwellian m ρ u e v) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, monomial_two_add_one_eq]
  have hint : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) • (v - u)) := by
    rw [integrable_euclidean3_iff]
    intro i; rw [hcoord i]; exact integrable_fin3_sum (hterm i)
  ext i
  rw [heatFlux_apply, integral_euclidean3_apply hint i, PiLp.zero_apply, hcoord i,
    integral_fin3_sum (hterm i)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hodd : Odd ((Pi.single j 2 + Pi.single i 1 : Fin 3 → ℕ) i) := by
    by_cases hji : j = i
    · subst hji; simp only [Pi.add_apply, Pi.single_eq_same, Nat.reduceAdd]; decide
    · simp [hji]
  rw [integral_const_mul,
    integral_monomial_peculiar_localMaxwellian_eq_zero_of_odd he m ρ u ⟨i, hodd⟩, mul_zero]

/-- Equilibrium Boltzmann entropy density of `localMaxwellian` (`\label{eq:entropy0}`,
`paper.tex:656–658`):
$\rho \eta^{(0)} = R_s \rho \left[\frac{3}{2} \log\!\left(\frac{2}{3} e \rho^{-2/3}\right) +
\left(\frac{3}{2}(\log(2\pi) + 1) + \log m\right)\right]$. -/
theorem entropyDensity_localMaxwellian {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e)
    (kB : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    entropyDensity kB (localMaxwellian m ρ u e) =
      specificGasConstant kB m * ρ *
        ((3 / 2 : ℝ) * Real.log ((2 / 3 : ℝ) * e * ρ ^ (-(2 / 3 : ℝ))) +
          ((3 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) + Real.log m)) := by
  set γ : ℝ := Real.log (ρ / m) - (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e)
  have hint_f0 : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (kB * γ) * localMaxwellian m ρ u e v) :=
    (integrable_localMaxwellian he m ρ u).const_mul (kB * γ)
  have hint_w2 : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (kB / ((4 / 3 : ℝ) * e)) * (‖v - u‖ ^ 2 * localMaxwellian m ρ u e v)) :=
    (integrable_norm_peculiar_sq_localMaxwellian he m ρ u).const_mul (kB / ((4 / 3 : ℝ) * e))
  have hpoint : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        kB * Real.log (localMaxwellian m ρ u e v) * localMaxwellian m ρ u e v) =
      fun v ↦ (kB * γ) * localMaxwellian m ρ u e v -
        (kB / ((4 / 3 : ℝ) * e)) * (‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) := by
    ext v; rw [log_localMaxwellian hm hρ he]; dsimp [γ]; ring
  rw [entropyDensity_apply, hpoint, integral_sub hint_f0 hint_w2, integral_const_mul,
    integral_const_mul, integral_localMaxwellian he, integral_norm_peculiar_sq_localMaxwellian he,
    specificGasConstant_apply]
  have hlog1 : Real.log (ρ / m) = Real.log ρ - Real.log m := Real.log_div hρ.ne' hm.ne'
  have hlog2 : Real.log ((4 / 3 : ℝ) * Real.pi * e) =
      Real.log (2 * Real.pi) + Real.log ((2 / 3 : ℝ) * e) := by
    rw [show (4 / 3 : ℝ) * Real.pi * e = (2 * Real.pi) * ((2 / 3 : ℝ) * e) by ring,
      Real.log_mul (by positivity) (by positivity)]
  have hlog3 : Real.log ((2 / 3 : ℝ) * e * ρ ^ (-(2 / 3 : ℝ))) =
      Real.log ((2 / 3 : ℝ) * e) - (2 / 3 : ℝ) * Real.log ρ := by
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hρ _).ne', Real.log_rpow hρ]; ring
  dsimp [γ]
  rw [hlog1, hlog2, hlog3]
  have hm0 : m ≠ 0 := hm.ne'
  have he0 : e ≠ 0 := he.ne'
  field_simp; ring

/-- Hard-sphere mean peculiar speed moment (`\label{eq:scalingT}`, `paper.tex:326`):
$\int_{\mathbb{R}^3} \lVert v - u \rVert f^{(0)}(v)\,dv =
\left(\frac{\pi^{-3/2}}{m} \sqrt{\frac{4}{3}} \int_{\mathbb{R}^3} \lVert z \rVert e^{-\lVert z
\rVert^2}\,dz\right) \rho \sqrt{e}$. -/
theorem integral_peculiarSpeed_localMaxwellian {m e : ℝ} (hm : 0 < m) (he : 0 < e) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v - u‖ * localMaxwellian m ρ u e v) =
      (Real.pi ^ (-(3 / 2 : ℝ)) * √(4 / 3 : ℝ) / m *
        ∫ z : EuclideanSpace ℝ (Fin 3), ‖z‖ * Real.exp (-‖z‖ ^ 2)) * (ρ * √e) := by
  set s : ℝ := √((4 / 3 : ℝ) * e)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = (4 / 3 : ℝ) * e := Real.sq_sqrt (by positivity)
  rw [← integral_add_right_eq_self (fun v : EuclideanSpace ℝ (Fin 3) ↦
    ‖v - u‖ * localMaxwellian m ρ u e v) u]
  simp only [add_sub_cancel_right]
  have hsmul := (volume : Measure (EuclideanSpace ℝ (Fin 3))).integral_comp_smul
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ * localMaxwellian m ρ u e (w + u)) s
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hs 3)), smul_eq_mul] at hsmul
  have hrew : (∫ w : EuclideanSpace ℝ (Fin 3), ‖w‖ * localMaxwellian m ρ u e (w + u)) =
      s ^ 3 * ∫ z : EuclideanSpace ℝ (Fin 3),
        ‖s • z‖ * localMaxwellian m ρ u e (s • z + u) := by
    have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs.ne'
    rw [hsmul]; field_simp
  change (∫ w : EuclideanSpace ℝ (Fin 3), ‖w‖ * localMaxwellian m ρ u e (w + u)) = _
  rw [hrew]
  have hpoint : (fun z : EuclideanSpace ℝ (Fin 3) ↦
        ‖s • z‖ * localMaxwellian m ρ u e (s • z + u)) =
      fun z ↦ ((ρ / m) * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ)) * s) *
        (‖z‖ * Real.exp (-‖z‖ ^ 2)) := by
    ext z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, localMaxwellian_apply, add_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, hs2]
    have hexp : -(4 / 3 * e * ‖z‖ ^ 2) / (4 / 3 * e) = -‖z‖ ^ 2 := by
      have he43 : (4 / 3 : ℝ) * e ≠ 0 := by positivity
      field_simp
    rw [hexp]; ring
  rw [hpoint, integral_const_mul]
  have hs_split : s = √(4 / 3 : ℝ) * √e := Real.sqrt_mul (by positivity) e
  have hrpow := s_cube_mul_rpow_pi he
  dsimp only [s] at hrpow hs_split ⊢
  have hm0 : m ≠ 0 := hm.ne'
  calc
    (√((4 / 3 : ℝ) * e)) ^ 3 *
        (((ρ / m) * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ)) * √((4 / 3 : ℝ) * e)) *
          ∫ z : EuclideanSpace ℝ (Fin 3), ‖z‖ * Real.exp (-‖z‖ ^ 2))
      = ((√((4 / 3 : ℝ) * e)) ^ 3 * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ))) *
          ((ρ / m) * √((4 / 3 : ℝ) * e) *
            ∫ z : EuclideanSpace ℝ (Fin 3), ‖z‖ * Real.exp (-‖z‖ ^ 2)) := by ring
    _ = Real.pi ^ (-(3 / 2 : ℝ)) *
          ((ρ / m) * (√(4 / 3 : ℝ) * √e) *
            ∫ z : EuclideanSpace ℝ (Fin 3), ‖z‖ * Real.exp (-‖z‖ ^ 2)) := by rw [hrpow, hs_split]
    _ = (Real.pi ^ (-(3 / 2 : ℝ)) * √(4 / 3 : ℝ) / m *
          ∫ z : EuclideanSpace ℝ (Fin 3), ‖z‖ * Real.exp (-‖z‖ ^ 2)) * (ρ * √e) := by
          field_simp

end Papers.arxiv_2602_21384
