module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Le Lan, "Series for $1/\pi$ arising
   from Cauchy product", arXiv:2604.03327, https://arxiv.org/abs/2604.03327. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03327.Defs
public import Papers.arxiv_2604_03327.LemmaOne
public import Papers.arxiv_2604_03327.HypergeomTransformations
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Unconditional Evaluation of Guillera's Ramanujan-Type Series (Lemma 2)

Proves Lemma 2 (Eq. (2.2), Section 2 of Roman Le Lan, *Series for $1/\pi$ arising from
Cauchy product*, `arXiv:2604.03327`) unconditionally under standard Lean axioms:
$$\sum_{k=0}^\infty \left(\frac{6k}{3\sqrt{3}} + \frac{1}{3\sqrt{3}}\right)
  \frac{\left(\frac{1}{2}\right)_k \left(\frac{1}{3}\right)_k \left(\frac{2}{3}\right)_k}{2^k k!^3}
  = \frac{1}{\pi}.$$

## Proof overview

1. **Wronskian identity for ${}_2F_1(\tfrac{1}{3}, \tfrac{2}{3}; 1; w)$**: for
   $G(w) = {}_2F_1(\tfrac{1}{3}, \tfrac{2}{3}; 1; w)$, both $G(w)$ and $G(1 - w)$ solve
   $w(1 - w)y'' + (1 - 2w)y' - \tfrac{2}{9}y = 0$ on $(0, 1)$, so the Abel Wronskian
   $W_G(w) = w(1 - w)\bigl(G(w)G'(1 - w) + G(1 - w)G'(w)\bigr)$ is constant on $(0, 1)$ and equals
   $W_G(\tfrac{1}{2}) = \frac{\sqrt{3}}{2\pi}$ by Euler's Beta integral and Gamma reflection.
2. **Singular modulus $k_6 = (2 - \sqrt{3})(\sqrt{3} - \sqrt{2})$**: evaluating and
   differentiating Gauss's quadratic transformation at $w_0 = \frac{2 - \sqrt{2}}{4}$, Ramanujan's
   cubic transformation at $p_0 = \frac{2 + 3\sqrt{2} - 2\sqrt{3} - \sqrt{6}}{2}$ and
   $\tilde{p}_0 = \frac{1 - p_0}{1 + 2p_0}$, and Landen's quadratic transformation at $k_6$ yields
   $G(1 - w_0) = \sqrt{2}\,G(w_0)$ and $G'(1 - w_0) = \sqrt{2}\,G'(w_0) + \frac{4}{3}G(w_0)$.
   Substituting into $W_G(w_0) = \frac{\sqrt{3}}{2\pi}$ gives
   $$H(\tfrac{1}{2})^2 + 6 H(\tfrac{1}{2}) H'(\tfrac{1}{2}) = \frac{3\sqrt{3}}{\pi},
   \qquad H(z) = {}_2F_1(\tfrac{1}{6}, \tfrac{1}{3}; 1; z).$$
3. **Cauchy product and Lemma 1**: expanding $H(\tfrac{1}{2})^2$ and
   $H(\tfrac{1}{2})H'(\tfrac{1}{2})$ via the Cauchy product identifies the $n$-th coefficient
   with `diagonalBinomCoeff n` and hence, by Lemma 1 (`lemma_one_real`) and
   `central_binom_div_108_pow_eq_pochhammer`, with Guillera's hypergeometric summand.

## Main declarations

* `Papers.arxiv_2604_03327.hypergeom_one_sixth_one_third_half_identity`
* `Papers.arxiv_2604_03327.guillera_ramanujan_series`
* `Papers.arxiv_2604_03327.guillera_ramanujan_tsum`

## Source correspondence

* Lemma 2, Eq. (2.2) (Section 2 of `arXiv:2604.03327v2`):
  `Papers.arxiv_2604_03327.guillera_ramanujan_series`,
  `Papers.arxiv_2604_03327.guillera_ramanujan_tsum`.
-/

@[expose] public section

namespace Papers.arxiv_2604_03327

open Filter Finset MeasureTheory Polynomial Topology
open scoped Nat

noncomputable section

/-! ### Wronskian Identity for ${}_2F_1(1/3, 2/3; 1; w)$ on $(0, 1)$ -/

private lemma beta_integral_one_third_one_third :
    ∫ t in (0 : ℝ)..1, t ^ (-(2 / 3 : ℝ)) * (1 - t) ^ (-(2 / 3 : ℝ)) =
      Real.Gamma (1 / 3) ^ 2 / Real.Gamma (2 / 3) := by
  have h := Real.ordinaryHypergeometric_eq_euler_integral (a := 1 / 3) (b := 1 / 3)
    (c := 2 / 3) (by norm_num) (by norm_num) (x := 0) (by norm_num)
  rw [ordinaryHypergeometric_zero] at h
  have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hint :
      ∫ t in (0 : ℝ)..1, t ^ ((1 / 3 : ℝ) - 1) * (1 - t) ^ ((2 / 3 : ℝ) - 1 / 3 - 1) *
        (1 - 0 * t) ^ (-(1 / 3 : ℝ)) =
      ∫ t in (0 : ℝ)..1, t ^ (-(2 / 3 : ℝ)) * (1 - t) ^ (-(2 / 3 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    have h0 : (1 - (0 : ℝ) * t) ^ (-(1 / 3 : ℝ)) = 1 := by simp
    rw [h0, mul_one]
    congr 1
    · congr 1; norm_num
    · congr 1; norm_num
  rw [hint, show (2 / 3 : ℝ) - 1 / 3 = 1 / 3 by norm_num] at h
  have hmul :=
    congrArg (fun x ↦ (Real.Gamma (1 / 3) * Real.Gamma (1 / 3)) / Real.Gamma (2 / 3) * x) h
  field_simp [hG1, hG2] at hmul ⊢
  linarith

private lemma beta_integral_two_thirds_two_thirds :
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 3 : ℝ)) * (1 - t) ^ (-(1 / 3 : ℝ)) =
      Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3) := by
  have h := Real.ordinaryHypergeometric_eq_euler_integral (a := 2 / 3) (b := 2 / 3)
    (c := 4 / 3) (by norm_num) (by norm_num) (x := 0) (by norm_num)
  rw [ordinaryHypergeometric_zero] at h
  have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG4 : Real.Gamma (4 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hint :
      ∫ t in (0 : ℝ)..1, t ^ ((2 / 3 : ℝ) - 1) * (1 - t) ^ ((4 / 3 : ℝ) - 2 / 3 - 1) *
        (1 - 0 * t) ^ (-(2 / 3 : ℝ)) =
      ∫ t in (0 : ℝ)..1, t ^ (-(1 / 3 : ℝ)) * (1 - t) ^ (-(1 / 3 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    have h0 : (1 - (0 : ℝ) * t) ^ (-(2 / 3 : ℝ)) = 1 := by simp
    rw [h0, mul_one]
    congr 1
    · congr 1; norm_num
    · congr 1; norm_num
  rw [hint, show (4 / 3 : ℝ) - 2 / 3 = 2 / 3 by norm_num] at h
  have hmul :=
    congrArg (fun x ↦ (Real.Gamma (2 / 3) * Real.Gamma (2 / 3)) / Real.Gamma (4 / 3) * x) h
  field_simp [hG2, hG4] at hmul ⊢
  linarith

private lemma gamma_one_third_mul_two_thirds :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring,
    Real.sin_pi_div_three] at h
  have hsq3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [h]
  field_simp [hsq3]

/-- Exact evaluation of `G(1/2) = ₂F₁(1/3, 2/3; 1; 1/2)`. -/
private lemma hypergeom_one_third_two_thirds_half :
    ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1 (1 / 2) =
      (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.Gamma (1 / 3) / Real.Gamma (2 / 3) ^ 2 := by
  rw [Real.ordinaryHypergeometric_eq_euler_integral (a := 1 / 3) (b := 2 / 3) (c := 1)
    (by norm_num) (by norm_num) (x := 1 / 2) (by norm_num),
    Real.Gamma_one, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
  have himg : (fun t : ℝ ↦ (1 - t) ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, h⟩ ↦ h ▸ ⟨sq_pos_of_pos (sub_pos.mpr ht1), by nlinarith⟩,
      fun ⟨hs0, hs1⟩ ↦ ⟨1 - Real.sqrt s, ⟨by
        have : Real.sqrt s < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hs1)
        linarith, sub_lt_self 1 (Real.sqrt_pos.mpr hs0)⟩, ?_⟩⟩
    have hsub : 1 - (1 - Real.sqrt s) = Real.sqrt s := by ring
    rw [hsub, Real.sq_sqrt hs0.le]
  have hint_eq :
      ∫ t in (0 : ℝ)..1, t ^ ((1 / 3 : ℝ) - 1) * (1 - t) ^ ((2 / 3 : ℝ) - 1) *
        (1 - (1 / 2 : ℝ) * t) ^ (-(2 / 3 : ℝ)) =
      (2 : ℝ) ^ (-(1 / 3 : ℝ)) *
        ∫ s in (0 : ℝ)..1, s ^ (-(2 / 3 : ℝ)) * (1 - s) ^ (-(2 / 3 : ℝ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    conv_rhs => rw [← himg]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - t)) t := by
          have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
            ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
          exact (h1.pow 2).congr_deriv (by ring)
        exact hd.hasDerivWithinAt)
      (fun a ha b hb hab ↦ by nlinarith [ha.1, ha.2, hb.1, hb.2])]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have h1s : 0 < 1 - (1 - t) ^ 2 := by nlinarith
    rw [abs_of_neg (by linarith : -2 * (1 - t) < 0),
      show -(-2 * (1 - t)) = 2 * (1 - t) by ring, smul_eq_mul,
      show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num,
      show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num,
      show 1 - (1 / 2 : ℝ) * t = (1 / 2 : ℝ) * (t * (2 - t)) * t⁻¹ by field_simp [ht0.ne'],
      show t * (2 - t) = 1 - (1 - t) ^ 2 by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr ht0.le),
      Real.mul_rpow (by norm_num) h1s.le,
      Real.inv_rpow ht0.le, Real.rpow_neg ht0.le, inv_inv,
      ← Real.rpow_natCast (1 - t) 2, ← Real.rpow_mul ht1.le]
    have ht_pow : t ^ (-(2 / 3 : ℝ)) * t ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add ht0]; norm_num
    have h1t_pow : (1 - t) ^ (-(1 / 3 : ℝ)) = ((1 - t) ^ ((2 : ℕ) * (-(2 / 3 : ℝ)))) * (1 - t) := by
      have h1 : ((1 - t) ^ ((2 : ℕ) * (-(2 / 3 : ℝ)))) * (1 - t) =
          ((1 - t) ^ ((2 : ℕ) * (-(2 / 3 : ℝ)))) * (1 - t) ^ (1 : ℝ) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add ht1]; congr 1; norm_num
    have h2_rhs : (1 / 2 : ℝ) ^ (-(2 / 3 : ℝ)) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv]
    have h2_pow : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * 2 = (1 / 2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [h2_rhs]
      have h1 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * 2 = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; norm_num
    calc
      _ = (t ^ (-(2 / 3 : ℝ)) * t ^ (2 / 3 : ℝ)) *
            ((1 - t) ^ ((2 : ℕ) * (-(2 / 3 : ℝ))) * (1 - t)) *
            ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * 2) * (1 - (1 - t) ^ (2 : ℕ)) ^ (-(2 / 3 : ℝ)) := by
          rw [Real.rpow_neg ht0.le, Real.rpow_natCast (1 - t) 2, ← h1t_pow, ← h2_pow]; ring
      _ = _ := by rw [ht_pow, Real.rpow_natCast (1 - t) 2]; ring
  rw [hint_eq, beta_integral_one_third_one_third]
  have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hG1, hG2]

/-- Exact evaluation of `G'(1/2)` for `G(w) = ₂F₁(1/3, 2/3; 1; w)`. -/
private lemma deriv_hypergeom_one_third_two_thirds_half :
    deriv (ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1) (1 / 2) =
      (2 : ℝ) ^ (4 / 3 : ℝ) * Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2 := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  rw [deriv_ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) hc (by norm_num),
    show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num, show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num,
    show (1 : ℝ) + 1 = 2 by norm_num,
    Real.ordinaryHypergeometric_eq_euler_integral (a := 4 / 3) (b := 5 / 3) (c := 2)
      (by norm_num) (by norm_num) (x := 1 / 2) (by norm_num),
    Real.Gamma_two,
    show Real.Gamma (4 / 3 : ℝ) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) by
      rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)],
    show (2 : ℝ) - 4 / 3 = 2 / 3 by norm_num]
  have himg1 : (fun u : ℝ ↦ 2 * u / (1 + u)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨u, ⟨hu0, hu1⟩, h⟩ ↦
        h ▸ ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩,
      fun ⟨ht0, ht1⟩ ↦
        ⟨t / (2 - t), ⟨div_pos ht0 (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩, ?_⟩⟩
    field_simp [show (2 : ℝ) - t ≠ 0 by linarith]
    ring
  have hint1 :
      ∫ t in (0 : ℝ)..1, t ^ ((4 / 3 : ℝ) - 1) * (1 - t) ^ ((2 / 3 : ℝ) - 1) *
        (1 - (1 / 2 : ℝ) * t) ^ (-(5 / 3 : ℝ)) =
      (2 : ℝ) ^ (4 / 3 : ℝ) *
        ∫ u in (0 : ℝ)..1, u ^ (1 / 3 : ℝ) * (1 - u ^ 2) ^ (-(1 / 3 : ℝ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    conv_lhs => rw [← himg1]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ by
        have h1u : 1 + u ≠ 0 := by linarith [hu.1]
        have hd : HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x)) (2 / (1 + u) ^ 2) u := by
          have hden : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u :=
            ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).congr_deriv (by ring)
          refine (((hasDerivAt_id' u).const_mul 2).div hden h1u).congr_deriv ?_
          field_simp [h1u]; ring
        exact hd.hasDerivWithinAt)
      (fun a ha b hb hab ↦ by
        have h1a : 1 + a ≠ 0 := by linarith [ha.1]
        have h1b : 1 + b ≠ 0 := by linarith [hb.1]
        field_simp [h1a, h1b] at hab
        linarith)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have h1u : 0 < 1 + u := by linarith
    rw [abs_of_pos (by positivity : 0 < 2 / (1 + u) ^ 2), smul_eq_mul,
      show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num,
      show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num,
      show 1 - 2 * u / (1 + u) = (1 - u) / (1 + u) by field_simp [h1u.ne']; ring,
      show 1 - (1 / 2 : ℝ) * (2 * u / (1 + u)) = (1 + u)⁻¹ by field_simp [h1u.ne']; ring,
      Real.div_rpow (by positivity) h1u.le,
      Real.mul_rpow (by norm_num) hu0.le,
      Real.div_rpow hu1.le h1u.le,
      Real.inv_rpow h1u.le, Real.rpow_neg h1u.le,
      show 1 - u ^ 2 = (1 - u) * (1 + u) by ring,
      Real.mul_rpow hu1.le h1u.le]
    have h1u_53 : ((1 + u) ^ (-(5 / 3 : ℝ)))⁻¹ = (1 + u) ^ (5 / 3 : ℝ) := by
      rw [Real.rpow_neg h1u.le, inv_inv]
    have h1u_pow : ((1 + u) ^ (1 / 3 : ℝ))⁻¹ * (((1 + u) ^ (1 / 3 : ℝ))⁻¹)⁻¹ *
        ((1 + u) ^ (-(5 / 3 : ℝ)))⁻¹ * ((1 + u) ^ 2)⁻¹ = (1 + u) ^ (-(1 / 3 : ℝ)) := by
      rw [inv_inv, h1u_53, ← Real.rpow_natCast (1 + u) 2,
        ← Real.rpow_neg h1u.le, ← Real.rpow_neg h1u.le,
        ← Real.rpow_add h1u, ← Real.rpow_add h1u, ← Real.rpow_add h1u]
      congr 1; norm_num
    have h2_pow : (2 : ℝ) ^ (1 / 3 : ℝ) * 2 = (2 : ℝ) ^ (4 / 3 : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / 3 : ℝ) * 2 = (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; norm_num
    calc
      2 / (1 + u) ^ 2 *
          ((2 : ℝ) ^ (1 / 3 : ℝ) * u ^ (1 / 3 : ℝ) / (1 + u) ^ (1 / 3 : ℝ) *
            ((1 - u) ^ (-(1 / 3 : ℝ)) / ((1 + u) ^ (1 / 3 : ℝ))⁻¹) *
            ((1 + u) ^ (-(5 / 3 : ℝ)))⁻¹)
        = ((2 : ℝ) ^ (1 / 3 : ℝ) * 2) *
            (((1 + u) ^ (1 / 3 : ℝ))⁻¹ * (((1 + u) ^ (1 / 3 : ℝ))⁻¹)⁻¹ *
              ((1 + u) ^ (-(5 / 3 : ℝ)))⁻¹ * ((1 + u) ^ 2)⁻¹) *
            u ^ (1 / 3 : ℝ) * (1 - u) ^ (-(1 / 3 : ℝ)) := by
          simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [h2_pow, h1u_pow]; ring
  have himg2 : (fun u : ℝ ↦ u ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨u, ⟨hu0, hu1⟩, h⟩ ↦ h ▸ ⟨sq_pos_of_pos hu0, by nlinarith⟩,
      fun ⟨hs0, hs1⟩ ↦ ⟨Real.sqrt s, ⟨Real.sqrt_pos.mpr hs0,
        (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hs1)⟩, Real.sq_sqrt hs0.le⟩⟩
  have hint2 :
      ∫ u in (0 : ℝ)..1, u ^ (1 / 3 : ℝ) * (1 - u ^ 2) ^ (-(1 / 3 : ℝ)) =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, s ^ (-(1 / 3 : ℝ)) * (1 - s) ^ (-(1 / 3 : ℝ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    conv_rhs => rw [← himg2]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun u ↦ 2 * u)
      measurableSet_Ioo
      (fun u _ ↦ ((hasDerivAt_pow 2 u).congr_deriv (by norm_num)).hasDerivWithinAt)
      (fun a ha b hb hab ↦ by nlinarith [ha.1, ha.2, hb.1, hb.2])]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [abs_of_pos (by linarith [hu.1] : 0 < 2 * u), smul_eq_mul,
      ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.1.le]
    have hu_pow : u ^ ((2 : ℕ) * (-(1 / 3 : ℝ))) * u = u ^ (1 / 3 : ℝ) := by
      have h1 : u ^ ((2 : ℕ) * (-(1 / 3 : ℝ))) * u =
          u ^ ((2 : ℕ) * (-(1 / 3 : ℝ))) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hu.1]
      congr 1; norm_num
    rw [← hu_pow]
    ring
  rw [hint1, hint2, beta_integral_two_thirds_two_thirds,
    show Real.Gamma (4 / 3 : ℝ) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) by
      rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]]
  have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hG1, hG2]

/-- **Wronskian identity for `G(w) = ₂F₁(1/3, 2/3; 1; w)`**: for every `w ∈ (0, 1)`,
`w * (1 - w) * (G(w) * G'(1 - w) + G(1 - w) * G'(w)) = √3 / (2π)`. -/
private theorem wronskian_one_third_two_thirds {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    w * (1 - w) *
      (ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1 w *
          deriv (ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1) (1 - w) +
        ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1 (1 - w) *
          deriv (ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1) w) =
      Real.sqrt 3 / (2 * Real.pi) := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hc1 : ∀ n : ℕ, ((1 : ℝ) + 1) + n ≠ 0 := fun n ↦ by positivity
  let G : ℝ → ℝ := ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1
  let W : ℝ → ℝ := fun x ↦ x * (1 - x) * (G x * deriv G (1 - x) + G (1 - x) * deriv G x)
  have hW_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W 0 x := by
    intro x hx
    have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
    have h1x_norm : ‖1 - x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1]
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
    have hG_x : HasDerivAt G (deriv G x) x :=
      (hasDerivAt_ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) hc hx_norm).congr_deriv
        (deriv_ordinaryHypergeometric _ _ hc hx_norm).symm
    have hG_1x : HasDerivAt (fun z : ℝ ↦ G (1 - z)) (-deriv G (1 - x)) x :=
      ((hasDerivAt_ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) hc h1x_norm).comp x hlin).congr_deriv
        (by rw [deriv_ordinaryHypergeometric _ _ hc h1x_norm]; ring)
    have hGp_eq : ∀ {y : ℝ}, ‖y‖ < 1 → HasDerivAt (deriv G) (deriv (deriv G) y) y := by
      intro y hy
      have heq : deriv G =ᶠ[𝓝 y] fun t ↦
          (1 / 3 : ℝ) * (2 / 3) / 1 *
            ordinaryHypergeometric ((1 / 3 : ℝ) + 1) ((2 / 3 : ℝ) + 1) ((1 : ℝ) + 1) t := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (by rw [Metric.mem_ball, dist_zero_right]; exact hy)] with t ht
        rw [Metric.mem_ball, dist_zero_right] at ht
        exact deriv_ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) hc ht
      have hF1 :=
        (hasDerivAt_ordinaryHypergeometric ((1 / 3 : ℝ) + 1) ((2 / 3 : ℝ) + 1) hc1 hy).const_mul
          ((1 / 3 : ℝ) * (2 / 3) / 1)
      have hF1_deriv : deriv (fun t : ℝ ↦ (1 / 3 : ℝ) * (2 / 3) / 1 *
          ordinaryHypergeometric ((1 / 3 : ℝ) + 1) ((2 / 3 : ℝ) + 1) ((1 : ℝ) + 1) t) y =
        (1 / 3 : ℝ) * (2 / 3) / 1 * (((1 / 3 : ℝ) + 1) * ((2 / 3 : ℝ) + 1) / ((1 : ℝ) + 1) *
          ordinaryHypergeometric (((1 / 3 : ℝ) + 1) + 1) (((2 / 3 : ℝ) + 1) + 1)
            (((1 : ℝ) + 1) + 1) y) := hF1.deriv
      rw [← heq.deriv_eq] at hF1_deriv
      exact (hF1.congr_deriv hF1_deriv.symm).congr_of_eventuallyEq heq
    have hGp_x : HasDerivAt (deriv G) (deriv (deriv G) x) x := hGp_eq hx_norm
    have hGp_1x : HasDerivAt (fun z : ℝ ↦ deriv G (1 - z)) (-deriv (deriv G) (1 - x)) x :=
      ((hGp_eq h1x_norm).comp x hlin).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun z : ℝ ↦ z * (1 - z)) (1 - 2 * x) x :=
      ((hasDerivAt_id' x).mul hlin).congr_deriv (by ring)
    have hd := hpoly.mul ((hG_x.mul hGp_1x).add (hG_1x.mul hGp_x))
    refine hd.congr_deriv ?_
    have hode_x := ordinaryHypergeometric_ode (1 / 3 : ℝ) (2 / 3) hc hx_norm
    have hode_1x := ordinaryHypergeometric_ode (1 / 3 : ℝ) (2 / 3) hc h1x_norm
    simp only [Pi.mul_apply, Pi.add_apply]
    dsimp only [G] at hode_x hode_1x ⊢
    linear_combination G (1 - x) * hode_x - G x * hode_1x
  have hconst : W w = W (1 / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero
      (isConnected_Ioo (by norm_num : (0 : ℝ) < 1)).isPreconnected
      (fun _ hx ↦ (hW_deriv _ hx).differentiableAt.differentiableWithinAt)
      (fun _ hx ↦ (hW_deriv _ hx).deriv) ⟨hw0, hw1⟩ ⟨by norm_num, by norm_num⟩
  rw [show w * (1 - w) * (G w * deriv G (1 - w) + G (1 - w) * deriv G w) = W w from rfl, hconst]
  dsimp only [W, G]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    hypergeom_one_third_two_thirds_half, deriv_hypergeom_one_third_two_thirds_half]
  have h2_pow : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (4 / 3 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show -(1 / 3 : ℝ) + 4 / 3 = 1 by norm_num,
      Real.rpow_one]
  have hG1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hprod :
      (1 / 2 : ℝ) * (1 / 2) *
        ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.Gamma (1 / 3) / Real.Gamma (2 / 3) ^ 2 *
            ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2) +
          (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.Gamma (1 / 3) / Real.Gamma (2 / 3) ^ 2 *
            ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2)) =
      1 / (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by
    calc
      (1 / 2 : ℝ) * (1 / 2) *
          ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.Gamma (1 / 3) / Real.Gamma (2 / 3) ^ 2 *
              ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2) +
            (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.Gamma (1 / 3) / Real.Gamma (2 / 3) ^ 2 *
              ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2))
        = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (4 / 3 : ℝ)) *
            (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) /
            (Real.Gamma (1 / 3) ^ 2 * Real.Gamma (2 / 3) ^ 2) := by ring
      _ = 1 / (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by
          rw [h2_pow]; field_simp [hG1, hG2]
  rw [hprod, gamma_one_third_mul_two_thirds]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-! ### Singular Modulus $k_6$ Evaluation at $z = 1/2$ -/

private lemma q23_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    (a₁ + b₁ * Real.sqrt 2 + c₁ * Real.sqrt 3 + d₁ * Real.sqrt 6) *
      (a₂ + b₂ * Real.sqrt 2 + c₂ * Real.sqrt 3 + d₂ * Real.sqrt 6) =
    (a₁ * a₂ + 2 * b₁ * b₂ + 3 * c₁ * c₂ + 6 * d₁ * d₂) +
      (a₁ * b₂ + b₁ * a₂ + 3 * c₁ * d₂ + 3 * d₁ * c₂) * Real.sqrt 2 +
      (a₁ * c₂ + 2 * b₁ * d₂ + c₁ * a₂ + 2 * d₁ * b₂) * Real.sqrt 3 +
      (a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂) * Real.sqrt 6 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  rw [hs6]
  linear_combination
    (b₁ * b₂ + 3 * d₁ * d₂ + (b₁ * d₂ + d₁ * b₂) * Real.sqrt 3) * hs2 +
    (c₁ * c₂ + d₁ * d₂ * Real.sqrt 2 ^ 2 + (c₁ * d₂ + d₁ * c₂) * Real.sqrt 2) * hs3

private lemma singular_modulus_alg_identities :
    let w₀ : ℝ := (2 - Real.sqrt 2) / 4
    let k₆ : ℝ := (2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2)
    let p₀ : ℝ := (2 + 3 * Real.sqrt 2 - 2 * Real.sqrt 3 - Real.sqrt 6) / 2
    let pt₀ : ℝ := (1 - p₀) / (1 + 2 * p₀)
    0 < w₀ ∧ w₀ < 1 / 2 ∧ 0 < k₆ ∧ k₆ < 1 ∧ 0 < p₀ ∧ p₀ < 1 ∧ 0 < pt₀ ∧ pt₀ < 1 ∧
      27 * p₀ ^ 2 * (1 + p₀) ^ 2 / (4 * (1 + p₀ + p₀ ^ 2) ^ 3) = w₀ ∧
      p₀ ^ 3 * (2 + p₀) / (1 + 2 * p₀) = k₆ ^ 2 ∧
      27 * pt₀ ^ 2 * (1 + pt₀) ^ 2 / (4 * (1 + pt₀ + pt₀ ^ 2) ^ 3) = 1 - w₀ ∧
      pt₀ ^ 3 * (2 + pt₀) / (1 + 2 * pt₀) = 4 * k₆ / (1 + k₆) ^ 2 ∧
      ((1 + pt₀ + pt₀ ^ 2) / Real.sqrt (1 + 2 * pt₀)) * (1 + k₆) =
        Real.sqrt 2 * ((1 + p₀ + p₀ ^ 2) / Real.sqrt (1 + 2 * p₀)) := by
  intro w₀ k₆ p₀ pt₀
  have hs2_gt : 7 / 5 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3_gt : 17 / 10 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs3_lt : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs6_gt : 12 / 5 < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs6_lt : Real.sqrt 6 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hs2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
    _ = 2 * Real.sqrt 2 := by rw [hs2_sq]
  have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
    _ = 4 := by rw [hs2_sq]; norm_num
  have hs2_5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 5 = Real.sqrt 2 ^ 4 * Real.sqrt 2 := by ring
    _ = 4 * Real.sqrt 2 := by rw [hs2_4]
  have hs2_6 : Real.sqrt 2 ^ 6 = 8 := by
    calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
    _ = 8 := by rw [hs2_sq]; norm_num
  have hs2_7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 7 = Real.sqrt 2 ^ 6 * Real.sqrt 2 := by ring
    _ = 8 * Real.sqrt 2 := by rw [hs2_6]
  have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
    _ = 3 * Real.sqrt 3 := by rw [hs3_sq]
  have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
    _ = 9 := by rw [hs3_sq]; norm_num
  have hs3_5 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 5 = Real.sqrt 3 ^ 4 * Real.sqrt 3 := by ring
    _ = 9 * Real.sqrt 3 := by rw [hs3_4]
  have hs3_6 : Real.sqrt 3 ^ 6 = 27 := by
    calc Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 := by ring
    _ = 27 := by rw [hs3_sq]; norm_num
  have hs3_7 : Real.sqrt 3 ^ 7 = 27 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 7 = Real.sqrt 3 ^ 6 * Real.sqrt 3 := by ring
    _ = 27 * Real.sqrt 3 := by rw [hs3_6]
  have hw₀0 : 0 < w₀ := by dsimp [w₀]; linarith only [hs2_lt]
  have hw₀1 : w₀ < 1 / 2 := by dsimp [w₀]; linarith only [hs2_gt]
  have hk₆0 : 0 < k₆ := by
    dsimp [k₆]
    exact mul_pos (by linarith only [hs3_lt])
      (sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))
  have hk₆1 : k₆ < 1 := by
    dsimp [k₆]
    have h1 : 0 < 2 - Real.sqrt 3 := by linarith only [hs3_lt]
    have h2 : 0 < Real.sqrt 3 - Real.sqrt 2 :=
      sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    nlinarith only [h1, h2, hs2_gt, hs3_gt, hs3_lt]
  have hp₀0 : 0 < p₀ := by dsimp [p₀]; linarith only [hs2_gt, hs3_lt, hs6_lt]
  have hp₀1 : p₀ < 1 := by dsimp [p₀]; linarith only [hs2_lt, hs3_gt, hs6_gt]
  have hpt₀0 : 0 < pt₀ := by dsimp [pt₀]; positivity
  have hpt₀1 : pt₀ < 1 := by
    dsimp [pt₀]; rw [div_lt_one (by linarith only [hp₀0])]; linarith only [hp₀0]
  have hk₆_nf : k₆ = -3 + (-2) * Real.sqrt 2 + 2 * Real.sqrt 3 + 1 * Real.sqrt 6 := by
    dsimp [k₆]; rw [hs6_eq]; linear_combination -hs3_sq
  have hp₀_nf : p₀ = 1 + (3 / 2) * Real.sqrt 2 + (-1) * Real.sqrt 3 + (-1 / 2) * Real.sqrt 6 := by
    dsimp [p₀]; ring
  have hpt₀_nf :
      pt₀ = -2 + (3 / 2) * Real.sqrt 2 + 1 * Real.sqrt 3 + (-1 / 2) * Real.sqrt 6 := by
    have hr : 1 + 2 * p₀ ≠ 0 := by linarith only [hp₀0]
    dsimp only [pt₀]
    rw [div_eq_iff hr, hp₀_nf, hs6_eq]
    ring_nf
    simp only [hs2_sq, hs3_sq]
    ring
  have hq0_pos : 0 < 1 + p₀ + p₀ ^ 2 := by positivity
  have hq1_pos : 0 < 1 + pt₀ + pt₀ ^ 2 := by positivity
  have hβ0 : 27 * p₀ ^ 2 * (1 + p₀) ^ 2 / (4 * (1 + p₀ + p₀ ^ 2) ^ 3) = w₀ := by
    rw [div_eq_iff (by positivity)]
    dsimp only [w₀]
    rw [hp₀_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs2_5, hs2_6, hs2_7, hs3_3, hs3_4, hs3_5, hs3_6, hs2_sq, hs3_sq]
    ring
  have hα0 : p₀ ^ 3 * (2 + p₀) / (1 + 2 * p₀) = k₆ ^ 2 := by
    rw [div_eq_iff (by linarith only [hp₀0])]
    rw [hp₀_nf, hk₆_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs3_3, hs3_4, hs2_sq, hs3_sq]
    ring
  have hβ1 : 27 * pt₀ ^ 2 * (1 + pt₀) ^ 2 / (4 * (1 + pt₀ + pt₀ ^ 2) ^ 3) = 1 - w₀ := by
    rw [div_eq_iff (by positivity)]
    dsimp only [w₀]
    rw [hpt₀_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs2_5, hs2_6, hs2_7, hs3_3, hs3_4, hs3_5, hs3_6, hs2_sq, hs3_sq]
    ring
  have hα1 : pt₀ ^ 3 * (2 + pt₀) / (1 + 2 * pt₀) = 4 * k₆ / (1 + k₆) ^ 2 := by
    rw [div_eq_div_iff (by linarith only [hpt₀0]) (by positivity)]
    rw [hpt₀_nf, hk₆_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs2_5, hs2_6, hs3_3, hs3_4, hs3_5, hs3_6, hs2_sq, hs3_sq]
    ring
  have hs_rat :
      ((1 + pt₀ + pt₀ ^ 2) / Real.sqrt (1 + 2 * pt₀)) * (1 + k₆) =
        Real.sqrt 2 * ((1 + p₀ + p₀ ^ 2) / Real.sqrt (1 + 2 * p₀)) := by
    have hr0 : 0 < 1 + 2 * p₀ := by positivity
    have hr1 : 0 < 1 + 2 * pt₀ := by positivity
    have hpos_l : 0 ≤ ((1 + pt₀ + pt₀ ^ 2) / Real.sqrt (1 + 2 * pt₀)) * (1 + k₆) := by positivity
    have hpos_r : 0 ≤ Real.sqrt 2 * ((1 + p₀ + p₀ ^ 2) / Real.sqrt (1 + 2 * p₀)) := by positivity
    have hsq1 : ((1 + pt₀ + pt₀ ^ 2) / Real.sqrt (1 + 2 * pt₀)) ^ 2 =
        (1 + pt₀ + pt₀ ^ 2) ^ 2 / (1 + 2 * pt₀) := by
      rw [div_pow, Real.sq_sqrt hr1.le]
    have hsq0 : ((1 + p₀ + p₀ ^ 2) / Real.sqrt (1 + 2 * p₀)) ^ 2 =
        (1 + p₀ + p₀ ^ 2) ^ 2 / (1 + 2 * p₀) := by
      rw [div_pow, Real.sq_sqrt hr0.le]
    rw [← sq_eq_sq₀ hpos_l hpos_r, mul_pow, mul_pow, hsq1, hsq0,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hr1.ne', hr0.ne']
    rw [hpt₀_nf, hk₆_nf, hp₀_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs2_5, hs2_6, hs2_7, hs3_3, hs3_4, hs3_5, hs3_6, hs3_7, hs2_sq, hs3_sq]
    ring
  exact ⟨hw₀0, hw₀1, hk₆0, hk₆1, hp₀0, hp₀1, hpt₀0, hpt₀1, hβ0, hα0, hβ1, hα1, hs_rat⟩

private lemma singular_modulus_deriv_coeffs :
    let k₆ : ℝ := (2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2)
    let p₀ : ℝ := (2 + 3 * Real.sqrt 2 - 2 * Real.sqrt 3 - Real.sqrt 6) / 2
    let pt₀ : ℝ := (1 - p₀) / (1 + 2 * p₀)
    Real.sqrt 2 * (6 * pt₀ ^ 2 * (1 + pt₀) ^ 2 / (1 + 2 * pt₀) ^ 2) * (2 * k₆) *
        (27 * p₀ * (1 + p₀) * (1 - p₀) * (2 + p₀) * (1 + 2 * p₀) /
          (4 * (1 + p₀ + p₀ ^ 2) ^ 4)) =
      Real.sqrt 2 *
        (27 * pt₀ * (1 + pt₀) * (1 - pt₀) * (2 + pt₀) * (1 + 2 * pt₀) /
          (4 * (1 + pt₀ + pt₀ ^ 2) ^ 4)) *
        (4 * (1 - k₆) / (1 + k₆) ^ 3) *
        (6 * p₀ ^ 2 * (1 + p₀) ^ 2 / (1 + 2 * p₀) ^ 2) ∧
    Real.sqrt 2 *
        ((3 * pt₀ * (1 + pt₀) / ((1 + 2 * pt₀) * (1 + pt₀ + pt₀ ^ 2))) *
            (1 + k₆) * (4 * (1 - k₆) / (1 + k₆) ^ 3) *
            (6 * p₀ ^ 2 * (1 + p₀) ^ 2 / (1 + 2 * p₀) ^ 2) +
          (6 * pt₀ ^ 2 * (1 + pt₀) ^ 2 / (1 + 2 * pt₀) ^ 2) *
            (6 * p₀ ^ 2 * (1 + p₀) ^ 2 / (1 + 2 * p₀) ^ 2 -
              2 * k₆ * (1 + k₆) *
                (3 * p₀ * (1 + p₀) / ((1 + 2 * p₀) * (1 + p₀ + p₀ ^ 2))))) =
      (4 / 3 : ℝ) *
        (27 * pt₀ * (1 + pt₀) * (1 - pt₀) * (2 + pt₀) * (1 + 2 * pt₀) /
          (4 * (1 + pt₀ + pt₀ ^ 2) ^ 4)) *
        (1 + k₆) * (4 * (1 - k₆) / (1 + k₆) ^ 3) *
        (6 * p₀ ^ 2 * (1 + p₀) ^ 2 / (1 + 2 * p₀) ^ 2) := by
  intro k₆ p₀ pt₀
  have hs2_gt : 7 / 5 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3_gt : 17 / 10 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs3_lt : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs6_gt : 12 / 5 < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs6_lt : Real.sqrt 6 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hs2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
    _ = 2 * Real.sqrt 2 := by rw [hs2_sq]
  have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
    _ = 4 := by rw [hs2_sq]; norm_num
  have hs2_5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 5 = Real.sqrt 2 ^ 4 * Real.sqrt 2 := by ring
    _ = 4 * Real.sqrt 2 := by rw [hs2_4]
  have hs2_6 : Real.sqrt 2 ^ 6 = 8 := by
    calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
    _ = 8 := by rw [hs2_sq]; norm_num
  have hs2_7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 7 = Real.sqrt 2 ^ 6 * Real.sqrt 2 := by ring
    _ = 8 * Real.sqrt 2 := by rw [hs2_6]
  have hs2_8 : Real.sqrt 2 ^ 8 = 16 := by
    calc Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 := by ring
    _ = 16 := by rw [hs2_sq]; norm_num
  have hs2_9 : Real.sqrt 2 ^ 9 = 16 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 9 = Real.sqrt 2 ^ 8 * Real.sqrt 2 := by ring
    _ = 16 * Real.sqrt 2 := by rw [hs2_8]
  have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
    _ = 3 * Real.sqrt 3 := by rw [hs3_sq]
  have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
    _ = 9 := by rw [hs3_sq]; norm_num
  have hs3_5 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 5 = Real.sqrt 3 ^ 4 * Real.sqrt 3 := by ring
    _ = 9 * Real.sqrt 3 := by rw [hs3_4]
  have hs3_6 : Real.sqrt 3 ^ 6 = 27 := by
    calc Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 := by ring
    _ = 27 := by rw [hs3_sq]; norm_num
  have hs3_7 : Real.sqrt 3 ^ 7 = 27 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 7 = Real.sqrt 3 ^ 6 * Real.sqrt 3 := by ring
    _ = 27 * Real.sqrt 3 := by rw [hs3_6]
  have hs3_8 : Real.sqrt 3 ^ 8 = 81 := by
    calc Real.sqrt 3 ^ 8 = (Real.sqrt 3 ^ 2) ^ 4 := by ring
    _ = 81 := by rw [hs3_sq]; norm_num
  have hs3_9 : Real.sqrt 3 ^ 9 = 81 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 9 = Real.sqrt 3 ^ 8 * Real.sqrt 3 := by ring
    _ = 81 * Real.sqrt 3 := by rw [hs3_8]
  have hp₀0 : 0 < p₀ := by dsimp [p₀]; linarith only [hs2_gt, hs3_lt, hs6_lt]
  have hp₀1 : p₀ < 1 := by dsimp [p₀]; linarith only [hs2_lt, hs3_gt, hs6_gt]
  have hpt₀0 : 0 < pt₀ := by dsimp [pt₀]; positivity
  have hpt₀1 : pt₀ < 1 := by
    dsimp [pt₀]; rw [div_lt_one (by linarith only [hp₀0])]; linarith only [hp₀0]
  have hk₆_nf : k₆ = -3 + (-2) * Real.sqrt 2 + 2 * Real.sqrt 3 + 1 * Real.sqrt 6 := by
    dsimp [k₆]; rw [hs6_eq]; linear_combination -hs3_sq
  have hp₀_nf : p₀ = 1 + (3 / 2) * Real.sqrt 2 + (-1) * Real.sqrt 3 + (-1 / 2) * Real.sqrt 6 := by
    dsimp [p₀]; ring
  have hpt₀_nf :
      pt₀ = -2 + (3 / 2) * Real.sqrt 2 + 1 * Real.sqrt 3 + (-1 / 2) * Real.sqrt 6 := by
    have hr : 1 + 2 * p₀ ≠ 0 := by linarith only [hp₀0]
    dsimp only [pt₀]
    rw [div_eq_iff hr, hp₀_nf, hs6_eq]
    ring_nf
    simp only [hs2_sq, hs3_sq]
    ring
  have hq0_pos : 0 < 1 + p₀ + p₀ ^ 2 := by positivity
  have hq1_pos : 0 < 1 + pt₀ + pt₀ ^ 2 := by positivity
  have hα'0 :
      6 * p₀ ^ 2 * (1 + p₀) ^ 2 / (1 + 2 * p₀) ^ 2 =
        18 + 10 * Real.sqrt 2 + (-10) * Real.sqrt 3 + (-6) * Real.sqrt 6 := by
    rw [div_eq_iff (by positivity)]
    rw [hp₀_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs3_3, hs3_4, hs2_sq, hs3_sq]
    ring
  have hα'1 :
      6 * pt₀ ^ 2 * (1 + pt₀) ^ 2 / (1 + 2 * pt₀) ^ 2 =
        18 + (-10) * Real.sqrt 2 + (-10) * Real.sqrt 3 + 6 * Real.sqrt 6 := by
    rw [div_eq_iff (by positivity)]
    rw [hpt₀_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs3_3, hs3_4, hs2_sq, hs3_sq]
    ring
  have hβ'0 :
      27 * p₀ * (1 + p₀) * (1 - p₀) * (2 + p₀) * (1 + 2 * p₀) / (4 * (1 + p₀ + p₀ ^ 2) ^ 4) =
        3 / 4 + 0 * Real.sqrt 2 + (-1 / 4) * Real.sqrt 3 + (1 / 2) * Real.sqrt 6 := by
    rw [div_eq_iff (by positivity)]
    rw [hp₀_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs2_5, hs2_6, hs2_7, hs2_8, hs2_9,
      hs3_3, hs3_4, hs3_5, hs3_6, hs3_7, hs3_8, hs3_9, hs2_sq, hs3_sq]
    ring
  have hβ'1 :
      27 * pt₀ * (1 + pt₀) * (1 - pt₀) * (2 + pt₀) * (1 + 2 * pt₀) /
          (4 * (1 + pt₀ + pt₀ ^ 2) ^ 4) =
        -3 / 4 + 0 * Real.sqrt 2 + (1 / 4) * Real.sqrt 3 + (1 / 2) * Real.sqrt 6 := by
    rw [div_eq_iff (by positivity)]
    rw [hpt₀_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs2_5, hs2_6, hs2_7, hs2_8, hs2_9,
      hs3_3, hs3_4, hs3_5, hs3_6, hs3_7, hs3_8, hs3_9, hs2_sq, hs3_sq]
    ring
  have hu' :
      4 * (1 - k₆) / (1 + k₆) ^ 3 =
        -338 + 240 * Real.sqrt 2 + 196 * Real.sqrt 3 + (-138) * Real.sqrt 6 := by
    have hk₆_pos : 0 < k₆ := by
      dsimp [k₆]
      exact mul_pos (by linarith only [hs3_lt])
        (sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))
    rw [div_eq_iff (by positivity)]
    rw [hk₆_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs3_3, hs3_4, hs2_sq, hs3_sq]
    ring
  have hr_p0 :
      3 * p₀ * (1 + p₀) / ((1 + 2 * p₀) * (1 + p₀ + p₀ ^ 2)) =
        1 + (-1 / 2) * Real.sqrt 2 + (-2 / 3) * Real.sqrt 3 + (1 / 2) * Real.sqrt 6 := by
    rw [div_eq_iff (mul_ne_zero (by linarith only [hp₀0]) hq0_pos.ne')]
    rw [hp₀_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs3_3, hs3_4, hs2_sq, hs3_sq]
    ring
  have hr_pt0 :
      3 * pt₀ * (1 + pt₀) / ((1 + 2 * pt₀) * (1 + pt₀ + pt₀ ^ 2)) =
        -1 + (-1 / 2) * Real.sqrt 2 + (2 / 3) * Real.sqrt 3 + (1 / 2) * Real.sqrt 6 := by
    rw [div_eq_iff (mul_ne_zero (by linarith only [hpt₀0]) hq1_pos.ne')]
    rw [hpt₀_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs3_3, hs3_4, hs2_sq, hs3_sq]
    ring
  refine ⟨?_, ?_⟩
  · rw [hα'1, hβ'0, hβ'1, hu', hα'0, hk₆_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs3_3, hs2_sq, hs3_sq]
    ring
  · rw [hr_pt0, hu', hα'0, hα'1, hr_p0, hβ'1, hk₆_nf, hs6_eq]
    ring_nf
    simp only [hs2_3, hs2_4, hs2_5, hs3_3, hs3_4, hs2_sq, hs3_sq]
    ring

private lemma ramanujan_cubic_deriv_at {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let G : ℝ → ℝ := ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1
    let K : ℝ → ℝ := ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
    let β : ℝ → ℝ := fun t ↦ 27 * t ^ 2 * (1 + t) ^ 2 / (4 * (1 + t + t ^ 2) ^ 3)
    let β' : ℝ → ℝ := fun t ↦
      27 * t * (1 + t) * (1 - t) * (2 + t) * (1 + 2 * t) / (4 * (1 + t + t ^ 2) ^ 4)
    let α : ℝ → ℝ := fun t ↦ t ^ 3 * (2 + t) / (1 + 2 * t)
    let α' : ℝ → ℝ := fun t ↦ 6 * t ^ 2 * (1 + t) ^ 2 / (1 + 2 * t) ^ 2
    let s : ℝ → ℝ := fun t ↦ (1 + t + t ^ 2) / Real.sqrt (1 + 2 * t)
    let s' : ℝ → ℝ := fun t ↦ 3 * t * (1 + t) / ((1 + 2 * t) * Real.sqrt (1 + 2 * t))
    G (β p) = s p * K (α p) ∧
      β' p * deriv G (β p) = s' p * K (α p) + s p * (α' p * deriv K (α p)) := by
  intro G K β β' α α' s s'
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hq_pos : 0 < 1 + p + p ^ 2 := by positivity
  have hr_pos : 0 < 1 + 2 * p := by positivity
  have h1p_pos : 0 < 1 - p := by linarith only [hp1]
  have hβ_abs : |β p| < 1 := by
    have h0 : 0 ≤ β p := by dsimp [β]; positivity
    rw [abs_of_nonneg h0]; dsimp [β]; rw [div_lt_one (by positivity)]
    have hdiff : 4 * (1 + p + p ^ 2) ^ 3 - 27 * p ^ 2 * (1 + p) ^ 2 =
        ((1 - p) * (2 + p) * (1 + 2 * p)) ^ 2 := by ring
    have hpos_sq : 0 < ((1 - p) * (2 + p) * (1 + 2 * p)) ^ 2 := by positivity
    linarith only [hdiff, hpos_sq]
  have hα_abs : |α p| < 1 := by
    have h0 : 0 ≤ α p := by dsimp [α]; positivity
    rw [abs_of_nonneg h0]; dsimp [α]; rw [div_lt_one hr_pos]
    have hdiff : (1 + 2 * p) - p ^ 3 * (2 + p) = (1 - p) * (1 + p) ^ 3 := by ring
    have hpos_prod : 0 < (1 - p) * (1 + p) ^ 3 := by positivity
    linarith only [hdiff, hpos_prod]
  have hnhd : (fun t : ℝ ↦ G (β t)) =ᶠ[𝓝 p] (fun t : ℝ ↦ s t * K (α t)) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with t ht
    exact ramanujan_cubic_transform ht.1.le ht.2
  have hβ_d : HasDerivAt β (β' p) p := by
    have hnum : HasDerivAt (fun x : ℝ ↦ 27 * x ^ 2 * (1 + x) ^ 2)
        (27 * (2 * p * (1 + p) ^ 2 + p ^ 2 * (2 * (1 + p)))) p :=
      (((hasDerivAt_pow 2 p).const_mul (27 : ℝ)).mul
        (((hasDerivAt_const p (1 : ℝ)).add (hasDerivAt_id' p)).pow 2)).congr_deriv
        (by simp; ring)
    have hden : HasDerivAt (fun x : ℝ ↦ 4 * (1 + x + x ^ 2) ^ 3)
        (4 * (3 * (1 + p + p ^ 2) ^ 2 * (1 + 2 * p))) p :=
      ((((hasDerivAt_const p (1 : ℝ)).add (hasDerivAt_id' p)).add (hasDerivAt_pow 2 p)).pow 3
        |>.const_mul (4 : ℝ)).congr_deriv (by simp)
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    dsimp [β']; field_simp [hq_pos.ne']; ring
  have hα_d : HasDerivAt α (α' p) p := by
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 3 * (2 + x)) (3 * p ^ 2 * (2 + p) + p ^ 3) p :=
      ((hasDerivAt_pow 3 p).mul ((hasDerivAt_const p (2 : ℝ)).add (hasDerivAt_id' p))).congr_deriv
        (by simp)
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 p :=
      ((hasDerivAt_const p (1 : ℝ)).add ((hasDerivAt_id' p).const_mul 2)).congr_deriv (by ring)
    refine (hnum.div hden hr_pos.ne').congr_deriv ?_
    dsimp [α']; field_simp [hr_pos.ne']; ring
  have hs_d : HasDerivAt s (s' p) p := by
    have hq_d : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2) (1 + 2 * p) p :=
      (((hasDerivAt_const p (1 : ℝ)).add (hasDerivAt_id' p)).add (hasDerivAt_pow 2 p)).congr_deriv
        (by simp)
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 p :=
      ((hasDerivAt_const p (1 : ℝ)).add ((hasDerivAt_id' p).const_mul 2)).congr_deriv (by ring)
    have hsq_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + 2 * x))
        (1 / Real.sqrt (1 + 2 * p)) p := by
      have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hr_pos.ne')).comp p hlin
      simp only [Function.comp_def, ← Real.sqrt_eq_rpow] at h1
      refine h1.congr_deriv ?_
      have hneg : (1 + 2 * p) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + 2 * p))⁻¹ := by
        rw [Real.rpow_neg hr_pos.le, ← Real.sqrt_eq_rpow]
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, hneg]
      field_simp [Real.sqrt_ne_zero'.mpr hr_pos]
    refine (hq_d.div hsq_d (Real.sqrt_ne_zero'.mpr hr_pos)).congr_deriv ?_
    dsimp [s']
    have hsq : Real.sqrt (1 + 2 * p) ^ 2 = 1 + 2 * p := Real.sq_sqrt hr_pos.le
    field_simp [hr_pos.ne', Real.sqrt_ne_zero'.mpr hr_pos]
    linear_combination (1 + p + p ^ 2) * hsq
  have hG_d : HasDerivAt G (deriv G (β p)) (β p) :=
    (hasDerivAt_ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) hc
      (by simpa [Real.norm_eq_abs] using hβ_abs)).congr_deriv
      (deriv_ordinaryHypergeometric _ _ hc (by simpa [Real.norm_eq_abs] using hβ_abs)).symm
  have hK_d : HasDerivAt K (deriv K (α p)) (α p) :=
    (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) hc
      (by simpa [Real.norm_eq_abs] using hα_abs)).congr_deriv
      (deriv_ordinaryHypergeometric _ _ hc (by simpa [Real.norm_eq_abs] using hα_abs)).symm
  have hcomp_lhs := (HasDerivAt.comp p hG_d hβ_d).deriv
  have hcomp_rhs := (hs_d.mul (HasDerivAt.comp p hK_d hα_d)).deriv
  change deriv (fun t : ℝ ↦ G (β t)) p = deriv G (β p) * β' p at hcomp_lhs
  change deriv (fun t : ℝ ↦ s t * K (α t)) p =
    s' p * K (α p) + s p * (deriv K (α p) * α' p) at hcomp_rhs
  rw [Filter.EventuallyEq.deriv_eq hnhd] at hcomp_lhs
  refine ⟨ramanujan_cubic_transform hp0.le hp1, ?_⟩
  clear_value β' α' s s'
  linear_combination hcomp_rhs - hcomp_lhs

private lemma w_deriv_comb_alg {k₆ p₀ pt₀ dG K0 s0 : ℝ}
    (hk₆_pos : 0 < k₆) (hk₆_lt : k₆ < 1) (hp₀_pos : 0 < p₀) (hs0 : s0 ≠ 0) :
    let u'_val : ℝ := 4 * (1 - k₆) / (1 + k₆) ^ 3
    let α'0_val : ℝ := 6 * p₀ ^ 2 * (1 + p₀) ^ 2 / (1 + 2 * p₀) ^ 2
    let α'1_val : ℝ := 6 * pt₀ ^ 2 * (1 + pt₀) ^ 2 / (1 + 2 * pt₀) ^ 2
    let β'0_val : ℝ :=
      27 * p₀ * (1 + p₀) * (1 - p₀) * (2 + p₀) * (1 + 2 * p₀) / (4 * (1 + p₀ + p₀ ^ 2) ^ 4)
    let β'1_val : ℝ :=
      27 * pt₀ * (1 + pt₀) * (1 - pt₀) * (2 + pt₀) * (1 + 2 * pt₀) / (4 * (1 + pt₀ + pt₀ ^ 2) ^ 4)
    let r0_val : ℝ := 3 * p₀ * (1 + p₀) / ((1 + 2 * p₀) * (1 + p₀ + p₀ ^ 2))
    let r1_val : ℝ := 3 * pt₀ * (1 + pt₀) / ((1 + 2 * pt₀) * (1 + pt₀ + pt₀ ^ 2))
    Real.sqrt 2 * α'1_val * (2 * k₆) * β'0_val = Real.sqrt 2 * β'1_val * u'_val * α'0_val →
    Real.sqrt 2 *
        (r1_val * (1 + k₆) * u'_val * α'0_val +
          α'1_val * (α'0_val - 2 * k₆ * (1 + k₆) * r0_val)) =
      (4 / 3 : ℝ) * β'1_val * (1 + k₆) * u'_val * α'0_val →
    (r1_val * (Real.sqrt 2 * s0)) * K0 +
      (Real.sqrt 2 * s0 / (1 + k₆)) *
        (α'1_val *
          ((K0 + (1 + k₆) * (2 * k₆ * (β'0_val * dG - (r0_val * s0) * K0) / (s0 * α'0_val))) /
            u'_val)) =
      β'1_val * (Real.sqrt 2 * dG + (4 / 3 : ℝ) * (s0 * K0)) := by
  intro u'_val α'0_val α'1_val β'0_val β'1_val r0_val r1_val hA hC
  have h1k : 1 + k₆ ≠ 0 := by positivity
  have h1mk : 1 - k₆ ≠ 0 := by linarith only [hk₆_lt]
  have hr0 : 1 + 2 * p₀ ≠ 0 := by positivity
  have hu'_ne : u'_val ≠ 0 := by dsimp [u'_val]; positivity
  have hα'0_ne : α'0_val ≠ 0 := by dsimp [α'0_val]; positivity
  clear_value u'_val α'0_val α'1_val β'0_val β'1_val r0_val r1_val
  field_simp [h1k, hs0, hα'0_ne, hu'_ne]
  linear_combination 3 * (1 + k₆) * dG * hA + 3 * s0 * K0 * hC

/-- Exact value of `H(1/2)² + 6 * H(1/2) * H'(1/2) = 3√3 / π` for `H(z) = ₂F₁(1/6, 1/3; 1; z)`. -/
theorem hypergeom_one_sixth_one_third_half_identity :
    ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 (1 / 2) ^ 2 +
      6 * ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 (1 / 2) *
        deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) (1 / 2) =
      3 * Real.sqrt 3 / Real.pi := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  let H : ℝ → ℝ := ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1
  let G : ℝ → ℝ := ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1
  let K : ℝ → ℝ := ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set w₀ : ℝ := (2 - Real.sqrt 2) / 4
  set k₆ : ℝ := (2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2)
  set p₀ : ℝ := (2 + 3 * Real.sqrt 2 - 2 * Real.sqrt 3 - Real.sqrt 6) / 2
  set pt₀ : ℝ := (1 - p₀) / (1 + 2 * p₀)
  obtain ⟨hw₀0, hw₀1, hk₆0, hk₆1, hp₀0, hp₀1, hpt₀0, hpt₀1,
    hβ_p₀, hα_p₀, hβ_pt₀, hα_pt₀, hs_ratio⟩ := singular_modulus_alg_identities
  obtain ⟨hA_id, hC_id⟩ := singular_modulus_deriv_coeffs
  -- 1. Gauss quadratic transformation and its derivative at `w₀`
  have hgauss_nhd :
      (fun t : ℝ ↦ H (4 * t * (1 - t))) =ᶠ[𝓝 w₀] G := by
    filter_upwards [Ioo_mem_nhds hw₀0 hw₀1] with t ht
    exact gauss_quadratic_transform_one_sixth_one_third ht.1.le ht.2
  have hgauss_val : H (1 / 2) = G w₀ := by
    have h := gauss_quadratic_transform_one_sixth_one_third hw₀0.le hw₀1
    have hw_eq : 4 * w₀ * (1 - w₀) = 1 / 2 := by dsimp [w₀]; linear_combination -1 / 4 * hs2_sq
    rwa [hw_eq] at h
  have hgauss_der : 2 * Real.sqrt 2 * deriv H (1 / 2) = deriv G w₀ := by
    have hw_eq : 4 * w₀ * (1 - w₀) = 1 / 2 := by dsimp [w₀]; linear_combination -1 / 4 * hs2_sq
    have hu_d : HasDerivAt (fun t : ℝ ↦ 4 * t * (1 - t)) (4 * (1 - 2 * w₀)) w₀ :=
      (((hasDerivAt_id' w₀).const_mul 4).mul
        ((hasDerivAt_const w₀ (1 : ℝ)).sub (hasDerivAt_id' w₀))).congr_deriv (by simp; ring)
    have hH_d : HasDerivAt H (deriv H (1 / 2)) (4 * w₀ * (1 - w₀)) := by
      rw [hw_eq]
      exact (hasDerivAt_ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) hc (by norm_num)).congr_deriv
        (deriv_ordinaryHypergeometric _ _ hc (by norm_num)).symm
    have hcomp := (HasDerivAt.comp w₀ hH_d hu_d).deriv
    rw [Function.comp_def, Filter.EventuallyEq.deriv_eq hgauss_nhd] at hcomp
    have h4w : 4 * (1 - 2 * w₀) = 2 * Real.sqrt 2 := by dsimp [w₀]; ring
    rw [h4w] at hcomp
    linarith only [hcomp]
  -- 2. Ramanujan cubic transformation at `p₀` and `pt₀`
  let β : ℝ → ℝ := fun t ↦ 27 * t ^ 2 * (1 + t) ^ 2 / (4 * (1 + t + t ^ 2) ^ 3)
  let β' : ℝ → ℝ := fun t ↦
    27 * t * (1 + t) * (1 - t) * (2 + t) * (1 + 2 * t) / (4 * (1 + t + t ^ 2) ^ 4)
  let α : ℝ → ℝ := fun t ↦ t ^ 3 * (2 + t) / (1 + 2 * t)
  let α' : ℝ → ℝ := fun t ↦ 6 * t ^ 2 * (1 + t) ^ 2 / (1 + 2 * t) ^ 2
  let s : ℝ → ℝ := fun t ↦ (1 + t + t ^ 2) / Real.sqrt (1 + 2 * t)
  let s' : ℝ → ℝ := fun t ↦ 3 * t * (1 + t) / ((1 + 2 * t) * Real.sqrt (1 + 2 * t))
  -- 3. Landen quadratic transformation at `k₆`
  let u : ℝ → ℝ := fun t ↦ 4 * t / (1 + t) ^ 2
  let u' : ℝ → ℝ := fun t ↦ 4 * (1 - t) / (1 + t) ^ 3
  have hlanden_nhd :
      (fun t : ℝ ↦ (1 + t) * K (t ^ 2)) =ᶠ[𝓝 k₆] (fun t : ℝ ↦ K (u t)) := by
    filter_upwards [Ioo_mem_nhds hk₆0 hk₆1] with t ht
    exact landen_quadratic_transform ht.1.le ht.2
  have hk₆_sq_abs : ‖k₆ ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k₆)]
    nlinarith only [hk₆0, hk₆1]
  have huk₆_abs : ‖u k₆‖ < 1 := by
    rw [Real.norm_eq_abs]
    dsimp [u]
    have h0 : 0 ≤ 4 * k₆ / (1 + k₆) ^ 2 := by positivity
    rw [abs_of_nonneg h0, div_lt_one (by positivity)]
    have h1k : 0 < (1 - k₆) ^ 2 := by
      have : 0 < 1 - k₆ := by linarith only [hk₆1]
      positivity
    linarith only [h1k, show (1 + k₆) ^ 2 = 4 * k₆ + (1 - k₆) ^ 2 by ring]
  have hlanden_val : (1 + k₆) * K (k₆ ^ 2) = K (u k₆) :=
    landen_quadratic_transform hk₆0.le hk₆1
  have hlanden_der :
      K (k₆ ^ 2) + (1 + k₆) * (2 * k₆ * deriv K (k₆ ^ 2)) = u' k₆ * deriv K (u k₆) := by
    have h1k : 1 + k₆ ≠ 0 := by positivity
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 k₆ :=
      ((hasDerivAt_const k₆ (1 : ℝ)).add (hasDerivAt_id' k₆)).congr_deriv (by ring)
    have hv_d : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * k₆) k₆ :=
      (hasDerivAt_pow 2 k₆).congr_deriv (by ring)
    have hu_d : HasDerivAt u (u' k₆) k₆ := by
      have hden : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + k₆)) k₆ :=
        (hlin.pow 2).congr_deriv (by ring)
      refine (((hasDerivAt_id' k₆).const_mul 4).div hden (by positivity)).congr_deriv ?_
      dsimp [u']; field_simp [h1k]; ring
    have hKv_d :
        HasDerivAt K (deriv K ((fun t : ℝ ↦ t ^ 2) k₆)) ((fun t : ℝ ↦ t ^ 2) k₆) :=
      (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) hc hk₆_sq_abs).congr_deriv
        (deriv_ordinaryHypergeometric _ _ hc hk₆_sq_abs).symm
    have hKu_d : HasDerivAt K (deriv K (u k₆)) (u k₆) :=
      (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) hc huk₆_abs).congr_deriv
        (deriv_ordinaryHypergeometric _ _ hc huk₆_abs).symm
    have hlhs := (hlin.mul (HasDerivAt.comp (h := fun t : ℝ ↦ t ^ 2) k₆ hKv_d hv_d)).deriv
    have hrhs := (HasDerivAt.comp (h := u) k₆ hKu_d hu_d).deriv
    simp only [Pi.mul_def, Function.comp_def] at hlhs hrhs
    rw [Filter.EventuallyEq.deriv_eq hlanden_nhd] at hlhs
    have heq := hlhs.symm.trans hrhs
    linarith only [heq]
  -- 4. Combine transformations at `p₀` and `pt₀`
  obtain ⟨hram0_v, hram0_d⟩ := ramanujan_cubic_deriv_at hp₀0 hp₀1
  obtain ⟨hram1_v, hram1_d⟩ := ramanujan_cubic_deriv_at hpt₀0 hpt₀1
  change G (β p₀) = s p₀ * K (α p₀) at hram0_v
  change β' p₀ * deriv G (β p₀) = s' p₀ * K (α p₀) + s p₀ * (α' p₀ * deriv K (α p₀)) at hram0_d
  change G (β pt₀) = s pt₀ * K (α pt₀) at hram1_v
  change β' pt₀ * deriv G (β pt₀) =
    s' pt₀ * K (α pt₀) + s pt₀ * (α' pt₀ * deriv K (α pt₀)) at hram1_d
  change β p₀ = w₀ at hβ_p₀
  change α p₀ = k₆ ^ 2 at hα_p₀
  change β pt₀ = 1 - w₀ at hβ_pt₀
  change α pt₀ = u k₆ at hα_pt₀
  change s pt₀ * (1 + k₆) = Real.sqrt 2 * s p₀ at hs_ratio
  rw [hβ_p₀, hα_p₀] at hram0_v hram0_d
  rw [hβ_pt₀, hα_pt₀] at hram1_v hram1_d
  clear hβ_p₀ hα_p₀ hβ_pt₀ hα_pt₀
  have hG_1w₀ : G (1 - w₀) = Real.sqrt 2 * G w₀ := by
    calc
      G (1 - w₀) = s pt₀ * K (u k₆) := hram1_v
      _ = s pt₀ * ((1 + k₆) * K (k₆ ^ 2)) := by rw [← hlanden_val]
      _ = (s pt₀ * (1 + k₆)) * K (k₆ ^ 2) := by ring
      _ = Real.sqrt 2 * (s p₀ * K (k₆ ^ 2)) := by rw [hs_ratio]; ring
      _ = Real.sqrt 2 * G w₀ := by rw [← hram0_v]
  have hsp₀_ne : s p₀ ≠ 0 := by
    dsimp [s]; exact div_ne_zero (by positivity) (Real.sqrt_ne_zero'.mpr (by positivity))
  have hα'p₀_ne : α' p₀ ≠ 0 := by dsimp [α']; positivity
  have hu'k₆_ne : u' k₆ ≠ 0 := by
    dsimp [u']
    have : 0 < 1 - k₆ := by linarith only [hk₆1]
    positivity
  have h1k₆_ne : 1 + k₆ ≠ 0 := by positivity
  have hKp1 : deriv K (k₆ ^ 2) =
      (β' p₀ * deriv G w₀ - s' p₀ * K (k₆ ^ 2)) / (s p₀ * α' p₀) := by
    rw [eq_div_iff (mul_ne_zero hsp₀_ne hα'p₀_ne)]
    linarith only [hram0_d]
  have hKp2 : deriv K (u k₆) =
      (K (k₆ ^ 2) + (1 + k₆) * (2 * k₆ * deriv K (k₆ ^ 2))) / u' k₆ := by
    rw [eq_div_iff hu'k₆_ne]; linarith only [hlanden_der]
  have hGp_1w₀ : deriv G (1 - w₀) = Real.sqrt 2 * deriv G w₀ + (4 / 3 : ℝ) * G w₀ := by
    rw [hram0_v]
    have hmain : β' pt₀ * deriv G (1 - w₀) =
        β' pt₀ * (Real.sqrt 2 * deriv G w₀ + (4 / 3 : ℝ) * (s p₀ * K (k₆ ^ 2))) := by
      rw [hram1_d, hKp2, hKp1]
      have hsr : s pt₀ = Real.sqrt 2 * s p₀ / (1 + k₆) := by
        rw [eq_div_iff h1k₆_ne]; exact hs_ratio
      have hq1_ne : 1 + pt₀ + pt₀ ^ 2 ≠ 0 := by positivity
      have hr1_ne : 1 + 2 * pt₀ ≠ 0 := by positivity
      have hq0_ne : 1 + p₀ + p₀ ^ 2 ≠ 0 := by positivity
      have hr0_ne : 1 + 2 * p₀ ≠ 0 := by positivity
      have hsr' :
          s' pt₀ = (3 * pt₀ * (1 + pt₀) / ((1 + 2 * pt₀) * (1 + pt₀ + pt₀ ^ 2))) * s pt₀ := by
        dsimp [s', s]
        have hsq : Real.sqrt (1 + 2 * pt₀) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        field_simp [hq1_ne, hr1_ne, hsq]
      have hsr0' : s' p₀ = (3 * p₀ * (1 + p₀) / ((1 + 2 * p₀) * (1 + p₀ + p₀ ^ 2))) * s p₀ := by
        dsimp [s', s]
        have hsq : Real.sqrt (1 + 2 * p₀) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        field_simp [hq0_ne, hr0_ne, hsq]
      rw [hsr', hsr0', hsr, ← hlanden_val]
      have hcancel :
          (3 * pt₀ * (1 + pt₀) / ((1 + 2 * pt₀) * (1 + pt₀ + pt₀ ^ 2))) *
              (Real.sqrt 2 * s p₀ / (1 + k₆)) * ((1 + k₆) * K (k₆ ^ 2)) =
            (3 * pt₀ * (1 + pt₀) / ((1 + 2 * pt₀) * (1 + pt₀ + pt₀ ^ 2))) *
              (Real.sqrt 2 * s p₀) * K (k₆ ^ 2) := by
        field_simp [h1k₆_ne]
      rw [hcancel]
      dsimp only [α', β', u']
      convert w_deriv_comb_alg (dG := deriv G w₀) (K0 := K (k₆ ^ 2))
        hk₆0 hk₆1 hp₀0 hsp₀_ne hA_id hC_id using 2
      dsimp only [pt₀, p₀, k₆]
      simp only [mul_div_assoc]
    have hβ'pt₀_ne : β' pt₀ ≠ 0 := by
      dsimp [β']
      have : 0 < 1 - pt₀ := by linarith only [hpt₀1]
      positivity
    exact mul_left_cancel₀ hβ'pt₀_ne hmain
  -- 5. Substitute into W_G(w₀) = √3 / (2π)
  have hwr := wronskian_one_third_two_thirds hw₀0 (by linarith only [hw₀1])
  dsimp only [G] at hG_1w₀ hGp_1w₀ hgauss_val hgauss_der
  rw [hG_1w₀, hGp_1w₀, ← hgauss_val, ← hgauss_der] at hwr
  have hw₀_prod : w₀ * (1 - w₀) = 1 / 8 := by
    dsimp [w₀]; linear_combination -1 / 16 * hs2_sq
  rw [hw₀_prod] at hwr
  have hfinal :
      (1 / 8 : ℝ) * (H (1 / 2) * (Real.sqrt 2 * (2 * Real.sqrt 2 * deriv H (1 / 2)) +
          4 / 3 * H (1 / 2)) +
        Real.sqrt 2 * H (1 / 2) * (2 * Real.sqrt 2 * deriv H (1 / 2))) =
      (1 / 6 : ℝ) * (H (1 / 2) ^ 2 + 6 * H (1 / 2) * deriv H (1 / 2)) := by
    linear_combination (1 / 2 : ℝ) * H (1 / 2) * deriv H (1 / 2) * hs2_sq
  rw [hfinal] at hwr
  dsimp only [H] at hwr
  linear_combination 6 * hwr

/-! ### Cauchy Product Bridge to Lemma 2 (Eq. (2.2)) -/

private lemma ascPochhammer_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    positivity

private lemma real_choose_succ (r : ℝ) (k : ℕ) :
    Ring.choose r (k + 1) = Ring.choose r k * (r - (k : ℝ)) / ((k : ℝ) + 1) := by
  have h := Ring.choose_smul_choose r (Nat.le_add_right k 1)
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at h
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hk1]
  push_cast at h
  linarith

private lemma rat_cast_choose (q : ℚ) (k : ℕ) :
    ((Ring.choose q k : ℚ) : ℝ) = Ring.choose (q : ℝ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rat_choose_succ, real_choose_succ]
    push_cast
    rw [ih]

private lemma neg_one_pow_mul_rat_choose_eq_pochhammer (b : ℚ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-(b : ℝ)) n = (ascPochhammer ℝ n).eval (b : ℝ) / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : Ring.choose (-(b : ℝ)) (n + 1) =
        Ring.choose (-(b : ℝ)) n * (-(b : ℝ) - (n : ℝ)) / ((n : ℝ) + 1) :=
      real_choose_succ (-(b : ℝ)) n
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hstep :
        (-1 : ℝ) ^ n * -1 *
          (Ring.choose (-(b : ℝ)) n * (-(b : ℝ) - (n : ℝ)) / ((n : ℝ) + 1)) =
        ((-1 : ℝ) ^ n * Ring.choose (-(b : ℝ)) n) *
          (-(-(b : ℝ) - (n : ℝ)) / ((n : ℝ) + 1)) := by ring
    rw [pow_succ, hrec, hstep, ih, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp [hn1, hfact]
    ring

private lemma ascPochhammer_eval_one_eq_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private noncomputable def hCoeff (n : ℕ) : ℝ :=
  Ring.choose (-((1 / 6 : ℚ) : ℝ)) n * Ring.choose (-((1 / 3 : ℚ) : ℝ)) n

private lemma hCoeff_eq_ordinaryHypergeometricCoefficient (n : ℕ) :
    hCoeff n = ordinaryHypergeometricCoefficient (1 / 6 : ℝ) (1 / 3) 1 n := by
  have h16 := neg_one_pow_mul_rat_choose_eq_pochhammer (1 / 6) n
  have h13 := neg_one_pow_mul_rat_choose_eq_pochhammer (1 / 3) n
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  dsimp only [hCoeff, ordinaryHypergeometricCoefficient]
  rw [ascPochhammer_eval_one_eq_factorial]
  have hprod :
      ((-1 : ℝ) ^ n * Ring.choose (-((1 / 6 : ℚ) : ℝ)) n) *
        ((-1 : ℝ) ^ n * Ring.choose (-((1 / 3 : ℚ) : ℝ)) n) =
      Ring.choose (-((1 / 6 : ℚ) : ℝ)) n * Ring.choose (-((1 / 3 : ℚ) : ℝ)) n := by
    calc
      ((-1 : ℝ) ^ n * Ring.choose (-((1 / 6 : ℚ) : ℝ)) n) *
          ((-1 : ℝ) ^ n * Ring.choose (-((1 / 3 : ℚ) : ℝ)) n)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            (Ring.choose (-((1 / 6 : ℚ) : ℝ)) n * Ring.choose (-((1 / 3 : ℚ) : ℝ)) n) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [← hprod, h16, h13]
  have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast
  field_simp [hfact]

private lemma hCoeff_nonneg (n : ℕ) : 0 ≤ hCoeff n := by
  rw [hCoeff_eq_ordinaryHypergeometricCoefficient]
  simp only [ordinaryHypergeometricCoefficient]
  have h1 := ascPochhammer_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6) n
  have h2 := ascPochhammer_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3) n
  have h3 := ascPochhammer_pos_of_pos (by norm_num : (0 : ℝ) < 1) n
  positivity

private lemma hasSum_hCoeff_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ hCoeff n * z ^ n) (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z) := by
  simpa only [hCoeff_eq_ordinaryHypergeometricCoefficient] using
    hasSum_ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) (1 : ℝ) (by simpa [Real.norm_eq_abs] using hz)

private lemma hasSum_n_mul_hCoeff_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * hCoeff n * z ^ n)
      (z * deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) z) := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hz' : ‖z‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  rw [deriv_ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) hc hz']
  have hmul := (hasSum_ordinaryHypergeometric (1 / 6 + 1 : ℝ) (1 / 3 + 1) (1 + 1) hz').mul_left
    (z * ((1 / 6 : ℝ) * (1 / 3) / 1))
  rw [show z * ((1 / 6 : ℝ) * (1 / 3) / 1) *
      ordinaryHypergeometric (1 / 6 + 1 : ℝ) (1 / 3 + 1) (1 + 1) z =
    z * ((1 / 6 : ℝ) * (1 / 3) / 1 *
      ordinaryHypergeometric (1 / 6 + 1 : ℝ) (1 / 3 + 1) (1 + 1) z) by ring] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [hCoeff_eq_ordinaryHypergeometricCoefficient]
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_X, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have h1 : ((X + 1 : ℝ[X])).eval (1 / 6 : ℝ) = 1 / 6 + 1 := by simp
  have h2 : ((X + 1 : ℝ[X])).eval (1 / 3 : ℝ) = 1 / 3 + 1 := by simp
  have h3 : ((X + 1 : ℝ[X])).eval (1 : ℝ) = 1 + 1 := by simp
  have hp1 : (ascPochhammer ℝ n).eval (1 / 6 + 1 : ℝ) =
      ((ascPochhammer ℝ n).comp (X + 1)).eval (1 / 6 : ℝ) := by
    rw [Polynomial.eval_comp, h1]
  have hp2 : (ascPochhammer ℝ n).eval (1 / 3 + 1 : ℝ) =
      ((ascPochhammer ℝ n).comp (X + 1)).eval (1 / 3 : ℝ) := by
    rw [Polynomial.eval_comp, h2]
  have hp3 : (ascPochhammer ℝ n).eval (1 + 1 : ℝ) =
      ((ascPochhammer ℝ n).comp (X + 1)).eval (1 : ℝ) := by
    rw [Polynomial.eval_comp, h3]
  rw [hp1, hp2, hp3]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hp3_ne : ((ascPochhammer ℝ n).comp (X + 1)).eval (1 : ℝ) ≠ 0 := by
    rw [← hp3]; exact (ascPochhammer_pos_of_pos (by norm_num : (0 : ℝ) < 1 + 1) n).ne'
  field_simp [hn1, hfact, hp3_ne]

private lemma diagonalBinomCoeff_eq_antidiagonal (n : ℕ) :
    (diagonalBinomCoeff n : ℝ) = ∑ k ∈ Finset.range (n + 1), hCoeff k * hCoeff (n - k) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (diagonalBinomCoeff_def n)
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [hCoeff, rat_cast_choose]
  norm_num
  ring

private lemma hasSum_diagonalBinomCoeff_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (diagonalBinomCoeff n : ℝ) * z ^ n)
      ((ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z) ^ 2) := by
  have hs := hasSum_hCoeff_mul_pow hz
  have hnorm : Summable (fun n : ℕ ↦ ‖hCoeff n * z ^ n‖) := by
    refine (hasSum_hCoeff_mul_pow (z := |z|) (by rwa [abs_abs])).summable.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hCoeff_nonneg n), abs_pow]
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (f := fun k : ℕ ↦ hCoeff k * z ^ k)
    (g := fun k : ℕ ↦ hCoeff k * z ^ k)
    hnorm hnorm
  rw [hs.tsum_eq, ← sq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [diagonalBinomCoeff_eq_antidiagonal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  symm
  calc
    (hCoeff k * z ^ k) * (hCoeff (n - k) * z ^ (n - k))
      = hCoeff k * hCoeff (n - k) * (z ^ k * z ^ (n - k)) := by ring
    _ = hCoeff k * hCoeff (n - k) * z ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]

private lemma hasSum_n_mul_diagonalBinomCoeff_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (diagonalBinomCoeff n : ℝ) * z ^ n)
      (2 * z * ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z *
        deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) z) := by
  have hs1 := hasSum_hCoeff_mul_pow hz
  have hs2 := hasSum_n_mul_hCoeff_mul_pow hz
  have hnorm1 : Summable (fun n : ℕ ↦ ‖hCoeff n * z ^ n‖) := by
    refine (hasSum_hCoeff_mul_pow (z := |z|) (by rwa [abs_abs])).summable.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hCoeff_nonneg n), abs_pow]
  have hnorm2 : Summable (fun n : ℕ ↦ ‖(n : ℝ) * hCoeff n * z ^ n‖) := by
    refine (hasSum_n_mul_hCoeff_mul_pow (z := |z|) (by rwa [abs_abs])).summable.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (hCoeff_nonneg n), abs_pow]
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (f := fun k : ℕ ↦ hCoeff k * z ^ k)
    (g := fun k : ℕ ↦ (k : ℝ) * hCoeff k * z ^ k)
    hnorm1 hnorm2
  rw [hs1.tsum_eq, hs2.tsum_eq] at hprod
  have hmul2 := hprod.mul_right (2 : ℝ)
  rw [show (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z *
      (z * deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) z)) * 2 =
    2 * z * ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z *
      deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) z by ring] at hmul2
  refine hmul2.congr_fun fun n ↦ ?_
  let S₁ : ℝ := ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (hCoeff k * hCoeff (n - k))
  let S₂ : ℝ := ∑ k ∈ Finset.range (n + 1), ((n - k : ℕ) : ℝ) * (hCoeff k * hCoeff (n - k))
  have href : S₁ = S₂ := by
    dsimp only [S₁, S₂]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : n + 1 - 1 - k = n - k := by omega
    have hsub2 : n - (n - k) = k := by omega
    rw [hsub1, hsub2, mul_comm (hCoeff (n - k)) (hCoeff k)]
  have hsum12 : S₁ + S₂ = (n : ℝ) * (diagonalBinomCoeff n : ℝ) := by
    dsimp only [S₁, S₂]
    rw [← Finset.sum_add_distrib, diagonalBinomCoeff_eq_antidiagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hadd : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hkn
    calc
      (k : ℝ) * (hCoeff k * hCoeff (n - k)) + ((n - k : ℕ) : ℝ) * (hCoeff k * hCoeff (n - k))
        = ((k : ℝ) + ((n - k : ℕ) : ℝ)) * (hCoeff k * hCoeff (n - k)) := by ring
      _ = (n : ℝ) * (hCoeff k * hCoeff (n - k)) := by rw [hadd]
  have hS₂ : S₂ * 2 = (n : ℝ) * (diagonalBinomCoeff n : ℝ) := by linarith
  have hterm :
      (∑ k ∈ Finset.range (n + 1),
        (hCoeff k * z ^ k) * (((n - k : ℕ) : ℝ) * hCoeff (n - k) * z ^ (n - k))) =
      S₂ * z ^ n := by
    dsimp only [S₂]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc
      (hCoeff k * z ^ k) * (((n - k : ℕ) : ℝ) * hCoeff (n - k) * z ^ (n - k))
        = ((n - k : ℕ) : ℝ) * (hCoeff k * hCoeff (n - k)) * (z ^ k * z ^ (n - k)) := by ring
      _ = ((n - k : ℕ) : ℝ) * (hCoeff k * hCoeff (n - k)) * z ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hterm]
  symm
  calc
    S₂ * z ^ n * 2 = (S₂ * 2) * z ^ n := by ring
    _ = (n : ℝ) * (diagonalBinomCoeff n : ℝ) * z ^ n := by rw [hS₂]

/-- **Lemma 2** (Eq. (2.2), Section 2 of `arXiv:2604.03327`), `HasSum` form:
Guillera's Ramanujan-type series converges to `1 / π`. -/
theorem guillera_ramanujan_series :
    HasSum guilleraTerm (1 / Real.pi) := by
  have hz : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hs0 := hasSum_diagonalBinomCoeff_mul_pow hz
  have hs1 := (hasSum_n_mul_diagonalBinomCoeff_mul_pow hz).mul_left (6 : ℝ)
  have hcomb := hs1.add hs0
  have hid := hypergeom_one_sixth_one_third_half_identity
  have hrhs :
      6 * (2 * (1 / 2 : ℝ) * ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 (1 / 2) *
        deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) (1 / 2)) +
      (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 (1 / 2)) ^ 2 =
      3 * Real.sqrt 3 / Real.pi := by
    linarith
  rw [hrhs] at hcomb
  have hscaled := hcomb.mul_left (1 / (3 * Real.sqrt 3))
  have hs3_ne : 3 * Real.sqrt 3 ≠ 0 := by positivity
  rw [show (1 / (3 * Real.sqrt 3)) * (3 * Real.sqrt 3 / Real.pi) = 1 / Real.pi by
    field_simp [hs3_ne, Real.pi_ne_zero]] at hscaled
  refine hscaled.congr_fun fun k ↦ ?_
  have h108 : (108 : ℝ) ^ k ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hlem : (diagonalBinomCoeff k : ℝ) =
      ((Nat.choose (2 * k) k : ℝ) ^ 2 * (Nat.choose (3 * k) k : ℝ)) / (108 : ℝ) ^ k := by
    rw [eq_div_iff h108, mul_comm, lemma_one_real]
  rw [guilleraTerm_def,
    show (ascPochhammer ℝ k).eval (1 / 2) * (ascPochhammer ℝ k).eval (1 / 3) *
        (ascPochhammer ℝ k).eval (2 / 3) / ((2 : ℝ) ^ k * (k ! : ℝ) ^ 3) =
      ((ascPochhammer ℝ k).eval (1 / 2) * (ascPochhammer ℝ k).eval (1 / 3) *
        (ascPochhammer ℝ k).eval (2 / 3) / (k ! : ℝ) ^ 3) / (2 : ℝ) ^ k by ring,
    ← central_binom_div_108_pow_eq_pochhammer, hlem]
  field_simp [hs3_ne, h108, h2]
  rw [mul_assoc, ← mul_pow]
  norm_num

/-- **Lemma 2** (Eq. (2.2), Section 2 of `arXiv:2604.03327`), `tsum` form:
`∑' k : ℕ, guilleraTerm k = 1 / π`. -/
theorem guillera_ramanujan_tsum :
    ∑' k : ℕ, guilleraTerm k = 1 / Real.pi :=
  guillera_ramanujan_series.tsum_eq

end

end Papers.arxiv_2604_03327
