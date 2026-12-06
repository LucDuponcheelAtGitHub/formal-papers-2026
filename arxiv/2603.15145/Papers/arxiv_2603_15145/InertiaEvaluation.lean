module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander G. Huisman, "The moment of inertia
   tensor of an oloid", arXiv:2603.15145, https://arxiv.org/abs/2603.15145. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15145.DivergenceBridge
public import TauCeti.Analysis.SpecialFunctions.ArithmeticGeometricMean

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.AGM.SecondKind
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss

/-!
# Closed-Form Moment of Inertia Tensor, AGM Representation, and Numerical Bounds

This module combines the geometric symmetry reductions (`Geometry.lean`), elliptic integral
evaluations (`EllipticIntegrals.lean`), 3D solid Jacobian reduction (`SolidReduction.lean`), and
2D divergence-theorem bridge (`DivergenceBridge.lean`) to prove the main closed-form results of
Huisman (`arXiv:2603.15145`): the oloid volume $V$, the diagonalized moment of inertia tensor with
principal moments $I_{xx}$ and $I_{yy} = I_{zz}$ in terms of complete elliptic integrals $K(3/4)$
and $E(3/4)$, the $r^5$ scaling law for radius-$r$ oloids, Gauss's arithmetic-geometric mean (AGM)
formulas with quadratic convergence bounds, and certified 14- and 20-digit numerical bounds matching
the published decimal expansions.

## Main declarations

* `Papers.arxiv_2603_15145.unitOloidVolume_eq_elliptic`,
  `Papers.arxiv_2603_15145.unitOloidVolume_eq_param_elliptic`,
  `Papers.arxiv_2603_15145.oloidVolume_eq_elliptic`: closed-form oloid volume in terms of
  $K(3/4)$ and $E(3/4)$.
* `Papers.arxiv_2603_15145.unitOloidInertia_xx_eq_elliptic_via_divergence`,
  `Papers.arxiv_2603_15145.unitOloidInertia_yy_eq_elliptic_via_divergence`: derivation of
  $I_{xx}$ and $I_{yy}$ following the paper's divergence-theorem route.
* `Papers.arxiv_2603_15145.unitOloidInertia_xx_eq_elliptic`,
  `Papers.arxiv_2603_15145.unitOloidInertia_yy_eq_elliptic`,
  `Papers.arxiv_2603_15145.unitOloidInertia_zz_eq_elliptic`,
  `Papers.arxiv_2603_15145.unitOloidInertia_eq_closed_form_diagonal`,
  `Papers.arxiv_2603_15145.oloidInertia_eq_closed_form_diagonal`: closed-form diagonal moment of
  inertia tensors for unit and radius-$r$ oloids.
* `Papers.arxiv_2603_15145.legendreK_sqrt_three_div_two_eq_agm`,
  `Papers.arxiv_2603_15145.legendreEc_sqrt_three_div_two_eq_agm_tsum`,
  `Papers.arxiv_2603_15145.agmSequences_oloid_quadratic_bound`: AGM representations and
  quadratic convergence bound at $(a_0, b_0) = (1, 1/2)$.
* `Papers.arxiv_2603_15145.unitOloidVolume_bounds`,
  `Papers.arxiv_2603_15145.unitOloidInertia_xx_bounds`,
  `Papers.arxiv_2603_15145.unitOloidInertia_yy_bounds`,
  `Papers.arxiv_2603_15145.unitOloidInertia_zz_bounds`: certified decimal bounds matching
  $V = 3.05241846842437\ldots$, $I_{xx} = 0.76535025749314262939\ldots$, and
  $I_{yy} = I_{zz} = 1.45551287346920034498\ldots$.

## Source correspondence

* `paper.tex`:
  - Section 1 (Eqs. 51, 55--56, lines 50--57): `unitOloidVolume_eq_elliptic`,
    `unitOloidVolume_eq_param_elliptic`, `unitOloidVolume_bounds`.
  - Section 1 (Eqs. 64, 127--133, lines 63--65, 125--133):
    `unitOloidInertia_xx_eq_elliptic_via_divergence`,
    `unitOloidInertia_yy_eq_elliptic_via_divergence`,
    `unitOloidInertia_eq_closed_form_diagonal`, `oloidInertia_eq_closed_form_diagonal`,
    `legendreK_sqrt_three_div_two_eq_agm`, `legendreEc_sqrt_three_div_two_eq_agm_tsum`,
    `agmSequences_oloid_quadratic_bound`, `unitOloidInertia_xx_bounds`,
    `unitOloidInertia_yy_bounds`, `unitOloidInertia_zz_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_15145

open Filter MeasureTheory

/-! ### Closed-form volume and moment of inertia tensor -/

/-- Closed-form volume of the unit oloid:
$V = \frac{2}{3} K(\sqrt{3}/2) + \frac{4}{3} E(\sqrt{3}/2)$ (corresponding to parameter
$m = k^2 = 3/4$). -/
theorem unitOloidVolume_eq_elliptic :
    unitOloidVolume =
      (2 / 3) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) +
        (4 / 3) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) := by
  rw [unitOloidVolume_eq_t_integral, integral_oloid_volume_t]

/-- Closed-form volume of the unit oloid written directly in Huisman's parameter-$m = 3/4$
elliptic integral convention (Eqs. 51, 55--56). -/
theorem unitOloidVolume_eq_param_elliptic :
    unitOloidVolume =
      (2 / 3) * (∫ θ in (0 : ℝ)..Real.pi / 2,
          1 / Real.sqrt (1 - (3 / 4) * Real.sin θ ^ 2)) +
        (4 / 3) * (∫ θ in (0 : ℝ)..Real.pi / 2,
          Real.sqrt (1 - (3 / 4) * Real.sin θ ^ 2)) := by
  rw [unitOloidVolume_eq_elliptic, legendreK_sqrt_three_div_two_eq_inv_sqrt,
    legendreEc_sqrt_three_div_two_eq_sqrt]

private theorem oloid_k_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linarith [show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 by ring]

private theorem oloid_k_sq_lt_one : (Real.sqrt 3 / 2) ^ 2 < 1 := by
  rw [oloid_k_sq]
  norm_num

/-- Positivity of `unitOloidVolume`. -/
theorem unitOloidVolume_pos : 0 < unitOloidVolume := by
  rw [unitOloidVolume_eq_elliptic]
  have hk : 0 < TauCeti.Real.legendreK (Real.sqrt 3 / 2) :=
    TauCeti.Real.legendreK_pos oloid_k_sq_lt_one
  have he : 0 < TauCeti.Real.legendreEc (Real.sqrt 3 / 2) :=
    TauCeti.Real.legendreEc_pos (Real.sqrt 3 / 2)
  positivity

/-- Closed-form volume of the oloid of radius $r > 0$. -/
theorem oloidVolume_eq_elliptic {r : ℝ} (hr : 0 < r) :
    oloidVolume r =
      r ^ 3 * ((2 / 3) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) +
        (4 / 3) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2)) := by
  rw [oloidVolume_eq_rpow_three hr, unitOloidVolume_eq_elliptic]

/-- Closed-form evaluation of $I_{xx}$ derived via the divergence theorem, surface
parametrization, Fubini interchange, polynomial $m$-integration, and elliptic FTC:
$I_{xx} = \frac{32}{45} E(\sqrt{3}/2) - \frac{2}{45} K(\sqrt{3}/2)$. -/
theorem unitOloidInertia_xx_eq_elliptic_via_divergence :
    unitOloidInertia 0 0 =
      (32 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
        (2 / 45) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) := by
  rw [unitOloidInertia_xx_eq_trig_integral_via_divergence, integral_oloid_surface_ixx_t]

/-- Closed-form evaluation of $I_{yy}$ derived via the divergence theorem, surface
parametrization, Fubini interchange, polynomial $m$-integration, and elliptic FTC:
$I_{yy} = \frac{71}{45} E(\sqrt{3}/2) - \frac{19}{90} K(\sqrt{3}/2)$. -/
theorem unitOloidInertia_yy_eq_elliptic_via_divergence :
    unitOloidInertia 1 1 =
      (71 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
        (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) := by
  rw [unitOloidInertia_yy_eq_trig_integral_via_divergence, integral_oloid_surface_iyy_t]

/-- Closed-form evaluation of $I_{xx}$ via the 3D solid Jacobian reduction (confirming exact
agreement with `unitOloidInertia_xx_eq_elliptic_via_divergence`). -/
theorem unitOloidInertia_xx_eq_elliptic :
    unitOloidInertia 0 0 =
      (32 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
        (2 / 45) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) := by
  rw [unitOloidInertia_xx_eq_t_integral, integral_oloid_volume_ixx_t]

/-- Closed-form evaluation of $I_{yy}$ via the 3D solid Jacobian reduction (confirming exact
agreement with `unitOloidInertia_yy_eq_elliptic_via_divergence`). -/
theorem unitOloidInertia_yy_eq_elliptic :
    unitOloidInertia 1 1 =
      (71 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
        (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) := by
  rw [unitOloidInertia_yy_eq_t_integral, integral_oloid_volume_iyy_t]

/-- Closed-form evaluation of $I_{zz} = I_{yy}$. -/
theorem unitOloidInertia_zz_eq_elliptic :
    unitOloidInertia 2 2 =
      (71 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
        (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) := by
  rw [unitOloidInertia_zz_eq_yy, unitOloidInertia_yy_eq_elliptic_via_divergence]

/-- Closed-form $I_{xx}$ expressed directly in Huisman's parameter-$m = 3/4$ integral
convention. -/
theorem unitOloidInertia_xx_eq_param_elliptic :
    unitOloidInertia 0 0 =
      (32 / 45) * (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sqrt (1 - (3 / 4) * Real.sin θ ^ 2)) -
        (2 / 45) * (∫ θ in (0 : ℝ)..Real.pi / 2,
          1 / Real.sqrt (1 - (3 / 4) * Real.sin θ ^ 2)) := by
  rw [unitOloidInertia_xx_eq_elliptic_via_divergence,
    legendreEc_sqrt_three_div_two_eq_sqrt, legendreK_sqrt_three_div_two_eq_inv_sqrt]

/-- Closed-form $I_{yy}$ expressed directly in Huisman's parameter-$m = 3/4$ integral
convention. -/
theorem unitOloidInertia_yy_eq_param_elliptic :
    unitOloidInertia 1 1 =
      (71 / 45) * (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sqrt (1 - (3 / 4) * Real.sin θ ^ 2)) -
        (19 / 90) * (∫ θ in (0 : ℝ)..Real.pi / 2,
          1 / Real.sqrt (1 - (3 / 4) * Real.sin θ ^ 2)) := by
  rw [unitOloidInertia_yy_eq_elliptic_via_divergence,
    legendreEc_sqrt_three_div_two_eq_sqrt, legendreK_sqrt_three_div_two_eq_inv_sqrt]

/-- Complete closed-form diagonal moment of inertia tensor of the unit oloid
(Eqs. 64, 127--128). -/
theorem unitOloidInertia_eq_closed_form_diagonal :
    unitOloidInertia =
      Matrix.diagonal
        ![(32 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
            (2 / 45) * TauCeti.Real.legendreK (Real.sqrt 3 / 2),
          (71 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
            (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2),
          (71 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
            (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2)] := by
  rw [unitOloidInertia_eq_diagonal, unitOloidInertia_xx_eq_elliptic_via_divergence,
    unitOloidInertia_yy_eq_elliptic_via_divergence]

/-- Complete closed-form moment of inertia tensor $I(r) = r^5 I(1)$ for an oloid of radius
$r > 0$ and uniform unit density (Eq. 132). -/
theorem oloidInertia_eq_closed_form_diagonal {r : ℝ} (hr : 0 < r) :
    Dynamics.setInertiaTensor 1 (oloid r) =
      r ^ 5 • Matrix.diagonal
        ![(32 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
            (2 / 45) * TauCeti.Real.legendreK (Real.sqrt 3 / 2),
          (71 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
            (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2),
          (71 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
            (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2)] := by
  rw [oloidInertia_eq_rpow_five hr, unitOloidInertia_eq_closed_form_diagonal]

/-- Complete closed-form moment of inertia tensor for an oloid of radius $r > 0$ and uniform
density $\rho$. -/
theorem oloidInertia_smul_density_closed_form {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    Dynamics.setInertiaTensor ρ (oloid r) =
      (ρ * r ^ 5) • Matrix.diagonal
        ![(32 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
            (2 / 45) * TauCeti.Real.legendreK (Real.sqrt 3 / 2),
          (71 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
            (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2),
          (71 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
            (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2)] := by
  rw [oloidInertia_smul_density hr ρ, unitOloidInertia_eq_closed_form_diagonal]

/-! ### Gauss arithmetic-geometric mean (AGM) formulas and quadratic convergence -/

private theorem sqrt_one_sub_k_sq_eq_half :
    Real.sqrt (1 - (Real.sqrt 3 / 2) ^ 2) = 1 / 2 := by
  rw [oloid_k_sq]
  have h : (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma coe_nnreal_sqrt (z : NNReal) :
    ((NNReal.sqrt z : NNReal) : ℝ) = Real.sqrt (z : ℝ) := by
  have hz : ((NNReal.sqrt z : NNReal) : ℝ) ^ 2 = (z : ℝ) := by
    have h := (NNReal.sqrt_eq_iff_eq_sq (x := z) (y := NNReal.sqrt z)).mp rfl
    exact_mod_cast h.symm
  rw [← hz, Real.sqrt_sq (NNReal.coe_nonneg _)]

private theorem nnreal_sqrt_toNNReal_one_sub_k_sq_eq_half :
    NNReal.sqrt (Real.toNNReal (1 - (Real.sqrt 3 / 2) ^ 2)) = (1 / 2 : NNReal) := by
  rw [oloid_k_sq]
  have h : Real.toNNReal (1 - 3 / 4 : ℝ) = (1 / 2 : NNReal) ^ 2 := by
    ext
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  rw [h, NNReal.sqrt_sq]

/-- Gauss's AGM formula for $K(\sqrt{3}/2) = \frac{\pi}{2\,\mathrm{AGM}(1, 1/2)}$. -/
theorem legendreK_sqrt_three_div_two_eq_agm :
    TauCeti.Real.legendreK (Real.sqrt 3 / 2) =
      Real.pi / (2 * (NNReal.agm (1 : NNReal) (1 / 2 : NNReal) : ℝ)) := by
  rw [TauCeti.Real.legendreK_eq_pi_div_two_mul_agm oloid_k_sq_lt_one, sqrt_one_sub_k_sq_eq_half]
  have hhalf : Real.toNNReal (1 / 2 : ℝ) = (1 / 2 : NNReal) := by
    ext
    simp
  rw [hhalf]

/-- Gauss-Legendre AGM series representation for $E(\sqrt{3}/2)$ in terms of $K(\sqrt{3}/2)$ and
the quadratically convergent sequence `NNReal.agmSequences 1 (1 / 2)`. -/
theorem legendreEc_sqrt_three_div_two_eq_agm_tsum :
    TauCeti.Real.legendreEc (Real.sqrt 3 / 2) =
      TauCeti.Real.legendreK (Real.sqrt 3 / 2) *
        (5 / 8 - ∑' n : ℕ, (2 : ℝ) ^ n *
          (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2)) := by
  rw [TauCeti.Real.legendreEc_eq_agm_tsum oloid_k_sq_lt_one,
    nnreal_sqrt_toNNReal_one_sub_k_sq_eq_half, oloid_k_sq]
  norm_num

/-- Quadratic convergence bound for the AGM iteration starting at $(1, 1/2)$:
$b_n - a_n \le 4 \cdot (1/8)^{2^{n+1}}$. -/
theorem agmSequences_oloid_quadratic_bound (n : ℕ) :
    (NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 -
      (NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 ≤
        4 * (1 / 8 : NNReal) ^ (2 ^ (n + 1)) := by
  have hy : (0 : NNReal) < 1 / 2 := by norm_num
  have hxy : (1 / 2 : NNReal) ≤ 1 := by norm_num
  have h := NNReal.agmSequences_snd_sub_fst_le hy hxy n
  have h8 : (8 : NNReal) * (1 / 2) = 4 := by norm_num
  have hdiv : ((1 : NNReal) - 1 / 2) / 4 = 1 / 8 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_div, NNReal.coe_sub (by norm_num)]
    norm_num
  rw [h8, hdiv] at h
  exact h

/-! ### Certified numerical bounds via 5 AGM steps and 20-digit $\pi$ bounds -/

private lemma agm_step_bracket {x y : NNReal} {n : ℕ}
    (la ha lb hb L H : ℝ)
    (hla0 : 0 ≤ la) (hlb0 : 0 ≤ lb) (hH0 : 0 ≤ H)
    (ha_lo : la ≤ ((NNReal.agmSequences x y n).1 : ℝ))
    (ha_hi : ((NNReal.agmSequences x y n).1 : ℝ) ≤ ha)
    (hb_lo : lb ≤ ((NNReal.agmSequences x y n).2 : ℝ))
    (hb_hi : ((NNReal.agmSequences x y n).2 : ℝ) ≤ hb)
    (hsq_lo : L ^ 2 ≤ la * lb) (hsq_hi : ha * hb ≤ H ^ 2) :
    (L ≤ ((NNReal.agmSequences x y (n + 1)).1 : ℝ) ∧
      ((NNReal.agmSequences x y (n + 1)).1 : ℝ) ≤ H) ∧
    ((la + lb) / 2 ≤ ((NNReal.agmSequences x y (n + 1)).2 : ℝ) ∧
      ((NNReal.agmSequences x y (n + 1)).2 : ℝ) ≤ (ha + hb) / 2) := by
  rw [NNReal.agmSequences_succ']
  simp only [coe_nnreal_sqrt, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  refine ⟨⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨hH0, ?_⟩⟩, ?_, ?_⟩
  · exact hsq_lo.trans (mul_le_mul ha_lo hb_lo hlb0 (NNReal.coe_nonneg _))
  · exact (mul_le_mul ha_hi hb_hi (NNReal.coe_nonneg _)
      (hla0.trans (ha_lo.trans ha_hi))).trans hsq_hi
  · linarith
  · linarith

private lemma agm_term_bracket {x y : NNReal} {n : ℕ}
    {la ha lb hb : ℝ}
    (ha_lo : la ≤ ((NNReal.agmSequences x y n).1 : ℝ))
    (ha_hi : ((NNReal.agmSequences x y n).1 : ℝ) ≤ ha)
    (hb_lo : lb ≤ ((NNReal.agmSequences x y n).2 : ℝ))
    (hb_hi : ((NNReal.agmSequences x y n).2 : ℝ) ≤ hb)
    (hd_nonneg : 0 ≤ lb - ha) :
    (2 : ℝ) ^ (n + 1) * ((lb - ha) ^ 2 / 4) ≤
        (2 : ℝ) ^ (n + 1) *
          (((NNReal.agmSequences x y (n + 1)).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences x y (n + 1)).1 : ℝ) ^ 2) ∧
      (2 : ℝ) ^ (n + 1) *
          (((NNReal.agmSequences x y (n + 1)).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences x y (n + 1)).1 : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (n + 1) * ((hb - la) ^ 2 / 4) := by
  rw [NNReal.agmSequences_succ_snd_sq_sub_fst_sq]
  have h1 : lb - ha ≤
      ((NNReal.agmSequences x y n).2 : ℝ) - ((NNReal.agmSequences x y n).1 : ℝ) := by
    linarith
  have h2 : ((NNReal.agmSequences x y n).2 : ℝ) - ((NNReal.agmSequences x y n).1 : ℝ) ≤
      hb - la := by
    linarith
  have hsq1 : (lb - ha) ^ 2 ≤
      (((NNReal.agmSequences x y n).2 : ℝ) - ((NNReal.agmSequences x y n).1 : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith) h1
  have hsq2 :
      (((NNReal.agmSequences x y n).2 : ℝ) - ((NNReal.agmSequences x y n).1 : ℝ)) ^ 2 ≤
      (hb - la) ^ 2 :=
    sq_le_sq' (by linarith) h2
  have h2pow : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
  constructor <;> exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by assumption) (by norm_num)) h2pow

private lemma thirty_two_add_le_two_pow_add_five (k : ℕ) : 32 + k ≤ 2 ^ (k + 5) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc
      32 + (k + 1) ≤ (32 + k) + (32 + k) := by omega
      _ = 2 * (32 + k) := by ring
      _ ≤ 2 * 2 ^ (k + 5) := by omega
      _ = 2 ^ ((k + 1) + 5) := by ring

private lemma agm_oloid_tail_bound :
    (∑' k : ℕ, (2 : ℝ) ^ (k + 5) *
        (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 5)).2 : ℝ) ^ 2 -
          ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 5)).1 : ℝ) ^ 2)) ≤
      1 / (2 : ℝ) ^ 150 := by
  let g : ℕ → ℝ := fun k ↦ (128 * (1 / 8 : ℝ) ^ 64) * (1 / 32 : ℝ) ^ k
  have hg_sum : Summable g :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ k : ℕ,
      (2 : ℝ) ^ (k + 5) *
          (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 5)).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 5)).1 : ℝ) ^ 2) ≤
        g k := by
    intro k
    have hsucc := NNReal.agmSequences_succ_snd_sq_sub_fst_sq (1 : NNReal) (1 / 2 : NNReal) (k + 4)
    rw [show k + 4 + 1 = k + 5 by ring] at hsucc
    rw [hsucc]
    have hle_nn := agmSequences_oloid_quadratic_bound (k + 4)
    have hdiff_nonneg : 0 ≤ ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).2 : ℝ) -
        ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).1 : ℝ) := by
      have hfs := NNReal.agmSequences_fst_le_snd (x := (1 : NNReal)) (y := (1 / 2 : NNReal))
        (k + 4) (k + 4)
      exact sub_nonneg.mpr (by exact_mod_cast hfs)
    have hdiff_le : ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).2 : ℝ) -
        ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).1 : ℝ) ≤
        4 * (1 / 8 : ℝ) ^ (2 ^ (k + 5)) := by
      have hcast : ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).2 -
          (NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).1 : NNReal) ≤
          4 * (1 / 8 : NNReal) ^ (2 ^ (k + 5)) := by
        simpa [show k + 4 + 1 = k + 5 by ring] using hle_nn
      have hcoe : (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).2 -
          (NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).1 : NNReal) : ℝ) ≤
          ((4 * (1 / 8 : NNReal) ^ (2 ^ (k + 5)) : NNReal) : ℝ) := hcast
      have hsub_coe : (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).2 -
          (NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).1 : NNReal) : ℝ) =
          ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).2 : ℝ) -
            ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).1 : ℝ) := by
        have hfs := NNReal.agmSequences_fst_le_snd (x := (1 : NNReal)) (y := (1 / 2 : NNReal))
          (k + 4) (k + 4)
        exact NNReal.coe_sub hfs
      rw [hsub_coe] at hcoe
      simpa using hcoe
    have hexp_le : (1 / 8 : ℝ) ^ (2 ^ (k + 5)) ≤ (1 / 8 : ℝ) ^ (32 + k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (thirty_two_add_le_two_pow_add_five k)
    have hdiff_le2 : ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).2 : ℝ) -
        ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).1 : ℝ) ≤
        4 * ((1 / 8 : ℝ) ^ 32 * (1 / 8 : ℝ) ^ k) := by
      have h1 : (1 / 8 : ℝ) ^ (32 + k) = (1 / 8 : ℝ) ^ 32 * (1 / 8 : ℝ) ^ k := pow_add _ _ _
      linarith [show 4 * (1 / 8 : ℝ) ^ (2 ^ (k + 5)) ≤ 4 * (1 / 8 : ℝ) ^ (32 + k) by linarith]
    have hsq : (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).2 : ℝ) -
        ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).1 : ℝ)) ^ 2 ≤
        (4 * ((1 / 8 : ℝ) ^ 32 * (1 / 8 : ℝ) ^ k)) ^ 2 :=
      sq_le_sq' (by linarith) hdiff_le2
    have hfull : (2 : ℝ) ^ (k + 5) *
        ((((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).2 : ℝ) -
          ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 4)).1 : ℝ)) ^ 2 / 4) ≤
        (2 : ℝ) ^ (k + 5) * ((4 * ((1 / 8 : ℝ) ^ 32 * (1 / 8 : ℝ) ^ k)) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by norm_num)) (by positivity)
    refine hfull.trans_eq ?_
    dsimp [g]
    have hp2 : (2 : ℝ) ^ (k + 5) = 32 * (2 : ℝ) ^ k := by rw [pow_add]; ring
    have hp64 : ((1 / 8 : ℝ) ^ 32) ^ 2 = (1 / 8 : ℝ) ^ 64 := by rw [← pow_mul]
    have hpk : ((1 / 8 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ k = (1 / 32 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
      norm_num
    calc
      (2 : ℝ) ^ (k + 5) * ((4 * ((1 / 8 : ℝ) ^ 32 * (1 / 8 : ℝ) ^ k)) ^ 2 / 4)
        = (32 * (2 : ℝ) ^ k) * (4 * (((1 / 8 : ℝ) ^ 32) ^ 2 * ((1 / 8 : ℝ) ^ k) ^ 2)) := by
          rw [hp2]; ring
      _ = (128 * (1 / 8 : ℝ) ^ 64) * (((1 / 8 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ k) := by
          rw [hp64]; ring
      _ = (128 * (1 / 8 : ℝ) ^ 64) * (1 / 32 : ℝ) ^ k := by rw [hpk]
  have hf_sum : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (k + 5) *
      (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 5)).2 : ℝ) ^ 2 -
        ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 5)).1 : ℝ) ^ 2)) := by
    have hs_all := (TauCeti.Real.hasSum_legendreEc_agm oloid_k_sq_lt_one).summable
    have hs' : Summable (fun n : ℕ ↦ (2 : ℝ) ^ n *
        (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
          ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2)) := by
      simpa only [nnreal_sqrt_toNNReal_one_sub_k_sq_eq_half] using hs_all
    exact (summable_nat_add_iff 5).mpr hs'
  have htsum_le : (∑' k : ℕ, (2 : ℝ) ^ (k + 5) *
      (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 5)).2 : ℝ) ^ 2 -
        ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 5)).1 : ℝ) ^ 2)) ≤
      ∑' k : ℕ, g k :=
    hf_sum.tsum_le_tsum hle hg_sum
  have hg_val : ∑' k : ℕ, g k = (128 * (1 / 8 : ℝ) ^ 64) * (1 - 1 / 32)⁻¹ := by
    dsimp [g]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  rw [hg_val] at htsum_le
  exact htsum_le.trans (by norm_num)

private lemma agm_oloid_K_and_S_bounds :
    (21565156474996432354368288 / 10 ^ 25 : ℝ) ≤ TauCeti.Real.legendreK (Real.sqrt 3 / 2) ∧
      TauCeti.Real.legendreK (Real.sqrt 3 / 2) ≤
        (21565156474996432354437729 / 10 ^ 25 : ℝ) ∧
      (634200137974376201965444 / 10 ^ 25 : ℝ) ≤
        (∑' n : ℕ, (2 : ℝ) ^ n *
          (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2)) ∧
      (∑' n : ℕ, (2 : ℝ) ^ n *
          (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2)) ≤
        (634200137974376201965449 / 10 ^ 25 : ℝ) := by
  let a0_lo : ℝ := 70710678118654752440084 / 10 ^ 23
  let a0_hi : ℝ := 70710678118654752440085 / 10 ^ 23
  let b0_lo : ℝ := 3 / 4
  let b0_hi : ℝ := 3 / 4
  have h0a_lo : a0_lo ≤ ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) 0).1 : ℝ) := by
    rw [NNReal.agmSequences_zero, coe_nnreal_sqrt]
    refine Real.le_sqrt_of_sq_le ?_
    dsimp [a0_lo]; norm_num
  have h0a_hi : ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) 0).1 : ℝ) ≤ a0_hi := by
    rw [NNReal.agmSequences_zero, coe_nnreal_sqrt]
    refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩ <;> [dsimp [a0_hi]; dsimp [a0_hi]] <;> norm_num
  have h0b_lo : b0_lo ≤ ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) 0).2 : ℝ) := by
    rw [NNReal.agmSequences_zero]; dsimp [b0_lo]; norm_num
  have h0b_hi : ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) 0).2 : ℝ) ≤ b0_hi := by
    rw [NNReal.agmSequences_zero]; dsimp [b0_hi]; norm_num
  let a1_lo : ℝ := 72823765756098513042557 / 10 ^ 23
  let a1_hi : ℝ := 72823765756098513042559 / 10 ^ 23
  let b1_lo : ℝ := (a0_lo + b0_lo) / 2
  let b1_hi : ℝ := (a0_hi + b0_hi) / 2
  have h1 := agm_step_bracket a0_lo a0_hi b0_lo b0_hi a1_lo a1_hi
    (by dsimp [a0_lo]; norm_num) (by dsimp [b0_lo]; norm_num)
    (by dsimp [a1_hi]; norm_num) h0a_lo h0a_hi h0b_lo h0b_hi
    (by dsimp [a1_lo, a0_lo, b0_lo]; norm_num) (by dsimp [a0_hi, b0_hi, a1_hi]; norm_num)
  let a2_lo : ℝ := 72839550696977747309708 / 10 ^ 23
  let a2_hi : ℝ := 72839550696977747309710 / 10 ^ 23
  let b2_lo : ℝ := (a1_lo + b1_lo) / 2
  let b2_hi : ℝ := (a1_hi + b1_hi) / 2
  have h2 := agm_step_bracket a1_lo a1_hi b1_lo b1_hi a2_lo a2_hi
    (by dsimp [a1_lo]; norm_num) (by dsimp [b1_lo, a0_lo, b0_lo]; norm_num)
    (by dsimp [a2_hi]; norm_num) h1.1.1 h1.1.2 h1.2.1 h1.2.2
    (by dsimp [a2_lo, a1_lo, b1_lo, a0_lo, b0_lo]; norm_num)
    (by dsimp [a1_hi, b1_hi, a0_hi, b0_hi, a2_hi]; norm_num)
  let a3_lo : ℝ := 72839551552345340948138 / 10 ^ 23
  let a3_hi : ℝ := 72839551552345340948140 / 10 ^ 23
  let b3_lo : ℝ := (a2_lo + b2_lo) / 2
  let b3_hi : ℝ := (a2_hi + b2_hi) / 2
  have h3 := agm_step_bracket a2_lo a2_hi b2_lo b2_hi a3_lo a3_hi
    (by dsimp [a2_lo]; norm_num) (by dsimp [b2_lo, a1_lo, b1_lo, a0_lo, b0_lo]; norm_num)
    (by dsimp [a3_hi]; norm_num) h2.1.1 h2.1.2 h2.2.1 h2.2.2
    (by dsimp [a3_lo, a2_lo, b2_lo, a1_lo, b1_lo, a0_lo, b0_lo]; norm_num)
    (by dsimp [a2_hi, b2_hi, a1_hi, b1_hi, a0_hi, b0_hi, a3_hi]; norm_num)
  let a4_lo : ℝ := 72839551552345343459320 / 10 ^ 23
  let a4_hi : ℝ := 72839551552345343459323 / 10 ^ 23
  let b4_lo : ℝ := (a3_lo + b3_lo) / 2
  let b4_hi : ℝ := (a3_hi + b3_hi) / 2
  have h4 := agm_step_bracket a3_lo a3_hi b3_lo b3_hi a4_lo a4_hi
    (by dsimp [a3_lo]; norm_num)
    (by dsimp [b3_lo, a2_lo, b2_lo, a1_lo, b1_lo, a0_lo, b0_lo]; norm_num)
    (by dsimp [a4_hi]; norm_num) h3.1.1 h3.1.2 h3.2.1 h3.2.2
    (by dsimp [a4_lo, a3_lo, b3_lo, a2_lo, b2_lo, a1_lo, b1_lo, a0_lo, b0_lo]; norm_num)
    (by dsimp [a3_hi, b3_hi, a2_hi, b2_hi, a1_hi, b1_hi, a0_hi, b0_hi, a4_hi]; norm_num)
  have hagm_lo : a4_lo ≤ (NNReal.agm (1 : NNReal) (1 / 2 : NNReal) : ℝ) :=
    h4.1.1.trans (NNReal.coe_le_coe.mpr (NNReal.agmSequences_fst_le_agm 4))
  have hagm_hi : (NNReal.agm (1 : NNReal) (1 / 2 : NNReal) : ℝ) ≤ b4_hi :=
    (NNReal.coe_le_coe.mpr (NNReal.agm_le_agmSequences_snd 4)).trans h4.2.2
  have ha4_pos : 0 < a4_lo := by dsimp [a4_lo]; norm_num
  have hb4_pos : 0 < b4_hi := by
    dsimp [b4_hi, a3_hi, b3_hi, a2_hi, b2_hi, a1_hi, b1_hi, a0_hi, b0_hi]; norm_num
  have hagm_pos : 0 < (NNReal.agm (1 : NNReal) (1 / 2 : NNReal) : ℝ) :=
    lt_of_lt_of_le ha4_pos hagm_lo
  have hK_lo :
      (21565156474996432354368288 / 10 ^ 25 : ℝ) ≤ TauCeti.Real.legendreK (Real.sqrt 3 / 2) := by
    rw [legendreK_sqrt_three_div_two_eq_agm]
    have h1' : (3.14159265358979323846 : ℝ) / (2 * b4_hi) ≤
        Real.pi / (2 * (NNReal.agm (1 : NNReal) (1 / 2 : NNReal) : ℝ)) :=
      div_le_div₀ Real.pi_pos.le Real.pi_gt_d20.le (by positivity) (by linarith)
    refine le_trans ?_ h1'
    dsimp [b4_hi, a3_hi, b3_hi, a2_hi, b2_hi, a1_hi, b1_hi, a0_hi, b0_hi]
    norm_num
  have hK_hi :
      TauCeti.Real.legendreK (Real.sqrt 3 / 2) ≤ (21565156474996432354437729 / 10 ^ 25 : ℝ) := by
    rw [legendreK_sqrt_three_div_two_eq_agm]
    have h1' : Real.pi / (2 * (NNReal.agm (1 : NNReal) (1 / 2 : NNReal) : ℝ)) ≤
        (3.14159265358979323847 : ℝ) / (2 * a4_lo) :=
      div_le_div₀ (by norm_num) Real.pi_lt_d20.le (by positivity) (by linarith)
    refine h1'.trans ?_
    dsimp [a4_lo]
    norm_num
  let f : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n *
    (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
      ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2)
  have hf_sum : Summable f := by
    simpa only [f, nnreal_sqrt_toNNReal_one_sub_k_sq_eq_half] using
      (TauCeti.Real.hasSum_legendreEc_agm oloid_k_sq_lt_one).summable
  have hsplit : ∑' n : ℕ, f n = (∑ n ∈ Finset.range 5, f n) + ∑' k : ℕ, f (k + 5) :=
    (hf_sum.sum_add_tsum_nat_add 5).symm
  have hfin : ∑ n ∈ Finset.range 5, f n = f 0 + f 1 + f 2 + f 3 + f 4 := by
    simp [Finset.sum_range_succ, add_assoc]
  have hf0 : f 0 = 1 / 16 := by
    dsimp [f]
    rw [coe_nnreal_sqrt]
    push_cast
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hf1 := agm_term_bracket h0a_lo h0a_hi h0b_lo h0b_hi (by dsimp [b0_lo, a0_hi]; norm_num)
  have hf2 := agm_term_bracket h1.1.1 h1.1.2 h1.2.1 h1.2.2
    (by dsimp [b1_lo, a0_lo, b0_lo, a1_hi]; norm_num)
  have hf3 := agm_term_bracket h2.1.1 h2.1.2 h2.2.1 h2.2.2
    (by dsimp [b2_lo, a1_lo, b1_lo, a0_lo, b0_lo, a2_hi]; norm_num)
  have hf4 := agm_term_bracket h3.1.1 h3.1.2 h3.2.1 h3.2.2
    (by dsimp [b3_lo, a2_lo, b2_lo, a1_lo, b1_lo, a0_lo, b0_lo, a3_hi]; norm_num)
  have htail_nonneg : 0 ≤ ∑' k : ℕ, f (k + 5) := by
    refine tsum_nonneg fun k ↦ mul_nonneg (by positivity) ?_
    have hfs := NNReal.agmSequences_fst_le_snd (x := (1 : NNReal)) (y := (1 / 2 : NNReal))
      (k + 5) (k + 5)
    have hfs' : ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 5)).1 : ℝ) ≤
        ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 5)).2 : ℝ) := hfs
    nlinarith [NNReal.coe_nonneg (NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) (k + 5)).1]
  have htail_le : (∑' k : ℕ, f (k + 5)) ≤ 1 / (2 : ℝ) ^ 150 := agm_oloid_tail_bound
  have hS_lo : (634200137974376201965444 / 10 ^ 25 : ℝ) ≤ ∑' n : ℕ, f n := by
    rw [hsplit, hfin]
    have hsum_lo : 1 / 16 +
        (2 : ℝ) ^ (0 + 1) * ((b0_lo - a0_hi) ^ 2 / 4) +
        (2 : ℝ) ^ (1 + 1) * ((b1_lo - a1_hi) ^ 2 / 4) +
        (2 : ℝ) ^ (2 + 1) * ((b2_lo - a2_hi) ^ 2 / 4) +
        (2 : ℝ) ^ (3 + 1) * ((b3_lo - a3_hi) ^ 2 / 4) ≤ f 0 + f 1 + f 2 + f 3 + f 4 := by
      linarith [hf0, hf1.1, hf2.1, hf3.1, hf4.1]
    refine le_trans ?_ (le_trans hsum_lo (le_add_of_nonneg_right htail_nonneg))
    dsimp [b0_lo, a0_hi, b1_lo, a0_lo, a1_hi, b2_lo, a1_lo, a2_hi, b3_lo, a2_lo, a3_hi]
    norm_num
  have hS_hi : (∑' n : ℕ, f n) ≤ (634200137974376201965449 / 10 ^ 25 : ℝ) := by
    rw [hsplit, hfin]
    have hsum_hi : f 0 + f 1 + f 2 + f 3 + f 4 ≤ 1 / 16 +
        (2 : ℝ) ^ (0 + 1) * ((b0_hi - a0_lo) ^ 2 / 4) +
        (2 : ℝ) ^ (1 + 1) * ((b1_hi - a1_lo) ^ 2 / 4) +
        (2 : ℝ) ^ (2 + 1) * ((b2_hi - a2_lo) ^ 2 / 4) +
        (2 : ℝ) ^ (3 + 1) * ((b3_hi - a3_lo) ^ 2 / 4) := by
      linarith [hf0, hf1.2, hf2.2, hf3.2, hf4.2]
    refine (add_le_add hsum_hi htail_le).trans ?_
    dsimp [b0_hi, a0_lo, b1_hi, a0_hi, a1_lo, b2_hi, a1_hi, a2_lo, b3_hi, a2_hi, a3_lo]
    norm_num
  exact ⟨hK_lo, hK_hi, hS_lo, hS_hi⟩

private lemma agm_linear_combo_bounds {c d lo hi : ℝ}
    (hd0 : 0 ≤ d) (hcd_pos : 0 ≤ c - d * (634200137974376201965449 / 10 ^ 25 : ℝ))
    (hlo : lo < (21565156474996432354368288 / 10 ^ 25 : ℝ) *
      (c - d * (634200137974376201965449 / 10 ^ 25 : ℝ)))
    (hhi : (21565156474996432354437729 / 10 ^ 25 : ℝ) *
      (c - d * (634200137974376201965444 / 10 ^ 25 : ℝ)) < hi) :
    lo < TauCeti.Real.legendreK (Real.sqrt 3 / 2) *
      (c - d * ∑' n : ℕ, (2 : ℝ) ^ n *
        (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
          ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2)) ∧
    TauCeti.Real.legendreK (Real.sqrt 3 / 2) *
      (c - d * ∑' n : ℕ, (2 : ℝ) ^ n *
        (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
          ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2)) < hi := by
  rcases agm_oloid_K_and_S_bounds with ⟨hKl, hKh, hSl, hSh⟩
  have hK_nonneg : 0 ≤ TauCeti.Real.legendreK (Real.sqrt 3 / 2) :=
    le_trans (by norm_num) hKl
  have hdiff_nonneg : 0 ≤ c - d * ∑' n : ℕ, (2 : ℝ) ^ n *
      (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
        ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2) :=
    le_trans hcd_pos (sub_le_sub_left (mul_le_mul_of_nonneg_left hSh hd0) c)
  constructor
  · refine lt_of_lt_of_le hlo (mul_le_mul hKl ?_ hcd_pos hK_nonneg)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hSh hd0) c
  · refine lt_of_le_of_lt (mul_le_mul hKh ?_ hdiff_nonneg (by norm_num)) hhi
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hSl hd0) c

/-- Certified 14-decimal-place bounds for the unit oloid volume (`paper.tex:51`):
$3.05241846842437 < V < 3.05241846842438$. -/
theorem unitOloidVolume_bounds :
    (3.05241846842437 : ℝ) < unitOloidVolume ∧ unitOloidVolume < (3.05241846842438 : ℝ) := by
  rw [unitOloidVolume_eq_elliptic, legendreEc_sqrt_three_div_two_eq_agm_tsum]
  have hfac : (2 / 3) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) +
      (4 / 3) * (TauCeti.Real.legendreK (Real.sqrt 3 / 2) * (5 / 8 -
        ∑' n : ℕ, (2 : ℝ) ^ n *
          (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2))) =
      TauCeti.Real.legendreK (Real.sqrt 3 / 2) * (3 / 2 - 4 / 3 *
        ∑' n : ℕ, (2 : ℝ) ^ n *
          (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2)) := by ring
  rw [hfac]
  exact agm_linear_combo_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified 20-decimal-place bounds for the unit oloid principal moment $I_{xx}$
(`paper.tex:127`): $0.76535025749314262939 < I_{xx} < 0.76535025749314262940$. -/
theorem unitOloidInertia_xx_bounds :
    (0.76535025749314262939 : ℝ) < unitOloidInertia 0 0 ∧
      unitOloidInertia 0 0 < (0.76535025749314262940 : ℝ) := by
  rw [unitOloidInertia_xx_eq_elliptic_via_divergence, legendreEc_sqrt_three_div_two_eq_agm_tsum]
  have hfac : (32 / 45) * (TauCeti.Real.legendreK (Real.sqrt 3 / 2) * (5 / 8 -
        ∑' n : ℕ, (2 : ℝ) ^ n *
          (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2))) -
      (2 / 45) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) =
      TauCeti.Real.legendreK (Real.sqrt 3 / 2) * (2 / 5 - 32 / 45 *
        ∑' n : ℕ, (2 : ℝ) ^ n *
          (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2)) := by ring
  rw [hfac]
  exact agm_linear_combo_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified 20-decimal-place bounds for the unit oloid principal moment $I_{yy}$
(`paper.tex:128`): $1.45551287346920034498 < I_{yy} < 1.45551287346920034499$. -/
theorem unitOloidInertia_yy_bounds :
    (1.45551287346920034498 : ℝ) < unitOloidInertia 1 1 ∧
      unitOloidInertia 1 1 < (1.45551287346920034499 : ℝ) := by
  rw [unitOloidInertia_yy_eq_elliptic_via_divergence, legendreEc_sqrt_three_div_two_eq_agm_tsum]
  have hfac : (71 / 45) * (TauCeti.Real.legendreK (Real.sqrt 3 / 2) * (5 / 8 -
        ∑' n : ℕ, (2 : ℝ) ^ n *
          (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2))) -
      (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) =
      TauCeti.Real.legendreK (Real.sqrt 3 / 2) * (31 / 40 - 71 / 45 *
        ∑' n : ℕ, (2 : ℝ) ^ n *
          (((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).2 : ℝ) ^ 2 -
            ((NNReal.agmSequences (1 : NNReal) (1 / 2 : NNReal) n).1 : ℝ) ^ 2)) := by ring
  rw [hfac]
  exact agm_linear_combo_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Certified 20-decimal-place bounds for the unit oloid principal moment $I_{zz} = I_{yy}$
(`paper.tex:128`): $1.45551287346920034498 < I_{zz} < 1.45551287346920034499$. -/
theorem unitOloidInertia_zz_bounds :
    (1.45551287346920034498 : ℝ) < unitOloidInertia 2 2 ∧
      unitOloidInertia 2 2 < (1.45551287346920034499 : ℝ) := by
  rw [unitOloidInertia_zz_eq_yy]
  exact unitOloidInertia_yy_bounds

end Papers.arxiv_2603_15145
