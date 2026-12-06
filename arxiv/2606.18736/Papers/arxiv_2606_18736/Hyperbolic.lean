module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, "Operator Geometry of Hilbert
   Ball Automorphisms", arXiv:2606.18736, https://arxiv.org/abs/2606.18736v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18736.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Operator Geometry of Hilbert Ball Automorphisms: Operator Norms and Hyperbolic Metric

This module establishes the exact operator norm formulas for the block operators
$M_{\phi_{a, U}}$ and their normalized $J$-unitary versions $\widetilde{M}_{\phi_{a, U}}$,
proves the Schwarz--Pick monotonicity and equality rigidity remark for normalized block norms,
defines the automorphism composition product $\odot$ on the normalized block operators and on
each unitary fibre $F_U$, proves submultiplicativity of the operator norm under $\odot$, and
constructs the surjective isometry $(F_U, d_U) \simeq_i (B, d_{\mathrm{hyp}})$ onto the open
unit ball equipped with the hyperbolic metric.

## Main declarations

* `norm_blockOp`, `norm_normBlockOp`: exact formulas $\|M_{\phi_{a, U}}\| = 1 + \|a\|$ and
  $\|\widetilde{M}_{\phi_{a, U}}\| = \frac{1 + \|a\|}{\alpha(a)} =
  \sqrt{\frac{1 + \|a\|}{1 - \|a\|}} =
  \sqrt{\frac{1 + \|\phi_{a, U}(0)\|}{1 - \|\phi_{a, U}(0)\|}}$.
* `norm_normBlockOp_map_le_of_holomorphic`, `norm_normBlockOp_smul_eq_of_eq`: Schwarz--Pick
  monotonicity and equality rigidity for $\|\widetilde{M}_{\phi_{a, I}}\|$ under holomorphic
  self-maps fixing $0$ (Remark 5.1).
* `autCompParam`, `autCompUnitary`, `mobiusMap_comp`: composition law
  $\phi_{a, U} \circ \phi_{b, V} = \phi_{c, W}$ for Möbius automorphisms of the unit ball.
* `autNormBlockSet`, `normBlockMul`, `normBlockInv`, `unitaryFibre`, `fibreMul`: normalized
  block operator group operation $\odot$ and unitary fibres $F_U$.
* `norm_normBlockMul_le`, `norm_fibreMul_le`: submultiplicativity of the operator norm under
  $\odot$ (Theorem 1.5(a)).
* `hypDist`, `fibreDist`, `fibreDist_eq_hypDist`, `HyperbolicBall`, `UnitaryFibreSpace`,
  `fibreToBallIsometry`: recovery of the hyperbolic metric $d_{\mathrm{hyp}}$ on $B$ and the
  isometry $(F_U, d_U) \simeq_i (B, d_{\mathrm{hyp}})$ (Theorem 1.5(b)).

## Source correspondence

* `Manuscript.tex` (`arXiv:2606.18736`):
  - Section 1: fibre $F_U$, multiplication $\odot$, and Theorem 1.5.
  - Section 5: operator norm formula (Eq. (1)), Remark 5.1,
    proof of Theorem 1.5(a) and (b), and triangle inequality remark (Remark 5.3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18736

open Filter Topology Metric ContinuousLinearMap
open scoped InnerProductSpace NNReal

section OperatorNorms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_blockOp_one_apply_sq {a : H} (ha : a ∈ ball (0 : H) 1)
    (v : WithLp 2 (H × ℂ)) :
    ‖blockOp a 1 v‖ ^ 2 ≤ ((1 + ‖a‖) * ‖v‖) ^ 2 := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  let w := blockOp a 1 v
  have hw_sq : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
  have hv_sq : ‖v‖ ^ 2 = ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v
  have hwfst : w.fst = (projLine a v.fst - v.snd • a) + alpha a • projOrth a v.fst := by
    simp only [w, blockOp_apply, OneMemClass.coe_one, one_apply_eq_self, WithLp.toLp_fst]
    abel
  have hwsnd : w.snd = -⟪a, v.fst⟫_ℂ + v.snd := by
    simp [w, blockOp_apply]
  have horth : ⟪projLine a v.fst - v.snd • a, alpha a • projOrth a v.fst⟫_ℂ = 0 := by
    rw [← algebraMap_smul ℂ (alpha a) (projOrth a v.fst), inner_smul_right, inner_sub_left,
      inner_smul_left, inner_self_projOrth, projLine_apply, inner_smul_left,
      inner_self_projOrth]
    simp
  have hfst_sq : ‖w.fst‖ ^ 2 =
      ‖projLine a v.fst - v.snd • a‖ ^ 2 + alpha a ^ 2 * ‖projOrth a v.fst‖ ^ 2 := by
    rw [hwfst]
    have h := norm_add_sq (𝕜 := ℂ) (projLine a v.fst - v.snd • a) (alpha a • projOrth a v.fst)
    rw [horth, norm_smul, Real.norm_of_nonneg (alpha_nonneg a)] at h
    simp only [map_zero, mul_zero, add_zero] at h
    linarith [mul_pow (alpha a) ‖projOrth a v.fst‖ 2]
  have h1_le : ‖projLine a v.fst - v.snd • a‖ ≤ ‖projLine a v.fst‖ + ‖a‖ * ‖v.snd‖ := by
    calc
      ‖projLine a v.fst - v.snd • a‖ ≤ ‖projLine a v.fst‖ + ‖v.snd • a‖ := norm_sub_le _ _
      _ = ‖projLine a v.fst‖ + ‖a‖ * ‖v.snd‖ := by rw [norm_smul, mul_comm]
  have hinner_eq : ⟪a, v.fst⟫_ℂ = ⟪a, projLine a v.fst⟫_ℂ := by
    conv_lhs => rw [← projLine_add_projOrth a v.fst]
    rw [inner_add_right, inner_self_projOrth, add_zero]
  have h2_le : ‖w.snd‖ ≤ ‖a‖ * ‖projLine a v.fst‖ + ‖v.snd‖ := by
    rw [hwsnd]
    calc
      ‖-⟪a, v.fst⟫_ℂ + v.snd‖ ≤ ‖-⟪a, v.fst⟫_ℂ‖ + ‖v.snd‖ := norm_add_le _ _
      _ = ‖⟪a, projLine a v.fst⟫_ℂ‖ + ‖v.snd‖ := by rw [norm_neg, hinner_eq]
      _ ≤ ‖a‖ * ‖projLine a v.fst‖ + ‖v.snd‖ := by
          gcongr
          exact norm_inner_le_norm a (projLine a v.fst)
  have h1_sq : ‖projLine a v.fst - v.snd • a‖ ^ 2 ≤
      (‖projLine a v.fst‖ + ‖a‖ * ‖v.snd‖) ^ 2 := by
    gcongr
  have h2_sq : ‖w.snd‖ ^ 2 ≤ (‖a‖ * ‖projLine a v.fst‖ + ‖v.snd‖) ^ 2 := by
    gcongr
  have hproj_sq := norm_sq_projLine_add_projOrth a v.fst
  have hpo_nonneg : 0 ≤ ‖projOrth a v.fst‖ ^ 2 := sq_nonneg _
  have hp_nonneg : 0 ≤ ‖projLine a v.fst‖ := norm_nonneg _
  have hq_nonneg : 0 ≤ ‖v.snd‖ := norm_nonneg _
  rw [alpha_sq ha] at hfst_sq
  have halg : (‖projLine a v.fst‖ + ‖a‖ * ‖v.snd‖) ^ 2 +
      (1 - ‖a‖ ^ 2) * ‖projOrth a v.fst‖ ^ 2 +
      (‖a‖ * ‖projLine a v.fst‖ + ‖v.snd‖) ^ 2 ≤
      ((1 + ‖a‖) * ‖v‖) ^ 2 := by
    have hdiff : ((1 + ‖a‖) * ‖v‖) ^ 2 -
        ((‖projLine a v.fst‖ + ‖a‖ * ‖v.snd‖) ^ 2 +
          (1 - ‖a‖ ^ 2) * ‖projOrth a v.fst‖ ^ 2 +
          (‖a‖ * ‖projLine a v.fst‖ + ‖v.snd‖) ^ 2) =
        2 * ‖a‖ * (1 + ‖a‖) * ‖projOrth a v.fst‖ ^ 2 +
          2 * ‖a‖ * (‖projLine a v.fst‖ - ‖v.snd‖) ^ 2 := by
      have hv2 : ((1 + ‖a‖) * ‖v‖) ^ 2 = (1 + ‖a‖) ^ 2 * (‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2) := by
        rw [mul_pow, hv_sq]
      rw [hv2, ← hproj_sq]
      ring
    have hnonneg : 0 ≤ 2 * ‖a‖ * (1 + ‖a‖) * ‖projOrth a v.fst‖ ^ 2 +
        2 * ‖a‖ * (‖projLine a v.fst‖ - ‖v.snd‖) ^ 2 := by
      nlinarith [sq_nonneg (‖projLine a v.fst‖ - ‖v.snd‖)]
    linarith
  change ‖w‖ ^ 2 ≤ ((1 + ‖a‖) * ‖v‖) ^ 2
  linarith

/-- The operator norm of $M_{\phi_{a, U}}$ is $1 + \|a\|$ for every $a \in B$ and unitary $U$. -/
theorem norm_blockOp {a : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H)) :
    ‖blockOp a U‖ = 1 + ‖a‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg a]) fun v ↦ ?_
    have hsq : ‖blockOp a U v‖ ^ 2 ≤ ((1 + ‖a‖) * ‖v‖) ^ 2 := by
      rw [blockOp_unitary_left, ContinuousLinearMap.comp_apply, blockOp_zero_norm_apply]
      exact norm_blockOp_one_apply_sq ha v
    have hnonneg : 0 ≤ (1 + ‖a‖) * ‖v‖ := mul_nonneg (by linarith [norm_nonneg a]) (norm_nonneg v)
    nlinarith [norm_nonneg (blockOp a U v), sq_nonneg (‖blockOp a U v‖ - (1 + ‖a‖) * ‖v‖)]
  · by_cases ha0 : a = 0
    · subst ha0
      let v : WithLp 2 (H × ℂ) := WithLp.toLp 2 ((0 : H), (1 : ℂ))
      have hv_norm : ‖v‖ = 1 := by
        have hsq : ‖v‖ ^ 2 = 1 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp [v]
        nlinarith [norm_nonneg v]
      have hbv : blockOp (0 : H) U v = v := by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_ <;> simp [v, blockOp_apply]
      have hle := (blockOp (0 : H) U).le_opNorm v
      rw [hbv, hv_norm, mul_one] at hle
      simpa using hle
    · let u : H := ((‖a‖ : ℂ)⁻¹) • a
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)
      let w : WithLp 2 (H × ℂ) := WithLp.toLp 2 (u, (-1 : ℂ))
      have hw_norm : ‖w‖ = Real.sqrt 2 := by
        have hsq : ‖w‖ ^ 2 = 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp [w, hu_norm]
          norm_num
        rw [← hsq, Real.sqrt_sq (norm_nonneg w)]
      let w' : WithLp 2 (H × ℂ) := WithLp.toLp 2 (mobiusMap a U (-u), (1 : ℂ))
      have hw'_norm : ‖w'‖ = Real.sqrt 2 := by
        have hmu : ‖mobiusMap a U (-u)‖ = 1 :=
          mobiusMap_norm_eq_one ha U (by rw [norm_neg, hu_norm])
        have hsq : ‖w'‖ ^ 2 = 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp [w', hmu]
          norm_num
        rw [← hsq, Real.sqrt_sq (norm_nonneg w')]
      have hbw : blockOp a U w = -((1 + ‖a‖ : ℂ)) • w' := by
        dsimp only [w, w', u]
        rw [← neg_smul]
        exact blockOp_apply_unit_vec_self ha0 U
      have hbw_norm : ‖blockOp a U w‖ = (1 + ‖a‖) * Real.sqrt 2 := by
        rw [hbw, norm_smul, norm_neg, hw'_norm]
        have h1a : ‖((1 + ‖a‖ : ℂ))‖ = 1 + ‖a‖ := by
          exact_mod_cast Real.norm_of_nonneg (by linarith [norm_nonneg a] : (0 : ℝ) ≤ 1 + ‖a‖)
        rw [h1a]
      have hle := (blockOp a U).le_opNorm w
      rw [hbw_norm, hw_norm] at hle
      exact le_of_mul_le_mul_right hle (Real.sqrt_pos.mpr zero_lt_two)

/-- First equality of Eq. (1) (`Manuscript.tex:1060`):
$\|\widetilde{M}_{\phi_{a, U}}\| = \frac{1 + \|a\|}{\alpha(a)}$. -/
theorem norm_normBlockOp_eq_div {a : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H)) :
    ‖normBlockOp a U‖ = (1 + ‖a‖) / alpha a := by
  rw [normBlockOp_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (alpha_nonneg a), norm_blockOp ha U, div_eq_inv_mul]

/-- Second equality of Eq. (1) (`Manuscript.tex:1060`):
$\|\widetilde{M}_{\phi_{a, U}}\| = \sqrt{\frac{1 + \|a\|}{1 - \|a\|}}$. -/
theorem norm_normBlockOp_eq_sqrt {a : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H)) :
    ‖normBlockOp a U‖ = Real.sqrt ((1 + ‖a‖) / (1 - ‖a‖)) := by
  rw [norm_normBlockOp_eq_div ha U]
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have hnonneg : 0 ≤ (1 + ‖a‖) / alpha a := div_nonneg (by linarith) (alpha_nonneg a)
  rw [← Real.sqrt_sq hnonneg]
  congr 1
  rw [div_pow, alpha_sq ha]
  have h1a : 1 + ‖a‖ ≠ 0 := by linarith
  have h1suba : 1 - ‖a‖ ≠ 0 := by linarith
  have hfact : 1 - ‖a‖ ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) := by ring
  rw [hfact]
  field_simp

/-- Third equality of Eq. (1) (`Manuscript.tex:1060`):
$\|\widetilde{M}_{\phi_{a, U}}\| =
\sqrt{\frac{1 + \|\phi_{a, U}(0)\|}{1 - \|\phi_{a, U}(0)\|}}$. -/
theorem norm_normBlockOp_eq_sqrt_mobiusMap_zero {a : H} (ha : a ∈ ball (0 : H) 1)
    (U : unitary (H →L[ℂ] H)) :
    ‖normBlockOp a U‖ = Real.sqrt ((1 + ‖mobiusMap a U 0‖) / (1 - ‖mobiusMap a U 0‖)) := by
  rw [norm_normBlockOp_eq_sqrt ha U, mobiusMap_zero_right, norm_neg, unitary_norm_apply]

/-- Eq. (1) (`Manuscript.tex:1060`): all three operator norm expressions for
$\widetilde{M}_{\phi_{a, U}}$. -/
theorem norm_normBlockOp {a : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H)) :
    ‖normBlockOp a U‖ = (1 + ‖a‖) / alpha a ∧
    ‖normBlockOp a U‖ = Real.sqrt ((1 + ‖a‖) / (1 - ‖a‖)) ∧
    ‖normBlockOp a U‖ = Real.sqrt ((1 + ‖mobiusMap a U 0‖) / (1 - ‖mobiusMap a U 0‖)) :=
  ⟨norm_normBlockOp_eq_div ha U, norm_normBlockOp_eq_sqrt ha U,
    norm_normBlockOp_eq_sqrt_mobiusMap_zero ha U⟩

theorem one_le_norm_normBlockOp {a : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H)) :
    1 ≤ ‖normBlockOp a U‖ := by
  rw [norm_normBlockOp_eq_sqrt ha U]
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  exact Real.one_le_sqrt.mpr ((one_le_div (by linarith)).mpr (by linarith))

theorem norm_normBlockOp_pos {a : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H)) :
    0 < ‖normBlockOp a U‖ :=
  lt_of_lt_of_le zero_lt_one (one_le_norm_normBlockOp ha U)

end OperatorNorms

section Remark51

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_le_norm_of_holomorphic_ball {f : H → H}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : H) 1))
    (hf_maps : Set.MapsTo f (ball (0 : H) 1) (ball (0 : H) 1)) (hf0 : f 0 = 0)
    {a : H} (ha : a ∈ ball (0 : H) 1) :
    ‖f a‖ ≤ ‖a‖ :=
  Complex.norm_le_norm_of_mapsTo_ball hf_diff
    (fun _ hx ↦ Metric.ball_subset_closedBall (hf_maps hx)) hf0 (mem_ball_zero_iff.mp ha)

private lemma sqrt_one_add_div_one_sub_le_iff {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.sqrt ((1 + x) / (1 - x)) ≤ Real.sqrt ((1 + y) / (1 - y)) ↔ x ≤ y := by
  have hx_nonneg : 0 ≤ (1 + x) / (1 - x) := div_nonneg (by linarith) (by linarith)
  have hy_nonneg : 0 ≤ (1 + y) / (1 - y) := div_nonneg (by linarith) (by linarith)
  rw [Real.sqrt_le_sqrt_iff hy_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **Remark 5.1 (Part 1, Schwarz--Pick monotonicity)**: If $f : B \to B$ is holomorphic on the
open unit ball $B \subset \mathcal{H}$ with $f(0) = 0$, then $\|f(a)\| \le \|a\|$ and
$\|\widetilde{M}_{\phi_{f(a), I}}\| \le \|\widetilde{M}_{\phi_{a, I}}\|$ for every $a \in B$
(`Manuscript.tex:1065-1077`). -/
theorem norm_normBlockOp_map_le_of_holomorphic
    {f : H → H} (hf_diff : DifferentiableOn ℂ f (ball (0 : H) 1))
    (hf_maps : Set.MapsTo f (ball (0 : H) 1) (ball (0 : H) 1)) (hf0 : f 0 = 0)
    {a : H} (ha : a ∈ ball (0 : H) 1) :
    ‖normBlockOp (f a) 1‖ ≤ ‖normBlockOp a 1‖ := by
  rw [norm_normBlockOp_eq_sqrt (hf_maps ha) 1, norm_normBlockOp_eq_sqrt ha 1]
  exact (sqrt_one_add_div_one_sub_le_iff (norm_nonneg _) (mem_ball_zero_iff.mp (hf_maps ha))
    (norm_nonneg _) (mem_ball_zero_iff.mp ha)).mpr
    (norm_le_norm_of_holomorphic_ball hf_diff hf_maps hf0 ha)

/-- **Remark 5.1 (Part 2, Schwarz--Pick equality rigidity)**: Under the hypotheses of Part 1, if
$\|\widetilde{M}_{\phi_{f(a_0), I}}\| = \|\widetilde{M}_{\phi_{a_0, I}}\|$ holds for some
nonzero $a_0 \in B$, then $\|f(a_0)\| = \|a_0\|$, and for all $\zeta \in \mathbb{C}$ with
$\|\zeta\| < 1 / \|a_0\|$ we have $\|f(\zeta a_0)\| = \|\zeta\| \|a_0\|$ and
$\|\widetilde{M}_{\phi_{f(\zeta a_0), I}}\| =
\sqrt{\frac{1 + \|\zeta\| \|a_0\|}{1 - \|\zeta\| \|a_0\|}} =
\|\widetilde{M}_{\phi_{\zeta a_0, I}}\|$ (`Manuscript.tex:1077-1088`). -/
theorem norm_normBlockOp_smul_eq_of_eq
    {f : H → H} (hf_diff : DifferentiableOn ℂ f (ball (0 : H) 1))
    (hf_maps : Set.MapsTo f (ball (0 : H) 1) (ball (0 : H) 1)) (hf0 : f 0 = 0)
    {a₀ : H} (ha₀ : a₀ ∈ ball (0 : H) 1) (ha₀_ne : a₀ ≠ 0)
    (heq : ‖normBlockOp (f a₀) 1‖ = ‖normBlockOp a₀ 1‖) :
    ‖f a₀‖ = ‖a₀‖ ∧
      ∀ ζ : ℂ, ‖ζ‖ < 1 / ‖a₀‖ →
        ‖f (ζ • a₀)‖ = ‖ζ‖ * ‖a₀‖ ∧
        ‖normBlockOp (f (ζ • a₀)) 1‖ =
          Real.sqrt ((1 + ‖ζ‖ * ‖a₀‖) / (1 - ‖ζ‖ * ‖a₀‖)) ∧
        ‖normBlockOp (f (ζ • a₀)) 1‖ = ‖normBlockOp (ζ • a₀) 1‖ := by
  have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀_ne
  have ha₀_lt : ‖a₀‖ < 1 := mem_ball_zero_iff.mp ha₀
  have hfa₀ : f a₀ ∈ ball (0 : H) 1 := hf_maps ha₀
  have hfa₀_lt : ‖f a₀‖ < 1 := mem_ball_zero_iff.mp hfa₀
  have hnorm_eq : ‖f a₀‖ = ‖a₀‖ := by
    rw [norm_normBlockOp_eq_sqrt hfa₀ 1, norm_normBlockOp_eq_sqrt ha₀ 1] at heq
    exact le_antisymm
      ((sqrt_one_add_div_one_sub_le_iff (norm_nonneg _) hfa₀_lt (norm_nonneg _) ha₀_lt).mp
        heq.le)
      ((sqrt_one_add_div_one_sub_le_iff (norm_nonneg _) ha₀_lt (norm_nonneg _) hfa₀_lt).mp
        heq.ge)
  refine ⟨hnorm_eq, fun ζ hζ ↦ ?_⟩
  let R : ℝ := 1 / ‖a₀‖
  let u : H := ((‖a₀‖ : ℂ)⁻¹) • f a₀
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg ha₀_pos.le, hnorm_eq]
    exact inv_mul_cancel₀ ha₀_pos.ne'
  have hu_inner : ⟪u, f a₀⟫_ℂ = (‖a₀‖ : ℂ) := by
    simp only [u, inner_smul_left, map_inv₀, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
      hnorm_eq, Complex.coe_algebraMap]
    rw [inv_mul_eq_div, div_eq_iff (Complex.ofReal_ne_zero.mpr ha₀_pos.ne')]
    ring
  let φ : H →L[ℂ] ℂ := InnerProductSpace.toDual ℂ H u
  let g : ℂ → ℂ := fun w ↦ φ (f (w • a₀))
  have hR_gt_one : 1 < R := (one_lt_div ha₀_pos).mpr ha₀_lt
  have hsmul_mem : ∀ w ∈ ball (0 : ℂ) R, w • a₀ ∈ ball (0 : H) 1 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul]
    calc
      ‖w‖ * ‖a₀‖ < R * ‖a₀‖ := mul_lt_mul_of_pos_right hw ha₀_pos
      _ = 1 := div_mul_cancel₀ 1 ha₀_pos.ne'
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R) := by
    have hcomp : DifferentiableOn ℂ (fun w : ℂ ↦ f (w • a₀)) (ball (0 : ℂ) R) :=
      hf_diff.comp (differentiable_id.smul_const a₀).differentiableOn hsmul_mem
    exact φ.differentiable.comp_differentiableOn hcomp
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hg_maps : Set.MapsTo g (ball (0 : ℂ) R) (closedBall (g 0) 1) := by
    intro w hw
    rw [hg0, mem_closedBall_zero_iff]
    calc
      ‖g w‖ = ‖⟪u, f (w • a₀)⟫_ℂ‖ := rfl
      _ ≤ ‖u‖ * ‖f (w • a₀)‖ := norm_inner_le_norm u _
      _ ≤ 1 * 1 := by
          rw [hu_norm]
          exact mul_le_mul_of_nonneg_left
            (le_of_lt (mem_ball_zero_iff.mp (hf_maps (hsmul_mem w hw)))) zero_le_one
      _ = 1 := one_mul 1
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) R := by
    simpa [mem_ball_zero_iff] using hR_gt_one
  have hg1 : g 1 = (‖a₀‖ : ℂ) := by
    simp only [g, one_smul, φ, InnerProductSpace.toDual_apply_apply]
    exact hu_inner
  have hdslope : ‖dslope g 0 1‖ = 1 / R := by
    rw [dslope_of_ne g one_ne_zero]
    simp [slope, hg0, hg1, R]
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hg_diff hg_maps h1_mem hdslope
  have hζ_mem : ζ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hζ
  have hζa₀_mem : ζ • a₀ ∈ ball (0 : H) 1 := hsmul_mem ζ hζ_mem
  have hfζa₀_mem : f (ζ • a₀) ∈ ball (0 : H) 1 := hf_maps hζa₀_mem
  have hgζ : g ζ = ζ * (‖a₀‖ : ℂ) := by
    have heq_aff := haff hζ_mem
    have hd1 : dslope g 0 1 = (‖a₀‖ : ℂ) := by
      rw [dslope_of_ne g one_ne_zero]
      simp [slope, hg0, hg1]
    simpa [hg0, hd1, smul_eq_mul] using heq_aff
  have hnorm_ge : ‖ζ‖ * ‖a₀‖ ≤ ‖f (ζ • a₀)‖ := by
    calc
      ‖ζ‖ * ‖a₀‖ = ‖ζ * (‖a₀‖ : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₀_pos.le]
      _ = ‖⟪u, f (ζ • a₀)⟫_ℂ‖ := by rw [← hgζ]; rfl
      _ ≤ ‖u‖ * ‖f (ζ • a₀)‖ := norm_inner_le_norm u _
      _ = ‖f (ζ • a₀)‖ := by rw [hu_norm, one_mul]
  have hnorm_le : ‖f (ζ • a₀)‖ ≤ ‖ζ‖ * ‖a₀‖ := by
    calc
      ‖f (ζ • a₀)‖ ≤ ‖ζ • a₀‖ := norm_le_norm_of_holomorphic_ball hf_diff hf_maps hf0 hζa₀_mem
      _ = ‖ζ‖ * ‖a₀‖ := norm_smul ζ a₀
  have hnorm_fζ : ‖f (ζ • a₀)‖ = ‖ζ‖ * ‖a₀‖ := le_antisymm hnorm_le hnorm_ge
  refine ⟨hnorm_fζ, ?_, ?_⟩
  · rw [norm_normBlockOp_eq_sqrt hfζa₀_mem 1, hnorm_fζ]
  · rw [norm_normBlockOp_eq_sqrt hfζa₀_mem 1, norm_normBlockOp_eq_sqrt hζa₀_mem 1, hnorm_fζ,
      norm_smul]

end Remark51

section AutomorphismComposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The ball parameter $c = \phi_{b, V}^{-1}(a) = \phi_{-b, I}(V^* a)$ of the composite
Möbius automorphism $\phi_{a, U} \circ \phi_{b, V}$. -/
noncomputable def autCompParam (b : H) (V : unitary (H →L[ℂ] H)) (a : H) : H :=
  mobiusMap (-b) 1 ((star V : unitary (H →L[ℂ] H)).1 a)

theorem autCompParam_def (b : H) (V : unitary (H →L[ℂ] H)) (a : H) :
    autCompParam b V a = mobiusMap (-b) 1 ((star V : unitary (H →L[ℂ] H)).1 a) := by rfl

theorem autCompParam_mem_ball {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1)
    (V : unitary (H →L[ℂ] H)) :
    autCompParam b V a ∈ ball (0 : H) 1 := by
  rw [autCompParam_def]
  refine mobiusMap_mem_ball (by simpa using hb) 1 ?_
  rw [mem_ball_zero_iff, unitary_norm_apply]
  exact mem_ball_zero_iff.mp ha

theorem mobiusMap_apply_autCompParam {a b : H} (ha : a ∈ ball (0 : H) 1)
    (hb : b ∈ ball (0 : H) 1) (V : unitary (H →L[ℂ] H)) :
    mobiusMap b V (autCompParam b V a) = a := by
  rw [autCompParam_def, mobiusMap_unitary_left, mobiusMap_inv_right hb, unitary_apply_star_apply]
  rw [unitary_norm_apply]
  exact le_of_lt (mem_ball_zero_iff.mp ha)

theorem autCompParam_norm {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1)
    (V : unitary (H →L[ℂ] H)) :
    ‖autCompParam b V a‖ = ‖mobiusMap a 1 (-((V : H →L[ℂ] H) b))‖ := by
  have hnb : -b ∈ ball (0 : H) 1 := by simpa using hb
  have hva : ((star V : unitary (H →L[ℂ] H)).1 a) ∈ ball (0 : H) 1 := by
    rw [mem_ball_zero_iff, unitary_norm_apply]
    exact mem_ball_zero_iff.mp ha
  have hvb : -((V : H →L[ℂ] H) b) ∈ ball (0 : H) 1 := by
    rw [mem_ball_zero_iff, norm_neg, unitary_norm_apply]
    exact mem_ball_zero_iff.mp hb
  have h1 := one_sub_norm_mobiusMap_sq hnb hva
  have h2 := one_sub_norm_mobiusMap_sq ha hvb
  have hinner : ‖1 - ⟪-b, (star V : unitary (H →L[ℂ] H)).1 a⟫_ℂ‖ =
      ‖1 - ⟪a, -((V : H →L[ℂ] H) b)⟫_ℂ‖ := by
    have hadj_op : (star V : unitary (H →L[ℂ] H)).1 = (V : H →L[ℂ] H).adjoint := by
      rw [← ContinuousLinearMap.star_eq_adjoint, Unitary.coe_star]
    have hadj : ⟪b, (star V : unitary (H →L[ℂ] H)).1 a⟫_ℂ = ⟪(V : H →L[ℂ] H) b, a⟫_ℂ := by
      rw [hadj_op]
      exact ContinuousLinearMap.adjoint_inner_right _ _ _
    have hconj : 1 - ⟪-b, (star V : unitary (H →L[ℂ] H)).1 a⟫_ℂ =
        starRingEnd ℂ (1 - ⟪a, -((V : H →L[ℂ] H) b)⟫_ℂ) := by
      rw [inner_neg_left, inner_neg_right, sub_neg_eq_add, sub_neg_eq_add, hadj,
        map_add, map_one, inner_conj_symm]
    rw [hconj, Complex.norm_conj]
  rw [autCompParam_def] at *
  rw [norm_neg, unitary_norm_apply] at h1
  rw [norm_neg, unitary_norm_apply, ← hinner] at h2
  have hsq_eq : ‖mobiusMap (-b) 1 ((star V : unitary (H →L[ℂ] H)).1 a)‖ ^ 2 =
      ‖mobiusMap a 1 (-((V : H →L[ℂ] H) b))‖ ^ 2 := by
    have hcomm : (1 - ‖b‖ ^ 2) * (1 - ‖a‖ ^ 2) = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := mul_comm _ _
    rw [hcomm] at h1
    linarith
  nlinarith [norm_nonneg (mobiusMap (-b) 1 ((star V : unitary (H →L[ℂ] H)).1 a)),
    norm_nonneg (mobiusMap a 1 (-((V : H →L[ℂ] H) b)))]

private lemma normBlockOp_apply_pair_one {d z : H} (hd : d ∈ ball (0 : H) 1)
    (T : unitary (H →L[ℂ] H)) (hz : ‖z‖ ≤ 1) :
    normBlockOp d T (WithLp.toLp 2 (z, (1 : ℂ))) =
      (((alpha d)⁻¹ : ℂ) * (1 - ⟪d, z⟫_ℂ)) • WithLp.toLp 2 (mobiusMap d T z, (1 : ℂ)) := by
  have hne : 1 - ⟪d, z⟫_ℂ ≠ 0 := one_sub_inner_ne_zero hd hz
  rw [normBlockOp_apply, mobiusMap_def]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, one_smul, WithLp.ofLp_smul,
      Prod.smul_fst, map_sub, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
  · simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_smul,
      Prod.smul_snd, smul_eq_mul]
    ring

private lemma normBlockOp_one_comp_neg {d : H} (hd : d ∈ ball (0 : H) 1) :
    (normBlockOp d 1).comp (normBlockOp (-d) 1) =
      ContinuousLinearMap.id ℂ (WithLp 2 (H × ℂ)) := by
  have hspan : ℂ ∙ (-d) = ℂ ∙ d := by
    ext x
    simp only [Submodule.mem_span_singleton]
    constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨-c, by simp⟩
  have hpl : projLine (-d) = projLine d := by simp [projLine_def, hspan]
  have hpo : projOrth (-d) = projOrth d := by simp [projOrth_def, hspan]
  have hconj : (signatureOp H).comp ((blockOp d 1).comp (signatureOp H)) = blockOp (-d) 1 := by
    ext v
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · simp [blockOp_apply, signatureOp_apply, hpl, hpo]
    · simp [blockOp_apply, signatureOp_apply]
      ring
  have hjc := blockOp_j_contraction hd 1
  rw [blockOp_adjoint_one] at hjc
  have hprod : (blockOp d 1).comp (blockOp (-d) 1) =
      ((alpha d ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (WithLp 2 (H × ℂ)) := by
    rw [← hconj]
    calc
      (blockOp d 1).comp ((signatureOp H).comp ((blockOp d 1).comp (signatureOp H)))
        = ((blockOp d 1).comp ((signatureOp H).comp (blockOp d 1))).comp (signatureOp H) := by
          ext v; rfl
      _ = (((alpha d ^ 2 : ℝ) : ℂ) • signatureOp H).comp (signatureOp H) := by rw [hjc]
      _ = ((alpha d ^ 2 : ℝ) : ℂ) • ((signatureOp H).comp (signatureOp H)) := by ext v; simp
      _ = ((alpha d ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (WithLp 2 (H × ℂ)) := by
          rw [signatureOp_comp_self]
  have ha_ne : (alpha d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (alpha_ne_zero hd)
  ext v
  simp only [normBlockOp_def, ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul]
  have hstep := DFunLike.congr_fun hprod v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hstep
  rw [hstep, smul_smul]
  have hinv : ((alpha (-d) : ℂ)⁻¹ * (alpha d : ℂ)⁻¹) * ((alpha d ^ 2 : ℝ) : ℂ) = 1 := by
    rw [alpha_neg d]
    push_cast
    field_simp
  rw [hinv, one_smul]
  simp

private lemma normBlockOp_surjective {d : H} (hd : d ∈ ball (0 : H) 1)
    (T : unitary (H →L[ℂ] H)) :
    Function.Surjective (normBlockOp d T) := by
  intro w
  let u : WithLp 2 (H × ℂ) :=
    (normBlockOp (-d) 1) (blockOp 0 (star T) w)
  refine ⟨u, ?_⟩
  have h1 : normBlockOp d T = (blockOp 0 T).comp (normBlockOp d 1) := by
    rw [normBlockOp_def, blockOp_unitary_left d T]
    ext v
    simp [normBlockOp_def, map_smul]
  rw [h1]
  dsimp only [u, ContinuousLinearMap.comp_apply]
  have hcomp := DFunLike.congr_fun (normBlockOp_one_comp_neg hd) (blockOp 0 (star T) w)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
  rw [hcomp]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simp only [blockOp_apply, projLine_zero, zero_apply, projOrth_zero, one_apply_eq_self,
      alpha_zero, one_smul, zero_add, map_zero, smul_zero, sub_zero, WithLp.toLp_fst]
    exact unitary_apply_star_apply T w.fst
  · simp [blockOp_apply]

/-- Group composition law in $\mathrm{Aut}(B)$: for any $a, b \in B$ and unitaries $U, V$, there
exists a unitary $W$ on $\mathcal{H}$ such that $\phi_{a, U} \circ \phi_{b, V} = \phi_{c, W}$
on the closed unit ball, where $c = \phi_{-b, I}(V^* a)$. -/
theorem mobiusMap_comp {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1)
    (U V : unitary (H →L[ℂ] H)) :
    ∃ W : unitary (H →L[ℂ] H), ∀ z : H, ‖z‖ ≤ 1 →
      mobiusMap a U (mobiusMap b V z) = mobiusMap (autCompParam b V a) W z := by
  let c : H := autCompParam b V a
  have hc : c ∈ ball (0 : H) 1 := autCompParam_mem_ball ha hb V
  have hnc : -c ∈ ball (0 : H) 1 := by simpa using hc
  let P : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
    (normBlockOp a U).comp (normBlockOp b V)
  let R : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ) :=
    P.comp (normBlockOp (-c) 1)
  have hP_J : P.adjoint.comp ((signatureOp H).comp P) = signatureOp H := by
    calc
      P.adjoint.comp ((signatureOp H).comp P)
        = (normBlockOp b V).adjoint.comp
            (((normBlockOp a U).adjoint.comp ((signatureOp H).comp (normBlockOp a U))).comp
              (normBlockOp b V)) := by
          ext v
          simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp]
      _ = (normBlockOp b V).adjoint.comp ((signatureOp H).comp (normBlockOp b V)) := by
          rw [normBlockOp_j_unitary ha U]
      _ = signatureOp H := normBlockOp_j_unitary hb V
  have hR_J : R.adjoint.comp ((signatureOp H).comp R) = signatureOp H := by
    calc
      R.adjoint.comp ((signatureOp H).comp R)
        = (normBlockOp (-c) 1).adjoint.comp
            ((P.adjoint.comp ((signatureOp H).comp P)).comp (normBlockOp (-c) 1)) := by
          ext v
          simp only [R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp]
      _ = (normBlockOp (-c) 1).adjoint.comp ((signatureOp H).comp (normBlockOp (-c) 1)) := by
          rw [hP_J]
      _ = signatureOp H := normBlockOp_j_unitary hnc 1
  let e0 : WithLp 2 (H × ℂ) := WithLp.toLp 2 ((0 : H), (1 : ℂ))
  have hR_e0 : ∃ μ : ℂ, R e0 = μ • e0 := by
    have h1 := normBlockOp_apply_pair_one hnc 1 (by simp : ‖(0 : H)‖ ≤ 1)
    have h2 := normBlockOp_apply_pair_one hb V (le_of_lt (mem_ball_zero_iff.mp hc))
    have h3 := normBlockOp_apply_pair_one ha U (le_of_lt (mem_ball_zero_iff.mp ha))
    rw [mobiusMap_zero_right, OneMemClass.coe_one, one_apply_eq_self, neg_neg] at h1
    rw [mobiusMap_apply_autCompParam ha hb V] at h2
    rw [mobiusMap_self] at h3
    refine ⟨((alpha (-c))⁻¹ : ℂ) * (1 - ⟪-c, 0⟫_ℂ) *
      (((alpha b)⁻¹ : ℂ) * (1 - ⟪b, c⟫_ℂ)) *
      (((alpha a)⁻¹ : ℂ) * (1 - ⟪a, a⟫_ℂ)), ?_⟩
    dsimp only [R, P, e0, ContinuousLinearMap.comp_apply]
    rw [h1, map_smul (normBlockOp b V), map_smul (normBlockOp a U), h2,
      map_smul (normBlockOp a U), h3]
    module
  rcases hR_e0 with ⟨μ, hRμ⟩
  have hμ_norm : ‖μ‖ = 1 := by
    have hJ := DFunLike.congr_fun hR_J e0
    simp only [ContinuousLinearMap.comp_apply] at hJ
    have hin : ⟪signatureOp H (R e0), R e0⟫_ℂ = ⟪signatureOp H e0, e0⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hJ]
    rw [hRμ, map_smul, inner_smul_left, inner_smul_right, inner_signatureOp_apply] at hin
    simp only [e0, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, norm_one] at hin
    have hsq : ‖μ‖ ^ 2 = 1 := by
      have hm : starRingEnd ℂ μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_num at hin
      rw [hm] at hin
      exact Complex.ofReal_injective hin
    nlinarith [norm_nonneg μ]
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ_norm]; exact one_ne_zero)
  have hR_x0 : ∀ x : H, (R (WithLp.toLp 2 (x, (0 : ℂ)))).snd = 0 := by
    intro x
    let ux : WithLp 2 (H × ℂ) := WithLp.toLp 2 (x, (0 : ℂ))
    have hJ := DFunLike.congr_fun hR_J ux
    simp only [ContinuousLinearMap.comp_apply] at hJ
    have hin : ⟪signatureOp H (R ux), e0⟫_ℂ = ⟪signatureOp H ux, e0⟫_ℂ := by
      calc
        ⟪signatureOp H (R ux), e0⟫_ℂ
          = (μ⁻¹) * ⟪signatureOp H (R ux), μ • e0⟫_ℂ := by
            rw [inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hμ_ne, one_mul]
        _ = (μ⁻¹) * ⟪signatureOp H (R ux), R e0⟫_ℂ := by rw [← hRμ]
        _ = (μ⁻¹) * ⟪R.adjoint (signatureOp H (R ux)), e0⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_left]
        _ = (μ⁻¹) * ⟪signatureOp H ux, e0⟫_ℂ := by rw [hJ]
        _ = ⟪signatureOp H ux, e0⟫_ℂ := by
            simp [ux, e0, WithLp.prod_inner_apply]
    simp only [ux, e0, WithLp.prod_inner_apply, signatureOp_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, inner_zero_right, RCLike.inner_apply, zero_add, one_mul, map_neg,
      map_zero, neg_zero] at hin
    have hconj := congrArg (starRingEnd ℂ) hin
    simpa using hconj
  let inlH : H →L[ℂ] WithLp 2 (H × ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp 2 (x, (0 : ℂ))
        map_add' := fun x y ↦ by
          apply WithLp.ofLp_injective 2
          refine Prod.ext (by simp) (by simp)
        map_smul' := fun c x ↦ by
          apply WithLp.ofLp_injective 2
          refine Prod.ext (by simp) (by simp) }
      1 fun x ↦ by
        change ‖WithLp.toLp 2 (x, (0 : ℂ))‖ ≤ 1 * ‖x‖
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (x, (0 : ℂ))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 (x, (0 : ℂ))), norm_nonneg x]
  let fstH : WithLp 2 (H × ℂ) →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ v.fst
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun v ↦ by
        change ‖v.fst‖ ≤ 1 * ‖v‖
        rw [one_mul]
        have hsq : ‖v‖ ^ 2 = ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v
        nlinarith [norm_nonneg v, norm_nonneg v.fst, sq_nonneg ‖v.snd‖]
  let T : H →L[ℂ] H := fstH.comp (R.comp inlH)
  have hT_apply : ∀ x : H, R (WithLp.toLp 2 (x, (0 : ℂ))) = WithLp.toLp 2 (T x, (0 : ℂ)) := by
    intro x
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl (hR_x0 x)
  have hT_inner : ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    let ux : WithLp 2 (H × ℂ) := WithLp.toLp 2 (x, (0 : ℂ))
    let uy : WithLp 2 (H × ℂ) := WithLp.toLp 2 (y, (0 : ℂ))
    have hJ := DFunLike.congr_fun hR_J ux
    simp only [ContinuousLinearMap.comp_apply] at hJ
    have hin : ⟪signatureOp H (R ux), R uy⟫_ℂ = ⟪signatureOp H ux, uy⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hJ]
    rw [hT_apply x, hT_apply y] at hin
    simpa [ux, uy, WithLp.prod_inner_apply, signatureOp_apply] using hin
  have hT_surj : Function.Surjective T := by
    intro y
    have hR_surj : Function.Surjective R := by
      change Function.Surjective
        (fun v ↦ (normBlockOp a U) ((normBlockOp b V) ((normBlockOp (-c) 1) v)))
      exact (normBlockOp_surjective ha U).comp
        ((normBlockOp_surjective hb V).comp (normBlockOp_surjective hnc 1))
    rcases hR_surj (WithLp.toLp 2 (y, (0 : ℂ))) with ⟨w, hw⟩
    have hw_decomp : w = WithLp.toLp 2 (w.fst, (0 : ℂ)) + w.snd • e0 := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_ <;> simp [e0]
    rw [hw_decomp, map_add, map_smul, hT_apply, hRμ] at hw
    have hw_snd : w.snd * μ = 0 := by
      have := congrArg WithLp.snd hw
      simpa [e0] using this
    have hws0 : w.snd = 0 := (mul_eq_zero.mp hw_snd).resolve_right hμ_ne
    refine ⟨w.fst, ?_⟩
    have := congrArg WithLp.fst hw
    simpa [e0, hws0] using this
  have hT_unit : T ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff]
    have hstarT : star T * T = 1 := by
      ext x
      apply ext_inner_right ℂ
      intro y
      rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, one_apply_eq_self]
      exact hT_inner x y
    refine ⟨hstarT, ?_⟩
    ext y
    rcases hT_surj y with ⟨x, rfl⟩
    have hx := DFunLike.congr_fun hstarT x
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hx
    simp only [mul_apply_eq_comp, one_apply_eq_self]
    exact congrArg T hx
  let W_op : H →L[ℂ] H := (μ⁻¹) • T
  have hW_unit : W_op ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff] at hT_unit ⊢
    rcases hT_unit with ⟨h1, h2⟩
    have hμinv : star (μ⁻¹) * μ⁻¹ = 1 := by
      rw [star_inv₀, Complex.star_def, ← mul_inv, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hμ_norm]
      simp
    refine ⟨?_, ?_⟩
    · ext x
      have h1x := DFunLike.congr_fun h1 x
      simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, one_apply_eq_self] at h1x
      have hadj : (μ⁻¹ • T).adjoint = star (μ⁻¹) • T.adjoint := by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint]
      simp only [W_op, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        one_apply_eq_self]
      rw [hadj, smul_apply, smul_apply, map_smul T.adjoint, smul_smul, hμinv, one_smul, h1x]
    · ext x
      have h2x := DFunLike.congr_fun h2 x
      simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, one_apply_eq_self] at h2x
      have hadj : (μ⁻¹ • T).adjoint = star (μ⁻¹) • T.adjoint := by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint]
      simp only [W_op, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        one_apply_eq_self]
      rw [hadj, smul_apply, smul_apply, map_smul T, smul_smul, mul_comm, hμinv, one_smul, h2x]
  let W : unitary (H →L[ℂ] H) := ⟨W_op, hW_unit⟩
  refine ⟨W, fun z hz ↦ ?_⟩
  have hP_eq : P = R.comp (normBlockOp c 1) := by
    ext v
    simp only [R, ContinuousLinearMap.comp_apply]
    have hcc := DFunLike.congr_fun (normBlockOp_one_comp_neg hnc) v
    simp only [neg_neg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcc
    rw [hcc]
  have hPz := DFunLike.congr_fun hP_eq (WithLp.toLp 2 (z, (1 : ℂ)))
  simp only [P, ContinuousLinearMap.comp_apply] at hPz
  have hb_mem : ‖mobiusMap b V z‖ ≤ 1 := by
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact le_of_lt (mem_ball_zero_iff.mp (mobiusMap_mem_ball hb V (mem_ball_zero_iff.mpr hlt)))
    · exact le_of_eq (mobiusMap_norm_eq_one hb V heq)
  have h_lhs : normBlockOp a U (normBlockOp b V (WithLp.toLp 2 (z, (1 : ℂ)))) =
      ((((alpha b)⁻¹ : ℂ) * (1 - ⟪b, z⟫_ℂ)) *
        (((alpha a)⁻¹ : ℂ) * (1 - ⟪a, mobiusMap b V z⟫_ℂ))) •
        WithLp.toLp 2 (mobiusMap a U (mobiusMap b V z), (1 : ℂ)) := by
    rw [normBlockOp_apply_pair_one hb V hz, map_smul, normBlockOp_apply_pair_one ha U hb_mem,
      smul_smul]
  have h_rhs : R (normBlockOp c 1 (WithLp.toLp 2 (z, (1 : ℂ)))) =
      ((((alpha c)⁻¹ : ℂ) * (1 - ⟪c, z⟫_ℂ)) * μ) •
        WithLp.toLp 2 (mobiusMap c W z, (1 : ℂ)) := by
    rw [normBlockOp_apply_pair_one hc 1 hz, map_smul]
    have hR_pair : R (WithLp.toLp 2 (mobiusMap c 1 z, (1 : ℂ))) =
        μ • WithLp.toLp 2 (mobiusMap c W z, (1 : ℂ)) := by
      have hdecomp : WithLp.toLp 2 (mobiusMap c 1 z, (1 : ℂ)) =
          WithLp.toLp 2 (mobiusMap c 1 z, (0 : ℂ)) + e0 := by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_ <;> simp [e0]
      rw [hdecomp, map_add, hT_apply, hRμ, mobiusMap_unitary_left c W z]
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst,
          e0, smul_zero, add_zero]
        change T (mobiusMap c 1 z) = μ • ((μ⁻¹) • T (mobiusMap c 1 z))
        rw [smul_smul, mul_inv_cancel₀ hμ_ne, one_smul]
      · simp [e0]
    rw [hR_pair, smul_smul]
  rw [h_lhs, h_rhs] at hPz
  have hsnd_eq : (((alpha b)⁻¹ : ℂ) * (1 - ⟪b, z⟫_ℂ)) *
      (((alpha a)⁻¹ : ℂ) * (1 - ⟪a, mobiusMap b V z⟫_ℂ)) =
      (((alpha c)⁻¹ : ℂ) * (1 - ⟪c, z⟫_ℂ)) * μ := by
    have := congrArg WithLp.snd hPz
    simpa using this
  have hscalar_ne : (((alpha c)⁻¹ : ℂ) * (1 - ⟪c, z⟫_ℂ)) * μ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) hμ_ne
    · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (alpha_ne_zero hc))
    · exact one_sub_inner_ne_zero hc hz
  rw [hsnd_eq] at hPz
  have hfst_eq := congrArg WithLp.fst hPz
  dsimp only [WithLp.fst] at hfst_eq
  simp only [WithLp.ofLp_smul, Prod.smul_fst] at hfst_eq
  exact smul_right_injective H hscalar_ne hfst_eq

/-- The unitary factor $W$ in the composite Möbius automorphism
$\phi_{a, U} \circ \phi_{b, V} = \phi_{c, W}$. -/
noncomputable def autCompUnitary {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1)
    (U V : unitary (H →L[ℂ] H)) : unitary (H →L[ℂ] H) :=
  Classical.choose (mobiusMap_comp ha hb U V)

theorem mobiusMap_comp_autCompUnitary {a b : H} (ha : a ∈ ball (0 : H) 1)
    (hb : b ∈ ball (0 : H) 1) (U V : unitary (H →L[ℂ] H)) {z : H} (hz : ‖z‖ ≤ 1) :
    mobiusMap a U (mobiusMap b V z) =
      mobiusMap (autCompParam b V a) (autCompUnitary ha hb U V) z :=
  Classical.choose_spec (mobiusMap_comp ha hb U V) z hz

end AutomorphismComposition

section AutNormBlockAndFibre

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- The set of normalized $J$-unitary block operators $\widetilde{M}_{\phi_{a, U}}$
representing automorphisms of the unit ball $B \subset \mathcal{H}$. -/
def autNormBlockSet : Set (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) :=
  {M | ∃ a ∈ ball (0 : H) 1, ∃ U : unitary (H →L[ℂ] H), M = normBlockOp a U}

@[simp]
theorem mem_autNormBlockSet_iff {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} :
    M ∈ autNormBlockSet H ↔
      ∃ a ∈ ball (0 : H) 1, ∃ U : unitary (H →L[ℂ] H), M = normBlockOp a U :=
  Iff.rfl

theorem normBlockOp_mem_autNormBlockSet {a : H} (ha : a ∈ ball (0 : H) 1)
    (U : unitary (H →L[ℂ] H)) :
    normBlockOp a U ∈ autNormBlockSet H :=
  ⟨a, ha, U, rfl⟩

/-- The unique ball parameter $a \in B$ of a normalized block operator
$M = \widetilde{M}_{\phi_{a, U}} \in \mathrm{autNormBlockSet}\ \mathcal{H}$. -/
noncomputable def ballParam (M : autNormBlockSet H) : ball (0 : H) 1 :=
  ⟨Classical.choose M.2, (Classical.choose_spec M.2).1⟩

/-- The unique unitary parameter $U$ of a normalized block operator
$M = \widetilde{M}_{\phi_{a, U}} \in \mathrm{autNormBlockSet}\ \mathcal{H}$. -/
noncomputable def unitaryParam (M : autNormBlockSet H) : unitary (H →L[ℂ] H) :=
  Classical.choose (Classical.choose_spec M.2).2

theorem normBlockOp_ballParam_unitaryParam (M : autNormBlockSet H) :
    normBlockOp (ballParam M).1 (unitaryParam M) = M.1 :=
  (Classical.choose_spec (Classical.choose_spec M.2).2).symm

private lemma mem_ball_of_normBlockOp_mem_autNormBlockSet {a : H} {U : unitary (H →L[ℂ] H)}
    (hmem : normBlockOp a U ∈ autNormBlockSet H) :
    a ∈ ball (0 : H) 1 := by
  by_contra ha
  rw [mem_ball_zero_iff, not_lt] at ha
  have hα : alpha a = 0 := by
    rw [alpha_def, Real.sqrt_eq_zero']
    nlinarith [norm_nonneg a]
  have h0 : normBlockOp a U = 0 := by
    ext v
    simp [normBlockOp_apply, hα]
  rcases hmem with ⟨b, hb, V, heq⟩
  rw [h0] at heq
  have hsnd := congrArg WithLp.snd (DFunLike.congr_fun heq (WithLp.toLp 2 (0, (1 : ℂ))))
  simp [normBlockOp_apply, blockOp_apply] at hsnd
  exact alpha_ne_zero hb (Complex.ofReal_eq_zero.mp hsnd.symm)

@[simp]
theorem ballParam_normBlockOp_val {a : H} (U : unitary (H →L[ℂ] H))
    {hmem : normBlockOp a U ∈ autNormBlockSet H} :
    (ballParam ⟨normBlockOp a U, hmem⟩).1 = a := by
  have ha := mem_ball_of_normBlockOp_mem_autNormBlockSet hmem
  have h := normBlockOp_injective
    (a₁ := (ballParam ⟨normBlockOp a U, hmem⟩, unitaryParam ⟨normBlockOp a U, hmem⟩))
    (a₂ := (⟨a, ha⟩, U))
    (normBlockOp_ballParam_unitaryParam ⟨normBlockOp a U, hmem⟩)
  exact congrArg (fun p : ball (0 : H) 1 × unitary (H →L[ℂ] H) ↦ p.1.1) h

@[simp]
theorem unitaryParam_normBlockOp {a : H} (U : unitary (H →L[ℂ] H))
    {hmem : normBlockOp a U ∈ autNormBlockSet H} :
    unitaryParam ⟨normBlockOp a U, hmem⟩ = U := by
  have ha := mem_ball_of_normBlockOp_mem_autNormBlockSet hmem
  have h := normBlockOp_injective
    (a₁ := (ballParam ⟨normBlockOp a U, hmem⟩, unitaryParam ⟨normBlockOp a U, hmem⟩))
    (a₂ := (⟨a, ha⟩, U))
    (normBlockOp_ballParam_unitaryParam ⟨normBlockOp a U, hmem⟩)
  exact congrArg Prod.snd h

/-- The composition product $\widetilde{M}_{\phi} \odot \widetilde{M}_{\psi} =
\widetilde{M}_{\phi \circ \psi}$ on normalized block operators. -/
noncomputable def normBlockMul (M N : autNormBlockSet H) : autNormBlockSet H :=
  ⟨normBlockOp (autCompParam (ballParam N).1 (unitaryParam N) (ballParam M).1)
    (autCompUnitary (ballParam M).2 (ballParam N).2 (unitaryParam M) (unitaryParam N)),
   normBlockOp_mem_autNormBlockSet
     (autCompParam_mem_ball (ballParam M).2 (ballParam N).2 (unitaryParam N)) _⟩

/-- The composition inverse $\widetilde{M}_{\phi_{b, V}}^{-1} = \widetilde{M}_{\phi_{b, V}^{-1}}
= \widetilde{M}_{\phi_{-V b, V^*}}$ on normalized block operators. -/
noncomputable def normBlockInv (N : autNormBlockSet H) : autNormBlockSet H :=
  ⟨normBlockOp (-((unitaryParam N : H →L[ℂ] H) (ballParam N).1)) (star (unitaryParam N)),
   normBlockOp_mem_autNormBlockSet (by
     rw [mem_ball_zero_iff, norm_neg, unitary_norm_apply]
     exact mem_ball_zero_iff.mp (ballParam N).2) _⟩

@[simp]
theorem normBlockMul_mk {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1)
    (U V : unitary (H →L[ℂ] H)) :
    normBlockMul ⟨normBlockOp a U, normBlockOp_mem_autNormBlockSet ha U⟩
      ⟨normBlockOp b V, normBlockOp_mem_autNormBlockSet hb V⟩ =
      ⟨normBlockOp (autCompParam b V a) (autCompUnitary ha hb U V),
       normBlockOp_mem_autNormBlockSet (autCompParam_mem_ball ha hb V) _⟩ := by
  apply Subtype.ext
  dsimp only [normBlockMul]
  simp only [ballParam_normBlockOp_val, unitaryParam_normBlockOp]

@[simp]
theorem normBlockInv_mk {b : H} (hb : b ∈ ball (0 : H) 1) (V : unitary (H →L[ℂ] H)) :
    normBlockInv ⟨normBlockOp b V, normBlockOp_mem_autNormBlockSet hb V⟩ =
      ⟨normBlockOp (-((V : H →L[ℂ] H) b)) (star V), normBlockOp_mem_autNormBlockSet (by
        rw [mem_ball_zero_iff, norm_neg, unitary_norm_apply]
        exact mem_ball_zero_iff.mp hb) _⟩ := by
  apply Subtype.ext
  dsimp only [normBlockInv]
  rw [ballParam_normBlockOp_val, unitaryParam_normBlockOp]

private lemma autNormBlockSet_ext_of_mobiusMap {M N : autNormBlockSet H}
    (h : ∀ z ∈ ball (0 : H) 1,
      mobiusMap (ballParam M).1 (unitaryParam M) z =
        mobiusMap (ballParam N).1 (unitaryParam N) z) :
    M = N := by
  have hzN := h (ballParam N).1 (ballParam N).2
  rw [mobiusMap_self] at hzN
  have ha_eq : (ballParam N).1 = (ballParam M).1 :=
    (mobiusMap_eq_zero_iff (ballParam M).2 (unitaryParam M)
      (le_of_lt (mem_ball_zero_iff.mp (ballParam N).2))).mp hzN
  have hU_eq : unitaryParam M = unitaryParam N := by
    apply Subtype.ext
    ext x
    by_cases hx0 : x = 0
    · subst hx0; simp
    · let r : ℂ := ((2 * ‖x‖ : ℝ) : ℂ)⁻¹
      have hr_ne : r ≠ 0 := by
        refine inv_ne_zero ?_
        exact_mod_cast (by positivity : (2 : ℝ) * ‖x‖ ≠ 0)
      let w : H := r • x
      have hw : w ∈ ball (0 : H) 1 := by
        rw [mem_ball_zero_iff]
        simp only [w, r, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖x‖)]
        have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        rw [inv_mul_eq_div, div_lt_one (by positivity)]
        linarith
      have hnegM : -(ballParam M).1 ∈ ball (0 : H) 1 := by
        rw [mem_ball_zero_iff, norm_neg]
        exact mem_ball_zero_iff.mp (ballParam M).2
      let z : H := mobiusMap (-(ballParam M).1) 1 w
      have hz : z ∈ ball (0 : H) 1 := mobiusMap_mem_ball hnegM 1 hw
      have hmz := h z hz
      rw [← ha_eq, mobiusMap_unitary_left (ballParam N).1 (unitaryParam M) z,
        mobiusMap_unitary_left (ballParam N).1 (unitaryParam N) z] at hmz
      dsimp only [z] at hmz
      rw [← ha_eq,
        mobiusMap_inv_right (ballParam N).2 (le_of_lt (mem_ball_zero_iff.mp hw))] at hmz
      exact smul_right_injective H hr_ne (by simpa [w] using hmz)
  apply Subtype.ext
  rw [← normBlockOp_ballParam_unitaryParam M, ← normBlockOp_ballParam_unitaryParam N,
    ha_eq, hU_eq]

private lemma mobiusMap_normBlockMul (M N : autNormBlockSet H) {z : H} (hz : ‖z‖ ≤ 1) :
    mobiusMap (ballParam (normBlockMul M N)).1 (unitaryParam (normBlockMul M N)) z =
      mobiusMap (ballParam M).1 (unitaryParam M)
        (mobiusMap (ballParam N).1 (unitaryParam N) z) := by
  dsimp only [normBlockMul]
  rw [ballParam_normBlockOp_val, unitaryParam_normBlockOp]
  exact (mobiusMap_comp_autCompUnitary (ballParam M).2 (ballParam N).2
    (unitaryParam M) (unitaryParam N) hz).symm

private lemma mobiusMap_normBlockInv_left (N : autNormBlockSet H) {z : H} (hz : ‖z‖ ≤ 1) :
    mobiusMap (ballParam (normBlockInv N)).1 (unitaryParam (normBlockInv N))
      (mobiusMap (ballParam N).1 (unitaryParam N) z) = z := by
  dsimp only [normBlockInv]
  rw [ballParam_normBlockOp_val, unitaryParam_normBlockOp]
  exact mobiusMap_inv_conj_left (ballParam N).2 (unitaryParam N) hz

private lemma mobiusMap_normBlockInv_right (N : autNormBlockSet H) {z : H} (hz : ‖z‖ ≤ 1) :
    mobiusMap (ballParam N).1 (unitaryParam N)
      (mobiusMap (ballParam (normBlockInv N)).1 (unitaryParam (normBlockInv N)) z) = z := by
  dsimp only [normBlockInv]
  rw [ballParam_normBlockOp_val, unitaryParam_normBlockOp]
  exact mobiusMap_inv_conj_right (ballParam N).2 (unitaryParam N) hz

theorem normBlockMul_inv_cancel_right (M K N : autNormBlockSet H) :
    normBlockMul (normBlockMul M (normBlockInv K)) (normBlockMul K (normBlockInv N)) =
      normBlockMul M (normBlockInv N) := by
  refine autNormBlockSet_ext_of_mobiusMap fun z hz ↦ ?_
  have hz1 : ‖z‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hz)
  have hz2 : ‖mobiusMap (ballParam (normBlockInv N)).1 (unitaryParam (normBlockInv N)) z‖ ≤ 1 :=
    le_of_lt (mem_ball_zero_iff.mp
      (mobiusMap_mem_ball (ballParam (normBlockInv N)).2 _ hz))
  have hz3 : ‖mobiusMap (ballParam (normBlockMul K (normBlockInv N))).1
      (unitaryParam (normBlockMul K (normBlockInv N))) z‖ ≤ 1 :=
    le_of_lt (mem_ball_zero_iff.mp
      (mobiusMap_mem_ball (ballParam (normBlockMul K (normBlockInv N))).2 _ hz))
  rw [mobiusMap_normBlockMul _ _ hz1, mobiusMap_normBlockMul _ _ hz3,
    mobiusMap_normBlockMul _ _ hz1, mobiusMap_normBlockInv_left K hz2,
    mobiusMap_normBlockMul _ _ hz1]

/-- The fibre $F_U = \{\widetilde{M}_{\phi_{a, U}} : a \in B\}$ of a unitary operator $U$. -/
def unitaryFibre (U : unitary (H →L[ℂ] H)) :
    Set (WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)) :=
  {M | ∃ a ∈ ball (0 : H) 1, M = normBlockOp a U}

@[simp]
theorem mem_unitaryFibre_iff (U : unitary (H →L[ℂ] H))
    {M : WithLp 2 (H × ℂ) →L[ℂ] WithLp 2 (H × ℂ)} :
    M ∈ unitaryFibre U ↔ ∃ a ∈ ball (0 : H) 1, M = normBlockOp a U :=
  Iff.rfl

theorem normBlockOp_mem_unitaryFibre {a : H} (ha : a ∈ ball (0 : H) 1)
    (U : unitary (H →L[ℂ] H)) :
    normBlockOp a U ∈ unitaryFibre U :=
  ⟨a, ha, rfl⟩

/-- The unique ball parameter $a \in B$ of an element
$\widetilde{M}_{\phi_{a, U}} \in F_U$. -/
noncomputable def fibreBallParam (U : unitary (H →L[ℂ] H)) (M : unitaryFibre U) :
    ball (0 : H) 1 :=
  ⟨Classical.choose M.2, (Classical.choose_spec M.2).1⟩

theorem normBlockOp_fibreBallParam (U : unitary (H →L[ℂ] H)) (M : unitaryFibre U) :
    normBlockOp (fibreBallParam U M).1 U = M.1 :=
  (Classical.choose_spec M.2).2.symm

@[simp]
theorem fibreBallParam_normBlockOp_val {a : H} (U : unitary (H →L[ℂ] H))
    {hmem : normBlockOp a U ∈ unitaryFibre U} :
    (fibreBallParam U ⟨normBlockOp a U, hmem⟩).1 = a := by
  have ha := mem_ball_of_normBlockOp_mem_autNormBlockSet
    (let ⟨b, hb, h⟩ := hmem; ⟨b, hb, U, h⟩)
  have h := normBlockOp_injective
    (a₁ := (fibreBallParam U ⟨normBlockOp a U, hmem⟩, U))
    (a₂ := (⟨a, ha⟩, U))
    (normBlockOp_fibreBallParam U ⟨normBlockOp a U, hmem⟩)
  exact congrArg (fun p : ball (0 : H) 1 × unitary (H →L[ℂ] H) ↦ p.1.1) h

/-- Canonical inclusion of the fibre $F_U$ into `autNormBlockSet H`. -/
def unitaryFibreToAut {U : unitary (H →L[ℂ] H)} (M : unitaryFibre U) : autNormBlockSet H :=
  ⟨M.1, let ⟨a, ha, hM⟩ := M.2; ⟨a, ha, U, hM⟩⟩

@[simp]
theorem unitaryFibreToAut_mk {a : H} (ha : a ∈ ball (0 : H) 1) (U : unitary (H →L[ℂ] H)) :
    unitaryFibreToAut (⟨normBlockOp a U, normBlockOp_mem_unitaryFibre ha U⟩ : unitaryFibre U) =
      ⟨normBlockOp a U, normBlockOp_mem_autNormBlockSet ha U⟩ := by
  apply Subtype.ext
  rfl

/-- Fibre multiplication $\widetilde{M}_{\phi_{a, U}} \odot \widetilde{M}_{\phi_{b, U}}$
in $F_U$, given by the representative in $F_U$ of the composite automorphism
$\phi_{a, U} \circ \phi_{b, U}$. -/
noncomputable def fibreMul (U : unitary (H →L[ℂ] H))
    (M N : unitaryFibre U) : unitaryFibre U :=
  ⟨normBlockOp (autCompParam (fibreBallParam U N).1 U (fibreBallParam U M).1) U,
   normBlockOp_mem_unitaryFibre
     (autCompParam_mem_ball (fibreBallParam U M).2 (fibreBallParam U N).2 U) U⟩

@[simp]
theorem fibreMul_mk {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1)
    (U : unitary (H →L[ℂ] H)) :
    fibreMul U ⟨normBlockOp a U, normBlockOp_mem_unitaryFibre ha U⟩
      ⟨normBlockOp b U, normBlockOp_mem_unitaryFibre hb U⟩ =
      ⟨normBlockOp (autCompParam b U a) U,
       normBlockOp_mem_unitaryFibre (autCompParam_mem_ball ha hb U) U⟩ := by
  apply Subtype.ext
  dsimp only [fibreMul]
  rw [fibreBallParam_normBlockOp_val, fibreBallParam_normBlockOp_val]

theorem norm_normBlockOp_autCompParam_le {a b : H} (ha : a ∈ ball (0 : H) 1)
    (hb : b ∈ ball (0 : H) 1) (U V W : unitary (H →L[ℂ] H)) :
    ‖normBlockOp (autCompParam b V a) W‖ ≤ ‖normBlockOp a U‖ * ‖normBlockOp b V‖ := by
  have hc := autCompParam_mem_ball ha hb V
  rw [norm_normBlockOp_eq_sqrt hc W, norm_normBlockOp_eq_sqrt ha U,
    norm_normBlockOp_eq_sqrt hb V, autCompParam_norm ha hb V]
  let b' : H := -((V : H →L[ℂ] H) b)
  have hb' : b' ∈ ball (0 : H) 1 := by
    rw [mem_ball_zero_iff]
    simp only [b', norm_neg, unitary_norm_apply]
    exact mem_ball_zero_iff.mp hb
  have hb'_norm : ‖b'‖ = ‖b‖ := by simp [b', unitary_norm_apply]
  let r : ℝ := ‖a‖
  let s : ℝ := ‖b‖
  let t : ℝ := ‖mobiusMap a 1 b'‖
  have hr0 : 0 ≤ r := norm_nonneg a
  have hs0 : 0 ≤ s := norm_nonneg b
  have ht0 : 0 ≤ t := norm_nonneg _
  have hr1 : r < 1 := mem_ball_zero_iff.mp ha
  have hs1 : s < 1 := mem_ball_zero_iff.mp hb
  have ht1 : t < 1 := mem_ball_zero_iff.mp (mobiusMap_mem_ball ha 1 hb')
  have hden_le : ‖1 - ⟪a, b'⟫_ℂ‖ ≤ 1 + r * s := by
    have hin : ‖⟪a, b'⟫_ℂ‖ ≤ r * s := by
      calc
        ‖⟪a, b'⟫_ℂ‖ ≤ ‖a‖ * ‖b'‖ := norm_inner_le_norm a b'
        _ = r * s := by rw [hb'_norm]
    calc
      ‖1 - ⟪a, b'⟫_ℂ‖ ≤ ‖(1 : ℂ)‖ + ‖⟪a, b'⟫_ℂ‖ := norm_sub_le _ _
      _ = 1 + ‖⟪a, b'⟫_ℂ‖ := by rw [norm_one]
      _ ≤ 1 + r * s := by linarith
  have hden_pos : 0 < ‖1 - ⟪a, b'⟫_ℂ‖ :=
    norm_pos_iff.mpr (one_sub_inner_ne_zero ha (le_of_lt hs1 |> fun _ ↦ by
      rw [hb'_norm]; exact le_of_lt hs1))
  have hden_sq : ‖1 - ⟪a, b'⟫_ℂ‖ ^ 2 ≤ (1 + r * s) ^ 2 := by gcongr
  have hsym := one_sub_norm_mobiusMap_sq ha hb'
  change 1 - t ^ 2 = ((1 - r ^ 2) * (1 - ‖b'‖ ^ 2)) / ‖1 - ⟪a, b'⟫_ℂ‖ ^ 2 at hsym
  rw [hb'_norm] at hsym
  have hrs_pos : 0 < 1 + r * s := by positivity
  have hnum_nonneg : 0 ≤ (1 - r ^ 2) * (1 - s ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  have h1_sub_t2 : ((1 - r ^ 2) * (1 - s ^ 2)) / (1 + r * s) ^ 2 ≤ 1 - t ^ 2 := by
    rw [hsym]
    exact div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hden_pos) hden_sq
  have ht_sq_le : t ^ 2 ≤ ((r + s) / (1 + r * s)) ^ 2 := by
    have hid : 1 - ((1 - r ^ 2) * (1 - s ^ 2)) / (1 + r * s) ^ 2 =
        ((r + s) / (1 + r * s)) ^ 2 := by
      field_simp
      ring
    linarith
  have ht_le : t ≤ (r + s) / (1 + r * s) := by
    have hnonneg : 0 ≤ (r + s) / (1 + r * s) := div_nonneg (by linarith) (le_of_lt hrs_pos)
    nlinarith [sq_nonneg (t - (r + s) / (1 + r * s))]
  have hquot_le : (1 + t) / (1 - t) ≤ ((1 + r) / (1 - r)) * ((1 + s) / (1 - s)) := by
    have h1t : 1 + t ≤ ((1 + r) * (1 + s)) / (1 + r * s) := by
      have hid : 1 + (r + s) / (1 + r * s) = ((1 + r) * (1 + s)) / (1 + r * s) := by
        field_simp
        ring
      linarith
    have h1subt : ((1 - r) * (1 - s)) / (1 + r * s) ≤ 1 - t := by
      have hid : 1 - (r + s) / (1 + r * s) = ((1 - r) * (1 - s)) / (1 + r * s) := by
        field_simp
        ring
      linarith
    have hpos1 : 0 < ((1 - r) * (1 - s)) / (1 + r * s) :=
      div_pos (mul_pos (by linarith) (by linarith)) hrs_pos
    have hpos2 : 0 < 1 - t := by linarith
    calc
      (1 + t) / (1 - t) ≤ (((1 + r) * (1 + s)) / (1 + r * s)) /
          (((1 - r) * (1 - s)) / (1 + r * s)) :=
        div_le_div₀ (by positivity) h1t hpos1 h1subt
      _ = ((1 + r) / (1 - r)) * ((1 + s) / (1 - s)) := by
        field_simp
  rw [← Real.sqrt_mul (div_nonneg (by linarith) (by linarith))]
  exact Real.sqrt_le_sqrt hquot_le

/-- Submultiplicativity of the operator norm under $\odot$ on `autNormBlockSet H`. -/
theorem norm_normBlockMul_le (M N : autNormBlockSet H) :
    ‖(normBlockMul M N).1‖ ≤ ‖M.1‖ * ‖N.1‖ := by
  have hM := normBlockOp_ballParam_unitaryParam M
  have hN := normBlockOp_ballParam_unitaryParam N
  rw [← hM, ← hN]
  exact norm_normBlockOp_autCompParam_le (ballParam M).2 (ballParam N).2
    (unitaryParam M) (unitaryParam N) _

/-- Theorem 1.5(a): submultiplicativity of the operator norm on the
unitary fibre $F_U$ under $\odot$, i.e.,
$\|\widetilde{M}_{\phi_{a, U}} \odot \widetilde{M}_{\phi_{b, U}}\| \leq
\|\widetilde{M}_{\phi_{a, U}}\| \|\widetilde{M}_{\phi_{b, U}}\|$. -/
theorem norm_fibreMul_le (U : unitary (H →L[ℂ] H)) (M N : unitaryFibre U) :
    ‖(fibreMul U M N).1‖ ≤ ‖M.1‖ * ‖N.1‖ := by
  have hM := normBlockOp_fibreBallParam U M
  have hN := normBlockOp_fibreBallParam U N
  rw [← hM, ← hN]
  exact norm_normBlockOp_autCompParam_le (fibreBallParam U M).2 (fibreBallParam U N).2 U U U

end AutNormBlockAndFibre

section HyperbolicMetricAndIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The hyperbolic (Poincaré--Bergman) distance
$d_{\mathrm{hyp}}(a, b) = \ln \frac{1 + \|\phi_{a, I}(b)\|}{1 - \|\phi_{a, I}(b)\|}$
on the open unit ball $B \subset \mathcal{H}$. -/
noncomputable def hypDist (a b : H) : ℝ :=
  Real.log ((1 + ‖mobiusMap a 1 b‖) / (1 - ‖mobiusMap a 1 b‖))

theorem hypDist_def (a b : H) :
    hypDist a b = Real.log ((1 + ‖mobiusMap a 1 b‖) / (1 - ‖mobiusMap a 1 b‖)) := by rfl

@[simp]
theorem hypDist_self (a : H) : hypDist a a = 0 := by
  simp [hypDist_def, mobiusMap_self]

theorem hypDist_nonneg {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1) :
    0 ≤ hypDist a b := by
  rw [hypDist_def]
  have ht1 : ‖mobiusMap a 1 b‖ < 1 := mem_ball_zero_iff.mp (mobiusMap_mem_ball ha 1 hb)
  have ht0 : 0 ≤ ‖mobiusMap a 1 b‖ := norm_nonneg _
  exact Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))

theorem hypDist_eq_zero_iff {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1) :
    hypDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    rw [hypDist_def] at h
    have ht1 : ‖mobiusMap a 1 b‖ < 1 := mem_ball_zero_iff.mp (mobiusMap_mem_ball ha 1 hb)
    have ht0 : 0 ≤ ‖mobiusMap a 1 b‖ := norm_nonneg _
    have hpos : 0 < (1 + ‖mobiusMap a 1 b‖) / (1 - ‖mobiusMap a 1 b‖) :=
      div_pos (by linarith) (by linarith)
    have hq1 : (1 + ‖mobiusMap a 1 b‖) / (1 - ‖mobiusMap a 1 b‖) = 1 :=
      (Real.log_eq_zero.mp h).resolve_left hpos.ne' |>.resolve_right (by linarith)
    have ht0' : ‖mobiusMap a 1 b‖ = 0 := by
      rw [div_eq_one_iff_eq (by linarith)] at hq1
      linarith
    have hm0 : mobiusMap a 1 b = 0 := norm_eq_zero.mp ht0'
    exact ((mobiusMap_eq_zero_iff ha 1 (le_of_lt (mem_ball_zero_iff.mp hb))).mp hm0).symm
  · rintro rfl
    exact hypDist_self a

theorem hypDist_symm {a b : H} (ha : a ∈ ball (0 : H) 1) (hb : b ∈ ball (0 : H) 1) :
    hypDist a b = hypDist b a := by
  have h1 := one_sub_norm_mobiusMap_sq ha hb
  have h2 := one_sub_norm_mobiusMap_sq hb ha
  have hinner : ‖1 - ⟪a, b⟫_ℂ‖ = ‖1 - ⟪b, a⟫_ℂ‖ := by
    have hconj : 1 - ⟪a, b⟫_ℂ = starRingEnd ℂ (1 - ⟪b, a⟫_ℂ) := by
      rw [map_sub, map_one, inner_conj_symm]
    rw [hconj, Complex.norm_conj]
  have hcomm : (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) = (1 - ‖b‖ ^ 2) * (1 - ‖a‖ ^ 2) := mul_comm _ _
  rw [hinner, hcomm] at h1
  have hnorm_eq : ‖mobiusMap a 1 b‖ = ‖mobiusMap b 1 a‖ := by
    have hsq : ‖mobiusMap a 1 b‖ ^ 2 = ‖mobiusMap b 1 a‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (mobiusMap a 1 b), norm_nonneg (mobiusMap b 1 a)]
  simp only [hypDist_def, hnorm_eq]

/-- The metric $d_U(\widetilde{M}_{\phi_{a, U}}, \widetilde{M}_{\phi_{b, U}}) =
2 \ln \|\widetilde{M}_{\phi_{a, U}} \odot \widetilde{M}_{\phi_{b, U}^{-1}}\|$
on the unitary fibre $F_U$. -/
noncomputable def fibreDist (U : unitary (H →L[ℂ] H)) (M N : unitaryFibre U) : ℝ :=
  2 * Real.log ‖(normBlockMul (unitaryFibreToAut M) (normBlockInv (unitaryFibreToAut N))).1‖

/-- Identity at line 1178 of `Manuscript.tex`:
$d_U(\widetilde{M}_{\phi_{a, U}}, \widetilde{M}_{\phi_{b, U}}) = d_{\mathrm{hyp}}(a, b)$. -/
theorem fibreDist_eq_hypDist (U : unitary (H →L[ℂ] H)) (M N : unitaryFibre U) :
    fibreDist U M N = hypDist (fibreBallParam U M).1 (fibreBallParam U N).1 := by
  let a := (fibreBallParam U M).1
  let b := (fibreBallParam U N).1
  have ha : a ∈ ball (0 : H) 1 := (fibreBallParam U M).2
  have hb : b ∈ ball (0 : H) 1 := (fibreBallParam U N).2
  have hM : M = ⟨normBlockOp a U, normBlockOp_mem_unitaryFibre ha U⟩ :=
    Subtype.ext (normBlockOp_fibreBallParam U M).symm
  have hN : N = ⟨normBlockOp b U, normBlockOp_mem_unitaryFibre hb U⟩ :=
    Subtype.ext (normBlockOp_fibreBallParam U N).symm
  have hvb : -((U : H →L[ℂ] H) b) ∈ ball (0 : H) 1 := by
    rw [mem_ball_zero_iff, norm_neg, unitary_norm_apply]
    exact mem_ball_zero_iff.mp hb
  change fibreDist U M N = hypDist a b
  rw [hM, hN]
  dsimp only [fibreDist]
  rw [unitaryFibreToAut_mk ha U, unitaryFibreToAut_mk hb U, normBlockInv_mk hb U,
    normBlockMul_mk ha hvb U (star U)]
  have hc := autCompParam_mem_ball ha hvb (star U)
  rw [norm_normBlockOp_eq_sqrt hc _, autCompParam_norm ha hvb (star U)]
  have harg : -((star U : unitary (H →L[ℂ] H)).1 (-((U : H →L[ℂ] H) b))) = b := by
    rw [map_neg, neg_neg, unitary_star_apply_apply]
  rw [harg]
  have ht1 : ‖mobiusMap a 1 b‖ < 1 := mem_ball_zero_iff.mp (mobiusMap_mem_ball ha 1 hb)
  have ht0 : 0 ≤ ‖mobiusMap a 1 b‖ := norm_nonneg _
  rw [Real.log_sqrt (div_nonneg (by linarith) (by linarith)), hypDist_def]
  ring

/-- Direct proof of the triangle inequality for $d_U$ from submultiplicativity of the operator
norm under $\odot$ (Remark in Section 5 of `Manuscript.tex`). -/
theorem fibreDist_triangle (U : unitary (H →L[ℂ] H)) (M K N : unitaryFibre U) :
    fibreDist U M N ≤ fibreDist U M K + fibreDist U K N := by
  let M' := unitaryFibreToAut M
  let K' := unitaryFibreToAut K
  let N' := unitaryFibreToAut N
  dsimp only [fibreDist]
  have hcomp : normBlockMul M' (normBlockInv N') =
      normBlockMul (normBlockMul M' (normBlockInv K')) (normBlockMul K' (normBlockInv N')) :=
    (normBlockMul_inv_cancel_right M' K' N').symm
  have hnorm_le : ‖(normBlockMul M' (normBlockInv N')).1‖ ≤
      ‖(normBlockMul M' (normBlockInv K')).1‖ * ‖(normBlockMul K' (normBlockInv N')).1‖ := by
    rw [hcomp]
    exact norm_normBlockMul_le _ _
  have hpos1 : 0 < ‖(normBlockMul M' (normBlockInv N')).1‖ := by
    rw [← normBlockOp_ballParam_unitaryParam]
    exact norm_normBlockOp_pos (ballParam _).2 _
  have hpos2 : 0 < ‖(normBlockMul M' (normBlockInv K')).1‖ := by
    rw [← normBlockOp_ballParam_unitaryParam]
    exact norm_normBlockOp_pos (ballParam _).2 _
  have hpos3 : 0 < ‖(normBlockMul K' (normBlockInv N')).1‖ := by
    rw [← normBlockOp_ballParam_unitaryParam]
    exact norm_normBlockOp_pos (ballParam _).2 _
  have hlog : Real.log ‖(normBlockMul M' (normBlockInv N')).1‖ ≤
      Real.log ‖(normBlockMul M' (normBlockInv K')).1‖ +
        Real.log ‖(normBlockMul K' (normBlockInv N')).1‖ := by
    rw [← Real.log_mul hpos2.ne' hpos3.ne']
    exact Real.log_le_log hpos1 hnorm_le
  linarith

theorem hypDist_triangle {a c b : H} (ha : a ∈ ball (0 : H) 1) (hc : c ∈ ball (0 : H) 1)
    (hb : b ∈ ball (0 : H) 1) :
    hypDist a b ≤ hypDist a c + hypDist c b := by
  let U : unitary (H →L[ℂ] H) := 1
  let M : unitaryFibre U := ⟨normBlockOp a U, normBlockOp_mem_unitaryFibre ha U⟩
  let K : unitaryFibre U := ⟨normBlockOp c U, normBlockOp_mem_unitaryFibre hc U⟩
  let N : unitaryFibre U := ⟨normBlockOp b U, normBlockOp_mem_unitaryFibre hb U⟩
  have htri := fibreDist_triangle U M K N
  rw [fibreDist_eq_hypDist, fibreDist_eq_hypDist, fibreDist_eq_hypDist] at htri
  dsimp only [M, K, N] at htri
  rw [fibreBallParam_normBlockOp_val, fibreBallParam_normBlockOp_val,
    fibreBallParam_normBlockOp_val] at htri
  exact htri

variable (H) in
/-- The open unit ball $B \subset \mathcal{H}$ equipped with the hyperbolic metric
$d_{\mathrm{hyp}}$. -/
structure HyperbolicBall where
  /-- The underlying vector in `Metric.ball (0 : H) 1`. -/
  val : H
  /-- Membership in the open unit ball `Metric.ball (0 : H) 1`. -/
  mem_ball : val ∈ ball (0 : H) 1

/-- The fibre $F_U = \{\widetilde{M}_{\phi_{a, U}} : a \in B\}$ equipped with the operator-norm
metric $d_U$. -/
structure UnitaryFibreSpace (U : unitary (H →L[ℂ] H)) where
  /-- The underlying normalized block operator in `unitaryFibre U`. -/
  val : unitaryFibre U

noncomputable instance instMetricSpaceHyperbolicBall : MetricSpace (HyperbolicBall H) :=
  @MetricSpace.mk (HyperbolicBall H)
    { dist := fun x y ↦ hypDist x.val y.val
      dist_self := fun x ↦ hypDist_self x.val
      dist_comm := fun x y ↦ hypDist_symm x.mem_ball y.mem_ball
      dist_triangle := fun x y z ↦ hypDist_triangle x.mem_ball y.mem_ball z.mem_ball
      edist_dist := fun _ _ ↦ rfl }
    (fun {x y} h ↦ by
      have hval : x.val = y.val := (hypDist_eq_zero_iff x.mem_ball y.mem_ball).mp h
      cases x; cases y; simp only [HyperbolicBall.mk.injEq]; exact hval)

noncomputable instance instMetricSpaceUnitaryFibreSpace (U : unitary (H →L[ℂ] H)) :
    MetricSpace (UnitaryFibreSpace U) :=
  @MetricSpace.mk (UnitaryFibreSpace U)
    { dist := fun M N ↦ fibreDist U M.val N.val
      dist_self := fun M ↦ by
        rw [fibreDist_eq_hypDist, hypDist_self]
      dist_comm := fun M N ↦ by
        rw [fibreDist_eq_hypDist, fibreDist_eq_hypDist]
        exact hypDist_symm (fibreBallParam U M.val).2 (fibreBallParam U N.val).2
      dist_triangle := fun M K N ↦ fibreDist_triangle U M.val K.val N.val
      edist_dist := fun _ _ ↦ rfl }
    (fun {M N} h ↦ by
      change fibreDist U M.val N.val = 0 at h
      rw [fibreDist_eq_hypDist] at h
      have hparam : (fibreBallParam U M.val).1 = (fibreBallParam U N.val).1 :=
        (hypDist_eq_zero_iff (fibreBallParam U M.val).2 (fibreBallParam U N.val).2).mp h
      have hval : M.val = N.val := by
        apply Subtype.ext
        rw [← normBlockOp_fibreBallParam U M.val, ← normBlockOp_fibreBallParam U N.val, hparam]
      cases M; cases N; simp only [UnitaryFibreSpace.mk.injEq]; exact hval)

/-- Theorem 1.5(b): the map
$\Gamma(\widetilde{M}_{\phi_{a, U}}) = a$ is a surjective isometry from $(F_U, d_U)$ onto
$(B, d_{\mathrm{hyp}})$. -/
@[expose] noncomputable def fibreToBallIsometry (U : unitary (H →L[ℂ] H)) :
    UnitaryFibreSpace U ≃ᵢ HyperbolicBall H where
  toFun M := ⟨(fibreBallParam U M.val).1, (fibreBallParam U M.val).2⟩
  invFun x := ⟨⟨normBlockOp x.val U, normBlockOp_mem_unitaryFibre x.mem_ball U⟩⟩
  left_inv M := by
    cases M with
    | mk M =>
      simp only [UnitaryFibreSpace.mk.injEq]
      apply Subtype.ext
      exact normBlockOp_fibreBallParam U M
  right_inv x := by
    cases x with
    | mk x hx =>
      simp only [HyperbolicBall.mk.injEq]
      rw [fibreBallParam_normBlockOp_val]
  isometry_toFun := by
    intro M N
    rw [edist_dist, edist_dist]
    congr 1
    exact (fibreDist_eq_hypDist U M.val N.val).symm

@[simp]
theorem fibreToBallIsometry_apply (U : unitary (H →L[ℂ] H)) (M : UnitaryFibreSpace U) :
    (fibreToBallIsometry U M).val = (fibreBallParam U M.val).1 :=
  rfl

@[simp]
theorem fibreToBallIsometry_symm_apply (U : unitary (H →L[ℂ] H)) (x : HyperbolicBall H) :
    ((fibreToBallIsometry U).symm x).val =
      ⟨normBlockOp x.val U, normBlockOp_mem_unitaryFibre x.mem_ball U⟩ :=
  rfl

end HyperbolicMetricAndIsometry

end Papers.arxiv_2606_18736
