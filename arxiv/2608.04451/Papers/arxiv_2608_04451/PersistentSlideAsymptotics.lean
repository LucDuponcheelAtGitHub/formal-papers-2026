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

public import Papers.arxiv_2608_04451.PersistentSlideCapture

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Persistent Sliding Asymptotics, Uniqueness, and Counterexample Theorem (`arXiv:2608.04451`)

This module establishes the asymptotic and uniqueness theory for the persistent sliding branch
from `appendix.tex`: bounded wrong-class weight spread
(`lem:app-spread`), divergence of `x`, `‖w‖`, `‖θ‖` and loss convergence to
`((p^2 - 1) / p^2) * log p` (`prop:app-divergence`), projective convergence to the flat-spectrum
ray `slideLimitRay p` with `fourierEnergyFrac → 2 / (p - 1)`, uniqueness along the constructed
Clarke sliding path (`prop:app-uniqueness`), and the full persistent sliding counterexample
theorem (`thm:app-persistent`).

## Main declarations

* `wMinus`, `wrongSpread`, `slideHalfSignVec`, `slideKappa`, `slideLimitRay`: wrong-class mean,
  wrong-class weight diameter, asymptotic input-block direction, scaling constant `κ_p`, and
  limiting parameter ray.
* `lem_app_spread`: nonincreasing diameter `wrongSpread` and uniform deviation bound along full
  sliding faces (`lem:app-spread`).
* `prop_app_divergence`: divergence of `preact 0 0`, `‖wPart‖`, `‖θ‖` and convergence of
  `lossFun` (`prop:app-divergence`).
* `prop_app_uniqueness`: uniqueness of Clarke trajectories starting in `slideRegion p γstar X`
  (`prop:app-uniqueness`).
* `thm_app_persistent`: full persistent, selection-independent Clarke counterexample theorem
  (`thm:app-persistent`).

## Source correspondence

* `appendix.tex` (`\label{thm:app-persistent}`, `\label{prop:app-divergence}`,
  `\label{lem:app-spread}`, `\label{app:balance-asymptotic}`, `\label{app:kappa}`,
  `\label{app:projective-limit}`, `\label{app:qfraction}`, `\label{prop:app-uniqueness}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function MeasureTheory Metric Set
open scoped InnerProductSpace ProbabilityTheory Topology

public section

section AsymptoticDefs

/-- Arithmetic mean `w_- = (p - 1)⁻¹ ∑_{j ≠ 0} w(j)` over wrong output classes. -/
noncomputable def wMinus (p : ℕ) [NeZero p] (w : VecSpace p) : ℝ :=
  ((p : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase (0 : ZMod p), w j

/-- Wrong-class weight spread `max_{j ≠ 0} w(j) - min_{j ≠ 0} w(j)`. -/
noncomputable def wrongSpread (p : ℕ) [NeZero p] (w : VecSpace p) : ℝ :=
  if h : (Finset.univ.erase (0 : ZMod p)).Nonempty then
    (Finset.univ.erase (0 : ZMod p)).sup' h w - (Finset.univ.erase (0 : ZMod p)).inf' h w
  else 0

/-- Asymptotic half-sign input block direction `V = (1/2, -1/2, …, -1/2) ∈ VecSpace p`. -/
noncomputable def slideHalfSignVec (p : ℕ) : VecSpace p :=
  WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- Asymptotic logit-margin slope `κ_p = p / √(2 * (p - 1))`. -/
noncomputable def slideKappa (p : ℕ) : ℝ :=
  (p : ℝ) / Real.sqrt (2 * ((p : ℝ) - 1))

/-- Asymptotic projective ray `(V, V, κ_p * q) ∈ ParamSpace p` along the persistent branch. -/
noncomputable def slideLimitRay (p : ℕ) : ParamSpace p :=
  mkParam p (slideHalfSignVec p) (slideHalfSignVec p) (slideKappa p • qVec p)

section BasicAsymptoticLemmas

/-- Definitional formula for `slideHalfSignVec`. -/
theorem slideHalfSignVec_def {p : ℕ} :
    slideHalfSignVec p =
      WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by rfl

/-- Definitional formula for `slideKappa`. -/
theorem slideKappa_def {p : ℕ} :
    slideKappa p = (p : ℝ) / Real.sqrt (2 * ((p : ℝ) - 1)) := by rfl

/-- Definitional formula for `slideLimitRay`. -/
theorem slideLimitRay_def {p : ℕ} :
    slideLimitRay p =
      mkParam p (slideHalfSignVec p) (slideHalfSignVec p) (slideKappa p • qVec p) := by rfl

variable {p : ℕ} [NeZero p]

/-- Definitional formula for `wMinus`. -/
theorem wMinus_def (w : VecSpace p) :
    wMinus p w = ((p : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase (0 : ZMod p), w j := by rfl

/-- Definitional formula for `wrongSpread`. -/
theorem wrongSpread_def (w : VecSpace p) :
    wrongSpread p w =
      if h : (Finset.univ.erase (0 : ZMod p)).Nonempty then
        (Finset.univ.erase (0 : ZMod p)).sup' h w - (Finset.univ.erase (0 : ZMod p)).inf' h w
      else 0 := by rfl

/-- Nonnegativity of `wrongSpread p w`. -/
theorem wrongSpread_nonneg (w : VecSpace p) : 0 ≤ wrongSpread p w := by
  rw [wrongSpread_def]
  split_ifs with h
  · obtain ⟨j₀, hj₀⟩ := h
    have h1 := Finset.inf'_le (f := w) hj₀
    have h2 := Finset.le_sup' (f := w) hj₀
    linarith
  · exact le_rfl

/-- Bound on pairwise differences `|w j - w k| ≤ wrongSpread p w` for nonzero `j, k`. -/
theorem abs_sub_le_wrongSpread (w : VecSpace p) {j k : ZMod p} (hj : j ≠ 0) (hk : k ≠ 0) :
    |w j - w k| ≤ wrongSpread p w := by
  have hjU : j ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hkU : k ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
  have hne : (Finset.univ.erase (0 : ZMod p)).Nonempty := ⟨j, hjU⟩
  rw [wrongSpread_def, dite_eq_left hne]
  have hj_le := Finset.le_sup' (f := w) hjU
  have hk_le := Finset.le_sup' (f := w) hkU
  have hj_ge := Finset.inf'_le (f := w) hjU
  have hk_ge := Finset.inf'_le (f := w) hkU
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Uniform bound `|w j - wMinus p w| ≤ wrongSpread p w` for every `j ≠ 0` when `2 ≤ p`. -/
theorem abs_sub_wMinus_le_wrongSpread (hp2 : 2 ≤ p) (w : VecSpace p)
    {j : ZMod p} (hj : j ≠ 0) : |w j - wMinus p w| ≤ wrongSpread p w := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  let U0 : Finset (ZMod p) := Finset.univ.erase 0
  have hcard : U0.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hcardR : (U0.card : ℝ) = (p : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub (NeZero.pos p), Nat.cast_one]
  have hdiff : w j - wMinus p w = ((p : ℝ) - 1)⁻¹ * ∑ k ∈ U0, (w j - w k) := by
    rw [wMinus_def]
    change w j - ((p : ℝ) - 1)⁻¹ * ∑ k ∈ U0, w k = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardR]
    field_simp [hp1_pos.ne']
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp1_pos.le)]
  calc ((p : ℝ) - 1)⁻¹ * |∑ k ∈ U0, (w j - w k)|
      ≤ ((p : ℝ) - 1)⁻¹ * ∑ k ∈ U0, |w j - w k| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hp1_pos.le)
    _ ≤ ((p : ℝ) - 1)⁻¹ * ∑ _ ∈ U0, wrongSpread p w := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp1_pos.le)
        exact Finset.sum_le_sum fun k hk ↦ abs_sub_le_wrongSpread w hj (Finset.ne_of_mem_erase hk)
    _ = wrongSpread p w := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardR]
        field_simp [hp1_pos.ne']

/-- Orthogonal centering decomposition `centerVec p w = (w 0 - wMinus p w) • qVec p + e` where `e`
has zero at `0` and `w j - wMinus p w` elsewhere, together with `⟪qVec p, e⟫ = 0`. -/
theorem centerVec_eq_add_spreadVec (hp2 : 2 ≤ p) (w : VecSpace p) :
    let e : VecSpace p := WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then 0 else w j - wMinus p w
    centerVec p w = (w 0 - wMinus p w) • qVec p + e ∧ ⟪qVec p, e⟫_ℝ = 0 := by
  intro e
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  let U0 : Finset (ZMod p) := Finset.univ.erase 0
  have hcardR : (U0.card : ℝ) = (p : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
      Nat.cast_sub (NeZero.pos p), Nat.cast_one]
  have hsum_U0 : ∑ j ∈ U0, w j = ((p : ℝ) - 1) * wMinus p w := by
    rw [wMinus_def]; dsimp only [U0]; field_simp [hp1_pos.ne']
  have hmu : meanWeight p w = ((p : ℝ)⁻¹) * (w 0 + ((p : ℝ) - 1) * wMinus p w) := by
    rw [meanWeight_def, ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ 0)]
    congr 1; exact congrArg (w 0 + ·) hsum_U0
  refine ⟨?_, ?_⟩
  · ext j
    rw [centerVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qVec_apply]
    dsimp only [e]
    rw [PiLp.toLp_apply]
    by_cases hj : j = 0
    · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl, hmu]
      field_simp [hp_pos.ne']; ring
    · rw [ite_eq_right hj, ite_eq_right hj, hmu]
      field_simp [hp_pos.ne']; ring
  · rw [PiLp.inner_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    have h0 : ⟪qVec p 0, e 0⟫_ℝ = 0 := by
      dsimp only [e]
      rw [PiLp.toLp_apply, ite_eq_left rfl, RCLike.inner_apply, conj_trivial, zero_mul]
    have hrest : ∑ j ∈ U0, ⟪qVec p j, e j⟫_ℝ = 0 := by
      have heq : ∑ j ∈ U0, ⟪qVec p j, e j⟫_ℝ =
          (-(p : ℝ)⁻¹) * ∑ j ∈ U0, (w j - wMinus p w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        dsimp only [e]
        rw [RCLike.inner_apply, conj_trivial, PiLp.toLp_apply, ite_eq_right hj0,
          qVec_of_ne_zero hj0]
        ring
      have hsum_e : ∑ j ∈ U0, (w j - wMinus p w) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_U0, Finset.sum_const, nsmul_eq_mul, hcardR, sub_self]
      rw [heq, hsum_e, mul_zero]
    rw [h0, zero_add, hrest]

/-- Exact positivity and flat `2 / (p - 1)` Fourier energy fractions at `slideLimitRay p`. -/
theorem slideLimitRay_props (hp5 : 5 ≤ p) :
    slideLimitRay p ≠ 0 ∧
    0 < centeredNormSq p (slideLimitRay p) ∧
    (∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
      fourierEnergyFrac p ζ (slideLimitRay p) = 2 / ((p : ℝ) - 1)) := by
  have h1 : centerVec p (uPart p (slideLimitRay p)) = (1 : ℝ) • qVec p := by
    rw [slideLimitRay_def, uPart_mkParam, slideHalfSignVec_def, centerVec_ite_zero,
      show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num]
  have h2 : centerVec p (vPart p (slideLimitRay p)) = (1 : ℝ) • qVec p := by
    rw [slideLimitRay_def, vPart_mkParam, slideHalfSignVec_def, centerVec_ite_zero,
      show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num]
  have h3 : centerVec p (wPart p (slideLimitRay p)) = slideKappa p • qVec p := by
    rw [slideLimitRay_def, wPart_mkParam, centerVec_smul, centerVec_qVec]
  have hc : (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 + (slideKappa p) ^ 2 ≠ 0 := by positivity
  have hcn := centeredNormSq_pos_of_qVec_smul (by omega) h1 h2 h3 hc
  refine ⟨ne_zero_of_centeredNormSq_pos hcn, hcn, fun ζ h1' h2' ↦ ?_⟩
  exact fourierEnergyFrac_eq_two_div_sub_one hp5 h1' h2' h1 h2 h3 hc

end BasicAsymptoticLemmas

end AsymptoticDefs

section SpreadDivergenceAndProjective

variable {p : ℕ} [NeZero p]

private lemma tendsto_atTop_add_const_inv {α : Type*} {l : Filter α} {f : ℝ → α} (T : ℝ)
    (h : Tendsto (fun s : ℝ ↦ f (T + s)) atTop l) : Tendsto f atTop l := by
  have hsub : Tendsto (fun t : ℝ ↦ t - T) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (-T) Filter.tendsto_id
  refine (h.comp hsub).congr fun t ↦ ?_
  dsimp only [Function.comp_def]
  rw [add_sub_cancel]

private lemma fullFace_derivs (hp5 : 5 ≤ p) {γstar X T_cap : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) (hT : 0 ≤ T_cap)
    {θ : ℝ → ParamSpace p}
    (hx : ∀ t ≥ 0, X < preact p (θ t) 0 0)
    (hk : ∀ t ≥ 0, ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p (θ t)))
    (hfull : ∀ t ≥ T_cap, ∀ j : ZMod p, j ≠ 0 →
      preact p (θ t) 0 j = 0 ∧ preact p (θ t) j 0 = 0)
    (hderiv : ∀ s ≥ 0, HasDerivAt (fun r ↦ θ (T_cap + r))
      (stratumField p γstar (Finset.univ.erase 0) (Finset.univ.erase 0) (θ (T_cap + s))) s) :
    let φ : ℝ → ParamSpace p := fun s ↦ θ (T_cap + s)
    let a : ℝ → ℝ := fun s ↦ uPart p (φ s) 0
    let b : ℝ → ℝ := fun s ↦ vPart p (φ s) 0
    let x : ℝ → ℝ := fun s ↦ preact p (φ s) 0 0
    let w : ℝ → VecSpace p := fun s ↦ wPart p (φ s)
    let A : ℝ → ℝ := fun s ↦ slideGap p (x s) (w s)
    (∀ s ≥ 0, 0 < A s) ∧
    (∀ s ≥ 0, HasDerivAt a (A s / (p : ℝ) ^ 3) s) ∧
    (∀ s ≥ 0, HasDerivAt b (A s / (p : ℝ) ^ 3) s) ∧
    (∀ s ≥ 0, HasDerivAt x (2 * A s / (p : ℝ) ^ 3) s) ∧
    (∀ s ≥ 0, a s - b s = a 0 - b 0) ∧
    (∀ s ≥ 0, ∀ c : ZMod p, HasDerivAt (fun r ↦ w r c)
      (-((p : ℝ) ^ 2)⁻¹ * (x s * (softmaxProb p (x s) (w s) c - if c = 0 then 1 else 0))) s) ∧
    (∀ s ≥ 0, ∀ j : ZMod p, j ≠ 0 → vPart p (φ s) j = -a s ∧ uPart p (φ s) j = -b s) := by
  intro φ a b x w A
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  let U0 : Finset (ZMod p) := Finset.univ.erase 0
  have hU0_notMem : (0 : ZMod p) ∉ U0 := Finset.notMem_erase 0 _
  have hU0_card : (U0.card : ℝ) = (p : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
      Nat.cast_sub (NeZero.pos p), Nat.cast_one]
  have hA_pos : ∀ s ≥ 0, 0 < A s := fun s hs ↦
    (stratumAlpha_unclamped_of_bounds hp5 hγ hX (S := U0)
      (hx (T_cap + s) (by linarith)).le
      (fun j hj ↦ (hk (T_cap + s) (by linarith) j hj).le)).1
  have hsum_alpha : ∀ s ≥ 0,
      ∑ j ∈ U0, stratumAlpha p γstar U0 (φ s) j * kinkSlope p j (w s) =
        ((p : ℝ) - 1) * (A s / (p : ℝ)) := fun s hs ↦ by
    have hu := (stratumAlpha_unclamped_of_bounds hp5 hγ hX (S := U0)
      (hx (T_cap + s) (by linarith)).le
      (fun j hj ↦ (hk (T_cap + s) (by linarith) j hj).le)).2
    have hcon : ∑ j ∈ U0, stratumAlpha p γstar U0 (φ s) j * kinkSlope p j (w s) =
        ∑ _ ∈ U0, (A s / (p : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have h1 := hu j (Finset.ne_of_mem_erase hj)
        rw [hU0_card] at h1
        simpa only [sub_add_cancel] using h1
    rw [hcon, Finset.sum_const, nsmul_eq_mul, hU0_card]
  have ha_d : ∀ s ≥ 0, HasDerivAt a (A s / (p : ℝ) ^ 3) s := fun s hs ↦ by
    refine (((EuclideanSpace.proj 0).comp (uPart p)).hasFDerivAt.comp_hasDerivAt s
      (hderiv s hs)).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
    rw [(stratumField_parts_eq hU0_notMem hU0_notMem (φ s)).1, hsum_alpha s hs]
    change ((p : ℝ) ^ 2)⁻¹ * (A s - ((p : ℝ) - 1) * (A s / p)) = A s / p ^ 3
    field_simp [hp_ne]; ring
  have hb_d : ∀ s ≥ 0, HasDerivAt b (A s / (p : ℝ) ^ 3) s := fun s hs ↦ by
    refine (((EuclideanSpace.proj 0).comp (vPart p)).hasFDerivAt.comp_hasDerivAt s
      (hderiv s hs)).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
    rw [(stratumField_parts_eq hU0_notMem hU0_notMem (φ s)).2.2.1, hsum_alpha s hs]
    change ((p : ℝ) ^ 2)⁻¹ * (A s - ((p : ℝ) - 1) * (A s / p)) = A s / p ^ 3
    field_simp [hp_ne]; ring
  have hx_d : ∀ s ≥ 0, HasDerivAt x (2 * A s / (p : ℝ) ^ 3) s := fun s hs ↦ by
    have heq : x = fun r ↦ a r + b r := funext fun r ↦ by simp [x, a, b, preact_def]
    rw [heq]
    exact ((ha_d s hs).add (hb_d s hs)).congr_deriv (by ring)
  have hdiff : ∀ s ≥ 0, a s - b s = a 0 - b 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | _
    · rfl
    · let g : ℝ → ℝ := fun r ↦ a r - b r
      have hc : ContinuousOn g (Icc 0 s) := fun r hr ↦
        ((ha_d r hr.1).sub (hb_d r hr.1)).continuousAt.continuousWithinAt
      have h1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hc
        (fun r hr ↦ ((ha_d r (interior_subset hr).1).sub
          (hb_d r (interior_subset hr).1)).hasDerivWithinAt) (fun _ _ ↦ by ring_nf; exact le_rfl)
      have h2 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s) hc
        (fun r hr ↦ ((ha_d r (interior_subset hr).1).sub
          (hb_d r (interior_subset hr).1)).hasDerivWithinAt) (fun _ _ ↦ by ring_nf; exact le_rfl)
      exact le_antisymm (h2 ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs) (h1 ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs)
  have hw_d : ∀ s ≥ 0, ∀ c : ZMod p, HasDerivAt (fun r ↦ w r c)
      (-((p : ℝ) ^ 2)⁻¹ * (x s * (softmaxProb p (x s) (w s) c - if c = 0 then 1 else 0))) s :=
    fun s hs c ↦ by
      refine (((EuclideanSpace.proj c).comp (wPart p)).hasFDerivAt.comp_hasDerivAt s
        (hderiv s hs)).congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
      rw [(stratumField_parts_eq hU0_notMem hU0_notMem (φ s)).2.2.2.2 c, centralSmoothField_def,
        gateGrad_def]
      simp [mkParam_def, x, w]
  have hface : ∀ s ≥ 0, ∀ j : ZMod p, j ≠ 0 →
      vPart p (φ s) j = -a s ∧ uPart p (φ s) j = -b s := fun s hs j hj ↦ by
    obtain ⟨h1, h2⟩ := hfull (T_cap + s) (by linarith) j hj
    simp only [preact_def] at h1 h2
    exact ⟨by linarith, by linarith⟩
  exact ⟨hA_pos, ha_d, hb_d, hx_d, hdiff, hw_d, hface⟩

private lemma fullFace_huv_norm (_hp2 : 2 ≤ p) {θ : ℝ → ParamSpace p} {T_cap : ℝ} (_hT : 0 ≤ T_cap)
    (hfull : ∀ t ≥ T_cap, ∀ j : ZMod p, j ≠ 0 →
      preact p (θ t) 0 j = 0 ∧ preact p (θ t) j 0 = 0)
    (hdiff : ∀ s ≥ 0, uPart p (θ (T_cap + s)) 0 - vPart p (θ (T_cap + s)) 0 =
      uPart p (θ T_cap) 0 - vPart p (θ T_cap) 0) :
    let φ : ℝ → ParamSpace p := fun s ↦ θ (T_cap + s)
    let Δ : ℝ := uPart p (θ T_cap) 0 - vPart p (θ T_cap) 0
    ∀ s ≥ 0,
      ‖uPart p (φ s)‖ ^ 2 + ‖vPart p (φ s)‖ ^ 2 =
        ((p : ℝ) / 2) * preact p (φ s) 0 0 ^ 2 + ((p : ℝ) / 2) * Δ ^ 2 ∧
      uPart p (φ s) = preact p (φ s) 0 0 • slideHalfSignVec p + (Δ / 2) • onesVec p ∧
      vPart p (φ s) = preact p (φ s) 0 0 • slideHalfSignVec p - (Δ / 2) • onesVec p := by
  intro φ Δ s hs
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let a : ℝ := uPart p (φ s) 0
  let b : ℝ := vPart p (φ s) 0
  let x : ℝ := preact p (φ s) 0 0
  have hxab : a + b = x := by simp [a, b, x, preact_def]
  have hdiff_s : a - b = Δ := by simpa only [a, b, φ, Δ, add_zero] using hdiff s hs
  have hface : ∀ j : ZMod p, j ≠ 0 → vPart p (φ s) j = -a ∧ uPart p (φ s) j = -b := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := hfull (T_cap + s) (by linarith) j hj
    simp only [preact_def] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hu_sq : ‖uPart p (φ s)‖ ^ 2 = a ^ 2 + ((p : ℝ) - 1) * b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
    have h0 : ‖uPart p (φ s) 0‖ ^ 2 = a ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hrest : ∑ j ∈ Finset.univ.erase (0 : ZMod p), ‖uPart p (φ s) j‖ ^ 2 =
        ∑ _ ∈ Finset.univ.erase (0 : ZMod p), b ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [(hface j (Finset.ne_of_mem_erase hj)).2, Real.norm_eq_abs, sq_abs, neg_sq]
    rw [h0, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.pos p), Nat.cast_one]
  have hv_sq : ‖vPart p (φ s)‖ ^ 2 = b ^ 2 + ((p : ℝ) - 1) * a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
    have h0 : ‖vPart p (φ s) 0‖ ^ 2 = b ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hrest : ∑ j ∈ Finset.univ.erase (0 : ZMod p), ‖vPart p (φ s) j‖ ^ 2 =
        ∑ _ ∈ Finset.univ.erase (0 : ZMod p), a ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [(hface j (Finset.ne_of_mem_erase hj)).1, Real.norm_eq_abs, sq_abs, neg_sq]
    rw [h0, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.pos p), Nat.cast_one]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [x] at hxab
    rw [hu_sq, hv_sq, ← hxab, ← hdiff_s]; ring
  · ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, slideHalfSignVec_def]
    by_cases hj : j = 0
    · subst hj; rw [ite_eq_left rfl]; linarith
    · rw [ite_eq_right hj, (hface j hj).2]; linarith
  · ext j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, slideHalfSignVec_def]
    by_cases hj : j = 0
    · subst hj; rw [ite_eq_left rfl]; linarith
    · rw [ite_eq_right hj, (hface j hj).1]; linarith

/-- **Bounded wrong-class spread (`lem:app-spread`)**: along any full-face solution
`r ↦ θ (T_cap + r)` on `[0, ∞)` with positive central preactivation `x(r) ≥ 0`, the wrong-class
diameter `wrongSpread p (wPart p (θ (T_cap + r)))` is nonincreasing, and every coordinate
deviation `w j - wMinus p w` (`j ≠ 0`) stays bounded by the initial full-face spread. -/
theorem lem_app_spread (hp5 : 5 ≤ p) {γstar X T_cap : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) (hT : 0 ≤ T_cap)
    {θ : ℝ → ParamSpace p}
    (hx : ∀ t ≥ 0, X < preact p (θ t) 0 0)
    (hk : ∀ t ≥ 0, ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p (θ t)))
    (hfull : ∀ t ≥ T_cap, ∀ j : ZMod p, j ≠ 0 →
      preact p (θ t) 0 j = 0 ∧ preact p (θ t) j 0 = 0)
    (hderiv : ∀ s ≥ 0, HasDerivAt (fun r ↦ θ (T_cap + r))
      (stratumField p γstar (Finset.univ.erase 0) (Finset.univ.erase 0) (θ (T_cap + s))) s) :
    AntitoneOn (fun s ↦ wrongSpread p (wPart p (θ (T_cap + s)))) (Ici 0) ∧
    ∀ s ≥ 0, ∀ j : ZMod p, j ≠ 0 →
      |wPart p (θ (T_cap + s)) j - wMinus p (wPart p (θ (T_cap + s)))| ≤
        wrongSpread p (wPart p (θ T_cap)) := by
  have hp2 : 2 ≤ p := by omega
  have hX_pos : 0 < X := lt_of_le_of_lt (by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    exact div_nonneg (by linarith) (by positivity)) hX
  obtain ⟨_, _, _, _, _, hw_d, _⟩ := fullFace_derivs hp5 hγ hX hT hx hk hfull hderiv
  let w : ℝ → VecSpace p := fun s ↦ wPart p (θ (T_cap + s))
  let x : ℝ → ℝ := fun s ↦ preact p (θ (T_cap + s)) 0 0
  have hdiff_ant : ∀ j k : ZMod p, j ≠ 0 → k ≠ 0 →
      AntitoneOn (fun s ↦ (w s j - w s k) ^ 2) (Ici 0) := by
    intro j k hj hk'
    have hcont : ContinuousOn (fun s ↦ (w s j - w s k) ^ 2) (Ici 0) := fun s hs ↦
      (((hw_d s hs j).sub (hw_d s hs k)).pow 2).continuousAt.continuousWithinAt
    have hd : ∀ s ≥ 0, HasDerivAt (fun r ↦ (w r j - w r k) ^ 2)
        (2 * (w s j - w s k) *
          (-((p : ℝ) ^ 2)⁻¹ * (x s * (softmaxProb p (x s) (w s) j - if j = 0 then 1 else 0)) -
           -((p : ℝ) ^ 2)⁻¹ * (x s * (softmaxProb p (x s) (w s) k - if k = 0 then 1 else 0)))) s :=
      fun s hs ↦ (((hw_d s hs j).sub (hw_d s hs k)).pow 2).congr_deriv
        (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]; rfl)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
      (fun s hs ↦ (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := interior_subset hs
    have hx0 : 0 ≤ x s := (hX_pos.trans (hx (T_cap + s) (by linarith))).le
    have hZ : 0 < ∑ c : ZMod p, Real.exp (x s * w s c) := sum_exp_pos _ _
    have hexp : 0 ≤ (w s j - w s k) *
        (Real.exp (x s * w s j) - Real.exp (x s * w s k)) := by
      rcases le_total (w s j) (w s k) with hjk | hjk
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hjk)
          (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjk hx0)))
      · exact mul_nonneg (sub_nonneg.mpr hjk)
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjk hx0)))
    have heq : 2 * (w s j - w s k) *
        (-((p : ℝ) ^ 2)⁻¹ * (x s * (softmaxProb p (x s) (w s) j - if j = 0 then 1 else 0)) -
         -((p : ℝ) ^ 2)⁻¹ * (x s * (softmaxProb p (x s) (w s) k - if k = 0 then 1 else 0))) =
        2 * (-((p : ℝ) ^ 2)⁻¹ * x s) *
          ((w s j - w s k) * (Real.exp (x s * w s j) - Real.exp (x s * w s k))) /
          ∑ c : ZMod p, Real.exp (x s * w s c) := by
      rw [ite_eq_right hj, ite_eq_right hk', sub_zero, sub_zero, softmaxProb_def, softmaxProb_def]
      field_simp [hZ.ne']; ring
    rw [heq]
    have hfac : 2 * (-((p : ℝ) ^ 2)⁻¹ * x s) ≤ 0 := by
      have h1 : 0 ≤ ((p : ℝ) ^ 2)⁻¹ * x s := by positivity
      linarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hfac hexp) hZ.le
  have h1ne0 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one] at hv; omega
  let U0 : Finset (ZMod p) := Finset.univ.erase 0
  have hU0_ne : U0.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ 1⟩⟩
  have hsp_ant : AntitoneOn (fun s ↦ wrongSpread p (w s)) (Ici 0) := by
    intro s₁ hs₁ s₂ hs₂ h12
    dsimp only
    rw [wrongSpread_def, dite_eq_left hU0_ne, wrongSpread_def, dite_eq_left hU0_ne]
    obtain ⟨j₂, hj₂, hsup⟩ := Finset.exists_mem_eq_sup' hU0_ne (w s₂)
    obtain ⟨k₂, hk₂, hinf⟩ := Finset.exists_mem_eq_inf' hU0_ne (w s₂)
    have hsq := hdiff_ant j₂ k₂ (Finset.ne_of_mem_erase hj₂) (Finset.ne_of_mem_erase hk₂)
      hs₁ hs₂ h12
    have habs : |w s₂ j₂ - w s₂ k₂| ≤ |w s₁ j₂ - w s₁ k₂| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    calc U0.sup' hU0_ne (w s₂) - U0.inf' hU0_ne (w s₂)
        = w s₂ j₂ - w s₂ k₂ := by rw [hsup, hinf]
      _ ≤ |w s₂ j₂ - w s₂ k₂| := le_abs_self _
      _ ≤ |w s₁ j₂ - w s₁ k₂| := habs
      _ ≤ wrongSpread p (w s₁) :=
          abs_sub_le_wrongSpread (w s₁) (Finset.ne_of_mem_erase hj₂) (Finset.ne_of_mem_erase hk₂)
      _ = U0.sup' hU0_ne (w s₁) - U0.inf' hU0_ne (w s₁) := by
          rw [wrongSpread_def, dite_eq_left hU0_ne]
  refine ⟨hsp_ant, fun s hs j hj ↦ ?_⟩
  have hbd := (abs_sub_wMinus_le_wrongSpread hp2 (w s) hj).trans (hsp_ant le_rfl hs hs)
  simpa only [w, add_zero] using hbd

/-- **Divergence and One-Example Memorization (`prop:app-divergence`)**: along the persistent
sliding trajectory, `preact p (θ t) 0 0 → ∞`, `‖wPart p (θ t)‖ → ∞`, `‖θ t‖ → ∞`, the central
example loss tends to `0`, every noncentral example loss is `log p`, and
`lossFun p (θ t) → ((p^2 - 1) / p^2) * log p`. -/
theorem prop_app_divergence (hp5 : 5 ≤ p) {γstar X T_cap : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) (hT : 0 ≤ T_cap)
    {θ : ℝ → ParamSpace p} (hθ_clarke : IsClarkeTrajectory p θ)
    (hx : ∀ t ≥ 0, X < preact p (θ t) 0 0)
    (hnonpos : ∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ t) a b ≤ 0)
    (hk : ∀ t ≥ 0, ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p (θ t)))
    (hfull : ∀ t ≥ T_cap, ∀ j : ZMod p, j ≠ 0 →
      preact p (θ t) 0 j = 0 ∧ preact p (θ t) j 0 = 0)
    (hderiv : ∀ s ≥ 0, HasDerivAt (fun r ↦ θ (T_cap + r))
      (stratumField p γstar (Finset.univ.erase 0) (Finset.univ.erase 0) (θ (T_cap + s))) s) :
    Tendsto (fun t : ℝ ↦ preact p (θ t) 0 0) atTop atTop ∧
    Tendsto (fun t : ℝ ↦ ‖wPart p (θ t)‖) atTop atTop ∧
    Tendsto (fun t : ℝ ↦ ‖θ t‖) atTop atTop ∧
    Tendsto (fun t : ℝ ↦ exampleLoss p 0 (act p (θ t) 0 0) (wPart p (θ t))) atTop (𝓝 0) ∧
    (∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) →
      exampleLoss p (a + b) (act p (θ t) a b) (wPart p (θ t)) = Real.log p) ∧
    Tendsto (fun t : ℝ ↦ lossFun p (θ t)) atTop
      (𝓝 (((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 * Real.log p)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have h1ne0 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one] at hv; omega
  have hX_pos : 0 < X := lt_of_le_of_lt (by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    exact div_nonneg (by linarith) (by positivity)) hX
  obtain ⟨hA_pos, _, _, hx_d, hdiff, _, _⟩ := fullFace_derivs hp5 hγ hX hT hx hk hfull hderiv
  have hdiff' : ∀ s ≥ 0, uPart p (θ (T_cap + s)) 0 - vPart p (θ (T_cap + s)) 0 =
      uPart p (θ T_cap) 0 - vPart p (θ T_cap) 0 := fun s hs ↦ by
    simpa only [add_zero] using hdiff s hs
  have huv_all := fullFace_huv_norm (by omega) hT hfull hdiff'
  let φ : ℝ → ParamSpace p := fun s ↦ θ (T_cap + s)
  let x : ℝ → ℝ := fun s ↦ preact p (φ s) 0 0
  let w : ℝ → VecSpace p := fun s ↦ wPart p (φ s)
  let A : ℝ → ℝ := fun s ↦ slideGap p (x s) (w s)
  let Δ : ℝ := uPart p (θ T_cap) 0 - vPart p (θ T_cap) 0
  let C_bal : ℝ := ‖uPart p (θ 0)‖ ^ 2 + ‖vPart p (θ 0)‖ ^ 2 - ‖wPart p (θ 0)‖ ^ 2
  have hw_bal : ∀ s ≥ 0,
      ‖w s‖ ^ 2 = ((p : ℝ) / 2) * x s ^ 2 + ((p : ℝ) / 2) * Δ ^ 2 - C_bal := fun s hs ↦ by
    have hbal := balance_invariant_of_isClarkeTrajectory hθ_clarke (by linarith : 0 ≤ T_cap + s)
    have huv := (huv_all s hs).1
    change ‖uPart p (φ s)‖ ^ 2 + ‖vPart p (φ s)‖ ^ 2 - ‖w s‖ ^ 2 = C_bal at hbal
    linarith
  have hx_mono : MonotoneOn x (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hx_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hx_d s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ by have hA := (hA_pos s (interior_subset hs)).le; positivity)
  have hx_tend_top : Tendsto x atTop atTop := by
    have hunb : ∀ M : ℝ, ∃ s ≥ 0, M < x s := fun M ↦ by
      by_contra! hle
      let M_x : ℝ := max M 1
      have hMx_pos : 0 < M_x := by positivity
      have hx_ub : ∀ s ≥ 0, x s ≤ M_x := fun s hs ↦ (hle s hs).trans (le_max_left _ _)
      let M_w : ℝ := Real.sqrt (max 0 (((p : ℝ) / 2) * M_x ^ 2 + ((p : ℝ) / 2) * Δ ^ 2 - C_bal))
      have hMw_nn : 0 ≤ M_w := Real.sqrt_nonneg _
      have hw_ub : ∀ s ≥ 0, ‖w s‖ ≤ M_w := fun s hs ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) hMw_nn, hw_bal s hs]
        have hx0 : 0 ≤ x s := (hX_pos.trans (hx (T_cap + s) (by linarith))).le
        have hxsq : x s ^ 2 ≤ M_x ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hx0, abs_of_pos hMx_pos]
          exact hx_ub s hs)
        have hle1 : ((p : ℝ) / 2) * x s ^ 2 + ((p : ℝ) / 2) * Δ ^ 2 - C_bal ≤
            ((p : ℝ) / 2) * M_x ^ 2 + ((p : ℝ) / 2) * Δ ^ 2 - C_bal := by gcongr
        exact hle1.trans ((le_max_right 0 _).trans_eq (Real.sq_sqrt (le_max_left 0 _)).symm)
      have hdiff_ub : ∀ s ≥ 0, w s 0 - w s 1 ≤ 2 * M_w := fun s hs ↦ by
        have h0 : |w s 0| ≤ M_w := by
          rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ 0).trans (hw_ub s hs)
        have h1 : |w s 1| ≤ M_w := by
          rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ 1).trans (hw_ub s hs)
        linarith [(abs_le.mp h0).2, (abs_le.mp h1).1]
      have hgap_lb : ∀ s ≥ 0, γstar * Real.exp (-M_x * (2 * M_w)) ≤ A s := fun s hs ↦ by
        have hxs : 0 < x s := hX_pos.trans (hx (T_cap + s) (by linarith))
        have hds : ∀ j : ZMod p, j ≠ 0 → (p : ℝ) * γstar ≤ w s 0 - w s j := fun j hj ↦
          w_zero_sub_ge_of_kinkSlope_ge (fun i hi ↦ (hk (T_cap + s) (by linarith) i hi).le) hj
        have hwc : ∀ c : ZMod p, w s c ≤ w s 0 := fun c ↦ by
          by_cases hc : c = 0
          · subst hc; exact le_rfl
          · linarith [hds c hc, mul_pos hp_pos hγ]
        have hZ : ∑ c : ZMod p, Real.exp (x s * w s c) ≤ (p : ℝ) * Real.exp (x s * w s 0) :=
          (Finset.sum_le_sum fun c _ ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hwc c) hxs.le)).trans_eq
            (by simp [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul])
        have hnum : Real.exp (x s * w s 0) * Real.exp (-M_x * (2 * M_w)) ≤
            Real.exp (x s * w s 1) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hx1 := mul_le_mul (hx_ub s hs) (hdiff_ub s hs)
            (by linarith [hds 1 h1ne0, mul_pos hp_pos hγ]) hMx_pos.le
          have hx2 : x s * (w s 0 - w s 1) ≤ M_x * (2 * M_w) := hx1
          linarith
        have hq1 : (p : ℝ)⁻¹ * Real.exp (-M_x * (2 * M_w)) ≤ softmaxProb p (x s) (w s) 1 := by
          rw [softmaxProb_def]
          calc (p : ℝ)⁻¹ * Real.exp (-M_x * (2 * M_w))
              = (Real.exp (x s * w s 0) * Real.exp (-M_x * (2 * M_w))) /
                  ((p : ℝ) * Real.exp (x s * w s 0)) := by
                field_simp [hp_ne, (Real.exp_pos (x s * w s 0)).ne']
            _ ≤ Real.exp (x s * w s 1) / ∑ c : ZMod p, Real.exp (x s * w s c) :=
                div_le_div₀ (by positivity) hnum (sum_exp_pos _ _) hZ
        have hterm : softmaxProb p (x s) (w s) 1 * (w s 0 - w s 1) ≤ A s := by
          dsimp only [A]
          rw [slideGap_eq_sum]
          exact Finset.single_le_sum
            (f := fun j ↦ softmaxProb p (x s) (w s) j * (w s 0 - w s j))
            (fun j hj ↦ mul_nonneg (softmaxProb_pos _ _ _).le
              (by linarith [hds j (Finset.ne_of_mem_erase hj), mul_pos hp_pos hγ]))
            (Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ 1⟩)
        calc γstar * Real.exp (-M_x * (2 * M_w))
            = ((p : ℝ)⁻¹ * Real.exp (-M_x * (2 * M_w))) * ((p : ℝ) * γstar) := by
              field_simp [hp_ne]
          _ ≤ softmaxProb p (x s) (w s) 1 * (w s 0 - w s 1) :=
              mul_le_mul hq1 (hds 1 h1ne0) (by positivity) (softmaxProb_pos _ _ _).le
          _ ≤ A s := hterm
      let c_x : ℝ := 2 * (γstar * Real.exp (-M_x * (2 * M_w))) / (p : ℝ) ^ 3
      have hcx_pos : 0 < c_x := by positivity
      have hmono_x : MonotoneOn (fun s ↦ x s - c_x * s) (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun s hs ↦ ((hx_d s hs).sub
            ((hasDerivAt_id s).const_mul c_x)).continuousAt.continuousWithinAt)
          (fun s hs ↦ ((hx_d s (interior_subset hs)).sub
            (((hasDerivAt_id s).const_mul c_x).congr_deriv (mul_one c_x))).hasDerivWithinAt)
          fun s hs ↦ by
            have hg := hgap_lb s (interior_subset hs)
            have hle : c_x ≤ 2 * A s / (p : ℝ) ^ 3 := by dsimp only [c_x]; gcongr
            linarith
      let s_bad : ℝ := max 0 ((M_x - x 0 + 1) / c_x)
      have hs0 : 0 ≤ s_bad := le_max_left _ _
      have hm := hmono_x le_rfl hs0 hs0
      dsimp only at hm
      rw [mul_zero, sub_zero] at hm
      have hgt : M_x + 1 ≤ x 0 + c_x * s_bad := by
        have h1 : (M_x - x 0 + 1) / c_x ≤ s_bad := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 hcx_pos.le
        rw [mul_div_cancel₀ _ hcx_pos.ne'] at h2
        linarith
      linarith [hx_ub s_bad hs0]
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨s₀, hs₀, hgt⟩ := hunb M
    exact ⟨s₀, fun s hs ↦ hgt.le.trans (hx_mono hs₀ (hs₀.trans hs) hs)⟩
  have hpre_tend : Tendsto (fun t : ℝ ↦ preact p (θ t) 0 0) atTop atTop :=
    tendsto_atTop_add_const_inv T_cap hx_tend_top
  have hw_sq_tend : Tendsto (fun s : ℝ ↦ ‖w s‖ ^ 2) atTop atTop := by
    have hpoly : Tendsto (fun s : ℝ ↦ ((p : ℝ) / 2) * x s ^ 2 + (((p : ℝ) / 2) * Δ ^ 2 - C_bal))
        atTop atTop :=
      (((tendsto_pow_atTop two_ne_zero).comp hx_tend_top).const_mul_atTop (by positivity)).atTop_add
        tendsto_const_nhds
    refine hpoly.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    dsimp only
    rw [hw_bal s hs]; ring
  have hw_phi_tend : Tendsto (fun s : ℝ ↦ ‖w s‖) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hw_sq_tend).congr fun s ↦ Real.sqrt_sq (norm_nonneg _)
  have hw_tend : Tendsto (fun t : ℝ ↦ ‖wPart p (θ t)‖) atTop atTop :=
    tendsto_atTop_add_const_inv T_cap hw_phi_tend
  have hnorm_tend : Tendsto (fun t : ℝ ↦ ‖θ t‖) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ norm_wPart_le (θ t)) hw_tend
  have hloss0_tend : Tendsto (fun t : ℝ ↦ exampleLoss p 0 (act p (θ t) 0 0) (wPart p (θ t)))
      atTop (𝓝 0) := by
    let U0 : Finset (ZMod p) := Finset.univ.erase 0
    let S : ℝ → ℝ := fun t ↦
      ∑ j ∈ U0, Real.exp (-(preact p (θ t) 0 0 * (wPart p (θ t) 0 - wPart p (θ t) j)))
    have hloss_eq : ∀ t ≥ 0, exampleLoss p 0 (act p (θ t) 0 0) (wPart p (θ t)) =
        Real.log (1 + S t) := fun t ht ↦ by
      have hxt : 0 < preact p (θ t) 0 0 := hX_pos.trans (hx t ht)
      rw [act_def, Real.relu_of_nonneg hxt.le, exampleLoss_def]
      have hsum : ∑ c : ZMod p, Real.exp (preact p (θ t) 0 0 * wPart p (θ t) c) =
          Real.exp (preact p (θ t) 0 0 * wPart p (θ t) 0) * (1 + S t) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), mul_add, mul_one]
        congr 1
        dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Real.exp_add]; congr 1; ring
      have hS_pos : 0 < 1 + S t :=
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      rw [hsum, Real.log_mul (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp]; ring
    have hS_ub : Tendsto (fun t : ℝ ↦ ((p : ℝ) - 1) *
        Real.exp (-(preact p (θ t) 0 0 * ((p : ℝ) * γstar)))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦
          Real.exp (-(preact p (θ t) 0 0 * ((p : ℝ) * γstar)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (hpre_tend.atTop_mul_const (mul_pos hp_pos hγ)))
      simpa only [mul_zero] using hexp.const_mul ((p : ℝ) - 1)
    have hS_tend : Tendsto S atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS_ub
        (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      have hxt : 0 < preact p (θ t) 0 0 := hX_pos.trans (hx t ht)
      have hds : ∀ j ∈ U0, (p : ℝ) * γstar ≤ wPart p (θ t) 0 - wPart p (θ t) j := fun j hj ↦
        w_zero_sub_ge_of_kinkSlope_ge (fun i hi ↦ (hk t ht i hi).le) (Finset.ne_of_mem_erase hj)
      have hcard : (U0.card : ℝ) = (p : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
          Nat.cast_sub (NeZero.pos p), Nat.cast_one]
      calc S t ≤ ∑ _ ∈ U0, Real.exp (-(preact p (θ t) 0 0 * ((p : ℝ) * γstar))) :=
            Finset.sum_le_sum fun j hj ↦ Real.exp_le_exp.mpr
              (neg_le_neg (mul_le_mul_of_nonneg_left (hds j hj) hxt.le))
        _ = ((p : ℝ) - 1) * Real.exp (-(preact p (θ t) 0 0 * ((p : ℝ) * γstar))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 + S t)) atTop (𝓝 0) := by
      have h1S : Tendsto (fun t : ℝ ↦ 1 + S t) atTop (𝓝 1) := by
        simpa only [add_zero] using tendsto_const_nhds.add hS_tend
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp h1S
    exact hlog.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hloss_eq t ht).symm)
  have hother : ∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) →
      exampleLoss p (a + b) (act p (θ t) a b) (wPart p (θ t)) = Real.log p := fun t ht a b hab ↦ by
    rw [act_def, Real.relu_of_nonpos (hnonpos t ht a b hab), exampleLoss_zero]
  have hloss_lim : Tendsto (fun t : ℝ ↦ lossFun p (θ t)) atTop
      (𝓝 (((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 * Real.log p)) := by
    let U0 : Finset (ZMod p) := Finset.univ.erase 0
    have hcard : (U0.card : ℝ) = (p : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
        Nat.cast_sub (NeZero.pos p), Nat.cast_one]
    have hsum_eq : ∀ t ≥ 0, lossFun p (θ t) =
        ((p : ℝ) ^ 2)⁻¹ * (exampleLoss p 0 (act p (θ t) 0 0) (wPart p (θ t)) +
          ((p : ℝ) ^ 2 - 1) * Real.log p) := fun t ht ↦ by
      rw [lossFun_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
      have h0 : ∑ b : ZMod p, exampleLoss p (0 + b) (act p (θ t) 0 b) (wPart p (θ t)) =
          exampleLoss p 0 (act p (θ t) 0 0) (wPart p (θ t)) + ((p : ℝ) - 1) * Real.log p := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), add_zero]
        congr 1
        have hcon : ∑ b ∈ U0, exampleLoss p (0 + b) (act p (θ t) 0 b) (wPart p (θ t)) =
            ∑ _ ∈ U0, Real.log p :=
          Finset.sum_congr rfl fun b hb ↦ hother t ht 0 b (by
            intro h; exact (Finset.ne_of_mem_erase hb) (congrArg Prod.snd h))
        rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard]
      have hrest : ∑ a ∈ U0, ∑ b : ZMod p,
          exampleLoss p (a + b) (act p (θ t) a b) (wPart p (θ t)) =
          ((p : ℝ) - 1) * ((p : ℝ) * Real.log p) := by
        have hcon : ∑ a ∈ U0, ∑ b : ZMod p,
            exampleLoss p (a + b) (act p (θ t) a b) (wPart p (θ t)) =
            ∑ _ ∈ U0, ((p : ℝ) * Real.log p) :=
          Finset.sum_congr rfl fun a ha ↦ by
            have hinner : ∑ b : ZMod p, exampleLoss p (a + b) (act p (θ t) a b) (wPart p (θ t)) =
                ∑ _ : ZMod p, Real.log p :=
              Finset.sum_congr rfl fun b _ ↦ hother t ht a b (by
                intro h; exact (Finset.ne_of_mem_erase ha) (congrArg Prod.fst h))
            rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard]
      rw [h0, hrest]
      congr 1; ring
    have hlim : Tendsto (fun t : ℝ ↦ ((p : ℝ) ^ 2)⁻¹ *
        (exampleLoss p 0 (act p (θ t) 0 0) (wPart p (θ t)) + ((p : ℝ) ^ 2 - 1) * Real.log p))
        atTop (𝓝 (((p : ℝ) ^ 2)⁻¹ * (0 + ((p : ℝ) ^ 2 - 1) * Real.log p))) :=
      tendsto_const_nhds.mul (hloss0_tend.add tendsto_const_nhds)
    have hval : ((p : ℝ) ^ 2)⁻¹ * (0 + ((p : ℝ) ^ 2 - 1) * Real.log p) =
        ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 * Real.log p := by ring
    rw [hval] at hlim
    exact hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hsum_eq t ht).symm)
  exact ⟨hpre_tend, hw_tend, hnorm_tend, hloss0_tend, hother, hloss_lim⟩

private lemma fullFace_projective_limit (hp5 : 5 ≤ p) {γstar X T_cap : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) (hT : 0 ≤ T_cap)
    {θ : ℝ → ParamSpace p} (hθ_clarke : IsClarkeTrajectory p θ)
    (hx : ∀ t ≥ 0, X < preact p (θ t) 0 0)
    (hnonpos : ∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ t) a b ≤ 0)
    (hk : ∀ t ≥ 0, ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p (θ t)))
    (hfull : ∀ t ≥ T_cap, ∀ j : ZMod p, j ≠ 0 →
      preact p (θ t) 0 j = 0 ∧ preact p (θ t) j 0 = 0)
    (hderiv : ∀ s ≥ 0, HasDerivAt (fun r ↦ θ (T_cap + r))
      (stratumField p γstar (Finset.univ.erase 0) (Finset.univ.erase 0) (θ (T_cap + s))) s) :
    Tendsto (fun t : ℝ ↦ (preact p (θ t) 0 0)⁻¹ • θ t) atTop (𝓝 (slideLimitRay p)) ∧
    Tendsto (fun t : ℝ ↦ ‖θ t‖⁻¹ • θ t) atTop
      (𝓝 (‖slideLimitRay p‖⁻¹ • slideLimitRay p)) ∧
    (∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
      Tendsto (fun t : ℝ ↦ fourierEnergyFrac p ζ (θ t)) atTop (𝓝 (2 / ((p : ℝ) - 1)))) ∧
    ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧
      ∀ δ > 0, IsFreqPure p δ ζ (‖slideLimitRay p‖⁻¹ • slideLimitRay p) := by
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hX_pos : 0 < X := lt_of_le_of_lt (div_nonneg hp1_pos.le (by positivity)) hX
  obtain ⟨_, _, _, _, hdiff, hw_d, _⟩ := fullFace_derivs hp5 hγ hX hT hx hk hfull hderiv
  have hdiff' : ∀ s ≥ 0, uPart p (θ (T_cap + s)) 0 - vPart p (θ (T_cap + s)) 0 =
      uPart p (θ T_cap) 0 - vPart p (θ T_cap) 0 := fun s hs ↦ by
    simpa only [add_zero] using hdiff s hs
  have huv_all := fullFace_huv_norm hp2 hT hfull hdiff'
  obtain ⟨_, hspread⟩ := lem_app_spread hp5 hγ hX hT hx hk hfull hderiv
  obtain ⟨hpre_tend, _, _, _, _, _⟩ :=
    prop_app_divergence hp5 hγ hX hT hθ_clarke hx hnonpos hk hfull hderiv
  let φ : ℝ → ParamSpace p := fun s ↦ θ (T_cap + s)
  let x : ℝ → ℝ := fun s ↦ preact p (φ s) 0 0
  let w : ℝ → VecSpace p := fun s ↦ wPart p (φ s)
  let d : ℝ → ℝ := fun s ↦ w s 0 - wMinus p (w s)
  let e : ℝ → VecSpace p := fun s ↦
    WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then 0 else w s j - wMinus p (w s)
  let Δ : ℝ := uPart p (θ T_cap) 0 - vPart p (θ T_cap) 0
  let C_bal : ℝ := ‖uPart p (θ 0)‖ ^ 2 + ‖vPart p (θ 0)‖ ^ 2 - ‖wPart p (θ 0)‖ ^ 2
  let μ₀ : ℝ := meanWeight p (w 0)
  let D₀ : ℝ := wrongSpread p (w 0)
  have hx_tend_phi : Tendsto x atTop atTop :=
    hpre_tend.comp (Filter.tendsto_atTop_add_const_left atTop T_cap Filter.tendsto_id)
  have hmean_d : ∀ s ≥ 0, HasDerivAt (fun r ↦ meanWeight p (w r)) 0 s := fun s hs ↦ by
    have hsum : HasDerivAt (fun r ↦ ∑ c : ZMod p, w r c)
        (∑ c : ZMod p, -((p : ℝ) ^ 2)⁻¹ * (x s *
          (softmaxProb p (x s) (w s) c - if c = 0 then 1 else 0))) s := by
      simpa only [Finset.sum_apply] using HasDerivAt.fun_sum fun c _ ↦ hw_d s hs c
    have h0 : (∑ c : ZMod p, -((p : ℝ) ^ 2)⁻¹ * (x s *
        (softmaxProb p (x s) (w s) c - if c = 0 then 1 else 0))) = 0 := by
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_softmaxProb]; simp
    simpa only [meanWeight_def] using (hsum.const_mul (p : ℝ)⁻¹).congr_deriv (by rw [h0, mul_zero])
  have hmean_eq : ∀ s ≥ 0, meanWeight p (w s) = μ₀ := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | _
    · rfl
    · have hc : ContinuousOn (fun r ↦ meanWeight p (w r)) (Icc 0 s) := fun r hr ↦
        (hmean_d r hr.1).continuousAt.continuousWithinAt
      have h1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hc
        (fun r hr ↦ (hmean_d r (interior_subset hr).1).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
      have h2 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s) hc
        (fun r hr ↦ (hmean_d r (interior_subset hr).1).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
      exact le_antisymm (h2 ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs) (h1 ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs)
  have he_bd : ∀ s ≥ 0, ‖e s‖ ^ 2 ≤ (p : ℝ) * D₀ ^ 2 := fun s hs ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : ZMod p, ‖e s j‖ ^ 2 ≤ D₀ ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      dsimp only [e]; rw [PiLp.toLp_apply]
      by_cases hj : j = 0
      · rw [ite_eq_left hj, zero_pow two_ne_zero]; exact sq_nonneg D₀
      · rw [ite_eq_right hj]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (wrongSpread_nonneg _)]
          simpa only [w, φ, add_zero] using hspread s hs j hj)
    exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
      (by simp [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul])
  have hd_pos : ∀ s ≥ 0, (p : ℝ) * γstar ≤ d s := fun s hs ↦ by
    let U0 : Finset (ZMod p) := Finset.univ.erase 0
    have hcardR : (U0.card : ℝ) = (p : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
        Nat.cast_sub (NeZero.pos p), Nat.cast_one]
    have hsub : ∀ j ∈ U0, (p : ℝ) * γstar ≤ w s 0 - w s j := fun j hj ↦
      w_zero_sub_ge_of_kinkSlope_ge (fun i hi ↦ (hk (T_cap + s) (by linarith) i hi).le)
        (Finset.ne_of_mem_erase hj)
    have hsum : ((p : ℝ) - 1) * ((p : ℝ) * γstar) ≤ ∑ j ∈ U0, (w s 0 - w s j) :=
      (Finset.sum_const _).symm.trans_le (Finset.sum_le_sum hsub)
        |> fun h ↦ by simpa [nsmul_eq_mul, hcardR] using h
    have heq : d s = ((p : ℝ) - 1)⁻¹ * ∑ j ∈ U0, (w s 0 - w s j) := by
      dsimp only [d, wMinus]
      change w s 0 - ((p : ℝ) - 1)⁻¹ * ∑ j ∈ U0, w s j = _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardR]
      field_simp [hp1_pos.ne']
    rw [heq]
    calc (p : ℝ) * γstar = ((p : ℝ) - 1)⁻¹ * (((p : ℝ) - 1) * ((p : ℝ) * γstar)) := by
          field_simp [hp1_pos.ne']
      _ ≤ ((p : ℝ) - 1)⁻¹ * ∑ j ∈ U0, (w s 0 - w s j) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp1_pos.le)
  let M_bal : ℝ := |C_bal + (p : ℝ) * μ₀ ^ 2 - ((p : ℝ) / 2) * Δ ^ 2| + (p : ℝ) * D₀ ^ 2
  have hbal_asym : ∀ s ≥ 0,
      |((p : ℝ) / 2) * x s ^ 2 - (((p : ℝ) - 1) / p) * d s ^ 2| ≤ M_bal := fun s hs ↦ by
    obtain ⟨hdec, horth⟩ := centerVec_eq_add_spreadVec hp2 (w s)
    have hc_sq : ‖centerVec p (w s)‖ ^ 2 = (((p : ℝ) - 1) / p) * d s ^ 2 + ‖e s‖ ^ 2 := by
      have horth' : ⟪d s • qVec p, e s⟫_ℝ = 0 := by
        rw [real_inner_smul_left, horth, mul_zero]
      rw [hdec, ← real_inner_self_eq_norm_sq, real_inner_add_add_self, horth', mul_zero, add_zero,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, norm_sq_qVec]
      ring
    have hw_sq : ‖w s‖ ^ 2 = (((p : ℝ) - 1) / p) * d s ^ 2 + ‖e s‖ ^ 2 + (p : ℝ) * μ₀ ^ 2 := by
      rw [norm_sq_eq_norm_sq_centerVec_add, hc_sq, hmean_eq s hs]
    have hbal := balance_invariant_of_isClarkeTrajectory hθ_clarke (by linarith : 0 ≤ T_cap + s)
    change ‖uPart p (φ s)‖ ^ 2 + ‖vPart p (φ s)‖ ^ 2 - ‖w s‖ ^ 2 = C_bal at hbal
    rw [(huv_all s hs).1, hw_sq] at hbal
    have heq : ((p : ℝ) / 2) * x s ^ 2 - (((p : ℝ) - 1) / p) * d s ^ 2 =
        (C_bal + (p : ℝ) * μ₀ ^ 2 - ((p : ℝ) / 2) * Δ ^ 2) + ‖e s‖ ^ 2 := by linarith
    rw [heq]
    calc |(C_bal + (p : ℝ) * μ₀ ^ 2 - ((p : ℝ) / 2) * Δ ^ 2) + ‖e s‖ ^ 2|
        ≤ |C_bal + (p : ℝ) * μ₀ ^ 2 - ((p : ℝ) / 2) * Δ ^ 2| + |‖e s‖ ^ 2| := abs_add_le _ _
      _ ≤ M_bal := by rw [abs_of_nonneg (sq_nonneg ‖e s‖)]; linarith [he_bd s hs]
  have hd_div_x : Tendsto (fun s : ℝ ↦ d s / x s) atTop (𝓝 (slideKappa p)) := by
    let c₀ : ℝ := ((p : ℝ) - 1) / p
    have hc₀_pos : 0 < c₀ := div_pos hp1_pos hp_pos
    have hκ_pos : 0 < slideKappa p := by dsimp only [slideKappa]; positivity
    have hκ_sq : slideKappa p ^ 2 = ((p : ℝ) / 2) / c₀ := by
      dsimp only [slideKappa, c₀]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hp_ne, hp1_pos.ne']
    have hratio : Tendsto (fun s : ℝ ↦ M_bal / (c₀ * x s ^ 2)) atTop (𝓝 0) := by
      have hden : Tendsto (fun s : ℝ ↦ c₀ * x s ^ 2) atTop atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp hx_tend_phi).const_mul_atTop hc₀_pos
      exact tendsto_const_nhds.div_atTop hden
    have hsq_tend : Tendsto (fun s : ℝ ↦ (d s / x s) ^ 2) atTop (𝓝 (slideKappa p ^ 2)) := by
      rw [Metric.tendsto_atTop] at hratio ⊢
      intro ε hε
      obtain ⟨S, hS⟩ := hratio ε hε
      refine ⟨max S 0, fun s hs ↦ ?_⟩
      have hs0 : 0 ≤ s := le_trans (le_max_right _ _) hs
      have hxs : 0 < x s := hX_pos.trans (hx (T_cap + s) (by linarith))
      have hden_pos : 0 < c₀ * x s ^ 2 := by positivity
      have heq : (d s / x s) ^ 2 - slideKappa p ^ 2 =
          -(((p : ℝ) / 2) * x s ^ 2 - c₀ * d s ^ 2) / (c₀ * x s ^ 2) := by
        rw [hκ_sq]; field_simp [hxs.ne', hc₀_pos.ne']; ring
      rw [Real.dist_eq, heq, abs_div, abs_neg, abs_of_pos hden_pos]
      have hM := hS s (le_trans (le_max_left _ _) hs)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by dsimp only [M_bal]; positivity)
        hden_pos.le)] at hM
      exact (div_le_div_of_nonneg_right (hbal_asym s hs0) hden_pos.le).trans_lt hM
    rw [Metric.tendsto_atTop] at hsq_tend ⊢
    intro ε hε
    obtain ⟨S, hS⟩ := hsq_tend (ε * slideKappa p) (mul_pos hε hκ_pos)
    refine ⟨max S 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := le_trans (le_max_right _ _) hs
    have hxs : 0 < x s := hX_pos.trans (hx (T_cap + s) (by linarith))
    have hdxs : 0 ≤ d s / x s := div_nonneg (le_trans (mul_pos hp_pos hγ).le (hd_pos s hs0)) hxs.le
    have hbd := hS s (le_trans (le_max_left _ _) hs)
    rw [Real.dist_eq] at hbd ⊢
    have hfac : |d s / x s - slideKappa p| * slideKappa p ≤
        |(d s / x s) ^ 2 - slideKappa p ^ 2| := by
      rw [show (d s / x s) ^ 2 - slideKappa p ^ 2 =
        (d s / x s - slideKappa p) * (d s / x s + slideKappa p) by ring, abs_mul,
        abs_of_nonneg (add_nonneg hdxs hκ_pos.le)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hdxs) (abs_nonneg _)
    exact lt_of_mul_lt_mul_right (hfac.trans_lt hbd) hκ_pos.le
  have hinv_x : Tendsto (fun s : ℝ ↦ (x s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hx_tend_phi
  have hu_lim : Tendsto (fun s : ℝ ↦ (x s)⁻¹ • uPart p (φ s)) atTop
      (𝓝 (slideHalfSignVec p)) := by
    have h0 : Tendsto (fun s : ℝ ↦ slideHalfSignVec p + (x s)⁻¹ • ((Δ / 2) • onesVec p))
        atTop (𝓝 (slideHalfSignVec p)) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := slideHalfSignVec p)).add
          (hinv_x.smul (tendsto_const_nhds (x := (Δ / 2) • onesVec p)))
    refine h0.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    have hxs : x s ≠ 0 := (hX_pos.trans (hx (T_cap + s) (by linarith))).ne'
    dsimp only
    rw [(huv_all s hs).2.1, smul_add, smul_smul, smul_smul,
      show (x s)⁻¹ * preact p (φ s) 0 0 = 1 from inv_mul_cancel₀ hxs, one_smul]
  have hv_lim : Tendsto (fun s : ℝ ↦ (x s)⁻¹ • vPart p (φ s)) atTop
      (𝓝 (slideHalfSignVec p)) := by
    have h0 : Tendsto (fun s : ℝ ↦ slideHalfSignVec p - (x s)⁻¹ • ((Δ / 2) • onesVec p))
        atTop (𝓝 (slideHalfSignVec p)) := by
      simpa only [zero_smul, sub_zero] using
        (tendsto_const_nhds (x := slideHalfSignVec p)).sub
          (hinv_x.smul (tendsto_const_nhds (x := (Δ / 2) • onesVec p)))
    refine h0.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    have hxs : x s ≠ 0 := (hX_pos.trans (hx (T_cap + s) (by linarith))).ne'
    dsimp only
    rw [(huv_all s hs).2.2, smul_sub, smul_smul, smul_smul,
      show (x s)⁻¹ * preact p (φ s) 0 0 = 1 from inv_mul_cancel₀ hxs, one_smul]
  have hw_lim : Tendsto (fun s : ℝ ↦ (x s)⁻¹ • w s) atTop (𝓝 (slideKappa p • qVec p)) := by
    let C_r : ℝ := Real.sqrt ((p : ℝ) * D₀ ^ 2) + |μ₀| * Real.sqrt p
    have herr : Tendsto (fun s : ℝ ↦ (x s)⁻¹ • (e s + μ₀ • onesVec p)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hC_lim : Tendsto (fun s : ℝ ↦ |(x s)⁻¹| * C_r) atTop (𝓝 0) := by
        simpa only [abs_zero, zero_mul] using hinv_x.abs.mul_const C_r
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have he_norm : ‖e s‖ ≤ Real.sqrt ((p : ℝ) * D₀ ^ 2) :=
        Real.le_sqrt_of_sq_le (he_bd s hs)
      have h1_norm : ‖μ₀ • onesVec p‖ = |μ₀| * Real.sqrt p := by
        rw [norm_smul, Real.norm_eq_abs,
          show ‖onesVec p‖ = Real.sqrt p by
            rw [← Real.sqrt_sq (norm_nonneg (onesVec p)), norm_sq_onesVec]]
      exact (norm_add_le _ _).trans (by linarith [h1_norm])
    have htot : Tendsto (fun s : ℝ ↦ (d s / x s) • qVec p + (x s)⁻¹ • (e s + μ₀ • onesVec p))
        atTop (𝓝 (slideKappa p • qVec p)) := by
      simpa only [add_zero] using (hd_div_x.smul tendsto_const_nhds).add herr
    refine htot.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
    have hw_rep : w s = d s • qVec p + (e s + μ₀ • onesVec p) := by
      have hcv := (centerVec_eq_add_spreadVec hp2 (w s)).1
      have hback : w s = centerVec p (w s) + meanWeight p (w s) • onesVec p := by
        rw [centerVec_def, sub_add_cancel]
      rw [hback, hcv, hmean_eq s hs]
      change d s • qVec p + e s + μ₀ • onesVec p = _
      abel
    dsimp only
    conv_rhs => rw [hw_rep, smul_add, smul_smul, mul_comm (x s)⁻¹ (d s), ← div_eq_mul_inv]
  have hray_phi : Tendsto (fun s : ℝ ↦ (x s)⁻¹ • φ s) atTop (𝓝 (slideLimitRay p)) := by
    have hmk : Tendsto (fun s : ℝ ↦ mkParam p ((x s)⁻¹ • uPart p (φ s))
        ((x s)⁻¹ • vPart p (φ s)) ((x s)⁻¹ • wPart p (φ s))) atTop (𝓝 (slideLimitRay p)) := by
      rw [slideLimitRay_def]
      have hprod : Tendsto (fun s : ℝ ↦
          ((x s)⁻¹ • uPart p (φ s), ((x s)⁻¹ • vPart p (φ s), (x s)⁻¹ • wPart p (φ s))))
          atTop (𝓝 (slideHalfSignVec p, (slideHalfSignVec p, slideKappa p • qVec p))) := by
        rw [nhds_prod_eq, nhds_prod_eq]
        exact hu_lim.prodMk (hv_lim.prodMk hw_lim)
      exact continuous_mkParam.continuousAt.tendsto.comp hprod
    refine hmk.congr fun s ↦ ?_
    rw [← map_smul, ← map_smul, ← map_smul, mkParam_uPart_vPart_wPart]
  have hray_t : Tendsto (fun t : ℝ ↦ (preact p (θ t) 0 0)⁻¹ • θ t) atTop
      (𝓝 (slideLimitRay p)) :=
    tendsto_atTop_add_const_inv T_cap hray_phi
  obtain ⟨hray_ne0, hray_cn, hray_frac⟩ := slideLimitRay_props hp5
  have hunit_t : Tendsto (fun t : ℝ ↦ ‖θ t‖⁻¹ • θ t) atTop
      (𝓝 (‖slideLimitRay p‖⁻¹ • slideLimitRay p)) :=
    tendsto_norm_inv_smul_of_tendsto_pos_scale
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hX_pos.trans (hx t ht)) hray_t hray_ne0
  have hhat_cn : 0 < centeredNormSq p (‖slideLimitRay p‖⁻¹ • slideLimitRay p) := by
    rw [centeredNormSq_smul]
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hray_ne0))) hray_cn
  have hfrac_t : ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
      Tendsto (fun t : ℝ ↦ fourierEnergyFrac p ζ (θ t)) atTop (𝓝 (2 / ((p : ℝ) - 1))) := by
    intro ζ h1 h2
    have h0 := tendsto_fourierEnergyFrac_of_tendsto_unit hunit_t hhat_cn ζ
    rwa [fourierEnergyFrac_smul (inv_ne_zero (norm_ne_zero_iff.mpr hray_ne0)),
      hray_frac ζ h1 h2] at h0
  have hnotpure : ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧
      ∀ δ > 0, IsFreqPure p δ ζ (‖slideLimitRay p‖⁻¹ • slideLimitRay p) :=
    not_exists_isFreqPure_of_fourierEnergyFrac_lt fun ζ h1 h2 ↦ by
      rw [fourierEnergyFrac_smul (inv_ne_zero (norm_ne_zero_iff.mpr hray_ne0)),
        hray_frac ζ h1 h2]
      exact two_div_sub_one_lt_one hp5
  exact ⟨hray_t, hunit_t, hfrac_t, hnotpure⟩

end SpreadDivergenceAndProjective

section UniquenessAndMainTheorem

variable {p : ℕ} [NeZero p]

/-- **Pathwise Uniqueness (`prop:app-uniqueness`)**: for any initial condition
`θ₀ ∈ slideRegion p γstar X`, every Clarke trajectory starting at `θ₀` agrees everywhere on
`[0, ∞)` with the constructed piecewise-smooth sliding trajectory. -/
theorem prop_app_uniqueness (hp5 : 5 ≤ p) {γstar X : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) {θ₀ : ParamSpace p}
    (hθ₀ : θ₀ ∈ slideRegion p γstar X) :
    ∃ θ : ℝ → ParamSpace p, θ 0 = θ₀ ∧ IsClarkeTrajectory p θ ∧
      ∀ θ' : ℝ → ParamSpace p, IsClarkeTrajectory p θ' → θ' 0 = θ₀ → ∀ t ≥ 0, θ' t = θ t := by
  have hX_pos : 0 < X := lt_of_le_of_lt (by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    exact div_nonneg (by linarith) (by positivity)) hX
  obtain ⟨θ, _, _, hθ0, hθ_cl, hx, _, hoff, hk, _, _, _, _⟩ :=
    exists_persistentSlideTrajectory hp5 hγ hX hθ₀
  refine ⟨θ, hθ0, hθ_cl, fun θ' hθ' hθ'0 t ht ↦ ?_⟩
  have hkpos : ∀ s ∈ Icc 0 t, ∀ a b : ZMod p,
      preact p (θ s) a b = 0 → 0 < kinkSlope p (a + b) (wPart p (θ s)) := by
    intro s hs a b hz
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; linarith [hX_pos.trans (hx s hs.1)]
      · rw [zero_add]; exact lt_trans hγ (hk s hs.1 b hb)
    · by_cases hb : b = 0
      · subst hb; rw [add_zero]; exact lt_trans hγ (hk s hs.1 a ha)
      · exact absurd hz (hoff s hs.1 a b ha hb).ne
  exact (eqOn_of_kinkPos_isClarkeTrajectory ht hθ_cl hθ' (hθ0.trans hθ'0.symm) hkpos t
    ⟨ht, le_rfl⟩).symm

end UniquenessAndMainTheorem

/-- **Persistent, Selection-Independent Clarke Counterexample Theorem (`thm:app-persistent`)**:
for every prime `p ≥ 5`, there exists a nonempty open set `U_slide ⊆ initActiveSet p` of positive
conditional Gaussian probability given initial activity such that from every `θ₀ ∈ U_slide`:
- there is a unique complete Clarke trajectory `θ` with `θ 0 = θ₀`;
- `preact p (θ t) 0 0 > 0`, all noncentral gates are `≤ 0`, all off-cross gates are `< 0`, and
  from a finite capture time `T_cap ≥ 0` onward all cross gates lie on the ReLU kink `0`;
- `u(0, t) + v(0, t) → +∞`, `‖w(t)‖ → +∞`, `‖θ(t)‖ → +∞`, and
  `lossFun p (θ t) → ((p^2 - 1) / p^2) * log p`;
- `θ(t) / ‖θ(t)‖` converges to a direction `θhat` not pure in any nonzero frequency class;
- `fourierEnergyFrac p ζ (θ t) → 2 / (p - 1)` for every `1 ≤ ζ ≤ (p - 1) / 2`. -/
theorem thm_app_persistent (p : ℕ) [NeZero p] (_hp_prime : p.Prime) (hp5 : 5 ≤ p) :
    ∃ U : Set (ParamSpace p),
      IsOpen U ∧ U.Nonempty ∧ U ⊆ initActiveSet p ∧
      0 < (stdGaussianParam p)[U | initActiveSet p] ∧
      ∀ θ₀ ∈ U,
        ∃ θ : ℝ → ParamSpace p, θ 0 = θ₀ ∧ IsClarkeTrajectory p θ ∧
          (∀ θ' : ℝ → ParamSpace p, IsClarkeTrajectory p θ' → θ' 0 = θ₀ →
            ∀ t ≥ 0, θ' t = θ t) ∧
          (∃ T_cap : ℝ, 0 ≤ T_cap ∧
            (∀ t ≥ 0, 0 < preact p (θ t) 0 0) ∧
            (∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ t) a b ≤ 0) ∧
            (∀ t ≥ 0, ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → preact p (θ t) i j < 0) ∧
            (∀ t ≥ T_cap, ∀ j : ZMod p, j ≠ 0 →
              preact p (θ t) 0 j = 0 ∧ preact p (θ t) j 0 = 0)) ∧
          Tendsto (fun t : ℝ ↦ preact p (θ t) 0 0) atTop atTop ∧
          Tendsto (fun t : ℝ ↦ ‖θ t‖) atTop atTop ∧
          Tendsto (fun t : ℝ ↦ lossFun p (θ t)) atTop
            (𝓝 (((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 * Real.log p)) ∧
          (∃ θhat : ParamSpace p,
            Tendsto (fun t : ℝ ↦ ‖θ t‖⁻¹ • θ t) atTop (𝓝 θhat) ∧
            ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat) ∧
          (∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
            Tendsto (fun t : ℝ ↦ fourierEnergyFrac p ζ (θ t)) atTop (𝓝 (2 / ((p : ℝ) - 1)))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hX : ((p : ℝ) - 1) / (Real.exp 1 * (1 : ℝ)) < (p : ℝ) := by
    have hexp_gt : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    rw [mul_one, div_lt_iff₀ (Real.exp_pos 1)]
    exact (sub_one_lt (p : ℝ)).trans (lt_mul_of_one_lt_right hp_pos hexp_gt)
  let U : Set (ParamSpace p) := slideRegion p 1 p
  have hU_open : IsOpen U := isOpen_slideRegion 1 p
  have hU_ne : U.Nonempty :=
    ⟨slideBasePoint p 1 p, slideBasePoint_mem_slideRegion zero_lt_one hp_pos⟩
  have hU_sub : U ⊆ initActiveSet p := slideRegion_subset_initActiveSet hp_pos
  refine ⟨U, hU_open, hU_ne, hU_sub,
    cond_stdGaussianParam_pos_of_open_subset hU_open hU_ne hU_sub, fun θ₀ hθ₀ ↦ ?_⟩
  obtain ⟨θ, T_cap, hT_cap, hθ0, hθ_cl, hx, hnonpos, hoff, hk, hfull, hderiv, _, _⟩ :=
    exists_persistentSlideTrajectory hp5 zero_lt_one hX hθ₀
  have huniq : ∀ θ' : ℝ → ParamSpace p, IsClarkeTrajectory p θ' → θ' 0 = θ₀ →
      ∀ t ≥ 0, θ' t = θ t := fun θ' hθ' hθ'0 t ht ↦ by
    have hkpos : ∀ s ∈ Icc 0 t, ∀ a b : ZMod p,
        preact p (θ s) a b = 0 → 0 < kinkSlope p (a + b) (wPart p (θ s)) := by
      intro s hs a b hz
      by_cases ha : a = 0
      · subst ha
        by_cases hb : b = 0
        · subst hb; linarith [hp_pos.trans (hx s hs.1)]
        · rw [zero_add]; exact zero_lt_one.trans (hk s hs.1 b hb)
      · by_cases hb : b = 0
        · subst hb; rw [add_zero]; exact zero_lt_one.trans (hk s hs.1 a ha)
        · exact absurd hz (hoff s hs.1 a b ha hb).ne
    exact (eqOn_of_kinkPos_isClarkeTrajectory ht hθ_cl hθ' (hθ0.trans hθ'0.symm) hkpos t
      ⟨ht, le_rfl⟩).symm
  obtain ⟨hpre, _, hnorm, _, _, hloss⟩ :=
    prop_app_divergence hp5 zero_lt_one hX hT_cap hθ_cl hx hnonpos hk hfull hderiv
  obtain ⟨_, hunit, hfrac, hnotpure⟩ :=
    fullFace_projective_limit hp5 zero_lt_one hX hT_cap hθ_cl hx hnonpos hk hfull hderiv
  exact ⟨θ, hθ0, hθ_cl, huniq,
    ⟨T_cap, hT_cap, fun t ht ↦ hp_pos.trans (hx t ht), hnonpos, hoff, hfull⟩,
    hpre, hnorm, hloss, ⟨‖slideLimitRay p‖⁻¹ • slideLimitRay p, hunit, hnotpure⟩, hfrac⟩

end

end Papers.arxiv_2608_04451
