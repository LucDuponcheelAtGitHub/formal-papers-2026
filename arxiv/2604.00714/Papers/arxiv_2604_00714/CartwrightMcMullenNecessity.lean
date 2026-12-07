module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2604_00714.CauchyFunctional
public import Papers.arxiv_2604_00714.RiemannLiouville1D

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Necessity of the Axioms in the Cartwright–McMullen Theorem

Formalizes all necessity counterexamples, the combined necessity theorems for the real and complex
Cartwright–McMullen characterizations, the nonnegative order-reparametrization rigidity theorem,
and the Aczél–Erdős non-existence corollary for positive Hamel bases from *Characterizations of
fractional operators via integral transforms* (`arXiv:2604.00714v2`) by Daniel Cao Labora and Marc
Jornet, proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_00714.counterexample_no_index_law_real`,
  `Papers.arxiv_2604_00714.counterexample_no_index_law_complex`:
  $J_a^\alpha = \alpha I_a^1$ satisfies normalization, continuity, and positivity, but fails the
  semigroup index law.
* `Papers.arxiv_2604_00714.counterexample_no_identity_double_order_real`,
  `Papers.arxiv_2604_00714.counterexample_no_identity_double_order_complex`,
  `Papers.arxiv_2604_00714.counterexample_no_identity_exp_scale_real`,
  `Papers.arxiv_2604_00714.counterexample_no_identity_exp_scale_complex`:
  $J_a^\alpha = I_a^{2\alpha}$ and $J_a^\alpha = 2^\alpha I_a^\alpha$ satisfy the index law,
  continuity, and positivity, but fail $J_a^1 = I_a^1$.
* `Papers.arxiv_2604_00714.counterexample_no_positivity_complex`:
  $J_a^\alpha = \mathrm{e}^{2\pi\mathrm{i}\alpha} I_a^\alpha$ satisfies normalization, the index
  law, and continuity on complex $L^1((a, T), \mathbb{C})$, but fails both positivity preservation
  and real-valuedness preservation.
* `Papers.arxiv_2604_00714.norm_unitalRLOp1D_ne_norm_apply_one`:
  sharp comparison showing $\|I_a^\alpha\|_{\mathcal{B}(L^1(a, T))} = (T - a)^\alpha /
  \Gamma(\alpha + 1)$ and $\|I_a^\alpha 1\|_{L^1(a, T)} = (T - a)^{\alpha + 1} / \Gamma(\alpha + 2)$
  differ whenever $T - a \neq \alpha + 1$.
* `Papers.arxiv_2604_00714.counterexample_no_continuity_real`,
  `Papers.arxiv_2604_00714.counterexample_no_continuity_complex`:
  Hamel-basis counterexample $J_a^\alpha = 2^{\varphi(\alpha)} I_a^\alpha$ agreeing with
  $I_a^\alpha$ at all positive rational orders, satisfying the index law and positivity, yet
  failing both operator-norm and strong continuity on $(0, \infty)$.
* `Papers.arxiv_2604_00714.theorem_2_3_necessity_real`,
  `Papers.arxiv_2604_00714.theorem_2_3_necessity_complex`:
  combined necessity theorems for the real and complex Cartwright–McMullen hypotheses.
* `Papers.arxiv_2604_00714.theorem_2_4_nonneg_order_reparam`,
  `Papers.arxiv_2604_00714.theorem_2_4_nonneg_order_reparam_complex`:
  if $f : (0, \infty) \to [0, \infty)$ and $J_a^\alpha = I_a^{f(\alpha)}$ satisfies $J_a^1 = I_a^1$
  and the index law, then $f(\alpha) = \alpha$ for all $\alpha > 0$ without continuity.
* `Papers.arxiv_2604_00714.no_positive_hamel_basis_Ioi`:
  non-existence of a positive Hamel basis of $(0, \infty)$ over $\mathbb{Q} \cap (0, \infty)$.

## Source correspondence

* `main.tex` (Section 2, lines 159–246):
  four counterexamples, Theorem 2.3, Theorem 2.4, and the
  Aczél–Erdős positive Hamel basis corollary.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2604_00714

/-! ### Private Analytic and Positivity Helpers -/

private lemma isL1ComplexNonneg_l1ComplexConstOne (a T : ℝ) :
    IsL1ComplexNonneg (l1ComplexConstOne a T) := by
  rw [isL1ComplexNonneg_iff]
  filter_upwards [coeFn_l1ComplexConstOne a T] with t ht
  simp [ht]

private lemma isL1ComplexReal_l1ComplexConstOne (a T : ℝ) :
    IsL1ComplexReal (l1ComplexConstOne a T) := by
  rw [isL1ComplexReal_iff]
  filter_upwards [coeFn_l1ComplexConstOne a T] with t ht
  simp [ht]

private lemma isL1ComplexNonneg_smul_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {c : ℝ} (hc : 0 ≤ c) {f : Lp ℂ 1 μ} (hf : IsL1ComplexNonneg f) :
    IsL1ComplexNonneg ((c : ℂ) • f) := by
  rw [isL1ComplexNonneg_iff] at hf ⊢
  filter_upwards [Lp.coeFn_smul (c : ℂ) f, hf] with x hsmul hx
  rw [hsmul, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_mul, add_zero, hx.2, mul_zero]
  exact ⟨mul_nonneg hc hx.1, rfl⟩

private lemma ae_false_absurd_Ioo {a T : ℝ} (haT : a < T)
    (h : ∀ᵐ _t ∂volume.restrict (Ioo a T), False) : False := by
  have hzero : volume.restrict (Ioo a T) {t | ¬ False} = 0 := ae_iff.mp h
  have hle : T ≤ a := by
    simpa [Measure.restrict_apply_univ, Real.volume_Ioo] using hzero
  exact haT.not_ge hle

private lemma l1RealRestriction_ofReal_smul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c : ℝ) (R : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) :
    l1RealRestriction μ ((c : ℂ) • R) = c • l1RealRestriction μ R := by
  ext g
  simp only [l1RealRestriction_apply, smul_apply]
  have hsmul : ((c : ℂ) • R (l1RealToComplex μ g)) = c • R (l1RealToComplex μ g) := by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
  rw [hsmul, map_smul]

private lemma complexRLOp1D_injective_nonneg {a T : ℝ} (haT : a < T) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : complexRLOp1D a T haT α = complexRLOp1D a T haT β) : α = β := by
  have hreal := congrArg (l1RealRestriction (volume.restrict (Ioo a T))) h
  rw [l1RealRestriction_complexRLOp1D, l1RealRestriction_complexRLOp1D] at hreal
  exact unitalRLOp1D_injective_nonneg haT hα hβ hreal

private lemma c_smul_unitalRLOp1D_ne_self {a T : ℝ} (haT : a < T) {α c : ℝ}
    (hα : 0 ≤ α) (hc : c ≠ 1) :
    c • unitalRLOp1D a T haT α ≠ unitalRLOp1D a T haT α := by
  intro heq
  have happ := congrArg (fun R ↦ R (l1ConstOne a T)) heq
  simp only [smul_apply] at happ
  have hsub : (c - 1) • unitalRLOp1D a T haT α (l1ConstOne a T) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact happ
  rcases smul_eq_zero.mp hsub with hc0 | hzero
  · exact hc (sub_eq_zero.mp hc0)
  · exact unitalRLOp1D_l1ConstOne_ne_zero haT hα hzero

private lemma c_smul_complexRLOp1D_ne_self {a T : ℝ} (haT : a < T) {α : ℝ} {c : ℂ}
    (hα : 0 ≤ α) (hc : c ≠ 1) :
    c • complexRLOp1D a T haT α ≠ complexRLOp1D a T haT α := by
  intro heq
  have happ := congrArg (fun R ↦ R (l1ComplexConstOne a T)) heq
  simp only [smul_apply] at happ
  have hsub : (c - 1) • complexRLOp1D a T haT α (l1ComplexConstOne a T) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact happ
  rcases smul_eq_zero.mp hsub with hc0 | hzero
  · exact hc (sub_eq_zero.mp hc0)
  · have hnorm := norm_complexRLOp1D_l1ComplexConstOne haT hα
    rw [hzero, norm_zero] at hnorm
    have hpos : 0 < (T - a) ^ (α + 1) / Real.Gamma (α + 2) :=
      div_pos (Real.rpow_pos_of_pos (sub_pos.mpr haT) _) (Real.Gamma_pos_of_pos (by linarith))
    linarith

private lemma two_smul_unitalRLOp1D_one_ne_two {a T : ℝ} (haT : a < T) :
    (2 : ℝ) • unitalRLOp1D a T haT 1 ≠ unitalRLOp1D a T haT 2 := by
  intro heq
  have happ := congrArg (fun R ↦ R (l1ConstOne a T)) heq
  simp only [smul_apply] at happ
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG3 : Real.Gamma (2 + 1 : ℝ) = 2 := by
    rw [Real.Gamma_add_one (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, hG2, mul_one]
  have hae : (fun t : ℝ ↦ 2 * (t - a)) =ᵐ[volume.restrict (Ioo a T)]
      fun t : ℝ ↦ (t - a) ^ (2 : ℕ) / 2 := by
    have hcoe := Lp.coeFn_smul (2 : ℝ) (unitalRLOp1D a T haT 1 (l1ConstOne a T))
    rw [happ] at hcoe
    filter_upwards [hcoe, coeFn_unitalRLOp1D_l1ConstOne haT zero_le_one,
      coeFn_unitalRLOp1D_l1ConstOne haT (by norm_num : (0 : ℝ) ≤ 2)] with t h1 h2 h3
    have h4 : (t - a) ^ (2 : ℝ) / Real.Gamma (2 + 1) =
        2 * ((t - a) ^ (1 : ℝ) / Real.Gamma (1 + 1)) := by
      rw [← h3, h1, Pi.smul_apply, smul_eq_mul, h2]
    rw [hG2, hG3, Real.rpow_one, div_one, Real.rpow_two] at h4
    exact h4.symm
  have hcont1 : ContinuousOn (fun t : ℝ ↦ 2 * (t - a)) (Ioo a T) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hcont2 : ContinuousOn (fun t : ℝ ↦ (t - a) ^ (2 : ℕ) / 2) (Ioo a T) :=
    (((continuous_id.sub continuous_const).pow 2).div_const 2).continuousOn
  have heqOn := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hcont1 hcont2
  let L := T - a
  have hL : 0 < L := sub_pos.mpr haT
  have h1 := heqOn (x := a + L / 2) ⟨by linarith, by dsimp [L]; linarith⟩
  have h2 := heqOn (x := a + L / 4) ⟨by linarith, by dsimp [L]; linarith⟩
  have h1' : 2 * (L / 2) = (L / 2) ^ 2 / 2 := by simpa [add_sub_cancel_left] using h1
  have h2' : 2 * (L / 4) = (L / 4) ^ 2 / 2 := by simpa [add_sub_cancel_left] using h2
  nlinarith

private lemma continuousOn_rpow_div_Gamma_shift {L : ℝ} (hL : 0 < L) (k : ℝ) (hk : 0 ≤ k) :
    ContinuousOn (fun α : ℝ ↦ L ^ (α + k) / Real.Gamma (α + (k + 1))) (Ioi 0) := by
  refine ContinuousOn.div ?_ ?_ fun α hα ↦
    (Real.Gamma_pos_of_pos (by linarith [mem_Ioi.mp hα])).ne'
  · exact continuousOn_const.rpow (continuousOn_id.add continuousOn_const) fun _ _ ↦ Or.inl hL.ne'
  · refine continuousOn_of_forall_continuousAt fun α hα ↦ ?_
    have hα_pos : 0 < α := mem_Ioi.mp hα
    have hdiff : DifferentiableAt ℝ Real.Gamma (α + (k + 1)) :=
      Real.differentiableAt_Gamma fun m _ ↦ by
        linarith [neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m)]
    exact ContinuousAt.comp (f := fun x : ℝ ↦ x + (k + 1))
      hdiff.continuousAt (continuous_id.add continuous_const).continuousAt

/-! ### Counterexample 1: Dropping the Index Law -/

/-- Counterexample showing necessity of the semigroup index law in the real characterization:
the family $J_a^\alpha = \alpha I_a^1$ on $L^1(a, T)$ satisfies $J_a^1 = I_a^1$ and operator-norm
continuity on $(0, \infty)$, yet violates $J_a^{1 + 1} = J_a^1 \circ J_a^1$ and differs from
$I_a^\alpha$ at $\alpha = 2$. -/
theorem counterexample_no_index_law_real (a T : ℝ) (haT : a < T) :
    let J : ℝ → Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ]
        Lp ℝ 1 (volume.restrict (Ioo a T)) :=
      fun α ↦ α • unitalRLOp1D a T haT 1
    J 1 = unitalRLOp1D a T haT 1 ∧
      ContinuousOn J (Ioi 0) ∧
      J (1 + 1) ≠ (J 1).comp (J 1) ∧
      (¬ ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ∃ α > 0, J α ≠ unitalRLOp1D a T haT α := by
  intro J
  have h1 : J 1 = unitalRLOp1D a T haT 1 := one_smul ℝ _
  have hcont : ContinuousOn J (Ioi 0) :=
    (continuous_id.smul continuous_const).continuousOn
  have hfail : J (1 + 1) ≠ (J 1).comp (J 1) := by
    rw [h1, ← unitalRLOp1D_add haT zero_le_one zero_le_one]
    norm_num only
    exact two_smul_unitalRLOp1D_one_ne_two haT
  refine ⟨h1, hcont, hfail, fun hadd ↦ hfail (hadd 1 zero_lt_one 1 zero_lt_one),
    2, zero_lt_two, two_smul_unitalRLOp1D_one_ne_two haT⟩

/-- Counterexample showing necessity of the semigroup index law in the complex characterization:
$J_a^\alpha = \alpha I_a^1$ on $L^1((a, T), \mathbb{C})$ satisfies $J_a^1 = I_a^1$, continuity on
$(0, \infty)$, and positivity preservation, yet violates $J_a^{1 + 1} = J_a^1 \circ J_a^1$ and
differs from $I_a^\alpha$ at $\alpha = 2$. -/
theorem counterexample_no_index_law_complex (a T : ℝ) (haT : a < T) :
    let J : ℝ → Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ]
        Lp ℂ 1 (volume.restrict (Ioo a T)) :=
      fun α ↦ (α : ℂ) • complexRLOp1D a T haT 1
    J 1 = complexRLOp1D a T haT 1 ∧
      ContinuousOn J (Ioi 0) ∧
      (∀ α > 0, ∀ f, IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f)) ∧
      J (1 + 1) ≠ (J 1).comp (J 1) ∧
      (¬ ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ∃ α > 0, J α ≠ complexRLOp1D a T haT α := by
  intro J
  have h1 : J 1 = complexRLOp1D a T haT 1 := by
    dsimp only [J]
    rw [Complex.ofReal_one, one_smul]
  have hcont : ContinuousOn J (Ioi 0) :=
    (Complex.continuous_ofReal.smul continuous_const).continuousOn
  have hpos : ∀ α > 0, ∀ f, IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f) := by
    intro α hα f hf
    exact isL1ComplexNonneg_smul_of_nonneg hα.le
      (complexRLOp1D_preserves_nonneg haT zero_le_one hf)
  have hne2 : J 2 ≠ complexRLOp1D a T haT 2 := by
    intro heq
    have hreal := congrArg (l1RealRestriction (volume.restrict (Ioo a T))) heq
    rw [l1RealRestriction_ofReal_smul, l1RealRestriction_complexRLOp1D,
      l1RealRestriction_complexRLOp1D] at hreal
    exact two_smul_unitalRLOp1D_one_ne_two haT hreal
  have hfail : J (1 + 1) ≠ (J 1).comp (J 1) := by
    rw [h1, ← complexRLOp1D_add haT zero_le_one zero_le_one]
    norm_num only
    exact hne2
  refine ⟨h1, hcont, hpos, hfail, fun hadd ↦ hfail (hadd 1 zero_lt_one 1 zero_lt_one),
    2, zero_lt_two, hne2⟩

/-! ### Counterexample 2: Dropping Normalization at Order One -/

/-- First counterexample showing necessity of $J_a^1 = I_a^1$ in the real characterization:
$J_a^\alpha = I_a^{2\alpha}$ satisfies the index law and continuity on $(0, \infty)$, yet
$J_a^1 = I_a^2 \neq I_a^1$. -/
theorem counterexample_no_identity_double_order_real (a T : ℝ) (haT : a < T) :
    let J : ℝ → Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ]
        Lp ℝ 1 (volume.restrict (Ioo a T)) :=
      fun α ↦ unitalRLOp1D a T haT (2 * α)
    (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ContinuousOn J (Ioi 0) ∧
      J 1 ≠ unitalRLOp1D a T haT 1 := by
  intro J
  refine ⟨fun α hα β hβ ↦ ?_, ?_, ?_⟩
  · dsimp only [J]
    rw [mul_add, unitalRLOp1D_add haT (by linarith) (by linarith)]
  · exact (continuousOn_unitalRLOp1D a T haT).comp
      (continuous_const.mul continuous_id).continuousOn
      fun α hα ↦ mem_Ioi.mpr (mul_pos zero_lt_two (mem_Ioi.mp hα))
  · intro heq
    have h21 := unitalRLOp1D_injective_nonneg haT (by norm_num) zero_le_one heq
    norm_num at h21

/-- First counterexample showing necessity of $J_a^1 = I_a^1$ in the complex characterization:
$J_a^\alpha = I_a^{2\alpha}$ satisfies the index law, continuity, and positivity preservation on
$(0, \infty)$, yet $J_a^1 \neq I_a^1$. -/
theorem counterexample_no_identity_double_order_complex (a T : ℝ) (haT : a < T) :
    let J : ℝ → Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ]
        Lp ℂ 1 (volume.restrict (Ioo a T)) :=
      fun α ↦ complexRLOp1D a T haT (2 * α)
    (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ContinuousOn J (Ioi 0) ∧
      (∀ α > 0, ∀ f, IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f)) ∧
      J 1 ≠ complexRLOp1D a T haT 1 := by
  intro J
  refine ⟨fun α hα β hβ ↦ ?_, ?_, fun α hα f hf ↦ ?_, ?_⟩
  · dsimp only [J]
    rw [mul_add, complexRLOp1D_add haT (by linarith) (by linarith)]
  · exact (continuousOn_complexRLOp1D a T haT).comp
      (continuous_const.mul continuous_id).continuousOn
      fun α hα ↦ mem_Ioi.mpr (mul_pos zero_lt_two (mem_Ioi.mp hα))
  · exact complexRLOp1D_preserves_nonneg haT (by linarith) hf
  · intro heq
    have h21 := complexRLOp1D_injective_nonneg haT (by norm_num) zero_le_one heq
    norm_num at h21

/-- Second counterexample showing necessity of $J_a^1 = I_a^1$ in the real characterization:
$J_a^\alpha = 2^\alpha I_a^\alpha$ satisfies the index law and continuity on $(0, \infty)$, yet
$J_a^1 = 2 I_a^1 \neq I_a^1$. -/
theorem counterexample_no_identity_exp_scale_real (a T : ℝ) (haT : a < T) :
    let J : ℝ → Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ]
        Lp ℝ 1 (volume.restrict (Ioo a T)) :=
      fun α ↦ (2 : ℝ) ^ α • unitalRLOp1D a T haT α
    (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ContinuousOn J (Ioi 0) ∧
      J 1 ≠ unitalRLOp1D a T haT 1 := by
  intro J
  refine ⟨fun α hα β hβ ↦ ?_, ?_, ?_⟩
  · dsimp only [J]
    rw [Real.rpow_add zero_lt_two, unitalRLOp1D_add haT hα.le hβ.le,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  · dsimp only [J]
    exact (continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl (by norm_num)).smul
      (continuousOn_unitalRLOp1D a T haT)
  · dsimp only [J]
    rw [Real.rpow_one]
    exact c_smul_unitalRLOp1D_ne_self haT zero_le_one (by norm_num)

/-- Second counterexample showing necessity of $J_a^1 = I_a^1$ in the complex characterization:
$J_a^\alpha = 2^\alpha I_a^\alpha$ satisfies the index law, continuity, and positivity preservation
on $(0, \infty)$, yet $J_a^1 = 2 I_a^1 \neq I_a^1$. -/
theorem counterexample_no_identity_exp_scale_complex (a T : ℝ) (haT : a < T) :
    let J : ℝ → Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ]
        Lp ℂ 1 (volume.restrict (Ioo a T)) :=
      fun α ↦ (((2 : ℝ) ^ α : ℝ) : ℂ) • complexRLOp1D a T haT α
    (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ContinuousOn J (Ioi 0) ∧
      (∀ α > 0, ∀ f, IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f)) ∧
      J 1 ≠ complexRLOp1D a T haT 1 := by
  intro J
  refine ⟨fun α hα β hβ ↦ ?_, ?_, fun α hα f hf ↦ ?_, ?_⟩
  · dsimp only [J]
    rw [Real.rpow_add zero_lt_two, Complex.ofReal_mul, complexRLOp1D_add haT hα.le hβ.le,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  · dsimp only [J]
    exact (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl (by norm_num))).smul
      (continuousOn_complexRLOp1D a T haT)
  · exact isL1ComplexNonneg_smul_of_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le
      (complexRLOp1D_preserves_nonneg haT hα.le hf)
  · dsimp only [J]
    rw [Real.rpow_one]
    exact c_smul_complexRLOp1D_ne_self haT zero_le_one (by norm_num)

/-! ### Counterexample 3: Dropping Positivity in the Complex Version -/

/-- Counterexample showing necessity of positivity (and real-valuedness preservation) in the
complex characterization: $J_a^\alpha = \mathrm{e}^{2\pi\mathrm{i}\alpha} I_a^\alpha$ on
$L^1((a, T), \mathbb{C})$ satisfies $J_a^1 = I_a^1$, the index law, and continuity on
$(0, \infty)$, yet fails positivity preservation at $\alpha = 1 / 2$, fails real-valuedness
preservation at $\alpha = 1 / 4$, and satisfies $J_a^{1 / 2} \neq I_a^{1 / 2}$. -/
theorem counterexample_no_positivity_complex (a T : ℝ) (haT : a < T) :
    let J : ℝ → Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ]
        Lp ℂ 1 (volume.restrict (Ioo a T)) :=
      fun α ↦ Complex.exp (2 * Real.pi * Complex.I * α) • complexRLOp1D a T haT α
    J 1 = complexRLOp1D a T haT 1 ∧
      (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ContinuousOn J (Ioi 0) ∧
      (¬ ∀ α > 0, ∀ f, IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f)) ∧
      (¬ ∀ α > 0, ∀ f, IsL1ComplexReal f → IsL1ComplexReal (J α f)) ∧
      J (1 / 2) ≠ complexRLOp1D a T haT (1 / 2) := by
  intro J
  have hhalf_exp : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    have harg : (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have hquarter_exp : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) = Complex.I := by
    have harg : (2 : ℂ) * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) =
        (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  refine ⟨?_, fun α hα β hβ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [J]
    have harg : (2 : ℂ) * Real.pi * Complex.I * ((1 : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
      simp
    rw [harg, Complex.exp_two_pi_mul_I, one_smul]
  · dsimp only [J]
    have harg : (2 : ℂ) * Real.pi * Complex.I * ((α + β : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * α + 2 * Real.pi * Complex.I * β := by
      push_cast; ring
    rw [harg, Complex.exp_add, complexRLOp1D_add haT hα.le hβ.le,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  · dsimp only [J]
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.smul
      (continuousOn_complexRLOp1D a T haT)
  · intro hD
    have hnn := hD (1 / 2) (by norm_num) (l1ComplexConstOne a T)
      (isL1ComplexNonneg_l1ComplexConstOne a T)
    rw [isL1ComplexNonneg_iff] at hnn
    refine ae_false_absurd_Ioo haT ?_
    filter_upwards [hnn,
      Lp.coeFn_smul (Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)))
        (complexRLOp1D a T haT (1 / 2) (l1ComplexConstOne a T)),
      coeFn_complexRLOp1D_l1ComplexConstOne haT (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ae_restrict_mem measurableSet_Ioo] with t ht hsmul hcoe hmem
    have hval : ((J (1 / 2) (l1ComplexConstOne a T) : ℝ → ℂ) t).re =
        -((t - a) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 + 1)) := by
      dsimp only [J]
      rw [smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, hhalf_exp, hcoe]
      simp
    have hpos : 0 < (t - a) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 + 1) :=
      div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hmem.1) _) (Real.Gamma_pos_of_pos (by norm_num))
    linarith [ht.1]
  · intro hD'
    have hreal := hD' (1 / 4) (by norm_num) (l1ComplexConstOne a T)
      (isL1ComplexReal_l1ComplexConstOne a T)
    rw [isL1ComplexReal_iff] at hreal
    refine ae_false_absurd_Ioo haT ?_
    filter_upwards [hreal,
      Lp.coeFn_smul (Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)))
        (complexRLOp1D a T haT (1 / 4) (l1ComplexConstOne a T)),
      coeFn_complexRLOp1D_l1ComplexConstOne haT (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ae_restrict_mem measurableSet_Ioo] with t ht hsmul hcoe hmem
    have hval : ((J (1 / 4) (l1ComplexConstOne a T) : ℝ → ℂ) t).im =
        (t - a) ^ (1 / 4 : ℝ) / Real.Gamma (1 / 4 + 1) := by
      dsimp only [J]
      rw [smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, hquarter_exp, hcoe]
      simp
    have hpos : 0 < (t - a) ^ (1 / 4 : ℝ) / Real.Gamma (1 / 4 + 1) :=
      div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hmem.1) _) (Real.Gamma_pos_of_pos (by norm_num))
    linarith
  · dsimp only [J]
    rw [hhalf_exp]
    exact c_smul_complexRLOp1D_ne_self haT (by norm_num) (by norm_num)

/-! ### Counterexample 4: Dropping Continuity via a Hamel Basis -/

/-- Exact comparison between the operator norm $\|I_a^\alpha\|_{\mathcal{B}(L^1(a, T))} =
(T - a)^\alpha / \Gamma(\alpha + 1)$ and the image norm $\|I_a^\alpha 1\|_{L^1(a, T)} =
(T - a)^{\alpha + 1} / \Gamma(\alpha + 2)$: they differ whenever $T - a \neq \alpha + 1$. -/
theorem norm_unitalRLOp1D_ne_norm_apply_one {a T α : ℝ} (haT : a < T) (hα : 0 ≤ α)
    (hne : T - a ≠ α + 1) :
    ‖unitalRLOp1D a T haT α‖ ≠ ‖unitalRLOp1D a T haT α (l1ConstOne a T)‖ := by
  rw [norm_unitalRLOp1D_eq haT hα, norm_unitalRLOp1D_l1ConstOne haT hα]
  have hL : 0 < T - a := sub_pos.mpr haT
  have hα1 : 0 < α + 1 := by linarith
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos hα1
  rw [Real.rpow_add hL, Real.rpow_one, show α + 2 = (α + 1) + 1 by ring,
    Real.Gamma_add_one hα1.ne']
  intro heq
  field_simp [hG.ne', hα1.ne'] at heq
  exact hne heq.symm

/-- Counterexample showing necessity of parameter continuity in the real characterization:
using a Hamel basis of $\mathbb{R}$ over $\mathbb{Q}$ containing $\pi$ and $\pi + 1$, the family
$J_a^\alpha = 2^{\varphi(\alpha)} I_a^\alpha$ agrees with $I_a^\alpha$ at every positive rational
order, satisfies the index law, differs from $I_a^\alpha$ at $\alpha = \pi$, and fails both
operator-norm continuity and strong continuity on $(0, \infty)$. -/
theorem counterexample_no_continuity_real (a T : ℝ) (haT : a < T) :
    ∃ J : ℝ → Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ]
        Lp ℝ 1 (volume.restrict (Ioo a T)),
      (∀ q : ℚ, 0 < q → J (q : ℝ) = unitalRLOp1D a T haT (q : ℝ)) ∧
      J 1 = unitalRLOp1D a T haT 1 ∧
      (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      J Real.pi ≠ unitalRLOp1D a T haT Real.pi ∧
      ¬ ContinuousOn J (Ioi 0) ∧
      ¬ ContinuousOn (fun α ↦ J α (l1ConstOne a T)) (Ioi 0) := by
  obtain ⟨φ, hφ_rat, hφ_pi, -, hφ_not_cont⟩ := exists_hamel_rat_hom_pi
  let J : ℝ → Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ]
      Lp ℝ 1 (volume.restrict (Ioo a T)) :=
    fun α ↦ (2 : ℝ) ^ (φ α : ℝ) • unitalRLOp1D a T haT α
  have hrat : ∀ q : ℚ, 0 < q → J (q : ℝ) = unitalRLOp1D a T haT (q : ℝ) := fun q _ ↦ by
    simp [J, hφ_rat q]
  have h1 : J 1 = unitalRLOp1D a T haT 1 := by
    simpa using hrat 1 zero_lt_one
  have hadd : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β) := fun α hα β hβ ↦ by
    dsimp only [J]
    rw [map_add, Rat.cast_add, Real.rpow_add zero_lt_two, unitalRLOp1D_add haT hα.le hβ.le,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  have hpi : J Real.pi ≠ unitalRLOp1D a T haT Real.pi := by
    dsimp only [J]
    rw [hφ_pi, Rat.cast_one, Real.rpow_one]
    exact c_smul_unitalRLOp1D_ne_self haT Real.pi_pos.le (by norm_num)
  have hL : 0 < T - a := sub_pos.mpr haT
  have hnot_cont_op : ¬ ContinuousOn J (Ioi 0) := by
    intro hcont
    apply hφ_not_cont
    have hdenom_cont : ContinuousOn (fun α : ℝ ↦ (T - a) ^ α / Real.Gamma (α + 1)) (Ioi 0) := by
      simpa using continuousOn_rpow_div_Gamma_shift hL 0 le_rfl
    have hdiv : ContinuousOn
        (fun α : ℝ ↦ ‖J α‖ / ((T - a) ^ α / Real.Gamma (α + 1))) (Ioi 0) :=
      hcont.norm.div hdenom_cont fun α hα ↦
        (div_pos (Real.rpow_pos_of_pos hL _)
          (Real.Gamma_pos_of_pos (by linarith [mem_Ioi.mp hα]))).ne'
    refine hdiv.congr fun α hα ↦ ?_
    have hα_pos : 0 < α := mem_Ioi.mp hα
    have hd_pos : 0 < (T - a) ^ α / Real.Gamma (α + 1) :=
      div_pos (Real.rpow_pos_of_pos hL _) (Real.Gamma_pos_of_pos (by linarith))
    dsimp only [J]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
      norm_unitalRLOp1D_eq haT hα_pos.le, mul_div_cancel_right₀ _ hd_pos.ne']
  have hnot_cont_strong : ¬ ContinuousOn (fun α ↦ J α (l1ConstOne a T)) (Ioi 0) := by
    intro hcont
    apply hφ_not_cont
    have hdenom_cont :
        ContinuousOn (fun α : ℝ ↦ (T - a) ^ (α + 1) / Real.Gamma (α + 2)) (Ioi 0) := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
        continuousOn_rpow_div_Gamma_shift hL 1 zero_le_one
    have hdiv : ContinuousOn
        (fun α : ℝ ↦ ‖J α (l1ConstOne a T)‖ / ((T - a) ^ (α + 1) / Real.Gamma (α + 2))) (Ioi 0) :=
      hcont.norm.div hdenom_cont fun α hα ↦
        (div_pos (Real.rpow_pos_of_pos hL _)
          (Real.Gamma_pos_of_pos (by linarith [mem_Ioi.mp hα]))).ne'
    refine hdiv.congr fun α hα ↦ ?_
    have hα_pos : 0 < α := mem_Ioi.mp hα
    have hd_pos : 0 < (T - a) ^ (α + 1) / Real.Gamma (α + 2) :=
      div_pos (Real.rpow_pos_of_pos hL _) (Real.Gamma_pos_of_pos (by linarith))
    dsimp only [J]
    rw [smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
      norm_unitalRLOp1D_l1ConstOne haT hα_pos.le, mul_div_cancel_right₀ _ hd_pos.ne']
  exact ⟨J, hrat, h1, hadd, hpi, hnot_cont_op, hnot_cont_strong⟩

/-- Counterexample showing necessity of parameter continuity in the complex characterization:
the family $J_a^\alpha = 2^{\varphi(\alpha)} I_a^\alpha$ on $L^1((a, T), \mathbb{C})$ agrees with
$I_a^\alpha$ at every positive rational order, satisfies the index law and positivity preservation,
differs from $I_a^\alpha$ at $\alpha = \pi$, and fails both operator-norm and strong continuity on
$(0, \infty)$. -/
theorem counterexample_no_continuity_complex (a T : ℝ) (haT : a < T) :
    ∃ J : ℝ → Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ]
        Lp ℂ 1 (volume.restrict (Ioo a T)),
      (∀ q : ℚ, 0 < q → J (q : ℝ) = complexRLOp1D a T haT (q : ℝ)) ∧
      J 1 = complexRLOp1D a T haT 1 ∧
      (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      (∀ α > 0, ∀ f, IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f)) ∧
      J Real.pi ≠ complexRLOp1D a T haT Real.pi ∧
      ¬ ContinuousOn J (Ioi 0) ∧
      ¬ ContinuousOn (fun α ↦ J α (l1ComplexConstOne a T)) (Ioi 0) := by
  obtain ⟨φ, hφ_rat, hφ_pi, -, hφ_not_cont⟩ := exists_hamel_rat_hom_pi
  let J : ℝ → Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ]
      Lp ℂ 1 (volume.restrict (Ioo a T)) :=
    fun α ↦ (((2 : ℝ) ^ (φ α : ℝ) : ℝ) : ℂ) • complexRLOp1D a T haT α
  have hrat : ∀ q : ℚ, 0 < q → J (q : ℝ) = complexRLOp1D a T haT (q : ℝ) := fun q _ ↦ by
    dsimp only [J]
    rw [hφ_rat q, Rat.cast_zero, Real.rpow_zero, Complex.ofReal_one, one_smul]
  have h1 : J 1 = complexRLOp1D a T haT 1 := by
    simpa using hrat 1 zero_lt_one
  have hadd : ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β) := fun α hα β hβ ↦ by
    dsimp only [J]
    rw [map_add, Rat.cast_add, Real.rpow_add zero_lt_two, Complex.ofReal_mul,
      complexRLOp1D_add haT hα.le hβ.le,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  have hpos : ∀ α > 0, ∀ f, IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f) := fun α hα f hf ↦
    isL1ComplexNonneg_smul_of_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le
      (complexRLOp1D_preserves_nonneg haT hα.le hf)
  have hpi : J Real.pi ≠ complexRLOp1D a T haT Real.pi := by
    dsimp only [J]
    rw [hφ_pi, Rat.cast_one, Real.rpow_one]
    exact c_smul_complexRLOp1D_ne_self haT Real.pi_pos.le (by norm_num)
  have hL : 0 < T - a := sub_pos.mpr haT
  have hnot_cont_strong : ¬ ContinuousOn (fun α ↦ J α (l1ComplexConstOne a T)) (Ioi 0) := by
    intro hcont
    apply hφ_not_cont
    have hdenom_cont :
        ContinuousOn (fun α : ℝ ↦ (T - a) ^ (α + 1) / Real.Gamma (α + 2)) (Ioi 0) := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
        continuousOn_rpow_div_Gamma_shift hL 1 zero_le_one
    have hdiv : ContinuousOn
        (fun α : ℝ ↦ ‖J α (l1ComplexConstOne a T)‖ / ((T - a) ^ (α + 1) / Real.Gamma (α + 2)))
        (Ioi 0) :=
      hcont.norm.div hdenom_cont fun α hα ↦
        (div_pos (Real.rpow_pos_of_pos hL _)
          (Real.Gamma_pos_of_pos (by linarith [mem_Ioi.mp hα]))).ne'
    refine hdiv.congr fun α hα ↦ ?_
    have hα_pos : 0 < α := mem_Ioi.mp hα
    have hd_pos : 0 < (T - a) ^ (α + 1) / Real.Gamma (α + 2) :=
      div_pos (Real.rpow_pos_of_pos hL _) (Real.Gamma_pos_of_pos (by linarith))
    dsimp only [J]
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
      norm_complexRLOp1D_l1ComplexConstOne haT hα_pos.le, mul_div_cancel_right₀ _ hd_pos.ne']
  have hnot_cont_op : ¬ ContinuousOn J (Ioi 0) := fun hcont ↦
    hnot_cont_strong
      ((ContinuousLinearMap.apply ℂ _ (l1ComplexConstOne a T)).continuous.comp_continuousOn hcont)
  exact ⟨J, hrat, h1, hadd, hpos, hpi, hnot_cont_op, hnot_cont_strong⟩

/-! ### Combined Necessity Theorems -/

/-- Combined necessity theorem for the real Cartwright–McMullen characterization on $L^1(a, T)$:
omitting any one of normalization ($J_a^1 = I_a^1$), the semigroup index law, or parameter
continuity allows a family of bounded linear operators distinct from $I_a^\alpha$. -/
theorem theorem_2_3_necessity_real (a T : ℝ) (haT : a < T) :
    (∃ J : ℝ → Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ]
        Lp ℝ 1 (volume.restrict (Ioo a T)),
      J 1 = unitalRLOp1D a T haT 1 ∧
      ContinuousOn J (Ioi 0) ∧
      (¬ ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ∃ α > 0, J α ≠ unitalRLOp1D a T haT α) ∧
    (∃ J : ℝ → Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ]
        Lp ℝ 1 (volume.restrict (Ioo a T)),
      (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ContinuousOn J (Ioi 0) ∧
      J 1 ≠ unitalRLOp1D a T haT 1 ∧
      ∃ α > 0, J α ≠ unitalRLOp1D a T haT α) ∧
    (∃ J : ℝ → Lp ℝ 1 (volume.restrict (Ioo a T)) →L[ℝ]
        Lp ℝ 1 (volume.restrict (Ioo a T)),
      J 1 = unitalRLOp1D a T haT 1 ∧
      (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ¬ ContinuousOn J (Ioi 0) ∧
      ∃ α > 0, J α ≠ unitalRLOp1D a T haT α) := by
  have hc1 := counterexample_no_index_law_real a T haT
  have hc2 := counterexample_no_identity_double_order_real a T haT
  obtain ⟨J4, -, h41, h4add, h4pi, h4nc, -⟩ := counterexample_no_continuity_real a T haT
  refine ⟨⟨_, hc1.1, hc1.2.1, hc1.2.2.2.1, hc1.2.2.2.2⟩,
    ⟨_, hc2.1, hc2.2.1, hc2.2.2, 1, zero_lt_one, hc2.2.2⟩,
    ⟨J4, h41, h4add, h4nc, Real.pi, Real.pi_pos, h4pi⟩⟩

/-- Combined necessity theorem for the complex Cartwright–McMullen characterization on
$L^1((a, T), \mathbb{C})$: omitting any one of normalization, the semigroup index law, parameter
continuity, or positivity preservation allows a family of bounded $\mathbb{C}$-linear operators
distinct from $I_a^\alpha$. -/
theorem theorem_2_3_necessity_complex (a T : ℝ) (haT : a < T) :
    (∃ J : ℝ → Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ]
        Lp ℂ 1 (volume.restrict (Ioo a T)),
      J 1 = complexRLOp1D a T haT 1 ∧
      ContinuousOn J (Ioi 0) ∧
      (∀ α > 0, ∀ f, IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f)) ∧
      (¬ ∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ∃ α > 0, J α ≠ complexRLOp1D a T haT α) ∧
    (∃ J : ℝ → Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ]
        Lp ℂ 1 (volume.restrict (Ioo a T)),
      (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ContinuousOn J (Ioi 0) ∧
      (∀ α > 0, ∀ f, IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f)) ∧
      J 1 ≠ complexRLOp1D a T haT 1 ∧
      ∃ α > 0, J α ≠ complexRLOp1D a T haT α) ∧
    (∃ J : ℝ → Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ]
        Lp ℂ 1 (volume.restrict (Ioo a T)),
      J 1 = complexRLOp1D a T haT 1 ∧
      (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      ContinuousOn J (Ioi 0) ∧
      (¬ ∀ α > 0, ∀ f, IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f)) ∧
      (¬ ∀ α > 0, ∀ f, IsL1ComplexReal f → IsL1ComplexReal (J α f)) ∧
      ∃ α > 0, J α ≠ complexRLOp1D a T haT α) ∧
    (∃ J : ℝ → Lp ℂ 1 (volume.restrict (Ioo a T)) →L[ℂ]
        Lp ℂ 1 (volume.restrict (Ioo a T)),
      J 1 = complexRLOp1D a T haT 1 ∧
      (∀ α > 0, ∀ β > 0, J (α + β) = (J α).comp (J β)) ∧
      (∀ α > 0, ∀ f, IsL1ComplexNonneg f → IsL1ComplexNonneg (J α f)) ∧
      ¬ ContinuousOn J (Ioi 0) ∧
      ∃ α > 0, J α ≠ complexRLOp1D a T haT α) := by
  have hc1 := counterexample_no_index_law_complex a T haT
  have hc2 := counterexample_no_identity_double_order_complex a T haT
  have hc3 := counterexample_no_positivity_complex a T haT
  obtain ⟨J4, -, h41, h4add, h4pos, h4pi, h4nc, -⟩ := counterexample_no_continuity_complex a T haT
  refine ⟨⟨_, hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2.2.1, hc1.2.2.2.2.2⟩,
    ⟨_, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2, 1, zero_lt_one, hc2.2.2.2⟩,
    ⟨_, hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2.1, hc3.2.2.2.2.1, 1 / 2, by norm_num, hc3.2.2.2.2.2⟩,
    ⟨J4, h41, h4add, h4pos, h4nc, Real.pi, Real.pi_pos, h4pi⟩⟩

/-! ### Nonnegative Order Reparametrization Rigidity -/

/-- Rigidity of nonnegative order reparametrizations of the real Riemann–Liouville family:
for any function $f : \mathbb{R} \to \mathbb{R}$ taking nonnegative values on $(0, \infty)$, if
$J_a^\alpha = I_a^{f(\alpha)}$ satisfies $J_a^1 = I_a^1$ and the semigroup index law on
$(0, \infty)$, then $f(\alpha) = \alpha$ for all $\alpha > 0$, without any continuity hypothesis. -/
theorem theorem_2_4_nonneg_order_reparam {a T : ℝ} (haT : a < T) {f : ℝ → ℝ}
    (hf_nn : ∀ α > 0, 0 ≤ f α)
    (h1 : unitalRLOp1D a T haT (f 1) = unitalRLOp1D a T haT 1)
    (hadd : ∀ α > 0, ∀ β > 0,
      unitalRLOp1D a T haT (f (α + β)) =
        (unitalRLOp1D a T haT (f α)).comp (unitalRLOp1D a T haT (f β))) :
    ∀ α > 0, f α = α := by
  have hf1 : f 1 = 1 :=
    unitalRLOp1D_injective_nonneg haT (hf_nn 1 zero_lt_one) zero_le_one h1
  have hf_add : ∀ α > 0, ∀ β > 0, f (α + β) = f α + f β := fun α hα β hβ ↦ by
    have hop : unitalRLOp1D a T haT (f (α + β)) = unitalRLOp1D a T haT (f α + f β) := by
      rw [hadd α hα β hβ, ← unitalRLOp1D_add haT (hf_nn α hα) (hf_nn β hβ)]
    exact unitalRLOp1D_injective_nonneg haT (hf_nn (α + β) (add_pos hα hβ))
      (add_nonneg (hf_nn α hα) (hf_nn β hβ)) hop
  exact fun α hα ↦ eq_id_of_cauchy_Ioi_of_nonneg_of_map_one hf_nn hf_add hf1 hα

/-- Complex analogue of nonnegative order-reparametrization rigidity: for any function
$f : \mathbb{R} \to \mathbb{R}$ taking nonnegative values on $(0, \infty)$, if
$J_a^\alpha = I_a^{f(\alpha)}$ on $L^1((a, T), \mathbb{C})$ satisfies $J_a^1 = I_a^1$ and the
semigroup index law on $(0, \infty)$, then $f(\alpha) = \alpha$ for all $\alpha > 0$. -/
theorem theorem_2_4_nonneg_order_reparam_complex {a T : ℝ} (haT : a < T) {f : ℝ → ℝ}
    (hf_nn : ∀ α > 0, 0 ≤ f α)
    (h1 : complexRLOp1D a T haT (f 1) = complexRLOp1D a T haT 1)
    (hadd : ∀ α > 0, ∀ β > 0,
      complexRLOp1D a T haT (f (α + β)) =
        (complexRLOp1D a T haT (f α)).comp (complexRLOp1D a T haT (f β))) :
    ∀ α > 0, f α = α := by
  have hf1 : f 1 = 1 :=
    complexRLOp1D_injective_nonneg haT (hf_nn 1 zero_lt_one) zero_le_one h1
  have hf_add : ∀ α > 0, ∀ β > 0, f (α + β) = f α + f β := fun α hα β hβ ↦ by
    have hop : complexRLOp1D a T haT (f (α + β)) = complexRLOp1D a T haT (f α + f β) := by
      rw [hadd α hα β hβ, ← complexRLOp1D_add haT (hf_nn α hα) (hf_nn β hβ)]
    exact complexRLOp1D_injective_nonneg haT (hf_nn (α + β) (add_pos hα hβ))
      (add_nonneg (hf_nn α hα) (hf_nn β hβ)) hop
  exact fun α hα ↦ eq_id_of_cauchy_Ioi_of_nonneg_of_map_one hf_nn hf_add hf1 hα

/-! ### Aczél–Erdős Non-Existence of a Positive Hamel Basis -/

/-- Aczél–Erdős corollary: there is no family of positive real numbers $(b_i)_{i \in \iota}$ such
that every positive real number $x > 0$ has a unique finite linear combination
$x = \sum_{i} c_i b_i$ with nonnegative rational coefficients $c_i \in \mathbb{Q}_{\ge 0}$. -/
theorem no_positive_hamel_basis_Ioi {ι : Type*} (b : ι → ℝ) (hb : ∀ i, 0 < b i) :
    ¬ ∀ x : ℝ, 0 < x →
      ∃! c : ι →₀ ℚ, (∀ i, 0 ≤ c i) ∧ x = ∑ i ∈ c.support, (c i : ℝ) * b i := by
  classical
  intro hbasis
  by_cases hsub : Subsingleton ι
  · by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      obtain ⟨c, ⟨-, hpi⟩, -⟩ := hbasis (Real.pi * b i₀) (mul_pos Real.pi_pos (hb i₀))
      have hsum : (∑ i ∈ c.support, (c i : ℝ) * b i) = (c i₀ : ℝ) * b i₀ := by
        by_cases hmem : i₀ ∈ c.support
        · have hsupp : c.support = {i₀} := by
            ext j
            simp [hsub.elim j i₀, hmem]
          rw [hsupp, Finset.sum_singleton]
        · have hzero : c i₀ = 0 := Finsupp.notMem_support_iff.mp hmem
          have hsupp : c.support = ∅ := by
            ext j
            simp [hsub.elim j i₀, hmem]
          rw [hsupp, Finset.sum_empty, hzero, Rat.cast_zero, zero_mul]
      rw [hsum] at hpi
      have hpi_rat : (c i₀ : ℝ) = Real.pi := mul_right_cancel₀ (hb i₀).ne' hpi.symm
      exact irrational_pi ⟨c i₀, hpi_rat⟩
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      obtain ⟨c, ⟨-, h1⟩, -⟩ := hbasis 1 zero_lt_one
      have hsupp : c.support = ∅ := Finset.eq_empty_of_isEmpty _
      rw [hsupp, Finset.sum_empty] at h1
      norm_num at h1
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    let coord : ∀ x : ℝ, 0 < x → ι →₀ ℚ := fun x hx ↦ (hbasis x hx).choose
    have hcoord_nn : ∀ {x : ℝ} (hx : 0 < x) (k : ι), 0 ≤ coord x hx k := fun hx ↦
      (hbasis _ hx).choose_spec.1.1
    have hcoord_sum : ∀ {x : ℝ} (hx : 0 < x),
        x = ∑ k ∈ (coord x hx).support, (coord x hx k : ℝ) * b k := fun hx ↦
      (hbasis _ hx).choose_spec.1.2
    have hcoord_uniq : ∀ {x : ℝ} (hx : 0 < x) (c : ι →₀ ℚ),
        (∀ k, 0 ≤ c k) → (x = ∑ k ∈ c.support, (c k : ℝ) * b k) → c = coord x hx :=
      fun hx c hnn hsum ↦ (hbasis _ hx).choose_spec.2 c ⟨hnn, hsum⟩
    have hcoord_add : ∀ {x y : ℝ} (hx : 0 < x) (hy : 0 < y),
        coord (x + y) (add_pos hx hy) = coord x hx + coord y hy := fun {x y} hx hy ↦ by
      symm
      refine hcoord_uniq (add_pos hx hy) (coord x hx + coord y hy)
        (fun k ↦ add_nonneg (hcoord_nn hx k) (hcoord_nn hy k)) ?_
      have hsum_add :
          (∑ k ∈ (coord x hx + coord y hy).support,
              (((coord x hx + coord y hy) k : ℚ) : ℝ) * b k) =
            (∑ k ∈ (coord x hx).support, (coord x hx k : ℝ) * b k) +
              ∑ k ∈ (coord y hy).support, (coord y hy k : ℝ) * b k := by
        simpa [Finsupp.sum] using
          (Finsupp.sum_add_index' (f := coord x hx) (g := coord y hy)
            (h := fun k (q : ℚ) ↦ (q : ℝ) * b k)
            (fun k ↦ by simp)
            (fun k q₁ q₂ ↦ by push_cast; ring))
      rw [hsum_add, ← hcoord_sum hx, ← hcoord_sum hy]
    have hcoord_basis : ∀ k : ι, coord (b k) (hb k) = Finsupp.single k (1 : ℚ) := fun k ↦ by
      symm
      refine hcoord_uniq (hb k) (Finsupp.single k 1)
        (fun m ↦ by
          by_cases hm : m = k
          · subst hm; simp
          · simp [Finsupp.single_eq_of_ne hm]) ?_
      simp
    let f : ℝ → ℝ := fun α ↦
      if hα : 0 < α then (coord (α * b i) (mul_pos hα (hb i)) i : ℝ) else 0
    have hf_nn : ∀ α > 0, 0 ≤ f α := fun α hα ↦ by
      simp only [f, dite_eq_left hα]
      exact Rat.cast_nonneg.mpr (hcoord_nn (mul_pos hα (hb i)) i)
    have hf_1 : f 1 = 1 := by
      simp only [f, dite_eq_left zero_lt_one, one_mul, hcoord_basis i, Finsupp.single_eq_same,
        Rat.cast_one]
    have hf_add : ∀ α > 0, ∀ β > 0, f (α + β) = f α + f β := fun α hα β hβ ↦ by
      simp only [f, dite_eq_left (add_pos hα hβ), dite_eq_left hα, dite_eq_left hβ]
      have heq : coord ((α + β) * b i) (mul_pos (add_pos hα hβ) (hb i)) =
          coord (α * b i) (mul_pos hα (hb i)) + coord (β * b i) (mul_pos hβ (hb i)) := by
        have hmul : (α + β) * b i = α * b i + β * b i := add_mul α β (b i)
        simpa [hmul] using hcoord_add (mul_pos hα (hb i)) (mul_pos hβ (hb i))
      rw [heq, Finsupp.add_apply, Rat.cast_add]
    have hf_id : ∀ α > 0, f α = α :=
      theorem_2_4_nonneg_order_reparam zero_lt_one hf_nn
        (by rw [hf_1])
        (fun α hα β hβ ↦ by
          rw [hf_add α hα β hβ, unitalRLOp1D_add zero_lt_one (hf_nn α hα) (hf_nn β hβ)])
    have hpos_ratio : 0 < b j / b i := div_pos (hb j) (hb i)
    have hval := hf_id (b j / b i) hpos_ratio
    have hzero : f (b j / b i) = 0 := by
      simp only [f, dite_eq_left hpos_ratio, div_mul_cancel₀ _ (hb i).ne', hcoord_basis j,
        Finsupp.single_eq_of_ne hij, Rat.cast_zero]
    linarith

end Papers.arxiv_2604_00714
