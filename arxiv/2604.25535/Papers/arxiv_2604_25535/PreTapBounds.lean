module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.PreTapRemoval

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Independence.Integration

/-!
# Pre-TAP Equation Bounds (Lemma 7, Part 1 and Equation (13))

Complete proofs of **Lemma 7, Part 1**: pre-TAP cavity equation bound
$\mathbb{E}[(m_{(A), i} - \mathrm{Tanh}(\sqrt{u} \sum_{k} W_{ik} m_{(A \cup \{i\}), k} +
\sqrt{1 - u}\,\eta_i))^2] \le C / K_n$, together with the $A = \emptyset$ specialization
`lemma_preTAP` and the reduced $u = 1$ specialization `lemma_preTAP_reduced`
(Equation (13)).

## Main declarations

- `Papers.arxiv_2604_25535.lemma_preTAP_cavity`, `lemma_preTAP`: **Lemma 7, Part 1**.
- `Papers.arxiv_2604_25535.lemma_preTAP_reduced`: reduced $u = 1$ cavity pre-TAP bound
  Equation (13).

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`:
  - Section 2.1 (`arxiv.tex`, lines 699--712): Lemma 7.
  - Section 2.3 (`arxiv.tex`, lines 988--996): reduced cavity pre-TAP bound Equation (13).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Section 2B: Pre-TAP equation bounds (Lemma 7, Part 1 and Equation (13)) -/

private lemma nonneg_Icc_of_two_derivs {b : ℝ} (hb : 0 ≤ b) {f f' f'' : ℝ → ℝ}
    (h0 : f 0 = 0) (h0' : f' 0 = 0)
    (hd1 : ∀ z, HasDerivAt f (f' z) z) (hd2 : ∀ z, HasDerivAt f' (f'' z) z)
    (hnn : ∀ z ∈ Set.Icc 0 b, 0 ≤ f'' z) {y : ℝ} (hy : y ∈ Set.Icc 0 b) : 0 ≤ f y := by
  have hf'_mono : MonotoneOn f' (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z _ ↦ (hd2 z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd2 z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by rw [(hd2 z).deriv]; exact hnn z (interior_subset hz))
  have hf_mono : MonotoneOn f (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z _ ↦ (hd1 z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd1 z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [(hd1 z).deriv, ← h0']
        exact hf'_mono ⟨le_rfl, hb⟩ (interior_subset hz) (interior_subset hz).1)
  have hres := hf_mono ⟨le_rfl, hb⟩ hy hy.1
  rwa [h0] at hres

private lemma abs_exp_sub_one_sub_le {x : ℝ} (hx : |x| ≤ 2 * Real.log 2) :
    |Real.exp x - 1 - x| ≤ 2 * x ^ 2 := by
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
  let f : ℝ → ℝ := fun y ↦ 2 * y ^ 2 - (Real.exp y - 1 - y)
  let f' : ℝ → ℝ := fun y ↦ 4 * y - (Real.exp y - 1)
  let f'' : ℝ → ℝ := fun y ↦ 4 - Real.exp y
  have hd1 : ∀ y, HasDerivAt f (f' y) y := fun y ↦
    (((hasDerivAt_pow 2 y).const_mul 2).congr_deriv (by ring)).fun_sub
      (((Real.hasDerivAt_exp y).sub_const 1).fun_sub (hasDerivAt_id y))
  have hd2 : ∀ y, HasDerivAt f' (f'' y) y := fun y ↦
    ((hasDerivAt_id y).const_mul 4).congr_deriv (by ring) |>.fun_sub
      ((Real.hasDerivAt_exp y).sub_const 1)
  have hlog2 : 0 ≤ 2 * Real.log 2 := by positivity [Real.log_nonneg one_le_two]
  have hf''_nn : ∀ y ≤ 2 * Real.log 2, 0 ≤ f'' y := fun y hy ↦ by
    have hexp : Real.exp y ≤ 4 := by
      calc Real.exp y ≤ Real.exp (2 * Real.log 2) := Real.exp_le_exp.mpr hy
        _ = Real.exp ((2 : ℕ) * Real.log 2) := by norm_num
        _ = (Real.exp (Real.log 2)) ^ 2 := Real.exp_nat_mul _ 2
        _ = 4 := by rw [Real.exp_log two_pos]; norm_num
    exact sub_nonneg.mpr hexp
  have hf_ge : 0 ≤ f x := by
    rcases le_total 0 x with hx0 | hx0
    · exact nonneg_Icc_of_two_derivs hlog2 (by simp [f]) (by simp [f']) hd1 hd2
        (fun z hz ↦ hf''_nn z hz.2) ⟨hx0, (abs_le.mp hx).2⟩
    · have hf'_mono : MonotoneOn f' (Set.Iic (2 * Real.log 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Iic _)
          (fun y _ ↦ (hd2 y).continuousAt.continuousWithinAt)
          (fun y _ ↦ (hd2 y).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ by rw [(hd2 y).deriv]; exact hf''_nn y (interior_subset hy))
      have hf_anti : AntitoneOn f (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic _)
          (fun y _ ↦ (hd1 y).continuousAt.continuousWithinAt)
          (fun y _ ↦ (hd1 y).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ by
            rw [(hd1 y).deriv, ← show f' 0 = 0 by simp [f']]
            exact hf'_mono ((interior_subset hy).trans hlog2) hlog2 (interior_subset hy))
      have h0 : f 0 ≤ f x := hf_anti hx0 le_rfl hx0
      simpa [f] using h0
  simpa [f] using hf_ge

private lemma abs_sinh_sub_le_of_abs_le {x : ℝ} (hx : |x| ≤ 4 * Real.log 2) :
    |Real.sinh x - x| ≤ 5 * x ^ 2 := by
  have hpos : ∀ y : ℝ, 0 ≤ y → y ≤ 4 * Real.log 2 → |Real.sinh y - y| ≤ 5 * y ^ 2 := by
    intro y hy0 hy4
    have hge : 0 ≤ Real.sinh y - y := by
      have hg_d : ∀ z : ℝ, HasDerivAt (fun w ↦ Real.sinh w - w) (Real.cosh z - 1) z :=
        fun z ↦ (Real.hasDerivAt_sinh z).fun_sub (hasDerivAt_id' z)
      have hg_mono : MonotoneOn (fun z : ℝ ↦ Real.sinh z - z) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici _)
          (fun z _ ↦ (hg_d z).continuousAt.continuousWithinAt)
          (fun z _ ↦ (hg_d z).differentiableAt.differentiableWithinAt)
          (fun z _ ↦ by rw [(hg_d z).deriv]; exact sub_nonneg.mpr (Real.one_le_cosh z))
      simpa using hg_mono le_rfl hy0 hy0
    rw [abs_of_nonneg hge]
    let f : ℝ → ℝ := fun z ↦ 5 * z ^ 2 - (Real.sinh z - z)
    let f' : ℝ → ℝ := fun z ↦ 10 * z - (Real.cosh z - 1)
    let f'' : ℝ → ℝ := fun z ↦ 10 - Real.sinh z
    have hlog4 : 0 ≤ 4 * Real.log 2 := by positivity [Real.log_nonneg one_le_two]
    have h0 : 0 ≤ f y := nonneg_Icc_of_two_derivs hlog4 (by simp) (by simp)
      (fun z ↦ (((hasDerivAt_pow 2 z).const_mul 5).congr_deriv (by ring)).fun_sub
        ((Real.hasDerivAt_sinh z).fun_sub (hasDerivAt_id' z)))
      (fun z ↦ ((hasDerivAt_id' z).const_mul 10).fun_sub
        ((Real.hasDerivAt_cosh z).sub_const 1))
      (fun z hz ↦ by
        have hexp : Real.exp z ≤ 16 := by
          calc Real.exp z ≤ Real.exp (4 * Real.log 2) := Real.exp_le_exp.mpr hz.2
            _ = Real.exp ((4 : ℕ) * Real.log 2) := by norm_num
            _ = (Real.exp (Real.log 2)) ^ 4 := Real.exp_nat_mul _ 4
            _ = 16 := by rw [Real.exp_log two_pos]; norm_num
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-z)])
      ⟨hy0, hy4⟩
    simpa [f] using h0
  rcases le_total 0 x with hx0 | hx0
  · exact hpos x hx0 (abs_le.mp hx).2
  · have h := hpos (-x) (neg_nonneg.mpr hx0) (by linarith [(abs_le.mp hx).1])
    have hodd : |Real.sinh x - x| = |Real.sinh (-x) - (-x)| := by
      rw [Real.sinh_neg, ← abs_neg]; congr 1; ring
    rw [hodd]; simpa [neg_sq] using h

private lemma integrable_finite_prob {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) : Integrable f μ :=
  integrableOn_univ.mp (IntegrableOn.of_finite Set.finite_univ)

private lemma interpCavityMag_eq_div_sinh_cosh {n : ℕ} (u : ℝ) {A : Finset (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (h : ℝ) (η : Fin n → ℝ)
    {i : Fin n} (hi : i ∉ A) :
    let B := insert i A
    let μB := reducedGibbsMeasure u B W h η
    let z : (ComplIdx B → Bool) → ℝ := fun σ' ↦ h + Real.sqrt (1 - u) * η i +
      Real.sqrt u * ∑ k : ComplIdx B, W i k.1 * isingSpin (σ' k)
    interpCavityMag u A W h η i =
      (∫ σ', Real.sinh (z σ') ∂μB) / (∫ σ', Real.cosh (z σ') ∂μB) := by
  intro B μB z
  rw [interpCavityMag_eq_reduced u W h η hi, reducedGibbsMeasure_def, ← isingExpect_def,
    isingExpect_eq_fintype_sum]
  let J := Real.sqrt u • zeroRowsCols A W
  let b : Fin n → ℝ := fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else η r)
  let τ : Fin n → Bool := fun _ ↦ false
  have hJ_symm : J.IsSymm := (zeroRowsCols_isSymm A hW).smul (Real.sqrt u)
  have hJA : submatrixCompl A J = reducedCoupling u A W := by
    ext r s; simp [submatrixCompl_apply, reducedCoupling_apply, J, zeroRowsCols_apply, r.2, s.2]
  have hbA : condField A J b τ = reducedField u A h η := by
    ext r; simp only [condField_apply, reducedField_apply, b, r.2, ↓reduceIte]
    rw [Finset.sum_eq_zero fun a ha ↦ by simp [J, zeroRowsCols_apply, ha], add_zero]
  have hJB : submatrixCompl B J = reducedCoupling u B W := by
    ext r s
    have hrA : r.1 ∉ A := fun h ↦ r.2 (Finset.mem_insert_of_mem h)
    have hsA : s.1 ∉ A := fun h ↦ s.2 (Finset.mem_insert_of_mem h)
    simp [submatrixCompl_apply, reducedCoupling_apply, J, zeroRowsCols_apply, hrA, hsA]
  have hbB : ∀ (s₀ : Bool) (r : ComplIdx B),
      condField B J b (Function.update τ i s₀) r =
        reducedField u B h η r + Real.sqrt u * W i r.1 * isingSpin s₀ := by
    intro s₀ r; have hrA : r.1 ∉ A := fun h ↦ r.2 (Finset.mem_insert_of_mem h)
    simp only [condField_apply, reducedField_apply, B, Finset.sum_insert hi, Function.update_self,
      b, hrA, ↓reduceIte]
    have hA0 : ∑ a ∈ A, J r.1 a * isingSpin (Function.update τ i s₀ a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [J, zeroRowsCols_apply, ha]
    have hJri : J r.1 i = Real.sqrt u * W i r.1 := by
      simp [J, zeroRowsCols_apply, hrA, hi, hW.apply r.1 i]
    rw [hA0, add_zero, hJri]
  have hbi : condField A J b τ ⟨i, hi⟩ = h + Real.sqrt (1 - u) * η i := by
    simp only [condField_apply, b, hi, ↓reduceIte]
    rw [Finset.sum_eq_zero fun a ha ↦ by simp [J, zeroRowsCols_apply, ha], add_zero]
  let e := splitComplIdxEquiv hi
  let c₀ : ℝ := Real.exp ((1 / 2 : ℝ) * J i i)
  let wB (σ' : ComplIdx B → Bool) : ℝ :=
    isingBoltzmannWeight 1 (reducedCoupling u B W) (reducedField u B h η) σ'
  have hw_split : ∀ (s₀ : Bool) (σ' : ComplIdx B → Bool),
      isingBoltzmannWeight 1 (reducedCoupling u A W) (reducedField u A h η)
          (e.symm (s₀, σ')) = c₀ * (wB σ' * Real.exp (isingSpin s₀ * z σ')) := by
    intro s₀ σ'
    rw [← hJA, ← hbA, boltzmannWeight_split_spin hJ_symm b τ hi s₀ σ', hJB, hbi]
    have hboltz : isingBoltzmannWeight 1 (reducedCoupling u B W)
          (condField B J b (Function.update τ i s₀)) σ' =
        wB σ' * Real.exp (isingSpin s₀ *
          (Real.sqrt u * ∑ r : ComplIdx B, W i r.1 * isingSpin (σ' r))) := by
      simp only [wB, isingBoltzmannWeight_def, isingHamiltonian_def, ← Real.exp_add]
      congr 1; simp_rw [hbB s₀, add_mul, Finset.sum_add_distrib]
      have hlin : ∑ r : ComplIdx B, Real.sqrt u * W i r.1 * isingSpin s₀ * isingSpin (σ' r) =
          isingSpin s₀ * (Real.sqrt u * ∑ r : ComplIdx B, W i r.1 * isingSpin (σ' r)) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hlin]; ring
    rw [hboltz, Real.exp_add]; dsimp only [c₀, z]
    calc Real.exp ((1 / 2 : ℝ) * J i i) *
            Real.exp ((h + Real.sqrt (1 - u) * η i) * isingSpin s₀) *
            (wB σ' * Real.exp (isingSpin s₀ *
              (Real.sqrt u * ∑ k : ComplIdx B, W i k.1 * isingSpin (σ' k))))
        = Real.exp ((1 / 2 : ℝ) * J i i) * (wB σ' *
            (Real.exp (isingSpin s₀ * (h + Real.sqrt (1 - u) * η i)) *
              Real.exp (isingSpin s₀ *
                (Real.sqrt u * ∑ k : ComplIdx B, W i k.1 * isingSpin (σ' k))))) := by
          rw [mul_comm (h + Real.sqrt (1 - u) * η i)]; ring
      _ = Real.exp ((1 / 2 : ℝ) * J i i) * (wB σ' * Real.exp (isingSpin s₀ * z σ')) := by
          rw [← Real.exp_add]; congr 3; dsimp only [z]; ring
  have hnum : (∑ σ : ComplIdx A → Bool,
        isingBoltzmannWeight 1 (reducedCoupling u A W) (reducedField u A h η) σ *
          isingSpin (σ ⟨i, hi⟩)) =
      (2 * c₀) * ∑ σ' : ComplIdx B → Bool, wB σ' * Real.sinh (z σ') := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only [e]
    simp_rw [splitComplIdxEquiv_symm_same hi]
    change (∑ σ', isingBoltzmannWeight 1 (reducedCoupling u A W) (reducedField u A h η)
        (e.symm (true, σ')) * isingSpin true) +
      (∑ σ', isingBoltzmannWeight 1 (reducedCoupling u A W) (reducedField u A h η)
        (e.symm (false, σ')) * isingSpin false) = _
    simp_rw [hw_split, isingSpin_true, isingSpin_false, one_mul, neg_one_mul, mul_neg, mul_one,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∑ σ' : ComplIdx B → Bool, (wB σ' * Real.exp (z σ') - wB σ' * Real.exp (-z σ')) =
        2 * ∑ σ' : ComplIdx B → Bool, wB σ' * Real.sinh (z σ') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ' _ ↦ ?_; rw [Real.sinh_eq]; ring
    rw [hterm]; ring
  have hden : (∑ σ : ComplIdx A → Bool,
        isingBoltzmannWeight 1 (reducedCoupling u A W) (reducedField u A h η) σ) =
      (2 * c₀) * ∑ σ' : ComplIdx B → Bool, wB σ' * Real.cosh (z σ') := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [hw_split, isingSpin_true, isingSpin_false, one_mul, neg_one_mul, ← Finset.mul_sum,
      ← mul_add, ← Finset.sum_add_distrib]
    have hterm : ∑ σ' : ComplIdx B → Bool, (wB σ' * Real.exp (z σ') + wB σ' * Real.exp (-z σ')) =
        2 * ∑ σ' : ComplIdx B → Bool, wB σ' * Real.cosh (z σ') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ' _ ↦ ?_; rw [Real.cosh_eq]; ring
    rw [hterm]; ring
  have hZB_pos : 0 < ∑ σ' : ComplIdx B → Bool, wB σ' :=
    Finset.sum_pos (fun σ' _ ↦ isingBoltzmannWeight_pos _ _ _ _) Finset.univ_nonempty
  have h2c : (2 * c₀) ≠ 0 := by positivity
  rw [hnum, hden, mul_div_mul_left _ _ h2c,
    ← div_div_div_cancel_right₀ hZB_pos.ne' (∑ σ', wB σ' * Real.sinh (z σ'))
      (∑ σ', wB σ' * Real.cosh (z σ')),
    ← isingExpect_eq_fintype_sum, ← isingExpect_eq_fintype_sum, isingExpect_def, isingExpect_def,
    ← reducedGibbsMeasure_def]

private lemma sq_sub_skTanh_le_sq_integral_sinh {n : ℕ} (u : ℝ) {A : Finset (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (h : ℝ) (η : Fin n → ℝ)
    {i : Fin n} (hi : i ∉ A) :
    let B := insert i A
    let μB := reducedGibbsMeasure u B W h η
    let Δ : (ComplIdx B → Bool) → ℝ := fun σ' ↦
      Real.sqrt u * ∑ k : ComplIdx B, W i k.1 * (isingSpin (σ' k) - interpCavityMag u B W h η k.1)
    (interpCavityMag u A W h η i -
      skTanh h (Real.sqrt u * ∑ k : Fin n, W i k * interpCavityMag u B W h η k +
        Real.sqrt (1 - u) * η i)) ^ 2 ≤ (∫ σ', Real.sinh (Δ σ') ∂μB) ^ 2 := by
  intro B μB Δ
  have hsplit := interpCavityMag_eq_div_sinh_cosh u hW h η hi
  dsimp only [B, μB] at hsplit
  let z : (ComplIdx B → Bool) → ℝ := fun σ' ↦
    h + Real.sqrt (1 - u) * η i + Real.sqrt u * ∑ k : ComplIdx B, W i k.1 * isingSpin (σ' k)
  let z_bar : ℝ := h + Real.sqrt (1 - u) * η i +
    Real.sqrt u * ∑ k : ComplIdx B, W i k.1 * interpCavityMag u B W h η k.1
  have hsum_eq : ∑ k : Fin n, W i k * interpCavityMag u B W h η k =
      ∑ k : ComplIdx B, W i k.1 * interpCavityMag u B W h η k.1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k : Fin n ↦ k ∉ B)]
    have hzero : ∑ k : {k : Fin n // ¬ k ∉ B}, W i k.1 * interpCavityMag u B W h η k.1 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [interpCavityMag_of_mem u W h η (Decidable.not_not.mp k.2), mul_zero]
    rw [hzero, add_zero]
  have htanh : skTanh h (Real.sqrt u * ∑ k : Fin n, W i k * interpCavityMag u B W h η k +
        Real.sqrt (1 - u) * η i) = Real.tanh z_bar := by
    rw [skTanh_apply, hsum_eq]; congr 1; ring
  rw [hsplit, htanh, Real.tanh_eq_sinh_div_cosh]
  have hcosh_ge : 1 ≤ ∫ σ', Real.cosh (z σ') ∂μB :=
    (show (1 : ℝ) = ∫ _σ', (1 : ℝ) ∂μB by simp).trans_le
      (integral_mono (integrable_const 1) (integrable_finite_prob μB _)
        fun σ' ↦ Real.one_le_cosh (z σ'))
  have hden_ge : 1 ≤ (∫ σ', Real.cosh (z σ') ∂μB) * Real.cosh z_bar :=
    one_le_mul_of_one_le_of_one_le hcosh_ge (Real.one_le_cosh z_bar)
  have hden_pos : 0 < (∫ σ', Real.cosh (z σ') ∂μB) * Real.cosh z_bar := by linarith
  have hdiff : (∫ σ', Real.sinh (z σ') ∂μB) / (∫ σ', Real.cosh (z σ') ∂μB) -
        Real.sinh z_bar / Real.cosh z_bar =
      (∫ σ', Real.sinh (Δ σ') ∂μB) / ((∫ σ', Real.cosh (z σ') ∂μB) * Real.cosh z_bar) := by
    rw [div_sub_div _ _ (by linarith) (Real.cosh_pos z_bar).ne']
    congr 1
    have hΔ_eq : ∀ σ', z σ' - z_bar = Δ σ' := fun σ' ↦ by
      dsimp only [z, z_bar, Δ]
      have hsub : (h + Real.sqrt (1 - u) * η i +
            Real.sqrt u * ∑ k : ComplIdx B, W i k.1 * isingSpin (σ' k)) -
          (h + Real.sqrt (1 - u) * η i +
            Real.sqrt u * ∑ k : ComplIdx B, W i k.1 * interpCavityMag u B W h η k.1) =
          Real.sqrt u * ((∑ k : ComplIdx B, W i k.1 * isingSpin (σ' k)) -
            ∑ k : ComplIdx B, W i k.1 * interpCavityMag u B W h η k.1) := by ring
      rw [hsub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [← hΔ_eq, Real.sinh_sub]
    rw [integral_sub ((integrable_finite_prob μB _).mul_const _)
      ((integrable_finite_prob μB _).mul_const _), integral_mul_const, integral_mul_const]
  rw [hdiff, ← sq_abs ((∫ σ', Real.sinh (Δ σ') ∂μB) / _), ← sq_abs (∫ σ', Real.sinh (Δ σ') ∂μB)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [abs_div, abs_of_pos hden_pos]
  exact div_le_self (abs_nonneg _) hden_ge

private lemma integrable_pi_gaussianReal_exp_sum {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ Real.exp (∑ k, d k * g k))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hind : iIndepFun (fun k (g : ι → ℝ) ↦ Real.exp (d k * g k)) μ :=
    (iIndepFun_pi (fun _ : ι ↦ aemeasurable_id)).comp (fun k x ↦ Real.exp (d k * x))
      fun k ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hfactor : ∀ k : ι, Integrable (fun g : ι → ℝ ↦ Real.exp (d k * g k)) μ := fun k ↦
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
      (integrable_exp_mul_gaussianReal (d k))
  have hmeas : ∀ k : ι, Measurable (fun g : ι → ℝ ↦ Real.exp (d k * g k)) := fun k ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      (measurable_pi_apply k)
  have hprod : ∀ s : Finset ι, Integrable (fun g : ι → ℝ ↦ ∏ k ∈ s, Real.exp (d k * g k)) μ := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih =>
        have ih' : Integrable (∏ k ∈ s, fun g : ι → ℝ ↦ Real.exp (d k * g k)) μ := by
          convert ih using 1; ext g; simp [Finset.prod_apply]
        convert (hind.indepFun_finsetProd_of_notMem hmeas hj).symm.integrable_mul
          (hfactor j) ih' using 1
        ext g
        simp only [Pi.mul_apply, Finset.prod_apply, Finset.prod_cons]
  simp_rw [Real.exp_sum]; exact hprod Finset.univ

private lemma integral_pi_gaussianReal_exp_sum {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    ∫ g : ι → ℝ, Real.exp (∑ k, d k * g k) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      Real.exp ((∑ k, d k ^ 2) / 2) := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hind : iIndepFun (fun k (g : ι → ℝ) ↦ Real.exp (d k * g k)) μ :=
    (iIndepFun_pi (fun _ : ι ↦ aemeasurable_id)).comp (fun k x ↦ Real.exp (d k * x))
      fun k ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hae : ∀ k : ι, AEStronglyMeasurable (fun g : ι → ℝ ↦ Real.exp (d k * g k)) μ := fun k ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      (measurable_pi_apply k)).aestronglyMeasurable
  simp_rw [Real.exp_sum]
  rw [hind.integral_fun_prod_eq_prod_integral hae]
  have h1d : ∀ k : ι, μ[fun g ↦ Real.exp (d k * g k)] = Real.exp (d k ^ 2 / 2) := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k
    have hae_k : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (d k * x))
        (Measure.map (fun x : ι → ℝ ↦ x k) μ) :=
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
    have hmap := integral_map (φ := fun x : ι → ℝ ↦ x k) (f := fun x : ℝ ↦ Real.exp (d k * x))
      (measurable_pi_apply k).aemeasurable hae_k
    have hmap_eq : Measure.map (fun x : ι → ℝ ↦ x k) μ = gaussianReal 0 1 := hmp.map_eq
    change ∫ g, Real.exp (d k * g k) ∂μ = _
    rw [← hmap, hmap_eq]
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) (d k)
  simp_rw [h1d, ← Real.exp_sum, ← Finset.sum_div]

private lemma sinh_mul_sinh_eq {ι : Type*} [Fintype ι] (a b g : ι → ℝ) :
    Real.sinh (∑ k, a k * g k) * Real.sinh (∑ k, b k * g k) =
      (1 / 4 : ℝ) * (Real.exp (∑ k, (a k + b k) * g k) - Real.exp (∑ k, (a k - b k) * g k) -
        Real.exp (∑ k, (-a k + b k) * g k) + Real.exp (∑ k, (-a k - b k) * g k)) := by
  simp_rw [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  rw [Real.sinh_eq, Real.sinh_eq, Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_sub,
    Real.exp_neg, Real.exp_neg]
  ring

private lemma integrable_pi_gaussianReal_sinh_mul_sinh {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ Real.sinh (∑ k, a k * g k) * Real.sinh (∑ k, b k * g k))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  simp_rw [sinh_mul_sinh_eq]
  have i1 := integrable_pi_gaussianReal_exp_sum (fun k ↦ a k + b k)
  have i2 := integrable_pi_gaussianReal_exp_sum (fun k ↦ a k - b k)
  have i3 := integrable_pi_gaussianReal_exp_sum (fun k ↦ -a k + b k)
  have i4 := integrable_pi_gaussianReal_exp_sum (fun k ↦ -a k - b k)
  have i12 : Integrable (fun g ↦ Real.exp (∑ k, (a k + b k) * g k) -
      Real.exp (∑ k, (a k - b k) * g k)) (Measure.pi fun _ ↦ gaussianReal 0 1) := i1.sub i2
  have i123 : Integrable (fun g ↦ Real.exp (∑ k, (a k + b k) * g k) -
      Real.exp (∑ k, (a k - b k) * g k) - Real.exp (∑ k, (-a k + b k) * g k))
      (Measure.pi fun _ ↦ gaussianReal 0 1) := i12.sub i3
  exact (i123.fun_add i4).const_mul _

private lemma integral_pi_gaussianReal_sinh_mul_sinh {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∫ g : ι → ℝ, Real.sinh (∑ k, a k * g k) * Real.sinh (∑ k, b k * g k)
      ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      Real.exp (((∑ k, a k ^ 2) + ∑ k, b k ^ 2) / 2) * Real.sinh (∑ k, a k * b k) := by
  simp_rw [sinh_mul_sinh_eq]; rw [integral_const_mul]
  have i1 := integrable_pi_gaussianReal_exp_sum (fun k ↦ a k + b k)
  have i2 := integrable_pi_gaussianReal_exp_sum (fun k ↦ a k - b k)
  have i3 := integrable_pi_gaussianReal_exp_sum (fun k ↦ -a k + b k)
  have i4 := integrable_pi_gaussianReal_exp_sum (fun k ↦ -a k - b k)
  have i12 : Integrable (fun g ↦ Real.exp (∑ k, (a k + b k) * g k) -
      Real.exp (∑ k, (a k - b k) * g k)) (Measure.pi fun _ ↦ gaussianReal 0 1) := i1.sub i2
  have i123 : Integrable (fun g ↦ Real.exp (∑ k, (a k + b k) * g k) -
      Real.exp (∑ k, (a k - b k) * g k) - Real.exp (∑ k, (-a k + b k) * g k))
      (Measure.pi fun _ ↦ gaussianReal 0 1) := i12.sub i3
  rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2,
    integral_pi_gaussianReal_exp_sum, integral_pi_gaussianReal_exp_sum,
    integral_pi_gaussianReal_exp_sum, integral_pi_gaussianReal_exp_sum]
  let v := ((∑ k, a k ^ 2) + ∑ k, b k ^ 2) / 2
  let c := ∑ k, a k * b k
  have hs1 : (∑ k, (a k + b k) ^ 2) / 2 = v + c := by
    have : ∑ k, (a k + b k) ^ 2 = (∑ k, a k ^ 2) + (∑ k, b k ^ 2) + 2 * ∑ k, a k * b k := by
      simp_rw [show ∀ k, (a k + b k) ^ 2 = a k ^ 2 + b k ^ 2 + 2 * (a k * b k) from fun k ↦ by
        ring, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [this]; dsimp [v, c]; ring
  have hs2 : (∑ k, (a k - b k) ^ 2) / 2 = v - c := by
    have : ∑ k, (a k - b k) ^ 2 = (∑ k, a k ^ 2) + (∑ k, b k ^ 2) - 2 * ∑ k, a k * b k := by
      simp_rw [show ∀ k, (a k - b k) ^ 2 = a k ^ 2 + b k ^ 2 - 2 * (a k * b k) from fun k ↦ by
        ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [this]; dsimp [v, c]; ring
  have hs3 : (∑ k, (-a k + b k) ^ 2) / 2 = v - c := by
    have : ∑ k, (-a k + b k) ^ 2 = (∑ k, a k ^ 2) + (∑ k, b k ^ 2) - 2 * ∑ k, a k * b k := by
      simp_rw [show ∀ k, (-a k + b k) ^ 2 = a k ^ 2 + b k ^ 2 - 2 * (a k * b k) from fun k ↦ by
        ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [this]; dsimp [v, c]; ring
  have hs4 : (∑ k, (-a k - b k) ^ 2) / 2 = v + c := by
    have : ∑ k, (-a k - b k) ^ 2 = (∑ k, a k ^ 2) + (∑ k, b k ^ 2) + 2 * ∑ k, a k * b k := by
      simp_rw [show ∀ k, (-a k - b k) ^ 2 = a k ^ 2 + b k ^ 2 + 2 * (a k * b k) from fun k ↦ by
        ring, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [this]; dsimp [v, c]; ring
  rw [hs1, hs2, hs3, hs4, Real.exp_add, Real.exp_sub, Real.sinh_eq]
  change (1 / 4 : ℝ) * _ = Real.exp v * ((Real.exp c - Real.exp (-c)) / 2)
  rw [Real.exp_neg]; field_simp [(Real.exp_pos c).ne']; ring

private lemma preTAP_gibbs_moment_bound {n : ℕ} (B : Finset (Fin n)) (i : Fin n)
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (η₀ : Fin n → ℝ) (u t : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (hS₀ : IsVarianceProfile S₀) (hrow : ∑ k : ComplIdx B, t * S₀ i k.1 ≤ Real.log 2) :
    let μB := reducedGibbsMeasure u B W₀ h η₀
    let mB (k : ComplIdx B) : ℝ := interpCavityMag u B W₀ h η₀ k.1
    let covB (k l : ComplIdx B) : ℝ := interpCavitySpinCov u B W₀ h η₀ k.1 l.1
    let v (σ : ComplIdx B → Bool) : ℝ :=
      ∑ k : ComplIdx B, (u * t * S₀ i k.1) * (isingSpin (σ k) - mB k) ^ 2
    let c (σ₁ σ₂ : ComplIdx B → Bool) : ℝ :=
      ∑ k : ComplIdx B, (u * t * S₀ i k.1) * (isingSpin (σ₁ k) - mB k) * (isingSpin (σ₂ k) - mB k)
    ∫ σ₁, ∫ σ₂, Real.exp ((v σ₁ + v σ₂) / 2) * Real.sinh (c σ₁ σ₂) ∂μB ∂μB ≤
      173 * ∑ k : ComplIdx B, ∑ l : ComplIdx B, t ^ 2 * S₀ i k.1 * S₀ i l.1 * covB k l ^ 2 := by
  intro μB mB covB v c
  have hwt_nn : ∀ k : ComplIdx B, 0 ≤ u * t * S₀ i k.1 := fun k ↦
    mul_nonneg (mul_nonneg hu.1 ht) (hS₀.nonneg i k.1)
  have hwt_sum : ∑ k : ComplIdx B, u * t * S₀ i k.1 ≤ Real.log 2 :=
    (Finset.sum_le_sum fun k _ ↦ by
      rw [mul_assoc]; exact mul_le_of_le_one_left (mul_nonneg ht (hS₀.nonneg i k.1)) hu.2).trans
      hrow
  have hdiff_bdd : ∀ (σ : ComplIdx B → Bool) (k : ComplIdx B), |isingSpin (σ k) - mB k| ≤ 2 :=
    fun σ k ↦ (abs_sub _ _).trans (by
      rw [abs_isingSpin]; linarith [abs_interpCavityMag_le_one u B W₀ h η₀ k.1])
  have hv_le : ∀ σ, v σ ≤ 4 * Real.log 2 := fun σ ↦ by
    calc v σ ≤ ∑ k : ComplIdx B, (u * t * S₀ i k.1) * 4 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (by
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hdiff_bdd σ k) 2).trans (by norm_num))
            (hwt_nn k)
      _ = 4 * ∑ k : ComplIdx B, u * t * S₀ i k.1 := by rw [← Finset.sum_mul]; ring
      _ ≤ 4 * Real.log 2 := by linarith
  have hc_le : ∀ σ₁ σ₂, |c σ₁ σ₂| ≤ 4 * Real.log 2 := fun σ₁ σ₂ ↦ by
    calc |c σ₁ σ₂| ≤ ∑ k : ComplIdx B,
            |(u * t * S₀ i k.1) * (isingSpin (σ₁ k) - mB k) * (isingSpin (σ₂ k) - mB k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : ComplIdx B, (u * t * S₀ i k.1) * 4 := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hwt_nn k)]
          have h1 := hdiff_bdd σ₁ k; have h2 := hdiff_bdd σ₂ k
          have h12 : |isingSpin (σ₁ k) - mB k| * |isingSpin (σ₂ k) - mB k| ≤ 4 :=
            (mul_le_mul h1 h2 (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h12 (hwt_nn k)
      _ = 4 * ∑ k : ComplIdx B, u * t * S₀ i k.1 := by rw [← Finset.sum_mul]; ring
      _ ≤ 4 * Real.log 2 := by linarith
  have hcov_int : ∀ k l : ComplIdx B,
      ∫ σ, (isingSpin (σ k) - mB k) * (isingSpin (σ l) - mB l) ∂μB = covB k l := by
    intro k l
    have hmk : mB k = ∫ σ, isingSpin (σ k) ∂μB := interpCavityMag_eq_reduced u W₀ h η₀ k.2
    have hml : mB l = ∫ σ, isingSpin (σ l) ∂μB := interpCavityMag_eq_reduced u W₀ h η₀ l.2
    have hcov_eq : covB k l = (∫ σ, isingSpin (σ k) * isingSpin (σ l) ∂μB) - mB k * mB l := by
      dsimp only [covB, mB]
      rw [interpCavitySpinCov_eq_reduced u W₀ h η₀ k.2 l.2, isingSpinCov_singleton_eq,
        isingExpect_def, isingExpect_def, isingExpect_def, ← reducedGibbsMeasure_def, ← hmk, ← hml]
    rw [hcov_eq]
    have hexp : (fun σ : ComplIdx B → Bool ↦
          (isingSpin (σ k) - mB k) * (isingSpin (σ l) - mB l)) =
        fun σ ↦ isingSpin (σ k) * isingSpin (σ l) - mB k * isingSpin (σ l) -
          mB l * isingSpin (σ k) + mB k * mB l := by ext σ; ring
    rw [hexp, integral_add (integrable_finite_prob μB _) (integrable_const _),
      integral_sub (integrable_finite_prob μB _) (integrable_finite_prob μB _),
      integral_sub (integrable_finite_prob μB _) (integrable_finite_prob μB _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, ← hmk, ← hml]
    ring
  let Q : ℝ := ∑ k : ComplIdx B, ∑ l : ComplIdx B, t ^ 2 * S₀ i k.1 * S₀ i l.1 * covB k l ^ 2
  have hu2 : u * u ≤ 1 := (mul_le_mul hu.2 hu.2 hu.1 zero_le_one).trans_eq (one_mul 1)
  have hQ_dom : ∀ k l : ComplIdx B, (u * t * S₀ i k.1) * (u * t * S₀ i l.1) * covB k l ^ 2 ≤
      t ^ 2 * S₀ i k.1 * S₀ i l.1 * covB k l ^ 2 := fun k l ↦ by
    rw [show (u * t * S₀ i k.1) * (u * t * S₀ i l.1) =
        (u * u) * (t ^ 2 * S₀ i k.1 * S₀ i l.1) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg (sq_nonneg t) (hS₀.nonneg i k.1)) (hS₀.nonneg i l.1)) hu2)
      (sq_nonneg _)
  have hcsq_bound : ∫ σ₁, ∫ σ₂, c σ₁ σ₂ ^ 2 ∂μB ∂μB ≤ Q := by
    have hpt_sq : ∀ σ₁ σ₂ : ComplIdx B → Bool, c σ₁ σ₂ ^ 2 = ∑ k : ComplIdx B, ∑ l : ComplIdx B,
        (u * t * S₀ i k.1) * (u * t * S₀ i l.1) *
          ((isingSpin (σ₁ k) - mB k) * (isingSpin (σ₁ l) - mB l)) *
          ((isingSpin (σ₂ k) - mB k) * (isingSpin (σ₂ l) - mB l)) := fun σ₁ σ₂ ↦ by
      simp only [c, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hpt_sq]
    have hint₂ : ∀ σ₁ : ComplIdx B → Bool,
        (∫ σ₂, (∑ k : ComplIdx B, ∑ l : ComplIdx B, (u * t * S₀ i k.1) * (u * t * S₀ i l.1) *
            ((isingSpin (σ₁ k) - mB k) * (isingSpin (σ₁ l) - mB l)) *
            ((isingSpin (σ₂ k) - mB k) * (isingSpin (σ₂ l) - mB l))) ∂μB) =
          ∑ k : ComplIdx B, ∑ l : ComplIdx B, (u * t * S₀ i k.1) * (u * t * S₀ i l.1) *
            ((isingSpin (σ₁ k) - mB k) * (isingSpin (σ₁ l) - mB l)) * covB k l := fun σ₁ ↦ by
      rw [integral_sum_finset _ fun k _ ↦ integrable_finite_prob μB _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_sum_finset _ fun l _ ↦ integrable_finite_prob μB _]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, hcov_int k l]
    simp_rw [hint₂]
    rw [integral_sum_finset _ fun k _ ↦ integrable_finite_prob μB _]
    calc ∑ k : ComplIdx B, ∫ σ₁, (∑ l : ComplIdx B, (u * t * S₀ i k.1) * (u * t * S₀ i l.1) *
            ((isingSpin (σ₁ k) - mB k) * (isingSpin (σ₁ l) - mB l)) * covB k l) ∂μB
        = ∑ k : ComplIdx B, ∑ l : ComplIdx B,
            (u * t * S₀ i k.1) * (u * t * S₀ i l.1) * covB k l ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_sum_finset _ fun l _ ↦ integrable_finite_prob μB _]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hrew : (fun σ₁ : ComplIdx B → Bool ↦ (u * t * S₀ i k.1) * (u * t * S₀ i l.1) *
                ((isingSpin (σ₁ k) - mB k) * (isingSpin (σ₁ l) - mB l)) * covB k l) =
              fun σ₁ ↦ ((u * t * S₀ i k.1) * (u * t * S₀ i l.1) * covB k l) *
                ((isingSpin (σ₁ k) - mB k) * (isingSpin (σ₁ l) - mB l)) := by ext σ₁; ring
          rw [hrew, integral_const_mul, hcov_int k l]; ring
      _ ≤ Q := Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hQ_dom k l
  have hrem_bound : ∫ σ₁, ∫ σ₂,
        Real.exp ((v σ₁ + v σ₂) / 2) * (Real.sinh (c σ₁ σ₂) - c σ₁ σ₂) ∂μB ∂μB ≤ 80 * Q := by
    have hexp16 : ∀ σ₁ σ₂, Real.exp ((v σ₁ + v σ₂) / 2) ≤ 16 := fun σ₁ σ₂ ↦ by
      calc Real.exp ((v σ₁ + v σ₂) / 2)
          ≤ Real.exp (4 * Real.log 2) := Real.exp_le_exp.mpr (by linarith [hv_le σ₁, hv_le σ₂])
        _ = Real.exp ((4 : ℕ) * Real.log 2) := by norm_num
        _ = (Real.exp (Real.log 2)) ^ 4 := Real.exp_nat_mul _ 4
        _ = 16 := by rw [Real.exp_log two_pos]; norm_num
    have hpt_rem : ∀ σ₁ σ₂,
        Real.exp ((v σ₁ + v σ₂) / 2) * (Real.sinh (c σ₁ σ₂) - c σ₁ σ₂) ≤ 80 * c σ₁ σ₂ ^ 2 :=
      fun σ₁ σ₂ ↦ (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans
        ((mul_le_mul (hexp16 σ₁ σ₂) (abs_sinh_sub_le_of_abs_le (hc_le σ₁ σ₂))
          (abs_nonneg _) (by positivity)).trans_eq (by ring))
    calc ∫ σ₁, ∫ σ₂, Real.exp ((v σ₁ + v σ₂) / 2) * (Real.sinh (c σ₁ σ₂) - c σ₁ σ₂) ∂μB ∂μB
        ≤ ∫ σ₁, ∫ σ₂, 80 * c σ₁ σ₂ ^ 2 ∂μB ∂μB :=
          integral_mono (integrable_finite_prob μB _) (integrable_finite_prob μB _) fun σ₁ ↦
            integral_mono (integrable_finite_prob μB _) (integrable_finite_prob μB _) (hpt_rem σ₁)
      _ = 80 * ∫ σ₁, ∫ σ₂, c σ₁ σ₂ ^ 2 ∂μB ∂μB := by simp_rw [integral_const_mul]
      _ ≤ 80 * Q := mul_le_mul_of_nonneg_left hcsq_bound (by positivity)
  have hlin_bound : ∫ σ₁, ∫ σ₂, Real.exp ((v σ₁ + v σ₂) / 2) * c σ₁ σ₂ ∂μB ∂μB ≤ 93 * Q := by
    let v_bar : ℝ := ∑ l : ComplIdx B, (u * t * S₀ i l.1) * (1 - mB l ^ 2)
    let Y₁ (σ : ComplIdx B → Bool) : ℝ :=
      -∑ l : ComplIdx B, (u * t * S₀ i l.1) * mB l * (isingSpin (σ l) - mB l)
    have hv_eq : ∀ σ, v σ / 2 = v_bar / 2 + Y₁ σ := fun σ ↦ by
      dsimp only [v, v_bar, Y₁]
      have hterm : ∀ l : ComplIdx B, (u * t * S₀ i l.1) * (isingSpin (σ l) - mB l) ^ 2 =
          (u * t * S₀ i l.1) * (1 - mB l ^ 2) +
            2 * (-((u * t * S₀ i l.1) * mB l * (isingSpin (σ l) - mB l))) := fun l ↦ by
        have hs := isingSpin_sq (σ l)
        calc (u * t * S₀ i l.1) * (isingSpin (σ l) - mB l) ^ 2
            = (u * t * S₀ i l.1) * (isingSpin (σ l) ^ 2 + mB l ^ 2 -
                2 * mB l * isingSpin (σ l)) := by ring
          _ = (u * t * S₀ i l.1) * (1 + mB l ^ 2 - 2 * mB l * isingSpin (σ l)) := by rw [hs]
          _ = _ := by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_neg_distrib]; ring
    have hv_bar_le : v_bar ≤ Real.log 2 :=
      (Finset.sum_le_sum fun l _ ↦ mul_le_of_le_one_right (hwt_nn l)
        (by nlinarith [sq_nonneg (mB l)])).trans hwt_sum
    have hexp_vbar : Real.exp v_bar ≤ 2 :=
      (Real.exp_le_exp.mpr hv_bar_le).trans_eq (Real.exp_log two_pos)
    have hY_le : ∀ σ, |Y₁ σ| ≤ 2 * Real.log 2 := fun σ ↦ by
      dsimp only [Y₁]; rw [abs_neg]
      calc |∑ l : ComplIdx B, (u * t * S₀ i l.1) * mB l * (isingSpin (σ l) - mB l)|
          ≤ ∑ l : ComplIdx B, |(u * t * S₀ i l.1) * mB l * (isingSpin (σ l) - mB l)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : ComplIdx B, (u * t * S₀ i l.1) * 2 := Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (hwt_nn l)]
            have hm : |mB l| ≤ 1 := abs_interpCavityMag_le_one u B W₀ h η₀ l.1
            have hd := hdiff_bdd σ l
            have h12 : |mB l| * |isingSpin (σ l) - mB l| ≤ 2 :=
              (mul_le_mul hm hd (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left h12 (hwt_nn l)
        _ = 2 * ∑ l : ComplIdx B, u * t * S₀ i l.1 := by rw [← Finset.sum_mul]; ring
        _ ≤ 2 * Real.log 2 := by linarith
    have hlin_sep : ∫ σ₁, ∫ σ₂, Real.exp ((v σ₁ + v σ₂) / 2) * c σ₁ σ₂ ∂μB ∂μB =
        ∑ k : ComplIdx B, (u * t * S₀ i k.1) *
          (∫ σ, Real.exp (v σ / 2) * (isingSpin (σ k) - mB k) ∂μB) ^ 2 := by
      have hexp_c : ∀ σ₁ σ₂ : ComplIdx B → Bool, Real.exp ((v σ₁ + v σ₂) / 2) * c σ₁ σ₂ =
          ∑ k : ComplIdx B, (u * t * S₀ i k.1) *
            ((Real.exp (v σ₁ / 2) * (isingSpin (σ₁ k) - mB k)) *
              (Real.exp (v σ₂ / 2) * (isingSpin (σ₂ k) - mB k))) := fun σ₁ σ₂ ↦ by
        simp only [c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [add_div, Real.exp_add]; ring
      simp_rw [hexp_c]
      have hint₂ : ∀ σ₁ : ComplIdx B → Bool,
          (∫ σ₂, (∑ k : ComplIdx B, (u * t * S₀ i k.1) *
              ((Real.exp (v σ₁ / 2) * (isingSpin (σ₁ k) - mB k)) *
                (Real.exp (v σ₂ / 2) * (isingSpin (σ₂ k) - mB k)))) ∂μB) =
            ∑ k : ComplIdx B, ((u * t * S₀ i k.1) * (Real.exp (v σ₁ / 2) *
              (isingSpin (σ₁ k) - mB k))) *
              ∫ σ₂, Real.exp (v σ₂ / 2) * (isingSpin (σ₂ k) - mB k) ∂μB := fun σ₁ ↦ by
        rw [integral_sum_finset _ fun k _ ↦ integrable_finite_prob μB _]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrew : (fun σ₂ ↦ (u * t * S₀ i k.1) *
              ((Real.exp (v σ₁ / 2) * (isingSpin (σ₁ k) - mB k)) *
                (Real.exp (v σ₂ / 2) * (isingSpin (σ₂ k) - mB k)))) =
            fun σ₂ ↦ ((u * t * S₀ i k.1) * (Real.exp (v σ₁ / 2) * (isingSpin (σ₁ k) - mB k))) *
              (Real.exp (v σ₂ / 2) * (isingSpin (σ₂ k) - mB k)) := by ext σ₂; ring
        rw [hrew, integral_const_mul]
      simp_rw [hint₂]
      rw [integral_sum_finset _ fun k _ ↦ integrable_finite_prob μB _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrew : (fun σ₁ ↦ ((u * t * S₀ i k.1) * (Real.exp (v σ₁ / 2) *
            (isingSpin (σ₁ k) - mB k))) *
            ∫ σ₂, Real.exp (v σ₂ / 2) * (isingSpin (σ₂ k) - mB k) ∂μB) =
          fun σ₁ ↦ ((u * t * S₀ i k.1) * ∫ σ₂, Real.exp (v σ₂ / 2) *
            (isingSpin (σ₂ k) - mB k) ∂μB) *
            (Real.exp (v σ₁ / 2) * (isingSpin (σ₁ k) - mB k)) := by ext σ₁; ring
      rw [hrew, integral_const_mul]; ring
    let R_exp (σ : ComplIdx B → Bool) : ℝ := Real.exp (Y₁ σ) - 1 - Y₁ σ
    have hYsq_int : ∫ σ, Y₁ σ ^ 2 ∂μB = ∑ l : ComplIdx B, ∑ r : ComplIdx B,
        (u * t * S₀ i l.1) * (u * t * S₀ i r.1) * mB l * mB r * covB l r := by
      have hpt : ∀ σ, Y₁ σ ^ 2 = ∑ l : ComplIdx B, ∑ r : ComplIdx B,
          ((u * t * S₀ i l.1) * (u * t * S₀ i r.1) * mB l * mB r) *
            ((isingSpin (σ l) - mB l) * (isingSpin (σ r) - mB r)) := fun σ ↦ by
        dsimp only [Y₁]; rw [neg_sq, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      simp_rw [hpt]
      rw [integral_sum_finset _ fun l _ ↦ integrable_finite_prob μB _]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_sum_finset _ fun r _ ↦ integrable_finite_prob μB _]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [integral_const_mul, hcov_int l r]
    have hYsq_sq : (∫ σ, Y₁ σ ^ 2 ∂μB) ^ 2 ≤ (Real.log 2) ^ 2 * Q := by
      rw [hYsq_int]
      let f_cs (p : ComplIdx B × ComplIdx B) : ℝ :=
        Real.sqrt (u * t * S₀ i p.1.1 * (u * t * S₀ i p.2.1)) * (mB p.1 * mB p.2)
      let g_cs (p : ComplIdx B × ComplIdx B) : ℝ :=
        Real.sqrt (u * t * S₀ i p.1.1 * (u * t * S₀ i p.2.1)) * covB p.1 p.2
      have hsum_pair : (∑ l : ComplIdx B, ∑ r : ComplIdx B,
            (u * t * S₀ i l.1) * (u * t * S₀ i r.1) * mB l * mB r * covB l r) =
          ∑ p : ComplIdx B × ComplIdx B, f_cs p * g_cs p := by
        rw [← Finset.sum_product']; refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [f_cs, g_cs]
        have hnn := mul_nonneg (hwt_nn p.1) (hwt_nn p.2)
        rw [show f_cs p * g_cs p = (Real.sqrt (u * t * S₀ i p.1.1 * (u * t * S₀ i p.2.1)) *
            Real.sqrt (u * t * S₀ i p.1.1 * (u * t * S₀ i p.2.1))) * (mB p.1 * mB p.2 *
            covB p.1 p.2) by dsimp [f_cs, g_cs]; ring, Real.mul_self_sqrt hnn]; ring
      rw [hsum_pair]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (ComplIdx B × ComplIdx B)) f_cs g_cs
      have hf_le : ∑ p : ComplIdx B × ComplIdx B, f_cs p ^ 2 ≤ (Real.log 2) ^ 2 := by
        calc ∑ p : ComplIdx B × ComplIdx B, f_cs p ^ 2
            ≤ ∑ p : ComplIdx B × ComplIdx B, u * t * S₀ i p.1.1 * (u * t * S₀ i p.2.1) :=
              Finset.sum_le_sum fun p _ ↦ by
                dsimp only [f_cs]
                rw [mul_pow, Real.sq_sqrt (mul_nonneg (hwt_nn p.1) (hwt_nn p.2))]
                have hm1 := abs_interpCavityMag_le_one u B W₀ h η₀ p.1.1
                have hm2 := abs_interpCavityMag_le_one u B W₀ h η₀ p.2.1
                have hm_sq : (mB p.1 * mB p.2) ^ 2 ≤ 1 := by
                  rw [mul_pow]; exact (mul_le_mul (by nlinarith [abs_le.mp hm1])
                    (by nlinarith [abs_le.mp hm2]) (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
                exact mul_le_of_le_one_right (mul_nonneg (hwt_nn p.1) (hwt_nn p.2)) hm_sq
          _ = (∑ l : ComplIdx B, u * t * S₀ i l.1) * (∑ r : ComplIdx B, u * t * S₀ i r.1) := by
              rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
          _ ≤ Real.log 2 * Real.log 2 := mul_le_mul hwt_sum hwt_sum
              (Finset.sum_nonneg fun r _ ↦ hwt_nn r) (Real.log_nonneg one_le_two)
          _ = (Real.log 2) ^ 2 := by ring
      have hg_le : ∑ p : ComplIdx B × ComplIdx B, g_cs p ^ 2 ≤ Q := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
        dsimp only [g_cs]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (hwt_nn l) (hwt_nn r))]
        exact hQ_dom l r
      exact hcs.trans (mul_le_mul hf_le hg_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity))
    have hk_term_bound : ∀ k : ComplIdx B,
        (∫ σ, Real.exp (v σ / 2) * (isingSpin (σ k) - mB k) ∂μB) ^ 2 ≤
          4 * Real.log 2 * (∑ l : ComplIdx B, u * t * S₀ i l.1 * covB k l ^ 2) +
            64 * (Real.log 2) ^ 2 * Q := fun k ↦ by
      have hdecomp : ∫ σ, Real.exp (v σ / 2) * (isingSpin (σ k) - mB k) ∂μB =
          Real.exp (v_bar / 2) * ((∫ σ, Y₁ σ * (isingSpin (σ k) - mB k) ∂μB) +
            (∫ σ, R_exp σ * (isingSpin (σ k) - mB k) ∂μB)) := by
        have hexp_pt : ∀ σ, Real.exp (v σ / 2) * (isingSpin (σ k) - mB k) =
            Real.exp (v_bar / 2) * ((isingSpin (σ k) - mB k) +
              Y₁ σ * (isingSpin (σ k) - mB k) + R_exp σ * (isingSpin (σ k) - mB k)) := fun σ ↦ by
          rw [hv_eq σ, Real.exp_add]; dsimp [R_exp]; ring
        simp_rw [hexp_pt]
        rw [integral_const_mul, integral_add (integrable_finite_prob μB _)
            (integrable_finite_prob μB _),
          integral_add (integrable_finite_prob μB _) (integrable_finite_prob μB _)]
        have hzero : ∫ σ, (isingSpin (σ k) - mB k) ∂μB = 0 := by
          rw [integral_sub (integrable_finite_prob μB _) (integrable_const _),
            integral_const, probReal_univ, one_smul, ← interpCavityMag_eq_reduced u W₀ h η₀ k.2,
            sub_self]
        rw [hzero, zero_add]
      have hY_cov : ∫ σ, Y₁ σ * (isingSpin (σ k) - mB k) ∂μB =
          -∑ l : ComplIdx B, (u * t * S₀ i l.1) * mB l * covB k l := by
        have hpt : ∀ σ, Y₁ σ * (isingSpin (σ k) - mB k) = -∑ l : ComplIdx B,
            ((u * t * S₀ i l.1) * mB l) *
              ((isingSpin (σ k) - mB k) * (isingSpin (σ l) - mB l)) := fun σ ↦ by
          dsimp only [Y₁]; rw [neg_mul, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
        simp_rw [hpt, integral_neg, integral_sum_finset _ fun l _ ↦ integrable_finite_prob μB _]
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [integral_const_mul, hcov_int k l, mul_assoc]
      have hY_cs : (∫ σ, Y₁ σ * (isingSpin (σ k) - mB k) ∂μB) ^ 2 ≤
          Real.log 2 * ∑ l : ComplIdx B, u * t * S₀ i l.1 * covB k l ^ 2 := by
        rw [hY_cov, neg_sq]
        let f₁ (l : ComplIdx B) : ℝ := Real.sqrt (u * t * S₀ i l.1) * mB l
        let g₁ (l : ComplIdx B) : ℝ := Real.sqrt (u * t * S₀ i l.1) * covB k l
        have hfg : ∑ l : ComplIdx B, (u * t * S₀ i l.1) * mB l * covB k l =
            ∑ l : ComplIdx B, f₁ l * g₁ l := Finset.sum_congr rfl fun l _ ↦ by
          dsimp only [f₁, g₁]
          rw [show f₁ l * g₁ l = (Real.sqrt (u * t * S₀ i l.1) * Real.sqrt (u * t * S₀ i l.1)) *
              (mB l * covB k l) by dsimp [f₁, g₁]; ring, Real.mul_self_sqrt (hwt_nn l)]; ring
        rw [hfg]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f₁ g₁
        have hf₁ : ∑ l : ComplIdx B, f₁ l ^ 2 ≤ Real.log 2 :=
          (Finset.sum_le_sum fun l _ ↦ by
            dsimp only [f₁]; rw [mul_pow, Real.sq_sqrt (hwt_nn l)]
            exact mul_le_of_le_one_right (hwt_nn l)
              (by nlinarith [abs_le.mp (abs_interpCavityMag_le_one u B W₀ h η₀ l.1)])).trans
            hwt_sum
        have hg₁ : ∑ l : ComplIdx B, g₁ l ^ 2 = ∑ l : ComplIdx B, u * t * S₀ i l.1 * covB k l ^ 2 :=
          Finset.sum_congr rfl fun l _ ↦ by dsimp only [g₁]; rw [mul_pow, Real.sq_sqrt (hwt_nn l)]
        rw [hg₁] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right hf₁
          (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hwt_nn l) (sq_nonneg _)))
      have hR_cs : (∫ σ, R_exp σ * (isingSpin (σ k) - mB k) ∂μB) ^ 2 ≤
          16 * (Real.log 2) ^ 2 * Q := by
        have habs : |∫ σ, R_exp σ * (isingSpin (σ k) - mB k) ∂μB| ≤ 4 * ∫ σ, Y₁ σ ^ 2 ∂μB := by
          calc |∫ σ, R_exp σ * (isingSpin (σ k) - mB k) ∂μB|
              ≤ ∫ σ, |R_exp σ * (isingSpin (σ k) - mB k)| ∂μB := abs_integral_le_integral_abs
            _ ≤ ∫ σ, 4 * Y₁ σ ^ 2 ∂μB := integral_mono (integrable_finite_prob μB _)
                (integrable_finite_prob μB _) fun σ ↦ by
                rw [abs_mul]; exact (mul_le_mul (abs_exp_sub_one_sub_le (hY_le σ))
                  (hdiff_bdd σ k) (abs_nonneg _) (by positivity)).trans_eq (by ring)
            _ = 4 * ∫ σ, Y₁ σ ^ 2 ∂μB := integral_const_mul 4 _
        rw [← sq_abs]
        calc |∫ σ, R_exp σ * (isingSpin (σ k) - mB k) ∂μB| ^ 2
            ≤ (4 * ∫ σ, Y₁ σ ^ 2 ∂μB) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 16 * (∫ σ, Y₁ σ ^ 2 ∂μB) ^ 2 := by ring
          _ ≤ 16 * ((Real.log 2) ^ 2 * Q) := mul_le_mul_of_nonneg_left hYsq_sq (by positivity)
          _ = _ := by ring
      have hexp_sq : Real.exp (v_bar / 2) ^ 2 ≤ 2 := by
        calc Real.exp (v_bar / 2) ^ 2
            = Real.exp ((2 : ℕ) * (v_bar / 2)) := (Real.exp_nat_mul _ 2).symm
          _ = Real.exp v_bar := by congr 1; push_cast; ring
          _ ≤ 2 := hexp_vbar
      have hsum_sq : ((∫ σ, Y₁ σ * (isingSpin (σ k) - mB k) ∂μB) +
            (∫ σ, R_exp σ * (isingSpin (σ k) - mB k) ∂μB)) ^ 2 ≤
          2 * (∫ σ, Y₁ σ * (isingSpin (σ k) - mB k) ∂μB) ^ 2 +
            2 * (∫ σ, R_exp σ * (isingSpin (σ k) - mB k) ∂μB) ^ 2 := by
        nlinarith [sq_nonneg ((∫ σ, Y₁ σ * (isingSpin (σ k) - mB k) ∂μB) -
          (∫ σ, R_exp σ * (isingSpin (σ k) - mB k) ∂μB))]
      rw [hdecomp, mul_pow]
      calc Real.exp (v_bar / 2) ^ 2 * ((∫ σ, Y₁ σ * (isingSpin (σ k) - mB k) ∂μB) +
              (∫ σ, R_exp σ * (isingSpin (σ k) - mB k) ∂μB)) ^ 2
          ≤ 2 * (2 * (∫ σ, Y₁ σ * (isingSpin (σ k) - mB k) ∂μB) ^ 2 +
              2 * (∫ σ, R_exp σ * (isingSpin (σ k) - mB k) ∂μB) ^ 2) :=
            mul_le_mul hexp_sq hsum_sq (sq_nonneg _) (by positivity)
        _ ≤ 2 * (2 * (Real.log 2 * ∑ l : ComplIdx B, u * t * S₀ i l.1 * covB k l ^ 2) +
              2 * (16 * (Real.log 2) ^ 2 * Q)) := by gcongr
        _ = _ := by ring
    rw [hlin_sep]
    have hlog_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hlog3 : (Real.log 2) ^ 3 ≤ 1 := pow_le_one₀ hlog_nn hlog_le
    calc ∑ k : ComplIdx B, (u * t * S₀ i k.1) *
            (∫ σ, Real.exp (v σ / 2) * (isingSpin (σ k) - mB k) ∂μB) ^ 2
        ≤ ∑ k : ComplIdx B, (u * t * S₀ i k.1) *
            (4 * Real.log 2 * (∑ l : ComplIdx B, u * t * S₀ i l.1 * covB k l ^ 2) +
              64 * (Real.log 2) ^ 2 * Q) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hk_term_bound k) (hwt_nn k)
      _ = 4 * Real.log 2 * (∑ k : ComplIdx B, ∑ l : ComplIdx B,
            (u * t * S₀ i k.1) * (u * t * S₀ i l.1) * covB k l ^ 2) +
          64 * (Real.log 2) ^ 2 * Q * ∑ k : ComplIdx B, u * t * S₀ i k.1 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          · simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
          · rw [mul_comm]
      _ ≤ 4 * Real.log 2 * Q + 64 * (Real.log 2) ^ 2 * Q * Real.log 2 := by
          have hq1 : ∑ k : ComplIdx B, ∑ l : ComplIdx B,
              (u * t * S₀ i k.1) * (u * t * S₀ i l.1) * covB k l ^ 2 ≤ Q :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hQ_dom k l
          have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) (hS₀.nonneg i k.1))
              (hS₀.nonneg i l.1)) (sq_nonneg _)
          gcongr
      _ ≤ 93 * Q := by
          have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) (hS₀.nonneg i k.1))
              (hS₀.nonneg i l.1)) (sq_nonneg _)
          have hrew : 4 * Real.log 2 * Q + 64 * (Real.log 2) ^ 2 * Q * Real.log 2 =
              (4 * Real.log 2 + 64 * (Real.log 2) ^ 3) * Q := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (by linarith) hQ_nn
  have hsplit_int : ∫ σ₁, ∫ σ₂, Real.exp ((v σ₁ + v σ₂) / 2) * Real.sinh (c σ₁ σ₂) ∂μB ∂μB =
      (∫ σ₁, ∫ σ₂, Real.exp ((v σ₁ + v σ₂) / 2) * c σ₁ σ₂ ∂μB ∂μB) +
        (∫ σ₁, ∫ σ₂,
          Real.exp ((v σ₁ + v σ₂) / 2) * (Real.sinh (c σ₁ σ₂) - c σ₁ σ₂) ∂μB ∂μB) := by
    simp_rw [show ∀ σ₁ σ₂, Real.exp ((v σ₁ + v σ₂) / 2) * Real.sinh (c σ₁ σ₂) =
        Real.exp ((v σ₁ + v σ₂) / 2) * c σ₁ σ₂ +
          Real.exp ((v σ₁ + v σ₂) / 2) * (Real.sinh (c σ₁ σ₂) - c σ₁ σ₂) from fun _ _ ↦ by ring,
      integral_add (integrable_finite_prob μB _) (integrable_finite_prob μB _)]
  rw [hsplit_int]; linarith

/-- **Lemma 7, Part 1** (cavity form, `arxiv.tex`, lines 699--706):
under Assumptions 1 and 2 (including $t = 0$), there exists $C > 0$
depending only on $\boldsymbol{C}_s$, $\boldsymbol{C}_{\mathrm{row}}$, and $t$ such that for all
$n > 0$, $u \in [0, 1]$, $q \in \mathbb{R}_+^n$, $(W, \eta)$ satisfying `IsInterpolatedSKField`,
$A \subseteq [n]$, and $i \notin A$,
$\mathbb{E}[(m_{(A), i} - \mathrm{Tanh}(\sqrt{u}\sum_{k} W_{ik} m_{(A \cup \{i\}), k} +
\sqrt{1 - u}\,\eta_i))^2] \le C / K_n$. -/
theorem lemma_preTAP_cavity {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η)
      (A : Finset (Fin n)) {i : Fin n} (_hi : i ∉ A),
      ∫ ω, (interpCavityMag u A (W ω) h (η ω) i -
        skTanh h (Real.sqrt u * ∑ k : Fin n, W ω i k *
          interpCavityMag u (insert i A) (W ω) h (η ω) k +
          Real.sqrt (1 - u) * η ω i)) ^ 2 ∂P ≤ C / K n := by
  classical
  let C_var := (6 * Cs * t + 1) / (2 - Real.exp (t * cRow S))
  have hexp_lt_two : Real.exp (t * cRow S) < 2 :=
    (Real.exp_lt_exp.mpr ht.mul_cRow_lt).trans_eq (Real.exp_log two_pos)
  have hC_var_pos : 0 < C_var :=
    div_pos (by nlinarith [hK.cs_pos, ht.nonneg]) (sub_pos.mpr hexp_lt_two)
  let C_pre : ℝ := 173 * (4 * t * Cs + C_var)
  have hC_pre_pos : 0 < C_pre := by
    have hnn : 0 ≤ 4 * t * Cs := mul_nonneg (mul_nonneg (by positivity) ht.nonneg) hK.cs_pos.le
    nlinarith
  refine ⟨C_pre, hC_pre_pos, fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI A {i} hi ↦ ?_⟩
  have hS_vp := hK.isVarianceProfile hn
  let F : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → ℝ := fun W₀ η₀ ↦
    (interpCavityMag u A W₀ h η₀ i -
      skTanh h (Real.sqrt u * ∑ k : Fin n, W₀ i k * interpCavityMag u (insert i A) W₀ h η₀ k +
        Real.sqrt (1 - u) * η₀ i)) ^ 2
  have hF_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F p.1 p.2 := by
    have hsum : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
        ∑ k : Fin n, p.1 i k * interpCavityMag u (insert i A) p.1 h p.2 k :=
      continuous_sum_finset Finset.univ fun k _ ↦
        (show Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ p.1 i k from
          (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)).mul
          (continuous_interpCavityMag_pair u (insert i A) h k)
    have harg : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
        Real.sqrt u * (∑ k : Fin n, p.1 i k * interpCavityMag u (insert i A) p.1 h p.2 k) +
          Real.sqrt (1 - u) * p.2 i :=
      (continuous_const.mul hsum).add
        (continuous_const.mul ((continuous_apply i).comp continuous_snd))
    exact ((continuous_interpCavityMag_pair u A h i).sub ((continuous_skTanh h).comp harg)).pow 2
  have hF_bdd : ∀ W₀ η₀, |F W₀ η₀| ≤ 4 := fun W₀ η₀ ↦ by
    dsimp only [F]; rw [abs_pow]
    have hsub : |interpCavityMag u A W₀ h η₀ i -
        skTanh h (Real.sqrt u * (∑ k : Fin n, W₀ i k *
          interpCavityMag u (insert i A) W₀ h η₀ k) + Real.sqrt (1 - u) * η₀ i)| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      linarith [abs_interpCavityMag_le_one u A W₀ h η₀ i,
        abs_skTanh_le_one h (Real.sqrt u * (∑ k : Fin n, W₀ i k *
          interpCavityMag u (insert i A) W₀ h η₀ k) + Real.sqrt (1 - u) * η₀ i)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans (by norm_num)
  refine integral_canonical_le_of_interpolated ht.nonneg hS_vp hq hI hF_cont hF_bdd (fun ξ ↦ ?_)
  let B := insert i A
  have hiB : i ∈ B := Finset.mem_insert_self i A
  let η₀ := canonicalSKField q ξ
  let hki (k : ComplIdx B) : k.1 ≠ i := fun h ↦ k.2 (Finset.mem_insert.mpr (Or.inl h))
  let rowMap (k : ComplIdx B) : UpperTriIdx n := upperIdxPair (hki k)
  have hrow_inj : Function.Injective rowMap := fun k₁ k₂ h ↦ by
    rcases (upperIdxPair_eq_iff (hki k₁) (hki k₂)).mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact Subtype.ext h'
    · exact False.elim (hki k₁ h')
  let p_row (r : UpperTriIdx n) : Prop := r ∈ Set.range rowMap
  let eB_raw := Equiv.ofInjective rowMap hrow_inj
  let eB : ComplIdx B ≃ {r : UpperTriIdx n // p_row r} :=
    { toFun := fun k ↦ ⟨rowMap k, ⟨k, rfl⟩⟩
      invFun := fun r ↦ eB_raw.symm ⟨r.1, r.2⟩
      left_inv := fun k ↦ eB_raw.left_inv k
      right_inv := fun r ↦ Subtype.ext (congrArg Subtype.val (eB_raw.right_inv ⟨r.1, r.2⟩)) }
  let μ₁ : Measure (ComplIdx B → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μ₂ : Measure ({r : UpperTriIdx n // ¬ p_row r} → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UpperTriIdx n ↦ ℝ) p_row
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : {r : UpperTriIdx n // p_row r} ↦ ℝ) eB
  let e_full := e₁.trans (e₂.symm.prodCongr (MeasurableEquiv.refl _))
  have hmp_split : MeasurePreserving e₁ (stdUpperGaussianMeasure n)
      ((Measure.pi fun _ : {r : UpperTriIdx n // p_row r} ↦ gaussianReal 0 1).prod μ₂) := by
    rw [stdUpperGaussianMeasure_def]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : UpperTriIdx n ↦ gaussianReal 0 1) p_row
  have hmp_full : MeasurePreserving e_full (stdUpperGaussianMeasure n) (μ₁.prod μ₂) :=
    ((measurePreserving_piCongrLeft (fun _ : {r : UpperTriIdx n // p_row r} ↦ gaussianReal 0 1)
      eB).symm e₂ |>.prod (MeasurePreserving.id μ₂)).comp hmp_split
  let g_comb (g₁ : ComplIdx B → ℝ) (g₂ : {r : UpperTriIdx n // ¬ p_row r} → ℝ) :
      UpperTriIdx n → ℝ := e_full.symm (g₁, g₂)
  have hg_row : ∀ g₁ g₂ (k : ComplIdx B), g_comb g₁ g₂ (rowMap k) = g₁ k := fun g₁ g₂ k ↦ by
    have hmem : p_row (rowMap k) := ⟨k, rfl⟩
    have heq : (⟨rowMap k, hmem⟩ : {r : UpperTriIdx n // p_row r}) = eB k := rfl
    change (e₁.symm (e₂ g₁, g₂)) (rowMap k) = g₁ k
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    dsimp only
    split_ifs
    rw [heq]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) eB g₁ k
  have hg_not_row : ∀ g₁ g₂ {a c : Fin n} (ha : a ∉ B) (hc : c ∉ B) (hac : a ≠ c),
      g_comb g₁ g₂ (upperIdxPair hac) = g_comb 0 g₂ (upperIdxPair hac) := by
    intro g₁ g₂ a c ha hc hac
    have hnot : ¬ p_row (upperIdxPair hac) := by
      rintro ⟨k, hk⟩
      rcases (upperIdxPair_eq_iff (hki k) hac).mp hk with ⟨_, hci⟩ | ⟨_, hai⟩
      · exact hc (hci ▸ hiB)
      · exact ha (hai ▸ hiB)
    change (e₁.symm (e₂ g₁, g₂)) (upperIdxPair hac) = (e₁.symm (e₂ 0, g₂)) (upperIdxPair hac)
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    dsimp only
    split_ifs
    rfl
  have hW_compl : ∀ g₁ g₂, reducedCoupling u B (canonicalSKMatrix t (S n) (g_comb g₁ g₂)) =
      reducedCoupling u B (canonicalSKMatrix t (S n) (g_comb 0 g₂)) := fun g₁ g₂ ↦ by
    ext r s; simp only [reducedCoupling_apply]
    rcases eq_or_ne r.1 s.1 with heq | hne
    · simp [heq]
    · rw [canonicalSKMatrix_apply_ne t hS_vp.isSymm _ hne,
        canonicalSKMatrix_apply_ne t hS_vp.isSymm _ hne, hg_not_row g₁ g₂ r.2 s.2 hne]
  have hμB_eq : ∀ g₁ g₂, reducedGibbsMeasure u B (canonicalSKMatrix t (S n) (g_comb g₁ g₂)) h η₀ =
      reducedGibbsMeasure u B (canonicalSKMatrix t (S n) (g_comb 0 g₂)) h η₀ := fun g₁ g₂ ↦ by
    simp only [reducedGibbsMeasure_def, hW_compl g₁ g₂]
  have hmB_eq : ∀ g₁ g₂ k, interpCavityMag u B (canonicalSKMatrix t (S n) (g_comb g₁ g₂)) h η₀ k =
      interpCavityMag u B (canonicalSKMatrix t (S n) (g_comb 0 g₂)) h η₀ k := fun g₁ g₂ k ↦ by
    by_cases hk : k ∈ B
    · simp [hk]
    · rw [interpCavityMag_eq_reduced u _ h η₀ hk, interpCavityMag_eq_reduced u _ h η₀ hk,
        hμB_eq g₁ g₂]
  have hcovB_eq : ∀ g₁ g₂ (k l : ComplIdx B),
      interpCavitySpinCov u B (canonicalSKMatrix t (S n) (g_comb g₁ g₂)) h η₀ k.1 l.1 =
        interpCavitySpinCov u B (canonicalSKMatrix t (S n) (g_comb 0 g₂)) h η₀ k.1 l.1 :=
    fun g₁ g₂ k l ↦ by
      rw [interpCavitySpinCov_eq_reduced u _ h η₀ k.2 l.2,
        interpCavitySpinCov_eq_reduced u _ h η₀ k.2 l.2, hW_compl g₁ g₂]
  have hF_meas : Measurable fun g : UpperTriIdx n → ℝ ↦ F (canonicalSKMatrix t (S n) g) η₀ :=
    hF_cont.measurable.comp ((measurable_canonicalSKMatrix t (S n)).prodMk measurable_const)
  have hF_int_full : Integrable (fun g ↦ F (canonicalSKMatrix t (S n) g) η₀)
      (stdUpperGaussianMeasure n) := Integrable.of_bound hF_meas.aestronglyMeasurable 4
    (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hF_bdd _ _)
  have hF_int_prod : Integrable
      (fun p : (ComplIdx B → ℝ) × ({r : UpperTriIdx n // ¬ p_row r} → ℝ) ↦
        F (canonicalSKMatrix t (S n) (e_full.symm p)) η₀) (μ₁.prod μ₂) :=
    (hmp_full.symm e_full).integrable_comp_of_integrable hF_int_full
  have hrow_le : ∑ k : ComplIdx B, t * S n i k.1 ≤ Real.log 2 := by
    let emb : ComplIdx B ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    calc ∑ k : ComplIdx B, t * S n i k.1
        = ∑ x ∈ Finset.univ.map emb, t * S n i x :=
          (Finset.sum_map Finset.univ emb (fun x ↦ t * S n i x)).symm
      _ ≤ ∑ x : Fin n, t * S n i x :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg ht.nonneg (hS_vp.nonneg i x)
      _ = t * ∑ x : Fin n, S n i x := (Finset.mul_sum _ _ _).symm
      _ ≤ t * rowSumNorm (S n) :=
          mul_le_mul_of_nonneg_left (sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i) ht.nonneg
      _ ≤ t * cRow S := mul_le_mul_of_nonneg_left (hK.rowSumNorm_le_cRow hn) ht.nonneg
      _ ≤ Real.log 2 := ht.mul_cRow_lt.le
  have hslice_g2 : ∀ g₂ : {r : UpperTriIdx n // ¬ p_row r} → ℝ,
      ∫ g₁, F (canonicalSKMatrix t (S n) (g_comb g₁ g₂)) η₀ ∂μ₁ ≤
        173 * ∑ k : ComplIdx B, ∑ l : ComplIdx B, t ^ 2 * S n i k.1 * S n i l.1 *
          interpCavitySpinCov u B (canonicalSKMatrix t (S n) (g_comb 0 g₂)) h η₀ k.1 l.1 ^ 2 := by
    intro g₂
    let W₀ := canonicalSKMatrix t (S n) (g_comb 0 g₂)
    let μB := reducedGibbsMeasure u B W₀ h η₀
    let mB (k : ComplIdx B) : ℝ := interpCavityMag u B W₀ h η₀ k.1
    let a_fn (σ : ComplIdx B → Bool) (k : ComplIdx B) : ℝ :=
      Real.sqrt (u * t * S n i k.1) * (isingSpin (σ k) - mB k)
    have hpt_g1 : ∀ g₁ : ComplIdx B → ℝ, F (canonicalSKMatrix t (S n) (g_comb g₁ g₂)) η₀ ≤
        (∫ σ : ComplIdx B → Bool, Real.sinh (∑ k : ComplIdx B, a_fn σ k * g₁ k) ∂μB) ^ 2 := by
      intro g₁
      have hsq := sq_sub_skTanh_le_sq_integral_sinh u
        (isSymm_canonicalSKMatrix t (S n) (g_comb g₁ g₂)) h η₀ hi
      refine hsq.trans_eq ?_
      rw [hμB_eq g₁ g₂]; congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ congrArg Real.sinh ?_)
      dsimp only
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hik : i ≠ k.1 := (hki k).symm
      rw [canonicalSKMatrix_apply_ne t hS_vp.isSymm (g_comb g₁ g₂) hik, upperIdxPair_symm (hki k)]
      change Real.sqrt u * (Real.sqrt (t * S n i k.1) * g_comb g₁ g₂ (rowMap k) *
          (isingSpin (σ k) - interpCavityMag u B (canonicalSKMatrix t (S n) (g_comb g₁ g₂))
            h η₀ k.1)) = a_fn σ k * g₁ k
      rw [hg_row g₁ g₂ k, hmB_eq g₁ g₂ k.1]
      dsimp only [a_fn, mB, W₀]
      rw [show Real.sqrt u * (Real.sqrt (t * S n i k.1) * g₁ k *
          (isingSpin (σ k) - interpCavityMag u B W₀ h η₀ k.1)) =
          (Real.sqrt u * Real.sqrt (t * S n i k.1)) *
          (isingSpin (σ k) - interpCavityMag u B W₀ h η₀ k.1) * g₁ k by ring,
        ← Real.sqrt_mul hu.1, ← mul_assoc u t]
    have hsinh_sq : ∀ g₁ : ComplIdx B → ℝ,
        (∫ σ : ComplIdx B → Bool, Real.sinh (∑ k : ComplIdx B, a_fn σ k * g₁ k) ∂μB) ^ 2 =
          ∑ σ₁ : ComplIdx B → Bool, ∑ σ₂ : ComplIdx B → Bool, (μB.real {σ₁} * μB.real {σ₂}) *
            (Real.sinh (∑ k : ComplIdx B, a_fn σ₁ k * g₁ k) *
              Real.sinh (∑ k : ComplIdx B, a_fn σ₂ k * g₁ k)) := fun g₁ ↦ by
      rw [integral_fintype (integrable_finite_prob μB _), sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ₂ _ ↦ by simp only [smul_eq_mul]; ring
    have hF_g1_int : Integrable (fun g₁ ↦ F (canonicalSKMatrix t (S n) (g_comb g₁ g₂)) η₀) μ₁ :=
      Integrable.of_bound ((hF_cont.measurable.comp ((measurable_canonicalSKMatrix t (S n)).comp
        (e_full.symm.measurable.comp (measurable_id.prodMk measurable_const))
        |>.prodMk measurable_const)).aestronglyMeasurable) 4
        (Filter.Eventually.of_forall fun g₁ ↦ by rw [Real.norm_eq_abs]; exact hF_bdd _ _)
    have hRHS_int : Integrable (fun g₁ : ComplIdx B → ℝ ↦
        ∑ σ₁ : ComplIdx B → Bool, ∑ σ₂ : ComplIdx B → Bool, (μB.real {σ₁} * μB.real {σ₂}) *
          (Real.sinh (∑ k : ComplIdx B, a_fn σ₁ k * g₁ k) *
            Real.sinh (∑ k : ComplIdx B, a_fn σ₂ k * g₁ k))) μ₁ :=
      integrable_sum_finset Finset.univ fun σ₁ _ ↦ integrable_sum_finset Finset.univ fun σ₂ _ ↦
        (integrable_pi_gaussianReal_sinh_mul_sinh (a_fn σ₁) (a_fn σ₂)).const_mul _
    calc ∫ g₁, F (canonicalSKMatrix t (S n) (g_comb g₁ g₂)) η₀ ∂μ₁
        ≤ ∫ g₁, (∑ σ₁ : ComplIdx B → Bool, ∑ σ₂ : ComplIdx B → Bool,
              (μB.real {σ₁} * μB.real {σ₂}) * (Real.sinh (∑ k : ComplIdx B, a_fn σ₁ k * g₁ k) *
                Real.sinh (∑ k : ComplIdx B, a_fn σ₂ k * g₁ k))) ∂μ₁ :=
          integral_mono hF_g1_int hRHS_int fun g₁ ↦ by rw [← hsinh_sq g₁]; exact hpt_g1 g₁
      _ = ∑ σ₁ : ComplIdx B → Bool, ∑ σ₂ : ComplIdx B → Bool, (μB.real {σ₁} * μB.real {σ₂}) *
            (Real.exp (((∑ k : ComplIdx B, a_fn σ₁ k ^ 2) + ∑ k : ComplIdx B, a_fn σ₂ k ^ 2) / 2) *
              Real.sinh (∑ k : ComplIdx B, a_fn σ₁ k * a_fn σ₂ k)) := by
          rw [integral_sum_finset Finset.univ fun σ₁ _ ↦
            integrable_sum_finset Finset.univ fun σ₂ _ ↦
              (integrable_pi_gaussianReal_sinh_mul_sinh (a_fn σ₁) (a_fn σ₂)).const_mul _]
          refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
          rw [integral_sum_finset Finset.univ fun σ₂ _ ↦
            (integrable_pi_gaussianReal_sinh_mul_sinh (a_fn σ₁) (a_fn σ₂)).const_mul _]
          exact Finset.sum_congr rfl fun σ₂ _ ↦ by
            rw [integral_const_mul, integral_pi_gaussianReal_sinh_mul_sinh]
      _ = ∫ σ₁, ∫ σ₂, Real.exp (((∑ k : ComplIdx B, a_fn σ₁ k ^ 2) +
            ∑ k : ComplIdx B, a_fn σ₂ k ^ 2) / 2) *
            Real.sinh (∑ k : ComplIdx B, a_fn σ₁ k * a_fn σ₂ k) ∂μB ∂μB := by
          rw [integral_fintype (integrable_finite_prob μB _)]
          refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
          rw [integral_fintype (integrable_finite_prob μB _)]
          simp_rw [smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ₂ _ ↦ by ring
      _ ≤ 173 * ∑ k : ComplIdx B, ∑ l : ComplIdx B,
            t ^ 2 * S n i k.1 * S n i l.1 * interpCavitySpinCov u B W₀ h η₀ k.1 l.1 ^ 2 := by
          refine le_trans (le_of_eq ?_)
            (preTAP_gibbs_moment_bound B i W₀ h η₀ u t hu ht.nonneg (S n) hS_vp hrow_le)
          refine integral_congr_ae (Filter.Eventually.of_forall fun σ₁ ↦
            integral_congr_ae (Filter.Eventually.of_forall fun σ₂ ↦ ?_))
          dsimp only
          have ha_sq : ∀ σ, ∑ k : ComplIdx B, a_fn σ k ^ 2 =
              ∑ k : ComplIdx B, (u * t * S n i k.1) * (isingSpin (σ k) - mB k) ^ 2 := fun σ ↦
            Finset.sum_congr rfl fun k _ ↦ by
              dsimp only [a_fn]
              rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg hu.1 ht.nonneg)
                (hS_vp.nonneg i k.1))]
          have ha_mul : ∑ k : ComplIdx B, a_fn σ₁ k * a_fn σ₂ k =
              ∑ k : ComplIdx B, (u * t * S n i k.1) * (isingSpin (σ₁ k) - mB k) *
                (isingSpin (σ₂ k) - mB k) := Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [a_fn]
            rw [show a_fn σ₁ k * a_fn σ₂ k = (Real.sqrt (u * t * S n i k.1) *
                Real.sqrt (u * t * S n i k.1)) * (isingSpin (σ₁ k) - mB k) *
                (isingSpin (σ₂ k) - mB k) by dsimp only [a_fn]; ring,
              Real.mul_self_sqrt (mul_nonneg (mul_nonneg hu.1 ht.nonneg) (hS_vp.nonneg i k.1))]
          rw [ha_sq σ₁, ha_sq σ₂, ha_mul]
  let Q_fun (g : UpperTriIdx n → ℝ) : ℝ := ∑ k : ComplIdx B, ∑ l : ComplIdx B,
    t ^ 2 * S n i k.1 * S n i l.1 *
      interpCavitySpinCov u B (canonicalSKMatrix t (S n) g) h η₀ k.1 l.1 ^ 2
  have hQ_int_kl : ∀ k l : ComplIdx B, Integrable (fun g : UpperTriIdx n → ℝ ↦
      (interpCavitySpinCov u B (canonicalSKMatrix t (S n) g) h η₀ k.1 l.1) ^ 2)
      (stdUpperGaussianMeasure n) := fun k l ↦ integrable_sq_of_abs_le
    ((continuous_interpCavitySpinCov_pair u h k.2 l.2).measurable.comp
      ((measurable_canonicalSKMatrix t (S n)).prodMk measurable_const))
    (by positivity) (M := 2) fun g ↦ abs_interpCavitySpinCov_le_two u _ h _ k.2 l.2
  have hQ_int_full : Integrable (fun g : UpperTriIdx n → ℝ ↦ 173 * Q_fun g)
      (stdUpperGaussianMeasure n) := (integrable_sum_finset Finset.univ fun k _ ↦
    integrable_sum_finset Finset.univ fun l _ ↦ (hQ_int_kl k l).const_mul _).const_mul 173
  have hQ_int_prod : Integrable
      (fun p : (ComplIdx B → ℝ) × ({r : UpperTriIdx n // ¬ p_row r} → ℝ) ↦
        173 * Q_fun (e_full.symm p)) (μ₁.prod μ₂) :=
    (hmp_full.symm e_full).integrable_comp_of_integrable hQ_int_full
  have hQ_indep_g1 : ∀ g₁ g₂, Q_fun (g_comb g₁ g₂) = Q_fun (g_comb 0 g₂) := fun g₁ g₂ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hcovB_eq g₁ g₂ k l]
  have hcov_var : ∀ k l : ComplIdx B,
      ∫ g, (interpCavitySpinCov u B (canonicalSKMatrix t (S n) g) h η₀ k.1 l.1) ^ 2
        ∂stdUpperGaussianMeasure n ≤ if k = l then 4 else C_var / K n := by
    intro k l; split_ifs with hkl
    · calc ∫ g, (interpCavitySpinCov u B (canonicalSKMatrix t (S n) g) h η₀ k.1 l.1) ^ 2
              ∂stdUpperGaussianMeasure n
          ≤ ∫ _g, (4 : ℝ) ∂stdUpperGaussianMeasure n :=
            integral_mono (hQ_int_kl k l) (integrable_const 4) fun g ↦ by
              rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
                (abs_interpCavitySpinCov_le_two u _ h η₀ k.2 l.2) 2).trans (by norm_num)
        _ = 4 := by simp
    · have hk_ne_l : k.1 ≠ l.1 := fun h ↦ hkl (Subtype.ext h)
      let V := (u * t) • zeroRowsCols B (S n)
      have hV := isVarianceProfile_smul_zeroRowsCols (mul_nonneg hu.1 ht.nonneg) B hS_vp
      have hV_le := smul_zeroRowsCols_le hu ht.nonneg B hS_vp
      let b₀ : Fin n → ℝ := fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ B then 0 else η₀ r)
      let τ₀ : Fin n → Bool := fun _ ↦ false
      have hl_ins : l.1 ∉ insert k.1 B := by simp [Finset.mem_insert, hk_ne_l.symm, l.2]
      have hpt_le : ∀ g : UpperTriIdx n → ℝ,
          (interpCavitySpinCov u B (canonicalSKMatrix t (S n) g) h η₀ k.1 l.1) ^ 2 ≤
            (deltaOp k.1 (condMagGen (insert k.1 B) (canonicalSKMatrix 1 V g) b₀ l.1) τ₀) ^ 2 :=
        fun g ↦ by
          rw [← condSpinCovGen_eq_reduced u _ h η₀ k.2 l.2 τ₀,
            canonicalSKMatrix_smul_zeroRowsCols hu.1 ht.nonneg B hS_vp g]
          exact condSpinCovGen_sq_le_deltaOp_sq (isSymm_canonicalSKMatrix 1 V g)
            b₀ k.2 l.2 hk_ne_l τ₀
      have hdom_int : Integrable (fun g ↦
          (deltaOp k.1 (condMagGen (insert k.1 B) (canonicalSKMatrix 1 V g) b₀ l.1) τ₀) ^ 2)
          (stdUpperGaussianMeasure n) := by
        have hcm : ∀ τ₁, Continuous fun g ↦
            condMagGen (insert k.1 B) (canonicalSKMatrix 1 V g) b₀ l.1 τ₁ := fun τ₁ ↦
          continuous_condMagGen_param (insert k.1 B)
            (continuous_canonicalSKMatrix_entry 1 V) hl_ins τ₁
        have hdc : Continuous fun g ↦
            deltaOp k.1 (condMagGen (insert k.1 B) (canonicalSKMatrix 1 V g) b₀ l.1) τ₀ := by
          simp only [deltaOp_def]; exact continuous_const.mul ((hcm _).sub (hcm _))
        exact integrable_sq_of_abs_le hdc.measurable zero_le_one fun g ↦
          abs_deltaOp_le k.1 (abs_condMagGen_le_one _ _ b₀ l.1) τ₀
      calc ∫ g, (interpCavitySpinCov u B (canonicalSKMatrix t (S n) g) h η₀ k.1 l.1) ^ 2
              ∂stdUpperGaussianMeasure n
          ≤ ∫ g, (deltaOp k.1 (condMagGen (insert k.1 B) (canonicalSKMatrix 1 V g) b₀ l.1) τ₀) ^ 2
              ∂stdUpperGaussianMeasure n := integral_mono (hQ_int_kl k l) hdom_int hpt_le
        _ ≤ C_var / K n := delta_condMag_sq_le hK ht _ hn hV hV_le k.2 l.2 hk_ne_l rfl b₀ τ₀
  have hQ_final : ∫ g, 173 * Q_fun g ∂stdUpperGaussianMeasure n ≤ C_pre / K n := by
    have hK_pos : 0 < K n := hK.isSparsityScale.pos hn
    have hrow1 : ∑ k : ComplIdx B, t * S n i k.1 ≤ 1 :=
      hrow_le.trans (by linarith [Real.log_le_sub_one_of_pos two_pos])
    have hrow0 : 0 ≤ ∑ k : ComplIdx B, t * S n i k.1 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg ht.nonneg (hS_vp.nonneg i k.1)
    rw [integral_const_mul]
    have hQ_int_eq : ∫ g, Q_fun g ∂stdUpperGaussianMeasure n =
        ∑ k : ComplIdx B, ∑ l : ComplIdx B, (t ^ 2 * S n i k.1 * S n i l.1) *
          ∫ g, (interpCavitySpinCov u B (canonicalSKMatrix t (S n) g) h η₀ k.1 l.1) ^ 2
            ∂stdUpperGaussianMeasure n := by
      simp only [Q_fun]
      rw [integral_sum_finset _ fun k _ ↦ integrable_sum_finset _ fun l _ ↦
        (hQ_int_kl k l).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_sum_finset _ fun l _ ↦ (hQ_int_kl k l).const_mul _]
      exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
    have hQ_ub : ∫ g, Q_fun g ∂stdUpperGaussianMeasure n ≤ (4 * t * Cs + C_var) / K n := by
      rw [hQ_int_eq]
      calc ∑ k : ComplIdx B, ∑ l : ComplIdx B, (t ^ 2 * S n i k.1 * S n i l.1) *
              ∫ g, (interpCavitySpinCov u B (canonicalSKMatrix t (S n) g) h η₀ k.1 l.1) ^ 2
                ∂stdUpperGaussianMeasure n
          ≤ ∑ k : ComplIdx B, ∑ l : ComplIdx B, (t ^ 2 * S n i k.1 * S n i l.1) *
              ((if k = l then 4 else 0) + C_var / K n) := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
              mul_le_mul_of_nonneg_left ((hcov_var k l).trans ?_)
                (mul_nonneg (mul_nonneg (sq_nonneg t) (hS_vp.nonneg i k.1)) (hS_vp.nonneg i l.1))
            split_ifs
            · exact le_add_of_nonneg_right (div_nonneg hC_var_pos.le hK_pos.le)
            · simp
        _ = (∑ k : ComplIdx B, 4 * (t * S n i k.1) * (t * S n i k.1)) +
              (∑ k : ComplIdx B, t * S n i k.1) * (∑ l : ComplIdx B, t * S n i l.1) *
                (C_var / K n) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
            · rw [Finset.sum_mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ ≤ (∑ k : ComplIdx B, (4 * t * Cs / K n) * (t * S n i k.1)) + 1 * (C_var / K n) := by
            refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_)
              (mul_le_mul_of_nonneg_right ((mul_le_mul hrow1 hrow1 hrow0 zero_le_one).trans_eq
                (one_mul 1)) (div_nonneg hC_var_pos.le hK_pos.le))
            have hS_le : t * S n i k.1 ≤ t * Cs / K n :=
              (mul_le_mul_of_nonneg_left (hK.entry_le hn i k.1) ht.nonneg).trans_eq (by ring)
            calc 4 * (t * S n i k.1) * (t * S n i k.1)
                ≤ 4 * (t * Cs / K n) * (t * S n i k.1) := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hS_le (by positivity))
                  (mul_nonneg ht.nonneg (hS_vp.nonneg i k.1))
              _ = _ := by ring
        _ = (4 * t * Cs / K n) * (∑ k : ComplIdx B, t * S n i k.1) + C_var / K n := by
            rw [← Finset.mul_sum, one_mul]
        _ ≤ (4 * t * Cs / K n) * 1 + C_var / K n := add_le_add
            (mul_le_mul_of_nonneg_left hrow1 (div_nonneg
              (mul_nonneg (mul_nonneg (by positivity) ht.nonneg) hK.cs_pos.le) hK_pos.le))
            le_rfl
        _ = (4 * t * Cs + C_var) / K n := by ring
    exact (mul_le_mul_of_nonneg_left hQ_ub (by positivity)).trans_eq (by dsimp [C_pre]; ring)
  calc ∫ g, F (canonicalSKMatrix t (S n) g) η₀ ∂stdUpperGaussianMeasure n
      = ∫ p, F (canonicalSKMatrix t (S n) (e_full.symm p)) η₀ ∂(μ₁.prod μ₂) :=
        ((hmp_full.symm e_full).integral_comp'
          (fun g ↦ F (canonicalSKMatrix t (S n) g) η₀)).symm
    _ = ∫ g₂, (∫ g₁, F (canonicalSKMatrix t (S n) (g_comb g₁ g₂)) η₀ ∂μ₁) ∂μ₂ :=
        integral_prod_symm _ hF_int_prod
    _ ≤ ∫ g₂, 173 * Q_fun (g_comb 0 g₂) ∂μ₂ :=
        integral_mono (hF_int_prod.integral_prod_right)
          (by
            have hpt : (fun g₂ ↦ 173 * Q_fun (g_comb 0 g₂)) =
                fun g₂ ↦ ∫ g₁ : ComplIdx B → ℝ, 173 * Q_fun (e_full.symm (g₁, g₂)) ∂μ₁ := by
              ext g₂; simp_rw [show ∀ g₁, Q_fun (e_full.symm (g₁, g₂)) = Q_fun (g_comb g₁ g₂) from
                fun _ ↦ rfl, hQ_indep_g1 _ g₂, integral_const, probReal_univ, one_smul]
            rw [hpt]; exact hQ_int_prod.integral_prod_right)
          hslice_g2
    _ = ∫ g₂, (∫ g₁ : ComplIdx B → ℝ, 173 * Q_fun (e_full.symm (g₁, g₂)) ∂μ₁) ∂μ₂ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g₂ ↦ ?_)
        simp_rw [show ∀ g₁, Q_fun (e_full.symm (g₁, g₂)) = Q_fun (g_comb g₁ g₂) from fun _ ↦ rfl,
          hQ_indep_g1 _ g₂, integral_const, probReal_univ, one_smul]
    _ = ∫ p, 173 * Q_fun (e_full.symm p) ∂(μ₁.prod μ₂) :=
        (integral_prod_symm _ hQ_int_prod).symm
    _ = ∫ g, 173 * Q_fun g ∂stdUpperGaussianMeasure n :=
        (hmp_full.symm e_full).integral_comp' (fun g ↦ 173 * Q_fun g)
    _ ≤ C_pre / K n := hQ_final

/-- **Lemma 7, Part 1** (`arxiv.tex`, lines 702--706):
for all $i \in [n]$, $\mathbb{E}[(m_i - \mathrm{Tanh}(\sqrt{u} \sum_{k} W_{ik} m_{(i), k} +
\sqrt{1 - u}\,\eta_i))^2] \le C / K_n$. -/
theorem lemma_preTAP {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η) (i : Fin n),
      ∫ ω, (interpMag u (W ω) h (η ω) i -
        skTanh h (Real.sqrt u * ∑ k : Fin n, W ω i k *
          interpCavityMag u {i} (W ω) h (η ω) k +
          Real.sqrt (1 - u) * η ω i)) ^ 2 ∂P ≤ C / K n := by
  obtain ⟨C, hC, hbound⟩ := lemma_preTAP_cavity hK ht h
  refine ⟨C, hC, fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI i ↦ ?_⟩
  simpa [interpMag_eq_cavityMag_empty] using
    hbound hn hu hq hI ∅ (Finset.notMem_empty i)

/-- Reduced $u = 1$ pre-TAP cavity equation bound (Equation (13), `arxiv.tex`,
lines 988--996): for any `IsSKMatrix t (S n) P W`, $A \subseteq [n]$, and $i \notin A$,
$\mathbb{E}[(m_{(A), i} - \mathrm{Tanh}(\sum_k W_{ik} m_{(A \cup \{i\}), k}))^2] \le C / K_n$. -/
theorem lemma_preTAP_reduced {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} (_hW : IsSKMatrix t (S n) P W)
      (A : Finset (Fin n)) {i : Fin n} (_hi : i ∉ A),
      ∫ ω, (cavityMag A (W ω) h i -
        skTanh h (∑ k : Fin n, W ω i k * cavityMag (insert i A) (W ω) h k)) ^ 2 ∂P ≤
        C / K n := by
  obtain ⟨C, hC, hbound⟩ := lemma_preTAP_cavity hK ht h
  refine ⟨C, hC, fun {n} hn {Ω} _ {P} {W} hW A {i} hi ↦ ?_⟩
  have h1 := hbound hn ⟨zero_le_one, le_rfl⟩ (fun _ ↦ le_rfl)
    (isInterpolatedSKField_zero_field hW) A hi
  simpa [interpCavityMag_one] using h1

end Papers.arxiv_2604_25535
