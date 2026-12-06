module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.SubsetSumEntropy
public import Papers.arxiv_2610_12211.Converse
public import Papers.arxiv_2610_12211.Duality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Noisy-Verifier Converses and Exact Information-Order Separation

Formalizes Proposition 8(i) (`prop:noisy`(i), Appendix I) and Theorem 13 & Appendices J–K
(`thm:noise`, `sec:noise`, eqs. (29)–(30), `app:noise`) from `arXiv:2610.12211v1` under standard
Lean axioms:

- **Proposition 8(i) (`prop:noisy`(i), Appendix I)**: both noisy-verifier converses
  (`prop8i_first`, `frontier_converse_noisy`, `prop8i_second_expected`, `prop8i_second`,
  `prop8i_second_as`) and exact-verifier capacity comparison (`infoCapacity_exactVerifier`,
  `exactVerifier_second_bound`, `Rn_zero_sub_le_Rn`).
- **Theorem 13 & Appendices J–K (`thm:noise`, `sec:noise`, eqs. (29)–(30), `app:noise`)**:
  interleaved optimum `binEntropyBase2 ε - binEntropyBase2 δ`, tangent root `vEps ε` (including
  `tangent_eq_alt_iff`, `vEps_alt_eq_one`, `vEps_alt_unique`), upfront optimum `bUpfront ε δ`,
  strict looseness of the first converse form on the uniform binary noisy instance, zero-error
  and `δ = ε ^ 2` asymptotic separations, and the Jensen bound
  `1 - binEntropyBase2 (δ / (2 * ε)) ≤ bUpfront ε δ`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Finset Filter InformationTheory

namespace Papers.arxiv_2610_12211

universe u

/-! ### Base-2 logarithm, binary entropy, and unnormalized entropy helpers -/

section Helpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
private lemma logb_two_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x * y) = Real.logb 2 x + Real.logb 2 y := by
  simp only [Real.logb, Real.log_mul hx hy, add_div]
private lemma logb_two_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x / y) = Real.logb 2 x - Real.logb 2 y := by
  simp only [Real.logb, Real.log_div hx hy, sub_div]
private lemma logb_two_inv (x : ℝ) : Real.logb 2 x⁻¹ = -Real.logb 2 x := by
  simp only [Real.logb, Real.log_inv, neg_div]
private lemma logb_two_two : Real.logb 2 2 = 1 := by rw [Real.logb, div_self log_two_pos.ne']
private lemma logb_two_rpow (x : ℝ) : Real.logb 2 ((2 : ℝ) ^ x) = x := by
  rw [Real.logb, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ log_two_pos.ne']
private lemma logb_two_pow (m : ℕ) : Real.logb 2 ((2 : ℝ) ^ m) = m := by
  rw [← Real.rpow_natCast, logb_two_rpow]
private lemma logb_two_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le
private lemma logb_two_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.logb 2 x < Real.logb 2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos
private lemma mul_logb_two_div (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    x * Real.logb 2 (x / y) = x * Real.logb 2 x - x * Real.logb 2 y := by
  rcases eq_or_ne x 0 with rfl | hx <;> [simp; (rw [logb_two_div hx hy]; ring)]
private lemma binEntropyBase2_lt_one {x : ℝ} (hx : x ≠ 1 / 2) : binEntropyBase2 x < 1 := by
  rw [binEntropyBase2_def, div_lt_one log_two_pos]
  exact Real.binEntropy_lt_log_two.mpr (by simpa [one_div] using hx)
private lemma binEntropyBase2_half : binEntropyBase2 (2⁻¹ : ℝ) = 1 := by
  rw [binEntropyBase2_eq_logb, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, logb_two_inv, logb_two_two]
  ring
private lemma binEntropyBase2_continuous : Continuous binEntropyBase2 := by
  rw [show (binEntropyBase2 : ℝ → ℝ) = fun p ↦ Real.binEntropy p / Real.log 2 from
    funext binEntropyBase2_def]
  exact Real.binEntropy_continuous.div_const (Real.log 2)
private lemma binEntropyBase2_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEntropyBase2 x ≤ binEntropyBase2 y := by
  rw [binEntropyBase2_def, binEntropyBase2_def]
  exact div_le_div_of_nonneg_right
    (Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by simpa [one_div] using hxy.trans hy⟩
      ⟨hx.trans hxy, by simpa [one_div] using hy⟩ hxy) log_two_pos.le
private lemma binEntropyBase2_concave {x y a b : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * binEntropyBase2 x + b * binEntropyBase2 y ≤ binEntropyBase2 (a * x + b * y) := by
  have hc := Real.strictConcave_binEntropy.concaveOn.2 ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ ha hb hab
  simp only [smul_eq_mul] at hc
  rw [binEntropyBase2_def, binEntropyBase2_def, binEntropyBase2_def, mul_div_assoc',
    mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right hc log_two_pos.le

/-- `toReal` evaluation of `InformationTheory.bernoulliPMF` on `[0, 1]`. -/
lemma toReal_bernoulliPMF_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (InformationTheory.bernoulliPMF p b).toReal = if b then p else 1 - p := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [InformationTheory.bernoulliPMF_apply_false hp0 hp1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  · simp only [ite_true]
    rw [InformationTheory.bernoulliPMF_apply_true hp0 hp1, ENNReal.toReal_ofReal hp0]

private def hunn {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) : ℝ :=
  -∑ θ : Θ, w θ * Real.logb 2 (w θ / ∑ θ' : Θ, w θ')
private lemma hunn_zero {Θ : Type*} [Fintype Θ] {w : Θ → ℝ} (hw : ∀ θ, w θ = 0) :
    hunn w = 0 := by simp [hunn, hw]
private lemma hunn_smul {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    hunn (fun θ ↦ w θ * c) = c * hunn w := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [hunn]
  · simp only [hunn, ← Finset.sum_mul, mul_div_mul_right _ _ hcpos.ne', mul_neg, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring)
private lemma hunn_of_bool (w : Bool → ℝ) (c a : ℝ) (hc : 0 ≤ c)
    (h0 : w false = c * (1 - a)) (h1 : w true = c * a) :
    hunn w = c * binEntropyBase2 a := by
  simp only [hunn, Fintype.sum_bool, h0, h1, show c * a + c * (1 - a) = c by ring]
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · rw [show c * a / c = a by field_simp [hcpos.ne'],
      show c * (1 - a) / c = 1 - a by field_simp [hcpos.ne'], binEntropyBase2_eq_logb]; ring
private lemma hunn_bool (w : Bool → ℝ) (hw : ∀ θ, 0 ≤ w θ) :
    hunn w = (w false + w true) * binEntropyBase2 (w true / (w false + w true)) := by
  rcases eq_or_lt_of_le (add_nonneg (hw false) (hw true)) with h0 | hpos
  · simp [hunn, show w false = 0 by linarith [hw false, hw true],
      show w true = 0 by linarith [hw false, hw true]]
  · exact hunn_of_bool w _ _ hpos.le (by field_simp [hpos.ne']; ring) (by field_simp [hpos.ne'])
private lemma toReal_bind_apply {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β) (b : β) :
    (p.bind f b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  have h := toReal_channelOutputPMF_apply p f b; rwa [channelOutputPMF_def] at h
private lemma charge_eq_hunn {Θ β : Type*} [Fintype Θ] [Fintype β]
    {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (K : DiscreteChannel Θ β) :
    charge w K = hunn w - ∑ b : β, hunn (fun θ ↦ w θ * (K θ b).toReal) := by
  set S := ∑ θ : Θ, w θ
  have hH : hunn w = -∑ θ : Θ, ∑ b : β, w θ * (K θ b).toReal * Real.logb 2 (w θ / S) := by
    simp only [hunn, neg_inj]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, (K θ).sum_toReal_eq_one, mul_one]
  have hHb : ∑ b : β, hunn (fun θ ↦ w θ * (K θ b).toReal) = -∑ θ : Θ, ∑ b : β,
      w θ * (K θ b).toReal *
        Real.logb 2 (w θ * (K θ b).toReal / ∑ θ', w θ' * (K θ' b).toReal) := by
    simp only [hunn, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  rw [charge_def, hH, hHb, neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases eq_or_lt_of_le (mul_nonneg (hw θ) ENNReal.toReal_nonneg) with h0 | hpos
  · rw [← h0]; ring
  · have hwθ : 0 < w θ := lt_of_le_of_ne (hw θ) fun h ↦ by simp [← h] at hpos
    have hKb : 0 < (K θ b).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ by simp [← h] at hpos
    have hS : 0 < S := lt_of_lt_of_le hwθ (Finset.single_le_sum (fun θ' _ ↦ hw θ') (mem_univ θ))
    have hSb : 0 < ∑ θ' : Θ, w θ' * (K θ' b).toReal := lt_of_lt_of_le hpos (Finset.single_le_sum
      (f := fun θ' ↦ w θ' * (K θ' b).toReal)
      (fun θ' _ ↦ mul_nonneg (hw θ') ENNReal.toReal_nonneg) (mem_univ θ))
    have hpred : pred w K b = (∑ θ' : Θ, w θ' * (K θ' b).toReal) / S := by
      rw [pred_def, ite_eq_right_iff.mpr fun h ↦ absurd h hS.ne']
    rw [hpred, logb_two_div hKb.ne' (div_pos hSb hS).ne', logb_two_div hSb.ne' hS.ne',
      logb_two_div hpos.ne' hSb.ne', logb_two_div hwθ.ne' hS.ne', logb_two_mul hwθ.ne' hKb.ne']
    ring
private lemma sum_hunn_le {ι Θ : Type*} [Fintype ι] [Fintype Θ] (u : ι → Θ → ℝ)
    (hu : ∀ i θ, 0 ≤ u i θ) : ∑ i : ι, hunn (u i) ≤ hunn (fun θ ↦ ∑ i : ι, u i θ) := by
  simp only [hunn, Finset.sum_neg_distrib, neg_le_neg_iff]
  refine (Finset.sum_le_sum fun θ _ ↦ ?_).trans_eq Finset.sum_comm
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine log_sum_le_bits Finset.univ (fun i ↦ u i θ) (fun i ↦ ∑ θ' : Θ, u i θ')
    (fun i _ ↦ hu i θ) (fun i _ ↦ Finset.sum_nonneg fun θ' _ ↦ hu i θ') fun i _ hne ↦ ?_
  exact (lt_of_lt_of_le (lt_of_le_of_ne (hu i θ) hne.symm)
    (Finset.single_le_sum (fun θ' _ ↦ hu i θ') (mem_univ θ))).ne'
private lemma charge_bind_le {Θ β γ : Type*} [Fintype Θ] [Fintype β] [Fintype γ]
    {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (K : DiscreteChannel Θ β) (W : β → DiscreteChannel Θ γ) :
    charge w (fun θ ↦ (K θ).bind (fun b ↦ W b θ)) ≤
      charge w K + ∑ b : β, charge (fun θ ↦ w θ * (K θ b).toReal) (W b) := by
  have hbind : ∀ c : γ, hunn (fun θ ↦ w θ * ((K θ).bind (fun b ↦ W b θ) c).toReal) =
      hunn (fun θ ↦ ∑ b : β, w θ * (K θ b).toReal * (W b θ c).toReal) := fun c ↦ by
    congr 1; funext θ; rw [toReal_bind_apply (K θ) (fun b ↦ W b θ) c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [charge_eq_hunn hw, charge_eq_hunn hw K]
  simp_rw [charge_eq_hunn (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg),
    Finset.sum_sub_distrib, hbind]
  have hle : ∑ c : γ, ∑ b : β, hunn (fun θ ↦ w θ * (K θ b).toReal * (W b θ c).toReal) ≤
      ∑ c : γ, hunn (fun θ ↦ ∑ b : β, w θ * (K θ b).toReal * (W b θ c).toReal) :=
    Finset.sum_le_sum fun _ _ ↦ sum_hunn_le _ fun _ θ ↦
      mul_nonneg (mul_nonneg (hw θ) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hcomm : ∑ b : β, ∑ c : γ, hunn (fun θ ↦ w θ * (K θ b).toReal * (W b θ c).toReal) =
      ∑ c : γ, ∑ b : β, hunn (fun θ ↦ w θ * (K θ b).toReal * (W b θ c).toReal) := Finset.sum_comm
  linarith
lemma charge_const_eq_zero {Θ β : Type*} [Fintype Θ] [Fintype β]
    {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (μ : PMF β) : charge w (fun _ ↦ μ) = 0 := by
  rw [charge_eq_hunn hw]
  simp_rw [hunn_smul w ENNReal.toReal_nonneg, ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul,
    sub_self]
lemma charge_pmf_eq_mi {Θ Z : Type*} [Fintype Θ] [Fintype Z] (q : PMF Θ)
    (K : DiscreteChannel Θ Z) : charge (fun θ ↦ (q θ).toReal) K = channelMutualInfo q K := by
  have hwpos : 0 < ∑ θ : Θ, (q θ).toReal := by rw [q.sum_toReal_eq_one]; exact zero_lt_one
  have hwp : weightPMF (fun θ ↦ (q θ).toReal) (fun _ ↦ ENNReal.toReal_nonneg) hwpos = q := by
    ext θ; apply (ENNReal.toReal_eq_toReal_iff' ((weightPMF _ _ _).apply_ne_top θ)
      (q.apply_ne_top θ)).mp; rw [weightPMF_toReal, q.sum_toReal_eq_one, div_one]
  rw [charge_eq_sum_mul_channelMutualInfo (fun _ ↦ ENNReal.toReal_nonneg) hwpos,
    q.sum_toReal_eq_one, one_mul, hwp]

end Helpers

/-! ### Proposition 8(i): noisy-verifier converses and exact-verifier capacity comparison -/

section NoisyConverses

private def castEmptyZ {Θ Y : Type*} {Z : Type u} [IsEmpty Z] (hΘ : Nonempty Θ) :
    Proto Θ Y Z → Proto Θ Y PUnit.{1}
  | .stop out => .stop out
  | .verify y next => .verify y fun b ↦ castEmptyZ hΘ (next b)
  | .call K _ => False.elim <| isEmpty_iff.mp ‹IsEmpty Z› (K hΘ.some).support_nonempty.some
  | .rand μ _ => False.elim <| isEmpty_iff.mp ‹IsEmpty Z› μ.support_nonempty.some

private lemma castEmptyZ_spec {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Z] [IsEmpty Z]
    (hΘ : Nonempty Θ) (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (n : ℕ) (w : Θ → ℝ),
      (∀ θ, (castEmptyZ hΘ t).succ f G θ n = t.succ f G θ n) ∧
      (castEmptyZ hΘ t).baux f G w = t.baux f G w
  | .stop _, _, _ => ⟨fun _ ↦ rfl, rfl⟩
  | .verify y next, n, w => by
      have ih := fun b ↦ castEmptyZ_spec hΘ f G (next b) n (fun θ ↦ w θ * (G (f θ y) b).toReal)
      refine ⟨fun θ ↦ ?_, Finset.sum_congr rfl fun b _ ↦ (ih b).2⟩
      cases n with
      | zero => rfl
      | succ m => exact Finset.sum_congr rfl fun b _ ↦
          congrArg _ ((castEmptyZ_spec hΘ f G (next b) m w).1 θ)
  | .call K _, _, _ => False.elim <| isEmpty_iff.mp ‹IsEmpty Z› (K hΘ.some).support_nonempty.some
  | .rand μ _, _, _ => False.elim <| isEmpty_iff.mp ‹IsEmpty Z› μ.support_nonempty.some

/-- First noisy-verifier converse: for any binary verification channel `G`, any protocol `t`, and
any reference prior `r` dominating `q`,
$\mathrm{kl}_+(\mathbb{P}(\mathrm{acc} = 1, N \le n) \,\|\, V_n^G(r)) \le
D_{\mathrm{KL}}(q \| r) + B_{\mathrm{aux}}$. -/
theorem prop8i_first {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z)
    {q r : PMF Θ} (hqr : q.support ⊆ r.support) (n : ℕ) :
    klp (t.pSucc f G q n) (Vg f G n fun θ ↦ (r θ).toReal) ≤
      klPMF q r + t.baux f G fun θ ↦ (q θ).toReal := by
  rcases isEmpty_or_nonempty Z with hE | hNE
  · have hΘ : Nonempty Θ := ⟨q.support_nonempty.some⟩
    have hc := castEmptyZ_spec hΘ f G t n (fun θ ↦ (q θ).toReal)
    have hp : (castEmptyZ hΘ t).pSucc f G q n = t.pSucc f G q n :=
      Finset.sum_congr rfl fun θ _ ↦ congrArg _ (hc.1 θ)
    rw [← hp, ← hc.2]; exact selective_converse_general f G (castEmptyZ hΘ t) hqr n
  · exact selective_converse_general f G t hqr n

private lemma Vg_pos_of_pmf {Θ Y : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (hacc : ∀ θ, ∃ y, f θ y = true)
    (n : ℕ) (r : PMF Θ) : 0 < Vg f G n fun θ ↦ (r θ).toReal := by
  obtain ⟨θ₀, hθ₀⟩ := r.support_nonempty; obtain ⟨y₀, hy₀⟩ := hacc θ₀
  have hr₀ : 0 < (r θ₀).toReal := ENNReal.toReal_pos ((r.mem_support_iff θ₀).mp hθ₀)
    (r.apply_ne_top θ₀)
  refine lt_of_lt_of_le ?_ ((stop_le_stopVal f _ y₀).trans (stopVal_le_Vg f G _ n))
  exact lt_of_lt_of_le (by simp [hy₀, hr₀] : 0 < (r θ₀).toReal * if f θ₀ y₀ then 1 else 0)
    (Finset.single_le_sum (f := fun θ ↦ (r θ).toReal * if f θ y₀ then 1 else 0)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) (mem_univ θ₀))

/-- Information-frontier converse extended to arbitrary noisy verification channels `G`:
$\mathcal{R}_n(q, \mathbb{P}(\mathrm{acc} = 1, N \le n)) \le B_{\mathrm{aux}}$. -/
theorem frontier_converse_noisy {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (q : PMF Θ)
    (hacc : ∀ θ, ∃ y, f θ y = true) (t : Proto Θ Y Z) (n : ℕ) :
    Rn f n q (t.pSucc f G q n) ≤ t.baux f G fun θ ↦ (q θ).toReal := by
  have hY : Nonempty Y := ⟨(hacc q.support_nonempty.some).choose⟩
  have hs0 : 0 ≤ t.pSucc f G q n :=
    Finset.sum_nonneg fun θ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Proto.succ_nonneg f G t θ n)
  have hs1 : t.pSucc f G q n ≤ 1 :=
    q.sum_toReal_mul_le Finset.univ zero_le_one fun θ _ ↦ Proto.succ_le_one f G t θ n
  rw [thm2_dual f n q hacc ⟨hs0, hs1⟩]
  refine csSup_le ⟨_, q, Set.Subset.rfl, rfl⟩ fun _ ⟨r, hqr, hx⟩ ↦ hx ▸ ?_
  have hVn1 := (coverageVal_le_sum f n (w := fun θ ↦ (r θ).toReal)
    fun _ ↦ ENNReal.toReal_nonneg).trans_eq r.sum_toReal_eq_one
  linarith [klp_antitone_right hs0 hs1 (Vg_pos_of_pmf f G hacc n r)
    (Vg_le_Vn f G n (w := fun θ ↦ (r θ).toReal) fun _ ↦ ENNReal.toReal_nonneg) hVn1,
    prop8i_first f G t hqr n]

/-- Expected number of target verifications $\mathbb{E}[N \mid \Theta = \theta]$ in world `θ`. -/
def Proto.everifs {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : Proto Θ Y Z → Θ → ℝ
  | .stop _, _ => 0
  | .verify y next, θ => 1 + ∑ b : Bool, (G (f θ y) b).toReal * everifs f G (next b) θ
  | .call K next, θ => ∑ z : Z, (K θ z).toReal * everifs f G (next z) θ
  | .rand μ next, θ => ∑ z : Z, (μ z).toReal * everifs f G (next z) θ
@[simp] lemma Proto.everifs_stop {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (out : Y) (θ : Θ) :
    Proto.everifs (Z := Z) f G (.stop out) θ = 0 := by rfl
@[simp] lemma Proto.everifs_verify {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (y : Y) (next : Bool → Proto Θ Y Z) (θ : Θ) :
    Proto.everifs f G (.verify y next) θ =
      1 + ∑ b : Bool, (G (f θ y) b).toReal * Proto.everifs f G (next b) θ := by rfl
@[simp] lemma Proto.everifs_call {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) (θ : Θ) :
    Proto.everifs f G (.call K next) θ =
      ∑ z : Z, (K θ z).toReal * Proto.everifs f G (next z) θ := by rfl
@[simp] lemma Proto.everifs_rand {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (μ : PMF Z) (next : Z → Proto Θ Y Z) (θ : Θ) :
    Proto.everifs f G (.rand μ next) θ =
      ∑ z : Z, (μ z).toReal * Proto.everifs f G (next z) θ := by rfl

/-- Prior-averaged expected verification count $\mathbb{E}[N]$. -/
def Proto.pEverifs {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) : ℝ :=
  ∑ θ : Θ, (q θ).toReal * t.everifs f G θ
lemma Proto.pEverifs_def {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) :
    t.pEverifs f G q = ∑ θ : Θ, (q θ).toReal * t.everifs f G θ := by rfl

lemma Proto.everifs_nonneg {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : ∀ (t : Proto Θ Y Z) (θ : Θ), 0 ≤ t.everifs f G θ
  | .stop _, _ => by simp
  | .verify _ next, θ => add_nonneg zero_le_one <|
      Finset.sum_nonneg fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg ((next b).everifs_nonneg f G θ)
  | .call _ next, θ | .rand _ next, θ =>
      Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg ((next z).everifs_nonneg f G θ)

lemma Proto.everifs_le_vdepth {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : ∀ (t : Proto Θ Y Z) (θ : Θ), t.everifs f G θ ≤ t.vdepth
  | .stop _, _ => by simp
  | .verify y next, θ => by
      simp only [everifs_verify, vdepth_verify, Nat.cast_add, Nat.cast_one]
      have hle : ∀ b : Bool, (next b).everifs f G θ ≤
          ((max (next true).vdepth (next false).vdepth : ℕ) : ℝ) := fun b ↦
        ((next b).everifs_le_vdepth f G θ).trans <| by
          cases b <;> [exact_mod_cast le_max_right _ _; exact_mod_cast le_max_left _ _]
      linarith [(G (f θ y)).sum_toReal_mul_le Finset.univ (Nat.cast_nonneg _) fun b _ ↦ hle b]
  | .call K next, θ => (K θ).sum_toReal_mul_le Finset.univ (Nat.cast_nonneg _) fun z _ ↦
      ((next z).everifs_le_vdepth f G θ).trans <| by
        exact_mod_cast Finset.le_sup (f := fun z' ↦ (next z').vdepth) (mem_univ z)
  | .rand μ next, θ => μ.sum_toReal_mul_le Finset.univ (Nat.cast_nonneg _) fun z _ ↦
      ((next z).everifs_le_vdepth f G θ).trans <| by
        exact_mod_cast Finset.le_sup (f := fun z' ↦ (next z').vdepth) (mem_univ z)

private def tinfo {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : Proto Θ Y Z → (Θ → ℝ) → ℝ
  | .stop _, _ => 0
  | .verify y next, w =>
      charge w (fun θ ↦ G (f θ y)) +
        ∑ b : Bool, tinfo f G (next b) fun θ ↦ w θ * (G (f θ y) b).toReal
  | .call K next, w => charge w K + ∑ z : Z, tinfo f G (next z) fun θ ↦ w θ * (K θ z).toReal
  | .rand μ next, w => ∑ z : Z, tinfo f G (next z) fun θ ↦ w θ * (μ z).toReal

private lemma channelMutualInfo_comp_bool {Θ : Type*} [Fintype Θ] (p : PMF Θ) (a : Θ → Bool)
    (G : DiscreteChannel Bool Bool) :
    channelMutualInfo p (fun θ ↦ G (a θ)) = channelMutualInfo (p.map a) G := by
  have hout : channelOutputPMF p (fun θ ↦ G (a θ)) = channelOutputPMF (p.map a) G := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.bind_map]; rfl
  have hcond : ∑ θ : Θ, (p θ).toReal * pmfShannonEntropyReal (G (a θ)) =
      ∑ b : Bool, ((p.map a) b).toReal * pmfShannonEntropyReal (G b) := by
    have hmap : ∀ b : Bool,
        ((p.map a) b).toReal = ∑ θ : Θ, if a θ = b then (p θ).toReal else 0 := fun b ↦ by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun θ _ ↦ by split_ifs <;> simp [p.apply_ne_top θ])]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      by_cases h : b = a θ <;> [simp [h]; simp [h, Ne.symm h]]
    simp_rw [hmap, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ ↦ by rw [Fintype.sum_bool]; cases a θ <;> simp
  rw [channelMutualInfo_def, channelMutualInfo_def, hout, hcond]

private lemma charge_verify_le_infoCapacity {Θ Y : Type*} [Fintype Θ] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (y : Y) :
    charge w (fun θ ↦ G (f θ y)) ≤ (∑ θ : Θ, w θ) * infoCapacity G := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun θ _ ↦ hw θ) with h0 | hpos
  · simp [charge_def, fun θ ↦ le_antisymm
      ((Finset.single_le_sum (fun θ' _ ↦ hw θ') (mem_univ θ)).trans h0.symm.le) (hw θ)]
  · rw [charge_eq_sum_mul_channelMutualInfo hw hpos, channelMutualInfo_comp_bool]
    exact mul_le_mul_of_nonneg_left (channelMutualInfo_le_infoCapacity _ G) hpos.le

lemma sum_mul_comm_triple {Θ α : Type*} [Fintype Θ] [Fintype α] (w : Θ → ℝ)
    (p : Θ → α → ℝ) (g : α → Θ → ℝ) :
    ∑ a : α, ∑ θ : Θ, w θ * p θ a * g a θ = ∑ θ : Θ, w θ * ∑ a : α, p θ a * g a θ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tinfo_le_baux_add_everifs {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) {w : Θ → ℝ}, (∀ θ, 0 ≤ w θ) →
      tinfo f G t w ≤ t.baux f G w + (∑ θ : Θ, w θ * t.everifs f G θ) * infoCapacity G
  | .stop _, _, _ => by simp [tinfo]
  | .verify y next, w, hw => by
      simp only [tinfo, Proto.baux_verify, Proto.everifs_verify]
      have hc := charge_verify_le_infoCapacity f G hw y
      have hsub := Finset.sum_le_sum (s := Finset.univ) fun b _ ↦
        tinfo_le_baux_add_everifs f G (next b) (w := fun θ ↦ w θ * (G (f θ y) b).toReal)
          fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_mul_comm_triple] at hsub
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, add_mul]; linarith
  | .call K next, w, hw => by
      simp only [tinfo, Proto.baux_call, Proto.everifs_call]
      have hsub := Finset.sum_le_sum (s := Finset.univ) fun z _ ↦
        tinfo_le_baux_add_everifs f G (next z) (w := fun θ ↦ w θ * (K θ z).toReal)
          fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_mul_comm_triple] at hsub; linarith
  | .rand μ next, w, hw => by
      simp only [tinfo, Proto.baux_rand, Proto.everifs_rand]
      have hsub := Finset.sum_le_sum (s := Finset.univ) fun z _ ↦
        tinfo_le_baux_add_everifs f G (next z) (w := fun θ ↦ w θ * (μ z).toReal)
          fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
      rw [Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_mul_comm_triple w (fun _ z ↦ (μ z).toReal)] at hsub; linarith

private def outPMF {Θ Y Z : Type*} (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    Proto Θ Y Z → DiscreteChannel Θ Y
  | .stop out => fun _ ↦ PMF.pure out
  | .verify y next => fun θ ↦ (G (f θ y)).bind fun b ↦ outPMF f G (next b) θ
  | .call K next => fun θ ↦ (K θ).bind fun z ↦ outPMF f G (next z) θ
  | .rand μ next => fun θ ↦ μ.bind fun z ↦ outPMF f G (next z) θ

private lemma acc_eq_sum_outPMF {Θ Y Z : Type*} [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ),
      t.acc f G θ = ∑ y : Y, (outPMF f G t θ y).toReal * (if f θ y then 1 else 0)
  | .stop out, θ => by
      classical
      rw [Proto.acc_stop, outPMF,
        Finset.sum_eq_single out (fun _ _ hy ↦ by simp [PMF.pure_apply, hy])
          (fun hm ↦ (hm (mem_univ out)).elim)]; simp
  | .verify _ next, θ => by
      simp only [Proto.acc_verify, outPMF, toReal_bind_apply,
        acc_eq_sum_outPMF f G (next _) θ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  | .call _ next, θ => by
      simp only [Proto.acc_call, outPMF, toReal_bind_apply,
        acc_eq_sum_outPMF f G (next _) θ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  | .rand _ next, θ => by
      simp only [Proto.acc_rand, outPMF, toReal_bind_apply,
        acc_eq_sum_outPMF f G (next _) θ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma charge_outPMF_le_tinfo {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) {w : Θ → ℝ}, (∀ θ, 0 ≤ w θ) → charge w (outPMF f G t) ≤ tinfo f G t w
  | .stop out, w, hw => by
      classical
      rw [outPMF, tinfo, charge_eq_hunn hw]
      have hsum : ∑ y : Y, hunn (fun θ ↦ w θ * (PMF.pure out y).toReal) = hunn w := by
        rw [Finset.sum_eq_single out (fun y _ hy ↦ hunn_zero fun θ ↦ by simp [PMF.pure_apply, hy])
          (fun hm ↦ (hm (mem_univ out)).elim)]; simp
      linarith
  | .verify y next, w, hw => (charge_bind_le hw (fun θ ↦ G (f θ y)) _).trans
      (add_le_add le_rfl <| Finset.sum_le_sum fun b _ ↦
        charge_outPMF_le_tinfo f G (next b) fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
  | .call K next, w, hw => (charge_bind_le hw K _).trans
      (add_le_add le_rfl <| Finset.sum_le_sum fun z _ ↦
        charge_outPMF_le_tinfo f G (next z) fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
  | .rand μ next, w, hw => by
      refine (charge_bind_le hw (fun _ ↦ μ) _).trans ?_
      rw [charge_const_eq_zero hw μ, zero_add]
      exact Finset.sum_le_sum fun z _ ↦
        charge_outPMF_le_tinfo f G (next z) fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg

private def singleCand {Y : Type*} (y : Y) : ListCand Y 0 := ⟨{y}, by simp⟩
private lemma singleCand_injective {Y : Type*} : Function.Injective (singleCand (Y := Y)) :=
  fun _ _ h ↦ Finset.singleton_inj.mp (congrArg ListCand.val h)

private lemma channelMutualInfo_map_singleCand {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (q : PMF Θ) (W : DiscreteChannel Θ Y) :
    channelMutualInfo q (fun θ ↦ (W θ).map singleCand) = channelMutualInfo q W := by
  have hout : channelOutputPMF q (fun θ ↦ (W θ).map singleCand) =
      (channelOutputPMF q W).map singleCand := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
  rw [channelMutualInfo_def, channelMutualInfo_def, hout,
    pmfShannonEntropyReal_map_of_injective _ singleCand_injective]
  simp_rw [pmfShannonEntropyReal_map_of_injective _ singleCand_injective]

private lemma listCov_map_singleCand {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (f : Θ → Y → Bool) (q : PMF Θ) (W : DiscreteChannel Θ Y) :
    listCov f q (fun θ ↦ (W θ).map singleCand) =
      ∑ θ : Θ, ∑ y : Y, (q θ).toReal * (W θ y).toReal * (if f θ y then 1 else 0) := by
  classical
  rw [listCov_def]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have hsub : ∀ L ∈ (Finset.univ : Finset (ListCand Y 0)),
      L ∉ Finset.univ.image (singleCand (Y := Y)) →
      (q θ).toReal * ((W θ).map singleCand L).toReal * cov f θ L.val = 0 := fun L _ hL ↦ by
    have h0 : (W θ).map singleCand L = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun y _ ↦ by
        have hne : L ≠ singleCand y := fun h ↦ hL (Finset.mem_image.mpr ⟨y, mem_univ y, h.symm⟩)
        simp [hne]
    simp [h0]
  rw [← Finset.sum_subset (Finset.subset_univ _) hsub,
    Finset.sum_image (fun _ _ _ _ h ↦ singleCand_injective h)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hm : ((W θ).map singleCand (singleCand y)).toReal = (W θ y).toReal := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y
      (fun _ _ hy' ↦ by simp [singleCand_injective.ne hy'.symm])
      (fun hm ↦ (hm (mem_univ y)).elim)]
    simp
  rw [hm]; simp [singleCand]

/-- Second noisy-verifier converse (expected verification count form): for any binary-input
channel `G` and any protocol `t` achieving acceptance probability at least `s`,
$\mathcal{R}_0(q, s) \le B_{\mathrm{aux}} + \mathbb{E}[N]\,\mathrm{cap}(G)$. -/
theorem prop8i_second_expected {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (q : PMF Θ) (t : Proto Θ Y Z)
    {s : ℝ} (hs : s ≤ t.pAcc f G q) :
    Rn f 0 q s ≤ t.baux f G (fun θ ↦ (q θ).toReal) + t.pEverifs f G q * infoCapacity G := by
  let Wout : DiscreteChannel Θ (ListCand Y 0) := fun θ ↦ (outPMF f G t θ).map singleCand
  have hcov : listCov f q Wout = t.pAcc f G q := by
    rw [listCov_map_singleCand, Proto.pAcc_def]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [acc_eq_sum_outPMF, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRn : Rn f 0 q s ≤ channelMutualInfo q (outPMF f G t) :=
    (Rn_le_of_le_listCov f 0 q (hcov ▸ hs)).trans_eq (channelMutualInfo_map_singleCand q _)
  exact hRn.trans <| charge_pmf_eq_mi q (outPMF f G t) ▸
    (charge_outPMF_le_tinfo f G t fun _ ↦ ENNReal.toReal_nonneg).trans
      (tinfo_le_baux_add_everifs f G t fun _ ↦ ENNReal.toReal_nonneg)

/-- Second noisy-verifier converse under pathwise verification cap `t.vdepth ≤ n`:
$\mathcal{R}_0(q, s) \le B_{\mathrm{aux}} + n\,\mathrm{cap}(G)$. -/
theorem prop8i_second {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (q : PMF Θ) (t : Proto Θ Y Z)
    {n : ℕ} (hv : t.vdepth ≤ n) {s : ℝ} (hs : s ≤ t.pAcc f G q) :
    Rn f 0 q s ≤ t.baux f G (fun θ ↦ (q θ).toReal) + n * infoCapacity G := by
  refine (prop8i_second_expected f G q t hs).trans (add_le_add le_rfl <|
    mul_le_mul_of_nonneg_right ?_ (infoCapacity_nonneg G))
  exact q.sum_toReal_mul_le Finset.univ (Nat.cast_nonneg n) fun θ _ ↦
    (t.everifs_le_vdepth f G θ).trans (by exact_mod_cast hv)

/-- Second noisy-verifier converse under almost-sure verification cap $N \le n$ `q`-almost surely:
$\mathcal{R}_0(q, s) \le B_{\mathrm{aux}} + n\,\mathrm{cap}(G)$. -/
theorem prop8i_second_as {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (q : PMF Θ) (t : Proto Θ Y Z)
    {n : ℕ} (has : ∀ θ ∈ q.support, t.haltLe f G θ n = 1) {s : ℝ} (hs : s ≤ t.pAcc f G q) :
    Rn f 0 q s ≤ t.baux f G (fun θ ↦ (q θ).toReal) + n * infoCapacity G := by
  have hpr := t.as_to_sure f G q n has
  have hpAcc : (t.prune n).pAcc f G q = t.pAcc f G q :=
    (show (t.prune n).pSucc f G q n = (t.prune n).pAcc f G q by
      simp_rw [Proto.pSucc_def, Proto.pAcc_def,
        Proto.succ_eq_acc_of_vdepth_le f G hpr.1]).symm.trans hpr.2.1
  rw [← hpr.2.2.2.2]; exact prop8i_second f G q (t.prune n) hpr.1 (hpAcc.symm ▸ hs)

/-- The exact binary verifier coincides with the zero-error binary symmetric channel. -/
theorem exactVerifier_eq_bsc_zero :
    exactVerifier = binarySymmetricChannel 0 le_rfl zero_le_one := by
  funext x; ext y
  apply (ENNReal.toReal_eq_toReal_iff' ((exactVerifier x).apply_ne_top y)
    ((binarySymmetricChannel 0 le_rfl zero_le_one x).apply_ne_top y)).mp
  rw [exactVerifier_apply, toReal_binarySymmetricChannel_apply]; cases x <;> cases y <;> simp

/-- The exact binary verifier has Shannon capacity `1` bit. -/
@[simp] theorem infoCapacity_exactVerifier : infoCapacity exactVerifier = 1 := by
  rw [exactVerifier_eq_bsc_zero, infoCapacity_binarySymmetricChannel,
    ← binEntropyBase2_eq_qaryEntropyBase, binEntropyBase2_zero, sub_zero]

/-- Under exact verification and `N ≤ n` `q`-almost surely, the capacity chain-rule bound yields
$\mathcal{R}_0(q, s) - n \le B_{\mathrm{aux}}$. -/
theorem exactVerifier_second_bound {Θ Y : Type*} {Z : Type u} [Fintype Θ] [Fintype Y] [Fintype Z]
    (f : Θ → Y → Bool) (q : PMF Θ) (t : Proto Θ Y Z) {n : ℕ}
    (has : ∀ θ ∈ q.support, t.haltLe f exactVerifier θ n = 1) {s : ℝ}
    (hs : s ≤ t.pAcc f exactVerifier q) :
    Rn f 0 q s - n ≤ t.baux f exactVerifier fun θ ↦ (q θ).toReal := by
  have h := prop8i_second_as f exactVerifier q t has hs
  rw [infoCapacity_exactVerifier, mul_one] at h; linarith

/-- The exact-verifier capacity bound $\mathcal{R}_0(q, s) - n$ never exceeds the exact list
rate–distortion frontier $\mathcal{R}_n(q, s)$. -/
theorem Rn_zero_sub_le_Rn {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) {s : ℝ} (hs : s ≤ 1) :
    Rn f 0 q s - n ≤ Rn f n q s := by
  obtain ⟨W, hW_cov, hW_mi⟩ := Rn_attained f n q hacc hs
  let d : Y := (hacc q.support_nonempty.some).choose
  let t : Proto Θ Y (ListCand Y n) := .call W fun L ↦ listProto d L.val.toList
  have hv : t.vdepth ≤ n := by
    simp only [t, Proto.vdepth_call]
    refine Finset.sup_le fun L _ ↦ (listProto_vdepth_le d L.val.toList).trans ?_
    rw [Finset.length_toList]; have hc := L.card_le; omega
  have hs_acc : s ≤ t.pAcc f exactVerifier q := by
    refine hW_cov.trans ?_; rw [listCov_def, Proto.pAcc_def]
    refine Finset.sum_le_sum fun θ _ ↦ ?_
    simp only [t, ← Proto.succ_eq_acc_of_vdepth_le f exactVerifier hv θ, Proto.succ_call,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun L _ ↦ ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (cov_le_listProto_succ (Z := ListCand Y n) d f L.val n L.card_le θ) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  have hbaux : t.baux f exactVerifier (fun θ ↦ (q θ).toReal) = Rn f n q s := by
    simp only [t, Proto.baux_call, listProto_baux (Z := ListCand Y n), Finset.sum_const_zero,
      add_zero, charge_pmf_eq_mi, hW_mi]
  have h := prop8i_second f exactVerifier q t hv hs_acc
  rw [infoCapacity_exactVerifier, mul_one, hbaux] at h; linarith

end NoisyConverses

/-! ### Theorem 13 & Appendices J–K: exact noisy ordering separation -/

section NoisyOrderingSeparation

/-- Uniform prior on the binary world space `Bool`. -/
def qBool : PMF Bool := PMF.uniformFintype Bool
lemma qBool_def : qBool = PMF.uniformFintype Bool := by rfl
@[simp] lemma toReal_qBool (θ : Bool) : (qBool θ).toReal = 1 / 2 := by
  rw [qBool_def, PMF.uniformFintype_apply]; norm_num
@[simp] lemma qBool_ne_zero (θ : Bool) : qBool θ ≠ 0 := by
  intro h; have := congrArg ENNReal.toReal h; simp at this
lemma mem_support_qBool (θ : Bool) : θ ∈ qBool.support :=
  (PMF.mem_support_iff qBool θ).mpr (qBool_ne_zero θ)

/-- Error probability $1 - \mathbb{P}(\mathrm{acc} = 1)$ on the uniform binary equality task under
the binary symmetric verifier with crossover probability `ε`. -/
def noisyErr {Z : Type*} [Fintype Z] (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : Proto Bool Bool Z) : ℝ :=
  1 - t.pAcc uniqAcc (binarySymmetricChannel ε hε0 hε1) qBool
lemma noisyErr_def {Z : Type*} [Fintype Z] (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : Proto Bool Bool Z) :
    noisyErr ε hε0 hε1 t = 1 - t.pAcc uniqAcc (binarySymmetricChannel ε hε0 hε1) qBool := by rfl

/-- The binary symmetric channel with crossover probability `ε` has capacity
`1 - binEntropyBase2 ε` bits. -/
theorem infoCapacity_bsc_eq_one_sub_binEntropyBase2 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    infoCapacity (binarySymmetricChannel ε hε0 hε1) = 1 - binEntropyBase2 ε := by
  rw [infoCapacity_binarySymmetricChannel, ← binEntropyBase2_eq_qaryEntropyBase]

private lemma haltLe_eq_one_of_vdepth_le {Θ Y Z : Type*} [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ {t : Proto Θ Y Z} {n : ℕ}, t.vdepth ≤ n → ∀ θ : Θ, t.haltLe f G θ n = 1
  | .stop _, _, _, _ => rfl
  | .verify _ _, 0, hv, _ => by simp at hv
  | .verify y next, n + 1, hv, θ => by
      simp only [Proto.vdepth_verify] at hv
      have ht := haltLe_eq_one_of_vdepth_le f G (n := n) (t := next true) (by omega) θ
      have hf := haltLe_eq_one_of_vdepth_le f G (n := n) (t := next false) (by omega) θ
      have hs := (G (f θ y)).sum_toReal_eq_one
      simp only [Proto.haltLe_verify_succ, Fintype.sum_bool] at hs ⊢; rw [ht, hf]; linarith
  | .call K next, n, hv, θ => by
      simp only [Proto.haltLe_call, haltLe_eq_one_of_vdepth_le f G
        ((Finset.le_sup (f := fun z' ↦ (next z').vdepth) (mem_univ _)).trans hv) θ, mul_one]
      exact (K θ).sum_toReal_eq_one
  | .rand μ next, n, hv, θ => by
      simp only [Proto.haltLe_rand, haltLe_eq_one_of_vdepth_le f G
        ((Finset.le_sup (f := fun z' ↦ (next z').vdepth) (mem_univ _)).trans hv) θ, mul_one]
      exact μ.sum_toReal_eq_one

private lemma coverageVal_zero_qBool :
    coverageVal uniqAcc 0 (fun θ : Bool ↦ (qBool θ).toReal) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [coverageVal_def]; refine Finset.sup'_le _ _ fun L _ ↦ ?_
    have hc := L.card_le; simp only [toReal_qBool, Fintype.sum_bool, cov_uniqAcc]
    by_cases ht : true ∈ L.val <;> by_cases hf : false ∈ L.val
    · exfalso
      have h2le := Finset.card_le_card (s := {true, false}) (t := L.val) fun b _ ↦ by
        cases b <;> assumption
      simp at h2le; omega
    all_goals simp [ht, hf]
  · refine le_trans ?_ (sum_cov_le_coverageVal uniqAcc 0 _ (singleCand true)); simp [singleCand]

/-- Single-candidate binary rate–distortion function on the uniform binary answer: for
$\delta \in [0, 1/2]$, $\mathcal{R}_0(q, 1 - \delta) = 1 - h_2(\delta)$. -/
theorem Rn_zero_qBool {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    Rn uniqAcc 0 qBool (1 - δ) = 1 - binEntropyBase2 δ := by
  refine le_antisymm ?_ ?_
  · let W : DiscreteChannel Bool (ListCand Bool 0) :=
      fun θ ↦ (binarySymmetricChannel δ hδ0 (by linarith) θ).map singleCand
    have hcov : 1 - δ ≤ listCov uniqAcc qBool W := by
      rw [listCov_map_singleCand]
      simp only [Fintype.sum_bool, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply]
      norm_num; linarith
    calc Rn uniqAcc 0 qBool (1 - δ) ≤ channelMutualInfo qBool W :=
          Rn_le_of_le_listCov uniqAcc 0 qBool hcov
      _ = channelMutualInfo qBool (binarySymmetricChannel δ hδ0 (by linarith)) :=
          channelMutualInfo_map_singleCand qBool _
      _ = 1 - binEntropyBase2 δ := by
          rw [qBool_def, channelMutualInfo_uniformFintype_binarySymmetricChannel,
            ← binEntropyBase2_eq_qaryEntropyBase]
  · have hd := thm2_dual_weak uniqAcc 0 qBool (fun θ ↦ ⟨θ, by simp⟩) (s := 1 - δ)
      ⟨by linarith, by linarith⟩ (r := qBool) Set.Subset.rfl
    rw [klPMF_self, sub_zero, coverageVal_zero_qBool] at hd
    refine le_trans (le_of_eq ?_) hd
    rcases eq_or_lt_of_le hδ1 with rfl | hlt
    · rw [klp_of_le (by norm_num : (1 : ℝ) - 1 / 2 ≤ 1 / 2),
        show (1 : ℝ) / 2 = 2⁻¹ by norm_num, binEntropyBase2_half, sub_self]
    · rw [klp_of_lt (by linarith : (1 : ℝ) / 2 < 1 - δ), klb_eq_logb]
      rcases eq_or_lt_of_le hδ0 with rfl | hpos
      · simp [binEntropyBase2_zero, div_eq_mul_inv]
      · rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, show (1 : ℝ) / 2 = 2⁻¹ by norm_num,
          div_inv_eq_mul, div_inv_eq_mul, show (1 : ℝ) - (1 - δ) = δ by ring,
          logb_two_mul (by linarith) two_ne_zero, logb_two_mul hpos.ne' two_ne_zero,
          logb_two_two, ← binEntropyBase2_one_sub δ, binEntropyBase2_eq_logb (1 - δ),
          show (1 : ℝ) - (1 - δ) = δ by ring]
        ring

/-- Interleaved auxiliary-information lower bound under pathwise cap `vdepth ≤ 1`: for any finite
reply alphabet `Z`, error at most $\delta \in [0, \varepsilon]$ requires at least
$h_2(\varepsilon) - h_2(\delta)$ bits. -/
theorem thm13_inter_lower {Z : Type u} [Fintype Z] {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (t : Proto Bool Bool Z) (hv : t.vdepth ≤ 1)
    (herr : noisyErr ε hε0 (by linarith) t ≤ δ) :
    binEntropyBase2 ε - binEntropyBase2 δ ≤
      t.baux uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) fun θ ↦ (qBool θ).toReal := by
  have hs : 1 - δ ≤ t.pAcc uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) qBool := by
    rw [noisyErr_def] at herr; linarith
  have h := prop8i_second uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) qBool t hv hs
  have hcap := infoCapacity_bsc_eq_one_sub_binEntropyBase2 hε0 (by linarith : ε ≤ 1)
  rw [Rn_zero_qBool hδ0 (hδε.trans hε1.le), hcap] at h
  simp only [Nat.cast_one, one_mul] at h; linarith

/-- Interleaved auxiliary-information lower bound under almost-sure cap $N \le 1$. -/
theorem thm13_inter_lower_as {Z : Type u} [Fintype Z] {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (t : Proto Bool Bool Z)
    (has : ∀ θ ∈ qBool.support,
      t.haltLe uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) θ 1 = 1)
    (herr : noisyErr ε hε0 (by linarith) t ≤ δ) :
    binEntropyBase2 ε - binEntropyBase2 δ ≤
      t.baux uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) fun θ ↦ (qBool θ).toReal := by
  have hs : 1 - δ ≤ t.pAcc uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) qBool := by
    rw [noisyErr_def] at herr; linarith
  have h := prop8i_second_as uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) qBool t has hs
  have hcap := infoCapacity_bsc_eq_one_sub_binEntropyBase2 hε0 (by linarith : ε ≤ 1)
  rw [Rn_zero_qBool hδ0 (hδε.trans hε1.le), hcap] at h
  simp only [Nat.cast_one, one_mul] at h; linarith

private def testP (ε δ : ℝ) : ℝ := (ε - δ) / (1 - 2 * δ)
private lemma testP_spec {ε δ : ℝ} (hε1 : ε < 1 / 2) (hδε : δ ≤ ε) :
    0 ≤ testP ε δ ∧ testP ε δ ≤ 1 ∧ testP ε δ * (1 - 2 * δ) = ε - δ := by
  have hd : 0 < 1 - 2 * δ := by linarith
  exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith),
    div_mul_cancel₀ _ hd.ne'⟩
private def residProb (ε δ : ℝ) (x : Bool) : ℝ :=
  if x then testP ε δ * (1 - δ) / ε else testP ε δ * δ / (1 - ε)
private lemma residProb_bounds {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε) (x : Bool) : 0 ≤ residProb ε δ x ∧ residProb ε δ x ≤ 1 := by
  obtain ⟨hp0, _, _⟩ := testP_spec hε1 hδε
  cases x <;> simp only [residProb, ite_true, Bool.false_eq_true, ite_false]
  · exact ⟨div_nonneg (mul_nonneg hp0 hδ0) (by linarith),
      (div_le_one (by linarith : 0 < 1 - ε)).mpr (by nlinarith)⟩
  · exact ⟨div_nonneg (mul_nonneg hp0 (by linarith)) hε0.le,
      (div_le_one hε0).mpr (by nlinarith)⟩

/-- Interleaved rate–distortion test-channel protocol: query `true` first, then observe the
reverse test-channel description of the residual error `θ != b` and output `b != xh`. -/
def interProto (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1 / 2) (_hδ0 : 0 ≤ δ) (_hδε : δ ≤ ε) :
    Proto Bool Bool Bool :=
  .verify true fun b ↦
    .call (fun θ ↦ InformationTheory.bernoulliPMF (residProb ε δ (bne θ b)))
      fun xh ↦ .stop (bne b xh)

/-- Interleaved achievability: `interProto` makes one verification, achieves error `δ`, and uses
causal auxiliary information `binEntropyBase2 ε - binEntropyBase2 δ`. -/
theorem thm13_inter_achieve {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε) :
    let t := interProto ε δ hε0 hε1 hδ0 hδε
    t.vdepth ≤ 1 ∧ noisyErr ε hε0.le (by linarith) t = δ ∧
      t.baux uniqAcc (binarySymmetricChannel ε hε0.le (by linarith)) (fun θ ↦ (qBool θ).toReal) =
        binEntropyBase2 ε - binEntropyBase2 δ := by
  dsimp only; obtain ⟨hp0, hp1, hpe⟩ := testP_spec hε1 hδε
  have h1ε : (1 : ℝ) - ε ≠ 0 := by linarith
  have hεne : ε ≠ 0 := hε0.ne'
  have hb (x b' : Bool) :
      (InformationTheory.bernoulliPMF (residProb ε δ x) b').toReal =
        if b' then residProb ε δ x else 1 - residProb ε δ x :=
    toReal_bernoulliPMF_apply
      (residProb_bounds hε0 hε1 hδ0 hδε x).1 (residProb_bounds hε0 hε1 hδ0 hδε x).2 b'
  refine ⟨by simp [interProto], ?_, ?_⟩
  · rw [noisyErr_def, Proto.pAcc_def]
    simp only [interProto, Fintype.sum_bool, toReal_qBool, Proto.acc_verify, Proto.acc_call,
      Proto.acc_stop, uniqAcc_def, toReal_binarySymmetricChannel_apply, hb]
    simp only [residProb]; norm_num; field_simp; nlinarith
  · set G := binarySymmetricChannel ε hε0.le (by linarith)
    have hbranch : ∀ b : Bool,
        charge (fun θ ↦ (qBool θ).toReal * (G (uniqAcc θ true) b).toReal)
          (fun θ ↦ InformationTheory.bernoulliPMF (residProb ε δ (bne θ b))) =
          (binEntropyBase2 ε - binEntropyBase2 δ) / 2 := fun b ↦ by
      rw [charge_eq_hunn fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        Fintype.sum_bool]
      cases b
      · rw [hunn_of_bool _ (1 / 2) ε (by norm_num)
            (by
              simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply]
              norm_num)
            (by
              simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply]
              norm_num),
          hunn_of_bool _ (testP ε δ / 2) (1 - δ) (by linarith)
            (by simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply,
              hb]; simp only [residProb]; norm_num; field_simp)
            (by simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply,
              hb]; simp only [residProb]; norm_num; field_simp),
          hunn_of_bool _ ((1 - testP ε δ) / 2) δ (by linarith)
            (by simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply,
              hb]; simp only [residProb]; norm_num; field_simp; nlinarith)
            (by simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply,
              hb]; simp only [residProb]; norm_num; field_simp; nlinarith),
          binEntropyBase2_one_sub]; ring
      · rw [hunn_of_bool _ (1 / 2) (1 - ε) (by norm_num)
            (by
              simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply]
              norm_num)
            (by
              simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply]
              norm_num),
          hunn_of_bool _ (testP ε δ / 2) δ (by linarith)
            (by simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply,
              hb]; simp only [residProb]; norm_num; field_simp)
            (by simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply,
              hb]; simp only [residProb]; norm_num; field_simp),
          hunn_of_bool _ ((1 - testP ε δ) / 2) (1 - δ) (by linarith)
            (by simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply,
              hb]; simp only [residProb]; norm_num; field_simp; nlinarith)
            (by simp only [G, toReal_qBool, uniqAcc_def, toReal_binarySymmetricChannel_apply,
              hb]; simp only [residProb]; norm_num; field_simp; nlinarith),
          binEntropyBase2_one_sub, binEntropyBase2_one_sub]; ring
    simp only [interProto, Proto.baux_verify, Proto.baux_call, Proto.baux_stop,
      Finset.sum_const_zero, add_zero, Fintype.sum_bool, hbranch]; ring

/-- Exact interleaved auxiliary-information minimum under pathwise cap `vdepth ≤ 1`. -/
theorem thm13_inter_isLeast {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε) :
    IsLeast {x : ℝ | ∃ t : Proto Bool Bool Bool, t.vdepth ≤ 1 ∧
      noisyErr ε hε0.le (by linarith) t ≤ δ ∧
      x = t.baux uniqAcc (binarySymmetricChannel ε hε0.le (by linarith))
        fun θ ↦ (qBool θ).toReal} (binEntropyBase2 ε - binEntropyBase2 δ) := by
  have ha := thm13_inter_achieve hε0 hε1 hδ0 hδε
  refine ⟨⟨interProto ε δ hε0 hε1 hδ0 hδε, ha.1, ha.2.1.le, ha.2.2.symm⟩, ?_⟩
  rintro _ ⟨t, hv, herr, rfl⟩; exact thm13_inter_lower hε0.le hε1 hδ0 hδε t hv herr

/-- Exact interleaved auxiliary-information minimum under almost-sure cap $N \le 1$. -/
theorem thm13_inter_isLeast_as {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε) :
    IsLeast {x : ℝ | ∃ t : Proto Bool Bool Bool,
      (∀ θ ∈ qBool.support,
        t.haltLe uniqAcc (binarySymmetricChannel ε hε0.le (by linarith)) θ 1 = 1) ∧
      noisyErr ε hε0.le (by linarith) t ≤ δ ∧
      x = t.baux uniqAcc (binarySymmetricChannel ε hε0.le (by linarith))
        fun θ ↦ (qBool θ).toReal} (binEntropyBase2 ε - binEntropyBase2 δ) := by
  have ha := thm13_inter_achieve hε0 hε1 hδ0 hδε
  refine ⟨⟨interProto ε δ hε0 hε1 hδ0 hδε,
    fun θ _ ↦ haltLe_eq_one_of_vdepth_le uniqAcc _ ha.1 θ, ha.2.1.le, ha.2.2.symm⟩, ?_⟩
  rintro _ ⟨t, has, herr, rfl⟩; exact thm13_inter_lower_as hε0.le hε1 hδ0 hδε t has herr

/-- Bayes error after one binary symmetric observation from posterior `p` when $\varepsilon \le
1/2$. -/
theorem bayes_error_bsc (p : ℝ) {ε : ℝ} (hε1 : ε ≤ 1 / 2) :
    min (p * (1 - ε)) ((1 - p) * ε) + min (p * ε) ((1 - p) * (1 - ε)) =
      min (min p (1 - p)) ε := by
  rcases le_total p ε with h1 | h1
  · rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith),
      min_eq_left (by linarith : p ≤ 1 - p), min_eq_left h1]; ring
  · rcases le_total p (1 - ε) with h2 | h2
    · rw [min_eq_right (by nlinarith), min_eq_left (by nlinarith),
        min_eq_right (le_min h1 (by linarith) : ε ≤ min p (1 - p))]; ring
    · rw [min_eq_right (by nlinarith), min_eq_right (by nlinarith),
        min_eq_right (by linarith : 1 - p ≤ p), min_eq_left (by linarith : 1 - p ≤ ε)]; ring

/-- Residual Bayes error mass after one binary symmetric verification with flip rate `ε` on
binary world weights `w`. -/
def emin (ε : ℝ) (w : Bool → ℝ) : ℝ :=
  min (min (w false) (w true)) (ε * (w false + w true))
lemma emin_def (ε : ℝ) (w : Bool → ℝ) :
    emin ε w = min (min (w false) (w true)) (ε * (w false + w true)) := by rfl
lemma emin_smul (ε : ℝ) (w : Bool → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    emin ε (fun θ ↦ w θ * a) = a * emin ε w := by
  simp only [emin_def, mul_min_of_nonneg _ _ ha]; congr 1 <;> [congr 1 <;> ring; ring]
private lemma stopVal_uniqAcc_bool (w : Bool → ℝ) :
    stopVal uniqAcc w = max (w false) (w true) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [stopVal_def]; exact Finset.sup'_le _ _ fun y _ ↦ by cases y <;> simp [uniqAcc_def]
  · simpa [Fintype.sum_bool, uniqAcc_def] using stop_le_stopVal uniqAcc w false
  · simpa [Fintype.sum_bool, uniqAcc_def] using stop_le_stopVal uniqAcc w true
private lemma max_add_max_le {A B C D X : ℝ} (h1 : A + C ≤ X) (h2 : A + D ≤ X) (h3 : B + C ≤ X)
    (h4 : B + D ≤ X) : max A B + max C D ≤ X := by
  rcases max_cases A B with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases max_cases C D with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
    rw [ha, hc] <;> assumption
private lemma targetOnly_succ_zero_le (G : DiscreteChannel Bool Bool) :
    ∀ {u : Proto Bool Bool PUnit.{1}}, u.IsTargetOnly → ∀ {w : Bool → ℝ}, (∀ θ, 0 ≤ w θ) →
      ∑ θ : Bool, w θ * u.succ uniqAcc G θ 0 ≤ max (w false) (w true)
  | .stop y, _, _, _ => by cases y <;> simp [uniqAcc_def]
  | .verify _ _, _, _, hw => by simp [le_max_of_le_left (hw false)]
  | .call _ _, h, _, _ => h.elim
  | .rand μ _, h, _, hw => by
      have hμ : (μ PUnit.unit).toReal = 1 := by simpa using μ.sum_toReal_eq_one
      simpa [hμ] using targetOnly_succ_zero_le G (h PUnit.unit) hw
private lemma targetOnly_succ_one_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ∀ {u : Proto Bool Bool PUnit.{1}}, u.IsTargetOnly → ∀ {w : Bool → ℝ}, (∀ θ, 0 ≤ w θ) →
      ∑ θ : Bool, w θ * u.succ uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) θ 1 ≤
        w false + w true - min (min (w false) (w true)) (ε * (w false + w true))
  | .stop y, _, w, _ => by
      cases y <;> simp only [Fintype.sum_bool, Proto.succ_stop, uniqAcc_def] <;> norm_num <;>
        linarith [min_le_left (w false) (w true), min_le_right (w false) (w true),
          min_le_left (min (w false) (w true)) (ε * (w false + w true))]
  | .verify y next, h, w, hw => by
      set G := binarySymmetricChannel ε hε0 (by linarith)
      have hw0 := hw false; have hw1 := hw true
      have hcomm : ∑ θ : Bool, w θ * (Proto.verify y next).succ uniqAcc G θ 1 =
          ∑ b : Bool, ∑ θ : Bool, (w θ * (G (uniqAcc θ y) b).toReal) *
            (next b).succ uniqAcc G θ 0 := by
        simp only [Proto.succ_verify_succ, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm, Fintype.sum_bool]
      have ht := targetOnly_succ_zero_le G h.1 (w := fun θ ↦ w θ * (G (uniqAcc θ y) true).toReal)
        fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
      have hf := targetOnly_succ_zero_le G h.2 (w := fun θ ↦ w θ * (G (uniqAcc θ y) false).toReal)
        fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
      refine (add_le_add ht hf).trans ?_
      cases y <;> simp only [G, uniqAcc_def, toReal_binarySymmetricChannel_apply] <;> norm_num <;>
        apply max_add_max_le <;>
        nlinarith [min_le_left (w false) (w true), min_le_right (w false) (w true),
          min_le_left (min (w false) (w true)) (ε * (w false + w true)),
          min_le_right (min (w false) (w true)) (ε * (w false + w true))]
  | .call _ _, h, _, _ => h.elim
  | .rand μ _, h, _, hw => by
      have hμ : (μ PUnit.unit).toReal = 1 := by simpa using μ.sum_toReal_eq_one
      simpa [hμ] using targetOnly_succ_one_le hε0 hε1 (h PUnit.unit) hw

/-- Exact target-only one-query benchmark on `Bool` under the binary symmetric verifier. -/
theorem Vg_one_bsc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) {w : Bool → ℝ} (hw : ∀ θ, 0 ≤ w θ) :
    Vg uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) 1 w =
      w false + w true - min (min (w false) (w true)) (ε * (w false + w true)) := by
  refine le_antisymm ?_ ?_
  · rw [← bestTargetProto_succMass (Z := PUnit.{1}) uniqAcc _ 1 w]
    exact targetOnly_succ_one_le hε0 hε1 (bestTargetProto_isTargetOnly uniqAcc _ 1 w) hw
  · have hstop : w false + w true - min (w false) (w true) ≤
        Vg uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) 1 w := by
      refine le_trans ?_ (stopVal_le_Vg uniqAcc _ w 1); rw [stopVal_uniqAcc_bool]
      rcases le_total (w false) (w true) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; linarith
      · rw [min_eq_right hle, max_eq_left hle]; linarith
    have hq : w false + w true - ε * (w false + w true) ≤
        Vg uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) 1 w := by
      let u : Proto Bool Bool PUnit.{1} := .verify true fun b ↦ .stop b
      refine le_trans (le_of_eq ?_)
        (prop1_upper_blind uniqAcc _ u (Proto.IsTargetOnly.isBlind ⟨trivial, trivial⟩) w hw 1)
      simp only [u, Fintype.sum_bool, Proto.succ_verify_succ, Proto.succ_stop, uniqAcc_def,
        toReal_binarySymmetricChannel_apply]; norm_num; ring
    rcases le_total (min (w false) (w true)) (ε * (w false + w true)) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]

/-- On the uniform binary noisy instance at zero error ($\delta = 0$), optimizing the reference
prior `r` in the first noisy converse yields $-\log_2(1 - \varepsilon)$, which is strictly smaller
than the exact interleaved cost $h_2(\varepsilon)$ given by the second noisy converse. -/
theorem prop8i_first_sup_zero_error {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    sSup {x : ℝ | ∃ r : PMF Bool, qBool.support ⊆ r.support ∧
        x = klp 1 (Vg uniqAcc (binarySymmetricChannel ε hε0.le (by linarith)) 1
          (fun θ ↦ (r θ).toReal)) - klPMF qBool r} = -Real.logb 2 (1 - ε) ∧
      -Real.logb 2 (1 - ε) < binEntropyBase2 ε := by
  set G := binarySymmetricChannel ε hε0.le (by linarith)
  have hklp : klp 1 (1 - ε) = -Real.logb 2 (1 - ε) := by
    rw [klp_of_lt (by linarith), klb_eq_logb, sub_self, zero_mul, add_zero, one_mul, one_div,
      logb_two_inv]
  have hVq : Vg uniqAcc G 1 (fun θ ↦ (qBool θ).toReal) = 1 - ε := by
    rw [Vg_one_bsc hε0.le hε1.le (fun _ ↦ ENNReal.toReal_nonneg)]
    simp only [toReal_qBool]; rw [min_self, show ε * (1 / 2 + 1 / 2) = ε by ring,
      min_eq_right hε1.le]; ring
  have hbd : ∀ r : PMF Bool, qBool.support ⊆ r.support →
      klp 1 (Vg uniqAcc G 1 (fun θ ↦ (r θ).toReal)) - klPMF qBool r ≤ -Real.logb 2 (1 - ε) := by
    intro r hqr
    have hrsum : (r false).toReal + (r true).toReal = 1 := by
      simpa [Fintype.sum_bool, add_comm] using r.sum_toReal_eq_one
    have hVr : 1 - ε ≤ Vg uniqAcc G 1 (fun θ ↦ (r θ).toReal) := by
      rw [Vg_one_bsc hε0.le hε1.le (fun _ ↦ ENNReal.toReal_nonneg), hrsum]
      linarith [min_le_right (min (r false).toReal (r true).toReal) (ε * 1)]
    have hVr1 : Vg uniqAcc G 1 (fun θ ↦ (r θ).toReal) ≤ 1 := by
      rw [Vg_one_bsc hε0.le hε1.le (fun _ ↦ ENNReal.toReal_nonneg), hrsum]
      linarith [show 0 ≤ min (min (r false).toReal (r true).toReal) (ε * 1) from
        le_min (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by linarith)]
    linarith [klp_antitone_right zero_le_one le_rfl (by linarith) hVr hVr1, klPMF_nonneg hqr]
  refine ⟨le_antisymm
    (csSup_le ⟨_, qBool, Set.Subset.rfl, rfl⟩ fun _ ⟨r, hqr, hx⟩ ↦ hx ▸ hbd r hqr)
    (le_csSup ⟨_, fun _ ⟨r, hqr, hx⟩ ↦ hx ▸ hbd r hqr⟩
      ⟨qBool, Set.Subset.rfl, by rw [hVq, klPMF_self, sub_zero, hklp]⟩), ?_⟩
  rw [binEntropyBase2_eq_logb]; nlinarith [logb_two_lt hε0 (by linarith : ε < 1 - ε)]

private def crossEnt (x y : ℝ) : ℝ := -x * Real.logb 2 y - (1 - x) * Real.logb 2 (1 - y)
private lemma crossEnt_affine (x y : ℝ) :
    crossEnt x y = -Real.logb 2 (1 - y) + x * (Real.logb 2 (1 - y) - Real.logb 2 y) := by
  simp only [crossEnt]; ring
private lemma crossEnt_self (x : ℝ) : crossEnt x x = binEntropyBase2 x :=
  (binEntropyBase2_eq_logb x).symm
private lemma binEntropyBase2_le_crossEnt {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y < 1) : binEntropyBase2 x ≤ crossEnt x y := by
  have h := klb_nonneg hx0 hx1 hy0.le hy1.le (fun h0 ↦ absurd h0 hy0.ne')
    (fun h1 ↦ absurd h1 hy1.ne)
  rw [klb_eq_logb, mul_logb_two_div x hy0.ne', mul_logb_two_div (1 - x) (by linarith)] at h
  rw [binEntropyBase2_eq_logb, crossEnt]; linarith
private lemma crossEnt_strictAnti {ε x y : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hx : 0 < x)
    (hxy : x < y) (hyε : y ≤ ε) : crossEnt ε y < crossEnt ε x := by
  have hy : 0 < y := hx.trans hxy
  have h1 : 1 - x / y < Real.log (y / x) := by
    have := Real.log_lt_sub_one_of_pos (div_pos hx hy)
      fun h ↦ by rw [div_eq_one_iff_eq hy.ne'] at h; linarith
    rw [Real.log_div hx.ne' hy.ne'] at this; rw [Real.log_div hy.ne' hx.ne']; linarith
  have h2 : 1 - (1 - x) / (1 - y) ≤ Real.log ((1 - y) / (1 - x)) := by
    simpa [inv_div] using Real.one_sub_inv_le_log_of_pos
      (div_pos (by linarith : 0 < 1 - y) (by linarith : 0 < 1 - x))
  have h3 : 0 ≤ ε * (1 - x / y) + (1 - ε) * (1 - (1 - x) / (1 - y)) := by
    have e : ε * (1 - x / y) + (1 - ε) * (1 - (1 - x) / (1 - y)) =
        (y - x) * (ε - y) / (y * (1 - y)) := by
      have : 1 - y ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hy.le (by linarith))
  have e : crossEnt ε x - crossEnt ε y =
      (ε * Real.log (y / x) + (1 - ε) * Real.log ((1 - y) / (1 - x))) / Real.log 2 := by
    simp only [crossEnt, Real.logb]
    rw [Real.log_div hy.ne' hx.ne', Real.log_div (by linarith) (by linarith)]; ring
  have hpos : 0 < ε * Real.log (y / x) + (1 - ε) * Real.log ((1 - y) / (1 - x)) := by
    nlinarith [mul_lt_mul_of_pos_left h1 hε0,
      mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - ε)]
  linarith [div_pos hpos log_two_pos]
private lemma crossEnt_anti {ε x y : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hx : 0 < x)
    (hxy : x ≤ y) (hyε : y ≤ ε) : crossEnt ε y ≤ crossEnt ε x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (crossEnt_strictAnti hε0 hε1 hx hlt hyε).le

/-- Equivalence of the slope form and cross-entropy form of the upfront tangent equation on
$(0, 1)$. -/
theorem tangent_eq_alt_iff {ε v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    binEntropyBase2 v + (ε - v) * Real.logb 2 ((1 - v) / v) = 1 ↔
      -ε * Real.logb 2 v - (1 - ε) * Real.logb 2 (1 - v) = 1 := by
  have heq : binEntropyBase2 v + (ε - v) * Real.logb 2 ((1 - v) / v) =
      -ε * Real.logb 2 v - (1 - ε) * Real.logb 2 (1 - v) := by
    rw [binEntropyBase2_eq_logb, logb_two_div (by linarith) hv0.ne']; ring
  rw [heq]

private lemma exists_vEps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ v, 0 < v ∧ v < ε ∧ binEntropyBase2 v + (ε - v) * Real.logb 2 ((1 - v) / v) = 1 := by
  set a := min (ε / 2) ((2 : ℝ) ^ (-1 / ε))
  have ha0 : 0 < a := lt_min (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  have haε : a < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlga : Real.logb 2 a ≤ -1 / ε :=
    (logb_two_le ha0 (min_le_right _ _)).trans_eq (logb_two_rpow _)
  have hCEa : 1 ≤ crossEnt ε a := by
    have h1 : Real.logb 2 (1 - a) ≤ 0 := by
      simpa using logb_two_le (by linarith) (by linarith : 1 - a ≤ 1)
    have h2 : ε * Real.logb 2 a ≤ -1 := by
      have := mul_le_mul_of_nonneg_left hlga hε0.le
      rwa [show ε * (-1 / ε) = -1 by field_simp] at this
    simp only [crossEnt]; nlinarith
  have hcont : ContinuousOn (fun v ↦ crossEnt ε v) (Set.Icc a ε) := by
    have heq : (fun v ↦ crossEnt ε v) = fun v ↦
        -ε * (Real.log v / Real.log 2) - (1 - ε) * (Real.log (1 - v) / Real.log 2) := by
      funext v; simp only [crossEnt, Real.logb]
    rw [heq]
    have hlog1 : ContinuousOn Real.log (Set.Icc a ε) :=
      Real.continuousOn_log.mono fun v hv ↦ (lt_of_lt_of_le ha0 hv.1).ne'
    have hlog2 : ContinuousOn (fun v ↦ Real.log (1 - v)) (Set.Icc a ε) :=
      (continuousOn_const.sub continuousOn_id).log fun v hv h0 ↦ by
        have : (1 : ℝ) - v = 0 := h0; linarith [hv.2]
    exact (continuousOn_const.mul (hlog1.div_const _)).sub
      (continuousOn_const.mul (hlog2.div_const _))
  have hh2 : binEntropyBase2 ε < 1 := binEntropyBase2_lt_one (by linarith)
  obtain ⟨v, ⟨hva, hvε⟩, hv⟩ := intermediate_value_Icc' haε.le hcont
    ⟨by rw [crossEnt_self]; exact hh2.le, hCEa⟩
  dsimp only at hv
  have hv0 : 0 < v := lt_of_lt_of_le ha0 hva
  have hvne : v ≠ ε := fun h ↦ by rw [h, crossEnt_self] at hv; linarith
  exact ⟨v, hv0, lt_of_le_of_ne hvε hvne, (tangent_eq_alt_iff hv0 (by linarith)).mpr hv⟩

/-- Unique tangent point $v_\varepsilon \in (0, \varepsilon)$ solving
$h_2(v) + (\varepsilon - v) \log_2((1 - v)/v) = 1$ for $0 < \varepsilon < 1/2$. -/
def vEps (ε : ℝ) : ℝ := Classical.epsilon fun v ↦
  0 < v ∧ v < ε ∧ binEntropyBase2 v + (ε - v) * Real.logb 2 ((1 - v) / v) = 1
theorem vEps_mem_Ioo {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : vEps ε ∈ Set.Ioo 0 ε :=
  have h := Classical.epsilon_spec (exists_vEps hε0 hε1); ⟨h.1, h.2.1⟩
theorem vEps_eq_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    binEntropyBase2 (vEps ε) + (ε - vEps ε) * Real.logb 2 ((1 - vEps ε) / vEps ε) = 1 :=
  (Classical.epsilon_spec (exists_vEps hε0 hε1)).2.2
theorem vEps_alt_eq_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    -ε * Real.logb 2 (vEps ε) - (1 - ε) * Real.logb 2 (1 - vEps ε) = 1 := by
  obtain ⟨hv0, hvε⟩ := vEps_mem_Ioo hε0 hε1
  exact (tangent_eq_alt_iff hv0 (by linarith)).mp (vEps_eq_one hε0 hε1)
theorem vEps_unique {ε v : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hv0 : 0 < v) (hvε : v < ε)
    (h : binEntropyBase2 v + (ε - v) * Real.logb 2 ((1 - v) / v) = 1) : v = vEps ε := by
  obtain ⟨a0, a1⟩ := vEps_mem_Ioo hε0 hε1
  have hC1 : crossEnt ε v = 1 := (tangent_eq_alt_iff hv0 (by linarith)).mp h
  have hC2 : crossEnt ε (vEps ε) = 1 := vEps_alt_eq_one hε0 hε1
  rcases lt_trichotomy v (vEps ε) with hlt | heq | hgt
  · linarith [crossEnt_strictAnti hε0 (by linarith) hv0 hlt a1.le]
  · exact heq
  · linarith [crossEnt_strictAnti hε0 (by linarith) a0 hgt hvε.le]
theorem vEps_alt_unique {ε v : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hv0 : 0 < v) (hvε : v < ε)
    (h : -ε * Real.logb 2 v - (1 - ε) * Real.logb 2 (1 - v) = 1) : v = vEps ε :=
  vEps_unique hε0 hε1 hv0 hvε ((tangent_eq_alt_iff hv0 (by linarith)).mpr h)

/-- Optimal causal auxiliary information $B_{\mathrm{upfront}}(\varepsilon, \delta)$ when all
auxiliary calls must precede the noisy verification query. -/
def bUpfront (ε δ : ℝ) : ℝ :=
  if δ ≤ vEps ε then 1 - binEntropyBase2 δ
  else (ε - δ) * Real.logb 2 ((1 - vEps ε) / vEps ε)
lemma bUpfront_def (ε δ : ℝ) :
    bUpfront ε δ = if δ ≤ vEps ε then 1 - binEntropyBase2 δ
      else (ε - δ) * Real.logb 2 ((1 - vEps ε) / vEps ε) := by rfl

private lemma baux_eq_zero_of_isTargetOnly {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ {t : Proto Θ Y Z}, t.IsTargetOnly → ∀ w : Θ → ℝ, t.baux f G w = 0
  | .stop _, _, _ => rfl
  | .verify _ _, h, _ => by
      simp [baux_eq_zero_of_isTargetOnly f G h.1, baux_eq_zero_of_isTargetOnly f G h.2]
  | .call _ _, h, _ => h.elim
  | .rand _ _, h, _ => Finset.sum_eq_zero fun z _ ↦ baux_eq_zero_of_isTargetOnly f G (h z) _
private lemma prune_isTargetOnly {Θ Y Z : Type*} :
    ∀ {t : Proto Θ Y Z} (n : ℕ), t.IsTargetOnly → (t.prune n).IsTargetOnly
  | .stop _, _, _ => trivial | .verify _ _, 0, _ => trivial
  | .verify _ _, n + 1, h => ⟨prune_isTargetOnly n h.1, prune_isTargetOnly n h.2⟩
  | .call _ _, _, h => h.elim | .rand _ _, n, h => fun z ↦ prune_isTargetOnly n (h z)
private lemma prune_isSourceFirst {Θ Y Z : Type*} :
    ∀ {t : Proto Θ Y Z} (n : ℕ), t.IsSourceFirst → (t.prune n).IsSourceFirst
  | .stop _, _, _ => trivial | .verify _ _, 0, _ => trivial
  | .verify _ _, n + 1, h => ⟨prune_isTargetOnly n h.1, prune_isTargetOnly n h.2⟩
  | .call _ _, n, h => fun z ↦ prune_isSourceFirst n (h z)
  | .rand _ _, n, h => fun z ↦ prune_isSourceFirst n (h z)
/-- Sum of a leaf potential `Φ` weighted by branch reach probabilities along a protocol tree. -/
def leafSum {Θ Y Z : Type*} [Fintype Z] (Φ : (Θ → ℝ) → ℝ) :
    Proto Θ Y Z → (Θ → ℝ) → ℝ
  | .stop _, w | .verify _ _, w => Φ w
  | .call K next, w => ∑ z : Z, leafSum Φ (next z) fun θ ↦ w θ * (K θ z).toReal
  | .rand μ next, w => ∑ z : Z, leafSum Φ (next z) fun θ ↦ w θ * (μ z).toReal
@[simp] lemma leafSum_stop {Θ Y Z : Type*} [Fintype Z] (Φ : (Θ → ℝ) → ℝ) (y : Y)
    (w : Θ → ℝ) : leafSum Φ (.stop y : Proto Θ Y Z) w = Φ w := by rfl
@[simp] lemma leafSum_verify {Θ Y Z : Type*} [Fintype Z] (Φ : (Θ → ℝ) → ℝ) (y : Y)
    (next : Bool → Proto Θ Y Z) (w : Θ → ℝ) :
    leafSum Φ (.verify y next) w = Φ w := by rfl
@[simp] lemma leafSum_call {Θ Y Z : Type*} [Fintype Z] (Φ : (Θ → ℝ) → ℝ)
    (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) (w : Θ → ℝ) :
    leafSum Φ (.call K next) w =
      ∑ z : Z, leafSum Φ (next z) fun θ ↦ w θ * (K θ z).toReal := by rfl
@[simp] lemma leafSum_rand {Θ Y Z : Type*} [Fintype Z] (Φ : (Θ → ℝ) → ℝ) (μ : PMF Z)
    (next : Z → Proto Θ Y Z) (w : Θ → ℝ) :
    leafSum Φ (.rand μ next) w =
      ∑ z : Z, leafSum Φ (next z) fun θ ↦ w θ * (μ z).toReal := by rfl
private lemma sum_kernel_mass {Θ α : Type*} [Fintype Θ] [Fintype α] (w : Θ → ℝ)
    (K : DiscreteChannel Θ α) : ∑ a : α, ∑ θ : Θ, w θ * (K θ a).toReal = ∑ θ : Θ, w θ := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [← Finset.mul_sum, (K θ).sum_toReal_eq_one, mul_one]
private lemma baux_isSourceFirst {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ {t : Proto Θ Y Z}, t.IsSourceFirst → ∀ {w : Θ → ℝ}, (∀ θ, 0 ≤ w θ) →
      t.baux f G w = hunn w - leafSum hunn t w
  | .stop _, _, _, _ => by simp
  | .verify _ _, hsf, _, _ => by
      simp [baux_eq_zero_of_isTargetOnly f G hsf.1,
        baux_eq_zero_of_isTargetOnly f G hsf.2]
  | .call K _, hsf, _, hw => by
      simp only [Proto.baux_call, leafSum_call, charge_eq_hunn hw,
        baux_isSourceFirst f G (hsf _) (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg),
        Finset.sum_sub_distrib]; ring
  | .rand μ _, hsf, w, hw => by
      simp only [Proto.baux_rand, leafSum_rand,
        baux_isSourceFirst f G (hsf _) (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg),
        Finset.sum_sub_distrib, hunn_smul w ENNReal.toReal_nonneg, ← Finset.sum_mul,
        μ.sum_toReal_eq_one, one_mul]
private lemma leafSum_le_affine {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (Φ e : (Θ → ℝ) → ℝ) (a b : ℝ)
    (hΦ : ∀ u : Θ → ℝ, (∀ θ, 0 ≤ u θ) → Φ u ≤ a * (∑ θ : Θ, u θ) + b * e u) :
    ∀ (t : Proto Θ Y Z) {w : Θ → ℝ}, (∀ θ, 0 ≤ w θ) →
      leafSum Φ t w ≤ a * (∑ θ : Θ, w θ) + b * leafSum e t w
  | .stop _, _, hw | .verify _ _, _, hw => hΦ _ hw
  | .call K next, _, hw => (Finset.sum_le_sum fun z _ ↦ leafSum_le_affine Φ e a b hΦ (next z)
      fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg).trans_eq <| by
      simp only [leafSum_call, Finset.sum_add_distrib, ← Finset.mul_sum, sum_kernel_mass]
  | .rand μ next, w, hw => (Finset.sum_le_sum fun z _ ↦ leafSum_le_affine Φ e a b hΦ (next z)
      fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg).trans_eq <| by
      simp only [leafSum_rand, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_kernel_mass w (fun _ ↦ μ)]
lemma succ_add_leafSum_le {Z : Type*} [Fintype Z] {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) :
    ∀ {t : Proto Bool Bool Z}, t.IsSourceFirst → t.vdepth ≤ 1 → ∀ {w : Bool → ℝ},
      (∀ θ, 0 ≤ w θ) →
      (∑ θ : Bool, w θ * t.acc uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) θ) +
        leafSum (emin ε) t w ≤ ∑ θ : Bool, w θ
  | .stop y, _, hv, w, hw => by
      have hb := (prop1_upper_blind uniqAcc (binarySymmetricChannel ε hε0 (by linarith))
        (.stop (Z := Z) y) trivial w hw 1).trans_eq (Vg_one_bsc hε0 hε1 hw)
      simp only [Proto.succ_eq_acc_of_vdepth_le _ _ hv, leafSum_stop, emin_def,
        Fintype.sum_bool] at hb ⊢
      linarith
  | .verify y next, hsf, hv, w, hw => by
      have hb := (prop1_upper_blind uniqAcc (binarySymmetricChannel ε hε0 (by linarith))
        (.verify y next) (Proto.IsTargetOnly.isBlind ⟨hsf.1, hsf.2⟩) w hw 1).trans_eq
        (Vg_one_bsc hε0 hε1 hw)
      simp only [Proto.succ_eq_acc_of_vdepth_le _ _ hv, leafSum_verify, emin_def,
        Fintype.sum_bool] at hb ⊢
      linarith
  | .call K next, hsf, hv, w, hw => by
      simp only [leafSum_call, Proto.acc_call, ← sum_mul_comm_triple w fun θ z ↦ (K θ z).toReal]
      rw [← Finset.sum_add_distrib, ← sum_kernel_mass w K]
      exact Finset.sum_le_sum fun z _ ↦ succ_add_leafSum_le hε0 hε1 (hsf z)
        ((Finset.le_sup (f := fun z' ↦ (next z').vdepth) (mem_univ z)).trans hv)
        fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
  | .rand μ next, hsf, hv, w, hw => by
      simp only [leafSum_rand, Proto.acc_rand, ← sum_mul_comm_triple w fun _ z ↦ (μ z).toReal]
      rw [← Finset.sum_add_distrib, ← sum_kernel_mass w fun _ ↦ μ]
      exact Finset.sum_le_sum fun z _ ↦ succ_add_leafSum_le hε0 hε1 (hsf z)
        ((Finset.le_sup (f := fun z' ↦ (next z').vdepth) (mem_univ z)).trans hv)
        fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
private lemma leaf_entropy_bound {ε y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hCE : 1 ≤ crossEnt ε y)
    (u : Bool → ℝ) (hu : ∀ θ, 0 ≤ u θ) :
    hunn u ≤ (-Real.logb 2 (1 - y)) * (∑ θ : Bool, u θ) +
      (Real.logb 2 (1 - y) - Real.logb 2 y) * emin ε u := by
  rw [hunn_bool u hu, Fintype.sum_bool]
  rcases eq_or_lt_of_le (add_nonneg (hu false) (hu true)) with h0 | hpos
  · simp [emin_def, show u false = 0 by linarith [hu false, hu true],
      show u true = 0 by linarith [hu false, hu true]]
  · set S := u false + u true; set p := u true / S
    have hp0 : 0 ≤ p := div_nonneg (hu true) hpos.le
    have hp1 : p ≤ 1 := (div_le_one hpos).mpr (by linarith [hu false])
    have hu0 : u false = S * (1 - p) := by simp [p]; field_simp [hpos.ne']; ring
    have hu1 : u true = S * p := by simp [p]; field_simp [hpos.ne']
    have he : emin ε u = S * min (min (1 - p) p) ε := by
      simp only [emin_def, hu0, hu1, mul_min_of_nonneg _ _ hpos.le]; congr 1; ring
    have key : binEntropyBase2 p ≤ crossEnt (min (min (1 - p) p) ε) y := by
      have hh : binEntropyBase2 p = binEntropyBase2 (min (1 - p) p) := by
        rcases min_cases (1 - p) p with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h, binEntropyBase2_one_sub]
        · rw [h]
      rw [hh]
      rcases min_cases (min (1 - p) p) ε with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
        exact binEntropyBase2_le_crossEnt
          (le_min (by linarith) hp0) ((min_le_right _ _).trans hp1) hy0 hy1
      · rw [h]; exact (binEntropyBase2_le_one _).trans hCE
    rw [crossEnt_affine] at key; rw [he, show u true + u false = S by ring]
    exact (mul_le_mul_of_nonneg_left key hpos.le).trans_eq (by ring)
private lemma hunn_qBool : hunn (fun θ ↦ (qBool θ).toReal) = 1 := by
  rw [hunn_of_bool _ 1 (2⁻¹ : ℝ) zero_le_one (by simp; norm_num) (by simp),
    binEntropyBase2_half, one_mul]
private lemma baux_ge_line {Z : Type*} [Fintype Z] {ε δ y : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) (hCE : 1 ≤ crossEnt ε y) (t : Proto Bool Bool Z)
    (hsf : t.IsSourceFirst) (hv : t.vdepth ≤ 1) (herr : noisyErr ε hε0 (by linarith) t ≤ δ) :
    1 - crossEnt δ y ≤
      t.baux uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) fun θ ↦ (qBool θ).toReal := by
  have hq0 : ∀ θ, 0 ≤ (qBool θ).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hchain := baux_isSourceFirst uniqAcc (binarySymmetricChannel ε hε0 (by linarith)) hsf hq0
  have hsucc := succ_add_leafSum_le hε0 hε1 hsf hv hq0; rw [qBool.sum_toReal_eq_one] at hsucc
  have hlead : leafSum (emin ε) t (fun θ ↦ (qBool θ).toReal) ≤ δ := by
    rw [noisyErr_def, Proto.pAcc_def] at herr; linarith
  have haff := leafSum_le_affine hunn (emin ε) (-Real.logb 2 (1 - y))
    (Real.logb 2 (1 - y) - Real.logb 2 y) (leaf_entropy_bound hy0 (by linarith) hCE) t hq0
  rw [qBool.sum_toReal_eq_one] at haff
  have hκ : 0 ≤ Real.logb 2 (1 - y) - Real.logb 2 y := by
    linarith [logb_two_le hy0 (by linarith : y ≤ 1 - y)]
  rw [hchain, hunn_qBool, crossEnt_affine]; nlinarith [mul_le_mul_of_nonneg_left hlead hκ]

/-- Source-first auxiliary-information lower bound under pathwise cap `vdepth ≤ 1`: for any finite
reply alphabet `Z`, error at most $\delta \in [0, \varepsilon]$ requires at least `bUpfront ε δ`
bits. -/
theorem thm13_upfront_lower {Z : Type u} [Fintype Z] {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (t : Proto Bool Bool Z) (hsf : t.IsSourceFirst)
    (hv : t.vdepth ≤ 1) (herr : noisyErr ε hε0.le (by linarith) t ≤ δ) :
    bUpfront ε δ ≤
      t.baux uniqAcc (binarySymmetricChannel ε hε0.le (by linarith))
        fun θ ↦ (qBool θ).toReal := by
  obtain ⟨a0, a1⟩ := vEps_mem_Ioo hε0 hε1
  have hCEv : crossEnt ε (vEps ε) = 1 := vEps_alt_eq_one hε0 hε1
  rw [bUpfront_def]; split_ifs with hδv
  · rcases eq_or_lt_of_le hδ0 with rfl | hpos
    · have hc : ContinuousAt (fun y : ℝ ↦ 1 + Real.logb 2 (1 - y)) 0 :=
        continuousAt_const.add (((continuousAt_const.sub continuousAt_id).log
          (by norm_num)).div_const _)
      have hlim : Tendsto (fun y : ℝ ↦ 1 + Real.logb 2 (1 - y)) (𝓝[>] 0) (𝓝 1) := by
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [binEntropyBase2_zero, sub_zero]; refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT a0] with y hy
      have hCE : 1 ≤ crossEnt ε y := hCEv ▸ crossEnt_anti hε0 (by linarith) hy.1 hy.2.le a1.le
      have hb := baux_ge_line hε0.le hε1.le hy.1 (by linarith [hy.2]) hCE t hsf hv herr
      rwa [show 1 - crossEnt 0 y = 1 + Real.logb 2 (1 - y) by simp [crossEnt]] at hb
    · have hCE : 1 ≤ crossEnt ε δ := hCEv ▸ crossEnt_anti hε0 (by linarith) hpos hδv a1.le
      simpa [crossEnt_self] using baux_ge_line hε0.le hε1.le hpos (by linarith) hCE t hsf hv herr
  · push Not at hδv
    have hb := baux_ge_line hε0.le hε1.le a0 (by linarith) hCEv.ge t hsf hv herr
    have heq : 1 - crossEnt δ (vEps ε) = (ε - δ) * Real.logb 2 ((1 - vEps ε) / vEps ε) := by
      have h' := hCEv; rw [crossEnt_affine] at h'
      rw [logb_two_div (by linarith) a0.ne', crossEnt_affine]; linear_combination -h'
    rwa [heq] at hb

/-- Source-first auxiliary-information lower bound under almost-sure cap $N \le 1$. -/
theorem thm13_upfront_lower_as {Z : Type u} [Fintype Z] {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (t : Proto Bool Bool Z) (hsf : t.IsSourceFirst)
    (has : ∀ θ ∈ qBool.support,
      t.haltLe uniqAcc (binarySymmetricChannel ε hε0.le (by linarith)) θ 1 = 1)
    (herr : noisyErr ε hε0.le (by linarith) t ≤ δ) :
    bUpfront ε δ ≤
      t.baux uniqAcc (binarySymmetricChannel ε hε0.le (by linarith))
        fun θ ↦ (qBool θ).toReal := by
  set G := binarySymmetricChannel ε hε0.le (by linarith)
  have hpr := t.as_to_sure uniqAcc G qBool 1 has
  have hpAcc : (t.prune 1).pAcc uniqAcc G qBool = t.pAcc uniqAcc G qBool :=
    (show (t.prune 1).pSucc uniqAcc G qBool 1 = (t.prune 1).pAcc uniqAcc G qBool by
      simp_rw [Proto.pSucc_def, Proto.pAcc_def,
        Proto.succ_eq_acc_of_vdepth_le uniqAcc G hpr.1]).symm.trans hpr.2.1
  rw [← hpr.2.2.2.2]
  exact thm13_upfront_lower hε0 hε1 hδ0 hδε (t.prune 1) (prune_isSourceFirst 1 hsf) hpr.1
    (by rw [noisyErr_def, hpAcc, ← noisyErr_def]; exact herr)

/-- Randomized source-first protocol mixing one `BSC(u)` source call (weight `lam`) with one blind
noisy target verification (weight `1 - lam`). -/
def mixProto (lam u : ℝ) (_hl0 : 0 ≤ lam) (_hl1 : lam ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Proto Bool Bool Bool :=
  .rand (InformationTheory.bernoulliPMF lam) fun c ↦
    if c then .call (binarySymmetricChannel u hu0 hu1) fun z ↦ .stop z
    else .verify true fun b ↦ .stop b

private lemma mixProto_spec {ε lam u : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let t := mixProto lam u hl0 hl1 hu0 hu1
    t.IsSourceFirst ∧ t.vdepth ≤ 1 ∧ noisyErr ε hε0 hε1 t = lam * u + (1 - lam) * ε ∧
      t.baux uniqAcc (binarySymmetricChannel ε hε0 hε1) (fun θ ↦ (qBool θ).toReal) =
        lam * (1 - binEntropyBase2 u) := by
  dsimp only
  have hlam (b : Bool) :
      (InformationTheory.bernoulliPMF lam b).toReal = if b then lam else 1 - lam :=
    toReal_bernoulliPMF_apply hl0 hl1 b
  refine ⟨fun c ↦ by cases c <;> simp, ?_, ?_, ?_⟩
  · simp only [mixProto, Proto.vdepth_rand]; exact Finset.sup_le fun c _ ↦ by cases c <;> simp
  · rw [noisyErr_def, Proto.pAcc_def]
    simp only [mixProto, Fintype.sum_bool, toReal_qBool, Proto.acc_rand,
      hlam, ite_true, Bool.false_eq_true, ite_false, Proto.acc_call,
      Proto.acc_verify, Proto.acc_stop, uniqAcc_def, toReal_binarySymmetricChannel_apply]
    norm_num; ring
  · have hsf : (mixProto lam u hl0 hl1 hu0 hu1).IsSourceFirst := fun c ↦ by cases c <;> simp
    rw [baux_isSourceFirst uniqAcc _ hsf (fun _ ↦ ENNReal.toReal_nonneg), hunn_qBool]
    simp only [mixProto, leafSum_rand, Fintype.sum_bool, hlam, ite_true,
      Bool.false_eq_true, ite_false, leafSum_call, leafSum_stop, leafSum_verify]
    rw [hunn_of_bool _ (lam / 2) (1 - u) (by linarith)
        (by simp only [toReal_qBool, toReal_binarySymmetricChannel_apply, Bool.true_eq_false,
          ite_false]; ring)
        (by simp only [toReal_qBool, toReal_binarySymmetricChannel_apply, ite_true]; ring),
      hunn_of_bool _ (lam / 2) u (by linarith)
        (by simp only [toReal_qBool, toReal_binarySymmetricChannel_apply, ite_true]; ring)
        (by simp only [toReal_qBool, toReal_binarySymmetricChannel_apply, Bool.false_eq_true,
          ite_false]; ring),
      hunn_smul _ (by linarith), hunn_qBool, mul_one, binEntropyBase2_one_sub]; ring

/-- Source-first achievability: there is a source-first protocol on reply alphabet `Bool` with
`vdepth ≤ 1`, error `δ`, and causal auxiliary information `bUpfront ε δ`. -/
theorem thm13_upfront_achieve {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε) :
    ∃ t : Proto Bool Bool Bool, t.IsSourceFirst ∧ t.vdepth ≤ 1 ∧
      noisyErr ε hε0.le (by linarith) t = δ ∧
      t.baux uniqAcc (binarySymmetricChannel ε hε0.le (by linarith)) (fun θ ↦ (qBool θ).toReal) =
        bUpfront ε δ := by
  obtain ⟨a0, a1⟩ := vEps_mem_Ioo hε0 hε1; have aG := vEps_eq_one hε0 hε1
  by_cases h : δ ≤ vEps ε
  · have hm := mixProto_spec hε0.le (by linarith) zero_le_one le_rfl hδ0 (by linarith)
    refine ⟨mixProto 1 δ zero_le_one le_rfl hδ0 (by linarith), hm.1, hm.2.1,
      by rw [hm.2.2.1]; ring, ?_⟩
    rw [hm.2.2.2, bUpfront_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]; ring
  · push Not at h; have hd : 0 < ε - vEps ε := by linarith
    set lam := (ε - δ) / (ε - vEps ε)
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) hd.le
    have hl1 : lam ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hm := mixProto_spec hε0.le (by linarith) hl0 hl1 a0.le (by linarith)
    refine ⟨mixProto lam (vEps ε) hl0 hl1 a0.le (by linarith), hm.1, hm.2.1,
      by rw [hm.2.2.1]; simp only [lam]; field_simp [hd.ne']; ring, ?_⟩
    rw [hm.2.2.2, bUpfront_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h),
      show 1 - binEntropyBase2 (vEps ε) =
        (ε - vEps ε) * Real.logb 2 ((1 - vEps ε) / vEps ε) by linarith]
    simp only [lam]; field_simp [hd.ne']

/-- Exact source-first auxiliary-information minimum under pathwise cap `vdepth ≤ 1`. -/
theorem thm13_upfront_isLeast {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε) :
    IsLeast {x : ℝ | ∃ t : Proto Bool Bool Bool, t.IsSourceFirst ∧ t.vdepth ≤ 1 ∧
      noisyErr ε hε0.le (by linarith) t ≤ δ ∧
      x = t.baux uniqAcc (binarySymmetricChannel ε hε0.le (by linarith))
        fun θ ↦ (qBool θ).toReal} (bUpfront ε δ) := by
  obtain ⟨t, hsf, hv, herr, hb⟩ := thm13_upfront_achieve hε0 hε1 hδ0 hδε
  refine ⟨⟨t, hsf, hv, herr.le, hb.symm⟩, ?_⟩
  rintro _ ⟨t', hsf', hv', herr', rfl⟩
  exact thm13_upfront_lower hε0 hε1 hδ0 hδε t' hsf' hv' herr'

/-- Exact source-first auxiliary-information minimum under almost-sure cap $N \le 1$. -/
theorem thm13_upfront_isLeast_as {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε) :
    IsLeast {x : ℝ | ∃ t : Proto Bool Bool Bool, t.IsSourceFirst ∧
      (∀ θ ∈ qBool.support,
        t.haltLe uniqAcc (binarySymmetricChannel ε hε0.le (by linarith)) θ 1 = 1) ∧
      noisyErr ε hε0.le (by linarith) t ≤ δ ∧
      x = t.baux uniqAcc (binarySymmetricChannel ε hε0.le (by linarith))
        fun θ ↦ (qBool θ).toReal} (bUpfront ε δ) := by
  obtain ⟨t, hsf, hv, herr, hb⟩ := thm13_upfront_achieve hε0 hε1 hδ0 hδε
  refine ⟨⟨t, hsf, fun θ _ ↦ haltLe_eq_one_of_vdepth_le uniqAcc _ hv θ, herr.le, hb.symm⟩, ?_⟩
  rintro _ ⟨t', hsf', has', herr', rfl⟩
  exact thm13_upfront_lower_as hε0 hε1 hδ0 hδε t' hsf' has' herr'

/-- Zero error costs `1` bit under source-first ordering. -/
theorem bUpfront_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : bUpfront ε 0 = 1 := by
  rw [bUpfront_def, ite_eq_left_iff.mpr fun h ↦ absurd (vEps_mem_Ioo hε0 hε1).1.le h,
    binEntropyBase2_zero, sub_zero]

/-- Zero error costs `binEntropyBase2 ε` bits under arbitrary interleaving. -/
theorem inter_zero_error (ε : ℝ) :
    binEntropyBase2 ε - binEntropyBase2 0 = binEntropyBase2 ε := by
  rw [binEntropyBase2_zero, sub_zero]

/-- The zero-error upfront-to-interleaved information ratio $1 / h_2(\varepsilon)$ diverges to
$+\infty$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_zero_error_ratio :
    Tendsto (fun ε : ℝ ↦ 1 / binEntropyBase2 ε) (𝓝[>] 0) atTop := by
  have h0 : Tendsto binEntropyBase2 (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(binEntropyBase2_continuous.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq
      (congrArg 𝓝 binEntropyBase2_zero), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact binEntropyBase2_pos hε.1 hε.2
  exact (tendsto_inv_nhdsGT_zero.comp h0).congr fun _ ↦ (one_div _).symm

/-- Jensen lower bound on the upfront optimum: $1 - h_2(\delta / (2\varepsilon)) \le
B_{\mathrm{upfront}}(\varepsilon, \delta)$ for $0 \le \delta \le \varepsilon < 1/2$. -/
theorem bUpfront_ge_jensen {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε) : 1 - binEntropyBase2 (δ / (2 * ε)) ≤ bUpfront ε δ := by
  obtain ⟨a0, a1⟩ := vEps_mem_Ioo hε0 hε1; have aG := vEps_eq_one hε0 hε1
  have h2ε : 0 < 2 * ε := by linarith
  have hq1 : δ / (2 * ε) ≤ 1 / 2 := (div_le_iff₀ h2ε).mpr (by linarith)
  rw [bUpfront_def]; split_ifs with hδv
  · linarith [binEntropyBase2_mono hδ0 ((le_div_iff₀ h2ε).mpr (by nlinarith)) hq1]
  · push Not at hδv
    set v := vEps ε; set lam := (ε - δ) / (ε - v); have hεv : 0 < ε - v := by linarith
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) hεv.le
    have hl1 : lam ≤ 1 := (div_le_one hεv).mpr (by linarith)
    have hmix : (ε - δ) * Real.logb 2 ((1 - v) / v) =
        1 - (lam * binEntropyBase2 v + (1 - lam) * binEntropyBase2 (2⁻¹ : ℝ)) := by
      rw [binEntropyBase2_half]
      have : (ε - δ) * Real.logb 2 ((1 - v) / v) =
          lam * ((ε - v) * Real.logb 2 ((1 - v) / v)) := by
        simp only [lam]; field_simp [hεv.ne']
      rw [this, show (ε - v) * Real.logb 2 ((1 - v) / v) = 1 - binEntropyBase2 v by linarith]
      ring
    have hconc := binEntropyBase2_concave (x := v) (y := (2⁻¹ : ℝ)) (a := lam) (b := 1 - lam)
      a0.le (by linarith) (by norm_num) (by norm_num) hl0 (by linarith) (by ring)
    have hm0 : 0 ≤ lam * v + (1 - lam) * (2⁻¹ : ℝ) := by nlinarith [mul_nonneg hl0 a0.le]
    have hmean : lam * v + (1 - lam) * ε = δ := by simp only [lam]; field_simp [hεv.ne']; ring
    have hm1 : lam * v + (1 - lam) * (2⁻¹ : ℝ) ≤ δ / (2 * ε) :=
      (le_div_iff₀ h2ε).mpr (by nlinarith [mul_nonneg hl0 a0.le])
    linarith [binEntropyBase2_mono hm0 hm1 hq1]

/-- Every source-first protocol with at most one noisy verification and error at most $\delta \in
[0, \varepsilon]$ uses at least $1 - h_2(\delta / (2\varepsilon))$ bits of causal auxiliary
information. -/
theorem thm13_upfront_ge_jensen {Z : Type u} [Fintype Z] {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (t : Proto Bool Bool Z) (hsf : t.IsSourceFirst)
    (hv : t.vdepth ≤ 1) (herr : noisyErr ε hε0.le (by linarith) t ≤ δ) :
    1 - binEntropyBase2 (δ / (2 * ε)) ≤
      t.baux uniqAcc (binarySymmetricChannel ε hε0.le (by linarith)) fun θ ↦ (qBool θ).toReal :=
  (bUpfront_ge_jensen hε0 hε1 hδ0 hδε).trans (thm13_upfront_lower hε0 hε1 hδ0 hδε t hsf hv herr)

private lemma bUpfront_le_one {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 ≤ δ) :
    bUpfront ε δ ≤ 1 := by
  obtain ⟨a0, a1⟩ := vEps_mem_Ioo hε0 hε1; have aG := vEps_eq_one hε0 hε1
  rw [bUpfront_def]; split_ifs with h
  · linarith [binEntropyBase2_nonneg hδ0 (by linarith)]
  · push Not at h
    have hk : 0 ≤ Real.logb 2 ((1 - vEps ε) / vEps ε) := by
      simpa using logb_two_le zero_lt_one ((one_le_div a0).mpr (by linarith))
    nlinarith [binEntropyBase2_nonneg a0.le (by linarith : vEps ε ≤ 1),
      mul_le_mul_of_nonneg_right (by linarith : ε - δ ≤ ε - vEps ε) hk]

/-- Along positive error tolerance $\delta = \varepsilon^2$, the optimal interleaved auxiliary
information $h_2(\varepsilon) - h_2(\varepsilon^2)$ tends to `0` as $\varepsilon \downarrow 0$. -/
theorem tendsto_inter_sq :
    Tendsto (fun ε : ℝ ↦ binEntropyBase2 ε - binEntropyBase2 (ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun ε : ℝ ↦ binEntropyBase2 ε - binEntropyBase2 (ε ^ 2) :=
    binEntropyBase2_continuous.sub (binEntropyBase2_continuous.comp (continuous_pow 2))
  simpa [binEntropyBase2_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Along positive error tolerance $\delta = \varepsilon^2$, the optimal upfront auxiliary
information $B_{\mathrm{upfront}}(\varepsilon, \varepsilon^2)$ tends to `1` as
$\varepsilon \downarrow 0$. -/
theorem tendsto_bUpfront_sq : Tendsto (fun ε : ℝ ↦ bUpfront ε (ε ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun ε : ℝ ↦ 1 - binEntropyBase2 (ε / 2) :=
    continuous_const.sub (binEntropyBase2_continuous.comp (continuous_id.div_const 2))
  have hL : Tendsto (fun ε : ℝ ↦ 1 - binEntropyBase2 (ε / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [binEntropyBase2_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    have hj := bUpfront_ge_jensen hε.1 hε.2 (sq_nonneg ε) (by nlinarith [hε.1, hε.2])
    rwa [show ε ^ 2 / (2 * ε) = ε / 2 by field_simp [hε.1.ne']] at hj
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    exact bUpfront_le_one hε.1 hε.2 (sq_nonneg ε)

end NoisyOrderingSeparation

end Papers.arxiv_2610_12211

end
