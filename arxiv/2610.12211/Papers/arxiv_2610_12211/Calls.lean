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

public import Papers.arxiv_2610_12211.Converse
public import Papers.arxiv_2610_12211.FixedSources

import PaperLib.InformationTheory.Entropy.SourceCoding
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2610_12211.Duality
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Per-Call Alphabets, Unique-Answer Coding, and Zero-Error Call Bounds

Formalizes Theorem 4(i) and the zero-error half of Theorem 4(ii) (`\label{thm:calls}`,
`\label{app:calls}`) from `arXiv:2610.12211v1` under standard Lean axioms:
- **Theorem 4(i)**: `callReplies`, `Proto.elgcalls`, `charge_le_logb_replies`, `baux_le_elgcalls`,
  `baux_le_pElgcalls`, `elgcalls_le_logb_card_mul_ecalls`,
  `baux_le_logb_card_mul_pEcalls`, `baux_le_pEcalls_of_card_two`, exact converses
  (`thm4i_converse_stopped`, `thm4i_converse_hardcap`, `thm4i_converse_as`), and noisy-verifier
  garbling converses (`thm4i_noisy_converse_stopped`, `thm4i_noisy_converse_as`).
- **Theorem 4(ii) (zero error)**: `bitSourceBank`, `Proto.NoRand`, `exists_listKraft_code`,
  `thm4ii_zero_error`, `thm4ii_const_approached`, `thm4ii_no_constant_below_one_as`, and
  `thm4ii_no_constant_below_one`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open Finset InformationTheory
namespace Papers.arxiv_2610_12211

section BasicHelpers
private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
private lemma logb_two_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x * y) = Real.logb 2 x + Real.logb 2 y := by
  simp only [Real.logb, Real.log_mul hx hy, add_div]
private lemma logb_two_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x / y) = Real.logb 2 x - Real.logb 2 y := by
  simp only [Real.logb, Real.log_div hx hy, sub_div]
private lemma logb_two_inv (x : ℝ) : Real.logb 2 x⁻¹ = -Real.logb 2 x := by
  simp only [Real.logb, Real.log_inv, neg_div]
private lemma logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ log_two_pos.ne']
private lemma logb_two_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Real.logb 2 x ≤ Real.logb 2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le
private lemma logb_two_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : Real.logb 2 x < Real.logb 2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos
private lemma toReal_pos_of_ne_zero {α : Type*} {p : PMF α} {x : α} (hx : p x ≠ 0) :
    0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
private lemma ne_zero_of_toReal_pos {α : Type*} {p : PMF α} {x : α} (hx : 0 < (p x).toReal) :
    p x ≠ 0 := fun h0 ↦ by simp [h0] at hx
private lemma proto_ecalls_nonneg {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) : ∀ (t : Proto Θ Y Z) (θ : Θ), 0 ≤ t.ecalls f G θ
  | .stop _, _ => le_rfl
  | .verify _ g, θ => sum_nonneg fun b _ ↦
      mul_nonneg ENNReal.toReal_nonneg (proto_ecalls_nonneg f G (g b) θ)
  | .call _ g, θ => add_nonneg zero_le_one
      (sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (proto_ecalls_nonneg f G (g z) θ))
  | .rand _ g, θ => sum_nonneg fun z _ ↦
      mul_nonneg ENNReal.toReal_nonneg (proto_ecalls_nonneg f G (g z) θ)
private lemma proto_acc_le_one {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (θ : Θ) : t.acc f G θ ≤ 1 := by
  rw [← Proto.succ_eq_acc_of_vdepth_le f G le_rfl θ]; exact Proto.succ_le_one f G t θ t.vdepth
private lemma pmf_sum_mul_eq_one_imp {α : Type*} [Fintype α] {μ : PMF α} {g : α → ℝ}
    (hg1 : ∀ a, g a ≤ 1) (hsum : ∑ a : α, (μ a).toReal * g a = 1) {a : α} (ha : μ a ≠ 0) :
    g a = 1 := by
  have hd : ∑ a' : α, (μ a').toReal * (1 - g a') = 0 := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, μ.sum_toReal_eq_one, hsum, sub_self]
  have ht := (sum_eq_zero_iff_of_nonneg fun a' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hg1 a'))).mp hd a (mem_univ a)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (toReal_pos_of_ne_zero ha).ne')).symm
private lemma sum_pure_bool (b₀ : Bool) (g : Bool → ℝ) :
    ∑ b : Bool, (PMF.pure b₀ b).toReal * g b = g b₀ := by cases b₀ <;> simp
private lemma bernoulli_pmf_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Bool, ENNReal.ofReal (if b then p else 1 - p) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ by cases b <;> simp <;> linarith),
    Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [show p + (1 - p) = 1 by ring, ENNReal.ofReal_one]
end BasicHelpers

/-! ### Per-call reply alphabets, binary-source call bounds, and noisy garbling converses -/

section CallConverse

/-- Auxiliary replies of a channel `K` that occur with positive probability in some world. -/
def callReplies {Θ Z : Type*} [Fintype Z] (K : DiscreteChannel Θ Z) : Finset Z := by
  classical exact Finset.univ.filter fun z ↦ ∃ θ : Θ, K θ z ≠ 0

lemma callReplies_def {Θ Z : Type*} [Fintype Z] (K : DiscreteChannel Θ Z) :
    callReplies K = by classical exact Finset.univ.filter fun z ↦ ∃ θ : Θ, K θ z ≠ 0 := by rfl

@[simp] lemma mem_callReplies {Θ Z : Type*} [Fintype Z] {K : DiscreteChannel Θ Z} {z : Z} :
    z ∈ callReplies K ↔ ∃ θ : Θ, K θ z ≠ 0 := by rw [callReplies_def]; classical simp

namespace Proto

/-- Expected sum $\mathbb{E}[\sum_t \log_2 |\mathcal{Z}_t| \mid \Theta = \theta]$ of per-call
log-alphabet sizes along a protocol. -/
def elgcalls {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    Proto Θ Y Z → Θ → ℝ
  | .stop _, _ => 0
  | .verify y next, θ => ∑ b : Bool, (G (f θ y) b).toReal * elgcalls f G (next b) θ
  | .call K next, θ =>
      Real.logb 2 ((callReplies K).card : ℝ) + ∑ z : Z, (K θ z).toReal * elgcalls f G (next z) θ
  | .rand μ next, θ => ∑ z : Z, (μ z).toReal * elgcalls f G (next z) θ

@[simp] lemma elgcalls_stop {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (out : Y) (θ : Θ) :
    elgcalls (Z := Z) f G (.stop out) θ = 0 := by rfl
@[simp] lemma elgcalls_verify {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (y : Y) (next : Bool → Proto Θ Y Z) (θ : Θ) :
    elgcalls f G (.verify y next) θ =
      ∑ b : Bool, (G (f θ y) b).toReal * elgcalls f G (next b) θ := by rfl
@[simp] lemma elgcalls_call {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) (θ : Θ) :
    elgcalls f G (.call K next) θ = Real.logb 2 ((callReplies K).card : ℝ) +
      ∑ z : Z, (K θ z).toReal * elgcalls f G (next z) θ := by rfl
@[simp] lemma elgcalls_rand {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (μ : PMF Z) (next : Z → Proto Θ Y Z) (θ : Θ) :
    elgcalls f G (.rand μ next) θ = ∑ z : Z, (μ z).toReal * elgcalls f G (next z) θ := by rfl

/-- Prior-averaged expected log-alphabet call cost $\mathbb{E}[\sum_t \log_2 |\mathcal{Z}_t|]$. -/
def pElgcalls {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) : ℝ :=
  ∑ θ : Θ, (q θ).toReal * t.elgcalls f G θ

lemma pElgcalls_def {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) :
    t.pElgcalls f G q = ∑ θ : Θ, (q θ).toReal * t.elgcalls f G θ := by rfl

end Proto

/-- One auxiliary call with kernel `K` reveals at most `(∑_θ w_θ) * log₂ |callReplies K|` bits. -/
theorem charge_le_logb_replies {Θ Z : Type*} [Fintype Θ] [Fintype Z] {w : Θ → ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (K : DiscreteChannel Θ Z) :
    charge w K ≤ (∑ θ : Θ, w θ) * Real.logb 2 ((callReplies K).card : ℝ) := by
  rcases isEmpty_or_nonempty Z with _ | _; · rw [charge_def]; simp [callReplies_def]
  rcases (sum_nonneg fun θ (_ : θ ∈ univ) ↦ hw θ).eq_or_lt with h0 | hSpos
  · have hw0 (θ : Θ) : w θ = 0 :=
      (sum_eq_zero_iff_of_nonneg fun θ' _ ↦ hw θ').mp h0.symm θ (mem_univ θ)
    rw [← h0, charge_def]; simp [hw0]
  · have hpm (z : Z) : ∑ θ : Θ, w θ * (K θ z).toReal = (∑ θ : Θ, w θ) * pred w K z := by
      rw [pred_def, ite_eq_right_iff.mpr fun h ↦ absurd h hSpos.ne', mul_div_cancel₀ _ hSpos.ne']
    have hterm (θ : Θ) (z : Z) :
        w θ * (K θ z).toReal * Real.logb 2 ((K θ z).toReal / pred w K z) =
          w θ * ((K θ z).toReal * Real.logb 2 (K θ z).toReal) -
            w θ * (K θ z).toReal * Real.logb 2 (pred w K z) := by
      rcases (mul_nonneg (hw θ) ENNReal.toReal_nonneg : 0 ≤ w θ * (K θ z).toReal).eq_or_lt
        with h0 | hpos
      · rw [show w θ * ((K θ z).toReal * Real.logb 2 (K θ z).toReal) =
          (w θ * (K θ z).toReal) * Real.logb 2 (K θ z).toReal by ring, ← h0]; ring
      · have hKp : 0 < (K θ z).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ by simp [← h] at hpos
        rw [logb_two_div hKp.ne' (pred_pos hw K hpos).ne']; ring
    have heq : charge w K =
        (∑ θ : Θ, w θ * ∑ z : Z, (K θ z).toReal * Real.logb 2 (K θ z).toReal) -
          (∑ θ : Θ, w θ) * ∑ z : Z, pred w K z * Real.logb 2 (pred w K z) := by
      rw [charge_def]; simp_rw [hterm, sum_sub_distrib]; congr 1
      · exact sum_congr rfl fun θ _ ↦ (mul_sum _ _ _).symm
      · rw [sum_comm, mul_sum]; exact sum_congr rfl fun z _ ↦ by rw [← sum_mul, hpm z]; ring
    have hsupp (z : Z) (hz : z ∉ callReplies K) : pred w K z = 0 := by
      have hK0 (θ : Θ) : (K θ z).toReal = 0 := by
        simp [not_not.mp fun hne ↦ hz (mem_callReplies.mpr ⟨θ, hne⟩)]
      have hm := hpm z; simp only [hK0, mul_zero, sum_const_zero] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_left hSpos.ne'
    have h1 : ∑ θ : Θ, w θ * ∑ z : Z, (K θ z).toReal * Real.logb 2 (K θ z).toReal ≤ 0 :=
      sum_nonpos fun θ _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw θ) (sum_nonpos fun z _ ↦ by
        rw [Real.logb, ← mul_div_assoc]
        exact div_nonpos_of_nonpos_of_nonneg (Real.mul_log_nonpos ENNReal.toReal_nonneg
          ((K θ).sum_toReal_eq_one ▸
            single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (mem_univ z)))
          log_two_pos.le)
    have hsumS : ∑ z ∈ callReplies K, pred w K z = 1 := pred_sum w K ▸
      sum_subset (subset_univ (callReplies K)) fun z _ hz ↦ hsupp z hz
    have hSne : (callReplies K).Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsumS
      exact zero_ne_one hsumS
    have hc : (0 : ℝ) < (callReplies K).card := Nat.cast_pos.mpr hSne.card_pos
    have hg := gibbs_bits (callReplies K) (pred w K) (fun _ ↦ ((callReplies K).card : ℝ)⁻¹)
      (fun z _ ↦ pred_nonneg hw K z) (fun _ _ ↦ by positivity) (fun _ _ _ ↦ by positivity)
      (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne', hsumS])
    have hgt (z : Z) : pred w K z * Real.logb 2 (pred w K z / ((callReplies K).card : ℝ)⁻¹) =
        pred w K z * Real.logb 2 (pred w K z) +
          pred w K z * Real.logb 2 ((callReplies K).card : ℝ) := by
      rcases (pred_nonneg hw K z).eq_or_lt with h0 | hpos; · simp [← h0]
      · rw [div_inv_eq_mul, logb_two_mul hpos.ne' hc.ne']; ring
    simp_rw [hgt] at hg; rw [sum_add_distrib, ← sum_mul, hsumS, one_mul] at hg
    have hsub : ∑ z : Z, pred w K z * Real.logb 2 (pred w K z) =
        ∑ z ∈ callReplies K, pred w K z * Real.logb 2 (pred w K z) :=
      (sum_subset (subset_univ _) fun z _ hz ↦ by simp [hsupp z hz]).symm
    nlinarith

private lemma sum_swap_mul {Θ α : Type*} [Fintype Θ] [Fintype α] (w : Θ → ℝ)
    (k : Θ → α → ℝ) (e : α → Θ → ℝ) :
    ∑ a : α, ∑ θ : Θ, w θ * k θ a * e a θ =
      ∑ θ : Θ, w θ * ∑ a : α, k θ a * e a θ := by
  rw [sum_comm]
  exact sum_congr rfl fun θ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Causal auxiliary information is at most the weighted expected sum of per-call log-alphabet
sizes for every protocol and every verification channel `G`. -/
theorem baux_le_elgcalls {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z)
    {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) :
    t.baux f G w ≤ ∑ θ : Θ, w θ * t.elgcalls f G θ := by
  induction t generalizing w with
  | stop _ => simp
  | verify y next ih =>
      simp only [Proto.baux_verify, Proto.elgcalls_verify]
      rw [← sum_swap_mul w (fun θ b ↦ (G (f θ y) b).toReal)]
      exact sum_le_sum fun b _ ↦ ih b fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
  | call K next ih =>
      simp only [Proto.baux_call, Proto.elgcalls_call, mul_add, sum_add_distrib, ← sum_mul]
      rw [← sum_swap_mul w (fun θ z ↦ (K θ z).toReal)]
      exact add_le_add (charge_le_logb_replies hw K)
        (sum_le_sum fun z _ ↦ ih z fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg)
  | rand μ next ih =>
      simp only [Proto.baux_rand, Proto.elgcalls_rand]
      rw [← sum_swap_mul w (fun _ z ↦ (μ z).toReal)]
      exact sum_le_sum fun z _ ↦ ih z fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg

/-- Prior-averaged form of `baux_le_elgcalls`. -/
theorem baux_le_pElgcalls {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) :
    t.baux f G (fun θ ↦ (q θ).toReal) ≤ t.pElgcalls f G q :=
  baux_le_elgcalls f G t fun _ ↦ ENNReal.toReal_nonneg

/-- Pointwise dominance `elgcalls ≤ log₂ |Z| * ecalls` when all calls share alphabet `Z`. -/
theorem elgcalls_le_logb_card_mul_ecalls {Θ Y Z : Type*} [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z) (θ : Θ),
      t.elgcalls f G θ ≤ Real.logb 2 (Fintype.card Z : ℝ) * t.ecalls f G θ
  | .stop _, _ => by simp
  | .verify y next, θ => by
      simp only [Proto.elgcalls_verify, Proto.ecalls_verify, mul_sum]
      exact sum_le_sum fun b _ ↦ by
        nlinarith [elgcalls_le_logb_card_mul_ecalls f G (next b) θ,
          ENNReal.toReal_nonneg (a := G (f θ y) b)]
  | .call K next, θ => by
      simp only [Proto.elgcalls_call, Proto.ecalls_call, mul_add, mul_one, mul_sum]
      refine add_le_add ?_ (sum_le_sum fun z _ ↦ by
        nlinarith [elgcalls_le_logb_card_mul_ecalls f G (next z) θ,
          ENNReal.toReal_nonneg (a := K θ z)])
      rcases Nat.eq_zero_or_pos (callReplies K).card with h0 | hp
      · rw [h0, Nat.cast_zero, Real.logb, Real.log_zero, zero_div, Real.logb]
        exact div_nonneg (Real.log_natCast_nonneg _) log_two_pos.le
      · exact logb_two_le (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (card_le_univ (callReplies K)))
  | .rand μ next, θ => by
      simp only [Proto.elgcalls_rand, Proto.ecalls_rand, mul_sum]
      exact sum_le_sum fun z _ ↦ by
        nlinarith [elgcalls_le_logb_card_mul_ecalls f G (next z) θ,
          ENNReal.toReal_nonneg (a := μ z)]

/-- Common-alphabet bound `B_aux ≤ log₂ |Z| * E[Q]` for any protocol and verifier `G`. -/
theorem baux_le_logb_card_mul_pEcalls {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) :
    t.baux f G (fun θ ↦ (q θ).toReal) ≤ Real.logb 2 (Fintype.card Z : ℝ) * t.pEcalls f G q := by
  refine (baux_le_elgcalls f G t fun _ ↦ ENNReal.toReal_nonneg).trans ?_
  rw [Proto.pEcalls_def, mul_sum]
  exact sum_le_sum fun θ _ ↦ by
    nlinarith [elgcalls_le_logb_card_mul_ecalls f G t θ, ENNReal.toReal_nonneg (a := q θ)]

/-- For binary auxiliary replies (`Fintype.card Z = 2`), `B_aux ≤ E[Q]` for any verifier `G`. -/
theorem baux_le_pEcalls_of_card_two {Θ Y Z : Type*} [Fintype Θ] [Fintype Z]
    (hZ : Fintype.card Z = 2) (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool)
    (t : Proto Θ Y Z) (q : PMF Θ) :
    t.baux f G (fun θ ↦ (q θ).toReal) ≤ t.pEcalls f G q := by
  simpa [hZ, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
    baux_le_logb_card_mul_pEcalls f G t q

/-- Noisy-verifier information converse via garbling (`Vg ≤ coverageVal`): for any verifier `G`,
if `s ≤ t.pSucc f G q n`, then `Rn f n q s ≤ t.baux f G q`. -/
theorem thm4i_noisy_baux_stopped {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool)
    (hacc : ∀ θ, ∃ y, f θ y = true) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ)
    {s : ℝ} (hs : s ≤ t.pSucc f G q n) :
    Rn f n q s ≤ t.baux f G (fun θ ↦ (q θ).toReal) := by
  have hs₀_nn : 0 ≤ t.pSucc f G q n := sum_nonneg fun θ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Proto.succ_nonneg f G t θ n)
  have hs₀_le : t.pSucc f G q n ≤ 1 :=
    q.sum_toReal_mul_le univ zero_le_one fun θ _ ↦ Proto.succ_le_one f G t θ n
  refine (Rn_mono f n q hacc hs hs₀_le).trans ?_
  rw [thm2_dual f n q hacc ⟨hs₀_nn, hs₀_le⟩]
  refine csSup_le ⟨_, q, Set.Subset.rfl, rfl⟩ ?_; rintro _ ⟨r, hqr, rfl⟩
  obtain ⟨θ₀, hθ₀⟩ := r.support_nonempty; obtain ⟨y₀, hy₀⟩ := hacc θ₀
  have hVg_pos : 0 < Vg f G n (fun θ ↦ (r θ).toReal) :=
    (toReal_pos_of_ne_zero ((r.mem_support_iff θ₀).mp hθ₀)).trans_le
      (((le_trans (by simp [hy₀]) (single_le_sum (fun θ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (by split_ifs <;> norm_num)) (mem_univ θ₀))).trans (stop_le_stopVal f _ y₀)).trans
        (stopVal_le_Vg f G _ n))
  have hanti := klp_antitone_right hs₀_nn hs₀_le hVg_pos
    (Vg_le_Vn f G n fun _ ↦ ENNReal.toReal_nonneg)
    ((coverageVal_le_sum f n fun _ ↦ ENNReal.toReal_nonneg).trans_eq r.sum_toReal_eq_one)
  linarith [selective_converse_general f G t hqr n]

/-- Binary-source stopped call converse for any verifier `G`. -/
theorem thm4i_noisy_converse_stopped {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] (hZ : Fintype.card Z = 2) (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool)
    (hacc : ∀ θ, ∃ y, f θ y = true) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ)
    {s : ℝ} (hs : s ≤ t.pSucc f G q n) : Rn f n q s ≤ t.pEcalls f G q := by
  have _ : Nonempty Z := Fintype.card_pos_iff.mp (by omega)
  exact (thm4i_noisy_baux_stopped f G hacc t q n hs).trans
    (baux_le_pEcalls_of_card_two hZ f G t q)

/-- Binary-source almost-sure verification-cap call converse for any verifier `G`. -/
theorem thm4i_noisy_converse_as {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] (hZ : Fintype.card Z = 2) (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool)
    (hacc : ∀ θ, ∃ y, f θ y = true) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ)
    (has : ∀ θ ∈ q.support, t.haltLe f G θ n = 1) {s : ℝ} (hs : s ≤ t.pAcc f G q) :
    Rn f n q s ≤ t.pEcalls f G q := by
  have hpr := Proto.as_to_sure f G q t n has; rw [← hpr.2.2.2.1]
  exact thm4i_noisy_converse_stopped hZ f G hacc (t.prune n) q n (hs.trans_eq hpr.2.1.symm)

/-- Stopped binary-source call converse under exact verification. -/
theorem thm4i_converse_stopped {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] (hZ : Fintype.card Z = 2) (f : Θ → Y → Bool)
    (hacc : ∀ θ, ∃ y, f θ y = true) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ) :
    Rn f n q (t.pSucc f exactVerifier q n) ≤ t.pEcalls f exactVerifier q :=
  thm4i_noisy_converse_stopped hZ f exactVerifier hacc t q n le_rfl

/-- Monotone stopped binary-source call converse under exact verification for `s ≤ pSucc`. -/
theorem thm4i_converse_stopped_ge {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] (hZ : Fintype.card Z = 2) (f : Θ → Y → Bool)
    (hacc : ∀ θ, ∃ y, f θ y = true) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ)
    {s : ℝ} (hs : s ≤ t.pSucc f exactVerifier q n) : Rn f n q s ≤ t.pEcalls f exactVerifier q :=
  thm4i_noisy_converse_stopped hZ f exactVerifier hacc t q n hs

/-- Pathwise hard-cap (`vdepth ≤ n`) binary-source call converse under exact verification. -/
theorem thm4i_converse_hardcap {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] (hZ : Fintype.card Z = 2) (f : Θ → Y → Bool)
    (hacc : ∀ θ, ∃ y, f θ y = true) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ)
    (hv : t.vdepth ≤ n) {s : ℝ} (hs : s ≤ t.pAcc f exactVerifier q) :
    Rn f n q s ≤ t.pEcalls f exactVerifier q := by
  have heq : t.pSucc f exactVerifier q n = t.pAcc f exactVerifier q :=
    sum_congr rfl fun θ _ ↦
      congrArg ((q θ).toReal * ·) (Proto.succ_eq_acc_of_vdepth_le f exactVerifier hv θ)
  exact thm4i_converse_stopped_ge hZ f hacc t q n (hs.trans_eq heq.symm)

/-- Almost-sure verification-cap binary-source call converse under exact verification. -/
theorem thm4i_converse_as {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] (hZ : Fintype.card Z = 2) (f : Θ → Y → Bool)
    (hacc : ∀ θ, ∃ y, f θ y = true) (t : Proto Θ Y Z) (q : PMF Θ) (n : ℕ)
    (has : ∀ θ ∈ q.support, t.haltLe f exactVerifier θ n = 1)
    {s : ℝ} (hs : s ≤ t.pAcc f exactVerifier q) : Rn f n q s ≤ t.pEcalls f exactVerifier q :=
  thm4i_noisy_converse_as hZ f exactVerifier hacc t q n has hs

end CallConverse

/-! ### Unique-answer zero-error water-filling, list-Kraft coding, and code-reading protocols -/

section ZeroErrorUnique

/-- Predicate stating that a protocol draws no private learner randomness (`rand` nodes). -/
def Proto.NoRand {Θ Y Z : Type*} : Proto Θ Y Z → Prop
  | .stop _ => True | .verify _ next => NoRand (next true) ∧ NoRand (next false)
  | .call _ next => ∀ z, NoRand (next z) | .rand _ _ => False

@[simp] lemma Proto.noRand_stop {Θ Y Z : Type*} (out : Y) :
    Proto.NoRand (Θ := Θ) (Z := Z) (.stop out) := by trivial
@[simp] lemma Proto.noRand_verify {Θ Y Z : Type*} (y : Y) (next : Bool → Proto Θ Y Z) :
    Proto.NoRand (.verify y next) ↔ Proto.NoRand (next true) ∧ Proto.NoRand (next false) := by rfl
@[simp] lemma Proto.noRand_call {Θ Y Z : Type*} (K : DiscreteChannel Θ Z)
    (next : Z → Proto Θ Y Z) : Proto.NoRand (.call K next) ↔ ∀ z, Proto.NoRand (next z) := by rfl
@[simp] lemma Proto.not_noRand_rand {Θ Y Z : Type*} (μ : PMF Z) (next : Z → Proto Θ Y Z) :
    ¬ Proto.NoRand (.rand μ next) := by intro h; exact h

/-- History-independent deterministic binary source bank returning bit `j` of codeword `c θ`. -/
def bitSourceBank {Θ : Type*} (c : Θ → List Bool) : FixedBank Θ ℕ Bool where
  avail _ _ := True
  kernel _ j θ := PMF.pure ((c θ).getD j false)

lemma bitSourceBank_def {Θ : Type*} (c : Θ → List Bool) :
    bitSourceBank c = ⟨fun _ _ ↦ True, fun _ j θ ↦ PMF.pure ((c θ).getD j false)⟩ := by rfl
@[simp] lemma bitSourceBank_avail {Θ : Type*} (c : Θ → List Bool) (tr : List (ℕ × Bool)) (j : ℕ) :
    (bitSourceBank c).avail tr j := by trivial
@[simp] lemma bitSourceBank_kernel {Θ : Type*} (c : Θ → List Bool) (tr : List (ℕ × Bool))
    (j : ℕ) (θ : Θ) : (bitSourceBank c).kernel tr j θ = PMF.pure ((c θ).getD j false) := by rfl

/-- Fixed-source protocol sequentially verifying target candidates in a list `L`. -/
def fixedListProto {Θ Y J Z : Type*} (d : Y) : List Y → FixedProto Θ Y J Z
  | [] => .stop d | [y] => .stop y
  | y :: y' :: rest => .verify y fun b ↦ if b then .stop y else fixedListProto d (y' :: rest)

/-- Underlying protocol of `fixedListProto` coincides with `listProto`. -/
lemma fixedListProto_toProto {Θ Y J Z : Type*} (d : Y) :
    ∀ L : List Y, (fixedListProto (Θ := Θ) (J := J) (Z := Z) d L).toProto = listProto d L
  | [] => rfl | [_] => rfl
  | y :: y' :: rest => by
      simp only [fixedListProto, listProto, FixedProto.toProto_verify]
      congr 1; funext b; cases b <;> [exact fixedListProto_toProto d (y' :: rest); rfl]

/-- Every `fixedListProto` respects every fixed bank `B` (since it makes no auxiliary calls). -/
lemma fixedListProto_respectsBank {Θ Y J Z : Type*} (B : FixedBank Θ J Z) (d : Y) :
    ∀ (L : List Y) (tr : List (J × Z)), (fixedListProto d L).RespectsBank B tr
  | [], _ => trivial | [_], _ => trivial
  | _ :: y' :: rest, tr => ⟨trivial, fixedListProto_respectsBank B d (y' :: rest) tr⟩

/-- Every `listProto` draws no private learner randomness. -/
lemma listProto_noRand {Θ Y Z : Type*} (d : Y) :
    ∀ L : List Y, (listProto (Θ := Θ) (Z := Z) d L).NoRand
  | [] => by simp [listProto] | [_] => by simp [listProto]
  | _ :: y' :: rest => by simp [listProto, listProto_noRand d (y' :: rest)]

/-- Any target-only protocol is trivially source-first. -/
lemma isTargetOnly_isSourceFirst {Θ Y Z : Type*} :
    ∀ {t : Proto Θ Y Z}, t.IsTargetOnly → t.IsSourceFirst
  | .stop _, _ => trivial
  | .verify y g, ht =>
      (Proto.isSourceFirst_verify y g).mpr ((Proto.isTargetOnly_verify y g).mp ht)
  | .call _ _, ht => ht.elim | .rand _ _, ht => fun z ↦ isTargetOnly_isSourceFirst (ht z)

private def readCodeFixed {Θ : Type*} (S : Finset Θ) (c : Θ → List Bool) (d : Θ) :
    ℕ → List Bool → FixedProto Θ Θ ℕ Bool
  | 0, u => fixedListProto d (S.filter fun θ ↦ c θ = u).toList
  | k + 1, u =>
      if ∃ θ ∈ S, c θ = u then fixedListProto d (S.filter fun θ ↦ c θ = u).toList
      else .call u.length (fun θ ↦ PMF.pure ((c θ).getD u.length false)) fun b ↦
        readCodeFixed S c d k (u ++ [b])

private lemma readCodeFixed_props {Θ : Type*} (S : Finset Θ) (c : Θ → List Bool) (d : Θ)
    {n : ℕ} (hblk : ∀ u, (S.filter fun θ ↦ c θ = u).card ≤ n + 1) :
    ∀ (k : ℕ) (u : List Bool) (tr : List (ℕ × Bool)),
      (readCodeFixed S c d k u).RespectsBank (bitSourceBank c) tr ∧
      (readCodeFixed S c d k u).toProto.IsSourceFirst ∧
      (readCodeFixed S c d k u).toProto.NoRand ∧
      (readCodeFixed S c d k u).toProto.vdepth ≤ n ∧
      (readCodeFixed S c d k u).toProto.qdepth ≤ k := by
  have hleaf (k : ℕ) (u : List Bool) (tr : List (ℕ × Bool)) :
      (fixedListProto (Θ := Θ) (J := ℕ) (Z := Bool) d
        (S.filter fun θ ↦ c θ = u).toList).RespectsBank (bitSourceBank c) tr ∧
      (fixedListProto (Θ := Θ) (J := ℕ) (Z := Bool) d
        (S.filter fun θ ↦ c θ = u).toList).toProto.IsSourceFirst ∧
      (fixedListProto (Θ := Θ) (J := ℕ) (Z := Bool) d
        (S.filter fun θ ↦ c θ = u).toList).toProto.NoRand ∧
      (fixedListProto (Θ := Θ) (J := ℕ) (Z := Bool) d
        (S.filter fun θ ↦ c θ = u).toList).toProto.vdepth ≤ n ∧
      (fixedListProto (Θ := Θ) (J := ℕ) (Z := Bool) d
        (S.filter fun θ ↦ c θ = u).toList).toProto.qdepth ≤ k := by
    refine ⟨fixedListProto_respectsBank _ d _ tr, ?_, ?_, ?_, ?_⟩ <;> rw [fixedListProto_toProto]
    · exact isTargetOnly_isSourceFirst (listProto_isTargetOnly d _)
    · exact listProto_noRand d _
    · have h1 := listProto_vdepth_le (Θ := Θ) (Z := Bool) d (S.filter fun θ ↦ c θ = u).toList
      rw [length_toList] at h1; have := hblk u; omega
    · rw [listProto_qdepth]; exact Nat.zero_le _
  intro k; induction k with
  | zero => intro u tr; exact hleaf 0 u tr
  | succ k ih =>
      intro u tr; dsimp only [readCodeFixed]; split_ifs
      · exact hleaf (k + 1) u tr
      · have ih' (b : Bool) := ih (u ++ [b]) (tr ++ [(u.length, b)])
        refine ⟨⟨by simp, by rfl, fun b ↦ (ih' b).1⟩, fun b ↦ (ih' b).2.1,
          (Proto.noRand_call _ _).mpr fun b ↦ (ih' b).2.2.1,
          by rw [FixedProto.toProto_call, Proto.vdepth_call]
             exact Finset.sup_le fun b _ ↦ (ih' b).2.2.2.1,
          by rw [FixedProto.toProto_call, Proto.qdepth_call]
             have := Finset.sup_le fun b (_ : b ∈ univ) ↦ (ih' b).2.2.2.2; omega⟩

private lemma readCodeFixed_spec {Θ : Type*} [DecidableEq Θ] (S : Finset Θ)
    (c : Θ → List Bool) (d : Θ) {n : ℕ}
    (hpf : ∀ θ ∈ S, ∀ θ' ∈ S, c θ' <+: c θ → c θ' = c θ)
    (hblk : ∀ u, (S.filter fun θ ↦ c θ = u).card ≤ n + 1) {θ : Θ} (hθ : θ ∈ S) :
    ∀ (k : ℕ) (u : List Bool), u <+: c θ → (c θ).length ≤ u.length + k →
      (readCodeFixed S c d k u).toProto.acc uniqAcc exactVerifier θ = 1 ∧
        (readCodeFixed S c d k u).toProto.ecalls uniqAcc exactVerifier θ + u.length =
          (c θ).length := by
  have hleaf : (fixedListProto (Θ := Θ) (J := ℕ) (Z := Bool) d
        (S.filter fun θ' ↦ c θ' = c θ).toList).toProto.acc uniqAcc exactVerifier θ = 1 ∧
      (fixedListProto (Θ := Θ) (J := ℕ) (Z := Bool) d
        (S.filter fun θ' ↦ c θ' = c θ).toList).toProto.ecalls uniqAcc exactVerifier θ = 0 := by
    rw [fixedListProto_toProto]; let F := S.filter fun θ' ↦ c θ' = c θ
    have hmem : θ ∈ F := mem_filter.mpr ⟨hθ, rfl⟩; have hcard : F.card ≤ n + 1 := hblk (c θ)
    have hv : (listProto (Θ := Θ) (Z := Bool) d F.toList).vdepth ≤ n := by
      have h1 := listProto_vdepth_le (Θ := Θ) (Z := Bool) d F.toList
      rw [length_toList] at h1; omega
    refine ⟨?_, listProto_ecalls d uniqAcc exactVerifier F.toList θ⟩
    rw [← Proto.succ_eq_acc_of_vdepth_le uniqAcc exactVerifier hv θ,
      listProto_succ_eq_cov d uniqAcc F ⟨θ, hmem⟩ n hcard θ, cov_uniqAcc,
      ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
  intro k; induction k with
  | zero =>
      intro u hu hlen
      have hu_eq : u = c θ := hu.eq_of_length (le_antisymm hu.length_le (by omega))
      subst hu_eq; exact ⟨hleaf.1, by simp [readCodeFixed, hleaf.2]⟩
  | succ k ih =>
      intro u hu hlen; dsimp only [readCodeFixed]; split_ifs with hex
      · obtain ⟨θ', hθ', hc'⟩ := hex
        have hu_eq : u = c θ := hc' ▸ hpf θ hθ θ' hθ' (hc' ▸ hu)
        subst hu_eq; exact ⟨hleaf.1, by rw [hleaf.2, zero_add]⟩
      · have hne : c θ ≠ u := fun h ↦ hex ⟨θ, hθ, h⟩; obtain ⟨r, hr⟩ := hu
        obtain ⟨b, r', rfl⟩ : ∃ b r', r = b :: r' := by
          cases r with
          | nil => exact absurd (by simpa using hr.symm) hne
          | cons b r' => exact ⟨b, r', rfl⟩
        have hbit : (c θ).getD u.length false = b := by
          rw [← hr]; simp [List.getD_eq_getElem?_getD]
        obtain ⟨ha, he⟩ := ih (u ++ [b]) ⟨r', by rw [← hr]; simp⟩ (by simp; omega)
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at he
        rw [FixedProto.toProto_call, Proto.acc_call, Proto.ecalls_call,
          sum_pure_bool, sum_pure_bool, hbit, ha]; exact ⟨rfl, by linarith⟩

/-- List-Kraft block coding theorem: if lengths `L ≥ 1` on `S` satisfy `∑_{θ ∈ S} 2^{-L(θ)} ≤
ℓ / 2` with `1 ≤ ℓ`, sorting `S` by `L` into blocks of size `ℓ` and applying Kraft's converse
yields a binary assignment `c : Θ → List Bool` that is prefix-free up to codeword equality on `S`,
obeys `(c θ).length ≤ L θ`, and puts at most `ℓ` worlds of `S` in each codeword fiber. -/
theorem exists_listKraft_code {Θ : Type*} (S : Finset Θ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (L : Θ → ℕ)
    (hL1 : ∀ θ ∈ S, 1 ≤ L θ) (hsum : ∑ θ ∈ S, (1 / 2 : ℝ) ^ L θ ≤ (ℓ : ℝ) / 2) :
    ∃ c : Θ → List Bool, (∀ θ ∈ S, (c θ).length ≤ L θ) ∧
      (∀ θ ∈ S, ∀ θ' ∈ S, c θ' <+: c θ → c θ' = c θ) ∧
      ∀ u : List Bool, (S.filter fun θ ↦ c θ = u).card ≤ ℓ := by
  classical
  let N := S.card; let e₀ : Fin N ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e : Fin N ≃ S := (Tuple.sort fun i ↦ L (e₀ i).1).trans e₀
  let LN : Fin N → ℕ := fun i ↦ L (e i).1
  have hmono : Monotone LN := Tuple.monotone_sort fun i ↦ L (e₀ i).1
  have hsumN : ∑ i : Fin N, (1 / 2 : ℝ) ^ LN i ≤ (ℓ : ℝ) / 2 := by
    calc ∑ i : Fin N, (1 / 2 : ℝ) ^ LN i
        = ∑ x : S, (1 / 2 : ℝ) ^ L x.1 :=
          Fintype.sum_equiv e (fun i ↦ (1 / 2 : ℝ) ^ LN i)
            (fun x : S ↦ (1 / 2 : ℝ) ^ L x.1) fun _ ↦ rfl
      _ = ∑ θ ∈ S, (1 / 2 : ℝ) ^ L θ := Finset.sum_coe_sort S fun θ ↦ (1 / 2 : ℝ) ^ L θ
      _ ≤ (ℓ : ℝ) / 2 := hsum
  let B := (N + ℓ - 1) / ℓ
  have hstart {j : ℕ} (hj : j < B) : j * ℓ < N := by
    have h1 : (j + 1) * ℓ ≤ B * ℓ := Nat.mul_le_mul_right _ hj
    have h2 : B * ℓ ≤ N + ℓ - 1 := Nat.div_mul_le_self (N + ℓ - 1) ℓ
    rw [add_mul, one_mul] at h1; omega
  let D : Fin B → ℕ := fun j ↦ LN ⟨j.1 * ℓ, hstart j.2⟩
  have hKraft : ∑ j : Fin B, (1 / (Fintype.card Bool : ℝ)) ^ D j ≤ 1 := by
    have hcb : (Fintype.card Bool : ℝ) = 2 := by norm_num
    rw [hcb]; let g : ℕ → ℝ := fun i ↦ if h : i < N then (1 / 2 : ℝ) ^ LN ⟨i, h⟩ else 0
    have hg0 (i : ℕ) : 0 ≤ g i := by dsimp [g]; split_ifs <;> positivity
    have hgsum : ∑ i ∈ range N, g i ≤ (ℓ : ℝ) / 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact (sum_congr rfl fun i _ ↦ by simp [g, i.2]).le.trans hsumN
    rw [show ∑ j : Fin B, (1 / 2 : ℝ) ^ D j = ∑ j ∈ range B, g (j * ℓ) by
      rw [← Fin.sum_univ_eq_sum_range fun j ↦ g (j * ℓ)]
      exact sum_congr rfl fun j _ ↦ by simp [g, D, hstart j.2]]
    have hblock (a : ℕ) :
        ∑ i ∈ range (a * ℓ), g i = ∑ j ∈ range a, ∑ t ∈ range ℓ, g (j * ℓ + t) := by
      induction a with
      | zero => simp
      | succ a ih => rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ]
    rcases Nat.eq_zero_or_pos B with hB0 | hBpos; · simp [hB0]
    · obtain ⟨K', hK'⟩ : ∃ K', B = K' + 1 := ⟨B - 1, by omega⟩
      have hK'N : K' * ℓ < N := hstart (by omega); rw [hK', sum_range_succ']
      have hfirst : g (0 * ℓ) ≤ 1 / 2 := by
        have hN : 0 < N := by simpa using hstart (j := 0) (by omega)
        simp only [zero_mul, g, hN, ↓reduceDIte]
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (hL1 _ (e _).2)).trans_eq (pow_one _)
      have hrest : (ℓ : ℝ) * ∑ j ∈ range K', g ((j + 1) * ℓ) ≤ (ℓ : ℝ) / 2 := by
        rw [mul_sum]
        calc ∑ j ∈ range K', (ℓ : ℝ) * g ((j + 1) * ℓ)
            ≤ ∑ j ∈ range K', ∑ t ∈ range ℓ, g (j * ℓ + t) := sum_le_sum fun j hj ↦ by
              have hjN : (j + 1) * ℓ < N := hstart (by rw [mem_range] at hj; omega)
              rw [show (ℓ : ℝ) * g ((j + 1) * ℓ) = ∑ _t ∈ range ℓ, g ((j + 1) * ℓ) by simp]
              refine sum_le_sum fun t ht ↦ ?_
              have hle : j * ℓ + t ≤ (j + 1) * ℓ := by
                rw [mem_range] at ht; rw [add_mul, one_mul]; omega
              simp only [g, lt_of_le_of_lt hle hjN, hjN, ↓reduceDIte]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (hmono (Fin.mk_le_mk.mpr hle))
          _ = ∑ i ∈ range (K' * ℓ), g i := (hblock K').symm
          _ ≤ ∑ i ∈ range N, g i := sum_le_sum_of_subset_of_nonneg
              (fun i hi ↦ by rw [mem_range] at hi ⊢; omega) fun i _ _ ↦ hg0 i
          _ ≤ (ℓ : ℝ) / 2 := hgsum
      linarith [le_of_mul_le_mul_left (show (ℓ : ℝ) * ∑ j ∈ range K', g ((j + 1) * ℓ) ≤
        (ℓ : ℝ) * (1 / 2) by linarith) (Nat.cast_pos.mpr hℓ)]
  obtain ⟨w, hwpf, hwlen⟩ := InformationTheory.exists_isPrefixFreeCode_of_sum_le_one D hKraft
  let pos : Θ → ℕ := fun θ ↦ if h : θ ∈ S then (e.symm ⟨θ, h⟩).1 else 0
  have hpos_lt (θ : Θ) (h : θ ∈ S) : pos θ < N := by
    simp only [pos, h, ↓reduceDIte]; exact (e.symm _).2
  have hpos_e (θ : Θ) (h : θ ∈ S) : (e ⟨pos θ, hpos_lt θ h⟩).1 = θ := by
    have heq : (⟨pos θ, hpos_lt θ h⟩ : Fin N) = e.symm ⟨θ, h⟩ := by ext; simp [pos, h]
    rw [heq, Equiv.apply_symm_apply]
  have hblk_lt (θ : Θ) (h : θ ∈ S) : pos θ / ℓ < B := by
    have h1 := hpos_lt θ h; have h2 : (pos θ + ℓ) / ℓ ≤ B := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ (by omega)] at h2; exact lt_of_lt_of_le (Nat.lt_succ_self _) h2
  let c : Θ → List Bool := fun θ ↦ if h : pos θ / ℓ < B then w ⟨pos θ / ℓ, h⟩ else []
  have hc_eq (θ : Θ) (h : θ ∈ S) : c θ = w ⟨pos θ / ℓ, hblk_lt θ h⟩ := by simp [c, hblk_lt θ h]
  refine ⟨c, fun θ h ↦ ?_, fun θ h θ' h' hpre ↦ ?_, fun u ↦ ?_⟩
  · rw [hc_eq θ h, hwlen]
    simpa [LN, D, hpos_e θ h] using hmono (Fin.mk_le_mk.mpr (Nat.div_mul_le_self (pos θ) ℓ) :
      (⟨pos θ / ℓ * ℓ, hstart (hblk_lt θ h)⟩ : Fin N) ≤ ⟨pos θ, hpos_lt θ h⟩)
  · rw [hc_eq θ h, hc_eq θ' h'] at hpre ⊢
    rw [InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hwpf _ _ hpre]
  · rcases (S.filter fun θ ↦ c θ = u).eq_empty_or_nonempty with h0 | ⟨θ₀, hθ₀⟩; · simp [h0]
    · obtain ⟨hθ₀S, hθ₀u⟩ := mem_filter.mp hθ₀; set J := pos θ₀ / ℓ
      have hmaps : Set.MapsTo pos (S.filter fun θ ↦ c θ = u : Set Θ)
          (Ico (J * ℓ) (J * ℓ + ℓ) : Set ℕ) := fun θ hθ ↦ by
        obtain ⟨hθS, hθu⟩ := mem_filter.mp hθ
        have hweq : w ⟨pos θ / ℓ, hblk_lt θ hθS⟩ = w ⟨pos θ₀ / ℓ, hblk_lt θ₀ hθ₀S⟩ := by
          rw [← hc_eq θ hθS, ← hc_eq θ₀ hθ₀S, hθu, hθ₀u]
        have heq_J : pos θ / ℓ = J := congrArg Fin.val (hwpf.injective hweq)
        rw [mem_coe, mem_Ico, ← heq_J]
        exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add (by omega)⟩
      have hinj : Set.InjOn pos (S.filter fun θ ↦ c θ = u : Set Θ) := fun θ₁ h₁ θ₂ h₂ h12 ↦ by
        rw [← hpos_e θ₁ (mem_filter.mp h₁).1, ← hpos_e θ₂ (mem_filter.mp h₂).1]
        exact congrArg (fun k : Fin N ↦ (e k).1) (Fin.ext h12)
      exact (card_le_card_of_injOn pos hmaps hinj).trans_eq (by simp)

/-- Zero-error list-Kraft code-reading protocol on any support `S` with slack sum `∑ a ≤ n + 1`:
achieves `acc = 1` and `ecalls = (c θ).length < log₂ (1 / a θ) + 2` on `S`. -/
theorem exists_zeroError_codeProto {Θ : Type*} [DecidableEq Θ] [Nonempty Θ]
    (S : Finset Θ) (a : Θ → ℝ) (ha0 : ∀ θ ∈ S, 0 < a θ) (ha1 : ∀ θ ∈ S, a θ ≤ 1)
    (n : ℕ) (hsum : ∑ θ ∈ S, a θ ≤ n + 1) :
    ∃ (c : Θ → List Bool) (t : FixedProto Θ Θ ℕ Bool),
      t.RespectsBank (bitSourceBank c) [] ∧ t.toProto.IsSourceFirst ∧ t.toProto.NoRand ∧
      t.toProto.vdepth ≤ n ∧ t.toProto.qdepth ≤ S.sup (fun θ ↦ ⌈Real.logb 2 (1 / a θ)⌉₊ + 1) ∧
      ∀ θ ∈ S, t.toProto.acc uniqAcc exactVerifier θ = 1 ∧
        t.toProto.ecalls uniqAcc exactVerifier θ = (c θ).length ∧
        t.toProto.ecalls uniqAcc exactVerifier θ < Real.logb 2 (1 / a θ) + 2 := by
  have hhalf (θ : Θ) (hθ : θ ∈ S) : (1 / 2 : ℝ) ^ ⌈Real.logb 2 (1 / a θ)⌉₊ ≤ a θ := by
    have hpow : 1 / a θ ≤ (2 : ℝ) ^ ⌈Real.logb 2 (1 / a θ)⌉₊ := by
      by_contra hlt; push Not at hlt
      have hlog := logb_two_lt (by positivity) hlt
      rw [logb_two_pow] at hlog; linarith [Nat.le_ceil (Real.logb 2 (1 / a θ))]
    rw [one_div_pow, div_le_iff₀ (by positivity)]; rwa [div_le_iff₀ (ha0 θ hθ), mul_comm] at hpow
  have hkr : ∑ θ ∈ S, (1 / 2 : ℝ) ^ (⌈Real.logb 2 (1 / a θ)⌉₊ + 1) ≤ ((n + 1 : ℕ) : ℝ) / 2 := by
    calc _ ≤ ∑ θ ∈ S, a θ / 2 := sum_le_sum fun θ hθ ↦ by rw [pow_succ]; linarith [hhalf θ hθ]
      _ = (∑ θ ∈ S, a θ) / 2 := (sum_div _ _ 2).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) / 2 := by push_cast; linarith
  obtain ⟨c, hlen, hpf, hblk⟩ := exists_listKraft_code S (n + 1) (by omega)
    (fun θ ↦ ⌈Real.logb 2 (1 / a θ)⌉₊ + 1) (fun _ _ ↦ by omega) hkr
  let K := S.sup fun θ ↦ (c θ).length; let t := readCodeFixed S c (Classical.arbitrary Θ) K []
  have hp := readCodeFixed_props S c (Classical.arbitrary Θ) hblk K [] []
  refine ⟨c, t, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
    hp.2.2.2.2.trans (Finset.sup_mono_fun fun θ hθ ↦ hlen θ hθ), fun θ hθ ↦ ?_⟩
  obtain ⟨hacc, hec⟩ := readCodeFixed_spec S c (Classical.arbitrary Θ) hpf hblk hθ K []
    List.nil_prefix (by simpa [K] using Finset.le_sup (f := fun θ' ↦ (c θ').length) hθ)
  simp only [List.length_nil, Nat.cast_zero, add_zero] at hec
  have hlg_nn : 0 ≤ Real.logb 2 (1 / a θ) :=
    div_nonneg (Real.log_nonneg ((one_le_div (ha0 θ hθ)).mpr (ha1 θ hθ))) log_two_pos.le
  have hlen_r : ((c θ).length : ℝ) ≤ (⌈Real.logb 2 (1 / a θ)⌉₊ : ℝ) + 1 := by
    exact_mod_cast hlen θ hθ
  exact ⟨hacc, hec, by linarith [Nat.ceil_lt_add_one hlg_nn]⟩

/-- Existence of a water-filling threshold `τ ∈ (0, 1]` on a support `S` with `n + 1 ≤ #S`. -/
theorem exists_tau_on_support {Θ : Type*} [Finite Θ] (q : PMF Θ) (n : ℕ)
    {S : Finset Θ} (hS : ∀ θ, θ ∈ S ↔ q θ ≠ 0) (hle : n + 1 ≤ S.card) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∑ θ ∈ S, min 1 ((q θ).toReal / τ) = n + 1 := by
  let _ := Fintype.ofFinite Θ
  have hsumS : ∑ θ ∈ S, (q θ).toReal = 1 := q.sum_toReal_eq_one ▸
    sum_subset (subset_univ S) fun θ _ hθ ↦ by simp [not_not.mp (mt (hS θ).mpr hθ)]
  obtain ⟨θ₀, hθ₀S, hθ₀_min⟩ := exists_min_image S (fun θ ↦ (q θ).toReal) (card_pos.mp (by omega))
  have hq₀ := toReal_pos_of_ne_zero ((hS θ₀).mp hθ₀S)
  have hq_le1 (θ : Θ) (hθ : θ ∈ S) : (q θ).toReal ≤ 1 :=
    hsumS ▸ single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hθ
  have hcont : ContinuousOn (fun τ : ℝ ↦ ∑ θ ∈ S, min 1 ((q θ).toReal / τ))
      (Set.Icc (q θ₀).toReal 1) := continuousOn_finsetSum S fun θ _ ↦ continuousOn_const.inf
    (continuousOn_const.div continuousOn_id fun x hx ↦ (lt_of_lt_of_le hq₀ hx.1).ne')
  have hg1 : ∑ θ ∈ S, min 1 ((q θ).toReal / 1) = 1 :=
    (sum_congr rfl fun θ hθ ↦ by rw [div_one]; exact min_eq_right (hq_le1 θ hθ)).trans hsumS
  have hga : ∑ θ ∈ S, min 1 ((q θ).toReal / (q θ₀).toReal) = S.card := by
    rw [sum_congr rfl fun θ hθ ↦ min_eq_left ((one_le_div hq₀).mpr (hθ₀_min θ hθ)),
      sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc' (hq_le1 θ₀ hθ₀S) hcont
    (show ((n : ℝ) + 1) ∈ Set.Icc (∑ θ ∈ S, min 1 ((q θ).toReal / 1))
      (∑ θ ∈ S, min 1 ((q θ).toReal / (q θ₀).toReal)) by
      rw [hg1, hga]; exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by exact_mod_cast hle⟩)
  exact ⟨τ, lt_of_lt_of_le hq₀ hτ_mem.1, hτ_mem.2, hτ_eq⟩

/-- Lower bound from water-filling threshold `τ` to zero-error rate–distortion
`Rn uniqAcc n q 1`. -/
theorem waterfill_le_Rn {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (q : PMF Θ) (n : ℕ) {S : Finset Θ} (hS : ∀ θ, θ ∈ S ↔ q θ ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) (hsum : ∑ θ ∈ S, min 1 ((q θ).toReal / τ) = n + 1) :
    ∑ θ ∈ S, (q θ).toReal * Real.logb 2 (1 / min 1 ((q θ).toReal / τ)) ≤ Rn uniqAcc n q 1 := by
  have hsumS : ∑ θ ∈ S, (q θ).toReal = 1 := q.sum_toReal_eq_one ▸
    sum_subset (subset_univ S) fun θ _ hθ ↦ by simp [not_not.mp (mt (hS θ).mpr hθ)]
  let a : Θ → ℝ := fun θ ↦ min 1 ((q θ).toReal / τ)
  have ha_pos (θ : Θ) (hθ : θ ∈ S) : 0 < a θ :=
    lt_min one_pos (div_pos (toReal_pos_of_ne_zero ((hS θ).mp hθ)) hτ)
  let w : Θ → ℝ := fun θ ↦ if θ ∈ S then max (q θ).toReal τ else 0
  have hw_nn (θ : Θ) : 0 ≤ w θ := by dsimp [w]; split_ifs <;> positivity
  have hw_div (θ : Θ) (hθ : θ ∈ S) : (q θ).toReal / w θ = a θ := by
    have hqp := toReal_pos_of_ne_zero ((hS θ).mp hθ); simp only [w, hθ, ↓reduceIte, a]
    rcases le_total τ (q θ).toReal with h | h
    · rw [max_eq_left h, div_self hqp.ne', min_eq_left ((one_le_div hτ).mpr h)]
    · rw [max_eq_right h, min_eq_right ((div_le_one hτ).mpr h)]
  set C := ∑ θ : Θ, w θ
  have hC_ge1 : 1 ≤ C := by
    rw [show C = ∑ θ ∈ S, w θ from (sum_subset (subset_univ S) fun θ _ hθ ↦ by simp [w, hθ]).symm,
      ← hsumS]; exact sum_le_sum fun θ hθ ↦ by simp [w, hθ]
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  let r : PMF Θ := weightPMF w hw_nn hC_pos
  have hqr : q.support ⊆ r.support := fun θ hθ ↦ by
    have hθS : θ ∈ S := (hS θ).mpr ((q.mem_support_iff θ).mp hθ)
    rw [PMF.mem_support_iff]; intro hr0; have htr : (r θ).toReal = 0 := by simp [hr0]
    rw [weightPMF_toReal] at htr
    exact (div_pos (by simp only [w, hθS, ↓reduceIte]; exact lt_max_of_lt_right hτ)
      hC_pos).ne' htr
  let A := S.filter fun θ ↦ τ ≤ (q θ).toReal; have hA_sub : A ⊆ S := filter_subset _ S
  have hSA_eq : ((n + 1 : ℝ) - A.card) * τ = ∑ θ ∈ S \ A, (q θ).toReal := by
    have hA_sum : ∑ θ ∈ A, a θ = A.card := by
      rw [sum_congr rfl fun θ hθ ↦ min_eq_left ((one_le_div hτ).mpr (mem_filter.mp hθ).2),
        sum_const, nsmul_eq_mul, mul_one]
    have hSA_sum : ∑ θ ∈ S \ A, a θ = (∑ θ ∈ S \ A, (q θ).toReal) / τ := by
      rw [sum_div]; refine sum_congr rfl fun θ hθ ↦ min_eq_right ((div_le_one hτ).mpr ?_)
      exact le_of_not_ge fun h ↦ (mem_sdiff.mp hθ).2 (mem_filter.mpr ⟨(mem_sdiff.mp hθ).1, h⟩)
    have hsp := sum_sdiff hA_sub (f := a); rw [hsum, hA_sum, hSA_sum] at hsp
    rw [show (n + 1 : ℝ) - A.card = (∑ θ ∈ S \ A, (q θ).toReal) / τ by linarith,
      div_mul_cancel₀ _ hτ.ne']
  have hVw_le : coverageVal uniqAcc n w ≤ 1 := by
    rw [coverageVal_def]; refine sup'_le _ _ fun L _ ↦ ?_
    rw [show ∑ θ : Θ, w θ * cov uniqAcc θ L.val = ∑ θ ∈ L.val, w θ by
      simp_rw [cov_uniqAcc, mul_ite, mul_one, mul_zero, ← sum_filter]
      exact sum_congr (by ext; simp) fun _ _ ↦ rfl]
    calc ∑ θ ∈ L.val, w θ ≤ ∑ θ ∈ L.val, ((if θ ∈ A then (q θ).toReal - τ else 0) + τ) :=
          sum_le_sum fun θ _ ↦ by
            by_cases hθA : θ ∈ A
            · simp [w, (mem_filter.mp hθA).1, hθA, max_eq_left (mem_filter.mp hθA).2]
            · simp only [hθA, ↓reduceIte, zero_add]; by_cases hθS : θ ∈ S
              · simp [w, hθS, max_eq_right (le_of_not_ge fun h ↦ hθA (mem_filter.mpr ⟨hθS, h⟩))]
              · simp [w, hθS, hτ.le]
      _ ≤ (∑ θ : Θ, if θ ∈ A then (q θ).toReal - τ else 0) + (n + 1 : ℝ) * τ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          refine add_le_add (sum_le_univ_sum_of_nonneg fun θ ↦ ?_)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast L.card_le) hτ.le)
          split_ifs with hθA
          · exact sub_nonneg.mpr (mem_filter.mp hθA).2
          · exact le_rfl
      _ = (∑ θ ∈ A, ((q θ).toReal - τ)) + (n + 1 : ℝ) * τ := by
          congr 1; rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ ↦ rfl
      _ = 1 := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
          linarith [sum_sdiff hA_sub (f := fun θ ↦ (q θ).toReal), hSA_eq, hsumS]
  have hVr_le : coverageVal uniqAcc n (fun θ ↦ (r θ).toReal) ≤ C⁻¹ := by
    rw [show (fun θ ↦ (r θ).toReal) = fun θ ↦ C⁻¹ * w θ from funext fun θ ↦ by
        rw [weightPMF_toReal, div_eq_inv_mul],
      coverageVal_smul uniqAcc n (inv_nonneg.mpr hC_pos.le) w]
    nlinarith [inv_nonneg.mpr hC_pos.le]
  have hacc : ∀ θ : Θ, ∃ y : Θ, uniqAcc θ y = true := fun θ ↦ ⟨θ, by simp⟩
  have hdual := thm2_dual_weak uniqAcc n q hacc ⟨zero_le_one, le_rfl⟩ hqr
  obtain ⟨θr, hθr⟩ := r.support_nonempty
  have hanti := klp_antitone_right zero_le_one le_rfl (coverageVal_pos_of_pos uniqAcc n
    (fun _ ↦ ENNReal.toReal_nonneg) (toReal_pos_of_ne_zero ((r.mem_support_iff θr).mp hθr))
    (hacc θr)) hVr_le (inv_le_one_of_one_le₀ hC_ge1)
  have hklp_C : klp 1 C⁻¹ = Real.logb 2 C := by
    rcases eq_or_lt_of_le hC_ge1 with hC1 | hCgt
    · rw [← hC1, inv_one, klp_self, Real.logb, Real.log_one, zero_div]
    · rw [klp_of_lt (inv_lt_one_of_one_lt₀ hCgt), klb_eq_logb]; simp
  have hkl_r : klPMF q r = Real.logb 2 C - ∑ θ ∈ S, (q θ).toReal * Real.logb 2 (1 / a θ) := by
    rw [klPMF_eq_sum, ← sum_subset (subset_univ S) fun θ _ hθ ↦ by
        simp [not_not.mp (mt (hS θ).mpr hθ)],
      show Real.logb 2 C = ∑ θ ∈ S, (q θ).toReal * Real.logb 2 C by
        rw [← sum_mul, hsumS, one_mul], ← sum_sub_distrib]
    refine sum_congr rfl fun θ hθ ↦ ?_
    rw [weightPMF_toReal, show (q θ).toReal / (w θ / C) = C * ((q θ).toReal / w θ) by
      field_simp [hC_pos.ne'], hw_div θ hθ, logb_two_mul hC_pos.ne' (ha_pos θ hθ).ne',
      one_div, logb_two_inv]; ring
  linarith

/-- Upper bound matching `waterfill_le_Rn`: `Rn uniqAcc n q 1` is at most the water-filling
objective whenever `n + 1 ≤ #S`. -/
theorem Rn_le_waterfill {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (q : PMF Θ) (n : ℕ) {S : Finset Θ} (hS : ∀ θ, θ ∈ S ↔ q θ ≠ 0) (hle : n + 1 ≤ S.card)
    {τ : ℝ} (hτ : 0 < τ) (hsum : ∑ θ ∈ S, min 1 ((q θ).toReal / τ) = n + 1) :
    Rn uniqAcc n q 1 ≤ ∑ θ ∈ S, (q θ).toReal * Real.logb 2 (1 / min 1 ((q θ).toReal / τ)) := by
  have hsumS : ∑ θ ∈ S, (q θ).toReal = 1 := q.sum_toReal_eq_one ▸
    sum_subset (subset_univ S) fun θ _ hθ ↦ by simp [not_not.mp (mt (hS θ).mpr hθ)]
  let a : Θ → ℝ := fun θ ↦ min 1 ((q θ).toReal / τ)
  have ha_nn (θ : Θ) : 0 ≤ a θ := le_min zero_le_one (div_nonneg ENNReal.toReal_nonneg hτ.le)
  have ha_pos (θ : Θ) (hθ : θ ∈ S) : 0 < a θ :=
    lt_min one_pos (div_pos (toReal_pos_of_ne_zero ((hS θ).mp hθ)) hτ)
  have ha_sum_univ : ∑ θ : Θ, a θ = n + 1 := hsum ▸ (sum_subset (subset_univ S) fun θ _ hθ ↦ by
    simp [a, not_not.mp (mt (hS θ).mpr hθ)]).symm
  have hacc : ∀ θ : Θ, ∃ y : Θ, uniqAcc θ y = true := fun θ ↦ ⟨θ, by simp⟩
  rw [thm2_dual uniqAcc n q hacc ⟨zero_le_one, le_rfl⟩]
  refine csSup_le ⟨_, q, Set.Subset.rfl, rfl⟩ ?_; rintro _ ⟨r, hqr, rfl⟩
  obtain ⟨θr, hθr⟩ := r.support_nonempty; set V := coverageVal uniqAcc n (fun θ ↦ (r θ).toReal)
  have hV_pos : 0 < V := coverageVal_pos_of_pos uniqAcc n (fun _ ↦ ENNReal.toReal_nonneg)
    (toReal_pos_of_ne_zero ((r.mem_support_iff θr).mp hθr)) (hacc θr)
  have hklp : klp 1 V = -Real.logb 2 V := by
    have hV_le : V ≤ 1 := (coverageVal_le_sum uniqAcc n fun _ ↦ ENNReal.toReal_nonneg).trans_eq
      r.sum_toReal_eq_one
    rcases eq_or_lt_of_le hV_le with hV1 | hVlt
    · rw [hV1, klp_self, Real.logb, Real.log_one, zero_div, neg_zero]
    · rw [klp_of_lt hVlt, klb_eq_logb]; simp
  obtain ⟨L, hLcard, hLtop, hLV⟩ := Vn_uniq_top n (fun θ ↦ (r θ).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg)
  have hLc : L.val.card = n + 1 := hLcard.trans (min_eq_left (hle.trans (card_le_univ S)))
  have hLne : L.val.Nonempty := card_pos.mp (by omega)
  let m := L.val.inf' hLne fun θ ↦ (r θ).toReal
  have hra_le : ∑ θ : Θ, (r θ).toReal * a θ ≤ V := by
    calc ∑ θ : Θ, (r θ).toReal * a θ
        ≤ ∑ θ : Θ, ((if θ ∈ L.val then (r θ).toReal - m else 0) + m * a θ) :=
          sum_le_sum fun θ _ ↦ by
            by_cases hθL : θ ∈ L.val
            · simp only [hθL, ↓reduceIte]; nlinarith [inf'_le (f := fun θ' ↦ (r θ').toReal) hθL,
                min_le_left (1 : ℝ) ((q θ).toReal / τ)]
            · simp only [hθL, ↓reduceIte, zero_add]
              obtain ⟨θ₁, hθ₁L, hθ₁m⟩ := exists_mem_eq_inf' hLne fun θ' ↦ (r θ').toReal
              nlinarith [hθ₁m ▸ hLtop θ₁ hθ₁L θ hθL, ha_nn θ]
      _ = (∑ θ ∈ L.val, ((r θ).toReal - m)) + m * ∑ θ : Θ, a θ := by
          rw [sum_add_distrib, ← mul_sum, ← sum_filter]
          congr 1; exact sum_congr (by ext; simp) fun _ _ ↦ rfl
      _ = V := by
          rw [sum_sub_distrib, sum_const, hLc, nsmul_eq_mul, ha_sum_univ, ← hLV]; push_cast; ring
  rw [hklp, klPMF_eq_sum, ← sum_subset (subset_univ S) fun θ _ hθ ↦ by
      simp [not_not.mp (mt (hS θ).mpr hθ)],
    show -Real.logb 2 V = ∑ θ ∈ S, (q θ).toReal * (-Real.logb 2 V) by
      rw [← sum_mul, hsumS, one_mul]]
  have hsum_ineq := sum_le_sum fun θ (hθ : θ ∈ S) ↦ by
    have hqp := toReal_pos_of_ne_zero ((hS θ).mp hθ)
    have hrp := toReal_pos_of_ne_zero ((r.mem_support_iff θ).mp (hqr ((q.mem_support_iff θ).mpr
      ((hS θ).mp hθ))))
    have hap := ha_pos θ hθ
    have hlog : Real.log 2 * ((q θ).toReal * (-Real.logb 2 V) -
        (q θ).toReal * Real.logb 2 ((q θ).toReal / (r θ).toReal) -
        (q θ).toReal * Real.logb 2 (1 / a θ)) =
        (q θ).toReal * Real.log (((r θ).toReal * a θ) / ((q θ).toReal * V)) := by
      simp only [Real.logb]
      rw [Real.log_div (mul_pos hrp hap).ne' (mul_pos hqp hV_pos).ne',
        Real.log_mul hrp.ne' hap.ne', Real.log_mul hqp.ne' hV_pos.ne',
        Real.log_div hqp.ne' hrp.ne', one_div, Real.log_inv]
      have h2l := log_two_pos.ne'; field_simp; ring
    have h1 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos hrp hap) (mul_pos hqp hV_pos))) hqp.le
    have h2r : (q θ).toReal * (((r θ).toReal * a θ) / ((q θ).toReal * V) - 1) =
        (r θ).toReal * a θ / V - (q θ).toReal := by field_simp [hqp.ne', hV_pos.ne']
    exact show Real.log 2 * ((q θ).toReal * (-Real.logb 2 V) -
        (q θ).toReal * Real.logb 2 ((q θ).toReal / (r θ).toReal) -
        (q θ).toReal * Real.logb 2 (1 / a θ)) ≤ (r θ).toReal * a θ / V - (q θ).toReal by linarith
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_div, hsumS]
    at hsum_ineq
  have hdiv : (∑ θ ∈ S, (r θ).toReal * a θ) / V - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hV_pos).mpr
    ((sum_le_univ_sum_of_nonneg fun θ ↦ mul_nonneg ENNReal.toReal_nonneg (ha_nn θ)).trans hra_le))
  nlinarith [log_two_pos]

/-- Unique-answer zero-error achievability: deterministic world-only bit sources support a
source-first zero-shared-randomness protocol achieving `acc = 1` in every world, `vdepth ≤ n`,
bounded `qdepth`, and expected calls `< Rn uniqAcc n q 1 + 2`. -/
theorem thm4ii_zero_error {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (q : PMF Θ)
    (hq : ∀ θ : Θ, q θ ≠ 0) (n : ℕ) :
    ∃ (c : Θ → List Bool) (t : FixedProto Θ Θ ℕ Bool),
      t.RespectsBank (bitSourceBank c) [] ∧ t.toProto.IsSourceFirst ∧ t.toProto.NoRand ∧
      t.toProto.vdepth ≤ n ∧
      t.toProto.qdepth ≤ univ.sup (fun θ ↦ ⌈Real.logb 2 (1 / (q θ).toReal)⌉₊ + 1) ∧
      (∀ θ : Θ, t.toProto.acc uniqAcc exactVerifier θ = 1) ∧
      (∀ θ : Θ, t.toProto.ecalls uniqAcc exactVerifier θ = (c θ).length) ∧
      t.toProto.pEcalls uniqAcc exactVerifier q < Rn uniqAcc n q 1 + 2 := by
  obtain ⟨θ₀, _⟩ := q.support_nonempty; have _ : Nonempty Θ := ⟨θ₀⟩
  rcases le_or_gt (Fintype.card Θ) (n + 1) with hsmall | hlarge
  · let c : Θ → List Bool := fun _ ↦ []; let t := readCodeFixed univ c θ₀ 0 []
    have hblk (u : List Bool) : ((univ : Finset Θ).filter fun θ ↦ c θ = u).card ≤ n + 1 :=
      (card_filter_le _ _).trans (by simpa using hsmall)
    have hp := readCodeFixed_props univ c θ₀ hblk 0 [] []
    have hsp (θ : Θ) := readCodeFixed_spec univ c θ₀ (fun _ _ _ _ _ ↦ rfl) hblk (mem_univ θ) 0 []
      List.nil_prefix (by simp [c])
    refine ⟨c, t, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.trans (Nat.zero_le _),
      fun θ ↦ (hsp θ).1, fun θ ↦ by simpa [c] using (hsp θ).2, ?_⟩
    have hp0 : t.toProto.pEcalls uniqAcc exactVerifier q = 0 := sum_eq_zero fun θ _ ↦ by
      have he : t.toProto.ecalls uniqAcc exactVerifier θ = 0 := by simpa [t, c] using (hsp θ).2
      rw [he, mul_zero]
    linarith [Rn_nonneg uniqAcc n q 1]
  · have hS (θ : Θ) : θ ∈ (univ : Finset Θ) ↔ q θ ≠ 0 := by simp [hq θ]
    obtain ⟨τ, hτ0, hτ1, hτ_sum⟩ := exists_tau_on_support q n hS (by simpa using hlarge.le)
    let a : Θ → ℝ := fun θ ↦ min 1 ((q θ).toReal / τ)
    have ha0 (θ : Θ) (_ : θ ∈ (univ : Finset Θ)) : 0 < a θ :=
      lt_min one_pos (div_pos (toReal_pos_of_ne_zero (hq θ)) hτ0)
    have hqa (θ : Θ) : (q θ).toReal ≤ a θ := le_min
      (q.sum_toReal_eq_one ▸ single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (mem_univ θ))
      (le_div_self ENNReal.toReal_nonneg hτ0 hτ1)
    obtain ⟨c, t, hB, hsf, hnr, hvd, hqd, hspec⟩ :=
      exists_zeroError_codeProto univ a ha0 (fun _ _ ↦ min_le_left _ _) n hτ_sum.le
    refine ⟨c, t, hB, hsf, hnr, hvd, hqd.trans (Finset.sup_mono_fun fun θ _ ↦
        Nat.add_le_add_right (Nat.ceil_mono (logb_two_le (one_div_pos.mpr (ha0 θ (mem_univ θ)))
          (one_div_le_one_div_of_le (toReal_pos_of_ne_zero (hq θ)) (hqa θ)))) 1),
      fun θ ↦ (hspec θ (mem_univ θ)).1, fun θ ↦ (hspec θ (mem_univ θ)).2.1, ?_⟩
    rw [Proto.pEcalls_def]
    calc ∑ θ : Θ, (q θ).toReal * t.toProto.ecalls uniqAcc exactVerifier θ
        < ∑ θ : Θ, (q θ).toReal * (Real.logb 2 (1 / a θ) + 2) :=
          sum_lt_sum_of_nonempty univ_nonempty fun θ _ ↦
            mul_lt_mul_of_pos_left (hspec θ (mem_univ θ)).2.2 (toReal_pos_of_ne_zero (hq θ))
      _ = (∑ θ : Θ, (q θ).toReal * Real.logb 2 (1 / a θ)) + 2 := by
          simp_rw [mul_add, sum_add_distrib, ← sum_mul, q.sum_toReal_eq_one, one_mul]
      _ ≤ Rn uniqAcc n q 1 + 2 := add_le_add_left (waterfill_le_Rn q n hS hτ0 hτ_sum) 2

/-- The additive constant `2` of the list-Kraft zero-error construction is approached on uniform
priors over `M = (n + 1) * 2 ^ j + 1` worlds as `j` grows. -/
theorem thm4ii_const_approached (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (j : ℕ), 1 ≤ j ∧
      let q : PMF (Fin ((n + 1) * 2 ^ j + 1)) := PMF.uniformFintype (Fin ((n + 1) * 2 ^ j + 1))
      let L : Fin ((n + 1) * 2 ^ j + 1) → ℕ :=
        fun _ ↦ ⌈Real.logb 2 ((((n + 1) * 2 ^ j + 1 : ℕ) : ℝ) / (n + 1))⌉₊ + 1
      (∀ θ, (L θ : ℝ) = j + 2) ∧
      Rn uniqAcc n q 1 = Real.logb 2 ((((n + 1) * 2 ^ j + 1 : ℕ) : ℝ) / (n + 1)) ∧
      Rn uniqAcc n q 1 + 2 - ε < ∑ θ, (q θ).toReal * (L θ : ℝ) := by
  have h2ε : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (1 / ((2 : ℝ) ^ ε - 1))
  let j := max 1 j₀; have hj1 : 1 ≤ j := le_max_left _ _; refine ⟨j, hj1, ?_⟩
  set M := (n + 1) * 2 ^ j + 1; let q : PMF (Fin M) := PMF.uniformFintype (Fin M)
  have hq_val (θ : Fin M) : (q θ).toReal = (M : ℝ)⁻¹ := by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
  have hq_ne (θ : Fin M) : q θ ≠ 0 :=
    ne_zero_of_toReal_pos (by rw [hq_val θ]; positivity)
  have hS (θ : Fin M) : θ ∈ (univ : Finset (Fin M)) ↔ q θ ≠ 0 := by simp [hq_ne θ]
  have hM_gt : n + 1 < M := by
    have : 2 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1)
    dsimp [M]; nlinarith
  have hval : (M : ℝ) / (n + 1 : ℝ) = (2 : ℝ) ^ j + 1 / (n + 1 : ℝ) := by
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    dsimp [M]; push_cast; field_simp [hn1]
  have hceil : ⌈Real.logb 2 ((M : ℝ) / (n + 1 : ℝ))⌉₊ = j + 1 := by
    have hgt : (2 : ℝ) ^ j < (M : ℝ) / (n + 1 : ℝ) := by
      rw [hval]; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    have hle : (M : ℝ) / (n + 1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      rw [hval, pow_succ]
      linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ n + 1 by linarith) (by positivity),
        show (2 : ℝ) ≤ (2 : ℝ) ^ j by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1]
    refine le_antisymm
      (Nat.ceil_le.mpr (logb_two_pow (j + 1) ▸ logb_two_le (by positivity) hle)) ?_
    exact_mod_cast (logb_two_pow j ▸ logb_two_lt (by positivity) hgt).trans_le (Nat.le_ceil _)
  have hL_eq : ∀ _ : Fin M, ((⌈Real.logb 2 ((M : ℝ) / (n + 1))⌉₊ + 1 : ℕ) : ℝ) = j + 2 :=
    fun _ ↦ by rw [hceil]; push_cast; ring
  have hRn : Rn uniqAcc n q 1 = Real.logb 2 ((M : ℝ) / (n + 1)) := by
    have hmin (θ : Fin M) : min 1 ((q θ).toReal / (1 / (n + 1 : ℝ))) = (n + 1 : ℝ) / M := by
      rw [hq_val θ, div_div_eq_mul_div, div_one, inv_mul_eq_div]
      exact min_eq_right ((div_le_one (by positivity)).mpr (by exact_mod_cast hM_gt.le))
    have hτ_sum : ∑ θ ∈ (univ : Finset (Fin M)),
        min 1 ((q θ).toReal / (1 / (n + 1 : ℝ))) = n + 1 := by
      simp_rw [hmin]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (by positivity)]
    rw [le_antisymm (Rn_le_waterfill q n hS (by simpa using hM_gt.le) (by positivity) hτ_sum)
      (waterfill_le_Rn q n hS (by positivity) hτ_sum)]
    simp_rw [hmin, one_div_div]; rw [← sum_mul, q.sum_toReal_eq_one, one_mul]
  refine ⟨hL_eq, hRn, ?_⟩
  rw [show ∑ θ : Fin M, (q θ).toReal * ((⌈Real.logb 2 ((M : ℝ) / (n + 1))⌉₊ + 1 : ℕ) : ℝ) =
      j + 2 by
    rw [sum_congr rfl fun θ _ ↦ by rw [hL_eq θ], ← sum_mul, q.sum_toReal_eq_one, one_mul], hRn]
  have hpow_gt : 1 / ((2 : ℝ) ^ ε - 1) < (n + 1 : ℝ) * (2 : ℝ) ^ j :=
    hj₀.trans_le ((show (j₀ : ℝ) ≤ (2 : ℝ) ^ j by
      exact_mod_cast (le_max_right 1 j₀).trans Nat.lt_two_pow_self.le).trans
      (le_mul_of_one_le_left (by positivity) (by linarith)))
  have hfrac_lt : 1 + 1 / ((n + 1 : ℝ) * (2 : ℝ) ^ j) < (2 : ℝ) ^ ε := by
    rw [div_lt_iff₀ (sub_pos.mpr h2ε)] at hpow_gt
    have hmul : 1 < (2 ^ ε - 1) * ((n + 1 : ℝ) * 2 ^ j) := by linarith
    linarith [(div_lt_iff₀ (by positivity)).mpr hmul]
  have hM_sp : (M : ℝ) / (n + 1) = (2 : ℝ) ^ j * (1 + 1 / ((n + 1 : ℝ) * (2 : ℝ) ^ j)) := by
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
    dsimp [M]; push_cast; field_simp [hn1, h2j]
  have hlog_lt : Real.logb 2 ((M : ℝ) / (n + 1)) < j + ε := by
    rw [hM_sp, logb_two_mul (by positivity) (by positivity), logb_two_pow]
    have hlt := logb_two_lt (by positivity) hfrac_lt
    have hrhs : Real.logb 2 ((2 : ℝ) ^ ε) = ε := by
      rw [Real.logb, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel_right₀ _ log_two_pos.ne']
    rw [hrhs] at hlt; linarith
  linarith

private lemma ecalls_ge_one_of_vdepth_zero {Θ Z : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Z]
    (hcard : 2 ≤ Fintype.card Θ) :
    ∀ (t : Proto Θ Θ Z), t.vdepth = 0 → (∀ θ : Θ, t.acc uniqAcc exactVerifier θ = 1) →
      ∀ θ : Θ, 1 ≤ t.ecalls uniqAcc exactVerifier θ
  | .stop y, _, hacc, _ => by
      exfalso
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card Θ)
      have ha := hacc a; have hb := hacc b; rw [Proto.acc_stop] at ha hb
      by_cases hay : a = y
      · simp [show b ≠ y from fun h ↦ hab (hay.trans h.symm)] at hb
      · simp [hay] at ha
  | .verify _ _, hv, _, _ => by rw [Proto.vdepth_verify] at hv; omega
  | .call K next, _, _, θ => by
      rw [Proto.ecalls_call]
      linarith [sum_nonneg fun z (_ : z ∈ univ) ↦ mul_nonneg (ENNReal.toReal_nonneg (a := K θ z))
        (proto_ecalls_nonneg uniqAcc exactVerifier (next z) θ)]
  | .rand μ next, hv, hacc, θ => by
      rw [Proto.vdepth_rand] at hv; rw [Proto.ecalls_rand]
      calc (1 : ℝ) = ∑ z : Z, (μ z).toReal * 1 := by rw [← sum_mul, μ.sum_toReal_eq_one, one_mul]
        _ ≤ ∑ z : Z, (μ z).toReal * (next z).ecalls uniqAcc exactVerifier θ :=
            sum_le_sum fun z _ ↦ by
              by_cases hz : μ z = 0; · simp [hz]
              · exact mul_le_mul_of_nonneg_left (ecalls_ge_one_of_vdepth_zero hcard (next z)
                  (Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun z' ↦ (next z').vdepth)
                    (mem_univ z)).trans hv.le))
                  (fun θ' ↦ pmf_sum_mul_eq_one_imp (fun z' ↦ proto_acc_le_one _ _ (next z') θ')
                    (by simpa [Proto.acc_rand] using hacc θ') hz) θ) ENNReal.toReal_nonneg

/-- No additive constant `c < 1` suffices for zero-error calls: for every `c < 1`, there exists a
full-support prior `q : PMF Bool` such that with `n = 0` (`haltLe = 1` on `q.support`), every
zero-error protocol satisfies `Rn uniqAcc 0 q 1 + c < t.pEcalls uniqAcc exactVerifier q`. -/
theorem thm4ii_no_constant_below_one_as {c : ℝ} (hc : c < 1) :
    ∃ q : PMF Bool, (∀ b : Bool, q b ≠ 0) ∧
      ∀ {Z : Type*} [Fintype Z] (t : Proto Bool Bool Z),
        (∀ b ∈ q.support, t.haltLe uniqAcc exactVerifier b 0 = 1) →
        1 ≤ t.pAcc uniqAcc exactVerifier q →
        Rn uniqAcc 0 q 1 + c < t.pEcalls uniqAcc exactVerifier q := by
  have h2_cont : Continuous (binEntropyBase2 : ℝ → ℝ) := by
    rw [show (binEntropyBase2 : ℝ → ℝ) = fun p ↦ Real.binEntropy p / Real.log 2 from
      funext binEntropyBase2_def]
    exact Real.binEntropy_continuous.div_const (Real.log 2)
  obtain ⟨r, hr_pos, hball⟩ := Metric.continuous_iff.mp h2_cont 0 (1 - c) (by linarith)
  let ε : ℝ := min (r / 2) (1 / 4)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hh2_lt : binEntropyBase2 ε < 1 - c := by
    have hb := hball ε (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
                           exact (min_le_left _ _).trans_lt (by linarith))
    rw [binEntropyBase2_zero, Real.dist_eq, sub_zero] at hb; exact (le_abs_self _).trans_lt hb
  let q : PMF Bool := PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then ε else 1 - ε))
    (bernoulli_pmf_sum hε0.le (by linarith))
  have hq_val (b : Bool) : (q b).toReal = if b then ε else 1 - ε := by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by cases b <;> simp <;> linarith)]
  have hq_ne (b : Bool) : q b ≠ 0 :=
    ne_zero_of_toReal_pos (by rw [hq_val]; cases b <;> simp <;> linarith)
  have hRn_le : Rn uniqAcc 0 q 1 ≤ binEntropyBase2 ε := by
    have hS (b : Bool) : b ∈ (univ : Finset Bool) ↔ q b ≠ 0 := by simp [hq_ne b]
    have hτ_sum : ∑ b ∈ (univ : Finset Bool), min 1 ((q b).toReal / 1) = (0 : ℕ) + 1 := by
      rw [Fintype.sum_bool, hq_val true, hq_val false]
      simp [min_eq_right (by linarith : ε ≤ 1), min_eq_right (by linarith : 1 - ε ≤ 1)]
    refine (Rn_le_waterfill q 0 hS (by simp) one_pos hτ_sum).trans_eq ?_
    rw [Fintype.sum_bool, hq_val true, hq_val false, binEntropyBase2_eq_logb]
    simp only [div_one, ite_true, Bool.false_eq_true, ite_false,
      min_eq_right (by linarith : ε ≤ 1), min_eq_right (by linarith : 1 - ε ≤ 1),
      one_div, logb_two_inv]; ring
  refine ⟨q, hq_ne, fun {Z} _ t has hpacc ↦ ?_⟩
  have hpr := Proto.as_to_sure uniqAcc exactVerifier q t 0 has; let t' := t.prune 0
  have hpacc_le1 : t.pAcc uniqAcc exactVerifier q ≤ 1 :=
    q.sum_toReal_mul_le univ zero_le_one fun b _ ↦ proto_acc_le_one _ _ t b
  have ht'_pacc : t'.pAcc uniqAcc exactVerifier q = 1 := by
    have heq : t'.pSucc uniqAcc exactVerifier q 0 = t'.pAcc uniqAcc exactVerifier q :=
      sum_congr rfl fun b _ ↦ congrArg ((q b).toReal * ·)
        (Proto.succ_eq_acc_of_vdepth_le uniqAcc exactVerifier hpr.1 b)
    linarith [hpr.2.1]
  have hec1 := ecalls_ge_one_of_vdepth_zero (by simp) t' (Nat.eq_zero_of_le_zero hpr.1) fun b ↦
    pmf_sum_mul_eq_one_imp (fun b' ↦ proto_acc_le_one _ _ t' b')
      (by simpa [Proto.pAcc_def] using ht'_pacc) (hq_ne b)
  have hpE_ge1 : 1 ≤ t.pEcalls uniqAcc exactVerifier q := by
    rw [← hpr.2.2.2.1, Proto.pEcalls_def]
    calc (1 : ℝ) = ∑ b : Bool, (q b).toReal * 1 := by rw [← sum_mul, q.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ b : Bool, (q b).toReal * t'.ecalls uniqAcc exactVerifier b :=
        sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hec1 b) ENNReal.toReal_nonneg
  linarith

/-- Pathwise `vdepth = 0` specialization of `thm4ii_no_constant_below_one_as`. -/
theorem thm4ii_no_constant_below_one {c : ℝ} (hc : c < 1) :
    ∃ q : PMF Bool, (∀ b : Bool, q b ≠ 0) ∧
      ∀ {Z : Type*} [Fintype Z] (t : Proto Bool Bool Z),
        t.vdepth = 0 → (∀ b : Bool, t.acc uniqAcc exactVerifier b = 1) →
        Rn uniqAcc 0 q 1 + c < t.pEcalls uniqAcc exactVerifier q := by
  obtain ⟨q, hq_ne, hmain⟩ := thm4ii_no_constant_below_one_as hc
  refine ⟨q, hq_ne, fun {Z} _ t hv0 hacc ↦ hmain t (fun b _ ↦ ?_) ?_⟩
  · let rec hhalt : ∀ (u : Proto Bool Bool Z) (b : Bool),
        u.vdepth = 0 → u.haltLe uniqAcc exactVerifier b 0 = 1
      | .stop _, _, _ => rfl | .verify _ _, _, hv => by rw [Proto.vdepth_verify] at hv; omega
      | .call K g, b, hv => by
          rw [Proto.vdepth_call] at hv; rw [Proto.haltLe_call]
          simp_rw [fun z ↦ hhalt (g z) b (Nat.eq_zero_of_le_zero
            ((Finset.le_sup (f := fun z' ↦ (g z').vdepth) (mem_univ z)).trans hv.le)), mul_one]
          exact (K b).sum_toReal_eq_one
      | .rand μ g, b, hv => by
          rw [Proto.vdepth_rand] at hv; rw [Proto.haltLe_rand]
          simp_rw [fun z ↦ hhalt (g z) b (Nat.eq_zero_of_le_zero
            ((Finset.le_sup (f := fun z' ↦ (g z').vdepth) (mem_univ z)).trans hv.le)), mul_one]
          exact μ.sum_toReal_eq_one
    exact hhalt t b hv0
  · rw [Proto.pAcc_def]; simp_rw [hacc, mul_one]; exact q.sum_toReal_eq_one.ge

end ZeroErrorUnique

end Papers.arxiv_2610_12211

end
