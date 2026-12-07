module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingjie Li, and Isaac M. Sonin,
"The Test and Find Model", arXiv:2608.29390 (v1), https://arxiv.org/abs/2608.29390v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_29390.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Two-Box Illustrative Example of the Test and Find Model

This module formalizes the two-box, single-object ($n = 2$, $k = 1$) Test and Find (TF) problem
with tag budget $m \in \{1, 2\}$, identical site testing sensitivities $a_i = a$ and specificities
$b_i = b$, general site rewards $c_1, c_2$ and penalties $d_1, d_2$, and arbitrary prior
$\pi = (x, 1 - x)$ for $x \in [0, 1]$, connecting every formula directly to the general carriers
and optimal-strategy predicates in `Papers.arxiv_2608_29390.Defs`.

## Main declarations

* Allocations, prior, and signals: `Papers.arxiv_2608_29390.tfTwoBoxGamma1`,
  `Papers.arxiv_2608_29390.tfTwoBoxGamma2`,
  `Papers.arxiv_2608_29390.tfTwoBoxGamma1_ne_tfTwoBoxGamma2`,
  `Papers.arxiv_2608_29390.eq_tfTwoBoxGamma1_or_eq_tfTwoBoxGamma2`,
  `Papers.arxiv_2608_29390.tfTwoBoxPrior`,
  `Papers.arxiv_2608_29390.tfTwoBoxSig`, `Papers.arxiv_2608_29390.bijective_tfTwoBoxSig`.
* Channel, marginal, posterior empty-box, and reward quantities:
  `Papers.arxiv_2608_29390.tfTwoBoxE1`–`Papers.arxiv_2608_29390.tfTwoBoxE4`,
  `Papers.arxiv_2608_29390.tfTwoBoxQ2`, `Papers.arxiv_2608_29390.tfTwoBoxQ3`,
  `Papers.arxiv_2608_29390.tfCondSignalProb_tfTwoBoxGamma1_sig0`–`sig3`,
  `Papers.arxiv_2608_29390.tfCondSignalProb_tfTwoBoxGamma2_sig0`–`sig3`,
  `Papers.arxiv_2608_29390.tfMarginalProb_tfTwoBoxPrior_sig0`–`sig3`,
  `Papers.arxiv_2608_29390.tfEmptyBoxProb_tfTwoBoxPrior_zero_sig0`–`sig3`,
  `Papers.arxiv_2608_29390.tfEmptyBoxProb_tfTwoBoxPrior_one_sig0`–`sig3`,
  `Papers.arxiv_2608_29390.tfTwoBoxAlpha1`, `Papers.arxiv_2608_29390.tfTwoBoxAlpha2`,
  `Papers.arxiv_2608_29390.tfTwoBoxR1`, `Papers.arxiv_2608_29390.tfTwoBoxR2`,
  `Papers.arxiv_2608_29390.tfSiteReward_tfTwoBoxPrior_zero_sig0`–`sig3`,
  `Papers.arxiv_2608_29390.tfSiteReward_tfTwoBoxPrior_one_sig0`–`sig3`,
  `Papers.arxiv_2608_29390.tfSiteReward_tfTwoBoxPrior_half_eq`,
  `Papers.arxiv_2608_29390.tfSiteReward_tfTwoBoxPrior_half_prior_half`.
* Derivatives, monotonicity, and zero-reward roots:
  `Papers.arxiv_2608_29390.hasDerivAt_tfTwoBoxAlpha1`,
  `Papers.arxiv_2608_29390.deriv_tfTwoBoxAlpha1_lt_zero`,
  `Papers.arxiv_2608_29390.strictAntiOn_tfTwoBoxAlpha1`,
  `Papers.arxiv_2608_29390.hasDerivAt_tfTwoBoxAlpha2`,
  `Papers.arxiv_2608_29390.deriv_tfTwoBoxAlpha2_pos`,
  `Papers.arxiv_2608_29390.strictMonoOn_tfTwoBoxAlpha2`,
  `Papers.arxiv_2608_29390.strictMonoOn_tfTwoBoxR1`,
  `Papers.arxiv_2608_29390.strictAntiOn_tfTwoBoxR2`,
  `Papers.arxiv_2608_29390.tfTwoBoxRoot1`, `Papers.arxiv_2608_29390.tfTwoBoxRoot2`,
  `Papers.arxiv_2608_29390.tfTwoBoxRoot1_mem_Ioo`,
  `Papers.arxiv_2608_29390.tfTwoBoxRoot2_mem_Ioo`,
  `Papers.arxiv_2608_29390.tfTwoBoxR1_eq_zero_iff`,
  `Papers.arxiv_2608_29390.tfTwoBoxR1_pos_iff`,
  `Papers.arxiv_2608_29390.tfTwoBoxR2_eq_zero_iff`,
  `Papers.arxiv_2608_29390.tfTwoBoxR2_pos_iff`.
* Overlapping intervals ($x_2(j) > x_1(j)$) and equal-reward root $x_*(j)$:
  `Papers.arxiv_2608_29390.isTopPositiveSubset_tfTwoBox_two_of_root1_lt_root2`,
  `Papers.arxiv_2608_29390.tfTwoBoxEqualRoot`,
  `Papers.arxiv_2608_29390.existsUnique_tfTwoBoxR1_eq_tfTwoBoxR2`,
  `Papers.arxiv_2608_29390.tfTwoBoxRoot1_lt_tfTwoBoxEqualRoot_and_lt_tfTwoBoxRoot2`,
  `Papers.arxiv_2608_29390.tfTwoBoxRoot1_le_tfTwoBoxEqualRoot_and_le_tfTwoBoxRoot2`,
  `Papers.arxiv_2608_29390.isTopPositiveSubset_tfTwoBox_one_of_root1_lt_root2`,
  `Papers.arxiv_2608_29390.isTopPositiveSubset_tfTwoBox_eq_of_mem_outer_intervals`.
* Non-overlapping intervals ($x_2(j) < x_1(j)$) and concrete parameter regimes:
  `Papers.arxiv_2608_29390.tfTwoBox_nonoverlap_line335_counterexample`,
  `Papers.arxiv_2608_29390.isTopPositiveSubset_tfTwoBox_of_root2_lt_root1`,
  `Papers.arxiv_2608_29390.card_le_one_and_iff_of_root2_lt_root1`,
  `Papers.arxiv_2608_29390.tfTwoBox_figure1_roots_overlap`,
  `Papers.arxiv_2608_29390.tfTwoBox_figure2_roots_disjoint`.

## Source correspondence

Formalizes Section 4 (lines 293–349) of `arXiv:2608.29390v1`:
allocations $\gamma(1), \gamma(2)$ and prior parameter $x \in [0, 1]$ (line 297), signals
$s(1)$–$s(4)$ and Table 1 (lines 299, 310–329), conditional site reward
formulas and the non-informative $a = b = 1/2$ specialization (lines 300–308), derivatives,
monotonicity, and zero-reward roots $x_1(j), x_2(j)$ (line 331), overlapping-interval optimal
decisions and equal-reward root $x_*(j)$ (line 333), non-overlapping-interval optimal decisions
(line 335), and the parameter regimes of Figures 1 and 2 (lines 337–348).

## Formalization Notes

Line 335 of `arXiv:2608.29390v1` contains a statement discrepancy in the non-overlapping case
$x_2(j) < x_1(j)$: carrying over the inequality directions from the $x_2(j) > x_1(j)$ case on
line 333 without swapping $x_1(j)$ and $x_2(j)$, line 335 writes that the decision maker tags only
Box 1 when $1 \ge x > x_2(j)$, tags no box when $x_2(j) > x > x_1(j)$, and tags only Box 2 when
$0 \le x \le x_1(j)$. When $x_2(j) < x_1(j)$, the middle condition $\{x \mid x_2(j) > x > x_1(j)\}$
is empty while $(x_2(j), 1]$ and $[0, x_1(j)]$ overlap on $(x_2(j), x_1(j)]$, where neither site
has positive expected reward. Below,
`Papers.arxiv_2608_29390.tfTwoBox_nonoverlap_line335_counterexample`
exhibits this explicitly at $x = 7/16$ under the Figure 2 parameters ($a = 2/3, b = 3/4, c_1 = 2,
c_2 = 3, d_1 = 2, d_2 = 5$, $s(1) = (1, 1)$, where $x_2(1) = 3/8 < 1/2 = x_1(1)$), and
`Papers.arxiv_2608_29390.isTopPositiveSubset_tfTwoBox_of_root2_lt_root1` establishes the repaired
partition: tag Box 1 on $(x_1(j), 1]$, tag no box on $[x_2(j), x_1(j)]$, and tag Box 2 on
$[0, x_2(j))$.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_29390

open ProbabilityTheory

private lemma fin_four_eq (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp

/-! ### 1. Allocations, Parameterized Prior, Signals, and Table 1 -/

/-- Allocation $\gamma(1) = (1, 0) \in \Gamma_{2,1}$ placing the single object in the first box. -/
def tfTwoBoxGamma1 : TFAllocation 2 1 := ⟨fun i ↦ if i = 0 then 1 else 0, by decide⟩

theorem tfTwoBoxGamma1_def : tfTwoBoxGamma1 = ⟨fun i ↦ if i = 0 then 1 else 0, by decide⟩ := by rfl

@[simp, grind =] theorem tfTwoBoxGamma1_val_zero : tfTwoBoxGamma1.1 0 = 1 := by rfl
@[simp, grind =] theorem tfTwoBoxGamma1_val_one : tfTwoBoxGamma1.1 1 = 0 := by rfl

/-- Allocation $\gamma(2) = (0, 1) \in \Gamma_{2,1}$ placing the single object in the second box. -/
def tfTwoBoxGamma2 : TFAllocation 2 1 := ⟨fun i ↦ if i = 0 then 0 else 1, by decide⟩

theorem tfTwoBoxGamma2_def : tfTwoBoxGamma2 = ⟨fun i ↦ if i = 0 then 0 else 1, by decide⟩ := by rfl

@[simp, grind =] theorem tfTwoBoxGamma2_val_zero : tfTwoBoxGamma2.1 0 = 0 := by rfl
@[simp, grind =] theorem tfTwoBoxGamma2_val_one : tfTwoBoxGamma2.1 1 = 1 := by rfl

/-- The two single-object allocations in two boxes are distinct. -/
theorem tfTwoBoxGamma1_ne_tfTwoBoxGamma2 : tfTwoBoxGamma1 ≠ tfTwoBoxGamma2 := by
  intro h; have h0 := congrFun (congrArg Subtype.val h) 0; simp at h0

/-- Every allocation in `TFAllocation 2 1` is either `tfTwoBoxGamma1` or `tfTwoBoxGamma2`. -/
theorem eq_tfTwoBoxGamma1_or_eq_tfTwoBoxGamma2 (γ : TFAllocation 2 1) :
    γ = tfTwoBoxGamma1 ∨ γ = tfTwoBoxGamma2 := by
  rcases γ with ⟨γ, hsum⟩; rw [Fin.sum_univ_two] at hsum
  rcases fin_two_eq_zero_or_one (γ 0) with h0 | h0 <;>
    rcases fin_two_eq_zero_or_one (γ 1) with h1 | h1
  · simp [h0, h1] at hsum
  · exact Or.inr <| Subtype.ext <| funext fun i ↦ by
      rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [h0, h1, tfTwoBoxGamma2_def]
  · exact Or.inl <| Subtype.ext <| funext fun i ↦ by
      rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [h0, h1, tfTwoBoxGamma1_def]
  · simp [h0, h1] at hsum

private lemma sum_tfAllocation_two_one {M : Type*} [AddCommMonoid M] (f : TFAllocation 2 1 → M) :
    ∑ γ : TFAllocation 2 1, f γ = f tfTwoBoxGamma1 + f tfTwoBoxGamma2 := by
  have huniv : (Finset.univ : Finset (TFAllocation 2 1)) = {tfTwoBoxGamma1, tfTwoBoxGamma2} := by
    ext γ; simp [eq_tfTwoBoxGamma1_or_eq_tfTwoBoxGamma2 γ]
  rw [huniv, Finset.sum_pair tfTwoBoxGamma1_ne_tfTwoBoxGamma2]

private lemma filter_empty_zero_tfAllocation_two_one :
    Finset.univ.filter (fun γ : TFAllocation 2 1 ↦ γ.1 0 = 0) = {tfTwoBoxGamma2} := by
  ext γ; rcases eq_tfTwoBoxGamma1_or_eq_tfTwoBoxGamma2 γ with rfl | rfl <;>
    simp [tfTwoBoxGamma1_ne_tfTwoBoxGamma2]

private lemma filter_empty_one_tfAllocation_two_one :
    Finset.univ.filter (fun γ : TFAllocation 2 1 ↦ γ.1 1 = 0) = {tfTwoBoxGamma1} := by
  ext γ; rcases eq_tfTwoBoxGamma1_or_eq_tfTwoBoxGamma2 γ with rfl | rfl <;>
    simp [tfTwoBoxGamma1_ne_tfTwoBoxGamma2.symm]

/-- Prior distribution on `TFAllocation 2 1` assigning probability $x \in [0, 1]$ to
`tfTwoBoxGamma1` and $1 - x$ to `tfTwoBoxGamma2`. -/
noncomputable def tfTwoBoxPrior (x : ℝ) (hx : x ∈ Set.Icc 0 1) : PMF (TFAllocation 2 1) :=
  PMF.ofFintype (fun γ ↦ if γ = tfTwoBoxGamma1 then ENNReal.ofReal x else ENNReal.ofReal (1 - x))
    (by
      rw [sum_tfAllocation_two_one]; simp only [↓reduceIte, tfTwoBoxGamma1_ne_tfTwoBoxGamma2.symm]
      rw [← ENNReal.ofReal_add hx.1 (sub_nonneg.mpr hx.2), add_sub_cancel, ENNReal.ofReal_one])

theorem tfTwoBoxPrior_def (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfTwoBoxPrior x hx =
      PMF.ofFintype
        (fun γ ↦ if γ = tfTwoBoxGamma1 then ENNReal.ofReal x else ENNReal.ofReal (1 - x))
        (by
          rw [sum_tfAllocation_two_one]
          simp only [↓reduceIte, tfTwoBoxGamma1_ne_tfTwoBoxGamma2.symm]
          rw [← ENNReal.ofReal_add hx.1 (sub_nonneg.mpr hx.2), add_sub_cancel,
            ENNReal.ofReal_one]) := by rfl

theorem tfTwoBoxPrior_apply_gamma1 (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfTwoBoxPrior x hx tfTwoBoxGamma1 = ENNReal.ofReal x := by simp [tfTwoBoxPrior_def]

theorem tfTwoBoxPrior_apply_gamma2 (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfTwoBoxPrior x hx tfTwoBoxGamma2 = ENNReal.ofReal (1 - x) := by
  simp [tfTwoBoxPrior_def, tfTwoBoxGamma1_ne_tfTwoBoxGamma2.symm]

@[simp, grind =] theorem toReal_tfTwoBoxPrior_gamma1 (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    (tfTwoBoxPrior x hx tfTwoBoxGamma1).toReal = x := by
  rw [tfTwoBoxPrior_apply_gamma1, ENNReal.toReal_ofReal hx.1]

@[simp, grind =] theorem toReal_tfTwoBoxPrior_gamma2 (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    (tfTwoBoxPrior x hx tfTwoBoxGamma2).toReal = 1 - x := by
  rw [tfTwoBoxPrior_apply_gamma2, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]

/-- Enumeration `0 ↦ (1, 1)`, `1 ↦ (1, 0)`, `2 ↦ (0, 1)`, `3 ↦ (0, 0)` of the four binary test
signals in `TFSignal 2`. -/
def tfTwoBoxSig : Fin 4 → TFSignal 2
  | 0 => fun i ↦ if i = 0 then 1 else 1
  | 1 => fun i ↦ if i = 0 then 1 else 0
  | 2 => fun i ↦ if i = 0 then 0 else 1
  | 3 => fun i ↦ if i = 0 then 0 else 0

theorem tfTwoBoxSig_def (j : Fin 4) :
    tfTwoBoxSig j = match j with
      | 0 => fun i ↦ if i = 0 then 1 else 1
      | 1 => fun i ↦ if i = 0 then 1 else 0
      | 2 => fun i ↦ if i = 0 then 0 else 1
      | 3 => fun i ↦ if i = 0 then 0 else 0 := by rfl

@[simp, grind =] theorem tfTwoBoxSig_zero_zero : tfTwoBoxSig 0 0 = 1 := by rfl
@[simp, grind =] theorem tfTwoBoxSig_zero_one : tfTwoBoxSig 0 1 = 1 := by rfl
@[simp, grind =] theorem tfTwoBoxSig_one_zero : tfTwoBoxSig 1 0 = 1 := by rfl
@[simp, grind =] theorem tfTwoBoxSig_one_one : tfTwoBoxSig 1 1 = 0 := by rfl
@[simp, grind =] theorem tfTwoBoxSig_two_zero : tfTwoBoxSig 2 0 = 0 := by rfl
@[simp, grind =] theorem tfTwoBoxSig_two_one : tfTwoBoxSig 2 1 = 1 := by rfl
@[simp, grind =] theorem tfTwoBoxSig_three_zero : tfTwoBoxSig 3 0 = 0 := by rfl
@[simp, grind =] theorem tfTwoBoxSig_three_one : tfTwoBoxSig 3 1 = 0 := by rfl

/-- `tfTwoBoxSig` is a bijection between `Fin 4` and the signal space `TFSignal 2`. -/
theorem bijective_tfTwoBoxSig : Function.Bijective tfTwoBoxSig := by
  refine ⟨fun j₁ j₂ h ↦ ?_, fun s ↦ ?_⟩
  · rcases fin_four_eq j₁ with rfl | rfl | rfl | rfl <;>
      rcases fin_four_eq j₂ with rfl | rfl | rfl | rfl <;>
      simp [funext_iff, Fin.forall_fin_two] at h ⊢
  · rcases fin_two_eq_zero_or_one (s 0) with h0 | h0 <;>
      rcases fin_two_eq_zero_or_one (s 1) with h1 | h1
    · exact ⟨3, funext fun i ↦ by rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [h0, h1]⟩
    · exact ⟨2, funext fun i ↦ by rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [h0, h1]⟩
    · exact ⟨1, funext fun i ↦ by rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [h0, h1]⟩
    · exact ⟨0, funext fun i ↦ by rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [h0, h1]⟩

/-- Conditional signal weight $e_1 = a(1 - b)$ for one true positive and one false positive. -/
def tfTwoBoxE1 (a b : ℝ) : ℝ := a * (1 - b)
theorem tfTwoBoxE1_def (a b : ℝ) : tfTwoBoxE1 a b = a * (1 - b) := by rfl

/-- Conditional signal weight $e_2 = a b$ for one true positive and one true negative. -/
def tfTwoBoxE2 (a b : ℝ) : ℝ := a * b
theorem tfTwoBoxE2_def (a b : ℝ) : tfTwoBoxE2 a b = a * b := by rfl

/-- Conditional signal weight $e_3 = (1 - a)(1 - b)$ for one false negative and one false positive.
-/
def tfTwoBoxE3 (a b : ℝ) : ℝ := (1 - a) * (1 - b)
theorem tfTwoBoxE3_def (a b : ℝ) : tfTwoBoxE3 a b = (1 - a) * (1 - b) := by rfl

/-- Conditional signal weight $e_4 = (1 - a) b$ for one false negative and one true negative. -/
def tfTwoBoxE4 (a b : ℝ) : ℝ := (1 - a) * b
theorem tfTwoBoxE4_def (a b : ℝ) : tfTwoBoxE4 a b = (1 - a) * b := by rfl

/-- Marginal probability $q_2(x) = x e_2 + (1 - x) e_3$ of signal `(1, 0)` under prior mass `x`. -/
def tfTwoBoxQ2 (a b x : ℝ) : ℝ := x * tfTwoBoxE2 a b + (1 - x) * tfTwoBoxE3 a b
theorem tfTwoBoxQ2_def (a b x : ℝ) :
    tfTwoBoxQ2 a b x = x * tfTwoBoxE2 a b + (1 - x) * tfTwoBoxE3 a b := by rfl

/-- Marginal probability $q_3(x) = x e_3 + (1 - x) e_2$ of signal `(0, 1)` under prior mass `x`. -/
def tfTwoBoxQ3 (a b x : ℝ) : ℝ := x * tfTwoBoxE3 a b + (1 - x) * tfTwoBoxE2 a b
theorem tfTwoBoxQ3_def (a b x : ℝ) :
    tfTwoBoxQ3 a b x = x * tfTwoBoxE3 a b + (1 - x) * tfTwoBoxE2 a b := by rfl

private lemma convex_comb_pos {u v x : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Set.Icc 0 1) :
    0 < x * u + (1 - x) * v := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simpa using hv
  · exact add_pos_of_pos_of_nonneg (mul_pos hxpos hu) (mul_nonneg (sub_nonneg.mpr hx.2) hv.le)

/-- `tfTwoBoxE1 a b` is strictly positive when $1/2 \le a < 1$ and $1/2 \le b < 1$. -/
theorem tfTwoBoxE1_pos {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) :
    0 < tfTwoBoxE1 a b := mul_pos (by linarith [ha.1, ha.2]) (by linarith [hb.1, hb.2])

/-- `tfTwoBoxE2 a b` is strictly positive when $1/2 \le a < 1$ and $1/2 \le b < 1$. -/
theorem tfTwoBoxE2_pos {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) :
    0 < tfTwoBoxE2 a b := mul_pos (by linarith [ha.1, ha.2]) (by linarith [hb.1, hb.2])

/-- `tfTwoBoxE3 a b` is strictly positive when $1/2 \le a < 1$ and $1/2 \le b < 1$. -/
theorem tfTwoBoxE3_pos {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) :
    0 < tfTwoBoxE3 a b := mul_pos (by linarith [ha.1, ha.2]) (by linarith [hb.1, hb.2])

/-- `tfTwoBoxE4 a b` is strictly positive when $1/2 \le a < 1$ and $1/2 \le b < 1$. -/
theorem tfTwoBoxE4_pos {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) :
    0 < tfTwoBoxE4 a b := mul_pos (by linarith [ha.1, ha.2]) (by linarith [hb.1, hb.2])

/-- `tfTwoBoxQ2 a b x` is strictly positive on $x \in [0, 1]$ when $1/2 \le a, b < 1$. -/
theorem tfTwoBoxQ2_pos {a b x : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1)
    (hx : x ∈ Set.Icc 0 1) : 0 < tfTwoBoxQ2 a b x :=
  convex_comb_pos (tfTwoBoxE2_pos ha hb) (tfTwoBoxE3_pos ha hb) hx

/-- `tfTwoBoxQ3 a b x` is strictly positive on $x \in [0, 1]$ when $1/2 \le a, b < 1$. -/
theorem tfTwoBoxQ3_pos {a b x : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1)
    (hx : x ∈ Set.Icc 0 1) : 0 < tfTwoBoxQ3 a b x :=
  convex_comb_pos (tfTwoBoxE3_pos ha hb) (tfTwoBoxE2_pos ha hb) hx

/-- Conditional probability $p(s(1) \mid \gamma(1)) = e_1$ under identical site testing `(a, b)`. -/
theorem tfCondSignalProb_tfTwoBoxGamma1_sig0 (a b : ℝ) :
    tfCondSignalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      tfTwoBoxGamma1.1 (tfTwoBoxSig 0) = tfTwoBoxE1 a b := by
  rw [tfCondSignalProb_def, Fin.prod_univ_two]; simp [tfTwoBoxE1_def]

/-- Conditional probability $p(s(2) \mid \gamma(1)) = e_2$ under identical site testing `(a, b)`. -/
theorem tfCondSignalProb_tfTwoBoxGamma1_sig1 (a b : ℝ) :
    tfCondSignalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      tfTwoBoxGamma1.1 (tfTwoBoxSig 1) = tfTwoBoxE2 a b := by
  rw [tfCondSignalProb_def, Fin.prod_univ_two]; simp [tfTwoBoxE2_def]

/-- Conditional probability $p(s(3) \mid \gamma(1)) = e_3$ under identical site testing `(a, b)`. -/
theorem tfCondSignalProb_tfTwoBoxGamma1_sig2 (a b : ℝ) :
    tfCondSignalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      tfTwoBoxGamma1.1 (tfTwoBoxSig 2) = tfTwoBoxE3 a b := by
  rw [tfCondSignalProb_def, Fin.prod_univ_two]; simp [tfTwoBoxE3_def]

/-- Conditional probability $p(s(4) \mid \gamma(1)) = e_4$ under identical site testing `(a, b)`. -/
theorem tfCondSignalProb_tfTwoBoxGamma1_sig3 (a b : ℝ) :
    tfCondSignalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      tfTwoBoxGamma1.1 (tfTwoBoxSig 3) = tfTwoBoxE4 a b := by
  rw [tfCondSignalProb_def, Fin.prod_univ_two]; simp [tfTwoBoxE4_def]

/-- Conditional probability $p(s(1) \mid \gamma(2)) = e_1$ under identical site testing `(a, b)`. -/
theorem tfCondSignalProb_tfTwoBoxGamma2_sig0 (a b : ℝ) :
    tfCondSignalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      tfTwoBoxGamma2.1 (tfTwoBoxSig 0) = tfTwoBoxE1 a b := by
  rw [tfCondSignalProb_def, Fin.prod_univ_two]; simp [tfTwoBoxE1_def, mul_comm]

/-- Conditional probability $p(s(2) \mid \gamma(2)) = e_3$ under identical site testing `(a, b)`. -/
theorem tfCondSignalProb_tfTwoBoxGamma2_sig1 (a b : ℝ) :
    tfCondSignalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      tfTwoBoxGamma2.1 (tfTwoBoxSig 1) = tfTwoBoxE3 a b := by
  rw [tfCondSignalProb_def, Fin.prod_univ_two]; simp [tfTwoBoxE3_def, mul_comm]

/-- Conditional probability $p(s(3) \mid \gamma(2)) = e_2$ under identical site testing `(a, b)`. -/
theorem tfCondSignalProb_tfTwoBoxGamma2_sig2 (a b : ℝ) :
    tfCondSignalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      tfTwoBoxGamma2.1 (tfTwoBoxSig 2) = tfTwoBoxE2 a b := by
  rw [tfCondSignalProb_def, Fin.prod_univ_two]; simp [tfTwoBoxE2_def, mul_comm]

/-- Conditional probability $p(s(4) \mid \gamma(2)) = e_4$ under identical site testing `(a, b)`. -/
theorem tfCondSignalProb_tfTwoBoxGamma2_sig3 (a b : ℝ) :
    tfCondSignalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      tfTwoBoxGamma2.1 (tfTwoBoxSig 3) = tfTwoBoxE4 a b := by
  rw [tfCondSignalProb_def, Fin.prod_univ_two]; simp [tfTwoBoxE4_def, mul_comm]

/-- Marginal probability $p(s(1) \mid \pi) = e_1$ under `tfTwoBoxPrior x hx`. -/
theorem tfMarginalProb_tfTwoBoxPrior_sig0 (a b x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfMarginalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) (tfTwoBoxSig 0) = tfTwoBoxE1 a b := by
  rw [tfMarginalProb_eq_sum_mul, sum_tfAllocation_two_one, toReal_tfTwoBoxPrior_gamma1,
    toReal_tfTwoBoxPrior_gamma2, tfCondSignalProb_tfTwoBoxGamma1_sig0,
    tfCondSignalProb_tfTwoBoxGamma2_sig0]; ring

/-- Marginal probability $p(s(2) \mid \pi) = q_2(x)$ under `tfTwoBoxPrior x hx`. -/
theorem tfMarginalProb_tfTwoBoxPrior_sig1 (a b x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfMarginalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) (tfTwoBoxSig 1) = tfTwoBoxQ2 a b x := by
  rw [tfMarginalProb_eq_sum_mul, sum_tfAllocation_two_one, toReal_tfTwoBoxPrior_gamma1,
    toReal_tfTwoBoxPrior_gamma2, tfCondSignalProb_tfTwoBoxGamma1_sig1,
    tfCondSignalProb_tfTwoBoxGamma2_sig1, tfTwoBoxQ2_def]

/-- Marginal probability $p(s(3) \mid \pi) = q_3(x)$ under `tfTwoBoxPrior x hx`. -/
theorem tfMarginalProb_tfTwoBoxPrior_sig2 (a b x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfMarginalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) (tfTwoBoxSig 2) = tfTwoBoxQ3 a b x := by
  rw [tfMarginalProb_eq_sum_mul, sum_tfAllocation_two_one, toReal_tfTwoBoxPrior_gamma1,
    toReal_tfTwoBoxPrior_gamma2, tfCondSignalProb_tfTwoBoxGamma1_sig2,
    tfCondSignalProb_tfTwoBoxGamma2_sig2, tfTwoBoxQ3_def]

/-- Marginal probability $p(s(4) \mid \pi) = e_4$ under `tfTwoBoxPrior x hx`. -/
theorem tfMarginalProb_tfTwoBoxPrior_sig3 (a b x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfMarginalProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) (tfTwoBoxSig 3) = tfTwoBoxE4 a b := by
  rw [tfMarginalProb_eq_sum_mul, sum_tfAllocation_two_one, toReal_tfTwoBoxPrior_gamma1,
    toReal_tfTwoBoxPrior_gamma2, tfCondSignalProb_tfTwoBoxGamma1_sig3,
    tfCondSignalProb_tfTwoBoxGamma2_sig3]; ring

/-- Posterior empty-box probability $\alpha_1((1, 1), \pi) = 1 - x$ when $e_1 \neq 0$. -/
theorem tfEmptyBoxProb_tfTwoBoxPrior_zero_sig0 {a b : ℝ} (he1 : tfTwoBoxE1 a b ≠ 0) (x : ℝ)
    (hx : x ∈ Set.Icc 0 1) :
    tfEmptyBoxProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig 0) = 1 - x := by
  rw [tfEmptyBoxProb_eq_div, filter_empty_zero_tfAllocation_two_one, Finset.sum_singleton,
    ← tfMarginalProb_eq_sum_mul, tfMarginalProb_tfTwoBoxPrior_sig0, toReal_tfTwoBoxPrior_gamma2,
    tfCondSignalProb_tfTwoBoxGamma2_sig0, mul_div_cancel_right₀ _ he1]

/-- Posterior empty-box probability $\alpha_1((1, 0), \pi) = (1 - x) e_3 / q_2(x)$. -/
theorem tfEmptyBoxProb_tfTwoBoxPrior_zero_sig1 (a b x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfEmptyBoxProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig 1) = (1 - x) * tfTwoBoxE3 a b / tfTwoBoxQ2 a b x := by
  rw [tfEmptyBoxProb_eq_div, filter_empty_zero_tfAllocation_two_one, Finset.sum_singleton,
    ← tfMarginalProb_eq_sum_mul, tfMarginalProb_tfTwoBoxPrior_sig1, toReal_tfTwoBoxPrior_gamma2,
    tfCondSignalProb_tfTwoBoxGamma2_sig1]

/-- Posterior empty-box probability $\alpha_1((0, 1), \pi) = (1 - x) e_2 / q_3(x)$. -/
theorem tfEmptyBoxProb_tfTwoBoxPrior_zero_sig2 (a b x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfEmptyBoxProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig 2) = (1 - x) * tfTwoBoxE2 a b / tfTwoBoxQ3 a b x := by
  rw [tfEmptyBoxProb_eq_div, filter_empty_zero_tfAllocation_two_one, Finset.sum_singleton,
    ← tfMarginalProb_eq_sum_mul, tfMarginalProb_tfTwoBoxPrior_sig2, toReal_tfTwoBoxPrior_gamma2,
    tfCondSignalProb_tfTwoBoxGamma2_sig2]

/-- Posterior empty-box probability $\alpha_1((0, 0), \pi) = 1 - x$ when $e_4 \neq 0$. -/
theorem tfEmptyBoxProb_tfTwoBoxPrior_zero_sig3 {a b : ℝ} (he4 : tfTwoBoxE4 a b ≠ 0) (x : ℝ)
    (hx : x ∈ Set.Icc 0 1) :
    tfEmptyBoxProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig 3) = 1 - x := by
  rw [tfEmptyBoxProb_eq_div, filter_empty_zero_tfAllocation_two_one, Finset.sum_singleton,
    ← tfMarginalProb_eq_sum_mul, tfMarginalProb_tfTwoBoxPrior_sig3, toReal_tfTwoBoxPrior_gamma2,
    tfCondSignalProb_tfTwoBoxGamma2_sig3, mul_div_cancel_right₀ _ he4]

/-- Posterior empty-box probability $\alpha_2((1, 1), \pi) = x$ when $e_1 \neq 0$. -/
theorem tfEmptyBoxProb_tfTwoBoxPrior_one_sig0 {a b : ℝ} (he1 : tfTwoBoxE1 a b ≠ 0) (x : ℝ)
    (hx : x ∈ Set.Icc 0 1) :
    tfEmptyBoxProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig 0) = x := by
  rw [tfEmptyBoxProb_eq_div, filter_empty_one_tfAllocation_two_one, Finset.sum_singleton,
    ← tfMarginalProb_eq_sum_mul, tfMarginalProb_tfTwoBoxPrior_sig0, toReal_tfTwoBoxPrior_gamma1,
    tfCondSignalProb_tfTwoBoxGamma1_sig0, mul_div_cancel_right₀ _ he1]

/-- Posterior empty-box probability $\alpha_2((1, 0), \pi) = x e_2 / q_2(x)$. -/
theorem tfEmptyBoxProb_tfTwoBoxPrior_one_sig1 (a b x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfEmptyBoxProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig 1) = x * tfTwoBoxE2 a b / tfTwoBoxQ2 a b x := by
  rw [tfEmptyBoxProb_eq_div, filter_empty_one_tfAllocation_two_one, Finset.sum_singleton,
    ← tfMarginalProb_eq_sum_mul, tfMarginalProb_tfTwoBoxPrior_sig1, toReal_tfTwoBoxPrior_gamma1,
    tfCondSignalProb_tfTwoBoxGamma1_sig1]

/-- Posterior empty-box probability $\alpha_2((0, 1), \pi) = x e_3 / q_3(x)$. -/
theorem tfEmptyBoxProb_tfTwoBoxPrior_one_sig2 (a b x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfEmptyBoxProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig 2) = x * tfTwoBoxE3 a b / tfTwoBoxQ3 a b x := by
  rw [tfEmptyBoxProb_eq_div, filter_empty_one_tfAllocation_two_one, Finset.sum_singleton,
    ← tfMarginalProb_eq_sum_mul, tfMarginalProb_tfTwoBoxPrior_sig2, toReal_tfTwoBoxPrior_gamma1,
    tfCondSignalProb_tfTwoBoxGamma1_sig2]

/-- Posterior empty-box probability $\alpha_2((0, 0), \pi) = x$ when $e_4 \neq 0$. -/
theorem tfEmptyBoxProb_tfTwoBoxPrior_one_sig3 {a b : ℝ} (he4 : tfTwoBoxE4 a b ≠ 0) (x : ℝ)
    (hx : x ∈ Set.Icc 0 1) :
    tfEmptyBoxProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig 3) = x := by
  rw [tfEmptyBoxProb_eq_div, filter_empty_one_tfAllocation_two_one, Finset.sum_singleton,
    ← tfMarginalProb_eq_sum_mul, tfMarginalProb_tfTwoBoxPrior_sig3, toReal_tfTwoBoxPrior_gamma1,
    tfCondSignalProb_tfTwoBoxGamma1_sig3, mul_div_cancel_right₀ _ he4]

/-- Real-domain posterior empty-box function $\alpha_1(s(j), x)$ for the first box across `ℝ`. -/
noncomputable def tfTwoBoxAlpha1 (a b : ℝ) (j : Fin 4) (x : ℝ) : ℝ :=
  match j with
  | 0 => 1 - x
  | 1 => (1 - x) * tfTwoBoxE3 a b / tfTwoBoxQ2 a b x
  | 2 => (1 - x) * tfTwoBoxE2 a b / tfTwoBoxQ3 a b x
  | 3 => 1 - x

theorem tfTwoBoxAlpha1_def (a b : ℝ) (j : Fin 4) (x : ℝ) :
    tfTwoBoxAlpha1 a b j x = match j with
      | 0 => 1 - x
      | 1 => (1 - x) * tfTwoBoxE3 a b / tfTwoBoxQ2 a b x
      | 2 => (1 - x) * tfTwoBoxE2 a b / tfTwoBoxQ3 a b x
      | 3 => 1 - x := by rfl

@[simp, grind =] theorem tfTwoBoxAlpha1_sig0 (a b x : ℝ) : tfTwoBoxAlpha1 a b 0 x = 1 - x := by rfl
@[simp, grind =] theorem tfTwoBoxAlpha1_sig1 (a b x : ℝ) :
    tfTwoBoxAlpha1 a b 1 x = (1 - x) * tfTwoBoxE3 a b / tfTwoBoxQ2 a b x := by rfl
@[simp, grind =] theorem tfTwoBoxAlpha1_sig2 (a b x : ℝ) :
    tfTwoBoxAlpha1 a b 2 x = (1 - x) * tfTwoBoxE2 a b / tfTwoBoxQ3 a b x := by rfl
@[simp, grind =] theorem tfTwoBoxAlpha1_sig3 (a b x : ℝ) : tfTwoBoxAlpha1 a b 3 x = 1 - x := by rfl

/-- Real-domain posterior empty-box function $\alpha_2(s(j), x)$ for the second box across `ℝ`. -/
noncomputable def tfTwoBoxAlpha2 (a b : ℝ) (j : Fin 4) (x : ℝ) : ℝ :=
  match j with
  | 0 => x
  | 1 => x * tfTwoBoxE2 a b / tfTwoBoxQ2 a b x
  | 2 => x * tfTwoBoxE3 a b / tfTwoBoxQ3 a b x
  | 3 => x

theorem tfTwoBoxAlpha2_def (a b : ℝ) (j : Fin 4) (x : ℝ) :
    tfTwoBoxAlpha2 a b j x = match j with
      | 0 => x
      | 1 => x * tfTwoBoxE2 a b / tfTwoBoxQ2 a b x
      | 2 => x * tfTwoBoxE3 a b / tfTwoBoxQ3 a b x
      | 3 => x := by rfl

@[simp, grind =] theorem tfTwoBoxAlpha2_sig0 (a b x : ℝ) : tfTwoBoxAlpha2 a b 0 x = x := by rfl
@[simp, grind =] theorem tfTwoBoxAlpha2_sig1 (a b x : ℝ) :
    tfTwoBoxAlpha2 a b 1 x = x * tfTwoBoxE2 a b / tfTwoBoxQ2 a b x := by rfl
@[simp, grind =] theorem tfTwoBoxAlpha2_sig2 (a b x : ℝ) :
    tfTwoBoxAlpha2 a b 2 x = x * tfTwoBoxE3 a b / tfTwoBoxQ3 a b x := by rfl
@[simp, grind =] theorem tfTwoBoxAlpha2_sig3 (a b x : ℝ) : tfTwoBoxAlpha2 a b 3 x = x := by rfl

/-- Real-domain conditional expected reward $R_1(s(j), x)$ for tagging the first box. -/
noncomputable def tfTwoBoxR1 (a b c1 d1 : ℝ) (j : Fin 4) (x : ℝ) : ℝ :=
  c1 - (c1 + d1) * tfTwoBoxAlpha1 a b j x

theorem tfTwoBoxR1_def (a b c1 d1 : ℝ) (j : Fin 4) (x : ℝ) :
    tfTwoBoxR1 a b c1 d1 j x = c1 - (c1 + d1) * tfTwoBoxAlpha1 a b j x := by rfl

/-- Real-domain conditional expected reward $R_2(s(j), x)$ for tagging the second box. -/
noncomputable def tfTwoBoxR2 (a b c2 d2 : ℝ) (j : Fin 4) (x : ℝ) : ℝ :=
  c2 - (c2 + d2) * tfTwoBoxAlpha2 a b j x

theorem tfTwoBoxR2_def (a b c2 d2 : ℝ) (j : Fin 4) (x : ℝ) :
    tfTwoBoxR2 a b c2 d2 j x = c2 - (c2 + d2) * tfTwoBoxAlpha2 a b j x := by rfl

/-- For $1/2 \le a, b < 1$ and $x \in [0, 1]$, `tfEmptyBoxProb` at site `0` agrees identically
with `tfTwoBoxAlpha1`. -/
theorem tfEmptyBoxProb_zero_eq_tfTwoBoxAlpha1 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (j : Fin 4) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfEmptyBoxProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig j) = tfTwoBoxAlpha1 a b j x := by
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · exact tfEmptyBoxProb_tfTwoBoxPrior_zero_sig0 (tfTwoBoxE1_pos ha hb).ne' x hx
  · exact tfEmptyBoxProb_tfTwoBoxPrior_zero_sig1 a b x hx
  · exact tfEmptyBoxProb_tfTwoBoxPrior_zero_sig2 a b x hx
  · exact tfEmptyBoxProb_tfTwoBoxPrior_zero_sig3 (tfTwoBoxE4_pos ha hb).ne' x hx

/-- For $1/2 \le a, b < 1$ and $x \in [0, 1]$, `tfEmptyBoxProb` at site `1` agrees identically
with `tfTwoBoxAlpha2`. -/
theorem tfEmptyBoxProb_one_eq_tfTwoBoxAlpha2 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (j : Fin 4) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfEmptyBoxProb (Function.const (Fin 2) a) (Function.const (Fin 2) b)
      (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig j) = tfTwoBoxAlpha2 a b j x := by
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · exact tfEmptyBoxProb_tfTwoBoxPrior_one_sig0 (tfTwoBoxE1_pos ha hb).ne' x hx
  · exact tfEmptyBoxProb_tfTwoBoxPrior_one_sig1 a b x hx
  · exact tfEmptyBoxProb_tfTwoBoxPrior_one_sig2 a b x hx
  · exact tfEmptyBoxProb_tfTwoBoxPrior_one_sig3 (tfTwoBoxE4_pos ha hb).ne' x hx

/-- For $1/2 \le a, b < 1$ and $x \in [0, 1]$, `tfSiteReward` at site `0` agrees identically
with `tfTwoBoxR1`. -/
theorem tfSiteReward_zero_eq_tfTwoBoxR1 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (c d : Fin 2 → ℝ) (j : Fin 4) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig j) = tfTwoBoxR1 a b (c 0) (d 0) j x := by
  rw [tfSiteReward_def, tfEmptyBoxProb_zero_eq_tfTwoBoxAlpha1 ha hb j x hx, tfTwoBoxR1_def]

/-- For $1/2 \le a, b < 1$ and $x \in [0, 1]$, `tfSiteReward` at site `1` agrees identically
with `tfTwoBoxR2`. -/
theorem tfSiteReward_one_eq_tfTwoBoxR2 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (c d : Fin 2 → ℝ) (j : Fin 4) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig j) = tfTwoBoxR2 a b (c 1) (d 1) j x := by
  rw [tfSiteReward_def, tfEmptyBoxProb_one_eq_tfTwoBoxAlpha2 ha hb j x hx, tfTwoBoxR2_def]

/-- Reward formula $R_1((1, 1), x) = c_1 - (c_1 + d_1)(1 - x)$ for the first box under `(1, 1)`. -/
theorem tfSiteReward_tfTwoBoxPrior_zero_sig0 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (c d : Fin 2 → ℝ) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig 0) = c 0 - (c 0 + d 0) * (1 - x) := by
  rw [tfSiteReward_zero_eq_tfTwoBoxR1 ha hb, tfTwoBoxR1_def, tfTwoBoxAlpha1_sig0]

/-- Reward formula $R_1((0, 0), x) = c_1 - (c_1 + d_1)(1 - x)$ for the first box under `(0, 0)`. -/
theorem tfSiteReward_tfTwoBoxPrior_zero_sig3 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (c d : Fin 2 → ℝ) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig 3) = c 0 - (c 0 + d 0) * (1 - x) := by
  rw [tfSiteReward_zero_eq_tfTwoBoxR1 ha hb, tfTwoBoxR1_def, tfTwoBoxAlpha1_sig3]

/-- Reward formula $R_1((1, 0), x) = c_1 - \frac{(c_1 + d_1)(1 - x) e_3}{x e_2 + (1 - x) e_3}$. -/
theorem tfSiteReward_tfTwoBoxPrior_zero_sig1 (a b : ℝ) (c d : Fin 2 → ℝ) (x : ℝ)
    (hx : x ∈ Set.Icc 0 1) :
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig 1) =
      c 0 - (c 0 + d 0) * (1 - x) * tfTwoBoxE3 a b /
        (x * tfTwoBoxE2 a b + (1 - x) * tfTwoBoxE3 a b) := by
  rw [tfSiteReward_def, tfEmptyBoxProb_tfTwoBoxPrior_zero_sig1, tfTwoBoxQ2_def]; ring

/-- Reward formula $R_1((0, 1), x) = c_1 - \frac{(c_1 + d_1)(1 - x) e_2}{x e_3 + (1 - x) e_2}$. -/
theorem tfSiteReward_tfTwoBoxPrior_zero_sig2 (a b : ℝ) (c d : Fin 2 → ℝ) (x : ℝ)
    (hx : x ∈ Set.Icc 0 1) :
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig 2) =
      c 0 - (c 0 + d 0) * (1 - x) * tfTwoBoxE2 a b /
        (x * tfTwoBoxE3 a b + (1 - x) * tfTwoBoxE2 a b) := by
  rw [tfSiteReward_def, tfEmptyBoxProb_tfTwoBoxPrior_zero_sig2, tfTwoBoxQ3_def]; ring

/-- Reward formula $R_2((1, 1), x) = c_2 - (c_2 + d_2) x$ for the second box under `(1, 1)`. -/
theorem tfSiteReward_tfTwoBoxPrior_one_sig0 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (c d : Fin 2 → ℝ) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig 0) = c 1 - (c 1 + d 1) * x := by
  rw [tfSiteReward_one_eq_tfTwoBoxR2 ha hb, tfTwoBoxR2_def, tfTwoBoxAlpha2_sig0]

/-- Reward formula $R_2((0, 0), x) = c_2 - (c_2 + d_2) x$ for the second box under `(0, 0)`. -/
theorem tfSiteReward_tfTwoBoxPrior_one_sig3 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (c d : Fin 2 → ℝ) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig 3) = c 1 - (c 1 + d 1) * x := by
  rw [tfSiteReward_one_eq_tfTwoBoxR2 ha hb, tfTwoBoxR2_def, tfTwoBoxAlpha2_sig3]

/-- Reward formula $R_2((1, 0), x) = c_2 - \frac{(c_2 + d_2) x e_2}{x e_2 + (1 - x) e_3}$. -/
theorem tfSiteReward_tfTwoBoxPrior_one_sig1 (a b : ℝ) (c d : Fin 2 → ℝ) (x : ℝ)
    (hx : x ∈ Set.Icc 0 1) :
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig 1) =
      c 1 - (c 1 + d 1) * x * tfTwoBoxE2 a b /
        (x * tfTwoBoxE2 a b + (1 - x) * tfTwoBoxE3 a b) := by
  rw [tfSiteReward_def, tfEmptyBoxProb_tfTwoBoxPrior_one_sig1, tfTwoBoxQ2_def]; ring

/-- Reward formula $R_2((0, 1), x) = c_2 - \frac{(c_2 + d_2) x e_3}{x e_3 + (1 - x) e_2}$. -/
theorem tfSiteReward_tfTwoBoxPrior_one_sig2 (a b : ℝ) (c d : Fin 2 → ℝ) (x : ℝ)
    (hx : x ∈ Set.Icc 0 1) :
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig 2) =
      c 1 - (c 1 + d 1) * x * tfTwoBoxE3 a b /
        (x * tfTwoBoxE3 a b + (1 - x) * tfTwoBoxE2 a b) := by
  rw [tfSiteReward_def, tfEmptyBoxProb_tfTwoBoxPrior_one_sig2, tfTwoBoxQ3_def]; ring

/-- In the non-informative testing regime $a = b = 1/2$, `tfSiteReward` does not depend on the
observed signal index `j : Fin 4`. -/
theorem tfSiteReward_tfTwoBoxPrior_half_eq (c d : Fin 2 → ℝ) (x : ℝ) (hx : x ∈ Set.Icc 0 1)
    (i : Fin 2) (j₁ j₂ : Fin 4) :
    tfSiteReward (Function.const (Fin 2) (1 / 2)) (Function.const (Fin 2) (1 / 2)) c d
        (tfTwoBoxPrior x hx) i (tfTwoBoxSig j₁) =
      tfSiteReward (Function.const (Fin 2) (1 / 2)) (Function.const (Fin 2) (1 / 2)) c d
        (tfTwoBoxPrior x hx) i (tfTwoBoxSig j₂) := by
  have hhalf : (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hq2 : tfTwoBoxQ2 (1 / 2) (1 / 2) x = 1 / 4 := by
    rw [tfTwoBoxQ2_def, tfTwoBoxE2_def, tfTwoBoxE3_def]; ring
  have hq3 : tfTwoBoxQ3 (1 / 2) (1 / 2) x = 1 / 4 := by
    rw [tfTwoBoxQ3_def, tfTwoBoxE2_def, tfTwoBoxE3_def]; ring
  have h0 : ∀ j : Fin 4, tfSiteReward (Function.const (Fin 2) (1 / 2))
      (Function.const (Fin 2) (1 / 2)) c d (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig j) =
      c 0 - (c 0 + d 0) * (1 - x) := fun j ↦ by
    rw [tfSiteReward_zero_eq_tfTwoBoxR1 hhalf hhalf, tfTwoBoxR1_def]
    rcases fin_four_eq j with rfl | rfl | rfl | rfl
    · rfl
    · simp only [tfTwoBoxAlpha1_sig1, hq2, tfTwoBoxE3_def]; ring
    · simp only [tfTwoBoxAlpha1_sig2, hq3, tfTwoBoxE2_def]; ring
    · rfl
  have h1 : ∀ j : Fin 4, tfSiteReward (Function.const (Fin 2) (1 / 2))
      (Function.const (Fin 2) (1 / 2)) c d (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig j) =
      c 1 - (c 1 + d 1) * x := fun j ↦ by
    rw [tfSiteReward_one_eq_tfTwoBoxR2 hhalf hhalf, tfTwoBoxR2_def]
    rcases fin_four_eq j with rfl | rfl | rfl | rfl
    · rfl
    · simp only [tfTwoBoxAlpha2_sig1, hq2, tfTwoBoxE2_def]; ring
    · simp only [tfTwoBoxAlpha2_sig2, hq3, tfTwoBoxE3_def]; ring
    · rfl
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · rw [h0 j₁, h0 j₂]
  · rw [h1 j₁, h1 j₂]

/-- In the non-informative regime $a = b = 1/2$ with uniform prior $x = 1/2$, the conditional
expected reward at site `i` equals $(1/2)(c_i - d_i)$ for every signal `j : Fin 4`. -/
theorem tfSiteReward_tfTwoBoxPrior_half_prior_half (c d : Fin 2 → ℝ) (i : Fin 2) (j : Fin 4) :
    tfSiteReward (Function.const (Fin 2) (1 / 2)) (Function.const (Fin 2) (1 / 2)) c d
      (tfTwoBoxPrior (1 / 2) (by norm_num)) i (tfTwoBoxSig j) = (1 / 2) * (c i - d i) := by
  have hhalf : (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  rw [tfSiteReward_tfTwoBoxPrior_half_eq c d (1 / 2) (by norm_num) i j 0]
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · rw [tfSiteReward_tfTwoBoxPrior_zero_sig0 hhalf hhalf]; ring
  · rw [tfSiteReward_tfTwoBoxPrior_one_sig0 hhalf hhalf]; ring

/-! ### 2. Derivatives, Monotonicity, and Zero-Reward Roots $x_i(j)$ (Line 331) -/

private lemma hasDerivAt_one_sub_mul_div {u v x : ℝ} (hden : x * u + (1 - x) * v ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) * v / (t * u + (1 - t) * v))
      (-(u * v) / (x * u + (1 - x) * v) ^ 2) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hnum : HasDerivAt (fun t : ℝ ↦ (1 - t) * v) ((0 - 1) * v) x := hsub.mul_const v
  have hq : HasDerivAt (fun t : ℝ ↦ t * u + (1 - t) * v) (1 * u + (0 - 1) * v) x :=
    ((hasDerivAt_id x).mul_const u).add hnum
  exact (hnum.div hq hden).congr_deriv (by ring)

private lemma hasDerivAt_id_mul_div {u v x : ℝ} (hden : x * u + (1 - x) * v ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * u / (t * u + (1 - t) * v))
      (u * v / (x * u + (1 - x) * v) ^ 2) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hnum : HasDerivAt (fun t : ℝ ↦ t * u) (1 * u) x := (hasDerivAt_id x).mul_const u
  have hq : HasDerivAt (fun t : ℝ ↦ t * u + (1 - t) * v) (1 * u + (0 - 1) * v) x :=
    hnum.add (hsub.mul_const v)
  exact (hnum.div hq hden).congr_deriv (by ring)

/-- Explicit derivative of `tfTwoBoxAlpha1 a b j` at any $x \in [0, 1]$ when $1/2 \le a, b < 1$. -/
theorem hasDerivAt_tfTwoBoxAlpha1 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1)
    (j : Fin 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    HasDerivAt (tfTwoBoxAlpha1 a b j)
      (match (motive := Fin 4 → ℝ) j with
        | 0 => -1
        | 1 => -(tfTwoBoxE2 a b * tfTwoBoxE3 a b) / tfTwoBoxQ2 a b x ^ 2
        | 2 => -(tfTwoBoxE2 a b * tfTwoBoxE3 a b) / tfTwoBoxQ3 a b x ^ 2
        | 3 => -1) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · exact hlin
  · exact hasDerivAt_one_sub_mul_div (tfTwoBoxQ2_pos ha hb hx).ne'
  · exact (hasDerivAt_one_sub_mul_div (tfTwoBoxQ3_pos ha hb hx).ne').congr_deriv
      (by rw [tfTwoBoxQ3_def]; ring)
  · exact hlin

/-- `tfTwoBoxAlpha1 a b j` is differentiable at every $x \in [0, 1]$ when $1/2 \le a, b < 1$. -/
theorem differentiableAt_tfTwoBoxAlpha1 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (j : Fin 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    DifferentiableAt ℝ (tfTwoBoxAlpha1 a b j) x :=
  (hasDerivAt_tfTwoBoxAlpha1 ha hb j hx).differentiableAt

/-- For every signal `j : Fin 4` and $x \in [0, 1]$, `deriv (tfTwoBoxAlpha1 a b j) x < 0` when
$1/2 \le a, b < 1$. -/
theorem deriv_tfTwoBoxAlpha1_lt_zero {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (j : Fin 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    deriv (tfTwoBoxAlpha1 a b j) x < 0 := by
  rw [(hasDerivAt_tfTwoBoxAlpha1 ha hb j hx).deriv]
  have he23 := mul_pos (tfTwoBoxE2_pos ha hb) (tfTwoBoxE3_pos ha hb)
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · norm_num
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos he23) (sq_pos_of_pos (tfTwoBoxQ2_pos ha hb hx))
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos he23) (sq_pos_of_pos (tfTwoBoxQ3_pos ha hb hx))
  · norm_num

/-- At $x = 0$, `tfTwoBoxAlpha1 a b j 0 = 1` when $1/2 \le a, b < 1$. -/
theorem tfTwoBoxAlpha1_zero {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1)
    (j : Fin 4) : tfTwoBoxAlpha1 a b j 0 = 1 := by
  rcases fin_four_eq j with rfl | rfl | rfl | rfl <;>
    simp [tfTwoBoxQ2_def, tfTwoBoxQ3_def, (tfTwoBoxE2_pos ha hb).ne', (tfTwoBoxE3_pos ha hb).ne']

/-- At $x = 1$, `tfTwoBoxAlpha1 a b j 1 = 0` for every signal `j : Fin 4`. -/
@[simp, grind =] theorem tfTwoBoxAlpha1_one (a b : ℝ) (j : Fin 4) :
    tfTwoBoxAlpha1 a b j 1 = 0 := by rcases fin_four_eq j with rfl | rfl | rfl | rfl <;> simp

/-- `tfTwoBoxAlpha1 a b j` is strictly decreasing on $[0, 1]$ when $1/2 \le a, b < 1$. -/
theorem strictAntiOn_tfTwoBoxAlpha1 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (j : Fin 4) :
    StrictAntiOn (tfTwoBoxAlpha1 a b j) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have he23 := mul_pos (tfTwoBoxE2_pos ha hb) (tfTwoBoxE3_pos ha hb)
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · simp only [tfTwoBoxAlpha1_sig0]; linarith
  · simp only [tfTwoBoxAlpha1_sig1]
    rw [div_lt_div_iff₀ (tfTwoBoxQ2_pos ha hb hy) (tfTwoBoxQ2_pos ha hb hx),
      tfTwoBoxQ2_def, tfTwoBoxQ2_def]
    have hdiff : (1 - x) * tfTwoBoxE3 a b * (y * tfTwoBoxE2 a b + (1 - y) * tfTwoBoxE3 a b) -
        (1 - y) * tfTwoBoxE3 a b * (x * tfTwoBoxE2 a b + (1 - x) * tfTwoBoxE3 a b) =
        (y - x) * (tfTwoBoxE2 a b * tfTwoBoxE3 a b) := by ring
    linarith [mul_pos (sub_pos.mpr hxy) he23]
  · simp only [tfTwoBoxAlpha1_sig2]
    rw [div_lt_div_iff₀ (tfTwoBoxQ3_pos ha hb hy) (tfTwoBoxQ3_pos ha hb hx),
      tfTwoBoxQ3_def, tfTwoBoxQ3_def]
    have hdiff : (1 - x) * tfTwoBoxE2 a b * (y * tfTwoBoxE3 a b + (1 - y) * tfTwoBoxE2 a b) -
        (1 - y) * tfTwoBoxE2 a b * (x * tfTwoBoxE3 a b + (1 - x) * tfTwoBoxE2 a b) =
        (y - x) * (tfTwoBoxE2 a b * tfTwoBoxE3 a b) := by ring
    linarith [mul_pos (sub_pos.mpr hxy) he23]
  · simp only [tfTwoBoxAlpha1_sig3]; linarith

/-- Conservation identity $\alpha_1(s(j), x) + \alpha_2(s(j), x) = 1$ on $[0, 1]$ for
$1/2 \le a, b < 1$. -/
theorem tfTwoBoxAlpha1_add_tfTwoBoxAlpha2 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (j : Fin 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    tfTwoBoxAlpha1 a b j x + tfTwoBoxAlpha2 a b j x = 1 := by
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · simp
  · simp only [tfTwoBoxAlpha1_sig1, tfTwoBoxAlpha2_sig1, ← add_div]
    rw [show (1 - x) * tfTwoBoxE3 a b + x * tfTwoBoxE2 a b = tfTwoBoxQ2 a b x by
      rw [tfTwoBoxQ2_def]; ring]
    exact div_self (tfTwoBoxQ2_pos ha hb hx).ne'
  · simp only [tfTwoBoxAlpha1_sig2, tfTwoBoxAlpha2_sig2, ← add_div]
    rw [show (1 - x) * tfTwoBoxE2 a b + x * tfTwoBoxE3 a b = tfTwoBoxQ3 a b x by
      rw [tfTwoBoxQ3_def]; ring]
    exact div_self (tfTwoBoxQ3_pos ha hb hx).ne'
  · simp

/-- Explicit derivative of `tfTwoBoxAlpha2 a b j` at any $x \in [0, 1]$ when $1/2 \le a, b < 1$. -/
theorem hasDerivAt_tfTwoBoxAlpha2 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1)
    (j : Fin 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    HasDerivAt (tfTwoBoxAlpha2 a b j)
      (match (motive := Fin 4 → ℝ) j with
        | 0 => 1
        | 1 => tfTwoBoxE2 a b * tfTwoBoxE3 a b / tfTwoBoxQ2 a b x ^ 2
        | 2 => tfTwoBoxE2 a b * tfTwoBoxE3 a b / tfTwoBoxQ3 a b x ^ 2
        | 3 => 1) x := by
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · exact hasDerivAt_id x
  · exact hasDerivAt_id_mul_div (tfTwoBoxQ2_pos ha hb hx).ne'
  · exact (hasDerivAt_id_mul_div (tfTwoBoxQ3_pos ha hb hx).ne').congr_deriv
      (by rw [tfTwoBoxQ3_def]; ring)
  · exact hasDerivAt_id x

/-- `tfTwoBoxAlpha2 a b j` is differentiable at every $x \in [0, 1]$ when $1/2 \le a, b < 1$. -/
theorem differentiableAt_tfTwoBoxAlpha2 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (j : Fin 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    DifferentiableAt ℝ (tfTwoBoxAlpha2 a b j) x :=
  (hasDerivAt_tfTwoBoxAlpha2 ha hb j hx).differentiableAt

/-- For every signal `j : Fin 4` and $x \in [0, 1]$, `deriv (tfTwoBoxAlpha2 a b j) x > 0` when
$1/2 \le a, b < 1$. -/
theorem deriv_tfTwoBoxAlpha2_pos {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (j : Fin 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < deriv (tfTwoBoxAlpha2 a b j) x := by
  rw [(hasDerivAt_tfTwoBoxAlpha2 ha hb j hx).deriv]
  have he23 := mul_pos (tfTwoBoxE2_pos ha hb) (tfTwoBoxE3_pos ha hb)
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · norm_num
  · exact div_pos he23 (sq_pos_of_pos (tfTwoBoxQ2_pos ha hb hx))
  · exact div_pos he23 (sq_pos_of_pos (tfTwoBoxQ3_pos ha hb hx))
  · norm_num

/-- At $x = 0$, `tfTwoBoxAlpha2 a b j 0 = 0` for every signal `j : Fin 4`. -/
@[simp, grind =] theorem tfTwoBoxAlpha2_zero (a b : ℝ) (j : Fin 4) :
    tfTwoBoxAlpha2 a b j 0 = 0 := by rcases fin_four_eq j with rfl | rfl | rfl | rfl <;> simp

/-- At $x = 1$, `tfTwoBoxAlpha2 a b j 1 = 1` when $1/2 \le a, b < 1$. -/
theorem tfTwoBoxAlpha2_one {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1)
    (j : Fin 4) : tfTwoBoxAlpha2 a b j 1 = 1 := by
  have h := tfTwoBoxAlpha1_add_tfTwoBoxAlpha2 ha hb j (Set.right_mem_Icc.mpr zero_le_one)
  rwa [tfTwoBoxAlpha1_one, zero_add] at h

/-- `tfTwoBoxAlpha2 a b j` is strictly increasing on $[0, 1]$ when $1/2 \le a, b < 1$. -/
theorem strictMonoOn_tfTwoBoxAlpha2 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (j : Fin 4) :
    StrictMonoOn (tfTwoBoxAlpha2 a b j) (Set.Icc 0 1) := fun _ hx _ hy hxy ↦ by
  linarith [tfTwoBoxAlpha1_add_tfTwoBoxAlpha2 ha hb j hx,
    tfTwoBoxAlpha1_add_tfTwoBoxAlpha2 ha hb j hy, strictAntiOn_tfTwoBoxAlpha1 ha hb j hx hy hxy]

/-- Endpoint value `tfTwoBoxR1 a b c1 d1 j 0 = -d1` when $1/2 \le a, b < 1$. -/
theorem tfTwoBoxR1_zero {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1)
    (c1 d1 : ℝ) (j : Fin 4) : tfTwoBoxR1 a b c1 d1 j 0 = -d1 := by
  rw [tfTwoBoxR1_def, tfTwoBoxAlpha1_zero ha hb]; ring

/-- Endpoint value `tfTwoBoxR1 a b c1 d1 j 1 = c1` for every signal `j : Fin 4`. -/
@[simp, grind =] theorem tfTwoBoxR1_one (a b c1 d1 : ℝ) (j : Fin 4) :
    tfTwoBoxR1 a b c1 d1 j 1 = c1 := by rw [tfTwoBoxR1_def, tfTwoBoxAlpha1_one]; ring

/-- For $1/2 \le a, b < 1$ and $c_1, d_1 > 0$, `tfTwoBoxR1 a b c1 d1 j` is strictly increasing on
$[0, 1]$, rising from $-d_1 < 0$ at $x = 0$ to $c_1 > 0$ at $x = 1$. -/
theorem strictMonoOn_tfTwoBoxR1 {a b c1 d1 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (j : Fin 4) :
    StrictMonoOn (tfTwoBoxR1 a b c1 d1 j) (Set.Icc 0 1) := fun _ hx _ hy hxy ↦ by
  rw [tfTwoBoxR1_def, tfTwoBoxR1_def]
  nlinarith [strictAntiOn_tfTwoBoxAlpha1 ha hb j hx hy hxy, add_pos hc1 hd1]

/-- Endpoint value `tfTwoBoxR2 a b c2 d2 j 0 = c2` for every signal `j : Fin 4`. -/
@[simp, grind =] theorem tfTwoBoxR2_zero (a b c2 d2 : ℝ) (j : Fin 4) :
    tfTwoBoxR2 a b c2 d2 j 0 = c2 := by rw [tfTwoBoxR2_def, tfTwoBoxAlpha2_zero]; ring

/-- Endpoint value `tfTwoBoxR2 a b c2 d2 j 1 = -d2` when $1/2 \le a, b < 1$. -/
theorem tfTwoBoxR2_one {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1)
    (c2 d2 : ℝ) (j : Fin 4) : tfTwoBoxR2 a b c2 d2 j 1 = -d2 := by
  rw [tfTwoBoxR2_def, tfTwoBoxAlpha2_one ha hb]; ring

/-- For $1/2 \le a, b < 1$ and $c_2, d_2 > 0$, `tfTwoBoxR2 a b c2 d2 j` is strictly decreasing on
$[0, 1]$, falling from $c_2 > 0$ at $x = 0$ to $-d_2 < 0$ at $x = 1$. -/
theorem strictAntiOn_tfTwoBoxR2 {a b c2 d2 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc2 : 0 < c2) (hd2 : 0 < d2) (j : Fin 4) :
    StrictAntiOn (tfTwoBoxR2 a b c2 d2 j) (Set.Icc 0 1) := fun _ hx _ hy hxy ↦ by
  rw [tfTwoBoxR2_def, tfTwoBoxR2_def]
  nlinarith [strictMonoOn_tfTwoBoxAlpha2 ha hb j hx hy hxy, add_pos hc2 hd2]

/-- Zero-reward threshold $x_1(j)$ of `tfTwoBoxR1 a b c1 d1 j` for each signal `j : Fin 4`. -/
noncomputable def tfTwoBoxRoot1 (a b c1 d1 : ℝ) : Fin 4 → ℝ
  | 0 => d1 / (c1 + d1)
  | 1 => d1 * tfTwoBoxE3 a b / (c1 * tfTwoBoxE2 a b + d1 * tfTwoBoxE3 a b)
  | 2 => d1 * tfTwoBoxE2 a b / (c1 * tfTwoBoxE3 a b + d1 * tfTwoBoxE2 a b)
  | 3 => d1 / (c1 + d1)

theorem tfTwoBoxRoot1_def (a b c1 d1 : ℝ) (j : Fin 4) :
    tfTwoBoxRoot1 a b c1 d1 j = match j with
      | 0 => d1 / (c1 + d1)
      | 1 => d1 * tfTwoBoxE3 a b / (c1 * tfTwoBoxE2 a b + d1 * tfTwoBoxE3 a b)
      | 2 => d1 * tfTwoBoxE2 a b / (c1 * tfTwoBoxE3 a b + d1 * tfTwoBoxE2 a b)
      | 3 => d1 / (c1 + d1) := by rfl

@[simp, grind =] theorem tfTwoBoxRoot1_sig0 (a b c1 d1 : ℝ) :
    tfTwoBoxRoot1 a b c1 d1 0 = d1 / (c1 + d1) := by rfl
@[simp, grind =] theorem tfTwoBoxRoot1_sig1 (a b c1 d1 : ℝ) :
    tfTwoBoxRoot1 a b c1 d1 1 =
      d1 * tfTwoBoxE3 a b / (c1 * tfTwoBoxE2 a b + d1 * tfTwoBoxE3 a b) := by rfl
@[simp, grind =] theorem tfTwoBoxRoot1_sig2 (a b c1 d1 : ℝ) :
    tfTwoBoxRoot1 a b c1 d1 2 =
      d1 * tfTwoBoxE2 a b / (c1 * tfTwoBoxE3 a b + d1 * tfTwoBoxE2 a b) := by rfl
@[simp, grind =] theorem tfTwoBoxRoot1_sig3 (a b c1 d1 : ℝ) :
    tfTwoBoxRoot1 a b c1 d1 3 = d1 / (c1 + d1) := by rfl

/-- Zero-reward threshold $x_2(j)$ of `tfTwoBoxR2 a b c2 d2 j` for each signal `j : Fin 4`. -/
noncomputable def tfTwoBoxRoot2 (a b c2 d2 : ℝ) : Fin 4 → ℝ
  | 0 => c2 / (c2 + d2)
  | 1 => c2 * tfTwoBoxE3 a b / (c2 * tfTwoBoxE3 a b + d2 * tfTwoBoxE2 a b)
  | 2 => c2 * tfTwoBoxE2 a b / (c2 * tfTwoBoxE2 a b + d2 * tfTwoBoxE3 a b)
  | 3 => c2 / (c2 + d2)

theorem tfTwoBoxRoot2_def (a b c2 d2 : ℝ) (j : Fin 4) :
    tfTwoBoxRoot2 a b c2 d2 j = match j with
      | 0 => c2 / (c2 + d2)
      | 1 => c2 * tfTwoBoxE3 a b / (c2 * tfTwoBoxE3 a b + d2 * tfTwoBoxE2 a b)
      | 2 => c2 * tfTwoBoxE2 a b / (c2 * tfTwoBoxE2 a b + d2 * tfTwoBoxE3 a b)
      | 3 => c2 / (c2 + d2) := by rfl

@[simp, grind =] theorem tfTwoBoxRoot2_sig0 (a b c2 d2 : ℝ) :
    tfTwoBoxRoot2 a b c2 d2 0 = c2 / (c2 + d2) := by rfl
@[simp, grind =] theorem tfTwoBoxRoot2_sig1 (a b c2 d2 : ℝ) :
    tfTwoBoxRoot2 a b c2 d2 1 =
      c2 * tfTwoBoxE3 a b / (c2 * tfTwoBoxE3 a b + d2 * tfTwoBoxE2 a b) := by rfl
@[simp, grind =] theorem tfTwoBoxRoot2_sig2 (a b c2 d2 : ℝ) :
    tfTwoBoxRoot2 a b c2 d2 2 =
      c2 * tfTwoBoxE2 a b / (c2 * tfTwoBoxE2 a b + d2 * tfTwoBoxE3 a b) := by rfl
@[simp, grind =] theorem tfTwoBoxRoot2_sig3 (a b c2 d2 : ℝ) :
    tfTwoBoxRoot2 a b c2 d2 3 = c2 / (c2 + d2) := by rfl

private lemma div_add_left_mem_Ioo {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u / (v + u) ∈ Set.Ioo 0 1 :=
  ⟨div_pos hu (add_pos hv hu), (div_lt_one (add_pos hv hu)).mpr (by linarith)⟩

private lemma div_add_right_mem_Ioo {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u / (u + v) ∈ Set.Ioo 0 1 :=
  ⟨div_pos hu (add_pos hu hv), (div_lt_one (add_pos hu hv)).mpr (by linarith)⟩

/-- Every root `tfTwoBoxRoot1 a b c1 d1 j` lies strictly inside $(0, 1)$ when $1/2 \le a, b < 1$
and $c_1, d_1 > 0$. -/
theorem tfTwoBoxRoot1_mem_Ioo {a b c1 d1 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (j : Fin 4) :
    tfTwoBoxRoot1 a b c1 d1 j ∈ Set.Ioo 0 1 := by
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · exact div_add_left_mem_Ioo hd1 hc1
  · exact div_add_left_mem_Ioo (mul_pos hd1 (tfTwoBoxE3_pos ha hb))
      (mul_pos hc1 (tfTwoBoxE2_pos ha hb))
  · exact div_add_left_mem_Ioo (mul_pos hd1 (tfTwoBoxE2_pos ha hb))
      (mul_pos hc1 (tfTwoBoxE3_pos ha hb))
  · exact div_add_left_mem_Ioo hd1 hc1

/-- Every root `tfTwoBoxRoot2 a b c2 d2 j` lies strictly inside $(0, 1)$ when $1/2 \le a, b < 1$
and $c_2, d_2 > 0$. -/
theorem tfTwoBoxRoot2_mem_Ioo {a b c2 d2 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc2 : 0 < c2) (hd2 : 0 < d2) (j : Fin 4) :
    tfTwoBoxRoot2 a b c2 d2 j ∈ Set.Ioo 0 1 := by
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · exact div_add_right_mem_Ioo hc2 hd2
  · exact div_add_right_mem_Ioo (mul_pos hc2 (tfTwoBoxE3_pos ha hb))
      (mul_pos hd2 (tfTwoBoxE2_pos ha hb))
  · exact div_add_right_mem_Ioo (mul_pos hc2 (tfTwoBoxE2_pos ha hb))
      (mul_pos hd2 (tfTwoBoxE3_pos ha hb))
  · exact div_add_right_mem_Ioo hc2 hd2

private lemma r1_ratio_eq_div {c1 d1 u v x : ℝ} (hq : x * u + (1 - x) * v ≠ 0) :
    c1 - (c1 + d1) * ((1 - x) * v / (x * u + (1 - x) * v)) =
      (x * (c1 * u + d1 * v) - d1 * v) / (x * u + (1 - x) * v) := by
  field_simp [hq]; ring

private lemma r2_ratio_eq_div {c2 d2 u v x : ℝ} (hq : x * u + (1 - x) * v ≠ 0) :
    c2 - (c2 + d2) * (x * u / (x * u + (1 - x) * v)) =
      (c2 * v - x * (c2 * v + d2 * u)) / (x * u + (1 - x) * v) := by
  field_simp [hq]; ring

/-- `tfTwoBoxRoot1 a b c1 d1 j` is a zero of `tfTwoBoxR1 a b c1 d1 j`. -/
theorem tfTwoBoxR1_tfTwoBoxRoot1 {a b c1 d1 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (j : Fin 4) :
    tfTwoBoxR1 a b c1 d1 j (tfTwoBoxRoot1 a b c1 d1 j) = 0 := by
  have hr := Set.Ioo_subset_Icc_self (tfTwoBoxRoot1_mem_Ioo ha hb hc1 hd1 j)
  have hcd : c1 + d1 ≠ 0 := (add_pos hc1 hd1).ne'
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · simp only [tfTwoBoxR1_def, tfTwoBoxAlpha1_sig0, tfTwoBoxRoot1_sig0]; field_simp [hcd]; ring
  · have hq : tfTwoBoxQ2 a b (tfTwoBoxRoot1 a b c1 d1 1) ≠ 0 := (tfTwoBoxQ2_pos ha hb hr).ne'
    have hden := (add_pos (mul_pos hc1 (tfTwoBoxE2_pos ha hb))
      (mul_pos hd1 (tfTwoBoxE3_pos ha hb))).ne'
    rw [tfTwoBoxR1_def, tfTwoBoxAlpha1_sig1, tfTwoBoxQ2_def,
      r1_ratio_eq_div (by simpa [tfTwoBoxQ2_def] using hq), tfTwoBoxRoot1_sig1,
      div_mul_cancel₀ _ hden, sub_self, zero_div]
  · have hq : tfTwoBoxQ3 a b (tfTwoBoxRoot1 a b c1 d1 2) ≠ 0 := (tfTwoBoxQ3_pos ha hb hr).ne'
    have hden := (add_pos (mul_pos hc1 (tfTwoBoxE3_pos ha hb))
      (mul_pos hd1 (tfTwoBoxE2_pos ha hb))).ne'
    rw [tfTwoBoxR1_def, tfTwoBoxAlpha1_sig2, tfTwoBoxQ3_def,
      r1_ratio_eq_div (by simpa [tfTwoBoxQ3_def] using hq), tfTwoBoxRoot1_sig2,
      div_mul_cancel₀ _ hden, sub_self, zero_div]
  · simp only [tfTwoBoxR1_def, tfTwoBoxAlpha1_sig3, tfTwoBoxRoot1_sig3]; field_simp [hcd]; ring

/-- `tfTwoBoxRoot2 a b c2 d2 j` is a zero of `tfTwoBoxR2 a b c2 d2 j`. -/
theorem tfTwoBoxR2_tfTwoBoxRoot2 {a b c2 d2 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc2 : 0 < c2) (hd2 : 0 < d2) (j : Fin 4) :
    tfTwoBoxR2 a b c2 d2 j (tfTwoBoxRoot2 a b c2 d2 j) = 0 := by
  have hr := Set.Ioo_subset_Icc_self (tfTwoBoxRoot2_mem_Ioo ha hb hc2 hd2 j)
  have hcd : c2 + d2 ≠ 0 := (add_pos hc2 hd2).ne'
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · simp only [tfTwoBoxR2_def, tfTwoBoxAlpha2_sig0, tfTwoBoxRoot2_sig0]; field_simp [hcd]; ring
  · have hq : tfTwoBoxQ2 a b (tfTwoBoxRoot2 a b c2 d2 1) ≠ 0 := (tfTwoBoxQ2_pos ha hb hr).ne'
    have hden := (add_pos (mul_pos hc2 (tfTwoBoxE3_pos ha hb))
      (mul_pos hd2 (tfTwoBoxE2_pos ha hb))).ne'
    rw [tfTwoBoxR2_def, tfTwoBoxAlpha2_sig1, tfTwoBoxQ2_def,
      r2_ratio_eq_div (by simpa [tfTwoBoxQ2_def] using hq), tfTwoBoxRoot2_sig1,
      div_mul_cancel₀ _ hden, sub_self, zero_div]
  · have hq : tfTwoBoxQ3 a b (tfTwoBoxRoot2 a b c2 d2 2) ≠ 0 := (tfTwoBoxQ3_pos ha hb hr).ne'
    have hden := (add_pos (mul_pos hc2 (tfTwoBoxE2_pos ha hb))
      (mul_pos hd2 (tfTwoBoxE3_pos ha hb))).ne'
    rw [tfTwoBoxR2_def, tfTwoBoxAlpha2_sig2, tfTwoBoxQ3_def,
      r2_ratio_eq_div (by simpa [tfTwoBoxQ3_def] using hq), tfTwoBoxRoot2_sig2,
      div_mul_cancel₀ _ hden, sub_self, zero_div]
  · simp only [tfTwoBoxR2_def, tfTwoBoxAlpha2_sig3, tfTwoBoxRoot2_sig3]; field_simp [hcd]; ring

/-- On $[0, 1]$, `tfTwoBoxR1 a b c1 d1 j x = 0` iff `x = tfTwoBoxRoot1 a b c1 d1 j`. -/
theorem tfTwoBoxR1_eq_zero_iff {a b c1 d1 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (j : Fin 4) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    tfTwoBoxR1 a b c1 d1 j x = 0 ↔ x = tfTwoBoxRoot1 a b c1 d1 j := by
  have hr := Set.Ioo_subset_Icc_self (tfTwoBoxRoot1_mem_Ioo ha hb hc1 hd1 j)
  refine ⟨fun h ↦ (strictMonoOn_tfTwoBoxR1 ha hb hc1 hd1 j).injOn hx hr ?_,
    fun h ↦ h ▸ tfTwoBoxR1_tfTwoBoxRoot1 ha hb hc1 hd1 j⟩
  rw [h, tfTwoBoxR1_tfTwoBoxRoot1 ha hb hc1 hd1 j]

/-- On $[0, 1]$, `0 < tfTwoBoxR1 a b c1 d1 j x` iff $x \in (x_1(j), 1]$. -/
theorem tfTwoBoxR1_pos_iff {a b c1 d1 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (j : Fin 4) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    0 < tfTwoBoxR1 a b c1 d1 j x ↔ x ∈ Set.Ioc (tfTwoBoxRoot1 a b c1 d1 j) 1 := by
  have hr := Set.Ioo_subset_Icc_self (tfTwoBoxRoot1_mem_Ioo ha hb hc1 hd1 j)
  nth_rw 1 [← tfTwoBoxR1_tfTwoBoxRoot1 ha hb hc1 hd1 j]
  rw [(strictMonoOn_tfTwoBoxR1 ha hb hc1 hd1 j).lt_iff_lt hr hx]
  exact ⟨fun h ↦ ⟨h, hx.2⟩, fun h ↦ h.1⟩

/-- On $[0, 1]$, `tfTwoBoxR2 a b c2 d2 j x = 0` iff `x = tfTwoBoxRoot2 a b c2 d2 j`. -/
theorem tfTwoBoxR2_eq_zero_iff {a b c2 d2 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc2 : 0 < c2) (hd2 : 0 < d2) (j : Fin 4) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    tfTwoBoxR2 a b c2 d2 j x = 0 ↔ x = tfTwoBoxRoot2 a b c2 d2 j := by
  have hr := Set.Ioo_subset_Icc_self (tfTwoBoxRoot2_mem_Ioo ha hb hc2 hd2 j)
  refine ⟨fun h ↦ (strictAntiOn_tfTwoBoxR2 ha hb hc2 hd2 j).injOn hx hr ?_,
    fun h ↦ h ▸ tfTwoBoxR2_tfTwoBoxRoot2 ha hb hc2 hd2 j⟩
  rw [h, tfTwoBoxR2_tfTwoBoxRoot2 ha hb hc2 hd2 j]

/-- On $[0, 1]$, `0 < tfTwoBoxR2 a b c2 d2 j x` iff $x \in [0, x_2(j))$. -/
theorem tfTwoBoxR2_pos_iff {a b c2 d2 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc2 : 0 < c2) (hd2 : 0 < d2) (j : Fin 4) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    0 < tfTwoBoxR2 a b c2 d2 j x ↔ x ∈ Set.Ico 0 (tfTwoBoxRoot2 a b c2 d2 j) := by
  have hr := Set.Ioo_subset_Icc_self (tfTwoBoxRoot2_mem_Ioo ha hb hc2 hd2 j)
  nth_rw 1 [← tfTwoBoxR2_tfTwoBoxRoot2 ha hb hc2 hd2 j]
  rw [(strictAntiOn_tfTwoBoxR2 ha hb hc2 hd2 j).lt_iff_gt hr hx]
  exact ⟨fun h ↦ ⟨hx.1, h⟩, fun h ↦ h.2⟩

/-! ### 3. Overlapping Intervals ($x_2(j) > x_1(j)$) and Equal-Reward Root $x_*(j)$ (Line 333) -/

private lemma isTopPositiveSubset_fin_two_eq_empty_iff {r : Fin 2 → ℝ} (h0 : r 0 ≤ 0)
    (h1 : r 1 ≤ 0) (m : ℕ) (I : Finset (Fin 2)) :
    IsTopPositiveSubset r m I ↔ I = ∅ := by
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ 0 < r i) = ∅ := by
    ext i; rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [not_lt.mpr h0, not_lt.mpr h1]
  rw [isTopPositiveSubset_iff, hfilt]; simp

private lemma isTopPositiveSubset_fin_two_eq_zero_iff_of_nonpos {r : Fin 2 → ℝ} (h0 : 0 < r 0)
    (h1 : r 1 ≤ 0) {m : ℕ} (hm : 1 ≤ m) (I : Finset (Fin 2)) :
    IsTopPositiveSubset r m I ↔ I = {0} := by
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ 0 < r i) = {0} := by
    ext i; rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [h0, not_lt.mpr h1]
  rw [isTopPositiveSubset_iff, hfilt]; simp [hm]

private lemma isTopPositiveSubset_fin_two_eq_one_iff_of_nonpos {r : Fin 2 → ℝ} (h0 : r 0 ≤ 0)
    (h1 : 0 < r 1) {m : ℕ} (hm : 1 ≤ m) (I : Finset (Fin 2)) :
    IsTopPositiveSubset r m I ↔ I = {1} := by
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ 0 < r i) = {1} := by
    ext i; rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [not_lt.mpr h0, h1]
  rw [isTopPositiveSubset_iff, hfilt]; simp [hm]

private lemma isTopPositiveSubset_fin_two_eq_pair_iff {r : Fin 2 → ℝ} (h0 : 0 < r 0)
    (h1 : 0 < r 1) {m : ℕ} (hm : 2 ≤ m) (I : Finset (Fin 2)) :
    IsTopPositiveSubset r m I ↔ I = {0, 1} := by
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ 0 < r i) = {0, 1} := by
    ext i; rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [h0, h1]
  have hle : ({0, 1} : Finset (Fin 2)).card ≤ m := by simpa using hm
  rw [isTopPositiveSubset_iff, hfilt]; simp only [hle, ↓reduceIte]

private lemma isTopPositiveSubset_fin_two_one_eq_zero_iff {r : Fin 2 → ℝ} (h0 : 0 < r 0)
    (h1 : 0 < r 1) (hgt : r 1 < r 0) (I : Finset (Fin 2)) :
    IsTopPositiveSubset r 1 I ↔ I = {0} := by
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ 0 < r i) = {0, 1} := by
    ext i; rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [h0, h1]
  have hnle : ¬ ({0, 1} : Finset (Fin 2)).card ≤ 1 := by decide
  rw [isTopPositiveSubset_iff, hfilt]; simp only [hnle, ↓reduceIte]
  refine ⟨fun ⟨hcard, _, hdom⟩ ↦ ?_, fun hI ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rcases fin_two_eq_zero_or_one a with rfl | rfl
    · rfl
    · linarith [hdom 1 (by simp) 0 (by decide)]
  · subst hI
    refine ⟨by decide, fun i hi ↦ by simp at hi; simp [hi], fun i hi j hj ↦ ?_⟩
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one j with rfl | rfl
    · exfalso; simp at hj
    · linarith
    · exfalso; simp at hi
    · exfalso; simp at hi

private lemma isTopPositiveSubset_fin_two_one_eq_one_iff {r : Fin 2 → ℝ} (h0 : 0 < r 0)
    (h1 : 0 < r 1) (hlt : r 0 < r 1) (I : Finset (Fin 2)) :
    IsTopPositiveSubset r 1 I ↔ I = {1} := by
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ 0 < r i) = {0, 1} := by
    ext i; rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [h0, h1]
  have hnle : ¬ ({0, 1} : Finset (Fin 2)).card ≤ 1 := by decide
  rw [isTopPositiveSubset_iff, hfilt]; simp only [hnle, ↓reduceIte]
  refine ⟨fun ⟨hcard, _, hdom⟩ ↦ ?_, fun hI ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rcases fin_two_eq_zero_or_one a with rfl | rfl
    · linarith [hdom 0 (by simp) 1 (by decide)]
    · rfl
  · subst hI
    refine ⟨by decide, fun i hi ↦ by simp at hi; simp [hi], fun i hi j hj ↦ ?_⟩
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one j with rfl | rfl
    · exfalso; simp at hi
    · exfalso; simp at hi
    · linarith
    · exfalso; simp at hj

/-- Optimal tagging subsets for $m = 2$ in the overlapping-root regime $x_1(j) < x_2(j)$:
tag `{0}` on $(x_2(j), 1]$, tag `{0, 1}` on $(x_1(j), x_2(j))$, and tag `{1}` on $[0, x_1(j)]$. -/
theorem isTopPositiveSubset_tfTwoBox_two_of_root1_lt_root2 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) {c d : Fin 2 → ℝ} (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    {j : Fin 4} (hroot : tfTwoBoxRoot1 a b (c 0) (d 0) j < tfTwoBoxRoot2 a b (c 1) (d 1) j)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) (I : Finset (Fin 2)) :
    (x ∈ Set.Ioc (tfTwoBoxRoot2 a b (c 1) (d 1) j) 1 →
      (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) 2 I ↔ I = {0})) ∧
    (x ∈ Set.Ioo (tfTwoBoxRoot1 a b (c 0) (d 0) j) (tfTwoBoxRoot2 a b (c 1) (d 1) j) →
      (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) 2 I ↔
          I = {0, 1})) ∧
    (x ∈ Set.Icc 0 (tfTwoBoxRoot1 a b (c 0) (d 0) j) →
      (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) 2 I ↔ I = {1})) := by
  have hr0_eq := tfSiteReward_zero_eq_tfTwoBoxR1 ha hb c d j x hx
  have hr1_eq := tfSiteReward_one_eq_tfTwoBoxR2 ha hb c d j x hx
  have hr0_pos := tfTwoBoxR1_pos_iff ha hb (hc 0) (hd 0) j hx
  have hr1_pos := tfTwoBoxR2_pos_iff ha hb (hc 1) (hd 1) j hx
  refine ⟨fun hxIoc ↦ isTopPositiveSubset_fin_two_eq_zero_iff_of_nonpos
    (hr0_eq ▸ hr0_pos.mpr ⟨hroot.trans hxIoc.1, hxIoc.2⟩)
    (not_lt.mp (hr1_eq ▸ fun hp ↦ (hr1_pos.mp hp).2.not_ge hxIoc.1.le)) (by decide) I,
    fun hxIoo ↦ isTopPositiveSubset_fin_two_eq_pair_iff
      (hr0_eq ▸ hr0_pos.mpr ⟨hxIoo.1, hx.2⟩) (hr1_eq ▸ hr1_pos.mpr ⟨hx.1, hxIoo.2⟩) (by decide) I,
    fun hxIcc ↦ isTopPositiveSubset_fin_two_eq_one_iff_of_nonpos
      (not_lt.mp (hr0_eq ▸ fun hp ↦ (hr0_pos.mp hp).1.not_ge hxIcc.2))
      (hr1_eq ▸ hr1_pos.mpr ⟨hxIcc.1, hxIcc.2.trans_lt hroot⟩) (by decide) I⟩

/-- Equal-reward threshold $x_*(j)$ satisfying $R_1(s(j), x_*(j)) = R_2(s(j), x_*(j))$. -/
noncomputable def tfTwoBoxEqualRoot (a b c1 d1 c2 d2 : ℝ) : Fin 4 → ℝ
  | 0 => (c2 + d1) / (c1 + d1 + c2 + d2)
  | 1 => (c2 + d1) * tfTwoBoxE3 a b / ((c1 + d2) * tfTwoBoxE2 a b + (c2 + d1) * tfTwoBoxE3 a b)
  | 2 => (c2 + d1) * tfTwoBoxE2 a b / ((c1 + d2) * tfTwoBoxE3 a b + (c2 + d1) * tfTwoBoxE2 a b)
  | 3 => (c2 + d1) / (c1 + d1 + c2 + d2)

theorem tfTwoBoxEqualRoot_def (a b c1 d1 c2 d2 : ℝ) (j : Fin 4) :
    tfTwoBoxEqualRoot a b c1 d1 c2 d2 j = match j with
      | 0 => (c2 + d1) / (c1 + d1 + c2 + d2)
      | 1 =>
          (c2 + d1) * tfTwoBoxE3 a b / ((c1 + d2) * tfTwoBoxE2 a b + (c2 + d1) * tfTwoBoxE3 a b)
      | 2 =>
          (c2 + d1) * tfTwoBoxE2 a b / ((c1 + d2) * tfTwoBoxE3 a b + (c2 + d1) * tfTwoBoxE2 a b)
      | 3 => (c2 + d1) / (c1 + d1 + c2 + d2) := by rfl

@[simp, grind =] theorem tfTwoBoxEqualRoot_sig0 (a b c1 d1 c2 d2 : ℝ) :
    tfTwoBoxEqualRoot a b c1 d1 c2 d2 0 = (c2 + d1) / (c1 + d1 + c2 + d2) := by rfl
@[simp, grind =] theorem tfTwoBoxEqualRoot_sig1 (a b c1 d1 c2 d2 : ℝ) :
    tfTwoBoxEqualRoot a b c1 d1 c2 d2 1 =
      (c2 + d1) * tfTwoBoxE3 a b /
        ((c1 + d2) * tfTwoBoxE2 a b + (c2 + d1) * tfTwoBoxE3 a b) := by rfl
@[simp, grind =] theorem tfTwoBoxEqualRoot_sig2 (a b c1 d1 c2 d2 : ℝ) :
    tfTwoBoxEqualRoot a b c1 d1 c2 d2 2 =
      (c2 + d1) * tfTwoBoxE2 a b /
        ((c1 + d2) * tfTwoBoxE3 a b + (c2 + d1) * tfTwoBoxE2 a b) := by rfl
@[simp, grind =] theorem tfTwoBoxEqualRoot_sig3 (a b c1 d1 c2 d2 : ℝ) :
    tfTwoBoxEqualRoot a b c1 d1 c2 d2 3 = (c2 + d1) / (c1 + d1 + c2 + d2) := by rfl

/-- `tfTwoBoxEqualRoot a b c1 d1 c2 d2 j` lies strictly inside $(0, 1)$ when $1/2 \le a, b < 1$ and
$c_1, d_1, c_2, d_2 > 0$. -/
theorem tfTwoBoxEqualRoot_mem_Ioo {a b c1 d1 c2 d2 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (hc2 : 0 < c2) (hd2 : 0 < d2)
    (j : Fin 4) : tfTwoBoxEqualRoot a b c1 d1 c2 d2 j ∈ Set.Ioo 0 1 := by
  have h12 : 0 < c1 + d2 := add_pos hc1 hd2
  have h21 : 0 < c2 + d1 := add_pos hc2 hd1
  have h03 : (c2 + d1) / (c1 + d1 + c2 + d2) ∈ Set.Ioo 0 1 := by
    rw [show c1 + d1 + c2 + d2 = (c1 + d2) + (c2 + d1) by ring]
    exact div_add_left_mem_Ioo h21 h12
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · exact h03
  · exact div_add_left_mem_Ioo (mul_pos h21 (tfTwoBoxE3_pos ha hb))
      (mul_pos h12 (tfTwoBoxE2_pos ha hb))
  · exact div_add_left_mem_Ioo (mul_pos h21 (tfTwoBoxE2_pos ha hb))
      (mul_pos h12 (tfTwoBoxE3_pos ha hb))
  · exact h03

/-- At `tfTwoBoxEqualRoot a b c1 d1 c2 d2 j`, the two site reward functions coincide. -/
theorem tfTwoBoxR1_tfTwoBoxEqualRoot_eq_tfTwoBoxR2 {a b c1 d1 c2 d2 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (hc2 : 0 < c2) (hd2 : 0 < d2)
    (j : Fin 4) :
    tfTwoBoxR1 a b c1 d1 j (tfTwoBoxEqualRoot a b c1 d1 c2 d2 j) =
      tfTwoBoxR2 a b c2 d2 j (tfTwoBoxEqualRoot a b c1 d1 c2 d2 j) := by
  have hxIcc := Set.Ioo_subset_Icc_self (tfTwoBoxEqualRoot_mem_Ioo ha hb hc1 hd1 hc2 hd2 j)
  have hsum : c1 + d1 + c2 + d2 ≠ 0 := (by linarith : 0 < c1 + d1 + c2 + d2).ne'
  rcases fin_four_eq j with rfl | rfl | rfl | rfl
  · simp only [tfTwoBoxR1_def, tfTwoBoxR2_def, tfTwoBoxAlpha1_sig0, tfTwoBoxAlpha2_sig0,
      tfTwoBoxEqualRoot_sig0]; field_simp [hsum]; ring
  · have hq := (tfTwoBoxQ2_pos ha hb hxIcc).ne'
    have hden := (add_pos (mul_pos (add_pos hc1 hd2) (tfTwoBoxE2_pos ha hb))
      (mul_pos (add_pos hc2 hd1) (tfTwoBoxE3_pos ha hb))).ne'
    rw [tfTwoBoxR1_def, tfTwoBoxR2_def, tfTwoBoxAlpha1_sig1, tfTwoBoxAlpha2_sig1, tfTwoBoxQ2_def,
      r1_ratio_eq_div (by simpa [tfTwoBoxQ2_def] using hq),
      r2_ratio_eq_div (by simpa [tfTwoBoxQ2_def] using hq)]
    congr 1; rw [tfTwoBoxEqualRoot_sig1]; field_simp [hden]; ring
  · have hq := (tfTwoBoxQ3_pos ha hb hxIcc).ne'
    have hden := (add_pos (mul_pos (add_pos hc1 hd2) (tfTwoBoxE3_pos ha hb))
      (mul_pos (add_pos hc2 hd1) (tfTwoBoxE2_pos ha hb))).ne'
    rw [tfTwoBoxR1_def, tfTwoBoxR2_def, tfTwoBoxAlpha1_sig2, tfTwoBoxAlpha2_sig2, tfTwoBoxQ3_def,
      r1_ratio_eq_div (by simpa [tfTwoBoxQ3_def] using hq),
      r2_ratio_eq_div (by simpa [tfTwoBoxQ3_def] using hq)]
    congr 1; rw [tfTwoBoxEqualRoot_sig2]; field_simp [hden]; ring
  · simp only [tfTwoBoxR1_def, tfTwoBoxR2_def, tfTwoBoxAlpha1_sig3, tfTwoBoxAlpha2_sig3,
      tfTwoBoxEqualRoot_sig3]; field_simp [hsum]; ring

private lemma strictMonoOn_tfTwoBoxR1_sub_tfTwoBoxR2 {a b c1 d1 c2 d2 : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1)
    (hc2 : 0 < c2) (hd2 : 0 < d2) (j : Fin 4) :
    StrictMonoOn (fun x ↦ tfTwoBoxR1 a b c1 d1 j x - tfTwoBoxR2 a b c2 d2 j x) (Set.Icc 0 1) :=
  fun _ hx _ hy hxy ↦ by
    linarith [strictMonoOn_tfTwoBoxR1 ha hb hc1 hd1 j hx hy hxy,
      strictAntiOn_tfTwoBoxR2 ha hb hc2 hd2 j hx hy hxy]

/-- On $[0, 1]$, `tfTwoBoxR1` equals `tfTwoBoxR2` iff `x = tfTwoBoxEqualRoot a b c1 d1 c2 d2 j`. -/
theorem tfTwoBoxR1_eq_tfTwoBoxR2_iff {a b c1 d1 c2 d2 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (hc2 : 0 < c2) (hd2 : 0 < d2)
    (j : Fin 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    tfTwoBoxR1 a b c1 d1 j x = tfTwoBoxR2 a b c2 d2 j x ↔
      x = tfTwoBoxEqualRoot a b c1 d1 c2 d2 j := by
  have hstar := Set.Ioo_subset_Icc_self (tfTwoBoxEqualRoot_mem_Ioo ha hb hc1 hd1 hc2 hd2 j)
  have heq := tfTwoBoxR1_tfTwoBoxEqualRoot_eq_tfTwoBoxR2 ha hb hc1 hd1 hc2 hd2 j
  exact ⟨fun h ↦ (strictMonoOn_tfTwoBoxR1_sub_tfTwoBoxR2 ha hb hc1 hd1 hc2 hd2 j).injOn
    hx hstar (by simp [h, heq]), fun h ↦ h ▸ heq⟩

/-- There exists a unique $x_* \in [0, 1]$ such that `tfTwoBoxR1 ... x_* = tfTwoBoxR2 ... x_*`. -/
theorem existsUnique_tfTwoBoxR1_eq_tfTwoBoxR2 {a b c1 d1 c2 d2 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (hc2 : 0 < c2) (hd2 : 0 < d2)
    (j : Fin 4) :
    ∃! xStar, xStar ∈ Set.Icc 0 1 ∧
      tfTwoBoxR1 a b c1 d1 j xStar = tfTwoBoxR2 a b c2 d2 j xStar :=
  ⟨tfTwoBoxEqualRoot a b c1 d1 c2 d2 j,
    ⟨Set.Ioo_subset_Icc_self (tfTwoBoxEqualRoot_mem_Ioo ha hb hc1 hd1 hc2 hd2 j),
      tfTwoBoxR1_tfTwoBoxEqualRoot_eq_tfTwoBoxR2 ha hb hc1 hd1 hc2 hd2 j⟩,
    fun _ ⟨hy, heq⟩ ↦ (tfTwoBoxR1_eq_tfTwoBoxR2_iff ha hb hc1 hd1 hc2 hd2 j hy).mp heq⟩

/-- On $[0, 1]$, `tfTwoBoxR2 ... x < tfTwoBoxR1 ... x` iff $x \in (x_*(j), 1]$. -/
theorem tfTwoBoxR2_lt_tfTwoBoxR1_iff {a b c1 d1 c2 d2 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (hc2 : 0 < c2) (hd2 : 0 < d2)
    (j : Fin 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    tfTwoBoxR2 a b c2 d2 j x < tfTwoBoxR1 a b c1 d1 j x ↔
      x ∈ Set.Ioc (tfTwoBoxEqualRoot a b c1 d1 c2 d2 j) 1 := by
  have hstar := Set.Ioo_subset_Icc_self (tfTwoBoxEqualRoot_mem_Ioo ha hb hc1 hd1 hc2 hd2 j)
  have h0 : tfTwoBoxR1 a b c1 d1 j (tfTwoBoxEqualRoot a b c1 d1 c2 d2 j) -
      tfTwoBoxR2 a b c2 d2 j (tfTwoBoxEqualRoot a b c1 d1 c2 d2 j) = 0 :=
    sub_eq_zero.mpr (tfTwoBoxR1_tfTwoBoxEqualRoot_eq_tfTwoBoxR2 ha hb hc1 hd1 hc2 hd2 j)
  rw [← sub_pos]
  nth_rw 1 [← h0]
  rw [(strictMonoOn_tfTwoBoxR1_sub_tfTwoBoxR2 ha hb hc1 hd1 hc2 hd2 j).lt_iff_lt hstar hx]
  exact ⟨fun h ↦ ⟨h, hx.2⟩, fun h ↦ h.1⟩

/-- On $[0, 1]$, `tfTwoBoxR1 ... x < tfTwoBoxR2 ... x` iff $x \in [0, x_*(j))$. -/
theorem tfTwoBoxR1_lt_tfTwoBoxR2_iff {a b c1 d1 c2 d2 : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1) (hc2 : 0 < c2) (hd2 : 0 < d2)
    (j : Fin 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    tfTwoBoxR1 a b c1 d1 j x < tfTwoBoxR2 a b c2 d2 j x ↔
      x ∈ Set.Ico 0 (tfTwoBoxEqualRoot a b c1 d1 c2 d2 j) := by
  have hstar := Set.Ioo_subset_Icc_self (tfTwoBoxEqualRoot_mem_Ioo ha hb hc1 hd1 hc2 hd2 j)
  have h0 : tfTwoBoxR1 a b c1 d1 j (tfTwoBoxEqualRoot a b c1 d1 c2 d2 j) -
      tfTwoBoxR2 a b c2 d2 j (tfTwoBoxEqualRoot a b c1 d1 c2 d2 j) = 0 :=
    sub_eq_zero.mpr (tfTwoBoxR1_tfTwoBoxEqualRoot_eq_tfTwoBoxR2 ha hb hc1 hd1 hc2 hd2 j)
  rw [← sub_neg]
  nth_rw 1 [← h0]
  rw [(strictMonoOn_tfTwoBoxR1_sub_tfTwoBoxR2 ha hb hc1 hd1 hc2 hd2 j).lt_iff_lt hx hstar]
  exact ⟨fun h ↦ ⟨hx.1, h⟩, fun h ↦ h.2⟩

/-- When $x_1(j) < x_2(j)$, the equal-reward root $x_*(j)$ lies strictly between $x_1(j)$ and
$x_2(j)$. -/
theorem tfTwoBoxRoot1_lt_tfTwoBoxEqualRoot_and_lt_tfTwoBoxRoot2 {a b c1 d1 c2 d2 : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1)
    (hc2 : 0 < c2) (hd2 : 0 < d2) {j : Fin 4}
    (hroot : tfTwoBoxRoot1 a b c1 d1 j < tfTwoBoxRoot2 a b c2 d2 j) :
    tfTwoBoxRoot1 a b c1 d1 j < tfTwoBoxEqualRoot a b c1 d1 c2 d2 j ∧
      tfTwoBoxEqualRoot a b c1 d1 c2 d2 j < tfTwoBoxRoot2 a b c2 d2 j := by
  set xStar := tfTwoBoxEqualRoot a b c1 d1 c2 d2 j
  have hxIcc := Set.Ioo_subset_Icc_self (tfTwoBoxEqualRoot_mem_Ioo ha hb hc1 hd1 hc2 hd2 j)
  have heq := tfTwoBoxR1_tfTwoBoxEqualRoot_eq_tfTwoBoxR2 ha hb hc1 hd1 hc2 hd2 j
  refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
  · have hr1 := not_lt.mp fun hp ↦ ((tfTwoBoxR1_pos_iff ha hb hc1 hd1 j hxIcc).mp hp).1.not_ge hle
    have hr2 := (tfTwoBoxR2_pos_iff ha hb hc2 hd2 j hxIcc).mpr ⟨hxIcc.1, hle.trans_lt hroot⟩
    linarith
  · have hr1 := (tfTwoBoxR1_pos_iff ha hb hc1 hd1 j hxIcc).mpr ⟨hroot.trans_le hge, hxIcc.2⟩
    have hr2 := not_lt.mp fun hp ↦ ((tfTwoBoxR2_pos_iff ha hb hc2 hd2 j hxIcc).mp hp).2.not_ge hge
    linarith

/-- When $x_1(j) < x_2(j)$, we have $x_1(j) \le x_*(j) \le x_2(j)$. -/
theorem tfTwoBoxRoot1_le_tfTwoBoxEqualRoot_and_le_tfTwoBoxRoot2 {a b c1 d1 c2 d2 : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (hc1 : 0 < c1) (hd1 : 0 < d1)
    (hc2 : 0 < c2) (hd2 : 0 < d2) {j : Fin 4}
    (hroot : tfTwoBoxRoot1 a b c1 d1 j < tfTwoBoxRoot2 a b c2 d2 j) :
    tfTwoBoxRoot1 a b c1 d1 j ≤ tfTwoBoxEqualRoot a b c1 d1 c2 d2 j ∧
      tfTwoBoxEqualRoot a b c1 d1 c2 d2 j ≤ tfTwoBoxRoot2 a b c2 d2 j :=
  let ⟨h1, h2⟩ :=
    tfTwoBoxRoot1_lt_tfTwoBoxEqualRoot_and_lt_tfTwoBoxRoot2 ha hb hc1 hd1 hc2 hd2 hroot
  ⟨h1.le, h2.le⟩

/-- Optimal tagging subsets for $m = 1$ in the overlapping-root regime $x_1(j) < x_2(j)$:
tag `{0}` on $(x_*(j), 1]$ and tag `{1}` on $[0, x_*(j))$. -/
theorem isTopPositiveSubset_tfTwoBox_one_of_root1_lt_root2 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) {c d : Fin 2 → ℝ} (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    {j : Fin 4} (hroot : tfTwoBoxRoot1 a b (c 0) (d 0) j < tfTwoBoxRoot2 a b (c 1) (d 1) j)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) (I : Finset (Fin 2)) :
    (x ∈ Set.Ioc (tfTwoBoxEqualRoot a b (c 0) (d 0) (c 1) (d 1) j) 1 →
      (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) 1 I ↔ I = {0})) ∧
    (x ∈ Set.Ico 0 (tfTwoBoxEqualRoot a b (c 0) (d 0) (c 1) (d 1) j) →
      (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) 1 I ↔ I = {1})) := by
  have ⟨hr1_lt, hr2_gt⟩ :=
    tfTwoBoxRoot1_lt_tfTwoBoxEqualRoot_and_lt_tfTwoBoxRoot2 ha hb (hc 0) (hd 0) (hc 1) (hd 1) hroot
  have hr0_eq := tfSiteReward_zero_eq_tfTwoBoxR1 ha hb c d j x hx
  have hr1_eq := tfSiteReward_one_eq_tfTwoBoxR2 ha hb c d j x hx
  refine ⟨fun hxIoc ↦ ?_, fun hxIco ↦ ?_⟩
  · have h0 :=
      hr0_eq ▸ (tfTwoBoxR1_pos_iff ha hb (hc 0) (hd 0) j hx).mpr ⟨hr1_lt.trans hxIoc.1, hxIoc.2⟩
    have hgt : tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
        (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig j) <
        tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
          (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig j) := by
      rw [hr0_eq, hr1_eq]
      exact (tfTwoBoxR2_lt_tfTwoBoxR1_iff ha hb (hc 0) (hd 0) (hc 1) (hd 1) j hx).mpr hxIoc
    by_cases h1 : 0 < tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
        (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig j)
    · exact isTopPositiveSubset_fin_two_one_eq_zero_iff h0 h1 hgt I
    · exact isTopPositiveSubset_fin_two_eq_zero_iff_of_nonpos h0 (not_lt.mp h1) le_rfl I
  · have h1 :=
      hr1_eq ▸ (tfTwoBoxR2_pos_iff ha hb (hc 1) (hd 1) j hx).mpr ⟨hxIco.1, hxIco.2.trans hr2_gt⟩
    have hlt : tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
        (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig j) <
        tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
          (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig j) := by
      rw [hr0_eq, hr1_eq]
      exact (tfTwoBoxR1_lt_tfTwoBoxR2_iff ha hb (hc 0) (hd 0) (hc 1) (hd 1) j hx).mpr hxIco
    by_cases h0 : 0 < tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
        (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig j)
    · exact isTopPositiveSubset_fin_two_one_eq_one_iff h0 h1 hlt I
    · exact isTopPositiveSubset_fin_two_eq_one_iff_of_nonpos (not_lt.mp h0) h1 le_rfl I

/-- When $x_1(j) < x_2(j)$, the optimal decision on the outer intervals $(x_2(j), 1]$ and
$[0, x_1(j)]$ is identical for every tag budget $m \ge 1$. -/
theorem isTopPositiveSubset_tfTwoBox_eq_of_mem_outer_intervals {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) {c d : Fin 2 → ℝ} (hc : ∀ i, 0 < c i)
    (hd : ∀ i, 0 < d i) {j : Fin 4}
    (hroot : tfTwoBoxRoot1 a b (c 0) (d 0) j < tfTwoBoxRoot2 a b (c 1) (d 1) j)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) {m : ℕ} (hm : 1 ≤ m) (I : Finset (Fin 2)) :
    (x ∈ Set.Ioc (tfTwoBoxRoot2 a b (c 1) (d 1) j) 1 →
      (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) m I ↔ I = {0})) ∧
    (x ∈ Set.Icc 0 (tfTwoBoxRoot1 a b (c 0) (d 0) j) →
      (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) m I ↔ I = {1})) := by
  have hr0_eq := tfSiteReward_zero_eq_tfTwoBoxR1 ha hb c d j x hx
  have hr1_eq := tfSiteReward_one_eq_tfTwoBoxR2 ha hb c d j x hx
  have hr0_pos := tfTwoBoxR1_pos_iff ha hb (hc 0) (hd 0) j hx
  have hr1_pos := tfTwoBoxR2_pos_iff ha hb (hc 1) (hd 1) j hx
  exact ⟨fun hxIoc ↦ isTopPositiveSubset_fin_two_eq_zero_iff_of_nonpos
    (hr0_eq ▸ hr0_pos.mpr ⟨hroot.trans hxIoc.1, hxIoc.2⟩)
    (not_lt.mp (hr1_eq ▸ fun hp ↦ (hr1_pos.mp hp).2.not_ge hxIoc.1.le)) hm I,
    fun hxIcc ↦ isTopPositiveSubset_fin_two_eq_one_iff_of_nonpos
      (not_lt.mp (hr0_eq ▸ fun hp ↦ (hr0_pos.mp hp).1.not_ge hxIcc.2))
      (hr1_eq ▸ hr1_pos.mpr ⟨hxIcc.1, hxIcc.2.trans_lt hroot⟩) hm I⟩

/-! ### 4. Non-Overlapping Intervals ($x_2(j) < x_1(j)$) and Concrete Parameter Regimes -/

/-- Concrete counterexample at $a = 2/3$, $b = 3/4$, $c = (2, 3)$, $d = (2, 5)$, signal `(1, 1)`,
and prior mass $x = 7/16$: all standing positivity and testing bounds hold with
$x_2(1) = 3/8 < 1/2 = x_1(1)$, the unswapped middle set $\{y \mid x_2(1) > y > x_1(1)\}$ is empty,
and $x = 7/16$ satisfies both $1 \ge x > x_2(1)$ and $0 \le x \le x_1(1)$, yet both conditional
site rewards equal $-1/4 < 0$ and $-1/2 < 0$ so `IsTopPositiveSubset` selects only `∅` for every
$m \in \{1, 2\}$. -/
theorem tfTwoBox_nonoverlap_line335_counterexample :
    let a : ℝ := 2 / 3
    let b : ℝ := 3 / 4
    let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
    let x : ℝ := 7 / 16
    let hx : x ∈ Set.Icc 0 1 := by norm_num
    (1 / 2 ≤ a ∧ a < 1) ∧
    (1 / 2 ≤ b ∧ b < 1) ∧
    (∀ i : Fin 2, 0 < c i ∧ 0 < d i) ∧
    tfTwoBoxRoot2 a b (c 1) (d 1) 0 = 3 / 8 ∧
    tfTwoBoxRoot1 a b (c 0) (d 0) 0 = 1 / 2 ∧
    tfTwoBoxRoot2 a b (c 1) (d 1) 0 < tfTwoBoxRoot1 a b (c 0) (d 0) 0 ∧
    {y : ℝ | tfTwoBoxRoot2 a b (c 1) (d 1) 0 > y ∧ y > tfTwoBoxRoot1 a b (c 0) (d 0) 0} = ∅ ∧
    (1 ≥ x ∧ x > tfTwoBoxRoot2 a b (c 1) (d 1) 0) ∧
    (0 ≤ x ∧ x ≤ tfTwoBoxRoot1 a b (c 0) (d 0) 0) ∧
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 0 (tfTwoBoxSig 0) = -1 / 4 ∧
    tfSiteReward (Function.const (Fin 2) a) (Function.const (Fin 2) b) c d
      (tfTwoBoxPrior x hx) 1 (tfTwoBoxSig 0) = -1 / 2 ∧
    ∀ m ∈ ({1, 2} : Set ℕ), ∀ I : Finset (Fin 2),
      IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig 0)) m I ↔ I = ∅ := by
  dsimp only
  have ha : (1 / 2 : ℝ) ≤ 2 / 3 ∧ (2 / 3 : ℝ) < 1 := by norm_num
  have hb : (1 / 2 : ℝ) ≤ 3 / 4 ∧ (3 / 4 : ℝ) < 1 := by norm_num
  have hx : (7 / 16 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
  have hr0 : tfSiteReward (Function.const (Fin 2) (2 / 3)) (Function.const (Fin 2) (3 / 4)) c d
      (tfTwoBoxPrior (7 / 16) hx) 0 (tfTwoBoxSig 0) = -1 / 4 := by
    rw [tfSiteReward_tfTwoBoxPrior_zero_sig0 ha hb]; norm_num [c, d]
  have hr1 : tfSiteReward (Function.const (Fin 2) (2 / 3)) (Function.const (Fin 2) (3 / 4)) c d
      (tfTwoBoxPrior (7 / 16) hx) 1 (tfTwoBoxSig 0) = -1 / 2 := by
    rw [tfSiteReward_tfTwoBoxPrior_one_sig0 ha hb]; norm_num [c, d]
  refine ⟨ha, hb, fun i ↦ by rcases fin_two_eq_zero_or_one i with rfl | rfl <;> norm_num [c, d],
    by norm_num [tfTwoBoxRoot2_sig0, c, d], by norm_num [tfTwoBoxRoot1_sig0, c, d],
    by norm_num [tfTwoBoxRoot1_sig0, tfTwoBoxRoot2_sig0, c, d],
    Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      norm_num [tfTwoBoxRoot1_sig0, tfTwoBoxRoot2_sig0, c, d] at hy; linarith,
    by norm_num [tfTwoBoxRoot2_sig0, c, d], by norm_num [tfTwoBoxRoot1_sig0, c, d],
    hr0, hr1, fun m _ I ↦ isTopPositiveSubset_fin_two_eq_empty_iff (by linarith) (by linarith) m I⟩

/-- Sharp optimal tagging characterization in the non-overlapping regime $x_2(j) < x_1(j)$ for any
tag budget $m \ge 1$: tag `{0}` on $(x_1(j), 1]$, tag `∅` on $[x_2(j), x_1(j)]$, and tag `{1}` on
$[0, x_2(j))$. -/
theorem isTopPositiveSubset_tfTwoBox_of_root2_lt_root1 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) {c d : Fin 2 → ℝ} (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    {j : Fin 4} (hroot : tfTwoBoxRoot2 a b (c 1) (d 1) j < tfTwoBoxRoot1 a b (c 0) (d 0) j)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) {m : ℕ} (hm : 1 ≤ m) (I : Finset (Fin 2)) :
    (x ∈ Set.Ioc (tfTwoBoxRoot1 a b (c 0) (d 0) j) 1 →
      (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) m I ↔ I = {0})) ∧
    (x ∈ Set.Icc (tfTwoBoxRoot2 a b (c 1) (d 1) j) (tfTwoBoxRoot1 a b (c 0) (d 0) j) →
      (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) m I ↔ I = ∅)) ∧
    (x ∈ Set.Ico 0 (tfTwoBoxRoot2 a b (c 1) (d 1) j) →
      (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) m I ↔ I = {1})) := by
  have hr0_eq := tfSiteReward_zero_eq_tfTwoBoxR1 ha hb c d j x hx
  have hr1_eq := tfSiteReward_one_eq_tfTwoBoxR2 ha hb c d j x hx
  have hr0_pos := tfTwoBoxR1_pos_iff ha hb (hc 0) (hd 0) j hx
  have hr1_pos := tfTwoBoxR2_pos_iff ha hb (hc 1) (hd 1) j hx
  exact ⟨fun hxIoc ↦ isTopPositiveSubset_fin_two_eq_zero_iff_of_nonpos
    (hr0_eq ▸ hr0_pos.mpr hxIoc)
    (not_lt.mp (hr1_eq ▸ fun hp ↦ (hr1_pos.mp hp).2.not_ge (hroot.le.trans hxIoc.1.le))) hm I,
    fun hxIcc ↦ isTopPositiveSubset_fin_two_eq_empty_iff
      (not_lt.mp (hr0_eq ▸ fun hp ↦ (hr0_pos.mp hp).1.not_ge hxIcc.2))
      (not_lt.mp (hr1_eq ▸ fun hp ↦ (hr1_pos.mp hp).2.not_ge hxIcc.1)) m I,
    fun hxIco ↦ isTopPositiveSubset_fin_two_eq_one_iff_of_nonpos
      (not_lt.mp (hr0_eq ▸ fun hp ↦ (hr0_pos.mp hp).1.not_ge (hxIco.2.le.trans hroot.le)))
      (hr1_eq ▸ hr1_pos.mpr hxIco) hm I⟩

/-- In the non-overlapping regime $x_2(j) < x_1(j)$, optimal selection is independent of the tag
budget $m \ge 1$, and never tags more than one box at a time. -/
theorem card_le_one_and_iff_of_root2_lt_root1 {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) {c d : Fin 2 → ℝ} (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    {j : Fin 4} (hroot : tfTwoBoxRoot2 a b (c 1) (d 1) j < tfTwoBoxRoot1 a b (c 0) (d 0) j)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (I : Finset (Fin 2)) :
    (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) m₁ I ↔
      IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) m₂ I) ∧
    (IsTopPositiveSubset (fun i ↦ tfSiteReward (Function.const (Fin 2) a)
        (Function.const (Fin 2) b) c d (tfTwoBoxPrior x hx) i (tfTwoBoxSig j)) m₁ I →
      I.card ≤ 1) := by
  have hp1 := isTopPositiveSubset_tfTwoBox_of_root2_lt_root1 ha hb hc hd hroot hx hm₁ I
  have hp2 := isTopPositiveSubset_tfTwoBox_of_root2_lt_root1 ha hb hc hd hroot hx hm₂ I
  by_cases hgt : tfTwoBoxRoot1 a b (c 0) (d 0) j < x
  · rw [hp1.1 ⟨hgt, hx.2⟩, hp2.1 ⟨hgt, hx.2⟩]; exact ⟨Iff.rfl, fun hI ↦ by subst hI; decide⟩
  · by_cases hlt : x < tfTwoBoxRoot2 a b (c 1) (d 1) j
    · rw [hp1.2.2 ⟨hx.1, hlt⟩, hp2.2.2 ⟨hx.1, hlt⟩]; exact ⟨Iff.rfl, fun hI ↦ by subst hI; decide⟩
    · rw [hp1.2.1 ⟨not_lt.mp hlt, not_lt.mp hgt⟩, hp2.2.1 ⟨not_lt.mp hlt, not_lt.mp hgt⟩]
      exact ⟨Iff.rfl, fun hI ↦ by subst hI; decide⟩

/-- For $a = 2/3$, $b = 3/4$, $c_1 = 2$, $c_2 = 3$, $d_1 = 1$, and $d_2 = 2$, all four signals
satisfy the overlapping-root condition $x_1(j) < x_2(j)$. -/
theorem tfTwoBox_figure1_roots_overlap :
    ∀ j : Fin 4, tfTwoBoxRoot1 (2 / 3) (3 / 4) 2 1 j < tfTwoBoxRoot2 (2 / 3) (3 / 4) 3 2 j := by
  intro j; rcases fin_four_eq j with rfl | rfl | rfl | rfl <;>
    norm_num [tfTwoBoxE2_def, tfTwoBoxE3_def]

/-- For $a = 2/3$, $b = 3/4$, $c_1 = 2$, $c_2 = 3$, $d_1 = 2$, and $d_2 = 5$, all four signals
satisfy the non-overlapping-root condition $x_2(j) < x_1(j)$. -/
theorem tfTwoBox_figure2_roots_disjoint :
    ∀ j : Fin 4, tfTwoBoxRoot2 (2 / 3) (3 / 4) 3 5 j < tfTwoBoxRoot1 (2 / 3) (3 / 4) 2 2 j := by
  intro j; rcases fin_four_eq j with rfl | rfl | rfl | rfl <;>
    norm_num [tfTwoBoxE2_def, tfTwoBoxE3_def]

end Papers.arxiv_2608_29390
