module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Fazla, Abolfazl Hashemi, "Mitigating
   Spurious Correlations with Memorization-Guided Dataset De-Biasing", arXiv:2606.02830 (v1),
   https://arxiv.org/abs/2606.02830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LogSobolev.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.LogSobolev.Herbst
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Linearization Error, MLP Initialization Variance, Jensen Gap, and Sigmoid Concentration

Appendix Section A.3.1 (`appendix/sec_a.tex`, lines 385–507, `arXiv:2606.02830v1`):
- **Prop. 3**: `deriv_sigmoid_eq`, `sigmoidDeriv_le_quarter`, `quarter_sub_sigmoidDeriv_le`,
  `linearization_error_gaussianReal`, `linearization_error_hasLaw`.
- **Prop. 4, Xavier remark, Eq. (53)**: `mlpAct`, `mlpPreAct`, `mlpLogit`, `WeightIdx`,
  `weightFamily`, `relu_mlp_init_variance`, `linear_mlp_init_variance`,
  `relu_mlp_linearization_error`, `exists_relu_mlp_init_witness`.
- **Prop. 5 & Prop. 6**: `jensen_gap_sigmoidDeriv_tendsto`,
  `jensen_gap_sigmoidDeriv_tendsto_hasLaw`, `abs_iteratedDeriv_two_sigmoid_le`,
  `lipschitzWith_deriv_sigmoid`, `sigmoidDeriv_concentration_gaussianReal`,
  `sigmoidDeriv_concentration_hasLaw`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2606_02830

/-! ### 1. Sigmoid Derivative Identities and Linearization Error Bound (Proposition 3) -/

section SigmoidLinearization

private lemma integrable_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) : Integrable (fun x ↦ (f x) ^ 2) P := by
  simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_sq

/-- First derivative of the logistic sigmoid: `σ'(z) = σ(z) * (1 - σ(z))`. -/
theorem deriv_sigmoid_eq (z : ℝ) :
    deriv Real.sigmoid z = Real.sigmoid z * (1 - Real.sigmoid z) :=
  (Real.hasDerivAt_sigmoid z).deriv

private lemma deriv_sigmoid_eq_exp_div (z : ℝ) :
    deriv Real.sigmoid z = Real.exp z / (1 + Real.exp z) ^ 2 := by
  rw [deriv_sigmoid_eq, Real.sigmoid_mul_one_sub_sigmoid, Real.exp_neg]
  have hz : Real.exp z ≠ 0 := (Real.exp_pos z).ne'; field_simp; ring

private lemma sigmoidDeriv_nonneg (z : ℝ) : 0 ≤ deriv Real.sigmoid z := by
  rw [deriv_sigmoid_eq]
  exact mul_nonneg (Real.sigmoid_nonneg z) (sub_nonneg.mpr (Real.sigmoid_le_one z))

/-- Global upper bound `deriv Real.sigmoid z ≤ 1 / 4`, with equality at `z = 0`. -/
theorem sigmoidDeriv_le_quarter (z : ℝ) : deriv Real.sigmoid z ≤ 1 / 4 := by
  rw [deriv_sigmoid_eq]; nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]

private lemma hasDerivAt_deriv_sigmoid (z : ℝ) :
    HasDerivAt (deriv Real.sigmoid)
      (Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z)) z := by
  rw [Real.deriv_sigmoid]; have h1 := Real.hasDerivAt_sigmoid z
  exact (h1.mul (by simpa using h1.const_sub 1)).congr_deriv (by ring)

private lemma deriv_deriv_sigmoid_eq (z : ℝ) :
    deriv (deriv Real.sigmoid) z =
      Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z) :=
  (hasDerivAt_deriv_sigmoid z).deriv

private lemma hasDerivAt_deriv_deriv_sigmoid (z : ℝ) :
    HasDerivAt (deriv (deriv Real.sigmoid))
      (-(Real.sigmoid z * (1 - Real.sigmoid z) *
        (6 * (Real.sigmoid z * (1 - Real.sigmoid z)) - 1))) z := by
  rw [show deriv (deriv Real.sigmoid) =
      fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x) from
    funext deriv_deriv_sigmoid_eq]
  have h12 : HasDerivAt (fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x))
      (Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z)) z := by
    simpa only [← Real.deriv_sigmoid] using hasDerivAt_deriv_sigmoid z
  exact (h12.mul (by simpa using ((Real.hasDerivAt_sigmoid z).const_mul 2).const_sub 1)).congr_deriv
    (by ring)

private lemma continuous_deriv_sigmoid : Continuous (deriv Real.sigmoid) :=
  contDiff_sigmoid.continuous_deriv (by simp)

/-- Parabolic upper bound `1 / 4 - deriv Real.sigmoid z ≤ z ^ 2 / 16`, established by showing
`g''(z) ≤ 1 / 8` for `g(z) = 1 / 4 - σ'(z)` and integrating twice from `0`. -/
theorem quarter_sub_sigmoidDeriv_le (z : ℝ) :
    1 / 4 - deriv Real.sigmoid z ≤ z ^ 2 / 16 := by
  let h : ℝ → ℝ := fun t ↦ t ^ 2 / 16 - (1 / 4 - deriv Real.sigmoid t)
  have hh' (t : ℝ) : HasDerivAt h (t / 8 + deriv (deriv Real.sigmoid) t) t :=
    ((((hasDerivAt_id t).pow 2).div_const 16).sub (((hasDerivAt_deriv_sigmoid t).congr_deriv
      (deriv_deriv_sigmoid_eq t).symm).const_sub (1 / 4))).congr_deriv (by simp; ring)
  have hh'' (t : ℝ) : HasDerivAt (deriv h) (1 / 8 - Real.sigmoid t * (1 - Real.sigmoid t) *
      (6 * (Real.sigmoid t * (1 - Real.sigmoid t)) - 1)) t := by
    rw [show deriv h = fun s ↦ s / 8 + deriv (deriv Real.sigmoid) s from
      funext fun s ↦ (hh' s).deriv]
    exact (((hasDerivAt_id t).div_const 8).add (hasDerivAt_deriv_deriv_sigmoid t)).congr_deriv
      (by ring)
  have hh'_mono : Monotone (deriv h) :=
    monotone_of_deriv_nonneg (fun t ↦ (hh'' t).differentiableAt) fun t ↦ by
      rw [(hh'' t).deriv]
      let u : ℝ := Real.sigmoid t * (1 - Real.sigmoid t)
      have hu0 : 0 ≤ u :=
        mul_nonneg (Real.sigmoid_nonneg t) (sub_nonneg.mpr (Real.sigmoid_le_one t))
      have hu4 : u ≤ 1 / 4 := by simpa only [u, ← deriv_sigmoid_eq] using sigmoidDeriv_le_quarter t
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 4 * u) (by linarith : 0 ≤ 1 + 12 * u)]
  have hh'_zero : deriv h 0 = 0 := by rw [(hh' 0).deriv, deriv_deriv_sigmoid_eq]; simp
  have hh_zero : h 0 = 0 := by dsimp [h]; rw [deriv_sigmoid_eq]; norm_num
  have hh_cont : Continuous h :=
    (continuous_pow 2 |>.div_const 16).sub (continuous_const.sub continuous_deriv_sigmoid)
  have hh_nonneg : 0 ≤ h z := by
    rcases le_total 0 z with hz | hz
    · exact hh_zero ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0) hh_cont.continuousOn
        (fun t _ ↦ (hh' t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [interior_Ici] at ht; exact hh'_zero ▸ hh'_mono ht.le)
        Set.self_mem_Ici hz hz
    · exact hh_zero ▸ antitoneOn_of_deriv_nonpos (convex_Iic 0) hh_cont.continuousOn
        (fun t _ ↦ (hh' t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [interior_Iic] at ht; exact hh'_zero ▸ hh'_mono ht.le)
        hz Set.self_mem_Iic hz
  dsimp [h] at hh_nonneg; linarith

private lemma linearization_error_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    0 ≤ 1 / 4 - ∫ x, deriv Real.sigmoid (Z x) ∂P ∧
      1 / 4 - ∫ x, deriv Real.sigmoid (Z x) ∂P ≤ (∫ x, (Z x) ^ 2 ∂P) / 16 := by
  have hint_sig : Integrable (fun x ↦ deriv Real.sigmoid (Z x)) P :=
    Integrable.of_bound (continuous_deriv_sigmoid.aestronglyMeasurable.comp_aemeasurable
      hZ.aestronglyMeasurable.aemeasurable) (1 / 4) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sigmoidDeriv_nonneg _)]
        exact sigmoidDeriv_le_quarter _)
  have hsub_eq : 1 / 4 - ∫ x, deriv Real.sigmoid (Z x) ∂P =
      ∫ x, (1 / 4 - deriv Real.sigmoid (Z x)) ∂P := by
    rw [integral_sub (integrable_const _) hint_sig, integral_const]; simp
  rw [hsub_eq]
  refine ⟨integral_nonneg fun _ ↦ sub_nonneg.mpr (sigmoidDeriv_le_quarter _), ?_⟩
  rw [← integral_div]
  exact integral_mono ((integrable_const _).sub hint_sig) ((integrable_sq_of_memLp hZ).div_const 16)
    fun x ↦ quarter_sub_sigmoidDeriv_le (Z x)

/-- **Proposition 3 (`appendix/sec_a.tex`, lines 391–403)** on `gaussianReal 0 v`:
`0 ≤ 1 / 4 - E[σ'(Z)] ≤ v / 16`. -/
theorem linearization_error_gaussianReal (v : ℝ≥0) :
    0 ≤ 1 / 4 - ∫ z, deriv Real.sigmoid z ∂gaussianReal 0 v ∧
      1 / 4 - ∫ z, deriv Real.sigmoid z ∂gaussianReal 0 v ≤ (v : ℝ) / 16 := by
  simpa [TauCeti.Probability.integral_sq_gaussianReal] using
    linearization_error_of_memLp (memLp_id_gaussianReal (μ := 0) (v := v) 2)

/-- **Proposition 3 (`appendix/sec_a.tex`, lines 391–403)** for any random variable `Z` with law
`gaussianReal 0 v` under `P`. -/
theorem linearization_error_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) :
    0 ≤ 1 / 4 - ∫ x, deriv Real.sigmoid (Z x) ∂P ∧
      1 / 4 - ∫ x, deriv Real.sigmoid (Z x) ∂P ≤ (v : ℝ) / 16 := by
  rw [show ∫ x, deriv Real.sigmoid (Z x) ∂P = ∫ z, deriv Real.sigmoid z ∂gaussianReal 0 v by
    simpa [Function.comp_def] using hZ.integral_comp continuous_deriv_sigmoid.aestronglyMeasurable]
  exact linearization_error_gaussianReal v

end SigmoidLinearization

/-! ### 2. MLP Forward Pass, Initialization Variance, and Eq. (53) (Proposition 4) -/

section MLPVariance

/-- Layer-`l` activation vector `a^{(l)}` of a depth-`L` MLP with activation `φ`, widths `d`,
weights `W`, and input `x : Fin (d 0) → ℝ`. -/
def mlpAct (φ : ℝ → ℝ) (d : ℕ → ℕ) (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → ℝ) :
    (l : ℕ) → (Fin (d 0) → ℝ) → Fin (d l) → ℝ
  | 0, x => x
  | l + 1, x => fun i ↦ φ (∑ j : Fin (d l), W l i j * mlpAct φ d W l x j)

/-- Pre-activation vector `z^{(l+1)} = W^{(l+1)} a^{(l)}` entering layer `l + 1`. -/
def mlpPreAct (φ : ℝ → ℝ) (d : ℕ → ℕ) (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → ℝ)
    (l : ℕ) (x : Fin (d 0) → ℝ) (i : Fin (d (l + 1))) : ℝ :=
  ∑ j : Fin (d l), W l i j * mlpAct φ d W l x j

/-- Unfolding lemma for `mlpPreAct`. -/
lemma mlpPreAct_def (φ : ℝ → ℝ) (d : ℕ → ℕ) (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → ℝ)
    (l : ℕ) (x : Fin (d 0) → ℝ) (i : Fin (d (l + 1))) :
    mlpPreAct φ d W l x i = ∑ j : Fin (d l), W l i j * mlpAct φ d W l x j := by rfl

/-- Base-layer identity `mlpAct φ d W 0 x = x`. -/
@[simp] lemma mlpAct_zero (φ : ℝ → ℝ) (d : ℕ → ℕ)
    (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → ℝ) (x : Fin (d 0) → ℝ) :
    mlpAct φ d W 0 x = x := by rfl

/-- Recursive step `mlpAct φ d W (l + 1) x i = φ (mlpPreAct φ d W l x i)`. -/
@[simp] lemma mlpAct_succ (φ : ℝ → ℝ) (d : ℕ → ℕ) (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → ℝ)
    (l : ℕ) (x : Fin (d 0) → ℝ) (i : Fin (d (l + 1))) :
    mlpAct φ d W (l + 1) x i = φ (mlpPreAct φ d W l x i) := by rfl

/-- Scalar output logit `h(x; W_0) = W^{(L+1)} a^{(L)}` of a depth-`L` MLP. -/
def mlpLogit (φ : ℝ → ℝ) (d : ℕ → ℕ) (L : ℕ)
    (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → ℝ) (W_out : Fin (d L) → ℝ) (x : Fin (d 0) → ℝ) :
    ℝ :=
  ∑ j : Fin (d L), W_out j * mlpAct φ d W L x j

/-- Unfolding lemma for `mlpLogit`. -/
lemma mlpLogit_def (φ : ℝ → ℝ) (d : ℕ → ℕ) (L : ℕ)
    (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → ℝ) (W_out : Fin (d L) → ℝ) (x : Fin (d 0) → ℝ) :
    mlpLogit φ d L W W_out x = ∑ j : Fin (d L), W_out j * mlpAct φ d W L x j := by rfl

/-- Flat index type covering all scalar weights of a depth-`L` MLP (`l < L` hidden layers plus
output layer `W_out`). -/
abbrev WeightIdx (d : ℕ → ℕ) (L : ℕ) : Type :=
  ((l : Fin L) × Fin (d (l.1 + 1)) × Fin (d l.1)) ⊕ Fin (d L)

/-- Combined family of all scalar weight random variables across hidden and output layers. -/
def weightFamily {Ω : Type*} {d : ℕ → ℕ} (L : ℕ)
    (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → Ω → ℝ) (W_out : Fin (d L) → Ω → ℝ) :
    WeightIdx d L → Ω → ℝ
  | Sum.inl ⟨l, i, j⟩ => W l.1 i j
  | Sum.inr j => W_out j

/-- Unfolding lemma for `weightFamily`. -/
lemma weightFamily_def {Ω : Type*} {d : ℕ → ℕ} (L : ℕ)
    (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → Ω → ℝ) (W_out : Fin (d L) → Ω → ℝ) :
    weightFamily L W W_out = fun idx ↦ match idx with
      | Sum.inl ⟨l, i, j⟩ => W l.1 i j | Sum.inr j => W_out j := by rfl

/-- Evaluation of `weightFamily` at a hidden-layer weight index. -/
@[simp] lemma weightFamily_inl {Ω : Type*} {d : ℕ → ℕ} (L : ℕ)
    (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → Ω → ℝ)
    (W_out : Fin (d L) → Ω → ℝ) (l : Fin L) (i : Fin (d (l.1 + 1))) (j : Fin (d l.1)) :
    weightFamily L W W_out (Sum.inl ⟨l, i, j⟩) = W l.1 i j := by rfl

/-- Evaluation of `weightFamily` at an output-layer weight index. -/
@[simp] lemma weightFamily_inr {Ω : Type*} {d : ℕ → ℕ} (L : ℕ)
    (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → Ω → ℝ)
    (W_out : Fin (d L) → Ω → ℝ) (j : Fin (d L)) :
    weightFamily L W W_out (Sum.inr j) = W_out j := by rfl

private lemma mlpAct_congr (φ : ℝ → ℝ) (d : ℕ → ℕ)
    {W₁ W₂ : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → ℝ}
    {l : ℕ} (hW : ∀ l' < l, W₁ l' = W₂ l') (x : Fin (d 0) → ℝ) :
    mlpAct φ d W₁ l x = mlpAct φ d W₂ l x := by
  induction l with
  | zero => rfl
  | succ l ih =>
      ext i; simp only [mlpAct_succ, mlpPreAct_def]
      rw [ih fun l' hl' ↦ hW l' (Nat.lt_succ_of_lt hl'), hW l (Nat.lt_succ_self l)]

private noncomputable def prevWeightSet (d : ℕ → ℕ) (L l : ℕ) : Finset (WeightIdx d L) := by
  classical
  exact Finset.univ.filter fun
    | Sum.inl ⟨l', _⟩ => l'.1 < l | Sum.inr _ => False

private lemma mem_prevWeightSet_inl {d : ℕ → ℕ} {L l : ℕ}
    (l' : Fin L) (i : Fin (d (l'.1 + 1))) (j : Fin (d l'.1)) :
    Sum.inl ⟨l', i, j⟩ ∈ prevWeightSet d L l ↔ l'.1 < l := by
  classical
  simp [prevWeightSet]

private def extendWeights (d : ℕ → ℕ) {L l : ℕ} (u : (k : prevWeightSet d L l) → ℝ)
    (l' : ℕ) (i : Fin (d (l' + 1))) (j : Fin (d l')) : ℝ :=
  if h : l' < L ∧ l' < l then
    u ⟨Sum.inl ⟨⟨l', h.1⟩, i, j⟩, (mem_prevWeightSet_inl ⟨l', h.1⟩ i j).mpr h.2⟩
  else 0

private def extractHidden (d : ℕ → ℕ) (L : ℕ) (u : WeightIdx d L → ℝ)
    (l' : ℕ) (i : Fin (d (l' + 1))) (j : Fin (d l')) : ℝ :=
  if hl' : l' < L then u (Sum.inl ⟨⟨l', hl'⟩, i, j⟩) else 0

private lemma measurable_mlpAct_of {α : Type*} [MeasurableSpace α] {φ : ℝ → ℝ}
    (hφ : Measurable φ) (d : ℕ → ℕ)
    {extract : α → (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → ℝ} {k : ℕ}
    (hex : ∀ l' < k, ∀ (i : Fin (d (l' + 1))) (j : Fin (d l')),
      Measurable fun u ↦ extract u l' i j) (x : Fin (d 0) → ℝ) :
    Measurable fun u ↦ mlpAct φ d (extract u) k x := by
  induction k with
  | zero => simp only [mlpAct_zero]; exact measurable_const
  | succ k ih =>
      refine measurable_pi_iff.2 fun i ↦ hφ.comp (Finset.measurable_sum _ fun j _ ↦ ?_)
      exact (hex k (Nat.lt_succ_self k) i j).mul ((measurable_pi_apply j).comp
        (ih fun l' hl' ↦ hex l' (Nat.lt_succ_of_lt hl')))

private lemma measurable_mlpAct_extendWeights {φ : ℝ → ℝ} (hφ : Measurable φ)
    (d : ℕ → ℕ) {L l : ℕ} (hl : l ≤ L) (x : Fin (d 0) → ℝ) :
    Measurable fun u : (m : prevWeightSet d L l) → ℝ ↦ mlpAct φ d (extendWeights d u) l x :=
  measurable_mlpAct_of hφ d (fun l' hl' i j ↦ by
    have hl'L : l' < L := lt_of_lt_of_le hl' hl
    simpa [extendWeights, hl'L, hl'] using measurable_pi_apply
      (⟨Sum.inl ⟨⟨l', hl'L⟩, i, j⟩, (mem_prevWeightSet_inl ⟨l', hl'L⟩ i j).mpr hl'⟩ :
        ↥(prevWeightSet d L l))) x

private lemma measurable_mlpPreAct_extractHidden {φ : ℝ → ℝ} (hφ : Measurable φ)
    (d : ℕ → ℕ) {L l : ℕ} (hl : l < L) (x : Fin (d 0) → ℝ) (i : Fin (d (l + 1))) :
    Measurable fun u : WeightIdx d L → ℝ ↦ mlpPreAct φ d (extractHidden d L u) l x i :=
  Finset.measurable_sum _ fun j _ ↦ Measurable.mul
    (by simpa [extractHidden, hl] using
      measurable_pi_apply (Sum.inl ⟨⟨l, hl⟩, i, j⟩ : WeightIdx d L))
    ((measurable_pi_apply j).comp (measurable_mlpAct_of hφ d (fun l' hl' r c ↦ by
      have hl'L : l' < L := lt_trans hl' hl
      simpa [extractHidden, hl'L] using
        measurable_pi_apply (Sum.inl ⟨⟨l', hl'L⟩, r, c⟩ : WeightIdx d L)) x))

private lemma integral_sum_mul_sq_of_iIndepFun {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : κ → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ_meas : ∀ k, AEMeasurable (Z k) P)
    {S_prev : Finset κ} {m : ℕ} {idx : Fin m → κ}
    (hidx_inj : Function.Injective idx) (hidx_disj : ∀ j, idx j ∉ S_prev)
    {v : ℝ≥0} (hv : ∀ j, HasLaw (Z (idx j)) (gaussianReal 0 v) P)
    {a : Fin m → Ω → ℝ} (ha_mem : ∀ j, MemLp (a j) 2 P)
    (Φ : ((u : S_prev) → ℝ) → Fin m → ℝ) (hΦ_meas : Measurable Φ)
    (ha_eq : ∀ x j, a j x = Φ (fun u ↦ Z u.1 x) j) :
    MemLp (fun x ↦ ∑ j : Fin m, Z (idx j) x * a j x) 2 P ∧
      ∫ x, (∑ j : Fin m, Z (idx j) x * a j x) ^ 2 ∂P =
        (v : ℝ) * ∑ j : Fin m, ∫ x, (a j x) ^ 2 ∂P := by
  classical
  have hw_mem (j : Fin m) : MemLp (Z (idx j)) 2 P := (hv j).memLp (memLp_id_gaussianReal 2)
  have hw_sq (j : Fin m) : ∫ x, (Z (idx j) x) ^ 2 ∂P = (v : ℝ) := by
    have h := (hv j).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [TauCeti.Probability.integral_sq_gaussianReal 0 v] at h; simpa [Function.comp_def] using h
  have hind_wa (j : Fin m) : IndepFun (Z (idx j)) (a j) P := by
    simpa [Function.comp_def, show (fun x ↦ Φ (fun u : S_prev ↦ Z u.1 x) j) = a j from
      funext fun x ↦ (ha_eq x j).symm] using (hindep.indepFun_finset₀ {idx j} S_prev
        (Finset.disjoint_singleton_left.mpr (hidx_disj j)) hZ_meas).comp
      (measurable_pi_apply ⟨idx j, Finset.mem_singleton_self _⟩)
      ((measurable_pi_apply j).comp hΦ_meas)
  have hsq_ind (j : Fin m) : IndepFun (fun x ↦ (Z (idx j) x) ^ 2) (fun x ↦ (a j x) ^ 2) P :=
    (hind_wa j).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hterm_mem (j : Fin m) : MemLp (fun x ↦ Z (idx j) x * a j x) 2 P := by
    have hmul : AEStronglyMeasurable (fun x ↦ Z (idx j) x * a j x) P :=
      (hw_mem j).aestronglyMeasurable.mul (ha_mem j).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmul, show (fun x ↦ (Z (idx j) x * a j x) ^ 2) =
        (fun x ↦ (Z (idx j) x) ^ 2) * (fun x ↦ (a j x) ^ 2) from
      funext fun _ ↦ by simp [mul_pow]]
    exact (hsq_ind j).integrable_mul (integrable_sq_of_memLp (hw_mem j))
      (integrable_sq_of_memLp (ha_mem j))
  have hcross {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
      ∫ x, (Z (idx j₁) x * a j₁ x) * (Z (idx j₂) x * a j₂ x) ∂P = 0 := by
    have hdisj : Disjoint ({idx j₁} : Finset κ) (insert (idx j₂) S_prev) :=
      Finset.disjoint_singleton_left.mpr (by simp [hidx_inj.ne hne, hidx_disj j₁])
    let proj : (↥(insert (idx j₂) S_prev) → ℝ) → (↥S_prev → ℝ) :=
      fun f u ↦ f ⟨u.1, Finset.mem_insert_of_mem u.2⟩
    have hproj : Measurable proj := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    have hind_cross : IndepFun (Z (idx j₁)) (fun x ↦ Z (idx j₂) x * (a j₁ x * a j₂ x)) P := by
      simpa [Function.comp_def, proj, ha_eq] using
        (hindep.indepFun_finset₀ {idx j₁} (insert (idx j₂) S_prev) hdisj hZ_meas).comp
          (measurable_pi_apply ⟨idx j₁, Finset.mem_singleton_self _⟩)
          ((measurable_pi_apply ⟨idx j₂, Finset.mem_insert_self _ _⟩).mul
            (((measurable_pi_apply j₁).comp (hΦ_meas.comp hproj)).mul
              ((measurable_pi_apply j₂).comp (hΦ_meas.comp hproj))))
    rw [show (fun x ↦ (Z (idx j₁) x * a j₁ x) * (Z (idx j₂) x * a j₂ x)) =
        (Z (idx j₁)) * (fun x ↦ Z (idx j₂) x * (a j₁ x * a j₂ x)) from by ext x; simp; ring,
      hind_cross.integral_mul_eq_mul_integral (hw_mem j₁).aestronglyMeasurable
        ((hw_mem j₂).aestronglyMeasurable.mul
          ((ha_mem j₁).aestronglyMeasurable.mul (ha_mem j₂).aestronglyMeasurable)),
      show P[Z (idx j₁)] = ∫ x, Z (idx j₁) x ∂P from rfl,
      (hv j₁).integral_eq, integral_id_gaussianReal, zero_mul]
  have hint_prod (j₁ j₂ : Fin m) :
      Integrable (fun x ↦ (Z (idx j₁) x * a j₁ x) * (Z (idx j₂) x * a j₂ x)) P :=
    (hterm_mem j₁).integrable_mul (hterm_mem j₂)
  refine ⟨memLp_finsetSum Finset.univ fun j _ ↦ hterm_mem j, ?_⟩
  rw [show (fun x ↦ (∑ j : Fin m, Z (idx j) x * a j x) ^ 2) = fun x ↦
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, (Z (idx j₁) x * a j₁ x) * (Z (idx j₂) x * a j₂ x) from
      funext fun x ↦ by rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum],
    integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint_prod j₁ j₂,
    Finset.sum_congr rfl fun j₁ _ ↦ ?_, ← Finset.mul_sum]
  rw [integral_finsetSum _ fun j₂ _ ↦ hint_prod j₁ j₂,
    Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ hcross hne.symm) (by simp)]
  simp_rw [← sq]
  simpa [mul_pow, hw_sq j₁] using (hsq_ind j₁).integral_mul_eq_mul_integral
    ((hw_mem j₁).aestronglyMeasurable.pow 2) ((ha_mem j₁).aestronglyMeasurable.pow 2)

private lemma integral_max_zero_sq_of_map_neg_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hsym : P.map (fun x ↦ -Z x) = P.map Z) :
    MemLp (fun x ↦ max 0 (Z x)) 2 P ∧
      ∫ x, (max 0 (Z x)) ^ 2 ∂P = (1 / 2 : ℝ) * ∫ x, (Z x) ^ 2 ∂P := by
  have hcont : Continuous fun z : ℝ ↦ max 0 z := continuous_const.max continuous_id
  have hmem_relu {W : Ω → ℝ} (hW : MemLp W 2 P) : MemLp (fun x ↦ max 0 (W x)) 2 P :=
    hW.of_le (hcont.aestronglyMeasurable.comp_aemeasurable hW.aestronglyMeasurable.aemeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact max_le (abs_nonneg _) (le_abs_self _))
  have hmem_pos : MemLp (fun x ↦ max 0 (Z x)) 2 P := hmem_relu hZ
  have hmem_neg : MemLp (fun x ↦ max 0 (-Z x)) 2 P := hmem_relu hZ.neg
  have hcont2 : AEStronglyMeasurable (fun t : ℝ ↦ (max 0 t) ^ 2) (P.map Z) :=
    (hcont.pow 2).aestronglyMeasurable
  have hneg_ae : AEMeasurable (fun x ↦ -Z x) P := hZ.aestronglyMeasurable.aemeasurable.neg
  have heq_neg : ∫ x, (max 0 (-Z x)) ^ 2 ∂P = ∫ x, (max 0 (Z x)) ^ 2 ∂P := by
    have hmap_neg := integral_map hneg_ae (hsym ▸ hcont2)
    rw [← hmap_neg, hsym, integral_map hZ.aestronglyMeasurable.aemeasurable hcont2]
  have hsum : ∫ x, (max 0 (Z x)) ^ 2 ∂P + ∫ x, (max 0 (-Z x)) ^ 2 ∂P = ∫ x, (Z x) ^ 2 ∂P := by
    rw [← integral_add (integrable_sq_of_memLp hmem_pos) (integrable_sq_of_memLp hmem_neg)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rcases le_total 0 (Z x) with h | h
    · simp [max_eq_right h, max_eq_left (by linarith : -Z x ≤ 0)]
    · simp [max_eq_left h, max_eq_right (by linarith : 0 ≤ -Z x)]
  exact ⟨hmem_pos, by linarith⟩

private lemma mlp_preAct_map_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {d : ℕ → ℕ} {L : ℕ}
    {W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → Ω → ℝ}
    {W_out : Fin (d L) → Ω → ℝ} (hindep : iIndepFun (weightFamily L W W_out) P)
    {ν : WeightIdx d L → ℝ≥0}
    (hlaw : ∀ k : WeightIdx d L, HasLaw (weightFamily L W W_out k) (gaussianReal 0 (ν k)) P)
    {l : ℕ} (hl_lt : l < L) (x : Fin (d 0) → ℝ) (i : Fin (d (l + 1))) :
    P.map (fun u ↦ -mlpPreAct φ d (fun l' i' j' ↦ W l' i' j' u) l x i) =
      P.map (fun u ↦ mlpPreAct φ d (fun l' i' j' ↦ W l' i' j' u) l x i) := by
  let η : WeightIdx d L → ℝ := fun
    | Sum.inl ⟨l', _⟩ => if l'.1 = l then -1 else 1 | Sum.inr _ => 1
  have hη : ∀ k, |η k| = 1 := by
    rintro (⟨l', _⟩ | _) <;> dsimp only [η] <;> [split_ifs; skip] <;> norm_num
  let evalPre : (WeightIdx d L → ℝ) → ℝ := fun u ↦ mlpPreAct φ d (extractHidden d L u) l x i
  have heval : Measurable evalPre := measurable_mlpPreAct_extractHidden hφ_meas d hl_lt x i
  have hleft : (fun u ↦ mlpPreAct φ d (fun l' i' j' ↦ W l' i' j' u) l x i) =
      evalPre ∘ (fun u k ↦ weightFamily L W W_out k u) := by
    ext u; simp only [Function.comp_def, evalPre, mlpPreAct_def]
    rw [mlpAct_congr φ d (W₁ := fun l' i' j' ↦ W l' i' j' u)
      (W₂ := extractHidden d L fun k ↦ weightFamily L W W_out k u) (l := l)
      (fun l' hl' ↦ by ext i' j'; simp [extractHidden, lt_trans hl' hl_lt]) x]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [extractHidden, hl_lt]
  have hright : (fun u ↦ -mlpPreAct φ d (fun l' i' j' ↦ W l' i' j' u) l x i) =
      evalPre ∘ (fun u k ↦ η k * weightFamily L W W_out k u) := by
    ext u; simp only [Function.comp_def, evalPre, mlpPreAct_def]
    rw [mlpAct_congr φ d (W₁ := fun l' i' j' ↦ W l' i' j' u)
      (W₂ := extractHidden d L fun k ↦ η k * weightFamily L W W_out k u) (l := l)
      (fun l' hl' ↦ by ext i' j'; simp [extractHidden, lt_trans hl' hl_lt, η, hl'.ne]) x,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [extractHidden, hl_lt, η]
  rw [hleft, hright,
    ((hasLaw_map heval.aemeasurable).comp
      (hindep.hasLaw_pi_mul_gaussianReal_of_abs_eq_one hlaw hη)).map_eq,
    ((hasLaw_map heval.aemeasurable).comp (hindep.hasLaw_pi hlaw)).map_eq]

private lemma mlp_init_memLp_and_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {d : ℕ → ℕ} {L : ℕ} (hd : ∀ l ≤ L, 0 < d l)
    {c : ℝ} (hc : 0 ≤ c) {W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → Ω → ℝ}
    {W_out : Fin (d L) → Ω → ℝ} (hindep : iIndepFun (weightFamily L W W_out) P)
    (hW : ∀ l < L, ∀ (i : Fin (d (l + 1))) (j : Fin (d l)),
      HasLaw (W l i j) (gaussianReal 0 (NNReal.mk (c / (d l : ℝ)) (by positivity))) P)
    (hWout : ∀ j : Fin (d L),
      HasLaw (W_out j) (gaussianReal 0 (NNReal.mk (1 / (d L : ℝ)) (by positivity))) P)
    (x : Fin (d 0) → ℝ)
    (hact_step : ∀ l < L, ∀ (i : Fin (d (l + 1))),
      MemLp (fun u ↦ mlpPreAct φ d (fun l' i' j' ↦ W l' i' j' u) l x i) 2 P →
      ∫ u, (mlpPreAct φ d (fun l' i' j' ↦ W l' i' j' u) l x i) ^ 2 ∂P =
        c * ((∑ j : Fin (d 0), (x j) ^ 2) / (d 0 : ℝ)) →
      MemLp (fun u ↦ φ (mlpPreAct φ d (fun l' i' j' ↦ W l' i' j' u) l x i)) 2 P ∧
      ∫ u, (φ (mlpPreAct φ d (fun l' i' j' ↦ W l' i' j' u) l x i)) ^ 2 ∂P =
        (∑ j : Fin (d 0), (x j) ^ 2) / (d 0 : ℝ)) :
    MemLp (fun u ↦ mlpLogit φ d L (fun l i j ↦ W l i j u) (fun j ↦ W_out j u) x) 2 P ∧
      ∫ u, (mlpLogit φ d L (fun l i j ↦ W l i j u) (fun j ↦ W_out j u) x) ^ 2 ∂P =
        (∑ j : Fin (d 0), (x j) ^ 2) / (d 0 : ℝ) := by
  have hprob : IsProbabilityMeasure P := (hWout ⟨0, hd L le_rfl⟩).isProbabilityMeasure
  have hZ_meas : ∀ k : WeightIdx d L, AEMeasurable (weightFamily L W W_out k) P := by
    rintro (⟨⟨l, hl⟩, i, j⟩ | j); exacts [(hW l hl i j).aemeasurable, (hWout j).aemeasurable]
  have hlayer : ∀ l ≤ L,
      (∀ i : Fin (d l), MemLp (fun u ↦ mlpAct φ d (fun l' i' j' ↦ W l' i' j' u) l x i) 2 P) ∧
      ∑ i : Fin (d l), ∫ u, (mlpAct φ d (fun l' i' j' ↦ W l' i' j' u) l x i) ^ 2 ∂P =
        (d l : ℝ) * ((∑ j : Fin (d 0), (x j) ^ 2) / (d 0 : ℝ)) := by
    intro l hl; induction l with
    | zero =>
        refine ⟨fun i ↦ memLp_const _, ?_⟩
        simp only [mlpAct_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hd 0 (Nat.zero_le L)).ne')]
    | succ l ih =>
        have hl_lt : l < L := Nat.lt_of_succ_le hl
        obtain ⟨ih_mem, ih_sum⟩ := ih hl_lt.le
        have hact (i : Fin (d (l + 1))) := by
          let idx : Fin (d l) → WeightIdx d L := fun j ↦ Sum.inl ⟨⟨l, hl_lt⟩, i, j⟩
          have hstep := integral_sum_mul_sq_of_iIndepFun hindep hZ_meas (idx := idx)
            (fun _ _ h ↦ by simpa only [idx, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq,
              Prod.mk.injEq, true_and] using h)
            (fun _ ↦ by rw [mem_prevWeightSet_inl]; exact lt_irrefl l)
            (fun j ↦ hW l hl_lt i j) ih_mem (fun u ↦ mlpAct φ d (extendWeights d u) l x)
            (measurable_mlpAct_extendWeights hφ_meas d hl_lt.le x)
            (fun u j ↦ congrFun (mlpAct_congr φ d (fun l' hl' ↦ by
              ext i' j'; simp [extendWeights, lt_trans hl' hl_lt, hl']) x).symm j)
          refine hact_step l hl_lt i hstep.1 ?_
          have hdl : (d l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd l hl_lt.le).ne'
          have h2 := hstep.2; dsimp only [idx, weightFamily, NNReal.coe_mk] at h2
          simp_rw [mlpPreAct_def]; rw [h2, ih_sum]; field_simp [hdl]
        refine ⟨fun i ↦ (hact i).1, ?_⟩
        simp only [mlpAct_succ]; simp_rw [fun i ↦ (hact i).2]; simp [Finset.sum_const]
  obtain ⟨hmem_L, hsum_L⟩ := hlayer L le_rfl
  have hdisj_L : ∀ j : Fin (d L), Sum.inr j ∉ prevWeightSet d L L := fun _ ↦ by
    classical
    simp [prevWeightSet]
  have hstep := integral_sum_mul_sq_of_iIndepFun hindep hZ_meas Sum.inr_injective
    hdisj_L hWout hmem_L (fun u ↦ mlpAct φ d (extendWeights d u) L x)
    (measurable_mlpAct_extendWeights hφ_meas d le_rfl x)
    (fun u j ↦ congrFun (mlpAct_congr φ d (fun l' hl' ↦ by
      ext i' j'; simp [extendWeights, hl']) x).symm j)
  refine ⟨hstep.1, ?_⟩
  have hdL : (d L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd L le_rfl).ne'
  have h2 := hstep.2; dsimp only [weightFamily, NNReal.coe_mk] at h2
  simp_rw [mlpLogit_def]; rw [h2, hsum_L]; field_simp [hdL]

private lemma relu_mlp_init_memLp_and_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ → ℕ} {L : ℕ} (hd : ∀ l ≤ L, 0 < d l)
    {W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → Ω → ℝ}
    {W_out : Fin (d L) → Ω → ℝ} (hindep : iIndepFun (weightFamily L W W_out) P)
    (hW : ∀ l < L, ∀ (i : Fin (d (l + 1))) (j : Fin (d l)),
      HasLaw (W l i j) (gaussianReal 0 (NNReal.mk (2 / (d l : ℝ)) (by positivity))) P)
    (hWout : ∀ j : Fin (d L),
      HasLaw (W_out j) (gaussianReal 0 (NNReal.mk (1 / (d L : ℝ)) (by positivity))) P)
    (x : Fin (d 0) → ℝ) :
    MemLp (fun u ↦ mlpLogit (fun z ↦ max 0 z) d L
      (fun l i j ↦ W l i j u) (fun j ↦ W_out j u) x) 2 P ∧
    ∫ u, (mlpLogit (fun z ↦ max 0 z) d L
        (fun l i j ↦ W l i j u) (fun j ↦ W_out j u) x) ^ 2 ∂P =
      (∑ j : Fin (d 0), (x j) ^ 2) / (d 0 : ℝ) := by
  let φ : ℝ → ℝ := fun z ↦ max 0 z
  have hφ_meas : Measurable φ := (continuous_const.max continuous_id).measurable
  let ν : WeightIdx d L → ℝ≥0 := fun
    | Sum.inl ⟨l, _⟩ => NNReal.mk (2 / (d l.1 : ℝ)) (by positivity)
    | Sum.inr _ => NNReal.mk (1 / (d L : ℝ)) (by positivity)
  have hlaw : ∀ k : WeightIdx d L, HasLaw (weightFamily L W W_out k) (gaussianReal 0 (ν k)) P := by
    rintro (⟨⟨l, hl⟩, i, j⟩ | j); exacts [hW l hl i j, hWout j]
  refine mlp_init_memLp_and_variance hφ_meas hd (by norm_num) hindep hW hWout x
    fun l hl_lt i hmem hvar ↦ ?_
  have hm := integral_max_zero_sq_of_map_neg_eq hmem
    (mlp_preAct_map_neg_eq hφ_meas hindep hlaw hl_lt x i)
  exact ⟨hm.1, by rw [hm.2, hvar]; ring⟩

/-- **Proposition 4 (`appendix/sec_a.tex`, lines 420–448)**: under He initialization
`W l i j ~ N(0, 2 / d l)` (`l < L`) and `W_out j ~ N(0, 1 / d L)` with ReLU activation
`z ↦ max 0 z` and positive layer widths `0 < d l` (`l ≤ L`), the initial output variance equals
`‖x‖₂² / d₀`. -/
theorem relu_mlp_init_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ → ℕ} {L : ℕ} (hd : ∀ l ≤ L, 0 < d l)
    {W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → Ω → ℝ}
    {W_out : Fin (d L) → Ω → ℝ} (hindep : iIndepFun (weightFamily L W W_out) P)
    (hW : ∀ l < L, ∀ (i : Fin (d (l + 1))) (j : Fin (d l)),
      HasLaw (W l i j) (gaussianReal 0 (NNReal.mk (2 / (d l : ℝ)) (by positivity))) P)
    (hWout : ∀ j : Fin (d L),
      HasLaw (W_out j) (gaussianReal 0 (NNReal.mk (1 / (d L : ℝ)) (by positivity))) P)
    (x : Fin (d 0) → ℝ) :
    ∫ u, (mlpLogit (fun z ↦ max 0 z) d L (fun l i j ↦ W l i j u)
      (fun j ↦ W_out j u) x) ^ 2 ∂P = (∑ j : Fin (d 0), (x j) ^ 2) / (d 0 : ℝ) :=
  (relu_mlp_init_memLp_and_variance hd hindep hW hWout x).2

/-- **Xavier-initialization remark (`appendix/sec_a.tex`, line 450)**: for linear activation
`φ = id` and weights `W l i j ~ N(0, 1 / d l)` (`l < L`) and `W_out j ~ N(0, 1 / d L)`, the
initial output variance equals `‖x‖₂² / d₀`. -/
theorem linear_mlp_init_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ → ℕ} {L : ℕ} (hd : ∀ l ≤ L, 0 < d l)
    {W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → Ω → ℝ}
    {W_out : Fin (d L) → Ω → ℝ} (hindep : iIndepFun (weightFamily L W W_out) P)
    (hW : ∀ l < L, ∀ (i : Fin (d (l + 1))) (j : Fin (d l)),
      HasLaw (W l i j) (gaussianReal 0 (NNReal.mk (1 / (d l : ℝ)) (by positivity))) P)
    (hWout : ∀ j : Fin (d L),
      HasLaw (W_out j) (gaussianReal 0 (NNReal.mk (1 / (d L : ℝ)) (by positivity))) P)
    (x : Fin (d 0) → ℝ) :
    ∫ u, (mlpLogit id d L (fun l i j ↦ W l i j u) (fun j ↦ W_out j u) x) ^ 2 ∂P =
      (∑ j : Fin (d 0), (x j) ^ 2) / (d 0 : ℝ) :=
  (mlp_init_memLp_and_variance measurable_id hd (by norm_num) hindep hW hWout x
    fun _ _ _ hmem hvar ↦ ⟨hmem, by simpa using hvar⟩).2

/-- **Eq. (53) (`appendix/sec_a.tex`, lines 453–456)**: combining Proposition 3 and Proposition 4,
for any binary sign label `y ∈ {-1, 1}` and finite-width He-initialized ReLU MLP,
`0 ≤ 1 / 4 - E[σ'(-y * h(x; W_0))] ≤ ‖x‖₂² / (16 * d₀)`. -/
theorem relu_mlp_linearization_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ → ℕ} {L : ℕ} (hd : ∀ l ≤ L, 0 < d l)
    {W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → Ω → ℝ}
    {W_out : Fin (d L) → Ω → ℝ} (hindep : iIndepFun (weightFamily L W W_out) P)
    (hW : ∀ l < L, ∀ (i : Fin (d (l + 1))) (j : Fin (d l)),
      HasLaw (W l i j) (gaussianReal 0 (NNReal.mk (2 / (d l : ℝ)) (by positivity))) P)
    (hWout : ∀ j : Fin (d L),
      HasLaw (W_out j) (gaussianReal 0 (NNReal.mk (1 / (d L : ℝ)) (by positivity))) P)
    (x : Fin (d 0) → ℝ) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    0 ≤ 1 / 4 - ∫ u, deriv Real.sigmoid (-y * mlpLogit (fun z ↦ max 0 z) d L
        (fun l i j ↦ W l i j u) (fun j ↦ W_out j u) x) ∂P ∧
      1 / 4 - ∫ u, deriv Real.sigmoid (-y * mlpLogit (fun z ↦ max 0 z) d L
        (fun l i j ↦ W l i j u) (fun j ↦ W_out j u) x) ∂P ≤
        (∑ j : Fin (d 0), (x j) ^ 2) / (16 * (d 0 : ℝ)) := by
  have hprob : IsProbabilityMeasure P := (hWout ⟨0, hd L le_rfl⟩).isProbabilityMeasure
  obtain ⟨hmem, hvar⟩ := relu_mlp_init_memLp_and_variance hd hindep hW hWout x
  have hbound := linearization_error_of_memLp (hmem.const_mul (-y))
  have hy2 : (-y) ^ 2 = 1 := by rcases hy with rfl | rfl <;> norm_num
  rw [show ∫ u, (-y * mlpLogit (fun z ↦ max 0 z) d L
      (fun l i j ↦ W l i j u) (fun j ↦ W_out j u) x) ^ 2 ∂P =
      (∑ j : Fin (d 0), (x j) ^ 2) / (d 0 : ℝ) from by
    simp_rw [mul_pow, integral_const_mul, hy2, one_mul, hvar]] at hbound
  exact ⟨hbound.1, hbound.2.trans_eq (by ring)⟩

/-- **Intended-domain non-vacuity witness for Proposition 4**: explicit `Measure.pi` Gaussian
product space with depth `L = 2`, input dimension `d 0 = 2`, and nonzero input `x ≠ 0` satisfying
all hypotheses of `relu_mlp_init_variance` jointly. -/
theorem exists_relu_mlp_init_witness :
    ∃ (d : ℕ → ℕ) (P : Measure (WeightIdx d 2 → ℝ))
      (W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → (WeightIdx d 2 → ℝ) → ℝ)
      (W_out : Fin (d 2) → (WeightIdx d 2 → ℝ) → ℝ) (x : Fin (d 0) → ℝ),
      IsProbabilityMeasure P ∧ d 0 = 2 ∧ (∀ l ≤ 2, 0 < d l) ∧ x ≠ 0 ∧
      iIndepFun (weightFamily 2 W W_out) P ∧
      (∀ l < 2, ∀ (i : Fin (d (l + 1))) (j : Fin (d l)),
        HasLaw (W l i j) (gaussianReal 0 (NNReal.mk (2 / (d l : ℝ)) (by positivity))) P) ∧
      (∀ j : Fin (d 2),
        HasLaw (W_out j) (gaussianReal 0 (NNReal.mk (1 / (d 2 : ℝ)) (by positivity))) P) ∧
      ∫ u, (mlpLogit (fun z ↦ max 0 z) d 2 (fun l i j ↦ W l i j u)
        (fun j ↦ W_out j u) x) ^ 2 ∂P = (∑ j : Fin (d 0), (x j) ^ 2) / (d 0 : ℝ) ∧
      0 < (∑ j : Fin (d 0), (x j) ^ 2) / (d 0 : ℝ) := by
  let d : ℕ → ℕ := fun _ ↦ 2
  let ν : WeightIdx d 2 → Measure ℝ := fun
    | Sum.inl ⟨l, _⟩ => gaussianReal 0 (NNReal.mk (2 / (d l.1 : ℝ)) (by positivity))
    | Sum.inr _ => gaussianReal 0 (NNReal.mk (1 / (d 2 : ℝ)) (by positivity))
  have hν_prob : ∀ idx, IsProbabilityMeasure (ν idx) := by
    rintro (⟨_, _⟩ | _) <;> exact instIsProbabilityMeasureGaussianReal _ _
  let P : Measure (WeightIdx d 2 → ℝ) := Measure.pi ν
  let W : (l : ℕ) → Fin (d (l + 1)) → Fin (d l) → (WeightIdx d 2 → ℝ) → ℝ :=
    fun l i j u ↦ if hl : l < 2 then u (Sum.inl ⟨⟨l, hl⟩, i, j⟩) else 0
  let W_out : Fin (d 2) → (WeightIdx d 2 → ℝ) → ℝ := fun j u ↦ u (Sum.inr j)
  let x : Fin (d 0) → ℝ := ![1, 1]
  have hd : ∀ l ≤ 2, 0 < d l := fun _ _ ↦ by decide
  have hW_eq (l : Fin 2) i j u : W l.1 i j u = u (Sum.inl ⟨l, i, j⟩) := by
    dsimp only [W]; split_ifs with h; exacts [rfl, absurd l.isLt h]
  have hindep : iIndepFun (weightFamily 2 W W_out) P := by
    rw [show weightFamily 2 W W_out = fun idx u ↦ u idx from by
      ext idx u; rcases idx with ⟨l, i, j⟩ | j; exacts [hW_eq l i j u, rfl]]
    exact iIndepFun_pi (μ := ν) (X := fun _ t ↦ t) fun _ ↦ measurable_id.aemeasurable
  have hW : ∀ l < 2, ∀ (i : Fin (d (l + 1))) (j : Fin (d l)),
      HasLaw (W l i j) (gaussianReal 0 (NNReal.mk (2 / (d l : ℝ)) (by positivity))) P :=
    fun l hl i j ↦ by
      rw [show W l i j = Function.eval (Sum.inl ⟨⟨l, hl⟩, i, j⟩) from
        funext fun u ↦ hW_eq ⟨l, hl⟩ i j u]
      exact (measurePreserving_eval ν (Sum.inl ⟨⟨l, hl⟩, i, j⟩)).hasLaw
  have hWout : ∀ j : Fin (d 2),
      HasLaw (W_out j) (gaussianReal 0 (NNReal.mk (1 / (d 2 : ℝ)) (by positivity))) P :=
    fun j ↦ (measurePreserving_eval ν (Sum.inr j)).hasLaw
  refine ⟨d, P, W, W_out, x, inferInstance, rfl, hd, fun h ↦ by simpa [x] using congrFun h 0,
    hindep, hW, hWout, relu_mlp_init_variance hd hindep hW hWout x, ?_⟩
  simp [d, x, Fin.sum_univ_two]

end MLPVariance

/-! ### 3. Asymptotic Jensen Gap for Sigmoid Derivative (Proposition 5) -/

section JensenGap

/-- **Proposition 5 (`appendix/sec_a.tex`, lines 462–493)**: for a Gaussian logit
`Z_t ~ N(μ, v)` with fixed variance `v : ℝ≥0`, the Jensen-gap ratio
`E[σ'(Z_t)] / σ'(μ)` converges to `exp (v / 2)` as `μ → -∞`. -/
theorem jensen_gap_sigmoidDeriv_tendsto (v : ℝ≥0) :
    Tendsto (fun μ ↦ (∫ z, deriv Real.sigmoid z ∂gaussianReal μ v) / deriv Real.sigmoid μ)
      atBot (𝓝 (Real.exp ((v : ℝ) / 2))) := by
  let g : ℝ → ℝ → ℝ := fun μ x ↦
    Real.exp x * ((1 + Real.exp μ) ^ 2 / (1 + Real.exp (μ + x)) ^ 2)
  have hratio (μ : ℝ) : (∫ z, deriv Real.sigmoid z ∂gaussianReal μ v) / deriv Real.sigmoid μ =
      ∫ x, g μ x ∂gaussianReal 0 v := by
    rw [show gaussianReal μ v = (gaussianReal 0 v).map (fun x ↦ μ + x) from by
        rw [gaussianReal_map_const_add, zero_add],
      integral_map (by fun_prop) continuous_deriv_sigmoid.aestronglyMeasurable,
      div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hpos : deriv Real.sigmoid μ ≠ 0 := by
      rw [deriv_sigmoid_eq]
      exact (mul_pos (Real.sigmoid_pos μ) (sub_pos.mpr (Real.sigmoid_lt_one μ))).ne'
    dsimp only [g]
    rw [← div_eq_inv_mul, deriv_sigmoid_eq_exp_div (μ + x), deriv_sigmoid_eq_exp_div μ,
      Real.exp_add]
    field_simp [(Real.exp_pos μ).ne', (by positivity : 1 + Real.exp μ ≠ 0),
      (by positivity : 1 + Real.exp μ * Real.exp x ≠ 0)]
  have hmeas : ∀ᶠ μ in (atBot : Filter ℝ), AEStronglyMeasurable (g μ) (gaussianReal 0 v) :=
    .of_forall fun μ ↦ (Real.continuous_exp.mul
      (continuous_const.div ((continuous_const.add (Real.continuous_exp.comp
        (continuous_const.add continuous_id))).pow 2)
        fun x ↦ (pow_pos (add_pos zero_lt_one (Real.exp_pos (μ + x))) 2).ne')).aestronglyMeasurable
  have hbound : ∀ᶠ μ in (atBot : Filter ℝ), ∀ᵐ x ∂gaussianReal 0 v, ‖g μ x‖ ≤ 4 * Real.exp x := by
    filter_upwards [eventually_le_atBot 0] with μ hμ
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [g]; positivity)]
    have hfrac : (1 + Real.exp μ) ^ 2 / (1 + Real.exp (μ + x)) ^ 2 ≤ 4 :=
      (div_le_iff₀ (by positivity)).2 (by
        nlinarith [Real.exp_le_one_iff.mpr hμ, Real.exp_pos μ, Real.exp_pos (μ + x)])
    simpa [g, mul_comm] using mul_le_mul_of_nonneg_left hfrac (Real.exp_pos x).le
  have hint_dom : Integrable (fun x ↦ 4 * Real.exp x) (gaussianReal 0 v) := by
    simpa [one_mul] using (integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1).const_mul 4
  have hlim : ∀ᵐ x ∂gaussianReal 0 v, Tendsto (fun μ ↦ g μ x) atBot (𝓝 (Real.exp x)) := by
    refine ae_of_all _ fun x ↦ ?_
    have h1 : Tendsto (fun μ : ℝ ↦ (1 + Real.exp μ) ^ 2) atBot (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add Real.tendsto_exp_atBot).pow 2
    have h2 : Tendsto (fun μ : ℝ ↦ (1 + Real.exp (μ + x)) ^ 2) atBot (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add
        (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atBot x tendsto_id))).pow 2
    simpa [g] using tendsto_const_nhds.mul (h1.div h2 (by norm_num))
  have hmgf : ∫ x, Real.exp x ∂gaussianReal 0 v = Real.exp ((v : ℝ) / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) 1
  exact (hmgf ▸ MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun x ↦ 4 * Real.exp x) hmeas hbound hint_dom hlim).congr fun μ ↦ (hratio μ).symm

/-- **Proposition 5 (`appendix/sec_a.tex`, lines 462–493)** for any family `Z μ` having law
`gaussianReal μ v` under `P`. -/
theorem jensen_gap_sigmoidDeriv_tendsto_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} {v : ℝ≥0} (hZ : ∀ μ, HasLaw (Z μ) (gaussianReal μ v) P) :
    Tendsto (fun μ ↦ (∫ x, deriv Real.sigmoid (Z μ x) ∂P) / deriv Real.sigmoid μ)
      atBot (𝓝 (Real.exp ((v : ℝ) / 2))) :=
  (jensen_gap_sigmoidDeriv_tendsto v).congr fun μ ↦ by
    rw [show ∫ x, deriv Real.sigmoid (Z μ x) ∂P = ∫ z, deriv Real.sigmoid z ∂gaussianReal μ v by
      simpa [Function.comp_def] using
        (hZ μ).integral_comp continuous_deriv_sigmoid.aestronglyMeasurable]

end JensenGap

/-! ### 4. Lipschitz Concentration of Sigmoid Derivative (Proposition 6) -/

section SigmoidConcentration

/-- **Supremum norm of `σ''` (Proposition 6 proof)**: `|deriv (deriv Real.sigmoid) z| ≤ 1 / (6√3)`
globally on `ℝ`. -/
theorem abs_iteratedDeriv_two_sigmoid_le (z : ℝ) :
    |deriv (deriv Real.sigmoid) z| ≤ 1 / (6 * √3) := by
  rw [deriv_deriv_sigmoid_eq]
  let u : ℝ := 1 - 2 * Real.sigmoid z
  have hwu : u ^ 2 ≤ 1 := by
    have := Real.sigmoid_nonneg z; have := Real.sigmoid_le_one z; dsimp only [u]; nlinarith
  have hsq : (u * (1 - u ^ 2) / 4) ^ 2 ≤ (1 / (6 * √3)) ^ 2 := by
    rw [div_pow (1 : ℝ), one_pow, show (6 * √3) ^ 2 = 108 by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    linarith [div_nonneg (mul_nonneg (sq_nonneg (1 - 3 * u ^ 2)) (by linarith : 0 ≤ 4 - 3 * u ^ 2))
      (by norm_num : (0 : ℝ) ≤ 432), show 1 / 108 - (u * (1 - u ^ 2) / 4) ^ 2 =
        (1 - 3 * u ^ 2) ^ 2 * (4 - 3 * u ^ 2) / 432 by ring]
  rw [show Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z) =
    u * (1 - u ^ 2) / 4 by dsimp only [u]; ring]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-- Global `(1 / (6√3))`-Lipschitz continuity of `deriv Real.sigmoid : ℝ → ℝ`. -/
theorem lipschitzWith_deriv_sigmoid :
    LipschitzWith (NNReal.mk (1 / (6 * √3)) (by positivity)) (deriv Real.sigmoid) := by
  refine lipschitzWith_of_nnNorm_deriv_le ?_ fun z ↦ ?_
  · simpa [iteratedDeriv_one] using contDiff_sigmoid.differentiable_iteratedDeriv 1 (by simp)
  · exact NNReal.coe_le_coe.mp (by
      simpa [Real.norm_eq_abs, NNReal.coe_mk] using abs_iteratedDeriv_two_sigmoid_le z)

/-- **Proposition 6 (`appendix/sec_a.tex`, lines 499–507)** on `gaussianReal m v` (`v > 0`):
sub-Gaussian concentration of `deriv Real.sigmoid` around its mean with rate `54 / v`. -/
theorem sigmoidDeriv_concentration_gaussianReal (m : ℝ) (v : ℝ≥0) (hv : 0 < v)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (gaussianReal m v).real
        {z | δ ≤ |deriv Real.sigmoid z - ∫ z', deriv Real.sigmoid z' ∂gaussianReal m v|} ≤
      2 * Real.exp (-54 * δ ^ 2 / (v : ℝ)) := by
  have htail :=
    (logSobolevInequality_gaussianReal m v).measureReal_abs_sub_integral_ge_le_of_lipschitzWith
      lipschitzWith_deriv_sigmoid hδ
  refine htail.trans_eq (congrArg (2 * Real.exp ·) ?_)
  simp only [NNReal.coe_mk, div_pow, one_pow, show (6 * √3) ^ 2 = 108 by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv.ne'
  field_simp [hv_ne]; ring

/-- **Proposition 6 (`appendix/sec_a.tex`, lines 499–507)** for any random variable `Z` with law
`gaussianReal m v` (`v > 0`) under `P`. -/
theorem sigmoidDeriv_concentration_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal m v) P) (hv : 0 < v)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {x | δ ≤ |deriv Real.sigmoid (Z x) - ∫ x', deriv Real.sigmoid (Z x') ∂P|} ≤
      2 * Real.exp (-54 * δ ^ 2 / (v : ℝ)) := by
  rw [show ∫ x', deriv Real.sigmoid (Z x') ∂P = ∫ z', deriv Real.sigmoid z' ∂gaussianReal m v by
    simpa [Function.comp_def] using hZ.integral_comp continuous_deriv_sigmoid.aestronglyMeasurable]
  have hmeas_set : MeasurableSet
      {z | δ ≤ |deriv Real.sigmoid z - ∫ z', deriv Real.sigmoid z' ∂gaussianReal m v|} :=
    measurableSet_le measurable_const
      ((continuous_deriv_sigmoid.sub continuous_const).abs.measurable)
  rw [hZ.measureReal_eq hmeas_set]
  exact sigmoidDeriv_concentration_gaussianReal m v hv hδ

end SigmoidConcentration

end Papers.arxiv_2606_02830
