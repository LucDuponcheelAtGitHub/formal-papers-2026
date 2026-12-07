module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Domb,
   "Why Self-Supervised Encoders Want to Be Normal", arXiv:2604.27743 (v2),
   https://arxiv.org/abs/2604.27743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Information Bottleneck Foundations and Canonical Carriers

Foundational definitions of the Information Bottleneck (IB) and Kullback-Leibler (KL)
rate-distortion framework from Sections 2 and 3.1--3.2 of arXiv:2604.27743v2, built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Convexity.StdSimplex`,
`ProbabilityTheory.IsProbDist`, `InformationTheory.discreteKLDiv`, `InformationTheory.klDiv`,
and `InformationTheory.pmfShannonEntropyReal`) under standard Lean axioms.

## Source correspondence

* `\label{eq:simplex}` -> `probSimplex`, `mem_probSimplex_iff`
* `\label{eq:markov}` -> `Encoder`, `JointDist.jointXYW`
* `\label{eq:lagrangian}` -> `JointDist.ibLagrangian`
* `\label{eq:rd_function}` -> `JointDist.rateDistortionFun`
* `\label{eq:distortion}` -> `JointDist.klDistortion`, `JointDist.eklDistortion`
* `\label{eq:rd_lagrangian}` -> `JointDist.rdLagrangian`
* `\label{eq:decoder_exact}` -> `JointDist.decoder_eq_sum_posteriorX_mul_condY`
* `\label{eq:opt_encoder2}` -> `gibbsWeight`, `JointDist.gibbsPartitionOf`,
  `JointDist.gibbsCondOf`, `JointDist.gibbsEncoderOf`, `JointDist.gibbsPartition`,
  `JointDist.gibbsCond`, `JointDist.gibbsEncoder`
* `\label{eq:marginal}` -> `JointDist.margW`
* `\label{eq:decoder}` -> `JointDist.decoder`
* `\label{eq:qwy}` -> `JointDist.classCondW`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_27743

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory MeasureTheory

/-! ### 1. Probability simplex -/

/-- The probability simplex $\mathcal{P}_K = \{p \in \mathbb{R}^K : p_i \ge 0, \sum_i p_i = 1\}$,
defined via canonical `Convexity.StdSimplex ℝ (Fin K)`. -/
def probSimplex (K : ℕ) : Set (Fin K → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))

/-- Unfolding formula for `probSimplex`. -/
theorem probSimplex_def (K : ℕ) :
    probSimplex K =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) := by rfl

/-- Membership in `probSimplex K` coincides with `ProbabilityTheory.IsProbDist`. -/
@[simp, grind =]
theorem mem_probSimplex_iff {K : ℕ} {p : Fin K → ℝ} :
    p ∈ probSimplex K ↔ IsProbDist p := by
  rw [probSimplex_def]
  exact isProbDist_iff_mem_stdSimplex.symm

/-! ### 2. Vector KL divergence, extended KL divergence, and Shannon entropy -/

section KLAndEntropy

variable {α : Type*} [Fintype α]

private lemma sub_le_mul_log_div {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsupp : u ≠ 0 → 0 < v) : u - v ≤ u * Real.log (u / v) := by
  by_cases hu0 : u = 0
  · subst hu0; simp [hv]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := hsupp hu0
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have hmul : u * Real.log (v / u) ≤ u * (v / u - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt hu_pos)
    have hrew : u * (v / u - 1) = v - u := by rw [mul_sub, mul_div_cancel₀ _ hu0, mul_one]
    have hlog_inv : Real.log (u / v) = -Real.log (v / u) := by rw [← inv_div, Real.log_inv]
    rw [hlog_inv, mul_neg]; linarith

private lemma mul_log_div_eq_sub_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsupp : u ≠ 0 → 0 < v) : u * Real.log (u / v) = u - v ↔ u = v := by
  constructor
  · intro heq
    by_cases hu0 : u = 0
    · subst hu0; linarith
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hv_pos : 0 < v := hsupp hu0
      have hdiv_pos : 0 < v / u := div_pos hv_pos hu_pos
      have hlog_inv : Real.log (u / v) = -Real.log (v / u) := by rw [← inv_div, Real.log_inv]
      rw [hlog_inv, mul_neg] at heq
      have hlog_eq : Real.log (v / u) = v / u - 1 := by
        apply mul_left_cancel₀ hu0
        have hrew : u * (v / u - 1) = v - u := by rw [mul_sub, mul_div_cancel₀ _ hu0, mul_one]
        linarith
      have hratio : v / u = 1 := by
        by_contra hne
        linarith [Real.log_lt_sub_one_of_pos hdiv_pos hne]
      exact ((div_eq_one_iff_eq hu0).mp hratio).symm
  · rintro rfl
    by_cases hu0 : u = 0
    · simp [hu0]
    · simp [div_self hu0]

/-- Gibbs' inequality for `InformationTheory.discreteKLDiv` on finite probability distributions. -/
theorem discreteKLDiv_nonneg_of_isProbDist {u v : α → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (hsupp : ∀ a, u a ≠ 0 → 0 < v a) : 0 ≤ discreteKLDiv u v := by
  refine discreteKLDiv_nonneg hu.nonneg hv.nonneg hu.sum_eq_one hv.sum_eq_one (fun a hva ↦ ?_)
  by_contra hua
  exact lt_irrefl 0 (hva ▸ hsupp a hua)

/-- The discrete KL divergence between two probability distributions with support containment
vanishes if and only if they are equal. -/
theorem discreteKLDiv_eq_zero_iff {u v : α → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (hsupp : ∀ a, u a ≠ 0 → 0 < v a) : discreteKLDiv u v = 0 ↔ u = v := by
  constructor
  · intro hkl
    have hsum_sub : ∑ a : α, (u a - v a) = 0 := by
      rw [Finset.sum_sub_distrib, hu.sum_eq_one, hv.sum_eq_one, sub_self]
    have hle : ∀ a ∈ (Finset.univ : Finset α), u a - v a ≤ u a * Real.log (u a / v a) :=
      fun a _ ↦ sub_le_mul_log_div (hu.nonneg a) (hv.nonneg a) (hsupp a)
    have hsum_eq : ∑ a : α, (u a - v a) = ∑ a : α, u a * Real.log (u a / v a) := by
      rw [hsum_sub, ← discreteKLDiv_eq_sum, hkl]
    have hpt := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
    funext a
    exact (mul_log_div_eq_sub_iff (hu.nonneg a) (hv.nonneg a) (hsupp a)).mp
      (hpt a (Finset.mem_univ a)).symm
  · rintro rfl
    exact discreteKLDiv_self u

/-- Extended-real Kullback-Leibler divergence on finite vectors, equal to
`ENNReal.ofReal (discreteKLDiv u v)` when `v` is strictly positive on the support of `u` and `⊤`
otherwise. -/
noncomputable def eklDivVec (u v : α → ℝ) : ℝ≥0∞ := by
  classical
  exact if ∀ a, u a ≠ 0 → 0 < v a then ENNReal.ofReal (discreteKLDiv u v) else ⊤

/-- Evaluation of `eklDivVec` under support containment. -/
theorem eklDivVec_of_supp {u v : α → ℝ} (hsupp : ∀ a, u a ≠ 0 → 0 < v a) :
    eklDivVec u v = ENNReal.ofReal (discreteKLDiv u v) := by
  classical
  change (if ∀ a, u a ≠ 0 → 0 < v a then ENNReal.ofReal (discreteKLDiv u v) else ⊤) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd hsupp h

/-- Evaluation of `eklDivVec` when support containment fails. -/
theorem eklDivVec_of_not_supp {u v : α → ℝ} (hnot : ¬ ∀ a, u a ≠ 0 → 0 < v a) :
    eklDivVec u v = ⊤ := by
  classical
  change (if ∀ a, u a ≠ 0 → 0 < v a then ENNReal.ofReal (discreteKLDiv u v) else ⊤) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- `eklDivVec u v` is finite if and only if `v` is strictly positive on the support of `u`. -/
theorem eklDivVec_ne_top_iff {u v : α → ℝ} :
    eklDivVec u v ≠ ⊤ ↔ ∀ a, u a ≠ 0 → 0 < v a := by
  by_cases hsupp : ∀ a, u a ≠ 0 → 0 < v a
  · rw [eklDivVec_of_supp hsupp]
    exact ⟨fun _ ↦ hsupp, fun _ ↦ ENNReal.ofReal_ne_top⟩
  · rw [eklDivVec_of_not_supp hsupp]
    simp [hsupp]

/-- `eklDivVec u v` equals `⊤` if and only if support containment fails. -/
theorem eklDivVec_eq_top_iff {u v : α → ℝ} :
    eklDivVec u v = ⊤ ↔ ¬ ∀ a, u a ≠ 0 → 0 < v a := by
  rw [← not_iff_not, not_not]
  exact eklDivVec_ne_top_iff

/-- Recovering `discreteKLDiv u v` from `(eklDivVec u v).toReal` under support containment. -/
theorem toReal_eklDivVec_of_supp {u v : α → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (hsupp : ∀ a, u a ≠ 0 → 0 < v a) :
    (eklDivVec u v).toReal = discreteKLDiv u v := by
  rw [eklDivVec_of_supp hsupp,
    ENNReal.toReal_ofReal (discreteKLDiv_nonneg_of_isProbDist hu hv hsupp)]

/-- The extended KL divergence of a probability distribution from itself vanishes. -/
theorem eklDivVec_self {u : α → ℝ} (hu : IsProbDist u) : eklDivVec u u = 0 := by
  rw [eklDivVec_of_supp (fun a ha ↦ lt_of_le_of_ne (hu.nonneg a) (Ne.symm ha)),
    discreteKLDiv_self, ENNReal.ofReal_zero]

/-- The extended KL divergence between two probability distributions vanishes if and only if they
are equal (with no support assumption). -/
theorem eklDivVec_eq_zero_iff {u v : α → ℝ} (hu : IsProbDist u) (hv : IsProbDist v) :
    eklDivVec u v = 0 ↔ u = v := by
  constructor
  · intro h0
    have hsupp : ∀ a, u a ≠ 0 → 0 < v a := by
      rw [← eklDivVec_ne_top_iff, h0]
      exact ENNReal.zero_ne_top
    rw [eklDivVec_of_supp hsupp, ENNReal.ofReal_eq_zero] at h0
    exact (discreteKLDiv_eq_zero_iff hu hv hsupp).mp
      (le_antisymm h0 (discreteKLDiv_nonneg_of_isProbDist hu hv hsupp))
  · rintro rfl
    exact eklDivVec_self hu

/-- Distinct probability distributions have strictly positive extended KL divergence. -/
theorem eklDivVec_pos_of_ne {u v : α → ℝ} (hu : IsProbDist u) (hv : IsProbDist v) (hne : u ≠ v) :
    0 < eklDivVec u v := by
  rw [pos_iff_ne_zero, ne_eq, eklDivVec_eq_zero_iff hu hv]
  exact hne

/-- Bridge to `Mathlib`'s measure-theoretic `InformationTheory.klDiv` on any measurable space with
measurable singletons. -/
theorem eklDivVec_eq_klDiv [MeasurableSpace α] [MeasurableSingletonClass α]
    {u v : α → ℝ} (hu : IsProbDist u) (hv : IsProbDist v) :
    eklDivVec u v = InformationTheory.klDiv hu.toPMF.toMeasure hv.toPMF.toMeasure := by
  by_cases hsupp : ∀ a, u a ≠ 0 → 0 < v a
  · have hsub : hu.toPMF.support ⊆ hv.toPMF.support := by
      intro a ha
      rw [PMF.mem_support_iff, hu.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le] at ha
      rw [PMF.mem_support_iff, hv.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hsupp a (ne_of_gt ha)
    have hce := InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv hu.toPMF hv.toPMF
    rw [InformationTheory.pmfCrossEntropy_fintype hsub,
      InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at hce
    have hsum_eq :
        (∑ a : α, -(hu.toPMF a).toReal * Real.log (hv.toPMF a).toReal) =
          InformationTheory.pmfShannonEntropyReal hu.toPMF + discreteKLDiv u v := by
      rw [InformationTheory.pmfShannonEntropyReal_def, discreteKLDiv_eq_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ ↦ ?_)
      rw [hu.toReal_toPMF_apply, hv.toReal_toPMF_apply, Real.negMulLog]
      by_cases hua : u a = 0
      · simp [hua]
      · rw [Real.log_div hua (ne_of_gt (hsupp a hua))]; ring
    rw [hsum_eq, ENNReal.ofReal_add (InformationTheory.pmfShannonEntropyReal_nonneg hu.toPMF)
      (discreteKLDiv_nonneg_of_isProbDist hu hv hsupp)] at hce
    rw [eklDivVec_of_supp hsupp]
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hce
  · rw [eklDivVec_of_not_supp hsupp]
    push Not at hsupp
    obtain ⟨a, hua, hva⟩ := hsupp
    have hv0 : v a = 0 := le_antisymm hva (hv.nonneg a)
    have hu_pos : 0 < u a := lt_of_le_of_ne (hu.nonneg a) (Ne.symm hua)
    have hnot_ac : ¬ hu.toPMF.toMeasure ≪ hv.toPMF.toMeasure := by
      intro hac
      have hv_meas : hv.toPMF.toMeasure {a} = 0 := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), hv.toPMF_apply, hv0,
          ENNReal.ofReal_zero]
      have hu_meas : hu.toPMF.toMeasure {a} = 0 := hac hv_meas
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), hu.toPMF_apply,
        ENNReal.ofReal_eq_zero] at hu_meas
      linarith
    exact (InformationTheory.klDiv_of_not_ac hnot_ac).symm

/-- Measurable-space-free bridge to `InformationTheory.klDiv` using the discrete σ-algebra `⊤`. -/
theorem eklDivVec_eq_klDiv_top {u v : α → ℝ} (hu : IsProbDist u) (hv : IsProbDist v) :
    eklDivVec u v =
      @InformationTheory.klDiv α ⊤ (@PMF.toMeasure α ⊤ hu.toPMF)
        (@PMF.toMeasure α ⊤ hv.toPMF) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  exact eklDivVec_eq_klDiv hu hv

/-- The Shannon entropy $H(u) = -\sum_a u(a) \log u(a)$ of a vector on a finite alphabet `α`. -/
noncomputable def shannonEntVec (u : α → ℝ) : ℝ :=
  -∑ a : α, u a * Real.log (u a)

/-- Unfolding formula for `shannonEntVec`. -/
theorem shannonEntVec_def (u : α → ℝ) :
    shannonEntVec u = -∑ a : α, u a * Real.log (u a) := by rfl

/-- Bridge from `shannonEntVec` to canonical `InformationTheory.pmfShannonEntropyReal`. -/
theorem shannonEntVec_eq_pmfShannonEntropyReal {u : α → ℝ} (hu : IsProbDist u) :
    shannonEntVec u = InformationTheory.pmfShannonEntropyReal hu.toPMF := by
  rw [shannonEntVec_def, InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [hu.toReal_toPMF_apply, Real.negMulLog, neg_mul]

/-- The Shannon entropy of a probability distribution is non-negative. -/
theorem shannonEntVec_nonneg {u : α → ℝ} (hu : IsProbDist u) : 0 ≤ shannonEntVec u := by
  rw [shannonEntVec_eq_pmfShannonEntropyReal hu]
  exact InformationTheory.pmfShannonEntropyReal_nonneg hu.toPMF

end KLAndEntropy

/-! ### 3. Joint distributions and stochastic encoders -/

/-- A joint probability distribution $p(x,y)$ on finite alphabets `X` and `Y`. -/
@[ext]
structure JointDist (X Y : Type*) [Fintype X] [Fintype Y] where
  /-- The joint probability mass $p(x,y)$. -/
  prob : X → Y → ℝ
  /-- All joint probability masses are non-negative. -/
  nonneg : ∀ x y, 0 ≤ prob x y
  /-- The joint probability masses sum to `1` over `X × Y`. -/
  sum_eq_one : ∑ x : X, ∑ y : Y, prob x y = 1

/-- A stochastic encoder $p(w|x)$ mapping inputs in `X` to probability distributions over a
finite latent alphabet `W`. -/
@[ext]
structure Encoder (X W : Type*) [Fintype W] where
  /-- The conditional encoding probability $p(w|x)$. -/
  cond : X → W → ℝ
  /-- All conditional probabilities are non-negative. -/
  nonneg : ∀ x w, 0 ≤ cond x w
  /-- For each input `x`, the conditional probabilities over `W` sum to `1`. -/
  sum_eq_one : ∀ x, ∑ w : W, cond x w = 1

namespace Encoder

variable {X W W' : Type*} [Fintype W] [Fintype W']

/-- For every input `x`, `E.cond x` is a probability distribution on `W`. -/
theorem isProbDist_cond (E : Encoder X W) (x : X) : IsProbDist (E.cond x) :=
  ⟨E.nonneg x, E.sum_eq_one x⟩

/-- Every conditional encoding probability is at most `1`. -/
theorem cond_le_one (E : Encoder X W) (x : X) (w : W) : E.cond x w ≤ 1 :=
  (E.isProbDist_cond x).le_one w

/-- The deterministic encoder associated with `f : X → W`. -/
def ofFun [DecidableEq W] (f : X → W) : Encoder X W where
  cond x w := if w = f x then 1 else 0
  nonneg x w := by split_ifs <;> norm_num
  sum_eq_one x := by simp

/-- Unfolding formula for `Encoder.ofFun`. -/
theorem ofFun_def [DecidableEq W] (f : X → W) :
    ofFun f =
      ⟨fun x w ↦ if w = f x then 1 else 0,
        fun x w ↦ by split_ifs <;> norm_num, fun x ↦ by simp⟩ := by rfl

@[simp, grind =]
theorem ofFun_cond [DecidableEq W] (f : X → W) (x : X) (w : W) :
    (ofFun f).cond x w = if w = f x then 1 else 0 := by rfl

/-- The input-independent (trivial) encoder $p(w|x) = q(w)$. -/
def trivial (q : W → ℝ) (hq : IsProbDist q) : Encoder X W where
  cond _ w := q w
  nonneg _ w := hq.nonneg w
  sum_eq_one _ := hq.sum_eq_one

/-- Unfolding formula for `Encoder.trivial`. -/
theorem trivial_def (q : W → ℝ) (hq : IsProbDist q) :
    (trivial q hq : Encoder X W) =
      ⟨fun _ w ↦ q w, fun _ w ↦ hq.nonneg w, fun _ ↦ hq.sum_eq_one⟩ := by rfl

@[simp, grind =]
theorem trivial_cond (q : W → ℝ) (hq : IsProbDist q) (x : X) (w : W) :
    (trivial q hq).cond x w = q w := by rfl

/-- Invertible reparameterization (gauge transformation) along `r : W ≃ W'`. -/
def reindex (E : Encoder X W) (r : W ≃ W') : Encoder X W' where
  cond x w' := E.cond x (r.symm w')
  nonneg x w' := E.nonneg x (r.symm w')
  sum_eq_one x := by rw [r.symm.sum_comp (fun w ↦ E.cond x w)]; exact E.sum_eq_one x

/-- Unfolding formula for `Encoder.reindex`. -/
theorem reindex_def (E : Encoder X W) (r : W ≃ W') :
    E.reindex r =
      ⟨fun x w' ↦ E.cond x (r.symm w'), fun x w' ↦ E.nonneg x (r.symm w'),
        fun x ↦ by rw [r.symm.sum_comp (fun w ↦ E.cond x w)]; exact E.sum_eq_one x⟩ := by rfl

@[simp, grind =]
theorem reindex_cond (E : Encoder X W) (r : W ≃ W') (x : X) (w' : W') :
    (E.reindex r).cond x w' = E.cond x (r.symm w') := by rfl

/-- Pushforward of `E` along a deterministic projection $\pi : W \to W'$
(`\eqref{eq:phase_dpi}`). -/
def map [DecidableEq W'] (E : Encoder X W) (π : W → W') : Encoder X W' where
  cond x w' := ∑ w ∈ Finset.univ.filter (fun w ↦ π w = w'), E.cond x w
  nonneg x _ := Finset.sum_nonneg (fun w _ ↦ E.nonneg x w)
  sum_eq_one x := by
    rw [Finset.sum_fiberwise_of_maps_to (fun w _ ↦ Finset.mem_univ (π w))]
    exact E.sum_eq_one x

/-- Unfolding formula for `Encoder.map`. -/
theorem map_def [DecidableEq W'] (E : Encoder X W) (π : W → W') :
    E.map π =
      ⟨fun x w' ↦ ∑ w ∈ Finset.univ.filter (fun w ↦ π w = w'), E.cond x w,
        fun x _ ↦ Finset.sum_nonneg (fun w _ ↦ E.nonneg x w),
        fun x ↦ by
          rw [Finset.sum_fiberwise_of_maps_to (fun w _ ↦ Finset.mem_univ (π w))]
          exact E.sum_eq_one x⟩ := by rfl

@[simp, grind =]
theorem map_cond [DecidableEq W'] (E : Encoder X W) (π : W → W') (x : X) (w' : W') :
    (E.map π).cond x w' = ∑ w ∈ Finset.univ.filter (fun w ↦ π w = w'), E.cond x w := by rfl

/-- If $\pi \circ \tau = \pi$, pushing forward along $\pi \circ \tau$ agrees with $\pi$. -/
theorem map_comp_of_eq [DecidableEq W'] (E : Encoder X W) (π : W → W') (τ : W → W)
    (hτ : ∀ w, π (τ w) = π w) : E.map (fun w ↦ π (τ w)) = E.map π := by
  ext x w'; simp [hτ]

end Encoder

/-! ### 4. Gibbs Boltzmann weight -/

/-- Boltzmann weight $\exp(-\beta d)$ for extended-real KL distortion $d \in [0, \infty]$,
evaluating to `0` when $d = \infty$ and $\beta \neq 0$, and to `1` when $\beta = 0$. -/
noncomputable def gibbsWeight (β : ℝ) (d : ℝ≥0∞) : ℝ :=
  if d = ⊤ then (if β = 0 then 1 else 0) else Real.exp (-β * d.toReal)

/-- Unfolding formula for `gibbsWeight`. -/
theorem gibbsWeight_def (β : ℝ) (d : ℝ≥0∞) :
    gibbsWeight β d =
      if d = ⊤ then (if β = 0 then 1 else 0) else Real.exp (-β * d.toReal) := by rfl

/-- Every Gibbs weight is non-negative. -/
theorem gibbsWeight_nonneg (β : ℝ) (d : ℝ≥0∞) : 0 ≤ gibbsWeight β d := by
  rw [gibbsWeight_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact le_of_lt (Real.exp_pos _)

/-- At $\beta = 0$, every Gibbs weight equals `1`. -/
@[simp, grind =]
theorem gibbsWeight_zero (d : ℝ≥0∞) : gibbsWeight 0 d = 1 := by
  rw [gibbsWeight_def]
  by_cases hd : d = ⊤ <;> simp [hd]

/-- For $\beta \neq 0$, an infinite distortion has Gibbs weight `0`. -/
theorem gibbsWeight_top_of_ne_zero {β : ℝ} (hβ : β ≠ 0) : gibbsWeight β ⊤ = 0 := by
  rw [gibbsWeight_def]; simp [hβ]

/-- For finite distortion `d ≠ ⊤`, `gibbsWeight β d = Real.exp (-β * d.toReal)`. -/
theorem gibbsWeight_of_ne_top (β : ℝ) {d : ℝ≥0∞} (hd : d ≠ ⊤) :
    gibbsWeight β d = Real.exp (-β * d.toReal) := by
  rw [gibbsWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd]

/-- For non-negative real `r`, `gibbsWeight β (ENNReal.ofReal r) = Real.exp (-β * r)`. -/
theorem gibbsWeight_ofReal (β : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    gibbsWeight β (ENNReal.ofReal r) = Real.exp (-β * r) := by
  rw [gibbsWeight_of_ne_top β ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

/-- For finite distortion `d ≠ ⊤`, the Gibbs weight is strictly positive. -/
theorem gibbsWeight_pos_of_ne_top (β : ℝ) {d : ℝ≥0∞} (hd : d ≠ ⊤) : 0 < gibbsWeight β d := by
  rw [gibbsWeight_of_ne_top β hd]; exact Real.exp_pos _

/-- For $\beta \neq 0$, the Gibbs weight vanishes if and only if $d = \infty$. -/
theorem gibbsWeight_eq_zero_iff {β : ℝ} (hβ : β ≠ 0) {d : ℝ≥0∞} :
    gibbsWeight β d = 0 ↔ d = ⊤ := by
  by_cases hd : d = ⊤
  · subst hd; simp [gibbsWeight_top_of_ne_zero hβ]
  · simp [hd, ne_of_gt (gibbsWeight_pos_of_ne_top β hd)]

/-! ### 5. Marginals, conditionals, entropies, Lagrangians, curves, and Gibbs encoder -/

namespace JointDist

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

private lemma sum_div {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- The marginal distribution $p(x) = \sum_y p(x,y)$ on `X`. -/
def margX (P : JointDist X Y) (x : X) : ℝ := ∑ y : Y, P.prob x y

/-- Unfolding formula for `JointDist.margX`. -/
theorem margX_def (P : JointDist X Y) (x : X) : P.margX x = ∑ y : Y, P.prob x y := by rfl

/-- The marginal probability $p(x)$ is non-negative. -/
theorem margX_nonneg (P : JointDist X Y) (x : X) : 0 ≤ P.margX x :=
  Finset.sum_nonneg (fun y _ ↦ P.nonneg x y)

@[simp, grind =]
theorem sum_margX (P : JointDist X Y) : ∑ x : X, P.margX x = 1 := P.sum_eq_one

/-- The marginal distribution $p(x)$ is a probability distribution on `X`. -/
theorem isProbDist_margX (P : JointDist X Y) : IsProbDist P.margX :=
  ⟨P.margX_nonneg, P.sum_margX⟩

/-- Each joint probability $p(x,y)$ is at most $p(x)$. -/
theorem prob_le_margX (P : JointDist X Y) (x : X) (y : Y) : P.prob x y ≤ P.margX x :=
  Finset.single_le_sum (fun y' _ ↦ P.nonneg x y') (Finset.mem_univ y)

/-- If $p(x) = 0$, then $p(x,y) = 0$ for every $y$. -/
theorem prob_eq_zero_of_margX_eq_zero (P : JointDist X Y) {x : X} (hx : P.margX x = 0) (y : Y) :
    P.prob x y = 0 :=
  le_antisymm (hx ▸ P.prob_le_margX x y) (P.nonneg x y)

/-- The marginal distribution $p(y) = \sum_x p(x,y)$ on `Y`. -/
def margY (P : JointDist X Y) (y : Y) : ℝ := ∑ x : X, P.prob x y

/-- Unfolding formula for `JointDist.margY`. -/
theorem margY_def (P : JointDist X Y) (y : Y) : P.margY y = ∑ x : X, P.prob x y := by rfl

/-- The marginal probability $p(y)$ is non-negative. -/
theorem margY_nonneg (P : JointDist X Y) (y : Y) : 0 ≤ P.margY y :=
  Finset.sum_nonneg (fun x _ ↦ P.nonneg x y)

@[simp, grind =]
theorem sum_margY (P : JointDist X Y) : ∑ y : Y, P.margY y = 1 := by
  simp only [margY_def]; rw [Finset.sum_comm]; exact P.sum_eq_one

/-- The marginal distribution $p(y)$ is a probability distribution on `Y`. -/
theorem isProbDist_margY (P : JointDist X Y) : IsProbDist P.margY :=
  ⟨P.margY_nonneg, P.sum_margY⟩

/-- Each joint probability $p(x,y)$ is at most $p(y)$. -/
theorem prob_le_margY (P : JointDist X Y) (x : X) (y : Y) : P.prob x y ≤ P.margY y :=
  Finset.single_le_sum (fun x' _ ↦ P.nonneg x' y) (Finset.mem_univ x)

/-- If $p(y) = 0$, then $p(x,y) = 0$ for every $x$. -/
theorem prob_eq_zero_of_margY_eq_zero (P : JointDist X Y) {y : Y} (hy : P.margY y = 0) (x : X) :
    P.prob x y = 0 :=
  le_antisymm (hy ▸ P.prob_le_margY x y) (P.nonneg x y)

/-- The predictive conditional distribution $f^*(x)(y) = p(y|x) = p(x,y) / p(x)$. -/
noncomputable def condY (P : JointDist X Y) (x : X) (y : Y) : ℝ := P.prob x y / P.margX x

/-- Unfolding formula for `JointDist.condY`. -/
theorem condY_def (P : JointDist X Y) (x : X) (y : Y) :
    P.condY x y = P.prob x y / P.margX x := by rfl

/-- The conditional probability $p(y|x)$ is non-negative. -/
theorem condY_nonneg (P : JointDist X Y) (x : X) (y : Y) : 0 ≤ P.condY x y :=
  div_nonneg (P.nonneg x y) (P.margX_nonneg x)

/-- Whenever $p(x) > 0$, $p(\cdot | x)$ sums to `1`. -/
theorem sum_condY (P : JointDist X Y) {x : X} (hx : 0 < P.margX x) :
    ∑ y : Y, P.condY x y = 1 := by
  simp only [condY_def, ← sum_div]; exact div_self (ne_of_gt hx)

/-- Whenever $p(x) > 0$, $p(\cdot | x)$ is a probability distribution on `Y`. -/
theorem isProbDist_condY (P : JointDist X Y) {x : X} (hx : 0 < P.margX x) :
    IsProbDist (P.condY x) :=
  ⟨P.condY_nonneg x, P.sum_condY hx⟩

@[simp, grind =]
theorem margX_mul_condY (P : JointDist X Y) (x : X) (y : Y) :
    P.margX x * P.condY x y = P.prob x y := by
  rw [condY_def]
  by_cases hx : P.margX x = 0
  · rw [hx, zero_mul, P.prob_eq_zero_of_margX_eq_zero hx y]
  · exact mul_div_cancel₀ (P.prob x y) hx

/-- The inverse conditional distribution $p(x|y) = p(x,y) / p(y)$. -/
noncomputable def condX (P : JointDist X Y) (y : Y) (x : X) : ℝ := P.prob x y / P.margY y

/-- Unfolding formula for `JointDist.condX`. -/
theorem condX_def (P : JointDist X Y) (y : Y) (x : X) :
    P.condX y x = P.prob x y / P.margY y := by rfl

/-- The conditional probability $p(x|y)$ is non-negative. -/
theorem condX_nonneg (P : JointDist X Y) (y : Y) (x : X) : 0 ≤ P.condX y x :=
  div_nonneg (P.nonneg x y) (P.margY_nonneg y)

/-- Whenever $p(y) > 0$, $p(\cdot | y)$ sums to `1`. -/
theorem sum_condX (P : JointDist X Y) {y : Y} (hy : 0 < P.margY y) :
    ∑ x : X, P.condX y x = 1 := by
  simp only [condX_def, ← sum_div]; exact div_self (ne_of_gt hy)

/-- Whenever $p(y) > 0$, $p(\cdot | y)$ is a probability distribution on `X`. -/
theorem isProbDist_condX (P : JointDist X Y) {y : Y} (hy : 0 < P.margY y) :
    IsProbDist (P.condX y) :=
  ⟨P.condX_nonneg y, P.sum_condX hy⟩

@[simp, grind =]
theorem margY_mul_condX (P : JointDist X Y) (y : Y) (x : X) :
    P.margY y * P.condX y x = P.prob x y := by
  rw [condX_def]
  by_cases hy : P.margY y = 0
  · rw [hy, zero_mul, P.prob_eq_zero_of_margY_eq_zero hy x]
  · exact mul_div_cancel₀ (P.prob x y) hy

/-- The three-way joint distribution $p(x,y,w) = p(x,y) p(w|x)$. -/
def jointXYW (P : JointDist X Y) (E : Encoder X W) (x : X) (y : Y) (w : W) : ℝ :=
  P.prob x y * E.cond x w

/-- Unfolding formula for `JointDist.jointXYW`. -/
theorem jointXYW_def (P : JointDist X Y) (E : Encoder X W) (x : X) (y : Y) (w : W) :
    P.jointXYW E x y w = P.prob x y * E.cond x w := by rfl

/-- The three-way joint probability $p(x,y,w)$ is non-negative. -/
theorem jointXYW_nonneg (P : JointDist X Y) (E : Encoder X W) (x : X) (y : Y) (w : W) :
    0 ≤ P.jointXYW E x y w :=
  mul_nonneg (P.nonneg x y) (E.nonneg x w)

/-- The input-latent joint distribution $p(x,w) = p(x) p(w|x)$. -/
def jointXW (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W) : ℝ :=
  P.margX x * E.cond x w

/-- Unfolding formula for `JointDist.jointXW`. -/
theorem jointXW_def (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W) :
    P.jointXW E x w = P.margX x * E.cond x w := by rfl

/-- The joint probability $p(x,w)$ is non-negative. -/
theorem jointXW_nonneg (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W) :
    0 ≤ P.jointXW E x w :=
  mul_nonneg (P.margX_nonneg x) (E.nonneg x w)

@[simp, grind =]
theorem sum_jointXW_right (P : JointDist X Y) (E : Encoder X W) (x : X) :
    ∑ w : W, P.jointXW E x w = P.margX x := by
  simp only [jointXW_def, ← Finset.mul_sum, E.sum_eq_one, mul_one]

/-- The latent-target joint distribution $p(w,y) = \sum_x p(x,y) p(w|x)$. -/
def jointWY (P : JointDist X Y) (E : Encoder X W) (w : W) (y : Y) : ℝ :=
  ∑ x : X, P.prob x y * E.cond x w

/-- Unfolding formula for `JointDist.jointWY`. -/
theorem jointWY_def (P : JointDist X Y) (E : Encoder X W) (w : W) (y : Y) :
    P.jointWY E w y = ∑ x : X, P.prob x y * E.cond x w := by rfl

/-- The joint probability $p(w,y)$ is non-negative. -/
theorem jointWY_nonneg (P : JointDist X Y) (E : Encoder X W) (w : W) (y : Y) :
    0 ≤ P.jointWY E w y :=
  Finset.sum_nonneg (fun x _ ↦ mul_nonneg (P.nonneg x y) (E.nonneg x w))

/-- The latent marginal distribution $p(w) = \sum_x p(x) p(w|x)$. -/
def margW (P : JointDist X Y) (E : Encoder X W) (w : W) : ℝ :=
  ∑ x : X, P.margX x * E.cond x w

/-- Unfolding formula for `JointDist.margW`. -/
theorem margW_def (P : JointDist X Y) (E : Encoder X W) (w : W) :
    P.margW E w = ∑ x : X, P.margX x * E.cond x w := by rfl

/-- The latent marginal probability $p(w)$ is non-negative. -/
theorem margW_nonneg (P : JointDist X Y) (E : Encoder X W) (w : W) :
    0 ≤ P.margW E w :=
  Finset.sum_nonneg (fun x _ ↦ mul_nonneg (P.margX_nonneg x) (E.nonneg x w))

@[simp, grind =]
theorem sum_margW (P : JointDist X Y) (E : Encoder X W) :
    ∑ w : W, P.margW E w = 1 := by
  simp only [margW_def]; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, E.sum_eq_one, mul_one]; exact P.sum_margX

/-- The latent marginal $p(w)$ is a probability distribution on `W`. -/
theorem isProbDist_margW (P : JointDist X Y) (E : Encoder X W) : IsProbDist (P.margW E) :=
  ⟨P.margW_nonneg E, P.sum_margW E⟩

@[simp]
theorem sum_jointXW_left (P : JointDist X Y) (E : Encoder X W) (w : W) :
    ∑ x : X, P.jointXW E x w = P.margW E w := by rfl

/-- Each input-latent joint mass $p(x,w)$ is at most $p(w)$. -/
theorem jointXW_le_margW (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W) :
    P.jointXW E x w ≤ P.margW E w :=
  Finset.single_le_sum (fun x' _ ↦ P.jointXW_nonneg E x' w) (Finset.mem_univ x)

/-- If $p(w) = 0$, then $p(x,w) = 0$ for every $x$. -/
theorem jointXW_eq_zero_of_margW_eq_zero (P : JointDist X Y) (E : Encoder X W) {w : W}
    (hw : P.margW E w = 0) (x : X) : P.jointXW E x w = 0 :=
  le_antisymm (hw ▸ P.jointXW_le_margW E x w) (P.jointXW_nonneg E x w)

@[simp, grind =]
theorem sum_jointWY_eq_margW (P : JointDist X Y) (E : Encoder X W) (w : W) :
    ∑ y : Y, P.jointWY E w y = P.margW E w := by
  simp only [jointWY_def, margW_def, margX_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_); rw [← Finset.sum_mul]

@[simp]
theorem sum_jointWY_left_eq_margY (P : JointDist X Y) (E : Encoder X W) (y : Y) :
    ∑ w : W, P.jointWY E w y = P.margY y := by
  simp only [jointWY_def, margY_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [← Finset.mul_sum, E.sum_eq_one, mul_one]

/-- Each latent-target joint mass $p(w,y)$ is at most $p(w)$. -/
theorem jointWY_le_margW (P : JointDist X Y) (E : Encoder X W) (w : W) (y : Y) :
    P.jointWY E w y ≤ P.margW E w := by
  rw [← P.sum_jointWY_eq_margW E w]
  exact Finset.single_le_sum (fun y' _ ↦ P.jointWY_nonneg E w y') (Finset.mem_univ y)

/-- Each latent-target joint mass $p(w,y)$ is at most $p(y)$. -/
theorem jointWY_le_margY (P : JointDist X Y) (E : Encoder X W) (w : W) (y : Y) :
    P.jointWY E w y ≤ P.margY y := by
  rw [← P.sum_jointWY_left_eq_margY E y]
  exact Finset.single_le_sum (fun w' _ ↦ P.jointWY_nonneg E w' y) (Finset.mem_univ w)

/-- If $p(x,y) > 0$ and $p(w|x) > 0$, then $p(w,y) > 0$. -/
theorem jointWY_pos_of_prob_pos_of_cond_pos (P : JointDist X Y) (E : Encoder X W)
    {x : X} {y : Y} {w : W} (hprob : 0 < P.prob x y) (hcond : 0 < E.cond x w) :
    0 < P.jointWY E w y := by
  have hle : P.prob x y * E.cond x w ≤ P.jointWY E w y :=
    Finset.single_le_sum (fun x' _ ↦ mul_nonneg (P.nonneg x' y) (E.nonneg x' w))
      (Finset.mem_univ x)
  exact lt_of_lt_of_le (mul_pos hprob hcond) hle

/-- If $p(w) = 0$, then $p(w,y) = 0$ for every $y$. -/
theorem jointWY_eq_zero_of_margW_eq_zero (P : JointDist X Y) (E : Encoder X W) {w : W}
    (hw : P.margW E w = 0) (y : Y) : P.jointWY E w y = 0 :=
  le_antisymm (hw ▸ P.jointWY_le_margW E w y) (P.jointWY_nonneg E w y)

/-- If $p(y) = 0$, then $p(w,y) = 0$ for every $w$. -/
theorem jointWY_eq_zero_of_margY_eq_zero (P : JointDist X Y) (E : Encoder X W) {y : Y}
    (hy : P.margY y = 0) (w : W) : P.jointWY E w y = 0 :=
  le_antisymm (hy ▸ P.jointWY_le_margY E w y) (P.jointWY_nonneg E w y)

/-- The self-consistent Bayes decoder $p(y|w) = p(w,y) / p(w)$. -/
noncomputable def decoder (P : JointDist X Y) (E : Encoder X W) (w : W) (y : Y) : ℝ :=
  P.jointWY E w y / P.margW E w

/-- Unfolding formula for `JointDist.decoder`. -/
theorem decoder_def (P : JointDist X Y) (E : Encoder X W) (w : W) (y : Y) :
    P.decoder E w y = P.jointWY E w y / P.margW E w := by rfl

/-- The decoder probability $p(y|w)$ is non-negative. -/
theorem decoder_nonneg (P : JointDist X Y) (E : Encoder X W) (w : W) (y : Y) :
    0 ≤ P.decoder E w y :=
  div_nonneg (P.jointWY_nonneg E w y) (P.margW_nonneg E w)

/-- Whenever $p(w) > 0$, the decoder distribution $p(\cdot | w)$ sums to `1`. -/
theorem sum_decoder (P : JointDist X Y) (E : Encoder X W) {w : W} (hw : 0 < P.margW E w) :
    ∑ y : Y, P.decoder E w y = 1 := by
  simp only [decoder_def, ← sum_div, P.sum_jointWY_eq_margW]; exact div_self (ne_of_gt hw)

/-- Whenever $p(w) > 0$, $p(\cdot | w)$ is a probability distribution on `Y`. -/
theorem isProbDist_decoder (P : JointDist X Y) (E : Encoder X W) {w : W} (hw : 0 < P.margW E w) :
    IsProbDist (P.decoder E w) :=
  ⟨P.decoder_nonneg E w, P.sum_decoder E hw⟩

@[simp, grind =]
theorem margW_mul_decoder (P : JointDist X Y) (E : Encoder X W) (w : W) (y : Y) :
    P.margW E w * P.decoder E w y = P.jointWY E w y := by
  rw [decoder_def]
  by_cases hw : P.margW E w = 0
  · rw [hw, zero_mul, P.jointWY_eq_zero_of_margW_eq_zero E hw y]
  · exact mul_div_cancel₀ (P.jointWY E w y) hw

/-- The posterior input distribution $p(x|w) = p(x,w) / p(w)$ given a latent value `w`. -/
noncomputable def posteriorX (P : JointDist X Y) (E : Encoder X W) (w : W) (x : X) : ℝ :=
  P.jointXW E x w / P.margW E w

/-- Unfolding formula for `JointDist.posteriorX`. -/
theorem posteriorX_def (P : JointDist X Y) (E : Encoder X W) (w : W) (x : X) :
    P.posteriorX E w x = P.jointXW E x w / P.margW E w := by rfl

/-- The posterior probability $p(x|w)$ is non-negative. -/
theorem posteriorX_nonneg (P : JointDist X Y) (E : Encoder X W) (w : W) (x : X) :
    0 ≤ P.posteriorX E w x :=
  div_nonneg (P.jointXW_nonneg E x w) (P.margW_nonneg E w)

/-- Whenever $p(w) > 0$, the posterior distribution $p(\cdot | w)$ sums to `1`. -/
theorem sum_posteriorX (P : JointDist X Y) (E : Encoder X W) {w : W} (hw : 0 < P.margW E w) :
    ∑ x : X, P.posteriorX E w x = 1 := by
  simp only [posteriorX_def, ← sum_div, P.sum_jointXW_left]; exact div_self (ne_of_gt hw)

/-- Whenever $p(w) > 0$, $p(\cdot | w)$ is a probability distribution on `X`. -/
theorem isProbDist_posteriorX (P : JointDist X Y) (E : Encoder X W) {w : W}
    (hw : 0 < P.margW E w) : IsProbDist (P.posteriorX E w) :=
  ⟨P.posteriorX_nonneg E w, P.sum_posteriorX E hw⟩

@[simp, grind =]
theorem margW_mul_posteriorX (P : JointDist X Y) (E : Encoder X W) (w : W) (x : X) :
    P.margW E w * P.posteriorX E w x = P.jointXW E x w := by
  rw [posteriorX_def]
  by_cases hw : P.margW E w = 0
  · rw [hw, zero_mul, P.jointXW_eq_zero_of_margW_eq_zero E hw x]
  · exact mul_div_cancel₀ (P.jointXW E x w) hw

/-- The class-conditional latent distribution $p(w|y) = p(w,y) / p(y)$. -/
noncomputable def classCondW (P : JointDist X Y) (E : Encoder X W) (y : Y) (w : W) : ℝ :=
  P.jointWY E w y / P.margY y

/-- Unfolding formula for `JointDist.classCondW`. -/
theorem classCondW_def (P : JointDist X Y) (E : Encoder X W) (y : Y) (w : W) :
    P.classCondW E y w = P.jointWY E w y / P.margY y := by rfl

/-- The class-conditional probability $p(w|y)$ is non-negative. -/
theorem classCondW_nonneg (P : JointDist X Y) (E : Encoder X W) (y : Y) (w : W) :
    0 ≤ P.classCondW E y w :=
  div_nonneg (P.jointWY_nonneg E w y) (P.margY_nonneg y)

/-- Whenever $p(y) > 0$, the class-conditional distribution $p(\cdot | y)$ sums to `1`. -/
theorem sum_classCondW (P : JointDist X Y) (E : Encoder X W) {y : Y} (hy : 0 < P.margY y) :
    ∑ w : W, P.classCondW E y w = 1 := by
  simp only [classCondW_def, ← sum_div, P.sum_jointWY_left_eq_margY]; exact div_self (ne_of_gt hy)

/-- Whenever $p(y) > 0$, $p(\cdot | y)$ is a probability distribution on `W`. -/
theorem isProbDist_classCondW (P : JointDist X Y) (E : Encoder X W) {y : Y}
    (hy : 0 < P.margY y) : IsProbDist (P.classCondW E y) :=
  ⟨P.classCondW_nonneg E y, P.sum_classCondW E hy⟩

@[simp, grind =]
theorem margY_mul_classCondW (P : JointDist X Y) (E : Encoder X W) (y : Y) (w : W) :
    P.margY y * P.classCondW E y w = P.jointWY E w y := by
  rw [classCondW_def]
  by_cases hy : P.margY y = 0
  · rw [hy, zero_mul, P.jointWY_eq_zero_of_margY_eq_zero E hy w]
  · exact mul_div_cancel₀ (P.jointWY E w y) hy

/-- Exact marginalization $p(y|w) = \sum_x p(x|w) p(y|x)$. -/
theorem decoder_eq_sum_posteriorX_mul_condY (P : JointDist X Y) (E : Encoder X W)
    (w : W) (y : Y) :
    P.decoder E w y = ∑ x : X, P.posteriorX E w x * P.condY x y := by
  rw [decoder_def, jointWY_def, sum_div]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [posteriorX_def, jointXW_def, div_mul_eq_mul_div]
  have hmul : P.margX x * E.cond x w * P.condY x y = P.prob x y * E.cond x w := by
    calc P.margX x * E.cond x w * P.condY x y
        = (P.margX x * P.condY x y) * E.cond x w := by ring
      _ = P.prob x y * E.cond x w := by rw [P.margX_mul_condY]
  rw [hmul]

/-- The input entropy $H(X) = H(p(X))$. -/
noncomputable def entropyX (P : JointDist X Y) : ℝ := shannonEntVec P.margX

/-- Unfolding formula for `JointDist.entropyX`. -/
theorem entropyX_def (P : JointDist X Y) : P.entropyX = shannonEntVec P.margX := by rfl

/-- The input entropy $H(X)$ is non-negative. -/
theorem entropyX_nonneg (P : JointDist X Y) : 0 ≤ P.entropyX :=
  shannonEntVec_nonneg P.isProbDist_margX

/-- The target entropy $H(Y) = H(p(Y))$. -/
noncomputable def entropyY (P : JointDist X Y) : ℝ := shannonEntVec P.margY

/-- Unfolding formula for `JointDist.entropyY`. -/
theorem entropyY_def (P : JointDist X Y) : P.entropyY = shannonEntVec P.margY := by rfl

/-- The target entropy $H(Y)$ is non-negative. -/
theorem entropyY_nonneg (P : JointDist X Y) : 0 ≤ P.entropyY :=
  shannonEntVec_nonneg P.isProbDist_margY

/-- The conditional entropy $H(Y|X) = -\sum_{x,y} p(x,y) \log p(y|x)$. -/
noncomputable def condEntropyYX (P : JointDist X Y) : ℝ :=
  -∑ x : X, ∑ y : Y, P.prob x y * Real.log (P.condY x y)

/-- Unfolding formula for `JointDist.condEntropyYX`. -/
theorem condEntropyYX_def (P : JointDist X Y) :
    P.condEntropyYX = -∑ x : X, ∑ y : Y, P.prob x y * Real.log (P.condY x y) := by rfl

/-- The conditional entropy $H(Y|X)$ is non-negative. -/
theorem condEntropyYX_nonneg (P : JointDist X Y) : 0 ≤ P.condEntropyYX := by
  rw [condEntropyYX_def, neg_nonneg]
  refine Finset.sum_nonpos (fun x _ ↦ Finset.sum_nonpos (fun y _ ↦ ?_))
  exact mul_nonpos_of_nonneg_of_nonpos (P.nonneg x y)
    (Real.log_nonpos (P.condY_nonneg x y)
      (div_le_one_of_le₀ (P.prob_le_margX x y) (P.margX_nonneg x)))

/-- The mutual information $I(X;Y) = H(Y) - H(Y|X)$. -/
noncomputable def mutualInfoXY (P : JointDist X Y) : ℝ := P.entropyY - P.condEntropyYX

/-- Unfolding formula for `JointDist.mutualInfoXY`. -/
theorem mutualInfoXY_def (P : JointDist X Y) :
    P.mutualInfoXY = P.entropyY - P.condEntropyYX := by rfl

/-- The marginal latent entropy $H(W) = H(p(W))$. -/
noncomputable def entropyW (P : JointDist X Y) (E : Encoder X W) : ℝ :=
  shannonEntVec (P.margW E)

/-- Unfolding formula for `JointDist.entropyW`. -/
theorem entropyW_def (P : JointDist X Y) (E : Encoder X W) :
    P.entropyW E = shannonEntVec (P.margW E) := by rfl

/-- The marginal latent entropy $H(W)$ is non-negative. -/
theorem entropyW_nonneg (P : JointDist X Y) (E : Encoder X W) : 0 ≤ P.entropyW E :=
  shannonEntVec_nonneg (P.isProbDist_margW E)

/-- The conditional latent entropy $H(W|X) = -\sum_{x,w} p(x,w) \log p(w|x)$. -/
noncomputable def condEntropyWX (P : JointDist X Y) (E : Encoder X W) : ℝ :=
  -∑ x : X, ∑ w : W, P.jointXW E x w * Real.log (E.cond x w)

/-- Unfolding formula for `JointDist.condEntropyWX`. -/
theorem condEntropyWX_def (P : JointDist X Y) (E : Encoder X W) :
    P.condEntropyWX E = -∑ x : X, ∑ w : W, P.jointXW E x w * Real.log (E.cond x w) := by rfl

/-- The conditional latent entropy $H(W|X)$ is non-negative. -/
theorem condEntropyWX_nonneg (P : JointDist X Y) (E : Encoder X W) : 0 ≤ P.condEntropyWX E := by
  rw [condEntropyWX_def, neg_nonneg]
  refine Finset.sum_nonpos (fun x _ ↦ Finset.sum_nonpos (fun w _ ↦ ?_))
  exact mul_nonpos_of_nonneg_of_nonpos (P.jointXW_nonneg E x w)
    (Real.log_nonpos (E.nonneg x w) (E.cond_le_one x w))

/-- The conditional target entropy $H(Y|W) = -\sum_{w,y} p(w,y) \log p(y|w)$. -/
noncomputable def condEntropyYW (P : JointDist X Y) (E : Encoder X W) : ℝ :=
  -∑ w : W, ∑ y : Y, P.jointWY E w y * Real.log (P.decoder E w y)

/-- Unfolding formula for `JointDist.condEntropyYW`. -/
theorem condEntropyYW_def (P : JointDist X Y) (E : Encoder X W) :
    P.condEntropyYW E = -∑ w : W, ∑ y : Y, P.jointWY E w y * Real.log (P.decoder E w y) := by rfl

/-- The conditional target entropy $H(Y|W)$ is non-negative. -/
theorem condEntropyYW_nonneg (P : JointDist X Y) (E : Encoder X W) : 0 ≤ P.condEntropyYW E := by
  rw [condEntropyYW_def, neg_nonneg]
  refine Finset.sum_nonpos (fun w _ ↦ Finset.sum_nonpos (fun y _ ↦ ?_))
  exact mul_nonpos_of_nonneg_of_nonpos (P.jointWY_nonneg E w y)
    (Real.log_nonpos (P.decoder_nonneg E w y)
      (div_le_one_of_le₀ (P.jointWY_le_margW E w y) (P.margW_nonneg E w)))

/-- The class-conditional latent entropy $H(W|Y) = -\sum_{y,w} p(w,y) \log p(w|y)$. -/
noncomputable def condEntropyWY (P : JointDist X Y) (E : Encoder X W) : ℝ :=
  -∑ y : Y, ∑ w : W, P.jointWY E w y * Real.log (P.classCondW E y w)

/-- Unfolding formula for `JointDist.condEntropyWY`. -/
theorem condEntropyWY_def (P : JointDist X Y) (E : Encoder X W) :
    P.condEntropyWY E =
      -∑ y : Y, ∑ w : W, P.jointWY E w y * Real.log (P.classCondW E y w) := by rfl

/-- The class-conditional latent entropy $H(W|Y)$ is non-negative. -/
theorem condEntropyWY_nonneg (P : JointDist X Y) (E : Encoder X W) : 0 ≤ P.condEntropyWY E := by
  rw [condEntropyWY_def, neg_nonneg]
  refine Finset.sum_nonpos (fun y _ ↦ Finset.sum_nonpos (fun w _ ↦ ?_))
  exact mul_nonpos_of_nonneg_of_nonpos (P.jointWY_nonneg E w y)
    (Real.log_nonpos (P.classCondW_nonneg E y w)
      (div_le_one_of_le₀ (P.jointWY_le_margY E w y) (P.margY_nonneg y)))

/-- The encoding rate $R = I(X;W) = H(W) - H(W|X)$. -/
noncomputable def rate (P : JointDist X Y) (E : Encoder X W) : ℝ :=
  P.entropyW E - P.condEntropyWX E

/-- Unfolding formula for `JointDist.rate`. -/
theorem rate_def (P : JointDist X Y) (E : Encoder X W) :
    P.rate E = P.entropyW E - P.condEntropyWX E := by rfl

/-- The predictive information $\Delta = I(W;Y) = H(Y) - H(Y|W)$. -/
noncomputable def predInfo (P : JointDist X Y) (E : Encoder X W) : ℝ :=
  P.entropyY - P.condEntropyYW E

/-- Unfolding formula for `JointDist.predInfo`. -/
theorem predInfo_def (P : JointDist X Y) (E : Encoder X W) :
    P.predInfo E = P.entropyY - P.condEntropyYW E := by rfl

/-- The residual predictive information $I(X;Y|W) = H(Y|W) - H(Y|X)$ under $Y - X - W$. -/
noncomputable def condMutualInfoXYgivenW (P : JointDist X Y) (E : Encoder X W) : ℝ :=
  P.condEntropyYW E - P.condEntropyYX

/-- Unfolding formula for `JointDist.condMutualInfoXYgivenW`. -/
theorem condMutualInfoXYgivenW_def (P : JointDist X Y) (E : Encoder X W) :
    P.condMutualInfoXYgivenW E = P.condEntropyYW E - P.condEntropyYX := by rfl

/-- The conditional encoding rate $I(X;W|Y) = H(W|Y) - H(W|X)$ given the target $Y$. -/
noncomputable def condRateXWgivenY (P : JointDist X Y) (E : Encoder X W) : ℝ :=
  P.condEntropyWY E - P.condEntropyWX E

/-- Unfolding formula for `JointDist.condRateXWgivenY`. -/
theorem condRateXWgivenY_def (P : JointDist X Y) (E : Encoder X W) :
    P.condRateXWgivenY E = P.condEntropyWY E - P.condEntropyWX E := by rfl

/-- The pointwise KL distortion $d(x,w) = D_{\mathrm{KL}}(p(Y|x) \| p(Y|w))$. -/
noncomputable def klDistortion (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W) : ℝ :=
  discreteKLDiv (P.condY x) (P.decoder E w)

/-- Unfolding formula for `JointDist.klDistortion`. -/
theorem klDistortion_def (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W) :
    P.klDistortion E x w = discreteKLDiv (P.condY x) (P.decoder E w) := by rfl

/-- The extended-real pointwise KL distortion $d(x,w) \in [0, \infty]$. -/
noncomputable def eklDistortion (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W) : ℝ≥0∞ :=
  eklDivVec (P.condY x) (P.decoder E w)

/-- Unfolding formula for `JointDist.eklDistortion`. -/
theorem eklDistortion_def (P : JointDist X Y) (E : Encoder X W) (x : X) (w : W) :
    P.eklDistortion E x w = eklDivVec (P.condY x) (P.decoder E w) := by rfl

/-- The expected KL distortion $\mathbb{E}[d(X,W)] = \sum_{x,w} p(x,w) d(x,w)$. -/
noncomputable def expectedDistortion (P : JointDist X Y) (E : Encoder X W) : ℝ :=
  ∑ x : X, ∑ w : W, P.jointXW E x w * P.klDistortion E x w

/-- Unfolding formula for `JointDist.expectedDistortion`. -/
theorem expectedDistortion_def (P : JointDist X Y) (E : Encoder X W) :
    P.expectedDistortion E = ∑ x : X, ∑ w : W, P.jointXW E x w * P.klDistortion E x w := by rfl

/-- The explicit Information Bottleneck Lagrangian. -/
noncomputable def ibLagrangian (P : JointDist X Y) (E : Encoder X W) (β ε : ℝ)
    (lam : X → ℝ) : ℝ :=
  P.rate E + β * (P.condMutualInfoXYgivenW E - ε) +
    ∑ x : X, lam x * (∑ w : W, E.cond x w - 1)

/-- Unfolding formula for `JointDist.ibLagrangian`. -/
theorem ibLagrangian_def (P : JointDist X Y) (E : Encoder X W) (β ε : ℝ) (lam : X → ℝ) :
    P.ibLagrangian E β ε lam =
      P.rate E + β * (P.condMutualInfoXYgivenW E - ε) +
        ∑ x : X, lam x * (∑ w : W, E.cond x w - 1) := by rfl

/-- The rate-distortion Lagrangian $\mathcal{L} = I(X;W) + \beta \mathbb{E}[d(X,W)]$. -/
noncomputable def rdLagrangian (P : JointDist X Y) (E : Encoder X W) (β : ℝ) : ℝ :=
  P.rate E + β * P.expectedDistortion E

/-- Unfolding formula for `JointDist.rdLagrangian`. -/
theorem rdLagrangian_def (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.rdLagrangian E β = P.rate E + β * P.expectedDistortion E := by rfl

/-- Alphabet-free rate-distortion function $R(\varepsilon)$ over all finite latent alphabets. -/
noncomputable def rateDistortionFun (P : JointDist X Y) (ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)),
    P.condMutualInfoXYgivenW E ≤ ε ∧ P.rate E = r}

/-- Unfolding formula for `JointDist.rateDistortionFun`. -/
theorem rateDistortionFun_def (P : JointDist X Y) (ε : ℝ) :
    P.rateDistortionFun ε =
      sInf {r : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)),
        P.condMutualInfoXYgivenW E ≤ ε ∧ P.rate E = r} := by rfl

/-- Alphabet-free Information Bottleneck curve $\Delta^*(R)$ over all finite latent alphabets. -/
noncomputable def ibCurveFun (P : JointDist X Y) (R : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)), P.rate E ≤ R ∧ P.predInfo E = d}

/-- Unfolding formula for `JointDist.ibCurveFun`. -/
theorem ibCurveFun_def (P : JointDist X Y) (R : ℝ) :
    P.ibCurveFun R =
      sSup {d : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)), P.rate E ≤ R ∧ P.predInfo E = d} := by rfl

/-- Alphabet-free minimum distortion function $\varepsilon^*(R)$ over all finite alphabets. -/
noncomputable def minDistortionFun (P : JointDist X Y) (R : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)),
    P.rate E ≤ R ∧ P.condMutualInfoXYgivenW E = e}

/-- Unfolding formula for `JointDist.minDistortionFun`. -/
theorem minDistortionFun_def (P : JointDist X Y) (R : ℝ) :
    P.minDistortionFun R =
      sInf {e : ℝ | ∃ (m : ℕ) (E : Encoder X (Fin m)),
        P.rate E ≤ R ∧ P.condMutualInfoXYgivenW E = e} := by rfl

/-- Gibbs partition function $Z(x, \beta) = \sum_w q(w) \exp(-\beta d(x,w))$. -/
noncomputable def gibbsPartitionOf (P : JointDist X Y) (q : W → ℝ) (dec : W → Y → ℝ)
    (β : ℝ) (x : X) : ℝ :=
  ∑ w : W, q w * gibbsWeight β (eklDivVec (P.condY x) (dec w))

/-- Unfolding formula for `JointDist.gibbsPartitionOf`. -/
theorem gibbsPartitionOf_def (P : JointDist X Y) (q : W → ℝ) (dec : W → Y → ℝ)
    (β : ℝ) (x : X) :
    P.gibbsPartitionOf q dec β x =
      ∑ w : W, q w * gibbsWeight β (eklDivVec (P.condY x) (dec w)) := by rfl

/-- The Gibbs partition function is non-negative whenever `q` is non-negative. -/
theorem gibbsPartitionOf_nonneg (P : JointDist X Y) {q : W → ℝ} (hq : ∀ w, 0 ≤ q w)
    (dec : W → Y → ℝ) (β : ℝ) (x : X) : 0 ≤ P.gibbsPartitionOf q dec β x :=
  Finset.sum_nonneg (fun w _ ↦ mul_nonneg (hq w) (gibbsWeight_nonneg β _))

/-- If there exists `w₀` with `0 < q w₀` and finite KL distortion from `P.condY x` to `dec w₀`,
then `P.gibbsPartitionOf q dec β x` is strictly positive. -/
theorem gibbsPartitionOf_pos_of_exists (P : JointDist X Y) {q : W → ℝ} (hq : ∀ w, 0 ≤ q w)
    (dec : W → Y → ℝ) (β : ℝ) (x : X)
    (hex : ∃ w₀ : W, 0 < q w₀ ∧ eklDivVec (P.condY x) (dec w₀) ≠ ⊤) :
    0 < P.gibbsPartitionOf q dec β x := by
  obtain ⟨w₀, hqw₀, hfin⟩ := hex
  rw [gibbsPartitionOf_def]
  have hterm : 0 < q w₀ * gibbsWeight β (eklDivVec (P.condY x) (dec w₀)) :=
    mul_pos hqw₀ (gibbsWeight_pos_of_ne_top β hfin)
  have hle : q w₀ * gibbsWeight β (eklDivVec (P.condY x) (dec w₀)) ≤
      ∑ w : W, q w * gibbsWeight β (eklDivVec (P.condY x) (dec w)) :=
    Finset.single_le_sum (f := fun w ↦ q w * gibbsWeight β (eklDivVec (P.condY x) (dec w)))
      (fun w _ ↦ mul_nonneg (hq w) (gibbsWeight_nonneg β _)) (Finset.mem_univ w₀)
  exact lt_of_lt_of_le hterm hle

/-- Gibbs conditional distribution for marginal `q` and decoder `dec`, falling back to `q` when
the partition function vanishes. -/
noncomputable def gibbsCondOf (P : JointDist X Y) (q : W → ℝ) (dec : W → Y → ℝ)
    (β : ℝ) (x : X) (w : W) : ℝ :=
  if P.gibbsPartitionOf q dec β x = 0 then q w
  else q w * gibbsWeight β (eklDivVec (P.condY x) (dec w)) / P.gibbsPartitionOf q dec β x

/-- Unfolding formula for `JointDist.gibbsCondOf`. -/
theorem gibbsCondOf_def (P : JointDist X Y) (q : W → ℝ) (dec : W → Y → ℝ)
    (β : ℝ) (x : X) (w : W) :
    P.gibbsCondOf q dec β x w =
      if P.gibbsPartitionOf q dec β x = 0 then q w
      else q w * gibbsWeight β (eklDivVec (P.condY x) (dec w)) /
        P.gibbsPartitionOf q dec β x := by rfl

/-- When the partition function is positive, `gibbsCondOf` takes the standard Gibbs ratio form. -/
theorem gibbsCondOf_of_pos (P : JointDist X Y) (q : W → ℝ) (dec : W → Y → ℝ)
    (β : ℝ) (x : X) (w : W) (hz : 0 < P.gibbsPartitionOf q dec β x) :
    P.gibbsCondOf q dec β x w =
      q w * gibbsWeight β (eklDivVec (P.condY x) (dec w)) / P.gibbsPartitionOf q dec β x := by
  rw [gibbsCondOf_def, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hz)]

/-- `gibbsCondOf` is non-negative for any probability distribution `q`. -/
theorem gibbsCondOf_nonneg (P : JointDist X Y) {q : W → ℝ} (hq : IsProbDist q)
    (dec : W → Y → ℝ) (β : ℝ) (x : X) (w : W) : 0 ≤ P.gibbsCondOf q dec β x w := by
  rw [gibbsCondOf_def]
  split_ifs with hz
  · exact hq.nonneg w
  · exact div_nonneg (mul_nonneg (hq.nonneg w) (gibbsWeight_nonneg β _))
      (P.gibbsPartitionOf_nonneg hq.nonneg dec β x)

/-- For every input `x`, `gibbsCondOf` sums to `1` over `W`. -/
theorem sum_gibbsCondOf (P : JointDist X Y) {q : W → ℝ} (hq : IsProbDist q)
    (dec : W → Y → ℝ) (β : ℝ) (x : X) : ∑ w : W, P.gibbsCondOf q dec β x w = 1 := by
  by_cases hz : P.gibbsPartitionOf q dec β x = 0
  · simp only [gibbsCondOf_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    exact hq.sum_eq_one
  · simp only [gibbsCondOf_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz, ← sum_div,
      ← gibbsPartitionOf_def]
    exact div_self hz

/-- For every input `x`, `gibbsCondOf` is a probability distribution on `W`. -/
theorem isProbDist_gibbsCondOf (P : JointDist X Y) {q : W → ℝ} (hq : IsProbDist q)
    (dec : W → Y → ℝ) (β : ℝ) (x : X) : IsProbDist (P.gibbsCondOf q dec β x) :=
  ⟨P.gibbsCondOf_nonneg hq dec β x, P.sum_gibbsCondOf hq dec β x⟩

/-- The bundled Gibbs encoder for fixed `q` and `dec`. -/
noncomputable def gibbsEncoderOf (P : JointDist X Y) (q : W → ℝ) (hq : IsProbDist q)
    (dec : W → Y → ℝ) (β : ℝ) : Encoder X W where
  cond := P.gibbsCondOf q dec β
  nonneg := P.gibbsCondOf_nonneg hq dec β
  sum_eq_one := P.sum_gibbsCondOf hq dec β

/-- Unfolding formula for `JointDist.gibbsEncoderOf`. -/
theorem gibbsEncoderOf_def (P : JointDist X Y) (q : W → ℝ) (hq : IsProbDist q)
    (dec : W → Y → ℝ) (β : ℝ) :
    P.gibbsEncoderOf q hq dec β =
      ⟨P.gibbsCondOf q dec β, P.gibbsCondOf_nonneg hq dec β,
        P.sum_gibbsCondOf hq dec β⟩ := by rfl

@[simp, grind =]
theorem gibbsEncoderOf_cond (P : JointDist X Y) (q : W → ℝ) (hq : IsProbDist q)
    (dec : W → Y → ℝ) (β : ℝ) (x : X) (w : W) :
    (P.gibbsEncoderOf q hq dec β).cond x w = P.gibbsCondOf q dec β x w := by rfl

/-- The self-consistent Gibbs partition function $Z(x,\beta)$. -/
noncomputable def gibbsPartition (P : JointDist X Y) (E : Encoder X W) (β : ℝ) (x : X) : ℝ :=
  P.gibbsPartitionOf (P.margW E) (P.decoder E) β x

/-- Unfolding formula for `JointDist.gibbsPartition`. -/
theorem gibbsPartition_def (P : JointDist X Y) (E : Encoder X W) (β : ℝ) (x : X) :
    P.gibbsPartition E β x =
      ∑ w : W, P.margW E w * gibbsWeight β (P.eklDistortion E x w) := by rfl

/-- Whenever $p(x,w) > 0$, we have $p(x) > 0$, $p(w|x) > 0$, and $p(w) > 0$. -/
theorem margX_pos_and_cond_pos_of_jointXW_pos (P : JointDist X Y) (E : Encoder X W)
    {x : X} {w : W} (hpos : 0 < P.jointXW E x w) :
    0 < P.margX x ∧ 0 < E.cond x w ∧ 0 < P.margW E w := by
  have hmargX_pos : 0 < P.margX x := by
    by_contra! hle
    have hzero : P.margX x = 0 := le_antisymm hle (P.margX_nonneg x)
    rw [jointXW_def, hzero, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hcond_pos : 0 < E.cond x w := by
    by_contra! hle
    have hzero : E.cond x w = 0 := le_antisymm hle (E.nonneg x w)
    rw [jointXW_def, hzero, mul_zero] at hpos; exact lt_irrefl 0 hpos
  exact ⟨hmargX_pos, hcond_pos, lt_of_lt_of_le hpos (P.jointXW_le_margW E x w)⟩

/-- Whenever $p(x,w) > 0$ and $p(y|x) \neq 0$, the self-consistent decoder satisfies
$p(y|w) > 0$. -/
theorem decoder_pos_of_jointXW_pos_of_condY_ne_zero (P : JointDist X Y) (E : Encoder X W)
    {x : X} {w : W} {y : Y} (hpos : 0 < P.jointXW E x w) (hy : P.condY x y ≠ 0) :
    0 < P.decoder E w y := by
  obtain ⟨_, hcond_pos, hmargW_pos⟩ := P.margX_pos_and_cond_pos_of_jointXW_pos E hpos
  have hprob_pos : 0 < P.prob x y := by
    by_contra! hle
    have hzero : P.prob x y = 0 := le_antisymm hle (P.nonneg x y)
    exact hy (by rw [condY_def, hzero, zero_div])
  exact div_pos (P.jointWY_pos_of_prob_pos_of_cond_pos E hprob_pos hcond_pos) hmargW_pos

/-- Whenever $p(x,w) > 0$, the extended KL distortion $d(x,w)$ is finite. -/
theorem eklDistortion_ne_top_of_jointXW_pos (P : JointDist X Y) (E : Encoder X W)
    {x : X} {w : W} (hpos : 0 < P.jointXW E x w) : P.eklDistortion E x w ≠ ⊤ := by
  rw [eklDistortion_def, eklDivVec_ne_top_iff]
  exact fun _ hy ↦ P.decoder_pos_of_jointXW_pos_of_condY_ne_zero E hpos hy

/-- Whenever $p(x) > 0$, the self-consistent Gibbs partition function $Z(x,\beta)$ is positive. -/
theorem gibbsPartition_pos (P : JointDist X Y) (E : Encoder X W) (β : ℝ) {x : X}
    (hx : 0 < P.margX x) : 0 < P.gibbsPartition E β x := by
  obtain ⟨w₀, hw₀⟩ := (E.isProbDist_cond x).exists_pos
  have hj : 0 < P.jointXW E x w₀ := by rw [jointXW_def]; exact mul_pos hx hw₀
  refine P.gibbsPartitionOf_pos_of_exists (P.margW_nonneg E) (P.decoder E) β x ?_
  exact ⟨w₀, lt_of_lt_of_le hj (P.jointXW_le_margW E x w₀),
    P.eklDistortion_ne_top_of_jointXW_pos E hj⟩

/-- The self-consistent Gibbs conditional distribution. -/
noncomputable def gibbsCond (P : JointDist X Y) (E : Encoder X W) (β : ℝ) (x : X) (w : W) : ℝ :=
  P.gibbsCondOf (P.margW E) (P.decoder E) β x w

/-- Unfolding formula for `JointDist.gibbsCond`. -/
theorem gibbsCond_def (P : JointDist X Y) (E : Encoder X W) (β : ℝ) (x : X) (w : W) :
    P.gibbsCond E β x w = P.gibbsCondOf (P.margW E) (P.decoder E) β x w := by rfl

/-- Whenever $p(x) > 0$, `gibbsCond` takes the standard Gibbs ratio form. -/
theorem gibbsCond_of_margX_pos (P : JointDist X Y) (E : Encoder X W) (β : ℝ) {x : X}
    (hx : 0 < P.margX x) (w : W) :
    P.gibbsCond E β x w =
      P.margW E w * gibbsWeight β (P.eklDistortion E x w) / P.gibbsPartition E β x :=
  P.gibbsCondOf_of_pos (P.margW E) (P.decoder E) β x w (P.gibbsPartition_pos E β hx)

/-- The self-consistent Gibbs conditional probability is non-negative. -/
theorem gibbsCond_nonneg (P : JointDist X Y) (E : Encoder X W) (β : ℝ) (x : X) (w : W) :
    0 ≤ P.gibbsCond E β x w :=
  P.gibbsCondOf_nonneg (P.isProbDist_margW E) (P.decoder E) β x w

/-- For each input `x`, the self-consistent Gibbs conditional probabilities sum to `1`. -/
theorem sum_gibbsCond (P : JointDist X Y) (E : Encoder X W) (β : ℝ) (x : X) :
    ∑ w : W, P.gibbsCond E β x w = 1 :=
  P.sum_gibbsCondOf (P.isProbDist_margW E) (P.decoder E) β x

/-- For each input `x`, `gibbsCond` is a probability distribution on `W`. -/
theorem isProbDist_gibbsCond (P : JointDist X Y) (E : Encoder X W) (β : ℝ) (x : X) :
    IsProbDist (P.gibbsCond E β x) :=
  P.isProbDist_gibbsCondOf (P.isProbDist_margW E) (P.decoder E) β x

/-- The bundled self-consistent Gibbs encoder update. -/
noncomputable def gibbsEncoder (P : JointDist X Y) (E : Encoder X W) (β : ℝ) : Encoder X W :=
  P.gibbsEncoderOf (P.margW E) (P.isProbDist_margW E) (P.decoder E) β

/-- Unfolding formula for `JointDist.gibbsEncoder`. -/
theorem gibbsEncoder_def (P : JointDist X Y) (E : Encoder X W) (β : ℝ) :
    P.gibbsEncoder E β =
      P.gibbsEncoderOf (P.margW E) (P.isProbDist_margW E) (P.decoder E) β := by rfl

@[simp, grind =]
theorem gibbsEncoder_cond (P : JointDist X Y) (E : Encoder X W) (β : ℝ) (x : X) (w : W) :
    (P.gibbsEncoder E β).cond x w = P.gibbsCond E β x w := by rfl

end JointDist

end Papers.arxiv_2604_27743
