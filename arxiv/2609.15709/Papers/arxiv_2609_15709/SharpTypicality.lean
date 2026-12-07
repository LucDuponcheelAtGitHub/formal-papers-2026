module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "The Capacity of the
   Relay Channel", arXiv:2609.15709 (v2), https://arxiv.org/abs/2609.15709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15709.Typicality

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Type Entropies and Sharp Conditional Typicality Volume Exponents

Empirical type-induced distributions and entropies (`H^{(n)}(Y | X)`, `H^{(n)}(Y)`,
`I^{(n)}(X ; Y)`) and smoothed-channel volume upper and lower bounds for `condTypicalSet` and
`sharpCondTypicalSet`. See
`Papers/arxiv_2609_15709/MarginalTypicality.lean` for centered marginal typicality and Section 2
counterexamples.

## Main declarations

- `Papers.arxiv_2609_15709.typeInducedMarginal`,
  `Papers.arxiv_2609_15709.typeInducedJoint`,
  `Papers.arxiv_2609_15709.typeInducedOutputPMF`,
  `Papers.arxiv_2609_15709.typeCondEntropy`,
  `Papers.arxiv_2609_15709.typeOutputEntropy`,
  `Papers.arxiv_2609_15709.typeMutualInfo`,
  `Papers.arxiv_2609_15709.typeMutualInfo_eq_sub`.
- `Papers.arxiv_2609_15709.condSeqProb_le_exp_neg_typeCondEntropy`,
  `Papers.arxiv_2609_15709.card_condTypicalSet_le_exp`,
  `Papers.arxiv_2609_15709.tendsto_negMulLog_sharpEps_zero`,
  `Papers.arxiv_2609_15709.exists_vanishing_volume_sharpCondTypicalSet`.

## Source correspondence

Formalizes the type-induced entropy and sharp conditional typicality volume bounds of Section 2
(`\label{def:sharplyconditionaltypicalsequences}` through
`\label{corollary:volumeofsharplytypicalsets}`) of `arXiv:2609.15709v2`
(`typicalsequences.tex`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15709

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory Real Set

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Empirical type-induced distributions and entropies -/

section TypeDistributions

variable {X Y : Type*}

/-- Empirical input type distribution `p^{(n)}_X(a) = N(a | x) / n`. -/
def typeInducedMarginal [Fintype X] [DecidableEq X] {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    PMF X :=
  PMF.ofFintype
    (fun a : X ↦ ENNReal.ofReal ((symbolCount a x : ℝ) / (n : ℝ)))
    (by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ by positivity, ← Finset.sum_div]
      have hsum : (∑ a : X, (symbolCount a x : ℝ)) = n := by
        exact_mod_cast sum_symbolCount_eq x
      rw [hsum, div_self hn_pos.ne', ENNReal.ofReal_one])

/-- Pointwise evaluation of `typeInducedMarginal`. -/
@[simp, grind =]
theorem typeInducedMarginal_apply [Fintype X] [DecidableEq X] {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (a : X) :
    (typeInducedMarginal hn x a).toReal = (symbolCount a x : ℝ) / (n : ℝ) := by
  rw [typeInducedMarginal, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Empirical joint distribution `p^{(n)}(x_s, y_d) = W(y_d | x_s) p^{(n)}_X(x_s)`. -/
def typeInducedJoint [Fintype X] [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) : PMF (X × Y) :=
  channelJointPMF (typeInducedMarginal hn x) W

/-- Pointwise real evaluation of `typeInducedJoint`. -/
@[simp, grind =]
theorem toReal_typeInducedJoint_apply [Fintype X] [DecidableEq X] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (a : X) (b : Y) :
    (typeInducedJoint W hn x (a, b)).toReal =
      ((symbolCount a x : ℝ) / (n : ℝ)) * (W a b).toReal := by
  rw [typeInducedJoint, channelJointPMF_apply, ENNReal.toReal_mul, typeInducedMarginal_apply]

/-- Type-induced output marginal distribution `p^{(n)}_Y(b) = \sum_a W(b | a) p^{(n)}_X(a)`. -/
def typeInducedOutputPMF [Fintype X] [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) : PMF Y :=
  channelOutputPMF (typeInducedMarginal hn x) W

/-- Pointwise real evaluation of `typeInducedOutputPMF`. -/
@[simp, grind =]
theorem toReal_typeInducedOutputPMF_apply [Fintype X] [DecidableEq X] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (b : Y) :
    (typeInducedOutputPMF W hn x b).toReal =
      ∑ a : X, ((symbolCount a x : ℝ) / (n : ℝ)) * (W a b).toReal := by
  rw [typeInducedOutputPMF, toReal_channelOutputPMF_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [typeInducedMarginal_apply]

/-- Type-induced base-2 conditional entropy `H^{(n)}(Y | X)` in bits. -/
def typeCondEntropy [Fintype X] [Fintype Y] [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) : ℝ :=
  (∑ a : X, (typeInducedMarginal hn x a).toReal * pmfShannonEntropyReal (W a)) / Real.log 2

/-- Definitional unfolding of `typeCondEntropy`. -/
lemma typeCondEntropy_def [Fintype X] [Fintype Y] [DecidableEq X] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    typeCondEntropy W hn x =
      (∑ a : X, ((symbolCount a x : ℝ) / (n : ℝ)) * pmfShannonEntropyReal (W a)) / Real.log 2 := by
  simp [typeCondEntropy]

/-- Nonnegativity of `typeCondEntropy`. -/
theorem typeCondEntropy_nonneg [Fintype X] [Fintype Y] [DecidableEq X] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) : 0 ≤ typeCondEntropy W hn x := by
  rw [typeCondEntropy_def]
  exact div_nonneg (Finset.sum_nonneg fun a _ ↦
    mul_nonneg (by positivity) (pmfShannonEntropyReal_nonneg (W a))) log_two_pos'.le

/-- Upper bound `typeCondEntropy W hn x ≤ Real.logb 2 (Fintype.card Y)`. -/
theorem typeCondEntropy_le_logb_card [Fintype X] [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    typeCondEntropy W hn x ≤ Real.logb 2 (Fintype.card Y) := by
  rw [typeCondEntropy_def, Real.logb]
  refine div_le_div_of_nonneg_right ?_ log_two_pos'.le
  calc ∑ a : X, ((symbolCount a x : ℝ) / (n : ℝ)) * pmfShannonEntropyReal (W a)
      ≤ ∑ a : X, ((symbolCount a x : ℝ) / (n : ℝ)) * Real.log (Fintype.card Y) :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card (W a)) (by positivity)
    _ = Real.log (Fintype.card Y) := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have hsum : (∑ a : X, (symbolCount a x : ℝ)) = n := by
          exact_mod_cast sum_symbolCount_eq x
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [hsum, div_self hn_pos.ne', one_mul]

/-- Type-induced base-2 output entropy `H^{(n)}(Y)` in bits. -/
def typeOutputEntropy [Fintype X] [Fintype Y] [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) : ℝ :=
  pmfShannonEntropyReal (typeInducedOutputPMF W hn x) / Real.log 2

/-- Definitional unfolding of `typeOutputEntropy`. -/
lemma typeOutputEntropy_def [Fintype X] [Fintype Y] [DecidableEq X] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    typeOutputEntropy W hn x =
      pmfShannonEntropyReal (typeInducedOutputPMF W hn x) / Real.log 2 := rfl

/-- Nonnegativity of `typeOutputEntropy`. -/
theorem typeOutputEntropy_nonneg [Fintype X] [Fintype Y] [DecidableEq X]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    0 ≤ typeOutputEntropy W hn x := by
  rw [typeOutputEntropy_def]
  exact div_nonneg (pmfShannonEntropyReal_nonneg _) log_two_pos'.le

/-- Type-induced base-2 mutual information `I^{(n)}(X ; Y)` in bits. -/
def typeMutualInfo [Fintype X] [Fintype Y] [DecidableEq X] (W : DiscreteChannel X Y) {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) : ℝ :=
  channelMutualInfo (typeInducedMarginal hn x) W

/-- Definitional unfolding of `typeMutualInfo`. -/
lemma typeMutualInfo_def [Fintype X] [Fintype Y] [DecidableEq X] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    typeMutualInfo W hn x = channelMutualInfo (typeInducedMarginal hn x) W := rfl

/-- Entropy-difference identity `typeMutualInfo W hn x = typeOutputEntropy W hn x -
typeCondEntropy W hn x`. -/
theorem typeMutualInfo_eq_sub [Fintype X] [Fintype Y] [DecidableEq X] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    typeMutualInfo W hn x = typeOutputEntropy W hn x - typeCondEntropy W hn x := by
  rw [typeMutualInfo_def, channelMutualInfo_def, typeOutputEntropy_def, typeCondEntropy_def,
    typeInducedOutputPMF, sub_div]
  congr 2
  exact Finset.sum_congr rfl fun a _ ↦ by rw [typeInducedMarginal_apply]

/-- Nonnegativity of `typeMutualInfo`. -/
theorem typeMutualInfo_nonneg [Fintype X] [Fintype Y] [DecidableEq X] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) : 0 ≤ typeMutualInfo W hn x :=
  channelMutualInfo_nonneg (typeInducedMarginal hn x) W

end TypeDistributions

/-! ### Conditional sequence probability upper bound and volume bounds -/

section VolumeBounds

variable {X Y : Type*}

private lemma negMulLog_nonneg_of_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ Real.negMulLog p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · rw [Real.negMulLog_def]
    exact (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp1)) hp_pos.le).trans_eq
      (by ring)

private lemma negMulLog_mono_small {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 3) :
    Real.negMulLog x ≤ Real.negMulLog y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hy_exp : y < Real.exp (-1) := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp : (1 / 3 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg 1, one_div]
        exact inv_strictAnti₀ (Real.exp_pos 1) he1
      linarith
    have hderiv : ∀ z ∈ interior (Set.Icc x y), 0 ≤ deriv Real.negMulLog z := fun z hz ↦ by
      rw [interior_Icc, Set.mem_Ioo] at hz
      have hz_pos : 0 < z := lt_of_le_of_lt hx0 hz.1
      rw [Real.deriv_negMulLog hz_pos.ne']
      have hlog : Real.log z < -1 := by
        rw [← Real.log_exp (-1)]
        exact Real.log_lt_log hz_pos (lt_trans hz.2 hy_exp)
      linarith
    exact monotoneOn_of_deriv_nonneg (convex_Icc x y) Real.continuous_negMulLog.continuousOn
      (fun z hz ↦ (Real.hasDerivAt_negMulLog (by
        rw [interior_Icc, Set.mem_Ioo] at hz
        exact (lt_of_le_of_lt hx0 hz.1).ne')).differentiableAt.differentiableWithinAt)
      hderiv (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le

private lemma sub_mul_neg_log_le_negMulLog {p u ε : ℝ} (hp_pos : 0 < p) (hp1 : p ≤ 1)
    (hu0 : 0 ≤ u) (hdiff : p - u ≤ ε) (hε0 : 0 < ε) (hε13 : ε ≤ 1 / 3) :
    (p - u) * (-Real.log p) ≤ Real.negMulLog ε := by
  have h2 : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp1)
  by_cases hpu : p ≤ u
  · have h1 : p - u ≤ 0 := sub_nonpos.mpr hpu
    exact (mul_nonpos_of_nonpos_of_nonneg h1 h2).trans
      (negMulLog_nonneg_of_le_one hε0.le (by linarith))
  · push Not at hpu
    by_cases hpε : p ≤ ε
    · calc (p - u) * (-Real.log p)
          ≤ p * (-Real.log p) := mul_le_mul_of_nonneg_right (sub_le_self p hu0) h2
        _ = Real.negMulLog p := by rw [Real.negMulLog_def]; ring
        _ ≤ Real.negMulLog ε := negMulLog_mono_small hp_pos.le hpε hε13
    · push Not at hpε
      have hlog_le : -Real.log p ≤ -Real.log ε :=
        neg_le_neg (Real.log_le_log hε0 hpε.le)
      calc (p - u) * (-Real.log p)
          ≤ ε * (-Real.log ε) := mul_le_mul hdiff hlog_le h2 hε0.le
        _ = Real.negMulLog ε := by rw [Real.negMulLog_def]; ring

private lemma log_condSeqProb_eq_sum_jointSymbolCount [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) (hpos : ∀ i : Fin n, 0 < (W (x i) (y i)).toReal) :
    Real.log (condSeqProb W x y) =
      ∑ a : X, ∑ b : Y, (jointSymbolCount a b x y : ℝ) * Real.log (W a b).toReal := by
  rw [condSeqProb_eq_prod, Real.log_prod fun i _ ↦ (hpos i).ne']
  have hpart : (Finset.univ : Finset (Fin n)) =
      Finset.univ.biUnion
        (fun p : X × Y ↦ Finset.univ.filter fun i : Fin n ↦ x i = p.1 ∧ y i = p.2) := by
    ext i
    simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (X × Y))
      (fun p : X × Y ↦ Finset.univ.filter fun i : Fin n ↦ x i = p.1 ∧ y i = p.2) := by
    intro p₁ _ p₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [Finset.mem_filter] at hi₁ hi₂
    exact hne (Prod.ext (hi₁.2.1.symm.trans hi₂.2.1) (hi₁.2.2.symm.trans hi₂.2.2))
  rw [hpart, Finset.sum_biUnion hdisj, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = a ∧ y i = b),
      Real.log (W (x i) (y i)).toReal) =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = a ∧ y i = b),
        Real.log (W a b).toReal :=
    Finset.sum_congr rfl fun i hi ↦ by
      rcases (Finset.mem_filter.mp hi).2 with ⟨ha, hb⟩
      rw [ha, hb]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← jointSymbolCount_def]

/-- Uniform conditional sequence probability upper bound on `condTypicalSet`: for any `0 < ε ≤ 1/3`,
`n ≥ 1`, `x : Fin n → X`, and EVERY `y ∈ condTypicalSet W ε x` (even if `W` has zero entries),
`condSeqProb W x y ≤ Real.exp (-n * (Real.log 2 * typeCondEntropy W hn x -
|X| * |Y| * Real.negMulLog ε))`. -/
theorem condSeqProb_le_exp_neg_typeCondEntropy [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε)
    (hε13 : ε ≤ 1 / 3) (x : Fin n → X) {y : Fin n → Y} (hy : y ∈ condTypicalSet W ε x) :
    condSeqProb W x y ≤
      Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x -
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog ε))) := by
  rcases eq_or_lt_of_le (condSeqProb_nonneg W x y) with h0 | hy_pos
  · rw [← h0]
    exact (Real.exp_pos _).le
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfactor_pos : ∀ i : Fin n, 0 < (W (x i) (y i)).toReal := fun i ↦ by
      by_contra hle
      push Not at hle
      have hi0 : (W (x i) (y i)).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      have hzero : condSeqProb W x y = 0 := by
        rw [condSeqProb_eq_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
      linarith
    have hlog_prob := log_condSeqProb_eq_sum_jointSymbolCount W x y hfactor_pos
    have hterm_diff : ∀ (a : X) (b : Y),
        ((symbolCount a x : ℝ) / (n : ℝ)) * Real.negMulLog (W a b).toReal -
          ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) * (-Real.log (W a b).toReal) ≤
          Real.negMulLog ε := fun a b ↦ by
      rw [mem_condTypicalSet_iff] at hy
      have hyab : |(jointSymbolCount a b x y : ℝ) / (n : ℝ) -
          (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))| < ε := hy a b
      rw [abs_lt] at hyab
      rcases Nat.eq_zero_or_pos (jointSymbolCount a b x y) with hj0 | hj_pos
      · rw [hj0, Nat.cast_zero, zero_div, zero_mul, sub_zero]
        let c : ℝ := (symbolCount a x : ℝ) / (n : ℝ)
        let q : ℝ := (W a b).toReal
        have hc0 : 0 ≤ c := by positivity
        have hc1 : c ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (symbolCount_le a x))
        have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
        have hcq_lt : c * q < ε := by
          have h1 : -ε < 0 - q * c := by simpa [hj0, c, q] using hyab.1
          nlinarith
        rcases eq_or_lt_of_le (mul_nonneg hc0 hq0) with hcq0 | hcq_pos
        · rcases mul_eq_zero.mp hcq0.symm with hc_z | hq_z
          · rw [show (symbolCount a x : ℝ) / (n : ℝ) = c from rfl, hc_z, zero_mul]
            exact negMulLog_nonneg_of_le_one hε0.le (by linarith)
          · rw [show (W a b).toReal = q from rfl, hq_z, Real.negMulLog_zero, mul_zero]
            exact negMulLog_nonneg_of_le_one hε0.le (by linarith)
        · have hlog_le : -Real.log q ≤ -Real.log (c * q) :=
            neg_le_neg (Real.log_le_log hcq_pos (mul_le_of_le_one_left hq0 hc1))
          have h1 : c * Real.negMulLog q ≤ Real.negMulLog (c * q) := by
            simp only [Real.negMulLog_def]
            calc c * (-q * Real.log q)
                = (c * q) * (-Real.log q) := by ring
              _ ≤ (c * q) * (-Real.log (c * q)) := mul_le_mul_of_nonneg_left hlog_le hcq_pos.le
              _ = -(c * q) * Real.log (c * q) := by ring
          exact h1.trans (negMulLog_mono_small hcq_pos.le hcq_lt.le hε13)
      · have hex_i : ∃ i : Fin n, x i = a ∧ y i = b := by
          rw [jointSymbolCount_def] at hj_pos
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hj_pos
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        obtain ⟨i, rfl, rfl⟩ := hex_i
        have hW_pos : 0 < (W (x i) (y i)).toReal := hfactor_pos i
        let u : ℝ := (jointSymbolCount (x i) (y i) x y : ℝ) / (n : ℝ)
        let p : ℝ := (W (x i) (y i)).toReal * ((symbolCount (x i) x : ℝ) / (n : ℝ))
        have hu0 : 0 ≤ u := by positivity
        rcases eq_or_lt_of_le (mul_nonneg hW_pos.le
            (by positivity : 0 ≤ (symbolCount (x i) x : ℝ) / (n : ℝ))) with hp0 | hp_pos
        · have hxa0 : (symbolCount (x i) x : ℝ) / (n : ℝ) = 0 :=
            (mul_eq_zero.mp hp0.symm).resolve_left hW_pos.ne'
          rw [show (symbolCount (x i) x : ℝ) / (n : ℝ) = 0 from hxa0, zero_mul, zero_sub]
          have h2 : 0 ≤ -Real.log (W (x i) (y i)).toReal :=
            neg_nonneg.mpr (Real.log_nonpos hW_pos.le (toReal_channel_le_one W (x i) (y i)))
          exact (neg_nonpos.mpr (mul_nonneg hu0 h2)).trans
            (negMulLog_nonneg_of_le_one hε0.le (by linarith))
        · have hc1 : (symbolCount (x i) x : ℝ) / (n : ℝ) ≤ 1 :=
            (div_le_one hn_pos).mpr (Nat.cast_le.mpr (symbolCount_le (x i) x))
          have hp1 : p ≤ 1 :=
            (mul_le_of_le_one_right hW_pos.le hc1).trans (toReal_channel_le_one W (x i) (y i))
          have hlog_W : -Real.log (W (x i) (y i)).toReal ≤ -Real.log p :=
            neg_le_neg (Real.log_le_log hp_pos (mul_le_of_le_one_right hW_pos.le hc1))
          have hsub_le : p - u ≤ ε := by linarith [hyab.1]
          have hmain := sub_mul_neg_log_le_negMulLog hp_pos hp1 hu0 hsub_le hε0 hε13
          have hsplit : ((symbolCount (x i) x : ℝ) / (n : ℝ)) *
              Real.negMulLog (W (x i) (y i)).toReal -
              u * (-Real.log (W (x i) (y i)).toReal) =
              (p - u) * (-Real.log (W (x i) (y i)).toReal) := by
            dsimp [p, u]
            rw [Real.negMulLog_def]
            ring
          rw [hsplit]
          by_cases hpu : p ≤ u
          · have h1 : p - u ≤ 0 := sub_nonpos.mpr hpu
            have h2 : 0 ≤ -Real.log (W (x i) (y i)).toReal :=
              neg_nonneg.mpr (Real.log_nonpos hW_pos.le (toReal_channel_le_one W (x i) (y i)))
            exact (mul_nonpos_of_nonpos_of_nonneg h1 h2).trans
              (negMulLog_nonneg_of_le_one hε0.le (by linarith))
          · push Not at hpu
            exact (mul_le_mul_of_nonneg_left hlog_W (sub_pos.mpr hpu).le).trans hmain
    have hsum_diff : Real.log 2 * typeCondEntropy W hn x -
        (-Real.log (condSeqProb W x y) / (n : ℝ)) ≤
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog ε := by
      have hH_eq : Real.log 2 * typeCondEntropy W hn x =
          ∑ a : X, ∑ b : Y, ((symbolCount a x : ℝ) / (n : ℝ)) * Real.negMulLog (W a b).toReal := by
        rw [typeCondEntropy_def, mul_div_cancel₀ _ log_two_pos'.ne']
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [pmfShannonEntropyReal_def, Finset.mul_sum]
      have hP_eq : -Real.log (condSeqProb W x y) / (n : ℝ) =
          ∑ a : X, ∑ b : Y, ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) *
            (-Real.log (W a b).toReal) := by
        rw [hlog_prob, ← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hH_eq, hP_eq, ← Finset.sum_sub_distrib]
      calc ∑ a : X, ((∑ b : Y, ((symbolCount a x : ℝ) / (n : ℝ)) * Real.negMulLog (W a b).toReal) -
              ∑ b : Y, ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) * (-Real.log (W a b).toReal))
          = ∑ a : X, ∑ b : Y, (((symbolCount a x : ℝ) / (n : ℝ)) * Real.negMulLog (W a b).toReal -
              ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) * (-Real.log (W a b).toReal)) :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.sum_sub_distrib _ _).symm
        _ ≤ ∑ _a : X, ∑ _b : Y, Real.negMulLog ε :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm_diff a b
        _ = ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog ε := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hlog_le : Real.log (condSeqProb W x y) ≤
        -((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x -
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog ε)) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_diff hn_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hn_pos.ne'] at hmul
      linarith
    exact (Real.exp_log hy_pos).symm.trans_le (Real.exp_le_exp.mpr hlog_le)

/-- Uniform cardinality upper bound for `condTypicalSet` via smoothed channel `W_tilde`:
for `0 < ε` with `|Y| * ε ≤ 1 / 2`, `n ≥ 1`, and `x : Fin n → X`,
`(condTypicalSet W ε x).card ≤ Real.exp (n * (Real.log 2 * typeCondEntropy W hn x +
|X| * |Y| * (4 * ε * Real.log (|Y| + 2) + 3 * Real.negMulLog ε)))`. -/
theorem card_condTypicalSet_le_exp [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε)
    (hεY : (Fintype.card Y : ℝ) * ε ≤ 1 / 2) (x : Fin n → X) :
    ((condTypicalSet W ε x).card : ℝ) ≤
      Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x +
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
          (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases Nat.eq_zero_or_pos (Fintype.card Y) with hY0 | hY_pos
  · have hY_empty : IsEmpty Y := Fintype.card_eq_zero_iff.mp hY0
    have h_empty : condTypicalSet W ε x = ∅ :=
      Finset.eq_empty_of_forall_notMem fun y _ ↦ hY_empty.elim (y ⟨0, hn⟩)
    have hle : ((condTypicalSet W ε x).card : ℝ) ≤ 1 := by simp [h_empty]
    have hexp_ge1 : 1 ≤ Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x +
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
          (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε))) := by
      rw [Real.one_le_exp_iff]
      have hH := typeCondEntropy_nonneg W hn x
      simp only [hY0, CharP.cast_eq_zero, mul_zero, zero_mul, add_zero]
      positivity [log_two_pos']
    exact hle.trans hexp_ge1
  have hε12 : ε ≤ 1 / 2 := by
    have hY1 : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hY_pos
    nlinarith
  let η : ℝ := ε / ((Fintype.card Y : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  let Z : X → Finset Y := fun a ↦ Finset.univ.filter fun b : Y ↦ (W a b).toReal < ε
  let tailMass : X → ℝ := fun a ↦ ∑ b ∈ Z a, (W a b).toReal
  have htail_nn : ∀ a : X, 0 ≤ tailMass a := fun a ↦
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have htail_le : ∀ a : X, tailMass a ≤ 1 / 2 := fun a ↦ by
    calc tailMass a
        = ∑ b ∈ Z a, (W a b).toReal := rfl
      _ ≤ ∑ _b ∈ Z a, ε := Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp hb).2.le
      _ = ((Z a).card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card Y : ℝ) * ε :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) hε0.le
      _ ≤ 1 / 2 := hεY
  have hsmall_le : ∀ a : X, ((Z a).card : ℝ) * η ≤ ε := fun a ↦ by
    have h1 : ((Z a).card : ℝ) ≤ (Fintype.card Y : ℝ) + 1 :=
      (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (by linarith)
    calc ((Z a).card : ℝ) * (ε / ((Fintype.card Y : ℝ) + 1))
        = (((Z a).card : ℝ) / ((Fintype.card Y : ℝ) + 1)) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr h1) hε0.le
      _ = ε := one_mul ε
  let scale : X → ℝ := fun a ↦ (1 - ((Z a).card : ℝ) * η) / (1 - tailMass a)
  have hscale_ge : ∀ a : X, 1 - ε ≤ scale a := fun a ↦ by
    have hden_pos : 0 < 1 - tailMass a := by linarith [htail_le a]
    have hden_le1 : 1 - tailMass a ≤ 1 := by linarith [htail_nn a]
    have hnum_ge : 1 - ε ≤ 1 - ((Z a).card : ℝ) * η := by linarith [hsmall_le a]
    calc 1 - ε
        ≤ 1 - ((Z a).card : ℝ) * η := hnum_ge
      _ ≤ (1 - ((Z a).card : ℝ) * η) / (1 - tailMass a) :=
          le_div_self (by linarith [hsmall_le a]) hden_pos hden_le1
  have hscale_pos : ∀ a : X, 0 < scale a := fun a ↦ by linarith [hscale_ge a]
  let W_tilde_val : X → Y → ℝ := fun a b ↦
    if b ∈ Z a then η else scale a * (W a b).toReal
  have hWt_pos : ∀ a b, 0 < W_tilde_val a b := fun a b ↦ by
    dsimp [W_tilde_val]
    split_ifs with hb
    · exact hη_pos
    · rw [Finset.mem_filter, not_and, not_lt] at hb
      exact mul_pos (hscale_pos a) (lt_of_lt_of_le hε0 (hb (Finset.mem_univ b)))
  have hWt_sum : ∀ a : X, ∑ b : Y, W_tilde_val a b = 1 := fun a ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b ↦ b ∈ Z a)]
    have h1 : (∑ b ∈ Finset.univ.filter (fun b ↦ b ∈ Z a), W_tilde_val a b) =
        ((Z a).card : ℝ) * η := by
      have hf : Finset.univ.filter (fun b ↦ b ∈ Z a) = Z a := by
        ext b
        simp
      rw [hf]
      have hcon : (∑ b ∈ Z a, W_tilde_val a b) = ∑ _b ∈ Z a, η :=
        Finset.sum_congr rfl fun b hb ↦ by simp [W_tilde_val, hb]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ b ∈ Finset.univ.filter (fun b ↦ b ∉ Z a), W_tilde_val a b) =
        1 - ((Z a).card : ℝ) * η := by
      have hcon : (∑ b ∈ Finset.univ.filter (fun b ↦ b ∉ Z a), W_tilde_val a b) =
          scale a * ∑ b ∈ Finset.univ.filter (fun b ↦ b ∉ Z a), (W a b).toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hnb : b ∉ Z a := (Finset.mem_filter.mp hb).2
        simp [W_tilde_val, hnb]
      have hcomp : (∑ b ∈ Finset.univ.filter (fun b ↦ b ∉ Z a), (W a b).toReal) =
          1 - tailMass a := by
        have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (fun b ↦ b ∈ Z a)
          (fun b ↦ (W a b).toReal)
        have hf : Finset.univ.filter (fun b ↦ b ∈ Z a) = Z a := by
          ext b
          simp
        rw [hf, (W a).sum_toReal_eq_one] at htot
        linarith
      rw [hcon, hcomp]
      dsimp [scale]
      have hden_ne : 1 - tailMass a ≠ 0 := by linarith [htail_le a]
      field_simp
    linarith
  let W_tilde : DiscreteChannel X Y := fun a ↦
    PMF.ofFintype (fun b ↦ ENNReal.ofReal (W_tilde_val a b))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ (hWt_pos a b).le, hWt_sum, ENNReal.ofReal_one])
  have hWt_toReal : ∀ a b, (W_tilde a b).toReal = W_tilde_val a b := fun a b ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hWt_pos a b).le]
  have hpointwise : ∀ y ∈ condTypicalSet W ε x,
      Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x +
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
          (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε)))) ≤
      condSeqProb W_tilde x y := fun y hy ↦ by
    have hfactor_pos : ∀ i : Fin n, 0 < (W_tilde (x i) (y i)).toReal := fun i ↦ by
      rw [hWt_toReal]
      exact hWt_pos (x i) (y i)
    have hlog_prob : -Real.log (condSeqProb W_tilde x y) / (n : ℝ) =
        ∑ a : X, ∑ b : Y, ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) *
          (-Real.log (W_tilde_val a b)) := by
      have hlp := log_condSeqProb_eq_sum_jointSymbolCount W_tilde x y hfactor_pos
      simp_rw [hWt_toReal] at hlp
      rw [hlp, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have hterm_ub : ∀ (a : X) (b : Y),
        ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) * (-Real.log (W_tilde_val a b)) -
          ((symbolCount a x : ℝ) / (n : ℝ)) * Real.negMulLog (W a b).toReal ≤
          4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε := fun a b ↦ by
      rw [mem_condTypicalSet_iff] at hy
      have hyab : |(jointSymbolCount a b x y : ℝ) / (n : ℝ) -
          (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))| < ε := hy a b
      rw [abs_lt] at hyab
      have hlogY_nn : 0 ≤ Real.log ((Fintype.card Y : ℝ) + 2) :=
        Real.log_nonneg (by linarith)
      have hnegMul_nn : 0 ≤ Real.negMulLog ε :=
        negMulLog_nonneg_of_le_one hε0.le (by linarith)
      by_cases hb : b ∈ Z a
      · have hW_lt : (W a b).toReal < ε := (Finset.mem_filter.mp hb).2
        have hc1 : (symbolCount a x : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (Nat.cast_le.mpr (symbolCount_le a x))
        have hu_lt : (jointSymbolCount a b x y : ℝ) / (n : ℝ) < 2 * ε := by
          have h1 : (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ)) ≤ ε := by
            calc (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))
                ≤ (W a b).toReal * 1 := mul_le_mul_of_nonneg_left hc1 ENNReal.toReal_nonneg
              _ ≤ ε := by linarith
          linarith
        have hWtv : W_tilde_val a b = η := by simp [W_tilde_val, hb]
        have hlog_η : -Real.log η ≤ Real.log ((Fintype.card Y : ℝ) + 2) + (-Real.log ε) := by
          have hη_eq : η = ε * ((Fintype.card Y : ℝ) + 1)⁻¹ := div_eq_mul_inv _ _
          rw [hη_eq, Real.log_mul hε0.ne' (inv_ne_zero (by positivity)), Real.log_inv]
          have hlog_le : Real.log ((Fintype.card Y : ℝ) + 1) ≤
              Real.log ((Fintype.card Y : ℝ) + 2) :=
            Real.log_le_log (by positivity) (by linarith)
          linarith
        have hlog_η_nn : 0 ≤ -Real.log η := by
          have hη_le1 : η ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          exact neg_nonneg.mpr (Real.log_nonpos hη_pos.le hη_le1)
        have hterm1 : ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) * (-Real.log (W_tilde_val a b)) ≤
            2 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 2 * Real.negMulLog ε := by
          rw [hWtv]
          calc ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) * (-Real.log η)
              ≤ (2 * ε) * (-Real.log η) :=
                mul_le_mul_of_nonneg_right hu_lt.le hlog_η_nn
            _ ≤ (2 * ε) * (Real.log ((Fintype.card Y : ℝ) + 2) + (-Real.log ε)) :=
                mul_le_mul_of_nonneg_left hlog_η (by positivity)
            _ = 2 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 2 * Real.negMulLog ε := by
                rw [Real.negMulLog_def]
                ring
        have hterm2 : 0 ≤ ((symbolCount a x : ℝ) / (n : ℝ)) * Real.negMulLog (W a b).toReal :=
          mul_nonneg (by positivity)
            (negMulLog_nonneg_of_le_one ENNReal.toReal_nonneg (toReal_channel_le_one W a b))
        have h24 : 2 * ε * Real.log ((Fintype.card Y : ℝ) + 2) ≤
            4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) := by
          have h0 : 0 ≤ ε * Real.log ((Fintype.card Y : ℝ) + 2) :=
            mul_nonneg hε0.le hlogY_nn
          linarith
        linarith
      · have hW_ge : ε ≤ (W a b).toReal := by
          rw [Finset.mem_filter, not_and, not_lt] at hb
          exact hb (Finset.mem_univ b)
        have hW_pos : 0 < (W a b).toReal := lt_of_lt_of_le hε0 hW_ge
        have hWtv : W_tilde_val a b = scale a * (W a b).toReal := by simp [W_tilde_val, hb]
        have hscale_log : -Real.log (scale a) ≤ 2 * ε := by
          have h1ε_pos : 0 < 1 - ε := by linarith
          have hlog1 : -Real.log (scale a) ≤ (scale a)⁻¹ - 1 := by
            rw [← Real.log_inv]
            exact Real.log_le_sub_one_of_pos (inv_pos.mpr (hscale_pos a))
          have hsub_le : (scale a)⁻¹ - 1 ≤ 2 * ε := by
            have hinv_le' : (scale a)⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ h1ε_pos (hscale_ge a)
            have hid : (1 - ε)⁻¹ - 1 = ε * (1 - ε)⁻¹ := by
              have hne : 1 - ε ≠ 0 := h1ε_pos.ne'
              field_simp
              ring
            have hinv2 : (1 - ε)⁻¹ ≤ 2 := by
              have h12 : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
              calc (1 - ε)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h12
                _ = 2 := by norm_num
            calc (scale a)⁻¹ - 1
                ≤ (1 - ε)⁻¹ - 1 := sub_le_sub_right hinv_le' 1
              _ = ε * (1 - ε)⁻¹ := hid
              _ ≤ ε * 2 := mul_le_mul_of_nonneg_left hinv2 hε0.le
              _ = 2 * ε := by ring
          linarith
        have hlog_W_nn : 0 ≤ -Real.log (W a b).toReal :=
          neg_nonneg.mpr (Real.log_nonpos hW_pos.le (toReal_channel_le_one W a b))
        have hlog_W_le : -Real.log (W a b).toReal ≤ -Real.log ε :=
          neg_le_neg (Real.log_le_log hε0 hW_ge)
        have hdiff_mul :
            ((jointSymbolCount a b x y : ℝ) / (n : ℝ) -
              (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))) * (-Real.log (W a b).toReal) ≤
              Real.negMulLog ε := by
          calc ((jointSymbolCount a b x y : ℝ) / (n : ℝ) -
                (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))) * (-Real.log (W a b).toReal)
              ≤ ε * (-Real.log (W a b).toReal) :=
                mul_le_mul_of_nonneg_right hyab.2.le hlog_W_nn
            _ ≤ ε * (-Real.log ε) := mul_le_mul_of_nonneg_left hlog_W_le hε0.le
            _ = Real.negMulLog ε := by rw [Real.negMulLog_def]; ring
        have hu_le1 : (jointSymbolCount a b x y : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr
            (Nat.cast_le.mpr ((jointSymbolCount_le_symbolCount a b x y).trans (symbolCount_le a x)))
        have hlog2_le : Real.log 2 ≤ Real.log ((Fintype.card Y : ℝ) + 2) :=
          Real.log_le_log (by norm_num) (by linarith)
        have hscale_term : ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) * (-Real.log (scale a)) ≤
            4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) := by
          by_cases hsc1 : scale a ≤ 1
          · have hls_nn : 0 ≤ -Real.log (scale a) :=
              neg_nonneg.mpr (Real.log_nonpos (hscale_pos a).le hsc1)
            have hlog2_ge : 1 ≤ 2 * Real.log 2 := by
              have hlt := Real.log_two_gt_d9
              linarith
            calc ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) * (-Real.log (scale a))
                ≤ 1 * (-Real.log (scale a)) := mul_le_mul_of_nonneg_right hu_le1 hls_nn
              _ ≤ 2 * ε := by linarith
              _ = 2 * ε * 1 := by ring
              _ ≤ 2 * ε * (2 * Real.log 2) :=
                  mul_le_mul_of_nonneg_left hlog2_ge (by positivity)
              _ = 4 * ε * Real.log 2 := by ring
              _ ≤ 4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) :=
                  mul_le_mul_of_nonneg_left hlog2_le (by positivity)
          · push Not at hsc1
            have hls_np : -Real.log (scale a) ≤ 0 :=
              neg_nonpos.mpr (Real.log_nonneg hsc1.le)
            exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hls_np).trans
              (by positivity)
        have hsplit : ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) * (-Real.log (W_tilde_val a b)) -
            ((symbolCount a x : ℝ) / (n : ℝ)) * Real.negMulLog (W a b).toReal =
            ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) * (-Real.log (scale a)) +
            ((jointSymbolCount a b x y : ℝ) / (n : ℝ) -
              (W a b).toReal * ((symbolCount a x : ℝ) / (n : ℝ))) * (-Real.log (W a b).toReal) := by
          rw [hWtv, Real.log_mul (hscale_pos a).ne' hW_pos.ne', Real.negMulLog_def]
          ring
        linarith
    have hsum_ub : -Real.log (condSeqProb W_tilde x y) / (n : ℝ) -
        Real.log 2 * typeCondEntropy W hn x ≤
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
          (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε) := by
      have hH_eq : Real.log 2 * typeCondEntropy W hn x =
          ∑ a : X, ∑ b : Y, ((symbolCount a x : ℝ) / (n : ℝ)) * Real.negMulLog (W a b).toReal := by
        rw [typeCondEntropy_def, mul_div_cancel₀ _ log_two_pos'.ne']
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [pmfShannonEntropyReal_def, Finset.mul_sum]
      rw [hlog_prob, hH_eq, ← Finset.sum_sub_distrib]
      calc ∑ a : X, ((∑ b : Y, ((jointSymbolCount a b x y : ℝ) / (n : ℝ)) *
                (-Real.log (W_tilde_val a b))) -
              ∑ b : Y, ((symbolCount a x : ℝ) / (n : ℝ)) * Real.negMulLog (W a b).toReal)
          = ∑ a : X, ∑ b : Y, (((jointSymbolCount a b x y : ℝ) / (n : ℝ)) *
                (-Real.log (W_tilde_val a b)) -
              ((symbolCount a x : ℝ) / (n : ℝ)) * Real.negMulLog (W a b).toReal) :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.sum_sub_distrib _ _).symm
        _ ≤ ∑ _a : X, ∑ _b : Y,
              (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm_ub a b
        _ = ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
              (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε) := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    have hprob_pos : 0 < condSeqProb W_tilde x y := by
      rw [condSeqProb_eq_prod]
      exact Finset.prod_pos fun i _ ↦ hfactor_pos i
    have hlog_ge : -((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x +
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
          (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε))) ≤
        Real.log (condSeqProb W_tilde x y) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_ub hn_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hn_pos.ne'] at hmul
      linarith
    exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log hprob_pos)
  have hsum_card : ((condTypicalSet W ε x).card : ℝ) *
      Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x +
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
          (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε)))) ≤ 1 := by
    calc ((condTypicalSet W ε x).card : ℝ) *
          Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x +
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
              (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε))))
        = ∑ _y ∈ condTypicalSet W ε x,
            Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x +
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
                (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ condTypicalSet W ε x, condSeqProb W_tilde x y :=
          Finset.sum_le_sum hpointwise
      _ = condSeqSetProb W_tilde x (condTypicalSet W ε x) := (condSeqSetProb_def _ _ _).symm
      _ ≤ 1 := condSeqSetProb_le_one W_tilde x _
  calc ((condTypicalSet W ε x).card : ℝ)
      = ((condTypicalSet W ε x).card : ℝ) *
          Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x +
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
              (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε)))) *
          Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x +
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
              (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε))) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn x +
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
            (4 * ε * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog ε))) :=
        mul_le_mul_of_nonneg_right hsum_card (Real.exp_pos _).le
    _ = Real.exp _ := one_mul _

lemma tendsto_negMulLog_sharpEps_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.negMulLog (sharpEps n)) Filter.atTop (nhds 0) := by
  have h0 : Real.negMulLog 0 = 0 := Real.negMulLog_zero
  rw [← h0]
  exact Real.continuous_negMulLog.continuousAt.tendsto.comp tendsto_sharpEps_zero

/-- Normalized volume-exponent convergence of `sharpCondTypicalSet`:
for any codeword sequence `x : ∀ n, Fin n → X`, there exists a vanishing sequence `α_n → 0`
such that for all sufficiently large `n ≥ 1`,
`H^{(n)}(Y | X) - α_n < (1 / n) * log_2 |T^{(n)}_*(Y | x_n)| < H^{(n)}(Y | X) + α_n`. -/
theorem exists_vanishing_volume_sharpCondTypicalSet [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (W : DiscreteChannel X Y) (x : ∀ n : ℕ, Fin n → X) :
    ∃ (N₀ : ℕ) (α : ℕ → ℝ), Filter.Tendsto α Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (hn : 0 < n), N₀ ≤ n →
        typeCondEntropy W hn (x n) - α n <
          Real.logb 2 ((sharpCondTypicalSet W (x n)).card : ℝ) / (n : ℝ) ∧
        Real.logb 2 ((sharpCondTypicalSet W (x n)).card : ℝ) / (n : ℝ) <
          typeCondEntropy W hn (x n) + α n := by
  obtain ⟨N₁, δ, hδ_lim, hδ_prob⟩ := exists_vanishing_sharpCondTypicalSet_prob W x
  have hev_eps : ∀ᶠ n : ℕ in Filter.atTop,
      sharpEps n ≤ 1 / 3 ∧ (Fintype.card Y : ℝ) * sharpEps n ≤ 1 / 2 := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, sharpEps n < 1 / 3 :=
      tendsto_sharpEps_zero.eventually (gt_mem_nhds (by norm_num))
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, (Fintype.card Y : ℝ) * sharpEps n < 1 / 2 := by
      have hm : Filter.Tendsto (fun n : ℕ ↦ (Fintype.card Y : ℝ) * sharpEps n)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (Fintype.card Y : ℝ))).mul tendsto_sharpEps_zero
      exact hm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨hn1.le, hn2.le⟩
  have hev_δ : ∀ᶠ n : ℕ in Filter.atTop, δ n < 1 / 2 :=
    hδ_lim.eventually (gt_mem_nhds (by norm_num))
  have hev_all := (eventually_ge_atTop (max N₁ 1)).and (hev_eps.and hev_δ)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  let C : ℝ := ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / Real.log 2
  let β : ℕ → ℝ := fun n ↦
    C * (4 * sharpEps n * Real.log ((Fintype.card Y : ℝ) + 2) + 3 * Real.negMulLog (sharpEps n))
  let γ : ℕ → ℝ := fun n ↦
    if n = 0 then 1 else -Real.log (1 - min (δ n) (1 / 2)) / ((n : ℝ) * Real.log 2) + 1 / (n : ℝ)
  let α : ℕ → ℝ := fun n ↦ β n + γ n
  have hβ_lim : Filter.Tendsto β Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ 4 * sharpEps n * Real.log ((Fintype.card Y : ℝ) + 2))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds.mul tendsto_sharpEps_zero).mul_const
        (Real.log ((Fintype.card Y : ℝ) + 2)))
    have h2 : Filter.Tendsto (fun n : ℕ ↦ 3 * Real.negMulLog (sharpEps n))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_negMulLog_sharpEps_zero
    have h3 : Filter.Tendsto (fun n : ℕ ↦
        C * (4 * sharpEps n * Real.log ((Fintype.card Y : ℝ) + 2) +
          3 * Real.negMulLog (sharpEps n))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul (h1.add h2)
    exact h3
  have hγ_lim : Filter.Tendsto γ Filter.atTop (nhds 0) := by
    have hmin_lim : Filter.Tendsto (fun n : ℕ ↦ 1 - min (δ n) (1 / 2))
        Filter.atTop (nhds 1) := by
      have hm : Filter.Tendsto (fun n : ℕ ↦ min (δ n) (1 / 2 : ℝ)) Filter.atTop (nhds 0) := by
        simpa using hδ_lim.min (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      simpa using tendsto_const_nhds.sub hm
    have hlog_lim : Filter.Tendsto (fun n : ℕ ↦ -Real.log (1 - min (δ n) (1 / 2)))
        Filter.atTop (nhds 0) := by
      have hl : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 - min (δ n) (1 / 2)))
          Filter.atTop (nhds (Real.log 1)) :=
        Real.continuousAt_log one_ne_zero |>.tendsto.comp hmin_lim
      simpa using hl.neg
    have hden_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log 2)
        Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const log_two_pos'
    have hq_lim : Filter.Tendsto
        (fun n : ℕ ↦ -Real.log (1 - min (δ n) (1 / 2)) / ((n : ℝ) * Real.log 2) + 1 / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun n : ℕ ↦ -Real.log (1 - min (δ n) (1 / 2)) / ((n : ℝ) * Real.log 2))
          Filter.atTop (nhds 0) := hlog_lim.div_atTop hden_lim
      have h2 : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa using h1.add h2
    refine hq_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simp [γ, Nat.ne_of_gt hn1]
  refine ⟨N₀, α, ?_, fun n hn hN ↦ ?_⟩
  · simpa [α] using hβ_lim.add hγ_lim
  · obtain ⟨hn_max, ⟨hε13, hεY⟩, hδ_half⟩ := hN₀ n hN
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn_max
    have hprob := hδ_prob n hn1
    have h1δ_pos : 0 < 1 - δ n := by linarith
    have hcard_pos : 0 < ((sharpCondTypicalSet W (x n)).card : ℝ) := by
      by_contra hle
      push Not at hle
      have h0 : (sharpCondTypicalSet W (x n)).card = 0 :=
        Nat.cast_eq_zero.mp (le_antisymm hle (Nat.cast_nonneg _))
      rw [Finset.card_eq_zero] at h0
      rw [h0, condSeqSetProb_def, Finset.sum_empty] at hprob
      linarith
    have hub_point : ∀ y ∈ sharpCondTypicalSet W (x n),
        condSeqProb W (x n) y ≤
          Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) -
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)))) :=
      fun y hy ↦ condSeqProb_le_exp_neg_typeCondEntropy W hn (sharpEps_pos n) hε13 (x n) hy
    have hmass_ub : condSeqSetProb W (x n) (sharpCondTypicalSet W (x n)) ≤
        ((sharpCondTypicalSet W (x n)).card : ℝ) *
          Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) -
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)))) := by
      rw [condSeqSetProb_def]
      calc ∑ y ∈ sharpCondTypicalSet W (x n), condSeqProb W (x n) y
          ≤ ∑ _y ∈ sharpCondTypicalSet W (x n),
              Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) -
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)))) :=
            Finset.sum_le_sum hub_point
        _ = ((sharpCondTypicalSet W (x n)).card : ℝ) *
              Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) -
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hdiv_lt : (1 - δ n) * Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) -
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n))) <
        ((sharpCondTypicalSet W (x n)).card : ℝ) := by
      calc (1 - δ n) * Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) -
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)))
          < condSeqSetProb W (x n) (sharpCondTypicalSet W (x n)) *
              Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) -
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n))) :=
            mul_lt_mul_of_pos_right hprob (Real.exp_pos _)
        _ ≤ (((sharpCondTypicalSet W (x n)).card : ℝ) *
              Real.exp (-((n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) -
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
                  Real.negMulLog (sharpEps n))))) *
              Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) -
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n))) :=
            mul_le_mul_of_nonneg_right hmass_ub (Real.exp_pos _).le
        _ = ((sharpCondTypicalSet W (x n)).card : ℝ) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hlog_lb : Real.log (1 - δ n) + (n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) -
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)) <
        Real.log ((sharpCondTypicalSet W (x n)).card : ℝ) := by
      have hpos_lhs : 0 < (1 - δ n) * Real.exp ((n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) -
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n))) :=
        mul_pos h1δ_pos (Real.exp_pos _)
      have hl := Real.log_lt_log hpos_lhs hdiv_lt
      rwa [Real.log_mul h1δ_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    have hγ_ge : -Real.log (1 - δ n) / ((n : ℝ) * Real.log 2) < γ n := by
      have hmin_eq : min (δ n) (1 / 2) = δ n := min_eq_left hδ_half.le
      simp only [γ, hn.ne', ite_false, hmin_eq]
      linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    have hβ_ge_neg :
        (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * Real.negMulLog (sharpEps n)) / Real.log 2 ≤
          β n := by
      dsimp [β, C]
      have h1 : 0 ≤ 4 * sharpEps n * Real.log ((Fintype.card Y : ℝ) + 2) :=
        mul_nonneg (by positivity [sharpEps_pos n]) (Real.log_nonneg (by linarith))
      have h2 : 0 ≤ Real.negMulLog (sharpEps n) :=
        negMulLog_nonneg_of_le_one (sharpEps_pos n).le (sharpEps_le_one n)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) log_two_pos'.le
    have hlb : typeCondEntropy W hn (x n) - α n <
        Real.logb 2 ((sharpCondTypicalSet W (x n)).card : ℝ) / (n : ℝ) := by
      rw [Real.logb, div_div, mul_comm (Real.log 2) (n : ℝ),
        lt_div_iff₀ (mul_pos hn_pos log_two_pos')]
      have h1 : ((n : ℝ) * Real.log 2) * (typeCondEntropy W hn (x n) - β n - γ n) <
          Real.log ((sharpCondTypicalSet W (x n)).card : ℝ) := by
        have hstep1 : ((n : ℝ) * Real.log 2) * (-γ n) < Real.log (1 - δ n) := by
          have hγ' := (div_lt_iff₀ (mul_pos hn_pos log_two_pos')).mp hγ_ge
          linarith
        have hstep2 : ((n : ℝ) * Real.log 2) * (-β n) ≤
            -((n : ℝ) * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
              Real.negMulLog (sharpEps n))) := by
          have hβ' := (div_le_iff₀ log_two_pos').mp hβ_ge_neg
          nlinarith
        have hid : ((n : ℝ) * Real.log 2) * (typeCondEntropy W hn (x n) - β n - γ n) =
            (n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n)) +
              ((n : ℝ) * Real.log 2) * (-β n) + ((n : ℝ) * Real.log 2) * (-γ n) := by ring
        linarith
      dsimp [α]
      linarith
    have hub_exp := card_condTypicalSet_le_exp W hn (sharpEps_pos n) hεY (x n)
    have hlog_ub : Real.log ((sharpCondTypicalSet W (x n)).card : ℝ) ≤
        (n : ℝ) * (Real.log 2 * typeCondEntropy W hn (x n) +
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
            (4 * sharpEps n * Real.log ((Fintype.card Y : ℝ) + 2) +
              3 * Real.negMulLog (sharpEps n))) := by
      have hl := Real.log_le_log hcard_pos hub_exp
      rwa [Real.log_exp] at hl
    have hγ_pos : 0 < γ n := by
      simp only [γ, hn.ne', ite_false]
      have h1le : 1 - min (δ n) (1 / 2) ≤ 1 := by
        have hmin_nn : 0 ≤ min (δ n) (1 / 2) := by
          rcases le_total (δ n) (1 / 2) with h | h
          · rw [min_eq_left h]
            by_contra hneg
            push Not at hneg
            have hgt1 : 1 < 1 - δ n := by linarith
            linarith [condSeqSetProb_le_one W (x n) (sharpCondTypicalSet W (x n))]
          · rw [min_eq_right h]
            norm_num
        linarith
      have h1pos : 0 < 1 - min (δ n) (1 / 2) := by linarith [min_le_right (δ n) (1 / 2)]
      have hln : 0 ≤ -Real.log (1 - min (δ n) (1 / 2)) :=
        neg_nonneg.mpr (Real.log_nonpos h1pos.le h1le)
      have hq_nn : 0 ≤ -Real.log (1 - min (δ n) (1 / 2)) / ((n : ℝ) * Real.log 2) :=
        div_nonneg hln (mul_pos hn_pos log_two_pos').le
      linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    have hub : Real.logb 2 ((sharpCondTypicalSet W (x n)).card : ℝ) / (n : ℝ) <
        typeCondEntropy W hn (x n) + α n := by
      rw [Real.logb, div_div, mul_comm (Real.log 2) (n : ℝ),
        div_lt_iff₀ (mul_pos hn_pos log_two_pos')]
      have hβ_eq : ((n : ℝ) * Real.log 2) * β n =
          (n : ℝ) * (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
            (4 * sharpEps n * Real.log ((Fintype.card Y : ℝ) + 2) +
              3 * Real.negMulLog (sharpEps n))) := by
        dsimp [β, C]
        have hne : Real.log 2 ≠ 0 := log_two_pos'.ne'
        field_simp
      have hγ_mul : 0 < ((n : ℝ) * Real.log 2) * γ n :=
        mul_pos (mul_pos hn_pos log_two_pos') hγ_pos
      dsimp [α]
      nlinarith
    exact ⟨hlb, hub⟩

end VolumeBounds

end Papers.arxiv_2609_15709

end
