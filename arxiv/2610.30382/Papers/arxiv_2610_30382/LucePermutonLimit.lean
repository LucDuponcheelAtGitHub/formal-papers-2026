module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30382.Defs
public import Papers.arxiv_2610_30382.ExponentialAndLuce
public import PaperLib.Probability.Permuton.Empirical
import all Papers.arxiv_2610_30382.Defs
import all Papers.arxiv_2610_30382.ExponentialAndLuce
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Permuton Limit of Luce Random Permutations (Theorem 1.4(a))

This module proves Theorem 1.4(a) (`th: Luce limit permuton`) of Borga and Dubach,
*The longest increasing subsequences of Luce permutations and permutons* (`arXiv:2610.30382`,
originally due to Borga, Chatterjee, and Diaconis): if the step functions `weightStepFn (θ n)`
converge almost everywhere on `[0, 1)` to a measurable positive function `f`, then the empirical
permutons of `Luce (θ n)` random permutations converge in probability in the weak topology on
`Permuton` to `lucePermuton f`.

## Main declarations

* `weightStepFn`: step-function encoding `f_n(y) = θ_n(⌊y n⌋)` on `[0, 1)`.
* `luce_empiricalPermuton_rect_tendstoInProb`: convergence in probability of lower-left rectangle
  masses `[0, a] × [0, b]`.
* `luce_empiricalPermuton_integral_tendstoInProb`: convergence in probability of integrals of
  arbitrary bounded continuous test functions on `ℝ × ℝ`.
* `luce_limit_permuton`: convergence in probability in the `Permuton` weak topology.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal Topology BigOperators BoundedContinuousFunction

/-! ### 0. Elementary Finite-Sum Integration and Limit Helpers -/

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int := integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_sum_finset_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measureReal_mono_ae_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s t : Set α} (h : s ≤ᵐ[μ] t) :
    μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

/-! ### 1. Step-Function Representation of Weights -/

/-- Step-function representation $f_n(y) = \theta_{\lfloor y n \rfloor}$ of a finite weight
vector $\theta : \mathrm{Fin}\, n \to \mathbb{R}$ on $[0, 1)$, extended by $0$ outside $[0, 1)$. -/
noncomputable def weightStepFn {n : ℕ} (θ : Fin n → ℝ) (y : ℝ) : ℝ :=
  if h : 0 ≤ y ∧ ⌊y * (n : ℝ)⌋₊ < n then θ ⟨⌊y * (n : ℝ)⌋₊, h.2⟩ else 0

lemma weightStepFn_def {n : ℕ} (θ : Fin n → ℝ) (y : ℝ) :
    weightStepFn θ y =
      if h : 0 ≤ y ∧ ⌊y * (n : ℝ)⌋₊ < n then θ ⟨⌊y * (n : ℝ)⌋₊, h.2⟩ else 0 := by
  rfl

private lemma weightStepFn_eq_of_mem_cell {n : ℕ} (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    {y : ℝ} (hy : y ∈ Ico ((i : ℝ) / ((n + 1 : ℕ) : ℝ)) (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ))) :
    weightStepFn θ y = θ i := by
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hy0 : 0 ≤ y := le_trans (div_nonneg (Nat.cast_nonneg _) hm.le) hy.1
  have hfl : ⌊y * ((n + 1 : ℕ) : ℝ)⌋₊ = i.val :=
    (Nat.floor_eq_iff (mul_nonneg hy0 hm.le)).mpr
      ⟨(div_le_iff₀ hm).mp hy.1, (lt_div_iff₀ hm).mp hy.2⟩
  rw [weightStepFn_def, dite_eq_left ⟨hy0, hfl ▸ i.isLt⟩]
  exact congrArg θ (Fin.ext hfl)

private lemma weightStepFn_pos_of_mem_Ico {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (hθ : ∀ i, 0 < θ i) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    0 < weightStepFn θ y := by
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlt : ⌊y * ((n + 1 : ℕ) : ℝ)⌋₊ < n + 1 :=
    (Nat.floor_lt (mul_nonneg hy.1 hm.le)).mpr (by nlinarith [hy.2])
  rw [weightStepFn_def, dite_eq_left ⟨hy.1, hlt⟩]
  exact hθ _

private lemma measurable_weightStepFn {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    Measurable (weightStepFn θ) := by
  have heq : weightStepFn θ = fun y ↦ ∑ i : Fin (n + 1),
      (Ico ((i : ℝ) / ((n + 1 : ℕ) : ℝ)) (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ))).indicator
        (fun _ ↦ θ i) y := by
    funext y
    have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    by_cases h : 0 ≤ y ∧ ⌊y * ((n + 1 : ℕ) : ℝ)⌋₊ < n + 1
    · let idx : Fin (n + 1) := ⟨⌊y * ((n + 1 : ℕ) : ℝ)⌋₊, h.2⟩
      have hmem : y ∈ Ico ((idx : ℝ) / ((n + 1 : ℕ) : ℝ))
          (((idx : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) :=
        ⟨(div_le_iff₀ hm).mpr (Nat.floor_le (mul_nonneg h.1 hm.le)),
          (lt_div_iff₀ hm).mpr (Nat.lt_floor_add_one _)⟩
      rw [weightStepFn_eq_of_mem_cell θ idx hmem, Finset.sum_eq_single idx]
      · exact (Set.indicator_of_mem hmem (fun _ ↦ θ idx)).symm
      · intro j _ hj
        refine Set.indicator_of_notMem (fun hjmem ↦ hj (Fin.ext ?_)) (fun _ ↦ θ j)
        exact ((Nat.floor_eq_iff (mul_nonneg h.1 hm.le)).mpr
          ⟨(div_le_iff₀ hm).mp hjmem.1, (lt_div_iff₀ hm).mp hjmem.2⟩).symm
      · intro hnot; exact absurd (Finset.mem_univ idx) hnot
    · rw [weightStepFn_def, dite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun hj ↦ h ?_) (fun _ ↦ θ j)
      have hy0 : 0 ≤ y := le_trans (div_nonneg (Nat.cast_nonneg _) hm.le) hj.1
      have hfl : ⌊y * ((n + 1 : ℕ) : ℝ)⌋₊ = j.val :=
        (Nat.floor_eq_iff (mul_nonneg hy0 hm.le)).mpr
          ⟨(div_le_iff₀ hm).mp hj.1, (lt_div_iff₀ hm).mp hj.2⟩
      exact ⟨hy0, hfl ▸ j.isLt⟩
  rw [heq]
  exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico

/-! ### 2. Convergence in Probability Algebra -/

private lemma tendstoInProbConst_const {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (c : ℝ) :
    TendstoInProbConst P (fun _ _ ↦ c) c := by
  intro δ hδ
  have hemp : ∀ n, {ω : Ω n | δ ≤ |c - c|} = ∅ := fun n ↦ by ext ω; simp [not_le.mpr hδ]
  simp_rw [hemp, measureReal_empty]
  exact tendsto_const_nhds

private lemma tendstoInProbConst_add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X Y : ∀ n, Ω n → ℝ} {x y : ℝ}
    (hX : TendstoInProbConst P X x) (hY : TendstoInProbConst P Y y) :
    TendstoInProbConst P (fun n ω ↦ X n ω + Y n ω) (x + y) := by
  intro δ hδ
  have hsub : ∀ n, {ω : Ω n | δ ≤ |(X n ω + Y n ω) - (x + y)|} ⊆
      {ω | δ / 2 ≤ |X n ω - x|} ∪ {ω | δ / 2 ≤ |Y n ω - y|} := fun n ω hω ↦ by
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hnot; push Not at hnot
    have htri : |(X n ω + Y n ω) - (x + y)| ≤ |X n ω - x| + |Y n ω - y| := by
      rw [show (X n ω + Y n ω) - (x + y) = (X n ω - x) + (Y n ω - y) by ring]
      exact abs_add_le _ _
    linarith
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _))
    (by simpa using (hX (δ / 2) (half_pos hδ)).add (hY (δ / 2) (half_pos hδ)))

private lemma tendstoInProbConst_sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X Y : ∀ n, Ω n → ℝ} {x y : ℝ}
    (hX : TendstoInProbConst P X x) (hY : TendstoInProbConst P Y y) :
    TendstoInProbConst P (fun n ω ↦ X n ω - Y n ω) (x - y) := by
  have hneg : TendstoInProbConst P (fun n ω ↦ -Y n ω) (-y) := fun δ hδ ↦ by
    have heq : ∀ n, {ω : Ω n | δ ≤ |-Y n ω - -y|} = {ω | δ ≤ |Y n ω - y|} := fun n ↦ by
      ext ω; simp only [mem_ofPred_eq, show -Y n ω - -y = -(Y n ω - y) by ring, abs_neg]
    simp_rw [heq]; exact hY δ hδ
  simpa only [sub_eq_add_neg] using tendstoInProbConst_add hX hneg

private lemma tendstoInProbConst_const_mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {x : ℝ} (c : ℝ)
    (hX : TendstoInProbConst P X x) :
    TendstoInProbConst P (fun n ω ↦ c * X n ω) (c * x) := by
  by_cases hc : c = 0
  · subst hc; simpa using tendstoInProbConst_const (P := P) 0
  · intro δ hδ
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have heq : ∀ n, {ω : Ω n | δ ≤ |c * X n ω - c * x|} = {ω | δ / |c| ≤ |X n ω - x|} :=
      fun n ↦ by
        ext ω; simp only [mem_ofPred_eq]
        rw [← mul_sub, abs_mul, div_le_iff₀' hc_pos]
    simp_rw [heq]
    exact hX (δ / |c|) (div_pos hδ hc_pos)

private lemma tendstoInProbConst_finset_sum {ι : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    (s : Finset ι) (X : ι → ∀ n, Ω n → ℝ) (x : ι → ℝ)
    (hX : ∀ i ∈ s, TendstoInProbConst P (X i) (x i)) :
    TendstoInProbConst P (fun n ω ↦ ∑ i ∈ s, X i n ω) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoInProbConst_const (P := P) 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact tendstoInProbConst_add (hX a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

/-! ### 3. Exponential Empirical Count `G_n(a, x)` and Law of Large Numbers -/

private noncomputable def expCountFn (n : ℕ) (a x : ℝ) (y : Fin (n + 1) → ℝ) : ℝ :=
  (((n + 1 : ℕ) : ℝ)⁻¹) *
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℝ) < a * ((n + 1 : ℕ) : ℝ)),
      (Iic x).indicator (fun _ ↦ (1 : ℝ)) (y i)

private lemma filter_lt_mul_props (n : ℕ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    let S := Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℝ) < a * ((n + 1 : ℕ) : ℝ))
    (∀ i : Fin (n + 1), i ∈ S ↔ i.val < S.card) ∧
    a ≤ (S.card : ℝ) / ((n + 1 : ℕ) : ℝ) ∧
    (S.card : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 ∧
    (S.card : ℝ) / ((n + 1 : ℕ) : ℝ) - a ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by
  intro S
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcard_le : S.card ≤ n + 1 := (Finset.card_le_univ S).trans (by simp)
  have hcard_init : ∀ k ≤ n + 1,
      (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < k).card = k := fun k hk ↦ by
    let emb : Fin k ↪ Fin (n + 1) :=
      ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        fun u v h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have himg : (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < k) = Finset.univ.map emb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun h ↦ ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [himg, Finset.card_map, Finset.card_fin]
  have hS_eq : S = Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val < S.card) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : Finset.Iic i ⊆ S := fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact lt_of_le_of_lt (Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj))) hi
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this; omega
    · exact (hcard_init S.card hcard_le).le
  have hinit : ∀ i : Fin (n + 1), i ∈ S ↔ i.val < S.card := fun i ↦ by
    conv_lhs => rw [hS_eq]
    simp
  have hba : a ≤ (S.card : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hm]
    by_cases hfull : S.card = n + 1
    · rw [hfull]; nlinarith [ha.2]
    · have hnot : (⟨S.card, lt_of_le_of_ne hcard_le hfull⟩ : Fin (n + 1)) ∉ S :=
        mt (hinit _).mp (lt_irrefl _)
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hnot
  have hb1 : (S.card : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hm]; exact_mod_cast hcard_le
  have hdiff : (S.card : ℝ) / ((n + 1 : ℕ) : ℝ) - a ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by
    by_cases h0 : S.card = 0
    · rw [h0, Nat.cast_zero, zero_div] at hba ⊢
      rw [le_antisymm hba ha.1, sub_zero]; positivity
    · have hpos : 0 < S.card := Nat.pos_of_ne_zero h0
      have hmem : (⟨S.card - 1, by omega⟩ : Fin (n + 1)) ∈ S := (hinit _).mpr (by dsimp; omega)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rw [Nat.cast_sub hpos, Nat.cast_one] at hmem
      have h2 := (div_lt_div_iff_of_pos_right hm).mpr (by linarith :
        (S.card : ℝ) - a * ((n + 1 : ℕ) : ℝ) < 1)
      rw [sub_div, mul_div_cancel_right₀ _ hm.ne', one_div] at h2
      exact h2.le
  exact ⟨hinit, hba, hb1, hdiff⟩

private lemma integral_eval_Iic_indicator {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : ∀ i, 0 < θ i)
    (i : Fin (n + 1)) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y, (Iic x).indicator (fun _ ↦ (1 : ℝ)) (y i)
        ∂(Measure.pi fun j : Fin (n + 1) ↦ expMeasure (θ j)) =
      1 - Real.exp (-x * θ i) := by
  have _ : ∀ j, IsProbabilityMeasure (expMeasure (θ j)) := fun j ↦
    isProbabilityMeasure_expMeasure (hθ j)
  have hmap : (Measure.pi fun j : Fin (n + 1) ↦ expMeasure (θ j)).map (Function.eval i) =
      expMeasure (θ i) := (measurePreserving_eval _ i).map_eq
  have htr : ∫ y, (Iic x).indicator (fun _ ↦ (1 : ℝ)) (Function.eval i y)
        ∂(Measure.pi fun j : Fin (n + 1) ↦ expMeasure (θ j)) =
      ∫ t, (Iic x).indicator (fun _ ↦ (1 : ℝ)) t ∂(expMeasure (θ i)) := by
    rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable]
  rw [show (fun y : Fin (n + 1) → ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) (y i)) =
      fun y ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) (Function.eval i y) from rfl, htr,
    integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
    ← cdf_eq_real, cdf_expMeasure_eq (hθ i), ite_eq_left hx]
  ring_nf

private lemma integral_expCountFn {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : ∀ i, 0 < θ i)
    (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y, expCountFn n a x y ∂(Measure.pi fun i : Fin (n + 1) ↦ expMeasure (θ i)) =
      (((n + 1 : ℕ) : ℝ)⁻¹) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℝ) < a * ((n + 1 : ℕ) : ℝ)),
          (1 - Real.exp (-x * θ i)) := by
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ i)
  have hint : ∀ i : Fin (n + 1), Integrable
      (fun y : Fin (n + 1) → ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) (y i))
      (Measure.pi fun j : Fin (n + 1) ↦ expMeasure (θ j)) := fun i ↦
    Integrable.mono' (integrable_const (1 : ℝ))
      ((measurable_const.indicator measurableSet_Iic).comp
        (measurable_pi_apply i)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by by_cases hy : y i ∈ Iic x <;> simp [hy])
  unfold expCountFn
  rw [integral_const_mul, integral_sum_finset _ (fun i _ ↦ hint i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_eval_Iic_indicator hθ i hx

private lemma variance_expCountFn_le {n : ℕ} {θ : Fin (n + 1) → ℝ} (hθ : ∀ i, 0 < θ i)
    (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    let P := Measure.pi fun i : Fin (n + 1) ↦ expMeasure (θ i)
    let μ := ∫ y, expCountFn n a x y ∂P
    ∫ y, (expCountFn n a x y - μ) ^ 2 ∂P ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by
  intro P μ
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ i)
  let S := Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℝ) < a * ((n + 1 : ℕ) : ℝ))
  let p : Fin (n + 1) → ℝ := fun i ↦ 1 - Real.exp (-x * θ i)
  let Z : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i y ↦
    (Iic x).indicator (fun _ ↦ (1 : ℝ)) (y i) - p i
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    ((measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)).sub
      measurable_const
  have hZ_bdd : ∀ i y, |Z i y| ≤ 1 := fun i y ↦ by
    have hp0 : 0 ≤ p i := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hθ i]))
    have hp1 : p i ≤ 1 := by linarith [Real.exp_pos (-x * θ i)]
    dsimp only [Z]
    by_cases hy : y i ∈ Iic x
    · rw [Set.indicator_of_mem hy, abs_le]; constructor <;> linarith
    · rw [Set.indicator_of_notMem hy, abs_le]; constructor <;> linarith
  have hZ_mean : ∀ i, ∫ y, Z i y ∂P = 0 := fun i ↦ by
    have hint_ind : Integrable (fun y : Fin (n + 1) → ℝ ↦
        (Iic x).indicator (fun _ ↦ (1 : ℝ)) (y i)) P :=
      Integrable.mono' (integrable_const (1 : ℝ))
        ((measurable_const.indicator measurableSet_Iic).comp
          (measurable_pi_apply i)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by by_cases hy : y i ∈ Iic x <;> simp [hy])
    dsimp only [Z, P]
    rw [integral_sub hint_ind (integrable_const (p i)), integral_const, probReal_univ, one_smul,
      integral_eval_Iic_indicator hθ i hx, sub_self]
  have hZ_indep : iIndepFun Z P :=
    iIndepFun_pi (μ := fun i : Fin (n + 1) ↦ expMeasure (θ i))
      (X := fun i t ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) t - p i)
      (fun i ↦ ((measurable_const.indicator measurableSet_Iic).sub measurable_const).aemeasurable)
  have hZ_prod_int : ∀ i j, Integrable (fun y ↦ Z i y * Z j y) P := fun i j ↦
    Integrable.mono' (integrable_const (1 : ℝ))
      ((hZ_meas i).mul (hZ_meas j)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hZ_bdd i y, hZ_bdd j y, abs_nonneg (Z i y), abs_nonneg (Z j y)])
  have hZ_cross : ∀ i j, i ≠ j → ∫ y, Z i y * Z j y ∂P = 0 := fun i j hij ↦ by
    have hmul := (hZ_indep.indepFun hij).integral_mul_eq_mul_integral
      (hZ_meas i).aestronglyMeasurable (hZ_meas j).aestronglyMeasurable
    change ∫ y, Z i y * Z j y ∂P = (∫ y, Z i y ∂P) * (∫ y, Z j y ∂P) at hmul
    rw [hmul, hZ_mean i, zero_mul]
  have hdiff : ∀ y, (expCountFn n a x y - μ) ^ 2 =
      ((((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 * ∑ i ∈ S, ∑ j ∈ S, Z i y * Z j y := fun y ↦ by
    have hsub : expCountFn n a x y - μ = (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ i ∈ S, Z i y := by
      rw [show μ = (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ i ∈ S, p i from integral_expCountFn hθ a hx]
      unfold expCountFn; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, mul_pow, pow_two (∑ i ∈ S, Z i y), Finset.sum_mul_sum]
  simp_rw [hdiff]
  rw [integral_const_mul, integral_sum_finset _ (fun i _ ↦ integrable_sum_finset _ fun j _ ↦
    hZ_prod_int i j)]
  have hinner : ∀ i ∈ S, (∫ y, ∑ j ∈ S, Z i y * Z j y ∂P) ≤ 1 := fun i hi ↦ by
    rw [integral_sum_finset _ (fun j _ ↦ hZ_prod_int i j), Finset.sum_eq_single i]
    · calc
        ∫ y, Z i y * Z i y ∂P ≤ ∫ _y, (1 : ℝ) ∂P :=
          integral_mono (hZ_prod_int i i) (integrable_const 1) fun y ↦ by
            nlinarith [hZ_bdd i y, abs_nonneg (Z i y), sq_abs (Z i y)]
        _ = 1 := by simp
    · intro j _ hji; exact hZ_cross i j hji.symm
    · intro hni; exact absurd hi hni
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcard : (S.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  calc
    ((((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 * ∑ i ∈ S, ∫ y, ∑ j ∈ S, Z i y * Z j y ∂P
      ≤ ((((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 * ∑ _i ∈ S, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (sq_nonneg _)
    _ = ((((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 * (S.card : ℝ) := by simp
    _ ≤ ((((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 * ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (sq_nonneg _)
    _ = (((n + 1 : ℕ) : ℝ))⁻¹ := by field_simp [hm.ne']

private lemma sum_step_eq_setIntegral_Ico {n : ℕ} (θ : Fin (n + 1) → ℝ)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    let S := Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℝ) < a * ((n + 1 : ℕ) : ℝ))
    (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ i ∈ S, (1 - Real.exp (-x * θ i)) =
      ∫ t in Ico (0 : ℝ) ((S.card : ℝ) / ((n + 1 : ℕ) : ℝ)),
        (1 - Real.exp (-x * weightStepFn θ t)) := by
  intro S
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hinit := (filter_lt_mul_props n ha).1
  let cell : Fin (n + 1) → Set ℝ := fun i ↦
    Ico ((i : ℝ) / ((n + 1 : ℕ) : ℝ)) (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ))
  have hunion : Ico (0 : ℝ) ((S.card : ℝ) / ((n + 1 : ℕ) : ℝ)) = ⋃ i ∈ S, cell i := by
    ext t; simp only [mem_Ico, mem_iUnion, cell]
    constructor
    · rintro ⟨ht0, ht1⟩
      have hfl_lt : ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ < S.card :=
        (Nat.floor_lt (mul_nonneg ht0 hm.le)).mpr ((lt_div_iff₀ hm).mp ht1)
      let i : Fin (n + 1) :=
        ⟨⌊t * ((n + 1 : ℕ) : ℝ)⌋₊, lt_of_lt_of_le hfl_lt ((Finset.card_le_univ S).trans (by simp))⟩
      exact ⟨i, (hinit i).mpr hfl_lt,
        (div_le_iff₀ hm).mpr (Nat.floor_le (mul_nonneg ht0 hm.le)),
        (lt_div_iff₀ hm).mpr (Nat.lt_floor_add_one _)⟩
    · rintro ⟨i, hi, h1, h2⟩
      have hi1 : (i : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ((hinit i).mp hi)
      exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm.le) h1,
        lt_of_lt_of_le h2 (div_le_div_of_nonneg_right hi1 hm.le)⟩
  have hdisj : (S : Set (Fin (n + 1))).PairwiseDisjoint cell := fun i _ j _ hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro t hti htj
    have ht0 : 0 ≤ t * ((n + 1 : ℕ) : ℝ) :=
      le_trans (Nat.cast_nonneg _) ((div_le_iff₀ hm).mp hti.1)
    have h1 := (Nat.floor_eq_iff ht0).mpr ⟨(div_le_iff₀ hm).mp hti.1, (lt_div_iff₀ hm).mp hti.2⟩
    have h2 := (Nat.floor_eq_iff ht0).mpr ⟨(div_le_iff₀ hm).mp htj.1, (lt_div_iff₀ hm).mp htj.2⟩
    exact hij (Fin.ext (h1.symm.trans h2))
  have hint_cell : ∀ i ∈ S,
      IntegrableOn (fun t ↦ 1 - Real.exp (-x * weightStepFn θ t)) (cell i) := fun i _ ↦
    (integrableOn_const (C := 1 - Real.exp (-x * θ i)) (hs := measure_Ico_lt_top.ne)).congr_fun
      (fun t ht ↦ by dsimp only; rw [weightStepFn_eq_of_mem_cell θ i ht]) measurableSet_Ico
  rw [hunion, integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ico) hdisj hint_cell,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by
      rw [weightStepFn_eq_of_mem_cell θ i ht],
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
    show (((i : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) - ((i : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      (((n + 1 : ℕ) : ℝ)⁻¹) by field_simp [hm.ne']; ring,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le)]

private lemma expCountFn_tendstoInProb
    {θ : ∀ n : ℕ, Fin (n + 1) → ℝ} (hθ : ∀ n i, 0 < θ n i)
    {f : ℝ → ℝ} (hconv : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun n ↦ weightStepFn (θ n) y) atTop (𝓝 (f y)))
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    TendstoInProbConst
      (fun n ↦ Measure.pi fun i : Fin (n + 1) ↦ expMeasure (θ n i))
      (fun n y ↦ expCountFn n a x y)
      (∫ t in Ico (0 : ℝ) a, (1 - Real.exp (-x * f t))) := by
  let L := ∫ t in Ico (0 : ℝ) a, (1 - Real.exp (-x * f t))
  let P : ∀ n, Measure (Fin (n + 1) → ℝ) := fun n ↦
    Measure.pi fun i : Fin (n + 1) ↦ expMeasure (θ n i)
  let μ : ℕ → ℝ := fun n ↦ ∫ y, expCountFn n a x y ∂(P n)
  have hinv_zero : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1))
  have hstep_norm : ∀ n t, t ∈ Ico (0 : ℝ) 1 → ‖1 - Real.exp (-x * weightStepFn (θ n) t)‖ ≤ 1 := by
    intro n t ht
    have hpos := weightStepFn_pos_of_mem_Ico (hθ n) ht
    have hle1 : Real.exp (-x * weightStepFn (θ n) t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith [Real.exp_pos (-x * weightStepFn (θ n) t)]
  have hμ_tendsto : Tendsto μ atTop (𝓝 L) := by
    have hmain : Tendsto
        (fun n ↦ ∫ t in Ico (0 : ℝ) a, (1 - Real.exp (-x * weightStepFn (θ n) t)))
        atTop (𝓝 L) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (measurable_const.sub
          ((measurable_const.mul (measurable_weightStepFn (θ n))).exp)).aestronglyMeasurable)
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne))
        (fun n ↦ by filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
                    exact hstep_norm n t ⟨ht.1, ht.2.trans_le ha.2⟩) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ico_subset_Ico_right ha.2) hconv]
        with t ht
      exact tendsto_const_nhds.sub
        (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul ht))
    have hrem : Tendsto (fun n : ℕ ↦
        μ n - ∫ t in Ico (0 : ℝ) a, (1 - Real.exp (-x * weightStepFn (θ n) t))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) ?_ hinv_zero
      filter_upwards with n
      obtain ⟨_, hba, hb1, hdiff⟩ := filter_lt_mul_props n ha
      let S := Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℝ) < a * ((n + 1 : ℕ) : ℝ))
      let g : ℝ → ℝ := fun t ↦ 1 - Real.exp (-x * weightStepFn (θ n) t)
      have hg_int : ∀ c ∈ Icc (0 : ℝ) 1, IntegrableOn g (Ico 0 c) := fun c hc ↦
        Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne))
          (measurable_const.sub ((measurable_const.mul
            (measurable_weightStepFn (θ n))).exp)).aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
              exact hstep_norm n t ⟨ht.1, ht.2.trans_le hc.2⟩)
      have htail_int : IntegrableOn g (Ico a ((S.card : ℝ) / ((n + 1 : ℕ) : ℝ))) :=
        (hg_int _ ⟨ha.1.trans hba, hb1⟩).mono_set (Ico_subset_Ico_left ha.1)
      have hsub_eq : μ n - ∫ t in Ico (0 : ℝ) a, g t =
          ∫ t in Ico a ((S.card : ℝ) / ((n + 1 : ℕ) : ℝ)), g t := by
        dsimp only [μ, P]
        rw [integral_expCountFn (hθ n) a hx, sum_step_eq_setIntegral_Ico (θ n) ha x,
          ← Ico_union_Ico_eq_Ico ha.1 hba,
          setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico (hg_int a ha) htail_int,
          add_sub_cancel_left]
      rw [hsub_eq]
      calc
        ‖∫ t in Ico a ((S.card : ℝ) / ((n + 1 : ℕ) : ℝ)), g t‖
          ≤ ∫ t in Ico a ((S.card : ℝ) / ((n + 1 : ℕ) : ℝ)), (1 : ℝ) :=
            (norm_integral_le_integral_norm _).trans (integral_mono_ae htail_int.norm
              (integrableOn_const (hs := measure_Ico_lt_top.ne)) (by
                filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
                exact hstep_norm n t ⟨ha.1.trans ht.1, ht.2.trans_le hb1⟩))
        _ = (S.card : ℝ) / ((n + 1 : ℕ) : ℝ) - a := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hba)]
        _ ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := hdiff
    simpa [sub_add_cancel] using hrem.add hmain
  intro δ hδ
  have htail : Tendsto (fun n : ℕ ↦ ((δ / 2) ^ 2)⁻¹ * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ((δ / 2) ^ 2)⁻¹)).mul hinv_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htail
  have hev : ∀ᶠ n in atTop, |μ n - L| < δ / 2 :=
    (hμ_tendsto.eventually (Metric.ball_mem_nhds L (half_pos hδ))).mono fun n hn ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using hn
  filter_upwards [hev] with n hn
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ n i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ n i)
  have hsub : {y : Fin (n + 1) → ℝ | δ ≤ |expCountFn n a x y - L|} ⊆
      {y | (δ / 2) ^ 2 ≤ (expCountFn n a x y - μ n) ^ 2} := fun y hy ↦ by
    simp only [mem_ofPred_eq] at hy ⊢
    have htri : |expCountFn n a x y - L| ≤ |expCountFn n a x y - μ n| + |μ n - L| := by
      rw [show expCountFn n a x y - L = (expCountFn n a x y - μ n) + (μ n - L) by ring]
      exact abs_add_le _ _
    have hge : δ / 2 ≤ |expCountFn n a x y - μ n| := by linarith
    have hsq : (δ / 2) ^ 2 ≤ |expCountFn n a x y - μ n| ^ 2 := by nlinarith [half_pos hδ]
    rwa [sq_abs] at hsq
  have hmeas_G : Measurable (expCountFn n a x) := by
    unfold expCountFn
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i))
  have hint_sq : Integrable (fun y ↦ (expCountFn n a x y - μ n) ^ 2) (P n) := by
    have hbdd : ∀ y, |expCountFn n a x y| ≤ 1 := fun y ↦ by
      unfold expCountFn
      have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦
          (i : ℝ) < a * ((n + 1 : ℕ) : ℝ)), (Iic x).indicator (fun _ ↦ (1 : ℝ)) (y i) :=
        Finset.sum_nonneg fun i _ ↦ by by_cases h : y i ∈ Iic x <;> simp [h]
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hm.le) hnn)]
      have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦
          (i : ℝ) < a * ((n + 1 : ℕ) : ℝ)), (Iic x).indicator (fun _ ↦ (1 : ℝ)) (y i) ≤
          ((n + 1 : ℕ) : ℝ) :=
        (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
          by_cases h : y i ∈ Iic x <;> simp [h]).trans (by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast (Finset.card_le_univ _).trans (by simp))
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hm.le)).trans_eq (inv_mul_cancel₀ hm.ne')
    refine Integrable.mono' (integrable_const ((1 + |μ n|) ^ 2))
      ((hmeas_G.sub measurable_const).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |expCountFn n a x y - μ n| ≤ 1 + |μ n| := by
      linarith [abs_sub (expCountFn n a x y) (μ n), hbdd y]
    nlinarith [abs_nonneg (expCountFn n a x y - μ n), sq_abs (expCountFn n a x y - μ n)]
  have hpos2 : 0 < (δ / 2) ^ 2 := sq_pos_of_pos (half_pos hδ)
  calc
    (P n).real {y | δ ≤ |expCountFn n a x y - L|}
      ≤ (P n).real {y | (δ / 2) ^ 2 ≤ (expCountFn n a x y - μ n) ^ 2} := measureReal_mono hsub
    _ ≤ ((δ / 2) ^ 2)⁻¹ * ∫ y, (expCountFn n a x y - μ n) ^ 2 ∂(P n) := by
        rw [inv_mul_eq_div, le_div_iff₀' hpos2]
        exact mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall fun y ↦ sq_nonneg _) hint_sq ((δ / 2) ^ 2)
    _ ≤ ((δ / 2) ^ 2)⁻¹ * (((n + 1 : ℕ) : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (variance_expCountFn_le (hθ n) a hx) (inv_nonneg.mpr hpos2.le)

/-! ### 4. Rectangle Mass of `lucePermutonMeasure f` -/

private lemma lucePermutonMeasure_real_rect_cdf {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    (lucePermutonMeasure f).real (Icc 0 a ×ˢ Icc 0 (luceCdf f x)) =
      ∫ t in Ico (0 : ℝ) a, (1 - Real.exp (-x * f t)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hFmeas : Measurable (luceCdf f) := by
    rw [show luceCdf f = fun z ↦ 1 - ∫ t in Ioc (0 : ℝ) 1, Real.exp (-z * f t) from funext fun z ↦
      by rw [luceCdf_def, intervalIntegral.integral_of_le zero_le_one]]
    exact measurable_const.sub ((((measurable_fst.neg).mul
      (hf_meas.comp measurable_snd)).exp).stronglyMeasurable.integral_prod_right'.measurable)
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, luceCdf f (p.2 / f p.1))
  have hφ : Measurable φ := measurable_fst.prodMk
    (hFmeas.comp (measurable_snd.div (hf_meas.comp measurable_fst)))
  have hmr : MeasurableSet (Icc 0 a ×ˢ Icc 0 (luceCdf f x)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hcalc : lucePermutonMeasure f (Icc 0 a ×ˢ Icc 0 (luceCdf f x)) =
      ∫⁻ u in Ico (0 : ℝ) a, ENNReal.ofReal (1 - Real.exp (-x * f u)) := by
    rw [lucePermutonMeasure_def, Measure.map_apply hφ hmr, Measure.prod_apply (hφ hmr)]
    have hne_a : ∀ᵐ u ∂unitUniformMeasure, u ≠ a := by
      rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton a
    have hslice : ∀ᵐ u ∂unitUniformMeasure,
        expMeasure 1 (Prod.mk u ⁻¹' (φ ⁻¹' (Icc 0 a ×ˢ Icc 0 (luceCdf f x)))) =
          (Ico (0 : ℝ) a).indicator (fun u ↦ ENNReal.ofReal (1 - Real.exp (-x * f u))) u := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure, hne_a] with u hu hne
      have hfu := hf_pos u ⟨hu.1.le, hu.2⟩
      by_cases hua : u < a
      · rw [Set.indicator_of_mem (show u ∈ Ico (0 : ℝ) a from ⟨hu.1.le, hua⟩)]
        have hae_e : Prod.mk u ⁻¹' (φ ⁻¹' (Icc 0 a ×ˢ Icc 0 (luceCdf f x))) =ᵐ[expMeasure 1]
            Iic (x * f u) := by
          filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
          simp only [mem_preimage, mem_prod, mem_Icc, φ, mem_Iic]
          have hge0 : 0 ≤ luceCdf f (e / f u) := by
            rw [← luceCdf_zero f]
            exact (strictMonoOn_luceCdf hf_meas hf_pos).monotoneOn le_rfl
              (div_pos he hfu).le (div_pos he hfu).le
          rw [(strictMonoOn_luceCdf hf_meas hf_pos).le_iff_le (div_pos he hfu).le hx,
            div_le_iff₀ hfu]
          exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨⟨hu.1.le, hua.le⟩, hge0, h⟩⟩
        rw [measure_congr hae_e, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
          ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_left (mul_nonneg hx hfu.le),
          one_mul, neg_mul]
      · rw [Set.indicator_of_notMem (show u ∉ Ico (0 : ℝ) a from fun h ↦ hua h.2)]
        have hgt : a < u := lt_of_le_of_ne (not_lt.mp hua) hne.symm
        have hemp : Prod.mk u ⁻¹' (φ ⁻¹' (Icc 0 a ×ˢ Icc 0 (luceCdf f x))) = ∅ := by
          ext e; simp only [mem_preimage, mem_prod, mem_Icc, mem_empty_iff_false, iff_false, φ]
          rintro ⟨⟨_, hle⟩, _⟩; linarith
        rw [hemp, measure_empty]
    rw [lintegral_congr_ae hslice, lintegral_indicator measurableSet_Ico,
      unitUniformMeasure_def, Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl ha.2))]
  have hint : IntegrableOn (fun t ↦ 1 - Real.exp (-x * f t)) (Ico (0 : ℝ) a) := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne))
      (measurable_const.sub ((measurable_const.mul hf_meas).exp)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have hft := hf_pos t ⟨ht.1, ht.2.trans_le ha.2⟩
    have hle1 : Real.exp (-x * f t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith [Real.exp_pos (-x * f t)]
  have hnn : 0 ≤ᵐ[volume.restrict (Ico (0 : ℝ) a)] fun t ↦ 1 - Real.exp (-x * f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have hft := hf_pos t ⟨ht.1, ht.2.trans_le ha.2⟩
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [Measure.real, hcalc, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

private lemma permuton_rect_sub_le {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ)
    {a b₁ b₂ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ ≤ 1) :
    μ.real (Icc 0 a ×ˢ Icc 0 b₂) - μ.real (Icc 0 a ×ˢ Icc 0 b₁) ≤ b₂ - b₁ := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hsub : Icc 0 a ×ˢ Icc 0 b₁ ⊆ Icc 0 a ×ˢ Icc 0 b₂ :=
    prod_mono Subset.rfl (Icc_subset_Icc_right hb)
  rw [← measureReal_sdiff hsub (measurableSet_Icc.prod measurableSet_Icc)]
  have hinc : (Icc 0 a ×ˢ Icc 0 b₂) \ (Icc 0 a ×ˢ Icc 0 b₁) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc b₁ b₂ := by
    rintro ⟨u, v⟩ ⟨⟨⟨hu0, hua⟩, ⟨hv0, hv2⟩⟩, hnot⟩
    refine ⟨⟨hu0, hua.trans ha.2⟩, ?_, hv2⟩
    by_contra hlt
    exact hnot ⟨⟨hu0, hua⟩, ⟨hv0, (not_le.mp hlt).le⟩⟩
  exact (measureReal_mono hinc).trans_eq (hμ.measureReal_Icc_prod_Icc_snd hb₁ hb hb₂)

/-! ### 5. Empirical Permuton Rectangle Approximation and Order-Statistic Sandwich -/

private noncomputable def discreteRectCount {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (a b : ℝ) : ℝ :=
  (((n + 1 : ℕ) : ℝ)⁻¹) *
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℝ) < a * ((n + 1 : ℕ) : ℝ)),
      if (σ i : ℝ) < b * ((n + 1 : ℕ) : ℝ) then (1 : ℝ) else 0

private lemma abs_empiricalPermuton_rect_sub_discreteRectCount_le
    {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |(empiricalPermuton σ).toMeasure.real (Icc 0 a ×ˢ Icc 0 b) - discreteRectCount σ a b| ≤
      2 * (((n + 1 : ℕ) : ℝ))⁻¹ := by
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  let c : Fin (n + 1) → ℝ := fun i ↦
    (ENNReal.ofReal m • volume.restrict (empiricalCell (n + 1) i (σ i))).real
      (Icc 0 a ×ˢ Icc 0 b)
  let ind : Fin (n + 1) → ℝ := fun i ↦
    if (i : ℝ) < a * m ∧ (σ i : ℝ) < b * m then m⁻¹ else 0
  have hR_eq : (empiricalPermuton σ).toMeasure.real (Icc 0 a ×ˢ Icc 0 b) =
      ∑ i : Fin (n + 1), c i := by
    rw [toMeasure_empiricalPermuton, empiricalPermutonMeasure_def, Measure.real]
    have hsum_apply : ∀ s : Finset (Fin (n + 1)),
        (∑ i ∈ s, ENNReal.ofReal m • volume.restrict (empiricalCell (n + 1) i (σ i)))
          (Icc 0 a ×ˢ Icc 0 b) =
        ∑ i ∈ s, (ENNReal.ofReal m • volume.restrict (empiricalCell (n + 1) i (σ i)))
          (Icc 0 a ×ˢ Icc 0 b) := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, add_apply, ih]
    rw [hsum_apply]
    refine ENNReal.toReal_sum fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono inter_subset_right).trans_lt ?_).ne
    rw [volume_empiricalCell]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hN_eq : discreteRectCount σ a b = ∑ i : Fin (n + 1), ind i := by
    unfold discreteRectCount
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [ind, m]
    split_ifs <;> first | tauto | ring
  have hc_bounds : ∀ i : Fin (n + 1), 0 ≤ c i ∧ c i ≤ m⁻¹ := fun i ↦ by
    refine ⟨measureReal_nonneg, ?_⟩
    dsimp only [c]
    rw [Measure.real, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
    have hmul : ENNReal.ofReal m * volume (Icc 0 a ×ˢ Icc 0 b ∩ empiricalCell (n + 1) i (σ i)) ≤
        ENNReal.ofReal m⁻¹ := by
      calc
        _ ≤ ENNReal.ofReal m * volume (empiricalCell (n + 1) i (σ i)) := by
          gcongr; exact inter_subset_right
        _ = ENNReal.ofReal m⁻¹ := by
          rw [volume_empiricalCell, ← mul_assoc, ← ENNReal.ofReal_mul hm.le,
            mul_inv_cancel₀ hm.ne', ENNReal.ofReal_one, one_mul]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul).trans
      (ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le)).le
  have hc_full : ∀ i : Fin (n + 1),
      (i : ℝ) + 1 ≤ a * m → (σ i : ℝ) + 1 ≤ b * m → c i = m⁻¹ := fun i hi hσi ↦ by
    have hsub : empiricalCell (n + 1) i (σ i) ⊆ Icc 0 a ×ˢ Icc 0 b := by
      rw [empiricalCell_def]
      rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      exact ⟨⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm.le) hu1,
          hu2.trans ((div_le_iff₀ hm).mpr hi)⟩,
        ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm.le) hv1,
          hv2.trans ((div_le_iff₀ hm).mpr hσi)⟩⟩
    dsimp only [c]
    rw [Measure.real, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc),
      inter_eq_right.mpr hsub, volume_empiricalCell, ← mul_assoc, ← ENNReal.ofReal_mul hm.le,
      mul_inv_cancel₀ hm.ne', ENNReal.ofReal_one, one_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le)]
  have hc_zero : ∀ i : Fin (n + 1), a * m ≤ (i : ℝ) ∨ b * m ≤ (σ i : ℝ) → c i = 0 := fun i h ↦ by
    dsimp only [c]
    rw [Measure.real, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc),
      empiricalCell_def, Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod]
    rcases h with ha_le | hb_le
    · have hv : volume (Icc 0 a ∩ Icc ((i : ℝ) / m) (((i : ℝ) + 1) / m)) = 0 := by
        rw [Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]
        exact (min_le_left _ _).trans (((le_div_iff₀ hm).mpr ha_le).trans (le_max_right _ _))
      rw [hv, zero_mul, mul_zero, ENNReal.toReal_zero]
    · have hv : volume (Icc 0 b ∩ Icc ((σ i : ℝ) / m) (((σ i : ℝ) + 1) / m)) = 0 := by
        rw [Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]
        exact (min_le_left _ _).trans (((le_div_iff₀ hm).mpr hb_le).trans (le_max_right _ _))
      rw [hv, mul_zero, mul_zero, ENNReal.toReal_zero]
  classical
  let bad := (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val = ⌊a * m⌋₊) ∪
    (Finset.univ.filter fun i : Fin (n + 1) ↦ (σ i).val = ⌊b * m⌋₊)
  have hbad_card : bad.card ≤ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_le_one.mpr fun _ hi _ hj ↦
        Fin.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
      (Finset.card_le_one.mpr fun _ hi _ hj ↦
        σ.injective (Fin.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))))
  have hgood : ∀ i : Fin (n + 1), i ∉ bad → c i - ind i = 0 := fun i hi ↦ by
    have hnot1 : i.val ≠ ⌊a * m⌋₊ := fun h ↦
      hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hnot2 : (σ i).val ≠ ⌊b * m⌋₊ := fun h ↦
      hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    by_cases hcond : (i : ℝ) < a * m ∧ (σ i : ℝ) < b * m
    · have hi1 : (i : ℝ) + 1 ≤ a * m := by
        by_contra hlt; push Not at hlt
        exact hnot1 ((Nat.floor_eq_iff (mul_nonneg ha.1 hm.le)).mpr ⟨hcond.1.le, hlt⟩).symm
      have hσ1 : (σ i : ℝ) + 1 ≤ b * m := by
        by_contra hlt; push Not at hlt
        exact hnot2 ((Nat.floor_eq_iff (mul_nonneg hb.1 hm.le)).mpr ⟨hcond.2.le, hlt⟩).symm
      rw [hc_full i hi1 hσ1, show ind i = m⁻¹ by simp [ind, hcond], sub_self]
    · rw [not_and_or, not_lt, not_lt] at hcond
      rw [hc_zero i hcond, show ind i = 0 by
        dsimp only [ind]
        rw [ite_eq_right fun h ↦ by rcases hcond with h' | h' <;> linarith [h.1, h.2]], sub_self]
  rw [hR_eq, hN_eq, ← Finset.sum_sub_distrib,
    show (∑ i : Fin (n + 1), (c i - ind i)) = ∑ i ∈ bad, (c i - ind i) from
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hgood i hi).symm]
  calc
    |∑ i ∈ bad, (c i - ind i)| ≤ ∑ i ∈ bad, |c i - ind i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ bad, m⁻¹ := Finset.sum_le_sum fun i _ ↦ by
        have hind_b : 0 ≤ ind i ∧ ind i ≤ m⁻¹ := by
          dsimp only [ind]; split_ifs <;> exact ⟨by positivity, by linarith [inv_nonneg.mpr hm.le]⟩
        rw [abs_le]; constructor <;> linarith [(hc_bounds i).1, (hc_bounds i).2, hind_b.1, hind_b.2]
    _ = (bad.card : ℝ) * m⁻¹ := by simp
    _ ≤ 2 * m⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) (inv_nonneg.mpr hm.le)

private lemma card_filter_lt_inducedPerm {n : ℕ} (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦ inducedPerm y j < inducedPerm y i).card =
      (inducedPerm y i).val := by
  have himg : (Finset.univ.filter fun j : Fin (n + 1) ↦ inducedPerm y j < inducedPerm y i) =
      (Finset.Iio (inducedPerm y i)).map (inducedPerm y).symm.toEmbedding := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_Iio, Equiv.coe_toEmbedding]
    exact ⟨fun h ↦ ⟨inducedPerm y j, h, Equiv.symm_apply_apply (inducedPerm y) j⟩,
      fun ⟨k, hk, hkj⟩ ↦ by rw [← hkj, Equiv.apply_symm_apply]; exact hk⟩
  rw [himg, Finset.card_map, Fin.card_Iio]

private lemma expCountFn_one_eq_card {n : ℕ} (x : ℝ) (y : Fin (n + 1) → ℝ) :
    expCountFn n 1 x y =
      (((n + 1 : ℕ) : ℝ)⁻¹) * ((Finset.univ.filter fun j : Fin (n + 1) ↦ y j ≤ x).card : ℝ) := by
  unfold expCountFn; congr 1
  have hfilt : Finset.univ.filter (fun j : Fin (n + 1) ↦
      (j : ℝ) < 1 * ((n + 1 : ℕ) : ℝ)) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul, iff_true]
    exact_mod_cast j.isLt
  rw [hfilt, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : y j ≤ x <;> simp [h]

private lemma discreteRectCount_le_expCountFn {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy : Function.Injective y) (a b x : ℝ) (hb : b ≤ expCountFn n 1 x y) :
    discreteRectCount (inducedPerm y) a b ≤ expCountFn n a x y := by
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmul : b * ((n + 1 : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun j : Fin (n + 1) ↦ y j ≤ x).card : ℝ) := by
    rw [expCountFn_one_eq_card] at hb
    have := mul_le_mul_of_nonneg_right hb hm.le
    rwa [mul_comm (((n + 1 : ℕ) : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hm.ne', mul_one] at this
  have hrank : ∀ i : Fin (n + 1),
      ((inducedPerm y i : ℕ) : ℝ) < b * ((n + 1 : ℕ) : ℝ) → y i ≤ x := fun i hi ↦ by
    by_contra hgt; push Not at hgt
    have hsub : (Finset.univ.filter fun j : Fin (n + 1) ↦ y j ≤ x) ⊆
        Finset.univ.filter fun j : Fin (n + 1) ↦ inducedPerm y j < inducedPerm y i := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (inducedPerm_lt_iff hy j i).mpr (lt_of_le_of_lt hj hgt)
    have hcard : ((Finset.univ.filter fun j : Fin (n + 1) ↦ y j ≤ x).card : ℝ) ≤
        ((inducedPerm y i : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (card_filter_lt_inducedPerm y i).le
    linarith
  unfold discreteRectCount expCountFn
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hm.le)
  by_cases h : ((inducedPerm y i : ℕ) : ℝ) < b * ((n + 1 : ℕ) : ℝ)
  · rw [ite_eq_left h, Set.indicator_of_mem (hrank i h)]
  · rw [ite_eq_right h]; by_cases h' : y i ∈ Iic x <;> simp [h']

private lemma expCountFn_le_discreteRectCount {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy : Function.Injective y) (a b x : ℝ) (hb : expCountFn n 1 x y ≤ b) :
    expCountFn n a x y ≤ discreteRectCount (inducedPerm y) a b := by
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((Finset.univ.filter fun j : Fin (n + 1) ↦ y j ≤ x).card : ℝ) ≤
      b * ((n + 1 : ℕ) : ℝ) := by
    rw [expCountFn_one_eq_card] at hb
    have := mul_le_mul_of_nonneg_right hb hm.le
    rwa [mul_comm (((n + 1 : ℕ) : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hm.ne', mul_one] at this
  have hrank : ∀ i : Fin (n + 1),
      y i ≤ x → ((inducedPerm y i : ℕ) : ℝ) < b * ((n + 1 : ℕ) : ℝ) := fun i hi ↦ by
    have hssub : (Finset.univ.filter fun j : Fin (n + 1) ↦ inducedPerm y j < inducedPerm y i) ⊂
        Finset.univ.filter fun j : Fin (n + 1) ↦ y j ≤ x :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ((inducedPerm_lt_iff hy j i).mp hj).le.trans hi,
        fun heq ↦ by
          have hi_mem : i ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ y j ≤ x :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          rw [← heq] at hi_mem
          exact (lt_irrefl _) (Finset.mem_filter.mp hi_mem).2⟩
    have hlt : (inducedPerm y i).val <
        (Finset.univ.filter fun j : Fin (n + 1) ↦ y j ≤ x).card :=
      card_filter_lt_inducedPerm y i ▸ Finset.card_lt_card hssub
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hmul
  unfold discreteRectCount expCountFn
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hm.le)
  by_cases h : y i ∈ Iic x
  · rw [Set.indicator_of_mem h, ite_eq_left (hrank i h)]
  · rw [Set.indicator_of_notMem h]; split_ifs <;> norm_num

private lemma permuton_measureReal_Icc_zero_right {μ : Measure (ℝ × ℝ)} (hμ : IsPermuton μ)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    μ.real (Icc 0 a ×ˢ Icc (0 : ℝ) 0) = 0 := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact le_antisymm
    ((measureReal_mono (prod_mono (Icc_subset_Icc_right ha.2) Subset.rfl)).trans_eq
      (by simpa using hμ.measureReal_Icc_prod_Icc_snd le_rfl le_rfl zero_le_one))
    measureReal_nonneg

/-- Convergence in probability of lower-left rectangle masses `[0, a] × [0, b]` of the empirical
permuton of `Luce (θ n)` to the corresponding mass under `lucePermutonMeasure f`. -/
theorem luce_empiricalPermuton_rect_tendstoInProb
    {θ : ∀ n : ℕ, Fin (n + 1) → ℝ} (hθ : ∀ n i, 0 < θ n i)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hconv : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun n ↦ weightStepFn (θ n) y) atTop (𝓝 (f y)))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    @TendstoInProbConst (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (θ n))
      (fun _ σ ↦ (empiricalPermuton σ).toMeasure.real (Icc 0 a ×ˢ Icc 0 b))
      ((lucePermutonMeasure f).real (Icc 0 a ×ˢ Icc 0 b)) := by
  have hperm_f : IsPermuton (lucePermutonMeasure f) :=
    isPermuton_lucePermutonMeasure hf_meas hf_pos
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · simp_rw [permuton_measureReal_Icc_zero_right hperm_f ha,
      fun n (σ : Equiv.Perm (Fin (n + 1))) ↦
        permuton_measureReal_Icc_zero_right (empiricalPermuton σ).isPermuton ha]
    exact @tendstoInProbConst_const (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤) _ 0
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · simp_rw [show (lucePermutonMeasure f).real (Icc 0 a ×ˢ Icc (0 : ℝ) 1) = a by
        simpa using hperm_f.measureReal_Icc_prod_Icc_fst le_rfl ha.1 ha.2,
      fun n (σ : Equiv.Perm (Fin (n + 1))) ↦ show
        (empiricalPermuton σ).toMeasure.real (Icc 0 a ×ˢ Icc (0 : ℝ) 1) = a by
          simpa using
            (empiricalPermuton σ).isPermuton.measureReal_Icc_prod_Icc_fst le_rfl ha.1 ha.2]
    exact @tendstoInProbConst_const (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤) _ a
  let P : ∀ n, Measure (Fin (n + 1) → ℝ) := fun n ↦
    Measure.pi fun i : Fin (n + 1) ↦ expMeasure (θ n i)
  have _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ by
    have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ n i)) := fun i ↦
      isProbabilityMeasure_expMeasure (hθ n i)
    infer_instance
  let M : ℝ → ℝ := fun t ↦ (lucePermutonMeasure f).real (Icc 0 a ×ˢ Icc 0 t)
  suffices hP_conv : TendstoInProbConst P
      (fun n y ↦ (empiricalPermuton (inducedPerm y)).toMeasure.real (Icc 0 a ×ˢ Icc 0 b)) (M b) by
    intro ε hε
    have heq : ∀ n : ℕ,
        (@Measure.real (Equiv.Perm (Fin (n + 1))) ⊤ (luceMeasure (θ n)))
          {σ | ε ≤ |(empiricalPermuton σ).toMeasure.real (Icc 0 a ×ˢ Icc 0 b) - M b|} =
        (P n).real {y | ε ≤ |(empiricalPermuton (inducedPerm y)).toMeasure.real
          (Icc 0 a ×ˢ Icc 0 b) - M b|} := fun n ↦ by
      let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
      have hms : MeasurableSet {σ : Equiv.Perm (Fin (n + 1)) |
          ε ≤ |(empiricalPermuton σ).toMeasure.real (Icc 0 a ×ˢ Icc 0 b) - M b|} := trivial
      rw [← map_inducedPerm_expMeasure_pi (hθ n), map_measureReal_apply measurable_inducedPerm hms]
      rfl
    change Tendsto (fun n : ℕ ↦ (@Measure.real (Equiv.Perm (Fin (n + 1))) ⊤ (luceMeasure (θ n)))
        {σ | ε ≤ |(empiricalPermuton σ).toMeasure.real (Icc 0 a ×ˢ Icc 0 b) - M b|}) atTop (𝓝 0)
    simp_rw [heq]; exact hP_conv ε hε
  have hG_at : ∀ c ∈ Ico (0 : ℝ) 1,
      TendstoInProbConst P (fun n y ↦ expCountFn n 1 (luceCdfInv f c) y) c ∧
      TendstoInProbConst P (fun n y ↦ expCountFn n a (luceCdfInv f c) y) (M c) := fun c hc ↦ by
    have hxc := luceCdfInv_nonneg hf_meas hf_pos hc
    have hFc := luceCdf_luceCdfInv hf_meas hf_pos hc
    refine ⟨?_, ?_⟩
    · have h1 := expCountFn_tendstoInProb hθ hconv ⟨zero_le_one, le_rfl⟩ hxc
      have heq : ∫ t in Ico (0 : ℝ) 1, (1 - Real.exp (-luceCdfInv f c * f t)) = c := by
        rw [← lucePermutonMeasure_real_rect_cdf hf_meas hf_pos ⟨zero_le_one, le_rfl⟩ hxc, hFc]
        simpa using hperm_f.measureReal_Icc_prod_Icc_snd le_rfl hc.1 hc.2.le
      rwa [heq] at h1
    · have ha' := expCountFn_tendstoInProb hθ hconv ha hxc
      have heq : ∫ t in Ico (0 : ℝ) a, (1 - Real.exp (-luceCdfInv f c * f t)) = M c := by
        rw [← lucePermutonMeasure_real_rect_cdf hf_meas hf_pos ha hxc, hFc]
      rwa [heq] at ha'
  have hev_err : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, 2 * (((n + 1 : ℕ) : ℝ))⁻¹ ≤ ε / 2 :=
    fun ε hε ↦ by
      have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
      exact ht.eventually (Iic_mem_nhds (half_pos hε))
  rw [tendstoInProbConst_iff]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · let δ := min ((1 - b) / 2) (ε / 4)
    have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hb1)) (by linarith)
    have hbp : b + δ ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [min_le_left ((1 - b) / 2) (ε / 4)]⟩
    have hM : M (b + δ) - M b ≤ ε / 4 :=
      (permuton_rect_sub_le hperm_f ha hb0.le (by linarith) hbp.2.le).trans
        (by linarith [min_le_right ((1 - b) / 2) (ε / 4)])
    obtain ⟨hG1, hGa⟩ := hG_at (b + δ) hbp
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa using (hG1 δ hδ).add (hGa (ε / 4) (by linarith)))
    filter_upwards [hev_err ε hε] with n hn
    refine (measureReal_mono_ae_of_prob ?_).trans (measureReal_union_le _ _)
    filter_upwards [ae_pos_and_injective_expMeasure_pi (hθ n)] with y hy hmem
    simp only [mem_ofPred_eq, mem_union] at hmem ⊢
    by_contra hnot; push Not at hnot
    have hG1_ge : b ≤ expCountFn n 1 (luceCdfInv f (b + δ)) y := by
      linarith [(abs_lt.mp hnot.1).1]
    have hGa_lt : expCountFn n a (luceCdfInv f (b + δ)) y < M (b + δ) + ε / 4 := by
      linarith [(abs_lt.mp hnot.2).2]
    have hR := (abs_le.mp (abs_empiricalPermuton_rect_sub_discreteRectCount_le
      (inducedPerm y) ha hb)).2
    have hN := discreteRectCount_le_expCountFn hy.2 a b (luceCdfInv f (b + δ)) hG1_ge
    linarith
  · let δ := min (b / 2) (ε / 4)
    have hδ : 0 < δ := lt_min (half_pos hb0) (by linarith)
    have hbm : b - δ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [min_le_left (b / 2) (ε / 4)], by linarith⟩
    have hM : M b - M (b - δ) ≤ ε / 4 :=
      (permuton_rect_sub_le hperm_f ha hbm.1 (by linarith) hb.2).trans
        (by linarith [min_le_right (b / 2) (ε / 4)])
    obtain ⟨hG1, hGa⟩ := hG_at (b - δ) hbm
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa using (hG1 δ hδ).add (hGa (ε / 4) (by linarith)))
    filter_upwards [hev_err ε hε] with n hn
    refine (measureReal_mono_ae_of_prob ?_).trans (measureReal_union_le _ _)
    filter_upwards [ae_pos_and_injective_expMeasure_pi (hθ n)] with y hy hmem
    simp only [mem_ofPred_eq, mem_union] at hmem ⊢
    by_contra hnot; push Not at hnot
    have hG1_le : expCountFn n 1 (luceCdfInv f (b - δ)) y ≤ b := by
      linarith [(abs_lt.mp hnot.1).2]
    have hGa_gt : M (b - δ) - ε / 4 < expCountFn n a (luceCdfInv f (b - δ)) y := by
      linarith [(abs_lt.mp hnot.2).1]
    have hR := (abs_le.mp (abs_empiricalPermuton_rect_sub_discreteRectCount_le
      (inducedPerm y) ha hb)).1
    have hN := expCountFn_le_discreteRectCount hy.2 a b (luceCdfInv f (b - δ)) hG1_le
    linarith

/-! ### 6. Weak Convergence in Probability and Theorem 1.4(a) -/

private lemma permuton_measureReal_Ioc_prod_Ioc (ρ : Permuton)
    {a₀ a₁ b₀ b₁ : ℝ} (ha0 : 0 ≤ a₀) (ha : a₀ ≤ a₁) (hb0 : 0 ≤ b₀) (hb : b₀ ≤ b₁) :
    ρ.toMeasure.real (Ioc a₀ a₁ ×ˢ Ioc b₀ b₁) =
      ρ.toMeasure.real (Icc 0 a₁ ×ˢ Icc 0 b₁) - ρ.toMeasure.real (Icc 0 a₀ ×ˢ Icc 0 b₁) -
      ρ.toMeasure.real (Icc 0 a₁ ×ˢ Icc 0 b₀) + ρ.toMeasure.real (Icc 0 a₀ ×ˢ Icc 0 b₀) := by
  have hm1 : ρ.toMeasure.real (Icc 0 a₁ ×ˢ Icc 0 b₁) =
      ρ.toMeasure.real (Icc 0 a₀ ×ˢ Icc 0 b₁) + ρ.toMeasure.real (Ioc a₀ a₁ ×ˢ Icc 0 b₁) := by
    rw [show (Icc 0 a₁ ×ˢ Icc 0 b₁ : Set (ℝ × ℝ)) =
        (Icc 0 a₀ ×ˢ Icc 0 b₁) ∪ (Ioc a₀ a₁ ×ˢ Icc 0 b₁) by
      rw [← union_prod, Icc_union_Ioc_eq_Icc ha0 ha]]
    exact measureReal_union (Set.disjoint_left.mpr fun p h1 h2 ↦ not_lt_of_ge h1.1.2 h2.1.1)
      (measurableSet_Ioc.prod measurableSet_Icc)
  have hm2 : ρ.toMeasure.real (Ioc a₀ a₁ ×ˢ Icc 0 b₁) =
      ρ.toMeasure.real (Ioc a₀ a₁ ×ˢ Icc 0 b₀) + ρ.toMeasure.real (Ioc a₀ a₁ ×ˢ Ioc b₀ b₁) := by
    rw [show (Ioc a₀ a₁ ×ˢ Icc 0 b₁ : Set (ℝ × ℝ)) =
        (Ioc a₀ a₁ ×ˢ Icc 0 b₀) ∪ (Ioc a₀ a₁ ×ˢ Ioc b₀ b₁) by
      rw [← prod_union, Icc_union_Ioc_eq_Icc hb0 hb]]
    exact measureReal_union (Set.disjoint_left.mpr fun p h1 h2 ↦ not_lt_of_ge h1.2.2 h2.2.1)
      (measurableSet_Ioc.prod measurableSet_Ioc)
  have hm3 : ρ.toMeasure.real (Icc 0 a₁ ×ˢ Icc 0 b₀) =
      ρ.toMeasure.real (Icc 0 a₀ ×ˢ Icc 0 b₀) + ρ.toMeasure.real (Ioc a₀ a₁ ×ˢ Icc 0 b₀) := by
    rw [show (Icc 0 a₁ ×ˢ Icc 0 b₀ : Set (ℝ × ℝ)) =
        (Icc 0 a₀ ×ˢ Icc 0 b₀) ∪ (Ioc a₀ a₁ ×ˢ Icc 0 b₀) by
      rw [← union_prod, Icc_union_Ioc_eq_Icc ha0 ha]]
    exact measureReal_union (Set.disjoint_left.mpr fun p h1 h2 ↦ not_lt_of_ge h1.1.2 h2.1.1)
      (measurableSet_Ioc.prod measurableSet_Icc)
  linarith

private lemma permuton_integral_grid_approx (ρ : Permuton) (g : (ℝ × ℝ) →ᵇ ℝ)
    {K : ℕ} (hK : 0 < K) {η : ℝ}
    (hunif : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |p.1 - q.1| ≤ (K : ℝ)⁻¹ → |p.2 - q.2| ≤ (K : ℝ)⁻¹ → |g p - g q| ≤ η) :
    |∫ p, g p ∂ρ.toMeasure -
        ∑ i : Fin K, ∑ j : Fin K,
          g ((((i : ℝ) + 1) / K), (((j : ℝ) + 1) / K)) *
            ρ.toMeasure.real (Ioc ((i : ℝ) / K) (((i : ℝ) + 1) / K) ×ˢ
              Ioc ((j : ℝ) / K) (((j : ℝ) + 1) / K))| ≤ η := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let Q : Fin K → Fin K → Set (ℝ × ℝ) := fun i j ↦
    Ioc ((i : ℝ) / K) (((i : ℝ) + 1) / K) ×ˢ Ioc ((j : ℝ) / K) (((j : ℝ) + 1) / K)
  let c : Fin K → Fin K → ℝ := fun i j ↦ g ((((i : ℝ) + 1) / K), (((j : ℝ) + 1) / K))
  let s : ℝ × ℝ → ℝ := fun p ↦ ∑ i : Fin K, ∑ j : Fin K, (Q i j).indicator (fun _ ↦ c i j) p
  have hs_int : Integrable s ρ.toMeasure :=
    integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
      (integrable_const (c i j)).indicator (measurableSet_Ioc.prod measurableSet_Ioc)
  have hs_val : ∫ p, s p ∂ρ.toMeasure =
      ∑ i : Fin K, ∑ j : Fin K, c i j * ρ.toMeasure.real (Q i j) := by
    dsimp only [s]
    rw [integral_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
      (integrable_const (c i j)).indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_finset _ fun j _ ↦
      (integrable_const (c i j)).indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator_const (c i j) (measurableSet_Ioc.prod measurableSet_Ioc), smul_eq_mul,
      mul_comm]
  have hae_bound : ∀ᵐ p ∂ρ.toMeasure, |g p - s p| ≤ η := by
    filter_upwards [ρ.ae_mem_Ioo] with p ⟨hp1, hp2⟩
    have hidx : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ i : Fin K, u ∈ Ioc ((i : ℝ) / K) (((i : ℝ) + 1) / K) := by
      intro u hu
      have hcp : 0 < ⌈u * K⌉₊ := Nat.ceil_pos.mpr (mul_pos hu.1 hK_pos)
      have hcle : ⌈u * K⌉₊ ≤ K := Nat.ceil_le.mpr (by nlinarith [hu.2])
      refine ⟨⟨⌈u * K⌉₊ - 1, by omega⟩, ?_, ?_⟩
      · dsimp only
        rw [div_lt_iff₀ hK_pos]
        by_contra hle; push Not at hle
        have := Nat.ceil_le.mpr hle; omega
      · dsimp only
        rw [le_div_iff₀ hK_pos, Nat.cast_sub hcp, Nat.cast_one, sub_add_cancel]
        exact Nat.le_ceil _
    obtain ⟨i₀, hi₀⟩ := hidx p.1 hp1
    obtain ⟨j₀, hj₀⟩ := hidx p.2 hp2
    have huniq : ∀ {u : ℝ} {i i' : Fin K},
        u ∈ Ioc ((i : ℝ) / K) (((i : ℝ) + 1) / K) →
        u ∈ Ioc ((i' : ℝ) / K) (((i' : ℝ) + 1) / K) → i = i' := fun {u i i'} h1 h2 ↦ by
      have h1a : (i : ℝ) < u * K := (div_lt_iff₀ hK_pos).mp h1.1
      have h1b : u * K ≤ (i : ℝ) + 1 := (le_div_iff₀ hK_pos).mp h1.2
      have h2a : (i' : ℝ) < u * K := (div_lt_iff₀ hK_pos).mp h2.1
      have h2b : u * K ≤ (i' : ℝ) + 1 := (le_div_iff₀ hK_pos).mp h2.2
      have hlt1 : i.val < i'.val + 1 := Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
      have hlt2 : i'.val < i.val + 1 := Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
      exact Fin.ext (by omega)
    have hs_eq : s p = c i₀ j₀ := by
      dsimp only [s]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem (show p ∈ Q i₀ j₀ from ⟨hi₀, hj₀⟩) _
        · intro j _ hj
          exact Set.indicator_of_notMem (show p ∉ Q i₀ j from fun hm ↦ hj (huniq hm.2 hj₀)) _
        · intro hn; exact absurd (Finset.mem_univ j₀) hn
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ ↦
          Set.indicator_of_notMem (show p ∉ Q i j from fun hm ↦ hi (huniq hm.1 hi₀)) _
      · intro hn; exact absurd (Finset.mem_univ i₀) hn
    rw [hs_eq]
    have hq_mem : ((((i₀ : ℝ) + 1) / K), (((j₀ : ℝ) + 1) / K)) ∈
        Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i₀.isLt)⟩,
        ⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j₀.isLt)⟩⟩
    have hcell_dist : ∀ {u : ℝ} {i : Fin K}, u ∈ Ioc ((i : ℝ) / K) (((i : ℝ) + 1) / K) →
        |u - (((i : ℝ) + 1) / K)| ≤ (K : ℝ)⁻¹ := fun {u i} hu ↦ by
      rw [abs_le]; constructor
      · have : ((i : ℝ) / K) - (((i : ℝ) + 1) / K) = -(K : ℝ)⁻¹ := by
          field_simp [hK_pos.ne']; ring
        linarith [hu.1]
      · linarith [hu.2, inv_nonneg.mpr hK_pos.le]
    exact hunif p ⟨⟨hp1.1.le, hp1.2.le⟩, ⟨hp2.1.le, hp2.2.le⟩⟩ _ hq_mem
      (hcell_dist hi₀) (hcell_dist hj₀)
  have hg_int : Integrable g ρ.toMeasure := g.integrable ρ.toMeasure
  rw [← hs_val, ← integral_sub hg_int hs_int, ← Real.norm_eq_abs]
  calc
    ‖∫ p, (g p - s p) ∂ρ.toMeasure‖ ≤ ∫ p, ‖g p - s p‖ ∂ρ.toMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _p, η ∂ρ.toMeasure :=
      integral_mono_ae (hg_int.sub hs_int).norm (integrable_const η)
        (hae_bound.mono fun p hp ↦ by simpa [Real.norm_eq_abs] using hp)
    _ = η := by simp

/-- Weak convergence in probability of integrals of arbitrary bounded continuous test functions
against the empirical permutons of `Luce (θ n)` to the integral against `lucePermuton f`. -/
theorem luce_empiricalPermuton_integral_tendstoInProb
    {θ : ∀ n : ℕ, Fin (n + 1) → ℝ} (hθ : ∀ n i, 0 < θ n i)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hconv : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun n ↦ weightStepFn (θ n) y) atTop (𝓝 (f y)))
    (g : (ℝ × ℝ) →ᵇ ℝ) :
    @TendstoInProbConst (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (θ n))
      (fun _ σ ↦ ∫ p, g p ∂(empiricalPermuton σ).toMeasure)
      (∫ p, g p ∂(lucePermuton f hf_meas hf_pos).toMeasure) := by
  let μ := lucePermuton f hf_meas hf_pos
  have hprob : ∀ n, @IsProbabilityMeasure (Equiv.Perm (Fin (n + 1))) ⊤ (luceMeasure (θ n)) :=
    fun n ↦ isProbabilityMeasure_luceMeasure (hθ n)
  have hfin : ∀ n, @IsFiniteMeasure (Equiv.Perm (Fin (n + 1))) ⊤ (luceMeasure (θ n)) := fun n ↦ by
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    have _ : IsProbabilityMeasure (luceMeasure (θ n)) := hprob n
    infer_instance
  intro ε hε
  have huc : UniformContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous g.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 4) (by linarith)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt δ⁻¹
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK_gt
    linarith [inv_pos.mpr hδ_pos]
  have hK_inv : (K : ℝ)⁻¹ < δ :=
    (inv_lt_comm₀ (Nat.cast_pos.mpr hK_pos) hδ_pos).mpr hK_gt
  have hunif : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |p.1 - q.1| ≤ (K : ℝ)⁻¹ → |p.2 - q.2| ≤ (K : ℝ)⁻¹ → |g p - g q| ≤ ε / 4 := by
    intro p hp q hq h1 h2
    have hdist : dist p q < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt (by simpa [Real.dist_eq] using h1) hK_inv,
        lt_of_le_of_lt (by simpa [Real.dist_eq] using h2) hK_inv⟩
    exact (by simpa [Real.dist_eq] using hδ p hp q hq hdist : |g p - g q| < ε / 4).le
  let Q : Fin K → Fin K → Set (ℝ × ℝ) := fun i j ↦
    Ioc ((i : ℝ) / K) (((i : ℝ) + 1) / K) ×ˢ Ioc ((j : ℝ) / K) (((j : ℝ) + 1) / K)
  let c : Fin K → Fin K → ℝ := fun i j ↦ g ((((i : ℝ) + 1) / K), (((j : ℝ) + 1) / K))
  have hcell_conv : ∀ (i j : Fin K),
      @TendstoInProbConst (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤)
        (fun n ↦ luceMeasure (θ n))
        (fun n σ ↦ (empiricalPermuton σ).toMeasure.real (Q i j))
        (μ.toMeasure.real (Q i j)) := fun i j ↦ by
    have hK_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have ha0 : ((i : ℝ) / K) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hK_r).mpr (by exact_mod_cast i.isLt.le)⟩
    have ha1 : (((i : ℝ) + 1) / K) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hK_r).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩
    have hb0 : ((j : ℝ) / K) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hK_r).mpr (by exact_mod_cast j.isLt.le)⟩
    have hb1 : (((j : ℝ) + 1) / K) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hK_r).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt)⟩
    have ha_le : (i : ℝ) / K ≤ ((i : ℝ) + 1) / K :=
      div_le_div_of_nonneg_right (by linarith) hK_r.le
    have hb_le : (j : ℝ) / K ≤ ((j : ℝ) + 1) / K :=
      div_le_div_of_nonneg_right (by linarith) hK_r.le
    have hcomb := @tendstoInProbConst_add (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (θ n)) hfin _ _ _ _
      (@tendstoInProbConst_sub (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤)
        (fun n ↦ luceMeasure (θ n)) hfin _ _ _ _
        (@tendstoInProbConst_sub (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤)
          (fun n ↦ luceMeasure (θ n)) hfin _ _ _ _
          (luce_empiricalPermuton_rect_tendstoInProb hθ hf_meas hf_pos hconv ha1 hb1)
          (luce_empiricalPermuton_rect_tendstoInProb hθ hf_meas hf_pos hconv ha0 hb1))
        (luce_empiricalPermuton_rect_tendstoInProb hθ hf_meas hf_pos hconv ha1 hb0))
      (luce_empiricalPermuton_rect_tendstoInProb hθ hf_meas hf_pos hconv ha0 hb0)
    have hfn_eq : (fun n (σ : Equiv.Perm (Fin (n + 1))) ↦
        (empiricalPermuton σ).toMeasure.real (Q i j)) = fun n σ ↦ _ :=
      funext fun n ↦ funext fun σ ↦
        permuton_measureReal_Ioc_prod_Ioc (empiricalPermuton σ) ha0.1 ha_le hb0.1 hb_le
    rw [hfn_eq, permuton_measureReal_Ioc_prod_Ioc μ ha0.1 ha_le hb0.1 hb_le]
    exact hcomb
  have hstep_conv : @TendstoInProbConst (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (θ n))
      (fun n σ ↦ ∑ i : Fin K, ∑ j : Fin K, c i j * (empiricalPermuton σ).toMeasure.real (Q i j))
      (∑ i : Fin K, ∑ j : Fin K, c i j * μ.toMeasure.real (Q i j)) :=
    @tendstoInProbConst_finset_sum _ (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (θ n)) hfin Finset.univ _ _ fun i _ ↦
      @tendstoInProbConst_finset_sum _ (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤)
        (fun n ↦ luceMeasure (θ n)) hfin Finset.univ _ _ fun j _ ↦
        @tendstoInProbConst_const_mul (fun n ↦ Equiv.Perm (Fin (n + 1))) (fun _ ↦ ⊤) _ _ _
          (c i j) (hcell_conv i j)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hstep_conv (ε / 2) (half_pos hε))
  let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
  have _ : IsProbabilityMeasure (luceMeasure (θ n)) := hprob n
  refine measureReal_mono fun σ hσ ↦ ?_
  simp only [mem_ofPred_eq] at hσ ⊢
  have h1 := permuton_integral_grid_approx (empiricalPermuton σ) g hK_pos hunif
  have h2 := permuton_integral_grid_approx μ g hK_pos hunif
  let Sσ := ∑ i : Fin K, ∑ j : Fin K, c i j * (empiricalPermuton σ).toMeasure.real (Q i j)
  let Sμ := ∑ i : Fin K, ∑ j : Fin K, c i j * μ.toMeasure.real (Q i j)
  have htri : |∫ p, g p ∂(empiricalPermuton σ).toMeasure - ∫ p, g p ∂μ.toMeasure| ≤
      |∫ p, g p ∂(empiricalPermuton σ).toMeasure - Sσ| + |Sσ - Sμ| +
      |∫ p, g p ∂μ.toMeasure - Sμ| := by
    rw [show (∫ p, g p ∂(empiricalPermuton σ).toMeasure - ∫ p, g p ∂μ.toMeasure) =
        (∫ p, g p ∂(empiricalPermuton σ).toMeasure - Sσ) + (Sσ - Sμ) -
        (∫ p, g p ∂μ.toMeasure - Sμ) by ring]
    linarith [abs_sub ((∫ p, g p ∂(empiricalPermuton σ).toMeasure - Sσ) + (Sσ - Sμ))
        (∫ p, g p ∂μ.toMeasure - Sμ),
      abs_add_le (∫ p, g p ∂(empiricalPermuton σ).toMeasure - Sσ) (Sσ - Sμ)]
  linarith

/-- **Theorem 1.4(a) (`th: Luce limit permuton`)**: if the weight step functions
`weightStepFn (θ n)` converge almost everywhere on `[0, 1)` to a measurable positive function `f`,
then the empirical permutons of `Luce (θ n)` converge in probability in the weak topology on
`Permuton` to `lucePermuton f`. -/
theorem luce_limit_permuton
    {θ : ∀ n : ℕ, Fin (n + 1) → ℝ} (hθ : ∀ n i, 0 < θ n i)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hconv : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun n ↦ weightStepFn (θ n) y) atTop (𝓝 (f y)))
    {U : Set Permuton} (hU : U ∈ 𝓝 (lucePermuton f hf_meas hf_pos)) :
    Tendsto
      (fun n : ℕ ↦ (@Measure.real (Equiv.Perm (Fin (n + 1))) ⊤ (luceMeasure (θ n)))
        {σ | empiricalPermuton σ ∉ U})
      atTop (𝓝 0) := by
  let μ := lucePermuton f hf_meas hf_pos
  obtain ⟨V, hVU, hVopen, hμV⟩ := mem_nhds_iff.mp hU
  have hK : IsCompact Vᶜ := hVopen.isClosed_compl.isCompact
  have hsep : ∀ ν ∈ Vᶜ, ∃ g : (ℝ × ℝ) →ᵇ ℝ,
      ∫ p, g p ∂ν.toMeasure ≠ ∫ p, g p ∂μ.toMeasure := fun ν hν ↦ by
    have hne : ν ≠ μ := fun heq ↦ hν (heq ▸ hμV)
    by_contra hall; push Not at hall
    have hfm : ν.toProbMeasure.toFiniteMeasure = μ.toProbMeasure.toFiniteMeasure :=
      FiniteMeasure.ext_of_forall_integral_eq fun g ↦ by
        simpa only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
          Permuton.toMeasure_toProbMeasure] using hall g
    have hmeas : ν.toMeasure = μ.toMeasure := by
      have h1 := congrArg FiniteMeasure.toMeasure hfm
      simpa only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        Permuton.toMeasure_toProbMeasure] using h1
    exact hne (Permuton.ext hmeas)
  choose g hg using fun ν : Subtype (· ∈ Vᶜ) ↦ hsep ν.1 ν.2
  let δ : Subtype (· ∈ Vᶜ) → ℝ := fun ν ↦
    |∫ p, g ν p ∂ν.1.toMeasure - ∫ p, g ν p ∂μ.toMeasure| / 2
  have hδ_pos : ∀ ν : Subtype (· ∈ Vᶜ), 0 < δ ν := fun ν ↦
    half_pos (abs_pos.mpr (sub_ne_zero.mpr (hg ν)))
  let W : Subtype (· ∈ Vᶜ) → Set Permuton := fun ν ↦
    {ρ : Permuton | δ ν < |∫ p, g ν p ∂ρ.toMeasure - ∫ p, g ν p ∂μ.toMeasure|}
  have hW_open : ∀ ν : Subtype (· ∈ Vᶜ), IsOpen (W ν) := fun ν ↦ by
    have hcont : Continuous (fun ρ : Permuton ↦ ∫ p, g ν p ∂ρ.toMeasure) := by
      have hc := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (g ν)).comp
        Permuton.isClosedEmbedding_toProbMeasure.continuous
      simpa only [Function.comp_def, Permuton.toMeasure_toProbMeasure] using hc
    exact isOpen_lt continuous_const (continuous_abs.comp (hcont.sub continuous_const))
  have hcover : Vᶜ ⊆ ⋃ ν : Subtype (· ∈ Vᶜ), W ν := fun ν hν ↦
    mem_iUnion.mpr ⟨⟨ν, hν⟩, by
      have hpos := hδ_pos ⟨ν, hν⟩
      change δ ⟨ν, hν⟩ < |∫ p, g ⟨ν, hν⟩ p ∂ν.toMeasure - ∫ p, g ⟨ν, hν⟩ p ∂μ.toMeasure|
      dsimp only [δ] at hpos ⊢
      linarith⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover W hW_open hcover
  have hsum_t : Tendsto (fun n : ℕ ↦
      ∑ ν ∈ S, (@Measure.real (Equiv.Perm (Fin (n + 1))) ⊤ (luceMeasure (θ n)))
        {σ | δ ν ≤ |∫ p, g ν p ∂(empiricalPermuton σ).toMeasure - ∫ p, g ν p ∂μ.toMeasure|})
      atTop (𝓝 0) :=
    tendsto_sum_finset_zero S fun ν _ ↦
      luce_empiricalPermuton_integral_tendstoInProb hθ hf_meas hf_pos hconv (g ν) (δ ν) (hδ_pos ν)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_t
  let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
  have _ : IsProbabilityMeasure (luceMeasure (θ n)) := isProbabilityMeasure_luceMeasure (hθ n)
  have hsub : {σ : Equiv.Perm (Fin (n + 1)) | empiricalPermuton σ ∉ U} ⊆
      ⋃ ν ∈ S, {σ | δ ν ≤ |∫ p, g ν p ∂(empiricalPermuton σ).toMeasure -
        ∫ p, g ν p ∂μ.toMeasure|} := fun σ hσ ↦ by
    obtain ⟨ν, hνS, hνW⟩ := mem_iUnion₂.mp (hS (fun hV ↦ hσ (hVU hV)))
    exact mem_iUnion₂.mpr ⟨ν, hνS, show δ ν ≤ _ from le_of_lt hνW⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le S _)

end Papers.arxiv_2610_30382
