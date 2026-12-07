module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Yuxuan Han, Han Zhong, Zhengyuan
   Zhou, Jose Blanchet, "Robust Assortment Optimization from Observational Data",
   arXiv:2602.10696 (v3), https://arxiv.org/abs/2602.10696. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10696.ObjectiveDefs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Observational Data, Rank-Breaking Estimators, and PR²B Algorithms

This module defines the offline observational dataset measure, rank-breaking counts and lower
confidence bounds, effective sample weights, the PR²B-C and PR²B-V algorithm specifications,
and the robust item-wise coverage condition from Lu, Han, Zhong, Zhou, and Blanchet,
*Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`).

## Main declarations

* `Papers.arxiv_2602_10696.datasetMeasure`: product measure of MNL choice distributions
  conditioned on observed assortments `{S_k}`.
* `Papers.arxiv_2602_10696.ValidChoices`: support condition `choices k = i.succ → i ∈ S_seq k`,
  holding almost surely under `datasetMeasure`.
* `Papers.arxiv_2602_10696.obsCount`, `Papers.arxiv_2602_10696.tauCount`,
  `Papers.arxiv_2602_10696.tauZeroCount`, `Papers.arxiv_2602_10696.pHat`,
  `Papers.arxiv_2602_10696.pLCB`, `Papers.arxiv_2602_10696.vLCB`:
  rank-breaking empirical estimates and lower confidence bounds.
* `Papers.arxiv_2602_10696.effectiveWeight`: effective inverse-total-attraction observation
  weight `∑_{k=1}^n 1{i ∈ S_k} / (1 + v(S_k))`.
* `Papers.arxiv_2602_10696.IsPR2BCOutput`, `Papers.arxiv_2602_10696.IsPR2BVOutput`:
  output specifications for Algorithms 1 (PR²B-C) and 2 (PR²B-V).
* `Papers.arxiv_2602_10696.HasItemwiseCoverage`: robust item-wise data coverage condition.

## Source correspondence

* `tex/preliminaries.tex`: Section 2.3 (`subsec: data driven`).
* `tex/algorithm.tex`: Section 4.1 (`eq: tau`, `eq: object`), Section 4.2 (`alg: jin`),
  Section 4.3 (`eq: object new`, `alg: new`).
* `tex/theory.tex`: Section 5 (`eq: condition_n_i_main`).
* `tex/appendix/lemmas.tex`: Appendix D (`eq:_condition_n_i`).

## Formalization notes

See `README.md#formalization-notes` regarding tie-breaking against zero-attraction items in
`IsPR2BCOutput` and `IsPR2BVOutput` (needed for the monotonicity lemmas).
-/

public section

namespace Papers.arxiv_2602_10696

open scoped ENNReal BigOperators
open MeasureTheory

section ObservationalData

variable {N n : ℕ}

/-- Product measure on customer choice trajectories `Fin n → Fin (N + 1)` generated
independently from the nominal MNL model `P_v(· | S_k)` conditioned on assortments `{S_k}`. -/
noncomputable def datasetMeasure (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) : Measure (Fin n → Fin (N + 1)) :=
  Measure.pi fun k ↦ (mnlPMF v hv (S_seq k)).toMeasure

lemma datasetMeasure_def (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) :
    datasetMeasure v hv S_seq = Measure.pi fun k ↦ (mnlPMF v hv (S_seq k)).toMeasure := by rfl

instance instIsProbabilityMeasure_datasetMeasure (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) :
    IsProbabilityMeasure (datasetMeasure v hv S_seq) := by
  unfold datasetMeasure
  infer_instance

/-- Support validity predicate for a trajectory `choices`: every purchased item `i` at step `k`
belongs to the offered assortment `S_seq k`. -/
def ValidChoices (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1)) : Prop :=
  ∀ k : Fin n, ∀ i : Fin N, choices k = i.succ → i ∈ S_seq k

lemma validChoices_iff (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1)) :
    ValidChoices S_seq choices ↔
      ∀ k : Fin n, ∀ i : Fin N, choices k = i.succ → i ∈ S_seq k := by rfl

/-- Under `datasetMeasure`, observed trajectories lie in `ValidChoices` almost surely. -/
theorem ae_validChoices_datasetMeasure (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) :
    ∀ᵐ choices ∂(datasetMeasure v hv S_seq), ValidChoices S_seq choices := by
  rw [ae_iff, datasetMeasure_def]
  have hsub : {choices : Fin n → Fin (N + 1) | ¬ ValidChoices S_seq choices} ⊆
      ⋃ p : Fin n × Fin N, {choices | p.2 ∉ S_seq p.1 ∧ choices p.1 = p.2.succ} := by
    intro choices hc
    simp only [Set.mem_ofPred_eq, ValidChoices, not_forall] at hc
    obtain ⟨k, i, hki, hnot⟩ := hc
    exact Set.mem_iUnion.mpr ⟨(k, i), hnot, hki⟩
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨k, i⟩ ↦ ?_)
  by_cases hi : i ∈ S_seq k
  · simp [hi]
  · have heq : {choices : Fin n → Fin (N + 1) | i ∉ S_seq k ∧ choices k = i.succ} =
        Function.eval k ⁻¹' ({i.succ} : Set (Fin (N + 1))) := by
      ext c
      simp [hi]
    rw [heq]
    have hproj : (Measure.pi fun m ↦ (mnlPMF v hv (S_seq m)).toMeasure)
        (Function.eval k ⁻¹' ({i.succ} : Set (Fin (N + 1)))) =
        (mnlPMF v hv (S_seq k)).toMeasure {i.succ} := by
      simpa using
        (measurePreserving_eval (fun m ↦ (mnlPMF v hv (S_seq m)).toMeasure) k).measure_preimage
          (measurableSet_singleton i.succ).nullMeasurableSet
    rw [hproj, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      mnlPMF_apply_succ_of_notMem v hv hi]

/-- Item observation count `n_i = ∑_{k=1}^n 1{i ∈ S_k}`. -/
def obsCount (S_seq : Fin n → Finset (Fin N)) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ i ∈ S_seq k).card

lemma obsCount_def (S_seq : Fin n → Finset (Fin N)) (i : Fin N) :
    obsCount S_seq i = (Finset.univ.filter fun k : Fin n ↦ i ∈ S_seq k).card := by rfl

/-- Rank-breaking purchase count `τ_i = ∑_{k=1}^n 1{i_k = i}` (`eq: tau`). -/
def tauCount (choices : Fin n → Fin (N + 1)) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ choices k = i.succ).card

lemma tauCount_def (choices : Fin n → Fin (N + 1)) (i : Fin N) :
    tauCount choices i = (Finset.univ.filter fun k : Fin n ↦ choices k = i.succ).card := by rfl

/-- Rank-breaking comparison count `τ_{i,0} = ∑_{k=1}^n 1{i_k ∈ {0, i}, i ∈ S_k}` (`eq: tau`). -/
def tauZeroCount (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    (i : Fin N) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦
    i ∈ S_seq k ∧ (choices k = 0 ∨ choices k = i.succ)).card

lemma tauZeroCount_def (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    (i : Fin N) :
    tauZeroCount S_seq choices i =
      (Finset.univ.filter fun k : Fin n ↦
        i ∈ S_seq k ∧ (choices k = 0 ∨ choices k = i.succ)).card := by rfl

/-- Empirical rank-breaking probability estimate `\hat{p}_i = τ_i / τ_{i,0}` (`eq: tau`). -/
noncomputable def pHat (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    (i : Fin N) : ℝ :=
  (tauCount choices i : ℝ) / (tauZeroCount S_seq choices i : ℝ)

lemma pHat_def (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1)) (i : Fin N) :
    pHat S_seq choices i =
      (tauCount choices i : ℝ) / (tauZeroCount S_seq choices i : ℝ) := by rfl

/-- Lower confidence bound `p_i^{LCB}` for the pairwise purchase probability with confidence
threshold `η` (typically `η = log(3N/δ)`). -/
noncomputable def pLCB (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    (η : ℝ) (i : Fin N) : ℝ :=
  if tauZeroCount S_seq choices i = 0 then 0
  else
    max 0 (pHat S_seq choices i -
      Real.sqrt (2 * pHat S_seq choices i * (1 - pHat S_seq choices i) * η /
        (tauZeroCount S_seq choices i : ℝ)) -
      η / (tauZeroCount S_seq choices i : ℝ))

lemma pLCB_def (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    (η : ℝ) (i : Fin N) :
    pLCB S_seq choices η i =
      if tauZeroCount S_seq choices i = 0 then 0
      else
        max 0 (pHat S_seq choices i -
          Real.sqrt (2 * pHat S_seq choices i * (1 - pHat S_seq choices i) * η /
            (tauZeroCount S_seq choices i : ℝ)) -
          η / (tauZeroCount S_seq choices i : ℝ)) := by rfl

lemma pLCB_nonneg (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    (η : ℝ) (i : Fin N) : 0 ≤ pLCB S_seq choices η i := by
  unfold pLCB
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

lemma pLCB_lt_one_of_le (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    {η : ℝ} (hη : 0 < η) (i : Fin N)
    (hsupp : ∀ k, choices k = i.succ → i ∈ S_seq k) :
    pLCB S_seq choices η i < 1 := by
  unfold pLCB
  split_ifs with h0
  · exact zero_lt_one
  · have hpos : (0 : ℝ) < (tauZeroCount S_seq choices i : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hle : tauCount choices i ≤ tauZeroCount S_seq choices i := by
      refine Finset.card_le_card fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨hsupp k hk, Or.inr hk⟩
    have hphat : pHat S_seq choices i ≤ 1 := by
      rw [pHat, div_le_one hpos]
      exact Nat.cast_le.mpr hle
    have hsqrt : 0 ≤ Real.sqrt (2 * pHat S_seq choices i * (1 - pHat S_seq choices i) * η /
        (tauZeroCount S_seq choices i : ℝ)) := Real.sqrt_nonneg _
    have hterm : 0 < η / (tauZeroCount S_seq choices i : ℝ) := div_pos hη hpos
    exact max_lt zero_lt_one (by linarith)

/-- Pessimistic attraction parameter estimate `v_i^{LCB} = p_i^{LCB} / (1 - p_i^{LCB})`. -/
noncomputable def vLCB (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    (η : ℝ) (i : Fin N) : ℝ :=
  pLCB S_seq choices η i / (1 - pLCB S_seq choices η i)

lemma vLCB_def (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    (η : ℝ) (i : Fin N) :
    vLCB S_seq choices η i = pLCB S_seq choices η i / (1 - pLCB S_seq choices η i) := by rfl

lemma vLCB_nonneg (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    {η : ℝ} (hη : 0 < η) (hsupp : ValidChoices S_seq choices) (i : Fin N) :
    0 ≤ vLCB S_seq choices η i := by
  unfold vLCB
  have h1 : 0 ≤ pLCB S_seq choices η i := pLCB_nonneg S_seq choices η i
  have h2 : 0 < 1 - pLCB S_seq choices η i :=
    sub_pos.mpr (pLCB_lt_one_of_le S_seq choices hη i (fun k hk ↦ hsupp k i hk))
  exact div_nonneg h1 (le_of_lt h2)

/-- Effective sample weight `∑_{k=1}^n 1{i ∈ S_k} / (1 + v(S_k))` appearing in Lemma D.6 and
Theorems B.1 and C.1. -/
noncomputable def effectiveWeight (v : Fin N → ℝ) (S_seq : Fin n → Finset (Fin N))
    (i : Fin N) : ℝ :=
  ∑ k : Fin n, if i ∈ S_seq k then (totalAttr v (S_seq k))⁻¹ else 0

lemma effectiveWeight_def (v : Fin N → ℝ) (S_seq : Fin n → Finset (Fin N)) (i : Fin N) :
    effectiveWeight v S_seq i =
      ∑ k : Fin n, if i ∈ S_seq k then (totalAttr v (S_seq k))⁻¹ else 0 := by rfl

lemma effectiveWeight_ge_obsCount_div {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {vMax : ℝ} (hvMax : ∀ i, v i ≤ vMax) {K : ℕ}
    (S_seq : Fin n → Finset (Fin N)) (hcard : ∀ k, (S_seq k).card ≤ K) (i : Fin N) :
    (obsCount S_seq i : ℝ) / (1 + (K : ℝ) * vMax) ≤ effectiveWeight v S_seq i := by
  have hvMax0 : 0 ≤ vMax := le_trans (hv i) (hvMax i)
  have hbound : ∀ k, totalAttr v (S_seq k) ≤ 1 + (K : ℝ) * vMax := by
    intro k
    rw [totalAttr_def]
    have h1 : ∑ j ∈ S_seq k, v j ≤ ((S_seq k).card : ℝ) * vMax := by
      calc ∑ j ∈ S_seq k, v j ≤ ∑ _j ∈ S_seq k, vMax := Finset.sum_le_sum fun j _ ↦ hvMax j
        _ = ((S_seq k).card : ℝ) * vMax := by simp
    have h2 : ((S_seq k).card : ℝ) * vMax ≤ (K : ℝ) * vMax :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard k)) hvMax0
    linarith
  calc (obsCount S_seq i : ℝ) / (1 + (K : ℝ) * vMax)
      = ∑ k : Fin n, if i ∈ S_seq k then (1 + (K : ℝ) * vMax)⁻¹ else 0 := by
        rw [obsCount, div_eq_mul_inv, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ effectiveWeight v S_seq i := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs
        · exact inv_anti₀ (totalAttr_pos hv (S_seq k)) (hbound k)
        · exact le_rfl

/-- Output specification for Algorithm 1 (PR²B-C): an optimal robust assortment under the
pessimistic MNL model `v^{LCB}` whose selected items all have strictly positive `v_j^{LCB}`
(breaking ties against zero-attraction items, as needed for Lemma D.1; see
`README.md#formalization-notes`). -/
def IsPR2BCOutput (r : Fin N → ℝ) (K : ℕ) (ρ η : ℝ) (S_seq : Fin n → Finset (Fin N))
    (choices : Fin n → Fin (N + 1)) (hv : ∀ i, 0 ≤ vLCB S_seq choices η i)
    (S_hat : Finset (Fin N)) : Prop :=
  IsOptAssortment (constRobustRevenue r (vLCB S_seq choices η) hv ρ) K S_hat ∧
    ∀ j ∈ S_hat, 0 < vLCB S_seq choices η j

lemma isPR2BCOutput_iff (r : Fin N → ℝ) (K : ℕ) (ρ η : ℝ) (S_seq : Fin n → Finset (Fin N))
    (choices : Fin n → Fin (N + 1)) (hv : ∀ i, 0 ≤ vLCB S_seq choices η i)
    (S_hat : Finset (Fin N)) :
    IsPR2BCOutput r K ρ η S_seq choices hv S_hat ↔
      IsOptAssortment (constRobustRevenue r (vLCB S_seq choices η) hv ρ) K S_hat ∧
        ∀ j ∈ S_hat, 0 < vLCB S_seq choices η j := by rfl

/-- Output specification for Algorithm 2 (PR²B-V): an optimal assortment for `pr2bvObj` under
the pessimistic attraction vector `v^{LCB}` and known total attraction `vTotVal`, breaking ties
against zero-attraction items. -/
def IsPR2BVOutput (r : Fin N → ℝ) (K : ℕ) (vTotVal ρ₀ η : ℝ)
    (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    (S_hat : Finset (Fin N)) : Prop :=
  IsOptAssortment (pr2bvObj r (vLCB S_seq choices η) vTotVal ρ₀) K S_hat ∧
    ∀ j ∈ S_hat, 0 < vLCB S_seq choices η j

lemma isPR2BVOutput_iff (r : Fin N → ℝ) (K : ℕ) (vTotVal ρ₀ η : ℝ)
    (S_seq : Fin n → Finset (Fin N)) (choices : Fin n → Fin (N + 1))
    (S_hat : Finset (Fin N)) :
    IsPR2BVOutput r K vTotVal ρ₀ η S_seq choices S_hat ↔
      IsOptAssortment (pr2bvObj r (vLCB S_seq choices η) vTotVal ρ₀) K S_hat ∧
        ∀ j ∈ S_hat, 0 < vLCB S_seq choices η j := by rfl

/-- Robust item-wise coverage condition (`eq: condition_n_i_main`, `eq:_condition_n_i`): every item
`i ∈ S⋆` has positive nominal attraction `0 < v i` (guarding `256 / (138 * v i)`) and appears
sufficiently many times in the observed assortments `{S_k}`. -/
def HasItemwiseCoverage (v : Fin N → ℝ) (vMax : ℝ) (K : ℕ) (δ : ℝ)
    (S_seq : Fin n → Finset (Fin N)) (S_star : Finset (Fin N)) : Prop :=
  ∀ i ∈ S_star, 0 < v i ∧
    138 * max 1 (256 / (138 * v i)) * (1 + vMax) * (1 + (K : ℝ) * vMax) *
      Real.log (3 * (N : ℝ) / δ) ≤ (obsCount S_seq i : ℝ)

lemma hasItemwiseCoverage_iff (v : Fin N → ℝ) (vMax : ℝ) (K : ℕ) (δ : ℝ)
    (S_seq : Fin n → Finset (Fin N)) (S_star : Finset (Fin N)) :
    HasItemwiseCoverage v vMax K δ S_seq S_star ↔
      ∀ i ∈ S_star, 0 < v i ∧
        138 * max 1 (256 / (138 * v i)) * (1 + vMax) * (1 + (K : ℝ) * vMax) *
          Real.log (3 * (N : ℝ) / δ) ≤ (obsCount S_seq i : ℝ) := by rfl

end ObservationalData

end Papers.arxiv_2602_10696
