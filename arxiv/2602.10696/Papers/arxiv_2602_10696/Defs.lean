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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Core Choice Model and Robust Revenue Definitions

This module defines the multinomial logit (MNL) choice model, expected revenue, KL-divergence
distributionally robust expected revenue, and the constant and varying robust set size models
(Examples 1 and 2) from Lu, Han, Zhong, Zhou, and Blanchet,
*Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`), stated on
canonical `Mathlib` probability and information-theory carriers (`PMF`, `InformationTheory.klDiv`).

## Main declarations

* `Papers.arxiv_2602_10696.assortmentSupport`: extended choice set `S_+ = S ∪ {0}` inside
  `Fin (N + 1)` (with `0` modeling the no-purchase option and `i.succ` modeling item `i`).
* `Papers.arxiv_2602_10696.mnlPMF`, `Papers.arxiv_2602_10696.priorPMF`: multinomial logit
  (MNL) choice distribution `P_v(· | S)` and global prior distribution `p_0`.
* `Papers.arxiv_2602_10696.expectedRevenue`, `Papers.arxiv_2602_10696.klBall`,
  `Papers.arxiv_2602_10696.robustRevenue`: expected revenue and KL-distributionally robust
  expected revenue.
* `Papers.arxiv_2602_10696.constRobustRevenue`, `Papers.arxiv_2602_10696.varyingRadius`,
  `Papers.arxiv_2602_10696.varyingRobustRevenue`, `Papers.arxiv_2602_10696.priorRobustRevenue`:
  constant and varying robust set size formulations (Examples 1 and 2).

## Source correspondence

* `tex/preliminaries.tex`: Section 2.1 (`eq:_mnl`, `eq: revenue`, `eq: robust revenue`),
  Section 2.2 (`exp: jin`, `exp: new`, `eq: rho new`,
  `eq: conditioned robust revenue formulation`, `eq:rho_vary_simplified`,
  `eq:rho_vary_properties`, `eq:rho_compare_const_vary`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later results.
-/

public section

namespace Papers.arxiv_2602_10696

open scoped ENNReal BigOperators
open MeasureTheory InformationTheory

section ChoiceModel

variable {N : ℕ}

/-- Extended customer choice set `S_+ = S ∪ {0}` represented inside `Fin (N + 1)`, where
`0` represents the no-purchase option and `i.succ` represents item `i`. -/
def assortmentSupport (S : Finset (Fin N)) : Finset (Fin (N + 1)) :=
  insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)

lemma assortmentSupport_def (S : Finset (Fin N)) :
    assortmentSupport S = insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩) := by rfl

@[simp]
lemma zero_mem_assortmentSupport (S : Finset (Fin N)) : (0 : Fin (N + 1)) ∈ assortmentSupport S :=
  Finset.mem_insert_self 0 _

@[simp]
lemma succ_mem_assortmentSupport (S : Finset (Fin N)) (i : Fin N) :
    i.succ ∈ assortmentSupport S ↔ i ∈ S := by
  simp [assortmentSupport, Fin.succ_ne_zero]

@[simp]
lemma card_assortmentSupport (S : Finset (Fin N)) :
    (assortmentSupport S).card = S.card + 1 := by
  rw [assortmentSupport, Finset.card_insert_of_notMem]
  · simp
  · simp [Fin.succ_ne_zero]

lemma assortmentSupport_univ :
    assortmentSupport (Finset.univ : Finset (Fin N)) = Finset.univ := by
  ext x
  refine Fin.cases ?_ ?_ x <;> simp

/-- Extended revenue vector assigning `0` to the no-purchase option `0` and `r i` to `i.succ`. -/
def extRevenue (r : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cons 0 r

lemma extRevenue_def (r : Fin N → ℝ) : extRevenue r = Fin.cons 0 r := by rfl

@[simp]
lemma extRevenue_zero (r : Fin N → ℝ) : extRevenue r 0 = 0 := by rfl

@[simp]
lemma extRevenue_succ (r : Fin N → ℝ) (i : Fin N) : extRevenue r i.succ = r i := by rfl

lemma extRevenue_nonneg {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) (x : Fin (N + 1)) :
    0 ≤ extRevenue r x :=
  Fin.cases (by simp) (fun i ↦ hr i) x

lemma extRevenue_le {r : Fin N → ℝ} {rMax : ℝ} (hrMax : 0 ≤ rMax) (hr : ∀ i, r i ≤ rMax)
    (x : Fin (N + 1)) : extRevenue r x ≤ rMax :=
  Fin.cases (by simpa using hrMax) (fun i ↦ hr i) x

/-- Extended attraction vector assigning `v₀ = 1` to the no-purchase option `0` and `v i` to
`i.succ`. -/
def extAttr (v : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cons 1 v

lemma extAttr_def (v : Fin N → ℝ) : extAttr v = Fin.cons 1 v := by rfl

@[simp]
lemma extAttr_zero (v : Fin N → ℝ) : extAttr v 0 = 1 := by rfl

@[simp]
lemma extAttr_succ (v : Fin N → ℝ) (i : Fin N) : extAttr v i.succ = v i := by rfl

lemma extAttr_nonneg {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (x : Fin (N + 1)) :
    0 ≤ extAttr v x :=
  Fin.cases (by simp) (fun i ↦ hv i) x

/-- Sum of attraction parameters over an assortment `S`, written `v(S) = ∑_{i ∈ S} v_i`. -/
def attrSum (v : Fin N → ℝ) (S : Finset (Fin N)) : ℝ :=
  ∑ i ∈ S, v i

lemma attrSum_def (v : Fin N → ℝ) (S : Finset (Fin N)) : attrSum v S = ∑ i ∈ S, v i := by rfl

@[simp]
lemma attrSum_empty (v : Fin N → ℝ) : attrSum v ∅ = 0 := by simp [attrSum]

lemma attrSum_nonneg {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    0 ≤ attrSum v S :=
  Finset.sum_nonneg fun i _ ↦ hv i

lemma attrSum_mono {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {S T : Finset (Fin N)} (hST : S ⊆ T) :
    attrSum v S ≤ attrSum v T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ hv i

/-- Total attraction of an assortment `S` including the no-purchase option `v₀ = 1`, i.e.,
`∑_{j ∈ S_+} v_j = 1 + ∑_{j ∈ S} v_j`. -/
def totalAttr (v : Fin N → ℝ) (S : Finset (Fin N)) : ℝ :=
  1 + attrSum v S

lemma totalAttr_def (v : Fin N → ℝ) (S : Finset (Fin N)) :
    totalAttr v S = 1 + ∑ i ∈ S, v i := by rfl

@[simp]
lemma totalAttr_empty (v : Fin N → ℝ) : totalAttr v ∅ = 1 := by simp [totalAttr]

lemma one_le_totalAttr {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    1 ≤ totalAttr v S := by
  unfold totalAttr
  linarith [attrSum_nonneg hv S]

lemma totalAttr_pos {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    0 < totalAttr v S :=
  lt_of_lt_of_le zero_lt_one (one_le_totalAttr hv S)

lemma totalAttr_mono {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {S T : Finset (Fin N)} (hST : S ⊆ T) :
    totalAttr v S ≤ totalAttr v T := by
  unfold totalAttr
  linarith [attrSum_mono hv hST]

lemma sum_extAttr_assortmentSupport (v : Fin N → ℝ) (S : Finset (Fin N)) :
    ∑ x ∈ assortmentSupport S, extAttr v x = totalAttr v S := by
  rw [assortmentSupport, Finset.sum_insert (by simp [Fin.succ_ne_zero]), Finset.sum_map]
  simp [totalAttr, attrSum]

/-- Total attraction over all `N` items, `v_tot = ∑_{i ∈ [N]} v_i`. -/
def vTot (v : Fin N → ℝ) : ℝ :=
  attrSum v Finset.univ

lemma vTot_def (v : Fin N → ℝ) : vTot v = ∑ i : Fin N, v i := by rfl

lemma vTot_nonneg {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ vTot v :=
  attrSum_nonneg hv Finset.univ

/-- Total attraction over `[N]_+`, `v_all = 1 + ∑_{i ∈ [N]} v_i`. -/
def vAll (v : Fin N → ℝ) : ℝ :=
  1 + vTot v

lemma vAll_def (v : Fin N → ℝ) : vAll v = 1 + vTot v := by rfl

lemma vAll_eq_totalAttr_univ (v : Fin N → ℝ) : vAll v = totalAttr v Finset.univ := by rfl

lemma one_le_vAll {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) : 1 ≤ vAll v :=
  one_le_totalAttr hv Finset.univ

lemma vAll_pos {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 < vAll v :=
  totalAttr_pos hv Finset.univ

lemma totalAttr_le_vAll {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    totalAttr v S ≤ vAll v :=
  totalAttr_mono hv (Finset.subset_univ S)

/-- Real-valued choice probability weights of the MNL model given assortment `S`. -/
noncomputable def mnlWeight (v : Fin N → ℝ) (S : Finset (Fin N)) (x : Fin (N + 1)) : ℝ :=
  if x ∈ assortmentSupport S then extAttr v x / totalAttr v S else 0

lemma mnlWeight_def (v : Fin N → ℝ) (S : Finset (Fin N)) (x : Fin (N + 1)) :
    mnlWeight v S x = if x ∈ assortmentSupport S then extAttr v x / totalAttr v S else 0 := by
  rfl

@[simp]
lemma mnlWeight_zero (v : Fin N → ℝ) (S : Finset (Fin N)) :
    mnlWeight v S 0 = 1 / totalAttr v S := by
  simp [mnlWeight]

@[simp]
lemma mnlWeight_succ_eq_ite (v : Fin N → ℝ) (S : Finset (Fin N)) (i : Fin N) :
    mnlWeight v S i.succ = if i ∈ S then v i / totalAttr v S else 0 := by
  simp [mnlWeight]

lemma mnlWeight_succ_of_mem (v : Fin N → ℝ) {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) :
    mnlWeight v S i.succ = v i / totalAttr v S := by
  simp [hi]

lemma mnlWeight_succ_of_notMem (v : Fin N → ℝ) {S : Finset (Fin N)} {i : Fin N} (hi : i ∉ S) :
    mnlWeight v S i.succ = 0 := by
  simp [hi]

lemma mnlWeight_nonneg {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N))
    (x : Fin (N + 1)) : 0 ≤ mnlWeight v S x := by
  unfold mnlWeight
  split_ifs
  · exact div_nonneg (extAttr_nonneg hv x) (le_of_lt (totalAttr_pos hv S))
  · exact le_rfl

lemma sum_mnlWeight {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    ∑ x : Fin (N + 1), mnlWeight v S x = 1 := by
  have hpos : totalAttr v S ≠ 0 := ne_of_gt (totalAttr_pos hv S)
  calc
    ∑ x : Fin (N + 1), mnlWeight v S x
        = ∑ x ∈ assortmentSupport S, extAttr v x / totalAttr v S := by
          rw [← Finset.sum_subset (Finset.subset_univ (assortmentSupport S))]
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp [mnlWeight, hx]
          · intro x _ hx
            simp [mnlWeight, hx]
    _ = (∑ x ∈ assortmentSupport S, extAttr v x) / totalAttr v S := by
          rw [Finset.sum_div]
    _ = 1 := by
          rw [sum_extAttr_assortmentSupport, div_self hpos]

/-- Multinomial logit (MNL) choice distribution `P_v(· | S)` as a `PMF (Fin (N + 1))`. -/
noncomputable def mnlPMF (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    PMF (Fin (N + 1)) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (mnlWeight v S x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ mnlWeight_nonneg hv S x),
      sum_mnlWeight hv S, ENNReal.ofReal_one]

@[simp]
lemma mnlPMF_apply (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N))
    (x : Fin (N + 1)) :
    mnlPMF v hv S x = ENNReal.ofReal (mnlWeight v S x) := by
  simp [mnlPMF]

lemma toReal_mnlPMF_apply (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N))
    (x : Fin (N + 1)) :
    (mnlPMF v hv S x).toReal = mnlWeight v S x := by
  rw [mnlPMF_apply, ENNReal.toReal_ofReal (mnlWeight_nonneg hv S x)]

lemma mnlPMF_apply_zero (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    mnlPMF v hv S 0 = ENNReal.ofReal (1 / totalAttr v S) := by
  simp

lemma mnlPMF_apply_zero_ne_zero (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    mnlPMF v hv S 0 ≠ 0 := by
  rw [mnlPMF_apply_zero]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos zero_lt_one (totalAttr_pos hv S)))

lemma mnlPMF_apply_succ_of_mem (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) {S : Finset (Fin N)}
    {i : Fin N} (hi : i ∈ S) :
    mnlPMF v hv S i.succ = ENNReal.ofReal (v i / totalAttr v S) := by
  simp [mnlWeight_succ_of_mem v hi]

lemma mnlPMF_apply_succ_of_notMem (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) {S : Finset (Fin N)}
    {i : Fin N} (hi : i ∉ S) :
    mnlPMF v hv S i.succ = 0 := by
  simp [mnlWeight_succ_of_notMem v hi]

/-- Prior distribution `p_0` over `[N]_+` induced by the MNL attraction parameters `v`. -/
noncomputable def priorPMF (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) : PMF (Fin (N + 1)) :=
  mnlPMF v hv Finset.univ

lemma priorPMF_def (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) :
    priorPMF v hv = mnlPMF v hv Finset.univ := by rfl

@[simp]
lemma toReal_priorPMF_apply (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (x : Fin (N + 1)) :
    (priorPMF v hv x).toReal = extAttr v x / vAll v := by
  rw [priorPMF, toReal_mnlPMF_apply, mnlWeight, assortmentSupport_univ,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ x) h), vAll_eq_totalAttr_univ]

/-- Expected revenue `R(S; Q) = ∑_{j ∈ [N]} Q(j) r_j` of a choice distribution `Q`. -/
noncomputable def expectedRevenue (r : Fin N → ℝ) (Q : PMF (Fin (N + 1))) : ℝ :=
  ∑ i : Fin N, (Q i.succ).toReal * r i

lemma expectedRevenue_def (r : Fin N → ℝ) (Q : PMF (Fin (N + 1))) :
    expectedRevenue r Q = ∑ i : Fin N, (Q i.succ).toReal * r i := by rfl

lemma expectedRevenue_eq_sum_fin (r : Fin N → ℝ) (Q : PMF (Fin (N + 1))) :
    expectedRevenue r Q = ∑ x : Fin (N + 1), (Q x).toReal * extRevenue r x := by
  rw [Fin.sum_univ_succ]
  simp [expectedRevenue]

lemma expectedRevenue_nonneg {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) (Q : PMF (Fin (N + 1))) :
    0 ≤ expectedRevenue r Q :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hr i)

lemma sum_toReal_pmf (Q : PMF (Fin (N + 1))) :
    ∑ x : Fin (N + 1), (Q x).toReal = 1 := by
  have htsum : ∑ x : Fin (N + 1), Q x = 1 := by
    simpa [tsum_fintype] using Q.tsum_coe
  have hne : ∀ x : Fin (N + 1), Q x ≠ ∞ := fun x ↦ PMF.apply_ne_top Q x
  rw [← ENNReal.toReal_sum (fun x _ ↦ hne x), htsum, ENNReal.toReal_one]

lemma expectedRevenue_le {r : Fin N → ℝ} {rMax : ℝ} (hrMax : 0 ≤ rMax) (hr : ∀ i, r i ≤ rMax)
    (Q : PMF (Fin (N + 1))) : expectedRevenue r Q ≤ rMax := by
  rw [expectedRevenue_eq_sum_fin]
  calc
    ∑ x : Fin (N + 1), (Q x).toReal * extRevenue r x
        ≤ ∑ x : Fin (N + 1), (Q x).toReal * rMax := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (extRevenue_le hrMax hr x) ENNReal.toReal_nonneg
    _ = (∑ x : Fin (N + 1), (Q x).toReal) * rMax := by rw [Finset.sum_mul]
    _ = rMax := by rw [sum_toReal_pmf Q, one_mul]

/-- KL-divergence ball of radius `ρ` centered at `P : PMF (Fin (N + 1))`, defined via
Mathlib's canonical `InformationTheory.klDiv` on discrete probability measures. -/
def klBall (P : PMF (Fin (N + 1))) (ρ : ℝ) : Set (PMF (Fin (N + 1))) :=
  {Q | klDiv Q.toMeasure P.toMeasure ≤ ENNReal.ofReal ρ}

lemma klBall_def (P : PMF (Fin (N + 1))) (ρ : ℝ) :
    klBall P ρ = {Q | klDiv Q.toMeasure P.toMeasure ≤ ENNReal.ofReal ρ} := by rfl

@[simp]
lemma mem_klBall_iff {P Q : PMF (Fin (N + 1))} {ρ : ℝ} :
    Q ∈ klBall P ρ ↔ klDiv Q.toMeasure P.toMeasure ≤ ENNReal.ofReal ρ := by rfl

lemma self_mem_klBall (P : PMF (Fin (N + 1))) (ρ : ℝ) : P ∈ klBall P ρ := by
  rw [mem_klBall_iff, klDiv_self]
  exact bot_le

lemma klBall_nonempty (P : PMF (Fin (N + 1))) (ρ : ℝ) : (klBall P ρ).Nonempty :=
  ⟨P, self_mem_klBall P ρ⟩

lemma klBall_mono {P : PMF (Fin (N + 1))} {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    klBall P ρ₁ ⊆ klBall P ρ₂ := fun _ hQ ↦
  le_trans hQ (ENNReal.ofReal_le_ofReal h)

/-- Distributionally robust expected revenue `R_ρ(S; P)` as the infimum of expected revenue over
the KL ball of radius `ρ` around `P`. -/
noncomputable def robustRevenue (r : Fin N → ℝ) (P : PMF (Fin (N + 1))) (ρ : ℝ) : ℝ :=
  sInf (expectedRevenue r '' klBall P ρ)

lemma robustRevenue_def (r : Fin N → ℝ) (P : PMF (Fin (N + 1))) (ρ : ℝ) :
    robustRevenue r P ρ = sInf (expectedRevenue r '' klBall P ρ) := by rfl

lemma bddBelow_expectedRevenue_klBall {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (P : PMF (Fin (N + 1))) (ρ : ℝ) :
    BddBelow (expectedRevenue r '' klBall P ρ) :=
  ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact expectedRevenue_nonneg hr Q⟩

lemma robustRevenue_nonneg {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (P : PMF (Fin (N + 1))) (ρ : ℝ) : 0 ≤ robustRevenue r P ρ :=
  le_csInf ((klBall_nonempty P ρ).image _) fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ expectedRevenue_nonneg hr Q

lemma robustRevenue_le_expectedRevenue {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    {P Q : PMF (Fin (N + 1))} {ρ : ℝ} (hQ : Q ∈ klBall P ρ) :
    robustRevenue r P ρ ≤ expectedRevenue r Q :=
  csInf_le (bddBelow_expectedRevenue_klBall hr P ρ) ⟨Q, hQ, rfl⟩

lemma robustRevenue_le {r : Fin N → ℝ} {rMax : ℝ} (hr : ∀ i, 0 ≤ r i) (hrMax : 0 ≤ rMax)
    (hrm : ∀ i, r i ≤ rMax) (P : PMF (Fin (N + 1))) (ρ : ℝ) :
    robustRevenue r P ρ ≤ rMax :=
  le_trans (robustRevenue_le_expectedRevenue hr (self_mem_klBall P ρ))
    (expectedRevenue_le hrMax hrm P)

lemma robustRevenue_anti_radius {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (P : PMF (Fin (N + 1))) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    robustRevenue r P ρ₂ ≤ robustRevenue r P ρ₁ :=
  csInf_le_csInf (bddBelow_expectedRevenue_klBall hr P ρ₂)
    ((klBall_nonempty P ρ₁).image _) (Set.image_mono (klBall_mono h))

lemma robustRevenue_zero {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) (P : PMF (Fin (N + 1))) :
    robustRevenue r P 0 = expectedRevenue r P := by
  apply le_antisymm
  · exact robustRevenue_le_expectedRevenue hr (self_mem_klBall P 0)
  · refine le_csInf ((klBall_nonempty P 0).image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    rw [mem_klBall_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero, klDiv_eq_zero_iff] at hQ
    have hQP : Q = P := PMF.toMeasure_injective hQ
    rw [hQP]

/-- Robust expected revenue under the constant robust set size model (Example 1). -/
noncomputable def constRobustRevenue (r v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (ρ : ℝ)
    (S : Finset (Fin N)) : ℝ :=
  robustRevenue r (mnlPMF v hv S) ρ

lemma constRobustRevenue_def (r v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (ρ : ℝ)
    (S : Finset (Fin N)) :
    constRobustRevenue r v hv ρ S = robustRevenue r (mnlPMF v hv S) ρ := by rfl

/-- Positive auxiliary parameter `a†(v_tot, ρ₀) = (1 - e^{-ρ₀})(1 + v_tot)` appearing in
Example 2 and its dual reformulations. -/
noncomputable def aDagger (vTotVal ρ₀ : ℝ) : ℝ :=
  (1 - Real.exp (-ρ₀)) * (1 + vTotVal)

lemma aDagger_def (vTotVal ρ₀ : ℝ) :
    aDagger vTotVal ρ₀ = (1 - Real.exp (-ρ₀)) * (1 + vTotVal) := by rfl

lemma aDagger_nonneg {vTotVal ρ₀ : ℝ} (hv : 0 ≤ vTotVal) (hρ : 0 ≤ ρ₀) :
    0 ≤ aDagger vTotVal ρ₀ := by
  unfold aDagger
  have h1 : Real.exp (-ρ₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact mul_nonneg (by linarith) (by linarith)

lemma aDagger_pos {vTotVal ρ₀ : ℝ} (hv : 0 ≤ vTotVal) (hρ : 0 < ρ₀) :
    0 < aDagger vTotVal ρ₀ := by
  unfold aDagger
  have h1 : Real.exp (-ρ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos (by linarith) (by linarith)

lemma aDagger_lt_one_iff {vTotVal ρ₀ : ℝ} (hv : 0 ≤ vTotVal) :
    aDagger vTotVal ρ₀ < 1 ↔ ρ₀ < Real.log ((1 + vTotVal) / vTotVal) ∨ vTotVal = 0 := by
  by_cases hv0 : vTotVal = 0
  · subst hv0
    simp only [aDagger, add_zero, mul_one, or_true, iff_true]
    linarith [Real.exp_pos (-ρ₀)]
  · have hvpos : 0 < vTotVal := lt_of_le_of_ne hv (Ne.symm hv0)
    have h1v : 0 < 1 + vTotVal := by linarith
    simp only [hv0, or_false]
    rw [aDagger]
    constructor
    · intro h
      have h1 : Real.exp (-ρ₀) > vTotVal / (1 + vTotVal) := by
        rw [gt_iff_lt, div_lt_iff₀ h1v]
        linarith
      have h2 : Real.exp ρ₀ < (1 + vTotVal) / vTotVal := by
        rw [Real.exp_neg] at h1
        rw [lt_div_iff₀ hvpos]
        have he : 0 < Real.exp ρ₀ := Real.exp_pos ρ₀
        have h3 : vTotVal / (1 + vTotVal) * Real.exp ρ₀ < (Real.exp ρ₀)⁻¹ * Real.exp ρ₀ :=
          mul_lt_mul_of_pos_right h1 he
        rw [inv_mul_cancel₀ (ne_of_gt he), div_mul_eq_mul_div, div_lt_one h1v] at h3
        linarith
      exact (Real.lt_log_iff_exp_lt (div_pos h1v hvpos)).mpr h2
    · intro h
      have h2 : Real.exp ρ₀ < (1 + vTotVal) / vTotVal :=
        (Real.lt_log_iff_exp_lt (div_pos h1v hvpos)).mp h
      rw [lt_div_iff₀ hvpos] at h2
      have he : 0 < Real.exp ρ₀ := Real.exp_pos ρ₀
      have h3 : vTotVal / (1 + vTotVal) < (Real.exp ρ₀)⁻¹ := by
        rw [lt_inv_comm₀ (div_pos hvpos h1v) he, inv_div]
        exact (lt_div_iff₀ hvpos).mpr h2
      rw [← Real.exp_neg] at h3
      have h4 : vTotVal < Real.exp (-ρ₀) * (1 + vTotVal) := (div_lt_iff₀ h1v).mp h3
      linarith

lemma aDagger_lt_one_of_lt_log {vTotVal ρ₀ : ℝ} (hv : 0 ≤ vTotVal)
    (hρ : vTotVal = 0 ∨ ρ₀ < Real.log ((1 + vTotVal) / vTotVal)) :
    aDagger vTotVal ρ₀ < 1 :=
  (aDagger_lt_one_iff hv).mpr (by tauto)

/-- Varying robust set size function `ρ(S; v)` from Example 2 (`eq: rho new`). -/
noncomputable def varyingRadius (v : Fin N → ℝ) (ρ₀ : ℝ) (S : Finset (Fin N)) : ℝ :=
  ρ₀ - Real.log (Real.exp ρ₀ - (Real.exp ρ₀ - 1) * vAll v / totalAttr v S)

lemma varyingRadius_def (v : Fin N → ℝ) (ρ₀ : ℝ) (S : Finset (Fin N)) :
    varyingRadius v ρ₀ S =
      ρ₀ - Real.log (Real.exp ρ₀ - (Real.exp ρ₀ - 1) * vAll v / totalAttr v S) := by rfl

private lemma exp_sub_factor_eq (x y ρ₀ : ℝ) (hx : x ≠ 0) :
    Real.exp ρ₀ - (Real.exp ρ₀ - 1) * (1 + y) / x =
      Real.exp ρ₀ * ((x - aDagger y ρ₀) / x) := by
  have he : Real.exp ρ₀ ≠ 0 := (Real.exp_pos ρ₀).ne'
  rw [aDagger, Real.exp_neg]
  field_simp [hx, he]

lemma varyingRadius_arg_pos {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {ρ₀ : ℝ}
    (ha : aDagger (vTot v) ρ₀ < 1) (S : Finset (Fin N)) :
    0 < Real.exp ρ₀ - (Real.exp ρ₀ - 1) * vAll v / totalAttr v S := by
  have hS : 0 < totalAttr v S := totalAttr_pos hv S
  have h1S : 1 ≤ totalAttr v S := one_le_totalAttr hv S
  have he : 0 < Real.exp ρ₀ := Real.exp_pos ρ₀
  rw [vAll_def, exp_sub_factor_eq (totalAttr v S) (vTot v) ρ₀ (ne_of_gt hS)]
  exact mul_pos he (div_pos (by linarith) hS)

/-- Simplified form of the varying robust set size (`eq:rho_vary_simplified`):
`ρ_vary(S; v) = -log(1 - (1 - e^{-ρ₀}) · v_all / v_S)`. -/
theorem varyingRadius_eq_neg_log {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {ρ₀ : ℝ}
    (ha : aDagger (vTot v) ρ₀ < 1) (S : Finset (Fin N)) :
    varyingRadius v ρ₀ S = -Real.log (1 - aDagger (vTot v) ρ₀ / totalAttr v S) := by
  have hS : 0 < totalAttr v S := totalAttr_pos hv S
  have h1S : 1 ≤ totalAttr v S := one_le_totalAttr hv S
  have he : 0 < Real.exp ρ₀ := Real.exp_pos ρ₀
  have hpos : 0 < 1 - aDagger (vTot v) ρ₀ / totalAttr v S := by
    rw [sub_pos, div_lt_one hS]
    linarith
  have hfrac : (totalAttr v S - aDagger (vTot v) ρ₀) / totalAttr v S =
      1 - aDagger (vTot v) ρ₀ / totalAttr v S := by
    field_simp [ne_of_gt hS]
  rw [varyingRadius, vAll_def, exp_sub_factor_eq (totalAttr v S) (vTot v) ρ₀ (ne_of_gt hS),
    hfrac, Real.log_mul (ne_of_gt he) (ne_of_gt hpos), Real.log_exp]
  ring

/-- At the full assortment `[N]`, the varying robust set size equals `ρ₀`
(`eq:rho_vary_properties`). -/
theorem varyingRadius_univ {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (ρ₀ : ℝ) :
    varyingRadius v ρ₀ Finset.univ = ρ₀ := by
  have hpos : vAll v ≠ 0 := ne_of_gt (vAll_pos hv)
  rw [varyingRadius, ← vAll_eq_totalAttr_univ, mul_div_cancel_right₀ _ hpos]
  simp

/-- The varying robust set size is always at least `ρ₀` (`eq:rho_vary_properties`,
`eq:rho_compare_const_vary`). -/
theorem le_varyingRadius {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (ha : aDagger (vTot v) ρ₀ < 1) (S : Finset (Fin N)) :
    ρ₀ ≤ varyingRadius v ρ₀ S := by
  rw [varyingRadius_eq_neg_log hv ha S]
  have hS : 0 < totalAttr v S := totalAttr_pos hv S
  have hSv : totalAttr v S ≤ vAll v := totalAttr_le_vAll hv S
  have ha0 : 0 ≤ aDagger (vTot v) ρ₀ := aDagger_nonneg (vTot_nonneg hv) hρ₀
  have hpos : 0 < 1 - aDagger (vTot v) ρ₀ / totalAttr v S := by
    rw [sub_pos, div_lt_one hS]
    linarith [one_le_totalAttr hv S]
  have hle : 1 - aDagger (vTot v) ρ₀ / totalAttr v S ≤ Real.exp (-ρ₀) := by
    have hdiv : aDagger (vTot v) ρ₀ / vAll v ≤ aDagger (vTot v) ρ₀ / totalAttr v S :=
      div_le_div_of_nonneg_left ha0 hS hSv
    have hval : aDagger (vTot v) ρ₀ / vAll v = 1 - Real.exp (-ρ₀) := by
      rw [aDagger, ← vAll_def, mul_div_cancel_right₀ _ (ne_of_gt (vAll_pos hv))]
    linarith
  have hlog : Real.log (1 - aDagger (vTot v) ρ₀ / totalAttr v S) ≤ -ρ₀ := by
    calc Real.log (1 - aDagger (vTot v) ρ₀ / totalAttr v S)
        ≤ Real.log (Real.exp (-ρ₀)) := Real.log_le_log hpos hle
      _ = -ρ₀ := Real.log_exp _
  linarith

lemma varyingRadius_nonneg {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (ha : aDagger (vTot v) ρ₀ < 1) (S : Finset (Fin N)) :
    0 ≤ varyingRadius v ρ₀ S :=
  le_trans hρ₀ (le_varyingRadius hv hρ₀ ha S)

/-- Robust expected revenue under the varying robust set size model (Example 2). -/
noncomputable def varyingRobustRevenue (r v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (ρ₀ : ℝ)
    (S : Finset (Fin N)) : ℝ :=
  robustRevenue r (mnlPMF v hv S) (varyingRadius v ρ₀ S)

lemma varyingRobustRevenue_def (r v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (ρ₀ : ℝ)
    (S : Finset (Fin N)) :
    varyingRobustRevenue r v hv ρ₀ S =
      robustRevenue r (mnlPMF v hv S) (varyingRadius v ρ₀ S) := by rfl

/-- Conditional expected revenue `E_{j ~ p | j ∈ S_+}[r_j]` given a global prior distribution
`p` over `[N]_+` (`eq: conditioned robust revenue formulation`). -/
noncomputable def priorCondRevenue (r : Fin N → ℝ) (S : Finset (Fin N))
    (p : PMF (Fin (N + 1))) : ℝ :=
  (∑ i ∈ S, (p i.succ).toReal * r i) / (∑ x ∈ assortmentSupport S, (p x).toReal)

lemma priorCondRevenue_def (r : Fin N → ℝ) (S : Finset (Fin N)) (p : PMF (Fin (N + 1))) :
    priorCondRevenue r S p =
      (∑ i ∈ S, (p i.succ).toReal * r i) / (∑ x ∈ assortmentSupport S, (p x).toReal) := by
  rfl

/-- Prior-robustified expected revenue `\tilde{R}_{ρ₀}(S; p_0)` in Example 2
(`eq: conditioned robust revenue formulation`). -/
noncomputable def priorRobustRevenue (r v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (ρ₀ : ℝ)
    (S : Finset (Fin N)) : ℝ :=
  sInf (priorCondRevenue r S '' klBall (priorPMF v hv) ρ₀)

lemma priorRobustRevenue_def (r v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (ρ₀ : ℝ)
    (S : Finset (Fin N)) :
    priorRobustRevenue r v hv ρ₀ S =
      sInf (priorCondRevenue r S '' klBall (priorPMF v hv) ρ₀) := by rfl

end ChoiceModel

end Papers.arxiv_2602_10696
