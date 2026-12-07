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

public import Papers.arxiv_2602_10696.Duality
public import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Generalized Curve Family, Intersection Bounds, and Quasiconvexity

This module formalizes the geometric curve family `g_i(t, λ)`, dual level-set reformulation
`eq: computation new 2`, repaired intersection bound (`lem: intersection`), and quasiconvexity /
unimodality of `∑_{i ∈ S_+} g_i(t, λ)` from Lu, Han, Zhong, Zhou, and Blanchet,
*Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`), unified across
Example 1 (`c = exp(-ρ)`) and Example 2 (`c = 1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10696.gCurveShift`, `Papers.arxiv_2602_10696.gCurve`,
  `Papers.arxiv_2602_10696.gAssortmentShift`, `Papers.arxiv_2602_10696.gAssortment`,
  `Papers.arxiv_2602_10696.aboveRevSet`: shifted curve family and `𝒩(t) = {i | t ≤ r_i}`.
* `Papers.arxiv_2602_10696.le_varyingDualObj_iff_gAssortment_le`,
  `Papers.arxiv_2602_10696.le_constDualObj_iff_gAssortmentShift_le`: dual reformulations.
* `Papers.arxiv_2602_10696.curveIntersections`,
  `Papers.arxiv_2602_10696.pairwise_intersection_subsingleton`,
  `Papers.arxiv_2602_10696.ncard_curveIntersections_le`: repaired Lemma `lem: intersection`
  (`≤ N(N-1)/2` on `(0, ∞)` for `t < r_i`, positive `v_i`, distinct `(v_i, r_i)`, plus the
  continuous `t = 0` extension `curveIntersectionsZeroCont` and tightness witness for `N = 2`).
* `Papers.arxiv_2602_10696.quasiconvexOn_gAssortmentShift`,
  `Papers.arxiv_2602_10696.gDerivNumer`, `Papers.arxiv_2602_10696.gMinFun`,
  `Papers.arxiv_2602_10696.gMinVarying`, `Papers.arxiv_2602_10696.gMinAboveRev`:
  derivative unimodality, quasiconvexity, and auxiliary `G(t)` minimization.

## Source correspondence

* `tex/appendix/computation.tex`: Appendix A.3 (`eq: computation new 2`, `lem: intersection`).

## Formalization Notes

Repairs `lem: intersection` (`tex/appendix/computation.tex:140-142`): requires `t < r_i`,
`0 < v_i`, and pairwise distinct `(v_i, r_i)`, and replaces the strict `< N(N-1)/2` claim with
the tight `≤ N(N-1)/2` bound (attained at `N = 2`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators
open Filter Topology

section CurveFamilyAndDualReformulation

variable {N : ℕ}

/-- Shifted curve function `g_{i,c}(t, λ) = v_i * (exp((t - r_i) / λ) - c)`, unifying
Example 2 (`c = 1`, `gCurve`) and Example 1 (`c = exp(-ρ)`). -/
noncomputable def gCurveShift (v r : Fin N → ℝ) (c t lam : ℝ) (i : Fin N) : ℝ :=
  v i * (Real.exp ((t - r i) / lam) - c)

lemma gCurveShift_def (v r : Fin N → ℝ) (c t lam : ℝ) (i : Fin N) :
    gCurveShift v r c t lam i = v i * (Real.exp ((t - r i) / lam) - c) := by rfl

/-- Standard curve function `g_i(t, λ) = v_i * (exp((t - r_i) / λ) - 1)`
(`tex/appendix/computation.tex:95`). -/
noncomputable def gCurve (v r : Fin N → ℝ) (t lam : ℝ) (i : Fin N) : ℝ :=
  gCurveShift v r 1 t lam i

lemma gCurve_eq_gCurveShift (v r : Fin N → ℝ) (t lam : ℝ) (i : Fin N) :
    gCurve v r t lam i = gCurveShift v r 1 t lam i := by rfl

lemma gCurve_def (v r : Fin N → ℝ) (t lam : ℝ) (i : Fin N) :
    gCurve v r t lam i = v i * (Real.exp ((t - r i) / lam) - 1) := by rfl

/-- Shifted assortment curve sum `∑_{i ∈ S_+} g_{i,c}(t, λ)` with `v₀ = 1` and `r₀ = 0`. -/
noncomputable def gAssortmentShift (v r : Fin N → ℝ) (c t lam : ℝ)
    (S : Finset (Fin N)) : ℝ :=
  (Real.exp (t / lam) - c) + ∑ i ∈ S, gCurveShift v r c t lam i

lemma gAssortmentShift_def (v r : Fin N → ℝ) (c t lam : ℝ) (S : Finset (Fin N)) :
    gAssortmentShift v r c t lam S =
      (Real.exp (t / lam) - c) + ∑ i ∈ S, gCurveShift v r c t lam i := by rfl

@[simp]
lemma gAssortmentShift_empty (v r : Fin N → ℝ) (c t lam : ℝ) :
    gAssortmentShift v r c t lam ∅ = Real.exp (t / lam) - c := by
  simp [gAssortmentShift]

/-- Standard assortment curve sum `∑_{i ∈ S_+} g_i(t, λ)` for Example 2. -/
noncomputable def gAssortment (v r : Fin N → ℝ) (t lam : ℝ) (S : Finset (Fin N)) : ℝ :=
  gAssortmentShift v r 1 t lam S

lemma gAssortment_eq_gAssortmentShift (v r : Fin N → ℝ) (t lam : ℝ) (S : Finset (Fin N)) :
    gAssortment v r t lam S = gAssortmentShift v r 1 t lam S := by rfl

lemma gAssortment_def (v r : Fin N → ℝ) (t lam : ℝ) (S : Finset (Fin N)) :
    gAssortment v r t lam S =
      (Real.exp (t / lam) - 1) + ∑ i ∈ S, gCurve v r t lam i := by rfl

/-- High-revenue item set `𝒩(t) = {i ∈ [N] : t ≤ r_i}` (`computation.tex:127`). -/
noncomputable def aboveRevSet (r : Fin N → ℝ) (t : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ t ≤ r i

lemma aboveRevSet_def (r : Fin N → ℝ) (t : ℝ) :
    aboveRevSet r t = Finset.univ.filter fun i ↦ t ≤ r i := by rfl

@[simp]
lemma mem_aboveRevSet {r : Fin N → ℝ} {t : ℝ} {i : Fin N} :
    i ∈ aboveRevSet r t ↔ t ≤ r i := by
  simp [aboveRevSet]

private lemma continuousAt_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuousAt_gCurveShift (v r : Fin N → ℝ) (c t : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (i : Fin N) :
    ContinuousAt (fun l ↦ gCurveShift v r c t l i) lam := by
  simp only [gCurveShift_def]
  exact continuousAt_const.mul ((continuousAt_const.div continuousAt_id hlam).rexp.sub
    continuousAt_const)

lemma continuousAt_gAssortmentShift (v r : Fin N → ℝ) (c t : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (S : Finset (Fin N)) :
    ContinuousAt (fun l ↦ gAssortmentShift v r c t l S) lam := by
  simp only [gAssortmentShift_def]
  exact ((continuousAt_const.div continuousAt_id hlam).rexp.sub continuousAt_const).add
    (continuousAt_sum S fun i _ ↦ continuousAt_gCurveShift v r c t hlam i)

lemma gCurveShift_mono_t {v r : Fin N → ℝ} {c : ℝ} {t₁ t₂ lam : ℝ} {i : Fin N} (hvi : 0 ≤ v i)
    (hlam : 0 < lam) (ht : t₁ ≤ t₂) :
    gCurveShift v r c t₁ lam i ≤ gCurveShift v r c t₂ lam i := by
  rw [gCurveShift_def, gCurveShift_def]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (sub_le_sub_right ht _) hlam.le)) c) hvi

lemma gAssortmentShift_mono_t {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {c t₁ t₂ lam : ℝ}
    (hlam : 0 < lam) (ht : t₁ ≤ t₂) (S : Finset (Fin N)) :
    gAssortmentShift v r c t₁ lam S ≤ gAssortmentShift v r c t₂ lam S := by
  rw [gAssortmentShift_def, gAssortmentShift_def]
  exact add_le_add (sub_le_sub_right (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right ht hlam.le)) c)
    (Finset.sum_le_sum fun i _ ↦ gCurveShift_mono_t (hv i) hlam ht)

lemma gAssortmentShift_inter_aboveRevSet_le {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {c t lam : ℝ} (hc : c ≤ 1) (hlam : 0 < lam) (S : Finset (Fin N)) :
    gAssortmentShift v r c t lam (S ∩ aboveRevSet r t) ≤
      gAssortmentShift v r c t lam S := by
  rw [gAssortmentShift_def, gAssortmentShift_def, add_le_add_iff_left]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun i _ hi ↦ ?_
  have hri : r i < t := by
    by_contra hle; exact hi (Finset.mem_inter.mpr ⟨‹_›, mem_aboveRevSet.mpr (not_lt.mp hle)⟩)
  rw [gCurveShift_def]
  have hexp : 1 ≤ Real.exp ((t - r i) / lam) :=
    Real.one_le_exp (div_nonneg (sub_nonneg.mpr hri.le) hlam.le)
  exact mul_nonneg (hv i) (by linarith)

lemma gCurve_nonpos_of_mem_aboveRevSet {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {t lam : ℝ} (hlam : 0 < lam) {i : Fin N} (hi : i ∈ aboveRevSet r t) :
    gCurve v r t lam i ≤ 0 := by
  rw [gCurve_def]
  have hle : Real.exp ((t - r i) / lam) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mem_aboveRevSet.mp hi)) hlam.le)
  exact mul_nonpos_of_nonneg_of_nonpos (hv i) (sub_nonpos.mpr hle)

private lemma gAssortmentShift_eq_exp_mul_sub {v r : Fin N → ℝ} (c t lam : ℝ)
    (S : Finset (Fin N)) :
    gAssortmentShift v r c t lam S =
      Real.exp (t / lam) * (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) -
        c * totalAttr v S := by
  rw [gAssortmentShift_def, totalAttr_def]
  have hsum : ∑ i ∈ S, gCurveShift v r c t lam i =
      (∑ i ∈ S, Real.exp (t / lam) * (v i * Real.exp (-r i / lam))) -
        c * ∑ i ∈ S, v i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gCurveShift_def, mul_sub, show (t - r i) / lam = t / lam + -r i / lam by ring,
      Real.exp_add]
    ring
  rw [hsum, show Real.exp (t / lam) * (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) =
    Real.exp (t / lam) + ∑ i ∈ S, Real.exp (t / lam) * (v i * Real.exp (-r i / lam)) by
      rw [mul_add, mul_one, Finset.mul_sum]]
  ring

private lemma dual_log_le_iff_gAssortmentShift_le {r v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {c d t lam : ℝ} (hc : 0 < c) (hd : 0 < d) (hlam : 0 < lam) (S : Finset (Fin N)) :
    t ≤ -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / d) + lam * Real.log c ↔
      gAssortmentShift v r c t lam S ≤ c * (d - totalAttr v S) := by
  have hnum : 0 < 1 + ∑ i ∈ S, v i * Real.exp (-r i / lam) := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ S) ↦
      mul_nonneg (hv i) (Real.exp_pos (-r i / lam)).le]
  have h1 : t ≤ -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / d) +
        lam * Real.log c ↔
      Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / d) ≤ -t / lam + Real.log c := by
    rw [← show (lam * Real.log c - t) / lam = -t / lam + Real.log c by
        field_simp [hlam.ne']; ring, le_div_iff₀ hlam]
    constructor <;> intro h <;> linarith
  rw [h1, Real.log_le_iff_le_exp (div_pos hnum hd), div_le_iff₀ hd,
    show -t / lam + Real.log c = Real.log c + -(t / lam) by ring,
    Real.exp_add, Real.exp_log hc, Real.exp_neg, gAssortmentShift_eq_exp_mul_sub]
  have hexp : 0 < Real.exp (t / lam) := Real.exp_pos _
  constructor <;> intro h
  · have hmul := mul_le_mul_of_nonneg_left h hexp.le
    rw [show Real.exp (t / lam) * (c * (Real.exp (t / lam))⁻¹ * d) = c * d by
        field_simp [hexp.ne']] at hmul
    linarith
  · have hmul := mul_le_mul_of_nonneg_left (show Real.exp (t / lam) *
        (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) ≤ c * d by linarith) (inv_pos.mpr hexp).le
    rw [← mul_assoc, inv_mul_cancel₀ hexp.ne', one_mul] at hmul
    linarith [show (Real.exp (t / lam))⁻¹ * (c * d) = d * (c * (Real.exp (t / lam))⁻¹) by ring]

/-- Dual threshold equivalence for Example 2 (`eq: computation new 2`, `0 < λ`):
`t ≤ varyingDualObj r v vTotVal ρ₀ S lam ↔ gAssortment v r t lam S ≤ -aDagger vTotVal ρ₀`. -/
theorem le_varyingDualObj_iff_gAssortment_le {r v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (ha : aDagger vTotVal ρ₀ < 1) (S : Finset (Fin N))
    {t lam : ℝ} (hlam : 0 < lam) :
    t ≤ varyingDualObj r v vTotVal ρ₀ S lam ↔
      gAssortment v r t lam S ≤ -aDagger vTotVal ρ₀ := by
  have hden : 0 < totalAttr v S - aDagger vTotVal ρ₀ := by linarith [one_le_totalAttr hv S]
  rw [varyingDualObj_eq_neg_mul_log hv ha S lam, gAssortment_eq_gAssortmentShift]
  have h := dual_log_le_iff_gAssortmentShift_le (r := r) (v := v) (t := t) hv zero_lt_one hden
    hlam S
  simpa [Real.log_one] using h

/-- Dual threshold equivalence for Example 1 (`0 < λ`):
`t ≤ constDualObj r v ρ S lam ↔ gAssortmentShift v r (Real.exp (-ρ)) t lam S ≤ 0`. -/
theorem le_constDualObj_iff_gAssortmentShift_le {r v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (ρ : ℝ) (S : Finset (Fin N)) {t lam : ℝ} (hlam : 0 < lam) :
    t ≤ constDualObj r v ρ S lam ↔
      gAssortmentShift v r (Real.exp (-ρ)) t lam S ≤ 0 := by
  have h := dual_log_le_iff_gAssortmentShift_le (r := r) (v := v) (t := t) hv (Real.exp_pos (-ρ))
    (totalAttr_pos hv S) hlam S
  rw [sub_self, mul_zero, Real.log_exp] at h
  simpa [constDualObj_def, sub_eq_add_neg, mul_neg] using h

lemma varyingDualBound_pos {rMax : ℝ} (hrMax : 0 < rMax) {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    (S : Finset (Fin N)) :
    0 < varyingDualBound rMax v vTotVal ρ₀ S := by
  have hden : 0 < totalAttr v S - aDagger vTotVal ρ₀ := by linarith [one_le_totalAttr hv S]
  have ha0 : 0 < aDagger vTotVal ρ₀ := aDagger_pos hvTot hρ₀
  rw [varyingDualBound_def]
  exact div_pos hrMax (Real.log_pos ((one_lt_div hden).mpr (by linarith)))

lemma varyingDualObj_neg_of_gt_varyingDualBound {r v : Fin N → ℝ} {rMax : ℝ} (hrMax : 0 ≤ rMax)
    (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal)
    (hρ₀ : 0 < ρ₀) (ha : aDagger vTotVal ρ₀ < 1) {S : Finset (Fin N)} {lam : ℝ}
    (hlam_gt : varyingDualBound rMax v vTotVal ρ₀ S < lam) :
    varyingDualObj r v vTotVal ρ₀ S lam < 0 := by
  have hS : 0 < totalAttr v S := totalAttr_pos hv S
  have hden : 0 < totalAttr v S - aDagger vTotVal ρ₀ := by linarith [one_le_totalAttr hv S]
  have ha0 : 0 < aDagger vTotVal ρ₀ := aDagger_pos hvTot hρ₀
  have hlog_pos : 0 < Real.log (totalAttr v S / (totalAttr v S - aDagger vTotVal ρ₀)) :=
    Real.log_pos ((one_lt_div hden).mpr (by linarith))
  have hlam : 0 < lam :=
    lt_of_le_of_lt (by rw [varyingDualBound_def]; exact div_nonneg hrMax hlog_pos.le) hlam_gt
  have hlow : totalAttr v S * Real.exp (-rMax / lam) ≤
      1 + ∑ i ∈ S, v i * Real.exp (-r i / lam) := by
    have he1 : Real.exp (-rMax / lam) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax) hlam.le)
    rw [totalAttr_def, add_mul, one_mul, Finset.sum_mul]
    refine add_le_add he1 (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hrm i)) hlam.le)) (hv i))
  have hratio : Real.exp (-rMax / lam) * (totalAttr v S / (totalAttr v S - aDagger vTotVal ρ₀)) ≤
      (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - aDagger vTotVal ρ₀) := by
    rw [mul_div_assoc', mul_comm (Real.exp (-rMax / lam))]
    exact div_le_div_of_nonneg_right hlow hden.le
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (div_pos hS hden)) hratio
  rw [Real.log_mul (Real.exp_pos _).ne' (div_pos hS hden).ne', Real.log_exp] at hlog
  rw [varyingDualObj_eq_neg_mul_log hv ha S lam]
  have hmul := mul_le_mul_of_nonneg_left hlog hlam.le
  rw [mul_add, mul_div_cancel₀ (-rMax) hlam.ne'] at hmul
  rw [varyingDualBound_def, div_lt_iff₀ hlog_pos] at hlam_gt
  linarith

lemma constDualObj_neg_of_gt_div {r v : Fin N → ℝ} {rMax : ℝ} (hrMax : 0 ≤ rMax)
    (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) {ρ : ℝ} (hρ : 0 < ρ)
    (S : Finset (Fin N)) {lam : ℝ} (hlam_gt : rMax / ρ < lam) :
    constDualObj r v ρ S lam < 0 := by
  have hlam : 0 < lam := lt_of_le_of_lt (div_nonneg hrMax hρ.le) hlam_gt
  rw [← pmfDualObj_mnlPMF_eq_constDualObj r v hv ρ S lam]
  have hle := pmfDualObj_le_sub_mul hrMax hrm (mnlPMF v hv S) ρ hlam.le
  rw [div_lt_iff₀ hρ] at hlam_gt
  linarith

end CurveFamilyAndDualReformulation

section CurveIntersections

variable {N : ℕ}

/-- Intersection points on `(0, ∞)` among the curves `{g_{i,c}(t, ·)}_{i ∈ A}`. -/
def curveIntersections (v r : Fin N → ℝ) (c t : ℝ) (A : Finset (Fin N)) : Set ℝ :=
  {lam ∈ Set.Ioi 0 | ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧
    gCurveShift v r c t lam i = gCurveShift v r c t lam j}

lemma curveIntersections_def (v r : Fin N → ℝ) (c t : ℝ) (A : Finset (Fin N)) :
    curveIntersections v r c t A =
      {lam ∈ Set.Ioi 0 | ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧
        gCurveShift v r c t lam i = gCurveShift v r c t lam j} := by rfl

lemma mem_curveIntersections {v r : Fin N → ℝ} {c t : ℝ} {A : Finset (Fin N)} {lam : ℝ} :
    lam ∈ curveIntersections v r c t A ↔
      0 < lam ∧ ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧
        gCurveShift v r c t lam i = gCurveShift v r c t lam j := by rfl

private lemma gCurveShift_eq_iff_psi {v r : Fin N → ℝ} {c t lam : ℝ} {i j : Fin N} :
    gCurveShift v r c t lam i = gCurveShift v r c t lam j ↔
      v i * Real.exp (-((r i - t) * (1 / lam))) -
        v j * Real.exp (-((r j - t) * (1 / lam))) = c * (v i - v j) := by
  rw [gCurveShift_def, gCurveShift_def,
    show (t - r i) / lam = -((r i - t) * (1 / lam)) by ring,
    show (t - r j) / lam = -((r j - t) * (1 / lam)) by ring]
  constructor <;> intro h <;> linarith

private lemma psi_deriv {vi vj a b x : ℝ} :
    HasDerivAt (fun z : ℝ ↦ vi * Real.exp (-(a * z)) - vj * Real.exp (-(b * z)))
      (-a * vi * Real.exp (-(a * x)) + b * vj * Real.exp (-(b * x))) x := by
  have h1 := ((hasDerivAt_id x).const_mul a).neg.exp.const_mul vi
  have h2 := ((hasDerivAt_id x).const_mul b).neg.exp.const_mul vj
  exact (h1.sub h2).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)

private lemma psi_deriv_factor {vi vj a b z : ℝ} :
    -a * vi * Real.exp (-(a * z)) + b * vj * Real.exp (-(b * z)) =
      Real.exp (-(b * z)) * (b * vj - a * vi * Real.exp ((b - a) * z)) := by
  rw [mul_sub, mul_left_comm (Real.exp (-(b * z))) (a * vi), ← Real.exp_add,
    show -(b * z) + (b - a) * z = -(a * z) by ring]
  ring

private lemma psi_subsingleton_of_gt_lt {vi vj a b target : ℝ} (hvi : 0 < vi) (hvj : 0 < vj)
    (hv : vj < vi) (ha : 0 < a) (hb : 0 < b) (htarg : 0 < target) (htarg_le : target ≤ vi - vj) :
    {x ∈ Set.Ioi (0 : ℝ) |
      vi * Real.exp (-(a * x)) - vj * Real.exp (-(b * x)) = target}.Subsingleton := by
  let ψ : ℝ → ℝ := fun x ↦ vi * Real.exp (-(a * x)) - vj * Real.exp (-(b * x))
  have hcont : ContinuousOn ψ Set.univ :=
    ((continuous_const.mul (continuous_const.mul continuous_id).neg.rexp).sub
      (continuous_const.mul (continuous_const.mul continuous_id).neg.rexp)).continuousOn
  rcases lt_trichotomy b a with hba | rfl | hab
  · let x₀ : ℝ := Real.log ((a * vi) / (b * vj)) / (a - b)
    have hnum_gt : 1 < (a * vi) / (b * vj) := (one_lt_div (mul_pos hb hvj)).mpr (by nlinarith)
    have hanti : StrictAntiOn ψ (Set.Icc 0 x₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 x₀) (hcont.mono (Set.subset_univ _)) ?_
      intro z hz; rw [interior_Icc] at hz; rw [psi_deriv.deriv]
      have hexp : Real.exp ((a - b) * z) < (a * vi) / (b * vj) := by
        rw [← Real.exp_log (lt_trans zero_lt_one hnum_gt)]
        exact Real.exp_lt_exp.mpr (by have := (lt_div_iff₀ (sub_pos.mpr hba)).mp hz.2; linarith)
      have heq : -a * vi * Real.exp (-(a * z)) + b * vj * Real.exp (-(b * z)) =
          Real.exp (-(a * z)) * (b * vj * Real.exp ((a - b) * z) - a * vi) := by
        rw [mul_sub, mul_left_comm (Real.exp (-(a * z))) (b * vj), ← Real.exp_add,
          show -(a * z) + (a - b) * z = -(b * z) by ring]
        ring
      rw [heq]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _)
        (by linarith [(lt_div_iff₀' (mul_pos hb hvj)).mp hexp])
    have hlt_x₀ : ∀ x ≥ x₀, ψ x < 0 := fun x hx ↦ by
      have hexp_ge := (Real.log_le_iff_le_exp (lt_trans zero_lt_one hnum_gt)).mp
        ((div_le_iff₀' (sub_pos.mpr hba)).mp hx)
      have hratio : vi / vj < (a * vi) / (b * vj) := by
        rw [div_lt_div_iff₀ hvj (mul_pos hb hvj)]
        have hvij := mul_pos hvi hvj
        nlinarith
      have hmul := (div_lt_iff₀ hvj).mp (lt_of_lt_of_le hratio hexp_ge)
      have heq : ψ x = Real.exp (-(a * x)) * (vi - vj * Real.exp ((a - b) * x)) := by
        dsimp only [ψ]
        rw [mul_sub, mul_left_comm (Real.exp (-(a * x))) vj, ← Real.exp_add,
          show -(a * x) + (a - b) * x = -(b * x) by ring]
        ring
      rw [heq]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
    intro x hx y hy
    rcases le_or_gt x₀ x with hxx₀ | hxx₀
    · exact absurd (hx.2 ▸ hlt_x₀ x hxx₀) (not_lt.mpr htarg.le)
    · rcases le_or_gt x₀ y with hyx₀ | hyx₀
      · exact absurd (hy.2 ▸ hlt_x₀ y hyx₀) (not_lt.mpr htarg.le)
      · exact hanti.injOn ⟨(Set.mem_Ioi.mp hx.1).le, hxx₀.le⟩
          ⟨(Set.mem_Ioi.mp hy.1).le, hyx₀.le⟩ (hx.2.trans hy.2.symm)
  · have hanti : StrictAntiOn ψ (Set.Ioi 0) := fun x _ y _ hxy ↦ by
      have := Real.exp_lt_exp.mpr (by nlinarith : -(b * y) < -(b * x))
      dsimp only [ψ]; nlinarith
    exact fun x hx y hy ↦ hanti.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  · by_cases hslope : b * vj ≤ a * vi
    · have hanti : StrictAntiOn ψ (Set.Ioi 0) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (hcont.mono (Set.subset_univ _)) ?_
        intro z hz; rw [interior_Ioi] at hz; rw [psi_deriv.deriv, psi_deriv_factor]
        have := Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hab) hz)
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by nlinarith [mul_pos ha hvi])
      exact fun x hx y hy ↦ hanti.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
    · push Not at hslope
      let x₀ : ℝ := Real.log ((b * vj) / (a * vi)) / (b - a)
      have hnum_gt : 1 < (b * vj) / (a * vi) := (one_lt_div (mul_pos ha hvi)).mpr hslope
      have hx₀_pos : 0 < x₀ := div_pos (Real.log_pos hnum_gt) (sub_pos.mpr hab)
      have hmono : StrictMonoOn ψ (Set.Icc 0 x₀) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀) (hcont.mono (Set.subset_univ _)) ?_
        intro z hz; rw [interior_Icc] at hz; rw [psi_deriv.deriv, psi_deriv_factor]
        have hexp : Real.exp ((b - a) * z) < (b * vj) / (a * vi) := by
          rw [← Real.exp_log (lt_trans zero_lt_one hnum_gt)]
          exact Real.exp_lt_exp.mpr (by have := (lt_div_iff₀ (sub_pos.mpr hab)).mp hz.2; linarith)
        exact mul_pos (Real.exp_pos _) (by linarith [(lt_div_iff₀' (mul_pos ha hvi)).mp hexp])
      have hanti : StrictAntiOn ψ (Set.Ici x₀) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici x₀) (hcont.mono (Set.subset_univ _)) ?_
        intro z hz; rw [interior_Ici] at hz; rw [psi_deriv.deriv, psi_deriv_factor]
        have hexp : (b * vj) / (a * vi) < Real.exp ((b - a) * z) := by
          rw [← Real.exp_log (lt_trans zero_lt_one hnum_gt)]
          exact Real.exp_lt_exp.mpr (by have := (div_lt_iff₀' (sub_pos.mpr hab)).mp hz; linarith)
        exact mul_neg_of_pos_of_neg (Real.exp_pos _)
          (by linarith [(div_lt_iff₀' (mul_pos ha hvi)).mp hexp])
      have hψ0 : ψ 0 = vi - vj := by simp [ψ]
      intro x hx y hy
      rcases le_or_gt x x₀ with hxx₀ | hxx₀
      · have := hmono (Set.left_mem_Icc.mpr hx₀_pos.le) ⟨(Set.mem_Ioi.mp hx.1).le, hxx₀⟩ hx.1
        linarith [hψ0, hx.2]
      · rcases le_or_gt y x₀ with hyx₀ | hyx₀
        · have := hmono (Set.left_mem_Icc.mpr hx₀_pos.le) ⟨(Set.mem_Ioi.mp hy.1).le, hyx₀⟩ hy.1
          linarith [hψ0, hy.2]
        · exact hanti.injOn hxx₀.le hyx₀.le (hx.2.trans hy.2.symm)

/-- Any two curves `g_{i,c}(t, ·)` and `g_{j,c}(t, ·)` with `0 < v_i, v_j`, `t < r_i, r_j`,
`(v_i, r_i) ≠ (v_j, r_j)`, and `0 < c ≤ 1` intersect at most once on `(0, ∞)`. -/
theorem pairwise_intersection_subsingleton {v r : Fin N → ℝ} {c t : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) {i j : Fin N} (hvi : 0 < v i) (hvj : 0 < v j) (hri : t < r i)
    (hrj : t < r j) (hne : (v i, r i) ≠ (v j, r j)) :
    {lam ∈ Set.Ioi 0 | gCurveShift v r c t lam i = gCurveShift v r c t lam j}.Subsingleton := by
  have hof : ∀ p q : Fin N, 0 < v q → v q < v p → t < r p → t < r q →
      {lam ∈ Set.Ioi 0 | gCurveShift v r c t lam p = gCurveShift v r c t lam q}.Subsingleton :=
    fun p q hq hpq hrp hrq l₁ hl₁ l₂ hl₂ ↦ by
      have heq := (psi_subsingleton_of_gt_lt (lt_trans hq hpq) hq hpq (sub_pos.mpr hrp)
        (sub_pos.mpr hrq) (mul_pos hc0 (sub_pos.mpr hpq)) (by nlinarith))
        ⟨div_pos one_pos hl₁.1, gCurveShift_eq_iff_psi.mp hl₁.2⟩
        ⟨div_pos one_pos hl₂.1, gCurveShift_eq_iff_psi.mp hl₂.2⟩
      rw [one_div, one_div, inv_inj] at heq; exact heq
  rcases lt_trichotomy (v i) (v j) with hv | hveq | hv
  · simpa only [eq_comm] using hof j i hvi hv hrj hri
  · have hrne : r i ≠ r j := fun hr ↦ hne (Prod.ext hveq hr)
    intro lam hlam; exfalso; have heq := hlam.2
    rw [gCurveShift_def, gCurveShift_def, hveq, mul_right_inj' hvj.ne', sub_left_inj,
      Real.exp_eq_exp, div_eq_div_iff hlam.1.ne' hlam.1.ne'] at heq
    exact hrne (by linarith [mul_right_cancel₀ hlam.1.ne' heq])
  · exact hof i j hvj hv hri hrj

/-- Nontrivial pairwise crossing points on `(0, ∞)` among curves in `A`. -/
def pairCrossingPoints (v r : Fin N → ℝ) (c t : ℝ) (A : Finset (Fin N)) : Set ℝ :=
  {lam ∈ Set.Ioi 0 | ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧
    gCurveShift v r c t lam i = gCurveShift v r c t lam j ∧
    ∃ l' ∈ Set.Ioi 0, gCurveShift v r c t l' i ≠ gCurveShift v r c t l' j}

lemma pairCrossingPoints_def (v r : Fin N → ℝ) (c t : ℝ) (A : Finset (Fin N)) :
    pairCrossingPoints v r c t A = {lam ∈ Set.Ioi 0 | ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧
      gCurveShift v r c t lam i = gCurveShift v r c t lam j ∧
      ∃ l' ∈ Set.Ioi 0, gCurveShift v r c t l' i ≠ gCurveShift v r c t l' j} := by rfl

lemma mem_pairCrossingPoints {v r : Fin N → ℝ} {c t : ℝ} {A : Finset (Fin N)} {lam : ℝ} :
    lam ∈ pairCrossingPoints v r c t A ↔ 0 < lam ∧ ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧
      gCurveShift v r c t lam i = gCurveShift v r c t lam j ∧
      ∃ l' ∈ Set.Ioi 0, gCurveShift v r c t l' i ≠ gCurveShift v r c t l' j := by rfl

/-- Zero-crossing points on `(0, ∞)` of individual curves `{g_{i,c}(t, ·)}_{i ∈ A}`. -/
def zeroCrossingPoints (v r : Fin N → ℝ) (c t : ℝ) (A : Finset (Fin N)) : Set ℝ :=
  {lam ∈ Set.Ioi 0 | ∃ i ∈ A, gCurveShift v r c t lam i = 0 ∧
    ∃ l' ∈ Set.Ioi 0, gCurveShift v r c t l' i ≠ 0}

lemma zeroCrossingPoints_def (v r : Fin N → ℝ) (c t : ℝ) (A : Finset (Fin N)) :
    zeroCrossingPoints v r c t A = {lam ∈ Set.Ioi 0 | ∃ i ∈ A, gCurveShift v r c t lam i = 0 ∧
      ∃ l' ∈ Set.Ioi 0, gCurveShift v r c t l' i ≠ 0} := by rfl

lemma mem_zeroCrossingPoints {v r : Fin N → ℝ} {c t : ℝ} {A : Finset (Fin N)} {lam : ℝ} :
    lam ∈ zeroCrossingPoints v r c t A ↔ 0 < lam ∧ ∃ i ∈ A, gCurveShift v r c t lam i = 0 ∧
      ∃ l' ∈ Set.Ioi 0, gCurveShift v r c t l' i ≠ 0 := by rfl

private lemma strictMonoOn_gCurveShift {v r : Fin N → ℝ} {c t : ℝ} {i : Fin N}
    (hvi : 0 < v i) (hri : t < r i) :
    StrictMonoOn (fun lam ↦ gCurveShift v r c t lam i) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only; rw [gCurveShift_def, gCurveShift_def]
  refine mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.mpr ?_) c) hvi
  rw [div_lt_div_iff₀ hx hy]; nlinarith

private lemma pair_nontrivial_subsingleton {v r : Fin N → ℝ} {c t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {i j : Fin N} (hvi : 0 ≤ v i) (hvj : 0 ≤ v j) (hri : t ≤ r i) (hrj : t ≤ r j)
    (hdiff : ∃ l' ∈ Set.Ioi 0, gCurveShift v r c t l' i ≠ gCurveShift v r c t l' j) :
    {lam ∈ Set.Ioi 0 | gCurveShift v r c t lam i = gCurveShift v r c t lam j}.Subsingleton := by
  have isConst_of : ∀ k, v k = 0 ∨ r k = t →
      ∃ C : ℝ, ∀ l ∈ Set.Ioi 0, gCurveShift v r c t l k = C := by
    rintro k (hk | hk)
    · exact ⟨0, fun _ _ ↦ by simp [gCurveShift_def, hk]⟩
    · exact ⟨v k * (1 - c), fun _ _ ↦ by simp [gCurveShift_def, hk]⟩
  have hconst_mono : ∀ p q : Fin N, 0 < v q → t < r q →
      (∃ C : ℝ, ∀ l ∈ Set.Ioi 0, gCurveShift v r c t l p = C) →
      {lam ∈ Set.Ioi 0 | gCurveShift v r c t lam p = gCurveShift v r c t lam q}.Subsingleton := by
    rintro p q hq hrq ⟨C, hC⟩ l₁ hl₁ l₂ hl₂
    exact (strictMonoOn_gCurveShift (v := v) (r := r) (c := c) (t := t) hq hrq).injOn hl₁.1 hl₂.1
      ((hl₁.2.symm.trans (hC l₁ hl₁.1)).trans ((hC l₂ hl₂.1).symm.trans hl₂.2))
  have hconst_disj : ∀ {p q : Fin N},
      (∃ C₁ : ℝ, ∀ l ∈ Set.Ioi 0, gCurveShift v r c t l p = C₁) →
      (∃ C₂ : ℝ, ∀ l ∈ Set.Ioi 0, gCurveShift v r c t l q = C₂) →
      (∃ l' ∈ Set.Ioi 0, gCurveShift v r c t l' p ≠ gCurveShift v r c t l' q) →
      {lam ∈ Set.Ioi 0 | gCurveShift v r c t lam p = gCurveShift v r c t lam q}.Subsingleton := by
    rintro p q ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ⟨l', hl', hne'⟩ l hl; exfalso
    exact hne' (((hC₁ l' hl').trans ((hC₁ l hl.1).symm.trans (hl.2.trans (hC₂ l hl.1)))).trans
      (hC₂ l' hl').symm)
  rcases eq_or_lt_of_le hvi with hvi0 | hvi_pos
  · rcases eq_or_lt_of_le hvj with hvj0 | hvj_pos
    · exact hconst_disj (isConst_of i (Or.inl hvi0.symm)) (isConst_of j (Or.inl hvj0.symm)) hdiff
    · rcases eq_or_lt_of_le hrj with hrj0 | hrj_lt
      · exact hconst_disj (isConst_of i (Or.inl hvi0.symm)) (isConst_of j (Or.inr hrj0.symm))
          hdiff
      · exact hconst_mono i j hvj_pos hrj_lt (isConst_of i (Or.inl hvi0.symm))
  · rcases eq_or_lt_of_le hvj with hvj0 | hvj_pos
    · rcases eq_or_lt_of_le hri with hri0 | hri_lt
      · exact hconst_disj (isConst_of i (Or.inr hri0.symm)) (isConst_of j (Or.inl hvj0.symm))
          hdiff
      · simpa only [eq_comm] using
          hconst_mono j i hvi_pos hri_lt (isConst_of j (Or.inl hvj0.symm))
    · rcases eq_or_lt_of_le hri with hri0 | hri_lt
      · rcases eq_or_lt_of_le hrj with hrj0 | hrj_lt
        · exact hconst_disj (isConst_of i (Or.inr hri0.symm)) (isConst_of j (Or.inr hrj0.symm))
            hdiff
        · exact hconst_mono i j hvj_pos hrj_lt (isConst_of i (Or.inr hri0.symm))
      · rcases eq_or_lt_of_le hrj with hrj0 | hrj_lt
        · simpa only [eq_comm] using
            hconst_mono j i hvi_pos hri_lt (isConst_of j (Or.inr hrj0.symm))
        · have hne : (v i, r i) ≠ (v j, r j) := fun heq ↦ by
            obtain ⟨l', _, hne'⟩ := hdiff
            have hv_eq : v i = v j := congrArg Prod.fst heq
            have hr_eq : r i = r j := congrArg Prod.snd heq
            exact hne' (by rw [gCurveShift_def, gCurveShift_def, hv_eq, hr_eq])
          exact pairwise_intersection_subsingleton hc0 hc1 hvi_pos hvj_pos hri_lt hrj_lt hne

private lemma ncard_biUnion_le_card_of_subsingleton {ι : Type*} (P : Finset ι)
    (S : ι → Set ℝ) (hS : ∀ p ∈ P, (S p).Subsingleton) :
    (⋃ p ∈ P, S p).ncard ≤ P.card := by
  have hle := Finset.set_ncard_biUnion_le P S
  refine le_trans hle ?_
  calc ∑ p ∈ P, (S p).ncard
      ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum fun p hp ↦
        (Set.ncard_le_one (hS p hp).finite).mpr fun a ha b hb ↦ hS p hp ha hb
    _ = P.card := by simp

private lemma pairSet_ncard_le {A : Finset (Fin N)} {P : Set ℝ} (Q : ℝ → Fin N → Fin N → Prop)
    (hQ_symm : ∀ l i j, Q l i j → Q l j i)
    (hsub : ∀ l ∈ P, ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ Q l i j)
    (hS : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → {l : ℝ | Q l i j}.Subsingleton) :
    P.Finite ∧ P.ncard ≤ A.card * (A.card - 1) / 2 := by
  let S : Finset (Fin N) → Set ℝ := fun p ↦ {l | ∃ i ∈ p, ∃ j ∈ p, i ≠ j ∧ Q l i j}
  have hS_sub : ∀ p ∈ A.powersetCard 2, (S p).Subsingleton := fun p hp ↦ by
    rw [Finset.mem_powersetCard] at hp
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp.2
    have hxy_sub := hS x (hp.1 (Finset.mem_insert_self _ _)) y
      (hp.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hxy
    intro l₁ hl₁ l₂ hl₂
    have hmem : ∀ l ∈ S {x, y}, Q l x y := by
      rintro l ⟨i, hi, j, hj, hij, hq⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact hq
      · exact hQ_symm l _ _ hq
      · exact absurd rfl hij
    exact hxy_sub (hmem l₁ hl₁) (hmem l₂ hl₂)
  have hP_sub : P ⊆ ⋃ p ∈ A.powersetCard 2, S p := fun l hl ↦ by
    obtain ⟨i, hi, j, hj, hij, hq⟩ := hsub l hl
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
      ⟨hi, Finset.singleton_subset_iff.mpr hj⟩, Finset.card_pair hij⟩)
      ⟨i, Finset.mem_insert_self _ _, j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        hij, hq⟩
  have hfin : (⋃ p ∈ A.powersetCard 2, S p).Finite :=
    (A.powersetCard 2).finite_toSet.biUnion fun p hp ↦ (hS_sub p hp).finite
  exact ⟨hfin.subset hP_sub, le_trans (Set.ncard_le_ncard hP_sub hfin)
    (le_trans (ncard_biUnion_le_card_of_subsingleton _ S hS_sub)
      (by rw [Finset.card_powersetCard, Nat.choose_two_right]))⟩

lemma pairCrossingPoints_finite {v r : Fin N → ℝ} {c t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {A : Finset (Fin N)} (hv : ∀ i ∈ A, 0 ≤ v i) (hr : ∀ i ∈ A, t ≤ r i) :
    (pairCrossingPoints v r c t A).Finite ∧
      (pairCrossingPoints v r c t A).ncard ≤ A.card * (A.card - 1) / 2 := by
  refine pairSet_ncard_le (A := A) (fun lam i j ↦ 0 < lam ∧
      gCurveShift v r c t lam i = gCurveShift v r c t lam j ∧
      ∃ l' ∈ Set.Ioi 0, gCurveShift v r c t l' i ≠ gCurveShift v r c t l' j)
    (fun _ _ _ ⟨h1, h2, l', hl', h3⟩ ↦ ⟨h1, h2.symm, l', hl', h3.symm⟩)
    (fun l hl ↦ by
      obtain ⟨hlam, i, hi, j, hj, hij, heq, hdiff⟩ := hl
      exact ⟨i, hi, j, hj, hij, hlam, heq, hdiff⟩)
    fun i hi j hj _ ↦ ?_
  by_cases hdiff : ∃ l' ∈ Set.Ioi 0, gCurveShift v r c t l' i ≠ gCurveShift v r c t l' j
  · have hsub :=
      pair_nontrivial_subsingleton hc0 hc1 (hv i hi) (hv j hj) (hr i hi) (hr j hj) hdiff
    exact fun l₁ hl₁ l₂ hl₂ ↦ hsub ⟨hl₁.1, hl₁.2.1⟩ ⟨hl₂.1, hl₂.2.1⟩
  · exact fun l hl ↦ absurd hl.2.2 hdiff

lemma zeroCrossingPoints_eq_empty_of_one {v r : Fin N → ℝ} {t : ℝ} {A : Finset (Fin N)}
    (hv : ∀ i ∈ A, 0 ≤ v i) (hr : ∀ i ∈ A, t ≤ r i) :
    zeroCrossingPoints v r 1 t A = ∅ := by
  ext lam
  simp only [zeroCrossingPoints, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hlam ⟨i, hi, heq, _, _, hne'⟩
  rcases eq_or_lt_of_le (hv i hi) with hvi0 | hvi_pos
  · exact hne' (by simp [gCurveShift_def, ← hvi0])
  · rcases eq_or_lt_of_le (hr i hi) with hri0 | hri_lt
    · exact hne' (by simp [gCurveShift_def, ← hri0])
    · rw [gCurveShift_def] at heq
      have hneg := sub_neg.mpr (Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (sub_neg.mpr hri_lt) hlam))
      exact absurd heq (mul_neg_of_pos_of_neg hvi_pos hneg).ne

lemma zeroCrossingPoints_finite_and_ncard_le {v r : Fin N → ℝ} {c t : ℝ} {A : Finset (Fin N)}
    (hv : ∀ i ∈ A, 0 ≤ v i) (hr : ∀ i ∈ A, t ≤ r i) :
    (zeroCrossingPoints v r c t A).Finite ∧
      (zeroCrossingPoints v r c t A).ncard ≤ A.card := by
  let S : Fin N → Set ℝ := fun i ↦ {lam ∈ Set.Ioi 0 | gCurveShift v r c t lam i = 0 ∧
    ∃ l' ∈ Set.Ioi 0, gCurveShift v r c t l' i ≠ 0}
  have hS : ∀ i ∈ A, (S i).Subsingleton := by
    intro i hi
    rcases eq_or_lt_of_le (hv i hi) with hvi0 | hvi_pos
    · intro l hl; exfalso; obtain ⟨_, _, h⟩ := hl.2.2; exact h (by simp [gCurveShift_def, ← hvi0])
    · rcases eq_or_lt_of_le (hr i hi) with hri0 | hri_lt
      · intro l hl; exfalso; obtain ⟨_, _, h⟩ := hl.2.2
        have h0 := hl.2.1
        simp only [gCurveShift_def, ← hri0, sub_self, zero_div, Real.exp_zero] at h0 h
        exact h h0
      · exact fun l₁ hl₁ l₂ hl₂ ↦
          (strictMonoOn_gCurveShift hvi_pos hri_lt).injOn hl₁.1 hl₂.1
            (hl₁.2.1.trans hl₂.2.1.symm)
  have hsub : zeroCrossingPoints v r c t A ⊆ ⋃ i ∈ A, S i :=
    fun lam ⟨hlam, i, hi, heq, hdiff⟩ ↦ Set.mem_biUnion hi ⟨hlam, heq, hdiff⟩
  have hfin : (⋃ i ∈ A, S i).Finite := A.finite_toSet.biUnion fun i hi ↦ (hS i hi).finite
  exact ⟨hfin.subset hsub, le_trans (Set.ncard_le_ncard hsub hfin)
    (ncard_biUnion_le_card_of_subsingleton A S hS)⟩

lemma curveIntersections_eq_pairCrossingPoints {v r : Fin N → ℝ} {c t : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) {A : Finset (Fin N)} (hv : ∀ i ∈ A, 0 < v i) (hr : ∀ i ∈ A, t < r i)
    (hinj : Set.InjOn (fun i ↦ (v i, r i)) (A : Set (Fin N))) :
    curveIntersections v r c t A = pairCrossingPoints v r c t A := by
  ext lam
  refine ⟨fun ⟨hlam, i, hi, j, hj, hij, heq⟩ ↦ ⟨hlam, i, hi, j, hj, hij, heq, ?_⟩,
    fun ⟨hlam, i, hi, j, hj, hij, heq, _⟩ ↦ ⟨hlam, i, hi, j, hj, hij, heq⟩⟩
  have hsub := pairwise_intersection_subsingleton hc0 hc1 (hv i hi) (hv j hj) (hr i hi) (hr j hj)
    (fun heqp ↦ hij (hinj hi hj heqp))
  refine ⟨lam + 1, Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hlam]), fun heq' ↦ ?_⟩
  have heql := hsub ⟨hlam, heq⟩ ⟨Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hlam]), heq'⟩
  linarith

/-- Repaired Lemma `lem: intersection` (`README.md#formalization-notes` item 1): finiteness and
`≤ |A|(|A| - 1)/2`
intersection bound on `(0, ∞)` when `0 < v_i`, `t < r_i`, `(v_i, r_i)` are distinct on `A`,
and `0 < c ≤ 1`. -/
theorem curveIntersections_finite {v r : Fin N → ℝ} {c t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {A : Finset (Fin N)} (hv : ∀ i ∈ A, 0 < v i) (hr : ∀ i ∈ A, t < r i)
    (hinj : Set.InjOn (fun i ↦ (v i, r i)) (A : Set (Fin N))) :
    (curveIntersections v r c t A).Finite := by
  rw [curveIntersections_eq_pairCrossingPoints hc0 hc1 hv hr hinj]
  exact (pairCrossingPoints_finite hc0 hc1 (fun i hi ↦ (hv i hi).le) (fun i hi ↦ (hr i hi).le)).1

theorem ncard_curveIntersections_le {v r : Fin N → ℝ} {c t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {A : Finset (Fin N)} (hv : ∀ i ∈ A, 0 < v i) (hr : ∀ i ∈ A, t < r i)
    (hinj : Set.InjOn (fun i ↦ (v i, r i)) (A : Set (Fin N))) :
    (curveIntersections v r c t A).ncard ≤ A.card * (A.card - 1) / 2 := by
  rw [curveIntersections_eq_pairCrossingPoints hc0 hc1 hv hr hinj]
  exact (pairCrossingPoints_finite hc0 hc1 (fun i hi ↦ (hv i hi).le) (fun i hi ↦ (hr i hi).le)).2

theorem ncard_curveIntersections_le_univ {v r : Fin N → ℝ} {c t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {A : Finset (Fin N)} (hv : ∀ i ∈ A, 0 < v i) (hr : ∀ i ∈ A, t < r i)
    (hinj : Set.InjOn (fun i ↦ (v i, r i)) (A : Set (Fin N))) :
    (curveIntersections v r c t A).ncard ≤ N * (N - 1) / 2 := by
  refine le_trans (ncard_curveIntersections_le hc0 hc1 hv hr hinj) ?_
  have hcard : A.card ≤ N := by simpa using Finset.card_le_univ A
  exact Nat.div_le_div_right (Nat.mul_le_mul hcard (Nat.sub_le_sub_right hcard 1))

/-- Continuous right-limit extension of `gCurve` at `t = 0` to `λ ≥ 0`. -/
noncomputable def gCurveZeroCont (v r : Fin N → ℝ) (lam : ℝ) (i : Fin N) : ℝ :=
  if lam = 0 then (if 0 < r i then -v i else 0) else gCurve v r 0 lam i

/-- Intersection set on `[0, ∞)` for the continuously extended `t = 0, c = 1` curves. -/
def curveIntersectionsZeroCont (v r : Fin N → ℝ) (A : Finset (Fin N)) : Set ℝ :=
  {lam ∈ Set.Ici 0 | ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧
    gCurveZeroCont v r lam i = gCurveZeroCont v r lam j}

/-- When `v` is injective on `A`, `λ = 0` adds zero extra intersections on `[0, ∞)`. -/
theorem curveIntersectionsZeroCont_eq_of_v_inj {v r : Fin N → ℝ} {A : Finset (Fin N)}
    (hr : ∀ i ∈ A, 0 < r i) (hinj_v : Set.InjOn v (A : Set (Fin N))) :
    curveIntersectionsZeroCont v r A = curveIntersections v r 1 0 A := by
  ext lam
  simp only [curveIntersectionsZeroCont, curveIntersections, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlam, i, hi, j, hj, hij, heq⟩
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · simp only [gCurveZeroCont, ↓reduceIte, hr i hi, hr j hj, neg_inj] at heq
      exact absurd (hinj_v hi hj heq) hij
    · simp only [gCurveZeroCont, hlam_pos.ne', ↓reduceIte, gCurve_eq_gCurveShift] at heq
      exact ⟨hlam_pos, i, hi, j, hj, hij, heq⟩
  · rintro ⟨hlam_pos, i, hi, j, hj, hij, heq⟩
    refine ⟨hlam_pos.le, i, hi, j, hj, hij, ?_⟩
    simp only [gCurveZeroCont, hlam_pos.ne', ↓reduceIte, gCurve_eq_gCurveShift, heq]

/-- On `[0, ∞)`, `curveIntersectionsZeroCont` still has cardinality at most `|A|(|A| - 1)/2`. -/
theorem ncard_curveIntersectionsZeroCont_le {v r : Fin N → ℝ} {A : Finset (Fin N)}
    (hv : ∀ i ∈ A, 0 < v i) (hr : ∀ i ∈ A, 0 < r i)
    (hinj : Set.InjOn (fun i ↦ (v i, r i)) (A : Set (Fin N))) :
    (curveIntersectionsZeroCont v r A).ncard ≤ A.card * (A.card - 1) / 2 := by
  refine (pairSet_ncard_le (P := curveIntersectionsZeroCont v r A) (A := A)
    (fun l i j ↦ 0 ≤ l ∧ gCurveZeroCont v r l i = gCurveZeroCont v r l j)
    (fun _ _ _ ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩) ?_ ?_).2
  · rintro l ⟨hlam, i, hi, j, hj, hij, heq⟩
    exact ⟨i, hi, j, hj, hij, hlam, heq⟩
  · intro x hx y hy hxy l₁ hl₁ l₂ hl₂
    have hne : (v x, r x) ≠ (v y, r y) := fun h ↦ hxy (hinj hx hy h)
    by_cases hveq : v x = v y
    · have hrne : r x ≠ r y := fun h ↦ hne (Prod.ext hveq h)
      have hzero : ∀ l, 0 ≤ l → gCurveZeroCont v r l x = gCurveZeroCont v r l y → l = 0 :=
        fun l hl heq ↦ by
          rcases eq_or_lt_of_le hl with rfl | hl_pos
          · rfl
          · exfalso
            simp only [gCurveZeroCont, hl_pos.ne', ↓reduceIte, gCurve_def] at heq
            rw [hveq, mul_right_inj' (hv y hy).ne', sub_left_inj, Real.exp_eq_exp,
              div_eq_div_iff hl_pos.ne' hl_pos.ne'] at heq
            exact hrne (by linarith [mul_right_cancel₀ hl_pos.ne' heq])
      exact (hzero l₁ hl₁.1 hl₁.2).trans (hzero l₂ hl₂.1 hl₂.2).symm
    · have hl_pos : ∀ l, 0 ≤ l → gCurveZeroCont v r l x = gCurveZeroCont v r l y → 0 < l :=
        fun l hl heq ↦ lt_of_le_of_ne hl fun h0 ↦ by
          rw [← h0] at heq
          simp only [gCurveZeroCont, ↓reduceIte, hr x hx, hr y hy, neg_inj] at heq
          exact hveq heq
      have hsub := pairwise_intersection_subsingleton zero_lt_one le_rfl (hv x hx) (hv y hy)
        (hr x hx) (hr y hy) hne
      have h1 := hl₁.2; have h2 := hl₂.2
      simp only [gCurveZeroCont, (hl_pos l₁ hl₁.1 hl₁.2).ne', (hl_pos l₂ hl₂.1 hl₂.2).ne',
        ↓reduceIte, gCurve_eq_gCurveShift] at h1 h2
      exact hsub ⟨hl_pos l₁ hl₁.1 hl₁.2, h1⟩ ⟨hl_pos l₂ hl₂.1 hl₂.2, h2⟩

/-- Tightness witness for `README.md#formalization-notes` item 1 (`N = 2`):
`(curveIntersections v r 1 0 Finset.univ).ncard = 1`. -/
theorem curveIntersections_ncard_eq_one_two :
    let v : Fin 2 → ℝ := ![2, 1]
    let r : Fin 2 → ℝ := ![1, 3]
    (curveIntersections v r 1 0 Finset.univ).ncard = 1 := by
  intro v r
  have hv : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < v i := fun i _ ↦ by
    fin_cases i <;> norm_num [v]
  have hr : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (0 : ℝ) < r i := fun i _ ↦ by
    fin_cases i <;> norm_num [r]
  have hinj : Set.InjOn (fun i ↦ (v i, r i)) (Finset.univ : Finset (Fin 2)) := fun i _ j _ h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [v, r]
  have hle : (curveIntersections v r 1 0 Finset.univ).ncard ≤ 1 := by
    simpa using ncard_curveIntersections_le zero_lt_one le_rfl hv hr hinj
  let f : ℝ → ℝ := fun lam ↦ gCurveShift v r 1 0 lam 0 - gCurveShift v r 1 0 lam 1
  have hf_cont : ContinuousOn f (Set.Icc 1 10) := fun x hx ↦
    ((continuousAt_gCurveShift v r 1 0 (by linarith [hx.1]) 0).sub
      (continuousAt_gCurveShift v r 1 0 (by linarith [hx.1]) 1)).continuousWithinAt
  have hf1 : f 1 ≤ 0 := by
    simp only [f, gCurveShift_def, zero_sub, div_one, v, r, Fin.isValue]
    norm_num
    have h1 : (3 : ℝ) / 2 ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h1_sq : (9 : ℝ) / 4 ≤ Real.exp 1 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]; nlinarith
    have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 4 / 9 := by
      rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
    linarith [Real.exp_pos (-3 : ℝ)]
  have hf10 : 0 ≤ f 10 := by
    simp only [f, gCurveShift_def, zero_sub, v, r, Fin.isValue]
    norm_num
    let x := Real.exp (-(1 / 10) : ℝ)
    have hx_ge : (9 : ℝ) / 10 ≤ x := by linarith [Real.add_one_le_exp (-(1 / 10) : ℝ)]
    have hx_le : x ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hx3 : Real.exp (-(3 / 10) : ℝ) = x * x * x := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hx3]
    have hpoly : 0 ≤ (1 - x) * (x * x + x - 1) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  obtain ⟨lam, hlam_icc, hlam_eq⟩ := isPreconnected_Icc.intermediate_value
    (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num)) hf_cont ⟨hf1, hf10⟩
  have hge : 1 ≤ (curveIntersections v r 1 0 Finset.univ).ncard :=
    (Set.ncard_pos (curveIntersections_finite zero_lt_one le_rfl hv hr hinj)).mpr
      ⟨lam, Set.mem_Ioi.mpr (by linarith [hlam_icc.1]), 0, Finset.mem_univ _, 1,
        Finset.mem_univ _, by decide, sub_eq_zero.mp hlam_eq⟩
  omega

end CurveIntersections

section QuasiconvexityAndG

variable {N : ℕ}

/-- Numerator `m(t, λ) = -t exp(t/λ) + ∑_{i ∈ S} v_i (r_i - t) exp((t - r_i)/λ)` of `λ² ∂_λ g_S`
(`computation.tex:183`). -/
noncomputable def gDerivNumer (v r : Fin N → ℝ) (t lam : ℝ) (S : Finset (Fin N)) : ℝ :=
  -t * Real.exp (t / lam) + ∑ i ∈ S, v i * (r i - t) * Real.exp ((t - r i) / lam)

lemma gDerivNumer_def (v r : Fin N → ℝ) (t lam : ℝ) (S : Finset (Fin N)) :
    gDerivNumer v r t lam S =
      -t * Real.exp (t / lam) + ∑ i ∈ S, v i * (r i - t) * Real.exp ((t - r i) / lam) := by rfl

private lemma hasDerivAt_exp_div {a lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (fun l : ℝ ↦ Real.exp (a / l)) ((-a / lam ^ 2) * Real.exp (a / lam)) lam := by
  have hinv := ((hasDerivAt_id lam).inv hlam).const_mul a
  have hdiv : HasDerivAt (fun l : ℝ ↦ a / l) (-a / lam ^ 2) lam :=
    (hinv.congr_of_eventuallyEq (Eventually.of_forall fun l ↦
      (div_eq_mul_inv a l).symm)).congr_deriv (by simp only [id_eq]; ring)
  exact hdiv.exp.congr_deriv (by ring)

/-- Derivative formula `∂_λ g_S(t, λ) = m(t, λ) / λ²` for `λ ≠ 0`. -/
theorem hasDerivAt_gAssortmentShift (v r : Fin N → ℝ) (c t : ℝ) (S : Finset (Fin N))
    {lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (fun l ↦ gAssortmentShift v r c t l S)
      (gDerivNumer v r t lam S / lam ^ 2) lam := by
  have h0 : HasDerivAt (fun l : ℝ ↦ Real.exp (t / l) - c)
      ((-t * Real.exp (t / lam)) / lam ^ 2) lam :=
    ((hasDerivAt_exp_div (a := t) hlam).sub_const c).congr_deriv (by ring)
  have hsum : HasDerivAt (fun l : ℝ ↦ ∑ i ∈ S, v i * (Real.exp ((t - r i) / l) - c))
      ((∑ i ∈ S, v i * (r i - t) * Real.exp ((t - r i) / lam)) / lam ^ 2) lam := by
    rw [Finset.sum_div]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (((hasDerivAt_exp_div (a := t - r i) hlam).sub_const c).const_mul
      (v i)).congr_deriv (by ring)
  simp_rw [gAssortmentShift_def, gCurveShift_def, gDerivNumer_def, add_div]
  exact h0.add hsum

/-- `gDerivNumer v r t · S` is monotonically nondecreasing on `(0, ∞)` when `∀ i, 0 ≤ v i`. -/
theorem monotoneOn_gDerivNumer {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (t : ℝ)
    (S : Finset (Fin N)) :
    MonotoneOn (fun lam ↦ gDerivNumer v r t lam S) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · intro lam hlam
    have hne : lam ≠ 0 := (Set.mem_Ioi.mp hlam).ne'
    simp only [gDerivNumer_def]
    exact ((continuousAt_const.mul (continuousAt_const.div continuousAt_id hne).rexp).add
      (continuousAt_sum S fun i _ ↦ continuousAt_const.mul
        (continuousAt_const.div continuousAt_id hne).rexp)).continuousWithinAt
  · intro lam hlam; rw [interior_Ioi] at hlam; have hne : lam ≠ 0 := (Set.mem_Ioi.mp hlam).ne'
    simp only [gDerivNumer_def]
    exact (((hasDerivAt_exp_div (a := t) hne).const_mul (-t)).differentiableAt.add
      (DifferentiableAt.fun_sum fun i _ ↦ ((hasDerivAt_exp_div (a := t - r i) hne).const_mul
        (v i * (r i - t))).differentiableAt)).differentiableWithinAt
  · intro lam hlam; rw [interior_Ioi] at hlam; have hne : lam ≠ 0 := (Set.mem_Ioi.mp hlam).ne'
    have hd : HasDerivAt (fun l ↦ gDerivNumer v r t l S)
        (-t * ((-t / lam ^ 2) * Real.exp (t / lam)) + ∑ i ∈ S,
          v i * (r i - t) * ((-(t - r i) / lam ^ 2) * Real.exp ((t - r i) / lam))) lam := by
      simp_rw [gDerivNumer_def]
      exact ((hasDerivAt_exp_div (a := t) hne).const_mul (-t)).add
        (HasDerivAt.fun_sum fun i _ ↦
          (hasDerivAt_exp_div (a := t - r i) hne).const_mul (v i * (r i - t)))
    rw [hd.deriv]
    refine add_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ ?_)
    · rw [show (-t) * ((-t / lam ^ 2) * Real.exp (t / lam)) =
          (t ^ 2 / lam ^ 2) * Real.exp (t / lam) by ring]
      exact mul_nonneg (div_nonneg (sq_nonneg t) (sq_nonneg lam)) (Real.exp_pos _).le
    · rw [show (v i * (r i - t)) * ((-(t - r i) / lam ^ 2) * Real.exp ((t - r i) / lam)) =
          v i * ((r i - t) ^ 2 / lam ^ 2) * Real.exp ((t - r i) / lam) by ring]
      exact mul_nonneg (mul_nonneg (hv i) (div_nonneg (sq_nonneg _) (sq_nonneg lam)))
        (Real.exp_pos _).le

/-- Quasiconvexity of `∑_{i ∈ S_+} g_{i,c}(t, λ)` on `(0, ∞)` (`lem: intersection`, part 2). -/
theorem quasiconvexOn_gAssortmentShift {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (c t : ℝ)
    (S : Finset (Fin N)) :
    QuasiconvexOn ℝ (Set.Ioi 0) (fun lam ↦ gAssortmentShift v r c t lam S) := by
  let f : ℝ → ℝ := fun lam ↦ gAssortmentShift v r c t lam S
  have hmono : MonotoneOn (fun lam ↦ gDerivNumer v r t lam S) (Set.Ioi 0) :=
    monotoneOn_gDerivNumer hv t S
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  wlog hxy : x ≤ y generalizing x y a b
  · rw [add_comm, max_comm]; exact this y hy x hx b a hb ha (by linarith) (le_of_not_ge hxy)
  let z := a * x + b * y
  have hxz : x ≤ z := by
    have := mul_le_mul_of_nonneg_left hxy hb
    have : x = a * x + b * x := by linear_combination -x * hab
    dsimp [z]; linarith
  have hzy : z ≤ y := by
    have := mul_le_mul_of_nonneg_left hxy ha
    have : y = a * y + b * y := by linear_combination -y * hab
    dsimp [z]; linarith
  by_contra hlt; push Not at hlt
  have hfxz : f x < f z := lt_of_le_of_lt (le_max_left _ _) hlt
  have hfyz : f y < f z := lt_of_le_of_lt (le_max_right _ _) hlt
  have hxz_lt : x < z := lt_of_le_of_ne hxz fun h ↦ by rw [h] at hfxz; exact lt_irrefl _ hfxz
  have hzy_lt : z < y := lt_of_le_of_ne hzy fun h ↦ by rw [h] at hfyz; exact lt_irrefl _ hfyz
  have hcont : ∀ {p q : ℝ}, 0 < p → ContinuousOn f (Set.Icc p q) := fun hp l hl ↦
    (hasDerivAt_gAssortmentShift v r c t S (by linarith [hl.1])).continuousAt.continuousWithinAt
  have hderiv : ∀ {p q : ℝ}, 0 < p → ∀ l ∈ Set.Ioo p q,
      HasDerivAt f (gDerivNumer v r t l S / l ^ 2) l := fun hp l hl ↦
    hasDerivAt_gAssortmentShift v r c t S (by linarith [hl.1])
  obtain ⟨c₁, hc₁, hdc₁⟩ := exists_hasDerivAt_eq_slope f _ hxz_lt (hcont hx) (hderiv hx)
  obtain ⟨c₂, hc₂, hdc₂⟩ := exists_hasDerivAt_eq_slope f _ hzy_lt (hcont (lt_trans hx hxz_lt))
    (hderiv (lt_trans hx hxz_lt))
  have hc₁_pos : 0 < c₁ := lt_trans hx hc₁.1
  have hc₂_pos : 0 < c₂ := lt_trans (lt_trans hx hxz_lt) hc₂.1
  have hm₁_pos : 0 < gDerivNumer v r t c₁ S :=
    (div_pos_iff_of_pos_right (sq_pos_of_pos hc₁_pos)).mp
      (hdc₁ ▸ div_pos (sub_pos.mpr hfxz) (sub_pos.mpr hxz_lt))
  have hm₂_neg : gDerivNumer v r t c₂ S < 0 :=
    ((div_neg_iff.mp (hdc₂ ▸ div_neg_of_neg_of_pos (sub_neg.mpr hfyz)
      (sub_pos.mpr hzy_lt))).resolve_left
        (not_and.mpr fun _ h ↦ (sq_pos_of_pos hc₂_pos).not_gt h)).1
  linarith [hmono hc₁_pos hc₂_pos (le_trans hc₁.2.le hc₂.1.le)]

/-- At `t = 0`, `gAssortmentShift v r c 0 · S` is quasiconvex on all of `[0, ∞)` when
`∀ i, 0 ≤ v i` and `∀ i ∈ S, 0 ≤ r i`. -/
theorem quasiconvexOn_gAssortmentShift_zero {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (c : ℝ) {S : Finset (Fin N)} (hr : ∀ i ∈ S, 0 ≤ r i) :
    QuasiconvexOn ℝ (Set.Ici 0) (fun lam ↦ gAssortmentShift v r c 0 lam S) := by
  let f : ℝ → ℝ := fun lam ↦ gAssortmentShift v r c 0 lam S
  have hmono : MonotoneOn f (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    simp only [f, gAssortmentShift_def, gCurveShift_def, zero_div, zero_sub, add_le_add_iff_left]
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Real.exp_le_exp.mpr ?_) c) (hv i)
    rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left (hr i hi) hx hxy
  have hle_zero : ∀ y ∈ Set.Ioi (0 : ℝ), f y ≤ f 0 := fun y hy ↦ by
    simp only [f, gAssortmentShift_def, gCurveShift_def, zero_div, zero_sub, div_zero,
      Real.exp_zero, add_le_add_iff_left]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr i hi))
        (Set.mem_Ioi.mp hy).le)) c) (hv i)
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  wlog hxy : x ≤ y generalizing x y a b
  · rw [add_comm, max_comm]; exact this y hy x hx b a hb ha (by linarith) (le_of_not_ge hxy)
  let z := a * x + b * y
  have hxz : x ≤ z := by
    have := mul_le_mul_of_nonneg_left hxy hb
    have : x = a * x + b * x := by linear_combination -x * hab
    dsimp [z]; linarith
  have hzy : z ≤ y := by
    have := mul_le_mul_of_nonneg_left hxy ha
    have : y = a * y + b * y := by linear_combination -y * hab
    dsimp [z]; linarith
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · rcases eq_or_lt_of_le hxz with hzx | hz_pos
    · change f z ≤ max (f 0) (f y); rw [← hzx]; exact le_max_left _ _
    · exact le_trans (hle_zero z hz_pos) (le_max_left _ _)
  · exact le_trans (hmono (lt_of_lt_of_le hx_pos hxz) (lt_of_lt_of_le (lt_of_lt_of_le hx_pos hxz)
      hzy) hzy) (le_max_right _ _)

lemma gDerivNumer_neg_of_le_smallLam {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i, 0 ≤ r i) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hle : lam ≤ t / (2 * (vTot v + 1))) (S : Finset (Fin N)) :
    gDerivNumer v r t lam S < 0 := by
  have hvTot_nn : 0 ≤ vTot v := vTot_nonneg hv
  have hsum_le : ∑ i ∈ S, v i * (r i - t) * Real.exp (-r i / lam) ≤ vTot v * lam := by
    calc ∑ i ∈ S, v i * (r i - t) * Real.exp (-r i / lam)
        ≤ ∑ i ∈ S, v i * lam := Finset.sum_le_sum fun i _ ↦ ?_
      _ = (∑ i ∈ S, v i) * lam := by rw [Finset.sum_mul]
      _ ≤ vTot v * lam := by
          rw [vTot_def]
          exact mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ ↦ hv j)
            hlam.le
    rcases le_or_gt (r i) t with hrt | htr
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hv i)
        (by linarith)) (Real.exp_pos _).le) (mul_nonneg (hv i) hlam.le)
    · have hri_pos : 0 < r i := lt_trans ht htr
      have hinv : Real.exp (-r i / lam) ≤ lam / r i := by
        rw [neg_div, Real.exp_neg, show lam / r i = (r i / lam)⁻¹ by rw [inv_div]]
        exact inv_anti₀ (div_pos hri_pos hlam) (by linarith [Real.add_one_le_exp (r i / lam)])
      calc v i * (r i - t) * Real.exp (-r i / lam)
          ≤ v i * r i * (lam / r i) := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (hv i))
              hinv (Real.exp_pos _).le (mul_nonneg (hv i) (hr i))
        _ = v i * lam := by field_simp [hri_pos.ne']
  have heq : gDerivNumer v r t lam S =
      Real.exp (t / lam) * (-t + ∑ i ∈ S, v i * (r i - t) * Real.exp (-r i / lam)) := by
    rw [gDerivNumer_def, mul_add, Finset.mul_sum]; congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (t - r i) / lam = t / lam + -r i / lam by ring, Real.exp_add]; ring
  rw [heq]
  have h1 : vTot v * lam ≤ t / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hle hvTot_nn
    have hle1 : vTot v * (t / (2 * (vTot v + 1))) ≤ t / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    linarith
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)

lemma strictAntiOn_gAssortmentShift_smallLam {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i, 0 ≤ r i) (c : ℝ) {t : ℝ} (ht : 0 < t) (S : Finset (Fin N)) :
    StrictAntiOn (fun lam ↦ gAssortmentShift v r c t lam S)
      (Set.Ioc 0 (t / (2 * (vTot v + 1)))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ ?_
  · exact fun l hl ↦ (continuousAt_gAssortmentShift v r c t hl.1.ne' S).continuousWithinAt
  · intro l hl
    have hl_ioc := interior_subset hl
    rw [(hasDerivAt_gAssortmentShift v r c t S hl_ioc.1.ne').deriv]
    exact div_neg_of_neg_of_pos (gDerivNumer_neg_of_le_smallLam hv hr ht hl_ioc.1 hl_ioc.2 S)
      (sq_pos_of_pos hl_ioc.1)

/-- Uniform upper bound on `|∂_λ g_S(t, λ)|` for `λ ≥ a > 0`. -/
lemma abs_deriv_gAssortmentShift_le {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hr : ∀ i, 0 ≤ r i)
    {rMax : ℝ} (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) {t a lam : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (hlam : a ≤ lam) (S : Finset (Fin N)) :
    |gDerivNumer v r t lam S / lam ^ 2| ≤
      (t + vTot v * (rMax + t)) * Real.exp (t / a) / a ^ 2 := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le ha hlam
  have ha2 : a ^ 2 ≤ lam ^ 2 := by nlinarith
  have hexp_t : Real.exp (t / lam) ≤ Real.exp (t / a) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left ht ha hlam)
  have hvTot_nn : 0 ≤ vTot v := vTot_nonneg hv
  have hnum_abs : |gDerivNumer v r t lam S| ≤ (t + vTot v * (rMax + t)) * Real.exp (t / a) := by
    rw [gDerivNumer_def]; refine le_trans (abs_add_le _ _) ?_
    have h1 : |-t * Real.exp (t / lam)| ≤ t * Real.exp (t / a) := by
      rw [abs_mul, abs_neg, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hexp_t ht
    have h2 : |∑ i ∈ S, v i * (r i - t) * Real.exp ((t - r i) / lam)| ≤
        vTot v * (rMax + t) * Real.exp (t / a) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ i ∈ S, |v i * (r i - t) * Real.exp ((t - r i) / lam)|
          ≤ ∑ i ∈ S, v i * (rMax + t) * Real.exp (t / a) := Finset.sum_le_sum fun i _ ↦ ?_
        _ = (∑ i ∈ S, v i) * (rMax + t) * Real.exp (t / a) := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ ≤ vTot v * (rMax + t) * Real.exp (t / a) := by
            rw [vTot_def]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ ↦ hv j)
              (by linarith)) (Real.exp_pos _).le
      rw [abs_mul, abs_mul, abs_of_nonneg (hv i), abs_of_pos (Real.exp_pos _)]
      have hrt : |r i - t| ≤ rMax + t :=
        abs_le.mpr ⟨by linarith [hr i, hrm i], by linarith [hr i, hrm i]⟩
      have hexp_i : Real.exp ((t - r i) / lam) ≤ Real.exp (t / a) :=
        Real.exp_le_exp.mpr (le_trans (div_le_div_of_nonneg_right (by linarith [hr i])
          hlam_pos.le) (div_le_div_of_nonneg_left ht ha hlam))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrt (hv i)) hexp_i (Real.exp_pos _).le
        (mul_nonneg (hv i) (by linarith [hr i, hrm i]))
    linarith
  rw [abs_div, abs_of_pos (sq_pos_of_pos hlam_pos)]
  exact div_le_div₀ (mul_nonneg (add_nonneg ht (mul_nonneg hvTot_nn (by linarith)))
    (Real.exp_pos _).le) hnum_abs (sq_pos_of_pos ha) ha2

/-- Parameterized infimum `G_P(t)` of `gAssortmentShift v r c t lam S` over `|S| ≤ K`, `P t S`,
and `0 < lam ≤ B S`. -/
noncomputable def gMinOver (P : ℝ → Finset (Fin N) → Prop) (v r : Fin N → ℝ) (c : ℝ)
    (B : Finset (Fin N) → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ S : Finset (Fin N), P t S ∧ S.card ≤ K ∧ ∃ lam ∈ Set.Ioc 0 (B S),
    x = gAssortmentShift v r c t lam S}

lemma gMinOver_def (P : ℝ → Finset (Fin N) → Prop) (v r : Fin N → ℝ) (c : ℝ)
    (B : Finset (Fin N) → ℝ) (K : ℕ) (t : ℝ) :
    gMinOver P v r c B K t = sInf {x : ℝ | ∃ S : Finset (Fin N), P t S ∧ S.card ≤ K ∧
      ∃ lam ∈ Set.Ioc 0 (B S), x = gAssortmentShift v r c t lam S} := by rfl

/-- Auxiliary function `G(t)` over all `|S| ≤ K` (`computation.tex:95`). -/
noncomputable def gMinFun (v r : Fin N → ℝ) (c : ℝ) (B : Finset (Fin N) → ℝ)
    (K : ℕ) (t : ℝ) : ℝ :=
  gMinOver (fun _ _ ↦ True) v r c B K t

lemma gMinFun_def (v r : Fin N → ℝ) (c : ℝ) (B : Finset (Fin N) → ℝ) (K : ℕ) (t : ℝ) :
    gMinFun v r c B K t = gMinOver (fun _ _ ↦ True) v r c B K t := by rfl

/-- Restricted `G` over high-revenue assortments `S ⊆ 𝒩(t) = aboveRevSet r t`
(`computation.tex:127`). -/
noncomputable def gMinAboveRev (v r : Fin N → ℝ) (c : ℝ) (B : Finset (Fin N) → ℝ)
    (K : ℕ) (t : ℝ) : ℝ :=
  gMinOver (fun t S ↦ S ⊆ aboveRevSet r t) v r c B K t

lemma gMinAboveRev_def (v r : Fin N → ℝ) (c : ℝ) (B : Finset (Fin N) → ℝ) (K : ℕ) (t : ℝ) :
    gMinAboveRev v r c B K t =
      gMinOver (fun t S ↦ S ⊆ aboveRevSet r t) v r c B K t := by rfl

/-- Example 2 auxiliary function `G(t)`. -/
noncomputable def gMinVarying (rMax : ℝ) (v r : Fin N → ℝ) (vTotVal ρ₀ : ℝ)
    (K : ℕ) (t : ℝ) : ℝ :=
  gMinFun v r 1 (varyingDualBound rMax v vTotVal ρ₀) K t

lemma gMinVarying_def (rMax : ℝ) (v r : Fin N → ℝ) (vTotVal ρ₀ : ℝ) (K : ℕ) (t : ℝ) :
    gMinVarying rMax v r vTotVal ρ₀ K t =
      gMinFun v r 1 (varyingDualBound rMax v vTotVal ρ₀) K t := by rfl

/-- Example 1 auxiliary function `G_ρ(t)` with shift `c = exp(-ρ)` and dual bound `rMax / ρ`. -/
noncomputable def gMinConst (rMax : ℝ) (v r : Fin N → ℝ) (ρ : ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  gMinFun v r (Real.exp (-ρ)) (fun _ ↦ rMax / ρ) K t

lemma gMinConst_def (rMax : ℝ) (v r : Fin N → ℝ) (ρ : ℝ) (K : ℕ) (t : ℝ) :
    gMinConst rMax v r ρ K t = gMinFun v r (Real.exp (-ρ)) (fun _ ↦ rMax / ρ) K t := by rfl

lemma gMinOver_bddBelow {P : ℝ → Finset (Fin N) → Prop} {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {c : ℝ} (hc : 0 ≤ c) (B : Finset (Fin N) → ℝ) (K : ℕ) (t : ℝ) :
    BddBelow {x : ℝ | ∃ S : Finset (Fin N), P t S ∧ S.card ≤ K ∧ ∃ lam ∈ Set.Ioc 0 (B S),
      x = gAssortmentShift v r c t lam S} := by
  refine ⟨-c * vAll v, ?_⟩
  rintro _ ⟨S, _, _, lam, _, rfl⟩
  rw [gAssortmentShift_eq_exp_mul_sub]
  have h1 : 0 ≤ Real.exp (t / lam) * (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) :=
    mul_nonneg (Real.exp_pos _).le (by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ S) ↦
        mul_nonneg (hv i) (Real.exp_pos (-r i / lam)).le])
  have h2 : c * totalAttr v S ≤ c * vAll v :=
    mul_le_mul_of_nonneg_left (totalAttr_le_vAll hv S) hc
  linarith

lemma gMinOver_nonempty {P : ℝ → Finset (Fin N) → Prop} (v r : Fin N → ℝ) (c : ℝ)
    {B : Finset (Fin N) → ℝ} (hB : 0 < B ∅) (K : ℕ) (t : ℝ) (hP0 : P t ∅) :
    {x : ℝ | ∃ S : Finset (Fin N), P t S ∧ S.card ≤ K ∧ ∃ lam ∈ Set.Ioc 0 (B S),
      x = gAssortmentShift v r c t lam S}.Nonempty :=
  ⟨gAssortmentShift v r c t (B ∅) ∅, ∅, hP0, Nat.zero_le K, B ∅, ⟨hB, le_rfl⟩, rfl⟩

lemma gMinOver_le_of_mem {P : ℝ → Finset (Fin N) → Prop} {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {c : ℝ} (hc : 0 ≤ c) {B : Finset (Fin N) → ℝ} {K : ℕ} {t : ℝ} {S : Finset (Fin N)}
    (hP : P t S) (hS : S.card ≤ K) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 (B S)) :
    gMinOver P v r c B K t ≤ gAssortmentShift v r c t lam S :=
  csInf_le (gMinOver_bddBelow (P := P) hv hc B K t) ⟨S, hP, hS, lam, hlam, rfl⟩

lemma gMinOver_mono {P : ℝ → Finset (Fin N) → Prop} {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {c : ℝ} (hc : 0 ≤ c) {B : Finset (Fin N) → ℝ} (hB : 0 < B ∅) (K : ℕ) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (hP0 : P t₂ ∅) (hP_anti : ∀ S, P t₂ S → P t₁ S) :
    gMinOver P v r c B K t₁ ≤ gMinOver P v r c B K t₂ := by
  refine le_csInf (gMinOver_nonempty (P := P) v r c hB K t₂ hP0) ?_
  rintro _ ⟨S, hPS, hS, lam, hlam, rfl⟩
  exact le_trans (gMinOver_le_of_mem (P := P) hv hc (hP_anti S hPS) hS hlam)
    (gAssortmentShift_mono_t hv hlam.1 ht S)

lemma gMinOver_sub_ge_div {P : ℝ → Finset (Fin N) → Prop} {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {c : ℝ} (hc : 0 ≤ c) {B : Finset (Fin N) → ℝ} (hB : 0 < B ∅) {K : ℕ} {BMax : ℝ}
    (hBMax : ∀ S : Finset (Fin N), S.card ≤ K → B S ≤ BMax) (_hBMax_pos : 0 < BMax)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (hP0 : P t₂ ∅) (hP_anti : ∀ S, P t₂ S → P t₁ S) :
    (t₂ - t₁) / BMax ≤ gMinOver P v r c B K t₂ - gMinOver P v r c B K t₁ := by
  have hle : gMinOver P v r c B K t₁ + (t₂ - t₁) / BMax ≤ gMinOver P v r c B K t₂ := by
    refine le_csInf (gMinOver_nonempty (P := P) v r c hB K t₂ hP0) ?_
    rintro _ ⟨S, hPS, hS, lam, hlam, rfl⟩
    have hexp_diff : (t₂ - t₁) / BMax ≤ Real.exp (t₂ / lam) - Real.exp (t₁ / lam) := by
      have hm := Real.add_one_le_exp ((t₂ - t₁) / lam)
      have hexp_t₁ : 1 ≤ Real.exp (t₁ / lam) := Real.one_le_exp (div_nonneg ht₁ hlam.1.le)
      have hmul := mul_le_mul_of_nonneg_left hm (Real.exp_pos (t₁ / lam)).le
      have headd : Real.exp (t₁ / lam) * Real.exp ((t₂ - t₁) / lam) = Real.exp (t₂ / lam) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : (t₂ - t₁) / lam ≤ Real.exp (t₂ / lam) - Real.exp (t₁ / lam) := by
        nlinarith [div_nonneg (sub_nonneg.mpr ht) hlam.1.le]
      exact le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr ht) hlam.1
        (le_trans hlam.2 (hBMax S hS))) h1
    have hsum_diff : ∑ i ∈ S, gCurveShift v r c t₁ lam i ≤
        ∑ i ∈ S, gCurveShift v r c t₂ lam i :=
      Finset.sum_le_sum fun i _ ↦ gCurveShift_mono_t (hv i) hlam.1 ht
    have hg_diff : gAssortmentShift v r c t₁ lam S + (t₂ - t₁) / BMax ≤
        gAssortmentShift v r c t₂ lam S := by
      rw [gAssortmentShift_def, gAssortmentShift_def]; linarith
    exact le_trans (add_le_add (gMinOver_le_of_mem (P := P) (r := r) hv hc
      (hP_anti S hPS) hS hlam) le_rfl) hg_diff
  linarith

lemma gMinFun_le_gMinAboveRev {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {c : ℝ} (hc : 0 ≤ c)
    {B : Finset (Fin N) → ℝ} (hB : 0 < B ∅) (K : ℕ) (t : ℝ) :
    gMinFun v r c B K t ≤ gMinAboveRev v r c B K t :=
  csInf_le_csInf (gMinOver_bddBelow (P := fun _ _ ↦ True) hv hc B K t)
    (gMinOver_nonempty (P := fun t S ↦ S ⊆ aboveRevSet r t) v r c hB K t (Finset.empty_subset _))
    fun _ ⟨S, _, hS, lam, hlam, hx⟩ ↦ ⟨S, trivial, hS, lam, hlam, hx⟩

private lemma exists_min_gAssortmentShift_on_Ioc {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i, 0 ≤ r i) (c : ℝ) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (S : Finset (Fin N)) :
    ∃ lam_star ∈ Set.Ioc 0 b, ∀ lam ∈ Set.Ioc 0 b,
      gAssortmentShift v r c t lam_star S ≤ gAssortmentShift v r c t lam S := by
  let a₀ : ℝ := min b (t / (2 * (vTot v + 1)))
  have ha₀_pos : 0 < a₀ := lt_min hb (div_pos ht (by linarith [vTot_nonneg hv]))
  have ha₀_le_b : a₀ ≤ b := min_le_left _ _
  have hcont : ContinuousOn (fun lam ↦ gAssortmentShift v r c t lam S) (Set.Icc a₀ b) :=
    fun l hl ↦ (continuousAt_gAssortmentShift v r c t (by linarith [hl.1]) S).continuousWithinAt
  obtain ⟨lam_star, hlam_icc, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a₀, le_rfl, ha₀_le_b⟩ hcont
  refine ⟨lam_star, ⟨lt_of_lt_of_le ha₀_pos hlam_icc.1, hlam_icc.2⟩, fun lam hlam ↦ ?_⟩
  rcases le_or_gt a₀ lam with hla | hla
  · exact hmin ⟨hla, hlam.2⟩
  · have hanti := strictAntiOn_gAssortmentShift_smallLam hv hr c ht S
    exact le_trans (hmin ⟨le_rfl, ha₀_le_b⟩)
      (hanti ⟨hlam.1, le_trans hla.le (min_le_right _ _)⟩ ⟨ha₀_pos, min_le_right _ _⟩ hla).le

/-- Attainment of `gMinOver` (hence both `gMinFun` and `gMinAboveRev`) for `t > 0`. -/
theorem exists_gAssortmentShift_eq_gMinOver {P : ℝ → Finset (Fin N) → Prop}
    {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hr : ∀ i, 0 ≤ r i) (c : ℝ)
    {B : Finset (Fin N) → ℝ} (hB_pos : ∀ S, 0 < B S) (K : ℕ) {t : ℝ} (ht : 0 < t)
    (hP0 : P t ∅) :
    ∃ S : Finset (Fin N), P t S ∧ S.card ≤ K ∧ ∃ lam ∈ Set.Ioc 0 (B S),
      gAssortmentShift v r c t lam S = gMinOver P v r c B K t := by
  classical
  let F := (feasibleAssortments N K).filter fun S ↦ P t S
  have hF_ne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨empty_mem_feasibleAssortments N K, hP0⟩⟩
  let minPerS : Finset (Fin N) → ℝ := fun S ↦ gAssortmentShift v r c t
    (Classical.choose (exists_min_gAssortmentShift_on_Ioc hv hr c ht (hB_pos S) S)) S
  obtain ⟨S_star, hS_mem, hS_min⟩ := Finset.exists_min_image F minPerS hF_ne
  have hS_f := Finset.mem_filter.mp hS_mem
  let h_ex := exists_min_gAssortmentShift_on_Ioc hv hr c ht (hB_pos S_star) S_star
  refine ⟨S_star, hS_f.2, mem_feasibleAssortments.mp hS_f.1, Classical.choose h_ex,
    (Classical.choose_spec h_ex).1, ?_⟩
  have hbound : ∀ x ∈ {x : ℝ | ∃ S : Finset (Fin N), P t S ∧ S.card ≤ K ∧
      ∃ lam ∈ Set.Ioc 0 (B S), x = gAssortmentShift v r c t lam S},
      gAssortmentShift v r c t (Classical.choose h_ex) S_star ≤ x := by
    rintro _ ⟨S, hPS, hS, lam, hlam, rfl⟩
    exact le_trans (hS_min S (Finset.mem_filter.mpr ⟨mem_feasibleAssortments.mpr hS, hPS⟩))
      ((Classical.choose_spec (exists_min_gAssortmentShift_on_Ioc hv hr c ht (hB_pos S) S)).2
        lam hlam)
  exact le_antisymm (le_csInf (gMinOver_nonempty (P := P) v r c (hB_pos ∅) K t hP0) hbound)
    (csInf_le ⟨_, hbound⟩ ⟨S_star, hS_f.2, mem_feasibleAssortments.mp hS_f.1,
      Classical.choose h_ex, (Classical.choose_spec h_ex).1, rfl⟩)

/-- Level-set equivalence for Example 2 (`eq: computation new 2`, `0 < t`):
`gMinVarying ≤ -aDagger ↔ t ≤ optAssortmentValue (pr2bvObj ...) K`. -/
theorem gMinVarying_le_iff_le_opt {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) {rMax : ℝ}
    (hrMax : 0 < rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) {vTotVal ρ₀ : ℝ}
    (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀) (ha : aDagger vTotVal ρ₀ < 1) (K : ℕ) {t : ℝ}
    (ht : 0 < t) :
    gMinVarying rMax v r vTotVal ρ₀ K t ≤ -aDagger vTotVal ρ₀ ↔
      t ≤ optAssortmentValue (pr2bvObj r v vTotVal ρ₀) K := by
  have hB_pos : ∀ S, 0 < varyingDualBound rMax v vTotVal ρ₀ S := fun S ↦
    varyingDualBound_pos hrMax hv hvTot hρ₀ ha S
  rw [gMinVarying_def, gMinFun_def]
  constructor
  · intro hle
    obtain ⟨S, _, hS, lam, hlam, heq⟩ :=
      exists_gAssortmentShift_eq_gMinOver (P := fun _ _ ↦ True) hv hr 1 hB_pos K ht trivial
    have hdual := (le_varyingDualObj_iff_gAssortment_le hv ha S hlam.1).mpr
      (by rwa [gAssortment_eq_gAssortmentShift, heq])
    have hpr2bv : varyingDualObj r v vTotVal ρ₀ S lam ≤ pr2bvObj r v vTotVal ρ₀ S := by
      rw [pr2bvObj_def]
      exact le_csSup (bddAbove_varyingDualObj hrMax.le hrm hv hvTot hρ₀.le ha S)
        ⟨lam, Set.mem_Ici.mpr hlam.1.le, rfl⟩
    exact le_trans hdual (le_trans hpr2bv (le_optAssortmentValue _ hS))
  · intro hopt
    obtain ⟨S_star, hS_opt⟩ := exists_isOptAssortment (pr2bvObj r v vTotVal ρ₀) K
    have hS_val : t ≤ pr2bvObj r v vTotVal ρ₀ S_star := by rwa [hS_opt.obj_eq_optAssortmentValue]
    obtain ⟨lam, hlam_icc, hlam_eq⟩ :=
      exists_mem_Icc_varyingDualObj_eq_pr2bvObj hr hrMax.le hrm hv hvTot hρ₀ ha S_star
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_icc.1 fun h0 ↦ by
      rw [← h0, varyingDualObj_zero] at hlam_eq; linarith
    exact le_trans (gMinOver_le_of_mem (P := fun _ _ ↦ True) hv zero_le_one trivial
      (isOptAssortment_iff.mp hS_opt).1 ⟨hlam_pos, hlam_icc.2⟩)
      ((le_varyingDualObj_iff_gAssortment_le hv ha S_star hlam_pos).mp (hlam_eq ▸ hS_val))

theorem gMinAboveRev_varying_le_iff_le_opt {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) {rMax : ℝ}
    (hrMax : 0 < rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) {vTotVal ρ₀ : ℝ}
    (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀) (ha : aDagger vTotVal ρ₀ < 1) (K : ℕ) {t : ℝ}
    (ht : 0 < t) :
    gMinAboveRev v r 1 (varyingDualBound rMax v vTotVal ρ₀) K t ≤ -aDagger vTotVal ρ₀ ↔
      t ≤ optAssortmentValue (pr2bvObj r v vTotVal ρ₀) K := by
  have hB_pos : ∀ S, 0 < varyingDualBound rMax v vTotVal ρ₀ S := fun S ↦
    varyingDualBound_pos hrMax hv hvTot hρ₀ ha S
  constructor
  · intro hle
    exact (gMinVarying_le_iff_le_opt hr hrMax hrm hv hvTot hρ₀ ha K ht).mp
      (le_trans (gMinFun_le_gMinAboveRev hv zero_le_one (hB_pos ∅) K t) hle)
  · intro hopt
    rw [← gMinVarying_le_iff_le_opt hr hrMax hrm hv hvTot hρ₀ ha K ht] at hopt
    obtain ⟨S, _, hS_card, lam, hlam, heq⟩ :=
      exists_gAssortmentShift_eq_gMinOver (P := fun _ _ ↦ True) hv hr 1 hB_pos K ht trivial
    have hg' : gAssortment v r t lam (S ∩ aboveRevSet r t) ≤ -aDagger vTotVal ρ₀ :=
      le_trans (gAssortmentShift_inter_aboveRevSet_le hv le_rfl hlam.1 S) (by
        rw [gMinVarying_def, gMinFun_def] at hopt; rw [heq]; exact hopt)
    have hdual' : 0 < varyingDualObj r v vTotVal ρ₀ (S ∩ aboveRevSet r t) lam :=
      lt_of_lt_of_le ht ((le_varyingDualObj_iff_gAssortment_le hv ha _ hlam.1).mpr hg')
    have hlam_le' : lam ≤ varyingDualBound rMax v vTotVal ρ₀ (S ∩ aboveRevSet r t) := by
      by_contra hgt
      exact absurd hdual' (not_lt.mpr (varyingDualObj_neg_of_gt_varyingDualBound hrMax.le hrm hv
        hvTot hρ₀ ha (lt_of_not_ge hgt)).le)
    exact le_trans (gMinOver_le_of_mem hv zero_le_one (P := fun t S ↦ S ⊆ aboveRevSet r t)
      Finset.inter_subset_right (le_trans (Finset.card_le_card Finset.inter_subset_left) hS_card)
      ⟨hlam.1, hlam_le'⟩) hg'

/-- Level-set equivalence for Example 1 (`0 < t`, `0 < ρ`):
`gMinConst ≤ 0 ↔ t ≤ optAssortmentValue (constRobustRevenue r v hv ρ) K`. -/
theorem gMinConst_le_iff_le_opt {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) {rMax : ℝ}
    (hrMax : 0 < rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) {ρ : ℝ} (hρ : 0 < ρ)
    (K : ℕ) {t : ℝ} (ht : 0 < t) :
    gMinConst rMax v r ρ K t ≤ 0 ↔
      t ≤ optAssortmentValue (constRobustRevenue r v hv ρ) K := by
  have hB_pos : ∀ _S : Finset (Fin N), 0 < rMax / ρ := fun _ ↦ div_pos hrMax hρ
  rw [gMinConst_def, gMinFun_def]
  constructor
  · intro hle
    obtain ⟨S, _, hS, lam, hlam, heq⟩ :=
      exists_gAssortmentShift_eq_gMinOver (P := fun _ _ ↦ True) hv hr (Real.exp (-ρ))
        hB_pos K ht trivial
    exact le_trans ((le_constDualObj_iff_gAssortmentShift_le hv ρ S hlam.1).mpr (heq ▸ hle))
      (le_trans (constDualObj_le_constRobustRevenue hr hv hρ.le hlam.1.le S)
        (le_optAssortmentValue _ hS))
  · intro hopt
    obtain ⟨S_star, hS_opt⟩ := exists_isOptAssortment (constRobustRevenue r v hv ρ) K
    have hS_val : t ≤ constRobustRevenue r v hv ρ S_star := by
      rwa [hS_opt.obj_eq_optAssortmentValue]
    obtain ⟨lam, hlam_icc, hlam_eq⟩ :=
      exists_mem_Icc_constDualObj_eq hr hrMax.le hrm hv hρ S_star
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_icc.1 fun h0 ↦ by
      rw [← h0, constDualObj_zero] at hlam_eq; linarith
    exact le_trans (gMinOver_le_of_mem (P := fun _ _ ↦ True) hv (Real.exp_pos _).le trivial
      (isOptAssortment_iff.mp hS_opt).1 ⟨hlam_pos, hlam_icc.2⟩)
      ((le_constDualObj_iff_gAssortmentShift_le hv ρ S_star hlam_pos).mp (hlam_eq ▸ hS_val))

theorem gMinAboveRev_const_le_iff_le_opt {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) {rMax : ℝ}
    (hrMax : 0 < rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) {ρ : ℝ} (hρ : 0 < ρ)
    (K : ℕ) {t : ℝ} (ht : 0 < t) :
    gMinAboveRev v r (Real.exp (-ρ)) (fun _ ↦ rMax / ρ) K t ≤ 0 ↔
      t ≤ optAssortmentValue (constRobustRevenue r v hv ρ) K := by
  have hB_pos : ∀ _S : Finset (Fin N), 0 < rMax / ρ := fun _ ↦ div_pos hrMax hρ
  constructor
  · intro hle
    exact (gMinConst_le_iff_le_opt hr hrMax hrm hv hρ K ht).mp
      (le_trans (gMinFun_le_gMinAboveRev hv (Real.exp_pos _).le (hB_pos ∅) K t) hle)
  · intro hopt
    rw [← gMinConst_le_iff_le_opt hr hrMax hrm hv hρ K ht] at hopt
    rw [gMinConst_def, gMinFun_def] at hopt
    obtain ⟨S, _, hS_card, lam, hlam, heq⟩ :=
      exists_gAssortmentShift_eq_gMinOver (P := fun _ _ ↦ True) hv hr (Real.exp (-ρ))
        hB_pos K ht trivial
    have hg' := le_trans (gAssortmentShift_inter_aboveRevSet_le hv
      (Real.exp_le_one_iff.mpr (by linarith)) hlam.1 S) (heq ▸ hopt)
    exact le_trans (gMinOver_le_of_mem hv (Real.exp_pos _).le (P := fun t S ↦ S ⊆ aboveRevSet r t)
      Finset.inter_subset_right (le_trans (Finset.card_le_card Finset.inter_subset_left) hS_card)
      hlam) hg'

end QuasiconvexityAndG

end Papers.arxiv_2602_10696
