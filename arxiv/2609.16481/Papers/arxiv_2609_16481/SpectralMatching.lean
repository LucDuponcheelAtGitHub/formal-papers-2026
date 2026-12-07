module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16481.LpCalculus
public import Papers.arxiv_2609_16481.RadialOscillation
public import Papers.arxiv_2609_16481.SubintervalGluing
public import Papers.arxiv_2609_16481.SubintervalGroundState
public import Papers.arxiv_2609_16481.SubintervalSpaces
public import Papers.arxiv_2609_16481.SubintervalWeakCont

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Sided Extremals, Multi-Node Reduction, and Spectral Matching (`arXiv:2609.16481`)

Piecewise potential gluing in $L^p_w(0, R)$, existence of one-sided extremals, multi-node and
single-node spectral matching reductions, and matching / strict
second-order uniqueness and multiplicity criteria under standard Lean axioms for Zhibo Cheng,
Yuchao He, Sunan Wang,
and Yonghui Xia, *Finite inverse nodal problems for singular weighted Sturm--Liouville equations:
variational selection and spectral matching* (`arXiv:2609.16481v2`, Section 7, lines 2422--2859).
Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Extended Nodal Partitions and Piecewise Potential Gluing -/

/-- Extended nodal partition `0 = τ_0 < τ_1 < ⋯ < τ_m = R` from `τ : Fin (m - 1) → ℝ`. -/
def nodalPartitionExt (R : ℝ) {m : ℕ} (τ : Fin (m - 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  if _ : i.1 = 0 then 0 else if _ : i.1 = m then R else τ ⟨i.1 - 1, by omega⟩

theorem nodalPartitionExt_def (R : ℝ) {m : ℕ} (τ : Fin (m - 1) → ℝ) (i : Fin (m + 1)) :
    nodalPartitionExt R τ i =
      if _ : i.1 = 0 then 0 else if _ : i.1 = m then R else τ ⟨i.1 - 1, by omega⟩ := by
  rw [nodalPartitionExt]

@[simp] theorem nodalPartitionExt_zero (R : ℝ) {m : ℕ} (τ : Fin (m - 1) → ℝ) :
    nodalPartitionExt R τ 0 = 0 := by rw [nodalPartitionExt_def]; exact dite_eq_left rfl

@[simp] theorem nodalPartitionExt_last (R : ℝ) {m : ℕ} (hm : 1 ≤ m) (τ : Fin (m - 1) → ℝ) :
    nodalPartitionExt R τ (Fin.last m) = R := by
  rw [nodalPartitionExt_def, dite_eq_right (by simp; omega), dite_eq_left (Fin.val_last m)]

@[simp] theorem nodalPartitionExt_succ (R : ℝ) {m : ℕ} (τ : Fin (m - 1) → ℝ) (k : Fin (m - 1)) :
    nodalPartitionExt R τ ⟨k.1 + 1, by omega⟩ = τ k := by
  have hk := k.isLt; rw [nodalPartitionExt_def]; dsimp only
  rw [dite_eq_right (Nat.succ_ne_zero _), dite_eq_right (by omega)]; rfl

theorem strictMono_nodalPartitionExt {R : ℝ} {m : ℕ} (hR : 0 < R)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1)) :
    StrictMono (nodalPartitionExt R τ) := by
  obtain ⟨hτ_mono, hτ_mem⟩ := mem_admissibleNodalSet_iff.mp hτ
  intro i j hij; have hi := i.isLt; have hj := j.isLt; have hij' : i.1 < j.1 := hij
  simp only [nodalPartitionExt_def]
  by_cases hi0 : i.1 = 0
  · rw [dite_eq_left hi0, dite_eq_right (by omega : j.1 ≠ 0)]
    by_cases hjm : j.1 = m
    · rw [dite_eq_left hjm]; exact hR
    · rw [dite_eq_right hjm]; exact (hτ_mem _).1
  · rw [dite_eq_right hi0, dite_eq_right (by omega : j.1 ≠ 0), dite_eq_right (by omega : i.1 ≠ m)]
    by_cases hjm : j.1 = m
    · rw [dite_eq_left hjm]; exact (hτ_mem _).2
    · rw [dite_eq_right hjm]; exact hτ_mono (Fin.mk_lt_mk.mpr (by omega))

theorem nodalPartitionExt_one_pos {R : ℝ} {m : ℕ} (hm : 1 ≤ m) (hR : 0 < R)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1)) :
    0 < nodalPartitionExt R τ ⟨1, by omega⟩ :=
  (nodalPartitionExt_zero R τ).symm.trans_lt
    (strictMono_nodalPartitionExt hR hτ (Fin.lt_def.mpr Nat.zero_lt_one))

theorem nodalPartitionExt_pos {R : ℝ} {m : ℕ} (_hm : 1 ≤ m) (hR : 0 < R)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1)) (k : Fin (m - 1)) :
    0 < nodalPartitionExt R τ ⟨k.1 + 1, by omega⟩ :=
  (nodalPartitionExt_zero R τ).symm.trans_lt
    (strictMono_nodalPartitionExt hR hτ (Fin.lt_def.mpr (Nat.zero_lt_succ k.1)))

theorem nodalPartitionExt_lt {R : ℝ} {m : ℕ} (_hm : 1 ≤ m) (hR : 0 < R)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1)) (k : Fin (m - 1)) :
    nodalPartitionExt R τ ⟨k.1 + 1, by omega⟩ < nodalPartitionExt R τ ⟨k.1 + 2, by omega⟩ :=
  strictMono_nodalPartitionExt hR hτ (Fin.lt_def.mpr (Nat.lt_succ_self (k.1 + 1)))

theorem nodalPartitionExt_le_R {R : ℝ} {m : ℕ} (hm : 1 ≤ m) (hR : 0 < R)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1)) (j : Fin (m + 1)) :
    nodalPartitionExt R τ j ≤ R :=
  ((strictMono_nodalPartitionExt hR hτ).monotone (Fin.le_last j)).trans_eq
    (nodalPartitionExt_last R hm τ)

/-- Continuous linear extension-by-zero `L^p_w(a, b) →L[ℝ] L^p_w(0, R)` (`0 ≤ a`, `b ≤ R`). -/
def annulusExtendByZeroLp {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 ≤ a) (hbR : b ≤ R) :
    Lp ℝ p (radialMeasureOn n a b) →L[ℝ] Lp ℝ p (radialMeasure n R) :=
  (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by rw [one_smul, Measure.restrict_univ])).comp
    ((TauCeti.extendByZeroLpₗᵢ ℝ (radialMeasure n R) measurableSet_Ioo.nullMeasurableSet
      (Set.subset_univ _)).toContinuousLinearMap.comp
      (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
        (by rw [one_smul, ← radialMeasureOn_eq_restrict_radialMeasure ha hbR])))

theorem annulusExtendByZeroLp_def {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 ≤ a) (hbR : b ≤ R) (g : Lp ℝ p (radialMeasureOn n a b)) :
    annulusExtendByZeroLp ha hbR g = Lp.LpToLpOfMeasureLeSMul (c := 1) (μ := radialMeasure n R)
        (ν := (radialMeasure n R).restrict Set.univ) ENNReal.one_ne_top
        (by rw [one_smul, Measure.restrict_univ])
      (TauCeti.extendByZeroLpₗᵢ ℝ (radialMeasure n R) measurableSet_Ioo.nullMeasurableSet
        (Set.subset_univ _)
        (Lp.LpToLpOfMeasureLeSMul (c := 1) (μ := (radialMeasure n R).restrict (Ioo a b))
          (ν := radialMeasureOn n a b) ENNReal.one_ne_top
          (by rw [one_smul, ← radialMeasureOn_eq_restrict_radialMeasure ha hbR]) g)) := by
  rw [annulusExtendByZeroLp]; rfl

theorem annulusExtendByZeroLp_ae {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 ≤ a) (hbR : b ≤ R) (g : Lp ℝ p (radialMeasureOn n a b)) :
    (annulusExtendByZeroLp ha hbR g : ℝ → ℝ) =ᵐ[radialMeasure n R]
      (Ioo a b).indicator (g : ℝ → ℝ) := by
  have hle1 : (radialMeasure n R).restrict (Ioo a b) ≤ (1 : ℝ≥0∞) • radialMeasureOn n a b := by
    rw [one_smul, ← radialMeasureOn_eq_restrict_radialMeasure ha hbR]
  have hle2 : radialMeasure n R ≤ (1 : ℝ≥0∞) • (radialMeasure n R).restrict Set.univ := by
    rw [one_smul, Measure.restrict_univ]
  set g₁ := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle1 g
  set g₂ := TauCeti.extendByZeroLpₗᵢ ℝ (radialMeasure n R)
    measurableSet_Ioo.nullMeasurableSet (Set.subset_univ _) g₁
  have hcoe2 : (g₂ : ℝ → ℝ) =ᵐ[radialMeasure n R] (Ioo a b).indicator (g₁ : ℝ → ℝ) := by
    simpa only [Measure.restrict_univ] using TauCeti.coeFn_extendByZeroLpₗᵢ ℝ
      (μ := radialMeasure n R) measurableSet_Ioo.nullMeasurableSet (Set.subset_univ _) g₁
  rw [annulusExtendByZeroLp_def]
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle2 g₂, hcoe2,
    (ae_restrict_iff' measurableSet_Ioo).mp
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle1 g)] with r h3 h2 h1
  change (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle2 g₂ : ℝ → ℝ) r = _
  rw [h3, h2]
  by_cases hr : r ∈ Ioo a b
  · simp only [indicator_of_mem hr]; exact h1 hr
  · simp only [indicator_of_notMem hr]

/-- Continuous linear extension-by-zero `L^p_w(0, b) →L[ℝ] L^p_w(0, R)` (`b ≤ R`). -/
def ballExtendByZeroLp {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hbR : b ≤ R) :
    Lp ℝ p (radialMeasure n b) →L[ℝ] Lp ℝ p (radialMeasure n R) :=
  annulusExtendByZeroLp (a := 0) le_rfl hbR

theorem ballExtendByZeroLp_def {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hbR : b ≤ R) :
    ballExtendByZeroLp (n := n) (p := p) hbR = annulusExtendByZeroLp (a := 0) le_rfl hbR := by
  rw [ballExtendByZeroLp]

theorem ballExtendByZeroLp_ae {n : ℕ} {b R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hbR : b ≤ R)
    (g : Lp ℝ p (radialMeasure n b)) :
    (ballExtendByZeroLp hbR g : ℝ → ℝ) =ᵐ[radialMeasure n R]
      (Ioo 0 b).indicator (g : ℝ → ℝ) := by
  rw [ballExtendByZeroLp_def]; exact annulusExtendByZeroLp_ae le_rfl hbR g

@[simp] theorem radialRestrictLp_annulusExtendByZeroLp_self {n : ℕ} {a b R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ha : 0 ≤ a) (hbR : b ≤ R) (g : Lp ℝ p (radialMeasureOn n a b)) :
    radialRestrictLp ha hbR (annulusExtendByZeroLp ha hbR g) = g := by
  refine Lp.ext ?_
  filter_upwards [radialRestrictLp_ae ha hbR (annulusExtendByZeroLp ha hbR g),
    ae_mono (radialMeasureOn_le_radialMeasure ha hbR) (annulusExtendByZeroLp_ae ha hbR g),
    (ae_radialMeasureOn_iff ha).mpr (ae_of_all _ fun _ hr ↦ hr)] with _ h1 h2 hr
  rw [h1, h2, indicator_of_mem hr]

theorem radialRestrictLp_annulusExtendByZeroLp_disjoint {n : ℕ} {a b c d R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ha : 0 ≤ a) (hbR : b ≤ R) (hc : 0 ≤ c) (hdR : d ≤ R)
    (hdisj : Disjoint (Ioo a b) (Ioo c d)) (g : Lp ℝ p (radialMeasureOn n a b)) :
    radialRestrictLp hc hdR (annulusExtendByZeroLp ha hbR g) = 0 := by
  refine Lp.ext ?_
  filter_upwards [radialRestrictLp_ae hc hdR (annulusExtendByZeroLp ha hbR g),
    ae_mono (radialMeasureOn_le_radialMeasure hc hdR) (annulusExtendByZeroLp_ae ha hbR g),
    (ae_radialMeasureOn_iff hc).mpr (ae_of_all _ fun _ hr ↦ hr),
    Lp.coeFn_zero ℝ p (radialMeasureOn n c d)] with _ h1 h2 hr h0
  rw [h1, h2, indicator_of_notMem (Set.disjoint_right.mp hdisj hr), h0]; rfl

@[simp] theorem radialRestrictMeasure_ballExtendByZeroLp_self {n : ℕ} {b R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hbR : b ≤ R) (g : Lp ℝ p (radialMeasure n b)) :
    radialRestrictMeasure hbR (ballExtendByZeroLp hbR g) = g := by
  rw [radialRestrictMeasure_def, ballExtendByZeroLp_def]
  exact radialRestrictLp_annulusExtendByZeroLp_self le_rfl hbR g

theorem radialRestrictLp_ballExtendByZeroLp_eq_zero {n : ℕ} {b c d R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hbR : b ≤ R) (hc : 0 ≤ c) (hdR : d ≤ R) (hbc : b ≤ c)
    (g : Lp ℝ p (radialMeasure n b)) :
    radialRestrictLp hc hdR (ballExtendByZeroLp hbR g) = 0 := by
  rw [ballExtendByZeroLp_def]
  exact radialRestrictLp_annulusExtendByZeroLp_disjoint le_rfl hbR hc hdR
    (Set.disjoint_left.mpr fun _ hx hy ↦ hx.2.not_ge (hbc.trans hy.1.le)) g

theorem radialRestrictMeasure_annulusExtendByZeroLp_eq_zero {n : ℕ} {b₀ a b R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ha : 0 ≤ a) (hbR : b ≤ R) (hb₀R : b₀ ≤ R) (hba : b₀ ≤ a)
    (g : Lp ℝ p (radialMeasureOn n a b)) :
    radialRestrictMeasure hb₀R (annulusExtendByZeroLp ha hbR g) = 0 := by
  rw [radialRestrictMeasure_def]
  exact radialRestrictLp_annulusExtendByZeroLp_disjoint ha hbR le_rfl hb₀R
    (Set.disjoint_left.mpr fun _ hx hy ↦ hx.1.not_ge (hy.2.le.trans hba)) g

/-- Glue piecewise potentials `qL` on `(0, τ_1)` and `qA k` on `(τ_{k+1}, τ_{k+2})`. -/
def piecewisePot {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hm : 1 ≤ m) (hR : 0 < R)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1))
    (qL : Lp ℝ p (radialMeasure n (nodalPartitionExt R τ ⟨1, by omega⟩)))
    (qA : ∀ k : Fin (m - 1), Lp ℝ p (radialMeasureOn n
      (nodalPartitionExt R τ ⟨k.1 + 1, by omega⟩) (nodalPartitionExt R τ ⟨k.1 + 2, by omega⟩))) :
    Lp ℝ p (radialMeasure n R) :=
  ballExtendByZeroLp (nodalPartitionExt_le_R hm hR hτ ⟨1, by omega⟩) qL +
    ∑ k : Fin (m - 1), annulusExtendByZeroLp (nodalPartitionExt_pos hm hR hτ k).le
      (nodalPartitionExt_le_R hm hR hτ ⟨k.1 + 2, by omega⟩) (qA k)

theorem piecewisePot_def {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hm : 1 ≤ m) (hR : 0 < R)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1))
    (qL : Lp ℝ p (radialMeasure n (nodalPartitionExt R τ ⟨1, by omega⟩)))
    (qA : ∀ k : Fin (m - 1), Lp ℝ p (radialMeasureOn n
      (nodalPartitionExt R τ ⟨k.1 + 1, by omega⟩) (nodalPartitionExt R τ ⟨k.1 + 2, by omega⟩))) :
    piecewisePot hm hR hτ qL qA =
      ballExtendByZeroLp (nodalPartitionExt_le_R hm hR hτ ⟨1, by omega⟩) qL +
        ∑ k : Fin (m - 1), annulusExtendByZeroLp (nodalPartitionExt_pos hm hR hτ k).le
          (nodalPartitionExt_le_R hm hR hτ ⟨k.1 + 2, by omega⟩) (qA k) := by rw [piecewisePot]

@[simp] theorem radialRestrictMeasure_piecewisePot {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hm : 1 ≤ m) (hR : 0 < R) {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1))
    (qL : Lp ℝ p (radialMeasure n (nodalPartitionExt R τ ⟨1, by omega⟩)))
    (qA : ∀ k : Fin (m - 1), Lp ℝ p (radialMeasureOn n
      (nodalPartitionExt R τ ⟨k.1 + 1, by omega⟩) (nodalPartitionExt R τ ⟨k.1 + 2, by omega⟩))) :
    radialRestrictMeasure (nodalPartitionExt_le_R hm hR hτ ⟨1, by omega⟩)
      (piecewisePot hm hR hτ qL qA) = qL := by
  have hmono := strictMono_nodalPartitionExt hR hτ
  rw [piecewisePot_def, map_add, map_sum, radialRestrictMeasure_ballExtendByZeroLp_self,
    Finset.sum_eq_zero fun k _ ↦ radialRestrictMeasure_annulusExtendByZeroLp_eq_zero _ _ _
      (hmono.monotone (Fin.le_def.mpr (by change 1 ≤ k.1 + 1; omega))) _, add_zero]

@[simp] theorem radialRestrictLp_piecewisePot {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hm : 1 ≤ m) (hR : 0 < R) {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1))
    (qL : Lp ℝ p (radialMeasure n (nodalPartitionExt R τ ⟨1, by omega⟩)))
    (qA : ∀ k : Fin (m - 1), Lp ℝ p (radialMeasureOn n
      (nodalPartitionExt R τ ⟨k.1 + 1, by omega⟩) (nodalPartitionExt R τ ⟨k.1 + 2, by omega⟩)))
    (k : Fin (m - 1)) :
    radialRestrictLp (nodalPartitionExt_pos hm hR hτ k).le
      (nodalPartitionExt_le_R hm hR hτ ⟨k.1 + 2, by omega⟩) (piecewisePot hm hR hτ qL qA) =
      qA k := by
  have hmono := strictMono_nodalPartitionExt hR hτ
  rw [piecewisePot_def, map_add, map_sum, radialRestrictLp_ballExtendByZeroLp_eq_zero _ _ _
      (hmono.monotone (Fin.le_def.mpr (by change 1 ≤ k.1 + 1; omega))) qL, zero_add,
    Finset.sum_eq_single k]
  · exact radialRestrictLp_annulusExtendByZeroLp_self _ _ (qA k)
  · intro j _ hjk; refine radialRestrictLp_annulusExtendByZeroLp_disjoint _ _ _ _ ?_ (qA j)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hx hy ↦ hx.2.not_ge
        ((hmono.monotone (Fin.le_def.mpr (by change j.1 + 2 ≤ k.1 + 1; omega))).trans hy.1.le)
    · exact Set.disjoint_left.mpr fun _ hx hy ↦ hy.2.not_ge
        ((hmono.monotone (Fin.le_def.mpr (by change k.1 + 2 ≤ j.1 + 1; omega))).trans hx.1.le)
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Integral decomposition across a nodal partition `0 = τ_0 < τ_1 < ⋯ < τ_m = R`. -/
theorem integral_radialMeasure_partition {n m : ℕ} {R : ℝ} (hm : 1 ≤ m) (hR : 0 < R)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1)) {f : ℝ → ℝ}
    (hf : Integrable f (radialMeasure n R)) :
    ∫ r, f r ∂(radialMeasure n R) =
      ∫ r, f r ∂(radialMeasure n (nodalPartitionExt R τ ⟨1, by omega⟩)) +
        ∑ k : Fin (m - 1), ∫ r, f r ∂(radialMeasureOn n
          (nodalPartitionExt R τ ⟨k.1 + 1, by omega⟩)
          (nodalPartitionExt R τ ⟨k.1 + 2, by omega⟩)) := by
  have hic := (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr
    ((integrable_radialMeasureOn_iff le_rfl).mp hf)
  let a : ℕ → ℝ := fun j ↦ if hj : j < m + 1 then nodalPartitionExt R τ ⟨j, hj⟩ else R
  have ha_eq : ∀ {j : ℕ} (hj : j < m + 1), a j = nodalPartitionExt R τ ⟨j, hj⟩ :=
    fun hj ↦ dite_eq_left hj
  have ha0 : a 0 = 0 := (ha_eq (Nat.zero_lt_succ m)).trans (nodalPartitionExt_zero R τ)
  have ham : a m = R := (ha_eq (Nat.lt_succ_self m)).trans (nodalPartitionExt_last R hm τ)
  have ha_mem : ∀ j ≤ m, a j ∈ uIcc 0 R := fun j hj ↦ by
    rw [uIcc_of_le hR.le, ha_eq (Nat.lt_succ_of_le hj)]
    exact ⟨(nodalPartitionExt_zero R τ).symm.trans_le
        ((strictMono_nodalPartitionExt hR hτ).monotone (Fin.zero_le _)),
      nodalPartitionExt_le_R hm hR hτ ⟨j, Nat.lt_succ_of_le hj⟩⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
    hic.mono_set (uIcc_subset_uIcc (ha_mem k hk.le) (ha_mem (k + 1) hk))
  rw [ha0, ham] at hsum
  have hsum' : ∑ k ∈ Finset.range m, ∫ r in a k..a (k + 1), r ^ (n - 1) • f r =
      (∫ r in a 0..a 1, r ^ (n - 1) • f r) +
        ∑ k : Fin (m - 1), ∫ r in a (k.1 + 1)..a (k.1 + 2), r ^ (n - 1) • f r := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, Finset.sum_range_succ', add_comm]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∫ r in a (j + 1)..a (j + 2), r ^ (n - 1) • f r)]
  rw [integral_radialMeasure, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hR.le, ← hsum, hsum', integral_radialMeasure,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (nodalPartitionExt_one_pos hm hR hτ).le,
    ha0, ha_eq (by omega)]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hk := k.isLt
  rw [integral_radialMeasureOn (nodalPartitionExt_pos hm hR hτ k).le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (nodalPartitionExt_lt hm hR hτ k).le,
    ha_eq (by omega), ha_eq (by omega)]

/-- Splitting `‖q‖^p` and `‖q - c‖^p` across a nodal partition. -/
theorem norm_rpow_eq_sum_radialRestrict {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hm : 1 ≤ m) (hR : 0 < R) (hp0 : p ≠ 0) (hp : p ≠ ∞) {τ : Fin (m - 1) → ℝ}
    (hτ : τ ∈ admissibleNodalSet R (m - 1)) (q : Lp ℝ p (radialMeasure n R)) :
    ‖q‖ ^ p.toReal =
      ‖radialRestrictMeasure (nodalPartitionExt_le_R hm hR hτ ⟨1, by omega⟩) q‖ ^ p.toReal +
        ∑ k : Fin (m - 1), ‖radialRestrictLp (nodalPartitionExt_pos hm hR hτ k).le
          (nodalPartitionExt_le_R hm hR hτ ⟨k.1 + 2, by omega⟩) q‖ ^ p.toReal := by
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp q,
    integral_radialMeasure_partition hm hR hτ ((Lp.memLp q).integrable_norm_rpow hp0 hp)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ ↦ ?_)
  · rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    exact MeasureTheory.integral_congr_ae
      ((radialRestrictMeasure_ae _ q).symm.mono fun _ hr ↦ by dsimp only; rw [hr])
  · rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    exact MeasureTheory.integral_congr_ae
      ((radialRestrictLp_ae _ _ q).symm.mono fun _ hr ↦ by dsimp only; rw [hr])

theorem norm_sub_const_rpow_eq_sum_radialRestrict {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hm : 1 ≤ m) (hR : 0 < R) (hp0 : p ≠ 0) (hp : p ≠ ∞) {τ : Fin (m - 1) → ℝ}
    (hτ : τ ∈ admissibleNodalSet R (m - 1)) (q : Lp ℝ p (radialMeasure n R)) (c : ℝ) :
    ‖q - Lp.const p (radialMeasure n R) c‖ ^ p.toReal =
      ‖radialRestrictMeasure (nodalPartitionExt_le_R hm hR hτ ⟨1, by omega⟩) q -
          Lp.const p _ c‖ ^ p.toReal +
        ∑ k : Fin (m - 1), ‖radialRestrictLp (nodalPartitionExt_pos hm hR hτ k).le
          (nodalPartitionExt_le_R hm hR hτ ⟨k.1 + 2, by omega⟩) q -
            Lp.const p _ c‖ ^ p.toReal := by
  simpa only [map_sub, radialRestrictMeasure_const, radialRestrictLp_const] using
    norm_rpow_eq_sum_radialRestrict hm hR hp0 hp hτ (q - Lp.const p (radialMeasure n R) c)

theorem norm_sub_const_sq_eq_sum_radialRestrict {n m : ℕ} {R : ℝ} (hm : 1 ≤ m) (hR : 0 < R)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1))
    (q : Lp ℝ 2 (radialMeasure n R)) (c : ℝ) :
    ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2 =
      ‖radialRestrictMeasure (nodalPartitionExt_le_R hm hR hτ ⟨1, by omega⟩) q -
          Lp.const 2 _ c‖ ^ 2 +
        ∑ k : Fin (m - 1), ‖radialRestrictLp (nodalPartitionExt_pos hm hR hτ k).le
          (nodalPartitionExt_le_R hm hR hτ ⟨k.1 + 2, by omega⟩) q - Lp.const 2 _ c‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    norm_sub_const_rpow_eq_sum_radialRestrict hm hR (by norm_num) ENNReal.ofNat_ne_top hτ q c

theorem norm_piecewisePot_sub_const_rpow {n m : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hm : 1 ≤ m) (hR : 0 < R) (hp0 : p ≠ 0) (hp : p ≠ ∞) {τ : Fin (m - 1) → ℝ}
    (hτ : τ ∈ admissibleNodalSet R (m - 1))
    (qL : Lp ℝ p (radialMeasure n (nodalPartitionExt R τ ⟨1, by omega⟩)))
    (qA : ∀ k : Fin (m - 1), Lp ℝ p (radialMeasureOn n
      (nodalPartitionExt R τ ⟨k.1 + 1, by omega⟩) (nodalPartitionExt R τ ⟨k.1 + 2, by omega⟩)))
    (c : ℝ) :
    ‖piecewisePot hm hR hτ qL qA - Lp.const p (radialMeasure n R) c‖ ^ p.toReal =
      ‖qL - Lp.const p _ c‖ ^ p.toReal +
        ∑ k : Fin (m - 1), ‖qA k - Lp.const p _ c‖ ^ p.toReal := by
  rw [norm_sub_const_rpow_eq_sum_radialRestrict hm hR hp0 hp hτ (piecewisePot hm hR hτ qL qA) c,
    radialRestrictMeasure_piecewisePot]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [radialRestrictLp_piecewisePot]

theorem norm_piecewisePot_sub_const_sq {n m : ℕ} {R : ℝ} (hm : 1 ≤ m) (hR : 0 < R)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1))
    (qL : Lp ℝ 2 (radialMeasure n (nodalPartitionExt R τ ⟨1, by omega⟩)))
    (qA : ∀ k : Fin (m - 1), Lp ℝ 2 (radialMeasureOn n
      (nodalPartitionExt R τ ⟨k.1 + 1, by omega⟩) (nodalPartitionExt R τ ⟨k.1 + 2, by omega⟩)))
    (c : ℝ) :
    ‖piecewisePot hm hR hτ qL qA - Lp.const 2 (radialMeasure n R) c‖ ^ 2 =
      ‖qL - Lp.const 2 _ c‖ ^ 2 + ∑ k : Fin (m - 1), ‖qA k - Lp.const 2 _ c‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    norm_piecewisePot_sub_const_rpow hm hR (by norm_num) ENNReal.ofNat_ne_top hτ qL qA c

/-- Two-piece potential gluing on `(0, T)` and `(T, R)` for `0 < T < R`. -/
def twoPiecePot {n : ℕ} {T R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hT0 : 0 < T) (hTR : T < R)
    (qL : Lp ℝ p (radialMeasure n T)) (qR : Lp ℝ p (radialMeasureOn n T R)) :
    Lp ℝ p (radialMeasure n R) :=
  ballExtendByZeroLp hTR.le qL + annulusExtendByZeroLp hT0.le le_rfl qR

theorem twoPiecePot_def {n : ℕ} {T R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hT0 : 0 < T)
    (hTR : T < R) (qL : Lp ℝ p (radialMeasure n T)) (qR : Lp ℝ p (radialMeasureOn n T R)) :
    twoPiecePot hT0 hTR qL qR =
      ballExtendByZeroLp hTR.le qL + annulusExtendByZeroLp hT0.le le_rfl qR := by rw [twoPiecePot]

@[simp] theorem radialRestrictMeasure_twoPiecePot {n : ℕ} {T R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hT0 : 0 < T) (hTR : T < R) (qL : Lp ℝ p (radialMeasure n T))
    (qR : Lp ℝ p (radialMeasureOn n T R)) :
    radialRestrictMeasure hTR.le (twoPiecePot hT0 hTR qL qR) = qL := by
  rw [twoPiecePot_def, map_add, radialRestrictMeasure_ballExtendByZeroLp_self,
    radialRestrictMeasure_annulusExtendByZeroLp_eq_zero hT0.le le_rfl hTR.le le_rfl qR, add_zero]

@[simp] theorem radialRestrictLp_twoPiecePot {n : ℕ} {T R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hT0 : 0 < T) (hTR : T < R) (qL : Lp ℝ p (radialMeasure n T))
    (qR : Lp ℝ p (radialMeasureOn n T R)) :
    radialRestrictLp hT0.le le_rfl (twoPiecePot hT0 hTR qL qR) = qR := by
  rw [twoPiecePot_def, map_add,
    radialRestrictLp_ballExtendByZeroLp_eq_zero hTR.le hT0.le le_rfl le_rfl qL, zero_add,
    radialRestrictLp_annulusExtendByZeroLp_self hT0.le le_rfl qR]

@[simp] theorem twoPiecePot_radialRestrict {n : ℕ} {T R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hT0 : 0 < T) (hTR : T < R) (q : Lp ℝ p (radialMeasure n R)) :
    twoPiecePot hT0 hTR (radialRestrictMeasure hTR.le q) (radialRestrictLp hT0.le le_rfl q) =
      q := by
  refine Lp.ext ?_
  have hne : ∀ᵐ r ∂(radialMeasure n R), r ≠ T := ae_radialMeasure_iff.mpr
    ((by rw [ae_iff]; simp [measure_singleton T] : ∀ᵐ r : ℝ ∂volume, r ≠ T).mono fun _ h _ ↦ h)
  have hresL : ∀ᵐ r ∂(radialMeasure n R), r ∈ Ioo 0 T →
      (radialRestrictMeasure hTR.le q : ℝ → ℝ) r = q r := ae_radialMeasure_iff.mpr
    ((ae_radialMeasure_iff.mp (radialRestrictMeasure_ae hTR.le q)).mono fun _ hr _ h ↦ hr h)
  have hresR : ∀ᵐ r ∂(radialMeasure n R), r ∈ Ioo T R →
      (radialRestrictLp hT0.le le_rfl q : ℝ → ℝ) r = q r := ae_radialMeasure_iff.mpr
    (((ae_radialMeasureOn_iff hT0.le).mp (radialRestrictLp_ae hT0.le le_rfl q)).mono
      fun _ hr _ h ↦ hr h)
  rw [twoPiecePot_def]
  filter_upwards [Lp.coeFn_add (ballExtendByZeroLp hTR.le (radialRestrictMeasure hTR.le q))
      (annulusExtendByZeroLp hT0.le le_rfl (radialRestrictLp hT0.le le_rfl q)),
    ballExtendByZeroLp_ae hTR.le (radialRestrictMeasure hTR.le q),
    annulusExtendByZeroLp_ae hT0.le le_rfl (radialRestrictLp hT0.le le_rfl q),
    hresL, hresR, ae_radialMeasure_iff.mpr (ae_of_all _ fun _ hr ↦ hr), hne] with
    r hadd hBL hAR hL hR hrI hrT
  rw [hadd, Pi.add_apply, hBL, hAR]
  rcases lt_or_gt_of_ne hrT with hlt | hgt
  · have hmemL : r ∈ Ioo 0 T := ⟨hrI.1, hlt⟩
    have hnotR : r ∉ Ioo T R := fun h ↦ hlt.not_ge h.1.le
    rw [indicator_of_mem hmemL, indicator_of_notMem hnotR, add_zero, hL hmemL]
  · have hmemR : r ∈ Ioo T R := ⟨hgt, hrI.2⟩
    have hnotL : r ∉ Ioo 0 T := fun h ↦ hgt.not_ge h.2.le
    rw [indicator_of_notMem hnotL, indicator_of_mem hmemR, zero_add, hR hmemR]

theorem twoPiecePot_inj {n : ℕ} {T R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hT0 : 0 < T)
    (hTR : T < R) {qL₁ qL₂ : Lp ℝ p (radialMeasure n T)}
    {qR₁ qR₂ : Lp ℝ p (radialMeasureOn n T R)}
    (heq : twoPiecePot hT0 hTR qL₁ qR₁ = twoPiecePot hT0 hTR qL₂ qR₂) :
    qL₁ = qL₂ ∧ qR₁ = qR₂ :=
  ⟨by simpa only [radialRestrictMeasure_twoPiecePot] using
      congrArg (radialRestrictMeasure hTR.le) heq,
   by simpa only [radialRestrictLp_twoPiecePot] using
      congrArg (radialRestrictLp hT0.le le_rfl) heq⟩

/-- Two-interval `L^2_w` norm-squared splitting `‖q - c‖² = ‖q_L - c‖² + ‖q_R - c‖²`. -/
theorem norm_sub_const_sq_eq_two_split {n : ℕ} {T R : ℝ} (hT0 : 0 < T) (hTR : T < R)
    (q : Lp ℝ 2 (radialMeasure n R)) (c : ℝ) :
    ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2 =
      ‖radialRestrictMeasure hTR.le q - Lp.const 2 (radialMeasure n T) c‖ ^ 2 +
        ‖radialRestrictLp hT0.le le_rfl q - Lp.const 2 (radialMeasureOn n T R) c‖ ^ 2 := by
  have h1 := (Lp.memLp (q - Lp.const 2 (radialMeasure n R) c)).integrable_norm_rpow
    (by norm_num) ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  rw [← Lp.integral_norm_sq_eq_norm_sq, integral_radialMeasure_split hT0.le hTR.le h1]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Lp.integral_norm_sq_eq_norm_sq, ← radialRestrictMeasure_const hTR.le c, ← map_sub]
    exact MeasureTheory.integral_congr_ae
      ((radialRestrictMeasure_ae hTR.le _).symm.mono fun _ hr ↦ by dsimp only; rw [hr])
  · rw [← Lp.integral_norm_sq_eq_norm_sq, ← radialRestrictLp_const hT0.le le_rfl c, ← map_sub]
    exact MeasureTheory.integral_congr_ae
      ((radialRestrictLp_ae hT0.le le_rfl _).symm.mono fun _ hr ↦ by dsimp only; rw [hr])

theorem norm_twoPiecePot_sub_const_sq {n : ℕ} {T R : ℝ} (hT0 : 0 < T) (hTR : T < R)
    (qL : Lp ℝ 2 (radialMeasure n T)) (qR : Lp ℝ 2 (radialMeasureOn n T R)) (c : ℝ) :
    ‖twoPiecePot hT0 hTR qL qR - Lp.const 2 (radialMeasure n R) c‖ ^ 2 =
      ‖qL - Lp.const 2 (radialMeasure n T) c‖ ^ 2 +
        ‖qR - Lp.const 2 (radialMeasureOn n T R) c‖ ^ 2 := by
  rw [norm_sub_const_sq_eq_two_split hT0 hTR, radialRestrictMeasure_twoPiecePot,
    radialRestrictLp_twoPiecePot]

/-! ### 2. One-Sided Extremal Problems -/

/-- Left-subinterval principal-eigenvalue level set `{qL ∈ L^p_w(0, b) | λ_L(qL; b) = τ}`. -/
def leftEigLevelSet {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (τ : ℝ) : Set (Lp ℝ p (radialMeasure n b)) :=
  {q | radialFirstEig hn hb hp hpn q = τ}

theorem leftEigLevelSet_def {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (τ : ℝ) :
    leftEigLevelSet hn hb hp hpn τ =
      {q : Lp ℝ p (radialMeasure n b) | radialFirstEig hn hb hp hpn q = τ} := by
  rw [leftEigLevelSet]

@[simp] theorem mem_leftEigLevelSet_iff {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) {τ : ℝ} {q : Lp ℝ p (radialMeasure n b)} :
    q ∈ leftEigLevelSet hn hb hp hpn τ ↔ radialFirstEig hn hb hp hpn q = τ := by
  rw [leftEigLevelSet_def]; rfl

/-- Right/annulus principal-eigenvalue level set `{qA ∈ L^p_w(a, b) | λ_A(qA; a, b) = τ}`. -/
def annulusEigLevelSet (n : ℕ) {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b)
    (τ : ℝ) : Set (Lp ℝ p (radialMeasureOn n a b)) := {q | annulusFirstEig ha hab q = τ}

theorem annulusEigLevelSet_def (n : ℕ) {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (τ : ℝ) :
    annulusEigLevelSet n (p := p) ha hab τ =
      {q : Lp ℝ p (radialMeasureOn n a b) | annulusFirstEig ha hab q = τ} := by
  rw [annulusEigLevelSet]

@[simp] theorem mem_annulusEigLevelSet_iff {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) {τ : ℝ} {q : Lp ℝ p (radialMeasureOn n a b)} :
    q ∈ annulusEigLevelSet n ha hab τ ↔ annulusFirstEig ha hab q = τ := by
  rw [annulusEigLevelSet_def]; rfl

theorem nonempty_leftEigLevelSet {n : ℕ} {b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hb : 0 < b) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (τ : ℝ) :
    (leftEigLevelSet hn hb hp hpn τ).Nonempty := by
  refine ⟨Lp.const p (radialMeasure n b) (τ - radialFirstEig hn hb hp hpn 0), ?_⟩
  rw [mem_leftEigLevelSet_iff, ← zero_add (Lp.const p (radialMeasure n b) _),
    radialFirstEig_add_const, add_sub_cancel]

theorem nonempty_annulusEigLevelSet (n : ℕ) {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (τ : ℝ) : (annulusEigLevelSet n (p := p) ha hab τ).Nonempty := by
  refine ⟨Lp.const p (radialMeasureOn n a b)
    (τ - annulusFirstEig ha hab (0 : Lp ℝ p (radialMeasureOn n a b))), ?_⟩
  rw [mem_annulusEigLevelSet_iff, ← zero_add (Lp.const p (radialMeasureOn n a b) _),
    annulusFirstEig_add_const, add_sub_cancel]

theorem isWeakSeqClosed_leftEigLevelSet {n : ℕ} {b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hb : 0 < b) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (τ : ℝ) :
    TauCeti.IsWeakSeqClosed (leftEigLevelSet hn hb hp hpn τ) := by
  rw [TauCeti.isWeakSeqClosed_iff]; intro q_seq q hmem hweak; rw [mem_leftEigLevelSet_iff]
  exact tendsto_nhds_unique (tendsto_radialFirstEig_of_tendsto_weakSpace hn hb hp hpn hweak)
    ((show (fun k ↦ radialFirstEig hn hb hp hpn (q_seq k)) = fun _ ↦ τ from
      funext fun k ↦ (mem_leftEigLevelSet_iff hn hb hp hpn).mp (hmem k)) ▸ tendsto_const_nhds)

theorem isWeakSeqClosed_annulusEigLevelSet (n : ℕ) {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (τ : ℝ) :
    TauCeti.IsWeakSeqClosed (annulusEigLevelSet n (p := p) ha hab τ) := by
  rw [TauCeti.isWeakSeqClosed_iff]; intro q_seq q hmem hweak; rw [mem_annulusEigLevelSet_iff]
  exact tendsto_nhds_unique (tendsto_annulusFirstEig_of_tendsto_weakSpace ha hab hweak)
    ((show (fun k ↦ annulusFirstEig ha hab (q_seq k)) = fun _ ↦ τ from
      funext fun k ↦ (mem_annulusEigLevelSet_iff ha hab).mp (hmem k)) ▸ tendsto_const_nhds)

theorem exists_isMinOn_leftEigLevelSet {n : ℕ} {b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hb : 0 < b) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q₀ : Lp ℝ p (radialMeasure n b))
    (τ : ℝ) :
    ∃ q_hat ∈ leftEigLevelSet hn hb hp hpn τ,
      IsMinOn (fun q ↦ ‖q - q₀‖) (leftEigLevelSet hn hb hp hpn τ) q_hat := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) / 2 := by linarith
  have hp1 : 1 < p := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mp
    (ENNReal.toReal_one.symm ▸ hn2.trans_lt hpn)
  exact exists_isMinOn_norm_sub_Lp hp1 hp q₀ (nonempty_leftEigLevelSet hn hb hp hpn τ)
    (isWeakSeqClosed_leftEigLevelSet hn hb hp hpn τ)

theorem exists_isMinOn_annulusEigLevelSet (n : ℕ) {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ∞)
    (q₀ : Lp ℝ p (radialMeasureOn n a b)) (τ : ℝ) :
    ∃ q_hat ∈ annulusEigLevelSet n (p := p) ha hab τ,
      IsMinOn (fun q ↦ ‖q - q₀‖) (annulusEigLevelSet n (p := p) ha hab τ) q_hat :=
  exists_isMinOn_norm_sub_Lp hp1 hp q₀ (nonempty_annulusEigLevelSet n ha hab τ)
    (isWeakSeqClosed_annulusEigLevelSet n ha hab τ)

/-- One-sided left optimal benchmark distance `D_L(τ; b)` for constant reference `c`. -/
def leftEigMinDist {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (c τ : ℝ) : ℝ :=
  sInf ((fun q ↦ ‖q - Lp.const p (radialMeasure n b) c‖) '' leftEigLevelSet hn hb hp hpn τ)

theorem leftEigMinDist_def {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (c τ : ℝ) :
    leftEigMinDist hn hb hp hpn c τ = sInf ((fun q ↦ ‖q - Lp.const p (radialMeasure n b) c‖) ''
      leftEigLevelSet hn hb hp hpn τ) := by rw [leftEigMinDist]

/-- One-sided right/annulus optimal benchmark distance `D_A(τ; a, b)` for constant `c`. -/
def annulusEigMinDist (n : ℕ) {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a) (hab : a < b)
    (c τ : ℝ) : ℝ :=
  sInf ((fun q ↦ ‖q - Lp.const p (radialMeasureOn n a b) c‖) '' annulusEigLevelSet n ha hab τ)

theorem annulusEigMinDist_def (n : ℕ) {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (c τ : ℝ) :
    annulusEigMinDist n (p := p) ha hab c τ =
      sInf ((fun q ↦ ‖q - Lp.const p (radialMeasureOn n a b) c‖) ''
        annulusEigLevelSet n (p := p) ha hab τ) := by rw [annulusEigMinDist]

theorem leftEigMinDist_nonneg {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c τ : ℝ) :
    0 ≤ leftEigMinDist hn hb hp hpn c τ := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  rw [leftEigMinDist_def]; exact Real.sInf_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _

theorem annulusEigMinDist_nonneg (n : ℕ) {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) (c τ : ℝ) : 0 ≤ annulusEigMinDist n (p := p) ha hab c τ := by
  rw [annulusEigMinDist_def]
  exact Real.sInf_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _

theorem leftEigMinDist_le {n : ℕ} {b : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hb : 0 < b) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) {c τ : ℝ} {q : Lp ℝ p (radialMeasure n b)}
    (hq : q ∈ leftEigLevelSet hn hb hp hpn τ) :
    leftEigMinDist hn hb hp hpn c τ ≤ ‖q - Lp.const p (radialMeasure n b) c‖ := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  rw [leftEigMinDist_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq, rfl⟩

theorem annulusEigMinDist_le {n : ℕ} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a)
    (hab : a < b) {c τ : ℝ} {q : Lp ℝ p (radialMeasureOn n a b)}
    (hq : q ∈ annulusEigLevelSet n (p := p) ha hab τ) :
    annulusEigMinDist n (p := p) ha hab c τ ≤ ‖q - Lp.const p (radialMeasureOn n a b) c‖ := by
  rw [annulusEigMinDist_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq, rfl⟩

theorem exists_leftEigMinDist_attained {n : ℕ} {b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hb : 0 < b) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (c τ : ℝ) :
    ∃ q_hat ∈ leftEigLevelSet hn hb hp hpn τ,
      ‖q_hat - Lp.const p (radialMeasure n b) c‖ = leftEigMinDist hn hb hp hpn c τ ∧
      IsMinOn (fun q ↦ ‖q - Lp.const p (radialMeasure n b) c‖)
        (leftEigLevelSet hn hb hp hpn τ) q_hat := by
  obtain ⟨q_hat, hmem, hmin⟩ :=
    exists_isMinOn_leftEigLevelSet hn hb hp hpn (Lp.const p (radialMeasure n b) c) τ
  refine ⟨q_hat, hmem, le_antisymm ?_ (leftEigMinDist_le hn hb hp hpn hmem), hmin⟩
  rw [leftEigMinDist_def]
  exact le_csInf ((nonempty_leftEigLevelSet hn hb hp hpn τ).image _) fun _ ⟨_, _, hr⟩ ↦
    hr ▸ hmin ‹_›

theorem exists_annulusEigMinDist_attained (n : ℕ) {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ha : 0 < a) (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ∞) (c τ : ℝ) :
    ∃ q_hat ∈ annulusEigLevelSet n (p := p) ha hab τ,
      ‖q_hat - Lp.const p (radialMeasureOn n a b) c‖ = annulusEigMinDist n (p := p) ha hab c τ ∧
      IsMinOn (fun q ↦ ‖q - Lp.const p (radialMeasureOn n a b) c‖)
        (annulusEigLevelSet n (p := p) ha hab τ) q_hat := by
  obtain ⟨q_hat, hmem, hmin⟩ := exists_isMinOn_annulusEigLevelSet n ha hab hp1 hp
    (Lp.const p (radialMeasureOn n a b) c) τ
  refine ⟨q_hat, hmem, le_antisymm ?_ (annulusEigMinDist_le ha hab hmem), hmin⟩
  rw [annulusEigMinDist_def]
  exact le_csInf ((nonempty_annulusEigLevelSet n ha hab τ).image _) fun _ ⟨_, _, hr⟩ ↦
    hr ▸ hmin ‹_›

/-- **One-Sided Extremals**: for `p = 2`, `T ∈ (0, R)`, and
`τ ∈ ℝ`, the left and right one-sided problems are nonempty and attain their infima. -/
theorem lem_one_sided_extremals {n : ℕ} {T R : ℝ} (hn : 2 ≤ n) (hT0 : 0 < T) (hTR : T < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c τ : ℝ) :
    (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ).Nonempty ∧
    (∃ qL ∈ leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ,
      ‖qL - Lp.const 2 (radialMeasure n T) c‖ =
        leftEigMinDist hn hT0 ENNReal.ofNat_ne_top hpn c τ ∧
      IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
        (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ) qL) ∧
    (annulusEigLevelSet (p := 2) n hT0 hTR τ).Nonempty ∧
    (∃ qR ∈ annulusEigLevelSet (p := 2) n hT0 hTR τ,
      ‖qR - Lp.const 2 (radialMeasureOn n T R) c‖ = annulusEigMinDist (p := 2) n hT0 hTR c τ ∧
      IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
        (annulusEigLevelSet (p := 2) n hT0 hTR τ) qR) :=
  ⟨nonempty_leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ,
    exists_leftEigMinDist_attained hn hT0 ENNReal.ofNat_ne_top hpn c τ,
    nonempty_annulusEigLevelSet n hT0 hTR τ,
    exists_annulusEigMinDist_attained n hT0 hTR ENNReal.one_lt_two ENNReal.ofNat_ne_top c τ⟩

/-! ### 3. Multi-Node Spectral Matching -/

/-- **Multi-Node Matching Equivalence (`\label{thm:multi-node-matching}`, Eq. (1))**. -/
theorem nodalVec_eq_iff_subintervalFirstEig_eq {n m : ℕ} {R : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hR : 0 < R) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (q : Lp ℝ 2 (radialMeasure n R))
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1)) :
    nodalVec hn hR ENNReal.ofNat_ne_top hpn q m = τ ↔
      ∃ σ : ℝ,
        radialFirstEig hn (nodalPartitionExt_one_pos (by omega) hR hτ) ENNReal.ofNat_ne_top hpn
          (radialRestrictMeasure (nodalPartitionExt_le_R (by omega) hR hτ ⟨1, by omega⟩) q) =
          σ ∧
        ∀ k : Fin (m - 1), annulusFirstEig (nodalPartitionExt_pos (by omega) hR hτ k)
          (nodalPartitionExt_lt (by omega) hR hτ k)
          (radialRestrictLp (nodalPartitionExt_pos (by omega) hR hτ k).le
            (nodalPartitionExt_le_R (by omega) hR hτ ⟨k.1 + 2, by omega⟩) q) = σ := by
  let τExt := nodalPartitionExt R τ
  have hτ0 : τExt 0 = 0 := nodalPartitionExt_zero R τ
  have hτR : τExt (Fin.last m) = R := nodalPartitionExt_last R (by omega) τ
  have hmono : StrictMono τExt := strictMono_nodalPartitionExt hR hτ
  have hτ_mem := (mem_admissibleNodalSet_iff.mp hτ).2
  let hp : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  let hb := nodalPartitionExt_one_pos (by omega : 1 ≤ m) hR hτ
  let hbR := nodalPartitionExt_le_R (by omega : 1 ≤ m) hR hτ ⟨1, by omega⟩
  constructor
  · intro hT; refine ⟨radialEigval hn hR hp hpn q m, ?_, ?_⟩
    · let E := radialEigFun hn hR hp hpn q m
      have hτ1 : τExt ⟨1, by omega⟩ = τ ⟨0, by omega⟩ :=
        nodalPartitionExt_succ R τ ⟨0, by omega⟩
      have hb0 : radialRep n R (by omega) E (τExt ⟨1, by omega⟩) = 0 := by
        rw [hτ1]; exact (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q (by omega)
          (hτ_mem ⟨0, by omega⟩)).mpr ⟨⟨0, by omega⟩, by rw [nodalRadius_apply, hT]⟩
      let uL := ballNodalRestrict (by omega) hb hbR E hb0
      have huL_nz : ∀ r ∈ Ioo 0 (τExt ⟨1, by omega⟩),
          radialRep n (τExt ⟨1, by omega⟩) (by omega) uL r ≠ 0 := fun r hr hz ↦ by
        rw [radialRep_ballNodalRestrict (by omega) hb hbR E hb0 (Ioo_subset_Ioc_self hr)] at hz
        obtain ⟨j, hj⟩ := (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q (by omega)
          ⟨hr.1, hr.2.trans_le hbR⟩).mp hz
        rw [nodalRadius_apply, hT] at hj
        have hle : τExt ⟨1, by omega⟩ ≤ τ j := hτ1 ▸
          (mem_admissibleNodalSet_iff.mp hτ).1.monotone (Fin.le_def.mpr (Nat.zero_le j.1))
        linarith [hr.2]
      exact (eq_radialFirstEig_of_eigfun_ne_zero hn hb hp hpn (radialRestrictMeasure hbR q)
        (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_ballNodalRestrict hn hb hbR hp hpn
          (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m) hb0)) huL_nz).symm
    · intro k; let E := radialEigFun hn hR hp hpn q m
      have ha := nodalPartitionExt_pos (by omega : 1 ≤ m) hR hτ k
      have hab := nodalPartitionExt_lt (by omega : 1 ≤ m) hR hτ k
      have hkR := nodalPartitionExt_le_R (by omega : 1 ≤ m) hR hτ ⟨k.1 + 2, by omega⟩
      have ha0 : radialRep n R (by omega) E (τExt ⟨k.1 + 1, by omega⟩) = 0 := by
        rw [show τExt ⟨k.1 + 1, by omega⟩ = τ k from nodalPartitionExt_succ R τ k]
        exact (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q (by omega) (hτ_mem k)).mpr
          ⟨k, by rw [nodalRadius_apply, hT]⟩
      have hb0 : radialRep n R (by omega) E (τExt ⟨k.1 + 2, by omega⟩) = 0 := by
        by_cases hk : k.1 + 2 = m
        · rw [show (⟨k.1 + 2, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext hk, hτR,
            radialRep_R]
        · let k' : Fin (m - 1) := ⟨k.1 + 1, by omega⟩
          rw [show τExt ⟨k.1 + 2, by omega⟩ = nodalPartitionExt R τ ⟨k'.1 + 1, by omega⟩ from rfl,
            nodalPartitionExt_succ R τ k']
          exact (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q (by omega) (hτ_mem k')).mpr
            ⟨k', by rw [nodalRadius_apply, hT]⟩
      have hnz : ∀ r ∈ Ioo (τExt ⟨k.1 + 1, by omega⟩) (τExt ⟨k.1 + 2, by omega⟩),
          radialRep n R (by omega) E r ≠ 0 := fun r hr hz ↦ by
        obtain ⟨j, hj⟩ := (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q (by omega)
          ⟨ha.trans hr.1, hr.2.trans_le hkR⟩).mp hz
        rw [nodalRadius_apply, hT, ← nodalPartitionExt_succ R τ j] at hj; rw [hj] at hr
        have h1 := hmono.lt_iff_lt.mp hr.1; have h2 := hmono.lt_iff_lt.mp hr.2
        simp only [Fin.lt_def] at h1 h2; omega
      exact (eq_annulusFirstEig_of_nodal_eigfun hn ha hab hkR hp hpn
        (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m) ha0 hb0 hnz).2.symm
  · rintro ⟨σ, hL_eq, hA_eq⟩
    let φ₀ := ballGroundState hn hb hp hpn (radialRestrictMeasure hbR q)
    let φ : ∀ k : Fin (m - 1),
        AnnulusH10 (τExt ⟨k.1 + 1, by omega⟩) (τExt ⟨k.1 + 2, by omega⟩) := fun k ↦
      annulusGroundState (nodalPartitionExt_pos (by omega) hR hτ k)
        (nodalPartitionExt_lt (by omega) hR hτ k)
        (radialRestrictLp (nodalPartitionExt_pos (by omega) hR hτ k).le
          (nodalPartitionExt_le_R (by omega) hR hτ ⟨k.1 + 2, by omega⟩) q)
    have hφ₀_eig : IsWeakRadialEigenSol hn hb hp hpn (radialRestrictMeasure hbR q) σ φ₀ := by
      rw [isWeakRadialEigenSol_iff]; intro v; rw [← hL_eq]
      exact radialForm_ballGroundState hn _ hp hpn _ v
    have hφ_eig : ∀ (k : Fin (m - 1))
        (v : AnnulusH10 (τExt ⟨k.1 + 1, by omega⟩) (τExt ⟨k.1 + 2, by omega⟩)),
        annulusForm (nodalPartitionExt_pos (by omega) hR hτ k)
            (nodalPartitionExt_lt (by omega) hR hτ k) _ (φ k) v =
          σ * ⟪annulusValL n _ _ (nodalPartitionExt_pos (by omega) hR hτ k)
              (nodalPartitionExt_lt (by omega) hR hτ k) (φ k),
            annulusValL n _ _ (nodalPartitionExt_pos (by omega) hR hτ k)
              (nodalPartitionExt_lt (by omega) hR hτ k) v⟫_ℝ := fun k v ↦ by
      rw [← hA_eq k]; exact annulusForm_annulusGroundState _ _ _ v
    have hd₀ : radialEigDerivRep n (τExt ⟨1, by omega⟩) (by omega) φ₀
        (τExt ⟨1, by omega⟩) < 0 := by
      rw [radialEigDerivRep_apply, radialInhomDerivRep_def, ← ballEigDerivRep_def]
      exact ballGroundState_deriv_right_neg hn _ hp hpn _
    have hd_left : ∀ k : Fin (m - 1), 0 < fluxGlueRightDeriv hmono φ k := fun k ↦ by
      rw [fluxGlueRightDeriv_def]; exact annulusGroundState_deriv_left_pos _ _ _
    have hE_eig := isWeakRadialEigenSol_fluxGluedEigenfun hn (by omega) hR hp hpn q hτ0 hτR
      hmono hφ₀_eig hφ_eig fun k ↦ (hd_left k).ne'
    have hE_ne := fluxGluedEigenfun_ne_zero (by omega) (by omega) hτ0 hτR hmono (φ₀ := φ₀) φ
      (ballGroundState_ne_zero hn _ hp hpn _)
    have hE_zeros : ∀ r ∈ Ioo 0 R, radialRep n R (by omega)
        (fluxGluedEigenfun (by omega) (by omega) hτ0 hτR hmono φ₀ φ) r = 0 ↔
        ∃ j : Fin (m - 1), r = τ j := fun r hr ↦ by
      rw [radialRep_fluxGluedEigenfun_eq_zero_iff (by omega) (by omega) hτ0 hτR hmono
        (fun _ h ↦ ballGroundState_pos hn hb hp hpn _ h)
        (fun _ _ h ↦ annulusGroundState_pos _ _ _ h) hd₀ hd_left
        (fun _ ↦ annulusGroundState_deriv_right_neg _ _ _) hr]
      exact exists_congr fun j ↦ by dsimp only [τExt]; rw [nodalPartitionExt_succ]
    exact (nodalVec_eq_of_isWeakRadialEigenSol hn hR hp hpn (by omega)
      hE_ne hE_eig hτ hE_zeros).2.2

/-- **Multi-Node Distance Reduction (`\label{thm:multi-node-matching}`, Eq. (2))**. -/
theorem sInf_norm_sub_sq_nodalVec_eq_iInf_sum {n m : ℕ} {R : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hR : 0 < R) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ)
    {τ : Fin (m - 1) → ℝ} (hτ : τ ∈ admissibleNodalSet R (m - 1)) :
    sInf {r : ℝ | ∃ q : Lp ℝ 2 (radialMeasure n R),
        nodalVec hn hR ENNReal.ofNat_ne_top hpn q m = τ ∧
        r = ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2} =
      ⨅ σ : ℝ, (leftEigMinDist hn (nodalPartitionExt_one_pos (by omega) hR hτ)
          ENNReal.ofNat_ne_top hpn c σ ^ 2 +
        ∑ k : Fin (m - 1), annulusEigMinDist (p := 2) n (nodalPartitionExt_pos (by omega) hR hτ k)
          (nodalPartitionExt_lt (by omega) hR hτ k) c σ ^ 2) := by
  let S : Set ℝ := {r : ℝ | ∃ q : Lp ℝ 2 (radialMeasure n R),
    nodalVec hn hR ENNReal.ofNat_ne_top hpn q m = τ ∧
    r = ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2}
  let DL := fun σ ↦ leftEigMinDist hn (nodalPartitionExt_one_pos (by omega) hR hτ)
    ENNReal.ofNat_ne_top hpn c σ
  let DA := fun k σ ↦ annulusEigMinDist (p := 2) n (nodalPartitionExt_pos (by omega) hR hτ k)
    (nodalPartitionExt_lt (by omega) hR hτ k) c σ
  let F : ℝ → ℝ := fun σ ↦ DL σ ^ 2 + ∑ k : Fin (m - 1), DA k σ ^ 2
  have hF_bdd : BddBelow (Set.range F) := ⟨0, by
    rintro _ ⟨σ, rfl⟩; exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨qL, hqL⟩ := nonempty_leftEigLevelSet (p := 2) hn
      (nodalPartitionExt_one_pos (by omega) hR hτ) ENNReal.ofNat_ne_top hpn 0
    let qA := fun k : Fin (m - 1) ↦ (nonempty_annulusEigLevelSet (p := 2) n
      (nodalPartitionExt_pos (by omega) hR hτ k)
      (nodalPartitionExt_lt (by omega) hR hτ k) 0).choose
    have hqA := fun k ↦ (nonempty_annulusEigLevelSet (p := 2) n
      (nodalPartitionExt_pos (by omega) hR hτ k)
      (nodalPartitionExt_lt (by omega) hR hτ k) 0).choose_spec
    let q := piecewisePot (by omega) hR hτ qL qA
    exact ⟨‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2, q,
      (nodalVec_eq_iff_subintervalFirstEig_eq hn hm hR hpn q hτ).mpr
        ⟨0, by simpa [q] using hqL, fun k ↦ by simpa [q, qA] using hqA k⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun σ ↦ ?_
    obtain ⟨qL, hqL, hDL, _⟩ := exists_leftEigMinDist_attained (p := 2) hn
      (nodalPartitionExt_one_pos (by omega) hR hτ) ENNReal.ofNat_ne_top hpn c σ
    let qA := fun k : Fin (m - 1) ↦ (exists_annulusEigMinDist_attained (p := 2) n
      (nodalPartitionExt_pos (by omega) hR hτ k) (nodalPartitionExt_lt (by omega) hR hτ k)
      ENNReal.one_lt_two ENNReal.ofNat_ne_top c σ).choose
    have hqA := fun k ↦ (exists_annulusEigMinDist_attained (p := 2) n
      (nodalPartitionExt_pos (by omega) hR hτ k) (nodalPartitionExt_lt (by omega) hR hτ k)
      ENNReal.one_lt_two ENNReal.ofNat_ne_top c σ).choose_spec
    let q := piecewisePot (by omega) hR hτ qL qA
    have hq_mem := (nodalVec_eq_iff_subintervalFirstEig_eq hn hm hR hpn q hτ).mpr
      ⟨σ, by simpa [q] using hqL, fun k ↦ by simpa [q, qA] using (hqA k).1⟩
    have hq_norm : ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2 = F σ := by
      dsimp [q, F, DL, DA]; rw [norm_piecewisePot_sub_const_sq, hDL]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [(hqA k).2.1])
    exact (csInf_le hS_bdd ⟨q, hq_mem, rfl⟩).trans_eq hq_norm
  · refine le_csInf hS_ne ?_; rintro _ ⟨q, hq_mem, rfl⟩
    obtain ⟨σ, hL, hA⟩ := (nodalVec_eq_iff_subintervalFirstEig_eq hn hm hR hpn q hτ).mp hq_mem
    refine (ciInf_le hF_bdd σ).trans ?_
    rw [norm_sub_const_sq_eq_sum_radialRestrict (by omega) hR hτ q c]
    exact add_le_add
      (pow_le_pow_left₀ (leftEigMinDist_nonneg _ _ _ _ _ _)
        (leftEigMinDist_le hn _ ENNReal.ofNat_ne_top hpn hL) 2)
      (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀
        (annulusEigMinDist_nonneg _ _ _ _ _) (annulusEigMinDist_le _ _ (hA k)) 2)

/-! ### 4. Single-Node Spectral Matching -/

private lemma radialFirstEig_congr_b {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₁R : b₁ ≤ R) (hb₂R : b₂ ≤ R) (h : b₁ = b₂) :
    radialFirstEig hn hb₁ hp hpn (radialRestrictMeasure hb₁R q) =
      radialFirstEig hn hb₂ hp hpn (radialRestrictMeasure hb₂R q) := by subst h; rfl

private lemma annulusFirstEig_congr_ab {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (radialMeasure n R)) {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hb₁R : b₁ ≤ R) (hb₂R : b₂ ≤ R) (ha : a₁ = a₂)
    (hb : b₁ = b₂) :
    annulusFirstEig ha₁ hab₁ (radialRestrictLp ha₁.le hb₁R q) =
      annulusFirstEig ha₂ hab₂ (radialRestrictLp ha₂.le hb₂R q) := by subst ha; subst hb; rfl

private lemma leftEigMinDist_congr_b {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (h : b₁ = b₂)
    (c τ : ℝ) :
    leftEigMinDist hn hb₁ hp hpn c τ = leftEigMinDist hn hb₂ hp hpn c τ := by subst h; rfl

private lemma annulusEigMinDist_congr_ab (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (ha : a₁ = a₂)
    (hb : b₁ = b₂) (c τ : ℝ) :
    annulusEigMinDist n (p := p) ha₁ hab₁ c τ = annulusEigMinDist n (p := p) ha₂ hab₂ c τ := by
  subst ha; subst hb; rfl

/-- **Single-Node Spectral Matching Equivalence (`\label{prop:spectral-matching}`, Eq. (3))**. -/
theorem nodalRadius_two_eq_iff_principalEigs_eq {n : ℕ} {T R : ℝ} (hn : 2 ≤ n) (hT0 : 0 < T)
    (hTR : T < R) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (q : Lp ℝ 2 (radialMeasure n R)) :
    nodalRadius hn (hT0.trans hTR) ENNReal.ofNat_ne_top hpn q 2 ⟨0, Nat.zero_lt_one⟩ = T ↔
      radialFirstEig hn hT0 ENNReal.ofNat_ne_top hpn (radialRestrictMeasure hTR.le q) =
        annulusFirstEig hT0 hTR (radialRestrictLp hT0.le le_rfl q) := by
  let τ : Fin (2 - 1) → ℝ := fun _ ↦ T
  have hτ : τ ∈ admissibleNodalSet R (2 - 1) :=
    mem_admissibleNodalSet_iff.mpr ⟨fun i j hij ↦ by omega, fun _ ↦ ⟨hT0, hTR⟩⟩
  have hvec : nodalRadius hn (hT0.trans hTR) ENNReal.ofNat_ne_top hpn q 2 ⟨0, Nat.zero_lt_one⟩ =
      T ↔ nodalVec hn (hT0.trans hTR) ENNReal.ofNat_ne_top hpn q 2 = τ := by
    rw [nodalRadius_apply]
    exact ⟨fun h ↦ funext fun j ↦ by rw [Fin.eq_zero j]; exact h,
      fun h ↦ congrFun h ⟨0, Nat.zero_lt_one⟩⟩
  rw [hvec, nodalVec_eq_iff_subintervalFirstEig_eq hn le_rfl (hT0.trans hTR) hpn q hτ]
  have hL := radialFirstEig_congr_b hn ENNReal.ofNat_ne_top hpn q
    (nodalPartitionExt_one_pos (by omega) (hT0.trans hTR) hτ) hT0
    (nodalPartitionExt_le_R (by omega) (hT0.trans hTR) hτ ⟨1, by omega⟩) hTR.le
    (nodalPartitionExt_succ R τ ⟨0, Nat.zero_lt_one⟩)
  have hR' := annulusFirstEig_congr_ab q
    (nodalPartitionExt_pos (by omega) (hT0.trans hTR) hτ ⟨0, Nat.zero_lt_one⟩) hT0
    (nodalPartitionExt_lt (by omega) (hT0.trans hTR) hτ ⟨0, Nat.zero_lt_one⟩) hTR
    (nodalPartitionExt_le_R (by omega) (hT0.trans hTR) hτ ⟨2, by omega⟩) le_rfl
    (nodalPartitionExt_succ R τ ⟨0, Nat.zero_lt_one⟩) (nodalPartitionExt_last R (by omega) τ)
  rw [hL]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h1.trans (hR'.symm.trans (h2 ⟨0, Nat.zero_lt_one⟩)).symm,
    fun h ↦ ⟨_, rfl, fun k ↦ by rw [Fin.eq_zero k, hR', h]⟩⟩

/-- Spectral matching functional `M_T(τ) = D_L(τ; T)^2 + D_R(τ; T)^2` for constant `c`. -/
def matchingFunctional {n : ℕ} (hn : 2 ≤ n) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ)
    {T R : ℝ} (hT0 : 0 < T) (hTR : T < R) (τ : ℝ) : ℝ :=
  leftEigMinDist hn hT0 ENNReal.ofNat_ne_top hpn c τ ^ 2 +
    annulusEigMinDist (p := 2) n hT0 hTR c τ ^ 2

theorem matchingFunctional_def {n : ℕ} (hn : 2 ≤ n) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal)
    (c : ℝ) {T R : ℝ} (hT0 : 0 < T) (hTR : T < R) (τ : ℝ) :
    matchingFunctional hn hpn c hT0 hTR τ =
      leftEigMinDist hn hT0 ENNReal.ofNat_ne_top hpn c τ ^ 2 +
        annulusEigMinDist (p := 2) n hT0 hTR c τ ^ 2 := by rw [matchingFunctional]

theorem matchingFunctional_nonneg {n : ℕ} (hn : 2 ≤ n) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal)
    (c : ℝ) {T R : ℝ} (hT0 : 0 < T) (hTR : T < R) (τ : ℝ) :
    0 ≤ matchingFunctional hn hpn c hT0 hTR τ := by
  rw [matchingFunctional_def]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Single-Node Distance Reduction (`\label{prop:spectral-matching}`, Eq. (4))**. -/
theorem sInf_norm_sub_sq_nodalRadius_two_eq {n : ℕ} {T R : ℝ} (hn : 2 ≤ n) (hT0 : 0 < T)
    (hTR : T < R) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) :
    sInf {r : ℝ | ∃ q : Lp ℝ 2 (radialMeasure n R),
        nodalRadius hn (hT0.trans hTR) ENNReal.ofNat_ne_top hpn q 2 ⟨0, Nat.zero_lt_one⟩ = T ∧
        r = ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2} =
      ⨅ τ : ℝ, matchingFunctional hn hpn c hT0 hTR τ := by
  let τ : Fin (2 - 1) → ℝ := fun _ ↦ T
  have hτ : τ ∈ admissibleNodalSet R (2 - 1) :=
    mem_admissibleNodalSet_iff.mpr ⟨fun i j hij ↦ by omega, fun _ ↦ ⟨hT0, hTR⟩⟩
  have hset : {r : ℝ | ∃ q : Lp ℝ 2 (radialMeasure n R),
      nodalRadius hn (hT0.trans hTR) ENNReal.ofNat_ne_top hpn q 2 ⟨0, Nat.zero_lt_one⟩ = T ∧
      r = ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2} =
      {r : ℝ | ∃ q : Lp ℝ 2 (radialMeasure n R),
        nodalVec hn (hT0.trans hTR) ENNReal.ofNat_ne_top hpn q 2 = τ ∧
        r = ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2} := by
    ext r; refine exists_congr fun q ↦ and_congr_left fun _ ↦ ?_; rw [nodalRadius_apply]
    exact ⟨fun h ↦ funext fun j ↦ by rw [Fin.eq_zero j]; exact h,
      fun h ↦ congrFun h ⟨0, Nat.zero_lt_one⟩⟩
  rw [hset, sInf_norm_sub_sq_nodalVec_eq_iInf_sum hn le_rfl (hT0.trans hTR) hpn c hτ]
  refine iInf_congr fun _ ↦ ?_
  rw [Fin.sum_univ_one, matchingFunctional_def,
    leftEigMinDist_congr_b hn ENNReal.ofNat_ne_top hpn _ hT0
      (nodalPartitionExt_succ R τ ⟨0, Nat.zero_lt_one⟩),
    annulusEigMinDist_congr_ab (p := 2) n _ hT0 _ hTR
      (nodalPartitionExt_succ R τ ⟨0, Nat.zero_lt_one⟩) (nodalPartitionExt_last R (by omega) τ)]

/-! ### 5. Matching Criterion and Strict Matching -/

/-- Level set of potentials `q ∈ L^2_w(0, R)` with `T_{1,2}(q) = T`. -/
def nodalTwoLevelSet {n : ℕ} (hn : 2 ≤ n) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal)
    {T R : ℝ} (hT0 : 0 < T) (hTR : T < R) : Set (Lp ℝ 2 (radialMeasure n R)) :=
  {q | nodalRadius hn (hT0.trans hTR) ENNReal.ofNat_ne_top hpn q 2 ⟨0, Nat.zero_lt_one⟩ = T}

theorem nodalTwoLevelSet_def {n : ℕ} (hn : 2 ≤ n) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal)
    {T R : ℝ} (hT0 : 0 < T) (hTR : T < R) :
    nodalTwoLevelSet hn hpn hT0 hTR = {q : Lp ℝ 2 (radialMeasure n R) |
      nodalRadius hn (hT0.trans hTR) ENNReal.ofNat_ne_top hpn q 2 ⟨0, Nat.zero_lt_one⟩ = T} := by
  rw [nodalTwoLevelSet]

@[simp] theorem mem_nodalTwoLevelSet_iff {n : ℕ} (hn : 2 ≤ n)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) {T R : ℝ} (hT0 : 0 < T) (hTR : T < R)
    {q : Lp ℝ 2 (radialMeasure n R)} :
    q ∈ nodalTwoLevelSet hn hpn hT0 hTR ↔
      nodalRadius hn (hT0.trans hTR) ENNReal.ofNat_ne_top hpn q 2 ⟨0, Nat.zero_lt_one⟩ = T := by
  rw [nodalTwoLevelSet_def]; rfl

theorem isMinOn_norm_iff_sq {E : Type*} [NormedAddCommGroup E] (q₀ : E) (S : Set E) {q : E} :
    IsMinOn (fun x ↦ ‖x - q₀‖) S q ↔ IsMinOn (fun x ↦ ‖x - q₀‖ ^ 2) S q :=
  ⟨fun h _ hx ↦ pow_le_pow_left₀ (norm_nonneg _) (h hx) 2,
    fun h _ hx ↦ le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (h hx)⟩

theorem isMinOn_nodalTwoLevelSet_iff {n : ℕ} {T R : ℝ} (hn : 2 ≤ n) (hT0 : 0 < T)
    (hTR : T < R) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ)
    {q : Lp ℝ 2 (radialMeasure n R)} (hq : q ∈ nodalTwoLevelSet hn hpn hT0 hTR) :
    let τ := radialFirstEig hn hT0 ENNReal.ofNat_ne_top hpn (radialRestrictMeasure hTR.le q)
    IsMinOn (fun x ↦ ‖x - Lp.const 2 (radialMeasure n R) c‖) (nodalTwoLevelSet hn hpn hT0 hTR) q ↔
      IsMinOn (matchingFunctional hn hpn c hT0 hTR) Set.univ τ ∧
      IsMinOn (fun x ↦ ‖x - Lp.const 2 (radialMeasure n T) c‖)
        (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ) (radialRestrictMeasure hTR.le q) ∧
      IsMinOn (fun x ↦ ‖x - Lp.const 2 (radialMeasureOn n T R) c‖)
        (annulusEigLevelSet (p := 2) n hT0 hTR τ) (radialRestrictLp hT0.le le_rfl q) := by
  intro τ; let qL := radialRestrictMeasure hTR.le q; let qR := radialRestrictLp hT0.le le_rfl q
  let M := matchingFunctional hn hpn c hT0 hTR
  have hτ_eq : annulusFirstEig hT0 hTR qR = τ :=
    ((nodalRadius_two_eq_iff_principalEigs_eq hn hT0 hTR hpn q).mp
      ((mem_nodalTwoLevelSet_iff hn hpn hT0 hTR).mp hq)).symm
  have hDL_le := leftEigMinDist_le hn hT0 ENNReal.ofNat_ne_top hpn (c := c) (q := qL) (τ := τ)
    ((mem_leftEigLevelSet_iff hn hT0 ENNReal.ofNat_ne_top hpn).mpr rfl)
  have hDR_le := annulusEigMinDist_le hT0 hTR (c := c) (q := qR) (τ := τ)
    ((mem_annulusEigLevelSet_iff hT0 hTR).mpr hτ_eq)
  have hM_le : M τ ≤ ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2 := by
    rw [show M τ = _ from matchingFunctional_def hn hpn c hT0 hTR τ,
      norm_sub_const_sq_eq_two_split hT0 hTR q c]
    exact add_le_add (pow_le_pow_left₀ (leftEigMinDist_nonneg _ _ _ _ _ _) hDL_le 2)
      (pow_le_pow_left₀ (annulusEigMinDist_nonneg _ _ _ _ _) hDR_le 2)
  have hsInf := sInf_norm_sub_sq_nodalRadius_two_eq hn hT0 hTR hpn c
  have hM_bdd : BddBelow (Set.range M) :=
    ⟨0, by rintro _ ⟨σ, rfl⟩; exact matchingFunctional_nonneg _ _ _ _ _ σ⟩
  constructor
  · intro hmin
    have hq_sq_le : ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2 ≤ ⨅ σ : ℝ, M σ := by
      rw [← hsInf]; refine le_csInf ⟨‖q - Lp.const 2 _ c‖ ^ 2, q, hq, rfl⟩ ?_
      rintro _ ⟨q', hq', rfl⟩; exact (isMinOn_norm_iff_sq (Lp.const 2 _ c) _).mp hmin hq'
    have hM_eq : M τ = ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2 :=
      le_antisymm hM_le (hq_sq_le.trans (ciInf_le hM_bdd τ))
    have hsq_eq : leftEigMinDist hn hT0 ENNReal.ofNat_ne_top hpn c τ ^ 2 =
        ‖qL - Lp.const 2 (radialMeasure n T) c‖ ^ 2 ∧
        annulusEigMinDist (p := 2) n hT0 hTR c τ ^ 2 =
        ‖qR - Lp.const 2 (radialMeasureOn n T R) c‖ ^ 2 := by
      have hM' := hM_eq
      rw [show M τ = _ from matchingFunctional_def hn hpn c hT0 hTR τ,
        norm_sub_const_sq_eq_two_split hT0 hTR q c] at hM'
      have h1 := pow_le_pow_left₀ (leftEigMinDist_nonneg _ _ _ _ _ _) hDL_le 2
      have h2 := pow_le_pow_left₀ (annulusEigMinDist_nonneg _ _ _ _ _) hDR_le 2
      exact ⟨by linarith, by linarith⟩
    refine ⟨fun σ _ ↦ hM_eq.trans_le (hq_sq_le.trans (ciInf_le hM_bdd σ)),
      (isMinOn_norm_iff_sq (Lp.const 2 _ c) _).mpr fun y hy ↦ ?_,
      (isMinOn_norm_iff_sq (Lp.const 2 _ c) _).mpr fun y hy ↦ ?_⟩
    · change ‖qL - Lp.const 2 _ c‖ ^ 2 ≤ ‖y - Lp.const 2 _ c‖ ^ 2; rw [← hsq_eq.1]
      exact pow_le_pow_left₀ (leftEigMinDist_nonneg _ _ _ _ _ _) (leftEigMinDist_le _ _ _ _ hy) 2
    · change ‖qR - Lp.const 2 _ c‖ ^ 2 ≤ ‖y - Lp.const 2 _ c‖ ^ 2; rw [← hsq_eq.2]
      exact pow_le_pow_left₀ (annulusEigMinDist_nonneg _ _ _ _ _) (annulusEigMinDist_le _ _ hy) 2
  · rintro ⟨hM_min, hL_min, hR_min⟩; rw [isMinOn_norm_iff_sq]; intro q' hq'
    have hL_eq : ‖qL - Lp.const 2 (radialMeasure n T) c‖ =
        leftEigMinDist hn hT0 ENNReal.ofNat_ne_top hpn c τ :=
      le_antisymm (le_csInf ((nonempty_leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ).image _)
        fun _ ⟨_, _, hr⟩ ↦ hr ▸ hL_min ‹_›) hDL_le
    have hR_eq : ‖qR - Lp.const 2 (radialMeasureOn n T R) c‖ =
        annulusEigMinDist (p := 2) n hT0 hTR c τ :=
      le_antisymm (le_csInf ((nonempty_annulusEigLevelSet n hT0 hTR τ).image _)
        fun _ ⟨_, _, hr⟩ ↦ hr ▸ hR_min ‹_›) hDR_le
    have hq_le_inf : ‖q - Lp.const 2 (radialMeasure n R) c‖ ^ 2 ≤ ⨅ σ : ℝ, M σ := by
      rw [norm_sub_const_sq_eq_two_split hT0 hTR q c, hL_eq, hR_eq, ← matchingFunctional_def]
      exact le_ciInf fun σ ↦ hM_min (Set.mem_univ σ)
    rw [← hsInf] at hq_le_inf
    exact hq_le_inf.trans (csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩ ⟨q', hq', rfl⟩)

theorem isMinOn_twoPiecePot_of_one_sided {n : ℕ} {T R : ℝ} (hn : 2 ≤ n) (hT0 : 0 < T)
    (hTR : T < R) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) {τ : ℝ}
    (hM : IsMinOn (matchingFunctional hn hpn c hT0 hTR) Set.univ τ)
    {qL : Lp ℝ 2 (radialMeasure n T)} {qR : Lp ℝ 2 (radialMeasureOn n T R)}
    (hqL : qL ∈ leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ)
    (hqL_min : IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
      (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ) qL)
    (hqR : qR ∈ annulusEigLevelSet (p := 2) n hT0 hTR τ)
    (hqR_min : IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
      (annulusEigLevelSet (p := 2) n hT0 hTR τ) qR) :
    twoPiecePot hT0 hTR qL qR ∈ nodalTwoLevelSet hn hpn hT0 hTR ∧
      IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n R) c‖)
        (nodalTwoLevelSet hn hpn hT0 hTR) (twoPiecePot hT0 hTR qL qR) := by
  have hmem : twoPiecePot hT0 hTR qL qR ∈ nodalTwoLevelSet hn hpn hT0 hTR := by
    rw [mem_nodalTwoLevelSet_iff, nodalRadius_two_eq_iff_principalEigs_eq hn hT0 hTR,
      radialRestrictMeasure_twoPiecePot, radialRestrictLp_twoPiecePot]
    exact ((mem_leftEigLevelSet_iff hn hT0 ENNReal.ofNat_ne_top hpn).mp hqL).trans
      ((mem_annulusEigLevelSet_iff hT0 hTR).mp hqR).symm
  refine ⟨hmem, (isMinOn_nodalTwoLevelSet_iff hn hT0 hTR hpn c hmem).mpr ?_⟩
  rw [radialRestrictMeasure_twoPiecePot, radialRestrictLp_twoPiecePot,
    (mem_leftEigLevelSet_iff hn hT0 ENNReal.ofNat_ne_top hpn).mp hqL]
  exact ⟨hM, hqL_min, hqR_min⟩

/-- **Matching Criterion — Uniqueness (`\label{cor:matching-criterion}`, Part 1)**. -/
theorem cor_matching_criterion_unique {n : ℕ} {T R : ℝ} (hn : 2 ≤ n) (hT0 : 0 < T)
    (hTR : T < R) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ)
    (hOneSided : ∀ τ : ℝ, IsMinOn (matchingFunctional hn hpn c hT0 hTR) Set.univ τ →
      (∃! qL : Lp ℝ 2 (radialMeasure n T),
        qL ∈ leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ ∧
        IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
          (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ) qL) ∧
      (∃! qR : Lp ℝ 2 (radialMeasureOn n T R),
        qR ∈ annulusEigLevelSet (p := 2) n hT0 hTR τ ∧
        IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
          (annulusEigLevelSet (p := 2) n hT0 hTR τ) qR))
    (hM_uniq : ∃! τ : ℝ, IsMinOn (matchingFunctional hn hpn c hT0 hTR) Set.univ τ) :
    ∃! q : Lp ℝ 2 (radialMeasure n R), q ∈ nodalTwoLevelSet hn hpn hT0 hTR ∧
      IsMinOn (fun x ↦ ‖x - Lp.const 2 (radialMeasure n R) c‖)
        (nodalTwoLevelSet hn hpn hT0 hTR) q := by
  obtain ⟨τ₀, hτ₀_min, hτ₀_uniq⟩ := hM_uniq
  obtain ⟨⟨qL₀, ⟨hqL₀_mem, hqL₀_min⟩, hqL₀_uniq⟩, ⟨qR₀, ⟨hqR₀_mem, hqR₀_min⟩, hqR₀_uniq⟩⟩ :=
    hOneSided τ₀ hτ₀_min
  refine ⟨twoPiecePot hT0 hTR qL₀ qR₀, isMinOn_twoPiecePot_of_one_sided hn hT0 hTR hpn c
    hτ₀_min hqL₀_mem hqL₀_min hqR₀_mem hqR₀_min, fun q ⟨hq_mem, hq_min⟩ ↦ ?_⟩
  obtain ⟨hM_q, hL_q, hR_q⟩ := (isMinOn_nodalTwoLevelSet_iff hn hT0 hTR hpn c hq_mem).mp hq_min
  have hτ_eq : radialFirstEig hn hT0 ENNReal.ofNat_ne_top hpn (radialRestrictMeasure hTR.le q) =
      τ₀ := hτ₀_uniq _ hM_q
  have hqL_eq : radialRestrictMeasure hTR.le q = qL₀ :=
    hqL₀_uniq _ ⟨(mem_leftEigLevelSet_iff hn hT0 ENNReal.ofNat_ne_top hpn).mpr hτ_eq,
      by rwa [← hτ_eq]⟩
  have hqR_eq : radialRestrictLp hT0.le le_rfl q = qR₀ := by
    refine hqR₀_uniq _ ⟨?_, by rwa [← hτ_eq]⟩
    rw [mem_annulusEigLevelSet_iff,
      ← (nodalRadius_two_eq_iff_principalEigs_eq hn hT0 hTR hpn q).mp
        ((mem_nodalTwoLevelSet_iff hn hpn hT0 hTR).mp hq_mem), hτ_eq]
  rw [← twoPiecePot_radialRestrict hT0 hTR q, hqL_eq, hqR_eq]

/-- **Matching Criterion — Multiplicity (`\label{cor:matching-criterion}`, Part 2)**. -/
theorem cor_matching_criterion_multiplicity {n : ℕ} {T R : ℝ} (hn : 2 ≤ n) (hT0 : 0 < T)
    (hTR : T < R) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ)
    (hmult :
      (∃ τ₀ τ₁ : ℝ, τ₀ ≠ τ₁ ∧
        IsMinOn (matchingFunctional hn hpn c hT0 hTR) Set.univ τ₀ ∧
        IsMinOn (matchingFunctional hn hpn c hT0 hTR) Set.univ τ₁) ∨
      (∃ τ : ℝ, IsMinOn (matchingFunctional hn hpn c hT0 hTR) Set.univ τ ∧
        ((∃ qL₁ qL₂ : Lp ℝ 2 (radialMeasure n T), qL₁ ≠ qL₂ ∧
            qL₁ ∈ leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ ∧
            IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
              (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ) qL₁ ∧
            qL₂ ∈ leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ ∧
            IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
              (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ) qL₂) ∨
         (∃ qR₁ qR₂ : Lp ℝ 2 (radialMeasureOn n T R), qR₁ ≠ qR₂ ∧
            qR₁ ∈ annulusEigLevelSet (p := 2) n hT0 hTR τ ∧
            IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
              (annulusEigLevelSet (p := 2) n hT0 hTR τ) qR₁ ∧
            qR₂ ∈ annulusEigLevelSet (p := 2) n hT0 hTR τ ∧
            IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
              (annulusEigLevelSet (p := 2) n hT0 hTR τ) qR₂)))) :
    ∃ q₁ q₂ : Lp ℝ 2 (radialMeasure n R), q₁ ≠ q₂ ∧ q₁ ∈ nodalTwoLevelSet hn hpn hT0 hTR ∧
      IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n R) c‖)
        (nodalTwoLevelSet hn hpn hT0 hTR) q₁ ∧ q₂ ∈ nodalTwoLevelSet hn hpn hT0 hTR ∧
      IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n R) c‖)
        (nodalTwoLevelSet hn hpn hT0 hTR) q₂ := by
  rcases hmult with ⟨τ₀, τ₁, hne, hM₀, hM₁⟩ | ⟨τ, hM, hLR⟩
  · obtain ⟨_, ⟨qL₀, hL₀, -, hL₀_min⟩, _, ⟨qR₀, hR₀, -, hR₀_min⟩⟩ :=
      lem_one_sided_extremals hn hT0 hTR hpn c τ₀
    obtain ⟨_, ⟨qL₁, hL₁, -, hL₁_min⟩, _, ⟨qR₁, hR₁, -, hR₁_min⟩⟩ :=
      lem_one_sided_extremals hn hT0 hTR hpn c τ₁
    obtain ⟨hm₀, hmin₀⟩ :=
      isMinOn_twoPiecePot_of_one_sided hn hT0 hTR hpn c hM₀ hL₀ hL₀_min hR₀ hR₀_min
    obtain ⟨hm₁, hmin₁⟩ :=
      isMinOn_twoPiecePot_of_one_sided hn hT0 hTR hpn c hM₁ hL₁ hL₁_min hR₁ hR₁_min
    refine ⟨twoPiecePot hT0 hTR qL₀ qR₀, twoPiecePot hT0 hTR qL₁ qR₁, fun heq ↦ ?_,
      hm₀, hmin₀, hm₁, hmin₁⟩
    exact hne (((mem_leftEigLevelSet_iff hn hT0 ENNReal.ofNat_ne_top hpn).mp hL₀).symm.trans
      ((congrArg (radialFirstEig hn hT0 ENNReal.ofNat_ne_top hpn)
        (twoPiecePot_inj hT0 hTR heq).1).trans
        ((mem_leftEigLevelSet_iff hn hT0 ENNReal.ofNat_ne_top hpn).mp hL₁)))
  · rcases hLR with ⟨qL₁, qL₂, hne, hL₁, hL₁_min, hL₂, hL₂_min⟩ |
        ⟨qR₁, qR₂, hne, hR₁, hR₁_min, hR₂, hR₂_min⟩
    · obtain ⟨_, -, _, ⟨qR, hR, -, hR_min⟩⟩ := lem_one_sided_extremals hn hT0 hTR hpn c τ
      obtain ⟨hm₁, hmin₁⟩ :=
        isMinOn_twoPiecePot_of_one_sided hn hT0 hTR hpn c hM hL₁ hL₁_min hR hR_min
      obtain ⟨hm₂, hmin₂⟩ :=
        isMinOn_twoPiecePot_of_one_sided hn hT0 hTR hpn c hM hL₂ hL₂_min hR hR_min
      exact ⟨twoPiecePot hT0 hTR qL₁ qR, twoPiecePot hT0 hTR qL₂ qR,
        fun heq ↦ hne (twoPiecePot_inj hT0 hTR heq).1, hm₁, hmin₁, hm₂, hmin₂⟩
    · obtain ⟨_, ⟨qL, hL, -, hL_min⟩, _⟩ := lem_one_sided_extremals hn hT0 hTR hpn c τ
      obtain ⟨hm₁, hmin₁⟩ :=
        isMinOn_twoPiecePot_of_one_sided hn hT0 hTR hpn c hM hL hL_min hR₁ hR₁_min
      obtain ⟨hm₂, hmin₂⟩ :=
        isMinOn_twoPiecePot_of_one_sided hn hT0 hTR hpn c hM hL hL_min hR₂ hR₂_min
      exact ⟨twoPiecePot hT0 hTR qL qR₁, twoPiecePot hT0 hTR qL qR₂,
        fun heq ↦ hne (twoPiecePot_inj hT0 hTR heq).2, hm₁, hmin₁, hm₂, hmin₂⟩

/-- **Second-order strict local minimum**: `C^2` at `τ₀` with `f'(τ₀) = 0 < f''(τ₀)` gives an open
convex neighborhood `U₀ ∈ 𝓝 τ₀` where `f τ₀ < f τ` for all `τ ∈ U₀ \ {τ₀}`. -/
theorem strictMinOn_near_of_contDiffAt_two {f : ℝ → ℝ} {τ₀ : ℝ} (hf : ContDiffAt ℝ 2 f τ₀)
    (hf1 : deriv f τ₀ = 0) (hf2 : 0 < deriv (deriv f) τ₀) :
    ∃ U₀ ∈ 𝓝 τ₀, IsOpen U₀ ∧ Convex ℝ U₀ ∧ ∀ τ ∈ U₀, τ ≠ τ₀ → f τ₀ < f τ := by
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  let s := Metric.ball τ₀ δ; let d₂ := deriv (deriv f) τ₀
  let g : ℝ → ℝ := fun τ ↦ f τ - (1 / 2 : ℝ) * d₂ * (τ - τ₀) ^ 2
  let g' : ℝ → ℝ := fun τ ↦ deriv f τ - d₂ * (τ - τ₀)
  have hderiv_diff : DifferentiableAt ℝ (deriv f) τ₀ := by
    rw [show deriv f = fun τ ↦ fderiv ℝ f τ 1 from
      funext fun τ ↦ by rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
    exact ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hg_deriv : ∀ τ ∈ s, HasDerivWithinAt g (g' τ) s τ := fun τ hτ ↦
    (((hBall (mem_ball_iff_norm.mp hτ |>.trans_eq (by simp))).differentiableAt
      (by simp)).hasDerivAt.sub
      ((((hasDerivAt_id τ).sub_const τ₀).pow 2 |>.const_mul ((1 / 2 : ℝ) * d₂)).congr_deriv
        (by dsimp only [id]; ring))).hasDerivWithinAt
  have hg'_deriv : HasDerivAt g' 0 τ₀ :=
    (hderiv_diff.hasDerivAt.sub
      (by simpa using ((hasDerivAt_id τ₀).sub_const τ₀).const_mul d₂)).congr_deriv (sub_self d₂)
  have hg'_o : g' =o[𝓝[s] τ₀] fun τ ↦ (τ - τ₀) ^ 1 := by
    have ho := hg'_deriv.isLittleO
    have hg'0 : g' τ₀ = 0 := by simp [g', hf1]
    simp only [hg'0, sub_zero, smul_zero] at ho
    simpa only [pow_one] using ho.mono nhdsWithin_le_nhds
  have hg_o := (convex_ball τ₀ δ).isLittleO_pow_succ_real (Metric.mem_ball_self hδ) hg_deriv hg'_o
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds τ₀ hδ)] at hg_o
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hg_o) (show (0 : ℝ) < (1 / 4 : ℝ) * d₂ by positivity))
  refine ⟨Metric.ball τ₀ δ₁, Metric.ball_mem_nhds τ₀ hδ₁, Metric.isOpen_ball,
    convex_ball τ₀ δ₁, fun τ hτ hne ↦ ?_⟩
  have hb := hB₁ hτ; simp only [show g τ₀ = f τ₀ by simp [g], Real.norm_eq_abs, norm_pow] at hb
  rw [show (1 + 1 : ℕ) = 2 from rfl, sq_abs] at hb
  have hlow := (neg_le_abs (g τ - f τ₀)).trans hb; dsimp [g] at hlow
  linarith [mul_pos (show (0 : ℝ) < (1 / 4 : ℝ) * d₂ by positivity)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]

theorem strictMinOn_near_of_contDiffAt_two_subset {f : ℝ → ℝ} {τ₀ : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 τ₀) (hf : ContDiffAt ℝ 2 f τ₀) (hf1 : deriv f τ₀ = 0)
    (hf2 : 0 < deriv (deriv f) τ₀) :
    ∃ U₀ ⊆ U, U₀ ∈ 𝓝 τ₀ ∧ IsOpen U₀ ∧ Convex ℝ U₀ ∧ ∀ τ ∈ U₀, τ ≠ τ₀ → f τ₀ < f τ := by
  obtain ⟨U₁, hU₁, _, _, hmin₁⟩ := strictMinOn_near_of_contDiffAt_two hf hf1 hf2
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem hU hU₁)
  refine ⟨Metric.ball τ₀ δ, fun τ hτ ↦ (hBall hτ).1, Metric.ball_mem_nhds τ₀ hδ,
    Metric.isOpen_ball, convex_ball τ₀ δ, fun τ hτ hne ↦ hmin₁ τ (hBall hτ).2 hne⟩

/-- **Strict Matching — Uniqueness (`\label{cor:strict-matching}`, Part 1)**. -/
theorem cor_strict_matching_unique {n : ℕ} {T R : ℝ} (hn : 2 ≤ n) (hT0 : 0 < T) (hTR : T < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ) {τ₀ : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 τ₀)
    (hOneSided : ∀ τ ∈ U,
      (∃! qL : Lp ℝ 2 (radialMeasure n T),
        qL ∈ leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ ∧
        IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n T) c‖)
          (leftEigLevelSet hn hT0 ENNReal.ofNat_ne_top hpn τ) qL) ∧
      (∃! qR : Lp ℝ 2 (radialMeasureOn n T R), qR ∈ annulusEigLevelSet (p := 2) n hT0 hTR τ ∧
        IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasureOn n T R) c‖)
          (annulusEigLevelSet (p := 2) n hT0 hTR τ) qR))
    (hcd : ContDiffAt ℝ 2 (matchingFunctional hn hpn c hT0 hTR) τ₀)
    (hd1 : deriv (matchingFunctional hn hpn c hT0 hTR) τ₀ = 0)
    (hd2 : 0 < deriv (deriv (matchingFunctional hn hpn c hT0 hTR)) τ₀) :
    ∃ U₀ ⊆ U, U₀ ∈ 𝓝 τ₀ ∧ IsOpen U₀ ∧ Convex ℝ U₀ ∧
      (∀ τ ∈ U₀, τ ≠ τ₀ →
        matchingFunctional hn hpn c hT0 hTR τ₀ < matchingFunctional hn hpn c hT0 hTR τ) ∧
      ((∀ τ ∉ U₀,
          matchingFunctional hn hpn c hT0 hTR τ₀ < matchingFunctional hn hpn c hT0 hTR τ) →
        ∃! q : Lp ℝ 2 (radialMeasure n R), q ∈ nodalTwoLevelSet hn hpn hT0 hTR ∧
          IsMinOn (fun x ↦ ‖x - Lp.const 2 (radialMeasure n R) c‖)
            (nodalTwoLevelSet hn hpn hT0 hTR) q) := by
  obtain ⟨U₀, hU₀_sub, hU₀_mem, hU₀_open, hU₀_conv, hU₀_min⟩ :=
    strictMinOn_near_of_contDiffAt_two_subset hU hcd hd1 hd2
  refine ⟨U₀, hU₀_sub, hU₀_mem, hU₀_open, hU₀_conv, hU₀_min, fun hOut ↦ ?_⟩
  have hstrict : ∀ τ : ℝ, τ ≠ τ₀ →
      matchingFunctional hn hpn c hT0 hTR τ₀ < matchingFunctional hn hpn c hT0 hTR τ :=
    fun τ hne ↦ by by_cases hτ : τ ∈ U₀ <;> [exact hU₀_min τ hτ hne; exact hOut τ hτ]
  have hτ_uniq : ∀ τ : ℝ, IsMinOn (matchingFunctional hn hpn c hT0 hTR) Set.univ τ → τ = τ₀ :=
    fun τ hτ ↦ by_contra fun hne ↦ not_lt_of_ge (hτ (Set.mem_univ τ₀)) (hstrict τ hne)
  have hM₀ : IsMinOn (matchingFunctional hn hpn c hT0 hTR) Set.univ τ₀ := fun τ _ ↦ by
    rcases eq_or_ne τ τ₀ with rfl | hne <;> [exact le_rfl; exact (hstrict τ hne).le]
  refine cor_matching_criterion_unique hn hT0 hTR hpn c (fun τ hτ ↦ ?_) ⟨τ₀, hM₀, hτ_uniq⟩
  rw [hτ_uniq τ hτ]; exact hOneSided τ₀ (mem_of_mem_nhds hU)

/-- **Strict Matching — Multiplicity (`\label{cor:strict-matching}`, Part 2)**. -/
theorem cor_strict_matching_multiplicity {n : ℕ} {T R : ℝ} (hn : 2 ≤ n) (hT0 : 0 < T)
    (hTR : T < R) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (c : ℝ)
    {τ₀ τ₁ : ℝ} (hne : τ₀ ≠ τ₁) {U₀ U₁ : Set ℝ} (hU₀ : U₀ ∈ 𝓝 τ₀) (hU₁ : U₁ ∈ 𝓝 τ₁)
    (hdisj : Disjoint U₀ U₁)
    (hcd₀ : ContDiffAt ℝ 2 (matchingFunctional hn hpn c hT0 hTR) τ₀)
    (hd1₀ : deriv (matchingFunctional hn hpn c hT0 hTR) τ₀ = 0)
    (hd2₀ : 0 < deriv (deriv (matchingFunctional hn hpn c hT0 hTR)) τ₀)
    (hcd₁ : ContDiffAt ℝ 2 (matchingFunctional hn hpn c hT0 hTR) τ₁)
    (hd1₁ : deriv (matchingFunctional hn hpn c hT0 hTR) τ₁ = 0)
    (hd2₁ : 0 < deriv (deriv (matchingFunctional hn hpn c hT0 hTR)) τ₁)
    (heq : matchingFunctional hn hpn c hT0 hTR τ₀ =
      matchingFunctional hn hpn c hT0 hTR τ₁) :
    ∃ U₀' ⊆ U₀, ∃ U₁' ⊆ U₁, U₀' ∈ 𝓝 τ₀ ∧ U₁' ∈ 𝓝 τ₁ ∧ IsOpen U₀' ∧ IsOpen U₁' ∧
      Convex ℝ U₀' ∧ Convex ℝ U₁' ∧ Disjoint U₀' U₁' ∧
      (∀ τ ∈ U₀', τ ≠ τ₀ →
        matchingFunctional hn hpn c hT0 hTR τ₀ < matchingFunctional hn hpn c hT0 hTR τ) ∧
      (∀ τ ∈ U₁', τ ≠ τ₁ →
        matchingFunctional hn hpn c hT0 hTR τ₁ < matchingFunctional hn hpn c hT0 hTR τ) ∧
      ((∀ τ ∉ U₀' ∪ U₁',
          matchingFunctional hn hpn c hT0 hTR τ₀ ≤ matchingFunctional hn hpn c hT0 hTR τ) →
        ∃ q₁ q₂ : Lp ℝ 2 (radialMeasure n R), q₁ ≠ q₂ ∧ q₁ ∈ nodalTwoLevelSet hn hpn hT0 hTR ∧
          IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n R) c‖)
            (nodalTwoLevelSet hn hpn hT0 hTR) q₁ ∧ q₂ ∈ nodalTwoLevelSet hn hpn hT0 hTR ∧
          IsMinOn (fun q ↦ ‖q - Lp.const 2 (radialMeasure n R) c‖)
            (nodalTwoLevelSet hn hpn hT0 hTR) q₂) := by
  obtain ⟨U₀', hU₀'_sub, hU₀'_mem, hU₀'_open, hU₀'_conv, hU₀'_min⟩ :=
    strictMinOn_near_of_contDiffAt_two_subset hU₀ hcd₀ hd1₀ hd2₀
  obtain ⟨U₁', hU₁'_sub, hU₁'_mem, hU₁'_open, hU₁'_conv, hU₁'_min⟩ :=
    strictMinOn_near_of_contDiffAt_two_subset hU₁ hcd₁ hd1₁ hd2₁
  refine ⟨U₀', hU₀'_sub, U₁', hU₁'_sub, hU₀'_mem, hU₁'_mem, hU₀'_open, hU₁'_open, hU₀'_conv,
    hU₁'_conv, hdisj.mono hU₀'_sub hU₁'_sub, hU₀'_min, hU₁'_min, fun hOut ↦ ?_⟩
  have hM₀ : IsMinOn (matchingFunctional hn hpn c hT0 hTR) Set.univ τ₀ := fun τ _ ↦ by
    by_cases h0 : τ ∈ U₀'
    · rcases eq_or_ne τ τ₀ with rfl | hne0 <;> [exact le_rfl; exact (hU₀'_min τ h0 hne0).le]
    · by_cases h1 : τ ∈ U₁'
      · rw [heq]; rcases eq_or_ne τ τ₁ with rfl | hne1 <;>
          [exact le_rfl; exact (hU₁'_min τ h1 hne1).le]
      · exact hOut τ fun h ↦ h.elim h0 h1
  exact cor_matching_criterion_multiplicity hn hT0 hTR hpn c
    (Or.inl ⟨τ₀, τ₁, hne, hM₀, fun τ hτ ↦ heq.symm.trans_le (hM₀ hτ)⟩)

/-- **Joint Non-Vacuity Witness** (`n = 3, R = 1, c = 0, p = 2`) at `T₀ = T_{1,2}(0)`. -/
theorem exists_spectralMatching_witness :
    ∃ (T₀ τ₀ : ℝ) (hT0 : 0 < T₀) (hTR : T₀ < (1 : ℝ)),
      let hpn : ((3 : ℕ) : ℝ) / 2 < (2 : ℝ≥0∞).toReal := by norm_num
      matchingFunctional (n := 3) (R := 1) (by omega) hpn 0 hT0 hTR τ₀ = 0 ∧
      (∀ τ : ℝ, τ ≠ τ₀ → 0 < matchingFunctional (n := 3) (R := 1) (by omega) hpn 0 hT0 hTR τ) ∧
      (∃! q : Lp ℝ 2 (radialMeasure 3 1), q ∈ nodalTwoLevelSet (by omega) hpn hT0 hTR ∧
        IsMinOn (fun x ↦ ‖x - Lp.const 2 (radialMeasure 3 1) 0‖)
          (nodalTwoLevelSet (by omega) hpn hT0 hTR) q) := by
  have hpn : ((3 : ℕ) : ℝ) / 2 < (2 : ℝ≥0∞).toReal := by norm_num
  let q₀ : Lp ℝ 2 (radialMeasure 3 1) := 0
  let T₀ := nodalRadius (n := 3) (R := 1) (by omega) one_pos ENNReal.ofNat_ne_top hpn q₀ 2
    ⟨0, Nat.zero_lt_one⟩
  have hT₀_mem : T₀ ∈ Ioo 0 1 :=
    nodalRadius_mem_Ioo (by omega) one_pos ENNReal.ofNat_ne_top hpn q₀ 2 ⟨0, Nat.zero_lt_one⟩
  let hT0 := hT₀_mem.1; let hTR := hT₀_mem.2
  let τ₀ := radialFirstEig (n := 3) (by omega) hT0 ENNReal.ofNat_ne_top hpn
    (radialRestrictMeasure hTR.le q₀)
  have hτ₀_R : annulusFirstEig (n := 3) hT0 hTR (radialRestrictLp hT0.le le_rfl q₀) = τ₀ :=
    ((nodalRadius_two_eq_iff_principalEigs_eq (by omega) hT0 hTR hpn q₀).mp rfl).symm
  have hcL : Lp.const 2 (radialMeasure 3 T₀) (0 : ℝ) = 0 := map_zero (Lp.const 2 _)
  have hcR : Lp.const 2 (radialMeasureOn 3 T₀ 1) (0 : ℝ) = 0 := map_zero (Lp.const 2 _)
  have hDL0 : leftEigMinDist (n := 3) (by omega) hT0 ENNReal.ofNat_ne_top hpn 0 τ₀ = 0 := by
    refine le_antisymm ?_ (leftEigMinDist_nonneg _ _ _ _ _ _)
    have hmem : (0 : Lp ℝ 2 (radialMeasure 3 T₀)) ∈
        leftEigLevelSet (by omega) hT0 ENNReal.ofNat_ne_top hpn τ₀ := by
      rw [mem_leftEigLevelSet_iff]; simp [τ₀, q₀]
    simpa [hcL] using leftEigMinDist_le (by omega) hT0 ENNReal.ofNat_ne_top hpn (c := 0) hmem
  have hDR0 : annulusEigMinDist (p := 2) 3 hT0 hTR 0 τ₀ = 0 := by
    refine le_antisymm ?_ (annulusEigMinDist_nonneg _ _ _ _ _)
    have hmem : (0 : Lp ℝ 2 (radialMeasureOn 3 T₀ 1)) ∈
        annulusEigLevelSet (p := 2) 3 hT0 hTR τ₀ := by
      rw [mem_annulusEigLevelSet_iff]; simpa [q₀] using hτ₀_R
    simpa [hcR] using annulusEigMinDist_le hT0 hTR (c := 0) hmem
  have hM0 : matchingFunctional (n := 3) (R := 1) (by omega) hpn 0 hT0 hTR τ₀ = 0 := by
    rw [matchingFunctional_def, hDL0, hDR0]; norm_num
  have hM_pos : ∀ τ : ℝ, τ ≠ τ₀ →
      0 < matchingFunctional (n := 3) (R := 1) (by omega) hpn 0 hT0 hTR τ := fun τ hne ↦ by
    refine lt_of_le_of_ne (matchingFunctional_nonneg _ _ _ _ _ _) fun h0 ↦ hne ?_
    have h0' := h0.symm; rw [matchingFunctional_def] at h0'
    have hDL : leftEigMinDist (n := 3) (by omega) hT0 ENNReal.ofNat_ne_top hpn 0 τ = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (leftEigMinDist (n := 3) (by omega) hT0
        ENNReal.ofNat_ne_top hpn 0 τ), sq_nonneg (annulusEigMinDist (p := 2) 3 hT0 hTR 0 τ)])
    obtain ⟨qL, hqL, hnorm, _⟩ := exists_leftEigMinDist_attained (n := 3) (by omega) hT0
      ENNReal.ofNat_ne_top hpn 0 τ
    rw [hDL, hcL, sub_zero, norm_eq_zero] at hnorm; rw [mem_leftEigLevelSet_iff, hnorm] at hqL
    simp [τ₀, q₀, hqL]
  have huniq : ∃! q : Lp ℝ 2 (radialMeasure 3 1), q ∈ nodalTwoLevelSet (by omega) hpn hT0 hTR ∧
      IsMinOn (fun x ↦ ‖x - Lp.const 2 (radialMeasure 3 1) 0‖)
        (nodalTwoLevelSet (by omega) hpn hT0 hTR) q := by
    have hc : Lp.const 2 (radialMeasure 3 1) (0 : ℝ) = 0 := map_zero (Lp.const 2 _)
    refine ⟨0, ⟨(mem_nodalTwoLevelSet_iff (by omega) hpn hT0 hTR).mpr rfl, fun x _ ↦ by simp⟩,
      fun q ⟨_, hq_min⟩ ↦ ?_⟩
    simpa [q₀, hc] using hq_min ((mem_nodalTwoLevelSet_iff (by omega) hpn hT0 hTR).mpr rfl)
  exact ⟨T₀, τ₀, hT0, hTR, hM0, hM_pos, huniq⟩

end Papers.arxiv_2609_16481

end
