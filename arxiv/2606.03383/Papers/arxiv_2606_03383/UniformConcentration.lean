module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2606_03383.Assumptions
public import Papers.arxiv_2606_03383.MeasurableSelection
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Interval Convex Bodies, Hoeffding's Inequality, and Empirical Concentration (Section 5.1 & B.4)

Formalizes the interval domain geometry and concentration inequalities of Section 5.1
(`SUBSEC:academicProblem`) and Appendix B.4 (`app:sec5:proofs`) of Kaiser–Sutter
(`arXiv:2606.03383v2`):

1. One-dimensional interval convex bodies `intervalBody`, exact Hausdorff distance
   $d_H([a, b], [c, d]) = \max\{|a - c|, |b - d|\}$, Borel measurability, finite convex hull
   characterization, and sharp set strong convexity of $[a, b]$.
2. Repaired Hoeffding inequality (`THM:hoeffdingInequality`, fixing the missing square in the
   denominator of `EQ:hoeffdingInequality`) and stretched-exponential tail integral bounds.
3. Empirical mean and variance concentration (`LEM:empiricalMeanConstant`,
   `LEM:empiricalVarianceConstant`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped Topology Pointwise ENNReal NNReal RealInnerProductSpace

section IntervalConvexBody

/-- Closed real interval $[a, b] \subseteq \mathbb{R}$ ($a \le b$) bundled as a `ConvexBody ℝ`. -/
def intervalBody (lo hi : ℝ) (h : lo ≤ hi) : ConvexBody ℝ where
  carrier := Set.Icc lo hi
  convex' := convex_Icc lo hi
  isCompact' := isCompact_Icc
  nonempty' := Set.nonempty_Icc.mpr h

/-- Underlying set of `intervalBody lo hi h` is `Set.Icc lo hi`. -/
@[simp]
theorem coe_intervalBody (lo hi : ℝ) (h : lo ≤ hi) :
    (intervalBody lo hi h : Set ℝ) = Set.Icc lo hi := by rfl

/-- Membership characterization for `intervalBody`. -/
@[simp]
theorem mem_intervalBody_iff {lo hi : ℝ} {h : lo ≤ hi} {x : ℝ} :
    x ∈ intervalBody lo hi h ↔ lo ≤ x ∧ x ≤ hi := by rfl

/-- Every interval convex body $[a, b]$ equals the closed ball
$\mathbb{B}\!\left(\frac{a + b}{2}, \frac{b - a}{2}\right)$. -/
theorem intervalBody_eq_closedBall (lo hi : ℝ) (h : lo ≤ hi) :
    intervalBody lo hi h =
      ConvexBody.closedBall ((lo + hi) / 2) _ (by linarith : (0 : ℝ) ≤ (hi - lo) / 2) := by
  ext x
  simp only [coe_intervalBody, ConvexBody.coe_closedBall, Set.mem_Icc, Metric.mem_closedBall,
    Real.dist_eq, abs_le]
  constructor <;> intro hx <;> constructor <;> linarith

/-- Exact diameter of `intervalBody lo hi h` is `hi - lo`. -/
theorem diam_intervalBody (lo hi : ℝ) (h : lo ≤ hi) :
    Metric.diam (intervalBody lo hi h : Set ℝ) = hi - lo := by
  rw [coe_intervalBody]
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr h) fun x hx y hy ↦ ?_
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · have hle := Metric.dist_le_diam_of_mem isCompact_Icc.isBounded (Set.right_mem_Icc.mpr h)
      (Set.left_mem_Icc.mpr h)
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)] at hle

/-- Pointwise distance from $x \in [a, b]$ to $[c, d]$ is bounded by
$\max\{|a - c|, |b - d|\}$. -/
private lemma infDist_Icc_le_max {a b c d x : ℝ} (hcd : c ≤ d) (hx : x ∈ Set.Icc a b) :
    Metric.infDist x (Set.Icc c d) ≤ max |a - c| |b - d| := by
  by_cases hxc : x < c
  · calc Metric.infDist x (Set.Icc c d) ≤ dist x c :=
          Metric.infDist_le_dist_of_mem (Set.left_mem_Icc.mpr hcd)
      _ = c - x := by rw [Real.dist_eq, abs_of_neg (by linarith)]; ring
      _ ≤ |a - c| := by linarith [hx.1, neg_le_abs (a - c)]
      _ ≤ max |a - c| |b - d| := le_max_left _ _
  · by_cases hdx : d < x
    · calc Metric.infDist x (Set.Icc c d) ≤ dist x d :=
            Metric.infDist_le_dist_of_mem (Set.right_mem_Icc.mpr hcd)
        _ = x - d := by rw [Real.dist_eq, abs_of_pos (by linarith)]
        _ ≤ |b - d| := by linarith [hx.2, le_abs_self (b - d)]
        _ ≤ max |a - c| |b - d| := le_max_right _ _
    · rw [Metric.infDist_zero_of_mem (Set.mem_Icc.mpr ⟨not_lt.mp hxc, not_lt.mp hdx⟩)]
      positivity

/-- Exact 1D Hausdorff distance between two closed intervals:
$d_H([a, b], [c, d]) = \max\{|a - c|, |b - d|\}$. -/
theorem dist_intervalBody (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    dist (intervalBody a b hab) (intervalBody c d hcd) = max |a - c| |b - d| := by
  rw [← hausdorffDist_convexBody_eq_dist, coe_intervalBody, coe_intervalBody]
  have hab_ne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  have hcd_ne : (Set.Icc c d).Nonempty := Set.nonempty_Icc.mpr hcd
  have hed : Metric.hausdorffEDist (Set.Icc a b) (Set.Icc c d) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hab_ne hcd_ne
      isCompact_Icc.isBounded isCompact_Icc.isBounded
  have hed' : Metric.hausdorffEDist (Set.Icc c d) (Set.Icc a b) ≠ ⊤ := by
    rwa [Metric.hausdorffEDist_comm]
  apply le_antisymm
  · refine Metric.hausdorffDist_le_of_infDist (by positivity)
      (fun x hx ↦ infDist_Icc_le_max hcd hx) (fun y hy ↦ ?_)
    simpa [abs_sub_comm] using infDist_Icc_le_max hab hy
  · have h_ca : c - a ≤ Metric.hausdorffDist (Set.Icc a b) (Set.Icc c d) :=
      ((Metric.le_infDist hcd_ne).mpr fun y hy ↦ by
        rw [Real.dist_eq]; linarith [hy.1, neg_le_abs (a - y)]).trans
        (Metric.infDist_le_hausdorffDist_of_mem (Set.left_mem_Icc.mpr hab) hed)
    have h_ac : a - c ≤ Metric.hausdorffDist (Set.Icc a b) (Set.Icc c d) := by
      rw [Metric.hausdorffDist_comm]
      exact ((Metric.le_infDist hab_ne).mpr fun x hx ↦ by
        rw [Real.dist_eq]; linarith [hx.1, neg_le_abs (c - x)]).trans
        (Metric.infDist_le_hausdorffDist_of_mem (Set.left_mem_Icc.mpr hcd) hed')
    have h_bd : b - d ≤ Metric.hausdorffDist (Set.Icc a b) (Set.Icc c d) :=
      ((Metric.le_infDist hcd_ne).mpr fun y hy ↦ by
        rw [Real.dist_eq]; linarith [hy.2, le_abs_self (b - y)]).trans
        (Metric.infDist_le_hausdorffDist_of_mem (Set.right_mem_Icc.mpr hab) hed)
    have h_db : d - b ≤ Metric.hausdorffDist (Set.Icc a b) (Set.Icc c d) := by
      rw [Metric.hausdorffDist_comm]
      exact ((Metric.le_infDist hab_ne).mpr fun x hx ↦ by
        rw [Real.dist_eq]; linarith [hx.2, le_abs_self (d - x)]).trans
        (Metric.infDist_le_hausdorffDist_of_mem (Set.right_mem_Icc.mpr hcd) hed')
    exact max_le (abs_le.mpr ⟨by linarith, h_ac⟩) (abs_le.mpr ⟨by linarith, h_bd⟩)

/-- Isometric embedding of ordered real pairs $\{(a, b) \mid a \le b\}$ into `ConvexBody ℝ`. -/
theorem isometry_intervalBody :
    Isometry (fun p : {p : ℝ × ℝ // p.1 ≤ p.2} ↦ intervalBody p.1.1 p.1.2 p.2) :=
  Isometry.of_dist_eq fun p q ↦ by
    change dist (intervalBody p.1.1 p.1.2 p.2) (intervalBody q.1.1 q.1.2 q.2) = dist p q
    rw [dist_intervalBody, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]

/-- A random interval $[\mathbf{A}(\omega), \mathbf{B}(\omega)]$ with measurable endpoints
$\mathbf{A} \le \mathbf{B}$ is Borel measurable into `ConvexBody ℝ`. -/
theorem measurable_intervalBody {Ω : Type*} [MeasurableSpace Ω]
    {mC : MeasurableSpace (ConvexBody ℝ)} (hB : BorelSpace (ConvexBody ℝ))
    {lo hi : Ω → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (hle : ∀ ω, lo ω ≤ hi ω) :
    Measurable (fun ω ↦ intervalBody (lo ω) (hi ω) (hle ω)) := by
  have := hB
  have hsub : Measurable (fun ω ↦ (⟨(lo ω, hi ω), hle ω⟩ : {p : ℝ × ℝ // p.1 ≤ p.2})) :=
    (hlo.prodMk hhi).subtype_mk
  exact isometry_intervalBody.continuous.measurable.comp hsub

/-- A random interval with measurable endpoints is a weakly measurable correspondence. -/
theorem isWeaklyMeasurable_intervalBody {Ω : Type*} [MeasurableSpace Ω]
    {lo hi : Ω → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (hle : ∀ ω, lo ω ≤ hi ω) :
    IsWeaklyMeasurable (fun ω ↦ (intervalBody (lo ω) (hi ω) (hle ω) : Set ℝ)) := by
  let _ : MeasurableSpace (ConvexBody ℝ) := borel (ConvexBody ℝ)
  have hB : BorelSpace (ConvexBody ℝ) := ⟨rfl⟩
  exact (measurable_convexBody_iff_isWeaklyMeasurable _).mp
    (measurable_intervalBody hB hlo hhi hle)

/-- Convex hull of a nonempty finite family $\{x_1, \dots, x_n\} \subseteq \mathbb{R}$ is the
closed interval $[\min_i x_i, \max_i x_i]$. -/
theorem convexHull_range_eq_Icc {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    convexHull ℝ (Set.range x) =
      Set.Icc (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set lo := Finset.univ.inf' hne x
  set hi := Finset.univ.sup' hne x
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_Icc lo hi)
    rintro _ ⟨i, rfl⟩
    exact ⟨Finset.inf'_le x (Finset.mem_univ i), Finset.le_sup' x (Finset.mem_univ i)⟩
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne x
    obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup' hne x
    have hlo_mem : lo ∈ convexHull ℝ (Set.range x) := subset_convexHull ℝ _ ⟨i₀, hi₀.symm⟩
    have hhi_mem : hi ∈ convexHull ℝ (Set.range x) := subset_convexHull ℝ _ ⟨i₁, hi₁.symm⟩
    intro y hy
    rcases eq_or_lt_of_le (hy.1.trans hy.2) with hEq | hlt
    · rwa [show y = lo by linarith [hy.1, hy.2, hEq]]
    · set t := (y - lo) / (hi - lo)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hlt).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hy.2])
      have hy_comb : (1 - t) • lo + t • hi = y := by
        simp only [smul_eq_mul, t]
        have hne0 : hi - lo ≠ 0 := (sub_pos.mpr hlt).ne'
        field_simp; ring
      rw [← hy_comb]
      exact (convex_convexHull ℝ (Set.range x)) hlo_mem hhi_mem (sub_nonneg.mpr ht1) ht0
        (sub_add_cancel 1 t)

/-- Sharp set strong convexity of $[a, b] \subseteq \mathbb{R}$ ($a < b$):
$[a, b]$ is $\frac{2}{b - a}$-strongly convex in the sense of `DEF:stronglyConvexSet`.
(Note: Section 5.1 states $\alpha = 4/(b - a)$, which exceeds the sharp constant $2/(b - a)$
of the ball $\mathbb{B}((a+b)/2, (b-a)/2)$ under `DEF:stronglyConvexSet`.) -/
theorem isStronglyConvexSet_Icc {a b : ℝ} (hab : a < b) :
    IsStronglyConvexSet (2 / (b - a)) (Set.Icc a b) := by
  rw [isStronglyConvexSet_iff]
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨div_pos two_pos hba, fun x hx y hy l hl z hz ↦ ?_⟩
  simp only [Real.norm_eq_abs, smul_eq_mul] at hz ⊢
  have hterm : |l * (1 - l) * (2 / (b - a) / 2) * |x - y| ^ 2 * z| =
      l * (1 - l) * ((x - y) ^ 2 / (b - a)) := by
    have hl1 : 0 ≤ 1 - l := sub_nonneg.mpr hl.2
    rw [abs_mul, hz, mul_one, abs_of_nonneg (by have := hl.1; positivity), sq_abs]
    field_simp
  have hxy_le : |x - y| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hsq_le : (x - y) ^ 2 / (b - a) ≤ |x - y| := by
    rw [div_le_iff₀ hba, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left hxy_le (abs_nonneg _)
  have hmul : l * (1 - l) * ((x - y) ^ 2 / (b - a)) ≤ l * (1 - l) * |x - y| :=
    mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hl.1 (sub_nonneg.mpr hl.2))
  have habs := abs_le.mp (le_of_eq hterm)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hmul
    have h1 : l * (1 - l) * (y - x) ≤ (1 - l) * (y - x) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sub_nonneg.mpr hl.2) hl.2)
        (sub_nonneg.mpr hxy)
    have h2 : l * (1 - l) * (y - x) ≤ l * (y - x) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hl.1 (by linarith [hl.1]))
        (sub_nonneg.mpr hxy)
    exact ⟨by nlinarith [hx.1, hy.1, hl.1, hl.2, h1, hmul, habs.1],
      by nlinarith [hx.2, hy.2, hl.1, hl.2, h2, hmul, habs.2]⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hmul
    have h1 : l * (1 - l) * (x - y) ≤ l * (x - y) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hl.1 (by linarith [hl.1]))
        (sub_nonneg.mpr hyx)
    have h2 : l * (1 - l) * (x - y) ≤ (1 - l) * (x - y) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sub_nonneg.mpr hl.2) hl.2)
        (sub_nonneg.mpr hyx)
    exact ⟨by nlinarith [hx.1, hy.1, hl.1, hl.2, h1, hmul, habs.1],
      by nlinarith [hx.2, hy.2, hl.1, hl.2, h2, hmul, habs.2]⟩

end IntervalConvexBody

section HoeffdingAndIntegralBound

/-- Complement-to-probability conversion without requiring measurability of `A`. -/
theorem ofReal_one_sub_le_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} {β : ℝ} (hβ0 : 0 ≤ β)
    (hcompl : P Aᶜ ≤ ENNReal.ofReal β) :
    ENNReal.ofReal (1 - β) ≤ P A := by
  rw [ENNReal.ofReal_sub 1 hβ0, ENNReal.ofReal_one, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
    _ = P (A ∪ Aᶜ) := by rw [Set.union_compl_self]
    _ ≤ P A + P Aᶜ := measure_union_le A Aᶜ
    _ ≤ P A + ENNReal.ofReal β := by gcongr

/-- Step-size dominance: $(n + 1)^{-r} \le \lambda_n^r$ for all $n \in \mathbb{N}$ and $r \ge 0$
(Section 5.1, L1986). -/
theorem nat_add_one_rpow_neg_le_fwStepSize_rpow (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((n + 1 : ℕ) : ℝ) ^ (-r) ≤ (fwStepSize n) ^ r := by
  rw [Real.rpow_neg (Nat.cast_nonneg (n + 1)), ← Real.inv_rpow (Nat.cast_nonneg (n + 1)),
    fwStepSize_eq]
  refine Real.rpow_le_rpow (by positivity) ?_ hr
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast; linarith

/-- `THM:hoeffdingInequality` (repaired one-sided Hoeffding inequality, fixing the missing square
in the denominator of `EQ:hoeffdingInequality`). -/
theorem hoeffdingInequality_oneSided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → ℝ} {a b : Fin n → ℝ}
    (hindep : iIndepFun Y P) (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 ≤ t)
    (hpos : 0 < ∑ i, (b i - a i) ^ 2) :
    P {ω | t ≤ (∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P} ≤
      ENNReal.ofReal (Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)) := by
  let Z : Fin n → Ω → ℝ := fun i ω ↦ Y i ω - ∫ ω', Y i ω' ∂P
  let c : Fin n → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun i x ↦ x - ∫ ω', Y i ω' ∂P) (fun _ ↦ measurable_id.sub measurable_const)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep
    (fun i (_ : i ∈ Finset.univ) ↦ hasSubgaussianMGF_of_mem_Icc (hmeas i) (hbound i)) ht
  have hsum_eq : ∀ ω, (∑ i : Fin n, Z i ω) = (∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P :=
    fun ω ↦ Finset.sum_sub_distrib _ _
  have hc_sum : 2 * ((∑ i : Fin n, c i : ℝ≥0) : ℝ) = (∑ i : Fin n, (b i - a i) ^ 2) / 2 := by
    rw [NNReal.coe_sum]
    have hci : ∀ i : Fin n, (c i : ℝ) = (b i - a i) ^ 2 / 4 := fun i ↦ by
      simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs]
      rw [div_pow, sq_abs]; norm_num
    simp_rw [hci, ← Finset.sum_div]; ring
  have hexp_eq : -t ^ 2 / (2 * ((∑ i : Fin n, c i : ℝ≥0) : ℝ)) =
      -2 * t ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2 := by
    rw [hc_sum]; have hne : ∑ i : Fin n, (b i - a i) ^ 2 ≠ 0 := hpos.ne'; field_simp
  simp_rw [hsum_eq] at htail
  rw [hexp_eq] at htail
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal htail

/-- `THM:hoeffdingInequality` (repaired two-sided Hoeffding inequality): for independent bounded
random variables $Y_i \in [a_i, b_i]$ a.s.,
$\mathbb{P}\!\left[\left|\sum_i Y_i - \sum_i \mathbb{E}[Y_i]\right| \ge t\right]
\le 2 \exp\!\left(-2 t^2 / \sum_i (b_i - a_i)^2\right)$. -/
theorem hoeffdingInequality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → ℝ} {a b : Fin n → ℝ}
    (hindep : iIndepFun Y P) (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 ≤ t)
    (hpos : 0 < ∑ i, (b i - a i) ^ 2) :
    P {ω | t ≤ |(∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)) := by
  have hup := hoeffdingInequality_oneSided hindep hmeas hbound ht hpos
  have hneg_sum : ∑ i : Fin n, (-a i - -b i) ^ 2 = ∑ i : Fin n, (b i - a i) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlow := hoeffdingInequality_oneSided (hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg)
    (fun i ↦ (hmeas i).neg)
    (fun i ↦ by filter_upwards [hbound i] with ω hω; exact ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩)
    ht (by rwa [hneg_sum])
  rw [hneg_sum] at hlow
  have hlow_set : {ω | t ≤ -((∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P)} =
      {ω | t ≤ (∑ i, -Y i ω) - ∑ i, ∫ ω', -Y i ω' ∂P} := by
    ext ω; simp only [Set.mem_ofPred_eq, integral_neg, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  have hsub : {ω | t ≤ |(∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P|} ⊆
      {ω | t ≤ (∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P} ∪
      {ω | t ≤ -((∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P)} := fun ω hω ↦
    le_abs.mp (Set.mem_ofPred_eq.mp hω)
  calc P {ω | t ≤ |(∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P|}
      ≤ P ({ω | t ≤ (∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P} ∪
            {ω | t ≤ -((∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P)}) := measure_mono hsub
    _ ≤ P {ω | t ≤ (∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P} +
          P {ω | t ≤ -((∑ i, Y i ω) - ∑ i, ∫ ω', Y i ω' ∂P)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)) +
          ENNReal.ofReal (Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)) := by
        rw [hlow_set]; exact add_le_add hup hlow
    _ = ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]

/-- Empirical mean estimator $\mathbf{E}_n(\mathbf{Y}) = \frac{1}{n} \sum_{i=1}^n \mathbf{Y}_i$
from `\eqref{EQ:empiricalEstimators}`. -/
def empiricalMean {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Y i.1 ω

/-- Unfolding lemma for `empiricalMean`. -/
theorem empiricalMean_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalMean Y n ω = (n : ℝ)⁻¹ * ∑ i : Fin n, Y i.1 ω := by rfl

/-- Empirical variance estimator
$\mathbf{V}_n(\mathbf{Y}) = \frac{1}{n} \sum_{i=1}^n (\mathbf{Y}_i - \mathbf{E}_n(\mathbf{Y}))^2$
from `\eqref{EQ:empiricalEstimators}`. -/
def empiricalVariance {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i.1 ω - empiricalMean Y n ω) ^ 2

/-- Unfolding lemma for `empiricalVariance`. -/
theorem empiricalVariance_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalVariance Y n ω =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i.1 ω - empiricalMean Y n ω) ^ 2 := by rfl

/-- `empiricalVariance` is always nonnegative. -/
theorem empiricalVariance_nonneg {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ empiricalVariance Y n ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Measurability of `empiricalMean`. -/
theorem measurable_empiricalMean {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (n : ℕ) : Measurable (empiricalMean Y n) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hY i.1)

/-- Measurability of `empiricalVariance`. -/
theorem measurable_empiricalVariance {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (n : ℕ) : Measurable (empiricalVariance Y n) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    ((hY i.1).sub (measurable_empiricalMean hY n)).pow_const 2)

/-- Algebraic variance bias identity (Appendix B.4, L3426–3430):
$\mathbf{V}_n(\mathbf{Y}) - \mathbf{E}_n((\mathbf{Y} - \mu)^2) =
-(\mathbf{E}_n(\mathbf{Y}) - \mu)^2$. -/
theorem empiricalVariance_sub_empiricalMean_sq {Ω : Type*} (Y : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (μ : ℝ) (ω : Ω) :
    empiricalVariance Y n ω - empiricalMean (fun k ω' ↦ (Y k ω' - μ) ^ 2) n ω =
      -(empiricalMean Y n ω - μ) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [empiricalVariance_def, empiricalMean_def]
  set m := (n : ℝ)⁻¹ * ∑ i : Fin n, Y i.1 ω
  have hsumY : ∑ i : Fin n, Y i.1 ω = (n : ℝ) * m := by simp only [m]; field_simp
  have hdiff : ∀ i : Fin n, (Y i.1 ω - m) ^ 2 - (Y i.1 ω - μ) ^ 2 =
      (m ^ 2 - μ ^ 2) - 2 * (m - μ) * Y i.1 ω := fun _ ↦ by ring
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hsumY]
  field_simp; ring

/-- Hoeffding tail bound for the empirical mean of independent bounded random variables with
common mean $\mu$ (Appendix B.4, L3369). -/
theorem hoeffding_empiricalMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b μ : ℝ} (hab : a < b)
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P)
    (hbound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc a b)
    (hmean : ∀ k, ∫ ω, Y k ω ∂P = μ) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    P {ω | ε ≤ |empiricalMean Y n ω - μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * ε ^ 2 / (b - a) ^ 2) * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hsum_pos : 0 < ∑ _i : Fin n, (b - a) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; positivity
  have hhoeff := hoeffdingInequality (a := fun _ ↦ a) (b := fun _ ↦ b)
    (hindep.precomp Fin.val_injective) (fun i ↦ hmeas i.1) (fun i ↦ hbound i.1)
    (mul_nonneg hn_pos.le hε) hsum_pos
  have hset : {ω | ε ≤ |empiricalMean Y n ω - μ|} =
      {ω | (n : ℝ) * ε ≤ |(∑ i : Fin n, Y i.1 ω) - ∑ i : Fin n, ∫ ω', Y i.1 ω' ∂P|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empiricalMean_def, hmean, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (n : ℝ) * |(n : ℝ)⁻¹ * (∑ i : Fin n, Y i.1 ω) - μ| =
        |(∑ i : Fin n, Y i.1 ω) - (n : ℝ) * μ| := by
      conv_lhs => lhs; rw [← abs_of_pos hn_pos]
      rw [← abs_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [← hmul]
    exact (mul_le_mul_iff_right₀ hn_pos).symm
  have hexp : -2 * ((n : ℝ) * ε) ^ 2 / (∑ _i : Fin n, (b - a) ^ 2) =
      -(2 * ε ^ 2 / (b - a) ^ 2) * (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne1 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hne2 : (b - a) ^ 2 ≠ 0 := (sq_pos_of_pos hba_pos).ne'
    field_simp
  rw [hset, ← hexp]
  exact hhoeff

/-- Integral comparison (`EQ:boundInfiniteSum`, L3387): for $C > 0$ and $s > 0$,
$\sum_{n=1}^\infty \exp(-C n^s) \le C^{-1/s} \frac{\Gamma(1/s)}{s}$. -/
theorem tsum_exp_neg_mul_rpow_le {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    ∑' n : ℕ, Real.exp (-C * ((n + 1 : ℕ) : ℝ) ^ s) ≤
      C ^ (-1 / s) * (Real.Gamma (1 / s) / s) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-C * x ^ s)
  have hanti : AntitoneOn g (Set.Ici 0) := fun x hx y _ hxy ↦
    Real.exp_le_exp.mpr (by nlinarith [Real.rpow_le_rpow hx hxy hs.le])
  have hint_eq : ∫ x in Set.Ioi (0 : ℝ), g x = C ^ (-1 / s) * Real.Gamma (1 / s + 1) :=
    integral_exp_neg_mul_rpow hs hC
  have hint : IntegrableOn g (Set.Ioi 0) := by
    by_contra hni
    have hpos : 0 < C ^ (-1 / s) * Real.Gamma (1 / s + 1) :=
      mul_pos (Real.rpow_pos_of_pos hC _) (Real.Gamma_pos_of_pos (by positivity))
    linarith [integral_undef hni, hint_eq, hpos]
  have hle := hanti.tsum_add_one_le_integral hint fun _ _ ↦ (Real.exp_pos _).le
  rw [hint_eq, Real.Gamma_add_one (one_div_ne_zero hs.ne')] at hle
  simpa only [g, one_div_mul_eq_div] using hle

/-- Reusable union-bound + integral-test step for stretched-exponential tails (used in both
`LEM:empiricalMeanConstant` and `PRO:convexHullApproximationQuality`). -/
theorem measure_iUnion_of_exp_rpow_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Set Ω} {C s β : ℝ} (hC : 0 < C) (hs : 0 < s)
    (hβ : 0 < β)
    (htail : ∀ k : ℕ, P (E k) ≤ ENNReal.ofReal (2 * Real.exp (-C * ((k + 1 : ℕ) : ℝ) ^ s)))
    (hC_ge : (2 * Real.Gamma (1 / s) / (s * β)) ^ s ≤ C) :
    P (⋃ k : ℕ, E k) ≤ ENNReal.ofReal β := by
  let f : ℕ → ℝ := fun k ↦ Real.exp (-C * ((k + 1 : ℕ) : ℝ) ^ s)
  have hanti : AntitoneOn (fun x : ℝ ↦ Real.exp (-C * x ^ s)) (Set.Ici 0) := fun x hx y _ hxy ↦
    Real.exp_le_exp.mpr (by nlinarith [Real.rpow_le_rpow hx hxy hs.le])
  have hint_eq : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-C * x ^ s) =
      C ^ (-1 / s) * Real.Gamma (1 / s + 1) := integral_exp_neg_mul_rpow hs hC
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-C * x ^ s)) (Set.Ioi 0) := by
    by_contra hni
    have hpos : 0 < C ^ (-1 / s) * Real.Gamma (1 / s + 1) :=
      mul_pos (Real.rpow_pos_of_pos hC _) (Real.Gamma_pos_of_pos (by positivity))
    linarith [integral_undef hni, hint_eq, hpos]
  have hsum_f : Summable (fun k : ℕ ↦ 2 * f k) :=
    ((summable_nat_add_iff 1).mpr
      (hanti.summable_of_integrableOn_Ioi_zero hint fun _ _ ↦ (Real.exp_pos _).le)).mul_left 2
  have hGpos : 0 < Real.Gamma (1 / s) := Real.Gamma_pos_of_pos (by positivity)
  have hC_inv : C ^ (-1 / s) ≤ s * β / (2 * Real.Gamma (1 / s)) := by
    have hApos : 0 < 2 * Real.Gamma (1 / s) / (s * β) := by positivity
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hApos s) hC_ge
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hs.le)
    rw [← Real.rpow_mul hApos.le, mul_div_cancel₀ (-1 : ℝ) hs.ne', Real.rpow_neg_one,
      inv_div] at hpow
    exact hpow
  have hreal_le : 2 * (∑' k : ℕ, f k) ≤ β := by
    calc 2 * (∑' k : ℕ, f k)
        ≤ 2 * (C ^ (-1 / s) * (Real.Gamma (1 / s) / s)) := by
          gcongr; exact tsum_exp_neg_mul_rpow_le hC hs
      _ ≤ 2 * ((s * β / (2 * Real.Gamma (1 / s))) * (Real.Gamma (1 / s) / s)) := by gcongr
      _ = β := by field_simp
  calc P (⋃ k : ℕ, E k)
      ≤ ∑' k : ℕ, P (E k) := measure_iUnion_le E
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * f k) := tsum_le_tsum htail
    _ = ENNReal.ofReal (∑' k : ℕ, 2 * f k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_f).symm
    _ = ENNReal.ofReal (2 * ∑' k : ℕ, f k) := by rw [tsum_mul_left]
    _ ≤ ENNReal.ofReal β := ENNReal.ofReal_le_ofReal hreal_le

end HoeffdingAndIntegralBound

section EmpiricalMeanAndVarianceConcentration

/-- Explicit constant $c = (b - a) \left(\frac{\Gamma(1/s)}{s \beta}\right)^{s/2}$ ($s = 1 - 2r$)
from `LEM:empiricalMeanConstant` (Appendix B.4, L3363). -/
def empiricalMeanConst (a b r β : ℝ) : ℝ :=
  (b - a) * (Real.Gamma (1 / (1 - 2 * r)) / ((1 - 2 * r) * β)) ^ ((1 - 2 * r) / 2)

/-- Unfolding lemma for `empiricalMeanConst`. -/
theorem empiricalMeanConst_def (a b r β : ℝ) :
    empiricalMeanConst a b r β =
      (b - a) * (Real.Gamma (1 / (1 - 2 * r)) / ((1 - 2 * r) * β)) ^ ((1 - 2 * r) / 2) := by rfl

/-- Positivity of `empiricalMeanConst`. -/
theorem empiricalMeanConst_pos {a b r β : ℝ} (hab : a < b) (hr : r < 1 / 2) (hβ : 0 < β) :
    0 < empiricalMeanConst a b r β := by
  have hs : 0 < 1 - 2 * r := by linarith
  have hG : 0 < Real.Gamma (1 / (1 - 2 * r)) := Real.Gamma_pos_of_pos (by positivity)
  rw [empiricalMeanConst_def]
  exact mul_pos (sub_pos.mpr hab) (Real.rpow_pos_of_pos (by positivity) _)

/-- Complement tail bound underlying `LEM:empiricalMeanConstant`. -/
theorem empiricalMeanConstant_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b μ r β : ℝ} (hab : a < b)
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P)
    (hbound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc a b)
    (hmean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hr : r ∈ Set.Ico (0 : ℝ) (1 / 2)) (hβ : 0 < β) :
    P {ω | ∀ n : ℕ, 1 ≤ n →
        |empiricalMean Y n ω - μ| ≤ empiricalMeanConst a b r β * (n : ℝ) ^ (-r)}ᶜ ≤
      ENNReal.ofReal β := by
  set s := 1 - 2 * r
  have hs_pos : 0 < s := by linarith [hr.2]
  have hs_le1 : s ≤ 1 := by linarith [hr.1]
  set c := empiricalMeanConst a b r β
  have hc_pos : 0 < c := empiricalMeanConst_pos hab hr.2 hβ
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  set C := 2 * c ^ 2 / (b - a) ^ 2
  have hC_pos : 0 < C := by positivity
  have hcompl_sub : {ω | ∀ n : ℕ, 1 ≤ n →
        |empiricalMean Y n ω - μ| ≤ c * (n : ℝ) ^ (-r)}ᶜ ⊆
      ⋃ k : ℕ, {ω | c * ((k + 1 : ℕ) : ℝ) ^ (-r) ≤ |empiricalMean Y (k + 1) ω - μ|} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨n, hn1, hgt⟩ := hω
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    exact Set.mem_iUnion.mpr ⟨k, hgt.le⟩
  have htail : ∀ k : ℕ,
      P {ω | c * ((k + 1 : ℕ) : ℝ) ^ (-r) ≤ |empiricalMean Y (k + 1) ω - μ|} ≤
        ENNReal.ofReal (2 * Real.exp (-C * ((k + 1 : ℕ) : ℝ) ^ s)) := fun k ↦ by
    have h1 := hoeffding_empiricalMean hab hindep hmeas hbound hmean
      (Nat.succ_pos k) (by positivity : 0 ≤ c * ((k + 1 : ℕ) : ℝ) ^ (-r))
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hpow : (((k + 1 : ℕ) : ℝ) ^ (-r)) ^ 2 * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
      conv_lhs => rhs; rw [← Real.rpow_one ((k + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_add hkpos]; congr 1; dsimp only [s]; push_cast; ring
    have hexp_eq : -(2 * (c * ((k + 1 : ℕ) : ℝ) ^ (-r)) ^ 2 / (b - a) ^ 2) * ((k + 1 : ℕ) : ℝ) =
        -C * ((k + 1 : ℕ) : ℝ) ^ s := by
      rw [mul_pow, ← hpow]; dsimp only [C]; ring
    rwa [hexp_eq] at h1
  have hC_ge : (2 * Real.Gamma (1 / s) / (s * β)) ^ s ≤ C := by
    have hGpos : 0 < Real.Gamma (1 / s) := Real.Gamma_pos_of_pos (by positivity)
    have hQpos : 0 < Real.Gamma (1 / s) / (s * β) := by positivity
    have hsqQ : ((Real.Gamma (1 / s) / (s * β)) ^ (s / 2)) ^ 2 =
        (Real.Gamma (1 / s) / (s * β)) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]
      congr 1; push_cast; ring
    have hC_eq : C = 2 * (Real.Gamma (1 / s) / (s * β)) ^ s := by
      dsimp only [C, c, empiricalMeanConst]
      change 2 * ((b - a) * (Real.Gamma (1 / s) / (s * β)) ^ (s / 2)) ^ 2 / (b - a) ^ 2 = _
      rw [mul_pow, hsqQ]
      have hne : (b - a) ^ 2 ≠ 0 := (sq_pos_of_pos hba_pos).ne'
      field_simp
    have h2s : (2 : ℝ) ^ s ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_le1).trans_eq (Real.rpow_one 2)
    rw [hC_eq, show 2 * Real.Gamma (1 / s) / (s * β) = 2 * (Real.Gamma (1 / s) / (s * β)) by ring,
      Real.mul_rpow (by norm_num) hQpos.le]
    exact mul_le_mul_of_nonneg_right h2s (Real.rpow_nonneg hQpos.le s)
  exact (measure_mono hcompl_sub).trans
    (measure_iUnion_of_exp_rpow_tail hC_pos hs_pos hβ htail hC_ge)

/-- `LEM:empiricalMeanConstant` (Appendix B.4, L3355–3403): uniform-in-$n$ concentration of the
empirical mean of independent bounded random variables $Y_k \in [a, b]$ a.s. with common mean $\mu$,
holding for all $r \in [0, 1/2)$ and $\beta \in (0, 1]$. -/
theorem empiricalMeanConstant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b μ r β : ℝ} (hab : a < b)
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P)
    (hbound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc a b)
    (hmean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hr : r ∈ Set.Ico (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - β) ≤
      P {ω | ∀ n : ℕ, 1 ≤ n →
        |empiricalMean Y n ω - μ| ≤ empiricalMeanConst a b r β * (n : ℝ) ^ (-r)} :=
  ofReal_one_sub_le_of_compl_le hβ.1.le
    (empiricalMeanConstant_compl hab hindep hmeas hbound hmean hr hβ.1)

/-- Explicit constant
$c = (b - a)^2 \left(1 + \left(\frac{2 \Gamma(1/s)}{s \beta}\right)^{s/2}\right)^2$ ($s = 1 - 2r$)
from `LEM:empiricalVarianceConstant` (Appendix B.4, L3420). -/
def empiricalVarianceConst (a b r β : ℝ) : ℝ :=
  (b - a) ^ 2 *
    (1 + (2 * Real.Gamma (1 / (1 - 2 * r)) / ((1 - 2 * r) * β)) ^ ((1 - 2 * r) / 2)) ^ 2

/-- Unfolding lemma for `empiricalVarianceConst`. -/
theorem empiricalVarianceConst_def (a b r β : ℝ) :
    empiricalVarianceConst a b r β =
      (b - a) ^ 2 *
        (1 + (2 * Real.Gamma (1 / (1 - 2 * r)) / ((1 - 2 * r) * β)) ^ ((1 - 2 * r) / 2)) ^ 2 := by
  rfl

/-- Complement tail bound underlying `LEM:empiricalVarianceConstant`. -/
theorem empiricalVarianceConstant_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b μ σsq r β : ℝ} (hab : a < b)
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P)
    (hbound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc a b)
    (hmean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hvar : ∀ k, ∫ ω, (Y k ω - μ) ^ 2 ∂P = σsq)
    (hr : r ∈ Set.Ico (0 : ℝ) (1 / 2)) (hβ : 0 < β) :
    P {ω | ∀ n : ℕ, 1 ≤ n →
        |empiricalVariance Y n ω - σsq| ≤ empiricalVarianceConst a b r β * (n : ℝ) ^ (-r)}ᶜ ≤
      ENNReal.ofReal β := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hμ_mem : μ ∈ Set.Icc a b := by
    have hint := Integrable.of_mem_Icc a b (hmeas 0) (hbound 0)
    have hlo : a ≤ ∫ ω, Y 0 ω ∂P := by
      simpa using integral_mono_ae (integrable_const a) hint
        (by filter_upwards [hbound 0] with ω hω; exact hω.1)
    have hhi : ∫ ω, Y 0 ω ∂P ≤ b := by
      simpa using integral_mono_ae hint (integrable_const b)
        (by filter_upwards [hbound 0] with ω hω; exact hω.2)
    rw [hmean 0] at hlo hhi; exact ⟨hlo, hhi⟩
  let Z : ℕ → Ω → ℝ := fun k ω ↦ (Y k ω - μ) ^ 2
  have hZ_bound : ∀ k, ∀ᵐ ω ∂P, Z k ω ∈ Set.Icc (0 : ℝ) ((b - a) ^ 2) := fun k ↦ by
    filter_upwards [hbound k] with ω hω
    refine ⟨sq_nonneg _, ?_⟩
    have hle : |Y k ω - μ| ≤ b - a :=
      abs_le.mpr ⟨by linarith [hω.1, hμ_mem.2], by linarith [hω.2, hμ_mem.1]⟩
    have hsq : Z k ω = |Y k ω - μ| ^ 2 := (sq_abs _).symm
    rw [hsq]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hEY := empiricalMeanConstant_compl hab hindep hmeas hbound hmean hr (half_pos hβ)
  have hEZ := empiricalMeanConstant_compl (sq_pos_of_pos hba_pos)
    (hindep.comp (fun _ y ↦ (y - μ) ^ 2) fun _ ↦ (measurable_id.sub measurable_const).pow_const 2)
    (fun k ↦ ((hmeas k).sub_const μ).pow_const 2) hZ_bound hvar hr (half_pos hβ)
  set s := 1 - 2 * r
  have hs_pos : 0 < s := by linarith [hr.2]
  have hG_pos : 0 < Real.Gamma (1 / s) := Real.Gamma_pos_of_pos (by positivity)
  set sx := (2 * Real.Gamma (1 / s) / (s * β)) ^ (s / 2)
  have hsx_nn : 0 ≤ sx := Real.rpow_nonneg (by positivity) _
  have hcY_eq : empiricalMeanConst a b r (β / 2) = (b - a) * sx := by
    simp only [empiricalMeanConst, sx, s]; congr 2; field_simp
  have hcZ_eq : empiricalMeanConst 0 ((b - a) ^ 2) r (β / 2) = (b - a) ^ 2 * sx := by
    simp only [empiricalMeanConst, sub_zero, sx, s]; congr 2; field_simp
  set AY := {ω | ∀ n : ℕ, 1 ≤ n →
    |empiricalMean Y n ω - μ| ≤ empiricalMeanConst a b r (β / 2) * (n : ℝ) ^ (-r)}
  set AZ := {ω | ∀ n : ℕ, 1 ≤ n →
    |empiricalMean Z n ω - σsq| ≤ empiricalMeanConst 0 ((b - a) ^ 2) r (β / 2) * (n : ℝ) ^ (-r)}
  set A := {ω | ∀ n : ℕ, 1 ≤ n →
    |empiricalVariance Y n ω - σsq| ≤ empiricalVarianceConst a b r β * (n : ℝ) ^ (-r)}
  have hsub : AY ∩ AZ ⊆ A := by
    intro ω ⟨hωY, hωZ⟩ n hn
    have h1 := hωY n hn; rw [hcY_eq] at h1
    have h2 := hωZ n hn; rw [hcZ_eq] at h2
    have hbias : |empiricalVariance Y n ω - empiricalMean Z n ω| =
        |empiricalMean Y n ω - μ| ^ 2 := by
      rw [empiricalVariance_sub_empiricalMean_sq Y hn μ ω, abs_neg, abs_pow]
    have htri : |empiricalVariance Y n ω - σsq| ≤
        |empiricalMean Y n ω - μ| ^ 2 + |empiricalMean Z n ω - σsq| := by
      simpa [sub_add_sub_cancel, hbias] using
        abs_add_le (empiricalVariance Y n ω - empiricalMean Z n ω) (empiricalMean Z n ω - σsq)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
    have hpow_le : ((n : ℝ) ^ (-r)) ^ 2 ≤ (n : ℝ) ^ (-r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [hr.1])
    have hsq1 : |empiricalMean Y n ω - μ| ^ 2 ≤ (b - a) ^ 2 * sx ^ 2 * (n : ℝ) ^ (-r) :=
      calc |empiricalMean Y n ω - μ| ^ 2
          ≤ ((b - a) * sx * (n : ℝ) ^ (-r)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (b - a) ^ 2 * sx ^ 2 * ((n : ℝ) ^ (-r)) ^ 2 := by ring
        _ ≤ (b - a) ^ 2 * sx ^ 2 * (n : ℝ) ^ (-r) := by gcongr
    have halg : (b - a) ^ 2 * sx ^ 2 + (b - a) ^ 2 * sx ≤ empiricalVarianceConst a b r β := by
      rw [empiricalVarianceConst_def]
      change (b - a) ^ 2 * sx ^ 2 + (b - a) ^ 2 * sx ≤ (b - a) ^ 2 * (1 + sx) ^ 2
      nlinarith [sq_nonneg (b - a), hsx_nn]
    calc |empiricalVariance Y n ω - σsq|
        ≤ ((b - a) ^ 2 * sx ^ 2 + (b - a) ^ 2 * sx) * (n : ℝ) ^ (-r) := by
          linarith [htri, hsq1, h2]
      _ ≤ empiricalVarianceConst a b r β * (n : ℝ) ^ (-r) :=
          mul_le_mul_of_nonneg_right halg (Real.rpow_nonneg hn_pos.le _)
  have hcompl_sub : Aᶜ ⊆ AYᶜ ∪ AZᶜ := by
    rw [← Set.compl_inter]; exact Set.compl_subset_compl.mpr hsub
  calc P Aᶜ ≤ P (AYᶜ ∪ AZᶜ) := measure_mono hcompl_sub
    _ ≤ P AYᶜ + P AZᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (β / 2) + ENNReal.ofReal (β / 2) := add_le_add hEY hEZ
    _ = ENNReal.ofReal β := by
        rw [← ENNReal.ofReal_add (half_pos hβ).le (half_pos hβ).le, add_halves]

/-- `LEM:empiricalVarianceConstant` (Appendix B.4, L3412–3456): uniform-in-$n$ concentration of
the empirical variance of independent bounded random variables $Y_k \in [a, b]$ a.s. with common
mean $\mu$ and variance $\sigma^2$, holding for all $r \in [0, 1/2)$ and $\beta \in (0, 1]$. -/
theorem empiricalVarianceConstant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {a b μ σsq r β : ℝ} (hab : a < b)
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P)
    (hbound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Set.Icc a b)
    (hmean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hvar : ∀ k, ∫ ω, (Y k ω - μ) ^ 2 ∂P = σsq)
    (hr : r ∈ Set.Ico (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - β) ≤
      P {ω | ∀ n : ℕ, 1 ≤ n →
        |empiricalVariance Y n ω - σsq| ≤ empiricalVarianceConst a b r β * (n : ℝ) ^ (-r)} :=
  ofReal_one_sub_le_of_compl_le hβ.1.le
    (empiricalVarianceConstant_compl hab hindep hmeas hbound hmean hvar hr hβ.1)

end EmpiricalMeanAndVarianceConcentration

/-- Full-measure containment of uniform samples inside `(a, b]`. -/
theorem ae_forall_mem_Ioc_of_hasLaw_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hlaw : ∀ k, HasLaw (Y k) (TauCeti.Probability.uniformMeasure a b) P) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, Y k ω ∈ Set.Ioc a b := by
  rw [ae_all_iff]
  intro k
  have hmap := TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := a) (b := b)
  rw [← (hlaw k).map_eq] at hmap
  exact (ae_map_iff (hlaw k).aemeasurable measurableSet_Ioc).mp hmap

end Papers.arxiv_2606_03383
