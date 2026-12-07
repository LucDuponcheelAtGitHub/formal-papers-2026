module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xuening Wu, "When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary
Classification", arXiv:2610.00291 (v1), https://arxiv.org/abs/2610.00291v1. Original paper copyright
(c) 2026 Xuening Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2610_00291.ChannelTransport
public import Papers.arxiv_2610_00291.EntropyCalculus

/-!
# Exact Cost--Risk and Cost--Information Frontiers for Finite Symmetric Experiments

Formalization of posterior-score ordering, piecewise-affine contrast frontier $A_*(q)$,
mutual-information frontier $\Psi(q) = \mathcal{I}(q, A_*(q))$, fractional-knapsack optimality of
threshold kernels, exact finite-observation boundaries (Theorem 1),
non-monotonicity of $\Psi$ (Remark 2), strict finite-observation representation gap
(Theorem 3), and boundary behavior from Sections 4.2 and 4.3
of *When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary
Classification* (`arXiv:2610.00291v1`).

## Main declarations

- `scoreOrder`: descending posterior-score enumeration `Fin (Fintype.card D) ≃ D`.
- `cumWeight` ($Q_j$), `cumContrast` ($V_j$), `confidenceFrontier` ($A_*(q)$), and
  `thresholdKernel`: piecewise-affine contrast frontier and threshold randomization kernel.
- `encoderContrast_le_confidenceFrontier`, `encoderContrast_thresholdKernel`, and
  `confidenceFrontier_one_sub`: fractional-knapsack optimality and symmetry $A_*(1 - q) = A_*(q)$.
- `infoFrontier` ($\Psi(q) = \mathcal{I}(q, A_*(q))$), `taskOptTransport` ($q_T(\varepsilon)$),
  and `infoOptTransport` ($q_I(\varepsilon)$).
- `exact_finite_observation_boundaries` (Theorem 1): exact cost--risk and
  cost--information frontiers, $R_D^Y(\varepsilon) = \ln 2 - h_2(\varepsilon)$, and attainment
  of $q_T(\varepsilon)$ and $q_I(\varepsilon)$.
- `infoFrontier_not_monotone_example` (Remark 2): 3-outcome symmetric experiment with a zero-score
  observation satisfying $\Psi(1/2) < \Psi(1/4)$.
- `posScoreMass` ($p_+$) and `strict_finite_observation_gap` (Theorem 3):
  $0 < q_T(\varepsilon) < p_+ \le 1/2$ and $q_I(\varepsilon) < q_T(\varepsilon)$ for
  $r < \varepsilon < 1/2$.
- Section 4.3 boundary results: behavior at $\varepsilon = 1/2$, $\varepsilon < r$,
  $\varepsilon = r$, and single $\mathrm{BSC}(\nu)$ channels where $q_I(\nu) = q_T(\nu) = 1/2$.

## Source correspondence

In `main.tex` (`arXiv:2610.00291v1`):

- Section 4.2: Eq. (11) (`confidenceFrontier`),
  Theorem 1 (`exact_finite_observation_boundaries`),
  Eqs. (14)–(17), Remark 2 (`infoFrontier_not_monotone_example`), and
  Theorem 3 (`strict_finite_observation_gap`).
- Section 4.3 (`What happens at the boundaries`): `taskOptTransport_half`,
  `infoOptTransport_half`, `taskFeasible_eq_empty_of_lt_bayesFloor`,
  `taskOptTransport_bayesFloor`, `infoOptTransport_lt_taskOptTransport_bayesFloor_iff`,
  `infoOptTransport_lt_taskOptTransport_bayesFloor_of_posScoreMass_lt_half`, and
  `binarySymmetricChannel_boundary_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_00291

/-! ### Posterior-score ordering, cumulative sums, and contrast frontier -/

section ConfidenceFrontier

variable {D : Type*} [Fintype D]

/-- Canonical descending enumeration of observations by posterior confidence score `postScore W`. -/
def scoreOrder (W : DiscreteChannel Bool D) : Fin (Fintype.card D) ≃ D :=
  let e : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
  (Tuple.sortDesc (fun i ↦ postScore W (e i))).trans e

/-- Definitional expansion of `scoreOrder`. -/
lemma scoreOrder_def (W : DiscreteChannel Bool D) :
    scoreOrder W =
      let e : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
      (Tuple.sortDesc (fun i ↦ postScore W (e i))).trans e := by rfl

/-- `postScore W` is antitone along `scoreOrder W`. -/
theorem antitone_postScore_scoreOrder (W : DiscreteChannel Bool D) :
    Antitone (fun i : Fin (Fintype.card D) ↦ postScore W (scoreOrder W i)) := by
  rw [scoreOrder_def]
  exact Tuple.antitone_sortDesc (fun i ↦ postScore W ((Fintype.equivFin D).symm i))

/-- Cumulative observation weight $Q_j = \sum_{i < j} w_{\mathrm{ord}(i)}$. -/
def cumWeight (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j), obsWeight W (ord i)

/-- Definitional expansion of `cumWeight`. -/
lemma cumWeight_def (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D) (j : ℕ) :
    cumWeight W ord j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j), obsWeight W (ord i) := by
  rfl

/-- Cumulative weighted posterior contrast
$V_j = \sum_{i < j} w_{\mathrm{ord}(i)} s_{\mathrm{ord}(i)}$. -/
def cumContrast (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j),
    obsWeight W (ord i) * postScore W (ord i)

/-- Definitional expansion of `cumContrast`. -/
lemma cumContrast_def (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D) (j : ℕ) :
    cumContrast W ord j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j),
        obsWeight W (ord i) * postScore W (ord i) := by rfl

@[simp, grind =]
theorem cumWeight_zero (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D) :
    cumWeight W ord 0 = 0 := by simp [cumWeight_def]

@[simp, grind =]
theorem cumContrast_zero (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D) :
    cumContrast W ord 0 = 0 := by simp [cumContrast_def]

private lemma filter_lt_succ_eq_insert {m j : ℕ} (hj : j < m) :
    Finset.univ.filter (fun i : Fin m ↦ i.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin m ↦ i.val < j)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma mem_filter_lt_self {m j : ℕ} (hj : j < m) :
    (⟨j, hj⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m ↦ i.val < j) := by simp

/-- Recurrence $Q_{j+1} = Q_j + w_{\mathrm{ord}(j)}$ for $j < |D|$. -/
theorem cumWeight_succ (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D)
    {j : ℕ} (hj : j < Fintype.card D) :
    cumWeight W ord (j + 1) = cumWeight W ord j + obsWeight W (ord ⟨j, hj⟩) := by
  rw [cumWeight_def, cumWeight_def, filter_lt_succ_eq_insert hj,
    Finset.sum_insert (mem_filter_lt_self hj), add_comm]

/-- Recurrence $V_{j+1} = V_j + w_{\mathrm{ord}(j)} s_{\mathrm{ord}(j)}$ for $j < |D|$. -/
theorem cumContrast_succ (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D)
    {j : ℕ} (hj : j < Fintype.card D) :
    cumContrast W ord (j + 1) =
      cumContrast W ord j + obsWeight W (ord ⟨j, hj⟩) * postScore W (ord ⟨j, hj⟩) := by
  rw [cumContrast_def, cumContrast_def, filter_lt_succ_eq_insert hj,
    Finset.sum_insert (mem_filter_lt_self hj), add_comm]

/-- For $j \ge |D|$, cumulative weight equals $1$. -/
theorem cumWeight_of_card_le (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D)
    {j : ℕ} (hj : Fintype.card D ≤ j) : cumWeight W ord j = 1 := by
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [cumWeight_def, hfilt, ord.sum_comp, obsWeight_sum_eq_one]

/-- For $j \ge |D|$, cumulative contrast equals $0$. -/
theorem cumContrast_of_card_le (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D)
    {j : ℕ} (hj : Fintype.card D ≤ j) : cumContrast W ord j = 0 := by
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [cumContrast_def, hfilt, ord.sum_comp (fun d ↦ obsWeight W d * postScore W d),
    sum_obsWeight_mul_postScore_eq_zero]

/-- Cumulative weights are monotone in the index `j`. -/
theorem monotone_cumWeight (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D) :
    Monotone (cumWeight W ord) := by
  intro a b hab
  rw [cumWeight_def, cumWeight_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ obsWeight_nonneg W _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi hab

/-- Cumulative weights are nonnegative. -/
theorem cumWeight_nonneg (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D) (j : ℕ) :
    0 ≤ cumWeight W ord j := by
  rw [← cumWeight_zero W ord]
  exact monotone_cumWeight W ord (Nat.zero_le j)

/-- Cumulative weights are at most `1`. -/
theorem cumWeight_le_one (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D) (j : ℕ) :
    cumWeight W ord j ≤ 1 := by
  rw [cumWeight_def, ← obsWeight_sum_eq_one W, ← ord.sum_comp]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ ↦ obsWeight_nonneg W _)

/-- Piecewise-affine upper contrast frontier $A_*(q)$ (Eq. (11)). -/
def confidenceFrontier (W : DiscreteChannel Bool D) (q : ℝ) : ℝ :=
  ∑ i : Fin (Fintype.card D),
    postScore W (scoreOrder W i) *
      max 0 (min (obsWeight W (scoreOrder W i)) (q - cumWeight W (scoreOrder W) i.val))

/-- Definitional expansion of `confidenceFrontier`. -/
lemma confidenceFrontier_def (W : DiscreteChannel Bool D) (q : ℝ) :
    confidenceFrontier W q =
      ∑ i : Fin (Fintype.card D),
        postScore W (scoreOrder W i) *
          max 0 (min (obsWeight W (scoreOrder W i)) (q - cumWeight W (scoreOrder W) i.val)) := by
  rfl

/-- `confidenceFrontier W` is continuous everywhere. -/
@[fun_prop]
theorem continuous_confidenceFrontier (W : DiscreteChannel Bool D) :
    Continuous (confidenceFrontier W) := by
  have hfun : confidenceFrontier W = fun q ↦
      ∑ i : Fin (Fintype.card D),
        postScore W (scoreOrder W i) *
          max 0 (min (obsWeight W (scoreOrder W i)) (q - cumWeight W (scoreOrder W) i.val)) :=
    funext (confidenceFrontier_def W)
  rw [hfun]; fun_prop

/-- Exact segment formula $A_*(q) = V_j + s_{\mathrm{ord}(j)} (q - Q_j)$ for
$Q_j \le q \le Q_{j+1}$ (Eq. (11)). -/
theorem confidenceFrontier_eq_of_mem_Icc (W : DiscreteChannel Bool D)
    (j : Fin (Fintype.card D)) {q : ℝ}
    (hq1 : cumWeight W (scoreOrder W) j.val ≤ q)
    (hq2 : q ≤ cumWeight W (scoreOrder W) (j.val + 1)) :
    confidenceFrontier W q =
      cumContrast W (scoreOrder W) j.val +
        postScore W (scoreOrder W j) * (q - cumWeight W (scoreOrder W) j.val) := by
  let ord := scoreOrder W
  have hq_succ : cumWeight W ord (j.val + 1) =
      cumWeight W ord j.val + obsWeight W (ord j) := cumWeight_succ W ord j.isLt
  rw [confidenceFrontier_def, cumContrast_def]
  have huniv : (Finset.univ : Finset (Fin (Fintype.card D))) =
      insert j ((Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j.val)) ∪
        (Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ j.val < i.val))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
      Fin.ext_iff, true_iff]
    omega
  have hj_not_mem : j ∉ (Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j.val)) ∪
      (Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ j.val < i.val)) := by simp
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j.val))
      (Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ j.val < i.val)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  conv_lhs => rw [huniv, Finset.sum_insert hj_not_mem, Finset.sum_union hdisj, add_comm]
  have hmid : postScore W (ord j) *
      max 0 (min (obsWeight W (ord j)) (q - cumWeight W ord j.val)) =
      postScore W (ord j) * (q - cumWeight W ord j.val) := by
    rw [min_eq_right (by linarith), max_eq_right (sub_nonneg.mpr hq1)]
  have hlt_sum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j.val),
        postScore W (ord i) *
          max 0 (min (obsWeight W (ord i)) (q - cumWeight W ord i.val))) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j.val),
        obsWeight W (ord i) * postScore W (ord i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hle_j : cumWeight W ord (i.val + 1) ≤ cumWeight W ord j.val :=
      monotone_cumWeight W ord (Nat.succ_le_of_lt hi)
    have hi_succ := cumWeight_succ W ord i.isLt
    rw [min_eq_left (by linarith), max_eq_right (obsWeight_nonneg W (ord i)), mul_comm]
  have hgt_sum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ j.val < i.val),
        postScore W (ord i) *
          max 0 (min (obsWeight W (ord i)) (q - cumWeight W ord i.val))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hge_j : cumWeight W ord (j.val + 1) ≤ cumWeight W ord i.val :=
      monotone_cumWeight W ord (Nat.succ_le_of_lt hi)
    rw [min_eq_right ((sub_nonpos.mpr (hq2.trans hge_j)).trans (obsWeight_nonneg W (ord i))),
      max_eq_left (sub_nonpos.mpr (hq2.trans hge_j)), mul_zero]
  rw [hlt_sum, hgt_sum, add_zero, hmid]

/-- Threshold randomization kernel selecting observations in order `ord` up to total transported
mass `q`, randomizing at the single boundary observation where $Q_i < q < Q_{i+1}$. -/
def thresholdKernel (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D) (q : ℝ)
    (d : D) : ℝ :=
  let i := ord.symm d
  let qi := cumWeight W ord i.val
  let wi := obsWeight W d
  if wi = 0 then 0 else max 0 (min wi (q - qi)) / wi

/-- Definitional expansion of `thresholdKernel`. -/
lemma thresholdKernel_def (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D) (q : ℝ)
    (d : D) :
    thresholdKernel W ord q d =
      let i := ord.symm d
      let qi := cumWeight W ord i.val
      let wi := obsWeight W d
      if wi = 0 then 0 else max 0 (min wi (q - qi)) / wi := by rfl

/-- `thresholdKernel W ord q` defines valid conditional write probabilities in `[0, 1]`. -/
theorem isEncoder_thresholdKernel (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D)
    (q : ℝ) : IsEncoder (thresholdKernel W ord q) := by
  refine isEncoder_iff.mpr fun d ↦ ?_
  rw [thresholdKernel_def]
  dsimp only
  split_ifs with hw
  · exact ⟨le_rfl, zero_le_one⟩
  · have hw_pos : 0 < obsWeight W d := lt_of_le_of_ne (obsWeight_nonneg W d) (Ne.symm hw)
    exact ⟨div_nonneg (le_max_left _ _) hw_pos.le,
      (div_le_one hw_pos).mpr (max_le hw_pos.le (min_le_left _ _))⟩

private lemma obsWeight_mul_thresholdKernel (W : DiscreteChannel Bool D)
    (ord : Fin (Fintype.card D) ≃ D) (q : ℝ) (d : D) :
    obsWeight W d * thresholdKernel W ord q d =
      max 0 (min (obsWeight W d) (q - cumWeight W ord (ord.symm d).val)) := by
  rw [thresholdKernel_def]
  dsimp only
  split_ifs with hw
  · rw [hw, zero_mul, max_eq_left (min_le_left 0 _)]
  · exact mul_div_cancel₀ _ hw

private lemma sum_thresholdMass_prefix (W : DiscreteChannel Bool D)
    (ord : Fin (Fintype.card D) ≃ D) {q : ℝ} (hq0 : 0 ≤ q) :
    ∀ j ≤ Fintype.card D,
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < j),
        max 0 (min (obsWeight W (ord i)) (q - cumWeight W ord i.val))) =
        min q (cumWeight W ord j) := by
  intro j
  induction j with
  | zero => intro _; simp [min_eq_right hq0]
  | succ j ih =>
    intro hj
    have hj_lt : j < Fintype.card D := Nat.lt_of_succ_le hj
    rw [filter_lt_succ_eq_insert hj_lt, Finset.sum_insert (mem_filter_lt_self hj_lt),
      ih hj_lt.le, cumWeight_succ W ord hj_lt]
    set qj := cumWeight W ord j
    set wj := obsWeight W (ord ⟨j, hj_lt⟩)
    have hwj : 0 ≤ wj := obsWeight_nonneg W _
    rcases le_total q qj with hle | hge
    · rw [min_eq_left hle, min_eq_right ((sub_nonpos.mpr hle).trans hwj),
        max_eq_left (sub_nonpos.mpr hle), min_eq_left (by linarith), zero_add]
    · rw [min_eq_right hge, max_eq_right (le_min hwj (sub_nonneg.mpr hge))]
      rcases le_total (q - qj) wj with h1 | h2
      · rw [min_eq_right h1, min_eq_left (by linarith)]; ring
      · rw [min_eq_left h2, min_eq_right (by linarith)]; ring

/-- For `0 ≤ q ≤ 1`, `thresholdKernel W ord q` has total transported mass `q`. -/
theorem encoderMass_thresholdKernel (W : DiscreteChannel Bool D) (ord : Fin (Fintype.card D) ≃ D)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    encoderMass W (thresholdKernel W ord q) = q := by
  rw [encoderMass_def, ← ord.sum_comp]
  have hfilt : (Finset.univ : Finset (Fin (Fintype.card D))) =
      Finset.univ.filter (fun i : Fin (Fintype.card D) ↦ i.val < Fintype.card D) := by
    ext i; simp
  simp_rw [obsWeight_mul_thresholdKernel W ord q, Equiv.symm_apply_apply]
  rw [hfilt, sum_thresholdMass_prefix W ord hq0 (Fintype.card D) le_rfl,
    cumWeight_of_card_le W ord le_rfl, min_eq_left hq1]

/-- `thresholdKernel W (scoreOrder W) q` attains `confidenceFrontier W q`. -/
theorem encoderContrast_thresholdKernel_scoreOrder (W : DiscreteChannel Bool D) (q : ℝ) :
    encoderContrast W (thresholdKernel W (scoreOrder W) q) = confidenceFrontier W q := by
  rw [encoderContrast_def, confidenceFrontier_def, ← (scoreOrder W).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul := obsWeight_mul_thresholdKernel W (scoreOrder W) q (scoreOrder W i)
  rw [Equiv.symm_apply_apply] at hmul
  calc obsWeight W (scoreOrder W i) * postScore W (scoreOrder W i) *
          thresholdKernel W (scoreOrder W) q (scoreOrder W i)
      = postScore W (scoreOrder W i) *
          (obsWeight W (scoreOrder W i) * thresholdKernel W (scoreOrder W) q (scoreOrder W i)) := by
        ring
    _ = postScore W (scoreOrder W i) *
          max 0 (min (obsWeight W (scoreOrder W i)) (q - cumWeight W (scoreOrder W) i.val)) := by
        rw [hmul]

@[simp, grind =]
theorem confidenceFrontier_zero (W : DiscreteChannel Bool D) : confidenceFrontier W 0 = 0 := by
  rw [← encoderContrast_thresholdKernel_scoreOrder W 0, encoderContrast_def]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have h := obsWeight_mul_thresholdKernel W (scoreOrder W) 0 d
  have hnonpos : 0 - cumWeight W (scoreOrder W) ((scoreOrder W).symm d).val ≤ 0 :=
    sub_nonpos.mpr (cumWeight_nonneg _ _ _)
  rw [min_eq_right (hnonpos.trans (obsWeight_nonneg W d)), max_eq_left hnonpos] at h
  calc obsWeight W d * postScore W d * thresholdKernel W (scoreOrder W) 0 d
      = postScore W d * (obsWeight W d * thresholdKernel W (scoreOrder W) 0 d) := by ring
    _ = 0 := by rw [h, mul_zero]

@[simp, grind =]
theorem confidenceFrontier_one (W : DiscreteChannel Bool D) : confidenceFrontier W 1 = 0 := by
  rw [← encoderContrast_thresholdKernel_scoreOrder W 1, encoderContrast_def,
    ← sum_obsWeight_mul_postScore_eq_zero W]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h := obsWeight_mul_thresholdKernel W (scoreOrder W) 1 d
  set i := (scoreOrder W).symm d
  have hi_succ : cumWeight W (scoreOrder W) (i.val + 1) ≤ 1 := cumWeight_le_one W _ _
  rw [cumWeight_succ W (scoreOrder W) i.isLt, Equiv.apply_symm_apply] at hi_succ
  rw [min_eq_left (by linarith), max_eq_right (obsWeight_nonneg W d)] at h
  calc obsWeight W d * postScore W d * thresholdKernel W (scoreOrder W) 1 d
      = postScore W d * (obsWeight W d * thresholdKernel W (scoreOrder W) 1 d) := by ring
    _ = obsWeight W d * postScore W d := by rw [h]; ring

private lemma exists_segment_of_mem_Ioo (W : DiscreteChannel Bool D)
    (ord : Fin (Fintype.card D) ≃ D) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ j : Fin (Fintype.card D),
      cumWeight W ord j.val ≤ q ∧ q ≤ cumWeight W ord (j.val + 1) := by
  let P : ℕ → Prop := fun n ↦ n ≤ Fintype.card D ∧ cumWeight W ord n ≤ q
  have hP0 : P 0 := ⟨Nat.zero_le _, by rw [cumWeight_zero]; exact hq0.le⟩
  let j0 := Nat.findGreatest P (Fintype.card D)
  have hj0 : P j0 := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hj0_lt : j0 < Fintype.card D := by
    refine lt_of_le_of_ne hj0.1 fun heq ↦ ?_
    have h1 := hj0.2
    rw [heq, cumWeight_of_card_le W ord le_rfl] at h1
    linarith
  refine ⟨⟨j0, hj0_lt⟩, hj0.2, ?_⟩
  by_contra hgt
  push Not at hgt
  simp only at hgt
  have hsucc_le : j0 + 1 ≤ Fintype.card D := Nat.succ_le_of_lt hj0_lt
  have hle := Nat.le_findGreatest (P := P) hsucc_le ⟨hsucc_le, hgt.le⟩
  omega

private lemma encoderContrast_le_thresholdKernel_of_antitone (W : DiscreteChannel Bool D)
    {ord : Fin (Fintype.card D) ≃ D} (hord : Antitone (fun i ↦ postScore W (ord i)))
    {k : D → ℝ} (hk : IsEncoder k) {q : ℝ} (hq : encoderMass W k = q) :
    encoderContrast W k ≤ encoderContrast W (thresholdKernel W ord q) := by
  have hq0 : 0 ≤ q := hq ▸ encoderMass_nonneg W hk
  have hq1 : q ≤ 1 := hq ▸ encoderMass_le_one W hk
  rcases eq_or_lt_of_le hq0 with rfl | hq0_pos
  · have h_lhs : encoderContrast W k = 0 := by
      rw [encoderContrast_def]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have h0 : obsWeight W d * k d = 0 := by
        have hsum : ∑ d' : D, obsWeight W d' * k d' = 0 := by rw [← encoderMass_def, hq]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun d' _ ↦
          mul_nonneg (obsWeight_nonneg W d') (hk.nonneg d')).mp hsum d (Finset.mem_univ d)
      calc obsWeight W d * postScore W d * k d
          = postScore W d * (obsWeight W d * k d) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have h_rhs : 0 ≤ encoderContrast W (thresholdKernel W ord 0) := by
      rw [encoderContrast_def]
      refine Finset.sum_nonneg fun d _ ↦ ?_
      have h := obsWeight_mul_thresholdKernel W ord 0 d
      have hnonpos : 0 - cumWeight W ord (ord.symm d).val ≤ 0 :=
        sub_nonpos.mpr (cumWeight_nonneg _ _ _)
      rw [min_eq_right (hnonpos.trans (obsWeight_nonneg W d)), max_eq_left hnonpos] at h
      refine le_of_eq ?_
      calc (0 : ℝ) = postScore W d * (obsWeight W d * thresholdKernel W ord 0 d) := by
            rw [h, mul_zero]
        _ = obsWeight W d * postScore W d * thresholdKernel W ord 0 d := by ring
    linarith
  rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · have h_lhs : encoderContrast W k = 0 := by
      rw [encoderContrast_def, ← sum_obsWeight_mul_postScore_eq_zero W]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have h1 : obsWeight W d * (1 - k d) = 0 := by
        have hcomp := encoderMass_encoderComplement W k
        rw [hq, sub_self, encoderMass_def] at hcomp
        simp_rw [encoderComplement_def] at hcomp
        exact (Finset.sum_eq_zero_iff_of_nonneg fun d' _ ↦
          mul_nonneg (obsWeight_nonneg W d') (sub_nonneg.mpr (hk.le_one d'))).mp hcomp d
            (Finset.mem_univ d)
      have hwk : obsWeight W d * k d = obsWeight W d := by linarith
      calc obsWeight W d * postScore W d * k d
          = postScore W d * (obsWeight W d * k d) := by ring
        _ = obsWeight W d * postScore W d := by rw [hwk]; ring
    have h_rhs : encoderContrast W (thresholdKernel W ord 1) = 0 := by
      rw [encoderContrast_def, ← sum_obsWeight_mul_postScore_eq_zero W]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have h := obsWeight_mul_thresholdKernel W ord 1 d
      set i := ord.symm d
      have hi_succ : cumWeight W ord (i.val + 1) ≤ 1 := cumWeight_le_one W _ _
      rw [cumWeight_succ W ord i.isLt, Equiv.apply_symm_apply] at hi_succ
      rw [min_eq_left (by linarith), max_eq_right (obsWeight_nonneg W d)] at h
      calc obsWeight W d * postScore W d * thresholdKernel W ord 1 d
          = postScore W d * (obsWeight W d * thresholdKernel W ord 1 d) := by ring
        _ = obsWeight W d * postScore W d := by rw [h]; ring
    linarith
  let kOrd := thresholdKernel W ord q
  have hmassOrd : encoderMass W kOrd = q := encoderMass_thresholdKernel W ord hq0 hq1
  obtain ⟨j, hj1, hj2⟩ := exists_segment_of_mem_Ioo W ord hq0_pos hq1_lt
  let τ := postScore W (ord j)
  have hdiff : encoderContrast W kOrd - encoderContrast W k =
      ∑ i : Fin (Fintype.card D),
        obsWeight W (ord i) * (postScore W (ord i) - τ) * (kOrd (ord i) - k (ord i)) := by
    rw [encoderContrast_def, encoderContrast_def, ← ord.sum_comp, ← ord.sum_comp,
      ← Finset.sum_sub_distrib]
    have hzero : τ * (encoderMass W kOrd - encoderMass W k) = 0 := by rw [hmassOrd, hq]; ring
    rw [← sub_zero (∑ i : Fin (Fintype.card D), _), ← hzero, encoderMass_def, encoderMass_def,
      ← ord.sum_comp, ← ord.sum_comp, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  suffices hnonneg : 0 ≤ encoderContrast W kOrd - encoderContrast W k by linarith
  rw [hdiff]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hw_nonneg : 0 ≤ obsWeight W (ord i) := obsWeight_nonneg W (ord i)
  rcases lt_trichotomy i.val j.val with hilt | hieq | higt
  · have hs_ge : 0 ≤ postScore W (ord i) - τ :=
      sub_nonneg.mpr (hord (Fin.le_def.mpr hilt.le))
    have hkOrd_eq : obsWeight W (ord i) * kOrd (ord i) = obsWeight W (ord i) := by
      have hmul := obsWeight_mul_thresholdKernel W ord q (ord i)
      rw [Equiv.symm_apply_apply] at hmul
      have hle_j : cumWeight W ord (i.val + 1) ≤ cumWeight W ord j.val :=
        monotone_cumWeight W ord (Nat.succ_le_of_lt hilt)
      rw [cumWeight_succ W ord i.isLt] at hle_j
      rw [hmul, min_eq_left (by linarith), max_eq_right hw_nonneg]
    have hk_diff : 0 ≤ obsWeight W (ord i) * (kOrd (ord i) - k (ord i)) := by
      rw [mul_sub, hkOrd_eq]
      have hle := mul_le_mul_of_nonneg_left (hk.le_one (ord i)) hw_nonneg
      linarith
    calc 0 ≤ (postScore W (ord i) - τ) * (obsWeight W (ord i) * (kOrd (ord i) - k (ord i))) :=
          mul_nonneg hs_ge hk_diff
      _ = obsWeight W (ord i) * (postScore W (ord i) - τ) * (kOrd (ord i) - k (ord i)) := by ring
  · have hij : i = j := Fin.ext hieq
    simp [hij, τ]
  · have hs_le : postScore W (ord i) - τ ≤ 0 :=
      sub_nonpos.mpr (hord (Fin.le_def.mpr higt.le))
    have hkOrd_eq : obsWeight W (ord i) * kOrd (ord i) = 0 := by
      have hmul := obsWeight_mul_thresholdKernel W ord q (ord i)
      rw [Equiv.symm_apply_apply] at hmul
      have hge_j : cumWeight W ord (j.val + 1) ≤ cumWeight W ord i.val :=
        monotone_cumWeight W ord (Nat.succ_le_of_lt higt)
      rw [hmul, min_eq_right ((sub_nonpos.mpr (hj2.trans hge_j)).trans hw_nonneg),
        max_eq_left (sub_nonpos.mpr (hj2.trans hge_j))]
    have hk_diff : obsWeight W (ord i) * (kOrd (ord i) - k (ord i)) ≤ 0 := by
      rw [mul_sub, hkOrd_eq, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg hw_nonneg (hk.nonneg (ord i)))
    calc 0 ≤ (postScore W (ord i) - τ) * (obsWeight W (ord i) * (kOrd (ord i) - k (ord i))) :=
          mul_nonneg_of_nonpos_of_nonpos hs_le hk_diff
      _ = obsWeight W (ord i) * (postScore W (ord i) - τ) * (kOrd (ord i) - k (ord i)) := by ring

/-- **Fractional-knapsack optimality**: among all valid encoders `k` of transported mass `q`,
`confidenceFrontier W q` maximizes posterior contrast $A(k) = \sum_d w_d s_d k_d$. -/
theorem encoderContrast_le_confidenceFrontier (W : DiscreteChannel Bool D) {k : D → ℝ}
    (hk : IsEncoder k) {q : ℝ} (hq : encoderMass W k = q) :
    encoderContrast W k ≤ confidenceFrontier W q := by
  rw [← encoderContrast_thresholdKernel_scoreOrder W q]
  exact encoderContrast_le_thresholdKernel_of_antitone W (antitone_postScore_scoreOrder W) hk hq

/-- Any antitone score ordering yields a threshold kernel attaining `confidenceFrontier W q`. -/
theorem encoderContrast_thresholdKernel (W : DiscreteChannel Bool D)
    {ord : Fin (Fintype.card D) ≃ D} (hord : Antitone (fun i ↦ postScore W (ord i)))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    encoderContrast W (thresholdKernel W ord q) = confidenceFrontier W q := by
  refine le_antisymm ?_ ?_
  · exact encoderContrast_le_confidenceFrontier W (isEncoder_thresholdKernel W ord q)
      (encoderMass_thresholdKernel W ord hq0 hq1)
  · rw [← encoderContrast_thresholdKernel_scoreOrder W q]
    exact encoderContrast_le_thresholdKernel_of_antitone W hord
      (isEncoder_thresholdKernel W (scoreOrder W) q)
      (encoderMass_thresholdKernel W (scoreOrder W) hq0 hq1)

/-- For `0 ≤ q ≤ 1`, `confidenceFrontier W q` is nonnegative. -/
theorem confidenceFrontier_nonneg (W : DiscreteChannel Bool D) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ confidenceFrontier W q := by
  let kConst : D → ℝ := fun _ ↦ q
  have hk : IsEncoder kConst := isEncoder_iff.mpr fun _ ↦ ⟨hq0, hq1⟩
  have hmass : encoderMass W kConst = q := by
    rw [encoderMass_def, ← Finset.sum_mul, obsWeight_sum_eq_one, one_mul]
  have hcontr : encoderContrast W kConst = 0 := by
    rw [encoderContrast_def, ← Finset.sum_mul, sum_obsWeight_mul_postScore_eq_zero, zero_mul]
  rw [← hcontr]
  exact encoderContrast_le_confidenceFrontier W hk hmass

/-- `confidenceFrontier W q ≤ totalContrast W` for every `q : ℝ`. -/
theorem confidenceFrontier_le_totalContrast (W : DiscreteChannel Bool D) (q : ℝ) :
    confidenceFrontier W q ≤ totalContrast W := by
  rw [← encoderContrast_thresholdKernel_scoreOrder W q]
  exact (le_abs_self _).trans
    (abs_encoderContrast_le_totalContrast W (isEncoder_thresholdKernel W (scoreOrder W) q))

/-- For `0 ≤ q ≤ 1`, `confidenceFrontier W q ≤ q`. -/
theorem confidenceFrontier_le_self (W : DiscreteChannel Bool D) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : confidenceFrontier W q ≤ q := by
  calc confidenceFrontier W q
      = encoderContrast W (thresholdKernel W (scoreOrder W) q) :=
          (encoderContrast_thresholdKernel_scoreOrder W q).symm
    _ ≤ encoderMass W (thresholdKernel W (scoreOrder W) q) :=
          encoderContrast_le_encoderMass W (isEncoder_thresholdKernel W (scoreOrder W) q)
    _ = q := encoderMass_thresholdKernel W (scoreOrder W) hq0 hq1

/-- Concavity of `confidenceFrontier W` on `[0, 1]`. -/
theorem concaveOn_confidenceFrontier (W : DiscreteChannel Bool D) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (confidenceFrontier W) := by
  refine ⟨convex_Icc 0 1, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  let k₁ := thresholdKernel W (scoreOrder W) q₁
  let k₂ := thresholdKernel W (scoreOrder W) q₂
  have hk₁ := isEncoder_thresholdKernel W (scoreOrder W) q₁
  have hk₂ := isEncoder_thresholdKernel W (scoreOrder W) q₂
  let kComb : D → ℝ := fun d ↦ a * k₁ d + b * k₂ d
  have hkComb : IsEncoder kComb := isEncoder_iff.mpr fun d ↦
    ⟨add_nonneg (mul_nonneg ha (hk₁.nonneg d)) (mul_nonneg hb (hk₂.nonneg d)), by
      calc a * k₁ d + b * k₂ d ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hk₁.le_one d) ha)
              (mul_le_mul_of_nonneg_left (hk₂.le_one d) hb)
        _ = 1 := by linarith⟩
  have hmass : encoderMass W kComb = a • q₁ + b • q₂ := by
    simp only [smul_eq_mul, encoderMass_def, kComb, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ d : D, obsWeight W d * (a * k₁ d)) = a * encoderMass W k₁ := by
      rw [encoderMass_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
    have h2 : (∑ d : D, obsWeight W d * (b * k₂ d)) = b * encoderMass W k₂ := by
      rw [encoderMass_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [h1, h2, encoderMass_thresholdKernel W (scoreOrder W) hq₁.1 hq₁.2,
      encoderMass_thresholdKernel W (scoreOrder W) hq₂.1 hq₂.2]
  have hcontr : encoderContrast W kComb =
      a • confidenceFrontier W q₁ + b • confidenceFrontier W q₂ := by
    simp only [smul_eq_mul, encoderContrast_def, kComb, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ d : D, obsWeight W d * postScore W d * (a * k₁ d)) = a * encoderContrast W k₁ := by
      rw [encoderContrast_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
    have h2 : (∑ d : D, obsWeight W d * postScore W d * (b * k₂ d)) = b * encoderContrast W k₂ := by
      rw [encoderContrast_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [h1, h2, encoderContrast_thresholdKernel_scoreOrder W q₁,
      encoderContrast_thresholdKernel_scoreOrder W q₂]
  rw [← hcontr]
  exact encoderContrast_le_confidenceFrontier W hkComb hmass

/-- Symmetry of the contrast frontier under a symmetric experiment: $A_*(1 - q) = A_*(q)$ for
$q \in [0, 1]$. -/
theorem confidenceFrontier_one_sub {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    confidenceFrontier W (1 - q) = confidenceFrontier W q := by
  suffices hle : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → confidenceFrontier W r ≤ confidenceFrontier W (1 - r) from
    le_antisymm (by simpa using hle (1 - q) (by linarith) (by linarith)) (hle q hq0 hq1)
  intro r hr0 hr1
  let kStar := thresholdKernel W (scoreOrder W) r
  have hkStar := isEncoder_thresholdKernel W (scoreOrder W) r
  let kSym : D → ℝ := fun d ↦ 1 - kStar (T d)
  have hkSym : IsEncoder kSym := isEncoder_iff.mpr fun d ↦
    ⟨sub_nonneg.mpr (hkStar.le_one (T d)), sub_le_self 1 (hkStar.nonneg (T d))⟩
  let eT : D ≃ D := h.involutive.toPerm T
  have heT : ∀ d : D, eT d = T d := fun _ ↦ rfl
  have hmass : encoderMass W kSym = 1 - r := by
    have hsum_T : (∑ d : D, obsWeight W d * kStar (T d)) = encoderMass W kStar := by
      rw [encoderMass_def, ← eT.sum_comp]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [heT d, obsWeight_involutive h d, h.involutive d]
    rw [encoderMass_def]
    simp only [kSym, mul_sub, mul_one, Finset.sum_sub_distrib, obsWeight_sum_eq_one, hsum_T]
    rw [encoderMass_thresholdKernel W (scoreOrder W) hr0 hr1]
  have hcontr : encoderContrast W kSym = confidenceFrontier W r := by
    have hsum_T : (∑ d : D, obsWeight W d * postScore W d * kStar (T d)) =
        -encoderContrast W kStar := by
      rw [encoderContrast_def, ← eT.sum_comp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [heT d, obsWeight_involutive h d, postScore_involutive h d, h.involutive d]; ring
    rw [encoderContrast_def]
    simp only [kSym, mul_sub, mul_one, Finset.sum_sub_distrib, sum_obsWeight_mul_postScore_eq_zero,
      hsum_T, zero_sub, neg_neg]
    rw [encoderContrast_thresholdKernel_scoreOrder W r]
  rw [← hcontr]
  exact encoderContrast_le_confidenceFrontier W hkSym hmass

/-- For `0 ≤ q ≤ 1`, `confidenceFrontier W q ≤ 1 - q`. -/
theorem confidenceFrontier_le_one_sub {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    confidenceFrontier W q ≤ 1 - q := by
  rw [← confidenceFrontier_one_sub h hq0 hq1]
  exact confidenceFrontier_le_self W (by linarith) (by linarith)

/-- Under a symmetric experiment, $|A(k)| \le A_*(q)$ for any valid encoder `k` of mass `q`. -/
theorem abs_encoderContrast_le_confidenceFrontier {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) {k : D → ℝ} (hk : IsEncoder k) {q : ℝ}
    (hq : encoderMass W k = q) : |encoderContrast W k| ≤ confidenceFrontier W q := by
  have hq0 : 0 ≤ q := hq ▸ encoderMass_nonneg W hk
  have hq1 : q ≤ 1 := hq ▸ encoderMass_le_one W hk
  rw [abs_le]
  refine ⟨?_, encoderContrast_le_confidenceFrontier W hk hq⟩
  have hcomp_mass : encoderMass W (encoderComplement k) = 1 - q := by
    rw [encoderMass_encoderComplement, hq]
  have hcomp := encoderContrast_le_confidenceFrontier W (isEncoder_encoderComplement hk) hcomp_mass
  rw [encoderContrast_encoderComplement, confidenceFrontier_one_sub h hq0 hq1] at hcomp
  linarith

/-- Under a symmetric experiment, $A_*(1 / 2) = S = \text{totalContrast } W$. -/
theorem confidenceFrontier_two_inv {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) : confidenceFrontier W 2⁻¹ = totalContrast W := by
  have hhalf : (2 : ℝ)⁻¹ = 1 / 2 := (one_div 2).symm
  rw [hhalf]
  refine le_antisymm (confidenceFrontier_le_totalContrast W (1 / 2)) ?_
  rw [← encoderContrast_bayesOptimalEncoder W]
  exact encoderContrast_le_confidenceFrontier W (isEncoder_bayesOptimalEncoder W)
    (encoderMass_bayesOptimalEncoder_of_symm h)

/-- Under a symmetric experiment, $A_*(1 / 2) = \text{totalContrast } W$. -/
theorem confidenceFrontier_half {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) : confidenceFrontier W (1 / 2) = totalContrast W := by
  rw [one_div, confidenceFrontier_two_inv h]

/-- Under a symmetric experiment, $A_*(q)$ is nondecreasing on `[0, 1 / 2]`. -/
theorem monotoneOn_confidenceFrontier {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) :
    MonotoneOn (confidenceFrontier W) (Icc (0 : ℝ) (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ hle
  rcases eq_or_lt_of_le hq₁.2 with hq₁_half | hq₁_lt
  · have heq : q₁ = q₂ := by linarith [hq₂.2]
    subst heq; exact le_rfl
  let θ := (1 - q₁ - q₂) / (1 - 2 * q₁)
  have hden : 0 < 1 - 2 * q₁ := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hq₂.2]) hden.le
  have h1θ0 : 0 ≤ 1 - θ := by rw [sub_nonneg, div_le_one hden]; linarith
  have hcomb : θ • q₁ + (1 - θ) • (1 - q₁) = q₂ := by
    simp only [smul_eq_mul]
    have hθ_mul : θ * (1 - 2 * q₁) = 1 - q₁ - q₂ := div_mul_cancel₀ _ hden.ne'
    linarith [show θ * q₁ + (1 - θ) * (1 - q₁) = 1 - q₁ - θ * (1 - 2 * q₁) by ring]
  have hq₁_01 : q₁ ∈ Icc (0 : ℝ) 1 := ⟨hq₁.1, by linarith⟩
  have h1q₁_01 : 1 - q₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hq₁.1]⟩
  have hconc := (concaveOn_confidenceFrontier W).2 hq₁_01 h1q₁_01 hθ0 h1θ0 (add_sub_cancel θ 1)
  rw [hcomb, confidenceFrontier_one_sub h hq₁_01.1 hq₁_01.2] at hconc
  simp only [smul_eq_mul] at hconc
  linarith

end ConfidenceFrontier

/-! ### Mutual-information frontier and Theorem 1 -/

section FrontierTheorem

variable {D : Type*} [Fintype D]

/-- Mutual-information frontier $\Psi(q) = \mathcal{I}(q, A_*(q))$ (Eq. (14)). -/
def infoFrontier (W : DiscreteChannel Bool D) (q : ℝ) : ℝ :=
  miCurve q (confidenceFrontier W q)

/-- Definitional expansion of `infoFrontier`. -/
lemma infoFrontier_def (W : DiscreteChannel Bool D) (q : ℝ) :
    infoFrontier W q = miCurve q (confidenceFrontier W q) := by rfl

@[simp, grind =]
theorem infoFrontier_zero (W : DiscreteChannel Bool D) : infoFrontier W 0 = 0 := by
  simp [infoFrontier_def]

/-- `infoFrontier W` is continuous everywhere. -/
@[fun_prop]
theorem continuous_infoFrontier (W : DiscreteChannel Bool D) : Continuous (infoFrontier W) := by
  have hfun : infoFrontier W = fun q ↦ miCurve q (confidenceFrontier W q) :=
    funext (infoFrontier_def W)
  rw [hfun]
  exact continuous_miCurve.comp (continuous_id.prodMk (continuous_confidenceFrontier W))

/-- Under a symmetric experiment, $\Psi(1 / 2) = R(r)$. -/
theorem infoFrontier_half {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) :
    infoFrontier W (1 / 2) = rateDistortion (bayesFloor W) := by
  rw [infoFrontier_def, confidenceFrontier_half h, miCurve_half_left, bayesFloor_def]

/-- For `q ∈ [0, 1]` under a symmetric experiment, `infoFrontier W q` is nonnegative. -/
theorem infoFrontier_nonneg {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ infoFrontier W q := by
  rw [infoFrontier_def]
  have hA0 := confidenceFrontier_nonneg W hq0 hq1
  have hAq := confidenceFrontier_le_self W hq0 hq1
  have hA1q := confidenceFrontier_le_one_sub h hq0 hq1
  exact miCurve_nonneg (by linarith) (by linarith) (by linarith) (by linarith)

/-- For `q ∈ [0, 1]`, `thresholdKernel W (scoreOrder W) q` attains `infoFrontier W q`. -/
theorem targetMI_thresholdKernel_scoreOrder (W : DiscreteChannel Bool D)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    targetMI W (encoderChannel (thresholdKernel W (scoreOrder W) q)
        (isEncoder_thresholdKernel W (scoreOrder W) q)) =
      infoFrontier W q := by
  rw [targetMI_encoderChannel, encoderMass_thresholdKernel W (scoreOrder W) hq0 hq1,
    encoderContrast_thresholdKernel_scoreOrder W q, infoFrontier_def, miCurve_def]

/-- Under a symmetric experiment, `targetMI W K ≤ infoFrontier W q` for any encoder `K` of mass `q`.
-/
theorem targetMI_le_infoFrontier {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) (K : DiscreteChannel D Bool) {q : ℝ}
    (hq : encoderMass W (encoderProb K) = q) :
    targetMI W K ≤ infoFrontier W q := by
  have hk := isEncoder_encoderProb K
  have hq0 : 0 ≤ q := hq ▸ encoderMass_nonneg W hk
  have hq1 : q ≤ 1 := hq ▸ encoderMass_le_one W hk
  rw [targetMI_eq, hq, ← miCurve_def, infoFrontier_def]
  have habs := abs_encoderContrast_le_confidenceFrontier h hk hq
  have hmin : confidenceFrontier W q ≤ min q (1 - q) :=
    le_min (confidenceFrontier_le_self W hq0 hq1) (confidenceFrontier_le_one_sub h hq0 hq1)
  rw [← abs_of_nonneg (confidenceFrontier_nonneg W hq0 hq1)] at habs hmin
  exact miCurve_le_of_abs_le habs hmin

/-- Optimal task-constrained transport cost
$q_T(\varepsilon) = \min \{q \in [0, 1/2] : A_*(q) \ge 1/2 - \varepsilon\}$ (Eq. (15)). -/
def taskOptTransport (W : DiscreteChannel Bool D) (ε : ℝ) : ℝ :=
  sInf {q ∈ Icc (0 : ℝ) (1 / 2) | 1 / 2 - ε ≤ confidenceFrontier W q}

/-- Definitional expansion of `taskOptTransport`. -/
lemma taskOptTransport_def (W : DiscreteChannel Bool D) (ε : ℝ) :
    taskOptTransport W ε =
      sInf {q ∈ Icc (0 : ℝ) (1 / 2) | 1 / 2 - ε ≤ confidenceFrontier W q} := by rfl

/-- Optimal information-constrained transport cost
$q_I(\varepsilon) = \min \{q \in [0, 1/2] : \Psi(q) \ge R_D^Y(\varepsilon)\}$ (Eq. (17)). -/
def infoOptTransport (W : DiscreteChannel Bool D) (ε : ℝ) : ℝ :=
  sInf {q ∈ Icc (0 : ℝ) (1 / 2) | minTargetInfo W ε ≤ infoFrontier W q}

/-- Definitional expansion of `infoOptTransport`. -/
lemma infoOptTransport_def (W : DiscreteChannel Bool D) (ε : ℝ) :
    infoOptTransport W ε =
      sInf {q ∈ Icc (0 : ℝ) (1 / 2) | minTargetInfo W ε ≤ infoFrontier W q} := by rfl

/-- For `bayesFloor W ≤ ε ≤ 1 / 2` under a symmetric experiment,
$R_D^Y(\varepsilon) = R(\varepsilon) = \ln 2 - h_2(\varepsilon)$ (Eq. (16)). -/
theorem minTargetInfo_eq_rateDistortion {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) {ε : ℝ} (hε_lo : bayesFloor W ≤ ε) (hε_hi : ε ≤ 1 / 2) :
    minTargetInfo W ε = rateDistortion ε := by
  refine le_antisymm ?_ ?_
  · let r := bayesFloor W
    let η := (ε - r) / (1 - 2 * r)
    have hr_lt : r < 1 / 2 := bayesFloor_lt_half h
    have hden : 0 < 1 - 2 * r := by linarith
    have hη0 : 0 ≤ η := div_nonneg (sub_nonneg.mpr hε_lo) hden.le
    have hη_mul : η * (1 - 2 * r) = ε - r := by
      change ((ε - r) / (1 - 2 * r)) * (1 - 2 * r) = ε - r
      exact div_mul_cancel₀ _ hden.ne'
    have h2η1 : 2 * η ≤ 1 := by
      have hmul : 2 * η * (1 - 2 * r) ≤ 1 * (1 - 2 * r) := by linarith
      exact le_of_mul_le_mul_right hmul hden
    let kBayes := bayesOptimalEncoder W
    have hkBayes := isEncoder_bayesOptimalEncoder W
    let kEps : D → ℝ := fun d ↦ (1 - η) * kBayes d + η * (1 - kBayes d)
    have hkEps : IsEncoder kEps := isEncoder_iff.mpr fun d ↦
      ⟨add_nonneg (mul_nonneg (by linarith) (hkBayes.nonneg d))
        (mul_nonneg hη0 (sub_nonneg.mpr (hkBayes.le_one d))), by
        calc (1 - η) * kBayes d + η * (1 - kBayes d) ≤ (1 - η) * 1 + η * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (hkBayes.le_one d) (by linarith))
                (mul_le_mul_of_nonneg_left (sub_le_self 1 (hkBayes.nonneg d)) hη0)
          _ = 1 := by ring⟩
    have hmass : encoderMass W kEps = 1 / 2 := by
      simp only [encoderMass_def, kEps]
      have hrewrite : ∀ d : D, obsWeight W d * ((1 - η) * kBayes d + η * (1 - kBayes d)) =
          η * obsWeight W d + (1 - 2 * η) * (obsWeight W d * kBayes d) := fun d ↦ by ring
      simp_rw [hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum, obsWeight_sum_eq_one]
      rw [← encoderMass_def, encoderMass_bayesOptimalEncoder_of_symm h]
      ring
    have hcontr : encoderContrast W kEps = 1 / 2 - ε := by
      simp only [encoderContrast_def, kEps]
      have hrewrite : ∀ d : D,
          obsWeight W d * postScore W d * ((1 - η) * kBayes d + η * (1 - kBayes d)) =
            η * (obsWeight W d * postScore W d) +
              (1 - 2 * η) * (obsWeight W d * postScore W d * kBayes d) := fun d ↦ by ring
      simp_rw [hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_obsWeight_mul_postScore_eq_zero]
      rw [← encoderContrast_def, encoderContrast_bayesOptimalEncoder]
      have hS : totalContrast W = 1 / 2 - r := by dsimp [r]; rw [bayesFloor_def]; ring
      rw [hS]
      linarith [show η * 0 + (1 - 2 * η) * (1 / 2 - r) = 1 / 2 - r - η * (1 - 2 * r) by ring]
    let KEps := encoderChannel kEps hkEps
    have hfeas : KEps ∈ taskFeasible W ε := by
      rw [mem_taskFeasible_iff, bayesRisk_encoderChannel, bayesRiskKernel_def, hcontr,
        abs_of_nonneg (sub_nonneg.mpr hε_hi)]
      linarith
    have hmi : targetMI W KEps = rateDistortion ε := by
      rw [targetMI_encoderChannel, hmass, hcontr, ← miCurve_def, miCurve_half_left,
        sub_sub_cancel]
    rw [minTargetInfo_def, ← hmi]
    exact csInf_le (bddBelow_targetMI_image W (taskFeasible W ε)) ⟨KEps, hfeas, rfl⟩
  · refine le_minTargetInfo_of_nonempty W ε ((taskFeasible_nonempty_iff W ε).mpr hε_lo) ?_
    intro K hK
    rw [mem_taskFeasible_iff] at hK
    have hr0 : 0 ≤ bayesRisk W K := bayesRisk_nonneg W K
    have hanti := rateDistortion_strictAntiOn.antitoneOn
      ⟨hr0, hK.trans hε_hi⟩ ⟨hr0.trans hK, hε_hi⟩ hK
    exact hanti.trans
      (by rw [rateDistortion_def]; exact log_two_sub_binEntropy_bayesRisk_le_targetMI W K)

/-- Attainment and exact contrast identity $A_*(q_T(\varepsilon)) = 1/2 - \varepsilon$ for
$r \le \varepsilon \le 1/2$. -/
theorem taskOptTransport_mem_and_eq {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) {ε : ℝ} (hε_lo : bayesFloor W ≤ ε) (hε_hi : ε ≤ 1 / 2) :
    taskOptTransport W ε ∈ Icc (0 : ℝ) (1 / 2) ∧
      confidenceFrontier W (taskOptTransport W ε) = 1 / 2 - ε := by
  let S := {q ∈ Icc (0 : ℝ) (1 / 2) | 1 / 2 - ε ≤ confidenceFrontier W q}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const (continuous_confidenceFrontier W))
  have hS_nonempty : S.Nonempty := by
    refine ⟨1 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [confidenceFrontier_half h]; rw [bayesFloor_def] at hε_lo; linarith
  have hS_bdd : BddBelow S := ⟨0, fun _ hq ↦ hq.1.1⟩
  have hmem : taskOptTransport W ε ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  refine ⟨hmem.1, le_antisymm ?_ hmem.2⟩
  have h0 : confidenceFrontier W 0 ≤ 1 / 2 - ε := by rw [confidenceFrontier_zero]; linarith
  have hhalf : 1 / 2 - ε ≤ confidenceFrontier W (1 / 2) := by
    rw [confidenceFrontier_half h]; rw [bayesFloor_def] at hε_lo; linarith
  obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (continuous_confidenceFrontier W).continuousOn ⟨h0, hhalf⟩
  have hle_q₀ : taskOptTransport W ε ≤ q₀ := csInf_le hS_bdd ⟨hq₀_mem, hq₀_eq.ge⟩
  rw [← hq₀_eq]
  exact (monotoneOn_confidenceFrontier h) hmem.1 hq₀_mem hle_q₀

/-- `taskOptTransport W ε` is the minimum transport cost among all task-feasible encoders `K`. -/
theorem taskOptTransport_eq_sInf_taskFeasible {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) {ε : ℝ} (hε_lo : bayesFloor W ≤ ε) (hε_hi : ε ≤ 1 / 2) :
    taskOptTransport W ε =
      sInf {encoderMass W (encoderProb K) | K ∈ taskFeasible W ε} := by
  let qT := taskOptTransport W ε
  obtain ⟨hqT_mem, hqT_eq⟩ := taskOptTransport_mem_and_eq h hε_lo hε_hi
  have hqT_01 : qT ∈ Icc (0 : ℝ) 1 := ⟨hqT_mem.1, hqT_mem.2.trans (by norm_num)⟩
  let kT := thresholdKernel W (scoreOrder W) qT
  let KT := encoderChannel kT (isEncoder_thresholdKernel W (scoreOrder W) qT)
  have hKT_feas : KT ∈ taskFeasible W ε := by
    rw [mem_taskFeasible_iff, bayesRisk_encoderChannel, bayesRiskKernel_def,
      encoderContrast_thresholdKernel_scoreOrder W qT, hqT_eq,
      abs_of_nonneg (sub_nonneg.mpr hε_hi)]
    linarith
  have hKT_mass : encoderMass W (encoderProb KT) = qT := by
    rw [encoderProb_encoderChannel, encoderMass_thresholdKernel W (scoreOrder W) hqT_01.1 hqT_01.2]
  let M := {encoderMass W (encoderProb K) | K ∈ taskFeasible W ε}
  have hM_bdd : BddBelow M :=
    ⟨0, by rintro _ ⟨K, _, rfl⟩; exact encoderMass_nonneg W (isEncoder_encoderProb K)⟩
  refine le_antisymm ?_ (csInf_le hM_bdd ⟨KT, hKT_feas, hKT_mass⟩)
  refine le_csInf ⟨qT, ⟨KT, hKT_feas, hKT_mass⟩⟩ ?_
  rintro _ ⟨K, hK, rfl⟩
  rw [mem_taskFeasible_iff, bayesRisk_eq_half_sub_abs_encoderContrast] at hK
  let q := encoderMass W (encoderProb K)
  have hq0 : 0 ≤ q := encoderMass_nonneg W (isEncoder_encoderProb K)
  have hq1 : q ≤ 1 := encoderMass_le_one W (isEncoder_encoderProb K)
  have habs := abs_encoderContrast_le_confidenceFrontier h (isEncoder_encoderProb K) rfl
  let ST := {q' ∈ Icc (0 : ℝ) (1 / 2) | 1 / 2 - ε ≤ confidenceFrontier W q'}
  have hST_bdd : BddBelow ST := ⟨0, fun _ hq' ↦ hq'.1.1⟩
  rcases le_total q (1 / 2) with hq_le | hq_gt
  · exact csInf_le (s := ST) hST_bdd ⟨⟨hq0, hq_le⟩, by linarith⟩
  · have hcomp_mem : 1 - q ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have hcomp_ge : 1 / 2 - ε ≤ confidenceFrontier W (1 - q) := by
      rw [confidenceFrontier_one_sub h hq0 hq1]; linarith
    have hle_comp : taskOptTransport W ε ≤ 1 - q := csInf_le (s := ST) hST_bdd ⟨hcomp_mem, hcomp_ge⟩
    exact hle_comp.trans (by linarith)

/-- Attainment and exact frontier crossing $\Psi(q_I(\varepsilon)) = R(\varepsilon)$ for
$r \le \varepsilon \le 1/2$. -/
theorem infoOptTransport_mem_and_eq {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) {ε : ℝ} (hε_lo : bayesFloor W ≤ ε) (hε_hi : ε ≤ 1 / 2) :
    infoOptTransport W ε ∈ Icc (0 : ℝ) (1 / 2) ∧
      infoFrontier W (infoOptTransport W ε) = rateDistortion ε := by
  have hmin_eq := minTargetInfo_eq_rateDistortion h hε_lo hε_hi
  let S := {q ∈ Icc (0 : ℝ) (1 / 2) | minTargetInfo W ε ≤ infoFrontier W q}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const (continuous_infoFrontier W))
  have hε0 : 0 ≤ ε := (bayesFloor_nonneg W).trans hε_lo
  have hS_nonempty : S.Nonempty := by
    refine ⟨1 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [hmin_eq, infoFrontier_half h]
    exact rateDistortion_strictAntiOn.antitoneOn
      ⟨bayesFloor_nonneg W, bayesFloor_le_half W⟩ ⟨hε0, hε_hi⟩ hε_lo
  have hS_bdd : BddBelow S := ⟨0, fun _ hq ↦ hq.1.1⟩
  have hmem : infoOptTransport W ε ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  have hge : rateDistortion ε ≤ infoFrontier W (infoOptTransport W ε) := by
    rw [← hmin_eq]; exact hmem.2
  refine ⟨hmem.1, le_antisymm ?_ hge⟩
  have h0 : infoFrontier W 0 ≤ rateDistortion ε := by
    rw [infoFrontier_zero]
    exact rateDistortion_nonneg_of_mem_Icc ⟨hε0, hε_hi.trans (by norm_num)⟩
  obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := intermediate_value_Icc hmem.1.1
    (continuous_infoFrontier W).continuousOn ⟨h0, hge⟩
  have hle_q₀ : infoOptTransport W ε ≤ q₀ :=
    csInf_le hS_bdd ⟨⟨hq₀_mem.1, hq₀_mem.2.trans hmem.1.2⟩, by rw [hmin_eq]; exact hq₀_eq.ge⟩
  have heq : infoOptTransport W ε = q₀ := le_antisymm hle_q₀ hq₀_mem.2
  rw [heq, hq₀_eq]

/-- `infoOptTransport W ε` is the minimum transport cost among all information-feasible encoders
`K ∈ infoFeasible W (minTargetInfo W ε)`. -/
theorem infoOptTransport_eq_sInf_infoFeasible {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) {ε : ℝ} (hε_lo : bayesFloor W ≤ ε) (hε_hi : ε ≤ 1 / 2) :
    infoOptTransport W ε =
      sInf {encoderMass W (encoderProb K) | K ∈ infoFeasible W (minTargetInfo W ε)} := by
  let qI := infoOptTransport W ε
  obtain ⟨hqI_mem, hqI_eq⟩ := infoOptTransport_mem_and_eq h hε_lo hε_hi
  have hqI_01 : qI ∈ Icc (0 : ℝ) 1 := ⟨hqI_mem.1, hqI_mem.2.trans (by norm_num)⟩
  let kI := thresholdKernel W (scoreOrder W) qI
  let KI := encoderChannel kI (isEncoder_thresholdKernel W (scoreOrder W) qI)
  have hKI_feas : KI ∈ infoFeasible W (minTargetInfo W ε) := by
    rw [mem_infoFeasible_iff, targetMI_thresholdKernel_scoreOrder W hqI_01.1 hqI_01.2, hqI_eq,
      minTargetInfo_eq_rateDistortion h hε_lo hε_hi]
  have hKI_mass : encoderMass W (encoderProb KI) = qI := by
    rw [encoderProb_encoderChannel, encoderMass_thresholdKernel W (scoreOrder W) hqI_01.1 hqI_01.2]
  let M := {encoderMass W (encoderProb K) | K ∈ infoFeasible W (minTargetInfo W ε)}
  have hM_bdd : BddBelow M :=
    ⟨0, by rintro _ ⟨K, _, rfl⟩; exact encoderMass_nonneg W (isEncoder_encoderProb K)⟩
  refine le_antisymm ?_ (csInf_le hM_bdd ⟨KI, hKI_feas, hKI_mass⟩)
  refine le_csInf ⟨qI, ⟨KI, hKI_feas, hKI_mass⟩⟩ ?_
  rintro _ ⟨K, hK, rfl⟩
  rw [mem_infoFeasible_iff] at hK
  let q := encoderMass W (encoderProb K)
  have hq0 : 0 ≤ q := encoderMass_nonneg W (isEncoder_encoderProb K)
  have hq1 : q ≤ 1 := encoderMass_le_one W (isEncoder_encoderProb K)
  let SI := {q' ∈ Icc (0 : ℝ) (1 / 2) | minTargetInfo W ε ≤ infoFrontier W q'}
  have hSI_bdd : BddBelow SI := ⟨0, fun _ hq' ↦ hq'.1.1⟩
  rcases le_total q (1 / 2) with hq_le | hq_gt
  · exact csInf_le (s := SI) hSI_bdd ⟨⟨hq0, hq_le⟩, hK.trans (targetMI_le_infoFrontier h K rfl)⟩
  · have hcomp_mass : encoderMass W (encoderProb (channelComplement K)) = 1 - q := by
      rw [encoderProb_channelComplement, encoderMass_encoderComplement]
    have hcomp_mi := targetMI_le_infoFrontier h (channelComplement K) hcomp_mass
    rw [targetMI_channelComplement] at hcomp_mi
    have hcomp_mem : 1 - q ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have hle_comp : infoOptTransport W ε ≤ 1 - q :=
      csInf_le (s := SI) hSI_bdd ⟨hcomp_mem, hK.trans hcomp_mi⟩
    exact hle_comp.trans (by linarith)

/-- **Theorem 1 (Exact finite-observation boundaries)**:
For every informative finite symmetric experiment `(W, T)`:
1. At fixed transported mass $q \in [0, 1/2]$, the maximum absolute contrast is $A_*(q)$, the
   minimum Hamming Bayes risk is $1/2 - A_*(q)$, and the maximum target mutual information is
   $\Psi(q) = \mathcal{I}(q, A_*(q))$.
2. For $r \le \varepsilon < 1/2$, $R_D^Y(\varepsilon) = \ln 2 - h_2(\varepsilon)$, and the
   optimal transport costs $q_T(\varepsilon)$ and $q_I(\varepsilon)$ are attained in $[0, 1/2]$
   with $A_*(q_T(\varepsilon)) = 1/2 - \varepsilon$ and
   $R_D^Y(\varepsilon) \le \Psi(q_I(\varepsilon))$. -/
theorem exact_finite_observation_boundaries {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) :
    (∀ q ∈ Icc (0 : ℝ) (1 / 2),
      sSup {|encoderContrast W k| |
        (k : D → ℝ) (_ : IsEncoder k) (_ : encoderMass W k = q)} = confidenceFrontier W q ∧
      sInf {bayesRisk W K |
        (K : DiscreteChannel D Bool) (_ : encoderMass W (encoderProb K) = q)} =
          1 / 2 - confidenceFrontier W q ∧
      sSup {targetMI W K |
        (K : DiscreteChannel D Bool) (_ : encoderMass W (encoderProb K) = q)} =
          infoFrontier W q) ∧
    (∀ ε : ℝ, bayesFloor W ≤ ε → ε < 1 / 2 →
      minTargetInfo W ε = rateDistortion ε ∧
      (taskOptTransport W ε ∈ Icc (0 : ℝ) (1 / 2) ∧
        confidenceFrontier W (taskOptTransport W ε) = 1 / 2 - ε) ∧
      (infoOptTransport W ε ∈ Icc (0 : ℝ) (1 / 2) ∧
        rateDistortion ε ≤ infoFrontier W (infoOptTransport W ε))) := by
  refine ⟨fun q hq ↦ ?_, fun ε hε_lo hε_hi ↦ ?_⟩
  · have hq0 : 0 ≤ q := hq.1
    have hq1 : q ≤ 1 := hq.2.trans (by norm_num)
    let kStar := thresholdKernel W (scoreOrder W) q
    have hkStar := isEncoder_thresholdKernel W (scoreOrder W) q
    let KStar := encoderChannel kStar hkStar
    have hmass_kStar : encoderMass W kStar = q :=
      encoderMass_thresholdKernel W (scoreOrder W) hq0 hq1
    have hmass_KStar : encoderMass W (encoderProb KStar) = q := by
      rw [encoderProb_encoderChannel, hmass_kStar]
    have hcontr_kStar : |encoderContrast W kStar| = confidenceFrontier W q := by
      rw [encoderContrast_thresholdKernel_scoreOrder W q,
        abs_of_nonneg (confidenceFrontier_nonneg W hq0 hq1)]
    refine ⟨?_, ?_, ?_⟩
    · let S1 := {|encoderContrast W k| |
        (k : D → ℝ) (_ : IsEncoder k) (_ : encoderMass W k = q)}
      have hub1 : ∀ x ∈ S1, x ≤ confidenceFrontier W q := by
        rintro _ ⟨k, hk, hmk, rfl⟩; exact abs_encoderContrast_le_confidenceFrontier h hk hmk
      refine le_antisymm (csSup_le ⟨_, ⟨kStar, hkStar, hmass_kStar, rfl⟩⟩ hub1) ?_
      rw [← hcontr_kStar]
      exact le_csSup ⟨confidenceFrontier W q, hub1⟩ ⟨kStar, hkStar, hmass_kStar, rfl⟩
    · let S2 := {bayesRisk W K |
        (K : DiscreteChannel D Bool) (_ : encoderMass W (encoderProb K) = q)}
      have hlb2 : ∀ x ∈ S2, 1 / 2 - confidenceFrontier W q ≤ x := by
        rintro _ ⟨K, hmK, rfl⟩; rw [bayesRisk_eq_half_sub_abs_encoderContrast]
        linarith [abs_encoderContrast_le_confidenceFrontier h (isEncoder_encoderProb K) hmK]
      have hKStar_risk : bayesRisk W KStar = 1 / 2 - confidenceFrontier W q := by
        rw [bayesRisk_encoderChannel, bayesRiskKernel_def, hcontr_kStar]
      refine le_antisymm ?_ (le_csInf ⟨_, ⟨KStar, hmass_KStar, rfl⟩⟩ hlb2)
      rw [← hKStar_risk]
      exact csInf_le ⟨1 / 2 - confidenceFrontier W q, hlb2⟩ ⟨KStar, hmass_KStar, rfl⟩
    · let S3 := {targetMI W K |
        (K : DiscreteChannel D Bool) (_ : encoderMass W (encoderProb K) = q)}
      have hub3 : ∀ x ∈ S3, x ≤ infoFrontier W q := by
        rintro _ ⟨K, hmK, rfl⟩; exact targetMI_le_infoFrontier h K hmK
      have hKStar_mi : targetMI W KStar = infoFrontier W q :=
        targetMI_thresholdKernel_scoreOrder W hq0 hq1
      refine le_antisymm (csSup_le ⟨_, ⟨KStar, hmass_KStar, rfl⟩⟩ hub3) ?_
      rw [← hKStar_mi]; exact le_csSup ⟨infoFrontier W q, hub3⟩ ⟨KStar, hmass_KStar, rfl⟩
  · obtain ⟨hqI_mem, hqI_eq⟩ := infoOptTransport_mem_and_eq h hε_lo hε_hi.le
    exact ⟨minTargetInfo_eq_rateDistortion h hε_lo hε_hi.le,
      taskOptTransport_mem_and_eq h hε_lo hε_hi.le, hqI_mem, hqI_eq.ge⟩

end FrontierTheorem

/-! ### Remark 2: Non-monotonicity of the mutual-information frontier -/

section NonMonotoneExample

private def zeroScoreRowFalse : Fin 3 → ℝ≥0∞
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (2 : ℝ≥0∞)⁻¹
  | ⟨2, _⟩ => (2 : ℝ≥0∞)⁻¹

private def zeroScoreRowTrue : Fin 3 → ℝ≥0∞
  | ⟨0, _⟩ => (2 : ℝ≥0∞)⁻¹
  | ⟨1, _⟩ => (2 : ℝ≥0∞)⁻¹
  | ⟨2, _⟩ => 0

private def zeroScoreTestChannel : DiscreteChannel Bool (Fin 3)
  | false => PMF.ofFintype zeroScoreRowFalse (by
      rw [Fin.sum_univ_three]; simp only [zeroScoreRowFalse, zero_add]
      exact ENNReal.inv_two_add_inv_two)
  | true => PMF.ofFintype zeroScoreRowTrue (by
      rw [Fin.sum_univ_three]; simp only [zeroScoreRowTrue, add_zero]
      exact ENNReal.inv_two_add_inv_two)

private def zeroScoreInvolution : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩

private lemma zeroScoreTestChannel_false_toReal (i : Fin 3) :
    (zeroScoreTestChannel false i).toReal = if i = 0 then 0 else 1 / 2 := by
  fin_cases i <;> simp [zeroScoreTestChannel, zeroScoreRowFalse]

private lemma zeroScoreTestChannel_true_toReal (i : Fin 3) :
    (zeroScoreTestChannel true i).toReal = if i = 2 then 0 else 1 / 2 := by
  fin_cases i <;> simp [zeroScoreTestChannel, zeroScoreRowTrue]

private lemma obsWeight_zeroScoreTestChannel (i : Fin 3) :
    obsWeight zeroScoreTestChannel i = if i = 1 then 1 / 2 else 1 / 4 := by
  rw [obsWeight_def, zeroScoreTestChannel_false_toReal, zeroScoreTestChannel_true_toReal]
  fin_cases i <;> norm_num

private lemma postScore_zeroScoreTestChannel (i : Fin 3) :
    postScore zeroScoreTestChannel i = if i = 0 then 1 else if i = 1 then 0 else -1 := by
  rw [postScore_def, zeroScoreTestChannel_false_toReal, zeroScoreTestChannel_true_toReal]
  fin_cases i <;> norm_num

private lemma totalContrast_zeroScoreTestChannel :
    totalContrast zeroScoreTestChannel = 1 / 4 := by
  rw [totalContrast_def, Fin.sum_univ_three]
  simp_rw [obsWeight_zeroScoreTestChannel, postScore_zeroScoreTestChannel]
  norm_num

private lemma isSymm_zeroScoreTestChannel :
    IsSymmBinaryExperiment zeroScoreTestChannel zeroScoreInvolution := by
  refine isSymmBinaryExperiment_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl, fun i ↦ ?_, ?_⟩
  · rw [obsWeight_zeroScoreTestChannel]; fin_cases i <;> norm_num
  · rw [totalContrast_zeroScoreTestChannel]; norm_num

/-- **Remark 2 (`No monotonicity shortcut`)**: An explicit 3-outcome symmetric experiment with
weights `(1/4, 1/2, 1/4)` and posterior scores `(1, 0, -1)` satisfies $\Psi(1/2) < \Psi(1/4)$,
demonstrating that $\Psi(q)$ need not be globally increasing on $[0, 1/2]$. -/
theorem infoFrontier_not_monotone_example :
    ∃ (W : DiscreteChannel Bool (Fin 3)) (T : Fin 3 → Fin 3),
      IsSymmBinaryExperiment W T ∧ infoFrontier W (1 / 2) < infoFrontier W (1 / 4) := by
  refine ⟨zeroScoreTestChannel, zeroScoreInvolution, isSymm_zeroScoreTestChannel, ?_⟩
  let kQuarter : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hkQuarter : IsEncoder kQuarter := isEncoder_iff.mpr fun i ↦ by
    dsimp [kQuarter]; split_ifs <;> constructor <;> norm_num
  have hmass : encoderMass zeroScoreTestChannel kQuarter = 1 / 4 := by
    rw [encoderMass_def, Fin.sum_univ_three]
    simp [kQuarter, obsWeight_zeroScoreTestChannel]
  have hcontr : encoderContrast zeroScoreTestChannel kQuarter = 1 / 4 := by
    rw [encoderContrast_def, Fin.sum_univ_three]
    simp [kQuarter, obsWeight_zeroScoreTestChannel, postScore_zeroScoreTestChannel]
  have hA_quarter : confidenceFrontier zeroScoreTestChannel (1 / 4) = 1 / 4 := by
    refine le_antisymm ?_ ?_
    · calc confidenceFrontier zeroScoreTestChannel (1 / 4)
          ≤ totalContrast zeroScoreTestChannel :=
              confidenceFrontier_le_totalContrast zeroScoreTestChannel (1 / 4)
        _ = 1 / 4 := totalContrast_zeroScoreTestChannel
    · calc (1 / 4 : ℝ) = encoderContrast zeroScoreTestChannel kQuarter := hcontr.symm
        _ ≤ confidenceFrontier zeroScoreTestChannel (1 / 4) :=
            encoderContrast_le_confidenceFrontier zeroScoreTestChannel hkQuarter hmass
  have hA_half : confidenceFrontier zeroScoreTestChannel (1 / 2) = 1 / 4 := by
    rw [confidenceFrontier_half isSymm_zeroScoreTestChannel, totalContrast_zeroScoreTestChannel]
  rw [infoFrontier_def, infoFrontier_def, hA_half, hA_quarter, miCurve_half_left]
  have hlt := rateDistortion_lt_miCurve (q := 1 / 4) (A := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using hlt

end NonMonotoneExample

/-! ### Theorem 3: Strict finite-observation representation gap -/

section StrictRepresentationGap

variable {D : Type*} [Fintype D]

/-- Total probability mass of strictly positive posterior scores $p_+ = \mathbb{P}(s_D > 0)$. -/
def posScoreMass (W : DiscreteChannel Bool D) : ℝ :=
  ∑ d ∈ Finset.univ.filter (fun d ↦ 0 < postScore W d), obsWeight W d

/-- Definitional expansion of `posScoreMass`. -/
lemma posScoreMass_def (W : DiscreteChannel Bool D) :
    posScoreMass W = ∑ d ∈ Finset.univ.filter (fun d ↦ 0 < postScore W d), obsWeight W d := by rfl

/-- `posScoreMass W` is nonnegative. -/
theorem posScoreMass_nonneg (W : DiscreteChannel Bool D) : 0 ≤ posScoreMass W :=
  Finset.sum_nonneg fun d _ ↦ obsWeight_nonneg W d

/-- `totalContrast W ≤ posScoreMass W`. -/
theorem totalContrast_le_posScoreMass (W : DiscreteChannel Bool D) :
    totalContrast W ≤ posScoreMass W := by
  rw [totalContrast_def, posScoreMass_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun d ↦ 0 < postScore W d)]
  have hneg : (∑ d ∈ Finset.univ.filter (fun d ↦ ¬ 0 < postScore W d),
      obsWeight W d * max (postScore W d) 0) = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hd
    rw [max_eq_right hd, mul_zero]
  rw [hneg, add_zero]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  rw [max_eq_left hd.le]
  simpa [mul_one] using mul_le_mul_of_nonneg_left (postScore_le_one W d) (obsWeight_nonneg W d)

/-- Under a symmetric experiment, $p_+ = \mathbb{P}(s_D > 0) \le 1 / 2$. -/
theorem posScoreMass_le_half {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) : posScoreMass W ≤ 1 / 2 := by
  classical
  let P := Finset.univ.filter (fun d : D ↦ 0 < postScore W d)
  let eT : D ≃ D := h.involutive.toPerm T
  let Q := P.map eT.toEmbedding
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro d hdP hdQ
    rcases Finset.mem_map.mp hdQ with ⟨d', hd'P, hd'eq⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hdP hd'P
    have hscore : postScore W d = -postScore W d' := by
      have h1 : d = T d' := hd'eq.symm; rw [h1, postScore_involutive h d']
    linarith
  have hsumQ : (∑ d ∈ Q, obsWeight W d) = posScoreMass W := by
    rw [Finset.sum_map, posScoreMass_def]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    change obsWeight W (T d) = obsWeight W d; exact obsWeight_involutive h d
  have hdouble : 2 * posScoreMass W ≤ 1 := by
    calc 2 * posScoreMass W = (∑ d ∈ P, obsWeight W d) + ∑ d ∈ Q, obsWeight W d := by
          rw [hsumQ, posScoreMass_def]; ring
      _ = ∑ d ∈ P ∪ Q, obsWeight W d := (Finset.sum_union hdisj).symm
      _ ≤ ∑ d : D, obsWeight W d := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun d _ _ ↦ obsWeight_nonneg W d)
      _ = 1 := obsWeight_sum_eq_one W
  linarith

/-- At $p_+ = \mathbb{P}(s_D > 0)$, the contrast frontier attains $S = \text{totalContrast } W$. -/
theorem confidenceFrontier_posScoreMass (W : DiscreteChannel Bool D) :
    confidenceFrontier W (posScoreMass W) = totalContrast W := by
  let kPos : D → ℝ := fun d ↦ if 0 < postScore W d then 1 else 0
  have hkPos : IsEncoder kPos := isEncoder_iff.mpr fun d ↦ by
    dsimp [kPos]; split_ifs <;> constructor <;> norm_num
  have hmass : encoderMass W kPos = posScoreMass W := by
    rw [encoderMass_def, posScoreMass_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; dsimp [kPos]; split_ifs <;> ring
  have hcontr : encoderContrast W kPos = totalContrast W := by
    rw [encoderContrast_def, totalContrast_def]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; dsimp [kPos]
    split_ifs with hs
    · rw [max_eq_left hs.le, mul_one]
    · push Not at hs; rw [max_eq_right hs, mul_zero, mul_zero]
  refine le_antisymm (confidenceFrontier_le_totalContrast W (posScoreMass W)) ?_
  rw [← hcontr]; exact encoderContrast_le_confidenceFrontier W hkPos hmass

/-- Strictly below $p_+$, the contrast frontier is strictly less than `totalContrast W`. -/
theorem confidenceFrontier_lt_totalContrast_of_lt_posScoreMass {W : DiscreteChannel Bool D}
    {T : D → D} (h : IsSymmBinaryExperiment W T) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < posScoreMass W) :
    confidenceFrontier W q < totalContrast W := by
  have hq1 : q ≤ 1 := hq.le.trans ((posScoreMass_le_half h).trans (by norm_num))
  let kStar := thresholdKernel W (scoreOrder W) q
  have hkStar := isEncoder_thresholdKernel W (scoreOrder W) q
  rw [← encoderContrast_thresholdKernel_scoreOrder W q]
  have hex : ∃ d₀ ∈ Finset.univ.filter (fun d ↦ 0 < postScore W d), kStar d₀ < 1 := by
    by_contra hall; push Not at hall
    have hge : posScoreMass W ≤ q := by
      rw [← encoderMass_thresholdKernel W (scoreOrder W) hq0 hq1, encoderMass_def, posScoreMass_def]
      calc (∑ d ∈ Finset.univ.filter (fun d ↦ 0 < postScore W d), obsWeight W d)
          ≤ ∑ d ∈ Finset.univ.filter (fun d ↦ 0 < postScore W d), obsWeight W d * kStar d := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            simpa [mul_one] using mul_le_mul_of_nonneg_left (hall d hd) (obsWeight_nonneg W d)
        _ ≤ ∑ d : D, obsWeight W d * kStar d := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun d _ _ ↦
              mul_nonneg (obsWeight_nonneg W d) (hkStar.nonneg d)
    linarith
  obtain ⟨d₀, hd₀, hk_lt⟩ := hex
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₀
  have hterm : ∀ d : D, obsWeight W d * postScore W d * kStar d ≤
      obsWeight W d * max (postScore W d) 0 := fun d ↦ by
    have hw : 0 ≤ obsWeight W d := obsWeight_nonneg W d
    rcases le_total (postScore W d) 0 with hs | hs
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw hs)
        (hkStar.nonneg d)).trans (mul_nonneg hw (le_max_right _ _))
    · rw [max_eq_left hs, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa [mul_one] using mul_le_mul_of_nonneg_left (hkStar.le_one d) hs) hw
  have hstrict : obsWeight W d₀ * postScore W d₀ * kStar d₀ <
      obsWeight W d₀ * max (postScore W d₀) 0 := by
    rw [max_eq_left hd₀.le, mul_assoc]
    exact mul_lt_mul_of_pos_left
      (by simpa [mul_one] using mul_lt_mul_of_pos_left hk_lt hd₀) (h.obsWeight_pos d₀)
  rw [encoderContrast_def, totalContrast_def]
  exact Finset.sum_lt_sum (fun d _ ↦ hterm d) ⟨d₀, Finset.mem_univ d₀, hstrict⟩

/-- **Theorem 3 (Strict finite-observation representation gap)**:
For every informative finite symmetric experiment `(W, T)` and every target error
$r < \varepsilon < 1/2$, one has $0 < q_T(\varepsilon) < p_+ \le 1/2$ and
$q_I(\varepsilon) < q_T(\varepsilon)$. -/
theorem strict_finite_observation_gap {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) {ε : ℝ} (hr : bayesFloor W < ε) (hε : ε < 1 / 2) :
    0 < taskOptTransport W ε ∧ taskOptTransport W ε < posScoreMass W ∧
      posScoreMass W ≤ 1 / 2 ∧ infoOptTransport W ε < taskOptTransport W ε := by
  let qT := taskOptTransport W ε
  obtain ⟨hqT_mem, hqT_eq⟩ := taskOptTransport_mem_and_eq h hr.le hε.le
  have hqT_pos : 0 < qT := by
    refine lt_of_le_of_ne hqT_mem.1 fun h0 ↦ ?_
    have hA0 : confidenceFrontier W 0 = 1 / 2 - ε := by simpa [qT, h0] using hqT_eq
    rw [confidenceFrontier_zero] at hA0; linarith
  have hp_half : posScoreMass W ≤ 1 / 2 := posScoreMass_le_half h
  have hqT_lt_p : qT < posScoreMass W := by
    by_contra hle; push Not at hle
    have hA_le := (monotoneOn_confidenceFrontier h) ⟨posScoreMass_nonneg W, hp_half⟩ hqT_mem hle
    rw [confidenceFrontier_posScoreMass W, hqT_eq] at hA_le; rw [bayesFloor_def] at hr; linarith
  have hqT_lt_half : qT < 1 / 2 := lt_of_lt_of_le hqT_lt_p hp_half
  have hδ_pos : 0 < 1 / 2 - ε := sub_pos.mpr hε
  have hA_le_qT : 1 / 2 - ε ≤ qT := by
    rw [← hqT_eq]; exact confidenceFrontier_le_self W hqT_mem.1 (hqT_mem.2.trans (by norm_num))
  have hstrict_fano : rateDistortion ε < infoFrontier W qT := by
    have hfano := rateDistortion_lt_miCurve (q := qT) (A := 1 / 2 - ε)
      hδ_pos.ne' (by rwa [abs_of_pos hδ_pos]) hqT_lt_half
    rw [abs_of_pos hδ_pos, sub_sub_cancel] at hfano; rwa [infoFrontier_def, hqT_eq]
  have hε0 : 0 ≤ ε := (bayesFloor_nonneg W).trans hr.le
  have hrd_pos : infoFrontier W 0 ≤ rateDistortion ε := by
    rw [infoFrontier_zero]; exact (rateDistortion_pos ⟨hε0, hε⟩).le
  obtain ⟨q', hq'_mem, hq'_eq⟩ := intermediate_value_Icc hqT_mem.1
    (continuous_infoFrontier W).continuousOn ⟨hrd_pos, hstrict_fano.le⟩
  have hq'_lt_qT : q' < qT := lt_of_le_of_ne hq'_mem.2 fun heq ↦ by rw [heq] at hq'_eq; linarith
  have hqI_le_q' : infoOptTransport W ε ≤ q' := by
    refine csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨⟨hq'_mem.1, hq'_mem.2.trans hqT_mem.2⟩, ?_⟩
    rw [minTargetInfo_eq_rateDistortion h hr.le hε.le, hq'_eq]
  exact ⟨hqT_pos, hqT_lt_p, hp_half, hqI_le_q'.trans_lt hq'_lt_qT⟩

end StrictRepresentationGap

/-! ### Section 4.3: Boundary behavior at $\varepsilon = 1/2$, $\varepsilon \le r$, and BSC -/

section BoundaryBehavior

variable {D : Type*} [Fintype D]

/-- At chance $\varepsilon = 1 / 2$, the optimal task transport cost is `0`. -/
@[simp, grind =]
theorem taskOptTransport_half (W : DiscreteChannel Bool D) : taskOptTransport W 2⁻¹ = 0 := by
  simp only [← one_div]
  let S := {q ∈ Icc (0 : ℝ) (1 / 2) | 1 / 2 - 1 / 2 ≤ confidenceFrontier W q}
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, by norm_num⟩, by simp⟩
  exact le_antisymm (csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ h0) (le_csInf ⟨0, h0⟩ fun _ hq ↦ hq.1.1)

/-- At chance $\varepsilon = 1 / 2$, the optimal information transport cost is `0`. -/
@[simp, grind =]
theorem infoOptTransport_half (W : DiscreteChannel Bool D) : infoOptTransport W 2⁻¹ = 0 := by
  simp only [← one_div]
  have hmin0 : minTargetInfo W (1 / 2) = 0 := by
    let kHalf : D → ℝ := fun _ ↦ 1 / 2
    have hkHalf : IsEncoder kHalf := isEncoder_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
    have hmass : encoderMass W kHalf = 1 / 2 := by
      rw [encoderMass_def, ← Finset.sum_mul, obsWeight_sum_eq_one, one_mul]
    have hcontr : encoderContrast W kHalf = 0 := by
      rw [encoderContrast_def, ← Finset.sum_mul, sum_obsWeight_mul_postScore_eq_zero, zero_mul]
    let KHalf := encoderChannel kHalf hkHalf
    have hfeas : KHalf ∈ taskFeasible W (1 / 2) := by
      rw [mem_taskFeasible_iff, bayesRisk_encoderChannel, bayesRiskKernel_def, hcontr]; norm_num
    have hmi : targetMI W KHalf = 0 := by
      rw [targetMI_encoderChannel, hmass, hcontr, ← miCurve_def, miCurve_zero_right]
    refine le_antisymm ?_ (le_minTargetInfo_of_nonempty W (1 / 2)
      ((taskFeasible_nonempty_iff W (1 / 2)).mpr (bayesFloor_le_half W))
      (fun K _ ↦ targetMI_nonneg W K))
    rw [minTargetInfo_def, ← hmi]
    exact csInf_le (bddBelow_targetMI_image W (taskFeasible W (1 / 2))) ⟨KHalf, hfeas, rfl⟩
  let S := {q ∈ Icc (0 : ℝ) (1 / 2) | minTargetInfo W (1 / 2) ≤ infoFrontier W q}
  have h0 : (0 : ℝ) ∈ S := by
    simp only [S, mem_ofPred_eq, mem_Icc, le_rfl, hmin0, infoFrontier_zero, true_and]; norm_num
  exact le_antisymm (csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ h0) (le_csInf ⟨0, h0⟩ fun _ hq ↦ hq.1.1)

/-- Below the Bayes error floor ($\varepsilon < r$), the task-feasible set is empty. -/
theorem taskFeasible_eq_empty_of_lt_bayesFloor (W : DiscreteChannel Bool D) {ε : ℝ}
    (hε : ε < bayesFloor W) : taskFeasible W ε = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, taskFeasible_nonempty_iff]; exact not_le_of_gt hε

/-- At the Bayes error floor $\varepsilon = r$, the optimal task transport cost equals $p_+$. -/
theorem taskOptTransport_bayesFloor {W : DiscreteChannel Bool D} {T : D → D}
    (h : IsSymmBinaryExperiment W T) : taskOptTransport W (bayesFloor W) = posScoreMass W := by
  obtain ⟨hqT_mem, hqT_eq⟩ := taskOptTransport_mem_and_eq h le_rfl (bayesFloor_le_half W)
  have hp_mem : posScoreMass W ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨posScoreMass_nonneg W, posScoreMass_le_half h⟩
  have hp_ge : 1 / 2 - bayesFloor W ≤ confidenceFrontier W (posScoreMass W) := by
    rw [confidenceFrontier_posScoreMass W, bayesFloor_def]; ring_nf; exact le_rfl
  refine le_antisymm (csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨hp_mem, hp_ge⟩) ?_
  by_contra hlt; push Not at hlt
  have hstrict := confidenceFrontier_lt_totalContrast_of_lt_posScoreMass h hqT_mem.1 hlt
  rw [hqT_eq, bayesFloor_def] at hstrict; linarith

/-- Necessary and sufficient condition for a strict gap at the Bayes error floor $\varepsilon = r$:
$q_I(r) < q_T(r)$ iff some $q \in [0, p_+)$ satisfies $\Psi(q) \ge R(r)$. -/
theorem infoOptTransport_lt_taskOptTransport_bayesFloor_iff {W : DiscreteChannel Bool D}
    {T : D → D} (h : IsSymmBinaryExperiment W T) :
    infoOptTransport W (bayesFloor W) < taskOptTransport W (bayesFloor W) ↔
      ∃ q ∈ Ico (0 : ℝ) (posScoreMass W), rateDistortion (bayesFloor W) ≤ infoFrontier W q := by
  rw [taskOptTransport_bayesFloor h]
  have hmin := minTargetInfo_eq_rateDistortion h le_rfl (bayesFloor_le_half W)
  refine ⟨fun hlt ↦ ?_, fun ⟨q, hq, hpsi⟩ ↦ ?_⟩
  · obtain ⟨hqI_mem, hqI_eq⟩ := infoOptTransport_mem_and_eq h le_rfl (bayesFloor_le_half W)
    exact ⟨infoOptTransport W (bayesFloor W), ⟨hqI_mem.1, hlt⟩, hqI_eq.ge⟩
  · have hq_mem : q ∈ Icc (0 : ℝ) (1 / 2) := ⟨hq.1, hq.2.le.trans (posScoreMass_le_half h)⟩
    have hle : infoOptTransport W (bayesFloor W) ≤ q :=
      csInf_le ⟨0, fun _ hq' ↦ hq'.1.1⟩ ⟨hq_mem, by rwa [hmin]⟩
    exact hle.trans_lt hq.2

/-- When $p_+ < 1 / 2$, the Bayes floor is strictly positive ($r > 0$) and the representation gap
remains strict at the Bayes floor ($q_I(r) < q_T(r)$). -/
theorem infoOptTransport_lt_taskOptTransport_bayesFloor_of_posScoreMass_lt_half
    {W : DiscreteChannel Bool D} {T : D → D} (h : IsSymmBinaryExperiment W T)
    (hp : posScoreMass W < 1 / 2) :
    0 < bayesFloor W ∧ infoOptTransport W (bayesFloor W) < taskOptTransport W (bayesFloor W) := by
  have hr_pos : 0 < bayesFloor W := by
    rw [bayesFloor_def]; linarith [totalContrast_le_posScoreMass W]
  refine ⟨hr_pos, (infoOptTransport_lt_taskOptTransport_bayesFloor_iff h).mpr ?_⟩
  have hS_pos : 0 < totalContrast W := h.totalContrast_pos
  have hfano := rateDistortion_lt_miCurve (q := posScoreMass W) (A := totalContrast W)
    hS_pos.ne' (by rw [abs_of_pos hS_pos]; exact totalContrast_le_posScoreMass W) hp
  rw [abs_of_pos hS_pos, ← bayesFloor_def, ← confidenceFrontier_posScoreMass W,
    ← infoFrontier_def] at hfano
  have hrd_pos : infoFrontier W 0 ≤ rateDistortion (bayesFloor W) := by
    rw [infoFrontier_zero]; exact (rateDistortion_pos ⟨hr_pos.le, bayesFloor_lt_half h⟩).le
  obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc (posScoreMass_nonneg W)
    (continuous_infoFrontier W).continuousOn ⟨hrd_pos, hfano.le⟩
  have hq_lt : q < posScoreMass W :=
    lt_of_le_of_ne hq_mem.2 fun heq ↦ by rw [heq] at hq_eq; linarith
  exact ⟨q, ⟨hq_mem.1, hq_lt⟩, hq_eq.ge⟩

private lemma obsWeight_bsc {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (d : Bool) :
    obsWeight (binarySymmetricChannel ν hν0 hν1) d = 1 / 2 := by
  rw [obsWeight_def, toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
  cases d <;> simp

private lemma postScore_bsc {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (d : Bool) :
    postScore (binarySymmetricChannel ν hν0 hν1) d =
      if d then 1 - 2 * ν else -(1 - 2 * ν) := by
  rw [postScore_def, toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
  cases d <;> simp <;> ring

private lemma totalContrast_bsc {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    totalContrast (binarySymmetricChannel ν (by linarith) (by linarith)) = 1 / 2 - ν := by
  rw [totalContrast_def, Fintype.sum_bool, obsWeight_bsc, obsWeight_bsc, postScore_bsc,
    postScore_bsc]
  simp only [Bool.false_eq_true, ↓reduceIte, max_eq_left (by linarith : 0 ≤ 1 - 2 * ν),
    max_eq_right (by linarith : -(1 - 2 * ν) ≤ 0)]
  ring

/-- A single $\mathrm{BSC}(\nu)$ observation with $\nu \in (0, 1/2)$ is an informative symmetric
binary experiment. -/
theorem isSymmBinaryExperiment_binarySymmetricChannel {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    IsSymmBinaryExperiment (binarySymmetricChannel ν (by linarith) (by linarith)) Bool.not := by
  refine isSymmBinaryExperiment_iff.mpr
    ⟨Bool.not_not, fun d ↦ ?_, fun d ↦ by rw [obsWeight_bsc]; norm_num, ?_⟩
  · cases d <;> simp [binarySymmetricChannel_apply]
  · rw [totalContrast_bsc hν0 hν1]; linarith

/-- For a single $\mathrm{BSC}(\nu)$ with $\nu \in (0, 1/2)$, $r = \nu$,
$A_*(q) = (1 - 2\nu) q$ on $[0, 1/2]$, $\Psi(q) = \Psi_\nu(q)$, and $q_I(\nu) = q_T(\nu) = 1/2$. -/
theorem binarySymmetricChannel_boundary_eq {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    let W := binarySymmetricChannel ν (by linarith) (by linarith)
    bayesFloor W = ν ∧
      (∀ q ∈ Icc (0 : ℝ) (1 / 2), confidenceFrontier W q = (1 - 2 * ν) * q) ∧
      (∀ q ∈ Icc (0 : ℝ) (1 / 2), infoFrontier W q = bscFrontier ν q) ∧
      taskOptTransport W ν = 1 / 2 ∧
      infoOptTransport W ν = 1 / 2 := by
  intro W
  have hsymm := isSymmBinaryExperiment_binarySymmetricChannel hν0 hν1
  have hr : bayesFloor W = ν := by rw [bayesFloor_def, totalContrast_bsc hν0 hν1]; ring
  have hA : ∀ q ∈ Icc (0 : ℝ) (1 / 2), confidenceFrontier W q = (1 - 2 * ν) * q := by
    intro q hq
    refine le_antisymm ?_ ?_
    · rw [← encoderContrast_thresholdKernel_scoreOrder W q]
      let kStar := thresholdKernel W (scoreOrder W) q
      have hkStar := isEncoder_thresholdKernel W (scoreOrder W) q
      have hmass := encoderMass_thresholdKernel W (scoreOrder W) hq.1 (hq.2.trans (by norm_num))
      rw [encoderMass_def, Fintype.sum_bool, obsWeight_bsc, obsWeight_bsc] at hmass
      rw [encoderContrast_def, Fintype.sum_bool, obsWeight_bsc, obsWeight_bsc, postScore_bsc,
        postScore_bsc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hk0 : 0 ≤ kStar false := hkStar.nonneg false
      have h12ν : 0 ≤ 1 - 2 * ν := by linarith
      nlinarith
    · let kZ : Bool → ℝ := fun d ↦ if d then 2 * q else 0
      have h2q : 2 * q ≤ 1 := by linarith [hq.2]
      have hkZ : IsEncoder kZ := isEncoder_iff.mpr fun d ↦ by cases d <;> simp [kZ, hq.1, h2q]
      have hmassZ : encoderMass W kZ = q := by
        rw [encoderMass_def, Fintype.sum_bool, obsWeight_bsc, obsWeight_bsc]; simp [kZ]
      have hcontrZ : encoderContrast W kZ = (1 - 2 * ν) * q := by
        rw [encoderContrast_def, Fintype.sum_bool, obsWeight_bsc, obsWeight_bsc, postScore_bsc,
          postScore_bsc]
        simp [kZ]; ring
      rw [← hcontrZ]; exact encoderContrast_le_confidenceFrontier W hkZ hmassZ
  have hpsi : ∀ q ∈ Icc (0 : ℝ) (1 / 2), infoFrontier W q = bscFrontier ν q := by
    intro q hq; rw [infoFrontier_def, hA q hq, bscFrontier_eq_miCurve]
  have hqT : taskOptTransport W ν = 1 / 2 := by
    rw [← hr, taskOptTransport_bayesFloor hsymm, posScoreMass_def]
    have hfilt : Finset.univ.filter (fun d : Bool ↦ 0 < postScore W d) = {true} := by
      dsimp only [W]; ext d
      cases d
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Bool.false_eq_true, iff_false, not_lt, postScore_bsc, ↓reduceIte]; linarith
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true,
          postScore_bsc, ↓reduceIte]; linarith
    rw [hfilt, Finset.sum_singleton, obsWeight_bsc]
  have hqI : infoOptTransport W ν = 1 / 2 := by
    have hmin : minTargetInfo W ν = rateDistortion ν := by
      rw [← hr]; exact minTargetInfo_eq_rateDistortion hsymm le_rfl (bayesFloor_le_half W)
    let S := {q ∈ Icc (0 : ℝ) (1 / 2) | minTargetInfo W ν ≤ infoFrontier W q}
    have hhalf_mem : (1 / 2 : ℝ) ∈ S := by
      refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
      rw [hmin, hpsi (1 / 2) ⟨by norm_num, le_rfl⟩, bscFrontier_half]
    refine le_antisymm (csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ hhalf_mem) ?_
    refine le_csInf ⟨1 / 2, hhalf_mem⟩ fun q hq ↦ ?_
    by_contra hlt; push Not at hlt
    have hstrict := bscFrontier_strictMonoOn hν0 hν1 hq.1 ⟨by norm_num, le_rfl⟩ hlt
    rw [← hpsi q hq.1, bscFrontier_half, ← hmin] at hstrict; linarith [hq.2]
  exact ⟨hr, hA, hpsi, hqT, hqI⟩

end BoundaryBehavior

end Papers.arxiv_2610_00291
