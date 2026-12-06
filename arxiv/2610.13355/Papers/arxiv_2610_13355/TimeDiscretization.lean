module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.DiscreteGrid
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Temporal Central-Difference Discretization, Stability, and Convergence

Formalization of the temporal grid $t_n^N = n h$, backward time-shift operator $\tau_{-h}$,
piecewise-constant history interpolation $\mathrm{IP}_n$, generic Banach-valued
central-difference scheme with stability inequality and discrete geometric Grönwall estimate,
and specialization to the semi-discrete peridynamic operator $\vec{F}_\kappa$ from Pflug,
Stingl, and Zetzmann (`arXiv:2610.13355`), verified under standard Lean axioms.

## Source correspondence

- Central difference scheme, history interpolation $\mathrm{IP}_n$, backward shift $\tau_{-h}$,
  consistency residual, and reduced error (`\label{eqn:discrprob}`, `\label{eqn:defstabres}`,
  `\label{eqn:redfulldiscrsol}`, `\label{eqn:redfulldiscr}`, `\label{eqn:defediscr}`): Section 4
  (`cnt/fulldiscr.tex`, lines 1–67).
- Stability inequality (`\label{lemm:stabineq}`): Section 4 (`cnt/fulldiscr.tex`, lines 70–88).
- Discrete geometric Grönwall recurrence and convergence against semi-discrete solutions
  (`cnt/fulldiscr.tex`, lines 126–250).
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### 1. Uniform time grid and backward time-shift operator $\tau_{-h}$ -/

section TimeGridAndShift
/-- Discrete temporal grid node $t_n^N = \min(n (T / N), T) \in [0, T]$. -/
noncomputable def gridTime {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (_hN : 1 ≤ N) (n : ℕ) :
    Set.Icc (0 : ℝ) T :=
  ⟨min ((n : ℝ) * (T / N)) T,
    le_min (mul_nonneg (Nat.cast_nonneg n) (div_nonneg hT (Nat.cast_nonneg N))) hT,
    min_le_right _ _⟩
/-- Explicit coordinate formula for `gridTime`. -/
theorem gridTime_def {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (gridTime hT hN n).1 = min ((n : ℝ) * (T / N)) T := by rfl
/-- For $n \le N$, the grid time coordinate satisfies $(t_n^N)_1 = n (T / N)$. -/
theorem gridTime_val_of_le {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : n ≤ N) :
    (gridTime hT hN n).1 = (n : ℝ) * (T / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  exact min_eq_left <| (mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
    (div_nonneg hT hNpos.le)).trans_eq (mul_div_cancel₀ T hNpos.ne')
/-- The initial grid node `gridTime hT hN 0` equals $0$. -/
@[simp] theorem gridTime_zero {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) :
    gridTime hT hN 0 = ⟨0, le_rfl, hT⟩ := Subtype.ext (by simp [gridTime, hT])
/-- The terminal grid node `gridTime hT hN N` equals $T$. -/
@[simp] theorem gridTime_self {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) :
    gridTime hT hN N = ⟨T, hT, le_rfl⟩ := by
  apply Subtype.ext; have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [gridTime_val_of_le hT hN le_rfl, mul_div_cancel₀ T hNpos.ne']
/-- Adjacent grid spacing $(t_n^N)_1 - (t_{n-1}^N)_1 = T / N$ for $1 \le n \le N$. -/
theorem gridTime_sub_gridTime_prev {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) : (gridTime hT hN n).1 - (gridTime hT hN (n - 1)).1 = T / N := by
  rw [gridTime_val_of_le hT hN hnN, gridTime_val_of_le hT hN (by omega), Nat.cast_pred hn1]; ring
/-- Clamped backward time-shift argument $s \mapsto \max(-T, s - h) \in [-T, 0]$. -/
def timeShiftRightTime {T h : ℝ} (hT : 0 ≤ T) (_hh : 0 ≤ h) (s : Set.Icc (-T) (0 : ℝ)) :
    Set.Icc (-T) (0 : ℝ) :=
  ⟨max (-T) (s.1 - h), le_max_left _ _, max_le (neg_nonpos.mpr hT) (by linarith [s.2.2])⟩
/-- Continuity of `timeShiftRightTime` on $[-T, 0]$. -/
theorem continuous_timeShiftRightTime {T h : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) :
    Continuous (timeShiftRightTime hT hh) :=
  Continuous.subtype_mk (continuous_const.max (continuous_subtype_val.sub continuous_const)) _
/-- In the unshifted regime $s \ge -T + h$, `timeShiftRightTime` evaluates to $s - h$. -/
theorem timeShiftRightTime_of_ge {T h : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) {s : Set.Icc (-T) (0 : ℝ)}
    (hs : -T + h ≤ s.1) :
    timeShiftRightTime hT hh s = ⟨s.1 - h, by linarith, by linarith [s.2.2]⟩ :=
  Subtype.ext (max_eq_right (by linarith))
/-- In the clamped regime $s \le -T + h$, `timeShiftRightTime` evaluates to $-T$. -/
theorem timeShiftRightTime_of_le {T h : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) {s : Set.Icc (-T) (0 : ℝ)}
    (hs : s.1 ≤ -T + h) : timeShiftRightTime hT hh s = ⟨-T, le_rfl, neg_nonpos.mpr hT⟩ :=
  Subtype.ext (max_eq_left (by linarith))
section LinftyComp
variable {A : Type*} [MeasurableSpace A] {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
private noncomputable def linftyPtwCompFun (L : E →L[ℝ] G) (f : LinftyPtw A E) :
    LinftyPtw A G where
  toFun x := L (f x)
  stronglyMeasurable' := L.continuous.comp_stronglyMeasurable f.stronglyMeasurable
  bddAbove_range_nnnorm' := ⟨‖L‖₊ * ‖f‖₊, by
    rintro _ ⟨x, rfl⟩
    exact (L.le_opNNNorm (f x)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast LinftyPtw.norm_apply_le f x) zero_le)⟩
private theorem linftyPtwCompFun_apply (L : E →L[ℝ] G) (f : LinftyPtw A E) (x : A) :
    linftyPtwCompFun L f x = L (f x) := by rw [linftyPtwCompFun]; exact LinftyPtw.mk_apply _ _ _ x
/-- Continuous linear post-composition operator on `LinftyPtw`. -/
noncomputable def linftyPtwCompCLM (L : E →L[ℝ] G) : LinftyPtw A E →L[ℝ] LinftyPtw A G :=
  LinearMap.mkContinuous
    { toFun := linftyPtwCompFun L
      map_add' := fun _ _ ↦ LinftyPtw.ext fun _ ↦ by simp [linftyPtwCompFun_apply]
      map_smul' := fun _ _ ↦ LinftyPtw.ext fun _ ↦ by simp [linftyPtwCompFun_apply] }
    ‖L‖ (fun f ↦ LinftyPtw.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f)) fun x ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, linftyPtwCompFun_apply]
      exact (L.le_opNorm (f x)).trans
        (mul_le_mul_of_nonneg_left (LinftyPtw.norm_apply_le f x) (norm_nonneg L)))
/-- Pointwise evaluation of `linftyPtwCompCLM`. -/
@[simp] theorem linftyPtwCompCLM_apply (L : E →L[ℝ] G) (f : LinftyPtw A E) (x : A) :
    linftyPtwCompCLM L f x = L (f x) := by
  rw [linftyPtwCompCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    linftyPtwCompFun_apply]
end LinftyComp
/-- Compatibility of `linftyPtwCompCLM` with continuous-map embedding into `LinftyPtw`. -/
theorem linftyPtwCompCLM_ofContinuousMapCLM {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : E →L[ℝ] G) (f : C(X, E)) :
    linftyPtwCompCLM L (LinftyPtw.ofContinuousMapCLM f) =
      LinftyPtw.ofContinuousMapCLM ((⟨L, L.continuous⟩ : C(E, G)).comp f) := by ext x; simp
private noncomputable def timeShiftRightFun {T h : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h)
    {E : Type*} [NormedAddCommGroup E] (a : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E) :
    LinftyPtw (Set.Icc (-T) (0 : ℝ)) E where
  toFun s := a (timeShiftRightTime hT hh s)
  stronglyMeasurable' :=
    a.stronglyMeasurable.comp_measurable (continuous_timeShiftRightTime hT hh).measurable
  bddAbove_range_nnnorm' := ⟨‖a‖₊, by
    rintro _ ⟨s, rfl⟩; exact_mod_cast LinftyPtw.norm_apply_le a (timeShiftRightTime hT hh s)⟩
private theorem timeShiftRightFun_apply {T h : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h)
    {E : Type*} [NormedAddCommGroup E] (a : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E)
    (s : Set.Icc (-T) (0 : ℝ)) :
    timeShiftRightFun hT hh a s = a (timeShiftRightTime hT hh s) := by
  rw [timeShiftRightFun]; exact LinftyPtw.mk_apply _ _ _ s
section TimeShift
variable {T h : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Continuous linear backward time-shift $\tau_{-h}$ on $L^\infty_{\mathrm{ptw}}([-T, 0], E)$. -/
noncomputable def timeShiftRight :
    LinftyPtw (Set.Icc (-T) (0 : ℝ)) E →L[ℝ] LinftyPtw (Set.Icc (-T) (0 : ℝ)) E :=
  LinearMap.mkContinuous
    { toFun := timeShiftRightFun hT hh
      map_add' := fun _ _ ↦ LinftyPtw.ext fun _ ↦ by simp [timeShiftRightFun_apply]
      map_smul' := fun _ _ ↦ LinftyPtw.ext fun _ ↦ by simp [timeShiftRightFun_apply] }
    1 (fun a ↦ by
      rw [one_mul]; refine LinftyPtw.norm_le (norm_nonneg a) fun s ↦ ?_
      rw [LinearMap.coe_mk, AddHom.coe_mk, timeShiftRightFun_apply]
      exact LinftyPtw.norm_apply_le a _)
/-- Pointwise evaluation of `timeShiftRight`. -/
@[simp] theorem timeShiftRight_apply (a : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E)
    (s : Set.Icc (-T) (0 : ℝ)) : timeShiftRight hT hh a s = a (timeShiftRightTime hT hh s) := by
  rw [timeShiftRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    timeShiftRightFun_apply]
/-- Evaluation of `timeShiftRight` for $s \ge -T + h$. -/
theorem timeShiftRight_apply_of_ge (a : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E)
    {s : Set.Icc (-T) (0 : ℝ)} (hs : -T + h ≤ s.1) :
    timeShiftRight hT hh a s = a ⟨s.1 - h, by linarith, by linarith [s.2.2]⟩ := by
  rw [timeShiftRight_apply, timeShiftRightTime_of_ge hT hh hs]
/-- Evaluation of `timeShiftRight` for $s \le -T + h$. -/
theorem timeShiftRight_apply_of_le (a : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E)
    {s : Set.Icc (-T) (0 : ℝ)} (hs : s.1 ≤ -T + h) :
    timeShiftRight hT hh a s = a ⟨-T, le_rfl, neg_nonpos.mpr hT⟩ := by
  rw [timeShiftRight_apply, timeShiftRightTime_of_le hT hh hs]
/-- Norm non-expansiveness $\|\tau_{-h} a\|_{\sup} \le \|a\|_{\sup}$. -/
theorem norm_timeShiftRight_apply_le (a : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E) :
    ‖timeShiftRight hT hh a‖ ≤ ‖a‖ :=
  LinftyPtw.norm_le (norm_nonneg a) fun _ ↦ by
    simpa only [timeShiftRight_apply] using LinftyPtw.norm_apply_le a _
/-- Continuous linear backward time-shift operator $\tau_{-h}$ on $C([-T, 0], E)$. -/
noncomputable def timeShiftRightC0 :
    C(Set.Icc (-T) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-T) (0 : ℝ), E) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ a.comp ⟨timeShiftRightTime hT hh, continuous_timeShiftRightTime hT hh⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 (fun a ↦ by rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg a)]
                  exact fun s ↦ ContinuousMap.norm_coe_le_norm a _)
/-- Pointwise evaluation of `timeShiftRightC0`. -/
@[simp] theorem timeShiftRightC0_apply (a : C(Set.Icc (-T) (0 : ℝ), E))
    (s : Set.Icc (-T) (0 : ℝ)) : timeShiftRightC0 hT hh a s = a (timeShiftRightTime hT hh s) := by
  rfl
/-- Embedding `timeShiftRightC0` into $L^\infty_{\mathrm{ptw}}$ agrees with `timeShiftRight`. -/
theorem ofContinuousMapCLM_timeShiftRightC0 (a : C(Set.Icc (-T) (0 : ℝ), E)) :
    LinftyPtw.ofContinuousMapCLM (timeShiftRightC0 hT hh a) =
      timeShiftRight hT hh (LinftyPtw.ofContinuousMapCLM a) := by ext s; simp
end TimeShift
/-- Exact backward shift identity $\tau_{-h}(a_{t_n}) = a_{t_{n-1}}$ on $C([-T, 0], E)$. -/
theorem timeShiftRightC0_historyShift_gridTime {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : C(Set.Icc (0 : ℝ) T, E)) :
    timeShiftRightC0 hT (div_nonneg hT (Nat.cast_nonneg N))
        (historyShift a (gridTime hT hN n)) = historyShift a (gridTime hT hN (n - 1)) := by
  ext s; rw [timeShiftRightC0_apply]; have hh : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
  have htn := (gridTime hT hN n).2.2; have hdiff := gridTime_sub_gridTime_prev hT hN hn1 hnN
  rcases le_total s.1 (-(gridTime hT hN (n - 1)).1) with hs | hs
  · rw [historyShift_apply_of_le _ _ (max_le (by linarith) (by linarith)),
      historyShift_apply_of_le _ _ hs]
  · rw [timeShiftRightTime_of_ge hT hh (by linarith),
      historyShift_apply_of_ge _ _ (by dsimp; linarith),
      historyShift_apply_of_ge _ _ hs]; congr 1; exact Subtype.ext (by dsimp; linarith)
/-- Exact backward shift identity $\tau_{-h}(a_{t_n}) = a_{t_{n-1}}$ in
$L^\infty_{\mathrm{ptw}}$. -/
theorem timeShiftRight_ofContinuousMapCLM_historyShift_gridTime {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    (hN : 1 ≤ N) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : C(Set.Icc (0 : ℝ) T, E)) :
    timeShiftRight hT (div_nonneg hT (Nat.cast_nonneg N))
        (LinftyPtw.ofContinuousMapCLM (historyShift a (gridTime hT hN n))) =
      LinftyPtw.ofContinuousMapCLM (historyShift a (gridTime hT hN (n - 1))) := by
  rw [← ofContinuousMapCLM_timeShiftRightC0,
    timeShiftRightC0_historyShift_gridTime hT hN hn1 hnN a]
end TimeGridAndShift

/-! ### 2. Piecewise-constant history interpolation $\mathrm{IP}_n$ -/

section InterpHistory
/-- Piecewise-constant history interpolation $\mathrm{IP}_n$ into $L^\infty_{\mathrm{ptw}}$. -/
noncomputable def interpHistory {T : ℝ} (_hT : 0 ≤ T) (h : ℝ) (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) :
    LinftyPtw (Set.Icc (-T) (0 : ℝ)) E where
  toFun s := u 0 + ∑ k ∈ Finset.Ico 1 n,
    (Set.Ioc (-h * (k : ℝ)) (-h * ((k : ℝ) - 1))).indicator (fun _ ↦ u (n - k) - u 0) s.1
  stronglyMeasurable' := by
    have hsum : StronglyMeasurable (fun x : ℝ ↦ ∑ k ∈ Finset.Ico 1 n,
        (Set.Ioc (-h * (k : ℝ)) (-h * ((k : ℝ) - 1))).indicator
          (fun _ ↦ u (n - k) - u 0) x) := by
      simpa only [← Finset.sum_apply] using Finset.stronglyMeasurable_sum (Finset.Ico 1 n)
        fun _ _ ↦ stronglyMeasurable_const.indicator measurableSet_Ioc
    exact (stronglyMeasurable_const.add hsum).comp_measurable measurable_subtype_coe
  bddAbove_range_nnnorm' := ⟨‖u 0‖₊ + ∑ k ∈ Finset.Ico 1 n, ‖u (n - k) - u 0‖₊, by
    rintro _ ⟨s, rfl⟩
    refine (nnNorm_add_le _ _).trans (add_le_add le_rfl ((nnNorm_sum_le _ _).trans ?_))
    exact Finset.sum_le_sum fun k _ ↦ by rw [Set.indicator_apply]; split_ifs <;> simp⟩
/-- Explicit pointwise formula for `interpHistory`. -/
theorem interpHistory_def {T : ℝ} (hT : 0 ≤ T) (h : ℝ) (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) (s : Set.Icc (-T) (0 : ℝ)) :
    interpHistory hT h n u s = u 0 + ∑ k ∈ Finset.Ico 1 n,
      (Set.Ioc (-h * (k : ℝ)) (-h * ((k : ℝ) - 1))).indicator
        (fun _ ↦ u (n - k) - u 0) s.1 := by rw [interpHistory]; exact LinftyPtw.mk_apply _ _ _ s
/-- Prefix congruence: `interpHistory hT h n u` depends only on `u k` for $k < n$. -/
theorem interpHistory_congr {T : ℝ} (hT : 0 ≤ T) (h : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [NormedAddCommGroup E] {u v : ℕ → E}
    (huv : ∀ k < n, u k = v k) : interpHistory hT h n u = interpHistory hT h n v := by
  ext s; rw [interpHistory_def, interpHistory_def, huv 0 hn]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 := (Finset.mem_Ico.mp hk).1; have hkn := (Finset.mem_Ico.mp hk).2
  rw [huv (n - k) (by omega)]
/-- For $n \le 1$, `interpHistory` is constantly equal to `u 0`. -/
@[simp] theorem interpHistory_of_le_one {T : ℝ} (hT : 0 ≤ T) (h : ℝ) {n : ℕ} (hn : n ≤ 1)
    {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) (s : Set.Icc (-T) (0 : ℝ)) :
    interpHistory hT h n u s = u 0 := by
  rw [interpHistory_def, Finset.Ico_eq_empty_of_le hn, Finset.sum_empty, add_zero]
/-- On $(-h k, -h (k - 1)]$ ($1 \le k < n$, $h > 0$), `interpHistory` equals `u (n - k)`. -/
theorem interpHistory_of_mem_Ioc {T : ℝ} (hT : 0 ≤ T) {h : ℝ} (hh : 0 < h) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    {s : Set.Icc (-T) (0 : ℝ)} (hs : s.1 ∈ Set.Ioc (-h * (k : ℝ)) (-h * ((k : ℝ) - 1))) :
    interpHistory hT h n u s = u (n - k) := by
  rw [interpHistory_def,
    Finset.sum_eq_single k (fun j _ hjk ↦ Set.indicator_of_notMem (fun hj ↦ by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have : (j : ℝ) + 1 ≤ k := (by exact_mod_cast (hlt : j + 1 ≤ k))
        nlinarith [hs.2, hj.1]
      · have : (k : ℝ) + 1 ≤ j := (by exact_mod_cast (hgt : k + 1 ≤ j))
        nlinarith [hs.1, hj.2]) _)
    (fun hkmem ↦ absurd (Finset.mem_Ico.mpr ⟨hk1, hkn⟩) hkmem), Set.indicator_of_mem hs]; abel
/-- For $s \le -h (n - 1)$ with $0 \le h$, `interpHistory hT h n u` evaluates to `u 0`. -/
theorem interpHistory_of_le {T : ℝ} (hT : 0 ≤ T) {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    {s : Set.Icc (-T) (0 : ℝ)} (hs : s.1 ≤ -h * ((n - 1 : ℕ) : ℝ)) :
    interpHistory hT h n u s = u 0 := by
  rw [interpHistory_def, Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (fun hmem ↦ by
    have hkn : k ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_Ico.mp hk).2
    have hle : -h * ((n - 1 : ℕ) : ℝ) ≤ -h * (k : ℝ) :=
      mul_le_mul_of_nonpos_left (by exact_mod_cast hkn) (neg_nonpos.mpr hh)
    linarith [hmem.1]) _, add_zero]
/-- At $s = 0$, `interpHistory hT h n u` evaluates to `u (n - 1)` for $0 < h$ and $1 \le n$. -/
theorem interpHistory_apply_zero {T : ℝ} (hT : 0 ≤ T) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) :
    interpHistory hT h n u ⟨0, neg_nonpos.mpr hT, le_rfl⟩ = u (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact interpHistory_of_le_one hT h le_rfl u _
  · exact interpHistory_of_mem_Ioc hT hh le_rfl hgt u ⟨by simp [hh], by simp⟩
private theorem interpHistory_mem_or_le {T : ℝ} (h : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (s : Set.Icc (-T) (0 : ℝ)) : s.1 ≤ -h * ((n - 1 : ℕ) : ℝ) ∨
      ∃ k ∈ Finset.Ico 1 n, s.1 ∈ Set.Ioc (-h * (k : ℝ)) (-h * ((k : ℝ) - 1)) := by
  by_cases hs : s.1 ≤ -h * ((n - 1 : ℕ) : ℝ); · exact Or.inl hs
  right; push Not at hs
  have hn2 : 2 ≤ n := by
    by_contra hlt; obtain rfl : n = 1 := by omega
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero] at hs; linarith [s.2.2]
  let S : Finset ℕ := (Finset.Ico 1 n).filter (fun k ↦ s.1 ≤ -h * ((k : ℝ) - 1))
  have h1S : 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by simpa using s.2.2⟩
  let k : ℕ := S.max' ⟨1, h1S⟩; have hkS := S.max'_mem ⟨1, h1S⟩
  have hk_ico := (Finset.mem_filter.mp hkS).1
  refine ⟨k, hk_ico, ?_, (Finset.mem_filter.mp hkS).2⟩
  by_cases htop : k = n - 1; · rwa [htop]
  have hk1 : k + 1 ∈ Finset.Ico 1 n :=
    Finset.mem_Ico.mpr ⟨by omega, by have := (Finset.mem_Ico.mp hk_ico).2; omega⟩
  by_contra hnot
  have hle := S.le_max' (k + 1)
    (Finset.mem_filter.mpr ⟨hk1, by push Not at hnot; push_cast; linarith⟩)
  omega
/-- Image characterization `{interpHistory hT h n u s | s ∈ [-T, 0]} = {u k | k < n}`. -/
theorem range_interpHistory_eq {T : ℝ} (hT : 0 ≤ T) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n)
    (hnT : ((n - 1 : ℕ) : ℝ) * h ≤ T) {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) : Set.range (interpHistory hT h n u) = u '' ↑(Finset.range n) := by
  ext y; constructor
  · rintro ⟨s, rfl⟩; rcases interpHistory_mem_or_le h hn s with hs | ⟨k, hk, hmem⟩
    · exact ⟨0, by simp [Nat.pos_of_ne_zero (by omega : n ≠ 0)],
        (interpHistory_of_le hT hh.le n u hs).symm⟩
    · exact ⟨n - k,
        by simp only [Finset.mem_coe, Finset.mem_range]; have := Finset.mem_Ico.mp hk; omega,
        (interpHistory_of_mem_Ioc hT hh (Finset.mem_Ico.mp hk).1
          (Finset.mem_Ico.mp hk).2 u hmem).symm⟩
  · rintro ⟨m, hm, rfl⟩; simp only [Finset.mem_coe, Finset.mem_range] at hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact ⟨⟨-T, le_rfl, neg_nonpos.mpr hT⟩,
        interpHistory_of_le hT hh.le n u (by dsimp; nlinarith)⟩
    · let k : ℕ := n - m; have hk1 : 1 ≤ k := (by omega); have hkn : k < n := (by omega)
      have hk_pred : (k : ℝ) - 1 ≤ ((n - 1 : ℕ) : ℝ) := by
        have hr : ((k - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
          (by exact_mod_cast (by omega : k - 1 ≤ n - 1))
        rwa [Nat.cast_pred hk1] at hr
      have ht_mem : -h * ((k : ℝ) - 1) ∈ Set.Icc (-T) (0 : ℝ) := by
        have hk1r : (1 : ℝ) ≤ k := (by exact_mod_cast hk1)
        have hlo := mul_le_mul_of_nonpos_left hk_pred (neg_nonpos.mpr hh.le)
        exact ⟨by nlinarith, by nlinarith⟩
      refine ⟨⟨-h * ((k : ℝ) - 1), ht_mem⟩, ?_⟩
      simpa [show n - k = m by omega] using interpHistory_of_mem_Ioc hT hh hk1 hkn u
        (s := ⟨-h * ((k : ℝ) - 1), ht_mem⟩) ⟨by dsimp; linarith, le_rfl⟩
/-- Post-composing `interpHistory` with a continuous linear map acts on sequence values. -/
theorem linftyPtwCompCLM_interpHistory {T : ℝ} (hT : 0 ≤ T) (h : ℝ) (n : ℕ)
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : E →L[ℝ] G) (u : ℕ → E) :
    linftyPtwCompCLM L (interpHistory hT h n u) = interpHistory hT h n (fun k ↦ L (u k)) := by
  ext s; rw [linftyPtwCompCLM_apply, interpHistory_def, interpHistory_def, map_add, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp [map_sub]
/-- Reduction of the history stretch supremum of $\mathrm{IP}_n$ to the finite maximum. -/
theorem interpHistory_sup_discrStretch_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {hΩ_bdd : Bornology.IsBounded Ω} {κ : ℝ} {hκ : 0 < κ} {o : EuclideanSpace ℝ (Fin d)}
    {T h : ℝ} (hT : 0 ≤ T) (hh : 0 < h) (n : ℕ) (hnT : ((n - 1 : ℕ) : ℝ) * h ≤ T)
    (u : ℕ → DiscrSpace hΩ_bdd hκ o) (i j : ActiveIndex hΩ_bdd hκ o) :
    discrSupStretch (interpHistory hT h n u) i j =
      sSup ((fun k ↦ discrStretch (u k) i j) '' ↑(Finset.range (max 1 n))) := by
  rw [discrSupStretch_def]; rcases eq_or_ne n 0 with rfl | hn0
  · have : Nonempty (Set.Icc (-T) (0 : ℝ)) := ⟨⟨0, neg_nonpos.mpr hT, le_rfl⟩⟩; simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    change sSup (Set.range ((fun a ↦ discrStretch a i j) ∘ interpHistory hT h n u)) = _
    rw [max_eq_right hn1, Set.range_comp, range_interpHistory_eq hT hh hn1 hnT u,
      ← Set.image_comp]
    rfl
/-- `Finset.sup'` formulation of `interpHistory_sup_discrStretch_eq`. -/
theorem interpHistory_sup_discrStretch_eq_sup' {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {hΩ_bdd : Bornology.IsBounded Ω} {κ : ℝ} {hκ : 0 < κ} {o : EuclideanSpace ℝ (Fin d)}
    {T h : ℝ} (hT : 0 ≤ T) (hh : 0 < h) (n : ℕ) (hnT : ((n - 1 : ℕ) : ℝ) * h ≤ T)
    (u : ℕ → DiscrSpace hΩ_bdd hκ o) (i j : ActiveIndex hΩ_bdd hκ o) :
    discrSupStretch (interpHistory hT h n u) i j =
      (Finset.range (max 1 n)).sup' (by simp) (fun k ↦ discrStretch (u k) i j) := by
  rw [interpHistory_sup_discrStretch_eq hT hh n hnT u i j]
  exact (Finset.sup'_eq_csSup_image (Finset.range (max 1 n)) (by simp) _).symm
/-- Approximation bound between `interpHistory hT (T / N) n u` and $v_{t_{n-1}}$ for
$1 \le n \le N + 1$ when $v$ is $M_1$-Lipschitz in time. -/
theorem norm_interpHistory_sub_historyShift_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {n : ℕ} (hn_pos : 1 ≤ n) (hn_le : n ≤ N + 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℕ → E)
    (v : C(Set.Icc (0 : ℝ) T, E)) {M₁ : ℝ}
    (hv : ∀ t t' : Set.Icc (0 : ℝ) T, ‖v t - v t'‖ ≤ M₁ * |t.1 - t'.1|) :
    ‖interpHistory hT.le (T / N) n u -
        LinftyPtw.ofContinuousMapCLM (historyShift v (gridTime hT.le hN (n - 1)))‖ ≤
      M₁ * (T / N) + sSup ((fun k ↦ ‖u k - v (gridTime hT.le hN k)‖) '' Set.Iio n) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < T / N := div_pos hT hNpos
  have hM₁_nn : 0 ≤ M₁ := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) <| by
    simpa [abs_of_pos hT] using hv ⟨0, le_rfl, hT.le⟩ ⟨T, hT.le, le_rfl⟩) hT
  have hS_bdd : BddAbove ((fun k ↦ ‖u k - v (gridTime hT.le hN k)‖) '' Set.Iio n) :=
    ((Set.finite_lt_nat n).image _).bddAbove
  have hS_nn : 0 ≤ sSup ((fun k ↦ ‖u k - v (gridTime hT.le hN k)‖) '' Set.Iio n) :=
    le_trans (norm_nonneg _) (le_csSup hS_bdd ⟨0, hn_pos, rfl⟩)
  refine LinftyPtw.norm_le (add_nonneg (mul_nonneg hM₁_nn hh.le) hS_nn) fun s ↦ ?_
  rw [LinftyPtw.sub_apply, LinftyPtw.ofContinuousMapCLM_apply]
  have htn_prev := gridTime_val_of_le hT.le hN (by omega : n - 1 ≤ N)
  rcases interpHistory_mem_or_le (T / N) hn_pos s with hs | ⟨k, hk, hmem⟩
  · rw [interpHistory_of_le hT.le hh.le n u hs, historyShift_apply_of_le v _ (by linarith)]
    have h0 : ‖u 0 - v ⟨0, le_rfl, hT.le⟩‖ ≤
        sSup ((fun k ↦ ‖u k - v (gridTime hT.le hN k)‖) '' Set.Iio n) := by
      simpa only [gridTime_zero] using le_csSup hS_bdd ⟨0, hn_pos, rfl⟩
    linarith [mul_nonneg hM₁_nn hh.le]
  · have hk1 := (Finset.mem_Ico.mp hk).1; have hkn := (Finset.mem_Ico.mp hk).2
    have hge_tp : -(gridTime hT.le hN (n - 1)).1 ≤ s.1 := by
      have : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := (by exact_mod_cast Nat.le_pred_of_lt hkn)
      nlinarith [hmem.1]
    have htp_ub := (gridTime hT.le hN (n - 1)).2.2
    rw [interpHistory_of_mem_Ioc hT.le hh hk1 hkn u hmem, historyShift_apply_of_ge v _ hge_tp]
    let m : ℕ := n - k; have hm_lt : m < n := Nat.sub_lt (by omega) hk1
    have htm := gridTime_val_of_le hT.le hN (by omega : m ≤ N)
    have hm_real : (m : ℝ) = ((n - 1 : ℕ) : ℝ) - ((k : ℝ) - 1) := by
      have : (m : ℝ) + (k : ℝ) = (n : ℝ) := (by exact_mod_cast (by omega : m + k = n))
      rw [Nat.cast_pred hn_pos]; linarith
    let t_s : Set.Icc (0 : ℝ) T :=
      ⟨s.1 + (gridTime hT.le hN (n - 1)).1, by linarith, by linarith [s.2.2]⟩
    have hdt : |t_s.1 - (gridTime hT.le hN m).1| ≤ T / N := by
      change |(s.1 + (gridTime hT.le hN (n - 1)).1) - (gridTime hT.le hN m).1| ≤ T / N
      rw [htn_prev, htm, hm_real, show (s.1 + ((n - 1 : ℕ) : ℝ) * (T / N)) -
          (((n - 1 : ℕ) : ℝ) - ((k : ℝ) - 1)) * (T / N) = s.1 + (T / N) * ((k : ℝ) - 1) by ring,
        abs_le]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hv_diff : ‖v (gridTime hT.le hN m) - v t_s‖ ≤ M₁ * (T / N) :=
      (hv _ _).trans (by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hdt hM₁_nn)
    have hm_err := le_csSup hS_bdd ⟨m, hm_lt, rfl⟩
    calc ‖u m - v t_s‖ ≤
          ‖u m - v (gridTime hT.le hN m)‖ + ‖v (gridTime hT.le hN m) - v t_s‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ M₁ * (T / N) + sSup ((fun k ↦ ‖u k - v (gridTime hT.le hN k)‖) '' Set.Iio n) := by
          linarith
/-- `Finset.sup'` formulation of `norm_interpHistory_sub_historyShift_le`. -/
theorem norm_interpHistory_sub_historyShift_le_sup' {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {n : ℕ} (hn_pos : 1 ≤ n) (hn_le : n ≤ N + 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℕ → E)
    (v : C(Set.Icc (0 : ℝ) T, E)) {M₁ : ℝ}
    (hv : ∀ t t' : Set.Icc (0 : ℝ) T, ‖v t - v t'‖ ≤ M₁ * |t.1 - t'.1|) :
    ‖interpHistory hT.le (T / N) n u -
        LinftyPtw.ofContinuousMapCLM (historyShift v (gridTime hT.le hN (n - 1)))‖ ≤
      M₁ * (T / N) + (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ ‖u k - v (gridTime hT.le hN k)‖) := by
  have h := norm_interpHistory_sub_historyShift_le hT hN hn_pos hn_le u v hv
  rwa [← Finset.coe_range, ← Finset.sup'_eq_csSup_image (Finset.range n)
    (Finset.nonempty_range_iff.mpr (by omega)) (fun k ↦ ‖u k - v (gridTime hT.le hN k)‖)] at h
end InterpHistory

/-! ### 3. Generic central-difference scheme, stability, and discrete Grönwall engine -/

section GenericCentralDiff
/-- Ghost initial displacement $u^{-1, N} = u_0 - h v_0 + \frac{1}{2} h^2
(F(\mathrm{IP}_1(u_0)) + b(0))$. -/
noncomputable def centralDiffNegOne {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (_hN : 1 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E) (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) : E :=
  u₀ - (T / N) • v₀ + ((1 / 2 : ℝ) * (T / N) ^ 2) •
    (F (interpHistory hT (T / N) 1 fun _ ↦ u₀) + b ⟨0, le_rfl, hT⟩)
/-- Explicit formula for `centralDiffNegOne`. -/
theorem centralDiffNegOne_def {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E) (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) :
    centralDiffNegOne hT hN F b u₀ v₀ = u₀ - (T / N) • v₀ + ((1 / 2 : ℝ) * (T / N) ^ 2) •
      (F (interpHistory hT (T / N) 1 fun _ ↦ u₀) + b ⟨0, le_rfl, hT⟩) := by rfl

section SchemeDefs
variable {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E)
  (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E)
private noncomputable def centralDiffStepNext (u : ℕ → E) : ℕ → E
  | 0 => u₀
  | 1 => (2 : ℝ) • u₀ - centralDiffNegOne hT hN F b u₀ v₀ +
      ((T / N) ^ 2) • (F (interpHistory hT (T / N) 1 u) + b (gridTime hT hN 0))
  | m + 2 => (2 : ℝ) • u (m + 1) - u m +
      ((T / N) ^ 2) • (F (interpHistory hT (T / N) (m + 2) u) + b (gridTime hT hN (m + 1)))
private noncomputable def centralDiffPrefix : ℕ → (ℕ → E)
  | 0 => fun _ ↦ u₀
  | n + 1 => Function.update (centralDiffPrefix n) (n + 1)
      (centralDiffStepNext hT hN F b u₀ v₀ (centralDiffPrefix n) (n + 1))
private theorem centralDiffPrefix_eq_of_le : ∀ m k, k ≤ m →
    centralDiffPrefix hT hN F b u₀ v₀ m k = centralDiffPrefix hT hN F b u₀ v₀ k k
  | 0, _, hk => by obtain rfl : _ = 0 := Nat.le_zero.mp hk; rfl
  | m + 1, k, hk => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · rw [centralDiffPrefix, Function.update_of_ne (by omega)]
      exact centralDiffPrefix_eq_of_le m k (by omega)
/-- Central-difference discrete trajectory $(u^{n, N})_{n \in \mathbb{N}}$. -/
noncomputable def centralDiffSeq (n : ℕ) : E := centralDiffPrefix hT hN F b u₀ v₀ n n
/-- Initial value $u^{0, N} = u_0$ of the central-difference sequence. -/
@[simp] theorem centralDiffSeq_zero : centralDiffSeq hT hN F b u₀ v₀ 0 = u₀ := by rfl
/-- First step $u^{1, N}$ of the central-difference sequence using $u^{-1, N}$. -/
theorem centralDiffSeq_one : centralDiffSeq hT hN F b u₀ v₀ 1 =
    (2 : ℝ) • u₀ - centralDiffNegOne hT hN F b u₀ v₀ + ((T / N) ^ 2) •
      (F (interpHistory hT (T / N) 1 (centralDiffSeq hT hN F b u₀ v₀)) +
        b (gridTime hT hN 0)) := by
  have hip : interpHistory hT (T / N) 1 (centralDiffPrefix hT hN F b u₀ v₀ 0) =
      interpHistory hT (T / N) 1 (centralDiffSeq hT hN F b u₀ v₀) :=
    interpHistory_congr hT (T / N) le_rfl fun k hk ↦ by
      rw [Nat.lt_one_iff.mp hk, centralDiffSeq_zero]; rfl
  change Function.update (centralDiffPrefix hT hN F b u₀ v₀ 0) 1
      (centralDiffStepNext hT hN F b u₀ v₀ (centralDiffPrefix hT hN F b u₀ v₀ 0) 1) 1 = _
  rw [Function.update_self]; dsimp only [centralDiffStepNext]; rw [hip]
/-- General step recurrence $u^{m+2, N} = 2 u^{m+1, N} - u^{m, N} +
h^2 (F(\mathrm{IP}_{m+2}(u)) + b(t_{m+1}))$. -/
theorem centralDiffSeq_add_two (m : ℕ) : centralDiffSeq hT hN F b u₀ v₀ (m + 2) =
    (2 : ℝ) • centralDiffSeq hT hN F b u₀ v₀ (m + 1) - centralDiffSeq hT hN F b u₀ v₀ m +
      ((T / N) ^ 2) • (F (interpHistory hT (T / N) (m + 2) (centralDiffSeq hT hN F b u₀ v₀)) +
        b (gridTime hT hN (m + 1))) := by
  have hip : interpHistory hT (T / N) (m + 2) (centralDiffPrefix hT hN F b u₀ v₀ (m + 1)) =
      interpHistory hT (T / N) (m + 2) (centralDiffSeq hT hN F b u₀ v₀) :=
    interpHistory_congr hT (T / N) (by omega) fun k hk ↦
      centralDiffPrefix_eq_of_le hT hN F b u₀ v₀ (m + 1) k (Nat.le_of_lt_succ hk)
  change Function.update (centralDiffPrefix hT hN F b u₀ v₀ (m + 1)) (m + 2)
      (centralDiffStepNext hT hN F b u₀ v₀
        (centralDiffPrefix hT hN F b u₀ v₀ (m + 1)) (m + 2)) (m + 2) = _
  rw [Function.update_self]; dsimp only [centralDiffStepNext]
  rw [centralDiffPrefix_eq_of_le hT hN F b u₀ v₀ (m + 1) (m + 1) le_rfl,
    centralDiffPrefix_eq_of_le hT hN F b u₀ v₀ (m + 1) m (Nat.le_succ m), hip]; rfl
/-- First-order reduced central-difference state $\hat{u}^{n, N} \in E \times E$. -/
noncomputable def centralDiffReduced (n : ℕ) : E × E :=
  match n with
  | 0 => (centralDiffSeq hT hN F b u₀ v₀ 0,
      (T / N)⁻¹ • (centralDiffSeq hT hN F b u₀ v₀ 0 - centralDiffNegOne hT hN F b u₀ v₀))
  | m + 1 => (centralDiffSeq hT hN F b u₀ v₀ (m + 1),
      (T / N)⁻¹ • (centralDiffSeq hT hN F b u₀ v₀ (m + 1) - centralDiffSeq hT hN F b u₀ v₀ m))
/-- First component of `centralDiffReduced` equals `centralDiffSeq`. -/
@[simp] theorem centralDiffReduced_fst (n : ℕ) :
    (centralDiffReduced hT hN F b u₀ v₀ n).1 = centralDiffSeq hT hN F b u₀ v₀ n := by
  cases n <;> rfl
/-- Evaluation of `centralDiffReduced` at $n = 0$. -/
theorem centralDiffReduced_zero : centralDiffReduced hT hN F b u₀ v₀ 0 =
    (u₀, (T / N)⁻¹ • (u₀ - centralDiffNegOne hT hN F b u₀ v₀)) := by rfl
/-- Evaluation of `centralDiffReduced` at $n = m + 1$. -/
theorem centralDiffReduced_succ (m : ℕ) : centralDiffReduced hT hN F b u₀ v₀ (m + 1) =
    (centralDiffSeq hT hN F b u₀ v₀ (m + 1), (T / N)⁻¹ • (centralDiffSeq hT hN F b u₀ v₀ (m + 1) -
      centralDiffSeq hT hN F b u₀ v₀ m)) := by rfl
/-- Discretization error $e_n = U(t_n) - \hat{u}^{n, N} \in E \times E$. -/
noncomputable def centralDiffError (U : C1Space T (E × E)) (n : ℕ) : E × E :=
  U (gridTime hT hN n) - centralDiffReduced hT hN F b u₀ v₀ n
/-- Explicit formula for `centralDiffError`. -/
theorem centralDiffError_def (U : C1Space T (E × E)) (n : ℕ) :
    centralDiffError hT hN F b u₀ v₀ U n =
      U (gridTime hT hN n) - centralDiffReduced hT hN F b u₀ v₀ n := by rfl
end SchemeDefs

/-- Discrete one-step operator $\hat{G}_h((\phi, \psi), t) = (\psi(0), F(\tau_{-h}\phi) + b(t))$.
-/
noncomputable def centralDiffStepOp {T : ℝ} (hT : 0 ≤ T) {h : ℝ} (hh : 0 ≤ h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E) (b : C(Set.Icc (0 : ℝ) T, E))
    (Φ : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (E × E)) (t : Set.Icc (0 : ℝ) T) : E × E :=
  ((Φ ⟨0, neg_nonpos.mpr hT, le_rfl⟩).2,
    F (timeShiftRight hT hh (linftyPtwCompCLM (ContinuousLinearMap.fst ℝ E E) Φ)) + b t)
/-- Explicit formula for `centralDiffStepOp`. -/
theorem centralDiffStepOp_def {T : ℝ} (hT : 0 ≤ T) {h : ℝ} (hh : 0 ≤ h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E) (b : C(Set.Icc (0 : ℝ) T, E))
    (Φ : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (E × E)) (t : Set.Icc (0 : ℝ) T) :
    centralDiffStepOp hT hh F b Φ t = ((Φ ⟨0, neg_nonpos.mpr hT, le_rfl⟩).2,
      F (timeShiftRight hT hh (linftyPtwCompCLM (ContinuousLinearMap.fst ℝ E E) Φ)) + b t) := by
  rfl
/-- Consistency residual $K^{N, n} = \frac{1}{h}(U(t_{n-1}) - U(t_n)) +
\hat{G}_h(U_{t_n}, t_{n-1})$. -/
noncomputable def centralDiffResidual {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E) (b : C(Set.Icc (0 : ℝ) T, E))
    (U : C1Space T (E × E)) (n : ℕ) : E × E :=
  (T / N)⁻¹ • (U (gridTime hT hN (n - 1)) - U (gridTime hT hN n)) +
    centralDiffStepOp hT (div_nonneg hT (Nat.cast_nonneg N)) F b
      (LinftyPtw.ofContinuousMapCLM (historyShift U.toContinuousMap (gridTime hT hN n)))
      (gridTime hT hN (n - 1))
/-- Explicit formula for `centralDiffResidual`. -/
theorem centralDiffResidual_def {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E) (b : C(Set.Icc (0 : ℝ) T, E))
    (U : C1Space T (E × E)) (n : ℕ) :
    centralDiffResidual hT hN F b U n =
      (T / N)⁻¹ • (U (gridTime hT hN (n - 1)) - U (gridTime hT hN n)) +
        centralDiffStepOp hT (div_nonneg hT (Nat.cast_nonneg N)) F b
          (LinftyPtw.ofContinuousMapCLM (historyShift U.toContinuousMap (gridTime hT hN n)))
          (gridTime hT hN (n - 1)) := by rfl

section StabilityAndGronwall
/-- Evaluating `centralDiffStepOp` at $(U_{t_n}, t_{n-1})$ recovers
$(U_2(t_n), F((U_1)_{t_{n-1}}) + b(t_{n-1}))$ for $1 \le n \le N$. -/
theorem centralDiffStepOp_historyShift_gridTime {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E) (b : C(Set.Icc (0 : ℝ) T, E))
    (U : C1Space T (E × E)) :
    centralDiffStepOp hT (div_nonneg hT (Nat.cast_nonneg N)) F b
        (LinftyPtw.ofContinuousMapCLM (historyShift U.toContinuousMap (gridTime hT hN n)))
        (gridTime hT hN (n - 1)) =
      ((U (gridTime hT hN n)).2, F (LinftyPtw.ofContinuousMapCLM (historyShift
        (ContinuousMap.fst.comp U.toContinuousMap) (gridTime hT hN (n - 1)))) +
        b (gridTime hT hN (n - 1))) := by
  rw [centralDiffStepOp_def, LinftyPtw.ofContinuousMapCLM_apply, historyShift_apply_zero,
    linftyPtwCompCLM_ofContinuousMapCLM, ContinuousLinearMap.comp_historyShift,
    timeShiftRight_ofContinuousMapCLM_historyShift_gridTime hT hN hn1 hnN]; rfl
private theorem centralDiffReduced_step_identity {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {n : ℕ} (hn1 : 1 ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E) (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) :
    let h := T / N; let uRed := centralDiffReduced hT.le hN F b u₀ v₀
    uRed (n - 1) - uRed n + h • ((uRed n).2,
      F (interpHistory hT.le h n (centralDiffSeq hT.le hN F b u₀ v₀)) +
        b (gridTime hT.le hN (n - 1))) = 0 := by
  have hNpos : (0 : ℝ) < N := (by exact_mod_cast hN)
  have hh_ne : T / N ≠ 0 := (div_pos hT hNpos).ne'
  rcases n with _ | m; · omega
  rw [Nat.add_sub_cancel]; set u := centralDiffSeq hT.le hN F b u₀ v₀
  set uRed := centralDiffReduced hT.le hN F b u₀ v₀
  have hcancel : ∀ x : E, (T / N)⁻¹ • ((T / N) ^ 2 • x) = (T / N) • x := fun x ↦ by
    rw [smul_smul, sq, ← mul_assoc, inv_mul_cancel₀ hh_ne, one_mul]
  ext
  · change (uRed m).1 - (uRed (m + 1)).1 + (T / N) • (uRed (m + 1)).2 = 0
    dsimp only [uRed]
    rw [centralDiffReduced_fst, centralDiffReduced_fst, centralDiffReduced_succ]
    simp only [smul_smul, mul_inv_cancel₀ hh_ne, one_smul]; abel
  · cases m with
    | zero =>
      change (uRed 0).2 - (uRed 1).2 + (T / N) •
        (F (interpHistory hT.le (T / N) 1 u) + b (gridTime hT.le hN 0)) = 0
      dsimp only [uRed, u]; rw [centralDiffReduced_zero, centralDiffReduced_succ,
        centralDiffSeq_zero, centralDiffSeq_one, ← smul_sub, add_sub_right_comm,
        sub_add_eq_sub_sub, smul_sub, hcancel, show (u₀ - centralDiffNegOne hT.le hN F b u₀ v₀) -
          ((2 : ℝ) • u₀ - centralDiffNegOne hT.le hN F b u₀ v₀ - u₀) = 0 by rw [two_smul]; abel,
        smul_zero, zero_sub, neg_add_cancel]
    | succ m =>
      change (uRed (m + 1)).2 - (uRed (m + 2)).2 + (T / N) •
        (F (interpHistory hT.le (T / N) (m + 2) u) + b (gridTime hT.le hN (m + 1))) = 0
      dsimp only [uRed, u]; rw [centralDiffReduced_succ, centralDiffReduced_succ,
        centralDiffSeq_add_two, ← smul_sub, add_sub_right_comm, sub_add_eq_sub_sub, smul_sub,
        hcancel, show (u (m + 1) - u m) - ((2 : ℝ) • u (m + 1) - u m - u (m + 1)) = 0 by
          rw [two_smul]; abel, smul_zero, zero_sub, neg_add_cancel]
/-- Abstract stability inequality for the central-difference scheme over an arbitrary normed space
$E$: $(1 - h)\|e_n\| \le h\|K^{N, n}\| + \|e_{n-1}\| +
h L_F \|\mathrm{IP}_n(u) - (U_1)_{t_{n-1}}\|_{\sup}$ for $1 \le n \le N$. -/
theorem stability_ineq_centralDiff {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E} {L_F : ℝ≥0} (hLip : LipschitzWith L_F F)
    (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) (U : C1Space T (E × E)) :
    let h := T / N
    (1 - h) * ‖centralDiffError hT.le hN F b u₀ v₀ U n‖ ≤
      h * ‖centralDiffResidual hT.le hN F b U n‖ +
        ‖centralDiffError hT.le hN F b u₀ v₀ U (n - 1)‖ +
        h * (L_F : ℝ) * ‖interpHistory hT.le h n (centralDiffSeq hT.le hN F b u₀ v₀) -
          LinftyPtw.ofContinuousMapCLM (historyShift (ContinuousMap.fst.comp U.toContinuousMap)
            (gridTime hT.le hN (n - 1)))‖ := by
  have hNpos : (0 : ℝ) < N := (by exact_mod_cast hN); have hh_pos : 0 < T / N := div_pos hT hNpos
  set h := T / N; set uSeq := centralDiffSeq hT.le hN F b u₀ v₀
  set uRed := centralDiffReduced hT.le hN F b u₀ v₀
  set e := centralDiffError hT.le hN F b u₀ v₀ U; set K := centralDiffResidual hT.le hN F b U n
  set ip := interpHistory hT.le h n uSeq
  set hist := LinftyPtw.ofContinuousMapCLM
    (historyShift (ContinuousMap.fst.comp U.toContinuousMap) (gridTime hT.le hN (n - 1)))
  have hK : h • K = (U (gridTime hT.le hN (n - 1)) - U (gridTime hT.le hN n)) +
      h • ((U (gridTime hT.le hN n)).2, F hist + b (gridTime hT.le hN (n - 1))) := by
    dsimp only [K]; rw [centralDiffResidual_def, smul_add, smul_smul, mul_inv_cancel₀ hh_pos.ne',
      one_smul, centralDiffStepOp_historyShift_gridTime hT.le hN hn1 hnN F b U]
  have he_eq : e n = e (n - 1) - h • K +
      h • ((U (gridTime hT.le hN n)).2 - (uRed n).2, F hist - F ip) := by
    have h1 := congrArg (fun z ↦ (U (gridTime hT.le hN n) - uRed n) - z)
      (centralDiffReduced_step_identity hT hN hn1 F b u₀ v₀)
    rw [sub_zero] at h1
    change U (gridTime hT.le hN n) - uRed n = (U (gridTime hT.le hN (n - 1)) - uRed (n - 1)) -
      h • K + h • ((U (gridTime hT.le hN n)).2 - (uRed n).2, F hist - F ip)
    rw [← h1, hK]; dsimp only [uRed, ip, uSeq]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_sub, smul_add] <;> abel
  have hcomp2 : ‖F hist - F ip‖ ≤ (L_F : ℝ) * ‖ip - hist‖ := by
    rw [norm_sub_rev (F hist) (F ip)]; simpa only [dist_eq_norm] using hLip.dist_le_mul ip hist
  have hpair : ‖((U (gridTime hT.le hN n)).2 - (uRed n).2, F hist - F ip)‖ ≤
      ‖e n‖ + (L_F : ℝ) * ‖ip - hist‖ :=
    max_le ((le_max_right _ _).trans
        (le_add_of_nonneg_right (mul_nonneg L_F.coe_nonneg (norm_nonneg _))))
      (hcomp2.trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hnorm_e : ‖e n‖ ≤ ‖e (n - 1)‖ + h * ‖K‖ + h * (‖e n‖ + (L_F : ℝ) * ‖ip - hist‖) := by
    calc ‖e n‖ = ‖(e (n - 1) - h • K) +
            h • ((U (gridTime hT.le hN n)).2 - (uRed n).2, F hist - F ip)‖ := by rw [he_eq]
      _ ≤ ‖e (n - 1) - h • K‖ +
            ‖h • ((U (gridTime hT.le hN n)).2 - (uRed n).2, F hist - F ip)‖ := norm_add_le _ _
      _ ≤ (‖e (n - 1)‖ + ‖h • K‖) + h * (‖e n‖ + (L_F : ℝ) * ‖ip - hist‖) :=
          add_le_add (norm_sub_le _ _) (by
            rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
            exact mul_le_mul_of_nonneg_left hpair hh_pos.le)
      _ = ‖e (n - 1)‖ + h * ‖K‖ + h * (‖e n‖ + (L_F : ℝ) * ‖ip - hist‖) := by
          rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
  linarith
/-- Discrete geometric Grönwall recurrence sequence $(a_n)_{n \in \mathbb{N}}$. -/
noncomputable def discreteGronwallSeq (h L_F K M a₀ : ℝ) : ℕ → ℝ
  | 0 => a₀
  | n + 1 =>
      (1 - h)⁻¹ * (h * K + h * L_F * M + (1 + h * L_F) * discreteGronwallSeq h L_F K M a₀ n)
/-- Base value of `discreteGronwallSeq` at $n = 0$. -/
@[simp] theorem discreteGronwallSeq_zero (h L_F K M a₀ : ℝ) :
    discreteGronwallSeq h L_F K M a₀ 0 = a₀ := by rfl
/-- Step recurrence of `discreteGronwallSeq`. -/
@[simp] theorem discreteGronwallSeq_succ (h L_F K M a₀ : ℝ) (n : ℕ) :
    discreteGronwallSeq h L_F K M a₀ (n + 1) = (1 - h)⁻¹ *
      (h * K + h * L_F * M + (1 + h * L_F) * discreteGronwallSeq h L_F K M a₀ n) := by rfl
private theorem discreteGronwallSeq_nonneg_and_mono {h L_F K M a₀ : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h < 1) (hL : 0 ≤ L_F) (hK : 0 ≤ K) (hM : 0 ≤ M) (ha₀ : 0 ≤ a₀) :
    ∀ n, 0 ≤ discreteGronwallSeq h L_F K M a₀ n ∧
      discreteGronwallSeq h L_F K M a₀ n ≤ discreteGronwallSeq h L_F K M a₀ (n + 1) := by
  have h1h_pos : 0 < 1 - h := sub_pos.mpr hh1
  have hinv_ge1 : 1 ≤ (1 - h)⁻¹ := (one_le_inv₀ h1h_pos).mpr (sub_le_self 1 hh0)
  intro n; induction n with
  | zero =>
    rw [discreteGronwallSeq_zero, discreteGronwallSeq_succ]
    have hnum : a₀ ≤ h * K + h * L_F * M + (1 + h * L_F) * a₀ := by
      nlinarith [mul_nonneg hh0 hK, mul_nonneg (mul_nonneg hh0 hL) hM,
        mul_nonneg (mul_nonneg hh0 hL) ha₀]
    exact ⟨ha₀, (mul_le_mul_of_nonneg_right hinv_ge1 ha₀).trans' (by linarith) |>.trans
      (mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr h1h_pos.le))⟩
  | succ n ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩; rw [discreteGronwallSeq_succ, discreteGronwallSeq_succ]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih.2 (by nlinarith [mul_nonneg hh0 hL])))
      (inv_nonneg.mpr h1h_pos.le)
/-- Closed-form geometric formula for `discreteGronwallSeq`. -/
theorem discreteGronwallSeq_eq {h L_F K M a₀ : ℝ} (hh1 : h ≠ 1) (hL : 0 ≤ L_F) (n : ℕ) :
    discreteGronwallSeq h L_F K M a₀ n =
      (a₀ + (K + L_F * M) / (1 + L_F)) * ((1 + h * L_F) / (1 - h)) ^ n -
        (K + L_F * M) / (1 + L_F) := by
  have h1h_ne : 1 - h ≠ 0 := sub_ne_zero.mpr (Ne.symm hh1)
  have h1L_ne : 1 + L_F ≠ 0 := (by linarith)
  let aStar : ℝ := -(K + L_F * M) / (1 + L_F)
  have hshift : ∀ m, discreteGronwallSeq h L_F K M a₀ m - aStar =
      (a₀ - aStar) * ((1 + h * L_F) / (1 - h)) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [discreteGronwallSeq_succ, show (1 - h)⁻¹ * (h * K + h * L_F * M + (1 + h * L_F) *
        discreteGronwallSeq h L_F K M a₀ m) - aStar = ((1 + h * L_F) / (1 - h)) *
          (discreteGronwallSeq h L_F K M a₀ m - aStar) by
        dsimp only [aStar]; field_simp [h1h_ne, h1L_ne]; ring, ih, pow_succ]; ring
  rw [eq_add_of_sub_eq' (hshift n)]; dsimp only [aStar]; ring
/-- Exponential growth bound $((1 + h L_F) / (1 - h))^n \le \exp(T (L_F + 2))$. -/
theorem pow_one_add_mul_div_one_sub_le_exp {h L_F T : ℝ} {n : ℕ}
    (hh0 : 0 ≤ h) (hh_half : h ≤ 1 / 2) (hL : 0 ≤ L_F) (hnT : (n : ℝ) * h ≤ T) :
    ((1 + h * L_F) / (1 - h)) ^ n ≤ Real.exp (T * (L_F + 2)) := by
  have h1h_pos : 0 < 1 - h := (by linarith)
  have hinv_le : (1 - h)⁻¹ ≤ 1 + 2 * h := by rw [inv_le_iff_one_le_mul₀ h1h_pos]; nlinarith
  have hbase_le : (1 + h * L_F) / (1 - h) ≤ Real.exp (h * (L_F + 2)) := by
    rw [div_eq_mul_inv, show h * (L_F + 2) = h * L_F + 2 * h by ring, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (h * L_F)])
      (hinv_le.trans (by linarith [Real.add_one_le_exp (2 * h)])) (inv_nonneg.mpr h1h_pos.le)
      (Real.exp_nonneg _)
  calc ((1 + h * L_F) / (1 - h)) ^ n ≤ (Real.exp (h * (L_F + 2))) ^ n :=
        pow_le_pow_left₀ (div_nonneg (by positivity) h1h_pos.le) hbase_le n
    _ = Real.exp ((n : ℝ) * h * (L_F + 2)) :=
        (Real.exp_nat_mul _ n).symm.trans (congrArg Real.exp (by ring))
    _ ≤ Real.exp (T * (L_F + 2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hnT (by linarith))
/-- Discrete geometric Grönwall inequality for step recurrences with running past maximum. -/
theorem discrete_geometric_gronwall {N : ℕ} {h L_F K M : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h < 1) (hL : 0 ≤ L_F) (hK : 0 ≤ K) (hM : 0 ≤ M)
    {e : ℕ → ℝ} (he0 : 0 ≤ e 0)
    (hrec : ∀ n (hn1 : 1 ≤ n), n ≤ N → (1 - h) * e n ≤ h * K + e (n - 1) +
      h * L_F * (M + (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega)) e)) :
    ∀ n ≤ N, e n ≤ (e 0 + (K + L_F * M) / (1 + L_F)) * ((1 + h * L_F) / (1 - h)) ^ n -
      (K + L_F * M) / (1 + L_F) := by
  let a := discreteGronwallSeq h L_F K M (e 0)
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun n ↦
    (discreteGronwallSeq_nonneg_and_mono hh0 hh1 hL hK hM he0 n).2
  have h1h_pos : 0 < 1 - h := sub_pos.mpr hh1
  have hle_a : ∀ n ≤ N, e n ≤ a n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN; rcases Nat.eq_zero_or_pos n with rfl | hn_pos; · exact le_rfl
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hm_le : m ≤ N := Nat.le_of_succ_le hnN
      have hsup_le : (Finset.range (m + 1)).sup' (by simp) e ≤ a m :=
        Finset.sup'_le _ _ fun j hj ↦ (ih j (Finset.mem_range.mp hj)
          ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hm_le)).trans
            (ha_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      have hstep := hrec (m + 1) (by omega) hnN; rw [Nat.add_sub_cancel] at hstep
      refine le_of_mul_le_mul_left ?_ h1h_pos
      calc (1 - h) * e (m + 1) ≤ h * K + e m + h * L_F * (M + (Finset.range (m + 1)).sup'
            (by simp) e) := hstep
        _ ≤ h * K + a m + h * L_F * (M + a m) := add_le_add
            (add_le_add le_rfl (ih m (Nat.lt_succ_self m) hm_le))
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsup_le) (mul_nonneg hh0 hL))
        _ = (1 - h) * a (m + 1) := by
            dsimp only [a]; rw [discreteGronwallSeq_succ, mul_inv_cancel_left₀ h1h_pos.ne']; ring
  intro n hnN; exact (hle_a n hnN).trans_eq (discreteGronwallSeq_eq hh1.ne hL n)
/-- Exponential form of `discrete_geometric_gronwall` when $0 \le h \le 1/2$ and $N h \le T$. -/
theorem discrete_geometric_gronwall_exp {N : ℕ} {h L_F K M T : ℝ}
    (hh0 : 0 ≤ h) (hh_half : h ≤ 1 / 2) (hL : 0 ≤ L_F) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hNT : (N : ℝ) * h ≤ T) {e : ℕ → ℝ} (he0 : 0 ≤ e 0)
    (hrec : ∀ n (hn1 : 1 ≤ n), n ≤ N → (1 - h) * e n ≤ h * K + e (n - 1) +
      h * L_F * (M + (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega)) e)) :
    ∀ n ≤ N, e n ≤ (e 0 + (K + L_F * M) / (1 + L_F)) * Real.exp (T * (L_F + 2)) -
      (K + L_F * M) / (1 + L_F) := by
  have hgron := discrete_geometric_gronwall hh0 (by linarith) hL hK hM he0 hrec
  intro n hnN; exact (hgron n hnN).trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (pow_one_add_mul_div_one_sub_le_exp hh0 hh_half hL
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hnN) hh0).trans hNT))
    (add_nonneg he0 (div_nonneg (add_nonneg hK (mul_nonneg hL hM)) (by linarith)))) _)
end StabilityAndGronwall

section ConvergenceEngine
/-- Initial-step central-difference error bound $\|e_0\| \le \frac{1}{2} h ((L_F + 1) R)$. -/
theorem norm_centralDiffError_zero_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E} {L_F : ℝ≥0} (hLip : LipschitzWith L_F F)
    (hF0 : F 0 = 0) (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) {U : C1Space T (E × E)}
    (hU : IsReducedMemorySol hT.le 1 (F ∘ LinftyPtw.ofContinuousMapCLM) b u₀ v₀ U)
    {R : ℝ} (hR : ‖u₀‖ + ‖v₀‖ + ‖b‖ ≤ R) :
    ‖centralDiffError hT.le hN F b u₀ v₀ U 0‖ ≤
      (1 / 2 : ℝ) * (T / N) * (((L_F : ℝ) + 1) * R) := by
  have hNpos : (0 : ℝ) < N := (by exact_mod_cast hN); have hh_pos : 0 < T / N := div_pos hT hNpos
  set ip0 := interpHistory hT.le (T / N) 1 fun _ ↦ u₀; set z := F ip0 + b ⟨0, le_rfl, hT.le⟩
  have herr0 : centralDiffError hT.le hN F b u₀ v₀ U 0 = (0, ((1 / 2 : ℝ) * (T / N)) • z) := by
    rw [centralDiffError_def, gridTime_zero, hU.2, centralDiffReduced_zero, centralDiffNegOne_def]
    ext; · simp
    · change v₀ - (T / N)⁻¹ • (u₀ - (u₀ - (T / N) • v₀ + ((1 / 2 : ℝ) * (T / N) ^ 2) • z)) = _
      rw [show u₀ - (u₀ - (T / N) • v₀ + ((1 / 2 : ℝ) * (T / N) ^ 2) • z) =
          (T / N) • v₀ - ((1 / 2 : ℝ) * (T / N) ^ 2) • z by abel, smul_sub, smul_smul,
        inv_mul_cancel₀ hh_pos.ne', one_smul, smul_smul,
        show (T / N)⁻¹ * ((1 / 2 : ℝ) * (T / N) ^ 2) = (1 / 2 : ℝ) * (T / N) by
          field_simp [hh_pos.ne']]; abel
  have hip_norm : ‖ip0‖ ≤ ‖u₀‖ := LinftyPtw.norm_le (norm_nonneg u₀) fun _ ↦ by
    rw [interpHistory_of_le_one hT.le (T / N) le_rfl]
  have hF_norm : ‖F ip0‖ ≤ (L_F : ℝ) * ‖u₀‖ := by
    have hlip := hLip.dist_le_mul ip0 0
    simp only [hF0, dist_zero_right] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hip_norm L_F.coe_nonneg)
  have hsum_norm : ‖z‖ ≤ ((L_F : ℝ) + 1) * R := by
    have := ContinuousMap.norm_coe_le_norm b ⟨0, le_rfl, hT.le⟩
    exact (norm_add_le _ _).trans
      (by nlinarith [L_F.coe_nonneg, norm_nonneg u₀, norm_nonneg v₀, norm_nonneg b])
  rw [herr0, Prod.norm_def, norm_zero, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) hh_pos.le),
    max_eq_right (mul_nonneg (mul_nonneg (by norm_num) hh_pos.le) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left hsum_norm (mul_nonneg (by norm_num) hh_pos.le)
private theorem norm_historyShift_sub_of_lipschitz {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (v : C(Set.Icc (0 : ℝ) T, E)) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hv : ∀ s s' : Set.Icc (0 : ℝ) T, ‖v s - v s'‖ ≤ M₁ * |s.1 - s'.1|)
    (t t' : Set.Icc (0 : ℝ) T) : ‖historyShift v t - historyShift v t'‖ ≤ M₁ * |t.1 - t'.1| := by
  rw [ContinuousMap.norm_le _ (mul_nonneg hM₁ (abs_nonneg _))]; intro s
  change ‖historyShift v t s - historyShift v t' s‖ ≤ M₁ * |t.1 - t'.1|
  rcases le_total s.1 (-t.1) with hs1 | hs1 <;> rcases le_total s.1 (-t'.1) with hs2 | hs2
  · rw [historyShift_apply_of_le v t hs1, historyShift_apply_of_le v t' hs2, sub_self, norm_zero]
    exact mul_nonneg hM₁ (abs_nonneg _)
  · rw [historyShift_apply_of_le v t hs1, historyShift_apply_of_ge v t' hs2]
    exact (hv _ _).trans (mul_le_mul_of_nonneg_left (by
      change |(0 : ℝ) - (s.1 + t'.1)| ≤ |t.1 - t'.1|
      rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      exact (le_abs_self (t'.1 - t.1)).trans' (by linarith) |>.trans (abs_sub_comm t'.1 t.1).le)
      hM₁)
  · rw [historyShift_apply_of_ge v t hs1, historyShift_apply_of_le v t' hs2]
    exact (hv _ _).trans (mul_le_mul_of_nonneg_left (by
      change |(s.1 + t.1) - (0 : ℝ)| ≤ |t.1 - t'.1|; rw [sub_zero, abs_of_nonneg (by linarith)]
      exact (le_abs_self (t.1 - t'.1)).trans' (by linarith)) hM₁)
  · rw [historyShift_apply_of_ge v t hs1, historyShift_apply_of_ge v t' hs2]
    exact (hv _ _).trans_eq (congrArg (M₁ * ·) (by dsimp; ring))
/-- Consistency residual bound $\|K^{N, n}\| \le (1 + L_F) M_1 h + \omega_b$. -/
theorem norm_centralDiffResidual_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E} {L_F : ℝ≥0} (hLip : LipschitzWith L_F F)
    (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) {U : C1Space T (E × E)}
    (hU : IsReducedMemorySol hT.le 1 (F ∘ LinftyPtw.ofContinuousMapCLM) b u₀ v₀ U)
    {M₁ ω_b : ℝ} (hM₁ : 0 ≤ M₁) (hω_b : 0 ≤ ω_b)
    (hU_lip : ∀ t t' : Set.Icc (0 : ℝ) T, ‖U t - U t'‖ ≤ M₁ * |t.1 - t'.1|)
    (hb_osc : ∀ t t' : Set.Icc (0 : ℝ) T, |t.1 - t'.1| ≤ T / N → ‖b t - b t'‖ ≤ ω_b) :
    ‖centralDiffResidual hT.le hN F b U n‖ ≤ (1 + (L_F : ℝ)) * M₁ * (T / N) + ω_b := by
  have hNpos : (0 : ℝ) < N := (by exact_mod_cast hN); have hh_pos : 0 < T / N := div_pos hT hNpos
  set t₀ := gridTime hT.le hN (n - 1); set t₁ := gridTime hT.le hN n
  have ht_diff : t₁.1 - t₀.1 = T / N := gridTime_sub_gridTime_prev hT.le hN hn1 hnN
  have ht_le : t₀.1 ≤ t₁.1 := (by linarith)
  have hint01 := intervalIntegrable_extend_Icc U.derivMap t₀ t₁
  have hsub_int :
      U t₁ - U t₀ = ∫ s in t₀.1..t₁.1, Function.extend Subtype.val U.derivMap 0 s := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_extend_Icc U.derivMap ⟨0, le_rfl, hT.le⟩ t₀) hint01).symm
    rw [show U t₁ - U t₀ = (U t₁ - U ⟨0, le_rfl, hT.le⟩) - (U t₀ - U ⟨0, le_rfl, hT.le⟩) by abel,
      C1Space.ftc hT U t₁, C1Space.ftc hT U t₀, hadj]; abel
  set u₁ := ContinuousMap.fst.comp U.toContinuousMap
  set Fh : Set.Icc (0 : ℝ) T → E := fun t ↦ F (LinftyPtw.ofContinuousMapCLM (historyShift u₁ t))
  let c : E × E := centralDiffStepOp hT.le hh_pos.le F b
    (LinftyPtw.ofContinuousMapCLM (historyShift U.toContinuousMap t₁)) t₀
  have hc_eq : c = ((U t₁).2, Fh t₀ + b t₀) :=
    centralDiffStepOp_historyShift_gridTime hT.le hN hn1 hnN F b U
  have hres_int : centralDiffResidual hT.le hN F b U n =
      (T / N)⁻¹ • ∫ s in t₀.1..t₁.1, (c - Function.extend Subtype.val U.derivMap 0 s) := by
    rw [centralDiffResidual_def]; change (T / N)⁻¹ • (U t₀ - U t₁) + c = _
    rw [← show (U t₀ - U t₁) + (T / N) • c =
          ∫ s in t₀.1..t₁.1, (c - Function.extend Subtype.val U.derivMap 0 s) by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hint01,
          intervalIntegral.integral_const, ht_diff, ← hsub_int]; abel,
      smul_add, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
  have hpt : ∀ s ∈ Set.uIoc t₀.1 t₁.1, ‖c - Function.extend Subtype.val U.derivMap 0 s‖ ≤
      (1 + (L_F : ℝ)) * M₁ * (T / N) + ω_b := by
    intro s hs; rw [Set.uIoc_of_le ht_le] at hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨t₀.2.1.trans hs.1.le, hs.2.trans t₁.2.2⟩
    let s' : Set.Icc (0 : ℝ) T := ⟨s, hsIcc⟩
    rw [extend_Icc_of_mem U.derivMap hsIcc, hU.1 s', hc_eq,
      Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    have hdt1 : |t₁.1 - s'.1| ≤ T / N := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hdt0 : |t₀.1 - s'.1| ≤ T / N := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 : ‖(U t₁).2 - (U s').2‖ ≤ M₁ * (T / N) := (le_max_right ‖(U t₁).1 - (U s').1‖ _).trans
      ((hU_lip t₁ s').trans (mul_le_mul_of_nonneg_left hdt1 hM₁))
    have hF : ‖Fh t₀ - Fh s'‖ ≤ (L_F : ℝ) * M₁ * (T / N) := by
      have hhist := (norm_historyShift_sub_of_lipschitz u₁ hM₁
        (fun a a' ↦ (le_max_left _ ‖(U a).2 - (U a').2‖).trans (hU_lip a a')) t₀ s').trans
        (mul_le_mul_of_nonneg_left hdt0 hM₁)
      have hdist := hLip.dist_le_mul (LinftyPtw.ofContinuousMapCLM (historyShift u₁ t₀))
        (LinftyPtw.ofContinuousMapCLM (historyShift u₁ s'))
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, LinftyPtw.norm_ofContinuousMapCLM] at hdist
      exact hdist.trans (by nlinarith [L_F.coe_nonneg])
    have h2 : ‖(Fh t₀ + b t₀) - (Fh s' + b s')‖ ≤ (L_F : ℝ) * M₁ * (T / N) + ω_b := by
      rw [show (Fh t₀ + b t₀) - (Fh s' + b s') = (Fh t₀ - Fh s') + (b t₀ - b s') by abel]
      exact (norm_add_le _ _).trans (add_le_add hF (hb_osc t₀ s' hdt0))
    simp only [inv_one, one_smul]
    exact max_le (h1.trans (by nlinarith [mul_nonneg L_F.coe_nonneg (mul_nonneg hM₁ hh_pos.le)]))
      (h2.trans (by nlinarith [mul_nonneg hM₁ hh_pos.le]))
  rw [hres_int, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (by linarith), ht_diff] at hint_norm
  exact (mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr hh_pos.le)).trans_eq
    (by field_simp [hh_pos.ne'])
/-- Non-asymptotic uniform temporal error bound over all $0 \le n \le N$ when $2 T \le N$. -/
theorem norm_centralDiffError_le_of_osc {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    (hN2T : 2 * T ≤ (N : ℝ)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : LinftyPtw (Set.Icc (-T) (0 : ℝ)) E → E} {L_F : ℝ≥0}
    (hLip : LipschitzWith L_F F) (hF0 : F 0 = 0) (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E)
    {U : C1Space T (E × E)}
    (hU : IsReducedMemorySol hT.le 1 (F ∘ LinftyPtw.ofContinuousMapCLM) b u₀ v₀ U)
    {R ω_b : ℝ} (hR : ‖u₀‖ + ‖v₀‖ + ‖b‖ ≤ R) (hω_b : 0 ≤ ω_b)
    (hb_osc : ∀ t t' : Set.Icc (0 : ℝ) T, |t.1 - t'.1| ≤ T / N → ‖b t - b t'‖ ≤ ω_b) :
    let M₀ := R * (1 + T) * Real.exp (max 1 (L_F : ℝ) * T)
    let M₁ := max 1 (L_F : ℝ) * M₀ + R
    ∀ n ≤ N, ‖centralDiffError hT.le hN F b u₀ v₀ U n‖ ≤
      ((1 / 2 : ℝ) * ((L_F : ℝ) + 1) * R + (1 + 2 * (L_F : ℝ)) * M₁) *
        Real.exp (T * ((L_F : ℝ) + 2)) * (T / N) +
        Real.exp (T * ((L_F : ℝ) + 2)) / (1 + (L_F : ℝ)) * ω_b := by
  have hNpos : (0 : ℝ) < N := (by exact_mod_cast hN)
  have hh0 : 0 ≤ T / N := (div_pos hT hNpos).le
  have hh_half : T / N ≤ 1 / 2 := (div_le_iff₀ hNpos).mpr (by linarith)
  have hR_nn : 0 ≤ R := le_trans (by positivity) hR
  have hLipC0 : LipschitzWith L_F (F ∘ LinftyPtw.ofContinuousMapCLM) :=
    lipschitzWith_iff_dist_le_mul.mpr fun a a' ↦ by
      simpa only [Function.comp_apply, dist_eq_norm, ← map_sub, LinftyPtw.norm_ofContinuousMapCLM]
        using hLip.dist_le_mul (LinftyPtw.ofContinuousMapCLM a) (LinftyPtw.ofContinuousMapCLM a')
  let M₀ := R * (1 + T) * Real.exp (max 1 (L_F : ℝ) * T); let M₁ := max 1 (L_F : ℝ) * M₀ + R
  have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁, M₀]; positivity
  have hU_lip : ∀ t t' : Set.Icc (0 : ℝ) T, ‖U t - U t'‖ ≤ M₁ * |t.1 - t'.1| :=
    fun t t' ↦ hU.norm_sub_le hT hLipC0 (by simp [hF0]) hR t t'
  let e : ℕ → ℝ := fun n ↦ ‖centralDiffError hT.le hN F b u₀ v₀ U n‖
  let K_bd := (1 + (L_F : ℝ)) * M₁ * (T / N) + ω_b; let M_bd := M₁ * (T / N)
  have hrec : ∀ n (hn1 : 1 ≤ n), n ≤ N → (1 - T / N) * e n ≤ (T / N) * K_bd + e (n - 1) +
      (T / N) * (L_F : ℝ) *
        (M_bd + (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega)) e) := by
    intro n hn1 hnN
    have hsup_e : (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega)) (fun k ↦
        ‖centralDiffSeq hT.le hN F b u₀ v₀ k - (ContinuousMap.fst.comp U.toContinuousMap)
          (gridTime hT.le hN k)‖) ≤
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega)) e :=
      Finset.sup'_le _ _ fun k hk ↦ le_trans (by
        rw [← centralDiffReduced_fst hT.le hN F b u₀ v₀ k, norm_sub_rev]; exact le_max_left _ _)
        (Finset.le_sup' e hk)
    exact (stability_ineq_centralDiff hT hN hn1 hnN hLip b u₀ v₀ U).trans (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left
        (norm_centralDiffResidual_le hT hN hn1 hnN hLip b u₀ v₀ hU hM₁_nn hω_b hU_lip hb_osc)
        hh0) le_rfl)
      (mul_le_mul_of_nonneg_left
        ((norm_interpHistory_sub_historyShift_le_sup' hT hN hn1 (by omega)
          (centralDiffSeq hT.le hN F b u₀ v₀) (ContinuousMap.fst.comp U.toContinuousMap)
          (fun t t' ↦ (le_max_left _ ‖(U t).2 - (U t').2‖).trans (hU_lip t t'))).trans
        (add_le_add le_rfl hsup_e)) (mul_nonneg hh0 L_F.coe_nonneg)))
  have hgron := discrete_geometric_gronwall_exp hh0 hh_half L_F.coe_nonneg
    (add_nonneg (by positivity) hω_b) (mul_nonneg hM₁_nn hh0)
    (mul_div_cancel₀ T hNpos.ne').le (norm_nonneg (centralDiffError hT.le hN F b u₀ v₀ U 0)) hrec
  have he0_le := norm_centralDiffError_zero_le hT hN hLip hF0 b u₀ v₀ hU hR
  have hdrop : (K_bd + (L_F : ℝ) * M_bd) / (1 + (L_F : ℝ)) ≤
      (1 + 2 * (L_F : ℝ)) * M₁ * (T / N) + ω_b / (1 + (L_F : ℝ)) := by
    rw [show K_bd + (L_F : ℝ) * M_bd = (1 + 2 * (L_F : ℝ)) * M₁ * (T / N) + ω_b by
      dsimp only [K_bd, M_bd]; ring, add_div]
    exact add_le_add (div_le_self (by positivity) (by linarith [L_F.coe_nonneg])) le_rfl
  dsimp only; intro n hnN
  have hsub_nn : 0 ≤ (K_bd + (L_F : ℝ) * M_bd) / (1 + (L_F : ℝ)) := div_nonneg (add_nonneg
    (add_nonneg (by positivity) hω_b) (mul_nonneg L_F.coe_nonneg (mul_nonneg hM₁_nn hh0)))
    (by linarith [L_F.coe_nonneg])
  calc e n ≤ (e 0 + (K_bd + (L_F : ℝ) * M_bd) / (1 + (L_F : ℝ))) *
          Real.exp (T * ((L_F : ℝ) + 2)) := (hgron n hnN).trans (sub_le_self _ hsub_nn)
    _ ≤ ((1 / 2 : ℝ) * ((L_F : ℝ) + 1) * R * (T / N) +
          ((1 + 2 * (L_F : ℝ)) * M₁ * (T / N) + ω_b / (1 + (L_F : ℝ)))) *
          Real.exp (T * ((L_F : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_right (add_le_add (by linarith) hdrop) (Real.exp_nonneg _)
    _ = ((1 / 2 : ℝ) * ((L_F : ℝ) + 1) * R + (1 + 2 * (L_F : ℝ)) * M₁) *
          Real.exp (T * ((L_F : ℝ) + 2)) * (T / N) +
          Real.exp (T * ((L_F : ℝ) + 2)) / (1 + (L_F : ℝ)) * ω_b := by ring
section SeqConv
variable {T : ℝ} (hT : 0 < T) (E : ℕ → Type*) [∀ k, NormedAddCommGroup (E k)]
  [∀ k, NormedSpace ℝ (E k)] [∀ k, CompleteSpace (E k)] (N : ℕ → ℕ) (hN_pos : ∀ k, 1 ≤ N k)
  (hN_tendsto : Tendsto N atTop atTop) {L_F : ℝ≥0}
  (F : ∀ k, LinftyPtw (Set.Icc (-T) (0 : ℝ)) (E k) → E k)
  (hLip : ∀ k, LipschitzWith L_F (F k)) (hF0 : ∀ k, F k 0 = 0)
  (b : ∀ k, C(Set.Icc (0 : ℝ) T, E k)) (u₀ v₀ : ∀ k, E k) (U : ∀ k, C1Space T (E k × E k))
  (hU : ∀ k, IsReducedMemorySol hT.le 1 (F k ∘ LinftyPtw.ofContinuousMapCLM) (b k) (u₀ k)
    (v₀ k) (U k)) {R : ℝ} (hR : ∀ k, ‖u₀ k‖ + ‖v₀ k‖ + ‖b k‖ ≤ R)
include hN_tendsto hLip hF0 hU hR
/-- Abstract temporal convergence of central-difference solutions under equicontinuous forcing. -/
theorem tendsto_centralDiffError_of_equicont
    (hb_equi : ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ t t' : Set.Icc (0 : ℝ) T,
      |t.1 - t'.1| ≤ T / N k → ‖b k t - b k t'‖ ≤ ε) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp)
      (fun n ↦ ‖centralDiffError hT.le (hN_pos k) (F k) (b k) (u₀ k) (v₀ k) (U k) n‖))
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let M₀ := R * (1 + T) * Real.exp (max 1 (L_F : ℝ) * T); let M₁ := max 1 (L_F : ℝ) * M₀ + R
  let C₁ := ((1 / 2 : ℝ) * ((L_F : ℝ) + 1) * R + (1 + 2 * (L_F : ℝ)) * M₁) *
    Real.exp (T * ((L_F : ℝ) + 2))
  let C₂ := Real.exp (T * ((L_F : ℝ) + 2)) / (1 + (L_F : ℝ))
  have hR_nn : 0 ≤ R := le_trans (by positivity) (hR 0)
  have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁, M₀]; positivity
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := div_pos (Real.exp_pos _) (by linarith [L_F.coe_nonneg])
  obtain ⟨k₀, hk₀⟩ := hb_equi (ε / (3 * C₂)) (div_pos hε (mul_pos (by norm_num) hC₂_pos))
  have hinv : Tendsto (fun k ↦ C₁ * (T / N k)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp hN_tendsto)).const_mul T).const_mul C₁
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp
    (((tendsto_natCast_atTop_atTop.comp hN_tendsto).eventually_ge_atTop (2 * T)).and
      (hinv.eventually_le_const (by linarith : (0 : ℝ) < ε / 3)))
  refine ⟨max k₀ k₁, fun k hk ↦ ?_⟩; obtain ⟨h2T, hC1T⟩ := hk₁ k ((le_max_right k₀ k₁).trans hk)
  have hsup : Finset.sup' (Finset.range (N k + 1)) (by simp)
      (fun n ↦ ‖centralDiffError hT.le (hN_pos k) (F k) (b k) (u₀ k) (v₀ k) (U k) n‖) ≤
      C₁ * (T / N k) + C₂ * (ε / (3 * C₂)) :=
    Finset.sup'_le _ _ fun n hn ↦ norm_centralDiffError_le_of_osc hT (hN_pos k) h2T (hLip k)
      (hF0 k) (b k) (u₀ k) (v₀ k) (hU k) (hR k) (div_pos hε (mul_pos (by norm_num) hC₂_pos)).le
      (hk₀ k ((le_max_left k₀ k₁).trans hk)) n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  have hterm2 : C₂ * (ε / (3 * C₂)) = ε / 3 := by field_simp [hC₂_pos.ne']
  have hsup_nn : 0 ≤ Finset.sup' (Finset.range (N k + 1)) (by simp)
      (fun n ↦ ‖centralDiffError hT.le (hN_pos k) (F k) (b k) (u₀ k) (v₀ k) (U k) n‖) :=
    Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.succ_pos _)) (norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]; exact lt_of_le_of_lt hsup (by linarith)
/-- Abstract convergence rate $\mathcal{O}(1/N_k + r_k)$ for central-difference solutions. -/
theorem isBigO_centralDiffError {r : ℕ → ℝ} (hr_nn : ∀ᶠ k in atTop, 0 ≤ r k) {C_b : ℝ}
    (hC_b : 0 ≤ C_b) (hb_osc : ∀ᶠ k in atTop, ∀ t t' : Set.Icc (0 : ℝ) T,
      |t.1 - t'.1| ≤ T / N k → ‖b k t - b k t'‖ ≤ C_b * (T / N k + r k)) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp)
      (fun n ↦ ‖centralDiffError hT.le (hN_pos k) (F k) (b k) (u₀ k) (v₀ k) (U k) n‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + r k) := by
  let M₀ := R * (1 + T) * Real.exp (max 1 (L_F : ℝ) * T); let M₁ := max 1 (L_F : ℝ) * M₀ + R
  let C₁ := ((1 / 2 : ℝ) * ((L_F : ℝ) + 1) * R + (1 + 2 * (L_F : ℝ)) * M₁) *
    Real.exp (T * ((L_F : ℝ) + 2))
  let C₂ := Real.exp (T * ((L_F : ℝ) + 2)) / (1 + (L_F : ℝ))
  let C_tot := max ((C₁ + C₂ * C_b) * T) (C₂ * C_b)
  refine Asymptotics.IsBigO.of_bound C_tot ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hN_tendsto).eventually_ge_atTop (2 * T),
    hr_nn, hb_osc] with k hk2T hkr hkb
  have hNk_pos : (0 : ℝ) < N k := (by exact_mod_cast hN_pos k)
  have hsup : Finset.sup' (Finset.range (N k + 1)) (by simp)
      (fun n ↦ ‖centralDiffError hT.le (hN_pos k) (F k) (b k) (u₀ k) (v₀ k) (U k) n‖) ≤
      C₁ * (T / N k) + C₂ * (C_b * (T / N k + r k)) :=
    Finset.sup'_le _ _ fun n hn ↦ norm_centralDiffError_le_of_osc hT (hN_pos k) hk2T (hLip k)
      (hF0 k) (b k) (u₀ k) (v₀ k) (hU k) (hR k)
      (mul_nonneg hC_b (add_nonneg (div_pos hT hNk_pos).le hkr)) hkb n
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  have hsup_nn : 0 ≤ Finset.sup' (Finset.range (N k + 1)) (by simp)
      (fun n ↦ ‖centralDiffError hT.le (hN_pos k) (F k) (b k) (u₀ k) (v₀ k) (U k) n‖) :=
    Finset.le_sup'_of_le _ (Finset.mem_range.mpr (Nat.succ_pos _)) (norm_nonneg _)
  rw [Real.norm_of_nonneg hsup_nn,
    Real.norm_of_nonneg (add_nonneg (div_nonneg zero_le_one hNk_pos.le) hkr)]
  calc Finset.sup' (Finset.range (N k + 1)) (by simp)
        (fun n ↦ ‖centralDiffError hT.le (hN_pos k) (F k) (b k) (u₀ k) (v₀ k) (U k) n‖)
      ≤ C₁ * (T / N k) + C₂ * (C_b * (T / N k + r k)) := hsup
    _ = ((C₁ + C₂ * C_b) * T) * (1 / (N k : ℝ)) + (C₂ * C_b) * r k := by rw [one_div]; ring
    _ ≤ C_tot * (1 / (N k : ℝ) + r k) := by
        rw [mul_add]; exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg zero_le_one hNk_pos.le))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hkr)
end SeqConv
end ConvergenceEngine
end GenericCentralDiff

/-! ### 4. Specialization to the semi-discrete peridynamic operator -/

section FullDiscretization
section FullDiscrDefs
variable {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds) (ω : ℝ → ℝ)
  {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
  (o : EuclideanSpace ℝ (Fin d)) (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
/-- Discrete one-step operator $\hat{G}_h$ specialized to `discrOperator`. -/
noncomputable def fullDiscrStepOp {h : ℝ} (hh : 0 ≤ h)
    (Φ : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o))
    (t : Set.Icc (0 : ℝ) T) : DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o :=
  centralDiffStepOp hT hh (discrOperator hT th ω hΩ_bdd hκ o) b Φ t
/-- Explicit formula for `fullDiscrStepOp`. -/
theorem fullDiscrStepOp_def {h : ℝ} (hh : 0 ≤ h)
    (Φ : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o))
    (t : Set.Icc (0 : ℝ) T) : fullDiscrStepOp hT th ω hΩ_bdd hκ o b hh Φ t =
      centralDiffStepOp hT hh (discrOperator hT th ω hΩ_bdd hκ o) b Φ t := by rfl
variable {N : ℕ} (hN : 1 ≤ N)
/-- Consistency residual $K^{N, n}_\kappa$ for the semi-discrete peridynamic solution. -/
noncomputable def fullDiscrResidual
    (U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) (n : ℕ) :
    DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o :=
  centralDiffResidual hT hN (discrOperator hT th ω hΩ_bdd hκ o) b U n
/-- Explicit formula for `fullDiscrResidual`. -/
theorem fullDiscrResidual_def
    (U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) (n : ℕ) :
    fullDiscrResidual hT th ω hΩ_bdd hκ o b hN U n =
      centralDiffResidual hT hN (discrOperator hT th ω hΩ_bdd hκ o) b U n := by rfl
variable (u₀ v₀ : DiscrSpace hΩ_bdd hκ o)
/-- Ghost initial displacement $\vec{u}_\kappa^{-1, N}$ for the fully discrete scheme. -/
noncomputable def fullDiscrNegOne : DiscrSpace hΩ_bdd hκ o :=
  centralDiffNegOne hT hN (discrOperator hT th ω hΩ_bdd hκ o) b u₀ v₀
/-- Explicit formula for `fullDiscrNegOne`. -/
theorem fullDiscrNegOne_def : fullDiscrNegOne hT th ω hΩ_bdd hκ o b hN u₀ v₀ =
    centralDiffNegOne hT hN (discrOperator hT th ω hΩ_bdd hκ o) b u₀ v₀ := by rfl
/-- Fully discrete peridynamic displacement sequence $(\vec{u}_\kappa^{n, N})$. -/
noncomputable def fullDiscrSeq (n : ℕ) : DiscrSpace hΩ_bdd hκ o :=
  centralDiffSeq hT hN (discrOperator hT th ω hΩ_bdd hκ o) b u₀ v₀ n
/-- Explicit formula for `fullDiscrSeq`. -/
theorem fullDiscrSeq_def (n : ℕ) : fullDiscrSeq hT th ω hΩ_bdd hκ o b hN u₀ v₀ n =
    centralDiffSeq hT hN (discrOperator hT th ω hΩ_bdd hκ o) b u₀ v₀ n := by rfl
/-- Initial value $\vec{u}_\kappa^{0, N} = \vec{u}_0^\kappa$ of `fullDiscrSeq`. -/
@[simp] theorem fullDiscrSeq_zero : fullDiscrSeq hT th ω hΩ_bdd hκ o b hN u₀ v₀ 0 = u₀ :=
  centralDiffSeq_zero hT hN (discrOperator hT th ω hΩ_bdd hκ o) b u₀ v₀
/-- First step $\vec{u}_\kappa^{1, N}$ of the fully discrete peridynamic scheme. -/
theorem fullDiscrSeq_one : fullDiscrSeq hT th ω hΩ_bdd hκ o b hN u₀ v₀ 1 =
    (2 : ℝ) • u₀ - fullDiscrNegOne hT th ω hΩ_bdd hκ o b hN u₀ v₀ + ((T / N) ^ 2) •
      (discrOperator hT th ω hΩ_bdd hκ o (interpHistory hT (T / N) 1
        (fullDiscrSeq hT th ω hΩ_bdd hκ o b hN u₀ v₀)) + b (gridTime hT hN 0)) :=
  centralDiffSeq_one hT hN (discrOperator hT th ω hΩ_bdd hκ o) b u₀ v₀
/-- General step recurrence for `fullDiscrSeq`. -/
theorem fullDiscrSeq_add_two (m : ℕ) : fullDiscrSeq hT th ω hΩ_bdd hκ o b hN u₀ v₀ (m + 2) =
    (2 : ℝ) • fullDiscrSeq hT th ω hΩ_bdd hκ o b hN u₀ v₀ (m + 1) -
      fullDiscrSeq hT th ω hΩ_bdd hκ o b hN u₀ v₀ m + ((T / N) ^ 2) •
        (discrOperator hT th ω hΩ_bdd hκ o (interpHistory hT (T / N) (m + 2)
          (fullDiscrSeq hT th ω hΩ_bdd hκ o b hN u₀ v₀)) + b (gridTime hT hN (m + 1))) :=
  centralDiffSeq_add_two hT hN (discrOperator hT th ω hΩ_bdd hκ o) b u₀ v₀ m
/-- First-order reduced fully discrete peridynamic state $\hat{u}_\kappa^{n, N}$. -/
noncomputable def fullDiscrReduced (n : ℕ) : DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o :=
  centralDiffReduced hT hN (discrOperator hT th ω hΩ_bdd hκ o) b u₀ v₀ n
/-- Explicit formula for `fullDiscrReduced`. -/
theorem fullDiscrReduced_def (n : ℕ) : fullDiscrReduced hT th ω hΩ_bdd hκ o b hN u₀ v₀ n =
    centralDiffReduced hT hN (discrOperator hT th ω hΩ_bdd hκ o) b u₀ v₀ n := by rfl
/-- First component of `fullDiscrReduced` equals `fullDiscrSeq`. -/
@[simp] theorem fullDiscrReduced_fst (n : ℕ) :
    (fullDiscrReduced hT th ω hΩ_bdd hκ o b hN u₀ v₀ n).1 =
      fullDiscrSeq hT th ω hΩ_bdd hκ o b hN u₀ v₀ n :=
  centralDiffReduced_fst hT hN (discrOperator hT th ω hΩ_bdd hκ o) b u₀ v₀ n
end FullDiscrDefs

/-- Stability inequality for the fully discrete peridynamic central-difference scheme for all
$1 \le n \le N$ and $\kappa > 0$. -/
theorem stability_ineq_fullDiscr {d : ℕ} {T δ : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) (u₀ v₀ : DiscrSpace hΩ_bdd hκ o)
    (U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) :
    let h := T / N
    (1 - h) * ‖U (gridTime hT.le hN n) -
        fullDiscrReduced hT.le th ω hΩ_bdd hκ o b hN u₀ v₀ n‖ ≤
      h * ‖fullDiscrResidual hT.le th ω hΩ_bdd hκ o b hN U n‖ +
        ‖U (gridTime hT.le hN (n - 1)) -
          fullDiscrReduced hT.le th ω hΩ_bdd hκ o b hN u₀ v₀ (n - 1)‖ +
        h * discrLipConst d th (discrKernelBound d ω) *
          ‖interpHistory hT.le h n (fullDiscrSeq hT.le th ω hΩ_bdd hκ o b hN u₀ v₀) -
            LinftyPtw.ofContinuousMapCLM (historyShift (ContinuousMap.fst.comp U.toContinuousMap)
              (gridTime hT.le hN (n - 1)))‖ := by
  have h := stability_ineq_centralDiff hT hN hn1 hnN
    (lipschitzWith_discrOperator hT.le th hω hΩ_meas hΩ_bdd hκ o) b u₀ v₀ U
  have hseq : fullDiscrSeq hT.le th ω hΩ_bdd hκ o b hN u₀ v₀ =
      centralDiffSeq hT.le hN (discrOperator hT.le th ω hΩ_bdd hκ o) b u₀ v₀ :=
    funext (fullDiscrSeq_def hT.le th ω hΩ_bdd hκ o b hN u₀ v₀)
  simp only [centralDiffError_def, fullDiscrReduced_def, fullDiscrResidual_def, hseq] at h ⊢
  exact h
private theorem discr_norm_sub_via_embed {d : ℕ} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (b_cont : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)) (t t' : Set.Icc (0 : ℝ) T) :
    ‖b t - b t'‖ ≤ ‖embedOpC0 hΩ_meas hΩ_bdd hκ o T b - b_cont‖ +
      ‖b_cont t - b_cont t'‖ + ‖embedOpC0 hΩ_meas hΩ_bdd hκ o T b - b_cont‖ := by
  have hb_e : ∀ s, ‖embedOp hΩ_meas hΩ_bdd hκ o (b s) - b_cont s‖ ≤
      ‖embedOpC0 hΩ_meas hΩ_bdd hκ o T b - b_cont‖ := fun s ↦ by
    simpa only [ContinuousMap.sub_apply, embedOpC0_apply] using
      ContinuousMap.norm_coe_le_norm (embedOpC0 hΩ_meas hΩ_bdd hκ o T b - b_cont) s
  rw [← norm_embedOp (hΩ_meas := hΩ_meas) (hΩ_bdd := hΩ_bdd) (hκ := hκ) (o := o), map_sub,
    show embedOp hΩ_meas hΩ_bdd hκ o (b t) - embedOp hΩ_meas hΩ_bdd hκ o (b t') =
      (embedOp hΩ_meas hΩ_bdd hκ o (b t) - b_cont t) + (b_cont t - b_cont t') +
        (b_cont t' - embedOp hΩ_meas hΩ_bdd hκ o (b t')) by abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add (hb_e t) le_rfl) ((norm_sub_rev _ _).trans_le (hb_e t')))
section FullDiscrConv
variable {d : ℕ} {T δ : ℝ} (hT : 0 < T) (th : StretchThresholds) {ω : ℝ → ℝ}
  (hω : IsMonotoneKernel d δ ω) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
  (hΩ_bdd : Bornology.IsBounded Ω) {κ_seq : ℕ → ℝ} (hκ_seq : ∀ k, 0 < κ_seq k)
  (o_seq : ℕ → EuclideanSpace ℝ (Fin d)) (N : ℕ → ℕ) (hN_pos : ∀ k, 1 ≤ N k)
  (hN_tendsto : Tendsto N atTop atTop) (u₀ : ∀ k, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
  (v₀ : ∀ k, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
  (b : ∀ k, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)))
include hω hΩ_meas hN_tendsto
/-- Uniform convergence $\max_{0 \le n \le N_k} \|\vec{\mathbf{u}}_{\mathrm{Red}}^{\kappa_k}
(t_n^{N_k}) - \hat{\mathbf{u}}_{\kappa_k}^{n, N_k}\|_\infty \to 0$ as $N_k \to \infty$ under
$L^\infty$ convergence of the discrete input data. -/
theorem tendsto_semiDiscrete_sub_fullDiscr {u₀_cont v₀_cont : SpatialLp d Ω}
    {b_cont : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)}
    (hu₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀ k))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀ k))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b k))
      atTop (nhds b_cont))
    (U : ∀ k, C1Space T
      (DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k) × DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)))
    (hU : ∀ k, IsReducedMemorySol hT.le 1
      (discrOperatorC0 hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k)) (b k) (u₀ k) (v₀ k) (U k)) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp)
      (fun n ↦ ‖U k (gridTime hT.le (hN_pos k) n) - fullDiscrReduced hT.le th ω hΩ_bdd
        (hκ_seq k) (o_seq k) (b k) (hN_pos k) (u₀ k) (v₀ k) n‖)) atTop (nhds 0) := by
  have hbdd := bddAbove_range_semiDiscreteInput hΩ_bdd hκ_seq o_seq u₀ v₀ b hΩ_meas hu₀ hv₀ hb
  have hb_equi : ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ t t' : Set.Icc (0 : ℝ) T,
      |t.1 - t'.1| ≤ T / N k → ‖b k t - b k t'‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous b_cont.continuous) (ε / 3) (by positivity)
    have hb_ev : ∀ᶠ k in atTop,
        ‖embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b k) - b_cont‖ < ε / 3 :=
      eventually_atTop.mpr (by simpa only [dist_eq_norm] using
        Metric.tendsto_atTop.mp hb (ε / 3) (by positivity))
    have ht : Tendsto (fun k ↦ T / (N k : ℝ)) atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN_tendsto)).const_mul T)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hb_ev.and (ht.eventually_lt_const hδ'_pos))
    refine ⟨k₀, fun k hk t t' htt' ↦ ?_⟩; obtain ⟨hb_k, hTN_k⟩ := hk₀ k hk
    have htri := discr_norm_sub_via_embed hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (b k) b_cont t t'
    have h2 : ‖b_cont t - b_cont t'‖ < ε / 3 := by
      rw [← dist_eq_norm]; exact hδ' (a := t) (b := t')
        (by rw [Subtype.dist_eq, Real.dist_eq]; exact lt_of_le_of_lt htt' hTN_k)
    linarith
  simp only [fullDiscrReduced_def, ← centralDiffError_def]
  exact tendsto_centralDiffError_of_equicont hT (fun k ↦ DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
    N hN_pos hN_tendsto (fun k ↦ discrOperator hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k))
    (fun k ↦ lipschitzWith_discrOperator hT.le th hω hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k))
    (fun k ↦ discrOperator_zero hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k)) b u₀ v₀ U
    (fun k ↦ by rw [show discrOperator hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) ∘
      LinftyPtw.ofContinuousMapCLM = discrOperatorC0 hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k)
      from funext fun u ↦ (discrOperatorC0_def _ _ _ _ _ _ u).symm]; exact hU k)
    (fun k ↦ (le_csSup hbdd ⟨k, rfl⟩).trans_eq (semiDiscreteInputSup_def _ _ _ _ _ _).symm)
    hb_equi
/-- Quantitative temporal convergence rate $\mathcal{O}(1/N_k + r_k)$ between semi-discrete and
fully discrete solutions when the continuum forcing $b$ is time-Lipschitz and the discrete forcing
converges at rate $\mathcal{O}(r_k)$. -/
theorem isBigO_semiDiscrete_sub_fullDiscr
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖u₀ k‖ + ‖v₀ k‖ + ‖b k‖))
    {b_cont : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)} {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
    {r : ℕ → ℝ} (hr_nn : ∀ᶠ k in atTop, 0 ≤ r k)
    (hb_rate :
      (fun k ↦ ‖embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b k) - b_cont‖) =O[atTop] r)
    (U : ∀ k, C1Space T
      (DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k) × DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)))
    (hU : ∀ k, IsReducedMemorySol hT.le 1
      (discrOperatorC0 hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k)) (b k) (u₀ k) (v₀ k) (U k)) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp)
      (fun n ↦ ‖U k (gridTime hT.le (hN_pos k) n) - fullDiscrReduced hT.le th ω hΩ_bdd
        (hκ_seq k) (o_seq k) (b k) (hN_pos k) (u₀ k) (v₀ k) n‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + r k) := by
  obtain ⟨C, hC_ev⟩ := hb_rate.bound; let C_pos := max C 0; let C_b := max (L_b : ℝ) (2 * C_pos)
  have hb_osc : ∀ᶠ k in atTop, ∀ t t' : Set.Icc (0 : ℝ) T,
      |t.1 - t'.1| ≤ T / N k → ‖b k t - b k t'‖ ≤ C_b * (T / N k + r k) := by
    filter_upwards [hC_ev, hr_nn] with k hk hkr t t' htt'
    have hbound_k : ‖embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b k) - b_cont‖ ≤
        C_pos * r k := by
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hkr] at hk
      exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hkr)
    have h2 : ‖b_cont t - b_cont t'‖ ≤ (L_b : ℝ) * (T / N k) := by
      have hlip := hb_lip.dist_le_mul t t'
      rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left htt' L_b.coe_nonneg)
    have htri := discr_norm_sub_via_embed hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (b k) b_cont t t'
    have hNk_pos : (0 : ℝ) < N k := (by exact_mod_cast hN_pos k)
    calc ‖b k t - b k t'‖ ≤ (L_b : ℝ) * (T / N k) + (2 * C_pos) * r k := by linarith
      _ ≤ C_b * (T / N k + r k) := by
          rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (div_pos hT hNk_pos).le) (mul_le_mul_of_nonneg_right (le_max_right _ _) hkr)
  simp only [fullDiscrReduced_def, ← centralDiffError_def]
  exact isBigO_centralDiffError hT (fun k ↦ DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
    N hN_pos hN_tendsto (fun k ↦ discrOperator hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k))
    (fun k ↦ lipschitzWith_discrOperator hT.le th hω hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k))
    (fun k ↦ discrOperator_zero hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k)) b u₀ v₀ U
    (fun k ↦ by rw [show discrOperator hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) ∘
      LinftyPtw.ofContinuousMapCLM = discrOperatorC0 hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k)
      from funext fun u ↦ (discrOperatorC0_def _ _ _ _ _ _ u).symm]; exact hU k)
    (fun k ↦ (le_csSup hbdd ⟨k, rfl⟩).trans_eq (semiDiscreteInputSup_def _ _ _ _ _ _).symm)
    hr_nn (le_trans (by positivity) (le_max_right (L_b : ℝ) _)) hb_osc
end FullDiscrConv
end FullDiscretization

end Papers.arxiv_2610_13355
