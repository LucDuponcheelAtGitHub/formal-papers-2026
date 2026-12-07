module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2608_02103.KernelSemigroup

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Finite Approximations of $p$-Adic Diffusion on $[0, 1]$

Formalizes Section 3.2 of `arXiv:2608.02103`: regular partitions $A_n$, step kernels $w_n^a$,
Lebesgue-differentiation convergence (`ae_tendsto_avgCellKernelVal`), step subspaces $X_n$ and
closure $X_\infty$, operators $\mathbf{P}_n$, $\mathbf{E}_n$, master equation equivalence
(`hasDerivAt_stepKernelOp_iff_masterEquation`), Cauchy problem bridges
(`stepEmbed_exp_stepKernelOp_eq`, `toLpComplexCLM_fellerOpSemigroup`), and uniform convergence
on $[0, T]$ (`tendsto_sup_norm_approx_cauchy`, `tendsto_sup_norm_approx_cauchy_feller`) under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_02103

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval
noncomputable section
local notation "Linf" => MeasureTheory.Lp ℂ ⊤ (volume : Measure I)

/-! ### Regular Partitions and Nested Cell Paths -/

/-- The `i`-th closed cell `[(i : ℝ) / n, (i + 1 : ℝ) / n]` of `A_n` on `[0, 1]`. -/
def regularCell (n : ℕ) (i : Fin n) : Set I :=
  {x : I | (i : ℝ) / n ≤ (x : ℝ) ∧ (x : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / n}
/-- The `i`-th half-open cell of `A_n` (closed at `1` for `i + 1 = n`), forming a partition. -/
def regularHalfOpenCell (n : ℕ) (i : Fin n) : Set I :=
  {x : I | (i : ℝ) / n ≤ (x : ℝ) ∧
    if i.1 + 1 < n then (x : ℝ) < ((i : ℕ) + 1 : ℝ) / n else (x : ℝ) ≤ 1}
/-- The unique cell index in `Fin n` (`n ≥ 1`) whose half-open cell contains `x : I`. -/
def cellIndex (n : ℕ) [NeZero n] (x : I) : Fin n := ⟨min ⌊(n : ℝ) * (x : ℝ)⌋₊ (n - 1),
  lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one)⟩
/-- The midpoint of the `i`-th regular cell of `A_n` (`n ≥ 1`). -/
def cellMidpoint (n : ℕ) [NeZero n] (i : Fin n) : I :=
  ⟨(2 * (i : ℝ) + 1) / (2 * (n : ℝ)), have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hi : ((i : ℕ) + 1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.2
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩
@[simp] theorem mem_regularCell_iff {n : ℕ} {i : Fin n} {x : I} :
    x ∈ regularCell n i ↔ (i : ℝ) / n ≤ (x : ℝ) ∧ (x : ℝ) ≤ ((i : ℕ) + 1 : ℝ) / n := Iff.rfl
theorem measurableSet_regularCell (n : ℕ) (i : Fin n) : MeasurableSet (regularCell n i) :=
  (measurableSet_Ici.preimage measurable_subtype_coe).inter
    (measurableSet_Iic.preimage measurable_subtype_coe)
theorem measurableSet_regularHalfOpenCell (n : ℕ) (i : Fin n) :
    MeasurableSet (regularHalfOpenCell n i) := by
  by_cases h : i.1 + 1 < n <;> simp only [regularHalfOpenCell, h, ↓reduceIte]
  exacts [(measurableSet_Ici.preimage measurable_subtype_coe).inter
    (measurableSet_Iio.preimage measurable_subtype_coe),
    (measurableSet_Ici.preimage measurable_subtype_coe).inter
    (measurableSet_Iic.preimage measurable_subtype_coe)]
theorem regularHalfOpenCell_subset_regularCell (n : ℕ) (i : Fin n) :
    regularHalfOpenCell n i ⊆ regularCell n i := fun x ⟨h1, h2⟩ => ⟨h1, by
  by_cases h : i.1 + 1 < n <;> simp only [h, ↓reduceIte] at h2; · exact h2.le
  · have : ((i : ℕ) + 1 : ℝ) = n := by exact_mod_cast (by omega : i.1 + 1 = n)
    rwa [this, div_self (Nat.cast_ne_zero.mpr (by omega))]⟩
theorem mem_regularHalfOpenCell_cellIndex (n : ℕ) [NeZero n] (x : I) :
    x ∈ regularHalfOpenCell n (cellIndex n x) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set k := ⌊(n : ℝ) * (x : ℝ)⌋₊; have hk := Nat.floor_le (mul_nonneg hn.le x.2.1)
  have hmin : ((cellIndex n x : ℕ) : ℝ) ≤ k := by exact_mod_cast min_le_left k (n - 1)
  refine ⟨(div_le_iff₀ hn).mpr (by linarith), ?_⟩; by_cases hlt : (cellIndex n x).1 + 1 < n
  · simp only [hlt, ↓reduceIte]; have h1 : min k (n - 1) + 1 < n := hlt
    rw [show (cellIndex n x).1 = k from Nat.min_eq_left (by omega), lt_div_iff₀ hn]
    linarith [Nat.lt_floor_add_one ((n : ℝ) * (x : ℝ))]
  · simp [hlt, x.2.2]
theorem mem_regularCell_cellIndex (n : ℕ) [NeZero n] (x : I) :
    x ∈ regularCell n (cellIndex n x) :=
  regularHalfOpenCell_subset_regularCell n _ (mem_regularHalfOpenCell_cellIndex n x)
theorem pairwiseDisjoint_regularHalfOpenCell (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n)) (regularHalfOpenCell n) := by
  have hlt {a b : Fin n} (h : a.1 < b.1) x (ha : x ∈ regularHalfOpenCell n a)
      (hb : x ∈ regularHalfOpenCell n b) : False := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr b.pos
    have h2 := ha.2; simp only [(Nat.succ_le_of_lt h).trans_lt b.2, ↓reduceIte] at h2
    have : (((a : ℕ) + 1 : ℝ) / n) ≤ (b : ℝ) / n := by gcongr; exact_mod_cast h
    linarith [hb.1]
  intro i _ j _ hij; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  exacts [Set.disjoint_left.mpr fun x ha hb => hlt h x ha hb,
    Set.disjoint_left.mpr fun x hb ha => hlt h x ha hb]
theorem cellIndex_of_mem {n : ℕ} [NeZero n] {i : Fin n} {x : I}
    (hx : x ∈ regularHalfOpenCell n i) : cellIndex n x = i := by_contra fun hne =>
  Set.disjoint_left.mp (pairwiseDisjoint_regularHalfOpenCell n trivial trivial hne)
    (mem_regularHalfOpenCell_cellIndex n x) hx
theorem iUnion_regularHalfOpenCell (n : ℕ) [NeZero n] :
    (⋃ i : Fin n, regularHalfOpenCell n i) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨_, mem_regularHalfOpenCell_cellIndex n x⟩
theorem regularCell_subset_of_dvd {m n : ℕ} [NeZero n] (hdvd : m ∣ n) (j : Fin n) :
    ∃ i : Fin m, regularCell n j ⊆ regularCell m i := by
  obtain ⟨k, rfl⟩ := hdvd; have hne := NeZero.ne (m * k)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (left_ne_zero_of_mul hne))
  have hk : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
  refine ⟨⟨j.1 / k, Nat.div_lt_of_lt_mul (by simp [mul_comm])⟩, fun x ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ h1; rw [Nat.cast_mul, div_le_div_iff₀ hm (by positivity)]
    exact_mod_cast (by nlinarith [Nat.div_mul_le_self j.1 k] : j.1 / k * (m * k) ≤ j.1 * m)
  · refine h2.trans ?_; have := Nat.lt_mul_div_succ j.1 hk
    rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) hm]
    exact_mod_cast (by nlinarith : (j.1 + 1) * m ≤ (j.1 / k + 1) * (m * k))
private lemma subtype_image_Ico_Icc (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
    {s : Set I} (hs : ∀ x : I, x ∈ s ↔ a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b) :
    Subtype.val '' s = Icc a b :=
  Set.ext fun y => ⟨fun ⟨x, hx, e⟩ => e ▸ (hs x).mp hx, fun hy =>
    ⟨⟨y, ⟨ha.trans hy.1, hy.2.trans hb⟩⟩, (hs _).mpr hy, rfl⟩⟩
theorem volume_regularCell (n : ℕ) (i : Fin n) :
    volume (regularCell n i) = ENNReal.ofReal (1 / (n : ℝ)) := by
  have hhi : ((i : ℕ) + 1 : ℝ) / n ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr i.pos)).mpr (by exact_mod_cast Nat.succ_le_of_lt i.2)
  rw [unitInterval.volume_apply, subtype_image_Ico_Icc _ _ (by positivity) hhi fun _ => Iff.rfl,
    Real.volume_Icc]; congr 1; field_simp; ring
theorem volume_regularHalfOpenCell (n : ℕ) (i : Fin n) :
    volume (regularHalfOpenCell n i) = ENNReal.ofReal (1 / (n : ℝ)) := by
  have hhi : ((i : ℕ) + 1 : ℝ) / n ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr i.pos)).mpr (by exact_mod_cast Nat.succ_le_of_lt i.2)
  rw [unitInterval.volume_apply]; by_cases h : i.1 + 1 < n
  · have himg : Subtype.val '' regularHalfOpenCell n i =
        Ico ((i : ℝ) / n) (((i : ℕ) + 1 : ℝ) / n) := Set.ext fun y =>
      ⟨fun ⟨x, hx, e⟩ => e ▸ by simpa [regularHalfOpenCell, h] using hx, fun hy =>
        ⟨⟨y, ⟨(by positivity : (0 : ℝ) ≤ _).trans hy.1, hy.2.le.trans hhi⟩⟩,
          by simpa [regularHalfOpenCell, h] using hy, rfl⟩⟩
    rw [himg, Real.volume_Ico]; congr 1; field_simp; ring
  · have heq : (i : ℝ) + 1 = n := by
      exact_mod_cast Nat.le_antisymm (Nat.succ_le_of_lt i.2) (Nat.not_lt.mp h)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
    rw [subtype_image_Ico_Icc ((i : ℝ) / n) 1 (by positivity) le_rfl (fun x => by
      simp [regularHalfOpenCell, h]), Real.volume_Icc]
    congr 1; field_simp; linarith
private lemma vol_halfOpen {n : ℕ} (i : Fin n) :
    volume.real (regularHalfOpenCell n i) = 1 / (n : ℝ) := by
  rw [Measure.real, volume_regularHalfOpenCell, ENNReal.toReal_ofReal (by positivity)]
private lemma dist_le_inv {n : ℕ} [NeZero n] {i : Fin n} {x y : I}
    (hx : x ∈ regularCell n i) (hy : y ∈ regularCell n i) : dist x y ≤ 1 / (n : ℝ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hdiff : (((i : ℕ) + 1 : ℝ) / n) - ((i : ℝ) / n) = 1 / (n : ℝ) := by field_simp; ring
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
theorem iInter_regularCell_cellIndex (x : I) :
    (⋂ n : ℕ, regularCell (n + 1) (cellIndex (n + 1) x)) = {x} := by
  ext y; refine ⟨fun hy => Subtype.ext (eq_of_forall_dist_le fun ε hε => ?_), fun h => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    exact (dist_le_inv (mem_iInter.mp hy N) (mem_regularCell_cellIndex (N + 1) x)).trans
      ((div_le_iff₀ (by positivity)).mpr (by push_cast; nlinarith [(div_lt_iff₀' hε).mp hN]))
  · rw [mem_singleton_iff.mp h]; exact mem_iInter.mpr fun n => mem_regularCell_cellIndex (n + 1) x
/-- Cell-averaged kernel entry `(n : ℝ) ^ 2 * ∫_{I_i × J_j} w` (Def. 3.1, `w^{(n),a}_{I,J}`). -/
def avgCellKernelVal (w : I × I → ℝ) (n : ℕ) (i j : Fin n) : ℝ :=
  (n : ℝ) ^ 2 * ∫ p in regularCell n i ×ˢ regularCell n j, w p
/-- CTMC transition rate `(n : ℝ) * ∫_{I_i × J_j} w = n⁻¹ * avgCellKernelVal w n i j`. -/
def avgTransitionRate (w : I × I → ℝ) (n : ℕ) (i j : Fin n) : ℝ :=
  (n : ℝ) * ∫ p in regularCell n i ×ˢ regularCell n j, w p
theorem avgTransitionRate_eq (w : I × I → ℝ) (n : ℕ) (i j : Fin n) :
    avgTransitionRate w n i j = (n : ℝ)⁻¹ * avgCellKernelVal w n i j := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [avgTransitionRate, avgCellKernelVal]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [avgTransitionRate, avgCellKernelVal]; field_simp
theorem avgTransitionRate_symm {w : I × I → ℝ} (hw : ∀ p : I × I, w p.swap = w p)
    (n : ℕ) (i j : Fin n) : avgTransitionRate w n i j = avgTransitionRate w n j i := by
  simp only [avgTransitionRate]; congr 1
  have hpre : Prod.swap ⁻¹' (regularCell n i ×ˢ regularCell n j) =
      regularCell n j ×ˢ regularCell n i := by ext ⟨x, y⟩; exact and_comm
  rw [Measure.volume_eq_prod I I, ← (Measure.measurePreserving_swap.setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding w _), hpre]
  exact setIntegral_congr_fun ((measurableSet_regularCell n j).prod
    (measurableSet_regularCell n i)) fun p _ => hw p
/-- The `n`-th step average kernel `w_n^a(x, y)` (Definition 3.1). -/
def avgStepKernel (w : I × I → ℝ) (n : ℕ) (p : I × I) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, avgCellKernelVal w n i j *
    (regularHalfOpenCell n i).indicator 1 p.1 * (regularHalfOpenCell n j).indicator 1 p.2
theorem avgStepKernel_eq_avgCellKernelVal (w : I × I → ℝ) (n : ℕ) [NeZero n] (x y : I) :
    avgStepKernel w n (x, y) = avgCellKernelVal w n (cellIndex n x) (cellIndex n y) := by
  have hnot (z : I) {k : Fin n} (hk : k ≠ cellIndex n z) : z ∉ regularHalfOpenCell n k :=
    fun hm => Set.disjoint_left.mp (pairwiseDisjoint_regularHalfOpenCell n trivial trivial hk)
      hm (mem_regularHalfOpenCell_cellIndex n z)
  simp only [avgStepKernel]; rw [Finset.sum_eq_single (cellIndex n x)
    (fun i _ hi => by simp [hnot x hi]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (cellIndex n y) (fun j _ hj => by simp [hnot y hj])
      (fun h => absurd (Finset.mem_univ _) h)]; simp [mem_regularHalfOpenCell_cellIndex]
theorem measurable_avgStepKernel (w : I × I → ℝ) (n : ℕ) : Measurable (avgStepKernel w n) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul ((measurable_const.indicator
      (measurableSet_regularHalfOpenCell n i)).comp measurable_fst)).mul
      ((measurable_const.indicator (measurableSet_regularHalfOpenCell n j)).comp measurable_snd)
private lemma vol_cell_prod (n : ℕ) (i j : Fin n) :
    volume.real (regularCell n i ×ˢ regularCell n j) = (1 / (n : ℝ)) ^ 2 := by
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, volume_regularCell,
    volume_regularCell, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity), sq]
theorem abs_avgCellKernelVal_le {w : I × I → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ p, |w p| ≤ M) (n : ℕ) (i j : Fin n) : |avgCellKernelVal w n i j| ≤ M := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [avgCellKernelVal, hM]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [avgCellKernelVal, abs_mul, abs_pow, Nat.abs_cast]
    have hint := Real.norm_eq_abs _ ▸ norm_setIntegral_le_of_norm_le_const (measure_lt_top
      (volume : Measure (I × I)) (regularCell n i ×ˢ regularCell n j))
      fun p _ => by simpa [Real.norm_eq_abs] using hw p
    rw [vol_cell_prod] at hint
    exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by field_simp)
theorem avgStepKernel_bounded (w : I × I → ℝ) (n : ℕ) : ∃ M, ∀ p, |avgStepKernel w n p| ≤ M :=
  ⟨∑ i : Fin n, ∑ j : Fin n, |avgCellKernelVal w n i j|, fun p =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
        have hind (s : Set I) (z : I) : |s.indicator (1 : I → ℝ) z| ≤ 1 := by
          by_cases h : z ∈ s <;> simp [h]
        rw [abs_mul, abs_mul]; simpa using mul_le_mul (mul_le_mul_of_nonneg_left (hind _ p.1)
          (abs_nonneg _)) (hind _ p.2) (abs_nonneg _) (by positivity)))⟩
private lemma closedBall_midpoint_eq (n : ℕ) (i j : Fin (n + 1)) :
    Metric.closedBall ((cellMidpoint (n + 1) i : ℝ), (cellMidpoint (n + 1) j : ℝ))
      (1 / (2 * ((n + 1 : ℕ) : ℝ))) = Icc ((i : ℝ) / (n + 1 : ℕ)) (((i : ℕ) + 1 : ℝ) /
      (n + 1 : ℕ)) ×ˢ Icc ((j : ℝ) / (n + 1 : ℕ)) (((j : ℕ) + 1 : ℝ) / (n + 1 : ℕ)) := by
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have h1 (k : Fin (n + 1)) (y : ℝ) : |y - (cellMidpoint (n + 1) k : ℝ)| ≤
      1 / (2 * ((n + 1 : ℕ) : ℝ)) ↔
        (k : ℝ) / (n + 1 : ℕ) ≤ y ∧ y ≤ ((k : ℕ) + 1 : ℝ) / (n + 1 : ℕ) := by
    have hlo : (2 * (k : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ)) - 1 / (2 * ((n + 1 : ℕ) : ℝ)) =
        (k : ℝ) / (n + 1 : ℕ) := by field_simp; ring
    have hhi : (2 * (k : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ)) + 1 / (2 * ((n + 1 : ℕ) : ℝ)) =
        ((k : ℕ) + 1 : ℝ) / (n + 1 : ℕ) := by field_simp; ring
    simp only [cellMidpoint, abs_le]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  ext q; simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, mem_prod,
    mem_Icc, h1]
/-- **Proposition 3.1 (`eqn:2`, L1252–1265)**: Cell averages `w^{(n),a}_{I_n(x), J_n(y)}`
converge almost everywhere on `[0, 1]^2` to `w(x, y)` for `w ∈ L^1([0, 1]^2)`. -/
theorem ae_tendsto_avgCellKernelVal {w : I × I → ℝ} (hw : Integrable w volume) :
    ∀ᵐ p : I × I ∂volume, Filter.Tendsto
      (fun n : ℕ => avgCellKernelVal w (n + 1) (cellIndex (n + 1) p.1) (cellIndex (n + 1) p.2))
      Filter.atTop (𝓝 (w p)) := by
  let embedSq : I × I → ℝ × ℝ := fun p => ((p.1 : ℝ), (p.2 : ℝ))
  have hmE : MeasurableEmbedding embedSq :=
    unitInterval.measurableEmbedding_coe.prodMap unitInterval.measurableEmbedding_coe
  have hmap : Measure.map embedSq (volume : Measure (I × I)) =
      (volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I) := by
    rw [Measure.volume_eq_prod I I, show embedSq = Prod.map Subtype.val Subtype.val from rfl,
      ← Measure.map_prod_map volume volume measurable_subtype_coe measurable_subtype_coe,
      unitInterval.measurePreserving_coe.map_eq, Measure.prod_restrict, ← Measure.volume_eq_prod]
  let extW : ℝ × ℝ → ℝ := fun q => if h : q.1 ∈ I ∧ q.2 ∈ I then w (⟨q.1, h.1⟩, ⟨q.2, h.2⟩) else 0
  have hemb (p : I × I) : extW (embedSq p) = w p := dite_eq_left ⟨p.1.2, p.2.2⟩
  have hext : Integrable extW (volume : Measure (ℝ × ℝ)) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := I ×ˢ I) fun q hq => by_contra
      fun hn => hq (dite_eq_right fun h : q.1 ∈ I ∧ q.2 ∈ I => hn ⟨h.1, h.2⟩)).mp ?_
    change Integrable extW ((volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I))
    rw [← hmap, hmE.integrable_map_iff]; simpa [Function.comp_def, hemb] using hw
  have hpull := hmE.ae_map_iff.mp (by
    rw [hmap]; exact ae_mono Measure.restrict_le_self (IsUnifLocDoublingMeasure.ae_tendsto_average
      (μ := (volume : Measure (ℝ × ℝ))) hext.locallyIntegrable 1))
  filter_upwards [hpull] with p hp
  have hrad : Tendsto (fun n : ℕ => 1 / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop
      (zero_lt_two : (0 : ℝ) < 2) (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 1)))).congr (fun n => by simp),
      Eventually.of_forall fun _ => div_pos one_pos (by positivity)⟩
  have hlim := hp (fun n : ℕ => ((cellMidpoint (n + 1) (cellIndex (n + 1) p.1) : ℝ),
      (cellMidpoint (n + 1) (cellIndex (n + 1) p.2) : ℝ)))
    (fun n : ℕ => 1 / (2 * ((n + 1 : ℕ) : ℝ))) hrad (Eventually.of_forall fun n => by
      rw [one_mul, closedBall_midpoint_eq]
      exact ⟨mem_regularCell_cellIndex _ _, mem_regularCell_cellIndex _ _⟩)
  rw [hemb] at hlim; refine hlim.congr fun n => ?_
  let S := regularCell (n + 1) (cellIndex (n + 1) p.1) ×ˢ
    regularCell (n + 1) (cellIndex (n + 1) p.2)
  have hS := (measurableSet_regularCell (n + 1) (cellIndex (n + 1) p.1)).prod
    (measurableSet_regularCell (n + 1) (cellIndex (n + 1) p.2))
  have hhi (k : Fin (n + 1)) : ((k : ℕ) + 1 : ℝ) / (n + 1 : ℕ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_of_lt k.2)
  have hball : Metric.closedBall ((cellMidpoint (n + 1) (cellIndex (n + 1) p.1) : ℝ),
      (cellMidpoint (n + 1) (cellIndex (n + 1) p.2) : ℝ))
      (1 / (2 * ((n + 1 : ℕ) : ℝ))) = embedSq '' S := by
    rw [closedBall_midpoint_eq]; ext ⟨u, v⟩
    refine ⟨fun ⟨hu, hv⟩ => ⟨(⟨u, ⟨(by positivity : (0 : ℝ) ≤ _).trans hu.1, hu.2.trans
      (hhi _)⟩⟩, ⟨v, ⟨(by positivity : (0 : ℝ) ≤ _).trans hv.1, hv.2.trans (hhi _)⟩⟩),
      ⟨hu, hv⟩, rfl⟩, fun ⟨⟨_, _⟩, h, e⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact h⟩
  have hsub : embedSq '' S ⊆ I ×ˢ I := by rintro _ ⟨q, _, rfl⟩; exact ⟨q.1.2, q.2.2⟩
  have hm_img := hmE.measurableSet_image.mpr hS; have hpre := hmE.injective.preimage_image S
  have hvol : volume.real (embedSq '' S) = (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    have hmap' := congrArg (fun μ : Measure (ℝ × ℝ) => μ (embedSq '' S)) hmap
    rw [Measure.restrict_apply hm_img, inter_eq_left.mpr hsub] at hmap'
    rw [Measure.real, ← hmap', hmE.map_apply, hpre]; exact vol_cell_prod (n + 1) _ _
  have hint : ∫ z in embedSq '' S, extW z ∂volume = ∫ q in S, w q := by
    rw [show (∫ z in embedSq '' S, extW z ∂volume) = ∫ z in embedSq '' S, extW z ∂
        (Measure.map embedSq (volume : Measure (I × I))) by
      rw [hmap, Measure.restrict_restrict hm_img, inter_eq_left.mpr hsub],
      hmE.setIntegral_map, hpre]; exact setIntegral_congr_fun hS fun q _ => hemb q
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [setAverage_eq, hball, hvol, hint]; dsimp only [S]
  rw [avgCellKernelVal, smul_eq_mul]; field_simp
/-- The indicator function `χ_{I_i}` of the `i`-th regular cell in `L^∞([0, 1])`. -/
def stepBasisVec (n : ℕ) (i : Fin n) : Linf :=
  MeasureTheory.indicatorConstLp ⊤ (measurableSet_regularHalfOpenCell n i) (measure_ne_top _ _) 1
/-- The finite-dimensional step-function subspace `X_n = span {χ_I : I ∈ A_n} ⊂ L^∞([0, 1])`. -/
def stepSubspace (n : ℕ) : Submodule ℂ Linf := Submodule.span ℂ (Set.range (stepBasisVec n))
lemma stepSubspace_sum_mem (n : ℕ) (c : Fin n → ℂ) :
    ∑ j : Fin n, c j • stepBasisVec n j ∈ stepSubspace n :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
instance finiteDimensional_stepSubspace (n : ℕ) : FiniteDimensional ℂ (stepSubspace n) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
private lemma ae_norm_le_lp (u : Linf) : ∀ᵐ x ∂volume, ‖(u : I → ℂ) x‖ ≤ ‖u‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (u : I → ℂ)) (μ := volume)] with x hx
  rw [show eLpNormEssSup (u : I → ℂ) volume = ‖u‖ₑ by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u), ← Lp.eNorm_def], ← ofReal_norm,
    ← ofReal_norm] at hx; exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg u)).mp hx
private lemma lp_norm_le_ae {f : Linf} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂volume, ‖(f : I → ℂ) x‖ ≤ C) : ‖f‖ ≤ C := by
  simpa using Lp.norm_le_of_ae_bound (μ := (volume : Measure I)) hC h
private lemma sum_stepBasisVec_coeFn (n : ℕ) (c : Fin n → ℂ) :
    (⇑(∑ j : Fin n, c j • stepBasisVec n j : Linf) : I → ℂ)
      =ᵐ[volume] fun x => ∑ j : Fin n, c j * (regularHalfOpenCell n j).indicator 1 x := by
  refine (Lp.coeFn_finsetSum Finset.univ _).trans ((eventuallyEq_sum fun j _ => ?_).mono
    fun _ hx => by simpa [Finset.sum_apply] using hx)
  filter_upwards [Lp.coeFn_smul (c j) (stepBasisVec n j), indicatorConstLp_coeFn (p := ⊤)
    (hs := measurableSet_regularHalfOpenCell n j) (hμs := measure_ne_top volume _)
    (c := (1 : ℂ))] with x h1 h2
  rw [h1]; exact congrArg (c j * ·) h2
private lemma eval_step_sum {n : ℕ} [NeZero n] (d : Fin n → ℂ) (x : I) :
    ∑ k : Fin n, d k * (regularHalfOpenCell n k).indicator (1 : I → ℂ) x = d (cellIndex n x) := by
  refine (Finset.sum_eq_single (cellIndex n x) (fun k _ hk => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans (by simp [mem_regularHalfOpenCell_cellIndex])
  rw [Set.indicator_of_notMem (fun hm => Set.disjoint_left.mp
    (pairwiseDisjoint_regularHalfOpenCell n trivial trivial hk) hm
    (mem_regularHalfOpenCell_cellIndex n x)), mul_zero]
theorem linearIndependent_stepBasisVec (n : ℕ) : LinearIndependent ℂ (stepBasisVec n) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hae : ∀ᵐ x ∂volume,
      ∑ j : Fin n, c j * (regularHalfOpenCell n j).indicator (1 : I → ℂ) x = 0 := by
    filter_upwards [hc ▸ Lp.coeFn_zero ℂ ⊤ volume, sum_stepBasisVec_coeFn n c] with x _ h2
    rwa [← h2]
  have hpos : volume (regularHalfOpenCell n i) ≠ 0 := by
    rw [volume_regularHalfOpenCell]
    exact (ENNReal.ofReal_pos.mpr (div_pos one_pos (Nat.cast_pos.mpr i.pos))).ne'
  obtain ⟨x, hxi, hsum⟩ : ∃ x ∈ regularHalfOpenCell n i,
      ∑ j : Fin n, c j * (regularHalfOpenCell n j).indicator (1 : I → ℂ) x = 0 := by
    by_contra hnot; push Not at hnot; exact hpos (measure_mono_null (fun x hx => hnot x hx) hae)
  have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩; rwa [eval_step_sum, cellIndex_of_mem hxi] at hsum
private lemma ordConnected_regularHalfOpenCell (n : ℕ) (i : Fin n) :
    (regularHalfOpenCell n i).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  refine ⟨hx.1.trans hz.1, ?_⟩
  split_ifs with hlt
  · exact (Subtype.coe_le_coe.mpr hz.2).trans_lt (by simpa [hlt] using hy.2)
  · exact z.2.2

/-- The linear subspace `ℰ[0, 1] ⊂ L^∞([0, 1])` of step functions (finite linear combinations of
indicators of arbitrary subintervals of `[0, 1]`). -/
def stepFunctionSubspace : Submodule ℂ Linf :=
  Submodule.span ℂ { f : Linf | ∃ (s : Set I) (hs : s.OrdConnected),
    f = MeasureTheory.indicatorConstLp ⊤ hs.measurableSet (measure_ne_top _ _) 1 }

/-- Every regular-partition step-function subspace `X_n` is contained in `ℰ[0, 1]`. -/
theorem stepSubspace_le_stepFunctionSubspace (n : ℕ) :
    stepSubspace n ≤ stepFunctionSubspace := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨i, rfl⟩
  exact Submodule.subset_span ⟨regularHalfOpenCell n i, ordConnected_regularHalfOpenCell n i, rfl⟩

/-- The closed subspace `X_∞` generated by `ℰ[0, 1]` in `L^∞([0, 1])` (Definition 3.2). -/
def regulatedSubspace : Submodule ℂ Linf := stepFunctionSubspace.topologicalClosure

theorem stepSubspace_le_regulatedSubspace (n : ℕ) :
    stepSubspace n ≤ regulatedSubspace :=
  (stepSubspace_le_stepFunctionSubspace n).trans (Submodule.le_topologicalClosure _)
/-- The cell-average coefficient `(n : ℂ) * ∫_{I_i} φ` (Definition 3.2, `φ_I^a`). -/
def avgCellCoeff (n : ℕ) (i : Fin n) (φ : Linf) : ℂ :=
  (n : ℂ) * ∫ x in regularHalfOpenCell n i, (φ : I → ℂ) x
theorem norm_avgCellCoeff_le (n : ℕ) (i : Fin n) (φ : Linf) : ‖avgCellCoeff n i φ‖ ≤ ‖φ‖ := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [avgCellCoeff]
  · have : NeZero n := ⟨hn⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    simp only [avgCellCoeff, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top
      (volume : Measure I) (regularHalfOpenCell n i)) (ae_restrict_of_ae (ae_norm_le_lp φ)))
      hn_pos.le).trans_eq (by rw [vol_halfOpen]; field_simp)
/-- Unbundled cell-averaging projection on `L^∞([0, 1])`. -/
def avgProjRaw (n : ℕ) (φ : Linf) : Linf := ∑ i : Fin n, avgCellCoeff n i φ • stepBasisVec n i
theorem avgProjRaw_add (n : ℕ) (φ ψ : Linf) :
    avgProjRaw n (φ + ψ) = avgProjRaw n φ + avgProjRaw n ψ := by
  simp only [avgProjRaw, avgCellCoeff, ← Finset.sum_add_distrib, ← add_smul, ← mul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hint (ξ : Linf) :=
    ((Lp.memLp ξ).integrable le_top).integrableOn (s := regularHalfOpenCell n i)
  rw [setIntegral_congr_ae (measurableSet_regularHalfOpenCell n i)
    ((Lp.coeFn_add φ ψ).mono fun _ h _ => h)]
  simp only [Pi.add_apply, integral_add (hint φ) (hint ψ)]
theorem avgProjRaw_smul (n : ℕ) (c : ℂ) (φ : Linf) :
    avgProjRaw n (c • φ) = c • avgProjRaw n φ := by
  simp only [avgProjRaw, avgCellCoeff, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_ae (measurableSet_regularHalfOpenCell n i)
    ((Lp.coeFn_smul c φ).mono fun _ h _ => h)]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, smul_smul]; ring_nf
theorem norm_avgProjRaw_le (n : ℕ) (φ : Linf) : ‖avgProjRaw n φ‖ ≤ ‖φ‖ := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [avgProjRaw]
  · have : NeZero n := ⟨hn⟩; refine lp_norm_le_ae (norm_nonneg φ) ?_
    filter_upwards [sum_stepBasisVec_coeFn n (fun i => avgCellCoeff n i φ)] with x hx
    dsimp [avgProjRaw]; rw [hx, eval_step_sum]; exact norm_avgCellCoeff_le n _ φ
private lemma tendsto_avgProjRaw_of_continuous (u₀ : C(I, ℂ)) :
    Filter.Tendsto (fun n : ℕ => ‖avgProjRaw (n + 1) (ContinuousMap.toLp ⊤ volume ℂ u₀) -
      ContinuousMap.toLp ⊤ volume ℂ u₀‖) Filter.atTop (𝓝 0) := by
  let uLp := ContinuousMap.toLp ⊤ volume ℂ u₀; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous u₀.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ); refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine (lp_norm_le_ae (by positivity) ?_).trans_lt (half_lt_self hε)
  filter_upwards [Lp.coeFn_sub (avgProjRaw (n + 1) uLp) uLp,
    sum_stepBasisVec_coeFn (n + 1) (fun i => avgCellCoeff (n + 1) i uLp),
    ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) (μ := volume) u₀] with x hxsub hxs hxu
  rw [hxsub, Pi.sub_apply, hxu, show (⇑(avgProjRaw (n + 1) uLp) : I → ℂ) x = _ from hxs,
    eval_step_sum, avgCellCoeff]; set i := cellIndex (n + 1) x; have hvol := vol_halfOpen i
  rw [show u₀ x = ((n + 1 : ℕ) : ℂ) * ∫ _ in regularHalfOpenCell (n + 1) i, u₀ x by
      rw [setIntegral_const, hvol, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_natCast, one_div, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul],
    ← mul_sub, ← integral_sub ((Lp.memLp _).integrable le_top).integrableOn integrableOn_const,
    norm_mul, Complex.norm_natCast]; have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hint : ‖∫ y in regularHalfOpenCell (n + 1) i, ((uLp : I → ℂ) y - u₀ x)‖ ≤
      (ε / 2) * volume.real (regularHalfOpenCell (n + 1) i) := by
    refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top volume _) ?_
    filter_upwards [ae_restrict_of_ae (ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) (μ := volume)
      u₀), self_mem_ae_restrict (measurableSet_regularHalfOpenCell (n + 1) i)] with y hy hyi
    rw [show (uLp : I → ℂ) y = u₀ y from hy, ← dist_eq_norm]
    exact (hδu ((dist_le_inv (regularHalfOpenCell_subset_regularCell _ i hyi)
      (mem_regularCell_cellIndex (n + 1) x)).trans_lt ((div_lt_iff₀ hn1).mpr (by
        push_cast; nlinarith [(div_lt_iff₀' hδ).mp hN, (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)])))).le
  exact (mul_le_mul_of_nonneg_left hint hn1.le).trans_eq (by rw [hvol]; field_simp)
theorem mem_regulatedSubspace_toLp (u : C(I, ℂ)) :
    ContinuousMap.toLp ⊤ volume ℂ u ∈ regulatedSubspace := by
  refine closure_mono (show (↑(⨆ n : ℕ, stepSubspace (n + 1)) : Set Linf) ⊆
      ↑stepFunctionSubspace from iSup_le fun n ↦ stepSubspace_le_stepFunctionSubspace (n + 1)) ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_avgProjRaw_of_continuous u) ε hε
  refine ⟨avgProjRaw (N + 1) (ContinuousMap.toLp ⊤ volume ℂ u), Submodule.mem_iSup_of_mem N
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)), ?_⟩
  rw [dist_comm, dist_eq_norm]
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
/-- The cell-averaging projection `𝐏_n : X_∞ →L[ℂ] X_n` (Definition 3.2). -/
def avgProj (n : ℕ) : regulatedSubspace →L[ℂ] stepSubspace n :=
  LinearMap.mkContinuous
    { toFun := fun φ => ⟨avgProjRaw n φ.1, Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      map_add' := fun φ ψ => Subtype.ext (avgProjRaw_add n φ.1 ψ.1)
      map_smul' := fun c φ => Subtype.ext (avgProjRaw_smul n c φ.1) }
    1 (fun φ => by simpa using norm_avgProjRaw_le n φ.1)
/-- The canonical inclusion `𝐄_n : X_n →L[ℂ] X_∞` (Definition 3.2). -/
def stepEmbed (n : ℕ) : stepSubspace n →L[ℂ] regulatedSubspace :=
  LinearMap.mkContinuous (Submodule.inclusion (stepSubspace_le_regulatedSubspace n)) 1 (by simp)
theorem avgProj_comp_stepEmbed (n : ℕ) [NeZero n] (v : stepSubspace n) :
    avgProj n (stepEmbed n v) = v := by
  ext1; obtain ⟨v, hv⟩ := v; change avgProjRaw n v = v
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx; simp only [avgProjRaw, avgCellCoeff, stepBasisVec]
    rw [Finset.sum_eq_single j _ (fun h => absurd (Finset.mem_univ _) h),
      setIntegral_indicatorConstLp (measurableSet_regularHalfOpenCell n j)
        (measurableSet_regularHalfOpenCell n j) (measure_ne_top volume _) (1 : ℂ),
      Set.inter_self, vol_halfOpen]
    · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); simp [Complex.real_smul, hn']
    · intro i _ hij; rw [setIntegral_indicatorConstLp (measurableSet_regularHalfOpenCell n i)
        (measurableSet_regularHalfOpenCell n j) (measure_ne_top volume _) (1 : ℂ),
        (pairwiseDisjoint_regularHalfOpenCell n trivial trivial hij).symm.inter_eq]; simp
  | zero => simp [avgProjRaw, avgCellCoeff]
  | add x y _ _ ihx ihy => rw [avgProjRaw_add, ihx, ihy]
  | smul c x _ ihx => rw [avgProjRaw_smul, ihx]
/-- Uniform convergence `‖𝐄_{m_k}(𝐏_{m_k} u_0) - u_0‖_∞ → 0` along any `m_k → ∞` for
`u_0 ∈ C([0, 1])` (L1406). -/
theorem tendsto_stepEmbed_avgProj_of_continuous_along (u₀ : C(I, ℂ)) {m : ℕ → ℕ}
    (hm_pos : ∀ k, 0 < m k) (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k : ℕ => ‖(stepEmbed (m k) (avgProj (m k)
      ⟨ContinuousMap.toLp ⊤ volume ℂ u₀, mem_regulatedSubspace_toLp u₀⟩) : Linf) -
        ContinuousMap.toLp ⊤ volume ℂ u₀‖) Filter.atTop (𝓝 0) := by
  have hm_sub : Filter.Tendsto (fun k ↦ m k - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ by
      obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hm_top (N + 1)
      exact ⟨K, fun k hk ↦ Nat.le_sub_of_add_le (hK k hk)⟩
  refine ((tendsto_avgProjRaw_of_continuous u₀).comp hm_sub).congr fun k ↦ ?_
  dsimp [Function.comp_def]
  rw [Nat.sub_add_cancel (hm_pos k)]
  rfl
/-- Uniform convergence `‖𝐄_n(𝐏_n u_0) - u_0‖_∞ → 0` for `u_0 ∈ C([0, 1])` (L1406). -/
theorem tendsto_stepEmbed_avgProj_of_continuous (u₀ : C(I, ℂ)) :
    Filter.Tendsto (fun n : ℕ => ‖(stepEmbed (n + 1) (avgProj (n + 1)
      ⟨ContinuousMap.toLp ⊤ volume ℂ u₀, mem_regulatedSubspace_toLp u₀⟩) : Linf) -
        ContinuousMap.toLp ⊤ volume ℂ u₀‖) Filter.atTop (𝓝 0) :=
  (tendsto_avgProjRaw_of_continuous u₀).congr fun _ => rfl
/-- The raw integral operator `u ↦ (x ↦ ∫ y, w(x, y) * (u(y) - u(x)))` on `[0, 1]`. -/
def kernelRaw (w : I × I → ℝ) (u : I → ℂ) (x : I) : ℂ := ∫ y : I, (w (x, y) : ℂ) * (u y - u x)
private lemma integrable_slice {w : I × I → ℝ} (hwm : Measurable w) {M : ℝ} (hM : 0 ≤ M)
    (hwb : ∀ p, |w p| ≤ M) (u : Linf) (x : I) :
    Integrable (fun y : I => (w (x, y) : ℂ) * ((u : I → ℂ) y - (u : I → ℂ) x)) volume := by
  refine Integrable.of_bound (((Complex.measurable_ofReal.comp (hwm.comp
    (measurable_const.prodMk measurable_id))).aemeasurable.aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable u).sub aemeasurable_const.aestronglyMeasurable))
    (M * (‖u‖ + ‖(u : I → ℂ) x‖)) ?_
  filter_upwards [ae_norm_le_lp u] with y hy
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hwb (x, y)) ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hM
private lemma norm_kernelRaw_ae_le {w : I × I → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hwb : ∀ p, |w p| ≤ M) (u : Linf) : ∀ᵐ x ∂volume, ‖kernelRaw w u x‖ ≤ 2 * M * ‖u‖ := by
  filter_upwards [ae_norm_le_lp u] with x hx
  have hint : ∀ᵐ y ∂volume, ‖(w (x, y) : ℂ) * ((u : I → ℂ) y - (u : I → ℂ) x)‖ ≤ 2 * M * ‖u‖ := by
    filter_upwards [ae_norm_le_lp u] with y hy
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hwb (x, y)) ((norm_sub_le _ _).trans ((add_le_add hy hx).trans_eq
      (two_mul _).symm)) (norm_nonneg _) hM).trans_eq (by ring)
  simpa [kernelRaw, Measure.real] using norm_integral_le_of_norm_le_const hint
theorem memLp_kernelRaw {w : I × I → ℝ} (hwm : Measurable w) {M : ℝ} (hM : 0 ≤ M)
    (hwb : ∀ p, |w p| ≤ M) (u : Linf) : MemLp (kernelRaw w u) ⊤ (volume : Measure I) :=
  memLp_top_of_bound (((Complex.measurable_ofReal.comp hwm).aemeasurable.aestronglyMeasurable).mul
    (((Lp.aestronglyMeasurable u).comp_snd).sub
      ((Lp.aestronglyMeasurable u).comp_fst))).integral_prod_right'
    (2 * M * ‖u‖) (norm_kernelRaw_ae_le hM hwb u)
/-- The bounded integral operator `𝒲 : L^∞([0, 1]) →L[ℂ] L^∞([0, 1])` attached to `w`. -/
def kernelOpLTop (w : I × I → ℝ) (hwm : Measurable w) (hwb : ∃ M, ∀ p, |w p| ≤ M) :
    Linf →L[ℂ] Linf :=
  let M := max (Classical.choose hwb) 0; have hM : 0 ≤ M := le_max_right _ _
  have hwb' : ∀ p, |w p| ≤ M := fun p => (Classical.choose_spec hwb p).trans (le_max_left _ _)
  let F := memLp_kernelRaw hwm hM hwb'
  LinearMap.mkContinuous
    { toFun := fun u => (F u).toLp (kernelRaw w u)
      map_add' := fun u v => by
        ext1; filter_upwards [MemLp.coeFn_toLp (F (u + v)), MemLp.coeFn_toLp (F u),
          MemLp.coeFn_toLp (F v), Lp.coeFn_add (F u).toLp _, Lp.coeFn_add u v]
          with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]; simp only [kernelRaw]
        rw [← integral_add (integrable_slice hwm hM hwb' u x) (integrable_slice hwm hM hwb' v x)]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add u v] with y hy
        rw [h5, hy]; simp only [Pi.add_apply]; ring
      map_smul' := fun c u => by
        ext1; filter_upwards [MemLp.coeFn_toLp (F (c • u)), MemLp.coeFn_toLp (F u),
          Lp.coeFn_smul c (F u).toLp, Lp.coeFn_smul c u] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]; rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]
        simp only [kernelRaw]; rw [← integral_const_mul]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c u] with y hy
        rw [h4, hy]; simp only [Pi.smul_apply, smul_eq_mul]; ring }
    (2 * M) (fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; refine lp_norm_le_ae (by positivity) ?_
      filter_upwards [MemLp.coeFn_toLp (F u), norm_kernelRaw_ae_le hM hwb' u] with x h1 h2
      change ‖((F u).toLp (kernelRaw w u) : I → ℂ) x‖ ≤ 2 * M * ‖u‖; rwa [h1])
theorem kernelOpLTop_apply_ae (w : I × I → ℝ) (hwm : Measurable w) (hwb : ∃ M, ∀ p, |w p| ≤ M)
    (u : Linf) : (kernelOpLTop w hwm hwb u : I → ℂ) =ᵐ[volume] kernelRaw w u :=
  MemLp.coeFn_toLp (memLp_kernelRaw hwm (le_max_right _ _)
    (fun p => (Classical.choose_spec hwb p).trans (le_max_left _ _)) u)
private lemma kernelOpLTop_sum_stepBasisVec (w : I × I → ℝ) (n : ℕ) (c : Fin n → ℂ) :
    kernelOpLTop (avgStepKernel w n) (measurable_avgStepKernel w n) (avgStepKernel_bounded w n)
      (∑ j : Fin n, c j • stepBasisVec n j) =
      ∑ i : Fin n, (∑ j : Fin n, (avgTransitionRate w n i j : ℂ) * (c j - c i)) •
        stepBasisVec n i := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  · have : NeZero n := ⟨hn⟩; ext1
    filter_upwards [kernelOpLTop_apply_ae (avgStepKernel w n) (measurable_avgStepKernel w n)
      (avgStepKernel_bounded w n) (∑ j : Fin n, c j • stepBasisVec n j),
      sum_stepBasisVec_coeFn n c, sum_stepBasisVec_coeFn n
        (fun i => ∑ j : Fin n, (avgTransitionRate w n i j : ℂ) * (c j - c i))] with x h1 hx hrhs
    rw [h1, hrhs, eval_step_sum]; simp only [kernelRaw]
    have hint : (fun y : I => (avgStepKernel w n (x, y) : ℂ) *
        ((∑ j : Fin n, c j • stepBasisVec n j : Linf) y -
          (∑ j : Fin n, c j • stepBasisVec n j : Linf) x))
        =ᵐ[volume] fun y : I => ∑ j : Fin n, ((avgCellKernelVal w n (cellIndex n x) j : ℂ) *
          (c j - c (cellIndex n x))) * (regularHalfOpenCell n j).indicator 1 y := by
      filter_upwards [sum_stepBasisVec_coeFn n c] with y hy
      rw [hx, hy, eval_step_sum, eval_step_sum, avgStepKernel_eq_avgCellKernelVal w n x y,
        eval_step_sum]
    rw [integral_congr_ae hint, integral_finsetSum _ fun j _ => ((integrableOn_const
      (measure_ne_top volume _)).integrable_indicator
        (measurableSet_regularHalfOpenCell n j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_indicator (measurableSet_regularHalfOpenCell n j)]
    simp only [Pi.one_apply]; rw [setIntegral_const, vol_halfOpen, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, one_div,
      avgTransitionRate_eq]; simp; ring
/-- The discrete diffusion operator `𝒲_n : X_n →L[ℂ] X_n` induced by `avgStepKernel w n`. -/
def stepKernelOp (w : I × I → ℝ) (n : ℕ) : stepSubspace n →L[ℂ] stepSubspace n :=
  let T := kernelOpLTop (avgStepKernel w n) (measurable_avgStepKernel w n)
    (avgStepKernel_bounded w n)
  LinearMap.mkContinuous
    { toFun := fun v => ⟨T v.1, by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp v.2
        rw [← hc, kernelOpLTop_sum_stepBasisVec]; exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      map_add' := fun u v => by ext; simp [T.map_add]
      map_smul' := fun c u => by ext; simp [T.map_smul] } ‖T‖ (fun v => T.le_opNorm v.1)
/-- Continuous-time Markov chain generator matrix on `Fin n` attached to `W_n^a`. -/
def masterGeneratorMatrix (w : I × I → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (avgTransitionRate w n i j : ℂ) -
    if i = j then ∑ k : Fin n, (avgTransitionRate w n k i : ℂ) else 0
/-- Finite-state transition probability matrix `p_t^{(n)}(i, j) = exp(t · Q_n)_{ij}`. -/
def transitionProbApprox (w : I × I → ℝ) (n : ℕ) (t : ℝ) (i j : Fin n) : ℂ :=
  NormedSpace.exp (t • masterGeneratorMatrix w n) i j
theorem hasDerivAt_transitionProbApprox (w : I × I → ℝ) (n : ℕ) (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => transitionProbApprox w n s i j)
      (∑ k : Fin n, ((avgTransitionRate w n i k : ℂ) * transitionProbApprox w n t k j -
        (avgTransitionRate w n k i : ℂ) * transitionProbApprox w n t i j)) t := by
  open scoped Matrix.Norms.Operator in
  let projIJ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      cont := (continuous_apply j).comp (continuous_apply i) }
  refine (projIJ.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (masterGeneratorMatrix w n) t)).congr_deriv ?_
  change (masterGeneratorMatrix w n * NormedSpace.exp (t • masterGeneratorMatrix w n)) i j = _
  rw [Matrix.mul_apply]; simp [masterGeneratorMatrix, transitionProbApprox, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_mul]
/-- **Proposition 3.2 (`eqn:5`, L1316–1328)**: For symmetric `w` and `n ≥ 1`, a curve
`u(t) = ∑ j, (n · p_j(t)) χ_{I_j} ∈ X_n` solves `du/dt = 𝒲_n u(t)` iff `(p_i(t))` solves the
Master Equation (`eqn:1`). -/
theorem hasDerivAt_stepKernelOp_iff_masterEquation {w : I × I → ℝ}
    (hw_symm : ∀ p : I × I, w p.swap = w p) (n : ℕ) [NeZero n] (p : Fin n → ℝ → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (⟨∑ j : Fin n, ((n : ℂ) * p j s) • stepBasisVec n j,
        stepSubspace_sum_mem n _⟩ : stepSubspace n))
      (stepKernelOp w n ⟨∑ j : Fin n, ((n : ℂ) * p j t) • stepBasisVec n j,
        stepSubspace_sum_mem n _⟩) t ↔
      ∀ i : Fin n, HasDerivAt (p i) (∑ j : Fin n, ((avgTransitionRate w n i j : ℂ) * p j t -
        (avgTransitionRate w n j i : ℂ) * p i t)) t := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let B : Module.Basis (Fin n) ℂ (stepSubspace n) :=
    Module.Basis.span (linearIndependent_stepBasisVec n)
  have hB (i : Fin n) : (B i : Linf) = stepBasisVec n i :=
    congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_stepBasisVec n) i)
  have hcoe (c : Fin n → ℂ) : (↑(∑ j : Fin n, c j • B j) : Linf) =
      ∑ j : Fin n, c j • stepBasisVec n j := by
    change (stepSubspace n).subtype (∑ j : Fin n, c j • B j) = _
    rw [map_sum (stepSubspace n).subtype]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul (stepSubspace n).subtype, Submodule.coe_subtype, hB]
  have hu (s : ℝ) : (⟨∑ j : Fin n, ((n : ℂ) * p j s) • stepBasisVec n j,
      stepSubspace_sum_mem n _⟩ : stepSubspace n) =
      ∑ j : Fin n, ((n : ℂ) * p j s) • B j := by ext1; exact (hcoe _).symm
  have hstep : stepKernelOp w n (∑ j : Fin n, ((n : ℂ) * p j t) • B j) =
      ∑ i : Fin n, ((n : ℂ) * ∑ j : Fin n, ((avgTransitionRate w n i j : ℂ) * p j t -
        (avgTransitionRate w n j i : ℂ) * p i t)) • B i := by
    ext1; change (kernelOpLTop (avgStepKernel w n) (measurable_avgStepKernel w n)
      (avgStepKernel_bounded w n)) (↑(∑ j : Fin n, ((n : ℂ) * p j t) • B j)) =
      ↑(∑ i : Fin n, ((n : ℂ) * ∑ j : Fin n, ((avgTransitionRate w n i j : ℂ) * p j t -
        (avgTransitionRate w n j i : ℂ) * p i t)) • B i)
    rw [hcoe, hcoe, kernelOpLTop_sum_stepBasisVec]
    refine Finset.sum_congr rfl fun i _ => ?_; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [avgTransitionRate_symm hw_symm n j i]; ring
  simp_rw [hu, hstep]
  let coord (i : Fin n) := (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Fin n => ℂ) i).comp B.equivFunL.toContinuousLinearMap
  have hcoord (i : Fin n) (c : Fin n → ℂ) : (coord i) (∑ j : Fin n, c j • B j) = c i := by
    simp [coord, Finsupp.single_apply, mul_ite, Finset.sum_ite_eq']
  refine ⟨fun h i => ?_, fun hp => ?_⟩
  · have hi := ((coord i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
    change HasDerivAt (fun s : ℝ => (coord i) (∑ j : Fin n, ((n : ℂ) * p j s) • B j))
      ((coord i) (∑ i' : Fin n, ((n : ℂ) * ∑ j : Fin n, ((avgTransitionRate w n i' j : ℂ) *
        p j t - (avgTransitionRate w n j i' : ℂ) * p i' t)) • B i')) t at hi
    simp_rw [hcoord] at hi; simpa [hn'] using HasDerivAt.const_mul (n : ℂ)⁻¹ hi
  · exact HasDerivAt.fun_sum (fun i _ => (HasDerivAt.const_mul (n : ℂ) (hp i)).smul_const (B i))
/-- Operator-norm bound `‖𝒲_1 - 𝒲_2‖ ≤ 2 * C` whenever `|w_1 - w_2| ≤ C` almost everywhere. -/
theorem norm_kernelOpLTop_sub_le {w₁ w₂ : I × I → ℝ}
    (hwm₁ : Measurable w₁) (hwb₁ : ∃ M, ∀ p, |w₁ p| ≤ M)
    (hwm₂ : Measurable w₂) (hwb₂ : ∃ M, ∀ p, |w₂ p| ≤ M)
    {C : ℝ} (hC : 0 ≤ C) (hae : ∀ᵐ p : I × I ∂volume, |w₁ p - w₂ p| ≤ C) :
    ‖kernelOpLTop w₁ hwm₁ hwb₁ - kernelOpLTop w₂ hwm₂ hwb₂‖ ≤ 2 * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [sub_apply]; refine lp_norm_le_ae (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (kernelOpLTop w₁ hwm₁ hwb₁ u) (kernelOpLTop w₂ hwm₂ hwb₂ u),
    kernelOpLTop_apply_ae w₁ hwm₁ hwb₁ u, kernelOpLTop_apply_ae w₂ hwm₂ hwb₂ u,
    ae_norm_le_lp u, Measure.ae_ae_of_ae_prod hae] with x hxsub hx1 hx2 hxu hae_y
  rw [hxsub, Pi.sub_apply, hx1, hx2, kernelRaw, kernelRaw, ← integral_sub
    (integrable_slice hwm₁ (le_max_right _ _) (fun p => (Classical.choose_spec hwb₁ p).trans
      (le_max_left _ _)) u x) (integrable_slice hwm₂ (le_max_right _ _)
      (fun p => (Classical.choose_spec hwb₂ p).trans (le_max_left _ _)) u x)]
  refine (norm_integral_le_of_norm_le_const (C := 2 * C * ‖u‖) ?_).trans_eq (by simp)
  filter_upwards [hae_y, ae_norm_le_lp u] with y hy huy
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul hy ((norm_sub_le _ _).trans ((add_le_add huy hxu).trans_eq
    (two_mul _).symm)) (norm_nonneg _) hC).trans_eq (by ring)
/-- **Duhamel's variation-of-parameters formula** (L1423–1429) for bounded operators `A, B`. -/
theorem duhamel_exp_sub_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (v : E) (t : ℝ) : NormedSpace.exp (t • A) v - NormedSpace.exp (t • B) v =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) ((A - B) (NormedSpace.exp (s • B) v)) := by
  let Φ : ℝ → E →L[ℂ] E := fun s => NormedSpace.exp ((t - s) • A) * NormedSpace.exp (s • B)
  have hderiv (s : ℝ) : HasDerivAt (fun r : ℝ => Φ r v)
      (-(NormedSpace.exp ((t - s) • A) ((A - B) (NormedSpace.exp (s • B) v)))) s := by
    refine (((ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.mul (by simpa [Function.comp_def, smul_neg, neg_smul] using
        (hasDerivAt_exp_smul_const A (t - s)).scomp s ((hasDerivAt_id s).const_sub t))
        (hasDerivAt_exp_smul_const' B s))).congr_deriv ?_
    change ((-(NormedSpace.exp ((t - s) • A) * A) * NormedSpace.exp (s • B) +
      NormedSpace.exp ((t - s) • A) * (B * NormedSpace.exp (s • B))) v) = _
    simp only [add_apply, neg_apply, mul_apply_eq_comp, sub_apply, map_sub]; abel
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (((((NormedSpace.contDiff_exp ℝ (k := 0)).continuous.comp ((continuous_const.sub
      continuous_id).smul continuous_const)).clm_apply ((A - B).continuous.comp
      (((NormedSpace.contDiff_exp ℝ (k := 0)).continuous.comp (continuous_id.smul
      continuous_const)).clm_apply continuous_const))).neg).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg, show Φ t v - Φ 0 v =
    NormedSpace.exp (t • B) v - NormedSpace.exp (t • A) v by simp [Φ]] at hint
  rw [← neg_sub (NormedSpace.exp (t • B) v), ← hint, neg_neg]
/-- Operator-norm bound `‖exp(tA)v - exp(tB)v‖ ≤ T * exp(T * (‖A‖ + ‖B‖)) * ‖A - B‖ * ‖v‖`
for `0 ≤ t ≤ T`. -/
theorem norm_exp_sub_exp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E]
    (A B : E →L[ℂ] E) (v : E) {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖NormedSpace.exp (t • A) v - NormedSpace.exp (t • B) v‖ ≤
      T * Real.exp (T * (‖A‖ + ‖B‖)) * ‖A - B‖ * ‖v‖ := by
  have hexp (L : E →L[ℂ] E) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) :
      ‖NormedSpace.exp (s • L)‖ ≤ Real.exp (T * ‖L‖) :=
    (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le L s).trans (by
      rw [Real.norm_eq_abs, abs_of_nonneg hs0, mul_comm T]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT (norm_nonneg L)))
  rw [duhamel_exp_sub_exp]; refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (T * (‖A‖ + ‖B‖)) * ‖A - B‖ * ‖v‖) fun s hs => ?_).trans ?_
  · rw [Set.uIoc_of_le ht0, Set.mem_Ioc] at hs
    have hA := hexp A (sub_nonneg.mpr hs.2) (by linarith [hs.1])
    have hB := hexp B hs.1.le (hs.2.trans htT)
    calc ‖NormedSpace.exp ((t - s) • A) ((A - B) (NormedSpace.exp (s • B) v))‖
        ≤ ‖NormedSpace.exp ((t - s) • A)‖ * (‖A - B‖ * (‖NormedSpace.exp (s • B)‖ * ‖v‖)) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ Real.exp (T * ‖A‖) * (‖A - B‖ * (Real.exp (T * ‖B‖) * ‖v‖)) := by gcongr
      _ = Real.exp (T * (‖A‖ + ‖B‖)) * ‖A - B‖ * ‖v‖ := by rw [mul_add, Real.exp_add]; ring
  · rw [sub_zero, abs_of_nonneg ht0]
    exact (mul_le_mul_of_nonneg_left htT (by positivity)).trans_eq (by ring)
theorem tendsto_avgStepKernel_uniform_of_continuous {w : I × I → ℝ} (hw : Continuous w) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ p : I × I, |avgStepKernel w (n + 1) p - w p| ≤ ε := by
  intro ε hε; obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hw) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ); rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn p => ?_⟩; rw [avgStepKernel_eq_avgCellKernelVal w (n + 1) p.1 p.2]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  let S := regularCell (n + 1) (cellIndex (n + 1) p.1) ×ˢ
    regularCell (n + 1) (cellIndex (n + 1) p.2)
  have hconst : w p = ((n + 1 : ℕ) : ℝ) ^ 2 * ∫ _ in S, w p := by
    rw [setIntegral_const, vol_cell_prod, smul_eq_mul]; field_simp
  have hint_sub : ∫ q in S, (w q - w p) = (∫ q in S, w q) - ∫ _ in S, w p := integral_sub
    ((hw.continuousOn.integrableOn_compact isCompact_univ).mono_set (Set.subset_univ S))
    (integrableOn_const (measure_ne_top volume S))
  rw [avgCellKernelVal]; change |((n + 1 : ℕ) : ℝ) ^ 2 * (∫ q in S, w q) - w p| ≤ ε
  rw [hconst, ← mul_sub, ← hint_sub, abs_mul, abs_pow, Nat.abs_cast]
  have hlt : 1 / ((n + 1 : ℕ) : ℝ) < δ := (div_lt_iff₀ (by positivity)).mpr (by
    push_cast; nlinarith [(div_lt_iff₀' hδ).mp hN, (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)])
  have hint : ‖∫ q in S, (w q - w p)‖ ≤ ε * volume.real S :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top (volume : Measure (I × I)) S)
      fun q hq => by
        simpa [Real.norm_eq_abs, Real.dist_eq] using (hδw (Prod.dist_eq.trans_lt (max_lt
          ((dist_le_inv hq.1 (mem_regularCell_cellIndex _ _)).trans_lt hlt)
          ((dist_le_inv hq.2 (mem_regularCell_cellIndex _ _)).trans_lt hlt)))).le
  rw [Real.norm_eq_abs, vol_cell_prod] at hint
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by field_simp)
/-- **Theorem 3.3 (`teo:6.1`, L1368–1375)**: For any sequence of partition sizes `m k > 0` with
`m k → ∞` (such as a refining sequence `m k = p ^ k` or `m n = n + 1`), if `w_{m_k}^a → w` in
`L^∞([0, 1]^2)`, then for any continuous `u_0 ∈ C([0, 1])` and `T ≥ 0`,
`exp(t 𝒲_{m_k}) 𝐄_{m_k} 𝐏_{m_k} u_0 → exp(t 𝒲) u_0` uniformly on `[0, T]` in `L^∞([0, 1])`. -/
theorem tendsto_sup_norm_approx_cauchy {w : I × I → ℝ}
    (hwm : Measurable w) (hwb : ∃ M, ∀ p, |w p| ≤ M)
    {m : ℕ → ℕ} (hm_pos : ∀ k, 0 < m k) (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hw_essSup : ∀ ε > 0, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ᵐ p : I × I ∂volume, |avgStepKernel w (m k) p - w p| ≤ ε)
    (u₀ : C(I, ℂ)) {T : ℝ} (hT : 0 ≤ T) : Filter.Tendsto (fun k : ℕ => ⨆ t ∈ Set.Icc (0 : ℝ) T,
      ‖NormedSpace.exp (t • kernelOpLTop (avgStepKernel w (m k))
          (measurable_avgStepKernel w (m k)) (avgStepKernel_bounded w (m k)))
          (stepEmbed (m k) (avgProj (m k) ⟨ContinuousMap.toLp ⊤ volume ℂ u₀,
            mem_regulatedSubspace_toLp u₀⟩) : Linf) -
        NormedSpace.exp (t • kernelOpLTop w hwm hwb) (ContinuousMap.toLp ⊤ volume ℂ u₀)‖)
      Filter.atTop (𝓝 0) := by
  let W := kernelOpLTop w hwm hwb; let u0 := ContinuousMap.toLp ⊤ volume ℂ u₀
  let Wn : ℕ → _ := fun k => kernelOpLTop (avgStepKernel w (m k))
    (measurable_avgStepKernel w (m k)) (avgStepKernel_bounded w (m k))
  let u0n : ℕ → _ := fun k =>
    (stepEmbed (m k) (avgProj (m k) ⟨u0, mem_regulatedSubspace_toLp u₀⟩)).1
  have hOp : Filter.Tendsto (fun k : ℕ => ‖Wn k - W‖) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hw_essSup (ε / 4) (by linarith))
    refine ⟨N, fun k hk => ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    linarith [norm_kernelOpLTop_sub_le (measurable_avgStepKernel w (m k))
      (avgStepKernel_bounded w (m k)) hwm hwb (by positivity) (hN k hk)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hOp 1 zero_lt_one
  let K := max (‖W‖ + 1) ((Finset.range (N + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k => ‖Wn k‖)
  have hK (k : ℕ) : ‖Wn k‖ ≤ K := by
    by_cases hk : k ≤ N
    · exact (Finset.le_sup' (fun j => ‖Wn j‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
    · have hd : ‖Wn k - W‖ < 1 := by simpa [Real.dist_eq] using hN k (Nat.le_of_not_ge hk)
      have htri : ‖Wn k‖ ≤ ‖Wn k - W‖ + ‖W‖ := by simpa using norm_add_le (Wn k - W) W
      exact (by linarith : ‖Wn k‖ ≤ ‖W‖ + 1).trans (le_max_left _ _)
  let C1 : ℝ := T * Real.exp (T * (K + ‖W‖)) * ‖u0‖; let C2 : ℝ := Real.exp (T * ‖W‖)
  have hsum : Filter.Tendsto (fun k : ℕ => C1 * ‖Wn k - W‖ + C2 * ‖u0n k - u0‖) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hOp.const_mul C1).add
        ((tendsto_stepEmbed_avgProj_of_continuous_along u₀ hm_pos hm_top).const_mul C2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ =>
    Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) (fun k => ciSup_le ?_)
  intro t; by_cases ht : t ∈ Set.Icc (0 : ℝ) T
  · rw [ciSup_pos ht, show NormedSpace.exp (t • Wn k) (u0n k) - NormedSpace.exp (t • W) u0 =
      (NormedSpace.exp (t • Wn k) (u0n k) - NormedSpace.exp (t • W) (u0n k)) +
        NormedSpace.exp (t • W) (u0n k - u0) by rw [map_sub]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hK' : Real.exp (T * (‖Wn k‖ + ‖W‖)) ≤ Real.exp (T * (K + ‖W‖)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add (hK k) le_rfl) hT)
      have hu0n : ‖u0n k‖ ≤ ‖u0‖ := norm_avgProjRaw_le (m k) u0
      refine (norm_exp_sub_exp_le (Wn k) W (u0n k) ht.1 ht.2).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK' hT) (norm_nonneg _))
        hu0n (norm_nonneg _) (by positivity)).trans_eq ?_)
      dsimp [C1]; ring
    · have hexpW : ‖NormedSpace.exp (t • W)‖ ≤ C2 := (TauCeti.norm_exp_smul_le
        ContinuousLinearMap.norm_id_le W t).trans (by
          rw [Real.norm_eq_abs, abs_of_nonneg ht.1, mul_comm]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg W)))
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hexpW
        (norm_nonneg _))
  · rw [ciSup_neg ht]; exact Real.sSup_empty.le.trans (by positivity)
/-- Corollary of Theorem 3.3 (`teo:6.1`) for continuous kernels `w : I × I → ℝ`. -/
theorem tendsto_sup_norm_approx_cauchy_of_continuous {w : I × I → ℝ} (hw : Continuous w)
    (u₀ : C(I, ℂ)) {T : ℝ} (hT : 0 ≤ T) : Filter.Tendsto (fun n : ℕ =>
      ⨆ t ∈ Set.Icc (0 : ℝ) T, ‖NormedSpace.exp (t • kernelOpLTop (avgStepKernel w (n + 1))
          (measurable_avgStepKernel w (n + 1)) (avgStepKernel_bounded w (n + 1)))
          (stepEmbed (n + 1) (avgProj (n + 1) ⟨ContinuousMap.toLp ⊤ volume ℂ u₀,
            mem_regulatedSubspace_toLp u₀⟩) : Linf) -
        NormedSpace.exp (t • kernelOpLTop w hw.measurable ⟨‖(⟨w, hw⟩ : C(I × I, ℝ))‖, fun p => by
            simpa [Real.norm_eq_abs] using
              (ContinuousMap.norm_coe_le_norm (⟨w, hw⟩ : C(I × I, ℝ)) p)⟩)
          (ContinuousMap.toLp ⊤ volume ℂ u₀)‖) Filter.atTop (𝓝 0) :=
  tendsto_sup_norm_approx_cauchy hw.measurable _ (fun _ ↦ Nat.succ_pos _)
    (Filter.tendsto_add_atTop_nat 1) (fun ε hε =>
      (tendsto_avgStepKernel_uniform_of_continuous hw ε hε).mono fun _ h =>
        Eventually.of_forall h) u₀ hT

/-- Embedding `C([0, 1], ℂ) → L^∞([0, 1])` preserves the supremum norm. -/
theorem norm_continuousMap_toLp_top (φ : C(I, ℂ)) :
    ‖ContinuousMap.toLp ⊤ (volume : Measure I) ℂ φ‖ = ‖φ‖ := by
  refine le_antisymm ?_ ?_
  · refine lp_norm_le_ae (norm_nonneg φ) ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) (μ := volume) φ] with x hx
    rw [hx]; exact φ.norm_coe_le_norm x
  · by_cases hφ : ‖φ‖ = 0
    · rw [hφ]; exact norm_nonneg _
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (continuous_norm.comp φ.continuous).continuousOn
      have hnorm_eq : ‖φ‖ = ‖φ x₀‖ :=
        le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ hx₀ trivial)
          (φ.norm_coe_le_norm x₀)
      obtain ⟨δ, hδ, hδφ⟩ := Metric.continuous_iff.mp φ.continuous x₀ ε hε
      let r : ℝ := min (δ / 2) (1 / 2)
      have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
      have hr_lt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hr_half : r ≤ 1 / 2 := min_le_right _ _
      let S : Set I := if (x₀ : ℝ) ≤ 1 / 2
        then {y : I | (x₀ : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) ≤ (x₀ : ℝ) + r}
        else {y : I | (x₀ : ℝ) - r ≤ (y : ℝ) ∧ (y : ℝ) ≤ (x₀ : ℝ)}
      have hS_vol : volume S = ENNReal.ofReal r := by
        by_cases hx : (x₀ : ℝ) ≤ 1 / 2
        · have hS_eq : S = {y : I | (x₀ : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) ≤ (x₀ : ℝ) + r} :=
            ite_eq_left_iff.mpr fun h ↦ absurd hx h
          rw [hS_eq, unitInterval.volume_apply,
            subtype_image_Ico_Icc (x₀ : ℝ) ((x₀ : ℝ) + r) x₀.2.1 (by linarith)
              fun _ ↦ Iff.rfl,
            Real.volume_Icc]
          congr 1; ring
        · have hxgt : 1 / 2 < (x₀ : ℝ) := not_le.mp hx
          have hS_eq : S = {y : I | (x₀ : ℝ) - r ≤ (y : ℝ) ∧ (y : ℝ) ≤ (x₀ : ℝ)} :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hx
          rw [hS_eq, unitInterval.volume_apply,
            subtype_image_Ico_Icc ((x₀ : ℝ) - r) (x₀ : ℝ) (by linarith) x₀.2.2
              fun _ ↦ Iff.rfl,
            Real.volume_Icc]
          congr 1; ring
      have hS_ne : volume S ≠ 0 := by rw [hS_vol]; exact (ENNReal.ofReal_pos.mpr hr_pos).ne'
      let u := ContinuousMap.toLp ⊤ (volume : Measure I) ℂ φ
      have hae : ∀ᵐ y : I ∂volume, (u : I → ℂ) y = φ y ∧ ‖(u : I → ℂ) y‖ ≤ ‖u‖ :=
        (ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) (μ := volume) φ).and (ae_norm_le_lp u)
      obtain ⟨y, hyS, hy_eq, hy_le⟩ :
          ∃ y ∈ S, (u : I → ℂ) y = φ y ∧ ‖(u : I → ℂ) y‖ ≤ ‖u‖ := by
        by_contra hnone
        have hsub : S ⊆ {y : I | (u : I → ℂ) y = φ y ∧ ‖(u : I → ℂ) y‖ ≤ ‖u‖}ᶜ :=
          fun y hy h ↦ hnone ⟨y, hy, h⟩
        exact hS_ne (measure_mono_null hsub hae)
      have hdist : dist y x₀ < δ := by
        have hy_r : dist y x₀ ≤ r := by
          by_cases hx : (x₀ : ℝ) ≤ 1 / 2
          · rw [show S = {y : I | (x₀ : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) ≤ (x₀ : ℝ) + r} from
              ite_eq_left_iff.mpr fun h ↦ absurd hx h] at hyS
            rw [Subtype.dist_eq, Real.dist_eq, abs_le]
            exact ⟨by linarith [hyS.1], by linarith [hyS.2]⟩
          · rw [show S = {y : I | (x₀ : ℝ) - r ≤ (y : ℝ) ∧ (y : ℝ) ≤ (x₀ : ℝ)} from
              ite_eq_right_iff.mpr fun h ↦ absurd h hx] at hyS
            rw [Subtype.dist_eq, Real.dist_eq, abs_le]
            exact ⟨by linarith [hyS.1], by linarith [hyS.2]⟩
        exact hy_r.trans_lt hr_lt
      have hφy : dist (φ y) (φ x₀) < ε := hδφ y hdist
      have hsub : ‖φ x₀‖ - ‖φ y‖ ≤ ‖φ x₀ - φ y‖ := norm_sub_norm_le _ _
      rw [← dist_eq_norm, dist_comm] at hsub
      rw [hnorm_eq]; linarith [hy_eq ▸ hy_le]

/-- `t ↦ NormedSpace.exp (t • stepKernelOp w n) v` solves the finite-dimensional Cauchy
problem `du/dt = 𝒲_n u(t)` on `stepSubspace n` (Eq. `eqn:5`). -/
theorem hasDerivAt_exp_stepKernelOp (w : I × I → ℝ) (n : ℕ) (v : stepSubspace n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • stepKernelOp w n) v)
      (stepKernelOp w n (NormedSpace.exp (t • stepKernelOp w n) v)) t := by
  have h :=
    ((ContinuousLinearMap.apply ℂ (stepSubspace n) v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_exp_smul_const' (stepKernelOp w n) t)
  simp only [Function.comp_def, ContinuousLinearMap.mul_def] at h
  exact h

private lemma exp_restrictScalars_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (t : ℝ) (v : E) :
    NormedSpace.exp (t • A.restrictScalars ℝ) v = NormedSpace.exp (t • A) v := by
  have hpow (k : ℕ) (x : E) : ((t • A.restrictScalars ℝ) ^ k) x = ((t • A) ^ k) x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact ih ((t • A) x)
  have hs1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A.restrictScalars ℝ)).map
    (ContinuousLinearMap.apply ℝ E v) (ContinuousLinearMap.apply ℝ E v).continuous
  have hs2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • A)).map
    (ContinuousLinearMap.apply ℂ E v) (ContinuousLinearMap.apply ℂ E v).continuous
  refine (hs1.congr_fun fun k ↦ ?_).unique hs2
  symm
  change (((k.factorial : ℝ)⁻¹) • (t • A.restrictScalars ℝ) ^ k) v =
    (((k.factorial : ℂ)⁻¹) • (t • A) ^ k) v
  rw [smul_apply, smul_apply, hpow, ← algebraMap_smul ℂ ((k.factorial : ℝ)⁻¹)]
  congr 1
  simp only [map_inv₀, map_natCast]

/-- Uniqueness for the finite-dimensional Cauchy problem (`eqn:5`) on `stepSubspace n`. -/
theorem stepKernelOp_cauchy_unique (w : I × I → ℝ) (n : ℕ)
    {v : stepSubspace n} {u : ℝ → stepSubspace n} (hu0 : u 0 = v)
    (hudiff : ∀ t ≥ 0, HasDerivAt u (stepKernelOp w n (u t)) t) {t : ℝ} (ht : 0 ≤ t) :
    u t = NormedSpace.exp (t • stepKernelOp w n) v := by
  have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
    (A := (stepKernelOp w n).restrictScalars ℝ)
    (fun s hs ↦ (hudiff s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hudiff s hs).hasDerivWithinAt) ht
  rw [hu0] at heq
  exact heq.trans (exp_restrictScalars_apply (stepKernelOp w n) t v)

/-- Embedding of `exp(t • stepKernelOp w n) v` into `L^∞([0, 1])` agrees with
`exp(t • kernelOpLTop (avgStepKernel w n)) (stepEmbed n v)`. -/
theorem stepEmbed_exp_stepKernelOp_eq (w : I × I → ℝ) (n : ℕ) (v : stepSubspace n)
    (t : ℝ) :
    (stepEmbed n (NormedSpace.exp (t • stepKernelOp w n) v) : Linf) =
      NormedSpace.exp (t • kernelOpLTop (avgStepKernel w n)
        (measurable_avgStepKernel w n) (avgStepKernel_bounded w n))
        (stepEmbed n v : Linf) := by
  let S := stepKernelOp w n
  let T := kernelOpLTop (avgStepKernel w n) (measurable_avgStepKernel w n)
    (avgStepKernel_bounded w n)
  let ι : stepSubspace n →L[ℂ] Linf := (stepSubspace n).subtypeL
  have hι_step (u : stepSubspace n) : ι (S u) = T (ι u) := rfl
  have hpow (k : ℕ) (u : stepSubspace n) :
      ι (((t • S) ^ k) u) = ((t • T) ^ k) (ι u) := by
    induction k generalizing u with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have hsm (y : stepSubspace n) : ι ((t • S) y) = (t • T) (ι y) := by
        change ι (t • S y) = t • T (ι y)
        exact ((ι.restrictScalars ℝ).map_smul t (S y)).trans (congrArg (t • ·) (hι_step y))
      rw [ih ((t • S) u), hsm u]
  have hsS := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • S)).map
    (ι.comp (ContinuousLinearMap.apply ℂ (stepSubspace n) v))
    (ι.comp (ContinuousLinearMap.apply ℂ (stepSubspace n) v)).continuous
  have hsT := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • T)).map
    (ContinuousLinearMap.apply ℂ Linf (ι v))
    (ContinuousLinearMap.apply ℂ Linf (ι v)).continuous
  have hsS' : HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • (t • T) ^ k) (ι v))
      (ι (NormedSpace.exp (t • S) v)) :=
    hsS.congr_fun fun k ↦ by
      symm
      change ι ((((k.factorial : ℂ)⁻¹) • (t • S) ^ k) v) = _
      rw [smul_apply, map_smul, hpow, smul_apply]
  exact hsS'.unique hsT

/-- Embed a real continuous function `u : C(I, ℝ)` into `C(I, ℂ)`. -/
def complexifyC (u : C(I, ℝ)) : C(I, ℂ) :=
  ⟨fun x ↦ (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩

/-- Pointwise evaluation of `complexifyC`. -/
@[simp] theorem complexifyC_apply (u : C(I, ℝ)) (x : I) : complexifyC u x = (u x : ℂ) := by rfl

/-- `complexifyC` preserves the supremum norm. -/
theorem norm_complexifyC (u : C(I, ℝ)) : ‖complexifyC u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun x ↦ ?_
    simpa [Complex.norm_real, Real.norm_eq_abs] using u.norm_coe_le_norm x
  · refine (ContinuousMap.norm_le _ (norm_nonneg (complexifyC u))).mpr fun x ↦ ?_
    simpa [Complex.norm_real, Real.norm_eq_abs] using (complexifyC u).norm_coe_le_norm x

/-- `ℝ`-linear isometric embedding `C([0, 1], ℝ) →L[ℝ] L^∞([0, 1], ℂ)`. -/
def toLpComplexCLM : C(I, ℝ) →L[ℝ] Linf :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ContinuousMap.toLp ⊤ (volume : Measure I) ℂ (complexifyC u)
      map_add' := fun u v ↦ by
        have hadd : complexifyC (u + v) = complexifyC u + complexifyC v := by
          ext x; simp [complexifyC]
        rw [hadd, map_add]
      map_smul' := fun c u ↦ by
        have hsm : complexifyC (c • u) = (c : ℂ) • complexifyC u := by
          ext x; simp [complexifyC, Complex.real_smul]
        rw [hsm, RingHom.id_apply, map_smul]; rfl }
    1 fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_continuousMap_toLp_top, norm_complexifyC]

/-- `toLpComplexCLM u` lies in `regulatedSubspace`. -/
theorem mem_regulatedSubspace_toLpComplexCLM (u : C(I, ℝ)) :
    toLpComplexCLM u ∈ regulatedSubspace := by
  have h : toLpComplexCLM u = ContinuousMap.toLp ⊤ (volume : Measure I) ℂ (complexifyC u) := by
    rfl
  rw [h]
  exact mem_regulatedSubspace_toLp (complexifyC u)

/-- Norm preservation `‖toLpComplexCLM u‖ = ‖u‖`. -/
theorem norm_toLpComplexCLM (u : C(I, ℝ)) : ‖toLpComplexCLM u‖ = ‖u‖ :=
  (norm_continuousMap_toLp_top (complexifyC u)).trans (norm_complexifyC u)

/-- `toLpComplexCLM` intertwines `kernelOpCLM` with `kernelOpLTop`. -/
theorem toLpComplexCLM_kernelOpCLM {w : I × I → ℝ} {M : ℝ}
    (hwm : Measurable w) (hwb : ∀ x y, |w (x, y)| ≤ M)
    (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
    (u : C(I, ℝ)) :
    toLpComplexCLM (kernelOpCLM w hwb (row_integrable_of_bdd hwm hwb) hw_cont u) =
      kernelOpLTop w hwm ⟨M, fun p ↦ hwb p.1 p.2⟩ (toLpComplexCLM u) := by
  ext1
  have hL := ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) (μ := volume)
    (complexifyC (kernelOpCLM w hwb (row_integrable_of_bdd hwm hwb) hw_cont u))
  have hR := kernelOpLTop_apply_ae w hwm ⟨M, fun p ↦ hwb p.1 p.2⟩ (toLpComplexCLM u)
  have hu := ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) (μ := volume) (complexifyC u)
  filter_upwards [hL, hR, hu] with x hxL hxR hxu
  have hxL' : (toLpComplexCLM (kernelOpCLM w hwb (row_integrable_of_bdd hwm hwb) hw_cont u) :
      I → ℂ) x = complexifyC (kernelOpCLM w hwb (row_integrable_of_bdd hwm hwb) hw_cont u) x :=
    hxL
  rw [hxL', hxR, complexifyC_apply, kernelOpCLM_apply, kernelOp_apply, kernelRaw,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hu] with y hyu
  have hy' : (toLpComplexCLM u : I → ℂ) y = (u y : ℂ) := hyu
  have hx' : (toLpComplexCLM u : I → ℂ) x = (u x : ℂ) := hxu
  rw [hy', hx']
  simp only [Complex.ofReal_mul, Complex.ofReal_sub]

/-- `toLpComplexCLM` intertwines `fellerOpSemigroup` (`CauchyProblem`) on `C([0, 1], ℝ)` with
`exp(t • kernelOpLTop w)` on `L^∞([0, 1], ℂ)`. -/
theorem toLpComplexCLM_fellerOpSemigroup {w : I × I → ℝ} {M : ℝ}
    (hwm : Measurable w) (hwb : ∀ x y, |w (x, y)| ≤ M)
    (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
    (t : ℝ) (u₀ : C(I, ℝ)) :
    toLpComplexCLM (fellerOpSemigroup w hwb (row_integrable_of_bdd hwm hwb) hw_cont t u₀) =
      NormedSpace.exp (t • kernelOpLTop w hwm ⟨M, fun p ↦ hwb p.1 p.2⟩)
        (toLpComplexCLM u₀) := by
  let W := kernelOpCLM w hwb (row_integrable_of_bdd hwm hwb) hw_cont
  let T := kernelOpLTop w hwm ⟨M, fun p ↦ hwb p.1 p.2⟩
  have hpow (k : ℕ) (u : C(I, ℝ)) :
      toLpComplexCLM (((t • W) ^ k) u) = ((t • T) ^ k) (toLpComplexCLM u) := by
    induction k generalizing u with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have hstep (v : C(I, ℝ)) : toLpComplexCLM ((t • W) v) = (t • T) (toLpComplexCLM v) := by
        change toLpComplexCLM (t • W v) = t • T (toLpComplexCLM v)
        rw [map_smul, toLpComplexCLM_kernelOpCLM hwm hwb hw_cont v]
      rw [ih ((t • W) u), hstep u]
  have hsW := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • W)).map
    (toLpComplexCLM.comp (ContinuousLinearMap.apply ℝ C(I, ℝ) u₀))
    (toLpComplexCLM.comp (ContinuousLinearMap.apply ℝ C(I, ℝ) u₀)).continuous
  have hsT := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • T)).map
    (ContinuousLinearMap.apply ℂ Linf (toLpComplexCLM u₀))
    (ContinuousLinearMap.apply ℂ Linf (toLpComplexCLM u₀)).continuous
  have hsW' : HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • (t • T) ^ k) (toLpComplexCLM u₀))
      (toLpComplexCLM (NormedSpace.exp (t • W) u₀)) :=
    hsW.congr_fun fun k ↦ by
      symm
      change toLpComplexCLM ((((k.factorial : ℝ)⁻¹) • (t • W) ^ k) u₀) = _
      rw [smul_apply, map_smul, hpow, smul_apply, ← algebraMap_smul ℂ ((k.factorial : ℝ)⁻¹)]
      congr 1
      simp only [map_inv₀, map_natCast]
  rw [fellerOpSemigroup_def]
  exact hsW'.unique hsT

/-- **Theorem 3.3 (`teo:6.1`, connected Cauchy problem form)**: For any sequence of partition
sizes `m k > 0` with `m k → ∞` (such as `m k = p ^ k` or `m n = n + 1`), if `w_{m_k}^a → w` in
`L^∞`, then for any Feller-continuous `w` and `u₀ ∈ C([0, 1], ℝ)`, the embedded solution of `eqn:5`
(`exp(t • stepKernelOp w (m k)) (avgProj (m k) u₀)`) converges uniformly on `[0, T]` in
`L^∞([0, 1])` to the Feller solution `fellerOpSemigroup w ... t u₀` of `(CauchyProblem)`. -/
theorem tendsto_sup_norm_approx_cauchy_feller {w : I × I → ℝ} {M : ℝ}
    (hwm : Measurable w) (hwb : ∀ x y, |w (x, y)| ≤ M)
    (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
    {m : ℕ → ℕ} (hm_pos : ∀ k, 0 < m k) (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hw_essSup : ∀ ε > 0, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ᵐ p : I × I ∂volume, |avgStepKernel w (m k) p - w p| ≤ ε)
    (u₀ : C(I, ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    Filter.Tendsto (fun k : ℕ ↦ ⨆ t ∈ Set.Icc (0 : ℝ) T,
      ‖(stepEmbed (m k) (NormedSpace.exp (t • stepKernelOp w (m k))
          (avgProj (m k) ⟨toLpComplexCLM u₀, mem_regulatedSubspace_toLpComplexCLM u₀⟩)) :
          Linf) -
        toLpComplexCLM (fellerOpSemigroup w hwb (row_integrable_of_bdd hwm hwb) hw_cont t u₀)‖)
      Filter.atTop (𝓝 0) := by
  refine (tendsto_sup_norm_approx_cauchy hwm ⟨M, fun p ↦ hwb p.1 p.2⟩ hm_pos hm_top hw_essSup
    (complexifyC u₀) hT).congr fun k ↦ ?_
  refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
  rw [stepEmbed_exp_stepKernelOp_eq w (m k) _ t,
    toLpComplexCLM_fellerOpSemigroup hwm hwb hw_cont t u₀]
  rfl

/-- **Theorem 3.3 (`teo:6.1`, general Cauchy solutions)**: along any sequence `m k > 0` with
`m k → ∞`, any family `u_k` solving `eqn:5` with `u_k 0 = avgProj (m k) u₀` and any
pointwise-in-`x` differentiable solution `u` of `(CauchyProblem)` with `u 0 = u₀` converge
uniformly on `[0, T]` in `L^∞([0, 1])`. -/
theorem tendsto_sup_norm_approx_of_cauchy_solutions {w : I × I → ℝ} {M : ℝ}
    (hwm : Measurable w) (hwb : ∀ x y, |w (x, y)| ≤ M)
    (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
    {m : ℕ → ℕ} (hm_pos : ∀ k, 0 < m k) (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hw_essSup : ∀ ε > 0, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ᵐ p : I × I ∂volume, |avgStepKernel w (m k) p - w p| ≤ ε)
    {u₀ : C(I, ℝ)} {u : ℝ → C(I, ℝ)} (hu0 : u 0 = u₀)
    (hudiff : ∀ t ≥ 0, ∀ x : I,
      HasDerivWithinAt (fun s ↦ u s x) (kernelOp w (u t) x) (Set.Ici 0) t)
    {u_n : (k : ℕ) → ℝ → stepSubspace (m k)}
    (hun0 : ∀ k, u_n k 0 = avgProj (m k)
      ⟨toLpComplexCLM u₀, mem_regulatedSubspace_toLpComplexCLM u₀⟩)
    (hundiff : ∀ k, ∀ t ≥ 0, HasDerivAt (u_n k) (stepKernelOp w (m k) (u_n k t)) t)
    {T : ℝ} (hT : 0 ≤ T) :
    Filter.Tendsto (fun k : ℕ ↦ ⨆ t ∈ Set.Icc (0 : ℝ) T,
      ‖(stepEmbed (m k) (u_n k t) : Linf) - toLpComplexCLM (u t)‖)
      Filter.atTop (𝓝 0) := by
  refine (tendsto_sup_norm_approx_cauchy_feller hwm hwb hw_cont hm_pos hm_top hw_essSup
    u₀ hT).congr fun k ↦ ?_
  refine iSup_congr fun t ↦ iSup_congr fun ht ↦ ?_
  rw [stepKernelOp_cauchy_unique w (m k) (hun0 k) (hundiff k) ht.1,
    cauchyProblem_unique w hwb (row_integrable_of_bdd hwm hwb) hw_cont hu0 hudiff ht.1]

/-- Corollary of Theorem 3.3 (`teo:6.1`) specialized to the refining prime-power partitions
`m k = p ^ k` (where `p > 1` and `m k ∣ m (k + 1)`). -/
theorem tendsto_sup_norm_approx_cauchy_feller_primePow {p : ℕ} (hp : 1 < p)
    {w : I × I → ℝ} {M : ℝ} (hwm : Measurable w) (hwb : ∀ x y, |w (x, y)| ≤ M)
    (hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y)
    (hw_essSup : ∀ ε > 0, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ᵐ q : I × I ∂volume, |avgStepKernel w (p ^ k) q - w q| ≤ ε)
    (u₀ : C(I, ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    Filter.Tendsto (fun k : ℕ ↦ ⨆ t ∈ Set.Icc (0 : ℝ) T,
      ‖(stepEmbed (p ^ k) (NormedSpace.exp (t • stepKernelOp w (p ^ k))
          (avgProj (p ^ k) ⟨toLpComplexCLM u₀, mem_regulatedSubspace_toLpComplexCLM u₀⟩)) :
          Linf) -
        toLpComplexCLM (fellerOpSemigroup w hwb (row_integrable_of_bdd hwm hwb) hw_cont t u₀)‖)
      Filter.atTop (𝓝 0) :=
  tendsto_sup_norm_approx_cauchy_feller hwm hwb hw_cont
    (fun k ↦ pow_pos (zero_lt_one.trans hp) k)
    (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hk ↦ hk.trans (Nat.lt_pow_self hp).le⟩)
    hw_essSup u₀ hT

/-- Corollary of Theorem 3.3 (`teo:6.1`) connecting `stepKernelOp` (`eqn:5`) to
`NormedSpace.exp (t • kernelOpCLMOfContinuous hw)` (`CauchyProblem`) for continuous `w`. -/
theorem tendsto_sup_norm_approx_cauchy_feller_of_continuous {w : I × I → ℝ} (hw : Continuous w)
    (u₀ : C(I, ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    Filter.Tendsto (fun n : ℕ ↦ ⨆ t ∈ Set.Icc (0 : ℝ) T,
      ‖(stepEmbed (n + 1) (NormedSpace.exp (t • stepKernelOp w (n + 1))
          (avgProj (n + 1) ⟨toLpComplexCLM u₀, mem_regulatedSubspace_toLpComplexCLM u₀⟩)) :
          Linf) -
        toLpComplexCLM (NormedSpace.exp (t • kernelOpCLMOfContinuous hw) u₀)‖)
      Filter.atTop (𝓝 0) := by
  let wf : C(I × I, ℝ) := ⟨w, hw⟩
  have hw_cont : ∀ φ : C(I, ℝ), Continuous fun x ↦ ∫ y : I, w (x, y) * φ y := fun φ ↦
    continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_of_dominated
      (bound := fun _ ↦ ‖wf‖ * ‖φ‖)
      (.of_forall fun _ ↦
        ((hw.comp (continuous_const.prodMk continuous_id)).mul φ.continuous).aestronglyMeasurable)
      (.of_forall fun x ↦ .of_forall fun y ↦ (Real.norm_eq_abs _).trans_le <| (abs_mul _ _).trans_le
        (mul_le_mul (wf.norm_coe_le_norm (x, y)) (φ.norm_coe_le_norm y) (abs_nonneg _)
          (norm_nonneg wf)))
      (integrable_const _) (.of_forall fun _ ↦
        ((hw.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt)
  have hwb : ∀ x y, |w (x, y)| ≤ ‖wf‖ := fun x y ↦ wf.norm_coe_le_norm (x, y)
  refine (tendsto_sup_norm_approx_cauchy_feller (m := fun n ↦ n + 1) hw.measurable hwb hw_cont
    (fun _ ↦ Nat.succ_pos _) (Filter.tendsto_add_atTop_nat 1)
    (fun ε hε ↦ (tendsto_avgStepKernel_uniform_of_continuous hw ε hε).mono fun _ h ↦
      Eventually.of_forall h) u₀ hT).congr fun _ ↦ ?_
  refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
  have hclm : kernelOpCLM w hwb (row_integrable_of_bdd hw.measurable hwb) hw_cont =
      kernelOpCLMOfContinuous hw := by
    ext u x; simp [kernelOpCLM_apply, kernelOpCLMOfContinuous_apply]
  rw [fellerOpSemigroup_def, hclm]
end
end Papers.arxiv_2608_02103
