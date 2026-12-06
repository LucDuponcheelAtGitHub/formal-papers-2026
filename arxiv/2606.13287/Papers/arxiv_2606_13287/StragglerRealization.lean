module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Erickson, Mikael Johansson,
   "Clipping Makes Distributed and Federated Asynchronous SGD Robust to Stragglers",
   arXiv:2606.13287 (v1), https://arxiv.org/abs/2606.13287. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_13287.ClippedASGDModel

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Straggler Realizations, Per-Worker Oracle Bridges, and Sub-Weibull MGF Domain

This module completes the asynchronous execution foundations, per-worker stochastic gradient
oracle bridges, infinite-horizon heavy-tailed straggler realizations, and stretched-exponential
MGF domain analysis for Samuel Erickson and Mikael Johansson, *Clipping Makes Distributed and
Federated Asynchronous SGD Robust to Stragglers* (`arXiv:2606.13287v1`).

## Main declarations

* `Papers.arxiv_2606_13287.not_literal_thm_a1_iii_Ioo_weibullMeasure` and
  `Papers.arxiv_2606_13287.not_literal_thm_a1_iii_weibullMeasure`: counterexample on
  `TauCeti.Probability.weibullMeasure 1 1` showing omitting $\lambda \le (\log 2)^\theta / K_3$
  in the sub-Weibull MGF characterization fails even on $\lambda \in (0, 1)$ where every integrand
  is integrable with expectation $(1 - \lambda)^{-1}$.
* `Papers.arxiv_2606_13287.InitialPoolSchedule`,
  `Papers.arxiv_2606_13287.HomogeneousWorkerSchedule`, and
  `Papers.arxiv_2606_13287.stragglerAsyncSchedule`: initial-pool asynchronous task/worker models
  with `#(inFlight t) = τ_C`, perturbation bound `‖virtualSeqEq557 ... t - x t‖ ≤ η * c * τ_C`,
  warm-up embedding `InitialPoolSchedule.toAsyncSchedule`, and arbitrary-delay `D : ℕ` schedules.
* `Papers.arxiv_2606_13287.condExp_rawGrad_of_adapted_homogeneous`,
  `Papers.arxiv_2606_13287.isCondSubWeibull_of_adapted_worker`,
  `Papers.arxiv_2606_13287.condExp_rawGrad_of_indep_uniform_worker`, and
  `Papers.arxiv_2606_13287.isCondSubWeibull_of_indep_uniform_worker`: per-worker oracle bridges
  for adapted homogeneous selection and independent uniform worker sampling.
* `Papers.arxiv_2606_13287.stragglerClippedASGDRun`: non-degenerate infinite-horizon realization
  of `ClippedASGDRun` on `StragglerSampleSpace = ℕ → Bool × Bool × Bool` (`stragglerMeasure`) in
  `EuclideanVec 2` with $x_0 = (1, 0) \ne 0$, sharp Orlicz expectation $2$, arbitrary delay
  $D \in \mathbb{N}$, and both homogeneous ($\zeta = 0$) and heterogeneous ($\zeta > 0$) regimes.

## Source correspondence

* Assumption 3.2 (`main.tex:448-455`), Algorithm 1 (`main.tex:496-519`), Lemma 4.1
  (`main.tex:563-570`), and Lemma B.1 (`main.tex:1040-1068`):
  `InitialPoolSchedule`, `HomogeneousWorkerSchedule`, `stragglerAsyncSchedule`,
  `condExp_rawGrad_of_adapted_homogeneous`, `isCondSubWeibull_of_adapted_worker`.
* Algorithm 2 (`main.tex:668-684`) and Assumption 5.1 (`main.tex:697-700`):
  `condExp_rawGrad_of_indep_uniform_worker`,
  `isCondSubWeibull_of_indep_uniform_worker`, `stragglerClippedASGDRun`.
* Theorem A.1(iii) (`main.tex:978-980`):
  `not_literal_thm_a1_iii_Ioo_weibullMeasure`, `not_literal_thm_a1_iii_weibullMeasure`.

## Formalization Notes

* In Theorem A.1(iii) (`main.tex:978-980`, `arXiv:2606.13287v1`), the
  sub-Weibull MGF characterization omits the bounded-$\lambda$ condition
  $0 < \lambda \le (\log 2)^\theta / K_3$ (cf. Vladimirova et al., 2020, Theorem 1). On
  `μ = TauCeti.Probability.weibullMeasure 1 1` with $\theta = 1$ and $X = \mathrm{id}$, all four
  repaired characterizations hold, yet on $\lambda \in (0, 1)$ the integrable expectation equals
  $(1 - \lambda)^{-1} \to \infty$ as $\lambda \uparrow 1$ (`not_literal_thm_a1_iii_weibullMeasure`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Real
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Topology

namespace Papers.arxiv_2606_13287

/-! ### Section 1: Counterexample to Unrestricted $\lambda > 0$ in Sub-Weibull MGF Bounds -/

private lemma integrable_and_integral_exp_weibullMeasure_one_one {l : ℝ}
    (hl : l ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun y : ℝ ↦ Real.exp ((l * |y|) ^ (1 / (1 : ℝ))))
        (TauCeti.Probability.weibullMeasure 1 1) ∧
      (∫ y : ℝ, Real.exp ((l * |y|) ^ (1 / (1 : ℝ)))
          ∂TauCeti.Probability.weibullMeasure 1 1) = 1 / (1 - l) := by
  have h1ml : 0 < 1 - l := sub_pos.mpr hl.2
  let g : ℝ → ℝ := fun y ↦ y ^ (0 : ℝ) * Real.exp (-(1 - l) * y ^ (1 : ℝ))
  have hg_on : IntegrableOn g (Set.Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow neg_one_lt_zero zero_lt_one h1ml
  have hg_int_val : ∫ y in Set.Ioi (0 : ℝ), g y = 1 / (1 - l) := by
    have hval := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one neg_one_lt_zero h1ml
    simp only [div_one, zero_add, Real.Gamma_one, Real.rpow_neg_one, mul_one] at hval
    simpa only [g, one_div] using hval
  let h : ℝ → ℝ := fun y ↦
    TauCeti.Probability.weibullPDFReal 1 1 y • Real.exp ((l * |y|) ^ (1 / (1 : ℝ)))
  have hh_eq : h = (Set.Ioi (0 : ℝ)).indicator g := funext fun y ↦ by
    by_cases hy : 0 < y
    · simp only [h, g, smul_eq_mul, indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy),
        TauCeti.Probability.weibullPDFReal_of_pos zero_lt_one zero_lt_one hy,
        div_one, sub_self, Real.rpow_zero, Real.rpow_one, one_mul, abs_of_pos hy]
      rw [← Real.exp_add]; congr 1; ring
    · simp [h, indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy),
        TauCeti.Probability.weibullPDFReal_of_nonpos (not_lt.mp hy)]
  have hh_int : Integrable h := by
    rw [hh_eq, integrable_indicator_iff measurableSet_Ioi]; exact hg_on
  refine ⟨(TauCeti.Probability.integrable_weibullMeasure_iff 1 1).mpr hh_int, ?_⟩
  rw [TauCeti.Probability.integral_weibullMeasure_eq 1 1]
  change ∫ y : ℝ, h y = 1 / (1 - l)
  rw [hh_eq, integral_indicator measurableSet_Ioi, hg_int_val]

/-- On the unit exponential measure `μ = TauCeti.Probability.weibullMeasure 1 1`, for every
`l ∈ (0, 1)` the stretched-exponential integrand `y ↦ exp ((l * |y|) ^ (1 / 1))` is genuinely
`μ`-integrable with exact expectation `1 / (1 - l)`, and consequently no constant `K₃ > 0` can
satisfy `∫ exp ((l * |y|) ^ (1 / 1)) ∂μ ≤ exp ((l * K₃) ^ (1 / 1))` across `l ∈ (0, 1)`. -/
theorem not_literal_thm_a1_iii_Ioo_weibullMeasure :
    let μ : Measure ℝ := TauCeti.Probability.weibullMeasure 1 1
    (∀ l ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun y : ℝ ↦ Real.exp ((l * |y|) ^ (1 / (1 : ℝ)))) μ) ∧
      (∀ l ∈ Set.Ioo (0 : ℝ) 1,
        (∫ y : ℝ, Real.exp ((l * |y|) ^ (1 / (1 : ℝ))) ∂μ) = 1 / (1 - l)) ∧
      ¬ ∃ K₃ > 0, ∀ l ∈ Set.Ioo (0 : ℝ) 1,
        (∫ y : ℝ, Real.exp ((l * |y|) ^ (1 / (1 : ℝ))) ∂μ) ≤
          Real.exp ((l * K₃) ^ (1 / (1 : ℝ))) := by
  intro μ
  refine ⟨fun l hl ↦ (integrable_and_integral_exp_weibullMeasure_one_one hl).1,
    fun l hl ↦ (integrable_and_integral_exp_weibullMeasure_one_one hl).2, ?_⟩
  rintro ⟨K₃, hK₃_pos, hbound⟩
  have hexp_gt_one : 1 < Real.exp K₃ := Real.one_lt_exp_iff.mpr hK₃_pos
  have htwo_exp_pos : 0 < 2 * Real.exp K₃ := by positivity
  let l : ℝ := 1 - 1 / (2 * Real.exp K₃)
  have hl_mem : l ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by have := (div_lt_one htwo_exp_pos).mpr (show (1 : ℝ) < 2 * Real.exp K₃ by linarith)
        dsimp [l]; linarith,
     by have := one_div_pos.mpr htwo_exp_pos; dsimp [l]; linarith⟩
  have hle := hbound l hl_mem
  rw [(integrable_and_integral_exp_weibullMeasure_one_one hl_mem).2] at hle
  have hlhs : 1 / (1 - l) = 2 * Real.exp K₃ := by
    dsimp [l]; have : 2 * Real.exp K₃ ≠ 0 := htwo_exp_pos.ne'; field_simp; ring
  have hrhs : Real.exp ((l * K₃) ^ (1 / (1 : ℝ))) ≤ Real.exp K₃ := by
    rw [div_one, Real.rpow_one]; exact Real.exp_le_exp.mpr (by nlinarith [hl_mem.2])
  rw [hlhs] at hle; linarith [Real.exp_pos K₃, hle.trans hrhs]

/-- **Counterexample to unrestricted $\lambda > 0$ in the sub-Weibull MGF characterization**:
on `μ = TauCeti.Probability.weibullMeasure 1 1` with `θ = 1` and `X = id`, `μ` is a probability
measure and `X` satisfies all four sub-Weibull characterizations (`HasSubWeibullTailChar`,
`HasSubWeibullMomentChar`, `HasSubWeibullMGFChar`, `HasSubWeibullOrliczChar`), yet there is no
`K₃ > 0` satisfying the unrestricted bound for all `l > 0`. -/
theorem not_literal_thm_a1_iii_weibullMeasure :
    let μ : Measure ℝ := TauCeti.Probability.weibullMeasure 1 1
    IsProbabilityMeasure μ ∧
      HasSubWeibullTailChar id μ 1 ∧ HasSubWeibullMomentChar id μ 1 ∧
      HasSubWeibullMGFChar id μ 1 ∧ HasSubWeibullOrliczChar id μ 1 ∧
      ¬ ∃ K₃ > 0, ∀ l : ℝ, 0 < l →
        Integrable (fun y : ℝ ↦ Real.exp ((l * |y|) ^ (1 / (1 : ℝ)))) μ ∧
          (∫ y : ℝ, Real.exp ((l * |y|) ^ (1 / (1 : ℝ))) ∂μ) ≤
            Real.exp ((l * K₃) ^ (1 / (1 : ℝ))) := by
  intro μ
  have hprob := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_one zero_lt_one
  have hweib := hasSubWeibullTail_id_weibullMeasure zero_lt_one zero_lt_one
  have htail2 : HasSubWeibullTail id μ 2 1 (1 / 1) := by
    simpa only [div_one] using hweib.1.mono one_le_two le_rfl
  have hchar1 : HasSubWeibullTailChar id μ 1 := by
    rw [hasSubWeibullTailChar_iff]; exact ⟨1, zero_lt_one, fun _ hx ↦ htail2.measureReal_ge_le hx⟩
  have htfae := subWeibull_characterizations_tfae (X := id) (μ := μ) zero_lt_one
    measurable_id.aemeasurable
  refine ⟨hprob, hchar1, htfae.1.mp hchar1, htfae.2.1.mp (htfae.1.mp hchar1),
    htfae.2.2.mp (htfae.2.1.mp (htfae.1.mp hchar1)), fun ⟨K₃, hK₃, hall⟩ ↦ ?_⟩
  exact not_literal_thm_a1_iii_Ioo_weibullMeasure.2.2 ⟨K₃, hK₃, fun l hl ↦ (hall l hl.1).2⟩

/-! ### Section 2: Initial-Pool Asynchronous Execution and Arbitrary Straggler Delay -/

/-- Asynchronous execution model with an initial active worker pool `C₀` of cardinality `τ_C`:
initially every worker `i ∈ C₀` starts computing a clipped gradient `g₀ i` at `x₀`; at each
iteration `t`, one in-flight task `done t ∈ inFlight t` finishes and updates
`x (t + 1) = x t - η • taskGrad (done t)`, and a fresh task `Sum.inr t` is launched at `x (t + 1)`
computing clipped gradient `g (t + 1)`. -/
structure InitialPoolSchedule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n τ_C : ℕ) where
  /-- Initial parameter iterate $x_0 \in E$. -/
  x₀ : E
  /-- Step size $\eta \ge 0$. -/
  η : ℝ
  /-- Clipping radius $c \ge 0$. -/
  c : ℝ
  /-- Nonnegativity of $\eta$. -/
  η_nonneg : 0 ≤ η
  /-- Nonnegativity of $c$. -/
  c_nonneg : 0 ≤ c
  /-- Initial active worker subset $\mathcal{C}_0 \subseteq \mathrm{Fin}\,n$. -/
  C₀ : Finset (Fin n)
  /-- Initial concurrency invariant $|\mathcal{C}_0| = \tau_C$. -/
  card_C₀ : #C₀ = τ_C
  /-- Initial clipped gradients $g_0^i(x_0)$ launched by workers $i \in \mathcal{C}_0$. -/
  g₀ : Fin n → E
  /-- Step-launched clipped gradients $g_t$ ($t \ge 1$), with $g_{t+1}$ launched at $x_{t+1}$. -/
  g : ℕ → E
  /-- Server iterate trajectory $\{x_t\}_{t \in \mathbb{N}}$. -/
  x : ℕ → E
  /-- Active in-flight task pool (`Sum.inl i` for initial tasks, `Sum.inr s` for step-$s$ tasks). -/
  inFlight : ℕ → Finset (Fin n ⊕ ℕ)
  /-- Task identifier completing at iteration $t$. -/
  done : ℕ → Fin n ⊕ ℕ
  /-- Clipping norm bound on initial gradients for $i \in \mathcal{C}_0$. -/
  norm_g₀_le : ∀ i ∈ C₀, ‖g₀ i‖ ≤ c
  /-- Clipping norm bound on step-launched gradients $g_t$ for $t \ge 1$. -/
  norm_g_le : ∀ t, 1 ≤ t → ‖g t‖ ≤ c
  /-- Server initialization $x_0$. -/
  x_zero : x 0 = x₀
  /-- Initial in-flight pool consists of `Sum.inl i` for $i \in \mathcal{C}_0$. -/
  inFlight_zero : inFlight 0 = C₀.map ⟨Sum.inl, Sum.inl_injective⟩
  /-- The task completing at step $t$ belongs to the current in-flight pool. -/
  done_mem : ∀ t, done t ∈ inFlight t
  /-- Active pool update removing `done t` and inserting fresh task `Sum.inr t`. -/
  inFlight_succ : ∀ t, inFlight (t + 1) = insert (Sum.inr t) ((inFlight t).erase (done t))
  /-- Server iterate update applying the completed task's clipped gradient. -/
  x_succ : ∀ t, x (t + 1) = x t - η • Sum.elim g₀ (fun s ↦ g (s + 1)) (done t)

namespace InitialPoolSchedule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n τ_C : ℕ} (sched : InitialPoolSchedule E n τ_C)

/-- Clipped gradient associated with task identifier `k : Fin n ⊕ ℕ`. -/
def taskGrad (k : Fin n ⊕ ℕ) : E := Sum.elim sched.g₀ (fun s ↦ sched.g (s + 1)) k

theorem taskGrad_def (k : Fin n ⊕ ℕ) :
    sched.taskGrad k = Sum.elim sched.g₀ (fun s ↦ sched.g (s + 1)) k := by rfl
@[simp, grind =] theorem taskGrad_inl (i : Fin n) :
    sched.taskGrad (Sum.inl i) = sched.g₀ i := by rfl
@[simp, grind =] theorem taskGrad_inr (s : ℕ) :
    sched.taskGrad (Sum.inr s) = sched.g (s + 1) := by rfl
theorem x_succ_taskGrad (t : ℕ) :
    sched.x (t + 1) = sched.x t - sched.η • sched.taskGrad (sched.done t) := by
  rw [taskGrad_def]; exact sched.x_succ t

/-- Pending task pool separating `sched.x t` from `virtualSeqEq557`: empty at `t = 0` and equal to
`(sched.inFlight s).erase (sched.done s)` at `t = s + 1`. -/
def pendingPool : ℕ → Finset (Fin n ⊕ ℕ)
  | 0 => ∅
  | s + 1 => (sched.inFlight s).erase (sched.done s)

@[simp, grind =] theorem pendingPool_zero : sched.pendingPool 0 = ∅ := by rfl
@[simp, grind =] theorem pendingPool_succ (s : ℕ) :
    sched.pendingPool (s + 1) = (sched.inFlight s).erase (sched.done s) := by rfl

/-- Every step-launched task `Sum.inr s` in `sched.inFlight t` satisfies `s < t`. -/
theorem lt_of_inr_mem_inFlight : ∀ (t s : ℕ), Sum.inr s ∈ sched.inFlight t → s < t
  | 0, _, hs => by simp [sched.inFlight_zero] at hs
  | t + 1, s, hs => by
    rw [sched.inFlight_succ t] at hs
    rcases Finset.mem_insert.mp hs with heq | hmem
    · cases heq; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (lt_of_inr_mem_inFlight t s (Finset.mem_of_mem_erase hmem))

/-- Every initial task `Sum.inl i` in `sched.inFlight t` came from `sched.C₀`. -/
theorem mem_C₀_of_inl_mem_inFlight : ∀ (t : ℕ) (i : Fin n),
    Sum.inl i ∈ sched.inFlight t → i ∈ sched.C₀
  | 0, i, hi => by simpa [sched.inFlight_zero] using hi
  | t + 1, i, hi => by
    rw [sched.inFlight_succ t] at hi
    rcases Finset.mem_insert.mp hi with heq | hmem
    · cases heq
    · exact mem_C₀_of_inl_mem_inFlight t i (Finset.mem_of_mem_erase hmem)

theorem inr_notMem_inFlight_self (t : ℕ) : Sum.inr t ∉ sched.inFlight t :=
  fun h ↦ (sched.lt_of_inr_mem_inFlight t t h).false
theorem inr_notMem_erase_done (t : ℕ) : Sum.inr t ∉ (sched.inFlight t).erase (sched.done t) :=
  fun h ↦ sched.inr_notMem_inFlight_self t (Finset.mem_of_mem_erase h)

/-- **Exact concurrency conservation**: at every step `t`, `#(sched.inFlight t) = τ_C`. -/
@[simp, grind =] theorem card_inFlight (t : ℕ) : #(sched.inFlight t) = τ_C := by
  induction t with
  | zero => simp [sched.inFlight_zero, sched.card_C₀]
  | succ t ih =>
    rw [sched.inFlight_succ t, Finset.card_insert_of_notMem (sched.inr_notMem_erase_done t),
      Finset.card_erase_add_one (sched.done_mem t), ih]

/-- Every active task in `sched.inFlight t` has clipped gradient norm at most `c`. -/
theorem norm_taskGrad_le_of_mem_inFlight {t : ℕ} {k : Fin n ⊕ ℕ} (hk : k ∈ sched.inFlight t) :
    ‖sched.taskGrad k‖ ≤ sched.c := by
  rcases k with i | s
  · rw [taskGrad_inl]; exact sched.norm_g₀_le i (sched.mem_C₀_of_inl_mem_inFlight t i hk)
  · rw [taskGrad_inr]; exact sched.norm_g_le (s + 1) (Nat.succ_pos s)

theorem card_pendingPool_succ (t : ℕ) : #(sched.pendingPool (t + 1)) = τ_C - 1 := by
  rw [pendingPool_succ, Finset.card_erase_of_mem (sched.done_mem t), sched.card_inFlight t]
theorem card_pendingPool_le (t : ℕ) : #(sched.pendingPool t) ≤ τ_C := by
  cases t with | zero => simp | succ s => rw [sched.card_pendingPool_succ s]; omega
theorem norm_taskGrad_le_of_mem_pendingPool {t : ℕ} {k : Fin n ⊕ ℕ}
    (hk : k ∈ sched.pendingPool t) : ‖sched.taskGrad k‖ ≤ sched.c := by
  cases t with
  | zero => simp at hk
  | succ s =>
    rw [pendingPool_succ] at hk
    exact sched.norm_taskGrad_le_of_mem_inFlight (Finset.mem_of_mem_erase hk)

/-- Exact conservation identity between the actual iterate `sched.x t`, the initial-pool virtual
iterate `virtualSeqEq557`, and the sum of pending in-flight clipped gradients. -/
theorem sub_virtualSeqEq557_eq_smul_sum_pendingPool (t : ℕ) :
    sched.x t - virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g t =
      sched.η • ∑ k ∈ sched.pendingPool t, sched.taskGrad k := by
  cases t with
  | zero => simp [sched.x_zero]
  | succ m =>
    induction m with
    | zero =>
      have hmap : ∑ k ∈ sched.inFlight 0, sched.taskGrad k = ∑ i ∈ sched.C₀, sched.g₀ i := by
        rw [sched.inFlight_zero, Finset.sum_map]; simp
      have herase := Finset.add_sum_erase (sched.inFlight 0) sched.taskGrad (sched.done_mem 0)
      rw [hmap] at herase
      rw [sched.x_succ_taskGrad 0, sched.x_zero, virtualSeqEq557_one, pendingPool_succ, ← herase,
        smul_add]; abel
    | succ s ih =>
      have hins : ∑ k ∈ sched.inFlight (s + 1), sched.taskGrad k =
          sched.taskGrad (Sum.inr s) +
            ∑ k ∈ (sched.inFlight s).erase (sched.done s), sched.taskGrad k := by
        rw [sched.inFlight_succ s, Finset.sum_insert (sched.inr_notMem_erase_done s)]
      have herase := Finset.add_sum_erase (sched.inFlight (s + 1)) sched.taskGrad
        (sched.done_mem (s + 1))
      have hstep :
          (∑ k ∈ (sched.inFlight s).erase (sched.done s), sched.taskGrad k) +
              sched.taskGrad (Sum.inr s) - sched.taskGrad (sched.done (s + 1)) =
            ∑ k ∈ (sched.inFlight (s + 1)).erase (sched.done (s + 1)), sched.taskGrad k := by
        rw [add_comm _ (sched.taskGrad (Sum.inr s)), ← hins, ← herase, add_sub_cancel_left]
      calc sched.x (s + 2) -
            virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g (s + 2)
          = (sched.x (s + 1) -
              virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g (s + 1)) +
              sched.η • sched.taskGrad (Sum.inr s) -
              sched.η • sched.taskGrad (sched.done (s + 1)) := by
            rw [sched.x_succ_taskGrad (s + 1),
              virtualSeqEq557_add_one sched.x₀ sched.η sched.C₀ sched.g₀ sched.g (Nat.succ_pos s),
              taskGrad_inr]; abel
        _ = sched.η • ∑ k ∈ sched.pendingPool (s + 2), sched.taskGrad k := by
            rw [ih, pendingPool_succ, pendingPool_succ, ← hstep, smul_sub, smul_add]

/-- **Delay-independent virtual-iterate bound for initial-pool asynchronous schedules**:
for all `t : ℕ`, `‖virtualSeqEq557 ... t - sched.x t‖ ≤ η * c * τ_C`. -/
theorem norm_virtualSeqEq557_sub_le (t : ℕ) :
    ‖virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g t - sched.x t‖ ≤
      sched.η * sched.c * (τ_C : ℝ) :=
  Papers.arxiv_2606_13287.norm_virtualSeqEq557_sub_le sched.η_nonneg sched.c_nonneg
    (sched.sub_virtualSeqEq557_eq_smul_sum_pendingPool t) (sched.card_pendingPool_le t)
    (fun _ hk ↦ sched.norm_taskGrad_le_of_mem_pendingPool hk)

/-- Sharpened perturbation bound at `t + 1`: at most `τ_C - 1` clipped gradients separate
`x (t + 1)` and `virtualSeqEq557 ... (t + 1)`. -/
theorem norm_virtualSeqEq557_sub_succ_le (t : ℕ) :
    ‖virtualSeqEq557 sched.x₀ sched.η sched.C₀ sched.g₀ sched.g (t + 1) - sched.x (t + 1)‖ ≤
      sched.η * sched.c * ((τ_C - 1 : ℕ) : ℝ) :=
  Papers.arxiv_2606_13287.norm_virtualSeqEq557_sub_le sched.η_nonneg sched.c_nonneg
    (sched.sub_virtualSeqEq557_eq_smul_sum_pendingPool (t + 1))
    (sched.card_pendingPool_succ t).le
    (fun _ hk ↦ sched.norm_taskGrad_le_of_mem_pendingPool hk)

private def encodeTask : (Fin n ⊕ ℕ) → ℕ
  | Sum.inl i => #(sched.C₀.filter (· < i))
  | Sum.inr s => τ_C + s

private lemma encodeTask_inl_lt {i : Fin n} (hi : i ∈ sched.C₀) :
    sched.encodeTask (Sum.inl i) < τ_C :=
  calc #(sched.C₀.filter (· < i))
      < #sched.C₀ := Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, hi, lt_irrefl i⟩)
    _ = τ_C := sched.card_C₀

private lemma filter_lt_card_lt {i₁ i₂ : Fin n} (h₁ : i₁ ∈ sched.C₀) (hlt : i₁ < i₂) :
    #(sched.C₀.filter (· < i₁)) < #(sched.C₀.filter (· < i₂)) := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun hset ↦ ?_⟩)
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt⟩
  · have hmem : i₁ ∈ sched.C₀.filter (· < i₂) := Finset.mem_filter.mpr ⟨h₁, hlt⟩
    rw [← hset] at hmem; exact (lt_irrefl i₁) (Finset.mem_filter.mp hmem).2

private lemma encodeTask_injOn_C₀ {i₁ i₂ : Fin n} (h₁ : i₁ ∈ sched.C₀) (h₂ : i₂ ∈ sched.C₀)
    (heq : sched.encodeTask (Sum.inl i₁) = sched.encodeTask (Sum.inl i₂)) : i₁ = i₂ := by
  dsimp [encodeTask] at heq
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq (sched.filter_lt_card_lt h₁ hlt).ne
  · rfl
  · exact absurd heq.symm (sched.filter_lt_card_lt h₂ hgt).ne

private lemma image_encodeTask_inFlight_zero :
    (sched.inFlight 0).image sched.encodeTask = Finset.range τ_C := by
  apply Finset.eq_of_subset_of_card_le
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rw [sched.inFlight_zero] at hk
    rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (sched.encodeTask_inl_lt hi)
  · rw [Finset.card_range, Finset.card_image_of_injOn, sched.card_inFlight 0]
    intro k₁ hk₁ k₂ hk₂ heq
    rw [sched.inFlight_zero] at hk₁ hk₂
    rcases Finset.mem_map.mp hk₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_map.mp hk₂ with ⟨i₂, hi₂, rfl⟩
    exact congrArg Sum.inl (sched.encodeTask_injOn_C₀ hi₁ hi₂ heq)

private lemma encodeTask_injOn_inFlight (t : ℕ) :
    Set.InjOn sched.encodeTask (sched.inFlight t : Set (Fin n ⊕ ℕ)) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rcases k₁ with i₁ | s₁ <;> rcases k₂ with i₂ | s₂
  · exact congrArg Sum.inl (sched.encodeTask_injOn_C₀
      (sched.mem_C₀_of_inl_mem_inFlight t i₁ hk₁)
      (sched.mem_C₀_of_inl_mem_inFlight t i₂ hk₂) heq)
  · exfalso; have hlt := sched.encodeTask_inl_lt (sched.mem_C₀_of_inl_mem_inFlight t i₁ hk₁)
    dsimp [encodeTask] at hlt heq; omega
  · exfalso; have hlt := sched.encodeTask_inl_lt (sched.mem_C₀_of_inl_mem_inFlight t i₂ hk₂)
    dsimp [encodeTask] at hlt heq; omega
  · dsimp [encodeTask] at heq; exact congrArg Sum.inr (Nat.add_left_cancel heq)

private lemma exists_mem_C₀_encodeTask_eq {r : ℕ} (hr : r < τ_C) :
    ∃ i ∈ sched.C₀, sched.encodeTask (Sum.inl i) = r := by
  have hr_mem : r ∈ (sched.inFlight 0).image sched.encodeTask := by
    rw [sched.image_encodeTask_inFlight_zero]; exact Finset.mem_range.mpr hr
  rcases Finset.mem_image.mp hr_mem with ⟨k, hk, hkr⟩
  rw [sched.inFlight_zero] at hk
  rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
  exact ⟨i, hi, hkr⟩

/-- Embed an `InitialPoolSchedule` with `1 ≤ τ_C` into `AsyncSchedule E n τ_C` by dispatching the
`τ_C` initial tasks in `C₀` over warm-up steps `0, ..., τ_C - 1` (with `completed s = ∅` for
`s < τ_C - 1`) followed by the step-launched tasks at steps `(τ_C - 1) + t`. -/
def toAsyncSchedule (hτ : 1 ≤ τ_C)
    (rawGrad₀ : Fin n → E) (hclip₀ : ∀ i ∈ sched.C₀, sched.g₀ i = clip sched.c (rawGrad₀ i))
    (worker : ℕ → Fin n) (rawGrad : ℕ → E)
    (hclip : ∀ t, sched.g (t + 1) = clip sched.c (rawGrad (t + 1))) :
    AsyncSchedule E n τ_C := by
  classical
  let initWorker : ∀ r < τ_C, Fin n := fun r hr ↦
    Classical.choose (sched.exists_mem_C₀_encodeTask_eq hr)
  have hinit_mem : ∀ r (hr : r < τ_C), initWorker r hr ∈ sched.C₀ := fun r hr ↦
    (Classical.choose_spec (sched.exists_mem_C₀_encodeTask_eq hr)).1
  have hinit_enc : ∀ r (hr : r < τ_C), sched.encodeTask (Sum.inl (initWorker r hr)) = r :=
    fun r hr ↦ (Classical.choose_spec (sched.exists_mem_C₀_encodeTask_eq hr)).2
  let wSeq : ℕ → Fin n := fun s ↦ if hs : s < τ_C then initWorker s hs else worker (s - τ_C + 1)
  let rawSeq : ℕ → E := fun s ↦
    if hs : s < τ_C then rawGrad₀ (initWorker s hs) else rawGrad (s - τ_C + 1)
  let gSeq : ℕ → E := fun s ↦ clip sched.c (rawSeq s)
  have hgSeq_enc : ∀ (t : ℕ) {k : Fin n ⊕ ℕ}, k ∈ sched.inFlight t →
      gSeq (sched.encodeTask k) = sched.taskGrad k := fun t {k} hk ↦ by
    rcases k with i | m
    · have hi : i ∈ sched.C₀ := sched.mem_C₀_of_inl_mem_inFlight t i hk
      have hlt : sched.encodeTask (Sum.inl i) < τ_C := sched.encodeTask_inl_lt hi
      have heq_i : initWorker (sched.encodeTask (Sum.inl i)) hlt = i :=
        sched.encodeTask_injOn_C₀ (hinit_mem _ hlt) hi (hinit_enc _ hlt)
      simp only [gSeq, rawSeq, hlt, ↓reduceDIte, heq_i, taskGrad_inl, hclip₀ i hi]
    · simp only [encodeTask, gSeq, rawSeq, show ¬ (τ_C + m < τ_C) by omega, ↓reduceDIte,
        show τ_C + m - τ_C + 1 = m + 1 by omega, taskGrad_inr, hclip m]
  let xSeq : ℕ → E := fun s ↦ if s < τ_C - 1 then sched.x₀ else sched.x (s - (τ_C - 1))
  let fltSeq : ℕ → Finset ℕ := fun s ↦
    if s ≤ τ_C - 1 then Finset.range s
    else (sched.pendingPool (s - (τ_C - 1))).image sched.encodeTask
  let compSeq : ℕ → Finset ℕ := fun s ↦
    if s < τ_C - 1 then ∅ else {sched.encodeTask (sched.done (s - (τ_C - 1)))}
  have hactive_eq : ∀ t : ℕ,
      insert (τ_C - 1 + t) (fltSeq (τ_C - 1 + t)) =
        (sched.inFlight t).image sched.encodeTask := by
    intro t
    cases t with
    | zero =>
      simp only [Nat.add_zero, fltSeq, le_rfl, ↓reduceIte, ← Finset.range_add_one,
        Nat.sub_add_cancel hτ, sched.image_encodeTask_inFlight_zero]
    | succ r =>
      have hnot : ¬ (τ_C - 1 + (r + 1) ≤ τ_C - 1) := by omega
      have hsub : τ_C - 1 + (r + 1) - (τ_C - 1) = r + 1 := by omega
      have hidx : τ_C - 1 + (r + 1) = sched.encodeTask (Sum.inr r) := by
        dsimp [encodeTask]; omega
      simp only [fltSeq, hnot, ↓reduceIte, hsub, pendingPool_succ]
      rw [hidx, ← Finset.image_insert, ← sched.inFlight_succ r]
  refine
    { x₀ := sched.x₀, η := sched.η, c := sched.c
      η_nonneg := sched.η_nonneg, c_nonneg := sched.c_nonneg
      x := xSeq, g := gSeq, inFlight := fltSeq, completed := compSeq
      worker := wSeq, rawGrad := rawSeq, g_eq_clip := fun _ ↦ rfl
      x_zero := by dsimp [xSeq]; split_ifs <;> simp [sched.x_zero]
      inFlight_zero := by simp [fltSeq]
      norm_g_le := fun s ↦ norm_clip_le sched.c_nonneg (rawSeq s)
      completed_subset := fun s ↦ by
        by_cases hs : s < τ_C - 1
        · simp [compSeq, hs]
        · let t := s - (τ_C - 1)
          rw [show s = τ_C - 1 + t by omega]
          change compSeq (τ_C - 1 + t) ⊆ insert (τ_C - 1 + t) (fltSeq (τ_C - 1 + t))
          rw [hactive_eq t]
          simp only [compSeq, show ¬ (τ_C - 1 + t < τ_C - 1) by omega, ↓reduceIte,
            show τ_C - 1 + t - (τ_C - 1) = t by omega, Finset.singleton_subset_iff]
          exact Finset.mem_image_of_mem _ (sched.done_mem t)
      inFlight_succ := fun s ↦ by
        by_cases hs : s < τ_C - 1
        · simp [fltSeq, compSeq, show s + 1 ≤ τ_C - 1 from hs, Nat.le_of_lt hs, hs,
            Finset.range_add_one]
        · let t := s - (τ_C - 1)
          rw [show s = τ_C - 1 + t by omega]
          change fltSeq (τ_C - 1 + t + 1) =
            insert (τ_C - 1 + t) (fltSeq (τ_C - 1 + t)) \ compSeq (τ_C - 1 + t)
          rw [hactive_eq t]
          simp only [fltSeq, compSeq, show ¬ (τ_C - 1 + t + 1 ≤ τ_C - 1) by omega,
            show ¬ (τ_C - 1 + t < τ_C - 1) by omega, ↓reduceIte,
            show τ_C - 1 + t + 1 - (τ_C - 1) = t + 1 by omega,
            show τ_C - 1 + t - (τ_C - 1) = t by omega, pendingPool_succ,
            Finset.sdiff_singleton_eq_erase]
          ext m; simp only [Finset.mem_image, Finset.mem_erase]
          exact ⟨fun ⟨k, ⟨hk_ne, hk_mem⟩, hkm⟩ ↦
            ⟨fun heq ↦ hk_ne (sched.encodeTask_injOn_inFlight t hk_mem (sched.done_mem t)
              (hkm.trans heq)), k, hk_mem, hkm⟩,
            fun ⟨hm_ne, k, hk_mem, hkm⟩ ↦
              ⟨k, ⟨fun hk_eq ↦ hm_ne (hkm.symm.trans (congrArg sched.encodeTask hk_eq)),
                hk_mem⟩, hkm⟩⟩
      x_succ := fun s ↦ by
        by_cases hs : s < τ_C - 1
        · by_cases hs1 : s + 1 < τ_C - 1
          · simp [xSeq, compSeq, hs, hs1]
          · simp [xSeq, compSeq, hs, hs1, show s + 1 - (τ_C - 1) = 0 by omega, sched.x_zero]
        · let t := s - (τ_C - 1)
          rw [show s = τ_C - 1 + t by omega]
          simp only [xSeq, compSeq, show ¬ (τ_C - 1 + t + 1 < τ_C - 1) by omega,
            show ¬ (τ_C - 1 + t < τ_C - 1) by omega, ↓reduceIte,
            show τ_C - 1 + t + 1 - (τ_C - 1) = t + 1 by omega,
            show τ_C - 1 + t - (τ_C - 1) = t by omega,
            Finset.sum_singleton, hgSeq_enc t (sched.done_mem t), sched.x_succ_taskGrad t]
      card_inFlight_le := fun s ↦ by
        dsimp [fltSeq]; split_ifs with hs
        · rw [Finset.card_range]; omega
        · exact Finset.card_image_le.trans (sched.card_pendingPool_le _) }

theorem toAsyncSchedule_x_of_lt (hτ : 1 ≤ τ_C)
    (rawGrad₀ : Fin n → E) (hclip₀ : ∀ i ∈ sched.C₀, sched.g₀ i = clip sched.c (rawGrad₀ i))
    (worker : ℕ → Fin n) (rawGrad : ℕ → E)
    (hclip : ∀ t, sched.g (t + 1) = clip sched.c (rawGrad (t + 1)))
    {s : ℕ} (hs : s ≤ τ_C - 1) :
    (sched.toAsyncSchedule hτ rawGrad₀ hclip₀ worker rawGrad hclip).x s = sched.x₀ := by
  dsimp [toAsyncSchedule]; split_ifs
  · rfl
  · rw [show s - (τ_C - 1) = 0 by omega, sched.x_zero]

@[simp, grind =]
theorem toAsyncSchedule_x_add (hτ : 1 ≤ τ_C)
    (rawGrad₀ : Fin n → E) (hclip₀ : ∀ i ∈ sched.C₀, sched.g₀ i = clip sched.c (rawGrad₀ i))
    (worker : ℕ → Fin n) (rawGrad : ℕ → E)
    (hclip : ∀ t, sched.g (t + 1) = clip sched.c (rawGrad (t + 1))) (t : ℕ) :
    (sched.toAsyncSchedule hτ rawGrad₀ hclip₀ worker rawGrad hclip).x (τ_C - 1 + t) =
      sched.x t := by
  dsimp [toAsyncSchedule]
  simp [show ¬ (τ_C - 1 + t < τ_C - 1) by omega, show τ_C - 1 + t - (τ_C - 1) = t by omega]

end InitialPoolSchedule

/-- Homogeneous active-worker asynchronous schedule tracking the active worker set
`activeWorkers t : Finset (Fin n)` via `updateActiveWorkers` alongside `InitialPoolSchedule`. -/
structure HomogeneousWorkerSchedule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n τ_C : ℕ) extends InitialPoolSchedule E n τ_C where
  /-- Active worker set $\mathcal{C}_t \subseteq \mathrm{Fin}\,n$ at iteration $t$. -/
  activeWorkers : ℕ → Finset (Fin n)
  /-- Inactive (or just-freed) worker $j_t$ selected at iteration $t$. -/
  nextWorker : ℕ → Fin n
  /-- Initial active worker set $\mathcal{C}_0$. -/
  activeWorkers_zero : activeWorkers 0 = C₀
  /-- Worker $j_t$ is not among the remaining active workers $\mathcal{C}_t \setminus \{i_t\}$. -/
  nextWorker_notMem :
    ∀ t, nextWorker t ∉ (activeWorkers t).erase (Sum.elim id nextWorker (done t))
  /-- Active worker set update $\mathcal{C}_{t+1} = (\mathcal{C}_t \setminus \{i_t\}) \cup \{j_t\}$.
  -/
  activeWorkers_succ :
    ∀ t, activeWorkers (t + 1) =
      updateActiveWorkers (activeWorkers t) (Sum.elim id nextWorker (done t)) (nextWorker t)

namespace HomogeneousWorkerSchedule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n τ_C : ℕ} (hsched : HomogeneousWorkerSchedule E n τ_C)

/-- Worker index assigned to task `k : Fin n ⊕ ℕ`. -/
def taskWorker (k : Fin n ⊕ ℕ) : Fin n := Sum.elim id hsched.nextWorker k

private lemma activeWorkers_eq_image_and_injOn (t : ℕ) :
    hsched.activeWorkers t = (hsched.inFlight t).image hsched.taskWorker ∧
      Set.InjOn hsched.taskWorker (hsched.inFlight t : Set (Fin n ⊕ ℕ)) := by
  induction t with
  | zero =>
    rw [hsched.activeWorkers_zero, hsched.inFlight_zero]
    refine ⟨by ext i; simp [taskWorker], fun k₁ hk₁ k₂ hk₂ heq ↦ ?_⟩
    rcases Finset.mem_map.mp hk₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_map.mp hk₂ with ⟨i₂, _, rfl⟩
    simpa [taskWorker] using heq
  | succ t ih =>
    obtain ⟨himg, hinj⟩ := ih
    have herase_img :
        ((hsched.inFlight t).erase (hsched.done t)).image hsched.taskWorker =
          (hsched.activeWorkers t).erase (hsched.taskWorker (hsched.done t)) := by
      rw [himg]; ext j; simp only [Finset.mem_image, Finset.mem_erase]
      exact ⟨fun ⟨k, ⟨hk_ne, hk_mem⟩, hkj⟩ ↦
        ⟨fun hj ↦ hk_ne (hinj hk_mem (hsched.done_mem t) (hkj.trans hj)), k, hk_mem, hkj⟩,
        fun ⟨hj_ne, k, hk_mem, hkj⟩ ↦
          ⟨k, ⟨fun hk_eq ↦ hj_ne (hkj.symm.trans (congrArg hsched.taskWorker hk_eq)), hk_mem⟩,
            hkj⟩⟩
    refine ⟨?_, fun k₁ hk₁ k₂ hk₂ heq ↦ ?_⟩
    · rw [hsched.activeWorkers_succ t, updateActiveWorkers_def, hsched.inFlight_succ t,
        Finset.image_insert, herase_img]; rfl
    · rw [hsched.inFlight_succ t] at hk₁ hk₂
      rcases Finset.mem_insert.mp hk₁ with rfl | hk₁' <;>
        rcases Finset.mem_insert.mp hk₂ with rfl | hk₂'
      · rfl
      · exfalso
        have hmem : hsched.nextWorker t ∈
            (hsched.activeWorkers t).erase (hsched.taskWorker (hsched.done t)) := by
          rw [← herase_img, show hsched.nextWorker t = hsched.taskWorker (Sum.inr t) from rfl,
            heq]
          exact Finset.mem_image_of_mem _ hk₂'
        exact hsched.nextWorker_notMem t hmem
      · exfalso
        have hmem : hsched.nextWorker t ∈
            (hsched.activeWorkers t).erase (hsched.taskWorker (hsched.done t)) := by
          rw [← herase_img, show hsched.nextWorker t = hsched.taskWorker (Sum.inr t) from rfl,
            ← heq]
          exact Finset.mem_image_of_mem _ hk₁'
        exact hsched.nextWorker_notMem t hmem
      · exact hinj (Finset.mem_of_mem_erase hk₁') (Finset.mem_of_mem_erase hk₂') heq

theorem activeWorkers_eq_image_inFlight (t : ℕ) :
    hsched.activeWorkers t = (hsched.inFlight t).image hsched.taskWorker :=
  (hsched.activeWorkers_eq_image_and_injOn t).1

/-- Every active-worker set `activeWorkers t` maintains exact cardinality `τ_C`. -/
@[simp, grind =] theorem card_activeWorkers (t : ℕ) : #(hsched.activeWorkers t) = τ_C := by
  obtain ⟨himg, hinj⟩ := hsched.activeWorkers_eq_image_and_injOn t
  rw [himg, Finset.card_image_of_injOn hinj, hsched.card_inFlight t]

end HomogeneousWorkerSchedule

/-- Server iterate trajectory under straggler delay `D : ℕ`: when `D ≥ 1`, task `0` is held back at
`t = 0` (`x 1 = x₀`), fast tasks `1 ≤ t < D` apply immediately, stale task `0` applies at `t = D`
with exact staleness `D`, and tasks `t > D` apply immediately. -/
def stragglerIterates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : ℕ) (x₀ : E) (η c : ℝ) (oracle : ℕ → E → E) : ℕ → E
  | 0 => x₀
  | t + 1 =>
    let x_t := stragglerIterates D x₀ η c oracle t
    if D = 0 then x_t - η • clip c (oracle t x_t)
    else if t = 0 then x₀
    else if t = D then x_t - η • clip c (oracle 0 x₀)
    else x_t - η • clip c (oracle t x_t)

@[simp, grind =]
theorem stragglerIterates_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : ℕ) (x₀ : E) (η c : ℝ) (oracle : ℕ → E → E) :
    stragglerIterates D x₀ η c oracle 0 = x₀ := by rfl

theorem stragglerIterates_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : ℕ) (x₀ : E) (η c : ℝ) (oracle : ℕ → E → E) (t : ℕ) :
    stragglerIterates D x₀ η c oracle (t + 1) =
      let x_t := stragglerIterates D x₀ η c oracle t
      if D = 0 then x_t - η • clip c (oracle t x_t) else if t = 0 then x₀
      else if t = D then x_t - η • clip c (oracle 0 x₀)
      else x_t - η • clip c (oracle t x_t) := by rfl

/-- Completed task set at step `t` in the straggler schedule with delay `D`. -/
@[nolint defsWithUnderscore] def stragglerCompleted (D t : ℕ) : Finset ℕ :=
  if D = 0 then {t} else if t = 0 then ∅ else if t = D then {0} else {t}
/-- In-flight task pool at the start of step `t` in the straggler schedule with delay `D`. -/
@[nolint defsWithUnderscore] def stragglerInFlight (D t : ℕ) : Finset ℕ :=
  if D = 0 ∨ t = 0 then ∅ else if t ≤ D then {0} else {D}

/-- Explicit two-worker asynchronous schedule (`n = 2`, `τ_C = 2`) parameterized by arbitrary
straggler delay `D : ℕ`. For `D ≥ 1`, task `0` remains in flight across steps `1, ..., D` and is
applied at step `t = D` (`x (D + 1) = x D - η • g 0`, staleness `D - 0 = D`), while concurrency
never exceeds `2`. -/
def stragglerAsyncSchedule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : ℕ) (x₀ : E) (η c : ℝ) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (worker : ℕ → Fin 2) (oracle : ℕ → E → E) :
    AsyncSchedule E 2 2 where
  x₀ := x₀; η := η; c := c; η_nonneg := hη; c_nonneg := hc
  x := stragglerIterates D x₀ η c oracle
  g := fun t ↦ clip c (oracle t (stragglerIterates D x₀ η c oracle t))
  inFlight := stragglerInFlight D; completed := stragglerCompleted D
  worker := worker; rawGrad := fun t ↦ oracle t (stragglerIterates D x₀ η c oracle t)
  g_eq_clip := fun _ ↦ rfl; x_zero := rfl
  inFlight_zero := by simp [stragglerInFlight]
  norm_g_le := fun _ ↦ norm_clip_le hc _
  completed_subset := fun t ↦ by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp [stragglerCompleted]
    · have hD0 : D ≠ 0 := hD.ne'
      by_cases ht0 : t = 0
      · simp [stragglerCompleted, hD0, ht0]
      · by_cases htD : t = D
        · subst htD; simp [stragglerCompleted, stragglerInFlight, hD0]
        · simp [stragglerCompleted, hD0, ht0, htD]
  inFlight_succ := fun t ↦ by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp [stragglerInFlight, stragglerCompleted]
    · have hD0 : D ≠ 0 := hD.ne'
      by_cases ht0 : t = 0
      · subst ht0; simp [stragglerInFlight, stragglerCompleted, hD0]
      · ext s; dsimp only [stragglerInFlight, stragglerCompleted]
        split_ifs <;> simp_all <;> omega
  x_succ := fun t ↦ by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp [stragglerIterates, stragglerCompleted]
    · have hD0 : D ≠ 0 := hD.ne'
      by_cases ht0 : t = 0
      · subst ht0; simp [stragglerIterates, stragglerCompleted, hD0]
      · by_cases htD : t = D
        · subst htD; simp [stragglerIterates, stragglerCompleted, hD0]
        · simp [stragglerIterates, stragglerCompleted, hD0, ht0, htD]
  card_inFlight_le := fun t ↦ by dsimp [stragglerInFlight]; split_ifs <;> simp

section StragglerAsyncScheduleSimp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : ℕ) (x₀ : E) (η c : ℝ)
  (hη : 0 ≤ η) (hc : 0 ≤ c) (worker : ℕ → Fin 2) (oracle : ℕ → E → E)
@[simp, grind =] theorem stragglerAsyncSchedule_x₀ :
    (stragglerAsyncSchedule D x₀ η c hη hc worker oracle).x₀ = x₀ := by rfl
@[simp, grind =] theorem stragglerAsyncSchedule_η :
    (stragglerAsyncSchedule D x₀ η c hη hc worker oracle).η = η := by rfl
@[simp, grind =] theorem stragglerAsyncSchedule_c :
    (stragglerAsyncSchedule D x₀ η c hη hc worker oracle).c = c := by rfl
@[simp, grind =] theorem stragglerAsyncSchedule_x (t : ℕ) :
    (stragglerAsyncSchedule D x₀ η c hη hc worker oracle).x t =
      stragglerIterates D x₀ η c oracle t := by rfl
@[simp, grind =] theorem stragglerAsyncSchedule_g (t : ℕ) :
    (stragglerAsyncSchedule D x₀ η c hη hc worker oracle).g t =
      clip c (oracle t (stragglerIterates D x₀ η c oracle t)) := by rfl
@[simp, grind =] theorem stragglerAsyncSchedule_worker (t : ℕ) :
    (stragglerAsyncSchedule D x₀ η c hη hc worker oracle).worker t = worker t := by rfl
@[simp, grind =] theorem stragglerAsyncSchedule_rawGrad (t : ℕ) :
    (stragglerAsyncSchedule D x₀ η c hη hc worker oracle).rawGrad t =
      oracle t (stragglerIterates D x₀ η c oracle t) := by rfl
@[simp, grind =] theorem stragglerAsyncSchedule_completed (t : ℕ) :
    (stragglerAsyncSchedule D x₀ η c hη hc worker oracle).completed t =
      stragglerCompleted D t := by rfl
@[simp, grind =] theorem stragglerAsyncSchedule_inFlight (t : ℕ) :
    (stragglerAsyncSchedule D x₀ η c hη hc worker oracle).inFlight t =
      stragglerInFlight D t := by rfl
end StragglerAsyncScheduleSimp

/-- For any positive delay `D ≥ 1`, task `0` completes at step `t = D` with exact staleness `D`,
updating `x (D + 1) = x D - η • g 0`, while `#(inFlight t) = 1` across `1 ≤ t ≤ D` and the
virtual-iterate bound `‖virtualSeq ... t - x t‖ ≤ η * c * 2` holds for all `t : ℕ`. -/
theorem stragglerAsyncSchedule_delay_properties
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : ℕ} (hD : 1 ≤ D) (x₀ : E)
    {η c : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c) (worker : ℕ → Fin 2) (oracle : ℕ → E → E) :
    let sched := stragglerAsyncSchedule D x₀ η c hη hc worker oracle
    sched.completed D = {0} ∧ sched.x (D + 1) = sched.x D - η • sched.g 0 ∧
      (∀ t, 1 ≤ t → t ≤ D → #(sched.inFlight t) = 1) ∧
      (∀ t, ‖virtualSeq sched.x₀ sched.η sched.g t - sched.x t‖ ≤ η * c * 2) := by
  intro sched; have hD0 : D ≠ 0 := by omega
  have hcomp : sched.completed D = {0} := by
    dsimp [sched]; rw [stragglerAsyncSchedule_completed]; simp [stragglerCompleted, hD0]
  refine ⟨hcomp, ?_, ?_, fun t ↦ by simpa [sched] using sched.norm_virtualSeq_sub_le t⟩
  · have hs := sched.x_succ D; rw [hcomp, Finset.sum_singleton] at hs; simpa [sched] using hs
  · intro t ht1 htle; dsimp [sched]; rw [stragglerAsyncSchedule_inFlight, stragglerInFlight]
    split_ifs with h1
    · rcases h1 with rfl | rfl <;> omega
    · simp

/-! ### Section 3: Per-Worker Stochastic Oracle Bridges (Homogeneous & Heterogeneous) -/

private lemma sum_indicator_worker_eq {Ω F : Type*} [AddCommMonoid F] {n : ℕ}
    (worker_t : Ω → Fin n) (H : Fin n → Ω → F) (ω : Ω) :
    (∑ i : Fin n, ({ω' | worker_t ω' = i} : Set Ω).indicator (H i) ω) = H (worker_t ω) ω := by
  rw [Finset.sum_eq_single (worker_t ω)]
  · simp
  · exact fun i _ hi ↦ indicator_of_notMem (by simp [hi.symm]) _
  · exact fun hnot ↦ absurd (Finset.mem_univ (worker_t ω)) hnot

private lemma integrable_sum_finset {ι Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] {μ : Measure Ω} (s : Finset ι) {g : ι → Ω → F}
    (hg : ∀ i ∈ s, Integrable (g i) μ) : Integrable (∑ i ∈ s, g i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma condExp_sum_finset {ι Ω F : Type*} (mG : MeasurableSpace Ω) [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure Ω} (s : Finset ι) {g : ι → Ω → F}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    μ[∑ i ∈ s, g i | mG] =ᵐ[μ] ∑ i ∈ s, μ[g i | mG] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hg a (Finset.mem_insert_self a s)
    have hs_int := integrable_sum_finset s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [condExp_add ha_int hs_int mG,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)] with ω hadd hih
    simp [hadd, hih]

/-- **Homogeneous adapted worker selection — conditional unbiasedness**:
if every worker has unbiased local stochastic gradient `μ[localRaw i | mG] =ᵐ[μ] grad_f ∘ x_t`
and `worker_t : Ω → Fin n` is `mG`-measurable (requiring no uniformity or independence of
`worker_t`), then `rawGrad_t ω := localRaw (worker_t ω) ω` is conditionally unbiased given `mG`. -/
theorem condExp_rawGrad_of_adapted_homogeneous
    {Ω E : Type*} (mG : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} (hmG : mG ≤ mΩ)
    {n : ℕ} {grad_f : E → E} {x_t : Ω → E} {worker_t : Ω → Fin n}
    {localRaw : Fin n → Ω → E} (hworker : Measurable[mG] worker_t)
    (hint : ∀ i : Fin n, Integrable (localRaw i) μ)
    (hunbiased : ∀ i : Fin n, μ[localRaw i | mG] =ᵐ[μ] fun ω ↦ grad_f (x_t ω)) :
    Integrable (fun ω ↦ localRaw (worker_t ω) ω) μ ∧
      μ[(fun ω ↦ localRaw (worker_t ω) ω) | mG] =ᵐ[μ] fun ω ↦ grad_f (x_t ω) := by
  let S : Fin n → Set Ω := fun i ↦ {ω | worker_t ω = i}
  have hS_meas : ∀ i : Fin n, MeasurableSet[mG] (S i) := fun i ↦
    hworker (measurableSet_singleton i)
  have hdecomp : (fun ω ↦ localRaw (worker_t ω) ω) =
      ∑ i : Fin n, (S i).indicator (localRaw i) := by
    ext ω; rw [Finset.sum_apply, sum_indicator_worker_eq]
  have hint_ind : ∀ i : Fin n, Integrable ((S i).indicator (localRaw i)) μ := fun i ↦
    (hint i).indicator (hmG _ (hS_meas i))
  refine ⟨by rw [hdecomp]; exact integrable_sum_finset Finset.univ fun i _ ↦ hint_ind i, ?_⟩
  rw [hdecomp]
  have hcind : ∀ i : Fin n, μ[(S i).indicator (localRaw i) | mG] =ᵐ[μ]
      (S i).indicator (fun ω ↦ grad_f (x_t ω)) := fun i ↦ by
    filter_upwards [condExp_indicator (hint i) (hS_meas i), hunbiased i] with ω h1 h2
    rw [h1]; by_cases hω : ω ∈ S i <;> simp [hω, h2]
  filter_upwards [condExp_sum_finset mG Finset.univ fun i _ ↦ hint_ind i,
    eventually_all.mpr hcind] with ω hsum hall
  rw [hsum, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ hall i]
  exact sum_indicator_worker_eq worker_t (fun _ ω' ↦ grad_f (x_t ω')) ω

/-- **Adapted worker selection — conditional sub-Weibull noise**:
if each worker's local gradient noise norm `‖localRaw i ω - grad_fi i (x_t ω)‖` satisfies
`IsCondSubWeibull mG ... μ θ σ` and `worker_t : Ω → Fin n` is `mG`-measurable, then the queried
noise norm `‖localRaw (worker_t ω) ω - grad_fi (worker_t ω) (x_t ω)‖` also satisfies
`IsCondSubWeibull mG ... μ θ σ`. -/
theorem isCondSubWeibull_of_adapted_worker
    {Ω E : Type*} (mG : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mΩ)
    {n : ℕ} {grad_fi : Fin n → E → E} {x_t : Ω → E} {worker_t : Ω → Fin n}
    {localRaw : Fin n → Ω → E} {θ σ : ℝ} (hworker : Measurable[mG] worker_t)
    (hsw : ∀ i : Fin n, IsCondSubWeibull mG
      (fun ω ↦ ‖localRaw i ω - grad_fi i (x_t ω)‖) μ θ σ) :
    IsCondSubWeibull mG
      (fun ω ↦ ‖localRaw (worker_t ω) ω - grad_fi (worker_t ω) (x_t ω)‖) μ θ σ := by
  obtain ⟨ω₀⟩ : Nonempty Ω := Measure.nonempty_of_neZero μ
  let i₀ : Fin n := worker_t ω₀
  let S : Fin n → Set Ω := fun i ↦ {ω | worker_t ω = i}
  have hS_meas : ∀ i : Fin n, MeasurableSet[mG] (S i) := fun i ↦
    hworker (measurableSet_singleton i)
  let Y : Fin n → Ω → ℝ := fun i ω ↦
    Real.exp ((|‖localRaw i ω - grad_fi i (x_t ω)‖| / σ) ^ (1 / θ))
  let Y_sel : Ω → ℝ := fun ω ↦
    Real.exp ((|‖localRaw (worker_t ω) ω - grad_fi (worker_t ω) (x_t ω)‖| / σ) ^ (1 / θ))
  have hdecomp : Y_sel = ∑ i : Fin n, (S i).indicator (Y i) := by
    ext ω; rw [Finset.sum_apply]; exact (sum_indicator_worker_eq worker_t Y ω).symm
  have hint_ind : ∀ i : Fin n, Integrable ((S i).indicator (Y i)) μ := fun i ↦
    ((hsw i).integrable_exp).indicator (hmG _ (hS_meas i))
  have hint_sel : Integrable Y_sel μ := by
    rw [hdecomp]; exact integrable_sum_finset Finset.univ fun i _ ↦ hint_ind i
  rw [isCondSubWeibull_iff]
  refine ⟨(hsw i₀).theta_pos, (hsw i₀).sigma_pos, hint_sel, ?_⟩
  change μ[Y_sel | mG] ≤ᵐ[μ] fun _ ↦ (2 : ℝ)
  rw [hdecomp]
  have hcind : ∀ i : Fin n,
      μ[(S i).indicator (Y i) | mG] ≤ᵐ[μ] (S i).indicator (fun _ ↦ (2 : ℝ)) := fun i ↦ by
    filter_upwards [condExp_indicator (hsw i).integrable_exp (hS_meas i),
      (hsw i).condExp_exp_le_two] with ω h1 h2
    rw [h1]; by_cases hω : ω ∈ S i
    · rw [indicator_of_mem hω, indicator_of_mem hω]; exact h2
    · simp [indicator_of_notMem hω]
  filter_upwards [condExp_sum_finset mG Finset.univ fun i _ ↦ hint_ind i,
    eventually_all.mpr hcind] with ω hsum hall
  rw [hsum, Finset.sum_apply]
  exact (Finset.sum_le_sum fun i _ ↦ hall i).trans_eq
    (sum_indicator_worker_eq worker_t (fun _ _ ↦ (2 : ℝ)) ω)

private lemma condExp_indicator_smul_of_indep_uniform
    {Ω F : Type*} (mG mData : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mData) (hmData : mData ≤ mΩ)
    {n : ℕ} {worker_t : Ω → Fin n} (hworker_meas : Measurable worker_t)
    (hindep : Indep (MeasurableSpace.comap worker_t inferInstance) mData μ)
    (hunif : ∀ i : Fin n, μ.real {ω | worker_t ω = i} = 1 / (n : ℝ))
    (i : Fin n) {Z : Ω → F} (hZ_meas : StronglyMeasurable[mData] Z) (hZ_int : Integrable Z μ) :
    Integrable (({ω | worker_t ω = i} : Set Ω).indicator Z) μ ∧
      μ[({ω | worker_t ω = i} : Set Ω).indicator Z | mG] =ᵐ[μ]
        (1 / (n : ℝ)) • μ[Z | mG] := by
  let S : Set Ω := {ω | worker_t ω = i}
  let I : Ω → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hS_comap : MeasurableSet[MeasurableSpace.comap worker_t inferInstance] S :=
    ⟨{i}, measurableSet_singleton i, rfl⟩
  have hS_mΩ : MeasurableSet S := hworker_meas (measurableSet_singleton i)
  have hI_int : Integrable I μ := (integrable_const (1 : ℝ)).indicator hS_mΩ
  have hind_eq_smul : S.indicator Z = I • Z := by ext ω; by_cases hω : ω ∈ S <;> simp [I, hω]
  have hIZ_int : Integrable (S.indicator Z) μ := hZ_int.indicator hS_mΩ
  have hI_smul_int : Integrable (I • Z) μ := by rwa [← hind_eq_smul]
  have hcond_I : μ[I | mData] =ᵐ[μ] fun _ ↦ (1 / (n : ℝ)) := by
    have hind_ce := condExp_indep_eq hworker_meas.comap_le hmData
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hS_comap) hindep
    have hint_I : ∫ ω, I ω ∂μ = 1 / (n : ℝ) := by
      simp only [I, integral_indicator hS_mΩ, setIntegral_const, smul_eq_mul, mul_one, S, hunif i]
    exact hind_ce.trans (ae_of_all _ fun _ ↦ hint_I)
  have hpull : μ[I • Z | mData] =ᵐ[μ] μ[I | mData] • Z :=
    condExp_smul_of_aestronglyMeasurable_right hI_int hI_smul_int hZ_meas.aestronglyMeasurable
  have hstep1 : μ[S.indicator Z | mData] =ᵐ[μ] (1 / (n : ℝ)) • Z := by
    rw [hind_eq_smul]; filter_upwards [hpull, hcond_I] with ω hp hc
    rw [hp]; change μ[I | mData] ω • Z ω = (1 / (n : ℝ)) • Z ω; rw [hc]
  refine ⟨hIZ_int, ?_⟩
  calc μ[S.indicator Z | mG]
      =ᵐ[μ] μ[μ[S.indicator Z | mData] | mG] :=
        (condExp_condExp_of_le (f := S.indicator Z) hmG hmData).symm
    _ =ᵐ[μ] μ[(1 / (n : ℝ)) • Z | mG] := condExp_congr_ae hstep1
    _ =ᵐ[μ] (1 / (n : ℝ)) • μ[Z | mG] := condExp_smul (1 / (n : ℝ)) Z mG

/-- **Heterogeneous independent uniform worker sampling — conditional unbiasedness**:
under `IsBoundedHeterogeneity grad_f grad_fi ζ` with `1 ≤ n`, if `worker_t : Ω → Fin n` is
uniform (`μ.real {worker_t = i} = 1 / n`) and independent of an intermediate σ-algebra `mData`
(`mG ≤ mData ≤ mΩ`) with respect to which the per-worker stochastic gradients `localRaw i` are
strongly measurable, and `μ[localRaw i | mG] =ᵐ[μ] grad_fi i ∘ x_t`, then
`rawGrad_t ω := localRaw (worker_t ω) ω` satisfies `μ[rawGrad_t | mG] =ᵐ[μ] grad_f ∘ x_t`. -/
theorem condExp_rawGrad_of_indep_uniform_worker
    {Ω E : Type*} (mG mData : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mData) (hmData : mData ≤ mΩ)
    {n : ℕ} (hn : 1 ≤ n) {grad_f : E → E} {grad_fi : Fin n → E → E} {ζ : ℝ}
    (hhet : IsBoundedHeterogeneity grad_f grad_fi ζ)
    {x_t : Ω → E} {worker_t : Ω → Fin n} {localRaw : Fin n → Ω → E}
    (hworker_meas : Measurable worker_t)
    (hindep : Indep (MeasurableSpace.comap worker_t inferInstance) mData μ)
    (hunif : ∀ i : Fin n, μ.real {ω | worker_t ω = i} = 1 / (n : ℝ))
    (hlocal_meas : ∀ i : Fin n, StronglyMeasurable[mData] (localRaw i))
    (hlocal_int : ∀ i : Fin n, Integrable (localRaw i) μ)
    (hunbiased : ∀ i : Fin n, μ[localRaw i | mG] =ᵐ[μ] fun ω ↦ grad_fi i (x_t ω)) :
    Integrable (fun ω ↦ localRaw (worker_t ω) ω) μ ∧
      μ[(fun ω ↦ localRaw (worker_t ω) ω) | mG] =ᵐ[μ] fun ω ↦ grad_f (x_t ω) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : Fin n → Set Ω := fun i ↦ {ω | worker_t ω = i}
  have hdecomp : (fun ω ↦ localRaw (worker_t ω) ω) =
      ∑ i : Fin n, (S i).indicator (localRaw i) := by
    ext ω; rw [Finset.sum_apply, sum_indicator_worker_eq]
  have hind_part := fun i : Fin n ↦ condExp_indicator_smul_of_indep_uniform mG mData
    hmG hmData hworker_meas hindep hunif i (hlocal_meas i) (hlocal_int i)
  refine ⟨by rw [hdecomp]; exact integrable_sum_finset Finset.univ fun i _ ↦ (hind_part i).1, ?_⟩
  rw [hdecomp]
  filter_upwards [condExp_sum_finset mG Finset.univ fun i _ ↦ (hind_part i).1,
    eventually_all.mpr (fun i ↦ (hind_part i).2), eventually_all.mpr hunbiased] with ω hsum hp hub
  rw [hsum, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ by rw [hp i, Pi.smul_apply, hub i],
    ← Finset.smul_sum, hhet.sum_grad_fi (x_t ω), smul_smul, one_div_mul_cancel hn_ne, one_smul]

/-- **Heterogeneous independent uniform worker sampling — conditional sub-Weibull noise**:
if each worker's local gradient noise norm `‖localRaw i ω - grad_fi i (x_t ω)‖` satisfies
`IsCondSubWeibull mG ... μ θ σ` and is `mData`-measurable, and `worker_t : Ω → Fin n` (`1 ≤ n`)
is uniform and independent of `mData`, then the sampled noise norm satisfies
`IsCondSubWeibull mG ... μ θ σ`. -/
theorem isCondSubWeibull_of_indep_uniform_worker
    {Ω E : Type*} (mG mData : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmG : mG ≤ mData) (hmData : mData ≤ mΩ) {n : ℕ} (hn : 1 ≤ n) {grad_fi : Fin n → E → E}
    {x_t : Ω → E} {worker_t : Ω → Fin n} {localRaw : Fin n → Ω → E} {θ σ : ℝ}
    (hworker_meas : Measurable worker_t)
    (hindep : Indep (MeasurableSpace.comap worker_t inferInstance) mData μ)
    (hunif : ∀ i : Fin n, μ.real {ω | worker_t ω = i} = 1 / (n : ℝ))
    (hnoise_meas : ∀ i : Fin n, Measurable[mData] (fun ω ↦ ‖localRaw i ω - grad_fi i (x_t ω)‖))
    (hsw : ∀ i : Fin n, IsCondSubWeibull mG
      (fun ω ↦ ‖localRaw i ω - grad_fi i (x_t ω)‖) μ θ σ) :
    IsCondSubWeibull mG
      (fun ω ↦ ‖localRaw (worker_t ω) ω - grad_fi (worker_t ω) (x_t ω)‖) μ θ σ := by
  let i₀ : Fin n := ⟨0, hn⟩
  let S : Fin n → Set Ω := fun i ↦ {ω | worker_t ω = i}
  let Y : Fin n → Ω → ℝ := fun i ω ↦
    Real.exp ((|‖localRaw i ω - grad_fi i (x_t ω)‖| / σ) ^ (1 / θ))
  let Y_sel : Ω → ℝ := fun ω ↦
    Real.exp ((|‖localRaw (worker_t ω) ω - grad_fi (worker_t ω) (x_t ω)‖| / σ) ^ (1 / θ))
  have hY_meas : ∀ i : Fin n, StronglyMeasurable[mData] (Y i) := fun i ↦ by
    let : MeasurableSpace Ω := mData
    have hni : Measurable (fun ω ↦ ‖localRaw i ω - grad_fi i (x_t ω)‖) := hnoise_meas i
    exact (Real.measurable_exp.comp
      (((continuous_abs.measurable.comp hni).div_const σ).pow_const (1 / θ))).stronglyMeasurable
  have hind_part := fun i : Fin n ↦ condExp_indicator_smul_of_indep_uniform mG mData
    hmG hmData hworker_meas hindep hunif i (hY_meas i) (hsw i).integrable_exp
  have hdecomp : Y_sel = ∑ i : Fin n, (S i).indicator (Y i) := by
    ext ω; rw [Finset.sum_apply]; exact (sum_indicator_worker_eq worker_t Y ω).symm
  have hint_sel : Integrable Y_sel μ := by
    rw [hdecomp]; exact integrable_sum_finset Finset.univ fun i _ ↦ (hind_part i).1
  rw [isCondSubWeibull_iff]
  refine ⟨(hsw i₀).theta_pos, (hsw i₀).sigma_pos, hint_sel, ?_⟩
  change μ[Y_sel | mG] ≤ᵐ[μ] fun _ ↦ (2 : ℝ)
  rw [hdecomp]
  filter_upwards [condExp_sum_finset mG Finset.univ fun i _ ↦ (hind_part i).1,
    eventually_all.mpr (fun i ↦ (hind_part i).2),
    eventually_all.mpr (fun i ↦ (hsw i).condExp_exp_le_two)] with ω hsum hpart hle
  rw [hsum, Finset.sum_apply]
  have h1n_nn : 0 ≤ 1 / (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (∑ i : Fin n, μ[(S i).indicator (Y i) | mG] ω)
      = ∑ i : Fin n, (1 / (n : ℝ)) * μ[Y i | mG] ω :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hpart i, Pi.smul_apply, smul_eq_mul]
    _ ≤ ∑ _i : Fin n, (1 / (n : ℝ)) * 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) h1n_nn
    _ = 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-! ### Section 4: Infinite-Horizon Stochastic Straggler Realization on `EuclideanVec 2` -/

/-- Per-step coin triple `(b_worker, b_sign, b_mag)` driving worker selection, noise sign, and
heavy-tailed noise magnitude at iteration `t`. -/
@[nolint defsWithUnderscore] abbrev StepSample : Type := Bool × Bool × Bool
/-- Uniform probability measure `(1 / 8) • Measure.count` on the 8-element space `StepSample`. -/
def stepMeasure : Measure StepSample := (1 / 8 : ℝ≥0∞) • Measure.count
theorem stepMeasure_def : stepMeasure = (1 / 8 : ℝ≥0∞) • Measure.count := by rfl

scoped instance instIsProbabilityMeasureStepMeasure : IsProbabilityMeasure stepMeasure := by
  constructor
  rw [stepMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  have hcard : Fintype.card StepSample = 8 := by decide
  rw [hcard, Nat.cast_ofNat, one_div]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Expectation under `stepMeasure` is the uniform average over the 8 triples in `StepSample`. -/
theorem integral_stepMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ψ : StepSample → F) :
    ∫ s, ψ s ∂stepMeasure = (1 / 8 : ℝ) • ∑ s : StepSample, ψ s := by
  rw [stepMeasure_def, integral_smul_measure, integral_fintype Integrable.of_finite]
  have hto : ((1 / 8 : ℝ≥0∞)).toReal = 1 / 8 := by simp
  rw [hto]; congr 1; exact Finset.sum_congr rfl fun s _ ↦ by simp [Measure.real]

/-- Countable-horizon trajectory sample space `ℕ → StepSample`. -/
@[nolint defsWithUnderscore] abbrev StragglerSampleSpace : Type := ℕ → StepSample
/-- Product probability measure on `StragglerSampleSpace` making all step coins i.i.d. uniform. -/
def stragglerMeasure : Measure StragglerSampleSpace := Measure.infinitePi (fun _ : ℕ ↦ stepMeasure)
theorem stragglerMeasure_def :
    stragglerMeasure = Measure.infinitePi (fun _ : ℕ ↦ stepMeasure) := by rfl
scoped instance instIsProbabilityMeasureStragglerMeasure :
    IsProbabilityMeasure stragglerMeasure := by
  rw [stragglerMeasure_def]; infer_instance

/-- Agreement between `Measure.infinitePi` and `Measure.infinitePiNat` on `StragglerSampleSpace`. -/
theorem stragglerMeasure_eq_infinitePiNat :
    stragglerMeasure = Measure.infinitePiNat (fun _ : ℕ ↦ stepMeasure) :=
  (Measure.isProjectiveLimit_infinitePi (fun _ : ℕ ↦ stepMeasure)).unique
    (Measure.isProjectiveLimit_infinitePiNat (fun _ : ℕ ↦ stepMeasure))

/-- Natural filtration on `StragglerSampleSpace` generated by coordinates `ω 0, ..., ω (t - 1)`. -/
def stragglerFiltration : Filtration ℕ (inferInstance : MeasurableSpace StragglerSampleSpace) where
  seq t := ⨆ (s : ℕ) (_ : s < t),
    MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ ω s) inferInstance
  mono' _ _ hst := biSup_mono fun _ hs ↦ lt_of_lt_of_le hs hst
  le' _ := iSup₂_le fun s _ ↦ (measurable_pi_apply s).comap_le

theorem stragglerFiltration_apply (t : ℕ) :
    stragglerFiltration t = ⨆ (s : ℕ) (_ : s < t),
      MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ ω s) inferInstance := by rfl
@[simp, grind =] theorem stragglerFiltration_zero : stragglerFiltration 0 = ⊥ := by
  simp [stragglerFiltration_apply]

private lemma measurable_eval_stragglerFiltration {s t : ℕ} (hst : s < t) :
    Measurable[stragglerFiltration t] (fun ω : StragglerSampleSpace ↦ ω s) :=
  Measurable.of_comap_le (le_iSup₂_of_le s hst le_rfl)
private lemma stronglyMeasurable_stepSample {F : Type*} [NormedAddCommGroup F]
    (ψ : StepSample → F) : StronglyMeasurable ψ :=
  (continuous_of_discreteTopology (f := ψ)).stronglyMeasurable

private lemma indep_eval_stragglerFiltration (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ ω t) inferInstance)
      (stragglerFiltration t) stragglerMeasure := by
  have hind : iIndepFun (fun s (ω : StragglerSampleSpace) ↦ ω s) stragglerMeasure := by
    rw [stragglerMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepMeasure) (fun _ ↦ measurable_id)
  have hdisj : Disjoint ({t} : Set ℕ) (Set.Iio t) := Set.disjoint_singleton_left.mpr (lt_irrefl t)
  simpa [stragglerFiltration_apply, Set.mem_Iio] using
    indep_iSup_of_disjoint (fun s ↦ (measurable_pi_apply s).comap_le) hind hdisj

/-- Any function `ψ (ω t)` of the step-`t` coin has expectation `∫ s, ψ s ∂stepMeasure` and
conditional expectation given `stragglerFiltration t` almost surely equal to that constant. -/
theorem condExp_comp_eval_stragglerFiltration
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ψ : StepSample → F) (t : ℕ) :
    (∫ ω, ψ (ω t) ∂stragglerMeasure) = (∫ s, ψ s ∂stepMeasure) ∧
      stragglerMeasure[(fun ω ↦ ψ (ω t)) | stragglerFiltration t] =ᵐ[stragglerMeasure]
        fun _ ↦ ∫ s, ψ s ∂stepMeasure := by
  have hψ_meas : StronglyMeasurable ψ := stronglyMeasurable_stepSample ψ
  have hmap : stragglerMeasure.map (fun ω : StragglerSampleSpace ↦ ω t) = stepMeasure := by
    rw [stragglerMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ stepMeasure) t
  have hint_eq : (∫ ω, ψ (ω t) ∂stragglerMeasure) = ∫ s, ψ s ∂stepMeasure := by
    rw [← hmap, integral_map (measurable_pi_apply t).aemeasurable hψ_meas.aestronglyMeasurable]
  have hf_comap : StronglyMeasurable[
      MeasurableSpace.comap (fun ω : StragglerSampleSpace ↦ ω t) inferInstance]
      (fun ω : StragglerSampleSpace ↦ ψ (ω t)) :=
    hψ_meas.comp_measurable (Measurable.of_comap_le le_rfl)
  have hce := condExp_indep_eq (measurable_pi_apply t).comap_le (stragglerFiltration.le t)
    hf_comap (indep_eval_stragglerFiltration t)
  exact ⟨hint_eq, hce.trans (ae_of_all _ fun _ ↦ hint_eq)⟩

/-- First standard basis vector $e_0 = (1, 0) \in \mathbb{R}^2$, used as initial point $x_0$. -/
@[nolint defsWithUnderscore] def stragglerE0 : EuclideanVec 2 := EuclideanSpace.single 0 (1 : ℝ)
/-- Second standard basis vector $e_1 = (0, 1) \in \mathbb{R}^2$, carrying worker heterogeneity. -/
@[nolint defsWithUnderscore] def stragglerE1 : EuclideanVec 2 := EuclideanSpace.single 1 (1 : ℝ)

@[simp, grind =] theorem norm_stragglerE0 : ‖stragglerE0‖ = 1 := by simp [stragglerE0]
@[simp, grind =] theorem norm_stragglerE1 : ‖stragglerE1‖ = 1 := by simp [stragglerE1]
theorem stragglerE0_ne_zero : stragglerE0 ≠ 0 := by
  intro h; have hn : ‖stragglerE0‖ = 0 := by simp [h]
  linarith [norm_stragglerE0]

/-- Worker-local gradients on `EuclideanVec 2` with heterogeneity parameter `ζ ≥ 0`:
worker `0` has `x + ζ • e₁` and worker `1` has `x - ζ • e₁`. -/
def stragglerGradFi (ζ : ℝ) (i : Fin 2) (x : EuclideanVec 2) : EuclideanVec 2 :=
  if i = 0 then x + ζ • stragglerE1 else x - ζ • stragglerE1

@[simp, grind =] theorem stragglerGradFi_zero_worker (ζ : ℝ) (x : EuclideanVec 2) :
    stragglerGradFi ζ 0 x = x + ζ • stragglerE1 := by rfl
@[simp, grind =] theorem stragglerGradFi_one_worker (ζ : ℝ) (x : EuclideanVec 2) :
    stragglerGradFi ζ 1 x = x - ζ • stragglerE1 := by rfl
theorem stragglerGradFi_def (ζ : ℝ) (i : Fin 2) (x : EuclideanVec 2) :
    stragglerGradFi ζ i x = if i = 0 then x + ζ • stragglerE1 else x - ζ • stragglerE1 := by rfl

theorem norm_stragglerGradFi_sub (ζ : ℝ) (hζ : 0 ≤ ζ) (i : Fin 2) (x : EuclideanVec 2) :
    ‖stragglerGradFi ζ i x - x‖ = ζ := by
  fin_cases i <;> simp [stragglerGradFi, sub_eq_add_neg, norm_smul, abs_of_nonneg hζ]

theorem isBoundedHeterogeneity_stragglerGradFi {ζ : ℝ} (hζ : 0 ≤ ζ) :
    IsBoundedHeterogeneity (fun x : EuclideanVec 2 ↦ x) (stragglerGradFi ζ) ζ := by
  rw [isBoundedHeterogeneity_iff]
  refine ⟨hζ, fun x ↦ ?_, fun i x ↦ by rw [norm_stragglerGradFi_sub ζ hζ i x]⟩
  rw [Fin.sum_univ_two, stragglerGradFi_zero_worker, stragglerGradFi_one_worker]
  ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Random heavy-tailed sub-Weibull noise magnitude: `σ * (log 3) ^ θ` on `true`, `0` on `false`. -/
@[nolint defsWithUnderscore] def stragglerNoiseMag (θ σ : ℝ) (b_mag : Bool) : ℝ :=
  if b_mag then σ * (Real.log 3) ^ θ else 0
/-- Mean-zero sub-Weibull noise vector along `stragglerE0`. -/
@[nolint defsWithUnderscore] def stragglerNoiseVec (θ σ : ℝ) (s : StepSample) : EuclideanVec 2 :=
  (if s.2.1 then stragglerNoiseMag θ σ s.2.2 else -stragglerNoiseMag θ σ s.2.2) • stragglerE0
/-- Step worker selection `worker t ω : Fin 2` driven by the first coin `(ω t).1`. -/
def stragglerWorker (t : ℕ) (ω : StragglerSampleSpace) : Fin 2 := if (ω t).1 then 1 else 0
/-- Combined zero-mean step perturbation `(grad_fi (worker) x - x) + noiseVec`. -/
def stragglerStepPerturbation (θ σ ζ : ℝ) (s : StepSample) : EuclideanVec 2 :=
  (if s.1 then -ζ else ζ) • stragglerE1 + stragglerNoiseVec θ σ s
/-- Unclipped stochastic gradient oracle at step `t` on sample path `ω`. -/
def stragglerOracle (θ σ ζ : ℝ) (t : ℕ) (ω : StragglerSampleSpace)
    (x : EuclideanVec 2) : EuclideanVec 2 :=
  stragglerGradFi ζ (stragglerWorker t ω) x + stragglerNoiseVec θ σ (ω t)

theorem stragglerNoiseMag_def (θ σ : ℝ) (b : Bool) :
    stragglerNoiseMag θ σ b = if b then σ * (Real.log 3) ^ θ else 0 := by rfl
theorem stragglerNoiseVec_def (θ σ : ℝ) (s : StepSample) :
    stragglerNoiseVec θ σ s =
      (if s.2.1 then stragglerNoiseMag θ σ s.2.2 else -stragglerNoiseMag θ σ s.2.2) •
        stragglerE0 := by rfl
theorem stragglerWorker_def (t : ℕ) (ω : StragglerSampleSpace) :
    stragglerWorker t ω = if (ω t).1 then 1 else 0 := by rfl
theorem stragglerOracle_def (θ σ ζ : ℝ) (t : ℕ) (ω : StragglerSampleSpace) (x : EuclideanVec 2) :
    stragglerOracle θ σ ζ t ω x =
      stragglerGradFi ζ (stragglerWorker t ω) x + stragglerNoiseVec θ σ (ω t) := by rfl

private lemma stragglerOracle_eq_add_perturbation (θ σ ζ : ℝ) (t : ℕ)
    (ω : StragglerSampleSpace) (x : EuclideanVec 2) :
    stragglerOracle θ σ ζ t ω x = x + stragglerStepPerturbation θ σ ζ (ω t) := by
  dsimp [stragglerOracle, stragglerStepPerturbation, stragglerWorker, stragglerGradFi]
  cases (ω t).1 <;> simp [sub_eq_add_neg, neg_smul, add_assoc]
private lemma stragglerNoiseMag_nonneg {θ σ : ℝ} (hσ : 0 < σ) (b : Bool) :
    0 ≤ stragglerNoiseMag θ σ b := by
  cases b <;> [simp [stragglerNoiseMag]; exact mul_nonneg hσ.le
    (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) θ)]
private lemma norm_stragglerNoiseVec {θ σ : ℝ} (hσ : 0 < σ) (s : StepSample) :
    ‖stragglerNoiseVec θ σ s‖ = stragglerNoiseMag θ σ s.2.2 := by
  dsimp [stragglerNoiseVec]; rw [norm_smul, norm_stragglerE0, mul_one, Real.norm_eq_abs]
  cases s.2.1 <;> simp [abs_of_nonneg (stragglerNoiseMag_nonneg hσ s.2.2)]
private lemma integrable_comp_eval_stepSample {F : Type*} [NormedAddCommGroup F]
    (ψ : StepSample → F) (t : ℕ) :
    Integrable (fun ω : StragglerSampleSpace ↦ ψ (ω t)) stragglerMeasure :=
  Integrable.of_bound
    ((stronglyMeasurable_stepSample ψ).comp_measurable (measurable_pi_apply t)).aestronglyMeasurable
    (∑ s : StepSample, ‖ψ s‖)
    (ae_of_all _ fun ω ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (ω t)))
private lemma integral_stragglerStepPerturbation (θ σ ζ : ℝ) :
    ∫ s, stragglerStepPerturbation θ σ ζ s ∂stepMeasure = 0 := by
  rw [integral_stepMeasure]
  have hsum : (∑ s : StepSample, stragglerStepPerturbation θ σ ζ s) = 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, stragglerStepPerturbation,
      stragglerNoiseVec]
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, ↓reduceIte,
      Bool.false_eq_true]; ring
  rw [hsum, smul_zero]

private lemma integral_orlicz_stragglerNoise {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) :
    ∫ s : StepSample,
      Real.exp ((|‖stragglerNoiseVec θ σ s‖| / σ) ^ (1 / θ)) ∂stepMeasure = 2 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have htrue : Real.exp ((|stragglerNoiseMag θ σ true| / σ) ^ (1 / θ)) = 3 := by
    rw [abs_of_nonneg (stragglerNoiseMag_nonneg (θ := θ) hσ true)]; dsimp [stragglerNoiseMag]
    rw [mul_div_cancel_left₀ _ hσ.ne', ← Real.rpow_mul hlog3.le,
      mul_one_div_cancel hθ.ne', Real.rpow_one, Real.exp_log (by norm_num)]
  have hfalse : Real.exp ((|stragglerNoiseMag θ σ false| / σ) ^ (1 / θ)) = 1 := by
    dsimp [stragglerNoiseMag]
    rw [abs_zero, zero_div, Real.zero_rpow (one_div_pos.mpr hθ).ne', Real.exp_zero]
  simp_rw [norm_stragglerNoiseVec hσ]
  rw [integral_stepMeasure, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, htrue, hfalse, smul_eq_mul]; norm_num

private lemma stronglyMeasurable_stragglerIterates_of_nonneg (D : ℕ) (θ σ ζ η c : ℝ) (hc : 0 ≤ c) :
    ∀ t : ℕ, StronglyMeasurable[stragglerFiltration t]
      (fun ω : StragglerSampleSpace ↦
        stragglerIterates D stragglerE0 η c (fun s x ↦ stragglerOracle θ σ ζ s ω x) t)
  | 0 => stronglyMeasurable_const
  | t + 1 => by
    let xF : ℕ → StragglerSampleSpace → EuclideanVec 2 := fun k ω ↦
      stragglerIterates D stragglerE0 η c (fun s x ↦ stragglerOracle θ σ ζ s ω x) k
    have ih := (stronglyMeasurable_stragglerIterates_of_nonneg D θ σ ζ η c hc t).mono
      (stragglerFiltration.mono (Nat.le_succ t))
    have hpert : ∀ {s : ℕ}, s < t + 1 → StronglyMeasurable[stragglerFiltration (t + 1)]
        (fun ω : StragglerSampleSpace ↦ stragglerStepPerturbation θ σ ζ (ω s)) := fun hs ↦
      (stronglyMeasurable_stepSample (stragglerStepPerturbation θ σ ζ)).comp_measurable
        (measurable_eval_stragglerFiltration hs)
    have horacle_t : StronglyMeasurable[stragglerFiltration (t + 1)]
        (fun ω ↦ stragglerOracle θ σ ζ t ω (xF t ω)) := by
      rw [show (fun ω ↦ stragglerOracle θ σ ζ t ω (xF t ω)) =
          fun ω ↦ xF t ω + stragglerStepPerturbation θ σ ζ (ω t) from
        funext fun ω ↦ stragglerOracle_eq_add_perturbation θ σ ζ t ω (xF t ω)]
      exact ih.add (hpert (Nat.lt_succ_self t))
    have horacle_0 : StronglyMeasurable[stragglerFiltration (t + 1)]
        (fun ω ↦ stragglerOracle θ σ ζ 0 ω stragglerE0) := by
      rw [show (fun ω ↦ stragglerOracle θ σ ζ 0 ω stragglerE0) =
          fun ω ↦ stragglerE0 + stragglerStepPerturbation θ σ ζ (ω 0) from
        funext fun ω ↦ stragglerOracle_eq_add_perturbation θ σ ζ 0 ω stragglerE0]
      exact stronglyMeasurable_const.add (hpert (Nat.zero_lt_succ t))
    have hstep_t := ih.sub (((continuous_clip hc).comp_stronglyMeasurable horacle_t).const_smul η)
    have hstep_0 := ih.sub (((continuous_clip hc).comp_stronglyMeasurable horacle_0).const_smul η)
    change StronglyMeasurable[stragglerFiltration (t + 1)] (fun ω ↦
      if D = 0 then xF t ω - η • clip c (stragglerOracle θ σ ζ t ω (xF t ω))
      else if t = 0 then stragglerE0
      else if t = D then xF t ω - η • clip c (stragglerOracle θ σ ζ 0 ω stragglerE0)
      else xF t ω - η • clip c (stragglerOracle θ σ ζ t ω (xF t ω)))
    split_ifs <;> first | exact hstep_t | exact hstep_0 | exact stronglyMeasurable_const

private lemma norm_stragglerIterates_le (D : ℕ) (θ σ ζ : ℝ) {η c : ℝ}
    (hη : 0 ≤ η) (hc : 0 ≤ c) (ω : StragglerSampleSpace) :
    ∀ t : ℕ, ‖stragglerIterates D stragglerE0 η c (fun s x ↦ stragglerOracle θ σ ζ s ω x) t‖ ≤
      1 + (t : ℝ) * (η * c)
  | 0 => by simp
  | t + 1 => by
    let x_t := stragglerIterates D stragglerE0 η c (fun s x ↦ stragglerOracle θ σ ζ s ω x) t
    have ih := norm_stragglerIterates_le D θ σ ζ hη hc ω t
    have hstep : ∀ v : EuclideanVec 2,
        ‖x_t - η • clip c v‖ ≤ 1 + ((t + 1 : ℕ) : ℝ) * (η * c) := fun v ↦ by
      have hsmul : ‖η • clip c v‖ ≤ η * c := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
        exact mul_le_mul_of_nonneg_left (norm_clip_le hc v) hη
      push_cast; linarith [norm_sub_le x_t (η • clip c v)]
    change ‖if D = 0 then x_t - η • clip c _ else if t = 0 then stragglerE0
      else if t = D then x_t - η • clip c _ else x_t - η • clip c _‖ ≤
        1 + ((t + 1 : ℕ) : ℝ) * (η * c)
    split_ifs
    · exact hstep _
    · rw [norm_stragglerE0]; linarith [show 0 ≤ ((t + 1 : ℕ) : ℝ) * (η * c) by positivity]
    all_goals exact hstep _

/-- Sample-path asynchronous schedule for `stragglerClippedASGDRun` on trajectory `ω`. -/
def stragglerPathSchedule (D : ℕ) (θ σ ζ η c : ℝ) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (ω : StragglerSampleSpace) : AsyncSchedule (EuclideanVec 2) 2 2 :=
  stragglerAsyncSchedule D stragglerE0 η c hη hc
    (fun t ↦ stragglerWorker t ω) (fun t x ↦ stragglerOracle θ σ ζ t ω x)
theorem stragglerPathSchedule_def (D : ℕ) (θ σ ζ η c : ℝ) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (ω : StragglerSampleSpace) : stragglerPathSchedule D θ σ ζ η c hη hc ω =
      stragglerAsyncSchedule D stragglerE0 η c hη hc (fun t ↦ stragglerWorker t ω)
        (fun t x ↦ stragglerOracle θ σ ζ t ω x) := by rfl

/-- **Infinite-horizon heavy-tailed straggler realization of `ClippedASGDRun`**:
on `StragglerSampleSpace = ℕ → Bool × Bool × Bool` equipped with `stragglerMeasure` and
`stragglerFiltration`, for `f(x) = 1/2 ‖x‖^2` on `EuclideanVec 2` with `n = 2`, `τ_C = 2`,
non-zero initial point `x₀ = (1, 0)`, arbitrary delay `D : ℕ`, `θ, σ > 0`, `ζ ≥ 0`, `η > 0`, and
`c > 0`, all assumptions of `ClippedASGDRun` hold simultaneously. -/
def stragglerClippedASGDRun (D : ℕ) (θ σ ζ η c : ℝ)
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hη : 0 < η) (hc : 0 < c) :
    ClippedASGDRun StragglerSampleSpace (EuclideanVec 2) 2 2 := by
  let xSeq : ℕ → StragglerSampleSpace → EuclideanVec 2 := fun t ω ↦
    stragglerIterates D stragglerE0 η c (fun s x ↦ stragglerOracle θ σ ζ s ω x) t
  let rawSeq : ℕ → StragglerSampleSpace → EuclideanVec 2 := fun t ω ↦
    stragglerOracle θ σ ζ t ω (xSeq t ω)
  let gSeq : ℕ → StragglerSampleSpace → EuclideanVec 2 := fun t ω ↦ clip c (rawSeq t ω)
  let tildeSeq : ℕ → StragglerSampleSpace → EuclideanVec 2 := fun t ω ↦
    virtualSeq stragglerE0 η (fun s ↦ gSeq s ω) t
  have hmeas_x : ∀ t, StronglyMeasurable[stragglerFiltration t] (xSeq t) :=
    stronglyMeasurable_stragglerIterates_of_nonneg D θ σ ζ η c hc.le
  have hmeas_raw : ∀ t, StronglyMeasurable[stragglerFiltration (t + 1)] (rawSeq t) := fun t ↦ by
    have hx1 := (hmeas_x t).mono (stragglerFiltration.mono (Nat.le_succ t))
    have hp1 := (stronglyMeasurable_stepSample (stragglerStepPerturbation θ σ ζ)).comp_measurable
      (measurable_eval_stragglerFiltration (Nat.lt_succ_self t))
    rw [show rawSeq t = fun ω ↦ xSeq t ω + stragglerStepPerturbation θ σ ζ (ω t) from
      funext fun ω ↦ stragglerOracle_eq_add_perturbation θ σ ζ t ω (xSeq t ω)]
    exact hx1.add hp1
  have hmeas_tilde : ∀ t, StronglyMeasurable[stragglerFiltration t] (tildeSeq t) := fun t ↦ by
    induction t with
    | zero => simpa [tildeSeq, virtualSeq_zero] using stronglyMeasurable_const
    | succ s ih =>
      have ih1 := ih.mono (stragglerFiltration.mono (Nat.le_succ s))
      have hg1 := (continuous_clip hc.le).comp_stronglyMeasurable (hmeas_raw s)
      rw [show tildeSeq (s + 1) = fun ω ↦ tildeSeq s ω - η • gSeq s ω from
        funext fun ω ↦ virtualSeq_succ _ _ _ s]
      exact ih1.sub (hg1.const_smul η)
  have hmeas_noise : ∀ t, Measurable (fun ω ↦
      ‖rawSeq t ω - stragglerGradFi ζ (stragglerWorker t ω) (xSeq t ω)‖) := fun t ↦ by
    rw [show (fun ω ↦ ‖rawSeq t ω - stragglerGradFi ζ (stragglerWorker t ω) (xSeq t ω)‖) =
        fun ω ↦ ‖stragglerNoiseVec θ σ (ω t)‖ from funext fun ω ↦ by simp [rawSeq, stragglerOracle]]
    exact (continuous_of_discreteTopology
      (f := fun s : StepSample ↦ ‖stragglerNoiseVec θ σ s‖)).measurable.comp (measurable_pi_apply t)
  have hvirt_bound : ∀ t ω, ‖tildeSeq t ω - xSeq t ω‖ ≤ η * c * (2 : ℝ) := fun t ω ↦ by
    have hg_eq : (stragglerPathSchedule D θ σ ζ η c hη.le hc.le ω).g = fun s ↦ gSeq s ω :=
      funext fun s ↦ by simp [stragglerPathSchedule, gSeq, rawSeq, xSeq]
    have hv := (stragglerPathSchedule D θ σ ζ η c hη.le hc.le ω).norm_virtualSeq_sub_le t
    rw [hg_eq] at hv
    simpa only [stragglerPathSchedule, stragglerAsyncSchedule_x₀, stragglerAsyncSchedule_η,
      stragglerAsyncSchedule_c, stragglerAsyncSchedule_x, Nat.cast_ofNat] using hv
  have hnorm_x : ∀ t ω, ‖xSeq t ω‖ ≤ 1 + (t : ℝ) * (η * c) := fun t ω ↦
    norm_stragglerIterates_le D θ σ ζ hη.le hc.le ω t
  have hnorm_tilde : ∀ t ω, ‖tildeSeq t ω‖ ≤ 1 + (t : ℝ) * (η * c) + η * c * 2 := fun t ω ↦ by
    have htri := norm_add_le (tildeSeq t ω - xSeq t ω) (xSeq t ω)
    rw [sub_add_cancel] at htri; linarith [htri, hvirt_bound t ω, hnorm_x t ω]
  have hint_grad : ∀ t, Integrable (xSeq t) stragglerMeasure := fun t ↦
    Integrable.of_bound ((hmeas_x t).mono (stragglerFiltration.le t)).aestronglyMeasurable
      (1 + (t : ℝ) * (η * c)) (ae_of_all _ (hnorm_x t))
  have hint_pert : ∀ t, Integrable
      (fun ω : StragglerSampleSpace ↦ stragglerStepPerturbation θ σ ζ (ω t)) stragglerMeasure :=
    integrable_comp_eval_stepSample (stragglerStepPerturbation θ σ ζ)
  have hint_raw : ∀ t, Integrable (rawSeq t) stragglerMeasure := fun t ↦ by
    rw [show rawSeq t = fun ω ↦ xSeq t ω + stragglerStepPerturbation θ σ ζ (ω t) from
      funext fun ω ↦ stragglerOracle_eq_add_perturbation θ σ ζ t ω (xSeq t ω)]
    exact (hint_grad t).add (hint_pert t)
  have hint_grad_sq : ∀ t, Integrable (fun ω ↦ ‖xSeq t ω‖ ^ 2) stragglerMeasure := fun t ↦
    Integrable.of_bound
      ((((hmeas_x t).mono (stragglerFiltration.le t)).norm).pow 2).aestronglyMeasurable
      ((1 + (t : ℝ) * (η * c)) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_x t ω) 2)
  have hint_f_tilde : ∀ t, Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖tildeSeq t ω‖ ^ 2) stragglerMeasure :=
    fun t ↦ Integrable.of_bound (((((hmeas_tilde t).mono (stragglerFiltration.le t)).norm).pow
        2).const_mul (1 / 2 : ℝ)).aestronglyMeasurable
      ((1 / 2 : ℝ) * (1 + (t : ℝ) * (η * c) + η * c * 2) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hnorm_tilde t ω) 2) (by positivity))
  have hcond_raw : ∀ t,
      stragglerMeasure[rawSeq t | stragglerFiltration t] =ᵐ[stragglerMeasure] xSeq t := fun t ↦ by
    rw [show rawSeq t = xSeq t + (fun ω ↦ stragglerStepPerturbation θ σ ζ (ω t)) from
      funext fun ω ↦ stragglerOracle_eq_add_perturbation θ σ ζ t ω (xSeq t ω)]
    have hadd := condExp_add (hint_grad t) (hint_pert t) (stragglerFiltration t)
    have hx_ce := condExp_of_stronglyMeasurable (stragglerFiltration.le t) (hmeas_x t) (hint_grad t)
    have hp_ce := (condExp_comp_eval_stragglerFiltration (stragglerStepPerturbation θ σ ζ) t).2
    rw [integral_stragglerStepPerturbation] at hp_ce
    filter_upwards [hadd, hp_ce] with ω ha hp
    rw [ha, Pi.add_apply, hx_ce, hp, add_zero]
  have hcond_sw : ∀ t, IsCondSubWeibull (stragglerFiltration t)
      (fun ω ↦ ‖rawSeq t ω - stragglerGradFi ζ (stragglerWorker t ω) (xSeq t ω)‖)
      stragglerMeasure θ σ := fun t ↦ by
    let ψ : StepSample → ℝ := fun s ↦ Real.exp ((|‖stragglerNoiseVec θ σ s‖| / σ) ^ (1 / θ))
    have hnoise_eq : (fun ω ↦
        Real.exp ((|‖rawSeq t ω -
          stragglerGradFi ζ (stragglerWorker t ω) (xSeq t ω)‖| / σ) ^ (1 / θ))) =
        fun ω ↦ ψ (ω t) := funext fun ω ↦ by simp [ψ, rawSeq, stragglerOracle]
    rw [isCondSubWeibull_iff]
    refine ⟨hθ, hσ, by rw [hnoise_eq]; exact integrable_comp_eval_stepSample ψ t, ?_⟩
    rw [hnoise_eq]
    have hce := (condExp_comp_eval_stragglerFiltration ψ t).2
    rw [show ∫ s, ψ s ∂stepMeasure = 2 from integral_orlicz_stragglerNoise hθ hσ] at hce
    exact hce.le
  exact ⟨⟨stragglerMeasure, stragglerFiltration, fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, fun x ↦ x,
    stragglerGradFi ζ, 1, 0, θ, σ, ζ, η, c, xSeq, tildeSeq, stragglerWorker, rawSeq, gSeq,
    isSmoothObjective_half_norm_sq, isBoundedHeterogeneity_stragglerGradFi hζ, hη, hc, by omega,
    hmeas_x, hmeas_tilde, hmeas_raw, hmeas_noise, hint_raw, hint_grad, hint_grad_sq,
    hint_f_tilde, fun _ _ ↦ rfl, fun _ _ ↦ by simp [tildeSeq, virtualSeq_succ], hvirt_bound,
    hcond_raw, hcond_sw⟩, fun _ ↦ by simp [tildeSeq, xSeq]⟩

section StragglerClippedASGDRunSimp
variable (D : ℕ) (θ σ ζ η c : ℝ) (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hη : 0 < η) (hc : 0 < c)
@[simp, grind =] theorem stragglerClippedASGDRun_μ :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).μ = stragglerMeasure := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_ℱ_apply (t : ℕ) :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).ℱ t = stragglerFiltration t := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_f_apply (x : EuclideanVec 2) :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).f x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_grad_f_apply (x : EuclideanVec 2) :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).gradF x = x := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_grad_fi_apply (i : Fin 2) (x : EuclideanVec 2) :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).gradFi i x =
      stragglerGradFi ζ i x := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_L :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).L = 1 := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_f_star :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).fStar = 0 := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_θ :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).θ = θ := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_σ :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).σ = σ := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_ζ :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).ζ = ζ := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_η :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).η = η := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_c :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).c = c := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_x (t : ℕ) (ω : StragglerSampleSpace) :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).x t ω =
      stragglerIterates D stragglerE0 η c (fun s x ↦ stragglerOracle θ σ ζ s ω x) t := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_worker (t : ℕ) (ω : StragglerSampleSpace) :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).worker t ω =
      stragglerWorker t ω := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_rawGrad (t : ℕ) (ω : StragglerSampleSpace) :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).rawGrad t ω =
      stragglerOracle θ σ ζ t ω
        (stragglerIterates D stragglerE0 η c (fun s x ↦ stragglerOracle θ σ ζ s ω x) t) := by rfl
@[simp, grind =] theorem stragglerClippedASGDRun_g (t : ℕ) (ω : StragglerSampleSpace) :
    (stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc).g t ω =
      clip c (stragglerOracle θ σ ζ t ω
        (stragglerIterates D stragglerE0 η c (fun s x ↦ stragglerOracle θ σ ζ s ω x) t)) := by rfl
end StragglerClippedASGDRunSimp

/-- Non-degenerate initialization of `stragglerClippedASGDRun`: `x 0 ω = (1, 0) ≠ 0` with initial
suboptimality gap `f (x 0 ω) - f_star = 1 / 2`. -/
theorem stragglerClippedASGDRun_initial_nondegenerate (D : ℕ) (θ σ ζ η c : ℝ)
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hη : 0 < η) (hc : 0 < c) (ω : StragglerSampleSpace) :
    let run := stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc
    run.x 0 ω ≠ 0 ∧ run.f (run.x 0 ω) - run.fStar = 1 / 2 := by
  dsimp only; simp [stragglerE0_ne_zero]

/-- At `ζ = 0`, `stragglerClippedASGDRun` satisfies `ClippedASGDRun.IsHomogeneous`. -/
theorem stragglerClippedASGDRun_isHomogeneous (D : ℕ) (θ σ η c : ℝ)
    (hθ : 0 < θ) (hσ : 0 < σ) (hη : 0 < η) (hc : 0 < c) :
    (stragglerClippedASGDRun D θ σ 0 η c hθ hσ le_rfl hη hc).IsHomogeneous := by
  rw [ClippedASGDRun.isHomogeneous_iff]
  refine ⟨by simp, fun i ↦ ?_⟩
  ext x j; fin_cases i <;> simp [stragglerGradFi]

/-- For `ζ > 0`, `stragglerClippedASGDRun` has strictly positive worker gradient heterogeneity
`‖grad_fi i x - grad_f x‖ = ζ > 0` at every point `x`. -/
theorem stragglerClippedASGDRun_heterogeneous_exact (D : ℕ) (θ σ ζ η c : ℝ)
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 < ζ) (hη : 0 < η) (hc : 0 < c)
    (i : Fin 2) (x : EuclideanVec 2) :
    let run := stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ.le hη hc
    ‖run.gradFi i x - run.gradF x‖ = ζ ∧ 0 < ‖run.gradFi i x - run.gradF x‖ := by
  dsimp only
  rw [stragglerClippedASGDRun_grad_fi_apply, stragglerClippedASGDRun_grad_f_apply,
    norm_stragglerGradFi_sub ζ hζ.le i x]
  exact ⟨rfl, hζ⟩

/-- Sharpness and non-constancy of the heavy-tailed sub-Weibull gradient noise in
`stragglerClippedASGDRun`: at every step `t`, the noise norm takes both value `0` and strictly
positive value `σ * (log 3) ^ θ > 0`, and achieves the sub-Weibull Orlicz bound `≤ 2` with exact
equality `= 2`. -/
theorem stragglerClippedASGDRun_sharp_subWeibull_noise (D : ℕ) (θ σ ζ η c : ℝ)
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hη : 0 < η) (hc : 0 < c) (t : ℕ) :
    let run := stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc
    (∃ ω₀ : StragglerSampleSpace,
      ‖run.rawGrad t ω₀ - run.gradFi (run.worker t ω₀) (run.x t ω₀)‖ = 0) ∧
      (∃ ω₁ : StragglerSampleSpace,
        ‖run.rawGrad t ω₁ - run.gradFi (run.worker t ω₁) (run.x t ω₁)‖ =
          σ * (Real.log 3) ^ θ ∧ 0 < σ * (Real.log 3) ^ θ) ∧
      (∫ ω, Real.exp
          ((|‖run.rawGrad t ω - run.gradFi (run.worker t ω) (run.x t ω)‖| / σ) ^ (1 / θ))
        ∂run.μ) = 2 := by
  intro run
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmag_pos : 0 < σ * (Real.log 3) ^ θ := mul_pos hσ (Real.rpow_pos_of_pos hlog3 θ)
  have hnoise_pt : ∀ ω : StragglerSampleSpace,
      ‖run.rawGrad t ω - run.gradFi (run.worker t ω) (run.x t ω)‖ =
        stragglerNoiseMag θ σ (ω t).2.2 := fun ω ↦ by
    simp [run, stragglerOracle, norm_stragglerNoiseVec hσ]
  refine ⟨⟨fun _ ↦ (false, false, false), by simp [hnoise_pt, stragglerNoiseMag]⟩,
    ⟨fun _ ↦ (false, true, true), ⟨by simp [hnoise_pt, stragglerNoiseMag], hmag_pos⟩⟩, ?_⟩
  let ψ : StepSample → ℝ := fun s ↦ Real.exp ((|‖stragglerNoiseVec θ σ s‖| / σ) ^ (1 / θ))
  have hfun : (fun ω : StragglerSampleSpace ↦
      Real.exp
        ((|‖run.rawGrad t ω - run.gradFi (run.worker t ω) (run.x t ω)‖| / σ) ^ (1 / θ))) =
      fun ω ↦ ψ (ω t) := funext fun ω ↦ by simp [ψ, hnoise_pt, norm_stragglerNoiseVec hσ]
  have hμ : run.μ = stragglerMeasure := by simp [run]
  rw [hμ, hfun, (condExp_comp_eval_stragglerFiltration ψ t).1]
  exact integral_orlicz_stragglerNoise hθ hσ

/-- For any positive delay `D ≥ 1`, at step `t = D` every sample path of `stragglerClippedASGDRun`
applies the stale clipped gradient `run.g 0 ω` launched `D` steps earlier at `t = 0`, while the
perturbation bound `‖run.xTilde t ω - run.x t ω‖ ≤ η * c * 2` holds uniformly in `D`. -/
theorem stragglerClippedASGDRun_stale_update_at_delay {D : ℕ} (hD : 1 ≤ D) (θ σ ζ η c : ℝ)
    (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hη : 0 < η) (hc : 0 < c)
    (ω : StragglerSampleSpace) :
    let run := stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc
    run.x (D + 1) ω = run.x D ω - η • run.g 0 ω ∧
      ∀ t, ‖run.xTilde t ω - run.x t ω‖ ≤ η * c * 2 := by
  intro run
  have hprop := (stragglerAsyncSchedule_delay_properties hD stragglerE0 hη.le hc.le
    (fun t ↦ stragglerWorker t ω) (fun t x ↦ stragglerOracle θ σ ζ t ω x)).2.1
  simp only [stragglerAsyncSchedule_x, stragglerAsyncSchedule_g, stragglerIterates_zero] at hprop
  refine ⟨by simpa [run] using hprop, fun t ↦ ?_⟩
  simpa only [run, stragglerClippedASGDRun_η, stragglerClippedASGDRun_c, Nat.cast_ofNat] using
    run.norm_x_tilde_sub_x_le t ω

attribute [nolint defsWithUnderscore] HomogeneousWorkerSchedule.activeWorkers InitialPoolSchedule.x₀
  HomogeneousWorkerSchedule.nextWorker HomogeneousWorkerSchedule.taskWorker InitialPoolSchedule.done
  InitialPoolSchedule.toAsyncSchedule InitialPoolSchedule.pendingPool InitialPoolSchedule.inFlight
  InitialPoolSchedule.taskGrad stragglerStepPerturbation stragglerClippedASGDRun stragglerFiltration
  InitialPoolSchedule.C₀ InitialPoolSchedule.g₀ stragglerAsyncSchedule InitialPoolSchedule.η
  InitialPoolSchedule.c InitialPoolSchedule.g InitialPoolSchedule.x stragglerPathSchedule
  stragglerIterates stragglerMeasure stragglerGradFi stragglerWorker stragglerOracle stepMeasure
end Papers.arxiv_2606_13287
end
