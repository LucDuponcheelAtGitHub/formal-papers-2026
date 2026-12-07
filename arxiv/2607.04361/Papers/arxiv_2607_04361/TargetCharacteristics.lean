module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04361.KernelSliceBound
public import Papers.arxiv_2607_04361.TransportSystem
import Papers.arxiv_2607_04361.L2Operators
import Papers.arxiv_2607_04361.BacksteppingKernels
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real


/-!
# Closed-Loop Boundary Residual, Shuffle-Fubini Identity, and Integral Product Rule

This module provides the boundary-residual API (`closedLoopResidual`, `closedLoopResidualOn`),
proves $L^\infty(0, \infty)$ regularity of the boundary residual along $L^2$ canonical mild
solutions inside the convergence ball, upgrades the coupling-operator shuffle-Fubini identity from
$L^\infty$ to $L^1(0, 1)$, and proves the integral product rule for kernel-product contractions
along characteristics.

## Main declarations

* `Papers.arxiv-2607.04361.closedLoopResidual`, `Papers.arxiv-2607.04361.closedLoopResidualOn`:
  the boundary residual $b(t) = K_N[u(\cdot, t)](1) - K[u(\cdot, t)](1)$ and its compact-horizon
  cutoff on $[0, \tau]$.
* `Papers.arxiv-2607.04361.memLinfIci0_closedLoopResidualOn`,
  `Papers.arxiv-2607.04361.memLinfIci0_closedLoopResidual`: membership of the boundary residual in
  $L^\infty(0, \infty)$ along $L^2$ canonical mild solutions inside the convergence ball.

## Source correspondence

Supports the mild-level backstepping target-system identity of `arXiv:2607.04361v1`:
* Section 9 (`sec:mainproof`), `eq:wbdy`–`eq:bdef` (`Trunc-Aut-14.tex:593-607`):
  `closedLoopResidual`, `closedLoopResidualOn`.
* Section 10 (`sec:L2`), `Trunc-Aut-14.tex:985-986`:
  `memLinfIci0_closedLoopResidualOn`, `memLinfIci0_closedLoopResidual`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Finset Filter
open scoped ENNReal

namespace Papers.arxiv_2607_04361

/-! ## Section 1: Closed-Loop Boundary Residual and Basic API -/

/-- Boundary actuation residual $b(t) := K_N[u(\cdot, t)](1) - K[u(\cdot, t)](1)$ arising at
$x = 1$ under the order-$N$ truncated Volterra feedback law. -/
noncomputable def closedLoopResidual (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  truncVolterraK f N (u t) 1 - volterraK f (u t) 1

/-- Compact-horizon boundary residual agreeing with `closedLoopResidual f N u` on $[0, \tau]$ and
vanishing outside $[0, \tau]$. -/
noncomputable def closedLoopResidualOn (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (τ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ∈ Set.Icc 0 τ then closedLoopResidual f N u t else 0

theorem closedLoopResidual_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (u : ℝ → ℝ → ℝ) (t : ℝ) :
    closedLoopResidual f N u t = truncVolterraK f N (u t) 1 - volterraK f (u t) 1 := by rfl

theorem closedLoopResidualOn_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (τ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    closedLoopResidualOn f N τ u t =
      if t ∈ Set.Icc 0 τ then closedLoopResidual f N u t else 0 := by rfl

theorem closedLoopResidualOn_of_mem (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    {τ : ℝ} (u : ℝ → ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    closedLoopResidualOn f N τ u t = closedLoopResidual f N u t := by
  rw [closedLoopResidualOn_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

theorem closedLoopResidualOn_of_notMem (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    {τ : ℝ} (u : ℝ → ℝ → ℝ) {t : ℝ} (ht : t ∉ Set.Icc 0 τ) :
    closedLoopResidualOn f N τ u t = 0 := by
  rw [closedLoopResidualOn_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]

/-- On $[0, \tau] \times [0, 1]$, `transportSol` driven by the cutoff boundary residual
`closedLoopResidualOn f N τ u` agrees pointwise with `transportSol` driven by
`closedLoopResidual f N u`. -/
theorem transportSol_closedLoopResidualOn_eq (w0 : ℝ → ℝ)
    (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ) {τ : ℝ} (u : ℝ → ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    transportSol w0 (closedLoopResidualOn f N τ u) t x =
      transportSol w0 (closedLoopResidual f N u) t x := by
  by_cases hxt : x + t ≤ 1
  · rw [transportSol_of_le _ _ hxt, transportSol_of_le _ _ hxt]
  · rw [transportSol_of_gt _ _ (lt_of_not_ge hxt), transportSol_of_gt _ _ (lt_of_not_ge hxt)]
    exact closedLoopResidualOn_of_mem f N u ⟨by linarith, by linarith [hx.2, ht.2]⟩

/-! ## Section 2: Boundary Residual Regularity -/

/-- Measurability of a constant-time slice of a jointly measurable function on `[0, Δ] × [0, 1]`. -/
theorem measurable_slice_Icc_of_prod {Δ : ℝ} (G : ℝ → ℝ → ℝ)
    (hG : Measurable (fun q : ℝ × ℝ ↦
      if q ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 then G q.1 q.2 else 0))
    {τ' : ℝ} (hτ' : τ' ∈ Set.Icc 0 Δ) :
    Measurable (fun y ↦ if y ∈ Set.Icc (0 : ℝ) 1 then G τ' y else 0) :=
  (show (fun y ↦ if y ∈ Set.Icc (0 : ℝ) 1 then G τ' y else 0) = fun y ↦
      if (τ', y) ∈ Set.Icc 0 Δ ×ˢ Set.Icc (0 : ℝ) 1 then G τ' y else 0 by
    ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;>
      simp only [hy, hτ', Set.mem_prod, and_self, and_false, ↓reduceIte]) ▸
    hG.comp (measurable_const.prodMk measurable_id)

/-- Reindexing a finite sum over `Finset.Icc 2 M` to `Finset.range (M - 1)`. -/
theorem sum_Icc_two_eq_range (g : ℕ → ℝ) {M : ℕ} (_hM : 2 ≤ M) :
    (∑ n ∈ Finset.Icc 2 M, g n) = ∑ k ∈ Finset.range (M - 1), g (k + 2) := by
  rw [show Finset.Icc 2 M = Finset.Ico 2 (M + 1) by ext; simp, Finset.sum_Ico_eq_sum_range,
    show M + 1 - 2 = M - 1 by omega]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 2 k]

/-- Almost every point with respect to `unitIntervalMeasure` lies in `[0, 1]`. -/
theorem ae_mem_Icc01 : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitIntervalMeasure_def]; exact self_mem_ae_restrict measurableSet_Icc

/-- Joint measurability of a parameterized set integral over measurable slices of a product set. -/
theorem measurable_setIntegral_param {α β : Type*} [MeasurableSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure β)] {S : Set (α × β)} (hS : MeasurableSet S)
    {H : α → β → ℝ} (hH : Measurable (Function.uncurry H)) :
    Measurable fun a ↦ ∫ b in {b | (a, b) ∈ S}, H a b := by
  have hEq : (fun a ↦ ∫ b in {b | (a, b) ∈ S}, H a b) =
      fun a ↦ ∫ b, S.indicator (Function.uncurry H) (a, b) := by
    ext a
    have hSa : MeasurableSet {b | (a, b) ∈ S} := hS.preimage (measurable_const.prodMk measurable_id)
    rw [← integral_indicator hSa]
    refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
    dsimp only; by_cases h : (a, b) ∈ S
    · rw [Set.indicator_of_mem (show b ∈ {b | (a, b) ∈ S} from h), Set.indicator_of_mem h,
        Function.uncurry_apply_pair]
    · rw [Set.indicator_of_notMem (show b ∉ {b | (a, b) ∈ S} from h), Set.indicator_of_notMem h]
  exact hEq ▸ (hH.indicator hS).stronglyMeasurable (β := ℝ).integral_prod_right
    (f := fun a b ↦ S.indicator (Function.uncurry H) (a, b)).measurable

/-- Measurability of a parameterized simplex integral with measurable radius and integrand. -/
theorem measurable_simplex_integral_param {α : Type*} [MeasurableSpace α] {n : ℕ}
    {r : α → ℝ} (hr : Measurable r) {H : α → (Fin n → ℝ) → ℝ}
    (hH : Measurable (Function.uncurry H)) :
    Measurable fun a ↦ ∫ η in simplex n (r a), H a η := by
  have hS1 : IsClosed {q : ℝ × (Fin n → ℝ) | ∀ i : Fin n, q.2 i ∈ Set.Icc 0 q.1} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun i ↦
      (isClosed_le continuous_const ((continuous_apply i).comp (continuous_snd (X := ℝ)))).inter
        (isClosed_le ((continuous_apply i).comp (continuous_snd (X := ℝ))) continuous_fst)
  have hS2 : IsClosed {q : ℝ × (Fin n → ℝ) | ∀ i j : Fin n, i ≤ j → q.2 j ≤ q.2 i} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_apply j).comp (continuous_snd (X := ℝ)))
        ((continuous_apply i).comp (continuous_snd (X := ℝ)))
  exact measurable_setIntegral_param (S := {q : α × (Fin n → ℝ) | q.2 ∈ simplex n (r q.1)})
    ((hS1.inter hS2).measurableSet.preimage ((hr.comp measurable_fst).prodMk measurable_snd)) hH

/-- Joint measurability of `(t, x) ↦ volterraTerm n g (v t) x` for jointly measurable `g` and
`v`. -/
theorem measurable_uncurry_volterraTerm_param {n : ℕ} {g : ℝ → (Fin n → ℝ) → ℝ}
    {v : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry g))
    (hv : Measurable (Function.uncurry v)) :
    Measurable (fun p : ℝ × ℝ ↦ volterraTerm n g (v p.1) p.2) := by
  simp_rw [volterraTerm_apply]
  exact measurable_simplex_integral_param measurable_snd
    ((hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (Finset.measurable_prod _ fun i _ ↦ hv.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd) :
          Measurable fun a : (ℝ × ℝ) × (Fin n → ℝ) ↦ (a.1.1, a.2 i))))

private lemma abs_tail_unit_le_epsN_local {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f r : ℝ} (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hr : r < 1 / controllerCK D_f rho_f) {v : ℝ → ℝ} (hv : MemL201 v) (hvr : l2Norm v ≤ r) :
    |tailVolterraK f N v 1| ≤
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r :=
  (abs_tailVolterraK_unit_le_l2Norm hf hv (hvr.trans_lt hr) hN).trans
    (monotoneOn_epsN hf.controllerDK_pos hf.controllerCK_pos
      ⟨l2Norm_nonneg v, hvr.trans_lt hr⟩ ⟨(l2Norm_nonneg v).trans hvr, hr⟩ hvr)

/-- Along any $L^2$ canonical mild solution on $[0, \tau]$ inside the radius $1 / C_K$, the
compact-horizon boundary residual belongs to $L^\infty(0, \infty)$. -/
theorem memLinfIci0_closedLoopResidualOn
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f τ r : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N) (hτ : 0 ≤ τ)
    (hr : r < 1 / controllerCK D_f rho_f) (hu : IsL2CanonicalMildSolOn f N u0 τ u)
    (hub : ∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ r) :
    MemLinfIci0 (closedLoopResidualOn f N τ u) := by
  classical
  obtain ⟨v, hv_meas, hv_ae⟩ := hu.measurable_rep
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv_l2 : ∀ t ∈ Set.Icc 0 τ, MemL201 (v t) ∧ l2Norm (v t) ≤ r := fun t ht ↦
    ⟨(memL201_def _).mpr ((hu.memL201 ht).ae_eq (hv_ae t ht)),
      (by rw [l2Norm_def, l2Norm_def, eLpNorm_congr_ae (hv_ae t ht).symm] :
        l2Norm (v t) = l2Norm (u t)).trans_le (hub t ht)⟩
  have hEq : closedLoopResidualOn f N τ u =
      fun t ↦ if t ∈ Set.Icc 0 τ then -tailVolterraK f N (v t) 1 else 0 := by
    ext t; by_cases ht : t ∈ Set.Icc 0 τ
    · rw [closedLoopResidualOn_of_mem f N u ht, closedLoopResidual_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ht h, volterraK_eq_truncVolterraK_add_tailVolterraK hN
          (summable_volterraTerm_controllerKernel_of_l2Norm_lt hf (hu.memL201 ht)
            ((hub t ht).trans_lt hr) h1), tailVolterraK_congr_ae f N (hv_ae t ht) h1]; ring
    · rw [closedLoopResidualOn_of_notMem f N u ht, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
  have htail_meas : Measurable (fun t ↦
      if t ∈ Set.Icc 0 τ then -tailVolterraK f N (v t) 1 else 0) :=
    measurable_of_tendsto_metrizable (f := fun M t ↦ if t ∈ Set.Icc 0 τ then
        -∑ k ∈ Finset.range M, volterraTerm (N + 1 + k) (controllerKernel f (N + 1 + k)) (v t) 1
      else 0) (fun M ↦ Measurable.ite measurableSet_Icc (Finset.measurable_sum _ fun k _ ↦
        (measurable_uncurry_volterraTerm_param (measurable_controllerKernel hf _) hv_meas).comp
          (measurable_id.prodMk measurable_const)).neg measurable_const) (by
      rw [tendsto_pi_nhds]; intro t; by_cases ht : t ∈ Set.Icc 0 τ
      · simp only [ht, ↓reduceIte, tailVolterraK_def]
        exact (((summable_volterraTerm_controllerKernel_of_l2Norm_lt hf (hv_l2 t ht).1
          ((hv_l2 t ht).2.trans_lt hr) h1).comp_injective (add_left_injective (N - 1))).congr
            fun k ↦ congrArg (fun m ↦ volterraTerm m (controllerKernel f m) (v t) 1)
              (by dsimp only [Function.comp_apply]; omega)).hasSum.tendsto_sum_nat.neg
      · simp only [ht, ↓reduceIte]; exact tendsto_const_nhds)
  rw [memLinfIci0_def]; refine memLp_top_of_bound (hEq ▸ htail_meas).aestronglyMeasurable
    (epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r) ?_
  rw [ae_restrict_iff' measurableSet_Ici]; refine Eventually.of_forall fun t _ ↦ ?_
  rw [Real.norm_eq_abs, hEq]; by_cases ht : t ∈ Set.Icc 0 τ
  · simp only [ht, ↓reduceIte, abs_neg]
    exact abs_tail_unit_le_epsN_local hf hN hr (hv_l2 t ht).1 (hv_l2 t ht).2
  · simp only [ht, ↓reduceIte, abs_zero]
    exact (abs_nonneg _).trans
      (abs_tail_unit_le_epsN_local hf hN hr (hv_l2 0 ⟨le_rfl, hτ⟩).1 (hv_l2 0 ⟨le_rfl, hτ⟩).2)

/-- Along any global $L^2$ canonical mild solution on $[0, \infty)$ inside the radius $1 / C_K$,
the boundary residual belongs to $L^\infty(0, \infty)$. -/
theorem memLinfIci0_closedLoopResidual
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr : r < 1 / controllerCK D_f rho_f) (hu : IsL2CanonicalMildSol f N u0 u)
    (hub : ∀ t : ℝ, 0 ≤ t → l2Norm (u t) ≤ r) :
    MemLinfIci0 (closedLoopResidual f N u) := by
  rw [isL2CanonicalMildSol_iff] at hu
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have haesm : AEStronglyMeasurable (closedLoopResidual f N u) (volume.restrict (Set.Ici 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun K : ℕ ↦ closedLoopResidualOn f N (K : ℝ) u)
      (fun K ↦ (memLinfIci0_def _ |>.mp (memLinfIci0_closedLoopResidualOn hf hN
        (Nat.cast_nonneg K) hr (hu K (Nat.cast_nonneg K))
        (fun t ht ↦ hub t ht.1))).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ici]
    exact Eventually.of_forall fun t ht ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil t)
      fun K hK ↦ closedLoopResidualOn_of_mem f N u ⟨ht, (Nat.le_ceil t).trans (Nat.cast_le.mpr hK)⟩
  rw [memLinfIci0_def]
  refine memLp_top_of_bound haesm (epsN (controllerDK D_f) (controllerCK D_f rho_f)
    controllerUpsilonK N r) ?_
  rw [ae_restrict_iff' measurableSet_Ici]; refine Eventually.of_forall fun t ht ↦ ?_
  rw [Real.norm_eq_abs, closedLoopResidual_def]
  have hu_t := (hu t ht).memL201 ⟨ht, le_rfl⟩
  rw [volterraK_eq_truncVolterraK_add_tailVolterraK hN
    (summable_volterraTerm_controllerKernel_of_l2Norm_lt hf hu_t ((hub t ht).trans_lt hr) h1),
    sub_add_cancel_left, abs_neg]
  exact abs_tail_unit_le_epsN_local hf hN hr hu_t (hub t ht)

/-! ## Section 3: Shuffle-Fubini Upgrade to $L^1(0, 1)$ and Integral Product Rule -/

/-- Measurability of a parameterized integral over `[lo a, hi a]`. -/
theorem measurable_setIntegral_Icc_local {α : Type*} [MeasurableSpace α]
    {lo hi : α → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    {F : α → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable fun a ↦ ∫ s in Set.Icc (lo a) (hi a), F a s :=
  measurable_setIntegral_param (S := {q : α × ℝ | lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1})
    ((measurableSet_le (hlo.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hhi.comp measurable_fst))) hF

/-- A measurable function uniformly bounded on `[a, b]` is integrable on `[a, b]`. -/
theorem integrable_Icc_of_meas_bd {a b M : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ τ ∈ Set.Icc a b, |g τ| ≤ M) : IntegrableOn g (Set.Icc a b) volume :=
  Measure.integrableOn_of_bounded isCompact_Icc.measure_lt_top.ne hg.aestronglyMeasurable
    (M := M) (by rw [ae_restrict_iff' measurableSet_Icc]
                 exact Eventually.of_forall fun τ hτ ↦ (Real.norm_eq_abs _).trans_le (hb τ hτ))

/-- Interval additivity of the Bochner set integral on `[a, b]` and `[b, c]`. -/
theorem integral_Icc_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Icc a c) volume) :
    (∫ s in Set.Icc a c, g s) = (∫ s in Set.Icc a b, g s) + ∫ s in Set.Icc b c, g s := by
  rw [← restrict_Ico_eq_restrict_Icc (a := a) (b := b), show Set.Icc a c = Set.Ico a b ∪
      Set.Icc b c by ext s; exact ⟨fun hs ↦ (lt_or_ge s b).imp (⟨hs.1, ·⟩) (⟨·, hs.2⟩),
    fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.le.trans hbc⟩) (fun h ↦ ⟨hab.trans h.1, h.2⟩)⟩]
  exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1) measurableSet_Icc
    (hg.mono_set fun _ h ↦ ⟨h.1, h.2.le.trans hbc⟩) (hg.mono_set (Set.Icc_subset_Icc_left hab))

private lemma shuffleLeft_measurable_param {n p j : ℕ} (hjn : p ≤ n) (S : Finset (Fin n))
    (hSc : S.card = p - 1 - j) :
    Measurable (fun q : (Fin n → ℝ) × ℝ ↦ shuffleLeft hjn S hSc q.2 q.1) := by
  refine Measurable.of_eval fun i ↦ ?_; by_cases hi1 : i.1 < j
  · simp only [shuffleLeft_of_lt _ _ _ _ _ hi1]; exact (measurable_pi_apply _).comp measurable_fst
  · by_cases hi2 : i.1 = j
    · simp only [shuffleLeft_of_eq _ _ _ _ _ hi2]; exact measurable_snd
    · simp only [shuffleLeft_of_gt _ _ _ _ _ (show j < i.1 by omega)]
      exact (measurable_pi_apply _).comp measurable_fst

/-- Integrability and $L^1$ bound for multiplying an integrable function on $T_n(x)$ by a
bounded measurable kernel. -/
theorem abs_integral_mul_simplex_le {n : ℕ} {x M : ℝ} {k G : (Fin n → ℝ) → ℝ}
    (hkM : Measurable k) (_hM0 : 0 ≤ M) (hkB : ∀ η ∈ simplex n x, |k η| ≤ M)
    (hG : IntegrableOn G (simplex n x) volume) :
    IntegrableOn (fun η ↦ k η * G η) (simplex n x) volume ∧
      |∫ η in simplex n x, k η * G η| ≤ M * simplexL1Norm n x G := by
  have hG' : Integrable G (simplexMeasure n x) := by rwa [simplexMeasure_def]
  have hmem : ∀ᵐ η ∂simplexMeasure n x, η ∈ simplex n x := by
    rw [simplexMeasure_def]; exact self_mem_ae_restrict (measurableSet_simplex n x)
  have hint : Integrable (fun η ↦ k η * G η) (simplexMeasure n x) :=
    Integrable.mono' (hG'.abs.const_mul M) (hkM.aestronglyMeasurable.mul hG'.aestronglyMeasurable)
      (by filter_upwards [hmem] with η hη
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hkB η hη) (abs_nonneg _))
  refine ⟨by rwa [IntegrableOn, ← simplexMeasure_def], abs_integral_le_integral_abs.trans ?_⟩
  rw [← simplexMeasure_def]
  refine (integral_mono_ae hint.abs (hG'.abs.const_mul M) ?_).trans_eq ?_
  · filter_upwards [hmem] with η hη
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hkB η hη) (abs_nonneg _)
  · rw [integral_const_mul, simplexMeasure_def, simplexL1Norm_eq_integral hG]

/-- Absolute value preserves $L^2(0, 1)$ membership and norm. -/
theorem memL201_abs_local {u : ℝ → ℝ} (hu : MemL201 u) :
    MemL201 (fun s ↦ |u s|) ∧ l2Norm (fun s ↦ |u s|) = l2Norm u := by
  have hmem : MemL201 (fun s ↦ |u s|) :=
    (memL201_def _).mpr (((memL201_def _).mp hu).norm.ae_eq (Eventually.of_forall fun _ ↦
      Real.norm_eq_abs _))
  exact ⟨hmem, by rw [l2Norm_def, l2Norm_def]; exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    ((memL201_def _).mp hmem).aestronglyMeasurable ((memL201_def _).mp hu).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs]))⟩

/-- Integral of $|v|^{\otimes n}$ over $T_n(y)$ is bounded by $\|v\|_{L^2(0,1)}^n / n!$. -/
theorem integral_tensorProd_abs_le {n : ℕ} {y r : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {v : ℝ → ℝ} (hv : MemL201 v) (hvr : l2Norm v ≤ r) :
    (∫ η in simplex n y, tensorProd n (fun s ↦ |v s|) η) ≤ r ^ n / (n.factorial : ℝ) := by
  obtain ⟨hv_abs, hnorm⟩ := memL201_abs_local hv
  rw [show (∫ η in simplex n y, tensorProd n (fun s ↦ |v s|) η) =
      simplexL1Norm n y (tensorProd n (fun s ↦ |v s|)) by
    rw [simplexL1Norm_eq_integral
      (integrableOn_tensorProd_simplex (memL101_of_memL201 hv_abs) hy)]
    exact setIntegral_congr_fun (measurableSet_simplex n y) fun η _ ↦ by
      rw [tensorProd_apply]; exact (abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)).symm]
  exact (simplexL1Norm_tensorProd_le_l2Norm hv_abs hy).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (l2Norm_nonneg _) (hnorm ▸ hvr) n)
      (Nat.cast_nonneg _))

/-- Measurability and uniform bound for a fixed-time slice of `couplingOp n m k g`. -/
theorem couplingOp_slice_measurable_and_bdd {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n - 1)
    {k : ℝ → (Fin (n - m + 1) → ℝ) → ℝ} {g : ℝ → (Fin m → ℝ) → ℝ}
    (hkM : Measurable (Function.uncurry k)) (hgM : Measurable (Function.uncurry g))
    {Mk Mg : ℝ} (hMk : 0 ≤ Mk) (hMg : 0 ≤ Mg)
    (hk : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ simplex (n - m + 1) z, |k z η| ≤ Mk)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ζ ∈ simplex m s, |g s ζ| ≤ Mg)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (couplingOp n m k g y) ∧
      ∃ Mcop ≥ 0, ∀ ξ ∈ simplex n y, |couplingOp n m k g y ξ| ≤ Mcop := by
  let p := n - m + 1
  have hEq : couplingOp n m k g y = fun ξ ↦ ∑ j : Fin p, ∑ S ∈ shuffles n p j.1,
      if hSm : S ∈ shuffles n p j.1 then
        ∫ s in Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1),
          k y (shuffleLeft (by omega) S (mem_shuffles_iff.mp hSm).2 s ξ) *
            g s (shuffleRight (tailFin n j.1 \ S)
              (card_tailFin_sdiff (by omega) (by omega) j.2 hSm) ξ) else 0 := by
    ext ξ; rw [couplingOp_def]; simp [hm, hmn, p]
  refine ⟨hEq ▸ Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun S _ ↦ ?_,
    (p : ℝ) * ((Nat.choose n m : ℝ) * (Mk * Mg)), by positivity, fun ξ hξ ↦ ?_⟩
  · by_cases hSm : S ∈ shuffles n p j.1
    · simp only [hSm, ↓reduceDIte]
      refine measurable_setIntegral_Icc_local (measurable_pi_apply _) (by
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hpos
        · simp only [hj0, prevCoord_zero]; exact measurable_const
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hpos
          simp only [hr, prevCoord_succ y _ (by omega : r < n)]; exact measurable_pi_apply _)
        ((hkM.comp (measurable_const.prodMk (shuffleLeft_measurable_param (by omega) S
          (mem_shuffles_iff.mp hSm).2))).mul (hgM.comp (measurable_snd.prodMk
          (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst))))
    · simp only [hSm, ↓reduceDIte]; exact measurable_const
  · rw [congr_fun hEq ξ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin p ↦
        (Nat.choose n m : ℝ) * (Mk * Mg)) fun j _ ↦ ?_).trans_eq (by simp [p]))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ Mk * Mg) fun S hSm ↦ ?_).trans ?_)
    · simp only [hSm, ↓reduceDIte]
      have hbdF : ∀ s ∈ Set.Icc (ξ ⟨j.1, by omega⟩) (prevCoord y ξ j.1),
          |k y (shuffleLeft (by omega) S (mem_shuffles_iff.mp hSm).2 s ξ) *
            g s (shuffleRight (tailFin n j.1 \ S)
              (card_tailFin_sdiff (by omega) (by omega) j.2 hSm) ξ)| ≤ Mk * Mg := fun s hs ↦
        (abs_mul _ _).trans_le (mul_le_mul (hk y hy _ (shuffleLeft_mem_simplex (p := p) (m := m)
          (by omega) (by omega) j.2 hSm hξ hs))
          (hg s ⟨(hξ.1 _).1.trans hs.1, (hs.2.trans (prevCoord_le hξ j.1)).trans hy.2⟩ _
            (shuffleRight_mem_simplex (p := p) (m := m) (by omega) (by omega) j.2 hSm hξ hs))
          (abs_nonneg _) hMk)
      refine (abs_integral_le_integral_abs.trans ((setIntegral_mono_on (integrable_Icc_of_meas_bd
        ((hkM.comp (measurable_const.prodMk ((shuffleLeft_measurable_param (by omega) S
          (mem_shuffles_iff.mp hSm).2).comp (measurable_const.prodMk measurable_id)))).mul
          (hgM.comp (measurable_id.prodMk measurable_const))) hbdF).abs
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc hbdF).trans
        ?_))
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (coord_le_prevCoord hξ (by omega)))]
      exact mul_le_of_le_one_left (mul_nonneg hMk hMg)
        (by linarith [prevCoord_le hξ j.1, (hξ.1 ⟨j.1, by omega⟩).1, hy.2])
    · simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_shuffles_le (by omega) (by omega) j.2)) (mul_nonneg hMk hMg)

private def cutoffVal (v : ℝ → ℝ) (M : ℕ) (s : ℝ) : ℝ := max (-(M : ℝ)) (min (M : ℝ) (v s))

private lemma abs_cutoffVal_le_abs (v : ℝ → ℝ) (M : ℕ) (s : ℝ) : |cutoffVal v M s| ≤ |v s| := by
  dsimp only [cutoffVal]; rw [abs_le]
  exact ⟨le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans (Nat.cast_nonneg M))
    (neg_abs_le _)), max_le ((neg_nonpos.mpr (Nat.cast_nonneg M)).trans (abs_nonneg _))
    ((min_le_right _ _).trans (le_abs_self _))⟩

private lemma tendsto_cutoffVal (v : ℝ → ℝ) (s : ℝ) :
    Tendsto (fun M : ℕ ↦ cutoffVal v M s) Filter.atTop (nhds (v s)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |v s|) fun M hM ↦ ?_
  rcases abs_le.mp ((Nat.le_ceil |v s|).trans (Nat.cast_le.mpr hM)) with ⟨hlo, hhi⟩
  dsimp only [cutoffVal]; rw [min_eq_right hhi, max_eq_right hlo]

/-- Integrability of the product $\prod_{i \ne j} v(\eta_i)$ over $T_n(y)$ for $v \in L^1(0,1)$. -/
theorem integrableOn_prod_erase_simplex {n : ℕ} (j : Fin n) {v : ℝ → ℝ}
    (hvL1 : MemL101 v) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun η : Fin n → ℝ ↦ ∏ i ∈ Finset.univ.erase j, v (η i))
      (simplex n y) volume := by
  let g : Fin n → ℝ → ℝ := fun i ↦ if i = j then fun _ ↦ 1 else v
  refine ((integrableOn_prod_cube (g := g) fun i ↦ by
    dsimp only [g]; split_ifs
    · exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    · exact IntegrableOn.mono_set (memLp_one_iff_integrable.mp hvL1)
        (Set.Icc_subset_Icc_right hy.2)).mono_set (simplex_subset_cube n y)).congr_fun
    (fun η _ ↦ by
      dsimp only; rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (η i)) (Finset.mem_univ j)]
      simp only [g, ↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi])
    (measurableSet_simplex n y)

/-- Shuffle-Fubini identity for `couplingOp` tested against $v^{\otimes n}$ with
$v \in L^1(0,1)$. -/
theorem integral_couplingOp_mul_tensorProd_memL101 {n m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n - 1) {k : ℝ → (Fin (n - m + 1) → ℝ) → ℝ} {g : ℝ → (Fin m → ℝ) → ℝ}
    (hkM : Measurable (Function.uncurry k)) (hgM : Measurable (Function.uncurry g))
    (hkB : ∃ Mk ≥ 0, ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ simplex (n - m + 1) z, |k z η| ≤ Mk)
    (hgB : ∃ Mg ≥ 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ζ ∈ simplex m s, |g s ζ| ≤ Mg)
    {v : ℝ → ℝ} (hvM : Measurable v) (hvL1 : MemL101 v) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ξ in simplex n y, couplingOp n m k g y ξ * tensorProd n v ξ) =
      ∑ j : Fin (n - m + 1), ∫ η in simplex (n - m + 1) y,
        k y η * (∏ i ∈ Finset.univ.erase j, v (η i)) *
          (∫ ζ in simplex m (η j), g (η j) ζ * tensorProd m v ζ) := by
  obtain ⟨Mk, hMk, hkbd⟩ := hkB; obtain ⟨Mg, hMg, hgbd⟩ := hgB
  obtain ⟨hcop_meas, Mcop, hMcop, hcop_bd⟩ :=
    couplingOp_slice_measurable_and_bdd hm hmn hkM hgM hMk hMg hkbd hgbd hy
  have hv_abs : MemL101 (fun s ↦ |v s|) :=
    (memL101_def _).mpr (hvL1.norm.ae_eq (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))
  have hcut_m : ∀ M : ℕ, Measurable (cutoffVal v M) := fun _ ↦
    measurable_const.max (measurable_const.min hvM)
  have hcut_bd : ∀ M : ℕ, ∀ s, |cutoffVal v M s| ≤ (M : ℝ) := fun M s ↦ by
    dsimp only [cutoffVal]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have hcut_l1 : ∀ M : ℕ, MemL101 (cutoffVal v M) := fun M ↦ (memL101_def _).mpr
    ((memLp_top_of_bound (hcut_m M).aestronglyMeasurable M (Eventually.of_forall fun s ↦
      (Real.norm_eq_abs _).trans_le (hcut_bd M s))).mono_exponent le_top)
  let p := n - m + 1
  have hLHS : Tendsto
      (fun M : ℕ ↦ ∫ ξ in simplex n y, couplingOp n m k g y ξ * tensorProd n (cutoffVal v M) ξ)
      Filter.atTop (nhds (∫ ξ in simplex n y, couplingOp n m k g y ξ * tensorProd n v ξ)) :=
    tendsto_integral_of_dominated_convergence (fun ξ ↦ Mcop * tensorProd n (fun s ↦ |v s|) ξ)
      (fun M ↦ (hcop_meas.mul (Finset.measurable_prod _ fun i _ ↦
        (hcut_m M).comp (measurable_pi_apply i))).aestronglyMeasurable)
      ((integrableOn_tensorProd_simplex hv_abs hy).const_mul Mcop) (fun M ↦ by
        rw [ae_restrict_iff' (measurableSet_simplex n y)]
        exact Eventually.of_forall fun ξ hξ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_tensorProd, tensorProd_apply]
          exact mul_le_mul (hcop_bd ξ hξ) (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            fun i _ ↦ abs_cutoffVal_le_abs v M (ξ i))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMcop)
      (Eventually.of_forall fun ξ ↦ Tendsto.const_mul _ (by
        simp_rw [tensorProd_apply]
        exact tendsto_finsetProd Finset.univ fun i _ ↦ tendsto_cutoffVal v (ξ i)))
  have hIn_tend : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → Tendsto
      (fun M : ℕ ↦ volterraTerm m g (cutoffVal v M) s)
      Filter.atTop (nhds (volterraTerm m g v s)) := fun {s} hs ↦ by
    simp_rw [volterraTerm_apply]
    refine tendsto_integral_of_dominated_convergence (fun ζ ↦ Mg * tensorProd m (fun r ↦ |v r|) ζ)
      (fun M ↦ ((hgM.comp (measurable_const.prodMk measurable_id)).mul (Finset.measurable_prod _
        fun r _ ↦ (hcut_m M).comp (measurable_pi_apply r))).aestronglyMeasurable)
      ((integrableOn_tensorProd_simplex hv_abs hs).const_mul Mg) (fun M ↦ by
        rw [ae_restrict_iff' (measurableSet_simplex m s)]
        exact Eventually.of_forall fun ζ hζ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_tensorProd, tensorProd_apply]
          exact mul_le_mul (hgbd s hs ζ hζ) (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            fun r _ ↦ abs_cutoffVal_le_abs v M (ζ r))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMg)
      (Eventually.of_forall fun ζ ↦ Tendsto.const_mul _ (by
        simp_rw [tensorProd_apply]
        exact tendsto_finsetProd Finset.univ fun r _ ↦ tendsto_cutoffVal v (ζ r)))
  let C_in : ℝ := Mg * (l1Norm (fun s ↦ |v s|) ^ m / (m.factorial : ℝ))
  have hIn_bd : ∀ (M : ℕ) {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      |volterraTerm m g (cutoffVal v M) s| ≤ C_in := fun M s hs ↦ by
    rw [volterraTerm_apply]
    have htp_c := integrableOn_tensorProd_simplex (n := m) (hcut_l1 M) hs
    have htp_a := integrableOn_tensorProd_simplex (n := m) hv_abs hs
    refine (abs_integral_mul_simplex_le (hgM.comp (measurable_const.prodMk measurable_id))
      hMg (hgbd s hs) htp_c).2.trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (simplexL1Norm_tensorProd_le_l1Norm hv_abs hs)) hMg)
    rw [simplexL1Norm_eq_integral htp_c, simplexL1Norm_eq_integral htp_a]
    exact setIntegral_mono_on htp_c.abs htp_a.abs (measurableSet_simplex m s) fun ζ _ ↦ by
      rw [abs_tensorProd, abs_tensorProd]; exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        fun r _ ↦ (abs_cutoffVal_le_abs v M (ζ r)).trans_eq (abs_abs _).symm
  have hRHS := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
    tendsto_integral_of_dominated_convergence
      (fun η ↦ (Mk * C_in) * ∏ i ∈ Finset.univ.erase j, |v (η i)|)
      (fun M ↦ ((hkM.comp (measurable_const.prodMk measurable_id)).mul
        (Finset.measurable_prod _ fun i _ ↦ (hcut_m M).comp (measurable_pi_apply i))).mul
        ((measurable_volterraTerm hgM (hcut_m M)).comp
          (measurable_pi_apply j)) |>.aestronglyMeasurable)
      ((integrableOn_prod_erase_simplex j hv_abs hy).const_mul (Mk * C_in)) (fun M ↦ by
        rw [ae_restrict_iff' (measurableSet_simplex p y)]; refine Eventually.of_forall fun η hη ↦ ?_
        rw [Real.norm_eq_abs]; dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
        rw [abs_mul, abs_mul, Finset.abs_prod]
        exact (mul_le_mul (mul_le_mul (hkbd y hy η hη) (Finset.prod_le_prod₀
            (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_cutoffVal_le_abs v M (η i))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMk)
          (hIn_bd M ⟨(hη.1 j).1, (hη.1 j).2.trans hy.2⟩) (abs_nonneg _)
          (mul_nonneg hMk (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))).trans_eq (by ring)) (by
        rw [ae_restrict_iff' (measurableSet_simplex p y)]; exact Eventually.of_forall fun η hη ↦
          (tendsto_const_nhds.mul (tendsto_finsetProd (Finset.univ.erase j) fun i _ ↦
            tendsto_cutoffVal v (η i))).mul (hIn_tend ⟨(hη.1 j).1, (hη.1 j).2.trans hy.2⟩))
  simpa only [volterraTerm_apply, Function.comp_apply, Function.uncurry_apply_pair, id_eq, p]
    using tendsto_nhds_unique (hLHS.congr fun M ↦ by
      simpa [volterraTerm_apply, p] using integral_couplingOp_mul_tensorProd hm hmn hkM hgM
        ⟨Mk, hMk, hkbd⟩ ⟨Mg, hMg, hgbd⟩ (hcut_m M) hy ⟨M, Nat.cast_nonneg M, fun s _ ↦ hcut_bd M s⟩)
      hRHS

/-- Fubini theorem for fibered sets $S = \{(a, b) : a \in A, b \in B(a)\}$. -/
theorem fiber_fubini_local {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    (A : Set α) (B : α → Set β) (hA : MeasurableSet A) (hB : ∀ a, MeasurableSet (B a))
    {S : Set (α × β)} (hS_eq : S = {p : α × β | p.1 ∈ A ∧ p.2 ∈ B p.1})
    (hS : MeasurableSet S) {F : α × β → ℝ} (hF : IntegrableOn F S volume) :
    (∫ p in S, F p) = ∫ a in A, ∫ b in B a, F (a, b) := by
  have hprod : Integrable (S.indicator F) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hS).mpr hF
  have hslice : (fun a ↦ ∫ b, S.indicator F (a, b)) =
      A.indicator (fun a ↦ ∫ b in B a, F (a, b)) := by
    ext a; by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha, ← integral_indicator (hB a)]
      exact integral_congr_ae (Eventually.of_forall fun b ↦ by
        dsimp only; by_cases hb : b ∈ B a
        · rw [Set.indicator_of_mem (show (a, b) ∈ S by rw [hS_eq]; exact ⟨ha, hb⟩),
            Set.indicator_of_mem hb]
        · rw [Set.indicator_of_notMem (fun h ↦ hb (by rw [hS_eq] at h; exact h.2)),
            Set.indicator_of_notMem hb])
    · rw [Set.indicator_of_notMem ha, show (fun b ↦ S.indicator F (a, b)) = fun _ ↦ 0 from
        funext fun _ ↦ Set.indicator_of_notMem (fun h : (a, _) ∈ S ↦ ha (hS_eq ▸ h).1) _,
        integral_zero]
  rw [← integral_indicator hS, Measure.volume_eq_prod, integral_prod _ hprod,
    ← integral_indicator hA]; exact congrArg (fun g ↦ ∫ a, g a) hslice

private lemma integral_Icc_abs_le_local {σ_star M : ℝ} (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ τ ∈ Set.Icc 0 σ_star, |g τ| ≤ M)
    {σ : ℝ} (hσ : σ ∈ Set.Icc 0 σ_star) :
    |∫ τ in Set.Icc 0 σ, g τ| ≤ M * σ_star := by
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
    (integrable_Icc_of_meas_bd hg_meas (M := M) fun τ hτ ↦ hg_bd τ ⟨hτ.1, hτ.2.trans hσ.2⟩).abs
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
    fun τ hτ ↦ hg_bd τ ⟨hτ.1, hτ.2.trans hσ.2⟩).trans ?_)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hσ.1, mul_comm]; exact mul_le_mul_of_nonneg_left hσ.2 hM

private theorem integral_prod_rule_two {σ_star P0 Q0 : ℝ} (hσ : 0 ≤ σ_star)
    {P Q dp dq : ℝ → ℝ} (hdp_meas : Measurable dp) (hdq_meas : Measurable dq)
    {Mp Mq : ℝ} (hMp : 0 ≤ Mp) (hMq : 0 ≤ Mq)
    (hdp_bd : ∀ τ ∈ Set.Icc 0 σ_star, |dp τ| ≤ Mp)
    (hdq_bd : ∀ τ ∈ Set.Icc 0 σ_star, |dq τ| ≤ Mq)
    (hP : ∀ σ ∈ Set.Icc 0 σ_star, P σ = P0 + ∫ τ in Set.Icc 0 σ, dp τ)
    (hQ : ∀ σ ∈ Set.Icc 0 σ_star, Q σ = Q0 + ∫ τ in Set.Icc 0 σ, dq τ) :
    P σ_star * Q σ_star - P0 * Q0 =
      ∫ τ in Set.Icc 0 σ_star, (dp τ * Q τ + P τ * dq τ) := by
  let Ip : ℝ → ℝ := fun τ ↦ ∫ s in Set.Icc 0 τ, dp s
  let Iq : ℝ → ℝ := fun τ ↦ ∫ s in Set.Icc 0 τ, dq s
  have hdp_int := integrable_Icc_of_meas_bd hdp_meas hdp_bd
  have hdq_int := integrable_Icc_of_meas_bd hdq_meas hdq_bd
  have hpIq_int : IntegrableOn (fun τ ↦ dp τ * Iq τ) (Set.Icc 0 σ_star) volume :=
    integrable_Icc_of_meas_bd (hdp_meas.mul (measurable_setIntegral_Icc_local measurable_const
      measurable_id (F := fun _ s ↦ dq s) (hdq_meas.comp measurable_snd))) fun τ hτ ↦
      (abs_mul _ _).trans_le (mul_le_mul (hdp_bd τ hτ)
        (integral_Icc_abs_le_local hMq hdq_meas hdq_bd hτ) (abs_nonneg _) hMp)
  have hIpq_int : IntegrableOn (fun τ ↦ Ip τ * dq τ) (Set.Icc 0 σ_star) volume :=
    integrable_Icc_of_meas_bd ((measurable_setIntegral_Icc_local measurable_const measurable_id
      (F := fun _ s ↦ dp s) (hdp_meas.comp measurable_snd)).mul hdq_meas) fun τ hτ ↦
      (abs_mul _ _).trans_le (mul_le_mul (integral_Icc_abs_le_local hMp hdp_meas hdp_bd hτ)
        (hdq_bd τ hτ) (abs_nonneg _) (mul_nonneg hMp hσ))
  let S : Set (ℝ × ℝ) := Set.Icc 0 σ_star ×ˢ Set.Icc 0 σ_star
  let S₁ : Set (ℝ × ℝ) := {z ∈ S | z.2 ≤ z.1}; let S₂ : Set (ℝ × ℝ) := {z ∈ S | z.1 < z.2}
  let S₂' : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ∈ Set.Icc 0 σ_star ∧ w.2 ∈ Set.Ico 0 w.1}
  have hS_m : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hS₂'_m : MeasurableSet S₂' := (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))
  have hH_int : IntegrableOn (fun z : ℝ × ℝ ↦ dp z.1 * dq z.2) S volume :=
    Measure.integrableOn_of_bounded (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
      ((hdp_meas.comp measurable_fst).mul (hdq_meas.comp measurable_snd)).aestronglyMeasurable
      (M := Mp * Mq) (by rw [ae_restrict_iff' hS_m]; exact Eventually.of_forall fun z hz ↦
        (Real.norm_eq_abs _).trans_le ((abs_mul _ _).trans_le
          (mul_le_mul (hdp_bd z.1 hz.1) (hdq_bd z.2 hz.2) (abs_nonneg _) hMp)))
  have hprod_eq : (∫ z in S, dp z.1 * dq z.2) = Ip σ_star * Iq σ_star := by
    rw [fiber_fubini_local (Set.Icc 0 σ_star) (fun _ ↦ Set.Icc 0 σ_star) measurableSet_Icc
      (fun _ ↦ measurableSet_Icc) (by ext; rfl) hS_m hH_int]
    simp_rw [integral_const_mul, integral_mul_const]; rfl
  have hsplit : (∫ z in S, dp z.1 * dq z.2) =
      (∫ z in S₁, dp z.1 * dq z.2) + ∫ z in S₂, dp z.1 * dq z.2 := by
    rw [show S = S₁ ∪ S₂ by ext z; exact ⟨fun hz ↦ (le_or_gt z.2 z.1).imp (⟨hz, ·⟩) (⟨hz, ·⟩),
      fun h ↦ h.elim And.left And.left⟩]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2)
      (hS_m.inter (measurableSet_lt measurable_fst measurable_snd))
      (hH_int.mono_set fun _ h ↦ h.1) (hH_int.mono_set fun _ h ↦ h.1)
  have hI₁ : (∫ z in S₁, dp z.1 * dq z.2) = ∫ τ₁ in Set.Icc 0 σ_star, dp τ₁ * Iq τ₁ := by
    rw [fiber_fubini_local (S := S₁) (Set.Icc 0 σ_star) (fun τ₁ ↦ Set.Icc 0 τ₁) measurableSet_Icc
      (fun _ ↦ measurableSet_Icc) (by
        ext z; simp only [S₁, S, Set.mem_prod, Set.mem_Icc]
        exact ⟨fun ⟨⟨h1, h2⟩, hle⟩ ↦ ⟨h1, h2.1, hle⟩,
          fun ⟨h1, h20, hle⟩ ↦ ⟨⟨h1, h20, hle.trans h1.2⟩, hle⟩⟩)
      (hS_m.inter (measurableSet_le measurable_snd measurable_fst)) (hH_int.mono_set fun _ h ↦ h.1)]
    exact setIntegral_congr_fun measurableSet_Icc fun τ₁ _ ↦ integral_const_mul (dp τ₁) dq
  have hI₂ : (∫ z in S₂, dp z.1 * dq z.2) = ∫ τ₂ in Set.Icc 0 σ_star, Ip τ₂ * dq τ₂ := by
    have hH'_int : IntegrableOn (fun w : ℝ × ℝ ↦ dq w.1 * dp w.2) S₂' volume :=
      Measure.integrableOn_of_bounded ((measure_mono (fun (w : ℝ × ℝ) (hw : w ∈ S₂') ↦
          (⟨hw.1, hw.2.1, hw.2.2.le.trans hw.1.2⟩ : w ∈ S))).trans_lt
          (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
        ((hdq_meas.comp measurable_fst).mul (hdp_meas.comp measurable_snd)).aestronglyMeasurable
        (M := Mq * Mp) (by
          rw [ae_restrict_iff' hS₂'_m]; exact Eventually.of_forall fun w ⟨hw1, hw2⟩ ↦
            (Real.norm_eq_abs _).trans_le ((abs_mul _ _).trans_le (mul_le_mul (hdq_bd w.1 hw1)
              (hdp_bd w.2 ⟨hw2.1, hw2.2.le.trans hw1.2⟩) (abs_nonneg _) hMq)))
    have hswap_eq : (∫ z in S₂, dp z.1 * dq z.2) = ∫ w in S₂', dq w.1 * dp w.2 := by
      conv_lhs => rw [← show Prod.swap ⁻¹' S₂' = S₂ by
        ext z; simp only [S₂', S₂, S, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Set.mem_Ico]
        exact ⟨fun ⟨h2, h10, hlt⟩ ↦ ⟨⟨⟨h10, hlt.le.trans h2.2⟩, h2⟩, hlt⟩,
          fun ⟨⟨h1, h2⟩, hlt⟩ ↦ ⟨h2, h1.1, hlt⟩⟩]
      have hmp : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) volume volume := by
        rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
      exact (hmp.setIntegral_preimage_emb (MeasurableEquiv.prodComm :
        ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding (fun w : ℝ × ℝ ↦ dp w.2 * dq w.1) S₂').trans
        (setIntegral_congr_fun hS₂'_m fun w _ ↦ mul_comm (dp w.2) (dq w.1))
    rw [hswap_eq, fiber_fubini_local (Set.Icc 0 σ_star) (fun τ₂ ↦ Set.Ico 0 τ₂)
      measurableSet_Icc (fun _ ↦ measurableSet_Ico) rfl hS₂'_m hH'_int]
    refine setIntegral_congr_fun measurableSet_Icc fun τ₂ _ ↦ ?_
    dsimp only [Ip]; rw [restrict_Ico_eq_restrict_Icc, integral_const_mul, mul_comm]
  have hcongr : (∫ τ in Set.Icc 0 σ_star, (dp τ * Q τ + P τ * dq τ)) =
      ∫ τ in Set.Icc 0 σ_star, ((Q0 * dp τ + P0 * dq τ) + (dp τ * Iq τ + Ip τ * dq τ)) :=
    setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ by
      dsimp only [Ip, Iq]; rw [hP τ hτ, hQ τ hτ]; ring
  have h12 : IntegrableOn (fun τ ↦ Q0 * dp τ + P0 * dq τ) (Set.Icc 0 σ_star) volume :=
    (hdp_int.const_mul Q0).add (hdq_int.const_mul P0)
  have h34 : IntegrableOn (fun τ ↦ dp τ * Iq τ + Ip τ * dq τ) (Set.Icc 0 σ_star) volume :=
    hpIq_int.add hIpq_int
  rw [hcongr, integral_add h12 h34, integral_add (hdp_int.const_mul Q0) (hdq_int.const_mul P0),
    integral_const_mul, integral_const_mul, integral_add hpIq_int hIpq_int,
    hP σ_star ⟨hσ, le_rfl⟩, hQ σ_star ⟨hσ, le_rfl⟩]
  change (P0 + Ip σ_star) * (Q0 + Iq σ_star) - P0 * Q0 = _; linarith

/-- Integral product rule for a kernel multiplied by a finite product of absolutely continuous
functions. -/
theorem integral_prod_rule_kernel_mul_prod {n : ℕ} {σ_star K0 : ℝ} (hσ : 0 ≤ σ_star)
    {K dK : ℝ → ℝ} {A da : Fin n → ℝ → ℝ} {A0 : Fin n → ℝ}
    (hdK_meas : Measurable dK) (hda_meas : ∀ i, Measurable (da i))
    {MK Ma : ℝ} (hMK : 0 ≤ MK) (hMa : 0 ≤ Ma)
    (hdK_bd : ∀ τ ∈ Set.Icc 0 σ_star, |dK τ| ≤ MK)
    (hda_bd : ∀ i, ∀ τ ∈ Set.Icc 0 σ_star, |da i τ| ≤ Ma)
    (hK : ∀ σ ∈ Set.Icc 0 σ_star, K σ = K0 + ∫ τ in Set.Icc 0 σ, dK τ)
    (hA : ∀ i, ∀ σ ∈ Set.Icc 0 σ_star, A i σ = A0 i + ∫ τ in Set.Icc 0 σ, da i τ) :
    K σ_star * (∏ i : Fin n, A i σ_star) - K0 * (∏ i : Fin n, A0 i) =
      ∫ τ in Set.Icc 0 σ_star, (dK τ * (∏ i : Fin n, A i τ) +
        K τ * ∑ j : Fin n, da j τ * ∏ i ∈ Finset.univ.erase j, A i τ) := by
  induction n generalizing K dK K0 MK with
  | zero => simp [hK σ_star ⟨hσ, le_rfl⟩]
  | succ m ih =>
    let P : ℝ → ℝ := fun σ ↦ K σ * A 0 σ
    let Kreg : ℝ → ℝ := fun τ ↦ K0 + ∫ s in Set.Icc 0 τ, dK s
    let A0reg : ℝ → ℝ := fun τ ↦ A0 0 + ∫ s in Set.Icc 0 τ, da 0 s
    let dPreg : ℝ → ℝ := fun τ ↦ dK τ * A0reg τ + Kreg τ * da 0 τ
    let MK' := MK * (|A0 0| + Ma * σ_star) + (|K0| + MK * σ_star) * Ma
    have hK_m : Measurable Kreg := measurable_const.add (measurable_setIntegral_Icc_local
      measurable_const measurable_id (hdK_meas.comp measurable_snd))
    have hA0_m : Measurable A0reg := measurable_const.add (measurable_setIntegral_Icc_local
      measurable_const measurable_id ((hda_meas 0).comp measurable_snd))
    have hP_eq : ∀ σ ∈ Set.Icc 0 σ_star, P σ = K0 * A0 0 + ∫ τ in Set.Icc 0 σ, dPreg τ := by
      intro σ hσm
      have htwo := integral_prod_rule_two hσm.1 (P0 := K0) (Q0 := A0 0) (P := Kreg) (Q := A0reg)
        hdK_meas (hda_meas 0) hMK hMa (fun τ hτ ↦ hdK_bd τ ⟨hτ.1, hτ.2.trans hσm.2⟩)
        (fun τ hτ ↦ hda_bd 0 τ ⟨hτ.1, hτ.2.trans hσm.2⟩) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      dsimp only [P]; rw [hK σ hσm, hA 0 σ hσm]; change Kreg σ * A0reg σ = _; linarith
    have hdPreg_bd : ∀ τ ∈ Set.Icc 0 σ_star, |dPreg τ| ≤ MK' := fun τ hτ ↦
      (abs_add_le _ _).trans (add_le_add
        ((abs_mul _ _).trans_le (mul_le_mul (hdK_bd τ hτ) ((abs_add_le _ _).trans (add_le_add
          le_rfl (integral_Icc_abs_le_local hMa (hda_meas 0) (hda_bd 0) hτ))) (abs_nonneg _) hMK))
        ((abs_mul _ _).trans_le (mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl
          (integral_Icc_abs_le_local hMK hdK_meas hdK_bd hτ))) (hda_bd 0 τ hτ) (abs_nonneg _)
          (add_nonneg (abs_nonneg _) (mul_nonneg hMK hσ)))))
    have hIH := ih (K := P) (dK := dPreg) (K0 := K0 * A0 0) (A := fun k ↦ A k.succ)
      (da := fun k ↦ da k.succ) (A0 := fun k ↦ A0 k.succ) (MK := MK')
      ((hdK_meas.mul hA0_m).add (hK_m.mul (hda_meas 0))) (fun k ↦ hda_meas k.succ)
      (by positivity) hdPreg_bd (fun k ↦ hda_bd k.succ) hP_eq (fun k ↦ hA k.succ)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc, ← mul_assoc]
    refine hIH.trans (setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_)
    have hKτ : Kreg τ = K τ := (hK τ hτ).symm; have hA0τ : A0reg τ = A 0 τ := (hA 0 τ hτ).symm
    have he0 : Finset.univ.erase (0 : Fin (m + 1)) = Finset.image Fin.succ Finset.univ := by
      ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;> simp
    have hterm : ∀ k : Fin m, ∏ i ∈ Finset.univ.erase k.succ, A i τ =
        A 0 τ * ∏ l ∈ Finset.univ.erase k, A l.succ τ := fun k ↦ by
      rw [show Finset.univ.erase k.succ = insert 0 (Finset.image Fin.succ (Finset.univ.erase k)) by
          ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨l, rfl⟩ <;>
            simp [(Fin.succ_ne_zero k).symm, Fin.succ_inj],
        Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)]
    have hsum_eq :
        (∑ x : Fin m, da x.succ τ * (A 0 τ * ∏ i ∈ Finset.univ.erase x, A i.succ τ)) =
          A 0 τ * ∑ x : Fin m, da x.succ τ * ∏ i ∈ Finset.univ.erase x, A i.succ τ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
    dsimp only [P]
    simp only [dPreg, hKτ, hA0τ, Fin.sum_univ_succ, he0,
      Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_inj.mp h), hterm, hsum_eq]
    rw [Fin.prod_univ_succ (f := fun i ↦ A i τ)]; ring

end Papers.arxiv_2607_04361
