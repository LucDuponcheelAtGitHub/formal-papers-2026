module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2604_23436.ErrorRecursion
public import Papers.arxiv_2604_23436.MultivariateMartingaleCLT

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stopping-Time Localization and Local Convergence Rates (Lemma 4.2)

This module formalizes Section 4.1 (`\label{lem:local_rate}`, `main.tex:432–440`) and Appendix B.3
(`\label{app:B.3}`, `appendix.tex:742–921`) of Wang–Du–Na (`arXiv:2604.23436v2`), proved under
standard Lean axioms:

1. **Localization stopping time $\tau_{k,r}$ (`\eqref{equ:def_stopping_time}`, `\eqref{equ:tau}`)**:
   `localizeStopTime`, event characterizations `lt_localizeStopTime_iff`, `localizeStopTime_le_iff`,
   `localizeStopTime_eq_top_iff`, filtration measurability `measurableSet_lt_localizeStopTime`,
   monotonicity, and tail probability decay `tendsto_measureReal_localizeStopTime_ne_top` and
   `exists_localizeStopTime_tail_le`.
2. **Frobenius-martingale $L^2$ Hessian noise rate (`\eqref{equ:B_t_local_rate_term1}`)**:
   `integral_norm_hessianAvg_noise_sq_le_of_hessNoiseMomentBound`.
3. **Limiting residual operator $\mathcal{R} = I - K^\star$ and minimum eigenvalue**:
   `limitingResidualMinEig`, `resOp_bounds_of_norm_le`, `resOp_bounds`, and
   `posDef_resOp_sub_lyapunovZeta`.
4. **Localized $L^2$ iterate and Hessian-average convergence rates
   (`\eqref{equ:indicator_x_bound}`, `\eqref{equ:B_t_l2_rate}`)**:
   `exists_localized_l2_iterate_and_hessian_rates`.
5. **Lemma 4.2 (`\label{lem:local_rate}`)**: `lemma_local_convergence_rates`, establishing the joint
   $O_p(\sqrt{\varphi_t})$ convergence rate of $\|B_t - B^\star\|$, $|\alpha_t - \alpha^\star|$,
   $|\beta_t - \beta^\star|$, $|\gamma_t - \gamma^\star|$, and $\|K_t - K^\star\|$.

## Source correspondence

- Section 4.1 (`main.tex`, lines 432–440): `lemma_local_convergence_rates`.
- Appendix B.3 (`appendix.tex`, lines 742–921): `localizeStopTime`, `lt_localizeStopTime_iff`,
  `localizeStopTime_eq_top_iff`, `measurableSet_lt_localizeStopTime`,
  `tendsto_measureReal_localizeStopTime_ne_top`, `exists_localizeStopTime_tail_le`,
  `integral_norm_hessianAvg_noise_sq_le_of_hessNoiseMomentBound`, `limitingResidualMinEig`,
  `resOp_bounds`, `exists_localized_l2_iterate_and_hessian_rates`, `lemma_local_convergence_rates`.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Localization Stopping Time $\tau_{k,r}$ (`\eqref{equ:def_stopping_time}`) -/

section StoppingTime

private lemma measurable_mat_sub_local {X : Type*} [MeasurableSpace X] {m n : ℕ}
    {A B : X → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x - B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))

private lemma aemeasurable_mat_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : AEMeasurable A P) (B₀ : Matrix (Fin m) (Fin n) ℝ) :
    AEMeasurable (fun ω ↦ A ω - B₀) P :=
  ⟨fun ω ↦ hA.mk A ω - B₀, measurable_mat_sub_local hA.measurable_mk measurable_const,
    hA.ae_eq_mk.mono fun _ hω ↦ congrArg (· - B₀) hω⟩

private lemma enat_natCast_lt_iff_succ_le (t : ℕ) (u : ℕ∞) :
    (t : ℕ∞) < u ↔ ((t + 1 : ℕ) : ℕ∞) ≤ u := by
  by_cases hu : u = ⊤
  · subst hu; exact ⟨fun _ ↦ le_top, fun _ ↦ ENat.natCast_lt_top t⟩
  · lift u to ℕ using hu
    exact ⟨fun h ↦ Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp h)),
      fun h ↦ Nat.cast_lt.mpr (Nat.lt_of_succ_le (Nat.cast_le.mp h))⟩

/-- **Localization stopping time** $\tau_{k,r}$ (`\eqref{equ:def_stopping_time}`,
`appendix.tex:746`): first index $n \ge k$ at which $\|x_n(\omega) - x^\star\| > r$ or
$\|B_n(\omega) - B^\star\| > r$, taking value `⊤` when no such excursion occurs. -/
noncomputable def localizeStopTime {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (BStar : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (r : ℝ) (ω : Ω) : ℕ∞ :=
  sInf {s : ℕ∞ | (k : ℕ∞) ≤ s ∧
    ∃ n : ℕ, s = (n : ℕ∞) ∧ (r < ‖x n ω - xStar‖ ∨ r < ‖B n ω - BStar‖)}

/-- Definitional expansion of `localizeStopTime`. -/
theorem localizeStopTime_def {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (BStar : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (r : ℝ) (ω : Ω) :
    localizeStopTime x B xStar BStar k r ω =
      sInf {s : ℕ∞ | (k : ℕ∞) ≤ s ∧
        ∃ n : ℕ, s = (n : ℕ∞) ∧ (r < ‖x n ω - xStar‖ ∨ r < ‖B n ω - BStar‖)} := by rfl

/-- Exact finite-horizon characterization of $\{\tau_{k,r} > t\}$ (`appendix.tex:750`):
`(t : ℕ∞) < localizeStopTime x B xStar BStar k r ω` holds iff `‖x s ω - xStar‖ ≤ r` and
`‖B s ω - BStar‖ ≤ r` for every `s ∈ Finset.Icc k t`. -/
theorem lt_localizeStopTime_iff {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (BStar : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (r : ℝ) (t : ℕ) (ω : Ω) :
    (t : ℕ∞) < localizeStopTime x B xStar BStar k r ω ↔
      ∀ s ∈ Finset.Icc k t, ‖x s ω - xStar‖ ≤ r ∧ ‖B s ω - BStar‖ ≤ r := by
  rw [localizeStopTime_def, enat_natCast_lt_iff_succ_le]
  refine ⟨fun hle s hs ↦ ?_, fun hall ↦ le_sInf fun u hu ↦ ?_⟩
  · rcases Finset.mem_Icc.mp hs with ⟨hks, hst⟩
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    have h1 : t + 1 ≤ s := Nat.cast_le.mp (hle.trans (sInf_le ⟨Nat.cast_le.mpr hks, s, rfl, hnot⟩))
    omega
  · rcases hu with ⟨hku, n, rfl, hbad⟩
    by_cases hnt : n ≤ t
    · obtain ⟨hx_le, hB_le⟩ := hall n (Finset.mem_Icc.mpr ⟨Nat.cast_le.mp hku, hnt⟩)
      rcases hbad with h1 | h2 <;> linarith
    · exact Nat.cast_le.mpr (by omega)

/-- Dual characterization of $\{\tau_{k,r} \le t\}$ (`appendix.tex:750`). -/
theorem localizeStopTime_le_iff {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (BStar : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (r : ℝ) (t : ℕ) (ω : Ω) :
    localizeStopTime x B xStar BStar k r ω ≤ (t : ℕ∞) ↔
      ∃ s ∈ Finset.Icc k t, r < ‖x s ω - xStar‖ ∨ r < ‖B s ω - BStar‖ := by
  rw [← not_lt, lt_localizeStopTime_iff]; push Not
  exact exists_congr fun s ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ if hx : r < ‖x s ω - xStar‖ then Or.inl hx else Or.inr (h (not_lt.mp hx)),
      fun h ↦ h.elim (fun hx hle ↦ absurd hx (not_lt.mpr hle)) (fun hB _ ↦ hB)⟩

/-- Infinite-horizon characterization of $\{\tau_{k,r} = \infty\}$ (`appendix.tex:752`). -/
theorem localizeStopTime_eq_top_iff {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (BStar : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (r : ℝ) (ω : Ω) :
    localizeStopTime x B xStar BStar k r ω = ⊤ ↔
      ∀ s ≥ k, ‖x s ω - xStar‖ ≤ r ∧ ‖B s ω - BStar‖ ≤ r := by
  rw [localizeStopTime_def, sInf_eq_top]
  refine ⟨fun h s hks ↦ ?_, fun hall u hu ↦ ?_⟩
  · by_contra hnot; rw [not_and_or, not_le, not_le] at hnot
    exact (ENat.natCast_lt_top s).ne (h (s : ℕ∞) ⟨Nat.cast_le.mpr hks, s, rfl, hnot⟩)
  · rcases hu with ⟨hku, n, rfl, hbad⟩
    obtain ⟨hx_le, hB_le⟩ := hall n (Nat.cast_le.mp hku)
    rcases hbad with h1 | h2 <;> linarith

/-- Complement identity for the localization event $\{\tau_{k,r} > t\}$. -/
@[simp]
theorem compl_lt_localizeStopTime_eq {Ω : Type*} {d : ℕ}
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (BStar : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (r : ℝ) (t : ℕ) :
    {ω : Ω | (t : ℕ∞) < localizeStopTime x B xStar BStar k r ω}ᶜ =
      {ω : Ω | localizeStopTime x B xStar BStar k r ω ≤ (t : ℕ∞)} := by
  ext ω; simp

/-- Event monotonicity (`appendix.tex:815`): for `i ≤ t`,
`{ω | (t : ℕ∞) < τ_{k,r}(ω)} ⊆ {ω | (i : ℕ∞) < τ_{k,r}(ω)}`. -/
theorem lt_localizeStopTime_mono {Ω : Type*} {d : ℕ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {BStar : Matrix (Fin d) (Fin d) ℝ}
    {k : ℕ} {r : ℝ} {i t : ℕ} (hit : i ≤ t) :
    {ω : Ω | (t : ℕ∞) < localizeStopTime x B xStar BStar k r ω} ⊆
      {ω : Ω | (i : ℕ∞) < localizeStopTime x B xStar BStar k r ω} :=
  fun _ (hω : (t : ℕ∞) < _) ↦ lt_of_le_of_lt (Nat.cast_le.mpr hit) hω

/-- Pointwise localization bound: when `k ≤ t` and `(t : ℕ∞) < localizeStopTime ... ω`,
both `‖x t ω - xStar‖ ≤ r` and `‖B t ω - BStar‖ ≤ r`. -/
theorem norm_sub_le_of_lt_localizeStopTime {Ω : Type*} {d : ℕ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {BStar : Matrix (Fin d) (Fin d) ℝ}
    {k t : ℕ} {r : ℝ} {ω : Ω} (hkt : k ≤ t)
    (hω : (t : ℕ∞) < localizeStopTime x B xStar BStar k r ω) :
    ‖x t ω - xStar‖ ≤ r ∧ ‖B t ω - BStar‖ ≤ r :=
  (lt_localizeStopTime_iff x B xStar BStar k r t ω).mp hω t (Finset.mem_Icc.mpr ⟨hkt, le_rfl⟩)

/-- Adapted measurability of $\{\tau_{k,r} > t\}$ (`appendix.tex:750–752`): if `x s` and `B s` are
`ℱ s`-measurable for every `s`, then `{ω | (t : ℕ∞) < localizeStopTime ... ω}` is `ℱ t`-measurable
(recall Lean `ℱ t` models the paper's $\mathcal{F}_{t-1}$). -/
theorem measurableSet_lt_localizeStopTime {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {ℱ : Filtration ℕ m0} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hx : ∀ s, Measurable[ℱ s] (x s)) (hB : ∀ s, Measurable[ℱ s] (B s))
    (xStar : EuclideanSpace ℝ (Fin d)) (BStar : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (r : ℝ) (t : ℕ) :
    MeasurableSet[ℱ t] {ω : Ω | (t : ℕ∞) < localizeStopTime x B xStar BStar k r ω} := by
  have heq : {ω : Ω | (t : ℕ∞) < localizeStopTime x B xStar BStar k r ω} =
      ⋂ s ∈ Finset.Icc k t, ({ω : Ω | ‖x s ω - xStar‖ ≤ r} ∩ {ω : Ω | ‖B s ω - BStar‖ ≤ r}) := by
    ext ω; simp [lt_localizeStopTime_iff]
  rw [heq]
  refine Finset.measurableSet_biInter (Finset.Icc k t) fun s hs ↦ ?_
  have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
  have hx_n := continuous_norm.measurable.comp
    (((hx s).mono (ℱ.mono hst) le_rfl).sub (measurable_const (a := xStar)))
  have hB_n := continuous_norm.measurable.comp (@measurable_mat_sub_local Ω (ℱ t) d d (B s)
    (fun _ ↦ BStar) ((hB s).mono (ℱ.mono hst) le_rfl) measurable_const)
  exact (measurableSet_le hx_n measurable_const).inter (measurableSet_le hB_n measurable_const)

/-- Adapted measurability of $\{\tau_{k,r} \le t\}$ (`appendix.tex:750`). -/
theorem measurableSet_localizeStopTime_le {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {ℱ : Filtration ℕ m0} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hx : ∀ s, Measurable[ℱ s] (x s)) (hB : ∀ s, Measurable[ℱ s] (B s))
    (xStar : EuclideanSpace ℝ (Fin d)) (BStar : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (r : ℝ) (t : ℕ) :
    MeasurableSet[ℱ t] {ω : Ω | localizeStopTime x B xStar BStar k r ω ≤ (t : ℕ∞)} := by
  rw [← compl_lt_localizeStopTime_eq]
  exact (measurableSet_lt_localizeStopTime hx hB xStar BStar k r t).compl

/-- **Tail probability decay of $\tau_{k,r}$ (`appendix.tex:754`)**: if $x_t \to x^\star$ a.s. and
$B_t \to B^\star$ a.s., then for any $r > 0$, $\mathbb{P}(\tau_{k,r} < \infty) \to 0$ as
$k \to \infty$. -/
theorem tendsto_measureReal_localizeStopTime_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {d : ℕ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {BStar : Matrix (Fin d) (Fin d) ℝ}
    (hx_meas : ∀ s, AEMeasurable (x s) P) (hB_meas : ∀ s, AEMeasurable (B s) P)
    (hx_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ x t ω) atTop (𝓝 xStar))
    (hB_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ B t ω) atTop (𝓝 BStar)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ P.real {ω | localizeStopTime x B xStar BStar k r ω ≠ ⊤})
      atTop (𝓝 0) := by
  let A : ℕ → Set Ω := fun k ↦ {ω | localizeStopTime x B xStar BStar k r ω ≠ ⊤}
  have hA_eq : ∀ k, A k = ⋃ s ≥ k,
      ({ω | r < ‖x s ω - xStar‖} ∪ {ω | r < ‖B s ω - BStar‖}) := fun k ↦ by
    ext ω; simp only [A, Set.mem_ofPred_eq, Ne, localizeStopTime_eq_top_iff, not_forall,
      Set.mem_iUnion, Set.mem_union, exists_prop]
    exact exists_congr fun s ↦ and_congr_right fun _ ↦ by rw [not_and_or, not_le, not_le]
  have hA_nm : ∀ k, NullMeasurableSet (A k) P := fun k ↦ by
    rw [hA_eq k]; refine NullMeasurableSet.iUnion fun s ↦ NullMeasurableSet.iUnion fun _ ↦ ?_
    exact (nullMeasurableSet_lt aemeasurable_const
        (continuous_norm.measurable.comp_aemeasurable ((hx_meas s).sub_const xStar))).union
      (nullMeasurableSet_lt aemeasurable_const
        (continuous_norm.measurable.comp_aemeasurable
          (aemeasurable_mat_sub_const (hB_meas s) BStar)))
  have hA_anti : Antitone A := fun k₁ k₂ hk ω hω ↦ by
    rw [hA_eq] at hω ⊢
    rcases Set.mem_iUnion₂.mp hω with ⟨s, hsk₂, hs⟩
    exact Set.mem_iUnion₂.mpr ⟨s, hk.trans hsk₂, hs⟩
  have hinter_zero : P (⋂ k, A k) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hx_ae.and hB_ae))
    rintro ⟨hx_lim, hB_lim⟩
    obtain ⟨K, hK⟩ := (((tendsto_iff_norm_sub_tendsto_zero.mp hx_lim).eventually (gt_mem_nhds hr)
      ).and ((tendsto_iff_norm_sub_tendsto_zero.mp hB_lim).eventually (gt_mem_nhds hr))
      ).exists_forall_of_atTop
    exact (Set.mem_iInter.mp hω K) ((localizeStopTime_eq_top_iff x B xStar BStar K r ω).mpr
      fun s hs ↦ ⟨(hK s hs).1.le, (hK s hs).2.le⟩)
  have hlim := tendsto_measure_iInter_atTop hA_nm hA_anti ⟨0, measure_ne_top P (A 0)⟩
  rw [hinter_zero] at hlim
  simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, A] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-- **Uniform finite-time tail bound (`\eqref{equ:tau}`, `appendix.tex:756–759`)**: if
$x_t \to x^\star$ a.s. and $B_t \to B^\star$ a.s., then for any $r > 0$ and $\varepsilon > 0$ there
exists $k \in \mathbb{N}$ such that $\mathbb{P}(\tau_{k,r} \le t) \le \varepsilon / 2$ for every
$t \in \mathbb{N}$. -/
theorem exists_localizeStopTime_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {d : ℕ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {BStar : Matrix (Fin d) (Fin d) ℝ}
    (hx_meas : ∀ s, AEMeasurable (x s) P) (hB_meas : ∀ s, AEMeasurable (B s) P)
    (hx_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ x t ω) atTop (𝓝 xStar))
    (hB_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ B t ω) atTop (𝓝 BStar))
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ t : ℕ,
      P.real {ω | localizeStopTime x B xStar BStar k r ω ≤ (t : ℕ∞)} ≤ ε / 2 := by
  obtain ⟨k, hk⟩ := ((tendsto_measureReal_localizeStopTime_ne_top hx_meas hB_meas hx_ae hB_ae hr
    ).eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨k, fun t ↦ (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono ?_)).trans hk.le⟩
  exact fun _ hω htop ↦ not_lt_of_ge (htop ▸ hω) (ENat.natCast_lt_top t)

end StoppingTime

/-! ### 2. Frobenius $L^2$ Hessian Noise Rate (`\eqref{equ:B_t_local_rate_term1}`) -/

section HessianNoiseRate

private noncomputable def matToFrobLocal (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ WithLp.toLp 2 (fun p : Fin d × Fin d ↦ M p.1 p.2),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma norm_matToFrobLocal_sq (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖matToFrobLocal d M‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; rfl

private lemma norm_le_norm_matToFrobLocal {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ ≤ ‖matToFrobLocal d M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_matToFrobLocal_sq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v j)

private lemma norm_matToFrobLocal_sq_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖matToFrobLocal d M‖ ^ 2 ≤ (d : ℝ) * ‖M‖ ^ 2 := by
  rw [norm_matToFrobLocal_sq, Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he : ‖e‖ = 1 := (sq_eq_one_iff.mp (by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [e, Pi.single_apply])).resolve_right
    (by linarith [norm_nonneg e])
  have hcol : ∑ i : Fin d, (M i j) ^ 2 = ‖M.toEuclideanLin e‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (M i j) ^ 2 = ((M *ᵥ e.ofLp) i) ^ 2; simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
  rw [hcol]; have h1 := M.l2_opNorm_mulVec e; rw [he, mul_one] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1

private lemma integral_norm_hessianAvg_noise_sq_le_aux
    {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L C_H1 C_H2 M_x2 : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 2 C_H1 C_H2)
    (hx_meas : ∀ i, Measurable[ℱ i] (x i)) (hM_x2 : 0 ≤ M_x2)
    (hx_l2 : ∀ i, Integrable (fun ω ↦ ‖x i ω - xStar‖ ^ 2) P ∧
      ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂P ≤ M_x2) :
    ∃ C_Hnoise > 0, ∀ t : ℕ, 1 ≤ t →
      Integrable (fun ω ↦
        ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖ ^ 2) P ∧
      ∫ ω, ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖ ^ 2 ∂P ≤
        C_Hnoise / (t : ℝ) := by
  have hCH1 : 0 < C_H1 := hHess.2.1
  have hCH2 : 0 < C_H2 := hHess.2.2.1
  have hH_cont : Continuous H :=
    (LipschitzWith.of_dist_le_mul (K := ⟨Υ_L, hf.2.2.1⟩) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hf.2.2.2.2.2 u v).continuous
  let D : ℕ → Ω → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun i ω ↦ matToFrobLocal d (H_est i ω - H (x i ω))
  have hHx_sm : ∀ i, StronglyMeasurable[ℱ i] (fun ω ↦ H (x i ω)) := fun i ↦
    (hH_cont.measurable.comp (hx_meas i)).stronglyMeasurable
  have hD_sm : ∀ i, StronglyMeasurable[ℱ (i + 1)] (D i) := fun i ↦
    (matToFrobLocal d).continuous.comp_stronglyMeasurable
      ((hHess.2.2.2 i).2.1.sub ((hHx_sm i).mono (ℱ.mono (Nat.le_succ i))))
  have hD_sq_int : ∀ i, Integrable (fun ω ↦ ‖D i ω‖ ^ 2) P := fun i ↦ by
    have hns : Integrable (fun ω ↦ ‖H_est i ω - H (x i ω)‖ ^ 2) P := by
      simpa only [Real.rpow_two] using (hHess.2.2.2 i).2.2.1
    exact (hns.const_mul (d : ℝ)).mono'
      (((hD_sm i).mono (ℱ.le (i + 1))).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_matToFrobLocal_sq_le _)
  have hL2 : ∀ i, MemLp (D i) 2 P := fun i ↦
    (memLp_two_iff_integrable_sq_norm
      ((hD_sm i).mono (ℱ.le (i + 1))).aestronglyMeasurable).mpr (hD_sq_int i)
  have hmd : IsMartingaleDifference D ℱ P := by
    refine isMartingaleDifference_iff.mpr ⟨hD_sm, fun i ↦ (hL2 i).integrable one_le_two, fun i ↦ ?_⟩
    rcases hHess.2.2.2 i with ⟨hHi_int, _, _, hHi_ce, _⟩
    have hHx_int : Integrable (fun ω ↦ H (x i ω)) P := integrable_condExp.congr hHi_ce
    have hce_Hx := condExp_of_stronglyMeasurable (ℱ.le i) (hHx_sm i) hHx_int
    have hce_sub : P[H_est i - fun ω ↦ H (x i ω) | ℱ i] =ᵐ[P] 0 := by
      filter_upwards [condExp_sub hHi_int hHx_int (ℱ i), hHi_ce] with ω hs hu
      rw [hs, Pi.sub_apply, hu, hce_Hx, sub_self]; rfl
    filter_upwards [((matToFrobLocal d).comp_condExp_comm (hHi_int.sub hHx_int) (m := ℱ i)).symm,
      hce_sub] with ω hc hz
    change P[(matToFrobLocal d) ∘ (H_est i - fun ω' ↦ H (x i ω')) | ℱ i] ω = 0
    rw [hc, Function.comp_apply, hz, Pi.zero_apply, map_zero]
  set C_Hnoise : ℝ := ((d : ℝ) + 1) * (C_H1 * M_x2 + C_H2)
  refine ⟨C_Hnoise, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hterm_bd : ∀ i, ∫ ω, ‖D i ω‖ ^ 2 ∂P ≤ C_Hnoise := fun i ↦ by
    rcases hHess.2.2.2 i with ⟨_, _, hdiff_rpow, _, hmom_rpow⟩
    have hdiff_sq : Integrable (fun ω ↦ ‖H_est i ω - H (x i ω)‖ ^ 2) P := by
      simpa only [Real.rpow_two] using hdiff_rpow
    have hmom_sq : P[fun ω ↦ ‖H_est i ω - H (x i ω)‖ ^ 2 | ℱ i] ≤ᵐ[P]
        fun ω ↦ C_H1 * ‖x i ω - xStar‖ ^ 2 + C_H2 := by
      simpa only [Real.rpow_two] using hmom_rpow
    have hrhs_int : Integrable (fun ω ↦ C_H1 * ‖x i ω - xStar‖ ^ 2 + C_H2) P :=
      ((hx_l2 i).1.const_mul C_H1).add (integrable_const C_H2)
    have hstep1 : ∫ ω, ‖H_est i ω - H (x i ω)‖ ^ 2 ∂P ≤ C_H1 * M_x2 + C_H2 := by
      rw [← integral_condExp (ℱ.le i)]
      refine (integral_mono_ae integrable_condExp hrhs_int hmom_sq).trans ?_
      rw [integral_add ((hx_l2 i).1.const_mul C_H1) (integrable_const C_H2), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      linarith [mul_le_mul_of_nonneg_left (hx_l2 i).2 hCH1.le]
    calc ∫ ω, ‖D i ω‖ ^ 2 ∂P
        ≤ ∫ ω, (d : ℝ) * ‖H_est i ω - H (x i ω)‖ ^ 2 ∂P :=
          integral_mono (hD_sq_int i) (hdiff_sq.const_mul (d : ℝ))
            fun _ ↦ norm_matToFrobLocal_sq_le _
      _ = (d : ℝ) * ∫ ω, ‖H_est i ω - H (x i ω)‖ ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (d : ℝ) * (C_H1 * M_x2 + C_H2) := mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg d)
      _ ≤ C_Hnoise := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsum_bd : ∫ ω, ‖martingaleSum D t ω‖ ^ 2 ∂P ≤ (t : ℝ) * C_Hnoise := by
    rw [hmd.integral_norm_martingaleSum_sq_eq hL2 t]
    exact (Finset.sum_le_sum fun i _ ↦ hterm_bd i).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hS_L2 : MemLp (martingaleSum D t) 2 P := by
    rw [show martingaleSum D t = weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) D t from
      funext fun ω ↦ by rw [martingaleSum_def, weightedNoiseSum_def]; simp]
    exact memLp_weightedNoiseSum (fun k ↦ by simpa only [one_smul] using hL2 k) t
  have hS_sq_int := (memLp_two_iff_integrable_sq_norm hS_L2.aestronglyMeasurable).mp hS_L2
  have hpt : ∀ ω, ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖ ^ 2 ≤
      ((1 : ℝ) / (t : ℝ) ^ 2) * ‖martingaleSum D t ω‖ ^ 2 := fun ω ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, _root_.one_div_pow,
      martingaleSum_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := norm_le_norm_matToFrobLocal (∑ i ∈ Finset.range t, (H_est i ω - H (x i ω)))
    rw [map_sum] at h1; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
  have hm : StronglyMeasurable (fun ω ↦
      ((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))) := by
    refine (continuous_const_smul ((1 : ℝ) / (t : ℝ))).comp_stronglyMeasurable ?_
    rw [show (fun ω ↦ ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))) =
        ∑ i ∈ Finset.range t, fun ω ↦ H_est i ω - H (x i ω) by ext; simp]
    exact Finset.stronglyMeasurable_sum _ fun i _ ↦
      ((hHess.2.2.2 i).2.1.mono (ℱ.le (i + 1))).sub ((hHx_sm i).mono (ℱ.le i))
  have hlhs_int : Integrable (fun ω ↦
      ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖ ^ 2) P :=
    (hS_sq_int.const_mul ((1 : ℝ) / (t : ℝ) ^ 2)).mono' (hm.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖ ^ 2 ∂P
      ≤ ∫ ω, ((1 : ℝ) / (t : ℝ) ^ 2) * ‖martingaleSum D t ω‖ ^ 2 ∂P :=
        integral_mono hlhs_int (hS_sq_int.const_mul _) hpt
    _ = ((1 : ℝ) / (t : ℝ) ^ 2) * ∫ ω, ‖martingaleSum D t ω‖ ^ 2 ∂P := integral_const_mul _ _
    _ ≤ ((1 : ℝ) / (t : ℝ) ^ 2) * ((t : ℝ) * C_Hnoise) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = C_Hnoise / (t : ℝ) := by field_simp [ht_pos.ne']

/-- **Frobenius $L^2$ Hessian-average noise rate under `HessNoiseMomentBound`
(`\eqref{equ:B_t_local_rate_term1}`, `appendix.tex:832–837`)**: under Assumption 3.3 with $q_H = 2$
and uniform global $L^2$ iterate boundedness $\mathbb{E}[\|x_i - x^\star\|^2] \le M_{x,2}$, there
exists $C_{H,\mathrm{noise}} > 0$ such that
$\mathbb{E}[\|\frac{1}{t}\sum_{i=0}^{t-1}(H_i - H(x_i))\|^2] \le C_{H,\mathrm{noise}} / t$ for all
$t \ge 1$. -/
theorem integral_norm_hessianAvg_noise_sq_le_of_hessNoiseMomentBound
    {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L C_H1 C_H2 M_x2 : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 2 C_H1 C_H2)
    (hx_meas : ∀ i, Measurable[ℱ i] (x i)) (hM_x2 : 0 ≤ M_x2)
    (hx_l2 : ∀ i, Integrable (fun ω ↦ ‖x i ω - xStar‖ ^ 2) P ∧
      ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂P ≤ M_x2) :
    ∃ C_Hnoise > 0, ∀ t : ℕ, 1 ≤ t →
      ∫ ω, ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖ ^ 2 ∂P ≤
        C_Hnoise / (t : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := integral_norm_hessianAvg_noise_sq_le_aux hf hHess hx_meas hM_x2 hx_l2
  exact ⟨C, hC, fun t ht ↦ (hbd t ht).2⟩

end HessianNoiseRate

/-! ### 3. Spectral Bounds on $\mathcal{R} = I - K^\star$ and `limitingResidualMinEig` -/

section ResidualOperatorBounds

private lemma sq_le_rpow_add_one {y q : ℝ} (hy : 0 ≤ y) (hq : 2 ≤ q) :
    y ^ 2 ≤ y ^ q + 1 := by
  by_cases h1 : y ≤ 1
  · linarith [show y ^ 2 ≤ 1 by nlinarith, Real.rpow_nonneg hy q]
  · have hle := Real.rpow_le_rpow_of_exponent_le (lt_of_not_ge h1).le hq
    rw [Real.rpow_two] at hle; linarith

/-- Conditional Jensen inequality from exponent `q ≥ 2` down to `2` (`\eqref{equ:2_2_bound}`,
`appendix.tex:862`), proved directly via weighted AM-GM (`Real.geom_mean_le_arith_mean2_weighted`)
and conditional pull-out of bounded measurable factors. -/
private lemma condExp_sq_le_of_condExp_rpow_le {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] (hm : m ≤ m0) {q C₁ C₂ : ℝ}
    (hq : 2 ≤ q) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {Y X : Ω → ℝ} (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_meas : AEStronglyMeasurable Y P)
    (hYq_int : Integrable (fun ω ↦ Y ω ^ q) P)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hX_sm : StronglyMeasurable[m] X)
    (hX2_int : Integrable (fun ω ↦ X ω ^ 2) P)
    (hmom : P[fun ω ↦ Y ω ^ q | m] ≤ᵐ[P] fun ω ↦ C₁ * X ω ^ q + C₂) :
    Integrable (fun ω ↦ Y ω ^ 2) P ∧
      P[fun ω ↦ Y ω ^ 2 | m] ≤ᵐ[P] fun ω ↦ C₁ ^ (2 / q) * X ω ^ 2 + C₂ ^ (2 / q) := by
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) P :=
    (hYq_int.add (integrable_const 1)).mono' (hY_meas.pow 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_rpow_add_one (hY_nn ω) hq)
  refine ⟨hY2_int, ?_⟩
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · simpa only [div_self (two_ne_zero' ℝ), Real.rpow_one, Real.rpow_two] using hmom
  have hq_pos : 0 < q := by linarith
  have hw₁_nn : 0 ≤ 2 / q := by positivity
  have hw₂_nn : 0 ≤ 1 - 2 / q := sub_nonneg.mpr ((div_le_one hq_pos).mpr hq)
  let u : Ω → ℝ := fun ω ↦ C₁ * X ω ^ q + C₂
  have hu_ge : ∀ ω, C₂ ≤ u ω := fun ω ↦
    le_add_of_nonneg_left (mul_nonneg hC₁.le (Real.rpow_nonneg (hX_nn ω) q))
  have hu_pos : ∀ ω, 0 < u ω := fun ω ↦ hC₂.trans_le (hu_ge ω)
  let s2 : Ω → ℝ := fun ω ↦ (u ω) ^ (2 / q)
  let g : Ω → ℝ := fun ω ↦ (2 / q) * (s2 ω / u ω)
  have hu_sm : StronglyMeasurable[m] u :=
    ((hX_sm.measurable.pow_const q).const_mul C₁).add_const C₂ |>.stronglyMeasurable
  have hs2_sm : StronglyMeasurable[m] s2 := (hu_sm.measurable.pow_const (2 / q)).stronglyMeasurable
  have hg_sm : StronglyMeasurable[m] g :=
    ((hs2_sm.measurable.div hu_sm.measurable).const_mul (2 / q)).stronglyMeasurable
  have hs2_le : ∀ ω, s2 ω ≤ C₁ ^ (2 / q) * X ω ^ 2 + C₂ ^ (2 / q) := fun ω ↦ by
    have h1 := Real.rpow_add_le_add_rpow
      (mul_nonneg hC₁.le (Real.rpow_nonneg (hX_nn ω) q)) hC₂.le hw₁_nn ((div_le_one hq_pos).mpr hq)
    have h2 : (C₁ * X ω ^ q) ^ (2 / q) = C₁ ^ (2 / q) * X ω ^ 2 := by
      rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg (hX_nn ω) q), ← Real.rpow_mul (hX_nn ω),
        mul_div_cancel₀ _ hq_pos.ne', Real.rpow_two]
    exact h1.trans_eq (congrArg (· + C₂ ^ (2 / q)) h2)
  have hs2_int : Integrable s2 P :=
    ((hX2_int.const_mul (C₁ ^ (2 / q))).add (integrable_const (C₂ ^ (2 / q)))).mono'
      (hs2_sm.mono hm).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_pos ω).le _)]; exact hs2_le ω)
  have hg_bd : ∀ ω, ‖g ω‖ ≤ (2 / q) * max (1 / C₂) 1 := fun ω ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg hw₁_nn
      (div_nonneg (Real.rpow_nonneg (hu_pos ω).le _) (hu_pos ω).le))]
    refine mul_le_mul_of_nonneg_left ?_ hw₁_nn
    by_cases h1 : u ω ≤ 1
    · calc s2 ω / u ω = s2 ω * (u ω)⁻¹ := div_eq_mul_inv _ _
        _ ≤ 1 * C₂⁻¹ := mul_le_mul (Real.rpow_le_one (hu_pos ω).le h1 hw₁_nn)
            (inv_anti₀ hC₂ (hu_ge ω)) (inv_nonneg.mpr (hu_pos ω).le) zero_le_one
        _ = 1 / C₂ := by ring
        _ ≤ max (1 / C₂) 1 := le_max_left _ _
    · have hnum : s2 ω ≤ u ω := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (lt_of_not_ge h1).le ((div_le_one hq_pos).mpr hq)
      exact ((div_le_one (hu_pos ω)).mpr hnum).trans (le_max_right _ _)
  have hgY_int : Integrable (fun ω ↦ g ω * Y ω ^ q) P :=
    (hYq_int.norm.const_mul ((2 / q) * max (1 / C₂) 1)).mono'
      ((hg_sm.mono hm).aestronglyMeasurable.mul hYq_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg_bd ω) (norm_nonneg _))
  have hyoung : ∀ ω, Y ω ^ 2 ≤ g ω * Y ω ^ q + (1 - 2 / q) * s2 ω := fun ω ↦ by
    have hs_pos : 0 < (u ω) ^ (1 / q) := Real.rpow_pos_of_pos (hu_pos ω) (1 / q)
    have hsq_s : ((u ω) ^ (1 / q)) ^ 2 = s2 ω := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hu_pos ω).le]; congr 1; ring
    have hq_s : ((u ω) ^ (1 / q)) ^ q = u ω := by
      rw [← Real.rpow_mul (hu_pos ω).le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    set z : ℝ := Y ω / (u ω) ^ (1 / q)
    have hz_nn : 0 ≤ z := div_nonneg (hY_nn ω) hs_pos.le
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁_nn hw₂_nn
      (Real.rpow_nonneg hz_nn q) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul hz_nn,
      mul_div_cancel₀ _ hq_pos.ne', Real.rpow_two] at hamgm
    have hmul := mul_le_mul_of_nonneg_right hamgm (sq_nonneg ((u ω) ^ (1 / q)))
    have hlhs : z ^ 2 * ((u ω) ^ (1 / q)) ^ 2 = Y ω ^ 2 := by
      dsimp only [z]; field_simp [hs_pos.ne']
    have hrhs : ((2 / q) * z ^ q + (1 - 2 / q)) * ((u ω) ^ (1 / q)) ^ 2 =
        g ω * Y ω ^ q + (1 - 2 / q) * s2 ω := by
      dsimp only [z, g]; rw [Real.div_rpow (hY_nn ω) hs_pos.le, hq_s, hsq_s]
      field_simp [(hu_pos ω).ne']
    rwa [hlhs, hrhs] at hmul
  have hpull := condExp_stronglyMeasurable_mul_of_bound hm hg_sm hYq_int
    ((2 / q) * max (1 / C₂) 1) (Eventually.of_forall hg_bd)
  have hce_s2 := condExp_of_stronglyMeasurable hm (hs2_sm.const_mul (1 - 2 / q))
    (hs2_int.const_mul (1 - 2 / q))
  filter_upwards [condExp_mono (m := m) hY2_int (hgY_int.add (hs2_int.const_mul (1 - 2 / q)))
      (Eventually.of_forall hyoung),
    condExp_add hgY_int (hs2_int.const_mul (1 - 2 / q)) m, hpull, hmom] with ω hmono hadd hp hm_ω
  simp only [Pi.add_apply, Pi.mul_apply] at hadd hp
  change P[fun ω' ↦ g ω' * Y ω' ^ q | m] ω = g ω * P[fun ω' ↦ Y ω' ^ q | m] ω at hp
  have hg_nn : 0 ≤ g ω := mul_nonneg hw₁_nn
    (div_nonneg (Real.rpow_nonneg (hu_pos ω).le _) (hu_pos ω).le)
  have hstep1 : P[fun ω' ↦ Y ω' ^ 2 | m] ω ≤ g ω * u ω + (1 - 2 / q) * s2 ω := by
    linarith [hmono, hadd, hp, congrFun hce_s2 ω, mul_le_mul_of_nonneg_left hm_ω hg_nn]
  have halg : g ω * u ω + (1 - 2 / q) * s2 ω = s2 ω := by
    dsimp only [g]; field_simp [(hu_pos ω).ne']; ring
  exact (hstep1.trans_eq halg).trans (hs2_le ω)

/-- Upgrades `GradNoiseMomentBound` and initial `q_g`-th moment (`q_g ≥ 2`) to adapted iterate
measurability, global `q_g`-th and `2`-nd moment integrability, `GradNoiseMomentBound` at exponent
`2`, and initial objective-gap integrability. -/
private lemma onlineNewton_rpow_upgrade {Ω : Type*} {m0 : MeasurableSpace Ω} {d s τ : ℕ}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L q_g C_g1 C_g2 γ_S Υ_S C_φ φ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq_g : 2 ≤ q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) :
    (∀ t, Measurable[ℱ t] (x t)) ∧
      (∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ q_g) P) ∧
      (∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 2) P) ∧
      GradNoiseMomentBound P ℱ f xStar x g 2 (C_g1 ^ (2 / q_g)) (C_g2 ^ (2 / q_g)) ∧
      Integrable (fun ω ↦ f (x 0 ω) - f xStar) P := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hx_meas := htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
    (fun i ↦ (hSketch.2.2.2.2.2.2 i).2.2.1)
  have hx_rq := integrable_norm_iterate_sub_rpow hf hxStar hGrad hSketch htraj hB₀s hB₀ hH_meas
    hH_bd hx0
  have hx_2 : ∀ t, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 2) P := fun t ↦
    ((hx_rq t).add (integrable_const 1)).mono'
      ((((hx_meas t).mono (ℱ.le t) le_rfl).sub measurable_const).stronglyMeasurable.norm.pow 2
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_rpow_add_one (norm_nonneg _) hq_g)
  have hGrad2 : GradNoiseMomentBound P ℱ f xStar x g 2 (C_g1 ^ (2 / q_g)) (C_g2 ^ (2 / q_g)) := by
    have hCg1 := hGrad.2.1; have hCg2 := hGrad.2.2.1
    refine ⟨one_le_two, Real.rpow_pos_of_pos hCg1 _, Real.rpow_pos_of_pos hCg2 _, fun t ↦ ?_⟩
    rcases hGrad.2.2.2 t with ⟨hg_int, hg_sm, hg_rpow, hg_ce, hg_mom⟩
    have hgrad_m : Measurable[ℱ t] (fun ω ↦ gradient f (x t ω)) :=
      hf.2.2.2.1.continuous_gradient.measurable.comp (hx_meas t)
    have hY_meas : AEStronglyMeasurable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖) P :=
      ((hg_sm.mono (ℱ.le (t + 1))).sub (hgrad_m.stronglyMeasurable.mono (ℱ.le t))).norm
        |>.aestronglyMeasurable
    have hX_sm : StronglyMeasurable[ℱ t] (fun ω ↦ ‖x t ω - xStar‖) :=
      ((hx_meas t).stronglyMeasurable.sub stronglyMeasurable_const).norm
    obtain ⟨hY2_int, hY2_mom⟩ := condExp_sq_le_of_condExp_rpow_le (ℱ.le t) hq_g hCg1 hCg2
      (fun _ ↦ norm_nonneg _) hY_meas hg_rpow (fun _ ↦ norm_nonneg _) hX_sm (hx_2 t) hg_mom
    exact ⟨hg_int, hg_sm, by simpa only [Real.rpow_two] using hY2_int, hg_ce,
      by simpa only [Real.rpow_two] using hY2_mom⟩
  have hInt0 : Integrable (fun ω ↦ f (x 0 ω) - f xStar) P := by
    have hx0_m : Measurable[m0] (x 0) := htraj.1.mono (ℱ.le 0) le_rfl
    refine ((hx_2 0).const_mul (Υ_H / 2)).mono'
      ((hf.2.2.2.1.continuous.measurable.comp hx0_m).sub
        (measurable_const (a := f xStar))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hb := objective_gap_and_grad_bounds hf hxStar (x 0 ω)
    rw [Real.norm_of_nonneg ((mul_nonneg (by have := hf.1; positivity) (sq_nonneg _)).trans hb.1)]
    exact hb.2.2.2
  exact ⟨hx_meas, hx_rq, hx_2, hGrad2, hInt0⟩

/-- **Minimum eigenvalue of the limiting residual operator $\mathcal{R} = I - K^\star$**
(`main.tex:433`, `appendix.tex:787`): equals $\lambda_{\min}(I - K^\star)$ whenever `0 < d`
(via `matrixSymmPart`, which agrees with $I - K^\star$ when $B^\star$ is symmetric), and defaults
to `1` in the trivial zero-dimensional case `d = 0`. -/
noncomputable def limitingResidualMinEig {d s : ℕ}
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (BStar : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if hd : 0 < d then
    have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    (isSymm_matrixSymmPart (1 - sketchExpectedMarginalOp μ_S τ BStar)).minEigenvalue
  else 1

/-- Definitional expansion of `limitingResidualMinEig`. -/
theorem limitingResidualMinEig_def {d s : ℕ}
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ) (BStar : Matrix (Fin d) (Fin d) ℝ) :
    limitingResidualMinEig μ_S τ BStar =
      if hd : 0 < d then
        have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        (isSymm_matrixSymmPart (1 - sketchExpectedMarginalOp μ_S τ BStar)).minEigenvalue
      else 1 := by rfl

private lemma minEigenvalue_eq_of_eq {d : ℕ} (i₁ i₂ : Nonempty (Fin d))
    {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) (hM : M₁ = M₂) :
    (have _ := i₁; h₁.minEigenvalue) = (have _ := i₂; h₂.minEigenvalue) := by
  subst hM; dsimp only

/-- On `[Nonempty (Fin d)]` with symmetric `BStar` and finite measure `μ_S`,
`limitingResidualMinEig μ_S τ BStar` equals the minimum eigenvalue of
`1 - sketchExpectedMarginalOp μ_S τ BStar`. -/
theorem limitingResidualMinEig_eq_minEigenvalue {d s : ℕ} [Nonempty (Fin d)]
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} [IsFiniteMeasure μ_S]
    {BStar : Matrix (Fin d) (Fin d) ℝ} (hBStar : BStar.IsSymm) (τ : ℕ) :
    limitingResidualMinEig μ_S τ BStar =
      (isSymm_one.sub (isSymm_expectedMarginalOp
        (isSymm_expectedSketchProj (μ_S := μ_S) hBStar)
        (sketchParamAlpha μ_S BStar) (sketchParamBeta μ_S BStar)
        (sketchParamGamma μ_S BStar) τ)).minEigenvalue := by
  rw [limitingResidualMinEig_def]
  split_ifs with hd
  · exact minEigenvalue_eq_of_eq ⟨⟨0, hd⟩⟩ ‹Nonempty (Fin d)› _ _
      (matrixSymmPart_eq_self (isSymm_one.sub (isSymm_expectedMarginalOp
        (isSymm_expectedSketchProj (μ_S := μ_S) hBStar) _ _ _ τ)))
  · exact absurd (‹Nonempty (Fin d)›.elim fun i ↦ i.pos) hd

/-- Deterministic spectral and Loewner bounds on `R = 1 - sketchExpectedMarginalOp μ_S τ BStar`
whenever `BStar` is symmetric and `‖sketchExpectedMarginalOp μ_S τ BStar‖ ≤ γ_H / (2 * Υ_H)` with
`0 < γ_H < Υ_H`. -/
theorem resOp_bounds_of_norm_le {d s : ℕ}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} [IsFiniteMeasure μ_S]
    {BStar : Matrix (Fin d) (Fin d) ℝ} (hBStar : BStar.IsSymm) {γ_H Υ_H : ℝ}
    (hγH : 0 < γ_H) (hγΥ : γ_H < Υ_H) (τ : ℕ)
    (hK_le : ‖sketchExpectedMarginalOp μ_S τ BStar‖ ≤ γ_H / (2 * Υ_H)) :
    let R := 1 - sketchExpectedMarginalOp μ_S τ BStar
    let lam_m := limitingResidualMinEig μ_S τ BStar
    R.IsSymm ∧ 1 / 2 < lam_m ∧ lam_m ≤ 3 / 2 ∧
      lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R ∧
      R ≤ (3 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  intro R lam_m
  have hΥH : 0 < Υ_H := hγH.trans hγΥ
  have hratio_lt : γ_H / (2 * Υ_H) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have hKs_symm : (sketchExpectedMarginalOp μ_S τ BStar).IsSymm :=
    isSymm_expectedMarginalOp (isSymm_expectedSketchProj (μ_S := μ_S) hBStar) _ _ _ τ
  have hR_symm : R.IsSymm := isSymm_one.sub hKs_symm
  have hR_hi : R ≤ (3 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simpa only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
      (one_sub_loewner_bounds hKs_symm (hK_le.trans hratio_lt.le)).2
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hlam_eq : lam_m = 1 := by simp [lam_m, limitingResidualMinEig_def]
    refine ⟨hR_symm, by linarith, by linarith, ?_, hR_hi⟩
    rw [show lam_m • (1 : Matrix (Fin 0) (Fin 0) ℝ) = R from Subsingleton.elim _ _]
  · have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hlam_eq : lam_m = hR_symm.minEigenvalue := limitingResidualMinEig_eq_minEigenvalue hBStar τ
    have hlam_ge : 1 - γ_H / (2 * Υ_H) ≤ lam_m := by
      rw [hlam_eq]; exact le_minEigenvalue_one_sub_of_norm_le hKs_symm hK_le
    have hlam_lo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R := by
      rw [Matrix.le_iff]
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_iff_isSymm.mpr (hR_symm.sub (isSymm_one.smul lam_m))) fun v ↦ ?_
      have h1 := paramMu_mul_dotProduct_le hR_symm v
      rw [paramMu_def, ← hlam_eq] at h1
      rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]; linarith
    have hlam_le : lam_m ≤ 3 / 2 := by
      obtain ⟨v, hv1, heig⟩ := hR_symm.exists_unit_eigenvector_minEigenvalue
      have hhi_v := (Matrix.le_iff.mp hR_hi).dotProduct_mulVec_nonneg v
      rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one,
        ← hlam_eq, sub_nonneg] at hhi_v
      exact hhi_v
    exact ⟨hR_symm, by linarith, hlam_le, hlam_lo, hR_hi⟩

/-- **Trajectory spectral bounds on $\mathcal{R} = I - K^\star$ (`appendix.tex:778, 787, 967`)**:
combining Lemma 3.7 (`norm_sketchExpectedMarginalOp_le_of_tau_cond`) with Lemma 4.1 almost-sure
convergence $K_t \to K^\star$ yields $\|K^\star\| \le \gamma_H / (2 \Upsilon_H) < 1 / 2$ and
$\lambda_m = \lambda_{\min}(I - K^\star) > 1 / 2$. -/
theorem resOp_bounds {Ω : Type*} {m0 : MeasurableSpace Ω} {d s τ : ℕ}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L q_g C_g1 C_g2 γ_S Υ_S C_φ φ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq_g : 2 ≤ q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hH_unbiased : ∀ t, P[H_est t | ℱ t] =ᵐ[P] fun ω ↦ H (x t ω))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ‖sketchExpectedMarginalOp μ_S τ (H xStar)‖ ≤ γ_H / (2 * Υ_H) ∧
      (1 - sketchExpectedMarginalOp μ_S τ (H xStar)).IsSymm ∧
      1 / 2 < limitingResidualMinEig μ_S τ (H xStar) ∧
      limitingResidualMinEig μ_S τ (H xStar) ≤ 3 / 2 ∧
      limitingResidualMinEig μ_S τ (H xStar) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
        1 - sketchExpectedMarginalOp μ_S τ (H xStar) ∧
      1 - sketchExpectedMarginalOp μ_S τ (H xStar) ≤
        (3 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγH : 0 < γ_H := hf.1
  have hΥH : 0 < Υ_H := hγH.trans hf.2.1
  have hγS : 0 < γ_S := hSketch.2.1
  obtain ⟨_, _, _, hGrad2, hInt0⟩ := onlineNewton_rpow_upgrade hf hxStar hGrad hq_g hSketch htraj
    hB₀s hB₀ hH_meas hH_bd hx0
  have hK_ae := (tendsto_hessianAvg_and_sketchOps_ae hf hxStar hGrad2 hSketch htraj hB₀s hB₀
    hH_meas hH_bd hH_unbiased hCφ hφ1 hφ2 hInt0 hτ hτ_cond).2.2.2.2
  have hKt_bd : ∀ᵐ ω ∂P, ∀ t, ‖sketchExpectedMarginalOp μ_S τ (B t ω)‖ ≤ γ_H / (2 * Υ_H) := by
    rw [ae_all_iff]; intro t
    filter_upwards [(hSketch.2.2.2.2.2.2 t).2.2.2.2, hτ_cond t] with ω hZl hτw
    have hBs : (B t ω).IsSymm := by
      rw [htraj.2.1 t ω]; exact (hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀ (fun i ↦ hH_bd i ω) t).1
    exact norm_sketchExpectedMarginalOp_le_of_tau_cond hBs hγS hγH hΥH hZl hτ hτw
  obtain ⟨ω₀, hK_lim, hK_all⟩ := (hK_ae.and hKt_bd).exists
  have hKs_le : ‖sketchExpectedMarginalOp μ_S τ (H xStar)‖ ≤ γ_H / (2 * Υ_H) :=
    le_of_tendsto ((continuous_norm.tendsto _).comp hK_lim) (Eventually.of_forall hK_all)
  have hres := resOp_bounds_of_norm_le (hf.2.2.2.1.2 xStar).2 hγH hf.2.1 τ hKs_le
  exact ⟨hKs_le, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-- Positive definiteness of `(1 - K⋆) - lyapunovZeta C_φ φ • 1` (`main.tex:469`), needed for
well-posedness of the continuous Lyapunov covariance equation `\eqref{equ:lyp}`. -/
theorem posDef_resOp_sub_lyapunovZeta {d s : ℕ}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} {BStar : Matrix (Fin d) (Fin d) ℝ}
    {C_φ φ : ℝ} {τ : ℕ} (hCφ : 0 < C_φ)
    (hlam_pos : 0 < limitingResidualMinEig μ_S τ BStar)
    (hR_lo : limitingResidualMinEig μ_S τ BStar • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      1 - sketchExpectedMarginalOp μ_S τ BStar)
    (hC_harm : φ = 1 → 1 / (2 * limitingResidualMinEig μ_S τ BStar) < C_φ) :
    ((1 - sketchExpectedMarginalOp μ_S τ BStar) -
      lyapunovZeta C_φ φ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  set lam_m := limitingResidualMinEig μ_S τ BStar
  have hgap : 0 < lam_m - lyapunovZeta C_φ φ := by
    by_cases hφ : φ = 1
    · subst hφ; rw [lyapunovZeta_one, sub_pos]
      have h := hC_harm rfl; rw [div_lt_iff₀ (by positivity)] at h ⊢; linarith
    · rw [lyapunovZeta_of_ne_one hφ, sub_zero]; exact hlam_pos
  refine posDef_of_smul_one_le hgap ?_
  rw [sub_smul]; exact sub_le_sub_right hR_lo _

end ResidualOperatorBounds

/-! ### 4. Localized $L^2$ Iterate & Hessian-Average Bounds
(`\eqref{equ:indicator_x_bound}`, `\eqref{equ:B_t_l2_rate}`) -/

section LocalizedL2Rates

private lemma integrable_norm_hessianAvg_sub_sq {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    (P : Measure[m0] Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {γ_H Υ_H : ℝ}
    {B₀ : Matrix (Fin d) (Fin d) ℝ} (BStar : Matrix (Fin d) (Fin d) ℝ)
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hγH : 0 < γ_H) (hγΥ : γ_H ≤ Υ_H) (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hB_eq : ∀ t ω, B t ω = hessianAvg B₀ (fun i ↦ H_est i ω) t)
    (hB_meas : ∀ t, Measurable[ℱ t] (B t))
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1) (t : ℕ) :
    Integrable (fun ω ↦ ‖B t ω - BStar‖ ^ 2) P := by
  have hΥH : 0 < Υ_H := hγH.trans_le hγΥ
  have hsm := (@measurable_mat_sub_local Ω m0 d d (B t) (fun _ ↦ BStar)
    ((hB_meas t).mono (ℱ.le t) le_rfl) measurable_const).stronglyMeasurable
  refine (integrable_const ((Υ_H + ‖BStar‖) ^ 2)).mono' (hsm.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hBt : ‖B t ω‖ ≤ Υ_H := by
    rw [hB_eq t ω]; exact (hessianAvg_bounds hγH hγΥ hB₀s hB₀ (fun i ↦ hH_bd i ω) t).2.2.2.2.2.1
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    ((norm_sub_le _ _).trans (add_le_add hBt le_rfl))

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_meas : AEStronglyMeasurable f P) (hg_meas : AEStronglyMeasurable g P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ f ω * g ω) P ∧
      ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hdom : Integrable (fun ω ↦ f ω ^ 2 + g ω ^ 2) P := hf2.add hg2
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P :=
    hdom.mono' (hf_meas.mul hg_meas) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)])
  refine ⟨hfg_int, ?_⟩
  set A : ℝ := ∫ ω, f ω ^ 2 ∂P; set B : ℝ := ∫ ω, g ω ^ 2 ∂P; set I : ℝ := ∫ ω, f ω * g ω ∂P
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hI_le : I ≤ 0
  · exact hI_le.trans (by positivity)
  have hI : 0 < I := lt_of_not_ge hI_le
  have hquad : ∀ c : ℝ, 0 ≤ A - 2 * c * I + c ^ 2 * B := fun c ↦ by
    have hnn : 0 ≤ ∫ ω, (f ω - c * g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (f ω - c * g ω) ^ 2) =
        fun ω ↦ (f ω ^ 2 - (2 * c) * (f ω * g ω)) + c ^ 2 * g ω ^ 2 := by ext ω; ring
    have hsub_int : Integrable (fun ω ↦ f ω ^ 2 - (2 * c) * (f ω * g ω)) P :=
      hf2.sub (hfg_int.const_mul (2 * c))
    have hc2_int : Integrable (fun ω ↦ c ^ 2 * g ω ^ 2) P := hg2.const_mul (c ^ 2)
    rw [hexp, integral_add hsub_int hc2_int, integral_sub hf2 (hfg_int.const_mul (2 * c)),
      integral_const_mul, integral_const_mul] at hnn
    dsimp only [A, B, I]; linarith
  have hB_pos : 0 < B := (eq_or_lt_of_le hB_nn).resolve_left fun hB0 ↦ by
    have hq := hquad ((A + 1) / (2 * I))
    rw [← hB0, mul_zero, add_zero,
      show 2 * ((A + 1) / (2 * I)) * I = A + 1 by field_simp [hI.ne']] at hq; linarith
  have hmul := mul_le_mul_of_nonneg_right (hquad (I / B)) hB_pos.le
  have hI2 : I ^ 2 ≤ A * B := by
    linarith [hmul, show (A - 2 * (I / B) * I + (I / B) ^ 2 * B) * B = A * B - I ^ 2 by
      field_simp [hB_pos.ne']; ring]
  refine (sq_le_sq₀ hI.le (by positivity)).mp ?_
  rwa [mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]

private lemma integral_sum_sq_le_sum_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (t : ℕ) (hY_meas : ∀ i < t, AEStronglyMeasurable (Y i) P)
    (hY2 : ∀ i < t, Integrable (fun ω ↦ Y i ω ^ 2) P) :
    Integrable (fun ω ↦ (∑ i ∈ Finset.range t, Y i ω) ^ 2) P ∧
      ∫ ω, (∑ i ∈ Finset.range t, Y i ω) ^ 2 ∂P ≤
        (∑ i ∈ Finset.range t, Real.sqrt (∫ ω, Y i ω ^ 2 ∂P)) ^ 2 := by
  have hcs := fun {i} (hi : i ∈ Finset.range t) {j} (hj : j ∈ Finset.range t) ↦
    integral_mul_le_sqrt_mul_sqrt (hY_meas i (Finset.mem_range.mp hi))
      (hY_meas j (Finset.mem_range.mp hj)) (hY2 i (Finset.mem_range.mp hi))
      (hY2 j (Finset.mem_range.mp hj))
  have hexp : (fun ω ↦ (∑ i ∈ Finset.range t, Y i ω) ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t, Y i ω * Y j ω := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  refine ⟨hexp ▸ integrable_finsetSum _ fun i hi ↦
    integrable_finsetSum _ fun j hj ↦ (hcs hi hj).1, ?_⟩
  rw [hexp, integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ (hcs hi hj).1]
  calc ∑ i ∈ Finset.range t, ∫ ω, ∑ j ∈ Finset.range t, Y i ω * Y j ω ∂P
      = ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t, ∫ ω, Y i ω * Y j ω ∂P :=
        Finset.sum_congr rfl fun i hi ↦ integral_finsetSum _ fun j hj ↦ (hcs hi hj).1
    _ ≤ ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
          Real.sqrt (∫ ω, Y i ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y j ω ^ 2 ∂P) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ (hcs hi hj).2
    _ = (∑ i ∈ Finset.range t, Real.sqrt (∫ ω, Y i ω ^ 2 ∂P)) ^ 2 := by rw [sq, Finset.sum_mul_sum]

private lemma localized_step_sq_le {d : ℕ} (a θ_v δ_v Δ_v : EuclideanSpace ℝ (Fin d))
    {φ_t lam_m η C_δ r : ℝ} (hφ : 0 ≤ φ_t) (hCδ : 0 ≤ C_δ) (hr : 0 ≤ r)
    (h1φlam : 0 ≤ 1 - φ_t * lam_m) (h1φlam_le1 : 1 - φ_t * lam_m ≤ 1)
    (hr1 : 2 * C_δ * r ≤ η * lam_m) (hr2 : 4 * C_δ ^ 2 * r ^ 2 ≤ η * lam_m)
    (ha_le : ‖a‖ ≤ (1 - φ_t * lam_m) * ‖Δ_v‖) (hδ_le : ‖δ_v‖ ≤ 2 * C_δ * r * ‖Δ_v‖) :
    ‖a + φ_t • θ_v + φ_t • δ_v‖ ^ 2 ≤
      ((1 - φ_t * lam_m) ^ 2 + 2 * φ_t * η * lam_m + 2 * φ_t ^ 2 * η * lam_m) * ‖Δ_v‖ ^ 2 +
        2 * φ_t * ⟪a, θ_v⟫_ℝ + 2 * φ_t ^ 2 * ‖θ_v‖ ^ 2 := by
  have hexp : ‖a + φ_t • θ_v + φ_t • δ_v‖ ^ 2 ≤
      ‖a‖ ^ 2 + 2 * ⟪a, φ_t • θ_v⟫_ℝ + 2 * ⟪a, φ_t • δ_v⟫_ℝ +
        2 * ‖φ_t • θ_v‖ ^ 2 + 2 * ‖φ_t • δ_v‖ ^ 2 := by
    have h1 := norm_add_sq_real a (φ_t • θ_v + φ_t • δ_v)
    have h2 : ‖φ_t • θ_v + φ_t • δ_v‖ ^ 2 ≤ 2 * ‖φ_t • θ_v‖ ^ 2 + 2 * ‖φ_t • δ_v‖ ^ 2 := by
      nlinarith [norm_add_le (φ_t • θ_v) (φ_t • δ_v),
        sq_nonneg (‖φ_t • θ_v‖ - ‖φ_t • δ_v‖), norm_nonneg (φ_t • θ_v + φ_t • δ_v)]
    rw [add_assoc, h1, inner_add_right]; linarith
  have ha_dx : ‖a‖ ≤ ‖Δ_v‖ := ha_le.trans (mul_le_of_le_one_left (norm_nonneg _) h1φlam_le1)
  have ha2 : ‖a‖ ^ 2 ≤ (1 - φ_t * lam_m) ^ 2 * ‖Δ_v‖ ^ 2 :=
    ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg h1φlam (norm_nonneg _))).mpr ha_le).trans_eq
      (mul_pow _ _ _)
  have hac : ⟪a, φ_t • δ_v⟫_ℝ ≤ φ_t * (η * lam_m * ‖Δ_v‖ ^ 2) := by
    rw [inner_smul_right]; refine mul_le_mul_of_nonneg_left ?_ hφ
    calc ⟪a, δ_v⟫_ℝ ≤ ‖a‖ * ‖δ_v‖ := real_inner_le_norm _ _
      _ ≤ ‖Δ_v‖ * (2 * C_δ * r * ‖Δ_v‖) := mul_le_mul ha_dx hδ_le (norm_nonneg _) (norm_nonneg _)
      _ = (2 * C_δ * r) * ‖Δ_v‖ ^ 2 := by ring
      _ ≤ η * lam_m * ‖Δ_v‖ ^ 2 := mul_le_mul_of_nonneg_right hr1 (sq_nonneg _)
  have hc2 : ‖φ_t • δ_v‖ ^ 2 ≤ φ_t ^ 2 * (η * lam_m * ‖Δ_v‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hφ, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg φ_t)
    calc ‖δ_v‖ ^ 2 ≤ (2 * C_δ * r * ‖Δ_v‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hδ_le
      _ = (4 * C_δ ^ 2 * r ^ 2) * ‖Δ_v‖ ^ 2 := by ring
      _ ≤ η * lam_m * ‖Δ_v‖ ^ 2 := mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
  have hb2 : ‖φ_t • θ_v‖ ^ 2 = φ_t ^ 2 * ‖θ_v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hφ, mul_pow]
  linarith [inner_smul_right a θ_v φ_t]

private lemma b_step_sq_le {x a s Υ_L t_r : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hΥ : 0 ≤ Υ_L) (ht : 0 ≤ t_r) (hle : x ≤ a + (Υ_L / t_r) * s) :
    x ^ 2 ≤ 2 * a ^ 2 + (2 * Υ_L ^ 2 / t_r ^ 2) * s ^ 2 := by
  have h1 : x ^ 2 ≤ (a + (Υ_L / t_r) * s) ^ 2 :=
    (sq_le_sq₀ hx (add_nonneg ha (mul_nonneg (div_nonneg hΥ ht) hs))).mpr hle
  have h2 : 2 * ((Υ_L / t_r) * s) ^ 2 = (2 * Υ_L ^ 2 / t_r ^ 2) * s ^ 2 := by ring
  nlinarith [sq_nonneg (a - (Υ_L / t_r) * s)]

/-- **Localized $L^2$ iterate and Hessian-average convergence rates**
(`\eqref{equ:indicator_x_bound}`, `\eqref{equ:B_t_l2_rate}`, `appendix.tex:809–910`): under the
hypotheses of Lemma 4.2, there exists a localization radius threshold `r₀ > 0` such that for every
`r ∈ Set.Ioo 0 r₀` and every start index `k : ℕ`, there exist `C_u > 0` and `C_B > 0` satisfying
`∫ ω, 1_{τ_{k,r} > t}(ω) ‖x_t(ω) - x^\star‖^2 dP ≤ C_u φ_t` and
`∫ ω, 1_{τ_{k,r} > t}(ω) ‖B_t(ω) - H(x^\star)‖^2 dP ≤ C_B φ_t` for all `t : ℕ`. -/
theorem exists_localized_l2_iterate_and_hessian_rates
    {Ω : Type*} {m0 : MeasurableSpace Ω} {d s τ : ℕ}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L q_g C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq_g : 2 < q_g)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 2 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hC_harm : φ = 1 → 1 / (2 * limitingResidualMinEig μ_S τ (H xStar)) < C_φ)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, ∀ k : ℕ, ∃ C_u > 0, ∃ C_B > 0, ∀ t : ℕ,
      (∫ ω, ({ω' | (t : ℕ∞) < localizeStopTime x B xStar (H xStar) k r ω'}.indicator
          fun ω' ↦ ‖x t ω' - xStar‖ ^ 2) ω ∂P ≤ C_u * stepSize C_φ φ t) ∧
      (∫ ω, ({ω' | (t : ℕ∞) < localizeStopTime x B xStar (H xStar) k r ω'}.indicator
          fun ω' ↦ ‖B t ω' - H xStar‖ ^ 2) ω ∂P ≤ C_B * stepSize C_φ φ t) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hΥL := hf.2.2.1
  have hγS := hSketch.2.1; have hΥS := hSketch.2.2.1
  have hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t) := fun t ↦ (hHess.2.2.2 t).2.1.measurable
  have hH_unbiased : ∀ t, P[H_est t | ℱ t] =ᵐ[P] fun ω ↦ H (x t ω) := fun t ↦
    (hHess.2.2.2 t).2.2.2.1
  have hB_meas := htraj.measurable_hessianAvg hH_meas
  obtain ⟨hx_meas, hx_rq, hx_2, hGrad2, hInt0⟩ := onlineNewton_rpow_upgrade hf hxStar hGrad hq_g.le
    hSketch htraj hB₀s hB₀ hH_meas hH_bd hx0
  have hZstar_lo : γ_S • 1 ≤ expectedSketchProj μ_S (H xStar) id :=
    expectedSketchProj_xStar_lo_of_onlineNewton hf hxStar hGrad2 hSketch htraj hB₀s hB₀ hH_meas
      hH_bd hH_unbiased hCφ hφ1 hφ2 hInt0 hτ hτ_cond
  have hB_bd : ∀ t ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω ∧ B t ω ≤ Υ_H • 1 := fun t ω ↦ by
    have hb := hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀ (fun i ↦ hH_bd i ω) t
    rw [htraj.2.1 t ω]; exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  obtain ⟨_, M_x2, hM_x2_nn, hx_l2_bd⟩ := tendsto_integral_objective_gap_and_l2_bound hf hxStar
    hGrad2 hSketch htraj hB₀s hB₀ hH_meas hH_bd hCφ hφ1 hφ2 hInt0 hτ hτ_cond
  obtain ⟨C_Hnoise, hCHnoise, hHnoise_aux⟩ := integral_norm_hessianAvg_noise_sq_le_aux hf hHess
    hx_meas hM_x2_nn (fun i ↦ ⟨hx_2 i, hx_l2_bd i⟩)
  obtain ⟨_, hR_symm, hlam_half, hlam_le, hR_lo, hR_hi⟩ := resOp_bounds hf hxStar hGrad hq_g.le
    hSketch htraj hB₀s hB₀ hH_meas hH_bd hH_unbiased hCφ hφ1 hφ2 hx0 hτ hτ_cond
  set R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  set lam_m := limitingResidualMinEig μ_S τ (H xStar)
  have hlam_pos : 0 < lam_m := by linarith
  have hInt_c : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S := by
    simpa only [Real.rpow_one] using hSketch.2.2.2.2.1
  have hΥ_c : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S := by
    simpa only [Real.rpow_one] using hSketch.2.2.2.2.2.1
  obtain ⟨C_δ, hCδ_pos, hδ_bd⟩ := norm_newtonRemainder_le (Ω := Ω) hf hxStar hγS hΥS hInt_c hΥ_c
    hZstar_lo τ
  have hKt_half : ∀ t, ∀ᵐ ω ∂P, ‖sketchExpectedMarginalOp μ_S τ (B t ω)‖ ≤ 1 / 2 := fun t ↦ by
    filter_upwards [(hSketch.2.2.2.2.2.2 t).2.2.2.2, hτ_cond t] with ω hZl hτw
    refine (norm_sketchExpectedMarginalOp_le_of_tau_cond (hB_bd t ω).1 hγS hγH hΥH hZl hτ
      hτw).trans ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [hf.2.1]
  obtain ⟨C_q1, hCq1, C_q2, hCq2, hθ_q⟩ := condExp_norm_newtonNoise_rpow_le hf hxStar hGrad
    hSketch hx_meas hB_meas (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).1)
    (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).2.1) hKt_half hx_rq
  have hθ_md := isMartingaleDifference_newtonNoise (τ := τ) hf hGrad hSketch hx_meas hB_meas
    hH_meas (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).1)
    (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).2.1)
  let θ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := newtonNoise μ_S τ f x g B S
  let δ_rem : ℕ → Ω → EuclideanSpace ℝ (Fin d) := newtonRemainder μ_S τ f H xStar x B
  set C_θ1 : ℝ := C_q1 ^ (2 / q_g); set C_θ2 : ℝ := C_q2 ^ (2 / q_g)
  have hθ_L2_and_bd : ∀ t, MemLp (θ t) 2 P ∧
      ∫ ω, ‖θ t ω‖ ^ 2 ∂P ≤ C_θ1 * M_x2 + C_θ2 := fun t ↦ by
    have hθ_sm := (hθ_md.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))
    have hX_sm : StronglyMeasurable[ℱ t] (fun ω ↦ ‖x t ω - xStar‖) :=
      ((hx_meas t).stronglyMeasurable.sub stronglyMeasurable_const).norm
    obtain ⟨hθ2_int, hθ2_ce⟩ := condExp_sq_le_of_condExp_rpow_le (ℱ.le t) hq_g.le hCq1 hCq2
      (fun _ ↦ norm_nonneg _) hθ_sm.norm.aestronglyMeasurable (hθ_q t).1
      (fun _ ↦ norm_nonneg _) hX_sm (hx_2 t) (hθ_q t).2
    refine ⟨(memLp_two_iff_integrable_sq_norm hθ_sm.aestronglyMeasurable).mpr hθ2_int, ?_⟩
    rw [← integral_condExp (ℱ.le t)]
    have hrhs_θ : Integrable (fun ω ↦ C_θ1 * ‖x t ω - xStar‖ ^ 2 + C_θ2) P :=
      ((hx_2 t).const_mul C_θ1).add (integrable_const C_θ2)
    refine (integral_mono_ae integrable_condExp hrhs_θ hθ2_ce).trans ?_
    rw [integral_add ((hx_2 t).const_mul C_θ1) (integrable_const C_θ2), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx_l2_bd t) (Real.rpow_nonneg hCq1.le _)) le_rfl
  set η : ℝ := if φ = 1 then min (1 / 2) ((2 * C_φ * lam_m - 1) / (4 * C_φ * lam_m)) else 1 / 2
  have hη_pos : 0 < η := by
    dsimp only [η]; split_ifs with hφ
    · have h1 := hC_harm hφ; rw [div_lt_iff₀ (by positivity)] at h1
      exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    · norm_num
  have hη_lt1 : η < 1 := by
    dsimp only [η]; split_ifs
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · norm_num
  have hregime : ((1 / 2 < φ ∧ φ < 1) ∧ 0 < 2 * (1 - η) * lam_m) ∨
      (φ = 1 ∧ 1 < (2 * (1 - η) * lam_m) * C_φ) := by
    rcases eq_or_lt_of_le hφ2 with rfl | hφ_lt
    · right; refine ⟨rfl, ?_⟩
      have h1 := hC_harm rfl; rw [div_lt_iff₀ (by positivity)] at h1
      have hη_le : η ≤ (2 * C_φ * lam_m - 1) / (4 * C_φ * lam_m) := by
        dsimp only [η]; simp only [↓reduceIte]; exact min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hη_le (by positivity : 0 ≤ 2 * C_φ * lam_m)
      have hsimpl : 2 * C_φ * lam_m * ((2 * C_φ * lam_m - 1) / (4 * C_φ * lam_m)) =
          (2 * C_φ * lam_m - 1) / 2 := by field_simp [(by positivity : C_φ * lam_m ≠ 0)]; ring
      linarith
    · exact Or.inl ⟨⟨hφ1, hφ_lt⟩, by positivity⟩
  set r₀ : ℝ := min 1 (η * lam_m) / (2 * C_δ)
  have hr₀_pos : 0 < r₀ := div_pos (lt_min zero_lt_one (mul_pos hη_pos hlam_pos)) (by positivity)
  obtain ⟨t_step, ht_step⟩ :=
    (((stepSize_tendsto_zero (C_φ := C_φ) (φ := φ) (by linarith)).mul_const (3 / 2 : ℝ)).eventually
      (by simpa using gt_mem_nhds (zero_lt_one' ℝ))).exists_forall_of_atTop
  obtain ⟨C_avg, hCavg, havg_sqrt⟩ := avg_sqrt_stepSize_le hCφ hφ1 hφ2
  refine ⟨r₀, hr₀_pos, fun r hr k ↦ ?_⟩
  rcases hr with ⟨hr_pos, hr_lt⟩
  have h2Cδr : 2 * C_δ * r ≤ min 1 (η * lam_m) := by
    have hm := (mul_lt_mul_of_pos_left hr_lt (by positivity : 0 < 2 * C_δ)).le
    rwa [show 2 * C_δ * r₀ = min 1 (η * lam_m) by dsimp only [r₀]; field_simp [hCδ_pos.ne']] at hm
  have hr_cond1 : 2 * C_δ * r ≤ η * lam_m := h2Cδr.trans (min_le_right _ _)
  have hr_cond2 : 4 * C_δ ^ 2 * r ^ 2 ≤ η * lam_m := by
    calc 4 * C_δ ^ 2 * r ^ 2 = (2 * C_δ * r) * (2 * C_δ * r) := by ring
      _ ≤ 1 * (η * lam_m) :=
        mul_le_mul (h2Cδr.trans (min_le_left _ _)) hr_cond1 (by positivity) zero_le_one
      _ = η * lam_m := one_mul _
  let E : ℕ → Set Ω := fun t ↦ {ω | (t : ℕ∞) < localizeStopTime x B xStar (H xStar) k r ω}
  have hE_meas : ∀ t, MeasurableSet[ℱ t] (E t) :=
    measurableSet_lt_localizeStopTime hx_meas hB_meas xStar (H xStar) k r
  have hE_m0 : ∀ t, MeasurableSet (E t) := fun t ↦ (ℱ.le t) _ (hE_meas t)
  let u : ℕ → ℝ := fun t ↦ ∫ ω, (E t).indicator (fun ω' ↦ ‖x t ω' - xStar‖ ^ 2) ω ∂P
  have hu_int : ∀ t, Integrable ((E t).indicator fun ω' ↦ ‖x t ω' - xStar‖ ^ 2) P :=
    fun t ↦ (hx_2 t).indicator (hE_m0 t)
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦
    integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
  have hu_le_Mx2 : ∀ t, u t ≤ M_x2 := fun t ↦
    (integral_mono (hu_int t) (hx_2 t) fun ω ↦
      Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) ω).trans (hx_l2_bd t)
  have hBstar_unit : IsUnit (H xStar) := (posDef_of_smul_one_le hγH (hf.2.2.2.2.1 xStar).1).isUnit
  set K_u : ℝ := (lam_m ^ 2 + 2 * η * lam_m) * M_x2 + 2 * (C_θ1 * M_x2 + C_θ2)
  have hu_rec : ∀ t ≥ max k t_step,
      u (t + 1) ≤ (1 - (2 * (1 - η) * lam_m) * stepSize C_φ φ t) * u t +
        K_u * stepSize C_φ φ t ^ 2 := fun t ht ↦ by
    have hkt : k ≤ t := (le_max_left k t_step).trans ht
    set φ_t := stepSize C_φ φ t
    have hφ_pos : 0 < φ_t := stepSize_pos hCφ t
    have hφ_32 : φ_t * (3 / 2) ≤ 1 := (ht_step t ((le_max_right k t_step).trans ht)).le
    have h1R_le : ‖1 - φ_t • R‖ ≤ 1 - φ_t * lam_m :=
      norm_one_sub_smul_le hR_symm hR_lo hR_hi hlam_le hφ_pos.le hφ_32
    have h1φlam_nn : 0 ≤ 1 - φ_t * lam_m := by nlinarith
    have h1φlam_le1 : 1 - φ_t * lam_m ≤ 1 := by nlinarith
    let A_vec : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ (E t).indicator (fun ω' ↦ (1 - φ_t • R).toEuclideanLin (x t ω' - xStar)) ω
    have hA_sm : StronglyMeasurable[ℱ t] A_vec :=
      ((1 - φ_t • R).toEuclideanLin.toContinuousLinearMap.continuous.comp_stronglyMeasurable
        ((hx_meas t).stronglyMeasurable.sub stronglyMeasurable_const)).indicator (hE_meas t)
    have hA_sq_le : ∀ ω, ‖A_vec ω‖ ^ 2 ≤
        (1 - φ_t * lam_m) ^ 2 * (E t).indicator (fun ω' ↦ ‖x t ω' - xStar‖ ^ 2) ω := fun ω ↦ by
      by_cases hω : ω ∈ E t
      · simp only [A_vec, Set.indicator_of_mem hω]
        have h1 := ((1 - φ_t • R).l2_opNorm_mulVec (x t ω - xStar)).trans
          (mul_le_mul_of_nonneg_right h1R_le (norm_nonneg _))
        exact ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg h1φlam_nn (norm_nonneg _))).mpr h1).trans_eq
          (mul_pow _ _ _)
      · simp [A_vec, hω]
    have hA_L2 : MemLp A_vec 2 P :=
      (memLp_two_iff_integrable_sq_norm (hA_sm.mono (ℱ.le t)).aestronglyMeasurable).mpr <|
        ((hu_int t).const_mul ((1 - φ_t * lam_m) ^ 2)).mono'
          ((hA_sm.mono (ℱ.le t)).norm.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hA_sq_le ω)
    obtain ⟨hθ_L2, hθ_int_bd⟩ := hθ_L2_and_bd t
    have hcross_zero : ∫ ω, ⟪A_vec ω, θ t ω⟫_ℝ ∂P = 0 :=
      hθ_md.integral_inner_left_eq_zero hA_sm hA_L2 hθ_L2
    have hcross_int : Integrable (fun ω ↦ ⟪A_vec ω, θ t ω⟫_ℝ) P :=
      hθ_md.integrable_inner_left hA_L2 hθ_L2
    have hθ2_int := (memLp_two_iff_integrable_sq_norm hθ_L2.aestronglyMeasurable).mp hθ_L2
    have hpt : ∀ᵐ ω ∂P, (E (t + 1)).indicator (fun ω' ↦ ‖x (t + 1) ω' - xStar‖ ^ 2) ω ≤
        ((1 - φ_t * lam_m) ^ 2 + 2 * φ_t * η * lam_m + 2 * φ_t ^ 2 * η * lam_m) *
          (E t).indicator (fun ω' ↦ ‖x t ω' - xStar‖ ^ 2) ω +
        2 * φ_t * ⟪A_vec ω, θ t ω⟫_ℝ + 2 * φ_t ^ 2 * ‖θ t ω‖ ^ 2 := by
      filter_upwards [(hSketch.2.2.2.2.2.2 t).2.2.2.2, hKt_half t] with ω hZl hKw
      refine (Set.indicator_le_indicator_of_subset
        (show E (t + 1) ⊆ E t from lt_localizeStopTime_mono (Nat.le_succ t))
        (fun _ ↦ sq_nonneg _) ω).trans ?_
      by_cases hω : ω ∈ E t
      · obtain ⟨hx_r, hB_r⟩ := norm_sub_le_of_lt_localizeStopTime hkt hω
        simp only [A_vec, Set.indicator_of_mem hω]
        rw [iterate_sub_eq_linear_recursion (f := f) hBstar_unit (htraj.2.2 t ω)]
        have hδ_le : ‖δ_rem t ω‖ ≤ 2 * C_δ * r * ‖x t ω - xStar‖ := by
          have hb1 := hδ_bd x B t ω (hB_bd t ω).1 (hB_bd t ω).2.1 hZl hKw
          have h1 : C_δ * ‖x t ω - xStar‖ ^ 2 ≤ C_δ * (r * ‖x t ω - xStar‖) :=
            mul_le_mul_of_nonneg_left
              ((sq ‖x t ω - xStar‖).trans_le (mul_le_mul_of_nonneg_right hx_r (norm_nonneg _)))
              hCδ_pos.le
          have h2 : C_δ * ‖B t ω - H xStar‖ * ‖x t ω - xStar‖ ≤ C_δ * (r * ‖x t ω - xStar‖) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hB_r (norm_nonneg _)) hCδ_pos.le
          exact (hb1.trans (add_le_add h1 h2)).trans_eq (by ring)
        have ha_le : ‖(1 - φ_t • R).toEuclideanLin (x t ω - xStar)‖ ≤
            (1 - φ_t * lam_m) * ‖x t ω - xStar‖ :=
          ((1 - φ_t • R).l2_opNorm_mulVec (x t ω - xStar)).trans
            (mul_le_mul_of_nonneg_right h1R_le (norm_nonneg _))
        exact localized_step_sq_le _ _ _ _ hφ_pos.le hCδ_pos.le hr_pos.le h1φlam_nn h1φlam_le1
          hr_cond1 hr_cond2 ha_le hδ_le
      · simp only [A_vec, Set.indicator_of_notMem hω, mul_zero, inner_zero_left, zero_add]
        positivity
    set c_u := (1 - φ_t * lam_m) ^ 2 + 2 * φ_t * η * lam_m + 2 * φ_t ^ 2 * η * lam_m
    have hrhs1_int : Integrable (fun ω ↦
        c_u * (E t).indicator (fun ω' ↦ ‖x t ω' - xStar‖ ^ 2) ω +
          2 * φ_t * ⟪A_vec ω, θ t ω⟫_ℝ) P :=
      ((hu_int t).const_mul c_u).add (hcross_int.const_mul (2 * φ_t))
    have hrhs_int : Integrable (fun ω ↦
        c_u * (E t).indicator (fun ω' ↦ ‖x t ω' - xStar‖ ^ 2) ω +
          2 * φ_t * ⟪A_vec ω, θ t ω⟫_ℝ + 2 * φ_t ^ 2 * ‖θ t ω‖ ^ 2) P :=
      hrhs1_int.add (hθ2_int.const_mul (2 * φ_t ^ 2))
    have hint_le := integral_mono_ae (hu_int (t + 1)) hrhs_int hpt
    rw [integral_add hrhs1_int (hθ2_int.const_mul (2 * φ_t ^ 2)),
      integral_add ((hu_int t).const_mul c_u) (hcross_int.const_mul (2 * φ_t)),
      integral_const_mul, integral_const_mul, hcross_zero, mul_zero, add_zero,
      integral_const_mul] at hint_le
    dsimp only [u, c_u, K_u] at hint_le ⊢
    have h1 := mul_le_mul_of_nonneg_left (hu_le_Mx2 t)
      (by positivity : 0 ≤ lam_m ^ 2 + 2 * η * lam_m)
    nlinarith [sq_nonneg φ_t, hθ_int_bd]
  obtain ⟨M_u, hMu_nn, hu_bd⟩ :=
    exists_bound_stepSize_of_rec hu_nn hCφ (by positivity) hregime hu_rec
  set C_u : ℝ := M_u + 1
  have hCu_pos : 0 < C_u := by linarith
  have hu_all : ∀ t : ℕ, u t ≤ C_u * stepSize C_φ φ t := fun t ↦
    (hu_bd t).trans (mul_le_mul_of_nonneg_right (by linarith) (stepSize_nonneg hCφ.le t))
  have hB2_int := integrable_norm_hessianAvg_sub_sq P (H xStar) hγH hf.2.1.le hB₀s hB₀ htraj.2.1
    hB_meas hH_bd
  set C_B : ℝ := max (‖B₀ - H xStar‖ ^ 2 / stepSize C_φ φ 0)
    (2 * C_Hnoise * (2 / C_φ) + 2 * Υ_L ^ 2 * C_u * C_avg ^ 2) + 1
  have hCB_pos : 0 < C_B := add_pos_of_nonneg_of_pos
    ((div_nonneg (sq_nonneg _) (stepSize_nonneg hCφ.le 0)).trans (le_max_left _ _)) zero_lt_one
  refine ⟨C_u, hCu_pos, C_B, hCB_pos, fun t ↦ ⟨hu_all t, ?_⟩⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hφ0_pos : 0 < stepSize C_φ φ 0 := stepSize_pos hCφ 0
    have hpt0 : ∀ ω, (E 0).indicator (fun ω' ↦ ‖B 0 ω' - H xStar‖ ^ 2) ω ≤
        ‖B₀ - H xStar‖ ^ 2 := fun ω ↦ by
      by_cases hω : ω ∈ E 0
      · simp only [Set.indicator_of_mem hω, htraj.2.1 0 ω, hessianAvg_zero, le_rfl]
      · simp [hω]
    have hle0 : ∫ ω, (E 0).indicator (fun ω' ↦ ‖B 0 ω' - H xStar‖ ^ 2) ω ∂P ≤
        ‖B₀ - H xStar‖ ^ 2 := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono ((hB2_int 0).indicator (hE_m0 0)) (integrable_const _) hpt0
    exact hle0.trans ((div_le_iff₀ hφ0_pos).mp ((le_max_left _ _).trans
      (le_add_of_nonneg_right zero_le_one)))
  · have ht1 : 1 ≤ t := ht_pos
    have ht_real : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    obtain ⟨hN2_int, hHnoise_bd⟩ := hHnoise_aux t ht1
    let N_mat : Ω → ℝ :=
      fun ω ↦ ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖
    let Y : ℕ → Ω → ℝ := fun i ω ↦ (E i).indicator (fun ω' ↦ ‖x i ω' - xStar‖) ω
    have hY_meas : ∀ i < t, AEStronglyMeasurable (Y i) P := fun i _ ↦
      ((((hx_meas i).mono (ℱ.le i) le_rfl).sub measurable_const).stronglyMeasurable.norm.indicator
        (hE_m0 i)).aestronglyMeasurable
    have hY_sq_eq : ∀ i, (fun ω ↦ Y i ω ^ 2) =
        (E i).indicator (fun ω' ↦ ‖x i ω' - xStar‖ ^ 2) := fun i ↦ by
      ext ω; by_cases hω : ω ∈ E i <;> simp [Y, hω]
    have hY2 : ∀ i < t, Integrable (fun ω ↦ Y i ω ^ 2) P := fun i _ ↦ (hY_sq_eq i).symm ▸ hu_int i
    obtain ⟨hsumY_int, hsumY_bd⟩ := integral_sum_sq_le_sum_sqrt_sq t hY_meas hY2
    have hB_pt : ∀ ω, (E t).indicator (fun ω' ↦ ‖B t ω' - H xStar‖ ^ 2) ω ≤
        2 * N_mat ω ^ 2 + (2 * Υ_L ^ 2 / (t : ℝ) ^ 2) * (∑ i ∈ Finset.range t, Y i ω) ^ 2 :=
      fun ω ↦ by
        by_cases hω : ω ∈ E t
        · simp only [Set.indicator_of_mem hω]
          have hdec : ‖B t ω - H xStar‖ ≤
              N_mat ω + (Υ_L / (t : ℝ)) * ∑ i ∈ Finset.range t, Y i ω := by
            rw [htraj.2.1 t ω]
            have h1 := norm_hessianAvg_sub_le B₀ (fun i ↦ H_est i ω) H (fun i ↦ x i ω) xStar
              (fun y ↦ hf.2.2.2.2.2 y xStar) ht1
            have hsum_eq : ∑ i ∈ Finset.range t, ‖x i ω - xStar‖ = ∑ i ∈ Finset.range t, Y i ω :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hmem_i : ω ∈ E i :=
                  lt_localizeStopTime_mono (Nat.le_of_lt (Finset.mem_range.mp hi)) hω
                exact (Set.indicator_of_mem hmem_i fun ω' ↦ ‖x i ω' - xStar‖).symm
            rwa [hsum_eq] at h1
          exact b_step_sq_le (norm_nonneg _) (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω)
            hΥL ht_real.le hdec
        · simp only [Set.indicator_of_notMem hω]; positivity
    have hB_dom_int : Integrable (fun ω ↦
        2 * N_mat ω ^ 2 + (2 * Υ_L ^ 2 / (t : ℝ) ^ 2) * (∑ i ∈ Finset.range t, Y i ω) ^ 2) P :=
      (hN2_int.const_mul 2).add (hsumY_int.const_mul (2 * Υ_L ^ 2 / (t : ℝ) ^ 2))
    have hint_B := integral_mono ((hB2_int t).indicator (hE_m0 t)) hB_dom_int hB_pt
    rw [integral_add (hN2_int.const_mul 2) (hsumY_int.const_mul _), integral_const_mul,
      integral_const_mul] at hint_B
    have hsqrt_sum : ∑ i ∈ Finset.range t, Real.sqrt (∫ ω, Y i ω ^ 2 ∂P) ≤
        Real.sqrt C_u * ((t : ℝ) * (C_avg * Real.sqrt (stepSize C_φ φ t))) := by
      have h1 : ∑ i ∈ Finset.range t, Real.sqrt (∫ ω, Y i ω ^ 2 ∂P) ≤
          Real.sqrt C_u * ∑ i ∈ Finset.range t, Real.sqrt (stepSize C_φ φ i) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hY_sq_eq i, ← Real.sqrt_mul hCu_pos.le]; exact Real.sqrt_le_sqrt (hu_all i)
      have h2 := mul_le_mul_of_nonneg_left (havg_sqrt t ht1) ht_real.le
      rw [← mul_assoc, mul_one_div_cancel ht_real.ne', one_mul] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg C_u))
    have hterm2_bd : (2 * Υ_L ^ 2 / (t : ℝ) ^ 2) * ∫ ω, (∑ i ∈ Finset.range t, Y i ω) ^ 2 ∂P ≤
        (2 * Υ_L ^ 2 * C_u * C_avg ^ 2) * stepSize C_φ φ t := by
      have hsq_sum := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
        (by positivity)).mpr hsqrt_sum
      calc (2 * Υ_L ^ 2 / (t : ℝ) ^ 2) * ∫ ω, (∑ i ∈ Finset.range t, Y i ω) ^ 2 ∂P
          ≤ (2 * Υ_L ^ 2 / (t : ℝ) ^ 2) *
              (Real.sqrt C_u * ((t : ℝ) * (C_avg * Real.sqrt (stepSize C_φ φ t)))) ^ 2 :=
            mul_le_mul_of_nonneg_left (hsumY_bd.trans hsq_sum) (by positivity)
        _ = (2 * Υ_L ^ 2 * C_u * C_avg ^ 2) * stepSize C_φ φ t := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCu_pos.le,
              Real.sq_sqrt (stepSize_nonneg hCφ.le t)]; field_simp [ht_real.ne']
    have hinv_t : 1 / (t : ℝ) ≤ (2 / C_φ) * stepSize C_φ φ t := by
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      have h1 := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left ht_real.le) hφ2
      rw [Real.rpow_one] at h1
      have hp_pos : 0 < ((t : ℝ) + 1) ^ φ := Real.rpow_pos_of_pos (by positivity) φ
      rw [stepSize_def,
        show (2 / C_φ) * (C_φ / ((t : ℝ) + 1) ^ φ) = 2 / ((t : ℝ) + 1) ^ φ by
          field_simp [hCφ.ne', hp_pos.ne'],
        div_le_div_iff₀ ht_real hp_pos, one_mul]
      exact h1.trans ((add_le_add le_rfl ht_ge1).trans_eq (two_mul (t : ℝ)).symm)
    have hterm1_bd : 2 * ∫ ω, N_mat ω ^ 2 ∂P ≤ (2 * C_Hnoise * (2 / C_φ)) * stepSize C_φ φ t := by
      calc 2 * ∫ ω, N_mat ω ^ 2 ∂P
          ≤ 2 * (C_Hnoise * (1 / (t : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (hHnoise_bd.trans_eq (div_eq_mul_one_div _ _)) zero_le_two
        _ = (2 * C_Hnoise) * (1 / (t : ℝ)) := (mul_assoc _ _ _).symm
        _ ≤ (2 * C_Hnoise) * ((2 / C_φ) * stepSize C_φ φ t) :=
            mul_le_mul_of_nonneg_left hinv_t (by positivity)
        _ = (2 * C_Hnoise * (2 / C_φ)) * stepSize C_φ φ t := (mul_assoc _ _ _).symm
    have hsum_coef : (2 * C_Hnoise * (2 / C_φ) + 2 * Υ_L ^ 2 * C_u * C_avg ^ 2) ≤ C_B :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    calc ∫ ω, (E t).indicator (fun ω' ↦ ‖B t ω' - H xStar‖ ^ 2) ω ∂P
        ≤ (2 * C_Hnoise * (2 / C_φ)) * stepSize C_φ φ t +
            (2 * Υ_L ^ 2 * C_u * C_avg ^ 2) * stepSize C_φ φ t :=
          hint_B.trans (add_le_add hterm1_bd hterm2_bd)
      _ = (2 * C_Hnoise * (2 / C_φ) + 2 * Υ_L ^ 2 * C_u * C_avg ^ 2) * stepSize C_φ φ t :=
          (add_mul _ _ _).symm
      _ ≤ C_B * stepSize C_φ φ t :=
          mul_le_mul_of_nonneg_right hsum_coef (stepSize_nonneg hCφ.le t)

end LocalizedL2Rates

/-! ### 5. Lemma 4.2 (`\label{lem:local_rate}`): Joint $O_p(\sqrt{\varphi_t})$ Convergence Rates -/

section LemmaLocalRate

/-- **Lemma 4.2 (`\label{lem:local_rate}`, `main.tex:432–437`, `appendix.tex:797–920`)**:
under Assumptions 3.1–3.4 with `q_g > 2`, `q_H = 2`, `q_S = 1`, sketching-step condition
`τ (1 - √(μ_t / ν_t))^(τ - 2) ≤ γ_H / (4 Υ_H)`, and polynomial step size `φ ∈ (1/2, 1]` with
`C_φ > 1 / (2 λ_min(I - K^\star))` when `φ = 1`, we have
`max {‖B_t - B^\star‖, |α_t - α^\star|, |β_t - β^\star|, |γ_t - γ^\star|, ‖K_t - K^\star‖} =
  O_p(√(φ_t))`. -/
theorem lemma_local_convergence_rates
    {Ω : Type*} {m0 : MeasurableSpace Ω} {d s τ : ℕ}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L q_g C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq_g : 2 < q_g)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 2 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hC_harm : φ = 1 → 1 / (2 * limitingResidualMinEig μ_S τ (H xStar)) < C_φ)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∀ ε > 0, ∃ M > 0, ∀ t : ℕ,
      P.real {ω | M * Real.sqrt (stepSize C_φ φ t) <
        max ‖B t ω - H xStar‖
          (max |sketchParamAlpha μ_S (B t ω) - sketchParamAlpha μ_S (H xStar)|
            (max |sketchParamBeta μ_S (B t ω) - sketchParamBeta μ_S (H xStar)|
              (max |sketchParamGamma μ_S (B t ω) - sketchParamGamma μ_S (H xStar)|
                ‖sketchExpectedMarginalOp μ_S τ (B t ω) -
                  sketchExpectedMarginalOp μ_S τ (H xStar)‖)))} ≤ ε := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγH := hf.1; have hγS := hSketch.2.1; have hΥS := hSketch.2.2.1
  have hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t) := fun t ↦ (hHess.2.2.2 t).2.1.measurable
  have hH_unbiased : ∀ t, P[H_est t | ℱ t] =ᵐ[P] fun ω ↦ H (x t ω) := fun t ↦
    (hHess.2.2.2 t).2.2.2.1
  have hB_meas := htraj.measurable_hessianAvg hH_meas
  obtain ⟨hx_meas, _, _, hGrad2, hInt0⟩ := onlineNewton_rpow_upgrade hf hxStar hGrad hq_g.le
    hSketch htraj hB₀s hB₀ hH_meas hH_bd hx0
  have hZstar_lo : γ_S • 1 ≤ expectedSketchProj μ_S (H xStar) id :=
    expectedSketchProj_xStar_lo_of_onlineNewton hf hxStar hGrad2 hSketch htraj hB₀s hB₀ hH_meas
      hH_bd hH_unbiased hCφ hφ1 hφ2 hInt0 hτ hτ_cond
  have hx_ae := (tendsto_iterate_ae_of_onlineNewton hf hxStar hGrad2 hSketch htraj hB₀s hB₀
    hH_meas hH_bd hCφ hφ1 hφ2 hInt0 hτ hτ_cond).2
  have hB_ae := (tendsto_hessianAvg_and_sketchOps_ae hf hxStar hGrad2 hSketch htraj hB₀s hB₀
    hH_meas hH_bd hH_unbiased hCφ hφ1 hφ2 hInt0 hτ hτ_cond).1
  obtain ⟨r₀, hr₀_pos, hloc_rates⟩ := exists_localized_l2_iterate_and_hessian_rates hf hxStar
    hGrad hq_g hHess hSketch htraj hB₀s hB₀ hH_bd hCφ hφ1 hφ2 hC_harm hx0 hτ hτ_cond
  have hInt_c : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S := by
    simpa only [Real.rpow_one] using hSketch.2.2.2.2.1
  have hΥ_c : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S := by
    simpa only [Real.rpow_one] using hSketch.2.2.2.2.2.1
  obtain ⟨C_p, hCp, hp_bd⟩ := abs_sketchParams_sub_le hγH hγS hΥS hInt_c hΥ_c
  obtain ⟨C_op, hCop, hop_bd⟩ := norm_sketchExpectedMarginalOp_sub_le hγH hγS hΥS hInt_c hΥ_c τ
  set L : ℝ := max 1 (max C_p C_op)
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  set r : ℝ := r₀ / 2
  have hr_mem : r ∈ Set.Ioo 0 r₀ := ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩
  have hB2_int := integrable_norm_hessianAvg_sub_sq P (H xStar) hγH hf.2.1.le hB₀s hB₀ htraj.2.1
    hB_meas hH_bd
  intro ε hε
  obtain ⟨k, hk_tail⟩ := exists_localizeStopTime_tail_le
    (fun s ↦ ((hx_meas s).mono (ℱ.le s) le_rfl).aemeasurable)
    (fun s ↦ ((hB_meas s).mono (ℱ.le s) le_rfl).aemeasurable) hx_ae hB_ae hr_mem.1 hε
  obtain ⟨_, _, C_B, hCB, hrates⟩ := hloc_rates r hr_mem k
  set M_B : ℝ := Real.sqrt (2 * C_B / ε)
  have hMB_pos : 0 < M_B := Real.sqrt_pos.mpr (by positivity)
  refine ⟨L * M_B, mul_pos hL_pos hMB_pos, fun t ↦ ?_⟩
  let E_t : Set Ω := {ω | (t : ℕ∞) < localizeStopTime x B xStar (H xStar) k r ω}
  have hEt_m0 : MeasurableSet E_t :=
    (ℱ.le t) _ (measurableSet_lt_localizeStopTime hx_meas hB_meas xStar (H xStar) k r t)
  have hB_bd_t : ∀ ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω ∧ B t ω ≤ Υ_H • 1 := fun ω ↦ by
    have hb := hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀ (fun i ↦ hH_bd i ω) t
    rw [htraj.2.1 t ω]; exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  have hB_op : P.real {ω | M_B * Real.sqrt (stepSize C_φ φ t) < ‖B t ω - H xStar‖} ≤ ε := by
    have hφ_pos : 0 < stepSize C_φ φ t := stepSize_pos hCφ t
    set δ : ℝ := M_B ^ 2 * stepSize C_φ φ t
    have hδ_pos : 0 < δ := mul_pos (sq_pos_of_pos hMB_pos) hφ_pos
    let Y_B : Ω → ℝ := fun ω ↦ ‖B t ω - H xStar‖ ^ 2
    have hYB_aem : AEMeasurable Y_B P := (hB2_int t).aestronglyMeasurable.aemeasurable
    have hYB_int : IntegrableOn (fun ω ↦ ‖Y_B ω‖) E_t P := by
      simpa only [Y_B, Real.norm_of_nonneg (sq_nonneg _)] using (hB2_int t).integrableOn
    have hsub : {ω | M_B * Real.sqrt (stepSize C_φ φ t) < ‖B t ω - H xStar‖} ⊆
        {ω | δ ≤ ‖Y_B ω‖} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Y_B, Real.norm_of_nonneg (sq_nonneg _), δ] at hω ⊢
      have hsq := (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr hω
      rw [mul_pow, Real.sq_sqrt hφ_pos.le] at hsq; exact hsq.le
    have hloc_mk := (measureReal_mono hsub).trans
      (measureReal_norm_ge_le_localized_L1 hδ_pos hYB_aem hYB_int)
    have hint_eq : ∫ ω in E_t, ‖Y_B ω‖ ∂P =
        ∫ ω, E_t.indicator (fun ω' ↦ ‖B t ω' - H xStar‖ ^ 2) ω ∂P := by
      rw [← integral_indicator hEt_m0]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        by_cases hE : ω ∈ E_t <;> simp [Y_B, hE, Real.norm_of_nonneg (sq_nonneg _)])
    have hMB_sq : M_B ^ 2 = 2 * C_B / ε := Real.sq_sqrt (by positivity)
    have hdiv_le : (∫ ω in E_t, ‖Y_B ω‖ ∂P) / δ ≤ ε / 2 := by
      rw [hint_eq]
      calc (∫ ω, E_t.indicator (fun ω' ↦ ‖B t ω' - H xStar‖ ^ 2) ω ∂P) / δ
          ≤ (C_B * stepSize C_φ φ t) / (M_B ^ 2 * stepSize C_φ φ t) :=
            div_le_div_of_nonneg_right (hrates t).2 hδ_pos.le
        _ = C_B / M_B ^ 2 := by field_simp [hφ_pos.ne', (sq_pos_of_pos hMB_pos).ne']
        _ = ε / 2 := by rw [hMB_sq]; field_simp [hCB.ne', hε.ne']
    have htail : P.real E_tᶜ ≤ ε / 2 := by
      dsimp only [E_t]; rw [compl_lt_localizeStopTime_eq]; exact hk_tail t
    linarith
  have hae_sub : {ω | L * M_B * Real.sqrt (stepSize C_φ φ t) <
      max ‖B t ω - H xStar‖
        (max |sketchParamAlpha μ_S (B t ω) - sketchParamAlpha μ_S (H xStar)|
          (max |sketchParamBeta μ_S (B t ω) - sketchParamBeta μ_S (H xStar)|
            (max |sketchParamGamma μ_S (B t ω) - sketchParamGamma μ_S (H xStar)|
              ‖sketchExpectedMarginalOp μ_S τ (B t ω) -
                sketchExpectedMarginalOp μ_S τ (H xStar)‖)))} ≤ᵐ[P]
      {ω | M_B * Real.sqrt (stepSize C_φ φ t) < ‖B t ω - H xStar‖} := by
    filter_upwards [(hSketch.2.2.2.2.2.2 t).2.2.2.2] with ω hZl hlt
    have hBs := (hf.2.2.2.1.2 xStar).2; have hBlo := (hf.2.2.2.2.1 xStar).1
    obtain ⟨hα, hβ, hγ⟩ := hp_bd (B t ω) (H xStar) (hB_bd_t ω).1 hBs (hB_bd_t ω).2.1 hBlo
      hZl hZstar_lo
    have hK := hop_bd (B t ω) (H xStar) (hB_bd_t ω).1 hBs (hB_bd_t ω).2.1 hBlo hZl hZstar_lo
    have hCp_L : C_p ≤ L := (le_max_left C_p C_op).trans (le_max_right 1 _)
    have hCop_L : C_op ≤ L := (le_max_right C_p C_op).trans (le_max_right 1 _)
    have hnn : 0 ≤ ‖B t ω - H xStar‖ := norm_nonneg _
    have hmax_le : max ‖B t ω - H xStar‖
        (max |sketchParamAlpha μ_S (B t ω) - sketchParamAlpha μ_S (H xStar)|
          (max |sketchParamBeta μ_S (B t ω) - sketchParamBeta μ_S (H xStar)|
            (max |sketchParamGamma μ_S (B t ω) - sketchParamGamma μ_S (H xStar)|
              ‖sketchExpectedMarginalOp μ_S τ (B t ω) -
                sketchExpectedMarginalOp μ_S τ (H xStar)‖))) ≤ L * ‖B t ω - H xStar‖ :=
      max_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL_ge1 hnn) <|
        max_le (hα.trans (mul_le_mul_of_nonneg_right hCp_L hnn)) <|
        max_le (hβ.trans (mul_le_mul_of_nonneg_right hCp_L hnn)) <|
        max_le (hγ.trans (mul_le_mul_of_nonneg_right hCp_L hnn))
          (hK.trans (mul_le_mul_of_nonneg_right hCop_L hnn))
    exact lt_of_mul_lt_mul_left (by linarith [hlt, hmax_le] :
      L * (M_B * Real.sqrt (stepSize C_φ φ t)) < L * ‖B t ω - H xStar‖) hL_pos.le
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)).trans hB_op

end LemmaLocalRate

end Papers.arxiv_2604_23436
