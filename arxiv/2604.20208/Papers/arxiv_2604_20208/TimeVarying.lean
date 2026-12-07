module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Luca Laurenti, Morteza
   Lahijanian, "Stochastic Barrier Certificates in the Presence of Dynamic Obstacles",
   arXiv:2604.20208 (v2), https://arxiv.org/abs/2604.20208. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20208.BarrierPrelim

/-!
# Time-Varying Stochastic Barrier Certificates with Dynamic Obstacles

This module formalizes Section 5 (`CDC26/sections/5_timevarying.tex`) of Mazouz, Laurenti, and
Lahijanian, *"Stochastic Barrier Certificates in the Presence of Dynamic Obstacles"*
(`arXiv:2604.20208v2`):

* Repaired time-varying stochastic barrier certificates (`Theorem 3`, `th:time-varying`,
  `\eqref{eq:certificate-alt-tv}`–`\eqref{eq:tv-bound}`) using the forward-clock index `H - i`
  (`IsTimeVaryingSBF`, `theorem_timeVarying_repaired`),
* Counterexample to literal `Theorem 3` (`counterexample_timeVarying_literal`),
* Counterexamples to literal `Theorem 4` (`counterexample_oneShotSOS_literal` and
  `counterexample_oneShotSOS_vectorObstacleSign`),
* Sharp repaired one-shot SOS certificates (`theorem_oneShotSOS_repaired` and
  `theorem_oneShotSOS_repaired_scalarObstacle`),
* Closed-loop state-feedback control (`Remark 3`, `closedLoopSystem`,
  `theorem_timeVarying_closedLoopControl`).
-/

public section

namespace Papers.arxiv_2604_20208

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

/-! ### Repaired time-varying stochastic barrier certificates (`Theorem 3`, `th:time-varying`) -/

/-- A repaired time-varying stochastic barrier certificate `{B_i}_{i=0}^H` with initial sublevel
parameter `α ≥ 0` and step-wise drift allowances `{β_i}_{i=1}^H` (`Theorem 3`, `th:time-varying`,
`\eqref{eq:certificate-alt-tv}` with forward-clock index `H - i`). -/
structure IsTimeVaryingSBF {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (X_s X₀ : Set (Fin n → ℝ))
    (fam : DynamicObstacleFamily n N_o p) (H : ℕ)
    (B : ℕ → (Fin n → ℝ) → ℝ) (α : ℝ) (β : ℕ → ℝ) : Prop where
  /-- Nonnegativity of the initial sublevel parameter `α`. -/
  hα : 0 ≤ α
  /-- Nonnegativity of each step-wise drift allowance `β_i` (`1 ≤ i ≤ H`). -/
  hβ : ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i
  /-- Continuity of each barrier function `B_i` (`0 ≤ i ≤ H`). -/
  hB_cont : ∀ i ≤ H, Continuous (B i)
  /-- Global nonnegativity `B_i(x) ≥ 0` on `ℝ^n` (`\eqref{eq:nonneg-alt-tv}`). -/
  hnonneg : ∀ i ≤ H, ∀ x : Fin n → ℝ, 0 ≤ B i x
  /-- Unsafe-set lower bound `B_i(x) ≥ 1` on `X_u(H - i)` (`\eqref{eq:unsafe-alt-tv}`). -/
  hunsafe : ∀ i ≤ H, ∀ x ∈ fam.unsafeSetAt X_s (H - i), 1 ≤ B i x
  /-- Terminal-index upper bound `B_H(x) ≤ α` on `X₀` (`\eqref{eq:initial-alt-tv}`). -/
  hinit : ∀ x ∈ X₀, B H x ≤ α
  /-- One-step expected supermartingale drift on `X_s \ X_o(H - i)` (`\eqref{eq:exp-alt-tv}`). -/
  hdrift : ∀ i ∈ Finset.Icc 1 H, ∀ x ∈ fam.safeSetAt X_s (H - i),
    Integrable (fun u ↦ B (i - 1) (sys.f (x, u))) sys.p_w ∧
      ∫ u, B (i - 1) (sys.f (x, u)) ∂sys.p_w ≤ B i x + β i

/-- Constructs an `IsTimeVaryingSBF` when the one-step drift inequality holds across all of
`X_s`. -/
theorem IsTimeVaryingSBF.of_drift_on_safeSet {n w N_o : ℕ} {p : Fin N_o → ℕ}
    {sys : StochasticSystem n w} {X_s X₀ : Set (Fin n → ℝ)}
    {fam : DynamicObstacleFamily n N_o p} {H : ℕ}
    {B : ℕ → (Fin n → ℝ) → ℝ} {α : ℝ} {β : ℕ → ℝ}
    (hα : 0 ≤ α) (hβ : ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i)
    (hB_cont : ∀ i ≤ H, Continuous (B i))
    (hnonneg : ∀ i ≤ H, ∀ x : Fin n → ℝ, 0 ≤ B i x)
    (hunsafe : ∀ i ≤ H, ∀ x ∈ fam.unsafeSetAt X_s (H - i), 1 ≤ B i x)
    (hinit : ∀ x ∈ X₀, B H x ≤ α)
    (hdrift_Xs : ∀ i ∈ Finset.Icc 1 H, ∀ x ∈ X_s,
      Integrable (fun u ↦ B (i - 1) (sys.f (x, u))) sys.p_w ∧
        ∫ u, B (i - 1) (sys.f (x, u)) ∂sys.p_w ≤ B i x + β i) :
    IsTimeVaryingSBF sys X_s X₀ fam H B α β where
  hα := hα
  hβ := hβ
  hB_cont := hB_cont
  hnonneg := hnonneg
  hunsafe := hunsafe
  hinit := hinit
  hdrift i hi x hx := by
    rw [DynamicObstacleFamily.mem_safeSetAt] at hx
    exact hdrift_Xs i hi x hx.1

/-- Sharp repaired finite-horizon safety probability lower bound for time-varying stochastic
barrier certificates (`Theorem 3`, `th:time-varying`, `\eqref{eq:tv-bound}`):
`P_s(X_s, X₀, {X_o(k)}_{k=0}^H, H) ≥ 1 - min(α + ∑_{i=1}^H β_i, 1)`. -/
theorem theorem_timeVarying_repaired {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) {X_s X₀ : Set (Fin n → ℝ)}
    (hX_s : MeasurableSet X_s) (hX₀_ne : X₀.Nonempty)
    {fam : DynamicObstacleFamily n N_o p} {H : ℕ}
    {B : ℕ → (Fin n → ℝ) → ℝ} {α : ℝ} {β : ℕ → ℝ}
    (hB : IsTimeVaryingSBF sys X_s X₀ fam H B α β) :
    1 - min (α + ∑ i ∈ Finset.Icc 1 H, β i) 1 ≤
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H := by
  let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
  refine le_probabilisticSafety_of_forall sys hX₀_ne fam.obstacleUnionAt H fun x₀ hx₀ ↦ ?_
  simp only [← DynamicObstacleFamily.safeSetAt_def]
  have hunsafe_ker : ∀ i ≤ H, ∀ x, x ∉ fam.safeSetAt X_s (H - i) → 1 ≤ B i x := by
    intro i hi x hx
    rw [← Set.mem_compl_iff, DynamicObstacleFamily.compl_safeSetAt] at hx
    exact hB.hunsafe i hi x hx
  have hdrift_ker : ∀ i ∈ Finset.Icc 1 H, ∀ x ∈ fam.safeSetAt X_s (H - i),
      Integrable (B (i - 1)) (sys.transitionKernel x) ∧
        ∫ y, B (i - 1) y ∂(sys.transitionKernel x) ≤ B i x + β i := by
    intro i hi x hx
    have hi_le : i ≤ H := (Finset.mem_Icc.mp hi).2
    obtain ⟨hint_u, hbound_u⟩ := hB.hdrift i hi x hx
    have hmeas : AEStronglyMeasurable (B (i - 1)) (sys.transitionKernel x) :=
      (hB.hB_cont (i - 1) (by omega)).measurable.aestronglyMeasurable
    exact ⟨(sys.integrable_transitionKernel_iff x hmeas).mpr hint_u,
      by rwa [sys.integral_transitionKernel x hmeas]⟩
  have hpoint := sys.transitionKernel.finiteHorizonSafetyProb_ge_of_timeVaryingBarrier
    (fun k _ ↦ fam.measurableSet_safeSetAt hX_s k) hB.hnonneg hunsafe_ker hB.hβ hdrift_ker x₀
  have hmin_le : min (B H x₀ + ∑ i ∈ Finset.Icc 1 H, β i) 1 ≤
      min (α + ∑ i ∈ Finset.Icc 1 H, β i) 1 :=
    min_le_min_right 1 (by linarith [hB.hinit x₀ hx₀])
  linarith

/-- Unclipped finite-horizon safety probability lower bound for time-varying stochastic barrier
certificates (`Theorem 3`, `th:time-varying`, `\eqref{eq:tv-bound}`). -/
theorem theorem_timeVarying_repaired_sub {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) {X_s X₀ : Set (Fin n → ℝ)}
    (hX_s : MeasurableSet X_s) (hX₀_ne : X₀.Nonempty)
    {fam : DynamicObstacleFamily n N_o p} {H : ℕ}
    {B : ℕ → (Fin n → ℝ) → ℝ} {α : ℝ} {β : ℕ → ℝ}
    (hB : IsTimeVaryingSBF sys X_s X₀ fam H B α β) :
    1 - (α + ∑ i ∈ Finset.Icc 1 H, β i) ≤
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H :=
  le_trans (by linarith [min_le_left (α + ∑ i ∈ Finset.Icc 1 H, β i) 1])
    (theorem_timeVarying_repaired sys hX_s hX₀_ne hB)

/-! ### Private helpers for 1D semi-algebraic, SOS, and failure-probability witnesses -/

private lemma isCompact_fin1_Icc (a b : ℝ) :
    IsCompact {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} := by
  have heq : {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} =
      (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) '' Icc a b := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    exact ⟨fun hx ↦ ⟨x 0, hx, funext fun i ↦ by fin_cases i; rfl⟩,
      by rintro ⟨t, ht, rfl⟩; exact ht⟩
  rw [heq]
  exact isCompact_Icc.image (continuous_pi fun _ ↦ continuous_id)

private lemma measurableSet_fin1_Icc (a b : ℝ) :
    MeasurableSet {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} :=
  (isCompact_fin1_Icc a b).isClosed.measurableSet

private lemma isCompact_fin1_ball (c : ℝ) :
    IsCompact {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x
      (MvPolynomial.C (1 / 100) - (MvPolynomial.X 0 - MvPolynomial.C c) ^ 2)} := by
  have heq : {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x
      (MvPolynomial.C (1 / 100) - (MvPolynomial.X 0 - MvPolynomial.C c) ^ 2)} =
      {x : Fin 1 → ℝ | c - 1 / 10 ≤ x 0 ∧ x 0 ≤ c + 1 / 10} := by
    ext x
    simp only [Set.mem_ofPred_eq, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩
  rw [heq]
  exact isCompact_fin1_Icc (c - 1 / 10) (c + 1 / 10)

private lemma lipschitzWith_one_fin1_shift (c : ℝ) :
    LipschitzWith 1 (fun o : Fin 1 → ℝ ↦ (fun _ : Fin 1 ↦ o 0 + c)) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
  intro i
  fin_cases i
  simpa [Real.dist_eq] using dist_le_pi_dist a b 0

private lemma isBasicClosedSemialgebraic_fin1_Icc (a b : ℝ) :
    IsBasicClosedSemialgebraic {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} :=
  isBasicClosedSemialgebraic_iff.mpr
    ⟨2, ![MvPolynomial.X 0 - MvPolynomial.C a, MvPolynomial.C b - MvPolynomial.X 0], by
      ext x
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩⟩

private lemma isBasicClosedSemialgebraic_fin1_singleton (c : ℝ) :
    IsBasicClosedSemialgebraic {(fun _ : Fin 1 ↦ c)} :=
  isBasicClosedSemialgebraic_iff.mpr
    ⟨2, ![MvPolynomial.X 0 - MvPolynomial.C c, MvPolynomial.C c - MvPolynomial.X 0], by
      ext x
      simp only [Set.mem_singleton_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      refine ⟨by rintro rfl; simp, fun ⟨h1, h2⟩ ↦ ?_⟩
      ext i; fin_cases i; simp; linarith⟩

private lemma isBasicClosedSemialgebraic_fin1_ball_obs :
    IsBasicClosedSemialgebraic {z : Fin (1 + 1) → ℝ |
      0 ≤ MvPolynomial.eval (fun i ↦ z (Fin.castAdd 1 i))
        (MvPolynomial.C (1 / 100) -
          (MvPolynomial.X 0 - MvPolynomial.C (z (Fin.natAdd 1 0))) ^ 2)} :=
  isBasicClosedSemialgebraic_iff.mpr
    ⟨1, fun _ ↦ MvPolynomial.C (1 / 100) -
      (MvPolynomial.X (Fin.castAdd 1 0) - MvPolynomial.X (Fin.natAdd 1 0)) ^ 2, by
      ext z
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, map_sub, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X]⟩

private lemma hasFiniteMGFInNhds_dirac_zero {w : ℕ} :
    HasFiniteMGFInNhds (Measure.dirac (0 : Fin w → ℝ)) :=
  hasFiniteMGFInNhds_iff.mpr ⟨1, zero_lt_one, fun _ _ ↦ integrable_dirac (by simp)⟩

private lemma isSOSPoly_quad_form {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    IsSOSPoly (MvPolynomial.C a * (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C b) ^ 2 +
      MvPolynomial.C c) :=
  isSOSPoly_add
    (isSOSPoly_mul (isSOSPoly_C_of_nonneg ha) (isSOSPoly_sq _))
    (isSOSPoly_C_of_nonneg hc)

private lemma isSOSPoly_of_quad_coeffs {p : MvPolynomial (Fin 1) ℝ} {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : p = MvPolynomial.C a * (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C b) ^ 2 +
      MvPolynomial.C c) : IsSOSPoly p := by
  rw [hp]; exact isSOSPoly_quad_form ha hc

private lemma continuous_eval_mvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q ihp ihq =>
    have h : Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p + MvPolynomial.eval x q) :=
      ihp.add ihq
    simpa only [map_add] using h
  | mul_X p i ihp =>
    have h : Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p * x i) :=
      ihp.mul (continuous_apply i)
    simpa only [map_mul, MvPolynomial.eval_X] using h

private lemma probabilisticSafety_eq_zero_of_step1_unsafe {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) {X_s : Set (Fin n → ℝ)} (hX_s : MeasurableSet X_s)
    (fam : DynamicObstacleFamily n N_o p) (x₀ : Fin n → ℝ)
    (hpw : sys.p_w = Measure.dirac 0)
    (hx₀ : x₀ ∈ fam.safeSetAt X_s 0)
    (hx₁ : sys.f (x₀, 0) ∉ fam.safeSetAt X_s 1) :
    probabilisticSafety sys X_s {x₀} fam.obstacleUnionAt 1 = 0 := by
  let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
  have hps : probabilisticSafety sys X_s {x₀} fam.obstacleUnionAt 1 =
      sys.transitionKernel.finiteHorizonSafetyProb (fun k ↦ fam.safeSetAt X_s k) 1 x₀ := by
    simp [probabilisticSafety_def, ← DynamicObstacleFamily.safeSetAt_def]
  have hfail : sys.transitionKernel.finiteHorizonFailureProb
      (fun k ↦ fam.safeSetAt X_s k) 1 x₀ = 1 := by
    rw [sys.transitionKernel.finiteHorizonFailureProb_succ
          (fun k _ ↦ fam.measurableSet_safeSetAt hX_s k) hx₀]
    have hmeas : AEStronglyMeasurable
        (sys.transitionKernel.finiteHorizonFailureProb (fun k ↦ fam.safeSetAt X_s (k + 1)) 0)
        (sys.transitionKernel x₀) :=
      (sys.transitionKernel.measurable_finiteHorizonFailureProb fun k _ ↦
        fam.measurableSet_safeSetAt hX_s (k + 1)).aestronglyMeasurable
    rw [sys.integral_transitionKernel x₀ hmeas, hpw, integral_dirac,
      sys.transitionKernel.finiteHorizonFailureProb_zero
        (fam.measurableSet_safeSetAt hX_s 1)]
    simp [hx₁]
  have hsum := sys.transitionKernel.finiteHorizonSafetyProb_add_finiteHorizonFailureProb_eq_one
    (H := 1) (fun k _ ↦ fam.measurableSet_safeSetAt hX_s k) x₀
  linarith

/-! ### Counterexample to literal `Theorem 3` (`th:time-varying`) -/

/-- Counterexample showing that the literal statement of `Theorem 3` (`th:time-varying`,
`5_timevarying.tex:16-51`) — which requires `B(x, i) ≥ 1` on `X_u(i)` rather than `X_u(H - i)`
in `\eqref{eq:unsafe-alt-tv}` — fails under all standing assumptions. -/
theorem counterexample_timeVarying_literal :
    ∃ (sys : StochasticSystem 1 1) (X_s X₀ : Set (Fin 1 → ℝ))
      (fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1))
      (B : ℕ → (Fin 1 → ℝ) → ℝ) (α : ℝ) (β : ℕ → ℝ) (H : ℕ),
      IsCompact X_s ∧ X₀ ⊆ X_s ∧ X₀.Nonempty ∧
      Disjoint X₀ (fam.obstacleUnionAt 0) ∧
      SatisfiesAssumption1 sys X_s X₀ fam ∧
      0 ≤ α ∧ (∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ i ≤ H, Continuous (B i)) ∧
      (∀ i ≤ H, ∀ x, 0 ≤ B i x) ∧
      (∀ i ≤ H, ∀ x ∈ fam.unsafeSetAt X_s i, 1 ≤ B i x) ∧
      (∀ x ∈ X₀, B H x ≤ α) ∧
      (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ X_s,
        Integrable (fun u ↦ B (i - 1) (sys.f (x, u))) sys.p_w ∧
          ∫ u, B (i - 1) (sys.f (x, u)) ∂sys.p_w ≤ B i x + β i) ∧
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H = 0 ∧
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H <
        1 - (α + ∑ i ∈ Finset.Icc 1 H, β i) := by
  let sys : StochasticSystem 1 1 :=
    { f := fun _ ↦ fun _ ↦ (1 / 2 : ℝ), hf_lipschitz := ⟨0, LipschitzWith.const _⟩
      p_w := Measure.dirac 0, hp_w := Measure.dirac.isProbabilityMeasure }
  let X_s : Set (Fin 1 → ℝ) := {x | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1}
  let X₀ : Set (Fin 1 → ℝ) := {0}
  let fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1) :=
    { obs := fun _ ↦
        { g := fun o ↦ fun _ ↦ o 0 + (-9 / 2)
          hg_lipschitz := ⟨1, lipschitzWith_one_fin1_shift (-9 / 2)⟩
          region := fun o ↦ {x : Fin 1 → ℝ | o 0 - 1 / 10 ≤ x 0 ∧ x 0 ≤ o 0 + 1 / 10}
          hregion_compact := fun o ↦ isCompact_fin1_Icc (o 0 - 1 / 10) (o 0 + 1 / 10) }
      o₀ := fun _ _ ↦ (5 : ℝ) }
  let B : ℕ → (Fin 1 → ℝ) → ℝ := fun i x ↦
    if i = 0 then (2 * x 0 - 1) ^ 2 else 9 * (x 0) ^ 2
  have hps0 : probabilisticSafety sys X_s X₀ fam.obstacleUnionAt 1 = 0 := by
    have h0_safe : (0 : Fin 1 → ℝ) ∈ fam.safeSetAt X_s 0 := by
      simp only [DynamicObstacleFamily.mem_safeSetAt, DynamicObstacleFamily.mem_obstacleUnionAt,
        DynamicObstacle.regionAt_def, DynamicObstacle.configAt_zero, fam, X_s, Set.mem_ofPred_eq,
        not_exists]
      exact ⟨by constructor <;> norm_num, fun _ h ↦ by norm_num at h⟩
    have h1_unsafe : sys.f ((0 : Fin 1 → ℝ), 0) ∉ fam.safeSetAt X_s 1 := by
      simp only [DynamicObstacleFamily.mem_safeSetAt, DynamicObstacleFamily.mem_obstacleUnionAt,
        DynamicObstacle.regionAt_def, DynamicObstacle.configAt_succ, DynamicObstacle.configAt_zero,
        fam, sys, Set.mem_ofPred_eq, not_and, not_not]
      exact fun _ ↦ ⟨0, by constructor <;> norm_num⟩
    exact probabilisticSafety_eq_zero_of_step1_unsafe sys (measurableSet_fin1_Icc (-1) 1)
      fam 0 rfl h0_safe h1_unsafe
  refine ⟨sys, X_s, X₀, fam, B, 0, fun _ ↦ 0, 1, isCompact_fin1_Icc (-1) 1,
    by rintro _ rfl; simp [X_s], ⟨0, rfl⟩, ?_, ?_, le_rfl, fun _ _ ↦ le_rfl,
    ?_, ?_, ?_, by rintro _ rfl; simp [B], ?_, hps0, by rw [hps0]; simp⟩
  · rw [Set.disjoint_left]
    rintro _ rfl hxo
    simp only [DynamicObstacleFamily.mem_obstacleUnionAt, DynamicObstacle.regionAt_def,
      DynamicObstacle.configAt_zero, fam, Set.mem_ofPred_eq] at hxo
    obtain ⟨_, hj⟩ := hxo; norm_num at hj
  · refine
      { hf_poly := isPolynomialMap_iff.mpr
          ⟨fun _ ↦ MvPolynomial.C (1 / 2), fun _ _ ↦ by simp [sys]⟩
        hg_poly := fun _ ↦ isPolynomialMap_iff.mpr
          ⟨fun _ ↦ MvPolynomial.X 0 + MvPolynomial.C (-9 / 2),
            fun _ i ↦ by fin_cases i; simp [fam]⟩
        hXs_semi := isBasicClosedSemialgebraic_fin1_Icc (-1) 1
        hX0_semi := isBasicClosedSemialgebraic_fin1_singleton 0
        hXo_semi := fun _ ↦ isBasicClosedSemialgebraic_iff.mpr
          ⟨2, ![MvPolynomial.X (Fin.castAdd 1 0) - MvPolynomial.X (Fin.natAdd 1 0) +
                  MvPolynomial.C (1 / 10),
                MvPolynomial.X (Fin.natAdd 1 0) - MvPolynomial.X (Fin.castAdd 1 0) +
                  MvPolynomial.C (1 / 10)], by
            ext z
            simp only [fam, Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, map_add, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩⟩
        hMGF := hasFiniteMGFInNhds_dirac_zero }
  · intro i _
    by_cases hi : i = 0
    · simp only [B, hi, ↓reduceIte]
      exact (((continuous_const.mul (continuous_apply 0)).sub continuous_const).pow 2)
    · simp only [B, hi, ↓reduceIte]
      exact continuous_const.mul ((continuous_apply 0).pow 2)
  · intro i _ x
    by_cases hi : i = 0 <;> simp only [B, hi, ↓reduceIte] <;> positivity
  · intro i hi x hx
    rw [DynamicObstacleFamily.mem_unsafeSetAt] at hx
    interval_cases i
    · simp only [B, ↓reduceIte]
      rcases hx with hx_out | hx_obs
      · simp only [X_s, Set.mem_ofPred_eq, not_and_or, not_le] at hx_out
        rcases hx_out with hlt | hgt <;> nlinarith
      · simp only [DynamicObstacleFamily.mem_obstacleUnionAt, DynamicObstacle.regionAt_def,
          DynamicObstacle.configAt_zero, fam, Set.mem_ofPred_eq] at hx_obs
        obtain ⟨_, hj⟩ := hx_obs; nlinarith [hj.1]
    · simp only [B, one_ne_zero, ↓reduceIte]
      rcases hx with hx_out | hx_obs
      · simp only [X_s, Set.mem_ofPred_eq, not_and_or, not_le] at hx_out
        rcases hx_out with hlt | hgt <;> nlinarith
      · simp only [DynamicObstacleFamily.mem_obstacleUnionAt, DynamicObstacle.regionAt_def,
          DynamicObstacle.configAt_succ, DynamicObstacle.configAt_zero, fam,
          Set.mem_ofPred_eq] at hx_obs
        obtain ⟨_, hj⟩ := hx_obs; nlinarith [hj.1]
  · intro i hi x _
    simp only [Finset.Icc_self, Finset.mem_singleton] at hi; subst hi
    have hval : ∀ u, B 0 (sys.f (x, u)) = 0 := fun _ ↦ by simp [B, sys]
    simp only [Nat.sub_self, hval]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, Measure.real_def]
    simp only [B, one_ne_zero, ↓reduceIte, sys, measure_univ, ENNReal.toReal_one, one_smul,
      add_zero]
    positivity

/-! ### Counterexamples to literal `Theorem 4` (`th:one-shot-certificate`) -/

/-- Counterexample showing that the literal one-shot SOS optimization problem in `Theorem 4`
(`th:one-shot-certificate`, `pr:sos-1`, `5_timevarying.tex:145-171`) fails even when all standing
assumptions and every SOS constraint `\eqref{constraint1}`–`\eqref{constraint5}` hold. -/
theorem counterexample_oneShotSOS_literal :
    ∃ (sys : StochasticSystem 1 1) (X_s X₀ : Set (Fin 1 → ℝ))
      (fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1)) (H : ℕ)
      (h_s : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (h_0 : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (h_u : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (h_o : ℕ → Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ)
      (B_poly : ℕ → MvPolynomial (Fin 1) ℝ)
      (E_poly : ℕ → MvPolynomial (Fin 1) ℝ)
      (α : ℝ) (β : ℕ → ℝ)
      (L_u : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_0 : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_s : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_o : ℕ → Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ),
      IsCompact X_s ∧ X₀ ⊆ X_s ∧ X₀.Nonempty ∧
      Disjoint X₀ (fam.obstacleUnionAt 0) ∧
      SatisfiesAssumption1 sys X_s X₀ fam ∧
      0 ≤ α ∧ (∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      X_s = {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_s l)} ∧
      X₀ = {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_0 l)} ∧
      X_sᶜ ⊆ {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_u l)} ∧
      (∀ i ≤ H, ∀ j : Fin 1,
        (fam.obs j).regionAt (fam.o₀ j) i =
          {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_o i j l)}) ∧
      (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ X_s,
        Integrable (fun u ↦ MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1))) sys.p_w ∧
          ∫ u, MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1)) ∂sys.p_w =
            MvPolynomial.eval x (E_poly i)) ∧
      (∀ i ≤ H, IsSOSPoly (B_poly i)) ∧
      (∀ i ≤ H, (∀ l : Fin 1, IsSOSPoly (L_u l)) ∧
        IsSOSPoly (B_poly i - 1 - ∑ l : Fin 1, L_u l * h_u l)) ∧
      (∀ i ≤ H, ∀ j : Fin 1, (∀ l : Fin 1, IsSOSPoly (L_o i j l)) ∧
        IsSOSPoly (B_poly i - 1 - ∑ l : Fin 1, L_o i j l * h_o i j l)) ∧
      ((∀ l : Fin 1, IsSOSPoly (L_0 l)) ∧
        IsSOSPoly (-B_poly H + MvPolynomial.C α - ∑ l : Fin 1, L_0 l * h_0 l)) ∧
      (∀ i ∈ Finset.Icc 1 H, ∀ j : Fin 1,
        (∀ l : Fin 1, IsSOSPoly (L_s i l)) ∧
        IsSOSPoly (B_poly i - E_poly i + MvPolynomial.C (β i) -
          ∑ l : Fin 1, L_s i l * h_s l + ∑ l : Fin 1, L_o i j l * h_o i j l)) ∧
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H = 0 ∧
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H <
        1 - (α + ∑ i ∈ Finset.Icc 1 H, β i) := by
  let xVar : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  let sys : StochasticSystem 1 1 :=
    { f := fun _ ↦ 0, hf_lipschitz := ⟨0, LipschitzWith.const _⟩
      p_w := Measure.dirac 0, hp_w := Measure.dirac.isProbabilityMeasure }
  let h_s : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1 - xVar ^ 2
  let h_u : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ xVar ^ 2 - 1
  let h_0 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ -((xVar - MvPolynomial.C (1 / 2)) ^ 2)
  let X_s : Set (Fin 1 → ℝ) := {x | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_s l)}
  let X₀ : Set (Fin 1 → ℝ) := {x | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_0 l)}
  let fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1) :=
    { obs := fun _ ↦
        { g := fun o ↦ fun _ ↦ o 0 + (-5)
          hg_lipschitz := ⟨1, lipschitzWith_one_fin1_shift (-5)⟩
          region := fun o ↦ {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x
            (MvPolynomial.C (1 / 100) - (xVar - MvPolynomial.C (o 0)) ^ 2)}
          hregion_compact := fun o ↦ isCompact_fin1_ball (o 0) }
      o₀ := fun _ _ ↦ (5 : ℝ) }
  let h_o : ℕ → Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ := fun i j _ ↦
    MvPolynomial.C (1 / 100) -
      (xVar - MvPolynomial.C (((fam.obs j).configAt (fam.o₀ j) i) 0)) ^ 2
  let B_poly : ℕ → MvPolynomial (Fin 1) ℝ := fun i ↦
    if i = 0 then MvPolynomial.C 4 * xVar ^ 2 else MvPolynomial.C (2 / 5) + MvPolynomial.C 25 *
      (xVar - MvPolynomial.C (1 / 2)) ^ 2
  let E_poly : ℕ → MvPolynomial (Fin 1) ℝ := fun _ ↦ 0
  let L_u : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.C 4
  let L_0 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.C 25
  let L_s : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ _ ↦ 0
  let L_o : ℕ → Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ := fun i _ _ ↦
    if i = 0 then MvPolynomial.C 1 else MvPolynomial.C 3
  have hXs_iv : X_s = {x : Fin 1 → ℝ | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1} := by
    ext x
    simp only [X_s, h_s, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one, map_sub, map_one, map_pow,
      MvPolynomial.eval_X]
    exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩
  have hX0_pt : X₀ = {fun _ : Fin 1 ↦ (1 / 2 : ℝ)} := by
    ext x
    simp only [X₀, h_0, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one, map_neg, map_pow, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Left.nonneg_neg_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, by rintro rfl; norm_num⟩
    have hx0 : x 0 = 1 / 2 := by nlinarith [sq_nonneg (x 0 - 1 / 2)]
    ext i; fin_cases i; exact hx0
  have hps0 : probabilisticSafety sys X_s X₀ fam.obstacleUnionAt 1 = 0 := by
    rw [hX0_pt]
    have h0_safe : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ fam.safeSetAt X_s 0 := by
      rw [DynamicObstacleFamily.mem_safeSetAt, hXs_iv]
      refine ⟨by constructor <;> norm_num, ?_⟩
      simp only [DynamicObstacleFamily.mem_obstacleUnionAt, DynamicObstacle.regionAt_def,
        DynamicObstacle.configAt_zero, fam, xVar, Set.mem_ofPred_eq, map_sub, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, not_exists]
      intro _ h; norm_num at h
    have h1_unsafe : sys.f ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)), 0) ∉ fam.safeSetAt X_s 1 := by
      simp only [DynamicObstacleFamily.mem_safeSetAt, DynamicObstacleFamily.mem_obstacleUnionAt,
        DynamicObstacle.regionAt_def, DynamicObstacle.configAt_succ, DynamicObstacle.configAt_zero,
        fam, sys, xVar, Set.mem_ofPred_eq, map_sub, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, not_and, not_not]
      exact fun _ ↦ ⟨0, by norm_num⟩
    exact probabilisticSafety_eq_zero_of_step1_unsafe sys
      (by rw [hXs_iv]; exact measurableSet_fin1_Icc (-1) 1) fam _ rfl h0_safe h1_unsafe
  refine ⟨sys, X_s, X₀, fam, 1, h_s, h_0, h_u, h_o, B_poly, E_poly, 2 / 5, fun _ ↦ 9 / 20,
    L_u, L_0, L_s, L_o, ?_, ?_, ?_, ?_, ?_, by norm_num, fun _ _ ↦ by norm_num,
    rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hps0, ?_⟩
  · rw [hXs_iv]; exact isCompact_fin1_Icc (-1) 1
  · rw [hX0_pt, hXs_iv]; rintro _ rfl; constructor <;> norm_num
  · rw [hX0_pt]; exact Set.singleton_nonempty _
  · rw [hX0_pt, Set.disjoint_left]
    rintro _ rfl hxo
    simp only [DynamicObstacleFamily.mem_obstacleUnionAt, DynamicObstacle.regionAt_def,
      DynamicObstacle.configAt_zero, fam, xVar, Set.mem_ofPred_eq, map_sub, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X] at hxo
    obtain ⟨_, hj⟩ := hxo; norm_num at hj
  · refine
      { hf_poly := isPolynomialMap_iff.mpr ⟨fun _ ↦ 0, fun _ _ ↦ by simp [sys]⟩
        hg_poly := fun _ ↦ isPolynomialMap_iff.mpr
          ⟨fun _ ↦ MvPolynomial.X 0 + MvPolynomial.C (-5),
            fun _ i ↦ by fin_cases i; simp [fam]⟩
        hXs_semi := isBasicClosedSemialgebraic_iff.mpr ⟨1, h_s, rfl⟩
        hX0_semi := isBasicClosedSemialgebraic_iff.mpr ⟨1, h_0, rfl⟩
        hXo_semi := fun _ ↦ isBasicClosedSemialgebraic_fin1_ball_obs
        hMGF := hasFiniteMGFInNhds_dirac_zero }
  · intro x hx; rw [hXs_iv] at hx
    simp only [h_u, xVar, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le,
      Fin.forall_fin_one, map_sub, map_pow, map_one, MvPolynomial.eval_X] at hx ⊢
    rcases hx with hlt | hgt <;> nlinarith
  · intro i _ j; ext x
    simp only [DynamicObstacle.regionAt_def, h_o, fam, Set.mem_ofPred_eq, Fin.forall_fin_one]
  · intro i hi x _
    simp only [Finset.Icc_self, Finset.mem_singleton] at hi; subst hi
    have hval : ∀ u, MvPolynomial.eval (sys.f (x, u)) (B_poly 0) = 0 := fun _ ↦ by
      simp [sys, B_poly, xVar]
    simp only [Nat.sub_self, hval, E_poly, map_zero]
    exact ⟨integrable_const _, by rw [integral_const, Measure.real_def]; simp [sys]⟩
  · intro i hi
    interval_cases i
    · simp only [B_poly, ↓reduceIte]
      have hid : MvPolynomial.C 4 * xVar ^ 2 = (MvPolynomial.C 2 * xVar) ^ 2 := by
        rw [mul_pow, ← map_pow]; norm_num
      rw [hid]; exact isSOSPoly_sq _
    · simp only [B_poly, one_ne_zero, ↓reduceIte]
      rw [add_comm]
      exact isSOSPoly_quad_form (by norm_num) (by norm_num)
  · intro i hi
    refine ⟨fun _ ↦ isSOSPoly_C_of_nonneg (by norm_num), ?_⟩
    interval_cases i
    · simp only [B_poly, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, L_u, h_u]
      have hid : MvPolynomial.C 4 * xVar ^ 2 - 1 - MvPolynomial.C 4 * (xVar ^ 2 - 1) =
          MvPolynomial.C 3 := by
        calc MvPolynomial.C 4 * xVar ^ 2 - 1 - MvPolynomial.C 4 * (xVar ^ 2 - 1)
            = MvPolynomial.C 4 - MvPolynomial.C 1 := by simp only [map_one]; ring
          _ = MvPolynomial.C 3 := by rw [← map_sub]; norm_num
      rw [hid]; exact isSOSPoly_C_of_nonneg (by norm_num)
    · simp only [B_poly, one_ne_zero, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, L_u, h_u]
      refine isSOSPoly_of_quad_coeffs (a := 21) (b := 25 / 42) (c := 1856 / 840)
        (by norm_num) (by norm_num) ?_
      have h1 : (MvPolynomial.C (2 / 5 : ℝ) : MvPolynomial (Fin 1) ℝ) +
          MvPolynomial.C 25 * MvPolynomial.C (1 / 4 : ℝ) +
          MvPolynomial.C 4 - MvPolynomial.C 1 =
            MvPolynomial.C 21 * (MvPolynomial.C (25 / 42)) ^ 2 +
            MvPolynomial.C (1856 / 840) := by
        rw [← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_sub, ← map_add]
        norm_num
      have hhalf : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 1) ℝ) ^ 2 =
          MvPolynomial.C (1 / 4 : ℝ) := by
        rw [← map_pow]; norm_num
      calc MvPolynomial.C (2 / 5 : ℝ) + MvPolynomial.C 25 * (xVar - MvPolynomial.C (1 / 2)) ^ 2 -
            1 - MvPolynomial.C 4 * (xVar ^ 2 - 1)
          = (MvPolynomial.C 25 - MvPolynomial.C 4) * xVar ^ 2 -
              (MvPolynomial.C 25 * MvPolynomial.C (1 / 2) * 2) * xVar +
              (MvPolynomial.C (2 / 5) + MvPolynomial.C 25 * MvPolynomial.C (1 / 4) +
                MvPolynomial.C 4 - MvPolynomial.C 1) := by
              rw [← hhalf]; simp only [map_one]; ring
        _ = MvPolynomial.C 21 * xVar ^ 2 -
              (MvPolynomial.C 21 * MvPolynomial.C (25 / 42) * 2) * xVar +
              (MvPolynomial.C 21 * (MvPolynomial.C (25 / 42)) ^ 2 +
                MvPolynomial.C (1856 / 840)) := by
            rw [h1]; congr 1; congr 1
            · rw [← map_sub]; norm_num
            · rw [← map_mul, ← map_mul]; norm_num
        _ = MvPolynomial.C 21 * (xVar - MvPolynomial.C (25 / 42)) ^ 2 +
              MvPolynomial.C (1856 / 840) := by ring
  · intro i hi j; fin_cases j
    refine ⟨fun _ ↦ by by_cases hi0 : i = 0 <;> simp only [L_o, hi0, ↓reduceIte] <;>
        exact isSOSPoly_C_of_nonneg (by norm_num), ?_⟩
    interval_cases i
    · simp only [B_poly, L_o, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, h_o, DynamicObstacle.configAt_zero, fam]
      refine isSOSPoly_of_quad_coeffs (a := 5) (b := 1) (c := 1899 / 100)
        (by norm_num) (by norm_num) ?_
      have h1 : (MvPolynomial.C 5 : MvPolynomial (Fin 1) ℝ) ^ 2 - MvPolynomial.C 1 -
          MvPolynomial.C (1 / 100) = MvPolynomial.C 5 + MvPolynomial.C (1899 / 100) := by
        rw [← map_pow, ← map_sub, ← map_sub, ← map_add]; norm_num
      calc MvPolynomial.C 4 * xVar ^ 2 - 1 -
            MvPolynomial.C 1 * (MvPolynomial.C (1 / 100) - (xVar - MvPolynomial.C 5) ^ 2)
          = (MvPolynomial.C 4 + MvPolynomial.C 1) * xVar ^ 2 -
              (MvPolynomial.C 5 * 2) * xVar +
              (MvPolynomial.C 5 ^ 2 - MvPolynomial.C 1 - MvPolynomial.C (1 / 100)) := by
              simp only [map_one]; ring
        _ = MvPolynomial.C 5 * xVar ^ 2 - (MvPolynomial.C 5 * 2) * xVar +
              (MvPolynomial.C 5 + MvPolynomial.C (1899 / 100)) := by
            rw [h1]; congr 1; congr 1
            rw [← map_add]; norm_num
        _ = MvPolynomial.C 5 * (xVar - MvPolynomial.C 1) ^ 2 + MvPolynomial.C (1899 / 100) := by
            simp only [map_one]; ring
    · simp only [B_poly, L_o, one_ne_zero, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, h_o, DynamicObstacle.configAt_succ, DynamicObstacle.configAt_zero,
        fam, add_neg_cancel, map_zero, sub_zero]
      refine isSOSPoly_of_quad_coeffs (a := 28) (b := 25 / 56) (c := 111 / 2800)
        (by norm_num) (by norm_num) ?_
      have h1 : (MvPolynomial.C (2 / 5 : ℝ) : MvPolynomial (Fin 1) ℝ) +
          MvPolynomial.C 25 * MvPolynomial.C (1 / 4 : ℝ) -
          MvPolynomial.C 1 - MvPolynomial.C 3 * MvPolynomial.C (1 / 100) =
          MvPolynomial.C 28 * (MvPolynomial.C (25 / 56)) ^ 2 + MvPolynomial.C (111 / 2800) := by
        rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_sub,
          ← map_sub, ← map_add]
        norm_num
      calc MvPolynomial.C (2 / 5 : ℝ) + MvPolynomial.C 25 * (xVar - MvPolynomial.C (1 / 2)) ^ 2 -
            1 - MvPolynomial.C 3 * (MvPolynomial.C (1 / 100) - xVar ^ 2)
          = (MvPolynomial.C 25 + MvPolynomial.C 3) * xVar ^ 2 -
              (MvPolynomial.C 25 * MvPolynomial.C (1 / 2) * 2) * xVar +
              (MvPolynomial.C (2 / 5) + MvPolynomial.C 25 * MvPolynomial.C (1 / 4) -
                MvPolynomial.C 1 - MvPolynomial.C 3 * MvPolynomial.C (1 / 100)) := by
            have hq : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 1) ℝ) ^ 2 =
                MvPolynomial.C (1 / 4 : ℝ) := by
              rw [← map_pow]; norm_num
            rw [← hq]; simp only [map_one]; ring
        _ = MvPolynomial.C 28 * xVar ^ 2 -
              (MvPolynomial.C 28 * MvPolynomial.C (25 / 56) * 2) * xVar +
              (MvPolynomial.C 28 * (MvPolynomial.C (25 / 56)) ^ 2 +
                MvPolynomial.C (111 / 2800)) := by
            rw [h1]; congr 1; congr 1
            · rw [← map_add]; norm_num
            · rw [← map_mul, ← map_mul]; norm_num
        _ = MvPolynomial.C 28 * (xVar - MvPolynomial.C (25 / 56)) ^ 2 +
              MvPolynomial.C (111 / 2800) := by ring
  · refine ⟨fun _ ↦ isSOSPoly_C_of_nonneg (by norm_num), ?_⟩
    simp only [B_poly, one_ne_zero, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, L_0, h_0]
    have hid : -(MvPolynomial.C (2 / 5) +
        MvPolynomial.C 25 * (xVar - MvPolynomial.C (1 / 2)) ^ 2) +
        MvPolynomial.C (2 / 5) - MvPolynomial.C 25 * -((xVar - MvPolynomial.C (1 / 2)) ^ 2) =
        0 := by ring
    rw [hid]; exact isSOSPoly_zero 1
  · intro i hi j; fin_cases j
    simp only [Finset.Icc_self, Finset.mem_singleton] at hi; subst hi
    refine ⟨fun _ ↦ by simp [L_s], ?_⟩
    simp only [B_poly, E_poly, L_s, L_o, one_ne_zero, ↓reduceIte, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, zero_mul, sub_zero, h_o,
      DynamicObstacle.configAt_succ, DynamicObstacle.configAt_zero, fam, add_neg_cancel,
      map_zero]
    refine isSOSPoly_of_quad_coeffs (a := 22) (b := 25 / 44) (c := 61 / 2200)
      (by norm_num) (by norm_num) ?_
    have h1 : (MvPolynomial.C (2 / 5 : ℝ) : MvPolynomial (Fin 1) ℝ) +
        MvPolynomial.C 25 * MvPolynomial.C (1 / 4 : ℝ) +
        MvPolynomial.C (9 / 20) + MvPolynomial.C 3 * MvPolynomial.C (1 / 100) =
        MvPolynomial.C 22 * (MvPolynomial.C (25 / 44)) ^ 2 + MvPolynomial.C (61 / 2200) := by
      rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add,
        ← map_add, ← map_add]
      norm_num
    calc MvPolynomial.C (2 / 5 : ℝ) + MvPolynomial.C 25 * (xVar - MvPolynomial.C (1 / 2)) ^ 2 +
          MvPolynomial.C (9 / 20) + MvPolynomial.C 3 * (MvPolynomial.C (1 / 100) - xVar ^ 2)
        = (MvPolynomial.C 25 - MvPolynomial.C 3) * xVar ^ 2 -
            (MvPolynomial.C 25 * MvPolynomial.C (1 / 2) * 2) * xVar +
            (MvPolynomial.C (2 / 5) + MvPolynomial.C 25 * MvPolynomial.C (1 / 4) +
              MvPolynomial.C (9 / 20) + MvPolynomial.C 3 * MvPolynomial.C (1 / 100)) := by
          have hq : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 1) ℝ) ^ 2 =
              MvPolynomial.C (1 / 4 : ℝ) := by
            rw [← map_pow]; norm_num
          rw [← hq]; ring
      _ = MvPolynomial.C 22 * xVar ^ 2 -
            (MvPolynomial.C 22 * MvPolynomial.C (25 / 44) * 2) * xVar +
            (MvPolynomial.C 22 * (MvPolynomial.C (25 / 44)) ^ 2 +
              MvPolynomial.C (61 / 2200)) := by
          rw [h1]; congr 1; congr 1
          · rw [← map_sub]; norm_num
          · rw [← map_mul, ← map_mul]; norm_num
      _ = MvPolynomial.C 22 * (xVar - MvPolynomial.C (25 / 44)) ^ 2 +
            MvPolynomial.C (61 / 2200) := by ring
  · rw [hps0]; simp only [Finset.Icc_self, Finset.sum_singleton]; norm_num

/-- Counterexample showing that adding `+ L_o^T h_o` in `\eqref{constraint5}`
(`5_timevarying.tex:165`) remains unsound for vector-valued obstacle polynomials `h_o` even after
correcting the obstacle time index from `i` to `H - i` and allowing independent SOS multipliers in
`\eqref{constraint2b}` and `\eqref{constraint5}`. -/
theorem counterexample_oneShotSOS_vectorObstacleSign :
    ∃ (sys : StochasticSystem 1 1) (X_s X₀ : Set (Fin 1 → ℝ))
      (fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1)) (H : ℕ)
      (h_s : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (h_0 : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (h_u : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (h_o : ℕ → Fin 1 → Fin 2 → MvPolynomial (Fin 1) ℝ)
      (B_poly : ℕ → MvPolynomial (Fin 1) ℝ)
      (E_poly : ℕ → MvPolynomial (Fin 1) ℝ)
      (α : ℝ) (β : ℕ → ℝ)
      (L_u : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_0 : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_s : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ)
      (L_o_2b : ℕ → Fin 1 → Fin 2 → MvPolynomial (Fin 1) ℝ)
      (L_o_5 : ℕ → Fin 1 → Fin 2 → MvPolynomial (Fin 1) ℝ),
      IsCompact X_s ∧ X₀ ⊆ X_s ∧ X₀.Nonempty ∧
      Disjoint X₀ (fam.obstacleUnionAt 0) ∧
      SatisfiesAssumption1 sys X_s X₀ fam ∧
      0 ≤ α ∧ (∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      X_s = {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_s l)} ∧
      X₀ = {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_0 l)} ∧
      X_sᶜ ⊆ {x : Fin 1 → ℝ | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_u l)} ∧
      (∀ k ≤ H, ∀ j : Fin 1,
        (fam.obs j).regionAt (fam.o₀ j) k =
          {x : Fin 1 → ℝ | ∀ l : Fin 2, 0 ≤ MvPolynomial.eval x (h_o k j l)}) ∧
      (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ X_s,
        Integrable (fun u ↦ MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1))) sys.p_w ∧
          ∫ u, MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1)) ∂sys.p_w =
            MvPolynomial.eval x (E_poly i)) ∧
      (∀ i ≤ H, IsSOSPoly (B_poly i)) ∧
      (∀ i ≤ H, (∀ l : Fin 1, IsSOSPoly (L_u i l)) ∧
        IsSOSPoly (B_poly i - 1 - ∑ l : Fin 1, L_u i l * h_u l)) ∧
      (∀ i ≤ H, ∀ j : Fin 1, (∀ l : Fin 2, IsSOSPoly (L_o_2b i j l)) ∧
        IsSOSPoly (B_poly i - 1 - ∑ l : Fin 2, L_o_2b i j l * h_o (H - i) j l)) ∧
      ((∀ l : Fin 1, IsSOSPoly (L_0 l)) ∧
        IsSOSPoly (-B_poly H + MvPolynomial.C α - ∑ l : Fin 1, L_0 l * h_0 l)) ∧
      (∀ i ∈ Finset.Icc 1 H, ∀ j : Fin 1,
        (∀ l : Fin 1, IsSOSPoly (L_s i l)) ∧
        (∀ l : Fin 2, IsSOSPoly (L_o_5 i j l)) ∧
        IsSOSPoly (B_poly i - E_poly i + MvPolynomial.C (β i) -
          ∑ l : Fin 1, L_s i l * h_s l + ∑ l : Fin 2, L_o_5 i j l * h_o (H - i) j l)) ∧
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H = 0 ∧
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H <
        1 - (α + ∑ i ∈ Finset.Icc 1 H, β i) := by
  let xVar : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  let sys : StochasticSystem 1 1 :=
    { f := fun _ ↦ fun _ ↦ (2 : ℝ), hf_lipschitz := ⟨0, LipschitzWith.const _⟩
      p_w := Measure.dirac 0, hp_w := Measure.dirac.isProbabilityMeasure }
  let h_s : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1 - xVar ^ 2
  let h_u : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ xVar ^ 2 - 1
  let h_0 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ -(xVar ^ 2)
  let h_o : ℕ → Fin 1 → Fin 2 → MvPolynomial (Fin 1) ℝ :=
    fun _ _ ↦ ![1 - (xVar - MvPolynomial.C 10) ^ 2, 1]
  let X_s : Set (Fin 1 → ℝ) := {x | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_s l)}
  let X₀ : Set (Fin 1 → ℝ) := {x | ∀ l : Fin 1, 0 ≤ MvPolynomial.eval x (h_0 l)}
  let fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1) :=
    { obs := fun _ ↦
        { g := id, hg_lipschitz := ⟨1, LipschitzWith.id⟩
          region := fun o ↦ {x : Fin 1 → ℝ | ∀ l : Fin 2, 0 ≤ MvPolynomial.eval x
            ((![1 - (xVar - MvPolynomial.C (o 0)) ^ 2, 1] : Fin 2 → MvPolynomial (Fin 1) ℝ) l)}
          hregion_compact := fun o ↦ by
            have heq : {x : Fin 1 → ℝ | ∀ l : Fin 2, 0 ≤ MvPolynomial.eval x
                ((![1 - (xVar - MvPolynomial.C (o 0)) ^ 2, 1] :
                  Fin 2 → MvPolynomial (Fin 1) ℝ) l)} =
                {x : Fin 1 → ℝ | o 0 - 1 ≤ x 0 ∧ x 0 ≤ o 0 + 1} := by
              ext x
              simp only [xVar, Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
                Matrix.cons_val_one, map_sub, map_one, map_pow, MvPolynomial.eval_X,
                MvPolynomial.eval_C, zero_le_one, and_true]
              exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩
            rw [heq]; exact isCompact_fin1_Icc (o 0 - 1) (o 0 + 1) }
      o₀ := fun _ _ ↦ (10 : ℝ) }
  let B_poly : ℕ → MvPolynomial (Fin 1) ℝ := fun _ ↦ xVar ^ 2
  let E_poly : ℕ → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.C 4
  let L_u : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ _ ↦ 1
  let L_0 : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1
  let L_s : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ _ ↦ 0
  let L_o_2b : ℕ → Fin 1 → Fin 2 → MvPolynomial (Fin 1) ℝ := fun _ _ ↦ ![1, 0]
  let L_o_5 : ℕ → Fin 1 → Fin 2 → MvPolynomial (Fin 1) ℝ := fun _ _ ↦ ![0, MvPolynomial.C 4]
  have hXs_iv : X_s = {x : Fin 1 → ℝ | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1} := by
    ext x
    simp only [X_s, h_s, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one, map_sub, map_one, map_pow,
      MvPolynomial.eval_X]
    exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩
  have hX0_pt : X₀ = {(0 : Fin 1 → ℝ)} := by
    ext x
    simp only [X₀, h_0, xVar, Set.mem_ofPred_eq, Fin.forall_fin_one, map_neg, map_pow,
      MvPolynomial.eval_X, Left.nonneg_neg_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
    ext i; fin_cases i; exact hx0
  have hps0 : probabilisticSafety sys X_s X₀ fam.obstacleUnionAt 1 = 0 := by
    rw [hX0_pt]
    have h0_safe : (0 : Fin 1 → ℝ) ∈ fam.safeSetAt X_s 0 := by
      rw [DynamicObstacleFamily.mem_safeSetAt, hXs_iv]
      refine ⟨by constructor <;> norm_num, ?_⟩
      simp only [DynamicObstacleFamily.mem_obstacleUnionAt, DynamicObstacle.regionAt_def,
        DynamicObstacle.configAt_zero, fam, xVar, Set.mem_ofPred_eq, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_one, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C, not_exists]
      rintro _ ⟨h, -⟩; norm_num at h
    have h1_unsafe : sys.f ((0 : Fin 1 → ℝ), 0) ∉ fam.safeSetAt X_s 1 := by
      rw [DynamicObstacleFamily.mem_safeSetAt, hXs_iv]
      rintro ⟨⟨-, hle⟩, -⟩; simp only [sys] at hle; norm_num at hle
    exact probabilisticSafety_eq_zero_of_step1_unsafe sys
      (by rw [hXs_iv]; exact measurableSet_fin1_Icc (-1) 1) fam 0 rfl h0_safe h1_unsafe
  refine ⟨sys, X_s, X₀, fam, 1, h_s, h_0, h_u, h_o, B_poly, E_poly, 0, fun _ ↦ 0,
    L_u, L_0, L_s, L_o_2b, L_o_5, ?_, ?_, ?_, ?_, ?_, le_rfl, fun _ _ ↦ le_rfl,
    rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hps0, by rw [hps0]; simp⟩
  · rw [hXs_iv]; exact isCompact_fin1_Icc (-1) 1
  · rw [hX0_pt, hXs_iv]; rintro _ rfl; constructor <;> norm_num
  · rw [hX0_pt]; exact Set.singleton_nonempty 0
  · rw [hX0_pt, Set.disjoint_left]
    rintro _ rfl hxo
    simp only [DynamicObstacleFamily.mem_obstacleUnionAt, DynamicObstacle.regionAt_def,
      DynamicObstacle.configAt_zero, fam, xVar, Set.mem_ofPred_eq, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_one, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C] at hxo
    obtain ⟨_, hj, -⟩ := hxo; norm_num at hj
  · refine
      { hf_poly := isPolynomialMap_iff.mpr ⟨fun _ ↦ MvPolynomial.C 2, fun _ _ ↦ by simp [sys]⟩
        hg_poly := fun _ ↦ isPolynomialMap_iff.mpr
          ⟨fun _ ↦ MvPolynomial.X 0, fun _ i ↦ by fin_cases i; simp [fam]⟩
        hXs_semi := isBasicClosedSemialgebraic_iff.mpr ⟨1, h_s, rfl⟩
        hX0_semi := isBasicClosedSemialgebraic_iff.mpr ⟨1, h_0, rfl⟩
        hXo_semi := fun _ ↦ isBasicClosedSemialgebraic_iff.mpr
          ⟨2, ![1 - (MvPolynomial.X (Fin.castAdd 1 0) - MvPolynomial.X (Fin.natAdd 1 0)) ^ 2, 1], by
            ext z
            simp only [fam, xVar, Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, map_sub, map_one, map_pow, MvPolynomial.eval_X,
              MvPolynomial.eval_C]⟩
        hMGF := hasFiniteMGFInNhds_dirac_zero }
  · intro x hx; rw [hXs_iv] at hx
    simp only [h_u, xVar, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le,
      Fin.forall_fin_one, map_sub, map_pow, map_one, MvPolynomial.eval_X] at hx ⊢
    rcases hx with hlt | hgt <;> nlinarith
  · intro k _ j; ext x
    simp only [DynamicObstacle.regionAt_def, DynamicObstacle.configAt_def, Function.iterate_id,
      id_eq, fam, h_o, Set.mem_ofPred_eq]
  · intro i _ x _
    have hval : ∀ u, MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1)) = 4 := fun _ ↦ by
      simp only [sys, B_poly, xVar, map_pow, MvPolynomial.eval_X]; norm_num
    simp only [hval, E_poly, MvPolynomial.eval_C]
    exact ⟨integrable_const _, by rw [integral_const, Measure.real_def]; simp [sys]⟩
  · intro _ _; exact isSOSPoly_sq _
  · intro _ _
    refine ⟨fun _ ↦ by simpa [L_u] using isSOSPoly_C_of_nonneg zero_le_one, ?_⟩
    simp only [B_poly, L_u, h_u, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul, sub_self]
    exact isSOSPoly_zero 1
  · intro _ _ j; fin_cases j
    refine ⟨fun l ↦ by fin_cases l <;> [simpa [L_o_2b] using isSOSPoly_C_of_nonneg zero_le_one;
      simp [L_o_2b]], ?_⟩
    simp only [B_poly, L_o_2b, h_o, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, add_zero]
    refine isSOSPoly_of_quad_coeffs (a := 2) (b := 5) (c := 48) (by norm_num) (by norm_num) ?_
    have h1 : (MvPolynomial.C 10 : MvPolynomial (Fin 1) ℝ) ^ 2 - 2 =
        MvPolynomial.C 2 * MvPolynomial.C 5 ^ 2 + MvPolynomial.C 48 := by
      have h2 : (2 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
      rw [h2, ← map_pow, ← map_pow, ← map_mul, ← map_sub, ← map_add]; norm_num
    calc xVar ^ 2 - 1 - (1 - (xVar - MvPolynomial.C 10) ^ 2)
        = 2 * xVar ^ 2 - (MvPolynomial.C 10 * 2) * xVar + (MvPolynomial.C 10 ^ 2 - 2) := by ring
      _ = MvPolynomial.C 2 * xVar ^ 2 - (MvPolynomial.C 2 * MvPolynomial.C 5 * 2) * xVar +
            (MvPolynomial.C 2 * MvPolynomial.C 5 ^ 2 + MvPolynomial.C 48) := by
          rw [h1]; congr 1; congr 1
          have h2 : (2 : MvPolynomial (Fin 1) ℝ) = MvPolynomial.C 2 :=
            (map_ofNat MvPolynomial.C 2).symm
          rw [h2, ← map_mul, ← map_mul, ← map_mul]; norm_num
      _ = MvPolynomial.C 2 * (xVar - MvPolynomial.C 5) ^ 2 + MvPolynomial.C 48 := by ring
  · refine ⟨fun _ ↦ by simpa [L_0] using isSOSPoly_C_of_nonneg zero_le_one, ?_⟩
    simp only [B_poly, L_0, h_0, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      map_zero, add_zero, one_mul, sub_neg_eq_add, neg_add_cancel]
    exact isSOSPoly_zero 1
  · intro _ _ j; fin_cases j
    refine ⟨fun _ ↦ by simp [L_s], fun l ↦ by fin_cases l <;> [simp [L_o_5];
      simpa [L_o_5] using isSOSPoly_C_of_nonneg (by norm_num)], ?_⟩
    simp only [B_poly, E_poly, L_s, L_o_5, h_o, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, zero_mul, sub_zero, map_zero, add_zero, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hid : xVar ^ 2 - MvPolynomial.C 4 + (0 + MvPolynomial.C 4) = xVar ^ 2 := by ring
    rw [hid]; exact isSOSPoly_sq _

/-! ### Sharp repaired one-shot SOS certificates (`Theorem 4`, `th:one-shot-certificate`) -/

/-- General repaired one-shot SOS certificate (`Theorem 4`, `th:one-shot-certificate`,
`\eqref{pr:sos-1}`): for arbitrary vector semi-algebraic descriptions of `X_s`, `X₀`, `X_sᶜ`, and
`X_o^j(k)`, evaluating obstacle constraints at the forward-clock index `H - i` in
`\eqref{constraint2b}` and enforcing drift over `X_s` in `\eqref{constraint5}` without adding
`+ L_o^T h_o` certifies `P_s(X_s, X₀, {X_o(k)}_{k=0}^H, H) ≥ 1 - min(α + ∑_{i=1}^H β_i, 1)`. -/
theorem theorem_oneShotSOS_repaired {n w N_o m_s m_0 m_u : ℕ} {p : Fin N_o → ℕ}
    {m_o : Fin N_o → ℕ}
    (sys : StochasticSystem n w) {X_s X₀ : Set (Fin n → ℝ)}
    (hX_s_meas : MeasurableSet X_s) (hX₀_ne : X₀.Nonempty)
    (fam : DynamicObstacleFamily n N_o p) (H : ℕ)
    (h_s : Fin m_s → MvPolynomial (Fin n) ℝ)
    (h_0 : Fin m_0 → MvPolynomial (Fin n) ℝ)
    (h_u : Fin m_u → MvPolynomial (Fin n) ℝ)
    (h_o : ℕ → ∀ j : Fin N_o, Fin (m_o j) → MvPolynomial (Fin n) ℝ)
    (B_poly : ℕ → MvPolynomial (Fin n) ℝ)
    (E_poly : ℕ → MvPolynomial (Fin n) ℝ)
    (α : ℝ) (β : ℕ → ℝ)
    (L_u : ℕ → Fin m_u → MvPolynomial (Fin n) ℝ)
    (L_o : ℕ → ∀ j : Fin N_o, Fin (m_o j) → MvPolynomial (Fin n) ℝ)
    (L_0 : Fin m_0 → MvPolynomial (Fin n) ℝ)
    (L_s : ℕ → Fin m_s → MvPolynomial (Fin n) ℝ)
    (hα : 0 ≤ α) (hβ : ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i)
    (hXs_eq : X_s = {x : Fin n → ℝ | ∀ l : Fin m_s, 0 ≤ MvPolynomial.eval x (h_s l)})
    (hX0_eq : X₀ = {x : Fin n → ℝ | ∀ l : Fin m_0, 0 ≤ MvPolynomial.eval x (h_0 l)})
    (hXu_sub : X_sᶜ ⊆ {x : Fin n → ℝ | ∀ l : Fin m_u, 0 ≤ MvPolynomial.eval x (h_u l)})
    (hXo_eq : ∀ k ≤ H, ∀ j : Fin N_o,
      (fam.obs j).regionAt (fam.o₀ j) k =
        {x : Fin n → ℝ | ∀ l : Fin (m_o j), 0 ≤ MvPolynomial.eval x (h_o k j l)})
    (hE : ∀ i ∈ Finset.Icc 1 H, ∀ x ∈ X_s,
      Integrable (fun u ↦ MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1))) sys.p_w ∧
        ∫ u, MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1)) ∂sys.p_w =
          MvPolynomial.eval x (E_poly i))
    (hc1 : ∀ i ≤ H, IsSOSPoly (B_poly i))
    (hc2 : ∀ i ≤ H, (∀ l : Fin m_u, IsSOSPoly (L_u i l)) ∧
      IsSOSPoly (B_poly i - 1 - ∑ l : Fin m_u, L_u i l * h_u l))
    (hc2b : ∀ i ≤ H, ∀ j : Fin N_o, (∀ l : Fin (m_o j), IsSOSPoly (L_o i j l)) ∧
      IsSOSPoly (B_poly i - 1 - ∑ l : Fin (m_o j), L_o i j l * h_o (H - i) j l))
    (hc3 : (∀ l : Fin m_0, IsSOSPoly (L_0 l)) ∧
      IsSOSPoly (-B_poly H + MvPolynomial.C α - ∑ l : Fin m_0, L_0 l * h_0 l))
    (hc5 : ∀ i ∈ Finset.Icc 1 H, (∀ l : Fin m_s, IsSOSPoly (L_s i l)) ∧
      IsSOSPoly (B_poly i - E_poly i + MvPolynomial.C (β i) - ∑ l : Fin m_s, L_s i l * h_s l)) :
    1 - min (α + ∑ i ∈ Finset.Icc 1 H, β i) 1 ≤
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H := by
  have hSBF : IsTimeVaryingSBF sys X_s X₀ fam H
      (fun i x ↦ MvPolynomial.eval x (B_poly i)) α β :=
    IsTimeVaryingSBF.of_drift_on_safeSet hα hβ
      (fun i _ ↦ continuous_eval_mvPolynomial (B_poly i))
      (fun i hi x ↦ isSOSPoly_eval_nonneg (hc1 i hi) x)
      (fun i hi x hx ↦ by
        rw [DynamicObstacleFamily.mem_unsafeSetAt] at hx
        rcases hx with hx_out | hx_obs
        · have hnonneg := cor_sosp1_repaired h_u (B_poly i - 1) (L_u i)
            (hc2 i hi).1 (hc2 i hi).2 x (hXu_sub hx_out)
          simp only [map_sub, map_one] at hnonneg; linarith
        · obtain ⟨j, hj⟩ := (fam.mem_obstacleUnionAt (H - i) x).mp hx_obs
          rw [hXo_eq (H - i) (Nat.sub_le H i) j] at hj
          have hnonneg := cor_sosp1_repaired (h_o (H - i) j) (B_poly i - 1) (L_o i j)
            (hc2b i hi j).1 (hc2b i hi j).2 x hj
          simp only [map_sub, map_one] at hnonneg; linarith)
      (fun x hx ↦ by
        rw [hX0_eq] at hx
        have hnonneg := cor_sosp1_repaired h_0 (-B_poly H + MvPolynomial.C α) L_0
          hc3.1 hc3.2 x hx
        simp only [map_add, map_neg, MvPolynomial.eval_C] at hnonneg; linarith)
      (fun i hi x hx ↦ by
        obtain ⟨hint, heq⟩ := hE i hi x hx
        refine ⟨hint, ?_⟩
        rw [hXs_eq] at hx
        have hnonneg := cor_sosp1_repaired h_s (B_poly i - E_poly i + MvPolynomial.C (β i)) (L_s i)
          (hc5 i hi).1 (hc5 i hi).2 x hx
        simp only [map_add, map_sub, MvPolynomial.eval_C] at hnonneg; linarith)
  exact theorem_timeVarying_repaired sys hX_s_meas hX₀_ne hSBF

/-- Unclipped form of `theorem_oneShotSOS_repaired`. -/
theorem theorem_oneShotSOS_repaired_sub {n w N_o m_s m_0 m_u : ℕ} {p : Fin N_o → ℕ}
    {m_o : Fin N_o → ℕ}
    (sys : StochasticSystem n w) {X_s X₀ : Set (Fin n → ℝ)}
    (hX_s_meas : MeasurableSet X_s) (hX₀_ne : X₀.Nonempty)
    (fam : DynamicObstacleFamily n N_o p) (H : ℕ)
    (h_s : Fin m_s → MvPolynomial (Fin n) ℝ)
    (h_0 : Fin m_0 → MvPolynomial (Fin n) ℝ)
    (h_u : Fin m_u → MvPolynomial (Fin n) ℝ)
    (h_o : ℕ → ∀ j : Fin N_o, Fin (m_o j) → MvPolynomial (Fin n) ℝ)
    (B_poly : ℕ → MvPolynomial (Fin n) ℝ)
    (E_poly : ℕ → MvPolynomial (Fin n) ℝ)
    (α : ℝ) (β : ℕ → ℝ)
    (L_u : ℕ → Fin m_u → MvPolynomial (Fin n) ℝ)
    (L_o : ℕ → ∀ j : Fin N_o, Fin (m_o j) → MvPolynomial (Fin n) ℝ)
    (L_0 : Fin m_0 → MvPolynomial (Fin n) ℝ)
    (L_s : ℕ → Fin m_s → MvPolynomial (Fin n) ℝ)
    (hα : 0 ≤ α) (hβ : ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i)
    (hXs_eq : X_s = {x : Fin n → ℝ | ∀ l : Fin m_s, 0 ≤ MvPolynomial.eval x (h_s l)})
    (hX0_eq : X₀ = {x : Fin n → ℝ | ∀ l : Fin m_0, 0 ≤ MvPolynomial.eval x (h_0 l)})
    (hXu_sub : X_sᶜ ⊆ {x : Fin n → ℝ | ∀ l : Fin m_u, 0 ≤ MvPolynomial.eval x (h_u l)})
    (hXo_eq : ∀ k ≤ H, ∀ j : Fin N_o,
      (fam.obs j).regionAt (fam.o₀ j) k =
        {x : Fin n → ℝ | ∀ l : Fin (m_o j), 0 ≤ MvPolynomial.eval x (h_o k j l)})
    (hE : ∀ i ∈ Finset.Icc 1 H, ∀ x ∈ X_s,
      Integrable (fun u ↦ MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1))) sys.p_w ∧
        ∫ u, MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1)) ∂sys.p_w =
          MvPolynomial.eval x (E_poly i))
    (hc1 : ∀ i ≤ H, IsSOSPoly (B_poly i))
    (hc2 : ∀ i ≤ H, (∀ l : Fin m_u, IsSOSPoly (L_u i l)) ∧
      IsSOSPoly (B_poly i - 1 - ∑ l : Fin m_u, L_u i l * h_u l))
    (hc2b : ∀ i ≤ H, ∀ j : Fin N_o, (∀ l : Fin (m_o j), IsSOSPoly (L_o i j l)) ∧
      IsSOSPoly (B_poly i - 1 - ∑ l : Fin (m_o j), L_o i j l * h_o (H - i) j l))
    (hc3 : (∀ l : Fin m_0, IsSOSPoly (L_0 l)) ∧
      IsSOSPoly (-B_poly H + MvPolynomial.C α - ∑ l : Fin m_0, L_0 l * h_0 l))
    (hc5 : ∀ i ∈ Finset.Icc 1 H, (∀ l : Fin m_s, IsSOSPoly (L_s i l)) ∧
      IsSOSPoly (B_poly i - E_poly i + MvPolynomial.C (β i) - ∑ l : Fin m_s, L_s i l * h_s l)) :
    1 - (α + ∑ i ∈ Finset.Icc 1 H, β i) ≤
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H :=
  le_trans (by linarith [min_le_left (α + ∑ i ∈ Finset.Icc 1 H, β i) 1])
    (theorem_oneShotSOS_repaired sys hX_s_meas hX₀_ne fam H h_s h_0 h_u h_o B_poly
      E_poly α β L_u L_o L_0 L_s hα hβ hXs_eq hX0_eq hXu_sub hXo_eq hE hc1 hc2 hc2b hc3 hc5)

/-- Sharper repaired one-shot SOS certificate for scalar obstacle descriptions
`X_o^j(k) = {x | h_{o,k}^j(x) ≥ 0}` with `0 < N_o`: because `x ∉ X_o^j(H - i)` implies
`h_{o, H - i}^j(x) < 0`, including `+ L_{o,drift,i}^j * h_{o, H - i}^j` in `\eqref{constraint5}`
for an independent SOS multiplier `L_{o,drift,i}^j` soundly enforces the drift condition on
`X_s \ X_o(H - i)`. -/
theorem theorem_oneShotSOS_repaired_scalarObstacle {n w N_o m_s m_0 m_u : ℕ}
    {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) {X_s X₀ : Set (Fin n → ℝ)}
    (hX_s_meas : MeasurableSet X_s) (hX₀_ne : X₀.Nonempty)
    (fam : DynamicObstacleFamily n N_o p) (hNo : 0 < N_o) (H : ℕ)
    (h_s : Fin m_s → MvPolynomial (Fin n) ℝ)
    (h_0 : Fin m_0 → MvPolynomial (Fin n) ℝ)
    (h_u : Fin m_u → MvPolynomial (Fin n) ℝ)
    (h_o : ℕ → Fin N_o → MvPolynomial (Fin n) ℝ)
    (B_poly : ℕ → MvPolynomial (Fin n) ℝ)
    (E_poly : ℕ → MvPolynomial (Fin n) ℝ)
    (α : ℝ) (β : ℕ → ℝ)
    (L_u : ℕ → Fin m_u → MvPolynomial (Fin n) ℝ)
    (L_o_unsafe : ℕ → Fin N_o → MvPolynomial (Fin n) ℝ)
    (L_o_drift : ℕ → Fin N_o → MvPolynomial (Fin n) ℝ)
    (L_0 : Fin m_0 → MvPolynomial (Fin n) ℝ)
    (L_s : ℕ → Fin N_o → Fin m_s → MvPolynomial (Fin n) ℝ)
    (hα : 0 ≤ α) (hβ : ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i)
    (hXs_eq : X_s = {x : Fin n → ℝ | ∀ l : Fin m_s, 0 ≤ MvPolynomial.eval x (h_s l)})
    (hX0_eq : X₀ = {x : Fin n → ℝ | ∀ l : Fin m_0, 0 ≤ MvPolynomial.eval x (h_0 l)})
    (hXu_sub : X_sᶜ ⊆ {x : Fin n → ℝ | ∀ l : Fin m_u, 0 ≤ MvPolynomial.eval x (h_u l)})
    (hXo_eq : ∀ k ≤ H, ∀ j : Fin N_o,
      (fam.obs j).regionAt (fam.o₀ j) k =
        {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x (h_o k j)})
    (hE : ∀ i ∈ Finset.Icc 1 H, ∀ x ∈ X_s,
      Integrable (fun u ↦ MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1))) sys.p_w ∧
        ∫ u, MvPolynomial.eval (sys.f (x, u)) (B_poly (i - 1)) ∂sys.p_w =
          MvPolynomial.eval x (E_poly i))
    (hc1 : ∀ i ≤ H, IsSOSPoly (B_poly i))
    (hc2 : ∀ i ≤ H, (∀ l : Fin m_u, IsSOSPoly (L_u i l)) ∧
      IsSOSPoly (B_poly i - 1 - ∑ l : Fin m_u, L_u i l * h_u l))
    (hc2b : ∀ i ≤ H, ∀ j : Fin N_o, IsSOSPoly (L_o_unsafe i j) ∧
      IsSOSPoly (B_poly i - 1 - L_o_unsafe i j * h_o (H - i) j))
    (hc3 : (∀ l : Fin m_0, IsSOSPoly (L_0 l)) ∧
      IsSOSPoly (-B_poly H + MvPolynomial.C α - ∑ l : Fin m_0, L_0 l * h_0 l))
    (hc5 : ∀ i ∈ Finset.Icc 1 H, ∀ j : Fin N_o,
      (∀ l : Fin m_s, IsSOSPoly (L_s i j l)) ∧ IsSOSPoly (L_o_drift i j) ∧
      IsSOSPoly (B_poly i - E_poly i + MvPolynomial.C (β i) -
        ∑ l : Fin m_s, L_s i j l * h_s l + L_o_drift i j * h_o (H - i) j)) :
    1 - min (α + ∑ i ∈ Finset.Icc 1 H, β i) 1 ≤
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H := by
  let j₀ : Fin N_o := ⟨0, hNo⟩
  have hSBF : IsTimeVaryingSBF sys X_s X₀ fam H
      (fun i x ↦ MvPolynomial.eval x (B_poly i)) α β :=
    { hα := hα, hβ := hβ
      hB_cont := fun i _ ↦ continuous_eval_mvPolynomial (B_poly i)
      hnonneg := fun i hi x ↦ isSOSPoly_eval_nonneg (hc1 i hi) x
      hunsafe := fun i hi x hx ↦ by
        rw [DynamicObstacleFamily.mem_unsafeSetAt] at hx
        rcases hx with hx_out | hx_obs
        · have hnonneg := cor_sosp1_repaired h_u (B_poly i - 1) (L_u i)
            (hc2 i hi).1 (hc2 i hi).2 x (hXu_sub hx_out)
          simp only [map_sub, map_one] at hnonneg; linarith
        · obtain ⟨j, hj⟩ := (fam.mem_obstacleUnionAt (H - i) x).mp hx_obs
          rw [hXo_eq (H - i) (Nat.sub_le H i) j] at hj
          have hnonneg := cor_sosp1_repaired (fun _ : Fin 1 ↦ h_o (H - i) j)
            (B_poly i - 1) (fun _ : Fin 1 ↦ L_o_unsafe i j)
            (fun _ ↦ (hc2b i hi j).1) (by simpa using (hc2b i hi j).2) x (fun _ ↦ hj)
          simp only [map_sub, map_one] at hnonneg; linarith
      hinit := fun x hx ↦ by
        rw [hX0_eq] at hx
        have hnonneg := cor_sosp1_repaired h_0 (-B_poly H + MvPolynomial.C α) L_0
          hc3.1 hc3.2 x hx
        simp only [map_add, map_neg, MvPolynomial.eval_C] at hnonneg; linarith
      hdrift := fun i hi x hx ↦ by
        rw [DynamicObstacleFamily.mem_safeSetAt] at hx
        obtain ⟨hx_Xs, hx_not_obs⟩ := hx
        obtain ⟨hint, heq⟩ := hE i hi x hx_Xs
        refine ⟨hint, ?_⟩
        have hx_not_j₀ : x ∉ (fam.obs j₀).regionAt (fam.o₀ j₀) (H - i) := fun hm ↦
          hx_not_obs ((fam.mem_obstacleUnionAt (H - i) x).mpr ⟨j₀, hm⟩)
        rw [hXo_eq (H - i) (Nat.sub_le H i) j₀] at hx_not_j₀
        simp only [Set.mem_ofPred_eq, not_le] at hx_not_j₀
        obtain ⟨hLs, hLo_sos, hpoly_sos⟩ := hc5 i hi j₀
        have heval_sos := isSOSPoly_eval_nonneg hpoly_sos x
        simp only [map_add, map_sub, map_sum, map_mul, MvPolynomial.eval_C] at heval_sos
        rw [hXs_eq] at hx_Xs
        have hsum_nonneg : 0 ≤ ∑ l : Fin m_s,
            MvPolynomial.eval x (L_s i j₀ l) * MvPolynomial.eval x (h_s l) :=
          Finset.sum_nonneg fun l _ ↦
            mul_nonneg (isSOSPoly_eval_nonneg (hLs l) x) (hx_Xs l)
        have hobs_nonpos :
            MvPolynomial.eval x (L_o_drift i j₀) * MvPolynomial.eval x (h_o (H - i) j₀) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (isSOSPoly_eval_nonneg hLo_sos x) hx_not_j₀.le
        linarith }
  exact theorem_timeVarying_repaired sys hX_s_meas hX₀_ne hSBF

/-! ### Closed-loop state-feedback control (`Remark 3`, `5_timevarying.tex:182-191`) -/

/-- Closed-loop autonomous `StochasticSystem` obtained by closing a controlled stochastic
system `x_{k+1} = f_ctrl(x_k, u_k, w_k)` with a Lipschitz state-feedback policy `u_k = π(x_k)`
(`Remark 3`, `5_timevarying.tex:182-191`). -/
def closedLoopSystem {n m w : ℕ}
    (f_ctrl : (Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ) → (Fin n → ℝ))
    (hf_lipschitz : ∃ K_f : NNReal, LipschitzWith K_f f_ctrl)
    (p_w : Measure (Fin w → ℝ)) [hp_w : IsProbabilityMeasure p_w]
    (π : (Fin n → ℝ) → (Fin m → ℝ))
    (hπ_lipschitz : ∃ K_π : NNReal, LipschitzWith K_π π) :
    StochasticSystem n w where
  f := fun xw ↦ f_ctrl (xw.1, π xw.1, xw.2)
  hf_lipschitz := by
    obtain ⟨K_f, hK_f⟩ := hf_lipschitz
    obtain ⟨K_π, hK_π⟩ := hπ_lipschitz
    have hfst : LipschitzWith 1 (fun xw : (Fin n → ℝ) × (Fin w → ℝ) ↦ xw.1) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [NNReal.coe_one, one_mul, Prod.dist_eq]; exact le_max_left _ _
    have hsnd : LipschitzWith 1 (fun xw : (Fin n → ℝ) × (Fin w → ℝ) ↦ xw.2) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [NNReal.coe_one, one_mul, Prod.dist_eq]; exact le_max_right _ _
    exact ⟨K_f * max 1 (max (K_π * 1) 1),
      hK_f.comp (hfst.prodMk ((hK_π.comp hfst).prodMk hsnd))⟩
  p_w := p_w
  hp_w := hp_w

/-- State-transition vector field of `closedLoopSystem`. -/
@[simp]
theorem closedLoopSystem_f {n m w : ℕ}
    (f_ctrl : (Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ) → (Fin n → ℝ))
    (hf_lipschitz : ∃ K_f : NNReal, LipschitzWith K_f f_ctrl)
    (p_w : Measure (Fin w → ℝ)) [IsProbabilityMeasure p_w]
    (π : (Fin n → ℝ) → (Fin m → ℝ))
    (hπ_lipschitz : ∃ K_π : NNReal, LipschitzWith K_π π) (xw) :
    (closedLoopSystem f_ctrl hf_lipschitz p_w π hπ_lipschitz).f xw =
      f_ctrl (xw.1, π xw.1, xw.2) := by
  unfold closedLoopSystem
  rfl

/-- Disturbance distribution of `closedLoopSystem`. -/
@[simp]
theorem closedLoopSystem_p_w {n m w : ℕ}
    (f_ctrl : (Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ) → (Fin n → ℝ))
    (hf_lipschitz : ∃ K_f : NNReal, LipschitzWith K_f f_ctrl)
    (p_w : Measure (Fin w → ℝ)) [IsProbabilityMeasure p_w]
    (π : (Fin n → ℝ) → (Fin m → ℝ))
    (hπ_lipschitz : ∃ K_π : NNReal, LipschitzWith K_π π) :
    (closedLoopSystem f_ctrl hf_lipschitz p_w π hπ_lipschitz).p_w = p_w := by
  unfold closedLoopSystem
  rfl

/-- Closed-loop safety verification via time-varying stochastic barrier certificates
(`Remark 3`, `5_timevarying.tex:182-191`): any `IsTimeVaryingSBF` for the closed-loop system
under feedback policy `π` certifies `P_s(X_s, X₀, {X_o(k)}_{k=0}^H, H) ≥
  1 - min(α + ∑_{i=1}^H β_i, 1)`. -/
theorem theorem_timeVarying_closedLoopControl {n m w N_o : ℕ} {p : Fin N_o → ℕ}
    (f_ctrl : (Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ) → (Fin n → ℝ))
    (hf_lipschitz : ∃ K_f : NNReal, LipschitzWith K_f f_ctrl)
    (p_w : Measure (Fin w → ℝ)) [IsProbabilityMeasure p_w]
    (π : (Fin n → ℝ) → (Fin m → ℝ))
    (hπ_lipschitz : ∃ K_π : NNReal, LipschitzWith K_π π)
    {X_s X₀ : Set (Fin n → ℝ)} (hX_s : MeasurableSet X_s) (hX₀_ne : X₀.Nonempty)
    {fam : DynamicObstacleFamily n N_o p} {H : ℕ}
    {B : ℕ → (Fin n → ℝ) → ℝ} {α : ℝ} {β : ℕ → ℝ}
    (hB : IsTimeVaryingSBF (closedLoopSystem f_ctrl hf_lipschitz p_w π hπ_lipschitz)
      X_s X₀ fam H B α β) :
    1 - min (α + ∑ i ∈ Finset.Icc 1 H, β i) 1 ≤
      probabilisticSafety (closedLoopSystem f_ctrl hf_lipschitz p_w π hπ_lipschitz)
        X_s X₀ fam.obstacleUnionAt H :=
  theorem_timeVarying_repaired (closedLoopSystem f_ctrl hf_lipschitz p_w π hπ_lipschitz)
    hX_s hX₀_ne hB

end Papers.arxiv_2604_20208
