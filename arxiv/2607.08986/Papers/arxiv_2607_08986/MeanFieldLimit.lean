module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph K. Miller, "A Formalization of the
   Mean-Field Derivation of the Vlasov Equation", arXiv:2607.08986 (v2),
   https://arxiv.org/abs/2607.08986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08986.DobrushinStability
public import Papers.arxiv_2607_08986.NewtonFlow
public import Papers.arxiv_2607_08986.WellPosedness

/-!
# Per-Window Uniqueness and the Mean-Field Limit

This module establishes per-window uniqueness of Lagrangian Vlasov solutions for arbitrary
gradient Lipschitz constants (`vlasovWellPosedness_uniqueness`), specializes global
well-posedness to the quadratic potential $L = 2$ (`vlasovWellPosedness_at_L_eq_two`), proves
automatic moment propagation (`hasFiniteFirstMoment_of_isLagrangianVlasovSolutionOn`), and derives
the mean-field limit from $N$-particle Newton dynamics in `wasserstein1`
(`DobrushinStabilityEstimate`, `dobrushinStabilityEstimate_empiricalMeasureCurve`,
`dobrushinStabilityEstimate_empiricalMeasureCurve_of_isNewtonSolution`,
`meanFieldLimit_of_dobrushinStabilityEstimate`, `meanFieldLimit_of_isNewtonSolution`,
`meanFieldLimit`, `meanFieldLimit_exists`, `meanFieldLimit_nonvacuous`) from Joseph K. Miller,
*A Formalization of the Mean-Field Derivation of the Vlasov Equation* (`arXiv:2607.08986v2`).

## Main declarations

* `Papers.arxiv_2607_08986.vlasovWellPosedness_uniqueness`: per-window uniqueness of
  Lagrangian Vlasov solutions with finite first moments for arbitrary $L \ge 0$.
* `Papers.arxiv_2607_08986.vlasovWellPosedness_at_L_eq_two`: explicit instantiation of
  `vlasovWellPosedness` at `quadPotential 2` ($L = 2$).
* `Papers.arxiv_2607_08986.hasFiniteFirstMoment_of_isLagrangianVlasovSolutionOn`: automatic
  first-moment propagation along any windowed Lagrangian Vlasov solution.
* `Papers.arxiv_2607_08986.DobrushinStabilityEstimate`,
  `Papers.arxiv_2607_08986.dobrushinStabilityEstimate_empiricalMeasureCurve_of_isNewtonSolution`,
  `Papers.arxiv_2607_08986.dobrushinStabilityEstimate_empiricalMeasureCurve`,
  `Papers.arxiv_2607_08986.meanFieldLimit_of_dobrushinStabilityEstimate`,
  `Papers.arxiv_2607_08986.meanFieldLimit_of_isNewtonSolution`,
  `Papers.arxiv_2607_08986.meanFieldLimit`, and
  `Papers.arxiv_2607_08986.meanFieldLimit_exists`: conditional and unconditional mean-field
  limit theorems on $[0, T]$, with `isNewtonSolution_newtonFlow` discharging the $N$-particle
  Newton ODE solution hypothesis from initial particle data $(x_0, v_0)$ under `[AssW W]`.
* `Papers.arxiv_2607_08986.meanFieldLimit_nonvacuous`: non-degenerate two-point balanced initial
  datum witness for `quadPotential 1` in $d = 1$.

## Source correspondence

* Section 1.3, Theorem 1.3 (`\label{thm:wp}`), Section 3.3 lines 895–897, and Appendix A
  lines 1270–1278 -> `vlasovWellPosedness_uniqueness`, `vlasovWellPosedness_at_L_eq_two`
* Section 1.3, Corollary 1.6 (`\label{cor:mfl}`), Section 3.3 lines 935–942, and Appendix A
  lines 1298–1313 -> `DobrushinStabilityEstimate`,
  `dobrushinStabilityEstimate_empiricalMeasureCurve_of_isNewtonSolution`,
  `dobrushinStabilityEstimate_empiricalMeasureCurve`,
  `meanFieldLimit_of_dobrushinStabilityEstimate`, `meanFieldLimit_of_isNewtonSolution`,
  `meanFieldLimit`, `meanFieldLimit_exists`, `meanFieldLimit_nonvacuous`
-/

public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_08986

/-! ### Per-Window Uniqueness and Quadratic Specialization -/

/-- **Per-window uniqueness of Lagrangian Vlasov solutions.** Any two windowed Lagrangian Vlasov
solutions $f, g$ on $[0, T_{\mathrm{target}}]$ ($0 < T_{\mathrm{target}}$) with finite first moments
and the same initial datum $f(0) = f_0 = g(0)$ coincide at every $t \in [0, T_{\mathrm{target}}]$,
for every potential $W$ satisfying `AssW W` (including degenerate $L = 0$). -/
theorem vlasovWellPosedness_uniqueness {d : ℕ} (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (f₀ : Measure (PhaseSpace d))
    (T_target : ℝ) (hT : 0 < T_target)
    (f g : ℝ → Measure (PhaseSpace d))
    (hf₀_eq : f 0 = f₀) (hg₀_eq : g 0 = f₀)
    (hf_sol : IsLagrangianVlasovSolutionOn gradW f T_target)
    (hg_sol : IsLagrangianVlasovSolutionOn gradW g T_target)
    (hf_mom : ∀ t ∈ Set.Icc (0 : ℝ) T_target, HasFiniteFirstMoment (f t))
    (hg_mom : ∀ t ∈ Set.Icc (0 : ℝ) T_target, HasFiniteFirstMoment (g t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T_target, f t = g t := by
  obtain ⟨L, hL_grad⟩ := AssW.exists_lipschitzWith_gradient W
  have hL : LipschitzWith L gradW := by rwa [show gradW = gradient W from funext hgradW]
  intro t ht
  have hdob := dobrushinOn gradW L hL hT.le f g hf_sol hg_sol hf_mom hg_mom t ht
  have h0_zero : wasserstein1 (f 0) (g 0) = 0 := by
    rw [hf₀_eq, hg₀_eq]
    exact wasserstein1_self f₀
  rw [h0_zero, mul_zero, nonpos_iff_eq_zero] at hdob
  have : IsProbabilityMeasure (f t) := (hf_mom t ht).isProbabilityMeasure
  have : IsProbabilityMeasure (g t) := (hg_mom t ht).isProbabilityMeasure
  exact (wasserstein1_eq_zero_iff (f t) (g t)).mp hdob

/-- Concrete specialization of `vlasovWellPosedness` to the quadratic interaction potential
`quadPotential 2` with gradient Lipschitz constant $L = 2$ (exceeding the unweighted threshold
$L T < 1/2$ on $[0, 1]$). -/
theorem vlasovWellPosedness_at_L_eq_two {d : ℕ}
    (f₀ : Measure (PhaseSpace d)) (hf₀ : HasFiniteFirstMoment f₀) :
    ∃ f : ℝ → Measure (PhaseSpace d),
      f 0 = f₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasFiniteFirstMoment (f t)) ∧
      (∀ T_target : ℝ, 0 < T_target →
        IsLagrangianVlasovSolutionOn (gradient (quadPotential (d := d) 2)) f T_target) ∧
      (∀ g : PhaseSpace d → ℝ, Continuous g → Bornology.IsBounded (Set.range g) →
        ContinuousOn (fun t ↦ ∫ z, g z ∂f t) (Set.Ici 0)) :=
  vlasovWellPosedness (quadPotential (d := d) 2) (gradient (quadPotential (d := d) 2))
    (fun _ ↦ rfl) (Real.toNNReal |2|) (lipschitzWith_gradient_quadPotential 2) f₀ hf₀

/-! ### Moment Propagation and the Mean-Field Limit -/

/-- Any windowed Lagrangian Vlasov solution on $[0, T]$ starting from $f(0) \in \mathcal{P}_1$
automatically has finite first moment at every $t \in [0, T]$. -/
theorem hasFiniteFirstMoment_of_isLagrangianVlasovSolutionOn {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {f : ℝ → Measure (PhaseSpace d)} {T : ℝ}
    (hf_sol : IsLagrangianVlasovSolutionOn gradW f T)
    (hf₀ : HasFiniteFirstMoment (f 0)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t) := by
  rcases (isLagrangianVlasovSolutionOn_def gradW f T).1 hf_sol with
    ⟨_, charX, charV, hflow, hmap, hmeas⟩
  have : IsProbabilityMeasure (f 0) := hf₀.isProbabilityMeasure
  have hρ_prob : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (spatialMarginal (f t)) := by
    intro t ht
    have : IsProbabilityMeasure (f t) := by
      rw [hmap t ht]
      exact ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas t ht) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    rw [spatialMarginal_def]
    exact ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  intro t ht
  rw [hmap t ht]
  exact hasFiniteFirstMoment_map_of_isCharacteristicFlowOn hL hflow hρ_prob hf₀ ht

/-- Global exponential stability estimate at rate $C \in \mathbb{R}$ comparing two curves of
phase-space measures on $[0, \infty)$:
$W_1(f_t, g_t) \le e^{C t} W_1(f_0, g_0)$ for all $t \ge 0$. -/
def DobrushinStabilityEstimate {d : ℕ} (f g : ℝ → Measure (PhaseSpace d)) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    wasserstein1 (f t) (g t) ≤ ENNReal.ofReal (Real.exp (C * t)) * wasserstein1 (f 0) (g 0)

/-- Unfolding characterization for `DobrushinStabilityEstimate`. -/
theorem dobrushinStabilityEstimate_def {d : ℕ}
    (f g : ℝ → Measure (PhaseSpace d)) (C : ℝ) :
    DobrushinStabilityEstimate f g C ↔
      ∀ t : ℝ, 0 ≤ t →
        wasserstein1 (f t) (g t) ≤
          ENNReal.ofReal (Real.exp (C * t)) * wasserstein1 (f 0) (g 0) := by rfl

/-- Under `AssW W`, any global Lagrangian Vlasov solution $f$ with $f(0) \in \mathcal{P}_1$
satisfies `DobrushinStabilityEstimate` against the empirical measure curve of any given
$N$-particle Newton solution $(X, V)$ ($N > 0$) with uniform rate $C = 2 \max(1, L)$. -/
theorem dobrushinStabilityEstimate_empiricalMeasureCurve_of_isNewtonSolution {d : ℕ}
    (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (L : NNReal) (hL : LipschitzWith L gradW)
    {N : ℕ} (hN : 0 < N) {X V : ℝ → Fin N → PhysSpace d}
    (hSol : IsNewtonSolution N gradW X V)
    (f : ℝ → Measure (PhaseSpace d))
    (hf_sol : IsLagrangianVlasovSolution gradW f)
    (hf₀ : HasFiniteFirstMoment (f 0)) :
    DobrushinStabilityEstimate (empiricalMeasureCurve N X V) f (2 * max 1 (L : ℝ)) := by
  intro t ht
  have hN_sol :=
    (isLagrangianVlasovSolution_empiricalMeasureCurve hN W gradW hgradW hL hSol)
      |>.isLagrangianVlasovSolutionOn t
  have hN_mom : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasFiniteFirstMoment (empiricalMeasureCurve N X V s) := fun s _ ↦ by
    rw [empiricalMeasureCurve_apply]
    exact hasFiniteFirstMoment_empiricalMeasure hN (X s) (V s)
  have hf_sol_t := hf_sol.isLagrangianVlasovSolutionOn t
  have hf_mom_t := hasFiniteFirstMoment_of_isLagrangianVlasovSolutionOn hL hf_sol_t hf₀
  exact dobrushinOn gradW L hL ht (empiricalMeasureCurve N X V) f
    hN_sol hf_sol_t hN_mom hf_mom_t t ⟨ht, le_rfl⟩

/-- Under `AssW W`, any global Lagrangian Vlasov solution $f$ with $f(0) \in \mathcal{P}_1$
satisfies `DobrushinStabilityEstimate` against the empirical measure curve
`newtonEmpiricalMeasureCurve N gradW x₀ v₀` constructed from any initial particle data
$(x_0, v_0)$ ($N > 0$), with uniform rate $C = 2 \max(1, L)$. -/
theorem dobrushinStabilityEstimate_empiricalMeasureCurve {d : ℕ}
    (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (L : NNReal) (hL : LipschitzWith L gradW)
    {N : ℕ} (hN : 0 < N) (x₀ v₀ : Fin N → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d))
    (hf_sol : IsLagrangianVlasovSolution gradW f)
    (hf₀ : HasFiniteFirstMoment (f 0)) :
    DobrushinStabilityEstimate (newtonEmpiricalMeasureCurve N gradW x₀ v₀) f
      (2 * max 1 (L : ℝ)) := by
  have heq : newtonEmpiricalMeasureCurve N gradW x₀ v₀ =
      empiricalMeasureCurve N (newtonX N gradW x₀ v₀) (newtonV N gradW x₀ v₀) :=
    funext (newtonEmpiricalMeasureCurve_def N gradW x₀ v₀)
  rw [heq]
  exact dobrushinStabilityEstimate_empiricalMeasureCurve_of_isNewtonSolution W gradW hgradW L hL hN
    (isNewtonSolution_newtonFlow N hL x₀ v₀) f hf_sol hf₀

/-- Conditional mean-field limit corollary: given a uniform-in-$N$ `DobrushinStabilityEstimate`
at rate $C \in \mathbb{R}$ and initial convergence $W_1(\mu^N_0, f_0) \to 0$ as $N \to \infty$,
the uniform-in-time supremum $\sup_{t \in [0, T]} W_1(\mu^N_t, f_t)$ converges to $0$ as
$N \to \infty$. -/
theorem meanFieldLimit_of_dobrushinStabilityEstimate {d : ℕ}
    {f₀ : Measure (PhaseSpace d)}
    {X V : (N : ℕ) → ℝ → Fin N → PhysSpace d}
    (f : ℝ → Measure (PhaseSpace d)) (hf₀_eq : f 0 = f₀)
    (C : ℝ)
    (hdob : ∀ N, 0 < N → DobrushinStabilityEstimate (empiricalMeasureCurve N (X N) (V N)) f C)
    (hconv₀ : Filter.Tendsto
      (fun N ↦ wasserstein1 (empiricalMeasure N (X N 0) (V N 0)) f₀)
      Filter.atTop (nhds 0))
    (T : ℝ) :
    Filter.Tendsto
      (fun N ↦ ⨆ t ∈ Set.Icc (0 : ℝ) T,
        wasserstein1 (empiricalMeasureCurve N (X N) (V N) t) (f t))
      Filter.atTop (nhds 0) := by
  let B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (max C 0 * max T 0))
  have hupper : Filter.Tendsto
      (fun N ↦ B * wasserstein1 (empiricalMeasure N (X N 0) (V N 0)) f₀)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hconv₀ (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine iSup₂_le fun t ht ↦ ?_
  have h1 := hdob N hN t ht.1
  rw [empiricalMeasureCurve_apply, empiricalMeasureCurve_apply, hf₀_eq] at h1
  have hCt_le : C * t ≤ max C 0 * max T 0 := by
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have ht_le : t ≤ max T 0 := ht.2.trans (le_max_left T 0)
    calc C * t ≤ max C 0 * t := mul_le_mul_of_nonneg_right hC_le ht.1
      _ ≤ max C 0 * max T 0 := mul_le_mul_of_nonneg_left ht_le (le_max_right C 0)
  have hexp : Real.exp (C * t) ≤ Real.exp (max C 0 * max T 0) :=
    Real.exp_le_exp.mpr hCt_le
  rw [empiricalMeasureCurve_apply]
  exact h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hexp) zero_le)

/-- Mean-field limit for a given sequence of $N$-particle Newton solutions $(X^N, V^N)$ under
`AssW W`: if $f$ is a windowed Lagrangian Vlasov solution on $[0, T]$ ($T > 0$) with $f(0) = f_0 \in
\mathcal{P}_1$ and $W_1(\mu^N_0, f_0) \to 0$, then $\sup_{t \in [0, T]} W_1(\mu^N_t, f_t) \to 0$.
-/
theorem meanFieldLimit_of_isNewtonSolution {d : ℕ} (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (f₀ : Measure (PhaseSpace d)) (hf₀ : HasFiniteFirstMoment f₀)
    (T : ℝ) (hT : 0 < T)
    (f : ℝ → Measure (PhaseSpace d)) (hf_sol : IsLagrangianVlasovSolutionOn gradW f T)
    (hf_init : f 0 = f₀)
    (X V : (N : ℕ) → ℝ → Fin N → PhysSpace d)
    (hSol : ∀ N, 0 < N → IsNewtonSolution N gradW (X N) (V N))
    (hInit : Filter.Tendsto
      (fun N ↦ wasserstein1 (empiricalMeasure N (X N 0) (V N 0)) f₀)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun N ↦ ⨆ t ∈ Set.Icc (0 : ℝ) T,
        wasserstein1 (empiricalMeasureCurve N (X N) (V N) t) (f t))
      Filter.atTop (nhds 0) := by
  obtain ⟨L, hL_grad⟩ := AssW.exists_lipschitzWith_gradient W
  have hL : LipschitzWith L gradW := by rwa [show gradW = gradient W from funext hgradW]
  have hf_mom : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t) :=
    hasFiniteFirstMoment_of_isLagrangianVlasovSolutionOn hL hf_sol (hf_init ▸ hf₀)
  let B : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((2 * max 1 (L : ℝ)) * T))
  have hupper : Filter.Tendsto
      (fun N ↦ B * wasserstein1 (empiricalMeasure N (X N 0) (V N 0)) f₀)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hInit (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine iSup₂_le fun t ht ↦ ?_
  have hN_sol :=
    (isLagrangianVlasovSolution_empiricalMeasureCurve hN W gradW hgradW hL (hSol N hN))
      |>.isLagrangianVlasovSolutionOn T
  have hN_mom : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasFiniteFirstMoment (empiricalMeasureCurve N (X N) (V N) s) := fun s _ ↦ by
    rw [empiricalMeasureCurve_apply]
    exact hasFiniteFirstMoment_empiricalMeasure hN (X N s) (V N s)
  have hdob := dobrushinOn gradW L hL hT.le
    (empiricalMeasureCurve N (X N) (V N)) f hN_sol hf_sol hN_mom hf_mom t ht
  rw [empiricalMeasureCurve_apply, empiricalMeasureCurve_apply, hf_init] at hdob
  have hexp : Real.exp ((2 * max 1 (L : ℝ)) * t) ≤ Real.exp ((2 * max 1 (L : ℝ)) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  rw [empiricalMeasureCurve_apply]
  exact hdob.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hexp) zero_le)

/-- **Mean-field limit of the $N$-particle Newton system to the Vlasov equation.**
Under `AssW W`, given an initial datum $f_0 \in \mathcal{P}_1$, a windowed Lagrangian Vlasov
solution $f$ on $[0, T]$ ($T > 0$) with $f(0) = f_0$, and initial particle configurations
$(x_0^N, v_0^N)$ whose initial empirical measures converge to $f_0$ in $W_1$, the empirical
measure curves `newtonEmpiricalMeasureCurve N gradW (x₀ N) (v₀ N)` of the constructed global
Newton flows converge uniformly in time to $f$:
$\sup_{t \in [0, T]} W_1(\mu^N_t, f_t) \to 0$ as $N \to \infty$. -/
theorem meanFieldLimit {d : ℕ} (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (f₀ : Measure (PhaseSpace d)) (hf₀ : HasFiniteFirstMoment f₀)
    (T : ℝ) (hT : 0 < T)
    (f : ℝ → Measure (PhaseSpace d)) (hf_sol : IsLagrangianVlasovSolutionOn gradW f T)
    (hf_init : f 0 = f₀)
    (x₀ v₀ : (N : ℕ) → Fin N → PhysSpace d)
    (hInit : Filter.Tendsto
      (fun N ↦ wasserstein1 (empiricalMeasure N (x₀ N) (v₀ N)) f₀)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun N ↦ ⨆ t ∈ Set.Icc (0 : ℝ) T,
        wasserstein1 (newtonEmpiricalMeasureCurve N gradW (x₀ N) (v₀ N) t) (f t))
      Filter.atTop (nhds 0) := by
  have hInit' : Filter.Tendsto
      (fun N ↦ wasserstein1
        (empiricalMeasure N (newtonX N gradW (x₀ N) (v₀ N) 0)
          (newtonV N gradW (x₀ N) (v₀ N) 0)) f₀)
      Filter.atTop (nhds 0) := by
    simpa only [newtonX_zero, newtonV_zero] using hInit
  simpa only [newtonEmpiricalMeasureCurve_def] using
    meanFieldLimit_of_isNewtonSolution W gradW hgradW f₀ hf₀ T hT f hf_sol hf_init
      (fun N ↦ newtonX N gradW (x₀ N) (v₀ N))
      (fun N ↦ newtonV N gradW (x₀ N) (v₀ N))
      (fun N _ ↦ isNewtonSolution_newtonFlow_of_assW N W gradW hgradW (x₀ N) (v₀ N))
      hInit'

/-- Existential form of the mean-field limit combining `newtonSystem_wellPosedness` and
`vlasovWellPosedness` with `meanFieldLimit`: for every potential $W$ satisfying `[AssW W]`,
every $f_0 \in \mathcal{P}_1$, every sequence of initial particle configurations $(x_0^N, v_0^N)$
approximating $f_0$ in $W_1$, and every $T > 0$, there exist global $N$-particle Newton solutions
$(X^N, V^N)$ starting from $(x_0^N, v_0^N)$ and a windowed Lagrangian Vlasov solution $f$ on
$[0, T]$ starting from $f_0$ such that $\sup_{t \in [0, T]} W_1(\mu^N_t, f_t) \to 0$. -/
theorem meanFieldLimit_exists {d : ℕ} (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (f₀ : Measure (PhaseSpace d)) (hf₀ : HasFiniteFirstMoment f₀)
    (x₀ v₀ : (N : ℕ) → Fin N → PhysSpace d)
    (hconv₀ : Filter.Tendsto
      (fun N ↦ wasserstein1 (empiricalMeasure N (x₀ N) (v₀ N)) f₀)
      Filter.atTop (nhds 0))
    (T : ℝ) (hT : 0 < T) :
    ∃ (X V : (N : ℕ) → ℝ → Fin N → PhysSpace d) (f : ℝ → Measure (PhaseSpace d)),
      (∀ N, X N 0 = x₀ N ∧ V N 0 = v₀ N ∧ IsNewtonSolution N gradW (X N) (V N)) ∧
      f 0 = f₀ ∧
      IsLagrangianVlasovSolutionOn gradW f T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t)) ∧
      Filter.Tendsto
        (fun N ↦ ⨆ t ∈ Set.Icc (0 : ℝ) T,
          wasserstein1 (empiricalMeasureCurve N (X N) (V N) t) (f t))
        Filter.atTop (nhds 0) := by
  obtain ⟨L, hL_grad⟩ := AssW.exists_lipschitzWith_gradient W
  have hL : LipschitzWith L gradW := by rwa [show gradW = gradient W from funext hgradW]
  obtain ⟨f, hf₀_eq, hf_mom, hf_sol, _⟩ := vlasovWellPosedness W gradW hgradW L hL f₀ hf₀
  let X : (N : ℕ) → ℝ → Fin N → PhysSpace d := fun N ↦ newtonX N gradW (x₀ N) (v₀ N)
  let V : (N : ℕ) → ℝ → Fin N → PhysSpace d := fun N ↦ newtonV N gradW (x₀ N) (v₀ N)
  refine ⟨X, V, f,
    fun N ↦ ⟨newtonX_zero N gradW (x₀ N) (v₀ N), newtonV_zero N gradW (x₀ N) (v₀ N),
      isNewtonSolution_newtonFlow_of_assW N W gradW hgradW (x₀ N) (v₀ N)⟩,
    hf₀_eq, hf_sol T hT, fun t ht ↦ hf_mom t ht.1, ?_⟩
  simpa only [X, V, newtonEmpiricalMeasureCurve_def] using
    meanFieldLimit W gradW hgradW f₀ hf₀ T hT f (hf_sol T hT) hf₀_eq x₀ v₀ hconv₀

/-! ### Non-Vacuity Witness for the Mean-Field Limit -/

/-- Exact parity formula for the alternating sign sum $\sum_{i=0}^{N-1} (-1)^i$. -/
private theorem sum_alt_sign_eq (N : ℕ) :
    (∑ i : Fin N, (if i.1 % 2 = 0 then (1 : ℝ) else -1)) =
      if N % 2 = 0 then 0 else 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hn : n % 2 = 0 <;> simp [hn] <;> omega

/-- Non-degenerate non-vacuity witness for `meanFieldLimit` and `meanFieldLimit_exists`:
in $d = 1$ with the interacting quadratic potential `quadPotential 1` ($L = 1$), the balanced
two-Dirac measure $f_0 = \frac{1}{2}(\delta_{(e_0, e_0)} + \delta_{(-e_0, -e_0)})$ ($z_1 \neq z_2$)
has finite first moment and is approximated in $W_1$ at rate $O(N^{-1})$ by alternating
even/odd initial particle configurations on $[0, 1]$. -/
theorem meanFieldLimit_nonvacuous :
    let W : PhysSpace 1 → ℝ := quadPotential 1
    let gradW : PhysSpace 1 → PhysSpace 1 := gradient W
    let e₀ : PhysSpace 1 := EuclideanSpace.single 0 (1 : ℝ)
    let z₁ : PhaseSpace 1 := (e₀, e₀)
    let z₂ : PhaseSpace 1 := (-e₀, -e₀)
    let f₀ : Measure (PhaseSpace 1) :=
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac z₁ + Measure.dirac z₂)
    let x₀ : (N : ℕ) → Fin N → PhysSpace 1 :=
      fun _ i ↦ if i.1 % 2 = 0 then e₀ else -e₀
    let v₀ : (N : ℕ) → Fin N → PhysSpace 1 :=
      fun _ i ↦ if i.1 % 2 = 0 then e₀ else -e₀
    let T : ℝ := 1
    AssW W ∧
      (∀ x, gradW x = gradient W x) ∧
      z₁ ≠ z₂ ∧
      HasFiniteFirstMoment f₀ ∧
      0 < T ∧
      Filter.Tendsto
        (fun N ↦ wasserstein1 (empiricalMeasure N (x₀ N) (v₀ N)) f₀)
        Filter.atTop (nhds 0) := by
  dsimp only
  let e₀ : PhysSpace 1 := EuclideanSpace.single 0 (1 : ℝ)
  let z₁ : PhaseSpace 1 := (e₀, e₀)
  let z₂ : PhaseSpace 1 := (-e₀, -e₀)
  let f₀ : Measure (PhaseSpace 1) :=
    (2 : ℝ≥0∞)⁻¹ • (Measure.dirac z₁ + Measure.dirac z₂)
  let x₀ : (N : ℕ) → Fin N → PhysSpace 1 :=
    fun _ i ↦ if i.1 % 2 = 0 then e₀ else -e₀
  let v₀ : (N : ℕ) → Fin N → PhysSpace 1 :=
    fun _ i ↦ if i.1 % 2 = 0 then e₀ else -e₀
  refine ⟨inferInstance, fun _ ↦ rfl, ?_, ?_, zero_lt_one, ?_⟩
  · intro h
    have h0 := congrArg (fun z : PhaseSpace 1 ↦ z.1 0) h
    simp at h0
    linarith
  · refine hasFiniteFirstMoment_iff.mpr ⟨⟨?_⟩, ?_⟩
    · simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul]
      rw [← two_mul, mul_one]
      exact ENNReal.inv_mul_cancel two_ne_zero (by simp)
    · exact ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
        (ENNReal.inv_ne_top.2 two_ne_zero)
  · have hbound : ∀ N : ℕ, 0 < N →
        wasserstein1 (empiricalMeasure N (x₀ N) (v₀ N)) f₀ ≤
          ENNReal.ofReal ((2 * (N : ℝ))⁻¹ * dist z₁ z₂) := by
      intro N hN
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      rw [wasserstein1_def, wassersteinCost_def]
      refine iSup₂_le fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
      have hf₀_int : ∫ z, φ z ∂f₀ = (2 : ℝ)⁻¹ * (φ z₁ + φ z₂) := by
        simp only [f₀, integral_smul_measure,
          integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
          integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      have hμ_int : ∫ z, φ z ∂(empiricalMeasure N (x₀ N) (v₀ N)) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, φ (x₀ N i, v₀ N i) := by
        simpa only [smul_eq_mul] using
          integral_empiricalMeasure N (x₀ N) (v₀ N) φ
      have hdiff : ∫ z, φ z ∂(empiricalMeasure N (x₀ N) (v₀ N)) - ∫ z, φ z ∂f₀ =
          (N : ℝ)⁻¹ * (∑ i : Fin N, (if i.1 % 2 = 0 then (1 : ℝ) else -1)) *
            ((φ z₁ - φ z₂) / 2) := by
        rw [hμ_int, hf₀_int]
        have hconst : (2 : ℝ)⁻¹ * (φ z₁ + φ z₂) =
            (N : ℝ)⁻¹ * ∑ _i : Fin N, ((2 : ℝ)⁻¹ * (φ z₁ + φ z₂)) := by
          simp [hN_ne]
        rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib]
        have hterm : ∀ i : Fin N,
            φ (x₀ N i, v₀ N i) - (2 : ℝ)⁻¹ * (φ z₁ + φ z₂) =
              (if i.1 % 2 = 0 then (1 : ℝ) else -1) * ((φ z₁ - φ z₂) / 2) := by
          intro i
          dsimp [x₀, v₀, z₁, z₂]
          split_ifs <;> ring
        simp_rw [hterm, ← Finset.sum_mul, mul_assoc]
      have hsign : |∑ i : Fin N, (if i.1 % 2 = 0 then (1 : ℝ) else -1)| ≤ 1 := by
        rw [sum_alt_sign_eq]
        split_ifs <;> norm_num
      calc ∫ z, φ z ∂(empiricalMeasure N (x₀ N) (v₀ N)) - ∫ z, φ z ∂f₀
          ≤ |∫ z, φ z ∂(empiricalMeasure N (x₀ N) (v₀ N)) - ∫ z, φ z ∂f₀| := le_abs_self _
        _ = (N : ℝ)⁻¹ * |∑ i : Fin N, (if i.1 % 2 = 0 then (1 : ℝ) else -1)| *
              (|φ z₁ - φ z₂| / 2) := by
            rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)),
              abs_div, abs_of_pos (zero_lt_two (α := ℝ))]
        _ ≤ (N : ℝ)⁻¹ * 1 * (dist z₁ z₂ / 2) := by
            gcongr
            exact hφ z₁ z₂
        _ = (2 * (N : ℝ))⁻¹ * dist z₁ z₂ := by
            rw [mul_inv_rev]
            ring
    have hupper : Filter.Tendsto
        (fun N : ℕ ↦ ENNReal.ofReal ((2 * (N : ℝ))⁻¹ * dist z₁ z₂))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ ↦ (2 * (N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).inv_tendsto_atTop
      have hreal : Filter.Tendsto (fun N : ℕ ↦ (2 * (N : ℝ))⁻¹ * dist z₁ z₂)
          Filter.atTop (nhds 0) := by
        simpa only [zero_mul] using h1.mul_const (dist z₁ z₂)
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact hbound N hN

end Papers.arxiv_2607_08986

end
