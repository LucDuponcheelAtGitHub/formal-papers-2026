module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Leproult, Maria Eulália Vares,
   "Critical oriented percolation enhanced along random supercritical horizontal lines",
   arXiv:2610.18312, https://arxiv.org/abs/2610.18312. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_18312.EdgeSpeeds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Single-Line Gain, Russo Polynomial Derivative, and Strict Positivity of Edge Speeds

Strict positivity of the asymptotic right-edge speed in the critical-bad-line layered oriented site
percolation model, formalized in Lean with standard axioms:

1. **Single-line environment perturbations and right-edge difference**:
   - Line perturbations `envForceGood` ($\xi^{m, G}$) and `envForceBad` ($\xi^{m, B}$), together
     with the coupled single-line right-edge difference `lineEdgeDiff`
     ($\Delta_m r_n = r_n(\xi^{m, G}) - r_n(\xi^{m, B})$), measurability, $L^1$ integrability, and
     almost-sure nonnegativity.
2. **Expected single-line gain and pivot lower bound**:
   - Conditional pivot probability $\mathbb{P}(\max G_m > \max B_m) \ge p_G - p_B$ at height $m$
     and quenched future one-point gain yielding $\mathbb{E}[\Delta_m r_n] \ge 2(p_G - p_B)$ for
     $1 \le m \le n$.
3. **Finite-line Russo polynomial derivative and general lower bound**:
   - Finite multilinear polynomial representation of `expectedRightEdge` in the good-line density
     $q = 1 - \delta$, Russo's derivative identity $\mathrm{d}a_n / \mathrm{d}q =
     \sum_{m = 1}^n \mathbb{E}[\Delta_m r_n]$, and comparison bounds from $\delta = 1$ to $\delta$
     for arbitrary $0 < p_B \le p_G$.
4. **Nonnegativity of the homogeneous critical expected right edge**:
   - Supercritical positivity $\alpha_{\mathrm{hom}}(p) \ge 0$ via infinite-cluster sandwiching
     between left and right edges, followed by dominated right-continuity as $p \downarrow
     \widetilde{p}_c^{\mathrm{site}}$ proving $\mathbb{E}_{\widetilde{p}_c}[r_n] \ge 0$ and
     $\alpha_{\mathrm{hom}}(\widetilde{p}_c^{\mathrm{site}}) \ge 0$.
5. **Positivity of the enhanced critical edge speed and upper-bound consistency**:
   - Quantitative lower bounds $a_n \ge 2(p_G - \widetilde{p}_c^{\mathrm{site}})(1 - \delta)n$ and
     $\alpha(\delta) \ge 2(p_G - \widetilde{p}_c^{\mathrm{site}})(1 - \delta)$, finiteness
     $\alpha(\delta) \ne -\infty$, unconditional real edge-speed convergence corollaries, strict
     positivity $\alpha(\delta) > 0$ for $p_G > \widetilde{p}_c^{\mathrm{site}}$ and $\delta < 1$,
     and consistency $2(p_G - \widetilde{p}_c^{\mathrm{site}}) \le 1$.

## Main declarations

- `Papers.arxiv_2610_18312.envForceGood`, `Papers.arxiv_2610_18312.envForceBad`,
  `Papers.arxiv_2610_18312.lineEdgeDiff`, `Papers.arxiv_2610_18312.integrable_lineEdgeDiff`,
  `Papers.arxiv_2610_18312.ae_lineEdgeDiff_nonneg`.
- `Papers.arxiv_2610_18312.sub_le_couplingMeasure_real_pivot`,
  `Papers.arxiv_2610_18312.two_mul_sub_le_integral_lineEdgeDiff`,
  `Papers.arxiv_2610_18312.two_mul_sub_crit_le_integral_lineEdgeDiff`.
- `Papers.arxiv_2610_18312.goodDensityPolyEdge`,
  `Papers.arxiv_2610_18312.goodDensityPolynomial`,
  `Papers.arxiv_2610_18312.hasDerivAt_goodDensityPolyEdge`,
  `Papers.arxiv_2610_18312.expectedRightEdge_add_two_mul_le`,
  `Papers.arxiv_2610_18312.edgeSpeedEReal_add_two_mul_le`.
- `Papers.arxiv_2610_18312.expectedRightEdge_crit_hom_nonneg`,
  `Papers.arxiv_2610_18312.edgeSpeedEReal_crit_hom_nonneg`.
- `Papers.arxiv_2610_18312.two_mul_sub_mul_one_sub_mul_le_critExpectedRightEdge`,
  `Papers.arxiv_2610_18312.critEdgeSpeedEReal_ne_bot`,
  `Papers.arxiv_2610_18312.two_mul_sub_mul_one_sub_le_critEdgeSpeed`,
  `Papers.arxiv_2610_18312.coe_critEdgeSpeed_eq_of_le`,
  `Papers.arxiv_2610_18312.ae_tendsto_crit_rightEdgeInt_div_of_le`,
  `Papers.arxiv_2610_18312.ae_tendsto_crit_leftEdgeInt_div_of_le`,
  `Papers.arxiv_2610_18312.tendsto_critExpectedRightEdge_div_of_le`,
  `Papers.arxiv_2610_18312.critEdgeSpeed_eq_ciInf_of_le`,
  `Papers.arxiv_2610_18312.critEdgeSpeed_pos`,
  `Papers.arxiv_2610_18312.two_mul_sub_orientedSiteCritProb_le_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`):
- `\label{sec:strict}` (lines 419–425): `envForceGood`, `envForceBad`, `lineEdgeDiff`,
  `integrable_lineEdgeDiff`, `ae_lineEdgeDiff_nonneg`.
- `\label{lem:line}`, `\label{eq:pivot}` (lines 426–470): `sub_le_couplingMeasure_real_pivot`,
  `two_mul_sub_le_integral_lineEdgeDiff`, `two_mul_sub_crit_le_integral_lineEdgeDiff`.
- `\label{prop:strict}`, `\label{eq:strict}` (lines 332–340, 472–518): `goodDensityPolyEdge`,
  `goodDensityPolynomial`, `hasDerivAt_goodDensityPolyEdge`, `expectedRightEdge_crit_hom_nonneg`,
  `two_mul_sub_mul_one_sub_mul_le_critExpectedRightEdge`, `critEdgeSpeedEReal_ne_bot`,
  `two_mul_sub_mul_one_sub_le_critEdgeSpeed`, `critEdgeSpeed_pos`.
- Remark 3.5 (lines 520–523): `two_mul_sub_orientedSiteCritProb_le_one`.
- `\label{rem:why-critical}` (lines 525–548): `expectedRightEdge_add_two_mul_le`,
  `edgeSpeedEReal_add_two_mul_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18312

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval

/-! ### Section 1: Single-Line Environment Perturbations and Right-Edge Difference -/

section SingleLinePerturbation

/-- Environment $\xi^{m, G}$ obtained from $\xi$ by forcing line $H_m$ to be good (`false`). -/
def envForceGood (ξ : EnvConfig) (m : ℕ) : EnvConfig := Function.update ξ m false

/-- Definitional expansion of `envForceGood`. -/
theorem envForceGood_def (ξ : EnvConfig) (m : ℕ) :
    envForceGood ξ m = Function.update ξ m false := rfl

/-- Evaluating `envForceGood ξ m` at `m` gives `false` (good line). -/
@[simp, grind =] theorem envForceGood_same (ξ : EnvConfig) (m : ℕ) : envForceGood ξ m m = false :=
  by rw [envForceGood_def]; exact Function.update_self m false ξ

/-- Evaluating `envForceGood ξ m` away from `m` leaves `ξ` unchanged. -/
@[simp, grind =] theorem envForceGood_of_ne (ξ : EnvConfig) {m i : ℕ} (h : i ≠ m) :
    envForceGood ξ m i = ξ i := by rw [envForceGood_def]; exact Function.update_of_ne h false ξ

/-- Environment $\xi^{m, B}$ obtained from $\xi$ by forcing line $H_m$ to be bad (`true`). -/
def envForceBad (ξ : EnvConfig) (m : ℕ) : EnvConfig := Function.update ξ m true

/-- Definitional expansion of `envForceBad`. -/
theorem envForceBad_def (ξ : EnvConfig) (m : ℕ) :
    envForceBad ξ m = Function.update ξ m true := rfl

/-- Evaluating `envForceBad ξ m` at `m` gives `true` (bad line). -/
@[simp, grind =] theorem envForceBad_same (ξ : EnvConfig) (m : ℕ) : envForceBad ξ m m = true :=
  by rw [envForceBad_def]; exact Function.update_self m true ξ

/-- Evaluating `envForceBad ξ m` away from `m` leaves `ξ` unchanged. -/
@[simp, grind =] theorem envForceBad_of_ne (ξ : EnvConfig) {m i : ℕ} (h : i ≠ m) :
    envForceBad ξ m i = ξ i := by rw [envForceBad_def]; exact Function.update_of_ne h true ξ

private lemma measurable_update_env (m : ℕ) (b : Bool) :
    Measurable (fun ξ : EnvConfig ↦ Function.update ξ m b) :=
  Measurable.of_eval fun i ↦ by
    by_cases him : i = m; · subst him; simp
    · simpa [him] using measurable_pi_apply i

/-- `envForceGood` is measurable on `EnvConfig`. -/
theorem measurable_envForceGood (m : ℕ) : Measurable (fun ξ : EnvConfig ↦ envForceGood ξ m) :=
  measurable_update_env m false

/-- `envForceBad` is measurable on `EnvConfig`. -/
theorem measurable_envForceBad (m : ℕ) : Measurable (fun ξ : EnvConfig ↦ envForceBad ξ m) :=
  measurable_update_env m true

/-- Monotonicity of `coupledConfig` between `envForceBad` and `envForceGood` when $p_B \le p_G$. -/
theorem coupledConfig_envForceBad_le_envForceGood {pG pB : unitInterval} (hle : pB ≤ pG)
    (ξ : EnvConfig) (m : ℕ) (U : EvenLatticeSite → unitInterval) :
    coupledConfig pG pB (envForceBad ξ m) U ≤ coupledConfig pG pB (envForceGood ξ m) U := by
  have hB : envForceBad ξ m = setCoord ξ m true := by
    ext i; by_cases hi : i = m <;> [subst hi; skip] <;> simp [setCoord_of_ne, *]
  have hG : envForceGood ξ m = setCoord ξ m false := by
    ext i; by_cases hi : i = m <;> [subst hi; skip] <;> simp [setCoord_of_ne, *]
  rw [hB, hG]; exact coupledConfig_setCoord_le_of_le hle ξ m U

/-- Single-line right-edge difference $\Delta_m r_n(\omega) = r_n(\xi^{m, G}) - r_n(\xi^{m, B})$
on `CouplingSpace`. -/
noncomputable def lineEdgeDiff (pG pB : unitInterval) (m n : ℕ) (ω : CouplingSpace) : ℤ :=
  rightEdgeInt (coupledConfig pG pB (envForceGood ω.1 m) ω.2.1) n -
    rightEdgeInt (coupledConfig pG pB (envForceBad ω.1 m) ω.2.1) n

/-- Definitional expansion of `lineEdgeDiff`. -/
theorem lineEdgeDiff_def (pG pB : unitInterval) (m n : ℕ) (ω : CouplingSpace) :
    lineEdgeDiff pG pB m n ω =
      rightEdgeInt (coupledConfig pG pB (envForceGood ω.1 m) ω.2.1) n -
        rightEdgeInt (coupledConfig pG pB (envForceBad ω.1 m) ω.2.1) n := rfl

private lemma measurable_coupled_envMap (pG pB : unitInterval) {Φ : EnvConfig → EnvConfig}
    (hΦ : Measurable Φ) :
    Measurable (fun ω : CouplingSpace ↦ coupledConfig pG pB (Φ ω.1) ω.2.1) :=
  (measurable_coupledConfig_uncurry pG pB).comp
    ((hΦ.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

/-- Measurability of `lineEdgeDiff pG pB m n` on `CouplingSpace`. -/
theorem measurable_lineEdgeDiff (pG pB : unitInterval) (m n : ℕ) :
    Measurable (lineEdgeDiff pG pB m n) :=
  (measurable_of_countable (fun q : ℤ × ℤ ↦ q.1 - q.2)).comp
    (((measurable_rightEdgeInt n).comp
      (measurable_coupled_envMap pG pB (measurable_envForceGood m))).prodMk
      ((measurable_rightEdgeInt n).comp
        (measurable_coupled_envMap pG pB (measurable_envForceBad m))))

private lemma lintegral_coupled_envMap (pG pB δ : unitInterval) {Φ : EnvConfig → EnvConfig}
    (hΦ : Measurable Φ) {g : (EvenLatticeSite → Bool) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, g (coupledConfig pG pB (Φ ω.1) ω.2.1) ∂couplingMeasure δ) =
      ∫⁻ ξ, ∫⁻ η, g η ∂quenchedMeasure pG pB (Φ ξ) ∂envMeasure δ := by
  rw [couplingMeasure_def,
    lintegral_prod (fun ω : CouplingSpace ↦ g (coupledConfig pG pB (Φ ω.1) ω.2.1))
      (hg.comp (measurable_coupled_envMap pG pB hΦ)).aemeasurable]
  congr 1 with ξ
  have hfst : uniformSiteMeasure = (uniformSiteMeasure.prod uniformAuxMeasure).map Prod.fst := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [← map_coupledConfig_uniformSiteMeasure pG pB (Φ ξ),
    lintegral_map hg (measurable_coupledConfig pG pB (Φ ξ))]
  conv_lhs =>
    rw [← lintegral_map (f := fun a ↦ g (coupledConfig pG pB (Φ ξ) a))
      (hg.comp (measurable_coupledConfig pG pB (Φ ξ))) measurable_fst, ← hfst]

private lemma integrable_rightEdgeInt_comp_envMap {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) {Φ : EnvConfig → EnvConfig} (hΦ : Measurable Φ) (n : ℕ) :
    Integrable (fun ω : CouplingSpace ↦
      (rightEdgeInt (coupledConfig pG pB (Φ ω.1) ω.2.1) n : ℝ)) (couplingMeasure δ) := by
  let g : (EvenLatticeSite → Bool) → ℝ := fun η ↦ (maxReachInt η 0 n 0 : ℝ)
  have hg : Measurable g :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_maxReachInt 0 n 0)
  refine ⟨(hg.comp (measurable_coupled_envMap pG pB hΦ)).aestronglyMeasurable, ?_⟩
  change (∫⁻ ω, ‖g (coupledConfig pG pB (Φ ω.1) ω.2.1)‖ₑ ∂couplingMeasure δ) < ⊤
  rw [lintegral_coupled_envMap pG pB δ hΦ hg.eNorm]
  let C : ℝ≥0∞ := ENNReal.ofReal (|(((0 : ℤ) : ℝ) + ((n : ℝ) - ((0 : ℕ) : ℝ)))| +
    ((n : ℝ) - ((0 : ℕ) : ℝ)) + 2 / (pB : ℝ) ^ (n - 0))
  calc
    (∫⁻ ξ, ∫⁻ η, ‖g η‖ₑ ∂quenchedMeasure pG pB (Φ ξ) ∂envMeasure δ)
      ≤ ∫⁻ _ξ, C ∂envMeasure δ := lintegral_mono fun ξ ↦
          lintegral_enorm_maxReachInt_le hpB hle (Φ ξ) (Nat.zero_le n) zero_mem_lineCoords_zero
    _ = C := by rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Integrability of `(lineEdgeDiff pG pB m n ω : ℝ)` under `couplingMeasure δ` when
$0 < p_B \le p_G$. -/
theorem integrable_lineEdgeDiff {pG pB : unitInterval} (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG)
    (δ : unitInterval) (m n : ℕ) :
    Integrable (fun ω : CouplingSpace ↦ (lineEdgeDiff pG pB m n ω : ℝ)) (couplingMeasure δ) := by
  have heq : (fun ω : CouplingSpace ↦ (lineEdgeDiff pG pB m n ω : ℝ)) =
      fun ω ↦ (rightEdgeInt (coupledConfig pG pB (envForceGood ω.1 m) ω.2.1) n : ℝ) -
        (rightEdgeInt (coupledConfig pG pB (envForceBad ω.1 m) ω.2.1) n : ℝ) := by
    ext ω; simp [lineEdgeDiff_def]
  rw [heq]
  exact (integrable_rightEdgeInt_comp_envMap hpB hle δ (measurable_envForceGood m) n).sub
    (integrable_rightEdgeInt_comp_envMap hpB hle δ (measurable_envForceBad m) n)

private lemma ae_reachSet_nonempty_comp_envMap {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) {Φ : EnvConfig → EnvConfig} (hΦ : Measurable Φ)
    {m n : ℕ} (hmn : m ≤ n) {A : Set ℤ} (hAm : A ⊆ lineCoords m) (hA_inf : A.Infinite)
    (hA_nbdd : ¬ BddBelow A) :
    ∀ᵐ ω ∂couplingMeasure δ,
      (reachSet (coupledConfig pG pB (Φ ω.1) ω.2.1) m n A).Nonempty := by
  let E : Set (EvenLatticeSite → Bool) := {η | reachSet η m n A = ∅}
  have hE : MeasurableSet E := measurableSet_reachSet_eq_empty m n A
  rw [ae_iff]
  have heq : {ω : CouplingSpace |
      ¬ (reachSet (coupledConfig pG pB (Φ ω.1) ω.2.1) m n A).Nonempty} =
      (fun ω : CouplingSpace ↦ coupledConfig pG pB (Φ ω.1) ω.2.1) ⁻¹' E := by
    ext ω; simp [E, Set.not_nonempty_iff_eq_empty]
  rw [heq, ← lintegral_indicator_one (hE.preimage (measurable_coupled_envMap pG pB hΦ))]
  have hind : ((fun ω : CouplingSpace ↦ coupledConfig pG pB (Φ ω.1) ω.2.1) ⁻¹' E).indicator
      (1 : CouplingSpace → ℝ≥0∞) =
      fun ω ↦ E.indicator (1 : (EvenLatticeSite → Bool) → ℝ≥0∞)
        (coupledConfig pG pB (Φ ω.1) ω.2.1) := by
    ext ω; by_cases hω : coupledConfig pG pB (Φ ω.1) ω.2.1 ∈ E <;> simp [hω]
  rw [hind, lintegral_coupled_envMap pG pB δ hΦ (g := E.indicator 1)
    (measurable_const.indicator hE)]
  have h0 : ∀ ξ, quenchedMeasure pG pB (Φ ξ) E = 0 := fun ξ ↦
    quenchedMeasure_reachSet_eq_empty hpB hle (Φ ξ) hmn hAm hA_inf hA_nbdd
  simp [lintegral_indicator_one hE, h0]

/-- Pointwise nonnegativity $\Delta_m r_n(\omega) \ge 0$ whenever $\zeta_n(H_0^-)$ is nonempty under
$\xi^{m, B}$ and $p_B \le p_G$. -/
theorem lineEdgeDiff_nonneg_of_nonempty {pG pB : unitInterval} (hle : pB ≤ pG) (m n : ℕ)
    {ω : CouplingSpace}
    (hne : (reachSetFromZero (coupledConfig pG pB (envForceBad ω.1 m) ω.2.1) n
      (halfLineNeg 0)).Nonempty) :
    0 ≤ lineEdgeDiff pG pB m n ω := by
  have hsub := reachSet_mono_config (coupledConfig_envForceBad_le_envForceGood hle ω.1 m ω.2.1)
    0 n (halfLineNeg 0)
  rw [lineEdgeDiff_def, rightEdgeInt_def, rightEdgeInt_def,
    maxReachInt_of_nonempty (hne.mono hsub), maxReachInt_of_nonempty hne]
  exact sub_nonneg.mpr (csSup_le_csSup (bddAbove_reachSet_halfLineLe _ 0 n 0) hne hsub)

/-- Almost-sure nonnegativity $0 \le \Delta_m r_n$ under `couplingMeasure δ` when
$0 < p_B \le p_G$. -/
theorem ae_lineEdgeDiff_nonneg {pG pB : unitInterval} (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG)
    (δ : unitInterval) (m n : ℕ) :
    ∀ᵐ ω ∂couplingMeasure δ, 0 ≤ lineEdgeDiff pG pB m n ω := by
  filter_upwards [ae_reachSet_nonempty_comp_envMap hpB hle δ (measurable_envForceBad m)
    (Nat.zero_le n) (halfLineLe_subset_lineCoords 0 0) (infinite_halfLineLe 0 0)
    (not_bddBelow_halfLineLe 0 0)] with ω hne
  exact lineEdgeDiff_nonneg_of_nonempty hle m n hne

end SingleLinePerturbation

/-! ### Section 2: Pivot Inequality and Expected Gain per Good Line -/

section SingleLineGain

private noncomputable def spliceSite (S : Set EvenLatticeSite)
    (p : (EvenLatticeSite → unitInterval) × (EvenLatticeSite → unitInterval))
    (z : EvenLatticeSite) : unitInterval := by
  classical exact if z ∈ S then p.1 z else p.2 z

private lemma spliceSite_of_mem {S : Set EvenLatticeSite}
    (p : (EvenLatticeSite → unitInterval) × (EvenLatticeSite → unitInterval))
    {z : EvenLatticeSite} (hz : z ∈ S) : spliceSite S p z = p.1 z := by
  classical simp [spliceSite, hz]

private lemma spliceSite_of_notMem {S : Set EvenLatticeSite}
    (p : (EvenLatticeSite → unitInterval) × (EvenLatticeSite → unitInterval))
    {z : EvenLatticeSite} (hz : z ∉ S) : spliceSite S p z = p.2 z := by
  classical simp [spliceSite, hz]

private lemma measurable_spliceSite (S : Set EvenLatticeSite) : Measurable (spliceSite S) := by
  refine Measurable.of_eval fun z ↦ ?_
  by_cases hz : z ∈ S
  · have heq : (fun p : (EvenLatticeSite → unitInterval) × (EvenLatticeSite → unitInterval) ↦
        spliceSite S p z) = fun p ↦ p.1 z := by
      ext p; exact congrArg Subtype.val (spliceSite_of_mem p hz)
    rw [heq]; exact (measurable_pi_apply z).comp measurable_fst
  · have heq : (fun p : (EvenLatticeSite → unitInterval) × (EvenLatticeSite → unitInterval) ↦
        spliceSite S p z) = fun p ↦ p.2 z := by
      ext p; exact congrArg Subtype.val (spliceSite_of_notMem p hz)
    rw [heq]; exact (measurable_pi_apply z).comp measurable_snd

private lemma map_spliceSite_uniformSiteMeasure (S : Set EvenLatticeSite) :
    (uniformSiteMeasure.prod uniformSiteMeasure).map (spliceSite S) = uniformSiteMeasure := by
  classical
  let join : (S → unitInterval) × ((Sᶜ : Set EvenLatticeSite) → unitInterval) →
      (EvenLatticeSite → unitInterval) :=
    fun q z ↦ if hz : z ∈ S then q.1 ⟨z, hz⟩ else q.2 ⟨z, hz⟩
  have hjoin : Measurable join := by
    refine Measurable.of_eval fun z ↦ ?_
    by_cases hz : z ∈ S
    · have heq : (fun q ↦ join q z) = fun q ↦ q.1 ⟨z, hz⟩ := by ext q; simp [join, hz]
      rw [heq]; exact (measurable_pi_apply (⟨z, hz⟩ : S)).comp measurable_fst
    · have heq : (fun q ↦ join q z) = fun q ↦ q.2 ⟨z, hz⟩ := by ext q; simp [join, hz]
      rw [heq]
      exact (measurable_pi_apply (⟨z, hz⟩ : (Sᶜ : Set EvenLatticeSite))).comp measurable_snd
  let split : (EvenLatticeSite → unitInterval) →
      (S → unitInterval) × ((Sᶜ : Set EvenLatticeSite) → unitInterval) :=
    fun U ↦ (S.domRestrict U, (Sᶜ : Set EvenLatticeSite).domRestrict U)
  have hsplit : Measurable split :=
    (Set.measurable_restrict S).prodMk (Set.measurable_restrict Sᶜ)
  have hcomp_id : join ∘ split = id := by ext U z; by_cases hz : z ∈ S <;> simp [join, split, hz]
  have hcomp_sp : spliceSite S =
      join ∘ Prod.map S.domRestrict (Sᶜ : Set EvenLatticeSite).domRestrict := by
    ext ⟨U, U'⟩ z; by_cases hz : z ∈ S <;> simp [spliceSite, join, hz]
  rw [hcomp_sp, ← Measure.map_map hjoin
    ((Set.measurable_restrict S).prodMap (Set.measurable_restrict Sᶜ)),
    ← Measure.map_prod_map _ _ (Set.measurable_restrict S) (Set.measurable_restrict Sᶜ),
    uniformSiteMeasure_def, Measure.infinitePi_map_restrict', Measure.infinitePi_map_restrict',
    ← TauCeti.Probability.infinitePi_map_pair_domRestrict
      (fun _ : EvenLatticeSite ↦ (volume : Measure unitInterval)) disjoint_compl_right,
    ← uniformSiteMeasure_def, Measure.map_map hjoin hsplit, hcomp_id, Measure.map_id]

private lemma ae_reachSet_nonempty_uniformSiteMeasure {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hmn : m ≤ n) {A : Set ℤ}
    (hAm : A ⊆ lineCoords m) (hA_inf : A.Infinite) (hA_nbdd : ¬ BddBelow A) :
    ∀ᵐ U ∂uniformSiteMeasure, (reachSet (coupledConfig pG pB ξ U) m n A).Nonempty := by
  let E : Set (EvenLatticeSite → Bool) := {η | reachSet η m n A = ∅}
  have hE : MeasurableSet E := measurableSet_reachSet_eq_empty m n A
  rw [ae_iff]
  have heq : {U : EvenLatticeSite → unitInterval |
      ¬ (reachSet (coupledConfig pG pB ξ U) m n A).Nonempty} = coupledConfig pG pB ξ ⁻¹' E := by
    ext U; simp [E, Set.not_nonempty_iff_eq_empty]
  rw [heq, ← Measure.map_apply (measurable_coupledConfig pG pB ξ) hE,
    map_coupledConfig_uniformSiteMeasure]
  exact quenchedMeasure_reachSet_eq_empty hpB hle ξ hmn hAm hA_inf hA_nbdd

private def quenchedPivotSet (pG pB : unitInterval) (ξ : EnvConfig) (m : ℕ) :
    Set (EvenLatticeSite → unitInterval) :=
  {U | sSup (reachSetFromZero (coupledConfig pG pB (envForceBad ξ m) U) m (halfLineNeg 0)) <
    sSup (reachSetFromZero (coupledConfig pG pB (envForceGood ξ m) U) m (halfLineNeg 0))}

private lemma measurableSet_quenchedPivotSet (pG pB : unitInterval) (ξ : EnvConfig) (m : ℕ) :
    MeasurableSet (quenchedPivotSet pG pB ξ m) :=
  measurableSet_lt
    ((measurable_csSup_reachSet 0 m (bddAbove_halfLineLe 0 0)).comp
      (measurable_coupledConfig pG pB (envForceBad ξ m)))
    ((measurable_csSup_reachSet 0 m (bddAbove_halfLineLe 0 0)).comp
      (measurable_coupledConfig pG pB (envForceGood ξ m)))

private lemma pivotSite_even {m : ℕ} (hm : 1 ≤ m) {r : ℤ} (hr : r ∈ lineCoords (m - 1)) :
    Even ((r + 1) + (m : ℤ)) := by
  obtain ⟨k, hk⟩ := hr; exact ⟨k + 1, by omega⟩

private lemma quenched_pivot_prob_ge {pG pB : unitInterval} (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG)
    (ξ : EnvConfig) {m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal ((pG : ℝ) - (pB : ℝ)) ≤
      uniformSiteMeasure (quenchedPivotSet pG pB ξ m) := by
  let ξG := envForceGood ξ m
  let ξB := envForceBad ξ m
  let S_lt : Set EvenLatticeSite := {z | z.1.2 < m}
  let E_lt : Set (EvenLatticeSite → unitInterval) :=
    {U | (reachSetFromZero (coupledConfig pG pB ξB U) (m - 1) (halfLineNeg 0)).Nonempty}
  have hE_lt_ae : ∀ᵐ U ∂uniformSiteMeasure, U ∈ E_lt :=
    ae_reachSet_nonempty_uniformSiteMeasure hpB hle ξB (Nat.zero_le (m - 1))
      (halfLineLe_subset_lineCoords 0 0) (infinite_halfLineLe 0 0) (not_bddBelow_halfLineLe 0 0)
  let E_m : Set (EvenLatticeSite → unitInterval) :=
    {U | (reachSetFromZero (coupledConfig pG pB ξB U) m (halfLineNeg 0)).Nonempty}
  have hE_m_ae : ∀ᵐ U ∂uniformSiteMeasure, U ∈ E_m :=
    ae_reachSet_nonempty_uniformSiteMeasure hpB hle ξB (Nat.zero_le m)
      (halfLineLe_subset_lineCoords 0 0) (infinite_halfLineLe 0 0) (not_bddBelow_halfLineLe 0 0)
  have hne_meas : ∀ k : ℕ, MeasurableSet
      {U | (reachSetFromZero (coupledConfig pG pB ξB U) k (halfLineNeg 0)).Nonempty} := fun k ↦ by
    have heq : {U | (reachSetFromZero (coupledConfig pG pB ξB U) k (halfLineNeg 0)).Nonempty} =
        (coupledConfig pG pB ξB ⁻¹' {η | reachSet η 0 k (halfLineNeg 0) = ∅})ᶜ := by
      ext U
      simp only [reachSetFromZero_def, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_ofPred_eq, Set.nonempty_iff_ne_empty]
    rw [heq]
    exact ((measurableSet_reachSet_eq_empty 0 k (halfLineNeg 0)).preimage
      (measurable_coupledConfig pG pB ξB)).compl
  have hW_m_ae : ∀ᵐ p ∂uniformSiteMeasure.prod uniformSiteMeasure, spliceSite S_lt p ∈ E_m := by
    rw [ae_iff] at hE_m_ae ⊢
    change (uniformSiteMeasure.prod uniformSiteMeasure) (spliceSite S_lt ⁻¹' E_mᶜ) = 0
    rw [← Measure.map_apply (measurable_spliceSite S_lt) (hne_meas m).compl,
      map_spliceSite_uniformSiteMeasure]
    exact hE_m_ae
  let vOf : (EvenLatticeSite → unitInterval) → EvenLatticeSite := fun U ↦
    ⟨(rightEdgeInt (coupledConfig pG pB ξB U) (m - 1) + 1, m),
      pivotSite_even hm (rightEdgeInt_mem_lineCoords _ (m - 1))⟩
  let Pset : Set ((EvenLatticeSite → unitInterval) × (EvenLatticeSite → unitInterval)) :=
    {p | p.1 ∈ E_lt ∧ p.2 (vOf p.1) ∈ Set.Ico pB pG}
  have hPset_meas : MeasurableSet Pset := by
    have hv_eq_meas : ∀ z : EvenLatticeSite, MeasurableSet {U | vOf U = z} := by
      have hr := (measurable_rightEdgeInt (m - 1)).comp (measurable_coupledConfig pG pB ξB)
      intro z
      by_cases hzm : m = z.1.2
      · have hz_eq : {U | vOf U = z} =
            {U | rightEdgeInt (coupledConfig pG pB ξB U) (m - 1) = z.1.1 - 1} := by
          ext U; simp only [Set.mem_ofPred_eq]
          refine ⟨fun h ↦ ?_, fun h1 ↦ EvenLatticeSite.ext (by dsimp [vOf]; omega) hzm⟩
          have h1 := congrArg (fun u : EvenLatticeSite ↦ u.1.1) h; dsimp [vOf] at h1; omega
        rw [hz_eq]; exact (measurableSet_singleton (z.1.1 - 1)).preimage hr
      · have hz_eq : {U | vOf U = z} = ∅ := by
          ext U; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ hzm (congrArg (fun u : EvenLatticeSite ↦ u.1.2) h)
        rw [hz_eq]; exact MeasurableSet.empty
    have heval : Measurable (fun p : (EvenLatticeSite → unitInterval) ×
        (EvenLatticeSite → unitInterval) ↦ p.2 (vOf p.1)) := by
      intro s hs
      have hpre : (fun p : (EvenLatticeSite → unitInterval) × (EvenLatticeSite → unitInterval) ↦
          p.2 (vOf p.1)) ⁻¹' s = ⋃ z : EvenLatticeSite, {p | vOf p.1 = z} ∩ {p | p.2 z ∈ s} := by
        ext p; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun z ↦ ((hv_eq_meas z).preimage measurable_fst).inter
        (hs.preimage ((measurable_pi_apply z).comp measurable_snd))
    exact ((hne_meas (m - 1)).preimage measurable_fst).inter (measurableSet_Ico.preimage heval)
  have hPset_prob : (uniformSiteMeasure.prod uniformSiteMeasure) Pset =
      ENNReal.ofReal ((pG : ℝ) - (pB : ℝ)) := by
    rw [Measure.prod_apply hPset_meas]
    have hsec : ∀ U : EvenLatticeSite → unitInterval,
        uniformSiteMeasure (Prod.mk U ⁻¹' Pset) =
          E_lt.indicator (fun _ ↦ ENNReal.ofReal ((pG : ℝ) - (pB : ℝ))) U := by
      intro U
      by_cases hU : U ∈ E_lt
      · have hpre : Prod.mk U ⁻¹' Pset = (fun U' ↦ U' (vOf U)) ⁻¹' Set.Ico pB pG := by
          ext U'; simp [Pset, hU]
        rw [Set.indicator_of_mem hU, hpre,
          ← Measure.map_apply (measurable_pi_apply (vOf U)) measurableSet_Ico,
          uniformSiteMeasure_def, Measure.infinitePi_map_eval, unitInterval.volume_Ico]
      · have hpre : Prod.mk U ⁻¹' Pset = ∅ := by ext U'; simp [Pset, hU]
        rw [Set.indicator_of_notMem hU, hpre, measure_empty]
    simp_rw [hsec]
    rw [lintegral_congr_ae (hE_lt_ae.mono fun U hU ↦ Set.indicator_of_mem hU _),
      lintegral_const, measure_univ, mul_one]
  have hsub_ae : Pset ≤ᵐ[uniformSiteMeasure.prod uniformSiteMeasure]
      spliceSite S_lt ⁻¹' quenchedPivotSet pG pB ξ m := by
    filter_upwards [hW_m_ae] with p hp_ne ⟨hp_lt, hp_ico⟩
    let W := spliceSite S_lt p
    have hagree_B : reachSetFromZero (coupledConfig pG pB ξB W) (m - 1) (halfLineNeg 0) =
        reachSetFromZero (coupledConfig pG pB ξB p.1) (m - 1) (halfLineNeg 0) :=
      reachSet_congr_of_Ioc (fun z _ hzm ↦ by
        simp [W, spliceSite_of_mem p (show z ∈ S_lt by change z.1.2 < m; omega)]) _
    have hagree_G : reachSetFromZero (coupledConfig pG pB ξG W) (m - 1) (halfLineNeg 0) =
        reachSetFromZero (coupledConfig pG pB ξB p.1) (m - 1) (halfLineNeg 0) :=
      reachSet_congr_of_Ioc (fun z _ hzm ↦ by
        have hne_m : z.1.2 ≠ m := by omega
        simp [W, spliceSite_of_mem p (show z ∈ S_lt by change z.1.2 < m; omega), ξG, ξB, hne_m]) _
    let r : ℤ := rightEdgeInt (coupledConfig pG pB ξB p.1) (m - 1)
    have hr_eq : r = sSup (reachSetFromZero (coupledConfig pG pB ξB p.1) (m - 1)
        (halfLineNeg 0)) := maxReachInt_of_nonempty hp_lt
    have hr_mem : r ∈ reachSetFromZero (coupledConfig pG pB ξB p.1) (m - 1) (halfLineNeg 0) :=
      hr_eq ▸ Int.csSup_mem hp_lt (bddAbove_reachSet_halfLineLe _ 0 (m - 1) 0)
    have hr_le : ∀ x ∈ reachSetFromZero (coupledConfig pG pB ξB p.1) (m - 1) (halfLineNeg 0),
        x ≤ r := fun x hx ↦ hr_eq ▸ le_csSup (bddAbove_reachSet_halfLineLe _ 0 (m - 1) 0) hx
    have hWv : W (vOf p.1) = p.2 (vOf p.1) :=
      spliceSite_of_notMem p (by change ¬ m < m; omega)
    have hvm : (vOf p.1).1.2 = m := rfl
    have hv_openG : coupledConfig pG pB ξG W (vOf p.1) = true := by
      rw [coupledConfig_eq_true_iff, hWv, lineProb_apply, hvm]
      simp only [ξG, envForceGood_same, Bool.false_eq_true, ↓reduceIte]
      exact Subtype.coe_lt_coe.mpr hp_ico.2
    have hv_closedB : coupledConfig pG pB ξB W (vOf p.1) = false := by
      rw [Bool.eq_false_iff, ne_eq, coupledConfig_eq_true_iff, hWv, lineProb_apply, hvm]
      simp only [ξB, envForceBad_same, ↓reduceIte, not_lt]
      exact Subtype.coe_le_coe.mpr hp_ico.1
    have hr1_memG : r + 1 ∈ reachSetFromZero (coupledConfig pG pB ξG W) m (halfLineNeg 0) := by
      obtain ⟨hr_ev, a, ha0, ha_ev, hp_a⟩ := hagree_G ▸ hr_mem
      exact ⟨(vOf p.1).2, a, ha0, ha_ev,
        hp_a.snoc ⟨by change m = m - 1 + 1; omega, .inl rfl⟩ hv_openG⟩
    have hB_le_r : ∀ y ∈ reachSetFromZero (coupledConfig pG pB ξB W) m (halfLineNeg 0), y ≤ r := by
      intro y hy
      rw [reachSetFromZero_def, reachSet_comp _ (Nat.zero_le (m - 1)) (Nat.sub_le m 1)] at hy
      obtain ⟨hy_ev, x, hx_prev, hx_ev, hp_xy⟩ := hy
      have hx_le_r : x ≤ r := hr_le x (hagree_B ▸ hx_prev)
      have habs := hp_xy.abs_sub_fst_le; dsimp at habs; rw [abs_le] at habs
      by_contra hgt
      have hy_eq : y = r + 1 := by omega
      have hsite_eq : (⟨(y, m), hy_ev⟩ : EvenLatticeSite) = vOf p.1 :=
        EvenLatticeSite.ext hy_eq rfl
      have hne_sites : (⟨(x, m - 1), hx_ev⟩ : EvenLatticeSite) ≠ ⟨(y, m), hy_ev⟩ := fun heq ↦ by
        have := congrArg (fun z : EvenLatticeSite ↦ z.1.2) heq; dsimp at this; omega
      have hopenB := hp_xy.end_true_of_ne hne_sites
      rw [hsite_eq, hv_closedB] at hopenB
      exact Bool.false_ne_true hopenB
    have hsupB_le : sSup (reachSetFromZero (coupledConfig pG pB ξB W) m (halfLineNeg 0)) ≤ r :=
      csSup_le hp_ne hB_le_r
    have hsupG_ge : r + 1 ≤
        sSup (reachSetFromZero (coupledConfig pG pB ξG W) m (halfLineNeg 0)) :=
      le_csSup (bddAbove_reachSet_halfLineLe _ 0 m 0) hr1_memG
    change sSup (reachSetFromZero (coupledConfig pG pB ξB W) m (halfLineNeg 0)) <
      sSup (reachSetFromZero (coupledConfig pG pB ξG W) m (halfLineNeg 0))
    omega
  rw [← hPset_prob]
  conv_rhs => rw [← map_spliceSite_uniformSiteMeasure S_lt]
  rw [Measure.map_apply (measurable_spliceSite S_lt) (measurableSet_quenchedPivotSet pG pB ξ m)]
  exact measure_mono_ae hsub_ae

/-- Annealed pivot probability inequality: for $0 < p_B \le p_G$, $1 \le m$, and every
$\delta \in [0, 1]$, the probability that $\max G_m > \max B_m$ is at least $p_G - p_B$. -/
theorem sub_le_couplingMeasure_real_pivot {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) {m : ℕ} (hm : 1 ≤ m) :
    (pG : ℝ) - (pB : ℝ) ≤ (couplingMeasure δ).real
      {ω | sSup (reachSetFromZero (coupledConfig pG pB (envForceBad ω.1 m) ω.2.1) m
          (halfLineNeg 0)) <
        sSup (reachSetFromZero (coupledConfig pG pB (envForceGood ω.1 m) ω.2.1) m
          (halfLineNeg 0))} := by
  let S : Set CouplingSpace := {ω | ω.2.1 ∈ quenchedPivotSet pG pB ω.1 m}
  have hS_meas : MeasurableSet S := measurableSet_lt
    ((measurable_csSup_reachSet 0 m (bddAbove_halfLineLe 0 0)).comp
      (measurable_coupled_envMap pG pB (measurable_envForceBad m)))
    ((measurable_csSup_reachSet 0 m (bddAbove_halfLineLe 0 0)).comp
      (measurable_coupled_envMap pG pB (measurable_envForceGood m)))
  have hbound : ENNReal.ofReal ((pG : ℝ) - (pB : ℝ)) ≤ couplingMeasure δ S := by
    rw [couplingMeasure_def, Measure.prod_apply hS_meas]
    have hsec : ∀ ξ : EnvConfig, ENNReal.ofReal ((pG : ℝ) - (pB : ℝ)) ≤
        (uniformSiteMeasure.prod uniformAuxMeasure) (Prod.mk ξ ⁻¹' S) := fun ξ ↦ by
      have hpre : Prod.mk ξ ⁻¹' S = Prod.fst ⁻¹' quenchedPivotSet pG pB ξ m := rfl
      rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_quenchedPivotSet pG pB ξ m),
        Measure.map_fst_prod, measure_univ, one_smul]
      exact quenched_pivot_prob_ge hpB hle ξ hm
    calc
      ENNReal.ofReal ((pG : ℝ) - (pB : ℝ))
        = ∫⁻ _ξ, ENNReal.ofReal ((pG : ℝ) - (pB : ℝ)) ∂envMeasure δ := by
            rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ξ, (uniformSiteMeasure.prod uniformAuxMeasure) (Prod.mk ξ ⁻¹' S) ∂envMeasure δ :=
            lintegral_mono hsec
  rw [measureReal_def, ← ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hbound

private lemma quenched_lintegral_lineEdgeDiff_ge {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (ξ : EnvConfig) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ENNReal.ofReal (2 * ((pG : ℝ) - (pB : ℝ))) ≤
      ∫⁻ U, ENNReal.ofReal (lineEdgeDiff pG pB m n (ξ, U, fun _ ↦ 0) : ℝ)
        ∂uniformSiteMeasure := by
  let ξG := envForceGood ξ m
  let ξB := envForceBad ξ m
  let S_le : Set EvenLatticeSite := {z | z.1.2 ≤ m}
  let f : (EvenLatticeSite → unitInterval) → ℝ≥0∞ :=
    fun U ↦ ENNReal.ofReal (lineEdgeDiff pG pB m n (ξ, U, fun _ ↦ 0) : ℝ)
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_lineEdgeDiff pG pB m n).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))))
  rw [← map_spliceSite_uniformSiteMeasure S_le, lintegral_map hf_meas (measurable_spliceSite S_le),
    lintegral_prod
      (fun a : (EvenLatticeSite → unitInterval) × (EvenLatticeSite → unitInterval) ↦
        f (spliceSite S_le a))
      (hf_meas.comp (measurable_spliceSite S_le)).aemeasurable]
  have hae_unbdd : ∀ᵐ U ∂uniformSiteMeasure,
      ¬ BddBelow (reachSetFromZero (coupledConfig pG pB ξB U) m (halfLineNeg 0)) := by
    have hall : ∀ k : ℕ, ∀ᵐ U ∂uniformSiteMeasure,
        (reachSet (coupledConfig pG pB ξB U) 0 m (halfLineLe 0 (-2 * (k : ℤ)))).Nonempty :=
      fun k ↦ ae_reachSet_nonempty_uniformSiteMeasure hpB hle ξB (Nat.zero_le m)
        (halfLineLe_subset_lineCoords 0 _) (infinite_halfLineLe 0 _) (not_bddBelow_halfLineLe 0 _)
    filter_upwards [ae_all_iff.mpr hall] with U hU ⟨L, hL⟩
    let k : ℕ := ((m : ℤ) - L).toNat + 1
    obtain ⟨y, hy⟩ := hU k
    have hy_le := le_add_sub_of_mem_reachSet_halfLineLe hy
    have hLy := hL (reachSet_mono_set _ 0 m (halfLineLe_mono (by omega : -2 * (k : ℤ) ≤ 0)) hy)
    omega
  let Ev := quenchedPivotSet pG pB ξ m
  have hEv_meas := measurableSet_quenchedPivotSet pG pB ξ m
  have hinner_ge : ∀ᵐ U ∂uniformSiteMeasure,
      2 * Ev.indicator (fun _ ↦ (1 : ℝ≥0∞)) U ≤
        ∫⁻ U', f (spliceSite S_le (U, U')) ∂uniformSiteMeasure := by
    filter_upwards [hae_unbdd] with U hU_nbdd
    by_cases hU_ev : U ∈ Ev
    · simp only [Set.indicator_of_mem hU_ev, mul_one]
      let Bm : Set ℤ := reachSetFromZero (coupledConfig pG pB ξB U) m (halfLineNeg 0)
      let Gm : Set ℤ := reachSetFromZero (coupledConfig pG pB ξG U) m (halfLineNeg 0)
      have hBG : Bm ⊆ Gm :=
        reachSet_mono_config (coupledConfig_envForceBad_le_envForceGood hle ξ m U) 0 m _
      have hGm_line : Gm ⊆ lineCoords m := reachSet_subset_lineCoords _ 0 m _
      have hBm_inf : Bm.Infinite := fun hfin ↦ hU_nbdd hfin.bddBelow
      have hGm_bdd : BddAbove Gm := bddAbove_reachSet_halfLineLe _ 0 m 0
      have hae_ne := ae_reachSet_nonempty_uniformSiteMeasure hpB hle ξ hmn (hBG.trans hGm_line)
        hBm_inf hU_nbdd
      have hae_eq : (fun U' ↦ f (spliceSite S_le (U, U'))) =ᵐ[uniformSiteMeasure]
          fun U' ↦ ENNReal.ofReal
            (((sSup (reachSet (coupledConfig pG pB ξ U') m n Gm) : ℤ) : ℝ) -
              ((sSup (reachSet (coupledConfig pG pB ξ U') m n Bm) : ℤ) : ℝ)) := by
        filter_upwards [hae_ne] with U' hne'
        let W := spliceSite S_le (U, U')
        have hBm_W : reachSetFromZero (coupledConfig pG pB ξB W) m (halfLineNeg 0) = Bm :=
          reachSet_congr_of_Ioc (fun z _ hzm ↦ by
            simp [W, spliceSite_of_mem (S := S_le) (U, U') hzm]) _
        have hGm_W : reachSetFromZero (coupledConfig pG pB ξG W) m (halfLineNeg 0) = Gm :=
          reachSet_congr_of_Ioc (fun z _ hzm ↦ by
            simp [W, spliceSite_of_mem (S := S_le) (U, U') hzm]) _
        have htailB : reachSetFromZero (coupledConfig pG pB ξB W) n (halfLineNeg 0) =
            reachSet (coupledConfig pG pB ξ U') m n Bm := by
          rw [reachSetFromZero_def, reachSet_comp _ (Nat.zero_le m) hmn, ← reachSetFromZero_def,
            hBm_W]
          exact reachSet_congr_of_Ioc (fun z hzm _ ↦ by
            simp [W, spliceSite_of_notMem (S := S_le) (U, U') (not_le_of_gt hzm), ξB, hzm.ne']) _
        have htailG : reachSetFromZero (coupledConfig pG pB ξG W) n (halfLineNeg 0) =
            reachSet (coupledConfig pG pB ξ U') m n Gm := by
          rw [reachSetFromZero_def, reachSet_comp _ (Nat.zero_le m) hmn, ← reachSetFromZero_def,
            hGm_W]
          exact reachSet_congr_of_Ioc (fun z hzm _ ↦ by
            simp [W, spliceSite_of_notMem (S := S_le) (U, U') (not_le_of_gt hzm), ξG, hzm.ne']) _
        have hneB_W : (reachSetFromZero (coupledConfig pG pB ξB W) n (halfLineNeg 0)).Nonempty :=
          htailB.symm ▸ hne'
        have hneG_W : (reachSetFromZero (coupledConfig pG pB ξG W) n (halfLineNeg 0)).Nonempty :=
          htailG.symm ▸ (hne'.mono (reachSet_mono_set _ m n hBG))
        change ENNReal.ofReal (lineEdgeDiff pG pB m n (ξ, W, fun _ ↦ 0) : ℝ) = _
        rw [lineEdgeDiff_def, rightEdgeInt_def, rightEdgeInt_def,
          maxReachInt_of_nonempty hneG_W, maxReachInt_of_nonempty hneB_W,
          halfLineLe_zero, ← reachSetFromZero_def, ← reachSetFromZero_def, htailG, htailB,
          Int.cast_sub]
      rw [lintegral_congr_ae hae_eq]
      let g : (EvenLatticeSite → Bool) → ℝ≥0∞ := fun η ↦
        ENNReal.ofReal (((sSup (reachSet η m n Gm) : ℤ) : ℝ) -
          ((sSup (reachSet η m n Bm) : ℤ) : ℝ))
      have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp
        (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
          (measurable_csSup_reachSet m n hGm_bdd)).sub
          ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
            (measurable_csSup_reachSet m n (hGm_bdd.mono hBG))))
      change (2 : ℝ≥0∞) ≤ ∫⁻ U', g (coupledConfig pG pB ξ U') ∂uniformSiteMeasure
      rw [← lintegral_map hg_meas (measurable_coupledConfig pG pB ξ),
        map_coupledConfig_uniformSiteMeasure]
      exact two_le_lintegral_csSup_reachSet_sub hpB hle ξ hmn hBG hGm_line hBm_inf hU_nbdd
        hGm_bdd hU_ev
    · simp [Set.indicator_of_notMem hU_ev]
  calc
    ENNReal.ofReal (2 * ((pG : ℝ) - (pB : ℝ)))
      = 2 * ENNReal.ofReal ((pG : ℝ) - (pB : ℝ)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ 2 * uniformSiteMeasure Ev := by gcongr; exact quenched_pivot_prob_ge hpB hle ξ hm
    _ = ∫⁻ U, 2 * Ev.indicator (fun _ ↦ (1 : ℝ≥0∞)) U ∂uniformSiteMeasure := by
          rw [lintegral_const_mul 2 (measurable_const.indicator hEv_meas)]
          change 2 * uniformSiteMeasure Ev =
            2 * ∫⁻ U, Ev.indicator (1 : (EvenLatticeSite → unitInterval) → ℝ≥0∞) U
              ∂uniformSiteMeasure
          rw [lintegral_indicator_one hEv_meas]
    _ ≤ ∫⁻ U, ∫⁻ U', f (spliceSite S_le (U, U')) ∂uniformSiteMeasure ∂uniformSiteMeasure :=
          lintegral_mono_ae hinner_ge

/-- Expected single-line gain: for $0 < p_B \le p_G$, every $\delta \in [0, 1]$, and every
$1 \le m \le n$, $\mathbb{E}[\Delta_m r_n] \ge 2(p_G - p_B)$. -/
theorem two_mul_sub_le_integral_lineEdgeDiff {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    2 * ((pG : ℝ) - (pB : ℝ)) ≤
      ∫ ω, (lineEdgeDiff pG pB m n ω : ℝ) ∂couplingMeasure δ := by
  have hint := integrable_lineEdgeDiff hpB hle δ m n
  have hnn : 0 ≤ᵐ[couplingMeasure δ] fun ω ↦ (lineEdgeDiff pG pB m n ω : ℝ) :=
    (ae_lineEdgeDiff_nonneg hpB hle δ m n).mono fun ω h ↦ by
      change (0 : ℝ) ≤ (lineEdgeDiff pG pB m n ω : ℝ); exact_mod_cast h
  have h_enn : ENNReal.ofReal (2 * ((pG : ℝ) - (pB : ℝ))) ≤
      ENNReal.ofReal (∫ ω, (lineEdgeDiff pG pB m n ω : ℝ) ∂couplingMeasure δ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn, couplingMeasure_def,
      lintegral_prod (fun ω : CouplingSpace ↦ ENNReal.ofReal (lineEdgeDiff pG pB m n ω : ℝ))
        (ENNReal.measurable_ofReal.comp ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
          (measurable_lineEdgeDiff pG pB m n))).aemeasurable]
    have hsec : ∀ ξ : EnvConfig, ENNReal.ofReal (2 * ((pG : ℝ) - (pB : ℝ))) ≤
        ∫⁻ q, ENNReal.ofReal (lineEdgeDiff pG pB m n (ξ, q) : ℝ)
          ∂uniformSiteMeasure.prod uniformAuxMeasure := fun ξ ↦ by
      have hfst : uniformSiteMeasure =
          (uniformSiteMeasure.prod uniformAuxMeasure).map Prod.fst := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      let gξ : (EvenLatticeSite → unitInterval) → ℝ≥0∞ :=
        fun U ↦ ENNReal.ofReal (lineEdgeDiff pG pB m n (ξ, U, fun _ ↦ 0) : ℝ)
      have hgξ : Measurable gξ :=
        ENNReal.measurable_ofReal.comp ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
          ((measurable_lineEdgeDiff pG pB m n).comp
            (measurable_const.prodMk (measurable_id.prodMk measurable_const))))
      change ENNReal.ofReal (2 * ((pG : ℝ) - (pB : ℝ))) ≤
        ∫⁻ q, gξ q.1 ∂uniformSiteMeasure.prod uniformAuxMeasure
      rw [← lintegral_map hgξ measurable_fst, ← hfst]
      exact quenched_lintegral_lineEdgeDiff_ge hpB hle ξ hm hmn
    calc
      ENNReal.ofReal (2 * ((pG : ℝ) - (pB : ℝ)))
        = ∫⁻ _ξ, ENNReal.ofReal (2 * ((pG : ℝ) - (pB : ℝ))) ∂envMeasure δ := by
            rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ξ, ∫⁻ q, ENNReal.ofReal (lineEdgeDiff pG pB m n (ξ, q) : ℝ)
            ∂uniformSiteMeasure.prod uniformAuxMeasure ∂envMeasure δ := lintegral_mono hsec
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn)).mp h_enn

/-- Critical-bad-line specialization of `two_mul_sub_le_integral_lineEdgeDiff` for
$p_B = \widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem two_mul_sub_crit_le_integral_lineEdgeDiff {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (δ : unitInterval) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    2 * ((pG : ℝ) - orientedSiteCritProb) ≤
      ∫ ω, (lineEdgeDiff pG orientedSiteCritUnit m n ω : ℝ) ∂couplingMeasure δ :=
  two_mul_sub_le_integral_lineEdgeDiff orientedSiteCritProb_pos hle δ hm hmn

end SingleLineGain

/-! ### Section 3: Russo Polynomial Derivative and General Bad-Line Lower Bound -/

section RussoPolynomial

/-- Extension of a finite good/bad word $w \in \{0, 1\}^n$ to `EnvConfig`, assigning $w_{i - 1}$
to lines $1 \le i \le n$ and `true` (bad) elsewhere. -/
def wordToEnv {n : ℕ} (w : Fin n → Bool) (i : ℕ) : Bool :=
  if h : 1 ≤ i ∧ i ≤ n then w ⟨i - 1, by omega⟩ else true

private def envToWord (n : ℕ) (ξ : EnvConfig) (j : Fin n) : Bool := ξ (j.1 + 1)

private lemma measurable_envToWord (n : ℕ) : Measurable (envToWord n) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (j.1 + 1)

private lemma map_envToWord_envMeasure (δ : unitInterval) (n : ℕ) :
    (envMeasure δ).map (envToWord n) = bernoulliHomMeasure (Fin n) δ := by
  rw [envMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
    bernoulliProdMeasure_def, bernoulliProdMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ Fin.ext (by omega)

private lemma rightEdgeInt_congr_env {pG pB : unitInterval} {ξ₁ ξ₂ : EnvConfig} {n : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → ξ₁ i = ξ₂ i) (U : EvenLatticeSite → unitInterval) :
    rightEdgeInt (coupledConfig pG pB ξ₁ U) n = rightEdgeInt (coupledConfig pG pB ξ₂ U) n := by
  have hset := reachSet_congr_of_Ioc (η₁ := coupledConfig pG pB ξ₁ U)
    (η₂ := coupledConfig pG pB ξ₂ U) (m := 0) (n := n)
    (fun z hz0 hzn ↦ by simp [coupledConfig_apply, lineProb_apply, h z.1.2 (by omega) hzn])
    (halfLineLe 0 0)
  rw [rightEdgeInt_def, rightEdgeInt_def]
  by_cases hne : (reachSet (coupledConfig pG pB ξ₁ U) 0 n (halfLineLe 0 0)).Nonempty
  · rw [maxReachInt_of_nonempty hne, maxReachInt_of_nonempty (hset ▸ hne), hset]
  · have hemp₁ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [maxReachInt_of_eq_empty hemp₁, maxReachInt_of_eq_empty (hset ▸ hemp₁)]

private lemma quenched_integral_rightEdgeInt_congr_env (pG pB : unitInterval)
    (ξ₁ ξ₂ : EnvConfig) (n : ℕ) (h : ∀ i, 1 ≤ i → i ≤ n → ξ₁ i = ξ₂ i) :
    (∫ η, (rightEdgeInt η n : ℝ) ∂quenchedMeasure pG pB ξ₁) =
      ∫ η, (rightEdgeInt η n : ℝ) ∂quenchedMeasure pG pB ξ₂ := by
  have hm : Measurable (fun η : EvenLatticeSite → Bool ↦ (rightEdgeInt η n : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_rightEdgeInt n)
  rw [← map_coupledConfig_uniformSiteMeasure pG pB ξ₁,
    ← map_coupledConfig_uniformSiteMeasure pG pB ξ₂,
    integral_map (measurable_coupledConfig pG pB ξ₁).aemeasurable hm.aestronglyMeasurable,
    integral_map (measurable_coupledConfig pG pB ξ₂).aemeasurable hm.aestronglyMeasurable]
  congr 1; ext U; exact congrArg (Int.cast : ℤ → ℝ) (rightEdgeInt_congr_env h U)

/-- Quenched expected right edge $\mathbb{E}^w[r_n]$ for a finite good/bad word
$w \in \{0, 1\}^n$ specifying the status of lines $H_1, \dots, H_n$. -/
noncomputable def wordQuenchedEdge (pG pB : unitInterval) (n : ℕ) (w : Fin n → Bool) : ℝ :=
  ∫ η, (rightEdgeInt η n : ℝ) ∂quenchedMeasure pG pB (wordToEnv w)

/-- Definitional expansion of `wordQuenchedEdge`. -/
theorem wordQuenchedEdge_def (pG pB : unitInterval) (n : ℕ) (w : Fin n → Bool) :
    wordQuenchedEdge pG pB n w =
      ∫ η, (rightEdgeInt η n : ℝ) ∂quenchedMeasure pG pB (wordToEnv w) := rfl

/-- Single-line weight $\mu_q(b)$ at good-line density $q \in \mathbb{R}$, assigning $q$ to
`false` (good) and $1 - q$ to `true` (bad). -/
def lineWeight (q : ℝ) (b : Bool) : ℝ := if b then 1 - q else q

/-- Definitional expansion of `lineWeight`. -/
theorem lineWeight_def (q : ℝ) (b : Bool) : lineWeight q b = if b then 1 - q else q := rfl

/-- Evaluating `lineWeight q false` gives $q$. -/
@[simp, grind =] theorem lineWeight_false (q : ℝ) : lineWeight q false = q := rfl

/-- Evaluating `lineWeight q true` gives $1 - q$. -/
@[simp, grind =] theorem lineWeight_true (q : ℝ) : lineWeight q true = 1 - q := rfl

/-- Finite multilinear polynomial function $q \mapsto \sum_{w \in \{0, 1\}^n}
(\prod_{j = 1}^n \mu_q(w_j))\,\mathbb{E}^w[r_n]$ expressing $a_n$ in the good-line density
$q = 1 - \delta$. -/
noncomputable def goodDensityPolyEdge (pG pB : unitInterval) (n : ℕ) (q : ℝ) : ℝ :=
  ∑ w : Fin n → Bool, (∏ j : Fin n, lineWeight q (w j)) * wordQuenchedEdge pG pB n w

/-- Definitional expansion of `goodDensityPolyEdge`. -/
theorem goodDensityPolyEdge_def (pG pB : unitInterval) (n : ℕ) (q : ℝ) :
    goodDensityPolyEdge pG pB n q =
      ∑ w : Fin n → Bool, (∏ j : Fin n, lineWeight q (w j)) * wordQuenchedEdge pG pB n w := rfl

/-- Explicit `Polynomial ℝ` witness whose evaluation at $q$ equals
`goodDensityPolyEdge pG pB n q`. -/
noncomputable def goodDensityPolynomial (pG pB : unitInterval) (n : ℕ) : Polynomial ℝ :=
  ∑ w : Fin n → Bool, (∏ j : Fin n, if w j then 1 - Polynomial.X else Polynomial.X) *
    Polynomial.C (wordQuenchedEdge pG pB n w)

/-- Definitional expansion of `goodDensityPolynomial`. -/
theorem goodDensityPolynomial_def (pG pB : unitInterval) (n : ℕ) :
    goodDensityPolynomial pG pB n = ∑ w : Fin n → Bool,
      (∏ j : Fin n, if w j then 1 - Polynomial.X else Polynomial.X) *
        Polynomial.C (wordQuenchedEdge pG pB n w) := rfl

/-- Evaluating `goodDensityPolynomial pG pB n` at any $q \in \mathbb{R}$ recovers
`goodDensityPolyEdge pG pB n q`. -/
@[simp, grind =]
theorem eval_goodDensityPolynomial (pG pB : unitInterval) (n : ℕ) (q : ℝ) :
    (goodDensityPolynomial pG pB n).eval q = goodDensityPolyEdge pG pB n q := by
  rw [goodDensityPolynomial_def, goodDensityPolyEdge_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases w j <;> simp

/-- For $0 < p_B \le p_G$ and $\delta \in [0, 1]$, `expectedRightEdge pG pB δ n` coincides with
`goodDensityPolyEdge pG pB n (1 - δ)`. -/
theorem expectedRightEdge_eq_goodDensityPolyEdge {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) (n : ℕ) :
    expectedRightEdge pG pB δ n = goodDensityPolyEdge pG pB n (1 - (δ : ℝ)) := by
  rw [expectedRightEdge_eq_integral_quenched hpB hle δ n]
  have hcongr : (fun ξ : EnvConfig ↦ ∫ η, (rightEdgeInt η n : ℝ) ∂quenchedMeasure pG pB ξ) =
      fun ξ ↦ wordQuenchedEdge pG pB n (envToWord n ξ) := by
    ext ξ; dsimp only [wordQuenchedEdge]
    exact quenched_integral_rightEdgeInt_congr_env pG pB ξ (wordToEnv (envToWord n ξ)) n
      fun i hi1 hin ↦ by simp [wordToEnv, envToWord, hi1, hin, Nat.sub_add_cancel hi1]
  rw [hcongr,
    ← integral_map (measurable_envToWord n).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
    map_envToWord_envMeasure δ n, bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype,
    tsum_fintype, goodDensityPolyEdge_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases w j <;> simp [lineWeight]

private lemma sum_bool_flip_coord {n : ℕ} (k : Fin n) (q : ℝ) (c : (Fin n → Bool) → ℝ) :
    (∑ w : Fin n → Bool,
        (if w k then (-1 : ℝ) else 1) *
          (∏ j ∈ Finset.univ.erase k, lineWeight q (w j)) * c w) =
      ∑ w : Fin n → Bool,
        (∏ j : Fin n, lineWeight q (w j)) *
          (c (Function.update w k false) - c (Function.update w k true)) := by
  let Ff : Finset (Fin n → Bool) := Finset.univ.filter fun w ↦ w k = false
  let Ft : Finset (Fin n → Bool) := Finset.univ.filter fun w ↦ w k ≠ false
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin n → Bool ↦ w k = false),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin n → Bool ↦ w k = false)]
  have hbij : ∀ (g : (Fin n → Bool) → ℝ),
      ∑ w ∈ Ft, g w = ∑ w ∈ Ff, g (Function.update w k true) := fun g ↦
    (Finset.sum_bij (fun w _ ↦ Function.update w k true)
      (fun w _ ↦ by simp [Ft])
      (fun w₁ hw₁ w₂ hw₂ heq ↦ by
        ext j; by_cases hjk : j = k
        · subst hjk; rw [(Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2]
        · simpa [hjk] using congrFun heq j)
      (fun w hw ↦ ⟨Function.update w k false, by simp [Ff], by
        ext j; by_cases hjk : j = k
        · subst hjk; simp [Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hw).2]
        · simp [hjk]⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij, hbij, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwk : w k = false := (Finset.mem_filter.mp hw).2
  have hup_f : Function.update w k false = w := by
    ext j; by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [*]
  have hup_tt : Function.update (Function.update w k true) k true = Function.update w k true := by
    ext j; by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [*]
  have hup_tf : Function.update (Function.update w k true) k false = w := by
    ext j; by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [*]
  have herase_eq : (∏ j ∈ Finset.univ.erase k, lineWeight q (Function.update w k true j)) =
      ∏ j ∈ Finset.univ.erase k, lineWeight q (w j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  have hprod_f : (∏ j : Fin n, lineWeight q (w j)) =
      q * ∏ j ∈ Finset.univ.erase k, lineWeight q (w j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hwk, lineWeight]; simp
  have hprod_t : (∏ j : Fin n, lineWeight q (Function.update w k true j)) =
      (1 - q) * ∏ j ∈ Finset.univ.erase k, lineWeight q (w j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), herase_eq]; simp [lineWeight]
  rw [hprod_f, hprod_t, herase_eq, hup_f, hup_tf, hup_tt]
  simp only [hwk, Bool.false_eq_true, ↓reduceIte, Function.update_self]; ring

private lemma quenched_update_eq_wordQuenchedEdge (pG pB : unitInterval) {n : ℕ} (k : Fin n)
    (b : Bool) (ξ : EnvConfig) :
    (∫ η, (rightEdgeInt η n : ℝ) ∂quenchedMeasure pG pB (Function.update ξ (k.1 + 1) b)) =
      wordQuenchedEdge pG pB n (Function.update (envToWord n ξ) k b) := by
  dsimp only [wordQuenchedEdge]
  refine quenched_integral_rightEdgeInt_congr_env pG pB
    (Function.update ξ (k.1 + 1) b) (wordToEnv (Function.update (envToWord n ξ) k b)) n
    fun i hi1 hin ↦ ?_
  by_cases him : i = k.1 + 1
  · subst him; simp [wordToEnv, hi1, hin]
  · have hne_k : (⟨i - 1, by omega⟩ : Fin n) ≠ k := fun h ↦ him (by
      have := congrArg Fin.val h; dsimp at this; omega)
    simp [wordToEnv, envToWord, him, hi1, hin, hne_k, Nat.sub_add_cancel hi1]

private lemma integral_lineEdgeDiff_eq_sum_word {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) {n : ℕ} (k : Fin n) :
    (∫ ω, (lineEdgeDiff pG pB (k.1 + 1) n ω : ℝ) ∂couplingMeasure δ) =
      ∑ w : Fin n → Bool,
        (∏ j : Fin n, lineWeight (1 - (δ : ℝ)) (w j)) *
          (wordQuenchedEdge pG pB n (Function.update w k false) -
            wordQuenchedEdge pG pB n (Function.update w k true)) := by
  let m : ℕ := k.1 + 1
  have heq_fn : (fun ω : CouplingSpace ↦ (lineEdgeDiff pG pB m n ω : ℝ)) =
      fun ω ↦ (rightEdgeInt (coupledConfig pG pB (envForceGood ω.1 m) ω.2.1) n : ℝ) -
        (rightEdgeInt (coupledConfig pG pB (envForceBad ω.1 m) ω.2.1) n : ℝ) := by
    ext ω; simp [lineEdgeDiff_def]
  have hfub : ∀ b : Bool,
      (∫ ω, (rightEdgeInt (coupledConfig pG pB (Function.update ω.1 m b) ω.2.1) n : ℝ)
        ∂couplingMeasure δ) =
      ∫ ξ, wordQuenchedEdge pG pB n (Function.update (envToWord n ξ) k b) ∂envMeasure δ := by
    intro b
    have hint := integrable_rightEdgeInt_comp_envMap hpB hle δ (measurable_update_env m b) n
    rw [couplingMeasure_def] at hint ⊢
    rw [integral_prod _ hint]; congr 1 with ξ
    rw [← quenched_update_eq_wordQuenchedEdge pG pB k b ξ]
    let g : (EvenLatticeSite → Bool) → ℝ := fun η ↦ (rightEdgeInt η n : ℝ)
    have hg : Measurable g :=
      (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_rightEdgeInt n)
    have hfst : uniformSiteMeasure =
        (uniformSiteMeasure.prod uniformAuxMeasure).map Prod.fst := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← map_coupledConfig_uniformSiteMeasure pG pB (Function.update ξ m b),
      integral_map (measurable_coupledConfig pG pB _).aemeasurable hg.aestronglyMeasurable]
    conv_rhs => rw [hfst]
    exact (integral_map (f := fun x ↦ g (coupledConfig pG pB (Function.update ξ m b) x))
      measurable_fst.aemeasurable
      (hg.comp (measurable_coupledConfig pG pB _)).aestronglyMeasurable).symm
  rw [heq_fn, integral_sub
    (integrable_rightEdgeInt_comp_envMap hpB hle δ (measurable_envForceGood m) n)
    (integrable_rightEdgeInt_comp_envMap hpB hle δ (measurable_envForceBad m) n)]
  dsimp only [envForceGood_def, envForceBad_def]; rw [hfub false, hfub true]
  let cG : (Fin n → Bool) → ℝ := fun w ↦ wordQuenchedEdge pG pB n (Function.update w k false)
  let cB : (Fin n → Bool) → ℝ := fun w ↦ wordQuenchedEdge pG pB n (Function.update w k true)
  change (∫ ξ, cG (envToWord n ξ) ∂envMeasure δ) - (∫ ξ, cB (envToWord n ξ) ∂envMeasure δ) = _
  rw [← integral_map (measurable_envToWord n).aemeasurable
      (measurable_of_countable cG).aestronglyMeasurable,
    ← integral_map (measurable_envToWord n).aemeasurable
      (measurable_of_countable cB).aestronglyMeasurable,
    map_envToWord_envMeasure δ n, bernoulliHomMeasure_def,
    integral_bernoulliProdMeasure_fintype, integral_bernoulliProdMeasure_fintype,
    tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw_eq : (∏ j : Fin n, if w j then (δ : ℝ) else 1 - (δ : ℝ)) =
      ∏ j : Fin n, lineWeight (1 - (δ : ℝ)) (w j) :=
    Finset.prod_congr rfl fun j _ ↦ by cases w j <;> simp [lineWeight]
  rw [hw_eq, ← mul_sub]

private lemma hasDerivAt_finset_prod_lineWeight {n : ℕ} (w : Fin n → Bool) (q₀ : ℝ)
    (s : Finset (Fin n)) :
    HasDerivAt (fun q ↦ ∏ j ∈ s, lineWeight q (w j))
      (∑ k ∈ s, (∏ j ∈ s.erase k, lineWeight q₀ (w j)) *
        (if w k then (-1 : ℝ) else 1)) q₀ := by
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const q₀ (1 : ℝ)
  | insert a s ha ih =>
    have hlin : HasDerivAt (fun q ↦ lineWeight q (w a)) (if w a then (-1 : ℝ) else 1) q₀ := by
      cases w a
      · exact hasDerivAt_id' q₀
      · have hd := ((hasDerivAt_const q₀ (1 : ℝ)).fun_add
          ((hasDerivAt_id' q₀).const_mul (-1 : ℝ))).congr_deriv (by ring : (0 : ℝ) + -1 * 1 = -1)
        exact hd.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [lineWeight]; ring)
    have hmul := hlin.mul ih
    have hfun : (fun q ↦ lineWeight q (w a)) * (fun q ↦ ∏ j ∈ s, lineWeight q (w j)) =
        fun q ↦ ∏ j ∈ insert a s, lineWeight q (w j) := by ext q; simp [Finset.prod_insert ha]
    rw [hfun] at hmul; refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (if w a then (-1 : ℝ) else 1),
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hka.symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)), mul_assoc]

/-- Russo derivative formula for `goodDensityPolyEdge`: at good-line density $q = 1 - \delta$,
$\frac{\mathrm{d}}{\mathrm{d}q} a_n(q) = \sum_{m = 1}^n \mathbb{E}_\delta[\Delta_m r_n]$. -/
theorem hasDerivAt_goodDensityPolyEdge {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) (n : ℕ) :
    HasDerivAt (goodDensityPolyEdge pG pB n)
      (∑ m ∈ Finset.Icc 1 n, ∫ ω, (lineEdgeDiff pG pB m n ω : ℝ) ∂couplingMeasure δ)
      (1 - (δ : ℝ)) := by
  let q₀ : ℝ := 1 - (δ : ℝ)
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin n → Bool))) fun w _ ↦
    (hasDerivAt_finset_prod_lineWeight w q₀ Finset.univ).mul_const (wordQuenchedEdge pG pB n w)
  have hfun_eq : (∑ w : Fin n → Bool,
      fun q ↦ (∏ j : Fin n, lineWeight q (w j)) * wordQuenchedEdge pG pB n w) =
      goodDensityPolyEdge pG pB n := by ext q; simp [goodDensityPolyEdge_def]
  rw [hfun_eq] at hsum; refine hsum.congr_deriv ?_
  have hswap : (∑ w : Fin n → Bool,
      (∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, lineWeight q₀ (w j)) *
        (if w k then (-1 : ℝ) else 1)) * wordQuenchedEdge pG pB n w) =
      ∑ k : Fin n, ∑ w : Fin n → Bool,
        (if w k then (-1 : ℝ) else 1) *
          (∏ j ∈ Finset.univ.erase k, lineWeight q₀ (w j)) * wordQuenchedEdge pG pB n w := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]
  have hterm : ∀ k : Fin n,
      (∑ w : Fin n → Bool, (if w k then (-1 : ℝ) else 1) *
        (∏ j ∈ Finset.univ.erase k, lineWeight q₀ (w j)) * wordQuenchedEdge pG pB n w) =
      ∫ ω, (lineEdgeDiff pG pB (k.1 + 1) n ω : ℝ) ∂couplingMeasure δ := fun k ↦ by
    rw [sum_bool_flip_coord k q₀, ← integral_lineEdgeDiff_eq_sum_word hpB hle δ k]
  simp_rw [hterm]
  refine Finset.sum_bij (fun (k : Fin n) _ ↦ k.1 + 1)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun m hm ↦ by
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hm1⟩)
    (fun _ _ ↦ rfl)

private lemma expectedRightEdge_at_one_eq_hom {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (n : ℕ) :
    expectedRightEdge pG pB 1 n = expectedRightEdge pB pB 1 n := by
  have henv1 : envMeasure 1 = Measure.dirac (fun _ ↦ true) := by
    rw [envMeasure_def]; exact bernoulliHomMeasure_one ℕ
  have hq : quenchedMeasure pG pB (fun _ ↦ true) = quenchedMeasure pB pB (fun _ ↦ true) := rfl
  rw [expectedRightEdge_eq_integral_quenched hpB hle 1 n,
    expectedRightEdge_eq_integral_quenched hpB le_rfl 1 n, henv1, integral_dirac, integral_dirac,
    hq]

/-- General expected right-edge comparison from $\delta = 1$ to $\delta$: for $0 < p_B \le p_G$,
every $\delta \in [0, 1]$, and every $n \in \mathbb{N}$,
$\mathbb{E}_{p_B}[r_n] + 2(p_G - p_B)(1 - \delta)n \le \mathbb{E}_{p_G, p_B, \delta}[r_n]$. -/
theorem expectedRightEdge_add_two_mul_le {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) (n : ℕ) :
    expectedRightEdge pB pB 1 n + 2 * ((pG : ℝ) - (pB : ℝ)) * (1 - (δ : ℝ)) * (n : ℝ) ≤
      expectedRightEdge pG pB δ n := by
  let q₁ : ℝ := 1 - (δ : ℝ)
  have hq₁_0 : 0 ≤ q₁ := sub_nonneg.mpr δ.2.2
  have hq₁_1 : q₁ ≤ 1 := sub_le_self 1 δ.2.1
  rw [expectedRightEdge_eq_goodDensityPolyEdge hpB hle δ n,
    ← expectedRightEdge_at_one_eq_hom hpB hle n,
    expectedRightEdge_eq_goodDensityPolyEdge hpB hle 1 n]
  have h1_zero : 1 - ((1 : unitInterval) : ℝ) = 0 := by simp
  rw [h1_zero]
  let slopeLB : ℝ := 2 * ((pG : ℝ) - (pB : ℝ)) * (n : ℝ)
  let L : ℝ → ℝ := fun q ↦ goodDensityPolyEdge pG pB n 0 + slopeLB * q
  have hL_deriv : ∀ q, HasDerivAt L slopeLB q := fun q ↦ by
    simpa [L] using (hasDerivAt_const q (goodDensityPolyEdge pG pB n 0)).fun_add
      ((hasDerivAt_id' q).const_mul slopeLB)
  have hB_cont : ContinuousOn (goodDensityPolyEdge pG pB n) (Set.Icc 0 q₁) := by
    have heq : goodDensityPolyEdge pG pB n = fun q ↦ (goodDensityPolynomial pG pB n).eval q := by
      ext q; exact (eval_goodDensityPolynomial pG pB n q).symm
    rw [heq]; exact (goodDensityPolynomial pG pB n).continuous.continuousOn
  have hB_deriv : ∀ q ∈ Set.Ico 0 q₁,
      HasDerivWithinAt (goodDensityPolyEdge pG pB n)
        (deriv (goodDensityPolyEdge pG pB n) q) (Set.Ici q) q ∧
      slopeLB ≤ deriv (goodDensityPolyEdge pG pB n) q := by
    intro q ⟨hq0, hq_lt⟩
    let δq : unitInterval := ⟨1 - q, by linarith, by linarith⟩
    have hδq : 1 - (δq : ℝ) = q := by change 1 - (1 - q) = q; ring
    have hd := hδq ▸ hasDerivAt_goodDensityPolyEdge hpB hle δq n
    refine ⟨(hd.deriv ▸ hd).hasDerivWithinAt, ?_⟩
    rw [hd.deriv]
    calc
      slopeLB = ∑ _m ∈ Finset.Icc 1 n, (2 * ((pG : ℝ) - (pB : ℝ))) := by simp [slopeLB, mul_comm]
      _ ≤ ∑ m ∈ Finset.Icc 1 n, ∫ ω, (lineEdgeDiff pG pB m n ω : ℝ) ∂couplingMeasure δq :=
            Finset.sum_le_sum fun m hm ↦ two_mul_sub_le_integral_lineEdgeDiff hpB hle δq
              (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  have hres := image_le_of_deriv_right_le_deriv_boundary
    (fun q _ ↦ (hL_deriv q).continuousAt.continuousWithinAt)
    (fun q _ ↦ (hL_deriv q).hasDerivWithinAt)
    (by simp [L]) hB_cont (fun q hq ↦ (hB_deriv q hq).1) (fun q hq ↦ (hB_deriv q hq).2)
    (Set.right_mem_Icc.mpr hq₁_0)
  dsimp [L, slopeLB, q₁] at hres
  linarith

/-- General asymptotic edge-speed lower bound in `EReal`: for $0 < p_B \le p_G$ and every
$\delta \in [0, 1]$,
$\alpha_{\mathrm{hom}}(p_B) + 2(p_G - p_B)(1 - \delta) \le \alpha_{p_G, p_B}(\delta)$. -/
theorem edgeSpeedEReal_add_two_mul_le {pG pB : unitInterval} (hpB : 0 < (pB : ℝ))
    (hle : pB ≤ pG) (δ : unitInterval) :
    edgeSpeedEReal pB pB 1 + ((2 * ((pG : ℝ) - (pB : ℝ)) * (1 - (δ : ℝ)) : ℝ) : EReal) ≤
      edgeSpeedEReal pG pB δ := by
  rw [edgeSpeedEReal_eq_iInf hpB hle δ]
  refine le_iInf fun ⟨n, hn⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hhom_le : edgeSpeedEReal pB pB 1 ≤
      ((expectedRightEdge pB pB 1 n / (n : ℝ) : ℝ) : EReal) := by
    rw [edgeSpeedEReal_eq_iInf hpB le_rfl 1]
    exact iInf_le
      (fun m : {m : ℕ // 1 ≤ m} ↦ ((expectedRightEdge pB pB 1 m.1 / (m.1 : ℝ) : ℝ) : EReal))
      ⟨n, hn⟩
  have hreal_ineq : expectedRightEdge pB pB 1 n / (n : ℝ) +
      2 * ((pG : ℝ) - (pB : ℝ)) * (1 - (δ : ℝ)) ≤
      expectedRightEdge pG pB δ n / (n : ℝ) := by
    have hid : expectedRightEdge pB pB 1 n / (n : ℝ) +
        2 * ((pG : ℝ) - (pB : ℝ)) * (1 - (δ : ℝ)) =
        (expectedRightEdge pB pB 1 n +
          2 * ((pG : ℝ) - (pB : ℝ)) * (1 - (δ : ℝ)) * (n : ℝ)) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hid]
    exact (div_le_div_iff_of_pos_right hn_pos).mpr (expectedRightEdge_add_two_mul_le hpB hle δ n)
  calc
    edgeSpeedEReal pB pB 1 + ((2 * ((pG : ℝ) - (pB : ℝ)) * (1 - (δ : ℝ)) : ℝ) : EReal)
      ≤ ((expectedRightEdge pB pB 1 n / (n : ℝ) : ℝ) : EReal) +
          ((2 * ((pG : ℝ) - (pB : ℝ)) * (1 - (δ : ℝ)) : ℝ) : EReal) :=
        add_le_add_left hhom_le _
    _ = (((expectedRightEdge pB pB 1 n / (n : ℝ) +
          2 * ((pG : ℝ) - (pB : ℝ)) * (1 - (δ : ℝ))) : ℝ) : EReal) := (EReal.coe_add _ _).symm
    _ ≤ ((expectedRightEdge pG pB δ n / (n : ℝ) : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hreal_ineq

end RussoPolynomial

/-! ### Section 4: Nonnegativity of the Homogeneous Critical Expected Right Edge -/

section CriticalHomogeneousNonnegativity

private lemma leftEdgeInt_le_rightEdgeInt_of_cluster_infinite {η : EvenLatticeSite → Bool}
    (hinf : (orientedSiteCluster η originEvenSite).Infinite) (n : ℕ) :
    leftEdgeInt η n ≤ rightEdgeInt η n := by
  have hex_ge : ∃ w ∈ orientedSiteCluster η originEvenSite, n ≤ w.1.2 := by
    by_contra hnot; push Not at hnot
    have hfin_cone : {w : EvenLatticeSite | |w.1.1| ≤ (n : ℤ) ∧ w.1.2 ≤ n}.Finite :=
      (((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).prod (Set.finite_Iic n)).preimage
        Subtype.val_injective.injOn).subset fun w ⟨h1, h2⟩ ↦ ⟨abs_le.mp h1, h2⟩
    refine hinf (hfin_cone.subset fun w hw ↦ ?_)
    have hw_lt : w.1.2 < n := hnot w hw
    have habs := hw.abs_sub_fst_le
    simp only [originEvenSite_fst, originEvenSite_snd, sub_zero, Nat.cast_zero] at habs
    exact ⟨habs.trans (by omega), hw_lt.le⟩
  obtain ⟨w, hw, hnw⟩ := hex_ge
  have hw_mem : w.1.1 ∈ reachSet η 0 w.1.2 {0} := ⟨w.2, 0, Set.mem_singleton 0, Even.zero, hw⟩
  rw [reachSet_comp η (Nat.zero_le n) hnw {0}] at hw_mem
  obtain ⟨_, x, hx0, _, _⟩ := hw_mem
  have hx_neg : x ∈ reachSetFromZero η n (halfLineNeg 0) :=
    reachSet_mono_set η 0 n
      (Set.singleton_subset_iff.mpr (show (0 : ℤ) ∈ halfLineNeg 0 from
        ⟨zero_mem_lineCoords_zero, le_rfl⟩)) hx0
  have hx_pos : x ∈ reachSetFromZero η n (halfLinePos 0) :=
    reachSet_mono_set η 0 n
      (Set.singleton_subset_iff.mpr (show (0 : ℤ) ∈ halfLinePos 0 from
        ⟨zero_mem_lineCoords_zero, le_rfl⟩)) hx0
  have hle_r : x ≤ rightEdgeInt η n := by
    rw [rightEdgeInt_def, maxReachInt_of_nonempty ⟨x, hx_neg⟩]
    exact le_csSup (bddAbove_reachSet_halfLineLe η 0 n 0) hx_neg
  have hge_l : leftEdgeInt η n ≤ x := by
    rw [leftEdgeInt_of_nonempty ⟨x, hx_pos⟩]
    exact csInf_le (bddBelow_reachSetFromZero_halfLinePos η n) hx_pos
  exact hge_l.trans hle_r

private lemma ereal_nonneg_of_neg_le_self {a : EReal} (h : -a ≤ a) : (0 : EReal) ≤ a := by
  induction a using EReal.rec with
  | bot => simp at h
  | top => exact le_top
  | coe r =>
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff] at h; exact EReal.coe_nonneg.mpr (by linarith)

/-- For every supercritical parameter $p > \widetilde{p}_c^{\mathrm{site}}$, the homogeneous
asymptotic right-edge speed satisfies $0 \le \alpha_{\mathrm{hom}}(p)$. -/
theorem edgeSpeedEReal_hom_nonneg_of_gt {p : unitInterval} (hp : orientedSiteCritUnit < p) :
    (0 : EReal) ≤ edgeSpeedEReal p p 1 := by
  have hp_real : orientedSiteCritProb < (p : ℝ) := Subtype.coe_lt_coe.mpr hp
  have hp_pos : 0 < (p : ℝ) := orientedSiteCritProb_pos.trans hp_real
  have hq_eq : ∀ ξ : EnvConfig, quenchedMeasure p p ξ = bernoulliHomMeasure EvenLatticeSite p :=
    fun ξ ↦ by
      rw [quenchedMeasure_def, bernoulliHomMeasure_def]; congr 1; ext z; simp [lineProb_apply]
  have hΘ_pos : 0 < percolationTheta p p 1 := by
    rw [percolationTheta_eq_integral_quenched]; simp_rw [hq_eq, ← orientedSiteHomTheta_def]
    rw [integral_const, probReal_univ, one_smul]; exact orientedSiteHomTheta_pos_of_gt hp_real
  let Einf : Set CouplingSpace :=
    {ω | (orientedSiteCluster (coupledConfig p p ω.1 ω.2.1) originEvenSite).Infinite}
  have hEinf_ne : couplingMeasure 1 Einf ≠ 0 := fun h0 ↦ by
    rw [percolationTheta_def, measureReal_def, h0, ENNReal.toReal_zero] at hΘ_pos
    exact lt_irrefl 0 hΘ_pos
  have hae_both := (ae_tendsto_rightEdgeInt_div_ereal hp_pos le_rfl 1).and
    (ae_tendsto_leftEdgeInt_div_ereal hp_pos le_rfl 1)
  have hne : (Einf ∩ {ω |
      Tendsto (fun n : ℕ ↦ (((rightEdgeInt (coupledConfig p p ω.1 ω.2.1) n : ℝ) / (n : ℝ) : ℝ) :
        EReal)) atTop (𝓝 (edgeSpeedEReal p p 1)) ∧
      Tendsto (fun n : ℕ ↦ (((leftEdgeInt (coupledConfig p p ω.1 ω.2.1) n : ℝ) / (n : ℝ) : ℝ) :
        EReal)) atTop (𝓝 (-edgeSpeedEReal p p 1))}).Nonempty := by
    by_contra hempty
    have hdisj := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hempty)
    exact hEinf_ne (measure_mono_null hdisj.subset_compl_right (ae_iff.mp hae_both))
  obtain ⟨ω, hω_inf, hlim_r, hlim_l⟩ := hne
  exact ereal_nonneg_of_neg_le_self
    (le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall fun n ↦
      EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
        (by exact_mod_cast leftEdgeInt_le_rightEdgeInt_of_cluster_infinite hω_inf n)
        (Nat.cast_nonneg n))))

/-- For every supercritical parameter $p > \widetilde{p}_c^{\mathrm{site}}$ and every
$n \in \mathbb{N}$, $\mathbb{E}_p[r_n] \ge 0$. -/
theorem expectedRightEdge_hom_nonneg_of_gt {p : unitInterval} (hp : orientedSiteCritUnit < p)
    (n : ℕ) : 0 ≤ expectedRightEdge p p 1 n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hp_pos : 0 < (p : ℝ) := orientedSiteCritProb_pos.trans (Subtype.coe_lt_coe.mpr hp)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hspeed := edgeSpeedEReal_hom_nonneg_of_gt hp
    rw [edgeSpeedEReal_eq_iInf hp_pos le_rfl 1] at hspeed
    have hdiv_nn : 0 ≤ expectedRightEdge p p 1 n / (n : ℝ) := EReal.coe_nonneg.mp
      (hspeed.trans (iInf_le
        (fun m : {m : ℕ // 1 ≤ m} ↦ ((expectedRightEdge p p 1 m.1 / (m.1 : ℝ) : ℝ) : EReal))
        ⟨n, by omega⟩))
    have hmul := mul_nonneg hdiv_nn hn_pos.le
    rwa [div_mul_cancel₀ _ hn_pos.ne'] at hmul

private noncomputable def supercritApproxSeq (k : ℕ) : unitInterval :=
  ⟨min (orientedSiteCritProb + 1 / ((k : ℝ) + 1)) 1,
    le_min (add_nonneg orientedSiteCritProb_pos.le (by positivity)) zero_le_one,
    min_le_right _ _⟩

private lemma orientedSiteCritUnit_lt_supercritApproxSeq (k : ℕ) :
    orientedSiteCritUnit < supercritApproxSeq k := by
  rw [← Subtype.coe_lt_coe, coe_orientedSiteCritUnit]
  exact lt_min (lt_add_of_pos_right _ (by positivity)) orientedSiteCritProb_lt_one

private lemma tendsto_supercritApproxSeq :
    Tendsto (fun k : ℕ ↦ (supercritApproxSeq k : ℝ)) atTop (𝓝 orientedSiteCritProb) := by
  have h1 : Tendsto (fun k : ℕ ↦ orientedSiteCritProb + 1 / ((k : ℝ) + 1)) atTop
      (𝓝 (orientedSiteCritProb + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h1
  have hmin := h1.min (tendsto_const_nhds (x := (1 : ℝ)))
  rwa [min_eq_left orientedSiteCritProb_lt_one.le] at hmin

private lemma expectedRightEdge_hom_eq_integral_uniformSiteMeasure {p : unitInterval}
    (hp : 0 < (p : ℝ)) (n : ℕ) :
    expectedRightEdge p p 1 n =
      ∫ U, (rightEdgeInt (coupledConfig p p (fun _ ↦ true) U) n : ℝ) ∂uniformSiteMeasure := by
  rw [expectedRightEdge_eq_integral_quenched hp le_rfl 1 n]
  have henv1 : envMeasure 1 = Measure.dirac (fun _ ↦ true) := by
    rw [envMeasure_def]; exact bernoulliHomMeasure_one ℕ
  rw [henv1, integral_dirac, ← map_coupledConfig_uniformSiteMeasure p p (fun _ ↦ true),
    integral_map (f := fun η : EvenLatticeSite → Bool ↦ (rightEdgeInt η n : ℝ))
      (measurable_coupledConfig p p (fun _ ↦ true)).aemeasurable
      ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
        (measurable_rightEdgeInt n)).aestronglyMeasurable]

private lemma ae_forall_ne_orientedSiteCritUnit :
    ∀ᵐ U ∂uniformSiteMeasure, ∀ z : EvenLatticeSite, U z ≠ orientedSiteCritUnit := by
  rw [ae_all_iff]; intro z; rw [ae_iff]
  have hpre : {U : EvenLatticeSite → unitInterval | ¬ U z ≠ orientedSiteCritUnit} =
      (fun U ↦ U z) ⁻¹' {orientedSiteCritUnit} := by ext U; simp
  rw [hpre, ← Measure.map_apply (measurable_pi_apply z) (measurableSet_singleton _),
    uniformSiteMeasure_def, Measure.infinitePi_map_eval, ← nonpos_iff_eq_zero]
  refine (measure_mono (Set.singleton_subset_iff.mpr
    (Set.left_mem_Icc.mpr (le_rfl : orientedSiteCritUnit ≤ orientedSiteCritUnit)))).trans_eq ?_
  rw [unitInterval.volume_Icc, sub_self, ENNReal.ofReal_zero]

private lemma hasOrientedSitePath_crit_of_window {U : EvenLatticeSite → unitInterval}
    {p : unitInterval} {n : ℕ} {R : ℤ}
    (hclosed : ∀ z : EvenLatticeSite, z.1.2 ≤ n → R - (n : ℤ) ≤ z.1.1 → z.1.1 ≤ (n : ℤ) →
      orientedSiteCritProb ≤ (U z : ℝ) → (p : ℝ) ≤ (U z : ℝ))
    {u w : EvenLatticeSite} (hu_cone : u.1.1 ≤ (u.1.2 : ℤ)) (hw_n : w.1.2 = n)
    (hw_R : R ≤ w.1.1)
    (hp : HasOrientedSitePath (coupledConfig p p (fun _ ↦ true) U) u w) :
    HasOrientedSitePath (critConfig U) u w := by
  induction hp with
  | refl _ => exact .refl _
  | @step x v y hs hv hr ih =>
    have hv_cone : v.1.1 ≤ (v.1.2 : ℤ) := by rcases hs with ⟨h2, h1 | h1⟩ <;> omega
    have hv_n : v.1.2 ≤ n := hw_n ▸ hr.snd_le
    have habs := hr.abs_sub_fst_le; rw [hw_n, abs_le] at habs
    have hv_crit : critConfig U v = true := by
      rw [coupledConfig_eq_true_iff, lineProb_apply] at hv; simp only [↓reduceIte] at hv
      rw [critConfig_eq_true_iff, coe_orientedSiteCritUnit]
      by_contra hge; push Not at hge
      linarith [hclosed v hv_n (by omega) (hv_cone.trans (by exact_mod_cast hv_n)) hge]
    exact .step hs hv_crit (ih hv_cone hw_n hw_R)

/-- Nonnegativity of the homogeneous critical expected right edge: for every $n \in \mathbb{N}$,
$0 \le \mathbb{E}_{\widetilde{p}_c}[r_n]$. -/
theorem expectedRightEdge_crit_hom_nonneg (n : ℕ) :
    0 ≤ expectedRightEdge orientedSiteCritUnit orientedSiteCritUnit 1 n := by
  let f : ℕ → (EvenLatticeSite → unitInterval) → ℝ := fun k U ↦
    (rightEdgeInt (coupledConfig (supercritApproxSeq k) (supercritApproxSeq k)
      (fun _ ↦ true) U) n : ℝ)
  let f₀ : (EvenLatticeSite → unitInterval) → ℝ := fun U ↦ (rightEdgeInt (critConfig U) n : ℝ)
  have hf_meas : ∀ k, AEStronglyMeasurable (f k) uniformSiteMeasure := fun k ↦
    (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_rightEdgeInt n)).comp
      (measurable_coupledConfig _ _ _)).aestronglyMeasurable
  let bound : (EvenLatticeSite → unitInterval) → ℝ := fun U ↦ |f₀ U| + (n : ℝ)
  have hbound_int : Integrable bound uniformSiteMeasure := by
    have heq_f₀ : f₀ = fun U ↦ (rightEdgeInt
        (coupledConfig orientedSiteCritUnit orientedSiteCritUnit (fun _ ↦ true) U) n : ℝ) := by
      ext U; simp [f₀, critConfig_eq_coupledConfig (fun _ ↦ true) U]
    have hg : Measurable (fun η : EvenLatticeSite → Bool ↦ (rightEdgeInt η n : ℝ)) :=
      (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_rightEdgeInt n)
    have hf₀_int : Integrable f₀ uniformSiteMeasure := by
      rw [heq_f₀]
      exact (integrable_map_measure hg.aestronglyMeasurable
        (measurable_coupledConfig _ _ _).aemeasurable).mp
          (by rw [map_coupledConfig_uniformSiteMeasure]
              exact integrable_rightEdgeInt_quenchedMeasure orientedSiteCritProb_pos le_rfl _ n)
    exact hf₀_int.abs.add (integrable_const (n : ℝ))
  have hpc_pos : 0 < (orientedSiteCritUnit : ℝ) :=
    coe_orientedSiteCritUnit.symm ▸ orientedSiteCritProb_pos
  have hae_ne_crit : ∀ᵐ U ∂uniformSiteMeasure,
      (reachSetFromZero (critConfig U) n (halfLineNeg 0)).Nonempty := by
    filter_upwards [ae_reachSet_nonempty_uniformSiteMeasure hpc_pos le_rfl (fun _ ↦ true)
      (Nat.zero_le n) (halfLineLe_subset_lineCoords 0 0) (infinite_halfLineLe 0 0)
      (not_bddBelow_halfLineLe 0 0)] with U hU
    rwa [critConfig_eq_coupledConfig (fun _ ↦ true) U]
  have hmono_k : ∀ (k : ℕ) {U : EvenLatticeSite → unitInterval},
      (reachSetFromZero (critConfig U) n (halfLineNeg 0)).Nonempty →
      rightEdgeInt (critConfig U) n ≤ rightEdgeInt
        (coupledConfig (supercritApproxSeq k) (supercritApproxSeq k) (fun _ ↦ true) U) n := by
    intro k U hne_U
    have hsub := reachSet_mono_config
      (critConfig_le_coupledConfig (orientedSiteCritUnit_lt_supercritApproxSeq k).le
        (orientedSiteCritUnit_lt_supercritApproxSeq k).le (fun _ ↦ true) U) 0 n (halfLineNeg 0)
    rw [rightEdgeInt_def, rightEdgeInt_def, maxReachInt_of_nonempty hne_U,
      maxReachInt_of_nonempty (hne_U.mono hsub)]
    exact csSup_le_csSup (bddAbove_reachSet_halfLineLe _ 0 n 0) hne_U hsub
  have h_dom : ∀ k : ℕ, ∀ᵐ U ∂uniformSiteMeasure, ‖f k U‖ ≤ bound U := fun k ↦ by
    filter_upwards [hae_ne_crit] with U hne_U
    have hreal_lo : f₀ U ≤ f k U := Int.cast_le.mpr (hmono_k k hne_U)
    have hreal_hi : f k U ≤ (n : ℝ) := by
      simpa using (Int.cast_le (R := ℝ)).mpr
        (rightEdgeInt_le (coupledConfig (supercritApproxSeq k) (supercritApproxSeq k)
          (fun _ ↦ true) U) n)
    rw [Real.norm_eq_abs, abs_le]; dsimp [bound]
    exact ⟨by linarith [neg_abs_le (f₀ U), Nat.cast_nonneg (α := ℝ) n],
      by linarith [abs_nonneg (f₀ U)]⟩
  have h_lim : ∀ᵐ U ∂uniformSiteMeasure, Tendsto (fun k ↦ f k U) atTop (𝓝 (f₀ U)) := by
    filter_upwards [ae_forall_ne_orientedSiteCritUnit, hae_ne_crit] with U hne_pc hne_U
    let R : ℤ := rightEdgeInt (critConfig U) n
    let W : Set EvenLatticeSite :=
      {z | z.1.2 ≤ n ∧ R - (n : ℤ) ≤ z.1.1 ∧ z.1.1 ≤ (n : ℤ) ∧ orientedSiteCritProb ≤ (U z : ℝ)}
    have hW_fin : W.Finite :=
      (((Set.finite_Icc (R - (n : ℤ)) (n : ℤ)).prod (Set.finite_Iic n)).preimage
        Subtype.val_injective.injOn).subset fun z ⟨h1, h2, h3, _⟩ ↦ ⟨⟨h2, h3⟩, h1⟩
    have hev_k : ∀ᶠ k in atTop, ∀ z ∈ W, (supercritApproxSeq k : ℝ) ≤ (U z : ℝ) := by
      rw [hW_fin.eventually_all]; intro z ⟨_, _, _, hz_ge⟩
      have hz_ne : (U z : ℝ) ≠ orientedSiteCritProb := fun h ↦
        hne_pc z (Subtype.ext (h.trans coe_orientedSiteCritUnit.symm))
      exact (tendsto_supercritApproxSeq.eventually
        (gt_mem_nhds (lt_of_le_of_ne hz_ge hz_ne.symm))).mono fun _ hk ↦ hk.le
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev_k
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    have hsub := reachSet_mono_config
      (critConfig_le_coupledConfig (orientedSiteCritUnit_lt_supercritApproxSeq k).le
        (orientedSiteCritUnit_lt_supercritApproxSeq k).le (fun _ ↦ true) U) 0 n (halfLineNeg 0)
    have hne_k := hne_U.mono hsub
    have hle_R : rightEdgeInt
        (coupledConfig (supercritApproxSeq k) (supercritApproxSeq k) (fun _ ↦ true) U) n ≤ R := by
      rw [rightEdgeInt_def, maxReachInt_of_nonempty hne_k]
      refine csSup_le hne_k fun y hy ↦ ?_
      by_contra hgt
      obtain ⟨hy_ev, a, ⟨_, ha0⟩, ha_ev, hp⟩ := hy
      have hp_crit := hasOrientedSitePath_crit_of_window
        (fun z hz1 hz2 hz3 hz4 ↦ hK k hk z ⟨hz1, hz2, hz3, hz4⟩)
        (by dsimp; omega) rfl (by omega : R ≤ y) hp
      have hy_le_R : y ≤ R := by
        dsimp [R]; rw [rightEdgeInt_def, maxReachInt_of_nonempty hne_U]
        exact le_csSup (bddAbove_reachSet_halfLineLe _ 0 n 0)
          ⟨hy_ev, a, ⟨ha_ev, ha0⟩, ha_ev, hp_crit⟩
      omega
    exact congrArg (Int.cast : ℤ → ℝ) (le_antisymm hle_R (hmono_k k hne_U))
  have hint_lim := tendsto_integral_of_dominated_convergence bound hf_meas hbound_int h_dom h_lim
  have hfk_eq : ∀ k : ℕ, ∫ U, f k U ∂uniformSiteMeasure =
      expectedRightEdge (supercritApproxSeq k) (supercritApproxSeq k) 1 n := fun k ↦
    (expectedRightEdge_hom_eq_integral_uniformSiteMeasure
      (orientedSiteCritProb_pos.trans
        (Subtype.coe_lt_coe.mpr (orientedSiteCritUnit_lt_supercritApproxSeq k))) n).symm
  have hf₀_eq : ∫ U, f₀ U ∂uniformSiteMeasure =
      expectedRightEdge orientedSiteCritUnit orientedSiteCritUnit 1 n := by
    rw [expectedRightEdge_hom_eq_integral_uniformSiteMeasure hpc_pos n]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    simp [f₀, critConfig_eq_coupledConfig (fun _ ↦ true) U]
  simp_rw [hfk_eq] at hint_lim
  rw [hf₀_eq] at hint_lim
  exact ge_of_tendsto' hint_lim fun k ↦
    expectedRightEdge_hom_nonneg_of_gt (orientedSiteCritUnit_lt_supercritApproxSeq k) n

/-- Nonnegativity $0 \le \alpha_{\mathrm{hom}}(\widetilde{p}_c^{\mathrm{site}})$ of the homogeneous
critical asymptotic right-edge speed in `EReal`. -/
theorem edgeSpeedEReal_crit_hom_nonneg :
    (0 : EReal) ≤ edgeSpeedEReal orientedSiteCritUnit orientedSiteCritUnit 1 := by
  rw [edgeSpeedEReal_eq_iInf
    (coe_orientedSiteCritUnit.symm ▸ orientedSiteCritProb_pos) le_rfl 1]
  exact le_iInf fun ⟨n, _⟩ ↦
    EReal.coe_nonneg.mpr (div_nonneg (expectedRightEdge_crit_hom_nonneg n) (Nat.cast_nonneg n))

end CriticalHomogeneousNonnegativity

/-! ### Section 5: Strict Positivity of Enhanced Critical Edge Speeds -/

section StrictPositivity

/-- Expected right-edge lower bound in the critical-bad-line model: for every
$\widetilde{p}_c^{\mathrm{site}} \le p_G$, $\delta \in [0, 1]$, and $n \in \mathbb{N}$,
$2(p_G - \widetilde{p}_c^{\mathrm{site}})(1 - \delta)n \le a_n(\delta)$. -/
theorem two_mul_sub_mul_one_sub_mul_le_critExpectedRightEdge {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (δ : unitInterval) (n : ℕ) :
    2 * ((pG : ℝ) - orientedSiteCritProb) * (1 - (δ : ℝ)) * (n : ℝ) ≤
      critExpectedRightEdge pG δ n := by
  rw [critExpectedRightEdge_def]
  have h1 := expectedRightEdge_add_two_mul_le
    (coe_orientedSiteCritUnit.symm ▸ orientedSiteCritProb_pos) hle δ n
  have h0 := expectedRightEdge_crit_hom_nonneg n
  rw [coe_orientedSiteCritUnit] at h1; linarith

/-- Extended-real lower bound $2(p_G - \widetilde{p}_c^{\mathrm{site}})(1 - \delta) \le
\alpha(\delta)$ in the critical-bad-line model for $\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem two_mul_sub_mul_one_sub_le_critEdgeSpeedEReal {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (δ : unitInterval) :
    ((2 * ((pG : ℝ) - orientedSiteCritProb) * (1 - (δ : ℝ)) : ℝ) : EReal) ≤
      critEdgeSpeedEReal pG δ := by
  rw [critEdgeSpeedEReal_def]
  have hpc_pos : 0 < (orientedSiteCritUnit : ℝ) :=
    coe_orientedSiteCritUnit.symm ▸ orientedSiteCritProb_pos
  calc
    ((2 * ((pG : ℝ) - orientedSiteCritProb) * (1 - (δ : ℝ)) : ℝ) : EReal)
      = (0 : EReal) + ((2 * ((pG : ℝ) - (orientedSiteCritUnit : ℝ)) * (1 - (δ : ℝ)) : ℝ) : EReal) :=
        by rw [zero_add, coe_orientedSiteCritUnit]
    _ ≤ edgeSpeedEReal orientedSiteCritUnit orientedSiteCritUnit 1 +
          ((2 * ((pG : ℝ) - (orientedSiteCritUnit : ℝ)) * (1 - (δ : ℝ)) : ℝ) : EReal) :=
        add_le_add_left edgeSpeedEReal_crit_hom_nonneg _
    _ ≤ edgeSpeedEReal pG orientedSiteCritUnit δ := edgeSpeedEReal_add_two_mul_le hpc_pos hle δ

/-- Finiteness from below $\alpha(\delta) \ne -\infty$ of `critEdgeSpeedEReal` whenever
$\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem critEdgeSpeedEReal_ne_bot {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG)
    (δ : unitInterval) : critEdgeSpeedEReal pG δ ≠ ⊥ := fun hbot ↦ by
  have h := two_mul_sub_mul_one_sub_le_critEdgeSpeedEReal hle δ
  rw [hbot] at h; exact EReal.coe_ne_bot _ (le_bot_iff.mp h)

/-- Unconditional coercion `(critEdgeSpeed pG δ : EReal) = critEdgeSpeedEReal pG δ` for
$\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem coe_critEdgeSpeed_eq_of_le {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG)
    (δ : unitInterval) : (critEdgeSpeed pG δ : EReal) = critEdgeSpeedEReal pG δ :=
  coe_critEdgeSpeed_eq (critEdgeSpeedEReal_ne_bot hle δ)

/-- Quantitative real edge-speed lower bound
$2(p_G - \widetilde{p}_c^{\mathrm{site}})(1 - \delta) \le \alpha(\delta)$ for every
$\widetilde{p}_c^{\mathrm{site}} \le p_G$ and $\delta \in [0, 1]$. -/
theorem two_mul_sub_mul_one_sub_le_critEdgeSpeed {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (δ : unitInterval) :
    2 * ((pG : ℝ) - orientedSiteCritProb) * (1 - (δ : ℝ)) ≤ critEdgeSpeed pG δ := by
  rw [← EReal.coe_le_coe_iff, coe_critEdgeSpeed_eq_of_le hle δ]
  exact two_mul_sub_mul_one_sub_le_critEdgeSpeedEReal hle δ

/-- Unconditional real almost-sure convergence $r_n / n \to \alpha(\delta)$ in the
critical-bad-line model for $\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem ae_tendsto_crit_rightEdgeInt_div_of_le {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (δ : unitInterval) :
    ∀ᵐ ω ∂couplingMeasure δ, Tendsto (fun n : ℕ ↦
      (rightEdgeInt (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) n : ℝ) / (n : ℝ))
      atTop (𝓝 (critEdgeSpeed pG δ)) :=
  ae_tendsto_crit_rightEdgeInt_div hle (critEdgeSpeedEReal_ne_bot hle δ)

/-- Unconditional real almost-sure convergence $\ell_n / n \to -\alpha(\delta)$ in the
critical-bad-line model for $\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem ae_tendsto_crit_leftEdgeInt_div_of_le {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (δ : unitInterval) :
    ∀ᵐ ω ∂couplingMeasure δ, Tendsto (fun n : ℕ ↦
      (leftEdgeInt (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) n : ℝ) / (n : ℝ))
      atTop (𝓝 (-critEdgeSpeed pG δ)) :=
  ae_tendsto_crit_leftEdgeInt_div hle (critEdgeSpeedEReal_ne_bot hle δ)

/-- Unconditional real Fekete expectation convergence $a_n / n \to \alpha(\delta)$ in the
critical-bad-line model for $\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem tendsto_critExpectedRightEdge_div_of_le {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (δ : unitInterval) :
    Tendsto (fun n : ℕ ↦ critExpectedRightEdge pG δ n / (n : ℝ)) atTop (𝓝 (critEdgeSpeed pG δ)) :=
  tendsto_critExpectedRightEdge_div hle (critEdgeSpeedEReal_ne_bot hle δ)

/-- Unconditional real infimum representation $\alpha(\delta) = \inf_{n \ge 1} a_n / n$ in the
critical-bad-line model for $\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem critEdgeSpeed_eq_ciInf_of_le {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG)
    (δ : unitInterval) : critEdgeSpeed pG δ =
      ⨅ n : {n : ℕ // 1 ≤ n}, critExpectedRightEdge pG δ n.1 / (n.1 : ℝ) :=
  critEdgeSpeed_eq_ciInf hle (critEdgeSpeedEReal_ne_bot hle δ)

/-- Strict positivity $0 < \alpha(\delta)$ of the asymptotic right-edge speed whenever
$p_G > \widetilde{p}_c^{\mathrm{site}}$ and $\delta < 1$. -/
theorem critEdgeSpeed_pos {pG : unitInterval} (hpG : orientedSiteCritUnit < pG)
    {δ : unitInterval} (hδ : (δ : ℝ) < 1) : 0 < critEdgeSpeed pG δ := by
  have hpG_sub : 0 < (pG : ℝ) - orientedSiteCritProb := sub_pos.mpr (Subtype.coe_lt_coe.mpr hpG)
  have hδ_sub : 0 < 1 - (δ : ℝ) := sub_pos.mpr hδ
  exact lt_of_lt_of_le (by positivity) (two_mul_sub_mul_one_sub_le_critEdgeSpeed hpG.le δ)

/-- Upper-bound consistency $2(p_G - \widetilde{p}_c^{\mathrm{site}}) \le 1$ implied by the Peierls
lower bound $1 / 2 \le \widetilde{p}_c^{\mathrm{site}}$. -/
theorem two_mul_sub_orientedSiteCritProb_le_one (pG : unitInterval) :
    2 * ((pG : ℝ) - orientedSiteCritProb) ≤ 1 := by linarith [pG.2.2, half_le_orientedSiteCritProb]

end StrictPositivity

end Papers.arxiv_2610_18312
