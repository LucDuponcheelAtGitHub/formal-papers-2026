module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Del Vecchio Del Vecchio, "On the
   relaxation problem in statistical mechanics", arXiv:2608.30871 (v2),
   https://arxiv.org/abs/2608.30871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Autonomous Reversible Flows and Finite-Horizon Occupation Measures

Formalizes the deterministic flow setup, Alice/Bob time-shift protocol, finite-sample empirical
frequency statistics, forward and backward finite-horizon occupation measures, ergodic component
mixtures, and time-reversal relations from *On the relaxation problem in statistical mechanics*
(`arXiv:2608.30871v2`, Main Text Eqs. (1)–(5), End Matter §1, and Supplementary Material §5).

## Main declarations
- `Papers.arxiv_2608_30871.IsAutonomousFlow`: autonomous one-parameter flow law
  $\Phi_0 = \mathrm{id}$ and $\Phi_{s+t} = \Phi_s \circ \Phi_t$.
- `Papers.arxiv_2608_30871.IsTimeReversal`: involutive time-reversal symmetry $R^2 = \mathrm{id}$
  with $R \circ \Phi_t \circ R = \Phi_{-t}$.
- `Papers.arxiv_2608_30871.empiricalMeasure`: empirical frequency measure from $M$ sample times.
- `Papers.arxiv_2608_30871.forwardOccupationMeasure`,
  `Papers.arxiv_2608_30871.backwardOccupationMeasure`: forward and backward occupation measures
  $\mu_{T, Z_0}$ and $\mu_{-T, Z_0}$ over horizon $T > 0$.
- `Papers.arxiv_2608_30871.ergodicMixtureMeasure`: volume-weighted mixture over invariant ergodic
  components.
- `Papers.arxiv_2608_30871.backwardOccupationMeasure_apply_eq`: exact time-reversal identity
  $\mu_{-T, Z_0}(A) = \mu_{T, R Z_0}(R^{-1}(A))$.
- `Papers.arxiv_2608_30871.exists_heteroclinic_asymmetry`: explicit reversible bounded flow
  exhibiting $\mu_{-T, Z_0} \neq \mu_{T, Z_0}$ and distinct forward/backward stationary limits.

## Source correspondence
- Main Text Eqs. (1)–(3) (`eq:alice_Z`, `eq:bob2`, `eq:bob_future`): `bob_time_shift`.
- Main Text Eq. (4) (`eq:emp_freq`): `empiricalMeasure`, `empiricalMeasure_uniform_mean`,
  `empiricalMeasure_uniform_variance`.
- Main Text Eq. (5) (`eq:stat_pred`) & SM Eq. (34) (`eq:forward_backward_measures`):
  `forwardOccupationMeasure`, `backwardOccupationMeasure`.
- End Matter Eqs. (11)–(12) (`eq:bob_nu`, `eq:erg_dec`): `ergodicComponentWeight`,
  `ergodicMixtureMeasure`.
- SM Eqs. (33)–(40) (`eq:time_reversal_sm`–`eq:stationary_time_reversal`):
  `backwardOccupationMeasure_apply_eq`, `stationary_time_reversal_eq`,
  `exists_heteroclinic_asymmetry`.
-/

public section

namespace Papers.arxiv_2608_30871

open MeasureTheory Set Filter
open scoped ENNReal Topology

section FlowAndTimeShift

variable {Ω : Type*}

/-- An autonomous continuous-time deterministic dynamical rule $\Phi : \mathbb{R} \to \Omega \to
\Omega$ satisfying the one-parameter group law $\Phi_0(z) = z$ and $\Phi_{s+t}(z) =
\Phi_s(\Phi_t(z))$. -/
structure IsAutonomousFlow (Φ : ℝ → Ω → Ω) : Prop where
  /-- Identity at zero elapsed time. -/
  map_zero : ∀ z : Ω, Φ 0 z = z
  /-- Semigroup/group composition law under addition of times. -/
  map_add : ∀ (s t : ℝ) (z : Ω), Φ (s + t) z = Φ s (Φ t z)

/-- Time-reversal symmetry for an autonomous flow $\Phi$: an involution $R : \Omega \to \Omega$
conjugating $\Phi_t$ to $\Phi_{-t}$. -/
structure IsTimeReversal (Φ : ℝ → Ω → Ω) (R : Ω → Ω) : Prop where
  /-- $R$ is an involution ($R^2 = \mathrm{id}$). -/
  involutive : Function.Involutive R
  /-- Conjugation identity $R(\Phi_t(R(z))) = \Phi_{-t}(z)$. -/
  conj_flow : ∀ (t : ℝ) (z : Ω), R (Φ t (R z)) = Φ (-t) z

/-- Alice and Bob's time-shift identity (Main Text Eqs. (1)–(3)): if Alice prepares $Z_0$ at $s = 0$
and hands the system to Bob at hidden shift $s_0$, then at Bob's local time $t$ (corresponding to
$t^* = t + s_0$) the state $Z_B(t) = \Phi_{t+s_0}(Z_0)$ equals $\Phi_t(Z'_0)$ with
$Z'_0 = \Phi_{s_0}(Z_0)$. -/
theorem bob_time_shift {Φ : ℝ → Ω → Ω} (hΦ : IsAutonomousFlow Φ)
    (Z₀ : Ω) (s₀ t : ℝ) :
    Φ (t + s₀) Z₀ = Φ t (Φ s₀ Z₀) :=
  hΦ.map_add t s₀ Z₀

/-- Under an autonomous flow, $\Phi_{-t}$ is the two-sided inverse of $\Phi_t$. -/
theorem flow_neg_self {Φ : ℝ → Ω → Ω} (hΦ : IsAutonomousFlow Φ) (t : ℝ) (z : Ω) :
    Φ (-t) (Φ t z) = z := by
  rw [← hΦ.map_add, neg_add_cancel, hΦ.map_zero]

/-- Under time-reversal symmetry, $\Phi_t(R(z)) = R(\Phi_{-t}(z))$. -/
theorem flow_timeRev {Φ : ℝ → Ω → Ω} {R : Ω → Ω} (hR : IsTimeReversal Φ R)
    (t : ℝ) (z : Ω) :
    Φ t (R z) = R (Φ (-t) z) := by
  rw [← hR.conj_flow t z, hR.involutive]

/-- Empirical frequency $\hat{\mu}(A) = \frac{1}{M} \sum_{i=1}^M \mathbf{1}_A(\Phi_{t_i}(Z_0))$
recorded from $M$ sample times $t : \mathrm{Fin}\,M \to \mathbb{R}$ (Main Text Eq. (4)). -/
@[expose] noncomputable def empiricalMeasure (Φ : ℝ → Ω → Ω) (Z₀ : Ω) {M : ℕ}
    (t : Fin M → ℝ) (A : Set Ω) : ℝ :=
  by classical exact (M : ℝ)⁻¹ * ∑ i : Fin M, A.indicator (fun _ ↦ (1 : ℝ)) (Φ (t i) Z₀)

/-- Definitional unfolding of `empiricalMeasure`. -/
lemma empiricalMeasure_def (Φ : ℝ → Ω → Ω) (Z₀ : Ω) {M : ℕ}
    (t : Fin M → ℝ) (A : Set Ω) :
    empiricalMeasure Φ Z₀ t A =
      by classical exact (M : ℝ)⁻¹ * ∑ i : Fin M, A.indicator (fun _ ↦ (1 : ℝ)) (Φ (t i) Z₀) :=
  rfl

end FlowAndTimeShift

section EmpiricalSampling

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Normalized Lebesgue uniform probability measure on the observation window $(0, T]$ for
$T > 0$. -/
@[expose] noncomputable def uniformWindowMeasure (T : ℝ) : Measure ℝ :=
  ENNReal.ofReal T⁻¹ • volume.restrict (Ioc 0 T)

/-- Definitional unfolding of `uniformWindowMeasure`. -/
lemma uniformWindowMeasure_def (T : ℝ) :
    uniformWindowMeasure T = ENNReal.ofReal T⁻¹ • volume.restrict (Ioc 0 T) :=
  rfl

/-- For $T > 0$, `uniformWindowMeasure T` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_uniformWindowMeasure {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (uniformWindowMeasure T) where
  measure_univ := by
    rw [uniformWindowMeasure_def, smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le),
      inv_mul_cancel₀ hT.ne', ENNReal.ofReal_one]

/-- Forward finite-horizon occupation measure $\mu_{T, Z_0}$ (Main Text Eq. (5) and SM Eq. (34)):
pushforward of the uniform time distribution on $(0, T]$ along $t \mapsto \Phi_t(Z_0)$. -/
@[expose] noncomputable def forwardOccupationMeasure (Φ : ℝ → Ω → Ω) (Z₀ : Ω) (T : ℝ) :
    Measure Ω :=
  (uniformWindowMeasure T).map fun t ↦ Φ t Z₀

/-- Definitional unfolding of `forwardOccupationMeasure`. -/
lemma forwardOccupationMeasure_def (Φ : ℝ → Ω → Ω) (Z₀ : Ω) (T : ℝ) :
    forwardOccupationMeasure Φ Z₀ T = (uniformWindowMeasure T).map fun t ↦ Φ t Z₀ :=
  rfl

/-- Backward finite-horizon occupation measure $\mu_{-T, Z_0}$ (SM Eq. (34)): pushforward of the
uniform time distribution on $(0, T]$ along $t \mapsto \Phi_{-t}(Z_0)$. -/
@[expose] noncomputable def backwardOccupationMeasure (Φ : ℝ → Ω → Ω) (Z₀ : Ω) (T : ℝ) :
    Measure Ω :=
  (uniformWindowMeasure T).map fun t ↦ Φ (-t) Z₀

/-- Definitional unfolding of `backwardOccupationMeasure`. -/
lemma backwardOccupationMeasure_def (Φ : ℝ → Ω → Ω) (Z₀ : Ω) (T : ℝ) :
    backwardOccupationMeasure Φ Z₀ T = (uniformWindowMeasure T).map fun t ↦ Φ (-t) Z₀ :=
  rfl

/-- Evaluation of `forwardOccupationMeasure` on any measurable set $A \subseteq \Omega$. -/
@[simp, grind =]
theorem forwardOccupationMeasure_apply {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ}
    (hΦ : Measurable fun t : ℝ ↦ Φ t Z₀) {A : Set Ω} (hA : MeasurableSet A) :
    forwardOccupationMeasure Φ Z₀ T A =
      ENNReal.ofReal T⁻¹ * volume (Ioc 0 T ∩ (fun t ↦ Φ t Z₀) ⁻¹' A) := by
  rw [forwardOccupationMeasure_def, Measure.map_apply hΦ hA, uniformWindowMeasure_def,
    smul_apply, Measure.restrict_apply (hΦ hA), smul_eq_mul, inter_comm]

/-- Evaluation of `backwardOccupationMeasure` on any measurable set $A \subseteq \Omega$. -/
@[simp, grind =]
theorem backwardOccupationMeasure_apply {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ}
    (hΦ : Measurable fun t : ℝ ↦ Φ (-t) Z₀) {A : Set Ω} (hA : MeasurableSet A) :
    backwardOccupationMeasure Φ Z₀ T A =
      ENNReal.ofReal T⁻¹ * volume (Ioc 0 T ∩ (fun t ↦ Φ (-t) Z₀) ⁻¹' A) := by
  rw [backwardOccupationMeasure_def, Measure.map_apply hΦ hA, uniformWindowMeasure_def,
    smul_apply, Measure.restrict_apply (hΦ hA), smul_eq_mul, inter_comm]

/-- For $T > 0$ and measurable trajectory $t \mapsto \Phi_t(Z_0)$, `forwardOccupationMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_forwardOccupationMeasure {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ}
    (hT : 0 < T) (hΦ : Measurable fun t : ℝ ↦ Φ t Z₀) :
    IsProbabilityMeasure (forwardOccupationMeasure Φ Z₀ T) := by
  have : IsProbabilityMeasure (uniformWindowMeasure T) :=
    isProbabilityMeasure_uniformWindowMeasure hT
  exact (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr this

/-- For $T > 0$ and measurable backward trajectory $t \mapsto \Phi_{-t}(Z_0)$,
`backwardOccupationMeasure` is a probability measure. -/
theorem isProbabilityMeasure_backwardOccupationMeasure {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ}
    (hT : 0 < T) (hΦ : Measurable fun t : ℝ ↦ Φ (-t) Z₀) :
    IsProbabilityMeasure (backwardOccupationMeasure Φ Z₀ T) := by
  have : IsProbabilityMeasure (uniformWindowMeasure T) :=
    isProbabilityMeasure_uniformWindowMeasure hT
  exact (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr this

/-- Real-valued occupation probability $\mu_{T, Z_0}.\mathrm{real}(A) = T^{-1} \int_0^T
\mathbf{1}_A(\Phi_t(Z_0))\,dt$ (Main Text Eq. (5)). -/
theorem forwardOccupationMeasure_real_eq_integral {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ}
    (hT : 0 < T) (hΦ : Measurable fun t : ℝ ↦ Φ t Z₀) {A : Set Ω} (hA : MeasurableSet A) :
    (forwardOccupationMeasure Φ Z₀ T).real A =
      T⁻¹ * ∫ t in Ioc 0 T, A.indicator (fun _ ↦ (1 : ℝ)) (Φ t Z₀) := by
  have hpre : MeasurableSet ((fun t ↦ Φ t Z₀) ⁻¹' A) := hΦ hA
  have hind : (fun t ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Φ t Z₀)) =
      ((fun t ↦ Φ t Z₀) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    by_cases ht : Φ t Z₀ ∈ A
    · have ht' : t ∈ (fun t ↦ Φ t Z₀) ⁻¹' A := ht
      simp [ht, ht']
    · have ht' : t ∉ (fun t ↦ Φ t Z₀) ⁻¹' A := ht
      simp [ht, ht']
  rw [Measure.real, forwardOccupationMeasure_apply hΦ hA,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le), hind,
    MeasureTheory.integral_indicator_const (1 : ℝ) hpre, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply hpre, inter_comm]

private lemma integral_indicator_uniformWindow {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ}
    (hT : 0 < T) (hΦ : Measurable fun t : ℝ ↦ Φ t Z₀) {A : Set Ω} (hA : MeasurableSet A) :
    ∫ s, A.indicator (fun _ ↦ (1 : ℝ)) (Φ s Z₀) ∂uniformWindowMeasure T =
      (forwardOccupationMeasure Φ Z₀ T).real A := by
  rw [uniformWindowMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le), smul_eq_mul,
    forwardOccupationMeasure_real_eq_integral hT hΦ hA]

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int (integrable_sum_finset s hs_int), ih hs_int]

/-- Unbiasedness of the empirical frequency $\hat{\mu}(A)$ under i.i.d. uniform sampling
$t \sim \mathrm{Unif}((0, T])^{\otimes M}$ (Main Text Eq. (4)):
$\mathbb{E}[\hat{\mu}(A)] = \mu_{T, Z_0}.\mathrm{real}(A)$ for every $M \ge 1$. -/
theorem empiricalMeasure_uniform_mean {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ} (hT : 0 < T)
    (hΦ : Measurable fun t : ℝ ↦ Φ t Z₀) {A : Set Ω} (hA : MeasurableSet A)
    {M : ℕ} (hM : 0 < M) :
    let P : Measure (Fin M → ℝ) := Measure.pi fun _ ↦ uniformWindowMeasure T
    ∫ t, empiricalMeasure Φ Z₀ t A ∂P = (forwardOccupationMeasure Φ Z₀ T).real A := by
  classical
  intro P
  have : IsProbabilityMeasure (uniformWindowMeasure T) :=
    isProbabilityMeasure_uniformWindowMeasure hT
  have : IsProbabilityMeasure P := inferInstance
  let g : ℝ → ℝ := fun s ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Φ s Z₀)
  have hg_meas : Measurable g := (measurable_const.indicator hA).comp hΦ
  have hcoord : ∀ i : Fin M, ∫ t, g (t i) ∂P = (forwardOccupationMeasure Φ Z₀ T).real A := by
    intro i
    have hmap : P.map (fun t : Fin M → ℝ ↦ t i) = uniformWindowMeasure T :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ uniformWindowMeasure T) i).map_eq
    have hev : ∫ t, g (t i) ∂P = ∫ s, g s ∂(P.map fun t : Fin M → ℝ ↦ t i) :=
      (integral_map (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable).symm
    rw [hev, hmap, integral_indicator_uniformWindow hT hΦ hA]
  have hint_i : ∀ i : Fin M, Integrable (fun t : Fin M → ℝ ↦ g (t i)) P := by
    intro i
    refine MeasureTheory.Integrable.of_bound
      (hg_meas.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (ae_of_all P fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp [g]
    by_cases h : Φ (t i) Z₀ ∈ A <;> simp [h]
  simp only [empiricalMeasure_def, integral_const_mul]
  change (M : ℝ)⁻¹ * ∫ t, ∑ i : Fin M, g (t i) ∂P = (forwardOccupationMeasure Φ Z₀ T).real A
  rw [integral_sum_finset Finset.univ (fun i _ ↦ hint_i i)]
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hMne]

private lemma iid_bernoulli_average_variance {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω'} [IsProbabilityMeasure P] {M : ℕ} (hM : 0 < M)
    {Y : Fin M → Ω' → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_ind : ProbabilityTheory.iIndepFun Y P)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hY_01 : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂P = p) :
    ∫ ω, ((M : ℝ)⁻¹ * ∑ i : Fin M, Y i ω - p) ^ 2 ∂P = p * (1 - p) / M := by
  classical
  let X : Fin M → Ω' → ℝ := fun i ω ↦ Y i ω - p
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (hY_meas i).sub measurable_const
  have hY_bdd : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ 1 := by
    intro i ω
    rcases hY_01 i ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hX_bdd : ∀ i ω, |X i ω| ≤ 2 := by
    intro i ω
    obtain ⟨hy0, hy1⟩ := hY_bdd i ω
    rw [abs_le]; constructor <;> dsimp [X] <;> linarith
  have hY_int : ∀ i, Integrable (Y i) P := fun i ↦
    MeasureTheory.Integrable.of_bound (hY_meas i).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        obtain ⟨hy0, hy1⟩ := hY_bdd i ω
        constructor <;> linarith)
  have hX_int : ∀ i, Integrable (X i) P := fun i ↦
    MeasureTheory.Integrable.of_bound (hX_meas i).aestronglyMeasurable 2
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hX_bdd i ω)
  have hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0 := by
    intro i
    change ∫ ω, (Y i ω - p) ∂P = 0
    rw [integral_sub (hY_int i) (integrable_const p), hY_mean i,
      integral_const, probReal_univ, one_smul, sub_self]
  have hX_sq : ∀ i, ∫ ω, X i ω ^ 2 ∂P = p * (1 - p) := by
    intro i
    have hy_sq : ∀ ω, Y i ω ^ 2 = Y i ω := by
      intro ω
      rcases hY_01 i ω with h0 | h1
      · simp [h0]
      · simp [h1]
    have hexp : ∀ ω, X i ω ^ 2 = (Y i ω - 2 * p * Y i ω) + p ^ 2 := by
      intro ω
      calc (Y i ω - p) ^ 2 = Y i ω ^ 2 - 2 * p * Y i ω + p ^ 2 := by ring
        _ = (Y i ω - 2 * p * Y i ω) + p ^ 2 := by rw [hy_sq]
    simp_rw [hexp]
    rw [integral_add (f := fun ω ↦ Y i ω - 2 * p * Y i ω) (g := fun _ ↦ p ^ 2)
      ((hY_int i).sub ((hY_int i).const_mul (2 * p))) (integrable_const (p ^ 2)),
      integral_sub (f := fun ω ↦ Y i ω) (g := fun ω ↦ 2 * p * Y i ω)
      (hY_int i) ((hY_int i).const_mul (2 * p)), integral_const_mul, hY_mean i,
      integral_const, probReal_univ, one_smul]
    ring
  have hX_cross : ∀ i j : Fin M, i ≠ j → ∫ ω, X i ω * X j ω ∂P = 0 := by
    intro i j hij
    have hind_ij : ProbabilityTheory.IndepFun (Y i) (Y j) P := hY_ind.indepFun hij
    have hind_X : ProbabilityTheory.IndepFun (X i) (X j) P :=
      hind_ij.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
    have hmul := hind_X.integral_mul_eq_mul_integral (hX_int i).aestronglyMeasurable
      (hX_int j).aestronglyMeasurable
    change ∫ ω, X i ω * X j ω ∂P = (∫ ω, X i ω ∂P) * ∫ ω, X j ω ∂P at hmul
    rw [hmul, hX_mean i, zero_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hdiff : ∀ ω, ((M : ℝ)⁻¹ * ∑ i : Fin M, Y i ω - p) ^ 2 =
      (M : ℝ)⁻¹ ^ 2 * ∑ i : Fin M, ∑ j : Fin M, X i ω * X j ω := by
    intro ω
    have hlin : (M : ℝ)⁻¹ * ∑ i : Fin M, Y i ω - p = (M : ℝ)⁻¹ * ∑ i : Fin M, X i ω := by
      have hsum : ∑ i : Fin M, X i ω = (∑ i : Fin M, Y i ω) - (M : ℝ) * p := by
        simp [X, Finset.sum_sub_distrib]
      rw [hsum]; field_simp [hMne]
    rw [hlin, mul_pow, sq (∑ i : Fin M, X i ω), Finset.sum_mul_sum]
  simp_rw [hdiff]
  rw [integral_const_mul]
  have hprod_int : ∀ i j : Fin M, Integrable (fun ω ↦ X i ω * X j ω) P := fun i j ↦
    MeasureTheory.Integrable.of_bound ((hX_meas i).mul (hX_meas j)).aestronglyMeasurable 4
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |X i ω| * |X j ω| ≤ 2 * 2 :=
              mul_le_mul (hX_bdd i ω) (hX_bdd j ω) (abs_nonneg _) (by norm_num)
          _ = 4 := by norm_num)
  rw [integral_sum_finset Finset.univ (fun i _ ↦
    integrable_sum_finset Finset.univ (fun j _ ↦ hprod_int i j))]
  simp_rw [integral_sum_finset Finset.univ (fun j _ ↦ hprod_int _ j)]
  have hdiag : ∀ i : Fin M, ∑ j : Fin M, ∫ ω, X i ω * X j ω ∂P = p * (1 - p) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp_rw [← sq]; exact hX_sq i
    · intro j _ hji; exact hX_cross i j hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hMne]

/-- Exact variance of the empirical frequency $\hat{\mu}(A)$ under i.i.d. uniform sampling on
$(0, T]$ (Main Text Eq. (4)):
$\mathbb{E}[(\hat{\mu}(A) - p)^2] = \frac{p(1 - p)}{M} \le \frac{1}{4M}$ where
$p = \mu_{T, Z_0}.\mathrm{real}(A)$. -/
theorem empiricalMeasure_uniform_variance {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ} (hT : 0 < T)
    (hΦ : Measurable fun t : ℝ ↦ Φ t Z₀) {A : Set Ω} (hA : MeasurableSet A)
    {M : ℕ} (hM : 0 < M) :
    let P : Measure (Fin M → ℝ) := Measure.pi fun _ ↦ uniformWindowMeasure T
    let p : ℝ := (forwardOccupationMeasure Φ Z₀ T).real A
    ∫ t, (empiricalMeasure Φ Z₀ t A - p) ^ 2 ∂P = p * (1 - p) / M ∧
      ∫ t, (empiricalMeasure Φ Z₀ t A - p) ^ 2 ∂P ≤ (4 * (M : ℝ))⁻¹ := by
  classical
  intro P p
  have : IsProbabilityMeasure (uniformWindowMeasure T) :=
    isProbabilityMeasure_uniformWindowMeasure hT
  have : IsProbabilityMeasure P := inferInstance
  let g : ℝ → ℝ := fun s ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Φ s Z₀)
  have hg_meas : Measurable g := (measurable_const.indicator hA).comp hΦ
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    have : IsProbabilityMeasure (forwardOccupationMeasure Φ Z₀ T) :=
      isProbabilityMeasure_forwardOccupationMeasure hT hΦ
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hindep_coord : ProbabilityTheory.iIndepFun (fun k (t : Fin M → ℝ) ↦ t k) P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hindep_Y : ProbabilityTheory.iIndepFun (fun k (t : Fin M → ℝ) ↦ g (t k)) P :=
    hindep_coord.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hY_mean : ∀ i : Fin M, ∫ t, g (t i) ∂P = p := by
    intro i
    have hmap : P.map (fun t : Fin M → ℝ ↦ t i) = uniformWindowMeasure T :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ uniformWindowMeasure T) i).map_eq
    have hev : ∫ t, g (t i) ∂P = ∫ s, g s ∂(P.map fun t : Fin M → ℝ ↦ t i) :=
      (integral_map (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable).symm
    rw [hev, hmap, integral_indicator_uniformWindow hT hΦ hA]
  have hvar : ∫ t, (empiricalMeasure Φ Z₀ t A - p) ^ 2 ∂P = p * (1 - p) / M := by
    simp only [empiricalMeasure_def]
    exact iid_bernoulli_average_variance hM
      (fun i ↦ hg_meas.comp (measurable_pi_apply i)) hindep_Y hp0 hp1
      (fun i t ↦ by dsimp [g]; by_cases h : Φ (t i) Z₀ ∈ A <;> simp [h]) hY_mean
  refine ⟨hvar, ?_⟩
  rw [hvar]
  have hquad : p * (1 - p) ≤ 4⁻¹ := by nlinarith [sq_nonneg (p - 2⁻¹)]
  calc p * (1 - p) / (M : ℝ) ≤ 4⁻¹ / (M : ℝ) :=
        div_le_div_of_nonneg_right hquad (Nat.cast_nonneg M)
    _ = (4 * (M : ℝ))⁻¹ := by ring

end EmpiricalSampling

section ErgodicDecomposition

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Volume-proportional prior weight $\nu(\Omega_\alpha) = |\Omega_\alpha| / \sum_\beta
|\Omega_\beta|$ assigned to ergodic components when $Z_0$ is unknown (End Matter Eq. (11)). -/
@[expose] noncomputable def ergodicComponentWeight {ι : Type*} [Fintype ι]
    (vol : Measure Ω) (comp : ι → Set Ω) (α : ι) : ℝ :=
  vol.real (comp α) / ∑ β : ι, vol.real (comp β)

/-- Mixture measure $\mu_{\mathrm{st}} = \sum_\alpha \nu(\Omega_\alpha) \mu_\alpha$ averaged
over ergodic components with volume-proportional weights (End Matter Eq. (12)). -/
@[expose] noncomputable def ergodicMixtureMeasure {ι : Type*} [Fintype ι]
    (vol : Measure Ω) (comp : ι → Set Ω) (μ : ι → Measure Ω) : Measure Ω :=
  ∑ α : ι, ENNReal.ofReal (ergodicComponentWeight vol comp α) • μ α

/-- If $\Omega_\alpha$ is forward-invariant under $\Phi$ and $Z_0 \in \Omega_\alpha$, then the
finite-horizon occupation measure assigns full mass $1$ to $\Omega_\alpha$ for every $T > 0$
(End Matter §1). -/
theorem forwardOccupationMeasure_eq_one_of_invariant {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ}
    (hT : 0 < T) (hΦ : Measurable fun t : ℝ ↦ Φ t Z₀)
    {C : Set Ω} (hC : MeasurableSet C)
    (hinv : ∀ t : ℝ, 0 ≤ t → Φ t Z₀ ∈ C) :
    forwardOccupationMeasure Φ Z₀ T C = 1 := by
  have : IsProbabilityMeasure (forwardOccupationMeasure Φ Z₀ T) :=
    isProbabilityMeasure_forwardOccupationMeasure hT hΦ
  rw [forwardOccupationMeasure_apply hΦ hC]
  have hsub : Ioc 0 T ⊆ (fun t ↦ Φ t Z₀) ⁻¹' C := fun t ht ↦ hinv t ht.1.le
  rw [inter_eq_left.mpr hsub, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), inv_mul_cancel₀ hT.ne', ENNReal.ofReal_one]

/-- If $Z_0 \in \Omega_\alpha$ with $\Omega_\alpha$ forward-invariant and $\Omega_\beta$ is
disjoint from $\Omega_\alpha$, then $\mu_{T, Z_0}(\Omega_\beta) = 0$. -/
theorem forwardOccupationMeasure_eq_zero_of_disjoint {Φ : ℝ → Ω → Ω} {Z₀ : Ω} {T : ℝ}
    (hΦ : Measurable fun t : ℝ ↦ Φ t Z₀)
    {C D : Set Ω} (hD : MeasurableSet D) (hdisj : Disjoint C D)
    (hinv : ∀ t : ℝ, 0 ≤ t → Φ t Z₀ ∈ C) :
    forwardOccupationMeasure Φ Z₀ T D = 0 := by
  rw [forwardOccupationMeasure_apply hΦ hD]
  have hempty : Ioc 0 T ∩ (fun t ↦ Φ t Z₀) ⁻¹' D = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_empty_iff_false, iff_false, not_and]
    intro ht0 htD
    exact Set.disjoint_left.mp hdisj (hinv t ht0.1.le) htD
  rw [hempty, measure_empty, mul_zero]

/-- Volume-proportional weights (End Matter Eq. (11)) are non-negative and sum to $1$ whenever the
total component volume is strictly positive. -/
theorem ergodicComponentWeight_nonneg_and_sum_one {ι : Type*} [Fintype ι]
    (vol : Measure Ω) (comp : ι → Set Ω)
    (hpos : 0 < ∑ β : ι, vol.real (comp β)) :
    (∀ α : ι, 0 ≤ ergodicComponentWeight vol comp α) ∧
      ∑ α : ι, ergodicComponentWeight vol comp α = 1 := by
  refine ⟨fun α ↦ div_nonneg ENNReal.toReal_nonneg hpos.le, ?_⟩
  simp only [ergodicComponentWeight, ← Finset.sum_div, div_self hpos.ne']

/-- When each component law $\mu_\alpha$ is a probability measure and the total component volume is
strictly positive, `ergodicMixtureMeasure` (End Matter Eq. (12)) is a probability measure. -/
theorem isProbabilityMeasure_ergodicMixtureMeasure {ι : Type*} [Fintype ι]
    (vol : Measure Ω) (comp : ι → Set Ω) (μ : ι → Measure Ω)
    [∀ α, IsProbabilityMeasure (μ α)]
    (hpos : 0 < ∑ β : ι, vol.real (comp β)) :
    IsProbabilityMeasure (ergodicMixtureMeasure vol comp μ) where
  measure_univ := by
    obtain ⟨hnn, hsum⟩ := ergodicComponentWeight_nonneg_and_sum_one vol comp hpos
    have hfinset : ∀ s : Finset ι,
        (∑ α ∈ s, ENNReal.ofReal (ergodicComponentWeight vol comp α) • μ α) univ =
          ∑ α ∈ s, ENNReal.ofReal (ergodicComponentWeight vol comp α) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_apply, smul_apply, measure_univ, smul_eq_mul,
          mul_one, ih, Finset.sum_insert ha]
    rw [ergodicMixtureMeasure, hfinset Finset.univ,
      ← ENNReal.ofReal_sum_of_nonneg (fun α _ ↦ hnn α), hsum, ENNReal.ofReal_one]

end ErgodicDecomposition

section TimeReversal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact time-reversal identity for finite-horizon occupation measures (SM Eq. (35)):
for any time-reversal involution $R$ ($R \circ \Phi_t \circ R = \Phi_{-t}$) and any measurable set
$A$, $\mu_{-T, Z_0}(A) = \mu_{T, R Z_0}(R^{-1}(A))$. -/
theorem backwardOccupationMeasure_apply_eq {Φ : ℝ → Ω → Ω} {R : Ω → Ω}
    (hR : IsTimeReversal Φ R) (hR_meas : Measurable R)
    (Z₀ : Ω) (T : ℝ) (hΦ_fwd : Measurable fun t : ℝ ↦ Φ t (R Z₀))
    {A : Set Ω} (hA : MeasurableSet A) :
    backwardOccupationMeasure Φ Z₀ T A =
      forwardOccupationMeasure Φ (R Z₀) T (R ⁻¹' A) := by
  have htraj : (fun t : ℝ ↦ Φ (-t) Z₀) = fun t : ℝ ↦ R (Φ t (R Z₀)) := by
    ext t; exact (hR.conj_flow t Z₀).symm
  have hΦ_bwd : Measurable fun t : ℝ ↦ Φ (-t) Z₀ := by
    rw [htraj]; exact hR_meas.comp hΦ_fwd
  rw [backwardOccupationMeasure_apply hΦ_bwd hA,
    forwardOccupationMeasure_apply hΦ_fwd (hR_meas hA)]
  congr 2
  ext t
  simp only [mem_inter_iff, mem_Ioc, mem_preimage, htraj]

/-- Stationary limit relation under time reversal (SM Eq. (40)): if
$\mu_{-T, Z_0}(A) \to \mu_{Z_0}^{\mathrm{st},-}(A)$ and
$\mu_{T, R Z_0}(R^{-1}(A)) \to \mu_{R Z_0}^{\mathrm{st},+}(R^{-1}(A))$ as $T \to \infty$, then
$\mu_{Z_0}^{\mathrm{st},-}(A) = \mu_{R Z_0}^{\mathrm{st},+}(R^{-1}(A))$. -/
theorem stationary_time_reversal_eq {Φ : ℝ → Ω → Ω} {R : Ω → Ω}
    (hR : IsTimeReversal Φ R) (hR_meas : Measurable R)
    (Z₀ : Ω) (hΦ_fwd : Measurable fun t : ℝ ↦ Φ t (R Z₀))
    {A : Set Ω} (hA : MeasurableSet A) {l_bwd l_fwd : ℝ≥0∞}
    (hbwd : Tendsto (fun T : ℝ ↦ backwardOccupationMeasure Φ Z₀ T A) atTop (𝓝 l_bwd))
    (hfwd : Tendsto (fun T : ℝ ↦ forwardOccupationMeasure Φ (R Z₀) T (R ⁻¹' A)) atTop (𝓝 l_fwd)) :
    l_bwd = l_fwd := by
  have heq : (fun T : ℝ ↦ backwardOccupationMeasure Φ Z₀ T A) =
      fun T : ℝ ↦ forwardOccupationMeasure Φ (R Z₀) T (R ⁻¹' A) := by
    ext T; exact backwardOccupationMeasure_apply_eq hR hR_meas Z₀ T hΦ_fwd hA
  rw [heq] at hbwd
  exact tendsto_nhds_unique hbwd hfwd

private noncomputable def artanhAux (x : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + x) / (1 - x))

/-- Bounded autonomous flow on $\mathbb{R}$ given by $\Phi_t(x) = \tanh(\mathrm{atanh}\,x + t)$ for
$|x| < 1$ and $\Phi_t(x) = x$ for $|x| \ge 1$, with spatial reflection $R(x) = -x$. -/
noncomputable def boundedHeteroclinicFlow (t x : ℝ) : ℝ :=
  if |x| < 1 then
    Real.tanh (artanhAux x + t)
  else
    x

private lemma abs_tanh_lt_one (y : ℝ) : |Real.tanh y| < 1 := by
  rw [abs_lt]
  have hexp_neg : 0 < Real.exp (-y) := Real.exp_pos (-y)
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

private lemma artanhAux_tanh (y : ℝ) : artanhAux (Real.tanh y) = y := by
  rw [artanhAux, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hden : (Real.exp y + Real.exp (-y)) / 2 ≠ 0 := by
    have := Real.exp_pos y; have := Real.exp_pos (-y); linarith
  have hnum : 1 + (Real.exp y - Real.exp (-y)) / 2 / ((Real.exp y + Real.exp (-y)) / 2) =
      2 * Real.exp y / (Real.exp y + Real.exp (-y)) := by
    field_simp [hden]; ring
  have hden2 : 1 - (Real.exp y - Real.exp (-y)) / 2 / ((Real.exp y + Real.exp (-y)) / 2) =
      2 * Real.exp (-y) / (Real.exp y + Real.exp (-y)) := by
    field_simp [hden]; ring
  rw [hnum, hden2]
  have hsum : Real.exp y + Real.exp (-y) ≠ 0 := by
    have := Real.exp_pos y; have := Real.exp_pos (-y); linarith
  have hratio : (2 * Real.exp y / (Real.exp y + Real.exp (-y))) /
      (2 * Real.exp (-y) / (Real.exp y + Real.exp (-y))) = Real.exp (2 * y) := by
    field_simp [hsum]
    rw [← Real.exp_add, neg_add_eq_sub, show 2 * y - y = y by ring]
  rw [hratio, Real.log_exp]
  ring

private lemma tanh_artanhAux {x : ℝ} (hx : |x| < 1) : Real.tanh (artanhAux x) = x := by
  rw [abs_lt] at hx
  rw [artanhAux, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have hratio : 0 < (1 + x) / (1 - x) := div_pos h1 h2
  have hexp1 : Real.exp ((1 / 2) * Real.log ((1 + x) / (1 - x))) =
      Real.sqrt ((1 + x) / (1 - x)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hratio, Real.sqrt_eq_rpow]
  have hexp2 : Real.exp (-((1 / 2) * Real.log ((1 + x) / (1 - x)))) =
      (Real.sqrt ((1 + x) / (1 - x)))⁻¹ := by
    rw [Real.exp_neg, hexp1]
  rw [hexp1, hexp2]
  have hsqrt_pos : 0 < Real.sqrt ((1 + x) / (1 - x)) := Real.sqrt_pos.mpr hratio
  have hsq : Real.sqrt ((1 + x) / (1 - x)) ^ 2 = (1 + x) / (1 - x) := Real.sq_sqrt hratio.le
  have hnum : Real.sqrt ((1 + x) / (1 - x)) - (Real.sqrt ((1 + x) / (1 - x)))⁻¹ =
      (Real.sqrt ((1 + x) / (1 - x)) ^ 2 - 1) / Real.sqrt ((1 + x) / (1 - x)) := by
    field_simp [hsqrt_pos.ne']
  have hden : Real.sqrt ((1 + x) / (1 - x)) + (Real.sqrt ((1 + x) / (1 - x)))⁻¹ =
      (Real.sqrt ((1 + x) / (1 - x)) ^ 2 + 1) / Real.sqrt ((1 + x) / (1 - x)) := by
    field_simp [hsqrt_pos.ne']
  have hfrac : (Real.sqrt ((1 + x) / (1 - x)) - (Real.sqrt ((1 + x) / (1 - x)))⁻¹) / 2 /
      ((Real.sqrt ((1 + x) / (1 - x)) + (Real.sqrt ((1 + x) / (1 - x)))⁻¹) / 2) =
      (Real.sqrt ((1 + x) / (1 - x)) ^ 2 - 1) / (Real.sqrt ((1 + x) / (1 - x)) ^ 2 + 1) := by
    rw [hnum, hden]
    field_simp [hsqrt_pos.ne']
  rw [hfrac, hsq]
  field_simp [h2.ne']
  ring

private lemma artanhAux_neg {x : ℝ} (hx : |x| < 1) : artanhAux (-x) = -artanhAux x := by
  rw [abs_lt] at hx
  rw [artanhAux, artanhAux]
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have hinv : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
    field_simp [h1.ne', h2.ne']; ring
  rw [hinv, Real.log_inv]
  ring

private lemma measurable_tanh : Measurable Real.tanh := by
  have heq : Real.tanh =
      fun y : ℝ ↦ (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y)) := by
    ext y
    have hsum : Real.exp y + Real.exp (-y) ≠ 0 := by
      have := Real.exp_pos y; have := Real.exp_pos (-y); linarith
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp [hsum]
  rw [heq]
  exact ((Real.measurable_exp.sub (Real.measurable_exp.comp measurable_neg)).div
    (Real.measurable_exp.add (Real.measurable_exp.comp measurable_neg)))

/-- `boundedHeteroclinicFlow` is an autonomous reversible flow with spatial reflection
$R(x) = -x$, and for $Z_0 = 0$ its forward and backward finite-horizon occupation measures differ
($\mu_{-T, 0} \neq \mu_{T, 0}$, SM Eq. (36)) and converge to distinct Dirac limits $\delta_{-1}$ and
$\delta_{+1}$ (SM §5). -/
theorem exists_heteroclinic_asymmetry :
    IsAutonomousFlow boundedHeteroclinicFlow ∧
      IsTimeReversal boundedHeteroclinicFlow Neg.neg ∧
      (∀ T : ℝ, 0 < T →
        backwardOccupationMeasure boundedHeteroclinicFlow 0 T (Ioi 0) ≠
          forwardOccupationMeasure boundedHeteroclinicFlow 0 T (Ioi 0)) ∧
      (Tendsto (fun T : ℝ ↦ forwardOccupationMeasure boundedHeteroclinicFlow 0 T (Ioi 0))
        atTop (𝓝 1) ∧
       Tendsto (fun T : ℝ ↦ backwardOccupationMeasure boundedHeteroclinicFlow 0 T (Ioi 0))
        atTop (𝓝 0)) := by
  have hflow : IsAutonomousFlow boundedHeteroclinicFlow := by
    refine ⟨fun x ↦ ?_, fun s t x ↦ ?_⟩
    · dsimp [boundedHeteroclinicFlow]
      split_ifs with hx
      · rw [add_zero, tanh_artanhAux hx]
      · rfl
    · dsimp [boundedHeteroclinicFlow]
      split_ifs with hx hinner
      · rw [artanhAux_tanh]; ring_nf
      · exfalso; exact hinner (abs_tanh_lt_one _)
      · rfl
  have hrev : IsTimeReversal boundedHeteroclinicFlow Neg.neg := by
    refine ⟨neg_involutive, fun t x ↦ ?_⟩
    dsimp [boundedHeteroclinicFlow]
    by_cases hx : |x| < 1
    · have hnx : |-x| < 1 := by rwa [abs_neg]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnx h), ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
        artanhAux_neg hx, show -artanhAux x + t = -(artanhAux x + -t) by ring,
        Real.tanh_neg, neg_neg]
    · have hnx : ¬ |-x| < 1 := by rwa [abs_neg]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnx), ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
        neg_neg]
  have hzero : ∀ t : ℝ, boundedHeteroclinicFlow t 0 = Real.tanh t := by
    intro t
    dsimp [boundedHeteroclinicFlow]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : |(0 : ℝ)| < 1) h)]
    have hart0 : artanhAux 0 = 0 := by simp [artanhAux]
    rw [hart0, zero_add]
  have hmeas_fwd : Measurable fun t : ℝ ↦ boundedHeteroclinicFlow t 0 := by
    simp_rw [hzero]; exact measurable_tanh
  have hmeas_bwd : Measurable fun t : ℝ ↦ boundedHeteroclinicFlow (-t) 0 := by
    simp_rw [hzero]; exact measurable_tanh.comp measurable_neg
  have htanh_pos : ∀ t : ℝ, 0 < t → 0 < Real.tanh t := by
    intro t ht
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
    have h2 : 0 < Real.exp t + Real.exp (-t) := by
      have := Real.exp_pos t; have := Real.exp_pos (-t); linarith
    exact div_pos (by linarith) (by linarith)
  have htanh_neg : ∀ t : ℝ, 0 < t → Real.tanh (-t) < 0 := by
    intro t ht
    rw [Real.tanh_neg]
    exact neg_lt_zero.mpr (htanh_pos t ht)
  have hfwd_one : ∀ T : ℝ, 0 < T →
      forwardOccupationMeasure boundedHeteroclinicFlow 0 T (Ioi 0) = 1 := by
    intro T hT
    rw [forwardOccupationMeasure_apply hmeas_fwd measurableSet_Ioi]
    have hsub : Ioc 0 T ⊆ (fun t ↦ boundedHeteroclinicFlow t 0) ⁻¹' Ioi 0 := by
      intro t ht; simp only [mem_preimage, mem_Ioi, hzero]; exact htanh_pos t ht.1
    rw [inter_eq_left.mpr hsub, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), inv_mul_cancel₀ hT.ne', ENNReal.ofReal_one]
  have hbwd_zero : ∀ T : ℝ, 0 < T →
      backwardOccupationMeasure boundedHeteroclinicFlow 0 T (Ioi 0) = 0 := by
    intro T hT
    rw [backwardOccupationMeasure_apply hmeas_bwd measurableSet_Ioi]
    have hempty : Ioc 0 T ∩ (fun t ↦ boundedHeteroclinicFlow (-t) 0) ⁻¹' Ioi 0 = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Ioi, hzero, mem_empty_iff_false,
        iff_false, not_and]
      intro ht0 hpos
      linarith [htanh_neg t ht0.1]
    rw [hempty, measure_empty, mul_zero]
  refine ⟨hflow, hrev, ?_, ?_, ?_⟩
  · intro T hT
    rw [hbwd_zero T hT, hfwd_one T hT]
    exact zero_ne_one
  · exact tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem (Ioi_mem_atTop 0) fun T hT ↦ (hfwd_one T hT).symm)
  · exact tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem (Ioi_mem_atTop 0) fun T hT ↦ (hbwd_zero T hT).symm)

end TimeReversal

end Papers.arxiv_2608_30871
