module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht Verbeken, Arne Vanhoyweghen, Vincent
   Ginis, "Rational Dyck Excursion Counts as Sums of Generalized Fuss-Catalan Products",
   arXiv:2610.26596, https://arxiv.org/abs/2610.26596v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26596.WalkSplits
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Walk Excursion, Return, and First-Entry Probabilities

Probabilistic laws for independent increment random walks with upward jump `+p` of probability `θ`
and downward jump `-q` of probability `1 - θ`, including weak and strict excursion probabilities,
parameter-free conditional excursion probabilities given return to zero, first-entry stopping time
and overshoot probabilities from starting height `p`, concrete `(4, 3)` first-entry evaluations,
and a canonical infinite-product probability model, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26596.walkSum`, `shiftedWalkHeight`, `firstEntryTime`, `stoppedWalkHeight`:
  partial-sum walk `S_j`, shifted height process `Y_j = p + S_j`, `ℕ∞`-valued first-entry time
  `τ = inf {j ≥ 1 : Y_j ≤ 0}`, and stopped terminal height `Y_τ`.
- `Papers.arxiv_2610_26596.measure_ne_jump_eq_zero`, `prob_cylinder_jumpWalk`: almost-sure step
  support in `{p, -q}` and finite-horizon cylinder probability `θ ^ upSteps * (1 - θ) ^ downSteps`.
- `Papers.arxiv_2610_26596.prob_weakExcursion`, `prob_strictExcursion`, `prob_return_zero`,
  `condProb_weakExcursion`, `condProb_strictExcursion`: unconditioned and conditional excursion
  probabilities.
- `Papers.arxiv_2610_26596.prob_firstEntry_zero`, `prob_firstEntry_neg_of_step_eq`,
  `prob_firstEntry_neg_eq_zero_of_not_exists`, `prob_firstEntry_neg`,
  `prob_firstEntryTime_eq_sum`: first-entry probabilities at zero and negative heights `-s`, and
  decomposition of `Pr_p{τ = K}` over `0 ≤ s < q`.
- `Papers.arxiv_2610_26596.jumpStepMeasure`, `jumpWalkMeasure`, `jumpCoord`,
  `jumpWalkMeasure_excursion_spec`: canonical infinite-product probability space realizing all
  standing increment hypotheses.

## Source correspondence

- Section 7:
  `walkSum`, `measure_ne_jump_eq_zero`, `prob_cylinder_jumpWalk`, `prob_weakExcursion`,
  `prob_strictExcursion`, `prob_return_zero`, `prob_return_zero_pos`, `condProb_weakExcursion`,
  `condProb_strictExcursion`.
- Section 7: `shiftedWalkHeight`, `firstEntryTime`,
  `firstEntryTime_eq_coe_iff`, `stoppedWalkHeight`, `firstEntryCount_zero_eq_strictExcursionCount`,
  `prob_firstEntry_zero`, `prob_firstEntry_neg_of_step_eq`,
  `prob_firstEntry_neg_eq_zero_of_not_exists`, `prob_firstEntry_neg`, `prob_firstEntryTime_eq_sum`,
  `firstEntryCount_4_3_table`, `prob_firstEntry_4_3_2_2`, `prob_firstEntry_4_3_4_1`,
  `prob_firstEntry_4_3_6_0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26596

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-! ### Random Walk Process, Shifted Height, and First-Entry Stopping Time -/

/-- Partial sum `S_j(ω) = ∑_{i < j} X_i(ω)` of the first `j` increments of `X`. -/
def walkSum {Ω : Type*} (X : ℕ → Ω → ℤ) (j : ℕ) (ω : Ω) : ℤ := ∑ i ∈ Finset.range j, X i ω
/-- Definitional characterization of `walkSum`. -/
theorem walkSum_def {Ω : Type*} (X : ℕ → Ω → ℤ) (j : ℕ) (ω : Ω) :
    walkSum X j ω = ∑ i ∈ Finset.range j, X i ω := by rfl
/-- Initial partial sum `walkSum X 0 ω = 0`. -/
@[simp, grind =] theorem walkSum_zero {Ω : Type*} (X : ℕ → Ω → ℤ) (ω : Ω) : walkSum X 0 ω = 0 := by
  simp [walkSum_def]
/-- Single-step recurrence `walkSum X (j + 1) ω = walkSum X j ω + X j ω`. -/
theorem walkSum_succ {Ω : Type*} (X : ℕ → Ω → ℤ) (j : ℕ) (ω : Ω) :
    walkSum X (j + 1) ω = walkSum X j ω + X j ω := by
  rw [walkSum_def, walkSum_def, Finset.sum_range_succ]

private theorem measurable_int_add {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℤ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω ↦ f ω + g ω) := fun s _ ↦ by
  have heq : (fun ω ↦ f ω + g ω) ⁻¹' s = ⋃ a : ℤ, f ⁻¹' {a} ∩ g ⁻¹' ((a + ·) ⁻¹' s) := by
    ext ω; simp
  rw [heq]; exact MeasurableSet.iUnion fun a ↦ (hf (measurableSet_singleton a)).inter (hg trivial)

/-- Measurability of the partial sum `walkSum X j` when all increments `X i` are measurable. -/
theorem measurable_walkSum {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX_meas : ∀ i, Measurable (X i)) : ∀ j : ℕ, Measurable (walkSum X j)
  | 0 => by rw [funext (walkSum_zero X)]; exact measurable_const
  | j + 1 => by
    rw [funext (walkSum_succ X j)]
    exact measurable_int_add (measurable_walkSum hX_meas j) (hX_meas j)

/-- Height process `Y_j(ω) = p + S_j(ω)` starting at initial height `p`. -/
def shiftedWalkHeight {Ω : Type*} (p : ℕ) (X : ℕ → Ω → ℤ) (j : ℕ) (ω : Ω) : ℤ :=
  (p : ℤ) + walkSum X j ω
/-- Definitional characterization of `shiftedWalkHeight`. -/
theorem shiftedWalkHeight_def {Ω : Type*} (p : ℕ) (X : ℕ → Ω → ℤ) (j : ℕ) (ω : Ω) :
    shiftedWalkHeight p X j ω = (p : ℤ) + walkSum X j ω := by rfl
/-- Initial shifted height `shiftedWalkHeight p X 0 ω = p`. -/
@[simp, grind =] theorem shiftedWalkHeight_zero {Ω : Type*} (p : ℕ) (X : ℕ → Ω → ℤ) (ω : Ω) :
    shiftedWalkHeight p X 0 ω = (p : ℤ) := by simp [shiftedWalkHeight_def]
/-- Single-step recurrence `shiftedWalkHeight p X (j + 1) ω = shiftedWalkHeight p X j ω + X j ω`. -/
theorem shiftedWalkHeight_succ {Ω : Type*} (p : ℕ) (X : ℕ → Ω → ℤ) (j : ℕ) (ω : Ω) :
    shiftedWalkHeight p X (j + 1) ω = shiftedWalkHeight p X j ω + X j ω := by
  rw [shiftedWalkHeight_def, shiftedWalkHeight_def, walkSum_succ, add_assoc]

/-- Measurability of `shiftedWalkHeight p X j` when all increments `X i` are measurable. -/
theorem measurable_shiftedWalkHeight {Ω : Type*} [MeasurableSpace Ω] (p : ℕ) {X : ℕ → Ω → ℤ}
    (hX_meas : ∀ i, Measurable (X i)) (j : ℕ) : Measurable (shiftedWalkHeight p X j) := by
  rw [funext (shiftedWalkHeight_def p X j)]
  exact measurable_int_add measurable_const (measurable_walkSum hX_meas j)

/-- First-entry stopping time `τ(ω) = inf {j ≥ 1 : Y_j(ω) ≤ 0}` valued in `ℕ∞` (`⊤` if never hit).
-/
noncomputable def firstEntryTime {Ω : Type*} (p : ℕ) (X : ℕ → Ω → ℤ) (ω : Ω) : ℕ∞ :=
  ⨅ j ∈ {j : ℕ | 1 ≤ j ∧ shiftedWalkHeight p X j ω ≤ 0}, (j : ℕ∞)
/-- Definitional characterization of `firstEntryTime`. -/
theorem firstEntryTime_def {Ω : Type*} (p : ℕ) (X : ℕ → Ω → ℤ) (ω : Ω) :
    firstEntryTime p X ω = ⨅ j ∈ {j : ℕ | 1 ≤ j ∧ shiftedWalkHeight p X j ω ≤ 0}, (j : ℕ∞) := by rfl

private theorem firstEntryTime_eq_coe_of {Ω : Type*} {p K : ℕ} {X : ℕ → Ω → ℤ} {ω : Ω}
    (h1 : 1 ≤ K) (hK : shiftedWalkHeight p X K ω ≤ 0)
    (hpos : ∀ j, 1 ≤ j → j < K → 0 < shiftedWalkHeight p X j ω) :
    firstEntryTime p X ω = (K : ℕ∞) := by
  rw [firstEntryTime_def]
  refine le_antisymm (iInf₂_le K ⟨h1, hK⟩) (le_iInf₂ fun j ⟨hj1, hjle⟩ ↦ ?_)
  exact Nat.cast_le.mpr (by by_contra hlt; have := hpos j hj1 (not_le.mp hlt); omega)

/-- Finite-time characterization of `firstEntryTime`: `τ(ω) = K` if and only if `1 ≤ K`,
`Y_K(ω) ≤ 0`, and `0 < Y_j(ω)` for all `1 ≤ j < K`. -/
theorem firstEntryTime_eq_coe_iff {Ω : Type*} {p K : ℕ} {X : ℕ → Ω → ℤ} {ω : Ω} :
    firstEntryTime p X ω = (K : ℕ∞) ↔
      1 ≤ K ∧ shiftedWalkHeight p X K ω ≤ 0 ∧
        ∀ j, 1 ≤ j → j < K → 0 < shiftedWalkHeight p X j ω := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, hK, hpos⟩ ↦ firstEntryTime_eq_coe_of h1 hK hpos⟩
  have hex : ∃ j : ℕ, 1 ≤ j ∧ shiftedWalkHeight p X j ω ≤ 0 := by
    by_contra hno; push Not at hno
    have htop : firstEntryTime p X ω = ⊤ := by
      rw [firstEntryTime_def, iInf_eq_top]
      intro j; rw [iInf_eq_top]; intro ⟨hj1, hjle⟩; exact absurd hjle (not_le.mpr (hno j hj1))
    rw [h] at htop; exact ENat.natCast_ne_top K htop
  classical
  let m := Nat.find hex
  obtain ⟨hm1, hmle⟩ := Nat.find_spec hex
  have hmpos : ∀ j, 1 ≤ j → j < m → 0 < shiftedWalkHeight p X j ω := fun j _ hjlt ↦ by
    have hnot := Nat.find_min hex hjlt; omega
  have hmk : m = K := ENat.natCast_inj.mp ((firstEntryTime_eq_coe_of hm1 hmle hmpos).symm.trans h)
  subst hmk; exact ⟨hm1, hmle, hmpos⟩

/-- Since `firstEntryTime` infimizes over `j ≥ 1`, it never takes the value `0`. -/
@[simp] theorem firstEntryTime_ne_zero {Ω : Type*} {p : ℕ} {X : ℕ → Ω → ℤ} {ω : Ω} :
    firstEntryTime p X ω ≠ 0 := fun h ↦ by
  have h0 : firstEntryTime p X ω = ((0 : ℕ) : ℕ∞) := by simpa using h
  have := (firstEntryTime_eq_coe_iff.mp h0).1; omega

/-- Infinite-time characterization of `firstEntryTime`: `τ(ω) = ⊤` if and only if `0 < Y_j(ω)` for
every `j ≥ 1`. -/
theorem firstEntryTime_eq_top_iff {Ω : Type*} {p : ℕ} {X : ℕ → Ω → ℤ} {ω : Ω} :
    firstEntryTime p X ω = ⊤ ↔ ∀ j, 1 ≤ j → 0 < shiftedWalkHeight p X j ω := by
  rw [firstEntryTime_def, iInf_eq_top]
  refine ⟨fun h j hj1 ↦ ?_, fun h j ↦ ?_⟩
  · by_contra hle; exact ENat.natCast_ne_top j (iInf_eq_top.mp (h j) ⟨hj1, not_lt.mp hle⟩)
  · rw [iInf_eq_top]; intro ⟨hj1, hjle⟩; exact absurd hjle (not_le.mpr (h j hj1))

/-- Stopped height `Y_τ(ω) = Y_{τ(ω).toNat}(ω)` evaluated at the first-entry time. -/
noncomputable def stoppedWalkHeight {Ω : Type*} (p : ℕ) (X : ℕ → Ω → ℤ) (ω : Ω) : ℤ :=
  shiftedWalkHeight p X (firstEntryTime p X ω).toNat ω
/-- Definitional characterization of `stoppedWalkHeight`. -/
theorem stoppedWalkHeight_def {Ω : Type*} (p : ℕ) (X : ℕ → Ω → ℤ) (ω : Ω) :
    stoppedWalkHeight p X ω = shiftedWalkHeight p X (firstEntryTime p X ω).toNat ω := by rfl
/-- On `{τ = K}` for finite `K : ℕ`, `stoppedWalkHeight p X ω` equals `shiftedWalkHeight p X K ω`.
-/
theorem stoppedWalkHeight_of_firstEntryTime_eq_coe {Ω : Type*} {p K : ℕ} {X : ℕ → Ω → ℤ} {ω : Ω}
    (h : firstEntryTime p X ω = (K : ℕ∞)) :
    stoppedWalkHeight p X ω = shiftedWalkHeight p X K ω := by
  rw [stoppedWalkHeight_def, h, ENat.toNat_natCast]

/-! ### Almost-Sure Step Support, Cylinder Laws, and Finite-Horizon Decomposition -/

private theorem walkSum_eq_walkHeight_of_cylinder {Ω : Type*} {p q K : ℕ} {X : ℕ → Ω → ℤ}
    {w : JumpWalk p q K} {ω : Ω} (hω : ∀ i : Fin K, X i.1 ω = w.1 i) :
    ∀ {j : ℕ}, j ≤ K → walkSum X j ω = walkHeight w j
  | 0, _ => by simp
  | j + 1, hj => by
    have hjlt : j < K := Nat.lt_of_succ_le hj
    rw [walkSum_succ, walkHeight_succ w hjlt,
      walkSum_eq_walkHeight_of_cylinder hω (le_of_lt hjlt), hω ⟨j, hjlt⟩]

private theorem shiftedWalkHeight_eq_of_cylinder {Ω : Type*} {p q K : ℕ} {X : ℕ → Ω → ℤ}
    {w : JumpWalk p q K} {ω : Ω} (hω : ∀ i : Fin K, X i.1 ω = w.1 i) {j : ℕ} (hj : j ≤ K) :
    shiftedWalkHeight p X j ω = (p : ℤ) + walkHeight w j := by
  rw [shiftedWalkHeight_def, walkSum_eq_walkHeight_of_cylinder hω hj]

/-- Almost-sure binary step support: if `Pr(X_i = p) = θ` and `Pr(X_i = -q) = 1 - θ` for positive
`p, q`, then `X_i` takes values in `{p, -q}` outside a `P`-null event. -/
theorem measure_ne_jump_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hX_meas : ∀ i, Measurable (X i)) (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) (i : ℕ) :
    P {ω | X i ω ≠ (p : ℤ) ∧ X i ω ≠ -(q : ℤ)} = 0 := by
  let A : Set Ω := {ω | X i ω = (p : ℤ)}
  let B : Set Ω := {ω | X i ω = -(q : ℤ)}
  have hA : MeasurableSet A := hX_meas i (measurableSet_singleton _)
  have hB : MeasurableSet B := hX_meas i (measurableSet_singleton _)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    change X i ω = (p : ℤ) at h1; change X i ω = -(q : ℤ) at h2; omega
  have hunion : P.real (A ∪ B) = 1 := by rw [measureReal_union hdisj hB, hX_up i, hX_down i]; ring
  have hsum := measureReal_add_measureReal_compl (μ := P) (hA.union hB)
  rw [hunion, probReal_univ] at hsum
  have heq : {ω | X i ω ≠ (p : ℤ) ∧ X i ω ≠ -(q : ℤ)} = (A ∪ B)ᶜ := by ext ω; simp [A, B]
  rw [heq, ← measureReal_eq_zero_iff]; linarith

/-- Cylinder probability of a deterministic `+p`/`-q` walk `w` of length `K`: by independence of
the increments `X_i`, `Pr(X_0 = w_0, ..., X_{K-1} = w_{K-1}) = θ ^ upSteps(w) * (1 - θ) ^
downSteps(w)`. -/
theorem prob_cylinder_jumpWalk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p q K : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hX_indep : iIndepFun X P) (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) (w : JumpWalk p q K) :
    P.real {ω | ∀ i : Fin K, X i.1 ω = w.1 i} = θ ^ upSteps w * (1 - θ) ^ downSteps w := by
  let E : ℕ → Set Ω := fun m ↦ if hm : m < K then {ω | X m ω = w.1 ⟨m, hm⟩} else Set.univ
  have hcyl : {ω | ∀ i : Fin K, X i.1 ω = w.1 i} = ⋂ m ∈ Finset.range K, E m := by
    ext ω; simp only [Set.mem_ofPred, Set.mem_iInter, Finset.mem_range, E]
    exact ⟨fun h m hm ↦ by simp [hm, h ⟨m, hm⟩], fun h ⟨m, hm⟩ ↦ by simpa [hm] using h m hm⟩
  have hcomap : ∀ m ∈ Finset.range K,
      MeasurableSet[MeasurableSpace.comap (X m) inferInstance] (E m) := fun m hm ↦ by
    have hlt : m < K := Finset.mem_range.mp hm
    exact ⟨{w.1 ⟨m, hlt⟩}, measurableSet_singleton _, by ext ω; simp [E, hlt]⟩
  have hprod : P.real {ω | ∀ i : Fin K, X i.1 ω = w.1 i} =
      ∏ i : Fin K, P.real {ω | X i.1 ω = w.1 i} := by
    rw [hcyl, Measure.real, hX_indep.meas_biInter hcomap, ENNReal.toReal_prod,
      ← Fin.prod_univ_eq_prod_range (fun m ↦ (P (E m)).toReal) K]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [E, i.2, Measure.real]
  rw [hprod]
  let U : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ w.1 i = (p : ℤ)
  let D : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ w.1 i = -(q : ℤ)
  have hdisj : Disjoint U D := Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
  have hunion : U ∪ D = Finset.univ := by
    ext i; simp only [U, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ w.2 i⟩
  rw [← hunion, Finset.prod_union hdisj,
    Finset.prod_congr (s₁ := U) rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, hX_up i.1],
    Finset.prod_congr (s₁ := D) rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, hX_down i.1],
    Finset.prod_const, Finset.prod_const, upSteps_def, downSteps_def]

private theorem measurableSet_cylinder {Ω : Type*} [MeasurableSpace Ω] {p q K : ℕ}
    {X : ℕ → Ω → ℤ} (hX_meas : ∀ i, Measurable (X i)) (w : JumpWalk p q K) :
    MeasurableSet {ω | ∀ i : Fin K, X i.1 ω = w.1 i} := by
  have heq : {ω | ∀ i : Fin K, X i.1 ω = w.1 i} = ⋂ i : Fin K, X i.1 ⁻¹' {w.1 i} := by ext ω; simp
  rw [heq]; exact MeasurableSet.iInter fun i ↦ hX_meas i.1 (measurableSet_singleton _)

private theorem prob_event_eq_sum_jumpWalk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q K : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ)
    (A : Set Ω) (Q : JumpWalk p q K → Prop) [DecidablePred Q]
    (hAQ : ∀ (w : JumpWalk p q K) (ω : Ω), (∀ i : Fin K, X i.1 ω = w.1 i) → (ω ∈ A ↔ Q w)) :
    P.real A = ∑ w ∈ Finset.univ.filter Q, θ ^ upSteps w * (1 - θ) ^ downSteps w := by
  let cyl : JumpWalk p q K → Set Ω := fun w ↦ {ω | ∀ i : Fin K, X i.1 ω = w.1 i}
  let U : Set Ω := ⋃ w ∈ Finset.univ.filter Q, cyl w
  have hae : A =ᵐ[P] U := by
    let Bad : Set Ω := ⋃ m ∈ Finset.range K, {ω | X m ω ≠ (p : ℤ) ∧ X m ω ≠ -(q : ℤ)}
    have hBad : P Bad = 0 :=
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun m _ ↦
        measure_ne_jump_eq_zero P hp hq hX_meas hX_up hX_down m
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun ω hne ↦ ?_) hBad
    by_contra hgood
    have hsupp : ∀ i : Fin K, X i.1 ω = (p : ℤ) ∨ X i.1 ω = -(q : ℤ) := fun i ↦ by
      by_contra hnot
      exact hgood (Set.mem_biUnion (Finset.mem_range.mpr i.2) (not_or.mp hnot))
    let w₀ : JumpWalk p q K := ⟨fun i ↦ X i.1 ω, hsupp⟩
    have hiff : ω ∈ A ↔ ω ∈ U := by
      rw [hAQ w₀ ω fun _ ↦ rfl]
      simp only [U, cyl, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hQ ↦ ⟨w₀, hQ, fun _ ↦ rfl⟩, fun ⟨w, hQ, hω⟩ ↦ by
        have hw : w = w₀ := JumpWalk.ext fun i ↦ (hω i).symm; rwa [← hw]⟩
    exact hne hiff
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter Q)) cyl :=
    fun w₁ _ w₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne (JumpWalk.ext fun i ↦ (h1 i).symm.trans (h2 i))
  rw [measureReal_congr hae,
    measureReal_biUnion_finset hdisj fun w _ ↦ measurableSet_cylinder hX_meas w]
  exact Finset.sum_congr rfl fun w _ ↦ prob_cylinder_jumpWalk P hp hq hX_indep hX_up hX_down w

private theorem prob_event_eq_card_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q K u d : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ)
    (A : Set Ω) (Q : JumpWalk p q K → Prop) [DecidablePred Q]
    (hAQ : ∀ (w : JumpWalk p q K) (ω : Ω), (∀ i : Fin K, X i.1 ω = w.1 i) → (ω ∈ A ↔ Q w))
    (hsteps : ∀ w : JumpWalk p q K, Q w → upSteps w = u ∧ downSteps w = d) :
    P.real A = (Fintype.card { w : JumpWalk p q K // Q w } : ℝ) * θ ^ u * (1 - θ) ^ d := by
  rw [prob_event_eq_sum_jumpWalk P hp hq hX_meas hX_indep hX_up hX_down A Q hAQ]
  have hsum : ∑ w ∈ Finset.univ.filter Q, θ ^ upSteps w * (1 - θ) ^ downSteps w =
      ∑ _ ∈ Finset.univ.filter Q, θ ^ u * (1 - θ) ^ d :=
    Finset.sum_congr rfl fun w hw ↦ by
      obtain ⟨hu, hd⟩ := hsteps w (Finset.mem_filter.mp hw).2; rw [hu, hd]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, mul_assoc]

/-! ### Excursion, Return, and Conditional Excursion Probabilities -/

/-- Weak excursion probability: for every size `n ≥ 0`,
`Pr{S_{(p+q)n} = 0, S_j ≥ 0 (0 ≤ j ≤ (p+q)n)} = E_n^{(p, q)} θ^{qn} (1 - θ)^{pn}`. -/
theorem prob_weakExcursion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) (n : ℕ) :
    P.real {ω | walkSum X ((p + q) * n) ω = 0 ∧ ∀ j ≤ (p + q) * n, 0 ≤ walkSum X j ω} =
      (weakExcursionCount p q n : ℝ) * θ ^ (q * n) * (1 - θ) ^ (p * n) := by
  rw [weakExcursionCount_def]
  refine prob_event_eq_card_mul P hp hq hX_meas hX_indep hX_up hX_down _ IsWeakExcursion
    (fun w ω hω ↦ ?_) (fun w hw ↦ ?_)
  · rw [isWeakExcursion_iff]
    exact and_congr (by rw [walkSum_eq_walkHeight_of_cylinder hω le_rfl])
      (forall₂_congr fun j hj ↦ by rw [walkSum_eq_walkHeight_of_cylinder hω hj])
  · exact (isReturningWalk_iff_stepCounts hp hq w).mp
      (isReturningWalk_iff.mpr (isWeakExcursion_iff.mp hw).1)

/-- Strict excursion probability: for every size `n ≥ 1`,
`Pr{S_{(p+q)n} = 0, S_j > 0 (1 ≤ j < (p+q)n)} = T_n^{(p, q)} θ^{qn} (1 - θ)^{pn}`. -/
theorem prob_strictExcursion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q n : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hn : 1 ≤ n) (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) :
    P.real {ω | walkSum X ((p + q) * n) ω = 0 ∧
        ∀ j, 1 ≤ j → j < (p + q) * n → 0 < walkSum X j ω} =
      (strictExcursionCount p q n : ℝ) * θ ^ (q * n) * (1 - θ) ^ (p * n) := by
  rw [strictExcursionCount_def]
  refine prob_event_eq_card_mul P hp hq hX_meas hX_indep hX_up hX_down _ IsStrictExcursion
    (fun w ω hω ↦ ?_) (fun w hw ↦ ?_)
  · have hpos : 0 < (p + q) * n := by nlinarith
    rw [isStrictExcursion_iff, and_iff_right hpos]
    exact and_congr (by rw [walkSum_eq_walkHeight_of_cylinder hω le_rfl])
      (forall₂_congr fun j _ ↦ imp_congr_right fun hjlt ↦ by
        rw [walkSum_eq_walkHeight_of_cylinder hω (le_of_lt hjlt)])
  · exact (isReturningWalk_iff_stepCounts hp hq w).mp
      (isReturningWalk_iff.mpr (isStrictExcursion_iff.mp hw).2.1)

/-- Unconditioned return-to-zero probability at step `(p + q) * n`:
`Pr{S_{(p+q)n} = 0} = ((p + q) * n).choose (q * n) * θ^{qn} * (1 - θ)^{pn}`. -/
theorem prob_return_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) (n : ℕ) :
    P.real {ω | walkSum X ((p + q) * n) ω = 0} =
      (((p + q) * n).choose (q * n) : ℝ) * θ ^ (q * n) * (1 - θ) ^ (p * n) := by
  rw [← card_returningWalk_eq_choose hp hq]
  refine prob_event_eq_card_mul P hp hq hX_meas hX_indep hX_up hX_down _ IsReturningWalk
    (fun w ω hω ↦ ?_) (fun w hw ↦ (isReturningWalk_iff_stepCounts hp hq w).mp hw)
  simp only [Set.mem_ofPred, isReturningWalk_iff, walkSum_eq_walkHeight_of_cylinder hω le_rfl]

/-- For `0 < θ < 1`, the return-to-zero event `{S_{(p+q)n} = 0}` has strictly positive
probability. -/
theorem prob_return_zero_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) (n : ℕ) :
    0 < P.real {ω | walkSum X ((p + q) * n) ω = 0} := by
  rw [prob_return_zero P hp hq hX_meas hX_indep hX_up hX_down n]
  have hchoose : 0 < (((p + q) * n).choose (q * n) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith))
  have h1m : 0 < 1 - θ := sub_pos.mpr hθ1
  positivity

private theorem cond_measureReal_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {R B : Set Ω} (hR : MeasurableSet R) :
    (P[|R]).real B = P.real (R ∩ B) / P.real R := by
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply, measureReal_restrict_apply' hR,
    Set.inter_comm, ENNReal.toReal_inv]
  simp only [Measure.real, div_eq_inv_mul]

/-- Conditional probability of a weak excursion given return to zero at step `(p + q) * n`:
`P[∀ j ≤ (p+q)n, 0 ≤ S_j | S_{(p+q)n} = 0] = E_n^{(p, q)} / ((p+q)n).choose (qn)`, independent of
`θ ∈ (0, 1)`. -/
theorem condProb_weakExcursion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) (n : ℕ) :
    (P[|{ω | walkSum X ((p + q) * n) ω = 0}]).real {ω | ∀ j ≤ (p + q) * n, 0 ≤ walkSum X j ω} =
      (weakExcursionCount p q n : ℝ) / (((p + q) * n).choose (q * n) : ℝ) := by
  have hR : MeasurableSet {ω | walkSum X ((p + q) * n) ω = 0} :=
    measurable_walkSum hX_meas ((p + q) * n) (measurableSet_singleton 0)
  rw [cond_measureReal_apply P hR]
  change P.real {ω | walkSum X ((p + q) * n) ω = 0 ∧ ∀ j ≤ (p + q) * n, 0 ≤ walkSum X j ω} / _ = _
  rw [prob_weakExcursion P hp hq hX_meas hX_indep hX_up hX_down n,
    prob_return_zero P hp hq hX_meas hX_indep hX_up hX_down n, mul_assoc, mul_assoc]
  exact mul_div_mul_right _ _
    (mul_ne_zero (pow_ne_zero _ hθ0.ne') (pow_ne_zero _ (sub_pos.mpr hθ1).ne'))

/-- Conditional probability of a strict excursion given return to zero at step `(p + q) * n` for
`n ≥ 1`: `P[∀ 1 ≤ j < (p+q)n, 0 < S_j | S_{(p+q)n} = 0] = T_n^{(p, q)} / ((p+q)n).choose (qn)`,
independent of `θ ∈ (0, 1)`. -/
theorem condProb_strictExcursion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q n : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hn : 1 ≤ n) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) :
    (P[|{ω | walkSum X ((p + q) * n) ω = 0}]).real
        {ω | ∀ j, 1 ≤ j → j < (p + q) * n → 0 < walkSum X j ω} =
      (strictExcursionCount p q n : ℝ) / (((p + q) * n).choose (q * n) : ℝ) := by
  have hR : MeasurableSet {ω | walkSum X ((p + q) * n) ω = 0} :=
    measurable_walkSum hX_meas ((p + q) * n) (measurableSet_singleton 0)
  rw [cond_measureReal_apply P hR]
  change P.real {ω | walkSum X ((p + q) * n) ω = 0 ∧
    ∀ j, 1 ≤ j → j < (p + q) * n → 0 < walkSum X j ω} / _ = _
  rw [prob_strictExcursion P hp hq hn hX_meas hX_indep hX_up hX_down,
    prob_return_zero P hp hq hX_meas hX_indep hX_up hX_down n, mul_assoc, mul_assoc]
  exact mul_div_mul_right _ _
    (mul_ne_zero (pow_ne_zero _ hθ0.ne') (pow_ne_zero _ (sub_pos.mpr hθ1).ne'))

/-! ### First-Entry Probabilities, Ruin at Zero, and Terminal-Height Decomposition -/

/-- At terminal height `0` (`s = 0`) and step `K = (p + q) * n - 1` (`n ≥ 1`), the first-entry walk
count `N_{(p+q)n - 1, 0}` equals the strict excursion count `T_n^{(p, q)}`. -/
theorem firstEntryCount_zero_eq_strictExcursionCount {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hn : 1 ≤ n) :
    firstEntryCount p q ((p + q) * n - 1) 0 = strictExcursionCount p q n := by
  have h2le : 2 ≤ (p + q) * n := by nlinarith
  rw [firstEntryCount_eq_posMeanderCount hp hq (by omega) hq, Nat.sub_zero,
    strictExcursionCount_eq_posMeanderCount hp hq hn]

/-- Every first-entry walk from positive height `p` lands at `-s` with `s < q`; for `q ≤ s`,
`firstEntryCount p q K s = 0`. -/
theorem firstEntryCount_eq_zero_of_ge {p q K s : ℕ} (hs : q ≤ s) :
    firstEntryCount p q K s = 0 := by
  rw [firstEntryCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨w, hK, hwpos, hwend⟩ ↦ ?_⟩
  have hlt : K - 1 < K := by omega
  have hprev := hwpos (K - 1) hlt
  have hsucc := walkHeight_succ w hlt
  rw [show K - 1 + 1 = K by omega] at hsucc
  rcases w.2 ⟨K - 1, hlt⟩ with hstep | hstep <;> rw [hstep] at hsucc <;> omega

private def IsFirstEntryWalk (p K s : ℕ) {q : ℕ} (w : JumpWalk p q K) : Prop :=
  0 < K ∧ (∀ j < K, 0 < (p : ℤ) + walkHeight w j) ∧ (p : ℤ) + walkHeight w K = -(s : ℤ)

private instance instDecidablePredIsFirstEntryWalk (p q K s : ℕ) :
    DecidablePred (@IsFirstEntryWalk p K s q) := fun w ↦
  decidable_of_iff
    (0 < K ∧ (∀ j : Fin K, 0 < (p : ℤ) + walkHeight w j.1) ∧ (p : ℤ) + walkHeight w K = -(s : ℤ))
    (and_congr_right' (and_congr_left' ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j.1 j.2⟩))

private theorem mem_firstEntry_event_iff_cylinder {Ω : Type*} {p q K s : ℕ} (hp : 0 < p)
    {X : ℕ → Ω → ℤ} (w : JumpWalk p q K) (ω : Ω) (hω : ∀ i : Fin K, X i.1 ω = w.1 i) :
    (firstEntryTime p X ω = (K : ℕ∞) ∧ stoppedWalkHeight p X ω = -(s : ℤ)) ↔
      IsFirstEntryWalk p K s w := by
  dsimp [IsFirstEntryWalk]
  refine ⟨fun ⟨hτ, hstop⟩ ↦ ?_, fun ⟨hK, hpos, hend⟩ ↦ ?_⟩
  · rw [stoppedWalkHeight_of_firstEntryTime_eq_coe hτ,
      shiftedWalkHeight_eq_of_cylinder hω le_rfl] at hstop
    obtain ⟨h1, _, hpos⟩ := firstEntryTime_eq_coe_iff.mp hτ
    refine ⟨by omega, fun j hj ↦ ?_, hstop⟩
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp; omega
    · have hj' := hpos j hjpos hj; rwa [shiftedWalkHeight_eq_of_cylinder hω (le_of_lt hj)] at hj'
  · have hτ : firstEntryTime p X ω = (K : ℕ∞) := firstEntryTime_eq_coe_iff.mpr ⟨by omega,
      by rw [shiftedWalkHeight_eq_of_cylinder hω le_rfl, hend]; omega,
      fun j _ hjlt ↦ by rw [shiftedWalkHeight_eq_of_cylinder hω (le_of_lt hjlt)]; exact hpos j hjlt⟩
    exact ⟨hτ, by rw [stoppedWalkHeight_of_firstEntryTime_eq_coe hτ,
      shiftedWalkHeight_eq_of_cylinder hω le_rfl, hend]⟩

/-- First-entry probability at step `K` and terminal height `-s` when `(p + q) * u = q * K - p - s`:
`Pr_p{τ = K, Y_τ = -s} = N_{K, s} θ^u (1 - θ)^{K - u}`. -/
theorem prob_firstEntry_neg_of_step_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q K s u : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hstep : ((p + q : ℕ) : ℤ) * (u : ℤ) = (q : ℤ) * (K : ℤ) - (p : ℤ) - (s : ℤ))
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) :
    P.real {ω | firstEntryTime p X ω = (K : ℕ∞) ∧ stoppedWalkHeight p X ω = -(s : ℤ)} =
      (firstEntryCount p q K s : ℝ) * θ ^ u * (1 - θ) ^ (K - u) := by
  rw [firstEntryCount_def]
  refine prob_event_eq_card_mul P hp hq hX_meas hX_indep hX_up hX_down _
    (IsFirstEntryWalk p K s) (mem_firstEntry_event_iff_cylinder hp) (fun w hw ↦ ?_)
  have heq := (firstEntry_upSteps_eq hp hq w hw.2.2).trans hstep.symm
  have hu : upSteps w = u := Nat.cast_inj.mp (mul_left_cancel₀ (by positivity) heq)
  have hsum := upSteps_add_downSteps hp hq w
  exact ⟨hu, by omega⟩

/-- If no integer `u ≤ K` satisfies `(p + q) * u = q * K - p - s`, the first-entry event
`{τ = K, Y_τ = -s}` has probability zero. -/
theorem prob_firstEntry_neg_eq_zero_of_not_exists {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q K s : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hnot : ¬ ∃ u ≤ K, ((p + q : ℕ) : ℤ) * (u : ℤ) = (q : ℤ) * (K : ℤ) - (p : ℤ) - (s : ℤ))
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) :
    P.real {ω | firstEntryTime p X ω = (K : ℕ∞) ∧ stoppedWalkHeight p X ω = -(s : ℤ)} = 0 := by
  rw [prob_event_eq_sum_jumpWalk P hp hq hX_meas hX_indep hX_up hX_down _
    (IsFirstEntryWalk p K s) (mem_firstEntry_event_iff_cylinder hp)]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hw' := (Finset.mem_filter.mp hw).2
  have hsum := upSteps_add_downSteps hp hq w
  exact absurd ⟨upSteps w, by omega, firstEntry_upSteps_eq hp hq w hw'.2.2⟩ hnot

/-- Unconditional first-entry probability formula with `u = ((q * K - p - s) / (p + q)).toNat`:
`Pr_p{τ = K, Y_τ = -s} = N_{K, s} θ^u (1 - θ)^{K - u}` (vanishing via `N_{K, s} = 0` whenever
`(q * K - p - s) / (p + q)` is not an integer in `[0, K]`). -/
theorem prob_firstEntry_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q K s : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) :
    let u := (((q : ℤ) * (K : ℤ) - (p : ℤ) - (s : ℤ)) / ((p + q : ℕ) : ℤ)).toNat
    P.real {ω | firstEntryTime p X ω = (K : ℕ∞) ∧ stoppedWalkHeight p X ω = -(s : ℤ)} =
      (firstEntryCount p q K s : ℝ) * θ ^ u * (1 - θ) ^ (K - u) := by
  dsimp only
  by_cases hex : ∃ u₀ ≤ K, ((p + q : ℕ) : ℤ) * (u₀ : ℤ) = (q : ℤ) * (K : ℤ) - (p : ℤ) - (s : ℤ)
  · obtain ⟨u₀, _, hstep⟩ := hex
    have hdiv : (((q : ℤ) * (K : ℤ) - (p : ℤ) - (s : ℤ)) / ((p + q : ℕ) : ℤ)).toNat = u₀ := by
      rw [← hstep, Int.mul_ediv_cancel_left _ (by positivity), Int.toNat_natCast]
    rw [hdiv]; exact prob_firstEntry_neg_of_step_eq P hp hq hstep hX_meas hX_indep hX_up hX_down
  · rw [prob_firstEntry_neg_eq_zero_of_not_exists P hp hq hex hX_meas hX_indep hX_up hX_down,
      firstEntryCount_eq_zero_of_not_exists hp hq hex]; simp

/-- First-entry probability at height zero (`s = 0`, `K = (p + q) * n - 1`, `n ≥ 1`):
`Pr_p{τ = (p+q)n - 1, Y_τ = 0} = T_n^{(p, q)} θ^{qn - 1} (1 - θ)^{pn}`. -/
theorem prob_firstEntry_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q n : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hn : 1 ≤ n) (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) :
    P.real {ω | firstEntryTime p X ω = (((p + q) * n - 1 : ℕ) : ℕ∞) ∧
        stoppedWalkHeight p X ω = 0} =
      (strictExcursionCount p q n : ℝ) * θ ^ (q * n - 1) * (1 - θ) ^ (p * n) := by
  have hqn : 1 ≤ q * n := Nat.mul_pos hq hn
  have hlen : 1 ≤ (p + q) * n := by nlinarith
  have hstep : ((p + q : ℕ) : ℤ) * ((q * n - 1 : ℕ) : ℤ) =
      (q : ℤ) * (((p + q) * n - 1 : ℕ) : ℤ) - (p : ℤ) - ((0 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hqn, Nat.cast_sub hlen]; push_cast; ring
  have hsub : (p + q) * n - 1 - (q * n - 1) = p * n := by
    have : (p + q) * n = p * n + q * n := Nat.add_mul p q n; omega
  have h := prob_firstEntry_neg_of_step_eq P hp hq hstep hX_meas hX_indep hX_up hX_down
  rwa [Nat.cast_zero, neg_zero, firstEntryCount_zero_eq_strictExcursionCount hp hq hn, hsub] at h

private theorem measurableSet_firstEntryTime_eq_coe {Ω : Type*} [MeasurableSpace Ω] (p : ℕ)
    {X : ℕ → Ω → ℤ} (hX_meas : ∀ i, Measurable (X i)) (K : ℕ) :
    MeasurableSet {ω | firstEntryTime p X ω = (K : ℕ∞)} := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hemp : {ω | firstEntryTime p X ω = ((0 : ℕ) : ℕ∞)} = ∅ := by ext ω; simp
    rw [hemp]; exact MeasurableSet.empty
  · have heq : {ω | firstEntryTime p X ω = (K : ℕ∞)} =
        (shiftedWalkHeight p X K ⁻¹' {z : ℤ | z ≤ 0}) ∩
          ⋂ j : Fin K, if 1 ≤ j.1 then shiftedWalkHeight p X j.1 ⁻¹' {z : ℤ | 0 < z}
            else Set.univ := by
      ext ω
      simp only [firstEntryTime_eq_coe_iff, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_iInter]
      exact ⟨fun ⟨_, hle, hpos⟩ ↦
        ⟨hle, fun j ↦ by split_ifs with hj1 <;> [exact hpos j.1 hj1 j.2; trivial]⟩,
        fun ⟨hle, hpos⟩ ↦ ⟨hK, hle, fun j hj1 hjlt ↦ by simpa [hj1] using hpos ⟨j, hjlt⟩⟩⟩
    rw [heq]
    refine (measurable_shiftedWalkHeight p hX_meas K trivial).inter
      (MeasurableSet.iInter fun j ↦ ?_)
    split_ifs
    · exact measurable_shiftedWalkHeight p hX_meas j.1 trivial
    · exact MeasurableSet.univ

/-- Decomposition of the first-entry time distribution over terminal heights `0, -1, ..., -(q - 1)`:
`Pr_p{τ = K} = ∑_{s = 0}^{q - 1} Pr_p{τ = K, Y_τ = -s}`. -/
theorem prob_firstEntryTime_eq_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q : ℕ} {θ : ℝ} {X : ℕ → Ω → ℤ} (hp : 0 < p) (hq : 0 < q)
    (hX_meas : ∀ i, Measurable (X i)) (hX_up : ∀ i, P.real {ω | X i ω = (p : ℤ)} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -(q : ℤ)} = 1 - θ) (K : ℕ) :
    P.real {ω | firstEntryTime p X ω = (K : ℕ∞)} =
      ∑ s ∈ Finset.range q,
        P.real {ω | firstEntryTime p X ω = (K : ℕ∞) ∧ stoppedWalkHeight p X ω = -(s : ℤ)} := by
  let E : ℕ → Set Ω := fun s ↦
    {ω | firstEntryTime p X ω = (K : ℕ∞) ∧ stoppedWalkHeight p X ω = -(s : ℤ)}
  have hE_meas : ∀ s ∈ Finset.range q, MeasurableSet (E s) := fun s _ ↦ by
    have heq : E s = {ω | firstEntryTime p X ω = (K : ℕ∞)} ∩
        shiftedWalkHeight p X K ⁻¹' {-(s : ℤ)} := by
      ext ω; simp only [E, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨hτ, hs⟩ ↦ ⟨hτ, by rwa [stoppedWalkHeight_of_firstEntryTime_eq_coe hτ] at hs⟩,
        fun ⟨hτ, hs⟩ ↦ ⟨hτ, by rwa [stoppedWalkHeight_of_firstEntryTime_eq_coe hτ]⟩⟩
    rw [heq]; exact (measurableSet_firstEntryTime_eq_coe p hX_meas K).inter
      (measurable_shiftedWalkHeight p hX_meas K (measurableSet_singleton _))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range q)) E :=
    fun s₁ _ s₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (by
      have := h1.2.symm.trans h2.2; omega)
  rw [← measureReal_biUnion_finset hdisj hE_meas]; symm
  refine measureReal_eq_measureReal_of_null_sdiff
    (fun ω hω ↦ by obtain ⟨_, _, h⟩ := Set.mem_iUnion₂.mp hω; exact h.1) ?_
  rw [measureReal_eq_zero_iff]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · convert measure_empty (μ := P); ext ω; simp
  · refine measure_mono_null (fun ω ⟨hτ, hnot⟩ ↦ ?_)
      (measure_ne_jump_eq_zero P hp hq hX_meas hX_up hX_down (K - 1))
    obtain ⟨_, hle, hpos⟩ := firstEntryTime_eq_coe_iff.mp hτ
    have hprev : 0 < shiftedWalkHeight p X (K - 1) ω := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK) with h1 | hgt
      · rw [← h1, shiftedWalkHeight_zero]; exact_mod_cast hp
      · exact hpos (K - 1) (by omega) (by omega)
    have hsucc := shiftedWalkHeight_succ p X (K - 1) ω
    rw [show K - 1 + 1 = K by omega] at hsucc
    refine ⟨fun hup ↦ by rw [hup] at hsucc; omega, fun hdn ↦ ?_⟩
    rw [hdn] at hsucc
    have hs_lt : (-shiftedWalkHeight p X K ω).toNat < q := by omega
    have hs_eq : stoppedWalkHeight p X ω = -((-shiftedWalkHeight p X K ω).toNat : ℤ) := by
      rw [stoppedWalkHeight_of_firstEntryTime_eq_coe hτ]; omega
    exact hnot (Set.mem_biUnion (Finset.mem_range.mpr hs_lt) ⟨hτ, hs_eq⟩)

/-- Concrete first-entry path counts for jumps `+4, -3` starting at height `4` at the earliest
possible time for each terminal height: `N_{2, 2} = 1`, `N_{4, 1} = 2`, and `N_{6, 0} = 5`. -/
theorem firstEntryCount_4_3_table :
    firstEntryCount 4 3 2 2 = 1 ∧ firstEntryCount 4 3 4 1 = 2 ∧ firstEntryCount 4 3 6 0 = 5 := by
  decide

/-- For jumps `+4, -3` from height `4`, `Pr_4{τ = 2, Y_τ = -2} = (1 - θ)^2` (`4 → 1 → -2`). -/
theorem prob_firstEntry_4_3_2_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {θ : ℝ} {X : ℕ → Ω → ℤ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_up : ∀ i, P.real {ω | X i ω = 4} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -3} = 1 - θ) :
    P.real {ω | firstEntryTime 4 X ω = ((2 : ℕ) : ℕ∞) ∧ stoppedWalkHeight 4 X ω = -2} =
      (1 - θ) ^ 2 := by
  have h := prob_firstEntry_neg_of_step_eq P (p := 4) (q := 3) (K := 2) (s := 2) (u := 0)
    (by decide) (by decide) (by decide) hX_meas hX_indep hX_up hX_down
  rw [firstEntryCount_4_3_table.1] at h; simpa using h

/-- For jumps `+4, -3` starting at height `4`, `Pr_4{τ = 4, Y_τ = -1} = 2 θ (1 - θ)^3`. -/
theorem prob_firstEntry_4_3_4_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {θ : ℝ} {X : ℕ → Ω → ℤ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_up : ∀ i, P.real {ω | X i ω = 4} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -3} = 1 - θ) :
    P.real {ω | firstEntryTime 4 X ω = ((4 : ℕ) : ℕ∞) ∧ stoppedWalkHeight 4 X ω = -1} =
      2 * θ * (1 - θ) ^ 3 := by
  have h := prob_firstEntry_neg_of_step_eq P (p := 4) (q := 3) (K := 4) (s := 1) (u := 1)
    (by decide) (by decide) (by decide) hX_meas hX_indep hX_up hX_down
  rw [firstEntryCount_4_3_table.2.1] at h; simpa using h

/-- For jumps `+4, -3` starting at height `4`, `Pr_4{τ = 6, Y_τ = 0} = 5 θ^2 (1 - θ)^4`. -/
theorem prob_firstEntry_4_3_6_0 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {θ : ℝ} {X : ℕ → Ω → ℤ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_up : ∀ i, P.real {ω | X i ω = 4} = θ)
    (hX_down : ∀ i, P.real {ω | X i ω = -3} = 1 - θ) :
    P.real {ω | firstEntryTime 4 X ω = ((6 : ℕ) : ℕ∞) ∧ stoppedWalkHeight 4 X ω = 0} =
      5 * θ ^ 2 * (1 - θ) ^ 4 := by
  have h := prob_firstEntry_neg_of_step_eq P (p := 4) (q := 3) (K := 6) (s := 0) (u := 2)
    (by decide) (by decide) (by decide) hX_meas hX_indep hX_up hX_down
  rw [firstEntryCount_4_3_table.2.2] at h; simpa using h

/-! ### Canonical Infinite-Product Probability Model -/

/-- Two-point step distribution `θ δ_p + (1 - θ) δ_{-q}` on `ℤ`. -/
noncomputable def jumpStepMeasure (p q : ℕ) (θ : ℝ) : Measure ℤ :=
  ENNReal.ofReal θ • Measure.dirac (p : ℤ) + ENNReal.ofReal (1 - θ) • Measure.dirac (-(q : ℤ))
/-- Definitional characterization of `jumpStepMeasure`. -/
theorem jumpStepMeasure_def (p q : ℕ) (θ : ℝ) : jumpStepMeasure p q θ =
    ENNReal.ofReal θ • Measure.dirac (p : ℤ) + ENNReal.ofReal (1 - θ) • Measure.dirac (-(q : ℤ)) :=
  by rfl
/-- For `0 ≤ θ ≤ 1`, `jumpStepMeasure p q θ` is a probability measure on `ℤ`. -/
theorem isProbabilityMeasure_jumpStepMeasure {p q : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsProbabilityMeasure (jumpStepMeasure p q θ) := by
  refine ⟨?_⟩; rw [jumpStepMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hθ0 (sub_nonneg.mpr hθ1), add_sub_cancel, ENNReal.ofReal_one]

/-- Infinite product measure `∏_{i : ℕ} jumpStepMeasure p q θ` on sample trajectories `ℕ → ℤ`. -/
noncomputable def jumpWalkMeasure (p q : ℕ) (θ : ℝ) : Measure (ℕ → ℤ) :=
  Measure.infinitePi fun _ : ℕ ↦ jumpStepMeasure p q θ
/-- Definitional characterization of `jumpWalkMeasure`. -/
theorem jumpWalkMeasure_def (p q : ℕ) (θ : ℝ) :
    jumpWalkMeasure p q θ = Measure.infinitePi fun _ : ℕ ↦ jumpStepMeasure p q θ := by rfl
/-- For `0 ≤ θ ≤ 1`, `jumpWalkMeasure p q θ` is a probability measure on `ℕ → ℤ`. -/
theorem isProbabilityMeasure_jumpWalkMeasure {p q : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsProbabilityMeasure (jumpWalkMeasure p q θ) := by
  have := isProbabilityMeasure_jumpStepMeasure (p := p) (q := q) hθ0 hθ1
  rw [jumpWalkMeasure_def]; infer_instance

/-- Canonical `i`-th increment coordinate `jumpCoord i ω = ω i` on `ℕ → ℤ`. -/
def jumpCoord (i : ℕ) (ω : ℕ → ℤ) : ℤ := ω i
/-- Definitional characterization of `jumpCoord`. -/
theorem jumpCoord_def (i : ℕ) (ω : ℕ → ℤ) : jumpCoord i ω = ω i := by rfl
/-- Coordinate evaluation simp lemma for `jumpCoord`. -/
@[simp, grind =] theorem jumpCoord_apply (i : ℕ) (ω : ℕ → ℤ) : jumpCoord i ω = ω i := by rfl

/-- Every coordinate projection `jumpCoord i` is measurable. -/
theorem measurable_jumpCoord (i : ℕ) : Measurable (jumpCoord i) := by
  rw [funext (jumpCoord_def i)]; exact measurable_pi_apply i

/-- Under `jumpWalkMeasure p q θ` (`0 ≤ θ ≤ 1`), the coordinate increments `jumpCoord` are
mutually independent. -/
theorem iIndepFun_jumpCoord {p q : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    iIndepFun jumpCoord (jumpWalkMeasure p q θ) := by
  have : IsProbabilityMeasure (jumpStepMeasure p q θ) :=
    isProbabilityMeasure_jumpStepMeasure hθ0 hθ1
  have h : jumpCoord = fun (i : ℕ) (ω : ℕ → ℤ) ↦ (id : ℤ → ℤ) (ω i) :=
    funext fun i ↦ funext (jumpCoord_def i)
  rw [jumpWalkMeasure_def, h]; exact iIndepFun_infinitePi fun _ ↦ measurable_id

private theorem prob_jumpCoord_eq_step {p q : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (i : ℕ) (c : ℤ) :
    (jumpWalkMeasure p q θ).real {ω | jumpCoord i ω = c} = (jumpStepMeasure p q θ).real {c} := by
  have : IsProbabilityMeasure (jumpStepMeasure p q θ) :=
    isProbabilityMeasure_jumpStepMeasure hθ0 hθ1
  change (jumpWalkMeasure p q θ).real (jumpCoord i ⁻¹' {c}) = _
  rw [← map_measureReal_apply (measurable_jumpCoord i) (measurableSet_singleton _),
    jumpWalkMeasure_def, funext (jumpCoord_def i), Measure.infinitePi_map_eval]

/-- Under `jumpWalkMeasure p q θ` (`0 < p`, `0 < q`, `0 ≤ θ ≤ 1`), each coordinate takes value `p`
with probability `θ`. -/
theorem prob_jumpCoord_eq_up {p q : ℕ} {θ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i : ℕ) :
    (jumpWalkMeasure p q θ).real {ω | jumpCoord i ω = (p : ℤ)} = θ := by
  rw [prob_jumpCoord_eq_step hθ0 hθ1 i, Measure.real, jumpStepMeasure_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), show (p : ℤ) ≠ -(q : ℤ) by omega,
    ENNReal.toReal_ofReal hθ0]

/-- Under `jumpWalkMeasure p q θ` (`0 < p`, `0 < q`, `0 ≤ θ ≤ 1`), each coordinate takes value `-q`
with probability `1 - θ`. -/
theorem prob_jumpCoord_eq_down {p q : ℕ} {θ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i : ℕ) :
    (jumpWalkMeasure p q θ).real {ω | jumpCoord i ω = -(q : ℤ)} = 1 - θ := by
  rw [prob_jumpCoord_eq_step hθ0 hθ1 i, Measure.real, jumpStepMeasure_def]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), show -(q : ℤ) ≠ (p : ℤ) by omega,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hθ1)]

/-- Canonical intended-domain instantiation: for any `0 < p`, `0 < q`, and `0 < θ < 1`, the
infinite-product measure `jumpWalkMeasure p q θ` and coordinate process `jumpCoord` jointly
satisfy all standing probability hypotheses and realize the weak, strict, and conditional
excursion formulas. -/
theorem jumpWalkMeasure_excursion_spec {p q n : ℕ} {θ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hn : 1 ≤ n) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IsProbabilityMeasure (jumpWalkMeasure p q θ) ∧
      iIndepFun jumpCoord (jumpWalkMeasure p q θ) ∧
      (∀ i, (jumpWalkMeasure p q θ).real {ω | jumpCoord i ω = (p : ℤ)} = θ) ∧
      (∀ i, (jumpWalkMeasure p q θ).real {ω | jumpCoord i ω = -(q : ℤ)} = 1 - θ) ∧
      (jumpWalkMeasure p q θ).real
          {ω | walkSum jumpCoord ((p + q) * n) ω = 0 ∧
            ∀ j ≤ (p + q) * n, 0 ≤ walkSum jumpCoord j ω} =
        (weakExcursionCount p q n : ℝ) * θ ^ (q * n) * (1 - θ) ^ (p * n) ∧
      (jumpWalkMeasure p q θ).real
          {ω | walkSum jumpCoord ((p + q) * n) ω = 0 ∧
            ∀ j, 1 ≤ j → j < (p + q) * n → 0 < walkSum jumpCoord j ω} =
        (strictExcursionCount p q n : ℝ) * θ ^ (q * n) * (1 - θ) ^ (p * n) ∧
      ((jumpWalkMeasure p q θ)[|{ω | walkSum jumpCoord ((p + q) * n) ω = 0}]).real
          {ω | ∀ j, 1 ≤ j → j < (p + q) * n → 0 < walkSum jumpCoord j ω} =
        (strictExcursionCount p q n : ℝ) / (((p + q) * n).choose (q * n) : ℝ) := by
  have : IsProbabilityMeasure (jumpWalkMeasure p q θ) :=
    isProbabilityMeasure_jumpWalkMeasure hθ0.le hθ1.le
  have hindep := iIndepFun_jumpCoord (p := p) (q := q) hθ0.le hθ1.le
  have hup := prob_jumpCoord_eq_up (q := q) hp hq hθ0.le hθ1.le
  have hdn := prob_jumpCoord_eq_down (p := p) hp hq hθ0.le hθ1.le
  exact ⟨inferInstance, hindep, hup, hdn,
    prob_weakExcursion _ hp hq measurable_jumpCoord hindep hup hdn n,
    prob_strictExcursion _ hp hq hn measurable_jumpCoord hindep hup hdn,
    condProb_strictExcursion _ hp hq hn hθ0 hθ1 measurable_jumpCoord hindep hup hdn⟩

end Papers.arxiv_2610_26596
