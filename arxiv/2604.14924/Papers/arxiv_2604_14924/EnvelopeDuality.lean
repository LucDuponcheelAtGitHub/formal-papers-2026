module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Liu, Alexander Schied, Zhenyu Shen,
   "Dynamic Lagrange Multipliers in a Non-concave Utility Framework", arXiv:2604.14924,
   https://arxiv.org/abs/2604.14924. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Data.EReal.Operations

/-!
# Concave Envelope and Legendre–Fenchel Duality: Basics and Concavification Gap

Formalization of the utility admissibility framework, Legendre–Fenchel conjugate `V`, concave
envelope `U^{**}`, and concavification gap `S := {x | U(x) < U^{**}(x)}`.

## Main declarations

* `effDom`, `realVal`: effective domain `{x | ⊥ < U x}` and real representative `(U x).toReal`.
* `IsAdmissibleUtility`: admissible non-concave utility functions on `[L, ∞)` or `(L, ∞)`.
* `utilityConj`, `utilityConjReal`, `concaveEnv`, `concaveEnvReal`: Legendre–Fenchel conjugate
  `V(y)` and concave envelope `U^{**}(x)`.
* `concavificationGap`, `stepGapUtility`: the open gap set `{x | U x < U^{**}(x)}`, its
  affine-envelope property, and connected-component decomposition.

## Source correspondence

* Assumption 1: `IsAdmissibleUtility`.
* Eq. (3.2): `utilityConj`, `concaveEnv`.
* Lemma 3.1: `strictMonoOn_concaveEnvReal`, `effDom_concaveEnv_eq`,
  `isOpen_concavificationGap`, `concavificationGap_component_dichotomy`,
  `affine_on_Ioo_subset_concavificationGap`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_14924

open Filter Set Topology

/-! ### 1. Effective Domain and Real Representative -/

section EffectiveDomain

/-- Effective domain of an extended-real utility function `U : ℝ → EReal`. -/
def effDom (U : ℝ → EReal) : Set ℝ := {x : ℝ | ⊥ < U x}

theorem effDom_def (U : ℝ → EReal) : effDom U = {x : ℝ | ⊥ < U x} := by rfl

@[simp, grind =]
theorem mem_effDom_iff {U : ℝ → EReal} {x : ℝ} : x ∈ effDom U ↔ ⊥ < U x := Iff.rfl

/-- Real representative of `U : ℝ → EReal`, defined by `(U x).toReal`. -/
def realVal (U : ℝ → EReal) (x : ℝ) : ℝ := (U x).toReal

theorem realVal_def (U : ℝ → EReal) (x : ℝ) : realVal U x = (U x).toReal := by rfl

@[simp]
theorem realVal_coe (f : ℝ → ℝ) (x : ℝ) :
    realVal (fun y ↦ (f y : EReal)) x = f x := by
  simp [realVal]

theorem coe_realVal_eq {U : ℝ → EReal} {x : ℝ} (hx : x ∈ effDom U) (htop : U x ≠ ⊤) :
    (realVal U x : EReal) = U x :=
  EReal.coe_toReal htop hx.ne'

theorem eq_bot_of_notMem_effDom {U : ℝ → EReal} {x : ℝ} (hx : x ∉ effDom U) : U x = ⊥ :=
  le_bot_iff.1 (not_lt.1 hx)

theorem eq_bot_iff_notMem_effDom {U : ℝ → EReal} {x : ℝ} : U x = ⊥ ↔ x ∉ effDom U := by
  simp [mem_effDom_iff, bot_lt_iff_ne_bot]

theorem mem_effDom_iff_exists_coe {U : ℝ → EReal} (htop : ∀ z, U z ≠ ⊤) {x : ℝ} :
    x ∈ effDom U ↔ ∃ r : ℝ, U x = (r : EReal) :=
  ⟨fun hx ↦ ⟨realVal U x, (coe_realVal_eq hx (htop x)).symm⟩,
    fun ⟨r, hr⟩ ↦ by simp [mem_effDom_iff, hr]⟩

end EffectiveDomain

/-! ### 2. Admissible Utility Functions -/

section AdmissibleUtility

/-- Admissibility conditions for an extended-real utility function `U : ℝ → EReal` with finite
left endpoint `L : ℝ`. -/
structure IsAdmissibleUtility (U : ℝ → EReal) (L : ℝ) : Prop where
  dom_cases : effDom U = Set.Ici L ∨ effDom U = Set.Ioi L
  ne_top : ∀ x : ℝ, U x ≠ ⊤
  exists_countable_deriv_tendsto :
    ∃ E : Set ℝ, E.Countable ∧
      (∀ x ∈ effDom U \ E, DifferentiableAt ℝ (realVal U) x) ∧
      Tendsto (deriv (realVal U)) (atTop ⊓ 𝓟 (effDom U \ E)) (𝓝 0)
  monotoneOn : MonotoneOn (realVal U) (effDom U)
  tendsto_atTop : Tendsto (realVal U) atTop atTop
  upperSemicontinuous : UpperSemicontinuous U
  exists_linear_bound : ∃ A B : ℝ, ∀ x ∈ effDom U, realVal U x < A * x + B

theorem isAdmissibleUtility_def (U : ℝ → EReal) (L : ℝ) :
    IsAdmissibleUtility U L ↔
      (effDom U = Set.Ici L ∨ effDom U = Set.Ioi L) ∧ (∀ x : ℝ, U x ≠ ⊤) ∧
      (∃ E : Set ℝ, E.Countable ∧ (∀ x ∈ effDom U \ E, DifferentiableAt ℝ (realVal U) x) ∧
        Tendsto (deriv (realVal U)) (atTop ⊓ 𝓟 (effDom U \ E)) (𝓝 0)) ∧
      MonotoneOn (realVal U) (effDom U) ∧ Tendsto (realVal U) atTop atTop ∧
      UpperSemicontinuous U ∧ (∃ A B : ℝ, ∀ x ∈ effDom U, realVal U x < A * x + B) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨a, b, c, d, e, f, g⟩ ↦ ⟨a, b, c, d, e, f, g⟩⟩

namespace IsAdmissibleUtility

variable {U : ℝ → EReal} {L : ℝ}

theorem Ioi_subset_effDom (hU : IsAdmissibleUtility U L) : Set.Ioi L ⊆ effDom U := by
  rcases hU.dom_cases with h | h
  · rw [h]; exact Set.Ioi_subset_Ici_self
  · rw [h]

theorem effDom_subset_Ici (hU : IsAdmissibleUtility U L) : effDom U ⊆ Set.Ici L := by
  rcases hU.dom_cases with h | h
  · rw [h]
  · rw [h]; exact Set.Ioi_subset_Ici_self

theorem effDom_nonempty (hU : IsAdmissibleUtility U L) : (effDom U).Nonempty :=
  ⟨L + 1, hU.Ioi_subset_effDom (by simp)⟩

theorem convex_effDom (hU : IsAdmissibleUtility U L) : Convex ℝ (effDom U) := by
  rcases hU.dom_cases with h | h <;> rw [h] <;> [exact convex_Ici L; exact convex_Ioi L]

theorem interior_effDom_eq_Ioi (hU : IsAdmissibleUtility U L) :
    interior (effDom U) = Set.Ioi L := by
  rcases hU.dom_cases with h | h <;> rw [h] <;> [exact interior_Ici; exact interior_Ioi]

theorem coe_realVal_eq (hU : IsAdmissibleUtility U L) {x : ℝ} (hx : x ∈ effDom U) :
    (realVal U x : EReal) = U x :=
  Papers.arxiv_2604_14924.coe_realVal_eq hx (hU.ne_top x)

theorem neBot_atTop_inf_sdiff_effDom (hU : IsAdmissibleUtility U L) {E : Set ℝ}
    (hE : E.Countable) : (atTop ⊓ 𝓟 (effDom U \ E)).NeBot := by
  rw [inf_principal_neBot_iff]
  intro s hs
  obtain ⟨M, hM⟩ := mem_atTop_sets.1 hs
  have hnot : ¬ (Set.Ioi (max M L)).Countable := by
    intro hc
    let φ : ℝ → ℝ := fun t ↦ max M L + if t < 0 then (1 - t)⁻¹ else t + 1
    have hstrict : StrictMono φ := fun t₁ t₂ hlt ↦ by
      simp only [φ, add_lt_add_iff_left]
      split_ifs with h1 h2 h2
      · exact inv_strictAnti₀ (by linarith) (by linarith)
      · have hlt1 : (1 - t₁)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      · linarith
      · linarith
    have hsub : Set.range φ ⊆ Set.Ioi (max M L) := by
      rintro _ ⟨t, rfl⟩
      simp only [Set.mem_Ioi, φ, lt_add_iff_pos_right]
      split_ifs with ht <;> [exact inv_pos.2 (by linarith); linarith]
    exact not_countable ((Equiv.ofInjective φ hstrict.injective).countable_iff.2
      (hc.mono hsub).to_subtype)
  have hne : (Set.Ioi (max M L) \ E).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hnot (hE.mono hemp)
  obtain ⟨x, hxI, hxE⟩ := hne
  exact ⟨x, hM x (le_of_lt (lt_of_le_of_lt (le_max_left M L) hxI)),
    hU.Ioi_subset_effDom (lt_of_le_of_lt (le_max_right M L) hxI), hxE⟩

theorem monotone (hU : IsAdmissibleUtility U L) : Monotone U := by
  intro x y hxy
  by_cases hx : x ∈ effDom U
  · have hy : y ∈ effDom U := by
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact hx
      · exact hU.Ioi_subset_effDom (lt_of_le_of_lt (hU.effDom_subset_Ici hx) hlt)
    rw [← hU.coe_realVal_eq hx, ← hU.coe_realVal_eq hy, EReal.coe_le_coe_iff]
    exact hU.monotoneOn hx hy hxy
  · rw [eq_bot_of_notMem_effDom hx]; exact bot_le

theorem tendsto_U_atTop (hU : IsAdmissibleUtility U L) : Tendsto U atTop (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro M
  filter_upwards [eventually_gt_atTop L, hU.tendsto_atTop (Ioi_mem_atTop M)] with x hxL hxM
  rw [← hU.coe_realVal_eq (hU.Ioi_subset_effDom hxL), EReal.coe_lt_coe_iff]
  exact hxM

theorem tendsto_realVal_nhdsGT_atBot_of_Ioi (hU : IsAdmissibleUtility U L)
    (hIoi : effDom U = Set.Ioi L) : Tendsto (realVal U) (𝓝[>] L) atBot := by
  rw [tendsto_atBot]
  intro M
  have hUL : U L = ⊥ := eq_bot_iff_notMem_effDom.2 (by simp [hIoi])
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hU.upperSemicontinuous.isOpen_preimage (M : EReal)) L (by simp [hUL, EReal.bot_lt_coe])
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right L hε)] with x hx
  have hxdom := hU.Ioi_subset_effDom hx.1
  have hUx := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]; linarith [hx.2])
  rw [Set.mem_preimage, Set.mem_Iio, ← hU.coe_realVal_eq hxdom, EReal.coe_lt_coe_iff] at hUx
  exact hUx.le

theorem continuousWithinAt_realVal_left_of_Ici (hU : IsAdmissibleUtility U L)
    (hIci : effDom U = Set.Ici L) : ContinuousWithinAt (realVal U) (effDom U) L := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hL : L ∈ effDom U := by simp [hIci]
  have hmem : L ∈ U ⁻¹' Set.Iio ((realVal U L + ε : ℝ) : EReal) := by
    rw [Set.mem_preimage, Set.mem_Iio, ← hU.coe_realVal_eq hL, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (hU.upperSemicontinuous.isOpen_preimage _) L hmem
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  have hmono := hU.monotoneOn hL hx (hU.effDom_subset_Ici hx)
  have hxlt := hball hdist
  rw [Set.mem_preimage, Set.mem_Iio, ← hU.coe_realVal_eq hx, EReal.coe_lt_coe_iff] at hxlt
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hmono)]
  linarith

end IsAdmissibleUtility

end AdmissibleUtility

/-! ### 3. Legendre–Fenchel Conjugate and Concave Envelope -/

section ConjugateAndEnvelope

/-- Legendre–Fenchel conjugate `V(y) := sup_{x ∈ dom U} { U(x) - x * y }`. -/
def utilityConj (U : ℝ → EReal) (y : ℝ) : EReal :=
  ⨆ x ∈ effDom U, (U x - ((x * y : ℝ) : EReal))

theorem utilityConj_def (U : ℝ → EReal) (y : ℝ) :
    utilityConj U y = ⨆ x ∈ effDom U, (U x - ((x * y : ℝ) : EReal)) := by rfl

theorem sub_le_utilityConj {U : ℝ → EReal} {x : ℝ} (hx : x ∈ effDom U) (y : ℝ) :
    U x - ((x * y : ℝ) : EReal) ≤ utilityConj U y :=
  le_biSup (fun z ↦ U z - ((z * y : ℝ) : EReal)) hx

theorem utilityConj_le_iff {U : ℝ → EReal} {y : ℝ} {a : EReal} :
    utilityConj U y ≤ a ↔ ∀ x ∈ effDom U, U x - ((x * y : ℝ) : EReal) ≤ a := by
  simp only [utilityConj_def, iSup_le_iff]

/-- Real representative of `utilityConj U y`. -/
def utilityConjReal (U : ℝ → EReal) (y : ℝ) : ℝ := (utilityConj U y).toReal

theorem utilityConjReal_def (U : ℝ → EReal) (y : ℝ) :
    utilityConjReal U y = (utilityConj U y).toReal := by rfl

/-- Concave envelope `U^{**}(x) := inf_{y > 0} { V(y) + x * y }`. -/
def concaveEnv (U : ℝ → EReal) (x : ℝ) : EReal :=
  ⨅ y ∈ Set.Ioi (0 : ℝ), (utilityConj U y + ((x * y : ℝ) : EReal))

theorem concaveEnv_def (U : ℝ → EReal) (x : ℝ) :
    concaveEnv U x = ⨅ y ∈ Set.Ioi (0 : ℝ), (utilityConj U y + ((x * y : ℝ) : EReal)) := by rfl

/-- Real representative of `concaveEnv U x`. -/
def concaveEnvReal (U : ℝ → EReal) (x : ℝ) : ℝ := (concaveEnv U x).toReal

theorem concaveEnvReal_def (U : ℝ → EReal) (x : ℝ) :
    concaveEnvReal U x = (concaveEnv U x).toReal := by rfl

theorem le_concaveEnv (U : ℝ → EReal) (x : ℝ) : U x ≤ concaveEnv U x := by
  by_cases hx : x ∈ effDom U
  · refine le_iInf fun y ↦ le_iInf fun _ ↦ ?_
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))).1 (sub_le_utilityConj hx y)
  · rw [eq_bot_of_notMem_effDom hx]; exact bot_le

section EnvelopeProps

variable {U : ℝ → EReal} {L : ℝ}

theorem utilityConj_ne_bot (hU : IsAdmissibleUtility U L) (y : ℝ) : utilityConj U y ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hU.effDom_nonempty
  have hle := sub_le_utilityConj hx₀ y
  rw [← hU.coe_realVal_eq hx₀, ← EReal.coe_sub] at hle
  exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle)

theorem utilityConj_lt_top_of_ge (hU : IsAdmissibleUtility U L) {A B y : ℝ}
    (hAB : ∀ x ∈ effDom U, realVal U x < A * x + B) (hy : A ≤ y) :
    utilityConj U y ≤ (((A - y) * L + B : ℝ) : EReal) := by
  rw [utilityConj_le_iff]
  intro x hx
  rw [← hU.coe_realVal_eq hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hmul := mul_le_mul_of_nonpos_left (hU.effDom_subset_Ici hx) (sub_nonpos.2 hy)
  linarith [hAB x hx]

theorem convex_epigraph_utilityConj (hU : IsAdmissibleUtility U L) :
    Convex ℝ {p : ℝ × ℝ | utilityConj U p.1 ≤ (p.2 : EReal)} := by
  rw [convex_iff_forall_pos]
  rintro ⟨y₁, r₁⟩ hr₁ ⟨y₂, r₂⟩ hr₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hr₁ hr₂ ⊢
  rw [utilityConj_le_iff] at hr₁ hr₂ ⊢
  intro x hx
  have h1 := hr₁ x hx; have h2 := hr₂ x hx
  rw [← hU.coe_realVal_eq hx, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1 h2 ⊢
  have hcomb : realVal U x = a * realVal U x + b * realVal U x := by
    linear_combination -realVal U x * hab
  nlinarith

theorem lowerSemicontinuous_utilityConj (hU : IsAdmissibleUtility U L) :
    LowerSemicontinuous (utilityConj U) := by
  refine lowerSemicontinuous_biSup fun x hx ↦ ?_
  have hfun : (fun y : ℝ ↦ U x - ((x * y : ℝ) : EReal)) =
      fun y ↦ ((realVal U x - x * y : ℝ) : EReal) := by
    ext y; rw [← hU.coe_realVal_eq hx, ← EReal.coe_sub]
  rw [hfun]
  exact (continuous_coe_real_ereal.comp
    (continuous_const.sub (continuous_const.mul continuous_id))).lowerSemicontinuous

theorem concaveEnv_ne_top (hU : IsAdmissibleUtility U L) (x : ℝ) : concaveEnv U x ≠ ⊤ := by
  obtain ⟨A, B, hAB⟩ := hU.exists_linear_bound
  have hy0 : (0 : ℝ) < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _)
    ((biInf_le (fun z ↦ utilityConj U z + ((x * z : ℝ) : EReal)) (Set.mem_Ioi.2 hy0)).trans
      ((add_le_add (utilityConj_lt_top_of_ge hU hAB (le_max_left A 1)) le_rfl).trans_eq
        (by norm_cast)))

theorem concaveEnv_eq_bot_of_lt (hU : IsAdmissibleUtility U L) {x : ℝ} (hx : x < L) :
    concaveEnv U x = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro M
  obtain ⟨A, B, hAB⟩ := hU.exists_linear_bound
  let y : ℝ := max (max A 1) ((A * L + B - (M - 1)) / (L - x) + 1)
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one ((le_max_right A 1).trans (le_max_left _ _))
  have hyM : (A * L + B - (M - 1)) / (L - x) < y := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hyA : A ≤ y := (le_max_left A 1).trans (le_max_left _ _)
  have hV := utilityConj_lt_top_of_ge hU hAB hyA
  have hmul : A * L + B - (M - 1) < (L - x) * y := by
    simpa [mul_comm] using (div_lt_iff₀ (sub_pos.2 hx)).1 hyM
  exact lt_of_le_of_lt ((biInf_le (fun z ↦ utilityConj U z + ((x * z : ℝ) : EReal))
    (Set.mem_Ioi.2 hy0)).trans ((add_le_add hV le_rfl).trans_eq (by norm_cast)))
    (EReal.coe_lt_coe_iff.2 (by linarith))

private lemma concaveEnv_le_of_U_left_lt (hU : IsAdmissibleUtility U L) {M : ℝ}
    (hM : U L < (M : EReal)) : concaveEnv U L ≤ (M : EReal) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (hU.upperSemicontinuous.isOpen_preimage (M : EReal)) L hM
  obtain ⟨A, B, hAB⟩ := hU.exists_linear_bound
  let y : ℝ := max (A + 1) (max 1 ((A * L + B - M) / δ + A + 1))
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_right _ _))
  have hyA : A < y := lt_of_lt_of_le (lt_add_one A) (le_max_left _ _)
  have hyM : (A * L + B - M) / δ + A < y :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  have hV : utilityConj U y ≤ ((M - L * y : ℝ) : EReal) := by
    rw [utilityConj_le_iff]
    intro z hz
    rw [← hU.coe_realVal_eq hz, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hLz := hU.effDom_subset_Ici hz
    by_cases hzd : z < L + δ
    · have hUz := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hLz)]; linarith)
      rw [Set.mem_preimage, Set.mem_Iio, ← hU.coe_realVal_eq hz, EReal.coe_lt_coe_iff] at hUz
      linarith [mul_nonneg (sub_nonneg.2 hLz) hy0.le]
    · have hmul := mul_le_mul_of_nonpos_left (show δ ≤ z - L by linarith) (sub_nonpos.2 hyA.le)
      have h1 : A * L + B - M < (y - A) * δ := (div_lt_iff₀ hδ).1 (by linarith)
      linarith [hAB z hz]
  exact (biInf_le (fun z ↦ utilityConj U z + ((L * z : ℝ) : EReal)) (Set.mem_Ioi.2 hy0)).trans
    ((add_le_add hV le_rfl).trans_eq (by norm_cast; ring))

theorem concaveEnv_at_left_endpoint (hU : IsAdmissibleUtility U L) : concaveEnv U L = U L := by
  refine le_antisymm ?_ (le_concaveEnv U L)
  by_cases hL : L ∈ effDom U
  · by_contra! hlt
    have htop := hU.coe_realVal_eq hL
    have hctop := EReal.coe_toReal (concaveEnv_ne_top hU L) (ne_of_gt (lt_of_lt_of_le hL hlt.le))
    rw [← htop, ← hctop, EReal.coe_lt_coe_iff, ← concaveEnvReal_def] at hlt
    let M := (realVal U L + concaveEnvReal U L) / 2
    have hLM : U L < (M : EReal) := by rw [← htop, EReal.coe_lt_coe_iff]; dsimp only [M]; linarith
    have hML : (M : EReal) < concaveEnv U L := by
      rw [← hctop, ← concaveEnvReal_def, EReal.coe_lt_coe_iff]; dsimp only [M]; linarith
    exact absurd (concaveEnv_le_of_U_left_lt hU hLM) (not_le_of_gt hML)
  · have hbot : U L = ⊥ := eq_bot_iff_notMem_effDom.2 hL
    rw [hbot, le_bot_iff, EReal.eq_bot_iff_forall_lt]
    intro M
    exact lt_of_le_of_lt (concaveEnv_le_of_U_left_lt hU (M := M - 1)
      (by rw [hbot]; exact EReal.bot_lt_coe _)) (EReal.coe_lt_coe_iff.2 (sub_one_lt M))

theorem effDom_concaveEnv_eq (hU : IsAdmissibleUtility U L) : effDom (concaveEnv U) = effDom U := by
  ext x
  simp only [mem_effDom_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ lt_of_lt_of_le hx (le_concaveEnv U x)⟩
  by_contra hx'
  rcases lt_trichotomy x L with hlt | rfl | hgt
  · rw [concaveEnv_eq_bot_of_lt hU hlt] at hx; exact lt_irrefl _ hx
  · rw [concaveEnv_at_left_endpoint hU] at hx; exact hx' hx
  · exact hx' (hU.Ioi_subset_effDom hgt)

theorem coe_concaveEnvReal_eq (hU : IsAdmissibleUtility U L) {x : ℝ} (hx : x ∈ effDom U) :
    (concaveEnvReal U x : EReal) = concaveEnv U x :=
  EReal.coe_toReal (concaveEnv_ne_top hU x) ((effDom_concaveEnv_eq hU).symm ▸ hx).ne'

theorem le_concaveEnvReal_of_mem (hU : IsAdmissibleUtility U L) {x : ℝ} (hx : x ∈ effDom U) :
    realVal U x ≤ concaveEnvReal U x := by
  rw [← EReal.coe_le_coe_iff, hU.coe_realVal_eq hx, coe_concaveEnvReal_eq hU hx]
  exact le_concaveEnv U x

theorem monotone_concaveEnv (hU : IsAdmissibleUtility U L) : Monotone (concaveEnv U) := by
  intro x₁ x₂ hx
  by_cases h1 : x₁ ∈ effDom U
  · refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    have hxy : ((x₁ * y : ℝ) : EReal) ≤ ((x₂ * y : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right hx (Set.mem_Ioi.1 hy).le)
    exact (biInf_le (fun z ↦ utilityConj U z + ((x₁ * z : ℝ) : EReal)) hy).trans
      (add_le_add le_rfl hxy)
  · have hx' : x₁ ∉ effDom (concaveEnv U) := by rwa [effDom_concaveEnv_eq hU]
    rw [eq_bot_of_notMem_effDom hx']; exact bot_le

theorem monotoneOn_concaveEnvReal (hU : IsAdmissibleUtility U L) :
    MonotoneOn (concaveEnvReal U) (effDom U) := by
  intro x₁ hx₁ x₂ hx₂ hle
  rw [← EReal.coe_le_coe_iff, coe_concaveEnvReal_eq hU hx₁, coe_concaveEnvReal_eq hU hx₂]
  exact monotone_concaveEnv hU hle

theorem upperSemicontinuous_concaveEnv (hU : IsAdmissibleUtility U L) :
    UpperSemicontinuous (concaveEnv U) := by
  refine upperSemicontinuous_biInf fun y _ ↦ ?_
  rcases eq_or_ne (utilityConj U y) ⊤ with htop | htop
  · have hfun : (fun x : ℝ ↦ utilityConj U y + ((x * y : ℝ) : EReal)) = fun _ ↦ ⊤ := by
      ext x; rw [htop, EReal.top_add_coe]
    rw [hfun]; exact continuous_const.upperSemicontinuous
  · have hcoe := EReal.coe_toReal htop (utilityConj_ne_bot hU y)
    have hfun : (fun x : ℝ ↦ utilityConj U y + ((x * y : ℝ) : EReal)) =
        fun x ↦ ((utilityConjReal U y + x * y : ℝ) : EReal) := by
      ext x; rw [← hcoe, utilityConjReal_def, ← EReal.coe_add]
    rw [hfun]
    exact (continuous_coe_real_ereal.comp
      (continuous_const.add (continuous_id.mul continuous_const))).upperSemicontinuous

theorem concaveOn_concaveEnvReal (hU : IsAdmissibleUtility U L) :
    ConcaveOn ℝ (effDom U) (concaveEnvReal U) := by
  refine ⟨hU.convex_effDom, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hxcomb : a * x₁ + b * x₂ ∈ effDom U := by
    simpa only [smul_eq_mul] using hU.convex_effDom hx₁ hx₂ ha hb hab
  rw [← EReal.coe_le_coe_iff, coe_concaveEnvReal_eq hU hxcomb]
  refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
  rcases eq_or_ne (utilityConj U y) ⊤ with htop | htop
  · rw [htop, EReal.top_add_coe]; exact le_top
  · have hVy : (utilityConjReal U y : EReal) = utilityConj U y :=
      EReal.coe_toReal htop (utilityConj_ne_bot hU y)
    have h1 := biInf_le (fun z ↦ utilityConj U z + ((x₁ * z : ℝ) : EReal)) hy
    have h2 := biInf_le (fun z ↦ utilityConj U z + ((x₂ * z : ℝ) : EReal)) hy
    rw [← concaveEnv_def, ← coe_concaveEnvReal_eq hU hx₁, ← hVy, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    rw [← concaveEnv_def, ← coe_concaveEnvReal_eq hU hx₂, ← hVy, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h2
    rw [← hVy, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hcomb : utilityConjReal U y = a * utilityConjReal U y + b * utilityConjReal U y := by
      linear_combination -utilityConjReal U y * hab
    nlinarith

theorem continuousOn_concaveEnvReal (hU : IsAdmissibleUtility U L) :
    ContinuousOn (concaveEnvReal U) (effDom U) := by
  have hint : ContinuousOn (concaveEnvReal U) (Set.Ioi L) := by
    rw [← hU.interior_effDom_eq_Ioi]; exact (concaveOn_concaveEnvReal hU).continuousOn_interior
  rcases hU.dom_cases with hdom | hdom
  · rw [hdom]
    intro x hx
    rcases eq_or_lt_of_le (show L ≤ x from hx) with rfl | hxgt
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hLdom : L ∈ effDom U := by simp [hdom]
      have hmem : L ∈ concaveEnv U ⁻¹' Set.Iio ((concaveEnvReal U L + ε : ℝ) : EReal) := by
        rw [Set.mem_preimage, Set.mem_Iio, ← coe_concaveEnvReal_eq hU hLdom, EReal.coe_lt_coe_iff]
        linarith
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
        ((upperSemicontinuous_concaveEnv hU).isOpen_preimage _) L hmem
      refine ⟨δ, hδ, fun z hz hdist ↦ ?_⟩
      have hzdom : z ∈ effDom U := by rw [hdom]; exact hz
      have hmono := monotoneOn_concaveEnvReal hU hLdom hzdom hz
      have hzlt := hball hdist
      rw [Set.mem_preimage, Set.mem_Iio, ← coe_concaveEnvReal_eq hU hzdom,
        EReal.coe_lt_coe_iff] at hzlt
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hmono)]; linarith
    · exact (hint.continuousAt (isOpen_Ioi.mem_nhds hxgt)).continuousWithinAt
  · rw [hdom]; exact hint

lemma concaveOn_hasDerivWithinAt_right {S : Set ℝ} {h : ℝ → ℝ}
    (hh : ConcaveOn ℝ S h) {x : ℝ} (hx : x ∈ interior S) :
    HasDerivWithinAt h (derivWithin h (Set.Ioi x) x) (Set.Ioi x) x :=
  ((hh.neg.hasDerivWithinAt_rightDeriv_of_mem_interior hx).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (neg_neg (h z)).symm) (neg_neg (h x)).symm).congr_deriv
    (by rw [derivWithin.neg, neg_neg])

lemma concaveOn_hasDerivWithinAt_left {S : Set ℝ} {h : ℝ → ℝ}
    (hh : ConcaveOn ℝ S h) {x : ℝ} (hx : x ∈ interior S) :
    HasDerivWithinAt h (derivWithin h (Set.Iio x) x) (Set.Iio x) x :=
  ((hh.neg.hasDerivWithinAt_leftDeriv_of_mem_interior hx).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (neg_neg (h z)).symm) (neg_neg (h x)).symm).congr_deriv
    (by rw [derivWithin.neg, neg_neg])

lemma concaveOn_rightDeriv_le_leftDeriv {S : Set ℝ} {h : ℝ → ℝ}
    (hh : ConcaveOn ℝ S h) {x : ℝ} (hx : x ∈ interior S) :
    derivWithin h (Set.Ioi x) x ≤ derivWithin h (Set.Iio x) x := by
  simpa only [derivWithin.neg, neg_le_neg_iff] using
    hh.neg.leftDeriv_le_rightDeriv_of_mem_interior hx

theorem concaveEnvReal_le_of_concaveOn (hU : IsAdmissibleUtility U L) {h : ℝ → ℝ}
    (hh : ConcaveOn ℝ (effDom U) h) (hle : ∀ x ∈ effDom U, realVal U x ≤ h x) :
    ∀ x ∈ effDom U, concaveEnvReal U x ≤ h x := by
  intro x hx
  rcases eq_or_lt_of_le (hU.effDom_subset_Ici hx) with rfl | hxgt
  · rw [← EReal.coe_le_coe_iff, coe_concaveEnvReal_eq hU hx, concaveEnv_at_left_endpoint hU,
      ← hU.coe_realVal_eq hx, EReal.coe_le_coe_iff]
    exact hle L hx
  · have hxint : x ∈ interior (effDom U) := by rw [hU.interior_effDom_eq_Ioi]; exact hxgt
    let y : ℝ := derivWithin h (Set.Ioi x) x
    have hr_le_l := concaveOn_rightDeriv_le_leftDeriv hh hxint
    have htan : ∀ z ∈ effDom U, h z ≤ h x + y * (z - x) := fun z hz ↦ by
      rcases lt_trichotomy z x with hzx | rfl | hxz
      · have hsl : y ≤ (h x - h z) / (x - z) := by
          have := hr_le_l.trans
            (hh.le_slope_of_hasDerivWithinAt_Iio hz hx hzx
              (concaveOn_hasDerivWithinAt_left hh hxint))
          rwa [slope_def_field] at this
        linarith [(le_div_iff₀ (sub_pos.2 hzx)).1 hsl]
      · simp
      · have hsl : (h z - h x) / (z - x) ≤ y := by
          have := hh.slope_le_of_hasDerivWithinAt_Ioi hx hz hxz
            (concaveOn_hasDerivWithinAt_right hh hxint)
          rwa [slope_def_field] at this
        linarith [(div_le_iff₀ (sub_pos.2 hxz)).1 hsl]
    have hypos : 0 < y := by
      obtain ⟨M₀, hM₀⟩ := mem_atTop_sets.1 (hU.tendsto_atTop (Ioi_mem_atTop (h x)))
      let M : ℝ := max M₀ (x + 1)
      have hMx : x < M := by dsimp only [M]; linarith [le_max_right M₀ (x + 1)]
      have hMdom := hU.Ioi_subset_effDom (hxgt.trans hMx)
      have h1 : h x < h M := lt_of_lt_of_le (hM₀ M (le_max_left M₀ (x + 1))) (hle M hMdom)
      exact pos_of_mul_pos_left (by linarith [htan M hMdom]) (sub_pos.2 hMx).le
    have hV : utilityConj U y ≤ ((h x - x * y : ℝ) : EReal) := by
      rw [utilityConj_le_iff]; intro z hz
      rw [← hU.coe_realVal_eq hz, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [hle z hz, htan z hz]
    rw [← EReal.coe_le_coe_iff, coe_concaveEnvReal_eq hU hx]
    exact (biInf_le (fun z ↦ utilityConj U z + ((x * z : ℝ) : EReal))
      (Set.mem_Ioi.2 hypos)).trans ((add_le_add hV le_rfl).trans_eq (by norm_cast; ring))

theorem concaveEnvReal_le_linear_bound (hU : IsAdmissibleUtility U L) {A B : ℝ}
    (hAB : ∀ x ∈ effDom U, realVal U x < A * x + B) {x : ℝ} (hx : x ∈ effDom U) :
    concaveEnvReal U x ≤ A * x + B := by
  refine concaveEnvReal_le_of_concaveOn hU ⟨hU.convex_effDom, fun u _ v _ a b _ _ hab ↦ ?_⟩
    (fun z hz ↦ (hAB z hz).le) x hx
  simp only [smul_eq_mul]
  exact le_of_eq (by
    calc a * (A * u + B) + b * (A * v + B) = A * (a * u + b * v) + (a + b) * B := by ring
      _ = A * (a * u + b * v) + B := by rw [hab, one_mul])

theorem strictMonoOn_concaveEnvReal (hU : IsAdmissibleUtility U L) :
    StrictMonoOn (concaveEnvReal U) (effDom U) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  by_contra! hle
  have heq := le_antisymm (monotoneOn_concaveEnvReal hU hx₁ hx₂ hlt.le) hle
  have hconst : ∀ z, x₂ < z → concaveEnvReal U z ≤ concaveEnvReal U x₂ := fun z hz ↦ by
    have hzdom := hU.Ioi_subset_effDom (lt_of_le_of_lt (hU.effDom_subset_Ici hx₂) hz)
    have hzslope : slope (concaveEnvReal U) x₁ z ≤ 0 :=
      ((concaveOn_concaveEnvReal hU).antitoneOn_slope_gt hx₁ ⟨hx₂, hlt⟩
        ⟨hzdom, hlt.trans hz⟩ hz.le).trans_eq (by simp [slope_def_field, heq])
    rw [slope_def_field, div_nonpos_iff] at hzslope
    rcases hzslope with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  obtain ⟨M₀, hM₀⟩ := mem_atTop_sets.1 (hU.tendsto_atTop (Ioi_mem_atTop (concaveEnvReal U x₂)))
  let z : ℝ := max M₀ (x₂ + 1)
  have hz1 : x₂ < z := by dsimp only [z]; linarith [le_max_right M₀ (x₂ + 1)]
  have hzdom := hU.Ioi_subset_effDom (lt_of_le_of_lt (hU.effDom_subset_Ici hx₂) hz1)
  have hMlt : concaveEnvReal U x₂ < realVal U z := hM₀ z (le_max_left M₀ (x₂ + 1))
  linarith [le_concaveEnvReal_of_mem hU hzdom, hconst z hz1]

theorem strictMonoOn_concaveEnv (hU : IsAdmissibleUtility U L) :
    StrictMonoOn (concaveEnv U) (effDom U) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [← coe_concaveEnvReal_eq hU hx₁, ← coe_concaveEnvReal_eq hU hx₂, EReal.coe_lt_coe_iff]
  exact strictMonoOn_concaveEnvReal hU hx₁ hx₂ hlt

end EnvelopeProps

end ConjugateAndEnvelope

/-! ### 4. Concavification Gap and Connected-Component Decomposition -/

section ConcavificationGap

/-- Concavification gap `S := {x ∈ ℝ | U(x) < U^{**}(x)}`. -/
def concavificationGap (U : ℝ → EReal) : Set ℝ := {x : ℝ | U x < concaveEnv U x}

theorem concavificationGap_def (U : ℝ → EReal) :
    concavificationGap U = {x : ℝ | U x < concaveEnv U x} := by rfl

@[simp, grind =]
theorem mem_concavificationGap_iff {U : ℝ → EReal} {x : ℝ} :
    x ∈ concavificationGap U ↔ U x < concaveEnv U x := Iff.rfl

section GapProperties

variable {U : ℝ → EReal} {L : ℝ}

theorem concavificationGap_subset_Ioi (hU : IsAdmissibleUtility U L) :
    concavificationGap U ⊆ Set.Ioi L := by
  intro x hx
  have hxdom : x ∈ effDom (concaveEnv U) := mem_effDom_iff.2 (lt_of_le_of_lt bot_le hx)
  rw [effDom_concaveEnv_eq hU] at hxdom
  rcases eq_or_lt_of_le (hU.effDom_subset_Ici hxdom) with rfl | hgt
  · exact absurd hx (by
      rw [mem_concavificationGap_iff, concaveEnv_at_left_endpoint hU]; exact lt_irrefl _)
  · exact hgt

theorem isOpen_concavificationGap (hU : IsAdmissibleUtility U L) :
    IsOpen (concavificationGap U) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxL := concavificationGap_subset_Ioi hU hx
  have hxdom := hU.Ioi_subset_effDom hxL
  rw [mem_concavificationGap_iff, ← hU.coe_realVal_eq hxdom, ← coe_concaveEnvReal_eq hU hxdom,
    EReal.coe_lt_coe_iff] at hx
  let m : ℝ := (realVal U x + concaveEnvReal U x) / 2
  have h1 : U ⁻¹' Set.Iio (m : EReal) ∈ 𝓝 x :=
    (hU.upperSemicontinuous.isOpen_preimage (m : EReal)).mem_nhds (by
      rw [Set.mem_preimage, Set.mem_Iio, ← hU.coe_realVal_eq hxdom, EReal.coe_lt_coe_iff]
      dsimp only [m]; linarith)
  have hcont : ContinuousAt (concaveEnvReal U) x :=
    (continuousOn_concaveEnvReal hU).continuousAt
      (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hxL) hU.Ioi_subset_effDom)
  have h3 : concaveEnvReal U ⁻¹' Set.Ioi m ∈ 𝓝 x :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds (a := m) (by dsimp only [m]; linarith))
  filter_upwards [h1, isOpen_Ioi.mem_nhds hxL, h3] with z hz1 hz2 hz3
  have hzdom := hU.Ioi_subset_effDom hz2
  rw [mem_concavificationGap_iff, ← hU.coe_realVal_eq hzdom, ← coe_concaveEnvReal_eq hU hzdom,
    EReal.coe_lt_coe_iff]
  rw [Set.mem_preimage, Set.mem_Iio, ← hU.coe_realVal_eq hzdom, EReal.coe_lt_coe_iff] at hz1
  exact hz1.trans hz3

private lemma eq_affine_on_Icc_of_subset_concavificationGap (hU : IsAdmissibleUtility U L)
    {a b x y : ℝ} (hsub : Set.Ioo a b ⊆ concavificationGap U) (hx : x ∈ Set.Ioo a b)
    (hy : y ∈ Set.Ioo a b) (hxy : x < y) :
    ∀ z ∈ Set.Icc x y,
      concaveEnvReal U z =
        concaveEnvReal U x + ((concaveEnvReal U y - concaveEnvReal U x) / (y - x)) * (z - x) := by
  let f := concaveEnvReal U
  let m := (f y - f x) / (y - x)
  let H : ℝ → ℝ := fun z ↦ f x + m * (z - x)
  have hIccGap : Set.Icc x y ⊆ concavificationGap U := (ordConnected_Ioo.out hx hy).trans hsub
  have hIccDom : Set.Icc x y ⊆ effDom U :=
    hIccGap.trans ((concavificationGap_subset_Ioi hU).trans hU.Ioi_subset_effDom)
  have hleH : ∀ z ∈ Set.Icc x y, H z ≤ f z := fun z hz ↦ by
    have hfz := (concaveOn_concaveEnvReal hU).2 (hIccDom (left_mem_Icc.2 hxy.le))
      (hIccDom (right_mem_Icc.2 hxy.le)) (div_nonneg (sub_nonneg.2 hz.2) (sub_pos.2 hxy).le)
      (div_nonneg (sub_nonneg.2 hz.1) (sub_pos.2 hxy).le) (by field_simp; ring)
    have hzcomb : ((y - z) / (y - x)) * x + ((z - x) / (y - x)) * y = z := by field_simp; ring
    have hHeq : ((y - z) / (y - x)) * f x + ((z - x) / (y - x)) * f y = H z := by
      dsimp only [H, m]; field_simp; ring
    simp only [smul_eq_mul, hzcomb] at hfz; linarith
  by_contra! hne
  obtain ⟨z₁, hz₁, hne₁⟩ := hne
  have hltH : H z₁ < f z₁ := lt_of_le_of_ne (hleH z₁ hz₁) hne₁.symm
  have husc : UpperSemicontinuousOn (fun z ↦ realVal U z - f z) (Set.Icc x y) := by
    refine UpperSemicontinuousOn.add (fun w hw c hc ↦ ?_)
      ((continuousOn_concaveEnvReal hU).mono hIccDom).neg.upperSemicontinuousOn
    have hUw : U w < (c : EReal) := by
      rw [← hU.coe_realVal_eq (hIccDom hw), EReal.coe_lt_coe_iff]; exact hc
    filter_upwards [nhdsWithin_le_nhds
      ((hU.upperSemicontinuous.isOpen_preimage (c : EReal)).mem_nhds hUw),
      self_mem_nhdsWithin] with z hzU hzIcc
    rw [Set.mem_preimage, Set.mem_Iio, ← hU.coe_realVal_eq (hIccDom hzIcc),
      EReal.coe_lt_coe_iff] at hzU
    exact hzU
  obtain ⟨z₀, hz₀, hz₀max⟩ := husc.exists_isMaxOn ⟨x, left_mem_Icc.2 hxy.le⟩ isCompact_Icc
  have hz₀gap : U z₀ < concaveEnv U z₀ := hIccGap hz₀
  rw [← hU.coe_realVal_eq (hIccDom hz₀), ← coe_concaveEnvReal_eq hU (hIccDom hz₀),
    EReal.coe_lt_coe_iff] at hz₀gap
  let δ : ℝ := f z₀ - realVal U z₀
  have hδ : 0 < δ := by dsimp only [δ]; exact sub_pos.2 hz₀gap
  have hgap : ∀ z ∈ Set.Icc x y, realVal U z ≤ f z - δ := fun z hz ↦ by
    have hmz : realVal U z - f z ≤ realVal U z₀ - f z₀ := hz₀max hz
    dsimp only [δ]; linarith
  have hlineCont : ContinuousOn H (Set.Icc x y) :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image
    (((continuousOn_concaveEnvReal hU).mono hIccDom).sub hlineCont)
  let M₁ : ℝ := max M₀ 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hbound : ∀ z ∈ Set.Icc x y, f z - H z ≤ M₁ := fun z hz ↦
    (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left M₀ 1)
  let ε : ℝ := min (1 / 2) (δ / (2 * M₁))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hεM : ε * M₁ ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM₁.le).trans_eq (by field_simp)
  let g : ℝ → ℝ := fun z ↦ min (f z) ((1 - ε) * f z + ε * H z)
  have hHconc : ConcaveOn ℝ (effDom U) H := by
    refine ⟨hU.convex_effDom, fun u _ v _ s t _ _ hst ↦ ?_⟩
    dsimp only [H]; simp only [smul_eq_mul]
    exact le_of_eq (by
      calc s * (f x + m * (u - x)) + t * (f x + m * (v - x))
          = (s + t) * (f x - m * x) + m * (s * u + t * v) := by ring
        _ = f x + m * (s * u + t * v - x) := by rw [hst, one_mul]; ring)
  have hgconc : ConcaveOn ℝ (effDom U) g := by
    refine ⟨hU.convex_effDom, fun u hu v hv s t hs ht hst ↦ ?_⟩
    simp only [g, smul_eq_mul]
    have hcomb := ((concaveOn_concaveEnvReal hU).smul (c := 1 - ε) (by linarith)).add
      (hHconc.smul hε0.le)
    have hcomb2 : s * ((1 - ε) * f u + ε * H u) + t * ((1 - ε) * f v + ε * H v) ≤
        (1 - ε) * f (s * u + t * v) + ε * H (s * u + t * v) := by
      simpa only [Pi.add_apply, smul_eq_mul] using hcomb.2 hu hv hs ht hst
    exact le_min (le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) ht))
        ((concaveOn_concaveEnvReal hU).2 hu hv hs ht hst))
      (le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)) hcomb2)
  have hUleg : ∀ z ∈ effDom U, realVal U z ≤ g z := fun z hz ↦ by
    refine le_min (le_concaveEnvReal_of_mem hU hz) ?_
    rcases le_total z x with hzx | hxz
    · have hfH : f z ≤ H z := by
        rcases eq_or_lt_of_le hzx with rfl | hzlt
        · simp [H]
        · have h1 := (concaveOn_concaveEnvReal hU).slope_anti (hIccDom (left_mem_Icc.2 hxy.le))
            ⟨hz, hzlt.ne⟩ ⟨hIccDom (right_mem_Icc.2 hxy.le), hxy.ne'⟩ (hzlt.trans hxy).le
          rw [slope_comm f x y, slope_comm f x z, slope_def_field, slope_def_field] at h1
          have hmxy : (f x - f y) / (x - y) = m := by
            dsimp only [m]; rw [← neg_sub (f y) (f x), ← neg_sub y x, neg_div_neg_eq]
          rw [hmxy] at h1
          have hmul := (le_div_iff₀ (sub_pos.2 hzlt)).1 h1
          dsimp only [H]; linarith
      calc realVal U z ≤ f z := le_concaveEnvReal_of_mem hU hz
        _ ≤ (1 - ε) * f z + ε * H z := by nlinarith
    · rcases le_total z y with hzy | hyz
      · have h3 : ε * (f z - H z) ≤ ε * M₁ := mul_le_mul_of_nonneg_left (hbound z ⟨hxz, hzy⟩) hε0.le
        linarith [hgap z ⟨hxz, hzy⟩]
      · have hfH : f z ≤ H z := by
          rcases eq_or_lt_of_le hyz with rfl | hylt
          · dsimp only [H, m]
            have hmy : ((f y - f x) / (y - x)) * (y - x) = f y - f x :=
              div_mul_cancel₀ _ (sub_ne_zero.2 hxy.ne')
            linarith
          · have h1 := (concaveOn_concaveEnvReal hU).slope_anti (hIccDom (right_mem_Icc.2 hxy.le))
              ⟨hIccDom (left_mem_Icc.2 hxy.le), hxy.ne⟩ ⟨hz, hylt.ne'⟩ (hxy.trans hylt).le
            rw [slope_comm f y x, slope_def_field, slope_def_field] at h1
            have hmxy : (f y - f x) / (y - x) = m := rfl
            rw [hmxy] at h1
            have hmul := (div_le_iff₀ (sub_pos.2 hylt)).1 h1
            have hmy : m * (y - x) = f y - f x := by
              dsimp only [m]; exact div_mul_cancel₀ _ (sub_ne_zero.2 hxy.ne')
            dsimp only [H]; linarith
        calc realVal U z ≤ f z := le_concaveEnvReal_of_mem hU hz
          _ ≤ (1 - ε) * f z + ε * H z := by nlinarith
  exact absurd ((concaveEnvReal_le_of_concaveOn hU hgconc hUleg z₁ (hIccDom hz₁)).trans
    (min_le_right _ _)) (not_le_of_gt (by nlinarith))

theorem affine_on_Ioo_subset_concavificationGap (hU : IsAdmissibleUtility U L) {a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ concavificationGap U) :
    ∃ m c : ℝ, ∀ z ∈ Set.Ioo a b, concaveEnvReal U z = m * z + c := by
  let x₀ : ℝ := (2 * a + b) / 3
  let y₀ : ℝ := (a + 2 * b) / 3
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
  have hy₀ : y₀ ∈ Set.Ioo a b := ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩
  have hx₀y₀ : x₀ < y₀ := by dsimp only [x₀, y₀]; linarith
  let m : ℝ := (concaveEnvReal U y₀ - concaveEnvReal U x₀) / (y₀ - x₀)
  let c : ℝ := concaveEnvReal U x₀ - m * x₀
  refine ⟨m, c, fun z hz ↦ ?_⟩
  let x : ℝ := min x₀ z
  let y : ℝ := max y₀ z
  have haff := eq_affine_on_Icc_of_subset_concavificationGap hU hsub
    ⟨lt_min hx₀.1 hz.1, min_lt_of_left_lt hx₀.2⟩ ⟨lt_max_of_lt_left hy₀.1, max_lt hy₀.2 hz.2⟩
    (lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hx₀y₀ (le_max_left _ _)))
  have h1 := haff x₀ ⟨min_le_left _ _, hx₀y₀.le.trans (le_max_left _ _)⟩
  have h2 := haff y₀ ⟨(min_le_left _ _).trans hx₀y₀.le, le_max_left _ _⟩
  have h3 := haff z ⟨min_le_right _ _, le_max_right _ _⟩
  let s := (concaveEnvReal U y - concaveEnvReal U x) / (y - x)
  have hms : s = m := by
    have hdiff : concaveEnvReal U y₀ - concaveEnvReal U x₀ = s * (y₀ - x₀) := by
      dsimp only [s]; linarith
    dsimp only [m]; rw [hdiff]; field_simp [sub_ne_zero.2 hx₀y₀.ne']
  calc concaveEnvReal U z = concaveEnvReal U x + s * (z - x) := h3
    _ = concaveEnvReal U x₀ + s * (z - x₀) := by dsimp only [s] at h1 ⊢; linarith
    _ = m * z + c := by dsimp only [c]; rw [hms]; ring

theorem affine_on_Icc_of_Ioo_subset_concavificationGap (hU : IsAdmissibleUtility U L) {a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ concavificationGap U) (ha : a ∈ effDom U) :
    ∃ m c : ℝ, ∀ z ∈ Set.Icc a b, concaveEnvReal U z = m * z + c := by
  obtain ⟨m, c, haff⟩ := affine_on_Ioo_subset_concavificationGap hU hab hsub
  refine ⟨m, c, fun z hz ↦ ?_⟩
  have hIccDom : Set.Icc a b ⊆ effDom U := fun w hw ↦ by
    rcases eq_or_lt_of_le hw.1 with rfl | hgt
    · exact ha
    · exact hU.Ioi_subset_effDom (lt_of_le_of_lt (hU.effDom_subset_Ici ha) hgt)
  have hdiff : ContinuousOn (fun w ↦ concaveEnvReal U w - (m * w + c)) (Set.Icc a b) :=
    ((continuousOn_concaveEnvReal hU).mono hIccDom).sub
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hclosed : IsClosed {w ∈ Set.Icc a b | concaveEnvReal U w = m * w + c} := by
    have heq : {w ∈ Set.Icc a b | concaveEnvReal U w = m * w + c} =
        Set.Icc a b ∩ (fun w ↦ concaveEnvReal U w - (m * w + c)) ⁻¹' {0} := by
      ext w; simp [sub_eq_zero]
    rw [heq]
    exact hdiff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact ((by rw [closure_Ioo hab.ne] : Set.Icc a b ⊆ closure (Set.Ioo a b)).trans
    (hclosed.closure_subset_iff.2 fun w hw ↦ ⟨Ioo_subset_Icc_self hw, haff w hw⟩) hz).2

theorem concavificationGap_component_dichotomy (hU : IsAdmissibleUtility U L) {x : ℝ}
    (hx : x ∈ concavificationGap U) :
    (∃ a b, L ≤ a ∧ a < b ∧ connectedComponentIn (concavificationGap U) x = Set.Ioo a b ∧
        a ∉ concavificationGap U ∧ b ∉ concavificationGap U) ∨
      (∃ a, L ≤ a ∧ connectedComponentIn (concavificationGap U) x = Set.Ioi a ∧
        a ∉ concavificationGap U) := by
  set S := concavificationGap U; set C := connectedComponentIn S x
  have hSopen := isOpen_concavificationGap hU
  have hCopen : IsOpen C := hSopen.connectedComponentIn
  have hCord : C.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  have hCne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hCbdd : BddBelow C :=
    ⟨L, fun z hz ↦ (concavificationGap_subset_Ioi hU (connectedComponentIn_subset S x hz)).le⟩
  set a := sInf C
  have hLa : L ≤ a := le_csInf hCne fun z hz ↦
    (concavificationGap_subset_Ioi hU (connectedComponentIn_subset S x hz)).le
  have ha_notMem : a ∉ C := fun haC ↦ by
    obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.1 hCopen a haC
    linarith [csInf_le hCbdd (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith : a - ε / 2 ∈ _))]
  have ha_notS : a ∉ S := fun haS ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hSopen a haS
    obtain ⟨z, hzC, hzlt⟩ := (csInf_lt_iff hCbdd hCne).1 (lt_add_of_pos_right a hδ)
    have hzball : z ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (csInf_le hCbdd hzC))]
      linarith
    have hsub : Metric.ball a δ ⊆ C := by
      dsimp only [C]; rw [connectedComponentIn_eq hzC]
      exact (convex_ball a δ).isPreconnected.subset_connectedComponentIn hzball hball
    exact ha_notMem (hsub (Metric.mem_ball_self hδ))
  by_cases hBdd : BddAbove C
  · left; set b := sSup C
    have hb_notMem : b ∉ C := fun hbC ↦ by
      obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.1 hCopen b hbC
      linarith [le_csSup hBdd (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith : b + ε / 2 ∈ _))]
    have hb_notS : b ∉ S := fun hbS ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hSopen b hbS
      obtain ⟨z, hzC, hzgt⟩ := (lt_csSup_iff hBdd hCne).1 (sub_lt_self b hδ)
      have hzball : z ∈ Metric.ball b δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (le_csSup hBdd hzC))]
        linarith
      have hsub : Metric.ball b δ ⊆ C := by
        dsimp only [C]; rw [connectedComponentIn_eq hzC]
        exact (convex_ball b δ).isPreconnected.subset_connectedComponentIn hzball hball
      exact hb_notMem (hsub (Metric.mem_ball_self hδ))
    have hxC : x ∈ C := mem_connectedComponentIn hx
    refine ⟨a, b, hLa, lt_trans (lt_of_le_of_ne (csInf_le hCbdd hxC) fun h ↦ ha_notMem (h ▸ hxC))
      (lt_of_le_of_ne (le_csSup hBdd hxC) fun h ↦ hb_notMem (h ▸ hxC)), ?_, ha_notS, hb_notS⟩
    ext z
    refine ⟨fun hz ↦ ⟨lt_of_le_of_ne (csInf_le hCbdd hz) fun h ↦ ha_notMem (h ▸ hz),
      lt_of_le_of_ne (le_csSup hBdd hz) fun h ↦ hb_notMem (h ▸ hz)⟩, fun hz ↦ ?_⟩
    obtain ⟨u, huC, huz⟩ := (csInf_lt_iff hCbdd hCne).1 hz.1
    obtain ⟨v, hvC, hzv⟩ := (lt_csSup_iff hBdd hCne).1 hz.2
    exact hCord.out huC hvC ⟨huz.le, hzv.le⟩
  · right; refine ⟨a, hLa, ?_, ha_notS⟩
    ext z
    refine ⟨fun hz ↦ lt_of_le_of_ne (csInf_le hCbdd hz) fun h ↦ ha_notMem (h ▸ hz), fun hz ↦ ?_⟩
    obtain ⟨u, huC, huz⟩ := (csInf_lt_iff hCbdd hCne).1 hz
    obtain ⟨v, hvC, hzv⟩ := not_bddAbove_iff.1 hBdd z
    exact hCord.out huC hvC ⟨huz.le, hzv.le⟩

theorem concavificationGap_eq_countable_components (hU : IsAdmissibleUtility U L) :
    ∃ 𝒞 : Set (Set ℝ), 𝒞.Countable ∧
      (∀ C ∈ 𝒞, C.Nonempty ∧ IsOpen C ∧ C.OrdConnected ∧
        ∃ x ∈ concavificationGap U, C = connectedComponentIn (concavificationGap U) x) ∧
      𝒞.PairwiseDisjoint id ∧ concavificationGap U = ⋃₀ 𝒞 := by
  set S := concavificationGap U
  let 𝒞 : Set (Set ℝ) := (fun q : ℚ ↦ connectedComponentIn S q) '' {q : ℚ | (q : ℝ) ∈ S}
  refine ⟨𝒞, (Set.countable_univ.mono (Set.subset_univ _)).image _, ?_, ?_, ?_⟩
  · rintro C ⟨q, hq, rfl⟩
    exact ⟨⟨q, mem_connectedComponentIn hq⟩, (isOpen_concavificationGap hU).connectedComponentIn,
      isPreconnected_connectedComponentIn.ordConnected, q, hq, rfl⟩
  · rintro C₁ ⟨q₁, _, rfl⟩ C₂ ⟨q₂, _, rfl⟩ hne
    dsimp only [Function.onFun, id_eq]; rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  · ext x; simp only [mem_sUnion, mem_image, Set.mem_ofPred_eq, 𝒞]
    refine ⟨fun hx ↦ ?_, fun ⟨C, ⟨q, _, hqeq⟩, hxC⟩ ↦ ?_⟩
    · obtain ⟨a, b, hab, hIoo⟩ :=
        ((isOpen_concavificationGap hU).connectedComponentIn).exists_Ioo_subset
          ⟨x, mem_connectedComponentIn hx⟩
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
      have hqC : (q : ℝ) ∈ connectedComponentIn S x := hIoo ⟨hqa, hqb⟩
      refine ⟨connectedComponentIn S q, ⟨q, connectedComponentIn_subset S x hqC, rfl⟩, ?_⟩
      rw [← connectedComponentIn_eq hqC]; exact mem_connectedComponentIn hx
    · rw [← hqeq] at hxC; exact connectedComponentIn_subset S q hxC

end GapProperties

/-! #### Witness for Unbounded Gap Component under Admissibility Alone -/

/-- Step utility on `[0, ∞)` taking value `0` on `[0, 1)` and `n - 1 / n` on `[n, n + 1)`
(`n ≥ 1`), and `⊥` on `(-∞, 0)`. -/
def stepGapUtility (x : ℝ) : EReal :=
  if 0 ≤ x then
    let n : ℕ := Nat.floor x
    if n = 0 then (0 : EReal) else (((n : ℝ) - 1 / (n : ℝ) : ℝ) : EReal)
  else ⊥

theorem stepGapUtility_def (x : ℝ) :
    stepGapUtility x =
      if 0 ≤ x then
        let n : ℕ := Nat.floor x
        if n = 0 then (0 : EReal) else (((n : ℝ) - 1 / (n : ℝ) : ℝ) : EReal)
      else ⊥ := by rfl

private lemma stepGap_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    stepGapUtility x = (0 : EReal) := by
  simp [stepGapUtility_def, hx0, Nat.floor_eq_zero.2 hx1]

private lemma stepGap_ge {x : ℝ} (hx1 : 1 ≤ x) :
    stepGapUtility x = (((Nat.floor x : ℝ) - 1 / (Nat.floor x : ℝ) : ℝ) : EReal) := by
  simp [stepGapUtility_def, (by linarith : 0 ≤ x), Nat.ne_of_gt (Nat.floor_pos.2 hx1)]

private lemma stepGap_real_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    realVal stepGapUtility x = 0 := by rw [realVal_def, stepGap_zero hx0 hx1]; simp

private lemma stepGap_real_ge {x : ℝ} (hx1 : 1 ≤ x) :
    realVal stepGapUtility x = (Nat.floor x : ℝ) - 1 / (Nat.floor x : ℝ) := by
  rw [realVal_def, stepGap_ge hx1, EReal.toReal_coe]

private lemma effDom_stepGapUtility : effDom stepGapUtility = Set.Ici 0 := by
  ext x; simp only [mem_effDom_iff, Set.mem_Ici]
  dsimp only [stepGapUtility]
  split_ifs with hx0 hn
  · exact ⟨fun _ ↦ hx0, fun _ ↦ EReal.bot_lt_coe _⟩
  · exact ⟨fun _ ↦ hx0, fun _ ↦ EReal.bot_lt_coe _⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h hx0⟩

private lemma stepGap_real_le_self {x : ℝ} (hx0 : 0 ≤ x) : realVal stepGapUtility x ≤ x := by
  by_cases hx1 : x < 1
  · rw [stepGap_real_zero hx0 hx1]; exact hx0
  · have h1 := le_of_not_gt hx1
    rw [stepGap_real_ge h1]
    have hn : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
    have hn1 : (1 : ℝ) ≤ Nat.floor x := by exact_mod_cast Nat.floor_pos.2 h1
    linarith [show (0 : ℝ) < 1 / (Nat.floor x : ℝ) by positivity]

theorem isAdmissibleUtility_stepGapUtility : IsAdmissibleUtility stepGapUtility 0 := by
  have hdom : effDom stepGapUtility = Set.Ici 0 := effDom_stepGapUtility
  have hne : ∀ x : ℝ, stepGapUtility x ≠ ⊤ := fun x ↦ by
    rw [stepGapUtility_def]; dsimp only
    split_ifs <;> [exact EReal.coe_ne_top _; exact EReal.coe_ne_top _; exact bot_ne_top]
  have hmono : MonotoneOn (realVal stepGapUtility) (effDom stepGapUtility) := by
    intro x hx y hy hxy
    rw [hdom] at hx hy; simp only [Set.mem_Ici] at hx hy
    rcases lt_or_ge x 1 with hx1 | hx1 <;> rcases lt_or_ge y 1 with hy1 | hy1
    · rw [stepGap_real_zero hx hx1, stepGap_real_zero hy hy1]
    · rw [stepGap_real_zero hx hx1, stepGap_real_ge hy1]
      have hn : (1 : ℝ) ≤ Nat.floor y := by exact_mod_cast Nat.floor_pos.2 hy1
      linarith [div_le_one_of_le₀ hn (by positivity)]
    · linarith
    · rw [stepGap_real_ge hx1, stepGap_real_ge hy1]
      have hnr : (Nat.floor x : ℝ) ≤ Nat.floor y := by exact_mod_cast Nat.floor_mono hxy
      have hxpos : (0 : ℝ) < Nat.floor x := by exact_mod_cast Nat.floor_pos.2 hx1
      linarith [one_div_le_one_div_of_le hxpos hnr]
  have hconst : ∀ x : ℝ, 0 ≤ x → x ∉ Set.range ((↑) : ℕ → ℝ) →
      ∀ᶠ z in 𝓝 x, realVal stepGapUtility z = realVal stepGapUtility x := fun x hx hxN ↦ by
    let n : ℕ := Nat.floor x
    have hne_n : (n : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx) (fun h ↦ hxN ⟨n, h⟩)
    filter_upwards [Ioo_mem_nhds hne_n (Nat.lt_floor_add_one x)] with z hz
    have hzn : Nat.floor z = n :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hz.1.le)).2 ⟨hz.1.le, hz.2⟩
    have hz0 : 0 ≤ z := le_trans (Nat.cast_nonneg n) hz.1.le
    rcases eq_or_ne n 0 with hn0 | hn0
    · have hz1 : z < 1 := by
        have hz' : z < (n : ℝ) + 1 := hz.2; rwa [hn0, Nat.cast_zero, zero_add] at hz'
      rw [stepGap_real_zero hz0 hz1, stepGap_real_zero hx (Nat.floor_eq_zero.1 hn0)]
    · have h1n : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
      rw [stepGap_real_ge (h1n.trans hz.1.le), stepGap_real_ge (h1n.trans (Nat.floor_le hx)), hzn]
  refine ⟨Or.inl hdom, hne, ⟨Set.range ((↑) : ℕ → ℝ), Set.countable_range _, ?_, ?_⟩,
    hmono, ?_, ?_, ⟨1, 1, fun x hx ↦ ?_⟩⟩
  · intro x ⟨hx, hxN⟩
    exact (differentiableAt_const _).congr_of_eventuallyEq
      (hconst x (by rw [hdom] at hx; exact hx) hxN)
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun x hx ↦ hx)] with x hx
    rw [hdom] at hx
    exact (Filter.EventuallyEq.deriv_eq (hconst x hx.1 hx.2)).trans (deriv_const x _)
  · rw [tendsto_atTop_atTop]; intro M; refine ⟨max M 0 + 2, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := by linarith [le_max_right M 0]
    rw [stepGap_real_ge hx1]
    have hn1 : (1 : ℝ) ≤ Nat.floor x := by exact_mod_cast Nat.floor_pos.2 hx1
    linarith [Nat.sub_one_lt_floor x, div_le_one_of_le₀ hn1 (by positivity), le_max_left M 0]
  · intro x y hy
    rcases lt_or_ge x 0 with hx0 | hx0
    · filter_upwards [Iio_mem_nhds hx0] with z hz
      have hzb : stepGapUtility z = ⊥ := by simp [stepGapUtility_def, not_le.2 hz]
      have hxb : stepGapUtility x = ⊥ := by simp [stepGapUtility_def, not_le.2 hx0]
      simpa [hzb, hxb] using hy
    · filter_upwards [Iio_mem_nhds (Nat.lt_floor_add_one x)] with z hz
      rcases lt_or_ge z 0 with hz0 | hz0
      · have hzb : stepGapUtility z = ⊥ := by simp [stepGapUtility_def, not_le.2 hz0]
        exact lt_of_le_of_lt (by rw [hzb]; exact bot_le) hy
      · have hle : stepGapUtility z ≤ stepGapUtility x := by
          rcases le_total z x with hzx | hxz
          · rw [← coe_realVal_eq (by rw [hdom]; exact hz0) (hne z),
              ← coe_realVal_eq (by rw [hdom]; exact hx0) (hne x), EReal.coe_le_coe_iff]
            exact hmono (by rw [hdom]; exact hz0) (by rw [hdom]; exact hx0) hzx
          · have hfz : Nat.floor z ≤ Nat.floor x :=
              Nat.lt_succ_iff.1 ((Nat.floor_lt hz0).2 (by simpa [Nat.cast_succ] using hz))
            have hfxz := le_antisymm hfz (Nat.floor_mono hxz)
            rcases eq_or_ne (Nat.floor x) 0 with hn0 | hn0
            · have hz1 : z < 1 := by
                have hz' : z < (Nat.floor x : ℝ) + 1 := hz
                rwa [hn0, Nat.cast_zero, zero_add] at hz'
              rw [stepGap_zero hz0 hz1, stepGap_zero hx0 (Nat.floor_eq_zero.1 hn0)]
            · have h1n : (1 : ℝ) ≤ Nat.floor x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
              rw [stepGap_ge (h1n.trans (hfxz ▸ Nat.floor_le hz0)),
                stepGap_ge (h1n.trans (Nat.floor_le hx0)), hfxz]
        exact lt_of_le_of_lt hle hy
  · rw [hdom] at hx; simp only [Set.mem_Ici] at hx; linarith [stepGap_real_le_self hx]

theorem concaveEnvReal_stepGapUtility {x : ℝ} (hx : 0 ≤ x) :
    concaveEnvReal stepGapUtility x = x := by
  have hU := isAdmissibleUtility_stepGapUtility
  have hdom : effDom stepGapUtility = Set.Ici 0 := effDom_stepGapUtility
  have hxdom : x ∈ effDom stepGapUtility := by rw [hdom]; exact hx
  refine le_antisymm (concaveEnvReal_le_of_concaveOn hU (h := fun z ↦ z)
    ⟨hU.convex_effDom, fun u _ v _ a b _ _ _ ↦ by simp [smul_eq_mul]⟩
    (fun z hz ↦ stepGap_real_le_self (by rw [hdom] at hz; exact hz)) x hxdom) ?_
  have hle1 : (x : EReal) ≤ concaveEnv stepGapUtility x := by
    refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    rcases le_or_gt 1 y with hy1 | hy1
    · have hV : utilityConj stepGapUtility y ≤ (0 : EReal) := by
        rw [utilityConj_le_iff]; intro z hz
        have hz0 : 0 ≤ z := by rw [hdom] at hz; exact Set.mem_Ici.1 hz
        rw [← hU.coe_realVal_eq hz, ← EReal.coe_sub]
        change ((realVal stepGapUtility z - z * y : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff]; nlinarith [stepGap_real_le_self hz0]
      have hy0 : (0 : EReal) ≤ utilityConj stepGapUtility y := by
        simpa [stepGap_zero le_rfl one_pos] using
          sub_le_utilityConj (U := stepGapUtility) (x := 0) (by rw [hdom]; simp) y
      rw [le_antisymm hV hy0, zero_add, EReal.coe_le_coe_iff]
      exact le_mul_of_one_le_right hx hy1
    · have htop : utilityConj stepGapUtility y = ⊤ := by
        rw [EReal.eq_top_iff_forall_lt]; intro M
        obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1) / (1 - y))
        let N : ℕ := max n 2
        have hN1 : (1 : ℝ) ≤ N := by
          exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (le_max_right n 2)
        have hNpos : (0 : ℝ) < N := by positivity
        have hNdom : (N : ℝ) ∈ effDom stepGapUtility := by rw [hdom]; exact hNpos.le
        have hsub := sub_le_utilityConj hNdom y
        rw [← hU.coe_realVal_eq hNdom, ← EReal.coe_sub] at hsub
        have hval : realVal stepGapUtility N - N * y = (N : ℝ) * (1 - y) - 1 / (N : ℝ) := by
          rw [stepGap_real_ge hN1, Nat.floor_natCast]; ring
        have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left n 2
        have hmul := (div_lt_iff₀ (sub_pos.2 hy1)).1 (lt_of_lt_of_le hn hnN)
        have hinv : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN1 hNpos.le
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) (hval ▸ hsub)
      rw [htop, EReal.top_add_coe]; exact le_top
  rw [← coe_concaveEnvReal_eq hU hxdom, EReal.coe_le_coe_iff] at hle1; exact hle1

theorem concavificationGap_stepGapUtility : concavificationGap stepGapUtility = Set.Ioi 0 := by
  have hU := isAdmissibleUtility_stepGapUtility
  ext x
  refine ⟨fun hx ↦ concavificationGap_subset_Ioi hU hx, fun hx ↦ ?_⟩
  have hxdom : x ∈ effDom stepGapUtility := by rw [effDom_stepGapUtility]; exact hx.le
  rw [mem_concavificationGap_iff, ← hU.coe_realVal_eq hxdom, ← coe_concaveEnvReal_eq hU hxdom,
    EReal.coe_lt_coe_iff, concaveEnvReal_stepGapUtility hx.le]
  by_cases hx1 : x < 1
  · rw [stepGap_real_zero hx.le hx1]; exact hx
  · have h1 := le_of_not_gt hx1; rw [stepGap_real_ge h1]
    have hn : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx.le
    have hn1 : (1 : ℝ) ≤ Nat.floor x := by exact_mod_cast Nat.floor_pos.2 h1
    linarith [show (0 : ℝ) < 1 / (Nat.floor x : ℝ) by positivity]

theorem not_exists_bounded_disjoint_Ioo_stepGapUtility :
    ¬ ∃ a b : ℕ → ℝ, (∀ k, a k ≤ b k) ∧
        Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
        concavificationGap stepGapUtility = ⋃ k, Set.Ioo (a k) (b k) := by
  rintro ⟨a, b, _, hdisj, hunion⟩
  rw [concavificationGap_stepGapUtility] at hunion
  have hconn : IsPreconnected (Set.Ioi (0 : ℝ)) := isPreconnected_Ioi
  rw [hunion] at hconn
  have h1 : (1 : ℝ) ∈ ⋃ k, Set.Ioo (a k) (b k) := by rw [← hunion]; norm_num
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h1
  have hunion_split : ⋃ j, Set.Ioo (a j) (b j) ⊆
      Set.Ioo (a k) (b k) ∪ ⋃ j ∈ ({k}ᶜ : Set ℕ), Set.Ioo (a j) (b j) := fun z hz ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hz
    exact if hjk : j = k then Or.inl (hjk ▸ hj)
      else Or.inr (Set.mem_biUnion (by simpa using hjk) hj)
  have h2 : max (b k + 1) 1 ∈ ⋃ j, Set.Ioo (a j) (b j) := by
    rw [← hunion]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h2other : max (b k + 1) 1 ∈ ⋃ j ∈ ({k}ᶜ : Set ℕ), Set.Ioo (a j) (b j) := by
    rcases hunion_split h2 with hmem | hmem
    · exact absurd hmem.2 (not_lt_of_ge (by linarith [le_max_left (b k + 1) 1]))
    · exact hmem
  obtain ⟨z, -, hzk, hzo⟩ := hconn (Set.Ioo (a k) (b k))
    (⋃ j ∈ ({k}ᶜ : Set ℕ), Set.Ioo (a j) (b j)) isOpen_Ioo
    (isOpen_biUnion fun j _ ↦ isOpen_Ioo) hunion_split ⟨1, h1, hk⟩ ⟨_, h2, h2other⟩
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, exists_prop] at hzo
  obtain ⟨j, hjk, hzj⟩ := hzo
  exact (hdisj (Ne.symm hjk)).le_bot ⟨hzk, hzj⟩

end ConcavificationGap

attribute [nolint defsWithUnderscore]
  effDom realVal utilityConj utilityConjReal concaveEnv concaveEnvReal concavificationGap
  stepGapUtility

end Papers.arxiv_2604_14924
