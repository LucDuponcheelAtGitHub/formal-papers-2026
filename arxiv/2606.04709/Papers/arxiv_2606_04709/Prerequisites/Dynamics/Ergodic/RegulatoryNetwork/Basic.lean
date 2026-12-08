/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "A Bias-Corrected Weighted
   Logistic Model for Gene Regulatory Networks: Functional Equivalence with the
   Product-of-Logistics and Comparison with Weighted-Sum Formulations", arXiv:2606.04709,
   https://arxiv.org/abs/2606.04709. Original paper copyright (c) 2026 Ismail Belgacem, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Gene Regulatory Network Carriers, Logistic Building Blocks, and Regulatory Models

Reusable foundations for continuous-state gene regulatory networks (GRNs) on an arbitrary index
type `ι`: the signed-interaction network carrier `RegulatoryNetwork`, its combinatorial
activator/repressor structure, the increasing and decreasing logistic regulatory building blocks
with their calculus API, recursive Boolean regulatory expressions `RegExpr`, and the
product-of-logistics and weighted-logistic regulatory models and ODE vector fields. All definitions
and theorems are established unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Dynamics.RegulatoryNetwork`: signed gene regulatory network carrier `(κ, γ, lam, w, θ)` on an
  index type `ι`, with standing predicates `HasPosParams` and `IsUnitMagnitude`, finite regulator
  sets `activators`, `repressors`, `regulators`, `inDegree`, `scaledInput`, `IsCriticalPointAt`,
  `criticalPointConfig`, and reparametrizations `withSteepness` and `withθ`.
- `Dynamics.logisticAct`, `Dynamics.logisticRep`: increasing and decreasing logistic activation
  and repression building blocks `σ(λ (x - θ))` and `σ(λ (θ - x))`.
- `Dynamics.RegExpr`, `Dynamics.RegExpr.eval`, `Dynamics.RegExpr.evalBool`,
  `Dynamics.RegExpr.IsProper`, `Dynamics.RegExpr.MatchesBoolState`, `Dynamics.deMorganOr`:
  recursive Boolean regulatory expressions with continuous sigmoidal semantics, classical Boolean
  evaluation, properness, and De Morgan OR aggregation.
- `Dynamics.RegulatoryNetwork.prodReg`, `Dynamics.RegulatoryNetwork.prodVecField`,
  `Dynamics.RegulatoryNetwork.weightedSum`, `Dynamics.RegulatoryNetwork.wgtReg`,
  `Dynamics.RegulatoryNetwork.wgtVecField`: product-of-logistics and weighted-logistic regulatory
  response functions and ODE vector fields.

## Main results

- `Dynamics.RegulatoryNetwork.isUnitMagnitude_iff_eq_one_or_neg_one`,
  `Dynamics.RegulatoryNetwork.disjoint_activators_repressors`,
  `Dynamics.RegulatoryNetwork.activators_union_repressors_eq_regulators`,
  `Dynamics.RegulatoryNetwork.inDegree_eq_add_card`,
  `Dynamics.RegulatoryNetwork.isCriticalPointAt_criticalPointConfig`: combinatorial partition,
  in-degree decomposition, critical-point consistency, and reparametrization invariance.
- `Dynamics.logisticAct_eq_one_div`, `Dynamics.logisticRep_eq_one_div_exp_pos`,
  `Dynamics.logisticRep_eq_one_sub_logisticAct`, `Dynamics.logisticAct_pos`,
  `Dynamics.logisticAct_lt_one`, `Dynamics.logisticRep_pos`, `Dynamics.logisticRep_lt_one`,
  `Dynamics.logisticAct_at_threshold`, `Dynamics.logisticRep_at_threshold`,
  `Dynamics.contDiff_logisticAct`, `Dynamics.contDiff_logisticRep`,
  `Dynamics.hasDerivAt_logisticAct`, `Dynamics.hasDerivAt_logisticRep`,
  `Dynamics.abs_deriv_logisticAct_le`, `Dynamics.abs_deriv_logisticRep_le`,
  `Dynamics.hasDerivAt_primitive_logisticAct`, `Dynamics.logisticAct_logit_inv`,
  `Dynamics.logisticAct_zero_pos`, `Dynamics.deriv_logisticAct_at_threshold`,
  `Dynamics.deriv_logisticAct_at_threshold_eq_hill_slope`: explicit exponential formulas, range
  and threshold identities, global smoothness, derivatives, uniform slope bounds, antiderivative,
  logit inversion, and Hill-slope matching.
- `Dynamics.exists_regulatoryNetwork_hasPosParams_isUnitMagnitude_witness`,
  `Dynamics.exists_regExpr_isProper_matchesBoolState_witness`: non-degenerate two-gene witnesses
  for regulatory networks and Boolean regulatory expressions.

## References

- L. Glass and S. A. Kauffman, *The logical analysis of continuous, non-linear biochemical control
  networks*, J. Theor. Biol. **39** (1973), no. 1, 103–129.
- R. Thomas, *Boolean formalization of genetic control circuits*, J. Theor. Biol. **42** (1973),
  no. 3, 563–585.
- J. J. Hopfield, *Neurons with graded response have collective computational properties like those
  of two-state neurons*, Proc. Natl. Acad. Sci. U.S.A. **81** (1984), no. 10, 3088–3092.

## Tags

gene regulatory network, logistic sigmoid, Boolean regulatory expression, vector field
-/

public section

open scoped BigOperators

namespace Dynamics

/-! ### 1. Regulatory Network Carrier and Combinatorial Structure -/

/-- A gene regulatory network indexed by `ι` with synthesis rates `κ`, degradation rates `γ`,
steepness `lam` (`λ`), signed interaction weights `w`, and regulator-specific thresholds `θ`. -/
@[ext]
structure RegulatoryNetwork (ι : Type*) where
  /-- Maximal synthesis rate `κ_i` of gene `i`. -/
  κ : ι → ℝ
  /-- Linear degradation rate `γ_i` of gene `i`. -/
  γ : ι → ℝ
  /-- Logistic steepness `λ`. -/
  lam : ℝ
  /-- Signed interaction weight matrix `w_{ij}` (`> 0` activation, `< 0` repression, `0` none). -/
  w : Matrix ι ι ℝ
  /-- Regulator-specific threshold matrix `θ_{ij}`. -/
  θ : Matrix ι ι ℝ

namespace RegulatoryNetwork

section BasicPredicates

variable {ι : Type*} (G : RegulatoryNetwork ι)

/-- Standing strict positivity condition `λ > 0`, `κ_i > 0`, `γ_i > 0`, and `θ_{ij} > 0`. -/
@[expose] def HasPosParams : Prop :=
  0 < G.lam ∧ (∀ i, 0 < G.κ i) ∧ (∀ i, 0 < G.γ i) ∧ (∀ i j, 0 < G.θ i j)

lemma hasPosParams_def :
    G.HasPosParams =
      (0 < G.lam ∧ (∀ i, 0 < G.κ i) ∧ (∀ i, 0 < G.γ i) ∧ (∀ i j, 0 < G.θ i j)) := rfl

@[simp, grind =]
lemma hasPosParams_iff :
    G.HasPosParams ↔
      0 < G.lam ∧ (∀ i, 0 < G.κ i) ∧ (∀ i, 0 < G.γ i) ∧ (∀ i j, 0 < G.θ i j) := Iff.rfl

/-- Unit-magnitude weight convention `|w_{ij}| = 1` on all active regulatory edges `w_{ij} ≠ 0`. -/
@[expose] def IsUnitMagnitude : Prop := ∀ i j, G.w i j ≠ 0 → |G.w i j| = 1

lemma isUnitMagnitude_def : G.IsUnitMagnitude = (∀ i j, G.w i j ≠ 0 → |G.w i j| = 1) := rfl

@[simp, grind =]
lemma isUnitMagnitude_iff : G.IsUnitMagnitude ↔ ∀ i j, G.w i j ≠ 0 → |G.w i j| = 1 := Iff.rfl

/-- Equivalent sign characterization of `IsUnitMagnitude`: every nonzero weight is `1` or `-1`. -/
theorem isUnitMagnitude_iff_eq_one_or_neg_one :
    G.IsUnitMagnitude ↔ ∀ i j, G.w i j ≠ 0 → G.w i j = 1 ∨ G.w i j = -1 := by
  simp only [isUnitMagnitude_iff, abs_eq (zero_le_one' ℝ)]

section FiniteRegulators

variable [Fintype ι]

/-- Finite set `𝒜_i` of activators of gene `i` (`w_{ij} > 0`). -/
noncomputable def activators (i : ι) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ 0 < G.w i j

/-- Finite set `ℛ_i` of repressors of gene `i` (`w_{ij} < 0`). -/
noncomputable def repressors (i : ι) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ G.w i j < 0

/-- Finite set `𝒜_i ∪ ℛ_i` of all active regulators of gene `i` (`w_{ij} ≠ 0`). -/
noncomputable def regulators (i : ι) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ G.w i j ≠ 0

@[simp, grind =]
theorem mem_activators_iff {i j : ι} : j ∈ G.activators i ↔ 0 < G.w i j := by
  classical simp [activators]

@[simp, grind =]
theorem mem_repressors_iff {i j : ι} : j ∈ G.repressors i ↔ G.w i j < 0 := by
  classical simp [repressors]

@[simp, grind =]
theorem mem_regulators_iff {i j : ι} : j ∈ G.regulators i ↔ G.w i j ≠ 0 := by
  classical simp [regulators]

/-- Activator and repressor sets of gene `i` are disjoint. -/
theorem disjoint_activators_repressors (i : ι) :
    Disjoint (G.activators i) (G.repressors i) := by
  rw [Finset.disjoint_left]
  intro j hact hrep
  linarith [G.mem_activators_iff.mp hact, G.mem_repressors_iff.mp hrep]

/-- Every regulator of gene `i` is either an activator or a repressor. -/
@[simp, grind =]
theorem activators_union_repressors_eq_regulators [DecidableEq ι] (i : ι) :
    G.activators i ∪ G.repressors i = G.regulators i := by
  ext j
  simp only [Finset.mem_union, mem_activators_iff, mem_repressors_iff, mem_regulators_iff, ne_eq]
  exact ⟨fun h ↦ by rcases h with h | h <;> linarith, fun h ↦ (lt_or_gt_of_ne h).symm⟩

/-- Total regulator count (in-degree) `m_i = |{j : w_{ij} ≠ 0}|` of gene `i`. -/
noncomputable def inDegree (i : ι) : ℕ := (G.regulators i).card

lemma inDegree_def (i : ι) : G.inDegree i = (G.regulators i).card := by
  unfold inDegree; rfl

/-- The in-degree `m_i` equals `|𝒜_i| + |ℛ_i|`. -/
theorem inDegree_eq_add_card (i : ι) :
    G.inDegree i = (G.activators i).card + (G.repressors i).card := by
  classical
  rw [inDegree_def, ← activators_union_repressors_eq_regulators,
    Finset.card_union_of_disjoint (G.disjoint_activators_repressors i)]

end FiniteRegulators

/-- Scaled regulator input `u_j = w_{ij} λ (x_j - θ_{ij})` for regulator `j` acting on gene `i`. -/
@[expose] def scaledInput (i j : ι) (x : ι → ℝ) : ℝ := G.w i j * G.lam * (x j - G.θ i j)

lemma scaledInput_def (i j : ι) (x : ι → ℝ) :
    G.scaledInput i j x = G.w i j * G.lam * (x j - G.θ i j) := rfl

@[simp, grind =]
lemma scaledInput_apply (i j : ι) (x : ι → ℝ) :
    G.scaledInput i j x = G.w i j * G.lam * (x j - G.θ i j) := rfl

section CriticalPoint

variable [Fintype ι]

/-- A configuration `x` is a critical point for gene `i` if every regulator `j` of `i` sits at its
threshold `θ_{ij}`. -/
@[expose] def IsCriticalPointAt (i : ι) (x : ι → ℝ) : Prop :=
  ∀ j ∈ G.regulators i, x j = G.θ i j

lemma isCriticalPointAt_def (i : ι) (x : ι → ℝ) :
    G.IsCriticalPointAt i x = (∀ j ∈ G.regulators i, x j = G.θ i j) := rfl

@[simp, grind =]
lemma isCriticalPointAt_iff {i : ι} {x : ι → ℝ} :
    G.IsCriticalPointAt i x ↔ ∀ j ∈ G.regulators i, x j = G.θ i j := Iff.rfl

end CriticalPoint

/-- Canonical critical-point state `j ↦ θ_{ij}` for gene `i`. -/
@[expose] def criticalPointConfig (i : ι) : ι → ℝ := fun j ↦ G.θ i j

lemma criticalPointConfig_def (i : ι) : G.criticalPointConfig i = fun j ↦ G.θ i j := rfl

@[simp, grind =]
lemma criticalPointConfig_apply (i j : ι) : G.criticalPointConfig i j = G.θ i j := rfl

/-- The canonical threshold vector `criticalPointConfig i` is a critical point for gene `i`. -/
theorem isCriticalPointAt_criticalPointConfig [Fintype ι] (i : ι) :
    G.IsCriticalPointAt i (G.criticalPointConfig i) := fun _ _ ↦ rfl

/-- Copy of `G` with logistic steepness replaced by `lam'`, preserving kinetics and topology. -/
@[expose] def withSteepness (lam' : ℝ) : RegulatoryNetwork ι := { G with lam := lam' }

lemma withSteepness_def (lam' : ℝ) : G.withSteepness lam' = { G with lam := lam' } := rfl

@[simp, grind =] lemma κ_withSteepness (lam' : ℝ) : (G.withSteepness lam').κ = G.κ := rfl

@[simp, grind =] lemma γ_withSteepness (lam' : ℝ) : (G.withSteepness lam').γ = G.γ := rfl

@[simp, grind =] lemma lam_withSteepness (lam' : ℝ) : (G.withSteepness lam').lam = lam' := rfl

@[simp, grind =] lemma w_withSteepness (lam' : ℝ) : (G.withSteepness lam').w = G.w := rfl

@[simp, grind =] lemma θ_withSteepness (lam' : ℝ) : (G.withSteepness lam').θ = G.θ := rfl

section WithSteepnessFinite

variable [Fintype ι]

@[simp, grind =] lemma activators_withSteepness (lam' : ℝ) (i : ι) :
    (G.withSteepness lam').activators i = G.activators i := by
  ext j; simp only [mem_activators_iff, w_withSteepness]

@[simp, grind =] lemma repressors_withSteepness (lam' : ℝ) (i : ι) :
    (G.withSteepness lam').repressors i = G.repressors i := by
  ext j; simp only [mem_repressors_iff, w_withSteepness]

@[simp, grind =] lemma regulators_withSteepness (lam' : ℝ) (i : ι) :
    (G.withSteepness lam').regulators i = G.regulators i := by
  ext j; simp only [mem_regulators_iff, w_withSteepness]

@[simp, grind =] lemma inDegree_withSteepness (lam' : ℝ) (i : ι) :
    (G.withSteepness lam').inDegree i = G.inDegree i := by
  simp only [inDegree_def, regulators_withSteepness]

end WithSteepnessFinite

/-- Copy of `G` with threshold matrix replaced by `θ'`, preserving kinetics and topology. -/
@[expose] def withθ (θ' : Matrix ι ι ℝ) : RegulatoryNetwork ι := { G with θ := θ' }

lemma withθ_def (θ' : Matrix ι ι ℝ) : G.withθ θ' = { G with θ := θ' } := rfl

@[simp, grind =] lemma κ_withθ (θ' : Matrix ι ι ℝ) : (G.withθ θ').κ = G.κ := rfl

@[simp, grind =] lemma γ_withθ (θ' : Matrix ι ι ℝ) : (G.withθ θ').γ = G.γ := rfl

@[simp, grind =] lemma lam_withθ (θ' : Matrix ι ι ℝ) : (G.withθ θ').lam = G.lam := rfl

@[simp, grind =] lemma w_withθ (θ' : Matrix ι ι ℝ) : (G.withθ θ').w = G.w := rfl

@[simp, grind =] lemma θ_withθ (θ' : Matrix ι ι ℝ) : (G.withθ θ').θ = θ' := rfl

section WithθFinite

variable [Fintype ι]

@[simp, grind =] lemma activators_withθ (θ' : Matrix ι ι ℝ) (i : ι) :
    (G.withθ θ').activators i = G.activators i := by
  ext j; simp only [mem_activators_iff, w_withθ]

@[simp, grind =] lemma repressors_withθ (θ' : Matrix ι ι ℝ) (i : ι) :
    (G.withθ θ').repressors i = G.repressors i := by
  ext j; simp only [mem_repressors_iff, w_withθ]

@[simp, grind =] lemma regulators_withθ (θ' : Matrix ι ι ℝ) (i : ι) :
    (G.withθ θ').regulators i = G.regulators i := by
  ext j; simp only [mem_regulators_iff, w_withθ]

@[simp, grind =] lemma inDegree_withθ (θ' : Matrix ι ι ℝ) (i : ι) :
    (G.withθ θ').inDegree i = G.inDegree i := by
  simp only [inDegree_def, regulators_withθ]

end WithθFinite

end BasicPredicates

end RegulatoryNetwork

/-! ### 2. Logistic Activation and Repression Building Blocks -/

section LogisticBlocks

private lemma sigmoid_mul_one_sub_le_quarter (z : ℝ) :
    Real.sigmoid z * (1 - Real.sigmoid z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]

private lemma hasDerivAt_sigmoid_linear (a θ x : ℝ) :
    HasDerivAt (fun y ↦ Real.sigmoid (a * (y - θ)))
      (a * Real.sigmoid (a * (x - θ)) * (1 - Real.sigmoid (a * (x - θ)))) x := by
  have hlin : HasDerivAt (fun y ↦ a * (y - θ)) a x := by
    simpa using ((hasDerivAt_id x).sub_const θ).const_mul a
  have hcomp := (Real.hasDerivAt_sigmoid (a * (x - θ))).comp x hlin
  exact hcomp.congr_deriv (by ring)

private lemma abs_mul_sigmoid_mul_one_sub_le {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ) :
    |lam * Real.sigmoid z * (1 - Real.sigmoid z)| ≤ lam / 4 := by
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hlam (Real.sigmoid_pos z).le)
    (sub_nonneg.mpr (Real.sigmoid_lt_one z).le))]
  nlinarith [sigmoid_mul_one_sub_le_quarter z]

/-- Increasing logistic regulatory function `f⁺(x, θ, λ) = σ(λ(x - θ))` modeling activation. -/
@[expose] noncomputable def logisticAct (x θ lam : ℝ) : ℝ := Real.sigmoid (lam * (x - θ))

lemma logisticAct_def (x θ lam : ℝ) : logisticAct x θ lam = Real.sigmoid (lam * (x - θ)) := rfl

/-- Decreasing logistic regulatory function `f⁻(x, θ, λ) = σ(λ(θ - x))` modeling repression. -/
@[expose] noncomputable def logisticRep (x θ lam : ℝ) : ℝ := Real.sigmoid (lam * (θ - x))

lemma logisticRep_def (x θ lam : ℝ) : logisticRep x θ lam = Real.sigmoid (lam * (θ - x)) := rfl

/-- Explicit rational-exponential formula `f⁺(x, θ, λ) = 1 / (1 + exp (-λ(x - θ)))`. -/
theorem logisticAct_eq_one_div (x θ lam : ℝ) :
    logisticAct x θ lam = 1 / (1 + Real.exp (-lam * (x - θ))) := by
  rw [logisticAct_def, Real.sigmoid_def, one_div, show -(lam * (x - θ)) = -lam * (x - θ) by ring]

/-- Explicit rational-exponential formula `f⁻(x, θ, λ) = 1 / (1 + exp (λ(x - θ)))`. -/
theorem logisticRep_eq_one_div_exp_pos (x θ lam : ℝ) :
    logisticRep x θ lam = 1 / (1 + Real.exp (lam * (x - θ))) := by
  rw [logisticRep_def, Real.sigmoid_def, one_div, show -(lam * (θ - x)) = lam * (x - θ) by ring]

/-- Complementarity identity `f⁻(x, θ, λ) = 1 - f⁺(x, θ, λ)`. -/
@[simp, grind =]
theorem logisticRep_eq_one_sub_logisticAct (x θ lam : ℝ) :
    logisticRep x θ lam = 1 - logisticAct x θ lam := by
  rw [logisticRep_def, logisticAct_def, show lam * (θ - x) = -(lam * (x - θ)) by ring,
    Real.sigmoid_neg]

/-- Strict positivity `0 < f⁺(x, θ, λ)`. -/
theorem logisticAct_pos (x θ lam : ℝ) : 0 < logisticAct x θ lam := Real.sigmoid_pos _

/-- Upper bound `f⁺(x, θ, λ) < 1`. -/
theorem logisticAct_lt_one (x θ lam : ℝ) : logisticAct x θ lam < 1 := Real.sigmoid_lt_one _

/-- Strict positivity `0 < f⁻(x, θ, λ)`. -/
theorem logisticRep_pos (x θ lam : ℝ) : 0 < logisticRep x θ lam := Real.sigmoid_pos _

/-- Upper bound `f⁻(x, θ, λ) < 1`. -/
theorem logisticRep_lt_one (x θ lam : ℝ) : logisticRep x θ lam < 1 := Real.sigmoid_lt_one _

/-- At the threshold `x = θ`, the increasing logistic function evaluates to `1 / 2`. -/
@[simp, grind =]
theorem logisticAct_at_threshold (θ lam : ℝ) : logisticAct θ θ lam = 1 / 2 := by
  rw [logisticAct_def, sub_self, mul_zero, Real.sigmoid_zero]; norm_num

/-- At the threshold `x = θ`, the decreasing logistic function evaluates to `1 / 2`. -/
@[grind =]
theorem logisticRep_at_threshold (θ lam : ℝ) : logisticRep θ θ lam = 1 / 2 := by
  rw [logisticRep_def, sub_self, mul_zero, Real.sigmoid_zero]; norm_num

/-- Global smoothness of `x ↦ logisticAct x θ lam` of every order `k : WithTop ℕ∞`. -/
theorem contDiff_logisticAct (θ lam : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x ↦ logisticAct x θ lam) :=
  (contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- Global smoothness of `x ↦ logisticRep x θ lam` of every order `k : WithTop ℕ∞`. -/
theorem contDiff_logisticRep (θ lam : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x ↦ logisticRep x θ lam) :=
  (contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

/-- Self-referential derivative `∂_x f⁺ = λ f⁺ (1 - f⁺)`. -/
theorem hasDerivAt_logisticAct (x θ lam : ℝ) :
    HasDerivAt (fun y ↦ logisticAct y θ lam)
      (lam * logisticAct x θ lam * (1 - logisticAct x θ lam)) x :=
  hasDerivAt_sigmoid_linear lam θ x

/-- Self-referential derivative `∂_x f⁻ = -λ f⁻ (1 - f⁻)`. -/
theorem hasDerivAt_logisticRep (x θ lam : ℝ) :
    HasDerivAt (fun y ↦ logisticRep y θ lam)
      (-lam * logisticRep x θ lam * (1 - logisticRep x θ lam)) x := by
  have h := hasDerivAt_sigmoid_linear (-lam) θ x
  simpa only [logisticRep, neg_mul, ← mul_neg, neg_sub] using h

/-- Uniform derivative bound `|∂_x f⁺(x, θ, λ)| ≤ λ / 4` for `0 ≤ λ`. -/
theorem abs_deriv_logisticAct_le {lam : ℝ} (hlam : 0 ≤ lam) (x θ : ℝ) :
    |deriv (fun y ↦ logisticAct y θ lam) x| ≤ lam / 4 := by
  rw [(hasDerivAt_logisticAct x θ lam).deriv, logisticAct_def]
  exact abs_mul_sigmoid_mul_one_sub_le hlam (lam * (x - θ))

/-- Uniform derivative bound `|∂_x f⁻(x, θ, λ)| ≤ λ / 4` for `0 ≤ λ`. -/
theorem abs_deriv_logisticRep_le {lam : ℝ} (hlam : 0 ≤ lam) (x θ : ℝ) :
    |deriv (fun y ↦ logisticRep y θ lam) x| ≤ lam / 4 := by
  rw [(hasDerivAt_logisticRep x θ lam).deriv,
    show -lam * logisticRep x θ lam * (1 - logisticRep x θ lam) =
      -(lam * logisticRep x θ lam * (1 - logisticRep x θ lam)) by ring,
    abs_neg, logisticRep_def]
  exact abs_mul_sigmoid_mul_one_sub_le hlam (lam * (θ - x))

/-- Elementary antiderivative `(d/dx) (λ⁻¹ log (1 + exp (λ(x - θ)))) = f⁺(x, θ, λ)` for `λ ≠ 0`. -/
theorem hasDerivAt_primitive_logisticAct {lam : ℝ} (hlam : lam ≠ 0) (x θ : ℝ) :
    HasDerivAt (fun y ↦ lam⁻¹ * Real.log (1 + Real.exp (lam * (y - θ))))
      (logisticAct x θ lam) x := by
  have hlin : HasDerivAt (fun y ↦ lam * (y - θ)) lam x := by
    simpa using ((hasDerivAt_id x).sub_const θ).const_mul lam
  have hcomp := (Real.hasDerivAt_log_one_add_exp (lam * (x - θ))).comp x hlin
  change HasDerivAt (fun y ↦ lam⁻¹ * ((fun z ↦ Real.log (1 + Real.exp z)) ∘
      fun y ↦ lam * (y - θ)) y) (logisticAct x θ lam) x
  exact (hcomp.const_mul lam⁻¹).congr_deriv (by rw [logisticAct_def]; field_simp)

/-- Closed-form logit inversion for `logisticAct` on `(0, 1)` when `λ ≠ 0`. -/
theorem logisticAct_logit_inv {u θ lam : ℝ} (hlam : lam ≠ 0) (hu0 : 0 < u) (hu1 : u < 1) :
    logisticAct (θ + lam⁻¹ * Real.log (u / (1 - u))) θ lam = u := by
  rw [logisticAct_def, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul]
  exact Real.sigmoid_log_div_one_sub hu0 hu1

/-- Basal expression identity `f⁺(0, θ, λ) = 1 / (1 + exp (λ θ)) > 0`. -/
theorem logisticAct_zero_pos (θ lam : ℝ) :
    logisticAct 0 θ lam = 1 / (1 + Real.exp (lam * θ)) ∧ 0 < logisticAct 0 θ lam :=
  ⟨by rw [logisticAct_eq_one_div]; ring_nf, logisticAct_pos 0 θ lam⟩

/-- Slope at the half-maximal threshold: `∂_x f⁺(θ, θ, λ) = λ / 4`. -/
theorem deriv_logisticAct_at_threshold (θ lam : ℝ) :
    deriv (fun x ↦ logisticAct x θ lam) θ = lam / 4 := by
  rw [(hasDerivAt_logisticAct θ θ lam).deriv, logisticAct_at_threshold]; ring

/-- Half-maximal slope matching with the Hill function `x^r / (θ^r + x^r)`: choosing `λ = r / θ`
for `θ ≠ 0` yields `∂_x f⁺(θ, θ, r / θ) = r / (4 θ)`. -/
theorem deriv_logisticAct_at_threshold_eq_hill_slope (r θ : ℝ) :
    deriv (fun x ↦ logisticAct x θ (r / θ)) θ = r / (4 * θ) := by
  rw [deriv_logisticAct_at_threshold]; ring

end LogisticBlocks

/-! ### 3. Boolean Regulatory Expressions and Regulatory Models -/

/-- Recursive syntax of multi-gene Boolean regulatory rules with literal thresholds. -/
inductive RegExpr (ι : Type*) where
  /-- Positive literal `x_j` with activation threshold `θ`. -/
  | posLit (j : ι) (θ : ℝ)
  /-- Logical negation `¬ e` (repression). -/
  | not (e : RegExpr ι)
  /-- Conjunction `⋀_l L_l` (cooperative AND co-regulation). -/
  | conj (es : List (RegExpr ι))
  /-- Disjunction `⋁_l C_l` (independent OR activation via De Morgan product). -/
  | disj (es : List (RegExpr ι))

namespace RegExpr

section Eval

variable {ι : Type*}

/-- Continuous-state sigmoidal evaluation `Φ(e)` of a Boolean regulatory expression `e`. -/
@[expose] noncomputable def eval (lam : ℝ) (x : ι → ℝ) : RegExpr ι → ℝ
  | posLit j θ => logisticAct (x j) θ lam
  | not e => 1 - eval lam x e
  | conj es => (es.map (eval lam x)).prod
  | disj es => 1 - (es.map fun e ↦ 1 - eval lam x e).prod

@[simp, grind =] lemma eval_posLit (lam : ℝ) (x : ι → ℝ) (j : ι) (θ : ℝ) :
    (posLit j θ).eval lam x = logisticAct (x j) θ lam := by simp only [eval]

@[simp, grind =] lemma eval_not (lam : ℝ) (x : ι → ℝ) (e : RegExpr ι) :
    (not e).eval lam x = 1 - e.eval lam x := by simp only [eval]

@[simp, grind =] lemma eval_conj (lam : ℝ) (x : ι → ℝ) (es : List (RegExpr ι)) :
    (conj es).eval lam x = (es.map (eval lam x)).prod := by simp only [eval]

/-- De Morgan product formula for `OR`: `Φ(⋁_l C_l) = 1 - ∏_l (1 - Φ(C_l))`. -/
@[simp, grind =]
theorem eval_disj (lam : ℝ) (x : ι → ℝ) (es : List (RegExpr ι)) :
    (disj es).eval lam x = 1 - (es.map fun e ↦ 1 - e.eval lam x).prod := by simp only [eval]

/-- Classical Boolean truth-value evaluation of `RegExpr ι`. -/
@[expose] def evalBool (b : ι → Bool) : RegExpr ι → Bool
  | posLit j _ => b j
  | not e => !evalBool b e
  | conj es => es.all (evalBool b)
  | disj es => es.any (evalBool b)

@[simp, grind =] lemma evalBool_posLit (b : ι → Bool) (j : ι) (θ : ℝ) :
    (posLit j θ).evalBool b = b j := by simp only [evalBool]

@[simp, grind =] lemma evalBool_not (b : ι → Bool) (e : RegExpr ι) :
    (not e).evalBool b = !e.evalBool b := by simp only [evalBool]

@[simp, grind =] lemma evalBool_conj (b : ι → Bool) (es : List (RegExpr ι)) :
    (conj es).evalBool b = es.all (evalBool b) := by simp only [evalBool]

@[simp, grind =] lemma evalBool_disj (b : ι → Bool) (es : List (RegExpr ι)) :
    (disj es).evalBool b = es.any (evalBool b) := by simp only [evalBool]

/-- Predicate asserting that every conjunction and disjunction node in `e` is non-empty,
excluding constant `0`/`1` empty products so that `Φ(e)` takes values strictly in `(0, 1)`. -/
@[expose] def IsProper : RegExpr ι → Prop
  | posLit _ _ => True
  | not e => IsProper e
  | conj es => es ≠ [] ∧ ∀ e ∈ es, IsProper e
  | disj es => es ≠ [] ∧ ∀ e ∈ es, IsProper e

@[simp] lemma isProper_posLit (j : ι) (θ : ℝ) : (posLit j θ).IsProper ↔ True := by
  simp only [IsProper]

@[simp] lemma isProper_not (e : RegExpr ι) : (not e).IsProper ↔ e.IsProper := by
  simp only [IsProper]

@[simp] lemma isProper_conj (es : List (RegExpr ι)) :
    (conj es).IsProper ↔ es ≠ [] ∧ ∀ e ∈ es, e.IsProper := by simp only [IsProper]

@[simp] lemma isProper_disj (es : List (RegExpr ι)) :
    (disj es).IsProper ↔ es ≠ [] ∧ ∀ e ∈ es, e.IsProper := by simp only [IsProper]

/-- Recursive predicate asserting that at state `x`, every literal `(j, θ)` occurring in `e` lies
strictly on the side of `θ` prescribed by the Boolean valuation `b j`. -/
@[expose] def MatchesBoolState (x : ι → ℝ) (b : ι → Bool) : RegExpr ι → Prop
  | posLit j θ => if b j then θ < x j else x j < θ
  | not e => MatchesBoolState x b e
  | conj es => ∀ e ∈ es, MatchesBoolState x b e
  | disj es => ∀ e ∈ es, MatchesBoolState x b e

@[simp] lemma matchesBoolState_posLit (x : ι → ℝ) (b : ι → Bool) (j : ι) (θ : ℝ) :
    (posLit j θ).MatchesBoolState x b ↔ (if b j then θ < x j else x j < θ) := by
  simp only [MatchesBoolState]

@[simp] lemma matchesBoolState_not (x : ι → ℝ) (b : ι → Bool) (e : RegExpr ι) :
    (not e).MatchesBoolState x b ↔ e.MatchesBoolState x b := by simp only [MatchesBoolState]

@[simp] lemma matchesBoolState_conj (x : ι → ℝ) (b : ι → Bool) (es : List (RegExpr ι)) :
    (conj es).MatchesBoolState x b ↔ ∀ e ∈ es, e.MatchesBoolState x b := by
  simp only [MatchesBoolState]

@[simp] lemma matchesBoolState_disj (x : ι → ℝ) (b : ι → Bool) (es : List (RegExpr ι)) :
    (disj es).MatchesBoolState x b ↔ ∀ e ∈ es, e.MatchesBoolState x b := by
  simp only [MatchesBoolState]

end Eval

end RegExpr

/-- Finite-set De Morgan OR aggregator `1 - ∏_{l ∈ s} (1 - p l)` for independent pathways. -/
@[expose] def deMorganOr {ι : Type*} (s : Finset ι) (p : ι → ℝ) : ℝ := 1 - ∏ l ∈ s, (1 - p l)

lemma deMorganOr_def {ι : Type*} (s : Finset ι) (p : ι → ℝ) :
    deMorganOr s p = 1 - ∏ l ∈ s, (1 - p l) := rfl

namespace RegulatoryNetwork

section Models

variable {ι : Type*} [Fintype ι] (G : RegulatoryNetwork ι)

/-- Product-of-logistics regulatory function `f_i^{prod}(x)` combining activator factors `f⁺` and
repressor factors `f⁻` multiplicatively. -/
@[expose] noncomputable def prodReg (i : ι) (x : ι → ℝ) : ℝ :=
  (∏ j ∈ G.activators i, logisticAct (x j) (G.θ i j) G.lam) *
    (∏ k ∈ G.repressors i, logisticRep (x k) (G.θ i k) G.lam)

lemma prodReg_def (i : ι) (x : ι → ℝ) :
    G.prodReg i x =
      (∏ j ∈ G.activators i, logisticAct (x j) (G.θ i j) G.lam) *
        (∏ k ∈ G.repressors i, logisticRep (x k) (G.θ i k) G.lam) := rfl

/-- Product-of-logistics ODE right-hand side `F_i^{prod}(x) = κ_i f_i^{prod}(x) - γ_i x_i`. -/
@[expose] noncomputable def prodVecField (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ G.κ i * G.prodReg i x - G.γ i * x i

lemma prodVecField_def (x : ι → ℝ) :
    G.prodVecField x = fun i ↦ G.κ i * G.prodReg i x - G.γ i * x i := rfl

@[simp, grind =]
lemma prodVecField_apply (x : ι → ℝ) (i : ι) :
    G.prodVecField x i = G.κ i * G.prodReg i x - G.γ i * x i := rfl

/-- Signed regulator displacement sum `S_i(x) = ∑_j w_{ij} (x_j - θ_{ij})`. -/
@[expose] def weightedSum (i : ι) (x : ι → ℝ) : ℝ := ∑ j, G.w i j * (x j - G.θ i j)

lemma weightedSum_def (i : ι) (x : ι → ℝ) :
    G.weightedSum i x = ∑ j, G.w i j * (x j - G.θ i j) := rfl

@[simp, grind =]
lemma weightedSum_withSteepness (lam' : ℝ) (i : ι) (x : ι → ℝ) :
    (G.withSteepness lam').weightedSum i x = G.weightedSum i x := rfl

/-- Unified unbiased weighted-logistic regulatory function `f_i^{wgt}(x) = σ(λ S_i(x))`. -/
@[expose] noncomputable def wgtReg (i : ι) (x : ι → ℝ) : ℝ :=
  Real.sigmoid (G.lam * G.weightedSum i x)

lemma wgtReg_def (i : ι) (x : ι → ℝ) :
    G.wgtReg i x = Real.sigmoid (G.lam * G.weightedSum i x) := rfl

/-- Unified unbiased weighted-logistic ODE right-hand side `κ_i f_i^{wgt}(x) - γ_i x_i`. -/
@[expose] noncomputable def wgtVecField (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ G.κ i * G.wgtReg i x - G.γ i * x i

lemma wgtVecField_def (x : ι → ℝ) :
    G.wgtVecField x = fun i ↦ G.κ i * G.wgtReg i x - G.γ i * x i := rfl

@[simp, grind =]
lemma wgtVecField_apply (x : ι → ℝ) (i : ι) :
    G.wgtVecField x i = G.κ i * G.wgtReg i x - G.γ i * x i := rfl

end Models

end RegulatoryNetwork

/-! ### 4. Non-Degeneracy Witnesses -/

/-- Explicit two-gene regulatory network satisfying positivity, unit-magnitude weights, non-empty
activator and repressor sets at gene `0`, critical-point consistency, and strictly positive
product-of-logistics and weighted-logistic regulatory outputs. -/
theorem exists_regulatoryNetwork_hasPosParams_isUnitMagnitude_witness :
    ∃ G : RegulatoryNetwork (Fin 2),
      G.HasPosParams ∧ G.IsUnitMagnitude ∧ G.activators 0 = {0} ∧ G.repressors 0 = {1} ∧
        G.inDegree 0 = 2 ∧ G.IsCriticalPointAt 0 (G.criticalPointConfig 0) ∧
        0 < G.prodReg 0 (G.criticalPointConfig 0) ∧
        0 < G.wgtReg 0 (G.criticalPointConfig 0) := by
  let G : RegulatoryNetwork (Fin 2) :=
    { κ := fun _ ↦ 1
      γ := fun _ ↦ 1
      lam := 1
      w := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
      θ := Matrix.of fun _ _ ↦ 1 }
  have hact : G.activators 0 = {0} := by
    ext j
    fin_cases j <;> simp [G]
  have hrep : G.repressors 0 = {1} := by
    ext j
    fin_cases j <;> simp [G]
  refine ⟨G, ?_, ?_, hact, hrep, ?_, G.isCriticalPointAt_criticalPointConfig 0, ?_, ?_⟩
  · simp [G]
  · intro i j _
    fin_cases j <;> simp [G]
  · rw [G.inDegree_eq_add_card 0, hact, hrep]
    simp
  · rw [G.prodReg_def]
    exact mul_pos (Finset.prod_pos fun _ _ ↦ logisticAct_pos _ _ _)
      (Finset.prod_pos fun _ _ ↦ logisticRep_pos _ _ _)
  · rw [G.wgtReg_def]
    exact Real.sigmoid_pos _

/-- Explicit proper two-gene Boolean regulatory expression matched by a continuous state `x` and
Boolean valuation `b` with true Boolean output and sigmoidal evaluation strictly in `(0, 1)`. -/
theorem exists_regExpr_isProper_matchesBoolState_witness :
    ∃ (e : RegExpr (Fin 2)) (x : Fin 2 → ℝ) (b : Fin 2 → Bool),
      e.IsProper ∧ e.MatchesBoolState x b ∧ e.evalBool b = true ∧
        0 < e.eval 1 x ∧ e.eval 1 x < 1 := by
  let e : RegExpr (Fin 2) :=
    RegExpr.conj [RegExpr.posLit 0 1, RegExpr.not (RegExpr.posLit 1 1)]
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 0
  let b : Fin 2 → Bool := fun j ↦ j == 0
  have hx0 : x 0 = 2 := by simp [x]
  have hx1 : x 1 = 0 := by simp [x]
  refine ⟨e, x, b, ?_, ?_, ?_, ?_, ?_⟩
  · simp [e]
  · simp [e, x, b]
  · simp [e, b]
  · simp only [e, RegExpr.eval_conj, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, RegExpr.eval_posLit, RegExpr.eval_not, hx0, hx1]
    exact mul_pos (logisticAct_pos 2 1 1) (sub_pos.mpr (logisticAct_lt_one 0 1 1))
  · simp only [e, RegExpr.eval_conj, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, RegExpr.eval_posLit, RegExpr.eval_not, hx0, hx1]
    have h0pos : 0 < logisticAct 2 1 1 := logisticAct_pos 2 1 1
    have h0lt : logisticAct 2 1 1 < 1 := logisticAct_lt_one 2 1 1
    have h1pos : 0 < logisticAct 0 1 1 := logisticAct_pos 0 1 1
    have h1lt : logisticAct 0 1 1 < 1 := logisticAct_lt_one 0 1 1
    nlinarith

end Dynamics
