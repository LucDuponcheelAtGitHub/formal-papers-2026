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

public import Papers.arxiv_2606_04709.Prerequisites.Dynamics.Ergodic.RegulatoryNetwork.Basic

/-!
# Core Carriers, Logistic Building Blocks, and GRN Model Definitions (§§2.1–2.5)

Core mathematical definitions and basic API for Sections 2.1–2.5 of Ismail Belgacem,
*A Bias-Corrected Weighted Logistic Model for Gene Regulatory Networks: Functional Equivalence with
the Product-of-Logistics and Comparison with Weighted-Sum Formulations* (`arXiv:2606.04709`).
The paper-independent network carrier, logistic building blocks, Boolean regulatory expression
syntax, product-of-logistics model, and unbiased weighted-logistic model are specialized from
`PaperLib.Dynamics.Ergodic.RegulatoryNetwork.Basic` via transparent abbreviations and theorem
aliases, while the paper-specific canonical equilibrium, self-consistency, Samuilik model, and
bias-corrected weighted-logistic definitions live directly in this module.

## Main declarations

- **Network carrier (`Papers.arxiv_2606_04709`)**:
  `RegulatoryNetwork`, `RegulatoryNetwork.HasPosParams`, `RegulatoryNetwork.IsUnitMagnitude`,
  `RegulatoryNetwork.activators`, `RegulatoryNetwork.repressors`, `RegulatoryNetwork.regulators`,
  `RegulatoryNetwork.inDegree`, `RegulatoryNetwork.scaledInput`,
  `RegulatoryNetwork.IsCriticalPointAt`, `RegulatoryNetwork.criticalPointConfig`,
  `RegulatoryNetwork.canonicalEquilibrium`, `RegulatoryNetwork.IsSelfConsistent`,
  `RegulatoryNetwork.withSteepness`, `RegulatoryNetwork.withθ`.
- **Logistic building blocks (§2.1)**:
  `logisticAct`, `logisticRep`, `logisticAct_eq_one_div`, `logisticRep_eq_one_div_exp_pos`,
  `logisticRep_eq_one_sub_logisticAct`, `contDiff_logisticAct`, `contDiff_logisticRep`,
  `hasDerivAt_logisticAct`, `hasDerivAt_logisticRep`, `abs_deriv_logisticAct_le`,
  `abs_deriv_logisticRep_le`, `hasDerivAt_primitive_logisticAct`, `logisticAct_logit_inv`,
  `logisticAct_zero_pos`, `deriv_logisticAct_at_threshold`,
  `deriv_logisticAct_at_threshold_eq_hill_slope`.
- **Regulatory models (§§2.2–2.5)**:
  `RegExpr`, `RegExpr.eval`, `RegExpr.evalBool`, `RegExpr.IsProper`, `RegExpr.MatchesBoolState`,
  `deMorganOr`, `RegulatoryNetwork.prodReg`, `RegulatoryNetwork.prodVecField`, `samuilikReg`,
  `samuilikCanonicalThreshold`, `samuilikVecField`, `RegulatoryNetwork.weightedSum`,
  `RegulatoryNetwork.wgtReg`, `RegulatoryNetwork.wgtVecField`, `bcwLogitShift`,
  `RegulatoryNetwork.bcwBias`, `RegulatoryNetwork.bcwReg`, `RegulatoryNetwork.bcwVecField`,
  `RegulatoryNetwork.shiftedWgtReg`.

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Section 2, Eq. (3) (`journal_paper.tex:478`): `RegulatoryNetwork`,
  `RegulatoryNetwork.HasPosParams`, `RegulatoryNetwork.IsUnitMagnitude`,
  `RegulatoryNetwork.activators`, `RegulatoryNetwork.repressors`, `RegulatoryNetwork.inDegree`.
- Section 2.1, Eq. (4)–(5) (`journal_paper.tex:489–500`): `logisticAct`, `logisticRep` and their
  calculus API.
- Section 2.2, Eq. (6)–(7) (`journal_paper.tex:518–561`): `RegExpr`, `deMorganOr`,
  `RegulatoryNetwork.prodReg`, `RegulatoryNetwork.prodVecField`.
- Section 2.3, Eq. (9) (`journal_paper.tex:609–619`): `samuilikReg`,
  `samuilikCanonicalThreshold`, `samuilikVecField`.
- Section 2.4, Definition 1, Eq. (10) (`journal_paper.tex:649–672`):
  `RegulatoryNetwork.weightedSum`, `RegulatoryNetwork.wgtReg`, `RegulatoryNetwork.wgtVecField`.
- Section 2.5, Definition 2, Eq. (13)–(15) (`journal_paper.tex:799–839`): `bcwLogitShift`,
  `RegulatoryNetwork.bcwBias`, `RegulatoryNetwork.bcwReg`, `RegulatoryNetwork.bcwVecField`,
  `RegulatoryNetwork.shiftedWgtReg`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2606_04709

/-! ### 1. Regulatory Network Carrier and Combinatorial Structure -/

/-- An `n`-gene regulatory network with synthesis rates `κ`, degradation rates `γ`,
steepness `lam` (`λ`), signed interaction weights `w`, and regulator-specific thresholds `θ`. -/
@[nolint defsWithUnderscore]
abbrev RegulatoryNetwork (n : ℕ) := Dynamics.RegulatoryNetwork (Fin n)

namespace RegulatoryNetwork

section BasicPredicates

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Standing strict positivity condition `λ > 0`, `κ_i > 0`, `γ_i > 0`, and `θ_{ij} > 0`. -/
@[nolint defsWithUnderscore]
abbrev HasPosParams : Prop := Dynamics.RegulatoryNetwork.HasPosParams G

lemma hasPosParams_def :
    G.HasPosParams =
      (0 < G.lam ∧ (∀ i, 0 < G.κ i) ∧ (∀ i, 0 < G.γ i) ∧ (∀ i j, 0 < G.θ i j)) :=
  Dynamics.RegulatoryNetwork.hasPosParams_def G

lemma hasPosParams_iff :
    G.HasPosParams ↔
      0 < G.lam ∧ (∀ i, 0 < G.κ i) ∧ (∀ i, 0 < G.γ i) ∧ (∀ i j, 0 < G.θ i j) :=
  Dynamics.RegulatoryNetwork.hasPosParams_iff G

/-- Unit-magnitude weight convention `|w_{ij}| = 1` on all active regulatory edges `w_{ij} ≠ 0`. -/
@[nolint defsWithUnderscore]
abbrev IsUnitMagnitude : Prop := Dynamics.RegulatoryNetwork.IsUnitMagnitude G

lemma isUnitMagnitude_def : G.IsUnitMagnitude = (∀ i j, G.w i j ≠ 0 → |G.w i j| = 1) :=
  Dynamics.RegulatoryNetwork.isUnitMagnitude_def G

lemma isUnitMagnitude_iff : G.IsUnitMagnitude ↔ ∀ i j, G.w i j ≠ 0 → |G.w i j| = 1 :=
  Dynamics.RegulatoryNetwork.isUnitMagnitude_iff G

/-- Equivalent sign characterization of `IsUnitMagnitude`: every nonzero weight is `1` or `-1`. -/
theorem isUnitMagnitude_iff_eq_one_or_neg_one :
    G.IsUnitMagnitude ↔ ∀ i j, G.w i j ≠ 0 → G.w i j = 1 ∨ G.w i j = -1 :=
  Dynamics.RegulatoryNetwork.isUnitMagnitude_iff_eq_one_or_neg_one G

/-- Finite set `𝒜_i` of activators of gene `i` (`w_{ij} > 0`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev activators (i : Fin n) : Finset (Fin n) :=
  Dynamics.RegulatoryNetwork.activators G i

/-- Finite set `ℛ_i` of repressors of gene `i` (`w_{ij} < 0`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev repressors (i : Fin n) : Finset (Fin n) :=
  Dynamics.RegulatoryNetwork.repressors G i

/-- Finite set `𝒜_i ∪ ℛ_i` of all active regulators of gene `i` (`w_{ij} ≠ 0`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev regulators (i : Fin n) : Finset (Fin n) :=
  Dynamics.RegulatoryNetwork.regulators G i

theorem mem_activators_iff {i j : Fin n} : j ∈ G.activators i ↔ 0 < G.w i j :=
  Dynamics.RegulatoryNetwork.mem_activators_iff G

theorem mem_repressors_iff {i j : Fin n} : j ∈ G.repressors i ↔ G.w i j < 0 :=
  Dynamics.RegulatoryNetwork.mem_repressors_iff G

theorem mem_regulators_iff {i j : Fin n} : j ∈ G.regulators i ↔ G.w i j ≠ 0 :=
  Dynamics.RegulatoryNetwork.mem_regulators_iff G

/-- Activator and repressor sets of gene `i` are disjoint. -/
theorem disjoint_activators_repressors (i : Fin n) :
    Disjoint (G.activators i) (G.repressors i) :=
  Dynamics.RegulatoryNetwork.disjoint_activators_repressors G i

/-- Every regulator of gene `i` is either an activator or a repressor. -/
theorem activators_union_repressors_eq_regulators (i : Fin n) :
    G.activators i ∪ G.repressors i = G.regulators i :=
  Dynamics.RegulatoryNetwork.activators_union_repressors_eq_regulators G i

/-- Total regulator count (in-degree) `m_i = |{j : w_{ij} ≠ 0}|` of gene `i`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev inDegree (i : Fin n) : ℕ := Dynamics.RegulatoryNetwork.inDegree G i

lemma inDegree_def (i : Fin n) : G.inDegree i = (G.regulators i).card :=
  Dynamics.RegulatoryNetwork.inDegree_def G i

/-- The in-degree `m_i` equals `|𝒜_i| + |ℛ_i|`. -/
theorem inDegree_eq_add_card (i : Fin n) :
    G.inDegree i = (G.activators i).card + (G.repressors i).card :=
  Dynamics.RegulatoryNetwork.inDegree_eq_add_card G i

/-- Scaled regulator input `u_j = w_{ij} λ (x_j - θ_{ij})` for regulator `j` acting on gene `i`. -/
@[nolint defsWithUnderscore]
abbrev scaledInput (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  Dynamics.RegulatoryNetwork.scaledInput G i j x

lemma scaledInput_def (i j : Fin n) (x : Fin n → ℝ) :
    G.scaledInput i j x = G.w i j * G.lam * (x j - G.θ i j) :=
  Dynamics.RegulatoryNetwork.scaledInput_def G i j x

lemma scaledInput_apply (i j : Fin n) (x : Fin n → ℝ) :
    G.scaledInput i j x = G.w i j * G.lam * (x j - G.θ i j) :=
  Dynamics.RegulatoryNetwork.scaledInput_apply G i j x

/-- A configuration `x` is a critical point for gene `i` if every regulator `j` of `i` sits at its
threshold `θ_{ij}`. -/
@[nolint defsWithUnderscore]
abbrev IsCriticalPointAt (i : Fin n) (x : Fin n → ℝ) : Prop :=
  Dynamics.RegulatoryNetwork.IsCriticalPointAt G i x

lemma isCriticalPointAt_def (i : Fin n) (x : Fin n → ℝ) :
    G.IsCriticalPointAt i x = (∀ j ∈ G.regulators i, x j = G.θ i j) :=
  Dynamics.RegulatoryNetwork.isCriticalPointAt_def G i x

lemma isCriticalPointAt_iff {i : Fin n} {x : Fin n → ℝ} :
    G.IsCriticalPointAt i x ↔ ∀ j ∈ G.regulators i, x j = G.θ i j :=
  Dynamics.RegulatoryNetwork.isCriticalPointAt_iff G

/-- Canonical critical-point state `j ↦ θ_{ij}` for gene `i`. -/
@[nolint defsWithUnderscore]
abbrev criticalPointConfig (i : Fin n) : Fin n → ℝ :=
  Dynamics.RegulatoryNetwork.criticalPointConfig G i

lemma criticalPointConfig_def (i : Fin n) : G.criticalPointConfig i = fun j ↦ G.θ i j :=
  Dynamics.RegulatoryNetwork.criticalPointConfig_def G i

lemma criticalPointConfig_apply (i j : Fin n) : G.criticalPointConfig i j = G.θ i j :=
  Dynamics.RegulatoryNetwork.criticalPointConfig_apply G i j

/-- The canonical threshold vector `criticalPointConfig i` is a critical point for gene `i`. -/
theorem isCriticalPointAt_criticalPointConfig (i : Fin n) :
    G.IsCriticalPointAt i (G.criticalPointConfig i) :=
  Dynamics.RegulatoryNetwork.isCriticalPointAt_criticalPointConfig G i

/-- Canonical critical-point equilibrium candidate `x_i^* = κ_i / (γ_i · 2^{m_i})`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def canonicalEquilibrium : Fin n → ℝ :=
  fun i ↦ G.κ i / (G.γ i * (2 : ℝ) ^ G.inDegree i)

lemma canonicalEquilibrium_def :
    G.canonicalEquilibrium = fun i ↦ G.κ i / (G.γ i * (2 : ℝ) ^ G.inDegree i) := rfl

@[simp, grind =]
lemma canonicalEquilibrium_apply (i : Fin n) :
    G.canonicalEquilibrium i = G.κ i / (G.γ i * (2 : ℝ) ^ G.inDegree i) := rfl

/-- Critical-point self-consistency condition: `θ_{ij} = κ_j / (γ_j · 2^{m_j})` on active edges. -/
@[expose, nolint defsWithUnderscore]
def IsSelfConsistent : Prop :=
  ∀ i, ∀ j ∈ G.regulators i, G.θ i j = G.canonicalEquilibrium j

lemma isSelfConsistent_def :
    G.IsSelfConsistent = (∀ i, ∀ j ∈ G.regulators i, G.θ i j = G.canonicalEquilibrium j) := rfl

@[simp, grind =]
lemma isSelfConsistent_iff :
    G.IsSelfConsistent ↔ ∀ i, ∀ j ∈ G.regulators i, G.θ i j = G.canonicalEquilibrium j := Iff.rfl

/-- Under `IsSelfConsistent`, `canonicalEquilibrium` is a critical point for every gene `i`. -/
theorem isCriticalPointAt_canonicalEquilibrium (hSC : G.IsSelfConsistent) (i : Fin n) :
    G.IsCriticalPointAt i G.canonicalEquilibrium := fun j hj ↦ (hSC i j hj).symm

/-- Copy of `G` with logistic steepness replaced by `lam'`, preserving kinetics and topology. -/
@[nolint defsWithUnderscore]
abbrev withSteepness (lam' : ℝ) : RegulatoryNetwork n :=
  Dynamics.RegulatoryNetwork.withSteepness G lam'

lemma withSteepness_def (lam' : ℝ) : G.withSteepness lam' = { G with lam := lam' } :=
  Dynamics.RegulatoryNetwork.withSteepness_def G lam'

lemma κ_withSteepness (lam' : ℝ) : (G.withSteepness lam').κ = G.κ :=
  Dynamics.RegulatoryNetwork.κ_withSteepness G lam'
lemma γ_withSteepness (lam' : ℝ) : (G.withSteepness lam').γ = G.γ :=
  Dynamics.RegulatoryNetwork.γ_withSteepness G lam'
lemma lam_withSteepness (lam' : ℝ) : (G.withSteepness lam').lam = lam' :=
  Dynamics.RegulatoryNetwork.lam_withSteepness G lam'
lemma w_withSteepness (lam' : ℝ) : (G.withSteepness lam').w = G.w :=
  Dynamics.RegulatoryNetwork.w_withSteepness G lam'
lemma θ_withSteepness (lam' : ℝ) : (G.withSteepness lam').θ = G.θ :=
  Dynamics.RegulatoryNetwork.θ_withSteepness G lam'
lemma activators_withSteepness (lam' : ℝ) (i : Fin n) :
    (G.withSteepness lam').activators i = G.activators i :=
  Dynamics.RegulatoryNetwork.activators_withSteepness G lam' i
lemma repressors_withSteepness (lam' : ℝ) (i : Fin n) :
    (G.withSteepness lam').repressors i = G.repressors i :=
  Dynamics.RegulatoryNetwork.repressors_withSteepness G lam' i
lemma regulators_withSteepness (lam' : ℝ) (i : Fin n) :
    (G.withSteepness lam').regulators i = G.regulators i :=
  Dynamics.RegulatoryNetwork.regulators_withSteepness G lam' i
lemma inDegree_withSteepness (lam' : ℝ) (i : Fin n) :
    (G.withSteepness lam').inDegree i = G.inDegree i :=
  Dynamics.RegulatoryNetwork.inDegree_withSteepness G lam' i

/-- Copy of `G` with threshold matrix replaced by `θ'`, preserving kinetics and topology. -/
@[nolint defsWithUnderscore]
abbrev withθ (θ' : Matrix (Fin n) (Fin n) ℝ) : RegulatoryNetwork n :=
  Dynamics.RegulatoryNetwork.withθ G θ'

lemma withθ_def (θ' : Matrix (Fin n) (Fin n) ℝ) : G.withθ θ' = { G with θ := θ' } :=
  Dynamics.RegulatoryNetwork.withθ_def G θ'

lemma κ_withθ (θ' : Matrix (Fin n) (Fin n) ℝ) : (G.withθ θ').κ = G.κ :=
  Dynamics.RegulatoryNetwork.κ_withθ G θ'
lemma γ_withθ (θ' : Matrix (Fin n) (Fin n) ℝ) : (G.withθ θ').γ = G.γ :=
  Dynamics.RegulatoryNetwork.γ_withθ G θ'
lemma lam_withθ (θ' : Matrix (Fin n) (Fin n) ℝ) : (G.withθ θ').lam = G.lam :=
  Dynamics.RegulatoryNetwork.lam_withθ G θ'
lemma w_withθ (θ' : Matrix (Fin n) (Fin n) ℝ) : (G.withθ θ').w = G.w :=
  Dynamics.RegulatoryNetwork.w_withθ G θ'
lemma θ_withθ (θ' : Matrix (Fin n) (Fin n) ℝ) : (G.withθ θ').θ = θ' :=
  Dynamics.RegulatoryNetwork.θ_withθ G θ'
lemma activators_withθ (θ' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (G.withθ θ').activators i = G.activators i :=
  Dynamics.RegulatoryNetwork.activators_withθ G θ' i
lemma repressors_withθ (θ' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (G.withθ θ').repressors i = G.repressors i :=
  Dynamics.RegulatoryNetwork.repressors_withθ G θ' i
lemma regulators_withθ (θ' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (G.withθ θ').regulators i = G.regulators i :=
  Dynamics.RegulatoryNetwork.regulators_withθ G θ' i
lemma inDegree_withθ (θ' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (G.withθ θ').inDegree i = G.inDegree i :=
  Dynamics.RegulatoryNetwork.inDegree_withθ G θ' i

end BasicPredicates

end RegulatoryNetwork

/-! ### 2. Logistic Activation and Repression Building Blocks (§2.1) -/

section LogisticBlocks

/-- Increasing logistic regulatory function `f⁺(x, θ, λ) = σ(λ(x - θ))` modeling activation. -/
@[nolint defsWithUnderscore]
noncomputable abbrev logisticAct (x θ lam : ℝ) : ℝ := Dynamics.logisticAct x θ lam

lemma logisticAct_def (x θ lam : ℝ) : logisticAct x θ lam = Real.sigmoid (lam * (x - θ)) :=
  Dynamics.logisticAct_def x θ lam

/-- Decreasing logistic regulatory function `f⁻(x, θ, λ) = σ(λ(θ - x))` modeling repression. -/
@[nolint defsWithUnderscore]
noncomputable abbrev logisticRep (x θ lam : ℝ) : ℝ := Dynamics.logisticRep x θ lam

lemma logisticRep_def (x θ lam : ℝ) : logisticRep x θ lam = Real.sigmoid (lam * (θ - x)) :=
  Dynamics.logisticRep_def x θ lam

/-- Explicit rational-exponential formula `f⁺(x, θ, λ) = 1 / (1 + exp (-λ(x - θ)))`. -/
theorem logisticAct_eq_one_div (x θ lam : ℝ) :
    logisticAct x θ lam = 1 / (1 + Real.exp (-lam * (x - θ))) :=
  Dynamics.logisticAct_eq_one_div x θ lam

/-- Explicit rational-exponential formula `f⁻(x, θ, λ) = 1 / (1 + exp (λ(x - θ)))`. -/
theorem logisticRep_eq_one_div_exp_pos (x θ lam : ℝ) :
    logisticRep x θ lam = 1 / (1 + Real.exp (lam * (x - θ))) :=
  Dynamics.logisticRep_eq_one_div_exp_pos x θ lam

/-- Complementarity identity `f⁻(x, θ, λ) = 1 - f⁺(x, θ, λ)`. -/
theorem logisticRep_eq_one_sub_logisticAct (x θ lam : ℝ) :
    logisticRep x θ lam = 1 - logisticAct x θ lam :=
  Dynamics.logisticRep_eq_one_sub_logisticAct x θ lam

/-- Strict positivity `0 < f⁺(x, θ, λ)`. -/
theorem logisticAct_pos (x θ lam : ℝ) : 0 < logisticAct x θ lam :=
  Dynamics.logisticAct_pos x θ lam

/-- Upper bound `f⁺(x, θ, λ) < 1`. -/
theorem logisticAct_lt_one (x θ lam : ℝ) : logisticAct x θ lam < 1 :=
  Dynamics.logisticAct_lt_one x θ lam

/-- Strict positivity `0 < f⁻(x, θ, λ)`. -/
theorem logisticRep_pos (x θ lam : ℝ) : 0 < logisticRep x θ lam :=
  Dynamics.logisticRep_pos x θ lam

/-- Upper bound `f⁻(x, θ, λ) < 1`. -/
theorem logisticRep_lt_one (x θ lam : ℝ) : logisticRep x θ lam < 1 :=
  Dynamics.logisticRep_lt_one x θ lam

/-- At the threshold `x = θ`, the increasing logistic function evaluates to `1 / 2`. -/
theorem logisticAct_at_threshold (θ lam : ℝ) : logisticAct θ θ lam = 1 / 2 :=
  Dynamics.logisticAct_at_threshold θ lam

/-- At the threshold `x = θ`, the decreasing logistic function evaluates to `1 / 2`. -/
theorem logisticRep_at_threshold (θ lam : ℝ) : logisticRep θ θ lam = 1 / 2 :=
  Dynamics.logisticRep_at_threshold θ lam

/-- Global smoothness of `x ↦ logisticAct x θ lam` of every order `k : WithTop ℕ∞`. -/
theorem contDiff_logisticAct (θ lam : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x ↦ logisticAct x θ lam) :=
  Dynamics.contDiff_logisticAct θ lam

/-- Global smoothness of `x ↦ logisticRep x θ lam` of every order `k : WithTop ℕ∞`. -/
theorem contDiff_logisticRep (θ lam : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x ↦ logisticRep x θ lam) :=
  Dynamics.contDiff_logisticRep θ lam

/-- Self-referential derivative `∂_x f⁺ = λ f⁺ (1 - f⁺)`. -/
theorem hasDerivAt_logisticAct (x θ lam : ℝ) :
    HasDerivAt (fun y ↦ logisticAct y θ lam)
      (lam * logisticAct x θ lam * (1 - logisticAct x θ lam)) x :=
  Dynamics.hasDerivAt_logisticAct x θ lam

/-- Self-referential derivative `∂_x f⁻ = -λ f⁻ (1 - f⁻)`. -/
theorem hasDerivAt_logisticRep (x θ lam : ℝ) :
    HasDerivAt (fun y ↦ logisticRep y θ lam)
      (-lam * logisticRep x θ lam * (1 - logisticRep x θ lam)) x :=
  Dynamics.hasDerivAt_logisticRep x θ lam

/-- Uniform derivative bound `|∂_x f⁺(x, θ, λ)| ≤ λ / 4` for `0 ≤ λ`. -/
theorem abs_deriv_logisticAct_le {lam : ℝ} (hlam : 0 ≤ lam) (x θ : ℝ) :
    |deriv (fun y ↦ logisticAct y θ lam) x| ≤ lam / 4 :=
  Dynamics.abs_deriv_logisticAct_le hlam x θ

/-- Uniform derivative bound `|∂_x f⁻(x, θ, λ)| ≤ λ / 4` for `0 ≤ λ`. -/
theorem abs_deriv_logisticRep_le {lam : ℝ} (hlam : 0 ≤ lam) (x θ : ℝ) :
    |deriv (fun y ↦ logisticRep y θ lam) x| ≤ lam / 4 :=
  Dynamics.abs_deriv_logisticRep_le hlam x θ

/-- Elementary antiderivative `(d/dx) (λ⁻¹ log (1 + exp (λ(x - θ)))) = f⁺(x, θ, λ)` for `λ ≠ 0`. -/
theorem hasDerivAt_primitive_logisticAct {lam : ℝ} (hlam : lam ≠ 0) (x θ : ℝ) :
    HasDerivAt (fun y ↦ lam⁻¹ * Real.log (1 + Real.exp (lam * (y - θ))))
      (logisticAct x θ lam) x :=
  Dynamics.hasDerivAt_primitive_logisticAct hlam x θ

/-- Closed-form logit inversion for `logisticAct` on `(0, 1)` when `λ ≠ 0`. -/
theorem logisticAct_logit_inv {u θ lam : ℝ} (hlam : lam ≠ 0) (hu0 : 0 < u) (hu1 : u < 1) :
    logisticAct (θ + lam⁻¹ * Real.log (u / (1 - u))) θ lam = u :=
  Dynamics.logisticAct_logit_inv hlam hu0 hu1

/-- Basal expression identity `f⁺(0, θ, λ) = 1 / (1 + exp (λ θ)) > 0`. -/
theorem logisticAct_zero_pos (θ lam : ℝ) :
    logisticAct 0 θ lam = 1 / (1 + Real.exp (lam * θ)) ∧ 0 < logisticAct 0 θ lam :=
  Dynamics.logisticAct_zero_pos θ lam

/-- Slope at the half-maximal threshold: `∂_x f⁺(θ, θ, λ) = λ / 4`. -/
theorem deriv_logisticAct_at_threshold (θ lam : ℝ) :
    deriv (fun x ↦ logisticAct x θ lam) θ = lam / 4 :=
  Dynamics.deriv_logisticAct_at_threshold θ lam

/-- Half-maximal slope matching with the Hill function `x^r / (θ^r + x^r)`: choosing `λ = r / θ`
for `θ ≠ 0` yields `∂_x f⁺(θ, θ, r / θ) = r / (4 θ)`. -/
theorem deriv_logisticAct_at_threshold_eq_hill_slope (r θ : ℝ) :
    deriv (fun x ↦ logisticAct x θ (r / θ)) θ = r / (4 * θ) :=
  Dynamics.deriv_logisticAct_at_threshold_eq_hill_slope r θ

end LogisticBlocks

/-! ### 3. Regulatory Model Definitions (§§2.2–2.5) -/

/-- Recursive syntax of multi-gene Boolean regulatory rules with literal thresholds. -/
@[nolint defsWithUnderscore]
abbrev RegExpr (n : ℕ) := Dynamics.RegExpr (Fin n)

namespace RegExpr

section Eval

variable {n : ℕ}

/-- Positive literal `x_j` with activation threshold `θ`. -/
@[match_pattern, nolint defsWithUnderscore]
abbrev posLit (j : Fin n) (θ : ℝ) : RegExpr n := Dynamics.RegExpr.posLit j θ

/-- Logical negation `¬ e` (repression). -/
@[match_pattern, nolint defsWithUnderscore]
abbrev not (e : RegExpr n) : RegExpr n := Dynamics.RegExpr.not e

/-- Conjunction `⋀_l L_l` (cooperative AND co-regulation). -/
@[match_pattern, nolint defsWithUnderscore]
abbrev conj (es : List (RegExpr n)) : RegExpr n := Dynamics.RegExpr.conj es

/-- Disjunction `⋁_l C_l` (independent OR activation via De Morgan product). -/
@[match_pattern, nolint defsWithUnderscore]
abbrev disj (es : List (RegExpr n)) : RegExpr n := Dynamics.RegExpr.disj es

/-- Continuous-state sigmoidal evaluation `Φ(e)` of a Boolean regulatory expression `e`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev eval (lam : ℝ) (x : Fin n → ℝ) : RegExpr n → ℝ :=
  Dynamics.RegExpr.eval lam x

lemma eval_posLit (lam : ℝ) (x : Fin n → ℝ) (j : Fin n) (θ : ℝ) :
    (posLit j θ).eval lam x = logisticAct (x j) θ lam :=
  Dynamics.RegExpr.eval_posLit lam x j θ

lemma eval_not (lam : ℝ) (x : Fin n → ℝ) (e : RegExpr n) :
    (not e).eval lam x = 1 - e.eval lam x :=
  Dynamics.RegExpr.eval_not lam x e

lemma eval_conj (lam : ℝ) (x : Fin n → ℝ) (es : List (RegExpr n)) :
    (conj es).eval lam x = (es.map (eval lam x)).prod :=
  Dynamics.RegExpr.eval_conj lam x es

/-- De Morgan product formula for `OR`: `Φ(⋁_l C_l) = 1 - ∏_l (1 - Φ(C_l))`. -/
theorem eval_disj (lam : ℝ) (x : Fin n → ℝ) (es : List (RegExpr n)) :
    (disj es).eval lam x = 1 - (es.map fun e ↦ 1 - e.eval lam x).prod :=
  Dynamics.RegExpr.eval_disj lam x es

/-- Classical Boolean truth-value evaluation of `RegExpr n`. -/
@[nolint defsWithUnderscore]
abbrev evalBool (b : Fin n → Bool) : RegExpr n → Bool := Dynamics.RegExpr.evalBool b

lemma evalBool_posLit (b : Fin n → Bool) (j : Fin n) (θ : ℝ) :
    (posLit j θ).evalBool b = b j :=
  Dynamics.RegExpr.evalBool_posLit b j θ

lemma evalBool_not (b : Fin n → Bool) (e : RegExpr n) :
    (not e).evalBool b = !Dynamics.RegExpr.evalBool b e :=
  Dynamics.RegExpr.evalBool_not b e

lemma evalBool_conj (b : Fin n → Bool) (es : List (RegExpr n)) :
    (conj es).evalBool b = es.all (evalBool b) :=
  Dynamics.RegExpr.evalBool_conj b es

lemma evalBool_disj (b : Fin n → Bool) (es : List (RegExpr n)) :
    (disj es).evalBool b = es.any (evalBool b) :=
  Dynamics.RegExpr.evalBool_disj b es

/-- Predicate asserting that every conjunction and disjunction node in `e` is non-empty,
excluding constant `0`/`1` empty products so that `Φ(e)` takes values strictly in `(0, 1)`. -/
@[nolint defsWithUnderscore]
abbrev IsProper : RegExpr n → Prop := Dynamics.RegExpr.IsProper

lemma isProper_posLit (j : Fin n) (θ : ℝ) : (posLit j θ).IsProper ↔ True :=
  Dynamics.RegExpr.isProper_posLit j θ

lemma isProper_not (e : RegExpr n) : (not e).IsProper ↔ e.IsProper :=
  Dynamics.RegExpr.isProper_not e

lemma isProper_conj (es : List (RegExpr n)) :
    (conj es).IsProper ↔ es ≠ [] ∧ ∀ e ∈ es, e.IsProper :=
  Dynamics.RegExpr.isProper_conj es

lemma isProper_disj (es : List (RegExpr n)) :
    (disj es).IsProper ↔ es ≠ [] ∧ ∀ e ∈ es, e.IsProper :=
  Dynamics.RegExpr.isProper_disj es

/-- Recursive predicate asserting that at state `x`, every literal `(j, θ)` occurring in `e` lies
strictly on the side of `θ` prescribed by the Boolean valuation `b j`. -/
@[nolint defsWithUnderscore]
abbrev MatchesBoolState (x : Fin n → ℝ) (b : Fin n → Bool) : RegExpr n → Prop :=
  Dynamics.RegExpr.MatchesBoolState x b

lemma matchesBoolState_posLit (x : Fin n → ℝ) (b : Fin n → Bool) (j : Fin n) (θ : ℝ) :
    (posLit j θ).MatchesBoolState x b ↔ (if b j then θ < x j else x j < θ) :=
  Dynamics.RegExpr.matchesBoolState_posLit x b j θ

lemma matchesBoolState_not (x : Fin n → ℝ) (b : Fin n → Bool) (e : RegExpr n) :
    (not e).MatchesBoolState x b ↔ e.MatchesBoolState x b :=
  Dynamics.RegExpr.matchesBoolState_not x b e

lemma matchesBoolState_conj (x : Fin n → ℝ) (b : Fin n → Bool) (es : List (RegExpr n)) :
    (conj es).MatchesBoolState x b ↔ ∀ e ∈ es, e.MatchesBoolState x b :=
  Dynamics.RegExpr.matchesBoolState_conj x b es

lemma matchesBoolState_disj (x : Fin n → ℝ) (b : Fin n → Bool) (es : List (RegExpr n)) :
    (disj es).MatchesBoolState x b ↔ ∀ e ∈ es, e.MatchesBoolState x b :=
  Dynamics.RegExpr.matchesBoolState_disj x b es

end Eval

end RegExpr

/-- Finite-set De Morgan OR aggregator `1 - ∏_{l ∈ s} (1 - p l)` for independent pathways. -/
@[nolint defsWithUnderscore]
abbrev deMorganOr {ι : Type*} (s : Finset ι) (p : ι → ℝ) : ℝ := Dynamics.deMorganOr s p

lemma deMorganOr_def {ι : Type*} (s : Finset ι) (p : ι → ℝ) :
    deMorganOr s p = 1 - ∏ l ∈ s, (1 - p l) :=
  Dynamics.deMorganOr_def s p

namespace RegulatoryNetwork

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Product-of-logistics regulatory function `f_i^{prod}(x)` combining activator factors `f⁺` and
repressor factors `f⁻` multiplicatively. -/
@[nolint defsWithUnderscore]
noncomputable abbrev prodReg (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  Dynamics.RegulatoryNetwork.prodReg G i x

lemma prodReg_def (i : Fin n) (x : Fin n → ℝ) :
    G.prodReg i x =
      (∏ j ∈ G.activators i, logisticAct (x j) (G.θ i j) G.lam) *
        (∏ k ∈ G.repressors i, logisticRep (x k) (G.θ i k) G.lam) :=
  Dynamics.RegulatoryNetwork.prodReg_def G i x

/-- Product-of-logistics ODE right-hand side `F_i^{prod}(x) = κ_i f_i^{prod}(x) - γ_i x_i`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev prodVecField (x : Fin n → ℝ) : Fin n → ℝ :=
  Dynamics.RegulatoryNetwork.prodVecField G x

lemma prodVecField_def (x : Fin n → ℝ) :
    G.prodVecField x = fun i ↦ G.κ i * G.prodReg i x - G.γ i * x i :=
  Dynamics.RegulatoryNetwork.prodVecField_def G x

lemma prodVecField_apply (x : Fin n → ℝ) (i : Fin n) :
    G.prodVecField x i = G.κ i * G.prodReg i x - G.γ i * x i :=
  Dynamics.RegulatoryNetwork.prodVecField_apply G x i

end RegulatoryNetwork

/-- Samuilik weighted-sum regulatory function `f_i^S(x) = σ(μ_i (∑_j w_{ij}^S x_j - θ_i^S))`
with gene-specific steepness `μ_i` and a single shared threshold `θ_i^S` per gene. -/
@[expose, nolint defsWithUnderscore]
noncomputable def samuilikReg {n : ℕ} (μ : Fin n → ℝ) (wS : Matrix (Fin n) (Fin n) ℝ)
    (θS : Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  Real.sigmoid (μ i * ((∑ j, wS i j * x j) - θS i))

lemma samuilikReg_def {n : ℕ} (μ : Fin n → ℝ) (wS : Matrix (Fin n) (Fin n) ℝ)
    (θS : Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    samuilikReg μ wS θS i x = Real.sigmoid (μ i * ((∑ j, wS i j * x j) - θS i)) := rfl

/-- Canonical Samuilik threshold prescription `θ_i^S = (1 / 2) ∑_j w_{ij}^S`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def samuilikCanonicalThreshold {n : ℕ} (wS : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : ℝ := (1 / 2 : ℝ) * ∑ j, wS i j

lemma samuilikCanonicalThreshold_def {n : ℕ} (wS : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    samuilikCanonicalThreshold wS i = (1 / 2 : ℝ) * ∑ j, wS i j := rfl

/-- Samuilik weighted-sum ODE right-hand side `κ_i f_i^S(x) - γ_i x_i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def samuilikVecField {n : ℕ} (κ γ μ : Fin n → ℝ)
    (wS : Matrix (Fin n) (Fin n) ℝ) (θS : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ κ i * samuilikReg μ wS θS i x - γ i * x i

lemma samuilikVecField_def {n : ℕ} (κ γ μ : Fin n → ℝ) (wS : Matrix (Fin n) (Fin n) ℝ)
    (θS : Fin n → ℝ) (x : Fin n → ℝ) :
    samuilikVecField κ γ μ wS θS x = fun i ↦ κ i * samuilikReg μ wS θS i x - γ i * x i := rfl

@[simp, grind =]
lemma samuilikVecField_apply {n : ℕ} (κ γ μ : Fin n → ℝ) (wS : Matrix (Fin n) (Fin n) ℝ)
    (θS : Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    samuilikVecField κ γ μ wS θS x i = κ i * samuilikReg μ wS θS i x - γ i * x i := rfl

namespace RegulatoryNetwork

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Signed regulator displacement sum `S_i(x) = ∑_j w_{ij} (x_j - θ_{ij})`. -/
@[nolint defsWithUnderscore]
abbrev weightedSum (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  Dynamics.RegulatoryNetwork.weightedSum G i x

lemma weightedSum_def (i : Fin n) (x : Fin n → ℝ) :
    G.weightedSum i x = ∑ j, G.w i j * (x j - G.θ i j) :=
  Dynamics.RegulatoryNetwork.weightedSum_def G i x

lemma weightedSum_withSteepness (lam' : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    (G.withSteepness lam').weightedSum i x = G.weightedSum i x :=
  Dynamics.RegulatoryNetwork.weightedSum_withSteepness G lam' i x

/-- Unified unbiased weighted-logistic regulatory function `f_i^{wgt}(x) = σ(λ S_i(x))`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev wgtReg (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  Dynamics.RegulatoryNetwork.wgtReg G i x

lemma wgtReg_def (i : Fin n) (x : Fin n → ℝ) :
    G.wgtReg i x = Real.sigmoid (G.lam * G.weightedSum i x) :=
  Dynamics.RegulatoryNetwork.wgtReg_def G i x

/-- Unified unbiased weighted-logistic ODE right-hand side `κ_i f_i^{wgt}(x) - γ_i x_i`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev wgtVecField (x : Fin n → ℝ) : Fin n → ℝ :=
  Dynamics.RegulatoryNetwork.wgtVecField G x

lemma wgtVecField_def (x : Fin n → ℝ) :
    G.wgtVecField x = fun i ↦ G.κ i * G.wgtReg i x - G.γ i * x i :=
  Dynamics.RegulatoryNetwork.wgtVecField_def G x

lemma wgtVecField_apply (x : Fin n → ℝ) (i : Fin n) :
    G.wgtVecField x i = G.κ i * G.wgtReg i x - G.γ i * x i :=
  Dynamics.RegulatoryNetwork.wgtVecField_apply G x i

end RegulatoryNetwork

/-- Dimensionless combinatorial logit shift `c(m) = -log(2^m - 1)` depending solely on `m`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bcwLogitShift (m : ℕ) : ℝ := -Real.log ((2 : ℝ) ^ m - 1)

lemma bcwLogitShift_def (m : ℕ) : bcwLogitShift m = -Real.log ((2 : ℝ) ^ m - 1) := rfl

@[simp, grind =]
lemma bcwLogitShift_one : bcwLogitShift 1 = 0 := by rw [bcwLogitShift_def]; norm_num

namespace RegulatoryNetwork

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Combinatorial bias `b_i = -log(2^{m_i} - 1) / λ` of the bias-corrected weighted model. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bcwBias (i : Fin n) : ℝ :=
  -Real.log ((2 : ℝ) ^ G.inDegree i - 1) / G.lam

lemma bcwBias_def (i : Fin n) : G.bcwBias i = -Real.log ((2 : ℝ) ^ G.inDegree i - 1) / G.lam := rfl

/-- `bcwBias` equals `bcwLogitShift (G.inDegree i) / G.lam`. -/
theorem bcwBias_eq_logitShift_div (i : Fin n) :
    G.bcwBias i = bcwLogitShift (G.inDegree i) / G.lam := rfl

/-- Bias-corrected weighted-logistic regulatory function
`f_i^{wgt,bc}(x) = σ(λ (S_i(x) + b_i))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bcwReg (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  Real.sigmoid (G.lam * (G.weightedSum i x + G.bcwBias i))

lemma bcwReg_def (i : Fin n) (x : Fin n → ℝ) :
    G.bcwReg i x = Real.sigmoid (G.lam * (G.weightedSum i x + G.bcwBias i)) := rfl

/-- Bias-corrected weighted-logistic ODE right-hand side
`F_i(x) = κ_i f_i^{wgt,bc}(x) - γ_i x_i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bcwVecField (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ G.κ i * G.bcwReg i x - G.γ i * x i

lemma bcwVecField_def (x : Fin n → ℝ) :
    G.bcwVecField x = fun i ↦ G.κ i * G.bcwReg i x - G.γ i * x i := rfl

@[simp, grind =]
lemma bcwVecField_apply (x : Fin n → ℝ) (i : Fin n) :
    G.bcwVecField x i = G.κ i * G.bcwReg i x - G.γ i * x i := rfl

/-- One-parameter family of logit-shifted single-sigmoid models `f̃_i(x; c) = σ(λ S_i(x) + c)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def shiftedWgtReg (i : Fin n) (c : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sigmoid (G.lam * G.weightedSum i x + c)

lemma shiftedWgtReg_def (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    G.shiftedWgtReg i c x = Real.sigmoid (G.lam * G.weightedSum i x + c) := rfl

end RegulatoryNetwork

end Papers.arxiv_2606_04709
