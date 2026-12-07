module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, S. Sivaranjani, and Jun Liu,
   "Set-Based Value Function Characterization and Neural Approximation of Stabilization Domains for
   Input-Constrained Discrete-Time Systems", arXiv:2604.00305 (v2),
   https://arxiv.org/abs/2604.00305. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00305.Reachability
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Basic

/-!
# Set-Based Value Functions, Sublevel Characterizations, and Continuity Properties

This module formalizes Section IV (lines 273–362) and Section IV-A (lines 388–501) of
Mohamed Serry, S. Sivaranjani, and Jun Liu, *"Set-Based Value Function Characterization and Neural
Approximation of Stabilization Domains for Input-Constrained Discrete-Time Systems"*
(`arXiv:2604.00305v2`), inside `namespace Papers.arxiv_2604_00305`.

## Main results

* `isAdmissibleStageCost_infDist_rpow`: Canonical stage cost $\alpha(x) = \mathrm{dist}(x,
  \mathcal{A})^p$.
* `continuous_sInf_image`, `continuous_sInf_image_hausdorffDist`,
  `continuous_setStageCost_hausdorffDist`: Lemma 6, Vietoris and
  Hausdorff metric continuity of $X \mapsto \inf_{x \in X} g(x)$ and $\Psi$.
* `sublevelVInfty_eq_sublevelWOne`, `sublevelVInfty_eq_domainOfStabilization`,
  `sublevelWOne_eq_domainOfStabilization`: Theorem 2,
  $\mathbb{V}_\infty = \mathbb{W}_1 = \mathcal{D}_{\mathcal{A}}$.
* `setValueV_pos_of_disjoint`, `setValueV_eq_zero_of_inter_nonempty`,
  `setValueW_pos_of_disjoint`, `setValueW_eq_zero_of_inter_nonempty`: Lemma 3 (positive
  definiteness of $\mathcal{V}$ and $\mathcal{W}$).
* `setValueV_anti`, `setValueW_anti`: Lemma 4.
* `setValueV_lt_top_of_mem_compactsIntersectingDOS`,
  `setValueV_lt_top_iff_mem_compactsIntersectingDOS`: Lemma 5.
* `continuousOn_setValueVReal`, `continuousOn_setValueV`,
  `continuousOn_setValueVReal_hausdorffDist`: Theorem 7, continuity of
  $\mathcal{V}$ on $\mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$.
* `tendsto_setValueV_atTop_of_disjoint`, `tendsto_setValueV_atTop_of_disjoint_hausdorffDist`:
  Theorem 8, boundary divergence $\mathcal{V}(X_k) \to \infty$ when
  $X \cap \mathcal{D}_{\mathcal{A}} = \emptyset$.
* `continuous_setValueW`, `continuous_setValueW_hausdorffDist`: Corollary 1, global continuity of
  $\mathcal{W}$ on $\mathcal{K}(E)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00305

open TopologicalSpace Filter Set
open scoped Topology ENNReal NNReal

/-! ### 1. Canonical Stage Cost and Properties of $\Psi$ (Lemma 6) -/

/-- The canonical choice $\alpha(x) = \mathrm{dist}(x, \mathcal{A})^p$ with $p > 0$ is an
admissible stage cost with $\underline{\alpha} = \overline{\alpha} = 1$ (Section IV, line 287). -/
theorem isAdmissibleStageCost_infDist_rpow {E : Type*} [PseudoMetricSpace E]
    (A : Set E) {p : ℝ} (hp : 0 < p) :
    IsAdmissibleStageCost A p 1 1 (fun x ↦ (Metric.infDist x A) ^ p) where
  continuous_α := (Metric.continuous_infDist_pt A).rpow_const (fun _ ↦ Or.inr (le_of_lt hp))
  α_low_pos := zero_lt_one
  α_high_pos := zero_lt_one
  lower_bound x := by simp
  upper_bound x := by simp

/-- For a continuous stage cost $\alpha$ and $X \in \mathcal{K}(E)$, the infimum $\Psi(X)$ is
attained at some point $y \in X$. -/
theorem exists_mem_eq_setStageCost {E : Type*} [TopologicalSpace E]
    {α : E → ℝ} (hα : Continuous α) (X : NonemptyCompacts E) :
    ∃ y ∈ X, α y = setStageCost α X := by
  have h_mem : sInf (α '' (X : Set E)) ∈ α '' (X : Set E) :=
    (X.isCompact.image hα).sInf_mem (X.nonempty.image α)
  rcases h_mem with ⟨y, hy, hy_eq⟩
  exact ⟨y, hy, hy_eq.trans (setStageCost_def α X).symm⟩

/-- For any $y \in X$, $\Psi(X) \le \alpha(y)$ whenever $\alpha$ is continuous. -/
theorem setStageCost_le_of_mem {E : Type*} [TopologicalSpace E]
    {α : E → ℝ} (hα : Continuous α) {X : NonemptyCompacts E} {y : E} (hy : y ∈ X) :
    setStageCost α X ≤ α y := by
  rw [setStageCost_def]
  exact csInf_le (X.isCompact.image hα).bddBelow (Set.mem_image_of_mem α hy)

/-- A lower bound $c \le \Psi(X)$ holds if and only if $c \le \alpha(y)$ for all $y \in X$. -/
theorem le_setStageCost_iff {E : Type*} [TopologicalSpace E]
    {α : E → ℝ} (hα : Continuous α) {X : NonemptyCompacts E} {c : ℝ} :
    c ≤ setStageCost α X ↔ ∀ y ∈ X, c ≤ α y := by
  rw [setStageCost_def, le_csInf_iff (X.isCompact.image hα).bddBelow (X.nonempty.image α),
    Set.forall_mem_image]
  rfl

/-- The set stage cost $\Psi$ reverses inclusion: if $X \subseteq Y$, then $\Psi(Y) \le \Psi(X)$. -/
theorem setStageCost_anti {E : Type*} [TopologicalSpace E]
    {α : E → ℝ} (hα : Continuous α) {X Y : NonemptyCompacts E} (hXY : X ≤ Y) :
    setStageCost α Y ≤ setStageCost α X := by
  rcases exists_mem_eq_setStageCost hα X with ⟨x, hx, hx_eq⟩
  rw [← hx_eq]
  exact setStageCost_le_of_mem hα (hXY hx)

/-- The infimum map $K \mapsto \inf K$ on `NonemptyCompacts ℝ` is continuous with respect to the
Vietoris/Hausdorff topology. -/
theorem continuous_sInf_real :
    Continuous (fun K : NonemptyCompacts ℝ ↦ sInf (K : Set ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro K₀
  rw [ContinuousAt, (nhds_basis_Ioo (sInf (K₀ : Set ℝ))).tendsto_right_iff]
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  have hU₁_open : IsOpen {K : NonemptyCompacts ℝ | (K : Set ℝ) ⊆ Set.Ioi a} :=
    NonemptyCompacts.isOpen_subsets_of_isOpen isOpen_Ioi
  have hU₂_open : IsOpen {K : NonemptyCompacts ℝ | ((K : Set ℝ) ∩ Set.Iio b).Nonempty} :=
    NonemptyCompacts.isOpen_inter_nonempty_of_isOpen isOpen_Iio
  have hK₀_U₁ : (K₀ : Set ℝ) ⊆ Set.Ioi a := by
    intro x hx
    exact ha.trans_le (csInf_le K₀.isCompact.bddBelow hx)
  have hK₀_U₂ : ((K₀ : Set ℝ) ∩ Set.Iio b).Nonempty :=
    ⟨sInf (K₀ : Set ℝ), K₀.isCompact.sInf_mem K₀.nonempty, hb⟩
  refine Filter.mem_of_superset ((hU₁_open.inter hU₂_open).mem_nhds ⟨hK₀_U₁, hK₀_U₂⟩) ?_
  rintro K ⟨hK₁, y, hyK, hyb⟩
  have h_min : sInf (K : Set ℝ) ∈ (K : Set ℝ) := K.isCompact.sInf_mem K.nonempty
  exact ⟨hK₁ h_min, (csInf_le K.isCompact.bddBelow hyK).trans_lt hyb⟩

/-- **Lemma 6** (`\label{Lem:InfIsCts}`, global continuity): For any continuous function
$g : E \to \mathbb{R}$, the infimum functional $X \mapsto \inf_{x \in X} g(x)$ is continuous on
$\mathcal{K}(E)$. -/
theorem continuous_sInf_image {E : Type*} [TopologicalSpace E]
    {g : E → ℝ} (hg : Continuous g) :
    Continuous (fun X : NonemptyCompacts E ↦ sInf (g '' (X : Set E))) :=
  continuous_sInf_real.comp hg.nonemptyCompacts_map

/-- **Lemma 6** (`\label{Lem:InfIsCts}`, domain restriction): For any continuous function
$g : E \to \mathbb{R}$ and subset $D \subseteq \mathcal{K}(E)$, the map
$X \mapsto \inf_{x \in X} g(x)$ is continuous on $D$. -/
theorem continuousOn_sInf_image {E : Type*} [TopologicalSpace E]
    {g : E → ℝ} (hg : Continuous g) (D : Set (NonemptyCompacts E)) :
    ContinuousOn (fun X : NonemptyCompacts E ↦ sInf (g '' (X : Set E))) D :=
  (continuous_sInf_image hg).continuousOn

/-- **Lemma 6** (`\label{Lem:InfIsCts}`, Hausdorff metric continuity): On a metric space $E$,
$X \mapsto \inf_{x \in X} g(x)$ is continuous with respect to the Hausdorff distance
$\mathbf{d}_{\mathrm{H}}^{\mathrm{s}}$. -/
theorem continuous_sInf_image_hausdorffDist {E : Type*} [MetricSpace E]
    {g : E → ℝ} (hg : Continuous g) (X : NonemptyCompacts E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Y : NonemptyCompacts E, Metric.hausdorffDist (Y : Set E) X < δ →
      |sInf (g '' (Y : Set E)) - sInf (g '' (X : Set E))| < ε := by
  rcases Metric.continuousAt_iff.mp (continuous_sInf_image hg).continuousAt ε hε with
    ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun Y hY ↦ ?_⟩
  rw [← NonemptyCompacts.dist_eq] at hY
  simpa only [Real.dist_eq] using hδ hY

/-- For a continuous stage cost $\alpha : E \to \mathbb{R}$, the set stage cost
$\Psi : \mathcal{K}(E) \to \mathbb{R}$ is continuous. -/
theorem continuous_setStageCost {E : Type*} [TopologicalSpace E]
    {α : E → ℝ} (hα : Continuous α) :
    Continuous (setStageCost α) := by
  have hfn : setStageCost α = fun X : NonemptyCompacts E ↦ sInf (α '' (X : Set E)) :=
    funext (setStageCost_def α)
  rw [hfn]
  exact continuous_sInf_image hα

/-- For a continuous stage cost $\alpha : E \to \mathbb{R}$, the set stage cost $\Psi$ is
continuous with respect to the Hausdorff distance $\mathbf{d}_{\mathrm{H}}^{\mathrm{s}}$. -/
theorem continuous_setStageCost_hausdorffDist {E : Type*} [MetricSpace E]
    {α : E → ℝ} (hα : Continuous α) (X : NonemptyCompacts E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Y : NonemptyCompacts E, Metric.hausdorffDist (Y : Set E) X < δ →
      |setStageCost α Y - setStageCost α X| < ε := by
  simpa only [setStageCost_def] using continuous_sInf_image_hausdorffDist hα X hε

/-! ### 2. Basic Properties of Value Functions $\mathcal{V}$ and $\mathcal{W}$ -/

/-- When $\alpha \ge 0$, $\mathcal{V}(X) < \infty$ if and only if the real series
$\sum_{k=0}^\infty \Psi(\mathcal{R}(X, k))$ is summable. -/
theorem setValueV_lt_top_iff_summable {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : ∀ x, 0 ≤ α x) (X : NonemptyCompacts E) :
    setValueV f hf U α X < ⊤ ↔
      Summable (fun k : ℕ ↦ setStageCost α (reachableCompacts f hf U X k)) := by
  have h_nn : ∀ k, 0 ≤ setStageCost α (reachableCompacts f hf U X k) :=
    fun k ↦ setStageCost_nonneg hα (reachableCompacts f hf U X k)
  constructor
  · intro hlt
    let term : ℕ → ℝ≥0 := fun k ↦ ⟨setStageCost α (reachableCompacts f hf U X k), h_nn k⟩
    have h_eq : (∑' k : ℕ, (term k : ℝ≥0∞)) = setValueV f hf U α X := by
      rw [setValueV_def]
      exact tsum_congr (fun k ↦ (ENNReal.ofReal_eq_coe_nnreal (h_nn k)).symm)
    have h_ne : (∑' k : ℕ, (term k : ℝ≥0∞)) ≠ ⊤ := h_eq.symm ▸ hlt.ne
    exact (NNReal.summable_coe.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.mp h_ne)).congr (fun k ↦ NNReal.coe_mk _ _)
  · intro hsum
    rw [setValueV_def, ← ENNReal.ofReal_tsum_of_nonneg h_nn hsum]
    exact ENNReal.ofReal_lt_top

/-- When $\alpha \ge 0$, `setValueVReal` equals the real infinite series
$\sum_{k=0}^\infty \Psi(\mathcal{R}(X, k))$. -/
theorem setValueVReal_eq_tsum {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : ∀ x, 0 ≤ α x) (X : NonemptyCompacts E) :
    setValueVReal f hf U α X =
      ∑' k : ℕ, setStageCost α (reachableCompacts f hf U X k) := by
  have h_nn : ∀ k, 0 ≤ setStageCost α (reachableCompacts f hf U X k) :=
    fun k ↦ setStageCost_nonneg hα (reachableCompacts f hf U X k)
  by_cases hsum : Summable (fun k : ℕ ↦ setStageCost α (reachableCompacts f hf U X k))
  · rw [setValueVReal_def, setValueV_def, ← ENNReal.ofReal_tsum_of_nonneg h_nn hsum,
      ENNReal.toReal_ofReal (tsum_nonneg h_nn)]
  · have htop : setValueV f hf U α X = ⊤ := by
      by_contra hne
      exact hsum ((setValueV_lt_top_iff_summable hf U hα X).mp (lt_top_iff_ne_top.mpr hne))
    rw [setValueVReal_def, htop, ENNReal.toReal_top, tsum_eq_zero_of_not_summable hsum]

/-- Whenever $\mathcal{V}(X) < \infty$, `ENNReal.ofReal (setValueVReal f hf U α X)` recovers
`setValueV f hf U α X`. -/
theorem ofReal_setValueVReal_eq_setValueV {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {X : NonemptyCompacts E}
    (hX : setValueV f hf U α X < ⊤) :
    ENNReal.ofReal (setValueVReal f hf U α X) = setValueV f hf U α X := by
  rw [setValueVReal_def]
  exact ENNReal.ofReal_toReal hX.ne

/-- The transformed value function $\mathcal{W}(X)$ is nonnegative for every
$X \in \mathcal{K}(E)$. -/
theorem setValueW_nonneg {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) :
    0 ≤ setValueW f hf U α X := by
  rw [setValueW_def]
  split_ifs
  · exact zero_le_one
  · have hexp : Real.exp (-(setValueV f hf U α X).toReal) ≤ 1 := by
      rw [Real.exp_le_one_iff, Left.neg_nonpos_iff]
      exact ENNReal.toReal_nonneg
    linarith

/-- The transformed value function $\mathcal{W}(X)$ is bounded above by $1$ for every
$X \in \mathcal{K}(E)$. -/
theorem setValueW_le_one {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) :
    setValueW f hf U α X ≤ 1 := by
  rw [setValueW_def]
  split_ifs
  · exact le_rfl
  · linarith [Real.exp_pos (-(setValueV f hf U α X).toReal)]

/-- $\mathcal{W}(X) < 1$ if and only if $\mathcal{V}(X) < \infty$. -/
theorem setValueW_lt_one_iff_setValueV_lt_top {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) :
    setValueW f hf U α X < 1 ↔ setValueV f hf U α X < ⊤ := by
  rw [setValueW_def]
  split_ifs with htop
  · simp [htop]
  · refine ⟨fun _ ↦ lt_top_iff_ne_top.mpr htop, fun _ ↦ ?_⟩
    linarith [Real.exp_pos (-(setValueV f hf U α X).toReal)]

/-- $\mathcal{W}(X) = 1$ if and only if $\mathcal{V}(X) = \infty$. -/
theorem setValueW_eq_one_iff_setValueV_eq_top {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) :
    setValueW f hf U α X = 1 ↔ setValueV f hf U α X = ⊤ := by
  rw [← not_iff_not]
  have hiff := setValueW_lt_one_iff_setValueV_lt_top f hf U α X
  rw [lt_top_iff_ne_top] at hiff
  refine ⟨fun hne ↦ hiff.mp (lt_of_le_of_ne (setValueW_le_one f hf U α X) hne),
    fun hne ↦ ne_of_lt (hiff.mpr hne)⟩

/-- When $\mathcal{V}(X) < \infty$, $\mathcal{W}(X) = 1 - \exp(-\mathcal{V}_{\mathbb{R}}(X))$. -/
theorem setValueW_eq_one_sub_exp_of_lt_top {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {X : NonemptyCompacts E}
    (hX : setValueV f hf U α X < ⊤) :
    setValueW f hf U α X = 1 - Real.exp (-setValueVReal f hf U α X) := by
  have hne : setValueV f hf U α X ≠ ⊤ := hX.ne
  simp [setValueW_def, setValueVReal_def, hne]

/-- **Theorem 2** (`\label{thm:DOASublevel}`, first equality):
$\mathbb{V}_\infty = \mathbb{W}_1$. -/
theorem sublevelVInfty_eq_sublevelWOne {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) :
    sublevelVInfty f hf U α = sublevelWOne f hf U α := by
  ext x
  simp only [mem_sublevelVInfty_iff, mem_sublevelWOne_iff, setValueW_lt_one_iff_setValueV_lt_top]

/-! ### 3. Properties of Value Functions on $\mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$ -/

/-- Under Assumption 1, $\mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$ is an open subset of
$\mathcal{K}(E)$ (used in Theorem 7, line 445). -/
theorem isOpen_compactsIntersectingDOS {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    {U : Set U_sp} {A : Set E} {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (hstab : IsLocallyLpStabilizable f U A r M p lam) :
    IsOpen (compactsIntersectingDOS f U A) := by
  rw [compactsIntersectingDOS_def]
  exact NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (isOpen_domainOfStabilization hf hstab)

/-- If $X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$, then $\mathcal{R}(X, k) \in
\mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$ for every $k \in \mathbb{N}$. -/
theorem reachableCompacts_mem_compactsIntersectingDOS {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E}
    {X : NonemptyCompacts E} (hX : X ∈ compactsIntersectingDOS f (U : Set U_sp) A) (k : ℕ) :
    reachableCompacts f hf U X k ∈ compactsIntersectingDOS f (U : Set U_sp) A := by
  rw [mem_compactsIntersectingDOS_iff] at hX ⊢
  rcases hX with ⟨x, hxX, hx_dos⟩
  rw [mem_domainOfStabilization_iff] at hx_dos
  rcases hx_dos with ⟨π, hπ, h_tendsto⟩
  have hπ' := mem_admissibleSignals_iff.mp hπ
  refine ⟨Dynamics.autonomousRollout f x π k, ?_, ?_⟩
  · rw [coe_reachableCompacts]
    exact autonomousRollout_mem_reachableSet hxX hπ k
  · rw [mem_domainOfStabilization_iff]
    refine ⟨fun j ↦ π (k + j), mem_admissibleSignals_iff.mpr fun j ↦ hπ' (k + j), ?_⟩
    have h_shift := (Filter.tendsto_add_atTop_iff_nat k).mpr h_tendsto
    refine h_shift.congr (fun j ↦ ?_)
    rw [Nat.add_comm j k, Dynamics.autonomousRollout_add]

/-- **Lemma 3** (Positive definiteness of $\mathcal{V}$, positive case, lines 398–401): For any
$X \in \mathcal{K}(E)$ disjoint from a nonempty closed target set $\mathcal{A}$,
$\mathcal{V}(X) > 0$. -/
theorem setValueV_pos_of_disjoint {E U_sp : Type*} [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {p_bar α_low α_high : ℝ} {α : E → ℝ}
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hA_closed : IsClosed A)
    (hA_ne : A.Nonempty) {X : NonemptyCompacts E} (hdisj : Disjoint (X : Set E) A) :
    0 < setValueV f hf U α X := by
  rcases exists_mem_eq_setStageCost hα.continuous_α X with ⟨x, hxX, hx_eq⟩
  have hx_notMem : x ∉ closure A := by
    rw [hA_closed.closure_eq]
    exact Set.disjoint_left.mp hdisj hxX
  have h_pos : 0 < setStageCost α (reachableCompacts f hf U X 0) := by
    rw [reachableCompacts_zero, ← hx_eq]
    exact hα.pos_of_notMem_closure hA_ne hx_notMem
  rw [setValueV_def]
  exact (ENNReal.ofReal_pos.mpr h_pos).trans_le
    (le_tsum (fun k : ℕ ↦ ENNReal.ofReal (setStageCost α (reachableCompacts f hf U X k))) 0)

/-- **Lemma 3** (Positive definiteness of $\mathcal{W}$, positive case, lines 398–401): For any
$X \in \mathcal{K}(E)$ disjoint from a nonempty closed target set $\mathcal{A}$,
$\mathcal{W}(X) > 0$. -/
theorem setValueW_pos_of_disjoint {E U_sp : Type*} [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {p_bar α_low α_high : ℝ} {α : E → ℝ}
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hA_closed : IsClosed A)
    (hA_ne : A.Nonempty) {X : NonemptyCompacts E} (hdisj : Disjoint (X : Set E) A) :
    0 < setValueW f hf U α X := by
  have hV_pos : 0 < setValueV f hf U α X :=
    setValueV_pos_of_disjoint hf U hα hA_closed hA_ne hdisj
  rw [setValueW_def]
  split_ifs with htop
  · exact zero_lt_one
  · have h_toReal_pos : 0 < (setValueV f hf U α X).toReal :=
      ENNReal.toReal_pos hV_pos.ne' htop
    have hexp_lt : Real.exp (-(setValueV f hf U α X).toReal) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h_toReal_pos)
    linarith

/-- **Lemma 3** (Positive definiteness of $\mathcal{V}$, zero case, lines 398–402): Whenever
$X \cap \mathcal{A} \neq \emptyset$ for a controlled invariant set $\mathcal{A}$,
$\mathcal{V}(X) = 0$. -/
theorem setValueV_eq_zero_of_inter_nonempty {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {p_bar α_low α_high : ℝ} {α : E → ℝ}
    (hA : Dynamics.IsControlInvariantSet f Set.univ (U : Set U_sp) A)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : 0 < p_bar)
    {X : NonemptyCompacts E} (hinter : ((X : Set E) ∩ A).Nonempty) :
    setValueV f hf U α X = 0 := by
  rcases hinter with ⟨x, hxX, hxA⟩
  rcases exists_admissibleSignal_mem_of_isControlInvariantSet hA U.nonempty hxA with ⟨π, hπ, hπA⟩
  have h_term_zero : ∀ k : ℕ, setStageCost α (reachableCompacts f hf U X k) = 0 := by
    intro k
    have h_mem : Dynamics.autonomousRollout f x π k ∈ reachableCompacts f hf U X k := by
      change Dynamics.autonomousRollout f x π k ∈ (reachableCompacts f hf U X k : Set E)
      rw [coe_reachableCompacts]
      exact autonomousRollout_mem_reachableSet hxX hπ k
    have h_le : setStageCost α (reachableCompacts f hf U X k) ≤ 0 := by
      calc setStageCost α (reachableCompacts f hf U X k)
        _ ≤ α (Dynamics.autonomousRollout f x π k) := setStageCost_le_of_mem hα.continuous_α h_mem
        _ = 0 := hα.eq_zero_of_mem (hπA k) hp
    exact le_antisymm h_le (setStageCost_nonneg hα.nonneg (reachableCompacts f hf U X k))
  simp [setValueV_def, h_term_zero]

/-- **Lemma 3** (Positive definiteness of $\mathcal{W}$, zero case, lines 398–402): Whenever
$X \cap \mathcal{A} \neq \emptyset$ for a controlled invariant set $\mathcal{A}$,
$\mathcal{W}(X) = 0$. -/
theorem setValueW_eq_zero_of_inter_nonempty {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {p_bar α_low α_high : ℝ} {α : E → ℝ}
    (hA : Dynamics.IsControlInvariantSet f Set.univ (U : Set U_sp) A)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : 0 < p_bar)
    {X : NonemptyCompacts E} (hinter : ((X : Set E) ∩ A).Nonempty) :
    setValueW f hf U α X = 0 := by
  have hV : setValueV f hf U α X = 0 :=
    setValueV_eq_zero_of_inter_nonempty hf U hA hα hp hinter
  simp [setValueW_def, hV]

/-- **Lemma 4** (`\label{lem:Monotonicity}`, monotonicity of $\mathcal{V}$, lines 408–417):
If $X \subseteq Y$, then $\mathcal{V}(Y) \le \mathcal{V}(X)$. -/
theorem setValueV_anti {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : Continuous α)
    {X Y : NonemptyCompacts E} (hXY : X ≤ Y) :
    setValueV f hf U α Y ≤ setValueV f hf U α X := by
  rw [setValueV_def, setValueV_def]
  refine tsum_le_tsum (fun k ↦ ENNReal.ofReal_le_ofReal ?_)
  exact setStageCost_anti hα (reachableCompacts_mono f hf U hXY k)

/-- **Lemma 4** (`\label{lem:Monotonicity}`, monotonicity of $\mathcal{W}$, lines 408–417):
If $X \subseteq Y$, then $\mathcal{W}(Y) \le \mathcal{W}(X)$. -/
theorem setValueW_anti {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : Continuous α)
    {X Y : NonemptyCompacts E} (hXY : X ≤ Y) :
    setValueW f hf U α Y ≤ setValueW f hf U α X := by
  have hV : setValueV f hf U α Y ≤ setValueV f hf U α X := setValueV_anti hf U hα hXY
  by_cases hX : setValueV f hf U α X = ⊤
  · have hWX : setValueW f hf U α X = 1 := by simp [setValueW_def, hX]
    rw [hWX]
    exact setValueW_le_one f hf U α Y
  · have hY : setValueV f hf U α Y ≠ ⊤ := ne_top_of_le_ne_top hX hV
    have hWX : setValueW f hf U α X = 1 - Real.exp (-(setValueV f hf U α X).toReal) := by
      simp [setValueW_def, hX]
    have hWY : setValueW f hf U α Y = 1 - Real.exp (-(setValueV f hf U α Y).toReal) := by
      simp [setValueW_def, hY]
    rw [hWY, hWX]
    have h_toReal : (setValueV f hf U α Y).toReal ≤ (setValueV f hf U α X).toReal :=
      ENNReal.toReal_mono hX hV
    have hexp : Real.exp (-(setValueV f hf U α X).toReal) ≤
        Real.exp (-(setValueV f hf U α Y).toReal) :=
      Real.exp_le_exp.mpr (neg_le_neg h_toReal)
    linarith

/-- If a reachable state $y \in \mathcal{R}(Y, N)$ has $\mathrm{dist}(y, \mathcal{A}) \le s$ with
$s \in [0, r]$, then for all $k \in \mathbb{N}$,
$\Psi(\mathcal{R}(Y, N + k)) \le \overline{\alpha} M^{\bar{p}} \lambda(s, k)^{\bar{p}}$. -/
theorem setStageCost_add_le_of_mem_reachableCompacts {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {Y : NonemptyCompacts E} {N : ℕ} {y : E} (hy : y ∈ reachableCompacts f hf U Y N)
    {s : ℝ} (hs : s ∈ Set.Icc 0 r) (hys : Metric.infDist y A ≤ s) :
    ∀ k : ℕ, setStageCost α (reachableCompacts f hf U Y (N + k)) ≤
      α_high * M ^ p_bar * (lam s k) ^ p_bar := by
  have hy_r : Metric.infDist y A ≤ r := hys.trans hs.2
  have hy_mem_Icc : Metric.infDist y A ∈ Set.Icc 0 r := ⟨Metric.infDist_nonneg, hy_r⟩
  have hp_bar_pos : 0 < p_bar := lt_of_lt_of_le hstab.p_pos hp
  have hM_nonneg : 0 ≤ M := zero_le_one.trans hstab.one_le_M
  rcases hstab.exists_stabilizing_signal y hy_r with ⟨π, hπ, hbound⟩
  intro k
  have h_traj_mem : Dynamics.autonomousRollout f y π k ∈ reachableCompacts f hf U Y (N + k) := by
    rw [reachableCompacts_add]
    change Dynamics.autonomousRollout f y π k ∈
      (reachableCompacts f hf U (reachableCompacts f hf U Y N) k : Set E)
    rw [coe_reachableCompacts]
    exact autonomousRollout_mem_reachableSet hy hπ k
  have h_dist_le : Metric.infDist (Dynamics.autonomousRollout f y π k) A ≤ M * lam s k :=
    (hbound k).trans (mul_le_mul_of_nonneg_left
      (hstab.monotoneOn_lam k hy_mem_Icc hs hys) hM_nonneg)
  calc setStageCost α (reachableCompacts f hf U Y (N + k))
    _ ≤ α (Dynamics.autonomousRollout f y π k) := setStageCost_le_of_mem hα.continuous_α h_traj_mem
    _ ≤ α_high * (Metric.infDist (Dynamics.autonomousRollout f y π k) A) ^ p_bar :=
        hα.upper_bound (Dynamics.autonomousRollout f y π k)
    _ ≤ α_high * (M * lam s k) ^ p_bar :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow Metric.infDist_nonneg h_dist_le (le_of_lt hp_bar_pos))
          (le_of_lt hα.α_high_pos)
    _ = α_high * M ^ p_bar * (lam s k) ^ p_bar := by
        rw [Real.mul_rpow hM_nonneg (hstab.lam_nonneg hs k), ← mul_assoc]

/-- Summability and tail bound for $\sum_k \Psi(\mathcal{R}(Y, k))$ when $\mathcal{R}(Y, N)$
contains a point $y$ with $\mathrm{dist}(y, \mathcal{A}) \le s \le r$. -/
theorem summable_and_tsum_add_le_of_mem_reachableCompacts {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {Y : NonemptyCompacts E} {N : ℕ} {y : E} (hy : y ∈ reachableCompacts f hf U Y N)
    {s : ℝ} (hs : s ∈ Set.Icc 0 r) (hys : Metric.infDist y A ≤ s) :
    Summable (fun k : ℕ ↦ setStageCost α (reachableCompacts f hf U Y k)) ∧
      (∑' k : ℕ, setStageCost α (reachableCompacts f hf U Y (k + N))) ≤
        α_high * M ^ p_bar * ∑' k : ℕ, (lam s k) ^ p_bar := by
  have h_bound := setStageCost_add_le_of_mem_reachableCompacts hf U hstab hα hp hy hs hys
  have h_lam_sum : Summable (fun k : ℕ ↦ α_high * M ^ p_bar * (lam s k) ^ p_bar) :=
    (hstab.summable_rpow_of_le hp hs).mul_left (α_high * M ^ p_bar)
  have h_tail_sum : Summable (fun k : ℕ ↦ setStageCost α (reachableCompacts f hf U Y (k + N))) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ setStageCost_nonneg hα.nonneg (reachableCompacts f hf U Y (k + N)))
      (fun k ↦ ?_) h_lam_sum
    rw [Nat.add_comm k N]
    exact h_bound k
  refine ⟨(summable_nat_add_iff N).mp h_tail_sum, ?_⟩
  rw [← tsum_mul_left]
  refine h_tail_sum.tsum_le_tsum (fun k ↦ ?_) h_lam_sum
  rw [Nat.add_comm k N]
  exact h_bound k

/-- **Lemma 5** (`\label{lem:VFinite}`, lines 421–423): For all
$X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$, $\mathcal{V}(X) < \infty$. -/
theorem setValueV_lt_top_of_mem_compactsIntersectingDOS {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {X : NonemptyCompacts E} (hX : X ∈ compactsIntersectingDOS f (U : Set U_sp) A) :
    setValueV f hf U α X < ⊤ := by
  rw [mem_compactsIntersectingDOS_iff] at hX
  rcases hX with ⟨x, hxX, hx_dos⟩
  rw [mem_domainOfStabilization_iff] at hx_dos
  rcases hx_dos with ⟨π₁, hπ₁, h_tendsto⟩
  have h_ev : ∀ᶠ k in Filter.atTop,
      Metric.infDist (Dynamics.autonomousRollout f x π₁ k) A < r :=
    h_tendsto.eventually (gt_mem_nhds hstab.r_pos)
  rcases h_ev.exists with ⟨N, hN⟩
  have hy_mem : Dynamics.autonomousRollout f x π₁ N ∈ reachableCompacts f hf U X N := by
    change Dynamics.autonomousRollout f x π₁ N ∈ (reachableCompacts f hf U X N : Set E)
    rw [coe_reachableCompacts]
    exact autonomousRollout_mem_reachableSet hxX hπ₁ N
  have hr_mem : r ∈ Set.Icc 0 r := ⟨le_of_lt hstab.r_pos, le_rfl⟩
  rw [setValueV_lt_top_iff_summable hf U hα.nonneg X]
  exact (summable_and_tsum_add_le_of_mem_reachableCompacts hf U hstab hα hp
    hy_mem hr_mem (le_of_lt hN)).1

/-- If $X \notin \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$, then every state
$y \in \mathcal{R}(X, k)$ at every time $k \in \mathbb{N}$ satisfies
$\mathrm{dist}(y, \mathcal{A}) > r$. -/
theorem infDist_gt_of_notMem_compactsIntersectingDOS {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p : ℝ} {lam : ℝ → ℕ → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    {X : NonemptyCompacts E} (hX : X ∉ compactsIntersectingDOS f (U : Set U_sp) A)
    (k : ℕ) {y : E} (hy : y ∈ reachableCompacts f hf U X k) :
    r < Metric.infDist y A := by
  by_contra h_not_lt
  have h_le : Metric.infDist y A ≤ r := le_of_not_gt h_not_lt
  rw [mem_reachableCompacts_iff] at hy
  rcases hy with ⟨x, hxX, π₁, hπ₁, rfl⟩
  rw [mem_compactsIntersectingDOS_iff] at hX
  exact hX ⟨x, hxX, mem_domainOfStabilization_of_autonomousRollout_infDist_le hstab hπ₁ h_le⟩

/-- If $X \notin \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$, then
$\Psi(\mathcal{R}(X, k)) \ge \underline{\alpha}\, r^{\bar{p}}$ for every $k \in \mathbb{N}$. -/
theorem setStageCost_reachableCompacts_ge_of_notMem_compactsIntersectingDOS {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {X : NonemptyCompacts E} (hX : X ∉ compactsIntersectingDOS f (U : Set U_sp) A) (k : ℕ) :
    α_low * r ^ p_bar ≤ setStageCost α (reachableCompacts f hf U X k) := by
  rw [le_setStageCost_iff hα.continuous_α]
  intro y hy
  have hy_gt : r < Metric.infDist y A :=
    infDist_gt_of_notMem_compactsIntersectingDOS hf U hstab hX k hy
  have hp_bar_pos : 0 < p_bar := lt_of_lt_of_le hstab.p_pos hp
  calc α_low * r ^ p_bar
    _ ≤ α_low * (Metric.infDist y A) ^ p_bar :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_of_lt hstab.r_pos) (le_of_lt hy_gt) (le_of_lt hp_bar_pos))
          (le_of_lt hα.α_low_pos)
    _ ≤ α y := hα.lower_bound y

/-- Exact characterization of finiteness of $\mathcal{V}(X)$:
$\mathcal{V}(X) < \infty \iff X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$. -/
theorem setValueV_lt_top_iff_mem_compactsIntersectingDOS {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    (X : NonemptyCompacts E) :
    setValueV f hf U α X < ⊤ ↔ X ∈ compactsIntersectingDOS f (U : Set U_sp) A := by
  constructor
  · intro hlt
    by_contra hnot
    have hsum := (setValueV_lt_top_iff_summable hf U hα.nonneg X).mp hlt
    have h_zero := hsum.tendsto_atTop_zero
    have h_pos : 0 < α_low * r ^ p_bar :=
      mul_pos hα.α_low_pos (Real.rpow_pos_of_pos hstab.r_pos p_bar)
    have h_ev := h_zero.eventually (gt_mem_nhds h_pos)
    rcases h_ev.exists with ⟨k, hk⟩
    have h_ge :=
      setStageCost_reachableCompacts_ge_of_notMem_compactsIntersectingDOS hf U hstab hα hp hnot k
    linarith
  · exact setValueV_lt_top_of_mem_compactsIntersectingDOS hf U hstab hα hp

/-- Exact characterization of $\mathcal{W}(X) < 1$:
$\mathcal{W}(X) < 1 \iff X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$. -/
theorem setValueW_lt_one_iff_mem_compactsIntersectingDOS {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    (X : NonemptyCompacts E) :
    setValueW f hf U α X < 1 ↔ X ∈ compactsIntersectingDOS f (U : Set U_sp) A :=
  (setValueW_lt_one_iff_setValueV_lt_top f hf U α X).trans
    (setValueV_lt_top_iff_mem_compactsIntersectingDOS hf U hstab hα hp X)

/-- **Theorem 2** (`\label{thm:DOASublevel}`, characterization of $\mathbb{V}_\infty$,
lines 301–361): Under Assumption 1 and two-sided power bounds on $\alpha$ with $\bar{p} \ge p$,
$\mathbb{V}_\infty = \mathcal{D}_{\mathcal{A}}$. -/
theorem sublevelVInfty_eq_domainOfStabilization {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar) :
    sublevelVInfty f hf U α = domainOfStabilization f (U : Set U_sp) A := by
  ext x
  rw [mem_sublevelVInfty_iff, setValueV_lt_top_iff_mem_compactsIntersectingDOS hf U hstab hα hp,
    mem_compactsIntersectingDOS_iff]
  simp

/-- **Theorem 2** (`\label{thm:DOASublevel}`, characterization of $\mathbb{W}_1$,
lines 301–361): Under Assumption 1 and two-sided power bounds on $\alpha$ with $\bar{p} \ge p$,
$\mathbb{W}_1 = \mathcal{D}_{\mathcal{A}}$. -/
theorem sublevelWOne_eq_domainOfStabilization {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar) :
    sublevelWOne f hf U α = domainOfStabilization f (U : Set U_sp) A := by
  rw [← sublevelVInfty_eq_sublevelWOne, sublevelVInfty_eq_domainOfStabilization hf U hstab hα hp]

/-! ### 4. Continuity of $\mathcal{V}$, Boundary Divergence, and Global Continuity -/

/-- Continuity of the finite partial sum
$Y \mapsto \sum_{k=0}^{N-1} \Psi(\mathcal{R}(Y, k))$ on $\mathcal{K}(E)$. -/
theorem continuous_sum_setStageCost_reachableCompacts {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : Continuous α) (N : ℕ) :
    Continuous (fun Y : NonemptyCompacts E ↦
      ∑ k ∈ Finset.range N, setStageCost α (reachableCompacts f hf U Y k)) := by
  induction N with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add ((continuous_setStageCost hα).comp (continuous_reachableCompacts f hf U m))

/-- At any $X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$, the real-valued value function
`setValueVReal` is continuous at $X$. -/
theorem continuousAt_setValueVReal_of_mem_compactsIntersectingDOS {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {X : NonemptyCompacts E} (hX : X ∈ compactsIntersectingDOS f (U : Set U_sp) A) :
    ContinuousAt (setValueVReal f hf U α) X := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  let φ : ℝ → ℝ := fun s ↦ 2 * (α_high * M ^ p_bar * ∑' k : ℕ, (lam s k) ^ p_bar)
  have hφ_lim : Filter.Tendsto φ (nhdsWithin 0 (Set.Icc 0 r)) (nhds 0) := by
    simpa [φ] using (tendsto_const_nhds.mul (hstab.tendsto_tsum_rpow_zero hp)).const_mul 2
  rcases (Metric.tendsto_nhdsWithin_nhds.mp hφ_lim) (η / 2) hη2 with ⟨δ, hδ_pos, hδ⟩
  let ε : ℝ := min r (δ / 2)
  have hε_pos : 0 < ε := lt_min hstab.r_pos (half_pos hδ_pos)
  have hε_le_r : ε ≤ r := min_le_left r (δ / 2)
  have hε_mem : ε ∈ Set.Icc 0 r := ⟨le_of_lt hε_pos, hε_le_r⟩
  have hε_dist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_right r (δ / 2)).trans_lt (half_lt_self hδ_pos)
  have hφε_lt : φ ε < η / 2 := by
    have h1 := hδ hε_mem hε_dist
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self (φ ε)).trans_lt h1
  rw [mem_compactsIntersectingDOS_iff] at hX
  rcases hX with ⟨x, hxX, hx_dos⟩
  rw [mem_domainOfStabilization_iff] at hx_dos
  rcases hx_dos with ⟨π₁, hπ₁, h_tendsto⟩
  have h_ev : ∀ᶠ k in Filter.atTop,
      Metric.infDist (Dynamics.autonomousRollout f x π₁ k) A < ε :=
    h_tendsto.eventually (gt_mem_nhds hε_pos)
  rcases h_ev.exists with ⟨N, hN⟩
  have hy₀_mem : Dynamics.autonomousRollout f x π₁ N ∈ reachableCompacts f hf U X N := by
    change Dynamics.autonomousRollout f x π₁ N ∈ (reachableCompacts f hf U X N : Set E)
    rw [coe_reachableCompacts]
    exact autonomousRollout_mem_reachableSet hxX hπ₁ N
  let O : Set E := {y : E | Metric.infDist y A < ε}
  have hO_open : IsOpen O := isOpen_Iio.preimage (Metric.continuous_infDist_pt A)
  let W₁ : Set (NonemptyCompacts E) :=
    (fun Y ↦ reachableCompacts f hf U Y N) ⁻¹'
      {Z : NonemptyCompacts E | ((Z : Set E) ∩ O).Nonempty}
  have hW₁_open : IsOpen W₁ :=
    (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hO_open).preimage
      (continuous_reachableCompacts f hf U N)
  have hX_W₁ : X ∈ W₁ := ⟨Dynamics.autonomousRollout f x π₁ N, hy₀_mem, hN⟩
  let S : NonemptyCompacts E → ℝ :=
    fun Y ↦ ∑ k ∈ Finset.range N, setStageCost α (reachableCompacts f hf U Y k)
  have hS_cont : Continuous S :=
    continuous_sum_setStageCost_reachableCompacts hf U hα.continuous_α N
  have hS_ev : ∀ᶠ Y in nhds X, dist (S Y) (S X) < η / 2 :=
    (Metric.tendsto_nhds.mp hS_cont.continuousAt) (η / 2) hη2
  filter_upwards [hW₁_open.mem_nhds hX_W₁, hS_ev] with Y hY_W₁ hSY
  rcases hY_W₁ with ⟨y, hy_mem, hy_lt⟩
  have hX_tail := summable_and_tsum_add_le_of_mem_reachableCompacts hf U hstab hα hp
    hy₀_mem hε_mem (le_of_lt hN)
  have hY_tail := summable_and_tsum_add_le_of_mem_reachableCompacts hf U hstab hα hp
    hy_mem hε_mem (le_of_lt hy_lt)
  have hVX_split : setValueVReal f hf U α X =
      S X + ∑' k : ℕ, setStageCost α (reachableCompacts f hf U X (k + N)) := by
    rw [setValueVReal_eq_tsum hf U hα.nonneg X, ← hX_tail.1.sum_add_tsum_nat_add N]
  have hVY_split : setValueVReal f hf U α Y =
      S Y + ∑' k : ℕ, setStageCost α (reachableCompacts f hf U Y (k + N)) := by
    rw [setValueVReal_eq_tsum hf U hα.nonneg Y, ← hY_tail.1.sum_add_tsum_nat_add N]
  have hTX_nn : 0 ≤ ∑' k : ℕ, setStageCost α (reachableCompacts f hf U X (k + N)) :=
    tsum_nonneg (fun k ↦ setStageCost_nonneg hα.nonneg _)
  have hTY_nn : 0 ≤ ∑' k : ℕ, setStageCost α (reachableCompacts f hf U Y (k + N)) :=
    tsum_nonneg (fun k ↦ setStageCost_nonneg hα.nonneg _)
  have hTX_le := hX_tail.2
  have hTY_le := hY_tail.2
  rw [Real.dist_eq] at hSY ⊢
  rw [hVY_split, hVX_split]
  have h_abs : |(S Y + ∑' k : ℕ, setStageCost α (reachableCompacts f hf U Y (k + N))) -
      (S X + ∑' k : ℕ, setStageCost α (reachableCompacts f hf U X (k + N)))| ≤
      |S Y - S X| + (∑' k : ℕ, setStageCost α (reachableCompacts f hf U Y (k + N))) +
        ∑' k : ℕ, setStageCost α (reachableCompacts f hf U X (k + N)) := by
    have h1 : (S Y + ∑' k : ℕ, setStageCost α (reachableCompacts f hf U Y (k + N))) -
        (S X + ∑' k : ℕ, setStageCost α (reachableCompacts f hf U X (k + N))) =
        (S Y - S X) + ((∑' k : ℕ, setStageCost α (reachableCompacts f hf U Y (k + N))) -
          ∑' k : ℕ, setStageCost α (reachableCompacts f hf U X (k + N))) := by ring
    rw [h1]
    have h2 := abs_add_le (S Y - S X)
      ((∑' k : ℕ, setStageCost α (reachableCompacts f hf U Y (k + N))) -
        ∑' k : ℕ, setStageCost α (reachableCompacts f hf U X (k + N)))
    have h3 : |(∑' k : ℕ, setStageCost α (reachableCompacts f hf U Y (k + N))) -
        ∑' k : ℕ, setStageCost α (reachableCompacts f hf U X (k + N))| ≤
        (∑' k : ℕ, setStageCost α (reachableCompacts f hf U Y (k + N))) +
          ∑' k : ℕ, setStageCost α (reachableCompacts f hf U X (k + N)) := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hφ_def : φ ε = 2 * (α_high * M ^ p_bar * ∑' k : ℕ, (lam ε k) ^ p_bar) := rfl
  linarith

/-- **Theorem 7** (`\label{thm:VCts}`, real-valued version, lines 432–463): The real-valued value
function `setValueVReal` is continuous on $\mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$. -/
theorem continuousOn_setValueVReal {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar) :
    ContinuousOn (setValueVReal f hf U α) (compactsIntersectingDOS f (U : Set U_sp) A) :=
  fun _ hX ↦ (continuousAt_setValueVReal_of_mem_compactsIntersectingDOS
    hf U hstab hα hp hX).continuousWithinAt

/-- **Theorem 7** (`\label{thm:VCts}`, extended-real version, lines 432–463): The value function
$\mathcal{V}$ is continuous on $\mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$. -/
theorem continuousOn_setValueV {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar) :
    ContinuousOn (setValueV f hf U α) (compactsIntersectingDOS f (U : Set U_sp) A) := by
  refine (ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_setValueVReal hf U hstab hα hp)).congr (fun X hX ↦ ?_)
  exact (ofReal_setValueVReal_eq_setValueV hf U α
    (setValueV_lt_top_of_mem_compactsIntersectingDOS hf U hstab hα hp hX)).symm

/-- **Theorem 7** (`\label{thm:VCts}`, Hausdorff metric $\varepsilon$-$\delta$ form): On a metric
space $E$, `setValueVReal` is continuous at every $X \in \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$
with respect to $\mathbf{d}_{\mathrm{H}}^{\mathrm{s}}$. -/
theorem continuousOn_setValueVReal_hausdorffDist {E U_sp : Type*}
    [MetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {X : NonemptyCompacts E} (hX : X ∈ compactsIntersectingDOS f (U : Set U_sp) A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Y : NonemptyCompacts E, Metric.hausdorffDist (Y : Set E) X < δ →
      |setValueVReal f hf U α Y - setValueVReal f hf U α X| < ε := by
  rcases Metric.continuousAt_iff.mp
      (continuousAt_setValueVReal_of_mem_compactsIntersectingDOS hf U hstab hα hp hX) ε hε with
    ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun Y hY ↦ ?_⟩
  rw [← NonemptyCompacts.dist_eq] at hY
  simpa only [Real.dist_eq] using hδ hY

/-- For any $X \notin \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$ and any threshold $B \in \mathbb{R}$,
$\mathcal{V}(Z) \ge \mathrm{ofReal}(B)$ for all $Z$ in a neighborhood of $X$ in $\mathcal{K}(E)$. -/
theorem eventually_ofReal_le_setValueV_nhds_of_notMem_compactsIntersectingDOS {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {X : NonemptyCompacts E} (hX : X ∉ compactsIntersectingDOS f (U : Set U_sp) A) (B : ℝ) :
    ∀ᶠ Z in nhds X, ENNReal.ofReal B ≤ setValueV f hf U α Z := by
  let c : ℝ := α_low * r ^ p_bar
  have hc_pos : 0 < c := mul_pos hα.α_low_pos (Real.rpow_pos_of_pos hstab.r_pos p_bar)
  have hc2_pos : 0 < c / 2 := half_pos hc_pos
  rcases exists_nat_gt (B / (c / 2)) with ⟨T, hT⟩
  have hB_lt : B < T * (c / 2) := (div_lt_iff₀ hc2_pos).mp hT
  let S_T : NonemptyCompacts E → ℝ :=
    fun Z ↦ ∑ j ∈ Finset.range T, setStageCost α (reachableCompacts f hf U Z j)
  have hST_cont : Continuous S_T :=
    continuous_sum_setStageCost_reachableCompacts hf U hα.continuous_α T
  have hST_X : (T : ℝ) * c ≤ S_T X := by
    have h_le : ∑ _j ∈ Finset.range T, c ≤
        ∑ j ∈ Finset.range T, setStageCost α (reachableCompacts f hf U X j) :=
      Finset.sum_le_sum (fun j _ ↦
        setStageCost_reachableCompacts_ge_of_notMem_compactsIntersectingDOS hf U hstab hα hp hX j)
    simpa [S_T, nsmul_eq_mul] using h_le
  have h_open : IsOpen {Z : NonemptyCompacts E | (T : ℝ) * (c / 2) < S_T Z} :=
    isOpen_Ioi.preimage hST_cont
  by_cases hT0 : T = 0
  · subst hT0
    simp only [CharP.cast_eq_zero, zero_mul] at hB_lt
    exact Filter.Eventually.of_forall (fun Z ↦ by
      rw [ENNReal.ofReal_of_nonpos (le_of_lt hB_lt)]
      exact zero_le)
  · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
    have hX_mem : (T : ℝ) * (c / 2) < S_T X := by
      have hlt : (T : ℝ) * (c / 2) < (T : ℝ) * c :=
        mul_lt_mul_of_pos_left (half_lt_self hc_pos) hT_pos
      exact hlt.trans_le hST_X
    filter_upwards [h_open.mem_nhds hX_mem] with Z hZ
    have hB_le_ST : B ≤ S_T Z := le_of_lt (hB_lt.trans hZ)
    calc ENNReal.ofReal B
      _ ≤ ENNReal.ofReal (S_T Z) := ENNReal.ofReal_le_ofReal hB_le_ST
      _ = ∑ j ∈ Finset.range T,
            ENNReal.ofReal (setStageCost α (reachableCompacts f hf U Z j)) := by
          dsimp [S_T]
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ setStageCost_nonneg hα.nonneg _)]
      _ ≤ setValueV f hf U α Z := by
          rw [setValueV_def]
          exact sum_le_tsum (Finset.range T)

/-- For any $X \notin \mathcal{K}_{\mathcal{D}_{\mathcal{A}}}$,
$\lim_{Z \to X} \mathcal{V}(Z) = \infty$ in `ℝ≥0∞`. -/
theorem tendsto_setValueV_nhds_top_of_notMem_compactsIntersectingDOS {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {X : NonemptyCompacts E} (hX : X ∉ compactsIntersectingDOS f (U : Set U_sp) A) :
    Filter.Tendsto (setValueV f hf U α) (nhds X) (nhds ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro b
  filter_upwards [eventually_ofReal_le_setValueV_nhds_of_notMem_compactsIntersectingDOS
    hf U hstab hα hp hX ((b : ℝ) + 1)] with Z hZ
  have hlt : (b : ℝ≥0∞) < ENNReal.ofReal ((b : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (lt_add_one (b : ℝ))
  exact hlt.trans_le hZ

/-- **Theorem 8** (`\label{thm:DOABoundary}`, Vietoris form, lines 465–496): Let
$X \in \mathcal{K}(E)$ satisfy $X \cap \mathcal{D}_{\mathcal{A}} = \emptyset$, and let
$\{X_k\}_{k \in \mathbb{N}} \subset \mathcal{K}(E)$ converge to $X$. Then
$\lim_{k \to \infty} \mathcal{V}(X_k) = \infty$. -/
theorem tendsto_setValueV_atTop_of_disjoint {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {X : NonemptyCompacts E}
    (hX : Disjoint (X : Set E) (domainOfStabilization f (U : Set U_sp) A))
    {X_seq : ℕ → NonemptyCompacts E} (hlim : Filter.Tendsto X_seq Filter.atTop (nhds X)) :
    Filter.Tendsto (fun k ↦ setValueV f hf U α (X_seq k)) Filter.atTop (nhds ⊤) := by
  have hX_notMem : X ∉ compactsIntersectingDOS f (U : Set U_sp) A := by
    rw [mem_compactsIntersectingDOS_iff, Set.not_nonempty_iff_eq_empty,
      ← Set.disjoint_iff_inter_eq_empty]
    exact hX
  exact (tendsto_setValueV_nhds_top_of_notMem_compactsIntersectingDOS
    hf U hstab hα hp hX_notMem).comp hlim

/-- **Theorem 8** (`\label{thm:DOABoundary}`, Hausdorff distance form, lines 465–496): Let
$X \in \mathcal{K}(E)$ satisfy $X \cap \mathcal{D}_{\mathcal{A}} = \emptyset$, and let
$\mathbf{d}_{\mathrm{H}}^{\mathrm{s}}(X_k, X) \to 0$. Then
$\lim_{k \to \infty} \mathcal{V}(X_k) = \infty$. -/
theorem tendsto_setValueV_atTop_of_disjoint_hausdorffDist {E U_sp : Type*}
    [MetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    {X : NonemptyCompacts E}
    (hX : Disjoint (X : Set E) (domainOfStabilization f (U : Set U_sp) A))
    {X_seq : ℕ → NonemptyCompacts E}
    (hlim : Filter.Tendsto (fun k ↦ Metric.hausdorffDist (X_seq k : Set E) X)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ setValueV f hf U α (X_seq k)) Filter.atTop (nhds ⊤) := by
  refine tendsto_setValueV_atTop_of_disjoint hf U hstab hα hp hX ?_
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [NonemptyCompacts.dist_eq] using hlim

/-- **Corollary 1** (lines 498–500): The transformed value function $\mathcal{W}$ is continuous on
the entire space $\mathcal{K}(E)$. -/
theorem continuous_setValueW {E U_sp : Type*}
    [PseudoMetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar) :
    Continuous (setValueW f hf U α) := by
  rw [continuous_iff_continuousAt]
  intro X
  by_cases hX : X ∈ compactsIntersectingDOS f (U : Set U_sp) A
  · have hV_cont : ContinuousAt (setValueVReal f hf U α) X :=
      continuousAt_setValueVReal_of_mem_compactsIntersectingDOS hf U hstab hα hp hX
    have h_comp : ContinuousAt (fun Z ↦ 1 - Real.exp (-setValueVReal f hf U α Z)) X :=
      continuousAt_const.sub (Real.continuous_exp.continuousAt.comp hV_cont.neg)
    refine h_comp.congr (Eventually.mono
      ((isOpen_compactsIntersectingDOS hf hstab).mem_nhds hX) (fun Z hZ ↦ ?_))
    exact (setValueW_eq_one_sub_exp_of_lt_top hf U α
      (setValueV_lt_top_of_mem_compactsIntersectingDOS hf U hstab hα hp hZ)).symm
  · have hWX : setValueW f hf U α X = 1 := by
      rw [setValueW_eq_one_iff_setValueV_eq_top, ← not_lt_top_iff,
        setValueV_lt_top_iff_mem_compactsIntersectingDOS hf U hstab hα hp]
      exact hX
    rw [ContinuousAt, hWX, Metric.tendsto_nhds]
    intro ε hε
    have h_exp_lim : Filter.Tendsto (fun B : ℝ ↦ Real.exp (-B)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    have h_exp_ev : ∀ᶠ B : ℝ in Filter.atTop, Real.exp (-B) < ε :=
      h_exp_lim.eventually (gt_mem_nhds hε)
    rcases (h_exp_ev.and (Filter.eventually_gt_atTop 0)).exists with ⟨B, hB_exp, hB_pos⟩
    filter_upwards [eventually_ofReal_le_setValueV_nhds_of_notMem_compactsIntersectingDOS
      hf U hstab hα hp hX B] with Z hZ
    have hWZ_le : setValueW f hf U α Z ≤ 1 := setValueW_le_one f hf U α Z
    have hWZ_ge : 1 - Real.exp (-B) ≤ setValueW f hf U α Z := by
      by_cases hZ_top : setValueV f hf U α Z = ⊤
      · have hWZ1 : setValueW f hf U α Z = 1 := by simp [setValueW_def, hZ_top]
        rw [hWZ1]
        linarith [Real.exp_pos (-B)]
      · have hWZ_eq : setValueW f hf U α Z = 1 - Real.exp (-(setValueV f hf U α Z).toReal) := by
          simp [setValueW_def, hZ_top]
        rw [hWZ_eq]
        have hB_le : B ≤ (setValueV f hf U α Z).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal hZ_top).mp hZ
        have hexp_le : Real.exp (-(setValueV f hf U α Z).toReal) ≤ Real.exp (-B) :=
          Real.exp_le_exp.mpr (neg_le_neg hB_le)
        linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- **Corollary 1** (Hausdorff metric continuity, lines 498–500): On a metric space $E$,
$\mathcal{W}$ is globally continuous with respect to $\mathbf{d}_{\mathrm{H}}^{\mathrm{s}}$. -/
theorem continuous_setValueW_hausdorffDist {E U_sp : Type*}
    [MetricSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {A : Set E} {r M p p_bar α_low α_high : ℝ}
    {lam : ℝ → ℕ → ℝ} {α : E → ℝ}
    (hstab : IsLocallyLpStabilizable f (U : Set U_sp) A r M p lam)
    (hα : IsAdmissibleStageCost A p_bar α_low α_high α) (hp : p ≤ p_bar)
    (X : NonemptyCompacts E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Y : NonemptyCompacts E, Metric.hausdorffDist (Y : Set E) X < δ →
      |setValueW f hf U α Y - setValueW f hf U α X| < ε := by
  rcases Metric.continuousAt_iff.mp
      (continuous_setValueW hf U hstab hα hp).continuousAt ε hε with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun Y hY ↦ ?_⟩
  rw [← NonemptyCompacts.dist_eq] at hY
  simpa only [Real.dist_eq] using hδ hY

end Papers.arxiv_2604_00305
