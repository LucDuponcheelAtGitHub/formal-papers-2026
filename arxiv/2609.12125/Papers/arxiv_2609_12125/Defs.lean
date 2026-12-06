module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Curvature-Distortion Numbers of
   Graphs: Nonnegative Lin--Lu--Yau Curvature", arXiv:2609.12125,
   https://arxiv.org/abs/2609.12125. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.GraphCurvature.TreeLikeEdge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Definitions and Preliminaries for Curvature-Distortion Numbers

Core definitions and Section 2 preliminaries of Qing Xia, *Curvature-Distortion Numbers of Graphs:
Nonnegative Lin--Lu--Yau Curvature* (`arXiv:2609.12125`):

* Edge-weight multiplicative distortion `weightDistortion` in `EReal` (`+∞` when `inf = 0` or
  `sup = ∞`), general curvature-distortion numbers `generalDistortionNumber` (Definition 2.4), and
  the Lin–Lu–Yau curvature-distortion number `llyDistortion` (`DN_LLY(G)`), with `DN_LLY(K_1) = 1`.
* Admissible, normalized, and optimal edge weights (`IsAdmissibleWeight`, `IsNormalizedWeight`,
  `IsOptimalWeight`), together with scale invariance, isomorphism invariance, and compactness-based
  attainment of optimal weights on finite connected graphs (Proposition 2.5).
* Tree-like skeleton `treeLikeSkeleton` (`𝒮(G) = (V, E_tl(G))`) and pendant / non-pendant edges
  (`IsPendantEdge`, `IsNonPendantEdge`).
* The nonlinear LLY-distortion map `distortionMap` (`F_T : 𝒳_T → 𝒳_T`), complementary edge loads
  `compLoad` (`A_{u|v}(x)`), fixed points, feasible vectors, boundedness, normalization, the
  zero-curvature harmonic edge identity, the one-outgoing-edge property (Lemma 2.7), and monotone
  iteration (Lemma 2.8).

## Source correspondence

Corresponds to Sections 1–2 of the staged source paper (`arXiv:2609.12125`,
`arXiv:2609.12125`):

* `\label{eq:DN-intro}`, `\label{def:general-DN}`: `weightDistortion`, `generalDistortionNumber`,
  `llyDistortion`, `IsAdmissibleWeight`, `IsNormalizedWeight`, `IsOptimalWeight`.
* `\label{lem:scale}`: `weightedLinLuYau_smul_pos`, `edgeWeightedLinLuYau_smul_pos`.
* `\label{lem:continuity}`: `locallyLipschitzOn_lly`, `continuousOn_lly`.
* `\label{lem:tree-like-formula}`,
  `\label{eq:leaf-curvature}`: `treeLike_curvature_formula`, `treeLike_curvature_nonneg_iff`,
  `treeLike_curvature_eq_zero_iff`, `leaf_curvature_formula`.
* `\label{prop:finite-attainment}`: `exists_optimal_weight_of_finite`,
  `llyDistortion_eq_one_iff_of_finite`.
* `\label{def:distortion-map}`, `\label{eq:harmonic-edge}`:
  `compLoad`, `distortionMap`, `IsDistortionFixedPoint`, `IsDistortionFeasible`,
  `isDistortionFeasible_iff_admissible`, `harmonic_edge_eq_of_zero_curvature`.
* `\label{lem:one-outgoing}`: `one_outgoing_edge`, `not_two_strict_outgoing`,
  `not_strict_outgoing_and_tie`, `edgeWeightFun_lt_along_oriented`.
* `\label{lem:monotone-iteration}`: `monotone_iteration_converges`.

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph Topology
open scoped BigOperators Pointwise

namespace Papers.arxiv_2609_12125

/-! ### 1. Weight Distortion, Admissibility, and Curvature-Distortion Numbers -/

section DistortionDefs

variable {V W : Type*}

/-- The multiplicative distortion `Dist(w) = sup_e w_e / inf_e w_e` of a positive edge weight
`w : G.edgeSet → ℝ`, taking values in `EReal` with value `⊤` whenever `inf_e w_e ≤ 0` or `w` is
unbounded above, and `1` when `G.edgeSet` is empty. -/
noncomputable def weightDistortion (G : SimpleGraph V) (w : G.edgeSet → ℝ) : EReal :=
  @dite EReal (Nonempty G.edgeSet) (Classical.propDecidable _)
    (fun _ ↦ @dite EReal (BddAbove (Set.range w) ∧ 0 < sInf (Set.range w))
      (Classical.propDecidable _)
      (fun _ ↦ ((sSup (Set.range w) / sInf (Set.range w) : ℝ) : EReal))
      (fun _ ↦ ⊤))
    (fun _ ↦ 1)

lemma weightDistortion_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) :
    weightDistortion G w =
      @dite EReal (Nonempty G.edgeSet) (Classical.propDecidable _)
        (fun _ ↦ @dite EReal (BddAbove (Set.range w) ∧ 0 < sInf (Set.range w))
          (Classical.propDecidable _)
          (fun _ ↦ ((sSup (Set.range w) / sInf (Set.range w) : ℝ) : EReal))
          (fun _ ↦ ⊤))
        (fun _ ↦ 1) := by rfl

lemma weightDistortion_of_isEmpty {G : SimpleGraph V} (h : IsEmpty G.edgeSet)
    (w : G.edgeSet → ℝ) : weightDistortion G w = 1 := by
  simp [weightDistortion, not_nonempty_iff.2 h]

lemma weightDistortion_of_bddAbove_pos_sInf {G : SimpleGraph V} [Nonempty G.edgeSet]
    {w : G.edgeSet → ℝ} (hb : BddAbove (Set.range w)) (hinf : 0 < sInf (Set.range w)) :
    weightDistortion G w = ((sSup (Set.range w) / sInf (Set.range w) : ℝ) : EReal) := by
  simp [weightDistortion, hb, hinf, ‹Nonempty G.edgeSet›]

lemma weightDistortion_eq_top_of_not {G : SimpleGraph V} [Nonempty G.edgeSet]
    {w : G.edgeSet → ℝ} (h : ¬ (BddAbove (Set.range w) ∧ 0 < sInf (Set.range w))) :
    weightDistortion G w = ⊤ := by
  simp [weightDistortion, h, ‹Nonempty G.edgeSet›]

/-- `weightDistortion G w < ⊤` holds (when `G` has an edge) if and only if `w` is bounded above
and has strictly positive infimum. -/
theorem weightDistortion_lt_top_iff {G : SimpleGraph V} [Nonempty G.edgeSet]
    {w : G.edgeSet → ℝ} :
    weightDistortion G w < ⊤ ↔ BddAbove (Set.range w) ∧ 0 < sInf (Set.range w) := by
  by_cases h : BddAbove (Set.range w) ∧ 0 < sInf (Set.range w)
  · rw [weightDistortion_of_bddAbove_pos_sInf h.1 h.2]
    exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_lt_top _⟩
  · rw [weightDistortion_eq_top_of_not h]
    exact ⟨fun hlt ↦ (lt_irrefl _ hlt).elim, fun hh ↦ (h hh).elim⟩

/-- For a positive edge weight, `weightDistortion G w < ⊤` if and only if `w` is uniformly
bounded between two strictly positive constants. -/
theorem weightDistortion_lt_top_iff_exists_bounds {G : SimpleGraph V} [Nonempty G.edgeSet]
    {w : G.edgeSet → ℝ} :
    weightDistortion G w < ⊤ ↔ ∃ m M : ℝ, 0 < m ∧ ∀ e : G.edgeSet, m ≤ w e ∧ w e ≤ M := by
  rw [weightDistortion_lt_top_iff]
  constructor
  · rintro ⟨hb, hinf⟩
    have hbb : BddBelow (Set.range w) := by
      by_contra hnb
      rw [Real.sInf_of_not_bddBelow hnb] at hinf; exact lt_irrefl _ hinf
    exact ⟨sInf (Set.range w), sSup (Set.range w), hinf,
      fun e ↦ ⟨csInf_le hbb ⟨e, rfl⟩, le_csSup hb ⟨e, rfl⟩⟩⟩
  · rintro ⟨m, M, hm, h⟩
    refine ⟨⟨M, by rintro _ ⟨e, rfl⟩; exact (h e).2⟩,
      lt_of_lt_of_le hm (le_csInf (Set.range_nonempty w) (by rintro _ ⟨e, rfl⟩; exact (h e).1))⟩

/-- For any positive edge weight, `1 ≤ weightDistortion G w`. -/
theorem one_le_weightDistortion {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) : (1 : EReal) ≤ weightDistortion G w := by
  by_cases hne : Nonempty G.edgeSet
  · by_cases h : BddAbove (Set.range w) ∧ 0 < sInf (Set.range w)
    · rw [weightDistortion_of_bddAbove_pos_sInf h.1 h.2]
      have hbb : BddBelow (Set.range w) := ⟨0, by rintro _ ⟨e, rfl⟩; exact hw.nonneg e⟩
      have hle : sInf (Set.range w) ≤ sSup (Set.range w) :=
        csInf_le_csSup (Set.range_nonempty w) hbb h.1
      exact_mod_cast (one_le_div h.2).2 hle
    · rw [weightDistortion_eq_top_of_not h]; exact le_top
  · rw [weightDistortion_of_isEmpty (not_nonempty_iff.1 hne)]

/-- On a finite-edge graph, every positive edge weight has finite distortion equal to
`sup_e w_e / inf_e w_e`. -/
theorem weightDistortion_lt_top_of_finite {G : SimpleGraph V} [Finite G.edgeSet]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) : weightDistortion G w < ⊤ := by
  by_cases hne : Nonempty G.edgeSet
  · have := Fintype.ofFinite G.edgeSet
    have hfin : (Finset.univ : Finset G.edgeSet).Nonempty := Finset.univ_nonempty
    obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_inf' hfin w
    obtain ⟨e₁, _, he₁⟩ := Finset.exists_mem_eq_sup' hfin w
    exact weightDistortion_lt_top_iff_exists_bounds.2 ⟨w e₀, w e₁, hw.pos e₀, fun e ↦
      ⟨he₀ ▸ Finset.inf'_le w (Finset.mem_univ e), he₁ ▸ Finset.le_sup' w (Finset.mem_univ e)⟩⟩
  · rw [weightDistortion_of_isEmpty (not_nonempty_iff.1 hne)]; exact EReal.coe_lt_top 1

/-- Scale invariance of multiplicative distortion under positive rescaling `c • w`. -/
theorem weightDistortion_smul {G : SimpleGraph V} {w : G.edgeSet → ℝ} {c : ℝ} (hc : 0 < c) :
    weightDistortion G (c • w) = weightDistortion G w := by
  by_cases hne : Nonempty G.edgeSet
  · have hrange : Set.range (c • w) = c • Set.range w := by
      ext r; simp only [Set.mem_range, Pi.smul_apply, Set.mem_smul_set]
      exact ⟨fun ⟨e, he⟩ ↦ ⟨w e, ⟨e, rfl⟩, he⟩, fun ⟨_, ⟨e, rfl⟩, he⟩ ↦ ⟨e, he⟩⟩
    have hbdd_iff : BddAbove (Set.range (c • w)) ↔ BddAbove (Set.range w) := by
      constructor
      · rintro ⟨M, hM⟩; refine ⟨M / c, ?_⟩; rintro _ ⟨e, rfl⟩
        exact (le_div_iff₀' hc).2 (hM ⟨e, rfl⟩)
      · rintro ⟨M, hM⟩; refine ⟨c * M, ?_⟩; rintro _ ⟨e, rfl⟩
        exact mul_le_mul_of_nonneg_left (hM ⟨e, rfl⟩) hc.le
    have hinf_eq : sInf (Set.range (c • w)) = c * sInf (Set.range w) := by
      rw [hrange, Real.sInf_smul_of_nonneg hc.le]; rfl
    have hsup_eq : sSup (Set.range (c • w)) = c * sSup (Set.range w) := by
      rw [hrange, Real.sSup_smul_of_nonneg hc.le]; rfl
    by_cases h : BddAbove (Set.range w) ∧ 0 < sInf (Set.range w)
    · have hc' : BddAbove (Set.range (c • w)) ∧ 0 < sInf (Set.range (c • w)) :=
        ⟨hbdd_iff.2 h.1, by rw [hinf_eq]; exact mul_pos hc h.2⟩
      rw [weightDistortion_of_bddAbove_pos_sInf hc'.1 hc'.2,
        weightDistortion_of_bddAbove_pos_sInf h.1 h.2, hsup_eq, hinf_eq,
        mul_div_mul_left _ _ hc.ne']
    · have hc' : ¬ (BddAbove (Set.range (c • w)) ∧ 0 < sInf (Set.range (c • w))) := fun hh ↦
        h ⟨hbdd_iff.1 hh.1, pos_of_mul_pos_right (hinf_eq ▸ hh.2) hc.le⟩
      rw [weightDistortion_eq_top_of_not hc', weightDistortion_eq_top_of_not h]
  · rw [weightDistortion_of_isEmpty (not_nonempty_iff.1 hne),
      weightDistortion_of_isEmpty (not_nonempty_iff.1 hne)]

/-- Isomorphism invariance of multiplicative distortion. -/
theorem weightDistortion_comp_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (w : H.edgeSet → ℝ) : weightDistortion G (w ∘ φ.mapEdgeSet) = weightDistortion H w := by
  have hrange : Set.range (w ∘ φ.mapEdgeSet) = Set.range w := by
    ext r; simp only [Set.mem_range, Function.comp_apply]
    refine ⟨fun ⟨e, he⟩ ↦ ⟨φ.mapEdgeSet e, he⟩, fun ⟨e, he⟩ ↦ ⟨φ.mapEdgeSet.symm e, ?_⟩⟩
    simpa only [Equiv.apply_symm_apply] using he
  by_cases hne : Nonempty G.edgeSet
  · have : Nonempty H.edgeSet := ⟨φ.mapEdgeSet hne.some⟩
    by_cases h : BddAbove (Set.range w) ∧ 0 < sInf (Set.range w)
    · rw [weightDistortion_of_bddAbove_pos_sInf (hrange.symm ▸ h.1) (hrange.symm ▸ h.2),
        weightDistortion_of_bddAbove_pos_sInf h.1 h.2, hrange]
    · rw [weightDistortion_eq_top_of_not (by rwa [hrange]), weightDistortion_eq_top_of_not h]
  · have hneH : ¬ Nonempty H.edgeSet := fun ⟨e⟩ ↦ hne ⟨φ.mapEdgeSet.symm e⟩
    rw [weightDistortion_of_isEmpty (not_nonempty_iff.1 hne),
      weightDistortion_of_isEmpty (not_nonempty_iff.1 hneH)]

/-- Upper bound `weightDistortion G w ≤ (M / m : ℝ)` from uniform positive bounds `m ≤ w e ≤ M`. -/
theorem weightDistortion_le_of_bounds {G : SimpleGraph V} [Nonempty G.edgeSet]
    {w : G.edgeSet → ℝ} {m M : ℝ} (hm : 0 < m) (h : ∀ e : G.edgeSet, m ≤ w e ∧ w e ≤ M) :
    weightDistortion G w ≤ ((M / m : ℝ) : EReal) := by
  have hb : BddAbove (Set.range w) := ⟨M, by rintro _ ⟨e, rfl⟩; exact (h e).2⟩
  have hinf_ge : m ≤ sInf (Set.range w) :=
    le_csInf (Set.range_nonempty w) (by rintro _ ⟨e, rfl⟩; exact (h e).1)
  have hsup_le : sSup (Set.range w) ≤ M :=
    csSup_le (Set.range_nonempty w) (by rintro _ ⟨e, rfl⟩; exact (h e).2)
  have hinf_pos : 0 < sInf (Set.range w) := lt_of_lt_of_le hm hinf_ge
  rw [weightDistortion_of_bddAbove_pos_sInf hb hinf_pos]
  exact_mod_cast div_le_div₀ (le_trans hm.le (le_trans (h (Classical.arbitrary _)).1
    (h (Classical.arbitrary _)).2)) hsup_le hm hinf_ge

/-- A finite-distortion positive edge weight `w` is *normalized* if `inf_{e ∈ E(G)} w_e = 1`
(trivially satisfied when `E(G) = ∅`). -/
def IsNormalizedWeight (G : SimpleGraph V) (w : G.edgeSet → ℝ) : Prop :=
  G.IsPosEdgeSetWeight w ∧ (Nonempty G.edgeSet → sInf (Set.range w) = 1)

lemma isNormalizedWeight_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) :
    IsNormalizedWeight G w =
      (G.IsPosEdgeSetWeight w ∧ (Nonempty G.edgeSet → sInf (Set.range w) = 1)) := by rfl

@[simp, grind =] lemma isNormalizedWeight_iff (G : SimpleGraph V) (w : G.edgeSet → ℝ) :
    IsNormalizedWeight G w ↔
      G.IsPosEdgeSetWeight w ∧ (Nonempty G.edgeSet → sInf (Set.range w) = 1) := Iff.rfl

/-- Every normalized weight satisfies `1 ≤ w e` for all edges `e`. -/
theorem IsNormalizedWeight.one_le {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : IsNormalizedWeight G w) (e : G.edgeSet) : 1 ≤ w e := by
  have hne : Nonempty G.edgeSet := ⟨e⟩
  have hbb : BddBelow (Set.range w) := ⟨0, by rintro _ ⟨f, rfl⟩; exact hw.1.nonneg f⟩
  simpa [hw.2 hne] using csInf_le hbb ⟨e, rfl⟩

/-- On a nonempty edge set, a normalized weight with finite distortion has distortion equal to
`sSup (Set.range w)`. -/
theorem weightDistortion_eq_sSup_of_normalized {G : SimpleGraph V} [Nonempty G.edgeSet]
    {w : G.edgeSet → ℝ} (hw : IsNormalizedWeight G w) (hb : BddAbove (Set.range w)) :
    weightDistortion G w = ((sSup (Set.range w) : ℝ) : EReal) := by
  have hinf : sInf (Set.range w) = 1 := hw.2 inferInstance
  rw [weightDistortion_of_bddAbove_pos_sInf hb (by rw [hinf]; exact zero_lt_one), hinf, div_one]

/-- Normalization of a positive finite-distortion weight `w` by `(sInf (Set.range w))⁻¹`. -/
theorem exists_normalized_smul {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) (hfin : weightDistortion G w < ⊤) :
    ∃ c : ℝ, 0 < c ∧ IsNormalizedWeight G (c • w) ∧
      weightDistortion G (c • w) = weightDistortion G w := by
  by_cases hne : Nonempty G.edgeSet
  · obtain ⟨_, hinf⟩ := weightDistortion_lt_top_iff.1 hfin
    refine ⟨(sInf (Set.range w))⁻¹, inv_pos.2 hinf, ⟨hw.smul (inv_pos.2 hinf), fun _ ↦ ?_⟩,
      weightDistortion_smul (inv_pos.2 hinf)⟩
    have hrange : Set.range ((sInf (Set.range w))⁻¹ • w) =
        (sInf (Set.range w))⁻¹ • Set.range w := by
      ext r; simp only [Set.mem_range, Pi.smul_apply, Set.mem_smul_set]
      exact ⟨fun ⟨e, he⟩ ↦ ⟨w e, ⟨e, rfl⟩, he⟩, fun ⟨_, ⟨e, rfl⟩, he⟩ ↦ ⟨e, he⟩⟩
    rw [hrange, Real.sInf_smul_of_nonneg (inv_nonneg.2 hinf.le), smul_eq_mul,
      inv_mul_cancel₀ hinf.ne']
  · exact ⟨1, zero_lt_one, ⟨by simpa using hw, fun h ↦ (hne h).elim⟩,
      weightDistortion_smul zero_lt_one⟩

/-- **Definition 2.4**: the general curvature-distortion number
`DN_Curv(G)` for an abstract weighted discrete curvature `curv : (G.edgeSet → ℝ) → I → ℝ` indexed
by a local index set `I`, with convention `DN_Curv(K_1) = 1` when `E(G) = ∅`. -/
noncomputable def generalDistortionNumber (G : SimpleGraph V) {I : Type*}
    (curv : (G.edgeSet → ℝ) → I → ℝ) : EReal :=
  @dite EReal (Nonempty G.edgeSet) (Classical.propDecidable _)
    (fun _ ↦ sInf {d : EReal | ∃ w : G.edgeSet → ℝ,
      G.IsPosEdgeSetWeight w ∧ (∀ ξ : I, 0 ≤ curv w ξ) ∧ weightDistortion G w = d})
    (fun _ ↦ 1)

lemma generalDistortionNumber_def (G : SimpleGraph V) {I : Type*}
    (curv : (G.edgeSet → ℝ) → I → ℝ) :
    generalDistortionNumber G curv =
      @dite EReal (Nonempty G.edgeSet) (Classical.propDecidable _)
        (fun _ ↦ sInf {d : EReal | ∃ w : G.edgeSet → ℝ,
          G.IsPosEdgeSetWeight w ∧ (∀ ξ : I, 0 ≤ curv w ξ) ∧ weightDistortion G w = d})
        (fun _ ↦ 1) := by rfl

/-- An edge weight `w : G.edgeSet → ℝ` is *admissible* if it is strictly positive and yields
nonnegative weighted Lin–Lu–Yau curvature on every edge of `G`. -/
def IsAdmissibleWeight (G : SimpleGraph V) [G.LocallyFinite] (w : G.edgeSet → ℝ) : Prop :=
  G.IsPosEdgeSetWeight w ∧ ∀ e : G.edgeSet, 0 ≤ G.edgeWeightedLinLuYau w e

lemma isAdmissibleWeight_def (G : SimpleGraph V) [G.LocallyFinite] (w : G.edgeSet → ℝ) :
    IsAdmissibleWeight G w =
      (G.IsPosEdgeSetWeight w ∧ ∀ e : G.edgeSet, 0 ≤ G.edgeWeightedLinLuYau w e) := by rfl

@[simp, grind =] lemma isAdmissibleWeight_iff (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) :
    IsAdmissibleWeight G w ↔
      G.IsPosEdgeSetWeight w ∧ ∀ e : G.edgeSet, 0 ≤ G.edgeWeightedLinLuYau w e := Iff.rfl

theorem IsAdmissibleWeight.smul {G : SimpleGraph V} [G.LocallyFinite] {w : G.edgeSet → ℝ}
    (hw : IsAdmissibleWeight G w) {c : ℝ} (hc : 0 < c) : IsAdmissibleWeight G (c • w) :=
  ⟨hw.1.smul hc, fun e ↦ by rw [G.edgeWeightedLinLuYau_smul hc.ne']; exact hw.2 e⟩

theorem isAdmissibleWeight_comp_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (w : H.edgeSet → ℝ) :
    IsAdmissibleWeight G (w ∘ φ.mapEdgeSet) ↔ IsAdmissibleWeight H w := by
  rw [isAdmissibleWeight_iff, isAdmissibleWeight_iff, φ.isPosEdgeSetWeight_iff]
  refine and_congr_right fun _ ↦ ⟨fun h e ↦ ?_, fun h e ↦ ?_⟩
  · have h1 := h (φ.mapEdgeSet.symm e)
    rwa [φ.edgeWeightedLinLuYau_eq, Equiv.apply_symm_apply] at h1
  · rw [φ.edgeWeightedLinLuYau_eq]; exact h _

/-- The **Lin–Lu–Yau curvature-distortion number** `DN_LLY(G)`, obtained
by specializing `generalDistortionNumber` to `G.edgeWeightedLinLuYau` on `G.edgeSet`. -/
noncomputable def llyDistortion (G : SimpleGraph V) [G.LocallyFinite] : EReal :=
  generalDistortionNumber G G.edgeWeightedLinLuYau

lemma llyDistortion_def (G : SimpleGraph V) [G.LocallyFinite] :
    llyDistortion G = generalDistortionNumber G G.edgeWeightedLinLuYau := by rfl

lemma llyDistortion_of_isEmpty {G : SimpleGraph V} [G.LocallyFinite] (h : IsEmpty G.edgeSet) :
    llyDistortion G = 1 := by
  simp [llyDistortion, generalDistortionNumber, not_nonempty_iff.2 h]

lemma llyDistortion_of_nonempty {G : SimpleGraph V} [G.LocallyFinite] [Nonempty G.edgeSet] :
    llyDistortion G = sInf {d : EReal | ∃ w : G.edgeSet → ℝ,
      IsAdmissibleWeight G w ∧ weightDistortion G w = d} := by
  simp only [llyDistortion, generalDistortionNumber, ‹Nonempty G.edgeSet›, ↓reduceDIte,
    isAdmissibleWeight_iff]
  congr 1; ext d; constructor
  · rintro ⟨w, h1, h2, h3⟩; exact ⟨w, ⟨h1, h2⟩, h3⟩
  · rintro ⟨w, ⟨h1, h2⟩, h3⟩; exact ⟨w, h1, h2, h3⟩

/-- Every connected locally finite graph satisfies `1 ≤ DN_LLY(G)`. -/
theorem one_le_llyDistortion (G : SimpleGraph V) [G.LocallyFinite] :
    (1 : EReal) ≤ llyDistortion G := by
  by_cases hne : Nonempty G.edgeSet
  · rw [llyDistortion_of_nonempty]
    refine le_sInf ?_; rintro _ ⟨w, hw, rfl⟩; exact one_le_weightDistortion hw.1
  · rw [llyDistortion_of_isEmpty (not_nonempty_iff.1 hne)]

/-- Any admissible weight gives an upper bound `DN_LLY(G) ≤ Dist(w)`. -/
theorem llyDistortion_le_of_admissible {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : IsAdmissibleWeight G w) :
    llyDistortion G ≤ weightDistortion G w := by
  by_cases hne : Nonempty G.edgeSet
  · rw [llyDistortion_of_nonempty]; exact sInf_le ⟨w, hw, rfl⟩
  · rw [llyDistortion_of_isEmpty (not_nonempty_iff.1 hne),
      weightDistortion_of_isEmpty (not_nonempty_iff.1 hne)]

/-- `DN_LLY(G) < ∞` if and only if `G` admits a finite-distortion admissible edge weight. -/
theorem llyDistortion_lt_top_iff {G : SimpleGraph V} [G.LocallyFinite] :
    llyDistortion G < ⊤ ↔
      ∃ w : G.edgeSet → ℝ, IsAdmissibleWeight G w ∧ weightDistortion G w < ⊤ := by
  by_cases hne : Nonempty G.edgeSet
  · rw [llyDistortion_of_nonempty, sInf_lt_iff]
    exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hlt⟩ ↦ ⟨w, hw, hlt⟩, fun ⟨w, hw, hlt⟩ ↦ ⟨_, ⟨w, hw, rfl⟩, hlt⟩⟩
  · rw [llyDistortion_of_isEmpty (not_nonempty_iff.1 hne)]
    refine ⟨fun _ ↦ ⟨fun _ ↦ 1, ⟨G.isPosEdgeSetWeight_const zero_lt_one,
      fun e ↦ (hne ⟨e⟩).elim⟩, ?_⟩, fun _ ↦ EReal.coe_lt_top 1⟩
    rw [weightDistortion_of_isEmpty (not_nonempty_iff.1 hne)]; exact EReal.coe_lt_top 1

/-- Lower bound characterization of `DN_LLY(G)`. -/
theorem le_llyDistortion_iff {G : SimpleGraph V} [G.LocallyFinite] [Nonempty G.edgeSet]
    {d : EReal} :
    d ≤ llyDistortion G ↔
      ∀ w : G.edgeSet → ℝ, IsAdmissibleWeight G w → d ≤ weightDistortion G w := by
  rw [llyDistortion_of_nonempty, le_sInf_iff]
  exact ⟨fun h w hw ↦ h _ ⟨w, hw, rfl⟩, fun h _ ⟨w, hw, hdw⟩ ↦ hdw ▸ h w hw⟩

/-- Isomorphism invariance of `DN_LLY(G)`. -/
theorem llyDistortion_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) : llyDistortion G = llyDistortion H := by
  by_cases hne : Nonempty G.edgeSet
  · have : Nonempty H.edgeSet := ⟨φ.mapEdgeSet hne.some⟩
    rw [llyDistortion_of_nonempty, llyDistortion_of_nonempty]
    congr 1; ext d; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w ∘ φ.symm.mapEdgeSet, (isAdmissibleWeight_comp_iso_iff φ.symm w).2 hw,
        weightDistortion_comp_iso φ.symm w⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w ∘ φ.mapEdgeSet, (isAdmissibleWeight_comp_iso_iff φ w).2 hw,
        weightDistortion_comp_iso φ w⟩
  · have hneH : ¬ Nonempty H.edgeSet := fun ⟨e⟩ ↦ hne ⟨φ.mapEdgeSet.symm e⟩
    rw [llyDistortion_of_isEmpty (not_nonempty_iff.1 hne),
      llyDistortion_of_isEmpty (not_nonempty_iff.1 hneH)]

/-- An admissible weight `w` is *optimal* if `weightDistortion G w = llyDistortion G`. -/
def IsOptimalWeight (G : SimpleGraph V) [G.LocallyFinite] (w : G.edgeSet → ℝ) : Prop :=
  IsAdmissibleWeight G w ∧ weightDistortion G w = llyDistortion G

lemma isOptimalWeight_def (G : SimpleGraph V) [G.LocallyFinite] (w : G.edgeSet → ℝ) :
    IsOptimalWeight G w = (IsAdmissibleWeight G w ∧ weightDistortion G w = llyDistortion G) := by
  rfl

@[simp, grind =] lemma isOptimalWeight_iff (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) :
    IsOptimalWeight G w ↔ IsAdmissibleWeight G w ∧ weightDistortion G w = llyDistortion G := Iff.rfl

theorem IsOptimalWeight.smul {G : SimpleGraph V} [G.LocallyFinite] {w : G.edgeSet → ℝ}
    (hw : IsOptimalWeight G w) {c : ℝ} (hc : 0 < c) : IsOptimalWeight G (c • w) :=
  ⟨hw.1.smul hc, (weightDistortion_smul hc).trans hw.2⟩

/-- **Lemma 2.1**: positive global rescaling preserves weighted Lin–Lu–Yau
curvature. -/
theorem weightedLinLuYau_smul_pos {G : SimpleGraph V} [G.LocallyFinite]
    {c : ℝ} (hc : 0 < c) (w : G.edgeSet → ℝ) (x y : V) :
    G.weightedLinLuYau (c • w) x y = G.weightedLinLuYau w x y :=
  G.weightedLinLuYau_smul hc.ne' w x y

/-- **Lemma 2.1 (`\label{lem:scale}`, edge form)**. -/
theorem edgeWeightedLinLuYau_smul_pos {G : SimpleGraph V} [G.LocallyFinite]
    {c : ℝ} (hc : 0 < c) (w : G.edgeSet → ℝ) (e : G.edgeSet) :
    G.edgeWeightedLinLuYau (c • w) e = G.edgeWeightedLinLuYau w e :=
  G.edgeWeightedLinLuYau_smul hc.ne' w e

/-- **Lemma 2.2**: local Lipschitz continuity of `w ↦ κ_LLY^w` on the
positive orthant of a finite-edge graph. -/
theorem locallyLipschitzOn_lly (G : SimpleGraph V) [G.LocallyFinite] [Fintype G.edgeSet] :
    LocallyLipschitzOn {w : G.edgeSet → ℝ | G.IsPosEdgeSetWeight w} G.edgeWeightedLinLuYau :=
  G.locallyLipschitzOn_edgeWeightedLinLuYau

/-- **Lemma 2.2 (`\label{lem:continuity}`, continuity form)**. -/
theorem continuousOn_lly (G : SimpleGraph V) [G.LocallyFinite] [Finite G.edgeSet] :
    ContinuousOn G.edgeWeightedLinLuYau {w : G.edgeSet → ℝ | G.IsPosEdgeSetWeight w} :=
  G.continuousOn_edgeWeightedLinLuYau

/-- **Lemma 2.3**: exact
weighted Lin–Lu–Yau curvature on an edge lying on no `3`-, `4`-, or `5`-cycle. -/
theorem treeLike_curvature_formula {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (htl : G.IsTreeLikeEdge x y) :
    G.weightedLinLuYau w x y =
      2 * G.edgeWeightFun w x y *
        ((G.edgeWeightedDegree w x)⁻¹ + (G.edgeWeightedDegree w y)⁻¹) - 2 :=
  G.weightedLinLuYau_of_isTreeLikeEdge hw htl

/-- **Lemma 2.3**: nonnegativity equivalence on a tree-like
edge. -/
theorem treeLike_curvature_nonneg_iff {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (htl : G.IsTreeLikeEdge x y) :
    0 ≤ G.weightedLinLuYau w x y ↔
      (G.edgeWeightedDegree w x - G.edgeWeightFun w x y) *
        (G.edgeWeightedDegree w y - G.edgeWeightFun w x y) ≤ (G.edgeWeightFun w x y) ^ 2 :=
  G.weightedLinLuYau_nonneg_iff_of_isTreeLikeEdge hw htl

/-- **Lemma 2.3 (equality case)**: zero curvature equivalence on a tree-like edge. -/
theorem treeLike_curvature_eq_zero_iff {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (htl : G.IsTreeLikeEdge x y) :
    G.weightedLinLuYau w x y = 0 ↔
      (G.edgeWeightedDegree w x - G.edgeWeightFun w x y) *
        (G.edgeWeightedDegree w y - G.edgeWeightFun w x y) = (G.edgeWeightFun w x y) ^ 2 :=
  G.weightedLinLuYau_eq_zero_iff_of_isTreeLikeEdge hw htl

/-- **Equation `\label{eq:leaf-curvature}`**: exact positive curvature of a pendant edge. -/
theorem leaf_curvature_formula {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V}
    (hx : G.IsLeaf x) (hxy : G.Adj x y) :
    G.weightedLinLuYau w x y = 2 * G.edgeWeightFun w x y / G.edgeWeightedDegree w y ∧
      0 < G.weightedLinLuYau w x y := by
  have hdeg : G.degree x = 1 := (G.isLeaf_iff_degree_eq_one).1 hx
  exact ⟨G.weightedLinLuYau_of_degree_eq_one hw hdeg hxy,
    G.weightedLinLuYau_pos_of_degree_eq_one hw hdeg hxy⟩

end DistortionDefs

/-! ### 2. Attainment on Finite Graphs (Proposition 2.5) -/

section FiniteAttainment

variable {V : Type*}

private lemma sInf_range_eq_inf' {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    sInf (Set.range f) = Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := α)) f
  exact IsLeast.csInf_eq ⟨⟨a₀, ha₀.symm⟩, by
    rintro _ ⟨a, rfl⟩; exact ha₀.symm ▸ Finset.inf'_le f (Finset.mem_univ a)⟩

private lemma sSup_range_eq_sup' {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    sSup (Set.range f) = Finset.univ.sup' Finset.univ_nonempty f := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := α)) f
  exact IsGreatest.csSup_eq ⟨⟨a₀, ha₀.symm⟩, by
    rintro _ ⟨a, rfl⟩; exact ha₀.symm ▸ Finset.le_sup' f (Finset.mem_univ a)⟩

/-- **Proposition 2.5**: if a finite connected graph `G` has
`DN_LLY(G) < ∞`, then `G` admits a normalized optimal weight. -/
theorem exists_optimal_weight_of_finite {G : SimpleGraph V} [Finite V] [G.LocallyFinite]
    (hfin : llyDistortion G < ⊤) :
    ∃ w : G.edgeSet → ℝ, IsNormalizedWeight G w ∧ IsOptimalWeight G w := by
  by_cases hne : Nonempty G.edgeSet
  · have := Fintype.ofFinite V
    have := Fintype.ofFinite G.edgeSet
    obtain ⟨w_raw, hw_adm, hw_fin⟩ := llyDistortion_lt_top_iff.1 hfin
    obtain ⟨c, hc, hw₀_norm, _⟩ := exists_normalized_smul hw_adm.1 hw_fin
    set w₀ : G.edgeSet → ℝ := c • w_raw
    have hw₀_adm : IsAdmissibleWeight G w₀ := hw_adm.smul hc
    set M : ℝ := Finset.univ.sup' Finset.univ_nonempty w₀
    let box : Set (G.edgeSet → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (1 : ℝ) M
    have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hbox_sub : box ⊆ {w : G.edgeSet → ℝ | G.IsPosEdgeSetWeight w} := fun w hw ↦
      (G.isPosEdgeSetWeight_iff w).2 fun e ↦
        lt_of_lt_of_le zero_lt_one (hw e (Set.mem_univ e)).1
    let minFun : (G.edgeSet → ℝ) → ℝ := fun w ↦ Finset.univ.inf' Finset.univ_nonempty w
    let maxFun : (G.edgeSet → ℝ) → ℝ := fun w ↦ Finset.univ.sup' Finset.univ_nonempty w
    have hmin_cont : Continuous minFun := by
      have hrec : ∀ (s : Finset G.edgeSet) (hs : s.Nonempty),
          Continuous (fun w : G.edgeSet → ℝ ↦ s.inf' hs w) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | cons a s ha ih =>
          intro hcs
          by_cases hs : s.Nonempty
          · have heq : (fun w : G.edgeSet → ℝ ↦ (s.cons a ha).inf' hcs w) =
                fun w ↦ min (w a) (s.inf' hs w) := funext fun w ↦ Finset.inf'_cons hs w
            rw [heq]; exact (continuous_apply a).min (ih hs)
          · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
            have heq : (fun w : G.edgeSet → ℝ ↦ (s.cons a ha).inf' hcs w) =
                fun w ↦ w a := funext fun w ↦ by subst hemp; simp
            rw [heq]; exact continuous_apply a
      exact hrec Finset.univ Finset.univ_nonempty
    have hmax_cont : Continuous maxFun := by
      have hrec : ∀ (s : Finset G.edgeSet) (hs : s.Nonempty),
          Continuous (fun w : G.edgeSet → ℝ ↦ s.sup' hs w) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | cons a s ha ih =>
          intro hcs
          by_cases hs : s.Nonempty
          · have heq : (fun w : G.edgeSet → ℝ ↦ (s.cons a ha).sup' hcs w) =
                fun w ↦ max (w a) (s.sup' hs w) := funext fun w ↦ Finset.sup'_cons hs w
            rw [heq]; exact (continuous_apply a).max (ih hs)
          · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
            have heq : (fun w : G.edgeSet → ℝ ↦ (s.cons a ha).sup' hcs w) =
                fun w ↦ w a := funext fun w ↦ by subst hemp; simp
            rw [heq]; exact continuous_apply a
      exact hrec Finset.univ Finset.univ_nonempty
    let W : Set (G.edgeSet → ℝ) :=
      box ∩ {w | minFun w = 1} ∩ {w | ∀ e : G.edgeSet, 0 ≤ G.edgeWeightedLinLuYau w e}
    have hW_sub_box : W ⊆ box := fun _ hw ↦ hw.1.1
    have hW_compact : IsCompact W := by
      have hclosed1 : IsClosed {w : G.edgeSet → ℝ | minFun w = 1} :=
        isClosed_eq hmin_cont continuous_const
      have hK1 : IsCompact (box ∩ {w | minFun w = 1}) := hbox_compact.inter_right hclosed1
      have hcurv_cont : ContinuousOn G.edgeWeightedLinLuYau (box ∩ {w | minFun w = 1}) :=
        (G.continuousOn_edgeWeightedLinLuYau).mono (Set.inter_subset_left.trans hbox_sub)
      have hnonneg_closed : IsClosed {v : G.edgeSet → ℝ | ∀ e : G.edgeSet, 0 ≤ v e} := by
        rw [show {v : G.edgeSet → ℝ | ∀ e : G.edgeSet, 0 ≤ v e} =
          ⋂ e : G.edgeSet, (fun v : G.edgeSet → ℝ ↦ v e) ⁻¹' Set.Ici 0 by ext v; simp]
        exact isClosed_iInter fun e ↦ isClosed_Ici.preimage (continuous_apply e)
      have hW_closed : IsClosed W := by
        rw [show W = (box ∩ {w | minFun w = 1}) ∩
          G.edgeWeightedLinLuYau ⁻¹' {v : G.edgeSet → ℝ | ∀ e : G.edgeSet, 0 ≤ v e} from rfl]
        exact hcurv_cont.preimage_isClosed_of_isClosed hK1.isClosed hnonneg_closed
      exact hK1.of_isClosed_subset hW_closed Set.inter_subset_left
    have hw₀_mem : w₀ ∈ W := by
      refine ⟨⟨fun e _ ↦ ⟨hw₀_norm.one_le e, Finset.le_sup' w₀ (Finset.mem_univ e)⟩, ?_⟩, hw₀_adm.2⟩
      change minFun w₀ = 1
      dsimp only [minFun]; rw [← sInf_range_eq_inf']; exact hw₀_norm.2 hne
    obtain ⟨wStar, hwStar_mem, hwStar_min⟩ :=
      hW_compact.exists_isMinOn ⟨w₀, hw₀_mem⟩ hmax_cont.continuousOn
    have hwStar_pos : G.IsPosEdgeSetWeight wStar := hbox_sub (hW_sub_box hwStar_mem)
    have hwStar_norm : IsNormalizedWeight G wStar :=
      ⟨hwStar_pos, fun _ ↦ by rw [sInf_range_eq_inf']; exact hwStar_mem.1.2⟩
    have hwStar_adm : IsAdmissibleWeight G wStar := ⟨hwStar_pos, hwStar_mem.2⟩
    have hwStar_dist : weightDistortion G wStar = (maxFun wStar : EReal) := by
      rw [weightDistortion_eq_sSup_of_normalized hwStar_norm (Set.finite_range wStar).bddAbove,
        sSup_range_eq_sup']
    refine ⟨wStar, hwStar_norm, hwStar_adm,
      le_antisymm ?_ (llyDistortion_le_of_admissible hwStar_adm)⟩
    rw [le_llyDistortion_iff]; intro w hw
    by_cases hlt : weightDistortion G w < ⊤
    · obtain ⟨c', hc', hw'_norm, hw'_dist⟩ := exists_normalized_smul hw.1 hlt
      rw [← hw'_dist]
      set w' := c' • w
      have hw'_adm : IsAdmissibleWeight G w' := hw.smul hc'
      have hw'_dist_eq : weightDistortion G w' = (maxFun w' : EReal) := by
        rw [weightDistortion_eq_sSup_of_normalized hw'_norm (Set.finite_range w').bddAbove,
          sSup_range_eq_sup']
      rw [hwStar_dist, hw'_dist_eq]
      by_cases hleM : maxFun w' ≤ M
      · have hw'_mem : w' ∈ W := ⟨⟨fun e _ ↦ ⟨hw'_norm.one_le e,
            (Finset.le_sup' w' (Finset.mem_univ e)).trans hleM⟩,
            by
              change minFun w' = 1
              dsimp only [minFun]; rw [← sInf_range_eq_inf']; exact hw'_norm.2 hne⟩,
          hw'_adm.2⟩
        exact_mod_cast hwStar_min hw'_mem
      · have hle_w₀ : maxFun wStar ≤ M := hwStar_min hw₀_mem
        exact_mod_cast le_trans hle_w₀ (le_of_not_ge hleM)
    · exact le_of_le_of_eq le_top (not_lt.1 hlt |> top_unique).symm
  · refine ⟨fun _ ↦ 1, ⟨G.isPosEdgeSetWeight_const zero_lt_one, fun h ↦ (hne h).elim⟩,
      ⟨G.isPosEdgeSetWeight_const zero_lt_one, fun e ↦ (hne ⟨e⟩).elim⟩, ?_⟩
    rw [weightDistortion_of_isEmpty (not_nonempty_iff.1 hne),
      llyDistortion_of_isEmpty (not_nonempty_iff.1 hne)]

/-- On a finite graph with at least one edge, `DN_LLY(G) = 1` if and only if the unit weight has
nonnegative Lin–Lu–Yau curvature everywhere (Section 2.2 remark). -/
theorem llyDistortion_eq_one_iff_of_finite {G : SimpleGraph V} [Finite V] [G.LocallyFinite] :
    llyDistortion G = 1 ↔ ∀ e : G.edgeSet, 0 ≤ G.edgeWeightedLinLuYau (fun _ ↦ 1) e := by
  constructor
  · intro h1 e
    have hfin : llyDistortion G < ⊤ := by rw [h1]; exact EReal.coe_lt_top 1
    obtain ⟨w, hw_norm, hw_opt⟩ := exists_optimal_weight_of_finite hfin
    have : Nonempty G.edgeSet := ⟨e⟩
    have := Fintype.ofFinite G.edgeSet
    have hsup : sSup (Set.range w) = 1 := by
      have hdist := hw_opt.2
      rw [weightDistortion_eq_sSup_of_normalized hw_norm (Set.finite_range w).bddAbove, h1] at hdist
      exact_mod_cast hdist
    have hw_eq : w = fun _ ↦ 1 := funext fun f ↦ le_antisymm
      (hsup ▸ le_csSup (Set.finite_range w).bddAbove ⟨f, rfl⟩) (hw_norm.one_le f)
    exact hw_eq ▸ hw_opt.1.2 e
  · intro h
    refine le_antisymm ?_ (one_le_llyDistortion G)
    have hadm : IsAdmissibleWeight G (fun _ ↦ 1) := ⟨G.isPosEdgeSetWeight_const zero_lt_one, h⟩
    refine (llyDistortion_le_of_admissible hadm).trans_eq ?_
    by_cases hne : Nonempty G.edgeSet
    · have hrange : Set.range (fun _ : G.edgeSet ↦ (1 : ℝ)) = {1} := Set.range_const
      rw [weightDistortion_of_bddAbove_pos_sInf (by rw [hrange]; exact bddAbove_singleton)
        (by rw [hrange, csInf_singleton]; exact zero_lt_one),
        hrange, csSup_singleton, csInf_singleton, div_one]; rfl
    · exact weightDistortion_of_isEmpty (not_nonempty_iff.1 hne) _

end FiniteAttainment

/-! ### 3. Tree-Like Skeleton and Pendant / Non-Pendant Edges -/

section SkeletonAndPendant

variable {V : Type*}

/-- The **tree-like skeleton** `𝒮(G) = (V, E_tl(G))` of `G`: the spanning subgraph on `V` whose
edges are the tree-like edges of `G` (those lying on no `3`-, `4`-, or `5`-cycle). -/
def treeLikeSkeleton (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.IsTreeLikeEdge u v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.adj⟩

lemma treeLikeSkeleton_def (G : SimpleGraph V) :
    (treeLikeSkeleton G).Adj = G.IsTreeLikeEdge := by rfl

@[simp, grind =] lemma treeLikeSkeleton_adj (G : SimpleGraph V) (u v : V) :
    (treeLikeSkeleton G).Adj u v ↔ G.IsTreeLikeEdge u v := Iff.rfl

theorem treeLikeSkeleton_le (G : SimpleGraph V) : treeLikeSkeleton G ≤ G :=
  fun _ _ h ↦ ((treeLikeSkeleton_adj G _ _).1 h).adj

theorem treeLikeSkeleton_eq_self_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic) :
    treeLikeSkeleton G = G := by
  ext u v
  exact ⟨fun h ↦ ((treeLikeSkeleton_adj G u v).1 h).adj,
    fun h ↦ (treeLikeSkeleton_adj G u v).2 (G.isTreeLikeEdge_of_isAcyclic hG h)⟩

/-- If `G` has extended girth at least `6`, then `𝒮(G) = G`. -/
theorem treeLikeSkeleton_eq_self_of_six_le_egirth {G : SimpleGraph V} (hg : 6 ≤ G.egirth) :
    treeLikeSkeleton G = G := by
  ext u v
  refine ⟨fun h ↦ ((treeLikeSkeleton_adj G u v).1 h).adj, fun h ↦ ?_⟩
  rw [treeLikeSkeleton_adj, G.isTreeLikeEdge_iff]
  refine ⟨h, fun w p hp _ ↦ ?_⟩
  have hle : G.egirth ≤ p.length := hp.egirth_le_length
  exact_mod_cast le_trans hg hle

/-- An undirected edge `e : G.edgeSet` is *pendant* if at least one of its endpoints is a leaf. -/
def IsPendantEdge (G : SimpleGraph V) (e : G.edgeSet) : Prop :=
  ∃ u ∈ e.1, G.IsLeaf u

lemma isPendantEdge_def (G : SimpleGraph V) (e : G.edgeSet) :
    IsPendantEdge G e = ∃ u ∈ e.1, G.IsLeaf u := by rfl

@[simp, grind =] lemma isPendantEdge_iff (G : SimpleGraph V) (e : G.edgeSet) :
    IsPendantEdge G e ↔ ∃ u ∈ e.1, G.IsLeaf u := Iff.rfl

lemma isPendantEdge_mk_iff (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    IsPendantEdge G ⟨s(u, v), h⟩ ↔ G.IsLeaf u ∨ G.IsLeaf v := by
  simp [IsPendantEdge]

/-- An undirected edge `e : G.edgeSet` is *non-pendant* if neither endpoint is a leaf. -/
def IsNonPendantEdge (G : SimpleGraph V) (e : G.edgeSet) : Prop :=
  ¬ IsPendantEdge G e

lemma isNonPendantEdge_def (G : SimpleGraph V) (e : G.edgeSet) :
    IsNonPendantEdge G e = ¬ IsPendantEdge G e := by rfl

@[simp, grind =] lemma isNonPendantEdge_iff (G : SimpleGraph V) (e : G.edgeSet) :
    IsNonPendantEdge G e ↔ ¬ IsPendantEdge G e := Iff.rfl

lemma isNonPendantEdge_mk_iff (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    IsNonPendantEdge G ⟨s(u, v), h⟩ ↔ ¬ G.IsLeaf u ∧ ¬ G.IsLeaf v := by
  simp [IsNonPendantEdge]

end SkeletonAndPendant

/-! ### 4. Trees, Complementary Loads, and the Nonlinear LLY-Distortion Map (Sec. 2.3) -/

section TreeDistortionMap

variable {V : Type*}

/-- Complementary edge load `A_{u|v}(x) = ∑_{z ∈ N_T(u) \ {v}} x_{uz}`. -/
noncomputable def compLoad (T : SimpleGraph V) [T.LocallyFinite]
    (x : T.edgeSet → ℝ) (u v : V) : ℝ :=
  T.edgeWeightedDegree x u - T.edgeWeightFun x u v

lemma compLoad_def (T : SimpleGraph V) [T.LocallyFinite] (x : T.edgeSet → ℝ) (u v : V) :
    compLoad T x u v = T.edgeWeightedDegree x u - T.edgeWeightFun x u v := by rfl

lemma compLoad_eq_sum_erase (T : SimpleGraph V) [T.LocallyFinite] [DecidableEq V]
    (x : T.edgeSet → ℝ) {u v : V} (huv : T.Adj u v) :
    compLoad T x u v = ∑ z ∈ (T.neighborFinset u).erase v, T.edgeWeightFun x u z := by
  rw [compLoad_def, edgeWeightedDegree_def,
    ← Finset.add_sum_erase _ _ ((T.mem_neighborFinset u v).2 huv), add_sub_cancel_left]

lemma compLoad_nonneg {T : SimpleGraph V} [T.LocallyFinite] {x : T.edgeSet → ℝ}
    (hx : T.IsPosEdgeSetWeight x) {u v : V} (huv : T.Adj u v) :
    0 ≤ compLoad T x u v := by
  classical
  rw [compLoad_eq_sum_erase T x huv]
  exact Finset.sum_nonneg fun z _ ↦ T.edgeWeightFun_nonneg hx u z

lemma compLoad_mono {T : SimpleGraph V} [T.LocallyFinite] {x y : T.edgeSet → ℝ}
    (hxy : ∀ e, x e ≤ y e) {u v : V} (huv : T.Adj u v) :
    compLoad T x u v ≤ compLoad T y u v := by
  classical
  rw [compLoad_eq_sum_erase T x huv, compLoad_eq_sum_erase T y huv]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hadj := (T.mem_neighborFinset u z).1 (Finset.mem_of_mem_erase hz)
  rw [T.edgeWeightFun_of_adj x hadj, T.edgeWeightFun_of_adj y hadj]; exact hxy _

lemma compLoad_eq_zero_of_isLeaf {T : SimpleGraph V} [T.LocallyFinite] (x : T.edgeSet → ℝ)
    {u v : V} (hu : T.IsLeaf u) (huv : T.Adj u v) : compLoad T x u v = 0 := by
  classical
  rw [compLoad_eq_sum_erase T x huv]
  refine Finset.sum_eq_zero fun z hz ↦ False.elim ?_
  exact Finset.ne_of_mem_erase hz (hu.eq_of_adj ((T.mem_neighborFinset u z).1
    (Finset.mem_of_mem_erase hz)) huv)

lemma compLoad_pos_of_not_isLeaf {T : SimpleGraph V} [T.LocallyFinite] {x : T.edgeSet → ℝ}
    (hx : T.IsPosEdgeSetWeight x) {u v : V} (huv : T.Adj u v) (hnl : ¬ T.IsLeaf u) :
    0 < compLoad T x u v := by
  classical
  rw [compLoad_eq_sum_erase T x huv]
  have hne : ((T.neighborFinset u).erase v).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnl; rw [isLeaf_iff]; refine ⟨v, huv, fun z hz ↦ ?_⟩
    by_contra hzv
    have hmem : z ∈ (T.neighborFinset u).erase v :=
      Finset.mem_erase.2 ⟨hzv, (T.mem_neighborFinset u z).2 hz⟩
    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
  obtain ⟨z, hz⟩ := hne
  have hpos : 0 < T.edgeWeightFun x u z :=
    T.edgeWeightFun_pos hx ((T.mem_neighborFinset u z).1 (Finset.mem_of_mem_erase hz))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun w _ ↦ T.edgeWeightFun_nonneg hx u w) hz)

lemma one_le_compLoad_of_not_isLeaf {T : SimpleGraph V} [T.LocallyFinite] {x : T.edgeSet → ℝ}
    (hx : ∀ e, 1 ≤ x e) {u v : V} (huv : T.Adj u v) (hnl : ¬ T.IsLeaf u) :
    1 ≤ compLoad T x u v := by
  classical
  have hpos : T.IsPosEdgeSetWeight x :=
    (T.isPosEdgeSetWeight_iff x).2 fun e ↦ lt_of_lt_of_le zero_lt_one (hx e)
  rw [compLoad_eq_sum_erase T x huv]
  have hne : ((T.neighborFinset u).erase v).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnl; rw [isLeaf_iff]; refine ⟨v, huv, fun z hz ↦ ?_⟩
    by_contra hzv
    have hmem : z ∈ (T.neighborFinset u).erase v :=
      Finset.mem_erase.2 ⟨hzv, (T.mem_neighborFinset u z).2 hz⟩
    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
  obtain ⟨z, hz⟩ := hne
  have hadj := (T.mem_neighborFinset u z).1 (Finset.mem_of_mem_erase hz)
  have h1 : 1 ≤ T.edgeWeightFun x u z := by rw [T.edgeWeightFun_of_adj x hadj]; exact hx _
  exact le_trans h1 (Finset.single_le_sum (fun w _ ↦ T.edgeWeightFun_nonneg hpos u w) hz)

/-- **Definition 2.6**: the nonlinear
LLY-distortion map `(F_T x)_{uv} = max(1, √(A_{u|v}(x) A_{v|u}(x)))`. -/
noncomputable def distortionMap (T : SimpleGraph V) [T.LocallyFinite]
    (x : T.edgeSet → ℝ) (e : T.edgeSet) : ℝ :=
  Sym2.lift ⟨fun u v ↦ max 1 (Real.sqrt (compLoad T x u v * compLoad T x v u)),
    fun u v ↦ by dsimp only; rw [mul_comm]⟩ e.1

lemma distortionMap_def (T : SimpleGraph V) [T.LocallyFinite] (x : T.edgeSet → ℝ) (e : T.edgeSet) :
    distortionMap T x e =
      Sym2.lift ⟨fun u v ↦ max 1 (Real.sqrt (compLoad T x u v * compLoad T x v u)),
        fun u v ↦ by dsimp only; rw [mul_comm]⟩ e.1 := by rfl

@[simp, grind =] lemma distortionMap_mk (T : SimpleGraph V) [T.LocallyFinite]
    (x : T.edgeSet → ℝ) {u v : V} (h : T.Adj u v) :
    distortionMap T x ⟨s(u, v), h⟩ = max 1 (Real.sqrt (compLoad T x u v * compLoad T x v u)) := by
  rfl

lemma one_le_distortionMap (T : SimpleGraph V) [T.LocallyFinite]
    (x : T.edgeSet → ℝ) (e : T.edgeSet) : 1 ≤ distortionMap T x e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v => exact le_max_left _ _

lemma distortionMap_mono (T : SimpleGraph V) [T.LocallyFinite] {x y : T.edgeSet → ℝ}
    (hx : T.IsPosEdgeSetWeight x) (hxy : ∀ e, x e ≤ y e) (e : T.edgeSet) :
    distortionMap T x e ≤ distortionMap T y e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : T.Adj u v := he
    rw [distortionMap_mk T x huv, distortionMap_mk T y huv]
    refine max_le_max_left 1 (Real.sqrt_le_sqrt ?_)
    exact mul_le_mul (compLoad_mono hxy huv) (compLoad_mono hxy huv.symm)
      (compLoad_nonneg hx huv.symm) (le_trans (compLoad_nonneg hx huv) (compLoad_mono hxy huv))

lemma distortionMap_of_isPendantEdge {T : SimpleGraph V} [T.LocallyFinite]
    (x : T.edgeSet → ℝ) {e : T.edgeSet} (hp : IsPendantEdge T e) :
    distortionMap T x e = 1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : T.Adj u v := he
    rw [distortionMap_mk T x huv]
    rcases (isPendantEdge_mk_iff T huv).1 hp with hu | hv
    · rw [compLoad_eq_zero_of_isLeaf x hu huv, zero_mul, Real.sqrt_zero, max_eq_left zero_le_one]
    · rw [compLoad_eq_zero_of_isLeaf x hv huv.symm, mul_zero, Real.sqrt_zero,
        max_eq_left zero_le_one]

lemma distortionMap_of_isNonPendantEdge {T : SimpleGraph V} [T.LocallyFinite]
    {x : T.edgeSet → ℝ} (hx : ∀ e, 1 ≤ x e) {u v : V} (huv : T.Adj u v)
    (hnp : IsNonPendantEdge T ⟨s(u, v), huv⟩) :
    distortionMap T x ⟨s(u, v), huv⟩ = Real.sqrt (compLoad T x u v * compLoad T x v u) := by
  rw [distortionMap_mk T x huv]
  obtain ⟨hnu, hnv⟩ := (isNonPendantEdge_mk_iff T huv).1 hnp
  have h1 : 1 ≤ compLoad T x u v * compLoad T x v u :=
    one_le_mul_of_one_le_of_one_le (one_le_compLoad_of_not_isLeaf hx huv hnu)
      (one_le_compLoad_of_not_isLeaf hx huv.symm hnv)
  exact max_eq_right (by simpa using Real.sqrt_le_sqrt h1)

/-- A vector `x : T.edgeSet → ℝ` is a *fixed point* of `F_T` in `𝒳_T = [1, ∞)^{E(T)}`. -/
def IsDistortionFixedPoint (T : SimpleGraph V) [T.LocallyFinite] (x : T.edgeSet → ℝ) : Prop :=
  (∀ e, 1 ≤ x e) ∧ distortionMap T x = x

lemma isDistortionFixedPoint_def (T : SimpleGraph V) [T.LocallyFinite] (x : T.edgeSet → ℝ) :
    IsDistortionFixedPoint T x = ((∀ e, 1 ≤ x e) ∧ distortionMap T x = x) := by rfl

@[simp, grind =] lemma isDistortionFixedPoint_iff (T : SimpleGraph V) [T.LocallyFinite]
    (x : T.edgeSet → ℝ) :
    IsDistortionFixedPoint T x ↔ (∀ e, 1 ≤ x e) ∧ distortionMap T x = x := Iff.rfl

/-- A vector `x : T.edgeSet → ℝ` is *feasible* for `F_T` (`x ∈ 𝒳_T` and `F_T(x) ≤ x`). -/
def IsDistortionFeasible (T : SimpleGraph V) [T.LocallyFinite] (x : T.edgeSet → ℝ) : Prop :=
  (∀ e, 1 ≤ x e) ∧ ∀ e, distortionMap T x e ≤ x e

lemma isDistortionFeasible_def (T : SimpleGraph V) [T.LocallyFinite] (x : T.edgeSet → ℝ) :
    IsDistortionFeasible T x = ((∀ e, 1 ≤ x e) ∧ ∀ e, distortionMap T x e ≤ x e) := by rfl

@[simp, grind =] lemma isDistortionFeasible_iff (T : SimpleGraph V) [T.LocallyFinite]
    (x : T.edgeSet → ℝ) :
    IsDistortionFeasible T x ↔ (∀ e, 1 ≤ x e) ∧ ∀ e, distortionMap T x e ≤ x e := Iff.rfl

theorem IsDistortionFixedPoint.feasible {T : SimpleGraph V} [T.LocallyFinite]
    {x : T.edgeSet → ℝ} (hx : IsDistortionFixedPoint T x) : IsDistortionFeasible T x :=
  ⟨hx.1, fun e ↦ by rw [hx.2]⟩

/-- **Equation `\label{eq:supersolution}`**: for `x ∈ [1, ∞)^{E(T)}` on a locally finite acyclic
graph `T`, feasibility `F_T(x) ≤ x` is equivalent to admissibility `κ_LLY^x(T) ≥ 0`. -/
theorem isDistortionFeasible_iff_admissible {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsAcyclic) {x : T.edgeSet → ℝ} (hx1 : ∀ e, 1 ≤ x e) :
    IsDistortionFeasible T x ↔ IsAdmissibleWeight T x := by
  have hxpos : T.IsPosEdgeSetWeight x :=
    (T.isPosEdgeSetWeight_iff x).2 fun e ↦ lt_of_lt_of_le zero_lt_one (hx1 e)
  rw [isDistortionFeasible_iff, isAdmissibleWeight_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ ⟨hxpos, fun ⟨e, he⟩ ↦ ?_⟩, fun ⟨_, hadm⟩ ↦ ⟨hx1, fun ⟨e, he⟩ ↦ ?_⟩⟩
  · induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := he
      rw [T.edgeWeightedLinLuYau_mk x huv,
        T.weightedLinLuYau_nonneg_iff_of_isTreeLikeEdge hxpos
          (T.isTreeLikeEdge_of_isAcyclic hT huv),
        T.edgeWeightFun_of_adj x huv]
      have h1 := hle ⟨s(u, v), huv⟩
      rw [distortionMap_mk T x huv, max_le_iff] at h1
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h1.2
      rw [Real.mul_self_sqrt (mul_nonneg (compLoad_nonneg hxpos huv)
        (compLoad_nonneg hxpos huv.symm))] at hsq
      simpa [compLoad_def, T.edgeWeightFun_of_adj x huv, T.edgeWeightFun_symm x v u, sq] using hsq
  · induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := he
      rw [distortionMap_mk T x huv, max_le_iff]
      refine ⟨hx1 ⟨s(u, v), huv⟩, ?_⟩
      have hcurv := hadm ⟨s(u, v), huv⟩
      rw [T.edgeWeightedLinLuYau_mk x huv,
        T.weightedLinLuYau_nonneg_iff_of_isTreeLikeEdge hxpos
          (T.isTreeLikeEdge_of_isAcyclic hT huv),
        T.edgeWeightFun_of_adj x huv] at hcurv
      rw [Real.sqrt_le_iff]
      refine ⟨hxpos.nonneg _, ?_⟩
      simpa [compLoad_def, T.edgeWeightFun_of_adj x huv, T.edgeWeightFun_symm x v u, sq] using hcurv

/-- Every fixed point of `F_T` is admissible, assigns weight `1` to every pendant edge, and gives
zero Lin–Lu–Yau curvature on every non-pendant edge. -/
theorem IsDistortionFixedPoint.admissible_and_zero_on_nonPendant {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsAcyclic) {x : T.edgeSet → ℝ} (hx : IsDistortionFixedPoint T x) :
    IsAdmissibleWeight T x ∧
      (∀ e : T.edgeSet, IsPendantEdge T e → x e = 1) ∧
      (∀ e : T.edgeSet, IsNonPendantEdge T e → T.edgeWeightedLinLuYau x e = 0) := by
  have hxpos : T.IsPosEdgeSetWeight x :=
    (T.isPosEdgeSetWeight_iff x).2 fun e ↦ lt_of_lt_of_le zero_lt_one (hx.1 e)
  refine ⟨(isDistortionFeasible_iff_admissible hT hx.1).1 hx.feasible,
    fun e hp ↦ by rw [← congrFun hx.2 e, distortionMap_of_isPendantEdge x hp],
    fun ⟨e, he⟩ hnp ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : T.Adj u v := he
    rw [T.edgeWeightedLinLuYau_mk x huv,
      T.weightedLinLuYau_eq_zero_iff_of_isTreeLikeEdge hxpos (T.isTreeLikeEdge_of_isAcyclic hT huv)]
    have heq : x ⟨s(u, v), huv⟩ = Real.sqrt (compLoad T x u v * compLoad T x v u) := by
      rw [← congrFun hx.2 ⟨s(u, v), huv⟩, distortionMap_of_isNonPendantEdge hx.1 huv hnp]
    have hsq : (x ⟨s(u, v), huv⟩) ^ 2 = compLoad T x u v * compLoad T x v u := by
      rw [heq, Real.sq_sqrt (mul_nonneg (compLoad_nonneg hxpos huv)
        (compLoad_nonneg hxpos huv.symm))]
    simpa [compLoad_def, T.edgeWeightFun_of_adj x huv, T.edgeWeightFun_symm x v u] using hsq.symm

/-- **Equation `\label{eq:harmonic-edge}`**: if a tree-like edge `u ∼ v` has zero curvature under
a positive weight `w`, then `w_{uv} = d_u^w d_v^w / (d_u^w + d_v^w)`. -/
theorem harmonic_edge_eq_of_zero_curvature {T : SimpleGraph V} [T.LocallyFinite]
    {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w) {u v : V}
    (htl : T.IsTreeLikeEdge u v) (hzero : T.weightedLinLuYau w u v = 0) :
    T.edgeWeightFun w u v =
      T.edgeWeightedDegree w u * T.edgeWeightedDegree w v /
        (T.edgeWeightedDegree w u + T.edgeWeightedDegree w v) := by
  have hdu := T.edgeWeightedDegree_pos_of_adj hw htl.adj
  have hdv := T.edgeWeightedDegree_pos_of_adj hw htl.adj.symm
  have hsum : 0 < T.edgeWeightedDegree w u + T.edgeWeightedDegree w v := add_pos hdu hdv
  have heq := (T.weightedLinLuYau_eq_zero_iff_of_isTreeLikeEdge hw htl).1 hzero
  rw [eq_div_iff hsum.ne']; linarith

/-- **Lemma 2.7**: under a positive weight on a locally finite tree
with zero curvature on every non-pendant edge, if a non-pendant edge `u ∼ v` satisfies
`d_u^w < d_v^w`, then every other non-pendant neighbor `z` of `u` satisfies `d_z^w < d_u^w`. -/
theorem one_outgoing_edge {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsAcyclic)
    {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w)
    (hzero : ∀ e : T.edgeSet, IsNonPendantEdge T e → T.edgeWeightedLinLuYau w e = 0)
    {u v z : V} (huv : T.Adj u v) (huz : T.Adj u z) (hzv : z ≠ v)
    (hnp_uv : IsNonPendantEdge T ⟨s(u, v), huv⟩) (hnp_uz : IsNonPendantEdge T ⟨s(u, z), huz⟩)
    (hdir : T.edgeWeightedDegree w u < T.edgeWeightedDegree w v) :
    T.edgeWeightedDegree w z < T.edgeWeightedDegree w u := by
  classical
  have hdu := T.edgeWeightedDegree_pos_of_adj hw huv
  have hdv := T.edgeWeightedDegree_pos_of_adj hw huv.symm
  have hdz := T.edgeWeightedDegree_pos_of_adj hw huz.symm
  have huv_eq := harmonic_edge_eq_of_zero_curvature hw (T.isTreeLikeEdge_of_isAcyclic hT huv)
    (by simpa [T.edgeWeightedLinLuYau_mk w huv] using hzero ⟨s(u, v), huv⟩ hnp_uv)
  have huz_eq := harmonic_edge_eq_of_zero_curvature hw (T.isTreeLikeEdge_of_isAcyclic hT huz)
    (by simpa [T.edgeWeightedLinLuYau_mk w huz] using hzero ⟨s(u, z), huz⟩ hnp_uz)
  have hwuv_gt : T.edgeWeightedDegree w u / 2 < T.edgeWeightFun w u v := by
    rw [huv_eq, div_lt_div_iff₀ two_pos (add_pos hdu hdv)]; nlinarith
  have hpair_le : T.edgeWeightFun w u v + T.edgeWeightFun w u z ≤ T.edgeWeightedDegree w u := by
    rw [edgeWeightedDegree_def, ← Finset.sum_pair hzv.symm]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_)
      (fun _ _ _ ↦ T.edgeWeightFun_nonneg hw u _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h1 | h2
    · subst h1; exact (T.mem_neighborFinset u a).2 huv
    · subst h2; exact (T.mem_neighborFinset u a).2 huz
  have hwuz_lt : T.edgeWeightFun w u z < T.edgeWeightedDegree w u / 2 := by linarith
  rw [huz_eq, div_lt_div_iff₀ (add_pos hdu hdz) two_pos] at hwuz_lt
  nlinarith

/-- Consequence of Lemma 2.7: a vertex cannot have two strict outgoing non-pendant edges. -/
theorem not_two_strict_outgoing {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsAcyclic)
    {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w)
    (hzero : ∀ e : T.edgeSet, IsNonPendantEdge T e → T.edgeWeightedLinLuYau w e = 0)
    {u v₁ v₂ : V} (hv₁ : T.Adj u v₁) (hv₂ : T.Adj u v₂) (hne : v₁ ≠ v₂)
    (hnp₁ : IsNonPendantEdge T ⟨s(u, v₁), hv₁⟩) (hnp₂ : IsNonPendantEdge T ⟨s(u, v₂), hv₂⟩)
    (h₁ : T.edgeWeightedDegree w u < T.edgeWeightedDegree w v₁)
    (h₂ : T.edgeWeightedDegree w u < T.edgeWeightedDegree w v₂) : False :=
  lt_asymm h₂ (one_outgoing_edge hT hw hzero hv₁ hv₂ hne.symm hnp₁ hnp₂ h₁)

/-- Consequence of Lemma 2.7: a strict outgoing non-pendant edge and a tie non-pendant edge cannot
coexist at the same vertex. -/
theorem not_strict_outgoing_and_tie {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsAcyclic)
    {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w)
    (hzero : ∀ e : T.edgeSet, IsNonPendantEdge T e → T.edgeWeightedLinLuYau w e = 0)
    {u v z : V} (huv : T.Adj u v) (huz : T.Adj u z) (hzv : z ≠ v)
    (hnp_uv : IsNonPendantEdge T ⟨s(u, v), huv⟩) (hnp_uz : IsNonPendantEdge T ⟨s(u, z), huz⟩)
    (hdir : T.edgeWeightedDegree w u < T.edgeWeightedDegree w v)
    (htie : T.edgeWeightedDegree w u = T.edgeWeightedDegree w z) : False :=
  ne_of_lt (one_outgoing_edge hT hw hzero huv huz hzv hnp_uv hnp_uz hdir) htie.symm

/-- Along two consecutive non-pendant zero-curvature edges oriented `x → y → z`
(`d_x^w < d_y^w < d_z^w`), edge weights strictly increase: `w_{xy} < w_{yz}`. -/
theorem edgeWeightFun_lt_along_oriented {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsAcyclic)
    {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w)
    (hzero : ∀ e : T.edgeSet, IsNonPendantEdge T e → T.edgeWeightedLinLuYau w e = 0)
    {x y z : V} (hxy : T.Adj x y) (hyz : T.Adj y z)
    (hnp₁ : IsNonPendantEdge T ⟨s(x, y), hxy⟩) (hnp₂ : IsNonPendantEdge T ⟨s(y, z), hyz⟩)
    (h₁ : T.edgeWeightedDegree w x < T.edgeWeightedDegree w y)
    (h₂ : T.edgeWeightedDegree w y < T.edgeWeightedDegree w z) :
    T.edgeWeightFun w x y < T.edgeWeightFun w y z := by
  have hdx := T.edgeWeightedDegree_pos_of_adj hw hxy
  have hdy := T.edgeWeightedDegree_pos_of_adj hw hxy.symm
  have hdz := T.edgeWeightedDegree_pos_of_adj hw hyz.symm
  have heq₁ := harmonic_edge_eq_of_zero_curvature hw (T.isTreeLikeEdge_of_isAcyclic hT hxy)
    (by simpa [T.edgeWeightedLinLuYau_mk w hxy] using hzero ⟨s(x, y), hxy⟩ hnp₁)
  have heq₂ := harmonic_edge_eq_of_zero_curvature hw (T.isTreeLikeEdge_of_isAcyclic hT hyz)
    (by simpa [T.edgeWeightedLinLuYau_mk w hyz] using hzero ⟨s(y, z), hyz⟩ hnp₂)
  rw [heq₁, heq₂, div_lt_div_iff₀ (add_pos hdx hdy) (add_pos hdy hdz)]
  nlinarith [sq_pos_of_pos hdy]

/-- **Lemma 2.8**: starting from any bounded feasible vector
`y ∈ [1, ∞)^{E(T)}`, the iterates `x^{(n)} = F_T^{[n]}(y)` decrease coordinatewise to a bounded
fixed point `x^\star ≤ y` of `F_T`, preserving normalization `inf_e = 1` when `y` is normalized. -/
theorem monotone_iteration_converges {T : SimpleGraph V} [T.LocallyFinite]
    {y : T.edgeSet → ℝ} (hy_feas : IsDistortionFeasible T y) (hy_bdd : BddAbove (Set.range y)) :
    let xSeq : ℕ → T.edgeSet → ℝ := fun n ↦ (distortionMap T)^[n] y
    ∃ xStar : T.edgeSet → ℝ,
      Antitone xSeq ∧
      (∀ e : T.edgeSet, Tendsto (fun n ↦ xSeq n e) atTop (nhds (xStar e))) ∧
      IsDistortionFixedPoint T xStar ∧
      BddAbove (Set.range xStar) ∧
      (∀ e : T.edgeSet, xStar e ≤ y e) ∧
      (IsNormalizedWeight T y → IsNormalizedWeight T xStar) := by
  intro xSeq
  have hx1 : ∀ n e, 1 ≤ xSeq n e := by
    intro n; induction n with
    | zero => exact hy_feas.1
    | succ n _ =>
      intro e; simp only [xSeq, Function.iterate_succ_apply']
      exact one_le_distortionMap T _ e
  have hxpos : ∀ n, T.IsPosEdgeSetWeight (xSeq n) := fun n ↦
    (T.isPosEdgeSetWeight_iff _).2 fun e ↦ lt_of_lt_of_le zero_lt_one (hx1 n e)
  have hstep : ∀ n e, xSeq (n + 1) e ≤ xSeq n e := by
    intro n; induction n with
    | zero => exact hy_feas.2
    | succ n ih =>
      intro e
      have h1 : xSeq (n + 2) e = distortionMap T (xSeq (n + 1)) e := by
        simp [xSeq, Function.iterate_succ_apply']
      have h2 : xSeq (n + 1) e = distortionMap T (xSeq n) e := by
        simp [xSeq, Function.iterate_succ_apply']
      rw [h1, h2]
      exact distortionMap_mono T (hxpos (n + 1)) ih e
  have hanti : Antitone xSeq := antitone_nat_of_succ_le fun n e ↦ hstep n e
  let xStar : T.edgeSet → ℝ := fun e ↦ ⨅ n, xSeq n e
  have hlim : ∀ e : T.edgeSet, Tendsto (fun n ↦ xSeq n e) atTop (nhds (xStar e)) := fun e ↦
    tendsto_atTop_ciInf (fun m n hmn ↦ hanti hmn e) ⟨1, by rintro _ ⟨n, rfl⟩; exact hx1 n e⟩
  have hxStar_ge1 : ∀ e, 1 ≤ xStar e := fun e ↦
    le_ciInf fun n ↦ hx1 n e
  have hxStar_le_y : ∀ e, xStar e ≤ y e := fun e ↦
    ciInf_le ⟨1, by rintro _ ⟨n, rfl⟩; exact hx1 n e⟩ 0
  have hxStar_bdd : BddAbove (Set.range xStar) := by
    obtain ⟨M, hM⟩ := hy_bdd
    exact ⟨M, by rintro _ ⟨e, rfl⟩; exact (hxStar_le_y e).trans (hM ⟨e, rfl⟩)⟩
  have hxStar_fp : distortionMap T xStar = xStar := by
    classical
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := he
      have hlim_load (a b : V) (hab : T.Adj a b) :
          Tendsto (fun n ↦ compLoad T (xSeq n) a b) atTop (nhds (compLoad T xStar a b)) := by
        simp_rw [compLoad_eq_sum_erase T _ hab]
        have hsum : ∀ s : Finset V, (∀ z ∈ s, T.Adj a z) →
            Tendsto (fun n ↦ ∑ z ∈ s, T.edgeWeightFun (xSeq n) a z) atTop
              (nhds (∑ z ∈ s, T.edgeWeightFun xStar a z)) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert z s hz ih =>
            intro hadj
            simp_rw [Finset.sum_insert hz]
            have haz : T.Adj a z := hadj z (Finset.mem_insert_self z s)
            have h1 : Tendsto (fun n ↦ T.edgeWeightFun (xSeq n) a z) atTop
                (nhds (T.edgeWeightFun xStar a z)) := by
              simp_rw [T.edgeWeightFun_of_adj _ haz]; exact hlim ⟨s(a, z), haz⟩
            exact h1.add (ih fun w hw ↦ hadj w (Finset.mem_insert_of_mem hw))
        exact hsum _ fun z hz ↦ (T.mem_neighborFinset a z).1 (Finset.mem_of_mem_erase hz)
      have hlim_F : Tendsto (fun n ↦ distortionMap T (xSeq n) ⟨s(u, v), huv⟩) atTop
          (nhds (distortionMap T xStar ⟨s(u, v), huv⟩)) := by
        simp_rw [distortionMap_mk T _ huv]
        exact tendsto_const_nhds.max
          (((hlim_load u v huv).mul (hlim_load v u huv.symm)).sqrt)
      have hlim_succ : Tendsto (fun n ↦ xSeq (n + 1) ⟨s(u, v), huv⟩) atTop
          (nhds (xStar ⟨s(u, v), huv⟩)) :=
        (hlim ⟨s(u, v), huv⟩).comp (tendsto_add_atTop_nat 1)
      have hfun_eq : (fun n ↦ distortionMap T (xSeq n) ⟨s(u, v), huv⟩) =
          fun n ↦ xSeq (n + 1) ⟨s(u, v), huv⟩ := by
        ext n; simp [xSeq, Function.iterate_succ_apply']
      exact tendsto_nhds_unique (hfun_eq ▸ hlim_F) hlim_succ
  refine ⟨xStar, hanti, hlim, ⟨hxStar_ge1, hxStar_fp⟩, hxStar_bdd, hxStar_le_y, fun hyn ↦ ?_⟩
  refine ⟨(T.isPosEdgeSetWeight_iff _).2 fun e ↦ lt_of_lt_of_le zero_lt_one (hxStar_ge1 e),
    fun hne ↦ ?_⟩
  have hbb_x : BddBelow (Set.range xStar) := ⟨1, by rintro _ ⟨e, rfl⟩; exact hxStar_ge1 e⟩
  refine le_antisymm ?_
    (le_csInf (Set.range_nonempty xStar) (by rintro _ ⟨e, rfl⟩; exact hxStar_ge1 e))
  rw [← hyn.2 hne]
  exact le_csInf (Set.range_nonempty y) (by
    rintro _ ⟨e, rfl⟩; exact (csInf_le hbb_x ⟨e, rfl⟩).trans (hxStar_le_y e))

end TreeDistortionMap

end Papers.arxiv_2609_12125
