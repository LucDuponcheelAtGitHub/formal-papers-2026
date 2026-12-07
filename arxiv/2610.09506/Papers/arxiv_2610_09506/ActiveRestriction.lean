module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.FiniteComparison

/-!
# Active-Vertex Link Identification and Good Restriction Probability

This module formalizes the bounded-degree local Poincaré inequality, active-vertex link
identification, and the good restriction probability bound from Section 4 of `v4.tex`
(`arXiv:2610.09506`).

## Main declarations

- `Papers.arxiv_2610_09506.k0Cutoff`, `Papers.arxiv_2610_09506.degTenConst`,
  `Papers.arxiv_2610_09506.degree_ten_poincare`.
- `Papers.arxiv_2610_09506.activeVerts`, `Papers.arxiv_2610_09506.ActiveVert`,
  `Papers.arxiv_2610_09506.activeRestrEdges`, `Papers.arxiv_2610_09506.modifiedResDeg`,
  `Papers.arxiv_2610_09506.activeLinkLevelEquiv`,
  `Papers.arxiv_2610_09506.probVar_activeLink_eq`,
  `Papers.arxiv_2610_09506.dirichletEnergy_activeLink_eq`.
- `Papers.arxiv_2610_09506.IsGoodRestriction`,
  `Papers.arxiv_2610_09506.good_restriction_probability`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{eq:degree-ten-poincare}`: `degree_ten_poincare`.
  - `\label{eq:identical-links}`: `activeLinkLevelEquiv`, `probVar_activeLink_eq`,
    `dirichletEnergy_activeLink_eq`.
  - `\label{lem:good-restriction-probability}`, `\label{eq:bad-probability}`:
    `good_restriction_probability`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Degree-10 Local Poincaré Inequality -/

section DegreeTenPoincare

/-- Fixed block-size cutoff $k_0 = 10^{10}$ used in the bounded-degree local Poincaré inequality. -/
def k0Cutoff : ℕ := 10 ^ 10

lemma k0Cutoff_def : k0Cutoff = 10 ^ 10 := by
  unfold k0Cutoff; rfl

/-- Universal bounded-degree comparison constant $C_{10} = 2 C_{k_0} / k_0$. -/
noncomputable def degTenConst : ℝ :=
  2 * finiteCompConst k0Cutoff / (k0Cutoff : ℝ)

lemma degTenConst_def : degTenConst = 2 * finiteCompConst k0Cutoff / (k0Cutoff : ℝ) := by
  unfold degTenConst; rfl

theorem degTenConst_pos : 0 < degTenConst := by
  rw [degTenConst_def]
  have h1 := one_le_finiteCompConst k0Cutoff
  have hk0 : 0 < (k0Cutoff : ℝ) := by rw [k0Cutoff_def]; positivity
  exact div_pos (by linarith) hk0

/-- Local Poincaré inequality for bounded maximum degree $\Delta \le 10$:
whenever $\Delta \le 10$, $k_0 \le k \le m$, and $\sigma \in \mathcal{R}_{\mathbf{d}}(m - k)$,
$$\mathrm{Var}_{\eta \sim \pi_k^\sigma}(g(\eta)) \le
C_{10} k \, \mathcal{E}_{\mathbf{P}_2^{(\sigma)}}(g, g).$$ -/
theorem degree_ten_poincare {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d) (hΔ : maxDegree d ≤ 10)
    {k : ℕ} (hk0 : k0Cutoff ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (g : ((switchComplex d).link σ).Level k → ℝ) :
    probVar (((switchComplex d).link σ).faceProb k k) g ≤
      degTenConst * (k : ℝ) *
        dirichletEnergy (((switchComplex d).link σ).faceProb k k)
          (((switchComplex d).link σ).downUpWalk k 2) g := by
  have hk0_pos : 1 ≤ k0Cutoff := by rw [k0Cutoff_def]; norm_num
  have hk0_Δ4 : 10 ^ 6 * maxDegree d ^ 4 ≤ k0Cutoff := by
    rw [k0Cutoff_def]
    have hpow : maxDegree d ^ 4 ≤ 10 ^ 4 := Nat.pow_le_pow_left hΔ 4
    omega
  have hk0_Δ2 : 15 * maxDegree d ^ 2 < k0Cutoff := by
    rw [k0Cutoff_def]
    have hpow : maxDegree d ^ 2 ≤ 10 ^ 2 := Nat.pow_le_pow_left hΔ 2
    omega
  have h1 := higher_order_poincare hd hk0_pos hk0_Δ4 hk0 hk hσ g
  have h2 := finite_comparison hd hk0_Δ2 hk0 hk hσ g
  calc probVar (((switchComplex d).link σ).faceProb k k) g
      ≤ (2 * (k : ℝ) / (k0Cutoff : ℝ)) *
          dirichletEnergy (((switchComplex d).link σ).faceProb k k)
            (((switchComplex d).link σ).downUpWalk k k0Cutoff) g := h1
    _ ≤ (2 * (k : ℝ) / (k0Cutoff : ℝ)) *
          (finiteCompConst k0Cutoff *
            dirichletEnergy (((switchComplex d).link σ).faceProb k k)
              (((switchComplex d).link σ).downUpWalk k 2) g) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = degTenConst * (k : ℝ) *
          dirichletEnergy (((switchComplex d).link σ).faceProb k k)
            (((switchComplex d).link σ).downUpWalk k 2) g := by
        rw [degTenConst_def]; ring

end DegreeTenPoincare

/-! ### 2. Active-Vertex Restriction and Link Isomorphism -/

section ActiveVertexLink
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Set of active vertices $V_\sigma = \{v \in V : \mathrm{res}_\sigma(v) > 0\}$. -/
def activeVerts (d : V → ℕ) (σ : Finset (Sym2 V)) : Finset V :=
  univ.filter (fun v ↦ 0 < resDeg d σ v)

@[simp]
lemma mem_activeVerts_iff (d : V → ℕ) (σ : Finset (Sym2 V)) (v : V) :
    v ∈ activeVerts d σ ↔ 0 < resDeg d σ v := by
  unfold activeVerts; simp

/-- Subtype of active vertices $V_\sigma$. -/
abbrev ActiveVert (d : V → ℕ) (σ : Finset (Sym2 V)) : Type _ :=
  {v : V // v ∈ activeVerts d σ}

/-- Restriction $\widetilde{\sigma} = \sigma[V_\sigma]$ of $\sigma$ to edges with both endpoints in
$V_\sigma$, viewed on `Sym2 (ActiveVert d σ)`. -/
def activeRestrEdges (d : V → ℕ) (σ : Finset (Sym2 V)) :
    Finset (Sym2 (ActiveVert d σ)) :=
  univ.filter (fun e ↦ Sym2.map Subtype.val e ∈ σ)

@[simp]
lemma mem_activeRestrEdges_iff (d : V → ℕ) (σ : Finset (Sym2 V))
    (e : Sym2 (ActiveVert d σ)) :
    e ∈ activeRestrEdges d σ ↔ Sym2.map Subtype.val e ∈ σ := by
  unfold activeRestrEdges; simp

/-- Modified residual degree $\widetilde{d}_v = \mathrm{res}_\sigma(v) +
\mathrm{deg}_{\widetilde{\sigma}}(v)$ on $V_\sigma$. -/
def modifiedResDeg (d : V → ℕ) (σ : Finset (Sym2 V)) (u : ActiveVert d σ) : ℕ :=
  resDeg d σ u.1 + edgeSetDeg (activeRestrEdges d σ) u

lemma modifiedResDeg_def (d : V → ℕ) (σ : Finset (Sym2 V)) (u : ActiveVert d σ) :
    modifiedResDeg d σ u = resDeg d σ u.1 + edgeSetDeg (activeRestrEdges d σ) u := by
  unfold modifiedResDeg; rfl

@[simp]
theorem resDeg_modifiedResDeg (d : V → ℕ) (σ : Finset (Sym2 V)) (u : ActiveVert d σ) :
    resDeg (modifiedResDeg d σ) (activeRestrEdges d σ) u = resDeg d σ u.1 := by
  rw [resDeg_def, modifiedResDeg_def, Nat.add_sub_cancel]

/-- Pushforward of an edge set on `ActiveVert d σ` to `Sym2 V`. -/
def liftActiveSet {d : V → ℕ} {σ : Finset (Sym2 V)}
    (E : Finset (Sym2 (ActiveVert d σ))) : Finset (Sym2 V) :=
  E.image (Sym2.map Subtype.val)

/-- Pullback of an edge set on `V` to `Sym2 (ActiveVert d σ)`. -/
def restrictActiveSet (d : V → ℕ) (σ F : Finset (Sym2 V)) :
    Finset (Sym2 (ActiveVert d σ)) :=
  univ.filter (fun e ↦ Sym2.map Subtype.val e ∈ F)

omit [Fintype V] [DecidableEq V] in
private lemma map_subtype_injective {P : V → Prop} :
    Function.Injective (Sym2.map (Subtype.val : {v : V // P v} → V)) :=
  Sym2.map.injective Subtype.val_injective

@[simp]
lemma card_liftActiveSet {d : V → ℕ} {σ : Finset (Sym2 V)}
    (E : Finset (Sym2 (ActiveVert d σ))) :
    (liftActiveSet E).card = E.card :=
  card_image_of_injective E map_subtype_injective

@[simp]
lemma restrictActiveSet_liftActiveSet {d : V → ℕ} {σ : Finset (Sym2 V)}
    (E : Finset (Sym2 (ActiveVert d σ))) :
    restrictActiveSet d σ (liftActiveSet E) = E := by
  ext e
  simp only [restrictActiveSet, liftActiveSet, mem_filter, mem_univ, true_and, mem_image]
  exact ⟨fun ⟨e', he', heq⟩ ↦ map_subtype_injective heq ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩

private lemma isLooplessEdgeSet_liftActiveSet {d : V → ℕ} {σ : Finset (Sym2 V)}
    (E : Finset (Sym2 (ActiveVert d σ))) :
    IsLooplessEdgeSet (liftActiveSet E) ↔ IsLooplessEdgeSet E := by
  rw [isLooplessEdgeSet_def, isLooplessEdgeSet_def]
  simp only [liftActiveSet, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun e _ ↦ not_congr ?_
  induction e using Sym2.ind with
  | _ u w =>
    change (s(u.1, w.1) : Sym2 V).IsDiag ↔ s(u, w).IsDiag
    rw [Sym2.mk_isDiag_iff, Sym2.mk_isDiag_iff, Subtype.ext_iff]

private lemma edgeSetDeg_liftActiveSet {d : V → ℕ} {σ : Finset (Sym2 V)}
    (E : Finset (Sym2 (ActiveVert d σ))) (u : ActiveVert d σ) :
    edgeSetDeg (liftActiveSet E) u.1 = edgeSetDeg E u := by
  rw [edgeSetDeg_def, edgeSetDeg_def, liftActiveSet, filter_image]
  have hpred : ∀ e ∈ E, (u.1 ∈ Sym2.map Subtype.val e) ↔ u ∈ e := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      change u.1 ∈ (s(a.1, b.1) : Sym2 V) ↔ u ∈ s(a, b)
      rw [Sym2.mem_iff, Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff]
  have hfilt : E.filter (fun e ↦ u.1 ∈ Sym2.map Subtype.val e) = E.filter (fun e ↦ u ∈ e) :=
    filter_congr hpred
  rw [card_image_of_injective _ map_subtype_injective, hfilt]

private lemma edgeSetDeg_liftActiveSet_of_notMem {d : V → ℕ} {σ : Finset (Sym2 V)}
    (E : Finset (Sym2 (ActiveVert d σ))) {v : V} (hv : v ∉ activeVerts d σ) :
    edgeSetDeg (liftActiveSet E) v = 0 := by
  rw [edgeSetDeg_def, card_eq_zero, filter_eq_empty_iff]
  intro e he hve
  obtain ⟨e', _, rfl⟩ := mem_image.mp he
  induction e' using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact hv a.2
    · exact hv b.2

private lemma endpoints_mem_activeVerts_of_mem_link {d : V → ℕ}
    (hd : SimpleGraph.IsGraphical d) {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {F : Finset (Sym2 V)} (hF : F ∈ (switchComplex d).link σ)
    {e : Sym2 V} (he : e ∈ F) {v : V} (hve : v ∈ e) :
    v ∈ activeVerts d σ := by
  have hpure_link : ((switchComplex d).link σ).IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
      hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  obtain ⟨η, hη, hFη⟩ :=
    ((SimplicialComplex.isPureOfDim_iff _ _).mp hpure_link).2 F |>.mp hF
  obtain ⟨_, hreal_η⟩ := (mem_switchComplex_link_level_top_iff hd hk hσ η).mp hη
  have hdeg_η := (isRealizationEdgeSet_def (resDeg d σ) η ▸ hreal_η).2 v
  rw [mem_activeVerts_iff, ← hdeg_η, edgeSetDeg_def, card_pos]
  exact ⟨e, mem_filter.mpr ⟨hFη he, hve⟩⟩

lemma liftActiveSet_restrictActiveSet_of_mem_link {d : V → ℕ}
    (hd : SimpleGraph.IsGraphical d) {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {F : Finset (Sym2 V)} (hF : F ∈ (switchComplex d).link σ) :
    liftActiveSet (restrictActiveSet d σ F) = F := by
  ext e
  simp only [liftActiveSet, restrictActiveSet, mem_image, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨e', he', heq⟩ ↦ heq ▸ he', fun he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u w =>
    have hu := endpoints_mem_activeVerts_of_mem_link hd hk hσ hF he (Sym2.mem_mk_left u w)
    have hw := endpoints_mem_activeVerts_of_mem_link hd hk hσ hF he (Sym2.mem_mk_right u w)
    exact ⟨s(⟨u, hu⟩, ⟨w, hw⟩), he, rfl⟩

/-- Facet correspondence on active vertices: `E` is disjoint from $\widetilde{\sigma}$ and realizes
$\mathrm{res}_{\widetilde{\sigma}}(\widetilde{\mathbf{d}})$ iff `liftActiveSet E` is disjoint from
$\sigma$ and realizes $\mathrm{res}_\sigma(\mathbf{d})$. -/
private lemma active_completion_iff {d : V → ℕ} {σ : Finset (Sym2 V)}
    (E : Finset (Sym2 (ActiveVert d σ))) :
    (Disjoint (activeRestrEdges d σ) E ∧
      IsRealizationEdgeSet (resDeg (modifiedResDeg d σ) (activeRestrEdges d σ)) E) ↔
    (Disjoint σ (liftActiveSet E) ∧ IsRealizationEdgeSet (resDeg d σ) (liftActiveSet E)) := by
  refine and_congr ?_ ?_
  · rw [disjoint_right, disjoint_right]
    simp only [liftActiveSet, mem_image, mem_activeRestrEdges_iff, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  · rw [isRealizationEdgeSet_def, isRealizationEdgeSet_def, isLooplessEdgeSet_liftActiveSet]
    refine and_congr_right fun _ ↦ ⟨fun hdeg v ↦ ?_, fun hdeg u ↦ ?_⟩
    · by_cases hv : v ∈ activeVerts d σ
      · have h := hdeg ⟨v, hv⟩
        rwa [resDeg_modifiedResDeg, ← edgeSetDeg_liftActiveSet] at h
      · have h0 : resDeg d σ v = 0 := by
          rw [mem_activeVerts_iff] at hv; omega
        rw [edgeSetDeg_liftActiveSet_of_notMem E hv, h0]
    · rw [resDeg_modifiedResDeg, ← edgeSetDeg_liftActiveSet]
      exact hdeg u.1

/-- Graphicality, edge count, and retained-face level of the modified residual degree sequence
$\widetilde{\mathbf{d}}$ on $V_\sigma$. -/
theorem isGraphical_modifiedResDeg {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k)) :
    SimpleGraph.IsGraphical (modifiedResDeg d σ) ∧
    edgeCount (modifiedResDeg d σ) = (activeRestrEdges d σ).card + k ∧
    activeRestrEdges d σ ∈
      (switchComplex (modifiedResDeg d σ)).level (edgeCount (modifiedResDeg d σ) - k) := by
  have hpure_link : ((switchComplex d).link σ).IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
      hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  obtain ⟨η₀, hη₀⟩ := SimplicialComplex.level_nonempty_of_isPureOfDim hpure_link le_rfl
  have hη₀_L := (((switchComplex d).link σ).mem_level_iff k η₀).mp hη₀ |>.1
  have hη₀_card := (((switchComplex d).link σ).mem_level_iff k η₀).mp hη₀ |>.2
  let E₀ := restrictActiveSet d σ η₀
  have hlift_E₀ : liftActiveSet E₀ = η₀ :=
    liftActiveSet_restrictActiveSet_of_mem_link hd hk hσ hη₀_L
  have hE₀_card : E₀.card = k := by
    rw [← card_liftActiveSet E₀, hlift_E₀, hη₀_card]
  obtain ⟨hdisj_E₀, hreal_E₀⟩ := (active_completion_iff E₀).mpr
    (hlift_E₀.symm ▸ (mem_switchComplex_link_level_top_iff hd hk hσ η₀).mp hη₀)
  -- Also activeRestrEdges d σ is loopless because σ is loopless
  have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
  obtain ⟨τ₀, hτ₀, hστ₀⟩ := (mem_switchComplex_iff hd σ).mp hσX
  have hσ_loop : IsLooplessEdgeSet σ :=
    isLooplessEdgeSet_subset (isRealizationEdgeSet_def d τ₀ ▸ hτ₀).1 hστ₀
  have hact_loop : IsLooplessEdgeSet (activeRestrEdges d σ) := by
    rw [← isLooplessEdgeSet_liftActiveSet, isLooplessEdgeSet_def]
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.mp he
    exact (isLooplessEdgeSet_def σ ▸ hσ_loop) _ ((mem_activeRestrEdges_iff d σ e').mp he')
  have hreal_tot : IsRealizationEdgeSet (modifiedResDeg d σ) (activeRestrEdges d σ ∪ E₀) := by
    rw [isRealizationEdgeSet_def]
    obtain ⟨hE₀_loop, hE₀_deg⟩ := isRealizationEdgeSet_def _ E₀ ▸ hreal_E₀
    refine ⟨?_, fun u ↦ ?_⟩
    · rw [isLooplessEdgeSet_def]
      intro e he
      rcases mem_union.mp he with h1 | h2
      · exact (isLooplessEdgeSet_def _ ▸ hact_loop) e h1
      · exact (isLooplessEdgeSet_def _ ▸ hE₀_loop) e h2
    · rw [edgeSetDeg_union_of_disjoint hdisj_E₀, hE₀_deg u, resDeg_modifiedResDeg,
        modifiedResDeg_def, add_comm]
  have hd_mod : SimpleGraph.IsGraphical (modifiedResDeg d σ) :=
    (isGraphical_iff_exists_realizationEdgeSet _).mpr ⟨activeRestrEdges d σ ∪ E₀, hreal_tot⟩
  have hm_mod : edgeCount (modifiedResDeg d σ) = (activeRestrEdges d σ).card + k := by
    rw [← card_of_isRealizationEdgeSet hreal_tot, card_union_of_disjoint hdisj_E₀, hE₀_card]
  refine ⟨hd_mod, hm_mod, ?_⟩
  rw [hm_mod, Nat.add_sub_cancel]
  exact ((switchComplex (modifiedResDeg d σ)).mem_level_iff _ _).mpr
    ⟨(mem_switchComplex_iff hd_mod _).mpr ⟨_, hreal_tot, subset_union_left⟩, rfl⟩

/-- Exact link-face correspondence: for every $j \le k$,
`liftActiveSet` induces a bijection between $j$-faces of
$\mathcal{R}_{\widetilde{\mathbf{d}}}^{(\widetilde{\sigma})}$ and $j$-faces of
$\mathcal{R}_{\mathbf{d}}^{(\sigma)}$. -/
def activeLinkLevelEquiv {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (j : ℕ) :
    ((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).Level j ≃
      ((switchComplex d).link σ).Level j := by
  obtain ⟨hd_mod, hm_mod, hσ_mod⟩ := isGraphical_modifiedResDeg hd hk hσ
  have hk_mod : k ≤ edgeCount (modifiedResDeg d σ) := by omega
  have hpure_R : ((switchComplex d).link σ).IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
      hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  have hpure_L : ((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).IsPureOfDim k :=
    by
      have hp := (switchComplex (modifiedResDeg d σ)).isPureOfDim_link
        (isPureOfDim_switchComplex hd_mod) hσ_mod (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self hk_mod] at hp
  have htop_iff : ∀ E : Finset (Sym2 (ActiveVert d σ)),
      E ∈ ((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).level k ↔
        liftActiveSet E ∈ ((switchComplex d).link σ).level k := fun E ↦ by
    rw [mem_switchComplex_link_level_top_iff hd_mod hk_mod hσ_mod E,
      mem_switchComplex_link_level_top_iff hd hk hσ (liftActiveSet E)]
    exact active_completion_iff E
  have hmem_L_to_R : ∀ E : Finset (Sym2 (ActiveVert d σ)),
      E ∈ ((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).level j →
        liftActiveSet E ∈ ((switchComplex d).link σ).level j := fun E hE ↦ by
    obtain ⟨hEL, hEcard⟩ :=
      (((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).mem_level_iff j E).mp hE
    obtain ⟨E', hE', hsub⟩ :=
      ((SimplicialComplex.isPureOfDim_iff _ _).mp hpure_L).2 E |>.mp hEL
    have hlift_top := (htop_iff E').mp hE'
    have hlift_L := (((switchComplex d).link σ).mem_level_iff k _).mp hlift_top |>.1
    exact (((switchComplex d).link σ).mem_level_iff j _).mpr
      ⟨((switchComplex d).link σ).down_closed hlift_L (image_subset_image hsub),
       by rw [card_liftActiveSet, hEcard]⟩
  have hmem_R_to_L : ∀ F : Finset (Sym2 V),
      F ∈ ((switchComplex d).link σ).level j →
        restrictActiveSet d σ F ∈
          ((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).level j :=
    fun F hF ↦ by
      obtain ⟨hFR, hFcard⟩ := (((switchComplex d).link σ).mem_level_iff j F).mp hF
      obtain ⟨η, hη, hsub⟩ :=
        ((SimplicialComplex.isPureOfDim_iff _ _).mp hpure_R).2 F |>.mp hFR
      have hηR := (((switchComplex d).link σ).mem_level_iff k η).mp hη |>.1
      have hlift_η := liftActiveSet_restrictActiveSet_of_mem_link hd hk hσ hηR
      have htop_E : restrictActiveSet d σ η ∈
          ((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).level k :=
        (htop_iff _).mpr (hlift_η.symm ▸ hη)
      have hEL :=
        (((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).mem_level_iff k _).mp
          htop_E |>.1
      have hsub_r : restrictActiveSet d σ F ⊆ restrictActiveSet d σ η :=
        fun e he ↦ mem_filter.mpr ⟨mem_univ _, hsub (mem_filter.mp he).2⟩
      have hlift_F := liftActiveSet_restrictActiveSet_of_mem_link hd hk hσ hFR
      refine (((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).mem_level_iff
        j _).mpr ⟨((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).down_closed
          hEL hsub_r, ?_⟩
      rw [← card_liftActiveSet (restrictActiveSet d σ F), hlift_F, hFcard]
  exact
    { toFun := fun E ↦ ⟨liftActiveSet E.1, hmem_L_to_R E.1 E.2⟩
      invFun := fun F ↦ ⟨restrictActiveSet d σ F.1, hmem_R_to_L F.1 F.2⟩
      left_inv := fun E ↦ Subtype.ext (restrictActiveSet_liftActiveSet E.1)
      right_inv := fun F ↦ Subtype.ext (liftActiveSet_restrictActiveSet_of_mem_link hd hk hσ
        ((((switchComplex d).link σ).mem_level_iff j F.1).mp F.2).1) }

@[simp]
lemma activeLinkLevelEquiv_val {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (j : ℕ) (E : ((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).Level j) :
    (activeLinkLevelEquiv hd hk hσ j E).1 = liftActiveSet E.1 := by
  unfold activeLinkLevelEquiv; rfl

lemma card_link_level_eq_card_superset {α : Type*} [DecidableEq α]
    {Y : SimplicialComplex α} {k j : ℕ} (hj : j ≤ k)
    {R : Finset α} (hR : R ∈ Y.level (k - j)) :
    ((Y.link R).level j).card = ((Y.level k).filter (fun E ↦ R ⊆ E)).card := by
  obtain ⟨hRY, hRcard⟩ := (Y.mem_level_iff (k - j) R).mp hR
  refine card_bij (fun E' _ ↦ R ∪ E') ?_ ?_ ?_
  · intro E' hE'
    obtain ⟨hdisj, hunion, hcard⟩ := (SimplicialComplex.mem_link_level_iff hRY j E').mp hE'
    exact mem_filter.mpr ⟨(Y.mem_level_iff k _).mpr
      ⟨hunion, by rw [card_union_of_disjoint hdisj, hRcard, hcard, Nat.sub_add_cancel hj]⟩,
      subset_union_left⟩
  · intro E₁ h₁ E₂ h₂ heq
    have hd1 := ((SimplicialComplex.mem_link_level_iff hRY j E₁).mp h₁).1
    have hd2 := ((SimplicialComplex.mem_link_level_iff hRY j E₂).mp h₂).1
    rw [← union_sdiff_cancel_left hd1, heq, union_sdiff_cancel_left hd2]
  · intro E hE
    obtain ⟨hElvl, hsub⟩ := mem_filter.mp hE
    obtain ⟨hEY, hEcard⟩ := (Y.mem_level_iff k E).mp hElvl
    refine ⟨E \ R, (SimplicialComplex.mem_link_level_iff hRY j _).mpr
      ⟨disjoint_sdiff_self_right, by rwa [union_sdiff_of_subset hsub],
       by rw [card_sdiff_of_subset hsub, hEcard, hRcard, Nat.sub_sub_self hj]⟩,
      union_sdiff_of_subset hsub⟩

/-- Variance invariance under `activeLinkLevelEquiv`. -/
theorem probVar_activeLink_eq {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (g : ((switchComplex d).link σ).Level k → ℝ) :
    probVar (((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).faceProb k k)
      (g ∘ activeLinkLevelEquiv hd hk hσ k) =
      probVar (((switchComplex d).link σ).faceProb k k) g := by
  let e := activeLinkLevelEquiv hd hk hσ k
  have hcard_eq :
      (((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).level k).card =
        (((switchComplex d).link σ).level k).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr e
  have hprob : ∀ x,
      ((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).faceProb k k x =
        ((switchComplex d).link σ).faceProb k k (e x) := fun x ↦ by
    rw [SimplicialComplex.faceProb_top, SimplicialComplex.faceProb_top, hcard_eq]
  have hexp :
      probExpect (((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).faceProb k k)
        (g ∘ e) =
        probExpect (((switchComplex d).link σ).faceProb k k) g := by
    rw [probExpect_def, probExpect_def]
    exact Fintype.sum_equiv e _ _ fun x ↦ by dsimp [Function.comp]; rw [hprob x]
  rw [probVar_def, probVar_def, hexp]
  exact Fintype.sum_equiv e _ _ fun x ↦ by dsimp [Function.comp]; rw [hprob x]

/-- Dirichlet energy invariance under `activeLinkLevelEquiv`. -/
theorem dirichletEnergy_activeLink_eq {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k j : ℕ} (hj : j ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (g : ((switchComplex d).link σ).Level k → ℝ) :
    dirichletEnergy
      (((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).faceProb k k)
      (((switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)).downUpWalk k j)
      (g ∘ activeLinkLevelEquiv hd hk hσ k) =
      dirichletEnergy (((switchComplex d).link σ).faceProb k k)
        (((switchComplex d).link σ).downUpWalk k j) g := by
  revert g
  set XL := (switchComplex (modifiedResDeg d σ)).link (activeRestrEdges d σ)
  set XR := (switchComplex d).link σ
  intro g
  let ek := activeLinkLevelEquiv hd hk hσ k
  let er := activeLinkLevelEquiv hd hk hσ (k - j)
  have hcard_eq : (XL.level k).card = (XR.level k).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr ek
  have hsub_iff : ∀ {A B : Finset (Sym2 (ActiveVert d σ))},
      liftActiveSet A ⊆ liftActiveSet B ↔ A ⊆ B := fun {A B} ↦
    ⟨fun h x hx ↦ by
      obtain ⟨y, hy, heq⟩ := mem_image.mp (h (mem_image_of_mem _ hx))
      exact map_subtype_injective heq ▸ hy,
     fun h ↦ image_subset_image h⟩
  have hwalk : ∀ x y : XL.Level k,
      XL.downUpWalk k j x y = XR.downUpWalk k j (ek x) (ek y) := fun x y ↦ by
    rw [XL.downUpWalk_apply, XR.downUpWalk_apply]
    congr 1
    refine Fintype.sum_equiv er _ _ fun R ↦ ?_
    have h1 : R.1 ⊆ x.1 ↔ (er R).1 ⊆ (ek x).1 := hsub_iff.symm
    have h2 : R.1 ⊆ y.1 ↔ (er R).1 ⊆ (ek y).1 := hsub_iff.symm
    simp only [h1, h2]
    split_ifs with hsub
    · congr 1; congr 1
      rw [card_link_level_eq_card_superset hj R.2,
        card_link_level_eq_card_superset hj (er R).2]
      refine card_bij (fun E hE ↦ liftActiveSet E) ?_ ?_ ?_
      · intro E hE
        obtain ⟨hElvl, hRE⟩ := mem_filter.mp hE
        exact mem_filter.mpr ⟨(ek ⟨E, hElvl⟩).2, hsub_iff.mpr hRE⟩
      · intro E₁ _ E₂ _ heq
        rw [← restrictActiveSet_liftActiveSet E₁, heq, restrictActiveSet_liftActiveSet]
      · intro F hF
        obtain ⟨hFlvl, hRF⟩ := mem_filter.mp hF
        refine ⟨(ek.symm ⟨F, hFlvl⟩).1, mem_filter.mpr ⟨(ek.symm ⟨F, hFlvl⟩).2, ?_⟩, ?_⟩
        · rw [← hsub_iff]
          have hFk : liftActiveSet (ek.symm ⟨F, hFlvl⟩).1 = F :=
            congrArg Subtype.val (ek.apply_symm_apply ⟨F, hFlvl⟩)
          rwa [hFk]
        · exact congrArg Subtype.val (ek.apply_symm_apply ⟨F, hFlvl⟩)
    · rfl
  rw [dirichletEnergy_def, dirichletEnergy_def]
  congr 1
  refine Fintype.sum_equiv ek _ _ fun x ↦ ?_
  refine Fintype.sum_equiv ek _ _ fun y ↦ ?_
  rw [XL.faceProb_top k x, XR.faceProb_top k (ek x), hcard_eq, hwalk x y]
  rfl

end ActiveVertexLink

/-! ### 3. Good Restriction Probability -/

section GoodRestrictionProbability
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate $\rho \in \mathcal{A}$ asserting that the modified residual degrees of $\sigma \cup
\rho$ are bounded above by $10$ on all active vertices $V_{\sigma \cup \rho}$. -/
def IsGoodRestriction (d : V → ℕ) (σ ρ : Finset (Sym2 V)) : Prop :=
  ∀ u : ActiveVert d (σ ∪ ρ), modifiedResDeg d (σ ∪ ρ) u ≤ 10

lemma isGoodRestriction_def (d : V → ℕ) (σ ρ : Finset (Sym2 V)) :
    IsGoodRestriction d σ ρ =
      (∀ u : ActiveVert d (σ ∪ ρ), modifiedResDeg d (σ ∪ ρ) u ≤ 10) := by
  unfold IsGoodRestriction; rfl

instance instDecidablePredIsGoodRestriction (d : V → ℕ) (σ : Finset (Sym2 V)) :
    DecidablePred (IsGoodRestriction d σ) :=
  fun ρ ↦ by rw [isGoodRestriction_def]; infer_instance

private lemma add_one_mul_choose_eq (n k : ℕ) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  by_cases hkn : k ≤ n
  · have hpos : 0 < k.factorial * (n - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)
    rw [Nat.succ_sub_succ_eq_sub] at h2
    calc (n + 1) * Nat.choose n k * (k.factorial * (n - k).factorial)
        = (n + 1) * (Nat.choose n k * k.factorial * (n - k).factorial) := by ring
      _ = (n + 1) * n.factorial := by rw [h1]
      _ = (n + 1).factorial := (Nat.factorial_succ n).symm
      _ = Nat.choose (n + 1) (k + 1) * (k + 1).factorial * (n - k).factorial := h2.symm
      _ = Nat.choose (n + 1) (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by
          rw [Nat.factorial_succ]
      _ = Nat.choose (n + 1) (k + 1) * (k + 1) * (k.factorial * (n - k).factorial) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]
    simp

private lemma pow_mul_choose_sub_le : ∀ {r a b : ℕ}, r ≤ a → a ≤ b →
    b ^ r * Nat.choose (b - r) (a - r) ≤ a ^ r * Nat.choose b a
  | 0, a, b, _, _ => by simp
  | r + 1, a, b, hra, hab => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨a', rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0) with ⟨b', rfl⟩
    have hr_a' : r ≤ a' := by omega
    have ha'_b' : a' ≤ b' := by omega
    have ih := pow_mul_choose_sub_le hr_a' ha'_b'
    have hb'_pow_pos : 0 < b' ^ r := by
      rcases Nat.eq_zero_or_pos b' with rfl | hb'
      · have hr0 : r = 0 := by omega
        subst hr0; simp
      · positivity
    have hstep_ch := add_one_mul_choose_eq b' a'
    have hprod_le : ((b' + 1) * a') ^ r ≤ (b' * (a' + 1)) ^ r :=
      Nat.pow_le_pow_left (by nlinarith) r
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
    apply Nat.le_of_mul_le_mul_left _ hb'_pow_pos
    calc b' ^ r * ((b' + 1) ^ (r + 1) * Nat.choose (b' - r) (a' - r))
        = (b' + 1) * (b' + 1) ^ r * (b' ^ r * Nat.choose (b' - r) (a' - r)) := by
          rw [pow_succ]; ring
      _ ≤ (b' + 1) * (b' + 1) ^ r * (a' ^ r * Nat.choose b' a') :=
          Nat.mul_le_mul_left _ ih
      _ = ((b' + 1) * a') ^ r * ((b' + 1) * Nat.choose b' a') := by
          rw [mul_pow]; ring
      _ = ((b' + 1) * a') ^ r * (Nat.choose (b' + 1) (a' + 1) * (a' + 1)) := by
          rw [hstep_ch]
      _ ≤ (b' * (a' + 1)) ^ r * (Nat.choose (b' + 1) (a' + 1) * (a' + 1)) :=
          Nat.mul_le_mul_right _ hprod_le
      _ = b' ^ r * ((a' + 1) ^ (r + 1) * Nat.choose (b' + 1) (a' + 1)) := by
          rw [mul_pow, pow_succ]; ring

private lemma card_superset_powersetCard {α : Type*} [DecidableEq α]
    {S τ : Finset α} {ℓ : ℕ} (hτS : τ ⊆ S) (hτℓ : τ.card ≤ ℓ) :
    ((S.powersetCard ℓ).filter (fun ξ ↦ τ ⊆ ξ)).card =
      Nat.choose (S.card - τ.card) (ℓ - τ.card) := by
  rw [← card_sdiff_of_subset hτS, ← card_powersetCard (ℓ - τ.card) (S \ τ)]
  refine card_bij (fun ξ _ ↦ ξ \ τ) ?_ ?_ ?_
  · intro ξ hξ
    obtain ⟨hξ_pow, hτξ⟩ := mem_filter.mp hξ
    obtain ⟨hξS, hξcard⟩ := mem_powersetCard.mp hξ_pow
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hξS Subset.rfl,
      by rw [card_sdiff_of_subset hτξ, hξcard]⟩
  · intro ξ₁ h₁ ξ₂ h₂ heq
    rw [← union_sdiff_of_subset (mem_filter.mp h₁).2, heq,
      union_sdiff_of_subset (mem_filter.mp h₂).2]
  · intro ζ hζ
    obtain ⟨hζS, hζcard⟩ := mem_powersetCard.mp hζ
    have hdisj : Disjoint τ ζ := disjoint_of_subset_right hζS disjoint_sdiff_self_right
    have hunion_sub : τ ∪ ζ ⊆ S := union_subset hτS (hζS.trans sdiff_subset)
    refine ⟨τ ∪ ζ, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hunion_sub, ?_⟩, subset_union_left⟩,
      union_sdiff_cancel_left hdisj⟩
    rw [card_union_of_disjoint hdisj, hζcard, Nat.add_sub_of_le hτℓ]

private lemma bad_restriction_exists_six_near {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (η : ((switchComplex d).link σ).Level k)
    {ξ : Finset (Sym2 V)} (hξη : ξ ⊆ η.1)
    (hnot_good : ¬ IsGoodRestriction d σ (η.1 \ ξ)) :
    ∃ v ∈ activeVerts d σ,
      ∃ τ : Finset (Sym2 V), τ.card = 6 ∧ τ ⊆ ξ ∧
        ∀ e ∈ τ, e ∈ η.1 ∧
          ∃ w ∈ insert v (univ.filter (fun w ↦ s(v, w) ∈ σ ∪ η.1)), w ∈ e := by
  have hη_card : η.1.card = k := (((switchComplex d).link σ).mem_level_iff k η.1).mp η.2 |>.2
  obtain ⟨hdisj_ση, hreal_η⟩ := (mem_switchComplex_link_level_top_iff hd hk hσ η.1).mp η.2
  obtain ⟨hloop_η, hdeg_η⟩ := isRealizationEdgeSet_def (resDeg d σ) η.1 ▸ hreal_η
  have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
  have hσcard := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.2
  have htop_ση : σ ∪ η.1 ∈ (switchComplex d).level (edgeCount d) :=
    ((switchComplex d).mem_level_iff _ _).mpr
      ⟨(((switchComplex d).link σ).mem_level_iff k η.1).mp η.2 |>.1 |>
        (SimplicialComplex.mem_link_iff hσX η.1).mp |>.2,
       by rw [card_union_of_disjoint hdisj_ση, hσcard, hη_card, Nat.sub_add_cancel hk]⟩
  have hreal_tot := (mem_switchComplex_level_top_iff hd (σ ∪ η.1)).mp htop_ση
  obtain ⟨hloop_tot, hdeg_tot⟩ := isRealizationEdgeSet_def d (σ ∪ η.1) ▸ hreal_tot
  let B (v : V) : Finset V := insert v (univ.filter (fun w ↦ s(v, w) ∈ σ ∪ η.1))
  set ρ := η.1 \ ξ
  have hρη : ρ ⊆ η.1 := sdiff_subset
  have hdisj_ρξ : Disjoint ρ ξ := disjoint_sdiff_self_left
  have hunion_ρξ : ρ ∪ ξ = η.1 := sdiff_union_of_subset hξη
  have hdisj_σρ_ξ : Disjoint (σ ∪ ρ) ξ :=
    disjoint_union_left.mpr ⟨hdisj_ση.mono_right hξη, hdisj_ρξ⟩
  have hunion_tot : (σ ∪ ρ) ∪ ξ = σ ∪ η.1 := by rw [union_assoc, hunion_ρξ]
  have hres_ξ : ∀ w : V, resDeg d (σ ∪ ρ) w = edgeSetDeg ξ w := fun w ↦ by
    have htot_w := hdeg_tot w
    rw [← hunion_tot, edgeSetDeg_union_of_disjoint hdisj_σρ_ξ] at htot_w
    rw [resDeg_def]; omega
  rw [isGoodRestriction_def] at hnot_good
  push Not at hnot_good
  obtain ⟨u, hu_gt⟩ := hnot_good
  set v := u.1
  have hv_act_σρ : v ∈ activeVerts d (σ ∪ ρ) := u.2
  have hv_act_σ : v ∈ activeVerts d σ := by
    rw [mem_activeVerts_iff] at hv_act_σρ ⊢
    rw [hres_ξ v] at hv_act_σρ
    rw [← hdeg_η v]
    exact lt_of_lt_of_le hv_act_σρ (edgeSetDeg_mono hξη v)
  let H := liftActiveSet (activeRestrEdges d (σ ∪ ρ)) ∪ ξ
  have hdisj_H : Disjoint (liftActiveSet (activeRestrEdges d (σ ∪ ρ))) ξ := by
    refine disjoint_of_subset_left ?_ hdisj_σρ_ξ
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.mp he
    exact (mem_activeRestrEdges_iff d (σ ∪ ρ) e').mp he'
  have hH_sub_tot : H ⊆ σ ∪ η.1 := by
    refine union_subset ?_ (hξη.trans subset_union_right)
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.mp he
    exact (union_subset subset_union_left (hρη.trans subset_union_right))
      ((mem_activeRestrEdges_iff d (σ ∪ ρ) e').mp he')
  have hdeg_H : edgeSetDeg H v = modifiedResDeg d (σ ∪ ρ) u := by
    rw [edgeSetDeg_union_of_disjoint hdisj_H, edgeSetDeg_liftActiveSet, ← hres_ξ v,
      modifiedResDeg_def, add_comm]
  have h11 : 11 ≤ ((B v ∩ activeVerts d (σ ∪ ρ)).erase v).card := by
    have hle_H : (H.filter (fun e ↦ v ∈ e)).card ≤
        ((B v ∩ activeVerts d (σ ∪ ρ)).erase v).card := by
      have hsub_img : H.filter (fun e ↦ v ∈ e) ⊆
          ((B v ∩ activeVerts d (σ ∪ ρ)).erase v).image (fun w ↦ s(v, w)) := by
        intro e he
        obtain ⟨heH, hve⟩ := mem_filter.mp he
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
        have hvw : v ≠ w :=
          Sym2.mk_isDiag_iff.not.mp ((isLooplessEdgeSet_def _ ▸ hloop_tot) s(v, w) (hH_sub_tot heH))
        have hw_act : w ∈ activeVerts d (σ ∪ ρ) := by
          rcases mem_union.mp heH with hact_e | hξ_e
          · obtain ⟨e', _, heq⟩ := mem_image.mp hact_e
            induction e' using Sym2.ind with
            | _ a b =>
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact b.2
              · exact a.2
          · rw [mem_activeVerts_iff, hres_ξ w, edgeSetDeg_def, card_pos]
            exact ⟨s(v, w), mem_filter.mpr ⟨hξ_e, Sym2.mem_mk_right v w⟩⟩
        have hwB : w ∈ B v := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hH_sub_tot heH⟩)
        exact mem_image.mpr ⟨w, mem_erase.mpr ⟨hvw.symm, mem_inter.mpr ⟨hwB, hw_act⟩⟩, rfl⟩
      exact (card_le_card hsub_img).trans card_image_le
    rw [← edgeSetDeg_def, hdeg_H] at hle_H
    omega
  have hv_in_inter : v ∈ B v ∩ activeVerts d (σ ∪ ρ) :=
    mem_inter.mpr ⟨mem_insert_self v _, hv_act_σρ⟩
  have h12 : 12 ≤ (B v ∩ activeVerts d (σ ∪ ρ)).card := by
    have := card_erase_add_one hv_in_inter
    omega
  let ξv := ξ.filter (fun e ↦ ∃ w ∈ B v, w ∈ e)
  have hξv_loop : IsLooplessEdgeSet ξv :=
    isLooplessEdgeSet_subset hloop_η ((filter_subset _ ξ).trans hξη)
  have hw_deg1 : ∀ w ∈ B v ∩ activeVerts d (σ ∪ ρ), 1 ≤ edgeSetDeg ξv w := fun w hw ↦ by
    obtain ⟨hwB, hw_act⟩ := mem_inter.mp hw
    rw [mem_activeVerts_iff, hres_ξ w, edgeSetDeg_def, card_pos] at hw_act
    obtain ⟨e, he⟩ := hw_act
    obtain ⟨heξ, hwe⟩ := mem_filter.mp he
    exact Nat.succ_le_of_lt (by
      rw [edgeSetDeg_def, card_pos]
      exact ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heξ, w, hwB, hwe⟩, hwe⟩⟩)
  have h2_ξv : 12 ≤ 2 * ξv.card := by
    calc 12 ≤ (B v ∩ activeVerts d (σ ∪ ρ)).card := h12
      _ ≤ ∑ w ∈ B v ∩ activeVerts d (σ ∪ ρ), edgeSetDeg ξv w := by
          simpa using card_nsmul_le_sum (B v ∩ activeVerts d (σ ∪ ρ)) _ 1 hw_deg1
      _ ≤ ∑ w : V, edgeSetDeg ξv w := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * ξv.card := sum_edgeSetDeg_eq_two_mul_card hξv_loop
  obtain ⟨τ, hτ_sub, hτ_card⟩ := exists_subset_card_eq (by omega : 6 ≤ ξv.card)
  refine ⟨v, hv_act_σ, τ, hτ_card, hτ_sub.trans (filter_subset _ ξ), ?_⟩
  intro e he
  obtain ⟨heξ, hw⟩ := mem_filter.mp (hτ_sub he)
  exact ⟨hξη heξ, hw⟩

/-- Good restriction probability bound: if $k \le m$, $10^6 \Delta^4 \le \ell$, and
$\ell^2 \le k$, then for any $\sigma \in \mathcal{R}_{\mathbf{d}}(m - k)$ and any completion
$\eta \in \mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)$, at most an $\ell / (4k)$ fraction of the
$(k - \ell)$-edge subsets $\rho \subseteq \eta$ fail `IsGoodRestriction d σ ρ`. -/
theorem good_restriction_probability {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k ℓ : ℕ} (hk : k ≤ edgeCount d)
    (hℓ_low : 10 ^ 6 * maxDegree d ^ 4 ≤ ℓ) (hℓ_sq : ℓ ^ 2 ≤ k)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (η : ((switchComplex d).link σ).Level k) :
    (((η.1.powersetCard (k - ℓ)).filter (fun ρ ↦ ¬ IsGoodRestriction d σ ρ)).card : ℝ) /
      (Nat.choose k (k - ℓ) : ℝ) ≤ (ℓ : ℝ) / (4 * (k : ℝ)) := by
  have hℓ_le_k : ℓ ≤ k := by nlinarith
  have hη_card : η.1.card = k := (((switchComplex d).link σ).mem_level_iff k η.1).mp η.2 |>.2
  obtain ⟨hdisj_ση, hreal_η⟩ := (mem_switchComplex_link_level_top_iff hd hk hσ η.1).mp η.2
  obtain ⟨hloop_η, hdeg_η⟩ := isRealizationEdgeSet_def (resDeg d σ) η.1 ▸ hreal_η
  have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
  have hσcard := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.2
  have htop_ση : σ ∪ η.1 ∈ (switchComplex d).level (edgeCount d) :=
    ((switchComplex d).mem_level_iff _ _).mpr
      ⟨(((switchComplex d).link σ).mem_level_iff k η.1).mp η.2 |>.1 |>
        (SimplicialComplex.mem_link_iff hσX η.1).mp |>.2,
       by rw [card_union_of_disjoint hdisj_ση, hσcard, hη_card, Nat.sub_add_cancel hk]⟩
  have hreal_tot := (mem_switchComplex_level_top_iff hd (σ ∪ η.1)).mp htop_ση
  obtain ⟨_, hdeg_tot⟩ := isRealizationEdgeSet_def d (σ ∪ η.1) ▸ hreal_tot
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hℓ0 : ℓ = 0 := by nlinarith
    subst hℓ0
    have hη_emp : η.1 = ∅ := card_eq_zero.mp hη_card
    have hbad0 : ((η.1.powersetCard 0).filter (fun ρ ↦ ¬ IsGoodRestriction d σ ρ)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro ρ hρ hnot
      have hρ0 : ρ = ∅ := subset_empty.mp (hη_emp ▸ (mem_powersetCard.mp hρ).1)
      subst hρ0
      apply hnot
      rw [isGoodRestriction_def]
      intro u
      set v : V := u.1
      have hu : 0 < resDeg d (σ ∪ ∅) v := (mem_activeVerts_iff d (σ ∪ ∅) v).mp u.2
      rw [union_empty, ← hdeg_η v, hη_emp, edgeSetDeg_empty] at hu
      omega
    rw [hbad0]; simp
  · have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
    have hℓ_ge6 : 6 ≤ ℓ := by
      have : 1 ≤ maxDegree d ^ 4 := one_le_pow₀ hΔ
      nlinarith
    let Badρ := (η.1.powersetCard (k - ℓ)).filter (fun ρ ↦ ¬ IsGoodRestriction d σ ρ)
    let Badξ := (η.1.powersetCard ℓ).filter (fun ξ ↦ ¬ IsGoodRestriction d σ (η.1 \ ξ))
    have hBad_eq : Badρ.card = Badξ.card := by
      refine card_bij (fun ρ _ ↦ η.1 \ ρ) ?_ ?_ ?_
      · intro ρ hρ
        obtain ⟨hρ_pow, hbad⟩ := mem_filter.mp hρ
        obtain ⟨hρη, hρc⟩ := mem_powersetCard.mp hρ_pow
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
        · rw [card_sdiff_of_subset hρη, hη_card]; omega
        · rwa [Finset.sdiff_sdiff_eq_self hρη]
      · intro ρ₁ h₁ ρ₂ h₂ heq
        have hs1 := (mem_powersetCard.mp (mem_filter.mp h₁).1).1
        have hs2 := (mem_powersetCard.mp (mem_filter.mp h₂).1).1
        rw [← Finset.sdiff_sdiff_eq_self hs1, heq, Finset.sdiff_sdiff_eq_self hs2]
      · intro ξ hξ
        obtain ⟨hξ_pow, hbad⟩ := mem_filter.mp hξ
        obtain ⟨hξη, hξc⟩ := mem_powersetCard.mp hξ_pow
        refine ⟨η.1 \ ξ, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, hbad⟩,
          Finset.sdiff_sdiff_eq_self hξη⟩
        rw [card_sdiff_of_subset hξη, hη_card, hξc]
    let B (v : V) : Finset V := insert v (univ.filter (fun w ↦ s(v, w) ∈ σ ∪ η.1))
    let ηNear (v : V) : Finset (Sym2 V) := η.1.filter (fun e ↦ ∃ w ∈ B v, w ∈ e)
    have hB_card : ∀ v : V, (B v).card ≤ maxDegree d + 1 := fun v ↦ by
      have hneigh_le : (univ.filter (fun w : V ↦ s(v, w) ∈ σ ∪ η.1)).card ≤ d v := by
        rw [← hdeg_tot v, edgeSetDeg_def]
        refine card_le_card_of_injOn (fun w ↦ s(v, w))
          (fun w hw ↦ mem_filter.mpr ⟨(mem_filter.mp hw).2, Sym2.mem_mk_left v w⟩) ?_
        intro w₁ _ w₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      exact (card_insert_le v _).trans (Nat.add_le_add_right (hneigh_le.trans (le_maxDegree d v)) 1)
    have hηNear_card : ∀ v : V, (ηNear v).card ≤ 2 * maxDegree d ^ 2 := fun v ↦ by
      have hsub : ηNear v ⊆ (B v).biUnion (fun w ↦ η.1.filter (fun e ↦ w ∈ e)) := by
        intro e he
        obtain ⟨heη, w, hwB, hwe⟩ := mem_filter.mp he
        exact mem_biUnion.mpr ⟨w, hwB, mem_filter.mpr ⟨heη, hwe⟩⟩
      have hdeg_le : ∀ w ∈ B v, (η.1.filter (fun e ↦ w ∈ e)).card ≤ maxDegree d := fun w _ ↦ by
        rw [← edgeSetDeg_def, hdeg_η w]; exact resDeg_le_maxDegree d σ w
      calc (ηNear v).card
          ≤ ((B v).biUnion (fun w ↦ η.1.filter (fun e ↦ w ∈ e))).card := card_le_card hsub
        _ ≤ ∑ w ∈ B v, (η.1.filter (fun e ↦ w ∈ e)).card := card_biUnion_le
        _ ≤ (B v).card * maxDegree d := by
            simpa [smul_eq_mul] using sum_le_card_nsmul (B v) _ (maxDegree d) hdeg_le
        _ ≤ (maxDegree d + 1) * maxDegree d := Nat.mul_le_mul_right _ (hB_card v)
        _ ≤ 2 * maxDegree d ^ 2 := by nlinarith
    have hact_card : (activeVerts d σ).card ≤ 2 * k := by
      have h1 : ∀ v ∈ activeVerts d σ, 1 ≤ edgeSetDeg η.1 v := fun v hv ↦ by
        rw [hdeg_η v]; exact (mem_activeVerts_iff d σ v).mp hv
      calc (activeVerts d σ).card
          ≤ ∑ v ∈ activeVerts d σ, edgeSetDeg η.1 v := by
            simpa using card_nsmul_le_sum (activeVerts d σ) _ 1 h1
        _ ≤ ∑ v : V, edgeSetDeg η.1 v := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = 2 * k := by rw [sum_edgeSetDeg_eq_two_mul_card hloop_η, hη_card]
    have hBadξ_le :
        Badξ.card ≤
          ∑ v ∈ activeVerts d σ,
            ∑ τ ∈ (ηNear v).powersetCard 6,
              ((η.1.powersetCard ℓ).filter (fun ξ ↦ τ ⊆ ξ)).card := by
      have hsub : Badξ ⊆ (activeVerts d σ).biUnion (fun v ↦
          ((ηNear v).powersetCard 6).biUnion (fun τ ↦
            (η.1.powersetCard ℓ).filter (fun ξ ↦ τ ⊆ ξ))) := by
        intro ξ hξ
        obtain ⟨hξ_pow, hnot_good⟩ := mem_filter.mp hξ
        obtain ⟨v, hv, τ, hτ_c, hτξ, hτ_near⟩ := bad_restriction_exists_six_near hd hk hσ η
          (mem_powersetCard.mp hξ_pow).1 hnot_good
        have hτ_mem : τ ∈ (ηNear v).powersetCard 6 :=
          mem_powersetCard.mpr ⟨fun e he ↦ mem_filter.mpr (hτ_near e he), hτ_c⟩
        exact mem_biUnion.mpr ⟨v, hv, mem_biUnion.mpr
          ⟨τ, hτ_mem, mem_filter.mpr ⟨hξ_pow, hτξ⟩⟩⟩
      exact (card_le_card hsub).trans (card_biUnion_le.trans
        (sum_le_sum fun v _ ↦ card_biUnion_le))
    have hk6_Bad :
        k ^ 6 * Badξ.card ≤ 128 * k * maxDegree d ^ 12 * ℓ ^ 6 * Nat.choose k ℓ := by
      have hinner : ∀ v ∈ activeVerts d σ,
          k ^ 6 * (∑ τ ∈ (ηNear v).powersetCard 6,
            ((η.1.powersetCard ℓ).filter (fun ξ ↦ τ ⊆ ξ)).card) ≤
            64 * maxDegree d ^ 12 * ℓ ^ 6 * Nat.choose k ℓ := fun v _ ↦ by
        rw [mul_sum]
        have hterm : ∀ τ ∈ (ηNear v).powersetCard 6,
            k ^ 6 * ((η.1.powersetCard ℓ).filter (fun ξ ↦ τ ⊆ ξ)).card ≤
              ℓ ^ 6 * Nat.choose k ℓ := fun τ hτ ↦ by
          obtain ⟨hτ_sub_v, hτ_c⟩ := mem_powersetCard.mp hτ
          have hτ_sub_η : τ ⊆ η.1 := hτ_sub_v.trans (filter_subset _ _)
          rw [card_superset_powersetCard hτ_sub_η (by omega), hη_card, hτ_c]
          exact pow_mul_choose_sub_le hℓ_ge6 hℓ_le_k
        have hp6_le : ((ηNear v).powersetCard 6).card ≤ 64 * maxDegree d ^ 12 := by
          rw [card_powersetCard]
          have hch_le : Nat.choose (ηNear v).card 6 ≤ (2 * maxDegree d ^ 2) ^ 6 := by
            have h1 : Nat.choose (ηNear v).card 6 ≤ Nat.choose (2 * maxDegree d ^ 2) 6 :=
              Nat.choose_le_choose 6 (hηNear_card v)
            have h2 : Nat.choose (2 * maxDegree d ^ 2) 6 ≤ (2 * maxDegree d ^ 2) ^ 6 := by
              have hd6 := Nat.descFactorial_le_pow (2 * maxDegree d ^ 2) 6
              rw [Nat.descFactorial_eq_factorial_mul_choose] at hd6
              have hf6 : 1 ≤ Nat.factorial 6 := Nat.factorial_pos 6
              nlinarith
            exact h1.trans h2
          exact hch_le.trans_eq (by ring)
        calc ∑ τ ∈ (ηNear v).powersetCard 6,
              k ^ 6 * ((η.1.powersetCard ℓ).filter (fun ξ ↦ τ ⊆ ξ)).card
            ≤ ∑ _τ ∈ (ηNear v).powersetCard 6, (ℓ ^ 6 * Nat.choose k ℓ) := sum_le_sum hterm
          _ = ((ηNear v).powersetCard 6).card * (ℓ ^ 6 * Nat.choose k ℓ) := by
              rw [sum_const, smul_eq_mul]
          _ ≤ (64 * maxDegree d ^ 12) * (ℓ ^ 6 * Nat.choose k ℓ) :=
              Nat.mul_le_mul_right _ hp6_le
          _ = 64 * maxDegree d ^ 12 * ℓ ^ 6 * Nat.choose k ℓ := by ring
      calc k ^ 6 * Badξ.card
          ≤ k ^ 6 * ∑ v ∈ activeVerts d σ,
              ∑ τ ∈ (ηNear v).powersetCard 6,
                ((η.1.powersetCard ℓ).filter (fun ξ ↦ τ ⊆ ξ)).card :=
            Nat.mul_le_mul_left _ hBadξ_le
        _ = ∑ v ∈ activeVerts d σ,
              k ^ 6 * ∑ τ ∈ (ηNear v).powersetCard 6,
                ((η.1.powersetCard ℓ).filter (fun ξ ↦ τ ⊆ ξ)).card := mul_sum _ _ _
        _ ≤ ∑ _v ∈ activeVerts d σ, (64 * maxDegree d ^ 12 * ℓ ^ 6 * Nat.choose k ℓ) :=
            sum_le_sum hinner
        _ = (activeVerts d σ).card * (64 * maxDegree d ^ 12 * ℓ ^ 6 * Nat.choose k ℓ) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ (2 * k) * (64 * maxDegree d ^ 12 * ℓ ^ 6 * Nat.choose k ℓ) :=
            Nat.mul_le_mul_right _ hact_card
        _ = 128 * k * maxDegree d ^ 12 * ℓ ^ 6 * Nat.choose k ℓ := by ring
    have h4k_Bad : 4 * k * Badρ.card ≤ ℓ * Nat.choose k (k - ℓ) := by
      rw [hBad_eq, Nat.choose_symm hℓ_le_k]
      have hk5_pos : 0 < k ^ 5 := by positivity
      apply Nat.le_of_mul_le_mul_left _ hk5_pos
      have hℓ3 : 512 * maxDegree d ^ 12 ≤ ℓ ^ 3 := by
        have hcube := Nat.pow_le_pow_left hℓ_low 3
        calc 512 * maxDegree d ^ 12
            ≤ (10 ^ 6) ^ 3 * maxDegree d ^ 12 := Nat.mul_le_mul_right _ (by norm_num)
          _ = (10 ^ 6 * maxDegree d ^ 4) ^ 3 := by ring
          _ ≤ ℓ ^ 3 := hcube
      have hℓ8_k4 : ℓ ^ 8 ≤ k ^ 4 := by
        calc ℓ ^ 8 = (ℓ ^ 2) ^ 4 := by ring
          _ ≤ k ^ 4 := Nat.pow_le_pow_left hℓ_sq 4
      calc k ^ 5 * (4 * k * Badξ.card)
          = 4 * (k ^ 6 * Badξ.card) := by ring
        _ ≤ 4 * (128 * k * maxDegree d ^ 12 * ℓ ^ 6 * Nat.choose k ℓ) :=
            Nat.mul_le_mul_left 4 hk6_Bad
        _ = (512 * maxDegree d ^ 12) * (k * ℓ ^ 6 * Nat.choose k ℓ) := by ring
        _ ≤ ℓ ^ 3 * (k * ℓ ^ 6 * Nat.choose k ℓ) := Nat.mul_le_mul_right _ hℓ3
        _ = ℓ ^ 8 * (k * ℓ * Nat.choose k ℓ) := by ring
        _ ≤ k ^ 4 * (k * ℓ * Nat.choose k ℓ) := Nat.mul_le_mul_right _ hℓ8_k4
        _ = k ^ 5 * (ℓ * Nat.choose k ℓ) := by ring
    have hch_pos : 0 < (Nat.choose k (k - ℓ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le k ℓ))
    have h4k_pos : 0 < 4 * (k : ℝ) := by positivity
    rw [div_le_div_iff₀ hch_pos h4k_pos]
    have hreal : (4 : ℝ) * (k : ℝ) * (Badρ.card : ℝ) ≤
        (ℓ : ℝ) * (Nat.choose k (k - ℓ) : ℝ) := by exact_mod_cast h4k_Bad
    linarith

end GoodRestrictionProbability

end Papers.arxiv_2610_09506
