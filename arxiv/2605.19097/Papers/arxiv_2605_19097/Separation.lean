module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, "Some topological
   properties and bi-Lipschitz equivalence of graph-directed attractors", arXiv:2605.19097,
   https://arxiv.org/abs/2605.19097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19097.Basic
public import Mathlib.Topology.MetricSpace.Thickening

import PaperLib.Topology.JordanCurve.WhyburnSeparation
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Whyburn Separation, Cylinder Interior Disjointness, and Planar Attractor Topology

Formalization of Lemma 1.4 (`main.tex` lines 288–290), Proposition 2.1
(`main.tex` lines 301–382), and Theorem 2.1 (`main.tex` lines 383–421; see
`README.md#formalization-notes` Item 2) of Subhash Chandra, *Some topological properties and
bi-Lipschitz equivalence of graph-directed attractors* (`arXiv:2605.19097v2`).

## Main declarations

- `Papers.arxiv_2605_19097.lemma_1_3`: Whyburn's Planar Separation Theorem on
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2605_19097.disjoint_image_interior_attractor_image_attractor`,
  `Papers.arxiv_2605_19097.proposition_2_1`,
  `Papers.arxiv_2605_19097.disjoint_gdWordMap_interior_attractor_gdCell_of_ne`,
  `Papers.arxiv_2605_19097.disjoint_gdWordMap_interior_attractor_of_ne`: Proposition 2.1 and its
  word-level cylinder interior disjointness consequences.
- `Papers.arxiv_2605_19097.theorem_2_1_i`,
  `Papers.arxiv_2605_19097.isConnected_frontier_of_not_hasInteriorHole`,
  `Papers.arxiv_2605_19097.theorem_2_1_ii`,
  `Papers.arxiv_2605_19097.theorem_2_1_exists_connected_frontier`,
  `Papers.arxiv_2605_19097.theorem_2_1`: Theorem 2.1(i)–(ii).
- `Papers.arxiv_2605_19097.unitSquareGDIFS`,
  `Papers.arxiv_2605_19097.unitSquareGDIFS_witness`: concrete 2D unit-square GDIFS witness
  jointly inhabiting all hypotheses of Proposition 2.1 and Theorem 2.1.
-/

public section

open Bornology Dynamics Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_19097

/-! ### Lemma 1.3: Whyburn's Separation Theorem in `ℝ²` -/

/-- **Whyburn's planar separation theorem** on $\mathbb{R}^2$ (G. T. Whyburn, *Topological
Analysis*, Separation Theorem, p. 34): if $V_1 \subseteq \mathbb{R}^2$ is compact,
$V_2 \subseteq \mathbb{R}^2$ is closed with $V_1 \cap V_2$ totally disconnected,
$v_1 \in V_1 \setminus (V_1 \cap V_2)$, $v_2 \in V_2 \setminus (V_1 \cap V_2)$, and
$\varepsilon > 0$, then there exists a planar Jordan curve $\gamma \subseteq \mathbb{R}^2$
separating $v_1$ and $v_2$ with $\gamma \cap (V_1 \cup V_2) \subseteq V_1 \cap V_2$,
$\gamma \cap ((V_1 \setminus V_2) \cup (V_2 \setminus V_1)) = \emptyset$, and
$\gamma \subseteq \mathrm{thickening}\,\varepsilon\,V_1$. -/
theorem lemma_1_3 {V₁ V₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hV₁ : IsCompact V₁) (hV₂ : IsClosed V₂) (hinter : IsTotallyDisconnected (V₁ ∩ V₂))
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hv₁ : v₁ ∈ V₁ \ (V₁ ∩ V₂)) (hv₂ : v₂ ∈ V₂ \ (V₁ ∩ V₂))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Set (EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsJordanCurve (planarEquiv '' γ) ∧
      TauCeti.JordanSeparates (planarEquiv '' γ) (planarEquiv v₁) (planarEquiv v₂) ∧
      γ ∩ (V₁ ∪ V₂) ⊆ V₁ ∩ V₂ ∧
      Disjoint γ ((V₁ \ V₂) ∪ (V₂ \ V₁)) ∧
      γ ⊆ Metric.thickening ε V₁ := by
  let W₁ : Set ℂ := planarEquiv '' V₁; let W₂ : Set ℂ := planarEquiv '' V₂
  have hW₁_cpt : IsCompact W₁ := hV₁.image planarEquiv.continuous
  have hW₂_cl : IsClosed W₂ := planarEquiv.isClosed_image.mpr hV₂
  have hinter_td : IsTotallyDisconnected (W₁ ∩ W₂) := by
    rw [(image_inter planarEquiv.injective).symm]; intro t ht hpre x hx y hy
    have hsub : planarEquiv.symm '' t ⊆ V₁ ∩ V₂ := by
      rintro _ ⟨z, hzt, rfl⟩; obtain ⟨u, hu, rfl⟩ := ht hzt
      exact planarEquiv.symm_apply_apply u ▸ hu
    have hpre' : IsPreconnected (planarEquiv.symm '' t) :=
      hpre.image _ planarEquiv.symm.continuous.continuousOn
    have heq := hinter _ hsub hpre' ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact (planarEquiv.apply_symm_apply x).symm.trans
      ((congrArg planarEquiv heq).trans (planarEquiv.apply_symm_apply y))
  have hw₁ : planarEquiv v₁ ∈ W₁ \ W₂ :=
    ⟨mem_image_of_mem _ hv₁.1, fun ⟨u, hu₂, hu_eq⟩ ↦
      hv₁.2 ⟨hv₁.1, planarEquiv.injective hu_eq ▸ hu₂⟩⟩
  have hw₂ : planarEquiv v₂ ∈ W₂ \ W₁ :=
    ⟨mem_image_of_mem _ hv₂.1, fun ⟨u, hu₁, hu_eq⟩ ↦
      hv₂.2 ⟨planarEquiv.injective hu_eq ▸ hu₁, hv₂.1⟩⟩
  obtain ⟨γ_c, hγ_jord, hγ_sep, hγ_disj, hγ_thick⟩ :=
    PlanarSeparation.exists_isJordanCurve_separates_of_totallyDisconnected_inter
      hW₁_cpt hW₂_cl hinter_td hw₁ hw₂ hε
  let γ : Set (EuclideanSpace ℝ (Fin 2)) := planarEquiv.symm '' γ_c
  have hγ_img : planarEquiv '' γ = γ_c := planarEquiv.image_symm_image γ_c
  have hdisj : Disjoint γ ((V₁ \ V₂) ∪ (V₂ \ V₁)) := by
    rw [disjoint_left]
    rintro _ ⟨z, hzγ, rfl⟩ hmem
    refine disjoint_left.mp hγ_disj hzγ ?_
    rcases hmem with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨⟨_, h1, planarEquiv.apply_symm_apply z⟩,
        fun ⟨u, hu₂, hu⟩ ↦ h2 (planarEquiv.symm_apply_eq.mpr hu.symm ▸ hu₂)⟩
    · exact Or.inr ⟨⟨_, h2, planarEquiv.apply_symm_apply z⟩,
        fun ⟨u, hu₁, hu⟩ ↦ h1 (planarEquiv.symm_apply_eq.mpr hu.symm ▸ hu₁)⟩
  have hinter_sub : γ ∩ (V₁ ∪ V₂) ⊆ V₁ ∩ V₂ := fun x ⟨hxγ, hx12⟩ ↦
    by_contra fun hx_not_inter ↦ disjoint_left.mp hdisj hxγ
      (hx12.imp (fun h1 ↦ ⟨h1, fun h2 ↦ hx_not_inter ⟨h1, h2⟩⟩)
        fun h2 ↦ ⟨h2, fun h1 ↦ hx_not_inter ⟨h1, h2⟩⟩)
  have hthick : γ ⊆ Metric.thickening ε V₁ := by
    rintro _ ⟨z, hzγ, rfl⟩
    obtain ⟨w, ⟨y, hy₁, rfl⟩, hdist⟩ := Metric.mem_thickening_iff.mp (hγ_thick hzγ)
    rw [Metric.mem_thickening_iff]
    refine ⟨y, hy₁, ?_⟩
    have hiso : dist (planarEquiv.symm z) y = dist z (planarEquiv y) := by
      calc dist (planarIsometry.symm z) y
          = dist (planarIsometry (planarIsometry.symm z)) (planarIsometry y) :=
            (planarIsometry.isometry.dist_eq _ _).symm
        _ = dist z (planarEquiv y) := by rw [planarIsometry.apply_symm_apply]; rfl
    exact hiso.trans_lt hdist
  exact ⟨γ, hγ_img ▸ hγ_jord, hγ_img ▸ hγ_sep, hinter_sub, hdisj, hthick⟩

/-! ### Proposition 2.1: Disjointness of Cylinder Interiors under OSC -/

section Proposition21

private theorem gdWordMap_injective {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) :
    ∀ w : List Gamma, Function.Injective (gdWordMap 𝒢.S w)
  | [] => Function.injective_id
  | e :: u => (hinj e).comp (gdWordMap_injective 𝒢 hinj u)

private theorem gdWordMap_interior_eq {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) (w : List Gamma)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    gdWordMap 𝒢.S w '' interior A = interior (gdWordMap 𝒢.S w '' A) := by
  have hcont : Continuous (gdWordMap 𝒢.S w) := (𝒢.lipschitzWith_gdWordMap w).continuous
  have hwinj : Function.Injective (gdWordMap 𝒢.S w) := gdWordMap_injective 𝒢 hinj w
  refine Subset.antisymm
    (interior_maximal (image_mono interior_subset)
      (isOpen_interior.image_of_continuousOn_of_injOn
        (E := EuclideanSpace ℝ (Fin d)) (F := EuclideanSpace ℝ (Fin d))
        hcont.continuousOn hwinj.injOn rfl))
    ?_
  rintro _ hy
  obtain ⟨x, _, rfl⟩ := interior_subset hy
  refine mem_image_of_mem (gdWordMap 𝒢.S w) ?_
  have hsub : gdWordMap 𝒢.S w ⁻¹' interior (gdWordMap 𝒢.S w '' A) ⊆ A := fun z hz ↦ by
    obtain ⟨u, huA, hzu⟩ := interior_subset hz
    exact hwinj hzu ▸ huA
  exact interior_maximal hsub (isOpen_interior.preimage hcont) hy

/-- Under OSC and edge injectivity, the interior $S_e(A_{T(e)}^\circ)$ of any outgoing cylinder at
vertex $k$ is disjoint from every distinct outgoing cylinder $S_{e'}(A_{T(e')})$. -/
theorem disjoint_image_interior_attractor_image_attractor {V Gamma : Type*}
    [Fintype V] [DecidableEq V] [Fintype Gamma] [DecidableEq Gamma] {d : ℕ}
    (𝒢 : GraphDirectedIFS V Gamma d) (hosc : 𝒢.SatisfiesOSC)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) {k : V} {e e' : Gamma}
    (he : e ∈ gdEdgesFrom 𝒢.I k) (he' : e' ∈ gdEdgesFrom 𝒢.I k) (hne : e ≠ e') :
    Disjoint (𝒢.S e '' interior (𝒢.attractor (𝒢.T e)))
      (𝒢.S e' '' 𝒢.attractor (𝒢.T e')) := by
  obtain ⟨O, hO_open_ne, hO_sub, hO_disj⟩ := hosc
  have hA_cl : ∀ i : V, 𝒢.attractor i ⊆ closure (O i) :=
    𝒢.attractor_subset_closure_openSet (fun i ↦ (hO_open_ne i).2.2) hO_sub
  rw [disjoint_left]
  intro z hze hze'
  have hUe_open : IsOpen (𝒢.S e '' interior (𝒢.attractor (𝒢.T e))) := by
    rw [remark_1_1_target 𝒢 hinj e]; exact isOpen_interior
  have hz_cl' : z ∈ closure (𝒢.S e' '' O (𝒢.T e')) :=
    image_closure_subset_closure_image (𝒢.lipschitzWith e').continuous
      (image_mono (hA_cl (𝒢.T e')) hze')
  obtain ⟨w, hw_Ue, hw_Oe'⟩ := mem_closure_iff.mp hz_cl' _ hUe_open hze
  have hSe'O_open : IsOpen (𝒢.S e' '' O (𝒢.T e')) :=
    (hO_open_ne (𝒢.T e')).1.image_of_continuousOn_of_injOn
      (E := EuclideanSpace ℝ (Fin d)) (F := EuclideanSpace ℝ (Fin d))
      (𝒢.lipschitzWith e').continuous.continuousOn (hinj e').injOn rfl
  have hw_cl : w ∈ closure (𝒢.S e '' O (𝒢.T e)) :=
    image_closure_subset_closure_image (𝒢.lipschitzWith e).continuous
      (image_mono (interior_subset.trans (hA_cl (𝒢.T e))) hw_Ue)
  obtain ⟨q, ⟨_, hq_Oe'⟩, hq_Oe⟩ :=
    mem_closure_iff.mp hw_cl _ (hUe_open.inter hSe'O_open) ⟨hw_Ue, hw_Oe'⟩
  exact disjoint_left.mp (hO_disj k e he e' he' hne) hq_Oe hq_Oe'

/-- If $\mathcal{S}$ is a GDIFS in $\mathbb{R}^d$ satisfying OSC such that $S_e$ is injective for
all $e \in \Gamma$, then $S_e(A_i^\circ) \cap S_{e'}(A_j^\circ) = \emptyset$ for all
$i, j, k \in V$, $e \in E_{k,i}$, and $e' \in E_{k,j}$ with $e \ne e'$. -/
theorem proposition_2_1 {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hosc : 𝒢.SatisfiesOSC) (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e))
    {i j k : V} {e e' : Gamma} (he : e ∈ gdEdgesBetween 𝒢.I 𝒢.T k i)
    (he' : e' ∈ gdEdgesBetween 𝒢.I 𝒢.T k j) (hne : e ≠ e') :
    Disjoint (𝒢.S e '' interior (𝒢.attractor i)) (𝒢.S e' '' interior (𝒢.attractor j)) := by
  rcases mem_gdEdgesBetween_iff.mp he with ⟨he_from, rfl⟩
  rcases mem_gdEdgesBetween_iff.mp he' with ⟨he'_from, rfl⟩
  exact (disjoint_image_interior_attractor_image_attractor 𝒢 hosc hinj he_from he'_from hne)
    |>.mono_right (image_mono interior_subset)

/-- Word-level cylinder disjointness: for distinct admissible words $w_1 \ne w_2$ of equal length
$N$ from $i \in V$, $S_{w_1}(A_{T(w_1)}^\circ)$ is disjoint from $S_{w_2}(A_{T(w_2)})$. -/
theorem disjoint_gdWordMap_interior_attractor_gdCell_of_ne {V Gamma : Type*}
    [Fintype V] [DecidableEq V] [Fintype Gamma] [DecidableEq Gamma] {d : ℕ}
    (𝒢 : GraphDirectedIFS V Gamma d) (hosc : 𝒢.SatisfiesOSC)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) {i : V} {N : ℕ} {w₁ w₂ : List Gamma}
    (hw₁ : w₁ ∈ gdWordsFrom 𝒢.I 𝒢.T i N) (hw₂ : w₂ ∈ gdWordsFrom 𝒢.I 𝒢.T i N) (hne : w₁ ≠ w₂) :
    Disjoint (gdWordMap 𝒢.S w₁ '' interior (𝒢.attractor (gdPathTerm 𝒢.T i w₁)))
      (gdCell 𝒢.T 𝒢.S 𝒢.attractor i w₂) := by
  induction N generalizing i w₁ w₂ with
  | zero =>
      rcases hw₁ with ⟨hl₁, _⟩
      rcases hw₂ with ⟨hl₂, _⟩
      exact (hne ((List.eq_nil_of_length_eq_zero hl₁).trans
        (List.eq_nil_of_length_eq_zero hl₂).symm)).elim
  | succ N ih =>
      cases w₁ with
      | nil => simp [mem_gdWordsFrom_iff] at hw₁
      | cons e₁ u₁ =>
          cases w₂ with
          | nil => simp [mem_gdWordsFrom_iff] at hw₂
          | cons e₂ u₂ =>
              rcases mem_gdWordsFrom_iff.mp hw₁ with ⟨hl₁, he₁, hu₁⟩
              rcases mem_gdWordsFrom_iff.mp hw₂ with ⟨hl₂, he₂, hu₂⟩
              have hu₁_mem : u₁ ∈ gdWordsFrom 𝒢.I 𝒢.T (𝒢.T e₁) N :=
                ⟨Nat.succ.inj hl₁, hu₁⟩
              have hu₂_mem : u₂ ∈ gdWordsFrom 𝒢.I 𝒢.T (𝒢.T e₂) N :=
                ⟨Nat.succ.inj hl₂, hu₂⟩
              rw [gdWordMap_cons, gdPathTerm_cons, image_comp, gdCell_cons]
              by_cases he₁₂ : e₁ = e₂
              · subst he₁₂
                have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (congrArg (e₁ :: ·) h)
                exact disjoint_image_of_injective (hinj e₁) (ih hu₁_mem hu₂_mem hu_ne)
              · have hsub₁ : gdWordMap 𝒢.S u₁ ''
                    interior (𝒢.attractor (gdPathTerm 𝒢.T (𝒢.T e₁) u₁)) ⊆
                    interior (𝒢.attractor (𝒢.T e₁)) := by
                  rw [gdWordMap_interior_eq 𝒢 hinj u₁]
                  exact interior_mono (𝒢.gdCell_subset_attractor hu₁)
                have hsub₂ : gdCell 𝒢.T 𝒢.S 𝒢.attractor (𝒢.T e₂) u₂ ⊆ 𝒢.attractor (𝒢.T e₂) :=
                  𝒢.gdCell_subset_attractor hu₂
                exact (disjoint_image_interior_attractor_image_attractor 𝒢 hosc hinj he₁ he₂ he₁₂)
                  |>.mono (image_mono hsub₁) (image_mono hsub₂)

/-- Word-level interior disjointness: for distinct admissible words $w_1 \ne w_2$ of equal length
$N$ from $i \in V$, $S_{w_1}(A_{T(w_1)}^\circ) \cap S_{w_2}(A_{T(w_2)}^\circ) = \emptyset$. -/
theorem disjoint_gdWordMap_interior_attractor_of_ne {V Gamma : Type*}
    [Fintype V] [DecidableEq V] [Fintype Gamma] [DecidableEq Gamma] {d : ℕ}
    (𝒢 : GraphDirectedIFS V Gamma d) (hosc : 𝒢.SatisfiesOSC)
    (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) {i : V} {N : ℕ} {w₁ w₂ : List Gamma}
    (hw₁ : w₁ ∈ gdWordsFrom 𝒢.I 𝒢.T i N) (hw₂ : w₂ ∈ gdWordsFrom 𝒢.I 𝒢.T i N) (hne : w₁ ≠ w₂) :
    Disjoint (gdWordMap 𝒢.S w₁ '' interior (𝒢.attractor (gdPathTerm 𝒢.T i w₁)))
      (gdWordMap 𝒢.S w₂ '' interior (𝒢.attractor (gdPathTerm 𝒢.T i w₂))) :=
  (disjoint_gdWordMap_interior_attractor_gdCell_of_ne 𝒢 hosc hinj hw₁ hw₂ hne).mono_right
    (image_mono interior_subset)

end Proposition21

/-! ### Theorem 2.1: Interior Holes and Connectedness of Attractor Boundaries in `ℝ²` -/

section Theorem21

private theorem image_jordanInside_of_continuous_injective {φ : ℂ → ℂ}
    (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ) {C : Set ℂ}
    (hC : TauCeti.IsJordanCurve C) :
    TauCeti.IsJordanCurve (φ '' C) ∧
      φ '' TauCeti.jordanInside C = TauCeti.jordanInside (φ '' C) := by
  have hφC : TauCeti.IsJordanCurve (φ '' C) :=
    hC.image hφ_cont.continuousOn hφ_inj.injOn
  refine ⟨hφC, ?_⟩
  let U : Set ℂ := φ '' TauCeti.jordanInside C
  have hU_open : IsOpen U :=
    hC.isOpen_jordanInside.image_of_continuousOn_of_injOn
      (E := ℂ) (F := ℂ) hφ_cont.continuousOn hφ_inj.injOn rfl
  have hfill_cpt : IsCompact (φ '' TauCeti.filledHull C) :=
    hC.isCompact_filledHull.image hφ_cont
  have hU_bdd : IsBounded U :=
    hfill_cpt.isBounded.subset (image_mono (TauCeti.jordanInside_subset_filledHull C))
  have hclU : closure U = U ∪ φ '' C := by
    have hcl_eq : closure U = φ '' closure (TauCeti.jordanInside C) :=
      Subset.antisymm
        (closure_minimal (image_mono subset_closure)
          (hC.closure_jordanInside ▸ hfill_cpt.isClosed))
        (image_closure_subset_closure_image hφ_cont)
    rw [hcl_eq, hC.closure_jordanInside, ← TauCeti.jordanInside_union_self C, image_union]
  have hdisj : Disjoint U (φ '' C) :=
    disjoint_image_of_injective hφ_inj (TauCeti.disjoint_jordanInside_self C)
  have hfrU : frontier U = φ '' C := by
    rw [hU_open.frontier_eq, hclU, union_sdiff_cancel_left hdisj.inter_eq.subset]
  have hdom : TauCeti.IsJordanDomain U :=
    ⟨hU_open, hC.isConnected_jordanInside.image _ hφ_cont.continuousOn, hU_bdd, hfrU.symm ▸ hφC⟩
  exact (hfrU ▸ hdom.jordanInside_frontier).symm

private theorem subset_of_isOpen_subset_union_biUnion_interior_empty {X α : Type*}
    [TopologicalSpace X] {U A : Set X} (hU : IsOpen U) (hA : IsClosed A)
    (F : Finset α) {C : α → Set X} (hC_cl : ∀ a ∈ F, IsClosed (C a))
    (hC_int : ∀ a ∈ F, interior (C a) = ∅) (hcov : U ⊆ A ∪ ⋃ a ∈ F, C a) :
    U ⊆ A := by
  classical
  induction F using Finset.induction_on generalizing U with
  | empty => simpa using hcov
  | insert a F ha ih =>
      have hcov' : U \ C a ⊆ A ∪ ⋃ b ∈ F, C b := fun x ⟨hxU, hxCa⟩ ↦
        (hcov hxU).imp id fun hxU' ↦ (Finset.set_biUnion_insert a F C ▸ hxU').resolve_left hxCa
      have hsubA : U \ C a ⊆ A := ih (hU.sdiff (hC_cl a (Finset.mem_insert_self a F)))
        (fun b hb ↦ hC_cl b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hC_int b (Finset.mem_insert_of_mem hb)) hcov'
      have hUA_sub : U \ A ⊆ C a := fun x ⟨hxU, hxA⟩ ↦
        by_contra fun hxCa ↦ hxA (hsubA ⟨hxU, hxCa⟩)
      have hUA_emp : U \ A = ∅ := eq_empty_of_subset
        (interior_maximal hUA_sub (hU.sdiff hA)) (hC_int a (Finset.mem_insert_self a F))
      exact fun x hxU ↦ by_contra fun hxA ↦ eq_empty_iff_forall_notMem.mp hUA_emp x ⟨hxU, hxA⟩

/-- For a planar GDIFS in $\mathbb{R}^2$ satisfying OSC with injective contractions $S_e$ and
connected attractor components $A_i$, if $A_i^\circ \ne \emptyset$ for some $i \in V$, then there
exists $i \in V$ with $A_i^\circ \ne \emptyset$ and `¬ HasInteriorHole (𝒢.attractor i)`. -/
theorem theorem_2_1_i {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] (𝒢 : GraphDirectedIFS V Gamma 2)
    (hosc : 𝒢.SatisfiesOSC) (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e))
    (hconn : ∀ i : V, IsConnected (𝒢.attractor i))
    (hne : ∃ i : V, (interior (𝒢.attractor i)).Nonempty) :
    ∃ i : V, (interior (𝒢.attractor i)).Nonempty ∧ ¬ HasInteriorHole (𝒢.attractor i) := by
  classical
  by_contra h_all
  push Not at h_all
  obtain ⟨i₀, z₀, hz₀⟩ := hne
  obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀)
  let J_of : ∀ k : V, (interior (𝒢.attractor k)).Nonempty → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k hk ↦ Classical.choose (h_all k hk)
  have hJ_spec : ∀ (k : V) (hk : (interior (𝒢.attractor k)).Nonempty),
      TauCeti.IsJordanCurve (planarEquiv '' J_of k hk) ∧
        J_of k hk ⊆ interior (𝒢.attractor k) ∧
        ¬ (planarEquiv ⁻¹' TauCeti.jordanInside (planarEquiv '' J_of k hk) ⊆ 𝒢.attractor k) :=
    fun k hk ↦ Classical.choose_spec (h_all k hk)
  let O_of : ∀ k : V, (interior (𝒢.attractor k)).Nonempty → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k hk ↦ planarEquiv ⁻¹' TauCeti.jordanInside (planarEquiv '' J_of k hk)
  let H_of : ∀ k : V, (interior (𝒢.attractor k)).Nonempty → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k hk ↦ planarEquiv ⁻¹' TauCeti.filledHull (planarEquiv '' J_of k hk)
  have hH_cpt : ∀ (k : V) (hk : (interior (𝒢.attractor k)).Nonempty), IsCompact (H_of k hk) :=
    fun k hk ↦ by
      have heq : H_of k hk = planarEquiv.symm '' TauCeti.filledHull (planarEquiv '' J_of k hk) :=
        (planarEquiv.image_symm_eq_preimage _).symm
      rw [heq]
      exact (hJ_spec k hk).1.isCompact_filledHull.image planarEquiv.symm.continuous
  let K_tot : Set (EuclideanSpace ℝ (Fin 2)) :=
    𝒢.gdSet ∪ ⋃ k : V, if hk : (interior (𝒢.attractor k)).Nonempty then H_of k hk else ∅
  have hK_tot_cpt : IsCompact K_tot :=
    𝒢.isCompact_gdSet.union <| isCompact_iUnion fun k ↦ by
      split_ifs with hk
      · exact hH_cpt k hk
      · exact isCompact_empty
  let D : ℝ := Metric.diam K_tot + 1
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one
  have htend : Tendsto (fun m : ℕ ↦ ((𝒢.maxRatio : ℝ) ^ m) * D) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one 𝒢.maxRatio.coe_nonneg
      (NNReal.coe_lt_coe.mpr 𝒢.maxRatio_lt_one)
    simpa using hpow.mul_const D
  obtain ⟨N, hN_lt⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
  let W_all : Finset (List Gamma) := gdWordsFromFinset 𝒢.I 𝒢.T i₀ N
  let W_pos : Finset (List Gamma) :=
    W_all.filter fun w ↦ (interior (𝒢.attractor (gdPathTerm 𝒢.T i₀ w))).Nonempty
  let W_emp : Finset (List Gamma) :=
    W_all.filter fun w ↦ ¬ (interior (𝒢.attractor (gdPathTerm 𝒢.T i₀ w))).Nonempty
  have hball_cov : Metric.ball z₀ ε ⊆ ⋃ w ∈ W_pos, gdCell 𝒢.T 𝒢.S 𝒢.attractor i₀ w := by
    have hA_cl : IsClosed (⋃ w ∈ W_pos, gdCell 𝒢.T 𝒢.S 𝒢.attractor i₀ w) :=
      W_pos.finite_toSet.isClosed_biUnion fun w _ ↦
        ((𝒢.isCompact_attractor (gdPathTerm 𝒢.T i₀ w)).image
          (𝒢.lipschitzWith_gdWordMap w).continuous).isClosed
    refine subset_of_isOpen_subset_union_biUnion_interior_empty isOpen_ball hA_cl W_emp
      (fun w _ ↦ ((𝒢.isCompact_attractor (gdPathTerm 𝒢.T i₀ w)).image
        (𝒢.lipschitzWith_gdWordMap w).continuous).isClosed)
      (fun w hw ↦ ?_) (fun y hy ↦ ?_)
    · have hemp : interior (𝒢.attractor (gdPathTerm 𝒢.T i₀ w)) = ∅ :=
        not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hw).2
      rw [← gdWordMap_interior_eq 𝒢 hinj w, hemp, image_empty]
    · have hyA : y ∈ 𝒢.attractor i₀ := hball_sub hy
      rw [𝒢.attractor_eq_iUnion_gdWordsFrom N i₀, ← coe_gdWordsFromFinset] at hyA
      obtain ⟨w, hw_all, hy_cell⟩ := mem_iUnion₂.mp hyA
      by_cases hw_pos : (interior (𝒢.attractor (gdPathTerm 𝒢.T i₀ w))).Nonempty
      · exact Or.inl (mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_all, hw_pos⟩, hy_cell⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_all, hw_pos⟩, hy_cell⟩)
  let P := {w : List Gamma // w ∈ W_pos}
  let termP : P → V := fun p ↦ gdPathTerm 𝒢.T i₀ p.1
  have htermP : ∀ p : P, (interior (𝒢.attractor (termP p))).Nonempty :=
    fun p ↦ (Finset.mem_filter.mp p.2).2
  have hwP_mem : ∀ p : P, p.1 ∈ gdWordsFrom 𝒢.I 𝒢.T i₀ N := fun p ↦ by
    rw [← coe_gdWordsFromFinset]; exact (Finset.mem_filter.mp p.2).1
  let C_of : P → Set ℂ := fun p ↦
    planarEquiv '' (gdWordMap 𝒢.S p.1 '' J_of (termP p) (htermP p))
  have hC_prop : ∀ p : P, TauCeti.IsJordanCurve (C_of p) ∧
      planarEquiv ⁻¹' TauCeti.jordanInside (C_of p) =
        gdWordMap 𝒢.S p.1 '' O_of (termP p) (htermP p) := fun p ↦ by
    let φ : ℂ → ℂ := planarEquiv ∘ gdWordMap 𝒢.S p.1 ∘ planarEquiv.symm
    have hφ_cont : Continuous φ := planarEquiv.continuous.comp
      ((𝒢.lipschitzWith_gdWordMap p.1).continuous.comp planarEquiv.symm.continuous)
    have hφ_inj : Function.Injective φ := planarEquiv.injective.comp
      ((gdWordMap_injective 𝒢 hinj p.1).comp planarEquiv.symm.injective)
    have hC_eq : C_of p = φ '' (planarEquiv '' J_of (termP p) (htermP p)) := by
      ext z; simp only [C_of, φ, mem_image, Function.comp_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨planarEquiv y, ⟨y, hy, rfl⟩, by rw [planarEquiv.symm_apply_apply]⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨gdWordMap 𝒢.S p.1 y, ⟨y, hy, rfl⟩, by rw [planarEquiv.symm_apply_apply]⟩
    obtain ⟨hjord, hins⟩ := image_jordanInside_of_continuous_injective hφ_cont hφ_inj
      (hJ_spec (termP p) (htermP p)).1
    refine ⟨hC_eq ▸ hjord, ?_⟩
    rw [hC_eq, ← hins]
    ext x
    simp only [O_of, φ, mem_preimage, mem_image, Function.comp_apply, EquivLike.apply_eq_iff_eq]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨planarEquiv.symm z, by rwa [planarEquiv.apply_symm_apply], hzx⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨planarEquiv y, hy, by rwa [planarEquiv.symm_apply_apply]⟩⟩
  obtain ⟨w₀, hw₀_pos, hz₀_cell⟩ := mem_iUnion₂.mp (hball_cov (mem_ball_self hε))
  let p₀ : P := ⟨w₀, hw₀_pos⟩
  have hp₀_sub : gdWordMap 𝒢.S p₀.1 '' O_of (termP p₀) (htermP p₀) ⊆ Metric.ball z₀ ε := by
    obtain ⟨a₀, ha₀, rfl⟩ := hz₀_cell
    rintro _ ⟨u, huO, rfl⟩
    have ha₀_K : a₀ ∈ K_tot := Or.inl (𝒢.attractor_subset_gdSet (termP p₀) ha₀)
    have hu_K : u ∈ K_tot := by
      refine Or.inr (mem_iUnion.mpr ⟨termP p₀, ?_⟩)
      split_ifs with hk
      · exact (TauCeti.jordanInside_subset_filledHull _) huO
      · exact (hk (htermP p₀)).elim
    have hlen : p₀.1.length = N := (hwP_mem p₀).1
    have hlip := (𝒢.lipschitzWith_gdWordMap p₀.1).dist_le_mul u a₀
    rw [hlen, NNReal.coe_pow] at hlip
    have hdu : dist u a₀ ≤ D :=
      (Metric.dist_le_diam_of_mem hK_tot_cpt.isBounded hu_K ha₀_K).trans (by linarith)
    have hlt : dist (gdWordMap 𝒢.S p₀.1 u) (gdWordMap 𝒢.S p₀.1 a₀) < ε :=
      ((hlip.trans (mul_le_mul_of_nonneg_left hdu (by positivity))).trans_lt hN_lt).trans
        (half_lt_self hε)
    exact mem_ball.mpr hlt
  let S_good : Finset P :=
    W_pos.attach.filter fun p : P ↦
      gdWordMap 𝒢.S p.1 '' O_of (termP p) (htermP p) ⊆ Metric.ball z₀ ε
  have hp₀_good : p₀ ∈ S_good := Finset.mem_filter.mpr ⟨Finset.mem_attach W_pos p₀, hp₀_sub⟩
  obtain ⟨p_min, hp_min_good, hp_min⟩ := S_good.exists_min_image
    (fun p : P ↦ volume.real (TauCeti.jordanInside (C_of p))) ⟨p₀, hp₀_good⟩
  obtain ⟨x₁, hx₁_O, hx₁_not_A⟩ := not_subset.mp (hJ_spec (termP p_min) (htermP p_min)).2.2
  let y₁ : EuclideanSpace ℝ (Fin 2) := gdWordMap 𝒢.S p_min.1 x₁
  have hy₁_ball : y₁ ∈ Metric.ball z₀ ε :=
    (Finset.mem_filter.mp hp_min_good).2 ⟨x₁, hx₁_O, rfl⟩
  obtain ⟨w₂, hw₂_pos, hy₁_cell⟩ := mem_iUnion₂.mp (hball_cov hy₁_ball)
  let p₂ : P := ⟨w₂, hw₂_pos⟩
  have hw_ne : p_min.1 ≠ p₂.1 := fun heq ↦ by
    have hy₁_c : y₁ ∈ gdCell 𝒢.T 𝒢.S 𝒢.attractor i₀ p_min.1 := heq.symm ▸ hy₁_cell
    rw [gdCell_def] at hy₁_c
    obtain ⟨a, ha, ha_eq⟩ := hy₁_c
    exact hx₁_not_A (gdWordMap_injective 𝒢 hinj p_min.1 ha_eq ▸ ha)
  have hdisj_JC : Disjoint (gdWordMap 𝒢.S p_min.1 '' J_of (termP p_min) (htermP p_min))
      (gdCell 𝒢.T 𝒢.S 𝒢.attractor i₀ p₂.1) :=
    (disjoint_gdWordMap_interior_attractor_gdCell_of_ne 𝒢 hosc hinj
      (hwP_mem p_min) (hwP_mem p₂) hw_ne).mono_left
      (image_mono (hJ_spec (termP p_min) (htermP p_min)).2.1)
  let M₂ : Set ℂ := planarEquiv '' gdCell 𝒢.T 𝒢.S 𝒢.attractor i₀ p₂.1
  have hM₂_pre : IsPreconnected M₂ := by
    dsimp only [M₂]; rw [gdCell_def]
    exact ((hconn (termP p₂)).isPreconnected.image _
      (𝒢.lipschitzWith_gdWordMap p₂.1).continuous.continuousOn).image _
      planarEquiv.continuous.continuousOn
  have hM₂_disj : Disjoint M₂ (C_of p_min) :=
    disjoint_image_of_injective planarEquiv.injective hdisj_JC.symm
  have hM₂_sub_in : M₂ ⊆ TauCeti.jordanInside (C_of p_min) := by
    rcases hM₂_pre.subset_or_subset (hC_prop p_min).1.isOpen_jordanInside
      (hC_prop p_min).1.isOpen_jordanOutside (TauCeti.disjoint_jordanInside_jordanOutside _)
      (TauCeti.jordanInside_union_jordanOutside (C_of p_min) ▸ hM₂_disj.subset_compl_right)
      with hin | hout
    · exact hin
    · exfalso
      have hy₁_in : planarEquiv y₁ ∈ TauCeti.jordanInside (C_of p_min) := by
        have hmem : y₁ ∈ planarEquiv ⁻¹' TauCeti.jordanInside (C_of p_min) := by
          rw [(hC_prop p_min).2]; exact ⟨x₁, hx₁_O, rfl⟩
        exact hmem
      have hy₁_out : planarEquiv y₁ ∈ TauCeti.jordanOutside (C_of p_min) :=
        hout (mem_image_of_mem planarEquiv hy₁_cell)
      exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hy₁_in hy₁_out
  have hstrict : TauCeti.JordanStrictlyEncloses (C_of p₂) (C_of p_min) := by
    rw [TauCeti.jordanStrictlyEncloses_iff]
    refine Subset.trans ?_ hM₂_sub_in
    exact image_mono (image_mono ((hJ_spec (termP p₂) (htermP p₂)).2.1.trans interior_subset))
  have hp₂_good : p₂ ∈ S_good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach W_pos p₂, ?_⟩
    rw [← (hC_prop p₂).2]
    refine Subset.trans ?_ ((hC_prop p_min).2 ▸ (Finset.mem_filter.mp hp_min_good).2)
    exact preimage_mono ((TauCeti.jordanInside_subset_filledHull _).trans
      (hstrict.filledHull_subset_jordanInside (hC_prop p₂).1 (hC_prop p_min).1))
  have hvol_lt := hstrict.volume_real_jordanInside_lt (hC_prop p₂).1 (hC_prop p_min).1
  exact not_lt_of_ge (hp_min p₂ hp₂_good) hvol_lt

/-- Any compact connected planar set $X \subseteq \mathbb{R}^2$ without interior holes
(`¬ HasInteriorHole X`) has connected boundary `frontier X`. -/
theorem isConnected_frontier_of_not_hasInteriorHole {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX_cpt : IsCompact X) (hX_conn : IsConnected X) (hno_hole : ¬ HasInteriorHole X) :
    IsConnected (frontier X) := by
  have hX_cl : IsClosed X := hX_cpt.isClosed
  have hfr_sub_X : frontier X ⊆ X := frontier_subset_iff_isClosed.mpr hX_cl
  have hfr_cpt : IsCompact (frontier X) := hX_cpt.of_isClosed_subset isClosed_frontier hfr_sub_X
  have hfr_ne : (frontier X).Nonempty := by
    by_contra hemp
    have hclopen : IsClopen X := by
      refine ⟨hX_cl, ?_⟩
      have hsub : X ⊆ interior X := fun x hx ↦ by_contra fun hx_int ↦
        (not_nonempty_iff_eq_empty.mp hemp).subset ⟨subset_closure hx, hx_int⟩
      exact interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset hsub)
    exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 2))
      (hclopen.eq_univ hX_conn.nonempty ▸ hX_cpt.isBounded)
  refine ⟨hfr_ne, isPreconnected_closed_iff.mpr fun F₁ F₂ hF₁ hF₂ hcov hne₁ hne₂ ↦ ?_⟩
  by_contra hemp_inter
  rw [not_nonempty_iff_eq_empty] at hemp_inter
  let V₁ : Set (EuclideanSpace ℝ (Fin 2)) := frontier X ∩ F₁
  let V₂ : Set (EuclideanSpace ℝ (Fin 2)) := frontier X ∩ F₂
  have hV_union : V₁ ∪ V₂ = frontier X := Subset.antisymm
    (union_subset inter_subset_left inter_subset_left)
    fun x hx ↦ (hcov hx).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
  have hV_inter : V₁ ∩ V₂ = ∅ := Subset.antisymm
    (fun x ⟨⟨hx, hx1⟩, ⟨_, hx2⟩⟩ ↦ hemp_inter.subset ⟨hx, hx1, hx2⟩) (empty_subset _)
  obtain ⟨v₁, hv₁⟩ := hne₁
  obtain ⟨v₂, hv₂⟩ := hne₂
  have hv₁_mem : v₁ ∈ V₁ \ (V₁ ∩ V₂) := ⟨hv₁, fun h ↦ notMem_empty v₁ (hV_inter ▸ h)⟩
  have hv₂_mem : v₂ ∈ V₂ \ (V₁ ∩ V₂) := ⟨hv₂, fun h ↦ notMem_empty v₂ (hV_inter ▸ h)⟩
  obtain ⟨γ, hγ_jord, hγ_sep, hγ_inter_sub, -, -⟩ :=
    lemma_1_3 (hfr_cpt.inter_right hF₁) (isClosed_frontier.inter hF₂)
      (hV_inter ▸ isTotallyDisconnected_empty) hv₁_mem hv₂_mem zero_lt_one
  have hγ_disj_fr : Disjoint γ (frontier X) := by
    rw [disjoint_iff_inter_eq_empty]
    exact eq_empty_of_subset (hV_union ▸ hγ_inter_sub) hV_inter
  have hγ_pre : IsPreconnected γ := by
    have heq : γ = planarEquiv.symm '' (planarEquiv '' γ) := (planarEquiv.symm_image_image γ).symm
    rw [heq]
    exact hγ_jord.isConnected.isPreconnected.image _ planarEquiv.symm.continuous.continuousOn
  have hγ_disj_int : Disjoint γ (interior X) := by
    by_contra hnot_disj
    obtain ⟨x₀, hx₀γ, hx₀_int⟩ := not_disjoint_iff.mp hnot_disj
    have hcompl_fr : (frontier X)ᶜ = interior X ∪ Xᶜ := by
      ext z
      simp only [frontier, hX_cl.closure_eq, mem_compl_iff, Set.mem_sdiff, mem_union]
      tauto
    have hγ_sub_int : γ ⊆ interior X := by
      rcases hγ_pre.subset_or_subset isOpen_interior hX_cl.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset)
        (hcompl_fr ▸ hγ_disj_fr.subset_compl_right) with hin | hout
      · exact hin
      · exact (hout hx₀γ (interior_subset hx₀_int)).elim
    have hnot_O_sub : ¬ (planarEquiv ⁻¹' TauCeti.jordanInside (planarEquiv '' γ) ⊆ X) := by
      intro hO_sub
      have hO_open : IsOpen (planarEquiv ⁻¹' TauCeti.jordanInside (planarEquiv '' γ)) :=
        hγ_jord.isOpen_jordanInside.preimage planarEquiv.continuous
      rcases TauCeti.jordanSeparates_iff.mp hγ_sep with ⟨hv₁_in, _⟩ | ⟨_, hv₂_in⟩
      · exact hv₁.1.2 (interior_maximal hO_sub hO_open hv₁_in)
      · exact hv₂.1.2 (interior_maximal hO_sub hO_open hv₂_in)
    exact hno_hole ⟨γ, hγ_jord, hγ_sub_int, hnot_O_sub⟩
  have hX_union : X = interior X ∪ frontier X := by
    simpa [hX_cl.closure_eq] using closure_eq_interior_union_frontier (s := X)
  have hγ_disj_X : Disjoint γ X := by
    rw [hX_union, disjoint_union_right]; exact ⟨hγ_disj_int, hγ_disj_fr⟩
  have hX_pre_c : IsPreconnected (planarEquiv '' X) :=
    hX_conn.isPreconnected.image _ planarEquiv.continuous.continuousOn
  have hX_disj_c : Disjoint (planarEquiv '' X) (planarEquiv '' γ) :=
    disjoint_image_of_injective planarEquiv.injective hγ_disj_X.symm
  have hv₁_X : planarEquiv v₁ ∈ planarEquiv '' X := mem_image_of_mem _ (hfr_sub_X hv₁.1)
  have hv₂_X : planarEquiv v₂ ∈ planarEquiv '' X := mem_image_of_mem _ (hfr_sub_X hv₂.1)
  rcases hX_pre_c.subset_or_subset hγ_jord.isOpen_jordanInside hγ_jord.isOpen_jordanOutside
    (TauCeti.disjoint_jordanInside_jordanOutside _)
    (TauCeti.jordanInside_union_jordanOutside (planarEquiv '' γ) ▸ hX_disj_c.subset_compl_right)
    with hin | hout
  · rcases TauCeti.jordanSeparates_iff.mp hγ_sep with ⟨_, hv₂_out⟩ | ⟨hv₁_out, _⟩
    · exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) (hin hv₂_X) hv₂_out
    · exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) (hin hv₁_X) hv₁_out
  · rcases TauCeti.jordanSeparates_iff.mp hγ_sep with ⟨hv₁_in, _⟩ | ⟨_, hv₂_in⟩
    · exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hv₁_in (hout hv₁_X)
    · exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hv₂_in (hout hv₂_X)

/-- For any planar GDIFS in $\mathbb{R}^2$ with connected attractor components, every component
$A_i$ satisfying `¬ HasInteriorHole (𝒢.attractor i)` has connected boundary
`frontier (𝒢.attractor i)`. -/
theorem theorem_2_1_ii {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] (𝒢 : GraphDirectedIFS V Gamma 2)
    (hconn : ∀ i : V, IsConnected (𝒢.attractor i)) (i : V)
    (hno_hole : ¬ HasInteriorHole (𝒢.attractor i)) :
    IsConnected (frontier (𝒢.attractor i)) :=
  isConnected_frontier_of_not_hasInteriorHole (𝒢.isCompact_attractor i) (hconn i) hno_hole

/-- For a planar GDIFS in $\mathbb{R}^2$ satisfying OSC with injective contractions and connected
attractor components, if some attractor component has nonempty interior, then there exists $i \in V$
whose attractor $A_i$ has nonempty interior, no interior hole, and connected boundary
$\partial A_i$. -/
theorem theorem_2_1_exists_connected_frontier {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] (𝒢 : GraphDirectedIFS V Gamma 2)
    (hosc : 𝒢.SatisfiesOSC) (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e))
    (hconn : ∀ i : V, IsConnected (𝒢.attractor i))
    (hne : ∃ i : V, (interior (𝒢.attractor i)).Nonempty) :
    ∃ i : V, (interior (𝒢.attractor i)).Nonempty ∧
      ¬ HasInteriorHole (𝒢.attractor i) ∧
      IsConnected (frontier (𝒢.attractor i)) := by
  obtain ⟨i, hi_int, hi_no_hole⟩ := theorem_2_1_i 𝒢 hosc hinj hconn hne
  exact ⟨i, hi_int, hi_no_hole, theorem_2_1_ii 𝒢 hconn i hi_no_hole⟩

/-- For a planar GDIFS in $\mathbb{R}^2$ satisfying OSC with injective contractions and connected
attractor components: (i) if some component has nonempty interior then some component with nonempty
interior has no interior hole, and (ii) every component without an interior hole has connected
boundary. -/
theorem theorem_2_1 {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] (𝒢 : GraphDirectedIFS V Gamma 2)
    (hosc : 𝒢.SatisfiesOSC) (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e))
    (hconn : ∀ i : V, IsConnected (𝒢.attractor i)) :
    ((∃ i : V, (interior (𝒢.attractor i)).Nonempty) →
      ∃ i : V, (interior (𝒢.attractor i)).Nonempty ∧ ¬ HasInteriorHole (𝒢.attractor i)) ∧
    (∀ i : V, ¬ HasInteriorHole (𝒢.attractor i) → IsConnected (frontier (𝒢.attractor i))) :=
  ⟨theorem_2_1_i 𝒢 hosc hinj hconn, theorem_2_1_ii 𝒢 hconn⟩

end Theorem21

/-! ### Non-Vacuity Witness: Concrete Planar Unit-Square GDIFS -/

section Witness

/-- Concrete 4-map planar GDIFS on $\mathbb{R}^2$ generating the unit square $[0, 1]^2$,
jointly inhabiting all hypotheses of `proposition_2_1` and `theorem_2_1`. -/
noncomputable def unitSquareGDIFS : GraphDirectedIFS (Fin 1) (Fin 2 × Fin 2) 2 where
  I _ := 0
  T _ := 0
  S q p := (1 / 2 : ℝ) • p +
    planarIsometry.symm (((q.1 : ℕ) : ℂ) / 2 + (((q.2 : ℕ) : ℂ) / 2) * Complex.I)
  r _ := 1 / 2
  edgesFrom_nonempty i := ⟨(0, 0), mem_gdEdgesFrom_iff.mpr (Subsingleton.elim 0 i)⟩
  r_pos _ := by norm_num
  r_lt_one _ := by norm_num
  lipschitzWith q := LipschitzWith.of_dist_le_mul fun x y ↦ by
    let sh := planarIsometry.symm (((q.1 : ℕ) : ℂ) / 2 + (((q.2 : ℕ) : ℂ) / 2) * Complex.I)
    have h : dist ((1 / 2 : ℝ) • x + sh) ((1 / 2 : ℝ) • y + sh) = (1 / 2 : ℝ) * dist x y := by
      simp [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul]
    rw [h, Real.coe_toNNReal (1 / 2) (by norm_num)]

/-- Joint non-vacuity verification on `unitSquareGDIFS`: OSC, edge injectivity, connectedness of
every attractor component, and nonempty interior hold simultaneously, yielding no interior hole
and connected boundary via `theorem_2_1_exists_connected_frontier`. -/
theorem unitSquareGDIFS_witness :
    unitSquareGDIFS.SatisfiesOSC ∧
    (∀ e : Fin 2 × Fin 2, Function.Injective (unitSquareGDIFS.S e)) ∧
    (∀ i : Fin 1, IsConnected (unitSquareGDIFS.attractor i)) ∧
    (∃ i : Fin 1, (interior (unitSquareGDIFS.attractor i)).Nonempty ∧
      ¬ HasInteriorHole (unitSquareGDIFS.attractor i) ∧
      IsConnected (frontier (unitSquareGDIFS.attractor i))) := by
  let embed : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ planarIsometry.symm ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hembed_cont : Continuous embed :=
    planarIsometry.symm.continuous.comp (by fun_prop)
  have hembed_coords : ∀ x y : ℝ,
      (embed (x, y)).ofLp 0 = x ∧ (embed (x, y)).ofLp 1 = y := fun x y ↦ by
    constructor
    · change planarEquiv.symm ((x : ℂ) + (y : ℂ) * Complex.I) 0 = x; simp
    · change planarEquiv.symm ((x : ℂ) + (y : ℂ) * Complex.I) 1 = y; simp
  have hS_coords : ∀ (q : Fin 2 × Fin 2) (p : EuclideanSpace ℝ (Fin 2)),
      (unitSquareGDIFS.S q p).ofLp 0 = p.ofLp 0 / 2 + (q.1 : ℕ) / 2 ∧
      (unitSquareGDIFS.S q p).ofLp 1 = p.ofLp 1 / 2 + (q.2 : ℕ) / 2 := fun q p ↦ by
    have hsh := hembed_coords ((q.1 : ℕ) / 2) ((q.2 : ℕ) / 2)
    have hsh_eq : planarIsometry.symm (((q.1 : ℕ) : ℂ) / 2 + (((q.2 : ℕ) : ℂ) / 2) * Complex.I) =
        embed ((q.1 : ℕ) / 2, (q.2 : ℕ) / 2) := by simp [embed]
    dsimp only [unitSquareGDIFS]; constructor
    · rw [hsh_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsh.1]; ring
    · rw [hsh_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsh.2]; ring
  let U₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p.ofLp 0 ∈ Ioo (0 : ℝ) 1 ∧ p.ofLp 1 ∈ Ioo (0 : ℝ) 1}
  have hU₀_open : IsOpen U₀ := by
    have heq : U₀ = planarEquiv ⁻¹' {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1} := by
      ext p; simp [U₀]
    rw [heq]
    exact ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)).preimage planarEquiv.continuous
  have hU₀_ne : U₀.Nonempty := ⟨embed (1 / 2, 1 / 2), by
    dsimp [U₀]; rw [(hembed_coords _ _).1, (hembed_coords _ _).2]
    exact ⟨by norm_num, by norm_num⟩⟩
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p.ofLp 0 ∈ Icc (0 : ℝ) 1 ∧ p.ofLp 1 ∈ Icc (0 : ℝ) 1}
  have hQ_img : embed '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Q := by
    ext p; refine ⟨by rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
                      exact ⟨(hembed_coords x y).1.symm ▸ hx, (hembed_coords x y).2.symm ▸ hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨(p.ofLp 0, p.ofLp 1), ⟨hx, hy⟩, ?_⟩⟩
    ext k; fin_cases k <;> [exact (hembed_coords _ _).1; exact (hembed_coords _ _).2]
  have hQ_cpt : IsCompact Q := hQ_img ▸ (isCompact_Icc.prod isCompact_Icc).image hembed_cont
  have hU₀_bdd : Bornology.IsBounded U₀ :=
    hQ_cpt.isBounded.subset fun _ ⟨hx, hy⟩ ↦ ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
  have hosc : unitSquareGDIFS.SatisfiesOSC := by
    refine ⟨fun _ ↦ U₀, fun _ ↦ ⟨hU₀_open, hU₀_bdd, hU₀_ne⟩, fun _ q _ ↦ ?_,
      fun _ q₁ _ q₂ _ hne ↦ disjoint_left.mpr ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hc := hS_coords q p; rcases q with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hi' : (i : ℝ) = 0 ∨ (i : ℝ) = 1 := by interval_cases i <;> simp
      have hj' : (j : ℝ) = 0 ∨ (j : ℝ) = 1 := by interval_cases j <;> simp
      refine ⟨?_, ?_⟩
      · rw [hc.1]; rcases hi' with h0 | h1 <;> constructor <;> linarith [hp.1.1, hp.1.2]
      · rw [hc.2]; rcases hj' with h0 | h1 <;> constructor <;> linarith [hp.2.1, hp.2.2]
    · rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
      have hc₁ := hS_coords q₁ p₁; have hc₂ := hS_coords q₂ p₂
      have he0 := congrArg (fun u ↦ u.ofLp 0) heq
      have he1 := congrArg (fun u ↦ u.ofLp 1) heq
      rw [hc₁.1, hc₂.1] at he0; rw [hc₁.2, hc₂.2] at he1
      rcases q₁ with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩; rcases q₂ with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
      apply hne; ext <;> dsimp
      · interval_cases i₁ <;> interval_cases i₂ <;> simp_all <;> linarith [hp₁.1.1, hp₁.1.2,
          hp₂.1.1, hp₂.1.2]
      · interval_cases j₁ <;> interval_cases j₂ <;> simp_all <;> linarith [hp₁.2.1, hp₁.2.2,
          hp₂.2.1, hp₂.2.2]
  have hinj : ∀ q : Fin 2 × Fin 2, Function.Injective (unitSquareGDIFS.S q) := fun q x y hxy ↦ by
    dsimp [unitSquareGDIFS] at hxy
    exact (smul_right_inj (by norm_num : (1 / 2 : ℝ) ≠ 0)).mp (add_right_cancel hxy)
  have hQ_conn : IsConnected Q := by
    rw [← hQ_img]
    exact ⟨⟨embed (0, 0), mem_image_of_mem embed (by simp)⟩,
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected.image embed
        hembed_cont.continuousOn⟩
  have hQ_fix : Q = ⋃ q ∈ gdEdgesFrom unitSquareGDIFS.I 0, unitSquareGDIFS.S q '' Q := by
    ext p; refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun hp ↦ ?_⟩
    · let i : Fin 2 := if p.ofLp 0 ≤ 1 / 2 then 0 else 1
      let j : Fin 2 := if p.ofLp 1 ≤ 1 / 2 then 0 else 1
      let x' : ℝ := 2 * p.ofLp 0 - (i : ℕ); let y' : ℝ := 2 * p.ofLp 1 - (j : ℕ)
      refine mem_iUnion₂.mpr ⟨(i, j), rfl, embed (x', y'), ⟨?_, ?_⟩, ?_⟩
      · rw [(hembed_coords x' y').1]; dsimp [x', i]
        split_ifs <;> simp <;> constructor <;> linarith [hx.1, hx.2]
      · rw [(hembed_coords x' y').2]; dsimp [y', j]
        split_ifs <;> simp <;> constructor <;> linarith [hy.1, hy.2]
      · have hc := hS_coords (i, j) (embed (x', y')); ext k; fin_cases k
        · change (unitSquareGDIFS.S (i, j) (embed (x', y'))).ofLp 0 = p.ofLp 0
          rw [hc.1, (hembed_coords x' y').1]; dsimp [x']; ring
        · change (unitSquareGDIFS.S (i, j) (embed (x', y'))).ofLp 1 = p.ofLp 1
          rw [hc.2, (hembed_coords x' y').2]; dsimp [y']; ring
    · obtain ⟨q, -, r, hr, rfl⟩ := mem_iUnion₂.mp hp
      have hc := hS_coords q r; rcases q with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hi' : (i : ℝ) = 0 ∨ (i : ℝ) = 1 := by interval_cases i <;> simp
      have hj' : (j : ℝ) = 0 ∨ (j : ℝ) = 1 := by interval_cases j <;> simp
      refine ⟨by rw [hc.1]; rcases hi' with h0 | h1 <;> constructor <;> linarith [hr.1.1, hr.1.2],
        by rw [hc.2]; rcases hj' with h0 | h1 <;> constructor <;> linarith [hr.2.1, hr.2.2]⟩
  have hattr_eq : unitSquareGDIFS.attractor = fun _ ↦ Q :=
    (unitSquareGDIFS.attractor_unique ⟨unitSquareGDIFS.edgesFrom_nonempty,
      fun e ↦ ⟨unitSquareGDIFS.r_pos e, unitSquareGDIFS.r_lt_one e⟩,
      unitSquareGDIFS.lipschitzWith, fun i ↦ by
        fin_cases i; exact ⟨hQ_conn.nonempty, hQ_cpt, hQ_fix⟩⟩).symm
  have hconn : ∀ i : Fin 1, IsConnected (unitSquareGDIFS.attractor i) := fun _ ↦ hattr_eq ▸ hQ_conn
  have hne_int : ∃ i : Fin 1, (interior (unitSquareGDIFS.attractor i)).Nonempty :=
    ⟨0, hU₀_ne.mono (interior_maximal
      (hattr_eq ▸ fun _ ⟨hx, hy⟩ ↦ ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩) hU₀_open)⟩
  exact ⟨hosc, hinj, hconn,
    theorem_2_1_exists_connected_frontier unitSquareGDIFS hosc hinj hconn hne_int⟩

end Witness

end Papers.arxiv_2605_19097
