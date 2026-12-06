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

public import Papers.arxiv_2609_12125.InfiniteExhaustion
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.Combinatorics.DistanceSpectrum.Starlike

public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Infinite-Tree Rays, Double Rays, Attached Rays, and Ray Rigidity

Formalizes the ray, double-ray, and attached-ray infrastructure, end-count and sufficiency results
for Theorem 1.7, finite ball-exhaustion existence, and Lemma 5.5 (rigidity along a degree-two ray)
of Qing Xia, *Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature*
(`arXiv:2609.12125`, Section 5.2), under standard Lean axioms:

* Degree-two rays (`IsDegreeTwoRay`), double rays (`IsDoubleRay`), and finite trees with an
  attached degree-two ray (`IsTreeWithAttachedRay`), together with concrete witnesses (`hasse ℤ`
  and `natRayGraph`).
* End-count classification and branch-set finiteness: `IsDoubleRay` has exactly two ends
  (`G.GraphEnd ≃ Bool`, `Nat.card G.GraphEnd = 2`) and is not one-ended, whereas
  `IsTreeWithAttachedRay` is one-ended with finite branch-vertex set.
* Finite-distortion sufficiency for Theorem 1.7: `DN_LLY(hasse ℤ) = 1`, `DN_LLY(T) < ∞` for every
  double ray and every tree obtained from a finite tree by attaching a degree-two ray.
* Finite ball exhaustion (`exists_isTreeExhaustion_of_finite`) via `SimpleGraph.IsTree.ballFinset`.
* **Lemma 5.5**: a bounded zero-curvature positive edge weight is
  constant along any ray whose interior vertices have degree `2`, and if the initial vertex is a
  branch vertex (or non-leaf), the first ray edge is a tie in weighted degree.

## Source correspondence

Corresponds to Section 1 (Theorem 1.7) and Section 5.2 of the staged source paper
(`arXiv:2609.12125`):

* `\label{subsec:infinite-ends}`: `IsDegreeTwoRay`, `IsDoubleRay`, `IsTreeWithAttachedRay`,
  `IsDoubleRay.card_graphEnd`, `IsDoubleRay.not_isOneEnded`, `IsTreeWithAttachedRay.isOneEnded`,
  `IsTreeWithAttachedRay.finite_branchVertexSet`,
  `not_isDoubleRay_and_isTreeWithAttachedRay`.
* `\label{thm:ends-intro}` (sufficiency & end counts): `llyDistortion_hasse_int`,
  `llyDistortion_lt_top_of_isDoubleRay`, `llyDistortion_lt_top_of_isTreeWithAttachedRay`.
* `ballFinset` exhaustion helper: `exists_isTreeExhaustion_of_finite`.
* `\label{lem:ray-rigidity}`, `\label{eq:end-tie}`:
  `edgeWeightFun_const_of_degreeTwoRay_zero_curv`,
  `isTie_first_edge_of_not_isLeaf_degreeTwoRay`,
  `isTie_first_edge_of_isBranchVertex_degreeTwoRay`.

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 1. Degree-Two Rays, Double Rays, and Attached-Ray Trees -/

section RayAndDoubleRayDefs

variable {V W : Type*}

/-- A sequence `r : ℕ → V` is a *degree-two ray* in `G` if it is a ray in `G` whose vertices
all have degree `2` in `G`. -/
def IsDegreeTwoRay (G : SimpleGraph V) [G.LocallyFinite] (r : ℕ → V) : Prop :=
  G.IsRay r ∧ ∀ n : ℕ, G.degree (r n) = 2

lemma isDegreeTwoRay_def (G : SimpleGraph V) [G.LocallyFinite] (r : ℕ → V) :
    IsDegreeTwoRay G r = (G.IsRay r ∧ ∀ n : ℕ, G.degree (r n) = 2) := by rfl

@[simp, grind =]
lemma isDegreeTwoRay_iff (G : SimpleGraph V) [G.LocallyFinite] (r : ℕ → V) :
    IsDegreeTwoRay G r ↔ G.IsRay r ∧ ∀ n : ℕ, G.degree (r n) = 2 := Iff.rfl

lemma IsDegreeTwoRay.isRay {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ → V}
    (hr : IsDegreeTwoRay G r) : G.IsRay r :=
  ((isDegreeTwoRay_iff G r).1 hr).1

lemma IsDegreeTwoRay.degree_eq_two {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ → V}
    (hr : IsDegreeTwoRay G r) (n : ℕ) : G.degree (r n) = 2 :=
  ((isDegreeTwoRay_iff G r).1 hr).2 n

lemma IsDegreeTwoRay.not_isLeaf {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ → V}
    (hr : IsDegreeTwoRay G r) (n : ℕ) : ¬ G.IsLeaf (r n) := by
  rw [G.isLeaf_iff_degree_eq_one, hr.degree_eq_two n]
  decide

lemma IsDegreeTwoRay.not_isBranchVertex {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ → V}
    (hr : IsDegreeTwoRay G r) (n : ℕ) : ¬ G.IsBranchVertex (r n) := by
  rw [G.isBranchVertex_iff_three_le_degree, hr.degree_eq_two n]
  decide

private lemma neighborFinset_ray_succ_of_deg {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] {r : ℕ → V} (hr : G.IsRay r) (n : ℕ) (hdeg : G.degree (r (n + 1)) = 2) :
    G.neighborFinset (r (n + 1)) = {r n, r (n + 2)} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (G.mem_neighborFinset _ _).2 (hr.2 n).symm
    · exact (G.mem_neighborFinset _ _).2 (hr.2 (n + 1))
  · have hne : r n ≠ r (n + 2) := hr.1.ne (by omega)
    rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hdeg]

/-- A simple graph `G` is a *double ray* if it is isomorphic to the bi-infinite integer Hasse path
`SimpleGraph.hasse ℤ`. -/
def IsDoubleRay (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g hasse ℤ)

lemma isDoubleRay_def (G : SimpleGraph V) :
    IsDoubleRay G = Nonempty (G ≃g hasse ℤ) := by rfl

@[simp, grind =]
lemma isDoubleRay_iff (G : SimpleGraph V) :
    IsDoubleRay G ↔ Nonempty (G ≃g hasse ℤ) := Iff.rfl

theorem isDoubleRay_hasse_int : IsDoubleRay (hasse ℤ) :=
  ⟨Iso.refl⟩

theorem IsDoubleRay.isTree {G : SimpleGraph V} (h : IsDoubleRay G) : G.IsTree := by
  obtain ⟨φ⟩ := (isDoubleRay_iff G).1 h
  exact (Iso.isTree_iff φ).2 isTree_hasse_int

theorem IsDoubleRay.infinite {G : SimpleGraph V} (h : IsDoubleRay G) : Infinite V := by
  obtain ⟨φ⟩ := (isDoubleRay_iff G).1 h
  exact Infinite.of_injective φ.symm φ.symm.injective

private lemma degree_hasse_int (a : ℤ) : (hasse ℤ).degree a = 2 := by
  classical
  have hmem : ∀ b : ℤ,
      b ∈ (hasse ℤ).neighborFinset a ↔ b ∈ ({a + 1, a - 1} : Finset ℤ) := by
    intro b
    simp only [mem_neighborFinset, adj_hasse_int_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← card_neighborFinset_eq_degree, Finset.ext hmem, Finset.card_pair (by omega)]

theorem IsDoubleRay.degree_eq_two {G : SimpleGraph V} [G.LocallyFinite]
    (h : IsDoubleRay G) (v : V) : G.degree v = 2 := by
  obtain ⟨φ⟩ := (isDoubleRay_iff G).1 h
  rw [← φ.degree_eq v, degree_hasse_int (φ v)]

theorem IsDoubleRay.branchVertexSet_eq_empty {G : SimpleGraph V} [G.LocallyFinite]
    (h : IsDoubleRay G) : G.branchVertexSet = ∅ := by
  ext v
  simp only [mem_branchVertexSet_iff, isBranchVertex_iff_three_le_degree, h.degree_eq_two v,
    Set.mem_empty_iff_false, iff_false]
  decide

private lemma hasse_int_componentComplMk_add {K : Set ℤ} (a : ℤ) :
    ∀ (d : ℕ) (havoid : ∀ j : ℕ, j ≤ d → a + (j : ℤ) ∉ K),
      (hasse ℤ).componentComplMk (by simpa using havoid 0 (Nat.zero_le d)) =
        (hasse ℤ).componentComplMk (havoid d le_rfl)
  | 0, _ => by
    have hmk : ∀ {x y : ℤ} (hxy : x = y) (hx : x ∉ K) (hy : y ∉ K),
        (hasse ℤ).componentComplMk hx = (hasse ℤ).componentComplMk hy := by
      rintro x y rfl _ _; rfl
    exact hmk (by simp) _ _
  | d + 1, havoid =>
    (hasse_int_componentComplMk_add a d (fun j hj ↦ havoid j (by omega))).trans
      ((hasse ℤ).componentComplMk_eq_of_adj _ _
        (adj_hasse_int_iff.2 (.inl (by push_cast; omega))))

private lemma hasse_int_componentComplMk_of_interval {K : Set ℤ} {x y : ℤ}
    (havoid : ∀ z : ℤ, min x y ≤ z → z ≤ max x y → z ∉ K) :
    (hasse ℤ).componentComplMk (havoid x (min_le_left _ _) (le_max_left _ _)) =
      (hasse ℤ).componentComplMk (havoid y (min_le_right _ _) (le_max_right _ _)) := by
  rcases le_total x y with hxy | hyx
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hxy)
    have hEq : y = x + (d : ℤ) := by omega
    subst hEq
    exact hasse_int_componentComplMk_add x d fun j hj ↦ havoid _ (by omega) (by omega)
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hyx)
    have hEq : x = y + (d : ℤ) := by omega
    subst hEq
    exact (hasse_int_componentComplMk_add y d fun j hj ↦ havoid _ (by omega) (by omega)).symm

private lemma hasse_int_end_eq_pos_or_neg (ω : (hasse ℤ).GraphEnd) :
    ω = hasseIntPosRay.toEnd ∨ ω = hasseIntNegRay.toEnd := by
  induction ω using GraphEnd.ind with
  | h r =>
    rcases adj_hasse_int_iff.1 (r.adj 0) with hup | hdn
    · left
      have hstep : ∀ n : ℕ, r.1 (n + 1) = r.1 n + 1 := by
        intro n
        induction n with
        | zero => exact hup.symm
        | succ n ih =>
          rcases adj_hasse_int_iff.1 (r.adj (n + 1)) with h1 | h1
          · exact h1.symm
          · exfalso
            have heq : r.1 (n + 2) = r.1 n := by
              have : n + 2 = n + 1 + 1 := rfl
              rw [this]; omega
            have := r.injective heq
            omega
      have hval : ∀ n : ℕ, r.1 n = r.1 0 + (n : ℤ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [hstep n, ih]; push_cast; omega
      rw [Ray.toEnd_eq_iff]
      intro K hK
      obtain ⟨B, hB⟩ := (hK.insert (0 : ℤ)).bddAbove
      obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent hK
      obtain ⟨N₂, hN₂⟩ := hasseIntPosRay.eventually_mem_endComponent hK
      let m : ℕ := max (max N₁ N₂) (max (B - r.1 0 + 1).toNat (B + 1).toNat)
      have hm₁ : N₁ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
      have hm₂ : N₂ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
      have hm₃ : (B - r.1 0 + 1).toNat ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
      have hm₄ : (B + 1).toNat ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
      obtain ⟨_, hc1⟩ := hN₁ m hm₁
      obtain ⟨_, hc2⟩ := hN₂ m hm₂
      have hrm : B < r.1 m := by rw [hval m]; omega
      have hpm : B < hasseIntPosRay.1 m := by change B < (m : ℤ); omega
      have hmid := hasse_int_componentComplMk_of_interval (K := K)
        (x := r.1 m) (y := hasseIntPosRay.1 m) fun z hz1 _ hmem ↦ by
          have hzB : z ≤ B := hB (Set.mem_insert_of_mem _ hmem)
          omega
      exact hc1.symm.trans (hmid.trans hc2)
    · right
      have hstep : ∀ n : ℕ, r.1 (n + 1) = r.1 n - 1 := by
        intro n
        induction n with
        | zero => omega
        | succ n ih =>
          rcases adj_hasse_int_iff.1 (r.adj (n + 1)) with h1 | h1
          · exfalso
            have heq : r.1 (n + 2) = r.1 n := by
              have : n + 2 = n + 1 + 1 := rfl
              rw [this]; omega
            have := r.injective heq
            omega
          · omega
      have hval : ∀ n : ℕ, r.1 n = r.1 0 - (n : ℤ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [hstep n, ih]; push_cast; omega
      rw [Ray.toEnd_eq_iff]
      intro K hK
      obtain ⟨B, hB⟩ := (hK.insert (0 : ℤ)).bddBelow
      obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent hK
      obtain ⟨N₂, hN₂⟩ := hasseIntNegRay.eventually_mem_endComponent hK
      let m : ℕ := max (max N₁ N₂) (max (r.1 0 - B + 1).toNat (-B + 1).toNat)
      have hm₁ : N₁ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
      have hm₂ : N₂ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
      have hm₃ : (r.1 0 - B + 1).toNat ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
      have hm₄ : (-B + 1).toNat ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
      obtain ⟨_, hc1⟩ := hN₁ m hm₁
      obtain ⟨_, hc2⟩ := hN₂ m hm₂
      have hrm : r.1 m < B := by rw [hval m]; omega
      have hnm : hasseIntNegRay.1 m < B := by change -(m : ℤ) < B; omega
      have hmid := hasse_int_componentComplMk_of_interval (K := K)
        (x := r.1 m) (y := hasseIntNegRay.1 m) fun z _ hz2 hmem ↦ by
          have hBz : B ≤ z := hB (Set.mem_insert_of_mem _ hmem)
          omega
      exact hc1.symm.trans (hmid.trans hc2)

private lemma endComponent_mapRay_eq {G : SimpleGraph V} {H : SimpleGraph W} (ψ : G ≃g H)
    {s₁ s₂ : G.Ray} {K : Set W} (hK : K.Finite)
    (hcomp : s₁.endComponent (hK.preimage ψ.injective.injOn) =
      s₂.endComponent (hK.preimage ψ.injective.injOn)) :
    (ψ.mapRay s₁).endComponent hK = (ψ.mapRay s₂).endComponent hK := by
  let L : Set V := ψ ⁻¹' K
  have hL : L.Finite := hK.preimage ψ.injective.injOn
  obtain ⟨N₁, hN₁⟩ := s₁.eventually_mem_endComponent hL
  obtain ⟨N₂, hN₂⟩ := s₂.eventually_mem_endComponent hL
  obtain ⟨M₁, hM₁⟩ := (ψ.mapRay s₁).eventually_mem_endComponent hK
  obtain ⟨M₂, hM₂⟩ := (ψ.mapRay s₂).eventually_mem_endComponent hK
  let m : ℕ := max (max N₁ N₂) (max M₁ M₂)
  obtain ⟨_, hc1⟩ := hN₁ m (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨_, hc2⟩ := hcomp ▸ hN₂ m (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨_, hd1⟩ := hM₁ m (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨_, hd2⟩ := hM₂ m (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨p⟩ := ConnectedComponent.exact (hc1.trans hc2.symm)
  let f : G.induce Lᶜ →g H.induce Kᶜ :=
    { toFun := fun v ↦ ⟨ψ v.1, fun hmem ↦ v.2 hmem⟩
      map_rel' := fun hadj ↦ ψ.map_adj_iff.2 hadj }
  have hreach : (H.induce Kᶜ).Reachable ⟨(ψ.mapRay s₁).1 m, _⟩ ⟨(ψ.mapRay s₂).1 m, _⟩ :=
    (p.map f).reachable
  exact hd1.symm.trans ((ConnectedComponent.sound hreach).trans hd2)

private lemma rayEquiv_mapRay_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (r₁ r₂ : G.Ray) :
    H.RayEquiv (φ.mapRay r₁) (φ.mapRay r₂) ↔ G.RayEquiv r₁ r₂ := by
  constructor
  · intro heq K hK
    have h1 : (φ.symm.mapRay (φ.mapRay r₁)).endComponent hK =
        (φ.symm.mapRay (φ.mapRay r₂)).endComponent hK :=
      endComponent_mapRay_eq φ.symm hK (heq (hK.preimage φ.symm.injective.injOn))
    have heq₁ : φ.symm.mapRay (φ.mapRay r₁) = r₁ := Subtype.ext (funext fun n ↦ by simp)
    have heq₂ : φ.symm.mapRay (φ.mapRay r₂) = r₂ := Subtype.ext (funext fun n ↦ by simp)
    rwa [heq₁, heq₂] at h1
  · intro heq K hK
    exact endComponent_mapRay_eq φ hK (heq (hK.preimage φ.injective.injOn))

private noncomputable def graphEndEquivOfIso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.GraphEnd ≃ H.GraphEnd where
  toFun := Quotient.map φ.mapRay fun r₁ r₂ h ↦
    (rayEquiv_mapRay_iff φ r₁ r₂).2 h
  invFun := Quotient.map φ.symm.mapRay fun s₁ s₂ h ↦
    (rayEquiv_mapRay_iff φ.symm s₁ s₂).2 h
  left_inv ω := by
    induction ω using GraphEnd.ind with
    | h r =>
      change (φ.symm.mapRay (φ.mapRay r)).toEnd = r.toEnd
      congr 1
      exact Subtype.ext (funext fun n ↦ by simp)
  right_inv ω := by
    induction ω using GraphEnd.ind with
    | h s =>
      change (φ.mapRay (φ.symm.mapRay s)).toEnd = s.toEnd
      congr 1
      exact Subtype.ext (funext fun n ↦ by simp)

private noncomputable def hasseIntGraphEndEquivBool : (hasse ℤ).GraphEnd ≃ Bool :=
  have hne : hasseIntPosRay.toEnd ≠ hasseIntNegRay.toEnd := fun heq ↦
    not_rayEquiv_hasseIntPosRay_hasseIntNegRay (Ray.toEnd_eq_iff.1 heq)
  { toFun := fun ω ↦ @decide (ω = hasseIntPosRay.toEnd) (Classical.propDecidable _)
    invFun := fun b ↦ if b then hasseIntPosRay.toEnd else hasseIntNegRay.toEnd
    left_inv := fun ω ↦ by
      rcases hasse_int_end_eq_pos_or_neg ω with rfl | rfl
      · simp
      · have hne' : hasseIntNegRay.toEnd ≠ hasseIntPosRay.toEnd := hne.symm
        simp [hne']
    right_inv := fun b ↦ by
      cases b <;> simp [hne.symm] }

theorem IsDoubleRay.nonempty_graphEnd_equiv_bool {G : SimpleGraph V} (h : IsDoubleRay G) :
    Nonempty (G.GraphEnd ≃ Bool) := by
  obtain ⟨φ⟩ := (isDoubleRay_iff G).1 h
  exact ⟨(graphEndEquivOfIso φ).trans hasseIntGraphEndEquivBool⟩

theorem IsDoubleRay.card_graphEnd {G : SimpleGraph V} (h : IsDoubleRay G) :
    Nat.card G.GraphEnd = 2 := by
  obtain ⟨e⟩ := h.nonempty_graphEnd_equiv_bool
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem IsDoubleRay.not_isOneEnded {G : SimpleGraph V} (h : IsDoubleRay G) :
    ¬ G.IsOneEnded := by
  intro hone
  obtain ⟨φ⟩ := (isDoubleRay_iff G).1 h
  have hsubG := (isOneEnded_iff_nonempty_and_subsingleton.1 hone).2
  have hsubZ : Subsingleton (hasse ℤ).GraphEnd :=
    (graphEndEquivOfIso φ).symm.injective.subsingleton
  exact not_isOneEnded_hasse_int
    (isOneEnded_iff_nonempty_and_subsingleton.2 ⟨⟨hasseIntPosRay.toEnd⟩, hsubZ⟩)

/-- A locally finite graph `T` is a *finite tree with an attached degree-two ray* if its vertices
decompose as `K ∪ Set.range r` where `K` is finite and induces a tree, `r` is a degree-two ray
in `T`, and `K ∩ Set.range r = {r 0}`. -/
def IsTreeWithAttachedRay (T : SimpleGraph V) [T.LocallyFinite] : Prop :=
  ∃ (K : Set V) (r : ℕ → V),
    K.Finite ∧ (T.induce K).IsTree ∧ IsDegreeTwoRay T r ∧
      K ∪ Set.range r = Set.univ ∧ K ∩ Set.range r = {r 0}

lemma isTreeWithAttachedRay_def (T : SimpleGraph V) [T.LocallyFinite] :
    IsTreeWithAttachedRay T =
      (∃ (K : Set V) (r : ℕ → V),
        K.Finite ∧ (T.induce K).IsTree ∧ IsDegreeTwoRay T r ∧
          K ∪ Set.range r = Set.univ ∧ K ∩ Set.range r = {r 0}) := by rfl

@[simp, grind =]
lemma isTreeWithAttachedRay_iff (T : SimpleGraph V) [T.LocallyFinite] :
    IsTreeWithAttachedRay T ↔
      ∃ (K : Set V) (r : ℕ → V),
        K.Finite ∧ (T.induce K).IsTree ∧ IsDegreeTwoRay T r ∧
          K ∪ Set.range r = Set.univ ∧ K ∩ Set.range r = {r 0} := Iff.rfl

theorem isTreeWithAttachedRay_natRayGraph : IsTreeWithAttachedRay natRayGraph := by
  refine ⟨{0, 1}, fun n ↦ n + 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.finite_singleton (1 : ℕ)).insert 0
  · refine ⟨(connected_iff _).2 ⟨?_, ⟨⟨0, by simp⟩⟩⟩,
        isTree_natRayGraph.isAcyclic.induce {0, 1}⟩
    have hadj01 : (natRayGraph.induce ({0, 1} : Set ℕ)).Adj ⟨0, by simp⟩ ⟨1, by simp⟩ :=
      (natRayGraph_adj 0 1).2 (Or.inl rfl)
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact .refl _
    · exact hadj01.reachable
    · exact hadj01.symm.reachable
    · exact .refl _
  · refine (isDegreeTwoRay_iff _ _).2
      ⟨⟨fun _ _ h ↦ by dsimp only at h; omega, fun n ↦ (natRayGraph_adj _ _).2 (Or.inl rfl)⟩,
       fun n ↦ natRayGraph_degree_succ n⟩
  · ext n
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Set.mem_univ, iff_true]
    cases n with
    | zero => exact Or.inl (Or.inl rfl)
    | succ n => exact Or.inr ⟨n, rfl⟩
  · ext n
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨rfl | rfl, m, hm⟩
      · omega
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, 0, rfl⟩

theorem IsTreeWithAttachedRay.isOneEnded {T : SimpleGraph V} [T.LocallyFinite]
    (h : IsTreeWithAttachedRay T) : T.IsOneEnded := by
  classical
  obtain ⟨K, r, hK, _, hr_deg2, huniv, hinter⟩ := (isTreeWithAttachedRay_iff T).1 h
  let rRay : T.Ray := ⟨r, hr_deg2.isRay⟩
  have hr0_mem : r 0 ∈ K := by
    have h0 : r 0 ∈ K ∩ Set.range r := by rw [hinter]; rfl
    exact h0.1
  rw [isOneEnded_iff_nonempty_and_subsingleton]
  refine ⟨⟨rRay.toEnd⟩, ⟨fun ω₁ ω₂ ↦ ?_⟩⟩
  suffices huniq : ∀ ω : T.GraphEnd, ω = rRay.toEnd from (huniq ω₁).trans (huniq ω₂).symm
  intro ω
  induction ω using GraphEnd.ind with
  | h q =>
    obtain ⟨N, hN⟩ := q.eventually_notMem_of_finite hK
    have hidx : ∀ n ≥ N, ∃ k : ℕ, 1 ≤ k ∧ q.1 n = r k := by
      intro n hn
      have hmem : q.1 n ∈ Set.range r := (huniv ▸ Set.mem_univ _).resolve_left (hN n hn)
      obtain ⟨k, hk⟩ := hmem
      have hk0 : k ≠ 0 := by rintro rfl; exact hN n hn (hk ▸ hr0_mem)
      exact ⟨k, Nat.one_le_iff_ne_zero.2 hk0, hk.symm⟩
    have hno_down : ∀ n ≥ N, ∀ k, 1 ≤ k → q.1 n = r k → q.1 (n + 1) ≠ r (k - 1) := by
      intro n hn k hk hqn hqn1
      have hdown : ∀ j ≤ k, q.1 (n + j) = r (k - j) := by
        intro j
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          intro hjk
          rcases j with _ | j
          · simpa using hqn
          · rcases j with _ | j
            · simpa using hqn1
            · have hjm : q.1 (n + j) = r (k - j) := ih j (by omega) (by omega)
              have hjm1 : q.1 (n + j + 1) = r (k - j - 1) := ih (j + 1) (by omega) (by omega)
              have hpos : 1 ≤ k - j - 1 := by omega
              obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
              have hnbr := neighborFinset_ray_succ_of_deg hr_deg2.isRay m
                (hm ▸ hr_deg2.degree_eq_two (m + 1))
              have hadj : q.1 (n + j + 2) ∈ T.neighborFinset (r (m + 1)) :=
                (T.mem_neighborFinset _ _).2 (hm ▸ hjm1 ▸ q.adj (n + j + 1))
              rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hadj
              rcases hadj with hup | hdn
              · rw [show n + (j + 1 + 1) = n + j + 2 by ring, hup]; congr 1; omega
              · exfalso
                have hcontra : q.1 (n + j + 2) = q.1 (n + j) := by
                  rw [hdn, hjm]; congr 1; omega
                have := q.injective hcontra
                omega
      have hit0 := hdown k le_rfl
      rw [Nat.sub_self] at hit0
      exact hN (n + k) (by omega) (hit0 ▸ hr0_mem)
    have hstep_up : ∀ n ≥ N, ∀ k, 1 ≤ k → q.1 n = r k → q.1 (n + 1) = r (k + 1) := by
      intro n hn k hk hqn
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
      have hnbr := neighborFinset_ray_succ_of_deg hr_deg2.isRay m
        (hm ▸ hr_deg2.degree_eq_two (m + 1))
      have hadj : q.1 (n + 1) ∈ T.neighborFinset (r (m + 1)) :=
        (T.mem_neighborFinset _ _).2 (hm ▸ hqn ▸ q.adj n)
      rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hadj
      rcases hadj with hdn | hup
      · exact False.elim (hno_down n hn k hk hqn (by rw [hdn, hm]; rfl))
      · rw [hup, hm]
    obtain ⟨k₀, hk₀, hqN⟩ := hidx N le_rfl
    have htail : ∀ d : ℕ, q.1 (N + d) = r (k₀ + d) := by
      intro d
      induction d with
      | zero => simpa using hqN
      | succ d ih =>
        rw [← add_assoc, hstep_up (N + d) (by omega) (k₀ + d) (by omega) ih, add_assoc]
    rw [Ray.toEnd_eq_iff]
    intro S hS
    obtain ⟨M₁, hM₁⟩ := q.eventually_mem_endComponent hS
    obtain ⟨M₂, hM₂⟩ := rRay.eventually_mem_endComponent hS
    let m : ℕ := max (N + M₂) (max M₁ M₂)
    have hm_N : N ≤ m := le_trans (Nat.le_add_right _ _) (le_max_left _ _)
    have hm_M1 : M₁ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm_NM2 : N + M₂ ≤ m := le_max_left _ _
    obtain ⟨hqm_not, hcm1⟩ := hM₁ m hm_M1
    have hm_eq : q.1 m = r (k₀ + (m - N)) := by
      have := htail (m - N)
      rwa [Nat.add_sub_cancel' hm_N] at this
    have hk_ge : M₂ ≤ k₀ + (m - N) := by omega
    obtain ⟨hrm_not, hcm2⟩ := hM₂ (k₀ + (m - N)) hk_ge
    have hmk_eq : ∀ {x y : V} (hxy : x = y) (hx : x ∉ S) (hy : y ∉ S),
        T.componentComplMk hx = T.componentComplMk hy := by
      rintro x y rfl _ _; rfl
    exact hcm1.symm.trans ((hmk_eq hm_eq hqm_not hrm_not).trans hcm2)

theorem IsTreeWithAttachedRay.finite_branchVertexSet {T : SimpleGraph V} [T.LocallyFinite]
    (h : IsTreeWithAttachedRay T) : T.branchVertexSet.Finite := by
  obtain ⟨K, r, hK, _, hr_deg2, huniv, _⟩ := (isTreeWithAttachedRay_iff T).1 h
  refine hK.subset fun v hv ↦ ?_
  have hU : v ∈ K ∪ Set.range r := huniv ▸ Set.mem_univ v
  rcases hU with hvK | ⟨n, rfl⟩
  · exact hvK
  · exact False.elim (hr_deg2.not_isBranchVertex n hv)

theorem not_isDoubleRay_and_isTreeWithAttachedRay {T : SimpleGraph V} [T.LocallyFinite] :
    ¬ (IsDoubleRay T ∧ IsTreeWithAttachedRay T) := fun ⟨hdr, hatt⟩ ↦
  hdr.not_isOneEnded hatt.isOneEnded

end RayAndDoubleRayDefs

/-! ### 2. Distortion Sufficiency for Double Rays and Attached-Ray Trees -/

section EndDistortionSufficiency

variable {V : Type*}

private lemma hasse_int_const_one_admissible :
    IsAdmissibleWeight (hasse ℤ) (fun _ ↦ 1) := by
  rw [isAdmissibleWeight_iff]
  refine ⟨(hasse ℤ).isPosEdgeSetWeight_const zero_lt_one, fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : (hasse ℤ).Adj x y := he
    rw [(hasse ℤ).edgeWeightedLinLuYau_mk _ hxy,
      treeLike_curvature_formula ((hasse ℤ).isPosEdgeSetWeight_const zero_lt_one)
        ((hasse ℤ).isTreeLikeEdge_of_isAcyclic isTree_hasse_int.isAcyclic hxy),
      (hasse ℤ).edgeWeightFun_const_one hxy, (hasse ℤ).edgeWeightedDegree_const_one,
      (hasse ℤ).edgeWeightedDegree_const_one, degree_hasse_int x, degree_hasse_int y]
    norm_num

theorem llyDistortion_hasse_int : llyDistortion (hasse ℤ) = 1 := by
  refine le_antisymm ?_ (one_le_llyDistortion (hasse ℤ))
  have hadj : (hasse ℤ).Adj 0 1 := adj_hasse_int_iff.2 (Or.inl rfl)
  have hne : Nonempty (hasse ℤ).edgeSet := ⟨⟨s(0, 1), hadj⟩⟩
  have hrange : Set.range (fun _ : (hasse ℤ).edgeSet ↦ (1 : ℝ)) = {1} := Set.range_const
  have hdist : weightDistortion (hasse ℤ) (fun _ ↦ 1) = 1 := by
    rw [weightDistortion_of_bddAbove_pos_sInf (by rw [hrange]; exact bddAbove_singleton)
      (by rw [hrange, csInf_singleton]; exact zero_lt_one),
      hrange, csSup_singleton, csInf_singleton, div_one]
    rfl
  exact hdist ▸ llyDistortion_le_of_admissible hasse_int_const_one_admissible

theorem IsDoubleRay.llyDistortion_eq_one {T : SimpleGraph V} [T.LocallyFinite]
    (h : IsDoubleRay T) : llyDistortion T = 1 := by
  obtain ⟨φ⟩ := (isDoubleRay_iff T).1 h
  rw [llyDistortion_eq_of_iso φ, llyDistortion_hasse_int]

theorem llyDistortion_lt_top_of_isDoubleRay {T : SimpleGraph V} [T.LocallyFinite]
    (h : IsDoubleRay T) : llyDistortion T < ⊤ := by
  rw [h.llyDistortion_eq_one]
  exact EReal.coe_lt_top 1

private def rayWalk {G : SimpleGraph V} {r : ℕ → V} (hr : G.IsRay r) :
    ∀ k : ℕ, G.Walk (r 0) (r k)
  | 0 => .nil
  | k + 1 => (rayWalk hr k).concat (hr.2 k)

private lemma rayWalk_length {G : SimpleGraph V} {r : ℕ → V} (hr : G.IsRay r) (k : ℕ) :
    (rayWalk hr k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rayWalk, ih]

private lemma rayWalk_support {G : SimpleGraph V} {r : ℕ → V} (hr : G.IsRay r) (k : ℕ) :
    (rayWalk hr k).support = (List.range (k + 1)).map r := by
  induction k with
  | zero => simp [rayWalk]
  | succ k ih =>
    simp [rayWalk, ih, List.range_succ, List.append_assoc]

private lemma rayWalk_isPath {G : SimpleGraph V} {r : ℕ → V} (hr : G.IsRay r) (k : ℕ) :
    (rayWalk hr k).IsPath := by
  rw [Walk.isPath_def, rayWalk_support hr k]
  exact List.nodup_range.map hr.1

theorem llyDistortion_lt_top_of_isTreeWithAttachedRay {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hatt : IsTreeWithAttachedRay T) : llyDistortion T < ⊤ := by
  classical
  obtain ⟨K, r, hK_fin, hK_tree, hr_deg2, huniv, hinter⟩ := (isTreeWithAttachedRay_iff T).1 hatt
  have hr0_mem : r 0 ∈ K := by
    have h0 : r 0 ∈ K ∩ Set.range r := by rw [hinter]; rfl
    exact h0.1
  have hr_not_K : ∀ k : ℕ, k ≠ 0 → r k ∉ K := fun k hk hmem ↦ by
    have hmem' : r k ∈ K ∩ Set.range r := ⟨hmem, k, rfl⟩
    rw [hinter, Set.mem_singleton_iff] at hmem'
    exact hk (hr_deg2.isRay.1 hmem')
  have hcard0 : (T.neighborFinset (r 0)).card = 2 := by
    rw [T.card_neighborFinset_eq_degree, hr_deg2.degree_eq_two 0]
  have hr1_mem : r 1 ∈ T.neighborFinset (r 0) :=
    (T.mem_neighborFinset _ _).2 (hr_deg2.isRay.2 0)
  have herase_pos : 0 < ((T.neighborFinset (r 0)).erase (r 1)).card := by
    rw [Finset.card_erase_of_mem hr1_mem, hcard0]
    decide
  obtain ⟨v, hv_mem⟩ := Finset.card_pos.1 herase_pos
  have hvr1 : v ≠ r 1 := (Finset.mem_erase.1 hv_mem).1
  have hvr0_adj : T.Adj (r 0) v := (T.mem_neighborFinset _ _).1 (Finset.mem_erase.1 hv_mem).2
  have hnbr0 : T.neighborFinset (r 0) = {v, r 1} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (T.mem_neighborFinset _ _).2 hvr0_adj
      · exact hr1_mem
    · rw [Finset.card_pair hvr1, hcard0]
  have hv_K : v ∈ K := by
    by_contra hv_not_K
    have hv_range : v ∈ Set.range r := (huniv ▸ Set.mem_univ v).resolve_left hv_not_K
    obtain ⟨k, rfl⟩ := hv_range
    have hk0 : k ≠ 0 := fun h ↦ hv_not_K (h ▸ hr0_mem)
    have hk1 : k ≠ 1 := fun h ↦ hvr1 (congrArg r h)
    have hk2 : 2 ≤ k := by omega
    have hdist1 : T.dist (r 0) (r k) = 1 := dist_eq_one_iff_adj.2 hvr0_adj
    have hdistk : T.dist (r 0) (r k) = k := by
      rw [hT.dist_eq_length_of_isPath (rayWalk_isPath hr_deg2.isRay k), rayWalk_length]
    omega
  have hK_bdry : ∀ x ∈ K, x ≠ r 0 → T.neighborSet x ⊆ K := by
    intro x hxK hxr0 y hxy
    by_contra hy_not_K
    have hy_range : y ∈ Set.range r := (huniv ▸ Set.mem_univ y).resolve_left hy_not_K
    obtain ⟨k, rfl⟩ := hy_range
    have hk0 : k ≠ 0 := fun h ↦ hy_not_K (h ▸ hr0_mem)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hnbr := neighborFinset_ray_succ_of_deg hr_deg2.isRay m (hr_deg2.degree_eq_two (m + 1))
    have hx_mem : x ∈ T.neighborFinset (r (m + 1)) := (T.mem_neighborFinset _ _).2 hxy.symm
    rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    have hx_range : x ∈ Set.range r := by
      rcases hx_mem with rfl | rfl
      · exact ⟨m, rfl⟩
      · exact ⟨m + 2, rfl⟩
    have hx_inter : x ∈ K ∩ Set.range r := ⟨hxK, hx_range⟩
    rw [hinter, Set.mem_singleton_iff] at hx_inter
    exact hxr0 hx_inter
  let e₀ : T.edgeSet := ⟨s(v, r 0), hvr0_adj.symm⟩
  let w₀ : T.edgeSet → ℝ := fun e ↦ if e = e₀ then 1 / 2 else 1
  have hw₀ : T.IsPosEdgeSetWeight w₀ := (T.isPosEdgeSetWeight_iff _).2 fun e ↦ by
    dsimp only [w₀]
    split_ifs <;> norm_num
  obtain ⟨w, hw_pos, hw_pres, hw_curv⟩ :=
    exists_rooted_tree_extension hr0_mem hK_fin hK_tree hK_bdry hw₀
  have hwe0 : w e₀ = 1 / 2 := by
    have hp : r 0 ∈ e₀.1 ∨ ¬ ∀ z ∈ e₀.1, z ∈ K := Or.inl (Sym2.mem_mk_right v (r 0))
    rw [hw_pres e₀ hp]
    simp [w₀]
  have hw_ray : ∀ k : ℕ, w ⟨s(r k, r (k + 1)), hr_deg2.isRay.2 k⟩ = 1 := by
    intro k
    let ek : T.edgeSet := ⟨s(r k, r (k + 1)), hr_deg2.isRay.2 k⟩
    have hp : r 0 ∈ ek.1 ∨ ¬ ∀ z ∈ ek.1, z ∈ K := by
      cases k with
      | zero => exact Or.inl (Sym2.mem_mk_left (r 0) (r 1))
      | succ k => exact Or.inr fun hall ↦
          hr_not_K (k + 1) (Nat.succ_ne_zero k) (hall _ (Sym2.mem_mk_left _ _))
    have hne : ek ≠ e₀ := fun heq ↦ by
      have hmem : r (k + 1) ∈ e₀.1 := heq ▸ Sym2.mem_mk_right (r k) (r (k + 1))
      simp only [e₀, Sym2.mem_iff] at hmem
      rcases hmem with h1 | h2
      · exact hr_not_K (k + 1) (Nat.succ_ne_zero k) (h1 ▸ hv_K)
      · exact hr_not_K (k + 1) (Nat.succ_ne_zero k) (h2 ▸ hr0_mem)
    rw [hw_pres ek hp]
    simp [w₀, hne]
  have hcurv_ray : ∀ k : ℕ, 0 ≤ T.weightedLinLuYau w (r k) (r (k + 1)) := by
    intro k
    have hadj := hr_deg2.isRay.2 k
    rw [treeLike_curvature_nonneg_iff hw_pos (T.isTreeLikeEdge_of_isAcyclic hT.isAcyclic hadj),
      T.edgeWeightFun_of_adj w hadj, hw_ray k]
    have hdeg_succ : T.edgeWeightedDegree w (r (k + 1)) = 2 := by
      rw [edgeWeightedDegree_def, neighborFinset_ray_succ_of_deg hr_deg2.isRay k
          (hr_deg2.degree_eq_two (k + 1)),
        Finset.sum_pair (hr_deg2.isRay.1.ne (by omega)),
        T.edgeWeightFun_symm w (r (k + 1)) (r k),
        T.edgeWeightFun_of_adj w (hr_deg2.isRay.2 k),
        T.edgeWeightFun_of_adj w (hr_deg2.isRay.2 (k + 1)), hw_ray k, hw_ray (k + 1)]
      norm_num
    have hdeg_k_le : T.edgeWeightedDegree w (r k) - 1 ≤ 1 := by
      cases k with
      | zero =>
        have hdeg0 : T.edgeWeightedDegree w (r 0) = 3 / 2 := by
          rw [edgeWeightedDegree_def, hnbr0, Finset.sum_pair hvr1,
            T.edgeWeightFun_symm w (r 0) v, T.edgeWeightFun_of_adj w hvr0_adj.symm,
            T.edgeWeightFun_of_adj w (hr_deg2.isRay.2 0), hwe0, hw_ray 0]
          norm_num
        linarith
      | succ k =>
        have hdeg_k : T.edgeWeightedDegree w (r (k + 1)) = 2 := by
          rw [edgeWeightedDegree_def, neighborFinset_ray_succ_of_deg hr_deg2.isRay k
              (hr_deg2.degree_eq_two (k + 1)),
            Finset.sum_pair (hr_deg2.isRay.1.ne (by omega)),
            T.edgeWeightFun_symm w (r (k + 1)) (r k),
            T.edgeWeightFun_of_adj w (hr_deg2.isRay.2 k),
            T.edgeWeightFun_of_adj w (hr_deg2.isRay.2 (k + 1)), hw_ray k, hw_ray (k + 1)]
          norm_num
        linarith
    rw [hdeg_succ]
    nlinarith
  have hadm : IsAdmissibleWeight T w := by
    rw [isAdmissibleWeight_iff]
    refine ⟨hw_pos, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : T.Adj x y := he
      rw [T.edgeWeightedLinLuYau_mk w hxy]
      by_cases hxyK : x ∈ K ∧ y ∈ K
      · exact hw_curv x hxyK.1 y hxyK.2 hxy
      · have h_on_ray : ∀ a b : V, T.Adj a b → a ∉ K →
            ∃ k : ℕ, s(a, b) = s(r k, r (k + 1)) := by
          intro a b hab haK
          obtain ⟨k, rfl⟩ : a ∈ Set.range r := (huniv ▸ Set.mem_univ a).resolve_left haK
          have hk0 : k ≠ 0 := fun h ↦ haK (h ▸ hr0_mem)
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hnbr := neighborFinset_ray_succ_of_deg hr_deg2.isRay m
            (hr_deg2.degree_eq_two (m + 1))
          have hb_mem : b ∈ T.neighborFinset (r (m + 1)) := (T.mem_neighborFinset _ _).2 hab
          rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hb_mem
          rcases hb_mem with rfl | rfl
          · exact ⟨m, Sym2.eq_swap⟩
          · exact ⟨m + 1, rfl⟩
        have hex : ∃ k : ℕ, s(x, y) = s(r k, r (k + 1)) := by
          by_cases hxK : x ∈ K
          · have hyK : y ∉ K := fun hy ↦ hxyK ⟨hxK, hy⟩
            obtain ⟨k, hk⟩ := h_on_ray y x hxy.symm hyK
            exact ⟨k, Sym2.eq_swap.trans hk⟩
          · exact h_on_ray x y hxy hxK
        obtain ⟨k, hsk⟩ := hex
        have heq : (⟨s(x, y), hxy⟩ : T.edgeSet) = ⟨s(r k, r (k + 1)), hr_deg2.isRay.2 k⟩ :=
          Subtype.ext hsk
        have hcurv_eq : T.weightedLinLuYau w x y = T.weightedLinLuYau w (r k) (r (k + 1)) := by
          rw [← T.edgeWeightedLinLuYau_mk w hxy, heq,
            T.edgeWeightedLinLuYau_mk w (hr_deg2.isRay.2 k)]
        rw [hcurv_eq]
        exact hcurv_ray k
  let E_K : Set T.edgeSet := {e : T.edgeSet | ∀ z ∈ e.1, z ∈ K}
  have hE_K_fin : E_K.Finite := by
    have : Finite K := hK_fin.to_subtype
    let f : K × K → Sym2 V := fun p ↦ s(p.1.1, p.2.1)
    have hsub : Subtype.val '' E_K ⊆ Set.range f := by
      rintro _ ⟨⟨s, hs⟩, hsK, rfl⟩
      induction s using Sym2.ind with
      | _ a b => exact ⟨(⟨a, hsK a (Sym2.mem_mk_left a b)⟩,
          ⟨b, hsK b (Sym2.mem_mk_right a b)⟩), rfl⟩
    exact ((Set.finite_range f).subset hsub).of_finite_image Subtype.val_injective.injOn
  have hw_out : ∀ e : T.edgeSet, e ∉ E_K → w e = 1 := by
    intro e he
    have hp : r 0 ∈ e.1 ∨ ¬ ∀ z ∈ e.1, z ∈ K := Or.inr he
    have hne : e ≠ e₀ := fun heq ↦ he (fun z hz ↦ by
      rw [heq] at hz
      simp only [e₀, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact hv_K
      · exact hr0_mem)
    rw [hw_pres e hp]
    simp [w₀, hne]
  have hrange_fin : (Set.range w).Finite := by
    refine ((hE_K_fin.image w).insert 1).subset ?_
    rintro _ ⟨e, rfl⟩
    by_cases he : e ∈ E_K
    · exact Set.mem_insert_of_mem _ ⟨e, he, rfl⟩
    · exact Set.mem_insert_iff.2 (Or.inl (hw_out e he))
  have hne_E : Nonempty T.edgeSet := ⟨⟨s(r 0, r 1), hr_deg2.isRay.2 0⟩⟩
  let s : Finset ℝ := hrange_fin.toFinset
  have hs_ne : s.Nonempty :=
    ⟨w ⟨s(r 0, r 1), hr_deg2.isRay.2 0⟩, hrange_fin.mem_toFinset.2 ⟨_, rfl⟩⟩
  obtain ⟨m, hm_mem, hm_le⟩ := Finset.exists_min_image s id hs_ne
  obtain ⟨e_min, rfl⟩ := hrange_fin.mem_toFinset.1 hm_mem
  have hinf_pos : 0 < sInf (Set.range w) :=
    lt_of_lt_of_le (hw_pos.pos e_min)
      (le_csInf (Set.range_nonempty w) fun y hy ↦ hm_le y (hrange_fin.mem_toFinset.2 hy))
  have hfin_w : weightDistortion T w < ⊤ :=
    weightDistortion_lt_top_iff.2 ⟨hrange_fin.bddAbove, hinf_pos⟩
  exact llyDistortion_lt_top_iff.2 ⟨w, hadm, hfin_w⟩

end EndDistortionSufficiency

/-! ### 3. Ball-Exhaustion Helper -/

section BallExhaustion

variable {V : Type*}

/-- Every nonempty locally finite tree `T` admits an exhaustion `U : ℕ → Set V` by finite induced
subtrees such that any prescribed finite vertex set `F` is contained in `U 0`. -/
theorem exists_isTreeExhaustion_of_finite {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (F : Finset V) :
    ∃ U : ℕ → Set V, IsTreeExhaustion T U ∧ (F : Set V) ⊆ U 0 := by
  classical
  obtain ⟨o⟩ := hT.connected.nonempty
  let R : ℕ := F.sup (T.vertexLength o)
  let U : ℕ → Set V := fun n ↦ (hT.ballFinset o (R + n) : Set V)
  have hU_mem : ∀ {n : ℕ} {v : V}, v ∈ U n ↔ T.vertexLength o v ≤ R + n := fun {n v} ↦ by
    simp [U]
  have hwalk_induce : ∀ (n : ℕ) {a b : V} (p : T.Walk a b),
      (∀ z ∈ p.support, z ∈ U n) →
      ∀ (ha : a ∈ U n) (hb : b ∈ U n), (T.induce (U n)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro n a b p
    induction p with
    | nil => intro _ ha hb; exact .refl _
    | @cons a m b ham q ih =>
      intro hsupp ha hb
      have hm : m ∈ U n := hsupp m (List.mem_cons_of_mem _ (Walk.start_mem_support q))
      have hadj : (T.induce (U n)).Adj ⟨a, ha⟩ ⟨m, hm⟩ := ham
      exact hadj.reachable.trans (ih (fun z hz ↦ hsupp z (List.mem_cons_of_mem _ hz)) hm hb)
  refine ⟨U, (isTreeExhaustion_iff T U).2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    exact Finset.finite_toSet _
  · intro n
    have ho : o ∈ U n := hU_mem.2 (by simp)
    refine ⟨(connected_iff _).2 ⟨?_, ⟨⟨o, ho⟩⟩⟩, hT.isAcyclic.induce (U n)⟩
    suffices hroot : ∀ v : U n, (T.induce (U n)).Reachable ⟨o, ho⟩ v from
      fun u v ↦ (hroot u).symm.trans (hroot v)
    rintro ⟨v, hv⟩
    refine hwalk_induce n (hT.uniquePath o v) (fun z hz ↦ ?_) ho hv
    exact hU_mem.2 (le_trans (hT.vertexLength_le_of_isAncestor hz) (hU_mem.1 hv))
  · intro m n hmn v hv
    exact hU_mem.2 (le_trans (hU_mem.1 hv) (Nat.add_le_add_left hmn R))
  · ext v
    simp only [Set.mem_iUnion, hU_mem, Set.mem_univ, iff_true]
    exact ⟨T.vertexLength o v, Nat.le_add_left _ _⟩
  · intro v hv
    exact hU_mem.2 (by simpa using Finset.le_sup (f := T.vertexLength o) hv)

end BallExhaustion

/-! ### 4. Rigidity Along a Degree-Two Ray (Lemma 5.5) -/

section RayRigidity

variable {V : Type*}

private lemma bernoulli_pow_ge (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 + (n : ℝ) * t ≤ (1 + t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 + t) ^ (n + 1) = (1 + t) ^ n * (1 + t) := by ring
    rw [h1]
    push_cast
    nlinarith [sq_nonneg t]

/-- **Lemma 5.5**: along any ray
`r 0, r 1, …` in a locally finite tree `T` with `T.degree (r j) = 2` for all `j ≥ 1`, any bounded
positive edge weight `w` having zero Lin–Lu–Yau curvature on every non-pendant edge is constant
along the ray: `w (r j, r (j + 1)) = w (r 0, r 1)` for all `j : ℕ`. -/
theorem edgeWeightFun_const_of_degreeTwoRay_zero_curv {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w)
    (hinf : 0 < sInf (Set.range w)) (hsup : BddAbove (Set.range w))
    (hzero : ∀ e : T.edgeSet, IsNonPendantEdge T e → T.edgeWeightedLinLuYau w e = 0)
    {r : ℕ → V} (hr : T.IsRay r) (hdeg : ∀ j ≥ 1, T.degree (r j) = 2) :
    ∀ j : ℕ, T.edgeWeightFun w (r j) (r (j + 1)) = T.edgeWeightFun w (r 0) (r 1) := by
  classical
  let a : ℕ → ℝ := fun j ↦ T.edgeWeightFun w (r j) (r (j + 1))
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦ T.edgeWeightFun_pos hw (hr.2 j)
  have hnot_leaf : ∀ j ≥ 1, ¬ T.IsLeaf (r j) := fun j hj ↦ by
    rw [T.isLeaf_iff_degree_eq_one, hdeg j hj]
    decide
  have hdeg_sum : ∀ j : ℕ,
      T.edgeWeightedDegree w (r (j + 1)) = a j + a (j + 1) := fun j ↦ by
    rw [edgeWeightedDegree_def, neighborFinset_ray_succ_of_deg hr j (hdeg (j + 1) (by omega)),
      Finset.sum_pair (hr.1.ne (by omega)), T.edgeWeightFun_symm w (r (j + 1)) (r j)]
  have hgeom : ∀ j : ℕ, a j * a (j + 2) = (a (j + 1)) ^ 2 := by
    intro j
    have hadj := hr.2 (j + 1)
    have hnp : IsNonPendantEdge T ⟨s(r (j + 1), r (j + 2)), hadj⟩ :=
      (isNonPendantEdge_mk_iff T hadj).2
        ⟨hnot_leaf (j + 1) (by omega), hnot_leaf (j + 2) (by omega)⟩
    have hz := hzero ⟨s(r (j + 1), r (j + 2)), hadj⟩ hnp
    rw [T.edgeWeightedLinLuYau_mk w hadj,
      treeLike_curvature_eq_zero_iff hw (T.isTreeLikeEdge_of_isAcyclic hT.isAcyclic hadj)] at hz
    have hd1 := hdeg_sum j
    have hd2 := hdeg_sum (j + 1)
    change (T.edgeWeightedDegree w (r (j + 1)) - a (j + 1)) *
      (T.edgeWeightedDegree w (r (j + 2)) - a (j + 1)) = (a (j + 1)) ^ 2 at hz
    rw [hd1, hd2] at hz
    linarith
  let ρ : ℝ := a 1 / a 0
  have hρ_pos : 0 < ρ := div_pos (ha_pos 1) (ha_pos 0)
  have ha_pow : ∀ j : ℕ, a j = a 0 * ρ ^ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j
      · simp
      · rcases j with _ | j
        · dsimp only [ρ]
          rw [zero_add, pow_one, mul_div_cancel₀ _ (ha_pos 0).ne']
        · have hj0 := ih j (by omega)
          have hj1 := ih (j + 1) (by omega)
          have hg := hgeom j
          rw [hj0, hj1] at hg
          have hne : a 0 * ρ ^ j ≠ 0 := (mul_pos (ha_pos 0) (pow_pos hρ_pos j)).ne'
          apply mul_left_cancel₀ hne
          calc (a 0 * ρ ^ j) * a (j + 2)
              = (a 0 * ρ ^ (j + 1)) ^ 2 := hg
            _ = (a 0 * ρ ^ j) * (a 0 * ρ ^ (j + 2)) := by ring
  have hbb : BddBelow (Set.range w) := ⟨0, by rintro _ ⟨e, rfl⟩; exact hw.nonneg e⟩
  obtain ⟨M, hM⟩ := hsup
  have ha_bounds : ∀ j : ℕ, sInf (Set.range w) ≤ a j ∧ a j ≤ M := fun j ↦ by
    have heq : a j = w ⟨s(r j, r (j + 1)), hr.2 j⟩ := T.edgeWeightFun_of_adj w (hr.2 j)
    rw [heq]
    exact ⟨csInf_le hbb ⟨_, rfl⟩, hM ⟨_, rfl⟩⟩
  have hρ_le : ρ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have ht : 0 < ρ - 1 := sub_pos.2 hgt
    obtain ⟨N, hN⟩ := exists_nat_gt (M / (a 0 * (ρ - 1)))
    have hbern := bernoulli_pow_ge N ht.le
    have h1 : 1 + (N : ℝ) * (ρ - 1) ≤ ρ ^ N := by simpa [add_sub_cancel] using hbern
    have hupper := (ha_bounds N).2
    rw [ha_pow N] at hupper
    have hle' : a 0 * (1 + (N : ℝ) * (ρ - 1)) ≤ M :=
      (mul_le_mul_of_nonneg_left h1 (ha_pos 0).le).trans hupper
    have hgt' : M < a 0 * (N : ℝ) * (ρ - 1) := by
      rw [div_lt_iff₀ (mul_pos (ha_pos 0) ht)] at hN
      linarith
    linarith [ha_pos 0]
  have hρ_ge : 1 ≤ ρ := by
    by_contra hlt
    push Not at hlt
    have hinv_gt : 1 < ρ⁻¹ := one_lt_inv₀ hρ_pos |>.2 hlt
    have ht : 0 < ρ⁻¹ - 1 := sub_pos.2 hinv_gt
    obtain ⟨N, hN⟩ := exists_nat_gt (a 0 / (sInf (Set.range w) * (ρ⁻¹ - 1)))
    have hbern := bernoulli_pow_ge N ht.le
    have h1 : 1 + (N : ℝ) * (ρ⁻¹ - 1) ≤ (ρ⁻¹) ^ N := by simpa [add_sub_cancel] using hbern
    have hlower := (ha_bounds N).1
    rw [ha_pow N] at hlower
    have hmul : sInf (Set.range w) * (ρ⁻¹) ^ N ≤ a 0 := by
      calc sInf (Set.range w) * (ρ⁻¹) ^ N
          ≤ (a 0 * ρ ^ N) * (ρ⁻¹) ^ N :=
              mul_le_mul_of_nonneg_right hlower (pow_nonneg (inv_nonneg.2 hρ_pos.le) N)
        _ = a 0 * (ρ * ρ⁻¹) ^ N := by rw [mul_assoc, ← mul_pow]
        _ = a 0 := by rw [mul_inv_cancel₀ hρ_pos.ne', one_pow, mul_one]
    have hle' : sInf (Set.range w) * (1 + (N : ℝ) * (ρ⁻¹ - 1)) ≤ a 0 :=
      (mul_le_mul_of_nonneg_left h1 hinf.le).trans hmul
    have hgt' : a 0 < sInf (Set.range w) * (N : ℝ) * (ρ⁻¹ - 1) := by
      rw [div_lt_iff₀ (mul_pos hinf ht)] at hN
      linarith
    linarith
  have hρ_eq : ρ = 1 := le_antisymm hρ_le hρ_ge
  intro j
  change a j = a 0
  rw [ha_pow j, hρ_eq, one_pow, mul_one]

/-- **Lemma 5.5 (`\label{eq:end-tie}`, non-leaf form)**: under the hypotheses of
`edgeWeightFun_const_of_degreeTwoRay_zero_curv`, if `r 0` is not a leaf of `T`, then the first ray
edge `r 0 ~ r 1` is a tie in weighted degree: `d_{r 0}^w = d_{r 1}^w = 2 w_{r 0 r 1}`. -/
theorem isTie_first_edge_of_not_isLeaf_degreeTwoRay {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w)
    (hinf : 0 < sInf (Set.range w)) (hsup : BddAbove (Set.range w))
    (hzero : ∀ e : T.edgeSet, IsNonPendantEdge T e → T.edgeWeightedLinLuYau w e = 0)
    {r : ℕ → V} (hr : T.IsRay r) (hdeg : ∀ j ≥ 1, T.degree (r j) = 2)
    (hnl : ¬ T.IsLeaf (r 0)) :
    T.edgeWeightedDegree w (r 0) = 2 * T.edgeWeightFun w (r 0) (r 1) ∧
      T.edgeWeightedDegree w (r 1) = 2 * T.edgeWeightFun w (r 0) (r 1) := by
  classical
  have hconst := edgeWeightFun_const_of_degreeTwoRay_zero_curv hT hw hinf hsup hzero hr hdeg
  have hadj01 := hr.2 0
  have ha0_pos : 0 < T.edgeWeightFun w (r 0) (r 1) := T.edgeWeightFun_pos hw hadj01
  have hdeg1 : T.edgeWeightedDegree w (r 1) = 2 * T.edgeWeightFun w (r 0) (r 1) := by
    rw [edgeWeightedDegree_def, neighborFinset_ray_succ_of_deg hr 0 (hdeg 1 le_rfl),
      Finset.sum_pair (hr.1.ne (by omega)), T.edgeWeightFun_symm w (r 1) (r 0), hconst 1]
    ring
  have hnl1 : ¬ T.IsLeaf (r 1) := by
    rw [T.isLeaf_iff_degree_eq_one, hdeg 1 le_rfl]
    decide
  have hnp0 : IsNonPendantEdge T ⟨s(r 0, r 1), hadj01⟩ :=
    (isNonPendantEdge_mk_iff T hadj01).2 ⟨hnl, hnl1⟩
  have hz0 := hzero ⟨s(r 0, r 1), hadj01⟩ hnp0
  rw [T.edgeWeightedLinLuYau_mk w hadj01,
    treeLike_curvature_eq_zero_iff hw (T.isTreeLikeEdge_of_isAcyclic hT.isAcyclic hadj01),
    hdeg1] at hz0
  have hsub : T.edgeWeightedDegree w (r 0) - T.edgeWeightFun w (r 0) (r 1) =
      T.edgeWeightFun w (r 0) (r 1) := by
    apply mul_right_cancel₀ ha0_pos.ne'
    calc (T.edgeWeightedDegree w (r 0) - T.edgeWeightFun w (r 0) (r 1)) *
            T.edgeWeightFun w (r 0) (r 1)
        = (T.edgeWeightedDegree w (r 0) - T.edgeWeightFun w (r 0) (r 1)) *
            (2 * T.edgeWeightFun w (r 0) (r 1) - T.edgeWeightFun w (r 0) (r 1)) := by ring_nf
      _ = (T.edgeWeightFun w (r 0) (r 1)) ^ 2 := hz0
      _ = T.edgeWeightFun w (r 0) (r 1) * T.edgeWeightFun w (r 0) (r 1) := sq _
  exact ⟨by linarith, hdeg1⟩

/-- **Lemma 5.5 (`\label{eq:end-tie}`, branch-vertex form)**: if `r 0` is a branch vertex of `T`,
then `d_{r 0}^w = d_{r 1}^w = 2 w_{r 0 r 1}`. -/
theorem isTie_first_edge_of_isBranchVertex_degreeTwoRay {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w)
    (hinf : 0 < sInf (Set.range w)) (hsup : BddAbove (Set.range w))
    (hzero : ∀ e : T.edgeSet, IsNonPendantEdge T e → T.edgeWeightedLinLuYau w e = 0)
    {r : ℕ → V} (hr : T.IsRay r) (hdeg : ∀ j ≥ 1, T.degree (r j) = 2)
    (hbr : T.IsBranchVertex (r 0)) :
    T.edgeWeightedDegree w (r 0) = 2 * T.edgeWeightFun w (r 0) (r 1) ∧
      T.edgeWeightedDegree w (r 1) = 2 * T.edgeWeightFun w (r 0) (r 1) :=
  isTie_first_edge_of_not_isLeaf_degreeTwoRay hT hw hinf hsup hzero hr hdeg hbr.not_isLeaf

end RayRigidity

end Papers.arxiv_2609_12125
