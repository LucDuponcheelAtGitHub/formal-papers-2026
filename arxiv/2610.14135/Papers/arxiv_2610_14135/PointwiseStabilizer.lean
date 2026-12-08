module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14135.Prerequisites.Combinatorics.SimpleGraph.TokenGraph.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# The Pointwise Stabilizer of Base Edges in Two-Token Automorphism Groups

Formalization under standard Lean axioms of Section 7 ("Automorphisms fixing $E(G)$ pointwise")
of Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs*
(`arXiv:2610.14135v1`, `Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- **Stabilizers & distance vector**: `edgeStateKernel` (`\mathcal K_E(G)`),
  `setwiseEdgeStabilizer`, `setwiseEdgeActionHom`, `edgeStateKernel_eq_map_ker`,
  `distVector` (`D(v)`), `distVector_injective`.
- **`\label{lem:edge-state-data}`**: `edgeStateKernel_dist_add_eq`, `edgeStateKernel_dist_eq_two`.
- **`\label{lem:edge-state-extension}`**: `eq_of_eq_on_dist_le_two`.
- **`\label{lem:edge-state-local-partition}`**: `localClassRel`, `localClassRel_equivalence`,
  `localClassRel_at_most_two_classes`, `localClassRel_unique`, `localClassPartition`,
  `exists_unique_localClassPartition`, `exists_unique_square_of_not_localClassRel`,
  `eq_of_mem_commonNeighbors_of_not_localClassRel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

/-! ### 1. Pointwise Edge Stabilizer and Distance-Vector Map -/

section KernelAndDistance
variable {V : Type*}

/-- Pointwise stabilizer `\mathcal K_E(G)` of `G.tokenEdgeSet` in `Aut(F_2(G))`. -/
def edgeStateKernel (G : SimpleGraph V) : Subgroup (G.twoTokenGraph ≃g G.twoTokenGraph) where
  carrier := {α | ∀ P ∈ G.tokenEdgeSet, α P = P}
  mul_mem' {α β} hα hβ P hP := by change α (β P) = P; rw [hβ P hP, hα P hP]
  one_mem' _ _ := rfl
  inv_mem' {α} hα P hP := by change α.symm P = P; exact α.symm_apply_eq.mpr (hα P hP).symm

/-- Carrier characterization of `edgeStateKernel`. -/
theorem edgeStateKernel_def (G : SimpleGraph V) : (edgeStateKernel G :
    Set (G.twoTokenGraph ≃g G.twoTokenGraph)) = {α | ∀ P ∈ G.tokenEdgeSet, α P = P} := by rfl

@[simp, grind =]
theorem mem_edgeStateKernel_iff {G : SimpleGraph V} {α : G.twoTokenGraph ≃g G.twoTokenGraph} :
    α ∈ edgeStateKernel G ↔ ∀ P ∈ G.tokenEdgeSet, α P = P := by rfl

/-- An element of `edgeStateKernel G` fixes every edge configuration `tokenPair hadj.ne`. -/
theorem edgeStateKernel_apply_tokenPair_of_adj {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G) {u v : V}
    (hadj : G.Adj u v) : α (tokenPair hadj.ne) = tokenPair hadj.ne :=
  hα _ ((tokenPair_mem_tokenEdgeSet_iff G hadj.ne).mpr hadj)

/-- Elements of `edgeStateKernel G` preserve membership in `G.tokenEdgeSet`. -/
theorem edgeStateKernel_map_mem_tokenEdgeSet_iff {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G)
    (P : {s : Finset V // s.card = 2}) : α P ∈ G.tokenEdgeSet ↔ P ∈ G.tokenEdgeSet :=
  ⟨fun h ↦ (α.injective (hα (α P) h)) ▸ h, fun h ↦ (hα P h).symm ▸ h⟩

/-- Elements of `edgeStateKernel G` cannot map a nonedge into `G.tokenEdgeSet`. -/
theorem edgeStateKernel_map_not_mem_tokenEdgeSet {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G)
    {P : {s : Finset V // s.card = 2}} (hP : P ∉ G.tokenEdgeSet) : α P ∉ G.tokenEdgeSet :=
  (edgeStateKernel_map_mem_tokenEdgeSet_iff hα P).not.mpr hP

/-- Setwise stabilizer of `G.tokenEdgeSet` in `G.twoTokenGraph ≃g G.twoTokenGraph`. -/
def setwiseEdgeStabilizer (G : SimpleGraph V) :
    Subgroup (G.twoTokenGraph ≃g G.twoTokenGraph) where
  carrier := {α : G.twoTokenGraph ≃g G.twoTokenGraph | (⇑α) '' G.tokenEdgeSet = G.tokenEdgeSet}
  mul_mem' {α β} hα hβ := by
    change (⇑(α * β)) '' G.tokenEdgeSet = G.tokenEdgeSet
    rw [show ⇑(α * β) = α ∘ β from rfl, Set.image_comp, hβ, hα]
  one_mem' := Set.image_id G.tokenEdgeSet
  inv_mem' {α} hα := by
    change (⇑α.symm) '' G.tokenEdgeSet = G.tokenEdgeSet; ext P; constructor
    · rintro ⟨Q, hQ, rfl⟩; obtain ⟨_, _, hRQ⟩ := hα ▸ hQ; rwa [← hRQ, α.symm_apply_apply]
    · intro hP; exact ⟨α P, hα ▸ Set.mem_image_of_mem α hP, α.symm_apply_apply P⟩

/-- Carrier characterization of `setwiseEdgeStabilizer`. -/
theorem setwiseEdgeStabilizer_def (G : SimpleGraph V) :
    (setwiseEdgeStabilizer G : Set (G.twoTokenGraph ≃g G.twoTokenGraph)) =
      {α : G.twoTokenGraph ≃g G.twoTokenGraph | (⇑α) '' G.tokenEdgeSet = G.tokenEdgeSet} := by
  rfl

@[simp, grind =]
theorem mem_setwiseEdgeStabilizer_iff {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} :
    α ∈ setwiseEdgeStabilizer G ↔ (⇑α) '' G.tokenEdgeSet = G.tokenEdgeSet := by rfl

/-- Every automorphism fixing `G.tokenEdgeSet` pointwise lies in `setwiseEdgeStabilizer G`. -/
theorem edgeStateKernel_le_setwiseEdgeStabilizer (G : SimpleGraph V) :
    edgeStateKernel G ≤ setwiseEdgeStabilizer G := fun α hα ↦ by
  ext P; exact ⟨fun ⟨Q, hQ, hQP⟩ ↦ hQP ▸ (hα Q hQ).symm ▸ hQ, fun hP ↦ ⟨P, hP, hα P hP⟩⟩

/-- Restriction of `setwiseEdgeStabilizer G` to permutations of `G.tokenEdgeSet`. -/
def setwiseEdgeActionHom (G : SimpleGraph V) :
    setwiseEdgeStabilizer G →* Equiv.Perm G.tokenEdgeSet where
  toFun α :=
    { toFun := fun P ↦ ⟨α.1 P.1, by have hm := Set.mem_image_of_mem α.1 P.2; rwa [α.2] at hm⟩
      invFun := fun P ↦ ⟨α.1.symm P.1, by
        have hm : P.1 ∈ (⇑α.1) '' G.tokenEdgeSet := by rw [α.2]; exact P.2
        obtain ⟨_, _, hQP⟩ := hm; rwa [← hQP, α.1.symm_apply_apply]⟩
      left_inv := fun P ↦ Subtype.ext (α.1.symm_apply_apply P.1)
      right_inv := fun P ↦ Subtype.ext (α.1.apply_symm_apply P.1) }
  map_one' := by ext P; rfl
  map_mul' _ _ := by ext P; rfl

@[simp]
theorem setwiseEdgeActionHom_apply_coe (G : SimpleGraph V) (α : setwiseEdgeStabilizer G)
    (P : G.tokenEdgeSet) : ((setwiseEdgeActionHom G α P : G.tokenEdgeSet) :
      {s : Finset V // s.card = 2}) = α.1 P.1 := by rfl

/-- `edgeStateKernel G` is the kernel of the action on `G.tokenEdgeSet`. -/
theorem edgeStateKernel_eq_map_ker (G : SimpleGraph V) :
    edgeStateKernel G = (setwiseEdgeActionHom G).ker.map (setwiseEdgeStabilizer G).subtype := by
  ext α; simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype, Subtype.exists]
  exact ⟨fun hα ↦ ⟨α, edgeStateKernel_le_setwiseEdgeStabilizer G hα,
      Equiv.Perm.ext fun P ↦ Subtype.ext (hα P.1 P.2), rfl⟩,
    fun ⟨_, _, hker, h⟩ P hP ↦ h ▸ congrArg Subtype.val (Equiv.Perm.ext_iff.mp hker ⟨P, hP⟩)⟩

/-- The distance-vector map `D(v) = (dist_G(v, t))_{t ∈ V}` valued in `V → ℤ`. -/
noncomputable def distVector (G : SimpleGraph V) (v : V) : V → ℤ := fun t ↦ (G.dist v t : ℤ)

/-- Definitional unfolding of `distVector`. -/
theorem distVector_def (G : SimpleGraph V) (v : V) :
    distVector G v = fun t ↦ (G.dist v t : ℤ) := by rfl

@[simp, grind =]
theorem distVector_apply (G : SimpleGraph V) (v t : V) :
    distVector G v t = (G.dist v t : ℤ) := by rfl

/-- The `v`-coordinate of `distVector G v` is zero. -/
theorem distVector_self (G : SimpleGraph V) (v : V) : distVector G v v = 0 := by simp

/-- On a connected graph, the `v`-coordinate of `distVector G u` vanishes iff `u = v`. -/
theorem distVector_eq_zero_iff {G : SimpleGraph V} (hG : G.Connected) {u v : V} :
    distVector G u v = 0 ↔ u = v := by simp [distVector_apply, hG.dist_eq_zero_iff]

/-- On a connected graph, `distVector G` is injective. -/
theorem distVector_injective {G : SimpleGraph V} (hG : G.Connected) :
    Function.Injective (distVector G) := fun u v heq ↦
  (distVector_eq_zero_iff hG).mp (by rw [heq, distVector_self])
end KernelAndDistance

/-! ### 2. Distance Sums and Distance-Two Dichotomy (`lem:edge-state-data`) -/

section EdgeStateData
variable {V : Type*}

/-- Distance-sum invariance: any automorphism in
`edgeStateKernel G` mapping `xy` to `zw` satisfies `D(x) + D(y) = D(z) + D(w)`. -/
theorem edgeStateKernel_dist_add_eq {G : SimpleGraph V} (hG : G.Connected)
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G)
    {x y z w : V} (hxy : x ≠ y) (hzw : z ≠ w) (himg : α (tokenPair hxy) = tokenPair hzw) :
    distVector G x + distVector G y = distVector G z + distVector G w := by
  funext t
  have himg_set : G.twoTokenGraph.dist (tokenPair hxy) '' G.tokenEdgeStar t =
      G.twoTokenGraph.dist (tokenPair hzw) '' G.tokenEdgeStar t := by
    ext d; constructor
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, by rw [← α.dist_eq (tokenPair hxy) P, himg,
        hα P (G.tokenEdgeStar_subset_tokenEdgeSet t hP)]⟩
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, by
        conv_rhs => rw [← himg, ← hα P (G.tokenEdgeStar_subset_tokenEdgeSet t hP), α.dist_eq]⟩
  have hinf := congrArg sInf himg_set
  rw [hG.sInf_dist_tokenPair_tokenEdgeStar hxy t, hG.sInf_dist_tokenPair_tokenEdgeStar hzw t]
    at hinf
  have h1 := hG.one_le_dist_add_dist hxy t; have h2 := hG.one_le_dist_add_dist hzw t
  simp only [Pi.add_apply, distVector_apply]; omega

private lemma nonempty_commonNeighbors_of_dist_eq_two {G : SimpleGraph V} {x y : V}
    (hdist : G.dist x y = 2) : ¬ G.Adj x y ∧ (G.commonNeighbors x y).Nonempty := by
  have hnadj : ¬ G.Adj x y := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdist; omega
  have he : G.edist x y = (2 : ℕ) := by
    by_cases htop : G.edist x y = ⊤
    · simp [SimpleGraph.dist, htop] at hdist
    · exact (ENat.natCast_toNat htop).symm.trans (congrArg Nat.cast hdist)
  obtain ⟨w, hwl⟩ := exists_walk_of_edist_eq_coe he
  cases w with | nil => simp at hwl | @cons _ z _ hxz w' => cases w' with
    | nil => simp at hwl | @cons _ _ _ hzy w'' => cases w'' with
      | nil => exact ⟨hnadj, z, hxz, hzy.symm⟩ | cons _ _ => simp at hwl

private lemma dist_eq_two_of_not_adj_of_mem_commonNeighbors {G : SimpleGraph V}
    {x y v : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) (hv : v ∈ G.commonNeighbors x y) :
    G.dist x y = 2 := by
  let p : G.Walk x y := Walk.cons hv.1 (Walk.cons hv.2.symm Walk.nil)
  have hle : G.dist x y ≤ 2 := dist_le p
  have h0 : G.dist x y ≠ 0 := fun h ↦ hxy (p.reachable.dist_eq_zero_iff.mp h)
  have h1 : G.dist x y ≠ 1 := fun h ↦ hnadj (dist_eq_one_iff_adj.mp h); omega

private lemma disjoint_of_tokenEdge_inter_eq {G : SimpleGraph V} {x y z w : V} (hxy : x ≠ y)
    (hzw : z ≠ w) (hne : tokenPair hxy ≠ tokenPair hzw) (hnadj : ¬ G.Adj z w)
    (hcn : (G.commonNeighbors x y).Nonempty)
    (hinter : G.twoTokenGraph.neighborSet (tokenPair hxy) ∩ G.tokenEdgeSet =
      G.twoTokenGraph.neighborSet (tokenPair hzw) ∩ G.tokenEdgeSet) :
    x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w := by
  have aux : ∀ {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d), tokenPair hab ≠ tokenPair hcd →
      ¬ G.Adj c d → (G.commonNeighbors a b).Nonempty →
      G.twoTokenGraph.neighborSet (tokenPair hab) ∩ G.tokenEdgeSet =
        G.twoTokenGraph.neighborSet (tokenPair hcd) ∩ G.tokenEdgeSet → a ≠ c := by
    rintro a b _ d hab hcd hne' hn' ⟨k, hak, hbk⟩ hinter' rfl
    have hmem : tokenPair hbk.ne ∈
        G.twoTokenGraph.neighborSet (tokenPair hcd) ∩ G.tokenEdgeSet := by
      rw [← hinter', neighborSet_inter_tokenEdgeSet_tokenPair]
      exact ⟨k, ⟨hak, hbk⟩, hak.ne, hbk.ne, Or.inr rfl⟩
    rw [neighborSet_inter_tokenEdgeSet_tokenPair] at hmem
    obtain ⟨u, _, _, _, heq | heq⟩ := hmem <;> rw [tokenPair_eq_iff] at heq
    · rcases heq with ⟨hba, _⟩ | ⟨_, hka⟩; exacts [hab hba.symm, hak.ne hka.symm]
    · rcases heq with ⟨hbd, _⟩ | ⟨_, hkd⟩; exacts [hne' (hbd ▸ rfl), hn' (hkd ▸ hak)]
  have hcn' : (G.commonNeighbors y x).Nonempty := by rwa [commonNeighbors_symm]
  exact ⟨aux hxy hzw hne hnadj hcn hinter,
    aux hxy hzw.symm (by rw [← tokenPair_comm hzw]; exact hne) (fun h ↦ hnadj h.symm) hcn
      (by rw [← tokenPair_comm hzw]; exact hinter),
    aux hxy.symm hzw (by rw [← tokenPair_comm hxy]; exact hne) hnadj hcn'
      (by rw [← tokenPair_comm hxy]; exact hinter),
    aux hxy.symm hzw.symm (by rw [← tokenPair_comm hxy, ← tokenPair_comm hzw]; exact hne)
      (fun h ↦ hnadj h.symm) hcn'
      (by rw [← tokenPair_comm hxy, ← tokenPair_comm hzw]; exact hinter)⟩

private lemma mem_pair_and_commonNeighbors_of_inter {G : SimpleGraph V}
    {a z w c : V} (hz : a ≠ z) (hw : a ≠ w) (hzw : z ≠ w) (hac : G.Adj a c)
    (hmem : tokenPair hac.ne ∈ G.twoTokenGraph.neighborSet (tokenPair hzw) ∩ G.tokenEdgeSet) :
    (c = z ∨ c = w) ∧ a ∈ G.commonNeighbors z w := by
  rw [neighborSet_inter_tokenEdgeSet_tokenPair] at hmem
  obtain ⟨u, hu, _, _, heq | heq⟩ := hmem <;> rw [tokenPair_eq_iff] at heq
  · rcases heq with ⟨haz, _⟩ | ⟨hau, hcz⟩; exacts [(hz haz).elim, ⟨Or.inl hcz, hau ▸ hu⟩]
  · rcases heq with ⟨haw, _⟩ | ⟨hau, hcw⟩; exacts [(hw haw).elim, ⟨Or.inr hcw, hau ▸ hu⟩]

private lemma edgeStateKernel_dist_eq_two_aux {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G)
    {x y : V} (hxy : x ≠ y) (hdist : G.dist x y = 2) (hmove : α (tokenPair hxy) ≠ tokenPair hxy) :
    ∃ (z w : V) (hzw : z ≠ w), z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧ ¬ G.Adj z w ∧
      α (tokenPair hxy) = tokenPair hzw ∧
      G.commonNeighbors x y = {z, w} ∧ G.commonNeighbors z w = {x, y} := by
  obtain ⟨hnadj_xy, hcn_xy⟩ := nonempty_commonNeighbors_of_dist_eq_two hdist
  obtain ⟨z, w, hzw, himg⟩ := exists_tokenPair_eq (α (tokenPair hxy))
  have hnadj_zw : ¬ G.Adj z w := by
    simpa [himg, tokenPair_mem_tokenEdgeSet_iff] using edgeStateKernel_map_not_mem_tokenEdgeSet hα
      ((tokenPair_mem_tokenEdgeSet_iff G hxy).not.mpr hnadj_xy)
  have hinter : G.twoTokenGraph.neighborSet (tokenPair hxy) ∩ G.tokenEdgeSet =
      G.twoTokenGraph.neighborSet (tokenPair hzw) ∩ G.tokenEdgeSet := by
    ext R; simp only [Set.mem_inter_iff, mem_neighborSet]; refine ⟨?_, ?_⟩
    · rintro ⟨hPR, hRE⟩; exact ⟨by rw [← himg, ← hα R hRE]; exact α.map_adj_iff.mpr hPR, hRE⟩
    · rintro ⟨hQR, hRE⟩; rw [← himg, ← hα R hRE, α.map_adj_iff] at hQR; exact ⟨hQR, hRE⟩
  obtain ⟨hxz, hxw, hyz, hyw⟩ :=
    disjoint_of_tokenEdge_inter_eq hxy hzw (himg ▸ hmove.symm) hnadj_zw hcn_xy hinter
  have hsub_xy : ∀ c ∈ G.commonNeighbors x y,
      (c = z ∨ c = w) ∧ x ∈ G.commonNeighbors z w ∧ y ∈ G.commonNeighbors z w := by
    rintro c ⟨hx, hy⟩
    have h1 := mem_pair_and_commonNeighbors_of_inter hxz hxw hzw hx (by
      rw [← hinter, neighborSet_inter_tokenEdgeSet_tokenPair]
      exact ⟨c, ⟨hx, hy⟩, hx.ne, hy.ne, Or.inl rfl⟩)
    have h2 := mem_pair_and_commonNeighbors_of_inter hyz hyw hzw hy (by
      rw [← hinter, neighborSet_inter_tokenEdgeSet_tokenPair]
      exact ⟨c, ⟨hx, hy⟩, hx.ne, hy.ne, Or.inr rfl⟩)
    exact ⟨h1.1, h1.2, h2.2⟩
  obtain ⟨c₀, hc₀⟩ := hcn_xy; obtain ⟨_, hx_cn, hy_cn⟩ := hsub_xy c₀ hc₀
  have hcn1 : G.commonNeighbors x y = {z, w} := Set.ext fun c ↦ ⟨fun hc ↦ (hsub_xy c hc).1, by
    rintro (rfl | rfl); exacts [⟨hx_cn.1.symm, hy_cn.1.symm⟩, ⟨hx_cn.2.symm, hy_cn.2.symm⟩]⟩
  have hcn2 : G.commonNeighbors z w = {x, y} := Set.ext fun c' ↦
    ⟨fun ⟨hzc', hwc'⟩ ↦ (mem_pair_and_commonNeighbors_of_inter hxz.symm hyz.symm hxy hzc' (by
      rw [hinter, neighborSet_inter_tokenEdgeSet_tokenPair]
      exact ⟨c', ⟨hzc', hwc'⟩, hzc'.ne, hwc'.ne, Or.inl rfl⟩)).1,
      by rintro (rfl | rfl); exacts [hx_cn, hy_cn]⟩
  exact ⟨z, w, hzw, hxz.symm, hyz.symm, hxw.symm, hyw.symm, hnadj_zw, himg, hcn1, hcn2⟩

/-- Distance-two dichotomy: for `α ∈ edgeStateKernel G` and `G.dist x y = 2`,
either `α` fixes `xy` or `α` exchanges `xy` with a disjoint nonedge `zw` having
`N_G(x) ∩ N_G(y) = {z, w}` and `N_G(z) ∩ N_G(w) = {x, y}`. -/
theorem edgeStateKernel_dist_eq_two {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G)
    {x y : V} (hxy : x ≠ y) (hdist : G.dist x y = 2) :
    α (tokenPair hxy) = tokenPair hxy ∨
      ∃ (z w : V) (hzw : z ≠ w), z ≠ x ∧ z ≠ y ∧ w ≠ x ∧ w ≠ y ∧ ¬ G.Adj z w ∧
        α (tokenPair hxy) = tokenPair hzw ∧ α (tokenPair hzw) = tokenPair hxy ∧
        G.commonNeighbors x y = {z, w} ∧ G.commonNeighbors z w = {x, y} := by
  by_cases hfix : α (tokenPair hxy) = tokenPair hxy; · exact Or.inl hfix
  obtain ⟨z, w, hzw, hzx, hzy, hwx, hwy, hnadj_zw, himg, hcn1, hcn2⟩ :=
    edgeStateKernel_dist_eq_two_aux hα hxy hdist hfix
  have hdist_zw : G.dist z w = 2 :=
    dist_eq_two_of_not_adj_of_mem_commonNeighbors hzw hnadj_zw (v := x) (by rw [hcn2]; simp)
  have hmove_zw : α (tokenPair hzw) ≠ tokenPair hzw := fun heq ↦ by
    have hinj := α.injective (himg.trans heq.symm); rw [tokenPair_eq_iff hxy hzw] at hinj
    rcases hinj with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hzx rfl, hwx rfl]
  obtain ⟨x', y', hx'y', _, _, _, _, _, himg', hcn1', _⟩ :=
    edgeStateKernel_dist_eq_two_aux hα hzw hdist_zw hmove_zw
  have hpair_eq : tokenPair hx'y' = tokenPair hxy := by
    have hset : ({x', y'} : Set V) = {x, y} := hcn1'.symm.trans hcn2
    have hx'm : x' ∈ ({x, y} : Set V) := hset ▸ Set.mem_insert x' {y'}
    have hy'm : y' ∈ ({x, y} : Set V) := hset ▸ Set.mem_insert_of_mem x' (Set.mem_singleton y')
    rw [tokenPair_eq_iff hx'y' hxy]
    rcases hx'm with rfl | rfl <;> rcases hy'm with rfl | rfl
    exacts [(hx'y' rfl).elim, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, (hx'y' rfl).elim]
  exact Or.inr ⟨z, w, hzw, hzx, hzy, hwx, hwy, hnadj_zw, himg, himg'.trans hpair_eq, hcn1, hcn2⟩
end EdgeStateData

/-! ### 3. Extension from Distance at Most Two (`lem:edge-state-extension`) -/

section EdgeStateExtension
variable {V : Type*}

private lemma eq_self_of_dist_le_two_fixed {G : SimpleGraph V} (hG : G.Connected)
    (γ : G.twoTokenGraph ≃g G.twoTokenGraph)
    (hfix : ∀ x y (hxy : x ≠ y), G.dist x y ≤ 2 → γ (tokenPair hxy) = tokenPair hxy) :
    ∀ m : ℕ, ∀ x y (hxy : x ≠ y), G.dist x y = m → γ (tokenPair hxy) = tokenPair hxy := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x y hxy hdist; by_cases hm2 : m ≤ 2; · exact hfix x y hxy (hdist ▸ hm2)
    obtain ⟨p, _, hplen⟩ := hG.exists_path_of_dist x y; rw [hdist] at hplen
    cases p with | nil => simp at hplen; omega | @cons _ x₁ _ hxx₁ q =>
      rw [Walk.length_cons] at hplen; have hqlen : q.length = m - 1 := by omega
      have hqrlen : q.reverse.length = m - 1 := by rw [Walk.length_reverse, hqlen]
      cases hqr : q.reverse with
      | nil => rw [hqr, Walk.length_nil] at hqrlen; omega
      | @cons _ x' _ hyx' r =>
        rw [hqr, Walk.length_cons] at hqrlen
        have h1 := hG.dist_triangle (u := x) (v := x₁) (w := y)
        have h2 := hG.dist_triangle (u := x₁) (v := x') (w := y)
        have h3 := hG.dist_triangle (u := x) (v := x') (w := y)
        rw [dist_eq_one_iff_adj.mpr hxx₁, hdist] at h1
        rw [dist_eq_one_iff_adj.mpr hyx'.symm, hdist] at h3
        have hd_x₁y : G.dist x₁ y = m - 1 := by have := (dist_le q).trans_eq hqlen; omega
        have hd_xx' : G.dist x x' = m - 1 := by
          have hle : G.dist x x' ≤ m - 1 := (dist_le (Walk.cons hxx₁ r.reverse)).trans_eq
            (by rw [Walk.length_cons, Walk.length_reverse]; omega)
          omega
        have hd_x₁x' : G.dist x₁ x' = m - 2 := by
          have hle : G.dist x₁ x' ≤ m - 2 := (dist_le r.reverse).trans_eq (by
            rw [Walk.length_reverse]; omega)
          rw [dist_eq_one_iff_adj.mpr hyx'.symm] at h2; omega
        have hx₁y : x₁ ≠ y := fun h ↦ by simp [h] at hd_x₁y; omega
        have hxx' : x ≠ x' := fun h ↦ by simp [h] at hd_xx'; omega
        have hx₁x' : x₁ ≠ x' := fun h ↦ by simp [h] at hd_x₁x'; omega
        have hnadj_xy : ¬ G.Adj x y := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdist; omega
        have hfx' := ih (m - 1) (by omega) x x' hxx' hd_xx'
        have hfy₁ := ih (m - 1) (by omega) x₁ y hx₁y hd_x₁y
        have hf1' := ih (m - 2) (by omega) x₁ x' hx₁x' hd_x₁x'
        have hcn : γ (tokenPair hxy) ∈
            G.twoTokenGraph.commonNeighbors (tokenPair hxx') (tokenPair hx₁y) := by
          have hmem : tokenPair hxy ∈
              G.twoTokenGraph.commonNeighbors (tokenPair hxx') (tokenPair hx₁y) := by
            rw [mem_commonNeighbors_twoTokenGraph_tokenPair_disjoint G hxx' hx₁y
              hxx₁.ne hxy hx₁x'.symm hyx'.ne.symm]; exact Or.inl ⟨hxx₁, hyx'.symm, Or.inl rfl⟩
          rw [mem_commonNeighbors] at hmem ⊢
          exact ⟨by rw [← hfx']; exact γ.map_adj_iff.mpr hmem.1,
            by rw [← hfy₁]; exact γ.map_adj_iff.mpr hmem.2⟩
        rw [mem_commonNeighbors_twoTokenGraph_tokenPair_disjoint G hxx' hx₁y
          hxx₁.ne hxy hx₁x'.symm hyx'.ne.symm] at hcn
        rcases hcn with ⟨_, _, heq | heq⟩ | ⟨habs, _⟩
        · exact heq
        · rw [tokenPair_comm hx₁x'.symm] at heq; have hinj := γ.injective (heq.trans hf1'.symm)
          rw [tokenPair_eq_iff hxy hx₁x'] at hinj
          rcases hinj with ⟨rfl, _⟩ | ⟨_, rfl⟩; exacts [(hxx₁.ne rfl).elim, (hnadj_xy hxx₁).elim]
        · exact (hnadj_xy habs).elim

/-- Extension lemma: two automorphisms of `G.twoTokenGraph`
(with `G.Connected`) that agree on all configurations at distance at most two in `G` are equal. -/
theorem eq_of_eq_on_dist_le_two {G : SimpleGraph V} (hG : G.Connected)
    (α β : G.twoTokenGraph ≃g G.twoTokenGraph)
    (hagree : ∀ x y (hxy : x ≠ y), G.dist x y ≤ 2 → α (tokenPair hxy) = β (tokenPair hxy)) :
    α = β := by
  let γ : G.twoTokenGraph ≃g G.twoTokenGraph := β⁻¹ * α
  have hγ : ∀ P, γ P = P := fun P ↦ by
    obtain ⟨x, y, hxy, rfl⟩ := exists_tokenPair_eq P
    exact eq_self_of_dist_le_two_fixed hG γ (fun a b hab hd ↦ by
      change β.symm (α (tokenPair hab)) = tokenPair hab
      rw [hagree a b hab hd, β.symm_apply_apply]) (G.dist x y) x y hxy rfl
  exact RelIso.ext fun P ↦ β.symm_apply_eq.mp (hγ P)
end EdgeStateExtension

/-! ### 4. Local Edge-Class Partition (`lem:edge-state-local-partition`) -/

section LocalPartition
variable {V : Type*}

/-- Local class relation on `G.neighborSet v`: `a` and `b` are related iff `α` fixes `ab`. -/
def localClassRel (G : SimpleGraph V) (α : G.twoTokenGraph ≃g G.twoTokenGraph)
    (v : V) (a b : G.neighborSet v) : Prop :=
  ∀ (h : a.1 ≠ b.1), α (tokenPair h) = tokenPair h

/-- Definitional unfolding of `localClassRel`. -/
theorem localClassRel_def (G : SimpleGraph V) (α : G.twoTokenGraph ≃g G.twoTokenGraph) (v : V) :
    localClassRel G α v = fun a b ↦ ∀ (h : a.1 ≠ b.1), α (tokenPair h) = tokenPair h := by rfl

@[simp, grind =]
theorem localClassRel_apply (G : SimpleGraph V) (α : G.twoTokenGraph ≃g G.twoTokenGraph)
    (v : V) (a b : G.neighborSet v) :
    localClassRel G α v a b ↔ ∀ (h : a.1 ≠ b.1), α (tokenPair h) = tokenPair h := by rfl

/-- Reflexivity of `localClassRel`. -/
theorem localClassRel_refl (G : SimpleGraph V) (α : G.twoTokenGraph ≃g G.twoTokenGraph)
    (v : V) (a : G.neighborSet v) : localClassRel G α v a a := fun h ↦ (h rfl).elim

/-- Symmetry of `localClassRel`. -/
theorem localClassRel_symm {G : SimpleGraph V} {α : G.twoTokenGraph ≃g G.twoTokenGraph}
    {v : V} {a b : G.neighborSet v} (h : localClassRel G α v a b) :
    localClassRel G α v b a := fun hba ↦ by rw [tokenPair_comm hba]; exact h hba.symm

/-- Characterization of `¬ localClassRel G α v a b`. -/
theorem not_localClassRel_iff {G : SimpleGraph V} {α : G.twoTokenGraph ≃g G.twoTokenGraph}
    {v : V} {a b : G.neighborSet v} :
    ¬ localClassRel G α v a b ↔ ∃ (h : a.1 ≠ b.1), α (tokenPair h) ≠ tokenPair h := by
  simp [localClassRel_apply]

/-- Adjacent neighbors of `v` lie in the same local class when `α ∈ edgeStateKernel G`. -/
theorem localClassRel_of_adj {G : SimpleGraph V} {α : G.twoTokenGraph ≃g G.twoTokenGraph}
    (hα : α ∈ edgeStateKernel G) {v : V} {a b : G.neighborSet v} (hadj : G.Adj a.1 b.1) :
    localClassRel G α v a b := fun h ↦ hα _ ((tokenPair_mem_tokenEdgeSet_iff G h).mpr hadj)

private lemma ncard_commonNeighbors_iso {G H : SimpleGraph V} (φ : G ≃g H) (x y : V) :
    (H.commonNeighbors (φ x) (φ y)).ncard = (G.commonNeighbors x y).ncard := by
  symm; refine Set.ncard_congr (fun z _ ↦ φ z) (fun _ hz ↦ ⟨φ.map_adj_iff.mpr hz.1,
    φ.map_adj_iff.mpr hz.2⟩) (fun _ _ _ _ h ↦ φ.injective h) (fun w hw ↦ ⟨φ.symm w,
      ⟨φ.map_adj_iff.mp (by simpa using hw.1), φ.map_adj_iff.mp (by simpa using hw.2)⟩,
      φ.apply_symm_apply w⟩)

private lemma exists_square_partner_of_not_localClassRel {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G)
    {v : V} {a b : G.neighborSet v} (hrel : ¬ localClassRel G α v a b) :
    ∃ (d : V) (hvd : v ≠ d) (hab : a.1 ≠ b.1),
      v ≠ a.1 ∧ v ≠ b.1 ∧ d ≠ a.1 ∧ d ≠ b.1 ∧ ¬ G.Adj a.1 b.1 ∧ ¬ G.Adj v d ∧
      G.Adj a.1 d ∧ G.Adj b.1 d ∧ α (tokenPair hab) = tokenPair hvd ∧
      α (tokenPair hvd) = tokenPair hab ∧
      G.commonNeighbors a.1 b.1 = {v, d} ∧ G.commonNeighbors v d = {a.1, b.1} := by
  obtain ⟨hab, hmove⟩ := not_localClassRel_iff.mp hrel
  have hnadj_ab : ¬ G.Adj a.1 b.1 := fun hadj ↦ hmove (localClassRel_of_adj hα hadj hab)
  have hdist : G.dist a.1 b.1 = 2 :=
    dist_eq_two_of_not_adj_of_mem_commonNeighbors hab hnadj_ab ⟨a.2.symm, b.2.symm⟩
  obtain hfix | ⟨z, w, hzw, hzx, hzy, hwx, hwy, hnadj_zw, himg1, himg2, hcn1, hcn2⟩ :=
    edgeStateKernel_dist_eq_two hα hab hdist
  · exact (hmove hfix).elim
  · obtain ⟨d, hvd, hdx, hdy, hnadj_vd, himg1', himg2', hcn1', hcn2'⟩ :
        ∃ (d : V) (hvd : v ≠ d), d ≠ a.1 ∧ d ≠ b.1 ∧ ¬ G.Adj v d ∧
          α (tokenPair hab) = tokenPair hvd ∧ α (tokenPair hvd) = tokenPair hab ∧
          G.commonNeighbors a.1 b.1 = {v, d} ∧ G.commonNeighbors v d = {a.1, b.1} := by
      rcases (hcn1 ▸ ⟨a.2.symm, b.2.symm⟩ : v ∈ ({z, w} : Set V)) with rfl | rfl
      · exact ⟨w, hzw, hwx, hwy, hnadj_zw, himg1, himg2, hcn1, hcn2⟩
      · rw [tokenPair_comm hzw] at himg1 himg2
        exact ⟨z, hzw.symm, hzx, hzy, fun h ↦ hnadj_zw h.symm, himg1, himg2,
          by rw [hcn1, Set.pair_comm], by rwa [commonNeighbors_symm]⟩
    exact ⟨d, hvd, hab, a.2.ne, b.2.ne, hdx, hdy, hnadj_ab, hnadj_vd,
      (by rw [hcn2']; simp : a.1 ∈ G.commonNeighbors v d).2.symm,
      (by rw [hcn2']; simp : b.1 ∈ G.commonNeighbors v d).2.symm, himg1', himg2', hcn1', hcn2'⟩

private lemma neighbor_image_mem_pair {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G)
    {v : V} {x c : G.neighborSet v} (hxc : x.1 ≠ c.1) :
    (localClassRel G α v x c → c.1 ∈ (α (tokenPair hxc)).1 ∧ v ∉ (α (tokenPair hxc)).1) ∧
    (¬ localClassRel G α v x c → v ∈ (α (tokenPair hxc)).1 ∧ c.1 ∉ (α (tokenPair hxc)).1) := by
  refine ⟨fun hrel ↦ ?_, fun hnrel ↦ ?_⟩
  · rw [hrel hxc, mem_tokenPair_iff, mem_tokenPair_iff]
    exact ⟨Or.inr rfl, fun h ↦ h.elim (fun h' ↦ x.2.ne h') (fun h' ↦ c.2.ne h')⟩
  · obtain ⟨_, _, hxc', _, _, _, hdc, _, _, _, _, himg, _, _, _⟩ :=
      exists_square_partner_of_not_localClassRel hα hnrel
    rw [show tokenPair hxc = tokenPair hxc' from rfl, himg, mem_tokenPair_iff, mem_tokenPair_iff]
    exact ⟨Or.inl rfl, fun h ↦ h.elim (fun h' ↦ c.2.ne h'.symm) (fun h' ↦ hdc h'.symm)⟩

private lemma eq_tokenPair_of_mem_of_adj_tokenPair {G : SimpleGraph V}
    {Q : {s : Finset V // s.card = 2}} {r x y : V} (hxy : x ≠ y) (hrQ : r ∈ Q.1)
    (hrx : r ≠ x) (hry : r ≠ y) (hadj : G.twoTokenGraph.Adj Q (tokenPair hxy)) :
    Q = tokenPair hrx ∨ Q = tokenPair hry := by
  obtain ⟨u, _, _, hup, huq, _, hQu, hxyu⟩ := (twoTokenGraph_adj_iff G).mp hadj
  have huQ : u ∈ Q.1 := hQu ▸ (mem_tokenPair_iff hup).mpr (Or.inl rfl)
  have huxy : u ∈ (tokenPair hxy).1 := hxyu ▸ (mem_tokenPair_iff huq).mpr (Or.inl rfl)
  rw [mem_tokenPair_iff] at huxy
  have hru : r ≠ u := by rcases huxy with rfl | rfl; exacts [hrx, hry]
  obtain ⟨z, w, _, hQ⟩ := exists_tokenPair_eq Q; rw [hQ, mem_tokenPair_iff] at hrQ huQ
  have hQeq : Q = tokenPair hru := Subtype.ext <| Finset.ext fun t ↦ by
    rw [hQ, mem_tokenPair_iff, mem_tokenPair_iff]
    rcases hrQ with rfl | rfl <;> rcases huQ with rfl | rfl
    exacts [(hru rfl).elim, by tauto, by tauto, (hru rfl).elim]
  rcases huxy with rfl | rfl; exacts [Or.inl hQeq, Or.inr hQeq]

private lemma localClassRel_xor_of_not_rel {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G)
    {v : V} {a b c : G.neighborSet v} (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (hnot : ¬ localClassRel G α v a b) :
    ¬ (localClassRel G α v a c ↔ localClassRel G α v b c) := by
  obtain ⟨d, hvd, hab, hva, hvb, hda, hdb, _, hnadj_vd, had, hbd,
      _, himg_vd, hcn_ab, hcn_vd⟩ := exists_square_partner_of_not_localClassRel hα hnot
  have hac := Subtype.coe_ne_coe.mpr hac_ne; have hbc := Subtype.coe_ne_coe.mpr hbc_ne
  have hcv : c.1 ≠ v := c.2.ne.symm; have hcd : c.1 ≠ d := fun h ↦ hnadj_vd (h ▸ c.2)
  let P₀ := tokenPair hac; let P₁ := tokenPair hcv
  let P₂ := tokenPair hbc; let P₃ := tokenPair hcd
  have hP₀₂ : P₀ ≠ P₂ := fun h ↦ by
    rw [tokenPair_eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hab h1; exact hac h1]
  have hP₁₃ : P₁ ≠ P₃ := fun h ↦ by
    rw [tokenPair_eq_iff] at h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> [exact hvd h1; exact hcd h1]
  have h₀₁ : G.twoTokenGraph.Adj P₀ P₁ := by
    dsimp [P₀, P₁]; rw [tokenPair_comm hac]
    exact (tokenGraph_two_adj_tokenPair_left G hac.symm hcv).mpr a.2.symm
  have h₁₂ : G.twoTokenGraph.Adj P₁ P₂ := by
    dsimp [P₁, P₂]; rw [tokenPair_comm hbc]
    exact (tokenGraph_two_adj_tokenPair_left G hcv hbc.symm).mpr b.2
  have h₂₃ : G.twoTokenGraph.Adj P₂ P₃ := by
    dsimp [P₂, P₃]; rw [tokenPair_comm hbc]
    exact (tokenGraph_two_adj_tokenPair_left G hbc.symm hcd).mpr hbd
  have h₃₀ : G.twoTokenGraph.Adj P₃ P₀ := by
    dsimp [P₃, P₀]; rw [tokenPair_comm hac]
    exact (tokenGraph_two_adj_tokenPair_left G hcd hac.symm).mpr had.symm
  have hc₀₂ : (G.twoTokenGraph.commonNeighbors P₀ P₂).ncard = 2 := by
    dsimp [P₀, P₂]; rw [ncard_commonNeighbors_twoTokenGraph_tokenPair_shared G hab hac hbc,
      hcn_ab, Set.ncard_pair hvd]
  have hc₁₃ : (G.twoTokenGraph.commonNeighbors P₁ P₃).ncard = 2 := by
    dsimp [P₁, P₃]; rw [tokenPair_comm hcv, tokenPair_comm hcd,
      ncard_commonNeighbors_twoTokenGraph_tokenPair_shared G hvd hcv.symm hcd.symm,
      hcn_vd, Set.ncard_pair hab]
  let Q₀ := α P₀; let Q₁ := α P₁; let Q₂ := α P₂; let Q₃ := α P₃
  have hQ₁_eq : Q₁ = P₁ := hα P₁ ((tokenPair_mem_tokenEdgeSet_iff G hcv).mpr c.2.symm)
  have hQ₃_adj : G.twoTokenGraph.Adj Q₃ (tokenPair hab) := by
    rw [← himg_vd]; apply α.map_adj_iff.mpr; dsimp [P₃]
    rw [tokenPair_comm hcd, tokenPair_comm hvd]
    exact (tokenGraph_two_adj_tokenPair_left G hcd.symm hvd.symm).mpr c.2.symm
  have hdich := twoTokenGraph_fourCycle_dichotomy G (α.injective.ne hP₀₂) (α.injective.ne hP₁₃)
    (α.map_adj_iff.mpr h₀₁) (α.map_adj_iff.mpr h₁₂) (α.map_adj_iff.mpr h₂₃)
    (α.map_adj_iff.mpr h₃₀)
    (by simpa [Q₀, Q₂] using (ncard_commonNeighbors_iso α P₀ P₂).trans hc₀₂)
    (by simpa [Q₁, Q₃] using (ncard_commonNeighbors_iso α P₁ P₃).trans hc₁₃)
  have hmem₀ := neighbor_image_mem_pair hα hac; have hmem₂ := neighbor_image_mem_pair hα hbc
  rcases hdich with ⟨r, hr₀, hr₁, hr₂, hr₃⟩ |
      ⟨x, y, r, s, hxr, hxs, hyr, hys, hxy, hrs, _, _, hQ₀, hQ₁, hQ₂, _⟩
  · change r ∈ Q₁.1 at hr₁; rw [hQ₁_eq, mem_tokenPair_iff] at hr₁; exfalso
    rcases hr₁ with rfl | hr_v
    · have hQ₀_eq : Q₀ = P₀ :=
        (by_contra fun hn ↦ (hmem₀.2 hn).2 hr₀ : localClassRel G α v a c) hac
      have hQ₂_eq : Q₂ = P₂ :=
        (by_contra fun hn ↦ (hmem₂.2 hn).2 hr₂ : localClassRel G α v b c) hbc
      rcases eq_tokenPair_of_mem_of_adj_tokenPair hab hr₃ hac.symm hbc.symm hQ₃_adj with h | h
      · rw [tokenPair_comm hac.symm] at h; have heq := α.injective (h.trans hQ₀_eq.symm)
        rw [tokenPair_eq_iff hcd hac] at heq; rcases heq with ⟨h1, _⟩ | ⟨_, h1⟩
        exacts [hac h1.symm, hda h1]
      · rw [tokenPair_comm hbc.symm] at h; have heq := α.injective (h.trans hQ₂_eq.symm)
        rw [tokenPair_eq_iff hcd hbc] at heq; rcases heq with ⟨h1, _⟩ | ⟨_, h1⟩
        exacts [hbc h1.symm, hdb h1]
    · have hQ₃_mem : Q₃ ∈ G.tokenEdgeSet := by
        rw [hr_v] at hr₃
        rcases eq_tokenPair_of_mem_of_adj_tokenPair hab hr₃ hva hvb hQ₃_adj with h | h <;>
          [exact (by dsimp [Q₃]; rw [h, tokenPair_mem_tokenEdgeSet_iff]; exact a.2);
           exact (by dsimp [Q₃]; rw [h, tokenPair_mem_tokenEdgeSet_iff]; exact b.2)]
      have hP₃_eq : Q₃ = P₃ := hα P₃ ((edgeStateKernel_map_mem_tokenEdgeSet_iff hα P₃).mp hQ₃_mem)
      change r ∈ Q₃.1 at hr₃; rw [hr_v, hP₃_eq, mem_tokenPair_iff] at hr₃
      rcases hr₃ with h | h; exacts [hcv h.symm, hvd h]
  · have hQ₁_pair : tokenPair hcv = tokenPair hxs := hQ₁_eq.symm.trans hQ₁
    rw [tokenPair_eq_iff hcv hxs] at hQ₁_pair
    rcases hQ₁_pair with ⟨hcx, hvs⟩ | ⟨hcs, hvx⟩
    · have hv₀ : v ∉ Q₀.1 := by
        dsimp [Q₀]; rw [hQ₀, mem_tokenPair_iff, hvs]
        rintro (h | h); exacts [hxs h.symm, hrs h.symm]
      have hc₂ : c.1 ∉ Q₂.1 := by
        dsimp [Q₂]; rw [hQ₂, mem_tokenPair_iff, hcx]; rintro (h | h); exacts [hxy h, hxs h]
      exact fun hi ↦ hc₂ (hmem₂.1 (hi.mp (by_contra fun hn ↦ hv₀ (hmem₀.2 hn).1))).1
    · have hc₀ : c.1 ∉ Q₀.1 := by
        dsimp [Q₀]; rw [hQ₀, mem_tokenPair_iff, hcs]
        rintro (h | h); exacts [hxs h.symm, hrs h.symm]
      have hv₂ : v ∉ Q₂.1 := by
        dsimp [Q₂]; rw [hQ₂, mem_tokenPair_iff, hvx]; rintro (h | h); exacts [hxy h, hxs h]
      exact fun hi ↦ hc₀ (hmem₀.1 (hi.mpr (by_contra fun hn ↦ hv₂ (hmem₂.2 hn).1))).1

/-- Transitivity of `localClassRel`. -/
theorem localClassRel_trans {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G)
    {v : V} {a b c : G.neighborSet v}
    (hab : localClassRel G α v a b) (hbc : localClassRel G α v b c) :
    localClassRel G α v a c := by
  by_cases hac_eq : a = c; · subst hac_eq; exact localClassRel_refl G α v a
  by_cases hab_eq : a = b; · subst hab_eq; exact hbc
  by_cases hbc_eq : b = c; · subst hbc_eq; exact hab
  by_contra hnot; exact localClassRel_xor_of_not_rel hα hab_eq (Ne.symm hbc_eq) hnot
    ⟨fun _ ↦ localClassRel_symm hbc, fun _ ↦ hab⟩

/-- `localClassRel G α v` is an equivalence relation on `G.neighborSet v`. -/
theorem localClassRel_equivalence {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G) (v : V) :
    Equivalence (localClassRel G α v) where
  refl := localClassRel_refl G α v; symm h := localClassRel_symm h
  trans h1 h2 := localClassRel_trans hα h1 h2

/-- Among any three neighbors of `v`, at least two are related by `localClassRel G α v`. -/
theorem localClassRel_at_most_two_classes {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G) (v : V)
    (a b c : G.neighborSet v) :
    localClassRel G α v a b ∨ localClassRel G α v a c ∨ localClassRel G α v b c := by
  by_cases hab : localClassRel G α v a b; · exact Or.inl hab
  by_cases hac_eq : a = c; · subst hac_eq; exact Or.inr (Or.inl (localClassRel_refl G α v a))
  by_cases hbc_eq : b = c; · subst hbc_eq; exact Or.inr (Or.inr (localClassRel_refl G α v b))
  have := localClassRel_xor_of_not_rel hα hac_eq hbc_eq hab; right; tauto

/-- Uniqueness of the local equivalence relation separating distinct neighbors iff `α` moves
`ab`. -/
theorem localClassRel_unique {G : SimpleGraph V} (α : G.twoTokenGraph ≃g G.twoTokenGraph) (v : V)
    {r : G.neighborSet v → G.neighborSet v → Prop} (hr_eq : Equivalence r)
    (hsep : ∀ a b (h : a.1 ≠ b.1), α (tokenPair h) ≠ tokenPair h ↔ ¬ r a b) :
    r = localClassRel G α v := by
  funext a b; apply propext; by_cases hab : a = b
  · subst hab; exact ⟨fun _ ↦ localClassRel_refl G α v a, fun _ ↦ hr_eq.refl a⟩
  · have hne : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
    exact ⟨fun hr _ ↦ by_contra fun hm ↦ (hsep a b hne).mp hm hr,
      fun hrel ↦ by_contra fun hnr ↦ (hsep a b hne).mpr hnr (hrel hne)⟩

/-- Canonical partition of `G.neighborSet v` into equivalence classes of `localClassRel`. -/
def localClassPartition (G : SimpleGraph V) (α : G.twoTokenGraph ≃g G.twoTokenGraph) (v : V) :
    Set (Set (G.neighborSet v)) :=
  Set.range fun a : G.neighborSet v ↦ {b | localClassRel G α v a b}

/-- Definitional unfolding of `localClassPartition`. -/
theorem localClassPartition_def (G : SimpleGraph V) (α : G.twoTokenGraph ≃g G.twoTokenGraph)
    (v : V) :
    localClassPartition G α v =
      Set.range fun a : G.neighborSet v ↦ {b | localClassRel G α v a b} := by rfl

private lemma nonempty_neighborSet_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) (v : V) : (G.neighborSet v).Nonempty := by
  have hfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have hft : Fintype V := Fintype.ofFinite V
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨w⟩ := hG v u
  cases w with | nil => exact (huv rfl).elim | cons hadj _ => exact ⟨_, hadj⟩

/-- Existence and uniqueness of the unlabelled local partition: for connected `G` of order at
least three and
`α ∈ edgeStateKernel G`, at each vertex `v` there is a unique partition `P` of `G.neighborSet v`
into `1` or `2` nonempty classes separating distinct neighbors `a, b` iff `α` moves `ab`. -/
theorem exists_unique_localClassPartition {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) {α : G.twoTokenGraph ≃g G.twoTokenGraph}
    (hα : α ∈ edgeStateKernel G) (v : V) :
    ∃! P : Set (Set (G.neighborSet v)),
      (∀ C ∈ P, C.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ ∧
      1 ≤ P.ncard ∧ P.ncard ≤ 2 ∧
      (∀ a b (h : a.1 ≠ b.1),
        α (tokenPair h) ≠ tokenPair h ↔ ¬ ∃ C ∈ P, a ∈ C ∧ b ∈ C) := by
  have heq := localClassRel_equivalence hα v
  have hCeq : ∀ {x y}, localClassRel G α v x y →
      ({z | localClassRel G α v x z} : Set (G.neighborSet v)) = {z | localClassRel G α v y z} :=
    fun h ↦ Set.ext fun z ↦ ⟨fun hz ↦ heq.trans (heq.symm h) hz, fun hz ↦ heq.trans h hz⟩
  have hcard_bounds : 1 ≤ (localClassPartition G α v).ncard ∧
      (localClassPartition G α v).ncard ≤ 2 := by
    obtain ⟨a₀, ha₀⟩ := nonempty_neighborSet_of_connected hG hcard v
    let a₀' : G.neighborSet v := ⟨a₀, ha₀⟩
    let C₀ : Set (G.neighborSet v) := {b | localClassRel G α v a₀' b}
    by_cases hall : ∀ b, localClassRel G α v a₀' b
    · have h1 : localClassPartition G α v = {C₀} := Set.ext fun C ↦
        ⟨fun ⟨a, ha⟩ ↦ ha ▸ (hCeq (hall a)).symm, fun h ↦ h ▸ ⟨a₀', rfl⟩⟩
      rw [h1, Set.ncard_singleton]; omega
    · push Not at hall; obtain ⟨a₁, ha₁⟩ := hall
      let C₁ : Set (G.neighborSet v) := {b | localClassRel G α v a₁ b}
      have hne : C₀ ≠ C₁ := fun h ↦ ha₁ (by have hm : a₁ ∈ C₁ := heq.refl a₁; rwa [← h] at hm)
      have h2 : localClassPartition G α v = {C₀, C₁} := Set.ext fun C ↦ ⟨by
        rintro ⟨b, rfl⟩; rcases localClassRel_at_most_two_classes hα v a₀' a₁ b with h | h | h
        exacts [(ha₁ h).elim, Or.inl (hCeq h).symm, Or.inr (hCeq h).symm],
        by rintro (rfl | rfl) <;> exact ⟨_, rfl⟩⟩
      rw [h2, Set.ncard_pair hne]; omega
  refine ⟨localClassPartition G α v, ⟨?_, ?_, ?_, hcard_bounds.1, hcard_bounds.2, ?_⟩, ?_⟩
  · rintro C ⟨a, rfl⟩; exact ⟨a, heq.refl a⟩
  · rintro C₁ ⟨a₁, rfl⟩ C₂ ⟨a₂, rfl⟩ hne; dsimp only [Function.onFun, id_eq]
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    exact hne ((hCeq hx₁).trans (hCeq hx₂).symm)
  · ext a; simp only [Set.mem_sUnion, Set.mem_univ, iff_true, localClassPartition, Set.mem_range]
    exact ⟨{b | localClassRel G α v a b}, ⟨a, rfl⟩, heq.refl a⟩
  · intro a b hne
    have hiff : (∃ C ∈ localClassPartition G α v, a ∈ C ∧ b ∈ C) ↔ localClassRel G α v a b :=
      ⟨fun ⟨_, ⟨_, rfl⟩, hca, hcb⟩ ↦ heq.trans (heq.symm hca) hcb,
       fun h ↦ ⟨{x | localClassRel G α v a x}, ⟨a, rfl⟩, heq.refl a, h⟩⟩
    rw [hiff]; exact ⟨fun hm hr ↦ hm (hr hne), fun hnr hf ↦ hnr (fun _ ↦ hf)⟩
  · rintro P' ⟨hnonempty, hdisj, huniv, _, _, hsep⟩
    have huniq : ∀ {C₁ C₂} (_ : C₁ ∈ P') (_ : C₂ ∈ P') {x}, x ∈ C₁ → x ∈ C₂ → C₁ = C₂ :=
      fun {C₁ C₂} h1 h2 {x} hx1 hx2 ↦
        by_contra fun hne ↦ Set.disjoint_left.mp (hdisj h1 h2 hne) hx1 hx2
    let r' : G.neighborSet v → G.neighborSet v → Prop := fun a b ↦ ∃ C ∈ P', a ∈ C ∧ b ∈ C
    have hr'_eq : Equivalence r' :=
      { refl := fun a ↦ let ⟨C, hC, haC⟩ := Set.mem_sUnion.mp (huniv.symm ▸ Set.mem_univ a)
          ⟨C, hC, haC, haC⟩
        symm := fun ⟨C, hC, ha, hb⟩ ↦ ⟨C, hC, hb, ha⟩
        trans := fun ⟨C₁, hC₁, ha₁, hb₁⟩ ⟨C₂, hC₂, hb₂, hc₂⟩ ↦
          ⟨C₁, hC₁, ha₁, (huniq hC₁ hC₂ hb₁ hb₂) ▸ hc₂⟩ }
    have hrel_eq := localClassRel_unique α v hr'_eq hsep
    have hcls : ∀ {C}, C ∈ P' → ∀ {a}, a ∈ C → C = {b | localClassRel G α v a b} :=
      fun {C} hC {a} haC ↦ Set.ext fun b ↦ by
        change b ∈ C ↔ localClassRel G α v a b; rw [← hrel_eq]
        exact ⟨fun hbC ↦ ⟨C, hC, haC, hbC⟩,
          fun ⟨C', hC', ha', hb'⟩ ↦ (huniq hC' hC ha' haC) ▸ hb'⟩
    ext C; exact ⟨fun hC ↦ let ⟨a, haC⟩ := hnonempty C hC; ⟨a, (hcls hC haC).symm⟩,
      fun ⟨a, ha⟩ ↦ by
        obtain ⟨C', hC', haC'⟩ := Set.mem_sUnion.mp (huniv.symm ▸ Set.mem_univ a)
        dsimp only at ha; rwa [← ha, ← hcls hC' haC']⟩

/-- Chordless 4-cycle and parallelogram conclusion of `\label{lem:edge-state-local-partition}`:
whenever neighbors `a, b` of `v` lie in different local classes, there exists a unique `d : V`
such that `α` exchanges `ab` and `vd`; moreover `(v, a, d, b)` is the unique chordless 4-cycle
through `va` and `vb`, consecutive edges lie in different local classes at all four corners, and
`D(v) + D(d) = D(a) + D(b)`. -/
theorem exists_unique_square_of_not_localClassRel {G : SimpleGraph V} (hG : G.Connected)
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G)
    {v : V} {a b : G.neighborSet v} (hrel : ¬ localClassRel G α v a b) :
    ∃! d : V, ∃ (hvd : v ≠ d) (hab : a.1 ≠ b.1) (had : G.Adj a.1 d) (hbd : G.Adj b.1 d),
      v ≠ a.1 ∧ v ≠ b.1 ∧ d ≠ a.1 ∧ d ≠ b.1 ∧ ¬ G.Adj a.1 b.1 ∧ ¬ G.Adj v d ∧
      α (tokenPair hab) = tokenPair hvd ∧ α (tokenPair hvd) = tokenPair hab ∧
      G.commonNeighbors a.1 b.1 = {v, d} ∧ G.commonNeighbors v d = {a.1, b.1} ∧
      ¬ localClassRel G α d ⟨a.1, had.symm⟩ ⟨b.1, hbd.symm⟩ ∧
      ¬ localClassRel G α a.1 ⟨v, a.2.symm⟩ ⟨d, had⟩ ∧
      ¬ localClassRel G α b.1 ⟨v, b.2.symm⟩ ⟨d, hbd⟩ ∧
      distVector G v + distVector G d = distVector G a.1 + distVector G b.1 := by
  obtain ⟨d, hvd, hab, hva, hvb, hda, hdb, hnadj_ab, hnadj_vd, had, hbd,
      himg_ab, himg_vd, hcn_ab, hcn_vd⟩ := exists_square_partner_of_not_localClassRel hα hrel
  have hdist := (edgeStateKernel_dist_add_eq hG hα hab hvd himg_ab).symm
  have hd_rel : ¬ localClassRel G α d ⟨a.1, had.symm⟩ ⟨b.1, hbd.symm⟩ :=
    not_localClassRel_iff.mpr ⟨hab, fun h ↦ by
      have heq := himg_ab.symm.trans h; rw [tokenPair_eq_iff hvd hab] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [hva h1, hvb h1]⟩
  have ha_rel : ¬ localClassRel G α a.1 ⟨v, a.2.symm⟩ ⟨d, had⟩ :=
    not_localClassRel_iff.mpr ⟨hvd, fun h ↦ by
      have heq := himg_vd.symm.trans h; rw [tokenPair_eq_iff hab hvd] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [hva.symm h1, hda.symm h1]⟩
  have hb_rel : ¬ localClassRel G α b.1 ⟨v, b.2.symm⟩ ⟨d, hbd⟩ :=
    not_localClassRel_iff.mpr ⟨hvd, fun h ↦ by
      have heq := himg_vd.symm.trans h; rw [tokenPair_eq_iff hab hvd] at heq
      rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩; exacts [hdb.symm h2, hvb.symm h2]⟩
  refine ⟨d, ⟨hvd, hab, had, hbd, hva, hvb, hda, hdb, hnadj_ab, hnadj_vd,
      himg_ab, himg_vd, hcn_ab, hcn_vd, hd_rel, ha_rel, hb_rel, hdist⟩, ?_⟩
  rintro d' ⟨hvd', _, _, _, _, _, _, _, _, _, himg', _⟩
  have heq : tokenPair hvd' = tokenPair hvd := himg'.symm.trans himg_ab
  rw [tokenPair_eq_iff hvd' hvd] at heq
  rcases heq with ⟨_, rfl⟩ | ⟨hvd_eq, _⟩; exacts [rfl, (hvd hvd_eq).elim]

/-- Uniqueness of the opposite vertex `d` in the chordless 4-cycle `(v, a, d, b)` through
`va` and `vb` when `a, b` lie in different local classes at `v`. -/
theorem eq_of_mem_commonNeighbors_of_not_localClassRel {G : SimpleGraph V}
    {α : G.twoTokenGraph ≃g G.twoTokenGraph} (hα : α ∈ edgeStateKernel G)
    {v : V} {a b : G.neighborSet v} (hrel : ¬ localClassRel G α v a b)
    {d d' : V} (hd : d ∈ G.commonNeighbors a.1 b.1) (hvd : v ≠ d)
    (hd' : d' ∈ G.commonNeighbors a.1 b.1) (hvd' : v ≠ d') : d' = d := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcn_ab, _⟩ :=
    exists_square_partner_of_not_localClassRel hα hrel
  rw [hcn_ab] at hd hd'; rcases hd with rfl | rfl; · exact (hvd rfl).elim
  · rcases hd' with rfl | rfl; exacts [(hvd' rfl).elim, rfl]
end LocalPartition

end Papers.arxiv_2610_14135
