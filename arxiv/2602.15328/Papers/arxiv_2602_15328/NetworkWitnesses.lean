module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, "Non-Stationary
   Covariance Functions for Spatial Data on Linear Networks", arXiv:2602.15328,
   https://arxiv.org/abs/2602.15328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2602_15328.LinearNetwork

/-!
# Planar 2D Linear Network Witnesses

Concrete non-degenerate planar linear network witnesses in `EuclideanSpace ℝ (Fin 2)`:

* `LinearNetwork.segmentNetwork`: single segment joining `(0, 0)` and `(L, 0)` with effective
  resistance `L`.
* `LinearNetwork.triangleNetwork`: triangle network on `(0, 0)`, `(1, 0)`, `(0, 1)` (not a tree).
* `LinearNetwork.thetaNetwork`: 4-vertex, 5-edge theta graph exhibiting three internally disjoint
  paths between `(0, 0)` and `(2, 0)`.

## Source correspondence

Sections 1 and 2 of Alfredo Alegría,
*Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
(`arXiv:2602.15328v2`, `main.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_15328

namespace LinearNetwork

open scoped LinearNetwork

/-- Planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

/-- Definitional expansion of `LinearNetwork.pt2`. -/
theorem pt2_def (x y : ℝ) : pt2 x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =] theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := rfl

@[simp, grind =] theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := rfl

/-- Coordinate injectivity of `pt2`. -/
theorem pt2_inj {x₁ y₁ x₂ y₂ : ℝ} : pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrFun (congrArg WithLp.ofLp h) 0, congrFun (congrArg WithLp.ofLp h) 1⟩,
    fun ⟨hx, hy⟩ ↦ by subst hx; subst hy; rfl⟩

private lemma mem_segment_pt2_coords {p q z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ segment ℝ p q) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ z 0 = (1 - θ) * p 0 + θ * q 0 ∧
      z 1 = (1 - θ) * p 1 + θ * q 1 := by
  rw [segment_eq_image] at hz; obtain ⟨θ, ⟨hθ₀, hθ₁⟩, hzeq⟩ := hz
  exact ⟨θ, hθ₀, hθ₁, by simpa [smul_eq_mul] using (congrFun (congrArg WithLp.ofLp hzeq) 0).symm,
    by simpa [smul_eq_mul] using (congrFun (congrArg WithLp.ofLp hzeq) 1).symm⟩

private lemma eq_pt2_of_coords {z : EuclideanSpace ℝ (Fin 2)} {x y : ℝ}
    (hx : z 0 = x) (hy : z 1 = y) : z = pt2 x y := by ext i; fin_cases i <;> assumption

private lemma sym2_eq_of_unordered_pair {V : Type*} {u₁ v₁ u₂ v₂ a b : V}
    (h₁ : u₁ = a ∧ v₁ = b ∨ u₁ = b ∧ v₁ = a) (h₂ : u₂ = a ∧ v₂ = b ∨ u₂ = b ∧ v₂ = a) :
    s(u₁, v₁) = s(u₂, v₂) := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩ <;>
    simp [h2a, h2b, Sym2.eq_swap]

private lemma mem_inter_of_pairs {α : Type*} {z u₁ v₁ u₂ v₂ a b c d : α}
    (h₁ : u₁ = a ∧ v₁ = b ∨ u₁ = b ∧ v₁ = a) (h₂ : u₂ = c ∧ v₂ = d ∨ u₂ = d ∧ v₂ = c)
    (hz₁ : z = a ∨ z = b) (hz₂ : z = c ∨ z = d) : z ∈ ({u₁, v₁} ∩ {u₂, v₂} : Set α) :=
  ⟨by rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [or_comm] using hz₁,
   by rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [or_comm] using hz₂⟩

private lemma sym2_val_ne_of_ne {S : Finset (EuclideanSpace ℝ (Fin 2))} {u₁ v₁ u₂ v₂ : S}
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) : s(u₁.1, v₁.1) ≠ s(u₂.1, v₂.1) := fun h ↦ by
  apply hne; rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [Subtype.ext a, Subtype.ext b]
  · rw [Subtype.ext a, Subtype.ext b, Sym2.eq_swap]

/-- Underlying 1-edge graph for `segmentNetwork`. -/
noncomputable def segmentGraph (L : ℝ) (hL : 0 < L) :
    SimpleGraph ({pt2 0 0, pt2 L 0} : Finset (EuclideanSpace ℝ (Fin 2))) where
  Adj u v := (u.1 = pt2 0 0 ∧ v.1 = pt2 L 0) ∨ (u.1 = pt2 L 0 ∧ v.1 = pt2 0 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> have hp := pt2_inj.mp (h0.symm.trans h1) <;> linarith⟩

/-- Definitional expansion of `segmentGraph` adjacency. -/
@[simp, grind =]
theorem segmentGraph_adj (L : ℝ) (hL : 0 < L)
    (u v : ({pt2 0 0, pt2 L 0} : Finset (EuclideanSpace ℝ (Fin 2)))) :
    (segmentGraph L hL).Adj u v ↔
      (u.1 = pt2 0 0 ∧ v.1 = pt2 L 0) ∨ (u.1 = pt2 L 0 ∧ v.1 = pt2 0 0) := Iff.rfl

/-- Single-segment linear network joining `(0, 0)` and `(L, 0)` in `ℝ²` for `0 < L`. -/
noncomputable def segmentNetwork (L : ℝ) (hL : 0 < L) : LinearNetwork where
  vertices := {pt2 0 0, pt2 L 0}
  graph := segmentGraph L hL
  connected := by
    have : Nonempty ({pt2 0 0, pt2 L 0} : Finset (EuclideanSpace ℝ (Fin 2))) :=
      ⟨⟨pt2 0 0, by simp⟩⟩
    let p₀ : ({pt2 0 0, pt2 L 0} : Finset (EuclideanSpace ℝ (Fin 2))) := ⟨pt2 0 0, by simp⟩
    have hreach : ∀ u, (segmentGraph L hL).Reachable u p₀ := fun u ↦ by
      have hu : u.1 = pt2 0 0 ∨ u.1 = pt2 L 0 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using u.2
      rcases hu with h | h
      · rw [show u = p₀ from Subtype.ext h]
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨h, rfl⟩)
    exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).trans (hreach v).symm
  segments_disjoint := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne; exfalso; apply hne
    have heq : ∀ {a b : ({pt2 0 0, pt2 L 0} : Finset (EuclideanSpace ℝ (Fin 2)))},
        (segmentGraph L hL).Adj a b → s(a, b) = s(⟨pt2 0 0, by simp⟩, ⟨pt2 L 0, by simp⟩) := by
      intro a b hab; rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [show a = ⟨pt2 0 0, by simp⟩ from Subtype.ext ha,
          show b = ⟨pt2 L 0, by simp⟩ from Subtype.ext hb]
      · rw [show a = ⟨pt2 L 0, by simp⟩ from Subtype.ext ha,
          show b = ⟨pt2 0 0, by simp⟩ from Subtype.ext hb, Sym2.eq_swap]
    exact (heq h₁).trans (heq h₂).symm

/-- Vertices of `segmentNetwork L hL`. -/
theorem segmentNetwork_vertices (L : ℝ) (hL : 0 < L) :
    (segmentNetwork L hL).vertices = {pt2 0 0, pt2 L 0} := rfl

/-- Graph of `segmentNetwork L hL`. -/
theorem segmentNetwork_graph (L : ℝ) (hL : 0 < L) :
    (segmentNetwork L hL).graph = segmentGraph L hL := rfl

/-- On `segmentNetwork L hL`, the effective resistance between `(0, 0)` and `(L, 0)` is `L`. -/
theorem segmentNetwork_effectiveResistance {L : ℝ} (hL : 0 < L) :
    let N := (segmentNetwork L hL).resistorNetwork
    N.effectiveResistance ⟨pt2 0 0, by simp [segmentNetwork_vertices]⟩
      ⟨pt2 L 0, by simp [segmentNetwork_vertices]⟩ = L := by
  intro N
  let a : (segmentNetwork L hL).vertices := ⟨pt2 0 0, by simp [segmentNetwork_vertices]⟩
  let b : (segmentNetwork L hL).vertices := ⟨pt2 L 0, by simp [segmentNetwork_vertices]⟩
  have hab : a ≠ b := fun h ↦ hL.ne' ((pt2_inj.mp (congrArg Subtype.val h)).1.symm)
  have hadj : (segmentNetwork L hL).graph.Adj a b := by
    dsimp [segmentNetwork, segmentGraph]; exact Or.inl ⟨rfl, rfl⟩
  have hdist : dist a.1 b.1 = L := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [a, b, Real.dist_eq, Real.sqrt_sq hL.le]
  let φ : (segmentNetwork L hL).vertices → ℝ := fun v ↦ if v = a then L else 0
  have hverts : ∀ x : (segmentNetwork L hL).vertices, x = a ∨ x = b := fun ⟨x, hx⟩ ↦ by
    simp only [segmentNetwork_vertices, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hcur : ∀ x y, x ≠ y → (segmentNetwork L hL).graph.Adj x y →
      φ x - φ y = (if x = a then L else -L) → N.netCurrent φ x = if x = a then 1 else -1 :=
    fun x y hxy hax hφd ↦ by
      rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply, Finset.sum_eq_single y]
      · have hd : dist x.1 y.1 = L := by
          rcases hverts x with rfl | rfl <;> rcases hverts y with rfl | rfl
          · exact absurd rfl hxy
          · exact hdist
          · rw [dist_comm]; exact hdist
          · exact absurd rfl hxy
        rw [resistorNetwork_conductance, (segmentNetwork L hL).conductance_of_adj hax, hd, hφd]
        split_ifs <;> simp [inv_mul_cancel₀ hL.ne']
      · intro z _ hzy; by_cases hzx : z = x
        · simp [hzx, N.conductance_self]
        · exfalso; rcases hverts x with rfl | rfl <;> rcases hverts y with rfl | rfl <;>
            rcases hverts z with rfl | rfl <;> first | exact hxy rfl | exact hzx rfl | exact hzy rfl
      · intro h; exact absurd (Finset.mem_univ y) h
  have hφ : N.IsUnitPotential a b φ := by
    rw [N.isUnitPotential_iff_of_ne hab]; refine ⟨?_, ?_, fun x hxa hxb ↦ ?_⟩
    · simpa [φ, hab.symm] using hcur a b hab hadj (by simp [φ, hab.symm])
    · simpa [φ, hab.symm] using hcur b a hab.symm hadj.symm (by simp [φ, hab.symm])
    · rcases hverts x with rfl | rfl <;> [exact absurd rfl hxa; exact absurd rfl hxb]
  rw [N.effectiveResistance_eq_of_isUnitPotential hφ]; simp [φ, hab.symm]

private lemma triangle_seg_coords {u v z : EuclideanSpace ℝ (Fin 2)}
    (hu : u = pt2 0 0 ∨ u = pt2 1 0 ∨ u = pt2 0 1)
    (hv : v = pt2 0 0 ∨ v = pt2 1 0 ∨ v = pt2 0 1) (huv : u ≠ v) (hz : z ∈ segment ℝ u v) :
    ((u = pt2 0 0 ∧ v = pt2 1 0 ∨ u = pt2 1 0 ∧ v = pt2 0 0) ∧ z 1 = 0) ∨
      ((u = pt2 0 0 ∧ v = pt2 0 1 ∨ u = pt2 0 1 ∧ v = pt2 0 0) ∧ z 0 = 0) ∨
      ((u = pt2 1 0 ∧ v = pt2 0 1 ∨ u = pt2 0 1 ∧ v = pt2 1 0) ∧ z 0 + z 1 = 1) := by
  obtain ⟨_, _, _, hz0, hz1⟩ := mem_segment_pt2_coords hz
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp only [pt2_zero, pt2_one] at hz0 hz1
  all_goals try exact absurd rfl huv
  · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by linarith⟩
  · exact Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by linarith⟩)
  · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by linarith⟩
  · exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by linarith⟩)
  · exact Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by linarith⟩)
  · exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by linarith⟩)

/-- Planar triangle linear network on `(0, 0)`, `(1, 0)`, and `(0, 1)` in `ℝ²`. -/
noncomputable def triangleNetwork : LinearNetwork where
  vertices := {pt2 0 0, pt2 1 0, pt2 0 1}
  graph := ⊤
  connected := by
    have : Nonempty ({pt2 0 0, pt2 1 0, pt2 0 1} : Finset (EuclideanSpace ℝ (Fin 2))) :=
      ⟨⟨pt2 0 0, by simp⟩⟩
    exact SimpleGraph.Connected.mk fun u v ↦ by
      by_cases huv : u = v; · subst huv; exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable huv
  segments_disjoint := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne z ⟨hz₁, hz₂⟩
    have hm : ∀ w : ({pt2 0 0, pt2 1 0, pt2 0 1} : Finset (EuclideanSpace ℝ (Fin 2))),
        w.1 = pt2 0 0 ∨ w.1 = pt2 1 0 ∨ w.1 = pt2 0 1 := fun w ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using w.2
    have h₁' := triangle_seg_coords (hm u₁) (hm v₁) (fun h ↦ h₁ (Subtype.ext h)) hz₁
    have h₂' := triangle_seg_coords (hm u₂) (hm v₂) (fun h ↦ h₂ (Subtype.ext h)) hz₂
    have hne_val := sym2_val_ne_of_ne hne
    rcases h₁' with ⟨hp₁, hz1⟩ | ⟨hp₁, hz1⟩ | ⟨hp₁, hz1⟩ <;>
      rcases h₂' with ⟨hp₂, hz2⟩ | ⟨hp₂, hz2⟩ | ⟨hp₂, hz2⟩
    all_goals
      first
      | exact absurd (sym2_eq_of_unordered_pair hp₁ hp₂) hne_val
      | exact mem_inter_of_pairs hp₁ hp₂ (Or.inl (eq_pt2_of_coords (by linarith) (by linarith)))
          (Or.inl (eq_pt2_of_coords (by linarith) (by linarith)))
      | exact mem_inter_of_pairs hp₁ hp₂ (Or.inr (eq_pt2_of_coords (by linarith) (by linarith)))
          (Or.inl (eq_pt2_of_coords (by linarith) (by linarith)))
      | exact mem_inter_of_pairs hp₁ hp₂ (Or.inr (eq_pt2_of_coords (by linarith) (by linarith)))
          (Or.inr (eq_pt2_of_coords (by linarith) (by linarith)))
      | exact mem_inter_of_pairs hp₁ hp₂ (Or.inl (eq_pt2_of_coords (by linarith) (by linarith)))
          (Or.inr (eq_pt2_of_coords (by linarith) (by linarith)))

/-- Vertices of `triangleNetwork`. -/
theorem triangleNetwork_vertices :
    triangleNetwork.vertices = {pt2 0 0, pt2 1 0, pt2 0 1} := rfl

/-- Graph of `triangleNetwork`. -/
theorem triangleNetwork_graph : triangleNetwork.graph = ⊤ := rfl

/-- `triangleNetwork` is not a tree (it contains a 3-cycle). -/
theorem triangleNetwork_not_isTree : ¬ triangleNetwork.graph.IsTree := by
  intro ht; have hcard := ht.card_edgeFinset
  have h01 : pt2 0 0 ≠ pt2 1 0 := fun h ↦ by have hp := pt2_inj.mp h; norm_num at hp
  have h02 : pt2 0 0 ≠ pt2 0 1 := fun h ↦ by have hp := pt2_inj.mp h; norm_num at hp
  have h12 : pt2 1 0 ≠ pt2 0 1 := fun h ↦ by have hp := pt2_inj.mp h; norm_num at hp
  have hv : Fintype.card triangleNetwork.vertices = 3 := by
    change Fintype.card ({pt2 0 0, pt2 1 0, pt2 0 1} : Finset (EuclideanSpace ℝ (Fin 2))) = 3
    rw [Fintype.card_coe, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [h01, h02, h12]
  have he : triangleNetwork.graph.edgeFinset.card = 3 := by
    have he1 : triangleNetwork.graph.edgeFinset.card =
        (@SimpleGraph.edgeFinset _ (⊤ : SimpleGraph triangleNetwork.vertices)
          (SimpleGraph.fintypeEdgeSet _)).card := by
      simp only [SimpleGraph.edgeFinset_card]; congr 1; exact Subsingleton.elim _ _
    rw [he1, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hv]; decide
  omega

/-- Underlying 5-edge graph for `thetaNetwork`. -/
noncomputable def thetaGraph :
    SimpleGraph ({pt2 0 0, pt2 2 0, pt2 1 1, pt2 1 (-1)} : Finset (EuclideanSpace ℝ (Fin 2))) where
  Adj u v := u ≠ v ∧
    ¬ (u.1 = pt2 1 1 ∧ v.1 = pt2 1 (-1)) ∧ ¬ (u.1 = pt2 1 (-1) ∧ v.1 = pt2 1 1)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩, fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Definitional expansion of `thetaGraph` adjacency. -/
@[simp, grind =]
theorem thetaGraph_adj
    (u v : ({pt2 0 0, pt2 2 0, pt2 1 1, pt2 1 (-1)} : Finset (EuclideanSpace ℝ (Fin 2)))) :
    thetaGraph.Adj u v ↔ u ≠ v ∧
      ¬ (u.1 = pt2 1 1 ∧ v.1 = pt2 1 (-1)) ∧ ¬ (u.1 = pt2 1 (-1) ∧ v.1 = pt2 1 1) := Iff.rfl

private lemma theta_seg_coords {u v z : EuclideanSpace ℝ (Fin 2)}
    (hu : u = pt2 0 0 ∨ u = pt2 2 0 ∨ u = pt2 1 1 ∨ u = pt2 1 (-1))
    (hv : v = pt2 0 0 ∨ v = pt2 2 0 ∨ v = pt2 1 1 ∨ v = pt2 1 (-1))
    (hnb : ¬ (u = pt2 1 1 ∧ v = pt2 1 (-1)) ∧ ¬ (u = pt2 1 (-1) ∧ v = pt2 1 1))
    (huv : u ≠ v) (hz : z ∈ segment ℝ u v) :
    ((u = pt2 0 0 ∧ v = pt2 2 0 ∨ u = pt2 2 0 ∧ v = pt2 0 0) ∧ z 1 = 0 ∧ 0 ≤ z 0 ∧ z 0 ≤ 2) ∨
      ((u = pt2 0 0 ∧ v = pt2 1 1 ∨ u = pt2 1 1 ∧ v = pt2 0 0) ∧ z 1 = z 0 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1) ∨
      ((u = pt2 1 1 ∧ v = pt2 2 0 ∨ u = pt2 2 0 ∧ v = pt2 1 1) ∧
        z 0 + z 1 = 2 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1) ∨
      ((u = pt2 0 0 ∧ v = pt2 1 (-1) ∨ u = pt2 1 (-1) ∧ v = pt2 0 0) ∧
        z 1 = -z 0 ∧ -1 ≤ z 1 ∧ z 1 ≤ 0) ∨
      ((u = pt2 1 (-1) ∧ v = pt2 2 0 ∨ u = pt2 2 0 ∧ v = pt2 1 (-1)) ∧
        z 0 - z 1 = 2 ∧ -1 ≤ z 1 ∧ z 1 ≤ 0) := by
  obtain ⟨_, hθ₀, hθ₁, hz0, hz1⟩ := mem_segment_pt2_coords hz
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp only [pt2_zero, pt2_one] at hz0 hz1
  all_goals try (exfalso; first | exact huv rfl | exact hnb.1 ⟨rfl, rfl⟩ | exact hnb.2 ⟨rfl, rfl⟩)
  · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by linarith, by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by linarith, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩,
      by linarith, by linarith, by linarith⟩)))
  · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by linarith, by linarith, by linarith⟩
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by linarith, by linarith, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩,
      by linarith, by linarith, by linarith⟩)))
  · exact Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by linarith, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by linarith, by linarith, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩,
      by linarith, by linarith, by linarith⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩,
      by linarith, by linarith, by linarith⟩)))

/-- Planar theta network with 4 vertices `(0,0)`, `(2,0)`, `(1,1)`, `(1,-1)` and 5 edges
forming three internally disjoint paths from `(0,0)` to `(2,0)`. -/
noncomputable def thetaNetwork : LinearNetwork where
  vertices := {pt2 0 0, pt2 2 0, pt2 1 1, pt2 1 (-1)}
  graph := thetaGraph
  connected := by
    have : Nonempty ({pt2 0 0, pt2 2 0, pt2 1 1, pt2 1 (-1)} :
        Finset (EuclideanSpace ℝ (Fin 2))) := ⟨⟨pt2 0 0, by simp⟩⟩
    let pL : ({pt2 0 0, pt2 2 0, pt2 1 1, pt2 1 (-1)} :
        Finset (EuclideanSpace ℝ (Fin 2))) := ⟨pt2 0 0, by simp⟩
    have htopL : ∀ w, thetaGraph.Reachable w pL := fun ⟨w, hw⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Reachable.rfl
      all_goals
        refine SimpleGraph.Adj.reachable ⟨fun h ↦ ?_, fun ⟨_, k⟩ ↦ ?_, fun ⟨_, k⟩ ↦ ?_⟩ <;>
        dsimp only [pL] at * <;>
        have hp := pt2_inj.mp (by first | exact k | exact congrArg Subtype.val h) <;>
        norm_num at hp
    exact SimpleGraph.Connected.mk fun u v ↦ (htopL u).trans (htopL v).symm
  segments_disjoint := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne z ⟨hz₁, hz₂⟩
    obtain ⟨hne₁, hnb₁⟩ := (thetaGraph_adj u₁ v₁).mp h₁
    obtain ⟨hne₂, hnb₂⟩ := (thetaGraph_adj u₂ v₂).mp h₂
    have hm : ∀ w : ({pt2 0 0, pt2 2 0, pt2 1 1, pt2 1 (-1)} : Finset (EuclideanSpace ℝ (Fin 2))),
        w.1 = pt2 0 0 ∨ w.1 = pt2 2 0 ∨ w.1 = pt2 1 1 ∨ w.1 = pt2 1 (-1) := fun w ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using w.2
    have h₁' := theta_seg_coords (hm u₁) (hm v₁) hnb₁ (fun h ↦ hne₁ (Subtype.ext h)) hz₁
    have h₂' := theta_seg_coords (hm u₂) (hm v₂) hnb₂ (fun h ↦ hne₂ (Subtype.ext h)) hz₂
    have hne_val := sym2_val_ne_of_ne hne
    rcases lt_trichotomy (z 1) 0 with hyneg | hy0 | hypos
    · rcases h₁' with ⟨_, ha₁, _⟩ | ⟨_, _, ha₁, _⟩ | ⟨_, _, ha₁, _⟩ | ⟨hp₁, _⟩ | ⟨hp₁, _⟩ <;>
        rcases h₂' with ⟨_, ha₂, _⟩ | ⟨_, _, ha₂, _⟩ | ⟨_, _, ha₂, _⟩ | ⟨hp₂, _⟩ | ⟨hp₂, _⟩
      all_goals
        first
        | (exfalso; linarith) | exact absurd (sym2_eq_of_unordered_pair hp₁ hp₂) hne_val
        | exact mem_inter_of_pairs hp₁ hp₂ (Or.inr (eq_pt2_of_coords (by linarith) (by linarith)))
            (Or.inl (eq_pt2_of_coords (by linarith) (by linarith)))
        | exact mem_inter_of_pairs hp₁ hp₂ (Or.inl (eq_pt2_of_coords (by linarith) (by linarith)))
            (Or.inr (eq_pt2_of_coords (by linarith) (by linarith)))
    · rcases h₁' with ⟨hp₁, _⟩ | ⟨hp₁, _⟩ | ⟨hp₁, _⟩ | ⟨hp₁, _⟩ | ⟨hp₁, _⟩ <;>
        rcases h₂' with ⟨hp₂, _⟩ | ⟨hp₂, _⟩ | ⟨hp₂, _⟩ | ⟨hp₂, _⟩ | ⟨hp₂, _⟩
      all_goals
        first
        | exact absurd (sym2_eq_of_unordered_pair hp₁ hp₂) hne_val | (exfalso; linarith)
        | exact mem_inter_of_pairs hp₁ hp₂ (Or.inl (eq_pt2_of_coords (by linarith) hy0))
            (Or.inl (eq_pt2_of_coords (by linarith) hy0))
        | exact mem_inter_of_pairs hp₁ hp₂ (Or.inr (eq_pt2_of_coords (by linarith) hy0))
            (Or.inr (eq_pt2_of_coords (by linarith) hy0))
    · rcases h₁' with ⟨_, ha₁, _⟩ | ⟨hp₁, _⟩ | ⟨hp₁, _⟩ | ⟨_, _, _, ha₁⟩ | ⟨_, _, _, ha₁⟩ <;>
        rcases h₂' with ⟨_, ha₂, _⟩ | ⟨hp₂, _⟩ | ⟨hp₂, _⟩ | ⟨_, _, _, ha₂⟩ | ⟨_, _, _, ha₂⟩
      all_goals
        first
        | (exfalso; linarith) | exact absurd (sym2_eq_of_unordered_pair hp₁ hp₂) hne_val
        | exact mem_inter_of_pairs hp₁ hp₂ (Or.inr (eq_pt2_of_coords (by linarith) (by linarith)))
            (Or.inl (eq_pt2_of_coords (by linarith) (by linarith)))
        | exact mem_inter_of_pairs hp₁ hp₂ (Or.inl (eq_pt2_of_coords (by linarith) (by linarith)))
            (Or.inr (eq_pt2_of_coords (by linarith) (by linarith)))

/-- Vertices of `thetaNetwork`. -/
theorem thetaNetwork_vertices :
    thetaNetwork.vertices = {pt2 0 0, pt2 2 0, pt2 1 1, pt2 1 (-1)} := rfl

/-- Graph of `thetaNetwork`. -/
theorem thetaNetwork_graph : thetaNetwork.graph = thetaGraph := rfl

/-- On `thetaNetwork`, there exist three pairwise internally vertex-disjoint simple paths joining
`(0, 0)` to `(2, 0)`. -/
theorem thetaNetwork_three_paths :
    let vL : thetaNetwork.vertices := ⟨pt2 0 0, by simp [thetaNetwork_vertices]⟩
    let vR : thetaNetwork.vertices := ⟨pt2 2 0, by simp [thetaNetwork_vertices]⟩
    ∃ p₁ p₂ p₃ : thetaNetwork.graph.Path vL vR, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      (∀ x, x ∈ p₁.1.support → x ∈ p₂.1.support → x = vL ∨ x = vR) ∧
      (∀ x, x ∈ p₁.1.support → x ∈ p₃.1.support → x = vL ∨ x = vR) ∧
      (∀ x, x ∈ p₂.1.support → x ∈ p₃.1.support → x = vL ∨ x = vR) := by
  intro vL vR; let vT : thetaNetwork.vertices := ⟨pt2 1 1, by simp [thetaNetwork_vertices]⟩
  let vB : thetaNetwork.vertices := ⟨pt2 1 (-1), by simp [thetaNetwork_vertices]⟩
  have hTB : vT ≠ vB := fun h ↦ by have hp := pt2_inj.mp (congrArg Subtype.val h); norm_num at hp
  have adj_of : ∀ {x y : thetaNetwork.vertices}, x.1 0 ≠ y.1 0 → (x.1 0 ≠ 1 ∨ y.1 0 ≠ 1) →
      thetaNetwork.graph.Adj x y := fun hx h1 ↦
    ⟨fun h ↦ hx (congrArg (fun p : thetaNetwork.vertices ↦ p.1 0) h),
      fun ⟨a, b⟩ ↦ by rcases h1 with h | h <;> [rw [a] at h; rw [b] at h] <;> simp at h,
      fun ⟨a, b⟩ ↦ by rcases h1 with h | h <;> [rw [a] at h; rw [b] at h] <;> simp at h⟩
  have hLR := adj_of (x := vL) (y := vR) (by simp [vL, vR]) (Or.inl (by simp [vL]))
  have hLT := adj_of (x := vL) (y := vT) (by simp [vL, vT]) (Or.inl (by simp [vL]))
  have hTR := adj_of (x := vT) (y := vR) (by simp [vT, vR]) (Or.inr (by simp [vR]))
  have hLB := adj_of (x := vL) (y := vB) (by simp [vL, vB]) (Or.inl (by simp [vL]))
  have hBR := adj_of (x := vB) (y := vR) (by simp [vB, vR]) (Or.inr (by simp [vR]))
  let p₁ : thetaNetwork.graph.Path vL vR :=
    ⟨hLR.toWalk, SimpleGraph.Walk.IsPath.mk' (by simp [SimpleGraph.Adj.toWalk, hLR.ne])⟩
  let p₂ : thetaNetwork.graph.Path vL vR := ⟨.cons hLT hTR.toWalk,
    SimpleGraph.Walk.IsPath.mk' (by simp [SimpleGraph.Adj.toWalk, hLT.ne, hTR.ne, hLR.ne])⟩
  let p₃ : thetaNetwork.graph.Path vL vR := ⟨.cons hLB hBR.toWalk,
    SimpleGraph.Walk.IsPath.mk' (by simp [SimpleGraph.Adj.toWalk, hLB.ne, hBR.ne, hLR.ne])⟩
  refine ⟨p₁, p₂, p₃,
    fun h ↦ by have hl := congrArg (fun p : thetaNetwork.graph.Path vL vR ↦ p.1.length) h
               simp [p₁, p₂, SimpleGraph.Adj.toWalk] at hl,
    fun h ↦ by have hl := congrArg (fun p : thetaNetwork.graph.Path vL vR ↦ p.1.length) h
               simp [p₁, p₃, SimpleGraph.Adj.toWalk] at hl,
    fun h ↦ by have hs := congrArg (fun p : thetaNetwork.graph.Path vL vR ↦ p.1.support) h
               simp only [p₂, p₃, SimpleGraph.Walk.support_cons, SimpleGraph.Adj.toWalk,
                 SimpleGraph.Walk.support_nil, List.cons.injEq] at hs; exact hTB hs.2.1,
    fun x hx₁ _ ↦ by simpa [p₁, SimpleGraph.Adj.toWalk] using hx₁,
    fun x hx₁ _ ↦ by simpa [p₁, SimpleGraph.Adj.toWalk] using hx₁,
    fun x hx₂ hx₃ ↦ by
      simp only [p₂, p₃, SimpleGraph.Walk.support_cons, SimpleGraph.Adj.toWalk,
        SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx₂ hx₃
      rcases hx₂ with h | h | h <;> rcases hx₃ with k | k | k
      all_goals first | exact Or.inl h | exact Or.inr h | exact Or.inl k | exact Or.inr k |
        exact absurd (h.symm.trans k) hTB⟩

end LinearNetwork

end Papers.arxiv_2602_15328
