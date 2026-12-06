module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Bennouna, Amine Bennouna, Saurabh
   Amin, Asuman Ozdaglar, "Data Informativeness in Linear Optimization under Uncertainty",
   arXiv:2602.15365v1, https://arxiv.org/abs/2602.15365. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Combinatorics.SpectralGraph.IncidenceRank
public import PaperLib.Optimization.Combinatorial.ShortestPath
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_15365.ReachableSolutions

/-!
# Applications: Minimal Cost Subway Line Design and Hiring Interviews

Formalization of Section 5 of Bennouna, Bennouna, Amin, and
Ozdaglar (`arXiv:2602.15365v1`), proved under standard Lean axioms:

1. **Total-unimodularity engine**: `incidenceMatrix_isTotallyUnimodular`,
   `quiverIncidenceMatrix_isTotallyUnimodular`, and `hiringConstraintMatrix_isTotallyUnimodular`
   via `PaperLib`'s canonical `Matrix.isTotallyUnimodular_of_col_signed`.
2. **Minimal Cost Subway Line Design (Section 5.1)**:
   `shortestPathPolytope` integrality, `Quiver.Path` bridge (`pathFlowVec`,
   `sInf_shortestPathPolytope_eq_shortestPathDist`), `boxUncertaintySet` / `boxOpenUncertaintySet`
   monotonicity, fixed-edge exclusion, cycle differences, and
   `subway_basisQuerySet_isSufficient_and_minimal`.
3. **Hiring Interviews (Section 5.2)**:
   `vanillaHiringPolytope` and `experienceHiringPolytope` integrality and LP equivalences,
   `hiringUncertaintySet` radius monotonicity, and
   `exists_experience_strictly_more_missingInfo_than_vanilla`.

## Formalization notes

None.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix Pointwise InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2602_15365

/-! ### 1. Shared Total-Unimodularity Engine -/

section TotalUnimodularityEngine

/-- Directed incidence matrix of edges `E` on vertices `V` with source `src` and target `dst`. -/
abbrev incidenceMatrix {V E : Type*} [DecidableEq V] (src dst : E → V) : Matrix V E ℤ :=
  SimpleGraph.orientedIncMatrix ℤ src dst
/-- Definitional unfolding of `incidenceMatrix`. -/
theorem incidenceMatrix_def {V E : Type*} [DecidableEq V] (src dst : E → V) :
    incidenceMatrix src dst =
      Matrix.of fun v e ↦ (if v = src e then 1 else 0) - (if v = dst e then 1 else 0) :=
  SimpleGraph.orientedIncMatrix_def ℤ src dst
@[simp, grind =]
theorem incidenceMatrix_apply {V E : Type*} [DecidableEq V] (src dst : E → V) (v : V) (e : E) :
    incidenceMatrix src dst v e = (if v = src e then 1 else 0) - (if v = dst e then 1 else 0) :=
  SimpleGraph.orientedIncMatrix_apply ℤ src dst v e

/-- Every directed graph incidence matrix `incidenceMatrix src dst` is totally unimodular. -/
theorem incidenceMatrix_isTotallyUnimodular {V E : Type*} [DecidableEq V] (src dst : E → V) :
    (incidenceMatrix src dst).IsTotallyUnimodular := by
  refine Matrix.isTotallyUnimodular_of_col_signed (fun v e ↦ ?_)
    (fun e v₁ v₂ h₁ h₂ ↦ ?_) (fun e v₁ v₂ h₁ h₂ ↦ ?_)
  · simp only [incidenceMatrix_apply]
    split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩
  · simp only [incidenceMatrix_apply] at h₁ h₂; split_ifs at h₁ <;> split_ifs at h₂ <;> simp_all
  · simp only [incidenceMatrix_apply] at h₁ h₂; split_ifs at h₁ <;> split_ifs at h₂ <;> simp_all

/-- Directed incidence matrix of a `Quiver V` over all arrows `Σ p : V × V, p.1 ⟶ p.2`. -/
def quiverIncidenceMatrix (V : Type*) [Quiver V] [DecidableEq V] :
    Matrix V (Σ p : V × V, p.1 ⟶ p.2) ℤ := incidenceMatrix (fun e ↦ e.1.1) (fun e ↦ e.1.2)
/-- Definitional unfolding of `quiverIncidenceMatrix`. -/
theorem quiverIncidenceMatrix_def (V : Type*) [Quiver V] [DecidableEq V] :
    quiverIncidenceMatrix V = incidenceMatrix (fun e ↦ e.1.1) (fun e ↦ e.1.2) := rfl
@[simp, grind =]
theorem quiverIncidenceMatrix_apply (V : Type*) [Quiver V] [DecidableEq V] (v : V)
    (e : Σ p : V × V, p.1 ⟶ p.2) :
    quiverIncidenceMatrix V v e = (if v = e.1.1 then 1 else 0) - (if v = e.1.2 then 1 else 0) :=
  rfl

/-- The directed incidence matrix of any quiver `V` is totally unimodular. -/
theorem quiverIncidenceMatrix_isTotallyUnimodular (V : Type*) [Quiver V] [DecidableEq V] :
    (quiverIncidenceMatrix V).IsTotallyUnimodular := incidenceMatrix_isTotallyUnimodular _ _

/-- Constraint matrix for experience-constrained hiring on `d` candidates with `r` demographic
groups `I : Fin r → Finset (Fin d)`. -/
def hiringConstraintMatrix {d r : ℕ} (I : Fin r → Finset (Fin d)) :
    Matrix (Unit ⊕ Fin r) (Fin d) ℤ :=
  Matrix.of fun k i ↦ match k with | Sum.inl () => 1 | Sum.inr j => if i ∈ I j then 1 else 0
/-- Definitional unfolding of `hiringConstraintMatrix`. -/
theorem hiringConstraintMatrix_def {d r : ℕ} (I : Fin r → Finset (Fin d)) :
    hiringConstraintMatrix I = Matrix.of fun k i ↦
      match k with | Sum.inl () => 1 | Sum.inr j => if i ∈ I j then 1 else 0 := rfl
@[simp, grind =]
theorem hiringConstraintMatrix_apply {d r : ℕ} (I : Fin r → Finset (Fin d))
    (k : Unit ⊕ Fin r) (i : Fin d) :
    hiringConstraintMatrix I k i =
      match k with | Sum.inl () => 1 | Sum.inr j => if i ∈ I j then 1 else 0 := rfl

/-- When `I : Fin r → Finset (Fin d)` are pairwise disjoint, `hiringConstraintMatrix I` is
totally unimodular. -/
theorem hiringConstraintMatrix_isTotallyUnimodular {d r : ℕ} {I : Fin r → Finset (Fin d)}
    (hI : Pairwise (Function.onFun Disjoint I)) :
    (hiringConstraintMatrix I).IsTotallyUnimodular := by
  let s : Unit ⊕ Fin r → SignType := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)
  let M : Matrix (Unit ⊕ Fin r) (Fin d) ℤ :=
    Matrix.of fun k i ↦ (s k : ℤ) * hiringConstraintMatrix I k i
  have hM_tu : M.IsTotallyUnimodular := by
    refine Matrix.isTotallyUnimodular_of_col_signed (fun k i ↦ ?_) ?_ ?_
    · rcases k with ⟨⟩ | j <;> simp only [M, Matrix.of_apply, s, Sum.elim_inl, Sum.elim_inr,
        SignType.coe_neg, SignType.coe_one, hiringConstraintMatrix_apply]
      · exact ⟨-1, by simp⟩
      · split_ifs
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
    · rintro i (⟨⟩ | j₁) (⟨⟩ | j₂) h₁ h₂
      · rfl
      · simp [M, s] at h₁
      · simp [M, s] at h₂
      · simp only [M, s, Matrix.of_apply, Sum.elim_inr, SignType.coe_one, one_mul,
          hiringConstraintMatrix_apply] at h₁ h₂
        split_ifs at h₁ with hi₁ <;> split_ifs at h₂ with hi₂ <;> try contradiction
        by_contra hne
        exact Finset.disjoint_left.mp (hI fun h ↦ hne (congrArg Sum.inr h)) hi₁ hi₂
    · rintro i (⟨⟩ | j₁) (⟨⟩ | j₂) h₁ h₂ <;>
        first | rfl | (simp [M, s] at h₁; split_ifs at h₁) | (simp [M, s] at h₂; split_ifs at h₂)
  rw [show hiringConstraintMatrix I = Matrix.of fun k i ↦ (s k : ℤ) * M k i by
    ext (⟨⟩ | j) i <;> simp [M, s]]
  exact hM_tu.mul_row_sign s

end TotalUnimodularityEngine

/-! ### 2. Application 1: Minimal Cost Subway Line Design -/

section SubwayLineDesign

/-- Flow-balance right-hand side `τ` for an `s`-`t` unit flow (`1` at `s`, `-1` at `t`). -/
def flowBalanceVec {V : Type*} [DecidableEq V] (s t v : V) : ℤ :=
  (if v = s then 1 else 0) - (if v = t then 1 else 0)
/-- Definitional unfolding of `flowBalanceVec`. -/
theorem flowBalanceVec_def {V : Type*} [DecidableEq V] (s t v : V) :
    flowBalanceVec s t v = (if v = s then 1 else 0) - (if v = t then 1 else 0) := rfl
@[simp, grind =]
theorem flowBalanceVec_apply {V : Type*} [DecidableEq V] (s t v : V) :
    flowBalanceVec s t v = (if v = s then 1 else 0) - (if v = t then 1 else 0) := rfl

/-- Coordinate-space LP relaxation `{x ∈ [0, 1]^E | A_ℝ *ᵥ x = τ_ℝ}` of the `s`-`t` shortest-path
min-flow problem. -/
def shortestPathPolytopeSet {V E : Type*} [Fintype E] [DecidableEq V] (src dst : E → V)
    (s t : V) : Set (E → ℝ) :=
  {x | (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    (incidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x = fun v ↦ (flowBalanceVec s t v : ℝ)}
/-- Definitional unfolding of `shortestPathPolytopeSet`. -/
theorem shortestPathPolytopeSet_def {V E : Type*} [Fintype E] [DecidableEq V] (src dst : E → V)
    (s t : V) : shortestPathPolytopeSet src dst s t =
      {x | (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ (incidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x =
        fun v ↦ (flowBalanceVec s t v : ℝ)} := rfl
@[simp, grind =]
theorem mem_shortestPathPolytopeSet_iff {V E : Type*} [Fintype E] [DecidableEq V]
    {src dst : E → V} {s t : V} {x : E → ℝ} :
    x ∈ shortestPathPolytopeSet src dst s t ↔ (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      (incidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x =
        fun v ↦ (flowBalanceVec s t v : ℝ) := Iff.rfl

/-- Euclidean-space LP relaxation `{x ∈ [0, 1]^E | A_ℝ *ᵥ x.ofLp = τ_ℝ}` of the `s`-`t`
shortest-path min-flow problem. -/
def shortestPathPolytope {V E : Type*} [Fintype E] [DecidableEq V] (src dst : E → V)
    (s t : V) : Set (EuclideanSpace ℝ E) :=
  {x | (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    (incidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x.ofLp =
      fun v ↦ (flowBalanceVec s t v : ℝ)}
/-- Definitional unfolding of `shortestPathPolytope`. -/
theorem shortestPathPolytope_def {V E : Type*} [Fintype E] [DecidableEq V] (src dst : E → V)
    (s t : V) : shortestPathPolytope src dst s t =
      {x | (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ (incidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x.ofLp =
        fun v ↦ (flowBalanceVec s t v : ℝ)} := rfl
@[simp, grind =]
theorem mem_shortestPathPolytope_iff {V E : Type*} [Fintype E] [DecidableEq V]
    {src dst : E → V} {s t : V} {x : EuclideanSpace ℝ E} :
    x ∈ shortestPathPolytope src dst s t ↔ (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      (incidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ x.ofLp =
        fun v ↦ (flowBalanceVec s t v : ℝ) := Iff.rfl

/-- Relating `shortestPathPolytope` to `shortestPathPolytopeSet` under `WithLp.ofLp`. -/
theorem shortestPathPolytope_eq_preimage {V E : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (s t : V) :
    shortestPathPolytope src dst s t =
      (EuclideanSpace.equiv E ℝ) ⁻¹' shortestPathPolytopeSet src dst s t := rfl

private lemma binary_of_box_and_int {E : Type*} {x : E → ℝ}
    (hbox : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hxint : x ∈ intPoints E) : ∀ e, x e = 0 ∨ x e = 1 := fun e ↦ by
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxint e
  have hboxe := hbox e; rw [← hz] at hboxe ⊢
  have hz0 : 0 ≤ z := by exact_mod_cast hboxe.1
  have hz1 : z ≤ 1 := by exact_mod_cast hboxe.2
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp

private lemma intCast_of_binary {E : Type*} {x : E → ℝ}
    (hbin : ∀ e, x e = 0 ∨ x e = 1) : x ∈ intPoints E :=
  mem_intPoints_iff.mpr fun e ↦ (hbin e).elim (fun h ↦ ⟨0, by simp [h]⟩) fun h ↦ ⟨1, by simp [h]⟩

private lemma convexHull_binary_eq_of_integerHull {E : Type*} [Finite E]
    (S_fun : Set (E → ℝ)) (S_euc : Set (EuclideanSpace ℝ E))
    (hbox : ∀ x ∈ S_fun, ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hint : integerHull S_fun = S_fun)
    (hmem : ∀ x : EuclideanSpace ℝ E, x ∈ S_euc ↔ x.ofLp ∈ S_fun) :
    convexHull ℝ {x ∈ S_euc | ∀ e, x e = 0 ∨ x e = 1} = S_euc := by
  let _ := Fintype.ofFinite E
  let eL : (E → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E := (EuclideanSpace.equiv E ℝ).symm.toLinearEquiv
  have himg_bin : eL '' (S_fun ∩ intPoints E) = {x ∈ S_euc | ∀ e, x e = 0 ∨ x e = 1} := by
    ext x; simp only [Set.mem_image, Set.mem_inter_iff, hmem]
    exact ⟨fun ⟨y, ⟨hy, hyint⟩, hyx⟩ ↦ hyx ▸ ⟨hy, binary_of_box_and_int (hbox y hy) hyint⟩,
      fun ⟨hx, hxbin⟩ ↦ ⟨x.ofLp, ⟨hx, intCast_of_binary hxbin⟩, rfl⟩⟩
  have himg_poly : eL '' S_fun = S_euc := by
    ext x; simp only [Set.mem_image, hmem]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
  rw [← himg_bin, ← LinearMap.image_convexHull, ← integerHull_def, hint, himg_poly]

/-- **Shortest-path LP integrality (coordinate form)**: the integer hull of
`shortestPathPolytopeSet src dst s t` coincides with `shortestPathPolytopeSet src dst s t`. -/
theorem shortestPathPolytopeSet_integerHull_eq {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] (src dst : E → V) (s t : V) :
    integerHull (shortestPathPolytopeSet src dst s t) = shortestPathPolytopeSet src dst s t := by
  let _ := Fintype.ofFinite V
  let A_ℝ := (incidenceMatrix src dst).map (Int.cast : ℤ → ℝ)
  let b := flowBalanceVec s t
  have heq : shortestPathPolytopeSet src dst s t =
      {x : E → ℝ | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun v ↦ (b v : ℝ)) ≤ A_ℝ *ᵥ x ∧ A_ℝ *ᵥ x ≤ (fun v ↦ (b v : ℝ))} := by
    ext x; simp only [mem_shortestPathPolytopeSet_iff, Set.mem_ofPred_eq, Pi.le_def,
      Int.cast_zero, Int.cast_one]
    exact ⟨fun ⟨hbox, hm⟩ ↦ ⟨fun e ↦ (hbox e).1, fun e ↦ (hbox e).2, fun _ ↦ by rw [hm],
      fun _ ↦ by rw [hm]⟩, fun ⟨h0, h1, hl, hg⟩ ↦ ⟨fun e ↦ ⟨h0 e, h1 e⟩,
      funext fun v ↦ le_antisymm (hg v) (hl v)⟩⟩
  rw [heq]; exact (incidenceMatrix_isTotallyUnimodular src dst).integerHull_box_inter_eq _ _ b b

/-- **Shortest-path LP integrality (binary hull form in `EuclideanSpace ℝ E`)**: the LP
relaxation `shortestPathPolytope src dst s t` equals the convex hull of its `{0, 1}^E` binary
solutions. -/
theorem shortestPathPolytope_eq_convexHull_binary {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] (src dst : E → V) (s t : V) :
    convexHull ℝ {x ∈ shortestPathPolytope src dst s t | ∀ e, x e = 0 ∨ x e = 1} =
      shortestPathPolytope src dst s t :=
  convexHull_binary_eq_of_integerHull (shortestPathPolytopeSet src dst s t)
    (shortestPathPolytope src dst s t) (fun _ hx ↦ hx.1)
    (shortestPathPolytopeSet_integerHull_eq src dst s t) (fun _ ↦ Iff.rfl)

private lemma finite_binary_subset_euclidean {E : Type*} [Finite E]
    (S : Set (EuclideanSpace ℝ E)) (hbin : ∀ x ∈ S, ∀ e, x e = 0 ∨ x e = 1) : S.Finite := by
  let _ := Fintype.ofFinite E
  refine Set.Finite.of_finite_image (f := fun x e ↦ decide (x e = 1)) (Set.toFinite _)
    fun x hx y hy hxy ↦ ?_
  ext e; have hi := congrFun hxy e
  rcases hbin x hx e with h | h <;> rcases hbin y hy e with h' | h' <;> simp_all

/-- `shortestPathPolytope src dst s t` is a convex polytope (`Convex.IsPolytope`). -/
theorem shortestPathPolytope_isPolytope {V E : Type*} [Finite V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (s t : V) : Convex.IsPolytope (shortestPathPolytope src dst s t) := by
  classical
  let B := {x ∈ shortestPathPolytope src dst s t | ∀ e, x e = 0 ∨ x e = 1}
  have hBfin : B.Finite := finite_binary_subset_euclidean B fun _ hx ↦ hx.2
  exact ⟨hBfin.toFinset,
    by rw [hBfin.coe_toFinset]; exact shortestPathPolytope_eq_convexHull_binary src dst s t⟩

/-- `shortestPathPolytope src dst s t` is convex. -/
theorem convex_shortestPathPolytope {V E : Type*} [Finite V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (s t : V) : Convex ℝ (shortestPathPolytope src dst s t) :=
  (shortestPathPolytope_isPolytope src dst s t).convex

/-- `shortestPathPolytope src dst s t` is compact. -/
theorem isCompact_shortestPathPolytope {V E : Type*} [Finite V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (s t : V) : IsCompact (shortestPathPolytope src dst s t) :=
  (shortestPathPolytope_isPolytope src dst s t).isCompact

section QuiverBridge

/-- Indicator flow vector of a directed walk `p : Quiver.Path s t` in
`EuclideanSpace ℝ (Σ p : V × V, p.1 ⟶ p.2)`. -/
noncomputable def pathFlowVec {V : Type*} [Quiver V] [DecidableEq V]
    [∀ u v : V, DecidableEq (u ⟶ v)] {s : V} :
    ∀ {t : V}, Quiver.Path s t → EuclideanSpace ℝ (Σ p : V × V, p.1 ⟶ p.2)
  | _, Quiver.Path.nil => 0
  | _, Quiver.Path.cons p e =>
    pathFlowVec p + EuclideanSpace.single (⟨(_, _), e⟩ : Σ q : V × V, q.1 ⟶ q.2) (1 : ℝ)

private lemma pathFlowVec_cons {V : Type*} [Quiver V] [DecidableEq V]
    [∀ u v : V, DecidableEq (u ⟶ v)] {s u w : V} (p : Quiver.Path s u) (e : u ⟶ w) :
    pathFlowVec (p.cons e) =
      pathFlowVec p + EuclideanSpace.single (⟨(u, w), e⟩ : Σ q : V × V, q.1 ⟶ q.2) (1 : ℝ) :=
  rfl

/-- Flow conservation along any directed walk `p : Quiver.Path s t`. -/
theorem quiverIncidenceMatrix_mulVec_pathFlowVec {V : Type*} [Quiver V] [Fintype V]
    [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    {s t : V} (p : Quiver.Path s t) :
    (quiverIncidenceMatrix V).map (Int.cast : ℤ → ℝ) *ᵥ (pathFlowVec p).ofLp =
      fun v ↦ (flowBalanceVec s t v : ℝ) := by
  induction p with
  | nil => ext v; simp [pathFlowVec, flowBalanceVec_apply]
  | @cons u w p' e ih =>
    ext v; rw [pathFlowVec_cons, WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply, ih]
    have hsingle : ((quiverIncidenceMatrix V).map (Int.cast : ℤ → ℝ) *ᵥ
        (EuclideanSpace.single (⟨(u, w), e⟩ : Σ q : V × V, q.1 ⟶ q.2) (1 : ℝ)).ofLp) v =
        (flowBalanceVec u w v : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, quiverIncidenceMatrix_apply,
        EuclideanSpace.single, PiLp.ofLp_single]
      rw [Finset.sum_eq_single (⟨(u, w), e⟩ : Σ q : V × V, q.1 ⟶ q.2)
        (fun _ _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [flowBalanceVec_apply]
    rw [hsingle]; simp only [flowBalanceVec_apply, Int.cast_sub, Int.cast_ite, Int.cast_one,
      Int.cast_zero]; ring

/-- Inner product with `pathFlowVec p` equals the additive walk weight `p.addWeight`. -/
theorem inner_pathFlowVec_eq_addWeight {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (c : EuclideanSpace ℝ (Σ p : V × V, p.1 ⟶ p.2)) {s t : V} (p : Quiver.Path s t) :
    ⟪c, pathFlowVec p⟫_ℝ = p.addWeight (fun {u v} e ↦ c ⟨(u, v), e⟩) := by
  induction p with
  | nil => simp [pathFlowVec]
  | @cons u w p' e ih =>
    rw [pathFlowVec_cons, inner_add_right, ih, Quiver.Path.addWeight_cons]
    simp [EuclideanSpace.inner_single_right]

/-- Every coordinate of `pathFlowVec p` is nonnegative. -/
theorem pathFlowVec_nonneg {V : Type*} [Quiver V] [DecidableEq V]
    [∀ u v : V, DecidableEq (u ⟶ v)] {s t : V} (p : Quiver.Path s t)
    (a : Σ q : V × V, q.1 ⟶ q.2) : 0 ≤ pathFlowVec p a := by
  induction p with
  | nil => simp [pathFlowVec]
  | @cons u w p' e ih =>
    rw [pathFlowVec_cons, PiLp.add_apply]
    by_cases h : a = ⟨(u, w), e⟩
    · subst h; simp [EuclideanSpace.single]; linarith
    · simp [EuclideanSpace.single, h, ih]

private lemma vertices_mem_of_pathFlowVec_ne_zero {V : Type*} [Quiver V] [DecidableEq V]
    [∀ u v : V, DecidableEq (u ⟶ v)] {s t : V} (p : Quiver.Path s t)
    {a : Σ q : V × V, q.1 ⟶ q.2} (ha : pathFlowVec p a ≠ 0) :
    a.1.1 ∈ p.vertices ∧ a.1.2 ∈ p.vertices := by
  induction p with
  | nil => simp [pathFlowVec] at ha
  | @cons u w p' e ih =>
    rw [Quiver.Path.vertices_cons, List.concat_eq_append]
    by_cases h : a = ⟨(u, w), e⟩
    · subst h
      exact ⟨List.mem_append_left [w] p'.end_mem_vertices, List.mem_append_right _ (by simp)⟩
    · obtain ⟨hu, hw⟩ := ih fun h0 ↦
        ha (by rw [pathFlowVec_cons, PiLp.add_apply]; simp [h0, EuclideanSpace.single, h])
      exact ⟨List.mem_append_left [w] hu, List.mem_append_left [w] hw⟩

/-- For any vertex-simple walk `p : Quiver.Path s t`, every coordinate of `pathFlowVec p` lies in
`{0, 1}`. -/
theorem pathFlowVec_mem_binary_of_nodup {V : Type*} [Quiver V] [DecidableEq V]
    [∀ u v : V, DecidableEq (u ⟶ v)] {s t : V} {p : Quiver.Path s t} (hnd : p.vertices.Nodup)
    (a : Σ q : V × V, q.1 ⟶ q.2) : pathFlowVec p a = 0 ∨ pathFlowVec p a = 1 := by
  induction p with
  | nil => simp [pathFlowVec]
  | @cons u w p' e ih =>
    rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append] at hnd
    have hw_not : w ∉ p'.vertices := fun hw ↦ hnd.2.2 w hw w (by simp) rfl
    rw [pathFlowVec_cons, PiLp.add_apply]
    by_cases h : a = ⟨(u, w), e⟩
    · subst h
      have hp'0 : pathFlowVec p' ⟨(u, w), e⟩ = 0 := by
        by_contra hne; exact hw_not (vertices_mem_of_pathFlowVec_ne_zero p' hne).2
      exact Or.inr (by simp [hp'0, EuclideanSpace.single])
    · simp [EuclideanSpace.single, h, ih hnd.1]

/-- Every vertex-simple walk `p : Quiver.Path s t` maps to a feasible point of
`shortestPathPolytope`. -/
theorem pathFlowVec_mem_shortestPathPolytope {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    {s t : V} {p : Quiver.Path s t} (hnd : p.vertices.Nodup) :
    pathFlowVec p ∈
      shortestPathPolytope (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.1)
        (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.2) s t := by
  refine mem_shortestPathPolytope_iff.mpr ⟨fun a ↦ ⟨pathFlowVec_nonneg p a, ?_⟩,
    quiverIncidenceMatrix_mulVec_pathFlowVec p⟩
  rcases pathFlowVec_mem_binary_of_nodup hnd a with h | h <;> simp [h]

/-- The shortest-path polytope between `s` and `t` is nonempty iff `t` is reachable from `s`. -/
theorem shortestPathPolytope_nonempty_iff {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] (s t : V) :
    (shortestPathPolytope (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.1)
      (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.2) s t).Nonempty ↔
      Nonempty (Quiver.Path s t) := by
  classical
  constructor
  · rintro ⟨x, hx⟩; by_contra hnot
    let R : Finset V := Finset.univ.filter fun v : V ↦ Nonempty (Quiver.Path s v)
    have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨Quiver.Path.nil⟩⟩
    have htR : t ∉ R := fun ht ↦ hnot (Finset.mem_filter.mp ht).2
    have hrhs : ∑ v ∈ R, ((quiverIncidenceMatrix V).map (Int.cast : ℤ → ℝ) *ᵥ x.ofLp) v = 1 := by
      calc ∑ v ∈ R, ((quiverIncidenceMatrix V).map (Int.cast : ℤ → ℝ) *ᵥ x.ofLp) v
          = ∑ v ∈ R, if v = s then (1 : ℝ) else 0 := Finset.sum_congr rfl fun v hv ↦ by
            rw [quiverIncidenceMatrix_def, congrFun hx.2 v]
            simp [flowBalanceVec_apply, show v ≠ t from fun heq ↦ htR (heq ▸ hv)]
        _ = 1 := by simp [Finset.sum_ite_eq', hsR]
    have hlhs : ∑ v ∈ R, ((quiverIncidenceMatrix V).map (Int.cast : ℤ → ℝ) *ᵥ x.ofLp) v ≤ 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, quiverIncidenceMatrix_apply]
      rw [Finset.sum_comm]; refine Finset.sum_nonpos fun e _ ↦ ?_
      have hcoeff : ∑ v ∈ R, (((if v = e.1.1 then (1 : ℤ) else 0) -
          (if v = e.1.2 then 1 else 0) : ℤ) : ℝ) * x e =
          ((if e.1.1 ∈ R then (1 : ℝ) else 0) - (if e.1.2 ∈ R then 1 else 0)) * x e := by
        rw [← Finset.sum_mul]; congr 1
        simp [Int.cast_sub, Int.cast_ite, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      have hstep : e.1.1 ∈ R → e.1.2 ∈ R := fun he₁ ↦
        let ⟨p⟩ := (Finset.mem_filter.mp he₁).2
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.cons e.2⟩⟩
      rw [hcoeff]; refine mul_nonpos_of_nonpos_of_nonneg ?_ (hx.1 e).1
      by_cases he₁ : e.1.1 ∈ R <;> by_cases he₂ : e.1.2 ∈ R <;>
        first | exact absurd (hstep he₁) he₂ | simp [he₁, he₂]
    linarith
  · rintro ⟨p⟩; obtain ⟨q, hq_nd, _⟩ := p.exists_nodup_vertices
    exact ⟨pathFlowVec q, pathFlowVec_mem_shortestPathPolytope hq_nd⟩

private lemma potential_sub_le_inner_of_mem_shortestPathPolytope {V : Type*} [Quiver V]
    [Fintype V] [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)]
    (c : EuclideanSpace ℝ (Σ q : V × V, q.1 ⟶ q.2)) (π : V → ℝ)
    (hπ : Quiver.IsFeasiblePotential (fun {u v} e ↦ c ⟨(u, v), e⟩) π)
    {s t : V} {x : EuclideanSpace ℝ (Σ q : V × V, q.1 ⟶ q.2)}
    (hx : x ∈ shortestPathPolytope (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.1)
      (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.2) s t) : π t - π s ≤ ⟪c, x⟫_ℝ := by
  have hrhs : ∑ v : V, π v * ((quiverIncidenceMatrix V).map (Int.cast : ℤ → ℝ) *ᵥ x.ofLp) v =
      π s - π t := by
    rw [quiverIncidenceMatrix_def,
      Finset.sum_congr rfl fun v _ ↦ congrArg (π v * ·) (congrFun hx.2 v)]
    simp [flowBalanceVec_apply, mul_sub, mul_ite, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hlhs : ∑ v : V, π v * ((quiverIncidenceMatrix V).map (Int.cast : ℤ → ℝ) *ᵥ x.ofLp) v =
      ∑ e : Σ q : V × V, q.1 ⟶ q.2, (π e.1.1 - π e.1.2) * x e := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, quiverIncidenceMatrix_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1
    simp [mul_sub, mul_ite, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hid : π t - π s = ∑ e : Σ q : V × V, q.1 ⟶ q.2, (π e.1.2 - π e.1.1) * x e := by
    rw [← neg_sub (π s) (π t), ← hrhs, hlhs, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hid, show ⟪c, x⟫_ℝ = ∑ e : Σ q : V × V, q.1 ⟶ q.2, c e * x e by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]]
  exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hπ e.2) (hx.1 e).1

/-- Under conservative weights, a simple walk `p : Quiver.Path s t` yields an optimal LP flow
`pathFlowVec p` iff its weight attains `Quiver.shortestPathDist`. -/
theorem pathFlowVec_mem_optimalSet_iff {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    {c : EuclideanSpace ℝ (Σ q : V × V, q.1 ⟶ q.2)}
    (hc : Quiver.IsConservativeWeight (fun {u v} e ↦ c ⟨(u, v), e⟩))
    {s t : V} {p : Quiver.Path s t} (hnd : p.vertices.Nodup) :
    pathFlowVec p ∈
      optimalSet (shortestPathPolytope (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.1)
        (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.2) s t) c ↔
      ((p.addWeight (fun {u v} e ↦ c ⟨(u, v), e⟩) : ℝ) : WithTop ℝ) =
        Quiver.shortestPathDist (fun {u v} e ↦ c ⟨(u, v), e⟩) s t := by
  constructor
  · intro hopt; rw [hc.coe_addWeight_eq_shortestPathDist_iff p]; intro q
    obtain ⟨q', hq'_nd, _, hq'_le⟩ := hc.exists_nodup_vertices_addWeight_le q
    have hle := hopt.2 (pathFlowVec q') (pathFlowVec_mem_shortestPathPolytope hq'_nd)
    rw [inner_pathFlowVec_eq_addWeight, inner_pathFlowVec_eq_addWeight] at hle
    exact hle.trans hq'_le
  · intro hdist; refine ⟨pathFlowVec_mem_shortestPathPolytope hnd, fun y hy ↦ ?_⟩
    obtain ⟨π, hπ, -, hπ_dist⟩ := hc.exists_shortestPath_potential s
    rw [inner_pathFlowVec_eq_addWeight,
      ← WithTop.coe_inj.mp ((hπ_dist t ⟨p⟩).symm.trans hdist.symm)]
    exact potential_sub_le_inner_of_mem_shortestPathPolytope c π hπ hy

/-- Under conservative weights, when `t` is reachable from `s`, there exists a simple walk
`p : Quiver.Path s t` whose flow vector `pathFlowVec p` lies in `optimalSet` of
`shortestPathPolytope` and achieves `Quiver.shortestPathDist`. -/
theorem exists_pathFlowVec_mem_optimalSet_of_isConservativeWeight {V : Type*} [Quiver V]
    [Fintype V] [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    {c : EuclideanSpace ℝ (Σ q : V × V, q.1 ⟶ q.2)}
    (hc : Quiver.IsConservativeWeight (fun {u v} e ↦ c ⟨(u, v), e⟩))
    {s t : V} (hreach : Nonempty (Quiver.Path s t)) :
    ∃ p : Quiver.Path s t, p.vertices.Nodup ∧ p.length < Fintype.card V ∧
      pathFlowVec p ∈
        optimalSet (shortestPathPolytope (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.1)
          (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.2) s t) c ∧
      ((p.addWeight (fun {u v} e ↦ c ⟨(u, v), e⟩) : ℝ) : WithTop ℝ) =
        Quiver.shortestPathDist (fun {u v} e ↦ c ⟨(u, v), e⟩) s t := by
  obtain ⟨p, hnd, hlt, hdist⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hreach
  exact ⟨p, hnd, hlt, (pathFlowVec_mem_optimalSet_iff hc hnd).mpr hdist, hdist⟩

/-- Under conservative weights, when `t` is reachable from `s`, the LP optimal value over
`shortestPathPolytope` equals `Quiver.shortestPathDist`. -/
theorem sInf_shortestPathPolytope_eq_shortestPathDist {V : Type*} [Quiver V] [Fintype V]
    [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)]
    {c : EuclideanSpace ℝ (Σ q : V × V, q.1 ⟶ q.2)}
    (hc : Quiver.IsConservativeWeight (fun {u v} e ↦ c ⟨(u, v), e⟩))
    {s t : V} (hreach : Nonempty (Quiver.Path s t)) :
    ((sInf ((fun x ↦ ⟪c, x⟫_ℝ) ''
        shortestPathPolytope (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.1)
          (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.2) s t) : ℝ) : WithTop ℝ) =
      Quiver.shortestPathDist (fun {u v} e ↦ c ⟨(u, v), e⟩) s t := by
  classical
  obtain ⟨p, -, -, hp_opt, hp_dist⟩ :=
    exists_pathFlowVec_mem_optimalSet_of_isConservativeWeight hc hreach
  have hleast : IsLeast ((fun x ↦ ⟪c, x⟫_ℝ) ''
      shortestPathPolytope (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.1)
        (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.2) s t)
      (p.addWeight (fun {u v} e ↦ c ⟨(u, v), e⟩)) :=
    ⟨⟨pathFlowVec p, hp_opt.1, inner_pathFlowVec_eq_addWeight c p⟩, fun _ ⟨_, hy, h⟩ ↦
      h ▸ (inner_pathFlowVec_eq_addWeight c p).symm.trans_le (hp_opt.2 _ hy)⟩
  rw [hleast.csInf_eq]; exact hp_dist

end QuiverBridge

section BoxUncertaintyAndInformativeness

/-- Closed box uncertainty set `C_ε = {c | ∀ e, (1 - ε) * c₀ e ≤ c e ≤ (1 + ε) * c₀ e}`. -/
def boxUncertaintySet {E : Type*} (c₀ : EuclideanSpace ℝ E) (ε : ℝ) :
    Set (EuclideanSpace ℝ E) :=
  {c | ∀ e : E, (1 - ε) * c₀ e ≤ c e ∧ c e ≤ (1 + ε) * c₀ e}
/-- Definitional unfolding of `boxUncertaintySet`. -/
theorem boxUncertaintySet_def {E : Type*} (c₀ : EuclideanSpace ℝ E) (ε : ℝ) :
    boxUncertaintySet c₀ ε = {c | ∀ e : E, (1 - ε) * c₀ e ≤ c e ∧ c e ≤ (1 + ε) * c₀ e} := rfl
@[simp, grind =]
theorem mem_boxUncertaintySet_iff {E : Type*} {c₀ c : EuclideanSpace ℝ E} {ε : ℝ} :
    c ∈ boxUncertaintySet c₀ ε ↔
      ∀ e : E, (1 - ε) * c₀ e ≤ c e ∧ c e ≤ (1 + ε) * c₀ e := Iff.rfl

/-- Open box uncertainty set `{c | ∀ e, (1 - ε) * c₀ e < c e < (1 + ε) * c₀ e}` around `c₀`. -/
def boxOpenUncertaintySet {E : Type*} (c₀ : EuclideanSpace ℝ E) (ε : ℝ) :
    Set (EuclideanSpace ℝ E) :=
  {c | ∀ e : E, (1 - ε) * c₀ e < c e ∧ c e < (1 + ε) * c₀ e}
/-- Definitional unfolding of `boxOpenUncertaintySet`. -/
theorem boxOpenUncertaintySet_def {E : Type*} (c₀ : EuclideanSpace ℝ E) (ε : ℝ) :
    boxOpenUncertaintySet c₀ ε = {c | ∀ e : E, (1 - ε) * c₀ e < c e ∧ c e < (1 + ε) * c₀ e} := rfl
@[simp, grind =]
theorem mem_boxOpenUncertaintySet_iff {E : Type*} {c₀ c : EuclideanSpace ℝ E} {ε : ℝ} :
    c ∈ boxOpenUncertaintySet c₀ ε ↔
      ∀ e : E, (1 - ε) * c₀ e < c e ∧ c e < (1 + ε) * c₀ e := Iff.rfl

/-- The open box uncertainty set is contained in the closed box uncertainty set. -/
theorem boxOpenUncertaintySet_subset {E : Type*} (c₀ : EuclideanSpace ℝ E) (ε : ℝ) :
    boxOpenUncertaintySet c₀ ε ⊆ boxUncertaintySet c₀ ε :=
  fun _ hc e ↦ ⟨(hc e).1.le, (hc e).2.le⟩

/-- The closed box uncertainty set `boxUncertaintySet c₀ ε` is convex. -/
theorem convex_boxUncertaintySet {E : Type*} (c₀ : EuclideanSpace ℝ E) (ε : ℝ) :
    Convex ℝ (boxUncertaintySet c₀ ε) := fun _ hc₁ _ hc₂ _ _ ha hb hab e ↦ by
  simpa [smul_eq_mul] using convex_Icc ((1 - ε) * c₀ e) ((1 + ε) * c₀ e) (hc₁ e) (hc₂ e) ha hb hab

/-- The open box uncertainty set `boxOpenUncertaintySet c₀ ε` is convex. -/
theorem convex_boxOpenUncertaintySet {E : Type*} (c₀ : EuclideanSpace ℝ E) (ε : ℝ) :
    Convex ℝ (boxOpenUncertaintySet c₀ ε) := fun _ hc₁ _ hc₂ _ _ ha hb hab e ↦ by
  simpa [smul_eq_mul] using convex_Ioo ((1 - ε) * c₀ e) ((1 + ε) * c₀ e) (hc₁ e) (hc₂ e) ha hb hab

/-- For finite `E`, the closed box uncertainty set `boxUncertaintySet c₀ ε` is compact. -/
theorem isCompact_boxUncertaintySet {E : Type*} [Finite E] (c₀ : EuclideanSpace ℝ E) (ε : ℝ) :
    IsCompact (boxUncertaintySet c₀ ε) := by
  let _ := Fintype.ofFinite E
  let S : Set (E → ℝ) := Set.pi Set.univ fun e ↦ Set.Icc ((1 - ε) * c₀ e) ((1 + ε) * c₀ e)
  have heq : boxUncertaintySet c₀ ε = (EuclideanSpace.equiv E ℝ).symm '' S := by
    ext c; simp only [mem_boxUncertaintySet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, forall_true_left, S]
    exact ⟨fun h ↦ ⟨c.ofLp, h, rfl⟩, fun ⟨_, hy, hyc⟩ ↦ hyc ▸ hy⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (EuclideanSpace.equiv E ℝ).symm.continuous

/-- For finite `E`, `boxOpenUncertaintySet c₀ ε` is open. -/
theorem isOpen_boxOpenUncertaintySet {E : Type*} [Finite E] (c₀ : EuclideanSpace ℝ E) (ε : ℝ) :
    IsOpen (boxOpenUncertaintySet c₀ ε) := by
  let _ := Fintype.ofFinite E
  rw [show boxOpenUncertaintySet c₀ ε =
      ⋂ e : E, {c : EuclideanSpace ℝ E | (1 - ε) * c₀ e < c e} ∩
        {c : EuclideanSpace ℝ E | c e < (1 + ε) * c₀ e} by ext c; simp]
  exact isOpen_iInter_of_finite fun e ↦ IsOpen.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) e).continuous)
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) e).continuous continuous_const)

/-- For finite `E`, `boxOpenUncertaintySet c₀ ε` is relatively open. -/
theorem isRelativelyOpen_boxOpenUncertaintySet {E : Type*} [Finite E] (c₀ : EuclideanSpace ℝ E)
    (ε : ℝ) : IsRelativelyOpen (boxOpenUncertaintySet c₀ ε) :=
  isRelativelyOpen_of_isOpen (isOpen_boxOpenUncertaintySet c₀ ε)

/-- When `0 < ε` and `∀ e, 0 < c₀ e`, `c₀ ∈ boxOpenUncertaintySet c₀ ε`. -/
theorem mem_boxOpenUncertaintySet_self {E : Type*} {c₀ : EuclideanSpace ℝ E} {ε : ℝ}
    (hε : 0 < ε) (hc₀ : ∀ e, 0 < c₀ e) : c₀ ∈ boxOpenUncertaintySet c₀ ε :=
  fun e ↦ ⟨by nlinarith [hc₀ e], by nlinarith [hc₀ e]⟩

/-- When `0 < ε` and `∀ e, 0 < c₀ e`, `boxOpenUncertaintySet c₀ ε` is nonempty. -/
theorem nonempty_boxOpenUncertaintySet {E : Type*} {c₀ : EuclideanSpace ℝ E} {ε : ℝ}
    (hε : 0 < ε) (hc₀ : ∀ e, 0 < c₀ e) : (boxOpenUncertaintySet c₀ ε).Nonempty :=
  ⟨c₀, mem_boxOpenUncertaintySet_self hε hc₀⟩

private lemma vectorSpan_eq_top_of_isOpen_nonempty {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {C : Set F} (hCopen : IsOpen C) (hCne : C.Nonempty) :
    vectorSpan ℝ C = ⊤ := by
  obtain ⟨c₀, hc₀⟩ := hCne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hCopen c₀ hc₀
  rw [eq_top_iff]; intro v _
  by_cases hv : v = 0; · simp [hv]
  let t : ℝ := r / (2 * ‖v‖); have ht : 0 < t := div_pos hr (by positivity)
  have hvsub := vsub_mem_vectorSpan ℝ (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul t v,
      Real.norm_of_nonneg ht.le, show t * ‖v‖ = r / 2 by
        simp [t, div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hv)]]
    exact half_lt_self hr)) hc₀
  rw [vsub_eq_sub, add_sub_cancel_left] at hvsub
  simpa [ht.ne'] using (vectorSpan ℝ C).smul_mem t⁻¹ hvsub

/-- For finite `E`, `0 < ε`, and `∀ e, 0 < c₀ e`, `vectorSpan ℝ (boxOpenUncertaintySet c₀ ε) = ⊤`.
-/
theorem vectorSpan_boxOpenUncertaintySet_eq_top {E : Type*} [Fintype E]
    {c₀ : EuclideanSpace ℝ E} {ε : ℝ} (hε : 0 < ε) (hc₀ : ∀ e, 0 < c₀ e) :
    vectorSpan ℝ (boxOpenUncertaintySet c₀ ε) = ⊤ :=
  vectorSpan_eq_top_of_isOpen_nonempty (isOpen_boxOpenUncertaintySet c₀ ε)
    (nonempty_boxOpenUncertaintySet hε hc₀)

/-- For finite `E`, `0 < ε`, and `∀ e, 0 < c₀ e`, `vectorSpan ℝ (boxUncertaintySet c₀ ε) = ⊤`. -/
theorem vectorSpan_boxUncertaintySet_eq_top {E : Type*} [Fintype E]
    {c₀ : EuclideanSpace ℝ E} {ε : ℝ} (hε : 0 < ε) (hc₀ : ∀ e, 0 < c₀ e) :
    vectorSpan ℝ (boxUncertaintySet c₀ ε) = ⊤ :=
  top_unique ((vectorSpan_boxOpenUncertaintySet_eq_top hε hc₀).ge.trans
    (vectorSpan_mono ℝ (boxOpenUncertaintySet_subset c₀ ε)))

/-- Monotonicity of `boxUncertaintySet` in `ε` when `∀ e, 0 ≤ c₀ e`. -/
theorem boxUncertaintySet_mono {E : Type*} {c₀ : EuclideanSpace ℝ E}
    (hc₀ : ∀ e, 0 ≤ c₀ e) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    boxUncertaintySet c₀ ε₁ ⊆ boxUncertaintySet c₀ ε₂ := fun _ hc e ↦
  ⟨(mul_le_mul_of_nonneg_right (by linarith) (hc₀ e)).trans (hc e).1,
    (hc e).2.trans (mul_le_mul_of_nonneg_right (by linarith) (hc₀ e))⟩

/-- Monotonicity of `boxOpenUncertaintySet` in `ε` when `∀ e, 0 ≤ c₀ e`. -/
theorem boxOpenUncertaintySet_mono {E : Type*} {c₀ : EuclideanSpace ℝ E}
    (hc₀ : ∀ e, 0 ≤ c₀ e) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    boxOpenUncertaintySet c₀ ε₁ ⊆ boxOpenUncertaintySet c₀ ε₂ := fun _ hc e ↦
  ⟨(mul_le_mul_of_nonneg_right (by linarith) (hc₀ e)).trans_lt (hc e).1,
    (hc e).2.trans_le (mul_le_mul_of_nonneg_right (by linarith) (hc₀ e))⟩

/-- General monotonicity of `missingInfoSet X` under enlarging `C` with the same `vectorSpan`. -/
theorem missingInfoSet_mono_of_vectorSpan_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (X : Set F) {C₁ C₂ : Set F}
    (hsub : C₁ ⊆ C₂) (hspan : vectorSpan ℝ C₁ = vectorSpan ℝ C₂) :
    missingInfoSet X C₁ ≤ missingInfoSet X C₂ := by
  rw [missingInfoSet_def, missingInfoSet_def, missingInfo_def, missingInfo_def, hspan]
  exact Submodule.finrank_mono
    (Submodule.map_mono (vectorSpan_mono ℝ (Set.biUnion_subset_biUnion_left hsub)))

/-- **Radius monotonicity**: enlarging `0 < ε₁ ≤ ε₂` weakly
increases `missingInfoSet X (boxOpenUncertaintySet c₀ ε)`. -/
theorem missingInfoSet_mono_boxOpenUncertaintySet {E : Type*} [Fintype E]
    (X : Set (EuclideanSpace ℝ E)) {c₀ : EuclideanSpace ℝ E} (hc₀ : ∀ e, 0 < c₀ e)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    missingInfoSet X (boxOpenUncertaintySet c₀ ε₁) ≤
      missingInfoSet X (boxOpenUncertaintySet c₀ ε₂) :=
  missingInfoSet_mono_of_vectorSpan_eq X (boxOpenUncertaintySet_mono (fun e ↦ (hc₀ e).le) hε)
    ((vectorSpan_boxOpenUncertaintySet_eq_top hε₁ hc₀).trans
      (vectorSpan_boxOpenUncertaintySet_eq_top (hε₁.trans_le hε) hc₀).symm)

/-- Closed-box radius monotonicity: enlarging `0 < ε₁ ≤ ε₂` weakly increases
`missingInfoSet X (boxUncertaintySet c₀ ε)`. -/
theorem missingInfoSet_mono_boxUncertaintySet {E : Type*} [Fintype E]
    (X : Set (EuclideanSpace ℝ E)) {c₀ : EuclideanSpace ℝ E} (hc₀ : ∀ e, 0 < c₀ e)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    missingInfoSet X (boxUncertaintySet c₀ ε₁) ≤ missingInfoSet X (boxUncertaintySet c₀ ε₂) :=
  missingInfoSet_mono_of_vectorSpan_eq X (boxUncertaintySet_mono (fun e ↦ (hc₀ e).le) hε)
    ((vectorSpan_boxUncertaintySet_eq_top hε₁ hc₀).trans
      (vectorSpan_boxUncertaintySet_eq_top (hε₁.trans_le hε) hc₀).symm)

/-- **Irrelevant coordinates vanish in `vectorSpan`**: if `x i = x₀` for every `x ∈ S`, then every
`u ∈ vectorSpan ℝ S` satisfies `u i = 0`. -/
theorem coord_eq_zero_of_mem_vectorSpan_of_eqOn {E : Type*} {S : Set (EuclideanSpace ℝ E)}
    {i : E} {x₀ : ℝ} (hconst : ∀ x ∈ S, x i = x₀) {u : EuclideanSpace ℝ E}
    (hu : u ∈ vectorSpan ℝ S) : u i = 0 := by
  rw [vectorSpan_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ h => obtain ⟨x, hx, y, hy, rfl⟩ := h; simp [PiLp.sub_apply, hconst x hx, hconst y hy]
  | zero => simp | add _ _ _ _ hx hy => simp [PiLp.add_apply, hx, hy]
  | smul _ _ _ hx => simp [PiLp.smul_apply, hx]

/-- **Irrelevant edges are omitted by `basisQuerySubset`**: if coordinate `i` is constant across
all `reachableSols X C`, then `i ∉ basisQuerySubset (PiLp.basisFun 2 ℝ (Fin d)) v`. -/
theorem notMem_basisQuerySubset_of_fixed_coord {d k : ℕ}
    {X C : Set (EuclideanSpace ℝ (Fin d))} {v : Fin k → EuclideanSpace ℝ (Fin d)}
    (hv : Set.range v ⊆ (vectorSpan ℝ (reachableSols X C) : Set _))
    {i : Fin d} {x₀ : ℝ} (hconst : ∀ x ∈ reachableSols X C, x i = x₀) :
    i ∉ basisQuerySubset (PiLp.basisFun 2 ℝ (Fin d)) v := fun hi ↦
  let ⟨j, hjne⟩ := mem_basisQuerySubset_iff.mp hi
  hjne (by
    rw [PiLp.basisFun_repr]; exact coord_eq_zero_of_mem_vectorSpan_of_eqOn hconst (hv ⟨j, rfl⟩))

/-- Reindexed `Fintype E` version of `notMem_basisQuerySubset_of_fixed_coord`. -/
theorem notMem_basisQuerySubset_reindex_of_fixed_coord {E : Type*} [Fintype E] {d k : ℕ}
    (σ : E ≃ Fin d) {X C : Set (EuclideanSpace ℝ E)} {v : Fin k → EuclideanSpace ℝ E}
    (hv : Set.range v ⊆ (vectorSpan ℝ (reachableSols X C) : Set _))
    {e : E} {x₀ : ℝ} (hconst : ∀ x ∈ reachableSols X C, x e = x₀) :
    σ e ∉ basisQuerySubset ((PiLp.basisFun 2 ℝ E).reindex σ) v := fun hi ↦
  let ⟨j, hjne⟩ := mem_basisQuerySubset_iff.mp hi
  hjne (by
    rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, PiLp.basisFun_repr]
    exact coord_eq_zero_of_mem_vectorSpan_of_eqOn hconst (hv ⟨j, rfl⟩))

/-- **Cycle-space differences**: any difference `x₁ - x₂` of feasible `s`-`t` flow vectors lies in
the kernel of the directed incidence matrix (the circulation / cycle space). -/
theorem sub_mem_ker_incidence_of_mem_shortestPathPolytope {V E : Type*} [Fintype E] [DecidableEq V]
    {src dst : E → V} {s t : V} {x₁ x₂ : EuclideanSpace ℝ E}
    (hx₁ : x₁ ∈ shortestPathPolytope src dst s t)
    (hx₂ : x₂ ∈ shortestPathPolytope src dst s t) :
    (incidenceMatrix src dst).map (Int.cast : ℤ → ℝ) *ᵥ (x₁ - x₂).ofLp = 0 := by
  rw [WithLp.ofLp_sub, Matrix.mulVec_sub, hx₁.2, hx₂.2, sub_self]

/-- On `Fin m` vertices and `Fin d` edges, every difference of points in `shortestPathPolytope`
lies in `matKerSubmodule ((incidenceMatrix src dst).map Int.cast)`. -/
theorem sub_mem_matKerSubmodule_shortestPathPolytope {m d : ℕ} {src dst : Fin d → Fin m}
    {s t : Fin m} {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x₁ ∈ shortestPathPolytope src dst s t)
    (hx₂ : x₂ ∈ shortestPathPolytope src dst s t) :
    x₁ - x₂ ∈ matKerSubmodule ((incidenceMatrix src dst).map (Int.cast : ℤ → ℝ)) :=
  sub_mem_ker_incidence_of_mem_shortestPathPolytope hx₁ hx₂

/-- Every direction in `vectorSpan ℝ (reachableSols (shortestPathPolytope src dst s t) C)` lies
in the cycle/circulation kernel of `incidenceMatrix src dst`. -/
theorem vectorSpan_reachableSols_shortestPathPolytope_le_ker {m d : ℕ} (src dst : Fin d → Fin m)
    (s t : Fin m) (C : Set (EuclideanSpace ℝ (Fin d))) :
    vectorSpan ℝ (reachableSols (shortestPathPolytope src dst s t) C) ≤
      matKerSubmodule ((incidenceMatrix src dst).map (Int.cast : ℤ → ℝ)) := by
  rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
  exact sub_mem_matKerSubmodule_shortestPathPolytope
    (reachableSols_subset _ C hx) (reachableSols_subset _ C hy)

/-- **End-to-end subway basis query sufficiency and minimality**: for `shortestPathPolytope` and
`boxOpenUncertaintySet c₀ ε` (`0 < ε`, `∀ e, 0 < c₀ e`), if `v` spans `vectorSpan ℝ
(reachableSols X C)`, then `basisQuerySet` is sufficient, minimal, and skips every fixed edge. -/
theorem subway_basisQuerySet_isSufficient_and_minimal {m d k : ℕ} (src dst : Fin d → Fin m)
    (s t : Fin m) {c₀ : EuclideanSpace ℝ (Fin d)} (hc₀ : ∀ e, 0 < c₀ e) {ε : ℝ} (hε : 0 < ε)
    (v : Fin k → EuclideanSpace ℝ (Fin d))
    (hrange : Set.range v ⊆ (vectorSpan ℝ (reachableSols (shortestPathPolytope src dst s t)
      (boxOpenUncertaintySet c₀ ε)) : Set _))
    (hspan : vectorSpan ℝ (reachableSols (shortestPathPolytope src dst s t)
      (boxOpenUncertaintySet c₀ ε)) ≤ Submodule.span ℝ (Set.range v)) :
    let X := shortestPathPolytope src dst s t; let C := boxOpenUncertaintySet c₀ ε
    let B := PiLp.basisFun 2 ℝ (Fin d)
    IsSufficientDataset X C (basisQuerySet B v : Set _) ∧
      (∀ D : Finset (EuclideanSpace ℝ (Fin d)),
        (D : Set _) ⊆ Set.range B → IsSufficientDataset X C (D : Set _) →
        (basisQuerySet B v).card ≤ D.card) ∧
      (∀ e x₀, (∀ x ∈ reachableSols X C, x e = x₀) → e ∉ basisQuerySubset B v) :=
  ⟨basisQuerySet_isSufficient (shortestPathPolytope_isPolytope src dst s t)
    (convex_boxOpenUncertaintySet c₀ ε) _ v hspan,
    fun _ hDQ hD ↦ basisQuerySet_minimal_of_isOpen (shortestPathPolytope_isPolytope src dst s t)
      (isOpen_boxOpenUncertaintySet c₀ ε) (convex_boxOpenUncertaintySet c₀ ε)
      (nonempty_boxOpenUncertaintySet hε hc₀) _ v hrange hDQ hD,
    fun _ _ hconst ↦ notMem_basisQuerySubset_of_fixed_coord hrange hconst⟩

/-- When `∀ e, 0 < c₀ e` and `ε < 1`, every cost vector `c ∈ boxOpenUncertaintySet c₀ ε` has
strictly positive coordinates (`0 < (1 - ε) * c₀ e < c e`). -/
theorem pos_of_mem_boxOpenUncertaintySet {E : Type*} {c₀ c : EuclideanSpace ℝ E} {ε : ℝ}
    (hc₀ : ∀ e, 0 < c₀ e) (hε : ε < 1) (hc : c ∈ boxOpenUncertaintySet c₀ ε) (e : E) :
    0 < c e :=
  (mul_pos (sub_pos.mpr hε) (hc₀ e)).trans (hc e).1

/-- When `∀ e, 0 < c₀ e` and `ε < 1`, every cost vector `c ∈ boxOpenUncertaintySet c₀ ε` induces a
conservative quiver weight. -/
theorem isConservativeWeight_of_mem_boxOpenUncertaintySet {V : Type*} [Quiver V]
    {c₀ c : EuclideanSpace ℝ (Σ p : V × V, p.1 ⟶ p.2)} {ε : ℝ}
    (hc₀ : ∀ e, 0 < c₀ e) (hε : ε < 1) (hc : c ∈ boxOpenUncertaintySet c₀ ε) :
    Quiver.IsConservativeWeight (fun {u v} e ↦ c ⟨(u, v), e⟩) :=
  Quiver.isConservativeWeight_of_nonneg (by
    intro _ _ e
    exact (pos_of_mem_boxOpenUncertaintySet hc₀ hε hc ⟨(_, _), e⟩).le)

/-- When `∀ e, 0 < c₀ e` and `ε < 1`, every `c ∈ boxOpenUncertaintySet c₀ ε` connects the LP
`shortestPathPolytope` directly to `Quiver.shortestPathDist` and `pathFlowVec_mem_optimalSet_iff`.
-/
theorem shortestPathPolytope_eq_dist_and_optimalSet_iff_of_mem_boxOpenUncertaintySet
    {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    {c₀ c : EuclideanSpace ℝ (Σ p : V × V, p.1 ⟶ p.2)} {ε : ℝ}
    (hc₀ : ∀ e, 0 < c₀ e) (hε : ε < 1) (hc : c ∈ boxOpenUncertaintySet c₀ ε)
    {s t : V} (hreach : Nonempty (Quiver.Path s t)) :
    ((sInf ((fun x ↦ ⟪c, x⟫_ℝ) ''
        shortestPathPolytope (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.1)
          (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.2) s t) : ℝ) : WithTop ℝ) =
      Quiver.shortestPathDist (fun {u v} e ↦ c ⟨(u, v), e⟩) s t ∧
      ∀ {p : Quiver.Path s t}, p.vertices.Nodup →
        (pathFlowVec p ∈
          optimalSet (shortestPathPolytope (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.1)
            (fun e : Σ q : V × V, q.1 ⟶ q.2 ↦ e.1.2) s t) c ↔
          ((p.addWeight (fun {u v} e ↦ c ⟨(u, v), e⟩) : ℝ) : WithTop ℝ) =
            Quiver.shortestPathDist (fun {u v} e ↦ c ⟨(u, v), e⟩) s t) :=
  have hcons := isConservativeWeight_of_mem_boxOpenUncertaintySet hc₀ hε hc
  ⟨sInf_shortestPathPolytope_eq_shortestPathDist hcons hreach,
    fun {_} hnd ↦ pathFlowVec_mem_optimalSet_iff hcons hnd⟩

end BoxUncertaintyAndInformativeness

end SubwayLineDesign

/-! ### 3. Application 2: Hiring Interviews -/

section HiringInterviews

section HiringPolytopes

/-- Binary feasible set for vanilla hiring: `{x ∈ {0, 1}^d | ∑ i, x i ≤ k}`. -/
def vanillaHiringSet (d k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ binaryCube d | ∑ i : Fin d, x i ≤ (k : ℝ)}
/-- Definitional unfolding of `vanillaHiringSet`. -/
theorem vanillaHiringSet_def (d k : ℕ) :
    vanillaHiringSet d k = {x ∈ binaryCube d | ∑ i : Fin d, x i ≤ (k : ℝ)} := rfl
@[simp, grind =]
theorem mem_vanillaHiringSet_iff {d k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ vanillaHiringSet d k ↔ x ∈ binaryCube d ∧ ∑ i : Fin d, x i ≤ (k : ℝ) := Iff.rfl

/-- LP relaxation for vanilla hiring: `{x ∈ [0, 1]^d | ∑ i, x i ≤ k}`. -/
def vanillaHiringPolytope (d k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin d, x i ≤ (k : ℝ)}
/-- Definitional unfolding of `vanillaHiringPolytope`. -/
theorem vanillaHiringPolytope_def (d k : ℕ) :
    vanillaHiringPolytope d k =
      {x | (∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin d, x i ≤ (k : ℝ)} := rfl
@[simp, grind =]
theorem mem_vanillaHiringPolytope_iff {d k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ vanillaHiringPolytope d k ↔
      (∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin d, x i ≤ (k : ℝ) := Iff.rfl

/-- Binary feasible set for experience-constrained hiring. -/
def experienceHiringSet {d r : ℕ} (k h : ℕ) (I : Fin r → Finset (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ vanillaHiringSet d k | ∀ j : Fin r, ∑ i ∈ I j, x i ≤ (h : ℝ)}
/-- Definitional unfolding of `experienceHiringSet`. -/
theorem experienceHiringSet_def {d r : ℕ} (k h : ℕ) (I : Fin r → Finset (Fin d)) :
    experienceHiringSet k h I =
      {x ∈ vanillaHiringSet d k | ∀ j : Fin r, ∑ i ∈ I j, x i ≤ (h : ℝ)} := rfl
@[simp, grind =]
theorem mem_experienceHiringSet_iff {d r : ℕ} {k h : ℕ} {I : Fin r → Finset (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ experienceHiringSet k h I ↔
      x ∈ vanillaHiringSet d k ∧ ∀ j : Fin r, ∑ i ∈ I j, x i ≤ (h : ℝ) := Iff.rfl

/-- LP relaxation for experience-constrained hiring. -/
def experienceHiringPolytope {d r : ℕ} (k h : ℕ) (I : Fin r → Finset (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ vanillaHiringPolytope d k | ∀ j : Fin r, ∑ i ∈ I j, x i ≤ (h : ℝ)}
/-- Definitional unfolding of `experienceHiringPolytope`. -/
theorem experienceHiringPolytope_def {d r : ℕ} (k h : ℕ) (I : Fin r → Finset (Fin d)) :
    experienceHiringPolytope k h I =
      {x ∈ vanillaHiringPolytope d k | ∀ j : Fin r, ∑ i ∈ I j, x i ≤ (h : ℝ)} := rfl
@[simp, grind =]
theorem mem_experienceHiringPolytope_iff {d r : ℕ} {k h : ℕ} {I : Fin r → Finset (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ experienceHiringPolytope k h I ↔
      x ∈ vanillaHiringPolytope d k ∧ ∀ j : Fin r, ∑ i ∈ I j, x i ≤ (h : ℝ) := Iff.rfl

/-- Experience constraints refine the vanilla hiring polytope. -/
theorem experienceHiringPolytope_subset_vanillaHiringPolytope {d r : ℕ} (k h : ℕ)
    (I : Fin r → Finset (Fin d)) : experienceHiringPolytope k h I ⊆ vanillaHiringPolytope d k :=
  fun _ hx ↦ hx.1

/-- Experience constraints refine the vanilla binary hiring set. -/
theorem experienceHiringSet_subset_vanillaHiringSet {d r : ℕ} (k h : ℕ)
    (I : Fin r → Finset (Fin d)) : experienceHiringSet k h I ⊆ vanillaHiringSet d k :=
  fun _ hx ↦ hx.1

/-- Every binary hiring vector lies in its LP relaxation. -/
theorem vanillaHiringSet_subset_polytope (d k : ℕ) :
    vanillaHiringSet d k ⊆ vanillaHiringPolytope d k := fun _ hx ↦
  ⟨fun i ↦ (hx.1 i).elim (fun h0 ↦ ⟨h0.ge, by linarith⟩) (fun h1 ↦ ⟨by linarith, h1.le⟩), hx.2⟩

/-- Every experience-constrained binary hiring vector lies in its LP relaxation. -/
theorem experienceHiringSet_subset_polytope {d r : ℕ} (k h : ℕ) (I : Fin r → Finset (Fin d)) :
    experienceHiringSet k h I ⊆ experienceHiringPolytope k h I :=
  fun _ hx ↦ ⟨vanillaHiringSet_subset_polytope d k hx.1, hx.2⟩

/-- The zero decision is always feasible for `experienceHiringSet k h I`. -/
theorem zero_mem_experienceHiringSet {d r : ℕ} (k h : ℕ) (I : Fin r → Finset (Fin d)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ experienceHiringSet k h I :=
  ⟨⟨fun _ ↦ Or.inl rfl, by simp⟩, fun _ ↦ by simp⟩

/-- `experienceHiringPolytope k h I` is always nonempty. -/
theorem nonempty_experienceHiringPolytope {d r : ℕ} (k h : ℕ) (I : Fin r → Finset (Fin d)) :
    (experienceHiringPolytope k h I).Nonempty :=
  ⟨0, experienceHiringSet_subset_polytope k h I (zero_mem_experienceHiringSet k h I)⟩

/-- `vanillaHiringPolytope d k` is always nonempty. -/
theorem nonempty_vanillaHiringPolytope (d k : ℕ) : (vanillaHiringPolytope d k).Nonempty :=
  ⟨0, vanillaHiringSet_subset_polytope d k (zero_mem_experienceHiringSet k 0 Fin.elim0).1⟩

private def experienceHiringPolytopeSet {d r : ℕ} (k h : ℕ) (I : Fin r → Finset (Fin d)) :
    Set (Fin d → ℝ) :=
  {x | (∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin d, x i ≤ (k : ℝ) ∧
    ∀ j : Fin r, ∑ i ∈ I j, x i ≤ (h : ℝ)}

private lemma mulVec_hiringConstraintMatrix {d r : ℕ} (I : Fin r → Finset (Fin d))
    (x : Fin d → ℝ) (q : Unit ⊕ Fin r) :
    ((hiringConstraintMatrix I).map (Int.cast : ℤ → ℝ) *ᵥ x) q =
      match q with | Sum.inl () => ∑ i : Fin d, x i | Sum.inr j => ∑ i ∈ I j, x i := by
  rcases q with ⟨⟩ | j <;>
    simp [Matrix.mulVec, dotProduct, hiringConstraintMatrix_apply, Finset.sum_ite_mem]

private lemma experienceHiringPolytopeSet_integerHull_eq {d r : ℕ} (k h : ℕ)
    {I : Fin r → Finset (Fin d)} (hI : Pairwise (Function.onFun Disjoint I)) :
    integerHull (experienceHiringPolytopeSet k h I) = experienceHiringPolytopeSet k h I := by
  let A_ℝ := (hiringConstraintMatrix I).map (Int.cast : ℤ → ℝ)
  let b₂ : Unit ⊕ Fin r → ℤ := Sum.elim (fun _ ↦ (k : ℤ)) (fun _ ↦ (h : ℤ))
  have heq : experienceHiringPolytopeSet k h I =
      {x : Fin d → ℝ | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ A_ℝ *ᵥ x ∧ A_ℝ *ᵥ x ≤ (fun q ↦ (b₂ q : ℝ))} := by
    ext x; simp only [experienceHiringPolytopeSet, Set.mem_ofPred_eq, Pi.le_def,
      Int.cast_zero, Int.cast_one]
    refine ⟨fun ⟨hbox, hs, hg⟩ ↦ ⟨fun i ↦ (hbox i).1, fun i ↦ (hbox i).2,
      fun q ↦ by rw [mulVec_hiringConstraintMatrix]; rcases q with ⟨⟩ | j <;>
        exact Finset.sum_nonneg fun i _ ↦ (hbox i).1,
      fun q ↦ by rw [mulVec_hiringConstraintMatrix]; rcases q with ⟨⟩ | j <;>
        [simpa [b₂] using hs; simpa [b₂] using hg j]⟩,
      fun ⟨h0, h1, _, hle⟩ ↦ ⟨fun i ↦ ⟨h0 i, h1 i⟩,
        by have h := hle (Sum.inl ()); dsimp only [A_ℝ, b₂] at h
           rwa [mulVec_hiringConstraintMatrix] at h,
        fun j ↦ by have h := hle (Sum.inr j); dsimp only [A_ℝ, b₂] at h
                   rwa [mulVec_hiringConstraintMatrix] at h⟩⟩
  rw [heq]; exact (hiringConstraintMatrix_isTotallyUnimodular hI).integerHull_box_inter_eq _ _ _ b₂

/-- **Experience-hiring LP integrality**: for pairwise disjoint groups `I`, the LP relaxation
`experienceHiringPolytope k h I` equals `convexHull ℝ (experienceHiringSet k h I)`. -/
theorem experienceHiringPolytope_integerHull_eq {d r : ℕ} (k h : ℕ)
    {I : Fin r → Finset (Fin d)} (hI : Pairwise (Function.onFun Disjoint I)) :
    convexHull ℝ (experienceHiringSet k h I) = experienceHiringPolytope k h I := by
  have heq : {x ∈ experienceHiringPolytope k h I | ∀ i, x i = 0 ∨ x i = 1} =
      experienceHiringSet k h I := by
    ext x; simp only [mem_experienceHiringPolytope_iff, mem_vanillaHiringPolytope_iff,
      mem_experienceHiringSet_iff, mem_vanillaHiringSet_iff, mem_binaryCube_iff]
    exact ⟨fun ⟨⟨⟨_, hs⟩, hg⟩, hb⟩ ↦ ⟨⟨hb, hs⟩, hg⟩, fun ⟨⟨hb, hs⟩, hg⟩ ↦
      ⟨⟨⟨fun i ↦ (hb i).elim (fun h0 ↦ ⟨h0.ge, by linarith⟩) (fun h1 ↦ ⟨by linarith, h1.le⟩),
        hs⟩, hg⟩, hb⟩⟩
  rw [← heq]
  exact convexHull_binary_eq_of_integerHull (experienceHiringPolytopeSet k h I)
    (experienceHiringPolytope k h I) (fun _ hx ↦ hx.1)
    (experienceHiringPolytopeSet_integerHull_eq k h hI)
    (fun _ ↦ ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨⟨a, b⟩, c⟩⟩)

/-- **Vanilla-hiring LP integrality**: the LP relaxation `vanillaHiringPolytope d k` equals
`convexHull ℝ (vanillaHiringSet d k)`. -/
theorem vanillaHiringPolytope_integerHull_eq (d k : ℕ) :
    convexHull ℝ (vanillaHiringSet d k) = vanillaHiringPolytope d k := by
  rw [show vanillaHiringSet d k = experienceHiringSet k 0 Fin.elim0 by ext; simp,
    show vanillaHiringPolytope d k = experienceHiringPolytope k 0 Fin.elim0 by ext; simp]
  exact experienceHiringPolytope_integerHull_eq k 0 (fun i ↦ Fin.elim0 i)

/-- `experienceHiringPolytope k h I` is a convex polytope when `I` is pairwise disjoint. -/
theorem isPolytope_experienceHiringPolytope {d r : ℕ} (k h : ℕ)
    {I : Fin r → Finset (Fin d)} (hI : Pairwise (Function.onFun Disjoint I)) :
    Convex.IsPolytope (experienceHiringPolytope k h I) := by
  classical
  have hfin : (experienceHiringSet k h I).Finite := (binaryCube_finite d).subset fun _ hx ↦ hx.1.1
  exact ⟨hfin.toFinset,
    by rw [hfin.coe_toFinset]; exact experienceHiringPolytope_integerHull_eq k h hI⟩

/-- `vanillaHiringPolytope d k` is a convex polytope. -/
theorem isPolytope_vanillaHiringPolytope (d k : ℕ) :
    Convex.IsPolytope (vanillaHiringPolytope d k) := by
  rw [show vanillaHiringPolytope d k = experienceHiringPolytope k 0 Fin.elim0 by ext; simp]
  exact isPolytope_experienceHiringPolytope k 0 (fun i ↦ Fin.elim0 i)

private lemma optimalSet_convexHull_eq_of_finite {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Finite) (c : EuclideanSpace ℝ (Fin d)) :
    optimalSet (convexHull ℝ S) c = convexHull ℝ (optimalSet S c) := by
  have hP : Convex.IsPolytope (convexHull ℝ S) := ⟨hS.toFinset, by simp⟩
  refine le_antisymm ?_ (convexHull_min (fun x hx ↦ mem_optimalSet_iff.mpr
    ⟨subset_convexHull ℝ S hx.1, fun y hy ↦ convexHull_min (fun z hz ↦ hx.2 z hz)
      ((convex_Ici ⟪c, x⟫_ℝ).linear_preimage (innerSL ℝ c).toLinearMap) hy⟩)
    (convex_optimalSet (convex_convexHull ℝ S) c))
  rw [optimalSet_eq_convexHull_extremePoints hP c]
  refine convexHull_mono fun x ⟨hx_ext, hx_opt⟩ ↦ ?_
  rw [← hS.coe_toFinset] at hx_ext
  exact ⟨by simpa [hS.coe_toFinset] using extremePoints_convexHull_subset (𝕜 := ℝ) hx_ext,
    fun y hy ↦ hx_opt.2 y (subset_convexHull ℝ S hy)⟩

private lemma vectorSpan_reachableSols_convexHull_eq {d : ℕ}
    {S C : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Finite) :
    vectorSpan ℝ (reachableSols (convexHull ℝ S) C) = vectorSpan ℝ (reachableSols S C) := by
  refine le_antisymm ?_ (vectorSpan_mono ℝ fun x hx ↦ ?_)
  · have hsub : reachableSols (convexHull ℝ S) C ⊆ (convexHull ℝ (reachableSols S C) : Set _) :=
      fun x hx ↦ let ⟨c, hcC, hx_opt⟩ := mem_reachableSols_iff.mp hx
        convexHull_mono (fun y hy ↦ mem_reachableSols_iff.mpr ⟨c, hcC, hy⟩)
          ((optimalSet_convexHull_eq_of_finite hS c).symm ▸ hx_opt)
    exact (vectorSpan_mono ℝ hsub).trans_eq
      (by rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan])
  · obtain ⟨c, hcC, hx_opt⟩ := mem_reachableSols_iff.mp hx
    exact mem_reachableSols_iff.mpr ⟨c, hcC,
      by rw [optimalSet_convexHull_eq_of_finite hS c]; exact subset_convexHull ℝ _ hx_opt⟩

/-- For any finite binary subset `S ⊆ binaryCube d`, `missingInfoSet (convexHull ℝ S) C` equals
`missingInfoSet S C`. -/
theorem missingInfoSet_convexHull_eq_of_finite {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Finite) (C : Set (EuclideanSpace ℝ (Fin d))) :
    missingInfoSet (convexHull ℝ S) C = missingInfoSet S C := by
  rw [missingInfoSet_def, missingInfoSet_def, vectorSpan_reachableSols_convexHull_eq hS]

/-- **LP relaxation equivalence for experience-constrained hiring**: for pairwise disjoint `I`,
relatively open convex `C`, sufficiency, `vectorSpan ℝ (reachableSols ...)`, and `missingInfoSet`
agree identically between `experienceHiringSet k h I` and `experienceHiringPolytope k h I`. -/
theorem experienceHiring_lp_relaxation_equiv {d r : ℕ} (k h : ℕ)
    {I : Fin r → Finset (Fin d)} (hI : Pairwise (Function.onFun Disjoint I))
    {C D : Set (EuclideanSpace ℝ (Fin d))} (hCopen : IsRelativelyOpen C) (hCconv : Convex ℝ C) :
    (IsSufficientDataset (experienceHiringSet k h I) C D ↔
      IsSufficientDataset (experienceHiringPolytope k h I) C D) ∧
      vectorSpan ℝ (reachableSols (experienceHiringPolytope k h I) C) =
        vectorSpan ℝ (reachableSols (experienceHiringSet k h I) C) ∧
      missingInfoSet (experienceHiringPolytope k h I) C =
        missingInfoSet (experienceHiringSet k h I) C := by
  have hfin : (experienceHiringSet k h I).Finite := (binaryCube_finite d).subset fun _ hx ↦ hx.1.1
  have hconv : convexHull ℝ (experienceHiringSet k h I) = experienceHiringPolytope k h I :=
    experienceHiringPolytope_integerHull_eq k h hI
  have hbin : experienceHiringSet k h I =
      {x | ∑ i : Fin d, x i ≤ (k : ℝ) ∧ ∀ j : Fin r, ∑ i ∈ I j, x i ≤ (h : ℝ)} ∩
        binaryCube d := by
    ext x; simp only [mem_experienceHiringSet_iff, mem_vanillaHiringSet_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]; tauto
  refine ⟨?_, by rw [← hconv, vectorSpan_reachableSols_convexHull_eq hfin],
    by rw [← hconv, missingInfoSet_convexHull_eq_of_finite hfin]⟩
  rw [hbin, isSufficientDataset_binary_iff hCopen hCconv,
    isSufficientDataset_iff_span_reachableSols_of_isRelativelyOpen_convex
      (isPolytope_experienceHiringPolytope k h hI) hCopen hCconv,
    ← hbin, ← hconv, vectorSpan_reachableSols_convexHull_eq hfin]

/-- **LP relaxation equivalence for vanilla hiring**: sufficiency, `vectorSpan`, and
`missingInfoSet` agree identically between `vanillaHiringSet d k` and `vanillaHiringPolytope d k`.
-/
theorem vanillaHiring_lp_relaxation_equiv (d k : ℕ)
    {C D : Set (EuclideanSpace ℝ (Fin d))} (hCopen : IsRelativelyOpen C) (hCconv : Convex ℝ C) :
    (IsSufficientDataset (vanillaHiringSet d k) C D ↔
      IsSufficientDataset (vanillaHiringPolytope d k) C D) ∧
      vectorSpan ℝ (reachableSols (vanillaHiringPolytope d k) C) =
        vectorSpan ℝ (reachableSols (vanillaHiringSet d k) C) ∧
      missingInfoSet (vanillaHiringPolytope d k) C =
        missingInfoSet (vanillaHiringSet d k) C := by
  rw [show vanillaHiringSet d k = experienceHiringSet k 0 Fin.elim0 by ext; simp,
    show vanillaHiringPolytope d k = experienceHiringPolytope k 0 Fin.elim0 by ext; simp]
  exact experienceHiring_lp_relaxation_equiv k 0 (fun i ↦ Fin.elim0 i) hCopen hCconv

end HiringPolytopes

section HiringUncertainty

/-- Misspecified linear uncertainty set `{c | ∃ α ∈ [ℓ, u], ∃ eps ∈ [-η, η]^d, c = Φᵀ α + eps}`
around candidate feature matrix `Φ : Matrix (Fin m) (Fin d) ℝ`. -/
def hiringUncertaintySet {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    (ℓ u : Fin m → ℝ) (η : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {c | ∃ α : Fin m → ℝ, (∀ r, ℓ r ≤ α r ∧ α r ≤ u r) ∧
    ∃ eps : Fin d → ℝ, (∀ i, |eps i| ≤ η) ∧ c.ofLp = Φᵀ *ᵥ α + eps}
/-- Definitional unfolding of `hiringUncertaintySet`. -/
theorem hiringUncertaintySet_def {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    (ℓ u : Fin m → ℝ) (η : ℝ) :
    hiringUncertaintySet Φ ℓ u η =
      {c | ∃ α : Fin m → ℝ, (∀ r, ℓ r ≤ α r ∧ α r ≤ u r) ∧
        ∃ eps : Fin d → ℝ, (∀ i, |eps i| ≤ η) ∧ c.ofLp = Φᵀ *ᵥ α + eps} := rfl
@[simp, grind =]
theorem mem_hiringUncertaintySet_iff {m d : ℕ} {Φ : Matrix (Fin m) (Fin d) ℝ}
    {ℓ u : Fin m → ℝ} {η : ℝ} {c : EuclideanSpace ℝ (Fin d)} :
    c ∈ hiringUncertaintySet Φ ℓ u η ↔
      ∃ α : Fin m → ℝ, (∀ r, ℓ r ≤ α r ∧ α r ≤ u r) ∧
        ∃ eps : Fin d → ℝ, (∀ i, |eps i| ≤ η) ∧ c.ofLp = Φᵀ *ᵥ α + eps := Iff.rfl

/-- Open-noise misspecified linear uncertainty set
`{c | ∃ α ∈ [ℓ, u], ∃ eps ∈ (-η, η)^d, c = Φᵀ α + eps}`. -/
def hiringOpenUncertaintySet {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    (ℓ u : Fin m → ℝ) (η : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {c | ∃ α : Fin m → ℝ, (∀ r, ℓ r ≤ α r ∧ α r ≤ u r) ∧
    ∃ eps : Fin d → ℝ, (∀ i, |eps i| < η) ∧ c.ofLp = Φᵀ *ᵥ α + eps}
/-- Definitional unfolding of `hiringOpenUncertaintySet`. -/
theorem hiringOpenUncertaintySet_def {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    (ℓ u : Fin m → ℝ) (η : ℝ) :
    hiringOpenUncertaintySet Φ ℓ u η =
      {c | ∃ α : Fin m → ℝ, (∀ r, ℓ r ≤ α r ∧ α r ≤ u r) ∧
        ∃ eps : Fin d → ℝ, (∀ i, |eps i| < η) ∧ c.ofLp = Φᵀ *ᵥ α + eps} := rfl
@[simp, grind =]
theorem mem_hiringOpenUncertaintySet_iff {m d : ℕ} {Φ : Matrix (Fin m) (Fin d) ℝ}
    {ℓ u : Fin m → ℝ} {η : ℝ} {c : EuclideanSpace ℝ (Fin d)} :
    c ∈ hiringOpenUncertaintySet Φ ℓ u η ↔
      ∃ α : Fin m → ℝ, (∀ r, ℓ r ≤ α r ∧ α r ≤ u r) ∧
        ∃ eps : Fin d → ℝ, (∀ i, |eps i| < η) ∧ c.ofLp = Φᵀ *ᵥ α + eps := Iff.rfl

/-- The open-noise hiring uncertainty set is contained in the closed hiring uncertainty set. -/
theorem hiringOpenUncertaintySet_subset {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    (ℓ u : Fin m → ℝ) (η : ℝ) :
    hiringOpenUncertaintySet Φ ℓ u η ⊆ hiringUncertaintySet Φ ℓ u η :=
  fun _ ⟨α, hα, eps, heps, hceq⟩ ↦ ⟨α, hα, eps, fun i ↦ (heps i).le, hceq⟩

private lemma hiringUncertainty_comb_eq {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    {c₁ c₂ : EuclideanSpace ℝ (Fin d)} {α₁ α₂ : Fin m → ℝ} {eps₁ eps₂ : Fin d → ℝ}
    (hc₁ : c₁.ofLp = Φᵀ *ᵥ α₁ + eps₁) (hc₂ : c₂.ofLp = Φᵀ *ᵥ α₂ + eps₂) (a b : ℝ) :
    (a • c₁ + b • c₂).ofLp =
      Φᵀ *ᵥ (fun r ↦ a * α₁ r + b * α₂ r) + (fun i ↦ a * eps₁ i + b * eps₂ i) := by
  ext i; have h1 := congrFun hc₁ i; have h2 := congrFun hc₂ i
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2,
    Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]; ring

/-- `hiringUncertaintySet Φ ℓ u η` is convex. -/
theorem convex_hiringUncertaintySet {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    (ℓ u : Fin m → ℝ) (η : ℝ) : Convex ℝ (hiringUncertaintySet Φ ℓ u η) := by
  rintro c₁ ⟨α₁, hα₁, eps₁, heps₁, hceq₁⟩ c₂ ⟨α₂, hα₂, eps₂, heps₂, hceq₂⟩ a b ha hb hab
  exact ⟨fun r ↦ a * α₁ r + b * α₂ r,
    fun r ↦ by simpa [smul_eq_mul] using convex_Icc _ _ (hα₁ r) (hα₂ r) ha hb hab,
    fun i ↦ a * eps₁ i + b * eps₂ i, fun i ↦ abs_le.mpr (by
      simpa [smul_eq_mul] using
        convex_Icc _ _ (abs_le.mp (heps₁ i)) (abs_le.mp (heps₂ i)) ha hb hab),
    hiringUncertainty_comb_eq Φ hceq₁ hceq₂ a b⟩

/-- `hiringOpenUncertaintySet Φ ℓ u η` is convex. -/
theorem convex_hiringOpenUncertaintySet {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    (ℓ u : Fin m → ℝ) (η : ℝ) : Convex ℝ (hiringOpenUncertaintySet Φ ℓ u η) := by
  rintro c₁ ⟨α₁, hα₁, eps₁, heps₁, hceq₁⟩ c₂ ⟨α₂, hα₂, eps₂, heps₂, hceq₂⟩ a b ha hb hab
  exact ⟨fun r ↦ a * α₁ r + b * α₂ r,
    fun r ↦ by simpa [smul_eq_mul] using convex_Icc _ _ (hα₁ r) (hα₂ r) ha hb hab,
    fun i ↦ a * eps₁ i + b * eps₂ i, fun i ↦ abs_lt.mpr (by
      simpa [smul_eq_mul] using
        convex_Ioo _ _ (abs_lt.mp (heps₁ i)) (abs_lt.mp (heps₂ i)) ha hb hab),
    hiringUncertainty_comb_eq Φ hceq₁ hceq₂ a b⟩

/-- `hiringOpenUncertaintySet Φ ℓ u η` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_hiringOpenUncertaintySet {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    (ℓ u : Fin m → ℝ) (η : ℝ) : IsOpen (hiringOpenUncertaintySet Φ ℓ u η) := by
  have heq : hiringOpenUncertaintySet Φ ℓ u η =
      ⋃ α ∈ {α : Fin m → ℝ | ∀ r, ℓ r ≤ α r ∧ α r ≤ u r},
        ⋂ i : Fin d, {c : EuclideanSpace ℝ (Fin d) | |c i - (Φᵀ *ᵥ α) i| < η} := by
    ext c; simp only [mem_hiringOpenUncertaintySet_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_iInter, exists_prop]
    exact ⟨fun ⟨α, hα, eps, heps, hceq⟩ ↦ ⟨α, hα, fun i ↦ by
        rw [show c i = (Φᵀ *ᵥ α) i + eps i from congrFun hceq i, add_sub_cancel_left]
        exact heps i⟩,
      fun ⟨α, hα, hc⟩ ↦ ⟨α, hα, fun i ↦ c i - (Φᵀ *ᵥ α) i, hc,
        by ext i; change c i = (Φᵀ *ᵥ α) i + (c i - (Φᵀ *ᵥ α) i); ring⟩⟩
  rw [heq]; exact isOpen_biUnion fun α _ ↦ isOpen_iInter_of_finite fun i ↦ isOpen_lt
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs continuous_const

/-- `hiringOpenUncertaintySet Φ ℓ u η` is relatively open. -/
theorem isRelativelyOpen_hiringOpenUncertaintySet {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    (ℓ u : Fin m → ℝ) (η : ℝ) : IsRelativelyOpen (hiringOpenUncertaintySet Φ ℓ u η) :=
  isRelativelyOpen_of_isOpen (isOpen_hiringOpenUncertaintySet Φ ℓ u η)

/-- When `∀ r, ℓ r ≤ u r` and `0 < η`, `hiringOpenUncertaintySet Φ ℓ u η` is nonempty. -/
theorem nonempty_hiringOpenUncertaintySet {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    {ℓ u : Fin m → ℝ} (hlu : ∀ r, ℓ r ≤ u r) {η : ℝ} (hη : 0 < η) :
    (hiringOpenUncertaintySet Φ ℓ u η).Nonempty :=
  ⟨WithLp.toLp 2 (Φᵀ *ᵥ ℓ), ℓ, fun r ↦ ⟨le_rfl, hlu r⟩, 0, fun _ ↦ by simpa using hη, by ext; simp⟩

/-- When `∀ r, ℓ r ≤ u r` and `0 < η`, `vectorSpan ℝ (hiringOpenUncertaintySet Φ ℓ u η) = ⊤`. -/
theorem vectorSpan_hiringOpenUncertaintySet_eq_top {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    {ℓ u : Fin m → ℝ} (hlu : ∀ r, ℓ r ≤ u r) {η : ℝ} (hη : 0 < η) :
    vectorSpan ℝ (hiringOpenUncertaintySet Φ ℓ u η) = ⊤ :=
  vectorSpan_eq_top_of_isOpen_nonempty (isOpen_hiringOpenUncertaintySet Φ ℓ u η)
    (nonempty_hiringOpenUncertaintySet Φ hlu hη)

/-- When `∀ r, ℓ r ≤ u r` and `0 < η`, `vectorSpan ℝ (hiringUncertaintySet Φ ℓ u η) = ⊤`. -/
theorem vectorSpan_hiringUncertaintySet_eq_top {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    {ℓ u : Fin m → ℝ} (hlu : ∀ r, ℓ r ≤ u r) {η : ℝ} (hη : 0 < η) :
    vectorSpan ℝ (hiringUncertaintySet Φ ℓ u η) = ⊤ :=
  top_unique ((vectorSpan_hiringOpenUncertaintySet_eq_top Φ hlu hη).ge.trans
    (vectorSpan_mono ℝ (hiringOpenUncertaintySet_subset Φ ℓ u η)))

/-- Monotonicity of `hiringUncertaintySet` in `η`. -/
theorem hiringUncertaintySet_mono {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    (ℓ u : Fin m → ℝ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    hiringUncertaintySet Φ ℓ u η₁ ⊆ hiringUncertaintySet Φ ℓ u η₂ :=
  fun _ ⟨α, hα, eps, heps, hceq⟩ ↦ ⟨α, hα, eps, fun i ↦ (heps i).trans hη, hceq⟩

/-- Monotonicity of `hiringOpenUncertaintySet` in `η`. -/
theorem hiringOpenUncertaintySet_mono {m d : ℕ} (Φ : Matrix (Fin m) (Fin d) ℝ)
    (ℓ u : Fin m → ℝ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    hiringOpenUncertaintySet Φ ℓ u η₁ ⊆ hiringOpenUncertaintySet Φ ℓ u η₂ :=
  fun _ ⟨α, hα, eps, heps, hceq⟩ ↦ ⟨α, hα, eps, fun i ↦ (heps i).trans_le hη, hceq⟩

/-- **Impact of `C`**: increasing `0 < η₁ ≤ η₂` weakly
increases `missingInfoSet X (hiringOpenUncertaintySet Φ ℓ u η)`. -/
theorem missingInfoSet_mono_hiringOpenUncertaintySet {m d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (Φ : Matrix (Fin m) (Fin d) ℝ)
    {ℓ u : Fin m → ℝ} (hlu : ∀ r, ℓ r ≤ u r) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) :
    missingInfoSet X (hiringOpenUncertaintySet Φ ℓ u η₁) ≤
      missingInfoSet X (hiringOpenUncertaintySet Φ ℓ u η₂) :=
  missingInfoSet_mono_of_vectorSpan_eq X (hiringOpenUncertaintySet_mono Φ ℓ u hη)
    ((vectorSpan_hiringOpenUncertaintySet_eq_top Φ hlu hη₁).trans
      (vectorSpan_hiringOpenUncertaintySet_eq_top Φ hlu (hη₁.trans_le hη)).symm)

/-- Closed-noise monotonicity of `missingInfoSet` under increasing `0 < η₁ ≤ η₂`. -/
theorem missingInfoSet_mono_hiringUncertaintySet {m d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d))) (Φ : Matrix (Fin m) (Fin d) ℝ)
    {ℓ u : Fin m → ℝ} (hlu : ∀ r, ℓ r ≤ u r) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) :
    missingInfoSet X (hiringUncertaintySet Φ ℓ u η₁) ≤
      missingInfoSet X (hiringUncertaintySet Φ ℓ u η₂) :=
  missingInfoSet_mono_of_vectorSpan_eq X (hiringUncertaintySet_mono Φ ℓ u hη)
    ((vectorSpan_hiringUncertaintySet_eq_top Φ hlu hη₁).trans
      (vectorSpan_hiringUncertaintySet_eq_top Φ hlu (hη₁.trans_le hη)).symm)

end HiringUncertainty

section ImpactOfXSeparation

private def hiringSepGroups : Fin 2 → Finset (Fin 4) := fun j ↦ if j = 0 then {0, 1} else {2, 3}

private lemma pairwise_disjoint_hiringSepGroups :
    Pairwise (Function.onFun Disjoint hiringSepGroups) := fun j₁ j₂ hne ↦ by
  fin_cases j₁ <;> fin_cases j₂ <;>
    first | exact absurd rfl hne | (dsimp [Function.onFun, hiringSepGroups]; decide)

private def hiringSepFeatures : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ i ↦ if i.1 < 2 then 5 else 1

private lemma hiringSep_cost_bounds {c : EuclideanSpace ℝ (Fin 4)}
    (hc : c ∈ hiringUncertaintySet hiringSepFeatures (fun _ ↦ -3) (fun _ ↦ -2) 1) :
    c 0 ≤ -9 ∧ c 1 ≤ -9 ∧ -4 ≤ c 2 ∧ c 2 ≤ -1 ∧ -4 ≤ c 3 ∧ c 3 ≤ -1 := by
  obtain ⟨α, hα, eps, heps, hceq⟩ := hc; have hα0 := hα 0
  have he (i : Fin 4) : c i = hiringSepFeatures 0 i * α 0 + eps i := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hceq i
  have hc0 := he 0; have hc1 := he 1; have hc2 := he 2; have hc3 := he 3
  simp only [hiringSepFeatures, Matrix.of_apply] at hc0 hc1 hc2 hc3; norm_num at hc0 hc1 hc2 hc3
  have hb0 := abs_le.mp (heps 0); have hb1 := abs_le.mp (heps 1)
  have hb2 := abs_le.mp (heps 2); have hb3 := abs_le.mp (heps 3)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma hiringSep_inner_bound {c y : EuclideanSpace ℝ (Fin 4)}
    (hc : c ∈ hiringUncertaintySet hiringSepFeatures (fun _ ↦ -3) (fun _ ↦ -2) 1)
    (hy : ∀ i : Fin 4, 0 ≤ y i ∧ y i ≤ 1) :
    9 * (1 - y 0) + 9 * (1 - y 1) - 4 * y 2 - 4 * y 3 ≤ ⟪c, y⟫_ℝ - (c 0 + c 1) := by
  obtain ⟨hc0, hc1, hc2, -, hc3, -⟩ := hiringSep_cost_bounds hc
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_four]
  nlinarith [(hy 0).2, (hy 1).2, (hy 2).1, (hy 3).1]

private lemma hiringSep_vanilla_optimalSet {c : EuclideanSpace ℝ (Fin 4)}
    (hc : c ∈ hiringUncertaintySet hiringSepFeatures (fun _ ↦ -3) (fun _ ↦ -2) 1) :
    optimalSet (vanillaHiringPolytope 4 2) c = {!₂[1, 1, 0, 0]} := by
  let xStar : EuclideanSpace ℝ (Fin 4) := !₂[1, 1, 0, 0]
  have hxStar_mem : xStar ∈ vanillaHiringPolytope 4 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [xStar], by norm_num [xStar, Fin.sum_univ_four]⟩
  have hxStar_val : ⟪c, xStar⟫_ℝ = c 0 + c 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [xStar, dotProduct, Fin.sum_univ_four]
  ext x; simp only [mem_optimalSet_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hx, hmin⟩
    have hbd := hiringSep_inner_bound hc hx.1
    have hle := (hmin xStar hxStar_mem).trans_eq hxStar_val
    have hsum : x 0 + x 1 + x 2 + x 3 ≤ 2 := by simpa [Fin.sum_univ_four] using hx.2
    have := hx.1 0; have := hx.1 1; have := hx.1 2; have := hx.1 3
    ext i; fin_cases i <;> simp <;> linarith
  · rintro rfl; refine ⟨hxStar_mem, fun y hy ↦ ?_⟩
    have hbd := hiringSep_inner_bound hc hy.1
    have hsum : y 0 + y 1 + y 2 + y 3 ≤ 2 := by simpa [Fin.sum_univ_four] using hy.2
    have := hy.1 0; have := hy.1 1; linarith

private lemma hiringSep_vanilla_missingInfo_zero {C : Set (EuclideanSpace ℝ (Fin 4))}
    (hCsub : C ⊆ hiringUncertaintySet hiringSepFeatures (fun _ ↦ -3) (fun _ ↦ -2) 1) :
    missingInfoSet (vanillaHiringPolytope 4 2) C = 0 := by
  rw [missingInfoSet_def, missingInfo_eq_zero_iff]
  have hsub : reachableSols (vanillaHiringPolytope 4 2) C ⊆ ({!₂[1, 1, 0, 0]} : Set _) := by
    intro x hx; obtain ⟨c, hcC, hx_opt⟩ := mem_reachableSols_iff.mp hx
    rwa [hiringSep_vanilla_optimalSet (hCsub hcC)] at hx_opt
  exact ((vectorSpan_mono ℝ hsub).trans_eq (vectorSpan_singleton ℝ _)).trans bot_le

private lemma hiringSep_exp_mem_polytope {x₀ x₁ x₂ x₃ : ℝ}
    (hx₀ : 0 ≤ x₀ ∧ x₀ ≤ 1) (hx₁ : 0 ≤ x₁ ∧ x₁ ≤ 1) (hx₂ : 0 ≤ x₂ ∧ x₂ ≤ 1)
    (hx₃ : 0 ≤ x₃ ∧ x₃ ≤ 1) (h01 : x₀ + x₁ ≤ 1) (h23 : x₂ + x₃ ≤ 1) :
    !₂[x₀, x₁, x₂, x₃] ∈ experienceHiringPolytope 2 1 hiringSepGroups :=
  ⟨⟨fun i ↦ by fin_cases i <;> simp [hx₀, hx₁, hx₂, hx₃], by simp [Fin.sum_univ_four]; linarith⟩,
    fun j ↦ by fin_cases j <;> simp [hiringSepGroups] <;> linarith⟩

private lemma hiringSep_exp_eqOn_groups {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ reachableSols (experienceHiringPolytope 2 1 hiringSepGroups)
      (hiringUncertaintySet hiringSepFeatures (fun _ ↦ -3) (fun _ ↦ -2) 1)) :
    x 0 + x 1 = 1 ∧ x 2 + x 3 = 1 := by
  obtain ⟨c, hcC, hx_opt⟩ := mem_reachableSols_iff.mp hx
  obtain ⟨hc0, -, -, hc2, -, -⟩ := hiringSep_cost_bounds hcC
  have hx01 : x 0 + x 1 ≤ 1 := by simpa [hiringSepGroups] using hx_opt.1.2 0
  have hx23 : x 2 + x 3 ≤ 1 := by simpa [hiringSepGroups] using hx_opt.1.2 1
  have h0 := hx_opt.1.1.1 0; have h1 := hx_opt.1.1.1 1
  have h2 := hx_opt.1.1.1 2; have h3 := hx_opt.1.1.1 3
  have hdot : ∀ y ∈ experienceHiringPolytope 2 1 hiringSepGroups,
      c 0 * x 0 + c 1 * x 1 + c 2 * x 2 + c 3 * x 3 ≤
        c 0 * y 0 + c 1 * y 1 + c 2 * y 2 + c 3 * y 3 := fun y hy ↦ by
    have h := hx_opt.2 y hy
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [dotProduct, star_trivial, Fin.sum_univ_four] at h; linarith
  have hle0 := hdot !₂[1 - x 1, x 1, x 2, x 3]
    (hiringSep_exp_mem_polytope ⟨by linarith, by linarith⟩ h1 h2 h3 (by linarith) hx23)
  have hle2 := hdot !₂[x 0, x 1, 1 - x 3, x 3]
    (hiringSep_exp_mem_polytope h0 h1 ⟨by linarith, by linarith⟩ h3 hx01 (by linarith))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle0 hle2
  exact ⟨le_antisymm hx01 (by nlinarith [show (1 - x 1 - x 0) * c 0 ≥ 0 by linarith]),
    le_antisymm hx23 (by nlinarith [show (1 - x 3 - x 2) * c 2 ≥ 0 by linarith])⟩

private lemma hiringSep_exp_reachable_of_bin {C : Set (EuclideanSpace ℝ (Fin 4))}
    (hopen : hiringOpenUncertaintySet hiringSepFeatures (fun _ ↦ -3) (fun _ ↦ -2) 1 ⊆ C)
    {a0 a1 a2 a3 : ℝ} (ha0 : a0 = 0 ∨ a0 = 1) (ha1 : a1 = 0 ∨ a1 = 1)
    (ha2 : a2 = 0 ∨ a2 = 1) (ha3 : a3 = 0 ∨ a3 = 1) (h01 : a0 + a1 = 1) (h23 : a2 + a3 = 1) :
    !₂[a0, a1, a2, a3] ∈ reachableSols (experienceHiringPolytope 2 1 hiringSepGroups) C := by
  let c : EuclideanSpace ℝ (Fin 4) :=
    !₂[if a0 = 1 then -10 - 1 / 2 else -10 + 1 / 2, if a1 = 1 then -10 - 1 / 2 else -10 + 1 / 2,
       if a2 = 1 then -2 - 1 / 2 else -2 + 1 / 2, if a3 = 1 then -2 - 1 / 2 else -2 + 1 / 2]
  have hc_mem : c ∈ hiringOpenUncertaintySet hiringSepFeatures (fun _ ↦ -3) (fun _ ↦ -2) 1 := by
    refine ⟨fun _ ↦ -2, fun _ ↦ by norm_num, ![c 0 + 10, c 1 + 10, c 2 + 2, c 3 + 2], fun i ↦ ?_,
      by ext i; fin_cases i <;> simp [c, hiringSepFeatures, Matrix.mulVec, dotProduct] <;> ring⟩
    fin_cases i <;> [rcases ha0 with h | h; rcases ha1 with h | h;
      rcases ha2 with h | h; rcases ha3 with h | h] <;> simp [c, h] <;> norm_num
  have hbin : ∀ x : ℝ, x = 0 ∨ x = 1 → 0 ≤ x ∧ x ≤ 1 := by rintro x (rfl | rfl) <;> norm_num
  refine mem_reachableSols_iff.mpr ⟨c, hopen hc_mem, hiringSep_exp_mem_polytope
    (hbin _ ha0) (hbin _ ha1) (hbin _ ha2) (hbin _ ha3) h01.le h23.le, fun y hy ↦ ?_⟩
  have hy01 : y 0 + y 1 ≤ 1 := by simpa [hiringSepGroups] using hy.2 0
  have hy23 : y 2 + y 3 ≤ 1 := by simpa [hiringSepGroups] using hy.2 1
  have := hy.1.1 0; have := hy.1.1 1; have := hy.1.1 2; have := hy.1.1 3
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [c, dotProduct, star_trivial, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;>
    rcases ha2 with rfl | rfl <;> rcases ha3 with rfl | rfl <;> simp <;> linarith

private lemma hiringSep_exp_missingInfo_eq_two {C : Set (EuclideanSpace ℝ (Fin 4))}
    (hopen : hiringOpenUncertaintySet hiringSepFeatures (fun _ ↦ -3) (fun _ ↦ -2) 1 ⊆ C)
    (hclosed : C ⊆ hiringUncertaintySet hiringSepFeatures (fun _ ↦ -3) (fun _ ↦ -2) 1) :
    missingInfoSet (experienceHiringPolytope 2 1 hiringSepGroups) C = 2 := by
  let X := experienceHiringPolytope 2 1 hiringSepGroups
  let v₁ : EuclideanSpace ℝ (Fin 4) := !₂[-1, 1, 0, 0]
  let v₂ : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, -1, 1]
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℝ (Set.range ![v₁, v₂])
  have hx1010 := hiringSep_exp_reachable_of_bin hopen (.inr rfl) (.inl rfl) (.inr rfl) (.inl rfl)
    (by norm_num) (by norm_num)
  have hv₁_mem : v₁ ∈ vectorSpan ℝ (reachableSols X C) :=
    (show v₁ = !₂[(0 : ℝ), 1, 1, 0] - !₂[1, 0, 1, 0] by ext i; fin_cases i <;> norm_num [v₁]) ▸
      vsub_mem_vectorSpan ℝ (hiringSep_exp_reachable_of_bin hopen (.inl rfl) (.inr rfl) (.inr rfl)
        (.inl rfl) (by norm_num) (by norm_num)) hx1010
  have hv₂_mem : v₂ ∈ vectorSpan ℝ (reachableSols X C) :=
    (show v₂ = !₂[(1 : ℝ), 0, 0, 1] - !₂[1, 0, 1, 0] by ext i; fin_cases i <;> norm_num [v₂]) ▸
      vsub_mem_vectorSpan ℝ (hiringSep_exp_reachable_of_bin hopen (.inr rfl) (.inl rfl) (.inl rfl)
        (.inr rfl) (by norm_num) (by norm_num)) hx1010
  have hle_span : vectorSpan ℝ (reachableSols X C) ≤ W := by
    have hgrp : ∀ z ∈ reachableSols X C, z 0 + z 1 = 1 ∧ z 2 + z 3 = 1 := fun _ hz ↦
      let ⟨c, hc, ho⟩ := mem_reachableSols_iff.mp hz
      hiringSep_exp_eqOn_groups (mem_reachableSols_iff.mpr ⟨c, hclosed hc, ho⟩)
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    have hgx := hgrp x hx; have hgy := hgrp y hy; change x - y ∈ W
    rw [show x - y = (x 1 - y 1) • v₁ + (x 3 - y 3) • v₂ by
      ext i; fin_cases i <;> simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, v₁, v₂] <;> norm_num <;> linarith]
    exact W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (W.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
  have hspan_eq : vectorSpan ℝ (reachableSols X C) = W := le_antisymm hle_span
    (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ by fin_cases i <;> assumption)
  have hli : LinearIndependent ℝ ![v₁, v₂] := Fintype.linearIndependent_iff.mpr fun α hsum ↦ by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 1) hsum
    have h3 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 3) hsum
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, v₁, v₂] at h1 h3
    norm_num at h1 h3; intro i; fin_cases i <;> simp [h1, h3]
  have hCtop : vectorSpan ℝ C = ⊤ :=
    top_unique ((vectorSpan_hiringOpenUncertaintySet_eq_top hiringSepFeatures
      (fun _ ↦ by norm_num) zero_lt_one).ge.trans (vectorSpan_mono ℝ hopen))
  rw [missingInfoSet_def, missingInfo_eq_finrank_sub, hCtop, Submodule.top_orthogonal_eq_bot,
    inf_bot_eq, finrank_bot, Nat.sub_zero, hspan_eq, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Impact of `X` separation**: adding pairwise-disjoint
experience quotas strictly shrinks the decision polytope (`experienceHiringPolytope ⊆
vanillaHiringPolytope`) while strictly increasing `missingInfoSet` from `0` to `2` on the same
misspecified linear uncertainty set (open, closed, and binary formulations). -/
theorem exists_experience_strictly_more_missingInfo_than_vanilla :
    ∃ (d m r k h : ℕ) (I : Fin r → Finset (Fin d))
      (Φ : Matrix (Fin m) (Fin d) ℝ) (ℓ u : Fin m → ℝ) (η : ℝ),
      0 < η ∧ (∀ j, ℓ j ≤ u j) ∧ Pairwise (Function.onFun Disjoint I) ∧
      let X_van := vanillaHiringPolytope d k; let X_exp := experienceHiringPolytope k h I
      let C_open := hiringOpenUncertaintySet Φ ℓ u η; let C_closed := hiringUncertaintySet Φ ℓ u η
      X_exp ⊆ X_van ∧ missingInfoSet X_van C_open = 0 ∧ missingInfoSet X_exp C_open = 2 ∧
      missingInfoSet X_van C_open < missingInfoSet X_exp C_open ∧
      missingInfoSet X_van C_closed = 0 ∧ missingInfoSet X_exp C_closed = 2 ∧
      missingInfoSet X_van C_closed < missingInfoSet X_exp C_closed ∧
      missingInfoSet (vanillaHiringSet d k) C_open = 0 ∧
      missingInfoSet (experienceHiringSet k h I) C_open = 2 := by
  refine ⟨4, 1, 2, 2, 1, hiringSepGroups, hiringSepFeatures, fun _ ↦ -3, fun _ ↦ -2, 1,
    zero_lt_one, fun _ ↦ by norm_num, pairwise_disjoint_hiringSepGroups, ?_⟩
  have hsub := hiringOpenUncertaintySet_subset hiringSepFeatures (fun _ ↦ -3) (fun _ ↦ -2) 1
  have hvan0 := hiringSep_vanilla_missingInfo_zero hsub
  have hexp2 := hiringSep_exp_missingInfo_eq_two Subset.rfl hsub
  have hvanC := hiringSep_vanilla_missingInfo_zero Subset.rfl
  have hexpC := hiringSep_exp_missingInfo_eq_two hsub Subset.rfl
  refine ⟨experienceHiringPolytope_subset_vanillaHiringPolytope 2 1 hiringSepGroups,
    hvan0, hexp2, by omega, hvanC, hexpC, by omega, ?_, ?_⟩
  · rw [← (vanillaHiring_lp_relaxation_equiv 4 2 (D := ∅)
      (isRelativelyOpen_hiringOpenUncertaintySet _ _ _ _)
      (convex_hiringOpenUncertaintySet _ _ _ _)).2.2, hvan0]
  · rw [← (experienceHiring_lp_relaxation_equiv 2 1 pairwise_disjoint_hiringSepGroups
      (D := ∅) (isRelativelyOpen_hiringOpenUncertaintySet _ _ _ _)
      (convex_hiringOpenUncertaintySet _ _ _ _)).2.2, hexp2]

end ImpactOfXSeparation

end HiringInterviews

end Papers.arxiv_2602_15365
