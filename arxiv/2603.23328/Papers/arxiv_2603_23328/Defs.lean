module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Ulyanov, "Graph Puzzles II.1:
   Counterexamples to Jain's Second Unit Vector Flows Conjecture", arXiv:2603.23328 (v1),
   https://arxiv.org/abs/2603.23328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.NowhereZeroFlow.UnitVectorFlow
public import PaperLib.Geometry.Sphere.Cap

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sphere Nowhere-Zero Flow Labelings, Great-Circle Triples, and the Jain--Tutte Implication

This module formalizes the foundational definitions, sphere flow-labeling predicates, Jain's second
unit vector flows conjecture, and the implication to Tutte's cubic $5$-flow conjecture from
Section 1 of Nikolay Ulyanov, *Graph Puzzles II.1: Counterexamples to Jain's Second Unit Vector
Flows Conjecture* (`arXiv:2603.23328` / `arXiv:2603.23328v1`), under standard Lean axioms.

## Main declarations

- **Unit $2$-sphere and equidistant great-circle triples**:
  - `Papers.arxiv_2603_23328.Sphere2`: the unit $2$-sphere
    `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
  - `Papers.arxiv_2603_23328.mkSphere2` and coordinate simplification lemmas `mkSphere2_ofLp_*`.
  - `Papers.arxiv_2603_23328.IsEquidistantGreatCircleTriple`: geometric predicate that three
    points on `Sphere2` lie at angular spacing $2\pi / 3$ along a parametrized great circle
    `TauCeti.greatCircle`.
  - `Papers.arxiv_2603_23328.isEquidistantGreatCircleTriple_iff_sum_eq_zero`: equivalence between
    equidistant great-circle triples on $S^2$ and vanishing vector sum $a + b + c = 0$ in
    $\mathbb{R}^3$, together with pairwise inner-product, distinctness, permutation, and
    antipodal-negation corollaries.
- **Sphere nowhere-zero $k$-flow labelings and Jain's second conjecture**:
  - `Papers.arxiv_2603_23328.IsSphereNowhereZeroKFlowOn` and
    `Papers.arxiv_2603_23328.IsSphereNowhereZeroKFlow`: integer labelings $q : S^2 \to \mathbb{Z}$
    nonzero of absolute value strictly less than $k$ satisfying antipodality $q(-p) + q(p) = 0$ and
    vanishing sum on all equidistant great-circle triples.
  - `Papers.arxiv_2603_23328.JainSphereNZ5FlowConjecture`: Jain's second conjecture on $S^2$
    (disproved in `Counterexample1` and `Counterexample2`).
- **Conditional implication to Tutte's cubic $5$-flow conjecture**:
  - `Papers.arxiv_2603_23328.tutteCubicFiveFlowConjecture_of_jain` and
    `Papers.arxiv_2603_23328.exists_simpleGraph_intFiveFlow_of_jain`: proof on canonical
    `Graph.JainUnitVectorFlowConjecture` and `Graph.TutteCubicFiveFlowConjecture` that Jain's two
    conjectures jointly imply Tutte's cubic $5$-flow conjecture for finite bridgeless cubic
    multigraphs and simple graphs.

## Source correspondence

- Section 1 (*Introduction*, Conjectures 1.1--1.3), and Tutte's cubic $5$-flow
  conjecture implication (`gp2-1.tex` lines 147--170): `Sphere2`, `IsEquidistantGreatCircleTriple`,
  `isEquidistantGreatCircleTriple_iff_sum_eq_zero`, `IsSphereNowhereZeroKFlowOn`,
  `IsSphereNowhereZeroKFlow`, `JainSphereNZ5FlowConjecture`,
  `tutteCubicFiveFlowConjecture_of_jain`, `exists_simpleGraph_intFiveFlow_of_jain` (consuming
  `Graph.Orientation.IsUnitVectorFlow`, `Graph.JainUnitVectorFlowConjecture`, and
  `Graph.TutteCubicFiveFlowConjecture` from
  `PaperLib.Combinatorics.NowhereZeroFlow.UnitVectorFlow`).

## Formalization Notes

None in Section 1 (see `README.md#formalization-notes` for the Section 3.1 small-circle pair-count
note).
-/

public section

open scoped RealInnerProductSpace Graph Sym2

namespace Papers.arxiv_2603_23328

/-! ### 1. Unit 2-Sphere and Equidistant Great-Circle Triples -/

/-- The unit $2$-sphere $S^2 = \{x \in \mathbb{R}^3 : \|x\| = 1\}$ modeled on canonical Euclidean
$3$-space `EuclideanSpace ℝ (Fin 3)`. -/
abbrev Sphere2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma norm_toLp_fin3_eq_one {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Real.norm_eq_abs, sq_abs]
  rw [h, Real.sqrt_one]

/-- Construct a point on `Sphere2` from three real coordinates satisfying $x^2 + y^2 + z^2 = 1$. -/
noncomputable def mkSphere2 (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : Sphere2 :=
  ⟨WithLp.toLp 2 ![x, y, z], mem_sphere_zero_iff_norm.mpr (norm_toLp_fin3_eq_one h)⟩

theorem mkSphere2_def (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkSphere2 x y z h : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![x, y, z] := by
  rfl

@[simp, grind =]
theorem mkSphere2_ofLp_zero (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkSphere2 x y z h : EuclideanSpace ℝ (Fin 3)).ofLp 0 = x := by
  rfl

@[simp, grind =]
theorem mkSphere2_ofLp_one (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkSphere2 x y z h : EuclideanSpace ℝ (Fin 3)).ofLp 1 = y := by
  rfl

@[simp, grind =]
theorem mkSphere2_ofLp_two (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkSphere2 x y z h : EuclideanSpace ℝ (Fin 3)).ofLp 2 = z := by
  rfl

/-- Three points `a, b, c : Sphere2` form an equidistant triple on a great circle if there exist an
orthonormal pair `u, v : Sphere2` and an angle `θ : ℝ` such that `a, b, c` occur at `θ`,
`θ + 2π / 3`, and `θ + 4π / 3` (in either traversal orientation) along `TauCeti.greatCircle`. -/
def IsEquidistantGreatCircleTriple (a b c : Sphere2) : Prop :=
  ∃ (u v : Sphere2) (huv : ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫ = 0)
    (θ : ℝ),
    a = TauCeti.greatCircle u v huv θ ∧
      (b = TauCeti.greatCircle u v huv (θ + 2 * Real.pi / 3) ∧
          c = TauCeti.greatCircle u v huv (θ + 4 * Real.pi / 3) ∨
        b = TauCeti.greatCircle u v huv (θ + 4 * Real.pi / 3) ∧
          c = TauCeti.greatCircle u v huv (θ + 2 * Real.pi / 3))

theorem isEquidistantGreatCircleTriple_def (a b c : Sphere2) :
    IsEquidistantGreatCircleTriple a b c ↔
      ∃ (u v : Sphere2)
        (huv : ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫ = 0) (θ : ℝ),
        a = TauCeti.greatCircle u v huv θ ∧
          (b = TauCeti.greatCircle u v huv (θ + 2 * Real.pi / 3) ∧
              c = TauCeti.greatCircle u v huv (θ + 4 * Real.pi / 3) ∨
            b = TauCeti.greatCircle u v huv (θ + 4 * Real.pi / 3) ∧
              c = TauCeti.greatCircle u v huv (θ + 2 * Real.pi / 3)) := by
  rfl

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_three]; ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_three]; ring

private lemma greatCircle_equidistant_sum_eq_zero (u v : Sphere2)
    (huv : ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫ = 0) (θ : ℝ) :
    (TauCeti.greatCircle u v huv θ : EuclideanSpace ℝ (Fin 3)) +
        (TauCeti.greatCircle u v huv (θ + 2 * Real.pi / 3) : EuclideanSpace ℝ (Fin 3)) +
        (TauCeti.greatCircle u v huv (θ + 4 * Real.pi / 3) : EuclideanSpace ℝ (Fin 3)) = 0 := by
  simp only [TauCeti.coe_greatCircle_apply, Real.cos_add, Real.sin_add,
    cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three, sin_four_pi_div_three]
  have hc : Real.cos θ + (Real.cos θ * (-1 / 2) - Real.sin θ * (Real.sqrt 3 / 2)) +
      (Real.cos θ * (-1 / 2) - Real.sin θ * (-Real.sqrt 3 / 2)) = 0 := by ring
  have hs : Real.sin θ + (Real.sin θ * (-1 / 2) + Real.cos θ * (Real.sqrt 3 / 2)) +
      (Real.sin θ * (-1 / 2) + Real.cos θ * (-Real.sqrt 3 / 2)) = 0 := by ring
  calc
    (Real.cos θ • (u : EuclideanSpace ℝ (Fin 3)) +
        Real.sin θ • (v : EuclideanSpace ℝ (Fin 3))) +
      ((Real.cos θ * (-1 / 2) - Real.sin θ * (Real.sqrt 3 / 2)) • (u : EuclideanSpace ℝ (Fin 3)) +
        (Real.sin θ * (-1 / 2) + Real.cos θ * (Real.sqrt 3 / 2)) • (v : EuclideanSpace ℝ (Fin 3))) +
      ((Real.cos θ * (-1 / 2) - Real.sin θ * (-Real.sqrt 3 / 2)) • (u : EuclideanSpace ℝ (Fin 3)) +
        (Real.sin θ * (-1 / 2) + Real.cos θ * (-Real.sqrt 3 / 2)) •
          (v : EuclideanSpace ℝ (Fin 3)))
      = (Real.cos θ + (Real.cos θ * (-1 / 2) - Real.sin θ * (Real.sqrt 3 / 2)) +
          (Real.cos θ * (-1 / 2) - Real.sin θ * (-Real.sqrt 3 / 2))) •
            (u : EuclideanSpace ℝ (Fin 3)) +
        (Real.sin θ + (Real.sin θ * (-1 / 2) + Real.cos θ * (Real.sqrt 3 / 2)) +
          (Real.sin θ * (-1 / 2) + Real.cos θ * (-Real.sqrt 3 / 2))) •
            (v : EuclideanSpace ℝ (Fin 3)) := by module
    _ = 0 := by rw [hc, hs, zero_smul, zero_smul, add_zero]

private lemma inner_eq_neg_half_of_sum_eq_zero {a b c : Sphere2}
    (hsum : (a : EuclideanSpace ℝ (Fin 3)) + (b : EuclideanSpace ℝ (Fin 3)) +
      (c : EuclideanSpace ℝ (Fin 3)) = 0) :
    ⟪(a : EuclideanSpace ℝ (Fin 3)), (b : EuclideanSpace ℝ (Fin 3))⟫ = -1 / 2 := by
  have hab_eq : (a : EuclideanSpace ℝ (Fin 3)) + (b : EuclideanSpace ℝ (Fin 3)) =
      -(c : EuclideanSpace ℝ (Fin 3)) := eq_neg_of_add_eq_zero_left hsum
  have hn_a : ‖(a : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere a
  have hn_b : ‖(b : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere b
  have hn_c : ‖(c : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere c
  have hsq : ‖(a : EuclideanSpace ℝ (Fin 3)) + (b : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [hab_eq, norm_neg, hn_c, one_pow]
  rw [norm_add_sq_real, hn_a, hn_b] at hsq
  linarith

/-- **Fundamental characterization of equidistant great-circle triples**: three unit vectors
`a, b, c : Sphere2` lie at angular spacing $2\pi / 3$ along a great circle if and only if their
ambient vector sum in $\mathbb{R}^3$ vanishes. -/
theorem isEquidistantGreatCircleTriple_iff_sum_eq_zero (a b c : Sphere2) :
    IsEquidistantGreatCircleTriple a b c ↔
      (a : EuclideanSpace ℝ (Fin 3)) + (b : EuclideanSpace ℝ (Fin 3)) +
        (c : EuclideanSpace ℝ (Fin 3)) = 0 := by
  constructor
  · rintro ⟨u, v, huv, θ, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact greatCircle_equidistant_sum_eq_zero u v huv θ
    · have h := greatCircle_equidistant_sum_eq_zero u v huv θ
      abel_nf at h ⊢; exact h
  · intro hsum
    have hab : ⟪(a : EuclideanSpace ℝ (Fin 3)), (b : EuclideanSpace ℝ (Fin 3))⟫ = -1 / 2 :=
      inner_eq_neg_half_of_sum_eq_zero hsum
    have hba : ⟪(b : EuclideanSpace ℝ (Fin 3)), (a : EuclideanSpace ℝ (Fin 3))⟫ = -1 / 2 := by
      rwa [real_inner_comm]
    have hn_a : ‖(a : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere a
    have hn_b : ‖(b : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere b
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    let w : EuclideanSpace ℝ (Fin 3) :=
      (b : EuclideanSpace ℝ (Fin 3)) + (1 / 2 : ℝ) • (a : EuclideanSpace ℝ (Fin 3))
    have hw_orth : ⟪(a : EuclideanSpace ℝ (Fin 3)), w⟫ = 0 := by
      simp only [w, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn_a, hab]
      ring
    have hw_norm_sq : ‖w‖ ^ 2 = 3 / 4 := by
      simp only [w, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hn_a,
        hn_b, hba]
      norm_num
    let vVec : EuclideanSpace ℝ (Fin 3) := (2 / Real.sqrt 3) • w
    have hv_norm : ‖vVec‖ = 1 := by
      have hv_nonneg : 0 ≤ ‖vVec‖ := norm_nonneg _
      rw [← sq_eq_sq₀ hv_nonneg zero_le_one]
      simp only [vVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, hsq3, hw_norm_sq]
      norm_num
    let v : Sphere2 := ⟨vVec, mem_sphere_zero_iff_norm.mpr hv_norm⟩
    have huv : ⟪(a : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
      change ⟪(a : EuclideanSpace ℝ (Fin 3)), (2 / Real.sqrt 3) • w⟫ = 0
      rw [real_inner_smul_right, hw_orth, mul_zero]
    refine ⟨a, v, huv, 0, (TauCeti.greatCircle_zero a v huv).symm, Or.inl ⟨?_, ?_⟩⟩
    · apply Subtype.ext
      rw [zero_add, TauCeti.coe_greatCircle_apply, cos_two_pi_div_three, sin_two_pi_div_three]
      change (b : EuclideanSpace ℝ (Fin 3)) = (-1 / 2 : ℝ) • (a : EuclideanSpace ℝ (Fin 3)) +
        (Real.sqrt 3 / 2 : ℝ) • ((2 / Real.sqrt 3 : ℝ) • w)
      rw [smul_smul]
      have hmul : Real.sqrt 3 / 2 * (2 / Real.sqrt 3) = 1 := by field_simp [hs3_ne]
      rw [hmul, one_smul]; simp only [w]; module
    · apply Subtype.ext
      rw [zero_add, TauCeti.coe_greatCircle_apply, cos_four_pi_div_three, sin_four_pi_div_three]
      change (c : EuclideanSpace ℝ (Fin 3)) = (-1 / 2 : ℝ) • (a : EuclideanSpace ℝ (Fin 3)) +
        (-Real.sqrt 3 / 2 : ℝ) • ((2 / Real.sqrt 3 : ℝ) • w)
      rw [smul_smul]
      have hmul : -Real.sqrt 3 / 2 * (2 / Real.sqrt 3) = -1 := by field_simp [hs3_ne]
      rw [hmul, neg_one_smul]
      have hc_eq : (c : EuclideanSpace ℝ (Fin 3)) =
          -((a : EuclideanSpace ℝ (Fin 3)) + (b : EuclideanSpace ℝ (Fin 3))) :=
        eq_neg_of_add_eq_zero_right hsum
      rw [hc_eq]; simp only [w]; module

/-- The ambient vector sum in $\mathbb{R}^3$ of an equidistant great-circle triple vanishes. -/
theorem IsEquidistantGreatCircleTriple.sum_eq_zero {a b c : Sphere2}
    (h : IsEquidistantGreatCircleTriple a b c) :
    (a : EuclideanSpace ℝ (Fin 3)) + (b : EuclideanSpace ℝ (Fin 3)) +
      (c : EuclideanSpace ℝ (Fin 3)) = 0 :=
  (isEquidistantGreatCircleTriple_iff_sum_eq_zero a b c).mp h

/-- Swapping the last two points preserves `IsEquidistantGreatCircleTriple`. -/
theorem IsEquidistantGreatCircleTriple.symm_bc {a b c : Sphere2}
    (h : IsEquidistantGreatCircleTriple a b c) : IsEquidistantGreatCircleTriple a c b := by
  rw [isEquidistantGreatCircleTriple_iff_sum_eq_zero] at h ⊢
  abel_nf at h ⊢; exact h

/-- Cyclic permutation preserves `IsEquidistantGreatCircleTriple`. -/
theorem IsEquidistantGreatCircleTriple.rotate {a b c : Sphere2}
    (h : IsEquidistantGreatCircleTriple a b c) : IsEquidistantGreatCircleTriple b c a := by
  rw [isEquidistantGreatCircleTriple_iff_sum_eq_zero] at h ⊢
  abel_nf at h ⊢; exact h

/-- Simultaneous antipodal negation preserves `IsEquidistantGreatCircleTriple`. -/
theorem IsEquidistantGreatCircleTriple.neg {a b c : Sphere2}
    (h : IsEquidistantGreatCircleTriple a b c) : IsEquidistantGreatCircleTriple (-a) (-b) (-c) := by
  rw [isEquidistantGreatCircleTriple_iff_sum_eq_zero] at h ⊢
  simp only [coe_neg_sphere]; rw [← neg_add, ← neg_add, h, neg_zero]

/-- All pairwise Euclidean inner products in an equidistant great-circle triple equal $-1 / 2$. -/
theorem IsEquidistantGreatCircleTriple.inner_eq_neg_half {a b c : Sphere2}
    (h : IsEquidistantGreatCircleTriple a b c) :
    ⟪(a : EuclideanSpace ℝ (Fin 3)), (b : EuclideanSpace ℝ (Fin 3))⟫ = -1 / 2 ∧
      ⟪(b : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫ = -1 / 2 ∧
      ⟪(c : EuclideanSpace ℝ (Fin 3)), (a : EuclideanSpace ℝ (Fin 3))⟫ = -1 / 2 :=
  ⟨inner_eq_neg_half_of_sum_eq_zero h.sum_eq_zero,
    inner_eq_neg_half_of_sum_eq_zero h.rotate.sum_eq_zero,
    inner_eq_neg_half_of_sum_eq_zero h.rotate.rotate.sum_eq_zero⟩

/-- First and second points of an equidistant great-circle triple are distinct. -/
theorem IsEquidistantGreatCircleTriple.ne_ab {a b c : Sphere2}
    (h : IsEquidistantGreatCircleTriple a b c) : a ≠ b := by
  intro hab
  have hin := h.inner_eq_neg_half.1
  rw [hab, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere b] at hin
  norm_num at hin

/-- Second and third points of an equidistant great-circle triple are distinct. -/
theorem IsEquidistantGreatCircleTriple.ne_bc {a b c : Sphere2}
    (h : IsEquidistantGreatCircleTriple a b c) : b ≠ c :=
  h.rotate.ne_ab

/-- Third and first points of an equidistant great-circle triple are distinct. -/
theorem IsEquidistantGreatCircleTriple.ne_ca {a b c : Sphere2}
    (h : IsEquidistantGreatCircleTriple a b c) : c ≠ a :=
  h.rotate.rotate.ne_ab

/-- First and third points of an equidistant great-circle triple are distinct. -/
theorem IsEquidistantGreatCircleTriple.ne_ac {a b c : Sphere2}
    (h : IsEquidistantGreatCircleTriple a b c) : a ≠ c :=
  h.ne_ca.symm

/-! ### 2. Sphere Nowhere-Zero `k`-Flow Labelings -/

/-- A nowhere-zero `k`-flow labeling restricted to a subset `S ⊆ S^2` assigns nonzero integers of
absolute value strictly less than `k` to points of `S` so that antipodal pairs in `S` sum to `0`
and equidistant great-circle triples contained in `S` sum to `0`. -/
def IsSphereNowhereZeroKFlowOn (S : Set Sphere2) (k : ℕ) (q : Sphere2 → ℤ) : Prop :=
  (∀ p ∈ S, q p ≠ 0 ∧ |q p| < (k : ℤ)) ∧
    (∀ p ∈ S, -p ∈ S → q (-p) + q p = 0) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, IsEquidistantGreatCircleTriple a b c → q a + q b + q c = 0)

theorem isSphereNowhereZeroKFlowOn_def (S : Set Sphere2) (k : ℕ) (q : Sphere2 → ℤ) :
    IsSphereNowhereZeroKFlowOn S k q ↔
      (∀ p ∈ S, q p ≠ 0 ∧ |q p| < (k : ℤ)) ∧
        (∀ p ∈ S, -p ∈ S → q (-p) + q p = 0) ∧
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
          IsEquidistantGreatCircleTriple a b c → q a + q b + q c = 0) := by
  rfl

/-- A global nowhere-zero `k`-flow labeling on the unit $2$-sphere `Sphere2`. -/
def IsSphereNowhereZeroKFlow (k : ℕ) (q : Sphere2 → ℤ) : Prop :=
  IsSphereNowhereZeroKFlowOn Set.univ k q

theorem isSphereNowhereZeroKFlow_def (k : ℕ) (q : Sphere2 → ℤ) :
    IsSphereNowhereZeroKFlow k q ↔ IsSphereNowhereZeroKFlowOn Set.univ k q := by
  rfl

@[simp, grind =]
theorem isSphereNowhereZeroKFlow_iff (k : ℕ) (q : Sphere2 → ℤ) :
    IsSphereNowhereZeroKFlow k q ↔
      (∀ p : Sphere2, q p ≠ 0 ∧ |q p| < (k : ℤ)) ∧
        (∀ p : Sphere2, q (-p) + q p = 0) ∧
        (∀ a b c : Sphere2, IsEquidistantGreatCircleTriple a b c → q a + q b + q c = 0) := by
  simp [IsSphereNowhereZeroKFlow, IsSphereNowhereZeroKFlowOn]

/-- Restriction monotonicity of `IsSphereNowhereZeroKFlowOn` along subsets `T ⊆ S`. -/
theorem IsSphereNowhereZeroKFlowOn.mono_set {S T : Set Sphere2} (hST : T ⊆ S) {k : ℕ}
    {q : Sphere2 → ℤ} (hq : IsSphereNowhereZeroKFlowOn S k q) :
    IsSphereNowhereZeroKFlowOn T k q :=
  ⟨fun p hp ↦ hq.1 p (hST hp),
    fun p hp hnp ↦ hq.2.1 p (hST hp) (hST hnp),
    fun a ha b hb c hc htr ↦ hq.2.2 a (hST ha) b (hST hb) c (hST hc) htr⟩

/-- Restriction of a global `IsSphereNowhereZeroKFlow` to any subset `S ⊆ Sphere2`. -/
theorem IsSphereNowhereZeroKFlow.on_subset {k : ℕ} {q : Sphere2 → ℤ}
    (hq : IsSphereNowhereZeroKFlow k q) (S : Set Sphere2) :
    IsSphereNowhereZeroKFlowOn S k q :=
  hq.mono_set (Set.subset_univ S)

/-- Bound monotonicity of `IsSphereNowhereZeroKFlowOn` in `k ≤ l`. -/
theorem IsSphereNowhereZeroKFlowOn.mono_k {S : Set Sphere2} {k l : ℕ} (hkl : k ≤ l)
    {q : Sphere2 → ℤ} (hq : IsSphereNowhereZeroKFlowOn S k q) :
    IsSphereNowhereZeroKFlowOn S l q :=
  ⟨fun p hp ↦ ⟨(hq.1 p hp).1, lt_of_lt_of_le (hq.1 p hp).2 (Int.ofNat_le.mpr hkl)⟩,
    hq.2.1, hq.2.2⟩

/-! ### 3. Jain's Second Conjecture and the Conditional Implication to Tutte's 5-Flow Conjecture -/

/-- **Jain's Second Unit Vector Flows Conjecture** ($S^2$ nowhere-zero $5$-flow conjecture): there
exists a map $q : S^2 \to \{-4, -3, -2, -1, 1, 2, 3, 4\}$ whose values on antipodal pairs sum to
zero and whose values on equidistant great-circle triples sum to zero. -/
def JainSphereNZ5FlowConjecture : Prop :=
  ∃ q : Sphere2 → ℤ, IsSphereNowhereZeroKFlow 5 q

theorem jainSphereNZ5FlowConjecture_def :
    JainSphereNZ5FlowConjecture = (∃ q : Sphere2 → ℤ, IsSphereNowhereZeroKFlow 5 q) := by
  rfl

@[simp, grind =]
theorem jainSphereNZ5FlowConjecture_iff :
    JainSphereNZ5FlowConjecture ↔ ∃ q : Sphere2 → ℤ, IsSphereNowhereZeroKFlow 5 q :=
  Iff.rfl

private lemma loopless_of_cubic_bridgeless {α β : Type*} (G : Graph α β) [Finite E(G)]
    (hcubic : ∀ v ∈ V(G), G.degree v = 3) (hbr : ∀ e, ¬ G.IsBridge e) : G.Loopless := by
  classical
  refine ⟨fun ℓ x hloop ↦ ?_⟩
  have hx : x ∈ V(G) := hloop.left_mem
  have hdeg : G.degree x = 3 := hcubic x hx
  have hfinI : (G.incidenceSet x).Finite := G.finite_incidenceSet x
  have hdeg_split : (G.incidenceSet x).ncard + (G.loopSet x).ncard = 3 := by
    rw [← G.degree_eq_ncard_add_ncard hfinI, hdeg]
  have hsub : G.loopSet x ⊆ G.incidenceSet x := G.loopSet_subset_incidenceSet x
  have hleI : (G.loopSet x).ncard ≤ (G.incidenceSet x).ncard := Set.ncard_le_ncard hsub hfinI
  have hposL : 1 ≤ (G.loopSet x).ncard := by
    have hne : (G.loopSet x).Nonempty := ⟨ℓ, hloop⟩
    exact (Set.ncard_pos (G.finite_loopSet x)).mpr hne
  have hcut_eq : G.edgeCut ({x} : Set α) = G.incidenceSet x \ G.loopSet x := by
    ext e
    simp only [Graph.mem_edgeCut_iff, Set.mem_singleton_iff, Set.mem_sdiff, Graph.mem_incidenceSet,
      Graph.mem_loopSet]
    constructor
    · rintro ⟨u, v, huv, rfl, hvx⟩
      refine ⟨huv.inc_left, fun hl ↦ hvx ?_⟩
      rcases huv.eq_and_eq_or_eq_and_eq hl with ⟨_, hv⟩ | ⟨_, hv⟩ <;> exact hv
    · rintro ⟨⟨y, hxy⟩, hnl⟩
      exact ⟨x, y, hxy, rfl, fun hyx ↦ hnl (hyx ▸ hxy)⟩
  have hncard_cut : (G.edgeCut ({x} : Set α)).ncard = 1 := by
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub hfinI
    rw [← hcut_eq] at hadd
    omega
  obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp hncard_cut
  exact hbr e (Graph.isEdgeCut_iff.mpr ⟨{x}, he_eq⟩)

private noncomputable def outwardSphereVec {α β : Type*} {G : Graph α β} (o : G.Orientation)
    (f : E(G) → Sphere2) (v : V(G)) (e : E(G)) : Sphere2 := by
  classical
  exact if o.tail e = v then f e else -f e

private lemma coe_outwardSphereVec_eq_outwardVal {α β : Type*} {G : Graph α β} [G.Loopless]
    (o : G.Orientation) (f : E(G) → Sphere2) {v : V(G)} {e : E(G)} (hinc : G.Inc e.1 v.1) :
    (outwardSphereVec o f v e : EuclideanSpace ℝ (Fin 3)) =
      o.outwardVal (fun d ↦ (f d : EuclideanSpace ℝ (Fin 3))) v e := by
  classical
  have hne : o.tail e ≠ o.head e := fun h ↦
    G.not_isLoopAt e.1 (o.tail e).1 ((o.tail_eq_head_iff_isLoopAt e).mp h)
  rcases hinc.eq_or_eq_of_isLink (o.isLink e) with h | h
  · have ht : o.tail e = v := Subtype.ext h.symm
    have hh : o.head e ≠ v := fun hh ↦ hne (ht.trans hh.symm)
    simp [outwardSphereVec, o.outwardVal_eq_of_tail _ ht hh, ht]
  · have hh : o.head e = v := Subtype.ext h.symm
    have ht : o.tail e ≠ v := fun ht ↦ hne (ht.trans hh.symm)
    simp [outwardSphereVec, o.outwardVal_eq_of_head _ ht hh, ht]

private lemma map_outwardSphereVec_eq_outwardVal {α β : Type*} {G : Graph α β} [G.Loopless]
    (o : G.Orientation) (f : E(G) → Sphere2) {q : Sphere2 → ℤ}
    (hq_anti : ∀ p : Sphere2, q (-p) + q p = 0) {v : V(G)} {e : E(G)} (hinc : G.Inc e.1 v.1) :
    q (outwardSphereVec o f v e) = o.outwardVal (fun d ↦ q (f d)) v e := by
  classical
  have hne : o.tail e ≠ o.head e := fun h ↦
    G.not_isLoopAt e.1 (o.tail e).1 ((o.tail_eq_head_iff_isLoopAt e).mp h)
  rcases hinc.eq_or_eq_of_isLink (o.isLink e) with h | h
  · have ht : o.tail e = v := Subtype.ext h.symm
    have hh : o.head e ≠ v := fun hh ↦ hne (ht.trans hh.symm)
    simp [outwardSphereVec, o.outwardVal_eq_of_tail _ ht hh, ht]
  · have hh : o.head e = v := Subtype.ext h.symm
    have ht : o.tail e ≠ v := fun ht ↦ hne (ht.trans hh.symm)
    simp only [outwardSphereVec, o.outwardVal_eq_of_head _ ht hh, ite_eq_right_iff.mpr
      (fun hc ↦ absurd hc ht)]
    linarith [hq_anti (f e)]

/-- **Jain's Conjectures Imply Tutte's Cubic $5$-Flow Conjecture**: if every finite bridgeless
multigraph admits a unit-sphere flow (`Graph.JainUnitVectorFlowConjecture`) and $S^2$ admits a
nowhere-zero $5$-flow labeling (`JainSphereNZ5FlowConjecture`), then every finite bridgeless cubic
multigraph admits a nowhere-zero integer $5$-flow (`Graph.TutteCubicFiveFlowConjecture`). -/
theorem tutteCubicFiveFlowConjecture_of_jain (h1 : Graph.JainUnitVectorFlowConjecture)
    (h2 : JainSphereNZ5FlowConjecture) : Graph.TutteCubicFiveFlowConjecture := by
  rw [Graph.tutteCubicFiveFlowConjecture_iff]
  intro α β G _ _ hcubic hbr
  have _ : G.Loopless := loopless_of_cubic_bridgeless G hcubic hbr
  obtain ⟨o, f, hflow⟩ := h1.exists_sphere_flow G hbr
  obtain ⟨q, hq⟩ := h2
  rw [isSphereNowhereZeroKFlow_iff] at hq
  rcases hq with ⟨hq_nz, hq_anti, hq_tri⟩
  let _ := Fintype.ofFinite E(G)
  classical
  refine ⟨o, fun e ↦ q (f e), (o.isIntKFlow_def 5 _).mpr
    ⟨(o.isNowhereZeroFlow_def _).mpr ⟨?_, fun e ↦ (hq_nz (f e)).1⟩, fun e ↦ (hq_nz (f e)).2⟩⟩
  rw [o.isFlow_iff_sum_outwardVal_inc_eq_zero]
  intro v
  have hv_sum := (o.isFlow_iff_sum_outwardVal_inc_eq_zero _).mp hflow v
  let incSet : Finset E(G) := Finset.univ.filter (fun e : E(G) ↦ G.Inc e.1 v.1)
  have hinc_eq : incSet = G.incidentEdges {v} := by
    ext e; simp [incSet, Graph.mem_incidentEdges]
  have hcard3 : incSet.card = 3 := by
    rw [hinc_eq, G.card_incidentEdges_singleton v, ← G.degree_eq_incidenceCount, hcubic v.1 v.2]
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hcard3
  have he₁_mem : e₁ ∈ incSet := by rw [hset]; simp
  have he₂_mem : e₂ ∈ incSet := by rw [hset]; simp
  have he₃_mem : e₃ ∈ incSet := by rw [hset]; simp
  have he₁ : G.Inc e₁.1 v.1 := (Finset.mem_filter.mp he₁_mem).2
  have he₂ : G.Inc e₂.1 v.1 := (Finset.mem_filter.mp he₂_mem).2
  have he₃ : G.Inc e₃.1 v.1 := (Finset.mem_filter.mp he₃_mem).2
  change ∑ e ∈ incSet, o.outwardVal (fun d ↦ q (f d)) v e = 0
  change ∑ e ∈ incSet, o.outwardVal (fun d ↦ (f d : EuclideanSpace ℝ (Fin 3))) v e = 0 at hv_sum
  rw [hset, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton] at hv_sum ⊢
  rw [← coe_outwardSphereVec_eq_outwardVal o f he₁,
    ← coe_outwardSphereVec_eq_outwardVal o f he₂,
    ← coe_outwardSphereVec_eq_outwardVal o f he₃, ← add_assoc] at hv_sum
  have htr : IsEquidistantGreatCircleTriple (outwardSphereVec o f v e₁)
      (outwardSphereVec o f v e₂) (outwardSphereVec o f v e₃) :=
    (isEquidistantGreatCircleTriple_iff_sum_eq_zero _ _ _).mpr hv_sum
  rw [← map_outwardSphereVec_eq_outwardVal o f hq_anti he₁,
    ← map_outwardSphereVec_eq_outwardVal o f hq_anti he₂,
    ← map_outwardSphereVec_eq_outwardVal o f hq_anti he₃, ← add_assoc]
  exact hq_tri _ _ _ htr

/-- Universe-polymorphic specialization of `tutteCubicFiveFlowConjecture_of_jain` to finite
bridgeless $3$-regular simple graphs `SimpleGraph V` via `Graph.ofSimpleGraph`. -/
theorem exists_simpleGraph_intFiveFlow_of_jain {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 : Graph.JainUnitVectorFlowConjecture) (h2 : JainSphereNZ5FlowConjecture)
    (hreg : G.IsRegularOfDegree 3) (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ (o : (Graph.ofSimpleGraph G).Orientation) (F : E(Graph.ofSimpleGraph G) → ℤ),
      o.IsIntKFlow 5 F := by
  classical
  apply (tutteCubicFiveFlowConjecture_of_jain h1 h2).exists_isIntKFlow (Graph.ofSimpleGraph G)
  · intro v _
    rw [Graph.degree_ofSimpleGraph G v]
    exact hreg v
  · intro e hbrG
    obtain ⟨S, hS⟩ := Graph.isEdgeCut_iff.mp hbrG
    have heE : e ∈ G.edgeSet := by
      have hmem : e ∈ (Graph.ofSimpleGraph G).edgeCut S := hS ▸ Set.mem_singleton e
      exact (Graph.ofSimpleGraph G).edgeCut_subset_edgeSet hmem
    apply hbr e heE
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.isBridge_iff]
      rintro ⟨p⟩
      have hmem_cut : s(u, v) ∈ (Graph.ofSimpleGraph G).edgeCut S := hS ▸ Set.mem_singleton _
      rw [SimpleGraph.mem_edgeCut_ofSimpleGraph_iff_crosses heE, Sym2.crosses_mk_iff] at hmem_cut
      have walk_cross : ∀ {x y : V} (q : (G.deleteEdges {s(u, v)}).Walk x y),
          x ∈ S → y ∈ S := by
        intro x y q hxS
        induction q with
        | nil => exact hxS
        | @cons a b c hab q' ih =>
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
          have hbS : b ∈ S := by
            by_contra hbS
            have habE : s(a, b) ∈ G.edgeSet := hab.1
            have hab_cut : s(a, b) ∈ (Graph.ofSimpleGraph G).edgeCut S := by
              rw [SimpleGraph.mem_edgeCut_ofSimpleGraph_iff_crosses habE, Sym2.crosses_mk_iff]
              exact Or.inl ⟨hxS, hbS⟩
            rw [hS, Set.mem_singleton_iff] at hab_cut
            exact hab.2 hab_cut
          exact ih hbS
      rcases hmem_cut with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
      · exact hvS (walk_cross p huS)
      · exact huS (walk_cross p.reverse hvS)

end Papers.arxiv_2603_23328
