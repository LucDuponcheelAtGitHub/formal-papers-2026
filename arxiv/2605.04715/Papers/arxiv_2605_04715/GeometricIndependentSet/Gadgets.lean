module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Ksenia
   Pereverdieva, André Deutz, "On the Complexity of Minimum Riesz s-Energy Subset Selection in
   Euclidean and Ultrametric Spaces", arXiv:2605.04715, https://arxiv.org/abs/2605.04715.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
public import CslibFrontier.Computability.Complexity.Problems.PlanarThreeSATThree
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Foundations.Geometry.Orthogonal.Subdivision
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Geometry.Orthogonal.Subdivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.EncLen

/-!
# Planar Geometric Independent Set: Language, Unit-Disk Gadgets, and Polynomial-Time Compiler

Defines the planar **Geometric Independent Set** decision language (`GeometricIndependentSet`) over
binary-encoded rational planar point coordinates and positive rational minimum-distance threshold
`δ`, proves its membership in `NP` (`geometricIndependentSet_mem_NP`), constructs the
grid-scale-`18` (`δ = 4`, `δ² = 16`) unit-disk variable, wire, and clause gadgets together with the
total reduction `threeSATToGeometricIndependentSet` from `Cslib.Complexity.ThreeSAT` via
`Cslib.Complexity.toDrawnPlanarThreeSAT`, establishes their local distance tables and bounding-box
separation lemmas, and proves polynomial-time computability on a multi-tape Turing machine
(`computableInPolyTime_threeSATToGIS`).
-/

public section

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Orthogonal Turing.MultiTapeTM

namespace Papers.arxiv_2605_04715

/-! ### Problem definition and NP membership -/

/-- A rational point `(x, y) ∈ ℚ²` in the Euclidean plane. -/
public abbrev RatPoint2 : Type := ℚ × ℚ

/-- Binary encoding of rational planar points as framed pairs of binary rationals. -/
public abbrev encRatPoint2 : RatPoint2 ↪ List Bool :=
  encPair encRat encRat

/-- Exact squared Euclidean distance `(p.1 - q.1)² + (p.2 - q.2)²` on `ℚ²`. -/
def ratDistSq2 (p q : RatPoint2) : ℚ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Coordinate expansion of `ratDistSq2`. -/
theorem ratDistSq2_eq (p q : RatPoint2) :
    ratDistSq2 p q = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  rfl

/-- An instance `(P, δ, k)` of planar **Geometric Independent Set**
(`Emmerich2026RieszEuclideanAndUltrametric.tex:314-316, 442-444`). -/
@[ext]
structure GeometricIndependentSetInstance where
  /-- Finite candidate point list in `ℚ²` encoded in binary. -/
  points : List RatPoint2
  /-- Positive rational minimum pairwise Euclidean distance threshold `δ`. -/
  delta : ℚ
  /-- Target subset cardinality `k`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `GeometricIndependentSetInstance`. -/
enc_structure encGeometricIndependentSetInstance : GeometricIndependentSetInstance where
  points : (encList encRatPoint2),
  delta : encRat,
  k : encNat

attribute [local fun_prop] encGeometricIndependentSetInstance_points_polyTime
  encGeometricIndependentSetInstance_delta_polyTime
  encGeometricIndependentSetInstance_k_polyTime
  encGeometricIndependentSetInstance_mk_polyTime

/-- The planar **Geometric Independent Set** language: instances `(P, δ, k)` with `δ > 0`
admitting a `k`-element subset `S ⊆ P` whose distinct points satisfy `‖p - q‖₂ ≥ δ`
(equivalently `δ² ≤ (p.1 - q.1)² + (p.2 - q.2)²`). -/
@[expose]
def GeometricIndependentSet : Set GeometricIndependentSetInstance :=
  {x | 0 < x.delta ∧
    ∃ S : Finset RatPoint2, (∀ p ∈ S, p ∈ x.points) ∧ S.card = x.k ∧
      (S : Set RatPoint2).Pairwise fun p q ↦ x.delta ^ 2 ≤ ratDistSq2 p q}

/-- Polynomial-time certificate verifier for `GeometricIndependentSet`. -/
private def gisVerifier : GeometricIndependentSetInstance × List Bool → Bool :=
  subsetVerifier (fun x ↦ x.points) fun (x, vs) ↦
    decide (0 < x.delta) && decide (vs.length = x.k) &&
      vs.all fun p ↦ vs.all fun q ↦
        (decide (p.1 = q.1) && decide (p.2 = q.2)) ||
          decide (x.delta * x.delta ≤ (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2))

/-- Planar **Geometric Independent Set** belongs to `NP`. -/
theorem geometricIndependentSet_mem_NP :
    GeometricIndependentSet ∈ NP encGeometricIndependentSetInstance := by
  have hpoly : ComputableInPolyTime gisVerifier
      (encPair encGeometricIndependentSetInstance encBits) encBool := by
    refine computableInPolyTime_subsetVerifier (encγ := encRatPoint2) (by fun_prop) ?_
    refine ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (by fun_prop)
        (((ComputableInPolyTime.length_list_binary encRatPoint2).comp
          (ComputableInPolyTime.snd _ _)).decide_eq' (by fun_prop))) ?_
    apply ComputableInPolyTime.allWithInput (ComputableInPolyTime.snd _ _)
    apply ComputableInPolyTime.allWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    fun_prop
  have hset : GeometricIndependentSet =
      {x : GeometricIndependentSetInstance |
        ∃ S : Finset RatPoint2, (∀ p ∈ S, p ∈ x.points) ∧
          (0 < x.delta ∧ S.card = x.k ∧
            (S : Set RatPoint2).Pairwise fun p q ↦ x.delta ^ 2 ≤ ratDistSq2 p q)} := by
    ext x
    simp only [GeometricIndependentSet, Set.mem_ofPred]
    exact ⟨fun ⟨hδ, S, hS, hc, hp⟩ ↦ ⟨S, hS, hδ, hc, hp⟩,
      fun ⟨S, hS, hδ, hc, hp⟩ ↦ ⟨hδ, S, hS, hc, hp⟩⟩
  refine ⟨Polynomial.X, gisVerifier, hpoly, ?_⟩
  rw [hset]
  refine isVerifier_subsetVerifier
    (fun x ↦ by
      have := length_le_length_encList encRatPoint2 x.points
      enc_len [encGeometricIndependentSetInstance_apply, Polynomial.eval_X])
    fun x vs hnd _ ↦ ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.toFinset_card_of_nodup hnd, List.coe_toFinset, ← Prod.ext_iff, ratDistSq2, sq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h p hp q hq hpq ↦ (h p hp q hq).resolve_left hpq,
      fun h p hp q hq ↦ if hpq : p = q then Or.inl hpq else Or.inr (h hp hq hpq)⟩

/-! ### Integer unit-disk gadget geometry at grid scale `18` and threshold `δ = 4` -/

namespace GISGadget

/-- Squared Euclidean distance on integer grid points `ℤ × ℤ`. -/
@[expose]
def intDistSq (p q : Point) : ℤ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Inclusion of integer lattice points `ℤ × ℤ` into `ℚ × ℚ`. -/
@[expose]
def intToRatPoint (p : Point) : RatPoint2 :=
  ((p.1 : ℚ), (p.2 : ℚ))

/-- `intToRatPoint` is injective. -/
theorem intToRatPoint_injective : Function.Injective intToRatPoint :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Int.cast_injective (Prod.mk.inj h).1)
    (Int.cast_injective (Prod.mk.inj h).2)

/-- Threshold comparison `4² ≤ ratDistSq2` reduces to `16 ≤ intDistSq` on integer points. -/
theorem sixteen_le_ratDistSq2_iff (p q : Point) :
    (4 : ℚ) ^ 2 ≤ ratDistSq2 (intToRatPoint p) (intToRatPoint q) ↔ 16 ≤ intDistSq p q := by
  have hcast : ratDistSq2 (intToRatPoint p) (intToRatPoint q) = (intDistSq p q : ℚ) := by
    simp only [ratDistSq2_eq, intToRatPoint, intDistSq]
    push_cast
    ring
  rw [hcast, show (4 : ℚ) ^ 2 = ((16 : ℤ) : ℚ) by norm_num]
  exact Int.cast_le

/-- Lattice rotation mapping `(1, 0)` to a cardinal unit vector `u` (Gaussian integer product). -/
@[expose]
def orient (u p : Point) : Point :=
  (u.1 * p.1 - u.2 * p.2, u.2 * p.1 + u.1 * p.2)

/-- Grid center `18 • g` displaced by `orient u p`. -/
@[expose]
def placed (g u p : Point) : Point :=
  (18 * g.1 + (orient u p).1, 18 * g.2 + (orient u p).2)

/-- Symmetry of `intDistSq`. -/
theorem intDistSq_symm (p q : Point) : intDistSq p q = intDistSq q p := by
  simp only [intDistSq]
  ring

/-- `placed g u` preserves `intDistSq` for every cardinal unit vector `u`. -/
theorem intDistSq_placed_same {u : Point} (hu : UnitVector u) (g p q : Point) :
    intDistSq (placed g u p) (placed g u q) = intDistSq p q := by
  rcases hu with rfl | rfl | rfl | rfl <;> simp only [placed, orient, intDistSq] <;> ring

/-- `placed g u` is injective for every cardinal unit vector `u`. -/
theorem placed_injective {u : Point} (hu : UnitVector u) (g : Point) :
    Function.Injective (placed g u) := by
  intro p q h
  have hd : intDistSq p q = 0 := by
    rw [← intDistSq_placed_same hu g p q, h, intDistSq]
    ring
  simp only [intDistSq] at hd
  have h1 : p.1 - q.1 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have h2 : p.2 - q.2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  exact Prod.ext (by omega) (by omega)

/-- Any Manhattan step of length `1` has cardinal unit displacement. -/
theorem unitVector_sub_of_length_one {a b : Point} (h : Orthogonal.length a b = 1) :
    UnitVector (b.1 - a.1, b.2 - a.2) := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  simp only [Orthogonal.length, UnitVector, Prod.mk.injEq] at h ⊢
  omega

/-- Negation preserves cardinal unit vectors. -/
theorem unitVector_neg {u : Point} (hu : UnitVector u) : UnitVector (-u.1, -u.2) := by
  rcases hu with rfl | rfl | rfl | rfl <;> simp only [UnitVector, Prod.mk.injEq] <;> norm_num

/-- Local half-edge bounding box: `1 ≤ p.1 ≤ 9` and `-5 ≤ p.2 ≤ 5`. -/
@[expose]
def inHalfBox (p : Point) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ 9 ∧ -5 ≤ p.2 ∧ p.2 ≤ 5

/-- Universal geometric separation between non-matching half-edge boxes on the `18`-dilated grid:
if `g₁ ≠ g₂` and `(g₂, u₂)` is not the opposite half `(g₁ + u₁, -u₁)` of `(g₁, u₁)`, then every
point in half-edge `(g₁, u₁)` has squared distance at least `16` from every point in `(g₂, u₂)`. -/
theorem sixteen_le_intDistSq_halfBox {g₁ g₂ u₁ u₂ p₁ p₂ : Point}
    (hu₁ : UnitVector u₁) (hu₂ : UnitVector u₂)
    (hp₁ : inHalfBox p₁) (hp₂ : inHalfBox p₂)
    (hg : g₁ ≠ g₂)
    (hopp : ¬(g₂ = (g₁.1 + u₁.1, g₁.2 + u₁.2) ∧ u₂ = (-u₁.1, -u₁.2))) :
    16 ≤ intDistSq (placed g₁ u₁ p₁) (placed g₂ u₂ p₂) := by
  have hcoord : ∀ {a b : ℤ}, 4 ≤ a - b ∨ 4 ≤ b - a → 16 ≤ (a - b) ^ 2 := by
    intro a b h
    rcases h with h | h <;> nlinarith
  suffices h :
      4 ≤ (placed g₁ u₁ p₁).1 - (placed g₂ u₂ p₂).1 ∨
      4 ≤ (placed g₂ u₂ p₂).1 - (placed g₁ u₁ p₁).1 ∨
      4 ≤ (placed g₁ u₁ p₁).2 - (placed g₂ u₂ p₂).2 ∨
      4 ≤ (placed g₂ u₂ p₂).2 - (placed g₁ u₁ p₁).2 by
    simp only [intDistSq]
    rcases h with h | h | h | h
    · linarith [hcoord (Or.inl h), sq_nonneg ((placed g₁ u₁ p₁).2 - (placed g₂ u₂ p₂).2)]
    · linarith [hcoord (Or.inr h), sq_nonneg ((placed g₁ u₁ p₁).2 - (placed g₂ u₂ p₂).2)]
    · linarith [hcoord (Or.inl h), sq_nonneg ((placed g₁ u₁ p₁).1 - (placed g₂ u₂ p₂).1)]
    · linarith [hcoord (Or.inr h), sq_nonneg ((placed g₁ u₁ p₁).1 - (placed g₂ u₂ p₂).1)]
  rcases g₁ with ⟨x₁, y₁⟩
  rcases g₂ with ⟨x₂, y₂⟩
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  simp only [inHalfBox, ne_eq, Prod.mk.injEq] at hp₁ hp₂ hg
  rcases hu₁ with rfl | rfl | rfl | rfl <;>
    rcases hu₂ with rfl | rfl | rfl | rfl <;>
    simp only [placed, orient, Prod.mk.injEq, add_zero, neg_zero, neg_neg, and_true] at hopp ⊢ <;>
    omega

/-- Universal separation between a half-edge box at `g₁` and a local `[-4, 4]²` vertex box at any
distinct grid point `g₂ ≠ g₁` (covers both variable 8-cycles and route corner points `(0, 0)`). -/
theorem sixteen_le_intDistSq_halfBox_vertexBox {g₁ g₂ u₁ p₁ q : Point}
    (hu₁ : UnitVector u₁) (hp₁ : inHalfBox p₁)
    (hq : -4 ≤ q.1 ∧ q.1 ≤ 4 ∧ -4 ≤ q.2 ∧ q.2 ≤ 4) (hg : g₁ ≠ g₂) :
    16 ≤ intDistSq (placed g₁ u₁ p₁) (18 * g₂.1 + q.1, 18 * g₂.2 + q.2) := by
  have hcoord : ∀ {a b : ℤ}, 4 ≤ a - b ∨ 4 ≤ b - a → 16 ≤ (a - b) ^ 2 := by
    intro a b h
    rcases h with h | h <;> nlinarith
  suffices h :
      (4 ≤ (placed g₁ u₁ p₁).1 - (18 * g₂.1 + q.1) ∨
        4 ≤ (18 * g₂.1 + q.1) - (placed g₁ u₁ p₁).1) ∨
      (4 ≤ (placed g₁ u₁ p₁).2 - (18 * g₂.2 + q.2) ∨
        4 ≤ (18 * g₂.2 + q.2) - (placed g₁ u₁ p₁).2) by
    simp only [intDistSq]
    rcases h with h | h
    · linarith [hcoord h, sq_nonneg ((placed g₁ u₁ p₁).2 - (18 * g₂.2 + q.2))]
    · linarith [hcoord h, sq_nonneg ((placed g₁ u₁ p₁).1 - (18 * g₂.1 + q.1))]
  rcases g₁ with ⟨x₁, y₁⟩
  rcases g₂ with ⟨x₂, y₂⟩
  rcases p₁ with ⟨a₁, b₁⟩
  rcases q with ⟨qx, qy⟩
  simp only [inHalfBox, ne_eq, Prod.mk.injEq] at hp₁ hq hg
  rcases hu₁ with rfl | rfl | rfl | rfl <;> simp only [placed, orient] <;> omega

/-- Universal separation between `[-4, 4]²` vertex boxes at distinct grid points `g₁ ≠ g₂`. -/
theorem sixteen_le_intDistSq_vertexBoxes {g₁ g₂ q₁ q₂ : Point}
    (hq₁ : -4 ≤ q₁.1 ∧ q₁.1 ≤ 4 ∧ -4 ≤ q₁.2 ∧ q₁.2 ≤ 4)
    (hq₂ : -4 ≤ q₂.1 ∧ q₂.1 ≤ 4 ∧ -4 ≤ q₂.2 ∧ q₂.2 ≤ 4) (hg : g₁ ≠ g₂) :
    16 ≤ intDistSq (18 * g₁.1 + q₁.1, 18 * g₁.2 + q₁.2)
      (18 * g₂.1 + q₂.1, 18 * g₂.2 + q₂.2) := by
  have hcoord : ∀ {a b : ℤ}, 10 ≤ a - b ∨ 10 ≤ b - a → 100 ≤ (a - b) ^ 2 := by
    intro a b h
    rcases h with h | h <;> nlinarith
  rcases g₁ with ⟨x₁, y₁⟩
  rcases g₂ with ⟨x₂, y₂⟩
  simp only [ne_eq, Prod.mk.injEq] at hg
  simp only [intDistSq]
  by_cases hx : x₁ = x₂
  · have hy : 10 ≤ (18 * y₁ + q₁.2) - (18 * y₂ + q₂.2) ∨
        10 ≤ (18 * y₂ + q₂.2) - (18 * y₁ + q₁.2) := by omega
    linarith [hcoord hy, sq_nonneg ((18 * x₁ + q₁.1) - (18 * x₂ + q₂.1))]
  · have hx' : 10 ≤ (18 * x₁ + q₁.1) - (18 * x₂ + q₂.1) ∨
        10 ≤ (18 * x₂ + q₂.1) - (18 * x₁ + q₁.1) := by omega
    linarith [hcoord hx', sq_nonneg ((18 * y₁ + q₁.2) - (18 * y₂ + q₂.2))]

/-- Local offsets of the 8-cycle variable gadget `C_8`. -/
@[expose]
def varRingOffsets : List Point :=
  [(4, 0), (3, 3), (0, 4), (-3, 3), (-4, 0), (-3, -3), (0, -4), (3, -3)]

/-- Variable gadget points around grid position `pv`. -/
@[expose]
def varRingPoints (pv : Point) : List Point :=
  varRingOffsets.map fun q ↦ (18 * pv.1 + q.1, 18 * pv.2 + q.2)

/-- Index `0, 1, 2, 3` of a cardinal unit vector in CCW order `E, N, W, S`. -/
@[expose]
def dirIndex (u : Point) : ℕ :=
  if u = (1, 0) then 0 else if u = (0, 1) then 1 else if u = (-1, 0) then 2 else 3

/-- Index in `0..7` of the unique `C_8` ring vertex adjacent to a wire leaving in direction `u`
with literal polarity `pos` (`2 * dirIndex u` for positive, `2 * dirIndex u + 1` for negative). -/
@[expose]
def varPortIndex (pos : Bool) (u : Point) : ℕ :=
  if pos then 2 * dirIndex u else 2 * dirIndex u + 1

/-- Local offsets of a variable-side wire start stub (length `2` if `pos`, `4` if `!pos`). -/
@[expose]
def startStubOffsets (pos : Bool) : List Point :=
  if pos then [(7, 0), (9, 0)] else [(5, 5), (8, 4), (8, 2), (9, 0)]

/-- Placed points of a variable-side start stub on the first unit step `(g₀, g₁)`. -/
@[expose]
def startStubPoints (pos : Bool) (g₀ g₁ : Point) : List Point :=
  let u : Point := (g₁.1 - g₀.1, g₁.2 - g₀.2)
  (startStubOffsets pos).map (placed g₀ u)

/-- The 6 transit points connecting the midpoint of unit step `(a, b)` through corner `b` to the
midpoint of the next unit step `(b, c)`. -/
@[expose]
def transitPoints (a b c : Point) : List Point :=
  let uIn : Point := (a.1 - b.1, a.2 - b.2)
  let uOut : Point := (c.1 - b.1, c.2 - b.2)
  [placed b uIn (6, 0), placed b uIn (3, 0), (18 * b.1, 18 * b.2),
   placed b uOut (3, 0), placed b uOut (6, 0), placed b uOut (9, 0)]

/-- The 2 clause-side wire end points on the final unit step `(a, pc)`. -/
@[expose]
def endStubPoints (a pc : Point) : List Point :=
  let uCl : Point := (a.1 - pc.1, a.2 - pc.2)
  [placed pc uCl (6, 0), placed pc uCl (4, 0)]

/-- The clause-clique point `18 • pc + u_cl` of a final unit step `(a, pc)`. -/
@[expose]
def clausePointOfStep (a pc : Point) : Point :=
  placed pc (a.1 - pc.1, a.2 - pc.2) (1, 0)

/-- Full even-length wire chain of a subdivided unit route `sub = [h_0, h_1, …, h_L]` (`L ≥ 1`)
with literal polarity `pos`. -/
@[expose]
def wireChain (pos : Bool) (sub : Route) : List Point :=
  let steps := sub.consecutivePairs
  match steps.head?, steps.getLast? with
  | some first, some last =>
      startStubPoints pos first.1 first.2 ++
        (steps.consecutivePairs.flatMap fun p ↦ transitPoints p.1.1 p.1.2 p.2.2) ++
        endStubPoints last.1 last.2
  | _, _ => []

/-- Clause point of a subdivided unit route `sub = [h_0, …, h_L]` (`L ≥ 1`). -/
@[expose]
def wireClausePoint (sub : Route) : List Point :=
  match sub.consecutivePairs.getLast? with
  | some last => [clausePointOfStep last.1 last.2]
  | none => []

/-- Half-length `k_i` of `wireChain pos sub` (so `(wireChain pos sub).length = 2 * k_i`). -/
@[expose]
def wireHalfLen (pos : Bool) (sub : Route) : ℕ :=
  let L := sub.consecutivePairs.length
  if L = 0 then 0 else (if pos then 1 else 2) + 3 * (L - 1) + 1

/-- Exact even-length identity `(wireChain pos sub).length = 2 * wireHalfLen pos sub`. -/
theorem wireChain_length (pos : Bool) (sub : Route) :
    (wireChain pos sub).length = 2 * wireHalfLen pos sub := by
  unfold wireChain wireHalfLen
  rcases hs : sub.consecutivePairs with _ | ⟨first, rest⟩
  · rfl
  · obtain ⟨last, hlast_eq⟩ : ∃ last, (first :: rest).getLast? = some last :=
      ⟨(first :: rest).getLast (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
    have htr : ((first :: rest).consecutivePairs.flatMap
        fun p ↦ transitPoints p.1.1 p.1.2 p.2.2).length = 6 * rest.length := by
      have hcp : (first :: rest).consecutivePairs.length = rest.length := by
        simp only [List.consecutivePairs, List.tail_cons, List.length_zip, List.length_cons]
        omega
      have hmap : ∀ x ∈ (first :: rest).consecutivePairs,
          (transitPoints x.1.1 x.1.2 x.2.2).length = 6 := fun _ _ ↦ rfl
      rw [List.length_flatMap, List.map_congr_left hmap, List.map_const', List.sum_replicate,
        hcp, smul_eq_mul, Nat.mul_comm]
    cases pos <;>
      simp only [List.head?_cons, hlast_eq, List.length_append, htr, startStubPoints,
        startStubOffsets, endStubPoints, List.length_map, List.length_cons, List.length_nil,
        Nat.add_one_ne_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] <;>
      omega

/-! ### Finite local distance tables for the unit-disk gadgets -/

/-- Enumeration of the four cardinal unit vectors. -/
@[expose]
def unitVecList : List Point := [(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- `unitVecList` enumerates `UnitVector`. -/
theorem mem_unitVecList_iff {u : Point} : u ∈ unitVecList ↔ UnitVector u := by
  simp only [unitVecList, UnitVector, List.mem_cons, List.not_mem_nil, or_false]

/-- Every `varRingOffsets` point lies in `[-4, 4]²`. -/
theorem varRingOffsets_inBox {q : Point} (hq : q ∈ varRingOffsets) :
    -4 ≤ q.1 ∧ q.1 ≤ 4 ∧ -4 ≤ q.2 ∧ q.2 ≤ 4 := by
  have hdec : ∀ p ∈ varRingOffsets, -4 ≤ p.1 ∧ p.1 ≤ 4 ∧ -4 ≤ p.2 ∧ p.2 ≤ 4 := by decide
  exact hdec q hq

/-- `varRingOffsets` has length `8`. -/
@[simp]
theorem length_varRingOffsets : varRingOffsets.length = 8 := rfl

/-- `varRingPoints pv` has length `8`. -/
@[simp]
theorem length_varRingPoints (pv : Point) : (varRingPoints pv).length = 8 := rfl

/-- `varRingPoints pv` induces an exact 8-cycle under `intDistSq < 16`. -/
theorem varRing_adj_iff (pv : Point) {a b : ℕ} (ha : a < 8) (hb : b < 8) :
    intDistSq ((varRingPoints pv)[a]'(by rwa [length_varRingPoints]))
      ((varRingPoints pv)[b]'(by rwa [length_varRingPoints])) < 16 ↔
      a = b ∨ (a + 1) % 8 = b ∨ (b + 1) % 8 = a := by
  have hshift : ∀ i (hi : i < 8) j (hj : j < 8),
      intDistSq ((varRingPoints pv)[i]'(by rwa [length_varRingPoints]))
        ((varRingPoints pv)[j]'(by rwa [length_varRingPoints])) =
        intDistSq (varRingOffsets[i]'(by rwa [length_varRingOffsets]))
          (varRingOffsets[j]'(by rwa [length_varRingOffsets])) := by
    intro i hi j hj
    simp only [varRingPoints, List.getElem_map, intDistSq]
    ring
  rw [hshift a ha b hb]
  have hfin : ∀ (i j : Fin 8),
      intDistSq (varRingOffsets[i.1]'i.2) (varRingOffsets[j.1]'j.2) < 16 ↔
        i.1 = j.1 ∨ (i.1 + 1) % 8 = j.1 ∨ (j.1 + 1) % 8 = i.1 := by decide
  exact hfin ⟨a, ha⟩ ⟨b, hb⟩

/-- A start-stub point conflicts with a variable-ring vertex iff it is stub index `0` and the
matching `varPortIndex`. -/
theorem startStub_vs_varRing (pv : Point) {u : Point} (hu : UnitVector u) (pos : Bool)
    {k : ℕ} (hk : k < (startStubOffsets pos).length) {a : ℕ} (ha : a < 8) :
    intDistSq (placed pv u (startStubOffsets pos)[k])
      ((varRingPoints pv)[a]'(by rwa [length_varRingPoints])) < 16 ↔
      k = 0 ∧ a = varPortIndex pos u := by
  have hshift : intDistSq (placed pv u (startStubOffsets pos)[k])
      ((varRingPoints pv)[a]'(by rwa [length_varRingPoints])) =
      intDistSq (orient u (startStubOffsets pos)[k])
        (varRingOffsets[a]'(by rwa [length_varRingOffsets])) := by
    simp only [placed, varRingPoints, List.getElem_map, intDistSq]
    ring
  rw [hshift]
  have hu' : u ∈ unitVecList := mem_unitVecList_iff.mpr hu
  cases pos
  · exact (by decide : ∀ v ∈ unitVecList, ∀ (i : Fin 4) (j : Fin 8),
        intDistSq (orient v (startStubOffsets false)[i.1]) (varRingOffsets[j.1]'j.2) < 16 ↔
          i.1 = 0 ∧ j.1 = varPortIndex false v) u hu' ⟨k, hk⟩ ⟨a, ha⟩
  · exact (by decide : ∀ v ∈ unitVecList, ∀ (i : Fin 2) (j : Fin 8),
        intDistSq (orient v (startStubOffsets true)[i.1]) (varRingOffsets[j.1]'j.2) < 16 ↔
          i.1 = 0 ∧ j.1 = varPortIndex true v) u hu' ⟨k, hk⟩ ⟨a, ha⟩

/-- Start stubs leaving the same variable vertex along distinct directions never conflict. -/
theorem startStub_cross_dir (pv : Point) {u₁ u₂ : Point}
    (hu₁ : UnitVector u₁) (hu₂ : UnitVector u₂) (hne : u₁ ≠ u₂) (pos₁ pos₂ : Bool)
    {p₁ p₂ : Point} (hp₁ : p₁ ∈ startStubOffsets pos₁) (hp₂ : p₂ ∈ startStubOffsets pos₂) :
    16 ≤ intDistSq (placed pv u₁ p₁) (placed pv u₂ p₂) := by
  have hshift : intDistSq (placed pv u₁ p₁) (placed pv u₂ p₂) =
      intDistSq (orient u₁ p₁) (orient u₂ p₂) := by
    simp only [placed, intDistSq]; ring
  rw [hshift]
  have hdec : ∀ v₁ ∈ unitVecList, ∀ v₂ ∈ unitVecList, v₁ ≠ v₂ →
      ∀ b₁ b₂ : Bool, ∀ q₁ ∈ startStubOffsets b₁, ∀ q₂ ∈ startStubOffsets b₂,
        16 ≤ intDistSq (orient v₁ q₁) (orient v₂ q₂) := by decide
  exact hdec u₁ (mem_unitVecList_iff.mpr hu₁) u₂ (mem_unitVecList_iff.mpr hu₂) hne
    pos₁ pos₂ p₁ hp₁ p₂ hp₂

/-- Every `startStubOffsets pos` offset lies in `inHalfBox`. -/
theorem startStub_inHalfBox (pos : Bool) {p : Point} (hp : p ∈ startStubOffsets pos) :
    inHalfBox p := by
  have hdec : ∀ b : Bool, ∀ q ∈ startStubOffsets b,
      1 ≤ q.1 ∧ q.1 ≤ 9 ∧ -5 ≤ q.2 ∧ q.2 ≤ 5 := by decide
  exact hdec pos p hp

/-- Non-consecutive start-stub points lie at squared distance at least `16`. -/
theorem startStub_internal (g : Point) {u : Point} (hu : UnitVector u) (pos : Bool)
    {i j : ℕ} (hi : i < (startStubOffsets pos).length) (hj : j < (startStubOffsets pos).length)
    (hij : i + 1 < j) :
    16 ≤ intDistSq (placed g u (startStubOffsets pos)[i])
      (placed g u (startStubOffsets pos)[j]) := by
  rw [intDistSq_placed_same hu]
  cases pos
  · have hi' : i < 4 := hi; have hj' : j < 4 := hj
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
      first | omega | norm_num [startStubOffsets, intDistSq]
  · have hj' : j < 2 := hj
    omega

/-- Consecutive start-stub points satisfy `0 < intDistSq < 16`. -/
theorem startStub_adj (g : Point) {u : Point} (hu : UnitVector u) (pos : Bool)
    {i : ℕ} (hi : i + 1 < (startStubOffsets pos).length) :
    0 < intDistSq (placed g u (startStubOffsets pos)[i])
        (placed g u (startStubOffsets pos)[i + 1]) ∧
      intDistSq (placed g u (startStubOffsets pos)[i])
        (placed g u (startStubOffsets pos)[i + 1]) < 16 := by
  rw [intDistSq_placed_same hu]
  cases pos
  · have hi' : i + 1 < 4 := hi
    rcases i with _ | _ | _ | i <;> first | omega | norm_num [startStubOffsets, intDistSq]
  · have hi' : i + 1 < 2 := hi
    rcases i with _ | i <;> first | omega | norm_num [startStubOffsets, intDistSq]

/-- Interaction between a start stub on `(g, u)` and an axial point `(x, 0)` on the opposite half
`(g + u, -u)` for `x ∈ [6, 4, 3, 1]`. -/
theorem startStub_vs_oppHalf (g : Point) {u : Point} (hu : UnitVector u) (pos : Bool)
    {i : ℕ} (hi : i < (startStubOffsets pos).length) {x : ℤ} (hx : x ∈ ([6, 4, 3, 1] : List ℤ)) :
    intDistSq (placed g u (startStubOffsets pos)[i])
      (placed (g.1 + u.1, g.2 + u.2) (-u.1, -u.2) (x, 0)) < 16 ↔
      i + 1 = (startStubOffsets pos).length ∧ x = 6 := by
  have heq : placed (g.1 + u.1, g.2 + u.2) (-u.1, -u.2) (x, 0) = placed g u (18 - x, 0) := by
    rcases hu with rfl | rfl | rfl | rfl <;>
      simp only [placed, orient, Prod.mk.injEq] <;> constructor <;> ring
  rw [heq, intDistSq_placed_same hu]
  cases pos
  · exact (by decide : ∀ (r : Fin 4), ∀ y ∈ ([6, 4, 3, 1] : List ℤ),
        intDistSq (startStubOffsets false)[r.1] (18 - y, 0) < 16 ↔ r.1 + 1 = 4 ∧ y = 6)
      ⟨i, hi⟩ x hx
  · exact (by decide : ∀ (r : Fin 2), ∀ y ∈ ([6, 4, 3, 1] : List ℤ),
        intDistSq (startStubOffsets true)[r.1] (18 - y, 0) < 16 ↔ r.1 + 1 = 2 ∧ y = 6)
      ⟨i, hi⟩ x hx

/-- At a clause vertex `pc`, two distinct arrival directions conflict only at their clause-clique
points `x₁ = x₂ = 1`. -/
theorem clause_cross_dir (pc : Point) {u₁ u₂ : Point}
    (hu₁ : UnitVector u₁) (hu₂ : UnitVector u₂) (hne : u₁ ≠ u₂)
    {x₁ x₂ : ℤ} (hx₁ : x₁ ∈ ([6, 4, 1] : List ℤ)) (hx₂ : x₂ ∈ ([6, 4, 1] : List ℤ)) :
    intDistSq (placed pc u₁ (x₁, 0)) (placed pc u₂ (x₂, 0)) < 16 ↔ x₁ = 1 ∧ x₂ = 1 := by
  have hshift : intDistSq (placed pc u₁ (x₁, 0)) (placed pc u₂ (x₂, 0)) =
      intDistSq (orient u₁ (x₁, 0)) (orient u₂ (x₂, 0)) := by
    simp only [placed, intDistSq]; ring
  rw [hshift]
  have hdec : ∀ v₁ ∈ unitVecList, ∀ v₂ ∈ unitVecList, v₁ ≠ v₂ →
      ∀ y₁ ∈ ([6, 4, 1] : List ℤ), ∀ y₂ ∈ ([6, 4, 1] : List ℤ),
        intDistSq (orient v₁ (y₁, 0)) (orient v₂ (y₂, 0)) < 16 ↔ y₁ = 1 ∧ y₂ = 1 := by decide
  exact hdec u₁ (mem_unitVecList_iff.mpr hu₁) u₂ (mem_unitVecList_iff.mpr hu₂) hne x₁ hx₁ x₂ hx₂

/-- At a transit vertex `b`, incoming `[6, 3]` and outgoing `[3, 6, 9]` offsets never conflict. -/
theorem corner_turn_sep (b : Point) {u₁ u₂ : Point}
    (hu₁ : UnitVector u₁) (hu₂ : UnitVector u₂) (hne : u₁ ≠ u₂)
    {x₁ x₂ : ℤ} (hx₁ : x₁ ∈ ([6, 3] : List ℤ)) (hx₂ : x₂ ∈ ([3, 6, 9] : List ℤ)) :
    16 ≤ intDistSq (placed b u₁ (x₁, 0)) (placed b u₂ (x₂, 0)) := by
  have hshift : intDistSq (placed b u₁ (x₁, 0)) (placed b u₂ (x₂, 0)) =
      intDistSq (orient u₁ (x₁, 0)) (orient u₂ (x₂, 0)) := by
    simp only [placed, intDistSq]; ring
  rw [hshift]
  have hdec : ∀ v₁ ∈ unitVecList, ∀ v₂ ∈ unitVecList, v₁ ≠ v₂ →
      ∀ y₁ ∈ ([6, 3] : List ℤ), ∀ y₂ ∈ ([3, 6, 9] : List ℤ),
        16 ≤ intDistSq (orient v₁ (y₁, 0)) (orient v₂ (y₂, 0)) := by decide
  exact hdec u₁ (mem_unitVecList_iff.mpr hu₁) u₂ (mem_unitVecList_iff.mpr hu₂) hne x₁ hx₁ x₂ hx₂

/-! ### Full compiler from `ThreeSAT` to `GeometricIndependentSet` -/

/-- Wire-length budget guaranteed to bound `toDrawnPlanarThreeSAT φ`. -/
@[expose]
def planarWireBudget (φ : CNF ℕ) : ℕ :=
  19600000 * (φ.length + φ.vars.length + 1) ^ 2

/-- Variable-to-clause unit-subdivided route of occurrence `i` of `(ψ, d)` under budget `B`. -/
@[expose]
def occUnitRoute (B : ℕ) (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) (i : ℕ) : Route :=
  subdivideWithin B (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse

/-- Complete list of integer points emitted for `(ψ, d)` under budget `B`. -/
@[expose]
def planarSATIntPoints (B : ℕ) (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) : List Point :=
  let G := SAT.incidenceGraph ψ
  let n := ψ.distinctVars.length
  let occs := Cslib.Logic.PL.occurrences ψ
  let varPts := (List.range n).flatMap fun v ↦ varRingPoints (Graph.drawingPosition G d v)
  let wirePts := occs.zipIdx.flatMap fun oi ↦ wireChain oi.1.lit.2 (occUnitRoute B ψ d oi.2)
  let clPts := (List.range occs.length).flatMap fun i ↦ wireClausePoint (occUnitRoute B ψ d i)
  varPts ++ wirePts ++ clPts

/-- Target independent-set size `K = 4 n + m + ∑_i k_i` for `(ψ, d)` under budget `B`. -/
@[expose]
def planarSATTarget (B : ℕ) (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) : ℕ :=
  let n := ψ.distinctVars.length
  let m := ψ.length
  let occs := Cslib.Logic.PL.occurrences ψ
  4 * n + m + (occs.zipIdx.map fun oi ↦ wireHalfLen oi.1.lit.2 (occUnitRoute B ψ d oi.2)).sum

/-- Coordinate projection of `(varRingPoints g)[a]`. -/
theorem getElem_varRingPoints (g : Point) {a : ℕ} (ha : a < (varRingPoints g).length) :
    have ha' : a < varRingOffsets.length := by
      rw [length_varRingOffsets]; rwa [length_varRingPoints] at ha
    (varRingPoints g)[a]'ha =
      (18 * g.1 + (varRingOffsets[a]'ha').1, 18 * g.2 + (varRingOffsets[a]'ha').2) := by
  simp only [varRingPoints, List.getElem_map]

/-- Flipping from the backward ray at `b` to the forward ray at `a` along a unit step `(a, b)`. -/
theorem placed_rev_step {a b : Point} (hu : UnitVector (b.1 - a.1, b.2 - a.2)) (x : ℤ) :
    placed b (a.1 - b.1, a.2 - b.2) (x, 0) = placed a (b.1 - a.1, b.2 - a.2) (18 - x, 0) := by
  rcases hu with hu | hu | hu | hu
  all_goals
    obtain ⟨h1, h2⟩ := Prod.mk.inj hu
    have h1' : a.1 - b.1 = -(b.1 - a.1) := by omega
    have h2' : a.2 - b.2 = -(b.2 - a.2) := by omega
    simp only [placed, orient, h1', h2', h1, h2, Prod.mk.injEq]
    omega

/-- Squared distance between two points `(a, 0)` and `(b, 0)` along the same oriented ray. -/
theorem intDistSq_placed_ray {u : Point} (hu : UnitVector u) (g : Point) (a b : ℤ) :
    intDistSq (placed g u (a, 0)) (placed g u (b, 0)) = (a - b) ^ 2 := by
  rw [intDistSq_placed_same hu g (a, 0) (b, 0)]
  simp only [intDistSq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]

/-- Squared distance between the grid corner `18 • g` and a point `(a, 0)` on an outgoing ray. -/
theorem intDistSq_corner_ray {u : Point} (hu : UnitVector u) (g : Point) (a : ℤ) :
    intDistSq (18 * g.1, 18 * g.2) (placed g u (a, 0)) = a ^ 2 := by
  have h0 : (18 * g.1, 18 * g.2) = placed g u (0, 0) := by
    simp only [placed, orient, mul_zero, sub_zero, add_zero]
  rw [h0, intDistSq_placed_ray hu, zero_sub, neg_sq]

/-- Every axial coordinate `x ∈ [1, 9]` defines a point `(x, 0)` in `inHalfBox`. -/
theorem axial_inHalfBox {x : ℤ} (h : 1 ≤ x ∧ x ≤ 9) : inHalfBox (x, 0) :=
  ⟨h.1, h.2, by omega, by omega⟩

/-- The clause-port offset `(1, 0)` lies in `inHalfBox`. -/
theorem cPt_inHalfBox : inHalfBox (1, 0) := axial_inHalfBox ⟨by omega, by omega⟩

/-- Length of `startStubPoints pos a b`. -/
theorem length_startStubPoints (pos : Bool) (a b : Point) :
    (startStubPoints pos a b).length = (startStubOffsets pos).length :=
  List.length_map _

/-- Element `r` of `startStubPoints pos a b`. -/
theorem getElem_startStubPoints (pos : Bool) (a b : Point) {r : ℕ}
    (hr : r < (startStubOffsets pos).length) :
    (startStubPoints pos a b)[r]'(by rwa [length_startStubPoints]) =
      placed a (b.1 - a.1, b.2 - a.2) (startStubOffsets pos)[r] := by
  simp only [startStubPoints, List.getElem_map]

/-- Length of `endStubPoints a b`. -/
theorem length_endStubPoints (a b : Point) : (endStubPoints a b).length = 2 := rfl

/-- First point `(6, 0)` of `endStubPoints a b`. -/
theorem getElem_endStubPoints_zero (a b : Point) :
    (endStubPoints a b)[0]'(by rw [length_endStubPoints]; omega) =
      placed b (a.1 - b.1, a.2 - b.2) (6, 0) := rfl

/-- Second point `(4, 0)` of `endStubPoints a b`. -/
theorem getElem_endStubPoints_one (a b : Point) :
    (endStubPoints a b)[1]'(by rw [length_endStubPoints]; omega) =
      placed b (a.1 - b.1, a.2 - b.2) (4, 0) := rfl

/-- Length of `transitPoints prev cur next`. -/
theorem length_transitPoints (prev cur next : Point) :
    (transitPoints prev cur next).length = 6 := rfl

/-- Exact 6-slot indexing equations for `transitPoints prev cur next`. -/
theorem getElem_transitPoints (prev cur next : Point) :
    (transitPoints prev cur next)[0]'(by rw [length_transitPoints]; omega) =
      placed cur (prev.1 - cur.1, prev.2 - cur.2) (6, 0) ∧
    (transitPoints prev cur next)[1]'(by rw [length_transitPoints]; omega) =
      placed cur (prev.1 - cur.1, prev.2 - cur.2) (3, 0) ∧
    (transitPoints prev cur next)[2]'(by rw [length_transitPoints]; omega) =
      (18 * cur.1, 18 * cur.2) ∧
    (transitPoints prev cur next)[3]'(by rw [length_transitPoints]; omega) =
      placed cur (next.1 - cur.1, next.2 - cur.2) (3, 0) ∧
    (transitPoints prev cur next)[4]'(by rw [length_transitPoints]; omega) =
      placed cur (next.1 - cur.1, next.2 - cur.2) (6, 0) ∧
    (transitPoints prev cur next)[5]'(by rw [length_transitPoints]; omega) =
      placed cur (next.1 - cur.1, next.2 - cur.2) (9, 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Unfolding of `wireChain pos sub` given its head and last consecutive steps. -/
theorem wireChain_eq_append {pos : Bool} {sub : Route} {first last : Point × Point}
    (hh : sub.consecutivePairs.head? = some first)
    (hl : sub.consecutivePairs.getLast? = some last) :
    wireChain pos sub =
      startStubPoints pos first.1 first.2 ++
        (sub.consecutivePairs.consecutivePairs.flatMap fun p ↦ transitPoints p.1.1 p.1.2 p.2.2) ++
        endStubPoints last.1 last.2 := by
  simp only [wireChain, hh, hl]

/-- First point `(wireChain pos sub)[0]` equals the port-adjacent start-stub point. -/
theorem wireChain_getElem_zero (pos : Bool) {sub : Route} (hlen : 2 ≤ sub.length)
    (h0 : 0 < (wireChain pos sub).length) :
    (wireChain pos sub)[0]'h0 =
      placed (sub[0]'(by omega))
        ((sub[1]'(by omega)).1 - (sub[0]'(by omega)).1,
         (sub[1]'(by omega)).2 - (sub[0]'(by omega)).2)
        ((startStubOffsets pos)[0]'(by cases pos <;> decide)) := by
  have hcp_pos : 0 < sub.consecutivePairs.length := by
    simp only [List.consecutivePairs, List.length_zip, List.length_tail]; omega
  have hne : sub.consecutivePairs ≠ [] := List.ne_nil_of_length_pos hcp_pos
  have hh : sub.consecutivePairs.head? = some (sub[0]'(by omega), sub[1]'(by omega)) := by
    rw [List.head?_eq_some_head hne, List.head_eq_getElem]
    simp only [List.consecutivePairs, List.getElem_zip, List.getElem_tail]
  obtain ⟨last, hlast⟩ : ∃ l, sub.consecutivePairs.getLast? = some l :=
    ⟨_, List.getLast?_eq_some_getLast hne⟩
  simp only [wireChain, hh, hlast, List.append_assoc, startStubPoints]
  cases pos <;> rfl

/-- Exact singleton formula for `wireClausePoint sub` when `2 ≤ sub.length`. -/
theorem wireClausePoint_eq_singleton {sub : Route} (hlen : 2 ≤ sub.length) :
    wireClausePoint sub =
      [placed (sub[sub.length - 1]'(by omega))
        ((sub[sub.length - 2]'(by omega)).1 - (sub[sub.length - 1]'(by omega)).1,
         (sub[sub.length - 2]'(by omega)).2 - (sub[sub.length - 1]'(by omega)).2) (1, 0)] := by
  have hcp_len : sub.consecutivePairs.length = sub.length - 1 := by
    simp only [List.consecutivePairs, List.length_zip, List.length_tail]; omega
  have hne : sub.consecutivePairs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : sub.consecutivePairs.getLast? =
      some (sub[sub.length - 2]'(by omega), sub[sub.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    have hi1 : sub.consecutivePairs.length - 1 = sub.length - 2 := by omega
    have hi2 : sub.length - 2 + 1 = sub.length - 1 := by omega
    simp only [hi1, List.consecutivePairs, List.getElem_zip, List.getElem_tail, hi2]
  simp only [wireClausePoint, hlast, clausePointOfStep]

end GISGadget

/-- Total polynomial-time reduction from `Cslib.Complexity.ThreeSAT` to planar
`GeometricIndependentSet` (threshold `δ = 4`, integer coordinates in `ℚ²`). -/
def threeSATToGeometricIndependentSet (φ : CNF ℕ) : GeometricIndependentSetInstance :=
  let out := toDrawnPlanarThreeSAT φ
  let B := GISGadget.planarWireBudget φ
  { points := (GISGadget.planarSATIntPoints B out.formula out.drawing).map GISGadget.intToRatPoint
    delta := 4
    k := GISGadget.planarSATTarget B out.formula out.drawing }

/-- Membership characterization for
`threeSATToGeometricIndependentSet φ ∈ GeometricIndependentSet`. -/
theorem threeSATToGeometricIndependentSet_mem_iff_exists (φ : CNF ℕ) :
    threeSATToGeometricIndependentSet φ ∈ GeometricIndependentSet ↔
      let out := toDrawnPlanarThreeSAT φ
      let B := GISGadget.planarWireBudget φ
      ∃ S : Finset RatPoint2,
        (∀ p ∈ S, p ∈ (GISGadget.planarSATIntPoints B out.formula out.drawing).map
          GISGadget.intToRatPoint) ∧
        S.card = GISGadget.planarSATTarget B out.formula out.drawing ∧
        (S : Set RatPoint2).Pairwise fun p q ↦ (4 : ℚ) ^ 2 ≤ ratDistSq2 p q := by
  have h4 : (0 : ℚ) < 4 := by decide
  simp only [threeSATToGeometricIndependentSet, GeometricIndependentSet, Set.mem_ofPred, h4,
    true_and]

/-! ### Polynomial-time computability of the reduction -/

private theorem polyTime_planarWireBudget :
    ComputableInPolyTime GISGadget.planarWireBudget encCNF encUnary := by
  have hv : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.vars.length) encCNF encUnary := by
    unfold CNF.vars
    fun_prop
  have h : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        19600000 * ((φ.length + φ.vars.length + 1) * (φ.length + φ.vars.length + 1)))
      encCNF encUnary := by
    fun_prop
  exact h.of_enc_eq fun φ ↦ congrArg encUnary (by unfold GISGadget.planarWireBudget; ring)

private theorem polyTime_getD_point :
    ComputableInPolyTime (fun p : List Point × ℕ ↦ p.1.getD p.2 0)
      (encPair (encList encPoint) encUnary) encPoint := by
  have hc : ComputableInPolyTime (fun _ : List Point × ℕ ↦ (0 : Point))
      (encPair (encList encPoint) encUnary) encPoint := ComputableInPolyTime.const 0
  fun_prop

private theorem polyTime_getD_route :
    ComputableInPolyTime (fun p : List Route × ℕ ↦ p.1.getD p.2 [])
      (encPair (encList encRoute) encUnary) (encList encPoint) := by
  unfold encRoute
  fun_prop

private theorem polyTime_getD_edge_snd :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ (p.1.getD p.2 (0, 0)).2)
      (encPair (encList (encPair encNat encNat)) encUnary) encNat := by fun_prop

private theorem polyTime_head?_point :
    ComputableInPolyTime (fun r : List Point ↦ r.head?)
      (encList encPoint) (encOption encPoint) := by fun_prop

private theorem polyTime_some_point :
    ComputableInPolyTime (fun p : Point ↦ some p) encPoint (encOption encPoint) := by fun_prop

private theorem polyTime_rev_point :
    ComputableInPolyTime (fun r : List Point ↦ r.reverse)
      (encList encPoint) (encList encPoint) := by fun_prop

private theorem polyTime_idxOf_nat :
    ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.idxOf p.2)
      (encPair (encList encNat) encNat) encUnary := by fun_prop

private theorem polyTime_drawingPosition :
    ComputableInPolyTime
      (fun q : (Graph × Graph.OrthogonalDrawing) × ℕ ↦ Graph.drawingPosition q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph Graph.encOrthogonalDrawing) encNat) encPoint := by
  let encGD := encPair encGraph Graph.encOrthogonalDrawing
  have hgd := ComputableInPolyTime.fst encGD encNat
  have hv := ComputableInPolyTime.snd encGD encNat
  have hg := (ComputableInPolyTime.fst encGraph Graph.encOrthogonalDrawing).comp' hgd
  have hd := (ComputableInPolyTime.snd encGraph Graph.encOrthogonalDrawing).comp' hgd
  have h1 := (ComputableInPolyTime.fst encRoute (encList encRoute)).comp' hd
  have h2 := polyTime_idxOf_nat.comp' ((encGraph_vertices_polyTime hg).prod hv)
  exact (polyTime_getD_point.comp' (h1.prod h2)).of_enc_eq fun _ ↦ rfl

private theorem polyTime_sourceRoute_rev :
    ComputableInPolyTime
      (fun p : (Graph × Graph.OrthogonalDrawing) × ℕ ↦
        (Graph.OrthogonalDrawing.sourceRoute p.1.1 p.1.2 p.2).reverse)
      (encPair (encPair encGraph Graph.encOrthogonalDrawing) encUnary) encRoute := by
  let encGD := encPair encGraph Graph.encOrthogonalDrawing
  have hgd := ComputableInPolyTime.fst encGD encUnary
  have hi := ComputableInPolyTime.snd encGD encUnary
  have hg := (ComputableInPolyTime.fst encGraph Graph.encOrthogonalDrawing).comp' hgd
  have hd := (ComputableInPolyTime.snd encGraph Graph.encOrthogonalDrawing).comp' hgd
  have hroutes := (ComputableInPolyTime.snd encRoute (encList encRoute)).comp' hd
  have hr := polyTime_getD_route.comp' (hroutes.prod hi)
  have hdst := polyTime_getD_edge_snd.comp' ((encGraph_edges_polyTime hg).prod hi)
  have hfinish := polyTime_drawingPosition.comp' (hgd.prod hdst)
  have hhead := polyTime_head?_point.comp' hr
  have hsome := polyTime_some_point.comp' hfinish
  have hcond := hhead.decide_eq' hsome
  have hrev := polyTime_rev_point.comp' hr
  have halt := ComputableInPolyTime.ite hcond hrev hr
  refine halt.of_enc_eq fun p ↦ congrArg encRoute ?_
  dsimp only [Function.comp_def]
  unfold Graph.OrthogonalDrawing.sourceRoute Graph.OrthogonalDrawing.sourceStart
  by_cases h : (p.1.2.2.getD p.2 []).head? =
      some (p.1.1.drawingPosition p.1.2 (p.1.1.edges.getD p.2 (0, 0)).2) <;>
    simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.reverse_reverse]

private theorem polyTime_occUnitRoute :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦
        let out := toDrawnPlanarThreeSAT p.1
        GISGadget.occUnitRoute (GISGadget.planarWireBudget p.1) out.formula out.drawing p.2)
      (encPair encCNF encUnary) encRoute := by
  have hform :=
    encDrawnPlanarThreeSATThree_formula_polyTime computableInPolyTime_toDrawnPlanarThreeSAT
  have hgd :=
    ((SAT.computableInPolyTime_incidenceGraph encNat).comp' hform).prod
      (encDrawnPlanarThreeSATThree_drawing_polyTime computableInPolyTime_toDrawnPlanarThreeSAT)
  have hraw :=
    polyTime_sourceRoute_rev.comp'
      ((hgd.comp' (ComputableInPolyTime.fst encCNF encUnary)).prod
        (ComputableInPolyTime.snd encCNF encUnary))
  exact (computableInPolyTime_subdivideWithin.comp'
    ((polyTime_planarWireBudget.comp' (ComputableInPolyTime.fst encCNF encUnary)).prod
      hraw)).of_enc_eq fun _ ↦ rfl

private theorem polyTime_wireChain :
    ComputableInPolyTime (fun p : Bool × Route ↦ GISGadget.wireChain p.1 p.2)
      (encPair encBool encRoute) (encList encPoint) := by
  have hcp1 : ComputableInPolyTime (fun r : Route ↦ r.consecutivePairs)
      encRoute (encList (encPair encPoint encPoint)) := by
    unfold List.consecutivePairs encRoute; fun_prop
  have hcp2 : ComputableInPolyTime
      (fun s : List (Point × Point) ↦ s.consecutivePairs)
      (encList (encPair encPoint encPoint))
      (encList (encPair (encPair encPoint encPoint) (encPair encPoint encPoint))) := by
    unfold List.consecutivePairs; fun_prop
  have hstart : ComputableInPolyTime
      (fun q : Bool × (Point × Point) ↦ GISGadget.startStubPoints q.1 q.2.1 q.2.2)
      (encPair encBool (encPair encPoint encPoint)) (encList encPoint) := by
    have ht : ComputableInPolyTime (fun _ : Bool ↦ ([(7, 0), (9, 0)] : List Point))
        encBool (encList encPoint) := ComputableInPolyTime.const _
    have hf : ComputableInPolyTime
        (fun _ : Bool ↦ ([(5, 5), (8, 4), (8, 2), (9, 0)] : List Point))
        encBool (encList encPoint) := ComputableInPolyTime.const _
    have hoffs : ComputableInPolyTime GISGadget.startStubOffsets encBool (encList encPoint) := by
      unfold GISGadget.startStubOffsets; fun_prop
    have hpl : ComputableInPolyTime
        (fun t : (Bool × (Point × Point)) × Point ↦
          GISGadget.placed t.1.2.1 (t.1.2.2.1 - t.1.2.1.1, t.1.2.2.2 - t.1.2.1.2) t.2)
        (encPair (encPair encBool (encPair encPoint encPoint)) encPoint) encPoint := by
      unfold GISGadget.placed GISGadget.orient encPoint; fun_prop
    exact ComputableInPolyTime.mapWithInput
      (hoffs.comp (ComputableInPolyTime.fst _ _)) hpl
  have htrans : ComputableInPolyTime
      (fun q : (Point × Point) × (Point × Point) ↦ GISGadget.transitPoints q.1.1 q.1.2 q.2.2)
      (encPair (encPair encPoint encPoint) (encPair encPoint encPoint)) (encList encPoint) := by
    unfold GISGadget.transitPoints GISGadget.placed GISGadget.orient encPoint
    fun_prop
  have hend : ComputableInPolyTime
      (fun e : Point × Point ↦ GISGadget.endStubPoints e.1 e.2)
      (encPair encPoint encPoint) (encList encPoint) := by
    unfold GISGadget.endStubPoints GISGadget.placed GISGadget.orient encPoint
    fun_prop
  have hsteps : ComputableInPolyTime (fun p : Bool × Route ↦ p.2.consecutivePairs)
      (encPair encBool encRoute) (encList (encPair encPoint encPoint)) :=
    hcp1.comp (ComputableInPolyTime.snd _ _)
  have hpart1 : ComputableInPolyTime
      (fun p : Bool × Route ↦
        (p.2.consecutivePairs.take 1).flatMap fun first ↦
          GISGadget.startStubPoints p.1 first.1 first.2)
      (encPair encBool encRoute) (encList encPoint) := by
    have htk : ComputableInPolyTime (fun p : Bool × Route ↦ p.2.consecutivePairs.take 1)
        (encPair encBool encRoute) (encList (encPair encPoint encPoint)) := by fun_prop
    exact ComputableInPolyTime.flatMapWithInput htk
      (hstart.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))
  have hpart2 : ComputableInPolyTime
      (fun p : Bool × Route ↦
        p.2.consecutivePairs.consecutivePairs.flatMap fun q ↦
          GISGadget.transitPoints q.1.1 q.1.2 q.2.2)
      (encPair encBool encRoute) (encList encPoint) :=
    ComputableInPolyTime.flatMapWithInput (hcp2.comp' hsteps)
      (htrans.comp' (ComputableInPolyTime.snd _ _))
  have hpart3 : ComputableInPolyTime
      (fun p : Bool × Route ↦
        (p.2.consecutivePairs.reverse.take 1).flatMap fun last ↦
          GISGadget.endStubPoints last.1 last.2)
      (encPair encBool encRoute) (encList encPoint) := by
    have htk : ComputableInPolyTime (fun p : Bool × Route ↦ p.2.consecutivePairs.reverse.take 1)
        (encPair encBool encRoute) (encList (encPair encPoint encPoint)) := by fun_prop
    exact ComputableInPolyTime.flatMapWithInput htk (hend.comp' (ComputableInPolyTime.snd _ _))
  have halt : ComputableInPolyTime
      (fun p : Bool × Route ↦
        if p.2.consecutivePairs.isEmpty then []
        else
          ((p.2.consecutivePairs.take 1).flatMap fun first ↦
              GISGadget.startStubPoints p.1 first.1 first.2) ++
            (p.2.consecutivePairs.consecutivePairs.flatMap fun q ↦
              GISGadget.transitPoints q.1.1 q.1.2 q.2.2) ++
            ((p.2.consecutivePairs.reverse.take 1).flatMap fun last ↦
              GISGadget.endStubPoints last.1 last.2))
      (encPair encBool encRoute) (encList encPoint) := by
    fun_prop
  refine halt.of_enc_eq fun p ↦ congrArg (encList encPoint) ?_
  unfold GISGadget.wireChain
  rcases hs : p.2.consecutivePairs with _ | ⟨f, rest⟩
  · rfl
  · have hrev : ∃ l rs, (f :: rest).reverse = l :: rs := by
      rcases hr : (f :: rest).reverse with _ | ⟨l, rs⟩
      · exact absurd (List.reverse_eq_nil_iff.mp hr) (List.cons_ne_nil _ _)
      · exact ⟨l, rs, rfl⟩
    obtain ⟨l, rs, hlr⟩ := hrev
    have hgl : (f :: rest).getLast? = some l := by
      rw [List.getLast?_eq_head?_reverse, hlr, List.head?_cons]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons,
      List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, hlr, List.head?_cons,
      hgl]

private theorem polyTime_wireClausePoint :
    ComputableInPolyTime GISGadget.wireClausePoint encRoute (encList encPoint) := by
  have hcp1 : ComputableInPolyTime (fun r : Route ↦ r.consecutivePairs)
      encRoute (encList (encPair encPoint encPoint)) := by
    unfold List.consecutivePairs encRoute; fun_prop
  have hcl : ComputableInPolyTime
      (fun e : Point × Point ↦ GISGadget.clausePointOfStep e.1 e.2)
      (encPair encPoint encPoint) encPoint := by
    unfold GISGadget.clausePointOfStep GISGadget.placed GISGadget.orient encPoint; fun_prop
  have halt : ComputableInPolyTime
      (fun r : Route ↦
        (r.consecutivePairs.reverse.take 1).map fun last ↦
          GISGadget.clausePointOfStep last.1 last.2)
      encRoute (encList encPoint) := by
    fun_prop
  refine halt.of_enc_eq fun r ↦ congrArg (encList encPoint) ?_
  unfold GISGadget.wireClausePoint
  rw [List.getLast?_eq_head?_reverse]
  rcases r.consecutivePairs.reverse with _ | ⟨l, rs⟩ <;> rfl

private theorem polyTime_append_points :
    ComputableInPolyTime (fun p : List Point × List Point ↦ p.1 ++ p.2)
      (encPair (encList encPoint) (encList encPoint)) (encList encPoint) := by
  fun_prop

private theorem polyTime_wireHalfLen :
    ComputableInPolyTime (fun p : Bool × Route ↦ GISGadget.wireHalfLen p.1 p.2)
      (encPair encBool encRoute) encUnary := by
  have hcp1 : ComputableInPolyTime (fun r : Route ↦ r.consecutivePairs.length)
      encRoute encUnary := by
    unfold List.consecutivePairs encRoute; fun_prop
  have hcalc : ComputableInPolyTime
      (fun q : Bool × ℕ ↦
        if q.2 = 0 then 0
        else (if q.1 then 1 else 2) + (q.2 - 1 + (q.2 - 1) + (q.2 - 1)) + 1)
      (encPair encBool encUnary) encUnary := by
    have hc0 : ComputableInPolyTime (fun _ : Bool × ℕ ↦ (0 : ℕ))
        (encPair encBool encUnary) encUnary := ComputableInPolyTime.const 0
    have hc1 : ComputableInPolyTime (fun _ : Bool × ℕ ↦ (1 : ℕ))
        (encPair encBool encUnary) encUnary := ComputableInPolyTime.const 1
    have hc2 : ComputableInPolyTime (fun _ : Bool × ℕ ↦ (2 : ℕ))
        (encPair encBool encUnary) encUnary := ComputableInPolyTime.const 2
    fun_prop
  have hlen : ComputableInPolyTime (fun p : Bool × Route ↦ p.2.consecutivePairs.length)
      (encPair encBool encRoute) encUnary :=
    hcp1.comp' (ComputableInPolyTime.snd encBool encRoute)
  refine (hcalc.comp' ((ComputableInPolyTime.fst encBool encRoute).prod hlen)).of_enc_eq
    fun p ↦ congrArg encUnary ?_
  dsimp only [Function.comp_def, GISGadget.wireHalfLen]
  split_ifs <;> omega

private theorem polyTime_sum_unary :
    ComputableInPolyTime (fun l : List ℕ ↦ l.sum) (encList encUnary) encUnary := by
  have hid : ComputableInPolyTime (fun l : List ℕ ↦ l) (encList encUnary) (encList encUnary) :=
    ComputableInPolyTime.id'
  have hrg : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ List.range p.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) :=
    (ComputableInPolyTime.range.comp'
      (ComputableInPolyTime.snd (encList encUnary) encUnary)).of_enc_eq fun _ ↦ rfl
  have hfl : ComputableInPolyTime (fun l : List ℕ ↦ l.flatMap List.range)
      (encList encUnary) (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput hid hrg
  refine ((ComputableInPolyTime.length_list encUnary).comp' hfl).of_enc_eq
    fun l ↦ congrArg encUnary ?_
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, List.length_range, List.sum_cons, ih]

private theorem polyTime_target_arith :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ 4 * t.1.1 + t.1.2 + t.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have h : ComputableInPolyTime
      (fun t : (ℕ × ℕ) × ℕ ↦ (t.1.1 + t.1.1 + t.1.1 + t.1.1) + t.1.2 + t.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    fun_prop
  exact h.of_enc_eq fun t ↦ congrArg encUnary (by omega)

/-- `threeSATToGeometricIndependentSet` is computable in polynomial time on a multi-tape Turing
machine. -/
@[fun_prop]
theorem computableInPolyTime_threeSATToGIS :
    ComputableInPolyTime threeSATToGeometricIndependentSet encCNF
      encGeometricIndependentSetInstance := by
  have hform : ComputableInPolyTime (fun φ : CNF ℕ ↦ (toDrawnPlanarThreeSAT φ).formula)
      encCNF encCNF :=
    encDrawnPlanarThreeSATThree_formula_polyTime computableInPolyTime_toDrawnPlanarThreeSAT
  have hinc : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ SAT.incidenceGraph (toDrawnPlanarThreeSAT φ).formula)
      encCNF encGraph :=
    (SAT.computableInPolyTime_incidenceGraph encNat).comp' hform
  have hdraw : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (toDrawnPlanarThreeSAT φ).drawing)
      encCNF Graph.encOrthogonalDrawing :=
    encDrawnPlanarThreeSATThree_drawing_polyTime computableInPolyTime_toDrawnPlanarThreeSAT
  have hdv : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (toDrawnPlanarThreeSAT φ).formula.distinctVars.length)
      encCNF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp'
      ((CNF.computableInPolyTime_distinctVars encNat).comp' hform)
  have hoccs := (Cslib.Logic.PL.computableInPolyTime_occurrences encNat).comp' hform
  have hvarPts : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let out := toDrawnPlanarThreeSAT φ
        (List.range out.formula.distinctVars.length).flatMap fun v ↦
          GISGadget.varRingPoints (Graph.drawingPosition (SAT.incidenceGraph out.formula)
            out.drawing v))
      encCNF (encList encPoint) := by
    have hvr : ComputableInPolyTime GISGadget.varRingPoints encPoint (encList encPoint) := by
      have hc : ComputableInPolyTime (fun _ : Point ↦ GISGadget.varRingOffsets)
          encPoint (encList encPoint) := ComputableInPolyTime.const _
      have hadd : ComputableInPolyTime
          (fun pq : Point × Point ↦ (18 * pq.1.1 + pq.2.1, 18 * pq.1.2 + pq.2.2))
          (encPair encPoint encPoint) encPoint := by
        unfold encPoint; fun_prop
      exact (ComputableInPolyTime.mapWithInput hc hadd).of_enc_eq fun _ ↦ rfl
    have hpos :=
      polyTime_drawingPosition.comp'
        (((hinc.prod hdraw).comp' (ComputableInPolyTime.fst encCNF encUnary)).prod
          (ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encCNF encUnary)))
    exact (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hdv)
      (hvr.comp' hpos)).of_enc_eq fun _ ↦ rfl
  have hzip : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (Cslib.Logic.PL.occurrences (toDrawnPlanarThreeSAT φ).formula).zipIdx)
      encCNF (encList (encPair (encOccurrence encNat) encUnary)) :=
    ((ComputableInPolyTime.zipIdx (encOccurrence encNat)).comp' hoccs).of_enc_eq fun _ ↦ rfl
  have hlit2 : ComputableInPolyTime
      (fun q : CNF ℕ × (Occurrence ℕ × ℕ) ↦ q.2.1.lit.2)
      (encPair encCNF (encPair (encOccurrence encNat) encUnary)) encBool :=
    (ComputableInPolyTime.snd encNat encBool).comp'
      (encOccurrence_lit_polyTime encNat
        ((ComputableInPolyTime.fst (encOccurrence encNat) encUnary).comp'
          (ComputableInPolyTime.snd encCNF (encPair (encOccurrence encNat) encUnary))))
  have hroute2 : ComputableInPolyTime
      (fun q : CNF ℕ × (Occurrence ℕ × ℕ) ↦
        let out := toDrawnPlanarThreeSAT q.1
        GISGadget.occUnitRoute (GISGadget.planarWireBudget q.1) out.formula out.drawing q.2.2)
      (encPair encCNF (encPair (encOccurrence encNat) encUnary)) encRoute := by
    have hidx2 : ComputableInPolyTime
        (fun q : CNF ℕ × (Occurrence ℕ × ℕ) ↦ q.2.2)
        (encPair encCNF (encPair (encOccurrence encNat) encUnary)) encUnary :=
      (ComputableInPolyTime.snd (encOccurrence encNat) encUnary).comp'
        (ComputableInPolyTime.snd encCNF (encPair (encOccurrence encNat) encUnary))
    exact (polyTime_occUnitRoute.comp'
      ((ComputableInPolyTime.fst encCNF (encPair (encOccurrence encNat) encUnary)).prod
        hidx2)).of_enc_eq fun _ ↦ rfl
  have hwirePts : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let out := toDrawnPlanarThreeSAT φ
        (Cslib.Logic.PL.occurrences out.formula).zipIdx.flatMap fun oi ↦
          GISGadget.wireChain oi.1.lit.2
            (GISGadget.occUnitRoute (GISGadget.planarWireBudget φ) out.formula out.drawing oi.2))
      encCNF (encList encPoint) := by
    have hbody : ComputableInPolyTime
        (fun q : CNF ℕ × (Occurrence ℕ × ℕ) ↦
          let out := toDrawnPlanarThreeSAT q.1
          GISGadget.wireChain q.2.1.lit.2
            (GISGadget.occUnitRoute (GISGadget.planarWireBudget q.1) out.formula out.drawing q.2.2))
        (encPair encCNF (encPair (encOccurrence encNat) encUnary)) (encList encPoint) :=
      (polyTime_wireChain.comp' (hlit2.prod hroute2)).of_enc_eq fun _ ↦ rfl
    exact ComputableInPolyTime.flatMapWithInput hzip hbody
  have hclPts : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let out := toDrawnPlanarThreeSAT φ
        (List.range (Cslib.Logic.PL.occurrences out.formula).length).flatMap fun i ↦
          GISGadget.wireClausePoint
            (GISGadget.occUnitRoute (GISGadget.planarWireBudget φ) out.formula out.drawing i))
      encCNF (encList encPoint) := by
    have hrg : ComputableInPolyTime
        (fun φ : CNF ℕ ↦
          List.range (Cslib.Logic.PL.occurrences (toDrawnPlanarThreeSAT φ).formula).length)
        encCNF (encList encUnary) :=
      (ComputableInPolyTime.range.comp'
        ((ComputableInPolyTime.length_list (encOccurrence encNat)).comp' hoccs)).of_enc_eq
        fun _ ↦ rfl
    have hcb : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦
          let out := toDrawnPlanarThreeSAT p.1
          GISGadget.wireClausePoint
            (GISGadget.occUnitRoute (GISGadget.planarWireBudget p.1) out.formula out.drawing p.2))
        (encPair encCNF encUnary) (encList encPoint) :=
      (polyTime_wireClausePoint.comp' polyTime_occUnitRoute).of_enc_eq fun _ ↦ rfl
    exact ComputableInPolyTime.flatMapWithInput hrg hcb
  have hpts : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        let out := toDrawnPlanarThreeSAT φ
        (GISGadget.planarSATIntPoints (GISGadget.planarWireBudget φ)
          out.formula out.drawing).map GISGadget.intToRatPoint)
      encCNF (encList encRatPoint2) := by
    have hint : ComputableInPolyTime
        (fun p : CNF ℕ × Point ↦ GISGadget.intToRatPoint p.2)
        (encPair encCNF encPoint) encRatPoint2 := by
      unfold GISGadget.intToRatPoint encPoint encRatPoint2; fun_prop
    have h12 := polyTime_append_points.comp' (hvarPts.prod hwirePts)
    have hall : ComputableInPolyTime
        (fun φ : CNF ℕ ↦
          let out := toDrawnPlanarThreeSAT φ
          GISGadget.planarSATIntPoints (GISGadget.planarWireBudget φ) out.formula out.drawing)
        encCNF (encList encPoint) :=
      (polyTime_append_points.comp' (h12.prod hclPts)).of_enc_eq fun _ ↦ rfl
    exact ComputableInPolyTime.mapWithInput hall hint
  have htarget : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        GISGadget.planarSATTarget (GISGadget.planarWireBudget φ)
          (toDrawnPlanarThreeSAT φ).formula (toDrawnPlanarThreeSAT φ).drawing)
      encCNF encNat := by
    have hcl : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ (toDrawnPlanarThreeSAT φ).formula.length)
        encCNF encUnary :=
      ((ComputableInPolyTime.length_list (encClause encNat)).comp' hform).of_enc_eq fun _ ↦ rfl
    have hhb : ComputableInPolyTime
        (fun q : CNF ℕ × (Occurrence ℕ × ℕ) ↦
          let out := toDrawnPlanarThreeSAT q.1
          GISGadget.wireHalfLen q.2.1.lit.2
            (GISGadget.occUnitRoute (GISGadget.planarWireBudget q.1) out.formula out.drawing
              q.2.2))
        (encPair encCNF (encPair (encOccurrence encNat) encUnary)) encUnary :=
      (polyTime_wireHalfLen.comp' (hlit2.prod hroute2)).of_enc_eq fun _ ↦ rfl
    have hmapHalf : ComputableInPolyTime
        (fun φ : CNF ℕ ↦
          let out := toDrawnPlanarThreeSAT φ
          (Cslib.Logic.PL.occurrences out.formula).zipIdx.map fun oi ↦
            GISGadget.wireHalfLen oi.1.lit.2
              (GISGadget.occUnitRoute (GISGadget.planarWireBudget φ) out.formula out.drawing oi.2))
        encCNF (encList encUnary) :=
      ComputableInPolyTime.mapWithInput hzip hhb
    have hws : ComputableInPolyTime
        (fun φ : CNF ℕ ↦
          let out := toDrawnPlanarThreeSAT φ
          ((Cslib.Logic.PL.occurrences out.formula).zipIdx.map fun oi ↦
            GISGadget.wireHalfLen oi.1.lit.2
              (GISGadget.occUnitRoute (GISGadget.planarWireBudget φ) out.formula out.drawing
                oi.2)).sum)
        encCNF encUnary :=
      (polyTime_sum_unary.comp' hmapHalf).of_enc_eq fun _ ↦ congrArg encUnary rfl
    have htotU : ComputableInPolyTime
        (fun φ : CNF ℕ ↦
          GISGadget.planarSATTarget (GISGadget.planarWireBudget φ)
            (toDrawnPlanarThreeSAT φ).formula (toDrawnPlanarThreeSAT φ).drawing)
        encCNF encUnary :=
      (polyTime_target_arith.comp' ((hdv.prod hcl).prod hws)).of_enc_eq
        fun _ ↦ congrArg encUnary rfl
    exact (ComputableInPolyTime.unary_to_binary.comp' htotU).of_enc_eq fun _ ↦ congrArg encNat rfl
  have h4 : ComputableInPolyTime (fun _ : CNF ℕ ↦ (4 : ℚ)) encCNF encRat :=
    ComputableInPolyTime.const 4
  exact (encGeometricIndependentSetInstance_mk_polyTime hpts h4 htarget).of_enc_eq
    fun _ ↦ congrArg encGeometricIndependentSetInstance rfl

end Papers.arxiv_2605_04715
