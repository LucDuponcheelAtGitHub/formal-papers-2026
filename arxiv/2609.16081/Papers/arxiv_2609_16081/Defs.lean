module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Largest Circle Enclosing
   Exactly $n$ Interior Lattice Points. II", arXiv:2609.16081 (v1),
   https://arxiv.org/abs/2609.16081. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Maximally Circlable Numbers and Lattice Spheres: Core Definitions

Core definitions for $n$-enclosing $(d-1)$-dimensional spheres in $\mathbb{R}^d$, lattice spheres
and decorations, $d$-maximally circlable ($d$-MAC) integers, least upper bounds of radii
($d$-LUBORs) $R_n^{(d)}$, maximal lattice-sphere radii $\rho_n^{(d)}$, impacting indices
$I_n^{(d)}$, the planar fundamental triangle $\Delta$, lattice-equivalence of spheres, and the
open conjectures posed in the source preprint.

## Main declarations

- `latticePoint`: canonical embedding $\mathbb{Z}^d \hookrightarrow \mathbb{R}^d$.
- `interiorLatticePoints`, `decorations`: finite sets of integer lattice points in the open
  ball and on the boundary sphere of a $(d-1)$-sphere in $\mathbb{R}^d$.
- `IsNEnclosing`, `IsLatticeSphere`: $n$-enclosing spheres and lattice spheres ($\ge d + 1$
  decorations).
- `lubor`, `maxLatticeRadius`: $d$-LUBOR $R_n^{(d)}$ and maximal lattice $n$-sphere radius
  $\rho_n^{(d)}$.
- `IsDMAC`, `IsMAC`, `IsStrongDMAC`, `IsStrongMAC`, `impactingIndexNat`, `impactingIndex`:
  $d$-MAC and strong $d$-MAC numbers and their impacting indices.
- `fundamentalTriangle`, `IsLatticeIsometry`, `LatticeEquivSphere`: planar fundamental domain
  $\Delta$ and lattice-isometry equivalence of spheres.

## Source correspondence

- `arxiv2.tex` (`arXiv:2609.16081v1`):
  - Section 1: $n$-circles, lattice circles, MAC/non-MAC numbers,
    Conjectures 3 and 4.
  - Section 3: fundamental triangle $\Delta$, lattice-equivalent circles, $R_n$, $\rho_n$.
  - Section 4: decorations and decorated circles.
  - Section 5: strong MAC numbers, impacting index $I_n$, Conjectures 12 and 17.
  - Section 7: $d$-MAC numbers, $R_n^{(d)}$, lattice spheres,
    $d$-impacting index $I_n^{(d)}$, Conjecture 25.
-/

public section

namespace Papers.arxiv_2609_16081

open Metric

/-- Canonical embedding of an integer lattice point `z : Fin d → ℤ` into
`EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def latticePoint (d : ℕ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))

@[simp]
lemma latticePoint_apply (d : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    latticePoint d z i = (z i : ℝ) := by rfl

lemma latticePoint_injective (d : ℕ) : Function.Injective (latticePoint d) := by
  intro z₁ z₂ h
  ext i
  have hi : (z₁ i : ℝ) = (z₂ i : ℝ) := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
  exact Int.cast_injective hi

/-- Every integer lattice point inside `Metric.ball c r` lies in the coordinate box
`Finset.Icc ⌊c i - r⌋ ⌈c i + r⌉`. -/
lemma latticePoint_mem_ball_coord_bounds {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {z : Fin d → ℤ} (hz : latticePoint d z ∈ ball c r) (i : Fin d) :
    z i ∈ Finset.Icc ⌊c i - r⌋ ⌈c i + r⌉ := by
  rw [mem_ball, dist_eq_norm] at hz
  have hcoord : |(z i : ℝ) - c i| ≤ ‖latticePoint d z - c‖ := by
    simpa [latticePoint_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (p := 2) (latticePoint d z - c) i
  have hlt : |(z i : ℝ) - c i| < r := lt_of_le_of_lt hcoord hz
  rw [abs_lt] at hlt
  rw [Finset.mem_Icc]
  exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩

/-- Every integer lattice point on `Metric.sphere c r` lies in the coordinate box
`Finset.Icc ⌊c i - r⌋ ⌈c i + r⌉`. -/
lemma latticePoint_mem_sphere_coord_bounds {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {z : Fin d → ℤ} (hz : latticePoint d z ∈ sphere c r) (i : Fin d) :
    z i ∈ Finset.Icc ⌊c i - r⌋ ⌈c i + r⌉ := by
  rw [mem_sphere, dist_eq_norm] at hz
  have hcoord : |(z i : ℝ) - c i| ≤ ‖latticePoint d z - c‖ := by
    simpa [latticePoint_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (p := 2) (latticePoint d z - c) i
  have hle : |(z i : ℝ) - c i| ≤ r := by linarith
  rw [abs_le] at hle
  rw [Finset.mem_Icc]
  exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩

/-- Bounding coordinate box of integer lattice points in the closed ball of center `c`
and radius `r`. -/
noncomputable def latticeBox (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun i ↦ Finset.Icc ⌊c i - r⌋ ⌈c i + r⌉)

@[simp]
lemma mem_latticeBox_iff {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} {z : Fin d → ℤ} :
    z ∈ latticeBox d c r ↔ ∀ i, z i ∈ Finset.Icc ⌊c i - r⌋ ⌈c i + r⌉ := by
  exact Fintype.mem_piFinset

/-- The finite set of integer lattice points lying strictly inside the `(d - 1)`-sphere
of center `c` and radius `r` in `ℝ^d`. -/
noncomputable def interiorLatticePoints (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Finset (Fin d → ℤ) := by
  classical
  exact (latticeBox d c r).filter (fun z ↦ latticePoint d z ∈ ball c r)

/-- The finite set of decorations (boundary integer lattice points) lying on the `(d - 1)`-sphere
of center `c` and radius `r` in `ℝ^d`. -/
noncomputable def decorations (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Finset (Fin d → ℤ) := by
  classical
  exact (latticeBox d c r).filter (fun z ↦ latticePoint d z ∈ sphere c r)

@[simp]
lemma mem_interiorLatticePoints {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {z : Fin d → ℤ} :
    z ∈ interiorLatticePoints d c r ↔ latticePoint d z ∈ ball c r := by
  classical
  simp only [interiorLatticePoints, latticeBox, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ latticePoint_mem_ball_coord_bounds h i, h⟩⟩

@[simp]
lemma mem_decorations {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {z : Fin d → ℤ} :
    z ∈ decorations d c r ↔ latticePoint d z ∈ sphere c r := by
  classical
  simp only [decorations, latticeBox, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ latticePoint_mem_sphere_coord_bounds h i, h⟩⟩

lemma disjoint_interiorLatticePoints_decorations (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Disjoint (interiorLatticePoints d c r) (decorations d c r) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [mem_interiorLatticePoints, mem_ball] at hz1
  rw [mem_decorations, mem_sphere] at hz2
  linarith

lemma interiorLatticePoints_union_decorations (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (z : Fin d → ℤ) :
    z ∈ interiorLatticePoints d c r ∪ decorations d c r ↔ latticePoint d z ∈ closedBall c r := by
  simp only [Finset.mem_union, mem_interiorLatticePoints, mem_decorations, mem_ball, mem_sphere,
    mem_closedBall]
  exact le_iff_lt_or_eq.symm

/-- A `(d - 1)`-sphere of center `c` and positive radius `r` in `ℝ^d` is `n`-enclosing if it
contains strictly positive radius and encloses exactly `n` interior lattice points. -/
@[expose]
def IsNEnclosing (d n : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Prop :=
  0 < r ∧ (interiorLatticePoints d c r).card = n

/-- A `(d - 1)`-sphere of center `c` and positive radius `r` in `ℝ^d` is a lattice sphere if its
boundary contains at least `d + 1` integer lattice points. -/
@[expose]
def IsLatticeSphere (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Prop :=
  0 < r ∧ d + 1 ≤ (decorations d c r).card

/-- The set of radii `r > 0` realized by `n`-enclosing `(d - 1)`-spheres in `ℝ^d`. -/
@[expose]
def enclosingRadii (d n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ c : EuclideanSpace ℝ (Fin d), IsNEnclosing d n c r}

/-- The set of radii `r > 0` realized by lattice `n`-enclosing `(d - 1)`-spheres in `ℝ^d`. -/
@[expose]
def latticeEnclosingRadii (d n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ c : EuclideanSpace ℝ (Fin d), IsNEnclosing d n c r ∧ IsLatticeSphere d c r}

/-- `R_n^{(d)}`: the `d`-MAC radius of `n` (when `n` is `d`-MAC) or the least upper bound of
radii (`d`-LUBOR) of all `n`-enclosing `(d - 1)`-spheres in `ℝ^d`. -/
@[expose]
noncomputable def lubor (d n : ℕ) : ℝ :=
  sSup (enclosingRadii d n)

/-- `ρ_n^{(d)}`: the radius of the largest lattice `n`-enclosing `(d - 1)`-sphere in `ℝ^d`,
set to `0` if no lattice `n`-enclosing sphere exists. -/
@[expose]
noncomputable def maxLatticeRadius (d n : ℕ) : ℝ :=
  sSup (insert (0 : ℝ) (latticeEnclosingRadii d n))

/-- A non-negative integer `n` is `d`-maximally circlable (`d`-MAC) if there exists a largest
`n`-enclosing `(d - 1)`-sphere in `ℝ^d`. -/
@[expose]
def IsDMAC (d n : ℕ) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin d), IsNEnclosing d n c (lubor d n)

/-- In dimension `d = 2`, `n` is maximally circlable (MAC) iff it is `2`-MAC. -/
@[expose]
def IsMAC (n : ℕ) : Prop :=
  IsDMAC 2 n

/-- A `d`-MAC number `n` is strong if `n + 1` is non-`d`-MAC. -/
@[expose]
def IsStrongDMAC (d n : ℕ) : Prop :=
  IsDMAC d n ∧ ¬ IsDMAC d (n + 1)

/-- In dimension `d = 2`, `n` is a strong MAC number iff `n` is MAC and `n + 1` is non-MAC. -/
@[expose]
def IsStrongMAC (n : ℕ) : Prop :=
  IsStrongDMAC 2 n

/-- For a `d`-MAC integer `n`, the `d`-impacting index `I_n^{(d)}` as a natural number is the
number of consecutive non-`d`-MAC integers immediately following `n`. -/
@[expose]
noncomputable def impactingIndexNat (d n : ℕ) : ℕ :=
  sInf {k : ℕ | IsDMAC d (n + 1 + k)}

/-- The signed `d`-impacting index `I_n^{(d)} ∈ ℤ`: equal to `-1` if `n` is non-`d`-MAC, and
equal to the number of consecutive non-`d`-MAC integers immediately following `n` otherwise. -/
@[expose]
noncomputable def impactingIndex (d n : ℕ) : ℤ := by
  classical
  exact if IsDMAC d n then (impactingIndexNat d n : ℤ) else -1

/-- The planar fundamental triangle `Δ` with vertices `(0, 0)`, `(1/2, 0)`, and `(1/2, 1/2)`. -/
@[expose]
def fundamentalTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ p 0 ≤ 1 / 2}

@[simp]
lemma mem_fundamentalTriangle_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ fundamentalTriangle ↔ 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ p 0 ≤ 1 / 2 := by
  rfl

/-- An isometry `T : ℝ^d ≃ᵢ ℝ^d` is a lattice system isometry if it maps `ℤ^d` onto `ℤ^d`. -/
@[expose]
def IsLatticeIsometry (d : ℕ) (T : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) : Prop :=
  Set.range (T ∘ latticePoint d) = Set.range (latticePoint d)

lemma IsLatticeIsometry_def {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)} :
    IsLatticeIsometry d T ↔ Set.range (T ∘ latticePoint d) = Set.range (latticePoint d) := by
  rfl

/-- Two spheres `(c₁, r₁)` and `(c₂, r₂)` in `ℝ^d` are lattice-equivalent if they have the
same radius and some lattice system isometry sends `c₁` to `c₂`. -/
@[expose]
def LatticeEquivSphere (d : ℕ) (c₁ : EuclideanSpace ℝ (Fin d)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin d)) (r₂ : ℝ) : Prop :=
  r₁ = r₂ ∧ ∃ T : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
    IsLatticeIsometry d T ∧ T c₁ = c₂

/-! ### Open conjectures stated in the source preprint -/

/-- Conjecture: there are infinitely many non-MAC numbers. -/
@[expose]
def NonMACInfinitelyManyConjecture : Prop :=
  Set.Infinite {n : ℕ | ¬ IsMAC n}

/-- Conjecture: there are infinitely many strong MAC numbers. -/
@[expose]
def StrongMACInfinitelyManyConjecture : Prop :=
  Set.Infinite {n : ℕ | IsStrongMAC n}

/-- Conjecture: if every prime factor `p` of a positive
integer `R` satisfies `p ≡ 1 [MOD 4]`, and the circle centered at `(0, 0)` of radius `R` is an
`n_R`-circle, then `n_R` is strong MAC for infinitely many such `R`. -/
@[expose]
def PythagorasStrongMACOddPrimeConjecture : Prop :=
  Set.Infinite {R : ℕ | 1 ≤ R ∧ (∀ p : ℕ, p.Prime → p ∣ R → p % 4 = 1) ∧
    IsStrongMAC (interiorLatticePoints 2 0 (R : ℝ)).card}

/-- The set `𝒫` of positive integers whose prime factors are all `2` or `≡ 1 [MOD 4]`. -/
@[expose]
def pythagoreanHypotenuseSet : Set ℕ :=
  {R : ℕ | 1 ≤ R ∧ ∀ p : ℕ, p.Prime → p ∣ R → p = 2 ∨ p % 4 = 1}

/-- Conjecture: the subset of `R ∈ 𝒫` for which the number
of interior lattice points `n_R` of the origin-centered circle of radius `R` is strong MAC has
positive lower asymptotic density in `𝒫`. -/
@[expose]
def PythagorasStrongMACDensityConjecture : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    δ * ((pythagoreanHypotenuseSet ∩ Set.Icc 1 N).ncard : ℝ) ≤
      (({R ∈ pythagoreanHypotenuseSet ∩ Set.Icc 1 N |
        IsStrongMAC (interiorLatticePoints 2 0 (R : ℝ)).card} : Set ℕ).ncard : ℝ)

/-- Conjecture: for every strong MAC number `n`, any MAC circle
`M_n` has at least `2 * I_n + 4` decorations. -/
@[expose]
def StrongMACDecorLowerBoundConjecture : Prop :=
  ∀ n : ℕ, IsStrongMAC n → ∀ c : EuclideanSpace ℝ (Fin 2),
    IsNEnclosing 2 n c (lubor 2 n) →
      2 * impactingIndexNat 2 n + 4 ≤ (decorations 2 c (lubor 2 n)).card

/-- Conjecture: for every strong MAC number `n`, the number
of decorations on its MAC circle `M_n` is even. -/
@[expose]
def StrongMACDecorEvenConjecture : Prop :=
  ∀ n : ℕ, IsStrongMAC n → ∀ c : EuclideanSpace ℝ (Fin 2),
    IsNEnclosing 2 n c (lubor 2 n) → Even (decorations 2 c (lubor 2 n)).card

/-- Conjecture: every positive integer is realized as the impacting
index `I_n` of some strong MAC number `n ≥ 1`. -/
@[expose]
def SurjectiveImpactingIndexConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ IsStrongMAC n ∧ impactingIndexNat 2 n = k

/-- Conjecture 25(a): for `d ≥ 2` and every `n ≥ 1`, there is an
`n`-enclosing `(d - 1)`-sphere in `ℝ^d` whose `d`-ball volume equals `n`. -/
@[expose]
def ExistsVolNEnclosingSphereConjecture (d : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
    IsNEnclosing d n c r ∧
    (MeasureTheory.volume (ball c r)).toReal = (n : ℝ)

/-- Conjecture 25(b): for `d ≥ 2`, there are infinitely many
non-`d`-MAC numbers. -/
@[expose]
def InfinitelyManyNonDMACConjecture (d : ℕ) : Prop :=
  Set.Infinite {n : ℕ | ¬ IsDMAC d n}

/-- Conjecture 25(c): for `d ≥ 2`, the set of `d`-impacting
indices `{I_n^{(d)} | n ≥ 1}` is infinite. -/
@[expose]
def InfiniteDImpactingIndicesConjecture (d : ℕ) : Prop :=
  Set.Infinite {k : ℕ | ∃ n : ℕ, 1 ≤ n ∧ IsStrongDMAC d n ∧ impactingIndexNat d n = k}

end Papers.arxiv_2609_16081
