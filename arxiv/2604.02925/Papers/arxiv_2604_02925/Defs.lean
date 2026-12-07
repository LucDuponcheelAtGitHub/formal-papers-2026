module

public import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Paper-Wrapping Setup, Definitions, and Diameter Bounds

Core definitions and foundational properties for the three-dimensional solid-wrapping problem
(`wrapping.tex`, Sections 1, 2, and 5):

1. Non-degenerate planar sheets $D \subset \mathbb{R}^2$ (`Papers.arxiv_2604_02925.IsSheet`) and
   compact connected solids $B \subset \mathbb{R}^3$ (`Papers.arxiv_2604_02925.IsSolid`).
2. Topological $1$-Lipschitz wrapping (`Papers.arxiv_2604_02925.WrapsWith`,
   `Papers.arxiv_2604_02925.Wraps`), glued-boundary closed-surface conditions
   (`Papers.arxiv_2604_02925.IsPointwiseBoundaryGlued`, `Papers.arxiv_2604_02925.IsBoundaryGlued`,
   `Papers.arxiv_2604_02925.BoundaryGluedWrapsWith`, `Papers.arxiv_2604_02925.BoundaryGluedWraps`),
   neat wraps (`Papers.arxiv_2604_02925.IsNeatWrap`), and $k$-layered wraps
   (`Papers.arxiv_2604_02925.IsLayeredWrap`).
3. Monotonicity, Euclidean isometry invariance, equivalence between unbounded and finite-interval
   escape paths, the diameter enclosure bound
   `Papers.arxiv_2604_02925.WrapsWith.subset_closedBall_diam`, and well-definedness of
   `Papers.arxiv_2604_02925.maxWrappableVolume` and
   `Papers.arxiv_2604_02925.maxBoundaryGluedWrappableVolume`.

## Main declarations

- `Papers.arxiv_2604_02925.IsSheet`, `Papers.arxiv_2604_02925.IsSolid`,
  `Papers.arxiv_2604_02925.WrapsWith`, `Papers.arxiv_2604_02925.Wraps`,
  `Papers.arxiv_2604_02925.IsPointwiseBoundaryGlued`, `Papers.arxiv_2604_02925.IsBoundaryGlued`,
  `Papers.arxiv_2604_02925.BoundaryGluedWrapsWith`, `Papers.arxiv_2604_02925.BoundaryGluedWraps`,
  `Papers.arxiv_2604_02925.IsNeatWrap`, `Papers.arxiv_2604_02925.IsLayeredWrap`.
- `Papers.arxiv_2604_02925.maxWrappableVolume`, `Papers.arxiv_2604_02925.maxWrappableConvexVolume`,
  `Papers.arxiv_2604_02925.maxBoundaryGluedWrappableVolume`,
  `Papers.arxiv_2604_02925.maxBoundaryGluedWrappableConvexVolume`.
- `Papers.arxiv_2604_02925.isSheet_closedBall`,
  `Papers.arxiv_2604_02925.IsSheet.of_convex_isCompact`,
  `Papers.arxiv_2604_02925.isSolid_closedBall`,
  `Papers.arxiv_2604_02925.IsSolid.of_convex_isCompact`.
- `Papers.arxiv_2604_02925.wrapsWith_iff_bounded_paths`,
  `Papers.arxiv_2604_02925.WrapsWith.subset_closedBall_diam`,
  `Papers.arxiv_2604_02925.Wraps.bddAbove_volume`,
  `Papers.arxiv_2604_02925.BoundaryGluedWraps.bddAbove_volume`,
  `Papers.arxiv_2604_02925.isLayeredWrap_one_iff`.

## Source correspondence

- `wrapping.tex`:
  - Section 1 (`lines 34–55`): planar sheets, topological wrapping, boundary gluing, neat wraps.
  - Section 2 (`lines 61–62`): wrappable volume supremum.
  - Section 5, item 2 (`lines 124–128`): $k$-layered wrapping.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_02925

/-! ### 1. Planar Sheets and Compact Connected Solids -/

/-- A non-degenerate planar sheet of paper $D \subset \mathbb{R}^2$: compact, regular closed
(`closure (interior D) = D`), with connected nonempty interior (ruling out infinitely thin parts
and pinch bottlenecks). -/
structure IsSheet (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  /-- A physical sheet of paper is compact (closed and bounded). -/
  isCompact : IsCompact D
  /-- Every point of the sheet lies in the closure of its interior (no infinitely thin tendrils). -/
  regularClosed : closure (interior D) = D
  /-- The interior is connected and nonempty. -/
  interior_isConnected : IsConnected (interior D)

/-- Membership/field characterization of `Papers.arxiv_2604_02925.IsSheet`. -/
@[grind =]
theorem isSheet_iff (D : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSheet D ↔ IsCompact D ∧ closure (interior D) = D ∧ IsConnected (interior D) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A sheet of paper is closed in $\mathbb{R}^2$. -/
theorem IsSheet.isClosed {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) : IsClosed D :=
  hD.isCompact.isClosed

/-- A sheet of paper is bounded in $\mathbb{R}^2$. -/
theorem IsSheet.isBounded {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    Bornology.IsBounded D :=
  hD.isCompact.isBounded

/-- A sheet of paper has nonempty interior. -/
theorem IsSheet.interior_nonempty {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    (interior D).Nonempty :=
  hD.interior_isConnected.nonempty

/-- A sheet of paper is nonempty. -/
theorem IsSheet.nonempty {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) : D.Nonempty :=
  hD.interior_nonempty.mono interior_subset

/-- A sheet of paper is connected. -/
theorem IsSheet.isConnected {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    IsConnected D := by
  rw [← hD.regularClosed]
  exact hD.interior_isConnected.closure

/-- A sheet of paper has strictly positive planar Lebesgue area. -/
theorem IsSheet.volume_pos {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    0 < volume D :=
  lt_of_lt_of_le (isOpen_interior.measure_pos volume hD.interior_nonempty)
    (measure_mono interior_subset)

/-- A sheet of paper has finite planar Lebesgue area. -/
theorem IsSheet.volume_lt_top {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    volume D < ⊤ :=
  hD.isCompact.measure_lt_top

/-- A sheet of paper has strictly positive finite real area. -/
theorem IsSheet.volume_real_pos {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    0 < volume.real D :=
  ENNReal.toReal_pos hD.volume_pos.ne' hD.volume_lt_top.ne

/-- Every compact convex planar region with nonempty interior is a valid sheet. -/
theorem IsSheet.of_convex_isCompact {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hc : IsCompact D) (hconv : Convex ℝ D) (hint : (interior D).Nonempty) : IsSheet D where
  isCompact := hc
  regularClosed := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint, hc.isClosed.closure_eq]
  interior_isConnected := (hconv.interior.isPathConnected hint).isConnected

/-- Every closed planar disk of positive radius is a valid sheet. -/
theorem isSheet_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    IsSheet (closedBall c r) :=
  IsSheet.of_convex_isCompact (isCompact_closedBall c r) (convex_closedBall c r)
    ⟨c, by rw [interior_closedBall c hr.ne']; exact mem_ball_self hr⟩

/-- A single point in $\mathbb{R}^2$ is not a valid sheet (empty interior). -/
theorem not_isSheet_singleton (c : EuclideanSpace ℝ (Fin 2)) : ¬ IsSheet ({c} : Set _) := by
  intro hD
  obtain ⟨x, hx⟩ := hD.interior_nonempty
  have h1 : volume ({c} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := measure_singleton c
  exact absurd hD.volume_pos (by simp [h1])

/-- Every valid planar sheet has at least two distinct boundary points. -/
theorem IsSheet.frontier_nontrivial {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    ∃ a ∈ frontier D, ∃ b ∈ frontier D, a ≠ b := by
  obtain ⟨c, hc⟩ := hD.interior_nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc)
  obtain ⟨M, hM⟩ := hD.isBounded.subset_closedBall 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [e₀]
  have ray_exit : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
      ∃ t : ℝ, 0 < t ∧ c + t • v ∈ frontier D := by
    intro v hv
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ c + t • v ∈ D}
    have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using interior_subset hc⟩
    have hεS : ε / 2 ∈ S := by
      refine ⟨by positivity, interior_subset (hball ?_)⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hv, mul_one]
      linarith
    have hbdd : BddAbove S := by
      refine ⟨M + ‖c‖, ?_⟩
      rintro t ⟨ht0, htD⟩
      have h1 : ‖c + t • v‖ ≤ M := by
        simpa [dist_zero_right] using mem_closedBall.mp (hM htD)
      have h2 : t ≤ ‖c + t • v‖ + ‖c‖ := by
        have ht_eq : t = ‖t • v‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht0, hv, mul_one]
        calc
          t = ‖(c + t • v) - c‖ := by rw [add_sub_cancel_left, ← ht_eq]
          _ ≤ ‖c + t • v‖ + ‖c‖ := norm_sub_le _ _
      linarith
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter
        (hD.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    let t := sSup S
    have htS : t ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hbdd
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (le_csSup hbdd hεS)
    have hnot_int : c + t • v ∉ interior D := by
      intro hmem
      obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hmem)
      have hmemS : t + δ / 2 ∈ S := by
        refine ⟨by linarith, interior_subset (hδball ?_)⟩
        have hdiff : c + (t + δ / 2) • v - (c + t • v) = (δ / 2) • v := by
          rw [add_smul]; abel
        rw [mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), hv,
          mul_one]
        linarith
      linarith [le_csSup hbdd hmemS]
    exact ⟨t, ht_pos, subset_closure htS.2, hnot_int⟩
  obtain ⟨t₁, ht₁, ha⟩ := ray_exit e₀ he₀_norm
  obtain ⟨t₂, ht₂, hb⟩ := ray_exit (-e₀) (by simpa using he₀_norm)
  refine ⟨c + t₁ • e₀, ha, c + t₂ • (-e₀), hb, ?_⟩
  intro heq
  have hzero : (t₁ + t₂) • e₀ = 0 := by
    have h1 : c + t₁ • e₀ - (c + t₂ • (-e₀)) = (t₁ + t₂) • e₀ := by
      rw [smul_neg, add_smul]; abel
    rw [← h1, heq, sub_self]
  have hnorm := congrArg norm hzero
  rw [norm_smul, he₀_norm, mul_one, norm_zero, Real.norm_of_nonneg (by linarith)] at hnorm
  linarith

/-- A compact connected solid body $B \subset \mathbb{R}^3$. -/
structure IsSolid (B : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The solid is compact. -/
  isCompact : IsCompact B
  /-- The solid is connected (and in particular nonempty). -/
  isConnected : IsConnected B

/-- Membership/field characterization of `Papers.arxiv_2604_02925.IsSolid`. -/
@[grind =]
theorem isSolid_iff (B : Set (EuclideanSpace ℝ (Fin 3))) :
    IsSolid B ↔ IsCompact B ∧ IsConnected B :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A solid is closed in $\mathbb{R}^3$. -/
theorem IsSolid.isClosed {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsSolid B) : IsClosed B :=
  hB.isCompact.isClosed

/-- A solid is bounded in $\mathbb{R}^3$. -/
theorem IsSolid.isBounded {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsSolid B) :
    Bornology.IsBounded B :=
  hB.isCompact.isBounded

/-- A solid is nonempty. -/
theorem IsSolid.nonempty {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsSolid B) : B.Nonempty :=
  hB.isConnected.nonempty

/-- A solid has finite volume in $\mathbb{R}^3$. -/
theorem IsSolid.volume_lt_top {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsSolid B) :
    volume B < ⊤ :=
  hB.isCompact.measure_lt_top

/-- A solid has finite (`≠ ⊤`) volume in $\mathbb{R}^3$. -/
theorem IsSolid.volume_ne_top {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsSolid B) :
    volume B ≠ ⊤ :=
  hB.volume_lt_top.ne

/-- Every compact convex nonempty subset of $\mathbb{R}^3$ is a solid. -/
theorem IsSolid.of_convex_isCompact {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsCompact B) (hconv : Convex ℝ B) (hne : B.Nonempty) : IsSolid B where
  isCompact := hc
  isConnected := (hconv.isPathConnected hne).isConnected

/-- Every closed ball of nonnegative radius in $\mathbb{R}^3$ is a solid. -/
theorem isSolid_closedBall (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    IsSolid (closedBall c r) :=
  IsSolid.of_convex_isCompact (isCompact_closedBall c r) (convex_closedBall c r)
    ⟨c, mem_closedBall_self hr⟩

/-! ### 2. Wrapping Definitions, Boundary Gluing, Neatness, and Multi-Layering -/

/-- A map $f : \mathbb{R}^2 \to \mathbb{R}^3$ realizes a wrap of $B$ by $D$ if $f$ is
$1$-Lipschitz on $D$ and every continuous path from any point of $\partial B$ to infinity meets
$f(D)$. -/
structure WrapsWith (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The paper cannot be stretched or torn ($1$-Lipschitz on $D$). -/
  lipschitz : LipschitzOnWith 1 f D
  /-- Every continuous path from $\partial B$ to infinity intersects $f(D)$. -/
  crosses : ∀ x ∈ frontier B, ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3),
    ContinuousOn γ (Set.Ici 0) → γ 0 = x →
    Tendsto (fun t ↦ ‖γ t‖) atTop atTop →
    ∃ t ∈ Set.Ici (0 : ℝ), γ t ∈ f '' D

/-- Field characterization of `Papers.arxiv_2604_02925.WrapsWith`. -/
@[grind =]
theorem wrapsWith_iff (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    WrapsWith D B f ↔ LipschitzOnWith 1 f D ∧
      ∀ x ∈ frontier B, ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3),
        ContinuousOn γ (Set.Ici 0) → γ 0 = x →
        Tendsto (fun t ↦ ‖γ t‖) atTop atTop →
        ∃ t ∈ Set.Ici (0 : ℝ), γ t ∈ f '' D :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A sheet $D \subset \mathbb{R}^2$ wraps a solid $B \subset \mathbb{R}^3$ if there exists a
$1$-Lipschitz map $f$ realizing `WrapsWith D B f`. -/
def Wraps (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3), WrapsWith D B f

/-- Definitional unfolding of `Papers.arxiv_2604_02925.Wraps`. -/
theorem wraps_def (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3))) :
    Wraps D B ↔ ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3), WrapsWith D B f :=
  Iff.rfl

/-- Every boundary point of $D$ is identified with at least one distinct boundary point of $D$ in
the image of $f$. -/
def IsPointwiseBoundaryGlued (D : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ frontier D, ∃ y ∈ frontier D, y ≠ x ∧ f y = f x

/-- Definitional unfolding of `Papers.arxiv_2604_02925.IsPointwiseBoundaryGlued`. -/
theorem isPointwiseBoundaryGlued_def (D : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    IsPointwiseBoundaryGlued D f ↔
      ∀ x ∈ frontier D, ∃ y ∈ frontier D, y ≠ x ∧ f y = f x :=
  Iff.rfl

/-- A dense subset of $\partial D$ is glued to distinct boundary points under $f$ (permitting
isolated crease vertices). -/
def IsBoundaryGlued (D : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  frontier D ⊆ closure {x ∈ frontier D | ∃ y ∈ frontier D, y ≠ x ∧ f y = f x}

/-- Definitional unfolding of `Papers.arxiv_2604_02925.IsBoundaryGlued`. -/
theorem isBoundaryGlued_def (D : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    IsBoundaryGlued D f ↔
      frontier D ⊆ closure {x ∈ frontier D | ∃ y ∈ frontier D, y ≠ x ∧ f y = f x} :=
  Iff.rfl

/-- Pointwise boundary gluing implies dense boundary gluing. -/
theorem IsPointwiseBoundaryGlued.isBoundaryGlued {D : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (h : IsPointwiseBoundaryGlued D f) : IsBoundaryGlued D f := by
  intro x hx
  exact subset_closure ⟨hx, h x hx⟩

/-- Every constant map on a valid planar sheet is pointwise boundary glued. -/
theorem isPointwiseBoundaryGlued_const {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D)
    (y : EuclideanSpace ℝ (Fin 3)) :
    IsPointwiseBoundaryGlued D (fun _ ↦ y) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hD.frontier_nontrivial
  intro x _
  by_cases hxa : x = a
  · exact ⟨b, hb, by rw [hxa]; exact hab.symm, rfl⟩
  · exact ⟨a, ha, Ne.symm hxa, rfl⟩

/-- Karasev's boundary-glued wrapping relation (`wrapping.tex`, Section 1, lines 46–49):
$f$ realizes a $1$-Lipschitz path-crossing wrap of $B$ by $D$ and glues $\partial D$ to itself in
the image (`IsBoundaryGlued`). -/
structure BoundaryGluedWrapsWith (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- $f$ realizes a $1$-Lipschitz path-crossing wrap of $B$ by $D$. -/
  wrapsWith : WrapsWith D B f
  /-- $\partial D$ is glued to itself in the image. -/
  boundaryGlued : IsBoundaryGlued D f

/-- Field characterization of `Papers.arxiv_2604_02925.BoundaryGluedWrapsWith`. -/
@[grind =]
theorem boundaryGluedWrapsWith_iff (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    BoundaryGluedWrapsWith D B f ↔ WrapsWith D B f ∧ IsBoundaryGlued D f :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Construct `BoundaryGluedWrapsWith` from `WrapsWith` and `IsPointwiseBoundaryGlued`. -/
theorem BoundaryGluedWrapsWith.of_pointwise {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hw : WrapsWith D B f) (hg : IsPointwiseBoundaryGlued D f) :
    BoundaryGluedWrapsWith D B f :=
  ⟨hw, hg.isBoundaryGlued⟩

/-- A sheet $D \subset \mathbb{R}^2$ boundary-glued wraps a solid $B \subset \mathbb{R}^3$ if
there exists a $1$-Lipschitz boundary-glued map $f$ realizing `BoundaryGluedWrapsWith D B f`. -/
def BoundaryGluedWraps (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3), BoundaryGluedWrapsWith D B f

/-- Definitional unfolding of `Papers.arxiv_2604_02925.BoundaryGluedWraps`. -/
theorem boundaryGluedWraps_def (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3))) :
    BoundaryGluedWraps D B ↔
      ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3), BoundaryGluedWrapsWith D B f :=
  Iff.rfl

/-- Every boundary-glued wrap is in particular a path-crossing wrap (`Wraps`). -/
theorem BoundaryGluedWraps.wraps {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))} (h : BoundaryGluedWraps D B) : Wraps D B :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.wrapsWith⟩

/-- A wrap $f$ of $B$ by $D$ is *neat* if every point of $\partial B$ contacts a unique point of
$D$ and the $2$-dimensional surface area of $\partial B$ equals the planar area of $D$. -/
structure IsNeatWrap (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- $f$ realizes a wrap of $B$ by $D$. -/
  wrapsWith : WrapsWith D B f
  /-- Every point on $\partial B$ is in contact with exactly one point of $D$. -/
  uniqueContact : ∀ y ∈ frontier B, ∃! x ∈ D, f x = y
  /-- Surface area of $\partial B$ equals the planar area of $D$. -/
  areaEq : μHE[2] (frontier B) = volume D

/-- Field characterization of `Papers.arxiv_2604_02925.IsNeatWrap`. -/
@[grind =]
theorem isNeatWrap_iff (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    IsNeatWrap D B f ↔ WrapsWith D B f ∧
      (∀ y ∈ frontier B, ∃! x ∈ D, f x = y) ∧ μHE[2] (frontier B) = volume D :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A map $f$ is a *$k$-layered wrap* of $B$ by $D$ if $f$ is $1$-Lipschitz on $D$ and $D$
contains $k$ pairwise disjoint layers each crossed by every path from $\partial B$ to infinity. -/
structure IsLayeredWrap (k : ℕ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- $f$ is $1$-Lipschitz on the whole sheet $D$. -/
  lipschitz : LipschitzOnWith 1 f D
  /-- $D$ splits into $k$ pairwise disjoint subsheets each obstructing every escape path. -/
  exists_layers : ∃ layers : Fin k → Set (EuclideanSpace ℝ (Fin 2)),
    Pairwise (fun i j ↦ Disjoint (layers i) (layers j)) ∧
    (∀ i, layers i ⊆ D) ∧
    ∀ i, ∀ x ∈ frontier B, ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn γ (Set.Ici 0) → γ 0 = x →
      Tendsto (fun t ↦ ‖γ t‖) atTop atTop →
      ∃ t ∈ Set.Ici (0 : ℝ), γ t ∈ f '' (layers i)

/-- Field characterization of `Papers.arxiv_2604_02925.IsLayeredWrap`. -/
@[grind =]
theorem isLayeredWrap_iff (k : ℕ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (B : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    IsLayeredWrap k D B f ↔ LipschitzOnWith 1 f D ∧
      ∃ layers : Fin k → Set (EuclideanSpace ℝ (Fin 2)),
        Pairwise (fun i j ↦ Disjoint (layers i) (layers j)) ∧
        (∀ i, layers i ⊆ D) ∧
        ∀ i, ∀ x ∈ frontier B, ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3),
          ContinuousOn γ (Set.Ici 0) → γ 0 = x →
          Tendsto (fun t ↦ ‖γ t‖) atTop atTop →
          ∃ t ∈ Set.Ici (0 : ℝ), γ t ∈ f '' (layers i) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The supremum of volumes of compact connected solids wrappable by $D$. -/
noncomputable def maxWrappableVolume (D : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)), IsSolid B ∧ Wraps D B ∧ volume.real B = v}

/-- Definitional unfolding of `Papers.arxiv_2604_02925.maxWrappableVolume`. -/
theorem maxWrappableVolume_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    maxWrappableVolume D =
      sSup {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B ∧ Wraps D B ∧ volume.real B = v} := by
  unfold maxWrappableVolume; rfl

/-- The supremum of volumes of convex compact connected solids wrappable by $D$. -/
noncomputable def maxWrappableConvexVolume (D : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
    IsSolid B ∧ Convex ℝ B ∧ Wraps D B ∧ volume.real B = v}

/-- Definitional unfolding of `Papers.arxiv_2604_02925.maxWrappableConvexVolume`. -/
theorem maxWrappableConvexVolume_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    maxWrappableConvexVolume D =
      sSup {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B ∧ Convex ℝ B ∧ Wraps D B ∧ volume.real B = v} := by
  unfold maxWrappableConvexVolume; rfl

/-- The supremum of volumes of compact connected solids boundary-glued wrappable by $D$. -/
noncomputable def maxBoundaryGluedWrappableVolume
    (D : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
    IsSolid B ∧ BoundaryGluedWraps D B ∧ volume.real B = v}

/-- Definitional unfolding of `Papers.arxiv_2604_02925.maxBoundaryGluedWrappableVolume`. -/
theorem maxBoundaryGluedWrappableVolume_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    maxBoundaryGluedWrappableVolume D =
      sSup {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B ∧ BoundaryGluedWraps D B ∧ volume.real B = v} := by
  unfold maxBoundaryGluedWrappableVolume; rfl

/-- The supremum of volumes of convex compact connected solids boundary-glued wrappable by $D$. -/
noncomputable def maxBoundaryGluedWrappableConvexVolume
    (D : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
    IsSolid B ∧ Convex ℝ B ∧ BoundaryGluedWraps D B ∧ volume.real B = v}

/-- Definitional unfolding of
`Papers.arxiv_2604_02925.maxBoundaryGluedWrappableConvexVolume`. -/
theorem maxBoundaryGluedWrappableConvexVolume_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    maxBoundaryGluedWrappableConvexVolume D =
      sSup {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B ∧ Convex ℝ B ∧ BoundaryGluedWraps D B ∧ volume.real B = v} := by
  unfold maxBoundaryGluedWrappableConvexVolume; rfl

/-! ### 3. Structural Lemmas, Path Equivalence, and Diameter Enclosure -/

/-- Enlarging the sheet preserves `WrapsWith`. -/
theorem WrapsWith.mono_sheet {D₁ D₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hsub : D₁ ⊆ D₂) (hf2 : LipschitzOnWith 1 f D₂) (h1 : WrapsWith D₁ B f) :
    WrapsWith D₂ B f where
  lipschitz := hf2
  crosses x hx γ hcont h0 hlim := by
    obtain ⟨t, ht, hmem⟩ := h1.crosses x hx γ hcont h0 hlim
    exact ⟨t, ht, image_mono hsub hmem⟩

/-- If $f$ is $1$-Lipschitz on $D$ and $f(D)$ contains $\partial B$, then $f$ wraps $B$. -/
theorem WrapsWith.of_frontier_subset {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hlip : LipschitzOnWith 1 f D) (hfront : frontier B ⊆ f '' D) :
    WrapsWith D B f where
  lipschitz := hlip
  crosses x hx γ _ h0 _ := ⟨0, le_rfl, by rw [h0]; exact hfront hx⟩

/-- Any continuous escape path starting at any point $x \in B$ (not only on $\partial B$) of a
wrapped compact solid $B$ intersects $f(D)$. -/
theorem WrapsWith.crosses_of_mem {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hB : IsCompact B) (hw : WrapsWith D B f) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ B)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hcont : ContinuousOn γ (Set.Ici 0))
    (h0 : γ 0 = x) (hlim : Tendsto (fun t ↦ ‖γ t‖) atTop atTop) :
    ∃ t ∈ Set.Ici (0 : ℝ), γ t ∈ f '' D := by
  let S : Set ℝ := {t ∈ Set.Ici (0 : ℝ) | γ t ∈ B}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by rwa [h0]⟩
  have hbdd : BddAbove S := by
    obtain ⟨R, hRB⟩ := hB.isBounded.subset_closedBall 0
    rw [Filter.tendsto_atTop_atTop] at hlim
    obtain ⟨T, hT⟩ := hlim (R + 1)
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have h1 : R + 1 ≤ ‖γ t‖ := hT t (le_of_lt (lt_of_le_of_lt (le_max_left T 0) hgt))
    have h2 : ‖γ t‖ ≤ R := by simpa [dist_zero_right] using hRB ht.2
    linarith
  let t0 : ℝ := sSup S
  have ht0_nonneg : 0 ≤ t0 := le_csSup hbdd h0S
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Ici hB.isClosed
  have ht0_memS : t0 ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hbdd
  have ht0_front : γ t0 ∈ frontier B := by
    refine ⟨subset_closure ht0_memS.2, ?_⟩
    intro hint
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    obtain ⟨δ, hδ, hγδ⟩ := Metric.continuousWithinAt_iff.mp (hcont t0 ht0_nonneg) ε hε
    let t1 : ℝ := t0 + δ / 2
    have ht1_nonneg : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht1_dist : dist t1 t0 < δ := by
      dsimp only [t1]
      rw [Real.dist_eq, show t0 + δ / 2 - t0 = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      linarith
    have ht1_mem : t1 ∈ S := ⟨ht1_nonneg, hball (hγδ ht1_nonneg ht1_dist)⟩
    have hle : t1 ≤ t0 := le_csSup hbdd ht1_mem
    dsimp only [t1] at hle
    linarith
  let γ' : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ γ (t0 + s)
  have hcont' : ContinuousOn γ' (Set.Ici 0) :=
    hcont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
      mem_Ici.mpr (by linarith [mem_Ici.mp hs])
  have hlim' : Tendsto (fun s ↦ ‖γ' s‖) atTop atTop :=
    hlim.comp (tendsto_atTop_add_const_left _ t0 tendsto_id)
  obtain ⟨s, hs, hmem⟩ := hw.crosses (γ t0) ht0_front γ' hcont' (by simp [γ']) hlim'
  have hs0 : 0 ≤ s := mem_Ici.mp hs
  exact ⟨t0 + s, mem_Ici.mpr (by linarith), hmem⟩

/-- If $f$ wraps a compact solid $B$ and $B' \subseteq B$ is closed, then $f$ also wraps $B'$. -/
theorem WrapsWith.of_subset_closed {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B B' : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hB : IsCompact B) (hB' : IsClosed B') (hsub : B' ⊆ B) (hw : WrapsWith D B f) :
    WrapsWith D B' f where
  lipschitz := hw.lipschitz
  crosses x hx γ hcont h0 hlim :=
    hw.crosses_of_mem hB (x := x) (hsub (hB'.frontier_subset hx)) (γ := γ) hcont h0 hlim

/-- Composing a wrap with ambient Euclidean isometries on $\mathbb{R}^2$ and $\mathbb{R}^3$
yields a wrap of the transformed solid by the preimage sheet. -/
theorem WrapsWith.isometry_comp {D₁ D₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (e2 : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (e3 : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    (hD : e2 '' D₁ = D₂) (hB : e3 '' B₁ = B₂) (hw : WrapsWith D₂ B₂ f) :
    WrapsWith D₁ B₁ (e3.symm ∘ f ∘ e2) where
  lipschitz := by
    have he2 : LipschitzOnWith 1 e2 D₁ := e2.isometry.lipschitzWith.lipschitzOnWith
    have he3 : LipschitzWith 1 e3.symm := e3.symm.isometry.lipschitzWith
    have hcomp := he3.comp_lipschitzOnWith (hw.lipschitz.comp he2 (by
      intro x hx; rw [← hD]; exact mem_image_of_mem _ hx))
    simpa [one_mul, Function.comp_assoc] using hcomp
  crosses x hx γ hcont h0 hlim := by
    have hx2 : e3 x ∈ frontier B₂ := by
      rw [← hB]
      change e3.toHomeomorph x ∈ frontier (e3.toHomeomorph '' B₁)
      rw [← e3.toHomeomorph.image_frontier]
      exact mem_image_of_mem _ hx
    have hcont2 : ContinuousOn (e3 ∘ γ) (Set.Ici 0) := e3.continuous.comp_continuousOn hcont
    have hlim2 : Tendsto (fun t ↦ ‖(e3 ∘ γ) t‖) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop] at hlim ⊢
      intro b
      obtain ⟨T, hT⟩ := hlim (b + ‖e3 0‖)
      refine ⟨T, fun t ht ↦ ?_⟩
      have h1 : b + ‖e3 0‖ ≤ ‖γ t‖ := hT t ht
      have he3_dist : dist (e3 (γ t)) (e3 0) = ‖γ t‖ := by rw [e3.dist_eq, dist_zero_right]
      have hsub : ‖γ t‖ ≤ ‖e3 (γ t)‖ + ‖e3 0‖ := by
        rw [← he3_dist, dist_eq_norm]
        exact norm_sub_le (e3 (γ t)) (e3 0)
      change b ≤ ‖e3 (γ t)‖
      linarith
    obtain ⟨t, ht, y, hyD₂, hy_eq⟩ := hw.crosses (e3 x) hx2 (e3 ∘ γ) hcont2 (by simp [h0]) hlim2
    rw [← hD] at hyD₂
    obtain ⟨u, huD₁, rfl⟩ := hyD₂
    refine ⟨t, ht, u, huD₁, ?_⟩
    change e3.symm (f (e2 u)) = γ t
    rw [hy_eq, Function.comp_apply, e3.symm_apply_apply]

/-- Equivalence between unbounded escape paths and unit-interval paths exiting any ball strictly
containing $f(D)$. -/
theorem wrapsWith_iff_bounded_paths {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hlip : LipschitzOnWith 1 f D) {R : ℝ} (hR : 0 < R)
    (himg : f '' D ⊆ Metric.ball 0 R) :
    WrapsWith D B f ↔ ∀ x ∈ frontier B, ∀ σ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn σ (Set.Icc 0 1) → σ 0 = x → R ≤ ‖σ 1‖ →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, σ t ∈ f '' D := by
  constructor
  · intro hw x hx σ hcont h0 hR1
    let clamp : ℝ → ℝ := fun t ↦ min (max t 0) 1
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc 0 1 := fun t ↦
      ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ σ (clamp t) + (max t 1 - 1) • σ 1
    have hcont_γ : ContinuousOn γ (Set.Ici 0) :=
      ((hcont.comp_continuous
        ((continuous_id.max continuous_const).min continuous_const) hclamp_mem).add
        (((continuous_id.max continuous_const).sub continuous_const).smul
          continuous_const)).continuousOn
    have hγ0 : γ 0 = x := by simp [γ, clamp, h0]
    have hlim_γ : Tendsto (fun t ↦ ‖γ t‖) atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
      refine ⟨max 1 (M / R + 1), fun t ht ↦ ?_⟩
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have hclamp1 : clamp t = 1 := by
        simp [clamp, max_eq_left (zero_le_one.trans ht1), min_eq_right ht1]
      have hγ_eq : γ t = t • σ 1 := by
        simp only [γ, hclamp1, max_eq_left ht1]
        rw [sub_smul, one_smul]
        abel
      rw [hγ_eq, norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht1)]
      have hM : M / R + 1 ≤ t := (le_max_right _ _).trans ht
      have h1 : M + R ≤ t * R := by
        have hMR : M ≤ (t - 1) * R := by
          calc M = (M / R) * R := by field_simp [hR.ne']
            _ ≤ (t - 1) * R := mul_le_mul_of_nonneg_right (by linarith) hR.le
        linarith
      calc M ≤ t * R := by linarith
        _ ≤ t * ‖σ 1‖ := mul_le_mul_of_nonneg_left hR1 (zero_le_one.trans ht1)
    obtain ⟨t, ht0, hmem⟩ := hw.crosses x hx γ hcont_γ hγ0 hlim_γ
    have ht1 : t ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : 1 ≤ t := hgt.le
      have hclamp1 : clamp t = 1 := by
        simp [clamp, max_eq_left (zero_le_one.trans h1), min_eq_right h1]
      have hγ_eq : γ t = t • σ 1 := by
        simp only [γ, hclamp1, max_eq_left h1]
        rw [sub_smul, one_smul]
        abel
      have hnorm : R ≤ ‖γ t‖ := by
        rw [hγ_eq, norm_smul, Real.norm_of_nonneg (zero_le_one.trans h1)]
        calc R = 1 * R := (one_mul R).symm
          _ ≤ t * ‖σ 1‖ := mul_le_mul h1 hR1 hR.le (zero_le_one.trans h1)
      have hlt : ‖γ t‖ < R := by simpa [mem_ball, dist_zero_right] using himg hmem
      linarith
    have hclamp_t : clamp t = t := by
      simp [clamp, max_eq_left (mem_Ici.mp ht0), min_eq_left ht1]
    have hγ_eq_t : γ t = σ t := by
      simp [γ, hclamp_t, max_eq_right ht1]
    exact ⟨t, ⟨ht0, ht1⟩, by rwa [← hγ_eq_t]⟩
  · intro h
    refine ⟨hlip, fun x hx γ hcont h0 hlim ↦ ?_⟩
    rw [Filter.tendsto_atTop_atTop] at hlim
    obtain ⟨T, hT⟩ := hlim R
    let T1 : ℝ := max T 1
    have hT1_pos : 0 < T1 := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
    let σ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ γ (s * T1)
    have hcontσ : ContinuousOn σ (Set.Icc 0 1) :=
      hcont.comp (continuous_id.mul continuous_const).continuousOn fun s hs ↦
        show 0 ≤ s * T1 from mul_nonneg hs.1 hT1_pos.le
    obtain ⟨s, hs, hmem⟩ := h x hx σ hcontσ (by simp [σ, h0])
      (by simpa [σ] using hT T1 (le_max_left T 1))
    exact ⟨s * T1, mul_nonneg hs.1 hT1_pos.le, hmem⟩

/-- Every $1$-Lipschitz image of a bounded set $D$ lies inside the closed ball of radius
$\mathrm{diam}(D)$ around any image point $p_0 \in f(D)$. -/
theorem image_subset_closedBall_diam {D : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hDbdd : Bornology.IsBounded D) (hlip : LipschitzOnWith 1 f D)
    {d₀ : EuclideanSpace ℝ (Fin 2)} (hd₀ : d₀ ∈ D) :
    f '' D ⊆ Metric.closedBall (f d₀) (Metric.diam D) := by
  rintro _ ⟨d, hd, rfl⟩
  rw [Metric.mem_closedBall]
  calc dist (f d) (f d₀)
      ≤ ((1 : NNReal) : ℝ) * dist d d₀ := hlip.dist_le_mul d hd d₀ hd₀
    _ = dist d d₀ := by simp
    _ ≤ Metric.diam D := Metric.dist_le_diam_of_mem hDbdd hd hd₀

/-- **Diameter enclosure bound**: if a bounded sheet $D$ wraps a compact solid $B$ via $f$,
then $B$ lies inside the closed ball of radius $\mathrm{diam}(D)$ centered at any image point
$f(d_0)$ ($d_0 \in D$). -/
theorem WrapsWith.subset_closedBall_diam {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hDbdd : Bornology.IsBounded D) (hB : IsCompact B) (hw : WrapsWith D B f)
    {d₀ : EuclideanSpace ℝ (Fin 2)} (hd₀ : d₀ ∈ D) :
    B ⊆ Metric.closedBall (f d₀) (Metric.diam D) := by
  intro x hx
  by_contra hx_out
  rw [Metric.mem_closedBall, not_le] at hx_out
  have hdiam_nonneg : 0 ≤ Metric.diam D := Metric.diam_nonneg
  have hpos : 0 < dist x (f d₀) := lt_of_le_of_lt hdiam_nonneg hx_out
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ x + t • (x - f d₀)
  have hcont : ContinuousOn γ (Set.Ici 0) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hlim : Tendsto (fun t ↦ ‖γ t‖) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
    have hnorm_pos : 0 < ‖x - f d₀‖ := by simpa [dist_eq_norm] using hpos
    refine ⟨max 0 ((M + ‖f d₀‖) / ‖x - f d₀‖), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have hγ_sub : γ t - f d₀ = (1 + t) • (x - f d₀) := by
      simp only [γ]
      rw [add_sub_right_comm, add_smul, one_smul]
    have h1 : M + ‖f d₀‖ ≤ t * ‖x - f d₀‖ :=
      (div_le_iff₀ hnorm_pos).mp ((le_max_right _ _).trans ht)
    have h2 : M + ‖f d₀‖ ≤ ‖γ t - f d₀‖ := by
      rw [hγ_sub, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    linarith [norm_sub_le (γ t) (f d₀)]
  obtain ⟨t, ht, d, hd, hfd⟩ := hw.crosses_of_mem hB hx hcont (by simp [γ]) hlim
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hdist_le : dist (f d) (f d₀) ≤ Metric.diam D :=
    image_subset_closedBall_diam hDbdd hw.lipschitz hd₀ (mem_image_of_mem f hd)
  have hγ_sub : γ t - f d₀ = (1 + t) • (x - f d₀) := by
    simp only [γ]
    rw [add_sub_right_comm, add_smul, one_smul]
  have hdist_ge : dist x (f d₀) ≤ dist (γ t) (f d₀) := by
    rw [dist_eq_norm, dist_eq_norm, hγ_sub, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  rw [← hfd] at hdist_ge
  linarith

/-- Any solid wrappable by a sheet $D$ has volume bounded by the closed ball of radius
$\mathrm{diam}(D)$. -/
theorem Wraps.volume_real_le_of_isSheet {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsSheet D) (hB : IsSolid B) (hw : Wraps D B) :
    volume.real B ≤ (4 * Real.pi / 3) * (Metric.diam D) ^ 3 := by
  obtain ⟨f, hwf⟩ := hw
  obtain ⟨d₀, hd₀⟩ := hD.nonempty
  have hsub := hwf.subset_closedBall_diam hD.isBounded hB.isCompact hd₀
  have hle : volume B ≤ volume (Metric.closedBall (f d₀) (Metric.diam D)) := measure_mono hsub
  have hball_ne_top : volume (Metric.closedBall (f d₀) (Metric.diam D)) ≠ ⊤ :=
    (isCompact_closedBall (f d₀) (Metric.diam D)).measure_lt_top.ne
  have hreal : (volume B).toReal ≤ (volume (Metric.closedBall (f d₀) (Metric.diam D))).toReal :=
    ENNReal.toReal_mono hball_ne_top hle
  rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal Metric.diam_nonneg, ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [Measure.real_def]
  linarith

/-- Every sheet $D$ wraps the origin singleton `{0}`, witnessing nonemptiness of the wrappable
volume set. -/
theorem Wraps.singleton_zero {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsSheet D) : Wraps D ({0} : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨fun _ ↦ 0, ?_, ?_⟩
  · exact LipschitzWith.const' 0 |>.lipschitzOnWith
  · intro x hx γ _ h0 _
    have hx0 : x = 0 := by
      have : x ∈ closure ({0} : Set (EuclideanSpace ℝ (Fin 3))) := frontier_subset_closure hx
      simpa [isClosed_singleton.closure_eq] using this
    obtain ⟨d₀, hd₀⟩ := hD.nonempty
    exact ⟨0, le_rfl, d₀, hd₀, by simp [h0, hx0]⟩

/-- The set of volumes of compact connected solids wrappable by a sheet $D$ is bounded above. -/
theorem Wraps.bddAbove_volume {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    BddAbove {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B ∧ Wraps D B ∧ volume.real B = v} :=
  ⟨(4 * Real.pi / 3) * (Metric.diam D) ^ 3, by
    rintro v ⟨B, hB, hw, rfl⟩
    exact hw.volume_real_le_of_isSheet hD hB⟩

/-- The set of volumes of compact connected solids wrappable by a sheet $D$ is nonempty. -/
theorem Wraps.nonempty_volumeSet {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B ∧ Wraps D B ∧ volume.real B = v}.Nonempty := by
  refine ⟨0, {0}, ?_, Wraps.singleton_zero hD, ?_⟩
  · exact ⟨isCompact_singleton, isConnected_singleton⟩
  · simp [Measure.real_def]

/-- The volume of any wrappable solid is bounded above by `maxWrappableVolume D`. -/
theorem Wraps.volume_real_le_maxWrappableVolume {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsSheet D) (hB : IsSolid B) (hw : Wraps D B) :
    volume.real B ≤ maxWrappableVolume D := by
  rw [maxWrappableVolume_def]
  exact le_csSup (Wraps.bddAbove_volume hD) ⟨B, hB, hw, rfl⟩

/-- `maxWrappableConvexVolume D` is bounded above by `maxWrappableVolume D`. -/
theorem maxWrappableConvexVolume_le_maxWrappableVolume {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsSheet D) :
    maxWrappableConvexVolume D ≤ maxWrappableVolume D := by
  rw [maxWrappableConvexVolume_def, maxWrappableVolume_def]
  refine csSup_le ?_ ?_
  · refine ⟨0, {0}, ⟨isCompact_singleton, isConnected_singleton⟩, convex_singleton 0,
      Wraps.singleton_zero hD, by simp [Measure.real_def]⟩
  · rintro v ⟨B, hB, _, hw, rfl⟩
    exact le_csSup (Wraps.bddAbove_volume hD) ⟨B, hB, hw, rfl⟩

/-- Ambient Euclidean isometries preserve `IsBoundaryGlued`. -/
theorem IsBoundaryGlued.isometry_comp {D₁ D₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (e2 : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (e3 : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    (hD : e2 '' D₁ = D₂) (hg : IsBoundaryGlued D₂ f) :
    IsBoundaryGlued D₁ (e3.symm ∘ f ∘ e2) := by
  intro x hx
  have hfront : e2.toHomeomorph '' frontier D₁ = frontier D₂ := by
    rw [← hD]
    exact e2.toHomeomorph.image_frontier D₁
  have hx2 : e2 x ∈ frontier D₂ := by
    rw [← hfront]
    exact mem_image_of_mem _ hx
  have hx_cl := hg hx2
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {u ∈ frontier D₁ | ∃ v ∈ frontier D₁, v ≠ u ∧ (e3.symm ∘ f ∘ e2) v = (e3.symm ∘ f ∘ e2) u}
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {u ∈ frontier D₂ | ∃ v ∈ frontier D₂, v ≠ u ∧ f v = f u}
  have himg_S : e2.toHomeomorph '' S₁ = S₂ := by
    ext z
    constructor
    · rintro ⟨u, ⟨hu, v, hv, hvu, huv_eq⟩, rfl⟩
      refine ⟨hfront ▸ mem_image_of_mem _ hu, e2 v, hfront ▸ mem_image_of_mem _ hv,
        fun h ↦ hvu (e2.injective h), ?_⟩
      exact e3.symm.injective (by simpa [Function.comp_apply] using huv_eq)
    · rintro ⟨hz, w, hw, hwz, hw_eq⟩
      have hz' : e2.symm z ∈ frontier D₁ := by
        rw [← hfront] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        simpa using hu
      have hw' : e2.symm w ∈ frontier D₁ := by
        rw [← hfront] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        simpa using hv
      refine ⟨e2.symm z, ⟨hz', e2.symm w, hw', fun h ↦ hwz (e2.symm.injective h), ?_⟩,
        by simp⟩
      simp [Function.comp_apply, hw_eq]
  have hcl : e2.toHomeomorph '' closure S₁ = closure S₂ := by
    rw [← himg_S]
    exact e2.toHomeomorph.image_closure S₁
  have hx_hcl : e2.toHomeomorph x ∈ closure S₂ := hx_cl
  rw [← hcl] at hx_hcl
  obtain ⟨u, hu, hu_eq⟩ := hx_hcl
  have hux : u = x := e2.toHomeomorph.injective hu_eq
  rwa [← hux]

/-- If $f$ boundary-glued wraps a compact solid $B$ and $B' \subseteq B$ is closed, then $f$ also
boundary-glued wraps $B'$. -/
theorem BoundaryGluedWrapsWith.of_subset_closed {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B B' : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hB : IsCompact B) (hB' : IsClosed B') (hsub : B' ⊆ B)
    (hw : BoundaryGluedWrapsWith D B f) :
    BoundaryGluedWrapsWith D B' f where
  wrapsWith := hw.wrapsWith.of_subset_closed hB hB' hsub
  boundaryGlued := hw.boundaryGlued

/-- Composing a boundary-glued wrap with ambient Euclidean isometries on $\mathbb{R}^2$ and
$\mathbb{R}^3$ yields a boundary-glued wrap of the transformed solid by the preimage sheet. -/
theorem BoundaryGluedWrapsWith.isometry_comp {D₁ D₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (e2 : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (e3 : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    (hD : e2 '' D₁ = D₂) (hB : e3 '' B₁ = B₂) (hw : BoundaryGluedWrapsWith D₂ B₂ f) :
    BoundaryGluedWrapsWith D₁ B₁ (e3.symm ∘ f ∘ e2) where
  wrapsWith := hw.wrapsWith.isometry_comp e2 e3 hD hB
  boundaryGlued := hw.boundaryGlued.isometry_comp e2 e3 hD

/-- Any solid boundary-glued wrappable by a sheet $D$ has volume bounded by the closed ball of
radius $\mathrm{diam}(D)$. -/
theorem BoundaryGluedWraps.volume_real_le_of_isSheet {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsSheet D) (hB : IsSolid B) (hw : BoundaryGluedWraps D B) :
    volume.real B ≤ (4 * Real.pi / 3) * (Metric.diam D) ^ 3 :=
  hw.wraps.volume_real_le_of_isSheet hD hB

/-- Every sheet $D$ boundary-glued wraps the origin singleton `{0}`, witnessing nonemptiness of the
boundary-glued wrappable volume set. -/
theorem BoundaryGluedWraps.singleton_zero {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsSheet D) : BoundaryGluedWraps D ({0} : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨fun _ ↦ 0, ?_, (isPointwiseBoundaryGlued_const hD 0).isBoundaryGlued⟩
  refine ⟨LipschitzWith.const' 0 |>.lipschitzOnWith, fun x hx γ _ h0 _ ↦ ?_⟩
  have hx0 : x = 0 := by
    have : x ∈ closure ({0} : Set (EuclideanSpace ℝ (Fin 3))) := frontier_subset_closure hx
    simpa [isClosed_singleton.closure_eq] using this
  obtain ⟨d₀, hd₀⟩ := hD.nonempty
  exact ⟨0, le_rfl, d₀, hd₀, by simp [h0, hx0]⟩

/-- The set of volumes of compact connected solids boundary-glued wrappable by a sheet $D$ is
bounded above. -/
theorem BoundaryGluedWraps.bddAbove_volume {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    BddAbove {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B ∧ BoundaryGluedWraps D B ∧ volume.real B = v} :=
  ⟨(4 * Real.pi / 3) * (Metric.diam D) ^ 3, by
    rintro v ⟨B, hB, hw, rfl⟩
    exact hw.volume_real_le_of_isSheet hD hB⟩

/-- The set of volumes of compact connected solids boundary-glued wrappable by a sheet $D$ is
nonempty. -/
theorem BoundaryGluedWraps.nonempty_volumeSet
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    {v : ℝ | ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B ∧ BoundaryGluedWraps D B ∧ volume.real B = v}.Nonempty := by
  refine ⟨0, {0}, ⟨isCompact_singleton, isConnected_singleton⟩,
    BoundaryGluedWraps.singleton_zero hD, by simp [Measure.real_def]⟩

/-- The volume of any boundary-glued wrappable solid is bounded above by
`maxBoundaryGluedWrappableVolume D`. -/
theorem BoundaryGluedWraps.volume_real_le_maxVolume {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsSheet D) (hB : IsSolid B) (hw : BoundaryGluedWraps D B) :
    volume.real B ≤ maxBoundaryGluedWrappableVolume D := by
  rw [maxBoundaryGluedWrappableVolume_def]
  exact le_csSup (BoundaryGluedWraps.bddAbove_volume hD) ⟨B, hB, hw, rfl⟩

/-- `maxBoundaryGluedWrappableVolume D` is bounded above by `maxWrappableVolume D`. -/
theorem maxBoundaryGluedWrappableVolume_le_maxWrappableVolume
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    maxBoundaryGluedWrappableVolume D ≤ maxWrappableVolume D := by
  rw [maxBoundaryGluedWrappableVolume_def, maxWrappableVolume_def]
  refine csSup_le (BoundaryGluedWraps.nonempty_volumeSet hD) ?_
  rintro v ⟨B, hB, hw, rfl⟩
  exact le_csSup (Wraps.bddAbove_volume hD) ⟨B, hB, hw.wraps, rfl⟩

/-- `maxBoundaryGluedWrappableConvexVolume D` is bounded above by
`maxBoundaryGluedWrappableVolume D`. -/
theorem maxBoundaryGluedWrappableConvexVolume_le_maxBoundaryGluedWrappableVolume
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    maxBoundaryGluedWrappableConvexVolume D ≤ maxBoundaryGluedWrappableVolume D := by
  rw [maxBoundaryGluedWrappableConvexVolume_def, maxBoundaryGluedWrappableVolume_def]
  refine csSup_le ?_ ?_
  · refine ⟨0, {0}, ⟨isCompact_singleton, isConnected_singleton⟩, convex_singleton 0,
      BoundaryGluedWraps.singleton_zero hD, by simp [Measure.real_def]⟩
  · rintro v ⟨B, hB, _, hw, rfl⟩
    exact le_csSup (BoundaryGluedWraps.bddAbove_volume hD) ⟨B, hB, hw, rfl⟩

/-! ### 4. Basic Properties of $k$-Layered Wraps -/

/-- Every $1$-Lipschitz map on $D$ is vacuously a $0$-layered wrap. -/
theorem isLayeredWrap_zero {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hlip : LipschitzOnWith 1 f D) : IsLayeredWrap 0 D B f where
  lipschitz := hlip
  exists_layers := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- A $1$-layered wrap coincides with `Papers.arxiv_2604_02925.WrapsWith`. -/
theorem isLayeredWrap_one_iff {D : Set (EuclideanSpace ℝ (Fin 2))}
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} :
    IsLayeredWrap 1 D B f ↔ WrapsWith D B f := by
  constructor
  · intro h
    obtain ⟨layers, _, hsub, hcross⟩ := h.exists_layers
    refine ⟨h.lipschitz, fun x hx γ hcont h0 hlim ↦ ?_⟩
    obtain ⟨t, ht, y, hy, hy_eq⟩ := hcross 0 x hx γ hcont h0 hlim
    exact ⟨t, ht, y, hsub 0 hy, hy_eq⟩
  · intro hw
    refine ⟨hw.lipschitz, fun _ ↦ D, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)),
      fun _ ↦ subset_rfl, fun _ ↦ hw.crosses⟩

/-- A $k$-layered wrap is also an $m$-layered wrap for every $m \le k$. -/
theorem IsLayeredWrap.of_le {m k : ℕ} (hmk : m ≤ k)
    {D : Set (EuclideanSpace ℝ (Fin 2))} {B : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hk : IsLayeredWrap k D B f) : IsLayeredWrap m D B f where
  lipschitz := hk.lipschitz
  exists_layers := by
    obtain ⟨layers, hdisj, hsub, hcross⟩ := hk.exists_layers
    refine ⟨fun i ↦ layers (Fin.castLE hmk i), ?_, fun i ↦ hsub _, fun i ↦ hcross _⟩
    intro i j hij
    exact hdisj (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))

/-- Every $k$-layered wrap with $k \ge 1$ is in particular a wrap (`WrapsWith`). -/
theorem IsLayeredWrap.wrapsWith {k : ℕ} (hk : 1 ≤ k)
    {D : Set (EuclideanSpace ℝ (Fin 2))} {B : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (h : IsLayeredWrap k D B f) : WrapsWith D B f :=
  isLayeredWrap_one_iff.mp (h.of_le hk)

end Papers.arxiv_2604_02925
