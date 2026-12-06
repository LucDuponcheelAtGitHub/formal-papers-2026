module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "First integrals of dense
   hard-ball gases", arXiv:2608.29694v1, https://arxiv.org/abs/2608.29694v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2608_29694.PolynomialContinuation
public import Papers.arxiv_2608_29694.PolytopeGeometry

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Basic
import Papers.arxiv_2608_29694.OrthogonalInvariants

/-!
# Birkhoff Billiards in Polytopes and Polynomial-in-Momentum First Integrals

Formalizes Section 3 and Theorem 1 of Gleb Smirnov's *First integrals of dense hard-ball gases*
(`arXiv:2608.29694`): Birkhoff billiard trajectories in polytope unions with elastic specular
reflection at regular facet boundary points, polynomial-in-momentum first integrals, conservation of
kinetic energy, Lemma 2 on global facet reflection symmetry of the polynomial continuation,
Theorem 1 on position-independence and $O(d)$ / reflection-group invariance, and a concrete
non-convex L-shaped polytope witness. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29694».IsRegularFacetPoint`,
  `Papers.«arxiv-2608.29694».IsBirkhoffTrajectoryPartition`,
  `Papers.«arxiv-2608.29694».BirkhoffTrajectory`,
  `Papers.«arxiv-2608.29694».IsBirkhoffFirstIntegral`: regular boundary collision points,
  piecewise-linear Birkhoff trajectories in `interior K`, and first integrals.
* `Papers.«arxiv-2608.29694».birkhoffKineticEnergy`,
  `Papers.«arxiv-2608.29694».isBirkhoffFirstIntegral_kineticEnergy`: kinetic energy and proof that
  it is a polynomial-in-momentum Birkhoff billiard first integral.
* `Papers.«arxiv-2608.29694».birkhoff_facet_reflection_symmetry`: Lemma 2 on global affine/linear
  facet reflection symmetry of the polynomial continuation.
* Theorem 1: `birkhoff_firstIntegral_position_independent`,
  `birkhoff_firstIntegral_facetReflectionGroup_invariant`, and
  `birkhoff_firstIntegral_eq_poly_kineticEnergy_of_facetReflectionGroup_eq_top`.
* `Papers.«arxiv-2608.29694».lShapePolytope`,
  `Papers.«arxiv-2608.29694».isPolytopeUnion_lShapePolytope`,
  `Papers.«arxiv-2608.29694».not_convex_lShapePolytope`: non-convex L-shaped polytope witness in
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `main.tex` (`arXiv:2608.29694`):
  - Section 1 (lines 111--159, Theorem 1): `IsRegularFacetPoint`,
    `IsBirkhoffTrajectoryPartition`, `BirkhoffTrajectory`, `IsBirkhoffFirstIntegral`,
    `birkhoffKineticEnergy`, `isBirkhoffFirstIntegral_kineticEnergy`,
    `birkhoff_firstIntegral_position_independent`,
    `birkhoff_firstIntegral_facetReflectionGroup_invariant`,
    `birkhoff_firstIntegral_eq_poly_kineticEnergy_of_facetReflectionGroup_eq_top`.
  - Section 3 (lines 396--571, Lemma 2 and proof of Theorem 1):
    `birkhoff_facet_reflection_symmetry` and chamber reduction + Motzkin--Schoenberg walk
    application in Theorem 1.
-/

public section
noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2608_29694

/-! ### 1. Birkhoff Billiard Dynamics, Trajectories, and First Integrals -/

section Dynamics

/-- A point `x` is a regular facet boundary point of `K` along `{y | ⟪n, y⟫_ℝ = c}` with unit
normal `n` if `‖n‖ = 1`, `x ∈ K`, `⟪n, x⟫_ℝ = c`, and `K` coincides with the closed half-space
`{y | ⟪n, y⟫_ℝ ≤ c}` on some open ball `Metric.ball x ε` (`ε > 0`). -/
@[expose]
def IsRegularFacetPoint {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖n‖ = 1 ∧ x ∈ K ∧ ⟪n, x⟫_ℝ = c ∧
    ∃ ε > 0, Metric.ball x ε ∩ K = Metric.ball x ε ∩ {y | ⟪n, y⟫_ℝ ≤ c}

/-- Definitional unfolding of `IsRegularFacetPoint`. -/
theorem isRegularFacetPoint_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsRegularFacetPoint K n c x =
      (‖n‖ = 1 ∧ x ∈ K ∧ ⟪n, x⟫_ℝ = c ∧
        ∃ ε > 0, Metric.ball x ε ∩ K = Metric.ball x ε ∩ {y | ⟪n, y⟫_ℝ ≤ c}) :=
  rfl

/-- Characterization of `IsRegularFacetPoint`. -/
@[simp, grind =]
theorem isRegularFacetPoint_iff {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsRegularFacetPoint K n c x ↔
      ‖n‖ = 1 ∧ x ∈ K ∧ ⟪n, x⟫_ℝ = c ∧
        ∃ ε > 0, Metric.ball x ε ∩ K = Metric.ball x ε ∩ {y | ⟪n, y⟫_ℝ ≤ c} :=
  Iff.rfl

/-- A regular facet point exists on `{y | ⟪n, y⟫_ℝ = c}` if and only if `{y | ⟪n, y⟫_ℝ = c}` is
a facet hyperplane of `K`. -/
theorem isFacetHyperplane_iff_exists_regularFacetPoint {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (n : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsFacetHyperplane K n c ↔ ∃ x, IsRegularFacetPoint K n c x := by
  refine ⟨fun ⟨hn, x, hxK, hxc, ε, hε, hball⟩ ↦ ⟨x, hn, hxK, hxc, ε, hε, hball⟩, ?_⟩
  rintro ⟨x, hn, hxK, hxc, ε, hε, hball⟩
  exact ⟨hn, x, hxK, hxc, ε, hε, hball⟩

/-- A regular facet point lies on a facet hyperplane of `K`, hence has nonzero normal `n`. -/
theorem IsRegularFacetPoint.isFacetHyperplane {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d)} {c : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularFacetPoint K n c x) : IsFacetHyperplane K n c :=
  ⟨hx.1, x, hx.2.1, hx.2.2.1, hx.2.2.2⟩

/-- The normal vector of a regular facet point is nonzero. -/
theorem IsRegularFacetPoint.normal_ne_zero {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d)} {c : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularFacetPoint K n c x) : n ≠ 0 :=
  hx.isFacetHyperplane.normal_ne_zero

/-- Partition witness for a piecewise-linear Birkhoff billiard trajectory `(q, p)` on `[a, b]`
inside `K` with `k ≥ 1` free-flight segments in `interior K` and elastic specular reflections
`v_{r+1} = hyperplaneReflection n hn v_r` at regular facet boundary points `q(t_{r+1})`. -/
@[expose]
def IsBirkhoffTrajectoryPartition {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (a b : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (t : Fin (k + 1) → ℝ) (v : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ k ∧ StrictMono t ∧ t 0 = a ∧ t (Fin.last k) = b ∧ ContinuousOn q (Set.Icc a b) ∧
    (∀ r : Fin k,
      (∀ s ∈ Set.Ioo (t r.castSucc) (t r.succ), q s ∈ interior K ∧ p s = v r) ∧
      (∀ s ∈ Set.Icc (t r.castSucc) (t r.succ),
        q s = q (t r.castSucc) + (s - t r.castSucc) • v r)) ∧
    (∀ r : Fin (k - 1),
      let r₀ : Fin k := ⟨r.val, by omega⟩
      let r₁ : Fin k := ⟨r.val + 1, by omega⟩
      let node : Fin (k + 1) := ⟨r.val + 1, by omega⟩
      ∃ (n : EuclideanSpace ℝ (Fin d)) (hn : n ≠ 0) (c : ℝ),
        IsRegularFacetPoint K n c (q (t node)) ∧
          v r₁ = EuclideanGeometry.hyperplaneReflection n hn (v r₀))

/-- A curve `(q, p)` on `[a, b]` is a Birkhoff billiard trajectory in `K` if it admits a finite
partition into free-flight segments in `interior K` separated by elastic specular reflections at
regular facet points. -/
@[expose]
def BirkhoffTrajectory {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (a b : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 1) → ℝ) (v : Fin k → EuclideanSpace ℝ (Fin d)),
    IsBirkhoffTrajectoryPartition K a b q p k t v

/-- Characterization of `BirkhoffTrajectory`. -/
theorem birkhoffTrajectory_iff {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (a b : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin d)) :
    BirkhoffTrajectory K a b q p ↔
      ∃ (k : ℕ) (t : Fin (k + 1) → ℝ) (v : Fin k → EuclideanSpace ℝ (Fin d)),
        IsBirkhoffTrajectoryPartition K a b q p k t v :=
  Iff.rfl

/-- A phase-space function `f(q, p)` is a Birkhoff billiard first integral on `K` if it is
constant along the union of open free-flight intervals of every Birkhoff trajectory in `K`. -/
@[expose]
def IsBirkhoffFirstIntegral {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (a b : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (t : Fin (k + 1) → ℝ)
    (v : Fin k → EuclideanSpace ℝ (Fin d)),
    IsBirkhoffTrajectoryPartition K a b q p k t v →
      ∀ s₁ ∈ (⋃ r : Fin k, Set.Ioo (t r.castSucc) (t r.succ)),
        ∀ s₂ ∈ (⋃ r : Fin k, Set.Ioo (t r.castSucc) (t r.succ)),
          f (q s₁) (p s₁) = f (q s₂) (p s₂)

/-- Definitional unfolding of `IsBirkhoffFirstIntegral`. -/
theorem isBirkhoffFirstIntegral_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBirkhoffFirstIntegral K f =
      (∀ (a b : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (t : Fin (k + 1) → ℝ)
        (v : Fin k → EuclideanSpace ℝ (Fin d)),
        IsBirkhoffTrajectoryPartition K a b q p k t v →
          ∀ s₁ ∈ (⋃ r : Fin k, Set.Ioo (t r.castSucc) (t r.succ)),
            ∀ s₂ ∈ (⋃ r : Fin k, Set.Ioo (t r.castSucc) (t r.succ)),
              f (q s₁) (p s₁) = f (q s₂) (p s₂)) :=
  rfl

/-- Characterization of `IsBirkhoffFirstIntegral`. -/
theorem isBirkhoffFirstIntegral_iff {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBirkhoffFirstIntegral K f ↔
      ∀ (a b : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (t : Fin (k + 1) → ℝ)
        (v : Fin k → EuclideanSpace ℝ (Fin d)),
        IsBirkhoffTrajectoryPartition K a b q p k t v →
          ∀ s₁ ∈ (⋃ r : Fin k, Set.Ioo (t r.castSucc) (t r.succ)),
            ∀ s₂ ∈ (⋃ r : Fin k, Set.Ioo (t r.castSucc) (t r.succ)),
              f (q s₁) (p s₁) = f (q s₂) (p s₂) :=
  Iff.rfl

/-- Kinetic energy `(1 / 2) * ‖p‖ ^ 2` of a single point particle with momentum `p`. -/
@[expose]
def birkhoffKineticEnergy {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖p‖ ^ 2

/-- Definitional unfolding of `birkhoffKineticEnergy`. -/
theorem birkhoffKineticEnergy_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    birkhoffKineticEnergy p = (1 / 2 : ℝ) * ‖p‖ ^ 2 :=
  rfl

/-- `birkhoffKineticEnergy` is polynomial in momentum on every set `U`. -/
theorem isPolyInMomentum_birkhoffKineticEnergy {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) :
    IsPolyInMomentum U (fun _ p ↦ birkhoffKineticEnergy p) := by
  let Q : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) * ∑ i : Fin d, MvPolynomial.X i ^ 2
  refine ⟨Q.totalDegree, fun _ ↦ Q, fun _ _ ↦ le_rfl, fun _ _ p ↦ ?_⟩
  dsimp only
  rw [birkhoffKineticEnergy_def, EuclideanSpace.real_norm_sq_eq]
  simp [Q, evalEuclidPoly_def, Finset.mul_sum]

/-- `birkhoffKineticEnergy` is a Birkhoff billiard first integral on every domain `K`. -/
theorem isBirkhoffFirstIntegral_kineticEnergy {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsBirkhoffFirstIntegral K (fun _ p ↦ birkhoffKineticEnergy p) := by
  intro a b q p k t v htraj s₁ hs₁ s₂ hs₂
  rcases Set.mem_iUnion.mp hs₁ with ⟨r₁, hr₁⟩
  rcases Set.mem_iUnion.mp hs₂ with ⟨r₂, hr₂⟩
  have hstep : ∀ (r : ℕ) (hr : r < k),
      birkhoffKineticEnergy (v ⟨r, hr⟩) = birkhoffKineticEnergy (v ⟨0, htraj.1⟩) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      have hr' : r < k := by omega
      rw [← ih hr']
      rcases htraj.2.2.2.2.2.2 ⟨r, by omega⟩ with ⟨n, hn, _, _, hv⟩
      simp only [birkhoffKineticEnergy, hv, LinearIsometryEquiv.norm_map]
  dsimp only
  rw [(htraj.2.2.2.2.2.1 r₁).1 s₁ hr₁ |>.2, (htraj.2.2.2.2.2.1 r₂).1 s₂ hr₂ |>.2]
  have h1 := hstep r₁.val r₁.isLt
  have h2 := hstep r₂.val r₂.isLt
  simp only [Fin.eta] at h1 h2
  rw [h1, h2]

/-- A Birkhoff billiard first integral `f` satisfies the free-flight equation on `interior K`. -/
theorem satisfiesFreeFlightOn_of_isBirkhoffFirstIntegral {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBirkhoffFirstIntegral K f) :
    SatisfiesFreeFlightOn (interior K) f := by
  intro q₀ hq₀ p₀ t₀ hseg
  rcases eq_or_ne t₀ 0 with rfl | ht₀
  · simp
  · have hq₁ : q₀ + t₀ • p₀ ∈ interior K := by
      simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
    have hcont_seg : Continuous (fun s : ℝ ↦ q₀ + s • p₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), q₀ + s • p₀ ∈ interior K :=
      hcont_seg.continuousAt.eventually (by simpa using isOpen_interior.mem_nhds hq₀)
    have h1_nhds : ∀ᶠ s in 𝓝 t₀, q₀ + s • p₀ ∈ interior K :=
      hcont_seg.continuousAt.eventually (by simpa using isOpen_interior.mem_nhds hq₁)
    obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.mp h0_nhds
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp h1_nhds
    let δ : ℝ := min δ₀ δ₁ / 2
    have hδ : 0 < δ := by positivity
    let a : ℝ := if 0 < t₀ then -δ else t₀ - δ
    let b : ℝ := if 0 < t₀ then t₀ + δ else δ
    have ha_lt_0 : a < 0 := by dsimp [a]; split_ifs with ht <;> linarith
    have ht_lt_b : t₀ < b := by dsimp [b]; split_ifs with ht <;> linarith
    have ha_lt_t : a < t₀ := by dsimp [a]; split_ifs with ht <;> linarith
    have h0_lt_b : 0 < b := by dsimp [b]; split_ifs with ht <;> linarith
    have hab : a < b := lt_trans ha_lt_0 h0_lt_b
    let q : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ q₀ + s • p₀
    let p : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ p₀
    let t : Fin 2 → ℝ := ![a, b]
    let v : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ p₀
    have ht_mono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i; exact hab
    have hmem_int : ∀ s ∈ Set.Ioo a b, q s ∈ interior K := by
      intro s hs
      by_cases hs0 : |s| < δ₀
      · exact hball₀ s (by simpa [Real.dist_eq, sub_zero] using hs0)
      · by_cases hst : |s - t₀| < δ₁
        · exact hball₁ s (by simpa [Real.dist_eq] using hst)
        · have hδ_le₀ : δ < δ₀ := by dsimp [δ]; linarith [min_le_left δ₀ δ₁]
          have hδ_le₁ : δ < δ₁ := by dsimp [δ]; linarith [min_le_right δ₀ δ₁]
          have hs_between : (0 < t₀ ∧ 0 ≤ s ∧ s ≤ t₀) ∨ (t₀ < 0 ∧ t₀ ≤ s ∧ s ≤ 0) := by
            dsimp [a, b] at hs
            split_ifs at hs with ht
            · left; refine ⟨ht, ?_, ?_⟩
              · by_contra hlt
                exact hs0 (abs_lt.mpr ⟨by linarith [hs.1], by linarith⟩)
              · by_contra hlt
                exact hst (abs_lt.mpr ⟨by linarith, by linarith [hs.2]⟩)
            · right; refine ⟨lt_of_le_of_ne (not_lt.mp ht) ht₀, ?_, ?_⟩
              · by_contra hlt
                exact hst (abs_lt.mpr ⟨by linarith [hs.1], by linarith⟩)
              · by_contra hlt
                exact hs0 (abs_lt.mpr ⟨by linarith, by linarith [hs.2]⟩)
          let u : ℝ := s / t₀
          have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
            rcases hs_between with ⟨ht, h1, h2⟩ | ⟨ht, h1, h2⟩
            · exact ⟨div_nonneg h1 ht.le, (div_le_one ht).mpr h2⟩
            · exact ⟨div_nonneg_of_nonpos h2 ht.le,
                (div_le_one_of_neg ht).mpr (by linarith)⟩
          have hqu : q₀ + (u * t₀) • p₀ = q s := by
            have hut : u * t₀ = s := div_mul_cancel₀ s ht₀
            rw [hut]
          simpa [hqu] using hseg u hu_mem
    have htraj : IsBirkhoffTrajectoryPartition K a b q p 1 t v := by
      refine ⟨le_rfl, ht_mono, rfl, rfl, hcont_seg.continuousOn, fun r ↦ ?_, fun r ↦ Fin.elim0 r⟩
      fin_cases r
      refine ⟨fun s hs ↦ ⟨hmem_int s hs, rfl⟩, fun s _ ↦ ?_⟩
      change q₀ + s • p₀ = (q₀ + a • p₀) + (s - a) • p₀
      module
    have h0_mem : (0 : ℝ) ∈ ⋃ r : Fin 1, Set.Ioo (t r.castSucc) (t r.succ) :=
      Set.mem_iUnion.mpr ⟨0, ha_lt_0, h0_lt_b⟩
    have ht_mem : t₀ ∈ ⋃ r : Fin 1, Set.Ioo (t r.castSucc) (t r.succ) :=
      Set.mem_iUnion.mpr ⟨0, ha_lt_t, ht_lt_b⟩
    have heq := hf a b q p 1 t v htraj t₀ ht_mem 0 h0_mem
    simpa [q, p] using heq

end Dynamics

/-! ### 2. Lemma 2: Facet Reflection Symmetry of the Polynomial Continuation -/

section ReflectionLemma

private lemma eval_aeval_mvPoly {σ τ : Type*} (g : σ → MvPolynomial τ ℝ)
    (P : MvPolynomial σ ℝ) (x : τ → ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun s ↦ MvPolynomial.eval x (g s)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P₁ s h₁ => simp [h₁]

private lemma hyperplaneReflection_eq_of_norm_one {d : ℕ}
    {n : EuclideanSpace ℝ (Fin d)} (hn1 : ‖n‖ = 1) (hn : n ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanGeometry.hyperplaneReflection n hn v = v - (2 * ⟪n, v⟫_ℝ) • n := by
  rw [EuclideanGeometry.hyperplaneReflection_apply, hn1, one_pow, div_one]

private lemma affineHyperplaneReflect_eq_of_norm_one {d : ℕ}
    {n : EuclideanSpace ℝ (Fin d)} (hn1 : ‖n‖ = 1) (hn : n ≠ 0) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    affineHyperplaneReflect n hn c q = q - (2 * (⟪n, q⟫_ℝ - c)) • n := by
  rw [affineHyperplaneReflect_apply, hn1, one_pow, div_one]

private lemma free_flight_reflection_identity {d : ℕ}
    {n : EuclideanSpace ℝ (Fin d)} (hn : n ≠ 0) (hn1 : ‖n‖ = 1) (c : ℝ)
    (q p : EuclideanSpace ℝ (Fin d)) (hnp : ⟪n, p⟫_ℝ ≠ 0) :
    let t := (c - ⟪n, q⟫_ℝ) / ⟪n, p⟫_ℝ
    q + t • p - t • EuclideanGeometry.hyperplaneReflection n hn p =
      affineHyperplaneReflect n hn c q := by
  intro t
  rw [hyperplaneReflection_eq_of_norm_one hn1 hn p,
    affineHyperplaneReflect_eq_of_norm_one hn1 hn c q]
  have ht : t * (2 * ⟪n, p⟫_ℝ) = 2 * (c - ⟪n, q⟫_ℝ) := by
    dsimp [t]
    field_simp [hnp]
  calc
    q + t • p - t • (p - (2 * ⟪n, p⟫_ℝ) • n)
      = q + (t * (2 * ⟪n, p⟫_ℝ)) • n := by module
    _ = q + (2 * (c - ⟪n, q⟫_ℝ)) • n := by rw [ht]
    _ = q - (2 * (⟪n, q⟫_ℝ - c)) • n := by module

private lemma tendsto_evalJointEuclidPoly_line {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ evalJointEuclidPoly P (x + u m • v) v)
      atTop (𝓝 (evalJointEuclidPoly P x v)) := by
  have hx_tend : Tendsto (fun m : ℕ ↦ (x + u m • v, v)) atTop (𝓝 (x, v)) :=
    Filter.Tendsto.prodMk_nhds
      (by simpa [zero_smul, add_zero] using
        (tendsto_const_nhds (x := x)).add (hu.smul tendsto_const_nhds))
      tendsto_const_nhds
  simpa [Function.comp_def] using ((continuous_evalJointEuclidPoly P).tendsto (x, v)).comp hx_tend

private lemma evalJointEuclidPoly_reflection_at_regular_point {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : IsBirkhoffFirstIntegral K f)
    {P : MvPolynomial (Fin d ⊕ Fin d) ℝ}
    (hP : ∀ q ∈ interior K, ∀ p, f q p = evalJointEuclidPoly P q p)
    {n : EuclideanSpace ℝ (Fin d)} (hn : n ≠ 0) {c : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularFacetPoint K n c x)
    {p : EuclideanSpace ℝ (Fin d)} (hnp : 0 < ⟪n, p⟫_ℝ) :
    evalJointEuclidPoly P x (EuclideanGeometry.hyperplaneReflection n hn p) =
      evalJointEuclidPoly P x p := by
  rcases hx with ⟨hn1, hxK, hxc, ε, hε, hball⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = EuclideanGeometry.hyperplaneReflection n hn p := ⟨_, rfl⟩
  rw [← hp']
  have hp'_norm : ‖p'‖ = ‖p‖ := hp'.symm ▸ LinearIsometryEquiv.norm_map _ p
  have hp_pos : 0 < ‖p‖ := by
    by_contra hle
    have hp0 : p = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg p))
    rw [hp0, inner_zero_right] at hnp
    exact lt_irrefl 0 hnp
  have hinner_p' : ⟪n, p'⟫_ℝ = -⟪n, p⟫_ℝ := by
    rw [hp', hyperplaneReflection_eq_of_norm_one hn1 hn, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn1, one_pow, mul_one]
    ring
  have hball_int : Metric.ball x ε ∩ {y | ⟪n, y⟫_ℝ < c} ⊆ interior K := by
    refine interior_maximal ?_ (Metric.isOpen_ball.inter
      (isOpen_lt (innerSL ℝ n).continuous continuous_const))
    intro y ⟨hyb, hylt⟩
    have hy_half : y ∈ Metric.ball x ε ∩ {y | ⟪n, y⟫_ℝ ≤ c} := ⟨hyb, le_of_lt (by simpa using hylt)⟩
    rw [← hball] at hy_half
    exact hy_half.2
  let δ : ℝ := ε / (2 * ‖p‖)
  have hδ : 0 < δ := by positivity
  let q : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    if s ≤ 0 then x + s • p else x + s • p'
  let p_traj : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    if s ≤ 0 then p else p'
  let t_part : Fin 3 → ℝ := ![-δ, 0, δ]
  let v_part : Fin 2 → EuclideanSpace ℝ (Fin d) := ![p, p']
  have hq_cont : Continuous q := by
    have hc (v : EuclideanSpace ℝ (Fin d)) : Continuous fun s : ℝ ↦ x + s • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hleft : ContinuousOn q (Set.Iic 0) :=
      (hc p).continuousOn.congr fun s hs ↦ by simp [q, show s ≤ 0 from hs]
    have hright : ContinuousOn q (Set.Ici 0) :=
      (hc p').continuousOn.congr fun s hs ↦ by
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with rfl | hpos
        · simp [q]
        · simp [q, not_le.mpr hpos]
    rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ici 0 by
      ext s; exact ⟨fun _ ↦ le_total s 0, fun _ ↦ trivial⟩]
    exact ContinuousOn.union_of_isClosed hleft hright isClosed_Iic isClosed_Ici
  have hmono : StrictMono t_part := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · change -δ < 0; linarith
    · change (0 : ℝ) < δ; exact hδ
  have hq_mem_left : ∀ s ∈ Set.Ioo (-δ) 0, q s ∈ interior K := by
    intro s hs
    have hsle : s ≤ 0 := hs.2.le
    rw [show q s = x + s • p by simp [q, hsle]]
    refine hball_int ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have habs : |s| < δ := abs_lt.mpr ⟨hs.1, by linarith [hs.2]⟩
      calc
        |s| * ‖p‖ < δ * ‖p‖ := mul_lt_mul_of_pos_right habs hp_pos
        _ = ε / 2 := by dsimp [δ]; field_simp [hp_pos.ne']
        _ < ε := half_lt_self hε
    · change ⟪n, x + s • p⟫_ℝ < c
      rw [inner_add_right, real_inner_smul_right, hxc]
      linarith [mul_neg_of_neg_of_pos hs.2 hnp]
  have hq_mem_right : ∀ s ∈ Set.Ioo 0 δ, q s ∈ interior K := by
    intro s hs
    have hsgt : ¬ s ≤ 0 := not_le.mpr hs.1
    rw [show q s = x + s • p' by simp [q, hsgt]]
    refine hball_int ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        hp'_norm]
      have habs : |s| < δ := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
      calc
        |s| * ‖p‖ < δ * ‖p‖ := mul_lt_mul_of_pos_right habs hp_pos
        _ = ε / 2 := by dsimp [δ]; field_simp [hp_pos.ne']
        _ < ε := half_lt_self hε
    · change ⟪n, x + s • p'⟫_ℝ < c
      rw [inner_add_right, real_inner_smul_right, hxc, hinner_p']
      linarith [mul_neg_of_pos_of_neg hs.1 (neg_neg_of_pos hnp)]
  have htraj : IsBirkhoffTrajectoryPartition K (-δ) δ q p_traj 2 t_part v_part := by
    refine ⟨by norm_num, hmono, rfl, rfl, hq_cont.continuousOn, fun r ↦ ?_, fun r ↦ ?_⟩
    · fin_cases r
      · refine ⟨fun s hs ↦ ⟨hq_mem_left s hs, ?_⟩, fun s hs ↦ ?_⟩
        · have hsle : s ≤ 0 := hs.2.le
          simp [p_traj, v_part, hsle]
        · have hsle : s ≤ 0 := hs.2
          have hδle : -δ ≤ 0 := by linarith
          have hqs : q s = x + s • p := by simp [q, hsle]
          have hqt : q (-δ) = x + (-δ) • p := by simp [q, hδle]
          change q s = q (-δ) + (s - (-δ)) • p
          rw [hqs, hqt]
          module
      · refine ⟨fun s hs ↦ ⟨hq_mem_right s hs, ?_⟩, fun s hs ↦ ?_⟩
        · have hsgt : ¬ s ≤ 0 := not_le.mpr hs.1
          simp [p_traj, v_part, hsgt]
        · change q s = q 0 + (s - 0) • p'
          have h0_eq : q 0 = x := by simp [q]
          rw [h0_eq, sub_zero]
          rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs.1) with rfl | hpos
          · simp [q]
          · simp [q, not_le.mpr hpos]
    · fin_cases r
      have hnode0 : t_part 1 = 0 := rfl
      have hq0 : q (t_part 1) = x := by simp [hnode0, q]
      refine ⟨n, hn, c, ?_, ?_⟩
      · simpa [hq0] using ⟨hn1, hxK, hxc, ε, hε, hball⟩
      · exact hp'
  have hval_eq : ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      evalJointEuclidPoly P (x + s • p') p' = evalJointEuclidPoly P (x + (-s) • p) p := by
    intro s hs
    have hs1 : s ∈ ⋃ r : Fin 2, Set.Ioo (t_part r.castSucc) (t_part r.succ) :=
      Set.mem_iUnion.mpr ⟨1, by simpa [t_part] using hs⟩
    have hs2 : -s ∈ ⋃ r : Fin 2, Set.Ioo (t_part r.castSucc) (t_part r.succ) :=
      Set.mem_iUnion.mpr ⟨0, by simpa [t_part] using ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
    have heq := hf_int (-δ) δ q p_traj 2 t_part v_part htraj s hs1 (-s) hs2
    have hq1 : q s ∈ interior K := hq_mem_right s hs
    have hq2 : q (-s) ∈ interior K := hq_mem_left (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hsgt : ¬ s ≤ 0 := not_le.mpr hs.1
    have hsle : -s ≤ 0 := by linarith [hs.1]
    rw [hP (q s) hq1 (p_traj s), hP (q (-s)) hq2 (p_traj (-s))] at heq
    simpa [q, p_traj, hsgt, hsle] using heq
  let seq : ℕ → ℝ := fun m ↦ (δ / 2) / ((m : ℝ) + 1)
  have hdiv_tend : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_rhs := tendsto_evalJointEuclidPoly_line P x p (by simpa using hdiv_tend.neg)
  have hlim_lhs := tendsto_evalJointEuclidPoly_line P x p' hdiv_tend
  have hseq_eq : (fun m : ℕ ↦ evalJointEuclidPoly P (x + seq m • p') p') =
      fun m : ℕ ↦ evalJointEuclidPoly P (x + (-seq m) • p) p := by
    funext m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hs_pos : 0 < seq m := div_pos (half_pos hδ) hm_pos
    have hs_lt : seq m < δ := by
      dsimp [seq]
      rw [div_lt_iff₀ hm_pos]
      nlinarith
    exact hval_eq (seq m) ⟨hs_pos, hs_lt⟩
  rw [hseq_eq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma evalJointEuclidPoly_reflection_at_hyperplane {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : IsBirkhoffFirstIntegral K f)
    {P : MvPolynomial (Fin d ⊕ Fin d) ℝ}
    (hP : ∀ q ∈ interior K, ∀ p, f q p = evalJointEuclidPoly P q p)
    {n : EuclideanSpace ℝ (Fin d)} (hn : n ≠ 0) {c : ℝ}
    (hfacet : IsFacetHyperplane K n c)
    (x p : EuclideanSpace ℝ (Fin d)) (hx : ⟪n, x⟫_ℝ = c) :
    evalJointEuclidPoly P x (EuclideanGeometry.hyperplaneReflection n hn p) =
      evalJointEuclidPoly P x p := by
  classical
  rcases hfacet with ⟨hn1, x₀, hx₀K, hx₀c, ε, hε, hball⟩
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    exact hn (Subsingleton.elim n 0)
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
    ⟨by simp; omega⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin d)) (d - 1) hn
  let basisH : Fin (d - 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ (b i : EuclideanSpace ℝ (Fin d))
  have hbasisH_orth : ∀ i, ⟪n, basisH i⟫_ℝ = 0 := fun i ↦ by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2
  have hx_decomp (y : EuclideanSpace ℝ (Fin d)) (hy : ⟪n, y⟫_ℝ = c) :
      ∃ a : Fin (d - 1) → ℝ, y = x₀ + ∑ i : Fin (d - 1), a i • basisH i := by
    have hy_orth : y - x₀ ∈ (ℝ ∙ n)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hy, hx₀c, sub_self]
    refine ⟨fun i ↦ b.repr ⟨y - x₀, hy_orth⟩ i, ?_⟩
    have hsum : (⟨y - x₀, hy_orth⟩ : (ℝ ∙ n)ᗮ) = ∑ i : Fin (d - 1),
        (b.repr ⟨y - x₀, hy_orth⟩).ofLp i • b i := (b.sum_repr ⟨y - x₀, hy_orth⟩).symm
    have hval := congrArg Subtype.val hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
    have hadd : y = x₀ + (y - x₀) := (add_sub_cancel x₀ y).symm
    rwa [hval] at hadd
  let R := EuclideanGeometry.hyperplaneReflection n hn
  let evalDiff (y p' : EuclideanSpace ℝ (Fin d)) : ℝ :=
    evalJointEuclidPoly P y (R p') - evalJointEuclidPoly P y p'
  let polyH : MvPolynomial (Fin (d - 1) ⊕ Fin d) ℝ :=
    let xVars : Fin d → MvPolynomial (Fin (d - 1) ⊕ Fin d) ℝ := fun k ↦
      MvPolynomial.C (x₀ k) + ∑ i : Fin (d - 1),
        MvPolynomial.C (basisH i k) * MvPolynomial.X (.inl i)
    let pVars : Fin d → MvPolynomial (Fin (d - 1) ⊕ Fin d) ℝ := fun k ↦
      MvPolynomial.X (.inr k)
    let RpVars : Fin d → MvPolynomial (Fin (d - 1) ⊕ Fin d) ℝ := fun k ↦
      pVars k - MvPolynomial.C (2 * n k) * ∑ j : Fin d, MvPolynomial.C (n j) * pVars j
    MvPolynomial.aeval (Sum.elim xVars RpVars) P - MvPolynomial.aeval (Sum.elim xVars pVars) P
  have hpolyH_eval (a : Fin (d - 1) → ℝ) (p' : EuclideanSpace ℝ (Fin d)) :
      MvPolynomial.eval (Sum.elim a p'.ofLp) polyH =
        evalDiff (x₀ + ∑ i : Fin (d - 1), a i • basisH i) p' := by
    have hx_eval (k : Fin d) :
        MvPolynomial.eval (Sum.elim a p'.ofLp)
          (MvPolynomial.C (x₀ k) + ∑ i : Fin (d - 1),
            MvPolynomial.C (basisH i k) * MvPolynomial.X (.inl i)) =
          (x₀ + ∑ i : Fin (d - 1), a i • basisH i) k := by
      simp [Finset.sum_apply, mul_comm]
    have hp_eval (k : Fin d) :
        MvPolynomial.eval (Sum.elim a p'.ofLp) (MvPolynomial.X (.inr k)) = p' k := by
      simp
    have hRp_eval (k : Fin d) :
        MvPolynomial.eval (Sum.elim a p'.ofLp)
          (MvPolynomial.X (.inr k) - MvPolynomial.C (2 * n k) *
            ∑ j : Fin d, MvPolynomial.C (n j) * MvPolynomial.X (.inr j)) =
          (R p') k := by
      have hinner : ∑ j : Fin d, n j * p' j = ⟪n, p'⟫_ℝ := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
      rw [map_sub, map_mul, MvPolynomial.eval_C, map_sum, hp_eval]
      have hsum : ∑ j : Fin d, MvPolynomial.eval (Sum.elim a p'.ofLp)
          (MvPolynomial.C (n j) * MvPolynomial.X (.inr j)) = ⟪n, p'⟫_ℝ := by
        rw [← hinner]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hsum, show R p' = p' - (2 * ⟪n, p'⟫_ℝ) • n from
        hyperplaneReflection_eq_of_norm_one hn1 hn p']
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    dsimp [polyH, evalDiff]
    rw [map_sub, eval_aeval_mvPoly, eval_aeval_mvPoly]
    simp only [evalJointEuclidPoly_def]
    congr 1
    · refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun s ↦ ?_)
      cases s with
      | inl k => exact hx_eval k
      | inr k => exact hRp_eval k
    · refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun s ↦ ?_)
      cases s with
      | inl k => exact hx_eval k
      | inr k => exact hp_eval k
  let e := finSumFinEquiv (m := d - 1) (n := d)
  let polyFin : MvPolynomial (Fin (d - 1 + d)) ℝ := MvPolynomial.rename e polyH
  let Ua : Set (Fin (d - 1) → ℝ) :=
    {a | x₀ + ∑ i : Fin (d - 1), a i • basisH i ∈ Metric.ball x₀ ε}
  let Vv : Set (Fin d → ℝ) := {v | 0 < ⟪n, WithLp.toLp 2 v⟫_ℝ}
  have hUa_open : IsOpen Ua := by
    refine Metric.isOpen_ball.preimage ?_
    fun_prop
  have hVv_open : IsOpen Vv :=
    isOpen_lt continuous_const ((innerSL ℝ n).continuous.comp (PiLp.continuous_toLp 2 _))
  have hUa_ne : Ua.Nonempty := ⟨0, by simp [Ua, hε]⟩
  have hVv_ne : Vv.Nonempty := ⟨n.ofLp, by
    change 0 < ⟪n, n⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hn1, one_pow]
    norm_num⟩
  let φ : (Fin (d - 1 + d) → ℝ) → (Fin (d - 1) → ℝ) × (Fin d → ℝ) :=
    fun z ↦ (fun i ↦ z (e (.inl i)), fun k ↦ z (e (.inr k)))
  have hφ_cont : Continuous φ :=
    (continuous_pi fun i ↦ continuous_apply _).prodMk (continuous_pi fun k ↦ continuous_apply _)
  have hUV_ne : ((Ua ×ˢ Vv).preimage φ).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hUa_ne
    obtain ⟨v₀, hv₀⟩ := hVv_ne
    refine ⟨fun k ↦ Sum.elim a₀ v₀ (e.symm k), ?_⟩
    exact ⟨by simpa [φ] using ha₀, by simpa [φ] using hv₀⟩
  have hpolyFin_zero : polyFin = 0 := by
    refine mvPolynomial_eq_of_eqOn_open ((hUa_open.prod hVv_open).preimage hφ_cont) hUV_ne
      fun z hz ↦ ?_
    rw [map_zero, MvPolynomial.eval_rename]
    let a := (φ z).1
    let v := (φ z).2
    have hcomp : z ∘ e = Sum.elim a v := by funext s; cases s <;> rfl
    rw [hcomp, ← WithLp.ofLp_toLp 2 v, hpolyH_eval a (WithLp.toLp 2 v)]
    dsimp [evalDiff]
    have hball_mem : x₀ + ∑ i : Fin (d - 1), a i • basisH i ∈ Metric.ball x₀ ε := hz.1
    have hinner_pt : ⟪n, x₀ + ∑ i : Fin (d - 1), a i • basisH i⟫_ℝ = c := by
      rw [inner_add_right, inner_sum, hx₀c]
      simp [real_inner_smul_right, hbasisH_orth]
    have hK_mem : x₀ + ∑ i : Fin (d - 1), a i • basisH i ∈ K := by
      have hhalf : x₀ + ∑ i : Fin (d - 1), a i • basisH i ∈
          Metric.ball x₀ ε ∩ {y | ⟪n, y⟫_ℝ ≤ c} := ⟨hball_mem, hinner_pt.le⟩
      rw [← hball] at hhalf
      exact hhalf.2
    obtain ⟨ε', hε', hball'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball _ hball_mem
    have hball_sub : Metric.ball (x₀ + ∑ i : Fin (d - 1), a i • basisH i) ε' ∩ K =
        Metric.ball (x₀ + ∑ i : Fin (d - 1), a i • basisH i) ε' ∩ {y | ⟪n, y⟫_ℝ ≤ c} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨hy1, hy2⟩
      · have hy0 : y ∈ Metric.ball x₀ ε ∩ K := ⟨hball' hy1, hy2⟩
        rw [hball] at hy0
        exact ⟨hy1, hy0.2⟩
      · have hy0 : y ∈ Metric.ball x₀ ε ∩ {y | ⟪n, y⟫_ℝ ≤ c} := ⟨hball' hy1, hy2⟩
        rw [← hball] at hy0
        exact ⟨hy1, hy0.2⟩
    have hreg : IsRegularFacetPoint K n c (x₀ + ∑ i : Fin (d - 1), a i • basisH i) :=
      ⟨hn1, hK_mem, hinner_pt, ε', hε', hball_sub⟩
    have hev := evalJointEuclidPoly_reflection_at_regular_point hf_int hP hn hreg hz.2
    change evalJointEuclidPoly P (x₀ + ∑ i : Fin (d - 1), a i • basisH i) (R (WithLp.toLp 2 v)) -
      evalJointEuclidPoly P (x₀ + ∑ i : Fin (d - 1), a i • basisH i) (WithLp.toLp 2 v) = 0
    rw [hev, sub_self]
  have hpolyH_zero : polyH = 0 :=
    (MvPolynomial.rename_injective e e.injective) (by simpa [polyFin] using hpolyFin_zero)
  obtain ⟨ax, rfl⟩ := hx_decomp x hx
  have hev0 := congrArg (MvPolynomial.eval (Sum.elim ax p.ofLp)) hpolyH_zero
  rw [map_zero, hpolyH_eval ax p] at hev0
  dsimp [evalDiff] at hev0
  exact sub_eq_zero.mp hev0

/-- **Lemma 2**: Let `K` be a polytope union and let `P` be the
unique joint polynomial continuation of a polynomial-in-momentum Birkhoff billiard first integral
`f` on `interior K`. For every facet hyperplane `{y | ⟪n, y⟫_ℝ = c}` of `K`, `P` is globally
invariant under the joint affine reflection on `q` and linear reflection on `p`. -/
theorem birkhoff_facet_reflection_symmetry {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsPolytopeUnion K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : IsBirkhoffFirstIntegral K f)
    {P : MvPolynomial (Fin d ⊕ Fin d) ℝ}
    (hP : ∀ q ∈ interior K, ∀ p, f q p = evalJointEuclidPoly P q p)
    {n : EuclideanSpace ℝ (Fin d)} (hn : n ≠ 0) {c : ℝ}
    (hfacet : IsFacetHyperplane K n c)
    (q p : EuclideanSpace ℝ (Fin d)) :
    evalJointEuclidPoly P (affineHyperplaneReflect n hn c q)
      (EuclideanGeometry.hyperplaneReflection n hn p) = evalJointEuclidPoly P q p := by
  classical
  have hf_ff : SatisfiesFreeFlightOn (interior K) f :=
    satisfiesFreeFlightOn_of_isBirkhoffFirstIntegral hf_int
  have hff_P : ∀ q' p' : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      evalJointEuclidPoly P (q' + t • p') p' = evalJointEuclidPoly P q' p' :=
    global_free_flight_of_extension isOpen_interior hK.nonempty_interior Subset.rfl hf_ff hP
  let U : Set (EuclideanSpace ℝ (Fin d)) := {p' | ⟪n, p'⟫_ℝ ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (innerSL ℝ n).continuous
  have hU_ne : U.Nonempty := ⟨n, by
    change ⟪n, n⟫_ℝ ≠ 0
    rw [real_inner_self_eq_norm_sq, hfacet.1, one_pow]
    exact one_ne_zero⟩
  let evalRight (q' : EuclideanSpace ℝ (Fin d)) (Q : MvPolynomial (Fin d ⊕ Fin d) ℝ) :
      MvPolynomial (Fin d) ℝ :=
    MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim (fun i ↦ MvPolynomial.C (q' i)) MvPolynomial.X) Q
  have heval_left (q' : EuclideanSpace ℝ (Fin d)) (Q : MvPolynomial (Fin d ⊕ Fin d) ℝ)
      (p' : EuclideanSpace ℝ (Fin d)) :
      evalEuclidPoly (evalRight q' Q) p' = evalJointEuclidPoly Q q' p' := by
    dsimp [evalRight]
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add Q₁ Q₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X Q₁ s h₁ =>
      cases s with
      | inl i => simp [h₁]
      | inr i => simp [h₁]
  let σ := affineHyperplaneReflect n hn c
  let R := EuclideanGeometry.hyperplaneReflection n hn
  let P_ref : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
    let xVars : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℝ := fun k ↦
      MvPolynomial.X (.inl k) - MvPolynomial.C (2 * n k) *
        ((∑ j : Fin d, MvPolynomial.C (n j) * MvPolynomial.X (.inl j)) - MvPolynomial.C c)
    let pVars : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℝ := fun k ↦
      MvPolynomial.X (.inr k) - MvPolynomial.C (2 * n k) *
        ∑ j : Fin d, MvPolynomial.C (n j) * MvPolynomial.X (.inr j)
    MvPolynomial.aeval (Sum.elim xVars pVars) P
  have hP_ref_eval (q' p' : EuclideanSpace ℝ (Fin d)) :
      evalJointEuclidPoly P_ref q' p' = evalJointEuclidPoly P (σ q') (R p') := by
    have hinner_q : ∑ j : Fin d, n j * q' j = ⟪n, q'⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    have hinner_p : ∑ j : Fin d, n j * p' j = ⟪n, p'⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    dsimp [P_ref]
    rw [evalJointEuclidPoly_def, evalJointEuclidPoly_def, eval_aeval_mvPoly]
    refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun s ↦ ?_)
    cases s with
    | inl k =>
      have hσ_eq : σ q' = q' - (2 * (⟪n, q'⟫_ℝ - c)) • n :=
        affineHyperplaneReflect_eq_of_norm_one hfacet.1 hn c q'
      simp only [Sum.elim_inl, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        map_sum]
      rw [hinner_q, hσ_eq]
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    | inr k =>
      have hR_eq : R p' = p' - (2 * ⟪n, p'⟫_ℝ) • n :=
        hyperplaneReflection_eq_of_norm_one hfacet.1 hn p'
      simp only [Sum.elim_inr, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        map_sum]
      rw [hinner_p, hR_eq]
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have hpoly_eq : evalRight q P_ref = evalRight q P := by
    refine evalEuclidPoly_eq_of_eqOn_open hU_open hU_ne fun p' hp' ↦ ?_
    rw [heval_left, heval_left, hP_ref_eval]
    have hnp' : ⟪n, p'⟫_ℝ ≠ 0 := hp'
    let t : ℝ := (c - ⟪n, q⟫_ℝ) / ⟪n, p'⟫_ℝ
    have hx_mem : ⟪n, q + t • p'⟫_ℝ = c := by
      rw [inner_add_right, real_inner_smul_right]
      dsimp [t]
      field_simp [hnp']
      ring
    have h1 : evalJointEuclidPoly P (q + t • p') p' = evalJointEuclidPoly P q p' := hff_P q p' t
    have h2 : evalJointEuclidPoly P (q + t • p') (R p') =
        evalJointEuclidPoly P (q + t • p') p' :=
      evalJointEuclidPoly_reflection_at_hyperplane hf_int hP hn hfacet (q + t • p') p' hx_mem
    have h3 : evalJointEuclidPoly P (q + t • p' - t • R p') (R p') =
        evalJointEuclidPoly P (q + t • p') (R p') := by
      simpa [sub_eq_add_neg, neg_smul] using hff_P (q + t • p') (R p') (-t)
    have h4 : q + t • p' - t • R p' = σ q :=
      free_flight_reflection_identity hn hfacet.1 c q p' hnp'
    rw [← h4, h3, h2, h1]
  have hev := congrArg (fun Q ↦ evalEuclidPoly Q p) hpoly_eq
  rw [heval_left, heval_left, hP_ref_eval] at hev
  exact hev

end ReflectionLemma

/-! ### 3. Theorem 1: Birkhoff Billiards in Polytopes -/

section BirkhoffTheorem

private lemma evalEuclidPoly_eval₂_zero_X {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    evalEuclidPoly (MvPolynomial.eval₂ MvPolynomial.C (Sum.elim (fun _ ↦ 0) MvPolynomial.X) P)
      p = evalJointEuclidPoly P 0 p := by
  rw [evalEuclidPoly_def, evalJointEuclidPoly_def]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P₁ s h₁ =>
    cases s with
    | inl i => simp
    | inr i =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Sum.elim_inr,
        MvPolynomial.eval_mul, MvPolynomial.eval_X, h₁]

/-- **Theorem 1 (part 1)**: Every polynomial-in-momentum first integral
`f(q, p)` of the Birkhoff billiard in a polytope union `K ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 2`)
is independent of position `q` on `interior K`. -/
theorem birkhoff_firstIntegral_position_independent {d : ℕ} (_hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPolytopeUnion K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_poly : IsPolyInMomentum (interior K) f) (hf_int : IsBirkhoffFirstIntegral K f) :
    ∃ Q : MvPolynomial (Fin d) ℝ, ∀ q ∈ interior K, ∀ p, f q p = evalEuclidPoly Q p := by
  have hf_ff : SatisfiesFreeFlightOn (interior K) f :=
    satisfiesFreeFlightOn_of_isBirkhoffFirstIntegral hf_int
  have hK_conn : IsConnected (interior K) := by
    obtain ⟨_, _, _, _, _, hc⟩ := hK
    exact hc
  obtain ⟨P, hP, -⟩ := kozlov_polynomial_continuation_of_isConnected isOpen_interior hK_conn
    hf_poly hf_ff
  obtain ⟨m, n, c, σ, hfacet, hσ_sign, _, hK₁_comp, hx₀⟩ := exists_convex_chamber_subset hK
  let u : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ σ j • n j
  let b : Fin m → ℝ := fun j ↦ σ j * c j
  have hu_norm : ∀ j, ‖u j‖ = 1 := fun j ↦ by
    rw [norm_smul, Real.norm_eq_abs, (hfacet j).1, mul_one]
    rcases hσ_sign j with h1 | h1 <;> simp [h1]
  have hK₁_eq : {y | ∀ j, ⟪u j, y⟫_ℝ ≤ b j} = {y | ∀ j, σ j * ⟪n j, y⟫_ℝ ≤ σ j * c j} := by
    ext y
    simp only [u, b, real_inner_smul_left]
  have hx₀' : ∃ x₀, ∀ j, ⟪u j, x₀⟫_ℝ < b j := by
    obtain ⟨x₀, hx₀⟩ := hx₀
    refine ⟨x₀, fun j ↦ ?_⟩
    simpa [u, b, real_inner_smul_left] using hx₀ j
  have hinv : ∀ j : Fin m, ∀ (hu : u j ≠ 0) (q p : EuclideanSpace ℝ (Fin d)),
      evalJointEuclidPoly P (affineHyperplaneReflect (u j) hu (b j) q)
        (EuclideanGeometry.hyperplaneReflection (u j) hu p) = evalJointEuclidPoly P q p := by
    intro j hu q p
    have hσ_ne : σ j ≠ 0 := by rcases hσ_sign j with h1 | h1 <;> simp [h1]
    have hnj : n j ≠ 0 := (hfacet j).normal_ne_zero
    have haff :
        affineHyperplaneReflect (u j) hu (b j) = affineHyperplaneReflect (n j) hnj (c j) :=
      affineHyperplaneReflect_smul (n j) hnj (c j) hσ_ne
    have hlin : EuclideanGeometry.hyperplaneReflection (u j) hu =
        EuclideanGeometry.hyperplaneReflection (n j) hnj :=
      hyperplaneReflection_smul (n j) hnj hσ_ne
    rw [haff, hlin]
    exact birkhoff_facet_reflection_symmetry hK hf_int hP hnj (hfacet j) q p
  let Q : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.eval₂ MvPolynomial.C (Sum.elim (fun _ ↦ 0) MvPolynomial.X) P
  refine ⟨Q, fun q hq p ↦ ?_⟩
  rw [hP q hq p, evalEuclidPoly_eval₂_zero_X P p]
  exact bounded_poly_of_reflection_invariance u b hu_norm (hK₁_eq ▸ hK₁_comp) hx₀' hinv q p

/-- **Theorem 1 (part 2)**: Any momentum polynomial `Q` representing a
Birkhoff billiard first integral on a polytope union `K` is invariant under the entire closed
reflection group `facetReflectionGroup K ≤ O(d)`. -/
theorem birkhoff_firstIntegral_facetReflectionGroup_invariant {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPolytopeUnion K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : IsBirkhoffFirstIntegral K f)
    {Q : MvPolynomial (Fin d) ℝ} (hQ : ∀ q ∈ interior K, ∀ p, f q p = evalEuclidPoly Q p) :
    ∀ g ∈ facetReflectionGroup K, ∀ p,
      evalEuclidPoly Q (g p) = evalEuclidPoly Q p := by
  let P : MvPolynomial (Fin d ⊕ Fin d) ℝ := MvPolynomial.rename Sum.inr Q
  have hP_eval (q p : EuclideanSpace ℝ (Fin d)) :
      evalJointEuclidPoly P q p = evalEuclidPoly Q p := by
    simp only [P, evalJointEuclidPoly_def, evalEuclidPoly_def, MvPolynomial.eval_rename]
    rfl
  have hP : ∀ q ∈ interior K, ∀ p, f q p = evalJointEuclidPoly P q p := fun q hq p ↦ by
    rw [hP_eval q p]; exact hQ q hq p
  refine facetReflectionGroup_invariant_of_reflection_invariant fun n hn c hfacet p ↦ ?_
  have href := birkhoff_facet_reflection_symmetry hK hf_int hP hn hfacet 0 p
  simpa [hP_eval] using href

/-- **Theorem 1 (part 3)**: If `facetReflectionGroup K = ⊤` (the full
orthogonal group `O(d)`) with `2 ≤ d`, then every polynomial-in-momentum first integral of the
Birkhoff billiard in `K` is a univariate polynomial in the kinetic energy `(1 / 2) * ‖p‖ ^ 2`. -/
theorem birkhoff_firstIntegral_eq_poly_kineticEnergy_of_facetReflectionGroup_eq_top {d : ℕ}
    (hd : 2 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsPolytopeUnion K)
    (hG : facetReflectionGroup K = ⊤)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_poly : IsPolyInMomentum (interior K) f) (hf_int : IsBirkhoffFirstIntegral K f) :
    ∃ Φ : Polynomial ℝ, ∀ q ∈ interior K, ∀ p,
      f q p = Φ.eval (birkhoffKineticEnergy p) := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨Q, hQ⟩ := birkhoff_firstIntegral_position_independent hd hK hf_poly hf_int
  have hQ_inv := birkhoff_firstIntegral_facetReflectionGroup_invariant hK hf_int hQ
  obtain ⟨Φ, hΦ⟩ := exists_poly_kineticEnergy_of_orthogonal_invariant Q fun g p ↦ by
    simpa [evalEuclidPoly_def] using hQ_inv g (hG ▸ Subgroup.mem_top g) p
  refine ⟨Φ, fun q hq p ↦ ?_⟩
  rw [hQ q hq p, evalEuclidPoly_def, hΦ p, birkhoffKineticEnergy_def]

end BirkhoffTheorem

/-! ### 4. Non-Convex Polytope Witness (L-Shaped Region in ℝ²) -/

section Witness

private def box2D (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ a ∧ 0 ≤ x 1 ∧ x 1 ≤ b}

/-- Concrete non-convex L-shaped polytope in `EuclideanSpace ℝ (Fin 2)`, formed as the union of
the two overlapping rectangles `[0, 2] × [0, 1]` and `[0, 1] × [0, 2]`. -/
@[expose]
def lShapePolytope : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
       (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2)}

/-- Definitional unfolding of `lShapePolytope`. -/
theorem lShapePolytope_def :
    lShapePolytope =
      {x : EuclideanSpace ℝ (Fin 2) | (0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
        (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2)} :=
  rfl

private lemma lShapePolytope_eq_union : lShapePolytope = box2D 2 1 ∪ box2D 1 2 := by
  ext x; simp [lShapePolytope, box2D]

private lemma inner_single_fin2 (i : Fin 2) (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single i a, x⟫_ℝ = a * x i := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [mul_comm]

private lemma isPolytope_box2D {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Convex.IsPolytope (box2D a b) := by
  let e : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![
    EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 1,
    EuclideanSpace.single 1 (-1), EuclideanSpace.single 1 1]
  let rhs : Fin 4 → ℝ := ![0, a, 0, b]
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) := fun j ↦
    (innerSL ℝ (e j)).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (rhs j)
  have hmem_iff (x : EuclideanSpace ℝ (Fin 2)) :
      x ∈ box2D a b ↔ ∀ j : Fin 4, g j x ≤ 0 := by
    simp only [box2D, Set.mem_ofPred_eq, g, ContinuousAffineMap.sub_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, innerSL_apply_apply,
      ContinuousAffineMap.coe_const, Function.const_apply, sub_nonpos]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ j ↦ ?_, fun h ↦ ?_⟩
    · fin_cases j <;> simp [e, rhs, inner_single_fin2] <;> linarith
    · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp only [e, rhs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        inner_single_fin2] at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hpoly : TauCeti.IsConvexPolyhedron (box2D a b) := by
    rw [show box2D a b = {x | ∀ j : Fin 4, g j x ≤ 0} from Set.ext hmem_iff]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  have hne : (box2D a b).Nonempty := ⟨0, by simp [box2D, ha, hb]⟩
  have hcl : IsClosed (box2D a b) := by
    rw [show box2D a b = ⋂ j : Fin 4, {x | g j x ≤ 0} by
      ext x; simp [hmem_iff]]
    exact isClosed_iInter fun j ↦ isClosed_le (g j).continuous continuous_const
  have hbdd : Bornology.IsBounded (box2D a b) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).mpr
      ⟨a + b + 1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖x‖ ^ 2 ≤ (a + b + 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    exact (sq_le_sq₀ (norm_nonneg x) (by linarith)).mp hle
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    ⟨hne, Metric.isCompact_of_isClosed_isBounded hcl hbdd, hpoly⟩).2

/-- The L-shaped region `lShapePolytope` is a genuine polytope union in `EuclideanSpace ℝ (Fin 2)`
with connected nonempty interior. -/
theorem isPolytopeUnion_lShapePolytope : IsPolytopeUnion lShapePolytope := by
  classical
  let pieces : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![box2D 2 1, box2D 1 2]
  have hU_eq : lShapePolytope = ⋃ i : Fin 2, pieces i := by
    rw [lShapePolytope_eq_union]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two, pieces,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  let R₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1}
  let R₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 2}
  have hc (i : Fin 2) : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hR₁_open : IsOpen R₁ := by
    rw [show R₁ = {x | 0 < x 0} ∩ {x | x 0 < 2} ∩ ({x | 0 < x 1} ∩ {x | x 1 < 1}) by
      ext x; simp [R₁, and_assoc]]
    exact ((isOpen_lt continuous_const (hc 0)).inter (isOpen_lt (hc 0) continuous_const)).inter
      ((isOpen_lt continuous_const (hc 1)).inter (isOpen_lt (hc 1) continuous_const))
  have hR₂_open : IsOpen R₂ := by
    rw [show R₂ = {x | 0 < x 0} ∩ {x | x 0 < 1} ∩ ({x | 0 < x 1} ∩ {x | x 1 < 2}) by
      ext x; simp [R₂, and_assoc]]
    exact ((isOpen_lt continuous_const (hc 0)).inter (isOpen_lt (hc 0) continuous_const)).inter
      ((isOpen_lt continuous_const (hc 1)).inter (isOpen_lt (hc 1) continuous_const))
  have hR_conv (a b : ℝ) : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) |
      0 < x 0 ∧ x 0 < a ∧ 0 < x 1 ∧ x 1 < b} := by
    have hset : {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < a ∧ 0 < x 1 ∧ x 1 < b} =
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Set.Ioo 0 a) ∩
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Set.Ioo 0 b) := by
      ext x; simp [Set.mem_Ioo, and_assoc]
    rw [hset]
    exact ((convex_Ioo (0 : ℝ) a).linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap).inter
      ((convex_Ioo (0 : ℝ) b).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).toLinearMap)
  have hmid : (WithLp.toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ R₁ ∩ R₂ := by
    simp [R₁, R₂]; norm_num
  have hR_sub : R₁ ∪ R₂ ⊆ interior lShapePolytope := by
    refine interior_maximal ?_ (hR₁_open.union hR₂_open)
    rintro x (hx | hx)
    · exact Or.inl ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
    · exact Or.inr ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
  have hint_sub : interior lShapePolytope ⊆ R₁ ∪ R₂ := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hpt (δ₀ δ₁ : ℝ) (hnorm : δ₀ ^ 2 + δ₁ ^ 2 < ε ^ 2) :
        (0 ≤ x 0 + δ₀ ∧ x 0 + δ₀ ≤ 2 ∧ 0 ≤ x 1 + δ₁ ∧ x 1 + δ₁ ≤ 1) ∨
        (0 ≤ x 0 + δ₀ ∧ x 0 + δ₀ ≤ 1 ∧ 0 ≤ x 1 + δ₁ ∧ x 1 + δ₁ ≤ 2) := by
      have hmem : WithLp.toLp 2 ![x 0 + δ₀, x 1 + δ₁] ∈ lShapePolytope := by
        refine interior_subset (hball ?_)
        rw [Metric.mem_ball, dist_eq_norm]
        have hsq : ‖WithLp.toLp 2 ![x 0 + δ₀, x 1 + δ₁] - x‖ ^ 2 = δ₀ ^ 2 + δ₁ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [PiLp.sub_apply]
        exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hsq ▸ hnorm)
      simpa [lShapePolytope] using hmem
    have hx0_pos : 0 < x 0 := by
      rcases hpt (-ε / 2) 0 (by nlinarith) with h | h <;> linarith [h.1]
    have hx1_pos : 0 < x 1 := by
      rcases hpt 0 (-ε / 2) (by nlinarith) with h | h <;> linarith [h.2.2.1]
    have hx0_lt2 : x 0 < 2 := by
      rcases hpt (ε / 2) 0 (by nlinarith) with h | h <;> linarith [h.2.1]
    have hx1_lt2 : x 1 < 2 := by
      rcases hpt 0 (ε / 2) (by nlinarith) with h | h <;> linarith [h.2.2.2]
    rcases lt_or_ge (x 1) 1 with h1 | h1
    · exact Or.inl ⟨hx0_pos, hx0_lt2, hx1_pos, h1⟩
    · have hx0_lt1 : x 0 < 1 := by
        by_contra hge
        have hx0_ge : 1 ≤ x 0 := not_lt.mp hge
        rcases eq_or_lt_of_le h1 with hx1_eq | hx1_gt
        · rcases hpt (ε / 4) (ε / 4) (by nlinarith) with h | h <;> linarith [h.2.1, h.2.2.2]
        · rcases hpt (ε / 2) 0 (by nlinarith) with h | h <;> linarith [h.2.1, h.2.2.2]
      exact Or.inr ⟨hx0_pos, hx0_lt1, hx1_pos, hx1_lt2⟩
  have hint_eq : interior lShapePolytope = R₁ ∪ R₂ := Set.Subset.antisymm hint_sub hR_sub
  refine ⟨Fin 2, inferInstance, pieces, fun i ↦ ?_, hU_eq, ?_⟩
  · fin_cases i
    · exact isPolytope_box2D (by norm_num) (by norm_num)
    · exact isPolytope_box2D (by norm_num) (by norm_num)
  · rw [hint_eq]
    exact IsConnected.union ⟨_, hmid⟩
      ((hR_conv 2 1).isConnected ⟨_, hmid.1⟩) ((hR_conv 1 2).isConnected ⟨_, hmid.2⟩)

/-- `lShapePolytope` is genuinely non-convex: `(2, 1)` and `(1, 2)` lie in `lShapePolytope`,
whereas their midpoint `(3 / 2, 3 / 2)` does not. -/
theorem not_convex_lShapePolytope : ¬ Convex ℝ lShapePolytope := by
  intro hconv
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have ha : a ∈ lShapePolytope := Or.inl (by simp [a])
  have hb : b ∈ lShapePolytope := Or.inr (by simp [b])
  have hm := hconv ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hm0 : ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) 0 = 3 / 2 := by
    simp [a, b]; norm_num
  have hm1 : ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) 1 = 3 / 2 := by
    simp [a, b]; norm_num
  rcases hm with h | h
  · linarith [h.2.2.2]
  · linarith [h.2.1]

/-- Joint non-vacuity witness for Theorem 1: `lShapePolytope` is a non-convex polytope union
in `EuclideanSpace ℝ (Fin 2)` supporting `birkhoffKineticEnergy` as a polynomial-in-momentum
first integral, to which `birkhoff_firstIntegral_position_independent` applies. -/
theorem birkhoff_nonconvex_witness :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsPolytopeUnion K ∧ ¬ Convex ℝ K ∧
        IsPolyInMomentum (interior K) f ∧ IsBirkhoffFirstIntegral K f ∧
        ∃ Q : MvPolynomial (Fin 2) ℝ, ∀ q ∈ interior K, ∀ p, f q p = evalEuclidPoly Q p := by
  refine ⟨lShapePolytope, fun _ p ↦ birkhoffKineticEnergy p, isPolytopeUnion_lShapePolytope,
    not_convex_lShapePolytope, isPolyInMomentum_birkhoffKineticEnergy (interior lShapePolytope),
    isBirkhoffFirstIntegral_kineticEnergy lShapePolytope, ?_⟩
  exact birkhoff_firstIntegral_position_independent le_rfl isPolytopeUnion_lShapePolytope
    (isPolyInMomentum_birkhoffKineticEnergy _) (isBirkhoffFirstIntegral_kineticEnergy _)

end Witness

end Papers.arxiv_2608_29694
