module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "Rendering
   Separoid Information: Rate-Distortion Reconstruction of Convex Apartness Scenes",
   arXiv:2606.18486 (v1), https://arxiv.org/abs/2606.18486v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18486.Separoid
public import Papers.arxiv_2606_18486.SupportChannel
public import PaperLib.Optimization.SubmodularityRatio.Greedy
public import PaperLib.Geometry.Convex.PlanarSupport

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Submodular Viewpoint Selection and Circle-Arc Stabbing

Formalizes the geometric viewpoint-selection and circle-arc stabbing results from Sections 8 and 9
(`sec:viewpoint`, `sec:experiments`) of *Rendering Separoid Information: Rate--Distortion
Reconstruction of Convex Apartness Scenes* (`arXiv:2606.18486v1`) under standard Lean axioms:

1. **Submodular viewpoint coverage and `(1 - 1/e)` greedy guarantee (`sec:viewpoint`,
   `sec:experiments`)**: orthographic shadow-separation soundness (`IsViewCertified`), equivalence
   with `0 < signedMargin` for `PolytopeScene`, submodularity of `viewCoverageCount`, and the
   Nemhauser--Wolsey--Fisher `(1 - exp(-1))` approximation guarantee for `greedyPoolSet`.
2. **Planar witnessing cones as open arcs and circle-arc stabbing on `S^1` (`sec:experiments`)**:
   proves that every separated pair `(A, B)` of a planar `PolytopeScene` has a `2π`-periodic
   open witnessing arc `Ioo a b` of angular width `≤ π`, sharp `⌈1 / γ⌉` / `⌊1 / γ⌋₊ + 1` /
   phase-offset `⌈1 / γ⌉` equispaced covering guarantees, and the integer-`1/γ` boundary
   counterexample at offset `0`.

## Main declarations

* `Papers.arxiv_2606_18486.IsViewCertified`,
  `Papers.arxiv_2606_18486.sceneApartnessTable_bit_of_isViewCertified`,
  `Papers.arxiv_2606_18486.isViewCertified_siteBody_iff_signedMargin_pos`,
  `Papers.arxiv_2606_18486.viewCoverage`, `Papers.arxiv_2606_18486.viewCoverageCount`,
  `Papers.arxiv_2606_18486.isSubmodular_viewCoverageCount`,
  `Papers.arxiv_2606_18486.greedy_viewCoverage_approx`.
* `Papers.arxiv_2606_18486.equispacedViewAngle`,
  `Papers.arxiv_2606_18486.equispacedPlanarDir`,
  `Papers.arxiv_2606_18486.witnessingAngles_eq_periodic_Ioo`,
  `Papers.arxiv_2606_18486.equispaced_planarDirs_cover_polytope_of_lt`,
  `Papers.arxiv_2606_18486.equispaced_floor_add_one_planarDirs_cover_polytope`,
  `Papers.arxiv_2606_18486.exists_phase_equispaced_planarDirs_cover_polytope`,
  `Papers.arxiv_2606_18486.not_equispaced_ceil_cover_polytope_boundary_witness`,
  `Papers.arxiv_2606_18486.equispaced_views_cover_arcs`,
  `Papers.arxiv_2606_18486.equispaced_planarDirs_cover_arcs`.

## Source correspondence

* `main.tex` (`arXiv:2606.18486v1`), Section 8 and Section 9.

## Formalization Notes

* In `main.tex` (lines 708--713), each separated pair's witnessing cone
  `{u ∈ S^1 : s_{A,B}(u) > 0}` is an open arc of angular width `≤ π`. When `1 / γ` is an
  integer `N` and a separated pair's open witnessing arc has exact width `γ * (2 * π) = 2 * π / N`
  with an endpoint on the unshifted equispaced grid `2 * π * k / N` (for example, `γ = 1 / 2` and
  the two-point scene `(0, 0), (0, 1)`), the `N = ⌈1 / γ⌉` unshifted grid points miss the open
  arc (`not_equispaced_ceil_cover_polytope_boundary_witness`). Sharp fixes are established in
  `equispaced_planarDirs_cover_polytope_of_lt` (strict width `> γ * (2 * π)`),
  `equispaced_floor_add_one_planarDirs_cover_polytope` (`⌊1 / γ⌋₊ + 1` views), and
  `exists_phase_equispaced_planarDirs_cover_polytope` (`⌈1 / γ⌉` views with a phase offset).
-/

public section

namespace Papers.arxiv_2606_18486

open Set

section ViewpointSelection

/-- **Orthographic shadow separation (`sec:viewpoint`)**: direction `u` certifies `(A, B)` for
convex bodies `C : E → Set V` in a real inner product space `V` when a threshold `t : ℝ`
strictly separates the projected shadows of `⋃ a ∈ A, C a` and `⋃ b ∈ B, C b` along `u`. -/
@[expose] def IsViewCertified {E V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : E → Set V) (u : V) (p : Finset E × Finset E) : Prop :=
  ∃ t : ℝ, (∀ a ∈ p.1, ∀ x ∈ C a, inner ℝ u x < t) ∧
    (∀ b ∈ p.2, ∀ y ∈ C b, t < inner ℝ u y)

/-- Definitional unfolding of `IsViewCertified`. -/
theorem isViewCertified_def {E V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : E → Set V) (u : V) (p : Finset E × Finset E) :
    IsViewCertified C u p =
      (∃ t : ℝ, (∀ a ∈ p.1, ∀ x ∈ C a, inner ℝ u x < t) ∧
        (∀ b ∈ p.2, ∀ y ∈ C b, t < inner ℝ u y)) := rfl

/-- **No false separations (`sec:viewpoint`)**: any disjoint non-empty pair `(A, B) ∈ D(E)`
certified by an orthographic view direction `u` is genuinely separated in
`sceneApartnessTable C`. -/
theorem sceneApartnessTable_bit_of_isViewCertified {E V : Type*} [Fintype E] [DecidableEq E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (C : E → Set V) (u : V)
    {A B : Finset E} (hAB : (A, B) ∈ disjointPairs E)
    (hcert : IsViewCertified C u (A, B)) :
    (sceneApartnessTable C).bit A B = true := by
  rw [sceneApartnessTable_bit_eq_true_iff C hAB, Set.disjoint_left]
  obtain ⟨t, hlt, hgt⟩ := hcert
  let L : V →ₗ[ℝ] ℝ := innerSL ℝ u
  have hA_sub : convexHull ℝ (⋃ a ∈ A, C a) ⊆ {x : V | inner ℝ u x < t} := by
    have hhalf : Convex ℝ {x : V | inner ℝ u x < t} :=
      (convex_Iio t).linear_preimage L
    refine convexHull_min (fun x hx ↦ ?_) hhalf
    rw [mem_iUnion] at hx
    obtain ⟨a, ha⟩ := hx
    rw [mem_iUnion] at ha
    obtain ⟨haA, hxa⟩ := ha
    exact hlt a haA x hxa
  have hB_sub : convexHull ℝ (⋃ b ∈ B, C b) ⊆ {y : V | t < inner ℝ u y} := by
    have hhalf : Convex ℝ {y : V | t < inner ℝ u y} :=
      (convex_Ioi t).linear_preimage L
    refine convexHull_min (fun y hy ↦ ?_) hhalf
    rw [mem_iUnion] at hy
    obtain ⟨b, hb⟩ := hy
    rw [mem_iUnion] at hb
    obtain ⟨hbB, hyb⟩ := hb
    exact hgt b hbB y hyb
  intro x hxA hxB
  linarith [show inner ℝ u x < t from hA_sub hxA, show t < inner ℝ u x from hB_sub hxB]

/-- The finset of disjoint non-empty pairs in `disjointPairs E` certified by at least one view
in `Ω` (`cov(Ω)` in Section 9). -/
@[expose] def viewCoverage {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified]
    (Ω : Finset ι) : Finset (Finset E × Finset E) :=
  Ω.biUnion fun i ↦ (disjointPairs E).filter (certified i)

/-- Definitional unfolding of `viewCoverage`. -/
theorem viewCoverage_def {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified]
    (Ω : Finset ι) :
    viewCoverage certified Ω = Ω.biUnion fun i ↦ (disjointPairs E).filter (certified i) := rfl

/-- Membership characterization for `viewCoverage`. -/
@[simp, grind =]
theorem mem_viewCoverage_iff {E ι : Type*} [Fintype E] [DecidableEq E]
    {certified : ι → Finset E × Finset E → Prop} [DecidableRel certified]
    {Ω : Finset ι} {p : Finset E × Finset E} :
    p ∈ viewCoverage certified Ω ↔ ∃ i ∈ Ω, p ∈ disjointPairs E ∧ certified i p := by
  simp [viewCoverage]

/-- Real-valued cardinality `|cov(Ω)|` of separations certified by a view set `Ω`. -/
@[expose] noncomputable def viewCoverageCount {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified]
    (Ω : Finset ι) : ℝ :=
  ((viewCoverage certified Ω).card : ℝ)

/-- Definitional unfolding of `viewCoverageCount`. -/
theorem viewCoverageCount_def {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified]
    (Ω : Finset ι) :
    viewCoverageCount certified Ω = ((viewCoverage certified Ω).card : ℝ) := rfl

/-- The empty view set certifies zero pairs. -/
@[simp, grind =]
theorem viewCoverageCount_empty {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified] :
    viewCoverageCount certified ∅ = 0 := by
  simp [viewCoverageCount, viewCoverage]

/-- Adding viewpoints can only increase `viewCoverageCount`. -/
theorem monotone_viewCoverageCount {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified] :
    Monotone (viewCoverageCount certified) := by
  intro Ω₁ Ω₂ hsub
  simp only [viewCoverageCount]
  refine Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_)
  rw [mem_viewCoverage_iff] at hp ⊢
  rcases hp with ⟨i, hi, hp_mem, hp_cert⟩
  exact ⟨i, hsub hi, hp_mem, hp_cert⟩

/-- **Submodularity of viewpoint coverage (`sec:experiments`)**: the coverage cardinality
`Ω ↦ |cov(Ω)|` is submodular on `Finset ι`. -/
theorem isSubmodular_viewCoverageCount {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified] :
    TauCeti.IsSubmodular (viewCoverageCount certified) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  have hunion : viewCoverage certified (A ⊔ B) =
      viewCoverage certified A ∪ viewCoverage certified B := by
    ext p
    simp only [mem_viewCoverage_iff, Finset.mem_union]
    constructor
    · rintro ⟨i, hiA | hiB, hp_mem, hp_cert⟩
      · exact Or.inl ⟨i, hiA, hp_mem, hp_cert⟩
      · exact Or.inr ⟨i, hiB, hp_mem, hp_cert⟩
    · rintro (⟨i, hiA, hp_mem, hp_cert⟩ | ⟨i, hiB, hp_mem, hp_cert⟩)
      · exact ⟨i, Or.inl hiA, hp_mem, hp_cert⟩
      · exact ⟨i, Or.inr hiB, hp_mem, hp_cert⟩
  have hinter : viewCoverage certified (A ⊓ B) ⊆
      viewCoverage certified A ∩ viewCoverage certified B := by
    intro p hp
    rw [mem_viewCoverage_iff] at hp
    rcases hp with ⟨i, hiAB, hp_mem, hp_cert⟩
    rw [Finset.mem_inter] at hiAB
    exact Finset.mem_inter.mpr
      ⟨mem_viewCoverage_iff.mpr ⟨i, hiAB.1, hp_mem, hp_cert⟩,
        mem_viewCoverage_iff.mpr ⟨i, hiAB.2, hp_mem, hp_cert⟩⟩
  have hcard :
      (viewCoverage certified (A ⊔ B)).card + (viewCoverage certified (A ⊓ B)).card ≤
        (viewCoverage certified A).card + (viewCoverage certified B).card := by
    rw [hunion, ← Finset.card_union_add_card_inter (viewCoverage certified A)
      (viewCoverage certified B)]
    exact Nat.add_le_add_left (Finset.card_le_card hinter) _
  simpa only [viewCoverageCount, ← Nat.cast_add] using (Nat.cast_le.mpr hcard :
    (((viewCoverage certified (A ⊔ B)).card + (viewCoverage certified (A ⊓ B)).card : ℕ) : ℝ) ≤
      (((viewCoverage certified A).card + (viewCoverage certified B).card : ℕ) : ℝ))

/-- `viewCoverageCount certified` is a polymatroid rank function (`∅ ↦ 0`, monotone, and
submodular). -/
theorem isPolymatroidFn_viewCoverageCount {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified] :
    IsPolymatroidFn (viewCoverageCount certified) :=
  ⟨viewCoverageCount_empty certified, monotone_viewCoverageCount certified,
    isSubmodular_viewCoverageCount certified⟩

/-- **Nemhauser--Wolsey--Fisher `(1 - 1/e)` greedy viewpoint guarantee (`sec:experiments`)**:
for any budget `k ≥ 1` and any subset `Ω_opt` of at most `k` candidate views, `k` steps of greedy
marginal-coverage maximization certify at least `(1 - exp(-1))` of the pairs certified by
`Ω_opt`. -/
theorem greedy_viewCoverage_approx {E ι : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι] [DecidableEq ι]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified]
    {k : ℕ} (hk : 1 ≤ k) {Ω_opt : Finset ι} (hΩ_opt : Ω_opt.card ≤ k) :
    (1 - Real.exp (-1)) * viewCoverageCount certified Ω_opt ≤
      viewCoverageCount certified
        (greedyPoolSet (fun i S ↦ viewCoverageCount certified (insert i S)) Finset.univ k) := by
  have hbound := noisy_greedy_approx_of_submodular (isPolymatroidFn_viewCoverageCount certified)
    Finset.univ hk (p := 1) (γ := 1) zero_le_one zero_lt_one (by norm_num)
    (fun S _ ↦ ⟨by linarith, by linarith⟩) (Finset.subset_univ Ω_opt) hΩ_opt
  have hfactor :
      viewCoverageCount certified Ω_opt *
          ((1 - Real.exp (-(1 * 1))) / ((k : ℝ) - (k : ℝ) * 1 * 1 + 1)) =
        (1 - Real.exp (-1)) * viewCoverageCount certified Ω_opt := by
    have hdenom : (k : ℝ) - (k : ℝ) * 1 * 1 + 1 = 1 := by ring
    rw [hdenom, div_one, show -(1 * 1 : ℝ) = -1 by norm_num, mul_comm]
  rwa [hfactor] at hbound

/-- For a polytope scene `V`, orthographic shadow certification `IsViewCertified` along direction
`u` is equivalent to strictly positive signed separation margin `0 < signedMargin V hA hB u`. -/
theorem isViewCertified_siteBody_iff_signedMargin_pos {E J : Type*} {d : ℕ}
    [Fintype J] [Nonempty J] (V : PolytopeScene E J d)
    {A B : Finset E} (hA : A.Nonempty) (hB : B.Nonempty) (u : EuclideanSpace ℝ (Fin d)) :
    IsViewCertified (fun e ↦ (siteBody V e : Set (EuclideanSpace ℝ (Fin d)))) u (A, B) ↔
      0 < signedMargin V hA hB u := by
  constructor
  · rintro ⟨t, hlt, hgt⟩
    have hA_lt : groupSupport V A hA u < t := by
      rw [groupSupport_def, Finset.sup'_lt_iff]
      intro a ha
      rw [siteSupport_eq_sup', Finset.sup'_lt_iff]
      intro j _
      rw [real_inner_comm]
      exact hlt a ha (V a j) (vertex_mem_siteBody V a j)
    have hB_lt : groupSupport V B hB (-u) < -t := by
      rw [groupSupport_def, Finset.sup'_lt_iff]
      intro b hb
      rw [siteSupport_eq_sup', Finset.sup'_lt_iff]
      intro j _
      rw [inner_neg_right, real_inner_comm]
      linarith [hgt b hb (V b j) (vertex_mem_siteBody V b j)]
    rw [signedMargin_def]
    linarith
  · intro hpos
    rw [signedMargin_def] at hpos
    refine ⟨(groupSupport V A hA u + (-groupSupport V B hB (-u))) / 2, ?_, ?_⟩
    · intro a ha x hx
      have h1 : inner ℝ x u ≤ siteSupport V a u := by
        rw [siteSupport_def]
        exact ConvexBody.inner_le_innerSupportFun u hx
      have h2 : siteSupport V a u ≤ groupSupport V A hA u := by
        rw [groupSupport_def]
        exact Finset.le_sup' (fun a' ↦ siteSupport V a' u) ha
      rw [real_inner_comm]
      linarith
    · intro b hb y hy
      have h1 : inner ℝ y (-u) ≤ siteSupport V b (-u) := by
        rw [siteSupport_def]
        exact ConvexBody.inner_le_innerSupportFun (-u) hy
      have h2 : siteSupport V b (-u) ≤ groupSupport V B hB (-u) := by
        rw [groupSupport_def]
        exact Finset.le_sup' (fun b' ↦ siteSupport V b' (-u)) hb
      rw [inner_neg_right] at h1
      rw [real_inner_comm]
      linarith

end ViewpointSelection

section CircleArcStabbing

/-- The `k`-th equispaced viewing angle `2 * π * k / N` on `S^1` for `k : Fin N`. -/
@[expose] noncomputable def equispacedViewAngle (N : ℕ) (k : Fin N) : ℝ :=
  2 * Real.pi * (k : ℝ) / (N : ℝ)

/-- Definitional unfolding of `equispacedViewAngle`. -/
theorem equispacedViewAngle_def (N : ℕ) (k : Fin N) :
    equispacedViewAngle N k = 2 * Real.pi * (k : ℝ) / (N : ℝ) := rfl

/-- The `k`-th equispaced planar unit viewing direction `(cos(2πk/N), sin(2πk/N))` in `ℝ^2`. -/
@[expose] noncomputable def equispacedPlanarDir (N : ℕ) (k : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  ConvexBody.planarUnitVec (equispacedViewAngle N k)

/-- Definitional unfolding of `equispacedPlanarDir`. -/
theorem equispacedPlanarDir_def (N : ℕ) (k : Fin N) :
    equispacedPlanarDir N k = ConvexBody.planarUnitVec (equispacedViewAngle N k) := rfl

/-- Every equispaced planar viewing direction has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_equispacedPlanarDir (N : ℕ) (k : Fin N) :
    ‖equispacedPlanarDir N k‖ = 1 :=
  ConvexBody.norm_planarUnitVec (equispacedViewAngle N k)

private lemma exists_planarUnitVec_of_norm_eq_one_local {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) : ∃ θ : ℝ, ConvexBody.planarUnitVec θ = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [← hnorm, hv, one_pow]
  set z : ℂ := ⟨v 0, v 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change √(v 0 ^ 2 + v 1 ^ 2) = 1
    rw [hsq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hznorm; norm_num at hznorm
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · change ConvexBody.planarUnitVec z.arg 0 = v 0
    rw [ConvexBody.planarUnitVec_zero_coord, Complex.cos_arg hz_ne, hznorm, div_one]
  · change ConvexBody.planarUnitVec z.arg 1 = v 1
    rw [ConvexBody.planarUnitVec_one_coord, Complex.sin_arg, hznorm, div_one]

private lemma planarUnitVec_add_pi (θ : ℝ) :
    ConvexBody.planarUnitVec (θ + Real.pi) = -ConvexBody.planarUnitVec θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

private lemma planarUnitVec_sub_pi (θ : ℝ) :
    ConvexBody.planarUnitVec (θ - Real.pi) = -ConvexBody.planarUnitVec θ := by
  ext i
  fin_cases i <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]

private lemma planarUnitVec_smul_sin_comb {θ₁ θ θ₂ : ℝ} :
    Real.sin (θ₂ - θ₁) • ConvexBody.planarUnitVec θ =
      Real.sin (θ₂ - θ) • ConvexBody.planarUnitVec θ₁ +
        Real.sin (θ - θ₁) • ConvexBody.planarUnitVec θ₂ := by
  ext i
  fin_cases i <;>
    simp [ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord, Real.sin_sub] <;>
    ring

private lemma siteSupport_smul_of_nonneg {E J : Type*} {d : ℕ}
    [Fintype J] [Nonempty J] (V : PolytopeScene E J d) (e : E)
    {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin d)) :
    siteSupport V e (c • u) = c * siteSupport V e u :=
  ConvexBody.innerSupportFun_smul_of_nonneg (siteBody V e) u hc

private lemma groupSupport_smul_of_nonneg {E J : Type*} {d : ℕ}
    [Fintype J] [Nonempty J] (V : PolytopeScene E J d) (A : Finset E) (hA : A.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin d)) :
    groupSupport V A hA (c • u) = c * groupSupport V A hA u := by
  simp only [groupSupport_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro a ha
    rw [siteSupport_smul_of_nonneg V a hc u]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun a' ↦ siteSupport V a' u) ha) hc
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · obtain ⟨a, ha⟩ := hA
      have h0 := Finset.le_sup' (fun a' ↦ siteSupport V a' ((0 : ℝ) • u)) ha
      rw [siteSupport_smul_of_nonneg V a le_rfl u, zero_mul] at h0
      simpa using h0
    · rw [← le_div_iff₀' hc_pos, Finset.sup'_le_iff]
      intro a ha
      rw [le_div_iff₀' hc_pos, ← siteSupport_smul_of_nonneg V a hc u]
      exact Finset.le_sup' (fun a' ↦ siteSupport V a' (c • u)) ha

private lemma signedMargin_smul_of_nonneg {E J : Type*} {d : ℕ}
    [Fintype J] [Nonempty J] (V : PolytopeScene E J d) {A B : Finset E}
    (hA : A.Nonempty) (hB : B.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (u : EuclideanSpace ℝ (Fin d)) :
    signedMargin V hA hB (c • u) = c * signedMargin V hA hB u := by
  rw [signedMargin_def, signedMargin_def, ← smul_neg, groupSupport_smul_of_nonneg V A hA hc,
    groupSupport_smul_of_nonneg V B hB hc]
  ring

private lemma groupSupport_add_le {E J : Type*} {d : ℕ}
    [Fintype J] [Nonempty J] (V : PolytopeScene E J d) (A : Finset E) (hA : A.Nonempty)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    groupSupport V A hA (u₁ + u₂) ≤ groupSupport V A hA u₁ + groupSupport V A hA u₂ := by
  rw [groupSupport_def, Finset.sup'_le_iff]
  intro a ha
  rw [siteSupport_eq_sup', Finset.sup'_le_iff]
  intro j _
  rw [inner_add_right]
  have h1 : inner ℝ (V a j) u₁ ≤ groupSupport V A hA u₁ := by
    rw [groupSupport_def]
    refine le_trans ?_ (Finset.le_sup' (fun a' ↦ siteSupport V a' u₁) ha)
    rw [siteSupport_eq_sup']
    exact Finset.le_sup' (fun j' ↦ inner ℝ (V a j') u₁) (Finset.mem_univ j)
  have h2 : inner ℝ (V a j) u₂ ≤ groupSupport V A hA u₂ := by
    rw [groupSupport_def]
    refine le_trans ?_ (Finset.le_sup' (fun a' ↦ siteSupport V a' u₂) ha)
    rw [siteSupport_eq_sup']
    exact Finset.le_sup' (fun j' ↦ inner ℝ (V a j') u₂) (Finset.mem_univ j)
  exact add_le_add h1 h2

private lemma signedMargin_add_ge {E J : Type*} {d : ℕ}
    [Fintype J] [Nonempty J] (V : PolytopeScene E J d) {A B : Finset E}
    (hA : A.Nonempty) (hB : B.Nonempty) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    signedMargin V hA hB u₁ + signedMargin V hA hB u₂ ≤ signedMargin V hA hB (u₁ + u₂) := by
  rw [signedMargin_def, signedMargin_def, signedMargin_def, neg_add]
  have hA_le := groupSupport_add_le V A hA u₁ u₂
  have hB_le := groupSupport_add_le V B hB (-u₁) (-u₂)
  linarith

private lemma signedMargin_add_neg_nonpos {E J : Type*} {d : ℕ}
    [Fintype J] [Nonempty J] (V : PolytopeScene E J d) {A B : Finset E}
    (hA : A.Nonempty) (hB : B.Nonempty) (u : EuclideanSpace ℝ (Fin d)) :
    signedMargin V hA hB u + signedMargin V hA hB (-u) ≤ 0 := by
  have hsum := signedMargin_add_ge V hA hB u (-u)
  have hzero : signedMargin V hA hB (u + -u) = 0 := by
    rw [add_neg_cancel, show (0 : EuclideanSpace ℝ (Fin d)) = (0 : ℝ) • u by simp,
      signedMargin_smul_of_nonneg V hA hB le_rfl u, zero_mul]
  linarith

private lemma continuous_finset_sup' {α X : Type*} [TopologicalSpace X]
    {S : Finset α} (hS : S.Nonempty) {f : α → X → ℝ}
    (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous fun x ↦ S.sup' hS (fun a ↦ f a x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have ha_cont : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have hs_cont : Continuous fun x ↦ s.sup' hs (fun b ↦ f b x) :=
      ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)
    have hfun : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty _) (fun b ↦ f b x)) =
        fun x ↦ f a x ⊔ s.sup' hs (fun b ↦ f b x) :=
      funext fun x ↦ Finset.sup'_cons hs _
    rw [hfun]
    exact ha_cont.sup hs_cont

private lemma continuous_signedMargin {E J : Type*} {d : ℕ}
    [Fintype J] [Nonempty J] (V : PolytopeScene E J d) {A B : Finset E}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    Continuous (signedMargin V hA hB) := by
  have hcont_group : ∀ (S : Finset E) (hS : S.Nonempty),
      Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ groupSupport V S hS u) := fun S hS ↦ by
    have heq : (fun u ↦ groupSupport V S hS u) =
        fun u ↦ S.sup' hS fun a ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ inner ℝ (V a j) u := by
      ext u; simp [groupSupport_def, siteSupport_eq_sup']
    rw [heq]
    refine continuous_finset_sup' hS fun a _ ↦ ?_
    refine continuous_finset_sup' Finset.univ_nonempty fun j _ ↦ ?_
    exact continuous_const.inner continuous_id
  have hsm : signedMargin V hA hB =
      fun u ↦ -groupSupport V A hA u - groupSupport V B hB (-u) :=
    funext (signedMargin_def V hA hB)
  rw [hsm]
  exact (hcont_group A hA).neg.sub ((hcont_group B hB).comp continuous_neg)

private lemma continuous_planarUnitVec_local : Continuous ConvexBody.planarUnitVec := by
  rw [continuous_iff_continuousAt]
  intro θ
  exact (ConvexBody.hasDerivAt_planarUnitVec θ).continuousAt

private lemma signedMargin_planarUnitVec_arc_convex {E J : Type*}
    [Fintype J] [Nonempty J] (V : PolytopeScene E J 2) {A B : Finset E}
    (hA : A.Nonempty) (hB : B.Nonempty) {θ₁ θ₂ : ℝ}
    (h1 : 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ₁))
    (h2 : 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ₂))
    (hdiff_pos : 0 < θ₂ - θ₁) (hdiff_lt : θ₂ - θ₁ < Real.pi) :
    ∀ θ ∈ Icc θ₁ θ₂, 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ) := by
  intro θ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hlt1
  · exact h1
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt2
  · exact h2
  have hsin_tot : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt
  have hsin1 : 0 < Real.sin (θ₂ - θ) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt2) (by linarith)
  have hsin2 : 0 < Real.sin (θ - θ₁) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt1) (by linarith)
  have hcomb := planarUnitVec_smul_sin_comb (θ₁ := θ₁) (θ := θ) (θ₂ := θ₂)
  have hval := congrArg (signedMargin V hA hB) hcomb
  rw [signedMargin_smul_of_nonneg V hA hB hsin_tot.le] at hval
  have hge := signedMargin_add_ge V hA hB
    (Real.sin (θ₂ - θ) • ConvexBody.planarUnitVec θ₁)
    (Real.sin (θ - θ₁) • ConvexBody.planarUnitVec θ₂)
  rw [signedMargin_smul_of_nonneg V hA hB hsin1.le,
    signedMargin_smul_of_nonneg V hA hB hsin2.le] at hge
  have hrhs_pos : 0 < Real.sin (θ₂ - θ) * signedMargin V hA hB (ConvexBody.planarUnitVec θ₁) +
      Real.sin (θ - θ₁) * signedMargin V hA hB (ConvexBody.planarUnitVec θ₂) :=
    add_pos (mul_pos hsin1 h1) (mul_pos hsin2 h2)
  have hmul_pos : 0 < Real.sin (θ₂ - θ₁) * signedMargin V hA hB (ConvexBody.planarUnitVec θ) :=
    lt_of_lt_of_le hrhs_pos (hge.trans_eq hval.symm)
  exact (mul_pos_iff_of_pos_left hsin_tot).mp hmul_pos

/-- **Planar witnessing-cone arc theorem (`sec:experiments`)**: for any planar polytope scene
`V : PolytopeScene E J 2` and any separated pair `(A, B) ∈ D(E)` in `polytopeApartnessTable V`,
the witnessing cone `{θ ∈ ℝ | 0 < signedMargin V hA hB (planarUnitVec θ)}` is the `2π`-periodic
translates of a single open arc `Ioo a b` of angular width `0 < b - a ≤ π`. -/
theorem witnessingAngles_eq_periodic_Ioo {E J : Type*} [Fintype E] [DecidableEq E]
    [Fintype J] [Nonempty J] (V : PolytopeScene E J 2) {A B : Finset E}
    (hAB : (A, B) ∈ disjointPairs E)
    (hbit : (polytopeApartnessTable V).bit A B = true) :
    let hA := (mem_disjointPairs_iff.mp hAB).1
    let hB := (mem_disjointPairs_iff.mp hAB).2.1
    ∃ a b : ℝ, 0 < b - a ∧ b - a ≤ Real.pi ∧
      ∀ θ : ℝ, 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ) ↔
        ∃ m : ℤ, θ + (m : ℝ) * (2 * Real.pi) ∈ Ioo a b := by
  intro hA hB
  have hdisj : Disjoint
      (convexHull ℝ (⋃ a ∈ A, (siteBody V a : Set (EuclideanSpace ℝ (Fin 2)))))
      (convexHull ℝ (⋃ b ∈ B, (siteBody V b : Set (EuclideanSpace ℝ (Fin 2))))) := by
    rw [polytopeApartnessTable_def, sceneApartnessTable_bit_eq_true_iff _ hAB] at hbit
    exact hbit
  obtain ⟨u₀, hu₀_norm, hu₀_pos⟩ := exists_unit_signedMargin_pos_of_disjoint V hA hB hdisj
  obtain ⟨θ₀, hθ₀_vec⟩ := exists_planarUnitVec_of_norm_eq_one_local hu₀_norm
  have hθ₀_pos : 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ₀) := by
    rwa [hθ₀_vec]
  let W : Set ℝ := {θ : ℝ | 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ)}
  have hW_open : IsOpen W :=
    isOpen_Ioi.preimage ((continuous_signedMargin V hA hB).comp continuous_planarUnitVec_local)
  have hW_per : ∀ (m : ℤ) (θ : ℝ), θ + (m : ℝ) * (2 * Real.pi) ∈ W ↔ θ ∈ W := fun m θ ↦ by
    have hper : Function.Periodic (fun t ↦ ConvexBody.planarUnitVec t) (2 * Real.pi) :=
      ConvexBody.planarUnitVec_periodic
    simp only [W, Set.mem_ofPred_eq, hper.int_mul m θ]
  have hW_antipodal : ∀ θ ∈ W, θ + Real.pi ∉ W := fun θ hθ hpi ↦ by
    have hneg : ConvexBody.planarUnitVec (θ + Real.pi) = -ConvexBody.planarUnitVec θ :=
      planarUnitVec_add_pi θ
    have hsum := signedMargin_add_neg_nonpos V hA hB (ConvexBody.planarUnitVec θ)
    change 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ) at hθ
    change 0 < signedMargin V hA hB (ConvexBody.planarUnitVec (θ + Real.pi)) at hpi
    rw [hneg] at hpi
    linarith
  have hθ₀_minus_pi : θ₀ - Real.pi ∉ W := fun hmem ↦ by
    have h := hW_antipodal (θ₀ - Real.pi) hmem
    rw [sub_add_cancel] at h
    exact h hθ₀_pos
  have hθ₀_plus_pi : θ₀ + Real.pi ∉ W := hW_antipodal θ₀ hθ₀_pos
  let S : Set ℝ := W ∩ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi)
  have hS_ne : S.Nonempty := ⟨θ₀, hθ₀_pos, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hS_bddBelow : BddBelow S := ⟨θ₀ - Real.pi, fun _ hx ↦ hx.2.1.le⟩
  have hS_bddAbove : BddAbove S := ⟨θ₀ + Real.pi, fun _ hx ↦ hx.2.2.le⟩
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have ha_ge : θ₀ - Real.pi ≤ a := le_csInf hS_ne fun _ hx ↦ hx.2.1.le
  have hb_le : b ≤ θ₀ + Real.pi := csSup_le hS_ne fun _ hx ↦ hx.2.2.le
  have ha_lt_θ₀ : a < θ₀ := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open θ₀ hθ₀_pos
    let ε := min (δ / 2) (Real.pi / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
    have hmem_S : θ₀ - ε ∈ S := by
      refine ⟨hδ_sub ?_, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      · linarith [min_le_right (δ / 2) (Real.pi / 2), Real.pi_pos]
      · linarith [Real.pi_pos]
    exact (csInf_le hS_bddBelow hmem_S).trans_lt (sub_lt_self θ₀ hε_pos)
  have hθ₀_lt_b : θ₀ < b := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open θ₀ hθ₀_pos
    let ε := min (δ / 2) (Real.pi / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
    have hmem_S : θ₀ + ε ∈ S := by
      refine ⟨hδ_sub ?_, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      · linarith [Real.pi_pos]
      · linarith [min_le_right (δ / 2) (Real.pi / 2), Real.pi_pos]
    exact (lt_add_of_pos_right θ₀ hε_pos).trans_le (le_csSup hS_bddAbove hmem_S)
  have hpair_lt_pi : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, θ₂ - θ₁ < Real.pi := by
    intro θ₁ hθ₁ θ₂ hθ₂
    by_contra hge
    rw [not_lt] at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have hpi : θ₂ = θ₁ + Real.pi := by linarith
      exact hW_antipodal θ₁ hθ₁.1 (hpi ▸ hθ₂.1)
    · have h1_lt : θ₁ < θ₀ := by
        by_contra h1ge
        rw [not_lt] at h1ge
        linarith [hθ₂.2.2]
      have h2_gt : θ₀ < θ₂ := by
        by_contra h2le
        rw [not_lt] at h2le
        linarith [hθ₁.2.1]
      have hL : ∀ θ ∈ Icc θ₁ θ₀, θ ∈ W :=
        signedMargin_planarUnitVec_arc_convex V hA hB hθ₁.1 hθ₀_pos
          (sub_pos.mpr h1_lt) (by linarith [hθ₁.2.1])
      have hR : ∀ θ ∈ Icc θ₀ θ₂, θ ∈ W :=
        signedMargin_planarUnitVec_arc_convex V hA hB hθ₀_pos hθ₂.1
          (sub_pos.mpr h2_gt) (by linarith [hθ₂.2.2])
      have hmid : θ₁ + Real.pi ∈ W := by
        rcases le_or_gt (θ₁ + Real.pi) θ₀ with hle | hgt'
        · exact hL (θ₁ + Real.pi) ⟨by linarith [Real.pi_pos], hle⟩
        · exact hR (θ₁ + Real.pi) ⟨hgt'.le, by linarith⟩
      exact hW_antipodal θ₁ hθ₁.1 hmid
  have hb_sub_a_le : b - a ≤ Real.pi := by
    by_contra hgt
    rw [not_le] at hgt
    let ε : ℝ := (b - a - Real.pi) / 3
    have hε_eq : ε = (b - a - Real.pi) / 3 := rfl
    have hε_pos : 0 < ε := by linarith [hε_eq]
    obtain ⟨θ₁, hθ₁_mem, hθ₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (show a < a + ε by linarith)
    obtain ⟨θ₂, hθ₂_mem, hθ₂_gt⟩ := exists_lt_of_lt_csSup hS_ne (show b - ε < b by linarith)
    have hlt := hpair_lt_pi θ₁ hθ₁_mem θ₂ hθ₂_mem
    linarith [hε_eq]
  have hIoo_sub_S : Ioo a b ⊆ S := by
    intro θ hθ
    obtain ⟨θ₁, hθ₁_mem, hθ₁_lt⟩ := exists_lt_of_csInf_lt hS_ne hθ.1
    obtain ⟨θ₂, hθ₂_mem, hθ₂_gt⟩ := exists_lt_of_lt_csSup hS_ne hθ.2
    have hW_θ : θ ∈ W := signedMargin_planarUnitVec_arc_convex V hA hB hθ₁_mem.1 hθ₂_mem.1
      (by linarith) (hpair_lt_pi θ₁ hθ₁_mem θ₂ hθ₂_mem) θ ⟨hθ₁_lt.le, hθ₂_gt.le⟩
    exact ⟨hW_θ, lt_of_le_of_lt ha_ge hθ.1, lt_of_lt_of_le hθ.2 hb_le⟩
  have hS_eq : S = Ioo a b := by
    refine subset_antisymm (fun θ hθ ↦ ?_) hIoo_sub_S
    have ha_le : a ≤ θ := csInf_le hS_bddBelow hθ
    have hb_ge : θ ≤ b := le_csSup hS_bddAbove hθ
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open θ hθ.1
    have hlt_a : a < θ := by
      let ε := min (δ / 2) ((θ - (θ₀ - Real.pi)) / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hθ.2.1))
      have hmem : θ - ε ∈ S := ⟨hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)),
        by linarith [min_le_right (δ / 2) ((θ - (θ₀ - Real.pi)) / 2)],
        by linarith [hθ.2.2]⟩
      exact (csInf_le hS_bddBelow hmem).trans_lt (sub_lt_self θ hε_pos)
    have hlt_b : θ < b := by
      let ε := min (δ / 2) ((θ₀ + Real.pi - θ) / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hθ.2.2))
      have hmem : θ + ε ∈ S := ⟨hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)),
        by linarith [hθ.2.1],
        by linarith [min_le_right (δ / 2) ((θ₀ + Real.pi - θ) / 2)]⟩
      exact (lt_add_of_pos_right θ hε_pos).trans_le (le_csSup hS_bddAbove hmem)
    exact ⟨hlt_a, hlt_b⟩
  refine ⟨a, b, sub_pos.mpr (ha_lt_θ₀.trans hθ₀_lt_b), hb_sub_a_le, fun θ ↦ ?_⟩
  constructor
  · intro hθ
    let m : ℤ := -⌊(θ - (θ₀ - Real.pi)) / (2 * Real.pi)⌋
    let θ' : ℝ := θ + (m : ℝ) * (2 * Real.pi)
    have hfl := Int.floor_le ((θ - (θ₀ - Real.pi)) / (2 * Real.pi))
    have hceil := Int.lt_floor_add_one ((θ - (θ₀ - Real.pi)) / (2 * Real.pi))
    have htwopi := Real.two_pi_pos
    have hlo : θ₀ - Real.pi ≤ θ' := by
      have hm_eq : (m : ℝ) = -(⌊(θ - (θ₀ - Real.pi)) / (2 * Real.pi)⌋ : ℝ) := by
        simp [m]
      rw [show θ' = θ + (m : ℝ) * (2 * Real.pi) from rfl, hm_eq]
      have h1 := mul_le_mul_of_nonneg_right hfl htwopi.le
      rw [div_mul_cancel₀ _ htwopi.ne'] at h1
      linarith
    have hhi : θ' < θ₀ + Real.pi := by
      have hm_eq : (m : ℝ) = -(⌊(θ - (θ₀ - Real.pi)) / (2 * Real.pi)⌋ : ℝ) := by
        simp [m]
      rw [show θ' = θ + (m : ℝ) * (2 * Real.pi) from rfl, hm_eq]
      have h1 := mul_lt_mul_of_pos_right hceil htwopi
      rw [add_mul, div_mul_cancel₀ _ htwopi.ne', one_mul] at h1
      linarith
    have hθ'_W : θ' ∈ W := (hW_per m θ).mpr hθ
    have hθ'_gt : θ₀ - Real.pi < θ' := by
      rcases eq_or_lt_of_le hlo with heq | hlt
      · exact False.elim (hθ₀_minus_pi (heq ▸ hθ'_W))
      · exact hlt
    have hθ'_S : θ' ∈ S := ⟨hθ'_W, hθ'_gt, hhi⟩
    rw [hS_eq] at hθ'_S
    exact ⟨m, hθ'_S⟩
  · rintro ⟨m, hm⟩
    have hθ'_W : θ + (m : ℝ) * (2 * Real.pi) ∈ W := (hIoo_sub_S hm).1
    exact (hW_per m θ).mp hθ'_W

private lemma two_pi_div_ceil_le {γ : ℝ} (hγ_pos : 0 < γ) :
    2 * Real.pi / ((Nat.ceil (1 / γ) : ℕ) : ℝ) ≤ γ * (2 * Real.pi) := by
  set N : ℕ := Nat.ceil (1 / γ)
  have hN_ge_one : 1 ≤ N := Nat.one_le_ceil_iff.mpr (one_div_pos.mpr hγ_pos)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hceil : 1 / γ ≤ (N : ℝ) := Nat.le_ceil (1 / γ)
  have hγN : 1 ≤ γ * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hceil hγ_pos.le
    rwa [mul_one_div_cancel hγ_pos.ne'] at hmul
  rw [div_le_iff₀ hN_pos]
  calc
    2 * Real.pi = 2 * Real.pi * 1 := by ring
    _ ≤ 2 * Real.pi * (γ * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hγN Real.two_pi_pos.le
    _ = γ * (2 * Real.pi) * (N : ℝ) := by ring

private lemma exists_equispacedViewAngle_shift_eq_mul_step {N : ℕ} (hN : 0 < N) (j : ℤ) :
    ∃ (k : Fin N) (m : ℤ),
      (j : ℝ) * (2 * Real.pi / (N : ℝ)) =
        equispacedViewAngle N k + (m : ℝ) * (2 * Real.pi) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN_int_pos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hN_int_ne : (N : ℤ) ≠ 0 := hN_int_pos.ne'
  let m : ℤ := j / (N : ℤ)
  let r : ℤ := j % (N : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg j hN_int_ne
  have hr_lt : r < (N : ℤ) := Int.emod_lt_of_pos j hN_int_pos
  let k : Fin N := ⟨r.toNat, by omega⟩
  have hk_cast : (k : ℝ) = (r : ℝ) := by
    change ((r.toNat : ℕ) : ℝ) = (r : ℝ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hr_nonneg]
  have hj_decomp : (j : ℝ) = (N : ℝ) * (m : ℝ) + (k : ℝ) := by
    have hdiv : (N : ℤ) * m + r = j := Int.mul_ediv_add_emod j (N : ℤ)
    have hdiv_real : ((N : ℤ) * m + r : ℤ) = (j : ℝ) := congrArg Int.cast hdiv
    push_cast at hdiv_real
    linarith
  refine ⟨k, m, ?_⟩
  rw [hj_decomp, equispacedViewAngle_def]
  field_simp [hN_ne]
  ring

private lemma exists_equispacedViewAngle_shift_mem_Icc {γ a b : ℝ}
    (hγ_pos : 0 < γ) (hlen : γ * (2 * Real.pi) ≤ b - a) :
    ∃ (k : Fin (Nat.ceil (1 / γ))) (m : ℤ),
      equispacedViewAngle (Nat.ceil (1 / γ)) k + (m : ℝ) * (2 * Real.pi) ∈ Icc a b := by
  set N : ℕ := Nat.ceil (1 / γ)
  have hN_ge_one : 1 ≤ N := Nat.one_le_ceil_iff.mpr (one_div_pos.mpr hγ_pos)
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
  set δ : ℝ := 2 * Real.pi / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos Real.two_pi_pos hN_pos
  have hδ_le_gamma : δ ≤ γ * (2 * Real.pi) := two_pi_div_ceil_le hγ_pos
  let j : ℤ := ⌈a / δ⌉
  have hj_lo : a ≤ (j : ℝ) * δ :=
    (div_le_iff₀ hδ_pos).mp (Int.le_ceil (a / δ))
  have hj_hi : (j : ℝ) * δ ≤ b := by
    have hlt : (j : ℝ) * δ < a + δ := by
      have hmul := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (a / δ)) hδ_pos
      rwa [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at hmul
    linarith [hδ_le_gamma.trans hlen]
  obtain ⟨k, m, hgrid_eq⟩ := exists_equispacedViewAngle_shift_eq_mul_step hN_pos_nat j
  exact ⟨k, m, hgrid_eq ▸ ⟨hj_lo, hj_hi⟩⟩

private lemma exists_equispacedViewAngle_shift_mem_Ioo_of_step_lt {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hlen : 2 * Real.pi / (N : ℝ) < b - a) :
    ∃ (k : Fin N) (m : ℤ),
      equispacedViewAngle N k + (m : ℝ) * (2 * Real.pi) ∈ Ioo a b := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set δ : ℝ := 2 * Real.pi / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos Real.two_pi_pos hN_pos
  let j : ℤ := ⌊a / δ⌋ + 1
  have hj_lo : a < (j : ℝ) * δ := by
    have hlt : a / δ < (j : ℝ) := by
      dsimp only [j]
      push_cast
      exact Int.lt_floor_add_one (a / δ)
    exact (div_lt_iff₀ hδ_pos).mp hlt
  have hj_hi : (j : ℝ) * δ < b := by
    have hle : (j : ℝ) * δ ≤ a + δ := by
      have hfloor : (⌊a / δ⌋ : ℝ) ≤ a / δ := Int.floor_le (a / δ)
      have h1 : (j : ℝ) ≤ a / δ + 1 := by
        dsimp only [j]
        push_cast
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 hδ_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at hmul
    linarith
  obtain ⟨k, m, hgrid_eq⟩ := exists_equispacedViewAngle_shift_eq_mul_step hN j
  exact ⟨k, m, hgrid_eq ▸ ⟨hj_lo, hj_hi⟩⟩

/-- **Planar polytope circle-arc stabbing bound (strict-width form, `sec:experiments`)**:
if every separated pair `(A, B)` of a planar polytope scene `V : PolytopeScene E J 2` has a
witnessing open arc `Ioo a b` of angular width `b - a > γ * (2 * π)` (`0 < γ ≤ 1`), then
`N = ⌈1 / γ⌉` equispaced planar directions `equispacedPlanarDir N k` certify every separated
pair (`0 < signedMargin` and `IsViewCertified`). -/
theorem equispaced_planarDirs_cover_polytope_of_lt {E J : Type*} [Fintype E] [DecidableEq E]
    [Fintype J] [Nonempty J] (V : PolytopeScene E J 2)
    {γ : ℝ} (hγ_pos : 0 < γ) (_hγ_le : γ ≤ 1)
    (hwide : ∀ {A B : Finset E} (hAB : (A, B) ∈ disjointPairs E),
      (polytopeApartnessTable V).bit A B = true →
      let hA := (mem_disjointPairs_iff.mp hAB).1
      let hB := (mem_disjointPairs_iff.mp hAB).2.1
      ∃ a b : ℝ, γ * (2 * Real.pi) < b - a ∧
        ∀ θ ∈ Ioo a b, 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ)) :
    ∀ {A B : Finset E} (hAB : (A, B) ∈ disjointPairs E),
      (polytopeApartnessTable V).bit A B = true →
      let hA := (mem_disjointPairs_iff.mp hAB).1
      let hB := (mem_disjointPairs_iff.mp hAB).2.1
      ∃ k : Fin (Nat.ceil (1 / γ)),
        0 < signedMargin V hA hB (equispacedPlanarDir (Nat.ceil (1 / γ)) k) ∧
        IsViewCertified (fun e ↦ (siteBody V e : Set (EuclideanSpace ℝ (Fin 2))))
          (equispacedPlanarDir (Nat.ceil (1 / γ)) k) (A, B) := by
  intro A B hAB hbit hA hB
  obtain ⟨a, b, hlen, harc⟩ := hwide hAB hbit
  set N : ℕ := Nat.ceil (1 / γ)
  have hN_ge_one : 1 ≤ N := Nat.one_le_ceil_iff.mpr (one_div_pos.mpr hγ_pos)
  have hN_pos_nat : 0 < N := by omega
  have hδ_le_gamma : 2 * Real.pi / (N : ℝ) ≤ γ * (2 * Real.pi) := two_pi_div_ceil_le hγ_pos
  obtain ⟨k, m, hmem⟩ :=
    exists_equispacedViewAngle_shift_mem_Ioo_of_step_lt hN_pos_nat (hδ_le_gamma.trans_lt hlen)
  have hpos : 0 < signedMargin V hA hB (equispacedPlanarDir N k) := by
    have hθ := harc _ hmem
    have hper := ConvexBody.planarUnitVec_periodic.int_mul m (equispacedViewAngle N k)
    rwa [equispacedPlanarDir, ← hper]
  exact ⟨k, hpos, (isViewCertified_siteBody_iff_signedMargin_pos V hA hB _).mpr hpos⟩

/-- **Planar polytope circle-arc stabbing bound (`⌊1 / γ⌋₊ + 1` form, `sec:experiments`)**:
if every separated pair `(A, B)` of a planar polytope scene `V : PolytopeScene E J 2` has
witnessing open arc width `b - a ≥ γ * (2 * π)` (`0 < γ ≤ 1`), then `N = ⌊1 / γ⌋₊ + 1`
equispaced planar directions certify every separated pair even at integer boundary values
`1 / γ ∈ ℕ`. -/
theorem equispaced_floor_add_one_planarDirs_cover_polytope {E J : Type*}
    [Fintype E] [DecidableEq E] [Fintype J] [Nonempty J] (V : PolytopeScene E J 2)
    {γ : ℝ} (hγ_pos : 0 < γ) (_hγ_le : γ ≤ 1)
    (hwide : ∀ {A B : Finset E} (hAB : (A, B) ∈ disjointPairs E),
      (polytopeApartnessTable V).bit A B = true →
      let hA := (mem_disjointPairs_iff.mp hAB).1
      let hB := (mem_disjointPairs_iff.mp hAB).2.1
      ∃ a b : ℝ, γ * (2 * Real.pi) ≤ b - a ∧
        ∀ θ ∈ Ioo a b, 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ)) :
    ∀ {A B : Finset E} (hAB : (A, B) ∈ disjointPairs E),
      (polytopeApartnessTable V).bit A B = true →
      let hA := (mem_disjointPairs_iff.mp hAB).1
      let hB := (mem_disjointPairs_iff.mp hAB).2.1
      ∃ k : Fin (Nat.floor (1 / γ) + 1),
        0 < signedMargin V hA hB (equispacedPlanarDir (Nat.floor (1 / γ) + 1) k) ∧
        IsViewCertified (fun e ↦ (siteBody V e : Set (EuclideanSpace ℝ (Fin 2))))
          (equispacedPlanarDir (Nat.floor (1 / γ) + 1) k) (A, B) := by
  intro A B hAB hbit hA hB
  obtain ⟨a, b, hlen, harc⟩ := hwide hAB hbit
  set N : ℕ := Nat.floor (1 / γ) + 1
  have hN_pos_nat : 0 < N := Nat.succ_pos _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
  have hfloor : 1 / γ < (N : ℝ) := by
    dsimp only [N]
    push_cast
    exact Nat.lt_floor_add_one (1 / γ)
  have hγN : 1 < γ * (N : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hfloor hγ_pos
    rwa [mul_one_div_cancel hγ_pos.ne'] at hmul
  have hδ_lt_gamma : 2 * Real.pi / (N : ℝ) < γ * (2 * Real.pi) := by
    rw [div_lt_iff₀ hN_pos]
    calc
      2 * Real.pi = 2 * Real.pi * 1 := by ring
      _ < 2 * Real.pi * (γ * (N : ℝ)) :=
        mul_lt_mul_of_pos_left hγN Real.two_pi_pos
      _ = γ * (2 * Real.pi) * (N : ℝ) := by ring
  obtain ⟨k, m, hmem⟩ :=
    exists_equispacedViewAngle_shift_mem_Ioo_of_step_lt hN_pos_nat (hδ_lt_gamma.trans_le hlen)
  have hpos : 0 < signedMargin V hA hB (equispacedPlanarDir N k) := by
    have hθ := harc _ hmem
    have hper := ConvexBody.planarUnitVec_periodic.int_mul m (equispacedViewAngle N k)
    rwa [equispacedPlanarDir, ← hper]
  exact ⟨k, hpos, (isViewCertified_siteBody_iff_signedMargin_pos V hA hB _).mpr hpos⟩

/-- **Planar polytope circle-arc stabbing bound (phase-offset `⌈1 / γ⌉` form, `sec:experiments`)**:
if every separated pair `(A, B)` of a planar polytope scene `V : PolytopeScene E J 2` has
witnessing open arc width `b - a ≥ γ * (2 * π)` (`0 < γ ≤ 1`), then there exists a single
phase offset `θ₀` such that `N = ⌈1 / γ⌉` equispaced planar directions
`ConvexBody.planarUnitVec (θ₀ + equispacedViewAngle N k)` certify every separated pair. -/
theorem exists_phase_equispaced_planarDirs_cover_polytope {E J : Type*}
    [Fintype E] [DecidableEq E] [Fintype J] [Nonempty J] (V : PolytopeScene E J 2)
    {γ : ℝ} (hγ_pos : 0 < γ) (_hγ_le : γ ≤ 1)
    (hwide : ∀ {A B : Finset E} (hAB : (A, B) ∈ disjointPairs E),
      (polytopeApartnessTable V).bit A B = true →
      let hA := (mem_disjointPairs_iff.mp hAB).1
      let hB := (mem_disjointPairs_iff.mp hAB).2.1
      ∃ a b : ℝ, γ * (2 * Real.pi) ≤ b - a ∧
        ∀ θ ∈ Ioo a b, 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ)) :
    ∃ θ₀ : ℝ, ∀ {A B : Finset E} (hAB : (A, B) ∈ disjointPairs E),
      (polytopeApartnessTable V).bit A B = true →
      let hA := (mem_disjointPairs_iff.mp hAB).1
      let hB := (mem_disjointPairs_iff.mp hAB).2.1
      ∃ k : Fin (Nat.ceil (1 / γ)),
        0 < signedMargin V hA hB
          (ConvexBody.planarUnitVec (θ₀ + equispacedViewAngle (Nat.ceil (1 / γ)) k)) := by
  classical
  set N : ℕ := Nat.ceil (1 / γ)
  have hN_ge_one : 1 ≤ N := Nat.one_le_ceil_iff.mpr (one_div_pos.mpr hγ_pos)
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
  set δ : ℝ := 2 * Real.pi / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos Real.two_pi_pos hN_pos
  have hδ_le_gamma : δ ≤ γ * (2 * Real.pi) := two_pi_div_ceil_le hγ_pos
  let sepPairs : Finset (Finset E × Finset E) :=
    (disjointPairs E).filter fun p ↦ (polytopeApartnessTable V).bit p.1 p.2 = true
  let arcLeft : Finset E × Finset E → ℝ := fun p ↦
    if hp : p ∈ sepPairs then
      let hp' := Finset.mem_filter.mp hp
      (hwide hp'.1 hp'.2).choose
    else 0
  let bad : Finset ℝ := sepPairs.image fun p ↦
    arcLeft p - (Int.floor (arcLeft p / δ) : ℝ) * δ
  obtain ⟨θ₀, hθ₀_mem, hθ₀_not_bad⟩ := (Set.Ioo_infinite hδ_pos).exists_notMem_finset bad
  refine ⟨θ₀, ?_⟩
  intro A B hAB hbit hA hB
  have hp_mem : (A, B) ∈ sepPairs := Finset.mem_filter.mpr ⟨hAB, hbit⟩
  have harc_spec := (hwide hAB hbit).choose_spec
  let a : ℝ := (hwide hAB hbit).choose
  let b : ℝ := harc_spec.choose
  have hlen : γ * (2 * Real.pi) ≤ b - a := harc_spec.choose_spec.1
  have harc : ∀ θ ∈ Ioo a b, 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ) :=
    harc_spec.choose_spec.2
  have ha_eq : arcLeft (A, B) = a := by
    simp only [arcLeft, hp_mem, ↓reduceDIte]; rfl
  let j : ℤ := ⌈(a - θ₀) / δ⌉
  have hj_ge : a ≤ θ₀ + (j : ℝ) * δ := by
    have hle := (div_le_iff₀ hδ_pos).mp (Int.le_ceil ((a - θ₀) / δ))
    linarith
  have hj_lt_add : θ₀ + (j : ℝ) * δ < a + δ := by
    have hlt := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((a - θ₀) / δ)) hδ_pos
    rw [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at hlt
    linarith
  have hj_gt : a < θ₀ + (j : ℝ) * δ := by
    refine lt_of_le_of_ne hj_ge fun heq ↦ hθ₀_not_bad ?_
    rw [Finset.mem_image]
    refine ⟨(A, B), hp_mem, ?_⟩
    rw [ha_eq]
    have hfloor_eq : ⌊a / δ⌋ = j := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hδ_pos]; linarith [hθ₀_mem.1]
      · rw [div_lt_iff₀ hδ_pos]; linarith [hθ₀_mem.2]
    rw [hfloor_eq]
    linarith
  have hj_lt_b : θ₀ + (j : ℝ) * δ < b := lt_of_lt_of_le hj_lt_add (by linarith)
  obtain ⟨k, m, hstep_eq⟩ := exists_equispacedViewAngle_shift_eq_mul_step hN_pos_nat j
  have hgrid_eq : θ₀ + (j : ℝ) * δ = (θ₀ + equispacedViewAngle N k) + (m : ℝ) * (2 * Real.pi) := by
    dsimp only [δ]
    rw [hstep_eq]
    ring
  have hmem_Ioo : (θ₀ + equispacedViewAngle N k) + (m : ℝ) * (2 * Real.pi) ∈ Ioo a b :=
    hgrid_eq ▸ ⟨hj_gt, hj_lt_b⟩
  refine ⟨k, ?_⟩
  have hθ := harc _ hmem_Ioo
  have hper := ConvexBody.planarUnitVec_periodic.int_mul m (θ₀ + equispacedViewAngle N k)
  rwa [← hper]

/-- **Boundary counterexample for unshifted `⌈1 / γ⌉` open-arc covering (`main.tex` lines
708--713)**: on the planar two-point scene `V 0 0 = (0, 0)`, `V 1 0 = (0, 1)`, the separated pair
`({0}, {1})` has open witnessing cone `(0, π)` of angular measure `π = (1 / 2) * (2 * π)`
(`γ = 1 / 2`, `⌈1 / γ⌉ = 2`), yet neither of the `2` unshifted equispaced planar directions
`equispacedPlanarDir 2 k` (`(1, 0)` and `(-1, 0)`) achieves `0 < signedMargin`. -/
theorem not_equispaced_ceil_cover_polytope_boundary_witness :
    let V : PolytopeScene (Fin 2) (Fin 1) 2 := fun e _ ↦
      if e = 0 then 0 else (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    let A : Finset (Fin 2) := {0}
    let B : Finset (Fin 2) := {1}
    let hA : A.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
    let hB : B.Nonempty := ⟨1, Finset.mem_singleton_self 1⟩
    (A, B) ∈ disjointPairs (Fin 2) ∧
      (polytopeApartnessTable V).bit A B = true ∧
      (∀ θ : ℝ, 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ) ↔
        ∃ m : ℤ, θ + (m : ℝ) * (2 * Real.pi) ∈ Ioo 0 Real.pi) ∧
      (1 / 2 : ℝ) * (2 * Real.pi) ≤ Real.pi - 0 ∧
      Nat.ceil (1 / (1 / 2 : ℝ)) = 2 ∧
      ∀ k : Fin 2, ¬ (0 < signedMargin V hA hB (equispacedPlanarDir 2 k)) := by
  let V : PolytopeScene (Fin 2) (Fin 1) 2 := fun e _ ↦
    if e = 0 then 0 else (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let A : Finset (Fin 2) := {0}
  let B : Finset (Fin 2) := {1}
  have hA : A.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hB : B.Nonempty := ⟨1, Finset.mem_singleton_self 1⟩
  have hAB : (A, B) ∈ disjointPairs (Fin 2) := by
    rw [mem_disjointPairs_iff]
    refine ⟨hA, hB, ?_⟩
    simp [A, B]
  have hmargin_vec : ∀ u : EuclideanSpace ℝ (Fin 2), signedMargin V hA hB u = u 1 := fun u ↦ by
    have h0 : siteSupport V 0 u = 0 := by
      rw [siteSupport_eq_sup']
      simp [V]
    have h1 : siteSupport V 1 (-u) = -u 1 := by
      rw [siteSupport_eq_sup']
      simp [V, PiLp.inner_apply, Fin.sum_univ_two]
    have hgA : groupSupport V A hA u = 0 := by
      simp [groupSupport_def, A, h0]
    have hgB : groupSupport V B hB (-u) = -u 1 := by
      simp [groupSupport_def, B, h1]
    rw [signedMargin_def, hgA, hgB]
    ring
  have hbit : (polytopeApartnessTable V).bit A B = true := by
    rw [polytopeApartnessTable_def, sceneApartnessTable_bit_eq_true_iff _ hAB]
    refine disjoint_convexHull_of_signedMargin_pos V hA hB
      (u := ConvexBody.planarUnitVec (Real.pi / 2)) ?_
    rw [hmargin_vec, ConvexBody.planarUnitVec_one_coord, Real.sin_pi_div_two]
    norm_num
  have hcone : ∀ θ : ℝ, 0 < signedMargin V hA hB (ConvexBody.planarUnitVec θ) ↔
      ∃ m : ℤ, θ + (m : ℝ) * (2 * Real.pi) ∈ Ioo 0 Real.pi := fun θ ↦ by
    rw [hmargin_vec, ConvexBody.planarUnitVec_one_coord]
    constructor
    · intro hsin
      let m : ℤ := -⌊θ / (2 * Real.pi)⌋
      let θ' : ℝ := θ + (m : ℝ) * (2 * Real.pi)
      have htwopi := Real.two_pi_pos
      have hm_eq : (m : ℝ) = -(⌊θ / (2 * Real.pi)⌋ : ℝ) := by simp [m]
      have hlo : 0 ≤ θ' := by
        have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) htwopi.le
        rw [div_mul_cancel₀ _ htwopi.ne'] at hfl
        dsimp only [θ']; rw [hm_eq]; linarith
      have hhi : θ' < 2 * Real.pi := by
        have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) htwopi
        rw [add_mul, div_mul_cancel₀ _ htwopi.ne', one_mul] at hlt
        dsimp only [θ']; rw [hm_eq]; linarith
      have hsin' : 0 < Real.sin θ' := by
        have hper := Real.sin_periodic.int_mul m θ
        change 0 < Real.sin (θ + (m : ℝ) * (2 * Real.pi))
        rwa [hper]
      have hpos' : 0 < θ' := by
        rcases eq_or_lt_of_le hlo with h0 | hgt
        · rw [← h0, Real.sin_zero] at hsin'; exact False.elim (lt_irrefl 0 hsin')
        · exact hgt
      have hlt_pi : θ' < Real.pi := by
        by_contra hge
        rw [not_lt] at hge
        have : Real.sin θ' = -Real.sin (θ' - Real.pi) := by rw [Real.sin_sub_pi]; ring
        have hsub_nonneg : 0 ≤ Real.sin (θ' - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      exact ⟨m, hpos', hlt_pi⟩
    · rintro ⟨m, hlo, hhi⟩
      have hsin' : 0 < Real.sin (θ + (m : ℝ) * (2 * Real.pi)) :=
        Real.sin_pos_of_pos_of_lt_pi hlo hhi
      have hper := Real.sin_periodic.int_mul m θ
      rwa [hper] at hsin'
  have hceil : Nat.ceil (1 / (1 / 2 : ℝ)) = 2 := by norm_num
  have hmiss : ∀ k : Fin 2, ¬ (0 < signedMargin V hA hB (equispacedPlanarDir 2 k)) := by
    intro k
    rw [hmargin_vec, equispacedPlanarDir_def, ConvexBody.planarUnitVec_one_coord,
      equispacedViewAngle_def]
    fin_cases k
    · simp
    · norm_num [show 2 * Real.pi * 1 / 2 = Real.pi by ring]
  exact ⟨hAB, hbit, hcone, by linarith, hceil, hmiss⟩

/-- **Planar circle-arc stabbing bound on `S^1` (`sec:experiments`)**: if every separated pair
`(A, B)` of a planar scene admits a closed witnessing angle arc `[a, b]` of angular width
`b - a ≥ γ * (2 * π)` (`0 < γ ≤ 1`) on which a `2π`-periodic predicate `certifiedArc` holds,
then `N = ⌈1 / γ⌉` equispaced viewing angles `equispacedViewAngle N k` (`k : Fin N`) certify
every separated pair. -/
theorem equispaced_views_cover_arcs {E : Type*} [Fintype E] [DecidableEq E]
    (tbl : ApartnessTable E) (certifiedArc : ℝ → Finset E × Finset E → Prop)
    (hper : ∀ p : Finset E × Finset E, Function.Periodic (fun θ ↦ certifiedArc θ p) (2 * Real.pi))
    {γ : ℝ} (hγ_pos : 0 < γ) (_hγ_le : γ ≤ 1)
    (harcs : ∀ {A B : Finset E}, (A, B) ∈ disjointPairs E → tbl.bit A B = true →
      ∃ a b : ℝ, γ * (2 * Real.pi) ≤ b - a ∧ ∀ θ ∈ Icc a b, certifiedArc θ (A, B)) :
    ∀ {A B : Finset E}, (A, B) ∈ disjointPairs E → tbl.bit A B = true →
      ∃ k : Fin (Nat.ceil (1 / γ)),
        certifiedArc (equispacedViewAngle (Nat.ceil (1 / γ)) k) (A, B) := by
  intro A B hAB hbit
  obtain ⟨a, b, hlen, hcert⟩ := harcs hAB hbit
  obtain ⟨k, m, hmem⟩ := exists_equispacedViewAngle_shift_mem_Icc hγ_pos hlen
  refine ⟨k, ?_⟩
  have hθ := hcert _ hmem
  have hshift := (hper (A, B)).int_mul m (equispacedViewAngle (Nat.ceil (1 / γ)) k)
  exact hshift ▸ hθ

/-- Corollary of `equispaced_views_cover_arcs` stated directly in terms of unit viewing
directions `equispacedPlanarDir N k` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem equispaced_planarDirs_cover_arcs {E : Type*} [Fintype E] [DecidableEq E]
    (tbl : ApartnessTable E)
    (certifiedDir : EuclideanSpace ℝ (Fin 2) → Finset E × Finset E → Prop)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (harcs : ∀ {A B : Finset E}, (A, B) ∈ disjointPairs E → tbl.bit A B = true →
      ∃ a b : ℝ, γ * (2 * Real.pi) ≤ b - a ∧
        ∀ θ ∈ Icc a b, certifiedDir (ConvexBody.planarUnitVec θ) (A, B)) :
    ∀ {A B : Finset E}, (A, B) ∈ disjointPairs E → tbl.bit A B = true →
      ∃ k : Fin (Nat.ceil (1 / γ)),
        certifiedDir (equispacedPlanarDir (Nat.ceil (1 / γ)) k) (A, B) :=
  equispaced_views_cover_arcs tbl (fun θ p ↦ certifiedDir (ConvexBody.planarUnitVec θ) p)
    (fun p θ ↦ by dsimp only; rw [ConvexBody.planarUnitVec_add_two_pi]) hγ_pos hγ_le harcs

end CircleArcStabbing

end Papers.arxiv_2606_18486
