module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Papers.arxiv_2610_24191.StateOfPlay

/-!
# Riemannian Neighborhood Uniqueness of Karcher Means in Orbit Spaces

This file formalizes Section 2.4 (`prop:riemannian`, `CurrentState.tex:217-280`) of Mixon,
Needham, and Willey, *Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`),
under standard Lean axioms:

* Regular and irregular points (`IsRegularPoint`, `IsIrregularPoint`), orbit-invariance of
  regularity, and fixed-point hyperplane union characterization.
* Separating hyperplanes `perpSubspace y g = (y - g y)ᗮ`, exact orthogonal projection distance
  `infDist_perpSubspace_eq`, and the Riemannian injectivity radius `riemannianRadius G y`.
* Local isometry and orbit-disjointness of `orbitMk G` on `Metric.ball y (riemannianRadius G y)`.
* Proposition `prop:riemannian` (`existsUnique_isKarcherMeanMetric_in_ball`,
  `existsUnique_isKarcherMeanMetric_in_ball_of_sup'_lt`) and an unconditional non-degenerate
  joint-hypothesis witness (`existsUnique_isKarcherMeanMetric_in_ball_nonvacuous`).
-/

public section

namespace Papers.arxiv_2610_24191

open Metric
open scoped Pointwise RealInnerProductSpace Topology

section RiemannianApproach

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A point $x \in V$ is regular for the $G$-action if no non-identity element of $G$ fixes $x$. -/
def IsRegularPoint (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x : V) : Prop := ∀ g ∈ G, g ≠ 1 → g x ≠ x

theorem isRegularPoint_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    IsRegularPoint G = fun x : V ↦ ∀ g ∈ G, g ≠ 1 → g x ≠ x := by rfl

@[simp, grind =]
theorem isRegularPoint_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x : V) :
    IsRegularPoint G x ↔ ∀ g ∈ G, g ≠ 1 → g x ≠ x := by rfl

theorem isRegularPoint_iff_subgroup (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x : V) :
    IsRegularPoint G x ↔ ∀ g : G, g ≠ 1 → (g : V ≃ₗᵢ[ℝ] V) x ≠ x := by
  rw [isRegularPoint_iff]
  exact ⟨fun h g hg1 ↦ h g.1 g.2 (fun heq ↦ hg1 (Subtype.ext heq)),
    fun h g hgG hg1 ↦ h ⟨g, hgG⟩ (fun heq ↦ hg1 (congrArg Subtype.val heq))⟩

/-- A point $x \in V$ is irregular for the $G$-action if it is fixed by some non-identity element
of $G$. -/
def IsIrregularPoint (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x : V) : Prop := ¬ IsRegularPoint G x

theorem isIrregularPoint_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    IsIrregularPoint G = fun x : V ↦ ¬ IsRegularPoint G x := by rfl

@[simp, grind =]
theorem isIrregularPoint_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x : V) :
    IsIrregularPoint G x ↔ ¬ IsRegularPoint G x := by rfl

private theorem isRegularPoint_smul_imp (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (h : G) {x : V}
    (hx : IsRegularPoint G x) : IsRegularPoint G ((h : V ≃ₗᵢ[ℝ] V) x) := by
  rw [isRegularPoint_iff_subgroup] at hx ⊢
  intro g hg1 hfix
  have hconj_ne : h⁻¹ * g * h ≠ 1 := fun heq ↦ hg1 <| by
    calc g = h * (h⁻¹ * g * h) * h⁻¹ := by group
      _ = 1 := by rw [heq]; group
  apply hx (h⁻¹ * g * h) hconj_ne
  change ((h⁻¹ : G) : V ≃ₗᵢ[ℝ] V) ((g : V ≃ₗᵢ[ℝ] V) ((h : V ≃ₗᵢ[ℝ] V) x)) = x
  rw [hfix]; change ((h⁻¹ * h : G) : V ≃ₗᵢ[ℝ] V) x = x; simp

/-- Orbit-invariance of regularity: $h x$ is regular if and only if $x$ is regular. -/
theorem isRegularPoint_smul_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (h : G) (x : V) :
    IsRegularPoint G ((h : V ≃ₗᵢ[ℝ] V) x) ↔ IsRegularPoint G x := by
  refine ⟨fun hhx ↦ ?_, isRegularPoint_smul_imp G h⟩
  have hinv := isRegularPoint_smul_imp G h⁻¹ hhx
  change IsRegularPoint G (((h⁻¹ * h : G) : V ≃ₗᵢ[ℝ] V) x) at hinv; simpa using hinv

/-- Orbit-invariance of irregularity. -/
theorem isIrregularPoint_smul_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (h : G) (x : V) :
    IsIrregularPoint G ((h : V ≃ₗᵢ[ℝ] V) x) ↔ IsIrregularPoint G x := by
  simp only [isIrregularPoint_iff, isRegularPoint_smul_iff]

/-- The set of irregular points in $V$ is the union over $g \in G \setminus \{1\}$ of the
fixed-point subspaces $\ker(\mathrm{id} - g)$. -/
theorem setOf_not_isRegularPoint_eq_biUnion_ker (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    {x : V | ¬ IsRegularPoint G x} =
      ⋃ g ∈ (G : Set (V ≃ₗᵢ[ℝ] V)) \ {1},
        (LinearMap.ker (LinearMap.id - g.toLinearMap) : Set V) := by
  ext x; simp only [Set.mem_ofPred_eq, isRegularPoint_iff, Set.mem_iUnion, Set.mem_sdiff,
    SetLike.mem_coe, Set.mem_singleton_iff, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]; push Not
  exact ⟨fun ⟨g, hgG, hg1, hgx⟩ ↦ ⟨g, ⟨hgG, hg1⟩, hgx.symm⟩,
    fun ⟨g, ⟨hgG, hg1⟩, hgx⟩ ↦ ⟨g, hgG, hg1, hgx.symm⟩⟩

/-- Orthogonal complement hyperplane $(y - g y)^\perp$ separating $y$ from $g y$. -/
noncomputable def perpSubspace (y : V) (g : V ≃ₗᵢ[ℝ] V) : Submodule ℝ V :=
  (Submodule.span ℝ {y - g y})ᗮ

theorem perpSubspace_def (y : V) (g : V ≃ₗᵢ[ℝ] V) :
    perpSubspace y g = (Submodule.span ℝ {y - g y})ᗮ := by rfl

@[simp, grind =]
theorem mem_perpSubspace_iff (y : V) (g : V ≃ₗᵢ[ℝ] V) (x : V) :
    x ∈ perpSubspace y g ↔ ⟪x, y - g y⟫ = 0 := by
  rw [perpSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- Any point fixed by $g \in O(V)$ lies in the hyperplane $(y - g y)^\perp$. -/
theorem mem_perpSubspace_of_eq (y : V) {g : V ≃ₗᵢ[ℝ] V} {x : V} (hx : g x = x) :
    x ∈ perpSubspace y g := by
  rw [mem_perpSubspace_iff, inner_sub_right, ← LinearIsometryEquiv.inner_map_map g x y, hx,
    sub_self]

/-- Riemannian injectivity-radius bound at $y \in V$:
$r(y) = \frac{1}{2} \min_{g \in G \setminus \{1\}} \mathrm{dist}(y, (y - g y)^\perp)$. -/
noncomputable def riemannianRadius (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (y : V) : ℝ :=
  (1 / 2 : ℝ) *
    ⨅ g : {g : G // g ≠ 1}, Metric.infDist y (perpSubspace y (g.1 : V ≃ₗᵢ[ℝ] V) : Set V)

theorem riemannianRadius_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    riemannianRadius G = fun y : V ↦ (1 / 2 : ℝ) * ⨅ g : {g : G // g ≠ 1},
      Metric.infDist y (perpSubspace y (g.1 : V ≃ₗᵢ[ℝ] V) : Set V) := by rfl

@[grind =]
theorem riemannianRadius_apply (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (y : V) :
    riemannianRadius G y = (1 / 2 : ℝ) * ⨅ g : {g : G // g ≠ 1},
      Metric.infDist y (perpSubspace y (g.1 : V ≃ₗᵢ[ℝ] V) : Set V) := by rfl

/-- Exact Euclidean distance from $y$ to $(y - g y)^\perp$ for any $g \in O(V)$: the midpoint
$\frac{1}{2}(y + g y)$ is the orthogonal projection of $y$ onto $(y - g y)^\perp$, giving distance
$\frac{1}{2}\|y - g y\|$. -/
theorem infDist_perpSubspace_eq (y : V) (g : V ≃ₗᵢ[ℝ] V) :
    Metric.infDist y (perpSubspace y g : Set V) = (1 / 2 : ℝ) * ‖y - g y‖ := by
  let p₀ : V := (2 : ℝ)⁻¹ • (y + g y)
  have hp₀_mem : p₀ ∈ perpSubspace y g := by
    rw [mem_perpSubspace_iff, real_inner_smul_left, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_comm (g y) y, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]; ring
  have hyp₀ : y - p₀ = (2 : ℝ)⁻¹ • (y - g y) := by dsimp [p₀]; module
  have hdist_p₀ : dist y p₀ = (1 / 2 : ℝ) * ‖y - g y‖ := by
    rw [dist_eq_norm, hyp₀, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  apply le_antisymm (hdist_p₀ ▸ Metric.infDist_le_dist_of_mem hp₀_mem)
  refine (Metric.le_infDist ⟨0, (perpSubspace y g).zero_mem⟩).mpr fun z hz ↦ ?_
  have hpz_mem : p₀ - z ∈ perpSubspace y g := (perpSubspace y g).sub_mem hp₀_mem hz
  have horth : ⟪y - p₀, p₀ - z⟫ = 0 := by
    rw [hyp₀, real_inner_smul_left, real_inner_comm (p₀ - z) (y - g y),
      (mem_perpSubspace_iff y g (p₀ - z)).mp hpz_mem, mul_zero]
  have hsplit : y - z = (y - p₀) + (p₀ - z) := by abel
  have hpyth : ((1 / 2 : ℝ) * ‖y - g y‖) ^ 2 ≤ ‖y - z‖ ^ 2 := by
    rw [hsplit, @norm_add_sq_real V, horth, ← dist_eq_norm y p₀, hdist_p₀]
    linarith [sq_nonneg ‖p₀ - z‖]
  rw [dist_eq_norm]; nlinarith [norm_nonneg (y - g y), norm_nonneg (y - z)]

/-- For any $G \le O(V)$ and $g \in G \setminus \{1\}$, $4 r(y) \le \|y - g y\|$. -/
theorem four_mul_riemannianRadius_le_norm_sub (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (y : V) {g : G}
    (hg : g ≠ 1) : 4 * riemannianRadius G y ≤ ‖y - (g : V ≃ₗᵢ[ℝ] V) y‖ := by
  have hbdd : BddBelow (Set.range fun k : {g : G // g ≠ 1} ↦
      Metric.infDist y (perpSubspace y (k.1 : V ≃ₗᵢ[ℝ] V) : Set V)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact Metric.infDist_nonneg⟩
  have hle := (ciInf_le hbdd ⟨g, hg⟩).trans_eq (infDist_perpSubspace_eq y g.1)
  rw [riemannianRadius_apply]; linarith

/-- Positivity of `riemannianRadius G y` when $G$ is finite and nontrivial and $y$ is regular. -/
theorem riemannianRadius_pos (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] [Nontrivial G] {y : V}
    (hy : IsRegularPoint G y) : 0 < riemannianRadius G y := by
  obtain ⟨g₁, hg₁⟩ := exists_ne (1 : G)
  obtain ⟨k₀, -, hk₀⟩ := Set.exists_min_image Set.univ
    (fun k : {g : G // g ≠ 1} ↦ Metric.infDist y (perpSubspace y (k.1 : V ≃ₗᵢ[ℝ] V) : Set V))
    Set.finite_univ ⟨⟨g₁, hg₁⟩, Set.mem_univ _⟩
  have hne : (k₀.1 : V ≃ₗᵢ[ℝ] V) y ≠ y := (isRegularPoint_iff_subgroup G y).mp hy k₀.1 k₀.2
  have hpos : 0 < Metric.infDist y (perpSubspace y (k₀.1 : V ≃ₗᵢ[ℝ] V) : Set V) := by
    rw [infDist_perpSubspace_eq]; linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)]
  have : Nonempty {g : G // g ≠ 1} := ⟨⟨g₁, hg₁⟩⟩
  have hle : Metric.infDist y (perpSubspace y (k₀.1 : V ≃ₗᵢ[ℝ] V) : Set V) ≤
      ⨅ k : {g : G // g ≠ 1}, Metric.infDist y (perpSubspace y (k.1 : V ≃ₗᵢ[ℝ] V) : Set V) :=
    le_ciInf fun k ↦ hk₀ k (Set.mem_univ k)
  rw [riemannianRadius_apply]; linarith

private theorem two_mul_riemannianRadius_lt_norm_sub_smul (G : Subgroup (V ≃ₗᵢ[ℝ] V))
    {y p q : V} (hp : p ∈ Metric.ball y (riemannianRadius G y))
    (hq : q ∈ Metric.ball y (riemannianRadius G y)) {g : G} (hg : g ≠ 1) :
    2 * riemannianRadius G y < ‖p - (g : V ≃ₗᵢ[ℝ] V) q‖ := by
  have hp' : ‖p - y‖ < riemannianRadius G y := by simpa [Metric.mem_ball, dist_eq_norm] using hp
  have hq' : ‖q - y‖ < riemannianRadius G y := by simpa [Metric.mem_ball, dist_eq_norm] using hq
  have h4 := four_mul_riemannianRadius_le_norm_sub G y hg
  have hsplit : y - (g : V ≃ₗᵢ[ℝ] V) y =
      (y - p) + (p - (g : V ≃ₗᵢ[ℝ] V) q) + (g : V ≃ₗᵢ[ℝ] V) (q - y) := by simp [map_sub]
  have htri : ‖y - (g : V ≃ₗᵢ[ℝ] V) y‖ ≤ ‖p - y‖ + ‖p - (g : V ≃ₗᵢ[ℝ] V) q‖ + ‖q - y‖ := by
    rw [hsplit]
    have h1 := norm_add_le ((y - p) + (p - (g : V ≃ₗᵢ[ℝ] V) q)) ((g : V ≃ₗᵢ[ℝ] V) (q - y))
    have h2 := norm_add_le (y - p) (p - (g : V ≃ₗᵢ[ℝ] V) q)
    rw [LinearIsometryEquiv.norm_map] at h1; rw [norm_sub_rev y p] at h2; linarith
  linarith

/-- Every point in the open ball $B(y, r(y))$ around a regular point $y$ is regular. -/
theorem isRegularPoint_of_mem_ball_riemannianRadius (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G]
    [Nontrivial G] {y : V} (hy : IsRegularPoint G y) {p : V}
    (hp : p ∈ Metric.ball y (riemannianRadius G y)) : IsRegularPoint G p := by
  rw [isRegularPoint_iff_subgroup]; intro g hg heq
  have hlt := two_mul_riemannianRadius_lt_norm_sub_smul G hp hp hg
  rw [heq, sub_self, norm_zero] at hlt; linarith [riemannianRadius_pos G hy]

/-- Disjointness of non-identity $G$-translates of the open ball $B(y, r(y))$ around a regular
point $y$. -/
theorem smul_ball_inter_ball_riemannianRadius_eq_empty (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G]
    [Nontrivial G] {y : V} (hy : IsRegularPoint G y) {g : G} (hg : g ≠ 1) :
    (g • Metric.ball y (riemannianRadius G y)) ∩ Metric.ball y (riemannianRadius G y) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro p ⟨⟨q, hq, rfl⟩, hp⟩
  have hlt := two_mul_riemannianRadius_lt_norm_sub_smul G hp hq hg
  change 2 * riemannianRadius G y < ‖(g : V ≃ₗᵢ[ℝ] V) q - (g : V ≃ₗᵢ[ℝ] V) q‖ at hlt
  rw [sub_self, norm_zero] at hlt; linarith [riemannianRadius_pos G hy]

/-- Injectivity of the quotient map `orbitMk G` on $B(y, r(y))$. -/
theorem injOn_orbitMk_ball_riemannianRadius (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] [Nontrivial G]
    {y : V} (hy : IsRegularPoint G y) :
    Set.InjOn (orbitMk G) (Metric.ball y (riemannianRadius G y)) := by
  intro p hp q hq horb
  obtain ⟨g, rfl⟩ := (orbitMk_eq_orbitMk_iff G p q).mp horb
  by_contra hne
  have hg1 : g ≠ 1 := by rintro rfl; exact hne rfl
  have hmem : (g : V ≃ₗᵢ[ℝ] V) q ∈
      (g • Metric.ball y (riemannianRadius G y)) ∩ Metric.ball y (riemannianRadius G y) :=
    ⟨⟨q, hq, rfl⟩, hp⟩
  rw [smul_ball_inter_ball_riemannianRadius_eq_empty G hy hg1] at hmem; exact hmem

/-- Isometric property of the quotient map on $B(y, r(y))$: for all $p, q \in B(y, r(y))$,
$d([p], [q]) = \|p - q\|$ and the infimum over $G$ is uniquely attained at $1 \in G$. -/
theorem orbitDist_eq_norm_sub_of_mem_ball_riemannianRadius (G : Subgroup (V ≃ₗᵢ[ℝ] V))
    {y p q : V} (hp : p ∈ Metric.ball y (riemannianRadius G y))
    (hq : q ∈ Metric.ball y (riemannianRadius G y)) :
    orbitDist G p q = ‖p - q‖ ∧
      ∀ g : G, ‖p - (g : V ≃ₗᵢ[ℝ] V) q‖ = orbitDist G p q ↔ g = 1 := by
  have hp' : ‖p - y‖ < riemannianRadius G y := by simpa [Metric.mem_ball, dist_eq_norm] using hp
  have hq' : ‖q - y‖ < riemannianRadius G y := by simpa [Metric.mem_ball, dist_eq_norm] using hq
  have hpq_lt : ‖p - q‖ < 2 * riemannianRadius G y := by
    have h := norm_add_le (p - y) (y - q)
    rw [sub_add_sub_cancel, norm_sub_rev y q] at h; linarith
  have horb : orbitDist G p q = ‖p - q‖ := by
    apply le_antisymm (orbitDist_le_norm_sub G p q)
    rw [orbitDist_apply]; refine le_ciInf fun g ↦ ?_
    by_cases hg : g = 1
    · subst hg; simp
    · exact hpq_lt.le.trans (two_mul_riemannianRadius_lt_norm_sub_smul G hp hq hg).le
  refine ⟨horb, fun g ↦ ?_⟩; rw [horb]
  refine ⟨fun heq ↦ ?_, fun h1 ↦ by subst h1; simp⟩
  by_contra hg; linarith [two_mul_riemannianRadius_lt_norm_sub_smul G hp hq hg]

/-- For any finite $G \le O(V)$ and radius $\rho \in \mathbb{R}$, the image of the Euclidean ball
$B(y, \rho)$ under `orbitMk G` is the quotient metric ball $B([y], \rho)$ in $V / G$. -/
theorem image_orbitMk_ball_eq (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] (y : V) (ρ : ℝ) :
    orbitMk G '' Metric.ball y ρ = Metric.ball (orbitMk G y) ρ := by
  ext q; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Metric.mem_ball, dist_orbitMk]; rw [Metric.mem_ball, dist_eq_norm] at hp
    exact (orbitDist_le_norm_sub G p y).trans_lt hp
  · intro hq
    obtain ⟨w, rfl⟩ := orbitMk_surjective G q
    rw [Metric.mem_ball, dist_comm, dist_orbitMk] at hq
    obtain ⟨g, hg⟩ := exists_orbitDist_eq G y w
    refine ⟨(g : V ≃ₗᵢ[ℝ] V) w, ?_, orbitMk_smul G g w⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, hg]; exact hq

/-- When the orbit distance from a regular point $y$ to $z$ is less than `riemannianRadius G y`,
the orbit $[z]$ has a unique representative $p$ in $B(y, r(y))$. -/
theorem existsUnique_mem_ball_and_orbitMk_eq (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G]
    [Nontrivial G] {y : V} (hy : IsRegularPoint G y) {z : V}
    (hz : orbitDist G y z < riemannianRadius G y) :
    ∃! p : V, p ∈ Metric.ball y (riemannianRadius G y) ∧ orbitMk G p = orbitMk G z := by
  have hmem : orbitMk G z ∈ orbitMk G '' Metric.ball y (riemannianRadius G y) := by
    rw [image_orbitMk_ball_eq, Metric.mem_ball, dist_comm, dist_orbitMk]; exact hz
  obtain ⟨p, hp, hpz⟩ := hmem
  exact ⟨p, ⟨hp, hpz⟩, fun p' ⟨hp', hp'z⟩ ↦
    injOn_orbitMk_ball_riemannianRadius G hy hp' hp (hp'z.trans hpz.symm)⟩

/-- Explicit characterization of Karcher means inside the Riemannian ball: if $p_1, \dots, p_n \in
B(y, r(y))$ represent $[x_1], \dots, [x_n]$, then `euclideanMean p` lies in $B(y, r(y))$ and its
orbit is the unique Karcher mean of $[x_1], \dots, [x_n]$ contained in $\pi(B(y, r(y)))$. -/
theorem isKarcherMeanMetric_in_ball_iff_eq_euclideanMean (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G]
    {y : V} {n : ℕ} (hn : 0 < n)
    {x p : Fin n → V} (hp_ball : ∀ i : Fin n, p i ∈ Metric.ball y (riemannianRadius G y))
    (hp_orb : ∀ i : Fin n, orbitMk G (p i) = orbitMk G (x i)) :
    euclideanMean p ∈ Metric.ball y (riemannianRadius G y) ∧
      ∀ q : OrbitSpace G V,
        (q ∈ orbitMk G '' Metric.ball y (riemannianRadius G y) ∧
          IsKarcherMeanMetric (fun i ↦ orbitMk G (x i)) q) ↔
          q = orbitMk G (euclideanMean p) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmean_ball : euclideanMean p ∈ Metric.ball y (riemannianRadius G y) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : euclideanMean p - y = (n : ℝ)⁻¹ • ∑ i : Fin n, (p i - y) := by
      rw [euclideanMean_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hn',
        one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum_lt : (∑ i : Fin n, ‖p i - y‖) < ∑ _i : Fin n, riemannianRadius G y :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ by
        simpa [Metric.mem_ball, dist_eq_norm] using hp_ball i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_lt
      ((mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr (Nat.cast_pos.mpr hn))).trans_eq
        (inv_mul_cancel_left₀ hn' _))
  have hF_on_ball : ∀ m ∈ Metric.ball y (riemannianRadius G y), frechetFunctional G p m =
      ‖m - euclideanMean p‖ ^ 2 + (n : ℝ)⁻¹ * ∑ i : Fin n, ‖p i - euclideanMean p‖ ^ 2 :=
    fun m hm ↦ by
      rw [frechetFunctional_apply, ← mean_sq_norm_sub_eq hn p m]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← orbitDist_sq, (orbitDist_eq_norm_sub_of_mem_ball_riemannianRadius G hm (hp_ball i)).1]
  refine ⟨hmean_ball, fun q ↦ ?_⟩
  rw [show (fun i : Fin n ↦ orbitMk G (x i)) = fun i ↦ orbitMk G (p i) from
    funext fun i ↦ (hp_orb i).symm]
  constructor
  · rintro ⟨⟨m, hm_ball, rfl⟩, hkar⟩
    have hg1 : ∀ i : Fin n, ‖m - ((1 : G) : V ≃ₗᵢ[ℝ] V) (p i)‖ = orbitDist G m (p i) := fun i ↦ by
      simpa using (orbitDist_eq_norm_sub_of_mem_ball_riemannianRadius G hm_ball (hp_ball i)).1.symm
    simpa using congrArg (orbitMk G)
      (euclideanMean_eq_of_isKarcherMeanMetric_of_orbitDist_eq G hn hkar hg1)
  · rintro rfl; refine ⟨⟨euclideanMean p, hmean_ball, rfl⟩, ?_⟩
    rw [isKarcherMeanMetric_orbitMk_iff]
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmean_ball) fun m hm ↦ ?_
    change frechetFunctional G p (euclideanMean p) ≤ frechetFunctional G p m
    rw [hF_on_ball (euclideanMean p) hmean_ball, hF_on_ball m hm, sub_self, norm_zero]
    linarith [sq_nonneg ‖m - euclideanMean p‖]

/-- Uniqueness and existence of a Karcher mean in the Riemannian ball around a regular point $y$:
if $\mathrm{orbitDist}\, G\, y\, (x_i) < r(y)$ for all $i \in \{1, \dots, n\}$ ($n > 0$), then
there is a unique Karcher mean of $[x_1], \dots, [x_n]$ contained in $\pi(B(y, r(y)))$. -/
theorem existsUnique_isKarcherMeanMetric_in_ball (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G]
    [Nontrivial G] {y : V} (hy : IsRegularPoint G y) {n : ℕ} (hn : 0 < n)
    {x : Fin n → V} (hx : ∀ i : Fin n, orbitDist G y (x i) < riemannianRadius G y) :
    ∃! q : OrbitSpace G V, q ∈ orbitMk G '' Metric.ball y (riemannianRadius G y) ∧
      IsKarcherMeanMetric (fun i ↦ orbitMk G (x i)) q := by
  choose p hp_ball hp_orb using fun i : Fin n ↦
    (existsUnique_mem_ball_and_orbitMk_eq G hy (hx i)).exists
  obtain ⟨_, hiff⟩ := isKarcherMeanMetric_in_ball_iff_eq_euclideanMean G hn hp_ball hp_orb
  exact ⟨orbitMk G (euclideanMean p), (hiff _).mpr rfl, fun q hq ↦ (hiff q).mp hq⟩

/-- `Finset.sup'` formulation of `existsUnique_isKarcherMeanMetric_in_ball` matching the display
$\max_{i \in \{1, \dots, n\}} \min_{p \in [x_i]} \|p - y\| < r(y)$. -/
theorem existsUnique_isKarcherMeanMetric_in_ball_of_sup'_lt (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G]
    [Nontrivial G] {y : V} (hy : IsRegularPoint G y) {n : ℕ} (hn : 0 < n) {x : Fin n → V}
    (hx : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ orbitDist G (x i) y) <
      riemannianRadius G y) :
    ∃! q : OrbitSpace G V, q ∈ orbitMk G '' Metric.ball y (riemannianRadius G y) ∧
      IsKarcherMeanMetric (fun i ↦ orbitMk G (x i)) q :=
  existsUnique_isKarcherMeanMetric_in_ball G hy hn fun i ↦ by
    rw [orbitDist_comm]
    exact (Finset.le_sup' (fun j ↦ orbitDist G (x j) y) (Finset.mem_univ i)).trans_lt hx

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition `prop:riemannian` on
$\mathbb{R}^2 / \pm$: exhibits a finite nontrivial orthogonal group
`signGroup (EuclideanSpace ℝ (Fin 2))`, a regular point $y = (1, 0)$, and two non-aligned orbits
$[(1, 1/4)]$ and $[(-1, -1/4)]$ inside the Riemannian ball of radius $r(y) = 1/2$, concluding
unique Karcher mean existence in $\pi(B(y, r(y)))$. -/
theorem existsUnique_isKarcherMeanMetric_in_ball_nonvacuous :
    let V := EuclideanSpace ℝ (Fin 2)
    let G := signGroup V
    let y : V := WithLp.toLp 2 ![1, 0]
    let x : Fin 2 → V := ![WithLp.toLp 2 ![1, 1 / 4], WithLp.toLp 2 ![-1, -1 / 4]]
    Finite G ∧ Nontrivial G ∧ IsRegularPoint G y ∧
      Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
        (fun i ↦ orbitDist G (x i) y) < riemannianRadius G y ∧
      (∃! q : OrbitSpace G V, q ∈ orbitMk G '' Metric.ball y (riemannianRadius G y) ∧
        IsKarcherMeanMetric (fun i ↦ orbitMk G (x i)) q) := by
  intro V G y x
  have hnt : Nontrivial G := by
    refine ⟨⟨1, ⟨LinearIsometryEquiv.neg ℝ, mem_signGroup_iff.mpr (Or.inr rfl)⟩, fun h ↦ ?_⟩⟩
    have hy0 := congrArg (fun g : G ↦ ((g : V ≃ₗᵢ[ℝ] V) y).ofLp 0) h
    have hy0' : (1 : ℝ) = -1 := hy0
    norm_num at hy0'
  have hy_reg : IsRegularPoint G y := by
    rw [isRegularPoint_iff]
    intro g hgG hg1 heq
    rcases mem_signGroup_iff.mp hgG with rfl | rfl
    · exact hg1 rfl
    · have hy0 := congrArg (fun v : V ↦ v.ofLp 0) heq
      have hy0' : (-1 : ℝ) = 1 := hy0
      norm_num at hy0'
  have hrad : riemannianRadius G y = 1 / 2 := by
    let gneg : {g : G // g ≠ 1} :=
      ⟨⟨LinearIsometryEquiv.neg ℝ, mem_signGroup_iff.mpr (Or.inr rfl)⟩, fun h ↦ by
        have hy0 := congrArg (fun g : G ↦ ((g : V ≃ₗᵢ[ℝ] V) y).ofLp 0) h
        have hy0' : (-1 : ℝ) = 1 := hy0
        norm_num at hy0'⟩
    have huniq : ∀ g : {g : G // g ≠ 1}, g = gneg := fun g ↦ by
      apply Subtype.ext; apply Subtype.ext
      rcases mem_signGroup_iff.mp g.1.2 with h1 | hneg
      · exact absurd (Subtype.ext h1) g.2
      · exact hneg
    let _ : Unique {g : G // g ≠ 1} := ⟨⟨gneg⟩, huniq⟩
    rw [riemannianRadius_apply, ciInf_unique, huniq default, infDist_perpSubspace_eq]
    have hnorm : ‖y - (gneg.1 : V ≃ₗᵢ[ℝ] V) y‖ = 2 := by
      have hsq : ‖y - (gneg.1 : V ≃ₗᵢ[ℝ] V) y‖ ^ 2 = 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : (y - (gneg.1 : V ≃ₗᵢ[ℝ] V) y).ofLp 0 = 2 := by
          change (1 : ℝ) - (-1) = 2; norm_num
        have h1 : (y - (gneg.1 : V ≃ₗᵢ[ℝ] V) y).ofLp 1 = 0 := by
          change (0 : ℝ) - (-0) = 0; norm_num
        rw [h0, h1]; norm_num
      nlinarith [norm_nonneg (y - (gneg.1 : V ≃ₗᵢ[ℝ] V) y)]
    rw [hnorm]; norm_num
  have hsup : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
      (fun i ↦ orbitDist G (x i) y) < riemannianRadius G y := by
    rw [hrad]
    refine (Finset.sup'_lt_iff _).mpr fun i _ ↦ ?_
    fin_cases i
    · have hle : orbitDist G (x 0) y ≤ ‖x 0 - y‖ := orbitDist_le_norm_sub G (x 0) y
      have hlt : ‖x 0 - y‖ < 1 / 2 := by
        have hsq : ‖x 0 - y‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h0 : (x 0 - y).ofLp 0 = 0 := by change (1 : ℝ) - 1 = 0; norm_num
          have h1 : (x 0 - y).ofLp 1 = 1 / 4 := by change (1 / 4 : ℝ) - 0 = 1 / 4; norm_num
          rw [h0, h1]; norm_num
        nlinarith [norm_nonneg (x 0 - y)]
      exact hle.trans_lt hlt
    · have hle : orbitDist G (x 1) y ≤ ‖x 1 + y‖ := by
        rw [orbitDist_signGroup]; exact min_le_right _ _
      have hlt : ‖x 1 + y‖ < 1 / 2 := by
        have hsq : ‖x 1 + y‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h0 : (x 1 + y).ofLp 0 = 0 := by change (-1 : ℝ) + 1 = 0; norm_num
          have h1 : (x 1 + y).ofLp 1 = -(1 / 4) := by
            change (-1 / 4 : ℝ) + 0 = -(1 / 4); norm_num
          rw [h0, h1]; norm_num
        nlinarith [norm_nonneg (x 1 + y)]
      exact hle.trans_lt hlt
  exact ⟨instFiniteSignGroup V, hnt, hy_reg, hsup,
    existsUnique_isKarcherMeanMetric_in_ball_of_sup'_lt G hy_reg (by decide) hsup⟩

end RiemannianApproach

end Papers.arxiv_2610_24191
