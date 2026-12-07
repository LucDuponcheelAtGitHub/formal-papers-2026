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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2610_24191.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# The State of Play for Fréchet and Karcher Means in Orbit Spaces

This file formalizes the geometric, algebraic, and measure-theoretic results of Section 2
(`CurrentState.tex`, §§2.1 and 2.2) of Mixon, Needham, and Willey,
*Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean
axioms (with §2.3 in `IncidenceMaxCut.lean` / `Complexity.lean` and §2.4 in
`RiemannLocalMin.lean`).

## Source correspondence

* `lem.local min of min of cvx` (`CurrentState.tex:19-38`): `isMinOn_univ_of_isLocalMin_iInf` and
  `isMinOn_univ_of_isLocalMin_inf'`.
* `thm:euc_mean` (`CurrentState.tex:11-15, 41-53`):
  `euclideanMean_eq_of_isKarcherMeanMetric_of_orbitDist_eq`,
  `exists_orbitDist_eq_and_euclideanMean_of_isKarcherMeanMetric`, and
  `exists_euclideanMean_of_isKarcherMeanMetric`.
* `eqn:polar_frechet` and `lemma:equal_norm` / `lemma:means` (`CurrentState.tex:81-107`):
  `frechetFunctional_polar`, `iInf_frechetFunctional_eq_neg_iSup_sphere`,
  `norm_sq_eq_of_isFrechetMeanMetric`, `norm_eq_of_isFrechetMeanMetric`, and
  `orbitNorm_eq_of_isFrechetMeanMetric`.
* Sign-invariant two-point example (`CurrentState.tex:73-77`):
  `exists_ne_isFrechetMeanMetric_signGroup_two_of_inner_eq_zero` and
  `existsUnique_isFrechetMeanMetric_signGroup_two_of_inner_ne_zero`.
* `thm:unique` (`CurrentState.tex:64-70, 109-155`): `tupleFrechetFunctional`,
  `quadDiffFunctional`, `exists_ne_tuple_and_quadDiffFunctional_eq_zero_of_not_existsUnique`,
  `exists_quadDiffFunctional_ne_zero`,
  `exists_isClosed_nowhereDense_quadZeroLoci_existsUnique_isFrechetMeanMetric`,
  `measure_not_existsUnique_isFrechetMeanMetric_eq_zero`,
  `volume_not_existsUnique_isFrechetMeanMetric_euclideanSpace`,
  `exists_isSemialgebraic_isClosed_nowhereDense_existsUnique_isFrechetMeanMetric`, and
  `exists_isSemialgebraic_finMul_existsUnique_isFrechetMeanMetric`.
-/

public section

namespace Papers.arxiv_2610_24191

open MeasureTheory Metric
open scoped Pointwise RealInnerProductSpace Topology

/-! ## Karcher Means Are Euclidean Means -/

section KarcherAreEuclidean

/-- If a point locally minimizes the pointwise minimum of finitely many convex functions on a
real topological vector space, then it globally minimizes every active branch attaining that
minimum at the point. -/
theorem isMinOn_univ_of_isLocalMin_iInf {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] [Finite ι]
    {f : ι → V → ℝ} (hf : ∀ i : ι, ConvexOn ℝ Set.univ (f i)) {x₀ : V}
    (hloc : IsLocalMin (fun x ↦ ⨅ i : ι, f i x) x₀) {i_star : ι}
    (hatt : f i_star x₀ = ⨅ i : ι, f i x₀) (x : V) : f i_star x₀ ≤ f i_star x := by
  by_contra! hlt
  let seg : ℝ → V := fun t ↦ (1 - t) • x₀ + t • x
  have hseg_cont : Continuous seg := ((continuous_const.sub continuous_id).smul
    continuous_const).add (continuous_id.smul continuous_const)
  have hseg_zero : seg 0 = x₀ := by simp [seg]
  have hloc0 : {y : V | (⨅ i : ι, f i x₀) ≤ ⨅ i : ι, f i y} ∈ 𝓝 (seg 0) := hseg_zero.symm ▸ hloc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hseg_cont.continuousAt.preimage_mem_nhds hloc0)
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht_mem : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hge : (⨅ i : ι, f i x₀) ≤ ⨅ i : ι, f i (seg t) := hball ht_mem
  have hle_i : (⨅ i : ι, f i (seg t)) ≤ f i_star (seg t) :=
    ciInf_le (Set.finite_range fun i : ι ↦ f i (seg t)).bddBelow i_star
  have hcvx : f i_star (seg t) ≤ (1 - t) * f i_star x₀ + t * f i_star x :=
    (hf i_star).2 trivial trivial (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
  nlinarith

/-- `Finset.inf'` formulation of global optimality on every active branch of a local minimizer of
a finite minimum of convex functions. -/
theorem isMinOn_univ_of_isLocalMin_inf' {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → V → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) {x₀ : V}
    (hloc : IsLocalMin (fun x ↦ s.inf' hs (fun i ↦ f i x)) x₀) {i_star : ι} (hi : i_star ∈ s)
    (hatt : f i_star x₀ = s.inf' hs (fun i ↦ f i x₀)) (x : V) : f i_star x₀ ≤ f i_star x := by
  have : Nonempty ↥s := hs.to_subtype
  have heq : ∀ y : V, s.inf' hs (fun i ↦ f i y) = ⨅ j : ↥s, f j.1 y := fun y ↦ by
    apply le_antisymm (le_ciInf fun j ↦ Finset.inf'_le _ j.2)
    obtain ⟨j, hj, hmin⟩ := s.exists_mem_eq_inf' hs (fun i ↦ f i y)
    exact hmin ▸ ciInf_le (Set.finite_range fun k : ↥s ↦ f k.1 y).bddBelow ⟨j, hj⟩
  exact isMinOn_univ_of_isLocalMin_iInf (fun j : ↥s ↦ hf j.1 j.2) ((funext heq) ▸ hloc)
    (i_star := ⟨i_star, hi⟩) (hatt.trans (heq x₀)) x

private theorem convexOn_mean_sq_norm_sub {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (z : Fin n → V) :
    ConvexOn ℝ Set.univ (fun m : V ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - z i‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hlin : a * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - z i‖ ^ 2) +
      b * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖y - z i‖ ^ 2) =
      (n : ℝ)⁻¹ * (a * (∑ i : Fin n, ‖x - z i‖ ^ 2) + b * ∑ i : Fin n, ‖y - z i‖ ^ 2) := by ring
  rw [hlin]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : a • x + b • y - z i = a • (x - z i) + b • (y - z i) := by
    have hz : z i = a • z i + b • z i := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hz]
    module
  have htri : ‖a • x + b • y - z i‖ ≤ a * ‖x - z i‖ + b * ‖y - z i‖ := by
    rw [hsub]; refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x - z i‖ - ‖y - z i‖))]

section OrbitKarcher

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Representation of the lifted Fréchet functional on $V$ as the pointwise minimum over all
representative tuples $g \in G^n$ of convex squared-Euclidean-distance functionals. -/
theorem frechetFunctional_eq_iInf_tuple (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ}
    (x : Fin n → V) (m : V) :
    frechetFunctional G x m =
      ⨅ g : Fin n → G, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - (g i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 := by
  have hbdd : BddBelow (Set.range fun g : Fin n → G ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - (g i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2) := by
    refine ⟨0, ?_⟩; rintro _ ⟨g, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  apply le_antisymm
  · refine le_ciInf fun g ↦ ?_; rw [frechetFunctional_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [← orbitDist_sq]
    exact pow_le_pow_left₀ (orbitDist_nonneg G m (x i))
      (orbitDist_le_norm_sub_smul G m (x i) (g i)) 2
  · choose g₀ hg₀ using fun i : Fin n ↦ exists_orbitDist_eq G m (x i)
    refine (ciInf_le hbdd g₀).trans_eq ?_; rw [frechetFunctional_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← orbitDist_sq, hg₀ i]

/-- If $[y]$ is a Karcher mean of $[x_1], \dots, [x_n]$ and $g_i x_i$ is a closest orbit
representative to $y$ for every $i$, then $y$ equals the Euclidean mean of $g_1 x_1, \dots,
g_n x_n$. -/
theorem euclideanMean_eq_of_isKarcherMeanMetric_of_orbitDist_eq (G : Subgroup (V ≃ₗᵢ[ℝ] V))
    [Finite G] {n : ℕ} (hn : 0 < n) {x : Fin n → V} {y : V}
    (hy : IsKarcherMeanMetric (fun i ↦ orbitMk G (x i)) (orbitMk G y)) {g : Fin n → G}
    (hg : ∀ i : Fin n, ‖y - (g i : V ≃ₗᵢ[ℝ] V) (x i)‖ = orbitDist G y (x i)) :
    y = euclideanMean (fun i ↦ (g i : V ≃ₗᵢ[ℝ] V) (x i)) := by
  have hy' := (isKarcherMeanMetric_orbitMk_iff G x y).mp hy
  have hloc : IsLocalMin (fun m : V ↦ ⨅ a : Fin n → G,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - (a i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2) y :=
    (funext (frechetFunctional_eq_iInf_tuple G x)) ▸ hy'
  have hatt : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖y - (g i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 =
      ⨅ a : Fin n → G, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖y - (a i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 := by
    rw [← frechetFunctional_eq_iInf_tuple G x y, frechetFunctional_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← orbitDist_sq, hg i]
  have hmin := isMinOn_univ_of_isLocalMin_iInf
    (fun a : Fin n → G ↦ convexOn_mean_sq_norm_sub (fun i ↦ (a i : V ≃ₗᵢ[ℝ] V) (x i))) hloc hatt
  exact (forall_mean_sq_norm_sub_le_iff hn (fun i ↦ (g i : V ≃ₗᵢ[ℝ] V) (x i)) y).mp hmin

/-- Every Karcher mean representative $y \in V$ of a nonempty sample in $V / G$ admits closest
orbit representatives $g_i x_i$ whose Euclidean mean equals $y$. -/
theorem exists_orbitDist_eq_and_euclideanMean_of_isKarcherMeanMetric (G : Subgroup (V ≃ₗᵢ[ℝ] V))
    [Finite G] {n : ℕ} (hn : 0 < n) {x : Fin n → V} {y : V}
    (hy : IsKarcherMeanMetric (fun i ↦ orbitMk G (x i)) (orbitMk G y)) :
    ∃ g : Fin n → G, (∀ i : Fin n, ‖y - (g i : V ≃ₗᵢ[ℝ] V) (x i)‖ = orbitDist G y (x i)) ∧
      y = euclideanMean (fun i ↦ (g i : V ≃ₗᵢ[ℝ] V) (x i)) := by
  choose g hg using fun i : Fin n ↦ exists_orbitDist_eq G y (x i)
  exact ⟨g, hg, euclideanMean_eq_of_isKarcherMeanMetric_of_orbitDist_eq G hn hy hg⟩

/-- Structure theorem for Karcher means in finite orthogonal orbit spaces: if $[y]$ is a Karcher
mean of $[x_1], \dots, [x_n]$, then $y$ is the Euclidean mean of orbit representatives
$g_1 x_1, \dots, g_n x_n$ for some $g_1, \dots, g_n \in G$. -/
theorem exists_euclideanMean_of_isKarcherMeanMetric (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G]
    {n : ℕ} (hn : 0 < n) {x : Fin n → V} {y : V}
    (hy : IsKarcherMeanMetric (fun i ↦ orbitMk G (x i)) (orbitMk G y)) :
    ∃ g : Fin n → G, y = euclideanMean (fun i ↦ (g i : V ≃ₗᵢ[ℝ] V) (x i)) := by
  obtain ⟨g, -, hy_eq⟩ := exists_orbitDist_eq_and_euclideanMean_of_isKarcherMeanMetric G hn hy
  exact ⟨g, hy_eq⟩

end OrbitKarcher

end KarcherAreEuclidean

/-! ## Polar Fréchet Functional and Equal-Norm Lemma -/

section PolarAndEqualNorm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem ciInf_sub_mul_eq_sub_mul_ciSup {α : Type*} [Finite α] [Nonempty α] (c a : ℝ)
    (ha : 0 ≤ a) (φ : α → ℝ) :
    (⨅ g : α, (c - a * φ g)) = c - a * (⨆ g : α, φ g) := by
  obtain ⟨g₀, -, hg₀⟩ := Set.exists_max_image Set.univ φ Set.finite_univ
    ⟨Classical.arbitrary α, Set.mem_univ _⟩
  have hsup : (⨆ g : α, φ g) = φ g₀ :=
    le_antisymm (ciSup_le fun g ↦ hg₀ g (Set.mem_univ g))
      (le_ciSup (Set.finite_range φ).bddAbove g₀)
  rw [hsup]
  refine le_antisymm (ciInf_le (Set.finite_range _).bddBelow g₀) (le_ciInf fun g ↦ ?_)
  linarith [mul_le_mul_of_nonneg_left (hg₀ g (Set.mem_univ g)) ha]

/-- Polar decomposition of the lifted Fréchet functional along $m = \|m\| u$. -/
theorem frechetFunctional_polar (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ} (hn : 0 < n)
    (x : Fin n → V) {m u : V} (hm : m = ‖m‖ • u) :
    frechetFunctional G x m = ‖m‖ ^ 2 - (2 / (n : ℝ)) * ‖m‖ *
      (∑ i : Fin n, ⨆ g : G, ⟪u, (g : V ≃ₗᵢ[ℝ] V) (x i)⟫) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [frechetFunctional_apply]
  have hterm : ∀ i : Fin n, (⨅ g : G, ‖m - (g : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2) =
      (‖m‖ ^ 2 + ‖x i‖ ^ 2) - (2 * ‖m‖) * ⨆ g : G, ⟪u, (g : V ≃ₗᵢ[ℝ] V) (x i)⟫ := fun i ↦ by
    have hexp : ∀ g : G, ‖m - (g : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 =
        (‖m‖ ^ 2 + ‖x i‖ ^ 2) - (2 * ‖m‖) * ⟪u, (g : V ≃ₗᵢ[ℝ] V) (x i)⟫ := fun g ↦ by
      have hin : ⟪m, (g : V ≃ₗᵢ[ℝ] V) (x i)⟫ = ‖m‖ * ⟪u, (g : V ≃ₗᵢ[ℝ] V) (x i)⟫ := by
        conv_lhs => rw [hm]; exact real_inner_smul_left _ _ _
      rw [@norm_sub_sq_real V, LinearIsometryEquiv.norm_map, hin]; ring
    simp_rw [hexp]; exact ciInf_sub_mul_eq_sub_mul_ciSup _ _ (by positivity) _
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; field_simp; ring

private noncomputable def polarAlignment (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (x : Fin n → V) (u : V) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ⨆ g : G, ⟪u, (g : V ≃ₗᵢ[ℝ] V) (x i)⟫

private theorem frechetFunctional_smul_sphere (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ}
    (hn : 0 < n) (x : Fin n → V) (u : Metric.sphere (0 : V) 1) {r : ℝ} (hr : 0 ≤ r) :
    frechetFunctional G x (r • (u : V)) =
      r ^ 2 - 2 * r * polarAlignment G x (u : V) + (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 := by
  have hu : ‖(u : V)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hnorm : ‖r • (u : V)‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr]
  rw [frechetFunctional_polar G hn x (m := r • (u : V)) (by rw [hnorm]), hnorm]
  simp only [polarAlignment]; ring

private theorem bddAbove_polarAlignment_sq (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (x : Fin n → V) :
    BddAbove (Set.range fun u : Metric.sphere (0 : V) 1 ↦
      (max (polarAlignment G x (u : V)) 0) ^ 2) := by
  let B : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖
  have hB_nn : 0 ≤ B :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨B ^ 2, ?_⟩; rintro _ ⟨u, rfl⟩
  have hu : ‖(u : V)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hle : polarAlignment G x (u : V) ≤ B := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ciSup_le fun g ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    calc ⟪(u : V), (g : V ≃ₗᵢ[ℝ] V) (x i)⟫
        ≤ ‖(u : V)‖ * ‖(g : V ≃ₗᵢ[ℝ] V) (x i)‖ := real_inner_le_norm _ _
      _ = ‖x i‖ := by rw [hu, one_mul, LinearIsometryEquiv.norm_map]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le hle hB_nn) 2

private theorem ray_quad_ge_neg_max_sq {r s c : ℝ} (hr : 0 ≤ r) :
    -(max s 0) ^ 2 + c ≤ r ^ 2 - 2 * r * s + c := by
  rcases le_or_gt 0 s with hs | hs
  · rw [max_eq_left hs]; nlinarith [sq_nonneg (r - s)]
  · rw [max_eq_right hs.le]; nlinarith

private theorem ray_quad_eq_neg_max_sq_iff {r s c : ℝ} (hr : 0 ≤ r) :
    r ^ 2 - 2 * r * s + c = -(max s 0) ^ 2 + c ↔ r = max s 0 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases le_or_gt 0 s with hs | hs
    · rw [max_eq_left hs] at heq ⊢; linarith [sq_eq_zero_iff.mp (by linarith : (r - s) ^ 2 = 0)]
    · rw [max_eq_right hs.le] at heq ⊢; nlinarith
  · rintro rfl
    rcases le_or_gt 0 s with hs | hs <;> [rw [max_eq_left hs]; rw [max_eq_right hs.le]] <;> ring

private theorem frechetFunctional_zero (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (x : Fin n → V) :
    frechetFunctional G x 0 = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 := by
  rw [frechetFunctional_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∀ g : G, ‖(0 : V) - (g : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 = ‖x i‖ ^ 2 := fun g ↦ by
    rw [zero_sub, norm_neg, LinearIsometryEquiv.norm_map]
  simp_rw [hconst, ciInf_const]

/-- Spherical reduction of the minimum of the lifted Fréchet functional over a nontrivial real
inner product space $V$. -/
theorem iInf_frechetFunctional_eq_neg_iSup_sphere [Nontrivial V]
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ} (hn : 0 < n) (x : Fin n → V) :
    (⨅ m : V, frechetFunctional G x m) =
      -(⨆ u : Metric.sphere (0 : V) 1,
          (max ((n : ℝ)⁻¹ * ∑ i : Fin n, ⨆ g : G, ⟪(u : V), (g : V ≃ₗᵢ[ℝ] V) (x i)⟫) 0) ^ 2) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let u₀ : Metric.sphere (0 : V) 1 := ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, norm_ne_zero_iff.mpr hv₀]⟩
  have : Nonempty (Metric.sphere (0 : V) 1) := ⟨u₀⟩
  let C : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2
  have hbdd_sup := bddAbove_polarAlignment_sq G x
  have hbdd_inf : BddBelow (Set.range (frechetFunctional G x)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨m, rfl⟩
    rw [← frechetFunctionalMetric_orbitMk]; exact frechetFunctionalMetric_nonneg _ _
  change (⨅ m : V, frechetFunctional G x m) =
    -(⨆ u : Metric.sphere (0 : V) 1, (max (polarAlignment G x (u : V)) 0) ^ 2) + C
  apply le_antisymm
  · rw [le_neg_add_iff_add_le, ← le_sub_iff_add_le]
    refine ciSup_le fun u ↦ ?_
    let r : ℝ := max (polarAlignment G x (u : V)) 0
    have hval := (frechetFunctional_smul_sphere G hn x u (le_max_right _ _)).trans
      ((ray_quad_eq_neg_max_sq_iff (le_max_right (polarAlignment G x (u : V)) 0)).mpr rfl)
    linarith [ciInf_le hbdd_inf (r • (u : V))]
  · refine le_ciInf fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm; linarith [frechetFunctional_zero G x,
        le_trans (sq_nonneg (max (polarAlignment G x (u₀ : V)) 0)) (le_ciSup hbdd_sup u₀)]
    · let u : Metric.sphere (0 : V) 1 := ⟨‖m‖⁻¹ • m, by simp [norm_smul, norm_ne_zero_iff.mpr hm]⟩
      have hm_eq : m = ‖m‖ • (u : V) := by simp [u, smul_smul, norm_ne_zero_iff.mpr hm]
      have hpol : frechetFunctional G x m =
          ‖m‖ ^ 2 - 2 * ‖m‖ * polarAlignment G x (u : V) + C := by
        conv_lhs => rw [hm_eq]; exact frechetFunctional_smul_sphere G hn x u (norm_nonneg m)
      linarith [ray_quad_ge_neg_max_sq (s := polarAlignment G x (u : V)) (c := C) (norm_nonneg m),
        le_ciSup hbdd_sup u]

/-- For any global Fréchet mean representative $m \in V$, its squared norm is uniquely determined
by the sample norms and the minimum Fréchet value via the polar identity. -/
theorem norm_sq_eq_of_isFrechetMeanMetric (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ}
    (hn : 0 < n) {x : Fin n → V} {m : V}
    (hm : IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) (orbitMk G m)) :
    ‖m‖ ^ 2 = (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) - frechetFunctional G x m := by
  by_cases hm0 : m = 0
  · subst hm0; simp [frechetFunctional_zero G x]
  · have : Nontrivial V := ⟨⟨m, 0, hm0⟩⟩
    have hmin_le := (isFrechetMeanMetric_orbitMk_iff G x m).mp hm
    have hinf_eq : (⨅ m' : V, frechetFunctional G x m') = frechetFunctional G x m :=
      le_antisymm (ciInf_le ⟨frechetFunctional G x m, by rintro _ ⟨m', rfl⟩; exact hmin_le m'⟩ m)
        (le_ciInf hmin_le)
    let u : Metric.sphere (0 : V) 1 := ⟨‖m‖⁻¹ • m, by simp [norm_smul, norm_ne_zero_iff.mpr hm0]⟩
    have hm_eq : m = ‖m‖ • (u : V) := by simp [u, smul_smul, norm_ne_zero_iff.mpr hm0]
    let C : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2
    have hpol : frechetFunctional G x m =
        ‖m‖ ^ 2 - 2 * ‖m‖ * polarAlignment G x (u : V) + C := by
      conv_lhs => rw [hm_eq]; exact frechetFunctional_smul_sphere G hn x u (norm_nonneg m)
    have hsph := iInf_frechetFunctional_eq_neg_iSup_sphere G hn x
    change (⨅ m' : V, frechetFunctional G x m') =
      -(⨆ u' : Metric.sphere (0 : V) 1, (max (polarAlignment G x (u' : V)) 0) ^ 2) + C at hsph
    rw [hinf_eq] at hsph
    have hsup_le := le_ciSup (bddAbove_polarAlignment_sq G x) u
    have hray := ray_quad_ge_neg_max_sq (s := polarAlignment G x (u : V)) (c := C) (norm_nonneg m)
    have hray_eq : ‖m‖ ^ 2 - 2 * ‖m‖ * polarAlignment G x (u : V) + C =
        -(max (polarAlignment G x (u : V)) 0) ^ 2 + C := by linarith
    have hnorm_eq := (ray_quad_eq_neg_max_sq_iff (norm_nonneg m)).mp hray_eq
    rw [hpol, hray_eq, ← hnorm_eq]; ring

/-- Any two representatives in $V$ of global Fréchet means of a nonempty sample in $V / G$ have
equal Euclidean norms. -/
theorem norm_eq_of_isFrechetMeanMetric (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ}
    (hn : 0 < n) {x : Fin n → V} {m₁ m₂ : V}
    (hm₁ : IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) (orbitMk G m₁))
    (hm₂ : IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) (orbitMk G m₂)) :
    ‖m₁‖ = ‖m₂‖ := by
  have hf_eq : frechetFunctional G x m₁ = frechetFunctional G x m₂ :=
    le_antisymm (((isFrechetMeanMetric_orbitMk_iff G x m₁).mp hm₁) m₂)
      (((isFrechetMeanMetric_orbitMk_iff G x m₂).mp hm₂) m₁)
  have hsq : ‖m₁‖ ^ 2 = ‖m₂‖ ^ 2 := by
    rw [norm_sq_eq_of_isFrechetMeanMetric G hn hm₁, norm_sq_eq_of_isFrechetMeanMetric G hn hm₂,
      hf_eq]
  exact (sq_eq_sq₀ (norm_nonneg m₁) (norm_nonneg m₂)).mp hsq

/-- Any two Fréchet means of a nonempty sample in $V / G$ have equal quotient norms. -/
theorem orbitNorm_eq_of_isFrechetMeanMetric (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ}
    (hn : 0 < n) {x : Fin n → V} {q₁ q₂ : OrbitSpace G V}
    (hq₁ : IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) q₁)
    (hq₂ : IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) q₂) :
    orbitNorm G q₁ = orbitNorm G q₂ := by
  obtain ⟨m₁, rfl⟩ := orbitMk_surjective G q₁
  obtain ⟨m₂, rfl⟩ := orbitMk_surjective G q₂
  simp only [orbitNorm_orbitMk]; exact norm_eq_of_isFrechetMeanMetric G hn hq₁ hq₂

end PolarAndEqualNorm

/-! ## Sign-Invariant Two-Point Example and Non-Orthogonal Perturbation -/

section SignInvariantTwoPoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem two_point_signGroup_sample_eq (u v : V) :
    ![orbitMk (signGroup V) u, orbitMk (signGroup V) v] =
      fun i : Fin 2 ↦ orbitMk (signGroup V) (![u, v] i) := by ext i; fin_cases i <;> rfl

private theorem half_norm_sub_sq_add (a b m : V) :
    (2 : ℝ)⁻¹ * (‖m - a‖ ^ 2 + ‖m - b‖ ^ 2) =
      ‖m - (2 : ℝ)⁻¹ • (a + b)‖ ^ 2 + (4 : ℝ)⁻¹ * ‖a - b‖ ^ 2 := by
  have h1 : m - a = (m - (2 : ℝ)⁻¹ • (a + b)) - (2 : ℝ)⁻¹ • (a - b) := by module
  have h2 : m - b = (m - (2 : ℝ)⁻¹ • (a + b)) + (2 : ℝ)⁻¹ • (a - b) := by module
  rw [h1, h2, @norm_sub_sq_real V, @norm_add_sq_real V, norm_smul,
    Real.norm_of_nonneg (by norm_num)]; ring

private theorem frechetFunctional_signGroup_two_eq (u v m : V) :
    frechetFunctional (signGroup V) ![u, v] m =
      min (min (‖m - (2 : ℝ)⁻¹ • (u + v)‖ ^ 2) (‖m + (2 : ℝ)⁻¹ • (u + v)‖ ^ 2) +
            (4 : ℝ)⁻¹ * ‖u - v‖ ^ 2)
          (min (‖m - (2 : ℝ)⁻¹ • (u - v)‖ ^ 2) (‖m + (2 : ℝ)⁻¹ • (u - v)‖ ^ 2) +
            (4 : ℝ)⁻¹ * ‖u + v‖ ^ 2) := by
  rw [frechetFunctional_signGroup, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcast : ((2 : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  change ((2 : ℕ) : ℝ)⁻¹ * (min (‖m - u‖ ^ 2) (‖m + u‖ ^ 2) +
    min (‖m - v‖ ^ 2) (‖m + v‖ ^ 2)) = _
  have hmin4 : ∀ a₁ a₂ b₁ b₂ : ℝ, (2 : ℝ)⁻¹ * (min a₁ a₂ + min b₁ b₂) =
      min (min ((2 : ℝ)⁻¹ * (a₁ + b₁)) ((2 : ℝ)⁻¹ * (a₂ + b₂)))
          (min ((2 : ℝ)⁻¹ * (a₁ + b₂)) ((2 : ℝ)⁻¹ * (a₂ + b₁))) := fun a₁ a₂ b₁ b₂ ↦ by
    apply le_antisymm
    · refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
        linarith [min_le_left a₁ a₂, min_le_right a₁ a₂, min_le_left b₁ b₂, min_le_right b₁ b₂]
    · rcases min_cases a₁ a₂ with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases min_cases b₁ b₂ with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2]
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
  rw [hcast, hmin4, show ‖m + u‖ ^ 2 = ‖m - (-u)‖ ^ 2 by rw [sub_neg_eq_add],
    show ‖m + v‖ ^ 2 = ‖m - (-v)‖ ^ 2 by rw [sub_neg_eq_add],
    half_norm_sub_sq_add u v m, half_norm_sub_sq_add (-u) (-v) m,
    half_norm_sub_sq_add u (-v) m, half_norm_sub_sq_add (-u) v m]
  have e1 : m - (2 : ℝ)⁻¹ • (-u + -v) = m + (2 : ℝ)⁻¹ • (u + v) := by module
  have e2 : -u - -v = -(u - v) := by abel_nf
  have e3 : u + -v = u - v := by abel_nf
  have e4 : u - -v = u + v := by abel_nf
  have e5 : m - (2 : ℝ)⁻¹ • (-u + v) = m + (2 : ℝ)⁻¹ • (u - v) := by module
  have e6 : -u - v = -(u + v) := by abel_nf
  rw [e1, e2, norm_neg, e3, e4, e5, e6, norm_neg, min_add_add_right, min_add_add_right]

/-- For orthogonal vectors $u, v \in V$, the midpoint orbit $[\frac{1}{2}(u + v)]$ is a Fréchet
mean of $[u], [v]$ in $V / \{\pm I\}$. -/
theorem isFrechetMeanMetric_signGroup_two_add_of_inner_eq_zero {u v : V} (huv : ⟪u, v⟫ = 0) :
    IsFrechetMeanMetric ![orbitMk (signGroup V) u, orbitMk (signGroup V) v]
      (orbitMk (signGroup V) ((2 : ℝ)⁻¹ • (u + v))) := by
  rw [two_point_signGroup_sample_eq, isFrechetMeanMetric_orbitMk_iff]
  have hnorm_eq : ‖u + v‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [@norm_add_sq_real V, @norm_sub_sq_real V, huv]; ring
  intro m
  rw [frechetFunctional_signGroup_two_eq, frechetFunctional_signGroup_two_eq, hnorm_eq, sub_self,
    norm_zero, zero_pow two_ne_zero, min_eq_left (sq_nonneg _), zero_add,
    min_eq_left (le_add_of_nonneg_left (le_min (sq_nonneg _) (sq_nonneg _)))]
  exact le_min (le_add_of_nonneg_left (le_min (sq_nonneg _) (sq_nonneg _)))
    (le_add_of_nonneg_left (le_min (sq_nonneg _) (sq_nonneg _)))

/-- For orthogonal vectors $u, v \in V$, the half-difference orbit $[\frac{1}{2}(u - v)]$ is a
Fréchet mean of $[u], [v]$ in $V / \{\pm I\}$. -/
theorem isFrechetMeanMetric_signGroup_two_sub_of_inner_eq_zero {u v : V} (huv : ⟪u, v⟫ = 0) :
    IsFrechetMeanMetric ![orbitMk (signGroup V) u, orbitMk (signGroup V) v]
      (orbitMk (signGroup V) ((2 : ℝ)⁻¹ • (u - v))) := by
  have huv' : ⟪u, -v⟫ = 0 := by rw [inner_neg_right, huv, neg_zero]
  have horb : orbitMk (signGroup V) (-v) = orbitMk (signGroup V) v :=
    orbitMk_smul (signGroup V) ⟨LinearIsometryEquiv.neg ℝ, mem_signGroup_iff.mpr (Or.inr rfl)⟩ v
  have hvec : ![orbitMk (signGroup V) u, orbitMk (signGroup V) (-v)] =
      ![orbitMk (signGroup V) u, orbitMk (signGroup V) v] := by ext i; fin_cases i <;> simp [horb]
  have hsub : u + -v = u - v := by abel_nf
  simpa only [hvec, hsub] using isFrechetMeanMetric_signGroup_two_add_of_inner_eq_zero huv'

/-- When $u \ne 0$ and $v \ne 0$, the orbits $[\frac{1}{2}(u + v)]$ and $[\frac{1}{2}(u - v)]$ in
$V / \{\pm I\}$ are distinct. -/
theorem orbitMk_signGroup_half_add_ne_sub {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    orbitMk (signGroup V) ((2 : ℝ)⁻¹ • (u + v)) ≠
      orbitMk (signGroup V) ((2 : ℝ)⁻¹ • (u - v)) := by
  rw [ne_eq, orbitMk_eq_orbitMk_iff]; rintro ⟨⟨g, hg⟩, heq⟩
  rcases mem_signGroup_iff.mp hg with rfl | rfl
  · change (2 : ℝ)⁻¹ • (u - v) = (2 : ℝ)⁻¹ • (u + v) at heq
    have hv0 : v = (2 : ℝ)⁻¹ • (u + v) - (2 : ℝ)⁻¹ • (u - v) := by module
    rw [← heq, sub_self] at hv0; exact hv hv0
  · change -((2 : ℝ)⁻¹ • (u - v)) = (2 : ℝ)⁻¹ • (u + v) at heq
    have hu0 : u = (2 : ℝ)⁻¹ • (u + v) - -((2 : ℝ)⁻¹ • (u - v)) := by module
    rw [heq, sub_self] at hu0; exact hu hu0

/-- Complete orthogonal two-point counterexample to uniqueness under sign invariance: if $u, v$
are nonzero and orthogonal, then $[\frac{1}{2}(u + v)]$ and $[\frac{1}{2}(u - v)]$ are two
distinct Fréchet means of $[u], [v]$ in $V / \{\pm I\}$. -/
theorem exists_ne_isFrechetMeanMetric_signGroup_two_of_inner_eq_zero {u v : V}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : ⟪u, v⟫ = 0) :
    IsFrechetMeanMetric ![orbitMk (signGroup V) u, orbitMk (signGroup V) v]
        (orbitMk (signGroup V) ((2 : ℝ)⁻¹ • (u + v))) ∧
      IsFrechetMeanMetric ![orbitMk (signGroup V) u, orbitMk (signGroup V) v]
        (orbitMk (signGroup V) ((2 : ℝ)⁻¹ • (u - v))) ∧
      orbitMk (signGroup V) ((2 : ℝ)⁻¹ • (u + v)) ≠
        orbitMk (signGroup V) ((2 : ℝ)⁻¹ • (u - v)) :=
  ⟨isFrechetMeanMetric_signGroup_two_add_of_inner_eq_zero huv,
   isFrechetMeanMetric_signGroup_two_sub_of_inner_eq_zero huv,
   orbitMk_signGroup_half_add_ne_sub hu hv⟩

private theorem existsUnique_isFrechetMeanMetric_signGroup_two_of_inner_pos {u v : V}
    (huv : 0 < ⟪u, v⟫) :
    ∃! q : OrbitSpace (signGroup V) V,
      IsFrechetMeanMetric ![orbitMk (signGroup V) u, orbitMk (signGroup V) v] q := by
  have hlt_sq : ‖u - v‖ ^ 2 < ‖u + v‖ ^ 2 := by
    rw [@norm_sub_sq_real V, @norm_add_sq_real V]; linarith
  let m₀ : V := (2 : ℝ)⁻¹ • (u + v)
  have hm₀_val : frechetFunctional (signGroup V) ![u, v] m₀ = (4 : ℝ)⁻¹ * ‖u - v‖ ^ 2 := by
    rw [frechetFunctional_signGroup_two_eq, sub_self, norm_zero, zero_pow two_ne_zero,
      min_eq_left (sq_nonneg _), zero_add]
    exact min_eq_left ((by linarith : (4 : ℝ)⁻¹ * ‖u - v‖ ^ 2 ≤ (4 : ℝ)⁻¹ * ‖u + v‖ ^ 2).trans
      (le_add_of_nonneg_left (le_min (sq_nonneg _) (sq_nonneg _))))
  refine ⟨orbitMk (signGroup V) m₀, ?_, ?_⟩
  · dsimp only; rw [two_point_signGroup_sample_eq, isFrechetMeanMetric_orbitMk_iff]; intro m
    rw [hm₀_val, frechetFunctional_signGroup_two_eq]
    exact le_min (le_add_of_nonneg_left (le_min (sq_nonneg _) (sq_nonneg _)))
      ((by linarith : (4 : ℝ)⁻¹ * ‖u - v‖ ^ 2 ≤ (4 : ℝ)⁻¹ * ‖u + v‖ ^ 2).trans
        (le_add_of_nonneg_left (le_min (sq_nonneg _) (sq_nonneg _))))
  · intro q hq
    obtain ⟨m, rfl⟩ := orbitMk_surjective (signGroup V) q
    rw [two_point_signGroup_sample_eq, isFrechetMeanMetric_orbitMk_iff] at hq
    have hle := hq m₀; rw [hm₀_val, frechetFunctional_signGroup_two_eq] at hle
    have hnot_right : ¬ (min (‖m - (2 : ℝ)⁻¹ • (u - v)‖ ^ 2)
        (‖m + (2 : ℝ)⁻¹ • (u - v)‖ ^ 2) + (4 : ℝ)⁻¹ * ‖u + v‖ ^ 2 ≤
        (4 : ℝ)⁻¹ * ‖u - v‖ ^ 2) := by
      linarith [le_min (sq_nonneg ‖m - (2 : ℝ)⁻¹ • (u - v)‖) (sq_nonneg ‖m + (2 : ℝ)⁻¹ • (u - v)‖)]
    have hleft : min (‖m - m₀‖ ^ 2) (‖m + m₀‖ ^ 2) + (4 : ℝ)⁻¹ * ‖u - v‖ ^ 2 ≤
        (4 : ℝ)⁻¹ * ‖u - v‖ ^ 2 := by
      rcases min_cases
        (min (‖m - m₀‖ ^ 2) (‖m + m₀‖ ^ 2) + (4 : ℝ)⁻¹ * ‖u - v‖ ^ 2)
        (min (‖m - (2 : ℝ)⁻¹ • (u - v)‖ ^ 2) (‖m + (2 : ℝ)⁻¹ • (u - v)‖ ^ 2) +
          (4 : ℝ)⁻¹ * ‖u + v‖ ^ 2) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rwa [heq] at hle
      · rw [heq] at hle; exact absurd hle hnot_right
    have hmin_zero : min (‖m - m₀‖ ^ 2) (‖m + m₀‖ ^ 2) ≤ 0 := by linarith
    rw [orbitMk_eq_orbitMk_iff]
    rcases le_total (‖m - m₀‖ ^ 2) (‖m + m₀‖ ^ 2) with hcase | hcase
    · rw [min_eq_left hcase] at hmin_zero
      exact ⟨1, (sub_eq_zero.mp (norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm hmin_zero (sq_nonneg _))))).symm⟩
    · rw [min_eq_right hcase] at hmin_zero
      refine ⟨⟨LinearIsometryEquiv.neg ℝ, mem_signGroup_iff.mpr (Or.inr rfl)⟩, ?_⟩
      change -m₀ = m
      exact (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm hmin_zero (sq_nonneg _))))).symm

/-- Perturbation uniqueness for two-point sign-invariant datasets: whenever $\langle u, v \rangle
\ne 0$, the dataset $[u], [v]$ has a unique Fréchet mean in $V / \{\pm I\}$. -/
theorem existsUnique_isFrechetMeanMetric_signGroup_two_of_inner_ne_zero {u v : V}
    (huv : ⟪u, v⟫ ≠ 0) :
    ∃! q : OrbitSpace (signGroup V) V,
      IsFrechetMeanMetric ![orbitMk (signGroup V) u, orbitMk (signGroup V) v] q := by
  rcases lt_or_gt_of_ne huv with hneg | hpos
  · have hpos' : 0 < ⟪u, -v⟫ := by rw [inner_neg_right]; linarith
    have horb : orbitMk (signGroup V) (-v) = orbitMk (signGroup V) v :=
      orbitMk_smul (signGroup V) ⟨LinearIsometryEquiv.neg ℝ, mem_signGroup_iff.mpr (Or.inr rfl)⟩ v
    have hvec : ![orbitMk (signGroup V) u, orbitMk (signGroup V) (-v)] =
        ![orbitMk (signGroup V) u, orbitMk (signGroup V) v] := by ext i; fin_cases i <;> simp [horb]
    simpa only [hvec] using existsUnique_isFrechetMeanMetric_signGroup_two_of_inner_pos hpos'
  · exact existsUnique_isFrechetMeanMetric_signGroup_two_of_inner_pos hpos

end SignInvariantTwoPoint

/-! ## Generic Uniqueness of the Fréchet Mean -/

section GenericUniqueness

section AbstractInnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Finite-group tuple Fréchet objective $F(\mathbf{g}; x) =
\frac{1}{n} \sum_{i=1}^n \| (\frac{1}{n} \sum_{j=1}^n g_j x_j) - g_i x_i \|^2$. -/
noncomputable def tupleFrechetFunctional (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (g : Fin n → G) (x : Fin n → V) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖euclideanMean (fun j ↦ (g j : V ≃ₗᵢ[ℝ] V) (x j)) - (g i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2

theorem tupleFrechetFunctional_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (g : Fin n → G) :
    tupleFrechetFunctional G g = fun x : Fin n → V ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖euclideanMean (fun j ↦ (g j : V ≃ₗᵢ[ℝ] V) (x j)) - (g i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 := by rfl

@[simp, grind =]
theorem tupleFrechetFunctional_apply (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (g : Fin n → G) (x : Fin n → V) :
    tupleFrechetFunctional G g x = (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖euclideanMean (fun j ↦ (g j : V ≃ₗᵢ[ℝ] V) (x j)) - (g i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 := by rfl

private theorem tupleFrechetFunctional_nonneg (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (g : Fin n → G) (x : Fin n → V) : 0 ≤ tupleFrechetFunctional G g x := by
  rw [tupleFrechetFunctional_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Reduction of $\inf_{m \in V} F(m; x)$ to $\min_{\mathbf{g} \in G^n} F(\mathbf{g}; x)$. -/
theorem iInf_frechetFunctional_eq_iInf_tupleFrechetFunctional (G : Subgroup (V ≃ₗᵢ[ℝ] V))
    [Finite G] {n : ℕ} (hn : 0 < n) (x : Fin n → V) :
    (⨅ m : V, frechetFunctional G x m) = ⨅ g : Fin n → G, tupleFrechetFunctional G g x := by
  have hbdd_m : BddBelow (Set.range (frechetFunctional G x)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨m, rfl⟩
    rw [← frechetFunctionalMetric_orbitMk]; exact frechetFunctionalMetric_nonneg _ _
  have hbdd_g : BddBelow (Set.range fun g : Fin n → G ↦ tupleFrechetFunctional G g x) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact tupleFrechetFunctional_nonneg G g x⟩
  apply le_antisymm
  · refine le_ciInf fun g ↦
      (ciInf_le hbdd_m (euclideanMean (fun j ↦ (g j : V ≃ₗᵢ[ℝ] V) (x j)))).trans ?_
    rw [frechetFunctional_eq_iInf_tuple, tupleFrechetFunctional_apply]
    refine ciInf_le ⟨0, ?_⟩ g; rintro _ ⟨a, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · refine le_ciInf fun m ↦ ?_
    choose gm hgm using fun i : Fin n ↦ exists_orbitDist_eq G m (x i)
    have hgm_eq : frechetFunctional G x m =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - (gm i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 := by
      rw [frechetFunctional_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← orbitDist_sq, hgm i]
    refine (ciInf_le hbdd_g gm).trans ?_
    rw [hgm_eq, mean_sq_norm_sub_eq hn (fun i ↦ (gm i : V ≃ₗᵢ[ℝ] V) (x i)) m,
      tupleFrechetFunctional_apply]
    simp_rw [norm_sub_rev (euclideanMean (fun j ↦ (gm j : V ≃ₗᵢ[ℝ] V) (x j)))]
    linarith [sq_nonneg ‖m - euclideanMean (fun j ↦ (gm j : V ≃ₗᵢ[ℝ] V) (x j))‖]

/-- Invariance of `tupleFrechetFunctional` under the diagonal action $(h \cdot \mathbf{g})_i =
h g_i$. -/
theorem tupleFrechetFunctional_diag_smul (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (h : G)
    (g : Fin n → G) (x : Fin n → V) :
    tupleFrechetFunctional G (fun i ↦ h * g i) x = tupleFrechetFunctional G g x := by
  rw [tupleFrechetFunctional_apply, tupleFrechetFunctional_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmean : euclideanMean (fun j ↦ ((h * g j : G) : V ≃ₗᵢ[ℝ] V) (x j)) =
      (h : V ≃ₗᵢ[ℝ] V) (euclideanMean (fun j ↦ (g j : V ≃ₗᵢ[ℝ] V) (x j))) := by
    rw [euclideanMean_smul_action]; rfl
  have hterm : ((h * g i : G) : V ≃ₗᵢ[ℝ] V) (x i) =
      (h : V ≃ₗᵢ[ℝ] V) ((g i : V ≃ₗᵢ[ℝ] V) (x i)) := rfl
  rw [hmean, hterm, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Homogeneous quadratic difference functional $K_{\mathbf{g}, \mathbf{h}}(x) =
\sum_{i, j} \langle x_j, (g_j^{-1} g_i - h_j^{-1} h_i) x_i \rangle$. -/
noncomputable def quadDiffFunctional (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (g h : Fin n → G) (x : Fin n → V) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    ⟪x j, (((g j)⁻¹ * g i : G) : V ≃ₗᵢ[ℝ] V) (x i) - (((h j)⁻¹ * h i : G) : V ≃ₗᵢ[ℝ] V) (x i)⟫

theorem quadDiffFunctional_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (g h : Fin n → G) :
    quadDiffFunctional G g h = fun x : Fin n → V ↦ ∑ i : Fin n, ∑ j : Fin n,
      ⟪x j, (((g j)⁻¹ * g i : G) : V ≃ₗᵢ[ℝ] V) (x i) -
        (((h j)⁻¹ * h i : G) : V ≃ₗᵢ[ℝ] V) (x i)⟫ := by rfl

@[simp, grind =]
theorem quadDiffFunctional_apply (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (g h : Fin n → G) (x : Fin n → V) :
    quadDiffFunctional G g h x = ∑ i : Fin n, ∑ j : Fin n,
      ⟪x j, (((g j)⁻¹ * g i : G) : V ≃ₗᵢ[ℝ] V) (x i) -
        (((h j)⁻¹ * h i : G) : V ≃ₗᵢ[ℝ] V) (x i)⟫ := by rfl

private theorem quadDiffFunctional_eq_norm_sum_sq_sub (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (g h : Fin n → G) (x : Fin n → V) :
    quadDiffFunctional G g h x =
      ‖∑ i : Fin n, (g i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 -
        ‖∑ i : Fin n, (h i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 := by
  have hsum : ∀ a : Fin n → G,
      (∑ i : Fin n, ∑ j : Fin n, ⟪x j, (((a j)⁻¹ * a i : G) : V ≃ₗᵢ[ℝ] V) (x i)⟫) =
        ‖∑ i : Fin n, (a i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 := fun a ↦ by
    have hinner : ∀ i j : Fin n, ⟪x j, (((a j)⁻¹ * a i : G) : V ≃ₗᵢ[ℝ] V) (x i)⟫ =
        ⟪(a j : V ≃ₗᵢ[ℝ] V) (x j), (a i : V ≃ₗᵢ[ℝ] V) (x i)⟫ := fun i j ↦ by
      rw [← LinearIsometryEquiv.inner_map_map (a j : V ≃ₗᵢ[ℝ] V)]; congr 1
      change (a j : V ≃ₗᵢ[ℝ] V) ((((a j)⁻¹ : G) : V ≃ₗᵢ[ℝ] V) ((a i : V ≃ₗᵢ[ℝ] V) (x i))) = _; simp
    simp_rw [hinner, ← sum_inner, ← inner_sum, real_inner_self_eq_norm_sq]
  rw [quadDiffFunctional_apply]; simp_rw [inner_sub_right, Finset.sum_sub_distrib, hsum]

/-- Exact algebraic relation between `tupleFrechetFunctional` differences, squared Euclidean-mean
norm differences, and `quadDiffFunctional`. -/
theorem tupleFrechetFunctional_sub_eq_quadDiffFunctional (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (hn : 0 < n) (g h : Fin n → G) (x : Fin n → V) :
    tupleFrechetFunctional G h x - tupleFrechetFunctional G g x =
      ((n : ℝ) ^ 2)⁻¹ * quadDiffFunctional G g h x := by
  have hexp : ∀ a : Fin n → G, tupleFrechetFunctional G a x =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ‖x i‖ ^ 2) -
        ((n : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin n, (a i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 := fun a ↦ by
    rw [tupleFrechetFunctional_apply]
    simp_rw [norm_sub_rev (euclideanMean (fun j ↦ (a j : V ≃ₗᵢ[ℝ] V) (x j)))]
    rw [mean_sq_norm_sub_euclideanMean hn]
    simp_rw [LinearIsometryEquiv.norm_map, euclideanMean_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_pow, inv_pow]
  rw [hexp h, hexp g, quadDiffFunctional_eq_norm_sum_sq_sub]; ring

/-- If $x \in V^n$ ($n > 0$) fails to have a unique Fréchet mean in $V / G$, then $n \ge 2$ and
there exist distinct normalized tuples $\mathbf{g}, \mathbf{h} \in \{1\} \times G^{n-1}$ both
minimizing `tupleFrechetFunctional` and lying in the kernel of `quadDiffFunctional`. -/
theorem exists_ne_tuple_and_quadDiffFunctional_eq_zero_of_not_existsUnique
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ} (hn : 0 < n) {x : Fin n → V}
    (hnot : ¬ ∃! q : OrbitSpace G V, IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) q) :
    2 ≤ n ∧ ∃ g h : Fin n → G, g ⟨0, hn⟩ = 1 ∧ h ⟨0, hn⟩ = 1 ∧ g ≠ h ∧
      (∀ a : Fin n → G, tupleFrechetFunctional G g x ≤ tupleFrechetFunctional G a x) ∧
      (∀ a : Fin n → G, tupleFrechetFunctional G h x ≤ tupleFrechetFunctional G a x) ∧
      quadDiffFunctional G g h x = 0 := by
  obtain ⟨q₁, hq₁⟩ := exists_isFrechetMeanMetric G hn x
  have hex₂ : ∃ q₂ : OrbitSpace G V,
      IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) q₂ ∧ q₂ ≠ q₁ := by
    by_contra! hall; exact hnot ⟨q₁, hq₁, hall⟩
  obtain ⟨q₂, hq₂, hne⟩ := hex₂
  obtain ⟨y₁, rfl⟩ := orbitMk_surjective G q₁
  obtain ⟨y₂, rfl⟩ := orbitMk_surjective G q₂
  obtain ⟨g', hg'_att, hy₁⟩ :=
    exists_orbitDist_eq_and_euclideanMean_of_isKarcherMeanMetric G hn hq₁.isKarcherMeanMetric
  obtain ⟨h', hh'_att, hy₂⟩ :=
    exists_orbitDist_eq_and_euclideanMean_of_isKarcherMeanMetric G hn hq₂.isKarcherMeanMetric
  let i₀ : Fin n := ⟨0, hn⟩
  let g : Fin n → G := fun i ↦ (g' i₀)⁻¹ * g' i
  let h : Fin n → G := fun i ↦ (h' i₀)⁻¹ * h' i
  have hg0 : g i₀ = 1 := inv_mul_cancel (g' i₀)
  have hh0 : h i₀ = 1 := inv_mul_cancel (h' i₀)
  have hgh_ne : g ≠ h := fun heq ↦ hne <| (orbitMk_eq_orbitMk_iff G y₂ y₁).mpr <| by
    refine ⟨h' i₀ * (g' i₀)⁻¹, ?_⟩
    rw [hy₁, hy₂, euclideanMean_smul_action]; congr 1; ext i
    have hi : (g' i₀)⁻¹ * g' i = (h' i₀)⁻¹ * h' i := congrFun heq i
    exact congrArg (fun k : G ↦ (k : V ≃ₗᵢ[ℝ] V) (x i))
      (by rw [mul_assoc, hi]; group : h' i₀ * (g' i₀)⁻¹ * g' i = h' i)
  have hn2 : 2 ≤ n := by
    by_contra! hlt; have hn1 : n = 1 := by omega
    subst hn1; exact hgh_ne (funext fun i ↦ by rw [Subsingleton.elim i i₀, hg0, hh0])
  have hval_eq : ∀ (y : V) (a' : Fin n → G),
      (∀ i : Fin n, ‖y - (a' i : V ≃ₗᵢ[ℝ] V) (x i)‖ = orbitDist G y (x i)) →
      y = euclideanMean (fun i ↦ (a' i : V ≃ₗᵢ[ℝ] V) (x i)) →
      frechetFunctional G x y = tupleFrechetFunctional G a' x := fun y a' hatt hmean ↦ by
    rw [frechetFunctional_apply, tupleFrechetFunctional_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← orbitDist_sq, ← hatt i, hmean]
  have hmin_y₁ := (isFrechetMeanMetric_orbitMk_iff G x y₁).mp hq₁
  have hmin_y₂ := (isFrechetMeanMetric_orbitMk_iff G x y₂).mp hq₂
  have hinf_m : (⨅ m : V, frechetFunctional G x m) = frechetFunctional G x y₁ :=
    le_antisymm (ciInf_le ⟨frechetFunctional G x y₁, by rintro _ ⟨m, rfl⟩; exact hmin_y₁ m⟩ y₁)
      (le_ciInf hmin_y₁)
  have hg_val : tupleFrechetFunctional G g x = frechetFunctional G x y₁ := by
    dsimp [g]; rw [tupleFrechetFunctional_diag_smul, ← hval_eq y₁ g' hg'_att hy₁]
  have hh_val : tupleFrechetFunctional G h x = frechetFunctional G x y₁ := by
    dsimp [h]; rw [tupleFrechetFunctional_diag_smul, ← hval_eq y₂ h' hh'_att hy₂,
      le_antisymm (hmin_y₂ y₁) (hmin_y₁ y₂)]
  have hbdd_g : BddBelow (Set.range fun a : Fin n → G ↦ tupleFrechetFunctional G a x) :=
    ⟨0, by rintro _ ⟨a, rfl⟩; exact tupleFrechetFunctional_nonneg G a x⟩
  have hg_min : ∀ a : Fin n → G, tupleFrechetFunctional G g x ≤ tupleFrechetFunctional G a x :=
    fun a ↦ by
      rw [hg_val, ← hinf_m, iInf_frechetFunctional_eq_iInf_tupleFrechetFunctional G hn x]
      exact ciInf_le hbdd_g a
  have hh_min : ∀ a : Fin n → G, tupleFrechetFunctional G h x ≤ tupleFrechetFunctional G a x :=
    fun a ↦ by rw [hh_val, ← hg_val]; exact hg_min a
  have hK0 : quadDiffFunctional G g h x = 0 := by
    have hdiff := tupleFrechetFunctional_sub_eq_quadDiffFunctional G hn g h x
    rw [hh_val, hg_val, sub_self] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_left
      (inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne')))
  exact ⟨hn2, g, h, hg0, hh0, hgh_ne, hg_min, hh_min, hK0⟩

/-- Nontriviality of the quadratic difference form: for distinct normalized tuples
$\mathbf{g}, \mathbf{h} \in \{1\} \times G^{n-1}$, there exists $x \in V^n$ with
$K_{\mathbf{g}, \mathbf{h}}(x) \ne 0$. -/
theorem exists_quadDiffFunctional_ne_zero (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (hn : 0 < n)
    {g h : Fin n → G} (hg0 : g ⟨0, hn⟩ = 1) (hh0 : h ⟨0, hn⟩ = 1) (hne : g ≠ h) :
    ∃ x : Fin n → V, quadDiffFunctional G g h x ≠ 0 := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  have hexj : ∃ j : Fin n, g j ≠ h j := by by_contra! hall; exact hne (funext hall)
  obtain ⟨j, hj_ne⟩ := hexj
  have hji₀ : j ≠ i₀ := by rintro rfl; exact hj_ne (hg0.trans hh0.symm)
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp (fun heq ↦ hj_ne (Subtype.ext heq) :
    (g j : V ≃ₗᵢ[ℝ] V) ≠ (h j : V ≃ₗᵢ[ℝ] V))
  let w : V := (g j : V ≃ₗᵢ[ℝ] V) v - (h j : V ≃ₗᵢ[ℝ] V) v
  let x : Fin n → V := fun k ↦ if k = i₀ then w else if k = j then v else 0
  refine ⟨x, ?_⟩
  have hsum : ∀ (a : Fin n → G), a i₀ = 1 →
      (∑ k : Fin n, (a k : V ≃ₗᵢ[ℝ] V) (x k)) = w + (a j : V ≃ₗᵢ[ℝ] V) v := fun a ha0 ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji₀, Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase j, (a k : V ≃ₗᵢ[ℝ] V) (x k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rcases Finset.mem_erase.mp hk with ⟨hkj, hk'⟩
        rcases Finset.mem_erase.mp hk' with ⟨hk₀, -⟩; simp [x, hk₀, hkj]
    simp [x, hji₀, ha0, hrest]
  have hval : quadDiffFunctional G g h x = 2 * ‖w‖ ^ 2 := by
    rw [quadDiffFunctional_eq_norm_sum_sq_sub, hsum g hg0, hsum h hh0, @norm_add_sq_real V,
      @norm_add_sq_real V, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    have hinner : ⟪w, (g j : V ≃ₗᵢ[ℝ] V) v⟫ - ⟪w, (h j : V ≃ₗᵢ[ℝ] V) v⟫ = ‖w‖ ^ 2 := by
      rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  rw [hval]
  exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)))

/-- Union of kernels of $K_{\mathbf{g}, \mathbf{h}}$ over all distinct normalized tuples
$\mathbf{g}, \mathbf{h} \in \{1\} \times G^{n-1}$. -/
def quadNullLocus (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (hn : 0 < n) : Set (Fin n → V) :=
  ⋃ p : {p : (Fin n → G) × (Fin n → G) // p.1 ⟨0, hn⟩ = 1 ∧ p.2 ⟨0, hn⟩ = 1 ∧ p.1 ≠ p.2},
    {x : Fin n → V | quadDiffFunctional G p.1.1 p.1.2 x = 0}

theorem quadNullLocus_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (hn : 0 < n) :
    quadNullLocus (V := V) G hn =
      ⋃ p : {p : (Fin n → G) × (Fin n → G) // p.1 ⟨0, hn⟩ = 1 ∧ p.2 ⟨0, hn⟩ = 1 ∧ p.1 ≠ p.2},
        {x : Fin n → V | quadDiffFunctional G p.1.1 p.1.2 x = 0} := by rfl

@[simp, grind =]
theorem mem_quadNullLocus_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (hn : 0 < n) (x : Fin n → V) :
    x ∈ quadNullLocus G hn ↔ ∃ g h : Fin n → G, g ⟨0, hn⟩ = 1 ∧ h ⟨0, hn⟩ = 1 ∧ g ≠ h ∧
      quadDiffFunctional G g h x = 0 := by
  rw [quadNullLocus_def, Set.mem_iUnion]
  exact ⟨fun ⟨⟨⟨g, h⟩, hg, hh, hne⟩, hx⟩ ↦ ⟨g, h, hg, hh, hne, hx⟩,
    fun ⟨g, h, hg, hh, hne, hx⟩ ↦ ⟨⟨⟨g, h⟩, hg, hh, hne⟩, hx⟩⟩

private theorem continuous_finset_sum_aux {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a : α ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_quadDiffFunctional (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (g h : Fin n → G) : Continuous (quadDiffFunctional G g h : (Fin n → V) → ℝ) := by
  rw [quadDiffFunctional_def]
  refine continuous_finset_sum_aux Finset.univ fun i _ ↦
    continuous_finset_sum_aux Finset.univ fun j _ ↦ (continuous_apply j).inner ?_
  exact (((((g j)⁻¹ * g i : G) : V ≃ₗᵢ[ℝ] V).continuous.comp (continuous_apply i))).sub
    (((((h j)⁻¹ * h i : G) : V ≃ₗᵢ[ℝ] V).continuous.comp (continuous_apply i)))

private theorem quadDiffFunctional_line (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (g h : Fin n → G) (w z : Fin n → V) (t : ℝ) :
    quadDiffFunctional G g h (w + t • z) = quadDiffFunctional G g h z * t ^ 2 +
      (2 * (⟪∑ i : Fin n, (g i : V ≃ₗᵢ[ℝ] V) (w i), ∑ i : Fin n, (g i : V ≃ₗᵢ[ℝ] V) (z i)⟫ -
            ⟪∑ i : Fin n, (h i : V ≃ₗᵢ[ℝ] V) (w i), ∑ i : Fin n, (h i : V ≃ₗᵢ[ℝ] V) (z i)⟫)) *
        t + quadDiffFunctional G g h w := by
  simp_rw [quadDiffFunctional_eq_norm_sum_sq_sub]
  have hsum : ∀ a : Fin n → G, (∑ i : Fin n, (a i : V ≃ₗᵢ[ℝ] V) ((w + t • z) i)) =
      (∑ i : Fin n, (a i : V ≃ₗᵢ[ℝ] V) (w i)) + t • ∑ i : Fin n, (a i : V ≃ₗᵢ[ℝ] V) (z i) :=
    fun a ↦ by simp [Pi.add_apply, Pi.smul_apply, map_add, map_smul, Finset.sum_add_distrib,
      Finset.smul_sum]
  rw [hsum g, hsum h, @norm_add_sq_real V, @norm_add_sq_real V, real_inner_smul_right,
    real_inner_smul_right, norm_smul, norm_smul]
  simp_rw [mul_pow, Real.norm_eq_abs, sq_abs]; ring

private theorem finite_quad_roots {a b c : ℝ} (ha : a ≠ 0) :
    {t : ℝ | a * t ^ 2 + b * t + c = 0}.Finite := by
  let P : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ 2 +
    Polynomial.C b * Polynomial.X + Polynomial.C c
  have hP_ne : P ≠ 0 := fun h0 ↦ ha <| by
    have hc2 : P.coeff 2 = a := by simp [P]
    rw [h0, Polynomial.coeff_zero] at hc2; exact hc2.symm
  refine (Finset.finite_toSet P.roots.toFinset).subset fun t ht ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
  simpa [P] using ht

private theorem interior_quadDiffFunctional_zero_eq_empty (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    {g h : Fin n → G} {z : Fin n → V} (hz : quadDiffFunctional G g h z ≠ 0) :
    interior {x : Fin n → V | quadDiffFunctional G g h x = 0} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro w hw; rw [mem_interior_iff_mem_nhds] at hw
  have hcont : Continuous (fun t : ℝ ↦ w + t • z) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : w + (0 : ℝ) • z = w := by simp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.preimage_mem_nhds (h0.symm ▸ hw))
  have hfin : {t : ℝ | quadDiffFunctional G g h (w + t • z) = 0}.Finite := by
    simpa only [quadDiffFunctional_line G g h w z] using finite_quad_roots hz
  let S := hfin.toFinset
  let ι : Fin (S.card + 1) → S := fun k ↦
    ⟨(ε / 2) / ((k.1 : ℝ) + 1), hfin.mem_toFinset.mpr <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have h1 : (1 : ℝ) ≤ (k.1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]
      exact (div_le_self (by positivity) h1).trans_lt (half_lt_self hε)⟩
  have hinj : Function.Injective ι := fun k₁ k₂ hk ↦ by
    have hv := congrArg Subtype.val hk; dsimp [ι] at hv
    have hpos₁ : (0 : ℝ) < (k₁.1 : ℝ) + 1 := by positivity
    have hpos₂ : (0 : ℝ) < (k₂.1 : ℝ) + 1 := by positivity
    have hmul := (div_eq_div_iff hpos₁.ne' hpos₂.ne').mp hv
    exact Fin.ext (Nat.cast_injective (by nlinarith [half_pos hε] : (k₁.1 : ℝ) = k₂.1))
  have hcard := Fintype.card_le_of_injective ι hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega

private theorem interior_iUnion_eq_empty_of_finite {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {S : ι → Set X} (hclosed : ∀ i : ι, IsClosed (S i))
    (hempty : ∀ i : ι, interior (S i) = ∅) : interior (⋃ i : ι, S i) = ∅ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hunion : ∀ {A B : Set X}, IsClosed A → interior A = ∅ → interior B = ∅ →
      interior (A ∪ B) = ∅ := fun {A B} hA hAi hBi ↦ by
    rw [Set.eq_empty_iff_forall_notMem]; intro x hx
    have hsubB : interior (A ∪ B) ∩ Aᶜ ⊆ interior B :=
      interior_maximal (fun y ⟨hyAB, hyA⟩ ↦ (interior_subset hyAB).resolve_left hyA)
        (isOpen_interior.inter hA.isOpen_compl)
    rw [hBi, Set.subset_empty_iff] at hsubB
    have hsubA : interior (A ∪ B) ⊆ interior A := interior_maximal (fun y hy ↦ by
      by_contra hyA; exact Set.eq_empty_iff_forall_notMem.mp hsubB y ⟨hy, hyA⟩) isOpen_interior
    rw [hAi] at hsubA; exact hsubA hx
  have hfin : ∀ s : Finset ι, IsClosed (⋃ i ∈ s, S i) ∧ interior (⋃ i ∈ s, S i) = ∅ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨(hclosed i).union ih.1, hunion (hclosed i) (hempty i) ih.2⟩
  rw [show (⋃ i : ι, S i) = ⋃ i ∈ (Finset.univ : Finset ι), S i by simp]
  exact (hfin Finset.univ).2

private theorem dense_compl_of_interior_eq_empty {X : Type*} [TopologicalSpace X] {N : Set X}
    (hi : interior N = ∅) : Dense Nᶜ := fun x ↦ by
  rw [_root_.mem_closure_iff]; intro U hU hxU; by_contra! hempty
  have hsub : U ⊆ interior N := interior_maximal (fun y hyU ↦ by
    by_contra hyN; exact Set.eq_empty_iff_forall_notMem.mp hempty y ⟨hyU, hyN⟩) hU
  rw [hi] at hsub; exact hsub hxU

/-- Closedness of the quadratic non-uniqueness locus `quadNullLocus G hn`. -/
theorem isClosed_quadNullLocus (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ} (hn : 0 < n) :
    IsClosed (quadNullLocus G hn : Set (Fin n → V)) := by
  rw [quadNullLocus_def]
  exact isClosed_iUnion_of_finite fun p ↦
    isClosed_singleton.preimage (continuous_quadDiffFunctional G p.1.1 p.1.2)

/-- Empty interior (nowhere density) of the closed quadratic non-uniqueness locus
`quadNullLocus G hn`. -/
theorem interior_quadNullLocus_eq_empty (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ}
    (hn : 0 < n) : interior (quadNullLocus G hn : Set (Fin n → V)) = ∅ := by
  rw [quadNullLocus_def]
  refine interior_iUnion_eq_empty_of_finite
    (fun p ↦ isClosed_singleton.preimage (continuous_quadDiffFunctional G p.1.1 p.1.2)) fun p ↦ ?_
  obtain ⟨z, hz⟩ := exists_quadDiffFunctional_ne_zero G hn p.2.1 p.2.2.1 p.2.2.2
  exact interior_quadDiffFunctional_zero_eq_empty G hz

/-- Every dataset outside `quadNullLocus G hn` has a unique Fréchet mean in $V / G$. -/
theorem existsUnique_isFrechetMeanMetric_of_notMem_quadNullLocus (G : Subgroup (V ≃ₗᵢ[ℝ] V))
    [Finite G] {n : ℕ} (hn : 0 < n) {x : Fin n → V} (hx : x ∉ quadNullLocus G hn) :
    ∃! q : OrbitSpace G V, IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) q := by
  by_contra hnot
  obtain ⟨-, g, h, hg0, hh0, hne, -, -, hK0⟩ :=
    exists_ne_tuple_and_quadDiffFunctional_eq_zero_of_not_existsUnique G hn hnot
  exact hx ((mem_quadNullLocus_iff G hn x).mpr ⟨g, h, hg0, hh0, hne, hK0⟩)

/-- Topological and algebraic genericity of Fréchet-mean uniqueness: the exceptional datasets are
contained in the closed nowhere-dense finite union `quadNullLocus G hn` of nonzero homogeneous
quadratic zero loci, whose complement is open and dense in $V^n$. -/
theorem exists_isClosed_nowhereDense_quadZeroLoci_existsUnique_isFrechetMeanMetric
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ} (hn : 0 < n) :
    ∃ N : Set (Fin n → V),
      N = quadNullLocus G hn ∧ IsClosed N ∧ interior N = ∅ ∧ Dense Nᶜ ∧ IsOpen Nᶜ ∧
        ∀ x ∉ N, ∃! q : OrbitSpace G V, IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) q :=
  ⟨quadNullLocus G hn, rfl, isClosed_quadNullLocus G hn, interior_quadNullLocus_eq_empty G hn,
   dense_compl_of_interior_eq_empty (interior_quadNullLocus_eq_empty G hn),
   (isClosed_quadNullLocus G hn).isOpen_compl,
   fun _ hx ↦ existsUnique_isFrechetMeanMetric_of_notMem_quadNullLocus G hn hx⟩

private theorem addHaar_quadDiffFunctional_zero [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (μ : Measure (Fin n → V))
    [μ.IsAddHaarMeasure] {g h : Fin n → G} {z : Fin n → V}
    (hz : quadDiffFunctional G g h z ≠ 0) :
    μ {x : Fin n → V | quadDiffFunctional G g h x = 0} = 0 := by
  have hz_ne : z ≠ 0 := by rintro rfl; apply hz; simp [quadDiffFunctional_apply]
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (Submodule.span ℝ {z})
  let k : ℕ := Module.finrank ℝ W
  let eW : W ≃ₗ[ℝ] (Fin k → ℝ) := LinearEquiv.ofFinrankEq W (Fin k → ℝ) (by simp [k])
  let ez : Submodule.span ℝ {z} ≃ₗ[ℝ] ℝ :=
    (LinearEquiv.toSpanNonzeroSingleton ℝ (Fin n → V) z hz_ne).symm
  let eLin : (Fin n → V) ≃ₗ[ℝ] (Fin k → ℝ) × ℝ :=
    (Submodule.prodEquivOfIsCompl W (Submodule.span ℝ {z}) hcompl.symm).symm.trans (eW.prodCongr ez)
  let e : (Fin n → V) ≃L[ℝ] (Fin k → ℝ) × ℝ := eLin.toContinuousLinearEquiv
  have he_symm : ∀ (y : Fin k → ℝ) (t : ℝ), e.symm (y, t) = (eW.symm y : Fin n → V) + t • z :=
    fun y t ↦ by change eLin.symm (y, t) = _; simp [eLin, ez]
  let S : Set (Fin n → V) := {x : Fin n → V | quadDiffFunctional G g h x = 0}
  refine Measure.addHaar_eq_zero_of_prod_mk_preimage_image_eq_zero μ
    (volume : Measure (Fin k → ℝ)) (volume : Measure ℝ) e
    ((isClosed_singleton.preimage (continuous_quadDiffFunctional G g h)).measurableSet) ?_
  refine Filter.Eventually.of_forall fun y ↦ ?_
  have hslice : Prod.mk y ⁻¹' (e '' S) =
      {t : ℝ | quadDiffFunctional G g h ((eW.symm y : Fin n → V) + t • z) = 0} := by
    ext t; simp only [Set.mem_preimage, Set.mem_image, S, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by
        have hx_eq : x = e.symm (y, t) := by rw [← hxy, e.symm_apply_apply]
        rwa [hx_eq, he_symm] at hx,
      fun ht ↦ ⟨e.symm (y, t), by rwa [he_symm], e.apply_symm_apply (y, t)⟩⟩
  rw [hslice]
  have hfin : {t : ℝ | quadDiffFunctional G g h
      ((eW.symm y : Fin n → V) + t • z) = 0}.Finite := by
    simpa only [quadDiffFunctional_line G g h (eW.symm y : Fin n → V) z] using finite_quad_roots hz
  exact hfin.countable.measure_zero _

/-- Haar / Lebesgue nullity of the non-uniqueness locus: on any finite-dimensional real inner
product space $V$ and for any additive Haar measure $\mu$ on $V^n$, the set of datasets failing to
have a unique Fréchet mean in $V / G$ has measure zero. -/
theorem measure_not_existsUnique_isFrechetMeanMetric_eq_zero [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ} (hn : 0 < n)
    (μ : Measure (Fin n → V)) [μ.IsAddHaarMeasure] :
    μ {x : Fin n → V | ¬ ∃! q : OrbitSpace G V, IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) q} =
      0 := by
  refine measure_mono_null (t := quadNullLocus G hn) (fun x hx ↦ ?_) ?_
  · by_contra hnot; exact hx (existsUnique_isFrechetMeanMetric_of_notMem_quadNullLocus G hn hnot)
  · rw [quadNullLocus_def]; refine measure_iUnion_null fun p ↦ ?_
    obtain ⟨z, hz⟩ := exists_quadDiffFunctional_ne_zero G hn p.2.1 p.2.2.1 p.2.2.2
    exact addHaar_quadDiffFunctional_zero G μ hz

/-- Almost-everywhere uniqueness of the Fréchet mean with respect to any additive Haar measure on
$V^n$. -/
theorem ae_existsUnique_isFrechetMeanMetric [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ} (hn : 0 < n)
    (μ : Measure (Fin n → V)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, ∃! q : OrbitSpace G V, IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) q := by
  rw [ae_iff]; exact measure_not_existsUnique_isFrechetMeanMetric_eq_zero G hn μ

end AbstractInnerProduct

/-- Explicit Lebesgue (`volume`) nullity of the set of datasets in
`Fin n → EuclideanSpace ℝ (Fin d)` with multiple Fréchet means in $\mathbb{R}^d / G$. -/
theorem volume_not_existsUnique_isFrechetMeanMetric_euclideanSpace {n d : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) [Finite G]
    (hn : 0 < n) :
    (volume : Measure (Fin n → EuclideanSpace ℝ (Fin d)))
      {x : Fin n → EuclideanSpace ℝ (Fin d) |
        ¬ ∃! q : OrbitSpace G (EuclideanSpace ℝ (Fin d)),
          IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) q} = 0 :=
  measure_not_existsUnique_isFrechetMeanMetric_eq_zero G hn volume

/-- Coordinate flattening map identifying an $n$-point dataset in `EuclideanSpace ℝ (Fin d)` with
its coordinate array in `Fin n × Fin d → ℝ`. -/
def euclidDatasetCoords {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n × Fin d → ℝ :=
  fun p ↦ (x p.1).ofLp p.2

theorem euclidDatasetCoords_def {n d : ℕ} :
    euclidDatasetCoords (n := n) (d := d) =
      fun (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : Fin n × Fin d) ↦ (x p.1).ofLp p.2 := by rfl

@[simp, grind =]
theorem euclidDatasetCoords_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (p : Fin n × Fin d) : euclidDatasetCoords x p = (x p.1).ofLp p.2 := by rfl

private noncomputable def euclidDatasetEquiv {n d : ℕ} :
    (Fin n → EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (Fin n × Fin d → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := euclidDatasetCoords, invFun := fun w i ↦ WithLp.toLp 2 (fun k ↦ w (i, k)),
      left_inv := fun _ ↦ by ext i k; rfl, right_inv := fun _ ↦ by ext ⟨i, k⟩; rfl,
      map_add' := fun _ _ ↦ by ext ⟨i, k⟩; rfl, map_smul' := fun _ _ ↦ by ext ⟨i, k⟩; rfl }

private noncomputable def stdBasisEuclid {d : ℕ} (k : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Pi.single k (1 : ℝ))

private theorem euclid_eq_sum_stdBasis {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ k : Fin d, (v.ofLp k) • stdBasisEuclid k := by
  ext m; simp [stdBasisEuclid, Pi.single_apply, mul_ite, mul_one, mul_zero]

private noncomputable def quadDiffMvPoly {n d : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (g h : Fin n → G) : MvPolynomial (Fin n × Fin d) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, ∑ l : Fin d,
    MvPolynomial.C ⟪stdBasisEuclid k,
      (((g j)⁻¹ * g i : G) : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
          (stdBasisEuclid l) -
        (((h j)⁻¹ * h i : G) : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
          (stdBasisEuclid l)⟫ *
      MvPolynomial.X (j, k) * MvPolynomial.X (i, l)

private theorem eval_quadDiffMvPoly {n d : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (g h : Fin n → G) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (euclidDatasetCoords x) (quadDiffMvPoly G g h) =
      quadDiffFunctional G g h x := by
  rw [quadDiffMvPoly, quadDiffFunctional_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (((g j)⁻¹ * g i : G) : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap -
      (((h j)⁻¹ * h i : G) : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap
  change MvPolynomial.eval (euclidDatasetCoords x) (∑ k : Fin d, ∑ l : Fin d,
    MvPolynomial.C ⟪stdBasisEuclid k, A (stdBasisEuclid l)⟫ *
      MvPolynomial.X (j, k) * MvPolynomial.X (i, l)) = ⟪x j, A (x i)⟫
  conv_rhs => rw [euclid_eq_sum_stdBasis (x j), euclid_eq_sum_stdBasis (x i)]
  rw [map_sum, sum_inner, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, map_mul, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X, euclidDatasetCoords_apply,
    euclidDatasetCoords_apply]; ring

/-- Semi-algebraic genericity of Fréchet-mean uniqueness on `Fin n × Fin d → ℝ`: the exceptional
datasets in `Fin n → EuclideanSpace ℝ (Fin d)` map under `euclidDatasetCoords` into a closed,
nowhere-dense, Lebesgue-null `TauCeti.IsSemialgebraic` union of polynomial zero loci. -/
theorem exists_isSemialgebraic_isClosed_nowhereDense_existsUnique_isFrechetMeanMetric {n d : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) [Finite G]
    (hn : 0 < n) :
    ∃ N : Set (Fin n × Fin d → ℝ), TauCeti.IsSemialgebraic N ∧ IsClosed N ∧ interior N = ∅ ∧
      (volume : Measure (Fin n × Fin d → ℝ)) N = 0 ∧
      ∀ x : Fin n → EuclideanSpace ℝ (Fin d), euclidDatasetCoords x ∉ N →
        ∃! q : OrbitSpace G (EuclideanSpace ℝ (Fin d)),
          IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) q := by
  let N : Set (Fin n × Fin d → ℝ) := euclidDatasetEquiv '' quadNullLocus G hn
  have hN_poly : N =
      ⋃ p : {p : (Fin n → G) × (Fin n → G) // p.1 ⟨0, hn⟩ = 1 ∧ p.2 ⟨0, hn⟩ = 1 ∧ p.1 ≠ p.2},
        {w : Fin n × Fin d → ℝ | MvPolynomial.eval w (quadDiffMvPoly G p.1.1 p.1.2) = 0} := by
    ext w; simp only [N, Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq, mem_quadNullLocus_iff]
    constructor
    · rintro ⟨x, ⟨g, h, hg0, hh0, hne, hK0⟩, rfl⟩
      refine ⟨⟨⟨g, h⟩, hg0, hh0, hne⟩, ?_⟩
      change MvPolynomial.eval (euclidDatasetCoords x) (quadDiffMvPoly G g h) = 0
      rw [eval_quadDiffMvPoly, hK0]
    · rintro ⟨⟨⟨g, h⟩, hg0, hh0, hne⟩, hw0⟩
      refine ⟨euclidDatasetEquiv.symm w, ⟨g, h, hg0, hh0, hne, ?_⟩,
        euclidDatasetEquiv.apply_symm_apply w⟩
      have heq : euclidDatasetCoords (euclidDatasetEquiv.symm w) = w :=
        euclidDatasetEquiv.apply_symm_apply w
      rw [← eval_quadDiffMvPoly, heq, hw0]
  have hsemi : TauCeti.IsSemialgebraic N := by
    rw [hN_poly]; exact TauCeti.IsSemialgebraic.iUnion fun p ↦
      TauCeti.isSemialgebraic_eval_eq_zero (quadDiffMvPoly G p.1.1 p.1.2)
  have hclosed : IsClosed N :=
    euclidDatasetEquiv.toHomeomorph.isClosed_image.mpr (isClosed_quadNullLocus G hn)
  have hint : interior N = ∅ := by
    change interior (euclidDatasetEquiv.toHomeomorph '' quadNullLocus G hn) = ∅
    rw [← euclidDatasetEquiv.toHomeomorph.image_interior, interior_quadNullLocus_eq_empty G hn,
      Set.image_empty]
  have hnull_dom : (volume : Measure (Fin n → EuclideanSpace ℝ (Fin d)))
      (quadNullLocus G hn) = 0 := by
    rw [quadNullLocus_def]; refine measure_iUnion_null fun p ↦ ?_
    obtain ⟨z, hz⟩ := exists_quadDiffFunctional_ne_zero G hn p.2.1 p.2.2.1 p.2.2.2
    exact addHaar_quadDiffFunctional_zero G volume hz
  have hnull : (volume : Measure (Fin n × Fin d → ℝ)) N = 0 := by
    have hqmp := euclidDatasetEquiv.symm.toContinuousAddEquiv.quasiMeasurePreserving_addHaar
      (volume : Measure (Fin n × Fin d → ℝ))
      (volume : Measure (Fin n → EuclideanSpace ℝ (Fin d)))
    have hpre := hqmp.preimage_null hnull_dom
    have heq_set : (euclidDatasetEquiv.symm.toContinuousAddEquiv :
        (Fin n × Fin d → ℝ) → (Fin n → EuclideanSpace ℝ (Fin d))) ⁻¹' quadNullLocus G hn = N := by
      ext w
      simp only [N, Set.mem_preimage, Set.mem_image, ContinuousLinearEquiv.toContinuousAddEquiv_coe]
      exact ⟨fun hw ↦ ⟨euclidDatasetEquiv.symm w, hw, euclidDatasetEquiv.apply_symm_apply w⟩,
        fun ⟨x, hx, hxw⟩ ↦ by rwa [← hxw, euclidDatasetEquiv.symm_apply_apply]⟩
    rwa [heq_set] at hpre
  exact ⟨N, hsemi, hclosed, hint, hnull, fun x hx ↦
    existsUnique_isFrechetMeanMetric_of_notMem_quadNullLocus G hn fun h ↦ hx ⟨x, h, rfl⟩⟩

/-- Flattened `Fin (n * d) → ℝ` semi-algebraic genericity of Fréchet-mean uniqueness via
`finProdFinEquiv`. -/
theorem exists_isSemialgebraic_finMul_existsUnique_isFrechetMeanMetric {n d : ℕ}
    (G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))) [Finite G]
    (hn : 0 < n) :
    ∃ M : Set (Fin (n * d) → ℝ), TauCeti.IsSemialgebraic M ∧ IsClosed M ∧ interior M = ∅ ∧
      (volume : Measure (Fin (n * d) → ℝ)) M = 0 ∧
      ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        (euclidDatasetCoords x ∘ finProdFinEquiv.symm) ∉ M →
        ∃! q : OrbitSpace G (EuclideanSpace ℝ (Fin d)),
          IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) q := by
  obtain ⟨N, hsemi, hclosed, hint, hnull, huniq⟩ :=
    exists_isSemialgebraic_isClosed_nowhereDense_existsUnique_isFrechetMeanMetric G hn
  let φ : (Fin (n * d) → ℝ) ≃ₜ (Fin n × Fin d → ℝ) :=
    (Homeomorph.piCongrLeft (Y := fun _ : Fin (n * d) ↦ ℝ) finProdFinEquiv).symm
  let M : Set (Fin (n * d) → ℝ) := (fun z : Fin (n * d) → ℝ ↦ z ∘ finProdFinEquiv) ⁻¹' N
  have hM_eq : M = φ ⁻¹' N := rfl
  refine ⟨M, hsemi.preimage_comp finProdFinEquiv, hclosed.preimage φ.continuous, ?_, ?_, ?_⟩
  · rw [hM_eq, ← φ.preimage_interior, hint, Set.preimage_empty]
  · exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (n * d) ↦ ℝ)
      finProdFinEquiv).symm.preimage_null hnull
  · intro x hx; refine huniq x fun hxN ↦ hx ?_
    have hcomp : (euclidDatasetCoords x ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv =
        euclidDatasetCoords x := by ext p; simp
    change ((euclidDatasetCoords x ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv) ∈ N; rwa [hcomp]

end GenericUniqueness

end Papers.arxiv_2610_24191
