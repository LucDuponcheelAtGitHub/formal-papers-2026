module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhab Ghosal, Dmitry Tsarev, "On the
   largest size of sum-free sets in symmetric regions", arXiv:2607.07991v1,
   https://arxiv.org/abs/2607.07991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07991.Defs
public import Papers.arxiv_2607_07991.GegenbauerBound
public import Papers.arxiv_2607_07991.SphericalHarmonicCorrelation

/-!
# Harmonic Analysis on the Sphere and Exponential Sum-Free Bounds on the Ball

This module formalizes Section 2.5 and Proposition 1.3 (`\label{fourier prop}`) of Anubhab Ghosal
and Dmitry Tsarev, *On the largest size of sum-free sets in symmetric regions* (`arXiv:2607.07991`):

1. **Inner-product-`1/2` spherical slice $S(z)$, involution $y \mapsto z - y$, and slice measure
   $\mu_{S(z)}$**:
   for $d \ge 2$ and $z \in \mathbb{S}^{d-1}$, we define the slice
   $S(z) = \{y \in \mathbb{S}^{d-1} : \langle y, z \rangle = 1 / 2\}$ (`halfInnerSlice`), the
   orthogonal reflection across $\mathbb{R} \cdot z$ (`sliceReflection`) acting on $S(z)$ as the
   involution $y \mapsto z - y$, and the unique `sphereStabilizer z`-invariant Borel probability
   measure $\mu_{S(z)}$ supported on $S(z)$ (`halfInnerSliceMeasure`). For every measurable
   sum-free subset $A \subseteq \mathbb{S}^{d-1}$ and every $z \in A$, disjointness of $A$ and
   $z - A$ yields $\mu_{S(z)}(A) \le 1 / 2$ (`halfInnerSliceMeasure_real_le_half`).
2. **Slice disintegration and upper bound (Equation `\label{eqn: E upper bound}`)**:
   for any unit vectors $u_0, v_0 \in \mathbb{S}^{d-1}$ with $\langle u_0, v_0 \rangle = 1 / 2$ and
   indicator $f = 1_A$, disintegrating the Haar correlation integral over `sphereStabilizer u₀`
   gives
   $$\int_{O(\mathbb{R}^d)} f(\rho u_0) f(\rho v_0)\,d\rho
     = \int_{\mathbb{S}^{d-1}} 1_A(z)\,\mu_{S(z)}(A)\,d\mu_{\mathbb{S}^{d-1}}(z)
     \le \frac{\mu_{\mathbb{S}^{d-1}}(A)}{2}$$
   (`integral_orthogonalHaarMeasure_indicator_mul_eq_integral_sliceMeasure`,
   `integral_orthogonalHaarMeasure_indicator_mul_le`).
3. **Harmonic expansion, Parseval's identity, and lower bound
   (Equations `\label{eq: E expanded}`, `\label{eqn: E lower bound}`)**:
   combining `integral_orthogonalHaarMeasure_mul_eq_tsum`, Parseval's identity
   $\sum_{i=0}^\infty \|f^{=i}\|_2^2 = \alpha$, and the Gegenbauer lower bound
   $P_{d, i}(1/2) \ge -\exp(-cd)$ gives
   $\alpha^2 - \exp(-cd)\,\alpha \le \int_{O(\mathbb{R}^d)} f(\rho u_0) f(\rho v_0)\,d\rho$
   (`sq_sub_exp_mul_le_integral_orthogonalHaarMeasure_indicator_mul`).
4. **Exponential sum-free bounds on $\mathbb{S}^{d-1}$ and $\mathbb{B}^d(0, 1)$
   (Proposition 1.3)**:
   comparing the upper and lower bounds gives $\sigma(\mathbb{S}^{d-1}) \le 1/2 + \exp(-cd)$ for
   all $d \ge d_0$ (`sphereSumFreeDensity_le_half_add_exp`, `exists_pos_sphereSumFreeDensity_le`),
   and spherical-shell integration (`regionSumFreeDensity_ball_le_sphereSumFreeDensity`) transfers
   the bound to the open and closed unit Euclidean balls
   (`regionSumFreeDensity_ball_le_half_add_exp`, `exists_pos_regionSumFreeDensity_ball_le`,
   `exists_pos_regionSumFreeDensity_closedBall_le`).

## Main declarations

* `halfInnerSlice`, `halfInnerSlice_nonempty`, `sliceReflection`,
  `sliceReflection_apply_of_mem_halfInnerSlice`
* `halfInnerSliceMeasure`, `halfInnerSliceMeasure_unique`, `halfInnerSliceMeasure_eq_map_of_mem`,
  `map_toHomeomorphSphere_halfInnerSliceMeasure`, `halfInnerSliceMeasure_real_le_half`
* `integral_orthogonalHaarMeasure_indicator_mul_eq_integral_sliceMeasure`,
  `integral_orthogonalHaarMeasure_indicator_mul_le`
* `integral_orthogonalHaarMeasure_indicator_mul_eq_sq_add_tsum`,
  `sq_sub_exp_mul_le_integral_orthogonalHaarMeasure_indicator_mul`
* `sphereSumFreeDensity_le_half_add_exp`, `exists_pos_sphereSumFreeDensity_le`,
  `regionSumFreeDensity_ball_le_half_add_exp`, `regionSumFreeDensity_closedBall_le_half_add_exp`,
  `exists_pos_regionSumFreeDensity_ball_le`, `exists_pos_regionSumFreeDensity_closedBall_le`

## Source correspondence

* `main.tex` (`arXiv:2607.07991`):
  - §1, `\label{fourier prop}` (lines 190–199): `exists_pos_regionSumFreeDensity_ball_le`,
    `exists_pos_regionSumFreeDensity_closedBall_le`, `regionSumFreeDensity_ball_le_half_add_exp`,
    `exists_pos_sphereSumFreeDensity_le`.
  - §2.5 ("Harmonic analysis on the sphere", lines 380–411):
    - Slice $S(z)$ and surface measure $\mu_{S(z)}$ (lines 386–389): `halfInnerSlice`,
      `sliceReflection`, `halfInnerSliceMeasure`, `halfInnerSliceMeasure_real_le_half`.
    - Equation `\label{eqn: E upper bound}` (lines 390–393):
      `integral_orthogonalHaarMeasure_indicator_mul_eq_integral_sliceMeasure`,
      `integral_orthogonalHaarMeasure_indicator_mul_le`.
    - Equation `\label{eq: E expanded}` (lines 395–398):
      `integral_orthogonalHaarMeasure_indicator_mul_eq_sq_add_tsum`.
    - Equation `\label{eqn: E lower bound}` and Parseval's identity (lines 406–410):
      `sq_sub_exp_mul_le_integral_orthogonalHaarMeasure_indicator_mul`,
      `uniformSphereMeasure_real_le_half_add_exp`, `sphereSumFreeDensity_le_half_add_exp`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_07991

open MeasureTheory Metric Set Polynomial TauCeti.Probability
open scoped Convex Convex.IsClosedOrthogonalSubgroup ENNReal InnerProductSpace RealInnerProductSpace
  Topology

/-! ### Section 1: Inner-product-`1/2` spherical slice $S(z)$ and surface measure $\mu_{S(z)}$ -/

section SphericalSlice

/-- The $(d-2)$-dimensional spherical slice $S(z) = \{y \in \mathbb{S}^{d-1} : \langle y, z \rangle
= 1/2\}$ centered about $z \in \mathbb{S}^{d-1}$. -/
def halfInnerSlice {d : ℕ} (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {y | ⟪(y : EuclideanSpace ℝ (Fin d)), (z : EuclideanSpace ℝ (Fin d))⟫ = 1 / 2}

/-- Definitional unfolding of `halfInnerSlice`. -/
theorem halfInnerSlice_def {d : ℕ} (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    halfInnerSlice z =
      {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ⟪(y : EuclideanSpace ℝ (Fin d)), (z : EuclideanSpace ℝ (Fin d))⟫ = 1 / 2} := by
  rfl

/-- Membership characterization for `halfInnerSlice`. -/
@[simp, grind =]
theorem mem_halfInnerSlice_iff {d : ℕ} {z y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    y ∈ halfInnerSlice z ↔
      ⟪(y : EuclideanSpace ℝ (Fin d)), (z : EuclideanSpace ℝ (Fin d))⟫ = 1 / 2 := by
  rfl

/-- `halfInnerSlice z` is a closed subset of $\mathbb{S}^{d-1}$. -/
theorem isClosed_halfInnerSlice {d : ℕ} (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsClosed (halfInnerSlice z) :=
  isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const

/-- `halfInnerSlice z` is Borel measurable. -/
theorem measurableSet_halfInnerSlice {d : ℕ} (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    MeasurableSet (halfInnerSlice z) :=
  (isClosed_halfInnerSlice z).measurableSet

/-- Standard first unit vector $e_0 \in \mathbb{S}^{d-1}$ for `2 ≤ d`. -/
def stdHalfPairFirst {d : ℕ} (hd : 2 ≤ d) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one ⟨0, by omega⟩⟩

/-- Standard companion unit vector $\frac{1}{2} e_0 + \frac{\sqrt{3}}{2} e_1 \in \mathbb{S}^{d-1}$
having inner product $1 / 2$ with `stdHalfPairFirst hd`. -/
def stdHalfPairSecond {d : ℕ} (hd : 2 ≤ d) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨(1 / 2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
      (Real.sqrt 3 / 2 : ℝ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hnorm0 : ‖e0‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one ⟨0, by omega⟩
    have hnorm1 : ‖e1‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one ⟨1, by omega⟩
    have horth : ⟪e0, e1⟫ = 0 := by
      have h := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).2 h01
      simpa [e0, e1] using h
    set v : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • e0 + (Real.sqrt 3 / 2 : ℝ) • e1
    have hsq : ‖v‖ ^ 2 = 1 := by
      dsimp only [v]
      rw [norm_add_sq_real, norm_smul, norm_smul, hnorm0, hnorm1, inner_smul_left,
        inner_smul_right, horth]
      simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, add_zero, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    change ‖v‖ = 1
    nlinarith [norm_nonneg v]⟩

/-- `stdHalfPairFirst hd` and `stdHalfPairSecond hd` have inner product `1 / 2`. -/
theorem inner_stdHalfPair {d : ℕ} (hd : 2 ≤ d) :
    ⟪(stdHalfPairFirst hd : EuclideanSpace ℝ (Fin d)),
      (stdHalfPairSecond hd : EuclideanSpace ℝ (Fin d))⟫ = 1 / 2 := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hnorm0 : ‖e0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one ⟨0, by omega⟩
  have horth : ⟪e0, e1⟫ = 0 := by
    have h := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).2 h01
    simpa [e0, e1] using h
  change ⟪e0, (1 / 2 : ℝ) • e0 + (Real.sqrt 3 / 2 : ℝ) • e1⟫ = 1 / 2
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hnorm0,
    horth]
  norm_num

/-- `stdHalfPairSecond hd` lies in `halfInnerSlice (stdHalfPairFirst hd)`. -/
theorem stdHalfPairSecond_mem_halfInnerSlice {d : ℕ} (hd : 2 ≤ d) :
    stdHalfPairSecond hd ∈ halfInnerSlice (stdHalfPairFirst hd) := by
  rw [mem_halfInnerSlice_iff, real_inner_comm]
  exact inner_stdHalfPair hd

/-- For `2 ≤ d` and every $z \in \mathbb{S}^{d-1}$, the slice $S(z)$ is nonempty. -/
theorem halfInnerSlice_nonempty {d : ℕ} (hd : 2 ≤ d)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (halfInnerSlice z).Nonempty := by
  let u₀ := stdHalfPairFirst hd
  let v₀ := stdHalfPairSecond hd
  let R := (ℝ ∙ (u₀.1 - z.1))ᗮ.reflection
  have hRu0 : R u₀.1 = z.1 :=
    Submodule.reflection_sub
      ((norm_eq_of_mem_sphere u₀).trans (norm_eq_of_mem_sphere z).symm)
  refine ⟨Convex.toHomeomorphSphere R v₀, ?_⟩
  rw [mem_halfInnerSlice_iff, Convex.toHomeomorphSphere_apply, ← hRu0, R.inner_map_map,
    real_inner_comm]
  exact inner_stdHalfPair hd

/-- Orthogonal reflection across the line $\mathbb{R} \cdot z$, which fixes $z$ and restricts to the
involution $y \mapsto z - y$ on the slice $S(z)$. -/
def sliceReflection {d : ℕ} (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ℝ ∙ (z : EuclideanSpace ℝ (Fin d))).reflection

/-- `sliceReflection z` lies in the orthogonal stabilizer `sphereStabilizer z`. -/
theorem sliceReflection_mem_sphereStabilizer {d : ℕ}
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sliceReflection z ∈ sphereStabilizer z := by
  rw [mem_sphereStabilizer_iff, sliceReflection]
  exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self z.1)

/-- On the slice $S(z)$, `sliceReflection z` acts as the involution $y \mapsto z - y$. -/
theorem sliceReflection_apply_of_mem_halfInnerSlice {d : ℕ}
    {z y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hy : y ∈ halfInnerSlice z) :
    sliceReflection z (y : EuclideanSpace ℝ (Fin d)) =
      (z : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)) := by
  have hyz : ⟪(y : EuclideanSpace ℝ (Fin d)), (z : EuclideanSpace ℝ (Fin d))⟫ = 1 / 2 :=
    (mem_halfInnerSlice_iff.mp hy)
  have hzz : ⟪(z : EuclideanSpace ℝ (Fin d)), (z : EuclideanSpace ℝ (Fin d))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow]
  have hmem_span : (1 / 2 : ℝ) • (z : EuclideanSpace ℝ (Fin d)) ∈
      ℝ ∙ (z : EuclideanSpace ℝ (Fin d)) :=
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z.1)
  have hmem_orth : (y : EuclideanSpace ℝ (Fin d)) - (1 / 2 : ℝ) • (z : EuclideanSpace ℝ (Fin d)) ∈
      (ℝ ∙ (z : EuclideanSpace ℝ (Fin d)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [inner_sub_left, inner_smul_left, hyz, hzz]
    norm_num
  have hdecomp : (y : EuclideanSpace ℝ (Fin d)) =
      (1 / 2 : ℝ) • (z : EuclideanSpace ℝ (Fin d)) +
        ((y : EuclideanSpace ℝ (Fin d)) - (1 / 2 : ℝ) • (z : EuclideanSpace ℝ (Fin d))) := by
    abel
  calc sliceReflection z (y : EuclideanSpace ℝ (Fin d))
      = sliceReflection z ((1 / 2 : ℝ) • z.1 + (y.1 - (1 / 2 : ℝ) • z.1)) := by rw [← hdecomp]
    _ = sliceReflection z ((1 / 2 : ℝ) • z.1) + sliceReflection z (y.1 - (1 / 2 : ℝ) • z.1) :=
        map_add _ _ _
    _ = (1 / 2 : ℝ) • z.1 + -(y.1 - (1 / 2 : ℝ) • z.1) := by
        rw [sliceReflection, Submodule.reflection_mem_subspace_eq_self hmem_span,
          Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hmem_orth]
    _ = z.1 - y.1 := by module

/-- If $y \in S(z)$, then `Convex.toHomeomorphSphere (sliceReflection z) y` also lies in $S(z)$. -/
theorem toHomeomorphSphere_sliceReflection_mem_halfInnerSlice {d : ℕ}
    {z y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hy : y ∈ halfInnerSlice z) :
    Convex.toHomeomorphSphere (sliceReflection z) y ∈ halfInnerSlice z := by
  rw [mem_halfInnerSlice_iff, Convex.toHomeomorphSphere_apply]
  have hz : sliceReflection z z.1 = z.1 :=
    (mem_sphereStabilizer_iff z).mp (sliceReflection_mem_sphereStabilizer z)
  conv_lhs => rw [← hz, (sliceReflection z).inner_map_map]
  exact mem_halfInnerSlice_iff.mp hy

/-- The uniform $(d-2)$-dimensional surface probability measure $\mu_{S(z)}$ on the slice $S(z)$
(viewed as a Borel probability measure on $\mathbb{S}^{d-1}$ supported on $S(z)$), obtained by
pushing forward the normalized Haar probability measure on `sphereStabilizer z`. -/
def halfInnerSliceMeasure {d : ℕ} (hd : 2 ≤ d)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (isClosedOrthogonalSubgroup_sphereStabilizer z).haarMeasure.map
    (fun g : sphereStabilizer z ↦
      Convex.toHomeomorphSphere g.1 (halfInnerSlice_nonempty hd z).choose)

private lemma measurable_stabilizerOrbit {d : ℕ}
    (z y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Measurable (fun g : sphereStabilizer z ↦ Convex.toHomeomorphSphere g.1 y₀) :=
  (Convex.continuous_toHomeomorphSphere_prod.comp
    (continuous_subtype_val.prodMk continuous_const)).measurable

private lemma toHomeomorphSphere_mem_halfInnerSlice_of_mem_stabilizer {d : ℕ}
    {z y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hy₀ : y₀ ∈ halfInnerSlice z)
    {g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hg : g ∈ sphereStabilizer z) :
    Convex.toHomeomorphSphere g y₀ ∈ halfInnerSlice z := by
  rw [mem_halfInnerSlice_iff, Convex.toHomeomorphSphere_apply]
  have hgz : g z.1 = z.1 := (mem_sphereStabilizer_iff z).mp hg
  conv_lhs => rw [← hgz, g.inner_map_map]
  exact mem_halfInnerSlice_iff.mp hy₀

private lemma exists_mem_sphereStabilizer_toHomeomorphSphere_eq {d : ℕ}
    {z y₁ y₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hy₁ : y₁ ∈ halfInnerSlice z) (hy₂ : y₂ ∈ halfInnerSlice z) :
    ∃ g ∈ sphereStabilizer z, Convex.toHomeomorphSphere g y₁ = y₂ := by
  let R := (ℝ ∙ (y₁.1 - y₂.1))ᗮ.reflection
  have hRz : R z.1 = z.1 := Submodule.reflection_mem_subspace_eq_self <| by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
      mem_halfInnerSlice_iff.mp hy₁, mem_halfInnerSlice_iff.mp hy₂, sub_self]
  have hRy : Convex.toHomeomorphSphere R y₁ = y₂ := Subtype.ext <|
    Submodule.reflection_sub ((norm_eq_of_mem_sphere y₁).trans (norm_eq_of_mem_sphere y₂).symm)
  exact ⟨R, (mem_sphereStabilizer_iff z).mpr hRz, hRy⟩

/-- `halfInnerSliceMeasure hd z` is a Borel probability measure on $\mathbb{S}^{d-1}$. -/
theorem isProbabilityMeasure_halfInnerSliceMeasure {d : ℕ} (hd : 2 ≤ d)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsProbabilityMeasure (halfInnerSliceMeasure hd z) :=
  ⟨by
    rw [halfInnerSliceMeasure,
      Measure.map_apply (measurable_stabilizerOrbit z _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `halfInnerSliceMeasure hd z` is invariant under `sphereStabilizer z`. -/
theorem isGroupInvariantMeasure_halfInnerSliceMeasure {d : ℕ} (hd : 2 ≤ d)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Convex.IsGroupInvariantMeasure (sphereStabilizer z) (halfInnerSliceMeasure hd z) := by
  intro g hg
  let y₀ := (halfInnerSlice_nonempty hd z).choose
  let hG := isClosedOrthogonalSubgroup_sphereStabilizer z
  have hmeas := measurable_stabilizerOrbit z y₀
  rw [halfInnerSliceMeasure, Measure.map_map (Convex.measurable_toHomeomorphSphere g) hmeas]
  have hcomp : Convex.toHomeomorphSphere g ∘ (fun h : sphereStabilizer z ↦
      Convex.toHomeomorphSphere h.1 y₀) =
      (fun h : sphereStabilizer z ↦ Convex.toHomeomorphSphere h.1 y₀) ∘
        ((⟨g, hg⟩ : sphereStabilizer z) * ·) :=
    funext fun h ↦ by ext; simp [Subgroup.coe_mul]
  rw [hcomp, ← Measure.map_map hmeas (measurable_const_mul (⟨g, hg⟩ : sphereStabilizer z)),
    map_mul_left_eq_self]

/-- `halfInnerSliceMeasure hd z` assigns full measure `1` to the slice `halfInnerSlice z`. -/
theorem halfInnerSliceMeasure_halfInnerSlice_eq_one {d : ℕ} (hd : 2 ≤ d)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    halfInnerSliceMeasure hd z (halfInnerSlice z) = 1 := by
  let y₀ := (halfInnerSlice_nonempty hd z).choose
  have hy₀ : y₀ ∈ halfInnerSlice z := (halfInnerSlice_nonempty hd z).choose_spec
  rw [halfInnerSliceMeasure,
    Measure.map_apply (measurable_stabilizerOrbit z y₀) (measurableSet_halfInnerSlice z)]
  have hpre : (fun g : sphereStabilizer z ↦ Convex.toHomeomorphSphere g.1 y₀) ⁻¹'
      halfInnerSlice z = Set.univ :=
    Set.eq_univ_of_forall fun g ↦ toHomeomorphSphere_mem_halfInnerSlice_of_mem_stabilizer hy₀ g.2
  rw [hpre, measure_univ]

/-- Uniqueness of the uniform slice measure $\mu_{S(z)}$: any `sphereStabilizer z`-invariant Borel
probability measure on $\mathbb{S}^{d-1}$ supported on $S(z)$ equals `halfInnerSliceMeasure hd z`.
-/
theorem halfInnerSliceMeasure_unique {d : ℕ} (hd : 2 ≤ d)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} [IsProbabilityMeasure μ]
    (hinv : Convex.IsGroupInvariantMeasure (sphereStabilizer z) μ)
    (hsupp : μ (halfInnerSlice z) = 1) :
    μ = halfInnerSliceMeasure hd z := by
  have : IsProbabilityMeasure (halfInnerSliceMeasure hd z) :=
    isProbabilityMeasure_halfInnerSliceMeasure hd z
  refine ((isClosedOrthogonalSubgroup_sphereStabilizer z)
    |>.measure_eq_iff_forall_isGroupInvariantSphereFun hinv
      (isGroupInvariantMeasure_halfInnerSliceMeasure hd z)).mpr fun f hf ↦ ?_
  obtain ⟨y₀, hy₀⟩ := halfInnerSlice_nonempty hd z
  have hconst_on : ∀ y ∈ halfInnerSlice z, f y = f y₀ := fun y hy ↦ by
    obtain ⟨g, hg, hgy⟩ := exists_mem_sphereStabilizer_toHomeomorphSphere_eq hy hy₀
    rw [← hf.apply_eq hg y, hgy]
  have hcompl_μ : μ (halfInnerSlice z)ᶜ = 0 := by
    rw [measure_compl (measurableSet_halfInnerSlice z) (measure_ne_top μ _), measure_univ, hsupp,
      tsub_self]
  have hcompl_slice : halfInnerSliceMeasure hd z (halfInnerSlice z)ᶜ = 0 := by
    rw [measure_compl (measurableSet_halfInnerSlice z) (measure_ne_top _ _), measure_univ,
      halfInnerSliceMeasure_halfInnerSlice_eq_one hd z, tsub_self]
  have hae₁ : (fun y ↦ f y) =ᵐ[μ] fun _ ↦ f y₀ := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy ↦ fun hmem ↦ hy (hconst_on y hmem)) hcompl_μ
  have hae₂ : (fun y ↦ f y) =ᵐ[halfInnerSliceMeasure hd z] fun _ ↦ f y₀ := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy ↦ fun hmem ↦ hy (hconst_on y hmem)) hcompl_slice
  rw [integral_congr_ae hae₁, integral_congr_ae hae₂, integral_const, integral_const, probReal_univ,
    probReal_univ]

/-- Orbit pushforward formula for `halfInnerSliceMeasure hd z`: independent of the chosen basepoint
$y_0 \in S(z)$. -/
theorem halfInnerSliceMeasure_eq_map_of_mem {d : ℕ} (hd : 2 ≤ d)
    {z y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hy₀ : y₀ ∈ halfInnerSlice z) :
    halfInnerSliceMeasure hd z =
      (isClosedOrthogonalSubgroup_sphereStabilizer z).haarMeasure.map
        (fun g : sphereStabilizer z ↦ Convex.toHomeomorphSphere g.1 y₀) := by
  have hmeas := measurable_stabilizerOrbit z y₀
  let μ := (isClosedOrthogonalSubgroup_sphereStabilizer z).haarMeasure.map
    (fun g : sphereStabilizer z ↦ Convex.toHomeomorphSphere g.1 y₀)
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hinv : Convex.IsGroupInvariantMeasure (sphereStabilizer z) μ := by
    intro g hg
    rw [Measure.map_map (Convex.measurable_toHomeomorphSphere g) hmeas]
    have hcomp : Convex.toHomeomorphSphere g ∘ (fun h : sphereStabilizer z ↦
        Convex.toHomeomorphSphere h.1 y₀) =
        (fun h : sphereStabilizer z ↦ Convex.toHomeomorphSphere h.1 y₀) ∘
          ((⟨g, hg⟩ : sphereStabilizer z) * ·) :=
      funext fun h ↦ by ext; simp [Subgroup.coe_mul]
    rw [hcomp, ← Measure.map_map hmeas (measurable_const_mul (⟨g, hg⟩ : sphereStabilizer z)),
      map_mul_left_eq_self]
  have hsupp : μ (halfInnerSlice z) = 1 := by
    rw [Measure.map_apply hmeas (measurableSet_halfInnerSlice z)]
    have hpre : (fun g : sphereStabilizer z ↦ Convex.toHomeomorphSphere g.1 y₀) ⁻¹'
        halfInnerSlice z = Set.univ :=
      Set.eq_univ_of_forall fun g ↦ toHomeomorphSphere_mem_halfInnerSlice_of_mem_stabilizer hy₀ g.2
    rw [hpre, measure_univ]
  exact (halfInnerSliceMeasure_unique hd z hinv hsupp).symm

/-- Orthogonal equivariance of the slice surface measure:
$\rho_* \mu_{S(z)} = \mu_{S(\rho z)}$ for every $\rho \in O(\mathbb{R}^d)$. -/
theorem map_toHomeomorphSphere_halfInnerSliceMeasure {d : ℕ} (hd : 2 ≤ d)
    (ρ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (halfInnerSliceMeasure hd z).map (Convex.toHomeomorphSphere ρ) =
      halfInnerSliceMeasure hd (Convex.toHomeomorphSphere ρ z) := by
  have : IsProbabilityMeasure (halfInnerSliceMeasure hd z) :=
    isProbabilityMeasure_halfInnerSliceMeasure hd z
  let μ := (halfInnerSliceMeasure hd z).map (Convex.toHomeomorphSphere ρ)
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (Convex.measurable_toHomeomorphSphere ρ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hinv : Convex.IsGroupInvariantMeasure
      (sphereStabilizer (Convex.toHomeomorphSphere ρ z)) μ := by
    intro g hg
    have hconj : ρ⁻¹ * g * ρ ∈ sphereStabilizer z := by
      rw [mem_sphereStabilizer_iff]
      have hgz : g (ρ z.1) = ρ z.1 := (mem_sphereStabilizer_iff _).mp hg
      change ρ.symm (g (ρ z.1)) = z.1
      rw [hgz, ρ.symm_apply_apply]
    rw [Measure.map_map (Convex.measurable_toHomeomorphSphere g)
      (Convex.measurable_toHomeomorphSphere ρ)]
    have hcomp : Convex.toHomeomorphSphere g ∘ Convex.toHomeomorphSphere ρ =
        Convex.toHomeomorphSphere ρ ∘ Convex.toHomeomorphSphere (ρ⁻¹ * g * ρ) :=
      funext fun u ↦ by ext; simp
    rw [hcomp, ← Measure.map_map (Convex.measurable_toHomeomorphSphere ρ)
      (Convex.measurable_toHomeomorphSphere (ρ⁻¹ * g * ρ)),
      isGroupInvariantMeasure_halfInnerSliceMeasure hd z _ hconj]
  have hsupp : μ (halfInnerSlice (Convex.toHomeomorphSphere ρ z)) = 1 := by
    rw [Measure.map_apply (Convex.measurable_toHomeomorphSphere ρ)
      (measurableSet_halfInnerSlice _)]
    have hpre : Convex.toHomeomorphSphere ρ ⁻¹' halfInnerSlice (Convex.toHomeomorphSphere ρ z) =
        halfInnerSlice z := by
      ext y
      simp only [Set.mem_preimage, mem_halfInnerSlice_iff, Convex.toHomeomorphSphere_apply,
        ρ.inner_map_map]
    rw [hpre, halfInnerSliceMeasure_halfInnerSlice_eq_one hd z]
  exact halfInnerSliceMeasure_unique hd (Convex.toHomeomorphSphere ρ z) hinv hsupp

/-- Reflection invariance of $\mu_{S(z)}$ under `sliceReflection z` ($y \mapsto z - y$ on $S(z)$).
-/
theorem map_sliceReflection_halfInnerSliceMeasure {d : ℕ} (hd : 2 ≤ d)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (halfInnerSliceMeasure hd z).map (Convex.toHomeomorphSphere (sliceReflection z)) =
      halfInnerSliceMeasure hd z := by
  have hz : Convex.toHomeomorphSphere (sliceReflection z) z = z :=
    Subtype.ext ((mem_sphereStabilizer_iff z).mp (sliceReflection_mem_sphereStabilizer z))
  simpa [hz] using map_toHomeomorphSphere_halfInnerSliceMeasure hd (sliceReflection z) z

/-- **Slice density bound for sum-free spherical sets**: if $A \subseteq \mathbb{S}^{d-1}$ is Borel
measurable and sum-free in $\mathbb{R}^d$, then for every $z \in A$, $\mu_{S(z)}(A) \le 1 / 2$. -/
theorem halfInnerSliceMeasure_real_le_half {d : ℕ} (hd : 2 ≤ d)
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A)
    (hAsf : (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      EuclideanSpace ℝ (Fin d)) '' A).IsSumFree)
    {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hz : z ∈ A) :
    (halfInnerSliceMeasure hd z).real A ≤ 1 / 2 := by
  let μ := halfInnerSliceMeasure hd z
  have : IsProbabilityMeasure μ := isProbabilityMeasure_halfInnerSliceMeasure hd z
  let R := sliceReflection z
  let A' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := A ∩ halfInnerSlice z
  let B' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (Convex.toHomeomorphSphere R ⁻¹' A) ∩ halfInnerSlice z
  have hSm : MeasurableSet (halfInnerSlice z) := measurableSet_halfInnerSlice z
  have hBm : MeasurableSet B' :=
    (hAm.preimage (Convex.measurable_toHomeomorphSphere R)).inter hSm
  have hdisj : Disjoint A' B' := by
    rw [Set.disjoint_left]
    intro y hyA hyB
    have hy_slice : y ∈ halfInnerSlice z := hyA.2
    have hRy_mem : Convex.toHomeomorphSphere R y ∈ A := hyB.1
    have hRy_val : (Convex.toHomeomorphSphere R y : EuclideanSpace ℝ (Fin d)) = z.1 - y.1 :=
      sliceReflection_apply_of_mem_halfInnerSlice hy_slice
    have hy_img : (y : EuclideanSpace ℝ (Fin d)) ∈
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → _) '' A := ⟨y, hyA.1, rfl⟩
    have hzy_img : z.1 - y.1 ∈
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → _) '' A :=
      ⟨Convex.toHomeomorphSphere R y, hRy_mem, hRy_val⟩
    have hz_img : (z : EuclideanSpace ℝ (Fin d)) ∈
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → _) '' A := ⟨z, hz, rfl⟩
    have hsum_mem : y.1 + (z.1 - y.1) ∈
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → _) '' A := by
      simpa [add_sub_cancel] using hz_img
    exact hAsf hy_img hzy_img hsum_mem
  have hcompl_zero : μ (halfInnerSlice z)ᶜ = 0 := by
    rw [measure_compl hSm (measure_ne_top μ _), measure_univ,
      halfInnerSliceMeasure_halfInnerSlice_eq_one hd z, tsub_self]
  have hreal_inter (T : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
      μ.real (T ∩ halfInnerSlice z) = μ.real T := by
    have hdiff : T \ halfInnerSlice z ⊆ (halfInnerSlice z)ᶜ := fun _ hx ↦ hx.2
    have hEq : μ (T ∩ halfInnerSlice z) = μ T := by
      rw [← measure_inter_add_sdiff T hSm, measure_mono_null hdiff hcompl_zero, add_zero]
    simp [measureReal_def, hEq]
  have hB'_real : μ.real B' = μ.real A := by
    rw [hreal_inter (Convex.toHomeomorphSphere R ⁻¹' A),
      ← map_measureReal_apply (Convex.measurable_toHomeomorphSphere R) hAm,
      map_sliceReflection_halfInnerSliceMeasure hd z]
  have hsum_le : μ.real A' + μ.real B' ≤ 1 := by
    rw [← measureReal_union hdisj hBm]
    calc μ.real (A' ∪ B') ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  rw [hreal_inter A, hB'_real] at hsum_le
  linarith

end SphericalSlice

/-! ### Section 2: Slice disintegration and Haar correlation upper bound -/

section SliceDisintegration

private lemma reflection_orth_span_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E} (hw : w ≠ 0) (x : E) :
    (ℝ ∙ w)ᗮ.reflection x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := by
  have hwnorm : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hww : ⟪w, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  let c : ℝ := ⟪w, x⟫ / ‖w‖ ^ 2
  have hmem_orth : x - c • w ∈ (ℝ ∙ w)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hww]
    dsimp only [c]
    field_simp [hwnorm]
    ring
  have hmem_orth2 : c • w ∈ (ℝ ∙ w)ᗮᗮ :=
    Submodule.le_orthogonal_orthogonal (ℝ ∙ w)
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self w))
  have hdecomp : x = (x - c • w) + c • w := by abel
  calc (ℝ ∙ w)ᗮ.reflection x
      = (ℝ ∙ w)ᗮ.reflection ((x - c • w) + c • w) := by rw [← hdecomp]
    _ = (ℝ ∙ w)ᗮ.reflection (x - c • w) + (ℝ ∙ w)ᗮ.reflection (c • w) := map_add _ _ _
    _ = (x - c • w) + -(c • w) := by
        rw [Submodule.reflection_mem_subspace_eq_self hmem_orth,
          Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hmem_orth2]
    _ = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := by
        dsimp only [c]
        rw [show (2 * ⟪w, x⟫ / ‖w‖ ^ 2 : ℝ) = ⟪w, x⟫ / ‖w‖ ^ 2 + ⟪w, x⟫ / ‖w‖ ^ 2 by ring,
          add_smul]
        abel

/-- For every Borel set $A \subseteq \mathbb{S}^{d-1}$, the slice density function
$z \mapsto \mu_{S(z)}(A)$ is Borel measurable on $\mathbb{S}^{d-1}$. -/
theorem measurable_halfInnerSliceMeasure_real {d : ℕ} (hd : 2 ≤ d)
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A) :
    Measurable (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (halfInnerSliceMeasure hd z).real A) := by
  let E := EuclideanSpace ℝ (Fin d)
  let u₀ := stdHalfPairFirst hd
  let v₀ := stdHalfPairSecond hd
  have hv₀ : v₀ ∈ halfInnerSlice u₀ := stdHalfPairSecond_mem_halfInnerSlice hd
  let hG := isClosedOrthogonalSubgroup_sphereStabilizer u₀
  let SA : Set E := ((↑) : Metric.sphere (0 : E) 1 → E) '' A
  have hSAm : MeasurableSet SA :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr hAm
  let Φ : Metric.sphere (0 : E) 1 × sphereStabilizer u₀ → E := fun p ↦
    if p.1 = u₀ then p.2.1 v₀.1
    else p.2.1 v₀.1 -
      (2 * ⟪u₀.1 - p.1.1, p.2.1 v₀.1⟫ / ‖u₀.1 - p.1.1‖ ^ 2) • (u₀.1 - p.1.1)
  have hΦ_meas : Measurable Φ := by
    have hcont1 : Continuous (fun p : Metric.sphere (0 : E) 1 × sphereStabilizer u₀ ↦ p.2.1 v₀.1) :=
      Convex.continuous_linearIsometryEquiv_apply_prod.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)
    have hcont_w : Continuous (fun p : Metric.sphere (0 : E) 1 × sphereStabilizer u₀ ↦
        u₀.1 - p.1.1) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have hmeas_div : Measurable (fun p : Metric.sphere (0 : E) 1 × sphereStabilizer u₀ ↦
        2 * ⟪u₀.1 - p.1.1, p.2.1 v₀.1⟫ / ‖u₀.1 - p.1.1‖ ^ 2) :=
      ((continuous_const.mul (hcont_w.inner hcont1)).measurable).div
        (((hcont_w.norm).pow 2).measurable)
    have hmeas_else : Measurable (fun p : Metric.sphere (0 : E) 1 × sphereStabilizer u₀ ↦
        p.2.1 v₀.1 -
          (2 * ⟪u₀.1 - p.1.1, p.2.1 v₀.1⟫ / ‖u₀.1 - p.1.1‖ ^ 2) • (u₀.1 - p.1.1)) :=
      hcont1.measurable.sub (hmeas_div.smul hcont_w.measurable)
    have hset : MeasurableSet {p : Metric.sphere (0 : E) 1 × sphereStabilizer u₀ | p.1 = u₀} :=
      (isClosed_eq continuous_fst continuous_const).measurableSet
    exact Measurable.ite hset hcont1.measurable hmeas_else
  have hEq : (fun z : Metric.sphere (0 : E) 1 ↦ (halfInnerSliceMeasure hd z).real A) =
      fun z ↦ ∫ g : sphereStabilizer u₀, SA.indicator (1 : E → ℝ) (Φ (z, g)) ∂hG.haarMeasure := by
    funext z
    by_cases hzu : z = u₀
    · subst hzu
      rw [halfInnerSliceMeasure_eq_map_of_mem hd hv₀,
        ← integral_indicator_one hAm,
        integral_map (measurable_stabilizerOrbit u₀ v₀).aemeasurable
          (measurable_one.indicator hAm).aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      have hmem : Convex.toHomeomorphSphere g.1 v₀ ∈ A ↔ g.1 v₀.1 ∈ SA := by
        simp only [SA, Set.mem_image]
        refine ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨w, hw, heq⟩ ↦ ?_⟩
        have hweq : w = Convex.toHomeomorphSphere g.1 v₀ := Subtype.ext heq
        exact hweq ▸ hw
      by_cases hA : Convex.toHomeomorphSphere g.1 v₀ ∈ A
      · dsimp only
        rw [Set.indicator_of_mem hA, Pi.one_apply,
          Set.indicator_of_mem (by simpa [Φ] using hmem.mp hA)]
        rfl
      · dsimp only
        rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem (by simpa [Φ] using mt hmem.mpr hA)]
    · let R := (ℝ ∙ (u₀.1 - z.1))ᗮ.reflection
      have hne : u₀.1 - z.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hzu (Subtype.ext h.symm)
      have hRu : Convex.toHomeomorphSphere R u₀ = z := Subtype.ext <|
        Submodule.reflection_sub ((norm_eq_of_mem_sphere u₀).trans (norm_eq_of_mem_sphere z).symm)
      have hcomp_meas : Measurable (fun g : sphereStabilizer u₀ ↦
          Convex.toHomeomorphSphere R (Convex.toHomeomorphSphere g.1 v₀)) :=
        (Convex.measurable_toHomeomorphSphere R).comp (measurable_stabilizerOrbit u₀ v₀)
      have hmap : halfInnerSliceMeasure hd z =
          hG.haarMeasure.map
            (fun g : sphereStabilizer u₀ ↦
              Convex.toHomeomorphSphere R (Convex.toHomeomorphSphere g.1 v₀)) := by
        rw [← hRu, ← map_toHomeomorphSphere_halfInnerSliceMeasure hd R u₀,
          halfInnerSliceMeasure_eq_map_of_mem hd hv₀,
          Measure.map_map (Convex.measurable_toHomeomorphSphere R)
            (measurable_stabilizerOrbit u₀ v₀)]
        rfl
      rw [hmap, ← integral_indicator_one hAm,
        integral_map hcomp_meas.aemeasurable
          (measurable_one.indicator hAm).aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      have hval : (Convex.toHomeomorphSphere R (Convex.toHomeomorphSphere g.1 v₀) : E) =
          Φ (z, g) := by
        change R (g.1 v₀.1) = _
        simp only [Φ, hzu, ↓reduceIte, R]
        exact reflection_orth_span_apply hne (g.1 v₀.1)
      have hmem : Convex.toHomeomorphSphere R (Convex.toHomeomorphSphere g.1 v₀) ∈ A ↔
          Φ (z, g) ∈ SA := by
        simp only [SA, Set.mem_image, ← hval]
        refine ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨w, hw, heq⟩ ↦ ?_⟩
        have hweq : w = Convex.toHomeomorphSphere R (Convex.toHomeomorphSphere g.1 v₀) :=
          Subtype.ext heq
        exact hweq ▸ hw
      by_cases hA : Convex.toHomeomorphSphere R (Convex.toHomeomorphSphere g.1 v₀) ∈ A
      · dsimp only
        rw [Set.indicator_of_mem hA, Pi.one_apply, Set.indicator_of_mem (hmem.mp hA)]
        rfl
      · dsimp only
        rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem (mt hmem.mpr hA)]
  rw [hEq]
  have hunc : StronglyMeasurable
      (Function.uncurry fun (z : Metric.sphere (0 : E) 1) (g : sphereStabilizer u₀) ↦
        SA.indicator (1 : E → ℝ) (Φ (z, g))) :=
    ((measurable_one.indicator hSAm).comp hΦ_meas).stronglyMeasurable
  exact hunc.integral_prod_right.measurable

/-- **Exact slice disintegration identity**: for `2 ≤ d`, any unit vectors
$u_0, v_0 \in \mathbb{S}^{d-1}$ with $\langle u_0, v_0 \rangle = 1 / 2$, and any Borel set
$A \subseteq \mathbb{S}^{d-1}$,
$$\int_{O(\mathbb{R}^d)} 1_A(\rho u_0) 1_A(\rho v_0)\,d\rho
  = \int_{\mathbb{S}^{d-1}} 1_A(z)\,\mu_{S(z)}(A)\,d\mu_{\mathbb{S}^{d-1}}(z).$$ -/
theorem integral_orthogonalHaarMeasure_indicator_mul_eq_integral_sliceMeasure {d : ℕ} (hd : 2 ≤ d)
    {u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hinner : ⟪(u₀ : EuclideanSpace ℝ (Fin d)), (v₀ : EuclideanSpace ℝ (Fin d))⟫ = 1 / 2)
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A) :
    ∫ ρ, A.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
          (Convex.toHomeomorphSphere ρ u₀) *
        A.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
          (Convex.toHomeomorphSphere ρ v₀)
        ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) =
      ∫ z, A.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) z *
          (halfInnerSliceMeasure hd z).real A
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν := Convex.orthogonalHaarMeasure E
  let hG := isClosedOrthogonalSubgroup_sphereStabilizer u₀
  let f : Metric.sphere (0 : E) 1 → ℝ := A.indicator 1
  have hv₀ : v₀ ∈ halfInnerSlice u₀ := by
    rw [mem_halfInnerSlice_iff, real_inner_comm]; exact hinner
  have hinvG (g : sphereStabilizer u₀) :
      ∫ ρ, f (Convex.toHomeomorphSphere ρ u₀) * f (Convex.toHomeomorphSphere ρ v₀) ∂ν =
        ∫ ρ, f (Convex.toHomeomorphSphere ρ u₀) *
          f (Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀)) ∂ν := by
    have hgu0 : Convex.toHomeomorphSphere g.1 u₀ = u₀ :=
      Subtype.ext ((mem_sphereStabilizer_iff u₀).mp g.2)
    have hmul : (fun ρ : E ≃ₗᵢ[ℝ] E ↦
        f (Convex.toHomeomorphSphere (ρ * g.1) u₀) *
          f (Convex.toHomeomorphSphere (ρ * g.1) v₀)) =
        fun ρ ↦ f (Convex.toHomeomorphSphere ρ u₀) *
          f (Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀)) :=
      funext fun ρ ↦ by simp [hgu0]
    rw [← hmul]
    exact (integral_mul_right_eq_self (μ := ν)
      (fun ρ ↦ f (Convex.toHomeomorphSphere ρ u₀) * f (Convex.toHomeomorphSphere ρ v₀)) g.1).symm
  have havg : ∫ ρ, f (Convex.toHomeomorphSphere ρ u₀) * f (Convex.toHomeomorphSphere ρ v₀) ∂ν =
      ∫ g : sphereStabilizer u₀, (∫ ρ, f (Convex.toHomeomorphSphere ρ u₀) *
        f (Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀)) ∂ν) ∂hG.haarMeasure := by
    simp_rw [← hinvG, integral_const, probReal_univ, one_smul]
  have hf_meas : Measurable f := measurable_one.indicator hAm
  have hprod_meas : Measurable (fun p : sphereStabilizer u₀ × (E ≃ₗᵢ[ℝ] E) ↦
      f (Convex.toHomeomorphSphere p.2 u₀) *
        f (Convex.toHomeomorphSphere p.2 (Convex.toHomeomorphSphere p.1.1 v₀))) := by
    have hm1 : Measurable (fun p : sphereStabilizer u₀ × (E ≃ₗᵢ[ℝ] E) ↦
        Convex.toHomeomorphSphere p.2 u₀) :=
      (Convex.continuous_toHomeomorphSphere_prod.comp
        (continuous_snd.prodMk continuous_const)).measurable
    have hm2 : Measurable (fun p : sphereStabilizer u₀ × (E ≃ₗᵢ[ℝ] E) ↦
        Convex.toHomeomorphSphere p.2 (Convex.toHomeomorphSphere p.1.1 v₀)) :=
      (Convex.continuous_toHomeomorphSphere_prod.comp
        (continuous_snd.prodMk (Convex.continuous_toHomeomorphSphere_prod.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)))).measurable
    exact (hf_meas.comp hm1).mul (hf_meas.comp hm2)
  have hint_prod : Integrable (Function.uncurry fun (g : sphereStabilizer u₀) (ρ : E ≃ₗᵢ[ℝ] E) ↦
      f (Convex.toHomeomorphSphere ρ u₀) *
        f (Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀)))
      (hG.haarMeasure.prod ν) := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hle1 : ∀ w, |f w| ≤ 1 := fun w ↦ by
      by_cases hw : w ∈ A <;> simp [f, hw]
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (f (Convex.toHomeomorphSphere p.2 u₀)),
      abs_nonneg (f (Convex.toHomeomorphSphere p.2 (Convex.toHomeomorphSphere p.1.1 v₀))),
      hle1 (Convex.toHomeomorphSphere p.2 u₀),
      hle1 (Convex.toHomeomorphSphere p.2 (Convex.toHomeomorphSphere p.1.1 v₀))]
  rw [havg, integral_integral_swap hint_prod]
  have hinner_eq (ρ : E ≃ₗᵢ[ℝ] E) :
      ∫ g : sphereStabilizer u₀, f (Convex.toHomeomorphSphere ρ u₀) *
          f (Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀)) ∂hG.haarMeasure =
        f (Convex.toHomeomorphSphere ρ u₀) *
          (halfInnerSliceMeasure hd (Convex.toHomeomorphSphere ρ u₀)).real A := by
    rw [integral_const_mul]
    congr 1
    have hcomp_meas : Measurable (fun g : sphereStabilizer u₀ ↦
        Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀)) :=
      (Convex.measurable_toHomeomorphSphere ρ).comp (measurable_stabilizerOrbit u₀ v₀)
    have hmap : halfInnerSliceMeasure hd (Convex.toHomeomorphSphere ρ u₀) =
        hG.haarMeasure.map
          (fun g : sphereStabilizer u₀ ↦
            Convex.toHomeomorphSphere ρ (Convex.toHomeomorphSphere g.1 v₀)) := by
      rw [← map_toHomeomorphSphere_halfInnerSliceMeasure hd ρ u₀,
        halfInnerSliceMeasure_eq_map_of_mem hd hv₀,
        Measure.map_map (Convex.measurable_toHomeomorphSphere ρ)
          (measurable_stabilizerOrbit u₀ v₀)]
      rfl
    rw [hmap, ← integral_indicator_one hAm,
      integral_map hcomp_meas.aemeasurable hf_meas.aestronglyMeasurable]
  simp_rw [hinner_eq]
  have hev_meas : Measurable (fun ρ : E ≃ₗᵢ[ℝ] E ↦ Convex.toHomeomorphSphere ρ u₀) :=
    (Convex.continuous_toHomeomorphSphere_prod.comp
      (continuous_id.prodMk continuous_const)).measurable
  have hpsi_meas : Measurable (fun z : Metric.sphere (0 : E) 1 ↦
      f z * (halfInnerSliceMeasure hd z).real A) :=
    hf_meas.mul (measurable_halfInnerSliceMeasure_real hd hAm)
  rw [← map_toHomeomorphSphere_orthogonalHaarMeasure (by omega : 1 ≤ d) u₀,
    integral_map hev_meas.aemeasurable hpsi_meas.aestronglyMeasurable]

/-- **Upper bound on the Haar correlation integral**: for `2 ≤ d`, any unit vectors
$u_0, v_0 \in \mathbb{S}^{d-1}$ with $\langle u_0, v_0 \rangle = 1 / 2$, and any measurable
sum-free $A \subseteq \mathbb{S}^{d-1}$,
$$\int_{O(\mathbb{R}^d)} 1_A(\rho u_0) 1_A(\rho v_0)\,d\rho
  \le \frac{1}{2}\,\mu_{\mathbb{S}^{d-1}}(A).$$ -/
theorem integral_orthogonalHaarMeasure_indicator_mul_le {d : ℕ} (hd : 2 ≤ d)
    {u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hinner : ⟪(u₀ : EuclideanSpace ℝ (Fin d)), (v₀ : EuclideanSpace ℝ (Fin d))⟫ = 1 / 2)
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A)
    (hAsf : (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      EuclideanSpace ℝ (Fin d)) '' A).IsSumFree) :
    ∫ ρ, A.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
          (Convex.toHomeomorphSphere ρ u₀) *
        A.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
          (Convex.toHomeomorphSphere ρ v₀)
        ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) ≤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A / 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let f : Metric.sphere (0 : E) 1 → ℝ := A.indicator 1
  rw [integral_orthogonalHaarMeasure_indicator_mul_eq_integral_sliceMeasure hd hinner hAm]
  have hf_meas : Measurable f := measurable_one.indicator hAm
  have hint₁ : Integrable (fun z : Metric.sphere (0 : E) 1 ↦
      f z * (halfInnerSliceMeasure hd z).real A) μ := by
    refine Integrable.of_bound
      (hf_meas.mul (measurable_halfInnerSliceMeasure_real hd hAm)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have : IsProbabilityMeasure (halfInnerSliceMeasure hd z) :=
      isProbabilityMeasure_halfInnerSliceMeasure hd z
    have hle1 : (halfInnerSliceMeasure hd z).real A ≤ 1 := by
      calc (halfInnerSliceMeasure hd z).real A ≤ (halfInnerSliceMeasure hd z).real Set.univ :=
            measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    by_cases hz : z ∈ A
    · simp only [f, Set.indicator_of_mem hz, Pi.one_apply, one_mul, Real.norm_eq_abs,
        abs_of_nonneg measureReal_nonneg]
      exact hle1
    · simp [f, hz]
  have hint₂ : Integrable (fun z : Metric.sphere (0 : E) 1 ↦ f z * (1 / 2 : ℝ)) μ :=
    (Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ A <;> simp [f, hz])).mul_const (1 / 2 : ℝ)
  have hmono : ∫ z, f z * (halfInnerSliceMeasure hd z).real A ∂μ ≤
      ∫ z, f z * (1 / 2 : ℝ) ∂μ := by
    refine integral_mono hint₁ hint₂ fun z ↦ ?_
    by_cases hz : z ∈ A
    · simp only [f, Set.indicator_of_mem hz, Pi.one_apply, one_mul]
      exact halfInnerSliceMeasure_real_le_half hd hAm hAsf hz
    · simp [f, hz]
  rw [integral_mul_const, integral_indicator_one hAm, mul_one_div] at hmono
  exact hmono

end SliceDisintegration

/-! ### Section 3: Spherical harmonic lower bound and Proposition 1.3 -/

section FourierProp

/-- The indicator function `1_A` of a Borel set $A \subseteq \mathbb{S}^{d-1}$ lies in
$L^2(\mu_{\mathbb{S}^{d-1}})$. -/
theorem memLp_indicator_one_uniformSphere {d : ℕ}
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A) :
    MemLp (A.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)) 2
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  refine MemLp.of_bound (measurable_one.indicator hAm).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ A <;> simp [hu]

private lemma norm_sq_toLp_indicator_one_uniformSphere {d : ℕ}
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A) :
    ‖(memLp_indicator_one_uniformSphere hAm).toLp
        (A.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ))‖ ^ 2 =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let f : Metric.sphere (0 : E) 1 → ℝ := A.indicator 1
  have hf := memLp_indicator_one_uniformSphere hAm
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun u ↦ ⟪(hf.toLp f : _ → ℝ) u, (hf.toLp f : _ → ℝ) u⟫) =ᵐ[μ] f := by
    filter_upwards [hf.coeFn_toLp] with u hu
    rw [hu, RCLike.inner_apply, conj_trivial]
    by_cases hA : u ∈ A <;> simp [f, hA]
  rw [integral_congr_ae hae, integral_indicator_one hAm]

/-- **Spherical harmonic expansion for indicator functions**: for `2 ≤ d`, any unit vectors
$u_0, v_0 \in \mathbb{S}^{d-1}$ with $\langle u_0, v_0 \rangle = 1 / 2$, and any Borel set
$A \subseteq \mathbb{S}^{d-1}$ with indicator $f = 1_A$ and $\alpha = \mu_{\mathbb{S}^{d-1}}(A)$,
$$\int_{O(\mathbb{R}^d)} f(\rho u_0) f(\rho v_0)\,d\rho
  = \alpha^2 + \sum_{k = 0}^\infty P_{d, k + 1}(1 / 2)\,\|f^{=k+1}\|_2^2.$$ -/
theorem integral_orthogonalHaarMeasure_indicator_mul_eq_sq_add_tsum {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hinner : ⟪(u₀ : EuclideanSpace ℝ (Fin d)), (v₀ : EuclideanSpace ℝ (Fin d))⟫ = 1 / 2)
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A) :
    ∫ ρ, A.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
          (Convex.toHomeomorphSphere ρ u₀) *
        A.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
          (Convex.toHomeomorphSphere ρ v₀)
        ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ^ 2 +
        ∑' k : ℕ,
          (Polynomial.sphericalGegenbauerPoly ℝ d (k + 1)).eval (1 / 2) *
            sphericalHarmonicProjNormSq d
              ((memLp_indicator_one_uniformSphere hAm).toLp (A.indicator 1)) (k + 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let f : Metric.sphere (0 : E) 1 → ℝ := A.indicator 1
  have hf := memLp_indicator_one_uniformSphere hAm
  rw [integral_orthogonalHaarMeasure_mul_eq_tsum hd u₀ v₀ hf, hinner]
  have hsum := summable_sphericalGegenbauerPoly_mul_sphericalHarmonicProjNormSq hd (hf.toLp f)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  rw [hsum.tsum_eq_zero_add]
  have hP0 : (Polynomial.sphericalGegenbauerPoly ℝ d 0).eval (1 / 2) = 1 := by simp
  have hf0 : sphericalHarmonicProjNormSq d (hf.toLp f) 0 = (μ.real A) ^ 2 := by
    rw [sphericalHarmonicProjNormSq_zero_eq_sq_integral,
      integral_congr_ae hf.coeFn_toLp, integral_indicator_one hAm]
  rw [hP0, one_mul, hf0]

/-- **Spherical harmonic lower bound**: if $P_{d, i}(1 / 2) \ge -\exp(-cd)$ for all $i > 0$,
then for every Borel set $A \subseteq \mathbb{S}^{d-1}$ with $\alpha = \mu_{\mathbb{S}^{d-1}}(A)$
and every pair $u_0, v_0 \in \mathbb{S}^{d-1}$ with $\langle u_0, v_0 \rangle = 1 / 2$,
$$\alpha^2 - \exp(-cd)\,\alpha \le \int_{O(\mathbb{R}^d)} 1_A(\rho u_0) 1_A(\rho v_0)\,d\rho.$$ -/
theorem sq_sub_exp_mul_le_integral_orthogonalHaarMeasure_indicator_mul {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) {c : ℝ}
    (hGeg : ∀ i : ℕ, 0 < i →
      -Real.exp (-c * (d : ℝ)) ≤ (sphericalGegenbauerPoly ℝ d i).eval (1 / 2))
    {u₀ v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hinner : ⟪(u₀ : EuclideanSpace ℝ (Fin d)), (v₀ : EuclideanSpace ℝ (Fin d))⟫ = 1 / 2)
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ^ 2 -
        Real.exp (-c * (d : ℝ)) *
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤
      ∫ ρ, A.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
            (Convex.toHomeomorphSphere ρ u₀) *
          A.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
            (Convex.toHomeomorphSphere ρ v₀)
          ∂Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let f : Metric.sphere (0 : E) 1 → ℝ := A.indicator 1
  have hf := memLp_indicator_one_uniformSphere hAm
  let F := hf.toLp f
  rw [integral_orthogonalHaarMeasure_indicator_mul_eq_sq_add_tsum hd hinner hAm]
  have hsum_proj : Summable (fun k : ℕ ↦ sphericalHarmonicProjNormSq d F (k + 1)) :=
    (summable_sphericalHarmonicProjNormSq F).comp_injective Nat.succ_injective
  have hsum_P : Summable (fun k : ℕ ↦
      (sphericalGegenbauerPoly ℝ d (k + 1)).eval (1 / 2) *
        sphericalHarmonicProjNormSq d F (k + 1)) :=
    (summable_sphericalGegenbauerPoly_mul_sphericalHarmonicProjNormSq hd F
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)).comp_injective Nat.succ_injective
  have htail_le : -Real.exp (-c * (d : ℝ)) * ∑' k : ℕ, sphericalHarmonicProjNormSq d F (k + 1) ≤
      ∑' k : ℕ, (sphericalGegenbauerPoly ℝ d (k + 1)).eval (1 / 2) *
        sphericalHarmonicProjNormSq d F (k + 1) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum_proj.mul_left _) hsum_P
    exact mul_le_mul_of_nonneg_right (hGeg (k + 1) (Nat.succ_pos k))
      (sphericalHarmonicProjNormSq_nonneg F (k + 1))
  have hparseval : ∑' k : ℕ, sphericalHarmonicProjNormSq d F (k + 1) ≤ μ.real A := by
    have hpar := tsum_sphericalHarmonicProjNormSq_eq_norm_sq F
    rw [(summable_sphericalHarmonicProjNormSq F).tsum_eq_zero_add,
      norm_sq_toLp_indicator_one_uniformSphere hAm] at hpar
    linarith [sphericalHarmonicProjNormSq_nonneg F 0]
  have hexp_pos : 0 < Real.exp (-c * (d : ℝ)) := Real.exp_pos _
  nlinarith

/-- Pointwise spherical sum-free bound: whenever `2 ≤ d` and `P_{d, i}(1/2) ≥ -exp (-c * d)` for
all `i > 0`, every Borel sum-free subset $A \subseteq \mathbb{S}^{d-1}$ has uniform sphere measure
at most $1 / 2 + \exp(-c d)$. -/
theorem uniformSphereMeasure_real_le_half_add_exp {d : ℕ} (hd : 2 ≤ d) {c : ℝ}
    (hGeg : ∀ i : ℕ, 0 < i →
      -Real.exp (-c * (d : ℝ)) ≤ (sphericalGegenbauerPoly ℝ d i).eval (1 / 2))
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hAm : MeasurableSet A)
    (hAsf : (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      EuclideanSpace ℝ (Fin d)) '' A).IsSumFree) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤
      1 / 2 + Real.exp (-c * (d : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  let u₀ := stdHalfPairFirst hd
  let v₀ := stdHalfPairSecond hd
  have hinner := inner_stdHalfPair hd
  have hlb := sq_sub_exp_mul_le_integral_orthogonalHaarMeasure_indicator_mul hd hGeg hinner hAm
  have hub := integral_orthogonalHaarMeasure_indicator_mul_le hd hinner hAm hAsf
  set α := (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A
  have hα_nonneg : 0 ≤ α := measureReal_nonneg
  rcases hα_nonneg.eq_or_lt with h0 | hpos
  · linarith [Real.exp_pos (-c * (d : ℝ))]
  · nlinarith

/-- Explicit exponential upper bound on the spherical sum-free density $\sigma(\mathbb{S}^{d-1})$:
for every $d \ge 200$, $\sigma(\mathbb{S}^{d-1}) \le \frac{1}{2} + \exp(-d / 100)$. -/
theorem sphereSumFreeDensity_le_half_add_exp {d : ℕ} (hd : 200 ≤ d) :
    sphereSumFreeDensity d ≤ 1 / 2 + Real.exp (-(1 / 100 : ℝ) * (d : ℝ)) := by
  rw [sphereSumFreeDensity_le_iff_sphere (by positivity)]
  intro A hAm hAsf
  exact uniformSphereMeasure_real_le_half_add_exp (by omega)
    (fun _ hi ↦ sphericalGegenbauerPoly_eval_half_ge_neg_exp hd hi) hAm hAsf

/-- Exponential upper bound on the spherical sum-free density $\sigma(\mathbb{S}^{d-1})$: there
exist absolute constants $c > 0$ and $d_0 \ge 1$ such that
$\sigma(\mathbb{S}^{d-1}) \le 1 / 2 + \exp(-cd)$ for all $d \ge d_0$. -/
theorem exists_pos_sphereSumFreeDensity_le :
    ∃ c > 0, ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      sphereSumFreeDensity d ≤ 1 / 2 + Real.exp (-c * (d : ℝ)) :=
  ⟨1 / 100, by norm_num, 200, by omega,
    fun _ hd ↦ sphereSumFreeDensity_le_half_add_exp hd⟩

/-- Explicit exponential upper bound on the open Euclidean unit ball sum-free density: for every
$d \ge 200$, $\sigma(\mathbb{B}^d(0, 1)) \le \frac{1}{2} + \exp(-d / 100)$. -/
theorem regionSumFreeDensity_ball_le_half_add_exp {d : ℕ} (hd : 200 ≤ d) :
    regionSumFreeDensity d (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      1 / 2 + Real.exp (-(1 / 100 : ℝ) * (d : ℝ)) :=
  (regionSumFreeDensity_ball_le_sphereSumFreeDensity (by omega)).trans
    (sphereSumFreeDensity_le_half_add_exp hd)

/-- Explicit exponential upper bound on the closed Euclidean unit ball sum-free density: for every
$d \ge 200$, $\sigma(\overline{\mathbb{B}}^d(0, 1)) \le \frac{1}{2} + \exp(-d / 100)$. -/
theorem regionSumFreeDensity_closedBall_le_half_add_exp {d : ℕ} (hd : 200 ≤ d) :
    regionSumFreeDensity d (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      1 / 2 + Real.exp (-(1 / 100 : ℝ) * (d : ℝ)) :=
  regionSumFreeDensity_ball_eq_closedBall (d := d) (by omega) ▸
    regionSumFreeDensity_ball_le_half_add_exp hd

/-- Exponential upper bound on the sum-free density of the open centered Euclidean unit ball:
there exist absolute constants $c > 0$ and $d_0 \in \mathbb{N}$ such that
$\sigma(\mathbb{B}^d(0, 1)) \le \frac{1}{2} + \exp(-cd)$ holds for all $d \ge d_0$. -/
theorem exists_pos_regionSumFreeDensity_ball_le :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      regionSumFreeDensity d (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        1 / 2 + Real.exp (-c * (d : ℝ)) :=
  ⟨1 / 100, by norm_num, 200, fun _ hd ↦ regionSumFreeDensity_ball_le_half_add_exp hd⟩

/-- Exponential upper bound on the sum-free density of the closed centered Euclidean unit ball:
there exist absolute constants $c > 0$ and $d_0 \in \mathbb{N}$ such that
$\sigma(\overline{\mathbb{B}}^d(0, 1)) \le \frac{1}{2} + \exp(-cd)$ holds for all $d \ge d_0$. -/
theorem exists_pos_regionSumFreeDensity_closedBall_le :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      regionSumFreeDensity d (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        1 / 2 + Real.exp (-c * (d : ℝ)) :=
  ⟨1 / 100, by norm_num, 200, fun _ hd ↦ regionSumFreeDensity_closedBall_le_half_add_exp hd⟩

end FourierProp

end Papers.arxiv_2607_07991
