module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_10483.DiscreteLtNegOne
public import Papers.arxiv_2603_10483.DiscreteGtNegOne

/-!
# Counterexamples Showing `(A4)` / `(B4)` Do Not Imply Discrete Existence at Fixed `r₀`

For `Theorem 6.1` and `Theorem 6.2` of Feida Jiang and
Haokun Sui, *Near Field Refraction Problem With Loss of Energy in Negative Refractive Index
Material*, `arXiv:2603.10483v1`, assumptions `(A4)` and `(B4)` bound only the incident-to-target
inner product $\langle x, P_j / \|P_j\| \rangle$, whereas the Fresnel reflection upper bound
$C_\varepsilon$ in `Proposition 4.1` is evaluated along the refracted ray direction
$m(x) = (P_j - \rho(x) x) / \|P_j - \rho(x) x\|$.

This module proves that at a fixed cone radius $r_0$ (as required by the prescribed initial
oval parameter $b_1$), `(A4)` and `(B4)` together with `(A5)` / `(B5)` at the same $\varepsilon$
do **not** suffice for discrete weak-solution existence:

* `Papers.arxiv_2603_10483.counterexample_thm6_1_A4_insufficient`: concrete $\mathbb{R}^2$
  counterexample satisfying `(A0-1)`, `(A0-2)`, `(A1)`, `(A2)`, `(A4)`, `(A5)`, and the repaired
  $b_1$ interval for `Theorem 6.1`, for which no discrete weak solution
  `discreteRefractorProfileLtNegOne κ P b` with `b 0 = b₁` exists.
* `Papers.arxiv_2603_10483.counterexample_thm6_2_B4_insufficient`: concrete $\mathbb{R}^2$
  counterexample satisfying `(B0-1)`, `(B0-2)`, `(B1)`, `(B2)`, `(B4)`, `(B5)`, and the $b_1$
  interval for `Theorem 6.2`, for which no discrete weak solution
  `discreteRefractorProfileGtNegOne κ P b` with `b 0 = b₁` exists.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Upper-semicircle band domain, refracted-ray drop, and Fresnel strictness -/

private def bandE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private def bandE1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private def bandP : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun j ↦ if j = 0 then bandE0 else (2 : ℝ) • bandE0

private def bandD : Set (EuclideanSpace ℝ (Fin 2)) := {bandP 0, bandP 1}

private def bandOmega (t₀ η : ℝ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  {x | t₀ < x.1 0 ∧ x.1 0 < t₀ + η ∧ 0 < x.1 1}

private lemma band_norms :
    ‖bandE0‖ = 1 ∧ ‖bandP 0‖ = 1 ∧ ‖bandP 1‖ = 2 ∧
      ‖bandP 0‖⁻¹ • bandP 0 = bandE0 ∧ ‖bandP 1‖⁻¹ • bandP 1 = bandE0 := by
  have he₀ : ‖bandE0‖ = 1 := by simp [bandE0]
  have h0 : ‖bandP 0‖ = 1 := by simp [bandP, he₀]
  have h1 : ‖bandP 1‖ = 2 := by simp [bandP, norm_smul, he₀]
  have hu0 : ‖bandP 0‖⁻¹ • bandP 0 = bandE0 := by
    change ‖bandE0‖⁻¹ • bandE0 = bandE0; rw [he₀, inv_one, one_smul]
  have hu1 : ‖bandP 1‖⁻¹ • bandP 1 = bandE0 := by
    have hinv : ‖bandP 1‖⁻¹ = (2 : ℝ)⁻¹ := by rw [h1]
    have hP1_eq : bandP 1 = (2 : ℝ) • bandE0 := rfl
    rw [hinv, hP1_eq, smul_smul]; norm_num
  exact ⟨he₀, h0, h1, hu0, hu1⟩

private lemma band_domain_props {t₀ η r₀ : ℝ} (ht₀_pos : 0 < t₀) (hη_pos : 0 < η)
    (htη_ub : t₀ + η ≤ 4 / 5) (_hr₀_pos : 0 < r₀) :
    let P : Fin 2 → EuclideanSpace ℝ (Fin 2) := bandP
    let D : Set (EuclideanSpace ℝ (Fin 2)) := bandD
    let Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := bandOmega t₀ η
    let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
    IsOpen Ω ∧
      Ω.Nonempty ∧
      μ_sph (frontier Ω) = 0 ∧
      0 < μ_sph.real (closure Ω) ∧
      μ_sph (closure Ω) ≠ ⊤ ∧
      (∀ x ∈ closure Ω, t₀ ≤ x.1 0 ∧ x.1 0 ≤ t₀ + η ∧ 1 / 2 < x.1 1) ∧
      IsCompact D ∧
      IsClosed D ∧
      D.Nonempty ∧
      (∀ Q ∈ closure D, Q ≠ 0) ∧
      Function.Injective P ∧
      (∀ j, P j ∈ closure D) ∧
      sInf (norm '' closure D) = 1 ∧
      sSup (norm '' closure D) = 2 ∧
      infDist 0 (closure D) = 1 ∧
      IsRayTargetUnique Ω D r₀ := by
  intro P D Ω μ_sph
  let e₀ : EuclideanSpace ℝ (Fin 2) := bandE0
  let e₁ : EuclideanSpace ℝ (Fin 2) := bandE1
  obtain ⟨he₀_norm, hP0_norm, hP1_norm, -, -⟩ := band_norms
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    dsimp [e₀] at h0; rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hP0_eq : P 0 = e₀ := rfl
  have hP1_eq : P 1 = (2 : ℝ) • e₀ := rfl
  have hc0 : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ x.1 0) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_subtype_val
  have hc1 : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ x.1 1) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_subtype_val
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const hc0).inter
      ((isOpen_lt hc0 continuous_const).inter (isOpen_lt continuous_const hc1))
  let u₀ : ℝ := t₀ + η / 2
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; linarith
  have hu₀_lt : u₀ < 4 / 5 := by dsimp [u₀]; linarith
  have hy₀_sq_pos : 0 < 1 - u₀ ^ 2 := by nlinarith
  let y₀ : ℝ := Real.sqrt (1 - u₀ ^ 2)
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr hy₀_sq_pos
  let x₀_vec : EuclideanSpace ℝ (Fin 2) := u₀ • e₀ + y₀ • e₁
  have hx₀0 : x₀_vec 0 = u₀ := by simp [x₀_vec, e₀, e₁, bandE0, bandE1]
  have hx₀1 : x₀_vec 1 = y₀ := by simp [x₀_vec, e₀, e₁, bandE0, bandE1]
  have hx₀_sphere : x₀_vec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖x₀_vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx₀0, hx₀1,
        Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
      dsimp [y₀]; rw [Real.sq_sqrt hy₀_sq_pos.le]; ring
    nlinarith [norm_nonneg x₀_vec]
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨x₀_vec, hx₀_sphere⟩
  have hx₀_mem : x₀ ∈ Ω := by
    refine ⟨?_, ?_, ?_⟩
    · change t₀ < x₀_vec 0; rw [hx₀0]; dsimp [u₀]; linarith
    · change x₀_vec 0 < t₀ + η; rw [hx₀0]; dsimp [u₀]; linarith
    · change 0 < x₀_vec 1; rw [hx₀1]; exact hy₀_pos
  have hcl_sub : closure Ω ⊆ {x | t₀ ≤ x.1 0 ∧ x.1 0 ≤ t₀ + η ∧ 0 ≤ x.1 1} :=
    closure_minimal (fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩)
      ((isClosed_le continuous_const hc0).inter
        ((isClosed_le hc0 continuous_const).inter (isClosed_le continuous_const hc1)))
  have hcl_bounds : ∀ x ∈ closure Ω, t₀ ≤ x.1 0 ∧ x.1 0 ≤ t₀ + η ∧ 1 / 2 < x.1 1 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hcl_sub hx
    have hnorm_sq : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
      have hsq : ‖x.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, sq_abs] at hsq
    have hx1_gt : 1 / 2 < x.1 1 := by
      have hsq1 : (1 / 2 : ℝ) ^ 2 < x.1 1 ^ 2 := by nlinarith
      nlinarith
    exact ⟨h1, h2, hx1_gt⟩
  have hfront_zero : μ_sph (frontier Ω) = 0 := by
    have hsub : frontier Ω ⊆
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | ⟪x.1, e₀⟫_ℝ = t₀} ∪
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | ⟪x.1, e₀⟫_ℝ = t₀ + η} := by
      intro x ⟨hx_cl, hx_nint⟩
      rw [hΩ_open.interior_eq] at hx_nint
      obtain ⟨h1, h2, h3⟩ := hcl_bounds x hx_cl
      have heq0 : ⟪x.1, e₀⟫_ℝ = x.1 0 := by simp [PiLp.inner_apply, e₀, bandE0]
      rcases eq_or_lt_of_le h1 with hlt1 | hlt1
      · exact Or.inl (heq0.trans hlt1.symm)
      · rcases eq_or_lt_of_le h2 with hlt2 | hlt2
        · exact Or.inr (heq0.trans hlt2)
        · exact absurd ⟨hlt1, hlt2, by linarith⟩ hx_nint
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · exact toSphere_hyperplane_eq_zero (by decide) he₀_ne t₀
    · exact toSphere_hyperplane_eq_zero (by decide) he₀_ne (t₀ + η)
  have hμ_pos_lt : 0 < μ_sph (closure Ω) :=
    (toSphere_pos_of_isOpen_nonempty (by decide) hΩ_open ⟨x₀, hx₀_mem⟩).trans_le
      (measure_mono subset_closure)
  have hμ_ne_top : μ_sph (closure Ω) ≠ ⊤ := measure_ne_top μ_sph (closure Ω)
  have hμ_real_pos : 0 < μ_sph.real (closure Ω) :=
    ENNReal.toReal_pos hμ_pos_lt.ne' hμ_ne_top
  have hD_fin : D.Finite := by simp [D, bandD]
  have hD_comp : IsCompact D := hD_fin.isCompact
  have hD_closed : IsClosed D := hD_fin.isClosed
  have hD_ne : D.Nonempty := ⟨P 0, by simp [D, bandD, P]⟩
  have hD_nz : ∀ Q ∈ closure D, Q ≠ 0 := by
    rw [hD_closed.closure_eq]
    rintro Q (rfl | rfl) h0
    · rw [h0, norm_zero] at hP0_norm; norm_num at hP0_norm
    · rw [h0, norm_zero] at hP1_norm; norm_num at hP1_norm
  have hP_inj : Function.Injective P := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp [P, bandP, bandE0] at h0
    · simp [P, bandP, bandE0] at h0
    · rfl
  have hP_mem : ∀ j, P j ∈ closure D := fun j ↦ by
    rw [hD_closed.closure_eq]; fin_cases j <;> simp [D, bandD, P]
  have himg : norm '' closure D = {1, 2} := by
    rw [hD_closed.closure_eq]
    ext r; simp only [D, bandD, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q, rfl | rfl, rfl⟩ <;> [exact Or.inl hP0_norm; exact Or.inr hP1_norm]
    · rintro (rfl | rfl)
      · exact ⟨P 0, Or.inl rfl, hP0_norm⟩
      · exact ⟨P 1, Or.inr rfl, hP1_norm⟩
  have hsInf_eq : sInf (norm '' closure D) = 1 := by
    rw [himg, csInf_pair, min_eq_left (by norm_num)]
  have hsSup_eq : sSup (norm '' closure D) = 2 := by
    rw [himg, csSup_pair, max_eq_right (by norm_num)]
  have hinfDist_eq : infDist 0 (closure D) = 1 := by
    have hsub : (norm '' closure D).Nonempty := ⟨1, by rw [himg]; simp⟩
    have hbdd : BddBelow (norm '' closure D) := ⟨1, by rw [himg]; rintro y (rfl | rfl) <;> norm_num⟩
    have hcl_eq : closure D = D := hD_closed.closure_eq
    have hid : infDist 0 (closure D) = sInf (norm '' closure D) := by
      refine le_antisymm ?_ ?_
      · refine le_csInf hsub ?_
        rintro _ ⟨Q, hQ, rfl⟩
        simpa [dist_zero_left] using
          Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin 2))) hQ
      · obtain ⟨Q, hQ, hQd⟩ := hD_comp.exists_infDist_eq_dist hD_ne 0
        have hQd' : infDist 0 (closure D) = dist 0 Q := by rw [hcl_eq, hQd]
        rw [hQd', dist_zero_left Q]
        exact csInf_le hbdd ⟨Q, hcl_eq.symm ▸ hQ, rfl⟩
    rw [hid, hsInf_eq]
  have huniq : IsRayTargetUnique Ω D r₀ := by
    rw [isRayTargetUnique_def, hD_closed.closure_eq]
    intro z hz m _ w₁ hw₁ w₂ hw₂
    rcases mem_truncatedCone_iff.mp hz with ⟨x, hx, t, ht_pos, -, rfl⟩
    rcases hw₁ with ⟨hw₁D, t₁, -, rfl⟩
    rcases hw₂ with ⟨hw₂D, t₂, -, rfl⟩
    have hP_coord1 : ∀ Q ∈ D, Q 1 = 0 := by
      rintro Q (rfl | rfl) <;> simp [D, bandD, bandP, bandE0] at *
    have hw1_1 : t * x.1 1 + t₁ * m 1 = 0 := by
      simpa using hP_coord1 _ hw₁D
    have hw2_1 : t * x.1 1 + t₂ * m 1 = 0 := by
      simpa using hP_coord1 _ hw₂D
    have hx1_pos : 0 < x.1 1 := by linarith [(hcl_bounds x hx).2.2]
    have hm1_ne : m 1 ≠ 0 := by
      intro hm0
      rw [hm0, mul_zero, add_zero] at hw1_1
      exact (mul_pos ht_pos hx1_pos).ne' hw1_1
    have ht12 : t₁ = t₂ := by
      have hsub : (t₁ - t₂) * m 1 = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hm1_ne)
    rw [ht12]
  exact ⟨hΩ_open, ⟨x₀, hx₀_mem⟩, hfront_zero, hμ_real_pos, hμ_ne_top, hcl_bounds,
    hD_comp, hD_closed, hD_ne, hD_nz, hP_inj, hP_mem, hsInf_eq, hsSup_eq, hinfDist_eq, huniq⟩

private lemma refracted_ray_inner_lt_of_band {t₀ η C_ρ r c : ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (ht₀_lb : 1 / 2 ≤ t₀) (ht₀_ub : t₀ ≤ 3 / 4) (hη_nonneg : 0 ≤ η)
    (hC_pos : 0 < C_ρ) (hr_lb : C_ρ ≤ r) (hr_ub : r ≤ 1 / 30)
    (hc_lb : 1 ≤ c) (hc_ub : c ≤ 2)
    (hx_lb : t₀ ≤ x.1 0) (hx_ub : x.1 0 ≤ t₀ + η)
    (hη_small : 8 * η + 4 * η ^ 2 < C_ρ * (7 / 16) * (29 / 30)) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := bandE0
    let Q : EuclideanSpace ℝ (Fin 2) := c • e₀
    ⟪x.1, ‖Q - r • x.1‖⁻¹ • (Q - r • x.1)⟫_ℝ < t₀ := by
  intro e₀ Q
  let u : ℝ := x.1 0
  have hx_norm : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
  have he₀_norm : ‖e₀‖ = 1 := band_norms.1
  have hQ_norm : ‖Q‖ = c := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith only [hc_lb]), he₀_norm, mul_one]
  have hinner_Qe : ⟪x.1, e₀⟫_ℝ = u := by simp [PiLp.inner_apply, e₀, bandE0, u]
  have hinner_Qx : ⟪x.1, Q⟫_ℝ = c * u := by
    rw [inner_smul_right, hinner_Qe, mul_comm]
  have hnorm_sq : ‖Q - r • x.1‖ ^ 2 = c ^ 2 - 2 * c * r * u + r ^ 2 := by
    rw [norm_sub_sq_real, hQ_norm, norm_smul,
      Real.norm_of_nonneg (by linarith only [hC_pos, hr_lb]),
      hx_norm, mul_one, inner_smul_right, real_inner_comm, hinner_Qx]
    ring
  have hnorm_sub_pos : 0 < ‖Q - r • x.1‖ := by
    have hpos : 0 < c - r := by linarith only [hc_lb, hr_ub]
    calc 0 < c - r := hpos
      _ = ‖Q‖ - ‖r • x.1‖ := by
          rw [hQ_norm, norm_smul, Real.norm_of_nonneg (by linarith only [hC_pos, hr_lb]),
            hx_norm, mul_one]
      _ ≤ ‖Q - r • x.1‖ := norm_sub_norm_le Q (r • x.1)
  have hr_pos : 0 < r := lt_of_lt_of_le hC_pos hr_lb
  have hu_ge : 1 / 2 ≤ u := le_trans ht₀_lb hx_lb
  have hnum_pos : 0 < c * u - r := by nlinarith only [hc_lb, hu_ge, hr_ub]
  have hinner_eq :
      ⟪x.1, ‖Q - r • x.1‖⁻¹ • (Q - r • x.1)⟫_ℝ = (c * u - r) / ‖Q - r • x.1‖ := by
    rw [inner_smul_right, inner_sub_right, hinner_Qx, inner_smul_right, real_inner_self_eq_norm_sq,
      hx_norm, one_pow, mul_one, inv_mul_eq_div]
  rw [hinner_eq, div_lt_iff₀ hnorm_sub_pos]
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith only [ht₀_lb]) hnorm_sub_pos.le) ?_
  rw [mul_pow, hnorm_sq]
  let δ : ℝ := u - t₀
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hx_lb
  have hδ_ub : δ ≤ η := sub_le_iff_le_add'.mpr hx_ub
  have hpoly_id :
      t₀ ^ 2 * (c ^ 2 - 2 * c * r * u + r ^ 2) - (c * u - r) ^ 2 =
        r * (1 - t₀ ^ 2) * (2 * c * t₀ - r) -
          (2 * c * δ * (c * t₀ - r + r * t₀ ^ 2) + c ^ 2 * δ ^ 2) := by
    have hu_eq : u = t₀ + δ := by dsimp [δ]; ring
    rw [hu_eq]; ring
  have h1mt_ge : 7 / 16 ≤ 1 - t₀ ^ 2 := by nlinarith only [ht₀_lb, ht₀_ub]
  have h2ct_ge : 29 / 30 ≤ 2 * c * t₀ - r := by nlinarith only [hc_lb, ht₀_lb, hr_ub]
  have hmain_ge : C_ρ * (7 / 16) * (29 / 30) ≤ r * (1 - t₀ ^ 2) * (2 * c * t₀ - r) := by
    have h_step1 : C_ρ * (7 / 16) ≤ r * (1 - t₀ ^ 2) :=
      mul_le_mul hr_lb h1mt_ge (by norm_num) hr_pos.le
    exact mul_le_mul h_step1 h2ct_ge (by norm_num)
      (mul_nonneg hr_pos.le (by linarith only [h1mt_ge]))
  have hct_le : c * t₀ ≤ 3 / 2 := by nlinarith only [hc_lb, hc_ub, ht₀_lb, ht₀_ub]
  have hct_ge : 1 / 2 ≤ c * t₀ := by nlinarith only [hc_lb, ht₀_lb]
  have hrt_le : r * t₀ ^ 2 ≤ 1 / 30 := by
    have ht2 : t₀ ^ 2 ≤ 1 := by nlinarith only [ht₀_lb, ht₀_ub]
    nlinarith only [hr_pos, hr_ub, ht2]
  have hrt_nn : 0 ≤ r * t₀ ^ 2 := mul_nonneg hr_pos.le (sq_nonneg t₀)
  have hcoef1_ub : c * t₀ - r + r * t₀ ^ 2 ≤ 2 := by linarith only [hct_le, hr_pos, hrt_le]
  have hpos_coef : 0 ≤ c * t₀ - r + r * t₀ ^ 2 := by linarith only [hct_ge, hr_ub, hrt_nn]
  have h_a : 2 * c * δ * (c * t₀ - r + r * t₀ ^ 2) ≤ 8 * η := by
    have h2cd_ub : 2 * c * δ ≤ 4 * η := by nlinarith only [hc_lb, hc_ub, hδ_nn, hδ_ub]
    have h1 : 2 * c * δ * (c * t₀ - r + r * t₀ ^ 2) ≤ (4 * η) * 2 :=
      mul_le_mul h2cd_ub hcoef1_ub hpos_coef (by linarith only [hη_nonneg])
    linarith only [h1]
  have h_b : c ^ 2 * δ ^ 2 ≤ 4 * η ^ 2 := by
    have hc2 : c ^ 2 ≤ 4 := by nlinarith only [hc_lb, hc_ub]
    have hd2 : δ ^ 2 ≤ η ^ 2 := by nlinarith only [hδ_nn, hδ_ub]
    nlinarith only [hc2, hd2, sq_nonneg δ]
  have hdiff_pos : 0 < t₀ ^ 2 * (c ^ 2 - 2 * c * r * u + r ^ 2) - (c * u - r) ^ 2 := by
    rw [hpoly_id]
    linarith only [hmain_ge, h_a, h_b, hη_small]
  linarith only [hdiff_pos]

private lemma fresnelReflectionCoeff_one_one_gt {κ t₀ t : ℝ}
    (hκ_neg : κ < 0) (hκ_ne : κ ≠ -1) (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < 1)
    (ht_gt : -1 < t) (ht_lt : t < t₀) :
    fresnelUpperBound κ 1 1 1 1 t₀ < fresnelReflectionCoeff κ 1 1 1 1 t := by
  have h1pk_ne : 1 + κ ≠ 0 := fun h ↦ hκ_ne (by linarith)
  have h1mk_ne : 1 - κ ≠ 0 := by linarith
  have h1pt₀ : 0 < 1 + t₀ := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have hP1 : fresnelP κ 1 1 = 0 := by simp [fresnelP_def]
  have hQ1 : fresnelQ κ 1 1 = 0 := by simp [fresnelQ_def]
  have hPt₀ : fresnelP κ 1 t₀ = ((1 + κ) / (1 - κ)) * ((1 - t₀) / (1 + t₀)) := by
    simp only [fresnelP_def]
    field_simp [h1mk_ne, h1pt₀.ne']
  have hQt₀ : fresnelQ κ 1 t₀ = ((1 + κ) / (1 - κ)) * ((1 - t₀) / (1 + t₀)) := by
    simp only [fresnelQ_def]
    field_simp [h1mk_ne, h1pt₀.ne']
  have hC_eq :
      fresnelUpperBound κ 1 1 1 1 t₀ =
        (((1 + κ) / (1 - κ)) * ((1 - t₀) / (1 + t₀))) ^ 2 := by
    simp only [fresnelUpperBound_def, div_one, hP1, hQ1, sq, zero_mul,
      max_eq_left (mul_self_nonneg _), hPt₀, hQt₀]
    ring
  have hr_eq :
      fresnelReflectionCoeff κ 1 1 1 1 t =
        (((1 + κ) / (1 - κ)) * ((1 - t) / (1 + t))) ^ 2 := by
    simp only [fresnelReflectionCoeff_def]
    have hfac1 : (1 + κ * 1 - (1 + κ * 1) * t) / (1 - κ * 1 + (1 - κ * 1) * t) =
        ((1 + κ) / (1 - κ)) * ((1 - t) / (1 + t)) := by
      field_simp [h1mk_ne, h1pt.ne']
    rw [hfac1]
    ring
  rw [hC_eq, hr_eq, mul_pow, mul_pow]
  have h_ratio_pos : 0 < ((1 + κ) / (1 - κ)) ^ 2 := sq_pos_of_ne_zero (div_ne_zero h1pk_ne h1mk_ne)
  refine mul_lt_mul_of_pos_left ?_ h_ratio_pos
  have h0_lt : 0 < (1 - t₀) / (1 + t₀) := div_pos (by linarith) h1pt₀
  have h_frac_lt : (1 - t₀) / (1 + t₀) < (1 - t) / (1 + t) := by
    rw [div_lt_div_iff₀ h1pt₀ h1pt]
    nlinarith
  exact sq_lt_sq' (by linarith) h_frac_lt

private lemma strict_setIntegral_lt_of_ae_lt {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {g₁ g₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg₁ : IntegrableOn g₁ (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hg₂ : IntegrableOn g₂ (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (h_ae : ∀ᵐ x ∂((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict
      (closure Ω)), g₁ x < g₂ x)
    (hμ_pos : 0 < (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real
      (closure Ω)) :
    ∫ x in closure Ω, g₁ x
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere <
      ∫ x in closure Ω, g₂ x
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set μ_res := μ_sph.restrict (closure Ω)
  have hdiff_int : Integrable (fun x ↦ g₂ x - g₁ x) μ_res := hg₂.sub hg₁
  have hdiff_nn : 0 ≤ᵐ[μ_res] fun x ↦ g₂ x - g₁ x := h_ae.mono fun _ hx ↦ sub_nonneg.mpr hx.le
  have h_supp : 0 < μ_res (Function.support fun x ↦ g₂ x - g₁ x) := by
    have h_ae_mem : ∀ᵐ x ∂μ_res, x ∈ Function.support fun x ↦ g₂ x - g₁ x :=
      h_ae.mono fun _ hx ↦ sub_ne_zero.mpr hx.ne'
    have h_compl : μ_res (Function.support fun x ↦ g₂ x - g₁ x)ᶜ = 0 := ae_iff.mp h_ae_mem
    have huniv : μ_res Set.univ = μ_res (Function.support fun x ↦ g₂ x - g₁ x) := by
      have hm : μ_res Set.univ ≤ μ_res (Function.support fun x ↦ g₂ x - g₁ x) +
          μ_res (Function.support fun x ↦ g₂ x - g₁ x)ᶜ := by
        calc μ_res Set.univ = μ_res ((Function.support fun x ↦ g₂ x - g₁ x) ∪
              (Function.support fun x ↦ g₂ x - g₁ x)ᶜ) := by rw [Set.union_compl_self]
          _ ≤ _ := measure_union_le _ _
      rw [h_compl, add_zero] at hm
      exact le_antisymm hm (measure_mono (Set.subset_univ _))
    rw [← huniv, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (ENNReal.toReal_pos_iff.mp hμ_pos).1
  have hdiff_pos : 0 < ∫ x, (g₂ x - g₁ x) ∂μ_res :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int).mpr h_supp
  change ∫ x, g₁ x ∂μ_res < ∫ x, g₂ x ∂μ_res
  rw [integral_sub hg₂ hg₁] at hdiff_pos
  linarith

private lemma band_dirac_pair_toReal {P : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    {D : Set (EuclideanSpace ℝ (Fin 2))} {g : Fin 2 → ℝ}
    (hP_mem : ∀ j, P j ∈ closure D) (hg : ∀ j, 0 ≤ g j) :
    ((∑ j : Fin 2, ENNReal.ofReal (g j) • Measure.dirac (P j)) (closure D)).toReal =
      ∑ j : Fin 2, g j := by
  have hsum : (∑ j : Fin 2, ENNReal.ofReal (g j) • Measure.dirac (P j)) (closure D) =
      ENNReal.ofReal (g 0) + ENNReal.ofReal (g 1) := by
    simp only [Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ isClosed_closure.measurableSet,
      Set.indicator_of_mem (hP_mem _), Pi.one_apply, mul_one]
  rw [hsum, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hg 0), ENNReal.toReal_ofReal (hg 1), Fin.sum_univ_two]

private lemma integrableOn_unit_mul_of_diff_null {n : ℕ}
    {Ω E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {t : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hE : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere E = 0)
    (ht_asm : AEStronglyMeasurable t
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.restrict (closure Ω)))
    (ht_bdd : ∀ x ∈ closure Ω \ E, 0 ≤ t x ∧ t x ≤ 1) :
    IntegrableOn (fun x ↦ (1 : ℝ) * t x) (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  refine (integrableOn_const (C := 1)).mono' (aestronglyMeasurable_const.mul ht_asm) ?_
  rw [ae_restrict_iff' isClosed_closure.measurableSet]
  have hE_ae : ∀ᵐ x ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      x ∉ E := ae_iff.mpr (by simpa using hE)
  filter_upwards [hE_ae] with x hx_nE hx_cl
  obtain ⟨h0, h1⟩ := ht_bdd x ⟨hx_cl, hx_nE⟩
  simp [Real.norm_eq_abs, abs_of_nonneg h0, h1]

/-! ### Section 2: Counterexamples for `Theorem 6.1` and `Theorem 6.2` under `(A4)` / `(B4)` -/

/-- Counterexample in $\mathbb{R}^2$ showing that `(A4)` and `(A5)` at fixed cone radius $r_0$ do
not imply discrete existence (`Theorem 6.1`) in `Theorem 6.1`: there exist `κ < -1`, `τ`, `r₀`,
`z₁`, `z₂`, `A_par`, `A_perp`, `ε`, `Ω`, `D`, `P`, `f`, `g`, `b₁` satisfying all standing
admissibility conditions (`AdmissibleDomainsLtNegOne`), `(A1)`, `(A2)`, `(A4)` with margin `ε`,
`(A5)` with that `ε`, and the repaired $b_1$ bounds (`hb₁_lb`, `hb₁_ub`, `hb₁_ceil`), for which
no `b : Fin 2 → ℝ` with `b 0 = b₁` and `κ * ‖P j‖ < b j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j)`
produces a discrete weak solution `IsWeakSolutionLtNegOne`. -/
theorem counterexample_thm6_1_A4_insufficient :
    ∃ (κ τ r₀ c₀ z₁ z₂ A_par A_perp ε b₁ : ℝ)
      (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (D : Set (EuclideanSpace ℝ (Fin 2)))
      (P : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
      (g : Fin 2 → ℝ),
      AdmissibleDomainsLtNegOne κ τ r₀ Ω D ∧
      0 < c₀ ∧ (∀ x ∈ closure Ω, c₀ ≤ f x) ∧
      IntegrableOn f (closure Ω)
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ∧
      (∀ j, P j ∈ closure D) ∧ Function.Injective P ∧ (∀ j, 0 < g j) ∧
      0 < z₁ ∧ 0 < z₂ ∧ 0 < A_par ^ 2 + A_perp ^ 2 ∧
      0 < ε ∧
      (∀ x ∈ closure Ω, ∀ Q ∈ closure D,
        κ⁻¹ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin 2)), ‖Q‖⁻¹ • Q⟫_ℝ) ∧
      ∑ j : Fin 2, g j ≤
        (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + ε)) *
          ∫ x in closure Ω, f x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ∧
      κ * ‖P 0‖ < b₁ ∧ b₁ ≤ ovalUpperCapBoundLtNegOne κ r₀ (P 0) ∧
      ovalMaxHeightLtNegOne κ (P 0) b₁ ≤ ovalMaxCeilingLtNegOne κ r₀ D ∧
      ¬ ∃ b : Fin 2 → ℝ,
        b 0 = b₁ ∧
        (∀ j, κ * ‖P j‖ < b j ∧ b j ≤ ovalUpperCapBoundLtNegOne κ r₀ (P j)) ∧
        IsWeakSolutionLtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f
          (∑ j : Fin 2, ENNReal.ofReal (g j) • Measure.dirac (P j))
          (discreteRefractorProfileLtNegOne κ P b) := by
  let κ : ℝ := -2
  let τ : ℝ := 1
  let r₀ : ℝ := 1 / 30
  let ε : ℝ := 1
  let t₀ : ℝ := κ⁻¹ + ε
  let η : ℝ := 1 / 10 ^ 11
  have ht₀_eq : t₀ = 1 / 2 := by dsimp [t₀, κ, ε]; norm_num
  obtain ⟨hΩ_open, hΩ_ne, hfront_zero, hμ_pos, _, hcl_bounds,
    hD_comp, hD_closed, hD_ne, hD_nz, hP_inj, hP_mem, hsInf_eq, hsSup_eq, -, huniq⟩ :=
    band_domain_props (t₀ := t₀) (η := η) (r₀ := r₀)
      (by dsimp [t₀, κ, ε]; norm_num) (by dsimp [η]; positivity)
      (by dsimp [t₀, κ, ε, η]; norm_num) (by dsimp [r₀]; norm_num)
  let e₀ := bandE0
  let P := bandP
  let D := bandD
  let Ω := bandOmega t₀ η
  let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  obtain ⟨he₀_norm, hP0_norm, hP1_norm, hP0_unit, hP1_unit⟩ := band_norms
  have hP0_ne : P 0 ≠ 0 := fun h0 ↦ by
    dsimp [P] at h0; rw [h0, norm_zero] at hP0_norm; norm_num at hP0_norm
  have hsep : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, τ + κ⁻¹ ≤ ⟪x.1, ‖Q‖⁻¹ • Q⟫_ℝ := by
    intro x hx Q hQ
    have hx0 : 1 / 2 ≤ x.1 0 := ht₀_eq ▸ (hcl_bounds x hx).1
    rw [hD_closed.closure_eq] at hQ
    rcases hQ with rfl | rfl
    · rw [hP0_unit, show ⟪x.1, e₀⟫_ℝ = x.1 0 by simp [PiLp.inner_apply, e₀, bandE0]]
      dsimp [τ, κ]; linarith
    · rw [hP1_unit, show ⟪x.1, e₀⟫_ℝ = x.1 0 by simp [PiLp.inner_apply, e₀, bandE0]]
      dsimp [τ, κ]; linarith
  have hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D := by
    rw [admissibleDomainsLtNegOne_def]
    refine ⟨by decide, by dsimp [κ]; norm_num, hΩ_open, hΩ_ne, hfront_zero,
      hD_closed.closure_eq.symm ▸ hD_comp, hD_closed.closure_eq.symm ▸ hD_ne,
      fun h0 ↦ hD_nz 0 h0 rfl, by dsimp [τ]; norm_num, by dsimp [τ, κ]; norm_num, hsep,
      by dsimp [r₀]; norm_num, ?_, huniq⟩
    rw [hsInf_eq, mul_one]
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hden_pos : 0 < (1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2 := by positivity
    rw [lt_div_iff₀ hden_pos]
    dsimp [τ, κ, r₀]; nlinarith [Real.sqrt_nonneg 2]
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun _ ↦ 1
  have hf_int : IntegrableOn f (closure Ω) μ_sph := by
    change Integrable (fun _ ↦ (1 : ℝ)) (μ_sph.restrict (closure Ω))
    exact integrable_const 1
  have hA4 : ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
      κ⁻¹ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin 2)), ‖Q‖⁻¹ • Q⟫_ℝ := fun x hx Q hQ ↦ by
    have := hsep x hx Q hQ
    dsimp [τ, κ, ε] at this ⊢; linarith
  have hC_val : fresnelUpperBound κ 1 1 1 1 (κ⁻¹ + ε) = 1 / 81 := by
    simp only [fresnelUpperBound_def, fresnelP_def, fresnelQ_def]
    dsimp [κ, ε]; norm_num
  let g : Fin 2 → ℝ := fun _ ↦ (40 / 81 : ℝ) * μ_sph.real (closure Ω)
  have hg_pos : ∀ j, 0 < g j := fun _ ↦ mul_pos (by norm_num) hμ_pos
  have hA5 : ∑ j : Fin 2, g j ≤
      (1 - fresnelUpperBound κ 1 1 1 1 (κ⁻¹ + ε)) * ∫ x in closure Ω, f x ∂μ_sph := by
    have hf_val : ∫ x in closure Ω, f x ∂μ_sph = μ_sph.real (closure Ω) := by
      simp [f, smul_eq_mul]
    rw [Fin.sum_univ_two, hC_val, hf_val]
    dsimp [g]; linarith
  let b₁ : ℝ := -2 + 1 / 10 ^ 8
  have hb₁_lb : κ * ‖P 0‖ < b₁ := by rw [hP0_norm]; dsimp [κ, b₁]; norm_num
  have hb₁_ceil : ovalMaxHeightLtNegOne κ (P 0) b₁ ≤ ovalMaxCeilingLtNegOne κ r₀ D := by
    rw [ovalMaxHeightLtNegOne_def, ovalMaxCeilingLtNegOne_def, hP0_norm, hsSup_eq]
    have hnum_le : Real.sqrt (κ ^ 2 * 1 ^ 2 - b₁ ^ 2) ≤ 1 / 5000 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      dsimp [κ, b₁]; norm_num
    have hden_ge : 3 / 2 ≤ Real.sqrt (κ ^ 2 - 1) := by
      rw [Real.le_sqrt (by norm_num) (by dsimp [κ]; norm_num)]
      dsimp [κ]; norm_num
    have hdiv_le : Real.sqrt (κ ^ 2 * 1 ^ 2 - b₁ ^ 2) / Real.sqrt (κ ^ 2 - 1) ≤
        (1 / 5000) / (3 / 2) :=
      div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
    refine hdiv_le.trans ?_
    dsimp [κ, r₀]; norm_num
  have hb₁_ub : b₁ ≤ ovalUpperCapBoundLtNegOne κ r₀ (P 0) := by
    rw [ovalUpperCapBoundLtNegOne_def, hP0_norm]
    have hb₁_neg : b₁ ≤ 0 := by dsimp [b₁]; norm_num
    have hsq : κ ^ 2 * 1 ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2 ≤ b₁ ^ 2 := by
      dsimp [κ, r₀, b₁]; norm_num
    have hsqrt : Real.sqrt (κ ^ 2 * 1 ^ 2 - (κ ^ 2 - 1) * r₀ ^ 2) ≤ -b₁ :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  refine ⟨κ, τ, r₀, 1, 1, 1, 1, 1, ε, b₁, Ω, D, P, f, g, hadm, by norm_num, fun _ _ ↦ le_rfl,
    hf_int, hP_mem, hP_inj, hg_pos, by norm_num, by norm_num, by norm_num, by dsimp [ε]; norm_num,
    hA4, hA5, hb₁_lb, hb₁_ub, hb₁_ceil, ?_⟩
  rintro ⟨b, hb0, hb_range, hsol⟩
  let ρ := discreteRefractorProfileLtNegOne κ P b
  let μ_disc : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ∑ j : Fin 2, ENNReal.ofReal (g j) • Measure.dirac (P j)
  obtain ⟨_, hμ_le, -, -⟩ := weakSolution_total_energy_bounds_lt_neg_one
    hadm hsol (by norm_num) (by norm_num) (by norm_num) hf_int
    (fun _ _ ↦ by dsimp [f]; norm_num)
  have hμ_disc_val : (μ_disc (closure D)).toReal = ∑ j : Fin 2, g j :=
    band_dirac_pair_toReal hP_mem (fun j ↦ (hg_pos j).le)
  have h_sum_le : ∑ j : Fin 2, g j ≤
      ∫ x in closure Ω, f x * refractorTransmission κ 1 1 1 1 ρ x ∂μ_sph := by
    have hcl_eq : refractorMeasureValLtNegOne κ 1 1 1 1 Ω D f ρ (closure D) =
        ∫ x in closure Ω, f x * refractorTransmission κ 1 1 1 1 ρ x ∂μ_sph := by
      rw [refractorMeasureValLtNegOne_def,
        traceMapLtNegOne_closure_eq ((isWeakSolutionLtNegOne_def ..).mp hsol).1]
    linarith only [hμ_le, hcl_eq, hμ_disc_val]
  have hρ_near : IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ :=
    ((isWeakSolutionLtNegOne_def ..).mp hsol).1
  let C_ρ : ℝ := 1 / (3 * 10 ^ 8)
  have hρ_bounds : ∀ x ∈ closure Ω, C_ρ ≤ ρ x ∧ ρ x ≤ r₀ := by
    intro x hx
    have h_low : C_ρ ≤ ovalProfileLtNegOne κ x.1 (P 0) (b 0) := by
      have hb0_lt : b 0 < ‖P 0‖ :=
        (hb_range 0).2.trans_lt ((ovalUpperCapBoundLtNegOne_bounds hadm (hP_mem 0)).2.1.trans
          (by rw [hP0_norm]; norm_num))
      have hcap : ovalCapThreshold κ (P 0) (b 0) * ‖P 0‖ ≤ ⟪x.1, P 0⟫_ℝ := by
        rw [ovalCapThreshold_def, div_mul_eq_mul_div,
          mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hP0_ne), hb0, hP0_norm]
        have hsq_rad : Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * 1 ^ 2 - b₁ ^ 2)) ≤ 1 := by
          rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; dsimp [κ, b₁]; norm_num
        have hthr_le : (b₁ + Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * 1 ^ 2 - b₁ ^ 2))) / κ ^ 2 ≤ 0 := by
          have hb_s : b₁ + Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * 1 ^ 2 - b₁ ^ 2)) ≤ 0 := by
            dsimp [b₁] at *; linarith only [hsq_rad]
          exact div_nonpos_of_nonpos_of_nonneg hb_s (sq_nonneg κ)
        have hxp : 0 ≤ ⟪x.1, P 0⟫_ℝ := by
          have : P 0 = bandE0 := rfl
          rw [this, show ⟪x.1, bandE0⟫_ℝ = x.1 0 by simp [PiLp.inner_apply, bandE0]]
          exact (by dsimp [t₀, κ, ε]; norm_num : (0 : ℝ) ≤ t₀).trans (hcl_bounds x hx).1
        exact hthr_le.trans hxp
      have h1 : (κ * ‖P 0‖ - b 0) / (κ - 1) ≤ ovalProfileLtNegOne κ x.1 (P 0) (b 0) :=
        ovalProfileLtNegOne_ge_min (by dsimp [κ]; norm_num) x.2 hP0_ne (hb_range 0).1 hb0_lt hcap
      have h2 : (κ * ‖P 0‖ - b 0) / (κ - 1) = C_ρ := by
        rw [hb0, hP0_norm]; dsimp [κ, b₁, C_ρ]; norm_num
      exact h2.symm.trans_le h1
    have h_le_ρ : ovalProfileLtNegOne κ x.1 (P 0) (b 0) ≤ ρ x := by
      change ovalProfileLtNegOne κ x.1 (P 0) (b 0) ≤ discreteRefractorProfileLtNegOne κ P b x
      rw [discreteRefractorProfileLtNegOne_def]
      exact Finset.le_sup' (fun j : Fin 2 ↦ ovalProfileLtNegOne κ x.1 (P j) (b j))
        (Finset.mem_univ 0)
    exact ⟨h_low.trans h_le_ρ, ((isNearFieldRefractorLtNegOne_def ..).mp hρ_near).1 x hx |>.2⟩
  have htrans_lt : ∀ x ∈ closure Ω \ refractorSingularSet Ω ρ,
      f x * refractorTransmission κ 1 1 1 1 ρ x < (1 - 1 / 81 : ℝ) * f x := by
    intro x hx
    obtain ⟨Q, hQ_mem, b_q, hsupp⟩ := ((isNearFieldRefractorLtNegOne_def ..).mp hρ_near).2 x hx.1
    have hm_eq := refractedRayDir_eq_of_isSupportingOvalLtNegOne hadm hρ_near hx hQ_mem hsupp
    have hSnell := isSnellRefraction_of_isSupportingOvalLtNegOne hadm hρ_near hx.1 hQ_mem hsupp
    have ht_lb : κ⁻¹ ≤ ⟪x.1, refractedRayDir κ ρ x⟫_ℝ := by
      rw [hm_eq]
      exact (exists_isSnellRefraction_iff_inner_ge_inv_kappa (by dsimp [κ]; norm_num)
        x.2 hSnell.refracted_mem_sphere).mp ⟨_, hSnell⟩
    have hc_cases : ∃ c : ℝ, (1 ≤ c ∧ c ≤ 2) ∧ Q = c • e₀ := by
      rw [hD_closed.closure_eq] at hQ_mem
      rcases hQ_mem with h | h
      · exact ⟨1, by norm_num, by rw [h]; exact (one_smul ℝ e₀).symm⟩
      · exact ⟨2, by norm_num, by rw [h]; rfl⟩
    obtain ⟨c, ⟨hc1, hc2⟩, hQ_eq⟩ := hc_cases
    have ht_lt : ⟪x.1, refractedRayDir κ ρ x⟫_ℝ < t₀ := by
      rw [hm_eq, hQ_eq]
      exact refracted_ray_inner_lt_of_band (t₀ := t₀) (η := η) (C_ρ := C_ρ)
        (by linarith only [ht₀_eq]) (by linarith only [ht₀_eq])
        (by dsimp [η]; norm_num) (by dsimp [C_ρ]; norm_num)
        (hρ_bounds x hx.1).1 (hρ_bounds x hx.1).2 hc1 hc2
        (hcl_bounds x hx.1).1 (hcl_bounds x hx.1).2.1 (by dsimp [η, C_ρ]; norm_num)
    have hr_gt : 1 / 81 < refractorReflection κ 1 1 1 1 ρ x := by
      rw [refractorReflection_def, ← hC_val]
      have ht0_pos : 0 < κ⁻¹ + ε := by dsimp [κ, ε]; norm_num
      have ht0_lt : κ⁻¹ + ε < 1 := by dsimp [κ, ε]; norm_num
      have hκ_gt : (-1 : ℝ) < κ⁻¹ := by dsimp [κ]; norm_num
      exact fresnelReflectionCoeff_one_one_gt (by dsimp [κ]; norm_num) (by dsimp [κ]; norm_num)
        ht0_pos ht0_lt (hκ_gt.trans_le ht_lb) ht_lt
    simp only [f, one_mul, mul_one, refractorTransmission_def]
    linarith only [hr_gt]
  have hE_zero : μ_sph (refractorSingularSet Ω ρ) = 0 :=
    measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ_near
  have h_ae : ∀ᵐ x ∂(μ_sph.restrict (closure Ω)),
      f x * refractorTransmission κ 1 1 1 1 ρ x < (1 - 1 / 81 : ℝ) * f x := by
    rw [ae_restrict_iff' isClosed_closure.measurableSet]
    have hE_ae : ∀ᵐ x ∂μ_sph, x ∉ refractorSingularSet Ω ρ := by
      rw [ae_iff, show {a | ¬ a ∉ refractorSingularSet Ω ρ} = refractorSingularSet Ω ρ from
        Set.ext fun _ ↦ not_not]
      exact hE_zero
    exact hE_ae.mono fun x hx_not hx_cl ↦ htrans_lt x ⟨hx_cl, hx_not⟩
  obtain ⟨ε₀, hε₀, -, hC₀_nn, hC₀_lt, hfb_lt⟩ := exists_refractor_fresnel_bounds_lt_neg_one
    (z₁ := 1) (z₂ := 1) (A_par := 1) (A_perp := 1) hadm hρ_near (by norm_num) (by norm_num)
    (by norm_num)
  have hleft_int : IntegrableOn (fun x ↦ f x * refractorTransmission κ 1 1 1 1 ρ x)
      (closure Ω) μ_sph :=
    integrableOn_unit_mul_of_diff_null hE_zero
      (aestronglyMeasurable_refractorTransmission_of_lt_neg_one hadm hρ_near
        (by norm_num) (by norm_num)).1
      fun x hx ↦ ⟨by linarith only [hC₀_lt, (hfb_lt x hx).1], (hfb_lt x hx).2⟩
  have hright_int : IntegrableOn (fun x ↦ (1 - 1 / 81 : ℝ) * f x) (closure Ω) μ_sph :=
    hf_int.const_mul (1 - 1 / 81)
  have h_strict := strict_setIntegral_lt_of_ae_lt hleft_int hright_int h_ae hμ_pos
  have hright_val : ∫ x in closure Ω, (1 - 1 / 81 : ℝ) * f x
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
      ∑ j : Fin 2, g j := by
    simp [f, g, smul_eq_mul, μ_sph]; ring
  dsimp [μ_sph] at h_sum_le
  exact lt_irrefl _ (h_sum_le.trans_lt (h_strict.trans_eq hright_val))

/-- Counterexample in $\mathbb{R}^2$ showing that `(B4)` and `(B5)` at fixed cone radius $r_0$ do
not imply discrete existence (`Theorem 6.2`) in `Theorem 6.2`: there exist `-1 < κ < 0`, `τ`,
`r₀`, `z₁`, `z₂`, `A_par`, `A_perp`, `ε`, `Ω`, `D`, `P`, `f`, `g`, `b₁` satisfying all standing
admissibility conditions (`AdmissibleDomainsGtNegOne`), `(B1)`, `(B2)`, `(B4)` with margin `ε`,
`(B5)` with that `ε`, and the $b_1$ interval `κ * ‖P 0‖ < b₁ ≤ κ * ‖P 0‖ + r₀ * (1 + κ)`, for
which no `b : Fin 2 → ℝ` with `b 0 = b₁` and `κ * ‖P j‖ < b j < ‖P j‖` produces a discrete weak
solution `IsWeakSolutionGtNegOne`. -/
theorem counterexample_thm6_2_B4_insufficient :
    ∃ (κ τ r₀ c₀ z₁ z₂ A_par A_perp ε b₁ : ℝ)
      (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (D : Set (EuclideanSpace ℝ (Fin 2)))
      (P : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
      (g : Fin 2 → ℝ),
      AdmissibleDomainsGtNegOne κ τ r₀ Ω D ∧
      0 < c₀ ∧ (∀ x ∈ closure Ω, c₀ ≤ f x) ∧
      IntegrableOn f (closure Ω)
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ∧
      (∀ j, P j ∈ closure D) ∧ Function.Injective P ∧ (∀ j, 0 < g j) ∧
      0 < z₁ ∧ 0 < z₂ ∧ 0 < A_par ^ 2 + A_perp ^ 2 ∧
      0 < ε ∧
      (∀ x ∈ closure Ω, ∀ Q ∈ closure D,
        κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin 2)), ‖Q‖⁻¹ • Q⟫_ℝ) ∧
      ∑ j : Fin 2, g j ≤
        (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
          ∫ x in closure Ω, f x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ∧
      κ * ‖P 0‖ < b₁ ∧ b₁ ≤ κ * ‖P 0‖ + r₀ * (1 + κ) ∧
      ¬ ∃ b : Fin 2 → ℝ,
        b 0 = b₁ ∧
        (∀ j, κ * ‖P j‖ < b j ∧ b j < ‖P j‖) ∧
        IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f
          (∑ j : Fin 2, ENNReal.ofReal (g j) • Measure.dirac (P j))
          (discreteRefractorProfileGtNegOne κ P b) := by
  let κ : ℝ := -1 / 2
  let τ : ℝ := 1 / 4
  let r₀ : ℝ := 1 / 30
  let ε : ℝ := 5 / 4
  let t₀ : ℝ := κ + ε
  let η : ℝ := 1 / 10000
  have ht₀_eq : t₀ = 3 / 4 := by dsimp [t₀, κ, ε]; norm_num
  obtain ⟨hΩ_open, hΩ_ne, hfront_zero, hμ_pos, _, hcl_bounds,
    hD_comp, hD_closed, hD_ne, hD_nz, hP_inj, hP_mem, _, _, hinfDist_eq, huniq⟩ :=
    band_domain_props (t₀ := t₀) (η := η) (r₀ := r₀)
      (by dsimp [t₀, κ, ε]; norm_num) (by dsimp [η]; positivity)
      (by dsimp [t₀, κ, ε, η]; norm_num) (by dsimp [r₀]; norm_num)
  let e₀ := bandE0
  let P := bandP
  let D := bandD
  let Ω := bandOmega t₀ η
  let μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  obtain ⟨-, hP0_norm, hP1_norm, hP0_unit, hP1_unit⟩ := band_norms
  have hsep : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, (τ - κ) * ‖Q‖ ≤ ⟪x.1, Q⟫_ℝ := by
    intro x hx Q hQ
    have hx0 : 3 / 4 ≤ x.1 0 := ht₀_eq ▸ (hcl_bounds x hx).1
    rw [hD_closed.closure_eq] at hQ
    rcases hQ with rfl | rfl
    · rw [hP0_norm, show ⟪x.1, P 0⟫_ℝ = x.1 0 by simp [P, bandP, PiLp.inner_apply, bandE0]]
      dsimp [τ, κ]; linarith
    · rw [hP1_norm, show ⟪x.1, P 1⟫_ℝ = 2 * x.1 0 by
        simp [P, bandP, PiLp.inner_apply, bandE0]]
      dsimp [τ, κ]; linarith
  have hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D := by
    rw [admissibleDomainsGtNegOne_def]
    refine ⟨by decide, by dsimp [κ]; norm_num, by dsimp [κ]; norm_num, hΩ_open, hΩ_ne, hfront_zero,
      hD_closed.closure_eq.symm ▸ hD_comp, hD_closed.closure_eq.symm ▸ hD_ne,
      fun h0 ↦ hD_nz 0 h0 rfl, by dsimp [τ]; norm_num, by dsimp [τ, κ]; norm_num, hsep,
      by dsimp [r₀]; norm_num, ?_, huniq⟩
    rw [hinfDist_eq]; dsimp [τ, κ, r₀]; norm_num
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun _ ↦ 1
  have hf_int : IntegrableOn f (closure Ω) μ_sph := by
    change Integrable (fun _ ↦ (1 : ℝ)) (μ_sph.restrict (closure Ω))
    exact integrable_const 1
  have hB4 : ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin 2)), ‖Q‖⁻¹ • Q⟫_ℝ := by
    intro x hx Q hQ
    have hx0 : 3 / 4 ≤ x.1 0 := ht₀_eq ▸ (hcl_bounds x hx).1
    rw [hD_closed.closure_eq] at hQ
    rcases hQ with rfl | rfl
    · rw [hP0_unit, show ⟪x.1, e₀⟫_ℝ = x.1 0 by simp [PiLp.inner_apply, e₀, bandE0]]
      dsimp [κ, ε]; linarith
    · rw [hP1_unit, show ⟪x.1, e₀⟫_ℝ = x.1 0 by simp [PiLp.inner_apply, e₀, bandE0]]
      dsimp [κ, ε]; linarith
  have hC_val : fresnelUpperBound κ 1 1 1 1 (κ + ε) = 1 / 441 := by
    simp only [fresnelUpperBound_def, fresnelP_def, fresnelQ_def]
    dsimp [κ, ε]; norm_num
  let g : Fin 2 → ℝ := fun _ ↦ (220 / 441 : ℝ) * μ_sph.real (closure Ω)
  have hg_pos : ∀ j, 0 < g j := fun _ ↦ mul_pos (by norm_num) hμ_pos
  have hB5 : ∑ j : Fin 2, g j ≤
      (1 - fresnelUpperBound κ 1 1 1 1 (κ + ε)) * ∫ x in closure Ω, f x ∂μ_sph := by
    have hf_val : ∫ x in closure Ω, f x ∂μ_sph = μ_sph.real (closure Ω) := by
      simp [f, smul_eq_mul]
    rw [Fin.sum_univ_two, hC_val, hf_val]
    dsimp [g]; linarith
  let b₁ : ℝ := κ * ‖P 0‖ + r₀ * (1 + κ)
  have hb₁_lb : κ * ‖P 0‖ < b₁ := by dsimp [b₁, κ, r₀]; norm_num
  have hb₁_ub : b₁ ≤ κ * ‖P 0‖ + r₀ * (1 + κ) := le_rfl
  refine ⟨κ, τ, r₀, 1, 1, 1, 1, 1, ε, b₁, Ω, D, P, f, g, hadm, by norm_num, fun _ _ ↦ le_rfl,
    hf_int, hP_mem, hP_inj, hg_pos, by norm_num, by norm_num, by norm_num, by dsimp [ε]; norm_num,
    hB4, hB5, hb₁_lb, hb₁_ub, ?_⟩
  rintro ⟨b, hb0, hb_range, hsol⟩
  let ρ := discreteRefractorProfileGtNegOne κ P b
  let μ_disc : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ∑ j : Fin 2, ENNReal.ofReal (g j) • Measure.dirac (P j)
  obtain ⟨_, hμ_le, -, -⟩ := weakSolution_total_energy_bounds_gt_neg_one
    hadm hsol (by norm_num) (by norm_num) (by norm_num) hf_int
    (fun _ _ ↦ by dsimp [f]; norm_num)
  have hμ_disc_val : (μ_disc (closure D)).toReal = ∑ j : Fin 2, g j :=
    band_dirac_pair_toReal hP_mem (fun j ↦ (hg_pos j).le)
  have hρ_near : IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ :=
    ((isWeakSolutionGtNegOne_def ..).mp hsol).1
  have h_sum_le : ∑ j : Fin 2, g j ≤
      ∫ x in closure Ω, f x * refractorTransmission κ 1 1 1 1 ρ x ∂μ_sph := by
    have hcl_eq : refractorMeasureValGtNegOne κ 1 1 1 1 Ω D f ρ (closure D) =
        ∫ x in closure Ω, f x * refractorTransmission κ 1 1 1 1 ρ x ∂μ_sph := by
      rw [refractorMeasureValGtNegOne_def, traceMapGtNegOne_closure_eq hρ_near]
    linarith only [hμ_le, hcl_eq, hμ_disc_val]
  have hx₀_att : ∃ x₀ ∈ closure Ω, ρ x₀ = ovalProfileGtNegOne κ x₀.1 (P 0) b₁ := by
    by_contra hnone
    push Not at hnone
    have hP1_supp : ∀ x ∈ closure Ω, P 1 ∈ refractorMapGtNegOne κ Ω D ρ x := by
      intro x hx_cl
      have h_inf_le : ∀ y ∈ closure Ω,
          ρ y ≤ ovalProfileGtNegOne κ y.1 (P 1) (b 1) := by
        intro y _
        change discreteRefractorProfileGtNegOne κ P b y ≤ ovalProfileGtNegOne κ y.1 (P 1) (b 1)
        rw [discreteRefractorProfileGtNegOne_def]
        exact Finset.inf'_le (fun j : Fin 2 ↦ ovalProfileGtNegOne κ y.1 (P j) (b j))
          (Finset.mem_univ 1)
      have hρ_eq_P1 : ρ x = ovalProfileGtNegOne κ x.1 (P 1) (b 1) := by
        have h_eq : ρ x = ovalProfileGtNegOne κ x.1 (P 0) (b 0) ∨
            ρ x = ovalProfileGtNegOne κ x.1 (P 1) (b 1) := by
          obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
            (fun j : Fin 2 ↦ ovalProfileGtNegOne κ x.1 (P j) (b j)) Finset.univ_nonempty
          change discreteRefractorProfileGtNegOne κ P b x = _ ∨
            discreteRefractorProfileGtNegOne κ P b x = _
          rw [discreteRefractorProfileGtNegOne_def]
          fin_cases j <;> [left; right] <;> exact le_antisymm
            (Finset.inf'_le (fun k : Fin 2 ↦ ovalProfileGtNegOne κ x.1 (P k) (b k))
              (Finset.mem_univ _))
            (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ hj k (Finset.mem_univ k))
        exact h_eq.resolve_left (hb0 ▸ hnone x hx_cl)
      rw [mem_refractorMapGtNegOne_iff]
      refine ⟨hP_mem 1, b 1, ?_⟩
      rw [isSupportingOvalGtNegOne_def]
      exact ⟨(hb_range 1).1, (hb_range 1).2, h_inf_le, hρ_eq_P1⟩
    have htr_sub : traceMapGtNegOne κ Ω D ρ {P 0} ⊆ refractorSingularSet Ω ρ := by
      intro x hx
      by_contra hx_nE
      rw [mem_traceMapGtNegOne_iff] at hx
      rcases hx with ⟨hx_cl, Q, hQ_eq, hQ_map⟩
      rw [Set.mem_singleton_iff] at hQ_eq
      subst hQ_eq
      have hsub := subsingleton_refractorMapGtNegOne_of_notMem_singularSet hadm hρ_near
        ⟨hx_cl, hx_nE⟩
      have hP01 : P 0 = P 1 := hsub hQ_map (hP1_supp x hx_cl)
      exact absurd (hP_inj hP01) (by decide)
    have htr_zero : μ_sph (traceMapGtNegOne κ Ω D ρ {P 0}) = 0 :=
      measure_mono_null htr_sub (measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ_near)
    have hval0 : refractorMeasureValGtNegOne κ 1 1 1 1 Ω D f ρ {P 0} = 0 := by
      rw [refractorMeasureValGtNegOne_def, Measure.restrict_eq_zero.mpr htr_zero,
        integral_zero_measure]
    have hge_0 := ((isWeakSolutionGtNegOne_def ..).mp hsol).2 {P 0}
      (Set.singleton_subset_iff.mpr (hP_mem 0)) (MeasurableSet.singleton _)
    have hg0_le : g 0 ≤ 0 := by
      have hg_toReal : ENNReal.ofReal (g 0) ≤ μ_disc {P 0} := by
        calc ENNReal.ofReal (g 0) = (ENNReal.ofReal (g 0) • Measure.dirac (P 0)) {P 0} := by simp
          _ ≤ μ_disc {P 0} := by
            simp only [μ_disc, Fin.sum_univ_two, FunLike.coe_add, Pi.add_apply]
            exact le_self_add
      have h1 : ENNReal.ofReal (g 0) ≤ ENNReal.ofReal 0 := by
        rw [← hval0]
        exact hg_toReal.trans hge_0
      exact (ENNReal.ofReal_le_ofReal_iff le_rfl).mp h1
    linarith [hg_pos 0]
  obtain ⟨x₀, hx₀_cl, hx₀_eq⟩ := hx₀_att
  have hbj_lb : ∀ j : Fin 2, (1 + κ) / (1 - κ) * (b₁ - κ * ‖P 0‖) ≤ b j - κ * ‖P j‖ := by
    intro j
    have h1 : (b₁ - κ * ‖P 0‖) / (1 - κ) ≤ ovalProfileGtNegOne κ x₀.1 (P 0) b₁ :=
      ovalProfileGtNegOne_ge_min (by dsimp [κ]; norm_num) (by dsimp [κ]; norm_num)
        (hb0 ▸ (hb_range 0).1) (hb0 ▸ (hb_range 0).2) x₀.2
    have h2 : ρ x₀ ≤ ovalProfileGtNegOne κ x₀.1 (P j) (b j) := by
      change discreteRefractorProfileGtNegOne κ P b x₀ ≤ ovalProfileGtNegOne κ x₀.1 (P j) (b j)
      rw [discreteRefractorProfileGtNegOne_def]
      exact Finset.inf'_le (fun i : Fin 2 ↦ ovalProfileGtNegOne κ x₀.1 (P i) (b i))
        (Finset.mem_univ j)
    have h3 : ovalProfileGtNegOne κ x₀.1 (P j) (b j) ≤ (b j - κ * ‖P j‖) / (1 + κ) :=
      ovalProfileGtNegOne_le_max (by dsimp [κ]; norm_num) (by dsimp [κ]; norm_num)
        (hb_range j).1 (hb_range j).2 x₀.2
    have hcomb : (b₁ - κ * ‖P 0‖) / (1 - κ) ≤ (b j - κ * ‖P j‖) / (1 + κ) :=
      h1.trans (hx₀_eq ▸ h2.trans h3)
    have h1pk_pos : 0 < 1 + κ := by dsimp [κ]; norm_num
    rw [le_div_iff₀ h1pk_pos] at hcomb
    have hcomb2 : (b₁ - κ * ‖P 0‖) / (1 - κ) * (1 + κ) =
        (1 + κ) / (1 - κ) * (b₁ - κ * ‖P 0‖) := by ring
    linarith only [hcomb, hcomb2]
  let C_ρ : ℝ := 1 / 270
  have hρ_bounds : ∀ x ∈ closure Ω, C_ρ ≤ ρ x ∧ ρ x ≤ r₀ := by
    intro x hx
    have h_low : ∀ j : Fin 2, C_ρ ≤ ovalProfileGtNegOne κ x.1 (P j) (b j) := by
      intro j
      have hj1 : (1 + κ) / (1 - κ) ^ 2 * (b₁ - κ * ‖P 0‖) ≤ (b j - κ * ‖P j‖) / (1 - κ) := by
        have h1mk : 0 < 1 - κ := by dsimp [κ]; norm_num
        rw [div_eq_mul_inv, div_eq_mul_inv, show (1 - κ) ^ 2 = (1 - κ) * (1 - κ) by ring]
        nlinarith only [hbj_lb j, inv_pos.mpr h1mk]
      have hj2 : (b j - κ * ‖P j‖) / (1 - κ) ≤ ovalProfileGtNegOne κ x.1 (P j) (b j) :=
        ovalProfileGtNegOne_ge_min (by dsimp [κ]; norm_num) (by dsimp [κ]; norm_num)
          (hb_range j).1 (hb_range j).2 x.2
      have hC_eq : (1 + κ) / (1 - κ) ^ 2 * (b₁ - κ * ‖P 0‖) = C_ρ := by
        dsimp [b₁, κ, r₀, C_ρ]; norm_num
      exact hC_eq.symm.trans_le (hj1.trans hj2)
    refine ⟨?_, ((isNearFieldRefractorGtNegOne_def ..).mp hρ_near).1 x hx |>.2⟩
    change C_ρ ≤ discreteRefractorProfileGtNegOne κ P b x
    rw [discreteRefractorProfileGtNegOne_def]
    exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ h_low j
  have htrans_lt : ∀ x ∈ closure Ω \ refractorSingularSet Ω ρ,
      f x * refractorTransmission κ 1 1 1 1 ρ x < (1 - 1 / 441 : ℝ) * f x := by
    intro x hx
    obtain ⟨Q, hQ_mem, b_q, hsupp⟩ := ((isNearFieldRefractorGtNegOne_def ..).mp hρ_near).2 x hx.1
    obtain ⟨-, hSnell, -, -, -, hm_eq⟩ :=
      regularPoint_snell_and_normal_of_gt_neg_one hadm hρ_near hx hQ_mem hsupp
    have ht_lb : κ ≤ ⟪x.1, refractedRayDir κ ρ x⟫_ℝ := by
      rw [hm_eq]
      exact (exists_isSnellRefraction_iff_inner_ge_kappa (by dsimp [κ]; norm_num)
        (by dsimp [κ]; norm_num) x.2 hSnell.refracted_mem_sphere).mp ⟨_, hSnell⟩
    have hc_cases : ∃ c : ℝ, (1 ≤ c ∧ c ≤ 2) ∧ Q = c • e₀ := by
      rw [hD_closed.closure_eq] at hQ_mem
      rcases hQ_mem with h | h
      · exact ⟨1, by norm_num, by rw [h]; exact (one_smul ℝ e₀).symm⟩
      · exact ⟨2, by norm_num, by rw [h]; rfl⟩
    obtain ⟨c, ⟨hc1, hc2⟩, hQ_eq⟩ := hc_cases
    have ht_lt : ⟪x.1, refractedRayDir κ ρ x⟫_ℝ < t₀ := by
      rw [hm_eq, hQ_eq]
      exact refracted_ray_inner_lt_of_band (t₀ := t₀) (η := η) (C_ρ := C_ρ)
        (by linarith only [ht₀_eq]) (by linarith only [ht₀_eq])
        (by dsimp [η]; norm_num) (by dsimp [C_ρ]; norm_num)
        (hρ_bounds x hx.1).1 (hρ_bounds x hx.1).2 hc1 hc2
        (hcl_bounds x hx.1).1 (hcl_bounds x hx.1).2.1 (by dsimp [η, C_ρ]; norm_num)
    have hr_gt : 1 / 441 < refractorReflection κ 1 1 1 1 ρ x := by
      rw [refractorReflection_def, ← hC_val]
      have ht0_pos : 0 < κ + ε := by dsimp [κ, ε]; norm_num
      have ht0_lt : κ + ε < 1 := by dsimp [κ, ε]; norm_num
      have hκ_gt : (-1 : ℝ) < κ := by dsimp [κ]; norm_num
      exact fresnelReflectionCoeff_one_one_gt (by dsimp [κ]; norm_num) (by dsimp [κ]; norm_num)
        ht0_pos ht0_lt (hκ_gt.trans_le ht_lb) ht_lt
    simp only [f, one_mul, mul_one, refractorTransmission_def]
    linarith only [hr_gt]
  have hE_zero : μ_sph (refractorSingularSet Ω ρ) = 0 :=
    measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ_near
  have h_ae : ∀ᵐ x ∂(μ_sph.restrict (closure Ω)),
      f x * refractorTransmission κ 1 1 1 1 ρ x < (1 - 1 / 441 : ℝ) * f x := by
    rw [ae_restrict_iff' isClosed_closure.measurableSet]
    have hE_ae : ∀ᵐ x ∂μ_sph, x ∉ refractorSingularSet Ω ρ := by
      rw [ae_iff, show {a | ¬ a ∉ refractorSingularSet Ω ρ} = refractorSingularSet Ω ρ from
        Set.ext fun _ ↦ not_not]
      exact hE_zero
    exact hE_ae.mono fun x hx_not hx_cl ↦ htrans_lt x ⟨hx_cl, hx_not⟩
  obtain ⟨ε₀, hε₀, -, hC₀_nn, hC₀_lt, hfb_lt⟩ := exists_refractor_fresnel_bounds_gt_neg_one
    (z₁ := 1) (z₂ := 1) (A_par := 1) (A_perp := 1) hadm hρ_near (by norm_num) (by norm_num)
    (by norm_num)
  have hleft_int : IntegrableOn (fun x ↦ f x * refractorTransmission κ 1 1 1 1 ρ x)
      (closure Ω) μ_sph :=
    integrableOn_unit_mul_of_diff_null hE_zero
      (aestronglyMeasurable_refractorTransmission_of_gt_neg_one hadm hρ_near
        (by norm_num) (by norm_num)).1
      fun x hx ↦ ⟨by linarith only [hC₀_lt, (hfb_lt x hx).1], (hfb_lt x hx).2⟩
  have hright_int : IntegrableOn (fun x ↦ (1 - 1 / 441 : ℝ) * f x) (closure Ω) μ_sph :=
    hf_int.const_mul (1 - 1 / 441)
  have h_strict := strict_setIntegral_lt_of_ae_lt hleft_int hright_int h_ae hμ_pos
  have hright_val : ∫ x in closure Ω, (1 - 1 / 441 : ℝ) * f x
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
      ∑ j : Fin 2, g j := by
    simp [f, g, smul_eq_mul, μ_sph]; ring
  dsimp [μ_sph] at h_sum_le
  exact lt_irrefl _ (h_sum_le.trans_lt (h_strict.trans_eq hright_val))

end

end Papers.arxiv_2603_10483
