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

public import Papers.arxiv_2603_10483.FresnelProps

/-!
# Cone-Ray Margin Shrinking and Integral Transmission Lower Bounds

This module provides the radius-shrinking bridge from the target-direction angular margin
assumptions `(A4)` and `(B4)` to a uniform integral transmission lower bound on shrunk truncated
cones $\mathcal{C}_{r'}$ ($0 < r' \le r_0$), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_10483.admissibleDomainsLtNegOne_mono_r0`,
  `Papers.arxiv_2603_10483.isWeakSolutionLtNegOne_mono_r0`: radius monotonicity for
  `AdmissibleDomainsLtNegOne` and `IsWeakSolutionLtNegOne`.
* `Papers.arxiv_2603_10483.admissibleDomainsGtNegOne_mono_r0`,
  `Papers.arxiv_2603_10483.isWeakSolutionGtNegOne_mono_r0`: radius monotonicity for
  `AdmissibleDomainsGtNegOne` and `IsWeakSolutionGtNegOne`.
* `Papers.arxiv_2603_10483.integral_ge_of_margin_lt_neg_one`,
  `Papers.arxiv_2603_10483.integral_ge_of_margin_gt_neg_one`: integral transmission lower bound
  under the refracted-ray margin condition and `(A5)`/`(B5)`.
* `Papers.arxiv_2603_10483.exists_shrunk_r_strict_or_margin_lt_neg_one`,
  `Papers.arxiv_2603_10483.exists_shrunk_r_strict_or_margin_gt_neg_one`: existence of a shrunk
  radius $r' \in (0, r_0]$ guaranteeing either strict total transmission above $\mu(\overline{D})$
  or a shrunk refracted-ray margin $\varepsilon' > 0$ with `(A5)`/`(B5)` on $\mathcal{C}_{r'}$.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Radius monotonicity for admissibility and weak solutions -/

/-- Shrinking $r_0$ to any $r' \in (0, r_0]$ preserves `AdmissibleDomainsLtNegOne`. -/
theorem admissibleDomainsLtNegOne_mono_r0 {n : ℕ} {κ τ r₀ r' : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D) (hr'₀ : 0 < r') (hr' : r' ≤ r₀) :
    AdmissibleDomainsLtNegOne κ τ r' Ω D := by
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨hn, hκ, hΩ, hΩ_ne, hfr, hD_c, hD_ne, hD0, hτ0, hτ1, hsep, _, hr0_ub, huniq⟩
  refine (admissibleDomainsLtNegOne_def κ τ r' Ω D).mpr ⟨hn, hκ, hΩ, hΩ_ne, hfr, hD_c, hD_ne,
    hD0, hτ0, hτ1, hsep, hr'₀, hr'.trans_lt hr0_ub,
    (isRayTargetUnique_def Ω D r').mpr fun z hz m hm ↦ ?_⟩
  rw [isRayTargetUnique_def] at huniq
  rcases mem_truncatedCone_iff.mp hz with ⟨x, hx, t, ht0, ht, rfl⟩
  exact huniq _ (mem_truncatedCone_iff.mpr ⟨x, hx, t, ht0, ht.trans hr', rfl⟩) m hm

/-- Enlarging the cone radius $r'$ to $r_0 \ge r'$ preserves `IsWeakSolutionLtNegOne`. -/
theorem isWeakSolutionLtNegOne_mono_r0 {n : ℕ} {κ r₀ r' z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hr' : r' ≤ r₀)
    (hsol : IsWeakSolutionLtNegOne κ r' z₁ z₂ A_par A_perp Ω D f μ ρ) :
    IsWeakSolutionLtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ := by
  rw [isWeakSolutionLtNegOne_def] at hsol ⊢
  refine ⟨isNearFieldRefractorLtNegOne_iff.mpr
    ⟨fun x hx ↦ ⟨((isNearFieldRefractorLtNegOne_iff.mp hsol.1).1 x hx).1,
      ((isNearFieldRefractorLtNegOne_iff.mp hsol.1).1 x hx).2.trans hr'⟩,
      (isNearFieldRefractorLtNegOne_iff.mp hsol.1).2⟩, hsol.2⟩

/-- Shrinking $r_0$ to any $r' \in (0, r_0]$ preserves `AdmissibleDomainsGtNegOne`. -/
theorem admissibleDomainsGtNegOne_mono_r0 {n : ℕ} {κ τ r₀ r' : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D) (hr'₀ : 0 < r') (hr' : r' ≤ r₀) :
    AdmissibleDomainsGtNegOne κ τ r' Ω D := by
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨hn, hκ₁, hκ₀, hΩ, hΩ_ne, hfr, hD_c, hD_ne, hD0, hτ0, hτ1, hsep, _, hr0_ub, huniq⟩
  refine (admissibleDomainsGtNegOne_def κ τ r' Ω D).mpr ⟨hn, hκ₁, hκ₀, hΩ, hΩ_ne, hfr, hD_c, hD_ne,
    hD0, hτ0, hτ1, hsep, hr'₀, hr'.trans_lt hr0_ub,
    (isRayTargetUnique_def Ω D r').mpr fun z hz m hm ↦ ?_⟩
  rw [isRayTargetUnique_def] at huniq
  rcases mem_truncatedCone_iff.mp hz with ⟨x, hx, t, ht0, ht, rfl⟩
  exact huniq _ (mem_truncatedCone_iff.mpr ⟨x, hx, t, ht0, ht.trans hr', rfl⟩) m hm

/-- Enlarging the cone radius $r'$ to $r_0 \ge r'$ preserves `IsWeakSolutionGtNegOne`. -/
theorem isWeakSolutionGtNegOne_mono_r0 {n : ℕ} {κ r₀ r' z₁ z₂ A_par A_perp : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hr' : r' ≤ r₀)
    (hsol : IsWeakSolutionGtNegOne κ r' z₁ z₂ A_par A_perp Ω D f μ ρ) :
    IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ := by
  rw [isWeakSolutionGtNegOne_def] at hsol ⊢
  refine ⟨isNearFieldRefractorGtNegOne_iff.mpr
    ⟨fun x hx ↦ ⟨((isNearFieldRefractorGtNegOne_iff.mp hsol.1).1 x hx).1,
      ((isNearFieldRefractorGtNegOne_iff.mp hsol.1).1 x hx).2.trans hr'⟩,
      (isNearFieldRefractorGtNegOne_iff.mp hsol.1).2⟩, hsol.2⟩

/-! ### Section 2: Shared sphere geometry and ray-angle perturbation lemmas -/

private lemma abs_ray_inner_shrunk_sub_le {n : ℕ} {d₀ r' r : ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} {Q : EuclideanSpace ℝ (Fin n)}
    (hd₀ : 0 < d₀) (hQ : d₀ ≤ ‖Q‖) (hr0 : 0 < r) (hrr' : r ≤ r') (hr'd : r' ≤ d₀ / 2) :
    |⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ -
        ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ| ≤ 4 * r' / d₀ := by
  have hQn : 0 < ‖Q‖ := hd₀.trans_le hQ
  set u := ‖Q‖⁻¹ • Q
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQn.le), inv_mul_cancel₀ hQn.ne']
  set s := r / ‖Q‖
  have hs0 : 0 < s := div_pos hr0 hQn
  have hs_half : s ≤ 1 / 2 := (div_le_div_of_nonneg_right (hrr'.trans hr'd) hQn.le).trans
    ((div_le_iff₀ hQn).mpr (by linarith))
  have hQeq : Q - r • (x : EuclideanSpace ℝ (Fin n)) = ‖Q‖ • (u - s • x.1) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hQn.ne', one_smul, smul_smul,
      mul_div_cancel₀ _ hQn.ne']
  have hd_lb : (1 / 2 : ℝ) ≤ ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖ := by
    have h1 := norm_sub_norm_le u (s • (x : EuclideanSpace ℝ (Fin n)))
    rw [hu, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg hs0.le] at h1
    linarith
  have hdn : ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := by linarith
  have hray : ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
      (Q - r • (x : EuclideanSpace ℝ (Fin n))) =
      ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ • (u - s • x.1) := by
    rw [hQeq, norm_smul, Real.norm_of_nonneg hQn.le, mul_inv, smul_smul, mul_right_comm,
      inv_mul_cancel₀ hQn.ne', one_mul]
  set a := ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫_ℝ
  change |⟪(x : EuclideanSpace ℝ (Fin n)), _⟫_ℝ - a| ≤ _
  rw [hray, real_inner_smul_right, inner_sub_right,
    show ⟪(x : EuclideanSpace ℝ (Fin n)), u⟫_ℝ = a from rfl,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one]
  have ha : |a| ≤ 1 := by
    simpa [a, norm_eq_of_mem_sphere x, hu] using abs_real_inner_le_norm x.1 u
  have hdn_diff : |1 - ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖| ≤ s := by
    simpa [hu, sub_sub_cancel, norm_smul, norm_eq_of_mem_sphere x, Real.norm_of_nonneg hs0.le]
      using abs_norm_sub_norm_le u (u - s • x.1)
  have hnum : |(a - s) - a * ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖| ≤ 2 * s := by
    rw [show (a - s) - a * ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖ =
      a * (1 - ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖) - s by ring]
    calc |a * (1 - ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖) - s|
        ≤ |a * (1 - ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖)| + |s| := abs_sub _ _
      _ = |a| * |1 - ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖| + s := by
          rw [abs_mul, abs_of_pos hs0]
      _ ≤ 1 * s + s := add_le_add (mul_le_mul ha hdn_diff (abs_nonneg _) zero_le_one) le_rfl
      _ = 2 * s := by ring
  have hd_pos : 0 < ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖ := by linarith
  have hdiff : |‖u - s • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ * (a - s) - a| ≤ 4 * s := by
    rw [show ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ * (a - s) - a =
      ((a - s) - a * ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖) /
        ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖ by field_simp [hdn],
      abs_div, abs_of_pos hd_pos]
    calc |(a - s) - a * ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖| /
          ‖u - s • (x : EuclideanSpace ℝ (Fin n))‖
        ≤ (2 * s) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hd_lb
      _ = 4 * s := by ring
  have hs_le : 4 * s ≤ 4 * r' / d₀ := by
    dsimp [s]; rw [mul_div_assoc']
    exact div_le_div₀ (mul_nonneg (by norm_num) (hr0.le.trans hrr'))
      (mul_le_mul_of_nonneg_left hrr' (by norm_num)) hd₀ hQ
  exact hdiff.trans hs_le

private lemma ray_inner_shrunk_sub_le {n : ℕ} {d₀ r' r : ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} {Q : EuclideanSpace ℝ (Fin n)}
    (hd₀ : 0 < d₀) (hQ : d₀ ≤ ‖Q‖) (hr0 : 0 < r) (hrr' : r ≤ r') (hr'd : r' ≤ d₀ / 2) :
    ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ - 4 * r' / d₀ ≤
      ⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ := by
  have h := (abs_le.mp (abs_ray_inner_shrunk_sub_le (x := x) hd₀ hQ hr0 hrr' hr'd)).1
  linarith

private lemma sphere_open_strict_inner_subball_at {n : ℕ} {t₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hD_ne : (closure D).Nonempty)
    (hD0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ closure D) (ht₀_gt : -1 < t₀)
    (ht₀_le : ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
      t₀ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ)
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hx₀ : x₀ ∈ Ω) :
    t₀ < 1 ∧ ∀ Q ∈ closure D, t₀ < ⟪(x₀ : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ := by
  have ⟨Q₁, hQ₁⟩ := hD_ne
  have hQ₁_ne : Q₁ ≠ 0 := fun h ↦ hD0 (h ▸ hQ₁)
  set u₁ := ‖Q₁‖⁻¹ • Q₁
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hQ₁_ne)]
  have ht₀_lt : t₀ < 1 := by
    have hle1 : t₀ ≤ 1 := (ht₀_le x₀ (subset_closure hx₀) Q₁ hQ₁).trans
      ((real_inner_le_norm x₀.1 u₁).trans_eq (by rw [norm_eq_of_mem_sphere x₀, hu₁, mul_one]))
    refine lt_of_le_of_ne hle1 fun h1 ↦ ?_
    have hsub : Ω ⊆ {x | ⟪(x : EuclideanSpace ℝ (Fin n)), u₁⟫_ℝ = 1} := fun x hx ↦
      le_antisymm ((real_inner_le_norm x.1 u₁).trans_eq
        (by rw [norm_eq_of_mem_sphere x, hu₁, mul_one])) (h1 ▸ ht₀_le x (subset_closure hx) Q₁ hQ₁)
    have h0 := measure_mono_null hsub
      (toSphere_hyperplane_eq_zero hn (norm_pos_iff.mp (by rw [hu₁]; exact one_pos)) 1)
    exact (toSphere_pos_of_isOpen_nonempty (by omega) hΩ ⟨x₀, hx₀⟩).ne' h0
  have hstrict : ∀ Q ∈ closure D, t₀ < ⟪(x₀ : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ := by
    intro Q hQ
    refine lt_of_le_of_ne (ht₀_le x₀ (subset_closure hx₀) Q hQ) fun heq ↦ ?_
    have hQ_ne : Q ≠ 0 := fun h ↦ hD0 (h ▸ hQ)
    let u := ‖Q‖⁻¹ • Q
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hQ_ne)]
    have hxu : ⟪(x₀ : EuclideanSpace ℝ (Fin n)), u⟫_ℝ = t₀ := heq.symm
    have hux : ⟪u, (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ = t₀ := by rw [real_inner_comm]; exact hxu
    let v := u - t₀ • (x₀ : EuclideanSpace ℝ (Fin n))
    have hx₀_self : ⟪(x₀ : EuclideanSpace ℝ (Fin n)), x₀.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x₀, one_pow]
    have hxv : ⟪(x₀ : EuclideanSpace ℝ (Fin n)), v⟫_ℝ = 0 := by
      change ⟪(x₀ : EuclideanSpace ℝ (Fin n)), u - t₀ • (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0
      rw [inner_sub_right x₀.1 u (t₀ • x₀.1), real_inner_smul_right x₀.1 x₀.1 t₀,
        hx₀_self, mul_one, hxu, sub_self]
    have hv_sq : ‖v‖ ^ 2 = 1 - t₀ ^ 2 := by
      change ‖u - t₀ • (x₀ : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 - t₀ ^ 2
      rw [norm_sub_sq_real, hu, one_pow, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x₀,
        mul_one, sq_abs, real_inner_smul_right u x₀.1 t₀, hux]; ring
    have hv_pos : 0 < ‖v‖ ^ 2 := by rw [hv_sq]; nlinarith
    have hvu : ⟪v, u⟫_ℝ = ‖v‖ ^ 2 := by
      change ⟪u - t₀ • (x₀ : EuclideanSpace ℝ (Fin n)), u⟫_ℝ = ‖v‖ ^ 2
      rw [inner_sub_left, real_inner_smul_left x₀.1 u t₀, hxu, real_inner_self_eq_norm_sq,
        hu, one_pow, hv_sq]
      ring
    have hw_sq_fn : ∀ s : ℝ, ‖x₀.1 - s • v‖ ^ 2 = 1 + s ^ 2 * ‖v‖ ^ 2 := fun s ↦ by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere x₀, one_pow, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, real_inner_smul_right, hxv, mul_zero]; ring
    have hw_ne_fn : ∀ s : ℝ, ‖x₀.1 - s • v‖ ≠ 0 := fun s h0 ↦ by
      have h1 := hw_sq_fn s
      rw [h0, zero_pow two_ne_zero] at h1
      nlinarith [sq_nonneg s, sq_nonneg ‖v‖]
    let γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun s ↦
      ⟨‖x₀.1 - s • v‖⁻¹ • (x₀.1 - s • v), by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        exact inv_mul_cancel₀ (hw_ne_fn s)⟩
    have hγ0 : γ 0 = x₀ := by ext; simp [γ, norm_eq_of_mem_sphere x₀]
    have hγ_cont : Continuous γ := Continuous.subtype_mk
      (((continuous_const.sub (continuous_id.smul continuous_const)).norm.inv₀ hw_ne_fn).smul
        (continuous_const.sub (continuous_id.smul continuous_const))) _
    obtain ⟨r_Ω, hr_Ω, hr_Ω_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    obtain ⟨s₁, hs₁, hmem⟩ := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := 0)) r_Ω hr_Ω
    let s : ℝ := if 0 ≤ t₀ then s₁ / 2 else min (s₁ / 2) (-1 / t₀)
    have hs_pos : 0 < s := by
      dsimp [s]; split_ifs with h0
      · exact half_pos hs₁
      · exact lt_min (half_pos hs₁) (div_pos_of_neg_of_neg (by norm_num) (not_le.mp h0))
    have hs_lt : dist s 0 < s₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      dsimp [s]; split_ifs <;> linarith [min_le_left (s₁ / 2) (-1 / t₀)]
    have hγs_Ω : γ s ∈ Ω := by
      have hdist_s := hmem hs_lt
      rw [hγ0] at hdist_s
      exact hr_Ω_sub hdist_s
    have hge_s := ht₀_le (γ s) (subset_closure hγs_Ω) Q hQ
    have hw_sq := hw_sq_fn s
    have hw_ge_1 : 1 ≤ ‖x₀.1 - s • v‖ := by
      have : 1 ≤ ‖x₀.1 - s • v‖ ^ 2 := by
        rw [hw_sq]; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg s) (sq_nonneg ‖v‖))
      nlinarith [norm_nonneg (x₀.1 - s • v)]
    have hw_pos : 0 < ‖x₀.1 - s • v‖ := by linarith
    have hγs_inner : ⟪(γ s : EuclideanSpace ℝ (Fin n)), u⟫_ℝ =
        (t₀ - s * ‖v‖ ^ 2) / ‖x₀.1 - s • v‖ := by
      dsimp [γ]
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hxu, hvu, inv_mul_eq_div]
    change t₀ ≤ ⟪(γ s : EuclideanSpace ℝ (Fin n)), u⟫_ℝ at hge_s
    rw [hγs_inner, le_div_iff₀ hw_pos] at hge_s
    by_cases h0 : 0 ≤ t₀
    · have : t₀ * ‖x₀.1 - s • v‖ ≥ t₀ := le_mul_of_one_le_right h0 hw_ge_1
      nlinarith
    · have ht_neg : t₀ < 0 := not_le.mp h0
      have hs_bound : s * t₀ ^ 2 ≤ -t₀ := by
        have h1 : s ≤ -1 / t₀ := by dsimp [s]; split_ifs; exact min_le_right _ _
        calc s * t₀ ^ 2 ≤ (-1 / t₀) * t₀ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t₀)
          _ = -t₀ := by field_simp [ht_neg.ne]
      have hsq_gt : (-t₀ * ‖x₀.1 - s • v‖) ^ 2 < (s * ‖v‖ ^ 2 - t₀) ^ 2 := by
        rw [mul_pow, hw_sq, neg_sq]
        have hid : (s * ‖v‖ ^ 2 - t₀) ^ 2 - t₀ ^ 2 * (1 + s ^ 2 * ‖v‖ ^ 2) =
            s * ‖v‖ ^ 2 * (s * ‖v‖ ^ 2 + (-2 * t₀ - s * t₀ ^ 2)) := by
          rw [hv_sq]; ring
        have hfac : 0 < s * ‖v‖ ^ 2 + (-2 * t₀ - s * t₀ ^ 2) := by
          nlinarith [mul_pos hs_pos hv_pos]
        linarith [mul_pos (mul_pos hs_pos hv_pos) hfac]
      have hle : s * ‖v‖ ^ 2 - t₀ ≤ -t₀ * ‖x₀.1 - s • v‖ := by linarith
      nlinarith [mul_pos hs_pos hv_pos, show (0 : ℝ) < -t₀ by linarith]
  exact ⟨ht₀_lt, hstrict⟩

private lemma sphere_open_strict_inner_subball {n : ℕ} {t₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hD_comp : IsCompact (closure D)) (hD_ne : (closure D).Nonempty)
    (hD0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ closure D) (ht₀_gt : -1 < t₀)
    (ht₀_le : ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
      t₀ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ) :
    t₀ < 1 ∧ ∃ U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), ∃ δ₁ > 0,
      IsOpen U ∧ U.Nonempty ∧ U ⊆ closure Ω ∧
      ∀ x ∈ U, ∀ Q ∈ closure D, t₀ + δ₁ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨ht₀_lt, hstrict⟩ :=
    sphere_open_strict_inner_subball_at hn hΩ hD_ne hD0 ht₀_gt ht₀_le hx₀
  have hcont_Q : ContinuousOn (fun Q : EuclideanSpace ℝ (Fin n) ↦
      ⟪(x₀ : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ) (closure D) :=
    continuousOn_const.inner ((continuous_norm.continuousOn.inv₀
      (fun Q hQ ↦ norm_ne_zero_iff.mpr fun h ↦ hD0 (h ▸ hQ))).smul continuousOn_id)
  obtain ⟨Q_min, hQ_min_mem, hQ_min⟩ := hD_comp.exists_isMinOn hD_ne hcont_Q
  set m₀ := ⟪(x₀ : EuclideanSpace ℝ (Fin n)), ‖Q_min‖⁻¹ • Q_min⟫_ℝ
  have hm₀_gt : t₀ < m₀ := hstrict Q_min hQ_min_mem
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  set δ₁ := min r₁ ((m₀ - t₀) / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hr₁_pos (by linarith)
  refine ⟨ht₀_lt, Metric.ball x₀ δ₁, δ₁, hδ₁_pos, Metric.isOpen_ball,
    ⟨x₀, Metric.mem_ball_self hδ₁_pos⟩,
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hr₁_sub.trans subset_closure), ?_⟩
  intro x hx Q hQ
  have hQ_ne : Q ≠ 0 := fun h ↦ hD0 (h ▸ hQ)
  set u := ‖Q‖⁻¹ • Q
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hQ_ne)]
  have hdist : ⟪(x₀ : EuclideanSpace ℝ (Fin n)) - x.1, u⟫_ℝ ≤ dist x x₀ := by
    calc ⟪(x₀ : EuclideanSpace ℝ (Fin n)) - x.1, u⟫_ℝ
        ≤ ‖x₀.1 - x.1‖ * ‖u‖ := real_inner_le_norm _ _
      _ = dist x x₀ := by rw [hu, mul_one, ← dist_eq_norm, ← Subtype.dist_eq, dist_comm]
  have hm₀_le : m₀ ≤ ⟪(x₀ : EuclideanSpace ℝ (Fin n)), u⟫_ℝ := hQ_min hQ
  have hsub : ⟪(x₀ : EuclideanSpace ℝ (Fin n)) - x.1, u⟫_ℝ =
      ⟪x₀.1, u⟫_ℝ - ⟪x.1, u⟫_ℝ := inner_sub_left _ _ _
  have hx_lt : dist x x₀ < δ₁ := Metric.mem_ball.mp hx
  linarith [min_le_right r₁ ((m₀ - t₀) / 2)]

/-! ### Section 3: Fresnel continuity, monotonicity, and drop helpers -/

private lemma continuousAt_fresnelUpperBound_of_lt_neg_one {κ z₁ z₂ A_par A_perp t : ℝ}
    (hκ : κ < -1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (ht : t ∈ Set.Icc κ⁻¹ 1) :
    ContinuousAt (fresnelUpperBound κ z₁ z₂ A_par A_perp) t := by
  have hσ : 0 < z₂ / z₁ := div_pos hz₂ hz₁
  have hp : z₂ / z₁ - κ + (1 - κ * (z₂ / z₁)) * t ≠ 0 :=
    (fresnelP_denom_pos_of_lt_neg_one hσ hκ ht).ne'
  have hq : 1 - κ * (z₂ / z₁) + (z₂ / z₁ - κ) * t ≠ 0 :=
    (fresnelQ_denom_pos_of_lt_neg_one hσ hκ ht).ne'
  change ContinuousAt (fun s ↦ fresnelUpperBound κ z₁ z₂ A_par A_perp s) t
  simp_rw [fresnelUpperBound_def, fresnelP_def, fresnelQ_def]
  exact (((((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hp).pow 2).max
    continuousAt_const).mul continuousAt_const).add
    (((((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hq).pow 2).max
      continuousAt_const).mul continuousAt_const)

private lemma continuousAt_fresnelUpperBound_of_gt_neg_one {κ z₁ z₂ A_par A_perp t : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (ht : t ∈ Set.Icc κ 1) :
    ContinuousAt (fresnelUpperBound κ z₁ z₂ A_par A_perp) t := by
  have hσ : 0 < z₂ / z₁ := div_pos hz₂ hz₁
  have hp : z₂ / z₁ - κ + (1 - κ * (z₂ / z₁)) * t ≠ 0 :=
    (fresnelP_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ ht).ne'
  have hq : 1 - κ * (z₂ / z₁) + (z₂ / z₁ - κ) * t ≠ 0 :=
    (fresnelQ_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ ht).ne'
  change ContinuousAt (fun s ↦ fresnelUpperBound κ z₁ z₂ A_par A_perp s) t
  simp_rw [fresnelUpperBound_def, fresnelP_def, fresnelQ_def]
  exact (((((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hp).pow 2).max
    continuousAt_const).mul continuousAt_const).add
    (((((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hq).pow 2).max
      continuousAt_const).mul continuousAt_const)

private lemma max_sq_antitoneOn {f : ℝ → ℝ} {a₀ : ℝ} (ha₀ : a₀ ≤ 1)
    (hf : StrictMonoOn f (Set.Icc a₀ 1) ∨ StrictAntiOn f (Set.Icc a₀ 1)) :
    AntitoneOn (fun t ↦ max (f t ^ 2) (f 1 ^ 2)) (Set.Icc a₀ 1) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have h1_mem : (1 : ℝ) ∈ Set.Icc a₀ 1 := ⟨ha₀, le_rfl⟩
  rcases hf with hf | hf
  · by_cases hsign : f t₂ ≤ 0
    · have : f t₂ ^ 2 ≤ f t₁ ^ 2 := by nlinarith [hf.monotoneOn ht₁ ht₂ h12]
      exact max_le (this.trans (le_max_left _ _)) (le_max_right _ _)
    · have : f t₂ ^ 2 ≤ f 1 ^ 2 := by nlinarith [hf.monotoneOn ht₂ h1_mem ht₂.2]
      exact max_le (this.trans (le_max_right _ _)) (le_max_right _ _)
  · by_cases hsign : 0 ≤ f t₂
    · have : f t₂ ^ 2 ≤ f t₁ ^ 2 := by nlinarith [hf.antitoneOn ht₁ ht₂ h12]
      exact max_le (this.trans (le_max_left _ _)) (le_max_right _ _)
    · have : f t₂ ^ 2 ≤ f 1 ^ 2 := by nlinarith [hf.antitoneOn ht₂ h1_mem ht₂.2]
      exact max_le (this.trans (le_max_right _ _)) (le_max_right _ _)

private lemma antitoneOn_fresnelUpperBound_of_mono_or_anti {a₀ κ z₁ z₂ A_par A_perp : ℝ}
    (ha₀ : a₀ ≤ 1)
    (hp : StrictMonoOn (fresnelP κ (z₂ / z₁)) (Set.Icc a₀ 1) ∨
      StrictAntiOn (fresnelP κ (z₂ / z₁)) (Set.Icc a₀ 1))
    (hq : StrictMonoOn (fresnelQ κ (z₂ / z₁)) (Set.Icc a₀ 1) ∨
      StrictAntiOn (fresnelQ κ (z₂ / z₁)) (Set.Icc a₀ 1)) :
    AntitoneOn (fresnelUpperBound κ z₁ z₂ A_par A_perp) (Set.Icc a₀ 1) := by
  intro t₁ ht₁ t₂ ht₂ h12
  simp_rw [fresnelUpperBound_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (max_sq_antitoneOn ha₀ hp ht₁ ht₂ h12) (by positivity))
    (mul_le_mul_of_nonneg_right (max_sq_antitoneOn ha₀ hq ht₁ ht₂ h12) (by positivity))

private lemma fresnel_r1_lt_cases {p q : ℝ → ℝ} {α β t₀ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hlt : p 1 ^ 2 * α + q 1 ^ 2 * β <
      max (p t₀ ^ 2) (p 1 ^ 2) * α + max (q t₀ ^ 2) (q 1 ^ 2) * β) :
    (0 < α ∧ p 1 ^ 2 < p t₀ ^ 2) ∨ (0 < β ∧ q 1 ^ 2 < q t₀ ^ 2) := by
  by_contra hnot; push Not at hnot
  have h1 : max (p t₀ ^ 2) (p 1 ^ 2) * α + max (q t₀ ^ 2) (q 1 ^ 2) * β ≤
      p 1 ^ 2 * α + q 1 ^ 2 * β := by
    refine add_le_add ?_ ?_
    · by_cases ha : α = 0
      · rw [ha, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right
          (max_le (hnot.1 (lt_of_le_of_ne hα (Ne.symm ha))) le_rfl) hα
    · by_cases hb : β = 0
      · rw [hb, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right
          (max_le (hnot.2 (lt_of_le_of_ne hβ (Ne.symm hb))) le_rfl) hβ
  linarith

private lemma fresnel_left_sq_le_right {a₁ b₁ a₂ b₂ α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hge : max a₁ a₂ * α + max b₁ b₂ * β ≤ a₂ * α + b₂ * β) :
    (α ≠ 0 → a₁ ≤ a₂) ∧ (β ≠ 0 → b₁ ≤ b₂) := by
  constructor
  · intro ha; by_contra hnot; push Not at hnot
    have h1 := mul_lt_mul_of_pos_right hnot (lt_of_le_of_ne hα (Ne.symm ha))
    have h2 : a₁ * α ≤ max a₁ a₂ * α := mul_le_mul_of_nonneg_right (le_max_left _ _) hα
    have h3 : b₂ * β ≤ max b₁ b₂ * β := mul_le_mul_of_nonneg_right (le_max_right _ _) hβ
    linarith
  · intro hb; by_contra hnot; push Not at hnot
    have h1 := mul_lt_mul_of_pos_right hnot (lt_of_le_of_ne hβ (Ne.symm hb))
    have h2 : b₁ * β ≤ max b₁ b₂ * β := mul_le_mul_of_nonneg_right (le_max_left _ _) hβ
    have h3 : a₂ * α ≤ max a₁ a₂ * α := mul_le_mul_of_nonneg_right (le_max_right _ _) hα
    linarith

private lemma exists_left_sq_le_of_lt {f : ℝ → ℝ} {a₀ t₀ : ℝ}
    (ha₀ : a₀ < t₀) (hfc : ContinuousAt f t₀) (hsq : f t₀ ^ 2 < f 1 ^ 2) :
    ∃ η ∈ Set.Ioo 0 (t₀ - a₀), f (t₀ - η) ^ 2 ≤ f 1 ^ 2 := by
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp (hfc.pow 2) (f 1 ^ 2 - f t₀ ^ 2)
    (sub_pos.mpr hsq)
  have hm : 0 < min (t₀ - a₀) r := lt_min (sub_pos.mpr ha₀) hr0
  refine ⟨min (t₀ - a₀) r / 2, ⟨half_pos hm, by linarith [min_le_left (t₀ - a₀) r]⟩, ?_⟩
  have hd : dist (t₀ - min (t₀ - a₀) r / 2) t₀ < r := by
    rw [Real.dist_eq, show t₀ - min (t₀ - a₀) r / 2 - t₀ = -(min (t₀ - a₀) r / 2) by ring,
      abs_neg, abs_of_pos (half_pos hm)]
    exact (half_lt_self hm).trans_le (min_le_right _ _)
  have hsub := hr hd
  dsimp only [Pi.pow_apply] at hsub
  linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hsub)).2]

private lemma fresnelUpperBound_drop_lt_neg_one {κ z₁ z₂ A_par A_perp t₀ : ℝ}
    (hκ : κ < -1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (ht₀_lb : κ⁻¹ < t₀) (ht₀_ub : t₀ < 1) :
    (fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 <
        fresnelUpperBound κ z₁ z₂ A_par A_perp t₀ →
      ∃ δ₂ ∈ Set.Ioo 0 (1 - t₀), ∀ δ ∈ Set.Ioo 0 δ₂,
        fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ + δ) <
          fresnelUpperBound κ z₁ z₂ A_par A_perp t₀) ∧
    (fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t₀ <
        fresnelUpperBound κ z₁ z₂ A_par A_perp t₀ →
      fresnelUpperBound κ z₁ z₂ A_par A_perp t₀ ≤
        fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 →
      ∃ η ∈ Set.Ioo 0 (t₀ - κ⁻¹),
        fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ - η) =
          fresnelUpperBound κ z₁ z₂ A_par A_perp t₀) := by
  set σ := z₂ / z₁
  set α := A_par ^ 2 / (A_par ^ 2 + A_perp ^ 2)
  set β := A_perp ^ 2 / (A_par ^ 2 + A_perp ^ 2)
  have hσ : 0 < σ := div_pos hz₂ hz₁
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hp_mono := strictMonoOn_fresnelP_of_lt_neg_one hσ hκ
  have hq_mono := strictMonoOn_fresnelQ_of_lt_neg_one hσ hκ
  have ht₀_mem : t₀ ∈ Set.Icc κ⁻¹ 1 := ⟨ht₀_lb.le, ht₀_ub.le⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc κ⁻¹ 1 := ⟨ht₀_lb.le.trans ht₀_ub.le, le_rfl⟩
  have hp_cont : ContinuousAt (fresnelP κ σ) t₀ := by
    change ContinuousAt (fun s ↦ fresnelP κ σ s) t₀
    simp_rw [fresnelP_def]
    exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (fresnelP_denom_pos_of_lt_neg_one hσ hκ ht₀_mem).ne'
  have hq_cont : ContinuousAt (fresnelQ κ σ) t₀ := by
    change ContinuousAt (fun s ↦ fresnelQ κ σ s) t₀
    simp_rw [fresnelQ_def]
    exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (fresnelQ_denom_pos_of_lt_neg_one hσ hκ ht₀_mem).ne'
  have hr_eq : ∀ t, fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t =
      fresnelP κ σ t ^ 2 * α + fresnelQ κ σ t ^ 2 * β := fun t ↦ by
    rw [fresnelReflectionCoeff_eq_fresnelPsi hz₁.ne', fresnelPsi_def]
  constructor
  · intro hlt
    rw [hr_eq, fresnelUpperBound_def] at hlt
    have hcases := fresnel_r1_lt_cases hα hβ hlt
    have hdrop_fn : ∀ {f : ℝ → ℝ} {c : ℝ}, StrictMonoOn f (Set.Icc κ⁻¹ 1) → ContinuousAt f t₀ →
        0 < c → f 1 ^ 2 < f t₀ ^ 2 →
        ∃ δ₂ ∈ Set.Ioo 0 (1 - t₀), ∀ δ ∈ Set.Ioo 0 δ₂,
          max (f (t₀ + δ) ^ 2) (f 1 ^ 2) * c < max (f t₀ ^ 2) (f 1 ^ 2) * c := by
      intro f c hf hfc hc hsq
      have hf_neg : f t₀ < 0 := by
        by_contra hnn; push Not at hnn
        exact hsq.not_ge (sq_le_sq' (by linarith [hf ht₀_mem h1_mem ht₀_ub])
          (hf ht₀_mem h1_mem ht₀_ub).le)
      obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hfc (-f t₀) (by linarith)
      refine ⟨min ((1 - t₀) / 2) r,
        ⟨lt_min (half_pos (sub_pos.mpr ht₀_ub)) hr0,
          (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr ht₀_ub))⟩,
        fun δ hδ ↦ ?_⟩
      have hmem : t₀ + δ ∈ Set.Icc κ⁻¹ 1 := ⟨by linarith [ht₀_lb, hδ.1],
        by linarith [hδ.2.trans_le (min_le_left ((1 - t₀) / 2) r), ht₀_ub]⟩
      have hlt_0 : f (t₀ + δ) < 0 := by
        have := hr (show dist (t₀ + δ) t₀ < r by
          simpa [Real.dist_eq, abs_of_pos hδ.1] using hδ.2.trans_le (min_le_right _ _))
        linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ this)).2]
      have hinc : f t₀ < f (t₀ + δ) := hf ht₀_mem hmem (by linarith [hδ.1])
      have hsq_lt : f (t₀ + δ) ^ 2 < f t₀ ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_right ((max_lt hsq_lt hsq).trans_le (le_max_left _ _)) hc
    rcases hcases with ⟨ha, hpa⟩ | ⟨hb, hqb⟩
    · obtain ⟨δ₂, hδ₂, hdrop⟩ := hdrop_fn hp_mono hp_cont ha hpa
      refine ⟨δ₂, hδ₂, fun δ hδ ↦ ?_⟩
      have hmem : t₀ + δ ∈ Set.Icc κ⁻¹ 1 :=
        ⟨by linarith [ht₀_lb, hδ.1], by linarith [hδ.2.trans hδ₂.2]⟩
      have hq_le := mul_le_mul_of_nonneg_right
        (max_sq_antitoneOn (ht₀_lb.le.trans ht₀_ub.le) (Or.inl hq_mono)
          ht₀_mem hmem (by linarith [hδ.1])) hβ
      simp only [fresnelUpperBound_def]
      exact add_lt_add_of_lt_of_le (hdrop δ hδ) hq_le
    · obtain ⟨δ₂, hδ₂, hdrop⟩ := hdrop_fn hq_mono hq_cont hb hqb
      refine ⟨δ₂, hδ₂, fun δ hδ ↦ ?_⟩
      have hmem : t₀ + δ ∈ Set.Icc κ⁻¹ 1 :=
        ⟨by linarith [ht₀_lb, hδ.1], by linarith [hδ.2.trans hδ₂.2]⟩
      have hp_le := mul_le_mul_of_nonneg_right
        (max_sq_antitoneOn (ht₀_lb.le.trans ht₀_ub.le) (Or.inl hp_mono)
          ht₀_mem hmem (by linarith [hδ.1])) hα
      simp only [fresnelUpperBound_def]
      exact add_lt_add_of_le_of_lt hp_le (hdrop δ hδ)
  · intro hlt hge
    rw [hr_eq, fresnelUpperBound_def] at hlt hge
    dsimp only [σ, α, β] at hlt hge
    obtain ⟨hp_le_1, hq_le_1⟩ := fresnel_left_sq_le_right hα hβ hge
    rcases lt_trichotomy σ 1 with hσ_lt | hσ_eq | hσ_gt
    · have hp1 : fresnelP κ σ 1 < 0 := by
        rw [fresnelP_def]
        exact div_neg_of_neg_of_pos (by nlinarith)
          (fresnelP_denom_pos_of_lt_neg_one hσ hκ h1_mem)
      have hp_gt : fresnelP κ σ 1 ^ 2 < fresnelP κ σ t₀ ^ 2 := by
        have := hp_mono ht₀_mem h1_mem ht₀_ub; nlinarith
      have ha0 : α = 0 := by by_contra ha; linarith [hp_le_1 ha]
      have hAp0 : A_par = 0 := by
        simp only [α] at ha0
        exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp ha0).resolve_right hA.ne')
      have hqb0 : β = 1 := by
        dsimp only [β]; rw [hAp0, zero_pow two_ne_zero, zero_add, div_self]
        nlinarith [show 0 < 0 ^ 2 + A_perp ^ 2 by nlinarith [hA]]
      have hq_le_1' : fresnelQ κ σ t₀ ^ 2 ≤ fresnelQ κ σ 1 ^ 2 :=
        hq_le_1 (by rw [hqb0]; exact one_ne_zero)
      have hq_lt : fresnelQ κ σ t₀ ^ 2 < fresnelQ κ σ 1 ^ 2 := by
        dsimp only [σ, α, β] at hqb0 ha0
        rw [ha0, mul_zero, zero_add, hqb0, mul_one] at hlt
        exact hlt.trans_le (by
          dsimp only [σ]
          rw [mul_zero, zero_add, mul_one, max_eq_right hq_le_1'])
      obtain ⟨η, hη, hqη⟩ := exists_left_sq_le_of_lt ht₀_lb hq_cont hq_lt
      refine ⟨η, hη, ?_⟩
      simp only [fresnelUpperBound_def]
      change max (fresnelP κ σ (t₀ - η) ^ 2) (fresnelP κ σ 1 ^ 2) * α +
          max (fresnelQ κ σ (t₀ - η) ^ 2) (fresnelQ κ σ 1 ^ 2) * β =
        max (fresnelP κ σ t₀ ^ 2) (fresnelP κ σ 1 ^ 2) * α +
          max (fresnelQ κ σ t₀ ^ 2) (fresnelQ κ σ 1 ^ 2) * β
      rw [ha0, hqb0, mul_zero, zero_add, mul_one, mul_zero, zero_add, mul_one,
        max_eq_right hqη, max_eq_right hq_le_1']
    · have hp1 : fresnelP κ σ 1 = 0 := by rw [fresnelP_def, hσ_eq]; ring
      have hq1 : fresnelQ κ σ 1 = 0 := by rw [fresnelQ_def, hσ_eq]; ring
      have hp_ne : fresnelP κ σ t₀ ≠ 0 :=
        fun h0 ↦ (hp_mono ht₀_mem h1_mem ht₀_ub).ne (h0.trans hp1.symm)
      have hq_ne : fresnelQ κ σ t₀ ≠ 0 :=
        fun h0 ↦ (hq_mono ht₀_mem h1_mem ht₀_ub).ne (h0.trans hq1.symm)
      exfalso
      rcases (by by_contra hn; push Not at hn; exact hA.not_ge (by nlinarith [hn.1, hn.2]) :
          A_par ≠ 0 ∨ A_perp ≠ 0) with ha | hb
      · have hpos : 0 < α := div_pos (sq_pos_of_ne_zero ha) hA
        have h1 := hp_le_1 hpos.ne'
        rw [hp1] at h1; linarith [sq_pos_of_ne_zero hp_ne]
      · have hpos : 0 < β := div_pos (sq_pos_of_ne_zero hb) hA
        have h1 := hq_le_1 hpos.ne'
        rw [hq1] at h1; linarith [sq_pos_of_ne_zero hq_ne]
    · have hq1 : fresnelQ κ σ 1 < 0 := by
        rw [fresnelQ_def]
        exact div_neg_of_neg_of_pos (by nlinarith)
          (fresnelQ_denom_pos_of_lt_neg_one hσ hκ h1_mem)
      have hq_gt : fresnelQ κ σ 1 ^ 2 < fresnelQ κ σ t₀ ^ 2 := by
        have := hq_mono ht₀_mem h1_mem ht₀_ub; nlinarith
      have hb0 : β = 0 := by by_contra hb; linarith [hq_le_1 hb]
      have hAq0 : A_perp = 0 := by
        simp only [β] at hb0
        exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hb0).resolve_right hA.ne')
      have ha1 : α = 1 := by
        dsimp only [α]; rw [hAq0, zero_pow two_ne_zero, add_zero, div_self]
        nlinarith [show 0 < A_par ^ 2 + 0 ^ 2 by nlinarith [hA]]
      have hp_le_1' : fresnelP κ σ t₀ ^ 2 ≤ fresnelP κ σ 1 ^ 2 :=
        hp_le_1 (by rw [ha1]; exact one_ne_zero)
      have hp_lt : fresnelP κ σ t₀ ^ 2 < fresnelP κ σ 1 ^ 2 := by
        dsimp only [σ, α, β] at ha1 hb0
        rw [hb0, mul_zero, add_zero, ha1, mul_one] at hlt
        exact hlt.trans_le (by
          dsimp only [σ]
          rw [mul_zero, add_zero, mul_one, max_eq_right hp_le_1'])
      obtain ⟨η, hη, hpη⟩ := exists_left_sq_le_of_lt ht₀_lb hp_cont hp_lt
      refine ⟨η, hη, ?_⟩
      simp only [fresnelUpperBound_def]
      change max (fresnelP κ σ (t₀ - η) ^ 2) (fresnelP κ σ 1 ^ 2) * α +
          max (fresnelQ κ σ (t₀ - η) ^ 2) (fresnelQ κ σ 1 ^ 2) * β =
        max (fresnelP κ σ t₀ ^ 2) (fresnelP κ σ 1 ^ 2) * α +
          max (fresnelQ κ σ t₀ ^ 2) (fresnelQ κ σ 1 ^ 2) * β
      rw [hb0, ha1, mul_zero, add_zero, mul_one, mul_zero, add_zero, mul_one,
        max_eq_right hpη, max_eq_right hp_le_1']

private lemma fresnelUpperBound_drop_gt_neg_one {κ z₁ z₂ A_par A_perp t₀ : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hA : 0 < A_par ^ 2 + A_perp ^ 2) (ht₀_lb : κ < t₀) (ht₀_ub : t₀ < 1) :
    (fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 <
        fresnelUpperBound κ z₁ z₂ A_par A_perp t₀ →
      ∃ δ₂ ∈ Set.Ioo 0 (1 - t₀), ∀ δ ∈ Set.Ioo 0 δ₂,
        fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ + δ) <
          fresnelUpperBound κ z₁ z₂ A_par A_perp t₀) ∧
    (fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t₀ <
        fresnelUpperBound κ z₁ z₂ A_par A_perp t₀ →
      fresnelUpperBound κ z₁ z₂ A_par A_perp t₀ ≤
        fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 →
      ∃ η ∈ Set.Ioo 0 (t₀ - κ),
        fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ - η) =
          fresnelUpperBound κ z₁ z₂ A_par A_perp t₀) := by
  set σ := z₂ / z₁
  set α := A_par ^ 2 / (A_par ^ 2 + A_perp ^ 2)
  set β := A_perp ^ 2 / (A_par ^ 2 + A_perp ^ 2)
  have hσ : 0 < σ := div_pos hz₂ hz₁
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hp_anti := strictAntiOn_fresnelP_of_gt_neg_one hσ hκ₁ hκ₀
  have hq_anti := strictAntiOn_fresnelQ_of_gt_neg_one hσ hκ₁ hκ₀
  have ht₀_mem : t₀ ∈ Set.Icc κ 1 := ⟨ht₀_lb.le, ht₀_ub.le⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc κ 1 := ⟨ht₀_lb.le.trans ht₀_ub.le, le_rfl⟩
  have hp_cont : ContinuousAt (fresnelP κ σ) t₀ := by
    change ContinuousAt (fun s ↦ fresnelP κ σ s) t₀
    simp_rw [fresnelP_def]
    exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (fresnelP_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ ht₀_mem).ne'
  have hq_cont : ContinuousAt (fresnelQ κ σ) t₀ := by
    change ContinuousAt (fun s ↦ fresnelQ κ σ s) t₀
    simp_rw [fresnelQ_def]
    exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (fresnelQ_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ ht₀_mem).ne'
  have hr_eq : ∀ t, fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t =
      fresnelP κ σ t ^ 2 * α + fresnelQ κ σ t ^ 2 * β := fun t ↦ by
    rw [fresnelReflectionCoeff_eq_fresnelPsi hz₁.ne', fresnelPsi_def]
  constructor
  · intro hlt
    rw [hr_eq, fresnelUpperBound_def] at hlt
    have hcases := fresnel_r1_lt_cases hα hβ hlt
    have hdrop_fn : ∀ {f : ℝ → ℝ} {c : ℝ}, StrictAntiOn f (Set.Icc κ 1) → ContinuousAt f t₀ →
        0 < c → f 1 ^ 2 < f t₀ ^ 2 →
        ∃ δ₂ ∈ Set.Ioo 0 (1 - t₀), ∀ δ ∈ Set.Ioo 0 δ₂,
          max (f (t₀ + δ) ^ 2) (f 1 ^ 2) * c < max (f t₀ ^ 2) (f 1 ^ 2) * c := by
      intro f c hf hfc hc hsq
      have hf_pos : 0 < f t₀ := by
        by_contra hnp; push Not at hnp
        have := hf ht₀_mem h1_mem ht₀_ub
        exact hsq.not_ge (by nlinarith)
      obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hfc (f t₀) hf_pos
      refine ⟨min ((1 - t₀) / 2) r,
        ⟨lt_min (half_pos (sub_pos.mpr ht₀_ub)) hr0,
          (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr ht₀_ub))⟩,
        fun δ hδ ↦ ?_⟩
      have hmem : t₀ + δ ∈ Set.Icc κ 1 := ⟨by linarith [ht₀_lb, hδ.1],
        by linarith [hδ.2.trans_le (min_le_left ((1 - t₀) / 2) r), ht₀_ub]⟩
      have hpos_0 : 0 < f (t₀ + δ) := by
        have := hr (show dist (t₀ + δ) t₀ < r by
          simpa [Real.dist_eq, abs_of_pos hδ.1] using hδ.2.trans_le (min_le_right _ _))
        linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ this)).1]
      have hdec : f (t₀ + δ) < f t₀ := hf ht₀_mem hmem (by linarith [hδ.1])
      have hsq_lt : f (t₀ + δ) ^ 2 < f t₀ ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_right ((max_lt hsq_lt hsq).trans_le (le_max_left _ _)) hc
    rcases hcases with ⟨ha, hpa⟩ | ⟨hb, hqb⟩
    · obtain ⟨δ₂, hδ₂, hdrop⟩ := hdrop_fn hp_anti hp_cont ha hpa
      refine ⟨δ₂, hδ₂, fun δ hδ ↦ ?_⟩
      have hmem : t₀ + δ ∈ Set.Icc κ 1 :=
        ⟨by linarith [ht₀_lb, hδ.1], by linarith [hδ.2.trans hδ₂.2]⟩
      have hq_le := mul_le_mul_of_nonneg_right
        (max_sq_antitoneOn (ht₀_lb.le.trans ht₀_ub.le) (Or.inr hq_anti)
          ht₀_mem hmem (by linarith [hδ.1])) hβ
      simp only [fresnelUpperBound_def]
      exact add_lt_add_of_lt_of_le (hdrop δ hδ) hq_le
    · obtain ⟨δ₂, hδ₂, hdrop⟩ := hdrop_fn hq_anti hq_cont hb hqb
      refine ⟨δ₂, hδ₂, fun δ hδ ↦ ?_⟩
      have hmem : t₀ + δ ∈ Set.Icc κ 1 :=
        ⟨by linarith [ht₀_lb, hδ.1], by linarith [hδ.2.trans hδ₂.2]⟩
      have hp_le := mul_le_mul_of_nonneg_right
        (max_sq_antitoneOn (ht₀_lb.le.trans ht₀_ub.le) (Or.inr hp_anti)
          ht₀_mem hmem (by linarith [hδ.1])) hα
      simp only [fresnelUpperBound_def]
      exact add_lt_add_of_le_of_lt hp_le (hdrop δ hδ)
  · intro hlt hge
    rw [hr_eq, fresnelUpperBound_def] at hlt hge
    dsimp only [σ, α, β] at hlt hge
    obtain ⟨hp_le_1, hq_le_1⟩ := fresnel_left_sq_le_right hα hβ hge
    rcases lt_trichotomy σ 1 with hσ_lt | hσ_eq | hσ_gt
    · have hq1 : 0 < fresnelQ κ σ 1 := by
        rw [fresnelQ_def]
        exact div_pos (by nlinarith)
          (fresnelQ_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ h1_mem)
      have hq_gt : fresnelQ κ σ 1 ^ 2 < fresnelQ κ σ t₀ ^ 2 := by
        have := hq_anti ht₀_mem h1_mem ht₀_ub; nlinarith
      have hb0 : β = 0 := by by_contra hb; linarith [hq_le_1 hb]
      have hAq0 : A_perp = 0 := by
        simp only [β] at hb0
        exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hb0).resolve_right hA.ne')
      have ha1 : α = 1 := by
        dsimp only [α]; rw [hAq0, zero_pow two_ne_zero, add_zero, div_self]
        nlinarith [show 0 < A_par ^ 2 + 0 ^ 2 by nlinarith [hA]]
      have hp_le_1' : fresnelP κ σ t₀ ^ 2 ≤ fresnelP κ σ 1 ^ 2 :=
        hp_le_1 (by rw [ha1]; exact one_ne_zero)
      have hp_lt : fresnelP κ σ t₀ ^ 2 < fresnelP κ σ 1 ^ 2 := by
        dsimp only [σ, α, β] at ha1 hb0
        rw [hb0, mul_zero, add_zero, ha1, mul_one] at hlt
        exact hlt.trans_le (by
          dsimp only [σ]
          rw [mul_zero, add_zero, mul_one, max_eq_right hp_le_1'])
      obtain ⟨η, hη, hpη⟩ := exists_left_sq_le_of_lt ht₀_lb hp_cont hp_lt
      refine ⟨η, hη, ?_⟩
      simp only [fresnelUpperBound_def]
      change max (fresnelP κ σ (t₀ - η) ^ 2) (fresnelP κ σ 1 ^ 2) * α +
          max (fresnelQ κ σ (t₀ - η) ^ 2) (fresnelQ κ σ 1 ^ 2) * β =
        max (fresnelP κ σ t₀ ^ 2) (fresnelP κ σ 1 ^ 2) * α +
          max (fresnelQ κ σ t₀ ^ 2) (fresnelQ κ σ 1 ^ 2) * β
      rw [hb0, ha1, mul_zero, add_zero, mul_one, mul_zero, add_zero, mul_one,
        max_eq_right hpη, max_eq_right hp_le_1']
    · have hp1 : fresnelP κ σ 1 = 0 := by rw [fresnelP_def, hσ_eq]; ring
      have hq1 : fresnelQ κ σ 1 = 0 := by rw [fresnelQ_def, hσ_eq]; ring
      have hp_ne : fresnelP κ σ t₀ ≠ 0 :=
        fun h0 ↦ (hp_anti ht₀_mem h1_mem ht₀_ub).ne' (h0.trans hp1.symm)
      have hq_ne : fresnelQ κ σ t₀ ≠ 0 :=
        fun h0 ↦ (hq_anti ht₀_mem h1_mem ht₀_ub).ne' (h0.trans hq1.symm)
      exfalso
      rcases (by by_contra hn; push Not at hn; exact hA.not_ge (by nlinarith [hn.1, hn.2]) :
          A_par ≠ 0 ∨ A_perp ≠ 0) with ha | hb
      · have hpos : 0 < α := div_pos (sq_pos_of_ne_zero ha) hA
        have h1 := hp_le_1 hpos.ne'
        rw [hp1] at h1; linarith [sq_pos_of_ne_zero hp_ne]
      · have hpos : 0 < β := div_pos (sq_pos_of_ne_zero hb) hA
        have h1 := hq_le_1 hpos.ne'
        rw [hq1] at h1; linarith [sq_pos_of_ne_zero hq_ne]
    · have hp1 : 0 < fresnelP κ σ 1 := by
        rw [fresnelP_def]
        exact div_pos (by nlinarith)
          (fresnelP_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ h1_mem)
      have hp_gt : fresnelP κ σ 1 ^ 2 < fresnelP κ σ t₀ ^ 2 := by
        have := hp_anti ht₀_mem h1_mem ht₀_ub; nlinarith
      have ha0 : α = 0 := by by_contra ha; linarith [hp_le_1 ha]
      have hAp0 : A_par = 0 := by
        simp only [α] at ha0
        exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp ha0).resolve_right hA.ne')
      have hqb0 : β = 1 := by
        dsimp only [β]; rw [hAp0, zero_pow two_ne_zero, zero_add, div_self]
        nlinarith [show 0 < 0 ^ 2 + A_perp ^ 2 by nlinarith [hA]]
      have hq_le_1' : fresnelQ κ σ t₀ ^ 2 ≤ fresnelQ κ σ 1 ^ 2 :=
        hq_le_1 (by rw [hqb0]; exact one_ne_zero)
      have hq_lt : fresnelQ κ σ t₀ ^ 2 < fresnelQ κ σ 1 ^ 2 := by
        dsimp only [σ, α, β] at ha0 hqb0
        rw [ha0, mul_zero, zero_add, hqb0, mul_one] at hlt
        exact hlt.trans_le (by
          dsimp only [σ]
          rw [mul_zero, zero_add, mul_one, max_eq_right hq_le_1'])
      obtain ⟨η, hη, hqη⟩ := exists_left_sq_le_of_lt ht₀_lb hq_cont hq_lt
      refine ⟨η, hη, ?_⟩
      simp only [fresnelUpperBound_def]
      change max (fresnelP κ σ (t₀ - η) ^ 2) (fresnelP κ σ 1 ^ 2) * α +
          max (fresnelQ κ σ (t₀ - η) ^ 2) (fresnelQ κ σ 1 ^ 2) * β =
        max (fresnelP κ σ t₀ ^ 2) (fresnelP κ σ 1 ^ 2) * α +
          max (fresnelQ κ σ t₀ ^ 2) (fresnelQ κ σ 1 ^ 2) * β
      rw [ha0, hqb0, mul_zero, zero_add, mul_one, mul_zero, zero_add, mul_one,
        max_eq_right hqη, max_eq_right hq_le_1']

/-! ### Section 4: Main shrunk-radius integral lower bound theorems -/

private lemma integrableOn_mul_trans {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {f t : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {μ_sph : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hf_int : IntegrableOn f (closure Ω) μ_sph) (hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x)
    (ht_m : AEStronglyMeasurable t (μ_sph.restrict (closure Ω))) (hnull : μ_sph E = 0)
    (ht_b : ∀ x ∈ closure Ω \ E, 0 ≤ t x ∧ t x ≤ 1) :
    IntegrableOn (fun x ↦ f x * t x) (closure Ω) μ_sph := by
  refine hf_int.mono' (hf_int.aestronglyMeasurable.mul ht_m) ?_
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
    ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hnull)] with x hx₁ hx₂
  obtain ⟨h0, h1⟩ := ht_b x ⟨hx₁, hx₂⟩
  simp_rw [Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg (hf_nn x hx₁), abs_of_nonneg h0]
  exact mul_le_of_le_one_right (hf_nn x hx₁) h1

private lemma sphere_inner_unit_sub_le_one {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪x.1, ‖v‖⁻¹ • v⟫_ℝ ≤ 1 := by
  refine (real_inner_le_norm x.1 _).trans ?_
  rw [norm_eq_of_mem_sphere x, one_mul]
  by_cases hv : v = 0
  · simp [hv]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma positive_subball_integral {n : ℕ} {c₀ : ℝ}
    {Ω U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hn : 2 ≤ n) (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_sub : U ⊆ closure Ω) :
    0 < ∫ x in U, f x
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ∧
      ∫ x in U, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≤
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hμU_pos : 0 < μ_sph.real U := ENNReal.toReal_pos
    (toSphere_pos_of_isOpen_nonempty (by omega) hU_open hU_ne).ne' (measure_ne_top μ_sph U)
  have hle : ∫ x in U, c₀ ∂μ_sph ≤ ∫ x in U, f x ∂μ_sph :=
    integral_mono_ae (integrableOn_const (measure_ne_top μ_sph _)) (hf_int.mono_set hU_sub)
      ((ae_restrict_mem hU_open.measurableSet).mono fun x hx ↦ hf_lb x (hU_sub hx))
  rw [setIntegral_const, smul_eq_mul] at hle
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  exact ⟨(mul_pos hμU_pos hc₀).trans_le hle, setIntegral_mono_set hf_int
    ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx ↦ hf_nn x hx)
    (Eventually.of_forall fun x hx ↦ hU_sub hx)⟩

private lemma strict_integral_of_open_subball_gap {n : ℕ}
    {c₀ C₀ C_lo η₀ M : ℝ}
    {Ω U E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {f t : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x) (hc₀ : 0 < c₀)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hU_open : IsOpen U) (hU_sub : U ⊆ closure Ω)
    (hE_null : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere E = 0)
    (ht_int : IntegrableOn (fun x ↦ f x * t x) (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hI_Ω_pos : 0 < ∫ x in closure Ω, f x
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hI_U_pos : 0 < ∫ x in U, f x
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hη₀_pos : 0 < η₀) (hC_mono : C₀ ≤ C_lo)
    (hC_close : C_lo - C₀ ≤ η₀ * (∫ x in U, f x
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) /
      (2 * ∫ x in closure Ω, f x
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere))
    (ht_all : ∀ x ∈ closure Ω \ E, 1 - C_lo ≤ t x)
    (ht_U : ∀ x ∈ U \ E, 1 - C₀ + η₀ ≤ t x)
    (hM : M ≤ (1 - C₀) * ∫ x in closure Ω, f x
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    M < ∫ x in closure Ω, f x * t x
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set μ_cl := μ_sph.restrict (closure Ω)
  set I_Ω := ∫ x in closure Ω, f x ∂μ_sph
  set I_U := ∫ x in U, f x ∂μ_sph
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  have hf_int_cl : Integrable f μ_cl := hf_int
  have hft_int_cl : Integrable (fun x ↦ f x * t x) μ_cl := ht_int
  have hsplit_ft :
      ∫ x in closure Ω, f x * t x ∂μ_sph =
        (∫ x in U, f x * t x ∂μ_cl) + (∫ x in Uᶜ, f x * t x ∂μ_cl) :=
    (integral_add_compl hU_open.measurableSet hft_int_cl).symm
  have hsplit_f : I_Ω = (∫ x in U, f x ∂μ_cl) + (∫ x in Uᶜ, f x ∂μ_cl) :=
    (integral_add_compl hU_open.measurableSet hf_int_cl).symm
  have hI_U_eq : ∫ x in U, f x ∂μ_cl = I_U := by
    dsimp [I_U, μ_cl]
    rw [Measure.restrict_restrict hU_open.measurableSet, Set.inter_eq_left.mpr hU_sub]
  have hU_ge : (1 - C₀ + η₀) * I_U ≤ ∫ x in U, f x * t x ∂μ_cl := by
    rw [← hI_U_eq, ← integral_const_mul]
    refine integral_mono_ae (hf_int_cl.restrict.const_mul _) hft_int_cl.restrict ?_
    filter_upwards [ae_restrict_mem hU_open.measurableSet,
      ae_mono Measure.restrict_le_self (ae_mono Measure.restrict_le_self
        (compl_mem_ae_iff.mpr hE_null))] with x hxU hxE
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (ht_U x ⟨hxU, hxE⟩) (hf_nn x (hU_sub hxU))
  have hUc_ge : (1 - C_lo) * ∫ x in Uᶜ, f x ∂μ_cl ≤ ∫ x in Uᶜ, f x * t x ∂μ_cl := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hf_int_cl.restrict.const_mul _) hft_int_cl.restrict ?_
    filter_upwards [ae_mono Measure.restrict_le_self
        (ae_restrict_mem (μ := μ_sph) isClosed_closure.measurableSet),
      ae_mono Measure.restrict_le_self (ae_mono Measure.restrict_le_self
        (compl_mem_ae_iff.mpr hE_null))] with x hx₁ hx₂
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (ht_all x ⟨hx₁, hx₂⟩) (hf_nn x hx₁)
  have hC_mul : (C_lo - C₀) * I_Ω ≤ η₀ * I_U / 2 :=
    calc (C_lo - C₀) * I_Ω
        ≤ (η₀ * I_U / (2 * I_Ω)) * I_Ω := mul_le_mul_of_nonneg_right hC_close hI_Ω_pos.le
      _ = η₀ * I_U / 2 := by field_simp [hI_Ω_pos.ne']
  set I_Uc := ∫ x in Uᶜ, f x ∂μ_cl
  have hUc_le_IΩ : I_Uc ≤ I_Ω := by linarith [hsplit_f, hI_U_eq, hI_U_pos]
  have hUc_ge' : (1 - C₀) * I_Uc - (η₀ * I_U / 2) ≤ ∫ x in Uᶜ, f x * t x ∂μ_cl := by
    have h1 : (C_lo - C₀) * I_Uc ≤ η₀ * I_U / 2 :=
      (mul_le_mul_of_nonneg_left hUc_le_IΩ (sub_nonneg.mpr hC_mono)).trans hC_mul
    have h2 : (1 - C₀) * I_Uc - (C_lo - C₀) * I_Uc = (1 - C_lo) * I_Uc := by ring
    linarith [hUc_ge]
  have hsum_ge : (1 - C₀) * I_Ω + η₀ * I_U / 2 ≤ ∫ x in closure Ω, f x * t x ∂μ_sph := by
    rw [hsplit_ft, hsplit_f, hI_U_eq]
    have h_id : (1 - C₀ + η₀) * I_U + ((1 - C₀) * I_Uc - η₀ * I_U / 2) =
        (1 - C₀) * (I_U + I_Uc) + η₀ * I_U / 2 := by ring
    linarith [hU_ge, hUc_ge']
  linarith [hM, hsum_ge, mul_pos hη₀_pos hI_U_pos]

/-- Under the refracted-ray margin assumption and `(A5)`, every near-field refractor in the regime
$\kappa < -1$ has total transmitted energy at least $\mu(\overline{D})$. -/
theorem integral_ge_of_margin_lt_neg_one {n : ℕ}
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp ε : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hε : 0 < ε)
    (hmargin : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      κ⁻¹ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ)
    (hA5 : (μ (closure D)).toReal ≤
      (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + ε)) *
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ →
      (μ (closure D)).toReal ≤
        ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  intro ρ hρ
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  obtain ⟨_, hC_lt, htrans⟩ := refractor_fresnel_bounds_lt_neg_one hadm hρ hz₁ hz₂ hA hε hmargin
  have hnull := measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm hρ
  have hft_int := integrableOn_mul_trans hf_int hf_nn
    (aestronglyMeasurable_refractorTransmission_of_lt_neg_one hadm hρ hz₁ hz₂).1 hnull
    fun x hx ↦ ⟨by linarith [(htrans x hx).2.2.1, hC_lt], (htrans x hx).2.2.2⟩
  refine hA5.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hf_int.const_mul _) hft_int ?_
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
    ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hnull)] with x hx₁ hx₂
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (htrans x ⟨hx₁, hx₂⟩).2.2.1 (hf_nn x hx₁)

/-- Under `(A4)`, `(A5)`, and the Fresnel non-degeneracy alternative, there exists a shrunk cone
radius $r' \in (0, r_0]$ such that `AdmissibleDomainsLtNegOne κ τ r' Ω D` holds and either every
near-field refractor on $\mathcal{C}_{r'}$ strictly exceeds $\mu(\overline{D})$ in transmitted
energy or a shrunk refracted-ray margin $\varepsilon' > 0$ with `(A5)` holds on
$\mathcal{C}_{r'}$. -/
theorem exists_shrunk_r_strict_or_margin_lt_neg_one {n : ℕ}
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp ε : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hε : 0 < ε)
    (hA4 : ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
      κ⁻¹ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ)
    (hA5 : (μ (closure D)).toReal ≤
      (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + ε)) *
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (h_nondeg :
      (μ (closure D)).toReal <
        (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + ε)) *
          ∫ x in closure Ω, f x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ∨
      fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 <
        fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + ε) ∨
      fresnelReflectionCoeff κ z₁ z₂ A_par A_perp (κ⁻¹ + ε) <
        fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + ε) ∨
      ∃ δ > 0, ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
        κ⁻¹ + ε + δ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r₀ ∧ AdmissibleDomainsLtNegOne κ τ r' Ω D ∧
      ((∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
          IsNearFieldRefractorLtNegOne κ r' Ω D ρ →
          (μ (closure D)).toReal <
            ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
              ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∨
       ∃ ε' > 0,
         (∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r' →
           κ⁻¹ + ε' ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
             ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
               (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ) ∧
         (μ (closure D)).toReal ≤
           (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + ε')) *
             ∫ x in closure Ω, f x
               ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨hn, hκ, hΩ, hΩ_ne, -, hD_comp, hD_ne, hD0, -, -, -, hr₀_pos, -⟩
  obtain ⟨hd₀_pos, _, hD_bounds⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  set d₀ := sInf (norm '' closure D)
  set t₀ := κ⁻¹ + ε
  set C₀ := fresnelUpperBound κ z₁ z₂ A_par A_perp t₀
  have ht₀_gt : -1 < t₀ := by
    have hκ_neg : 0 < -κ := by linarith
    have : (-κ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith [show (-κ)⁻¹ = -κ⁻¹ from inv_neg]
  obtain ⟨ht₀_lt, U, δ₁, hδ₁_pos, hU_open, hU_ne, hU_sub, hU_inner⟩ :=
    sphere_open_strict_inner_subball hn hΩ hΩ_ne hD_comp hD_ne hD0 ht₀_gt hA4
  have ht₀_mem : t₀ ∈ Set.Icc κ⁻¹ 1 := ⟨by linarith, ht₀_lt.le⟩
  have hC₀_cont : ContinuousAt (fresnelUpperBound κ z₁ z₂ A_par A_perp) t₀ :=
    continuousAt_fresnelUpperBound_of_lt_neg_one hκ hz₁ hz₂ ht₀_mem
  have hanti := antitoneOn_fresnelUpperBound_of_mono_or_anti (A_par := A_par) (A_perp := A_perp)
    (ht₀_mem.1.trans ht₀_mem.2) (Or.inl (strictMonoOn_fresnelP_of_lt_neg_one (div_pos hz₂ hz₁) hκ))
    (Or.inl (strictMonoOn_fresnelQ_of_lt_neg_one (div_pos hz₂ hz₁) hκ))
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  set I_Ω := ∫ x in closure Ω, f x ∂μ_sph
  have hI_Ω_pos : 0 < I_Ω :=
    let h := positive_subball_integral hn hc₀ hf_lb hf_int hΩ hΩ_ne subset_closure
    h.1.trans_le h.2
  have h_case_r1 : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 < C₀ →
      ∃ r' : ℝ, 0 < r' ∧ r' ≤ r₀ ∧ AdmissibleDomainsLtNegOne κ τ r' Ω D ∧
        ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
          IsNearFieldRefractorLtNegOne κ r' Ω D ρ →
          (μ (closure D)).toReal <
            ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph := by
    intro h_r1_lt
    obtain ⟨δ₂, hδ₂, hdrop⟩ :=
      (fresnelUpperBound_drop_lt_neg_one hκ hz₁ hz₂ hA (by linarith [hε]) ht₀_lt).1 h_r1_lt
    set δ := min (δ₁ / 2) (δ₂ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hδ₂.1)
    have hδ_mem : δ ∈ Set.Ioo 0 δ₂ := ⟨hδ_pos, (min_le_right _ _).trans_lt (half_lt_self hδ₂.1)⟩
    have ht₀δ_le : t₀ + δ ≤ 1 := by linarith [hδ_mem.2.trans hδ₂.2]
    set η₀ := C₀ - fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ + δ)
    have hη₀_pos : 0 < η₀ := sub_pos.mpr (hdrop δ hδ_mem)
    set I_U := ∫ x in U, f x ∂μ_sph
    obtain ⟨hI_U_pos, hI_U_le⟩ := positive_subball_integral hn hc₀ hf_lb hf_int hU_open hU_ne hU_sub
    have hgap : 0 < η₀ * I_U / (2 * I_Ω) := by positivity
    obtain ⟨r_c, hr_c, hcont⟩ := Metric.continuousAt_iff.mp hC₀_cont _ hgap
    set η := min (min (ε / 2) (δ₁ / 2)) (r_c / 2)
    have hη_pos : 0 < η := lt_min (lt_min (half_pos hε) (half_pos hδ₁_pos)) (half_pos hr_c)
    have hη_eps : η < ε := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    have hη_δ₁ : η ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hη_rc : dist (t₀ - η) t₀ < r_c := by
      rw [Real.dist_eq, show t₀ - η - t₀ = -η by ring, abs_neg, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hr_c)
    have hC_close : fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ - η) - C₀ ≤
        η₀ * I_U / (2 * I_Ω) := by
      have h1 := hcont hη_rc
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    set r' := min r₀ (min (d₀ / 2) (η * d₀ / 4))
    have hr'0 : 0 < r' := lt_min hr₀_pos (lt_min (half_pos hd₀_pos) (by positivity))
    have hr'_ub : r' ≤ η * d₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hadm' := admissibleDomainsLtNegOne_mono_r0 hadm hr'0 (min_le_left _ _)
    refine ⟨r', hr'0, min_le_left _ _, hadm', fun ρ hρ ↦ ?_⟩
    have hmarg : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r' →
        κ⁻¹ + (ε - η) ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
          ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
            (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ := by
      intro x hx Q hQ r hr0 hrr'
      have h1 := ray_inner_shrunk_sub_le (x := x) hd₀_pos (hD_bounds Q hQ).1 hr0 hrr'
        ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : 4 * r' / d₀ ≤ η := (div_le_iff₀ hd₀_pos).mpr (by linarith [hr'_ub])
      linarith [hA4 x hx Q hQ]
    obtain ⟨_, hC'_lt, htrans⟩ :=
      refractor_fresnel_bounds_lt_neg_one hadm' hρ hz₁ hz₂ hA (sub_pos.mpr hη_eps) hmarg
    have hnull := measure_refractorSingularSet_eq_zero_of_lt_neg_one hadm' hρ
    have hft_int := integrableOn_mul_trans hf_int hf_nn
      (aestronglyMeasurable_refractorTransmission_of_lt_neg_one hadm' hρ hz₁ hz₂).1 hnull
      fun x hx ↦ ⟨by linarith [(htrans x hx).2.2.1, hC'_lt], (htrans x hx).2.2.2⟩
    obtain ⟨_, _, hsc_U⟩ := fresnelUpperBound_lt_one_of_lt_neg_one hκ hz₁ hz₂ hA
      (show 0 < ε + δ by linarith) (by dsimp [t₀] at ht₀δ_le; linarith [ht₀δ_le])
    have htrans_U : ∀ x ∈ U \ refractorSingularSet Ω ρ,
        1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ + δ) ≤
          refractorTransmission κ z₁ z₂ A_par A_perp ρ x := by
      rintro x ⟨hxU, hxE⟩
      obtain ⟨P, hPD, b, hsupp⟩ := (isNearFieldRefractorLtNegOne_iff.mp hρ).2 x (hU_sub hxU)
      obtain ⟨hρ_pos, hρ_le⟩ := (isNearFieldRefractorLtNegOne_iff.mp hρ).1 x (hU_sub hxU)
      have hm_eq := refractedRayDir_eq_of_isSupportingOvalLtNegOne hadm' hρ ⟨hU_sub hxU, hxE⟩
        hPD hsupp
      have h1 := ray_inner_shrunk_sub_le (x := x) hd₀_pos (hD_bounds P hPD).1 hρ_pos hρ_le
        ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : 4 * r' / d₀ ≤ η := (div_le_iff₀ hd₀_pos).mpr (by linarith [hr'_ub])
      have h3 : δ ≤ δ₁ / 2 := min_le_left _ _
      have ht_ge : κ⁻¹ + (ε + δ) ≤ ⟪x.1, refractedRayDir κ ρ x⟫_ℝ := by
        rw [hm_eq]; linarith [hU_inner x hxU P hPD]
      have ht_le : ⟪x.1, refractedRayDir κ ρ x⟫_ℝ ≤ 1 := by
        rw [hm_eq]; exact sphere_inner_unit_sub_le_one x (P - ρ x • x.1)
      rw [refractorTransmission_def, refractorReflection_def, ← fresnelTransmissionCoeff_def]
      simpa only [show κ⁻¹ + (ε + δ) = t₀ + δ by dsimp [t₀]; ring] using
        (hsc_U _ ⟨ht_ge, ht_le⟩).2.2.1
    have hC_mono : C₀ ≤ fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ - η) :=
      hanti ⟨by linarith [hη_eps], by linarith [hη_pos, ht₀_mem.2]⟩ ht₀_mem (by linarith [hη_pos])
    refine strict_integral_of_open_subball_gap hf_lb hc₀ hf_int hU_open hU_sub hnull hft_int
      hI_Ω_pos hI_U_pos hη₀_pos hC_mono hC_close ?_ ?_ hA5
    · intro x hx
      rw [show t₀ - η = κ⁻¹ + (ε - η) by dsimp [t₀]; ring]
      exact (htrans x hx).2.2.1
    · intro x hx
      simpa only [show 1 - C₀ + η₀ = 1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ + δ) by
        dsimp [η₀]; ring] using htrans_U x hx
  rcases h_nondeg with h_strict_A5 | h_r1_lt | h_rt0_lt | ⟨δ, hδ_pos, h_slack⟩
  · have hgap : 0 < ((1 - C₀) * I_Ω - (μ (closure D)).toReal) / I_Ω :=
      div_pos (sub_pos.mpr h_strict_A5) hI_Ω_pos
    obtain ⟨r_c, hr_c, hcont⟩ := Metric.continuousAt_iff.mp hC₀_cont _ hgap
    set η := min (ε / 2) (r_c / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hr_c)
    have hη_eps : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hη_rc : dist (t₀ - η) t₀ < r_c := by
      rw [Real.dist_eq, show t₀ - η - t₀ = -η by ring, abs_neg, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hr_c)
    have hC_close : fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ - η) - C₀ ≤
        ((1 - C₀) * I_Ω - (μ (closure D)).toReal) / I_Ω := by
      have h1 := hcont hη_rc
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    set r' := min r₀ (min (d₀ / 2) (η * d₀ / 4))
    have hr'0 : 0 < r' := lt_min hr₀_pos (lt_min (half_pos hd₀_pos) (by positivity))
    have hr'_ub : r' ≤ η * d₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hB : (μ (closure D)).toReal ≤
        (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + (ε - η))) * I_Ω := by
      have hdiv := mul_le_mul_of_nonneg_right hC_close hI_Ω_pos.le
      rw [div_mul_cancel₀ _ hI_Ω_pos.ne'] at hdiv
      rw [show κ⁻¹ + (ε - η) = t₀ - η by dsimp [t₀]; ring]
      nlinarith
    refine ⟨r', hr'0, min_le_left _ _,
      admissibleDomainsLtNegOne_mono_r0 hadm hr'0 (min_le_left _ _),
      Or.inr ⟨ε - η, sub_pos.mpr hη_eps, fun x hx Q hQ r hr0 hrr' ↦ ?_, hB⟩⟩
    have h1 := ray_inner_shrunk_sub_le (x := x) hd₀_pos (hD_bounds Q hQ).1 hr0 hrr'
      ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 4 * r' / d₀ ≤ η := (div_le_iff₀ hd₀_pos).mpr (by linarith [hr'_ub])
    linarith [hA4 x hx Q hQ]
  · obtain ⟨r', hr'0, hr'r₀, hadm', hstrict⟩ := h_case_r1 h_r1_lt
    exact ⟨r', hr'0, hr'r₀, hadm', Or.inl hstrict⟩
  · by_cases h_r1 : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 < C₀
    · obtain ⟨r', hr'0, hr'r₀, hadm', hstrict⟩ := h_case_r1 h_r1
      exact ⟨r', hr'0, hr'r₀, hadm', Or.inl hstrict⟩
    · obtain ⟨η, hη, hflat⟩ :=
        (fresnelUpperBound_drop_lt_neg_one hκ hz₁ hz₂ hA (by linarith [hε]) ht₀_lt).2
          h_rt0_lt (not_lt.mp h_r1)
      set η' := min η (ε / 2)
      have hη'_pos : 0 < η' := lt_min hη.1 (half_pos hε)
      have hη'_eps : η' < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
      have hC_eq : fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ - η') = C₀ := by
        refine le_antisymm ?_ ?_
        · dsimp [C₀]; rw [← hflat]
          exact hanti ⟨by linarith [hη.2], by linarith [hη.1, ht₀_mem.2]⟩
            ⟨by linarith [hη'_eps], by linarith [hη'_pos, ht₀_mem.2]⟩
            (by linarith [min_le_left η (ε / 2)])
        · exact hanti ⟨by linarith [hη'_eps], by linarith [hη'_pos, ht₀_mem.2]⟩ ht₀_mem
            (by linarith [hη'_pos])
      set r' := min r₀ (min (d₀ / 2) (η' * d₀ / 4))
      have hr'0 : 0 < r' := lt_min hr₀_pos (lt_min (half_pos hd₀_pos) (by positivity))
      have hr'_ub : r' ≤ η' * d₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨r', hr'0, min_le_left _ _,
        admissibleDomainsLtNegOne_mono_r0 hadm hr'0 (min_le_left _ _),
        Or.inr ⟨ε - η', sub_pos.mpr hη'_eps, fun x hx Q hQ r hr0 hrr' ↦ ?_, ?_⟩⟩
      · have h1 := ray_inner_shrunk_sub_le (x := x) hd₀_pos (hD_bounds Q hQ).1 hr0 hrr'
          ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : 4 * r' / d₀ ≤ η' := (div_le_iff₀ hd₀_pos).mpr (by linarith [hr'_ub])
        linarith [hA4 x hx Q hQ]
      · rw [show κ⁻¹ + (ε - η') = t₀ - η' by dsimp [t₀]; ring, hC_eq]; exact hA5
  · set η := δ / 2
    have hη_pos : 0 < η := half_pos hδ_pos
    have hη_le : η ≤ δ := by dsimp [η]; linarith
    set r' := min r₀ (min (d₀ / 2) (η * d₀ / 4))
    have hr'0 : 0 < r' := lt_min hr₀_pos (lt_min (half_pos hd₀_pos) (by positivity))
    have hr'_ub : r' ≤ η * d₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hC_le : fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ + η) ≤ C₀ := by
      have ht_le : t₀ + δ ≤ 1 := (h_slack _ (subset_closure hΩ_ne.some_mem) _ hD_ne.some_mem).trans
        (sphere_inner_unit_sub_le_one _ _)
      exact hanti ht₀_mem ⟨by linarith [ht₀_mem.1, hη_pos], by linarith [hη_le, ht_le]⟩
        (by linarith [hη_pos])
    refine ⟨r', hr'0, min_le_left _ _,
      admissibleDomainsLtNegOne_mono_r0 hadm hr'0 (min_le_left _ _),
      Or.inr ⟨ε + η, by linarith [hε, hη_pos], fun x hx Q hQ r hr0 hrr' ↦ ?_, ?_⟩⟩
    · have h1 := ray_inner_shrunk_sub_le (x := x) hd₀_pos (hD_bounds Q hQ).1 hr0 hrr'
        ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : 4 * r' / d₀ ≤ η := (div_le_iff₀ hd₀_pos).mpr (by linarith [hr'_ub])
      have hsl := h_slack x hx Q hQ
      have hδ_eq : δ = 2 * η := by dsimp [η]; ring
      dsimp only [t₀] at hsl
      linarith
    · rw [show κ⁻¹ + (ε + η) = t₀ + η by dsimp [t₀]; ring]
      exact hA5.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hC_le 1) hI_Ω_pos.le)

/-- Under the refracted-ray margin assumption and `(B5)`, every near-field refractor in the regime
$-1 < \kappa < 0$ has total transmitted energy at least $\mu(\overline{D})$. -/
theorem integral_ge_of_margin_gt_neg_one {n : ℕ}
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp ε : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hε : 0 < ε)
    (hmargin : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
        ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ)
    (hB5 : (μ (closure D)).toReal ≤
      (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ →
      (μ (closure D)).toReal ≤
        ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  intro ρ hρ
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  obtain ⟨_, hC_lt, htrans⟩ := refractor_fresnel_bounds_gt_neg_one hadm hρ hz₁ hz₂ hA hε hmargin
  have hnull := measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm hρ
  have hft_int := integrableOn_mul_trans hf_int hf_nn
    (aestronglyMeasurable_refractorTransmission_of_gt_neg_one hadm hρ hz₁ hz₂).1 hnull
    fun x hx ↦ ⟨by linarith [(htrans x hx).2.2.1, hC_lt], (htrans x hx).2.2.2⟩
  refine hB5.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hf_int.const_mul _) hft_int ?_
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet,
    ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hnull)] with x hx₁ hx₂
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (htrans x ⟨hx₁, hx₂⟩).2.2.1 (hf_nn x hx₁)

/-- Under `(B4)`, `(B5)`, and the Fresnel non-degeneracy alternative, there exists a shrunk cone
radius $r' \in (0, r_0]$ such that `AdmissibleDomainsGtNegOne κ τ r' Ω D` holds and either every
near-field refractor on $\mathcal{C}_{r'}$ strictly exceeds $\mu(\overline{D})$ in transmitted
energy or a shrunk refracted-ray margin $\varepsilon' > 0$ with `(B5)` holds on
$\mathcal{C}_{r'}$. -/
theorem exists_shrunk_r_strict_or_margin_gt_neg_one {n : ℕ}
    {κ τ r₀ c₀ z₁ z₂ A_par A_perp ε : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hc₀ : 0 < c₀) (hf_lb : ∀ x ∈ closure Ω, c₀ ≤ f x)
    (hf_int : IntegrableOn f (closure Ω)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hε : 0 < ε)
    (hB4 : ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ)
    (hB5 : (μ (closure D)).toReal ≤
      (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
        ∫ x in closure Ω, f x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (h_nondeg :
      (μ (closure D)).toReal <
        (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε)) *
          ∫ x in closure Ω, f x
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ∨
      fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 <
        fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε) ∨
      fresnelReflectionCoeff κ z₁ z₂ A_par A_perp (κ + ε) <
        fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε) ∨
      ∃ δ > 0, ∀ x ∈ closure Ω, ∀ Q ∈ closure D,
        κ + ε + δ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖Q‖⁻¹ • Q⟫_ℝ) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r₀ ∧ AdmissibleDomainsGtNegOne κ τ r' Ω D ∧
      ((∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
          IsNearFieldRefractorGtNegOne κ r' Ω D ρ →
          (μ (closure D)).toReal <
            ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
              ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∨
       ∃ ε' > 0,
         (∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r' →
           κ + ε' ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
             ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
               (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ) ∧
         (μ (closure D)).toReal ≤
           (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε')) *
             ∫ x in closure Ω, f x
               ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  set μ_sph := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨hn, hκ₁, hκ₀, hΩ, hΩ_ne, -, hD_comp, hD_ne, hD0, -, -, -, hr₀_pos, -⟩
  obtain ⟨hd₀_pos, _, hD_bounds⟩ := infDist_zero_closure_pos_of_admissibleGtNegOne hadm
  set d₀ := Metric.infDist 0 (closure D)
  set t₀ := κ + ε
  set C₀ := fresnelUpperBound κ z₁ z₂ A_par A_perp t₀
  have ht₀_gt : -1 < t₀ := by linarith
  obtain ⟨ht₀_lt, U, δ₁, hδ₁_pos, hU_open, hU_ne, hU_sub, hU_inner⟩ :=
    sphere_open_strict_inner_subball hn hΩ hΩ_ne hD_comp hD_ne hD0 ht₀_gt hB4
  have ht₀_mem : t₀ ∈ Set.Icc κ 1 := ⟨by linarith, ht₀_lt.le⟩
  have hC₀_cont : ContinuousAt (fresnelUpperBound κ z₁ z₂ A_par A_perp) t₀ :=
    continuousAt_fresnelUpperBound_of_gt_neg_one hκ₁ hκ₀ hz₁ hz₂ ht₀_mem
  have hanti := antitoneOn_fresnelUpperBound_of_mono_or_anti (A_par := A_par) (A_perp := A_perp)
    (ht₀_mem.1.trans ht₀_mem.2)
    (Or.inr (strictAntiOn_fresnelP_of_gt_neg_one (div_pos hz₂ hz₁) hκ₁ hκ₀))
    (Or.inr (strictAntiOn_fresnelQ_of_gt_neg_one (div_pos hz₂ hz₁) hκ₁ hκ₀))
  have hf_nn : ∀ x ∈ closure Ω, 0 ≤ f x := fun x hx ↦ hc₀.le.trans (hf_lb x hx)
  set I_Ω := ∫ x in closure Ω, f x ∂μ_sph
  have hI_Ω_pos : 0 < I_Ω :=
    let h := positive_subball_integral hn hc₀ hf_lb hf_int hΩ hΩ_ne subset_closure
    h.1.trans_le h.2
  have h_case_r1 : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 < C₀ →
      ∃ r' : ℝ, 0 < r' ∧ r' ≤ r₀ ∧ AdmissibleDomainsGtNegOne κ τ r' Ω D ∧
        ∀ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
          IsNearFieldRefractorGtNegOne κ r' Ω D ρ →
          (μ (closure D)).toReal <
            ∫ x in closure Ω, f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x ∂μ_sph := by
    intro h_r1_lt
    obtain ⟨δ₂, hδ₂, hdrop⟩ :=
      (fresnelUpperBound_drop_gt_neg_one hκ₁ hκ₀ hz₁ hz₂ hA (by linarith [hε]) ht₀_lt).1 h_r1_lt
    set δ := min (δ₁ / 2) (δ₂ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hδ₂.1)
    have hδ_mem : δ ∈ Set.Ioo 0 δ₂ := ⟨hδ_pos, (min_le_right _ _).trans_lt (half_lt_self hδ₂.1)⟩
    have ht₀δ_le : t₀ + δ ≤ 1 := by linarith [hδ_mem.2.trans hδ₂.2]
    set η₀ := C₀ - fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ + δ)
    have hη₀_pos : 0 < η₀ := sub_pos.mpr (hdrop δ hδ_mem)
    set I_U := ∫ x in U, f x ∂μ_sph
    obtain ⟨hI_U_pos, hI_U_le⟩ := positive_subball_integral hn hc₀ hf_lb hf_int hU_open hU_ne hU_sub
    have hgap : 0 < η₀ * I_U / (2 * I_Ω) := by positivity
    obtain ⟨r_c, hr_c, hcont⟩ := Metric.continuousAt_iff.mp hC₀_cont _ hgap
    set η := min (min (ε / 2) (δ₁ / 2)) (r_c / 2)
    have hη_pos : 0 < η := lt_min (lt_min (half_pos hε) (half_pos hδ₁_pos)) (half_pos hr_c)
    have hη_eps : η < ε := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    have hη_δ₁ : η ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hη_rc : dist (t₀ - η) t₀ < r_c := by
      rw [Real.dist_eq, show t₀ - η - t₀ = -η by ring, abs_neg, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hr_c)
    have hC_close : fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ - η) - C₀ ≤
        η₀ * I_U / (2 * I_Ω) := by
      have h1 := hcont hη_rc
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    set r' := min r₀ (min (d₀ / 2) (η * d₀ / 4))
    have hr'0 : 0 < r' := lt_min hr₀_pos (lt_min (half_pos hd₀_pos) (by positivity))
    have hr'_ub : r' ≤ η * d₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hadm' := admissibleDomainsGtNegOne_mono_r0 hadm hr'0 (min_le_left _ _)
    refine ⟨r', hr'0, min_le_left _ _, hadm', fun ρ hρ ↦ ?_⟩
    have hmarg : ∀ x ∈ closure Ω, ∀ Q ∈ closure D, ∀ r : ℝ, 0 < r → r ≤ r' →
        κ + (ε - η) ≤ ⟪(x : EuclideanSpace ℝ (Fin n)),
          ‖Q - r • (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
            (Q - r • (x : EuclideanSpace ℝ (Fin n)))⟫_ℝ := by
      intro x hx Q hQ r hr0 hrr'
      have h1 := ray_inner_shrunk_sub_le (x := x) hd₀_pos (hD_bounds Q hQ).1 hr0 hrr'
        ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : 4 * r' / d₀ ≤ η := (div_le_iff₀ hd₀_pos).mpr (by linarith [hr'_ub])
      linarith [hB4 x hx Q hQ]
    obtain ⟨_, hC'_lt, htrans⟩ :=
      refractor_fresnel_bounds_gt_neg_one hadm' hρ hz₁ hz₂ hA (sub_pos.mpr hη_eps) hmarg
    have hnull := measure_refractorSingularSet_eq_zero_of_gt_neg_one hadm' hρ
    have hft_int := integrableOn_mul_trans hf_int hf_nn
      (aestronglyMeasurable_refractorTransmission_of_gt_neg_one hadm' hρ hz₁ hz₂).1 hnull
      fun x hx ↦ ⟨by linarith [(htrans x hx).2.2.1, hC'_lt], (htrans x hx).2.2.2⟩
    obtain ⟨_, _, hsc_U⟩ := fresnelUpperBound_lt_one_of_gt_neg_one hκ₁ hκ₀ hz₁ hz₂ hA
      (show 0 < ε + δ by linarith) (by dsimp [t₀] at ht₀δ_le; linarith [ht₀δ_le])
    have htrans_U : ∀ x ∈ U \ refractorSingularSet Ω ρ,
        1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ + δ) ≤
          refractorTransmission κ z₁ z₂ A_par A_perp ρ x := by
      rintro x ⟨hxU, hxE⟩
      obtain ⟨P, hPD, b, hsupp⟩ := (isNearFieldRefractorGtNegOne_iff.mp hρ).2 x (hU_sub hxU)
      obtain ⟨hρ_pos, hρ_le⟩ := (isNearFieldRefractorGtNegOne_iff.mp hρ).1 x (hU_sub hxU)
      obtain ⟨-, -, -, -, -, hm_eq⟩ :=
        regularPoint_snell_and_normal_of_gt_neg_one hadm' hρ ⟨hU_sub hxU, hxE⟩ hPD hsupp
      have h1 := ray_inner_shrunk_sub_le (x := x) hd₀_pos (hD_bounds P hPD).1 hρ_pos hρ_le
        ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : 4 * r' / d₀ ≤ η := (div_le_iff₀ hd₀_pos).mpr (by linarith [hr'_ub])
      have h3 : δ ≤ δ₁ / 2 := min_le_left _ _
      have ht_ge : κ + (ε + δ) ≤ ⟪x.1, refractedRayDir κ ρ x⟫_ℝ := by
        rw [hm_eq]; linarith [hU_inner x hxU P hPD]
      have ht_le : ⟪x.1, refractedRayDir κ ρ x⟫_ℝ ≤ 1 := by
        rw [hm_eq]; exact sphere_inner_unit_sub_le_one x (P - ρ x • x.1)
      rw [refractorTransmission_def, refractorReflection_def, ← fresnelTransmissionCoeff_def]
      simpa only [show κ + (ε + δ) = t₀ + δ by dsimp [t₀]; ring] using
        (hsc_U _ ⟨ht_ge, ht_le⟩).2.2.1
    have hC_mono : C₀ ≤ fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ - η) :=
      hanti ⟨by linarith [hη_eps], by linarith [hη_pos, ht₀_mem.2]⟩ ht₀_mem (by linarith [hη_pos])
    refine strict_integral_of_open_subball_gap hf_lb hc₀ hf_int hU_open hU_sub hnull hft_int
      hI_Ω_pos hI_U_pos hη₀_pos hC_mono hC_close ?_ ?_ hB5
    · intro x hx
      rw [show t₀ - η = κ + (ε - η) by dsimp [t₀]; ring]
      exact (htrans x hx).2.2.1
    · intro x hx
      simpa only [show 1 - C₀ + η₀ = 1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ + δ) by
        dsimp [η₀]; ring] using htrans_U x hx
  rcases h_nondeg with h_strict_B5 | h_r1_lt | h_rt0_lt | ⟨δ, hδ_pos, h_slack⟩
  · have hgap : 0 < ((1 - C₀) * I_Ω - (μ (closure D)).toReal) / I_Ω :=
      div_pos (sub_pos.mpr h_strict_B5) hI_Ω_pos
    obtain ⟨r_c, hr_c, hcont⟩ := Metric.continuousAt_iff.mp hC₀_cont _ hgap
    set η := min (ε / 2) (r_c / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hr_c)
    have hη_eps : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hη_rc : dist (t₀ - η) t₀ < r_c := by
      rw [Real.dist_eq, show t₀ - η - t₀ = -η by ring, abs_neg, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hr_c)
    have hC_close : fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ - η) - C₀ ≤
        ((1 - C₀) * I_Ω - (μ (closure D)).toReal) / I_Ω := by
      have h1 := hcont hη_rc
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    set r' := min r₀ (min (d₀ / 2) (η * d₀ / 4))
    have hr'0 : 0 < r' := lt_min hr₀_pos (lt_min (half_pos hd₀_pos) (by positivity))
    have hr'_ub : r' ≤ η * d₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hB : (μ (closure D)).toReal ≤
        (1 - fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + (ε - η))) * I_Ω := by
      have hdiv := mul_le_mul_of_nonneg_right hC_close hI_Ω_pos.le
      rw [div_mul_cancel₀ _ hI_Ω_pos.ne'] at hdiv
      rw [show κ + (ε - η) = t₀ - η by dsimp [t₀]; ring]
      nlinarith
    refine ⟨r', hr'0, min_le_left _ _,
      admissibleDomainsGtNegOne_mono_r0 hadm hr'0 (min_le_left _ _),
      Or.inr ⟨ε - η, sub_pos.mpr hη_eps, fun x hx Q hQ r hr0 hrr' ↦ ?_, hB⟩⟩
    have h1 := ray_inner_shrunk_sub_le (x := x) hd₀_pos (hD_bounds Q hQ).1 hr0 hrr'
      ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 4 * r' / d₀ ≤ η := (div_le_iff₀ hd₀_pos).mpr (by linarith [hr'_ub])
    linarith [hB4 x hx Q hQ]
  · obtain ⟨r', hr'0, hr'r₀, hadm', hstrict⟩ := h_case_r1 h_r1_lt
    exact ⟨r', hr'0, hr'r₀, hadm', Or.inl hstrict⟩
  · by_cases h_r1 : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 < C₀
    · obtain ⟨r', hr'0, hr'r₀, hadm', hstrict⟩ := h_case_r1 h_r1
      exact ⟨r', hr'0, hr'r₀, hadm', Or.inl hstrict⟩
    · obtain ⟨η, hη, hflat⟩ :=
        (fresnelUpperBound_drop_gt_neg_one hκ₁ hκ₀ hz₁ hz₂ hA (by linarith [hε]) ht₀_lt).2
          h_rt0_lt (not_lt.mp h_r1)
      set η' := min η (ε / 2)
      have hη'_pos : 0 < η' := lt_min hη.1 (half_pos hε)
      have hη'_eps : η' < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
      have hC_eq : fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ - η') = C₀ := by
        refine le_antisymm ?_ ?_
        · dsimp [C₀]; rw [← hflat]
          exact hanti ⟨by linarith [hη.2], by linarith [hη.1, ht₀_mem.2]⟩
            ⟨by linarith [hη'_eps], by linarith [hη'_pos, ht₀_mem.2]⟩
            (by linarith [min_le_left η (ε / 2)])
        · exact hanti ⟨by linarith [hη'_eps], by linarith [hη'_pos, ht₀_mem.2]⟩ ht₀_mem
            (by linarith [hη'_pos])
      set r' := min r₀ (min (d₀ / 2) (η' * d₀ / 4))
      have hr'0 : 0 < r' := lt_min hr₀_pos (lt_min (half_pos hd₀_pos) (by positivity))
      have hr'_ub : r' ≤ η' * d₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨r', hr'0, min_le_left _ _,
        admissibleDomainsGtNegOne_mono_r0 hadm hr'0 (min_le_left _ _),
        Or.inr ⟨ε - η', sub_pos.mpr hη'_eps, fun x hx Q hQ r hr0 hrr' ↦ ?_, ?_⟩⟩
      · have h1 := ray_inner_shrunk_sub_le (x := x) hd₀_pos (hD_bounds Q hQ).1 hr0 hrr'
          ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : 4 * r' / d₀ ≤ η' := (div_le_iff₀ hd₀_pos).mpr (by linarith [hr'_ub])
        linarith [hB4 x hx Q hQ]
      · rw [show κ + (ε - η') = t₀ - η' by dsimp [t₀]; ring, hC_eq]; exact hB5
  · set η := δ / 2
    have hη_pos : 0 < η := half_pos hδ_pos
    have hη_le : η ≤ δ := by dsimp [η]; linarith
    set r' := min r₀ (min (d₀ / 2) (η * d₀ / 4))
    have hr'0 : 0 < r' := lt_min hr₀_pos (lt_min (half_pos hd₀_pos) (by positivity))
    have hr'_ub : r' ≤ η * d₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hC_le : fresnelUpperBound κ z₁ z₂ A_par A_perp (t₀ + η) ≤ C₀ := by
      have ht_le : t₀ + δ ≤ 1 := (h_slack _ (subset_closure hΩ_ne.some_mem) _ hD_ne.some_mem).trans
        (sphere_inner_unit_sub_le_one _ _)
      exact hanti ht₀_mem ⟨by linarith [ht₀_mem.1, hη_pos], by linarith [hη_le, ht_le]⟩
        (by linarith [hη_pos])
    refine ⟨r', hr'0, min_le_left _ _,
      admissibleDomainsGtNegOne_mono_r0 hadm hr'0 (min_le_left _ _),
      Or.inr ⟨ε + η, by linarith [hε, hη_pos], fun x hx Q hQ r hr0 hrr' ↦ ?_, ?_⟩⟩
    · have h1 := ray_inner_shrunk_sub_le (x := x) hd₀_pos (hD_bounds Q hQ).1 hr0 hrr'
        ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : 4 * r' / d₀ ≤ η := (div_le_iff₀ hd₀_pos).mpr (by linarith [hr'_ub])
      have hsl := h_slack x hx Q hQ
      have hδ_eq : δ = 2 * η := by dsimp [η]; ring
      dsimp only [t₀] at hsl
      linarith
    · rw [show κ + (ε + η) = t₀ + η by dsimp [t₀]; ring]
      exact hB5.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hC_le 1) hI_Ω_pos.le)

end

end Papers.arxiv_2603_10483
