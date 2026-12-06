module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Son Pham, "The local minimality of
   differentiable functions", arXiv:2602.13965, https://arxiv.org/abs/2602.13965v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13965.AnalyticLojasiewicz
public import Papers.arxiv_2602_13965.MainTheorem

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Taylor Determinacy and Local-Minimum Stability Corollaries

This module formalizes Remark 3.3(iii) and Corollaries 3.4, 3.5, 3.6, and 3.9 of Tien-Son Pham,
*"The local minimality of differentiable functions"*, `arXiv:2602.13965v1`, in Lean with standard
axioms on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Real-analytic Łojasiewicz specialization (Remark 3.3(iii))**:
  - `Papers.arxiv_2602_13965.exists_analyticAt_hasGradientLojasiewicz`: for `f` real-analytic
    at `xBar` and `{x ∈ V | gradient f x = 0} ⊆ Σ`, `HasGradientLojasiewicz Σ r f xBar` holds for
    all sufficiently large `r`.
  - `Papers.arxiv_2602_13965.localMin_stability_tfae_of_analyticAt`: full 4-way local-minimum
    stability equivalence for real-analytic `f` at sufficiently high Taylor degree `r`.
- **Corollary 3.4**:
  - `Papers.arxiv_2602_13965.taylorPoly_sub_mem_flatPerturbSet`,
    `Papers.arxiv_2602_13965.hasHornLojasiewicz_taylorPoly_of_sub_flatPerturbSet`: relative
    flatness of `taylorPoly r f xBar - f` and transfer of `HasHornLojasiewicz` from `f` to
    `taylorPoly r f xBar`.
  - `Papers.arxiv_2602_13965.isLocalMin_iff_isLocalMin_taylorPoly_of_hasHornLojasiewicz`:
    Corollary 3.4(i), equivalence between `IsLocalMin f xBar` and
    `IsLocalMin (taylorPoly r f xBar) xBar` when `taylorPoly r f` is constant on
    `Σ ∩ Metric.closedBall xBar δ₀`.
  - `Papers.arxiv_2602_13965.isLocalMin_add_of_hasHornLojasiewicz`: Corollary 3.4(ii), stability
    of `IsLocalMin f xBar` under perturbations `h` satisfying
    `|h x - h xBar| ≤ ε * Metric.infDist x Σ ^ r` near `xBar`.
- **Corollary 3.5**:
  - `Papers.arxiv_2602_13965.isLocalMin_iff_isLocalMin_taylorPoly_singleton`: Corollary 3.5(i),
    isolated-singularity specialization `Σ = {xBar}` of Taylor determinacy.
  - `Papers.arxiv_2602_13965.isLocalMin_add_of_hasHornLojasiewicz_singleton`: Corollary 3.5(ii),
    stability of `IsLocalMin f xBar` under perturbations `|h x - h xBar| ≤ ε * ‖x - xBar‖ ^ r`.
- **Corollary 3.6**:
  - `Papers.arxiv_2602_13965.hasGradientLojasiewicz_singleton_of_taylorPoly_isolated`: if
    `taylorPoly (r - 1) f xBar ≡ f xBar` and `gradient (taylorPoly r f xBar) x = 0 ↔ x = xBar`
    (`2 ≤ r`), then `HasGradientLojasiewicz {xBar} r f xBar`.
  - `Papers.arxiv_2602_13965.isLocalMin_iff_isLocalMin_taylorPoly_of_taylorPoly_isolated`,
    `Papers.arxiv_2602_13965.isLocalMin_add_of_taylorPoly_isolated`: consequent Taylor
    determinacy and perturbation stability.
- **Corollary 3.9 (unlabelled, lines 578–605)**:
  - `Papers.arxiv_2602_13965.isLocalMin_add_of_gradient_pow_bound`: for `2 ≤ r` and
    `Σ = {x ∈ V | gradient f x = 0}`, if `HasHornLojasiewicz Σ r f xBar` and `IsLocalMin f xBar`,
    then `IsLocalMin (fun x ↦ f x + h x) xBar` whenever
    `|h x - h xBar| ≤ ε * ‖gradient f x‖ ^ r` near `xBar` for sufficiently small `ε > 0`.

## Source correspondence

- Section 3, Remark 3.3(iii) (lines 436–441): `exists_analyticAt_hasGradientLojasiewicz`,
  `localMin_stability_tfae_of_analyticAt`.
- Section 3, Corollary 3.4 (lines 446–498):
  `isLocalMin_iff_isLocalMin_taylorPoly_of_hasHornLojasiewicz`,
  `isLocalMin_add_of_hasHornLojasiewicz`.
- Section 3, Corollary 3.5 (lines 502–522):
  `isLocalMin_iff_isLocalMin_taylorPoly_singleton`,
  `isLocalMin_add_of_hasHornLojasiewicz_singleton`.
- Section 3, Corollary 3.6 (lines 526–547):
  `hasGradientLojasiewicz_singleton_of_taylorPoly_isolated`,
  `isLocalMin_iff_isLocalMin_taylorPoly_of_taylorPoly_isolated`,
  `isLocalMin_add_of_taylorPoly_isolated`.
- Section 3, Corollary 3.9 (unlabelled, lines 578–605):
  `isLocalMin_add_of_gradient_pow_bound`.

## Formalization Notes

None (Corollary 3.6 uses the standard `j = 0 .. r - 1` `taylorPoly (r - 1) f xBar x = f xBar`
convention documented in `Papers.arxiv_2602_13965.TaylorFlatness`, assumes `2 ≤ r` to exclude the
degenerate `n = 0, r = 1` case, and Corollary 3.9 resolves the minor line-598 proof typo
`dist(x, Σ)^r` for `‖∇f(x)‖^r`).
-/

public section

open Filter Set Asymptotics Metric
open scoped Topology NNReal ContDiff InnerProductSpace Pointwise Gradient

namespace Papers.arxiv_2602_13965

/-! ### Private Helpers -/

private lemma gradient_eq_zero_of_isLocalMin {n r : ℕ} (hr : 1 ≤ r)
    {V : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hV : IsOpen V) (hxV : xBar ∈ V)
    (hf : ContDiffOn ℝ r f V) (hmin : IsLocalMin f xBar) :
    gradient f xBar = 0 := by
  have hr1 : ((1 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) := by exact_mod_cast hr
  have h0 := zero_mem_limitingSubdiffReal_of_isLocalMin hmin
  rw [limitingSubdiffReal_eq_singleton_gradient_of_contDiffAt
    ((hf.contDiffAt (hV.mem_nhds hxV)).of_le hr1)] at h0
  exact (Set.mem_singleton_iff.1 h0).symm

private lemma gradient_eq_zero_of_isLocalMin_contDiffAt {n r : ℕ} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ r f xBar) (hmin : IsLocalMin f xBar) :
    gradient f xBar = 0 := by
  have hr1 : ((1 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) := by exact_mod_cast hr
  have h0 := zero_mem_limitingSubdiffReal_of_isLocalMin hmin
  rw [limitingSubdiffReal_eq_singleton_gradient_of_contDiffAt (hf.of_le hr1)] at h0
  exact (Set.mem_singleton_iff.1 h0).symm

private lemma gradient_taylorPoly_homog_of_taylorPoly_pred_eq {n q : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hlow : ∀ x, taylorPoly q f xBar x = f xBar)
    {t : ℝ} (ht : 0 < t) (u : EuclideanSpace ℝ (Fin n)) :
    gradient (taylorPoly (q + 1) f xBar) (xBar + t • u) =
      (t ^ q) • gradient (taylorPoly (q + 1) f xBar) (xBar + u) := by
  let T := taylorPoly (q + 1) f xBar
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin (q + 1) ↦ EuclideanSpace ℝ (Fin n)) ℝ :=
    ((q + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (q + 1) f xBar
  have hT_eq : ∀ y, T y = f xBar + M (fun _ ↦ y - xBar) := fun y ↦ by
    dsimp [T, M]
    rw [taylorPoly_succ, hlow y]
    simp [smul_eq_mul]
  have hT_scale : ∀ (s : ℝ) (w : EuclideanSpace ℝ (Fin n)),
      T (xBar + s • w) = f xBar + s ^ (q + 1) * M (fun _ ↦ w) := fun s w ↦ by
    rw [hT_eq, add_sub_cancel_left]
    congr 1
    dsimp [M]
    simp only [smul_apply, smul_eq_mul]
    have hsmul : iteratedFDeriv ℝ (q + 1) f xBar (fun _ ↦ s • w) =
        s ^ (q + 1) * iteratedFDeriv ℝ (q + 1) f xBar (fun _ ↦ w) := by
      simpa [smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ (q + 1) f xBar).map_smul_univ
          (fun _ : Fin (q + 1) ↦ s) (fun _ : Fin (q + 1) ↦ w)
    rw [hsmul]
    ring
  have hT_cd : ContDiff ℝ ∞ T := contDiff_taylorPoly (q + 1) f xBar
  have hfd_lhs : HasFDerivAt (fun w ↦ T (xBar + t • w))
      ((fderiv ℝ T (xBar + t • u)).comp (t • ContinuousLinearMap.id ℝ _)) u := by
    have haff : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ xBar + t • w)
        (t • ContinuousLinearMap.id ℝ _) u := by
      simpa using ((hasFDerivAt_id u).const_smul t).const_add xBar
    exact (hT_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp u haff
  have hfd_one_simp : HasFDerivAt (fun w ↦ T (xBar + w)) (fderiv ℝ T (xBar + u)) u :=
    (hT_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp u
      ((hasFDerivAt_id u).const_add xBar)
  have hfd_rhs : HasFDerivAt (fun w ↦ T (xBar + t • w))
      (t ^ (q + 1) • fderiv ℝ T (xBar + u)) u := by
    have hfun : (fun w ↦ T (xBar + t • w)) = fun w ↦ (1 - t ^ (q + 1)) * f xBar +
        t ^ (q + 1) * T (xBar + w) := by
      ext w
      rw [hT_scale t w, show T (xBar + w) = T (xBar + (1 : ℝ) • w) by rw [one_smul],
        hT_scale 1 w, one_pow, one_mul]
      ring
    rw [hfun]
    simpa [smul_eq_mul] using (hfd_one_simp.const_mul (t ^ (q + 1))).const_add
      ((1 - t ^ (q + 1)) * f xBar)
  have hfd_eq : (fderiv ℝ T (xBar + t • u)).comp (t • ContinuousLinearMap.id ℝ _) =
      t ^ (q + 1) • fderiv ℝ T (xBar + u) := hfd_lhs.unique hfd_rhs
  have hfd_vec : fderiv ℝ T (xBar + t • u) = t ^ q • fderiv ℝ T (xBar + u) := by
    refine smul_right_injective (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ht.ne' ?_
    calc t • fderiv ℝ T (xBar + t • u)
        = (fderiv ℝ T (xBar + t • u)).comp (t • ContinuousLinearMap.id ℝ _) := by
            ext v; simp
      _ = t ^ (q + 1) • fderiv ℝ T (xBar + u) := hfd_eq
      _ = (t * t ^ q) • fderiv ℝ T (xBar + u) := by rw [pow_succ']
      _ = t • (t ^ q • fderiv ℝ T (xBar + u)) := mul_smul t (t ^ q) _
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ T (xBar + t • u)) =
    (t ^ q) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ T (xBar + u))
  rw [hfd_vec, map_smul]

/-! ### Section 3.3: Real-Analytic Łojasiewicz Specialization (Remark 3.3(iii)) -/

/-- **Remark 3.3(iii)**: if `f : EuclideanSpace ℝ (Fin n) → ℝ` is real-analytic at `xBar` and
`{x ∈ V | gradient f x = 0} ⊆ «Σ»` on `V ∈ 𝓝 xBar`, then there exists `m ≥ 1` such that
`HasGradientLojasiewicz «Σ» r f xBar` holds for every `r ≥ m + 1`. -/
theorem exists_analyticAt_hasGradientLojasiewicz {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {V «Σ» : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticAt ℝ f xBar) (hV : V ∈ 𝓝 xBar)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ r : ℕ, m + 1 ≤ r → HasGradientLojasiewicz «Σ» r f xBar :=
  exists_analyticAt_gradient_lojasiewicz_nat hf hV hcrit

/-- When `xBar ∈ V` (`V` open) is a local minimum of a real-analytic function `f` and
`{x ∈ V | gradient f x = 0} ⊆ «Σ»`, there exists `m ≥ 1` such that for all `r ≥ m + 1`,
`HasGradientLojasiewicz «Σ» r f xBar` holds and the four local-minimum stability conditions in
`localMin_stability_tfae_of_two_le` all hold simultaneously. -/
theorem localMin_stability_tfae_of_analyticAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {V «Σ» : Set (EuclideanSpace ℝ (Fin n))}
    (hf : AnalyticAt ℝ f xBar) (hV : IsOpen V) (hxV : xBar ∈ V)
    (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ») (hmin : IsLocalMin f xBar) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ r : ℕ, m + 1 ≤ r →
      HasGradientLojasiewicz «Σ» r f xBar ∧
      IsFlatPerturbStable «Σ» r f xBar ∧
      HasValueLojasiewicz «Σ» r f xBar ∧
      HasMixedLojasiewicz «Σ» r f xBar ∧
      HasHornLojasiewicz «Σ» r f xBar := by
  obtain ⟨m, hm, hr_imp⟩ := exists_analyticAt_hasGradientLojasiewicz hf (hV.mem_nhds hxV) hcrit
  obtain ⟨U₀, hU₀_nhds, hfU₀⟩ := hf.contDiffAt.contDiffOn (m := ∞) le_top (fun _ ↦ rfl)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU₀_nhds (hV.mem_nhds hxV))
  let U := Metric.ball xBar ρ
  have hU : IsOpen U := Metric.isOpen_ball
  have hxU : xBar ∈ U := Metric.mem_ball_self hρ
  have hUV : U ⊆ V := hball.trans Set.inter_subset_right
  have hcritU : {x ∈ U | gradient f x = 0} ⊆ «Σ» :=
    fun x hx ↦ hcrit ⟨hUV hx.1, hx.2⟩
  have hfU : ContDiffOn ℝ ∞ f U := hfU₀.mono (hball.trans Set.inter_subset_left)
  refine ⟨m, hm, fun r hr ↦ ?_⟩
  have hfr : ContDiffOn ℝ r f U := hfU.of_le (by simp)
  have hgrad := hr_imp r hr
  have htfae := localMin_stability_tfae_of_two_le (by omega : 2 ≤ r) hU hxU hfr hcritU hmin
  have hhorn : HasHornLojasiewicz «Σ» r f xBar := hgrad.hasHornLojasiewicz
  have hmix : HasMixedLojasiewicz «Σ» r f xBar := (htfae.out 3 4).2 hhorn
  have hval : HasValueLojasiewicz «Σ» r f xBar := (htfae.out 2 3).2 hmix
  have hstab : IsFlatPerturbStable «Σ» r f xBar := (htfae.out 1 2).2 hval
  exact ⟨hgrad, hstab, hval, hmix, hhorn⟩

/-! ### Corollary 3.4: Relative Taylor Determinacy and Stability -/

/-- If `taylorPoly r f z = taylorPoly r f xBar` on `«Σ» ∩ Metric.closedBall xBar δ₀` (`0 < δ₀`),
then `taylorPoly r f xBar - f` belongs to `flatPerturbSet «Σ» r xBar`. -/
theorem taylorPoly_sub_mem_flatPerturbSet {n r : ℕ}
    {«Σ» V : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hV : IsOpen V) (hxV : xBar ∈ V)
    (hf : ContDiffOn ℝ r f V) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hconst : ∀ z ∈ «Σ» ∩ Metric.closedBall xBar δ₀, ∀ x,
      taylorPoly r f z x = taylorPoly r f xBar x) :
    (fun x ↦ taylorPoly r f xBar x - f x) ∈ flatPerturbSet «Σ» r xBar := by
  let T := taylorPoly r f xBar
  let U := V ∩ Metric.ball xBar δ₀
  have hU : IsOpen U := hV.inter Metric.isOpen_ball
  have hxU : xBar ∈ U := ⟨hxV, Metric.mem_ball_self hδ₀⟩
  have hT_on : ContDiffOn ℝ r T U :=
    ((contDiff_taylorPoly r f xBar).of_le (by simp)).contDiffOn
  refine mem_flatPerturbSet_iff.2 ⟨U, hU, hxU, hT_on.sub (hf.mono Set.inter_subset_left), ?_⟩
  intro z hz x
  have hz_cb : z ∈ «Σ» ∩ Metric.closedBall xBar δ₀ :=
    ⟨hz.1, Metric.ball_subset_closedBall hz.2.2⟩
  rw [taylorPoly_sub (((contDiff_taylorPoly r f xBar).of_le (by simp)).contDiffAt)
    (hf.contDiffAt (hV.mem_nhds hz.2.1)) x]
  rw [taylorPoly_taylorPoly_eq f xBar z x, hconst z hz_cb x, sub_self]

/-- If `1 ≤ r`, `xBar ∈ «Σ»`, `HasHornLojasiewicz «Σ» r f xBar` holds, and
`taylorPoly r f xBar - f ∈ flatPerturbSet «Σ» r xBar`, then `taylorPoly r f xBar` also satisfies
`HasHornLojasiewicz «Σ» r (taylorPoly r f xBar) xBar`. -/
theorem hasHornLojasiewicz_taylorPoly_of_sub_flatPerturbSet {n r : ℕ} (hr : 1 ≤ r)
    {«Σ» V : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hV : IsOpen V) (hxV : xBar ∈ V)
    (hf : ContDiffOn ℝ r f V) (hxSigma : xBar ∈ «Σ»)
    (hHorn : HasHornLojasiewicz «Σ» r f xBar)
    (hg_mem : (fun x ↦ taylorPoly r f xBar x - f x) ∈ flatPerturbSet «Σ» r xBar) :
    HasHornLojasiewicz «Σ» r (taylorPoly r f xBar) xBar := by
  rcases hHorn with ⟨c, hc, δ₁, hδ₁, wBar, hwBar, hbd⟩
  let T := taylorPoly r f xBar
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ T x - f x
  obtain ⟨δ₂, hδ₂, hg_bd⟩ :=
    flatPerturbSet_small_bounds_of_mem hr hxSigma hg_mem (lt_min (half_pos hwBar) (half_pos hc))
  obtain ⟨rV, hrV, hballV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds hxV)
  set δ' : ℝ := min (min δ₁ δ₂) (rV / 2)
  refine ⟨c / 2, half_pos hc, δ', lt_min (lt_min hδ₁ hδ₂) (half_pos hrV),
    wBar / 2, half_pos hwBar, fun x hx ↦ ?_⟩
  set d : ℝ := Metric.infDist x «Σ»
  have hx_δ₁ : x ∈ Metric.closedBall xBar δ₁ :=
    Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) hx.2
  have hx_δ₂ : x ∈ Metric.closedBall xBar δ₂ :=
    Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _)) hx.2
  have hx_V : x ∈ V := hballV (Metric.closedBall_subset_ball
    ((min_le_right _ _).trans_lt (half_lt_self hrV)) hx.2)
  have hg_val : |g x| ≤ (wBar / 2) * d ^ r :=
    (hg_bd x hx_δ₂).1.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg Metric.infDist_nonneg r))
  have hg_grad : ‖gradient g x‖ ≤ (c / 2) * d ^ (r - 1) :=
    (hg_bd x hx_δ₂).2.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg Metric.infDist_nonneg (r - 1)))
  have hT_horn : |T x - T xBar| ≤ (wBar / 2) * d ^ r := mem_hornNhd_iff.1 hx.1
  have hf_horn : x ∈ hornNhd «Σ» r f xBar wBar := by
    rw [mem_hornNhd_iff]
    have hfx_sub : f x - f xBar = (T x - T xBar) - g x := by
      dsimp [g, T]; rw [taylorPoly_self]; ring
    calc |f x - f xBar|
        = |(T x - T xBar) - g x| := by rw [hfx_sub]
      _ ≤ |T x - T xBar| + |g x| := abs_sub _ _
      _ ≤ (wBar / 2) * d ^ r + (wBar / 2) * d ^ r := add_le_add hT_horn hg_val
      _ = wBar * d ^ r := by ring
  have hf_grad_ge : c * d ^ (r - 1) ≤ ‖gradient f x‖ := hbd x ⟨hf_horn, hx_δ₁⟩
  have hr1 : ((1 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) := by exact_mod_cast hr
  have hf_diff : DifferentiableAt ℝ f x :=
    ((hf.contDiffAt (hV.mem_nhds hx_V)).of_le hr1).differentiableAt one_ne_zero
  have hT_diff : DifferentiableAt ℝ T x :=
    (contDiff_taylorPoly r f xBar).contDiffAt.differentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ g x := hT_diff.sub hf_diff
  have hgrad_add : gradient T x = gradient f x + gradient g x := by
    have hfun : T = f + g := by ext y; dsimp [g]; ring
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ T x) =
      gradient f x + gradient g x
    rw [hfun, fderiv_add hf_diff hg_diff, map_add]
    rfl
  have htri : ‖gradient f x‖ ≤ ‖gradient T x‖ + ‖gradient g x‖ := by
    have heq : gradient f x = gradient T x - gradient g x := eq_sub_of_add_eq hgrad_add.symm
    rw [heq]; exact norm_sub_le _ _
  linarith

/-- **Corollary 3.4(i)**: if `1 ≤ r`, `f` is `C^r` on an open neighbourhood `V` of
`xBar`, `{x ∈ V | gradient f x = 0} ⊆ «Σ»`, `HasHornLojasiewicz «Σ» r f xBar` holds, and
`taylorPoly r f z = taylorPoly r f xBar` for all `z ∈ «Σ» ∩ Metric.closedBall xBar δ₀` (`0 < δ₀`),
then `f` has a local minimum at `xBar` if and only if `taylorPoly r f xBar` has a local minimum at
`xBar`. -/
theorem isLocalMin_iff_isLocalMin_taylorPoly_of_hasHornLojasiewicz {n r : ℕ} (hr : 1 ≤ r)
    {«Σ» V : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hV : IsOpen V) (hxV : xBar ∈ V)
    (hf : ContDiffOn ℝ r f V) (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ»)
    (hHorn : HasHornLojasiewicz «Σ» r f xBar) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hconst : ∀ z ∈ «Σ» ∩ Metric.closedBall xBar δ₀, ∀ x,
      taylorPoly r f z x = taylorPoly r f xBar x) :
    IsLocalMin f xBar ↔ IsLocalMin (taylorPoly r f xBar) xBar := by
  let T := taylorPoly r f xBar
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ T x - f x
  constructor
  · intro hmin
    have hxSigma : xBar ∈ «Σ» :=
      hcrit ⟨hxV, gradient_eq_zero_of_isLocalMin hr hV hxV hf hmin⟩
    have hg_mem : g ∈ flatPerturbSet «Σ» r xBar :=
      taylorPoly_sub_mem_flatPerturbSet hV hxV hf hδ₀ hconst
    have hstab := hHorn.isFlatPerturbStable_of_isLocalMin hr hV hxV hf
      (subset_closure hxSigma) hmin g hg_mem
    have hfun : (fun x ↦ f x + g x) = T := by ext x; dsimp [g]; ring
    rwa [hfun] at hstab
  · intro hminT
    have hgradT0 : gradient T xBar = 0 :=
      gradient_eq_zero_of_isLocalMin_contDiffAt hr
        (((contDiff_taylorPoly r f xBar).of_le (by simp)).contDiffAt) hminT
    have hgradf0 : gradient f xBar = 0 := by
      rw [← gradient_taylorPoly_self hr (hf.contDiffAt (hV.mem_nhds hxV))]
      exact hgradT0
    have hxSigma : xBar ∈ «Σ» := hcrit ⟨hxV, hgradf0⟩
    have hg_mem : g ∈ flatPerturbSet «Σ» r xBar :=
      taylorPoly_sub_mem_flatPerturbSet hV hxV hf hδ₀ hconst
    have hHornT : HasHornLojasiewicz «Σ» r T xBar :=
      hasHornLojasiewicz_taylorPoly_of_sub_flatPerturbSet hr hV hxV hf hxSigma hHorn hg_mem
    have hstabT := hHornT.isFlatPerturbStable_of_isLocalMin hr isOpen_univ (mem_univ xBar)
      ((contDiff_taylorPoly r f xBar).of_le (by simp)).contDiffOn
      (subset_closure hxSigma) hminT (fun x ↦ -g x) (neg_mem_flatPerturbSet hg_mem)
    have hfun : (fun x ↦ T x + -g x) = f := by ext x; dsimp [g]; ring
    rwa [hfun] at hstabT

/-- **Corollary 3.4(ii)**: under `1 ≤ r`, `f` of class `C^r` on an open
neighbourhood `V` of `xBar`, `{x ∈ V | gradient f x = 0} ⊆ «Σ»`, `HasHornLojasiewicz «Σ» r f xBar`,
and `IsLocalMin f xBar`, there exists `ε₀ > 0` such that `f + h` has a local minimum at `xBar`
for every `h : EuclideanSpace ℝ (Fin n) → ℝ` satisfying
`∀ᶠ x in 𝓝 xBar, |h x - h xBar| ≤ ε₀ * Metric.infDist x «Σ» ^ r`. -/
theorem isLocalMin_add_of_hasHornLojasiewicz {n r : ℕ} (hr : 1 ≤ r)
    {«Σ» V : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hV : IsOpen V) (hxV : xBar ∈ V)
    (hf : ContDiffOn ℝ r f V) (hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ»)
    (hHorn : HasHornLojasiewicz «Σ» r f xBar) (hmin : IsLocalMin f xBar) :
    ∃ ε₀ > (0 : ℝ), ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ᶠ x in 𝓝 xBar, |h x - h xBar| ≤ ε₀ * Metric.infDist x «Σ» ^ r) →
      IsLocalMin (fun x ↦ f x + h x) xBar := by
  have hxSigma : xBar ∈ «Σ» :=
    hcrit ⟨hxV, gradient_eq_zero_of_isLocalMin hr hV hxV hf hmin⟩
  obtain ⟨c', hc', δ', hδ', hval⟩ :=
    hHorn.hasValueLojasiewicz_of_isLocalMin hr hV hxV hf (subset_closure hxSigma) hmin
  refine ⟨c' / 2, half_pos hc', fun h hh ↦ ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds xBar hδ', hh] with x hx_cb hh_x
  change f xBar + h xBar ≤ f x + h x
  have hf_ge : c' * Metric.infDist x «Σ» ^ r ≤ f x - f xBar := hval x hx_cb
  have hh_ge : -((c' / 2) * Metric.infDist x «Σ» ^ r) ≤ h x - h xBar := (abs_le.1 hh_x).1
  have hd_nn : 0 ≤ (c' / 2) * Metric.infDist x «Σ» ^ r :=
    mul_nonneg (half_pos hc').le (pow_nonneg Metric.infDist_nonneg r)
  linarith

/-! ### Corollary 3.5: Isolated-Singularity Taylor Determinacy and Stability -/

/-- **Corollary 3.5(i)**: if `1 ≤ r`, `f` is `C^r` at `xBar`, and there exist
`c > 0`, `δ > 0`, and `wBar > 0` such that `c * ‖x - xBar‖ ^ (r - 1) ≤ ‖gradient f x‖` for all
`x ∈ Metric.closedBall xBar δ` with `|f x - f xBar| ≤ wBar * ‖x - xBar‖ ^ r`, then `f` has a local
minimum at `xBar` if and only if `taylorPoly r f xBar` has a local minimum at `xBar`. -/
theorem isLocalMin_iff_isLocalMin_taylorPoly_singleton {n r : ℕ} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ r f xBar)
    (hHorn : ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ wBar > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ,
        |f x - f xBar| ≤ wBar * ‖x - xBar‖ ^ r →
        c * ‖x - xBar‖ ^ (r - 1) ≤ ‖gradient f x‖) :
    IsLocalMin f xBar ↔ IsLocalMin (taylorPoly r f xBar) xBar := by
  obtain ⟨U, hU_nhds, hfU⟩ := hf.contDiffOn (m := r) le_rfl (by simp)
  obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.1 hU_nhds
  let B := Metric.ball xBar rU
  have hB : IsOpen B := Metric.isOpen_ball
  have hxB : xBar ∈ B := Metric.mem_ball_self hrU
  have hfB : ContDiffOn ℝ r f B := hfU.mono hballU
  have hHorn_set : HasHornLojasiewicz ({xBar} : Set (EuclideanSpace ℝ (Fin n))) r f xBar := by
    rcases hHorn with ⟨c, hc, δ, hδ, wBar, hwBar, hbd⟩
    refine ⟨c, hc, δ, hδ, wBar, hwBar, fun x hx ↦ ?_⟩
    have h1 := mem_hornNhd_iff.1 hx.1
    rw [Metric.infDist_singleton, dist_eq_norm] at h1 ⊢
    exact hbd x hx.2 h1
  let T := taylorPoly r f xBar
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ T x - f x
  have hg_mem : g ∈ flatPerturbSet ({xBar} : Set (EuclideanSpace ℝ (Fin n))) r xBar :=
    taylorPoly_sub_mem_flatPerturbSet hB hxB hfB one_pos
      (by rintro z ⟨hz, _⟩ _; rw [mem_singleton_iff.1 hz])
  constructor
  · intro hmin
    have hstab := hHorn_set.isFlatPerturbStable_of_isLocalMin hr hB hxB hfB
      (subset_closure (mem_singleton xBar)) hmin g hg_mem
    have hfun : (fun x ↦ f x + g x) = T := by ext x; dsimp [g]; ring
    rwa [hfun] at hstab
  · intro hminT
    have hHornT : HasHornLojasiewicz ({xBar} : Set (EuclideanSpace ℝ (Fin n))) r T xBar :=
      hasHornLojasiewicz_taylorPoly_of_sub_flatPerturbSet hr hB hxB hfB (mem_singleton xBar)
        hHorn_set hg_mem
    have hstabT := hHornT.isFlatPerturbStable_of_isLocalMin hr isOpen_univ (mem_univ xBar)
      ((contDiff_taylorPoly r f xBar).of_le (by simp)).contDiffOn
      (subset_closure (mem_singleton xBar)) hminT (fun x ↦ -g x) (neg_mem_flatPerturbSet hg_mem)
    have hfun : (fun x ↦ T x + -g x) = f := by ext x; dsimp [g]; ring
    rwa [hfun] at hstabT

/-- **Corollary 3.5(ii)**: under the isolated-singularity horn-neighbourhood
Łojasiewicz inequality of Corollary 3.5, if `f` has a local minimum at `xBar`, then there exists
`ε₀ > 0` such that `f + h` has a local minimum at `xBar` whenever
`∀ᶠ x in 𝓝 xBar, |h x - h xBar| ≤ ε₀ * ‖x - xBar‖ ^ r`. -/
theorem isLocalMin_add_of_hasHornLojasiewicz_singleton {n r : ℕ} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ r f xBar)
    (hHorn : ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ wBar > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ,
        |f x - f xBar| ≤ wBar * ‖x - xBar‖ ^ r →
        c * ‖x - xBar‖ ^ (r - 1) ≤ ‖gradient f x‖)
    (hmin : IsLocalMin f xBar) :
    ∃ ε₀ > (0 : ℝ), ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ᶠ x in 𝓝 xBar, |h x - h xBar| ≤ ε₀ * ‖x - xBar‖ ^ r) →
      IsLocalMin (fun x ↦ f x + h x) xBar := by
  obtain ⟨U, hU_nhds, hfU⟩ := hf.contDiffOn (m := r) le_rfl (by simp)
  obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.1 hU_nhds
  let B := Metric.ball xBar rU
  have hB : IsOpen B := Metric.isOpen_ball
  have hxB : xBar ∈ B := Metric.mem_ball_self hrU
  have hfB : ContDiffOn ℝ r f B := hfU.mono hballU
  have hHorn_set : HasHornLojasiewicz ({xBar} : Set (EuclideanSpace ℝ (Fin n))) r f xBar := by
    rcases hHorn with ⟨c, hc, δ, hδ, wBar, hwBar, hbd⟩
    refine ⟨c, hc, δ, hδ, wBar, hwBar, fun x hx ↦ ?_⟩
    have h1 := mem_hornNhd_iff.1 hx.1
    rw [Metric.infDist_singleton, dist_eq_norm] at h1 ⊢
    exact hbd x hx.2 h1
  obtain ⟨c', hc', δ', hδ', hval⟩ :=
    hHorn_set.hasValueLojasiewicz_of_isLocalMin hr hB hxB hfB
      (subset_closure (mem_singleton xBar)) hmin
  refine ⟨c' / 2, half_pos hc', fun h hh ↦ ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds xBar hδ', hh] with x hx_cb hh_x
  change f xBar + h xBar ≤ f x + h x
  have hf_ge : c' * ‖x - xBar‖ ^ r ≤ f x - f xBar := by
    simpa [Metric.infDist_singleton, dist_eq_norm] using hval x hx_cb
  have hh_ge : -((c' / 2) * ‖x - xBar‖ ^ r) ≤ h x - h xBar := (abs_le.1 hh_x).1
  have hd_nn : 0 ≤ (c' / 2) * ‖x - xBar‖ ^ r :=
    mul_nonneg (half_pos hc').le (pow_nonneg (norm_nonneg _) r)
  linarith

/-! ### Corollary 3.6: Isolated Leading Homogeneous Gradient Zero -/

/-- **Corollary 3.6 (gradient bound)**: if `2 ≤ r`, `f` is `C^r` at `xBar`,
`taylorPoly (r - 1) f xBar x = f xBar` for all `x`, and
`gradient (taylorPoly r f xBar) x = 0 ↔ x = xBar`, then `HasGradientLojasiewicz {xBar} r f xBar`
holds (i.e. `c * ‖x - xBar‖ ^ (r - 1) ≤ ‖gradient f x‖` near `xBar` for some `c > 0`). -/
theorem hasGradientLojasiewicz_singleton_of_taylorPoly_isolated {n r : ℕ} (hr : 2 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ r f xBar)
    (hlow : ∀ x, taylorPoly (r - 1) f xBar x = f xBar)
    (hiso : ∀ x, gradient (taylorPoly r f xBar) x = 0 ↔ x = xBar) :
    HasGradientLojasiewicz ({xBar} : Set (EuclideanSpace ℝ (Fin n))) r f xBar := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one] at hlow
  let T := taylorPoly (q + 1) f xBar
  have hT_homog : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin n)), 0 < t →
      ‖gradient T (xBar + t • u)‖ = t ^ q * ‖gradient T (xBar + u)‖ := fun t u ht ↦ by
    rw [gradient_taylorPoly_homog_of_taylorPoly_pred_eq hlow ht u, norm_smul,
      Real.norm_of_nonneg (pow_nonneg ht.le q)]
  have hT_sphere : ∃ c > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      2 * c * ‖x - xBar‖ ^ q ≤ ‖gradient T x‖ := by
    by_cases hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty
    · have hcont_g : Continuous fun u : EuclideanSpace ℝ (Fin n) ↦ ‖gradient T (xBar + u)‖ :=
        continuous_norm.comp
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
            (((contDiff_taylorPoly (q + 1) f xBar).continuous_fderiv (by simp)).comp
              (continuous_const.add continuous_id)))
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hS_ne
          hcont_g.continuousOn
      have hu₀_ne : xBar + u₀ ≠ xBar := fun heq ↦ by
        have hu0 : u₀ = 0 := by simpa using sub_eq_zero.2 heq
        rw [Metric.mem_sphere, dist_zero_right, hu0, norm_zero] at hu₀_mem
        norm_num at hu₀_mem
      have hm₀_pos : 0 < ‖gradient T (xBar + u₀)‖ :=
        norm_pos_iff.2 fun h0 ↦ hu₀_ne ((hiso (xBar + u₀)).1 h0)
      refine ⟨‖gradient T (xBar + u₀)‖ / 2, half_pos hm₀_pos, fun x ↦ ?_⟩
      rcases eq_or_ne x xBar with rfl | hx_ne
      · rw [sub_self, norm_zero, zero_pow (by omega : q ≠ 0), mul_zero]
        exact norm_nonneg _
      · set t : ℝ := ‖x - xBar‖
        have ht_pos : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hx_ne)
        let u : EuclideanSpace ℝ (Fin n) := t⁻¹ • (x - xBar)
        have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          dsimp [u]
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 ht_pos).le, inv_mul_cancel₀ ht_pos.ne']
        have hx_eq : xBar + t • u = x := by
          dsimp [u]
          rw [← mul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
        rw [← hx_eq, hT_homog t u ht_pos]
        have hmin_u : ‖gradient T (xBar + u₀)‖ ≤ ‖gradient T (xBar + u)‖ := hu₀_min hu_mem
        have htwo : 2 * (‖gradient T (xBar + u₀)‖ / 2) = ‖gradient T (xBar + u₀)‖ := by ring
        rw [htwo, mul_comm]
        exact mul_le_mul_of_nonneg_left hmin_u (pow_nonneg ht_pos.le q)
    · refine ⟨1, one_pos, fun x ↦ ?_⟩
      have hx_eq : x = xBar := by
        by_contra hx_ne
        set t : ℝ := ‖x - xBar‖
        have ht_pos : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hx_ne)
        refine hS_ne ⟨t⁻¹ • (x - xBar), ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_pos.2 ht_pos).le, inv_mul_cancel₀ ht_pos.ne']
      subst hx_eq
      rw [sub_self, norm_zero, zero_pow (by omega : q ≠ 0), mul_zero]
      exact norm_nonneg _
  obtain ⟨c, hc, hT_bd⟩ := hT_sphere
  have hrem := (Asymptotics.isLittleO_iff.1
    (gradient_taylorPoly_isLittleO_remainder (Nat.succ_pos q) hf)) hc
  rw [Nat.succ_sub_one] at hrem
  obtain ⟨δ, hδ, hball_rem⟩ := Metric.mem_nhds_iff.1 hrem
  refine ⟨c, hc, δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
  rw [Metric.infDist_singleton, dist_eq_norm, Nat.succ_sub_one]
  have hx_ball : x ∈ Metric.ball xBar δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ) hx
  have herr : ‖gradient f x - gradient T x‖ ≤ c * ‖x - xBar‖ ^ q := by
    simpa [T, Real.norm_of_nonneg (pow_nonneg (norm_nonneg (x - xBar)) q)] using hball_rem hx_ball
  have htri : ‖gradient T x‖ ≤ ‖gradient f x‖ + ‖gradient f x - gradient T x‖ := calc
    ‖gradient T x‖ = ‖gradient f x - (gradient f x - gradient T x)‖ := by congr 1; abel
    _ ≤ ‖gradient f x‖ + ‖gradient f x - gradient T x‖ := norm_sub_le _ _
  have h1 := hT_bd x
  linarith

/-- **Corollary 3.6 (Taylor determinacy)**: under the isolated leading homogeneous
gradient zero condition of `hasGradientLojasiewicz_singleton_of_taylorPoly_isolated`, `f` has a
local minimum at `xBar` if and only if `taylorPoly r f xBar` has a local minimum at `xBar`. -/
theorem isLocalMin_iff_isLocalMin_taylorPoly_of_taylorPoly_isolated {n r : ℕ} (hr : 2 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ r f xBar)
    (hlow : ∀ x, taylorPoly (r - 1) f xBar x = f xBar)
    (hiso : ∀ x, gradient (taylorPoly r f xBar) x = 0 ↔ x = xBar) :
    IsLocalMin f xBar ↔ IsLocalMin (taylorPoly r f xBar) xBar := by
  obtain ⟨c, hc, δ, hδ, hbd⟩ :=
    hasGradientLojasiewicz_singleton_of_taylorPoly_isolated hr hf hlow hiso
  refine isLocalMin_iff_isLocalMin_taylorPoly_singleton (by omega) hf
    ⟨c, hc, δ, hδ, 1, one_pos, fun x hx _ ↦ ?_⟩
  simpa [Metric.infDist_singleton, dist_eq_norm] using hbd x hx

/-- **Corollary 3.6 (perturbation stability)**: under the hypotheses of
`hasGradientLojasiewicz_singleton_of_taylorPoly_isolated`, if `f` has a local minimum at `xBar`,
then there exists `ε₀ > 0` such that `f + h` has a local minimum at `xBar` whenever
`∀ᶠ x in 𝓝 xBar, |h x - h xBar| ≤ ε₀ * ‖x - xBar‖ ^ r`. -/
theorem isLocalMin_add_of_taylorPoly_isolated {n r : ℕ} (hr : 2 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ r f xBar)
    (hlow : ∀ x, taylorPoly (r - 1) f xBar x = f xBar)
    (hiso : ∀ x, gradient (taylorPoly r f xBar) x = 0 ↔ x = xBar)
    (hmin : IsLocalMin f xBar) :
    ∃ ε₀ > (0 : ℝ), ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ᶠ x in 𝓝 xBar, |h x - h xBar| ≤ ε₀ * ‖x - xBar‖ ^ r) →
      IsLocalMin (fun x ↦ f x + h x) xBar := by
  obtain ⟨c, hc, δ, hδ, hbd⟩ :=
    hasGradientLojasiewicz_singleton_of_taylorPoly_isolated hr hf hlow hiso
  refine isLocalMin_add_of_hasHornLojasiewicz_singleton (by omega) hf
    ⟨c, hc, δ, hδ, 1, one_pos, fun x hx _ ↦ ?_⟩ hmin
  simpa [Metric.infDist_singleton, dist_eq_norm] using hbd x hx

/-! ### Corollary 3.9 (Unlabelled): Stability Under Gradient-Power Perturbations -/

/-- **Corollary 3.9** (unlabelled, `TaylorPolynomial.tex` lines 578–605): if `2 ≤ r`, `f` is `C^r`
on an open neighbourhood `V` of `xBar`, `«Σ» = {x ∈ V | gradient f x = 0}`,
`HasHornLojasiewicz «Σ» r f xBar` holds, and `f` has a local minimum at `xBar`, then there exists
`ε₀ > 0` such that `f + h` has a local minimum at `xBar` for every
`h : EuclideanSpace ℝ (Fin n) → ℝ` satisfying
`∀ᶠ x in 𝓝 xBar, |h x - h xBar| ≤ ε₀ * ‖gradient f x‖ ^ r`. -/
theorem isLocalMin_add_of_gradient_pow_bound {n r : ℕ} (hr : 2 ≤ r)
    {«Σ» V : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hV : IsOpen V) (hxV : xBar ∈ V)
    (hf : ContDiffOn ℝ r f V) (hSigma : «Σ» = {x ∈ V | gradient f x = 0})
    (hHorn : HasHornLojasiewicz «Σ» r f xBar) (hmin : IsLocalMin f xBar) :
    ∃ ε₀ > (0 : ℝ), ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ᶠ x in 𝓝 xBar, |h x - h xBar| ≤ ε₀ * ‖gradient f x‖ ^ r) →
      IsLocalMin (fun x ↦ f x + h x) xBar := by
  have hcrit : {x ∈ V | gradient f x = 0} ⊆ «Σ» := hSigma.superset
  obtain ⟨ε₁, hε₁, hstab₁⟩ :=
    isLocalMin_add_of_hasHornLojasiewicz (by omega) hV hxV hf hcrit hHorn hmin
  obtain ⟨rV, hrV, hballV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds hxV)
  have h1 : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ (r : ℕ) := by
    have hr2 : ((2 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) := by exact_mod_cast hr
    exact_mod_cast hr2
  have hgrad_cd1 : ContDiffOn ℝ 1 (gradient f) (Metric.ball xBar rV) := fun y hy ↦ by
    have hfd_at : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
      ((hf.mono hballV).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).fderiv_right (m := 1) h1
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp y
      hfd_at).contDiffWithinAt
  have hcont_df : ContinuousOn (fderiv ℝ (gradient f)) (Metric.closedBall xBar (rV / 2)) := by
    have h1' : ContinuousOn (fderiv ℝ (gradient f)) (Metric.ball xBar rV) := fun y hy ↦
      ((hgrad_cd1.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).fderiv_right
        (m := 0) le_rfl).continuousAt.continuousWithinAt
    exact h1'.mono (Metric.closedBall_subset_ball (half_lt_self hrV))
  obtain ⟨y₀, _, hy₀_max⟩ :=
    (isCompact_closedBall xBar (rV / 2)).exists_isMaxOn
      ⟨xBar, Metric.mem_closedBall_self (half_pos hrV).le⟩
      (continuous_norm.comp_continuousOn hcont_df)
  let L : ℝ := max 1 ‖fderiv ℝ (gradient f) y₀‖
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : ℝ≥0 := Real.toNNReal L
  have hK_coe : (K : ℝ) = L := Real.coe_toNNReal L hL_pos.le
  have hgrad_lip : ∀ x ∈ Metric.closedBall xBar (rV / 2), ∀ z ∈ Metric.closedBall xBar (rV / 2),
      ‖gradient f x - gradient f z‖ ≤ L * dist x z := by
    have hlip := (convex_closedBall xBar (rV / 2)).lipschitzOnWith_of_nnNorm_fderiv_le (C := K)
      (fun y hy ↦ (hgrad_cd1.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (half_lt_self hrV) hy))).differentiableAt one_ne_zero)
      (fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, hK_coe]
        exact (hy₀_max hy).trans (le_max_right (1 : ℝ) ‖fderiv ℝ (gradient f) y₀‖))
    intro x hx z hz
    have h1'' := hlip.dist_le_mul x hx z hz
    rw [dist_eq_norm, hK_coe] at h1''
    exact h1''
  have hxSigma : xBar ∈ «Σ» := by
    rw [hSigma]; exact ⟨hxV, gradient_eq_zero_of_isLocalMin (by omega) hV hxV hf hmin⟩
  have hgrad_le_dist : ∀ x ∈ Metric.ball xBar (rV / 6),
      ‖gradient f x‖ ≤ L * Metric.infDist x «Σ» := by
    intro x hx
    have hx_dist : dist x xBar < rV / 6 := Metric.mem_ball.1 hx
    have hd_lt : Metric.infDist x «Σ» < rV / 6 :=
      (Metric.infDist_le_dist_of_mem hxSigma).trans_lt hx_dist
    have hx_cb : x ∈ Metric.closedBall xBar (rV / 2) :=
      Metric.mem_closedBall.2 (hx_dist.le.trans (by linarith))
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set η' : ℝ := min (η / L) (rV / 6 - Metric.infDist x «Σ»)
    have hη' : 0 < η' := lt_min (div_pos hη hL_pos) (sub_pos.2 hd_lt)
    obtain ⟨z, hzSigma, hxz⟩ := (Metric.infDist_lt_iff ⟨xBar, hxSigma⟩).1
      (lt_add_of_pos_right _ hη')
    have hz_xBar : dist z xBar < rV / 2 := by
      have : η' ≤ rV / 6 - Metric.infDist x «Σ» := min_le_right _ _
      linarith [dist_triangle z x xBar, dist_comm z x]
    have hgradz : gradient f z = 0 := by
      rw [hSigma] at hzSigma; exact hzSigma.2
    have hxz_le : dist x z ≤ Metric.infDist x «Σ» + η / L := by
      have hmin_le : η' ≤ η / L := min_le_left _ _
      linarith [hxz.le]
    calc ‖gradient f x‖
        = ‖gradient f x - gradient f z‖ := by rw [hgradz, sub_zero]
      _ ≤ L * dist x z := hgrad_lip x hx_cb z (Metric.mem_closedBall.2 hz_xBar.le)
      _ ≤ L * (Metric.infDist x «Σ» + η / L) := mul_le_mul_of_nonneg_left hxz_le hL_pos.le
      _ = L * Metric.infDist x «Σ» + η := by
          rw [mul_add, mul_div_cancel₀ _ hL_pos.ne']
  refine ⟨ε₁ / L ^ r, div_pos hε₁ (pow_pos hL_pos r), fun h hh ↦ hstab₁ h ?_⟩
  filter_upwards [Metric.ball_mem_nhds xBar (div_pos hrV (by norm_num : (0 : ℝ) < 6)), hh] with
    x hx_ball hh_x
  have hpow : ‖gradient f x‖ ^ r ≤ (L * Metric.infDist x «Σ») ^ r :=
    pow_le_pow_left₀ (norm_nonneg _) (hgrad_le_dist x hx_ball) r
  calc |h x - h xBar|
      ≤ (ε₁ / L ^ r) * ‖gradient f x‖ ^ r := hh_x
    _ ≤ (ε₁ / L ^ r) * (L * Metric.infDist x «Σ») ^ r :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg hε₁.le (pow_nonneg hL_pos.le r))
    _ = ε₁ * Metric.infDist x «Σ» ^ r := by
        rw [mul_pow]; field_simp [(pow_pos hL_pos r).ne']

end Papers.arxiv_2602_13965
