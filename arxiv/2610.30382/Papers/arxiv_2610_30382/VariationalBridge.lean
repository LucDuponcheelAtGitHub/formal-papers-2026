module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.IncreasingSubsequence.Variational
public import Papers.arxiv_2610_30382.Defs
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Variational Bridge, Stretched-Density Scaling, and Continuity of Variational Constants

This module establishes the variational analysis underlying Proposition 3.12 of Borga and Dubach,
*The longest increasing subsequences of Luce permutations and permutons* (`arXiv:2610.30382`):

1. **Equivalence of the Deuschel–Zeitouni and graph variational constants**: for any $C_b^1$
   bounded-below probability density $\rho$ on $[0, 1]^2$, the supremum
   `ProbabilityTheory.variationalSquareLISConst ρ` over $C^1$ square paths equals
   `2 * (variationalConstENN ρ 1 1).toReal`, where `variationalConstENN ρ 1 1` is the supremum
   over right-continuous non-decreasing curves $\phi : [0, 1) \to [0, 1)$.
2. **Stretched-density scaling**: for a $C^1$ positive density $\rho$ on $[0, \alpha] \times
   [0, \beta]$ with total mass $c$, the rescaled density
   $\tilde\rho_{\alpha,\beta}(x, y) = (\alpha\beta/c)\,\rho(\alpha x, \beta y)$ satisfies
   `IsCb1PosSquareDensity` and scales `variationalConstENN` by $c^{-1/2}$.
3. **Convergence as $(\alpha, \beta) \to (1^-, 1^-)$**: `variationalConstENN ρ α β` increases to
   `variationalConstENN ρ 1 1` as $(\alpha, \beta) \to (1^-, 1^-)$, and whenever
   `variationalConstENN ρ 1 1 ≠ ⊤` the real supremum of `variationalIntegral ρ 1` agrees with
   `(variationalConstENN ρ 1 1).toReal`.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ### Private Helpers for Monotone Curves and Derivatives -/

private noncomputable def extendMonoCurve (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then 0 else if t < 1 then φ t else 1

private lemma monotone_extendMonoCurve {φ : ℝ → ℝ} (hφ : IsRightContMonoCurve 1 1 φ) :
    Monotone (extendMonoCurve φ) := by
  rw [isRightContMonoCurve_iff] at hφ
  intro a b hab
  simp only [extendMonoCurve]
  by_cases ha0 : a < 0
  · by_cases hb0 : b < 0
    · simp [ha0, hb0]
    · by_cases hb1 : b < 1
      · simp [ha0, hb0, hb1, (hφ.2.1 b ⟨not_lt.mp hb0, hb1⟩).1]
      · simp [ha0, hb0, hb1]
  · by_cases ha1 : a < 1
    · have hb0 : ¬ b < 0 := by linarith
      by_cases hb1 : b < 1
      · simp [ha0, ha1, hb0, hb1, hφ.1 ⟨not_lt.mp ha0, ha1⟩ ⟨not_lt.mp hb0, hb1⟩ hab]
      · simp [ha0, ha1, hb0, hb1, (hφ.2.1 a ⟨not_lt.mp ha0, ha1⟩).2.le]
    · have hb0 : ¬ b < 0 := by linarith
      have hb1 : ¬ b < 1 := by linarith
      simp [ha0, ha1, hb0, hb1]

private lemma extendMonoCurve_eq_on_Ioo (φ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    extendMonoCurve φ t = φ t := by
  simp [extendMonoCurve, not_lt.mpr ht.1.le, ht.2]

private lemma deriv_extendMonoCurve_eq_on_Ioo (φ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (extendMonoCurve φ) t = deriv φ t :=
  EqOn.deriv (fun _ hs ↦ extendMonoCurve_eq_on_Ioo φ hs) isOpen_Ioo ht

private lemma deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (t : ℝ) :
    0 ≤ deriv f t := by
  rw [← derivWithin_univ]
  exact (hf.monotoneOn univ).derivWithin_nonneg

private lemma isRightContMonoCurve_zero {a b : ℝ} (hb : 0 < b) :
    IsRightContMonoCurve a b (fun _ ↦ (0 : ℝ)) := by
  rw [isRightContMonoCurve_iff]
  exact ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ ⟨le_rfl, hb⟩, fun _ _ ↦ continuousWithinAt_const⟩

private lemma deriv_comp_div_const (f : ℝ → ℝ) {α : ℝ} (hα : α ≠ 0) (u : ℝ) :
    deriv (fun t ↦ f (t / α)) (α * u) = α⁻¹ * deriv f u := by
  by_cases hd : DifferentiableAt ℝ f u
  · have h1 : HasDerivAt (fun t : ℝ ↦ t / α) α⁻¹ (α * u) := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id (α * u)).div_const α
    have h2 : HasDerivAt f (deriv f u) ((α * u) / α) := by
      simpa [mul_div_cancel_left₀ _ hα] using hd.hasDerivAt
    simpa [Function.comp_def, mul_comm] using (h2.comp (α * u) h1).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ f (t / α)) (α * u) := by
      intro hdiff
      have hmul : HasDerivAt (fun s : ℝ ↦ α * s) α u := by
        simpa using (hasDerivAt_id u).const_mul α
      have hcomp := hdiff.comp u hmul.differentiableAt
      have heq : ((fun t ↦ f (t / α)) ∘ (fun s ↦ α * s)) = f := by
        funext s; simp [mul_div_cancel_left₀ _ hα]
      rw [heq] at hcomp
      exact hd hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, mul_zero]

private lemma aestronglyMeasurable_variational_of_indicator {ρ : ℝ × ℝ → ℝ}
    (hρ_meas : Measurable ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator ρ))
    {φ : ℝ → ℝ} (hφ : IsRightContMonoCurve 1 1 φ) :
    AEStronglyMeasurable (fun t ↦ Real.sqrt (deriv φ t * ρ (t, φ t)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let e := extendMonoCurve φ
  have hme : Monotone e := monotone_extendMonoCurve hφ
  rw [isRightContMonoCurve_iff] at hφ
  have hint_de : IntervalIntegrable (deriv e) volume 0 1 :=
    (hme.monotoneOn (uIcc 0 1)).intervalIntegrable_deriv
  have hmeas_de : AEMeasurable (deriv e) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one).mp hint_de).aestronglyMeasurable.aemeasurable
  let indρ : ℝ × ℝ → ℝ := (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator ρ
  have hmeas_ind : Measurable (fun t : ℝ ↦ indρ (t, e t)) :=
    hρ_meas.comp (measurable_id.prodMk hme.measurable)
  have hmeas_model : AEStronglyMeasurable (fun t ↦ Real.sqrt (deriv e t * indρ (t, e t)))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable
      (hmeas_de.mul hmeas_ind.aemeasurable)).aestronglyMeasurable
  let S : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | 0 < φ t} ∪ {1}
  have hSne : S.Nonempty := ⟨1, Or.inr rfl⟩
  have hSbdd : BddBelow S := ⟨0, fun s hs ↦ by
    rcases hs with ⟨hs, _⟩ | rfl
    · exact hs.1.le
    · exact zero_le_one⟩
  let t₀ : ℝ := sInf S
  have hae_ne : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 ∧ t ≠ t₀ := by
    have hne : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), t ≠ t₀ := by
      rw [ae_iff]; simp
    exact (ae_restrict_mem measurableSet_Ioo).and hne
  refine hmeas_model.congr ?_
  filter_upwards [hae_ne] with t ⟨ht, hne⟩
  have hde : deriv e t = deriv φ t := deriv_extendMonoCurve_eq_on_Ioo φ ht
  have he : e t = φ t := extendMonoCurve_eq_on_Ioo φ ht
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hzero : ∀ s ∈ Ioo (0 : ℝ) t₀, φ s = 0 := fun s hs ↦ by
      have hs1 : s < 1 := hs.2.trans_le (csInf_le hSbdd (Or.inr rfl))
      have hnot : ¬ 0 < φ s := fun hpos ↦
        not_le_of_gt hs.2 (csInf_le hSbdd (Or.inl ⟨⟨hs.1, hs1⟩, hpos⟩))
      exact le_antisymm (not_lt.mp hnot) (hφ.2.1 s ⟨hs.1.le, hs1⟩).1
    have hev : φ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 hlt) hzero
    have hd0 : deriv φ t = 0 := by simpa using hev.deriv_eq
    rw [hde, hd0, zero_mul, zero_mul]
  · obtain ⟨s, hsS, hst⟩ := (csInf_lt_iff hSbdd hSne).mp hgt
    have hs_mem : s ∈ Ioo (0 : ℝ) 1 ∧ 0 < φ s := by
      rcases hsS with h | rfl
      · exact h
      · exact absurd hst (not_lt_of_gt ht.2)
    have hφ_pos : 0 < φ t :=
      hs_mem.2.trans_le (hφ.1 (Ioo_subset_Ico_self hs_mem.1) (Ioo_subset_Ico_self ht) hst.le)
    have hmem : (t, φ t) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨ht, hφ_pos, (hφ.2.1 t (Ioo_subset_Ico_self ht)).2⟩
    simp only [indρ, hde, he, Set.indicator_of_mem hmem]

/-! ### Section 1: Bridge Between `variationalSquareLISConst` and `variationalConstENN` -/

/-- For any $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$ and any right-continuous
non-decreasing curve $\phi : [0, 1) \to [0, 1)$, the variational integrand
$t \mapsto \sqrt{\phi'(t)\,\rho(t, \phi(t))}$ is interval-integrable on $[0, 1]$. -/
theorem intervalIntegrable_variational_of_isCb1Pos {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ)
    {φ : ℝ → ℝ} (hφ : IsRightContMonoCurve 1 1 φ) :
    IntervalIntegrable (fun t ↦ Real.sqrt (deriv φ t * ρ (t, φ t))) volume 0 1 := by
  obtain ⟨M, hM0, hM⟩ := hρ.exists_abs_le
  have hM' : ∀ p ∈ closedUnitSquare, ρ p ≤ M := fun p hp ↦ (le_abs_self _).trans (hM p hp)
  have hρ_meas : Measurable ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator ρ) := by
    have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ closedUnitSquare :=
      closedUnitSquare_def ▸ prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hpw := (hρ.continuousOn.mono hsub).measurable_piecewise continuous_zero.continuousOn
      (measurableSet_Ioo.prod measurableSet_Ioo)
    have heq : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator ρ =
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).piecewise ρ (fun _ ↦ 0) := by
      funext p; by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 <;> simp [Set.piecewise, hp]
    exact heq ▸ hpw
  have hmeas := aestronglyMeasurable_variational_of_indicator hρ_meas hφ
  let e := extendMonoCurve φ
  have hme : Monotone e := monotone_extendMonoCurve hφ
  rw [isRightContMonoCurve_iff] at hφ
  have hint_rhs : IntervalIntegrable (fun t ↦ Real.sqrt M / 2 * (1 + deriv e t)) volume 0 1 :=
    (intervalIntegrable_const.add (hme.monotoneOn (uIcc 0 1)).intervalIntegrable_deriv).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
    ← restrict_Ioo_eq_restrict_Ioc] at hint_rhs ⊢
  refine hint_rhs.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hd : deriv φ t = deriv e t := (deriv_extendMonoCurve_eq_on_Ioo φ ht).symm
  have hd0 : 0 ≤ deriv e t := deriv_nonneg_of_monotone hme t
  have hmem : (t, φ t) ∈ closedUnitSquare := by
    rw [mem_closedUnitSquare]
    exact ⟨Ioo_subset_Icc_self ht, Ico_subset_Icc_self (hφ.2.1 t (Ioo_subset_Ico_self ht))⟩
  have hamgm : 2 * Real.sqrt (deriv e t) ≤ 1 + deriv e t := by
    nlinarith [sq_nonneg (1 - Real.sqrt (deriv e t)), Real.sq_sqrt hd0]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), hd]
  calc Real.sqrt (deriv e t * ρ (t, φ t))
      ≤ Real.sqrt (M * deriv e t) := Real.sqrt_le_sqrt (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hM' _ hmem) hd0)
    _ = Real.sqrt M * Real.sqrt (deriv e t) := Real.sqrt_mul hM0 _
    _ ≤ Real.sqrt M / 2 * (1 + deriv e t) := by
        nlinarith [Real.sqrt_nonneg M, hamgm]

/-- For a $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$, the real variational
integral of any right-continuous monotone curve agrees with its `ℝ≥0∞` Lebesgue integral. -/
theorem variationalIntegral_eq_lintegral_toReal_of_isCb1Pos {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) {φ : ℝ → ℝ} (hφ : IsRightContMonoCurve 1 1 φ) :
    ENNReal.ofReal (variationalIntegral ρ 1 φ) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (deriv φ t * ρ (t, φ t))) := by
  have hint : Integrable (fun t ↦ Real.sqrt (deriv φ t * ρ (t, φ t)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_variational_of_isCb1Pos hρ hφ)
  rw [variationalIntegral_def, intervalIntegral.integral_of_le zero_le_one,
    ← restrict_Ioo_eq_restrict_Ioc]
  exact ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)

private lemma two_mul_variationalConstENN_le_of_isCb1Pos {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) :
    2 * variationalConstENN ρ 1 1 ≤ ENNReal.ofReal (variationalSquareLISConst ρ) := by
  rw [variationalConstENN_def]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ ?_
  have hφ' := (isRightContMonoCurve_iff 1 1 φ).mp hφ
  let γ : ℝ → ℝ × ℝ := fun t ↦ if t ≤ 0 then (0, 0) else if t < 1 then (t, φ t) else (1, 1)
  have hγ : IsMonotoneSquarePath γ := by
    rw [isMonotoneSquarePath_iff]
    refine ⟨by simp [γ], by simp [γ], ?_, ?_⟩
    · intro a ha b hb hab
      have hfst : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = t := fun t ht ↦ by
        simp only [γ]
        split_ifs with h1 h2
        · exact (le_antisymm h1 ht.1).symm
        · rfl
        · exact (le_antisymm ht.2 (not_lt.mp h2)).symm
      dsimp only; rw [hfst a ha, hfst b hb]; exact hab
    · intro a ha b hb hab
      dsimp only [γ]
      by_cases ha0 : a ≤ 0
      · by_cases hb0 : b ≤ 0
        · simp [ha0, hb0]
        · by_cases hb1 : b < 1
          · simp [ha0, hb0, hb1, (hφ'.2.1 b ⟨hb.1, hb1⟩).1]
          · simp [ha0, hb0, hb1]
      · by_cases ha1 : a < 1
        · have hb0 : ¬ b ≤ 0 := by linarith
          by_cases hb1 : b < 1
          · simp [ha0, ha1, hb0, hb1, hφ'.1 ⟨ha.1, ha1⟩ ⟨hb.1, hb1⟩ hab]
          · simp [ha0, ha1, hb0, hb1, (hφ'.2.1 a ⟨ha.1, ha1⟩).2.le]
        · have hb0 : ¬ b ≤ 0 := by linarith
          have hb1 : ¬ b < 1 := by linarith
          simp [ha0, ha1, hb0, hb1]
  have hscore : monotonePathVariationalScore ρ γ = 2 * variationalIntegral ρ 1 φ := by
    rw [monotonePathVariationalScore_def, variationalIntegral_def]
    congr 1
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le zero_le_one] at ht
    have hγt : γ t = (t, φ t) := by simp [γ, not_le.mpr ht.1, ht.2]
    have hf1 : (fun s ↦ (γ s).1) =ᶠ[𝓝 t] id :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
        simp [γ, not_le.mpr hs.1, hs.2]
    have hf2 : (fun s ↦ (γ s).2) =ᶠ[𝓝 t] φ :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
        simp [γ, not_le.mpr hs.1, hs.2]
    rw [hγt, hf1.deriv_eq, deriv_id, hf2.deriv_eq, mul_one, mul_comm]
  have hle : 2 * variationalIntegral ρ 1 φ ≤ variationalSquareLISConst ρ :=
    hscore ▸ hρ.monotonePathVariationalScore_le hγ
  rw [← variationalIntegral_eq_lintegral_toReal_of_isCb1Pos hρ hφ,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by simpa using hle)

/-- For every $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$, the extended
variational constant `variationalConstENN ρ 1 1` is finite. -/
theorem variationalConstENN_ne_top_of_isCb1Pos {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ) :
    variationalConstENN ρ 1 1 ≠ ⊤ := by
  intro htop
  have hle := two_mul_variationalConstENN_le_of_isCb1Pos hρ
  rw [htop, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

private lemma continuousOn_invFunOn_Icc {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc 0 1))
    (hsm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    ContinuousOn (Function.invFunOn f (Icc 0 1)) (Icc 0 1) := by
  let g := Function.invFunOn f (Icc 0 1)
  have himg : f '' Icc (0 : ℝ) 1 = Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hf0 ▸ hsm.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1,
        hf1 ▸ hsm.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2⟩
    · simpa [hf0, hf1] using intermediate_value_Icc zero_le_one hcont
  have hx_img : ∀ x ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, f t = x := fun x hx ↦
    (mem_image f (Icc 0 1) x).mp (himg.symm ▸ hx)
  have hg_mem : ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1 := fun x hx ↦
    Function.invFunOn_mem (hx_img x hx)
  have hfg : ∀ x ∈ Icc (0 : ℝ) 1, f (g x) = x := fun x hx ↦
    Function.invFunOn_eq (hx_img x hx)
  rw [Metric.continuousOn_iff]
  intro x hx δ hδ
  set t := g x
  have ht : t ∈ Icc (0 : ℝ) 1 := hg_mem x hx
  have hleft : ∃ δ₁ > 0, ∀ y ∈ Icc (0 : ℝ) 1, |y - x| < δ₁ → t - δ < g y := by
    by_cases ht0 : t = 0
    · exact ⟨1, zero_lt_one, fun y hy _ ↦ by linarith [(hg_mem y hy).1]⟩
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let t_l := max (0 : ℝ) (t - δ / 2)
      have htl_mem : t_l ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩
      have htl_lt : t_l < t := max_lt ht_pos (by linarith)
      have hfx : f t_l < x := by
        rw [← hfg x hx]; exact hsm htl_mem ht htl_lt
      refine ⟨x - f t_l, sub_pos.mpr hfx, fun y hy hdist ↦ ?_⟩
      have hlt_y : f t_l < y := by linarith [(abs_lt.mp hdist).1]
      have htl_le : t_l ≤ g y := by
        have hgy_mem := hg_mem y hy
        by_contra hgt
        exact not_lt_of_ge (hsm.monotoneOn hgy_mem htl_mem (not_le.mp hgt).le)
          (by rwa [hfg y hy])
      linarith [le_max_right (0 : ℝ) (t - δ / 2)]
  have hright : ∃ δ₂ > 0, ∀ y ∈ Icc (0 : ℝ) 1, |y - x| < δ₂ → g y < t + δ := by
    by_cases ht1 : t = 1
    · exact ⟨1, zero_lt_one, fun y hy _ ↦ by linarith [(hg_mem y hy).2]⟩
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
      let t_r := min (1 : ℝ) (t + δ / 2)
      have htr_mem : t_r ∈ Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩
      have htr_gt : t < t_r := lt_min ht_lt1 (by linarith)
      have hfx : x < f t_r := by
        rw [← hfg x hx]; exact hsm ht htr_mem htr_gt
      refine ⟨f t_r - x, sub_pos.mpr hfx, fun y hy hdist ↦ ?_⟩
      have hy_lt : y < f t_r := by linarith [(abs_lt.mp hdist).2]
      have hle_tr : g y ≤ t_r := by
        have hgy_mem := hg_mem y hy
        by_contra hgt
        exact not_lt_of_ge (hsm.monotoneOn htr_mem hgy_mem (not_le.mp hgt).le)
          (by rwa [hfg y hy])
      linarith [min_le_right (1 : ℝ) (t + δ / 2)]
  obtain ⟨δ₁, hδ₁, hl⟩ := hleft
  obtain ⟨δ₂, hδ₂, hr⟩ := hright
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [abs_lt]
  exact ⟨by linarith [hl y hy (hdist.trans_le (min_le_left _ _))],
    by linarith [hr y hy (hdist.trans_le (min_le_right _ _))]⟩

private lemma admissible_lintegral_le_variationalConstENN {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) {φ : ℝ → ℝ × ℝ} (hφ : IsAdmissibleSquarePath φ) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal
      (Real.sqrt (ρ (φ t) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t)) ≤
        variationalConstENN ρ 1 1 := by
  let φ₁ : ℝ → ℝ := fun s ↦ (φ s).1
  let φ₂ : ℝ → ℝ := fun s ↦ (φ s).2
  have hc₁ : ContDiff ℝ 1 φ₁ := hφ.1.fst
  have hc₂ : ContDiff ℝ 1 φ₂ := hφ.1.snd
  have hd₁_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ deriv φ₁ t := fun t ht ↦ by
    have hdiff : DifferentiableAt ℝ φ₁ t := (hc₁.differentiable one_ne_zero) t
    rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact hφ.2.2.2.1.derivWithin_nonneg
  have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
        (ρ ((1 - ε) * φ₁ t + ε * t, (1 - ε) * φ₂ t) *
          ((1 - ε) * deriv φ₁ t + ε) * ((1 - ε) * deriv φ₂ t))) ≤
        variationalConstENN ρ 1 1 := by
    intro ε hε0 hε1
    let ψ₁ : ℝ → ℝ := fun t ↦ (1 - ε) * φ₁ t + ε * t
    let ψ₂ : ℝ → ℝ := fun t ↦ (1 - ε) * φ₂ t
    have hψ₁_deriv : ∀ t, HasDerivAt ψ₁ ((1 - ε) * deriv φ₁ t + ε) t := fun t ↦ by
      have h1 := ((hc₁.differentiable one_ne_zero t).hasDerivAt.const_mul (1 - ε))
      have h2 : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by
        simpa using (hasDerivAt_id t).const_mul ε
      exact h1.add h2
    have hψ₂_deriv : ∀ t, HasDerivAt ψ₂ ((1 - ε) * deriv φ₂ t) t := fun t ↦
      (hc₂.differentiable one_ne_zero t).hasDerivAt.const_mul (1 - ε)
    have hψ₁_0 : ψ₁ 0 = 0 := by
      have h0 : φ₁ 0 = 0 := congrArg Prod.fst hφ.2.1
      simp [ψ₁, h0]
    have hψ₁_1 : ψ₁ 1 = 1 := by
      have h1 : φ₁ 1 = 1 := congrArg Prod.fst hφ.2.2.1
      simp [ψ₁, h1]
    have hψ₁_sm : StrictMonoOn ψ₁ (Icc 0 1) := fun a ha b hb hab ↦ by
      have hle := hφ.2.2.2.1 ha hb hab.le
      dsimp only [ψ₁]; nlinarith
    have hψ₁_cont : Continuous ψ₁ :=
      (continuous_const.mul hc₁.continuous).add (continuous_const.mul continuous_id)
    have himg_Icc : ψ₁ '' Icc (0 : ℝ) 1 = Icc 0 1 := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨hψ₁_0 ▸ hψ₁_sm.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1,
          hψ₁_1 ▸ hψ₁_sm.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2⟩
      · simpa [hψ₁_0, hψ₁_1] using intermediate_value_Icc zero_le_one hψ₁_cont.continuousOn
    have himg_Ioo : ψ₁ '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨hψ₁_0 ▸ hψ₁_sm (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1,
          hψ₁_1 ▸ hψ₁_sm (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) ht.2⟩
      · intro x hx
        have hx' : x ∈ ψ₁ '' Icc (0 : ℝ) 1 := himg_Icc.symm ▸ Ioo_subset_Icc_self hx
        rcases hx' with ⟨t, ht, rfl⟩
        refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
        · rintro rfl; exact hx.1.ne (hψ₁_0.symm)
        · rintro rfl; exact hx.2.ne hψ₁_1
    let g := Function.invFunOn ψ₁ (Icc 0 1)
    have hx_img : ∀ x ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ψ₁ t = x := fun x hx ↦
      (mem_image ψ₁ (Icc 0 1) x).mp (himg_Icc.symm ▸ hx)
    have hg_mem : ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1 := fun x hx ↦
      Function.invFunOn_mem (hx_img x hx)
    have hfg : ∀ x ∈ Icc (0 : ℝ) 1, ψ₁ (g x) = x := fun x hx ↦
      Function.invFunOn_eq (hx_img x hx)
    have hgf : ∀ t ∈ Icc (0 : ℝ) 1, g (ψ₁ t) = t := fun t ht ↦
      hψ₁_sm.injOn (hg_mem (ψ₁ t) (himg_Icc ▸ mem_image_of_mem ψ₁ ht)) ht
        (hfg (ψ₁ t) (himg_Icc ▸ mem_image_of_mem ψ₁ ht))
    have hg_mono : MonotoneOn g (Icc 0 1) := fun x hx y hy hxy ↦ by
      by_contra hlt
      exact not_lt_of_ge hxy (by
        simpa [hfg x hx, hfg y hy] using hψ₁_sm (hg_mem y hy) (hg_mem x hx) (not_le.mp hlt))
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      continuousOn_invFunOn_Icc hψ₁_cont.continuousOn hψ₁_sm hψ₁_0 hψ₁_1
    let η : ℝ → ℝ := ψ₂ ∘ g
    have hη_curve : IsRightContMonoCurve 1 1 η := by
      rw [isRightContMonoCurve_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro a ha b hb hab
        have ha' := Ico_subset_Icc_self ha
        have hb' := Ico_subset_Icc_self hb
        exact mul_le_mul_of_nonneg_left
          (hφ.2.2.2.2 (hg_mem a ha') (hg_mem b hb') (hg_mono ha' hb' hab)) (by linarith)
      · intro x hx
        have hx' := hg_mem x (Ico_subset_Icc_self hx)
        have hmem := (mem_closedUnitSquare.mp (hφ.mem_closedUnitSquare hx')).2
        dsimp only [η, Function.comp_def, ψ₂, φ₂]
        exact ⟨mul_nonneg (by linarith) hmem.1, by nlinarith [hmem.2]⟩
      · intro x hx
        have hcont_η : ContinuousOn η (Icc 0 1) :=
          (continuous_const.mul hc₂.continuous).comp_continuousOn hg_cont
        have hmem_nhds : Icc (0 : ℝ) 1 ∈ 𝓝[≥] x :=
          Filter.mem_of_superset (Ico_mem_nhdsGE hx.2) fun y hy ↦ ⟨hx.1.trans hy.1, hy.2.le⟩
        exact (hcont_η x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin hmem_nhds
    have hη_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        deriv η (ψ₁ t) = ((1 - ε) * deriv φ₂ t) / ((1 - ε) * deriv φ₁ t + ε) := fun t ht ↦ by
      have ht_icc := Ioo_subset_Icc_self ht
      have hx_ioo : ψ₁ t ∈ Ioo (0 : ℝ) 1 := himg_Ioo ▸ mem_image_of_mem ψ₁ ht
      have hg_contAt : ContinuousAt g (ψ₁ t) :=
        hg_cont.continuousAt (Icc_mem_nhds hx_ioo.1 hx_ioo.2)
      have hfd_pos : 0 < (1 - ε) * deriv φ₁ t + ε := by nlinarith [hd₁_nn t ht_icc]
      have hfg_ev : ∀ᶠ y in 𝓝 (ψ₁ t), ψ₁ (g y) = y :=
        Filter.eventually_of_mem (Icc_mem_nhds hx_ioo.1 hx_ioo.2) hfg
      have h1 : HasDerivAt ψ₁ ((1 - ε) * deriv φ₁ t + ε) (g (ψ₁ t)) := by
        simpa [hgf t ht_icc] using hψ₁_deriv t
      have h2 : HasDerivAt ψ₂ ((1 - ε) * deriv φ₂ t) (g (ψ₁ t)) := by
        simpa [hgf t ht_icc] using hψ₂_deriv t
      have hg_hd : HasDerivAt g ((1 - ε) * deriv φ₁ t + ε)⁻¹ (ψ₁ t) :=
        HasDerivAt.of_local_left_inverse hg_contAt h1 hfd_pos.ne' hfg_ev
      have hη_hd : HasDerivAt η (((1 - ε) * deriv φ₂ t) * ((1 - ε) * deriv φ₁ t + ε)⁻¹) (ψ₁ t) :=
        h2.comp (ψ₁ t) hg_hd
      rw [hη_hd.deriv, div_eq_mul_inv]
    have hcov : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (deriv η x * ρ (x, η x))) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
          (ρ ((1 - ε) * φ₁ t + ε * t, (1 - ε) * φ₂ t) *
            ((1 - ε) * deriv φ₁ t + ε) * ((1 - ε) * deriv φ₂ t))) := by
      conv_lhs => rw [← himg_Ioo]
      rw [MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun t _ ↦ (hψ₁_deriv t).hasDerivWithinAt) (hψ₁_sm.injOn.mono Ioo_subset_Icc_self)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht_icc := Ioo_subset_Icc_self ht
      have hfd_pos : 0 < (1 - ε) * deriv φ₁ t + ε := by nlinarith [hd₁_nn t ht_icc]
      rw [abs_of_pos hfd_pos, ← ENNReal.ofReal_mul hfd_pos.le, hη_deriv t ht]
      have hηt : η (ψ₁ t) = ψ₂ t := by simp [η, hgf t ht_icc]
      rw [hηt]
      congr 1
      calc ((1 - ε) * deriv φ₁ t + ε) *
            Real.sqrt (((1 - ε) * deriv φ₂ t) / ((1 - ε) * deriv φ₁ t + ε) * ρ (ψ₁ t, ψ₂ t))
          = Real.sqrt (((1 - ε) * deriv φ₁ t + ε) ^ 2) *
            Real.sqrt (((1 - ε) * deriv φ₂ t) / ((1 - ε) * deriv φ₁ t + ε) * ρ (ψ₁ t, ψ₂ t)) := by
              rw [Real.sqrt_sq hfd_pos.le]
        _ = Real.sqrt (((1 - ε) * deriv φ₁ t + ε) ^ 2 *
            (((1 - ε) * deriv φ₂ t) / ((1 - ε) * deriv φ₁ t + ε) * ρ (ψ₁ t, ψ₂ t))) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (ρ (ψ₁ t, ψ₂ t) *
            ((1 - ε) * deriv φ₁ t + ε) * ((1 - ε) * deriv φ₂ t)) := by
              congr 1; field_simp [hfd_pos.ne']
    rw [← hcov, variationalConstENN_def]
    exact le_iSup₂_of_le η hη_curve le_rfl
  let εn : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let F : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ENNReal.ofReal (Real.sqrt
    (ρ ((1 - εn n) * φ₁ t + εn n * t, (1 - εn n) * φ₂ t) *
      ((1 - εn n) * deriv φ₁ t + εn n) * ((1 - εn n) * deriv φ₂ t)))
  have hε_pos : ∀ n : ℕ, 0 < εn n := fun n ↦ by positivity
  have hε_lt : ∀ n : ℕ, εn n < 1 := fun n ↦ by
    dsimp only [εn]
    exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tend : Tendsto εn atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmem_n : ∀ n t, t ∈ Ioo (0 : ℝ) 1 →
      ((1 - εn n) * φ₁ t + εn n * t, (1 - εn n) * φ₂ t) ∈ closedUnitSquare := fun n t ht ↦ by
    have hφm := mem_closedUnitSquare.mp (hφ.mem_closedUnitSquare (Ioo_subset_Icc_self ht))
    have h0 := hε_pos n; have h1 := hε_lt n
    rw [mem_closedUnitSquare]
    exact ⟨⟨by nlinarith [hφm.1.1, ht.1], by nlinarith [hφm.1.2, ht.2]⟩,
      ⟨by nlinarith [hφm.2.1], by nlinarith [hφm.2.2]⟩⟩
  have hmeas_F : ∀ n, AEMeasurable (F n) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n ↦ by
    have hcont_pt : ContinuousOn (fun t ↦ ((1 - εn n) * φ₁ t + εn n * t, (1 - εn n) * φ₂ t))
        (Ioo 0 1) :=
      (((continuous_const.mul hc₁.continuous).add (continuous_const.mul continuous_id)).prodMk
        (continuous_const.mul hc₂.continuous)).continuousOn
    have hcont_F : ContinuousOn (F n) (Ioo 0 1) :=
      ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
        (((hρ.continuousOn.comp hcont_pt (hmem_n n)).mul
          ((continuous_const.mul hc₁.continuous_deriv_one).add continuous_const).continuousOn).mul
          (continuous_const.mul hc₂.continuous_deriv_one).continuousOn))
    exact hcont_F.aemeasurable measurableSet_Ioo
  have hconv : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n ↦ F n t) atTop (𝓝 (ENNReal.ofReal
        (Real.sqrt (ρ (φ t) * deriv φ₁ t * deriv φ₂ t)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1sub : Tendsto (fun n ↦ 1 - εn n) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε_tend
    have hpt1 : Tendsto (fun n ↦ (1 - εn n) * φ₁ t + εn n * t) atTop (𝓝 (φ₁ t)) := by
      simpa using (h1sub.mul_const (φ₁ t)).add (hε_tend.mul_const t)
    have hpt2 : Tendsto (fun n ↦ (1 - εn n) * φ₂ t) atTop (𝓝 (φ₂ t)) := by
      simpa using h1sub.mul_const (φ₂ t)
    have hpt : Tendsto (fun n ↦ ((1 - εn n) * φ₁ t + εn n * t, (1 - εn n) * φ₂ t))
        atTop (𝓝 (φ t)) := by
      simpa [φ₁, φ₂] using hpt1.prodMk_nhds hpt2
    have hρ_tend : Tendsto (fun n ↦ ρ ((1 - εn n) * φ₁ t + εn n * t, (1 - εn n) * φ₂ t))
        atTop (𝓝 (ρ (φ t))) :=
      (hρ.continuousOn.continuousWithinAt
        (hφ.mem_closedUnitSquare (Ioo_subset_Icc_self ht))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt
          (Filter.Eventually.of_forall fun n ↦ hmem_n n t ht))
    have hd1_tend : Tendsto (fun n ↦ (1 - εn n) * deriv φ₁ t + εn n) atTop (𝓝 (deriv φ₁ t)) := by
      simpa using (h1sub.mul_const (deriv φ₁ t)).add hε_tend
    have hd2_tend : Tendsto (fun n ↦ (1 - εn n) * deriv φ₂ t) atTop (𝓝 (deriv φ₂ t)) := by
      simpa using h1sub.mul_const (deriv φ₂ t)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp ((hρ_tend.mul hd1_tend).mul hd2_tend))
  calc ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (ρ (φ t) * deriv φ₁ t * deriv φ₂ t))
      = ∫⁻ t in Ioo (0 : ℝ) 1, liminf (fun n ↦ F n t) atTop :=
        lintegral_congr_ae (hconv.mono fun _ ht ↦ ht.liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ t in Ioo (0 : ℝ) 1, F n t) atTop :=
        lintegral_liminf_le' hmeas_F
    _ ≤ variationalConstENN ρ 1 1 :=
        Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦
          hstep (εn n) (hε_pos n) (hε_lt n))

/-- For every $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$, the Deuschel–Zeitouni
variational constant equals twice `variationalConstENN ρ 1 1` in `ℝ≥0∞`. -/
theorem variationalSquareLISConst_eq_two_mul_variationalConstENN {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) :
    ENNReal.ofReal (variationalSquareLISConst ρ) = 2 * variationalConstENN ρ 1 1 := by
  refine le_antisymm ?_ (two_mul_variationalConstENN_le_of_isCb1Pos hρ)
  have hfin : variationalConstENN ρ 1 1 ≠ ⊤ := variationalConstENN_ne_top_of_isCb1Pos hρ
  have hreal_le : variationalSquareLISConst ρ ≤ 2 * (variationalConstENN ρ 1 1).toReal := by
    rw [variationalSquareLISConst_def]
    refine csSup_le ⟨_, ⟨fun t ↦ (t, t), isAdmissibleSquarePath_diag, rfl⟩⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hcont : ContinuousOn (fun t ↦
        Real.sqrt (ρ (φ t) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t)) (Icc 0 1) :=
      Real.continuous_sqrt.comp_continuousOn
        (((hρ.continuousOn.comp hφ.1.continuous.continuousOn fun _ ht ↦
          hφ.mem_closedUnitSquare ht).mul hφ.1.fst.continuous_deriv_one.continuousOn).mul
          hφ.1.snd.continuous_deriv_one.continuousOn)
    have hint : Integrable (fun t ↦
        Real.sqrt (ρ (φ t) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t))
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rw [restrict_Ioo_eq_restrict_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hcont.intervalIntegrable_of_Icc zero_le_one)
    have hl := admissible_lintegral_le_variationalConstENN hρ hφ
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
      restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at hl
    have hle_toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hl
    linarith
  calc ENNReal.ofReal (variationalSquareLISConst ρ)
      ≤ ENNReal.ofReal (2 * (variationalConstENN ρ 1 1).toReal) :=
        ENNReal.ofReal_le_ofReal hreal_le
    _ = 2 * variationalConstENN ρ 1 1 := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hfin]

/-- Real-valued version of `variationalSquareLISConst_eq_two_mul_variationalConstENN`:
`variationalSquareLISConst ρ = 2 * (variationalConstENN ρ 1 1).toReal`. -/
theorem variationalSquareLISConst_eq_two_mul_toReal {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) :
    variationalSquareLISConst ρ = 2 * (variationalConstENN ρ 1 1).toReal := by
  have h := congrArg ENNReal.toReal (variationalSquareLISConst_eq_two_mul_variationalConstENN hρ)
  rw [ENNReal.toReal_ofReal hρ.variationalSquareLISConst_pos.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] at h
  exact h

/-! ### Section 2: Stretched Density Scaling -/

/-- The probability density $\tilde\rho_{\alpha,\beta}(x, y) = \frac{\alpha\beta}{c}\,\rho(\alpha x,
\beta y)$ on $[0, 1]^2$ obtained by stretching $\rho|_{[0,\alpha]\times[0,\beta]}$ to the unit
square, as in the proof of Proposition 3.12 (`main.tex:1447-1453`). -/
noncomputable def stretchedDensity (ρ : ℝ × ℝ → ℝ) (α β c : ℝ) (p : ℝ × ℝ) : ℝ :=
  (α * β / c) * ρ (α * p.1, β * p.2)

@[simp]
lemma stretchedDensity_apply (ρ : ℝ × ℝ → ℝ) (α β c : ℝ) (p : ℝ × ℝ) :
    stretchedDensity ρ α β c p = (α * β / c) * ρ (α * p.1, β * p.2) := by rfl

/-- Stretching a $C^1$ positive density $\rho$ on $[0, \alpha] \times [0, \beta]$ of total mass $c$
produces a positive mass $0 < c$ and a $C_b^1$ bounded-below probability density on $[0, 1]^2$. -/
theorem isCb1PosSquareDensity_stretchedDensity {ρ : ℝ × ℝ → ℝ} {α β c : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hρ_cd : ContDiffOn ℝ 1 ρ (Icc 0 α ×ˢ Icc 0 β))
    (hρ_pos : ∃ m > 0, ∀ p ∈ Icc 0 α ×ˢ Icc 0 β, m ≤ ρ p)
    (hc : c = ∫ p in Icc 0 α ×ˢ Icc 0 β, ρ p) :
    0 < c ∧ IsCb1PosSquareDensity (stretchedDensity ρ α β c) := by
  have hα0 : 0 < α := hα.1
  have hβ0 : 0 < β := hβ.1
  have hrect_cpt : IsCompact (Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β) := isCompact_Icc.prod isCompact_Icc
  have hρ_int : IntegrableOn ρ (Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β) volume :=
    hρ_cd.continuousOn.integrableOn_compact hrect_cpt
  have hvol_rect : volume (Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β) = ENNReal.ofReal (α * β) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
      sub_zero, ENNReal.ofReal_mul hα0.le]
  have hvol_real : volume.real (Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β) = α * β := by
    rw [Measure.real, hvol_rect, ENNReal.toReal_ofReal (mul_pos hα0 hβ0).le]
  obtain ⟨m, hm, hle⟩ := hρ_pos
  have hc_pos : 0 < c := by
    have hconst_int : IntegrableOn (fun _ : ℝ × ℝ ↦ m) (Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β) volume :=
      integrableOn_const (by rw [hvol_rect]; exact ENNReal.ofReal_ne_top)
    have hmono :=
      setIntegral_mono_on hconst_int hρ_int (measurableSet_Icc.prod measurableSet_Icc) hle
    rw [setIntegral_const, smul_eq_mul, hvol_real, ← hc] at hmono
    exact (mul_pos (mul_pos hα0 hβ0) hm).trans_le hmono
  let L : ℝ × ℝ → ℝ × ℝ := fun p ↦ (α * p.1, β * p.2)
  have hL_cd : ContDiff ℝ 1 L :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hL_maps : MapsTo L closedUnitSquare (Icc (0 : ℝ) α ×ˢ Icc (0 : ℝ) β) := fun p hp ↦ by
    rw [mem_closedUnitSquare] at hp
    exact ⟨⟨mul_nonneg hα0.le hp.1.1, by nlinarith [hα0, hp.1.2]⟩,
      ⟨mul_nonneg hβ0.le hp.2.1, by nlinarith [hβ0, hp.2.2]⟩⟩
  have hcd_st : ContDiffOn ℝ 1 (stretchedDensity ρ α β c) closedUnitSquare :=
    contDiffOn_const.mul (hρ_cd.comp hL_cd.contDiffOn hL_maps)
  have hpos_st : ∃ m' > 0, ∀ p ∈ closedUnitSquare, m' ≤ stretchedDensity ρ α β c p :=
    ⟨(α * β / c) * m, by positivity, fun p hp ↦
      mul_le_mul_of_nonneg_left (hle _ (hL_maps hp)) (by positivity)⟩
  have hint_st : ∫ p in closedUnitSquare, stretchedDensity ρ α β c p = 1 := by
    have hρL_int : IntegrableOn (fun p ↦ ρ (α * p.1, β * p.2)) closedUnitSquare volume :=
      (hρ_cd.continuousOn.comp hL_cd.continuous.continuousOn hL_maps).integrableOn_compact
        isCompact_closedUnitSquare
    have hfub1 : c = ∫ x in (0 : ℝ)..α, ∫ y in (0 : ℝ)..β, ρ (x, y) := by
      rw [hc, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hρ_int,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hα0.le]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hβ0.le]
    have hfub2 : ∫ p in closedUnitSquare, ρ (α * p.1, β * p.2) =
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ρ (α * u, β * v) := by
      rw [closedUnitSquare_def, Measure.volume_eq_prod,
        MeasureTheory.setIntegral_prod _ hρL_int, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hscale : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ρ (α * u, β * v) = (α * β)⁻¹ * c := by
      have hinner : ∀ u : ℝ, ∫ v in (0 : ℝ)..1, ρ (α * u, β * v) =
          β⁻¹ * ∫ y in (0 : ℝ)..β, ρ (α * u, y) := fun u ↦ by
        simpa [smul_eq_mul, mul_zero, mul_one] using
          intervalIntegral.integral_comp_mul_left (fun y ↦ ρ (α * u, y)) hβ0.ne' (a := 0) (b := 1)
      simp_rw [hinner]
      rw [intervalIntegral.integral_const_mul]
      have houter := intervalIntegral.integral_comp_mul_left
        (fun x ↦ ∫ y in (0 : ℝ)..β, ρ (x, y)) hα0.ne' (a := 0) (b := 1)
      simp only [smul_eq_mul, mul_zero, mul_one] at houter
      rw [houter, ← hfub1, mul_inv]
      ring
    rw [show (fun p ↦ stretchedDensity ρ α β c p) =
        fun p ↦ (α * β / c) * ρ (α * p.1, β * p.2) from rfl,
      integral_const_mul, hfub2, hscale]
    field_simp [hα0.ne', hβ0.ne', hc_pos.ne']
  exact ⟨hc_pos, hcd_st, hpos_st, hint_st⟩

/-- Exact scaling law for `variationalConstENN` under stretching `[0, α] × [0, β]` to `[0, 1]^2`
(`main.tex:1478-1482`):
$\sqrt{c}\,\sup_{\phi\in\mathcal{C}^\nearrow(1,1)} \int_0^1 \sqrt{\phi'\tilde\rho_{\alpha,\beta}}
= \sup_{\phi\in\mathcal{C}^\nearrow(\alpha,\beta)} \int_0^\alpha \sqrt{\phi'\rho}$. -/
theorem variationalConstENN_stretchedDensity {ρ : ℝ × ℝ → ℝ} {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) :
    ENNReal.ofReal (Real.sqrt c) * variationalConstENN (stretchedDensity ρ α β c) 1 1 =
      variationalConstENN ρ α β := by
  have hcurve_fwd : ∀ {φ : ℝ → ℝ}, IsRightContMonoCurve 1 1 φ →
      IsRightContMonoCurve α β (fun t ↦ β * φ (t / α)) := fun {φ} hφ ↦ by
    rw [isRightContMonoCurve_iff] at hφ ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      exact mul_le_mul_of_nonneg_left
        (hφ.1 ⟨div_nonneg ha.1 hα.le, (div_lt_one hα).mpr ha.2⟩
          ⟨div_nonneg hb.1 hα.le, (div_lt_one hα).mpr hb.2⟩
          (div_le_div_of_nonneg_right hab hα.le)) hβ.le
    · intro t ht
      have hmem := hφ.2.1 (t / α) ⟨div_nonneg ht.1 hα.le, (div_lt_one hα).mpr ht.2⟩
      exact ⟨mul_nonneg hβ.le hmem.1, by nlinarith [hmem.2]⟩
    · intro t ht
      have hcφ := hφ.2.2 (t / α) ⟨div_nonneg ht.1 hα.le, (div_lt_one hα).mpr ht.2⟩
      have hdiv : ContinuousWithinAt (fun s : ℝ ↦ s / α) (Ici t) t :=
        (continuous_id.div_const α).continuousWithinAt
      have hmaps : MapsTo (fun s : ℝ ↦ s / α) (Ici t) (Ici (t / α)) := fun s hs ↦
        div_le_div_of_nonneg_right hs hα.le
      exact continuousWithinAt_const.mul
        (ContinuousWithinAt.comp (g := φ) (f := fun s : ℝ ↦ s / α) hcφ hdiv hmaps)
  have hcurve_bwd : ∀ {ψ : ℝ → ℝ}, IsRightContMonoCurve α β ψ →
      IsRightContMonoCurve 1 1 (fun u ↦ β⁻¹ * ψ (α * u)) := fun {ψ} hψ ↦ by
    rw [isRightContMonoCurve_iff] at hψ ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      exact mul_le_mul_of_nonneg_left
        (hψ.1 ⟨mul_nonneg hα.le ha.1, by nlinarith [ha.2]⟩
          ⟨mul_nonneg hα.le hb.1, by nlinarith [hb.2]⟩
          (mul_le_mul_of_nonneg_left hab hα.le)) (inv_nonneg.mpr hβ.le)
    · intro u hu
      have hmem := hψ.2.1 (α * u) ⟨mul_nonneg hα.le hu.1, by nlinarith [hu.2]⟩
      exact ⟨mul_nonneg (inv_nonneg.mpr hβ.le) hmem.1,
        (inv_mul_lt_iff₀ hβ).mpr (by simpa using hmem.2)⟩
    · intro u hu
      have hcψ := hψ.2.2 (α * u) ⟨mul_nonneg hα.le hu.1, by nlinarith [hu.2]⟩
      have hmul : ContinuousWithinAt (fun s : ℝ ↦ α * s) (Ici u) u :=
        (continuous_const.mul continuous_id).continuousWithinAt
      have hmaps : MapsTo (fun s : ℝ ↦ α * s) (Ici u) (Ici (α * u)) := fun s hs ↦
        mul_le_mul_of_nonneg_left hs hα.le
      exact continuousWithinAt_const.mul
        (ContinuousWithinAt.comp (g := ψ) (f := fun s : ℝ ↦ α * s) hcψ hmul hmaps)
  have hint_eq : ∀ φ : ℝ → ℝ,
      ENNReal.ofReal (Real.sqrt c) * ∫⁻ u in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (deriv φ u * stretchedDensity ρ α β c (u, φ u))) =
      ∫⁻ t in Ioo (0 : ℝ) α, ENNReal.ofReal
        (Real.sqrt (deriv (fun s ↦ β * φ (s / α)) t * ρ (t, β * φ (t / α)))) := fun φ ↦ by
    have himg : (fun u : ℝ ↦ α * u) '' Ioo (0 : ℝ) 1 = Ioo 0 α := by
      ext t; simp only [mem_image, mem_Ioo]
      refine ⟨fun ⟨u, hu, htu⟩ ↦ htu ▸ ⟨mul_pos hα hu.1, by nlinarith [hu.2]⟩,
        fun ht ↦ ⟨t / α, ⟨div_pos ht.1 hα, (div_lt_one hα).mpr ht.2⟩, mul_div_cancel₀ t hα.ne'⟩⟩
    have hmul_hd : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ ↦ α * s) α (Ioo (0 : ℝ) 1) u := fun u _ ↦ by
      simpa using ((hasDerivAt_id u).const_mul α).hasDerivWithinAt
    rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      hmul_hd (fun _ _ _ _ h ↦ mul_left_cancel₀ hα.ne' h),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [abs_of_pos hα, ← ENNReal.ofReal_mul (Real.sqrt_nonneg c),
      ← ENNReal.ofReal_mul hα.le]
    congr 1
    have hd : deriv (fun s ↦ β * φ (s / α)) (α * u) = (β / α) * deriv φ u := by
      rw [deriv_const_mul_field, deriv_comp_div_const φ hα.ne' u, div_eq_mul_inv, mul_assoc]
    rw [hd, mul_div_cancel_left₀ u hα.ne', stretchedDensity_apply, ← Real.sqrt_mul hc.le]
    calc Real.sqrt (c * (deriv φ u * ((α * β / c) * ρ (α * u, β * φ u))))
        = Real.sqrt (α ^ 2 * ((β / α) * deriv φ u * ρ (α * u, β * φ u))) := by
          congr 1; field_simp [hα.ne', hc.ne']
      _ = Real.sqrt (α ^ 2) * Real.sqrt ((β / α) * deriv φ u * ρ (α * u, β * φ u)) :=
          Real.sqrt_mul (sq_nonneg α) _
      _ = α * Real.sqrt ((β / α) * deriv φ u * ρ (α * u, β * φ u)) := by
          rw [Real.sqrt_sq hα.le]
  refine le_antisymm ?_ ?_
  · rw [variationalConstENN_def, variationalConstENN_def]
    simp_rw [ENNReal.mul_iSup]
    refine iSup_le fun φ ↦ iSup_le fun hφ ↦ ?_
    rw [hint_eq φ]
    exact le_iSup₂_of_le (fun t ↦ β * φ (t / α)) (hcurve_fwd hφ) le_rfl
  · rw [variationalConstENN_def]
    refine iSup_le fun ψ ↦ iSup_le fun hψ ↦ ?_
    let φ : ℝ → ℝ := fun u ↦ β⁻¹ * ψ (α * u)
    have hcomp_pt : ∀ s : ℝ, β * φ (s / α) = ψ s := fun s ↦ by
      simp [φ, mul_div_cancel₀ _ hα.ne', mul_inv_cancel_left₀ hβ.ne']
    have hcomp : (fun s ↦ β * φ (s / α)) = ψ := funext hcomp_pt
    have heq := hint_eq φ
    simp_rw [hcomp, hcomp_pt] at heq
    rw [← heq, variationalConstENN_def]
    exact mul_le_mul' le_rfl (le_iSup₂_of_le φ (hcurve_bwd hψ) le_rfl)

/-- Combining the variational bridge with stretched-density scaling:
$\sqrt{c}\, K_{\tilde\rho_{\alpha,\beta}} = 2\, K_{\alpha,\beta}$ in `ℝ≥0∞`. -/
theorem variationalSquareLISConst_stretchedDensity {ρ : ℝ × ℝ → ℝ} {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (hρ : IsCb1PosSquareDensity (stretchedDensity ρ α β c)) :
    ENNReal.ofReal (Real.sqrt c * variationalSquareLISConst (stretchedDensity ρ α β c)) =
      2 * variationalConstENN ρ α β := by
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg c),
    variationalSquareLISConst_eq_two_mul_variationalConstENN hρ,
    ← mul_assoc, mul_comm (ENNReal.ofReal (Real.sqrt c)) 2, mul_assoc,
    variationalConstENN_stretchedDensity hα hβ hc]

/-- Real-valued version of `variationalSquareLISConst_stretchedDensity`:
$\sqrt{c}\, K_{\tilde\rho_{\alpha,\beta}} / 2 = K_{\alpha,\beta}$. -/
theorem variationalSquareLISConst_stretchedDensity_toReal {ρ : ℝ × ℝ → ℝ} {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (hρ : IsCb1PosSquareDensity (stretchedDensity ρ α β c)) :
    Real.sqrt c * variationalSquareLISConst (stretchedDensity ρ α β c) / 2 =
      (variationalConstENN ρ α β).toReal := by
  have h := congrArg ENNReal.toReal (variationalSquareLISConst_stretchedDensity hα hβ hc hρ)
  have hnn : 0 ≤ Real.sqrt c * variationalSquareLISConst (stretchedDensity ρ α β c) :=
    mul_nonneg (Real.sqrt_nonneg c) hρ.variationalSquareLISConst_pos.le
  rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  linarith

/-! ### Section 3: Convergence as $(\alpha, \beta) \to (1^-, 1^-)$ and Real Supremum Equality -/

/-- Strict-height monotonicity of `variationalConstENN`: extending a curve in
$\mathcal{C}^\nearrow(\alpha_1, \beta_1)$ by the constant $\beta_1 < \beta_2$ on
$[\alpha_1, \alpha_2)$ yields a valid curve in $\mathcal{C}^\nearrow(\alpha_2, \beta_2)$. -/
theorem variationalConstENN_mono_of_lt {ρ : ℝ × ℝ → ℝ} {α₁ α₂ β₁ β₂ : ℝ}
    (hα : α₁ ≤ α₂) (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) :
    variationalConstENN ρ α₁ β₁ ≤ variationalConstENN ρ α₂ β₂ := by
  rw [variationalConstENN_def, variationalConstENN_def]
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ ?_
  rw [isRightContMonoCurve_iff] at hφ
  let ψ : ℝ → ℝ := fun t ↦ if t < α₁ then φ t else β₁
  have hψ : IsRightContMonoCurve α₂ β₂ ψ := by
    rw [isRightContMonoCurve_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [ψ]
      split_ifs with ha1 hb1 hb1'
      · exact hφ.1 ⟨ha.1, ha1⟩ ⟨hb.1, hb1⟩ hab
      · exact (hφ.2.1 a ⟨ha.1, ha1⟩).2.le
      · linarith
      · exact le_rfl
    · intro t ht
      simp only [ψ]
      split_ifs with ht1
      · have hm := hφ.2.1 t ⟨ht.1, ht1⟩
        exact ⟨hm.1, hm.2.trans hβ⟩
      · exact ⟨hβ₁, hβ⟩
    · intro t ht
      by_cases ht1 : t < α₁
      · have hev : ψ =ᶠ[𝓝[≥] t] φ :=
          Filter.eventually_of_mem (Ico_mem_nhdsGE ht1) fun s hs ↦ by simp [ψ, hs.2]
        exact (hφ.2.2 t ⟨ht.1, ht1⟩).congr_of_eventuallyEq hev (by simp [ψ, ht1])
      · have hev : ψ =ᶠ[𝓝[≥] t] fun _ ↦ β₁ :=
          Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
            simp [ψ, not_lt.mpr ((not_lt.mp ht1).trans hs)]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [ψ, ht1])
  have hcongr : ∫⁻ t in Ioo (0 : ℝ) α₁, ENNReal.ofReal (Real.sqrt (deriv φ t * ρ (t, φ t))) =
      ∫⁻ t in Ioo (0 : ℝ) α₁, ENNReal.ofReal (Real.sqrt (deriv ψ t * ρ (t, ψ t))) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hψt : ψ t = φ t := by simp [ψ, ht.2]
    have hd : deriv ψ t = deriv φ t :=
      EqOn.deriv (fun s hs ↦ by simp [ψ, hs.2]) isOpen_Ioo ht
    rw [hψt, hd]
  rw [hcongr]
  exact (lintegral_mono_set (Ioo_subset_Ioo_right hα)).trans (le_iSup₂_of_le ψ hψ le_rfl)

/-- For every $\alpha, \beta \in (0, 1)$,
`variationalConstENN ρ α β ≤ variationalConstENN ρ 1 1`. -/
theorem variationalConstENN_le_one_one {ρ : ℝ × ℝ → ℝ} {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    variationalConstENN ρ α β ≤ variationalConstENN ρ 1 1 :=
  variationalConstENN_mono_of_lt hα.2.le hβ.1.le hβ.2

/-- Continuity of the restricted variational constants as $(\alpha, \beta) \to (1^-, 1^-)$
(`main.tex:1484-1516`):
`variationalConstENN ρ α β → variationalConstENN ρ 1 1` along `𝓝[<] 1 ×ˢ 𝓝[<] 1`. -/
theorem tendsto_variationalConstENN (ρ : ℝ × ℝ → ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ variationalConstENN ρ p.1 p.2)
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (variationalConstENN ρ 1 1)) := by
  rw [tendsto_order]
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [variationalConstENN_def] at ha
    obtain ⟨φ, hφ_lt⟩ := lt_iSup_iff.mp ha
    obtain ⟨hφ, hlt⟩ := lt_iSup_iff.mp hφ_lt
    rw [isRightContMonoCurve_iff] at hφ
    let F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.sqrt (deriv φ t * ρ (t, φ t)))
    let rSeq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
    have hr_ioo : ∀ n : ℕ, rSeq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hinv : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact ⟨by linarith, by linarith [inv_pos.mpr hpos]⟩
    have hunion : Ioo (0 : ℝ) 1 = ⋃ n : ℕ, Ioo (0 : ℝ) (rSeq n) := by
      ext t; simp only [mem_Ioo, mem_iUnion]
      refine ⟨fun ⟨ht0, ht1⟩ ↦ ?_, fun ⟨n, ht0, htr⟩ ↦ ⟨ht0, htr.trans (hr_ioo n).2⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht1)
      refine ⟨n, ht0, ?_⟩
      have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (by linarith)
      dsimp only [rSeq]; linarith
    have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioo (0 : ℝ) (rSeq n)) :=
      Monotone.directed_le fun m n hmn ↦ Ioo_subset_Ioo_right (by
        dsimp only [rSeq]
        have hle : ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
        linarith)
    have hsup_r : ∫⁻ t in Ioo (0 : ℝ) 1, F t = ⨆ n : ℕ, ∫⁻ t in Ioo (0 : ℝ) (rSeq n), F t := by
      conv_lhs => rw [hunion]
      exact MeasureTheory.setLIntegral_iUnion_of_directed F hdir
    rw [hsup_r] at hlt
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
    let r : ℝ := rSeq n
    have hr : r ∈ Ioo (0 : ℝ) 1 := hr_ioo n
    have hφr : φ r ∈ Ico (0 : ℝ) 1 := hφ.2.1 r (Ioo_subset_Ico_self hr)
    let β₀ : ℝ := Real.sqrt ((φ r + 1) / 2)
    have hβ₀_sq : β₀ ^ 2 = (φ r + 1) / 2 := Real.sq_sqrt (by linarith [hφr.1])
    have hβ₀_pos : 0 < β₀ := Real.sqrt_pos.mpr (by linarith [hφr.1])
    have hβ₀_lt : β₀ < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by linarith [hφr.1]) (by linarith [hφr.2])
    have hmem_nhds : Ioo r 1 ×ˢ Ioo β₀ 1 ∈ 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ) :=
      prod_mem_prod (Ioo_mem_nhdsLT hr.2) (Ioo_mem_nhdsLT hβ₀_lt)
    refine Filter.eventually_of_mem hmem_nhds fun p hp ↦ ?_
    rcases hp with ⟨hα, hβ⟩
    have hβ_pos : 0 < p.2 := hβ₀_pos.trans hβ.1
    have hφr_lt_sq : φ r < p.2 ^ 2 := by nlinarith [hβ₀_sq, hβ₀_pos, hβ.1, hφr.2]
    have hsq_lt : p.2 ^ 2 < p.2 := by nlinarith [hβ_pos, hβ.2]
    let φr : ℝ → ℝ := fun t ↦ if t < r then φ t else p.2 ^ 2
    have hφr_curve : IsRightContMonoCurve p.1 p.2 φr := by
      rw [isRightContMonoCurve_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro s hs t ht hst
        simp only [φr]
        split_ifs with hs' ht' ht''
        · exact hφ.1 ⟨hs.1, hs'.trans hr.2⟩ ⟨ht.1, ht'.trans hr.2⟩ hst
        · exact (hφ.1 ⟨hs.1, hs'.trans hr.2⟩ (Ioo_subset_Ico_self hr) hs'.le).trans hφr_lt_sq.le
        · linarith
        · exact le_rfl
      · intro t ht
        simp only [φr]
        split_ifs with ht'
        · have hmt := hφ.2.1 t ⟨ht.1, ht'.trans hr.2⟩
          exact ⟨hmt.1, (hφ.1 ⟨ht.1, ht'.trans hr.2⟩ (Ioo_subset_Ico_self hr) ht'.le).trans_lt
            (hφr_lt_sq.trans hsq_lt)⟩
        · exact ⟨sq_nonneg p.2, hsq_lt⟩
      · intro t ht
        by_cases ht' : t < r
        · have hev : φr =ᶠ[𝓝[≥] t] φ :=
            Filter.eventually_of_mem (Ico_mem_nhdsGE ht') fun s hs ↦ by simp [φr, hs.2]
          exact (hφ.2.2 t ⟨ht.1, ht'.trans hr.2⟩).congr_of_eventuallyEq hev (by simp [φr, ht'])
        · have hev : φr =ᶠ[𝓝[≥] t] fun _ ↦ p.2 ^ 2 :=
            Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
              simp [φr, not_lt.mpr ((not_lt.mp ht').trans hs)]
          exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [φr, ht'])
    have hcongr : ∫⁻ t in Ioo (0 : ℝ) r, F t =
        ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (Real.sqrt (deriv φr t * ρ (t, φr t))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hφrt : φr t = φ t := by simp [φr, ht.2]
      have hd : deriv φr t = deriv φ t :=
        EqOn.deriv (fun s hs ↦ by simp [φr, hs.2]) isOpen_Ioo ht
      simp only [F, hφrt, hd]
    calc a < ∫⁻ t in Ioo (0 : ℝ) r, F t := hn
      _ = ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (Real.sqrt (deriv φr t * ρ (t, φr t))) := hcongr
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) p.1, ENNReal.ofReal (Real.sqrt (deriv φr t * ρ (t, φr t))) :=
          lintegral_mono_set (Ioo_subset_Ioo_right hα.1.le)
      _ ≤ variationalConstENN ρ p.1 p.2 :=
          variationalConstENN_def ρ p.1 p.2 ▸ le_iSup₂_of_le φr hφr_curve le_rfl
  · intro b hb
    have hmem_nhds : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ) :=
      prod_mem_prod (Ioo_mem_nhdsLT zero_lt_one) (Ioo_mem_nhdsLT zero_lt_one)
    exact Filter.eventually_of_mem hmem_nhds fun p hp ↦
      (variationalConstENN_le_one_one hp.1 hp.2).trans_lt hb

/-- Whenever `variationalConstENN ρ 1 1 ≠ ⊤` and $\rho$ is measurable on $(0, 1)^2$, every
right-continuous monotone curve $\phi : [0, 1) \to [0, 1)$ has an interval-integrable variational
integrand on $[0, 1]$. -/
theorem intervalIntegrable_variational_of_ne_top {ρ : ℝ × ℝ → ℝ}
    (hρ_meas : Measurable ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator ρ))
    (hfin : variationalConstENN ρ 1 1 ≠ ⊤) {φ : ℝ → ℝ} (hφ : IsRightContMonoCurve 1 1 φ) :
    IntervalIntegrable (fun t ↦ Real.sqrt (deriv φ t * ρ (t, φ t))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
    ← restrict_Ioo_eq_restrict_Ioc]
  refine ⟨aestronglyMeasurable_variational_of_indicator hρ_meas hφ, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∫⁻ t in Ioo (0 : ℝ) 1, ‖Real.sqrt (deriv φ t * ρ (t, φ t))‖ₑ ≤
      variationalConstENN ρ 1 1 := by
    have heq : (fun t ↦ ‖Real.sqrt (deriv φ t * ρ (t, φ t))‖ₑ) =
        fun t ↦ ENNReal.ofReal (Real.sqrt (deriv φ t * ρ (t, φ t))) := by
      funext t; exact Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)
    rw [heq, variationalConstENN_def]
    exact le_iSup₂_of_le φ hφ le_rfl
  exact hle.trans_lt (lt_top_iff_ne_top.mpr hfin)

/-- Whenever `variationalConstENN ρ 1 1 ≠ ⊤` and $\rho$ is measurable on $(0, 1)^2$, the real
supremum of `variationalIntegral ρ 1` over `IsRightContMonoCurve 1 1` equals
`(variationalConstENN ρ 1 1).toReal`. -/
theorem variationalConst_eq_toReal {ρ : ℝ × ℝ → ℝ}
    (hρ_meas : Measurable ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator ρ))
    (hfin : variationalConstENN ρ 1 1 ≠ ⊤) :
    sSup {v : ℝ | ∃ φ : ℝ → ℝ, IsRightContMonoCurve 1 1 φ ∧ v = variationalIntegral ρ 1 φ} =
      (variationalConstENN ρ 1 1).toReal := by
  let S : Set ℝ :=
    {v : ℝ | ∃ φ : ℝ → ℝ, IsRightContMonoCurve 1 1 φ ∧ v = variationalIntegral ρ 1 φ}
  have hne : S.Nonempty := ⟨variationalIntegral ρ 1 (fun _ ↦ 0),
    ⟨fun _ ↦ 0, isRightContMonoCurve_zero zero_lt_one, rfl⟩⟩
  have hlint : ∀ {φ : ℝ → ℝ}, IsRightContMonoCurve 1 1 φ →
      ENNReal.ofReal (variationalIntegral ρ 1 φ) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (deriv φ t * ρ (t, φ t))) :=
    fun {φ} hφ ↦ by
      have hint : Integrable (fun t ↦ Real.sqrt (deriv φ t * ρ (t, φ t)))
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        rw [restrict_Ioo_eq_restrict_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegrable_variational_of_ne_top hρ_meas hfin hφ)
      rw [variationalIntegral_def, intervalIntegral.integral_of_le zero_le_one,
        ← restrict_Ioo_eq_restrict_Ioc]
      exact ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
  have hbdd : BddAbove S := by
    refine ⟨(variationalConstENN ρ 1 1).toReal, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, hlint hφ, variationalConstENN_def]
    exact le_iSup₂_of_le φ hφ le_rfl
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, hlint hφ, variationalConstENN_def]
    exact le_iSup₂_of_le φ hφ le_rfl
  · have hzero_nn : 0 ≤ variationalIntegral ρ 1 (fun _ ↦ 0) :=
      variationalIntegral_def ρ 1 (fun _ ↦ 0) ▸
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _
    have hnonneg : 0 ≤ sSup S :=
      hzero_nn.trans (le_csSup hbdd ⟨fun _ ↦ 0, isRightContMonoCurve_zero zero_lt_one, rfl⟩)
    rw [← ENNReal.toReal_ofReal hnonneg]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
    rw [variationalConstENN_def]
    refine iSup_le fun φ ↦ iSup_le fun hφ ↦ ?_
    rw [← hlint hφ]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨φ, hφ, rfl⟩)

/-- Convenience corollary of `variationalConst_eq_toReal` when $\rho$ is continuous on
$(0, 1)^2$. -/
theorem variationalConst_eq_toReal_of_continuousOn {ρ : ℝ × ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hfin : variationalConstENN ρ 1 1 ≠ ⊤) :
    sSup {v : ℝ | ∃ φ : ℝ → ℝ, IsRightContMonoCurve 1 1 φ ∧ v = variationalIntegral ρ 1 φ} =
      (variationalConstENN ρ 1 1).toReal := by
  have hρ_meas : Measurable ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator ρ) := by
    have hpw := hρ_cont.measurable_piecewise continuous_zero.continuousOn
      (measurableSet_Ioo.prod measurableSet_Ioo)
    have heq : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator ρ =
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).piecewise ρ (fun _ ↦ 0) := by
      funext p; by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 <;> simp [Set.piecewise, hp]
    exact heq ▸ hpw
  exact variationalConst_eq_toReal hρ_meas hfin

end Papers.arxiv_2610_30382
