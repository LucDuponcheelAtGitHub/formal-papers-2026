module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Groh, "Spectral Properties of $
   C_{0}$-Semigroups of Positive Operators on C$^*$-Algebras", arXiv:2601.05025v2,
   https://arxiv.org/abs/2601.05025v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Semigroups.Group.ComplexLinear
public import «Papers».arxiv_2601_05025.PositiveSemigroups

import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Semigroups.Identity

/-!
# Section 3 (Part 3): Peripheral Pole Maximality, Positive Groups, and Concrete Witnesses

This module formalizes Corollaries 3.4 and 3.5 of Section 3 (`ams-sec3.tex:295-331`) of
`arXiv:2601.05025` by Ulrich Groh, together with concrete nontrivial joint-hypothesis witnesses:

* **Corollary 3.4** (`IsJordanOrderedSpace.pole_order_le_on_vertical_line`,
  `corollary_3_4_pole_order_le`, `ams-sec3.tex:295-311`): if $\mathrm{s}(A)$ is a pole of
  $\mathcal{R}(\cdot, A)$ of order $k_s$, every pole on $\mathrm{s}(A) + \mathrm{i}\mathbb{R}$ has
  order at most $k_s$.
* **Corollary 3.5** (`corollary_3_5_positive_group`, `ams-sec3.tex:313-331`): for the generator $A$
  of a strongly continuous group of positive operators on a nontrivial $C^*$-algebra,
  $\sigma(A) \neq \emptyset$, $\mathrm{s}(A) \in \sigma(A)$, and $\mathrm{s}(A) = \omega_0$.
* Concrete nontrivial joint-hypothesis witnesses (`finTwoDiagGroup`,
  `finTwoDiagGroup_nonvacuity_witness`, `id_semigroup_resolvent_pole_witness`) on `Fin 2 → ℂ`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2601_05025

open TauCeti.Semigroups

/-! ### Corollary 3.4: Maximality of Pole Order on $\mathrm{s}(A) + \mathrm{i}\mathbb{R}$
(`ams-sec3.tex:295-311`) -/

section Corollary34

/-- If $z_0 \in \mathbb{C}$ is a pole of order $k \ge 1$ of $\mathcal{R}(\cdot, A)$, then
$z_0 \in \sigma(A)$ (since $\mathcal{R}(\cdot, A)$ is analytic at every point of $\rho(A)$). -/
theorem mem_spectrum_of_isPoleOfOrder_resolvent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →ₗ.[ℂ] E} {z₀ : ℂ} {k : ℕ} (hpole : IsPoleOfOrder A.resolvent z₀ k) :
    z₀ ∈ A.spectrum := by
  rw [LinearPMap.mem_spectrum_iff]
  intro hz_res
  have han : AnalyticAt ℂ A.resolvent z₀ := TauCeti.LinearPMap.analyticAt_resolvent hz_res
  have hord_nonneg : 0 ≤ meromorphicOrderAt A.resolvent z₀ := han.meromorphicOrderAt_nonneg
  rw [hpole.2.2] at hord_nonneg
  have hle : (0 : ℤ) ≤ -(k : ℤ) := WithTop.coe_le_coe.mp hord_nonneg
  have hk1 : 1 ≤ k := hpole.1
  omega

/-- **Corollary 3.4 (Unified `IsJordanOrderedSpace` form, `ams-sec3.tex:295-311`)**: if
$\mathrm{s}(A)$ ($> -\infty$) is a pole of $\mathcal{R}(\cdot, A)$ of order $k_s$, then any pole
$\mathrm{s}(A) + \mathrm{i}\beta$ ($\beta \in \mathbb{R}$) on the vertical line
$\mathrm{s}(A) + \mathrm{i}\mathbb{R}$ of order $k_\beta$ satisfies $k_\beta \le k_s$. -/
theorem IsJordanOrderedSpace.pole_order_le_on_vertical_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [PartialOrder E]
    (hE : IsJordanOrderedSpace E)
    {S : StronglyContinuousSemigroup E} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    (hs_ne_bot : complexSpectralBound (S.complexGenerator hS) ≠ ⊥)
    {k_s k_β : ℕ} {β : ℝ}
    (hpole_s : IsPoleOfOrder (LinearPMap.resolvent (S.complexGenerator hS))
      ((complexSpectralBound (S.complexGenerator hS)).toReal : ℂ) k_s)
    (hpole_β : IsPoleOfOrder (LinearPMap.resolvent (S.complexGenerator hS))
      (((complexSpectralBound (S.complexGenerator hS)).toReal : ℂ) + (β : ℂ) * Complex.I) k_β) :
    k_β ≤ k_s := by
  set A := S.complexGenerator hS
  have hs_lt_top : complexSpectralBound A < ⊤ :=
    (S.complexSpectralBound_complexGenerator_le_growthBound hS).trans_lt S.growthBound_lt_top
  set s₀ : ℝ := (complexSpectralBound A).toReal
  have hs₀_eq : (s₀ : EReal) = complexSpectralBound A := EReal.coe_toReal hs_lt_top.ne hs_ne_bot
  set w₀ : ℂ := (s₀ : ℂ) + (β : ℂ) * Complex.I
  set m : ℕ := k_s + 1
  have htend_s : Tendsto (fun z : ℂ ↦ (z - (s₀ : ℂ)) ^ m • A.resolvent z)
      (𝓝[≠] (s₀ : ℂ)) (𝓝 0) :=
    hpole_s.tendsto_pow_smul_zero_of_gt (Nat.lt_succ_self k_s)
  let α : ℕ → ℝ := fun n ↦ s₀ + ((n : ℝ) + 1)⁻¹
  let z : ℕ → ℂ := fun n ↦ (α n : ℂ) + (β : ℂ) * Complex.I
  have hα_gt_s₀ (n : ℕ) : s₀ < α n := lt_add_of_pos_right s₀ (by positivity)
  have hα_gt (n : ℕ) : complexSpectralBound A < (α n : EReal) := by
    rw [← hs₀_eq, EReal.coe_lt_coe_iff]
    exact hα_gt_s₀ n
  have hα_real_tend : Tendsto α atTop (𝓝 s₀) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [α, add_zero] using (tendsto_const_nhds (x := s₀)).add hinv
  have hα_tend : Tendsto (fun n : ℕ ↦ (α n : ℂ)) atTop (𝓝[≠] (s₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto s₀).comp hα_real_tend,
      Eventually.of_forall fun n ↦ Complex.ofReal_inj.not.mpr (hα_gt_s₀ n).ne'⟩
  have hz_tend : Tendsto z atTop (𝓝[≠] w₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n heq ↦ ?_⟩
    · simpa only [Function.comp_def, z, w₀] using
        ((Complex.continuous_ofReal.tendsto s₀).comp hα_real_tend).add
          (tendsto_const_nhds (x := (β : ℂ) * Complex.I))
    · have h1 : (α n : ℂ) = (s₀ : ℂ) := add_right_cancel heq
      exact (hα_gt_s₀ n).ne' (Complex.ofReal_inj.mp h1)
  obtain ⟨K, hK_nn, hK_spec⟩ := hE.exists_bound_sum_four_nonneg
  have hnorm_le (n : ℕ) :
      ‖(z n - w₀) ^ m • A.resolvent (z n)‖ ≤
        (16 * K) * ‖((α n : ℂ) - (s₀ : ℂ)) ^ m • A.resolvent (α n : ℂ)‖ := by
    set R : E →L[ℂ] E := (z n - w₀) ^ m • A.resolvent (z n)
    set C : ℝ := ‖((α n : ℂ) - (s₀ : ℂ)) ^ m • A.resolvent (α n : ℂ)‖
    have hC : 0 ≤ C := norm_nonneg _
    have hbound : ∀ (φ : StrongDual ℂ E) (x : E),
        IsPositiveFunctional φ → ‖φ‖ ≤ 1 → 0 ≤ x → ‖x‖ ≤ 1 → ‖φ (R x)‖ ≤ C := by
      intro φ x hφ hφ_norm hx hx_norm
      have hz_re : (z n).re = α n := by simp [z]
      have hineq := hE.resolvent_inequality hS hpos (lam := z n)
        (by rw [hz_re]; exact hα_gt n) hφ hx
      rw [hz_re] at hineq
      have hre_le : ‖φ (A.resolvent (z n) x)‖ ≤ ‖φ (A.resolvent (α n : ℂ) x)‖ :=
        (by simpa using (Complex.le_def.mp hineq).1 :
          ‖φ (A.resolvent (z n) x)‖ ≤ (φ (A.resolvent (α n : ℂ) x)).re).trans (Complex.re_le_norm _)
      have hdiff_eq : z n - w₀ = (α n : ℂ) - (s₀ : ℂ) := by dsimp only [z, w₀]; ring
      calc ‖φ (R x)‖
          = ‖(α n : ℂ) - (s₀ : ℂ)‖ ^ m * ‖φ (A.resolvent (z n) x)‖ := by
            dsimp only [R]
            rw [hdiff_eq, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, norm_mul,
              norm_pow]
        _ ≤ ‖(α n : ℂ) - (s₀ : ℂ)‖ ^ m * ‖φ (A.resolvent (α n : ℂ) x)‖ :=
            mul_le_mul_of_nonneg_left hre_le (by positivity)
        _ ≤ ‖(α n : ℂ) - (s₀ : ℂ)‖ ^ m * ‖A.resolvent (α n : ℂ)‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ‖φ (A.resolvent (α n : ℂ) x)‖
                ≤ ‖φ‖ * (‖A.resolvent (α n : ℂ)‖ * ‖x‖) :=
                  (φ.le_opNorm _).trans
                    (mul_le_mul_of_nonneg_left ((A.resolvent (α n : ℂ)).le_opNorm x)
                      (norm_nonneg φ))
              _ ≤ 1 * (‖A.resolvent (α n : ℂ)‖ * 1) :=
                  mul_le_mul hφ_norm (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _))
                    (by positivity) zero_le_one
              _ = ‖A.resolvent (α n : ℂ)‖ := by ring
        _ = C := by
            dsimp only [C]
            rw [norm_smul, norm_pow]
    have hvec : ∀ y : E, 0 ≤ y → ‖R y‖ ≤ 4 * C * ‖y‖ := by
      intro y hy
      rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
      · have h0 : y = 0 := norm_eq_zero.mp hy0.symm
        simp [h0]
      · set y₁ : E := ‖y‖⁻¹ • y
        have hy₁_pos : 0 ≤ y₁ := hE.smul_nonneg (inv_nonneg.mpr hy_pos.le) hy
        have hy₁_norm : ‖y₁‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
        have hRy₁ : ‖R y₁‖ ≤ 4 * C :=
          hE.norm_le_four_mul_of_forall_dual_nonneg (R y₁) hC fun φ hφ hφ_norm ↦
            hbound φ y₁ hφ hφ_norm hy₁_pos hy₁_norm
        have heq : R y₁ = (‖y‖⁻¹ : ℝ) • R y := R.map_smul_of_tower ‖y‖⁻¹ y
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)] at hRy₁
        linarith [(inv_mul_le_iff₀ hy_pos).mp hRy₁]
    refine R.opNorm_le_bound (by positivity) fun x ↦ ?_
    obtain ⟨y, hy_pos, hy_norm, hx_eq⟩ := hK_spec x
    have hRx : R x = ∑ j : Fin 4, Complex.I ^ (j : ℕ) • R (y j) := by
      conv_lhs => rw [hx_eq]
      simp [map_sum, map_smul]
    rw [hRx]
    calc ‖∑ j : Fin 4, Complex.I ^ (j : ℕ) • R (y j)‖
        ≤ ∑ j : Fin 4, ‖Complex.I ^ (j : ℕ) • R (y j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin 4, ‖R (y j)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
      _ ≤ ∑ _j : Fin 4, 4 * C * (K * ‖x‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact (hvec (y j) (hy_pos j)).trans
            (mul_le_mul_of_nonneg_left (hy_norm j) (by positivity))
      _ = 16 * K * C * ‖x‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          ring
  have hlim_s : Tendsto
      (fun n : ℕ ↦ (16 * K) * ‖((α n : ℂ) - (s₀ : ℂ)) ^ m • A.resolvent (α n : ℂ)‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero, mul_zero] using
      (((htend_s.comp hα_tend).norm).const_mul (16 * K))
  have hlim_z : Tendsto (fun n : ℕ ↦ ‖(z n - w₀) ^ m • A.resolvent (z n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hlim_s
  have hlt := hpole_β.lt_of_tendsto_norm_pow_smul_zero hz_tend hlim_z
  omega

/-- **Corollary 3.4 ($C^*$-algebra form, `ams-sec3.tex:295-311`)**: suppose $\mathrm{s}(A)$ is a
pole of the resolvent $\mathcal{R}(\cdot, A)$ of order $k_s$ for a positive complex-linear
$C_0$-semigroup $S$ on a $C^*$-algebra $\mathfrak{A}$. Then any pole on $\mathrm{s}(A) + \mathrm{i}
\mathbb{R}$ has order at most $k_s$. -/
theorem corollary_3_4_pole_order_le
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : StronglyContinuousSemigroup A} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    {k_s k_β : ℕ} {β : ℝ}
    (hpole_s : IsPoleOfOrder (LinearPMap.resolvent (S.complexGenerator hS))
      ((complexSpectralBound (S.complexGenerator hS)).toReal : ℂ) k_s)
    (hpole_β : IsPoleOfOrder (LinearPMap.resolvent (S.complexGenerator hS))
      (((complexSpectralBound (S.complexGenerator hS)).toReal : ℂ) + (β : ℂ) * Complex.I) k_β) :
    k_β ≤ k_s := by
  by_cases hnt : Nontrivial A
  · have hmem := mem_spectrum_of_isPoleOfOrder_resolvent hpole_s
    have hs_ne_bot : complexSpectralBound (S.complexGenerator hS) ≠ ⊥ := by
      rw [ne_eq, complexSpectralBound_eq_bot_iff]
      exact Set.nonempty_iff_ne_empty.mp ⟨_, hmem⟩
    exact
      cstarIsJordanOrderedSpace.pole_order_le_on_vertical_line hS hpos hs_ne_bot hpole_s hpole_β
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hzero : LinearPMap.resolvent (S.complexGenerator hS) = 0 := by
      ext z x
      exact Subsingleton.elim _ _
    have htop : meromorphicOrderAt (LinearPMap.resolvent (S.complexGenerator hS))
        ((complexSpectralBound (S.complexGenerator hS)).toReal : ℂ) = ⊤ := by
      rw [hzero]
      exact meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
    exact absurd (hpole_s.2.2.symm.trans htop) WithTop.coe_ne_top

end Corollary34

/-! ### Corollary 3.5: Strongly Continuous Groups of Positive Operators (`ams-sec3.tex:313-331`) -/

section Corollary35

/-- **Corollary 3.5 (`ams-sec3.tex:313-331`)**: let $A$ be the generator of a strongly continuous
group $U$ of positive operators on a nontrivial (possibly non-unital) $C^*$-algebra $\mathfrak{A}$.
Then $\sigma(A) \neq \emptyset$, $\mathrm{s}(A) \in \sigma(A)$, and $\mathrm{s}(A) = \omega_0$. -/
theorem corollary_3_5_positive_group
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    {U : StronglyContinuousGroup A} (hU : U.toSemigroup.IsComplexLinear)
    (hpos : IsPositiveGroup U) :
    (LinearPMap.spectrum (U.toSemigroup.complexGenerator hU)).Nonempty ∧
      ((complexSpectralBound (U.toSemigroup.complexGenerator hU)).toReal : ℂ) ∈
        LinearPMap.spectrum (U.toSemigroup.complexGenerator hU) ∧
      complexSpectralBound (U.toSemigroup.complexGenerator hU) = U.toSemigroup.growthBound := by
  have hs_eq : complexSpectralBound (U.toSemigroup.complexGenerator hU) =
      U.toSemigroup.growthBound :=
    theorem_3_3_spectralBound_eq_growthBound hU hpos.toSemigroup
  have hspec_ne : (LinearPMap.spectrum (U.toSemigroup.complexGenerator hU)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hs_bot : complexSpectralBound (U.toSemigroup.complexGenerator hU) = ⊥ :=
      (complexSpectralBound_eq_bot_iff _).mpr hemp
    have hneg_emp :
        LinearPMap.spectrum
          (U.reflect.toSemigroup.complexGenerator (U.reflect_isComplexLinear hU)) = ∅ := by
      rw [U.reflect_complexGenerator hU]
      ext z
      rw [Set.mem_empty_iff_false, iff_false, LinearPMap.mem_spectrum_iff, not_not,
        LinearPMap.mem_resolventSet_iff]
      have hz_not : -z ∉ LinearPMap.spectrum (U.toSemigroup.complexGenerator hU) := by
        simp [hemp]
      rw [LinearPMap.mem_spectrum_iff, not_not, LinearPMap.mem_resolventSet_iff] at hz_not
      obtain ⟨R, hR⟩ := hz_not
      have hmem_neg (y : A) : (-R) y ∈ (-U.toSemigroup.complexGenerator hU).domain := by
        change (-R) y ∈ (U.toSemigroup.complexGenerator hU).domain
        rw [neg_apply, ← map_neg]
        exact hR.mem_domain (-y)
      refine ⟨-R, hmem_neg, fun y ↦ ?_, fun x ↦ ?_⟩
      · have hy := hR.smul_sub_apply (-y)
        have hdom_eq : (-R) y = R (-y) := by rw [neg_apply, map_neg]
        have hA_eq : (-U.toSemigroup.complexGenerator hU) ⟨(-R) y, hmem_neg y⟩ =
            -(U.toSemigroup.complexGenerator hU ⟨R (-y), hR.mem_domain (-y)⟩) := by
          rw [LinearPMap.neg_apply]
          congr 2
          exact Subtype.ext hdom_eq
        rw [hA_eq, hdom_eq]
        calc z • R (-y) - -(U.toSemigroup.complexGenerator hU ⟨R (-y), hR.mem_domain (-y)⟩)
            = -((-z) • R (-y) -
                U.toSemigroup.complexGenerator hU ⟨R (-y), hR.mem_domain (-y)⟩) := by
              rw [neg_smul]; abel
          _ = -(-y) := by rw [hy]
          _ = y := neg_neg y
      · have hx := hR.apply_smul_sub ⟨(x : A), x.2⟩
        have harg : -(z • (x : A) - (-U.toSemigroup.complexGenerator hU) x) =
            (-z) • (x : A) - U.toSemigroup.complexGenerator hU ⟨(x : A), x.2⟩ := by
          rw [LinearPMap.neg_apply, neg_smul]
          abel
        rw [neg_apply, ← map_neg, harg, hx]
    have hs_refl_bot :
        complexSpectralBound
          (U.reflect.toSemigroup.complexGenerator (U.reflect_isComplexLinear hU)) = ⊥ :=
      (complexSpectralBound_eq_bot_iff _).mpr hneg_emp
    have hgb_pos : U.toSemigroup.growthBound = ⊥ := hs_eq.symm.trans hs_bot
    have hgb_neg : U.reflect.toSemigroup.growthBound = ⊥ :=
      (theorem_3_3_spectralBound_eq_growthBound (U.reflect_isComplexLinear hU)
        hpos.reflect.toSemigroup).symm.trans hs_refl_bot
    obtain ⟨M₁, hb₁⟩ := U.toSemigroup.exists_hasGrowthBound_of_growthBound_lt (ω := -1)
      (hgb_pos ▸ EReal.bot_lt_coe (-1))
    obtain ⟨M₂, hb₂⟩ := U.reflect.toSemigroup.exists_hasGrowthBound_of_growthBound_lt (ω := -1)
      (hgb_neg ▸ EReal.bot_lt_coe (-1))
    obtain ⟨x, hx_ne⟩ := exists_ne (0 : A)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    set t : ℝ := max 1 (Real.log (M₁ * M₂ + 1))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hprod_lt : (M₁ * Real.exp (-1 * t)) * (M₂ * Real.exp (-1 * t)) < 1 := by
      have ht_ge : Real.log (M₁ * M₂ + 1) ≤ t := le_max_right _ _
      have hM_pos : 0 < M₁ * M₂ + 1 := by positivity [hb₁.one_le, hb₂.one_le]
      have hexp_ge : M₁ * M₂ + 1 ≤ Real.exp t := by
        rw [← Real.exp_log hM_pos]
        exact Real.exp_le_exp.mpr ht_ge
      have hexp_2t : M₁ * M₂ < Real.exp (2 * t) := by
        have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht_pos.le
        have hsq : Real.exp (2 * t) = Real.exp t * Real.exp t := by
          rw [two_mul, Real.exp_add]
        nlinarith
      calc (M₁ * Real.exp (-1 * t)) * (M₂ * Real.exp (-1 * t))
          = (M₁ * M₂) * Real.exp (-(2 * t)) := by
            rw [mul_mul_mul_comm, ← Real.exp_add]
            congr 2
            ring
        _ = (M₁ * M₂) * (Real.exp (2 * t))⁻¹ := by rw [Real.exp_neg]
        _ < Real.exp (2 * t) * (Real.exp (2 * t))⁻¹ :=
            mul_lt_mul_of_pos_right hexp_2t (by positivity)
        _ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)
    have hnorm_id : ‖x‖ ≤
        ((M₂ * Real.exp (-1 * t)) * (M₁ * Real.exp (-1 * t))) * ‖x‖ := by
      have hid : U (-t) (U t x) = x := U.map_neg_apply_map_apply t x
      have hUt : U t x = U.toSemigroup.realOperator t x := by
        rw [U.toSemigroup.realOperator_def, U.toSemigroup_apply, Real.coe_toNNReal t ht_pos.le]
      have hUnt : U (-t) (U t x) = U.reflect.toSemigroup.realOperator t (U t x) := by
        rw [U.reflect.toSemigroup.realOperator_def, U.reflect.toSemigroup_apply, U.reflect_apply,
          Real.coe_toNNReal t ht_pos.le]
      calc ‖x‖ = ‖U (-t) (U t x)‖ := by rw [hid]
        _ = ‖U.reflect.toSemigroup.realOperator t (U.toSemigroup.realOperator t x)‖ := by
            rw [hUnt, hUt]
        _ ≤ ‖U.reflect.toSemigroup.realOperator t‖ *
              (‖U.toSemigroup.realOperator t‖ * ‖x‖) :=
            ((U.reflect.toSemigroup.realOperator t).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((U.toSemigroup.realOperator t).le_opNorm x)
                (norm_nonneg _))
        _ ≤ (M₂ * Real.exp (-1 * t)) * ((M₁ * Real.exp (-1 * t)) * ‖x‖) :=
            mul_le_mul (hb₂.bound t ht_pos.le)
              (mul_le_mul_of_nonneg_right (hb₁.bound t ht_pos.le) (norm_nonneg x))
              (by positivity) (by positivity [hb₂.one_le])
        _ = ((M₂ * Real.exp (-1 * t)) * (M₁ * Real.exp (-1 * t))) * ‖x‖ := by ring
    have hlt_x : ((M₂ * Real.exp (-1 * t)) * (M₁ * Real.exp (-1 * t))) * ‖x‖ < 1 * ‖x‖ :=
      mul_lt_mul_of_pos_right (by rwa [mul_comm (M₂ * _)]) hx_pos
    linarith
  exact ⟨hspec_ne, theorem_3_3_spectralBound_mem_spectrum hU hpos.toSemigroup hspec_ne, hs_eq⟩

end Corollary35

/-! ### Concrete Non-Vacuity Witnesses on `Fin 2 → ℂ` (Positive Group & Generator Pole) -/

section ConcreteWitnesses

/-- Bounded operator $x \mapsto (\mathrm{e}^t x_0, \mathrm{e}^{-t} x_1)$ on `Fin 2 → ℂ`. -/
def finTwoDiagCLM (t : ℝ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    if i = 0 then Real.exp t • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    else Real.exp (-t) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)

/-- The diagonal scaling strongly continuous group $U(t)(z_0, z_1) = (\mathrm{e}^t z_0,
\mathrm{e}^{-t} z_1)$ on the commutative $C^*$-algebra `Fin 2 → ℂ`. -/
def finTwoDiagGroup : StronglyContinuousGroup (Fin 2 → ℂ) where
  toFun := finTwoDiagCLM
  map_zero' := by
    ext x i
    fin_cases i <;> simp [finTwoDiagCLM]
  map_add' s t := by
    ext x i
    fin_cases i
    · simp [finTwoDiagCLM, Real.exp_add, mul_smul]
    · simp [finTwoDiagCLM, Real.exp_add, mul_smul, mul_left_comm]
  continuousAt_zero' x := by
    refine continuous_pi (fun i ↦ ?_) |>.continuousAt
    fin_cases i
    · change Continuous fun t : ℝ ↦ Real.exp t • x 0
      fun_prop
    · change Continuous fun t : ℝ ↦ Real.exp (-t) • x 1
      fun_prop

@[simp]
theorem finTwoDiagGroup_apply_zero (t : ℝ) (x : Fin 2 → ℂ) :
    finTwoDiagGroup t x 0 = Real.exp t • x 0 := by
  change finTwoDiagCLM t x 0 = _
  simp [finTwoDiagCLM]

@[simp]
theorem finTwoDiagGroup_apply_one (t : ℝ) (x : Fin 2 → ℂ) :
    finTwoDiagGroup t x 1 = Real.exp (-t) • x 1 := by
  change finTwoDiagCLM t x 1 = _
  simp [finTwoDiagCLM]

theorem isPositiveGroup_finTwoDiag : IsPositiveGroup finTwoDiagGroup := by
  intro t x hx i
  fin_cases i
  · change 0 ≤ finTwoDiagGroup t x 0
    rw [finTwoDiagGroup_apply_zero]
    exact smul_nonneg (Real.exp_nonneg _) (hx 0)
  · change 0 ≤ finTwoDiagGroup t x 1
    rw [finTwoDiagGroup_apply_one]
    exact smul_nonneg (Real.exp_nonneg _) (hx 1)

theorem isComplexLinear_finTwoDiagGroup : finTwoDiagGroup.toSemigroup.IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  ext i
  fin_cases i <;>
    simp [StronglyContinuousGroup.toSemigroup_apply, Complex.real_smul, mul_left_comm]

/-- Joint non-vacuity witness for Corollary 3.5: `finTwoDiagGroup` is a genuine complex-linear
strongly continuous group of positive operators on `Fin 2 → ℂ` with non-identity action. -/
theorem finTwoDiagGroup_nonvacuity_witness :
    IsPositiveGroup finTwoDiagGroup ∧
      finTwoDiagGroup.toSemigroup.IsComplexLinear ∧
      finTwoDiagGroup 1 (1 : Fin 2 → ℂ) ≠ 1 ∧
      (LinearPMap.spectrum
        (finTwoDiagGroup.toSemigroup.complexGenerator
          isComplexLinear_finTwoDiagGroup)).Nonempty := by
  refine ⟨isPositiveGroup_finTwoDiag, isComplexLinear_finTwoDiagGroup, ?_,
    (corollary_3_5_positive_group isComplexLinear_finTwoDiagGroup isPositiveGroup_finTwoDiag).1⟩
  intro h1
  have h0 := congrFun h1 0
  simp only [finTwoDiagGroup_apply_zero, Pi.one_apply, Complex.real_smul, mul_one] at h0
  have hr : Real.exp 1 = 1 := Complex.ofReal_inj.mp h0
  linarith [Real.one_lt_exp_iff.mpr zero_lt_one]

/-- Joint non-vacuity witness for Corollary 3.4: the identity positive $C_0$-semigroup on the
$C^*$-algebra `Fin 2 → ℂ` has $\mathrm{s}(A) = 0$ as a simple pole (`IsPoleOfOrder ... 0 1`) of its
generator resolvent $\mathcal{R}(\lambda, A) = \lambda^{-1} I$. -/
theorem id_semigroup_resolvent_pole_witness :
    ∃ (S : StronglyContinuousSemigroup (Fin 2 → ℂ)) (hS : S.IsComplexLinear),
      IsPositiveSemigroup S ∧
        IsPoleOfOrder (LinearPMap.resolvent (S.complexGenerator hS))
          ((complexSpectralBound (S.complexGenerator hS)).toReal : ℂ) 1 := by
  let S : StronglyContinuousSemigroup (Fin 2 → ℂ) := StronglyContinuousSemigroup.id (Fin 2 → ℂ)
  have hS : S.IsComplexLinear := by
    rw [StronglyContinuousSemigroup.isComplexLinear_iff]
    intro t z x
    simp [S]
  have hpos : IsPositiveSemigroup S := fun t x hx ↦ by
    simpa [S, StronglyContinuousSemigroup.id_apply_apply] using hx
  have hdom_mem (x : Fin 2 → ℂ) : x ∈ (S.complexGenerator hS).domain := by
    rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]
    exact StronglyContinuousSemigroup.mem_id_domain x
  have hval_zero (u : (S.complexGenerator hS).domain) : S.complexGenerator hS u = 0 := by
    rw [S.complexGenerator_apply hS u]
    have hq := S.generator_tendsto ⟨(u : Fin 2 → ℂ), StronglyContinuousSemigroup.mem_id_domain _⟩
    have hq0 : Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t (u : Fin 2 → ℂ) - (u : Fin 2 → ℂ)))
        (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_const_nhds (x := (0 : Fin 2 → ℂ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t (Set.mem_Ioi.mp ht).le
      rw [S.realOperator_def, StronglyContinuousSemigroup.id_apply_apply, sub_self, smul_zero]
    exact tendsto_nhds_unique hq hq0
  have hisRes {z : ℂ} (hz : z ≠ 0) :
      LinearPMap.IsResolventAt (S.complexGenerator hS) z
        (z⁻¹ • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) := by
    refine ⟨fun x ↦ hdom_mem _, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hval_zero, sub_zero, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_smul, mul_inv_cancel₀ hz, one_smul]
    · rw [hval_zero, sub_zero, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hres_eq {z : ℂ} (hz : z ≠ 0) :
      LinearPMap.resolvent (S.complexGenerator hS) z =
        z⁻¹ • ContinuousLinearMap.id ℂ (Fin 2 → ℂ) :=
    LinearPMap.resolvent_eq_of_isResolventAt (hisRes hz)
  have hspec_eq : LinearPMap.spectrum (S.complexGenerator hS) = {(0 : ℂ)} := by
    ext z
    rw [LinearPMap.mem_spectrum_iff, Set.mem_singleton_iff]
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · by_contra hne
      exact hnot (hisRes hne).mem_resolventSet
    · rintro rfl h0_res
      have heq := LinearPMap.eq_zero_of_apply_eq_smul h0_res ⟨1, hdom_mem 1⟩
        (by rw [hval_zero, zero_smul])
      have h1 : (1 : Fin 2 → ℂ) = 0 := congrArg Subtype.val heq
      exact one_ne_zero (congrFun h1 0)
  have hs_zero : complexSpectralBound (S.complexGenerator hS) = 0 := by
    rw [complexSpectralBound_def, hspec_eq]
    simp
  refine ⟨S, hS, hpos, ?_⟩
  rw [hs_zero, EReal.toReal_zero, Complex.ofReal_zero]
  refine IsPoleOfOrder.of_eventuallyEq_zpow_smul le_rfl
    (analyticAt_const (v := ContinuousLinearMap.id ℂ (Fin 2 → ℂ))) ?_ ?_
  · intro h0
    have happ := congrFun (DFunLike.congr_fun h0 1) 0
    exact one_ne_zero happ
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hres_eq hz]
    simp

end ConcreteWitnesses

end Papers.arxiv_2601_05025
