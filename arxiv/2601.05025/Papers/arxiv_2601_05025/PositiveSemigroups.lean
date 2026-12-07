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

public import TauCeti.Analysis.CStarAlgebra.State.Space
public import «Papers».arxiv_2601_05025.PositiveOperators
public import «Papers».arxiv_2601_05025.ResolventIntegral

import PaperLib.Analysis.Semigroups.DatkoPazy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Section 3 (Part 2): Spectral Bound Equals Growth Bound, Adjoint States, and Preduals

This module formalizes Theorem 3.3 and Proposition 3.6 of Section 3 (`ams-sec3.tex:139-293,
336-383`) of `arXiv:2601.05025` by Ulrich Groh:

* **Theorem 3.3** (`theorem_3_3_spectralBound_eq_growthBound`,
  `IsJordanOrderedSpace.spectralBound_mem_spectrum`, `theorem_3_3_spectralBound_mem_spectrum`,
  `theorem_3_3_unital_exists_state_adjoint_eigenvector`, `theorem_3_3`, `ams-sec3.tex:141-293`):
  for any positive complex-linear $C_0$-semigroup $(T(t))_{t \ge 0}$ with generator $A$ on a
  $C^*$-algebra $\mathfrak{A}$:
  - (i) $\mathrm{s}(A) = \omega_0$;
  - (ii) if $\sigma(A) \neq \emptyset$ (equivalently $-\infty < \mathrm{s}(A)$), then
    $\mathrm{s}(A) \in \sigma(A)$;
  - (iii) if $\mathfrak{A}$ is nontrivial and unital, then $\sigma(A) \neq \emptyset$ and there
    exists a state $\phi \in \mathbf{S}(\mathfrak{A})$ in the domain of the Banach dual adjoint
    $A'$ (`unboundedDualAdjoint`) such that $A' \phi = \mathrm{s}(A) \phi$.
* **Proposition 3.6** (`proposition_3_6_wstar_predual`, `proposition_3_6_cstar_dual`,
  `proposition_3_6_cstar_dual_ordered`, `ams-sec3.tex:336-383`): $\mathrm{s}(A) = \omega_0$ holds
  for positive $C_0$-semigroups on preduals of $W^*$-algebras and on duals $\mathfrak{A}^*$ of
  $C^*$-algebras.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2601_05025

open TauCeti.Semigroups

/-! ### Exponential rescaling of complex-linear semigroups and generators -/

section ExpShiftComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Exponential rescaling by a real scalar $\omega$ preserves complex linearity of a
$C_0$-semigroup. -/
theorem isComplexLinear_expShift {S : StronglyContinuousSemigroup E}
    (hS : S.IsComplexLinear) (ω : ℝ) :
    (S.expShift ω).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  rw [StronglyContinuousSemigroup.expShift_apply_apply,
    StronglyContinuousSemigroup.expShift_apply_apply, hS.map_smul, smul_comm]

/-- Exponentially shifting $S$ by $\omega \in \mathbb{R}$ shifts its complex generator by
$-(\omega : \mathbb{C})$, i.e.,
$(S.\mathrm{expShift}\;\omega).\mathrm{complexGenerator} = A - \omega I$. -/
theorem complexGenerator_expShift {S : StronglyContinuousSemigroup E}
    (hS : S.IsComplexLinear) (ω : ℝ) :
    (S.expShift ω).complexGenerator (isComplexLinear_expShift hS ω) =
      LinearPMap.subScalar (S.complexGenerator hS) (ω : ℂ) := by
  apply LinearPMap.restrictScalars_injective ℝ
  rw [StronglyContinuousSemigroup.complexGenerator_restrictScalars, S.generator_expShift]
  refine LinearPMap.ext ?_ ?_
  · ext x
    simp [StronglyContinuousSemigroup.complexGenerator_domain, S.mem_complexDomain_iff hS,
      StronglyContinuousSemigroup.generator_domain]
  · intro x hx₁ hx₂
    rw [LinearPMap.subScalar_apply, LinearPMap.restrictScalars_apply,
      LinearPMap.subScalar_apply, S.complexGenerator_apply hS, Complex.coe_smul]

/-- Strict separation helper in `EReal`: if $a < b < \top$, there exists $\omega \in \mathbb{R}$
with $a < \omega < b$. -/
private lemma exists_real_between_of_lt {a b : EReal} (hab : a < b) (hb_top : b < ⊤) :
    ∃ ω : ℝ, a < (ω : EReal) ∧ (ω : EReal) < b := by
  have hb_bot : b ≠ ⊥ := (bot_le.trans_lt hab).ne'
  set ω₁ : ℝ := b.toReal
  have hω₁ : (ω₁ : EReal) = b := EReal.coe_toReal hb_top.ne hb_bot
  rcases eq_or_ne a ⊥ with rfl | ha_bot
  · exact ⟨ω₁ - 1, EReal.bot_lt_coe _, hω₁ ▸ EReal.coe_lt_coe_iff.mpr (sub_one_lt ω₁)⟩
  · have ha_top : a < ⊤ := hab.trans hb_top
    set s₀ : ℝ := a.toReal
    have hs₀ : (s₀ : EReal) = a := EReal.coe_toReal ha_top.ne ha_bot
    have hlt_r : s₀ < ω₁ := EReal.coe_lt_coe_iff.mp (hs₀.symm ▸ hω₁.symm ▸ hab)
    refine ⟨(s₀ + ω₁) / 2, ?_, ?_⟩
    · rw [← hs₀, EReal.coe_lt_coe_iff]
      linarith
    · rw [← hω₁, EReal.coe_lt_coe_iff]
      linarith

/-- Lower bound $1 \le \|\lambda - \mu\| \cdot \|\mathcal{R}(\lambda, A)\|$ for any spectral point
$\mu \in \sigma(A)$ and resolvent point $\lambda \in \rho(A)$ of a partial linear map on a complex
Banach space. -/
theorem one_le_norm_sub_mul_norm_linearPMap_resolvent [CompleteSpace E]
    {A : E →ₗ.[ℂ] E} {μ lam : ℂ} (hμ : μ ∈ A.spectrum) (hlam : lam ∈ A.resolventSet) :
    1 ≤ ‖lam - μ‖ * ‖A.resolvent lam‖ := by
  by_contra! hlt
  rw [norm_sub_rev] at hlt
  exact (LinearPMap.mem_spectrum_iff A μ).mp hμ
    (TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one hlam hlt)

end ExpShiftComplex

/-! ### Proposition 3.6: Preduals of $W^*$-Algebras and Duals of $C^*$-Algebras
(`ams-sec3.tex:336-383`) -/

section Proposition36

/-- **Proposition 3.6(i) (`ams-sec3.tex:339-341,353-377`)**: let $\mathfrak{M}$ be a $W^*$-algebra
with predual $P = \mathfrak{M}_*$ (`WStarPredual M P`), and let $(T(t))_{t \ge 0}$ be a positive
complex-linear $C_0$-semigroup on $P$ with generator $A$. Then $\mathrm{s}(A) = \omega_0$. -/
theorem proposition_3_6_wstar_predual
    {M P : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P] [PartialOrder P]
    (hW : WStarPredual M P)
    {S : StronglyContinuousSemigroup P} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S) :
    complexSpectralBound (S.complexGenerator hS) = S.growthBound := by
  have hle := S.complexSpectralBound_complexGenerator_le_growthBound hS
  by_contra hne
  have hlt : complexSpectralBound (S.complexGenerator hS) < S.growthBound :=
    lt_of_le_of_ne hle hne
  obtain ⟨ω, hω_gt, hω_lt⟩ := exists_real_between_of_lt hlt S.growthBound_lt_top
  let S₁ : StronglyContinuousSemigroup P := S.expShift ω
  have hS₁ : S₁.IsComplexLinear := isComplexLinear_expShift hS ω
  have hpos₁ : IsPositiveSemigroup S₁ :=
    hpos.expShift (fun _ _ hc hx ↦ hW.toIsJordanOrderedSpace.smul_nonneg hc hx) ω
  have hs₁_lt : complexSpectralBound (S₁.complexGenerator hS₁) < (0 : EReal) := by
    rw [complexGenerator_expShift hS ω, complexSpectralBound_subScalar]
    simp only [Complex.ofReal_re]
    exact (EReal.sub_lt_iff (.inl (EReal.coe_ne_bot ω)) (.inl (EReal.coe_ne_top ω))).mpr
      (by simpa [zero_add] using hω_gt)
  let u : StrongDual ℂ P := hW.toDualEquiv 1
  let R₀ : P →L[ℂ] P := LinearPMap.resolvent (S₁.complexGenerator hS₁) 0
  have hR₀_pos : IsPositiveOperator R₀ :=
    hW.toIsJordanOrderedSpace.isPositiveOperator_resolvent_ofReal hS₁ hpos₁ (μ := 0)
      (by simpa using hs₁_lt)
  have hpos_int_le {φ : P} (hφ : 0 ≤ φ) {t : ℝ} (ht : 0 < t) :
      ∫ s in Set.Ioc 0 t, ‖S₁.realOperator s φ‖ ≤ ‖R₀‖ * ‖φ‖ := by
    have hcont_orb : Continuous fun s : ℝ ↦ S₁.realOperator s φ :=
      S₁.continuous_realOperator_apply φ
    have hcont_u : Continuous fun s : ℝ ↦ u (S₁.realOperator s φ) := u.continuous.comp hcont_orb
    have heq_int : ∫ s in Set.Ioc 0 t, ‖S₁.realOperator s φ‖ =
        (u (∫ s in (0 : ℝ)..t, S₁.realOperator s φ)).re := by
      rw [← intervalIntegral.integral_of_le ht.le, ← Complex.reCLM_apply,
        ← u.intervalIntegral_comp_comm (hcont_orb.intervalIntegrable (μ := volume) 0 t),
        ← Complex.reCLM.intervalIntegral_comp_comm
          (hcont_u.intervalIntegrable (μ := volume) 0 t)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      exact hW.norm_eq_re_toDualEquiv_one (hpos₁.realOperator_nonneg s hφ)
    have hu_pos : IsPositiveFunctional u := fun ψ hψ ↦ (hW.nonneg_iff ψ).mp hψ 1 zero_le_one
    have htend_R₀ := hW.toIsJordanOrderedSpace.tendsto_integral_resolvent hS₁ hpos₁
      (lam := (0 : ℂ)) (by simpa using hs₁_lt) φ
    have htend_re : Tendsto
        (fun r : ℝ ↦ (u (∫ s in (0 : ℝ)..r, S₁.realOperator s φ)).re)
        atTop (𝓝 (u (R₀ φ)).re) := by
      have ht1 := (Complex.continuous_re.tendsto _).comp ((u.continuous.tendsto _).comp htend_R₀)
      refine ht1.congr' (Eventually.of_forall fun r ↦ ?_)
      simp
    have hmono {r : ℝ} (hr : t ≤ r) :
        (u (∫ s in (0 : ℝ)..t, S₁.realOperator s φ)).re ≤
          (u (∫ s in (0 : ℝ)..r, S₁.realOperator s φ)).re := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := t) (c := r)
        (hcont_orb.intervalIntegrable (μ := volume) 0 t)
        (hcont_orb.intervalIntegrable (μ := volume) t r)
      rw [← hsplit, map_add, Complex.add_re]
      have htail_nn : 0 ≤ ∫ s in t..r, S₁.realOperator s φ :=
        hW.toIsJordanOrderedSpace.intervalIntegral_nonneg hr
          ((hcont_orb.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
          fun s _ ↦ hpos₁.realOperator_nonneg s hφ
      linarith [hu_pos.re_nonneg htail_nn]
    have hle_lim : (u (∫ s in (0 : ℝ)..t, S₁.realOperator s φ)).re ≤ (u (R₀ φ)).re :=
      ge_of_tendsto htend_re (by filter_upwards [eventually_ge_atTop t] with r hr using hmono hr)
    rw [← heq_int, ← hW.norm_eq_re_toDualEquiv_one (hR₀_pos φ hφ)] at hle_lim
    exact hle_lim.trans (R₀.le_opNorm φ)
  obtain ⟨m, hm_nn, hm_spec⟩ := hW.toIsJordanOrderedSpace.exists_bound_sum_four_nonneg
  have hfull_int_le (ψ : P) {t : ℝ} (ht : 0 < t) :
      ∫ s in Set.Ioc 0 t, ‖S₁.realOperator s ψ‖ ^ (1 : ℝ) ≤
        (4 * m * ‖R₀‖) * ‖ψ‖ ^ (1 : ℝ) := by
    simp only [Real.rpow_one]
    obtain ⟨ψ_j, hψ_pos, hψ_norm, hψ_eq⟩ := hm_spec ψ
    have hint_j (j : Fin 4) :
        IntegrableOn (fun s : ℝ ↦ ‖S₁.realOperator s (ψ_j j)‖) (Set.Ioc 0 t) :=
      (((S₁.continuous_realOperator_apply (ψ_j j)).norm).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hint_ψ : IntegrableOn (fun s : ℝ ↦ ‖S₁.realOperator s ψ‖) (Set.Ioc 0 t) :=
      (((S₁.continuous_realOperator_apply ψ).norm).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hpt : ∀ s ∈ Set.Ioc 0 t,
        ‖S₁.realOperator s ψ‖ ≤ ∑ j : Fin 4, ‖S₁.realOperator s (ψ_j j)‖ := by
      intro s _
      have happ : S₁.realOperator s ψ =
          ∑ j : Fin 4, Complex.I ^ (j : ℕ) • S₁.realOperator s (ψ_j j) := by
        conv_lhs => rw [hψ_eq]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hS₁.realOperator_map_smul s _ _
      rw [happ]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
    calc ∫ s in Set.Ioc 0 t, ‖S₁.realOperator s ψ‖
        ≤ ∫ s in Set.Ioc 0 t, ∑ j : Fin 4, ‖S₁.realOperator s (ψ_j j)‖ :=
          setIntegral_mono_on hint_ψ (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j)
            measurableSet_Ioc hpt
      _ = ∑ j : Fin 4, ∫ s in Set.Ioc 0 t, ‖S₁.realOperator s (ψ_j j)‖ :=
          integral_finsetSum Finset.univ fun j _ ↦ hint_j j
      _ ≤ ∑ j : Fin 4, ‖R₀‖ * ‖ψ_j j‖ :=
          Finset.sum_le_sum fun j _ ↦ hpos_int_le (hψ_pos j) ht
      _ ≤ ∑ _j : Fin 4, ‖R₀‖ * (m * ‖ψ‖) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hψ_norm j) (norm_nonneg R₀)
      _ = (4 * m * ‖R₀‖) * ‖ψ‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          ring
  have hstab : S₁.IsUniformlyExponentiallyStable :=
    S₁.isUniformlyExponentiallyStable_of_setIntegral_Ioc_norm_rpow_le le_rfl (by positivity)
      fun ψ t ht ↦ hfull_int_le ψ ht
  have hgb₁ : S₁.growthBound < 0 :=
    S₁.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mp hstab
  rw [S.growthBound_expShift ω] at hgb₁
  have hlt_ω : S.growthBound < (ω : EReal) :=
    ((EReal.sub_lt_iff (.inl (EReal.coe_ne_bot ω)) (.inl (EReal.coe_ne_top ω))).mp hgb₁).trans_eq
      (zero_add (ω : EReal))
  exact (hω_lt.trans hlt_ω).false

/-- **Proposition 3.6(ii) (`ams-sec3.tex:342-344,378-380`, ordered dual form)**: let $\mathfrak{A}$
be a (possibly non-unital) $C^*$-algebra, equip $\mathfrak{A}^*$ with a partial order whose positive
cone is `IsPositiveFunctional` (such as `cstarDualPartialOrder A`), and let $(T(t))_{t \ge 0}$ be a
positive complex-linear $C_0$-semigroup on $\mathfrak{A}^*$ with generator $A$. Then
$\mathrm{s}(A) = \omega_0$. -/
theorem proposition_3_6_cstar_dual_ordered
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [PartialOrder (StrongDual ℂ A)]
    (hcone : ∀ φ : StrongDual ℂ A, 0 ≤ φ ↔ IsPositiveFunctional φ)
    {S : StronglyContinuousSemigroup (StrongDual ℂ A)} (hS : S.IsComplexLinear)
    (hpos : IsPositiveSemigroup S) :
    complexSpectralBound (S.complexGenerator hS) = S.growthBound :=
  proposition_3_6_wstar_predual (cstarDualWStarPredual A hcone) hS hpos

/-- **Proposition 3.6(ii) (`ams-sec3.tex:342-344,378-380`, intrinsic `IsPositiveFunctional`
form)**: if $(T(t))_{t \ge 0}$ is a complex-linear $C_0$-semigroup on the strong dual
$\mathfrak{A}^*$ of a $C^*$-algebra $\mathfrak{A}$ preserving `IsPositiveFunctional`, then
$\mathrm{s}(A) = \omega_0$. -/
theorem proposition_3_6_cstar_dual
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : StronglyContinuousSemigroup (StrongDual ℂ A)} (hS : S.IsComplexLinear)
    (hpos : ∀ (t : ℝ≥0) (φ : StrongDual ℂ A),
      IsPositiveFunctional φ → IsPositiveFunctional (S t φ)) :
    complexSpectralBound (S.complexGenerator hS) = S.growthBound :=
  @proposition_3_6_cstar_dual_ordered A _ _ _ (cstarDualPartialOrder A)
    (cstarDualPartialOrder_nonneg_iff A) S hS hpos

end Proposition36

/-! ### Theorem 3.3: Main Spectral Theorem for Positive $C_0$-Semigroups on $C^*$-Algebras
(`ams-sec3.tex:141-293`) -/

section Theorem33

/-- Steklov local averaging operator $V_n x = (n + 1) \int_0^{1/(n+1)} S(v) x\,\mathrm{d}v$ as a
bounded $\mathbb{C}$-linear operator on $E$, used to norm-regularize dual orbits on
$\mathfrak{A}^*$. -/
private def steklovAvgOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {S : StronglyContinuousSemigroup E} (hS : S.IsComplexLinear) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (n : ℕ) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun x := ((n : ℝ) + 1) • ∫ v in (0 : ℝ)..(((n : ℝ) + 1)⁻¹), S.realOperator v x
      map_add' x y := by
        have hx := (S.continuous_realOperator_apply x).intervalIntegrable (μ := volume)
          0 (((n : ℝ) + 1)⁻¹)
        have hy := (S.continuous_realOperator_apply y).intervalIntegrable (μ := volume)
          0 (((n : ℝ) + 1)⁻¹)
        simp only [ContinuousLinearMap.map_add]
        rw [intervalIntegral.integral_add hx hy, smul_add]
      map_smul' c x := by
        simp only [RingHom.id_apply]
        have hcongr : ∫ v in (0 : ℝ)..(((n : ℝ) + 1)⁻¹), S.realOperator v (c • x) =
            c • ∫ v in (0 : ℝ)..(((n : ℝ) + 1)⁻¹), S.realOperator v x := by
          have hc_eq : (fun v : ℝ ↦ S.realOperator v (c • x)) =
              fun v : ℝ ↦ c • S.realOperator v x := by
            ext v
            exact hS.realOperator_map_smul v c x
          rw [hc_eq, intervalIntegral.integral_smul]
        rw [hcongr, smul_comm] }
    (M * Real.exp (max ω 0 * 1)) fun x ↦ by
      set B : ℝ := M * Real.exp (max ω 0 * 1)
      set δ : ℝ := ((n : ℝ) + 1)⁻¹
      have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
      have hδ_le : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      change ‖((n : ℝ) + 1) • ∫ v in (0 : ℝ)..δ, S.realOperator v x‖ ≤ B * ‖x‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        intervalIntegral.integral_of_le hδ_pos.le]
      have hint_const : IntegrableOn (fun _ : ℝ ↦ B * ‖x‖) (Set.Ioc 0 δ) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hle_int : ‖∫ v in Set.Ioc 0 δ, S.realOperator v x‖ ≤ B * ‖x‖ * δ := by
        calc ‖∫ v in Set.Ioc 0 δ, S.realOperator v x‖
            ≤ ∫ v in Set.Ioc 0 δ, B * ‖x‖ := by
              refine norm_integral_le_of_norm_le hint_const
                ((ae_restrict_mem measurableSet_Ioc).mono fun v hv ↦ ?_)
              have hBv : ‖S.realOperator v‖ ≤ B :=
                hb.norm_le_mul_exp_max_zero_mul_of_le hv.1.le (hv.2.trans hδ_le)
              exact ((S.realOperator v).le_opNorm x).trans
                (mul_le_mul_of_nonneg_right hBv (norm_nonneg x))
          _ = B * ‖x‖ * δ := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hδ_pos.le,
                sub_zero, mul_comm]
      calc ((n : ℝ) + 1) * ‖∫ v in Set.Ioc 0 δ, S.realOperator v x‖
          ≤ ((n : ℝ) + 1) * (B * ‖x‖ * δ) :=
            mul_le_mul_of_nonneg_left hle_int (by positivity)
        _ = B * ‖x‖ := by
            dsimp only [δ]
            have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]

/-- **Theorem 3.3(i) (`ams-sec3.tex:146-147,161-233`)**: let $(T(t))_{t \ge 0}$ be a
$C_0$-semigroup of positive operators on a (possibly non-unital) $C^*$-algebra $\mathfrak{A}$ with
generator $A$. Then $\mathrm{s}(A) = \omega_0$. -/
theorem theorem_3_3_spectralBound_eq_growthBound
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : StronglyContinuousSemigroup A} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S) :
    complexSpectralBound (S.complexGenerator hS) = S.growthBound := by
  have hle := S.complexSpectralBound_complexGenerator_le_growthBound hS
  by_contra hne
  have hlt : complexSpectralBound (S.complexGenerator hS) < S.growthBound :=
    lt_of_le_of_ne hle hne
  obtain ⟨ω, hω_gt, hω_lt⟩ := exists_real_between_of_lt hlt S.growthBound_lt_top
  let S₁ : StronglyContinuousSemigroup A := S.expShift ω
  have hS₁ : S₁.IsComplexLinear := isComplexLinear_expShift hS ω
  have hpos₁ : IsPositiveSemigroup S₁ :=
    hpos.expShift (fun _ _ hc hx ↦ smul_nonneg hc hx) ω
  have hs₁_lt : complexSpectralBound (S₁.complexGenerator hS₁) < (0 : EReal) := by
    rw [complexGenerator_expShift hS ω, complexSpectralBound_subScalar]
    simp only [Complex.ofReal_re]
    exact (EReal.sub_lt_iff (.inl (EReal.coe_ne_bot ω)) (.inl (EReal.coe_ne_top ω))).mpr
      (by simpa [zero_add] using hω_gt)
  obtain ⟨ω₁, M₁, hb₁⟩ := S₁.existsGrowthBound
  set B : ℝ := M₁ * Real.exp (max ω₁ 0 * 1)
  have hB_one : 1 ≤ B := by
    have h1 : 1 ≤ Real.exp (max ω₁ 0 * 1) :=
      Real.one_le_exp (mul_nonneg (le_max_right ω₁ 0) zero_le_one)
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ M₁ * Real.exp (max ω₁ 0 * 1) :=
          mul_le_mul hb₁.one_le h1 zero_le_one (by linarith [hb₁.one_le])
  let R₀ : A →L[ℂ] A := LinearPMap.resolvent (S₁.complexGenerator hS₁) 0
  have hR₀_pos : IsPositiveOperator R₀ :=
    cstarIsJordanOrderedSpace.isPositiveOperator_resolvent_ofReal hS₁ hpos₁ (μ := 0)
      (by simpa using hs₁_lt)
  let W_dual := @cstarDualWStarPredual A _ _ _ (cstarDualPartialOrder A)
    (cstarDualPartialOrder_nonneg_iff A)
  let u : StrongDual ℂ (StrongDual ℂ A) :=
    (@WStarPredual.toDualEquiv _ _ _ _ _ _ _ (cstarDualPartialOrder A) W_dual) 1
  have hu_norm_eq {ψ : StrongDual ℂ A} (hψ : IsPositiveFunctional ψ) :
      ‖ψ‖ = (u ψ).re :=
    @WStarPredual.norm_eq_re_toDualEquiv_one _ _ _ _ _ _ _
      (cstarDualPartialOrder A) W_dual ψ ((cstarDualPartialOrder_nonneg_iff A ψ).mpr hψ)
  let V : ℕ → A →L[ℂ] A := fun n ↦ steklovAvgOp hS₁ hb₁ n
  have hV_norm (n : ℕ) : ‖V n‖ ≤ B :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hV_pos (n : ℕ) : IsPositiveOperator (V n) := by
    intro x hx
    change 0 ≤ ((n : ℝ) + 1) • ∫ v in (0 : ℝ)..(((n : ℝ) + 1)⁻¹), S₁.realOperator v x
    have hδ_nn : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have hint : IntegrableOn (fun v : ℝ ↦ S₁.realOperator v x)
        (Set.Ioc 0 (((n : ℝ) + 1)⁻¹)) :=
      ((S₁.continuous_realOperator_apply x).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    exact smul_nonneg (by positivity)
      (cstarIsJordanOrderedSpace.intervalIntegral_nonneg hδ_nn hint
        fun v _ ↦ hpos₁.realOperator_nonneg v hx)
  have hV_tendsto (x : A) : Tendsto (fun n : ℕ ↦ V n x) atTop (𝓝 x) := by
    have havg := S₁.tendsto_average_orbit_zero x
    have hδ_tend : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)⟩
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine (havg.comp hδ_tend).congr fun n ↦ ?_
    dsimp only [V, steklovAvgOp]
    change (1 / (((n : ℝ) + 1)⁻¹)) •
        ∫ v in Set.Ioc 0 (((n : ℝ) + 1)⁻¹), S₁.realOperator v x =
      ((n : ℝ) + 1) • ∫ v in (0 : ℝ)..(((n : ℝ) + 1)⁻¹), S₁.realOperator v x
    rw [one_div, inv_inv, intervalIntegral.integral_of_le (by positivity)]
  let T₁_clm : ℝ → A →L[ℂ] A := fun s ↦ S₁.complexLinearOperator hS₁ s.toNNReal
  have hT₁_apply (s : ℝ) (x : A) : T₁_clm s x = S₁.realOperator s x := by
    simp [T₁_clm, S₁.realOperator_def]
  have hT₁_pos (s : ℝ) : IsPositiveOperator (T₁_clm s) :=
    hpos₁.isPositiveOperator_complexLinearOperator hS₁ s.toNNReal
  have hcomp_cont_on (n : ℕ) :
      ContinuousOn (fun s : ℝ ↦ (T₁_clm s).comp (V n)) (Set.Ici 0) := by
    set δ : ℝ := ((n : ℝ) + 1)⁻¹
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    set K_loc : ℝ := M₁ * Real.exp (|ω₁| * (s₀ + 1 + δ))
    have hK_pos : 0 < K_loc := by positivity [hb₁.one_le]
    set η_rad : ℝ := min 1 (ε * δ / (4 * K_loc))
    have hη_pos : 0 < η_rad := lt_min zero_lt_one (by positivity)
    refine ⟨η_rad, hη_pos, fun s hs hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have hs_le : s ≤ s₀ + 1 := by
      rw [Real.dist_eq] at hdist
      linarith [abs_lt.mp (hdist.trans_le (min_le_left _ _))]
    have hnorm_bound {u : ℝ} (hu0 : 0 ≤ u) (hu_top : u ≤ s₀ + 1 + δ) :
        ‖S₁.realOperator u‖ ≤ K_loc := by
      refine (hb₁.bound u hu0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (zero_le_one.trans hb₁.one_le))
      calc ω₁ * u ≤ |ω₁| * u := mul_le_mul_of_nonneg_right (le_abs_self ω₁) hu0
        _ ≤ |ω₁| * (s₀ + 1 + δ) := mul_le_mul_of_nonneg_left hu_top (abs_nonneg ω₁)
    have hdiff_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb_top : b ≤ s₀ + 1) (x : A) :
        ‖((T₁_clm b).comp (V n) - (T₁_clm a).comp (V n)) x‖ ≤
          ((n : ℝ) + 1) * (2 * K_loc * (b - a)) * ‖x‖ := by
      have hshift_eq {r : ℝ} (hr : 0 ≤ r) :
          (T₁_clm r) (V n x) = ((n : ℝ) + 1) • ∫ u in r..(r + δ), S₁.realOperator u x := by
        have hcont_x := S₁.continuous_realOperator_apply x
        change T₁_clm r (((n : ℝ) + 1) • ∫ v in (0 : ℝ)..δ, S₁.realOperator v x) = _
        rw [(T₁_clm r).map_smul_of_tower,
          ← (T₁_clm r).intervalIntegral_comp_comm (hcont_x.intervalIntegrable (μ := volume) 0 δ)]
        congr 1
        have h1 : ∫ v in (0 : ℝ)..δ, T₁_clm r (S₁.realOperator v x) =
            ∫ v in (0 : ℝ)..δ, S₁.realOperator (v + r) x := by
          rw [intervalIntegral.integral_of_le hδ_pos.le, intervalIntegral.integral_of_le hδ_pos.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
          rw [hT₁_apply, ← S₁.realOperator_add_apply r v hr hv.1.le, add_comm]
        rw [h1]
        simpa [zero_add, add_comm δ r] using
          intervalIntegral.integral_comp_add_right (fun u ↦ S₁.realOperator u x) r (a := 0) (b := δ)
      change ‖T₁_clm b (V n x) - T₁_clm a (V n x)‖ ≤ _
      rw [hshift_eq (ha0.trans hab), hshift_eq ha0, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hcont_x := S₁.continuous_realOperator_apply x
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b) (c := b + δ)
        (hcont_x.intervalIntegrable (μ := volume) a b)
        (hcont_x.intervalIntegrable (μ := volume) b (b + δ))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (a := a) (b := a + δ) (c := b + δ)
        (hcont_x.intervalIntegrable (μ := volume) a (a + δ))
        (hcont_x.intervalIntegrable (μ := volume) (a + δ) (b + δ))
      have hrewrite : (∫ u in b..(b + δ), S₁.realOperator u x) -
          (∫ u in a..(a + δ), S₁.realOperator u x) =
          (∫ u in (a + δ)..(b + δ), S₁.realOperator u x) -
            (∫ u in a..b, S₁.realOperator u x) := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (∫ u in b..(b + δ), S₁.realOperator u x),
          add_comm (∫ u in (a + δ)..(b + δ), S₁.realOperator u x)]
        exact hadj1.trans hadj2.symm
      rw [hrewrite]
      have hseg_bound {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq_top : q ≤ s₀ + 1 + δ) :
          ‖∫ u in p..q, S₁.realOperator u x‖ ≤ K_loc * (q - p) * ‖x‖ := by
        rw [intervalIntegral.integral_of_le hpq]
        calc ‖∫ u in Set.Ioc p q, S₁.realOperator u x‖
            ≤ ∫ _u in Set.Ioc p q, K_loc * ‖x‖ := by
              refine norm_integral_le_of_norm_le
                (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
              exact ((S₁.realOperator u).le_opNorm x).trans
                (mul_le_mul_of_nonneg_right
                  (hnorm_bound (hp0.trans hu.1.le) (hu.2.trans hq_top)) (norm_nonneg x))
          _ = K_loc * (q - p) * ‖x‖ := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpq]
              ring
      have hb1 := hseg_bound (by positivity) (by linarith) (by linarith) (p := a + δ) (q := b + δ)
      have hb2 := hseg_bound ha0 hab (by linarith)
      have hsub_norm : ‖(∫ u in (a + δ)..(b + δ), S₁.realOperator u x) -
          (∫ u in a..b, S₁.realOperator u x)‖ ≤ 2 * K_loc * (b - a) * ‖x‖ := by
        calc ‖(∫ u in (a + δ)..(b + δ), S₁.realOperator u x) -
                (∫ u in a..b, S₁.realOperator u x)‖
            ≤ ‖∫ u in (a + δ)..(b + δ), S₁.realOperator u x‖ +
                ‖∫ u in a..b, S₁.realOperator u x‖ := norm_sub_le _ _
          _ ≤ K_loc * ((b + δ) - (a + δ)) * ‖x‖ + K_loc * (b - a) * ‖x‖ := add_le_add hb1 hb2
          _ = 2 * K_loc * (b - a) * ‖x‖ := by ring
      calc ((n : ℝ) + 1) * ‖(∫ u in (a + δ)..(b + δ), S₁.realOperator u x) -
              (∫ u in a..b, S₁.realOperator u x)‖
          ≤ ((n : ℝ) + 1) * (2 * K_loc * (b - a) * ‖x‖) :=
            mul_le_mul_of_nonneg_left hsub_norm (by positivity)
        _ = ((n : ℝ) + 1) * (2 * K_loc * (b - a)) * ‖x‖ := by ring
    have habs_lt : |s - s₀| < ε * δ / (4 * K_loc) := by
      rw [Real.dist_eq] at hdist
      exact hdist.trans_le (min_le_right _ _)
    have hop_le : ‖(T₁_clm s).comp (V n) - (T₁_clm s₀).comp (V n)‖ ≤
        ((n : ℝ) + 1) * (2 * K_loc * |s - s₀|) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rcases le_total s₀ s with hle_s | hle_s
      · rw [abs_of_nonneg (sub_nonneg.mpr hle_s)]
        exact hdiff_le hs₀ hle_s hs_le x
      · rw [← norm_neg, show -(((T₁_clm s).comp (V n) - (T₁_clm s₀).comp (V n)) x) =
            ((T₁_clm s₀).comp (V n) - (T₁_clm s).comp (V n)) x by
              simp only [sub_apply]; abel,
          abs_of_nonpos (sub_nonpos.mpr hle_s), neg_sub]
        exact hdiff_le hs hle_s (by linarith [Set.mem_Ici.mp hs₀]) x
    have hstrict : ((n : ℝ) + 1) * (2 * K_loc * |s - s₀|) < ε := by
      calc ((n : ℝ) + 1) * (2 * K_loc * |s - s₀|)
          < ((n : ℝ) + 1) * (2 * K_loc * (ε * δ / (4 * K_loc))) := by
            gcongr
        _ = ε / 2 := by
            dsimp only [δ]
            have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
            have hne2 : K_loc ≠ 0 := hK_pos.ne'
            field_simp [hne1, hne2]
            ring
        _ < ε := half_lt_self hε
    exact hop_le.trans_lt hstrict
  let dualNormEnn : StrongDual ℂ A → ℝ → ℝ≥0∞ := fun φ s ↦ ‖dualAdjoint (T₁_clm s) φ‖ₑ
  have hpos_dual_lint (φ : StrongDual ℂ A) (hφ : IsPositiveFunctional φ) {t : ℝ} (ht : 0 < t) :
      ∫⁻ s in Set.Ioc 0 t, dualNormEnn φ s ≤ ENNReal.ofReal (B * ‖R₀‖ * ‖φ‖) := by
    let η : ℕ → ℝ → StrongDual ℂ A := fun n s ↦
      dualAdjoint ((T₁_clm (max s 0)).comp (V n)) φ
    have hη_cont (n : ℕ) : Continuous (η n) := by
      have hclm_cont : Continuous fun s : ℝ ↦ (T₁_clm (max s 0)).comp (V n) :=
        (hcomp_cont_on n).comp_continuous (continuous_id.max continuous_const)
          fun s ↦ le_max_right s 0
      let pre : (A →L[ℂ] A) →L[ℂ] StrongDual ℂ A :=
        LinearMap.mkContinuous
          { toFun L := dualAdjoint L φ
            map_add' _ _ := by ext y; simp
            map_smul' _ _ := by ext y; simp }
          ‖φ‖ fun L ↦ by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
            calc ‖φ (L y)‖ ≤ ‖φ‖ * ‖L y‖ := φ.le_opNorm _
              _ ≤ ‖φ‖ * (‖L‖ * ‖y‖) := mul_le_mul_of_nonneg_left (L.le_opNorm y) (norm_nonneg φ)
              _ = ‖φ‖ * ‖L‖ * ‖y‖ := by ring
      exact pre.continuous.comp hclm_cont
    have hη_pos (n : ℕ) (s : ℝ) : IsPositiveFunctional (η n s) :=
      fun y hy ↦ hφ _ (hT₁_pos (max s 0) _ (hV_pos n y hy))
    have hη_int_bound (n : ℕ) :
        ∫⁻ s in Set.Ioc 0 t, ‖η n s‖ₑ ≤ ENNReal.ofReal (B * ‖R₀‖ * ‖φ‖) := by
      have hnorm_cont : Continuous fun s : ℝ ↦ ‖η n s‖ := (hη_cont n).norm
      have hnorm_int : IntegrableOn (fun s : ℝ ↦ ‖η n s‖) (Set.Ioc 0 t) :=
        (hnorm_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hl_eq : ∫⁻ s in Set.Ioc 0 t, ‖η n s‖ₑ =
          ENNReal.ofReal (∫ s in Set.Ioc 0 t, ‖η n s‖) := by
        rw [ofReal_integral_eq_lintegral_ofReal hnorm_int
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        exact setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
          (ofReal_norm _).symm
      rw [hl_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      let J_n : StrongDual ℂ A := ∫ s in (0 : ℝ)..t, η n s
      have hJn_pos : IsPositiveFunctional J_n := by
        have hnn : (cstarDualPartialOrder A).le 0 J_n :=
          @IsJordanOrderedSpace.intervalIntegral_nonneg (StrongDual ℂ A) _ _ _
            (cstarDualPartialOrder A)
            (@WStarPredual.toIsJordanOrderedSpace _ _ _ _ _ _ _ (cstarDualPartialOrder A)
              inferInstance W_dual)
            0 t ht.le (η n)
            (((hη_cont n).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
            fun s _ ↦ (cstarDualPartialOrder_nonneg_iff A _).mpr (hη_pos n s)
        exact (cstarDualPartialOrder_nonneg_iff A J_n).mp hnn
      have hint_eq_norm : ∫ s in Set.Ioc 0 t, ‖η n s‖ = ‖J_n‖ := by
        have huη_cont : Continuous fun s : ℝ ↦ u (η n s) := u.continuous.comp (hη_cont n)
        rw [← intervalIntegral.integral_of_le ht.le, hu_norm_eq hJn_pos, ← Complex.reCLM_apply,
          ← u.intervalIntegral_comp_comm ((hη_cont n).intervalIntegrable (μ := volume) 0 t),
          ← Complex.reCLM.intervalIntegral_comp_comm
            (huη_cont.intervalIntegrable (μ := volume) 0 t)]
        exact intervalIntegral.integral_congr fun s _ ↦ hu_norm_eq (hη_pos n s)
      rw [hint_eq_norm]
      have hJn_le_rhs : ∀ y : A, 0 ≤ y → J_n y ≤ φ (R₀ (V n y)) := by
        intro y hy
        let ev_y : StrongDual ℂ A →L[ℂ] ℂ := NormedSpace.inclusionInDoubleDual ℂ A y
        have hJn_app : J_n y = ∫ s in (0 : ℝ)..t, η n s y :=
          (ev_y.intervalIntegral_comp_comm ((hη_cont n).intervalIntegrable (μ := volume) 0 t)).symm
        have hVy_nn : 0 ≤ V n y := hV_pos n y hy
        have hcont_Vy : Continuous fun s : ℝ ↦ S₁.realOperator s (V n y) :=
          S₁.continuous_realOperator_apply (V n y)
        have hη_app : ∫ s in (0 : ℝ)..t, η n s y =
            φ (∫ s in (0 : ℝ)..t, S₁.realOperator s (V n y)) := by
          rw [← φ.intervalIntegral_comp_comm (hcont_Vy.intervalIntegrable (μ := volume) 0 t),
            intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          change φ (T₁_clm (max s 0) (V n y)) = φ (S₁.realOperator s (V n y))
          rw [max_eq_left hs.1.le, hT₁_apply]
        rw [hJn_app, hη_app]
        obtain ⟨-, -, htend_w⟩ :=
          cstarIsJordanOrderedSpace.weak_resolvent_eq_improper_integral hS₁ hpos₁
            (μ := 0) (by simpa using hs₁_lt) hVy_nn hφ
        have htend_simp : Tendsto
            (fun r : ℝ ↦ (φ (∫ s in (0 : ℝ)..r, S₁.realOperator s (V n y))).re)
            atTop (𝓝 (φ (R₀ (V n y))).re) :=
          ((Complex.continuous_re.tendsto _).comp htend_w).congr'
            (Eventually.of_forall fun _ ↦ by simp)
        have hmono_r {r : ℝ} (hr : t ≤ r) :
            (φ (∫ s in (0 : ℝ)..t, S₁.realOperator s (V n y))).re ≤
              (φ (∫ s in (0 : ℝ)..r, S₁.realOperator s (V n y))).re := by
          have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := t) (c := r)
            (hcont_Vy.intervalIntegrable (μ := volume) 0 t)
            (hcont_Vy.intervalIntegrable (μ := volume) t r)
          rw [← hsplit, map_add, Complex.add_re]
          have htail := cstarIsJordanOrderedSpace.intervalIntegral_nonneg hr
            ((hcont_Vy.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
            fun s _ ↦ hpos₁.realOperator_nonneg s hVy_nn
          linarith [hφ.re_nonneg htail]
        have hre_le : (φ (∫ s in (0 : ℝ)..t, S₁.realOperator s (V n y))).re ≤
            (φ (R₀ (V n y))).re :=
          ge_of_tendsto htend_simp
            (by filter_upwards [eventually_ge_atTop t] with r hr using hmono_r hr)
        have him_lhs : (φ (∫ s in (0 : ℝ)..t, S₁.realOperator s (V n y))).im = 0 :=
          hφ.im_eq_zero (cstarIsJordanOrderedSpace.intervalIntegral_nonneg ht.le
            ((hcont_Vy.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
            fun s _ ↦ hpos₁.realOperator_nonneg s hVy_nn)
        have him_rhs : (φ (R₀ (V n y))).im = 0 := hφ.im_eq_zero (hR₀_pos _ hVy_nn)
        exact Complex.le_def.mpr ⟨hre_le, him_lhs.trans him_rhs.symm⟩
      have hnorm_le := hJn_pos.norm_le_of_le (ψ := dualAdjoint (R₀.comp (V n)) φ) hJn_le_rhs
      refine hnorm_le.trans ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      calc ‖φ (R₀ (V n y))‖
          ≤ ‖φ‖ * ‖R₀ (V n y)‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * (‖R₀‖ * (‖V n‖ * ‖y‖)) :=
            mul_le_mul_of_nonneg_left
              ((R₀.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((V n).le_opNorm y) (norm_nonneg R₀)))
              (norm_nonneg φ)
        _ ≤ ‖φ‖ * (‖R₀‖ * (B * ‖y‖)) := by
            gcongr
            exact hV_norm n
        _ = B * ‖R₀‖ * ‖φ‖ * ‖y‖ := by ring
    have hpt_liminf : ∀ s ∈ Set.Ioc 0 t,
        dualNormEnn φ s ≤ liminf (fun n : ℕ ↦ ‖η n s‖ₑ) atTop := by
      intro s hs
      have hfin : liminf (fun n : ℕ ↦ ‖η n s‖ₑ) atTop ≤ ENNReal.ofReal (B * ‖T₁_clm s‖ * ‖φ‖) := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
        rw [← ofReal_norm (η n s)]
        refine ENNReal.ofReal_le_ofReal ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        change ‖φ (T₁_clm (max s 0) (V n y))‖ ≤ _
        rw [max_eq_left hs.1.le]
        calc ‖φ (T₁_clm s (V n y))‖
            ≤ ‖φ‖ * (‖T₁_clm s‖ * (‖V n‖ * ‖y‖)) :=
              (φ.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left
                  (((T₁_clm s).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_left ((V n).le_opNorm y) (norm_nonneg _)))
                  (norm_nonneg φ))
          _ ≤ ‖φ‖ * (‖T₁_clm s‖ * (B * ‖y‖)) := by
              gcongr
              exact hV_norm n
          _ = B * ‖T₁_clm s‖ * ‖φ‖ * ‖y‖ := by ring
      set L_val : ℝ := (liminf (fun n : ℕ ↦ ‖η n s‖ₑ) atTop).toReal
      have hL_nn : 0 ≤ L_val := ENNReal.toReal_nonneg
      have hL_coe : ENNReal.ofReal L_val = liminf (fun n : ℕ ↦ ‖η n s‖ₑ) atTop :=
        ENNReal.ofReal_toReal (hfin.trans_lt ENNReal.ofReal_lt_top).ne
      dsimp only [dualNormEnn]
      rw [← hL_coe, ← ofReal_norm (dualAdjoint (T₁_clm s) φ)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine ContinuousLinearMap.opNorm_le_bound _ hL_nn fun y ↦ ?_
      rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
      · simp [norm_eq_zero.mp hy0.symm]
      · set z : A := ‖y‖⁻¹ • y
        have hz_norm : ‖z‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
        have htend_z : Tendsto (fun n : ℕ ↦ ‖η n s z‖ₑ) atTop
            (𝓝 ‖dualAdjoint (T₁_clm s) φ z‖ₑ) := by
          have ht1 := ((φ.continuous.tendsto _).comp
            (((T₁_clm s).continuous.tendsto z).comp (hV_tendsto z))).eNorm
          refine ht1.congr fun n ↦ ?_
          change ‖φ (T₁_clm s (V n z))‖ₑ = ‖φ (T₁_clm (max s 0) (V n z))‖ₑ
          rw [max_eq_left hs.1.le]
        have hle_z_enn : ‖dualAdjoint (T₁_clm s) φ z‖ₑ ≤ ENNReal.ofReal L_val := by
          rw [hL_coe, ← htend_z.liminf_eq]
          refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
          have h1 : ‖η n s z‖ ≤ ‖η n s‖ :=
            ((η n s).le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg _) hz_norm)
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal h1
        rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hL_nn] at hle_z_enn
        have hz_app : dualAdjoint (T₁_clm s) φ z = ‖y‖⁻¹ • dualAdjoint (T₁_clm s) φ y :=
          (dualAdjoint (T₁_clm s) φ).map_smul_of_tower ‖y‖⁻¹ y
        rw [hz_app, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)] at hle_z_enn
        exact ((inv_mul_le_iff₀ hy_pos).mp hle_z_enn).trans_eq (mul_comm _ _)
    calc ∫⁻ s in Set.Ioc 0 t, dualNormEnn φ s
        ≤ ∫⁻ s in Set.Ioc 0 t, liminf (fun n : ℕ ↦ ‖η n s‖ₑ) atTop :=
          setLIntegral_mono' measurableSet_Ioc hpt_liminf
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ s in Set.Ioc 0 t, ‖η n s‖ₑ) atTop :=
          lintegral_liminf_le fun n ↦ (hη_cont n).eNorm.measurable
      _ ≤ ENNReal.ofReal (B * ‖R₀‖ * ‖φ‖) :=
          liminf_le_of_frequently_le' (Eventually.of_forall hη_int_bound).frequently
  set K_unif : ℝ := max B (4 * B ^ 2 * ‖R₀‖)
  have hK_unif_one : 1 ≤ K_unif := hB_one.trans (le_max_left _ _)
  have hS₁_unif_bdd (t : ℝ) (ht : 0 ≤ t) : ‖S₁.realOperator t‖ ≤ K_unif := by
    rcases le_or_gt t 1 with ht1 | ht1
    · exact (hb₁.norm_le_mul_exp_max_zero_mul_of_le ht ht1).trans (le_max_left _ _)
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      refine NormedSpace.norm_le_dual_bound ℂ _ (by positivity) fun φ ↦ ?_
      obtain ⟨φ_j, hφ_pos, hφ_norm, hφ_eq⟩ := cstar_exists_sum_four_dual_nonneg φ
      have hcomp_bound (j : Fin 4) :
          ‖φ_j j (S₁.realOperator t x)‖ ≤ (B ^ 2 * ‖R₀‖) * ‖x‖ * ‖φ‖ := by
        have hpt_u : ∀ u ∈ Set.Ioc (t - 1) t,
            ENNReal.ofReal ‖φ_j j (S₁.realOperator t x)‖ ≤
              ENNReal.ofReal (B * ‖x‖) * dualNormEnn (φ_j j) u := by
          intro u hu
          have hu_nn : 0 ≤ u := (sub_nonneg.mpr ht1.le).trans hu.1.le
          have htu_nn : 0 ≤ t - u := sub_nonneg.mpr hu.2
          have htu_le : t - u ≤ 1 := by linarith [hu.1]
          have hcomp_eq : S₁.realOperator t x = S₁.realOperator u (S₁.realOperator (t - u) x) := by
            rw [← S₁.realOperator_add_apply u (t - u) hu_nn htu_nn, add_sub_cancel]
          have hBu : ‖S₁.realOperator (t - u) x‖ ≤ B * ‖x‖ :=
            ((S₁.realOperator (t - u)).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right
                (hb₁.norm_le_mul_exp_max_zero_mul_of_le htu_nn htu_le) (norm_nonneg x))
          have hle_r : ‖φ_j j (S₁.realOperator t x)‖ ≤
              (B * ‖x‖) * ‖dualAdjoint (T₁_clm u) (φ_j j)‖ := by
            rw [hcomp_eq, ← hT₁_apply]
            calc ‖dualAdjoint (T₁_clm u) (φ_j j) (S₁.realOperator (t - u) x)‖
                ≤ ‖dualAdjoint (T₁_clm u) (φ_j j)‖ * ‖S₁.realOperator (t - u) x‖ :=
                  (dualAdjoint (T₁_clm u) (φ_j j)).le_opNorm _
              _ ≤ ‖dualAdjoint (T₁_clm u) (φ_j j)‖ * (B * ‖x‖) :=
                  mul_le_mul_of_nonneg_left hBu (norm_nonneg _)
              _ = (B * ‖x‖) * ‖dualAdjoint (T₁_clm u) (φ_j j)‖ := mul_comm _ _
          dsimp only [dualNormEnn]
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hle_r
        have hsub : Set.Ioc (t - 1) t ⊆ Set.Ioc 0 t :=
          Set.Ioc_subset_Ioc_left (sub_nonneg.mpr ht1.le)
        have hvol1 : volume (Set.Ioc (t - 1) t) = 1 := by
          rw [Real.volume_Ioc, sub_sub_cancel, ENNReal.ofReal_one]
        have hlint : ENNReal.ofReal ‖φ_j j (S₁.realOperator t x)‖ ≤
            ENNReal.ofReal ((B ^ 2 * ‖R₀‖) * ‖x‖ * ‖φ‖) := by
          calc ENNReal.ofReal ‖φ_j j (S₁.realOperator t x)‖
              = ∫⁻ _u in Set.Ioc (t - 1) t, ENNReal.ofReal ‖φ_j j (S₁.realOperator t x)‖ := by
                rw [setLIntegral_const, hvol1, mul_one]
            _ ≤ ∫⁻ u in Set.Ioc (t - 1) t,
                  ENNReal.ofReal (B * ‖x‖) * dualNormEnn (φ_j j) u :=
                setLIntegral_mono' measurableSet_Ioc hpt_u
            _ = ENNReal.ofReal (B * ‖x‖) * ∫⁻ u in Set.Ioc (t - 1) t, dualNormEnn (φ_j j) u :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (B * ‖x‖) * ∫⁻ u in Set.Ioc 0 t, dualNormEnn (φ_j j) u := by
                gcongr
            _ ≤ ENNReal.ofReal (B * ‖x‖) * ENNReal.ofReal (B * ‖R₀‖ * ‖φ_j j‖) := by
                gcongr
                exact hpos_dual_lint (φ_j j) (hφ_pos j) (zero_lt_one.trans ht1)
            _ ≤ ENNReal.ofReal (B * ‖x‖) * ENNReal.ofReal (B * ‖R₀‖ * ‖φ‖) := by
                gcongr
                exact hφ_norm j
            _ = ENNReal.ofReal ((B ^ 2 * ‖R₀‖) * ‖x‖ * ‖φ‖) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                ring
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
      have happ_φ : φ (S₁.realOperator t x) =
          ∑ j : Fin 4, Complex.I ^ (j : ℕ) * φ_j j (S₁.realOperator t x) := by
        conv_lhs => rw [hφ_eq]
        simp
      rw [happ_φ]
      calc ‖∑ j : Fin 4, Complex.I ^ (j : ℕ) * φ_j j (S₁.realOperator t x)‖
          ≤ ∑ j : Fin 4, ‖Complex.I ^ (j : ℕ) * φ_j j (S₁.realOperator t x)‖ := norm_sum_le _ _
        _ = ∑ j : Fin 4, ‖φ_j j (S₁.realOperator t x)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
        _ ≤ ∑ _j : Fin 4, (B ^ 2 * ‖R₀‖) * ‖x‖ * ‖φ‖ :=
            Finset.sum_le_sum fun j _ ↦ hcomp_bound j
        _ = (4 * B ^ 2 * ‖R₀‖) * ‖x‖ * ‖φ‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat]
            ring
        _ ≤ K_unif * ‖x‖ * ‖φ‖ := by
            gcongr
            exact le_max_right _ _
  set T₀ : ℝ := 8 * K_unif * B * ‖R₀‖ + 1
  have hT₀_pos : 0 < T₀ := by positivity
  have hS₁_half : ‖S₁ ⟨T₀, hT₀_pos.le⟩‖ ≤ 1 / 2 := by
    have hcoe : S₁ ⟨T₀, hT₀_pos.le⟩ = S₁.realOperator T₀ := by
      rw [S₁.realOperator_def]
      congr 1
      ext
      exact Real.coe_toNNReal T₀ hT₀_pos.le |>.symm
    rw [hcoe]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    refine NormedSpace.norm_le_dual_bound ℂ _ (by positivity) fun φ ↦ ?_
    obtain ⟨φ_j, hφ_pos, hφ_norm, hφ_eq⟩ := cstar_exists_sum_four_dual_nonneg φ
    have hcomp_T₀ (j : Fin 4) :
        ‖φ_j j (S₁.realOperator T₀ x)‖ ≤ (1 / 8) * ‖x‖ * ‖φ‖ := by
      have hpt_u : ∀ u ∈ Set.Ioc 0 T₀,
          ENNReal.ofReal ‖φ_j j (S₁.realOperator T₀ x)‖ ≤
            ENNReal.ofReal (K_unif * ‖x‖) * dualNormEnn (φ_j j) u := by
        intro u hu
        have hTu_nn : 0 ≤ T₀ - u := sub_nonneg.mpr hu.2
        have hcomp_eq : S₁.realOperator T₀ x = S₁.realOperator u (S₁.realOperator (T₀ - u) x) := by
          rw [← S₁.realOperator_add_apply u (T₀ - u) hu.1.le hTu_nn, add_sub_cancel]
        have hKu : ‖S₁.realOperator (T₀ - u) x‖ ≤ K_unif * ‖x‖ :=
          ((S₁.realOperator (T₀ - u)).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hS₁_unif_bdd (T₀ - u) hTu_nn) (norm_nonneg x))
        have hle_r : ‖φ_j j (S₁.realOperator T₀ x)‖ ≤
            (K_unif * ‖x‖) * ‖dualAdjoint (T₁_clm u) (φ_j j)‖ := by
          rw [hcomp_eq, ← hT₁_apply]
          calc ‖dualAdjoint (T₁_clm u) (φ_j j) (S₁.realOperator (T₀ - u) x)‖
              ≤ ‖dualAdjoint (T₁_clm u) (φ_j j)‖ * ‖S₁.realOperator (T₀ - u) x‖ :=
                (dualAdjoint (T₁_clm u) (φ_j j)).le_opNorm _
            _ ≤ ‖dualAdjoint (T₁_clm u) (φ_j j)‖ * (K_unif * ‖x‖) :=
                mul_le_mul_of_nonneg_left hKu (norm_nonneg _)
            _ = (K_unif * ‖x‖) * ‖dualAdjoint (T₁_clm u) (φ_j j)‖ := mul_comm _ _
        dsimp only [dualNormEnn]
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hle_r
      have hvolT₀ : volume (Set.Ioc 0 T₀) = ENNReal.ofReal T₀ := by
        rw [Real.volume_Ioc, sub_zero]
      have hlint : ENNReal.ofReal (T₀ * ‖φ_j j (S₁.realOperator T₀ x)‖) ≤
          ENNReal.ofReal ((K_unif * B * ‖R₀‖) * ‖x‖ * ‖φ‖) := by
        calc ENNReal.ofReal (T₀ * ‖φ_j j (S₁.realOperator T₀ x)‖)
            = ENNReal.ofReal T₀ * ENNReal.ofReal ‖φ_j j (S₁.realOperator T₀ x)‖ :=
              ENNReal.ofReal_mul hT₀_pos.le
          _ = ∫⁻ _u in Set.Ioc 0 T₀, ENNReal.ofReal ‖φ_j j (S₁.realOperator T₀ x)‖ := by
              rw [setLIntegral_const, hvolT₀, mul_comm]
          _ ≤ ∫⁻ u in Set.Ioc 0 T₀, ENNReal.ofReal (K_unif * ‖x‖) * dualNormEnn (φ_j j) u :=
              setLIntegral_mono' measurableSet_Ioc hpt_u
          _ = ENNReal.ofReal (K_unif * ‖x‖) * ∫⁻ u in Set.Ioc 0 T₀, dualNormEnn (φ_j j) u :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (K_unif * ‖x‖) * ENNReal.ofReal (B * ‖R₀‖ * ‖φ_j j‖) := by
              gcongr
              exact hpos_dual_lint (φ_j j) (hφ_pos j) hT₀_pos
          _ ≤ ENNReal.ofReal (K_unif * ‖x‖) * ENNReal.ofReal (B * ‖R₀‖ * ‖φ‖) := by
              gcongr
              exact hφ_norm j
          _ = ENNReal.ofReal ((K_unif * B * ‖R₀‖) * ‖x‖ * ‖φ‖) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
      have hreal_ineq := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
      have hKb_le : (K_unif * B * ‖R₀‖) * ‖x‖ * ‖φ‖ ≤ T₀ * ((1 / 8) * ‖x‖ * ‖φ‖) := by
        dsimp only [T₀]
        have hxφ_nn : 0 ≤ ‖x‖ * ‖φ‖ := by positivity
        nlinarith
      exact le_of_mul_le_mul_left (hreal_ineq.trans hKb_le) hT₀_pos
    have happ_φ : φ (S₁.realOperator T₀ x) =
        ∑ j : Fin 4, Complex.I ^ (j : ℕ) * φ_j j (S₁.realOperator T₀ x) := by
      conv_lhs => rw [hφ_eq]
      simp
    rw [happ_φ]
    calc ‖∑ j : Fin 4, Complex.I ^ (j : ℕ) * φ_j j (S₁.realOperator T₀ x)‖
        ≤ ∑ j : Fin 4, ‖Complex.I ^ (j : ℕ) * φ_j j (S₁.realOperator T₀ x)‖ := norm_sum_le _ _
      _ = ∑ j : Fin 4, ‖φ_j j (S₁.realOperator T₀ x)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      _ ≤ ∑ _j : Fin 4, (1 / 8) * ‖x‖ * ‖φ‖ := Finset.sum_le_sum fun j _ ↦ hcomp_T₀ j
      _ = 1 / 2 * ‖x‖ * ‖φ‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          ring
  have hstab : S₁.IsUniformlyExponentiallyStable :=
    S₁.isUniformlyExponentiallyStable_of_exists_norm_lt_one
      ⟨⟨T₀, hT₀_pos.le⟩, Subtype.mk_lt_mk.mpr hT₀_pos, hS₁_half.trans_lt (by norm_num)⟩
  have hgb₁ : S₁.growthBound < 0 :=
    S₁.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mp hstab
  rw [S.growthBound_expShift ω] at hgb₁
  have hlt_ω : S.growthBound < (ω : EReal) :=
    ((EReal.sub_lt_iff (.inl (EReal.coe_ne_bot ω)) (.inl (EReal.coe_ne_top ω))).mp hgb₁).trans_eq
      (zero_add (ω : EReal))
  exact (hω_lt.trans hlt_ω).false

/-- **Theorem 3.3(ii) (Unified `IsJordanOrderedSpace` form, `ams-sec3.tex:150-152,237-256`)**:
if $S$ is a positive complex-linear $C_0$-semigroup with generator $A$ on a complete space $E$
satisfying `IsJordanOrderedSpace E` and $\sigma(A) \neq \emptyset$, then
$\mathrm{s}(A) \in \sigma(A)$. -/
theorem IsJordanOrderedSpace.spectralBound_mem_spectrum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [PartialOrder E]
    (hE : IsJordanOrderedSpace E)
    {S : StronglyContinuousSemigroup E} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    (hne : (LinearPMap.spectrum (S.complexGenerator hS)).Nonempty) :
    ((complexSpectralBound (S.complexGenerator hS)).toReal : ℂ) ∈
      LinearPMap.spectrum (S.complexGenerator hS) := by
  set A := S.complexGenerator hS
  have hs_ne_bot : complexSpectralBound A ≠ ⊥ := by
    rw [ne_eq, complexSpectralBound_eq_bot_iff]
    exact Set.nonempty_iff_ne_empty.mp hne
  have hs_lt_top : complexSpectralBound A < ⊤ :=
    (S.complexSpectralBound_complexGenerator_le_growthBound hS).trans_lt S.growthBound_lt_top
  set s₀ : ℝ := (complexSpectralBound A).toReal
  have hs₀_eq : (s₀ : EReal) = complexSpectralBound A := EReal.coe_toReal hs_lt_top.ne hs_ne_bot
  by_contra hs₀_not_spec
  have hs₀_res : (s₀ : ℂ) ∈ A.resolventSet := by
    rwa [LinearPMap.mem_spectrum_iff, not_not] at hs₀_not_spec
  have hex_μ (n : ℕ) : ∃ μ ∈ A.spectrum, s₀ - (2 * ((n : ℝ) + 1))⁻¹ < μ.re := by
    have hlt_s : ((s₀ - (2 * ((n : ℝ) + 1))⁻¹ : ℝ) : EReal) < complexSpectralBound A := by
      rw [← hs₀_eq, EReal.coe_lt_coe_iff]
      have hpos_inv : 0 < (2 * ((n : ℝ) + 1))⁻¹ := by positivity
      linarith
    rw [complexSpectralBound_def, lt_sSup_iff] at hlt_s
    obtain ⟨_, ⟨μ, hμ_mem, rfl⟩, hμ_gt⟩ := hlt_s
    exact ⟨μ, hμ_mem, EReal.coe_lt_coe_iff.mp hμ_gt⟩
  choose μ hμ_spec hμ_re using hex_μ
  let α : ℕ → ℝ := fun n ↦ s₀ + (2 * ((n : ℝ) + 1))⁻¹
  let lam : ℕ → ℂ := fun n ↦ (α n : ℂ) + (μ n).im * Complex.I
  have hlam_re (n : ℕ) : (lam n).re = α n := by simp [lam]
  have hα_gt (n : ℕ) : complexSpectralBound A < (α n : EReal) := by
    rw [← hs₀_eq, EReal.coe_lt_coe_iff]
    dsimp only [α]
    have hpos_inv : 0 < (2 * ((n : ℝ) + 1))⁻¹ := by positivity
    linarith
  have hlam_res (n : ℕ) : lam n ∈ A.resolventSet :=
    mem_resolventSet_of_complexSpectralBound_lt (by rw [hlam_re]; exact hα_gt n)
  have hlam_sub_le (n : ℕ) : ‖lam n - μ n‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    have hμ_le_s₀ : (μ n).re ≤ s₀ := by
      have hle_e := le_complexSpectralBound_of_mem_spectrum (hμ_spec n)
      rwa [← hs₀_eq, EReal.coe_le_coe_iff] at hle_e
    have hdiff_eq : lam n - μ n = ((α n - (μ n).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [lam]
    have htwo_inv : 2 * (2 * ((n : ℝ) + 1))⁻¹ = ((n : ℝ) + 1)⁻¹ := by
      have hne_n : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne_n]
    have hdiff_nn : 0 ≤ α n - (μ n).re := by
      dsimp only [α]
      have hpos_inv : 0 < (2 * ((n : ℝ) + 1))⁻¹ := by positivity
      linarith
    rw [hdiff_eq, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
    have hgt_n := hμ_re n
    dsimp only [α]
    linarith
  have hunb : ∀ C : ℝ, ∃ n : ℕ, C < ‖A.resolvent (lam n)‖ := by
    intro C
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
    refine ⟨n, ?_⟩
    have h1 := one_le_norm_sub_mul_norm_linearPMap_resolvent (hμ_spec n) (hlam_res n)
    have h2 : 1 ≤ ((n : ℝ) + 1)⁻¹ * ‖A.resolvent (lam n)‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (hlam_sub_le n) (norm_nonneg _))
    have hpos_n : 0 < (n : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2 hpos_n.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hpos_n.ne', one_mul] at hmul
    linarith [le_max_left C 0]
  obtain ⟨φ, x, hφ_pos, hφ_norm, hx_pos, hx_norm, hunb_pt⟩ :=
    hE.exists_nonneg_unbounded_of_norm_unbounded (fun n ↦ A.resolvent (lam n)) hunb
  have hpt_le_α (n : ℕ) : ‖φ (A.resolvent (lam n) x)‖ ≤ ‖A.resolvent (α n : ℂ)‖ := by
    have hineq := hE.resolvent_inequality hS hpos (lam := lam n)
      (by rw [hlam_re]; exact hα_gt n) hφ_pos hx_pos
    rw [hlam_re] at hineq
    have hre_le : ‖φ (A.resolvent (lam n) x)‖ ≤ (φ (A.resolvent (α n : ℂ) x)).re := by
      simpa using (Complex.le_def.mp hineq).1
    refine hre_le.trans ((Complex.re_le_norm _).trans ?_)
    calc ‖φ (A.resolvent (α n : ℂ) x)‖
        ≤ ‖φ‖ * (‖A.resolvent (α n : ℂ)‖ * ‖x‖) :=
          (φ.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((A.resolvent (α n : ℂ)).le_opNorm x) (norm_nonneg φ))
      _ ≤ 1 * (‖A.resolvent (α n : ℂ)‖ * 1) :=
          mul_le_mul hφ_norm (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _))
            (by positivity) zero_le_one
      _ = ‖A.resolvent (α n : ℂ)‖ := by ring
  have hcont_res : ContinuousAt A.resolvent (s₀ : ℂ) :=
    (TauCeti.LinearPMap.analyticAt_resolvent hs₀_res).continuousAt
  have hα_tend : Tendsto (fun n : ℕ ↦ (α n : ℂ)) atTop (𝓝 (s₀ : ℂ)) := by
    have hreal : Tendsto α atTop (𝓝 s₀) := by
      have hinv : Tendsto (fun n : ℕ ↦ (2 * ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
            (tendsto_const_nhds (x := (1 : ℝ))) |>.const_mul_atTop zero_lt_two)
      simpa only [α, add_zero] using (tendsto_const_nhds (x := s₀)).add hinv
    exact (Complex.continuous_ofReal.tendsto s₀).comp hreal
  have htend_norm : Tendsto (fun n : ℕ ↦ ‖A.resolvent (α n : ℂ)‖) atTop
      (𝓝 ‖A.resolvent (s₀ : ℂ)‖) := (hcont_res.tendsto.comp hα_tend).norm
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (htend_norm.eventually (gt_mem_nhds (lt_add_one ‖A.resolvent (s₀ : ℂ)‖)))
  set B_sup : ℝ :=
    max (‖A.resolvent (s₀ : ℂ)‖ + 1) (∑ k ∈ Finset.range N₀, ‖A.resolvent (α k : ℂ)‖)
  obtain ⟨n, hn⟩ := hunb_pt B_sup
  have hα_le_sup : ‖A.resolvent (α n : ℂ)‖ ≤ B_sup := by
    rcases le_or_gt N₀ n with hNn | hNn
    · exact (hN₀ n hNn).le.trans (le_max_left _ _)
    · exact (Finset.single_le_sum (f := fun k ↦ ‖A.resolvent (α k : ℂ)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hNn)).trans (le_max_right _ _)
  exact ((hpt_le_α n).trans hα_le_sup).not_gt hn

/-- **Theorem 3.3(ii) ($C^*$-algebra form, `ams-sec3.tex:150-152`)**: for a positive
complex-linear $C_0$-semigroup $S$ with generator $A$ on a (possibly non-unital) $C^*$-algebra
$\mathfrak{A}$, if $\sigma(A) \neq \emptyset$, then $\mathrm{s}(A) \in \sigma(A)$. -/
theorem theorem_3_3_spectralBound_mem_spectrum
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : StronglyContinuousSemigroup A} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    (hne : (LinearPMap.spectrum (S.complexGenerator hS)).Nonempty) :
    ((complexSpectralBound (S.complexGenerator hS)).toReal : ℂ) ∈
      LinearPMap.spectrum (S.complexGenerator hS) :=
  cstarIsJordanOrderedSpace.spectralBound_mem_spectrum hS hpos hne

/-- The domain of the complex generator `S.complexGenerator hS` of a complex-linear
$C_0$-semigroup is dense in $E$. -/
theorem dense_complexGenerator_domain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {S : StronglyContinuousSemigroup E} (hS : S.IsComplexLinear) :
    Dense ((S.complexGenerator hS).domain : Set E) := by
  rw [S.complexGenerator_domain hS]
  exact S.dense_complexDomain hS

/-- **Theorem 3.3(iii) (`ams-sec3.tex:154-156,258-292`)**: let $(T(t))_{t \ge 0}$ be a positive
complex-linear $C_0$-semigroup with generator $A$ on a nontrivial unital $C^*$-algebra
$\mathfrak{A}$. Then $\sigma(A) \neq \emptyset$, and there exists a state $\phi \in \mathfrak{A}^*$
(`StrongDual.toWeakDual φ ∈ TauCeti.stateSpace A`) in the domain of the Banach dual adjoint
$A' = \mathrm{unboundedDualAdjoint}\;A$ such that $A' \phi = \mathrm{s}(A) \phi$. -/
theorem theorem_3_3_unital_exists_state_adjoint_eigenvector
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    {S : StronglyContinuousSemigroup A} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S) :
    (LinearPMap.spectrum (S.complexGenerator hS)).Nonempty ∧
      ∃ φ : StrongDual ℂ A,
        StrongDual.toWeakDual φ ∈ TauCeti.stateSpace A ∧
        ∃ hdom : φ ∈
            (unboundedDualAdjoint (S.complexGenerator hS)
              (dense_complexGenerator_domain hS)).domain,
          unboundedDualAdjoint (S.complexGenerator hS) (dense_complexGenerator_domain hS)
              ⟨φ, hdom⟩ =
            ((complexSpectralBound (S.complexGenerator hS)).toReal : ℂ) • φ := by
  let dyad : ℕ → ℝ≥0 := fun n ↦ (2 ^ n : ℝ≥0)⁻¹
  have hdyad_pos_nn (n : ℕ) : (0 : ℝ≥0) < dyad n := by
    dsimp only [dyad]
    positivity
  have hdyad_pos (n : ℕ) : (0 : ℝ) < (dyad n : ℝ) := NNReal.coe_pos.mpr (hdyad_pos_nn n)
  have hdyad_double (n : ℕ) : dyad (n + 1) + dyad (n + 1) = dyad n := by
    ext
    change ((2 : ℝ) ^ (n + 1))⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹
    rw [pow_succ]
    field_simp
    ring
  let T_d : ℕ → A →L[ℂ] A := fun n ↦ S.complexLinearOperator hS (dyad n)
  let r_d : ℕ → ℝ := fun n ↦ (spectralRadius ℂ (T_d n)).toReal
  have hr_sq (n : ℕ) : r_d (n + 1) ^ 2 = r_d n := by
    rcases eq_or_ne S.growthBound ⊥ with hbot | hne_bot
    · have h0 : r_d n = 0 :=
        spectralRadius_complexLinearOperator_toReal_eq_zero_of_growthBound_eq_bot S hS hbot
          (hdyad_pos_nn n)
      have h1 : r_d (n + 1) = 0 :=
        spectralRadius_complexLinearOperator_toReal_eq_zero_of_growthBound_eq_bot S hS hbot
          (hdyad_pos_nn (n + 1))
      rw [h0, h1, zero_pow two_ne_zero]
    · set ω₀ : ℝ := S.growthBound.toReal
      have hω₀_eq : S.growthBound = (ω₀ : EReal) :=
        (EReal.coe_toReal S.growthBound_lt_top.ne hne_bot).symm
      have h0 : r_d n = Real.exp (ω₀ * (dyad n : ℝ)) :=
        spectralRadius_complexLinearOperator_toReal_eq_exp_of_growthBound_eq S hS hω₀_eq
          (hdyad_pos_nn n)
      have h1 : r_d (n + 1) = Real.exp (ω₀ * (dyad (n + 1) : ℝ)) :=
        spectralRadius_complexLinearOperator_toReal_eq_exp_of_growthBound_eq S hS hω₀_eq
          (hdyad_pos_nn (n + 1))
      rw [h0, h1, sq, ← Real.exp_add]
      congr 1
      have hd := congrArg (fun u : ℝ≥0 ↦ (u : ℝ)) (hdyad_double n)
      simp only [NNReal.coe_add] at hd
      rw [← mul_add, hd]
  let E_set : ℕ → Set (WeakDual ℂ A) := fun n ↦
    {w ∈ TauCeti.stateSpace A | ∀ x : A, w (T_d n x) = (r_d n : ℂ) * w x}
  have hE_nonempty (n : ℕ) : (E_set n).Nonempty := by
    obtain ⟨φ₀, -, -, hstate, heig⟩ :=
      theorem_2_2_exists_state_dualAdjoint_eq
        (hpos.isPositiveOperator_complexLinearOperator hS (dyad n))
    refine ⟨StrongDual.toWeakDual φ₀, hstate, fun x ↦ ?_⟩
    simpa [T_d, r_d] using DFunLike.congr_fun heig x
  have hE_closed (n : ℕ) : IsClosed (E_set n) := by
    have heq : E_set n = TauCeti.stateSpace A ∩
        ⋂ x : A, {w : WeakDual ℂ A | w (T_d n x) = (r_d n : ℂ) * w x} := by
      ext w
      simp [E_set]
    rw [heq]
    exact TauCeti.isClosed_stateSpace.inter
      (isClosed_iInter fun x ↦
        isClosed_eq (WeakDual.eval_continuous _)
          (continuous_const.mul (WeakDual.eval_continuous x)))
  have hE_compact0 : IsCompact (E_set 0) :=
    TauCeti.isCompact_stateSpace.of_isClosed_subset (hE_closed 0) fun _ hw ↦ hw.1
  have hE_anti (n : ℕ) : E_set (n + 1) ⊆ E_set n := by
    rintro w ⟨hw_st, hw_eig⟩
    refine ⟨hw_st, fun x ↦ ?_⟩
    have hcomp : T_d n x = T_d (n + 1) (T_d (n + 1) x) := by
      dsimp only [T_d]
      rw [← hdyad_double n, S.complexLinearOperator_add hS, ContinuousLinearMap.comp_apply]
    rw [hcomp, hw_eig (T_d (n + 1) x), hw_eig x, ← mul_assoc, ← sq, ← Complex.ofReal_pow, hr_sq n]
  obtain ⟨w₀, hw₀_inter⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E_set
      hE_anti hE_nonempty hE_compact0 hE_closed
  rw [Set.mem_iInter] at hw₀_inter
  let φ : StrongDual ℂ A := WeakDual.toStrongDual w₀
  have hw₀_state : StrongDual.toWeakDual φ ∈ TauCeti.stateSpace A := (hw₀_inter 0).1
  have hφ_one : φ 1 = 1 := TauCeti.map_one_of_mem_stateSpace hw₀_state
  have hdyad_eig (n : ℕ) (x : A) : φ (T_d n x) = (r_d n : ℂ) * φ x := (hw₀_inter n).2 x
  have hgb_ne_bot : S.growthBound ≠ ⊥ := by
    intro hbot
    have hr_zero (n : ℕ) : r_d n = 0 :=
      spectralRadius_complexLinearOperator_toReal_eq_zero_of_growthBound_eq_bot S hS hbot
        (hdyad_pos_nn n)
    have hzero_seq (n : ℕ) : φ (S.realOperator (dyad n : ℝ) 1) = 0 := by
      have h1 : S.realOperator (dyad n : ℝ) 1 = T_d n 1 := by
        simp [S.realOperator_coe, T_d, S.complexLinearOperator_apply]
      rw [h1, hdyad_eig n 1, hr_zero n, Complex.ofReal_zero, zero_mul]
    have hdyad_tend : Tendsto (fun n : ℕ ↦ (dyad n : ℝ)) atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0)
      simpa only [inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
    have hcont_orb : Tendsto (fun n : ℕ ↦ φ (S.realOperator (dyad n : ℝ) 1)) atTop (𝓝 (φ 1)) := by
      have h0 : S.realOperator 0 (1 : A) = 1 := by simp
      simpa only [Function.comp_def, h0] using (φ.continuous.tendsto _).comp
        (((S.continuous_realOperator_apply 1).tendsto 0).comp hdyad_tend)
    have h1_eq_0 : φ 1 = 0 :=
      tendsto_nhds_unique hcont_orb (by simpa only [hzero_seq] using tendsto_const_nhds)
    exact one_ne_zero (hφ_one.symm.trans h1_eq_0)
  have hs_eq_gb : complexSpectralBound (S.complexGenerator hS) = S.growthBound :=
    theorem_3_3_spectralBound_eq_growthBound hS hpos
  have hs_ne_bot : complexSpectralBound (S.complexGenerator hS) ≠ ⊥ := hs_eq_gb ▸ hgb_ne_bot
  have hspec_ne : (LinearPMap.spectrum (S.complexGenerator hS)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, ← complexSpectralBound_eq_bot_iff] at hemp
    exact hs_ne_bot hemp
  set s₀ : ℝ := (complexSpectralBound (S.complexGenerator hS)).toReal
  have hs₀_eq_gb : s₀ = S.growthBound.toReal := congrArg EReal.toReal hs_eq_gb
  have hgb_coe : S.growthBound = (S.growthBound.toReal : EReal) :=
    (EReal.coe_toReal S.growthBound_lt_top.ne hgb_ne_bot).symm
  have hrd_eq_exp (n : ℕ) : r_d n = Real.exp (s₀ * (dyad n : ℝ)) := by
    rw [hs₀_eq_gb]
    exact spectralRadius_complexLinearOperator_toReal_eq_exp_of_growthBound_eq S hS hgb_coe
      (hdyad_pos_nn n)
  have hgrid_eig (n k : ℕ) (x : A) :
      φ (S.realOperator ((k : ℝ) * (dyad n : ℝ)) x) =
        (Real.exp (s₀ * ((k : ℝ) * (dyad n : ℝ))) : ℂ) * φ x := by
    induction k generalizing x with
    | zero =>
      simp
    | succ k ih =>
      have hadd_nn : 0 ≤ (k : ℝ) * (dyad n : ℝ) := by positivity
      have hd_nn : 0 ≤ (dyad n : ℝ) := (hdyad_pos n).le
      have hsplit_t : ((k + 1 : ℕ) : ℝ) * (dyad n : ℝ) =
          (dyad n : ℝ) + (k : ℝ) * (dyad n : ℝ) := by
        push_cast
        ring
      rw [hsplit_t, S.realOperator_add_apply _ _ hd_nn hadd_nn]
      have hTd_eq : S.realOperator (dyad n : ℝ) (S.realOperator ((k : ℝ) * (dyad n : ℝ)) x) =
          T_d n (S.realOperator ((k : ℝ) * (dyad n : ℝ)) x) := by
        simp [S.realOperator_coe, T_d, S.complexLinearOperator_apply]
      rw [hTd_eq, hdyad_eig n, hrd_eq_exp n, ih x, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add]
      congr 3
      ring
  have horb_eig {t : ℝ} (ht : 0 ≤ t) (x : A) :
      φ (S.realOperator t x) = (Real.exp (s₀ * t) : ℂ) * φ x := by
    let q : ℕ → ℝ := fun n ↦ (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) * (dyad n : ℝ)
    have hq_tend : Tendsto q atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow_lim : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
        simpa only [inv_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds hε))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hfl_le : (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) ≤ t * (2 : ℝ) ^ n :=
        Nat.floor_le (by positivity)
      have hlt_fl : t * (2 : ℝ) ^ n < (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hd_eq : (dyad n : ℝ) = ((2 : ℝ) ^ n)⁻¹ := rfl
      have hq_le : q n ≤ t := by
        dsimp only [q]
        rw [hd_eq]
        calc (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) * ((2 : ℝ) ^ n)⁻¹
            ≤ (t * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n)⁻¹ :=
              mul_le_mul_of_nonneg_right hfl_le (by positivity)
          _ = t := mul_inv_cancel_right₀ (by positivity) t
      have ht_sub : t - q n ≤ ((2 : ℝ) ^ n)⁻¹ := by
        dsimp only [q]
        rw [hd_eq]
        have hmul := mul_lt_mul_of_pos_right hlt_fl (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹)
        rw [mul_inv_cancel_right₀ (by positivity), add_mul, one_mul] at hmul
        linarith
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hq_le), neg_sub]
      exact ht_sub.trans_lt (hN n hn)
    have ht1 : Tendsto (fun n : ℕ ↦ φ (S.realOperator (q n) x)) atTop
        (𝓝 (φ (S.realOperator t x))) :=
      (φ.continuous.tendsto _).comp (((S.continuous_realOperator_apply x).tendsto t).comp hq_tend)
    have ht2 : Tendsto (fun n : ℕ ↦ (Real.exp (s₀ * q n) : ℂ) * φ x) atTop
        (𝓝 ((Real.exp (s₀ * t) : ℂ) * φ x)) := by
      have hexp_c : Continuous fun u : ℝ ↦ (Real.exp (s₀ * u) : ℂ) * φ x := by fun_prop
      exact (hexp_c.tendsto t).comp hq_tend
    exact tendsto_nhds_unique ht1
      (ht2.congr fun n ↦ (hgrid_eig n (Nat.floor (t * (2 : ℝ) ^ n)) x).symm)
  have hpair_dom (x : (S.complexGenerator hS).domain) :
      φ (S.complexGenerator hS x) = ((s₀ : ℂ) • φ) (x : A) := by
    let y : A := x
    have hy_cdom : y ∈ (S.complexGenerator hS).domain := x.2
    have hx_dom : y ∈ S.domain := by
      rwa [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS] at hy_cdom
    have hgen_lim := S.generator_tendsto ⟨y, hx_dom⟩
    have hφ_lim1 : Tendsto
        (fun h : ℝ ↦ φ ((1 / h) • (S.realOperator h (x : A) - (x : A))))
        (𝓝[>] 0) (𝓝 (φ (S.complexGenerator hS x))) := by
      have heq_gen : S.generator ⟨y, by rwa [S.generator_domain]⟩ =
          S.complexGenerator hS x := (S.complexGenerator_apply hS x).symm
      rw [← heq_gen]
      exact (φ.continuous.tendsto _).comp hgen_lim
    have hderiv_exp : HasDerivAt (fun h : ℝ ↦ Real.exp (s₀ * h)) s₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul s₀).exp
    have hslope_real : Tendsto (fun h : ℝ ↦ (Real.exp (s₀ * h) - 1) / h) (𝓝[>] 0) (𝓝 s₀) := by
      have hsl := hderiv_exp.tendsto_slope_zero_right
      refine hsl.congr fun h ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hφ_lim2 : Tendsto
        (fun h : ℝ ↦ (((Real.exp (s₀ * h) - 1) / h : ℝ) : ℂ) * φ (x : A))
        (𝓝[>] 0) (𝓝 ((s₀ : ℂ) * φ (x : A))) :=
      ((Complex.continuous_ofReal.tendsto s₀).comp hslope_real).mul_const (φ (x : A))
    have hcongr_quot :
        (fun h : ℝ ↦ φ ((1 / h) • (S.realOperator h (x : A) - (x : A)))) =ᶠ[𝓝[>] 0]
          fun h : ℝ ↦ (((Real.exp (s₀ * h) - 1) / h : ℝ) : ℂ) * φ (x : A) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [φ.map_smul_of_tower, map_sub, horb_eig (Set.mem_Ioi.mp hh).le (x : A),
        Complex.real_smul]
      push_cast
      ring
    exact tendsto_nhds_unique hφ_lim1 (hφ_lim2.congr' hcongr_quot.symm)
  have hdom_φ :
      φ ∈ (unboundedDualAdjoint (S.complexGenerator hS)
        (dense_complexGenerator_domain hS)).domain :=
    (mem_unboundedDualAdjoint_domain_iff _ _ φ).mpr ⟨(s₀ : ℂ) • φ, hpair_dom⟩
  refine ⟨hspec_ne, φ, hw₀_state, hdom_φ, ?_⟩
  exact unboundedDualAdjoint_apply_eq (dense_complexGenerator_domain hS) ⟨φ, hdom_φ⟩ hpair_dom

/-- **Theorem 3.3 (Combined statement, `ams-sec3.tex:141-158`)**: bundles parts (i), (ii), and
(iii) for a positive complex-linear $C_0$-semigroup on a $C^*$-algebra. -/
theorem theorem_3_3
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    {S : StronglyContinuousSemigroup A} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S) :
    complexSpectralBound (S.complexGenerator hS) = S.growthBound ∧
      (LinearPMap.spectrum (S.complexGenerator hS)).Nonempty ∧
      ((complexSpectralBound (S.complexGenerator hS)).toReal : ℂ) ∈
        LinearPMap.spectrum (S.complexGenerator hS) ∧
      ∃ φ : StrongDual ℂ A,
        StrongDual.toWeakDual φ ∈ TauCeti.stateSpace A ∧
        ∃ hdom : φ ∈
            (unboundedDualAdjoint (S.complexGenerator hS)
              (dense_complexGenerator_domain hS)).domain,
          unboundedDualAdjoint (S.complexGenerator hS) (dense_complexGenerator_domain hS)
              ⟨φ, hdom⟩ =
            ((complexSpectralBound (S.complexGenerator hS)).toReal : ℂ) • φ := by
  obtain ⟨hne, hex⟩ := theorem_3_3_unital_exists_state_adjoint_eigenvector hS hpos
  exact ⟨theorem_3_3_spectralBound_eq_growthBound hS hpos, hne,
    theorem_3_3_spectralBound_mem_spectrum hS hpos hne, hex⟩

end Theorem33

end Papers.arxiv_2601_05025
