module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Jiamin He, "Well-posedness and
   Stability of Thermoelastic Suspension Bridges with Cattaneo Heat Conduction: The Role of
   Viscoelastic Memory", arXiv:2606.12786, https://arxiv.org/abs/2606.12786. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.ApproxPointSpectrum
public import Papers.arxiv_2606_12786.MemorylessWellPosedness

/-!
# Compact Resolvent and Imaginary-Axis Regularity of $\mathcal{A}_1$

This module establishes the spectral foundation for the memoryless ($\delta = 0$) thermoelastic
suspension bridge operator $\mathcal{A}_1$ on $\mathcal{H}_1$ (`arXiv:2606.12786`, Section 2.2):

1. **Compact resolvent (`hasCompactResolvent_memorylessOp`)**: factors the resolvent
   $\mathcal{A}_1^{-1}$ through the eightfold Rellich--Kondrachov embedding
   $(H^1(0, L))^8 \hookrightarrow (L^2(0, L))^8$ using the quantitative graph-norm bounds on the
   eight domain extractors and a continuous linear phase-space reconstruction map.
2. **Imaginary-axis resolvent set (`imag_mem_resolventSet_memorylessOp`)**: proves
   $i\mathbb{R} \subset \rho(\mathcal{A}_1)$ by combining compact-resolvent pure point spectrum,
   energy dissipation, and the homogeneous imaginary-axis resolvent system.

## Main declarations

- `hasCompactResolvent_memorylessOp`, `imag_mem_resolventSet_memorylessOp`

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  - `Lemma 2.8` (L491–503): `hasCompactResolvent_memorylessOp`,
    `imag_mem_resolventSet_memorylessOp`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad MemorylessPhaseSpace

/-! ### 1. Compact Resolvent of $\mathcal{A}_1$ -/

section CompactResolvent

local instance instIsFiniteMeasureIooSpec (L : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) :=
  ⟨by simp⟩

local instance instIsFiniteMeasureIntervalOpenSpec (L : ℝ) :
    IsFiniteMeasure (volume.restrict (intervalOpen (0 : ℝ) L : Set ℝ)) :=
  ⟨by simp⟩

private lemma spec_h1ZeroGrad_deriv_mem_zeroMean {L : ℝ} (u : H1ZeroGrad L) :
    u.deriv ∈ zeroMeanL2Submodule 0 L := by
  rw [H1ZeroGrad.deriv_def]
  exact W12Complex.deriv_mem_zeroMeanL2Submodule_of_mem_w12ZeroSubmodule u.toW12.2

private def constOneL2 (p : BridgeParameters) : L2Interval p.L :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℂ)

private lemma inner_constOneL2 (p : BridgeParameters) (f : L2Interval p.L) :
    ⟪constOneL2 p, f⟫_ℂ = ∫ x in Ioo 0 p.L, f x := by
  simpa only [constOneL2, Measure.restrict_univ] using
    L2.inner_indicatorConstLp_one (𝕜 := ℂ) MeasurableSet.univ (measure_ne_top _ _) f

private lemma inner_constOneL2_self (p : BridgeParameters) :
    ⟪constOneL2 p, constOneL2 p⟫_ℂ = (p.L : ℂ) := by
  rw [inner_constOneL2]
  have hae : (fun x ↦ constOneL2 p x) =ᵐ[volume.restrict (Ioo 0 p.L)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [indicatorConstLp_coeFn (μ := volume.restrict (Ioo 0 p.L)) (p := 2)
      (hs := MeasurableSet.univ) (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with x hx
    simpa [constOneL2] using hx
  rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioo_of_le p.hL.le, sub_zero,
    Complex.real_smul, mul_one]

private lemma inner_constOneL2_const (p : BridgeParameters) (c : ℂ) :
    ⟪constOneL2 p, Lp.const 2 (volume.restrict (Ioo 0 p.L)) c⟫_ℂ = (p.L : ℂ) * c := by
  rw [inner_constOneL2, integral_congr_ae (Lp.coeFn_const 2 (volume.restrict (Ioo 0 p.L)) c)]
  simp only [Function.const_apply]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le p.hL.le, sub_zero, Complex.real_smul]

private def rawZeroMeanProj (p : BridgeParameters) : L2Interval p.L →L[ℂ] L2Interval p.L :=
  ContinuousLinearMap.id ℂ (L2Interval p.L) -
    ((p.L⁻¹ : ℂ) • (innerSL ℂ (constOneL2 p))).smulRight (constOneL2 p)

private lemma rawZeroMeanProj_apply (p : BridgeParameters) (f : L2Interval p.L) :
    rawZeroMeanProj p f = f - ((p.L⁻¹ : ℂ) * ⟪constOneL2 p, f⟫_ℂ) • constOneL2 p := by
  rfl

private lemma rawZeroMeanProj_mem (p : BridgeParameters) (f : L2Interval p.L) :
    rawZeroMeanProj p f ∈ zeroMeanL2Submodule 0 p.L := by
  rw [mem_zeroMeanL2Submodule_iff, ← inner_constOneL2, rawZeroMeanProj_apply, inner_sub_right,
    inner_smul_right, inner_constOneL2_self]
  have hLC : (p.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hL.ne'
  calc ⟪constOneL2 p, f⟫_ℂ - (p.L⁻¹ : ℂ) * ⟪constOneL2 p, f⟫_ℂ * (p.L : ℂ)
      = ⟪constOneL2 p, f⟫_ℂ - ((p.L⁻¹ : ℂ) * (p.L : ℂ)) * ⟪constOneL2 p, f⟫_ℂ := by ring
    _ = 0 := by rw [inv_mul_cancel₀ hLC, one_mul, sub_self]

private def l2ZeroMeanProj (p : BridgeParameters) :
    L2Interval p.L →L[ℂ] zeroMeanL2Submodule 0 p.L :=
  (rawZeroMeanProj p).codRestrict (zeroMeanL2Submodule 0 p.L) (rawZeroMeanProj_mem p)

private lemma l2ZeroMeanProj_coe (p : BridgeParameters) (f : L2Interval p.L) :
    (l2ZeroMeanProj p f : L2Interval p.L) = rawZeroMeanProj p f := by rfl

private lemma l2ZeroMeanProj_eq_self (p : BridgeParameters) {f : L2Interval p.L}
    (hf : f ∈ zeroMeanL2Submodule 0 p.L) : (l2ZeroMeanProj p f : L2Interval p.L) = f := by
  rw [l2ZeroMeanProj_coe, rawZeroMeanProj_apply, inner_constOneL2,
    (mem_zeroMeanL2Submodule_iff f).mp hf, mul_zero, zero_smul, sub_zero]

private def l2ToH1ZeroMeanGradRaw (p : BridgeParameters) (w : L2Interval p.L) :
    H1ZeroMeanGrad p.L :=
  let prim := W12Complex.primitive 0 p.L w
  let c : ℂ := (p.L⁻¹ : ℂ) * ∫ x in Ioo 0 p.L, W12Complex.value prim x
  ⟨⟨prim - W12Complex.const c, by
    rw [mem_zeroMeanW12Submodule_iff, ← inner_constOneL2]
    have hval : W12Complex.value (prim - W12Complex.const c) =
        W12Complex.value prim - Lp.const 2 (volume.restrict (Ioo 0 p.L)) c := by
      rw [← W12Complex.valueL_apply, map_sub, W12Complex.valueL_apply, W12Complex.valueL_apply,
        W12Complex.value_const]
      rfl
    rw [hval, inner_sub_right, inner_constOneL2, inner_constOneL2_const]
    have hLC : (p.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hL.ne'
    dsimp only [c]
    rw [← mul_assoc, mul_inv_cancel₀ hLC, one_mul, sub_self]⟩⟩

private lemma l2ToH1ZeroMeanGradRaw_deriv (p : BridgeParameters) (w : L2Interval p.L) :
    (l2ToH1ZeroMeanGradRaw p w).deriv = w := by
  rw [H1ZeroMeanGrad.deriv_def]
  change W12Complex.deriv (W12Complex.primitive 0 p.L w - W12Complex.const _) = w
  rw [W12Complex.deriv_sub, W12Complex.deriv_primitive, W12Complex.deriv_const, sub_zero]

private def l2ToH1ZeroMeanGrad (p : BridgeParameters) [Fact (0 < p.L)] :
    L2Interval p.L →L[ℂ] H1ZeroMeanGrad p.L :=
  LinearMap.mkContinuous
    { toFun := l2ToH1ZeroMeanGradRaw p
      map_add' := fun w₁ w₂ ↦ H1ZeroMeanGrad.deriv_injective p.hL (by
        rw [H1ZeroMeanGrad.deriv_add, l2ToH1ZeroMeanGradRaw_deriv, l2ToH1ZeroMeanGradRaw_deriv,
          l2ToH1ZeroMeanGradRaw_deriv])
      map_smul' := fun c w ↦ H1ZeroMeanGrad.deriv_injective p.hL (by
        rw [RingHom.id_apply, H1ZeroMeanGrad.deriv_smul, l2ToH1ZeroMeanGradRaw_deriv,
          l2ToH1ZeroMeanGradRaw_deriv]) }
    1 (fun w ↦ by
      change ‖l2ToH1ZeroMeanGradRaw p w‖ ≤ 1 * ‖w‖
      rw [H1ZeroMeanGrad.norm_eq_norm_deriv, l2ToH1ZeroMeanGradRaw_deriv, one_mul])

private lemma l2ToH1ZeroMeanGrad_deriv (p : BridgeParameters) [Fact (0 < p.L)]
    (w : L2Interval p.L) : (l2ToH1ZeroMeanGrad p w).deriv = w :=
  l2ToH1ZeroMeanGradRaw_deriv p w

private lemma l2ToH1ZeroMeanGrad_of_deriv (p : BridgeParameters) [Fact (0 < p.L)]
    (u : H1ZeroMeanGrad p.L) : l2ToH1ZeroMeanGrad p u.deriv = u :=
  H1ZeroMeanGrad.deriv_injective p.hL (l2ToH1ZeroMeanGrad_deriv p u.deriv)

private def l2ToH1ZeroGradRaw (p : BridgeParameters) (w : L2Interval p.L) : H1ZeroGrad p.L :=
  ⟨⟨W12Complex.primitive 0 p.L (l2ZeroMeanProj p w : L2Interval p.L),
    W12Complex.primitive_mem_w12ZeroSubmodule p.hL (l2ZeroMeanProj p w).2⟩⟩

private lemma l2ToH1ZeroGradRaw_deriv (p : BridgeParameters) (w : L2Interval p.L) :
    (l2ToH1ZeroGradRaw p w).deriv = (l2ZeroMeanProj p w : L2Interval p.L) := by
  rw [H1ZeroGrad.deriv_def]
  exact W12Complex.deriv_primitive 0 p.L _

private def l2ToH1ZeroGrad (p : BridgeParameters) [Fact (0 < p.L)] :
    L2Interval p.L →L[ℂ] H1ZeroGrad p.L :=
  LinearMap.mkContinuous
    { toFun := l2ToH1ZeroGradRaw p
      map_add' := fun w₁ w₂ ↦ H1ZeroGrad.deriv_injective p.hL (by
        rw [H1ZeroGrad.deriv_add, l2ToH1ZeroGradRaw_deriv, l2ToH1ZeroGradRaw_deriv,
          l2ToH1ZeroGradRaw_deriv, map_add, Submodule.coe_add])
      map_smul' := fun c w ↦ H1ZeroGrad.deriv_injective p.hL (by
        rw [RingHom.id_apply, H1ZeroGrad.deriv_smul, l2ToH1ZeroGradRaw_deriv,
          l2ToH1ZeroGradRaw_deriv, map_smul, SetLike.val_smul]) }
    ‖l2ZeroMeanProj p‖ (fun w ↦ by
      change ‖l2ToH1ZeroGradRaw p w‖ ≤ ‖l2ZeroMeanProj p‖ * ‖w‖
      rw [H1ZeroGrad.norm_eq_norm_deriv, l2ToH1ZeroGradRaw_deriv]
      exact (l2ZeroMeanProj p).le_opNorm w)

private lemma l2ToH1ZeroGrad_deriv (p : BridgeParameters) [Fact (0 < p.L)]
    (w : L2Interval p.L) : (l2ToH1ZeroGrad p w).deriv = (l2ZeroMeanProj p w : L2Interval p.L) :=
  l2ToH1ZeroGradRaw_deriv p w

private lemma l2ToH1ZeroGrad_of_deriv (p : BridgeParameters) [Fact (0 < p.L)]
    (ψ : H1ZeroGrad p.L) : l2ToH1ZeroGrad p ψ.deriv = ψ :=
  H1ZeroGrad.deriv_injective p.hL (by
    rw [l2ToH1ZeroGrad_deriv]
    exact l2ZeroMeanProj_eq_self p (spec_h1ZeroGrad_deriv_mem_zeroMean ψ))

private def reconstructPhase (p : BridgeParameters) [Fact (0 < p.L)] :
    (Fin 8 → L2Interval p.L) →L[ℂ] MemorylessPhaseSpace p :=
  let P := ‖l2ZeroMeanProj p‖
  let CK : ℝ := p.ρ * P ^ 2 + (p.α + 2 * p.β * p.L ^ 2) + p.ρ₁ * P ^ 2 +
    p.ρ₂ + (p.b + 2 * p.κ * p.L ^ 2) * P ^ 2 + (2 * p.κ + 2 * p.β * p.L ^ 2) + p.ρ₃ + p.τ
  have hCK_nn : 0 ≤ CK := by
    have := p.hρ; have := p.hα; have := p.hβ; have := p.hρ₁; have := p.hρ₂
    have := p.hb; have := p.hκ; have := p.hρ₃; have := p.hτ; have := p.hL
    positivity
  LinearMap.mkContinuous
    { toFun := fun g ↦
        { u := l2ToH1ZeroMeanGrad p (g 0)
          v := l2ZeroMeanProj p (g 1)
          φ := l2ToH1ZeroMeanGrad p (g 2)
          Φ := l2ZeroMeanProj p (g 3)
          ψ := l2ToH1ZeroGrad p (g 4)
          Ψ := g 5
          θ := g 6
          q := g 7 }
      map_add' := fun g₁ g₂ ↦ by
        apply MemorylessPhaseSpace.ext <;> simp [map_add]
      map_smul' := fun c g ↦ by
        apply MemorylessPhaseSpace.ext <;> simp [map_smul] }
    (Real.sqrt CK) (fun g ↦ by
      let y : MemorylessPhaseSpace p :=
        { u := l2ToH1ZeroMeanGrad p (g 0)
          v := l2ZeroMeanProj p (g 1)
          φ := l2ToH1ZeroMeanGrad p (g 2)
          Φ := l2ZeroMeanProj p (g 3)
          ψ := l2ToH1ZeroGrad p (g 4)
          Ψ := g 5
          θ := g 6
          q := g 7 }
      have h0 : ‖y.u.deriv‖ ≤ ‖g‖ := by
        change ‖(l2ToH1ZeroMeanGrad p (g 0)).deriv‖ ≤ ‖g‖
        rw [l2ToH1ZeroMeanGrad_deriv]; exact norm_le_pi_norm g 0
      have h1 : ‖(y.v : L2Interval p.L)‖ ≤ P * ‖g‖ :=
        ((l2ZeroMeanProj p).le_opNorm (g 1)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm g 1) (norm_nonneg _))
      have h2 : ‖y.φ.deriv‖ ≤ ‖g‖ := by
        change ‖(l2ToH1ZeroMeanGrad p (g 2)).deriv‖ ≤ ‖g‖
        rw [l2ToH1ZeroMeanGrad_deriv]; exact norm_le_pi_norm g 2
      have h3 : ‖(y.Φ : L2Interval p.L)‖ ≤ P * ‖g‖ :=
        ((l2ZeroMeanProj p).le_opNorm (g 3)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm g 3) (norm_nonneg _))
      have h4 : ‖y.ψ.deriv‖ ≤ P * ‖g‖ := by
        change ‖(l2ToH1ZeroGrad p (g 4)).deriv‖ ≤ P * ‖g‖
        rw [l2ToH1ZeroGrad_deriv]
        exact ((l2ZeroMeanProj p).le_opNorm (g 4)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm g 4) (norm_nonneg _))
      have h5 : ‖y.Ψ‖ ≤ ‖g‖ := norm_le_pi_norm g 5
      have h6 : ‖y.θ‖ ≤ ‖g‖ := norm_le_pi_norm g 6
      have h7 : ‖y.q‖ ≤ ‖g‖ := norm_le_pi_norm g 7
      have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt CK * ‖g‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hCK_nn]
        have hc := MemorylessPhaseSpace.norm_sq_le_components y
        have hαβ : 0 ≤ p.α + 2 * p.β * p.L ^ 2 := by have := p.hα; have := p.hβ; positivity
        have hbκ : 0 ≤ p.b + 2 * p.κ * p.L ^ 2 := by have := p.hb; have := p.hκ; positivity
        have hκβ : 0 ≤ 2 * p.κ + 2 * p.β * p.L ^ 2 := by have := p.hκ; have := p.hβ; positivity
        have m0 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h0 2) hαβ
        have m1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) p.hρ.le
        have m2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hκβ
        have m3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) p.hρ₁.le
        have m4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h4 2) hbκ
        have m5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h5 2) p.hρ₂.le
        have m6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h6 2) p.hρ₃.le
        have m7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h7 2) p.hτ.le
        simp only [mul_pow] at m1 m3 m4
        have hCK_exp : CK * ‖g‖ ^ 2 =
            p.ρ * (P ^ 2 * ‖g‖ ^ 2) + (p.α + 2 * p.β * p.L ^ 2) * ‖g‖ ^ 2 +
            p.ρ₁ * (P ^ 2 * ‖g‖ ^ 2) + p.ρ₂ * ‖g‖ ^ 2 +
            (p.b + 2 * p.κ * p.L ^ 2) * (P ^ 2 * ‖g‖ ^ 2) +
            (2 * p.κ + 2 * p.β * p.L ^ 2) * ‖g‖ ^ 2 + p.ρ₃ * ‖g‖ ^ 2 + p.τ * ‖g‖ ^ 2 := by
          dsimp only [CK]; ring
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (Real.sqrt_nonneg CK) (norm_nonneg g)) hsq)

private def singleFin8 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (i : Fin 8) :
    E →L[ℂ] (Fin 8 → E) :=
  LinearMap.mkContinuous
    { toFun := Pi.single (M := fun _ : Fin 8 ↦ E) i
      map_add' := fun x y ↦ Pi.single_add (f := fun _ : Fin 8 ↦ E) i x y
      map_smul' := fun c x ↦ by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [Pi.single_eq_of_ne h] }
    1 (fun x ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro j
      change ‖Pi.single (M := fun _ : Fin 8 ↦ E) i x j‖ ≤ ‖x‖
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h])

private def valuePi8 (p : BridgeParameters) :
    (Fin 8 → H1Interval p.L) →L[ℂ] (Fin 8 → L2Interval p.L) :=
  ∑ i : Fin 8, (singleFin8 (L2Interval p.L) i).comp
    ((W12Complex.valueL (mu := volume) (Omega := intervalOpen 0 p.L)).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 8 ↦ H1Interval p.L) i))

private lemma valuePi8_apply (p : BridgeParameters) (x : Fin 8 → H1Interval p.L) (i : Fin 8) :
    valuePi8 p x i = W12Complex.value (x i) := by
  dsimp only [valuePi8]
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
  have hterm : ∀ j : Fin 8,
      ((singleFin8 (L2Interval p.L) j).comp
        ((W12Complex.valueL (mu := volume) (Omega := intervalOpen 0 p.L)).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 8 ↦ H1Interval p.L) j))) x i =
        if i = j then W12Complex.value (x j) else 0 := fun j ↦ by
    change Pi.single (M := fun _ : Fin 8 ↦ L2Interval p.L) j (W12Complex.value (x j)) i = _
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

private lemma isCompactOperator_valuePi8 (p : BridgeParameters) :
    IsCompactOperator (valuePi8 p) := by
  have hsingle : ∀ i : Fin 8, IsCompactOperator ((singleFin8 (L2Interval p.L) i).comp
      ((W12Complex.valueL (mu := volume) (Omega := intervalOpen 0 p.L)).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 8 ↦ H1Interval p.L) i))) :=
    fun i ↦ (((W12Complex.isCompactOperator_valueL_intervalOpen p.hL).comp_clm
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 8 ↦ H1Interval p.L) i)).clm_comp
        (singleFin8 (L2Interval p.L) i))
  have hfin : ∀ s : Finset (Fin 8), IsCompactOperator
      (∑ i ∈ s, (singleFin8 (L2Interval p.L) i).comp
        ((W12Complex.valueL (mu := volume) (Omega := intervalOpen 0 p.L)).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 8 ↦ H1Interval p.L) i))) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simpa only [Finset.sum_empty] using
        (isCompactOperator_zero (M₁ := Fin 8 → H1Interval p.L) (M₂ := Fin 8 → L2Interval p.L))
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact (hsingle a).add ih
  exact hfin Finset.univ

private def liftDomain (p : BridgeParameters) :
    (memorylessOp p).domain →ₗ[ℂ] (Fin 8 → H1Interval p.L) where
  toFun U :=
    ![(domUxH1 U).toW12.1, (domVH1 U).toW12.1, (domφxH1 U).toW12.1, (domΦH1 U).toW12.1,
      domψxW12 U, (domΨH1 U).toW12.1, (domθH1 U).toW12.1, domQW12 U]
  map_add' U V := by
    funext i
    fin_cases i <;> simp [map_add]
  map_smul' c U := by
    funext i
    fin_cases i <;> simp [map_smul]

private lemma reconstructPhase_valuePi8_liftDomain (p : BridgeParameters) [Fact (0 < p.L)]
    (U : (memorylessOp p).domain) :
    reconstructPhase p (valuePi8 p (liftDomain p U)) = (U : MemorylessPhaseSpace p) := by
  apply MemorylessPhaseSpace.ext
  · change l2ToH1ZeroMeanGrad p (valuePi8 p (liftDomain p U) 0) = _
    rw [valuePi8_apply]
    change l2ToH1ZeroMeanGrad p (W12Complex.value (domUxH1 U).toW12.1) = _
    rw [← H1ZeroGrad.val_def, domUxH1_val, l2ToH1ZeroMeanGrad_of_deriv]
  · apply Subtype.ext
    change (l2ZeroMeanProj p (valuePi8 p (liftDomain p U) 1) : L2Interval p.L) = _
    rw [valuePi8_apply]
    change (l2ZeroMeanProj p (W12Complex.value (domVH1 U).toW12.1) : L2Interval p.L) = _
    rw [← H1ZeroMeanGrad.val_def, domVH1_val,
      l2ZeroMeanProj_eq_self p (U : MemorylessPhaseSpace p).v.2]
  · change l2ToH1ZeroMeanGrad p (valuePi8 p (liftDomain p U) 2) = _
    rw [valuePi8_apply]
    change l2ToH1ZeroMeanGrad p (W12Complex.value (domφxH1 U).toW12.1) = _
    rw [← H1ZeroGrad.val_def, domφxH1_val, l2ToH1ZeroMeanGrad_of_deriv]
  · apply Subtype.ext
    change (l2ZeroMeanProj p (valuePi8 p (liftDomain p U) 3) : L2Interval p.L) = _
    rw [valuePi8_apply]
    change (l2ZeroMeanProj p (W12Complex.value (domΦH1 U).toW12.1) : L2Interval p.L) = _
    rw [← H1ZeroMeanGrad.val_def, domΦH1_val,
      l2ZeroMeanProj_eq_self p (U : MemorylessPhaseSpace p).Φ.2]
  · change l2ToH1ZeroGrad p (valuePi8 p (liftDomain p U) 4) = _
    rw [valuePi8_apply]
    change l2ToH1ZeroGrad p (W12Complex.value (domψxW12 U)) = _
    rw [domψxW12_value, l2ToH1ZeroGrad_of_deriv]
  · change valuePi8 p (liftDomain p U) 5 = _
    rw [valuePi8_apply]
    change W12Complex.value (domΨH1 U).toW12.1 = _
    rw [← H1ZeroGrad.val_def, domΨH1_val]
  · change valuePi8 p (liftDomain p U) 6 = _
    rw [valuePi8_apply]
    change W12Complex.value (domθH1 U).toW12.1 = _
    rw [← H1ZeroGrad.val_def, domθH1_val]
  · change valuePi8 p (liftDomain p U) 7 = _
    rw [valuePi8_apply]
    exact domQW12_value U

private lemma w12_norm_le_value_add_deriv {L : ℝ} (w : H1Interval L) :
    ‖w‖ ≤ ‖W12Complex.value w‖ + ‖W12Complex.deriv w‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
    rw [W12Complex.norm_sq_eq_value_add_deriv]
    nlinarith [norm_nonneg (W12Complex.value w), norm_nonneg (W12Complex.deriv w)])

private lemma norm_inv_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} (hr : 0 < r) (x : E) : ‖(r⁻¹ : ℂ) • x‖ = r⁻¹ * ‖x‖ := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]

private lemma norm_smul_real_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} (hr : 0 ≤ r) (x : E) : ‖(r : ℂ) • x‖ = r * ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma exists_liftDomain_bound (p : BridgeParameters) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : (memorylessOp p).domain,
      ‖liftDomain p U‖ ≤ C * (‖(U : MemorylessPhaseSpace p)‖ + ‖memorylessOp p U‖) := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  let C1 : ℝ := (p.L + 1) * (Real.sqrt p.α)⁻¹
  let C3 : ℝ := (p.L + 1) * Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b)
  let C5 : ℝ := (p.L + 1) * (Real.sqrt p.b)⁻¹
  let Cθd : ℝ := (p.σ + p.τ) * (Real.sqrt p.τ)⁻¹
  let C6 : ℝ := (p.L + 1) * Cθd
  let C0 : ℝ := (p.L + 1) * (p.α⁻¹ * (p.ρ * (Real.sqrt p.ρ)⁻¹ +
    p.β * (Real.sqrt p.β)⁻¹ + p.γ * (Real.sqrt p.ρ)⁻¹))
  let C2 : ℝ := (p.L + 1) * (p.κ⁻¹ * (p.ρ₁ * (Real.sqrt p.ρ₁)⁻¹ +
    p.β * (Real.sqrt p.β)⁻¹ + |p.m| * Cθd) + (Real.sqrt p.b)⁻¹)
  let C4 : ℝ := (Real.sqrt p.b)⁻¹ + p.b⁻¹ * (p.ρ₂ * (Real.sqrt p.ρ₂)⁻¹ +
    p.κ * (Real.sqrt p.κ)⁻¹ + |p.m| * (Real.sqrt p.ρ₃)⁻¹)
  let C7 : ℝ := (Real.sqrt p.τ)⁻¹ + p.ρ₃ * (Real.sqrt p.ρ₃)⁻¹ + |p.m| * (Real.sqrt p.κ)⁻¹
  let C : ℝ := C0 + C1 + C2 + C3 + C4 + C5 + C6 + C7
  have hC0 : 0 ≤ C0 := by
    have := p.hL; have := p.hα; have := p.hρ; have := p.hβ; have := p.hγ; positivity
  have hC1 : 0 ≤ C1 := by have := p.hL; have := p.hα; positivity
  have hCθd : 0 ≤ Cθd := by have := p.hσ; have := p.hτ; positivity
  have hC2 : 0 ≤ C2 := by
    have := p.hL; have := p.hκ; have := p.hρ₁; have := p.hβ; have := p.hb; positivity
  have hC3 : 0 ≤ C3 := by have := p.hL; positivity
  have hC4 : 0 ≤ C4 := by
    have := p.hb; have := p.hρ₂; have := p.hκ; have := p.hρ₃; positivity
  have hC5 : 0 ≤ C5 := by have := p.hL; have := p.hb; positivity
  have hC6 : 0 ≤ C6 := by have := p.hL; positivity
  have hC7 : 0 ≤ C7 := by have := p.hτ; have := p.hρ₃; have := p.hκ; positivity
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun U ↦ ?_⟩
  set Uv : MemorylessPhaseSpace p := (U : MemorylessPhaseSpace p)
  set F : MemorylessPhaseSpace p := memorylessOp p U
  set N : ℝ := ‖Uv‖ + ‖F‖
  have hN_nn : 0 ≤ N := add_nonneg (norm_nonneg Uv) (norm_nonneg F)
  have hUv_le : ‖Uv‖ ≤ N := le_add_of_nonneg_right (norm_nonneg F)
  have hF_le : ‖F‖ ≤ N := le_add_of_nonneg_left (norm_nonneg Uv)
  have h1 : ‖(domVH1 U).toW12.1‖ ≤ C1 * N := by
    have hEq : domVH1 U = F.u := (memorylessOp_u U).symm
    calc ‖(domVH1 U).toW12.1‖ = ‖(F.u).toW12‖ := by rw [hEq]; rfl
      _ ≤ (p.L + 1) * ‖F.u‖ := H1ZeroMeanGrad.norm_w12_le F.u
      _ = (p.L + 1) * ‖F.u.deriv‖ := by rw [H1ZeroMeanGrad.norm_eq_norm_deriv]
      _ ≤ (p.L + 1) * ((Real.sqrt p.α)⁻¹ * ‖F‖) :=
          mul_le_mul_of_nonneg_left (MemorylessPhaseSpace.norm_u_deriv_le F) (by linarith [p.hL])
      _ ≤ (p.L + 1) * ((Real.sqrt p.α)⁻¹ * N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF_le (by positivity))
            (by linarith [p.hL])
      _ = C1 * N := by dsimp only [C1]; ring
  have h3 : ‖(domΦH1 U).toW12.1‖ ≤ C3 * N := by
    have hEq : domΦH1 U = F.φ := (memorylessOp_φ U).symm
    calc ‖(domΦH1 U).toW12.1‖ = ‖(F.φ).toW12‖ := by rw [hEq]; rfl
      _ ≤ (p.L + 1) * ‖F.φ‖ := H1ZeroMeanGrad.norm_w12_le F.φ
      _ = (p.L + 1) * ‖F.φ.deriv‖ := by rw [H1ZeroMeanGrad.norm_eq_norm_deriv]
      _ ≤ (p.L + 1) * (Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b) * ‖F‖) :=
          mul_le_mul_of_nonneg_left (MemorylessPhaseSpace.norm_φ_deriv_le F) (by linarith [p.hL])
      _ ≤ (p.L + 1) * (Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / p.b) * N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF_le (Real.sqrt_nonneg _))
            (by linarith [p.hL])
      _ = C3 * N := by dsimp only [C3]; ring
  have h5 : ‖(domΨH1 U).toW12.1‖ ≤ C5 * N := by
    have hEq : domΨH1 U = F.ψ := (memorylessOp_ψ U).symm
    calc ‖(domΨH1 U).toW12.1‖ = ‖(F.ψ).toW12‖ := by rw [hEq]; rfl
      _ ≤ (p.L + 1) * ‖F.ψ‖ := H1ZeroGrad.norm_w12_le F.ψ
      _ = (p.L + 1) * ‖F.ψ.deriv‖ := by rw [H1ZeroGrad.norm_eq_norm_deriv]
      _ ≤ (p.L + 1) * ((Real.sqrt p.b)⁻¹ * ‖F‖) :=
          mul_le_mul_of_nonneg_left (MemorylessPhaseSpace.norm_ψ_deriv_le F) (by linarith [p.hL])
      _ ≤ (p.L + 1) * ((Real.sqrt p.b)⁻¹ * N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF_le (by positivity))
            (by linarith [p.hL])
      _ = C5 * N := by dsimp only [C5]; ring
  have hθd : ‖(domθH1 U).deriv‖ ≤ Cθd * N := by
    have hτC : (p.τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hτ.ne'
    have hq_eq : (p.τ : ℂ) • F.q = -(p.σ : ℂ) • Uv.q - (domθH1 U).deriv := by
      have h := congrArg (fun w : L2Interval p.L ↦ (p.τ : ℂ) • w) (memorylessOp_q U)
      simpa only [smul_smul, mul_inv_cancel₀ hτC, one_smul] using h
    have hd_eq : (domθH1 U).deriv = -(p.σ : ℂ) • Uv.q - (p.τ : ℂ) • F.q := by
      rw [hq_eq]; abel
    rw [hd_eq]
    calc ‖-(p.σ : ℂ) • Uv.q - (p.τ : ℂ) • F.q‖
        ≤ ‖-(p.σ : ℂ) • Uv.q‖ + ‖(p.τ : ℂ) • F.q‖ := norm_sub_le _ _
      _ = p.σ * ‖Uv.q‖ + p.τ * ‖F.q‖ := by
          rw [neg_smul, norm_neg, norm_smul_real_nonneg p.hσ.le, norm_smul_real_nonneg p.hτ.le]
      _ ≤ p.σ * ((Real.sqrt p.τ)⁻¹ * N) + p.τ * ((Real.sqrt p.τ)⁻¹ * N) := add_le_add
          (mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_q_le Uv).trans
            (mul_le_mul_of_nonneg_left hUv_le (by positivity))) p.hσ.le)
          (mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_q_le F).trans
            (mul_le_mul_of_nonneg_left hF_le (by positivity))) p.hτ.le)
      _ = Cθd * N := by dsimp only [Cθd]; ring
  have h6 : ‖(domθH1 U).toW12.1‖ ≤ C6 * N := by
    calc ‖(domθH1 U).toW12.1‖ = ‖(domθH1 U).toW12‖ := rfl
      _ ≤ (p.L + 1) * ‖domθH1 U‖ := H1ZeroGrad.norm_w12_le (domθH1 U)
      _ = (p.L + 1) * ‖(domθH1 U).deriv‖ := by rw [H1ZeroGrad.norm_eq_norm_deriv]
      _ ≤ (p.L + 1) * (Cθd * N) := mul_le_mul_of_nonneg_left hθd (by linarith [p.hL])
      _ = C6 * N := by dsimp only [C6]; ring
  have h0 : ‖(domUxH1 U).toW12.1‖ ≤ C0 * N := by
    have hρC : (p.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hρ.ne'
    have hαC : (p.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hα.ne'
    have hv_eq : (p.ρ : ℂ) • (F.v : L2Interval p.L) = (p.α : ℂ) • (domUxH1 U).deriv +
        (p.β : ℂ) • (Uv.φ.val - Uv.u.val) - (p.γ : ℂ) • (Uv.v : L2Interval p.L) := by
      have h := congrArg (fun w : L2Interval p.L ↦ (p.ρ : ℂ) • w) (memorylessOp_v U)
      simpa only [smul_smul, mul_inv_cancel₀ hρC, one_smul] using h
    have hd_eq : (domUxH1 U).deriv = (p.α⁻¹ : ℂ) • ((p.ρ : ℂ) • (F.v : L2Interval p.L) -
        (p.β : ℂ) • (Uv.φ.val - Uv.u.val) + (p.γ : ℂ) • (Uv.v : L2Interval p.L)) := by
      have h1 : (p.α : ℂ) • (domUxH1 U).deriv = (p.ρ : ℂ) • (F.v : L2Interval p.L) -
          (p.β : ℂ) • (Uv.φ.val - Uv.u.val) + (p.γ : ℂ) • (Uv.v : L2Interval p.L) := by
        rw [hv_eq]; abel
      have h2 := congrArg (fun w : L2Interval p.L ↦ (p.α⁻¹ : ℂ) • w) h1
      simpa only [smul_smul, inv_mul_cancel₀ hαC, one_smul] using h2
    have huxd : ‖(domUxH1 U).deriv‖ ≤ p.α⁻¹ * (p.ρ * (Real.sqrt p.ρ)⁻¹ +
        p.β * (Real.sqrt p.β)⁻¹ + p.γ * (Real.sqrt p.ρ)⁻¹) * N := by
      rw [hd_eq, norm_inv_smul_real p.hα]
      have htri : ‖(p.ρ : ℂ) • (F.v : L2Interval p.L) - (p.β : ℂ) • (Uv.φ.val - Uv.u.val) +
          (p.γ : ℂ) • (Uv.v : L2Interval p.L)‖ ≤
          p.ρ * ‖(F.v : L2Interval p.L)‖ + p.β * ‖Uv.φ.val - Uv.u.val‖ +
            p.γ * ‖(Uv.v : L2Interval p.L)‖ := by
        have hns := norm_sub_le
          ((p.ρ : ℂ) • (F.v : L2Interval p.L)) ((p.β : ℂ) • (Uv.φ.val - Uv.u.val))
        calc _ ≤ ‖(p.ρ : ℂ) • (F.v : L2Interval p.L) - (p.β : ℂ) • (Uv.φ.val - Uv.u.val)‖ +
              ‖(p.γ : ℂ) • (Uv.v : L2Interval p.L)‖ := norm_add_le _ _
          _ ≤ ‖(p.ρ : ℂ) • (F.v : L2Interval p.L)‖ + ‖(p.β : ℂ) • (Uv.φ.val - Uv.u.val)‖ +
              ‖(p.γ : ℂ) • (Uv.v : L2Interval p.L)‖ := by linarith
          _ = _ := by rw [norm_smul_real_nonneg p.hρ.le, norm_smul_real_nonneg p.hβ.le,
              norm_smul_real_nonneg p.hγ.le]
      have hsum : p.ρ * ‖(F.v : L2Interval p.L)‖ + p.β * ‖Uv.φ.val - Uv.u.val‖ +
          p.γ * ‖(Uv.v : L2Interval p.L)‖ ≤ (p.ρ * (Real.sqrt p.ρ)⁻¹ +
          p.β * (Real.sqrt p.β)⁻¹ + p.γ * (Real.sqrt p.ρ)⁻¹) * N := by
        have b1 := mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_v_le F).trans
          (mul_le_mul_of_nonneg_left hF_le (by positivity))) p.hρ.le
        have b2 := mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_φ_sub_u_le Uv).trans
          (mul_le_mul_of_nonneg_left hUv_le (by positivity))) p.hβ.le
        have b3 := mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_v_le Uv).trans
          (mul_le_mul_of_nonneg_left hUv_le (by positivity))) p.hγ.le
        linarith
      calc p.α⁻¹ * ‖(p.ρ : ℂ) • (F.v : L2Interval p.L) - (p.β : ℂ) • (Uv.φ.val - Uv.u.val) +
            (p.γ : ℂ) • (Uv.v : L2Interval p.L)‖
          ≤ p.α⁻¹ * ((p.ρ * (Real.sqrt p.ρ)⁻¹ + p.β * (Real.sqrt p.β)⁻¹ +
            p.γ * (Real.sqrt p.ρ)⁻¹) * N) :=
            mul_le_mul_of_nonneg_left (htri.trans hsum) (inv_nonneg.mpr p.hα.le)
        _ = _ := by ring
    calc ‖(domUxH1 U).toW12.1‖ = ‖(domUxH1 U).toW12‖ := rfl
      _ ≤ (p.L + 1) * ‖domUxH1 U‖ := H1ZeroGrad.norm_w12_le (domUxH1 U)
      _ = (p.L + 1) * ‖(domUxH1 U).deriv‖ := by rw [H1ZeroGrad.norm_eq_norm_deriv]
      _ ≤ (p.L + 1) * (p.α⁻¹ * (p.ρ * (Real.sqrt p.ρ)⁻¹ +
          p.β * (Real.sqrt p.β)⁻¹ + p.γ * (Real.sqrt p.ρ)⁻¹) * N) :=
          mul_le_mul_of_nonneg_left huxd (by linarith [p.hL])
      _ = C0 * N := by dsimp only [C0]; ring
  have h2 : ‖(domφxH1 U).toW12.1‖ ≤ C2 * N := by
    have hρ₁C : (p.ρ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hρ₁.ne'
    have hκC : (p.κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hκ.ne'
    have hΦ_eq : (p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L) =
        (p.κ : ℂ) • ((domφxH1 U).deriv + Uv.ψ.deriv) -
        (p.β : ℂ) • (Uv.φ.val - Uv.u.val) - (p.m : ℂ) • (domθH1 U).deriv := by
      have h := congrArg (fun w : L2Interval p.L ↦ (p.ρ₁ : ℂ) • w) (memorylessOp_Φ U)
      simpa only [smul_smul, mul_inv_cancel₀ hρ₁C, one_smul] using h
    have hd_eq : (domφxH1 U).deriv = (p.κ⁻¹ : ℂ) • ((p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L) +
        (p.β : ℂ) • (Uv.φ.val - Uv.u.val) + (p.m : ℂ) • (domθH1 U).deriv) - Uv.ψ.deriv := by
      have h1 : (p.κ : ℂ) • ((domφxH1 U).deriv + Uv.ψ.deriv) =
          (p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L) + (p.β : ℂ) • (Uv.φ.val - Uv.u.val) +
          (p.m : ℂ) • (domθH1 U).deriv := by
        rw [hΦ_eq]; abel
      have h2 := congrArg (fun w : L2Interval p.L ↦ (p.κ⁻¹ : ℂ) • w) h1
      simp only [smul_smul, inv_mul_cancel₀ hκC, one_smul] at h2
      rw [← h2]; abel
    have hφxd : ‖(domφxH1 U).deriv‖ ≤ (p.κ⁻¹ * (p.ρ₁ * (Real.sqrt p.ρ₁)⁻¹ +
        p.β * (Real.sqrt p.β)⁻¹ + |p.m| * Cθd) + (Real.sqrt p.b)⁻¹) * N := by
      rw [hd_eq]
      have htri : ‖(p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L) + (p.β : ℂ) • (Uv.φ.val - Uv.u.val) +
          (p.m : ℂ) • (domθH1 U).deriv‖ ≤
          p.ρ₁ * ‖(F.Φ : L2Interval p.L)‖ + p.β * ‖Uv.φ.val - Uv.u.val‖ +
            |p.m| * ‖(domθH1 U).deriv‖ := by
        have hna := norm_add_le
          ((p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L)) ((p.β : ℂ) • (Uv.φ.val - Uv.u.val))
        calc _ ≤ ‖(p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L) + (p.β : ℂ) • (Uv.φ.val - Uv.u.val)‖ +
              ‖(p.m : ℂ) • (domθH1 U).deriv‖ := norm_add_le _ _
          _ ≤ ‖(p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L)‖ + ‖(p.β : ℂ) • (Uv.φ.val - Uv.u.val)‖ +
              ‖(p.m : ℂ) • (domθH1 U).deriv‖ := by linarith
          _ = _ := by rw [norm_smul_real_nonneg p.hρ₁.le, norm_smul_real_nonneg p.hβ.le,
              norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hsum : p.ρ₁ * ‖(F.Φ : L2Interval p.L)‖ + p.β * ‖Uv.φ.val - Uv.u.val‖ +
          |p.m| * ‖(domθH1 U).deriv‖ ≤
          (p.ρ₁ * (Real.sqrt p.ρ₁)⁻¹ + p.β * (Real.sqrt p.β)⁻¹ + |p.m| * Cθd) * N := by
        have b1 := mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_Φ_le F).trans
          (mul_le_mul_of_nonneg_left hF_le (by positivity))) p.hρ₁.le
        have b2 := mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_φ_sub_u_le Uv).trans
          (mul_le_mul_of_nonneg_left hUv_le (by positivity))) p.hβ.le
        have b3 := mul_le_mul_of_nonneg_left hθd (abs_nonneg p.m)
        linarith
      have hψd : ‖Uv.ψ.deriv‖ ≤ (Real.sqrt p.b)⁻¹ * N :=
        (MemorylessPhaseSpace.norm_ψ_deriv_le Uv).trans
          (mul_le_mul_of_nonneg_left hUv_le (by positivity))
      calc ‖(p.κ⁻¹ : ℂ) • ((p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L) +
            (p.β : ℂ) • (Uv.φ.val - Uv.u.val) + (p.m : ℂ) • (domθH1 U).deriv) - Uv.ψ.deriv‖
          ≤ ‖(p.κ⁻¹ : ℂ) • ((p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L) +
            (p.β : ℂ) • (Uv.φ.val - Uv.u.val) + (p.m : ℂ) • (domθH1 U).deriv)‖ + ‖Uv.ψ.deriv‖ :=
            norm_sub_le _ _
        _ = p.κ⁻¹ * ‖(p.ρ₁ : ℂ) • (F.Φ : L2Interval p.L) + (p.β : ℂ) • (Uv.φ.val - Uv.u.val) +
            (p.m : ℂ) • (domθH1 U).deriv‖ + ‖Uv.ψ.deriv‖ := by rw [norm_inv_smul_real p.hκ]
        _ ≤ p.κ⁻¹ * ((p.ρ₁ * (Real.sqrt p.ρ₁)⁻¹ + p.β * (Real.sqrt p.β)⁻¹ + |p.m| * Cθd) * N) +
            (Real.sqrt p.b)⁻¹ * N := add_le_add
            (mul_le_mul_of_nonneg_left (htri.trans hsum) (inv_nonneg.mpr p.hκ.le)) hψd
        _ = _ := by ring
    calc ‖(domφxH1 U).toW12.1‖ = ‖(domφxH1 U).toW12‖ := rfl
      _ ≤ (p.L + 1) * ‖domφxH1 U‖ := H1ZeroGrad.norm_w12_le (domφxH1 U)
      _ = (p.L + 1) * ‖(domφxH1 U).deriv‖ := by rw [H1ZeroGrad.norm_eq_norm_deriv]
      _ ≤ (p.L + 1) * ((p.κ⁻¹ * (p.ρ₁ * (Real.sqrt p.ρ₁)⁻¹ +
          p.β * (Real.sqrt p.β)⁻¹ + |p.m| * Cθd) + (Real.sqrt p.b)⁻¹) * N) :=
          mul_le_mul_of_nonneg_left hφxd (by linarith [p.hL])
      _ = C2 * N := by dsimp only [C2]; ring
  have h4 : ‖domψxW12 U‖ ≤ C4 * N := by
    have hρ₂C : (p.ρ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hρ₂.ne'
    have hbC : (p.b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hb.ne'
    have hΨ_eq : (p.ρ₂ : ℂ) • F.Ψ = (p.b : ℂ) • W12Complex.deriv (domψxW12 U) -
        (p.κ : ℂ) • (Uv.φ.deriv + Uv.ψ.val) + (p.m : ℂ) • Uv.θ := by
      have h := congrArg (fun w : L2Interval p.L ↦ (p.ρ₂ : ℂ) • w) (memorylessOp_Ψ U)
      simpa only [smul_smul, mul_inv_cancel₀ hρ₂C, one_smul] using h
    have hd_eq : W12Complex.deriv (domψxW12 U) = (p.b⁻¹ : ℂ) • ((p.ρ₂ : ℂ) • F.Ψ +
        (p.κ : ℂ) • (Uv.φ.deriv + Uv.ψ.val) - (p.m : ℂ) • Uv.θ) := by
      have h1 : (p.b : ℂ) • W12Complex.deriv (domψxW12 U) = (p.ρ₂ : ℂ) • F.Ψ +
          (p.κ : ℂ) • (Uv.φ.deriv + Uv.ψ.val) - (p.m : ℂ) • Uv.θ := by
        rw [hΨ_eq]; abel
      have h2 := congrArg (fun w : L2Interval p.L ↦ (p.b⁻¹ : ℂ) • w) h1
      simpa only [smul_smul, inv_mul_cancel₀ hbC, one_smul] using h2
    have hval : ‖W12Complex.value (domψxW12 U)‖ ≤ (Real.sqrt p.b)⁻¹ * N := by
      rw [domψxW12_value]
      exact (MemorylessPhaseSpace.norm_ψ_deriv_le Uv).trans
        (mul_le_mul_of_nonneg_left hUv_le (by positivity))
    have hder : ‖W12Complex.deriv (domψxW12 U)‖ ≤ p.b⁻¹ * (p.ρ₂ * (Real.sqrt p.ρ₂)⁻¹ +
        p.κ * (Real.sqrt p.κ)⁻¹ + |p.m| * (Real.sqrt p.ρ₃)⁻¹) * N := by
      rw [hd_eq, norm_inv_smul_real p.hb]
      have htri : ‖(p.ρ₂ : ℂ) • F.Ψ + (p.κ : ℂ) • (Uv.φ.deriv + Uv.ψ.val) - (p.m : ℂ) • Uv.θ‖ ≤
          p.ρ₂ * ‖F.Ψ‖ + p.κ * ‖Uv.φ.deriv + Uv.ψ.val‖ + |p.m| * ‖Uv.θ‖ := by
        have hna := norm_add_le
          ((p.ρ₂ : ℂ) • F.Ψ) ((p.κ : ℂ) • (Uv.φ.deriv + Uv.ψ.val))
        calc _ ≤ ‖(p.ρ₂ : ℂ) • F.Ψ + (p.κ : ℂ) • (Uv.φ.deriv + Uv.ψ.val)‖ +
              ‖(p.m : ℂ) • Uv.θ‖ := norm_sub_le _ _
          _ ≤ ‖(p.ρ₂ : ℂ) • F.Ψ‖ + ‖(p.κ : ℂ) • (Uv.φ.deriv + Uv.ψ.val)‖ +
              ‖(p.m : ℂ) • Uv.θ‖ := by linarith
          _ = _ := by rw [norm_smul_real_nonneg p.hρ₂.le, norm_smul_real_nonneg p.hκ.le,
              norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hsum : p.ρ₂ * ‖F.Ψ‖ + p.κ * ‖Uv.φ.deriv + Uv.ψ.val‖ + |p.m| * ‖Uv.θ‖ ≤
          (p.ρ₂ * (Real.sqrt p.ρ₂)⁻¹ + p.κ * (Real.sqrt p.κ)⁻¹ +
            |p.m| * (Real.sqrt p.ρ₃)⁻¹) * N := by
        have b1 := mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_Ψ_le F).trans
          (mul_le_mul_of_nonneg_left hF_le (by positivity))) p.hρ₂.le
        have b2 := mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_φ_deriv_add_ψ_le Uv).trans
          (mul_le_mul_of_nonneg_left hUv_le (by positivity))) p.hκ.le
        have b3 := mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_θ_le Uv).trans
          (mul_le_mul_of_nonneg_left hUv_le (by positivity))) (abs_nonneg p.m)
        linarith
      calc p.b⁻¹ * ‖(p.ρ₂ : ℂ) • F.Ψ + (p.κ : ℂ) • (Uv.φ.deriv + Uv.ψ.val) - (p.m : ℂ) • Uv.θ‖
          ≤ p.b⁻¹ * ((p.ρ₂ * (Real.sqrt p.ρ₂)⁻¹ + p.κ * (Real.sqrt p.κ)⁻¹ +
            |p.m| * (Real.sqrt p.ρ₃)⁻¹) * N) :=
            mul_le_mul_of_nonneg_left (htri.trans hsum) (inv_nonneg.mpr p.hb.le)
        _ = _ := by ring
    calc ‖domψxW12 U‖ ≤ ‖W12Complex.value (domψxW12 U)‖ + ‖W12Complex.deriv (domψxW12 U)‖ :=
          w12_norm_le_value_add_deriv _
      _ ≤ (Real.sqrt p.b)⁻¹ * N + p.b⁻¹ * (p.ρ₂ * (Real.sqrt p.ρ₂)⁻¹ +
          p.κ * (Real.sqrt p.κ)⁻¹ + |p.m| * (Real.sqrt p.ρ₃)⁻¹) * N := add_le_add hval hder
      _ = C4 * N := by dsimp only [C4]; ring
  have h7 : ‖domQW12 U‖ ≤ C7 * N := by
    have hρ₃C : (p.ρ₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hρ₃.ne'
    have hθ_eq : (p.ρ₃ : ℂ) • F.θ = -W12Complex.deriv (domQW12 U) -
        (p.m : ℂ) • ((domΦH1 U).deriv + Uv.Ψ) := by
      have h := congrArg (fun w : L2Interval p.L ↦ (p.ρ₃ : ℂ) • w) (memorylessOp_θ U)
      simpa only [smul_smul, mul_inv_cancel₀ hρ₃C, one_smul] using h
    have hΦd : (domΦH1 U).deriv = F.φ.deriv :=
      congrArg H1ZeroMeanGrad.deriv (memorylessOp_φ U).symm
    have hΨv : Uv.Ψ = F.ψ.val := by
      rw [← domΨH1_val U, ← memorylessOp_ψ U]
    have hd_eq : W12Complex.deriv (domQW12 U) =
        -(p.ρ₃ : ℂ) • F.θ - (p.m : ℂ) • (F.φ.deriv + F.ψ.val) := by
      rw [← hΦd, ← hΨv, neg_smul, hθ_eq]; abel
    have hval : ‖W12Complex.value (domQW12 U)‖ ≤ (Real.sqrt p.τ)⁻¹ * N := by
      rw [domQW12_value]
      exact (MemorylessPhaseSpace.norm_q_le Uv).trans
        (mul_le_mul_of_nonneg_left hUv_le (by positivity))
    have hder : ‖W12Complex.deriv (domQW12 U)‖ ≤
        (p.ρ₃ * (Real.sqrt p.ρ₃)⁻¹ + |p.m| * (Real.sqrt p.κ)⁻¹) * N := by
      rw [hd_eq]
      calc ‖-(p.ρ₃ : ℂ) • F.θ - (p.m : ℂ) • (F.φ.deriv + F.ψ.val)‖
          ≤ ‖-(p.ρ₃ : ℂ) • F.θ‖ + ‖(p.m : ℂ) • (F.φ.deriv + F.ψ.val)‖ := norm_sub_le _ _
        _ = p.ρ₃ * ‖F.θ‖ + |p.m| * ‖F.φ.deriv + F.ψ.val‖ := by
            rw [neg_smul, norm_neg, norm_smul_real_nonneg p.hρ₃.le, norm_smul, Complex.norm_real,
              Real.norm_eq_abs]
        _ ≤ p.ρ₃ * ((Real.sqrt p.ρ₃)⁻¹ * N) + |p.m| * ((Real.sqrt p.κ)⁻¹ * N) := add_le_add
            (mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_θ_le F).trans
              (mul_le_mul_of_nonneg_left hF_le (by positivity))) p.hρ₃.le)
            (mul_le_mul_of_nonneg_left ((MemorylessPhaseSpace.norm_φ_deriv_add_ψ_le F).trans
              (mul_le_mul_of_nonneg_left hF_le (by positivity))) (abs_nonneg p.m))
        _ = _ := by ring
    calc ‖domQW12 U‖ ≤ ‖W12Complex.value (domQW12 U)‖ + ‖W12Complex.deriv (domQW12 U)‖ :=
          w12_norm_le_value_add_deriv _
      _ ≤ (Real.sqrt p.τ)⁻¹ * N +
          (p.ρ₃ * (Real.sqrt p.ρ₃)⁻¹ + |p.m| * (Real.sqrt p.κ)⁻¹) * N := add_le_add hval hder
      _ = C7 * N := by dsimp only [C7]; ring
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_nn hN_nn)]
  intro i
  fin_cases i
  · exact h0.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hN_nn)
  · exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hN_nn)
  · exact h2.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hN_nn)
  · exact h3.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hN_nn)
  · exact h4.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hN_nn)
  · exact h5.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hN_nn)
  · exact h6.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hN_nn)
  · exact h7.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hN_nn)

/-- **Compact resolvent of $\mathcal{A}_1$**: the resolvent
$\mathcal{A}_1^{-1}$ factors through the compact eightfold Sobolev embedding
$W^{1,2}(0, L; \mathbb{C})^8 \hookrightarrow L^2(0, L; \mathbb{C})^8$. -/
theorem hasCompactResolvent_memorylessOp (p : BridgeParameters) :
    (memorylessOp p).HasCompactResolvent := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  have h0 : (0 : ℂ) ∈ (memorylessOp p).resolventSet := zero_mem_resolventSet_memorylessOp p
  obtain ⟨C, hC_nn, hbd⟩ := exists_liftDomain_bound p
  let R0 := (memorylessOp p).resolvent 0
  let resDom : MemorylessPhaseSpace p →ₗ[ℂ] (memorylessOp p).domain :=
    { toFun := fun F ↦ ⟨R0 F, (memorylessOp p).resolvent_mem_domain h0 F⟩
      map_add' := fun F₁ F₂ ↦ Subtype.ext (map_add R0 F₁ F₂)
      map_smul' := fun c F ↦ Subtype.ext (map_smul R0 c F) }
  let B : MemorylessPhaseSpace p →L[ℂ] (Fin 8 → H1Interval p.L) :=
    LinearMap.mkContinuous ((liftDomain p).comp resDom) (C * (‖R0‖ + 1)) (fun F ↦ by
      have hresDom_eq : resDom F = ⟨R0 F, (memorylessOp p).resolvent_mem_domain h0 F⟩ := rfl
      have hresDom_coe : (resDom F : MemorylessPhaseSpace p) = R0 F := rfl
      have hAF : memorylessOp p (resDom F) = -F := by
        rw [hresDom_eq]
        have h := (memorylessOp p).apply_resolvent h0 F
        simpa only [zero_smul, zero_sub] using h
      have h1 := hbd (resDom F)
      change ‖liftDomain p (resDom F)‖ ≤ C * (‖R0‖ + 1) * ‖F‖
      have hsum : ‖(resDom F : MemorylessPhaseSpace p)‖ + ‖memorylessOp p (resDom F)‖ ≤
          (‖R0‖ + 1) * ‖F‖ := by
        rw [hresDom_coe, hAF, norm_neg]
        have hr : ‖R0 F‖ ≤ ‖R0‖ * ‖F‖ := R0.le_opNorm F
        linarith
      calc ‖liftDomain p (resDom F)‖
          ≤ C * (‖(resDom F : MemorylessPhaseSpace p)‖ + ‖memorylessOp p (resDom F)‖) := h1
        _ ≤ C * ((‖R0‖ + 1) * ‖F‖) := mul_le_mul_of_nonneg_left hsum hC_nn
        _ = C * (‖R0‖ + 1) * ‖F‖ := by ring)
  let J : (Fin 8 → H1Interval p.L) →L[ℂ] MemorylessPhaseSpace p :=
    (reconstructPhase p).comp (valuePi8 p)
  have hJ : IsCompactOperator J := (isCompactOperator_valuePi8 p).clm_comp (reconstructPhase p)
  refine LinearPMap.HasCompactResolvent.of_resolvent_eq_comp h0 hJ B ?_
  apply ContinuousLinearMap.ext
  intro F
  change R0 F = reconstructPhase p (valuePi8 p (liftDomain p (resDom F)))
  exact (reconstructPhase_valuePi8_liftDomain p (resDom F)).symm

end CompactResolvent

/-! ### 2. Imaginary Axis in the Resolvent Set -/

section ImaginaryResolvent

private lemma h1ZeroMeanGrad_val_injective_spec {L : ℝ} :
    Function.Injective (H1ZeroMeanGrad.val (L := L)) := fun _ _ h ↦ by
  rw [H1ZeroMeanGrad.val_def, H1ZeroMeanGrad.val_def] at h
  exact H1ZeroMeanGrad.ext (Subtype.ext (W12Complex.ext_value h))

/-- **Imaginary-axis regularity of $\mathcal{A}_1$**: the entire imaginary
axis lies in the resolvent set of $\mathcal{A}_1$, i.e., $i\mathbb{R} \subset \rho(\mathcal{A}_1)$.
-/
theorem imag_mem_resolventSet_memorylessOp (p : BridgeParameters) (lam : ℝ) :
    ((lam : ℂ) * Complex.I) ∈ (memorylessOp p).resolventSet := by
  by_cases hlam : lam = 0
  · subst hlam
    simpa only [Complex.ofReal_zero, zero_mul] using zero_mem_resolventSet_memorylessOp p
  · by_contra hnot
    have hspec : ((lam : ℂ) * Complex.I) ∈ (memorylessOp p).spectrum :=
      (LinearPMap.mem_spectrum_iff (memorylessOp p) _).mpr hnot
    obtain ⟨U, hU_ne, hAU⟩ :=
      (hasCompactResolvent_memorylessOp p).hasEigenpair_of_mem_spectrum hspec
    have hres0 : ((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U = 0 :=
      sub_eq_zero.mpr hAU.symm
    have hdiss : p.γ * ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖ ^ 2 +
        p.σ * ‖(U : MemorylessPhaseSpace p).q‖ ^ 2 = 0 := by
      have h0 : (⟪((lam : ℂ) * Complex.I) • (U : MemorylessPhaseSpace p) - memorylessOp p U,
          (U : MemorylessPhaseSpace p)⟫_ℂ).re = 0 := by
        rw [hres0, inner_zero_left, Complex.zero_re]
      rw [inner_sub_left, inner_smul_left, Complex.sub_re] at h0
      have him_re : (starRingEnd ℂ ((lam : ℂ) * Complex.I) *
          ⟪(U : MemorylessPhaseSpace p), (U : MemorylessPhaseSpace p)⟫_ℂ).re = 0 := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        simp [Complex.conj_I, ← Complex.ofReal_pow]
      rw [him_re, zero_sub, re_inner_memorylessOp p U] at h0
      linarith
    have hv_norm0 : ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
        nlinarith [p.hγ.le, p.hσ.le,
          sq_nonneg ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖,
          sq_nonneg ‖(U : MemorylessPhaseSpace p).q‖])).resolve_left p.hγ.ne')
    have hq_norm0 : ‖(U : MemorylessPhaseSpace p).q‖ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
        nlinarith [p.hγ.le, p.hσ.le,
          sq_nonneg ‖((U : MemorylessPhaseSpace p).v : L2Interval p.L)‖,
          sq_nonneg ‖(U : MemorylessPhaseSpace p).q‖])).resolve_left p.hσ.ne')
    have hv0 : (U : MemorylessPhaseSpace p).v = 0 := Subtype.ext (norm_eq_zero.mp hv_norm0)
    have hq0 : (U : MemorylessPhaseSpace p).q = 0 := norm_eq_zero.mp hq_norm0
    obtain ⟨heq1, heq2, heq3, -, heq5, -, heq7, heq8⟩ :=
      (resolvent_imag_eq_iff p lam U 0).mp hres0
    have hlamI : (lam : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam) Complex.I_ne_zero
    have hv_dom : domVH1 U = 0 :=
      domVH1_eq_of_val_eq (by rw [H1ZeroMeanGrad.val_zero, hv0, ZeroMemClass.coe_zero])
    have hu0 : (U : MemorylessPhaseSpace p).u = 0 := by
      simp only [MemorylessPhaseSpace.zero_u, hv_dom, sub_zero] at heq1
      exact (smul_eq_zero.mp heq1).resolve_left hlamI
    have hux_dom : domUxH1 U = 0 :=
      domUxH1_eq_of_val_eq (by rw [H1ZeroGrad.val_zero, hu0, H1ZeroMeanGrad.deriv_zero])
    have hφ_val0 : (U : MemorylessPhaseSpace p).φ.val = 0 := by
      simp only [MemorylessPhaseSpace.zero_v, ZeroMemClass.coe_zero, hv0, hu0, hux_dom,
        H1ZeroGrad.deriv_zero, H1ZeroMeanGrad.val_zero, smul_zero, sub_zero, add_zero,
        zero_sub, neg_eq_zero] at heq2
      exact (smul_eq_zero.mp heq2).resolve_left (Complex.ofReal_ne_zero.mpr p.hβ.ne')
    have hφ0 : (U : MemorylessPhaseSpace p).φ = 0 :=
      h1ZeroMeanGrad_val_injective_spec (hφ_val0.trans H1ZeroMeanGrad.val_zero.symm)
    have hΦ_dom : domΦH1 U = 0 := by
      simpa only [MemorylessPhaseSpace.zero_φ, hφ0, smul_zero, zero_sub, neg_eq_zero] using heq3
    have hΦ0 : (U : MemorylessPhaseSpace p).Φ = 0 := by
      rw [← domΦH1_valZeroMean U, hΦ_dom]
      exact Subtype.ext (by rw [H1ZeroMeanGrad.valZeroMean_coe, H1ZeroMeanGrad.val_zero]; rfl)
    have hq_dom : domQW12 U = 0 :=
      domQW12_eq_of_value_eq (by rw [← W12Complex.valueL_apply, map_zero, hq0])
    have hθ_der0 : (domθH1 U).deriv = 0 := by
      simpa only [MemorylessPhaseSpace.zero_q, hq0, smul_zero, zero_add] using heq8
    have hθ_dom : domθH1 U = 0 :=
      H1ZeroGrad.deriv_injective p.hL (hθ_der0.trans H1ZeroGrad.deriv_zero.symm)
    have hθ0 : (U : MemorylessPhaseSpace p).θ = 0 := by
      rw [← domθH1_val U, hθ_dom, H1ZeroGrad.val_zero]
    have hΨ0 : (U : MemorylessPhaseSpace p).Ψ = 0 := by
      simp only [MemorylessPhaseSpace.zero_θ, hθ0, hq_dom, hΦ_dom, W12Complex.deriv_zero,
        H1ZeroMeanGrad.deriv_zero, smul_zero, zero_add] at heq7
      exact (smul_eq_zero.mp heq7).resolve_left (Complex.ofReal_ne_zero.mpr p.hm)
    have hΨ_dom : domΨH1 U = 0 :=
      domΨH1_eq_of_val_eq (by rw [H1ZeroGrad.val_zero, hΨ0])
    have hψ0 : (U : MemorylessPhaseSpace p).ψ = 0 := by
      simp only [MemorylessPhaseSpace.zero_ψ, hΨ_dom, sub_zero] at heq5
      exact (smul_eq_zero.mp heq5).resolve_left hlamI
    exact hU_ne (MemorylessPhaseSpace.ext hu0 hv0 hφ0 hΦ0 hψ0 hΨ0 hθ0 hq0)

end ImaginaryResolvent

end Papers.arxiv_2606_12786

end
