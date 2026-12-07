module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16481.RadialEigenRegularity
public import Papers.arxiv_2609_16481.RadialSobolev

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Full-$H^1_0(B_R)$ Radial Projection and Schrödinger Form Invariance (`arXiv:2609.16481`)

Establishes subcritical $L^{2p^\dagger}(B_R)$ Sobolev integrability on $H^1_0(B_R)$, the
orthogonal projection `radialProj : H¹₀(B_R) →L[ℝ] RadialH10 n R`, spherical averaging of test
functions, and full-$H^1_0(B_R)$ radial invariance and weak PDE eigenvalue equivalence for
Section 1.

## Main declarations

- **Full-ball subcritical Sobolev embedding**: `ballSobolevConst`,
  `eLpNorm_value_twoMulConjExp_le`, `memLp_twoMulConjExp_w1p0_ball`,
  `integrable_ball_potential_mul`.
- **Radial projection and full-ball invariance**: `radialProj`, `radialProj_mem_self`,
  `radialProj_eq_zero_iff`, `ball_inner_value_eq_radialProj`, `ball_inner_gradient_eq_radialProj`,
  `ball_potential_eq_radialProj`, `ball_schrodingerForm_eq_sphereArea_mul_radialForm`,
  `radial_invariance_ball`, `isWeakRadialEigenSol_iff_forall_w1p0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section BallRadialInvariance

private lemma nontrivial_euclidean (n : ℕ) (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  inferInstance

private lemma holderTriple_twoMulConjExp' {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    ENNReal.HolderTriple (twoMulConjExp p : ℝ≥0∞) (twoMulConjExp p : ℝ≥0∞)
      (ENNReal.conjExponent p) := by
  have hp1_real : 1 < p.toReal := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hp1 : 1 < p := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mp (by simpa using hp1_real)
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have htop := ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1).ne
  have hcoe : ((ENNReal.conjExponent p).toNNReal : ℝ≥0∞) = ENNReal.conjExponent p :=
    ENNReal.coe_toNNReal htop
  refine ⟨?_⟩
  rw [twoMulConjExp_def, ENNReal.coe_mul, ENNReal.coe_ofNat, hcoe,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Subcritical Sobolev bound constant `C_B` on `H^1_0(B_R)` into `L^{2p†}(B_R)`. -/
def ballSobolevConst (n : ℕ) (R : ℝ) (p : ℝ≥0∞) : ℝ :=
  let δ : ℝ := (2 : ℝ)⁻¹ - ((twoMulConjExp p : ℝ≥0) : ℝ)⁻¹
  (n : ℝ)⁻¹ * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) ^ (-δ) *
    ((1 - δ) / ((n : ℝ)⁻¹ - δ)) ^ (1 - δ) * R ^ (1 - (n : ℝ) * δ)

/-- `ballSobolevConst n R p` is nonnegative in the subcritical regime `p > n / 2`. -/
theorem ballSobolevConst_nonneg {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) :
    0 ≤ ballSobolevConst n R p := by
  have := nontrivial_euclidean n (by omega)
  have h2 := two_le_twoMulConjExp hn hp hpn
  have hsub := subcritical_twoMulConjExp hn hp hpn
  have hq0 : (0 : ℝ) < twoMulConjExp p := lt_of_lt_of_le two_pos (by exact_mod_cast h2)
  have h1δ : 0 ≤ 1 - ((2 : ℝ)⁻¹ - ((twoMulConjExp p : ℝ≥0) : ℝ)⁻¹) := by
    have : 0 < ((twoMulConjExp p : ℝ≥0) : ℝ)⁻¹ := inv_pos.mpr hq0
    linarith
  have hnδ : 0 < (n : ℝ)⁻¹ - ((2 : ℝ)⁻¹ - ((twoMulConjExp p : ℝ≥0) : ℝ)⁻¹) := sub_pos.mpr hsub
  unfold ballSobolevConst; dsimp only; positivity

/-- Every `v : TauCeti.W1p0 volume (radialBall n R) 2` has `W1p.value v ∈ L^{2p†}(B_R)` when
`2 ≤ n`, `0 < R`, `p ≠ ∞`, and `p > n / 2`, with continuous norm bound
`eLpNorm (W1p.value v) (twoMulConjExp p) ≤ ENNReal.ofReal (ballSobolevConst n R p) * ‖v‖ₑ`. -/
theorem eLpNorm_value_twoMulConjExp_le {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    eLpNorm (TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) :
        EuclideanSpace ℝ (Fin n) → ℝ) (twoMulConjExp p)
        (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal (ballSobolevConst n R p) * ‖v‖ₑ := by
  have := nontrivial_euclidean n (by omega)
  have hsob := TauCeti.W1p.eLpNorm_value_le_mul_rpow_mul_enorm_gradient_of_eq_ball
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (Omega := radialBall n R)
    (p := 2) ENNReal.ofNat_ne_top hR (coe_radialBall n R) (q := twoMulConjExp p)
    (by exact_mod_cast two_le_twoMulConjExp hn hp hpn)
    (δ := (2 : ℝ)⁻¹ - ((twoMulConjExp p : ℝ≥0) : ℝ)⁻¹)
    (by rw [ENNReal.toReal_ofNat])
    (by simpa [finrank_euclideanSpace_fin] using subcritical_twoMulConjExp hn hp hpn) v.2
  have hgrad : ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume (radialBall n R) 2)‖ₑ ≤ ‖v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (TauCeti.W1p.norm_gradient_le _)
  rw [finrank_euclideanSpace_fin] at hsob
  rw [ballSobolevConst]
  exact hsob.trans (mul_le_mul' le_rfl hgrad)

/-- Every `v : TauCeti.W1p0 volume (radialBall n R) 2` has `W1p.value v ∈ L^{2p†}(B_R)`. -/
theorem memLp_twoMulConjExp_w1p0_ball {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    MemLp (TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) :
        EuclideanSpace ℝ (Fin n) → ℝ) (twoMulConjExp p)
      (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [MemLp]
  exact (eLpNorm_value_twoMulConjExp_le hn hR hp hpn v).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

/-- Integrability of `Q * (value u * value v)` on `B_R` for any `Q ∈ L^p(B_R)` (`p > n / 2`)
and any `u v : H^1_0(B_R)`. -/
theorem integrable_ball_potential_mul {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (Q : Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    Integrable (fun x ↦
        (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value (u : TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x))
      (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) := by
  have := holderTriple_twoMulConjExp' hn hp hpn
  have huv := (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin (ENNReal.conjExponent p)
    (memLp_twoMulConjExp_w1p0_ball hn hR hp hpn u)
    (memLp_twoMulConjExp_w1p0_ball hn hR hp hpn v)
  exact memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (Lp.memLp Q) huv)

private lemma abs_integral_ball_potential_mul_le {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (Q : Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    |∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value (u : TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x)| ≤
      ‖Q‖ * (ballSobolevConst n R p ^ 2) * ‖u‖ * ‖v‖ := by
  have := holderTriple_twoMulConjExp' hn hp hpn
  let μ := volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))
  let valU := (TauCeti.W1p.value (u : TauCeti.W1p volume (radialBall n R) 2) :
    EuclideanSpace ℝ (Fin n) → ℝ)
  let valV := (TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) :
    EuclideanSpace ℝ (Fin n) → ℝ)
  have hQ_sm : AEStronglyMeasurable (Q : EuclideanSpace ℝ (Fin n) → ℝ) μ :=
    Lp.aestronglyMeasurable Q
  have hU_sm : AEStronglyMeasurable valU μ := Lp.aestronglyMeasurable _
  have hV_sm : AEStronglyMeasurable valV μ := Lp.aestronglyMeasurable _
  have h1 : eLpNorm (fun x ↦ (Q : EuclideanSpace ℝ (Fin n) → ℝ) x * (valU x * valV x)) 1 μ ≤
      ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm (Q : EuclideanSpace ℝ (Fin n) → ℝ) p μ *
        eLpNorm (fun x ↦ valU x * valV x) (ENNReal.conjExponent p) μ :=
    MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℝ)
      (p := p) (q := ENNReal.conjExponent p) (r := 1) hQ_sm (hU_sm.mul hV_sm)
  have h2 : eLpNorm (fun x ↦ valU x * valV x) (ENNReal.conjExponent p) μ ≤
      ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm valU (twoMulConjExp p) μ *
        eLpNorm valV (twoMulConjExp p) μ :=
    MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℝ)
      (p := twoMulConjExp p) (q := twoMulConjExp p) (r := ENNReal.conjExponent p) hU_sm hV_sm
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by simp
  have hU_le := eLpNorm_value_twoMulConjExp_le hn hR hp hpn u
  have hV_le := eLpNorm_value_twoMulConjExp_le hn hR hp hpn v
  have h2_left :
      ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm valU (twoMulConjExp p) μ ≤
        ENNReal.ofReal (ballSobolevConst n R p) * ‖u‖ₑ :=
    (mul_le_mul' hB hU_le).trans_eq (one_mul _)
  have h2' : eLpNorm (fun x ↦ valU x * valV x) (ENNReal.conjExponent p) μ ≤
      (ENNReal.ofReal (ballSobolevConst n R p) * ‖u‖ₑ) *
        (ENNReal.ofReal (ballSobolevConst n R p) * ‖v‖ₑ) :=
    h2.trans (mul_le_mul' h2_left hV_le)
  have h1_left :
      ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm (Q : EuclideanSpace ℝ (Fin n) → ℝ) p μ ≤ ‖Q‖ₑ := by
    rw [Lp.eNorm_def Q]
    exact (mul_le_mul' hB le_rfl).trans_eq (one_mul _)
  have htot : eLpNorm (fun x ↦ (Q : EuclideanSpace ℝ (Fin n) → ℝ) x * (valU x * valV x)) 1 μ ≤
      ‖Q‖ₑ * (ENNReal.ofReal (ballSobolevConst n R p) * ‖u‖ₑ *
        (ENNReal.ofReal (ballSobolevConst n R p) * ‖v‖ₑ)) := by
    calc eLpNorm (fun x ↦ (Q : EuclideanSpace ℝ (Fin n) → ℝ) x * (valU x * valV x)) 1 μ
        ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm (Q : EuclideanSpace ℝ (Fin n) → ℝ) p μ *
            eLpNorm (fun x ↦ valU x * valV x) (ENNReal.conjExponent p) μ := h1
      _ ≤ ‖Q‖ₑ * ((ENNReal.ofReal (ballSobolevConst n R p) * ‖u‖ₑ) *
            (ENNReal.ofReal (ballSobolevConst n R p) * ‖v‖ₑ)) := mul_le_mul' h1_left h2'
      _ = _ := by rw [mul_assoc]
  have hint_eq : |∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      (Q : EuclideanSpace ℝ (Fin n) → ℝ) x * (valU x * valV x)| ≤
      (eLpNorm (fun x ↦ (Q : EuclideanSpace ℝ (Fin n) → ℝ) x * (valU x * valV x))
        1 μ).toReal := by
    have hnorm := norm_integral_le_integral_norm
      (f := fun x ↦ (Q : EuclideanSpace ℝ (Fin n) → ℝ) x * (valU x * valV x)) (μ := μ)
    have hlin : ∫ x, ‖(Q : EuclideanSpace ℝ (Fin n) → ℝ) x * (valU x * valV x)‖ ∂μ =
        (eLpNorm (fun x ↦ (Q : EuclideanSpace ℝ (Fin n) → ℝ) x * (valU x * valV x)) 1
          μ).toReal := by
      have he := integral_norm_eq_lintegral_eNorm (μ := μ) (hQ_sm.mul (hU_sm.mul hV_sm))
      rw [← eLpNorm_one_eq_lintegral_eNorm (hQ_sm.mul (hU_sm.mul hV_sm))] at he
      exact he
    rwa [Real.norm_eq_abs, hlin] at hnorm
  have hCnn := ballSobolevConst_nonneg hn hR hp hpn
  have htop : ‖Q‖ₑ * (ENNReal.ofReal (ballSobolevConst n R p) * ‖u‖ₑ *
      (ENNReal.ofReal (ballSobolevConst n R p) * ‖v‖ₑ)) ≠ ∞ := by finiteness
  have htoReal := ENNReal.toReal_mono htop htot
  simp only [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_ofReal hCnn] at htoReal
  exact hint_eq.trans (htoReal.trans_eq (by ring))

/-- Continuous linear functional `v ↦ ∫_{B_R} Q (u v)` on `H^1_0(B_R)`. -/
private def ballPotentialFunctional {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (Q : Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))))
    (u : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (TauCeti.W1p.value (u : TauCeti.W1p volume (radialBall n R) 2) x *
              TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x)
      map_add' := fun v₁ v₂ ↦ by
        rw [← integral_add (integrable_ball_potential_mul hn hR hp hpn Q u v₁)
          (integrable_ball_potential_mul hn hR hp hpn Q u v₂)]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_add_ae (v₁ : TauCeti.W1p volume (radialBall n R) 2)
          (v₂ : TauCeti.W1p volume (radialBall n R) 2)] with x hx
        simp only [Submodule.coe_add, Pi.add_apply] at hx ⊢
        rw [hx]; ring
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_smul_ae c
          (v : TauCeti.W1p volume (radialBall n R) 2)] with x hx
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at hx ⊢
        rw [hx]; ring }
    (‖Q‖ * ballSobolevConst n R p ^ 2 * ‖u‖)
    (fun v ↦ by
      rw [Real.norm_eq_abs]
      exact abs_integral_ball_potential_mul_le hn hR hp hpn Q u v)

private lemma ballPotentialFunctional_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (Q : Lp ℝ p (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    ballPotentialFunctional hn hR hp hpn Q u v =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value (u : TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x) := by
  rw [ballPotentialFunctional]; rfl

/-- Orthogonal projection `H^1_0(B_R) →L[ℝ] RadialH10 n R` onto the closed radial subspace. -/
def radialProj (n : ℕ) (R : ℝ) :
    TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 →L[ℝ]
      RadialH10 n R :=
  (radialH10Submodule n R).toSubmodule.orthogonalProjectionOnto

@[simp, grind =]
theorem radialProj_mem_self {n : ℕ} {R : ℝ} (u : RadialH10 n R) :
    radialProj n R (u : TauCeti.W1p0 volume (radialBall n R) 2) = u :=
  (radialH10Submodule n R).toSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self u

/-- `radialProj n R v = 0` iff `v ∈ (radialH10Submodule n R).toSubmoduleᗮ`. -/
theorem radialProj_eq_zero_iff {n : ℕ} {R : ℝ}
    {v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2} :
    radialProj n R v = 0 ↔ v ∈ (radialH10Submodule n R).toSubmoduleᗮ :=
  (radialH10Submodule n R).toSubmodule.orthogonalProjectionOnto_eq_zero_iff

private lemma inner_w1p0_eq {n : ℕ} {R : ℝ}
    (u v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    ⟪u, v⟫_ℝ =
      ⟪TauCeti.W1p.value (u : TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ +
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ := by
  let u' : TauCeti.W1p volume (radialBall n R) 2 := u
  let v' : TauCeti.W1p volume (radialBall n R) 2 := v
  have h1 : ‖u' + v'‖ ^ 2 = ‖u'‖ ^ 2 + 2 * ⟪u', v'⟫_ℝ + ‖v'‖ ^ 2 := norm_add_sq_real u' v'
  have h2 : ‖TauCeti.W1p.value u' + TauCeti.W1p.value v'‖ ^ 2 =
      ‖TauCeti.W1p.value u'‖ ^ 2 + 2 * ⟪TauCeti.W1p.value u', TauCeti.W1p.value v'⟫_ℝ +
        ‖TauCeti.W1p.value v'‖ ^ 2 := norm_add_sq_real _ _
  have h3 : ‖TauCeti.W1p.gradient u' + TauCeti.W1p.gradient v'‖ ^ 2 =
      ‖TauCeti.W1p.gradient u'‖ ^ 2 + 2 * ⟪TauCeti.W1p.gradient u', TauCeti.W1p.gradient v'⟫_ℝ +
        ‖TauCeti.W1p.gradient v'‖ ^ 2 := norm_add_sq_real _ _
  have hsq_add : ‖u' + v'‖ ^ 2 =
      ‖TauCeti.W1p.value u' + TauCeti.W1p.value v'‖ ^ 2 +
        ‖TauCeti.W1p.gradient u' + TauCeti.W1p.gradient v'‖ ^ 2 := by
    simpa only [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply, map_add] using
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u' + v')
  have hsq_u := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u'
  have hsq_v := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v'
  have hin : ⟪u, v⟫_ℝ = ⟪u', v'⟫_ℝ := rfl
  linarith

private lemma inner_gradient_eq_setIntegral {n : ℕ} {R : ℝ}
    (u v : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ := by
  rw [L2.inner_def]

private lemma hasGradientAt_norm_of_ne_zero' {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
  have hnorm : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add 2 0 x
  have hcomp := (HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm)) hg).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)
  rwa [Real.sqrt_sq (norm_nonneg x), smul_smul,
    show 1 / (2 * ‖x‖) * 2 = ‖x‖⁻¹ by field_simp [hnorm]] at hcomp

private lemma integral_toSphere_linear_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, L (θ : EuclideanSpace ℝ (Fin n))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  have := nontrivial_euclidean n hn
  let E := EuclideanSpace ℝ (Fin n)
  let negIso : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map negIso fun x hx ↦ by simpa using hx
  have hmap_vol : (volume : Measure E).map negIso = volume :=
    (Measure.measurePreserving_neg volume).map_eq
  have hmap_sphere : (volume : Measure E).toSphere.map g = (volume : Measure E).toSphere := by
    rw [LinearIsometryEquiv.map_toSphere negIso volume, hmap_vol]
  have hint : ∫ θ : sphere (0 : E) 1, L (θ : E) ∂(volume : Measure E).toSphere =
      ∫ θ : sphere (0 : E) 1, L (g θ : E) ∂(volume : Measure E).toSphere := by
    conv_lhs => rw [← hmap_sphere]
    exact integral_map ((negIso.continuous.subtype_map _).aemeasurable)
      ((L.continuous.comp continuous_subtype_val).aestronglyMeasurable)
  have hneg : ∫ θ : sphere (0 : E) 1, L (g θ : E) ∂(volume : Measure E).toSphere =
      -∫ θ : sphere (0 : E) 1, L (θ : E) ∂(volume : Measure E).toSphere := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    change L (-(θ : E)) = -L (θ : E)
    exact L.map_neg (θ : E)
  linarith

private lemma exists_radius_lt_of_tsupport_subset_ball {n : ℕ} {R : ℝ} (hR : 0 < R)
    (ψ : 𝓓(radialBall n R, ℝ)) :
    ∃ R₁ ∈ Ioo 0 R, ∀ x : EuclideanSpace ℝ (Fin n), R₁ ≤ ‖x‖ → ψ x = 0 := by
  by_cases hne : (tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ)).Nonempty
  · obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := ψ.hasCompactSupport.exists_isMaxOn hne
      continuous_norm.continuousOn
    have hx₀_lt : ‖x₀‖ < R := mem_radialBall_iff.mp (ψ.tsupport_subset hx₀_mem)
    refine ⟨(‖x₀‖ + R) / 2, ⟨by linarith [norm_nonneg x₀], by linarith⟩, fun x hx ↦ ?_⟩
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hle : ‖x‖ ≤ ‖x₀‖ := hx₀_max hmem
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨R / 2, ⟨half_pos hR, half_lt_self hR⟩, fun x _ ↦ ?_⟩
    exact image_eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty x)

private lemma exists_radialAvg_of_testFunction {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (ψ : 𝓓(radialBall n R, ℝ)) :
    ∃ (Φ Φ' : ℝ → ℝ) (v_rad : RadialH10 n R),
      (∀ r : ℝ, HasDerivAt Φ (Φ' r) r) ∧
      Continuous Φ' ∧
      Φ' 0 = 0 ∧
      (∀ r : ℝ,
        Φ r = (sphereArea n)⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n)))
            ∂volume.toSphere) ∧
      (∀ r : ℝ,
        Φ' r = (sphereArea n)⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n)))
            (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere) ∧
      (TauCeti.W1p.value (RadialH10.subtypeL n R v_rad :
          TauCeti.W1p volume (radialBall n R) 2) =ᵐ[
            volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ Φ ‖x‖) ∧
      (radialGradL n R v_rad =ᵐ[
            volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ Φ' ‖x‖ • (‖x‖⁻¹ • x)) := by
  have := nontrivial_euclidean n (by omega)
  let μs : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let Φ : ℝ → ℝ := fun r ↦
    (sphereArea n)⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ψ (r • (θ : EuclideanSpace ℝ (Fin n))) ∂μs
  let Φ' : ℝ → ℝ := fun r ↦
    (sphereArea n)⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
        (r • (θ : EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n)) ∂μs
  obtain ⟨B, hB_ball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
      ((ψ.contDiff.continuous_fderiv (by simp)).continuousOn)
  have hB : ∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ B :=
      fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · exact hB_ball x hx
    · have hzero : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
          (ε := R)).isOpen_compl.mem_nhds hx] with y hy
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ?_
        exact mem_closedBall_zero_iff.mpr (mem_radialBall_iff.mp (ψ.tsupport_subset hmem)).le
      rw [hzero.fderiv_eq,
        show (0 : EuclideanSpace ℝ (Fin n) → ℝ) = Function.const _ 0 from rfl,
        fderiv_const, Pi.zero_apply, norm_zero]
      exact (norm_nonneg _).trans (hB_ball 0 (mem_closedBall_self hR.le))
  have hderiv_raw : ∀ r : ℝ,
      HasDerivAt (fun s : ℝ ↦
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ψ (s • (θ : EuclideanSpace ℝ (Fin n))) ∂μs)
        (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n)))
            (θ : EuclideanSpace ℝ (Fin n)) ∂μs) r := by
    intro r
    have hcont_F : ∀ s : ℝ, AEStronglyMeasurable
        (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (s • (θ : EuclideanSpace ℝ (Fin n)))) μs :=
        fun s ↦ by
      have hc : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          s • (θ : EuclideanSpace ℝ (Fin n)) :=
        (continuous_const : Continuous fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ s).smul
          continuous_subtype_val
      exact (ψ.continuous.comp hc).aestronglyMeasurable
    have hF_int : Integrable
        (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n)))) μs := by
      have hc : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n))) :=
        ψ.continuous.comp
          ((continuous_const : Continuous fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ r).smul
            continuous_subtype_val)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF'_meas : AEStronglyMeasurable
        (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n)))
            (θ : EuclideanSpace ℝ (Fin n))) μs := by
      have hc1 : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n))) :=
        (ψ.contDiff.continuous_fderiv (by simp)).comp
          ((continuous_const : Continuous fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ r).smul
            continuous_subtype_val)
      exact (hc1.clm_apply continuous_subtype_val).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (s • (θ : EuclideanSpace ℝ (Fin n))))
      (F' := fun s (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (s • (θ : EuclideanSpace ℝ (Fin n)))
          (θ : EuclideanSpace ℝ (Fin n)))
      (s := Set.univ) Filter.univ_mem (Eventually.of_forall hcont_F) hF_int hF'_meas
      (ae_of_all _ fun θ s _ ↦ ?_) (integrable_const B) (ae_of_all _ fun θ s _ ↦ ?_)).2
    · calc ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
            (s • (θ : EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n))‖
          ≤ ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
                (s • (θ : EuclideanSpace ℝ (Fin n)))‖ *
              ‖(θ : EuclideanSpace ℝ (Fin n))‖ :=
            (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
              (s • (θ : EuclideanSpace ℝ (Fin n)))).le_opNorm _
        _ = ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
              (s • (θ : EuclideanSpace ℝ (Fin n)))‖ := by
            rw [norm_eq_of_mem_sphere θ, mul_one]
        _ ≤ B := hB (s • (θ : EuclideanSpace ℝ (Fin n)))
    · have hpsi_fd : HasFDerivAt (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
          (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (s • (θ : EuclideanSpace ℝ (Fin n))))
          (s • (θ : EuclideanSpace ℝ (Fin n))) :=
        (ψ.contDiff.differentiable (by simp) _).hasFDerivAt
      have hray : HasDerivAt (fun t : ℝ ↦ t • (θ : EuclideanSpace ℝ (Fin n)))
          (θ : EuclideanSpace ℝ (Fin n)) s :=
        ((hasDerivAt_id s).smul_const (θ : EuclideanSpace ℝ (Fin n))).congr_deriv (one_smul ℝ _)
      exact hpsi_fd.comp_hasDerivAt s hray
  have hΦ_deriv : ∀ r : ℝ, HasDerivAt Φ (Φ' r) r := fun r ↦
    ((hderiv_raw r).const_mul (sphereArea n)⁻¹)
  have hΦ'_cont : Continuous Φ' := by
    refine continuous_const.mul ?_
    refine continuous_of_dominated (bound := fun _ ↦ B) ?_ ?_ (integrable_const B) ?_
    · intro r
      have hc1 : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n))) :=
        (ψ.contDiff.continuous_fderiv (by simp)).comp
          ((continuous_const : Continuous fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ r).smul
            continuous_subtype_val)
      exact (hc1.clm_apply continuous_subtype_val).aestronglyMeasurable
    · intro r
      refine ae_of_all _ fun θ ↦ ?_
      calc ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
            (r • (θ : EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n))‖
          ≤ ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
                (r • (θ : EuclideanSpace ℝ (Fin n)))‖ *
              ‖(θ : EuclideanSpace ℝ (Fin n))‖ :=
            (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
              (r • (θ : EuclideanSpace ℝ (Fin n)))).le_opNorm _
        _ = ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
              (r • (θ : EuclideanSpace ℝ (Fin n)))‖ := by
            rw [norm_eq_of_mem_sphere θ, mul_one]
        _ ≤ B := hB _
    · refine ae_of_all _ fun θ ↦ ?_
      have hc1 : Continuous fun r : ℝ ↦
          fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n))) :=
        (ψ.contDiff.continuous_fderiv (by simp)).comp
          (continuous_id.smul
            (continuous_const : Continuous fun _ : ℝ ↦ (θ : EuclideanSpace ℝ (Fin n))))
      exact hc1.clm_apply continuous_const
  have hΦ'_zero : Φ' 0 = 0 := by
    dsimp only [Φ']
    simp only [zero_smul]
    rw [integral_toSphere_linear_eq_zero (by omega)
      (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) 0), mul_zero]
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Φ ‖x‖
  have hF_fderiv_zero : HasFDerivAt F (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    have ho : (fun r : ℝ ↦ Φ r - Φ 0) =o[𝓝 (0 : ℝ)] (fun r ↦ r) := by
      simpa only [sub_zero, smul_zero] using
        hasDerivAt_iff_isLittleO.mp ((hΦ_deriv 0).congr_deriv hΦ'_zero)
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, ← Asymptotics.isLittleO_norm_right]
    have hnorm_tend : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero] using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n))
    have hcomp := ho.comp_tendsto hnorm_tend
    refine hcomp.congr' (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun y ↦ rfl)
    simp only [F, norm_zero, zero_add, zero_apply, sub_zero, Function.comp_apply]
  have hF_grad : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      HasGradientAt F (Φ' ‖x‖ • (‖x‖⁻¹ • x)) x := fun x hx ↦
    (hΦ_deriv ‖x‖).comp_hasGradientAt (hasGradientAt_norm_of_ne_zero' hx)
  have hF_diff : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ F x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · exact hF_fderiv_zero.differentiableAt
    · exact (hF_grad x hx).hasFDerivAt.differentiableAt
  have hF_fderiv_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      fderiv ℝ F x = if x = 0 then 0 else innerSL ℝ (Φ' ‖x‖ • (‖x‖⁻¹ • x)) := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [↓reduceIte, hF_fderiv_zero.fderiv]
    · simp only [hx, ↓reduceIte]
      exact (hF_grad x hx).hasFDerivAt.fderiv
  have hF_fderiv_cont : Continuous (fderiv ℝ F) := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : fderiv ℝ F 0 = 0 := by simp only [hF_fderiv_eq 0, ↓reduceIte]
      rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
      have hzero : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ |Φ' ‖y‖|) (𝓝 0) (𝓝 0) := by
        have ht := ((hΦ'_cont.abs).comp continuous_norm).tendsto (0 : EuclideanSpace ℝ (Fin n))
        change Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ |Φ' ‖y‖|) (𝓝 0)
          (𝓝 |Φ' ‖(0 : EuclideanSpace ℝ (Fin n))‖|) at ht
        rwa [norm_zero, hΦ'_zero, abs_zero] at ht
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hzero
      rw [sub_zero, hF_fderiv_eq y]
      split_ifs with hy
      · simp
      · rw [show (innerSL ℝ (Φ' ‖y‖ • (‖y‖⁻¹ • y))) =
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (Φ' ‖y‖ • (‖y‖⁻¹ • y))
          from rfl, LinearIsometryEquiv.norm_map, norm_smul, norm_smul, Real.norm_eq_abs,
          norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hy).ne', mul_one]
    · have hcongr : fderiv ℝ F =ᶠ[𝓝 x] fun y ↦ innerSL ℝ (Φ' ‖y‖ • (‖y‖⁻¹ • y)) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
        rw [hF_fderiv_eq y]
        split_ifs with hy0
        · exact absurd hy0 hy
        · rfl
      refine ContinuousAt.congr_of_eventuallyEq ?_ hcongr
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.continuousAt.comp
        (((hΦ'_cont.comp continuous_norm).continuousAt).smul
          ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul
            continuousAt_id))
  obtain ⟨R₁, hR₁, hψ_zero⟩ := exists_radius_lt_of_tsupport_subset_ball hR ψ
  have hF_zero_out : ∀ x : EuclideanSpace ℝ (Fin n), R₁ ≤ ‖x‖ → F x = 0 := fun x hx ↦ by
    dsimp only [F, Φ]
    have hint0 : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (‖x‖ • (θ : EuclideanSpace ℝ (Fin n))) ∂μs = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun θ ↦ hψ_zero _ ?_)
      rwa [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
    rw [hint0, mul_zero]
  have hF_cpt : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁) fun x hx ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra hlt; exact hx (hF_zero_out x (not_le.mp hlt).le)
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF_diff x).continuousAt
  have hgrad_def : ∀ x : EuclideanSpace ℝ (Fin n),
      ∇ F x = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ F x) :=
    fun _ ↦ rfl
  have hgrad_cont : Continuous (∇ F) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hF_fderiv_cont
  have hgrad_cpt : HasCompactSupport (∇ F) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    apply hx
    have hgt : R₁ < ‖x‖ := not_le.mp hlt
    have hev : F =ᶠ[𝓝 x] 0 := by
      filter_upwards [(continuous_norm.isOpen_preimage (Ioi R₁) isOpen_Ioi).mem_nhds hgt]
        with y hy
      exact hF_zero_out y (le_of_lt hy)
    rw [hgrad_def, hev.fderiv_eq]
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x) = 0
    rw [fderiv_const_apply, map_zero]
  have hF_mem : MemLp F 2 (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hF_cont.memLp_of_hasCompactSupport hF_cpt).restrict _
  have hG_mem :
      MemLp (∇ F) 2 (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hgrad_cont.memLp_of_hasCompactSupport hgrad_cpt).restrict _
  have hweak : TauCeti.HasWeakFDerivOn volume (radialBall n R) F (fderiv ℝ F) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hF_fderiv_cont.locallyIntegrable (μ := volume)).locallyIntegrableOn (radialBall n R))
      fun x _ ↦ hF_diff x
  have hweak_grad : TauCeti.HasWeakFDerivOn volume (radialBall n R) (hF_mem.toLp F)
      (fun x ↦ innerSL ℝ ((hG_mem.toLp (∇ F)) x)) :=
    ((hweak.congr_ae hF_mem.coeFn_toLp.symm).congr_ae_deriv
      (hG_mem.coeFn_toLp.mono fun x hx ↦ by
        dsimp only
        rw [hx, hgrad_def]
        exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply
          (fderiv ℝ F x)).symm))
  let v_w1p : TauCeti.W1p volume (radialBall n R) 2 :=
    TauCeti.W1p.mk (hF_mem.toLp F) (hG_mem.toLp (∇ F)) hweak_grad
  have hv_val_ae : (TauCeti.W1p.value v_w1p : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ Φ ‖x‖ := by
    rw [TauCeti.W1p.value_mk]; exact hF_mem.coeFn_toLp
  have hv_mem0 : v_w1p ∈ TauCeti.w1p0Submodule volume (radialBall n R) 2 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁)
      (fun x hx ↦ mem_radialBall_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hR₁.2)) ?_
    filter_upwards [hv_val_ae] with x hx hnx
    rw [hx]
    refine hF_zero_out x ?_
    rw [mem_closedBall_zero_iff] at hnx
    exact le_of_not_ge hnx
  let v_w1p0 :
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 :=
    ⟨v_w1p, hv_mem0⟩
  have hv_rad_mem : v_w1p0 ∈ radialH10Submodule n R := by
    rw [radialH10Submodule_def, ClosedSubmodule.mem_comap, TauCeti.W1p0.valueL_apply,
      mem_radialLpSubspace_iff_exists_radial_ae (by omega)]
    exact ⟨Φ, hv_val_ae⟩
  let v_rad : RadialH10 n R := ⟨v_w1p0, hv_rad_mem⟩
  have hv_grad_ae :
      (radialGradL n R v_rad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ Φ' ‖x‖ • (‖x‖⁻¹ • x) := by
    rw [radialGradL_apply, show ((v_rad : TauCeti.W1p0 volume (radialBall n R) 2) :
      TauCeti.W1p volume (radialBall n R) 2) = v_w1p from rfl, TauCeti.W1p.gradient_mk]
    have hne : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp [measure_singleton (0 : EuclideanSpace ℝ (Fin n))]
    filter_upwards [hG_mem.coeFn_toLp,
      ae_restrict_of_ae (s := (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) hne]
      with x hx hx0
    rw [hx, hgrad_def, hF_fderiv_eq x]
    split_ifs with h
    · exact absurd h hx0
    · exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply _
  have hv_val_ae' : TauCeti.W1p.value (RadialH10.subtypeL n R v_rad :
      TauCeti.W1p volume (radialBall n R) 2) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ Φ ‖x‖ := by
    rw [RadialH10.subtypeL_apply]; exact hv_val_ae
  exact ⟨Φ, Φ', v_rad, hΦ_deriv, hΦ'_cont, hΦ'_zero, fun _ ↦ rfl, fun _ ↦ rfl,
    hv_val_ae', hv_grad_ae⟩

private def testFunW1p0 {n : ℕ} {R : ℝ} (ψ : 𝓓(radialBall n R, ℝ)) :
    TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 :=
  ⟨TauCeti.W1p.ofTestFunctionₗ volume (radialBall n R) 2 ψ,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩

private lemma radialValL_ae_subtypeL {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (u : RadialH10 n R) :
    (TauCeti.W1p.value (RadialH10.subtypeL n R u : TauCeti.W1p volume (radialBall n R) 2) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ radialValL n R hn u ‖x‖ := by
  rw [RadialH10.subtypeL_apply]
  exact radialValL_ae u

private lemma radialGradL_eq_gradient_subtypeL {n : ℕ} {R : ℝ} (u : RadialH10 n R) :
    radialGradL n R u =
      TauCeti.W1p.gradient (RadialH10.subtypeL n R u : TauCeti.W1p volume (radialBall n R) 2) := by
  rw [radialGradL_apply, RadialH10.subtypeL_apply]

private lemma polar_ray_integral_eq {n : ℕ} {R : ℝ} (hn : 2 ≤ n)
    (g : ℝ → ℝ) (ψ : 𝓓(radialBall n R, ℝ)) (Φ : ℝ → ℝ)
    (hΦ : ∀ r : ℝ, Φ r = (sphereArea n)⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere)
    (hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖ * ψ x) (radialBall n R) volume)
    (hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖ * Φ ‖x‖) (radialBall n R)
      volume) :
    ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), g ‖x‖ * ψ x =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), g ‖x‖ * Φ ‖x‖ := by
  have := nontrivial_euclidean n (by omega)
  rw [coe_radialBall, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint1,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint2]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hnorm : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ = s := fun θ ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
  have h1 : (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      g ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ *
        (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (s • (θ : EuclideanSpace ℝ (Fin n)))
      ∂volume.toSphere) = g s * (sphereArea n * Φ s) := by
    simp_rw [hnorm, integral_const_mul, hΦ s]
    have hspos : 0 < sphereArea n := sphereArea_pos (by omega)
    field_simp [hspos.ne']
  have h2 : (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      g ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ *
        Φ ‖s • (θ : EuclideanSpace ℝ (Fin n))‖
      ∂volume.toSphere) = g s * (sphereArea n * Φ s) := by
    simp_rw [hnorm, integral_const, smul_eq_mul, ← sphereArea_def]
    ring
  rw [h1, h2]

private lemma radialTestAvg_inner_value {n : ℕ} (hn : 2 ≤ n) (R : ℝ)
    (w : RadialH10 n R) (ψ : 𝓓(radialBall n R, ℝ))
    (Φ : ℝ → ℝ) (v_rad : RadialH10 n R)
    (hΦ : ∀ r : ℝ, Φ r = (sphereArea n)⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere)
    (hv_val_ae : TauCeti.W1p.value (RadialH10.subtypeL n R v_rad :
        TauCeti.W1p volume (radialBall n R) 2) =ᵐ[
          volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ Φ ‖x‖) :
    ⟪TauCeti.W1p.value (RadialH10.subtypeL n R w : TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.value (testFunW1p0 ψ : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ =
      ⟪TauCeti.W1p.value (RadialH10.subtypeL n R w : TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.value (RadialH10.subtypeL n R v_rad :
          TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ := by
  have := nontrivial_euclidean n (by omega)
  let w₀ := RadialH10.subtypeL n R w
  let v₀ := RadialH10.subtypeL n R v_rad
  let ψ₀ := testFunW1p0 ψ
  let y : Lp ℝ 2 (radialMeasure n R) := radialValL n R (by omega) w
  have hw_val_ae := radialValL_ae_subtypeL (by omega) w
  have hψ_val_ae : (TauCeti.W1p.value (ψ₀ : TauCeti.W1p volume (radialBall n R) 2) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ ψ x :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := radialBall n R) (p := 2) ψ
  have hintψ : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ y ‖x‖ * ψ x)
      (radialBall n R) volume := by
    refine (integrable_congr ?_).mpr
      ((Lp.memLp (TauCeti.W1p.value (w₀ : TauCeti.W1p volume (radialBall n R) 2))).integrable_mul
        (Lp.memLp (TauCeti.W1p.value (ψ₀ : TauCeti.W1p volume (radialBall n R) 2))))
    filter_upwards [hw_val_ae, hψ_val_ae] with x hx1 hx2
    simp only [Pi.mul_apply]; rw [hx1, hx2]
  have hintΦ : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ y ‖x‖ * Φ ‖x‖)
      (radialBall n R) volume := by
    refine (integrable_congr ?_).mpr
      ((Lp.memLp (TauCeti.W1p.value (w₀ : TauCeti.W1p volume (radialBall n R) 2))).integrable_mul
        (Lp.memLp (TauCeti.W1p.value (v₀ : TauCeti.W1p volume (radialBall n R) 2))))
    filter_upwards [hw_val_ae, hv_val_ae] with x hx1 hx2
    simp only [Pi.mul_apply]; rw [hx1, hx2]
  have h1 := TauCeti.W1p.inner_value_eq_setIntegral
    (w₀ : TauCeti.W1p volume (radialBall n R) 2)
    (ψ₀ : TauCeti.W1p volume (radialBall n R) 2)
  have h2 := TauCeti.W1p.inner_value_eq_setIntegral
    (w₀ : TauCeti.W1p volume (radialBall n R) 2)
    (v₀ : TauCeti.W1p volume (radialBall n R) 2)
  have heq1 : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      TauCeti.W1p.value (w₀ : TauCeti.W1p volume (radialBall n R) 2) x *
        TauCeti.W1p.value (ψ₀ : TauCeti.W1p volume (radialBall n R) 2) x =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), y ‖x‖ * ψ x :=
    integral_congr_ae (by filter_upwards [hw_val_ae, hψ_val_ae] with x ha hb; rw [ha, hb])
  have heq2 : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), y ‖x‖ * ψ x =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), y ‖x‖ * Φ ‖x‖ :=
    polar_ray_integral_eq hn y ψ Φ hΦ hintψ hintΦ
  have heq3 : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), y ‖x‖ * Φ ‖x‖ =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        TauCeti.W1p.value (w₀ : TauCeti.W1p volume (radialBall n R) 2) x *
          TauCeti.W1p.value (v₀ : TauCeti.W1p volume (radialBall n R) 2) x :=
    integral_congr_ae (by filter_upwards [hw_val_ae, hv_val_ae] with x ha hb; rw [ha, hb])
  exact h1.trans (heq1.trans (heq2.trans (heq3.trans h2.symm)))

private lemma radialTestAvg_integral_potential {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (w : RadialH10 n R) (ψ : 𝓓(radialBall n R, ℝ))
    (Φ : ℝ → ℝ) (v_rad : RadialH10 n R)
    (hΦ : ∀ r : ℝ, Φ r = (sphereArea n)⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere)
    (hv_val_ae : TauCeti.W1p.value (RadialH10.subtypeL n R v_rad :
        TauCeti.W1p volume (radialBall n R) 2) =ᵐ[
          volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ Φ ‖x‖) :
    ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value (RadialH10.subtypeL n R w :
              TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (testFunW1p0 ψ : TauCeti.W1p volume (radialBall n R) 2) x) =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value (RadialH10.subtypeL n R w :
              TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (RadialH10.subtypeL n R v_rad :
              TauCeti.W1p volume (radialBall n R) 2) x) := by
  have := nontrivial_euclidean n (by omega)
  let Q := radialLpEmbed n R p (by omega) q
  let w₀ := RadialH10.subtypeL n R w
  let v₀ := RadialH10.subtypeL n R v_rad
  let ψ₀ := testFunW1p0 ψ
  let y : Lp ℝ 2 (radialMeasure n R) := radialValL n R (by omega) w
  have hQ_ae : (Q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ q ‖x‖ :=
    radialLpEmbed_ae (n := n) (R := R) (p := p) (by omega) q
  have hw_val_ae := radialValL_ae_subtypeL (n := n) (R := R) (by omega) w
  have hψ_val_ae : (TauCeti.W1p.value (ψ₀ : TauCeti.W1p volume (radialBall n R) 2) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ ψ x :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := radialBall n R) (p := 2) ψ
  have hintψ : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (q ‖x‖ * y ‖x‖) * ψ x)
      (radialBall n R) volume := by
    refine (integrable_congr ?_).mpr (integrable_ball_potential_mul hn hR hp hpn Q w₀ ψ₀)
    filter_upwards [hQ_ae, hw_val_ae, hψ_val_ae] with x h1 h2 h3
    rw [h1, h2, h3, mul_assoc]
  have hintΦ : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (q ‖x‖ * y ‖x‖) * Φ ‖x‖)
      (radialBall n R) volume := by
    refine (integrable_congr ?_).mpr (integrable_ball_potential_mul hn hR hp hpn Q w₀ v₀)
    filter_upwards [hQ_ae, hw_val_ae, hv_val_ae] with x h1 h2 h3
    rw [h1, h2, h3, mul_assoc]
  have heq1 : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (TauCeti.W1p.value (w₀ : TauCeti.W1p volume (radialBall n R) 2) x *
          TauCeti.W1p.value (ψ₀ : TauCeti.W1p volume (radialBall n R) 2) x) =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), (q ‖x‖ * y ‖x‖) * ψ x :=
    integral_congr_ae (by
      filter_upwards [hQ_ae, hw_val_ae, hψ_val_ae] with x h1 h2 h3
      rw [h1, h2, h3, mul_assoc])
  have heq2 := polar_ray_integral_eq hn (fun r ↦ q r * y r) ψ Φ hΦ hintψ hintΦ
  have heq3 : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))), (q ‖x‖ * y ‖x‖) * Φ ‖x‖ =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value (w₀ : TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (v₀ : TauCeti.W1p volume (radialBall n R) 2) x) :=
    integral_congr_ae (by
      filter_upwards [hQ_ae, hw_val_ae, hv_val_ae] with x h1 h2 h3
      rw [h1, h2, h3, mul_assoc])
  exact heq1.trans (heq2.trans heq3)

private lemma radialTestAvg_inner_gradient {n : ℕ} (hn : 2 ≤ n) (R : ℝ)
    (w : RadialH10 n R) (ψ : 𝓓(radialBall n R, ℝ))
    (Φ' : ℝ → ℝ) (v_rad : RadialH10 n R)
    (hΦ' : ∀ r : ℝ, Φ' r = (sphereArea n)⁻¹ * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin n)))
        (θ : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere)
    (hv_grad_ae : radialGradL n R v_rad =ᵐ[
          volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ Φ' ‖x‖ • (‖x‖⁻¹ • x)) :
    ⟪TauCeti.W1p.gradient (RadialH10.subtypeL n R w : TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.gradient (testFunW1p0 ψ : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ =
      ⟪TauCeti.W1p.gradient (RadialH10.subtypeL n R w : TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.gradient (RadialH10.subtypeL n R v_rad :
          TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ := by
  have := nontrivial_euclidean n (by omega)
  let w₀ := RadialH10.subtypeL n R w
  let v₀ := RadialH10.subtypeL n R v_rad
  let ψ₀ := testFunW1p0 ψ
  let y' : Lp ℝ 2 (radialMeasure n R) := radialDerivL n R (by omega) w
  have hw_grad_ae : (TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume (radialBall n R) 2) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ y' ‖x‖ • (‖x‖⁻¹ • x) := by
    rw [← radialGradL_eq_gradient_subtypeL w]
    exact radialGradL_ae (hn := by omega) w
  have hv_grad_ae' : (TauCeti.W1p.gradient (v₀ : TauCeti.W1p volume (radialBall n R) 2) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ Φ' ‖x‖ • (‖x‖⁻¹ • x) := by
    rw [← radialGradL_eq_gradient_subtypeL v_rad]
    exact hv_grad_ae
  have hψ_grad_ae :
      (TauCeti.W1p.gradient (ψ₀ : TauCeti.W1p volume (radialBall n R) 2) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    change TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (radialBall n R) 2 ψ) =ᵐ[_] _
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := radialBall n R) 2 ψ
  have hintψ_raw : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      ⟪y' ‖x‖ • (‖x‖⁻¹ • x), ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)
      (radialBall n R) volume := by
    refine (integrable_congr ?_).mpr
      (L2.integrable_inner (TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume (radialBall n R) 2))
        (TauCeti.W1p.gradient (ψ₀ : TauCeti.W1p volume (radialBall n R) 2)))
    filter_upwards [hw_grad_ae, hψ_grad_ae] with x h1 h2
    rw [h1, h2]
  have hintΦ_raw : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      ⟪y' ‖x‖ • (‖x‖⁻¹ • x), Φ' ‖x‖ • (‖x‖⁻¹ • x)⟫_ℝ) (radialBall n R) volume := by
    refine (integrable_congr ?_).mpr
      (L2.integrable_inner (TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume (radialBall n R) 2))
        (TauCeti.W1p.gradient (v₀ : TauCeti.W1p volume (radialBall n R) 2)))
    filter_upwards [hw_grad_ae, hv_grad_ae'] with x h1 h2
    rw [h1, h2]
  have hpol : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ⟪y' ‖x‖ • (‖x‖⁻¹ • x), ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ⟪y' ‖x‖ • (‖x‖⁻¹ • x), Φ' ‖x‖ • (‖x‖⁻¹ • x)⟫_ℝ := by
    rw [coe_radialBall, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hintψ_raw,
      TauCeti.setIntegral_ball_zero_eq_integral_Ioo hintΦ_raw]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hnorm : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ = s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    have hdir : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (s • (θ : EuclideanSpace ℝ (Fin n))) =
          (θ : EuclideanSpace ℝ (Fin n)) := fun θ ↦ by
      rw [hnorm θ, smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul]
    have h1 : (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ⟪y' ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ •
              (‖s • (θ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (s • (θ : EuclideanSpace ℝ (Fin n)))),
            ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
              (s • (θ : EuclideanSpace ℝ (Fin n)))⟫_ℝ ∂volume.toSphere) =
        y' s * (sphereArea n * Φ' s) := by
      have heq_f : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ⟪y' ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ •
              (‖s • (θ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (s • (θ : EuclideanSpace ℝ (Fin n)))),
            ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (s • (θ : EuclideanSpace ℝ (Fin n)))⟫_ℝ =
          y' s * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
            (s • (θ : EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n)) := fun θ ↦ by
        rw [hdir θ, hnorm θ, real_inner_smul_left, real_inner_comm, inner_gradient_left]
      simp_rw [heq_f, integral_const_mul, hΦ' s]
      have hspos : 0 < sphereArea n := sphereArea_pos (by omega)
      field_simp [hspos.ne']
    have h2 : (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ⟪y' ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ •
              (‖s • (θ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (s • (θ : EuclideanSpace ℝ (Fin n)))),
            Φ' ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ •
              (‖s • (θ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (s • (θ : EuclideanSpace ℝ (Fin n))))⟫_ℝ
            ∂volume.toSphere) =
        y' s * (sphereArea n * Φ' s) := by
      have heq_f : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ⟪y' ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ •
              (‖s • (θ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (s • (θ : EuclideanSpace ℝ (Fin n)))),
            Φ' ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ •
              (‖s • (θ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (s • (θ : EuclideanSpace ℝ (Fin n))))⟫_ℝ =
            y' s * Φ' s := fun θ ↦ by
        rw [hdir θ, hnorm θ, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ, one_pow, mul_one]
      simp_rw [heq_f, integral_const, smul_eq_mul, ← sphereArea_def]
      ring
    rw [h1, h2]
  have hg1 := inner_gradient_eq_setIntegral
    (w₀ : TauCeti.W1p volume (radialBall n R) 2)
    (ψ₀ : TauCeti.W1p volume (radialBall n R) 2)
  have hg2 := inner_gradient_eq_setIntegral
    (w₀ : TauCeti.W1p volume (radialBall n R) 2)
    (v₀ : TauCeti.W1p volume (radialBall n R) 2)
  have heq1 : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      ⟪TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume (radialBall n R) 2) x,
        TauCeti.W1p.gradient (ψ₀ : TauCeti.W1p volume (radialBall n R) 2) x⟫_ℝ =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ⟪y' ‖x‖ • (‖x‖⁻¹ • x), ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ :=
    integral_congr_ae (by filter_upwards [hw_grad_ae, hψ_grad_ae] with x ha hb; rw [ha, hb])
  have heq3 : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      ⟪y' ‖x‖ • (‖x‖⁻¹ • x), Φ' ‖x‖ • (‖x‖⁻¹ • x)⟫_ℝ =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        ⟪TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume (radialBall n R) 2) x,
          TauCeti.W1p.gradient (v₀ : TauCeti.W1p volume (radialBall n R) 2) x⟫_ℝ :=
    integral_congr_ae (by filter_upwards [hw_grad_ae, hv_grad_ae'] with x ha hb; rw [ha, hb])
  exact hg1.trans (heq1.trans (hpol.trans (heq3.trans hg2.symm)))

private lemma forall_w1p0_eq_of_forall_testFunction {n : ℕ} {R : ℝ}
    (f₁ f₂ : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 → ℝ)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hψ : ∀ ψ : 𝓓(radialBall n R, ℝ), f₁ (testFunW1p0 ψ) = f₂ (testFunW1p0 ψ))
    (v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    f₁ v = f₂ v := by
  let eqSub : Set (TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :=
    {w | f₁ w = f₂ w}
  let s : Set (TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :=
    Subtype.val '' eqSub
  have hs_closed : IsClosed s :=
    (TauCeti.w1p0Submodule volume (radialBall n R)
      2).isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_eq hf₁ hf₂)
  have hv_mem : (v : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) ∈
      s :=
    TauCeti.w1p0Submodule_subset_of_isClosed hs_closed (fun ψ ↦ ⟨testFunW1p0 ψ, hψ ψ, rfl⟩) v.2
  obtain ⟨v', hv', heq⟩ := hv_mem
  have hv_eq : v' = v := Subtype.ext heq
  rw [hv_eq] at hv'
  exact hv'

private lemma ball_testFunction_eq_radialProj_identities {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (u : RadialH10 n R) (ψ : 𝓓(radialBall n R, ℝ)) :
    ⟪TauCeti.W1p.value (RadialH10.subtypeL n R u : TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.value (testFunW1p0 ψ : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ =
      ⟪TauCeti.W1p.value (RadialH10.subtypeL n R u : TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.value (RadialH10.subtypeL n R (radialProj n R (testFunW1p0 ψ)) :
          TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ ∧
    ⟪TauCeti.W1p.gradient (RadialH10.subtypeL n R u : TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.gradient (testFunW1p0 ψ : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ =
      ⟪TauCeti.W1p.gradient (RadialH10.subtypeL n R u : TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.gradient (RadialH10.subtypeL n R (radialProj n R (testFunW1p0 ψ)) :
          TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ ∧
    ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value (RadialH10.subtypeL n R u :
              TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (testFunW1p0 ψ : TauCeti.W1p volume (radialBall n R) 2) x) =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value (RadialH10.subtypeL n R u :
              TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (RadialH10.subtypeL n R (radialProj n R (testFunW1p0 ψ)) :
              TauCeti.W1p volume (radialBall n R) 2) x) := by
  have hex := exists_radialAvg_of_testFunction hn hR ψ
  obtain ⟨Φ, Φ', v_rad, _, _, _, hΦ, hΦ', hv_val_ae, hv_grad_ae⟩ := hex
  have hproj : radialProj n R (testFunW1p0 ψ) = v_rad := by
    apply RadialH10.ext
    refine (radialH10Submodule n R).toSubmodule.eq_starProjection_of_mem_of_inner_eq_zero v_rad.2 ?_
    intro w hw
    let w' : RadialH10 n R := ⟨w, hw⟩
    let w₀ := RadialH10.subtypeL n R w'
    let v₀ := RadialH10.subtypeL n R v_rad
    have h1 := radialTestAvg_inner_value hn R w' ψ Φ v_rad hΦ hv_val_ae
    have h2 := radialTestAvg_inner_gradient hn R w' ψ Φ' v_rad hΦ' hv_grad_ae
    have hw_eq : w = w₀ := (RadialH10.subtypeL_apply w').symm
    have hv_eq : (v_rad : TauCeti.W1p0 volume (radialBall n R) 2) = v₀ :=
      (RadialH10.subtypeL_apply v_rad).symm
    have hin0 : ⟪testFunW1p0 ψ - (v_rad : TauCeti.W1p0 volume (radialBall n R) 2), w⟫_ℝ =
        ⟪testFunW1p0 ψ - v₀, w₀⟫_ℝ :=
      congrArg₂ (fun x y : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (radialBall n R) 2 ↦ ⟪testFunW1p0 ψ - x, y⟫_ℝ) hv_eq hw_eq
    have hva : TauCeti.W1p.value ((testFunW1p0 ψ - v₀ :
          TauCeti.W1p0 volume (radialBall n R) 2) :
          TauCeti.W1p volume (radialBall n R) 2) =
        TauCeti.W1p.value (testFunW1p0 ψ : TauCeti.W1p volume (radialBall n R) 2) -
          TauCeti.W1p.value (v₀ : TauCeti.W1p volume (radialBall n R) 2) := by
      simp only [Submodule.coe_sub, ← TauCeti.W1p.valueL_apply, map_sub]
    have hga : TauCeti.W1p.gradient ((testFunW1p0 ψ - v₀ :
          TauCeti.W1p0 volume (radialBall n R) 2) :
          TauCeti.W1p volume (radialBall n R) 2) =
        TauCeti.W1p.gradient (testFunW1p0 ψ : TauCeti.W1p volume (radialBall n R) 2) -
          TauCeti.W1p.gradient (v₀ : TauCeti.W1p volume (radialBall n R) 2) := by
      simp only [Submodule.coe_sub, ← TauCeti.W1p.gradientL_apply, map_sub]
    have hv1 : ⟪TauCeti.W1p.value ((testFunW1p0 ψ - v₀ :
          TauCeti.W1p0 volume (radialBall n R) 2) :
          TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.value (w₀ : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ =
        ⟪TauCeti.W1p.value (w₀ : TauCeti.W1p volume (radialBall n R) 2),
          TauCeti.W1p.value (testFunW1p0 ψ : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ -
        ⟪TauCeti.W1p.value (w₀ : TauCeti.W1p volume (radialBall n R) 2),
          TauCeti.W1p.value (v₀ : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ := by
      rw [hva, inner_sub_left]
      exact congrArg₂ (· - ·) (real_inner_comm _ _) (real_inner_comm _ _)
    have hg1 : ⟪TauCeti.W1p.gradient ((testFunW1p0 ψ - v₀ :
          TauCeti.W1p0 volume (radialBall n R) 2) :
          TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ =
        ⟪TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume (radialBall n R) 2),
          TauCeti.W1p.gradient (testFunW1p0 ψ : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ -
        ⟪TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume (radialBall n R) 2),
          TauCeti.W1p.gradient (v₀ : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ := by
      rw [hga, inner_sub_left]
      exact congrArg₂ (· - ·) (real_inner_comm _ _) (real_inner_comm _ _)
    linarith [hin0, inner_w1p0_eq (testFunW1p0 ψ - v₀) w₀, hv1, hg1, h1, h2]
  exact ⟨(radialTestAvg_inner_value hn R u ψ Φ v_rad hΦ hv_val_ae).trans
      (congrArg (fun x : RadialH10 n R ↦
        ⟪TauCeti.W1p.value (RadialH10.subtypeL n R u : TauCeti.W1p volume (radialBall n R) 2),
          TauCeti.W1p.value (RadialH10.subtypeL n R x :
            TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ) hproj.symm),
    (radialTestAvg_inner_gradient hn R u ψ Φ' v_rad hΦ' hv_grad_ae).trans
      (congrArg (fun x : RadialH10 n R ↦
        ⟪TauCeti.W1p.gradient (RadialH10.subtypeL n R u : TauCeti.W1p volume (radialBall n R) 2),
          TauCeti.W1p.gradient (RadialH10.subtypeL n R x :
            TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ) hproj.symm),
    (radialTestAvg_integral_potential hn hR hp hpn q u ψ Φ v_rad hΦ hv_val_ae).trans
      (congrArg (fun x : RadialH10 n R ↦
        ∫ t in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) t *
            (TauCeti.W1p.value (RadialH10.subtypeL n R u :
                TauCeti.W1p volume (radialBall n R) 2) t *
              TauCeti.W1p.value (RadialH10.subtypeL n R x :
                TauCeti.W1p volume (radialBall n R) 2) t)) hproj.symm)⟩

/-- **Value inner product reduction on `H^1_0(B_R)`**: for `u : RadialH10 n R` and every
`v : TauCeti.W1p0 volume (radialBall n R) 2`, pairing against `v` equals pairing against
`radialProj n R v` (hence `|S^{n-1}| ⟪radialValL u, radialValL (radialProj n R v)⟫_ℝ`). -/
theorem ball_inner_value_eq_radialProj {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (_q : Lp ℝ p (radialMeasure n R)) (u : RadialH10 n R)
    (v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    ⟪TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ =
      sphereArea n *
        ⟪radialValL n R (by omega) u, radialValL n R (by omega) (radialProj n R v)⟫_ℝ := by
  let uVal := TauCeti.W1p.value (RadialH10.subtypeL n R u : TauCeti.W1p volume (radialBall n R) 2)
  let f₁ :
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 → ℝ :=
    fun w ↦ ⟪uVal, TauCeti.W1p.value (w : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ
  let f₂ :
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 → ℝ :=
    fun w ↦ f₁ (RadialH10.subtypeL n R (radialProj n R w))
  have hf₁ : Continuous f₁ := by
    have hfun : f₁ = fun w ↦ ⟪uVal, TauCeti.W1p0.valueL w⟫_ℝ := by
      ext w; simp only [f₁, TauCeti.W1p0.valueL_apply]
    rw [hfun]
    exact continuous_const.inner TauCeti.W1p0.valueL.continuous
  have hf₂ : Continuous f₂ :=
    hf₁.comp ((RadialH10.subtypeL n R).continuous.comp (radialProj n R).continuous)
  have heq : f₁ v = f₂ v :=
    forall_w1p0_eq_of_forall_testFunction f₁ f₂ hf₁ hf₂
      (fun ψ ↦ (ball_testFunction_eq_radialProj_identities hn hR hp hpn _q u ψ).1) v
  have hL : ⟪TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ = f₁ v :=
    congrArg (fun x : TauCeti.W1p0 volume (radialBall n R) 2 ↦
      ⟪TauCeti.W1p.value (x : TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ)
      (RadialH10.subtypeL_apply u).symm
  have hR' : f₂ v = sphereArea n *
      ⟪radialValL n R (by omega) u, radialValL n R (by omega) (radialProj n R v)⟫_ℝ :=
    (congrArg₂ (fun x y : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (radialBall n R) 2 ↦
      ⟪TauCeti.W1p.value (x : TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.value (y : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ)
      (RadialH10.subtypeL_apply u) (RadialH10.subtypeL_apply (radialProj n R v))).trans
      (inner_value_eq_sphereArea_mul_inner_radialValL (hn := by omega) u (radialProj n R v))
  exact hL.trans (heq.trans hR')

/-- **Gradient Dirichlet inner product reduction on `H^1_0(B_R)`**: for `u : RadialH10 n R` and
every `v : TauCeti.W1p0 volume (radialBall n R) 2`,
`⟪∇u, ∇v⟫_ℝ = |S^{n-1}| * radialDirichletForm n R u (radialProj n R v)`. -/
theorem ball_inner_gradient_eq_radialProj {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (_q : Lp ℝ p (radialMeasure n R)) (u : RadialH10 n R)
    (v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    ⟪TauCeti.W1p.gradient ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ =
      sphereArea n * radialDirichletForm n R u (radialProj n R v) := by
  let uGrad := TauCeti.W1p.gradient
    (RadialH10.subtypeL n R u : TauCeti.W1p volume (radialBall n R) 2)
  let gradL : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))) :=
    TauCeti.W1p.gradientL.comp
      (TauCeti.w1p0Submodule volume (radialBall n R) 2).toSubmodule.subtypeL
  let f₁ :
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 → ℝ :=
    fun w ↦ ⟪uGrad, TauCeti.W1p.gradient (w : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ
  let f₂ :
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 → ℝ :=
    fun w ↦ f₁ (RadialH10.subtypeL n R (radialProj n R w))
  have hf₁ : Continuous f₁ := by
    have hfun : f₁ = fun w ↦ ⟪uGrad, gradL w⟫_ℝ := by
      ext w; simp only [f₁, gradL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        TauCeti.W1p.gradientL_apply]
    rw [hfun]
    exact continuous_const.inner gradL.continuous
  have hf₂ : Continuous f₂ :=
    hf₁.comp ((RadialH10.subtypeL n R).continuous.comp (radialProj n R).continuous)
  have heq : f₁ v = f₂ v :=
    forall_w1p0_eq_of_forall_testFunction f₁ f₂ hf₁ hf₂
      (fun ψ ↦ (ball_testFunction_eq_radialProj_identities hn hR hp hpn _q u ψ).2.1) v
  have hL : ⟪TauCeti.W1p.gradient ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ = f₁ v :=
    congrArg (fun x : TauCeti.W1p0 volume (radialBall n R) 2 ↦
      ⟪TauCeti.W1p.gradient (x : TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ)
      (RadialH10.subtypeL_apply u).symm
  have hspos : 0 < sphereArea n := sphereArea_pos (by omega)
  have hR' : f₂ v = ⟪radialGradL n R u, radialGradL n R (radialProj n R v)⟫_ℝ :=
    congrArg₂ (⟪·, ·⟫_ℝ) (radialGradL_eq_gradient_subtypeL u).symm
      (radialGradL_eq_gradient_subtypeL (radialProj n R v)).symm
  have hdir : ⟪radialGradL n R u, radialGradL n R (radialProj n R v)⟫_ℝ =
      sphereArea n * radialDirichletForm n R u (radialProj n R v) := by
    calc ⟪radialGradL n R u, radialGradL n R (radialProj n R v)⟫_ℝ
        = sphereArea n * ((sphereArea n)⁻¹ *
            ⟪radialGradL n R u, radialGradL n R (radialProj n R v)⟫_ℝ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]
      _ = sphereArea n * radialDirichletForm n R u (radialProj n R v) :=
          congrArg (sphereArea n * ·) (radialDirichletForm_def n R u (radialProj n R v)).symm
  exact hL.trans (heq.trans (hR'.trans hdir))

/-- **Potential pairing reduction on `H^1_0(B_R)`**: for radial `Q = radialLpEmbed n R p _ q`,
`u : RadialH10 n R`, and every `v : TauCeti.W1p0 volume (radialBall n R) 2`,
`∫_{B_R} Q (u v) = |S^{n-1}| * radialPotentialForm hn hR hp hpn q u (radialProj n R v)`. -/
theorem ball_potential_eq_radialProj {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (u : RadialH10 n R)
    (v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
              TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x) =
      sphereArea n * radialPotentialForm hn hR hp hpn q u (radialProj n R v) := by
  let Q := radialLpEmbed n R p (by omega) q
  let u₀ := RadialH10.subtypeL n R u
  let L1 := ballPotentialFunctional hn hR hp hpn Q u₀
  let f₁ :
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 → ℝ :=
    fun w ↦ L1 w
  let f₂ :
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2 → ℝ :=
    fun w ↦ L1 (RadialH10.subtypeL n R (radialProj n R w))
  have hf₁ : Continuous f₁ := L1.continuous
  have hf₂ : Continuous f₂ :=
    hf₁.comp ((RadialH10.subtypeL n R).continuous.comp (radialProj n R).continuous)
  have heq : f₁ v = f₂ v :=
    forall_w1p0_eq_of_forall_testFunction f₁ f₂ hf₁ hf₂ (fun ψ ↦ by
      change L1 (testFunW1p0 ψ) = L1 (RadialH10.subtypeL n R (radialProj n R (testFunW1p0 ψ)))
      rw [ballPotentialFunctional_apply, ballPotentialFunctional_apply]
      exact (ball_testFunction_eq_radialProj_identities hn hR hp hpn q u ψ).2.2) v
  have hcongr : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
            TauCeti.W1p volume (radialBall n R) 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x) =
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value (u₀ : TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x) :=
    congrArg (fun u₁ : TauCeti.W1p0 volume (radialBall n R) 2 ↦
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value (u₁ : TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x))
      (RadialH10.subtypeL_apply u).symm
  have hL : ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (TauCeti.W1p.value (u₀ : TauCeti.W1p volume (radialBall n R) 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x) = f₁ v :=
    (ballPotentialFunctional_apply hn hR hp hpn Q u₀ v).symm
  have hR' : f₂ v = ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
      (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (TauCeti.W1p.value (u₀ : TauCeti.W1p volume (radialBall n R) 2) x *
          TauCeti.W1p.value (RadialH10.subtypeL n R (radialProj n R v) :
            TauCeti.W1p volume (radialBall n R) 2) x) :=
    ballPotentialFunctional_apply hn hR hp hpn Q u₀ (RadialH10.subtypeL n R (radialProj n R v))
  have hQ_ae := radialLpEmbed_ae (n := n) (R := R) (p := p) (by omega) q
  have hu_ae := radialValL_ae_subtypeL (n := n) (R := R) (hn := by omega) u
  have hv_ae := radialValL_ae_subtypeL (n := n) (R := R) (hn := by omega) (radialProj n R v)
  have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦ (Q : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (TauCeti.W1p.value (u₀ : TauCeti.W1p volume (radialBall n R) 2) x *
          TauCeti.W1p.value (RadialH10.subtypeL n R (radialProj n R v) :
            TauCeti.W1p volume (radialBall n R) 2) x)) =ᵐ[
      volume.restrict (radialBall n R : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ q ‖x‖ * (radialValL n R (by omega) u ‖x‖ *
        radialValL n R (by omega) (radialProj n R v) ‖x‖) := by
    filter_upwards [hQ_ae, hu_ae, hv_ae] with x h1 h2 h3
    exact congrArg₂ (· * ·) h1 (congrArg₂ (· * ·) h2 h3)
  have hint := (MeasureTheory.integral_congr_ae hae).trans
    (setIntegral_ball_comp_norm_eq (by omega) R
      (fun r ↦ q r * (radialValL n R (by omega) u r *
        radialValL n R (by omega) (radialProj n R v) r)))
  have hform := radialPotentialForm_apply hn hR hp hpn q u (radialProj n R v)
  exact hcongr.trans (hL.trans (heq.trans (hR'.trans (hint.trans
    (congrArg (sphereArea n * ·) hform.symm)))))

/-- **Full-ball Schrödinger bilinear reduction**: for `u : RadialH10 n R` and every
`v : TauCeti.W1p0 volume (radialBall n R) 2`,
`⟪∇u, ∇v⟫_{B_R} + ∫_{B_R} Q u v = |S^{n-1}| * radialForm q u (radialProj n R v)`. -/
theorem ball_schrodingerForm_eq_sphereArea_mul_radialForm {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (u : RadialH10 n R)
    (v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2) :
    ⟪TauCeti.W1p.gradient ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ +
        ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
          (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
                TauCeti.W1p volume (radialBall n R) 2) x *
              TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x) =
      sphereArea n * radialForm hn hR hp hpn q u (radialProj n R v) := by
  have h1 := ball_inner_gradient_eq_radialProj hn hR hp hpn q u v
  have h2 := ball_potential_eq_radialProj hn hR hp hpn q u v
  have h3 := radialForm_apply hn hR hp hpn q u (radialProj n R v)
  have h4 := radialPotentialForm_apply hn hR hp hpn q u (radialProj n R v)
  have hsum := congrArg₂ (· + ·) h1 h2
  have hpot : radialDirichletForm n R u (radialProj n R v) +
      radialPotentialForm hn hR hp hpn q u (radialProj n R v) =
      radialForm hn hR hp hpn q u (radialProj n R v) :=
    (congrArg (radialDirichletForm n R u (radialProj n R v) + ·) h4).trans h3.symm
  exact hsum.trans
    ((mul_add (sphereArea n) _ _).symm.trans (congrArg (sphereArea n * ·) hpot))

/-- **Radial invariance of `-Δ + Q` on `H^1_0(B_R)`**: for any `u ∈ RadialH10 n R` and any
`v ∈ (radialH10Submodule n R).toSubmoduleᗮ`, the Dirichlet pairing, potential pairing, Schrödinger
bilinear form, and `L^2(B_R)` value pairing all vanish. -/
theorem radial_invariance_ball {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (u : RadialH10 n R)
    {v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2}
    (hv : v ∈ (radialH10Submodule n R).toSubmoduleᗮ) :
    ⟪TauCeti.W1p.gradient ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ = 0 ∧
    ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
              TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x) = 0 ∧
    (⟪TauCeti.W1p.gradient ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
          TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ +
      ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
        (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
              TauCeti.W1p volume (radialBall n R) 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x) = 0) ∧
    ⟪TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
        TauCeti.W1p volume (radialBall n R) 2),
      TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ = 0 := by
  have hpv : radialProj n R v = 0 := radialProj_eq_zero_iff.mpr hv
  have h1 := ball_inner_gradient_eq_radialProj hn hR hp hpn q u v
  have h2 := ball_potential_eq_radialProj hn hR hp hpn q u v
  have h3 := ball_schrodingerForm_eq_sphereArea_mul_radialForm hn hR hp hpn q u v
  have h4 := ball_inner_value_eq_radialProj hn hR hp hpn q u v
  have hz1 : sphereArea n * radialDirichletForm n R u (radialProj n R v) = 0 :=
    (congrArg (fun x ↦ sphereArea n * radialDirichletForm n R u x) hpv).trans
      (by simp only [map_zero, mul_zero])
  have hz2 : sphereArea n * radialPotentialForm hn hR hp hpn q u (radialProj n R v) = 0 :=
    (congrArg (fun x ↦ sphereArea n * radialPotentialForm hn hR hp hpn q u x) hpv).trans
      (by simp only [map_zero, mul_zero])
  have hz3 : sphereArea n * radialForm hn hR hp hpn q u (radialProj n R v) = 0 :=
    (congrArg (fun x ↦ sphereArea n * radialForm hn hR hp hpn q u x) hpv).trans
      (by simp only [map_zero, mul_zero])
  have hz4 : sphereArea n *
      ⟪radialValL n R (by omega) u, radialValL n R (by omega) (radialProj n R v)⟫_ℝ = 0 :=
    (congrArg (fun x ↦
      sphereArea n * ⟪radialValL n R (by omega) u, radialValL n R (by omega) x⟫_ℝ) hpv).trans
      (by simp only [map_zero, inner_zero_right, mul_zero])
  exact ⟨h1.trans hz1, h2.trans hz2, h3.trans hz3, h4.trans hz4⟩

/-- **Full-$H^1_0(B_R)$ weak PDE eigenvalue equivalence**: a radial function `u : RadialH10 n R`
solves the weighted 1D weak Sturm--Liouville problem `IsWeakRadialEigenSol hn hR hp hpn q lam u`
iff it satisfies the multidimensional PDE weak eigenvalue equation tested against **all**
`v : TauCeti.W1p0 volume (radialBall n R) 2`. -/
theorem isWeakRadialEigenSol_iff_forall_w1p0 {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (lam : ℝ) (u : RadialH10 n R) :
    (∀ v : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialBall n R) 2,
      ⟪TauCeti.W1p.gradient ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
          TauCeti.W1p volume (radialBall n R) 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ +
          ∫ x in (radialBall n R : Set (EuclideanSpace ℝ (Fin n))),
            (radialLpEmbed n R p (by omega) q : EuclideanSpace ℝ (Fin n) → ℝ) x *
              (TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
                  TauCeti.W1p volume (radialBall n R) 2) x *
                TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2) x) =
        lam * ⟪TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
            TauCeti.W1p volume (radialBall n R) 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ) ↔
      IsWeakRadialEigenSol hn hR hp hpn q lam u := by
  have hspos : 0 < sphereArea n := sphereArea_pos (by omega)
  rw [isWeakRadialEigenSol_iff]
  constructor
  · intro hv w
    have hw := hv (RadialH10.subtypeL n R w)
    have h1 := ball_schrodingerForm_eq_sphereArea_mul_radialForm hn hR hp hpn q u
      (RadialH10.subtypeL n R w)
    have h2 := ball_inner_value_eq_radialProj hn hR hp hpn q u (RadialH10.subtypeL n R w)
    have hproj : radialProj n R (RadialH10.subtypeL n R w) = w :=
      (congrArg (radialProj n R) (RadialH10.subtypeL_apply w)).trans (radialProj_mem_self w)
    have h1' := h1.trans (congrArg (fun x ↦ sphereArea n * radialForm hn hR hp hpn q u x) hproj)
    have h2' := h2.trans (congrArg (fun x ↦
      sphereArea n * ⟪radialValL n R (by omega) u, radialValL n R (by omega) x⟫_ℝ) hproj)
    have hm : sphereArea n * radialForm hn hR hp hpn q u w =
        sphereArea n * (lam * ⟪radialValL n R (by omega) u, radialValL n R (by omega) w⟫_ℝ) := by
      calc sphereArea n * radialForm hn hR hp hpn q u w
          = _ := h1'.symm
        _ = lam * ⟪TauCeti.W1p.value ((u : TauCeti.W1p0 volume (radialBall n R) 2) :
                TauCeti.W1p volume (radialBall n R) 2),
              TauCeti.W1p.value ((RadialH10.subtypeL n R w :
                TauCeti.W1p0 volume (radialBall n R) 2) :
                TauCeti.W1p volume (radialBall n R) 2)⟫_ℝ := hw
        _ = lam * (sphereArea n *
              ⟪radialValL n R (by omega) u, radialValL n R (by omega) w⟫_ℝ) :=
            congrArg (lam * ·) h2'
        _ = sphereArea n * (lam *
              ⟪radialValL n R (by omega) u, radialValL n R (by omega) w⟫_ℝ) := by ring
    exact mul_left_cancel₀ hspos.ne' hm
  · intro hu v
    have h1 := ball_schrodingerForm_eq_sphereArea_mul_radialForm hn hR hp hpn q u v
    have h2 := ball_inner_value_eq_radialProj hn hR hp hpn q u v
    have h3 := congrArg (sphereArea n * ·) (hu (radialProj n R v))
    calc _ = sphereArea n * radialForm hn hR hp hpn q u (radialProj n R v) := h1
      _ = sphereArea n * (lam * ⟪radialValL n R (by omega) u,
            radialValL n R (by omega) (radialProj n R v)⟫_ℝ) := h3
      _ = lam * (sphereArea n * ⟪radialValL n R (by omega) u,
            radialValL n R (by omega) (radialProj n R v)⟫_ℝ) := by ring
      _ = lam * _ := congrArg (lam * ·) h2.symm

end BallRadialInvariance

end Papers.arxiv_2609_16481

end
