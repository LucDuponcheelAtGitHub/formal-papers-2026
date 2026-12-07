module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22189.LaminarGrowth
public import Papers.arxiv_2610_22189.SmallGainStability

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Small-Gain Stability, Input-to-State Stability, and Linear-Growth Remark

This module combines the local blow-up alternative (`LocalWellPosedness`), global laminar
well-posedness (`LaminarGrowth`), and small-gain box-invariance/ISS estimates (`SmallGainStability`)
to formalize Section 3.2.2 (Eqs. (57a)–(57b), (152))
of `arXiv:2610.22189v3` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_22189.c0NormState_eq_jointStateL1Norm`: exact equality between `c0NormState`
  and `jointStateL1Norm`.
* `Papers.arxiv_2610_22189.maximalExistenceTime_eq_top_of_smallGain`: exclusion of finite-time
  explosion under the small-gain margin condition (`t_{max} = ∞`).
* `Papers.arxiv_2610_22189.thm_global_stability_and_iss`: full global boundedness and ISS
  theorem (Eqs. (57a)–(57b), plus Eq. (152) for `0 < R.ε`).
* `Papers.arxiv_2610_22189.remark_global_stability_linear_growth`: Neumann-resolvent box margin
  selection under global linear growth.
* `Papers.arxiv_2610_22189.global_iss_of_unrestricted_smallGain`: trajectory-level global
  boundedness and uniform exponential ISS corollary (`0 < R.ε`, Remark 3.2) with `(Θ_X, Θ_w, γ, δ)`
  independent of `(U, X₀, w₀)`.
* `Papers.arxiv_2610_22189.global_boundedness_of_unrestricted_smallGain`: trajectory-level uniform
  global boundedness corollary for all `R.ε ≥ 0` with `(Θ_X, Θ_w, γ)` independent of `(U, X₀, w₀)`.
* `Papers.arxiv_2610_22189.counterexample_unrestricted_smallGain_uniform_iss_eps_zero`: explicit
  `epsZeroRheology` (`R.ε = 0`) counterexample refuting `(U, X₀, w₀)`-uniform exponential ISS.

## Source correspondence

* `manuscript.tex` (`arXiv:2610.22189v3`), Section 3.2.2
  (lines 728–780) and Appendix A.3.2 (lines 1848–1853).

## Formalization Notes

See `README.md` (`## Formalization Notes`) for full details:
* Eq. (152) (line 1830) and the uniform exponential decay rate of Remark 3.2
  (`manuscript.tex:778–780`) require `0 < R.ε`; for general `R.ε ≥ 0`, uniform global
  boundedness holds without `hε_pos`, while at `R.ε = 0` uniform exponential ISS fails.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix MeasureTheory Filter
open scoped ENNReal Topology

/-! ### 1. Equivalence of `C^0([0, 1]; ℓ^1)` norms and exclusion of finite-time blow-up -/

/-- Exact identity between `c0NormState X w` and `jointStateL1Norm X w`. -/
theorem c0NormState_eq_jointStateL1Norm {n₁ n₂ : ℕ}
    (X : ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → Fin 8 → ℝ) :
    c0NormState X w = jointStateL1Norm X w := by
  change sSup ((fun z ↦ l1NormState (X z) (w z)) '' Icc (0 : ℝ) 1) = jointStateL1Norm X w
  rw [jointStateL1Norm_def]
  exact congrArg sSup <| Set.image_congr fun z _ ↦ by
    rw [l1NormState_def, l1NormX_eq_sum, l1NormW_eq_sum]

private theorem h0_bdd_l1 {nU : ℕ}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ}
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ))) :
    ∃ M_H ≥ 0, ∀ t ≥ 0, l1NormW (H 0 0 (U t)) ≤ M_H := by
  obtain ⟨MH, hMH⟩ := hH0_bdd
  refine ⟨2 * √2 * max 0 MH, by positivity, fun t ht ↦ ?_⟩
  rw [l1NormW_eq_sum]
  exact (norm_toLp_fin8_l1_equiv (H 0 0 (U t))).2.trans <|
    mul_le_mul_of_nonneg_left ((hMH ⟨t, ht, rfl⟩).trans (le_max_right 0 MH)) (by positivity)

private theorem g0_contOn_Icc {n₁ n₂ : ℕ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1) :=
  hG_cont.comp ((continuous_const (y := (0 : FrBDIdx n₁ n₂ → ℝ))).prodMk
    ((continuous_const (y := (0 : Fin 8 → ℝ))).prodMk continuous_id)).continuousOn
    fun _ hz ↦ ⟨trivial, trivial, hz⟩

private theorem x0_coord_contOn {n₁ n₂ : ℕ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ}
    (hX₀_cont : ContinuousOn X₀ (Icc 0 1)) (k : FrBDIdx n₁ n₂) :
    ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1) :=
  (continuous_apply k).comp_continuousOn hX₀_cont

/-- Exclusion of finite-time blow-up under the small-gain condition: `maximalExistenceTime = ⊤`,
giving a unique global generalised solution
remaining strictly inside `riemannStrictBox wBar` with the causal resolvent and uniform `ℓ^1` state
bounds. -/
theorem maximalExistenceTime_eq_top_of_smallGain {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    (hμ_lip : ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
      |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂|)
    {wBar ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1)
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_lip : ∀ M ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hG_bound : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1))
    (hH_cont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2)
    (hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    (hU_cont : ContinuousOn U (Ici 0))
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)))
    (hH_bound : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
      wp ∈ riemannBox wBar → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j)
    (hX₀_cont : ContinuousOn X₀ (Icc 0 1))
    (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hcompat : ZerothOrderCompatible H w₀ (U 0))
    (hmargin : ∀ i : Fin 4,
      (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
        bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
          globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
      ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i) :
    maximalExistenceTime lam (frbdRiemannSource R) Gsrc H U X₀ w₀ = ⊤ ∧
      ∃ (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
        IsGlobalGeneralisedSolution lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w ∧
        (∀ T ≥ 0, ∀ X' w',
          IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X' w' T →
          ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) ∧
        ∃ ν : Fin 4 → ℝ, (∀ i, 0 < ν i) ∧ ∀ t ≥ 0,
          (fun z ↦ w z t) ∈ riemannStrictBox wBar ∧
          (fun z ↦ w z t) ∈ riemannBox wBar ∧
          (∀ i : Fin 4, riemannSubsysNorm (fun z ↦ w z t) i ≤ wBar i - ν i) ∧
          (∀ i : Fin 4,
            riemannSubsysNorm (fun z ↦ w z t) i ≤
              (((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹) *ᵥ
                (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
                  bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
                    causalInputVec R μ₁ μ₂ Gsrc H U X₀ t)) i) ∧
          jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
            R.constCX1 μ₁ μ₂ X₀ + R.constCX2 μ₂ * riemannVelCoeff * wBar 3 +
              2 * √2 * ∑ i : Fin 4, wBar i := by
  obtain ⟨hF_cont, hF_lip⟩ := frbdRiemannSource_locallyLipschitz R hμ_lip
  have hG0_cont := g0_contOn_Icc hG_cont
  have hX₀_coord := x0_coord_contOn hX₀_cont
  have hH_bd := h0_bdd_l1 hH0_bdd
  obtain ⟨X, w, htMax_pos, hbefore, _, huniq, hblow⟩ :=
    thm_local_wellPosedness hlam hF_cont hG_cont hF_lip hG_lip hH_cont hH_lip hU_cont hH_bd
      hX₀_cont hw₀_cont hcompat
  let tMax := maximalExistenceTime lam (frbdRiemannSource R) Gsrc H U X₀ w₀
  obtain ⟨ν, hν_pos, hboot⟩ := thm_smallGain_bootstrap_and_box_invariance R hlam hμ₁_cont hμ₂_cont
    hμ₁_nonneg hgrowth hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_symm hG0_cont hG_bound hH0_bdd
    hH_bound hX₀_coord hw₀_cont hmargin htMax_pos hbefore
  have htMax_top : tMax = ⊤ := by
    by_contra hfin
    have htMax_p : 0 < tMax.toReal := ENNReal.toReal_pos htMax_pos.ne' hfin
    have hofR : ENNReal.ofReal tMax.toReal = tMax := ENNReal.ofReal_toReal hfin
    set M_unif : ℝ := R.constCX1 μ₁ μ₂ X₀ + R.constCX2 μ₂ * riemannVelCoeff * wBar 3 +
      2 * √2 * ∑ i : Fin 4, wBar i
    obtain ⟨t, ht_ge, ht_ioo⟩ := ((Filter.tendsto_atTop.mp (hblow hfin)) (M_unif + 1)).and
      (Ioo_mem_nhdsLT htMax_p) |>.exists
    have ht_lt : ENNReal.ofReal t < tMax :=
      hofR ▸ (ENNReal.ofReal_lt_ofReal_iff htMax_p).mpr ht_ioo.2
    have hbd := (hboot t ht_ioo.1.le ht_lt t ⟨ht_ioo.1.le, le_rfl⟩).2.2.2.2
    rw [← c0NormState_eq_jointStateL1Norm] at hbd
    linarith
  have hall : ∀ T : ℝ, ENNReal.ofReal T < tMax := fun T ↦ by
    rw [htMax_top]; exact ENNReal.ofReal_lt_top
  refine ⟨htMax_top, X, w, fun T hT _ ↦ hbefore T hT (hall T),
    fun T hT X' w' hsol' ↦ huniq T hT (hall T) X' w' hsol',
    ν, hν_pos, fun t ht ↦ hboot t ht (hall t) t ⟨ht, le_rfl⟩⟩

/-! ### 2. Main global boundedness and ISS theorem -/

/-- **Global boundedness and input-to-state stability** (`manuscript.tex:728–773`,
Eqs. (57a)–(57b)): under the small-gain spectral-radius assumption and
strict margin condition, the ODE–PDE interconnection admits a unique
global generalised solution that stays in `riemannStrictBox wBar`, obeys uniform ISS bounds
(Eqs. (57a)–(57b)) for all `R.ε ≥ 0`, and obeys
the sharp matrix exponential ISS estimate (Eq. (152)) whenever `0 < R.ε`. -/
theorem thm_global_stability_and_iss {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    (hμ_lip : ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
      |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂|)
    {wBar ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1)
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_lip : ∀ M ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hG_bound : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1))
    (hH_cont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2)
    (hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    (hU_cont : ContinuousOn U (Ici 0))
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)))
    (hH_bound : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
      wp ∈ riemannBox wBar → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j)
    (hX₀_cont : ContinuousOn X₀ (Icc 0 1))
    (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hcompat : ZerothOrderCompatible H w₀ (U 0))
    (hmargin : ∀ i : Fin 4,
      (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
        bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
          globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
      ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i) :
    ∃ (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      IsGlobalGeneralisedSolution lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w ∧
      (∀ T ≥ 0, ∀ X' w',
        IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) ∧
      (∀ t ≥ 0,
        (fun z ↦ w z t) ∈ riemannStrictBox wBar ∧ (fun z ↦ w z t) ∈ riemannBox wBar) ∧
      (∃ Θ_X > 0, ∃ Θ_w > 0, ∃ γ > 0, ∃ δ > 0, ∀ t ≥ 0,
        riemannFullL2Norm (fun z ↦ w z t) ≤
          Θ_w * riemannFullL2Norm w₀ * Real.exp (-δ * t) +
            γ * (R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
              sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) ∧
        jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
          Θ_X * riemannFullL2Norm w₀ +
            γ * (R.constCX1 μ₁ μ₂ X₀ + R.constCf1 μ₁ μ₂ X₀ +
              riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
              sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t))) ∧
      (0 < R.ε →
        ∃ ε₀ > 0, ∃ ε ∈ Ioo (0 : ℝ) ε₀, ∃ ϱ > 0, ∃ δ > 0, ∀ t ≥ 0, ∀ i : Fin 4,
          riemannSubsysNorm (fun z ↦ w z t) i ≤
            (((1 - (1 + ε) • thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹) *ᵥ
              (Real.exp (-δ * t) •
                  (aDecayMatrix (fun j ↦ repairedK lam j 0) lam ϱ *ᵥ initSubsysNormVec w₀) +
                (1 + ε) • (bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
                  causalInputVec R μ₁ μ₂ Gsrc H U X₀ t))) i) := by
  obtain ⟨_, X, w, hsol, huniq, _, _, hbox_all⟩ :=
    maximalExistenceTime_eq_top_of_smallGain R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hμ_lip
      hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_cont hG_lip hG_symm hG_bound hH_cont hH_lip
      hU_cont hH0_bdd hH_bound hX₀_cont hw₀_cont hcompat hmargin
  have hG0_cont := g0_contOn_Icc hG_cont
  have hX₀_coord := x0_coord_contOn hX₀_cont
  obtain ⟨Θ_X, hΘX, Θ_w, hΘw, γ, hγ, δ, hδ, hiss⟩ :=
    thm_smallGain_uniform_iss R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hψ0_nn hψ_nn hφ0_nn
      hφ_nn hφf_nn hη hρ
  refine ⟨X, w, hsol, huniq, fun t ht ↦ ⟨(hbox_all t ht).1, (hbox_all t ht).2.1⟩,
    ⟨Θ_X, hΘX, Θ_w, hΘw, γ, hγ, δ, hδ, fun t ht ↦
      hiss hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_coord hw₀_cont hmargin
        (by simp : (0 : ℝ≥0∞) < ⊤) hsol t ht ENNReal.ofReal_lt_top t ⟨ht, le_rfl⟩⟩,
    fun hε_pos ↦ ?_⟩
  obtain ⟨ε₀, hε₀, ε, hε, ϱ, hϱ, δ', hδ', hsharp⟩ :=
    thm_smallGain_sharp_matrix_iss_of_eps_pos R hε_pos hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth
      hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_coord
      hw₀_cont hmargin (by simp : (0 : ℝ≥0∞) < ⊤) hsol
  exact ⟨ε₀, hε₀, ε, hε, ϱ, hϱ, δ', hδ', fun t ht i ↦
    hsharp t ht ENNReal.ofReal_lt_top t ⟨ht, le_rfl⟩ i⟩

/-! ### 3. Linear-growth margin selection -/

/-- Global linear-growth margin selection (`manuscript.tex:778–780`, Remark 3.2): when
`Θ` is entrywise nonnegative and `spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1`, `(1 - Θ)⁻¹`
exists, is entrywise nonnegative with diagonal entries `≥ 1`, and for any `rhs : Fin 4 → ℝ` there
exists `cw > 0` such that `wBar := cw • ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1)` satisfies `wBar ≥ 0` and
`(1 - Θ) *ᵥ wBar = fun _ ↦ cw` strictly above `rhs`. -/
theorem remark_global_stability_linear_growth
    {Θ : Matrix (Fin 4) (Fin 4) ℝ} (hΘ_nn : ∀ i j, 0 ≤ Θ i j)
    (hρ : spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1) :
    IsUnit (1 - Θ) ∧
    (∀ i j, 0 ≤ ((1 - Θ)⁻¹) i j) ∧
    (∀ i, 1 ≤ ((1 - Θ)⁻¹) i i) ∧
    (∀ c : ℝ, (1 - Θ) *ᵥ (c • ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1)) = fun _ ↦ c) ∧
    ∀ rhs : Fin 4 → ℝ, ∃ cw : ℝ, 0 < cw ∧
      let wBar := cw • ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1)
      (∀ i, 0 < wBar i) ∧ (∀ i, 0 ≤ wBar i) ∧ ∀ i, rhs i < ((1 - Θ) *ᵥ wBar) i := by
  obtain ⟨ε₀, hε₀, hRes, _⟩ := exists_neumann_resolvent_of_spectralRadius_lt_one hΘ_nn hρ
  obtain ⟨hUnit, _, hnn, hdiag⟩ := hRes 0 ⟨le_rfl, hε₀.le⟩
  simp only [add_zero, one_smul] at hUnit hnn hdiag
  have hmul : ∀ c : ℝ, (1 - Θ) *ᵥ (c • ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1)) = fun _ ↦ c := fun c ↦ by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hUnit), Matrix.one_mulVec]
    ext i; simp
  refine ⟨hUnit, hnn, hdiag, hmul, fun rhs ↦ ?_⟩
  set cw : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty fun i : Fin 4 ↦ max 0 (rhs i)
  have hcw_pos : 0 < cw := by
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin 4 ↦ max 0 (rhs i) :=
      (le_max_left 0 (rhs 0)).trans
        (Finset.le_sup' (f := fun i : Fin 4 ↦ max 0 (rhs i)) (Finset.mem_univ 0))
    linarith
  refine ⟨cw, hcw_pos, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hsum_ge : 1 ≤ ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1) i := by
      rw [Matrix.mulVec, dotProduct]
      calc
        (1 : ℝ) ≤ ((1 - Θ)⁻¹) i i * 1 := by linarith [hdiag i]
        _ ≤ ∑ j : Fin 4, ((1 - Θ)⁻¹) i j * 1 :=
          Finset.single_le_sum (fun j _ ↦ mul_nonneg (hnn i j) zero_le_one) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_pos hcw_pos (by linarith)
  · have hsum_ge : 0 ≤ ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1) i := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) zero_le_one
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hcw_pos.le hsum_ge
  · rw [hmul cw]
    have hle : rhs i ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin 4 ↦ max 0 (rhs j) :=
      (le_max_right 0 (rhs i)).trans
        (Finset.le_sup' (f := fun j : Fin 4 ↦ max 0 (rhs j)) (Finset.mem_univ i))
    dsimp [cw]; linarith

private theorem exists_global_sol_box_of_unrestricted_smallGain {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    (hμ_lip : ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
      |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂|)
    {ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1)
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_lip : ∀ M ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hG_global : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      ContinuousOn wp (Icc 0 1) → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1))
    (hH_cont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2)
    (hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    (hU_cont : ContinuousOn U (Ici 0))
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)))
    (hH_global : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
      ContinuousOn wp (Icc 0 1) → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j)
    (hX₀_cont : ContinuousOn X₀ (Icc 0 1))
    (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hcompat : ZerothOrderCompatible H w₀ (U 0)) :
    ∃ (wBar : Fin 4 → ℝ) (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      (∀ i, 0 < wBar i) ∧
      IsGlobalGeneralisedSolution lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w ∧
      (∀ t ≥ 0, (fun z ↦ w z t) ∈ riemannStrictBox wBar) ∧
      (∀ i : Fin 4,
        (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
          bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
            globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
        ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i) := by
  have hη_pos : ∀ i j, 0 < η i j := (isEtaPartition_iff.mp hη).1
  have hK_nn : ∀ i j, 0 ≤ repairedK lam i j := fun i j ↦ by
    fin_cases j <;> simp [sqrt_nonneg, inv_nonneg.mpr (hlam i).le]
  have hΘ_nn : ∀ i j,
      0 ≤ thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂) i j :=
    thetaMatrix_nonneg hK_nn hψ_nn hφ_nn hφf_nn (fun i j ↦ (hη_pos i j).le)
      (R.constCf2_pos hμ₂_cont).le
  set rhs : Fin 4 → ℝ :=
    aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
      bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ globalInputVec R μ₁ μ₂ Gsrc H U X₀
  obtain ⟨_, _, _, _, hrem⟩ := remark_global_stability_linear_growth hΘ_nn hρ
  obtain ⟨cw, _, hwBar_pos, _, hmargin⟩ := hrem rhs
  set wBar := cw • ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹ *ᵥ fun _ ↦ 1)
  obtain ⟨_, X, w, hsol, _, _, _, hbox⟩ :=
    maximalExistenceTime_eq_top_of_smallGain R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hμ_lip
      hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_cont hG_lip hG_symm
      (fun Xp wp hXp hwp ↦ hG_global Xp wp hXp (mem_riemannBox_iff.mp hwp).1)
      hH_cont hH_lip hU_cont hH0_bdd
      (fun wp u hwp ↦ hH_global wp u (mem_riemannBox_iff.mp hwp).1)
      hX₀_cont hw₀_cont hcompat hmargin
  exact ⟨wBar, X, w, hwBar_pos, hsol, fun t ht ↦ (hbox t ht).1, hmargin⟩

/-- **Uniform global boundedness and exponential ISS under global linear growth** (repaired
Remark 3.2, `manuscript.tex:778–780`): when `0 < R.ε` and `hG_global`, `hH_global` hold
independently of `wBar`, there exist uniform ISS constants `(Θ_X, Θ_w, γ, δ)` independent of
`(U, X₀, w₀)` such that every compatible input-initial triple `(U, X₀, w₀)` admits a box radius
`wBar` and a global generalised solution satisfying Eqs. (57a)–(57b). -/
theorem global_iss_of_unrestricted_smallGain {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) (hε_pos : 0 < R.ε)
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    (hμ_lip : ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
      |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂|)
    {ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1)
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_lip : ∀ M ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hG_global : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      ContinuousOn wp (Icc 0 1) → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1))
    (hH_cont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2)
    (hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    (hH_global : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
      ContinuousOn wp (Icc 0 1) → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j) :
    ∃ Θ_X > 0, ∃ Θ_w > 0, ∃ γ > 0, ∃ δ > 0,
      ∀ {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ},
        ContinuousOn U (Ici 0) →
        BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)) →
        ContinuousOn X₀ (Icc 0 1) →
        ContinuousOn w₀ (Icc 0 1) →
        ZerothOrderCompatible H w₀ (U 0) →
        ∃ (wBar : Fin 4 → ℝ) (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
          (∀ i, 0 < wBar i) ∧
          IsGlobalGeneralisedSolution lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w ∧
          (∀ t ≥ 0, (fun z ↦ w z t) ∈ riemannStrictBox wBar) ∧
          ∀ t ≥ 0,
            riemannFullL2Norm (fun z ↦ w z t) ≤
              Θ_w * riemannFullL2Norm w₀ * Real.exp (-δ * t) +
                γ * (R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                  sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) ∧
            jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
              Θ_X * riemannFullL2Norm w₀ +
                γ * (R.constCX1 μ₁ μ₂ X₀ + R.constCf1 μ₁ μ₂ X₀ +
                  riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                  sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) := by
  obtain ⟨Θ_X, hΘX, Θ_w, hΘw, γ, hγ, δ, hδ, hiss⟩ :=
    thm_smallGain_uniform_iss_of_eps_pos R hε_pos hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth
      hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ
  refine ⟨Θ_X, hΘX, Θ_w, hΘw, γ, hγ, δ, hδ, ?_⟩
  intro U X₀ w₀ hU_cont hH0_bdd hX₀_cont hw₀_cont hcompat
  obtain ⟨wBar, X, w, hwBar_pos, hsol, hbox, hmargin⟩ :=
    exists_global_sol_box_of_unrestricted_smallGain R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth
      hμ_lip hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_cont hG_lip hG_symm hG_global hH_cont
      hH_lip hU_cont hH0_bdd hH_global hX₀_cont hw₀_cont hcompat
  exact ⟨wBar, X, w, hwBar_pos, hsol, hbox, fun t ht ↦
    hiss hG_symm (g0_contOn_Icc hG_cont)
      (fun Xp wp hXp hwp ↦ hG_global Xp wp hXp (mem_riemannBox_iff.mp hwp).1)
      hH0_bdd (fun wp u hwp ↦ hH_global wp u (mem_riemannBox_iff.mp hwp).1)
      (x0_coord_contOn hX₀_cont) hw₀_cont hmargin (by simp : (0 : ℝ≥0∞) < ⊤) hsol
      t ht ENNReal.ofReal_lt_top t ⟨ht, le_rfl⟩⟩

/-- **Unconditional uniform global boundedness under global linear growth (`R.ε ≥ 0`)**: without
assuming `0 < R.ε`, there exist uniform constants `(Θ_X, Θ_w, γ)` independent of `(U, X₀, w₀)`
such that every compatible input-initial triple `(U, X₀, w₀)` admits a global generalised solution
satisfying the non-decaying (`δ = 0`) uniform boundedness estimates of Eq. (57b). -/
theorem global_boundedness_of_unrestricted_smallGain {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    (hμ_lip : ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
      |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂|)
    {ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1)
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_lip : ∀ M ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hG_global : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      ContinuousOn wp (Icc 0 1) → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1))
    (hH_cont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2)
    (hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    (hH_global : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
      ContinuousOn wp (Icc 0 1) → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j) :
    ∃ Θ_X > 0, ∃ Θ_w > 0, ∃ γ > 0,
      ∀ {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ},
        ContinuousOn U (Ici 0) →
        BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)) →
        ContinuousOn X₀ (Icc 0 1) →
        ContinuousOn w₀ (Icc 0 1) →
        ZerothOrderCompatible H w₀ (U 0) →
        ∃ (wBar : Fin 4 → ℝ) (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
          (∀ i, 0 < wBar i) ∧
          IsGlobalGeneralisedSolution lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w ∧
          (∀ t ≥ 0, (fun z ↦ w z t) ∈ riemannStrictBox wBar) ∧
          ∀ t ≥ 0,
            riemannFullL2Norm (fun z ↦ w z t) ≤
              Θ_w * riemannFullL2Norm w₀ +
                γ * (R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                  sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) ∧
            jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
              Θ_X * riemannFullL2Norm w₀ +
                γ * (R.constCX1 μ₁ μ₂ X₀ + R.constCf1 μ₁ μ₂ X₀ +
                  riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                  sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) := by
  obtain ⟨Θ_X, hΘX, Θ_w, hΘw, γ, hγ, hbnd⟩ :=
    thm_smallGain_uniform_boundedness R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hψ0_nn hψ_nn
      hφ0_nn hφ_nn hφf_nn hη hρ
  refine ⟨Θ_X, hΘX, Θ_w, hΘw, γ, hγ, ?_⟩
  intro U X₀ w₀ hU_cont hH0_bdd hX₀_cont hw₀_cont hcompat
  obtain ⟨wBar, X, w, hwBar_pos, hsol, hbox, hmargin⟩ :=
    exists_global_sol_box_of_unrestricted_smallGain R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth
      hμ_lip hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_cont hG_lip hG_symm hG_global hH_cont
      hH_lip hU_cont hH0_bdd hH_global hX₀_cont hw₀_cont hcompat
  exact ⟨wBar, X, w, hwBar_pos, hsol, hbox, fun t ht ↦
    hbnd hG_symm (g0_contOn_Icc hG_cont)
      (fun Xp wp hXp hwp ↦ hG_global Xp wp hXp (mem_riemannBox_iff.mp hwp).1)
      hH0_bdd (fun wp u hwp ↦ hH_global wp u (mem_riemannBox_iff.mp hwp).1)
      (x0_coord_contOn hX₀_cont) hw₀_cont hmargin (by simp : (0 : ℝ≥0∞) < ⊤) hsol
      t ht ENNReal.ofReal_lt_top t ⟨ht, le_rfl⟩⟩

private lemma integral_nonpos_of_nonpos {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, f x ≤ 0) : ∫ x in a..b, f x ≤ 0 := by
  have hnn : 0 ≤ ∫ x in a..b, -f x :=
    intervalIntegral.integral_nonneg hab fun x hx ↦ neg_nonneg.mpr (hf x hx)
  rw [intervalIntegral.integral_neg] at hnn
  linarith

private lemma int_clamp_continuousOn_right {α : ℝ → ℝ} {T t : ℝ}
    (hα : ContinuousOn α (Icc 0 T)) (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousOn (fun s ↦ ∫ τ in s..t, α τ) (Icc 0 t) := by
  let cl : ℝ → ℝ := fun τ ↦ max 0 (min t τ)
  let α₁ : ℝ → ℝ := fun τ ↦ α (cl τ)
  have hcl : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hmem : ∀ τ : ℝ, cl τ ∈ Icc (0 : ℝ) T := fun τ ↦
    ⟨le_max_left _ _, max_le (ht.1.trans ht.2) ((min_le_left _ _).trans ht.2)⟩
  have hα₁ : Continuous α₁ := hα.comp_continuous hcl hmem
  have hI : Continuous (fun s ↦ ∫ τ in (0 : ℝ)..s, α₁ τ) :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((hα₁.integral_hasStrictDerivAt 0 s).hasDerivAt).continuousAt
  refine ((continuousOn_const (c := ∫ τ in (0 : ℝ)..t, α₁ τ)).sub hI.continuousOn).congr
    fun s hs ↦ ?_
  have h1 : IntervalIntegrable α volume 0 s :=
    (hα.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right (hs.2.trans ht.2)))
      |>.intervalIntegrable
  have h2 : IntervalIntegrable α volume s t :=
    (hα.mono (by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1 ht.2)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have heq : ∀ {b : ℝ} (hb : b ∈ Icc (0 : ℝ) t),
      (∫ τ in (0 : ℝ)..b, α₁ τ) = ∫ τ in (0 : ℝ)..b, α τ := fun {b} hb ↦
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hb.1] at hτ
      simp only [α₁, cl, min_eq_right (hτ.2.trans hb.2), max_eq_right hτ.1]
  dsimp only [Pi.sub_apply]
  rw [heq ⟨ht.1, le_rfl⟩, heq hs, ← hadd]; ring

private lemma epsZeroRheology_alphaRate (v z : ℝ) :
    epsZeroRheology.alphaRate v z = |v| / (1 + |v|) := by
  change epsZeroRheology.k₀ z * (epsZeroRheology.gRate v z +
    (∑ i : Fin 0, 1 / epsZeroRheology.c₁ i z) +
    ∑ j : Fin 0, 1 / epsZeroRheology.c₂ j z) = |v| / (1 + |v|)
  rw [KelvinVoigtRheology.gRate_def]
  simp only [epsZeroRheology_k₀, epsZeroRheology_μ, epsZeroRheology_eps, regAbs_zero_left,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul]

/-- **Counterexample refuting `(U, X₀, w₀)`-uniform exponential ISS in Remark 3.2 at `ε = 0`**
(`manuscript.tex:778–780`): on `epsZeroRheology` (`R.ε = 0`, `μ(v, z) = 1 + |v|`) with
nilpotent small-gain matrix `Θ^2 = 0` (`spectralRadius = 0 < 1`), every global system hypothesis
of `global_iss_of_unrestricted_smallGain` holds, yet no tuple `(Θ_w, γ, δ)` with `δ > 0`
(and hence no `(Θ_X, Θ_w, γ, δ)`) can hold uniformly over all compatible initial data `w₀`: a
compact initial velocity pulse of amplitude `M` freezes a residual bristle stress proportional to
`-M`, which enters `w₁^+` without decaying as `t → ∞`. -/
theorem counterexample_unrestricted_smallGain_uniform_iss_eps_zero :
    ∃ (lam ψ0 φ0 φf : Fin 4 → ℝ) (ψ φ : Fin 4 → Fin 4 → ℝ) (η : Fin 4 → Fin 3 → ℝ)
      (Gsrc : (FrBDIdx 0 0 → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
      (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 0 → ℝ) → (Fin 8 → ℝ)),
      let R := epsZeroRheology
      let μ₁ : ℝ → ℝ := fun _ ↦ 1
      let μ₂ : ℝ → ℝ := fun _ ↦ 1
      R.ε = 0 ∧
      (∀ i, 0 < lam i) ∧
      (∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val) ∧
      (∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
        |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂|) ∧
      (∀ i, 0 ≤ ψ0 i) ∧ (∀ i j, 0 ≤ ψ i j) ∧
      (∀ i, 0 ≤ φ0 i) ∧ (∀ i j, 0 ≤ φ i j) ∧ (∀ i, 0 ≤ φf i) ∧
      IsEtaPartition η ∧
      spectralRadius ℂ
        ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1 ∧
      ContinuousOn (fun q : (FrBDIdx 0 0 → ℝ) × (Fin 8 → ℝ) × ℝ ↦ Gsrc q.1 q.2.1 q.2.2)
        (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ M ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
        l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
          l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂)) ∧
      (∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i) ∧
      (∀ (Xp : ℝ → FrBDIdx 0 0 → ℝ) (wp : ℝ → Fin 8 → ℝ),
        (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
        ContinuousOn wp (Icc 0 1) → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
          ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
            φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
            (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
            φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1)) ∧
      Continuous (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 0 → ℝ) ↦ H q.1 q.2.1 q.2.2) ∧
      (∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
        l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|)) ∧
      (∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin 0 → ℝ),
        ContinuousOn wp (Icc 0 1) → ∀ i : Fin 4,
          ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
            ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j) ∧
      ¬ ∃ Θ_w > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ {U : ℝ → Fin 0 → ℝ} {X₀ : ℝ → FrBDIdx 0 0 → ℝ} {w₀ : ℝ → Fin 8 → ℝ},
            ContinuousOn U (Ici 0) →
            BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)) →
            ContinuousOn X₀ (Icc 0 1) →
            ContinuousOn w₀ (Icc 0 1) →
            ZerothOrderCompatible H w₀ (U 0) →
            ∃ (X : ℝ → ℝ → FrBDIdx 0 0 → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
              IsGlobalGeneralisedSolution lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w ∧
              ∀ t ≥ 0,
                riemannFullL2Norm (fun z ↦ w z t) ≤
                  Θ_w * riemannFullL2Norm w₀ * Real.exp (-δ * t) +
                    γ * (R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                      sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) := by
  let lam : Fin 4 → ℝ := fun _ ↦ 1
  let ψ0 : Fin 4 → ℝ := 0
  let φ0 : Fin 4 → ℝ := 0
  let φf : Fin 4 → ℝ := ![1 / 5, 0, 0, 0]
  let ψ : Fin 4 → Fin 4 → ℝ := 0
  let φ : Fin 4 → Fin 4 → ℝ := 0
  let η : Fin 4 → Fin 3 → ℝ := fun _ _ ↦ 3
  let Gsrc : (FrBDIdx 0 0 → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ) :=
    fun Xv _ _ m ↦ if m = 0 ∨ m = 4 then (1 / 10) * Xv (.inl ()) else 0
  let H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 0 → ℝ) → (Fin 8 → ℝ) := fun _ _ _ ↦ 0
  refine ⟨lam, ψ0, φ0, φf, ψ, φ, η, Gsrc, H, epsZeroRheology_eps, fun _ ↦ zero_lt_one,
    fun val z hz ↦ epsZeroRheology_growth val hz, ?_, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    continuous_const, ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp [H, l1NormW_eq_sum]⟩, ?_, ?_⟩
  · refine fun _ _ ↦ ⟨1, zero_le_one, fun z _ v₁ v₂ _ _ ↦ ?_⟩
    simp only [epsZeroRheology_μ, add_sub_add_left_eq_sub, one_mul]
    exact abs_abs_sub_abs_le_abs_sub v₁ v₂
  · intro i; fin_cases i <;> simp [φf]
  · exact isEtaPartition_iff.mpr ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp [η]⟩
  · let Θ := thetaMatrix (repairedK lam) ψ φ φf η (epsZeroRheology.constCf2 fun _ ↦ 1)
    have hΘ_sq : Θ ^ 2 = 0 := by
      ext i j; rw [sq, Matrix.mul_apply]; simp only [Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = 3
      · subst hk; have hφf3 : φf 3 = 0 := rfl
        simp [Θ, thetaMatrix_apply, ψ, φ, hφf3]
      · simp [Θ, thetaMatrix_apply, ψ, φ, hk]
    change spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1
    rw [spectralRadius_eq_zero_of_isNilpotent ⟨2, hΘ_sq⟩]; exact zero_lt_one
  · rw [continuousOn_pi]; intro m; simp only [Gsrc]; split_ifs
    · exact continuousOn_const.mul ((continuous_apply (.inl () : FrBDIdx 0 0)).comp
        continuous_fst).continuousOn
    · exact continuousOn_const
  · refine fun _ _ ↦ ⟨1, zero_le_one, fun z _ X₁ w₁ X₂ w₂ _ _ ↦ ?_⟩
    rw [l1NormW_eq_sum, l1NormState_def, l1NormX_eq_sum, l1NormW_eq_sum]
    have hsub : ∀ m : Fin 8, |Gsrc X₁ w₁ z m - Gsrc X₂ w₂ z m| ≤
        if m = 0 ∨ m = 4 then (1 / 10) * |(X₁ - X₂) (.inl ())| else 0 := fun m ↦ by
      simp only [Gsrc, Pi.sub_apply]; split_ifs
      · rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      · simp
    have hsum_le : (∑ m : Fin 8, |Gsrc X₁ w₁ z m - Gsrc X₂ w₂ z m|) ≤
        (2 / 10 : ℝ) * |(X₁ - X₂) (.inl ())| := by
      refine (Finset.sum_le_sum fun m _ ↦ hsub m).trans_eq ?_
      rw [Fin.sum_univ_eight]; norm_num; ring
    have hX_le : |(X₁ - X₂) (.inl ())| ≤ ∑ k : FrBDIdx 0 0, |(X₁ - X₂) k| :=
      Finset.single_le_sum (f := fun k : FrBDIdx 0 0 ↦ |(X₁ - X₂) k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (.inl () : FrBDIdx 0 0))
    have hw_nn : 0 ≤ ∑ m : Fin 8, |(w₁ - w₂) m| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp only [Pi.sub_apply] at hsum_le hX_le hw_nn ⊢
    linarith [abs_nonneg (X₁ (.inl ()) - X₂ (.inl ()))]
  · intro Xv wv z _ i; fin_cases i <;> rfl
  · intro Xp wp hXp _ z hz i
    simp only [φ0, φ, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hX_cont : ContinuousOn (fun ζ ↦ |Xp ζ (.inl ())|) (Icc 0 1) := (hXp (.inl ())).abs
    have hX_bdd : BddAbove ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn hX_cont).bddAbove
    by_cases hi : i = 0
    · subst hi
      have hsq : ‖riemannPair (Gsrc (Xp z) (wp z) z) 0‖ ^ 2 ≤
          (φf 0 * |Xp z (.inl ())|) ^ 2 := by
        rw [norm_riemannPair_sq]
        have hp : wPos (Gsrc (Xp z) (wp z) z) 0 = (1 / 10) * Xp z (.inl ()) := rfl
        have hn : wNeg (Gsrc (Xp z) (wp z) z) 0 = (1 / 10) * Xp z (.inl ()) := rfl
        have hφ0 : φf 0 = 1 / 5 := rfl
        rw [hp, hn, hφ0, mul_pow, mul_pow, sq_abs]; nlinarith [sq_nonneg (Xp z (.inl ()))]
      have hle_abs := le_of_sq_le_sq hsq (mul_nonneg (by norm_num [φf]) (abs_nonneg _))
      exact hle_abs.trans (mul_le_mul_of_nonneg_left (le_csSup hX_bdd ⟨z, hz, rfl⟩)
        (by norm_num [φf]))
    · have hpair0 : riemannPair (Gsrc (Xp z) (wp z) z) i = 0 := by
        ext r; fin_cases i <;> fin_cases r <;> first | contradiction | rfl
      rw [hpair0, norm_zero]
      exact mul_nonneg (by fin_cases i <;> simp [φf])
        ((abs_nonneg _).trans (le_csSup hX_bdd ⟨z, hz, rfl⟩))
  · intro wp u _ i
    have hz : riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i = 0 := by
      ext r; fin_cases r <;> rfl
    rw [hz, norm_zero]
    exact add_nonneg (mul_nonneg le_rfl (norm_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg le_rfl (riemannSubsysNorm_nonneg wp _))
  · rintro ⟨Θ_w, hΘw, γ, _, δ, hδ, hclaim⟩
    let c₀ : ℝ := (3 / 5120 : ℝ) * Real.exp (-1)
    have hc₀_pos : 0 < c₀ := by positivity
    let M : ℝ := max 1 ((γ + 1) / c₀)
    have hM_ge1 : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    have hc₀M : γ + 1 ≤ c₀ * M := by
      rw [mul_comm c₀ M, ← div_le_iff₀ hc₀_pos]; exact le_max_right _ _
    let U : ℝ → Fin 0 → ℝ := fun _ ↦ 0
    let X₀ : ℝ → FrBDIdx 0 0 → ℝ := 0
    let w₀ : ℝ → Fin 8 → ℝ := fun z m ↦ if m = 3 ∨ m = 7 then M * (z * (1 - z)) else 0
    have hU_cont : ContinuousOn U (Ici 0) := continuousOn_const
    have hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)) :=
      ⟨0, fun _ ⟨_, _, he⟩ ↦ he ▸ by simp [H]⟩
    have hX₀_cont : ContinuousOn X₀ (Icc 0 1) := continuousOn_const
    have hw₀_cont : ContinuousOn w₀ (Icc 0 1) := by
      rw [continuousOn_pi]; intro m; simp only [w₀]; split_ifs
      · exact continuousOn_const.mul (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      · exact continuousOn_const
    have hcompat : ZerothOrderCompatible H w₀ (U 0) := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · change w₀ 0 ⟨i.1, _⟩ = 0; simp [w₀]
      · change w₀ 1 ⟨i.1 + 4, _⟩ = 0; simp [w₀]
    obtain ⟨X, w, hsol, hiss⟩ := hclaim hU_cont hH0_bdd hX₀_cont hw₀_cont hcompat
    have hw₀_norm_le : riemannFullL2Norm w₀ ≤ M := by
      rw [riemannFullL2Norm_def]
      refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hsq : ‖WithLp.toLp 2 (w₀ z)‖ ^ 2 ≤ M ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcomp : ∀ m : Fin 8, ‖w₀ z m‖ ^ 2 ≤
            if m = 3 ∨ m = 7 then (M / 4) ^ 2 else 0 := fun m ↦ by
          simp only [w₀]; split_ifs
          · have hpoly : z * (1 - z) ∈ Icc (0 : ℝ) (1 / 4) :=
              ⟨mul_nonneg hz.1 (sub_nonneg.mpr hz.2), by nlinarith [sq_nonneg (z - 1 / 2)]⟩
            rw [Real.norm_eq_abs, sq_abs]
            have hbound : M * (z * (1 - z)) ≤ M / 4 := by nlinarith [hpoly.2]
            have hnn : 0 ≤ M * (z * (1 - z)) := mul_nonneg hM_pos.le hpoly.1
            nlinarith
          · simp
        refine (Finset.sum_le_sum fun m _ ↦ hcomp m).trans ?_
        rw [Fin.sum_univ_eight]; norm_num; nlinarith [sq_nonneg M]
      exact le_of_sq_le_sq hsq hM_pos.le
    have hG0_zero : riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) = 0 := by
      have heq : (fun z ↦ Gsrc 0 0 z) = 0 := by ext z m; simp [Gsrc]
      have h0 : ‖WithLp.toLp 2 (0 : Fin 8 → ℝ)‖ = 0 := by simp
      rw [heq, riemannFullL2Norm_def]
      have himg : (fun z ↦ ‖WithLp.toLp 2 ((0 : ℝ → Fin 8 → ℝ) z)‖) '' Icc (0 : ℝ) 1 = {0} := by
        ext y; simp only [mem_image, mem_singleton_iff, Pi.zero_apply, h0]
        exact ⟨fun ⟨_, _, he⟩ ↦ he.symm, fun he ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, he.symm⟩⟩
      rw [himg, csSup_singleton]
    let T : ℝ := max 2 ((Real.log (Θ_w * M + 1) + 1) / δ)
    have hT_ge2 : 2 ≤ T := le_max_left _ _
    have hT_nn : 0 ≤ T := by linarith
    have hsolT : IsGeneralisedSolutionOn lam (frbdRiemannSource epsZeroRheology)
        Gsrc H U X₀ w₀ X w T := hsol T hT_nn ENNReal.ofReal_lt_top
    have hX_cont := hsolT.cont_X
    have hw_cont := hsolT.cont_w
    have hw3_eq : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T,
        w z s 3 = if s ≤ z then M * ((z - s) * (1 - (z - s))) else 0 := fun z hz s hs ↦ by
      have hp := hsolT.pde_pos_eq z hz s hs 3
      have hhit : hitPos lam 3 z s = s - z := by change s - z / 1 = s - z; ring
      have hchar : charPos lam 3 z s 0 = z - s := by change z - 1 * (s - 0) = z - s; ring
      have hG0 : ∀ τ, wPos (Gsrc (X (charPos lam 3 z s τ) τ)
          (w (charPos lam 3 z s τ) τ) (charPos lam 3 z s τ)) 3 = 0 := fun _ ↦ rfl
      have hH0 : ∀ u a b, wPos (H a b u) 3 = 0 := fun _ _ _ ↦ rfl
      have hw3 : wPos (w z s) 3 = w z s 3 := rfl
      rw [hw3, hhit, hchar] at hp
      split_ifs at hp with h1 <;> split_ifs with h2
      · simp only [hG0, intervalIntegral.integral_zero, add_zero] at hp
        have hw0_3 : wPos (w₀ (z - s)) 3 = M * ((z - s) * (1 - (z - s))) := by
          change (if (⟨(3 : Fin 4).1, by omega⟩ : Fin 8) = 3 ∨ _ then
            M * ((z - s) * (1 - (z - s))) else 0) = _
          simp
        exact hp.trans hw0_3
      · exact absurd (sub_nonpos.mp h1) h2
      · exact absurd (sub_nonpos.mpr h2) h1
      · simp only [hH0, hG0, intervalIntegral.integral_zero, add_zero] at hp
        exact hp
    have hw7_eq : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T,
        w z s 7 = if s ≤ 1 - z then M * ((z + s) * (1 - (z + s))) else 0 := fun z hz s hs ↦ by
      have hn := hsolT.pde_neg_eq z hz s hs 3
      have hhit : hitNeg lam 3 z s = s - (1 - z) := by
        change s - (1 - z) / 1 = s - (1 - z); ring
      have hchar : charNeg lam 3 z s 0 = z + s := by change z + 1 * (s - 0) = z + s; ring
      have hG0 : ∀ τ, wNeg (Gsrc (X (charNeg lam 3 z s τ) τ)
          (w (charNeg lam 3 z s τ) τ) (charNeg lam 3 z s τ)) 3 = 0 := fun _ ↦ rfl
      have hH0 : ∀ u a b, wNeg (H a b u) 3 = 0 := fun _ _ _ ↦ rfl
      have hw7 : wNeg (w z s) 3 = w z s 7 := rfl
      rw [hw7, hhit, hchar] at hn
      split_ifs at hn with h1 <;> split_ifs with h2
      · simp only [hG0, intervalIntegral.integral_zero, add_zero] at hn
        have hw0_7 : wNeg (w₀ (z + s)) 3 = M * ((z + s) * (1 - (z + s))) := by
          change (if (⟨(3 : Fin 4).1 + 4, by omega⟩ : Fin 8) = 3 ∨ _ then
            M * ((z + s) * (1 - (z + s))) else 0) = _
          simp
        exact hn.trans hw0_7
      · exact absurd (sub_nonpos.mp h1) h2
      · exact absurd (sub_nonpos.mpr h2) h1
      · simp only [hH0, hG0, intervalIntegral.integral_zero, add_zero] at hn
        exact hn
    have hv_nn : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ (w z s 3 + w z s 7) / 2 :=
      fun z hz s hs ↦ by
        rw [hw3_eq z hz s hs, hw7_eq z hz s hs]
        have h3 : 0 ≤ if s ≤ z then M * ((z - s) * (1 - (z - s))) else 0 := by
          split_ifs with h
          · exact mul_nonneg hM_pos.le (mul_nonneg (sub_nonneg.mpr h)
              (sub_nonneg.mpr (by linarith [hz.2, hs.1])))
          · exact le_rfl
        have h7 : 0 ≤ if s ≤ 1 - z then M * ((z + s) * (1 - (z + s))) else 0 := by
          split_ifs with h
          · exact mul_nonneg hM_pos.le (mul_nonneg (add_nonneg hz.1 hs.1)
              (sub_nonneg.mpr (by linarith)))
          · exact le_rfl
        linarith
    have hv_zero : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (1 : ℝ) T,
        (w z s 3 + w z s 7) / 2 = 0 := fun z hz s hs ↦ by
      rw [hw3_eq z hz s ⟨by linarith [hs.1], hs.2⟩, hw7_eq z hz s ⟨by linarith [hs.1], hs.2⟩]
      have h3 : (if s ≤ z then M * ((z - s) * (1 - (z - s))) else 0) = 0 := by
        split_ifs with h
        · have hsz : s = 1 := le_antisymm (h.trans hz.2) hs.1
          have hzs : z = 1 := le_antisymm hz.2 (hsz ▸ h)
          simp [hsz, hzs]
        · rfl
      have h7 : (if s ≤ 1 - z then M * ((z + s) * (1 - (z + s))) else 0) = 0 := by
        split_ifs with h
        · have hs1 : s = 1 := le_antisymm (by linarith [hz.1]) hs.1
          have hz0 : z = 0 := le_antisymm (by linarith [hs.1]) hz.1
          simp [hs1, hz0]
        · rfl
      rw [h3, h7]; ring
    have hv_pulse : ∀ z ∈ Icc (1 / 2 : ℝ) (3 / 4), ∀ s ∈ Icc (0 : ℝ) (1 / 4),
        (3 / 32 : ℝ) * M ≤ (w z s 3 + w z s 7) / 2 := fun z hz s hs ↦ by
      have hz01 : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hs0T : s ∈ Icc (0 : ℝ) T := ⟨hs.1, by linarith [hs.2, hT_ge2]⟩
      have hsz : s ≤ z := by linarith [hs.2, hz.1]
      have hw7_nn : 0 ≤ w z s 7 := by
        rw [hw7_eq z hz01 s hs0T]; split_ifs with h
        · exact mul_nonneg hM_pos.le (mul_nonneg (add_nonneg hz01.1 hs.1)
            (sub_nonneg.mpr (by linarith)))
        · exact le_rfl
      have hw3_lb : (3 / 16 : ℝ) * M ≤ w z s 3 := by
        rw [hw3_eq z hz01 s hs0T]
        simp only [hsz, ↓reduceIte]
        have hu1 : -(1 / 4 : ℝ) ≤ z - s - 1 / 2 := by linarith [hz.1, hs.2]
        have hu2 : z - s - 1 / 2 ≤ 1 / 4 := by linarith [hz.2, hs.1]
        have hsq : (z - s - 1 / 2) ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
        have hquad : 3 / 16 ≤ (z - s) * (1 - (z - s)) := by nlinarith
        nlinarith
      linarith
    have hX_nonpos : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X z t (.inl ()) ≤ 0 := by
      intro z hz t ht
      have hif := frbd_integrating_factor_eq epsZeroRheology hT_nn hsolT hz ht
      dsimp only at hif
      have hX0z : X₀ z (.inl ()) = 0 := rfl
      rw [hX0z, mul_zero, zero_add] at hif
      rw [hif]
      refine integral_nonpos_of_nonpos ht.1 fun s hs ↦ ?_
      have hb_le : (-epsZeroRheology.k₀ z * ((w z s 3 + w z s 7) / 2) +
          epsZeroRheology.k₀ z * (∑ i : Fin 0, X z s (.inr (.inl i)) / epsZeroRheology.τ₁ i z) -
          epsZeroRheology.k₀ z *
            (∑ j : Fin 0, X z s (.inr (.inr j)) / epsZeroRheology.τ₂ j z)) ≤ 0 := by
        simp only [epsZeroRheology_k₀, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
          add_zero, sub_zero, neg_one_mul, neg_nonpos]
        exact hv_nn z hz s ⟨hs.1, hs.2.trans ht.2⟩
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hb_le
    have hX_lb : ∀ z ∈ Icc (1 / 2 : ℝ) (3 / 4), ∀ t ∈ Icc (1 : ℝ) T,
        X z t (.inl ()) ≤ -(3 / 128 : ℝ) * Real.exp (-1) * M := by
      intro z hz t ht
      have hz01 : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have ht0T : t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.1], ht.2⟩
      have hif := frbd_integrating_factor_eq epsZeroRheology hT_nn hsolT hz01 ht0T
      dsimp only at hif
      have hX0z : X₀ z (.inl ()) = 0 := rfl
      rw [hX0z, mul_zero, zero_add] at hif
      let v : ℝ → ℝ := fun s ↦ (w z s 3 + w z s 7) / 2
      let α : ℝ → ℝ := fun s ↦ epsZeroRheology.alphaRate (v s) z
      have hw_slice : ContinuousOn (fun s ↦ w z s) (Icc 0 T) :=
        continuousOn_pi.mpr fun m ↦ (hw_cont m).comp (Continuous.prodMk_right z).continuousOn
          fun _ hs ↦ ⟨hz01, hs⟩
      have hv_cont : ContinuousOn v (Icc 0 T) :=
        (((continuous_apply (3 : Fin 8)).comp_continuousOn hw_slice).add
          ((continuous_apply (7 : Fin 8)).comp_continuousOn hw_slice)).div_const 2
      have hα_eq : ∀ s, α s = |v s| / (1 + |v s|) := fun s ↦ epsZeroRheology_alphaRate (v s) z
      have hα_cont : ContinuousOn α (Icc 0 T) := by
        refine (hv_cont.abs.div ((continuousOn_const (c := (1 : ℝ))).add hv_cont.abs)
          fun s _ ↦ ?_).congr fun s _ ↦ hα_eq s
        dsimp only [Pi.add_apply]
        linarith [abs_nonneg (v s)]
      have hα_le_one : ∀ s, α s ≤ 1 := fun s ↦ by
        rw [hα_eq s, div_le_one (by linarith [abs_nonneg (v s)])]
        linarith
      have hα_zero : ∀ s ∈ Icc (1 : ℝ) T, α s = 0 := fun s hs ↦ by
        have hv0 : v s = 0 := hv_zero z hz01 s hs
        rw [hα_eq s, hv0, abs_zero, zero_div]
      have hker_cont : ContinuousOn (fun s ↦ Real.exp (-(∫ τ in s..t, α τ)) * (-v s)) (Icc 0 t) :=
        ((Real.continuous_exp.comp_continuousOn
          (int_clamp_continuousOn_right hα_cont ht0T).neg).mul
          (hv_cont.neg.mono (Icc_subset_Icc_right ht.2)))
      have hif' : X z t (.inl ()) = ∫ s in (0 : ℝ)..t, Real.exp (-(∫ τ in s..t, α τ)) * (-v s) := by
        refine hif.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
        simp only [epsZeroRheology_k₀, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
          add_zero, sub_zero, neg_one_mul]
        rfl
      have hker_int1 : IntervalIntegrable (fun s ↦ Real.exp (-(∫ τ in s..t, α τ)) * (-v s))
          volume (0 : ℝ) (1 / 4 : ℝ) :=
        (hker_cont.mono (by
          rw [uIcc_of_le (by norm_num)]
          exact Icc_subset_Icc_right (by linarith [ht.1]))).intervalIntegrable
      have hker_int2 : IntervalIntegrable (fun s ↦ Real.exp (-(∫ τ in s..t, α τ)) * (-v s))
          volume (1 / 4 : ℝ) t :=
        (hker_cont.mono (by
          rw [uIcc_of_le (by linarith [ht.1])]
          exact Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hker_int1 hker_int2
      have htail : ∫ s in (1 / 4 : ℝ)..t, Real.exp (-(∫ τ in s..t, α τ)) * (-v s) ≤ 0 :=
        integral_nonpos_of_nonpos (by linarith [ht.1]) fun s hs ↦
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (neg_nonpos.mpr (hv_nn z hz01 s ⟨by linarith [hs.1], hs.2.trans ht.2⟩))
      have hhead : ∫ s in (0 : ℝ)..(1 / 4), Real.exp (-(∫ τ in s..t, α τ)) * (-v s) ≤
          -(3 / 128 : ℝ) * Real.exp (-1) * M := by
        have hconst : (1 / 4 : ℝ) * (-(3 / 32 : ℝ) * Real.exp (-1) * M) =
            -(3 / 128 : ℝ) * Real.exp (-1) * M := by ring
        calc
          ∫ s in (0 : ℝ)..(1 / 4), Real.exp (-(∫ τ in s..t, α τ)) * (-v s)
            ≤ ∫ _s in (0 : ℝ)..(1 / 4), (-(3 / 32 : ℝ) * Real.exp (-1) * M) := by
              refine intervalIntegral.integral_mono_on (by norm_num)
                hker_int1 intervalIntegrable_const fun s hs ↦ ?_
              have hs1 : s ≤ 1 := by linarith [hs.2]
              have hI_le1 : ∫ τ in s..t, α τ ≤ 1 := by
                have hsub_s1 : uIcc s 1 ⊆ Icc 0 T := by
                  rw [uIcc_of_le hs1]
                  exact Icc_subset_Icc hs.1 (by linarith [ht.1, ht.2])
                have hsub_1t : uIcc 1 t ⊆ Icc 0 T := by
                  rw [uIcc_of_le ht.1]
                  exact Icc_subset_Icc zero_le_one ht.2
                have hα_s1 : IntervalIntegrable α volume s 1 :=
                  (hα_cont.mono hsub_s1).intervalIntegrable
                have hα_1t : IntervalIntegrable α volume 1 t :=
                  (hα_cont.mono hsub_1t).intervalIntegrable
                have hadd := intervalIntegral.integral_add_adjacent_intervals hα_s1 hα_1t
                have hzero : ∫ τ in (1 : ℝ)..t, α τ = 0 := by
                  have : ∫ τ in (1 : ℝ)..t, α τ = ∫ _τ in (1 : ℝ)..t, (0 : ℝ) :=
                    intervalIntegral.integral_congr fun τ hτ ↦ by
                      rw [uIcc_of_le ht.1] at hτ; exact hα_zero τ ⟨hτ.1, hτ.2.trans ht.2⟩
                  rw [this, intervalIntegral.integral_zero]
                have hle_part : ∫ τ in s..1, α τ ≤ ∫ _τ in s..1, (1 : ℝ) :=
                  intervalIntegral.integral_mono_on hs1
                    hα_s1 intervalIntegrable_const fun τ _ ↦ hα_le_one τ
                rw [← hadd, hzero, add_zero]
                refine hle_part.trans ?_
                simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith [hs.1]
              have hexp : Real.exp (-1) ≤ Real.exp (-(∫ τ in s..t, α τ)) :=
                Real.exp_le_exp.mpr (by linarith)
              have hvp := hv_pulse z hz s hs
              have hneg : -(3 / 32 : ℝ) * M ≥ -v s := by
                change -(3 / 32 : ℝ) * M ≥ -((w z s 3 + w z s 7) / 2); linarith
              have : Real.exp (-(∫ τ in s..t, α τ)) * (-v s) ≤
                  Real.exp (-(∫ τ in s..t, α τ)) * (-(3 / 32 : ℝ) * M) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
              nlinarith
          _ = -(3 / 128 : ℝ) * Real.exp (-1) * M := by
              simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
              linarith [hconst]
      rw [hif', ← hsplit]; linarith
    have hw0_T : w (3 / 4) T 0 ≤ -c₀ * M := by
      have hp := hsolT.pde_pos_eq (3 / 4) ⟨by norm_num, by norm_num⟩ T ⟨hT_nn, le_rfl⟩ 0
      have hhit : hitPos lam 0 (3 / 4) T = T - 3 / 4 := by
        change T - (3 / 4 : ℝ) / 1 = T - 3 / 4; ring
      have hhit_pos : ¬ T - 3 / 4 ≤ 0 := by linarith
      have hw0_eq : wPos (w (3 / 4) T) 0 = w (3 / 4) T 0 := rfl
      have hH0 : wPos (H (wPos (w 1 (T - 3 / 4))) (wNeg (w 0 (T - 3 / 4))) (U (T - 3 / 4))) 0 = 0 :=
        rfl
      rw [hw0_eq, hhit] at hp
      split_ifs at hp
      rw [hH0, zero_add] at hp
      let g : ℝ → ℝ := fun s ↦ wPos (Gsrc (X (charPos lam 0 (3 / 4) T s) s)
        (w (charPos lam 0 (3 / 4) T s) s) (charPos lam 0 (3 / 4) T s)) 0
      have hchar_eq : ∀ s, charPos lam 0 (3 / 4) T s = s - (T - 3 / 4) := fun s ↦ by
        change (3 / 4 : ℝ) - 1 * (T - s) = s - (T - 3 / 4); ring
      have hg_eq : ∀ s, g s = (1 / 10) * X (s - (T - 3 / 4)) s (.inl ()) := fun s ↦ by
        change (if (⟨(0 : Fin 4).1, by omega⟩ : Fin 8) = 0 ∨ _ then
          (1 / 10 : ℝ) * X (charPos lam 0 (3 / 4) T s) s (.inl ()) else 0) = _
        rw [hchar_eq s]; simp
      have hg_cont : ContinuousOn g (Icc (T - 3 / 4) T) := by
        have hch : ContinuousOn (fun s ↦ (s - (T - 3 / 4), s)) (Icc (T - 3 / 4) T) :=
          ((continuous_id.sub continuous_const).prodMk continuous_id).continuousOn
        have hX0 := (hX_cont (.inl ())).comp hch fun s hs ↦
          ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hs.1, hT_ge2], hs.2⟩⟩
        exact ((continuousOn_const (c := (1 / 10 : ℝ))).mul hX0).congr fun s _ ↦ hg_eq s
      have hg_int1 : IntervalIntegrable g volume (T - 3 / 4) (T - 1 / 4) :=
        (hg_cont.mono (by
          rw [uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
      have hg_int2 : IntervalIntegrable g volume (T - 1 / 4) T :=
        (hg_cont.mono (by
          rw [uIcc_of_le (by linarith)]
          exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2
      have hpart1 : ∫ s in (T - 3 / 4)..(T - 1 / 4), g s ≤ 0 :=
        integral_nonpos_of_nonpos (by linarith) fun s hs ↦ by
          rw [hg_eq s]
          exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (hX_nonpos _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ s
              ⟨by linarith [hs.1, hT_ge2], by linarith [hs.2]⟩)
      have hpart2 : ∫ s in (T - 1 / 4)..T, g s ≤ -c₀ * M := by
        calc
          ∫ s in (T - 1 / 4)..T, g s
            ≤ ∫ _s in (T - 1 / 4)..T, (-(3 / 1280 : ℝ) * Real.exp (-1) * M) := by
              refine intervalIntegral.integral_mono_on (by linarith)
                hg_int2 intervalIntegrable_const fun s hs ↦ ?_
              rw [hg_eq s]
              have hXs := hX_lb (s - (T - 3 / 4))
                ⟨by linarith [hs.1], by linarith [hs.2]⟩ s ⟨by linarith [hs.1, hT_ge2], hs.2⟩
              linarith
          _ = -c₀ * M := by
              simp only [intervalIntegral.integral_const, smul_eq_mul, c₀]
              ring
      rw [hp]; change ∫ s in (T - 3 / 4)..T, g s ≤ -c₀ * M; rw [← hsplit]; linarith
    have hL2_lb : γ + 1 ≤ riemannFullL2Norm (fun z ↦ w z T) := by
      have habs : c₀ * M ≤ |w (3 / 4) T 0| := by
        rw [abs_of_nonpos (by linarith [mul_pos hc₀_pos hM_pos])]; linarith
      have hpt : |w (3 / 4) T 0| ≤ ‖WithLp.toLp 2 (w (3 / 4) T)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (w (3 / 4) T)) 0
      have hwt_cont : ContinuousOn (fun z ↦ w z T) (Icc 0 1) :=
        continuousOn_pi.mpr fun m ↦
          (hw_cont m).comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ hz ↦ ⟨hz, hT_nn, le_rfl⟩
      exact hc₀M.trans (habs.trans (hpt.trans
        (norm_toLp_le_riemannFullL2Norm hwt_cont (by norm_num))))
    have hL2_ub := hiss T hT_nn
    have hsupH0 : sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) T) = 0 := by
      have h0 : ‖WithLp.toLp 2 (0 : Fin 8 → ℝ)‖ = 0 := by simp
      have himg : (fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) T = {0} := by
        ext y; simp only [mem_image, mem_singleton_iff, H, h0]
        exact ⟨fun ⟨_, _, he⟩ ↦ he.symm, fun he ↦ ⟨0, ⟨le_rfl, hT_nn⟩, he.symm⟩⟩
      rw [himg, csSup_singleton]
    have hX0_cf1 : epsZeroRheology.constCf1 (fun _ ↦ 1) (fun _ ↦ 1) X₀ = 1 :=
      epsZeroRheology_constCf1
    rw [hX0_cf1, hG0_zero, hsupH0, add_zero, add_zero] at hL2_ub
    have hexp_lt : Θ_w * riemannFullL2Norm w₀ * Real.exp (-δ * T) < 1 := by
      have hlog_pos : 0 < Real.log (Θ_w * M + 1) := Real.log_pos (by linarith [mul_pos hΘw hM_pos])
      have hT_gt : Real.log (Θ_w * M + 1) < δ * T := by
        have h1 : (Real.log (Θ_w * M + 1) + 1) / δ ≤ T := le_max_right _ _
        have h2 := (div_le_iff₀ hδ).mp h1
        linarith
      have hexp_bound : Real.exp (-δ * T) < 1 / (Θ_w * M + 1) := by
        rw [show -δ * T = -(δ * T) by ring, Real.exp_neg, one_div,
          inv_lt_inv₀ (Real.exp_pos _) (by linarith [mul_pos hΘw hM_pos])]
        exact (Real.exp_log (by linarith [mul_pos hΘw hM_pos])).symm.trans_lt
          (Real.exp_lt_exp.mpr hT_gt)
      have hmul1 : Θ_w * riemannFullL2Norm w₀ * Real.exp (-δ * T) ≤
          Θ_w * M * Real.exp (-δ * T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₀_norm_le hΘw.le)
          (Real.exp_pos _).le
      have hmul2 : Θ_w * M * Real.exp (-δ * T) < Θ_w * M * (1 / (Θ_w * M + 1)) :=
        mul_lt_mul_of_pos_left hexp_bound (mul_pos hΘw hM_pos)
      have hfrac : Θ_w * M * (1 / (Θ_w * M + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by linarith [mul_pos hΘw hM_pos])]; linarith
      linarith
    linarith [hL2_lb, hL2_ub, hexp_lt]

end Papers.arxiv_2610_22189
