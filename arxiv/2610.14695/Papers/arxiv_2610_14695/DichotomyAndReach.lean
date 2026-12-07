module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_14695.EffectiveSampleSize
public import Papers.arxiv_2610_14695.IntegralRepresentation

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Covariance

/-!
# Dichotomy, Relevance Invariance, Quadratic Growth, and Scan Reach

Formalizes Section 3.4 part 2 (Proposition 3.1, eq. (11)) and Section 4
(Proposition 4.1, Proposition 4.2, Theorem 4.1,
eq. (13), and Section 4.5) of Michael Bücker's "The price of a weak
shadow variable: inference under nonignorable missingness as relevance vanishes"
(`arXiv:2610.14695v3`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ProbabilityTheory Interval

section BinaryDichotomy

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tail coefficient $E\{\pi_0 e^{-k \langle \gamma_X, X \rangle} \mathbf{1}(Y = y_0)\}$
(Proposition 3.1). -/
@[expose] noncomputable def binaryTailCoeff (P : Measure Ω) (π₀ : Ω → ℝ) (X : Ω → E)
    (Y : Ω → ℝ) (y₀ : ℝ) (γX : E) (k : ℕ) : ℝ :=
  ∫ ω, Set.indicator {ω' | Y ω' = y₀}
    (fun ω' ↦ π₀ ω' * exp (-(k : ℝ) * inner ℝ γX (X ω'))) ω ∂P

/-- Definitional expansion of `binaryTailCoeff`. -/
theorem binaryTailCoeff_def (P : Measure Ω) (π₀ : Ω → ℝ) (X : Ω → E) (Y : Ω → ℝ) (y₀ : ℝ) :
    binaryTailCoeff P π₀ X Y y₀ = fun γX (k : ℕ) ↦ ∫ ω, Set.indicator {ω' | Y ω' = y₀}
      (fun ω' ↦ π₀ ω' * exp (-(k : ℝ) * inner ℝ γX (X ω'))) ω ∂P := rfl

/-- Pointwise evaluation of `binaryTailCoeff`. -/
@[simp, grind =]
theorem binaryTailCoeff_apply (P : Measure Ω) (π₀ : Ω → ℝ) (X : Ω → E) (Y : Ω → ℝ) (y₀ : ℝ)
    (γX : E) (k : ℕ) : binaryTailCoeff P π₀ X Y y₀ γX k = ∫ ω, Set.indicator
      {ω' | Y ω' = y₀} (fun ω' ↦ π₀ ω' * exp (-(k : ℝ) * inner ℝ γX (X ω'))) ω ∂P := rfl

private lemma abs_mul_inner_le {γX x : E} {R_X : ℝ} (hγX : ‖γX‖ ≤ R_X) (k : ℕ) :
    |-(k : ℝ) * inner ℝ γX x| ≤ (k : ℝ) * R_X * ‖x‖ := by
  rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg k), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm γX x).trans
    (mul_le_mul_of_nonneg_right hγX (norm_nonneg x))) (Nat.cast_nonneg k)

private lemma aesm_mul_exp_inner {P : Measure Ω} {π₀ : Ω → ℝ} {X : Ω → E}
    (hπ : AEStronglyMeasurable π₀ P) (hX : AEStronglyMeasurable X P) (γX : E) (c : ℝ) :
    AEStronglyMeasurable (fun ω ↦ π₀ ω * exp (c * inner ℝ γX (X ω))) P :=
  hπ.mul ((Real.continuous_exp.comp (continuous_const.mul (continuous_inner.comp
    (continuous_const.prodMk continuous_id)))).comp_aestronglyMeasurable hX)

private lemma integrable_mul_exp_inner_of_bound {P : Measure Ω} {π₀ : Ω → ℝ} {X : Ω → E}
    (hπ_m : AEStronglyMeasurable π₀ P) (hX_m : AEStronglyMeasurable X P)
    (hπ_ov : propensityOverlap P π₀) {R_X : ℝ} {γX : E} (hγX : ‖γX‖ ≤ R_X) {k : ℕ}
    (hk : Integrable (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) P) :
    Integrable (fun ω ↦ π₀ ω * exp (-(k : ℝ) * inner ℝ γX (X ω))) P :=
  hk.mono' (aesm_mul_exp_inner hπ_m hX_m γX (-(k : ℝ))) (hπ_ov.mono fun ω hπ ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg hπ.1.le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (abs_le.mp (abs_mul_inner_le hγX k)).2) hπ.1.le)

private lemma indicator_binary_ae_mk {P : Measure Ω} {Y : Ω → ℝ} (hY_m : AEStronglyMeasurable Y P)
    (y₀ : ℝ) : ∃ s₀ : Set Ω, MeasurableSet s₀ ∧ P.real s₀ = P.real {ω | Y ω = y₀} ∧
      ∀ g : Ω → ℝ, {ω' | Y ω' = y₀}.indicator g =ᵐ[P] s₀.indicator g := by
  let s₀ : Set Ω := {ω | hY_m.mk Y ω = y₀}
  exact ⟨s₀, hY_m.measurable_mk (measurableSet_singleton y₀), (measureReal_congr
    (hY_m.ae_eq_mk.mono fun _ hω ↦ by simp only [s₀, Set.mem_ofPred_eq, hω])).symm,
    fun g ↦ hY_m.ae_eq_mk.mono fun ω hω ↦ by
      have hm : ω ∈ s₀ ↔ Y ω = y₀ := by simp only [s₀, Set.mem_ofPred_eq, hω]
      by_cases hy : Y ω = y₀ <;> simp [Set.indicator, hm, hy]⟩

private lemma binaryTailCoeff_uniform_bounds {P : Measure Ω}
    {π₀ : Ω → ℝ} {X : Ω → E} {Y : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P)
    (hX_m : AEStronglyMeasurable X P) (hY_m : AEStronglyMeasurable Y P)
    (hπ_ov : propensityOverlap P π₀) (y₀ : ℝ) (hy₀ : 0 < P.real {ω | Y ω = y₀}) {R_X : ℝ}
    (hR : 0 ≤ R_X) {k : ℕ} (hk : Integrable (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) P) :
    ∃ a_lo a_hi : ℝ, 0 < a_lo ∧ a_lo ≤ a_hi ∧ ∀ γX : E, ‖γX‖ ≤ R_X →
      a_lo ≤ binaryTailCoeff P π₀ X Y y₀ γX k ∧ binaryTailCoeff P π₀ X Y y₀ γX k ≤ a_hi := by
  obtain ⟨s₀, hs₀, hs₀_real, h_ae⟩ := indicator_binary_ae_mk hY_m y₀
  let g_lo : Ω → ℝ := fun ω ↦ π₀ ω * exp (-(k : ℝ) * R_X * ‖X ω‖)
  have hlo_base : Integrable g_lo P := hk.mono' (hπ_m.mul ((Real.continuous_exp.comp
    (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable hX_m))
    (hπ_ov.mono fun ω hπ ↦ by
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hR) (norm_nonneg (X ω))
      simp only [g_lo, Real.norm_of_nonneg (mul_nonneg hπ.1.le (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hπ.1.le)
  have hmono {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
      (hle : ∀ᵐ ω ∂P, f ω ≤ g ω) : ∫ ω, s₀.indicator f ω ∂P ≤ ∫ ω, s₀.indicator g ω ∂P :=
    integral_mono_ae (hf.indicator hs₀) (hg.indicator hs₀)
      (hle.mono fun ω h ↦ by by_cases hm : ω ∈ s₀ <;> simp [hm, h])
  have hlo_pos : 0 < ∫ ω, s₀.indicator g_lo ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae (hπ_ov.mono fun ω hπ ↦ by
      by_cases hm : ω ∈ s₀ <;> simp [g_lo, hm, mul_nonneg hπ.1.le (Real.exp_pos _).le])
      (hlo_base.indicator hs₀)]
    by_contra hsup
    have hs0 : P s₀ = 0 := measure_mono_null (fun ω hm ↦ if hπ : 0 < π₀ ω then
      Or.inl (by simp [g_lo, hm, hπ.ne']) else Or.inr hπ) (measure_union_null
        (le_antisymm (not_lt.mp hsup) bot_le) (ae_iff.mp (hπ_ov.mono fun _ h ↦ h.1)))
    rw [measureReal_def, hs0, ENNReal.toReal_zero] at hs₀_real; linarith
  refine ⟨∫ ω, s₀.indicator g_lo ω ∂P,
    ∫ ω, s₀.indicator (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) ω ∂P, hlo_pos,
    hmono hlo_base hk (hπ_ov.mono fun ω hπ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by have := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hR) (norm_nonneg (X ω)); linarith))
      hπ.1.le), fun γX hγX ↦ ?_⟩
  have hf := integrable_mul_exp_inner_of_bound hπ_m hX_m hπ_ov hγX hk
  rw [binaryTailCoeff_apply, integral_congr_ae (h_ae _)]
  exact ⟨hmono hlo_base hf (hπ_ov.mono fun ω hπ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by have := (abs_le.mp (abs_mul_inner_le hγX (x := X ω) k)).1; linarith)) hπ.1.le),
    hmono hf hk (hπ_ov.mono fun ω hπ ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (abs_le.mp (abs_mul_inner_le hγX (x := X ω) k)).2) hπ.1.le)⟩

/-- Binary-outcome decomposition of `∫ ω, π₀ ω * exp (-k * w ω) ∂P` (Proposition 3.1). -/
theorem integral_mul_exp_binary_eq {P : Measure Ω} {π₀ : Ω → ℝ} {X : Ω → E} {Y : Ω → ℝ}
    (hπ_m : AEStronglyMeasurable π₀ P) (hX_m : AEStronglyMeasurable X P)
    (hY_m : AEStronglyMeasurable Y P) (hπ_ov : propensityOverlap P π₀)
    (hY_bin : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1) {R_X : ℝ} {γX : E} (hγX : ‖γX‖ ≤ R_X) (γY : ℝ)
    {k : ℕ} (hk : Integrable (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) P) :
    Integrable (fun ω ↦ π₀ ω * exp (-(k : ℝ) * linearPred γX γY (Y ω) (X ω))) P ∧
      ∫ ω, π₀ ω * exp (-(k : ℝ) * linearPred γX γY (Y ω) (X ω)) ∂P =
        exp (-(k : ℝ) * γY) * binaryTailCoeff P π₀ X Y 1 γX k +
          binaryTailCoeff P π₀ X Y 0 γX k := by
  obtain ⟨s₁, hs₁, _, h_ae₁⟩ := indicator_binary_ae_mk hY_m 1
  obtain ⟨s₀, hs₀, _, h_ae₀⟩ := indicator_binary_ae_mk hY_m 0
  have hint := integrable_mul_exp_inner_of_bound hπ_m hX_m hπ_ov hγX hk
  have hi1 := (hint.indicator hs₁).congr (h_ae₁ _).symm
  have hi0 := (hint.indicator hs₀).congr (h_ae₀ _).symm
  have hae : (fun ω ↦ π₀ ω * exp (-(k : ℝ) * linearPred γX γY (Y ω) (X ω))) =ᵐ[P] fun ω ↦
      exp (-(k : ℝ) * γY) * Set.indicator {ω' | Y ω' = 1}
        (fun ω' ↦ π₀ ω' * exp (-(k : ℝ) * inner ℝ γX (X ω'))) ω + Set.indicator {ω' | Y ω' = 0}
        (fun ω' ↦ π₀ ω' * exp (-(k : ℝ) * inner ℝ γX (X ω'))) ω := hY_bin.mono fun ω hω ↦ by
    rcases hω with h0 | h1
    · simp [linearPred_apply, h0]
    · have hne : ω ∉ {ω' | Y ω' = (0 : ℝ)} := by simp [h1]
      have hmem : ω ∈ {ω' | Y ω' = (1 : ℝ)} := by simp [h1]
      simp only [linearPred_apply, h1, mul_one, Set.indicator_of_mem hmem,
        Set.indicator_of_notMem hne, add_zero]; rw [mul_add, Real.exp_add]; ring
  refine ⟨((hi1.const_mul _).add hi0).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add (hi1.const_mul _) hi0, integral_const_mul,
    binaryTailCoeff_apply, binaryTailCoeff_apply]

/-- Closed-form binary formula for `tiltFunctional` (eq. (11)). -/
theorem tiltFunctional_binary_eq {P : Measure Ω} {π₀ : Ω → ℝ} {X : Ω → E} {Y : Ω → ℝ}
    (hπ_m : AEStronglyMeasurable π₀ P) (hX_m : AEStronglyMeasurable X P)
    (hY_m : AEStronglyMeasurable Y P) (hπ_ov : propensityOverlap P π₀)
    (hY_bin : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1) {R_X : ℝ} {γX : E} (hγX : ‖γX‖ ≤ R_X) (γY : ℝ)
    (hmom_rx : ∀ k ∈ ({1, 2} : Finset ℕ),
      Integrable (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) P) :
    propensityMoments P π₀ (fun ω ↦ linearPred γX γY (Y ω) (X ω)) ∧
      tiltFunctional P π₀ (fun ω ↦ linearPred γX γY (Y ω) (X ω)) =
        (exp (-2 * γY) * binaryTailCoeff P π₀ X Y 1 γX 2 + binaryTailCoeff P π₀ X Y 0 γX 2) /
          (exp (-γY) * binaryTailCoeff P π₀ X Y 1 γX 1 + binaryTailCoeff P π₀ X Y 0 γX 1) ^ 2 := by
  have h1 := integral_mul_exp_binary_eq hπ_m hX_m hY_m hπ_ov hY_bin hγX γY (hmom_rx 1 (by simp))
  have h2 := integral_mul_exp_binary_eq hπ_m hX_m hY_m hπ_ov hY_bin hγX γY (hmom_rx 2 (by simp))
  simp only [Nat.cast_one, neg_one_mul, Nat.cast_ofNat] at h1 h2
  exact ⟨⟨h1.1, h2.1⟩, by rw [tiltFunctional_apply, h2.2, h1.2]⟩

/-- **Proposition 3.1 (i) — uniform boundedness** on `‖γX‖ ≤ R_X`. -/
theorem dichotomy_binary_uniform_bounds {P : Measure Ω} {π₀ : Ω → ℝ}
    {X : Ω → E} {Y : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P) (hX_m : AEStronglyMeasurable X P)
    (hY_m : AEStronglyMeasurable Y P) (hπ_ov : propensityOverlap P π₀)
    (hY_bin : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1) (hy1 : 0 < P.real {ω | Y ω = 1})
    (hy0 : 0 < P.real {ω | Y ω = 0}) (R_X : ℝ) (hmom_rx : ∀ k ∈ ({1, 2} : Finset ℕ),
      Integrable (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) P) :
    ∃ Λ_lo Λ_hi : ℝ, 0 < Λ_lo ∧ Λ_lo ≤ Λ_hi ∧ ∀ (γX : E) (γY : ℝ), ‖γX‖ ≤ R_X →
      Λ_lo ≤ tiltFunctional P π₀ (fun ω ↦ linearPred γX γY (Y ω) (X ω)) ∧
        tiltFunctional P π₀ (fun ω ↦ linearPred γX γY (Y ω) (X ω)) ≤ Λ_hi := by
  by_cases hR : 0 ≤ R_X
  · have hbnd (y₀ : ℝ) (hy : 0 < P.real {ω | Y ω = y₀}) (k : ℕ) (hk : k ∈ ({1, 2} : Finset ℕ)) :=
      binaryTailCoeff_uniform_bounds hπ_m hX_m hY_m hπ_ov y₀ hy hR (hmom_rx k hk)
    obtain ⟨a1_lo, a1_hi, ha1_lo, ha1_le, ha1⟩ := hbnd 1 hy1 1 (by simp)
    obtain ⟨a2_lo, a2_hi, ha2_lo, ha2_le, ha2⟩ := hbnd 1 hy1 2 (by simp)
    obtain ⟨b1_lo, b1_hi, hb1_lo, hb1_le, hb1⟩ := hbnd 0 hy0 1 (by simp)
    obtain ⟨b2_lo, b2_hi, hb2_lo, hb2_le, hb2⟩ := hbnd 0 hy0 2 (by simp)
    have ha1_hi := ha1_lo.trans_le ha1_le; have hb1_hi := hb1_lo.trans_le hb1_le
    let Λ_lo := (1 / 2 : ℝ) * min (a2_lo / a1_hi ^ 2) (b2_lo / b1_hi ^ 2)
    let Λ_hi := max (a2_hi / a1_lo ^ 2) (b2_hi / b1_lo ^ 2)
    have hΛ_pos : 0 < Λ_lo := mul_pos (by positivity)
      (lt_min (div_pos ha2_lo (sq_pos_of_pos ha1_hi)) (div_pos hb2_lo (sq_pos_of_pos hb1_hi)))
    have hΛ_le : Λ_lo ≤ Λ_hi :=
      have hm := min_le_left (a2_lo / a1_hi ^ 2) (b2_lo / b1_hi ^ 2)
      have h1 := div_le_div₀ (ha2_lo.le.trans ha2_le) ha2_le (sq_pos_of_pos ha1_lo)
        (sq_le_sq' (by linarith) ha1_le)
      ((by dsimp only [Λ_lo] at hΛ_pos ⊢; linarith : Λ_lo ≤ a2_lo / a1_hi ^ 2).trans h1).trans
        (le_max_left _ _)
    refine ⟨Λ_lo, Λ_hi, hΛ_pos, hΛ_le, fun γX γY hγX ↦ ?_⟩
    rw [(tiltFunctional_binary_eq hπ_m hX_m hY_m hπ_ov hY_bin hγX γY hmom_rx).2,
      show -2 * γY = -γY + -γY by ring, Real.exp_add, ← sq]
    set u := exp (-γY); have hu_pos := Real.exp_pos (-γY)
    set A1 := binaryTailCoeff P π₀ X Y 1 γX 1; set B1 := binaryTailCoeff P π₀ X Y 0 γX 1
    have hden_pos : 0 < u * A1 + B1 := by nlinarith [(ha1 γX hγX).1, (hb1 γX hγX).1]
    refine ⟨(le_div_iff₀ (sq_pos_of_pos hden_pos)).mpr ?_,
      (div_le_iff₀ (sq_pos_of_pos hden_pos)).mpr ?_⟩
    · have h1 := add_le_add (mul_le_mul_of_nonneg_left (ha1 γX hγX).2 hu_pos.le) (hb1 γX hγX).2
      have hden : (u * A1 + B1) ^ 2 ≤ 2 * (u ^ 2 * a1_hi ^ 2 + b1_hi ^ 2) := by
        nlinarith [sq_nonneg (u * a1_hi - b1_hi), hden_pos]
      have hma : 2 * Λ_lo * a1_hi ^ 2 ≤ a2_lo := by
        have := (le_div_iff₀ (sq_pos_of_pos ha1_hi)).mp
          (min_le_left (a2_lo / a1_hi ^ 2) (b2_lo / b1_hi ^ 2)); dsimp only [Λ_lo]; linarith
      have hmb : 2 * Λ_lo * b1_hi ^ 2 ≤ b2_lo := by
        have := (le_div_iff₀ (sq_pos_of_pos hb1_hi)).mp
          (min_le_right (a2_lo / a1_hi ^ 2) (b2_lo / b1_hi ^ 2)); dsimp only [Λ_lo]; linarith
      nlinarith [(ha2 γX hγX).1, (hb2 γX hγX).1, sq_nonneg u,
        mul_le_mul_of_nonneg_left hden hΛ_pos.le]
    · have h1 := mul_le_mul_of_nonneg_left (ha1 γX hγX).1 hu_pos.le; have h2 := (hb1 γX hγX).1
      have hden : u ^ 2 * a1_lo ^ 2 + b1_lo ^ 2 ≤ (u * A1 + B1) ^ 2 := by
        nlinarith [mul_pos hu_pos ha1_lo, hb1_lo]
      have hma := (div_le_iff₀ (sq_pos_of_pos ha1_lo)).mp
        (le_max_left (a2_hi / a1_lo ^ 2) (b2_hi / b1_lo ^ 2))
      have hmb := (div_le_iff₀ (sq_pos_of_pos hb1_lo)).mp
        (le_max_right (a2_hi / a1_lo ^ 2) (b2_hi / b1_lo ^ 2))
      nlinarith [(ha2 γX hγX).2, (hb2 γX hγX).2, sq_nonneg u,
        mul_le_mul_of_nonneg_left hden (hΛ_pos.le.trans hΛ_le)]
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun γX _ hγX ↦ absurd ((norm_nonneg γX).trans hγX) hR⟩

/-- Curve version of `dichotomy_binary_uniform_bounds` (Proposition 3.1). -/
theorem dichotomy_binary_bounded {ι : Type*} {P : Measure Ω} {π₀ : Ω → ℝ}
    {X : Ω → E} {Y : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P) (hX_m : AEStronglyMeasurable X P)
    (hY_m : AEStronglyMeasurable Y P) (hπ_ov : propensityOverlap P π₀)
    (hY_bin : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1) (hy1 : 0 < P.real {ω | Y ω = 1})
    (hy0 : 0 < P.real {ω | Y ω = 0}) {R_X : ℝ} (hmom_rx : ∀ k ∈ ({1, 2} : Finset ℕ),
      Integrable (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) P)
    (γX : ι → E) (γY : ι → ℝ) (hγX : ∀ s, ‖γX s‖ ≤ R_X) :
    ∃ Λ_lo Λ_hi : ℝ, 0 < Λ_lo ∧ Λ_lo ≤ Λ_hi ∧ ∀ s : ι,
      Λ_lo ≤ tiltFunctional P π₀ (fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω)) ∧
        tiltFunctional P π₀ (fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω)) ≤ Λ_hi :=
  let ⟨Λ_lo, Λ_hi, hpos, hle, hbdd⟩ :=
    dichotomy_binary_uniform_bounds hπ_m hX_m hY_m hπ_ov hY_bin hy1 hy0 R_X hmom_rx
  ⟨Λ_lo, Λ_hi, hpos, hle, fun s ↦ hbdd (γX s) (γY s) (hγX s)⟩

/-- Continuity of `binaryTailCoeff` in `γX` on `Metric.closedBall 0 R_X`. -/
theorem continuousOn_binaryTailCoeff {P : Measure Ω} {π₀ : Ω → ℝ} {X : Ω → E} {Y : Ω → ℝ}
    (hπ_m : AEStronglyMeasurable π₀ P) (hX_m : AEStronglyMeasurable X P)
    (hY_m : AEStronglyMeasurable Y P) (hπ_ov : propensityOverlap P π₀) (y₀ R_X : ℝ) {k : ℕ}
    (hk : Integrable (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) P) :
    ContinuousOn (fun γX : E ↦ binaryTailCoeff P π₀ X Y y₀ γX k) (Metric.closedBall 0 R_X) := by
  obtain ⟨s₀, hs₀, _, h_ae⟩ := indicator_binary_ae_mk hY_m y₀
  intro γX₀ _; rw [ContinuousWithinAt]; simp_rw [binaryTailCoeff_apply, integral_congr_ae (h_ae _)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) (eventually_nhdsWithin_of_forall fun γX _ ↦
      (aesm_mul_exp_inner hπ_m hX_m γX (-(k : ℝ))).indicator hs₀)
    (eventually_nhdsWithin_of_forall fun γX (hγX : γX ∈ Metric.closedBall 0 R_X) ↦
      hπ_ov.mono fun ω hπ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hγX
        by_cases hmem : ω ∈ s₀
        · simp only [Set.indicator_of_mem hmem,
            Real.norm_of_nonneg (mul_nonneg hπ.1.le (exp_pos _).le)]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (abs_le.mp (abs_mul_inner_le hγX (x := X ω) k)).2) hπ.1.le
        · simp [hmem, mul_nonneg hπ.1.le (Real.exp_pos _).le])
    hk (Filter.Eventually.of_forall fun ω ↦ by
      by_cases hmem : ω ∈ s₀
      · simp only [Set.indicator_of_mem hmem]
        exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_inner.comp (continuous_id.prodMk continuous_const))))).continuousWithinAt
      · simp [hmem, tendsto_const_nhds])

private lemma binaryTailCoeff_pos_of_norm_le {P : Measure Ω} {π₀ : Ω → ℝ}
    {X : Ω → E} {Y : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P) (hX_m : AEStronglyMeasurable X P)
    (hY_m : AEStronglyMeasurable Y P) (hπ_ov : propensityOverlap P π₀) (y₀ : ℝ)
    (hy₀ : 0 < P.real {ω | Y ω = y₀}) {R_X : ℝ} {γX : E} (hγX : ‖γX‖ ≤ R_X) {k : ℕ}
    (hk : Integrable (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) P) :
    0 < binaryTailCoeff P π₀ X Y y₀ γX k :=
  let ⟨_, _, ha_lo, _, ha⟩ := binaryTailCoeff_uniform_bounds hπ_m hX_m hY_m hπ_ov
    y₀ hy₀ ((norm_nonneg γX).trans hγX) hk
  ha_lo.trans_le (ha γX hγX).1

private lemma tendsto_binaryTailCoeff_of_tendsto {ι : Type*} {P : Measure Ω} {π₀ : Ω → ℝ}
    {X : Ω → E} {Y : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P) (hX_m : AEStronglyMeasurable X P)
    (hY_m : AEStronglyMeasurable Y P) (hπ_ov : propensityOverlap P π₀) (y₀ R_X : ℝ) {k : ℕ}
    (hk : Integrable (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) P)
    {l : Filter ι} {γX : ι → E} {γX_lim : E} (hγX_norm : ‖γX_lim‖ ≤ R_X)
    (hγX_bound : ∀ᶠ s in l, ‖γX s‖ ≤ R_X) (hγX_tend : Tendsto γX l (𝓝 γX_lim)) :
    Tendsto (fun s ↦ binaryTailCoeff P π₀ X Y y₀ (γX s) k) l
      (𝓝 (binaryTailCoeff P π₀ X Y y₀ γX_lim k)) :=
  ((continuousOn_binaryTailCoeff hπ_m hX_m hY_m hπ_ov y₀ R_X hk).continuousWithinAt
    (by simpa only [Metric.mem_closedBall, dist_zero_right])).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγX_tend
      (hγX_bound.mono fun _ hs ↦ by simpa only [Metric.mem_closedBall, dist_zero_right]))

/-- **Proposition 3.1 (i), $\gamma_Y \to -\infty$**. -/
theorem dichotomy_binary_limit_neg {ι : Type*} {P : Measure Ω}
    {π₀ : Ω → ℝ} {X : Ω → E} {Y : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P)
    (hX_m : AEStronglyMeasurable X P) (hY_m : AEStronglyMeasurable Y P)
    (hπ_ov : propensityOverlap P π₀) (hY_bin : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1)
    (hy1 : 0 < P.real {ω | Y ω = 1}) {R_X : ℝ} (hmom_rx : ∀ k ∈ ({1, 2} : Finset ℕ),
      Integrable (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) P)
    {l : Filter ι} {γX : ι → E} {γY : ι → ℝ} {γX_lim : E} (hγX_norm : ‖γX_lim‖ ≤ R_X)
    (hγX_bound : ∀ᶠ s in l, ‖γX s‖ ≤ R_X) (hγX_tend : Tendsto γX l (𝓝 γX_lim))
    (hγY_tend : Tendsto γY l atBot) :
    0 < binaryTailCoeff P π₀ X Y 1 γX_lim 1 ∧
      0 < binaryTailCoeff P π₀ X Y 1 γX_lim 2 / (binaryTailCoeff P π₀ X Y 1 γX_lim 1) ^ 2 ∧
      Tendsto (fun s ↦ tiltFunctional P π₀ (fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω))) l
        (𝓝 (binaryTailCoeff P π₀ X Y 1 γX_lim 2 /
          (binaryTailCoeff P π₀ X Y 1 γX_lim 1) ^ 2)) := by
  have hA1 := binaryTailCoeff_pos_of_norm_le hπ_m hX_m hY_m hπ_ov 1 hy1 hγX_norm
    (hmom_rx 1 (by simp))
  have hA2 := binaryTailCoeff_pos_of_norm_le hπ_m hX_m hY_m hπ_ov 1 hy1 hγX_norm
    (hmom_rx 2 (by simp))
  have hc y₀ k hk := tendsto_binaryTailCoeff_of_tendsto hπ_m hX_m hY_m hπ_ov y₀ R_X
    (hmom_rx k hk) hγX_norm hγX_bound hγX_tend
  have hrat := ((hc 1 2 (by simp)).add ((Real.tendsto_exp_atBot.comp
    (hγY_tend.const_mul_atBot zero_lt_two)).mul (hc 0 2 (by simp)))).div
    (((hc 1 1 (by simp)).add ((Real.tendsto_exp_atBot.comp hγY_tend).mul
      (hc 0 1 (by simp)))).pow 2)
    (pow_ne_zero 2 (by simpa only [zero_mul, add_zero] using hA1.ne'))
  simp only [zero_mul, add_zero] at hrat
  refine ⟨hA1, div_pos hA2 (sq_pos_of_pos hA1), hrat.congr' (hγX_bound.mono fun s hs ↦ ?_)⟩
  dsimp only [Pi.div_apply, Function.comp_def]
  rw [(tiltFunctional_binary_eq hπ_m hX_m hY_m hπ_ov hY_bin hs (γY s) hmom_rx).2,
    show -2 * γY s = -γY s + -γY s by ring, Real.exp_add, ← sq, Real.exp_neg,
    show 2 * γY s = γY s + γY s by ring, Real.exp_add, ← sq]
  field_simp [(Real.exp_pos (γY s)).ne']

/-- **Proposition 3.1 (i), $\gamma_Y \to +\infty$**. -/
theorem dichotomy_binary_limit_pos {ι : Type*} {P : Measure Ω}
    {π₀ : Ω → ℝ} {X : Ω → E} {Y : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P)
    (hX_m : AEStronglyMeasurable X P) (hY_m : AEStronglyMeasurable Y P)
    (hπ_ov : propensityOverlap P π₀) (hY_bin : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1)
    (hy0 : 0 < P.real {ω | Y ω = 0}) {R_X : ℝ} (hmom_rx : ∀ k ∈ ({1, 2} : Finset ℕ),
      Integrable (fun ω ↦ π₀ ω * exp ((k : ℝ) * R_X * ‖X ω‖)) P)
    {l : Filter ι} {γX : ι → E} {γY : ι → ℝ} {γX_lim : E} (hγX_norm : ‖γX_lim‖ ≤ R_X)
    (hγX_bound : ∀ᶠ s in l, ‖γX s‖ ≤ R_X) (hγX_tend : Tendsto γX l (𝓝 γX_lim))
    (hγY_tend : Tendsto γY l atTop) :
    0 < binaryTailCoeff P π₀ X Y 0 γX_lim 1 ∧
      0 < binaryTailCoeff P π₀ X Y 0 γX_lim 2 / (binaryTailCoeff P π₀ X Y 0 γX_lim 1) ^ 2 ∧
      Tendsto (fun s ↦ tiltFunctional P π₀ (fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω))) l
        (𝓝 (binaryTailCoeff P π₀ X Y 0 γX_lim 2 /
          (binaryTailCoeff P π₀ X Y 0 γX_lim 1) ^ 2)) := by
  have hB1 := binaryTailCoeff_pos_of_norm_le hπ_m hX_m hY_m hπ_ov 0 hy0 hγX_norm
    (hmom_rx 1 (by simp))
  have hB2 := binaryTailCoeff_pos_of_norm_le hπ_m hX_m hY_m hπ_ov 0 hy0 hγX_norm
    (hmom_rx 2 (by simp))
  have hc y₀ k hk := tendsto_binaryTailCoeff_of_tendsto hπ_m hX_m hY_m hπ_ov y₀ R_X
    (hmom_rx k hk) hγX_norm hγX_bound hγX_tend
  have hexp2 : Tendsto (fun s ↦ exp (-2 * γY s)) l (𝓝 0) := Real.tendsto_exp_atBot.comp
    (by simpa only [Function.comp_def, ← neg_mul] using
      tendsto_neg_atTop_atBot.comp (hγY_tend.const_mul_atTop zero_lt_two))
  have hrat := ((hexp2.mul (hc 1 2 (by simp))).add (hc 0 2 (by simp))).div
    ((((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hγY_tend)).mul
      (hc 1 1 (by simp))).add (hc 0 1 (by simp))).pow 2)
    (pow_ne_zero 2 (by simpa only [zero_mul, zero_add] using hB1.ne'))
  simp only [zero_mul, zero_add] at hrat
  refine ⟨hB1, div_pos hB2 (sq_pos_of_pos hB1), hrat.congr' (hγX_bound.mono fun s hs ↦ ?_)⟩
  dsimp only [Pi.div_apply, Function.comp_def]
  rw [(tiltFunctional_binary_eq hπ_m hX_m hY_m hπ_ov hY_bin hs (γY s) hmom_rx).2]

end BinaryDichotomy

section QuadraticDichotomy

private lemma propensityMoments_of_integrableExpSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) {T : ℝ}
    (hT : T ∈ integrableExpSet (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀))
    (h2T : 2 * T ∈ integrableExpSet (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀)) :
    propensityMoments P π₀ (fun ω ↦ T * w ω) := by
  refine ⟨?_, ?_⟩ <;> rw [← integrable_piZeroWeightedLaw_iff hπ_m hπ_ov]
  · exact hT.congr (ae_of_all _ fun ω ↦ by ring_nf)
  · exact h2T.congr (ae_of_all _ fun ω ↦ by ring_nf)

private lemma tiltRatio_smul_one_eq {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (w : Ω → ℝ) (T : ℝ) : tiltRatio (fun ω ↦ -(T * w ω)) Q 1 = tiltRatio (fun ω ↦ -w ω) Q T := by
  simp only [tiltRatio_apply, mgf]; congr 1 <;> congr 2 with ω <;> ring_nf

private lemma tiltFunctional_nonneg_of_overlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π₀ w : Ω → ℝ} (hπ_ov : propensityOverlap P π₀) : 0 ≤ tiltFunctional P π₀ w :=
  tiltFunctional_apply P π₀ w ▸ div_nonneg (integral_nonneg_of_ae (hπ_ov.mono fun _ h ↦
    mul_nonneg h.1.le (Real.exp_pos _).le)) (sq_nonneg _)

private lemma pos_of_pos_log_of_nonneg {x : ℝ} (hx : 0 ≤ x) (hlog : 0 < Real.log x) : 0 < x :=
  hx.eq_or_lt.elim (fun h0 ↦ by rw [← h0, Real.log_zero] at hlog; exact absurd hlog (lt_irrefl 0))
    id

private lemma tendsto_tiltFunctional_of_log {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π₀ : Ω → ℝ} {l : Filter ι} {w : ι → Ω → ℝ} (hπ_ov : propensityOverlap P π₀)
    (hlog : Tendsto (fun s ↦ Real.log (tiltFunctional P π₀ (w s))) l atTop) :
    Tendsto (fun s ↦ tiltFunctional P π₀ (w s)) l atTop :=
  tendsto_atTop.mpr fun b ↦ (hlog.eventually (eventually_ge_atTop (Real.log (max 2 b)))).mono
    fun _ hT ↦ (le_max_right 2 b).trans ((Real.log_le_log_iff (by positivity)
      (pos_of_pos_log_of_nonneg (tiltFunctional_nonneg_of_overlap hπ_ov)
        (lt_of_lt_of_le (Real.log_pos (by linarith [le_max_left (2 : ℝ) b])) hT))).mp hT)

/-- **Proposition 3.1 (ii), variance sandwich for $\log \Lambda(T w)$**. -/
theorem log_tiltFunctional_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) {T v_lo v_hi : ℝ} (hT : 0 ≤ T)
    (hK : Set.Icc 0 (2 * T) ⊆ interior (integrableExpSet (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀)))
    (hbdd : ∀ s ∈ Set.Icc 0 (2 * T),
      v_lo ≤ tiltedVariance (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀) s ∧
        tiltedVariance (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀) s ≤ v_hi) :
    (2 * v_lo - v_hi) * T ^ 2 - Real.log (∫ ω, π₀ ω ∂P) ≤
        Real.log (tiltFunctional P π₀ (fun ω ↦ T * w ω)) ∧
      Real.log (tiltFunctional P π₀ (fun ω ↦ T * w ω)) ≤
        (2 * v_hi - v_lo) * T ^ 2 - Real.log (∫ ω, π₀ ω ∂P) := by
  let Q := piZeroWeightedLaw P π₀; have := isProbabilityMeasure_piZeroWeightedLaw hπ_m hπ_ov
  have hT_m := interior_subset (hK ⟨hT, by linarith⟩)
  have h2T_m := interior_subset (hK ⟨by linarith, le_rfl⟩)
  have hmom := propensityMoments_of_integrableExpSet hπ_m hπ_ov hT_m h2T_m
  rw [tiltFunctional_eq_div_tiltRatio_neg_piZeroWeightedLaw hπ_m hπ_ov hmom,
    tiltRatio_smul_one_eq, Real.log_div (tiltRatio_pos hT_m h2T_m).ne'
      (integral_pos_of_propensityOverlap hπ_m hπ_ov).ne']
  have hs := log_tiltRatio_sandwich hT hK hbdd; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **Proposition 3.1 (ii), quadratic tail explosion** for `0 < 2 * v_lo - v_hi`. -/
theorem dichotomy_tail_quadratic_growth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) {v_lo v_hi : ℝ} (hv : 0 < 2 * v_lo - v_hi)
    (hK : Set.Ici (0 : ℝ) ⊆ interior (integrableExpSet (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀)))
    (hbdd : ∀ s ∈ Set.Ici (0 : ℝ),
      v_lo ≤ tiltedVariance (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀) s ∧
        tiltedVariance (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀) s ≤ v_hi) :
    Tendsto (fun T ↦ Real.log (tiltFunctional P π₀ (fun ω ↦ T * w ω))) atTop atTop ∧
      Tendsto (fun T ↦ tiltFunctional P π₀ (fun ω ↦ T * w ω)) atTop atTop :=
  have hlog := tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ (log_tiltFunctional_sandwich hπ_m hπ_ov hT
      (fun _ hs ↦ hK hs.1) (fun s hs ↦ hbdd s hs.1)).1)
    (((tendsto_pow_atTop (by norm_num)).const_mul_atTop hv).atTop_add
      (tendsto_const_nhds (x := -Real.log (∫ ω, π₀ ω ∂P))))
  ⟨hlog, tendsto_tiltFunctional_of_log hπ_ov hlog⟩

/-- Unit-normalized tilting variable `-(\langle γ_X, X \rangle + γ_Y Y) / |γ_Y|`. -/
@[expose] noncomputable def unitCurveTilt {Ω E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γX : E) (γY : ℝ) (Y : Ω → ℝ) (X : Ω → E) (ω : Ω) : ℝ :=
  -(linearPred γX γY (Y ω) (X ω)) / |γY|

/-- Definitional expansion of `unitCurveTilt`. -/
theorem unitCurveTilt_def {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γX : E) (γY : ℝ) (Y : Ω → ℝ) (X : Ω → E) :
    unitCurveTilt γX γY Y X = fun ω ↦ -(linearPred γX γY (Y ω) (X ω)) / |γY| := rfl

/-- Pointwise evaluation of `unitCurveTilt`. -/
@[simp, grind =]
theorem unitCurveTilt_apply {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γX : E) (γY : ℝ) (Y : Ω → ℝ) (X : Ω → E) (ω : Ω) :
    unitCurveTilt γX γY Y X ω = -(linearPred γX γY (Y ω) (X ω)) / |γY| := rfl

/-- Rescaling identity `|γY| * unitCurveTilt γX γY Y X ω = -linearPred ...` for `γY ≠ 0`. -/
theorem unitCurveTilt_eq {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γX : E) {γY : ℝ} (hγY : γY ≠ 0) (Y : Ω → ℝ) (X : Ω → E) (ω : Ω) :
    unitCurveTilt γX γY Y X ω = -((γY / |γY|) * Y ω + inner ℝ (|γY|⁻¹ • γX) (X ω)) ∧
      |γY| * unitCurveTilt γX γY Y X ω = -(linearPred γX γY (Y ω) (X ω)) := by
  have habs : |γY| ≠ 0 := abs_ne_zero.mpr hγY
  refine ⟨?_, by simp only [unitCurveTilt_apply, mul_div_cancel₀ _ habs]⟩
  simp only [unitCurveTilt_apply, linearPred_apply, real_inner_smul_left]; field_simp [habs]; ring

/-- **Proposition 3.1 (ii), moving-curve sandwich** along `|γY s| → ∞`. -/
theorem dichotomy_tail_curve_growth {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P] {π₀ : Ω → ℝ} {X : Ω → E}
    {Y : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    {l : Filter ι} {γX : ι → E} {γY : ι → ℝ} (hγY_tend : Tendsto (fun s ↦ |γY s|) l atTop)
    {v_lo v_hi : ℝ}
    (hK : ∀ᶠ s in l, Set.Icc 0 (2 * |γY s|) ⊆
      interior (integrableExpSet (unitCurveTilt (γX s) (γY s) Y X) (piZeroWeightedLaw P π₀)))
    (hbdd : ∀ᶠ s in l, ∀ t ∈ Set.Icc 0 (2 * |γY s|),
      v_lo ≤ tiltedVariance (unitCurveTilt (γX s) (γY s) Y X) (piZeroWeightedLaw P π₀) t ∧
        tiltedVariance (unitCurveTilt (γX s) (γY s) Y X) (piZeroWeightedLaw P π₀) t ≤ v_hi) :
    (∀ᶠ s in l,
      (2 * v_lo - v_hi) - Real.log (∫ ω, π₀ ω ∂P) / (γY s) ^ 2 ≤
        Real.log (tiltFunctional P π₀ (fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω))) /
          (γY s) ^ 2 ∧
      Real.log (tiltFunctional P π₀ (fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω))) /
        (γY s) ^ 2 ≤ (2 * v_hi - v_lo) - Real.log (∫ ω, π₀ ω ∂P) / (γY s) ^ 2) ∧
    (∀ ε > 0, ∀ᶠ s in l,
      (2 * v_lo - v_hi) - ε ≤
        Real.log (tiltFunctional P π₀ (fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω))) /
          (γY s) ^ 2 ∧
      Real.log (tiltFunctional P π₀ (fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω))) /
        (γY s) ^ 2 ≤ (2 * v_hi - v_lo) + ε) ∧
    (0 < 2 * v_lo - v_hi →
      Tendsto (fun s ↦ tiltFunctional P π₀ (fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω)))
        l atTop) := by
  have hγY_ne : ∀ᶠ s in l, γY s ≠ 0 :=
    (hγY_tend.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ hs ↦ abs_pos.mp hs
  have hsq : Tendsto (fun s ↦ (γY s) ^ 2) l atTop :=
    ((tendsto_pow_atTop (n := 2) (by norm_num)).comp hγY_tend).congr fun s ↦ sq_abs (γY s)
  have hev_sand : ∀ᶠ s in l,
      (2 * v_lo - v_hi) - Real.log (∫ ω, π₀ ω ∂P) / (γY s) ^ 2 ≤
        Real.log (tiltFunctional P π₀ (fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω))) /
          (γY s) ^ 2 ∧
      Real.log (tiltFunctional P π₀ (fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω))) /
        (γY s) ^ 2 ≤ (2 * v_hi - v_lo) - Real.log (∫ ω, π₀ ω ∂P) / (γY s) ^ 2 := by
    filter_upwards [hK, hbdd, hγY_ne] with s hsK hsbdd hs_ne
    let w₀ : Ω → ℝ := fun ω ↦ -unitCurveTilt (γX s) (γY s) Y X ω
    have hw₀ : (fun ω ↦ -w₀ ω) = unitCurveTilt (γX s) (γY s) Y X := by ext ω; simp [w₀]
    have hs_eq : (fun ω ↦ |γY s| * w₀ ω) = fun ω ↦ linearPred (γX s) (γY s) (Y ω) (X ω) := by
      ext ω; have := (unitCurveTilt_eq (γX s) hs_ne Y X ω).2; dsimp only [w₀]; linarith
    have hlog := log_tiltFunctional_sandwich hπ_m hπ_ov (abs_nonneg (γY s))
      (by rwa [hw₀]) (by simpa only [hw₀] using hsbdd)
    rw [hs_eq, sq_abs] at hlog; have hpos : 0 < (γY s) ^ 2 := sq_pos_iff.mpr hs_ne
    exact ⟨by rw [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']; exact hlog.1,
      by rw [div_le_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']; exact hlog.2⟩
  have hzero : Tendsto (fun s ↦ Real.log (∫ ω, π₀ ω ∂P) / (γY s) ^ 2) l (𝓝 0) := by
    simpa only [div_zero] using tendsto_const_nhds.div_atTop hsq
  refine ⟨hev_sand, fun ε hε ↦ ?_, fun hv ↦ tendsto_tiltFunctional_of_log hπ_ov (tendsto_atTop_mono'
    l (by filter_upwards [hev_sand, hγY_ne] with s hs hs_ne
          have hpos : 0 < (γY s) ^ 2 := sq_pos_iff.mpr hs_ne
          have h1 := (le_div_iff₀ hpos).mp hs.1; rwa [sub_mul, div_mul_cancel₀ _ hpos.ne'] at h1)
      ((hsq.const_mul_atTop hv).atTop_add (tendsto_const_nhds (x := -Real.log (∫ ω, π₀ ω ∂P)))))⟩
  filter_upwards [hev_sand, (Metric.tendsto_nhds.mp hzero ε hε).mono fun s hs ↦ by
    rw [Real.dist_eq, sub_zero] at hs; exact abs_le.mp hs.le] with s hs hb
  exact ⟨by linarith [hs.1, hb.2], by linarith [hs.2, hb.1]⟩

end QuadraticDichotomy

/-! ### Proposition 4.1: Invariance under shadow relevance `ρ` -/

section RelevanceInvariance

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_linearPred_tuple (γX : E) (γY : ℝ) :
    Continuous (fun q : ℝ × E × ℝ ↦ linearPred γX γY q.2.2 q.2.1) := by
  simp_rw [linearPred_apply]
  exact (continuous_inner.comp (continuous_const.prodMk (continuous_fst.comp continuous_snd))).add
    (continuous_const.mul (continuous_snd.comp continuous_snd))

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Proposition 4.1**: `tiltFunctional` depends only on `P.map (π₀, X, Y)`. -/
theorem tiltFunctional_eq_map_piXY {P : Measure Ω} {π₀ : Ω → ℝ} {X : Ω → E} {Y : Ω → ℝ}
    (h_meas : AEMeasurable (fun ω ↦ (π₀ ω, X ω, Y ω)) P) (γX : E) (γY : ℝ) :
    tiltFunctional P π₀ (fun ω ↦ linearPred γX γY (Y ω) (X ω)) =
      tiltFunctional (P.map (fun ω ↦ (π₀ ω, X ω, Y ω))) Prod.fst
        (fun q ↦ linearPred γX γY q.2.2 q.2.1) := by
  have hm (c : ℝ) : AEStronglyMeasurable
      (fun q : ℝ × E × ℝ ↦ q.1 * exp (c * linearPred γX γY q.2.2 q.2.1))
      (P.map (fun ω ↦ (π₀ ω, X ω, Y ω))) :=
    (continuous_fst.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_linearPred_tuple γX γY)))).aestronglyMeasurable
  have h1 := integral_map h_meas (hm (-1)); have h2 := integral_map h_meas (hm (-2))
  simp only [neg_one_mul] at h1; simp only [tiltFunctional_apply, h1, h2]

/-- Equality of `tiltFunctional` under matching pushforward laws of `(π₀, X, Y)`. -/
theorem tiltFunctional_eq_of_map_eq {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {π₀ : Ω → ℝ} {X : Ω → E} {Y : Ω → ℝ} {π₀' : Ω' → ℝ} {X' : Ω' → E}
    {Y' : Ω' → ℝ} (h_meas : AEMeasurable (fun ω ↦ (π₀ ω, X ω, Y ω)) P)
    (h_meas' : AEMeasurable (fun ω' ↦ (π₀' ω', X' ω', Y' ω')) P')
    (hmap : P.map (fun ω ↦ (π₀ ω, X ω, Y ω)) = P'.map (fun ω' ↦ (π₀' ω', X' ω', Y' ω')))
    (γX : E) (γY : ℝ) :
    tiltFunctional P π₀ (fun ω ↦ linearPred γX γY (Y ω) (X ω)) =
      tiltFunctional P' π₀' (fun ω' ↦ linearPred γX γY (Y' ω') (X' ω')) := by
  rw [tiltFunctional_eq_map_piXY h_meas, tiltFunctional_eq_map_piXY h_meas', hmap]

/-- Equality of `popESS` under matching pushforward laws of `(π₀, X, Y)`. -/
theorem popESS_eq_of_map_eq {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {π₀ : Ω → ℝ} {X : Ω → E} {Y : Ω → ℝ} {π₀' : Ω' → ℝ} {X' : Ω' → E} {Y' : Ω' → ℝ}
    (h_meas : AEMeasurable (fun ω ↦ (π₀ ω, X ω, Y ω)) P)
    (h_meas' : AEMeasurable (fun ω' ↦ (π₀' ω', X' ω', Y' ω')) P')
    (hmap : P.map (fun ω ↦ (π₀ ω, X ω, Y ω)) = P'.map (fun ω' ↦ (π₀' ω', X' ω', Y' ω')))
    (n : ℕ) (γX : E) (γY : ℝ) :
    popESS n P π₀ (fun ω ↦ linearPred γX γY (Y ω) (X ω)) =
      popESS n P' π₀' (fun ω' ↦ linearPred γX γY (Y' ω') (X' ω')) := by
  have hint : ∫ ω, π₀ ω ∂P = ∫ ω', π₀' ω' ∂P' := by
    rw [← integral_map h_meas continuous_fst.aestronglyMeasurable,
      ← integral_map h_meas' continuous_fst.aestronglyMeasurable, hmap]
  simp only [popESS_apply, hint, tiltFunctional_eq_of_map_eq h_meas h_meas' hmap]

private lemma piZeroWeightedLaw_map_linearPred_eq {P : Measure Ω} {π₀ : Ω → ℝ} {X : Ω → E}
    {Y : Ω → ℝ} (h_meas : AEMeasurable (fun ω ↦ (π₀ ω, X ω, Y ω)) P) (γX : E) (γY : ℝ) :
    (piZeroWeightedLaw P π₀).map (fun ω ↦ -linearPred γX γY (Y ω) (X ω)) =
      (piZeroWeightedLaw (P.map (fun ω ↦ (π₀ ω, X ω, Y ω))) Prod.fst).map
        (fun q ↦ -linearPred γX γY q.2.2 q.2.1) := by
  let φ : Ω → ℝ × E × ℝ := fun ω ↦ (π₀ ω, X ω, Y ω); let φ₀ := h_meas.mk φ
  let L : ℝ × E × ℝ → ℝ := fun q ↦ -linearPred γX γY q.2.2 q.2.1
  have hφ_ae := h_meas.ae_eq_mk; have hφ₀ := h_meas.measurable_mk
  have hL : Measurable L := (continuous_linearPred_tuple γX γY).neg.measurable
  have hM : P.map φ = P.map φ₀ := Measure.map_congr hφ_ae
  have hp : ∫ ω, π₀ ω ∂P = ∫ q, q.1 ∂(P.map φ₀) :=
    hM ▸ (integral_map h_meas continuous_fst.aestronglyMeasurable).symm
  have hQ : piZeroWeightedLaw P π₀ =
      P.withDensity (fun ω ↦ ENNReal.ofReal ((φ₀ ω).1 / ∫ q, q.1 ∂(P.map φ₀))) := by
    rw [piZeroWeightedLaw_apply, hp]
    exact withDensity_congr_ae (hφ_ae.mono fun _ hω ↦
      congrArg (fun x ↦ ENNReal.ofReal (x / _)) (congrArg Prod.fst hω))
  have hW : (fun ω ↦ -linearPred γX γY (Y ω) (X ω)) =ᵐ[piZeroWeightedLaw P π₀] (L ∘ φ₀) :=
    (piZeroWeightedLaw_absolutelyContinuous P π₀).ae_le (hφ_ae.mono fun _ hω ↦ congrArg L hω)
  rw [Measure.map_congr hW, hQ, hM]; ext A hA
  rw [Measure.map_apply (hL.comp hφ₀) hA, Measure.map_apply hL hA, piZeroWeightedLaw_apply,
    withDensity_apply _ ((hL.comp hφ₀) hA), withDensity_apply _ (hL hA)]
  exact (setLIntegral_map (hL hA) (ENNReal.measurable_ofReal.comp (measurable_fst.div_const _))
    hφ₀).symm

/-- Law invariance of `tiltedVariance` and `integrableExpSet` (Proposition 4.1). -/
theorem tiltedVariance_eq_of_map_eq {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {π₀ : Ω → ℝ} {X : Ω → E} {Y : Ω → ℝ} {π₀' : Ω' → ℝ} {X' : Ω' → E}
    {Y' : Ω' → ℝ} (h_meas : AEMeasurable (fun ω ↦ (π₀ ω, X ω, Y ω)) P)
    (h_meas' : AEMeasurable (fun ω' ↦ (π₀' ω', X' ω', Y' ω')) P')
    (hmap : P.map (fun ω ↦ (π₀ ω, X ω, Y ω)) = P'.map (fun ω' ↦ (π₀' ω', X' ω', Y' ω')))
    (γX : E) (γY s : ℝ) :
    integrableExpSet (fun ω ↦ -linearPred γX γY (Y ω) (X ω)) (piZeroWeightedLaw P π₀) =
        integrableExpSet (fun ω' ↦ -linearPred γX γY (Y' ω') (X' ω'))
          (piZeroWeightedLaw P' π₀') ∧
      tiltedVariance (fun ω ↦ -linearPred γX γY (Y ω) (X ω)) (piZeroWeightedLaw P π₀) s =
        tiltedVariance (fun ω' ↦ -linearPred γX γY (Y' ω') (X' ω'))
          (piZeroWeightedLaw P' π₀') s := by
  let W : Ω → ℝ := fun ω ↦ -linearPred γX γY (Y ω) (X ω)
  let W' : Ω' → ℝ := fun ω' ↦ -linearPred γX γY (Y' ω') (X' ω')
  let Q := piZeroWeightedLaw P π₀; let Q' := piZeroWeightedLaw P' π₀'
  have hQ_map : Q.map W = Q'.map W' := by
    dsimp only [Q, Q', W, W']
    rw [piZeroWeightedLaw_map_linearPred_eq h_meas, piZeroWeightedLaw_map_linearPred_eq h_meas',
      hmap]
  have hL : Measurable (fun q : ℝ × E × ℝ ↦ -linearPred γX γY q.2.2 q.2.1) :=
    (continuous_linearPred_tuple γX γY).neg.measurable
  have hW : AEMeasurable W Q :=
    (hL.comp_aemeasurable h_meas).mono_ac (piZeroWeightedLaw_absolutelyContinuous P π₀)
  have hW' : AEMeasurable W' Q' :=
    (hL.comp_aemeasurable h_meas').mono_ac (piZeroWeightedLaw_absolutelyContinuous P' π₀')
  refine ⟨?_, ?_⟩
  · ext t; have hc : Continuous (fun x : ℝ ↦ exp (t * x)) :=
      Real.continuous_exp.comp (continuous_const_mul t)
    simp only [integrableExpSet, Set.mem_ofPred_eq]
    change Integrable ((fun x : ℝ ↦ exp (t * x)) ∘ W) Q ↔
      Integrable ((fun x : ℝ ↦ exp (t * x)) ∘ W') Q'
    rw [← integrable_map_measure hc.aestronglyMeasurable hW,
      ← integrable_map_measure hc.aestronglyMeasurable hW', hQ_map]
  · let W₀ := hW.mk W; let W'₀ := hW'.mk W'; have hW₀ := hW.ae_eq_mk; have hW'₀ := hW'.ae_eq_mk
    have hQ_map₀ := (Measure.map_congr hW₀).symm.trans (hQ_map.trans (Measure.map_congr hW'₀))
    have hmap_tilted : (Q.tilted (fun ω ↦ s * W ω)).map W =
        (Q'.tilted (fun ω' ↦ s * W' ω')).map W' := by
      rw [Measure.map_congr ((tilted_absolutelyContinuous Q _).ae_le hW₀),
        Measure.map_congr ((tilted_absolutelyContinuous Q' _).ae_le hW'₀),
        tilted_congr (hW₀.mono fun _ h ↦ show s * W _ = s * W₀ _ from congrArg (s * ·) h),
        tilted_congr (hW'₀.mono fun _ h ↦ show s * W' _ = s * W'₀ _ from congrArg (s * ·) h)]
      have hc : Continuous (fun x : ℝ ↦ exp (s * x)) :=
        Real.continuous_exp.comp (continuous_const_mul s)
      have hnorm : ∫ ω, exp (s * W₀ ω) ∂Q = ∫ ω', exp (s * W'₀ ω') ∂Q' := by
        rw [← integral_map hW.measurable_mk.aemeasurable hc.aestronglyMeasurable, hQ_map₀,
          integral_map hW'.measurable_mk.aemeasurable hc.aestronglyMeasurable]
      have hdm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (exp (s * x) / ∫ ω, exp (s * W₀ ω) ∂Q)) :=
        ENNReal.measurable_ofReal.comp (hc.measurable.div_const _)
      ext A hA
      rw [Measure.map_apply hW.measurable_mk hA, Measure.map_apply hW'.measurable_mk hA,
        tilted_apply' _ _ (hW.measurable_mk hA), tilted_apply' _ _ (hW'.measurable_mk hA),
        ← setLIntegral_map hA hdm hW.measurable_mk, hnorm, hQ_map₀,
        setLIntegral_map hA (by rwa [← hnorm]) hW'.measurable_mk]
    simp only [tiltedVariance_apply]
    rw [← variance_id_map (hW.mono_ac (tilted_absolutelyContinuous Q _)),
      ← variance_id_map (hW'.mono_ac (tilted_absolutelyContinuous Q' _)), hmap_tilted]

/-- When $\pi_0 = \pi_0(X, Y)$ is measurable, `tiltFunctional` and `popESS` depend only on
`P.map (fun ω ↦ (X ω, Y ω))` (Proposition 4.1). -/
theorem tiltFunctional_eq_of_map_XY_eq {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {X : Ω → E} {Y : Ω → ℝ} {X' : Ω' → E} {Y' : Ω' → ℝ} {π₀Fn : E × ℝ → ℝ}
    (hπFn : Measurable π₀Fn) (hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P)
    (hXY' : AEMeasurable (fun ω' ↦ (X' ω', Y' ω')) P')
    (hmap : P.map (fun ω ↦ (X ω, Y ω)) = P'.map (fun ω' ↦ (X' ω', Y' ω')))
    (n : ℕ) (γX : E) (γY : ℝ) :
    tiltFunctional P (fun ω ↦ π₀Fn (X ω, Y ω)) (fun ω ↦ linearPred γX γY (Y ω) (X ω)) =
        tiltFunctional P' (fun ω' ↦ π₀Fn (X' ω', Y' ω'))
          (fun ω' ↦ linearPred γX γY (Y' ω') (X' ω')) ∧
      popESS n P (fun ω ↦ π₀Fn (X ω, Y ω)) (fun ω ↦ linearPred γX γY (Y ω) (X ω)) =
        popESS n P' (fun ω' ↦ π₀Fn (X' ω', Y' ω'))
          (fun ω' ↦ linearPred γX γY (Y' ω') (X' ω')) := by
  let lift : E × ℝ → ℝ × E × ℝ := fun p ↦ (π₀Fn p, p.1, p.2)
  have hlift : Measurable lift := hπFn.prodMk (measurable_fst.prodMk measurable_snd)
  have hmap_full : P.map (fun ω ↦ (π₀Fn (X ω, Y ω), X ω, Y ω)) =
      P'.map (fun ω' ↦ (π₀Fn (X' ω', Y' ω'), X' ω', Y' ω')) := by
    change P.map (lift ∘ fun ω ↦ (X ω, Y ω)) = P'.map (lift ∘ fun ω' ↦ (X' ω', Y' ω'))
    rw [← AEMeasurable.map_map_of_aemeasurable hlift.aemeasurable hXY,
      ← AEMeasurable.map_map_of_aemeasurable hlift.aemeasurable hXY', hmap]
  exact ⟨tiltFunctional_eq_of_map_eq (hlift.comp_aemeasurable hXY)
      (hlift.comp_aemeasurable hXY') hmap_full γX γY,
    popESS_eq_of_map_eq (hlift.comp_aemeasurable hXY)
      (hlift.comp_aemeasurable hXY') hmap_full n γX γY⟩

/-- **Proposition 4.1**: `tiltFunctional` and `popESS` are invariant in $\rho$ when the
`(X, Y)` marginal law is independent of $\rho$. -/
theorem tiltFunctional_free_of_relevance (P_rel : ℝ → Measure Ω) {X : Ω → E} {Y : Ω → ℝ}
    {π₀Fn : E × ℝ → ℝ} (hπFn : Measurable π₀Fn)
    (hXY : ∀ ρ : ℝ, AEMeasurable (fun ω ↦ (X ω, Y ω)) (P_rel ρ))
    (hmarg : ∀ ρ₁ ρ₂ : ℝ,
      (P_rel ρ₁).map (fun ω ↦ (X ω, Y ω)) = (P_rel ρ₂).map (fun ω ↦ (X ω, Y ω)))
    (n : ℕ) (γX : E) (γY ρ₁ ρ₂ : ℝ) :
    tiltFunctional (P_rel ρ₁) (fun ω ↦ π₀Fn (X ω, Y ω)) (fun ω ↦ linearPred γX γY (Y ω) (X ω)) =
        tiltFunctional (P_rel ρ₂) (fun ω ↦ π₀Fn (X ω, Y ω))
          (fun ω ↦ linearPred γX γY (Y ω) (X ω)) ∧
      popESS n (P_rel ρ₁) (fun ω ↦ π₀Fn (X ω, Y ω)) (fun ω ↦ linearPred γX γY (Y ω) (X ω)) =
        popESS n (P_rel ρ₂) (fun ω ↦ π₀Fn (X ω, Y ω))
          (fun ω ↦ linearPred γX γY (Y ω) (X ω)) :=
  tiltFunctional_eq_of_map_XY_eq hπFn (hXY ρ₁) (hXY ρ₂) (hmarg ρ₁ ρ₂) n γX γY

end RelevanceInvariance

/-! ### Proposition 4.2 and Gaussian exact identity (Section 4.5) -/

section QuadraticGrowth

/-- **Proposition 4.2**: if $[0, \infty) \subseteq \mathrm{int}(\mathcal{K}_W)$
and $\mathrm{var}_s(W) \to v_\infty$, then $\log \Lambda(T) / T^2 \to v_\infty$. -/
theorem tendsto_log_tiltRatio_div_sq_of_tendsto_tiltedVariance {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {W : Ω → ℝ} {v_inf : ℝ}
    (hK : Set.Ici (0 : ℝ) ⊆ interior (integrableExpSet W Q))
    (hvar : Tendsto (tiltedVariance W Q) atTop (𝓝 v_inf)) :
    Tendsto (fun T ↦ Real.log (tiltRatio W Q T) / T ^ 2) atTop (𝓝 v_inf) := by
  let g : ℝ → ℝ := fun s ↦ 4 * tiltedVariance W Q (2 * s) - 2 * tiltedVariance W Q s
  have hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)) :=
    (continuousOn_const.mul ((continuousOn_tiltedVariance W Q).comp
      (continuous_const_mul 2).continuousOn fun s hs ↦ hK (mul_nonneg zero_le_two hs))).sub
      (continuousOn_const.mul ((continuousOn_tiltedVariance W Q).mono hK))
  have hg_tend : Tendsto g atTop (𝓝 (2 * v_inf)) := by
    simpa only [g, Function.comp_def, id_eq, show 4 * v_inf - 2 * v_inf = 2 * v_inf by ring] using
      ((hvar.comp (tendsto_id.const_mul_atTop zero_lt_two)).const_mul 4).sub (hvar.const_mul 2)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hg_tend 1 zero_lt_one; let M₀ := max 0 M
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.mono (Set.Icc_subset_Ici_self : Set.Icc 0 M₀ ⊆ Set.Ici 0))
  let B : ℝ := max C₀ (|2 * v_inf| + 1)
  have hg_bdd : ∀ s ≥ 0, |g s| ≤ B := fun s hs ↦ by
    by_cases hsm : s ≤ M₀
    · exact (Real.norm_eq_abs (g s) ▸ hC₀ s ⟨hs, hsm⟩).trans (le_max_left _ _)
    · have hd := hM s ((le_max_right 0 M).trans (not_le.mp hsm).le); rw [Real.dist_eq] at hd
      exact (show |g s| ≤ |2 * v_inf| + 1 by linarith [abs_sub_abs_le_abs_sub (g s) (2 * v_inf)])
        |>.trans (le_max_right _ _)
  have hdom : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..1, (1 - u) * g (T * u)) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, (1 - u) * (2 * v_inf))) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by
        rw [Set.uIoc_of_le zero_le_one]
        have hc : ContinuousOn (fun u : ℝ ↦ (1 - u) * g (T * u)) (Set.Icc 0 1) :=
          (continuousOn_const.sub continuousOn_id).mul (hg_cont.comp
            (continuous_const_mul T).continuousOn fun u hu ↦ mul_nonneg hT hu.1)
        exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ ae_of_all _ fun u hu ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hu; rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩)
          (hg_bdd (T * u) (mul_nonneg hT hu.1.le)) (abs_nonneg _) zero_le_one).trans
          (one_mul B).le)
      intervalIntegrable_const (ae_of_all _ fun u hu ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hu
        exact tendsto_const_nhds.mul (hg_tend.comp (tendsto_id.atTop_mul_const hu.1)))
  have hlim : ∫ u in (0 : ℝ)..1, (1 - u) * (2 * v_inf) = v_inf := by
    have hd : ∀ u ∈ [[(0 : ℝ), 1]], HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ 2 / 2) (1 - u) u :=
      fun u _ ↦ by
        have hs : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
          simpa only [zero_sub] using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
        convert ((hs.pow 2).neg).div_const 2 using 1; ring
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]; ring
  rw [hlim] at hdom; refine hdom.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  dsimp only; rw [integral_rep_log_tiltRatio hT.le fun s hs ↦ hK hs.1]
  have hsub := intervalIntegral.integral_comp_mul_left (fun s ↦ (T - s) * g s) hT.ne'
    (a := (0 : ℝ)) (b := 1)
  have hlhs : ∫ u in (0 : ℝ)..1, (T - T * u) * g (T * u) =
      T * ∫ u in (0 : ℝ)..1, (1 - u) * g (T * u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [mul_zero, mul_one, hlhs, smul_eq_mul] at hsub
  refine eq_div_of_mul_eq (sq_pos_of_pos hT).ne' ?_
  calc (∫ u in (0 : ℝ)..1, (1 - u) * g (T * u)) * T ^ 2
      = T * (T * ∫ u in (0 : ℝ)..1, (1 - u) * g (T * u)) := by ring
    _ = ∫ s in (0 : ℝ)..T, (T - s) * g s := by
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

/-- Corollary of Proposition 4.2 for `tiltFunctional` under `piZeroWeightedLaw P π₀`. -/
theorem tendsto_log_tiltFunctional_div_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w₀ : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) {v_inf : ℝ}
    (hK : Set.Ici (0 : ℝ) ⊆ interior (integrableExpSet (fun ω ↦ -w₀ ω) (piZeroWeightedLaw P π₀)))
    (hvar : Tendsto (tiltedVariance (fun ω ↦ -w₀ ω) (piZeroWeightedLaw P π₀)) atTop (𝓝 v_inf)) :
    Tendsto (fun T ↦ Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) / T ^ 2) atTop
      (𝓝 v_inf) := by
  let Q := piZeroWeightedLaw P π₀; have := isProbabilityMeasure_piZeroWeightedLaw hπ_m hπ_ov
  have hsub := (tendsto_log_tiltRatio_div_sq_of_tendsto_tiltedVariance hK hvar).sub (by
    simpa only [div_zero] using tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (n := 2) (by norm_num)) :
    Tendsto (fun T : ℝ ↦ Real.log (∫ ω, π₀ ω ∂P) / T ^ 2) atTop (𝓝 0))
  rw [sub_zero] at hsub; refine hsub.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  have hT_m := interior_subset (hK hT)
  have h2T_m := interior_subset (hK (by change (0 : ℝ) ≤ 2 * T; linarith))
  have hmom := propensityMoments_of_integrableExpSet hπ_m hπ_ov hT_m h2T_m
  dsimp only; rw [tiltFunctional_eq_div_tiltRatio_neg_piZeroWeightedLaw hπ_m hπ_ov hmom,
    tiltRatio_smul_one_eq, Real.log_div (tiltRatio_pos hT_m h2T_m).ne'
      (integral_pos_of_propensityOverlap hπ_m hπ_ov).ne', sub_div]

/-- Exact Gaussian identity (Section 4.5):
$\Lambda(w) = \pi_c^{-1} e^{\mathrm{Var}[w; P]}$. -/
theorem tiltFunctional_const_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π_c : ℝ} (hπ_pos : 0 < π_c) {w : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hw : HasLaw w (gaussianReal μ v) P) :
    tiltFunctional P (fun _ ↦ π_c) w = π_c⁻¹ * exp (Var[w; P]) ∧
      Real.log (π_c * tiltFunctional P (fun _ ↦ π_c) w) = Var[w; P] := by
  have : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have hm1 : ∫ ω, π_c * exp (-w ω) ∂P = π_c * mgf w P (-1) := by
    rw [integral_const_mul, mgf]; congr 2 with ω; simp
  have hm2 : ∫ ω, π_c * exp (-2 * w ω) ∂P = π_c * mgf w P (-2) := by rw [integral_const_mul, mgf]
  have hvar : Var[w; P] = (v : ℝ) := by rw [hw.variance_eq, variance_id_gaussianReal]
  have htf : tiltFunctional P (fun _ ↦ π_c) w = π_c⁻¹ * exp (Var[w; P]) := by
    rw [tiltFunctional_apply, hm1, hm2, mgf_gaussianReal hw (-1), mgf_gaussianReal hw (-2),
      hvar, mul_pow, ← Real.exp_nat_mul]
    have hsplit : exp (μ * (-2) + (v : ℝ) * (-2) ^ 2 / 2) =
        exp ((2 : ℝ) * (μ * (-1) + (v : ℝ) * (-1) ^ 2 / 2)) * exp (v : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show ↑(2 : ℕ) = (2 : ℝ) by norm_num, hsplit]
    field_simp [hπ_pos.ne', pow_ne_zero 2 (Real.exp_pos _).ne']
  exact ⟨htf, by rw [htf, ← mul_assoc, mul_inv_cancel₀ hπ_pos.ne', one_mul, Real.log_exp]⟩

/-- Exact $O(|\gamma_Y|^{-1})$ decomposition (Section 4.5) for constant $\pi_c$
and Gaussian $w$. -/
theorem log_mul_tiltFunctional_const_gaussianReal_div_sq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} {π_c : ℝ} (hπ_pos : 0 < π_c)
    {X : Ω → E} {Y : Ω → ℝ} (γX : E) {γY : ℝ} (hγY : γY ≠ 0) {μ : ℝ} {v : ℝ≥0}
    (hw : HasLaw (fun ω ↦ linearPred γX γY (Y ω) (X ω)) (gaussianReal μ v) P)
    (hX_mem : MemLp (fun ω ↦ inner ℝ γX (X ω)) 2 P) (hY_mem : MemLp Y 2 P) :
    Real.log (π_c * tiltFunctional P (fun _ ↦ π_c)
        (fun ω ↦ linearPred γX γY (Y ω) (X ω))) / γY ^ 2 =
      Var[Y; P] - 2 * cov[fun ω ↦ inner ℝ γX (X ω), Y; P] / (-γY) +
        Var[fun ω ↦ inner ℝ γX (X ω); P] / γY ^ 2 := by
  have : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have hvar : Var[fun ω ↦ linearPred γX γY (Y ω) (X ω); P] =
      Var[fun ω ↦ inner ℝ γX (X ω); P] +
        2 * γY * cov[fun ω ↦ inner ℝ γX (X ω), Y; P] + γY ^ 2 * Var[Y; P] := by
    simp_rw [linearPred_apply]
    rw [variance_fun_add hX_mem (hY_mem.const_mul γY), covariance_const_mul_right,
      variance_const_mul]; ring
  rw [(tiltFunctional_const_gaussianReal hπ_pos hw).2, hvar]; field_simp [hγY]; ring

/-- Scalar-covariate negative-$\gamma_Y$ form of Section 4.5. -/
theorem log_mul_tiltFunctional_const_gaussianReal_div_sq_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π_c : ℝ} (hπ_pos : 0 < π_c) {X Y : Ω → ℝ} (γX : ℝ) {γY : ℝ}
    (hγY : γY < 0) {μ : ℝ} {v : ℝ≥0}
    (hw : HasLaw (fun ω ↦ linearPred γX γY (Y ω) (X ω)) (gaussianReal μ v) P)
    (hX_mem : MemLp X 2 P) (hY_mem : MemLp Y 2 P) :
    Real.log (π_c * tiltFunctional P (fun _ ↦ π_c)
        (fun ω ↦ linearPred γX γY (Y ω) (X ω))) / γY ^ 2 =
      Var[Y; P] - 2 * γX * cov[X, Y; P] / |γY| + γX ^ 2 * Var[X; P] / γY ^ 2 := by
  have : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have hX_in : (fun ω ↦ inner ℝ γX (X ω)) = fun ω ↦ γX * X ω := by
    ext ω; simp [RCLike.inner_apply, mul_comm]
  have hmain := log_mul_tiltFunctional_const_gaussianReal_div_sq hπ_pos γX hγY.ne hw
    (by simpa only [hX_in] using hX_mem.const_mul γX) hY_mem
  rw [hX_in, covariance_const_mul_left, variance_const_mul, ← abs_of_neg hγY] at hmain
  rw [hmain]; ring

end QuadraticGrowth

/-! ### Theorem 4.1: Effective-sample-size threshold, scan reach, and overflow ceiling -/

section ScanReach

/-- **Theorem 4.1, ESS algebraic characterization**: `m ≤ popESS n P π₀ w` iff
`tiltFunctional P π₀ w ≤ (n / m - (1 + (1 - E[π₀]))) / (1 - E[π₀])^2`. -/
theorem popESS_ge_iff_tiltFunctional_le {n : ℕ} {m : ℝ} (hm : 0 < m) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {π₀ w : Ω → ℝ}
    (hπ_m : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀) :
    m ≤ popESS n P π₀ w ↔
      tiltFunctional P π₀ w ≤
        ((n : ℝ) / m - (1 + (1 - ∫ ω, π₀ ω ∂P))) / (1 - ∫ ω, π₀ ω ∂P) ^ 2 := by
  have hp := integral_pos_of_propensityOverlap hπ_m hπ_ov
  have hq := one_sub_integral_pos_of_propensityOverlap hπ_m hπ_ov
  have hD : 0 < ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
      (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w := by
    have := tiltFunctional_nonneg_of_overlap (w := w) hπ_ov
    nlinarith [sq_nonneg (1 - ∫ ω, π₀ ω ∂P)]
  rw [popESS_apply, le_div_iff₀ hD, mul_comm m _, ← le_div_iff₀ hm, le_div_iff₀' (sq_pos_of_pos hq)]
  constructor <;> intro h <;> linarith

/-- **Theorem 4.1, logarithmic ESS characterization** under $m \le n E[\pi_0]$. -/
theorem popESS_ge_iff_log_tiltFunctional_le {n : ℕ} {m : ℝ} (hm : 0 < m) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {π₀ w : Ω → ℝ}
    (hπ_m : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) (hfeas : m ≤ (n : ℝ) * ∫ ω, π₀ ω ∂P) :
    m ≤ popESS n P π₀ w ↔
      Real.log (tiltFunctional P π₀ w) ≤
        Real.log (((n : ℝ) / m - (1 + (1 - ∫ ω, π₀ ω ∂P))) / (1 - ∫ ω, π₀ ω ∂P) ^ 2) := by
  have hp := integral_pos_of_propensityOverlap hπ_m hπ_ov
  have hq := one_sub_integral_pos_of_propensityOverlap hπ_m hπ_ov
  have hnm : (∫ ω, π₀ ω ∂P)⁻¹ ≤ (n : ℝ) / m := by
    rw [← one_div, div_le_div_iff₀ hp hm, one_mul]; exact hfeas
  have hid : (∫ ω, π₀ ω ∂P)⁻¹ - (1 + (1 - ∫ ω, π₀ ω ∂P)) =
      (1 - ∫ ω, π₀ ω ∂P) ^ 2 / ∫ ω, π₀ ω ∂P := by field_simp [hp.ne']; ring
  have hrhs : 0 < ((n : ℝ) / m - (1 + (1 - ∫ ω, π₀ ω ∂P))) / (1 - ∫ ω, π₀ ω ∂P) ^ 2 :=
    div_pos (by linarith [div_pos (sq_pos_of_pos hq) hp]) (sq_pos_of_pos hq)
  rw [popESS_ge_iff_tiltFunctional_le hm hπ_m hπ_ov,
    Real.log_le_log_iff (tiltFunctional_pos hπ_ov hmom) hrhs]

private lemma log_tiltFunctional_lt_of_popESS_ge_of_pos {n : ℕ} {m : ℝ} (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {π₀ w : Ω → ℝ}
    (hπ_m : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hΛ : 0 < tiltFunctional P π₀ w) (hESS : m ≤ popESS n P π₀ w) :
    (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w < (n : ℝ) / m ∧
      Real.log (tiltFunctional P π₀ w) <
        Real.log ((n : ℝ) / m) - 2 * Real.log (1 - ∫ ω, π₀ ω ∂P) := by
  have hq := one_sub_integral_pos_of_propensityOverlap hπ_m hπ_ov; have hq2 := sq_pos_of_pos hq
  have hprod := (popESS_ge_iff_tiltFunctional_le hm hπ_m hπ_ov).mp hESS
  rw [le_div_iff₀' hq2] at hprod
  have hlt : (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w < (n : ℝ) / m := by linarith
  have hlog := Real.log_lt_log (mul_pos hq2 hΛ) hlt
  rw [Real.log_mul hq2.ne' hΛ.ne', Real.log_pow, Nat.cast_ofNat] at hlog; exact ⟨hlt, by linarith⟩

/-- **Theorem 4.1, necessary logarithmic bound** from `m ≤ popESS n P π₀ w`. -/
theorem log_tiltFunctional_lt_of_popESS_ge {n : ℕ} {m : ℝ} (hm : 0 < m) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {π₀ w : Ω → ℝ}
    (hπ_m : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) (hESS : m ≤ popESS n P π₀ w) :
    (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w < (n : ℝ) / m ∧
      Real.log (tiltFunctional P π₀ w) <
        Real.log ((n : ℝ) / m) - 2 * Real.log (1 - ∫ ω, π₀ ω ∂P) :=
  log_tiltFunctional_lt_of_popESS_ge_of_pos hm hπ_m hπ_ov (tiltFunctional_pos hπ_ov hmom) hESS

/-- Maximum tilt scale `T ≥ 0` keeping `popESS n P π₀ (T • w₀) ≥ m` (Theorem 4.1). -/
@[expose] noncomputable def maxTiltReach (m : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π₀ w₀ : Ω → ℝ) (n : ℕ) : ℝ :=
  sSup {T : ℝ | 0 ≤ T ∧ m ≤ popESS n P π₀ (fun ω ↦ T * w₀ ω)}

/-- Definitional expansion of `maxTiltReach`. -/
theorem maxTiltReach_def (m : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (π₀ w₀ : Ω → ℝ) :
    maxTiltReach m P π₀ w₀ = fun n ↦
      sSup {T : ℝ | 0 ≤ T ∧ m ≤ popESS n P π₀ (fun ω ↦ T * w₀ ω)} := rfl

/-- Pointwise evaluation of `maxTiltReach`. -/
@[simp, grind =]
theorem maxTiltReach_apply (m : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π₀ w₀ : Ω → ℝ) (n : ℕ) : maxTiltReach m P π₀ w₀ n =
      sSup {T : ℝ | 0 ≤ T ∧ m ≤ popESS n P π₀ (fun ω ↦ T * w₀ ω)} := rfl

/-- **Theorem 4.1 (eq. (13))**: asymptotic scan reach ratio $\to 1$. -/
theorem tendsto_maxTiltReach_div_sqrt {m v_inf : ℝ} (hm : 0 < m) (hv : 0 < v_inf)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ w₀ : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hquad : Tendsto (fun T ↦ Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) / T ^ 2)
      atTop (𝓝 v_inf)) :
    Tendsto (fun n : ℕ ↦ maxTiltReach m P π₀ w₀ n /
      Real.sqrt ((Real.log ((n : ℝ) / m) - 2 * Real.log (1 - ∫ ω, π₀ ω ∂P)) / v_inf))
      atTop (𝓝 1) := by
  have hp := integral_pos_of_propensityOverlap hπ_m hπ_ov
  have hq := one_sub_integral_pos_of_propensityOverlap hπ_m hπ_ov
  set q := 1 - ∫ ω, π₀ ω ∂P; let L : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) / m) - 2 * Real.log q
  have hL : Tendsto L atTop atTop := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const hm)).atTop_add
    (tendsto_const_nhds (x := -(2 * Real.log q)))
  have hR : Tendsto (fun n ↦ Real.sqrt (L n / v_inf)) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp (hL.atTop_div_const hv)).congr
      fun n ↦ by dsimp only [Function.comp_def]; rw [Real.sqrt_eq_rpow, one_div]
  rw [Metric.tendsto_atTop]; intro ε₀ hε₀
  let ε := min (1 / 2) (ε₀ / 2); let δ := min (ε / 2) ((1 - (1 - ε) ^ 2) / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (half_pos hε₀)
  have hε_lt : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by nlinarith)
  have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_hi : (1 - δ)⁻¹ ≤ (1 + ε) ^ 2 := (inv_le_iff_one_le_mul₀ (sub_pos.mpr hδ_lt)).mpr
    (by nlinarith [min_le_left (ε / 2) ((1 - (1 - ε) ^ 2) / 2), sq_nonneg ε])
  have hδ_lo : (1 + δ) * (1 - ε) ^ 2 < 1 := by
    nlinarith [min_le_right (ε / 2) ((1 - (1 - ε) ^ 2) / 2), sq_nonneg (1 - ε)]
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hquad (δ * v_inf) (mul_pos hδ_pos hv)
  let T₀ := max 1 T₁
  have hband : ∀ T ≥ T₀,
      (1 - δ) * v_inf * T ^ 2 ≤ Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) ∧
      Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) ≤ (1 + δ) * v_inf * T ^ 2 ∧
      0 < tiltFunctional P π₀ (fun ω ↦ T * w₀ ω) := fun T hT ↦ by
    have hsq : 0 < T ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ((le_max_left 1 T₁).trans hT))
    have hd := abs_lt.mp (by simpa only [Real.dist_eq] using hT₁ T ((le_max_right 1 T₁).trans hT))
    have hlo : (1 - δ) * v_inf * T ^ 2 ≤ Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) :=
      ((lt_div_iff₀ hsq).mp (by linarith [hd.1])).le
    exact ⟨hlo, ((div_lt_iff₀ hsq).mp (by linarith [hd.2])).le, pos_of_pos_log_of_nonneg
      (tiltFunctional_nonneg_of_overlap hπ_ov)
      (lt_of_lt_of_le (mul_pos (mul_pos (sub_pos.mpr hδ_lt) hv) hsq) hlo)⟩
  have hev_gap : ∀ᶠ n : ℕ in atTop,
      (1 + δ) * (1 - ε) ^ 2 * L n ≤ L n + Real.log (1 - (1 + q) * m / (n : ℝ)) := by
    filter_upwards
      [(tendsto_const_nhds (x := (1 + q) * m).div_atTop tendsto_natCast_atTop_atTop).eventually
        (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (hL.const_mul_atTop (sub_pos.mpr hδ_lo)).eventually
        (eventually_ge_atTop (Real.log (1 / 2)⁻¹))] with n hsm hbg
    have : -Real.log (1 / 2)⁻¹ ≤ Real.log (1 - (1 + q) * m / (n : ℝ)) := by
      rw [Real.log_inv, neg_neg]; exact Real.log_le_log (by norm_num) (by linarith)
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually (eventually_ge_atTop m)).and
      ((hL.eventually (eventually_gt_atTop 0)).and
      (((hR.const_mul_atTop (sub_pos.mpr hε_lt)).eventually (eventually_ge_atTop T₀)).and
      (hev_gap.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 0))))))
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hfeas, hL_pos, hR_ge, hgap, hn_pos⟩ := hN n hn
  set R := Real.sqrt (L n / v_inf); have hR_pos := Real.sqrt_pos.mpr (div_pos hL_pos hv)
  let S : Set ℝ := {T : ℝ | 0 ≤ T ∧ m ≤ popESS n P π₀ (fun ω ↦ T * w₀ ω)}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by
    have hΛ0 : tiltFunctional P π₀ (fun ω ↦ (0 : ℝ) * w₀ ω) = (∫ ω, π₀ ω ∂P)⁻¹ := by
      rw [tiltFunctional_apply]; simp [sq]
    have hid0 : ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * (∫ ω, π₀ ω ∂P)⁻¹ = (∫ ω, π₀ ω ∂P)⁻¹ := by
      field_simp [hp.ne']; ring
    rwa [popESS_apply, hΛ0, hid0, div_inv_eq_mul]⟩
  have hS_bdd : ∀ T ∈ S, T ≤ (1 + ε) * R := fun T hT ↦ by
    by_cases hTT₀ : T ≤ T₀
    · exact hTT₀.trans (hR_ge.trans (by nlinarith))
    · push Not at hTT₀; have hbd := hband T hTT₀.le
      have hlt : Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) < L n :=
        (log_tiltFunctional_lt_of_popESS_ge_of_pos hm hπ_m hπ_ov hbd.2.2 hT.2).2
      have hT_sq : T ^ 2 ≤ (1 + ε) ^ 2 * (L n / v_inf) :=
        (((le_div_iff₀' (mul_pos (sub_pos.mpr hδ_lt) hv)).mpr
          (lt_of_le_of_lt hbd.1 hlt).le).trans_eq
            (by field_simp [(sub_pos.mpr hδ_lt).ne', hv.ne'])).trans
          (mul_le_mul_of_nonneg_right hδ_hi (div_pos hL_pos hv).le)
      have hsqrt := Real.sqrt_le_sqrt hT_sq
      rwa [Real.sqrt_sq hT.1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at hsqrt
  let T_star := (1 - ε) * R; have hT_star_bd := hband T_star hR_ge
  have hT_star_ESS : m ≤ popESS n P π₀ (fun ω ↦ T_star * w₀ ω) := by
    have hq2 := sq_pos_of_pos hq
    have hid : (n : ℝ) / m - (1 + q) = ((n : ℝ) / m) * (1 - (1 + q) * m / (n : ℝ)) := by
      field_simp [hm.ne', hn_pos.ne']
    have hnm : (∫ ω, π₀ ω ∂P)⁻¹ ≤ (n : ℝ) / m := by
      rw [← one_div, div_le_div_iff₀ hp hm, one_mul]; exact hfeas
    have hid2 : (∫ ω, π₀ ω ∂P)⁻¹ - (1 + q) = q ^ 2 / ∫ ω, π₀ ω ∂P := by
      dsimp only [q]; field_simp [hp.ne']; ring
    have hnum_pos : 0 < (n : ℝ) / m - (1 + q) := by linarith [div_pos hq2 hp]
    have h1mq : 0 < 1 - (1 + q) * m / (n : ℝ) :=
      pos_of_mul_pos_right (hid ▸ hnum_pos) (div_pos hn_pos hm).le
    have h1 : Real.log (tiltFunctional P π₀ (fun ω ↦ T_star * w₀ ω)) ≤
        (1 + δ) * (1 - ε) ^ 2 * L n := hT_star_bd.2.1.trans_eq (by
      dsimp only [T_star, R]; rw [mul_pow, Real.sq_sqrt (div_pos hL_pos hv).le]
      field_simp [hv.ne'])
    have h2 : L n + Real.log (1 - (1 + q) * m / (n : ℝ)) =
        Real.log (((n : ℝ) / m - (1 + q)) / q ^ 2) := by
      rw [show ((n : ℝ) / m - (1 + q)) / q ^ 2 = ((n : ℝ) / m / q ^ 2) *
          (1 - (1 + q) * m / (n : ℝ)) by field_simp [hm.ne', hn_pos.ne', hq.ne'],
        Real.log_mul (div_pos (div_pos hn_pos hm) hq2).ne' h1mq.ne',
        Real.log_div (div_pos hn_pos hm).ne' hq2.ne', Real.log_pow, Nat.cast_ofNat]
    exact (popESS_ge_iff_tiltFunctional_le hm hπ_m hπ_ov).mpr
      ((Real.log_le_log_iff hT_star_bd.2.2 (div_pos hnum_pos hq2)).mp (by linarith))
  have hdiv_ge : 1 - ε ≤ maxTiltReach m P π₀ w₀ n / R := (le_div_iff₀ hR_pos).mpr
    (le_csSup ⟨(1 + ε) * R, hS_bdd⟩
      ⟨(le_trans zero_le_one (le_max_left 1 T₁)).trans hR_ge, hT_star_ESS⟩)
  have hdiv_le : maxTiltReach m P π₀ w₀ n / R ≤ 1 + ε :=
    (div_le_iff₀ hR_pos).mpr (csSup_le hS_ne hS_bdd)
  have : ε < ε₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Growth rate of `maxTiltReach` at scale $(\log n / v_\infty)^{1/2}$ (Theorem 4.1). -/
theorem tendsto_maxTiltReach_div_sqrt_log {m v_inf : ℝ} (hm : 0 < m) (hv : 0 < v_inf)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ w₀ : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hquad : Tendsto (fun T ↦ Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) / T ^ 2)
      atTop (𝓝 v_inf)) :
    Tendsto (fun n : ℕ ↦ maxTiltReach m P π₀ w₀ n / Real.sqrt (Real.log (n : ℝ) / v_inf))
      atTop (𝓝 1) := by
  set q := 1 - ∫ ω, π₀ ω ∂P
  have hlogn : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) / m) - 2 * Real.log q) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hlogn :
      Tendsto (fun n : ℕ ↦ (Real.log m + 2 * Real.log q) / Real.log (n : ℝ)) atTop (𝓝 0))
    rw [sub_zero] at hsub
    refine hsub.congr' ((tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (1 : ℝ))).mono fun n hn ↦ ?_)
    dsimp only; rw [Real.log_div (lt_trans zero_lt_one hn).ne' hm.ne']
    field_simp [(Real.log_pos hn).ne']; ring
  have hev : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) ∧ 0 < Real.log ((n : ℝ) / m) - 2 * Real.log q := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
      hlogn.eventually (eventually_gt_atTop (Real.log m + 2 * Real.log q))] with n hn _
    exact ⟨hn, by rw [Real.log_div (lt_trans zero_lt_one hn).ne' hm.ne']; linarith⟩
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt ((Real.log ((n : ℝ) / m) - 2 * Real.log q) /
      Real.log (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hratio
  have hsqrt_ratio : Tendsto (fun n : ℕ ↦
      Real.sqrt ((Real.log ((n : ℝ) / m) - 2 * Real.log q) / v_inf) /
        Real.sqrt (Real.log (n : ℝ) / v_inf)) atTop (𝓝 1) := hs.congr' (hev.mono fun n hn ↦ by
    dsimp only; rw [← Real.sqrt_div (div_nonneg hn.2.le hv.le), div_div_div_cancel_right₀ hv.ne'])
  have hprod := (tendsto_maxTiltReach_div_sqrt hm hv hπ_m hπ_ov hquad).mul hsqrt_ratio
  rw [mul_one] at hprod; refine hprod.congr' (hev.mono fun n hn ↦ ?_); dsimp only [q] at hn ⊢
  have h1 : Real.sqrt ((Real.log ((n : ℝ) / m) - 2 * Real.log (1 - ∫ ω, π₀ ω ∂P)) /
      v_inf) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hn.2 hv)).ne'
  have h2 : Real.sqrt (Real.log (n : ℝ) / v_inf) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (Real.log_pos hn.1) hv)).ne'
  field_simp [h1, h2]

/-- End-to-end form of Theorem 4.1 (eq. (13)) via Proposition 4.2. -/
theorem tendsto_maxTiltReach_div_sqrt_of_tiltedVariance {m v_inf : ℝ} (hm : 0 < m)
    (hv : 0 < v_inf) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ w₀ : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hK : Set.Ici (0 : ℝ) ⊆ interior (integrableExpSet (fun ω ↦ -w₀ ω) (piZeroWeightedLaw P π₀)))
    (hvar : Tendsto (tiltedVariance (fun ω ↦ -w₀ ω) (piZeroWeightedLaw P π₀)) atTop (𝓝 v_inf)) :
    Tendsto (fun n : ℕ ↦ maxTiltReach m P π₀ w₀ n /
      Real.sqrt ((Real.log ((n : ℝ) / m) - 2 * Real.log (1 - ∫ ω, π₀ ω ∂P)) / v_inf))
      atTop (𝓝 1) :=
  tendsto_maxTiltReach_div_sqrt hm hv hπ_m hπ_ov
    (tendsto_log_tiltFunctional_div_sq hπ_m hπ_ov hK hvar)

/-- Relevance invariance (Proposition 4.1) of `maxTiltReach`. -/
theorem maxTiltReach_eq_of_map_eq {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {P' : Measure Ω'} {π₀ : Ω → ℝ} {X : Ω → E} {Y : Ω → ℝ}
    {π₀' : Ω' → ℝ} {X' : Ω' → E} {Y' : Ω' → ℝ}
    (h_meas : AEMeasurable (fun ω ↦ (π₀ ω, X ω, Y ω)) P)
    (h_meas' : AEMeasurable (fun ω' ↦ (π₀' ω', X' ω', Y' ω')) P')
    (hmap : P.map (fun ω ↦ (π₀ ω, X ω, Y ω)) = P'.map (fun ω' ↦ (π₀' ω', X' ω', Y' ω')))
    (m : ℝ) (γX : E) (γY : ℝ) (n : ℕ) :
    maxTiltReach m P π₀ (fun ω ↦ linearPred γX γY (Y ω) (X ω)) n =
      maxTiltReach m P' π₀' (fun ω' ↦ linearPred γX γY (Y' ω') (X' ω')) n := by
  simp only [maxTiltReach_apply]; congr 1; ext T; simp only [Set.mem_ofPred_eq]
  have h1 : (fun ω ↦ T * linearPred γX γY (Y ω) (X ω)) =
      fun ω ↦ linearPred (T • γX) (T * γY) (Y ω) (X ω) := by
    ext ω; simp [linearPred_apply, real_inner_smul_left]; ring
  have h2 : (fun ω' ↦ T * linearPred γX γY (Y' ω') (X' ω')) =
      fun ω' ↦ linearPred (T • γX) (T * γY) (Y' ω') (X' ω') := by
    ext ω'; simp [linearPred_apply, real_inner_smul_left]; ring
  rw [h1, h2, popESS_eq_of_map_eq h_meas h_meas' hmap n (T • γX) (T * γY)]

/-- **Theorem 4.1, exact overflow ceiling**: `c_lo * T^2 ≤ log Λ ≤ B_max` gives
`T ≤ √(B_max / c_lo)`. -/
theorem overflowCeiling_of_lowerBound {c_lo B_max T : ℝ} (hc : 0 < c_lo) (hT : 0 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (π₀ w₀ : Ω → ℝ)
    (hlow : c_lo * T ^ 2 ≤ Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)))
    (hcap : Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) ≤ B_max) :
    T ≤ Real.sqrt (B_max / c_lo) := by
  simpa only [Real.sqrt_sq hT] using Real.sqrt_le_sqrt ((le_div_iff₀' hc).mpr (hlow.trans hcap))

/-- **Theorem 4.1, variance-sandwich overflow ceiling** (`2 v_- - v_+ > 0`). -/
theorem overflowCeiling_of_sandwich {v_lo v_hi B_max T : ℝ} (hv : 0 < 2 * v_lo - v_hi)
    (hT : 0 ≤ T) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ w₀ : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hK : Set.Icc 0 (2 * T) ⊆
      interior (integrableExpSet (fun ω ↦ -w₀ ω) (piZeroWeightedLaw P π₀)))
    (hbdd : ∀ s ∈ Set.Icc 0 (2 * T),
      v_lo ≤ tiltedVariance (fun ω ↦ -w₀ ω) (piZeroWeightedLaw P π₀) s ∧
        tiltedVariance (fun ω ↦ -w₀ ω) (piZeroWeightedLaw P π₀) s ≤ v_hi)
    (hcap : Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) ≤ B_max) :
    T ≤ Real.sqrt ((B_max + Real.log (∫ ω, π₀ ω ∂P)) / (2 * v_lo - v_hi)) ∧
      T ≤ Real.sqrt (B_max / (2 * v_lo - v_hi)) := by
  have hlog_neg := Real.log_neg (integral_pos_of_propensityOverlap hπ_m hπ_ov)
    (integral_lt_one_of_propensityOverlap hπ_m hπ_ov)
  have hs := (log_tiltFunctional_sandwich hπ_m hπ_ov hT hK hbdd).1
  have hsq : T ^ 2 ≤ (B_max + Real.log (∫ ω, π₀ ω ∂P)) / (2 * v_lo - v_hi) :=
    (le_div_iff₀' hv).mpr (by linarith)
  exact ⟨by simpa only [Real.sqrt_sq hT] using Real.sqrt_le_sqrt hsq,
    overflowCeiling_of_lowerBound hv hT P π₀ w₀ (by linarith) hcap⟩

/-- **Theorem 4.1, constant-variance overflow ceiling**. -/
theorem overflowCeiling_of_tiltedVariance_const {v_inf B_max T : ℝ} (hv : 0 < v_inf)
    (hT : 0 ≤ T) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ w₀ : Ω → ℝ} (hπ_m : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hK : Set.Icc 0 (2 * T) ⊆
      interior (integrableExpSet (fun ω ↦ -w₀ ω) (piZeroWeightedLaw P π₀)))
    (hvar_const : ∀ s ∈ Set.Icc 0 (2 * T),
      tiltedVariance (fun ω ↦ -w₀ ω) (piZeroWeightedLaw P π₀) s = v_inf)
    (hcap : Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) ≤ B_max) :
    T ≤ Real.sqrt (B_max / v_inf) := by
  simpa only [show 2 * v_inf - v_inf = v_inf by ring] using
    (overflowCeiling_of_sandwich (v_lo := v_inf) (v_hi := v_inf) (by linarith) hT hπ_m hπ_ov hK
      (fun s hs ↦ ⟨(hvar_const s hs).ge, (hvar_const s hs).le⟩) hcap).2

/-- **Theorem 4.1, asymptotic overflow ceiling** `T ≤ (1 + ε) √(B_max / v_inf)`. -/
theorem overflowCeiling_eventually {v_inf : ℝ} (hv : 0 < v_inf) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (π₀ w₀ : Ω → ℝ)
    (hquad : Tendsto (fun T ↦ Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) / T ^ 2)
      atTop (𝓝 v_inf)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ B_max ≥ B₀, ∀ T ≥ 0,
      Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) ≤ B_max →
        T ≤ (1 + ε) * Real.sqrt (B_max / v_inf) := by
  let c : ℝ := (1 + ε) ^ (-2 : ℤ) * v_inf; have hc_pos : 0 < c := by positivity
  have hc_lt : c < v_inf :=
    mul_lt_of_lt_one_left hv (by rw [zpow_neg, zpow_two, inv_lt_one_iff₀]; right; nlinarith)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hquad.eventually (Ioi_mem_nhds hc_lt))
  refine ⟨max 1 (v_inf * (max 1 T₀) ^ 2), fun B_max hB T hT hcap ↦ ?_⟩
  have hB2 := (le_max_right (1 : ℝ) (v_inf * (max 1 T₀) ^ 2)).trans hB
  by_cases hTT : T ≤ max 1 T₀
  · have hsq : T ^ 2 ≤ B_max / v_inf := (sq_le_sq' (by linarith [le_max_left (1 : ℝ) T₀]) hTT).trans
      ((le_div_iff₀ hv).mpr (by linarith))
    have hsqrt : T ≤ Real.sqrt (B_max / v_inf) := by
      simpa only [Real.sqrt_sq hT] using Real.sqrt_le_sqrt hsq
    exact hsqrt.trans (by nlinarith [Real.sqrt_nonneg (B_max / v_inf)])
  · push Not at hTT
    have hT_pos : 0 < T := lt_of_lt_of_le (zero_lt_one.trans_le (le_max_left _ _)) hTT.le
    have hceil := overflowCeiling_of_lowerBound hc_pos hT P π₀ w₀
      (((lt_div_iff₀ (sq_pos_of_pos hT_pos)).mp (hT₀ T ((le_max_right 1 T₀).trans hTT.le))).le) hcap
    have hid : B_max / c = (1 + ε) ^ 2 * (B_max / v_inf) := by
      dsimp only [c]; rw [zpow_neg, zpow_two]; field_simp [hv.ne', (by linarith : 1 + ε ≠ 0)]
    rwa [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at hceil

/-- **Theorem 4.1, uniform fixed-`B_max` overflow threshold**: beyond `T_max`
(independent of `n`), `Λ(T w_0) > exp(B_max)`. -/
theorem tiltFunctional_gt_exp_of_gt {v_inf : ℝ} (hv : 0 < v_inf) (B_max : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {π₀ : Ω → ℝ} (hπ_ov : propensityOverlap P π₀)
    (w₀ : Ω → ℝ)
    (hquad : Tendsto (fun T ↦ Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) / T ^ 2)
      atTop (𝓝 v_inf)) :
    ∃ T_max : ℝ, 0 ≤ T_max ∧ ∀ T > T_max,
      B_max < Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) ∧
        exp B_max < tiltFunctional P π₀ (fun ω ↦ T * w₀ ω) := by
  have hv2 : 0 < v_inf / 2 := half_pos hv
  obtain ⟨T₀, hT₀⟩ :=
    eventually_atTop.mp (hquad.eventually (Ioi_mem_nhds (by linarith : v_inf / 2 < v_inf)))
  refine ⟨max 1 (max T₀ (Real.sqrt (max 0 B_max / (v_inf / 2)))),
    le_trans zero_le_one (le_max_left _ _), fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hT)
  have hlow := (lt_div_iff₀ (sq_pos_of_pos hT_pos)).mp
    (hT₀ T (((le_max_left _ _).trans (le_max_right _ _)).trans hT.le))
  have hT_sq := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hT
  have hB_lt : max 0 B_max < (v_inf / 2) * T ^ 2 := (div_lt_iff₀' hv2).mp (by
    nlinarith [Real.sqrt_nonneg (max 0 B_max / (v_inf / 2)), hT_sq,
      Real.sq_sqrt (div_nonneg (le_max_left (0 : ℝ) B_max) hv2.le)])
  have hlog_gt : B_max < Real.log (tiltFunctional P π₀ (fun ω ↦ T * w₀ ω)) :=
    lt_of_le_of_lt (le_max_right (0 : ℝ) B_max) (lt_trans hB_lt hlow)
  exact ⟨hlog_gt, (Real.log_lt_log_iff (Real.exp_pos _) (pos_of_pos_log_of_nonneg
    (tiltFunctional_nonneg_of_overlap hπ_ov) (lt_of_le_of_lt (le_max_left _ _)
      (lt_trans hB_lt hlow)))).mp (by simpa only [Real.log_exp] using hlog_gt)⟩

end ScanReach

end Papers.arxiv_2610_14695
