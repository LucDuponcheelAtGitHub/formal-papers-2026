module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_01358.LinearizedOperatorL2
public import Papers.arxiv_2606_01358.LinearizedSemigroup
public import Papers.arxiv_2606_01358.LinearizedSpectralGap
public import Papers.arxiv_2606_01358.PointwiseDecayBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_01358.CollisionFreqAsymptotics
import Papers.arxiv_2606_01358.DenominatorMinusBounds
import Papers.arxiv_2606_01358.HydrodynamicIdentities
import Papers.arxiv_2606_01358.LinearizedKernelBounds
import Papers.arxiv_2606_01358.LinearizedOperator
import Papers.arxiv_2606_01358.ResonantSets
import Papers.arxiv_2606_01358.WeightedCollisionBounds

/-!
# Linearized Duhamel Formula, $L^\infty$ Semigroup, and Lemma 8.9

Formalizes the Duhamel infrastructure, kernel splitting estimates, $L^\infty(\mathbb{T})$
semigroup realization, and weak pointwise growth bound from Section 8.4
(`arXiv:2606.01358v1`, lines 2845–3064) under standard Lean axioms:

* Continuous embedding `lpTopToTwo : Lp ℝ ⊤ μB →L[ℝ] Lp ℝ 2 μB`, exact multiplication semigroup
  `fputExpMultOpLp` ($e^{c A}$), and the pointwise a.e. Duhamel inequality
  `duhamel_abs_ae_le_of_K_bound`.
* Splitting estimates `exists_fputLinearizedK2_split_bound` and
  `exists_fputLinearizedK_split_bound` for $K = -K_1 + 2K_2$, and bounded $L^\infty$
  generator/semigroup `fputLinearizedOpLinf` and `fputLinearizedSemigroupLinf`.
* **Lemma 8.9** (`fputLinearizedSemigroup_weak_Linfty_bound`):
  $\|e^{tL} g_0\|_{L^\infty} \le C_\delta \langle t \rangle^{1+\delta} \|g_0\|_{L^\infty}$.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann NormedSpace
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosDuh : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoDuh : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma hpos_duh {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∀ ξ : T, 0 < β * fputDispersion ξ + γ :=
  fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ

/-! ### 1. Embedding $L^\infty(\mathbb{T}) \hookrightarrow L^2(\mathbb{T})$ -/

section LpEmbeddings

/-- Pointwise a.e. bound $|u(\xi)| \le \|u\|_{L^\infty}$ for `Lp ℝ ⊤ brillouinMeasure`. -/
theorem ae_abs_le_norm_lpTop (u : Lp ℝ ⊤ brillouinMeasure) :
    ∀ᵐ ξ ∂brillouinMeasure, |(u : AddCircle (2 * Real.pi) → ℝ) ξ| ≤ ‖u‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (u : T → ℝ)) (μ := μB)] with ξ hξ
  have hle : ‖(u : T → ℝ) ξ‖ₑ ≤ eLpNorm (u : T → ℝ) ⊤ μB := hξ.trans eLpNormEssSup_le_eLpNorm_top
  rw [Real.eNorm_eq_ofReal_abs] at hle
  have hne : eLpNorm (u : T → ℝ) ⊤ μB ≠ ⊤ := (Lp.memLp u).eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
  exact hle.trans_eq (by rw [Lp.norm_def])

/-- Lift of a bounded `Lp ℝ 2` function to `Lp ℝ ⊤ brillouinMeasure`. -/
theorem memLp_top_of_ae_abs_le {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : AEStronglyMeasurable f brillouinMeasure) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ ξ ∂brillouinMeasure, |f ξ| ≤ M) :
    MemLp f ⊤ brillouinMeasure ∧ (eLpNorm f ⊤ brillouinMeasure).toReal ≤ M := by
  have he : eLpNorm f ⊤ μB ≤ ENNReal.ofReal M :=
    (eLpNorm_le_of_ae_bound hf (hb.mono fun ξ hξ ↦ by
      simpa only [Real.norm_eq_abs] using hξ)).trans_eq (by simp)
  exact ⟨memLp_top_of_bound hf M (hb.mono fun ξ hξ ↦ by simpa only [Real.norm_eq_abs] using hξ),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hM)⟩

/-- Continuous embedding `Lp ℝ ⊤ brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure`. -/
def lpTopToTwo : Lp ℝ ⊤ brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure :=
  LinearMap.mkContinuous
    { toFun u := ((Lp.memLp u).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)).toLp (u : T → ℝ)
      map_add' u v := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_add u v)
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c u) }
    (Real.sqrt (2 * Real.pi)) fun u ↦ by
      have hm := (Lp.memLp u).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)
      change ‖hm.toLp (u : T → ℝ)‖ ≤ Real.sqrt (2 * Real.pi) * ‖u‖
      rw [Lp.norm_toLp _ hm]
      have hae : ∀ᵐ ξ ∂μB, ‖(u : T → ℝ) ξ‖ ≤ ‖u‖ :=
        (ae_abs_le_norm_lpTop u).mono fun ξ hξ ↦ by simpa only [Real.norm_eq_abs] using hξ
      have he : eLpNorm (u : T → ℝ) 2 μB ≤ ENNReal.ofReal ‖u‖ * μB Set.univ ^ (1 / 2 : ℝ) := by
        refine (eLpNorm_le_of_ae_bound hm.aestronglyMeasurable hae).trans ?_
        rw [ENNReal.toReal_ofNat, one_div, mul_comm]
      rw [brillouinMeasure_univ, ENNReal.ofReal_rpow_of_nonneg Real.two_pi_pos.le (by norm_num),
        ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (norm_nonneg u)] at he
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
        (by rw [ENNReal.toReal_ofReal (by positivity), mul_comm])

theorem lpTopToTwo_coeFn (u : Lp ℝ ⊤ brillouinMeasure) :
    (lpTopToTwo u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      (u : AddCircle (2 * Real.pi) → ℝ) :=
  MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤))

theorem norm_lpTopToTwo_le (u : Lp ℝ ⊤ brillouinMeasure) :
    ‖lpTopToTwo u‖ ≤ Real.sqrt (2 * Real.pi) * ‖u‖ :=
  (lpTopToTwo.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _)
      (norm_nonneg u))

theorem lpTopToTwo_injective : Function.Injective lpTopToTwo := fun u v h ↦ by
  ext1
  exact (lpTopToTwo_coeFn u).symm.trans ((Lp.ext_iff.mp h).trans (lpTopToTwo_coeFn v))

end LpEmbeddings

/-! ### 2. Exponential Multiplier $e^{cA}$ and Duhamel Pointwise Bound -/

section DuhamelFormula

private lemma memLp_exp_mult {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (c : ℝ)
    (u : Lp ℝ 2 μB) :
    MemLp (fun ξ ↦ Real.exp (c * fputCollisionFreq β γ ξ) * (u : T → ℝ) ξ) 2 μB := by
  obtain ⟨Ca, _, hCa⟩ := exists_bound_fputCollisionFreq hpos
  have ha_c := fputCollisionFreq_continuous hpos
  have hm : AEStronglyMeasurable
      (fun ξ ↦ Real.exp (c * fputCollisionFreq β γ ξ) * (u : T → ℝ) ξ) μB :=
    ((Real.continuous_exp.comp (continuous_const.mul ha_c)).measurable.mul
      (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable
  refine ((Lp.memLp u).norm.const_smul (Real.exp (|c| * Ca))).mono' hm
    (Eventually.of_forall fun ξ ↦ ?_)
  have hle : c * fputCollisionFreq β γ ξ ≤ |c| * Ca := by
    calc c * fputCollisionFreq β γ ξ ≤ |c| * fputCollisionFreq β γ ξ :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (fputCollisionFreq_nonneg hpos ξ)
      _ ≤ |c| * Ca := mul_le_mul_of_nonneg_left (hCa ξ) (abs_nonneg c)
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (abs_nonneg _)

/-- Exponential multiplication operator $(e^{c A} u)(\xi) = e^{c a(\xi)} u(\xi)$ on
$L^2(\mathbb{T})$. -/
def fputExpMultOpLp (β γ c : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure :=
  let Ca := (exists_bound_fputCollisionFreq hpos).choose
  LinearMap.mkContinuous
    { toFun u := (memLp_exp_mult hpos c u).toLp _
      map_add' u v := by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add u v] with ξ hξ
        simp only [Pi.add_apply] at hξ ⊢; rw [hξ, mul_add]
      map_smul' r u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul r u] with ξ hξ
        simp only [Pi.smul_apply, smul_eq_mul] at hξ ⊢; rw [hξ]; ring }
    (Real.exp (|c| * Ca)) fun u ↦ by
      have hspec := (exists_bound_fputCollisionFreq hpos).choose_spec
      refine (Lp.norm_toLp _ (memLp_exp_mult hpos c u)).trans_le ?_
      have he : eLpNorm (fun ξ ↦ Real.exp (c * fputCollisionFreq β γ ξ) * (u : T → ℝ) ξ) 2 μB ≤
          eLpNorm (Real.exp (|c| * Ca) • (u : T → ℝ)) 2 μB :=
        eLpNorm_mono_ae (memLp_exp_mult hpos c u).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ by
            have hle : c * fputCollisionFreq β γ ξ ≤ |c| * Ca :=
              (mul_le_mul_of_nonneg_right (le_abs_self c)
                (fputCollisionFreq_nonneg hpos ξ)).trans
                (mul_le_mul_of_nonneg_left (hspec.2 ξ) (abs_nonneg c))
            rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (abs_nonneg _))
      calc (eLpNorm (fun ξ ↦ Real.exp (c * fputCollisionFreq β γ ξ) * (u : T → ℝ) ξ) 2 μB).toReal
          ≤ (eLpNorm (Real.exp (|c| * Ca) • (u : T → ℝ)) 2 μB).toReal :=
            ENNReal.toReal_mono ((Lp.memLp u).const_smul _).eLpNorm_lt_top.ne he
        _ = Real.exp (|c| * Ca) * ‖u‖ := by
            rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (Real.exp_pos _).le,
              ENNReal.toReal_ofReal (Real.exp_pos _).le]; rfl

theorem fputExpMultOpLp_coeFn (β γ c : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    (fputExpMultOpLp β γ c hpos u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ ↦ Real.exp (c * fputCollisionFreq β γ ξ) * (u : AddCircle (2 * Real.pi) → ℝ) ξ :=
  MemLp.coeFn_toLp (memLp_exp_mult hpos c u)

private lemma hasDerivAt_fputExpMultOpLp {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 μB) (t : ℝ) :
    HasDerivAt (fun s ↦ fputExpMultOpLp β γ s hpos u)
      (fputLinearizedMultOpLp β γ hpos (fputExpMultOpLp β γ t hpos u)) t := by
  obtain ⟨Ca, hCa_pos, hCa⟩ := exists_bound_fputCollisionFreq hpos
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set K : ℝ := Ca ^ 2 * Real.exp ((|t| + 1) * Ca)
  have hK_nn : 0 ≤ K := by positivity
  have hbound : ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 →
      ‖h⁻¹ • (fputExpMultOpLp β γ (t + h) hpos u - fputExpMultOpLp β γ t hpos u) -
        fputLinearizedMultOpLp β γ hpos (fputExpMultOpLp β γ t hpos u)‖ ≤ |h| * K * ‖u‖ := by
    intro h hh0 hh1
    set D := h⁻¹ • (fputExpMultOpLp β γ (t + h) hpos u - fputExpMultOpLp β γ t hpos u) -
      fputLinearizedMultOpLp β γ hpos (fputExpMultOpLp β γ t hpos u)
    have hae : (D : T → ℝ) =ᵐ[μB] fun ξ ↦
        (h⁻¹ * (Real.exp ((t + h) * fputCollisionFreq β γ ξ) -
            Real.exp (t * fputCollisionFreq β γ ξ)) -
          fputCollisionFreq β γ ξ * Real.exp (t * fputCollisionFreq β γ ξ)) * (u : T → ℝ) ξ := by
      filter_upwards [Lp.coeFn_sub
          (h⁻¹ • (fputExpMultOpLp β γ (t + h) hpos u - fputExpMultOpLp β γ t hpos u))
          (fputLinearizedMultOpLp β γ hpos (fputExpMultOpLp β γ t hpos u)),
        Lp.coeFn_smul h⁻¹ (fputExpMultOpLp β γ (t + h) hpos u - fputExpMultOpLp β γ t hpos u),
        Lp.coeFn_sub (fputExpMultOpLp β γ (t + h) hpos u) (fputExpMultOpLp β γ t hpos u),
        fputExpMultOpLp_coeFn β γ (t + h) hpos u, fputExpMultOpLp_coeFn β γ t hpos u,
        fputLinearizedMultOpLp_coeFn β γ hpos (fputExpMultOpLp β γ t hpos u)]
        with ξ hD hsm hsub hth ht hA
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fputLinearizedMultOp_apply] at *
      rw [hD, hsm, hsub, hth, ht, hA, ht]; ring
    have hpt : ∀ ξ : T, |h⁻¹ * (Real.exp ((t + h) * fputCollisionFreq β γ ξ) -
          Real.exp (t * fputCollisionFreq β γ ξ)) -
        fputCollisionFreq β γ ξ * Real.exp (t * fputCollisionFreq β γ ξ)| ≤ |h| * K := fun ξ ↦ by
      set a := fputCollisionFreq β γ ξ
      have ha0 : 0 ≤ a := fputCollisionFreq_nonneg hpos ξ
      have haC : a ≤ Ca := hCa ξ
      let φ : ℝ → ℝ := fun s ↦ Real.exp (s * a) - s * (a * Real.exp (t * a))
      let φ' : ℝ → ℝ := fun s ↦ a * (Real.exp (s * a) - Real.exp (t * a))
      have hφ' : ∀ s ∈ uIcc t (t + h), HasDerivAt φ (φ' s) s := fun s _ ↦ by
        refine ((((hasDerivAt_id' s).mul_const a).exp).sub
          ((hasDerivAt_id' s).mul_const _)).congr_deriv ?_
        dsimp only [φ']; ring
      have hdiff_eq : h⁻¹ * (Real.exp ((t + h) * a) - Real.exp (t * a)) - a * Real.exp (t * a) =
          h⁻¹ * (φ (t + h) - φ t) := by
        dsimp only [φ]; field_simp [hh0]; ring
      have hbd' : ∀ s ∈ uIcc t (t + h), |φ' s| ≤ |h| * K := fun s hs ↦ by
        have hst : |s - t| ≤ |h| := by
          rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
            constructor <;> linarith [le_abs_self h, neg_abs_le h]
        have hs_abs : |s| ≤ |t| + 1 := by
          have htri : |s| ≤ |s - t| + |t| := by
            simpa [sub_add_cancel] using abs_add_le (s - t) t
          linarith
        have hmv_exp : |Real.exp (s * a) - Real.exp (t * a)| ≤
            Real.exp ((|t| + 1) * Ca) * (|s - t| * a) := by
          have hexp := Convex.norm_image_sub_le_of_norm_deriv_le
            (fun x _ ↦ (Real.hasDerivAt_exp x).differentiableAt) (fun x hx ↦ by
              have hx_u : x ∈ uIcc (t * a) (s * a) := hx
              have hxb : x ≤ (|t| + 1) * Ca := by
                rcases mem_uIcc.mp hx_u with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact h2.trans (mul_le_mul ((le_abs_self s).trans hs_abs) haC ha0 (by positivity))
                · exact h2.trans (mul_le_mul (by linarith [le_abs_self t]) haC ha0 (by positivity))
              rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_le_exp.mpr hxb) (convex_uIcc _ _) (left_mem_uIcc) (right_mem_uIcc)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, show s * a - t * a = (s - t) * a by ring,
            abs_mul, abs_of_nonneg ha0] at hexp
          exact hexp
        dsimp only [φ', K]
        rw [abs_mul, abs_of_nonneg ha0]
        calc a * |Real.exp (s * a) - Real.exp (t * a)|
            ≤ a * (Real.exp ((|t| + 1) * Ca) * (|s - t| * a)) :=
              mul_le_mul_of_nonneg_left hmv_exp ha0
          _ = |s - t| * (a ^ 2 * Real.exp ((|t| + 1) * Ca)) := by ring
          _ ≤ |h| * (Ca ^ 2 * Real.exp ((|t| + 1) * Ca)) :=
              mul_le_mul hst (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 haC 2)
                (Real.exp_pos _).le) (by positivity) (abs_nonneg h)
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s hs ↦ (hφ' s hs).differentiableAt) (fun s hs ↦ by
          rw [(hφ' s hs).deriv, Real.norm_eq_abs]; exact hbd' s hs)
        (convex_uIcc _ _) (left_mem_uIcc) (right_mem_uIcc)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmv
      rw [hdiff_eq, abs_mul, abs_inv]
      calc |h|⁻¹ * |φ (t + h) - φ t| ≤ |h|⁻¹ * (|h| * K * |h|) :=
            mul_le_mul_of_nonneg_left hmv (inv_nonneg.2 (abs_nonneg h))
        _ = |h| * K := by field_simp [abs_ne_zero.mpr hh0]
    have he : eLpNorm (D : T → ℝ) 2 μB ≤ eLpNorm ((|h| * K) • (u : T → ℝ)) 2 μB :=
      eLpNorm_mono_ae (Lp.aestronglyMeasurable D) (hae.mono fun ξ hξ ↦ by
        rw [hξ, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (mul_nonneg (abs_nonneg h) hK_nn)]
        exact mul_le_mul_of_nonneg_right (hpt ξ) (abs_nonneg _))
    rw [Lp.norm_def]
    calc (eLpNorm (D : T → ℝ) 2 μB).toReal
        ≤ (eLpNorm ((|h| * K) • (u : T → ℝ)) 2 μB).toReal :=
          ENNReal.toReal_mono ((Lp.memLp u).const_smul (|h| * K)).eLpNorm_lt_top.ne he
      _ = |h| * K * ‖u‖ := by
          rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (by positivity),
            ENNReal.toReal_ofReal (by positivity)]; rfl
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (g := fun h : ℝ ↦ |h| * (K * ‖u‖))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
  · refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩)
    intro h hh hne
    rw [mem_compl_singleton_iff] at hne
    rw [Real.dist_eq, sub_zero] at hh
    exact (hbound h hne hh.le).trans_eq (mul_assoc _ _ _)
  · exact (by simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const (K * ‖u‖) :
      Tendsto (fun h : ℝ ↦ |h| * (K * ‖u‖)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds

/-- Equivalence $e^{c A} = \text{fputExpMultOpLp } \beta\,\gamma\,c$ on $L^2(\mathbb{T})$. -/
theorem exp_smul_fputLinearizedMultOpLp_eq (β γ c : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    NormedSpace.exp (c • fputLinearizedMultOpLp β γ hpos) = fputExpMultOpLp β γ c hpos := by
  let _ : NormedAlgebra ℚ (Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB) := .restrictScalars ℚ ℝ _
  set A_op := fputLinearizedMultOpLp β γ hpos
  ext1 u
  let Φ : ℝ → Lp ℝ 2 μB := fun r ↦
    NormedSpace.exp ((c - r) • A_op) (fputExpMultOpLp β γ r hpos u)
  have hderiv : ∀ r : ℝ, HasDerivAt Φ 0 r := fun r ↦ by
    have hE : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c - s) • A_op))
        (-A_op * NormedSpace.exp ((c - r) • A_op)) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c - s) (-1 : ℝ) r := (hasDerivAt_id r).const_sub c
      have h2 := (hasDerivAt_exp_smul_const' A_op (c - r)).scomp r h1
      refine h2.congr_deriv ?_
      change (-1 : ℝ) • (A_op * NormedSpace.exp ((c - r) • A_op)) =
        -A_op * NormedSpace.exp ((c - r) • A_op)
      simp
    refine (HasDerivAt.clm_apply hE (hasDerivAt_fputExpMultOpLp hpos u r)).congr_deriv ?_
    have hc : Commute (-A_op) (NormedSpace.exp ((c - r) • A_op)) := by
      simpa [neg_mul, mul_neg] using
        ((Commute.refl A_op).smul_right (c - r)).exp_right.neg_left
    change (-A_op * NormedSpace.exp ((c - r) • A_op)) (fputExpMultOpLp β γ r hpos u) +
        NormedSpace.exp ((c - r) • A_op) (A_op (fputExpMultOpLp β γ r hpos u)) = 0
    rw [hc.eq]
    change NormedSpace.exp ((c - r) • A_op) (-A_op (fputExpMultOpLp β γ r hpos u)) +
      NormedSpace.exp ((c - r) • A_op) (A_op (fputExpMultOpLp β γ r hpos u)) = 0
    rw [map_neg, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) c 0
  dsimp only [Φ] at hconst
  rw [sub_self, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, sub_zero] at hconst
  have h0 : fputExpMultOpLp β γ 0 hpos u = u := by
    ext1
    filter_upwards [fputExpMultOpLp_coeFn β γ 0 hpos u] with ξ hξ
    rw [hξ, zero_mul, Real.exp_zero, one_mul]
  rw [h0] at hconst
  exact hconst.symm

/-- Exact Duhamel integral formula in $L^2(\mathbb{T})$ for the linearized FPUT semigroup:
$e^{tL} g_0 = e^{-tA} g_0 + \int_0^t e^{-(t-s)A} K (e^{sL} g_0)\,\mathrm{d}s$. -/
theorem fputLinearizedSemigroupLp_duhamel {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (g₀ : Lp ℝ 2 brillouinMeasure) (t : ℝ) :
    fputLinearizedSemigroupLp β γ hpos t g₀ =
      fputExpMultOpLp β γ (-t) hpos g₀ +
        ∫ s in (0 : ℝ)..t, fputExpMultOpLp β γ (s - t) hpos
          (fputLinearizedKLp β γ hpos (fputLinearizedSemigroupLp β γ hpos s g₀)) := by
  let _ : NormedAlgebra ℚ (Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB) := .restrictScalars ℚ ℝ _
  set A_op := fputLinearizedMultOpLp β γ hpos
  set K_op := fputLinearizedKLp β γ hpos
  let E : ℝ → Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB := fun s ↦ NormedSpace.exp ((s - t) • A_op)
  let g : ℝ → Lp ℝ 2 μB := fun s ↦ fputLinearizedSemigroupLp β γ hpos s g₀
  let Ψ : ℝ → Lp ℝ 2 μB := fun s ↦ E s (g s)
  have hΨ_deriv : ∀ s : ℝ, HasDerivAt Ψ (E s (K_op (g s))) s := fun s ↦ by
    have hE_d : HasDerivAt E (E s * A_op) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r - t) 1 s := by
        simpa using (hasDerivAt_id s).sub_const t
      have h2 := (hasDerivAt_exp_smul_const' A_op (s - t)).scomp s h1
      have hcomm := ((Commute.refl A_op).smul_right (s - t)).exp_right
      simpa [E, Function.comp_def, hcomm.eq] using h2
    have hg_d := hasDerivAt_fputLinearizedSemigroupLp_apply β γ hpos g₀ s
    refine (HasDerivAt.clm_apply hE_d hg_d).congr_deriv ?_
    change E s (A_op (g s)) + E s (fputLinearizedOpLp β γ hpos (g s)) = E s (K_op (g s))
    rw [fputLinearizedOpLp_def, neg_add_eq_sub, sub_apply]
    change E s (A_op (g s)) + E s (K_op (g s) - A_op (g s)) = E s (K_op (g s))
    rw [← map_add, add_sub_cancel]
  have hg_cont : Continuous g :=
    Continuous.clm_apply (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_fputLinearizedSemigroupLp β γ hpos s).continuousAt) continuous_const
  have hE_cont : Continuous E := by
    rw [continuous_iff_continuousAt]; intro s
    have h1 : HasDerivAt (fun r : ℝ ↦ r - t) 1 s := by
      simpa using (hasDerivAt_id s).sub_const t
    exact ((hasDerivAt_exp_smul_const' A_op (s - t)).scomp s h1).continuousAt
  have hΨ'_cont : Continuous (fun s ↦ fputExpMultOpLp β γ (s - t) hpos (K_op (g s))) := by
    have heq : (fun s ↦ fputExpMultOpLp β γ (s - t) hpos (K_op (g s))) =
        fun s ↦ E s (K_op (g s)) := funext fun s ↦ by
      rw [← exp_smul_fputLinearizedMultOpLp_eq β γ (s - t) hpos]
    rw [heq]; exact Continuous.clm_apply hE_cont (K_op.continuous.comp hg_cont)
  have hE_int : IntervalIntegrable (fun s ↦ E s (K_op (g s))) volume 0 t :=
    (hΨ'_cont.congr fun s ↦ by
      dsimp only [E]
      rw [exp_smul_fputLinearizedMultOpLp_eq β γ (s - t) hpos]).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΨ_deriv s) hE_int
  have heq_int : ∫ s in (0 : ℝ)..t, E s (K_op (g s)) =
      ∫ s in (0 : ℝ)..t, fputExpMultOpLp β γ (s - t) hpos (K_op (g s)) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [E]; rw [exp_smul_fputLinearizedMultOpLp_eq β γ (s - t) hpos]
  rw [heq_int] at hftc
  have hΨt : Ψ t = g t := by dsimp only [Ψ, E]; rw [sub_self, zero_smul, NormedSpace.exp_zero]; rfl
  have hΨ0 : Ψ 0 = fputExpMultOpLp β γ (-t) hpos g₀ := by
    dsimp only [Ψ, E, g]
    rw [zero_sub, fputLinearizedSemigroupLp_zero, one_apply_eq_self,
      exp_smul_fputLinearizedMultOpLp_eq β γ (-t) hpos]
  rw [hΨt, hΨ0] at hftc
  exact eq_add_of_sub_eq' hftc.symm

private lemma ae_abs_le_of_abs_setIntegral_le {u R : T → ℝ} (hu : Integrable u μB)
    (hR : Integrable R μB)
    (hle : ∀ S : Set T, MeasurableSet S → |∫ ξ in S, u ξ ∂μB| ≤ ∫ ξ in S, R ξ ∂μB) :
    ∀ᵐ ξ ∂μB, |u ξ| ≤ R ξ := by
  have h_pos : ∀ S : Set T, MeasurableSet S →
      ∫ ξ in S, |u ξ| ∂μB ≤ ∫ ξ in S, R ξ ∂μB := fun S hS ↦ by
    let S₁ := S ∩ {ξ : T | 0 ≤ hu.1.mk u ξ}
    let S₂ := S ∩ {ξ : T | hu.1.mk u ξ < 0}
    have hS₁ : MeasurableSet S₁ :=
      hS.inter (measurableSet_le measurable_const hu.1.stronglyMeasurable_mk.measurable)
    have hS₂ : MeasurableSet S₂ :=
      hS.inter (measurableSet_lt hu.1.stronglyMeasurable_mk.measurable measurable_const)
    have hdisj : Disjoint S₁ S₂ :=
      Set.disjoint_left.mpr fun ξ h1 h2 ↦ not_lt.mpr (show 0 ≤ hu.1.mk u ξ from h1.2) h2.2
    have hunion : S₁ ∪ S₂ = S := by
      ext ξ; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt 0 (hu.1.mk u ξ) with h0 | h0
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h0⟩
    have hae_u := hu.1.ae_eq_mk
    have h1' : ∫ ξ in S₁, |u ξ| ∂μB ≤ ∫ ξ in S₁, R ξ ∂μB := by
      have hae1 : ∫ ξ in S₁, |u ξ| ∂μB = ∫ ξ in S₁, u ξ ∂μB := by
        calc ∫ ξ in S₁, |u ξ| ∂μB = ∫ ξ in S₁, |hu.1.mk u ξ| ∂μB :=
              integral_congr_ae (ae_restrict_of_ae (hae_u.mono fun ξ h ↦ congrArg abs h))
          _ = ∫ ξ in S₁, hu.1.mk u ξ ∂μB :=
              setIntegral_congr_fun hS₁ fun ξ hξ ↦ abs_of_nonneg hξ.2
          _ = ∫ ξ in S₁, u ξ ∂μB :=
              integral_congr_ae (ae_restrict_of_ae (hae_u.symm.mono fun ξ h ↦ h))
      rw [hae1]; exact (le_abs_self _).trans (hle S₁ hS₁)
    have h2' : ∫ ξ in S₂, |u ξ| ∂μB ≤ ∫ ξ in S₂, R ξ ∂μB := by
      have hae2 : ∫ ξ in S₂, |u ξ| ∂μB = -∫ ξ in S₂, u ξ ∂μB := by
        calc ∫ ξ in S₂, |u ξ| ∂μB = ∫ ξ in S₂, |hu.1.mk u ξ| ∂μB :=
              integral_congr_ae (ae_restrict_of_ae (hae_u.mono fun ξ h ↦ congrArg abs h))
          _ = ∫ ξ in S₂, -hu.1.mk u ξ ∂μB :=
              setIntegral_congr_fun hS₂ fun ξ hξ ↦ abs_of_neg hξ.2
          _ = -∫ ξ in S₂, hu.1.mk u ξ ∂μB := integral_neg _
          _ = -∫ ξ in S₂, u ξ ∂μB := congrArg Neg.neg
              (integral_congr_ae (ae_restrict_of_ae (hae_u.symm.mono fun ξ h ↦ h)))
      rw [hae2]; exact (neg_le_abs _).trans (hle S₂ hS₂)
    have hu_abs : Integrable (fun ξ ↦ |u ξ|) μB := hu.norm
    rw [← hunion, setIntegral_union hdisj hS₂ hu_abs.integrableOn hu_abs.integrableOn,
      setIntegral_union hdisj hS₂ hR.integrableOn hR.integrableOn]
    exact add_le_add h1' h2'
  let u_mk := hu.1.mk u; let R_mk := hR.1.mk R
  let Sbad := {ξ : T | R_mk ξ < |u_mk ξ|}
  have hSbad : MeasurableSet Sbad :=
    measurableSet_lt hR.1.stronglyMeasurable_mk.measurable
      (continuous_abs.measurable.comp hu.1.stronglyMeasurable_mk.measurable)
  have hu_ae_norm : (fun ξ ↦ |u ξ|) =ᵐ[μB] fun ξ ↦ |u_mk ξ| :=
    hu.1.ae_eq_mk.mono fun ξ h ↦ congrArg abs h
  have hint_le : ∫ ξ in Sbad, (|u_mk ξ| - R_mk ξ) ∂μB ≤ 0 := by
    have hdiff := h_pos Sbad hSbad
    have h1 : ∫ ξ in Sbad, |u ξ| ∂μB = ∫ ξ in Sbad, |u_mk ξ| ∂μB :=
      integral_congr_ae (ae_restrict_of_ae hu_ae_norm)
    have h2 : ∫ ξ in Sbad, R ξ ∂μB = ∫ ξ in Sbad, R_mk ξ ∂μB :=
      integral_congr_ae (ae_restrict_of_ae hR.1.ae_eq_mk)
    rw [h1, h2] at hdiff
    have hu_int : IntegrableOn (fun ξ ↦ |u_mk ξ|) Sbad μB := (hu.norm.congr hu_ae_norm).integrableOn
    have hR_int : IntegrableOn R_mk Sbad μB := (hR.congr hR.1.ae_eq_mk).integrableOn
    rw [integral_sub hu_int hR_int]; linarith
  have hae_nonpos : ∀ᵐ ξ ∂(brillouinMeasure.restrict Sbad), |u_mk ξ| - R_mk ξ = 0 := by
    have hnn : 0 ≤ᵐ[brillouinMeasure.restrict Sbad] fun ξ ↦ |u_mk ξ| - R_mk ξ :=
      ae_restrict_mem hSbad |>.mono fun ξ hξ ↦ sub_nonneg.mpr (le_of_lt hξ)
    have heq0 : ∫ ξ in Sbad, (|u_mk ξ| - R_mk ξ) ∂μB = 0 :=
      le_antisymm hint_le (integral_nonneg_of_ae hnn)
    exact (integral_eq_zero_iff_of_nonneg_ae hnn
      (((hu.norm.congr hu_ae_norm).sub (hR.congr hR.1.ae_eq_mk)).integrableOn)).mp heq0
  have hzero : μB Sbad = 0 := by
    rw [← Measure.restrict_apply_self μB Sbad]
    have hae_false : ∀ᵐ ξ ∂(brillouinMeasure.restrict Sbad), ξ ∉ Sbad :=
      (ae_restrict_mem hSbad).mp (hae_nonpos.mono fun ξ h0 hmem ↦ by
        have hlt : 0 < |u_mk ξ| - R_mk ξ := sub_pos.mpr hmem
        linarith)
    simpa [not_not] using ae_iff.mp hae_false
  have hae_good : ∀ᵐ ξ ∂μB, |u_mk ξ| ≤ R_mk ξ := by
    filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ hξ
    exact not_lt.mp hξ
  filter_upwards [hae_good, hu.1.ae_eq_mk, hR.1.ae_eq_mk] with ξ h1 h2 h3
  rw [h2, h3]; exact h1

/-- Pointwise a.e. Duhamel inequality for the linearized FPUT semigroup $e^{tL}$. -/
theorem duhamel_abs_ae_le_of_K_bound {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    {g₀ : Lp ℝ 2 brillouinMeasure} {t M_B : ℝ} (ht : 0 ≤ t)
    {B : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hB_meas : Measurable (Function.uncurry B))
    (hB_nn : ∀ s ∈ Set.Icc 0 t, ∀ ξ, 0 ≤ B s ξ)
    (hB_bd : ∀ s ∈ Set.Icc 0 t, ∀ ξ, B s ξ ≤ M_B)
    (hK_le : ∀ s ∈ Set.Icc 0 t, ∀ᵐ ξ ∂brillouinMeasure,
      |(fputLinearizedKLp β γ hpos (fputLinearizedSemigroupLp β γ hpos s g₀) :
        AddCircle (2 * Real.pi) → ℝ) ξ| ≤ B s ξ) :
    ∀ᵐ ξ ∂brillouinMeasure,
      |(fputLinearizedSemigroupLp β γ hpos t g₀ : AddCircle (2 * Real.pi) → ℝ) ξ| ≤
        Real.exp (-t * fputCollisionFreq β γ ξ) * |(g₀ : AddCircle (2 * Real.pi) → ℝ) ξ| +
          ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ := by
  set K_op := fputLinearizedKLp β γ hpos
  let g : ℝ → Lp ℝ 2 μB := fun s ↦ fputLinearizedSemigroupLp β γ hpos s g₀
  let φ : ℝ → Lp ℝ 2 μB := fun s ↦ fputExpMultOpLp β γ (s - t) hpos (K_op (g s))
  have hg_cont : Continuous g :=
    Continuous.clm_apply (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_fputLinearizedSemigroupLp β γ hpos s).continuousAt) continuous_const
  have hφ_cont : Continuous φ := by
    let _ : NormedAlgebra ℚ (Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB) := .restrictScalars ℚ ℝ _
    have heq : φ = fun s ↦ NormedSpace.exp ((s - t) • fputLinearizedMultOpLp β γ hpos)
        (K_op (g s)) := funext fun s ↦ by
      dsimp only [φ]; rw [exp_smul_fputLinearizedMultOpLp_eq]
    rw [heq]
    have hE : Continuous (fun s : ℝ ↦
        NormedSpace.exp ((s - t) • fputLinearizedMultOpLp β γ hpos)) :=
      continuous_iff_continuousAt.mpr fun s ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ r - t) 1 s := by
          simpa using (hasDerivAt_id s).sub_const t
        exact ((hasDerivAt_exp_smul_const' (fputLinearizedMultOpLp β γ hpos) (s - t)).scomp s
          h1).continuousAt
    exact Continuous.clm_apply hE (K_op.continuous.comp hg_cont)
  have hφ_int : IntervalIntegrable φ volume 0 t := hφ_cont.intervalIntegrable 0 t
  have ha_m : Measurable (fputCollisionFreq β γ) := (fputCollisionFreq_continuous hpos).measurable
  have hexp_B_m : Measurable (fun q : ℝ × T ↦
      Real.exp (-(t - q.1) * fputCollisionFreq β γ q.2) * B q.1 q.2) :=
    (Real.continuous_exp.measurable.comp
      (((measurable_const.sub measurable_fst).neg).mul (ha_m.comp measurable_snd))).mul hB_meas
  have hprod_int : Integrable (fun q : ℝ × T ↦
      Real.exp (-(t - q.1) * fputCollisionFreq β γ q.2) * B q.1 q.2)
      ((volume.restrict (Ioc 0 t)).prod μB) := by
    have _ : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const M_B).mono' hexp_B_m.aestronglyMeasurable ?_
    have hset : MeasurableSet {q : ℝ × T |
        ‖Real.exp (-(t - q.1) * fputCollisionFreq β γ q.2) * B q.1 q.2‖ ≤ M_B} :=
      measurableSet_le (continuous_norm.measurable.comp hexp_B_m) measurable_const
    refine (Measure.ae_prod_iff_ae_ae hset).mpr ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ Eventually.of_forall fun ξ ↦ ?_
    have hs_icc : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
    have hexp_nn : 0 ≤ Real.exp (-(t - s) * fputCollisionFreq β γ ξ) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-(t - s) * fputCollisionFreq β γ ξ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hs.2))
        (fputCollisionFreq_nonneg hpos ξ)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hexp_nn (hB_nn s hs_icc ξ))]
    exact (mul_le_mul hexp_le (hB_bd s hs_icc ξ) (hB_nn s hs_icc ξ) zero_le_one).trans_eq
      (one_mul _)
  let R : T → ℝ := fun ξ ↦ Real.exp (-t * fputCollisionFreq β γ ξ) * |(g₀ : T → ℝ) ξ| +
    ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ
  have hR_int : Integrable R μB := by
    have hg0_int : Integrable (fun ξ ↦ Real.exp (-t * fputCollisionFreq β γ ξ) *
        |(g₀ : T → ℝ) ξ|) μB :=
      (((Lp.memLp g₀).integrable one_le_two).norm).mono'
        ((Real.continuous_exp.measurable.comp (measurable_const.mul ha_m)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable g₀).norm) (Eventually.of_forall fun ξ ↦ by
          have hexp_le : Real.exp (-t * fputCollisionFreq β γ ξ) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
              (fputCollisionFreq_nonneg hpos ξ)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)).trans_eq (one_mul _))
    have hint_s : Integrable (fun ξ ↦ ∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ) μB := by
      rw [show (fun ξ ↦ ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ) =
          fun ξ ↦ ∫ s in Ioc 0 t, Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ from
        funext fun ξ ↦ by rw [intervalIntegral.integral_of_le ht]]
      exact hprod_int.integral_prod_right
    exact hg0_int.add hint_s
  refine ae_abs_le_of_abs_setIntegral_le
    ((Lp.memLp (fputLinearizedSemigroupLp β γ hpos t g₀)).integrable one_le_two) hR_int
    fun S hS ↦ ?_
  have hχ_mem : MemLp (S.indicator (fun _ : T ↦ (1 : ℝ))) 2 μB :=
    (memLp_const (1 : ℝ)).indicator hS.nullMeasurableSet
  let χ : Lp ℝ 2 μB := hχ_mem.toLp (S.indicator (fun _ : T ↦ (1 : ℝ)))
  have hχ_inner : ∀ w : Lp ℝ 2 μB, ⟪χ, w⟫_ℝ = ∫ ξ in S, (w : T → ℝ) ξ ∂μB := fun w ↦ by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun ξ ↦ ⟪(χ : T → ℝ) ξ, (w : T → ℝ) ξ⟫_ℝ) =ᵐ[μB]
        S.indicator (fun ξ ↦ (w : T → ℝ) ξ) := by
      filter_upwards [hχ_mem.coeFn_toLp] with ξ hξ
      rw [RCLike.inner_apply, conj_trivial, hξ]
      by_cases hmem : ξ ∈ S <;> simp [hmem]
    rw [integral_congr_ae hae, integral_indicator hS]
  have hduh := congr_arg (innerSL ℝ χ) (fputLinearizedSemigroupLp_duhamel hpos g₀ t)
  rw [map_add, intervalIntegral.integral_of_le ht,
    ← ContinuousLinearMap.integral_comp_comm _ hφ_int.1,
    innerSL_apply_apply, innerSL_apply_apply] at hduh
  have hχ_g₀ : ⟪χ, fputExpMultOpLp β γ (-t) hpos g₀⟫_ℝ =
      ∫ ξ in S, Real.exp (-t * fputCollisionFreq β γ ξ) * (g₀ : T → ℝ) ξ ∂μB := by
    rw [hχ_inner]; exact setIntegral_congr_ae hS
      ((fputExpMultOpLp_coeFn β γ (-t) hpos g₀).mono fun ξ hξ _ ↦ hξ)
  have hχ_φ : ∀ s, ⟪χ, φ s⟫_ℝ =
      ∫ ξ in S, Real.exp (-(t - s) * fputCollisionFreq β γ ξ) *
        (K_op (g s) : T → ℝ) ξ ∂μB := fun s ↦ by
    rw [hχ_inner]
    refine setIntegral_congr_ae hS
      ((fputExpMultOpLp_coeFn β γ (s - t) hpos (K_op (g s))).mono fun ξ hξ _ ↦ ?_)
    rw [hξ, show s - t = -(t - s) by ring]
  have h_s_eq : (∫ s in Ioc 0 t, innerSL ℝ χ (φ s)) =
      ∫ s in Ioc 0 t, ∫ ξ in S, Real.exp (-(t - s) * fputCollisionFreq β γ ξ) *
        (K_op (g s) : T → ℝ) ξ ∂μB :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      rw [innerSL_apply_apply]; exact hχ_φ s
  have h_swap : (∫ s in Ioc 0 t, ∫ ξ in S,
        Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ ∂μB) =
      ∫ ξ in S, (∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ) ∂μB := by
    have hpi : Integrable (fun q : ℝ × T ↦
        Real.exp (-(t - q.1) * fputCollisionFreq β γ q.2) * B q.1 q.2)
        ((volume.restrict (Ioc 0 t)).prod (brillouinMeasure.restrict S)) :=
      hprod_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [MeasureTheory.integral_integral_swap hpi]
    exact setIntegral_congr_fun hS fun ξ _ ↦ by rw [← intervalIntegral.integral_of_le ht]
  have hI0_le : |⟪χ, fputExpMultOpLp β γ (-t) hpos g₀⟫_ℝ| ≤
      ∫ ξ in S, Real.exp (-t * fputCollisionFreq β γ ξ) * |(g₀ : T → ℝ) ξ| ∂μB := by
    rw [hχ_g₀, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun hS fun ξ _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hI1_le : |∫ s in Ioc 0 t, innerSL ℝ χ (φ s)| ≤
      ∫ ξ in S, (∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ) ∂μB := by
    rw [h_s_eq, ← h_swap, ← Real.norm_eq_abs]
    have hi_lhs : IntegrableOn (fun s ↦ ∫ ξ in S,
        Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * (K_op (g s) : T → ℝ) ξ ∂μB)
        (Ioc 0 t) volume := by
      have hi_phi : IntegrableOn (fun s ↦ innerSL ℝ χ (φ s)) (Ioc 0 t) volume :=
        (innerSL ℝ χ).integrable_comp hφ_int.1
      refine hi_phi.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      dsimp only; rw [innerSL_apply_apply, hχ_φ]
    have hi_rhs : IntegrableOn (fun s ↦ ∫ ξ in S,
        Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ ∂μB) (Ioc 0 t) volume :=
      (hprod_int.mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hi_lhs.norm hi_rhs measurableSet_Ioc fun s hs ↦ ?_)
    have hs_icc : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
    have hK_int : Integrable (fun ξ ↦ Real.exp (-(t - s) * fputCollisionFreq β γ ξ) *
        (K_op (g s) : T → ℝ) ξ) (brillouinMeasure.restrict S) :=
      ((Lp.memLp (fputExpMultOpLp β γ (s - t) hpos (K_op (g s)))).integrable one_le_two).congr
        (fputExpMultOpLp_coeFn β γ (s - t) hpos (K_op (g s)) |>.mono fun ξ hξ ↦ by
          dsimp only at hξ ⊢; rw [hξ, show s - t = -(t - s) by ring]) |>.integrableOn
    have hB_int : Integrable (fun ξ ↦ Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ)
        (brillouinMeasure.restrict S) :=
      (integrable_const M_B).mono' (hexp_B_m.comp (measurable_const.prodMk
        measurable_id)).aestronglyMeasurable (ae_of_all _ fun ξ ↦ by
          have hexp_nn : 0 ≤ Real.exp (-(t - s) * fputCollisionFreq β γ ξ) := (Real.exp_pos _).le
          have hexp_le : Real.exp (-(t - s) * fputCollisionFreq β γ ξ) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hs.2))
              (fputCollisionFreq_nonneg hpos ξ)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hexp_nn (hB_nn s hs_icc ξ))]
          exact (mul_le_mul hexp_le (hB_bd s hs_icc ξ) (hB_nn s hs_icc ξ) zero_le_one).trans_eq
            (one_mul _))
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hK_int.norm hB_int ?_)
    filter_upwards [ae_restrict_of_ae (hK_le s hs_icc)] with ξ hξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hξ (Real.exp_pos _).le
  have h1_int : Integrable (fun ξ ↦ Real.exp (-t * fputCollisionFreq β γ ξ) *
      |(g₀ : T → ℝ) ξ|) (brillouinMeasure.restrict S) := by
    have hae : (fun ξ ↦ ‖(fputExpMultOpLp β γ (-t) hpos g₀ : T → ℝ) ξ‖) =ᵐ[μB]
        fun ξ ↦ Real.exp (-t * fputCollisionFreq β γ ξ) * |(g₀ : T → ℝ) ξ| :=
      (fputExpMultOpLp_coeFn β γ (-t) hpos g₀).mono fun ξ hξ ↦ by
        dsimp only at hξ ⊢
        rw [Real.norm_eq_abs, hξ, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (((Lp.memLp (fputExpMultOpLp β γ (-t) hpos g₀)).integrable one_le_two).norm.congr
      hae).integrableOn
  have h2_int : Integrable (fun ξ ↦ ∫ s in (0 : ℝ)..t,
      Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ) (brillouinMeasure.restrict S) := by
    rw [show (fun ξ ↦ ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ) =
        fun ξ ↦ ∫ s in Ioc 0 t, Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ from
      funext fun ξ ↦ by rw [intervalIntegral.integral_of_le ht]]
    exact hprod_int.integral_prod_right.integrableOn
  rw [← hχ_inner (fputLinearizedSemigroupLp β γ hpos t g₀), hduh]
  calc |⟪χ, fputExpMultOpLp β γ (-t) hpos g₀⟫_ℝ + ∫ s in Ioc 0 t, innerSL ℝ χ (φ s)|
      ≤ |⟪χ, fputExpMultOpLp β γ (-t) hpos g₀⟫_ℝ| + |∫ s in Ioc 0 t, innerSL ℝ χ (φ s)| :=
        abs_add_le _ _
    _ ≤ (∫ ξ in S, Real.exp (-t * fputCollisionFreq β γ ξ) * |(g₀ : T → ℝ) ξ| ∂μB) +
          (∫ ξ in S, (∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) * fputCollisionFreq β γ ξ) * B s ξ) ∂μB) :=
        add_le_add hI0_le hI1_le
    _ = ∫ ξ in S, R ξ ∂μB := (integral_add h1_int h2_int).symm

end DuhamelFormula

/-! ### 3. $K_2$ Splitting Estimate and $L^\infty(\mathbb{T})$ Linearized Semigroup -/

section KernelSplitAndLinf

theorem fputLinearizedKLp_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    (fputLinearizedKLp β γ hpos u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fputLinearizedK β γ u := by
  have hdef : fputLinearizedKLp β γ hpos u =
      -fputLinearizedK1Lp β γ hpos u + (2 : ℝ) • fputLinearizedK2Lp β γ hpos u := by
    rw [fputLinearizedKLp_def]; rfl
  rw [hdef]
  filter_upwards [Lp.coeFn_add (-fputLinearizedK1Lp β γ hpos u)
      ((2 : ℝ) • fputLinearizedK2Lp β γ hpos u),
    Lp.coeFn_neg (fputLinearizedK1Lp β γ hpos u),
    Lp.coeFn_smul (2 : ℝ) (fputLinearizedK2Lp β γ hpos u),
    fputLinearizedK1Lp_coeFn β γ hpos u, fputLinearizedK2Lp_coeFn β γ hpos u]
    with ξ hadd hneg hsm hk1 hk2
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, fputLinearizedK_apply] at *
  rw [hadd, hneg, hsm, hk1, hk2]

private lemma setLIntegral_Ioo_rpow_neg_half {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Ioo 0 a, ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) ∂volume =
      ENNReal.ofReal (2 * Real.sqrt a) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h1 : ∫ x in (0 : ℝ)..a, x ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt a := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
      sub_zero, ← Real.sqrt_eq_rpow]; ring
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hint.1.mono_set Ioo_subset_Ioc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ Real.rpow_nonneg hx.1.le _),
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le, h1]

private lemma setLIntegral_Ioo_inv_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal x⁻¹ ∂volume = ENNReal.ofReal (Real.log (b / a)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_inv₀.mono fun x hx ↦ (ha.trans_le hx.1).ne'
  have hint : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo a b) volume :=
    hcont.intervalIntegrable.1.mono_set Ioo_subset_Ioc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ inv_nonneg.2 (ha.trans hx.1).le),
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]

private lemma lintegral_inv_sqrt_disp_le {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ξ₂ in {ξ₂ : T | fputDispersion ξ₂ ≤ r},
      ENNReal.ofReal (fputDispersion ξ₂ ^ (-(1 / 2 : ℝ))) ∂μB ≤
      ENNReal.ofReal (4 * Real.pi * Real.sqrt r) := by
  set S := {ξ₂ : T | fputDispersion ξ₂ ≤ r}
  have hS : MeasurableSet S := measurableSet_le measurable_fputDispersion measurable_const
  rw [← lintegral_indicator hS, lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  have hsplit : Ioo 0 (2 * Real.pi) ⊆ Ioo 0 Real.pi ∪ ({Real.pi} ∪ Ioo Real.pi (2 * Real.pi)) :=
    fun x hx ↦ by
      rcases lt_trichotomy x Real.pi with h1 | rfl | h2
      exacts [Or.inl ⟨hx.1, h1⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨h2, hx.2⟩)]
  have hhalf : ∫⁻ x in Ioo 0 Real.pi,
      S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ (-(1 / 2 : ℝ)))) (x : T) ∂volume ≤
      ENNReal.ofReal (2 * Real.pi * Real.sqrt r) := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · refine le_trans ((setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_).trans
        lintegral_zero).le bot_le
      have hpos_d : 0 < fputDispersion (x : T) := by
        rw [fputDispersion_coe_Ioo ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
      have hnot : (x : T) ∉ S := not_le.mpr hpos_d
      rw [indicator_of_notMem hnot]
    · set a := Real.pi * r
      have ha_pos : 0 < a := mul_pos Real.pi_pos hr_pos
      calc _ ≤ ∫⁻ x in Ioc 0 a, ENNReal.ofReal (Real.sqrt Real.pi) *
              ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) ∂volume := by
            rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ Ioo 0 Real.pi
            · rw [indicator_of_mem hx]
              by_cases hxS : (x : T) ∈ S
              · have hx2pi : x ∈ Ioo 0 (2 * Real.pi) :=
                  ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
                have hsin : Real.sin (x / 2) ≤ r := by
                  have h0 : fputDispersion (x : T) ≤ r := hxS
                  rwa [fputDispersion_coe_Ioo hx2pi] at h0
                have hlb : x / Real.pi ≤ Real.sin (x / 2) := by
                  have := Real.mul_le_sin (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
                  rwa [show 2 / Real.pi * (x / 2) = x / Real.pi by
                    field_simp [Real.pi_pos.ne']] at this
                have hx_le : x ≤ a := by
                  have := mul_le_mul_of_nonneg_left (hlb.trans hsin) Real.pi_pos.le
                  rwa [mul_div_cancel₀ _ Real.pi_pos.ne'] at this
                have hpow : Real.sin (x / 2) ^ (-(1 / 2 : ℝ)) ≤
                    Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ)) := by
                  have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hx.1 Real.pi_pos) hlb
                    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
                  rw [Real.div_rpow hx.1.le Real.pi_pos.le] at h1
                  rw [Real.sqrt_eq_rpow]
                  exact h1.trans_eq (by rw [Real.rpow_neg Real.pi_pos.le, div_inv_eq_mul, mul_comm])
                rw [indicator_of_mem hxS, indicator_of_mem (⟨hx.1, hx_le⟩ : x ∈ Ioc 0 a),
                  fputDispersion_coe_Ioo hx2pi, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
                exact ENNReal.ofReal_le_ofReal hpow
              · rw [indicator_of_notMem hxS]; exact zero_le
            · rw [indicator_of_notMem hx]; exact zero_le
        _ = ENNReal.ofReal (Real.sqrt Real.pi) *
              (∫⁻ x in Ioo 0 a, ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) ∂volume) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        _ = ENNReal.ofReal (2 * Real.pi * Real.sqrt r) := by
            rw [setLIntegral_Ioo_rpow_neg_half ha_pos, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
              Real.sqrt_mul Real.pi_pos.le r]
            congr 1
            calc Real.sqrt Real.pi * (2 * (Real.sqrt Real.pi * Real.sqrt r))
                = 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt r := by ring
              _ = 2 * Real.pi * Real.sqrt r := by rw [Real.mul_self_sqrt Real.pi_pos.le]
  have href : ∫⁻ x in Ioo Real.pi (2 * Real.pi),
      S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ (-(1 / 2 : ℝ)))) (x : T) ∂volume =
      ∫⁻ x in Ioo 0 Real.pi, S.indicator
        (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ (-(1 / 2 : ℝ)))) (x : T) ∂volume := by
    have hsub := setLIntegral_const_sub_Ioo (2 * Real.pi) 0 Real.pi
      (fun x ↦ S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ (-(1 / 2 : ℝ)))) (x : T))
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hsub; rw [← hsub]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [show ((2 * Real.pi - x : ℝ) : T) = -(x : T) by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]]
    dsimp only [S]; simp only [indicator_apply, Set.mem_ofPred_eq, fputDispersion_neg]
  have hright : ∫⁻ x in ({Real.pi} : Set ℝ) ∪ Ioo Real.pi (2 * Real.pi),
      S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ (-(1 / 2 : ℝ)))) (x : T) ∂volume ≤
      ENNReal.ofReal (2 * Real.pi * Real.sqrt r) :=
    (lintegral_union_le _ _ _).trans (by
      rw [Measure.restrict_singleton', lintegral_zero_measure, zero_add, href]; exact hhalf)
  refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ?_)
  refine (add_le_add hhalf hright).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private lemma lintegral_inv_disp_gt_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ ξ₂ in {ξ₂ : T | r < fputDispersion ξ₂}, ENNReal.ofReal (fputDispersion ξ₂)⁻¹ ∂μB ≤
      ENNReal.ofReal (2 * Real.pi * Real.log (2 / r)) := by
  set S := {ξ₂ : T | r < fputDispersion ξ₂}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_fputDispersion
  rw [← lintegral_indicator hS, lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  have hsplit : Ioo 0 (2 * Real.pi) ⊆ Ioo 0 Real.pi ∪ ({Real.pi} ∪ Ioo Real.pi (2 * Real.pi)) :=
    fun x hx ↦ by
      rcases lt_trichotomy x Real.pi with h1 | rfl | h2
      exacts [Or.inl ⟨hx.1, h1⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨h2, hx.2⟩)]
  have hlog_nn : 0 ≤ Real.log (2 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr0]; linarith)
  have hhalf : ∫⁻ x in Ioo 0 Real.pi, S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ)⁻¹)
      (x : T) ∂volume ≤ ENNReal.ofReal (Real.pi * Real.log (2 / r)) := by
    by_cases hpi : Real.pi ≤ 2 * r
    · refine le_trans ((setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_).trans
        lintegral_zero).le bot_le
      have hnot : (x : T) ∉ S := by
        change ¬(r < fputDispersion (x : T))
        rw [fputDispersion_coe_Ioo ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩, not_lt]
        exact (Real.sin_le (by linarith [hx.1])).trans (by linarith [hx.2])
      rw [indicator_of_notMem hnot]
    · push Not at hpi
      calc _ ≤ ∫⁻ x in Ioo (2 * r) Real.pi, ENNReal.ofReal Real.pi * ENNReal.ofReal x⁻¹
              ∂volume := by
            rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ Ioo 0 Real.pi
            · rw [indicator_of_mem hx]
              by_cases hxS : (x : T) ∈ S
              · have hx2pi : x ∈ Ioo 0 (2 * Real.pi) :=
                  ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
                have hsin_gt : r < Real.sin (x / 2) := by
                  have h0 : r < fputDispersion (x : T) := hxS
                  rwa [fputDispersion_coe_Ioo hx2pi] at h0
                have hx_gt : 2 * r < x :=
                  by linarith [Real.sin_le (by linarith [hx.1] : 0 ≤ x / 2)]
                rw [indicator_of_mem hxS,
                  indicator_of_mem (⟨hx_gt, hx.2⟩ : x ∈ Ioo (2 * r) Real.pi),
                  fputDispersion_coe_Ioo hx2pi, ← ENNReal.ofReal_mul Real.pi_pos.le]
                refine ENNReal.ofReal_le_ofReal ?_
                have hlb := Real.mul_le_sin (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
                rw [show (2 / Real.pi) * (x / 2) = x / Real.pi by
                  field_simp [Real.pi_pos.ne']] at hlb
                rw [inv_le_iff_one_le_mul₀ (hr0.trans hsin_gt)]
                calc (1 : ℝ) = (Real.pi * x⁻¹) * (x / Real.pi) := by
                      field_simp [Real.pi_pos.ne', hx.1.ne']
                  _ ≤ (Real.pi * x⁻¹) * Real.sin (x / 2) :=
                      mul_le_mul_of_nonneg_left hlb
                        (mul_nonneg Real.pi_pos.le (inv_nonneg.2 hx.1.le))
              · rw [indicator_of_notMem hxS]; exact zero_le
            · rw [indicator_of_notMem hx]; exact zero_le
        _ = ENNReal.ofReal Real.pi * ENNReal.ofReal (Real.log (Real.pi / (2 * r))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              setLIntegral_Ioo_inv_eq_log (mul_pos zero_lt_two hr0) hpi.le]
        _ ≤ ENNReal.ofReal (Real.pi * Real.log (2 / r)) := by
            rw [← ENNReal.ofReal_mul Real.pi_pos.le]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (Real.log_le_log (div_pos Real.pi_pos (mul_pos zero_lt_two hr0)) ?_)
              Real.pi_pos.le)
            rw [div_le_div_iff₀ (mul_pos zero_lt_two hr0) hr0]; nlinarith [Real.pi_lt_four]
  have href : ∫⁻ x in Ioo Real.pi (2 * Real.pi),
      S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ)⁻¹) (x : T) ∂volume =
      ∫⁻ x in Ioo 0 Real.pi,
        S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ)⁻¹) (x : T) ∂volume := by
    have hsub := setLIntegral_const_sub_Ioo (2 * Real.pi) 0 Real.pi
      (fun x ↦ S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ)⁻¹) (x : T))
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hsub; rw [← hsub]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [show ((2 * Real.pi - x : ℝ) : T) = -(x : T) by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]]
    dsimp only [S]; simp only [indicator_apply, Set.mem_ofPred_eq, fputDispersion_neg]
  have hright : ∫⁻ x in ({Real.pi} : Set ℝ) ∪ Ioo Real.pi (2 * Real.pi),
      S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ)⁻¹) (x : T) ∂volume ≤
      ENNReal.ofReal (Real.pi * Real.log (2 / r)) :=
    (lintegral_union_le _ _ _).trans (by
      rw [Measure.restrict_singleton', lintegral_zero_measure, zero_add, href]; exact hhalf)
  refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ?_)
  refine (add_le_add hhalf hright).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg Real.pi_pos.le hlog_nn) (mul_nonneg Real.pi_pos.le hlog_nn)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private lemma lintegral_enorm_sq_Lp_duh (u : Lp ℝ 2 μB) :
    (∫⁻ ξ, ‖(u : T → ℝ) ξ‖ₑ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖u‖ := by
  have h1 := eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (Lp.aestronglyMeasurable u)
  rw [ofReal_norm, Lp.eNorm_def, h1, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]

/-- Cutoff $L^\infty + L^2(\mathbb{T})$ splitting bound for `fputLinearizedK2` without any loss on
the $\omega(\xi_0)^{3/2}$ prefactor. -/
theorem exists_fputLinearizedK2_split_bound {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Lp ℝ 2 brillouinMeasure) {M r : ℝ},
      0 ≤ M → (∀ᵐ ξ ∂brillouinMeasure, |(u : AddCircle (2 * Real.pi) → ℝ) ξ| ≤ M) →
      r ∈ Ioc (0 : ℝ) 1 → ∀ ξ₀ : AddCircle (2 * Real.pi),
        |fputLinearizedK2 β γ u ξ₀| ≤
          C * fputDispersion ξ₀ ^ (3 / 2 : ℝ) *
            (Real.sqrt r * M + Real.sqrt (1 + Real.log (2 / r)) * ‖u‖) := by
  obtain ⟨_, Cf, hcf, hle, hb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf : 0 < Cf := hcf.trans_le hle
  refine ⟨8 * Real.pi * Cf ^ 2, by positivity, fun u M r hM hae_M hr ξ₀ ↦ ?_⟩
  by_cases h₀ : ξ₀ = 0
  · subst h₀
    have hk0 : (fun ξ₂ ↦ fputK2Kernel β γ 0 ξ₂ * (u : T → ℝ) ξ₂) = 0 := by
      ext ξ₂; simp [fputK2Kernel_def]
    rw [fputLinearizedK2_def, hk0, Pi.zero_def, integral_zero, abs_zero, fputDispersion_zero,
      Real.zero_rpow (by norm_num)]; positivity
  · set ω₀ := fputDispersion ξ₀
    have hω₀ : 0 < ω₀ := (fputDispersion_pos_iff ξ₀).2 h₀
    have hlog_nn : 0 ≤ Real.log (2 / r) :=
      Real.log_nonneg (by rw [le_div_iff₀ hr.1]; linarith [hr.2])
    set S₁ := {ξ₂ : T | fputDispersion ξ₂ ≤ r}
    set S₂ := {ξ₂ : T | r < fputDispersion ξ₂}
    have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fputDispersion measurable_const
    have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_const measurable_fputDispersion
    have hpt : ∀ ξ₂ : T, fputK2Kernel β γ ξ₀ ξ₂ ≤
        2 * Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) * fputDispersion ξ₂ ^ (-(1 / 2 : ℝ)) := fun ξ₂ ↦ by
      by_cases h₂ : ξ₂ = 0
      · subst h₂; rw [fputK2Kernel_def]; dsimp only; rw [fputDispersion_zero]
        simp only [mul_zero, zero_mul, zero_div]; positivity
      · have hω₂ : 0 < fputDispersion ξ₂ := (fputDispersion_pos_iff ξ₂).2 h₂
        have hw : fputResonantWeight ξ₀ ξ₂ ≤
            2 * ω₀ ^ (3 / 2 : ℝ) * fputDispersion ξ₂ ^ (-(1 / 2 : ℝ)) := by
          rw [fputResonantWeight_def]
          have hnum : ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
              fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ 4 * ω₀ ^ 2 := by
            have := mul_le_mul_of_nonneg_left (fputDispersion_triple_le ξ₀ ξ₂) hω₀.le
            linarith [show ω₀ * (fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
              fputDispersion (fputFourthFreq ξ₀ ξ₂)) = ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
              fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂) by ring]
          refine (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans
            ((div_le_div_of_nonneg_left (by positivity) (by positivity)
              (two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂)).trans_eq ?_)
          rw [Real.sqrt_mul hω₀.le, Real.sqrt_eq_rpow ω₀, Real.sqrt_eq_rpow (fputDispersion ξ₂),
            Real.rpow_neg hω₂.le]
          have hpow : ω₀ ^ (2 : ℝ) = ω₀ ^ (3 / 2 : ℝ) * ω₀ ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hω₀]; norm_num
          rw [show (ω₀ ^ 2 : ℝ) = ω₀ ^ (2 : ℝ) by norm_cast, hpow]
          have hne1 : ω₀ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hω₀ _).ne'
          have hne2 : fputDispersion ξ₂ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hω₂ _).ne'
          field_simp [hne1, hne2]; ring
        rw [fputK2Kernel_def]; dsimp only; rw [← fputResonantWeight_def]
        have hf1 := hb (fputResonantMap ξ₀ ξ₂); have hf3 := hb (fputFourthFreq ξ₀ ξ₂)
        have hprod : rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
            rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂) ≤ Cf ^ 2 :=
          (mul_le_mul hf1.2 hf3.2 (hcf.trans_le hf3.1).le hCf.le).trans_eq (sq Cf).symm
        calc fputResonantWeight ξ₀ ξ₂ *
              (rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
                rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂))
            ≤ (2 * ω₀ ^ (3 / 2 : ℝ) * fputDispersion ξ₂ ^ (-(1 / 2 : ℝ))) * Cf ^ 2 :=
              mul_le_mul hw hprod (mul_nonneg (hcf.trans_le hf1.1).le (hcf.trans_le hf3.1).le)
                (by positivity)
          _ = 2 * Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) * fputDispersion ξ₂ ^ (-(1 / 2 : ℝ)) := by ring
    have hI₁ : ∫⁻ ξ₂ in S₁, ‖fputK2Kernel β γ ξ₀ ξ₂ * (u : T → ℝ) ξ₂‖ₑ ∂μB ≤
        ENNReal.ofReal (8 * Real.pi * Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) * (Real.sqrt r * M)) := by
      have hae : ∀ᵐ ξ₂ ∂(brillouinMeasure.restrict S₁),
          ‖fputK2Kernel β γ ξ₀ ξ₂ * (u : T → ℝ) ξ₂‖ₑ ≤
          ENNReal.ofReal (2 * Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) * M) *
            ENNReal.ofReal (fputDispersion ξ₂ ^ (-(1 / 2 : ℝ))) := by
        filter_upwards [ae_restrict_of_ae hae_M] with ξ₂ hξ₂
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (fputK2Kernel_nonneg hpos ξ₀ ξ₂),
          ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hM)]
        exact ENNReal.ofReal_le_ofReal
          ((mul_le_mul (hpt ξ₂) hξ₂ (abs_nonneg _)
            (mul_nonneg (by positivity)
              (Real.rpow_nonneg (fputDispersion_nonneg _) _))).trans_eq (by ring))
      refine (lintegral_mono_ae hae).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_of_nonneg_left (lintegral_inv_sqrt_disp_le hr.1.le) zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hM)]; congr 1; ring
    have hI₂ : ∫⁻ ξ₂ in S₂, ‖fputK2Kernel β γ ξ₀ ξ₂ * (u : T → ℝ) ξ₂‖ₑ ∂μB ≤
        ENNReal.ofReal (8 * Real.pi * Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) *
          (Real.sqrt (1 + Real.log (2 / r)) * ‖u‖)) := by
      have hae : ∀ᵐ ξ₂ ∂(brillouinMeasure.restrict S₂),
          ‖fputK2Kernel β γ ξ₀ ξ₂ * (u : T → ℝ) ξ₂‖ₑ ≤
          ENNReal.ofReal (2 * Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ)) *
            (ENNReal.ofReal (fputDispersion ξ₂ ^ (-(1 / 2 : ℝ))) * ‖(u : T → ℝ) ξ₂‖ₑ) :=
        ae_of_all _ fun ξ₂ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            abs_mul, abs_of_nonneg (fputK2Kernel_nonneg hpos ξ₀ ξ₂),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (fputDispersion_nonneg _) _),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            ((mul_le_mul_of_nonneg_right (hpt ξ₂) (abs_nonneg _)).trans_eq (by ring))
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (brillouinMeasure.restrict S₂)
        (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
        (ENNReal.measurable_ofReal.comp
          (measurable_fputDispersion.pow_const (-(1 / 2 : ℝ)))).aemeasurable
        (Lp.aestronglyMeasurable u).restrict.eNorm
      have hw_sq : (∫⁻ ξ₂ in S₂,
            ENNReal.ofReal (fputDispersion ξ₂ ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Real.sqrt (2 * Real.pi) * Real.sqrt (1 + Real.log (2 / r))) := by
        rw [setLIntegral_congr_fun hS₂ fun ξ₂ hξ₂ ↦ by
          have hω₂ : 0 < fputDispersion ξ₂ := hr.1.trans hξ₂
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hω₂.le _) (by norm_num),
            ← Real.rpow_mul hω₂.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]]
        refine (ENNReal.rpow_le_rpow (lintegral_inv_disp_gt_le hr.1 hr.2) (by norm_num)).trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _))
      have hu_le : (∫⁻ ξ₂ in S₂, ‖(u : T → ℝ) ξ₂‖ₑ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal ‖u‖ :=
        (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral S₂ _) (by norm_num)).trans_eq
          (lintegral_enorm_sq_Lp_duh u)
      refine (lintegral_mono_ae hae).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_of_nonneg_left (hholder.trans (mul_le_mul' hw_sq hu_le)) zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrt_le : Real.sqrt (2 * Real.pi) ≤ 4 * Real.pi :=
        (Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])).trans_eq
          (Real.sqrt_sq (by positivity))
      have hnn : 0 ≤ Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) * (Real.sqrt (1 + Real.log (2 / r)) * ‖u‖) := by
        positivity
      calc 2 * Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) *
            (Real.sqrt (2 * Real.pi) * Real.sqrt (1 + Real.log (2 / r)) * ‖u‖)
          = (2 * Real.sqrt (2 * Real.pi)) *
              (Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) * (Real.sqrt (1 + Real.log (2 / r)) * ‖u‖)) := by ring
        _ ≤ (8 * Real.pi) *
              (Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) * (Real.sqrt (1 + Real.log (2 / r)) * ‖u‖)) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
        _ = _ := by ring
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.eNorm_eq_ofReal_abs,
      fputLinearizedK2_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hcomp : S₂ = S₁ᶜ := by ext ξ; simp [S₁, S₂, not_le]
    rw [← lintegral_add_compl _ hS₁, ← hcomp]
    refine (add_le_add hI₁ hI₂).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Combined cutoff $L^\infty + L^2(\mathbb{T})$ splitting bound for the integral part
$K = -K_1 + 2K_2$ of the linearized FPUT operator. -/
theorem exists_fputLinearizedK_split_bound {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Lp ℝ 2 brillouinMeasure) {M r : ℝ},
      0 ≤ M → (∀ᵐ ξ ∂brillouinMeasure, |(u : AddCircle (2 * Real.pi) → ℝ) ξ| ≤ M) →
      r ∈ Ioc (0 : ℝ) 1 → ∀ ξ₀ : AddCircle (2 * Real.pi),
        |fputLinearizedK β γ u ξ₀| ≤
          C * fputDispersion ξ₀ ^ (3 / 2 : ℝ) *
            (Real.sqrt r * M + Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log r|) * ‖u‖) := by
  obtain ⟨C₁, hC₁, hK1⟩ := exists_fputLinearizedK1_split_bound hpos
  obtain ⟨C₂, hC₂, hK2⟩ := exists_fputLinearizedK2_split_bound hpos
  refine ⟨C₁ + 2 * C₂, by positivity, fun u M r hM hae_M hr ξ₀ ↦ ?_⟩
  have hlog_le : 1 + Real.log (2 / r) ≤ 1 + Real.log (4 * Real.pi) + |Real.log r| := by
    rw [Real.log_div (by norm_num) hr.1.ne', sub_eq_add_neg]
    have h2 : Real.log 2 ≤ Real.log (4 * Real.pi) :=
      Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])
    linarith [neg_le_abs (Real.log r)]
  have hrt_le : Real.sqrt (1 + Real.log (2 / r)) ≤
      Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log r|) := Real.sqrt_le_sqrt hlog_le
  have h1 := (hK1 u hM hae_M hr ξ₀).2
  have h2 := hK2 u hM hae_M hr ξ₀
  have htri : |fputLinearizedK β γ u ξ₀| ≤
      |fputLinearizedK1 β γ u ξ₀| + 2 * |fputLinearizedK2 β γ u ξ₀| := by
    rw [fputLinearizedK_apply]
    have ha := abs_add_le (-fputLinearizedK1 β γ u ξ₀) (2 * fputLinearizedK2 β γ u ξ₀)
    rw [abs_neg, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at ha
    exact ha
  have hω_nn : 0 ≤ fputDispersion ξ₀ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (fputDispersion_nonneg _) _
  have hterm2 : 2 * |fputLinearizedK2 β γ u ξ₀| ≤
      2 * C₂ * fputDispersion ξ₀ ^ (3 / 2 : ℝ) *
        (Real.sqrt r * M + Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log r|) * ‖u‖) := by
    calc 2 * |fputLinearizedK2 β γ u ξ₀|
        ≤ 2 * (C₂ * fputDispersion ξ₀ ^ (3 / 2 : ℝ) *
            (Real.sqrt r * M + Real.sqrt (1 + Real.log (2 / r)) * ‖u‖)) := by linarith
      _ ≤ 2 * (C₂ * fputDispersion ξ₀ ^ (3 / 2 : ℝ) *
            (Real.sqrt r * M + Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log r|) * ‖u‖)) := by
          gcongr
      _ = _ := by ring
  linarith

private lemma exists_fputLinearizedOpLp_Linf_bound {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Lp ℝ ⊤ μB,
      ∀ᵐ ξ ∂μB, |(fputLinearizedOpLp β γ hpos (lpTopToTwo u) : T → ℝ) ξ| ≤ C * ‖u‖ := by
  obtain ⟨Ca, hCa, ha_le⟩ := exists_bound_fputCollisionFreq hpos
  obtain ⟨CK, hCK, hK⟩ := exists_fputLinearizedK_split_bound hpos
  set C_log := Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log 1|)
  refine ⟨Ca + CK * (1 + C_log * Real.sqrt (2 * Real.pi)), by positivity, fun u ↦ ?_⟩
  have hL : (fputLinearizedOpLp β γ hpos (lpTopToTwo u) : T → ℝ) =ᵐ[μB]
      fun ξ ↦ -(fputCollisionFreq β γ ξ * (u : T → ℝ) ξ) +
        fputLinearizedK β γ (lpTopToTwo u) ξ := by
    have hdef : fputLinearizedOpLp β γ hpos (lpTopToTwo u) =
        -fputLinearizedMultOpLp β γ hpos (lpTopToTwo u) +
          fputLinearizedKLp β γ hpos (lpTopToTwo u) := by
      rw [fputLinearizedOpLp_def]; rfl
    rw [hdef]
    filter_upwards [Lp.coeFn_add (-fputLinearizedMultOpLp β γ hpos (lpTopToTwo u))
        (fputLinearizedKLp β γ hpos (lpTopToTwo u)),
      Lp.coeFn_neg (fputLinearizedMultOpLp β γ hpos (lpTopToTwo u)),
      fputLinearizedMultOpLp_coeFn β γ hpos (lpTopToTwo u),
      fputLinearizedKLp_coeFn β γ hpos (lpTopToTwo u),
      lpTopToTwo_coeFn u] with ξ hadd hneg hmult hk hu2
    simp only [Pi.add_apply, Pi.neg_apply, fputLinearizedMultOp_apply] at hadd hneg hmult
    rw [hadd, hneg, hmult, hk, hu2]
  have hae_u : ∀ᵐ ξ ∂μB, |(lpTopToTwo u : T → ℝ) ξ| ≤ ‖u‖ := by
    filter_upwards [lpTopToTwo_coeFn u, ae_abs_le_norm_lpTop u] with ξ h1 h2; rwa [h1]
  filter_upwards [hL, ae_abs_le_norm_lpTop u] with ξ hLξ huξ
  rw [hLξ]
  have hKξ := hK (lpTopToTwo u) (norm_nonneg u) hae_u ⟨zero_lt_one, le_rfl⟩ ξ
  have hω_le : fputDispersion ξ ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (fputDispersion_nonneg ξ) (fputDispersion_le_one ξ) (by norm_num)
  have hK_le : |fputLinearizedK β γ (lpTopToTwo u) ξ| ≤
      CK * (1 + C_log * Real.sqrt (2 * Real.pi)) * ‖u‖ := by
    have h1 : Real.sqrt 1 * ‖u‖ + C_log * ‖lpTopToTwo u‖ ≤
        (1 + C_log * Real.sqrt (2 * Real.pi)) * ‖u‖ := by
      rw [Real.sqrt_one, one_mul]
      nlinarith [norm_lpTopToTwo_le u,
        Real.sqrt_nonneg (1 + Real.log (4 * Real.pi) + |Real.log 1|)]
    calc |fputLinearizedK β γ (lpTopToTwo u) ξ|
        ≤ CK * fputDispersion ξ ^ (3 / 2 : ℝ) * (Real.sqrt 1 * ‖u‖ + C_log * ‖lpTopToTwo u‖) := hKξ
      _ ≤ CK * 1 * ((1 + C_log * Real.sqrt (2 * Real.pi)) * ‖u‖) := by gcongr
      _ = _ := by ring
  have hmult_le : |-(fputCollisionFreq β γ ξ * (u : T → ℝ) ξ)| ≤ Ca * ‖u‖ := by
    rw [abs_neg, abs_mul, abs_of_nonneg (fputCollisionFreq_nonneg hpos ξ)]
    exact mul_le_mul (ha_le ξ) huξ (abs_nonneg _) hCa.le
  calc |-(fputCollisionFreq β γ ξ * (u : T → ℝ) ξ) + fputLinearizedK β γ (lpTopToTwo u) ξ|
      ≤ |-(fputCollisionFreq β γ ξ * (u : T → ℝ) ξ)| + |fputLinearizedK β γ (lpTopToTwo u) ξ| :=
        abs_add_le _ _
    _ ≤ Ca * ‖u‖ + CK * (1 + C_log * Real.sqrt (2 * Real.pi)) * ‖u‖ := add_le_add hmult_le hK_le
    _ = _ := by ring

private lemma memLp_top_fputLinearizedOpLp {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ ⊤ μB) : MemLp (fputLinearizedOpLp β γ hpos (lpTopToTwo u) : T → ℝ) ⊤ μB := by
  obtain ⟨C, hCpos, hC⟩ := exists_fputLinearizedOpLp_Linf_bound hpos
  exact (memLp_top_of_ae_abs_le (Lp.aestronglyMeasurable _) (mul_nonneg hCpos.le (norm_nonneg u))
    (hC u)).1

/-- Boundedness of the linearized FPUT operator $L$ as a continuous linear operator on
$L^\infty(\mathbb{T})$. -/
def fputLinearizedOpLinf (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ ⊤ brillouinMeasure →L[ℝ] Lp ℝ ⊤ brillouinMeasure := by
  let C : ℝ := Classical.choose (exists_fputLinearizedOpLp_Linf_bound hpos)
  have hC := Classical.choose_spec (exists_fputLinearizedOpLp_Linf_bound hpos)
  let lin : Lp ℝ ⊤ μB →ₗ[ℝ] Lp ℝ ⊤ μB :=
    { toFun := fun u ↦ (memLp_top_fputLinearizedOpLp hpos u).toLp _
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_top_fputLinearizedOpLp hpos (u + v)),
          Lp.coeFn_add ((memLp_top_fputLinearizedOpLp hpos u).toLp _)
            ((memLp_top_fputLinearizedOpLp hpos v).toLp _),
          MemLp.coeFn_toLp (memLp_top_fputLinearizedOpLp hpos u),
          MemLp.coeFn_toLp (memLp_top_fputLinearizedOpLp hpos v),
          show (fputLinearizedOpLp β γ hpos (lpTopToTwo (u + v)) : T → ℝ) =ᵐ[μB]
            (fputLinearizedOpLp β γ hpos (lpTopToTwo u) : T → ℝ) +
              (fputLinearizedOpLp β γ hpos (lpTopToTwo v) : T → ℝ) by
            rw [map_add, map_add]; exact Lp.coeFn_add _ _] with ξ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢; linarith
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_top_fputLinearizedOpLp hpos (c • u)),
          Lp.coeFn_smul c ((memLp_top_fputLinearizedOpLp hpos u).toLp _),
          MemLp.coeFn_toLp (memLp_top_fputLinearizedOpLp hpos u),
          show (fputLinearizedOpLp β γ hpos (lpTopToTwo (c • u)) : T → ℝ) =ᵐ[μB]
            c • (fputLinearizedOpLp β γ hpos (lpTopToTwo u) : T → ℝ) by
            rw [map_smul, map_smul]; exact Lp.coeFn_smul _ _] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4] }
  exact lin.mkContinuous C fun u ↦ by
    change (eLpNorm ((memLp_top_fputLinearizedOpLp hpos u).toLp _ : T → ℝ) ⊤ μB).toReal ≤ C * ‖u‖
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_top_fputLinearizedOpLp hpos u))]
    exact (memLp_top_of_ae_abs_le (Lp.aestronglyMeasurable _)
      (mul_nonneg hC.1.le (norm_nonneg u)) (hC.2 u)).2

theorem fputLinearizedOpLinf_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ ⊤ brillouinMeasure) :
    (fputLinearizedOpLinf β γ hpos u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      (fputLinearizedOpLp β γ hpos (lpTopToTwo u) : AddCircle (2 * Real.pi) → ℝ) :=
  MemLp.coeFn_toLp (memLp_top_fputLinearizedOpLp hpos u)

theorem lpTopToTwo_fputLinearizedOpLinf (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ ⊤ brillouinMeasure) :
    lpTopToTwo (fputLinearizedOpLinf β γ hpos u) =
      fputLinearizedOpLp β γ hpos (lpTopToTwo u) := by
  rw [Lp.ext_iff]
  filter_upwards [lpTopToTwo_coeFn (fputLinearizedOpLinf β γ hpos u),
    fputLinearizedOpLinf_coeFn β γ hpos u] with ξ h1 h2
  exact h1.trans h2

/-- Linearized FPUT semigroup $e^{tL}$ on $L^\infty(\mathbb{T})$. -/
def fputLinearizedSemigroupLinf (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (t : ℝ) :
    Lp ℝ ⊤ brillouinMeasure →L[ℝ] Lp ℝ ⊤ brillouinMeasure :=
  NormedSpace.exp (t • fputLinearizedOpLinf β γ hpos)

theorem fputLinearizedSemigroupLinf_def (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (t : ℝ) :
    fputLinearizedSemigroupLinf β γ hpos t =
      NormedSpace.exp (t • fputLinearizedOpLinf β γ hpos) := by rfl

theorem fputLinearizedSemigroupLinf_zero (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    fputLinearizedSemigroupLinf β γ hpos 0 = 1 := by
  rw [fputLinearizedSemigroupLinf_def, zero_smul, NormedSpace.exp_zero]

theorem lpTopToTwo_fputLinearizedSemigroupLinf (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (t : ℝ) (u : Lp ℝ ⊤ brillouinMeasure) :
    lpTopToTwo (fputLinearizedSemigroupLinf β γ hpos t u) =
      fputLinearizedSemigroupLp β γ hpos t (lpTopToTwo u) := by
  set φ : ℝ → Lp ℝ 2 μB := fun s ↦
    fputLinearizedSemigroupLp β γ hpos (t - s)
      (lpTopToTwo (fputLinearizedSemigroupLinf β γ hpos s u))
  have hLinf_d : ∀ s, HasDerivAt (fun r ↦ fputLinearizedSemigroupLinf β γ hpos r u)
      (fputLinearizedOpLinf β γ hpos (fputLinearizedSemigroupLinf β γ hpos s u)) s := fun s ↦ by
    have hd := hasDerivAt_exp_smul_const' (fputLinearizedOpLinf β γ hpos) s
    exact (HasDerivAt.clm_apply hd (hasDerivAt_const s u)).congr_deriv (by
      simp [fputLinearizedSemigroupLinf_def])
  have h1 : ∀ s, HasDerivAt
      (fun r ↦ lpTopToTwo (fputLinearizedSemigroupLinf β γ hpos r u))
      (fputLinearizedOpLp β γ hpos
        (lpTopToTwo (fputLinearizedSemigroupLinf β γ hpos s u))) s := fun s ↦ by
    exact (HasDerivAt.clm_apply (hasDerivAt_const s lpTopToTwo) (hLinf_d s)).congr_deriv (by
      simp [lpTopToTwo_fputLinearizedOpLinf])
  have h2 : ∀ s, HasDerivAt (fun r ↦ fputLinearizedSemigroupLp β γ hpos (t - r))
      (-(fputLinearizedOpLp β γ hpos * fputLinearizedSemigroupLp β γ hpos (t - s))) s := fun s ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hd := (hasDerivAt_fputLinearizedSemigroupLp β γ hpos (t - s)).scomp s hsub
    simpa [Function.comp_def] using hd
  have hφ : ∀ s, HasDerivAt φ 0 s := fun s ↦ by
    refine ((HasDerivAt.clm_apply (h2 s) (h1 s)).congr_deriv ?_)
    have hc : Commute (fputLinearizedOpLp β γ hpos)
        (fputLinearizedSemigroupLp β γ hpos (t - s)) := by
      let _ : NormedAlgebra ℚ (Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μB) := .restrictScalars ℚ ℝ _
      rw [fputLinearizedSemigroupLp_def]
      exact ((Commute.refl (fputLinearizedOpLp β γ hpos)).smul_right (t - s)).exp_right
    have heq : (fputLinearizedSemigroupLp β γ hpos (t - s))
        (fputLinearizedOpLp β γ hpos (lpTopToTwo (fputLinearizedSemigroupLinf β γ hpos s u))) =
        (fputLinearizedOpLp β γ hpos * fputLinearizedSemigroupLp β γ hpos (t - s))
          (lpTopToTwo (fputLinearizedSemigroupLinf β γ hpos s u)) := by
      change (fputLinearizedSemigroupLp β γ hpos (t - s) * fputLinearizedOpLp β γ hpos) _ = _
      rw [hc.eq]
    simp only [neg_apply, heq, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt)
    (fun s ↦ (hφ s).deriv) t 0
  simpa [φ, fputLinearizedSemigroupLp_zero, fputLinearizedSemigroupLinf_zero] using hconst

theorem continuous_fputLinearizedSemigroupLinf_apply (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (u : Lp ℝ ⊤ brillouinMeasure) :
    Continuous (fun t : ℝ ↦ fputLinearizedSemigroupLinf β γ hpos t u) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  exact (HasDerivAt.clm_apply (hasDerivAt_exp_smul_const' (fputLinearizedOpLinf β γ hpos) t)
    (hasDerivAt_const t u)).continuousAt

private lemma sqrt_one_add_log_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 10 ≤ x →
      Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log ((4 * x)⁻¹ ^ 2)|) ≤ C * x ^ δ := by
  set A := 1 + Real.log (4 * Real.pi) + 2 * Real.log 4
  have hA : 0 ≤ A := by
    have h1 : 0 ≤ Real.log (4 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  set B := A + 1 / δ
  refine ⟨Real.sqrt B + 1, by positivity, fun x hx ↦ ?_⟩
  have hxpos : 0 < x := by linarith
  have hlog_eq : |Real.log ((4 * x)⁻¹ ^ 2)| = 2 * Real.log 4 + 2 * Real.log x := by
    rw [Real.log_pow, Real.log_inv, mul_neg, abs_neg,
      abs_of_nonneg (by positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * x)]),
      Real.log_mul (by norm_num) hxpos.ne']; ring
  have hlog_x : 2 * Real.log x ≤ (1 / δ) * x ^ (2 * δ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (2 * δ))
    rw [Real.log_rpow hxpos] at h1
    have h3 := mul_le_mul_of_nonneg_left (by linarith : 2 * δ * Real.log x ≤ x ^ (2 * δ))
      (inv_nonneg.2 hδ.le)
    rwa [show δ⁻¹ * (2 * δ * Real.log x) = 2 * Real.log x by field_simp [hδ.ne'], ← one_div] at h3
  have h1_le : (1 : ℝ) ≤ x ^ (2 * δ) := Real.one_le_rpow (by linarith) (by positivity)
  have hsum : 1 + Real.log (4 * Real.pi) + |Real.log ((4 * x)⁻¹ ^ 2)| ≤ B * x ^ (2 * δ) := by
    rw [hlog_eq]
    calc 1 + Real.log (4 * Real.pi) + (2 * Real.log 4 + 2 * Real.log x)
        = A + 2 * Real.log x := by dsimp [A]; ring
      _ ≤ A * x ^ (2 * δ) + (1 / δ) * x ^ (2 * δ) := add_le_add (by nlinarith) hlog_x
      _ = B * x ^ (2 * δ) := by dsimp [B]; ring
  calc Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log ((4 * x)⁻¹ ^ 2)|)
      ≤ Real.sqrt (B * x ^ (2 * δ)) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt B * x ^ δ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x ^ (2 * δ)),
          ← Real.rpow_mul hxpos.le, show 2 * δ * (1 / 2 : ℝ) = δ by ring]
    _ ≤ (Real.sqrt B + 1) * x ^ δ := by gcongr; linarith

/-- **Lemma 8.9** (`\label{lem:weakLinfty}`, `arXiv:2606.01358v1`, Section 8.4, lines 3057–3062):
weak $L^\infty(\mathbb{T})$ growth bound for the linearized FPUT semigroup,
$\|e^{tL} g_0\|_{L^\infty} \le C_\delta \langle t \rangle^{1+\delta} \|g_0\|_{L^\infty}$ for all
$t \ge 0$ and every $\delta > 0$. -/
theorem fputLinearizedSemigroup_weak_Linfty_bound {β γ δ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : Lp ℝ ⊤ brillouinMeasure) {t : ℝ}, 0 ≤ t →
      ‖fputLinearizedSemigroupLinf β γ hpos t g₀‖ ≤ C * timeBracket t ^ (1 + δ) * ‖g₀‖ := by
  obtain ⟨CK, hCK, hK⟩ := exists_fputLinearizedK_split_bound hpos
  obtain ⟨Clog, hClog, hlog_bd⟩ := sqrt_one_add_log_le_rpow hδ
  have hlogK_nn : 0 ≤ Real.log (max 1 CK) := Real.log_nonneg (le_max_left 1 CK)
  set r_of : ℝ → ℝ := fun t_end ↦ (4 * max 1 CK * timeBracket t_end)⁻¹ ^ 2
  have hlog_r : ∀ t_end : ℝ, 0 ≤ t_end →
      Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log (r_of t_end)|) ≤
        (Clog + Real.sqrt (2 * Real.log (max 1 CK))) * timeBracket t_end ^ δ := fun t_end _ ↦ by
    have hK1 : 1 ≤ max 1 CK := le_max_left 1 CK
    have htb : 10 ≤ timeBracket t_end := ten_le_timeBracket t_end
    have hprod_ge : 1 ≤ 4 * max 1 CK * timeBracket t_end := by nlinarith
    have h4tb_ge : 1 ≤ 4 * timeBracket t_end := by linarith
    have hrew : |Real.log (r_of t_end)| =
        |Real.log ((4 * timeBracket t_end)⁻¹ ^ 2)| + 2 * Real.log (max 1 CK) := by
      dsimp only [r_of]
      rw [Real.log_pow, Real.log_inv, mul_neg, abs_neg,
        abs_of_nonneg (by positivity [Real.log_nonneg hprod_ge]),
        Real.log_pow, Real.log_inv, mul_neg, abs_neg,
        abs_of_nonneg (by positivity [Real.log_nonneg h4tb_ge]),
        show 4 * max 1 CK * timeBracket t_end = (4 * timeBracket t_end) * max 1 CK by ring,
        Real.log_mul (by positivity) (by linarith : (max 1 CK : ℝ) ≠ 0)]; ring
    have hsub : Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log (r_of t_end)|) ≤
        Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log ((4 * timeBracket t_end)⁻¹ ^ 2)|) +
          Real.sqrt (2 * Real.log (max 1 CK)) := by
      rw [hrew]
      set X := 1 + Real.log (4 * Real.pi) + |Real.log ((4 * timeBracket t_end)⁻¹ ^ 2)|
      set Y := 2 * Real.log (max 1 CK)
      have hX : 0 ≤ X := by
        have := Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ 4 * Real.pi)
        have := abs_nonneg (Real.log ((4 * timeBracket t_end)⁻¹ ^ 2)); linarith
      rw [show 1 + Real.log (4 * Real.pi) +
          (|Real.log ((4 * timeBracket t_end)⁻¹ ^ 2)| + 2 * Real.log (max 1 CK)) = X + Y by ring]
      nlinarith [Real.sqrt_nonneg (X + Y), Real.sqrt_nonneg X, Real.sqrt_nonneg Y,
        Real.sq_sqrt (add_nonneg hX (by positivity : 0 ≤ Y)), Real.sq_sqrt hX,
        Real.sq_sqrt (by positivity : 0 ≤ Y)]
    have h1_le : (1 : ℝ) ≤ timeBracket t_end ^ δ := Real.one_le_rpow (by linarith) hδ.le
    calc Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log (r_of t_end)|)
        ≤ Clog * timeBracket t_end ^ δ + Real.sqrt (2 * Real.log (max 1 CK)) * 1 := by
          linarith [hlog_bd (timeBracket t_end) htb]
      _ ≤ Clog * timeBracket t_end ^ δ +
            Real.sqrt (2 * Real.log (max 1 CK)) * timeBracket t_end ^ δ := by gcongr
      _ = _ := by ring
  set C_final := 2 * (1 + CK * Real.sqrt (2 * Real.pi) *
    (Clog + Real.sqrt (2 * Real.log (max 1 CK))))
  refine ⟨C_final, by positivity, fun g₀ t_end ht_end ↦ ?_⟩
  have hcont : Continuous (fun s : ℝ ↦ ‖fputLinearizedSemigroupLinf β γ hpos s g₀‖) :=
    (continuous_fputLinearizedSemigroupLinf_apply β γ hpos g₀).norm
  obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht_end⟩ hcont.continuousOn
  set S := ‖fputLinearizedSemigroupLinf β γ hpos t_max g₀‖
  have hS_nn : 0 ≤ S := norm_nonneg _
  have hr_mem : r_of t_end ∈ Ioc (0 : ℝ) 1 := by
    have hK1 : 1 ≤ max 1 CK := le_max_left 1 CK
    have hgt1 : 1 ≤ 4 * max 1 CK * timeBracket t_end := by nlinarith [ten_le_timeBracket t_end]
    have hinv : (4 * max 1 CK * timeBracket t_end)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt1
    exact ⟨by positivity, by nlinarith [inv_nonneg.2 (by positivity :
      0 ≤ 4 * max 1 CK * timeBracket t_end)]⟩
  have htb_pos : 0 < timeBracket t_end := timeBracket_pos t_end
  have hrt_r : Real.sqrt (r_of t_end) = (4 * max 1 CK * timeBracket t_end)⁻¹ :=
    Real.sqrt_sq (inv_nonneg.2 (by positivity))
  set B_const : ℝ := CK * (Real.sqrt (r_of t_end) * S +
    Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log (r_of t_end)|) *
      (Real.sqrt (2 * Real.pi) * ‖g₀‖))
  have hB_nn : 0 ≤ B_const := by positivity
  have hK_bd : ∀ s ∈ Icc (0 : ℝ) t_max, ∀ᵐ ξ ∂μB,
      |(fputLinearizedKLp β γ hpos
        (fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)) : T → ℝ) ξ| ≤ B_const := by
    intro s hs
    have hu_eq := lpTopToTwo_fputLinearizedSemigroupLinf β γ hpos s g₀
    have hae_M : ∀ᵐ ξ ∂μB,
        |(fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀) : T → ℝ) ξ| ≤ S := by
      rw [← hu_eq]
      filter_upwards [lpTopToTwo_coeFn (fputLinearizedSemigroupLinf β γ hpos s g₀),
        ae_abs_le_norm_lpTop (fputLinearizedSemigroupLinf β γ hpos s g₀)] with ξ h1 h2
      rw [h1]; exact h2.trans (ht_max ⟨hs.1, hs.2.trans ht_max_mem.2⟩)
    have hl2_le : ‖fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)‖ ≤
        Real.sqrt (2 * Real.pi) * ‖g₀‖ :=
      (norm_fputLinearizedSemigroupLp_le hpos hs.1 (lpTopToTwo g₀)).trans (norm_lpTopToTwo_le g₀)
    filter_upwards [fputLinearizedKLp_coeFn β γ hpos
      (fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀))] with ξ hKξ
    rw [hKξ]
    have hsplit := hK (fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)) hS_nn hae_M hr_mem ξ
    have hω_le : fputDispersion ξ ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (fputDispersion_nonneg ξ) (fputDispersion_le_one ξ) (by norm_num)
    calc |fputLinearizedK β γ (fputLinearizedSemigroupLp β γ hpos s (lpTopToTwo g₀)) ξ|
        ≤ CK * 1 * (Real.sqrt (r_of t_end) * S +
            Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log (r_of t_end)|) *
              (Real.sqrt (2 * Real.pi) * ‖g₀‖)) := by
          refine hsplit.trans ?_; gcongr
      _ = B_const := by ring
  have hduh := duhamel_abs_ae_le_of_K_bound hpos ht_max_mem.1
    (B := fun _ _ ↦ B_const) measurable_const (fun _ _ _ ↦ hB_nn) (fun _ _ _ ↦ le_rfl) hK_bd
  have hae_tmax : ∀ᵐ ξ ∂μB,
      |(fputLinearizedSemigroupLinf β γ hpos t_max g₀ : T → ℝ) ξ| ≤ ‖g₀‖ + t_end * B_const := by
    have hu_eq := lpTopToTwo_fputLinearizedSemigroupLinf β γ hpos t_max g₀
    filter_upwards [hduh, lpTopToTwo_coeFn (fputLinearizedSemigroupLinf β γ hpos t_max g₀),
      lpTopToTwo_coeFn g₀, ae_abs_le_norm_lpTop g₀] with ξ hξ h1 h2 h3
    rw [← hu_eq] at hξ; rw [h1, h2] at hξ
    have hexp0 : Real.exp (-t_max * fputCollisionFreq β γ ξ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht_max_mem.1, fputCollisionFreq_nonneg hpos ξ])
    have hint_le : ∫ s in (0 : ℝ)..t_max,
        Real.exp (-(t_max - s) * fputCollisionFreq β γ ξ) * B_const ≤ t_max * B_const := by
      have h1_int : IntervalIntegrable
          (fun s ↦ Real.exp (-(t_max - s) * fputCollisionFreq β γ ξ) * B_const) volume 0 t_max :=
        ((Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.mul
          continuous_const)).mul continuous_const).intervalIntegrable 0 t_max
      simpa using intervalIntegral.integral_mono_on ht_max_mem.1 h1_int intervalIntegrable_const
        fun s hs ↦ show Real.exp (-(t_max - s) * fputCollisionFreq β γ ξ) * B_const ≤ B_const by
          have hexp : Real.exp (-(t_max - s) * fputCollisionFreq β γ ξ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hs.2, fputCollisionFreq_nonneg hpos ξ])
          nlinarith
    have htmax_le : t_max * B_const ≤ t_end * B_const :=
      mul_le_mul_of_nonneg_right ht_max_mem.2 hB_nn
    calc |(fputLinearizedSemigroupLinf β γ hpos t_max g₀ : T → ℝ) ξ|
        ≤ 1 * ‖g₀‖ + t_max * B_const := hξ.trans
          (add_le_add (mul_le_mul hexp0 h3 (abs_nonneg _) zero_le_one) hint_le)
      _ ≤ ‖g₀‖ + t_end * B_const := by linarith
  have hS_le : S ≤ ‖g₀‖ + t_end * B_const := by
    rw [show S = ‖fputLinearizedSemigroupLinf β γ hpos t_max g₀‖ from rfl, Lp.norm_def]
    exact (memLp_top_of_ae_abs_le (Lp.aestronglyMeasurable _) (by positivity) hae_tmax).2
  have hT_le_tb : t_end ≤ timeBracket t_end := by rw [timeBracket_eq_of_nonneg ht_end]; linarith
  have hcoef : t_end * CK * Real.sqrt (r_of t_end) ≤ 1 / 2 := by
    rw [hrt_r, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hK_le : CK ≤ max 1 CK := le_max_right 1 CK
    nlinarith [htb_pos, hCK]
  have htb_ge1 : (1 : ℝ) ≤ timeBracket t_end ^ (1 + δ) :=
    Real.one_le_rpow (by linarith [ten_le_timeBracket t_end]) (by positivity)
  have htb_mul : timeBracket t_end * timeBracket t_end ^ δ = timeBracket t_end ^ (1 + δ) := by
    rw [Real.rpow_add htb_pos, Real.rpow_one]
  have hS_half : (1 / 2 : ℝ) * S ≤ (C_final / 2) * timeBracket t_end ^ (1 + δ) * ‖g₀‖ := by
    have hmul : t_end * Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log (r_of t_end)|) ≤
        (Clog + Real.sqrt (2 * Real.log (max 1 CK))) * timeBracket t_end ^ (1 + δ) := by
      calc t_end * Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log (r_of t_end)|)
          ≤ timeBracket t_end * ((Clog + Real.sqrt (2 * Real.log (max 1 CK))) *
              timeBracket t_end ^ δ) :=
            mul_le_mul hT_le_tb (hlog_r t_end ht_end) (Real.sqrt_nonneg _) htb_pos.le
        _ = (Clog + Real.sqrt (2 * Real.log (max 1 CK))) *
              (timeBracket t_end * timeBracket t_end ^ δ) := by ring
        _ = _ := by rw [htb_mul]
    have hT_term : t_end * (CK * (Real.sqrt (1 + Real.log (4 * Real.pi) +
          |Real.log (r_of t_end)|) * (Real.sqrt (2 * Real.pi) * ‖g₀‖))) ≤
        CK * Real.sqrt (2 * Real.pi) * (Clog + Real.sqrt (2 * Real.log (max 1 CK))) *
          timeBracket t_end ^ (1 + δ) * ‖g₀‖ :=
      (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ CK * Real.sqrt (2 * Real.pi) * ‖g₀‖)
        ).trans_eq (by ring) |> fun h ↦ (le_of_eq (by ring)).trans h
    have hS_expand : S ≤ ‖g₀‖ + (t_end * CK * Real.sqrt (r_of t_end)) * S +
        t_end * (CK * (Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log (r_of t_end)|) *
          (Real.sqrt (2 * Real.pi) * ‖g₀‖))) := by
      have hB_eq : ‖g₀‖ + t_end * B_const = ‖g₀‖ + (t_end * CK * Real.sqrt (r_of t_end)) * S +
          t_end * (CK * (Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log (r_of t_end)|) *
            (Real.sqrt (2 * Real.pi) * ‖g₀‖))) := by dsimp only [B_const]; ring
      linarith
    have hhalfS : (t_end * CK * Real.sqrt (r_of t_end)) * S ≤ (1 / 2 : ℝ) * S :=
      mul_le_mul_of_nonneg_right hcoef hS_nn
    have hg0_le : ‖g₀‖ ≤ timeBracket t_end ^ (1 + δ) * ‖g₀‖ := by
      simpa using mul_le_mul_of_nonneg_right htb_ge1 (norm_nonneg g₀)
    dsimp only [C_final]; linarith
  exact (ht_max ⟨ht_end, le_rfl⟩).trans (by linarith)

end KernelSplitAndLinf

end Papers.arxiv_2606_01358

end
end
