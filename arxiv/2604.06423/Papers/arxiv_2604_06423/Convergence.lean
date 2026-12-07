module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Upadhyaya, "The Chambolle--Pock method
   also converges weakly with $0 < \theta \le 1$ and $\tau\sigma\|L\|^{2} < 4\theta(2-\theta)/(1
   - 2\theta + 9\theta^{2} - 4\theta^{3})$", arXiv:2604.06423v2,
   https://arxiv.org/abs/2604.06423. Original paper copyright (c) 2026 Manu Upadhyaya, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2604_06423.Lyapunov

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Ergodic Duality Gap Rate and Weak Sequential Convergence of Chambolle--Pock

Convergence theorems for the primal-first Chambolle--Pock method over `0 < θ ≤ 1`
(`arXiv:2604.06423v2`):

- **Ergodic `O(1 / k)` duality gap convergence**: under
  `ParamCond L τ σ θ`, the ergodic average `ergodicAvg` satisfies
  `𝒟_{xStar, yStar}(x̄^k, ȳ^k) ≤ 𝒱(0) / k` for all `k ≥ 1`, hence
  `𝒟_{xStar, yStar}(x̄^k, ȳ^k) ∈ O(1 / k)` as `k → ∞`.
- **KKT operator maximal monotonicity and asymptotic residuals**: maximal monotonicity of
  `pdhgKKTOp f g L` (`∂f × ∂g* + (L*, -L)`), convergence of `𝒱(k)` and `‖(x^k - xStar, y^k -
  yStar)‖_P`, summability of `𝒟_{xStar, yStar}(x^{k+1}, y^{k+1})`, vanishing increments `x^{k+1} -
  x^k → 0`, `y^{k+1} - y^k → 0`, `L(x^{k+1} - x^k) → 0`, and KKT membership of every weak
  sequential cluster point.
- **Weak sequential convergence**: under
  `StrictParamCond L τ σ θ`, `(x^k, y^k)` converges weakly in `H × G` (and componentwise in `H`
  and `G`) to a KKT point `(xStar, yStar)`.
- **Non-vacuity witness**: `chambollePock_quadratic_witness` instantiates all hypotheses on a
  non-degenerate quadratic saddle-point problem in the novel regime `θ = 1 / 2` with `L ≠ 0`.

## Main declarations

- `ergodicAvg`, `ergodicAvg_def`, `ergodicAvg_zero`.
- `sum_realDualityGap_succ_le`, `ergodic_dualityGap_le`, `ergodic_dualityGap_ereal_le`,
  `ergodic_dualityGap_lt_top`, `ergodic_dualityGap_isBigO`,
  `ergodic_dualityGap_ereal_toReal_isBigO`.
- `subdiffProdOp`, `skewCouplingOp`, `pdhgKKTOp`, `isMaximalMonotone_pdhgKKTOp`,
  `zero_mem_pdhgKKTOp_iff`, `zeroSet_pdhgKKTOp`, `chambollePockSeq_mem_pdhgKKTOp`.
- `tendsto_lyapunov_and_residuals`, `tendsto_pdhgNormSq_sub_of_strictParamCond`,
  `tendsto_pdhgNorm_sub_of_strictParamCond`, `weakSeqClusterSet_subset_kktLpSet`,
  `weak_convergence_chambollePock`.
- `chambollePock_quadratic_witness`.

## Source correspondence

Read against `main.tex`:
- `\label{sec:proof_duality_gap}`, `\label{thm:main:duality_gap}`: `ergodicAvg`,
  `sum_realDualityGap_succ_le`, `ergodic_dualityGap_le`, `ergodic_dualityGap_ereal_le`,
  `ergodic_dualityGap_isBigO`, `ergodic_dualityGap_ereal_toReal_isBigO`.
- `\label{sec:proof_sequence_convergence}`, `\label{thm:main:sequence_convergence}`:
  `pdhgKKTOp`, `isMaximalMonotone_pdhgKKTOp`, `tendsto_lyapunov_and_residuals`,
  `tendsto_pdhgNormSq_sub_of_strictParamCond`, `weakSeqClusterSet_subset_kktLpSet`,
  `weak_convergence_chambollePock`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2604_06423

/-! ### Ergodic Averages and `O(1 / k)` Duality Gap Convergence -/

section ErgodicDualityGapConvergence

/-- Ergodic average `k⁻¹ • ∑ i ∈ Finset.Icc 1 k, u i` (`0` when `k = 0`). -/
def ergodicAvg {E : Type*} [AddCommMonoid E] [Module ℝ E] (u : ℕ → E) (k : ℕ) : E :=
  (k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, u i

/-- Definitional unfolding of `ergodicAvg`. -/
theorem ergodicAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (u : ℕ → E) (k : ℕ) :
    ergodicAvg u k = (k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, u i :=
  rfl

/-- At `k = 0`, `ergodicAvg u 0 = 0`. -/
@[simp]
theorem ergodicAvg_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (u : ℕ → E) :
    ergodicAvg u 0 = 0 := by
  simp [ergodicAvg_def]

private lemma sum_Icc_one_eq_sum_range (φ : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, φ i = ∑ i ∈ Finset.range k, φ (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Finset.sum_range_succ, ih]

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace H] [CompleteSpace G]

private lemma one_step_lyapunov_gap_le
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) (i : ℕ) :
    lyapunov f g L τ σ θ xStar yStar x y (i + 1) +
        realDualityGap f g L xStar yStar (x (i + 1)) (y (i + 1)) ≤
      lyapunov f g L τ σ θ xStar yStar x y i := by
  have hineq := lyapunov_inequality L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
    hparam hkkt hseq i
  have hτ := hparam.1
  have hθ0 := hparam.2.2.1
  have hK_le : ‖normalizedOp L‖ ≤ 1 := opNorm_normalizedOp_le_one L
  set dx1 : H := x (i + 2) - x (i + 1)
  have hK_norm : ‖normalizedOp L dx1‖ ≤ ‖dx1‖ :=
    ((normalizedOp L).le_opNorm dx1).trans (mul_le_of_le_one_left (norm_nonneg dx1) hK_le)
  have hK_sq : 0 ≤ ‖dx1‖ ^ 2 - ‖normalizedOp L dx1‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hK_norm 2)
  have ht1 : 0 ≤ (θ / (4 * τ)) * (‖dx1‖ ^ 2 - ‖normalizedOp L dx1‖ ^ 2) :=
    mul_nonneg (by positivity) hK_sq
  have ht2 : 0 ≤ (etaPlus L τ σ θ / 4) *
      ‖(Real.sqrt τ)⁻¹ • normalizedOp L dx1 + (Real.sqrt σ)⁻¹ • (y (i + 1) - y i)‖ ^ 2 :=
    mul_nonneg (div_nonneg (etaPlus_nonneg hparam) (by norm_num)) (sq_nonneg _)
  have ht3 : 0 ≤ (etaMinus L τ σ θ / 4) *
      ‖(Real.sqrt τ)⁻¹ • normalizedOp L dx1 - (Real.sqrt σ)⁻¹ • (y (i + 1) - y i)‖ ^ 2 :=
    mul_nonneg (div_nonneg (etaMinus_nonneg hparam) (by norm_num)) (sq_nonneg _)
  linarith

/-- Telescoping bound: `𝒱(k) + ∑_{i=1}^k 𝒟_{xStar, yStar}(x^i, y^i) ≤ 𝒱(0)` and
`∑_{i=1}^k 𝒟_{xStar, yStar}(x^i, y^i) ≤ 𝒱(0)` for all `k ∈ ℕ`. -/
theorem sum_realDualityGap_succ_le
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) (k : ℕ) :
    lyapunov f g L τ σ θ xStar yStar x y k +
        ∑ i ∈ Finset.range k, realDualityGap f g L xStar yStar (x (i + 1)) (y (i + 1)) ≤
      lyapunov f g L τ σ θ xStar yStar x y 0 ∧
    ∑ i ∈ Finset.range k, realDualityGap f g L xStar yStar (x (i + 1)) (y (i + 1)) ≤
      lyapunov f g L τ σ θ xStar yStar x y 0 := by
  let V : ℕ → ℝ := lyapunov f g L τ σ θ xStar yStar x y
  let gap : ℕ → ℝ := fun i ↦ realDualityGap f g L xStar yStar (x (i + 1)) (y (i + 1))
  have hstep : ∀ i : ℕ, gap i ≤ V i - V (i + 1) := fun i ↦ by
    have h := one_step_lyapunov_gap_le L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
      hparam hkkt hseq i
    dsimp only [V, gap]
    linarith
  have hsum_le : ∑ i ∈ Finset.range k, gap i ≤ V 0 - V k := by
    calc ∑ i ∈ Finset.range k, gap i
        ≤ ∑ i ∈ Finset.range k, (V i - V (i + 1)) :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = V 0 - V k := Finset.sum_range_sub' V k
  have hVk_nn : 0 ≤ V k :=
    lyapunov_nonneg L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hparam hkkt hseq k
  exact ⟨by linarith, by linarith⟩

/-- Real-valued ergodic duality gap bound: for every `k ≥ 1`,
`(x̄^k, ȳ^k) ∈ dom f × dom g*` and `0 ≤ 𝒟_{xStar, yStar}(x̄^k, ȳ^k) ≤ 𝒱(0) / k`. -/
theorem ergodic_dualityGap_le
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y)
    {k : ℕ} (hk : 0 < k) :
    (f (ergodicAvg x k) ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ G) g (ergodicAvg y k) ≠ ⊤) ∧
      0 ≤ realDualityGap f g L xStar yStar (ergodicAvg x k) (ergodicAvg y k) ∧
      realDualityGap f g L xStar yStar (ergodicAvg x k) (ergodicAvg y k) ≤
        lyapunov f g L τ σ θ xStar yStar x y 0 / k := by
  have hτ := hparam.1
  have hσ := hparam.2.1
  have hdom : ∀ i ∈ Finset.Icc 1 k,
      f (x i) ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ G) g (y i) ≠ ⊤ := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    exact ⟨chambollePockSeq_fst_ne_top L hf_prop hf_conv hf_lsc hτ hseq j,
      chambollePockSeq_snd_ne_top L hg_prop hg_conv hg_lsc hσ hseq j⟩
  obtain ⟨havg_dom, hjensen⟩ := realDualityGap_ergodic_le L hf_prop.ne_bot hf_conv
    hg_prop hg_conv hg_lsc xStar yStar hk hdom
  have hgap_nn : 0 ≤ realDualityGap f g L xStar yStar (ergodicAvg x k) (ergodicAvg y k) :=
    realDualityGap_nonneg L hf_prop.ne_bot hg_prop hg_conv hg_lsc hkkt havg_dom.1 havg_dom.2
  have hsum := (sum_realDualityGap_succ_le L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
    hparam hkkt hseq k).2
  have hsum_eq : ∑ i ∈ Finset.Icc 1 k, realDualityGap f g L xStar yStar (x i) (y i) =
      ∑ i ∈ Finset.range k, realDualityGap f g L xStar yStar (x (i + 1)) (y (i + 1)) :=
    sum_Icc_one_eq_sum_range (fun i ↦ realDualityGap f g L xStar yStar (x i) (y i)) k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbound : realDualityGap f g L xStar yStar (ergodicAvg x k) (ergodicAvg y k) ≤
      lyapunov f g L τ σ θ xStar yStar x y 0 / k := by
    rw [div_eq_inv_mul]
    calc realDualityGap f g L xStar yStar (ergodicAvg x k) (ergodicAvg y k)
        ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
            realDualityGap f g L xStar yStar (x i) (y i) := hjensen
      _ = (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            realDualityGap f g L xStar yStar (x (i + 1)) (y (i + 1)) := by rw [hsum_eq]
      _ ≤ (k : ℝ)⁻¹ * lyapunov f g L τ σ θ xStar yStar x y 0 :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk_pos.le)
  exact ⟨havg_dom, hgap_nn, hbound⟩

/-- Extended-real finiteness `𝒟_{xStar, yStar}(x̄^k, ȳ^k) < ⊤` for all `k ≥ 1`. -/
theorem ergodic_dualityGap_lt_top
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y)
    {k : ℕ} (hk : 0 < k) :
    dualityGap f g L xStar yStar (ergodicAvg x k) (ergodicAvg y k) < ⊤ := by
  have hdom := (ergodic_dualityGap_le L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
    hparam hkkt hseq hk).1
  exact dualityGap_lt_top L hf_prop.ne_bot hg_prop hg_conv hg_lsc hkkt hdom.1 hdom.2

/-- Extended-real ergodic duality gap bound `𝒟_{xStar, yStar}(x̄^k, ȳ^k) ≤ 𝒱(0) / k` for all
`k ≥ 1`. -/
theorem ergodic_dualityGap_ereal_le
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y)
    {k : ℕ} (hk : 0 < k) :
    dualityGap f g L xStar yStar (ergodicAvg x k) (ergodicAvg y k) ≤
      ((lyapunov f g L τ σ θ xStar yStar x y 0 / k : ℝ) : EReal) := by
  obtain ⟨hdom, -, hle⟩ := ergodic_dualityGap_le L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
    hparam hkkt hseq hk
  rw [dualityGap_eq_coe L hf_prop.ne_bot hg_prop hg_conv hg_lsc hkkt hdom.1 hdom.2,
    EReal.coe_le_coe_iff]
  exact hle

/-- Asymptotic `O(1 / k)` convergence of the ergodic duality gap.
-/
theorem ergodic_dualityGap_isBigO
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) :
    Asymptotics.IsBigO atTop
      (fun k ↦ realDualityGap f g L xStar yStar (ergodicAvg x k) (ergodicAvg y k))
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  have hV0_nn : 0 ≤ lyapunov f g L τ σ θ xStar yStar x y 0 :=
    lyapunov_nonneg L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hparam hkkt hseq 0
  refine Asymptotics.isBigO_iff.mpr ⟨lyapunov f g L τ σ θ xStar yStar x y 0, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨-, hnn, hle⟩ := ergodic_dualityGap_le L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
    hparam hkkt hseq hk
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)),
    ← div_eq_mul_inv]
  exact hle

/-- Asymptotic `O(1 / k)` convergence of `(dualityGap ...).toReal`. -/
theorem ergodic_dualityGap_ereal_toReal_isBigO
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hparam : ParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) :
    Asymptotics.IsBigO atTop
      (fun k ↦ (dualityGap f g L xStar yStar (ergodicAvg x k) (ergodicAvg y k)).toReal)
      (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  have hbig := ergodic_dualityGap_isBigO L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
    hparam hkkt hseq
  refine hbig.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hdom := (ergodic_dualityGap_le L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
    hparam hkkt hseq hk).1
  rw [dualityGap_eq_coe L hf_prop.ne_bot hg_prop hg_conv hg_lsc hkkt hdom.1 hdom.2,
    EReal.toReal_coe]

end ErgodicDualityGapConvergence

/-! ### Maximal Monotonicity of the Primal-Dual KKT Operator -/

section SubdiffProdOp

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Block subdifferential operator `(x, y) ↦ ∂f(x) × ∂g*(y)` on `WithLp 2 (H × G)`. -/
def subdiffProdOp (f : H → EReal) (g : G → EReal)
    (z : WithLp 2 (H × G)) : Set (WithLp 2 (H × G)) :=
  {w | w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ H) f z.ofLp.1 ∧
    w.ofLp.2 ∈
      TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) z.ofLp.2}

/-- Definitional unfolding of `subdiffProdOp`. -/
theorem subdiffProdOp_def (f : H → EReal) (g : G → EReal) (z : WithLp 2 (H × G)) :
    subdiffProdOp f g z =
      {w | w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ H) f z.ofLp.1 ∧
        w.ofLp.2 ∈
          TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) z.ofLp.2} :=
  rfl

/-- Membership characterization for `subdiffProdOp`. -/
@[simp, grind =]
theorem mem_subdiffProdOp_iff {f : H → EReal} {g : G → EReal} {z w : WithLp 2 (H × G)} :
    w ∈ subdiffProdOp f g z ↔
      w.ofLp.1 ∈ TauCeti.subdifferential (innerₗ H) f z.ofLp.1 ∧
        w.ofLp.2 ∈
          TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) z.ofLp.2 :=
  Iff.rfl

end SubdiffProdOp

section KKTOperator

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace H] [CompleteSpace G]

/-- Maximal monotonicity of `(x, y) ↦ ∂f(x) × ∂g*(y)` on `WithLp 2 (H × G)`. -/
theorem isMaximalMonotone_subdiffProdOp
    {f : H → EReal} {g : G → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) :
    MonotoneOperator.IsMaximalMonotone (subdiffProdOp f g) := by
  have hmono : MonotoneOperator.IsSetMonotone (subdiffProdOp f g) := by
    rintro z₁ z₂ w₁ w₂ ⟨hw₁1, hw₁2⟩ ⟨hw₂1, hw₂2⟩
    rw [WithLp.prod_inner_apply]
    exact add_nonneg
      (MonotoneOperator.isSetMonotone_subdifferential f hw₁1 hw₂1)
      (MonotoneOperator.isSetMonotone_subdifferential
        (TauCeti.fenchelConjugate (innerₗ G) g) hw₁2 hw₂2)
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  have hf_max : MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) f) :=
    MonotoneOperator.isMaximalMonotone_subdifferential
      ⟨hf_prop.ne_bot, hf_prop.exists_ne_top⟩ hf_conv hf_lsc
  have hgStar_prop : TauCeti.IsProper (TauCeti.fenchelConjugate (innerₗ G) g) :=
    TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc
  have hg_max : MonotoneOperator.IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g)) :=
    MonotoneOperator.isMaximalMonotone_subdifferential
      ⟨hgStar_prop.ne_bot, hgStar_prop.exists_ne_top⟩
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) g)
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g)
  obtain ⟨x₁, hx₁⟩ := hf_max.surjective_id_add y.ofLp.1
  obtain ⟨x₂, hx₂⟩ := hg_max.surjective_id_add y.ofLp.2
  exact ⟨WithLp.toLp 2 (x₁, x₂), ⟨hx₁, hx₂⟩⟩

/-- Skew-symmetric primal-dual coupling operator `(x, y) ↦ (L* y, -L x)` on `WithLp 2 (H × G)`.
-/
def skewCouplingOp (L : H →L[ℝ] G) : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H G
  let hc1 : WithLp 2 (H × G) →L[ℝ] H := (ContinuousLinearMap.fst ℝ H G).comp e.toContinuousLinearMap
  let hc2 : WithLp 2 (H × G) →L[ℝ] G := (ContinuousLinearMap.snd ℝ H G).comp e.toContinuousLinearMap
  e.symm.toContinuousLinearMap.comp ((L.adjoint.comp hc2).prod (-L.comp hc1))

/-- Evaluation formula for `skewCouplingOp`. -/
@[simp, grind =]
theorem skewCouplingOp_apply (L : H →L[ℝ] G) (z : WithLp 2 (H × G)) :
    skewCouplingOp L z = WithLp.toLp 2 (L.adjoint z.ofLp.2, -L z.ofLp.1) :=
  rfl

/-- Skew-symmetry of `skewCouplingOp`: `⟪z, S z⟫_ℝ = 0` for all `z`. -/
theorem inner_skewCouplingOp_self (L : H →L[ℝ] G) (z : WithLp 2 (H × G)) :
    ⟪z, skewCouplingOp L z⟫_ℝ = 0 := by
  rw [skewCouplingOp_apply, WithLp.prod_inner_apply]
  simp only [inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm z.ofLp.2 (L z.ofLp.1)]
  ring

/-- Primal-dual KKT monotone operator `A(x, y) = ∂f(x) × ∂g*(y) + (L* y, -L x)` on
`WithLp 2 (H × G)`. -/
def pdhgKKTOp (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) :
    WithLp 2 (H × G) → Set (WithLp 2 (H × G)) :=
  MonotoneOperator.opAdd (subdiffProdOp f g) (MonotoneOperator.ofFun (skewCouplingOp L))

/-- Definitional unfolding of `pdhgKKTOp`. -/
theorem pdhgKKTOp_def (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) :
    pdhgKKTOp f g L =
      MonotoneOperator.opAdd (subdiffProdOp f g) (MonotoneOperator.ofFun (skewCouplingOp L)) :=
  rfl

/-- Membership characterization for `pdhgKKTOp`. -/
@[simp, grind =]
theorem mem_pdhgKKTOp_iff {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    {z w : WithLp 2 (H × G)} :
    w ∈ pdhgKKTOp f g L z ↔
      (w.ofLp.1 - L.adjoint z.ofLp.2 ∈ TauCeti.subdifferential (innerₗ H) f z.ofLp.1 ∧
        w.ofLp.2 + L z.ofLp.1 ∈
          TauCeti.subdifferential (innerₗ G) (TauCeti.fenchelConjugate (innerₗ G) g) z.ofLp.2) := by
  rw [pdhgKKTOp_def, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, v, hv, rfl⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hv
    subst hv
    simp only [WithLp.ofLp_add, skewCouplingOp_apply, Prod.fst_add, Prod.snd_add,
      add_sub_cancel_right, neg_add_cancel_right]
    exact ⟨hu1, hu2⟩
  · rintro ⟨hw1, hw2⟩
    refine ⟨WithLp.toLp 2 (w.ofLp.1 - L.adjoint z.ofLp.2, w.ofLp.2 + L z.ofLp.1),
      ⟨hw1, hw2⟩, skewCouplingOp L z, rfl, ?_⟩
    rw [WithLp.ext_iff]
    ext <;> simp

/-- `0 ∈ pdhgKKTOp f g L z` iff `z` is a KKT point. -/
theorem zero_mem_pdhgKKTOp_iff {f : H → EReal} {g : G → EReal} {L : H →L[ℝ] G}
    {z : WithLp 2 (H × G)} :
    (0 : WithLp 2 (H × G)) ∈ pdhgKKTOp f g L z ↔ IsKKTPoint f g L z.ofLp.1 z.ofLp.2 := by
  simp [mem_pdhgKKTOp_iff, isKKTPoint_iff]

/-- The zero set of `pdhgKKTOp f g L` coincides with `kktLpSet f g L`. -/
theorem zeroSet_pdhgKKTOp (f : H → EReal) (g : G → EReal) (L : H →L[ℝ] G) :
    MonotoneOperator.zeroSet (pdhgKKTOp f g L) = kktLpSet f g L := by
  ext z
  exact zero_mem_pdhgKKTOp_iff

/-- Maximal monotonicity of the primal-dual KKT operator `pdhgKKTOp f g L`. -/
theorem isMaximalMonotone_pdhgKKTOp
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) :
    MonotoneOperator.IsMaximalMonotone (pdhgKKTOp f g L) :=
  (isMaximalMonotone_subdiffProdOp hf_prop hf_conv hf_lsc hg_prop hg_conv
    hg_lsc).add_continuousLinearMap fun z ↦ (inner_skewCouplingOp_self L z).ge

/-- Explicit graph inclusion for `pdhgKKTOp f g L` at each Chambolle--Pock step `k + 1`. -/
theorem chambollePockSeq_mem_pdhgKKTOp
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) (k : ℕ) :
    WithLp.toLp 2
      (τ⁻¹ • (x k - x (k + 1)) + L.adjoint (y (k + 1) - y k),
       σ⁻¹ • (y k - y (k + 1)) + θ • L (x (k + 1) - x k)) ∈
      pdhgKKTOp f g L (WithLp.toLp 2 (x (k + 1), y (k + 1))) := by
  rw [mem_pdhgKKTOp_iff]
  have hx := chambollePockSeq_fst_mem_subdifferential L hf_prop hf_conv hf_lsc hτ hseq k
  have hy := chambollePockSeq_snd_mem_subdifferential L hg_prop hg_conv hg_lsc hσ hseq k
  refine ⟨?_, ?_⟩
  · have heq : τ⁻¹ • (x k - x (k + 1)) + L.adjoint (y (k + 1) - y k) - L.adjoint (y (k + 1)) =
        τ⁻¹ • (x k - x (k + 1)) - L.adjoint (y k) := by
      rw [map_sub]
      abel
    rwa [heq]
  · have heq : σ⁻¹ • (y k - y (k + 1)) + θ • L (x (k + 1) - x k) + L (x (k + 1)) =
        -θ • L (x k) + σ⁻¹ • y k + (1 + θ) • L (x (k + 1)) - σ⁻¹ • y (k + 1) := by
      rw [map_sub]
      module
    rwa [heq]

end KKTOperator

/-! ### Asymptotic Convergence and Weak Convergence to a KKT Point -/

section WeakConvergence

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace H] [CompleteSpace G]

private lemma tendsto_zero_of_add_four_nonneg {f₁ f₂ f₃ f₄ : ℕ → ℝ}
    (hf₁ : ∀ k, 0 ≤ f₁ k) (hf₂ : ∀ k, 0 ≤ f₂ k) (hf₃ : ∀ k, 0 ≤ f₃ k) (hf₄ : ∀ k, 0 ≤ f₄ k)
    (hsum : Tendsto (fun k ↦ f₁ k + f₂ k + f₃ k + f₄ k) atTop (𝓝 0)) :
    Tendsto f₁ atTop (𝓝 0) ∧ Tendsto f₂ atTop (𝓝 0) ∧
      Tendsto f₃ atTop (𝓝 0) ∧ Tendsto f₄ atTop (𝓝 0) := by
  have h1 : Tendsto f₁ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum hf₁
      fun k ↦ by linarith [hf₂ k, hf₃ k, hf₄ k]
  have h2 : Tendsto f₂ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum hf₂
      fun k ↦ by linarith [hf₁ k, hf₃ k, hf₄ k]
  have h3 : Tendsto f₃ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum hf₃
      fun k ↦ by linarith [hf₁ k, hf₂ k, hf₄ k]
  have h4 : Tendsto f₄ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum hf₄
      fun k ↦ by linarith [hf₁ k, hf₂ k, hf₃ k]
  exact ⟨h1, h2, h3, h4⟩

private lemma tendsto_zero_vec_of_const_mul_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    {c : ℝ} (hc : 0 < c) {u : ℕ → E} (hlim : Tendsto (fun k ↦ c * ‖u k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0) := by
    have hmul := hlim.const_mul c⁻¹
    simpa [hc.ne'] using hmul
  have hnorm : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Convergence of `𝒱(k)` and vanishing of duality gap and consecutive increments under
`StrictParamCond`. -/
theorem tendsto_lyapunov_and_residuals
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hstrict : StrictParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) :
    (∃ l ≥ 0, Tendsto (lyapunov f g L τ σ θ xStar yStar x y) atTop (𝓝 l)) ∧
      Tendsto (fun k ↦ realDualityGap f g L xStar yStar (x (k + 1)) (y (k + 1))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ y (k + 1) - y k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ L (x (k + 1) - x k)) atTop (𝓝 0) := by
  have hparam := hstrict.paramCond
  have hτ := hstrict.1
  have hσ := hstrict.2.1
  have hθ0 := hstrict.2.2.1
  set K := normalizedOp L
  have hK_le : ‖K‖ ≤ 1 := opNorm_normalizedOp_le_one L
  let u : ℕ → ℝ := lyapunov f g L τ σ θ xStar yStar x y
  let f₁ : ℕ → ℝ := fun k ↦ realDualityGap f g L xStar yStar (x (k + 1)) (y (k + 1))
  let f₂ : ℕ → ℝ := fun k ↦
    (θ / (4 * τ)) * (‖x (k + 2) - x (k + 1)‖ ^ 2 - ‖K (x (k + 2) - x (k + 1))‖ ^ 2)
  let sPlus : ℕ → G := fun k ↦
    (Real.sqrt τ)⁻¹ • K (x (k + 2) - x (k + 1)) + (Real.sqrt σ)⁻¹ • (y (k + 1) - y k)
  let sMinus : ℕ → G := fun k ↦
    (Real.sqrt τ)⁻¹ • K (x (k + 2) - x (k + 1)) - (Real.sqrt σ)⁻¹ • (y (k + 1) - y k)
  let f₃ : ℕ → ℝ := fun k ↦ (etaPlus L τ σ θ / 4) * ‖sPlus k‖ ^ 2
  let f₄ : ℕ → ℝ := fun k ↦ (etaMinus L τ σ θ / 4) * ‖sMinus k‖ ^ 2
  let b : ℕ → ℝ := fun k ↦ f₁ k + f₂ k + f₃ k + f₄ k
  have hu_nn : ∀ k, 0 ≤ u k :=
    lyapunov_nonneg L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hparam hkkt hseq
  have hf₁_nn : ∀ k, 0 ≤ f₁ k := fun k ↦
    realDualityGap_nonneg L hf_prop.ne_bot hg_prop hg_conv hg_lsc hkkt
      (chambollePockSeq_fst_ne_top L hf_prop hf_conv hf_lsc hτ hseq k)
      (chambollePockSeq_snd_ne_top L hg_prop hg_conv hg_lsc hσ hseq k)
  have hf₂_nn : ∀ k, 0 ≤ f₂ k := fun k ↦ by
    have hnorm : ‖K (x (k + 2) - x (k + 1))‖ ≤ ‖x (k + 2) - x (k + 1)‖ :=
      (K.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hK_le)
    have hsq : 0 ≤ ‖x (k + 2) - x (k + 1)‖ ^ 2 - ‖K (x (k + 2) - x (k + 1))‖ ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    exact mul_nonneg (by positivity) hsq
  have hf₃_nn : ∀ k, 0 ≤ f₃ k := fun k ↦
    mul_nonneg (div_nonneg (etaPlus_pos hstrict).le (by norm_num)) (sq_nonneg _)
  have hf₄_nn : ∀ k, 0 ≤ f₄ k := fun k ↦
    mul_nonneg (div_nonneg (etaMinus_pos hstrict).le (by norm_num)) (sq_nonneg _)
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦
    add_nonneg (add_nonneg (add_nonneg (hf₁_nn k) (hf₂_nn k)) (hf₃_nn k)) (hf₄_nn k)
  have hrec : ∀ k, u (k + 1) ≤ u k - b k + (0 : ℕ → ℝ) k := fun k ↦ by
    have hineq := lyapunov_inequality L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
      hparam hkkt hseq k
    dsimp only [u, b, f₁, f₂, f₃, f₄, sPlus, sMinus, K]
    rw [Pi.zero_apply, add_zero]
    linarith
  obtain ⟨_, hb_lim, hu_lim⟩ :=
    quasi_fejer_additive hu_nn hb_nn (fun _ ↦ le_rfl) hrec summable_zero
  obtain ⟨hf₁_lim, hf₂_lim, hf₃_lim, hf₄_lim⟩ :=
    tendsto_zero_of_add_four_nonneg hf₁_nn hf₂_nn hf₃_nn hf₄_nn hb_lim
  have hsPlus_lim : Tendsto sPlus atTop (𝓝 0) :=
    tendsto_zero_vec_of_const_mul_norm_sq (div_pos (etaPlus_pos hstrict) (by norm_num)) hf₃_lim
  have hsMinus_lim : Tendsto sMinus atTop (𝓝 0) :=
    tendsto_zero_vec_of_const_mul_norm_sq (div_pos (etaMinus_pos hstrict) (by norm_num)) hf₄_lim
  have hsσ_ne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
  have hsτ_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hdy_lim : Tendsto (fun k ↦ y (k + 1) - y k) atTop (𝓝 0) := by
    have hsmul : Tendsto (fun k ↦ (Real.sqrt σ / 2) • (sPlus k - sMinus k)) atTop (𝓝 0) := by
      simpa using (hsPlus_lim.sub hsMinus_lim).const_smul (Real.sqrt σ / 2)
    refine hsmul.congr fun k ↦ ?_
    dsimp only [sPlus, sMinus]
    rw [show ((Real.sqrt τ)⁻¹ • K (x (k + 2) - x (k + 1)) + (Real.sqrt σ)⁻¹ • (y (k + 1) - y k)) -
        ((Real.sqrt τ)⁻¹ • K (x (k + 2) - x (k + 1)) - (Real.sqrt σ)⁻¹ • (y (k + 1) - y k)) =
        (2 : ℝ) • ((Real.sqrt σ)⁻¹ • (y (k + 1) - y k)) by module,
      smul_smul, smul_smul]
    have hc : Real.sqrt σ / 2 * 2 * (Real.sqrt σ)⁻¹ = 1 := by field_simp [hsσ_ne]
    rw [hc, one_smul]
  have hKx_succ_lim : Tendsto (fun k ↦ K (x (k + 2) - x (k + 1))) atTop (𝓝 0) := by
    have hsmul : Tendsto (fun k ↦ (Real.sqrt τ / 2) • (sPlus k + sMinus k)) atTop (𝓝 0) := by
      simpa using (hsPlus_lim.add hsMinus_lim).const_smul (Real.sqrt τ / 2)
    refine hsmul.congr fun k ↦ ?_
    dsimp only [sPlus, sMinus]
    rw [show ((Real.sqrt τ)⁻¹ • K (x (k + 2) - x (k + 1)) + (Real.sqrt σ)⁻¹ • (y (k + 1) - y k)) +
        ((Real.sqrt τ)⁻¹ • K (x (k + 2) - x (k + 1)) - (Real.sqrt σ)⁻¹ • (y (k + 1) - y k)) =
        (2 : ℝ) • ((Real.sqrt τ)⁻¹ • K (x (k + 2) - x (k + 1))) by module,
      smul_smul, smul_smul]
    have hc : Real.sqrt τ / 2 * 2 * (Real.sqrt τ)⁻¹ = 1 := by field_simp [hsτ_ne]
    rw [hc, one_smul]
  have hdx_succ_lim : Tendsto (fun k ↦ x (k + 2) - x (k + 1)) atTop (𝓝 0) := by
    have hdiff_sq : Tendsto
        (fun k ↦ ‖x (k + 2) - x (k + 1)‖ ^ 2 - ‖K (x (k + 2) - x (k + 1))‖ ^ 2) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k ↦ (4 * τ / θ) * f₂ k) atTop (𝓝 0) := by
        simpa using hf₂_lim.const_mul (4 * τ / θ)
      refine hmul.congr fun k ↦ ?_
      dsimp only [f₂]
      field_simp [hθ0.ne', hτ.ne']
    have hKx_sq : Tendsto (fun k ↦ ‖K (x (k + 2) - x (k + 1))‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hKx_succ_lim.norm).pow 2
    have hx_sq : Tendsto (fun k ↦ ‖x (k + 2) - x (k + 1)‖ ^ 2) atTop (𝓝 0) := by
      simpa using hdiff_sq.add hKx_sq
    have hx_norm : Tendsto (fun k ↦ ‖x (k + 2) - x (k + 1)‖) atTop (𝓝 0) := by
      have hs := (Real.continuous_sqrt.tendsto 0).comp hx_sq
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hs
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hx_norm
  have hdx_lim : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hdx_succ_lim
  have hLx_lim : Tendsto (fun k ↦ L (x (k + 1) - x k)) atTop (𝓝 0) := by
    have hsmul : Tendsto (fun k ↦ ‖L‖ • K (x (k + 2) - x (k + 1))) atTop (𝓝 0) := by
      simpa using hKx_succ_lim.const_smul ‖L‖
    have hLx_succ : Tendsto (fun k ↦ L (x (k + 2) - x (k + 1))) atTop (𝓝 0) :=
      hsmul.congr fun k ↦ DFunLike.congr_fun (norm_smul_normalizedOp L) _
    exact (tendsto_add_atTop_iff_nat 1).mp hLx_succ
  exact ⟨hu_lim, hf₁_lim, hdx_lim, hdy_lim, hLx_lim⟩

private lemma tendsto_inner_bounded_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℕ → E} (ha : BddAbove (range fun k ↦ ‖a k‖)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun k ↦ ⟪a k, b k⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := ha
  have hM_nn : 0 ≤ M := (norm_nonneg (a 0)).trans (hM ⟨0, rfl⟩)
  have habs_le : ∀ k, |⟪a k, b k⟫_ℝ| ≤ M * ‖b k‖ := fun k ↦
    (abs_real_inner_le_norm (a k) (b k)).trans
      (mul_le_mul_of_nonneg_right (hM ⟨k, rfl⟩) (norm_nonneg (b k)))
  have hmul : Tendsto (fun k ↦ M * ‖b k‖) atTop (𝓝 0) := by
    simpa using hb.norm.const_mul M
  have habs : Tendsto (fun k ↦ |⟪a k, b k⟫_ℝ|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun k ↦ abs_nonneg _) habs_le
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

/-- Convergence of the `P`-squared norm `‖(x^k - xStar, y^k - yStar)‖_P^2` for every KKT point
`(xStar, yStar)` under `StrictParamCond` (`\eqref{eq:Opial_norm_converges}`). -/
theorem tendsto_pdhgNormSq_sub_of_strictParamCond
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hstrict : StrictParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) :
    ∃ l ≥ 0, Tendsto
      (fun k ↦ pdhgNormSq L τ σ θ (WithLp.toLp 2 (x k - xStar, y k - yStar))) atTop (𝓝 l) := by
  have hparam := hstrict.paramCond
  obtain ⟨⟨lV, hlV_nn, hlV⟩, hgap, hdx, hdy, hLx⟩ :=
    tendsto_lyapunov_and_residuals L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
      hstrict hkkt hseq
  let z : ℕ → WithLp 2 (H × G) := fun k ↦ WithLp.toLp 2 (x k - xStar, y k - yStar)
  let dz : ℕ → WithLp 2 (H × G) := fun k ↦ WithLp.toLp 2 (x (k + 1) - x k, y (k + 1) - y k)
  have hdz_norm_sq : Tendsto (fun k ↦ ‖dz k‖ ^ 2) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hdx.norm.pow 2).add (hdy.norm.pow 2)
    refine hsum.congr fun k ↦ ?_
    symm
    exact WithLp.prod_norm_sq_eq_of_L2 (dz k)
  have hdz_P : Tendsto (fun k ↦ pdhgNormSq L τ σ θ (dz k)) atTop (𝓝 0) := by
    have hupp : Tendsto (fun k ↦ pdhgUpperConst L τ σ θ * ‖dz k‖ ^ 2) atTop (𝓝 0) := by
      simpa using hdz_norm_sq.const_mul (pdhgUpperConst L τ σ θ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun k ↦ pdhgNormSq_nonneg hparam (dz k))
      (fun k ↦ (pdhgNormSq_sandwich L hparam (dz k)).2)
  have hlow_pos : 0 < pdhgLowerConst L τ σ θ := pdhgLowerConst_pos hstrict
  have hz_bdd : BddAbove (range fun k ↦ ‖z k‖) := by
    have hV_anti : ∀ k, lyapunov f g L τ σ θ xStar yStar x y k ≤
        lyapunov f g L τ σ θ xStar yStar x y 0 := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have h1 := one_step_lyapunov_gap_le L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
          hparam hkkt hseq k
        have hgap_nn := realDualityGap_nonneg L hf_prop.ne_bot hg_prop hg_conv hg_lsc hkkt
          (chambollePockSeq_fst_ne_top L hf_prop hf_conv hf_lsc hstrict.1 hseq k)
          (chambollePockSeq_snd_ne_top L hg_prop hg_conv hg_lsc hstrict.2.1 hseq k)
        linarith
    have hsucc_sq : ∀ k, ‖z (k + 1)‖ ^ 2 ≤
        2 * lyapunov f g L τ σ θ xStar yStar x y 0 / pdhgLowerConst L τ σ θ := fun k ↦ by
      have hlb := (lyapunov_lower_bound L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
        hparam hkkt hseq k).1
      have hs := (pdhgNormSq_sandwich L hparam (z (k + 1))).1
      rw [le_div_iff₀' hlow_pos]
      linarith [hV_anti k, hlb, hs]
    let M : ℝ := max ‖z 0‖
      (Real.sqrt (2 * lyapunov f g L τ σ θ xStar yStar x y 0 / pdhgLowerConst L τ σ θ))
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero => exact le_max_left _ _
    | succ k =>
      have hsq := hsucc_sq k
      have hle : ‖z (k + 1)‖ ≤
          Real.sqrt (2 * lyapunov f g L τ σ θ xStar yStar x y 0 / pdhgLowerConst L τ σ θ) :=
        Real.le_sqrt_of_sq_le hsq
      exact hle.trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := hz_bdd
  have hy_bdd : BddAbove (range fun k ↦ ‖y k - yStar‖) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hle : ‖y k - yStar‖ ≤ ‖z k‖ := by
      have hsq : ‖y k - yStar‖ ^ 2 ≤ ‖z k‖ ^ 2 := by
        have hprod := WithLp.prod_norm_sq_eq_of_L2 (z k)
        change ‖z k‖ ^ 2 = ‖x k - xStar‖ ^ 2 + ‖y k - yStar‖ ^ 2 at hprod
        linarith [sq_nonneg ‖x k - xStar‖]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    exact hle.trans (hM ⟨k, rfl⟩)
  have hx_bdd : BddAbove (range fun k ↦ ‖x k - xStar‖) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hle : ‖x k - xStar‖ ≤ ‖z k‖ := by
      have hsq : ‖x k - xStar‖ ^ 2 ≤ ‖z k‖ ^ 2 := by
        have hprod := WithLp.prod_norm_sq_eq_of_L2 (z k)
        change ‖z k‖ ^ 2 = ‖x k - xStar‖ ^ 2 + ‖y k - yStar‖ ^ 2 at hprod
        linarith [sq_nonneg ‖y k - yStar‖]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    exact hle.trans (hM ⟨k, rfl⟩)
  have hin1 : Tendsto (fun k ↦ ⟪y k - yStar, L (x (k + 1) - x k)⟫_ℝ) atTop (𝓝 0) :=
    tendsto_inner_bounded_zero hy_bdd hLx
  have hin2 : Tendsto (fun k ↦ ⟪L (x k - xStar), y (k + 1) - y k⟫_ℝ) atTop (𝓝 0) := by
    have hAdj : Tendsto (fun k ↦ L.adjoint (y (k + 1) - y k)) atTop (𝓝 0) := by
      have hcomp := (L.adjoint.continuous.tendsto 0).comp hdy
      simpa only [Function.comp_def, map_zero] using hcomp
    have hin_adj :
        Tendsto (fun k ↦ ⟪x k - xStar, L.adjoint (y (k + 1) - y k)⟫_ℝ) atTop (𝓝 0) :=
      tendsto_inner_bounded_zero hx_bdd hAdj
    refine hin_adj.congr fun k ↦ ?_
    exact ContinuousLinearMap.adjoint_inner_right L (x k - xStar) (y (k + 1) - y k)
  have hcomb : Tendsto (fun k ↦
      2 * lyapunov f g L τ σ θ xStar yStar x y k + (1 / 2 : ℝ) * pdhgNormSq L τ σ θ (dz k) +
      (1 - θ) * realDualityGap f g L xStar yStar (x (k + 1)) (y (k + 1)) +
      (1 - θ) * (⟪y k - yStar, L (x (k + 1) - x k)⟫_ℝ - ⟪L (x k - xStar), y (k + 1) - y k⟫_ℝ))
      atTop (𝓝 (2 * lV)) := by
    have hlim := (((hlV.const_mul 2).add (hdz_P.const_mul (1 / 2 : ℝ))).add
      (hgap.const_mul (1 - θ))).add ((hin1.sub hin2).const_mul (1 - θ))
    simpa only [mul_zero, add_zero, sub_zero] using hlim
  refine ⟨2 * lV, mul_nonneg (by norm_num) hlV_nn, ?_⟩
  refine hcomb.congr fun k ↦ ?_
  set A := pdhgNormSq L τ σ θ (WithLp.toLp 2 (x k - xStar, y k - yStar))
  set B := pdhgNormSq L τ σ θ (WithLp.toLp 2 (x (k + 1) - x k, y (k + 1) - y k))
  set D := realDualityGap f g L xStar yStar (x (k + 1)) (y (k + 1))
  set I := ⟪y k - yStar, L (x (k + 1) - x k)⟫_ℝ - ⟪L (x k - xStar), y (k + 1) - y k⟫_ℝ
  have hV : lyapunov f g L τ σ θ xStar yStar x y k =
      (1 / 2 : ℝ) * A - (1 / 4 : ℝ) * B - ((1 - θ) / 2) * D - ((1 - θ) / 2) * I :=
    lyapunov_def f g L τ σ θ xStar yStar x y k
  rw [hV]
  ring

/-- Convergence of the `P`-norm `pdhgNorm L τ σ θ (WithLp.toLp 2 (x^k - xStar, y^k - yStar))`
under `StrictParamCond`. -/
theorem tendsto_pdhgNorm_sub_of_strictParamCond
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hstrict : StrictParamCond L τ σ θ)
    {xStar : H} {yStar : G} (hkkt : IsKKTPoint f g L xStar yStar)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) :
    ∃ l ≥ 0, Tendsto
      (fun k ↦ pdhgNorm L τ σ θ (WithLp.toLp 2 (x k - xStar, y k - yStar))) atTop (𝓝 l) := by
  obtain ⟨l2, hl2_nn, hl2⟩ := tendsto_pdhgNormSq_sub_of_strictParamCond L hf_prop hf_conv hf_lsc
    hg_prop hg_conv hg_lsc hstrict hkkt hseq
  exact ⟨Real.sqrt l2, Real.sqrt_nonneg l2, (Real.continuous_sqrt.tendsto l2).comp hl2⟩

/-- Every weak sequential cluster point of `(x^k, y^k)` is a KKT point under `StrictParamCond`
(`\eqref{eq:Opial_weak_sequential_cluster_point_in_set}`). -/
theorem weakSeqClusterSet_subset_kktLpSet
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hstrict : StrictParamCond L τ σ θ)
    (hkkt_ne : (kktSet f g L).Nonempty)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) :
    Optimization.weakSeqClusterSet (fun k ↦ WithLp.toLp 2 (x k, y k)) ⊆ kktLpSet f g L := by
  obtain ⟨⟨xStar, yStar⟩, hkkt⟩ := hkkt_ne
  obtain ⟨_, _, hdx, hdy, _⟩ := tendsto_lyapunov_and_residuals L hf_prop hf_conv hf_lsc
    hg_prop hg_conv hg_lsc hstrict hkkt hseq
  have hmax : MonotoneOperator.IsMaximalMonotone (pdhgKKTOp f g L) :=
    isMaximalMonotone_pdhgKKTOp L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
  intro zBar hzBar
  obtain ⟨φ, hφ_mono, hφ⟩ := hzBar
  let z : ℕ → WithLp 2 (H × G) := fun k ↦ WithLp.toLp 2 (x k, y k)
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ H G).symm.toContinuousLinearMap
  have hdiff_strong : Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) := by
    have hprod : Tendsto (fun k ↦ (x (k + 1) - x k, y (k + 1) - y k)) atTop (𝓝 (0, 0)) :=
      hdx.prodMk_nhds hdy
    have hcomp : Tendsto (fun k ↦ e (x (k + 1) - x k, y (k + 1) - y k)) atTop (𝓝 (e (0, 0))) :=
      (e.continuous.tendsto (0, 0)).comp hprod
    have hz0 : ((0 : H), (0 : G)) = 0 := rfl
    rw [hz0, map_zero] at hcomp
    exact hcomp.congr fun k ↦ by rw [WithLp.ext_iff]; ext <;> simp [e, z]
  have hdiff_weak : Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × G)) (z (k + 1) - z k))
      atTop (𝓝 0) := by
    have hcomp := ((toWeakSpaceCLM ℝ (WithLp 2 (H × G))).continuous.tendsto 0).comp hdiff_strong
    exact hcomp
  have hz_succ_weak : Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × G)) (z (φ k + 1)))
      atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) zBar)) := by
    have hadd := hφ.add (hdiff_weak.comp hφ_mono.tendsto_atTop)
    rw [add_zero] at hadd
    refine hadd.congr' (Eventually.of_forall fun k ↦ ?_)
    change (toWeakSpaceCLM ℝ (WithLp 2 (H × G))) (WithLp.toLp 2 (x (φ k), y (φ k))) +
        (toWeakSpaceCLM ℝ (WithLp 2 (H × G)))
          (WithLp.toLp 2 (x (φ k + 1), y (φ k + 1)) - WithLp.toLp 2 (x (φ k), y (φ k))) =
      (toWeakSpaceCLM ℝ (WithLp 2 (H × G))) (WithLp.toLp 2 (x (φ k + 1), y (φ k + 1)))
    rw [← map_add, add_sub_cancel]
  let u : ℕ → WithLp 2 (H × G) := fun k ↦ WithLp.toLp 2
    (τ⁻¹ • (x k - x (k + 1)) + L.adjoint (y (k + 1) - y k),
     σ⁻¹ • (y k - y (k + 1)) + θ • L (x (k + 1) - x k))
  have hu_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 0) := by
    have hx_neg : Tendsto (fun k ↦ τ⁻¹ • (x k - x (k + 1))) atTop (𝓝 0) := by
      have h1 := (hdx.neg.const_smul τ⁻¹)
      simpa [neg_sub] using h1
    have hy_neg : Tendsto (fun k ↦ σ⁻¹ • (y k - y (k + 1))) atTop (𝓝 0) := by
      have h1 := (hdy.neg.const_smul σ⁻¹)
      simpa [neg_sub] using h1
    have h1 : Tendsto (fun k ↦ τ⁻¹ • (x k - x (k + 1)) + L.adjoint (y (k + 1) - y k))
        atTop (𝓝 0) := by
      simpa using hx_neg.add ((L.adjoint.continuous.tendsto 0).comp hdy)
    have h2 : Tendsto (fun k ↦ σ⁻¹ • (y k - y (k + 1)) + θ • L (x (k + 1) - x k))
        atTop (𝓝 0) := by
      simpa using hy_neg.add (((L.continuous.tendsto 0).comp hdx).const_smul θ)
    have hu_full : Tendsto u atTop (𝓝 0) := by
      have hcomp := (e.continuous.tendsto (0, 0)).comp (h1.prodMk_nhds h2)
      have hz0 : ((0 : H), (0 : G)) = 0 := rfl
      rw [hz0, map_zero] at hcomp
      exact hcomp.congr fun k ↦ by rw [WithLp.ext_iff]; ext <;> simp [e, u]
    exact hu_full.comp hφ_mono.tendsto_atTop
  have hu_mem : ∀ k, u (φ k) ∈ pdhgKKTOp f g L (z (φ k + 1)) := fun k ↦
    chambollePockSeq_mem_pdhgKKTOp L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
      hstrict.1 hstrict.2.1 hseq (φ k)
  have h0_mem : (0 : WithLp 2 (H × G)) ∈ pdhgKKTOp f g L zBar :=
    hmax.mem_of_tendsto_toWeakSpace_of_tendsto hz_succ_weak hu_lim hu_mem
  rw [mem_kktLpSet_iff]
  exact zero_mem_pdhgKKTOp_iff.mp h0_mem

private theorem weak_convergence_aux
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} [Fact (StrictParamCond L τ σ θ)]
    (hkkt_ne : (kktSet f g L).Nonempty)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) :
    ∃ xStar : H, ∃ yStar : G, IsKKTPoint f g L xStar yStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (H × G) (x k, y k)) atTop
        (𝓝 (toWeakSpace ℝ (H × G) (xStar, yStar))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ G (y k)) atTop (𝓝 (toWeakSpace ℝ G yStar)) := by
  have hstrict : StrictParamCond L τ σ θ := Fact.out
  let C : Set (PDHGVec L τ σ θ) := {z | IsKKTPoint f g L z.toLp.ofLp.1 z.toLp.ofLp.2}
  let u : ℕ → PDHGVec L τ σ θ := fun k ↦ ⟨WithLp.toLp 2 (x k, y k)⟩
  have hC_ne : C.Nonempty := by
    obtain ⟨⟨x₀, y₀⟩, h₀⟩ := hkkt_ne
    exact ⟨⟨WithLp.toLp 2 (x₀, y₀)⟩, h₀⟩
  have hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ ‖u k - z‖) atTop (𝓝 l) := by
    intro z hz
    obtain ⟨l, _, hl⟩ := tendsto_pdhgNorm_sub_of_strictParamCond L hf_prop hf_conv hf_lsc
      hg_prop hg_conv hg_lsc hstrict hz hseq
    refine ⟨l, hl.congr fun k ↦ ?_⟩
    rw [norm_pdhgVec_eq]
    congr 1
  have hsub : Optimization.weakSeqClusterSet u ⊆ C := by
    intro zBar ⟨φ, hφ, hlim_φ⟩
    have hlim_lp :
        Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × G)) (WithLp.toLp 2 (x (φ k), y (φ k))))
          atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) zBar.toLp)) :=
      (tendsto_toWeakSpace_pdhgVec_iff L τ σ θ).mp hlim_φ
    exact weakSeqClusterSet_subset_kktLpSet L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
      hstrict hkkt_ne hseq ⟨φ, hφ, hlim_lp⟩
  obtain ⟨uStar, ⟨huStar_mem, huStar_lim⟩, _⟩ :=
    Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub hC_ne hlim hsub
  refine ⟨uStar.toLp.ofLp.1, uStar.toLp.ofLp.2, huStar_mem, ?_⟩
  have hlim_lp : Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × G)) (WithLp.toLp 2 (x k, y k)))
      atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) uStar.toLp)) :=
    (tendsto_toWeakSpace_pdhgVec_iff L τ σ θ).mp huStar_lim
  have hlim_prod : Tendsto (fun k ↦ toWeakSpace ℝ (H × G) (x k, y k))
      atTop (𝓝 (toWeakSpace ℝ (H × G) uStar.toLp.ofLp)) :=
    (tendsto_toWeakSpace_prodLp_iff_prod
      (z := fun k ↦ WithLp.toLp 2 (x k, y k)) (zStar := uStar.toLp)).mp hlim_lp
  exact ⟨hlim_prod, tendsto_toWeakSpace_prod_iff.mp hlim_prod⟩

/-- **Weak sequential convergence of the Chambolle--Pock method**: under `StrictParamCond L τ σ
θ` (`0 < θ ≤ 1` and
`τ σ ‖L‖^2 < 4 θ (2 - θ) / (1 - 2 θ + 9 θ^2 - 4 θ^3)`), any Chambolle--Pock sequence `(x^k, y^k)`
converges weakly in `H × G` (and componentwise in `H` and `G`) to a KKT point `(xStar, yStar)`. -/
theorem weak_convergence_chambollePock
    {f : H → EReal} {g : G → EReal} (L : H →L[ℝ] G)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : G × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    {τ σ θ : ℝ} (hstrict : StrictParamCond L τ σ θ)
    (hkkt_ne : (kktSet f g L).Nonempty)
    {x : ℕ → H} {y : ℕ → G} (hseq : IsChambollePockSeq f g L τ σ θ x y) :
    ∃ xStar : H, ∃ yStar : G, IsKKTPoint f g L xStar yStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (H × G) (x k, y k)) atTop
        (𝓝 (toWeakSpace ℝ (H × G) (xStar, yStar))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ G (y k)) atTop (𝓝 (toWeakSpace ℝ G yStar)) :=
  @weak_convergence_aux H G _ _ _ _ _ _ f g L hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc
    τ σ θ ⟨hstrict⟩ hkkt_ne x y hseq

end WeakConvergence

/-! ### Non-Vacuity Witness in the Small-`θ` Regime -/

section NonVacuityWitness

/-- Non-degenerate intended-domain witness on the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ` in the novel regime `θ = 1 / 2` with `L ≠ 0` and nontrivial
initial point `x 0 ≠ 0`, verifying joint consistency of `StrictParamCond`, `IsKKTPoint`,
`IsChambollePockSeq`, `ergodic_dualityGap_isBigO`, and `weak_convergence_chambollePock`. -/
theorem chambollePock_quadratic_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let f : H → EReal := fun u ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun v ↦ ((‖v‖ ^ 2 / 2 : ℝ) : EReal)
    let L : H →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
    let z : ℕ → H × ℝ := chambollePockIter f g L 1 1 (1 / 2) (lp.single 2 0 (1 : ℝ), 0)
    let x : ℕ → H := fun k ↦ (z k).1
    let y : ℕ → ℝ := fun k ↦ (z k).2
    x 0 ≠ 0 ∧ L ≠ 0 ∧ StrictParamCond L 1 1 (1 / 2) ∧ IsKKTPoint f g L 0 0 ∧
      Asymptotics.IsBigO atTop
        (fun k ↦ realDualityGap f g L 0 0 (ergodicAvg x k) (ergodicAvg y k))
        (fun k : ℕ ↦ (k : ℝ)⁻¹) ∧
      ∃ (xStar : H) (yStar : ℝ), IsKKTPoint f g L xStar yStar ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (H × ℝ) (x k, y k)) atTop
          (𝓝 (toWeakSpace ℝ (H × ℝ) (xStar, yStar))) := by
  intro H f g L z x y
  have hLu : ∀ u : H, L u = u 0 := fun _ ↦ rfl
  have hx0 : L (lp.single 2 0 (1 : ℝ)) = 1 := by
    rw [hLu]
    exact lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have hx_init : x 0 ≠ 0 := by
    intro h
    have h0 : L (x 0) = 0 := by rw [h, map_zero]
    exact one_ne_zero (hx0.symm.trans h0)
  have hL_ne : L ≠ 0 := fun h ↦ by simp [h] at hx0
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun u ↦ by
    rw [hLu]
    simpa using lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) u 0
  have hstrict : StrictParamCond L 1 1 (1 / 2) := by
    rw [strictParamCond_def, paramDenominator_def]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    have hnorm_sq : ‖L‖ ^ 2 ≤ 1 := by
      have hnn : 0 ≤ ‖L‖ := norm_nonneg L
      nlinarith
    have hden : (0 : ℝ) < 1 - 2 * (1 / 2) + 9 * (1 / 2) ^ 2 - 4 * (1 / 2) ^ 3 := by norm_num
    rw [lt_div_iff₀ hden]
    nlinarith
  have hf_sub0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) f 0 :=
    (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun u : H ↦ ‖u‖ ^ 2 / 2)).mpr
      fun u ↦ by simpa using (by positivity : (0 : ℝ) ≤ ‖u‖ ^ 2 / 2)
  have hg_sub0 : (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) g 0 :=
    (TauCeti.mem_subdifferential_coe_iff (innerₗ ℝ) (fun v : ℝ ↦ ‖v‖ ^ 2 / 2)).mpr
      fun v ↦ by simpa using (by positivity : (0 : ℝ) ≤ ‖v‖ ^ 2 / 2)
  have hgStar_sub0 : (0 : ℝ) ∈
      TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) g) 0 := by
    have hflip := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
      (innerₗ ℝ) hg_sub0
    rw [TauCeti.mem_subdifferential_iff] at hflip ⊢
    rcases hflip with ⟨hbot, htop, hineq⟩
    refine ⟨hbot, htop, fun v ↦ ?_⟩
    simpa [real_inner_comm] using hineq v
  have hkkt : IsKKTPoint f g L 0 0 := by
    rw [isKKTPoint_iff]
    refine ⟨?_, ?_⟩
    · simpa using hf_sub0
    · simpa using hgStar_sub0
  have hseq : IsChambollePockSeq f g L 1 1 (1 / 2) x y :=
    (isChambollePockSeq_iff_eq_iter f g L 1 1 (1 / 2) x y).mpr fun _ ↦ rfl
  have hgap := ergodic_dualityGap_isBigO L
    (TauCeti.isProper_half_norm_sq (H := H))
    (TauCeti.convex_epigraph_half_norm_sq (H := H))
    (TauCeti.lowerSemicontinuous_half_norm_sq (H := H))
    (TauCeti.isProper_half_norm_sq (H := ℝ))
    (TauCeti.convex_epigraph_half_norm_sq (H := ℝ))
    (TauCeti.lowerSemicontinuous_half_norm_sq (H := ℝ))
    hstrict.paramCond hkkt hseq
  obtain ⟨xStar, yStar, hkkt', hweak, -⟩ := weak_convergence_chambollePock L
    (TauCeti.isProper_half_norm_sq (H := H))
    (TauCeti.convex_epigraph_half_norm_sq (H := H))
    (TauCeti.lowerSemicontinuous_half_norm_sq (H := H))
    (TauCeti.isProper_half_norm_sq (H := ℝ))
    (TauCeti.convex_epigraph_half_norm_sq (H := ℝ))
    (TauCeti.lowerSemicontinuous_half_norm_sq (H := ℝ))
    hstrict ⟨(0, 0), hkkt⟩ hseq
  exact ⟨hx_init, hL_ne, hstrict, hkkt, hgap, ⟨xStar, yStar, hkkt', hweak⟩⟩

end NonVacuityWitness

end Papers.arxiv_2604_06423

end

end
