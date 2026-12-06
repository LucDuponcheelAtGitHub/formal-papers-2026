module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Kontogiannis, Vasilis Pollatos,
   Panayotis Mertikopoulos, Ioannis Panageas, "Efficient Swap Regret Minimization in
   Combinatorial Bandits", arXiv:2602.02087 (v1), https://arxiv.org/abs/2602.02087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02087.ComBCPExternal
public import Papers.arxiv_2602_02087.ComBCPCounterexample

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# `Swap-ComBCP` No-Swap-Regret Theorem and Unconditional $m$-Set / Anytime Corollaries

This module completes the formalization of `Swap-ComBCP` (building on
`Papers.arxiv_2602_02087.ComBCPExternal` and `Papers.arxiv_2602_02087.ComBCPCounterexample`)
for Kontogiannis, Pollatos, Mertikopoulos, and Panageas, *Efficient Swap Regret Minimization in
Combinatorial Bandits* (`arXiv:2602.02087v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02087.swapComBCP_g`, `Papers.arxiv_2602_02087.swapComBCPH`,
  `Papers.arxiv_2602_02087.swapComBCPK`, `Papers.arxiv_2602_02087.swapComBCPOfHorizon`:
  horizon-dependent scaling parameter $g(m,d) = 3 d^3 m^{3/2} \log d$, meta-day base $H$, scale
  count $K$, and instantiated `Swap-ComBCP` learner.
- `Papers.arxiv_2602_02087.swapComBCP_combSwapRegret_le_explicit`,
  `Papers.arxiv_2602_02087.swapComBCP_noSwapRegret`: explicit and $45 T \log(d \log T) /
  \log T$ swap-regret guarantees for `Swap-ComBCP` (`thm: swap_lazy_comband_combcp`).
- `Papers.arxiv_2602_02087.mSetTwoApproxSpanner`,
  `Papers.arxiv_2602_02087.swapComBCP_mSet_noSwapRegret`,
  `Papers.arxiv_2602_02087.swapComBCP_mSet_anytime`: unconditional fixed-horizon and anytime
  Doubling Trick swap-regret guarantees on $m$-sets $\binom{[d]}{m}$ (`lem:anytime_`).

## Source correspondence

- `main_result.tex:8–12, 17–21` & `appendix.tex:632–663`:
  `swapComBCP_combSwapRegret_le_explicit`, `swapComBCP_noSwapRegret`,
  `swapComBCP_mSet_noSwapRegret`, `swapComBCP_mSet_anytime`.

## Formalization Notes

- As established in `SpectralVariance.lean`
  (`exists_uniformCombActionSet_spanner_minEigenvalue_lt`) and `ComBCPCounterexample.lean`
  (`exists_uniformCombActionSet_john_inv_dim_not_mem_polytope`), the spanner minimum-eigenvalue
  bound $1 / (4 d^3)$ requires the John-type condition
  $\exists \mu', 1/d \le \lambda_{\min}(\Sigma(\mu'))$, and Algorithm 2's initialization
  $q_0 = [1/d, \dots, 1/d]$ requires $q_0 \in \mathcal{P}$; both are included in
  `swapComBCP_noSwapRegret`, and discharged unconditionally for $m$-sets in
  `swapComBCP_mSet_noSwapRegret` and `swapComBCP_mSet_anytime`.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2602_02087

/-- Per-interval external-regret scaling factor $g(m, d) = 3 d^3 m^{3/2} \log d$ of
`Swap-ComBCP` (`appendix.tex:639`). -/
@[nolint defsWithUnderscore]
noncomputable def swapComBCP_g (m d : ℕ) : ℝ :=
  3 * (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ)

/-- Unfolding formula for `swapComBCP_g`. -/
theorem swapComBCP_g_def (m d : ℕ) :
    swapComBCP_g m d = 3 * (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ) := by
  rfl

/-- Meta-day base parameter $H = \max(2, \lfloor \lfloor \log T \rfloor^3 g(m, d)^3 \rfloor)$
of `Swap-ComBCP`. -/
@[nolint defsWithUnderscore]
noncomputable def swapComBCPH (T m d : ℕ) : ℕ :=
  max 2 (Nat.floor ((Nat.floor (Real.log (T : ℝ)) : ℝ) ^ 3 * (swapComBCP_g m d) ^ 3))

/-- Unfolding formula for `swapComBCPH`. -/
theorem swapComBCPH_def (T m d : ℕ) :
    swapComBCPH T m d =
      max 2 (Nat.floor ((Nat.floor (Real.log (T : ℝ)) : ℝ) ^ 3 * (swapComBCP_g m d) ^ 3)) := by
  rfl

/-- Lower bound `2 ≤ swapComBCPH T m d`. -/
theorem two_le_swapComBCPH (T m d : ℕ) : 2 ≤ swapComBCPH T m d :=
  le_max_left _ _

/-- Lower bound `1 ≤ swapComBCPH T m d`. -/
theorem one_le_swapComBCPH (T m d : ℕ) : 1 ≤ swapComBCPH T m d :=
  le_trans (by decide : 1 ≤ 2) (two_le_swapComBCPH T m d)

/-- Number of scales $K = \max(1, \lfloor \log T / \log H \rfloor)$ of `Swap-ComBCP`. -/
@[nolint defsWithUnderscore]
noncomputable def swapComBCPK (T H : ℕ) : ℕ :=
  max 1 (Nat.floor (Real.log (T : ℝ) / Real.log (H : ℝ)))

/-- Unfolding formula for `swapComBCPK`. -/
theorem swapComBCPK_def (T H : ℕ) :
    swapComBCPK T H = max 1 (Nat.floor (Real.log (T : ℝ) / Real.log (H : ℝ))) := by
  rfl

/-- Lower bound `1 ≤ swapComBCPK T H`. -/
theorem one_le_swapComBCPK (T H : ℕ) : 1 ≤ swapComBCPK T H :=
  le_max_left _ _

/-- `Swap-ComBCP` learner instantiated with horizon-dependent parameters
`H = swapComBCPH T m d` and `K = swapComBCPK T H`. -/
@[nolint defsWithUnderscore]
noncomputable def swapComBCPOfHorizon {d : ℕ} (m : ℕ) {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d)
    (T : ℕ) {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    BanditLearner A T :=
  let H := swapComBCPH T m d
  let K := swapComBCPK T H
  swapComBCP (m := m) hd T K H (one_le_swapComBCPK T H) (one_le_swapComBCPH T m d)
    hb hspan decomp proj

/-- Unfolding formula for `swapComBCPOfHorizon`. -/
theorem swapComBCPOfHorizon_def {d : ℕ} (m : ℕ) {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d)
    (T : ℕ) {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    swapComBCPOfHorizon m hd T hb hspan decomp proj =
      swapComBCP (m := m) hd T (swapComBCPK T (swapComBCPH T m d)) (swapComBCPH T m d)
        (one_le_swapComBCPK T (swapComBCPH T m d)) (one_le_swapComBCPH T m d)
        hb hspan decomp proj := by
  rfl

private theorem twelve_le_swapComBCP_g {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d) :
    12 ≤ swapComBCP_g m d := by
  rw [swapComBCP_g_def]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogd : (1 : ℝ) / 2 ≤ Real.log (d : ℝ) :=
    (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hd2)
  have hm32 : 1 ≤ (m : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hm1 (by norm_num)
  have hd8 : (8 : ℝ) ≤ (d : ℝ) ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hd2 3
  have hm_prod : 8 ≤ (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) := by nlinarith
  nlinarith

private theorem real_log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hlog_x : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq, ← sq, Real.log_pow]
    norm_num
  have hlog_s : Real.log (Real.sqrt x) = Real.log (Real.sqrt x / 2) + Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]
    ring_nf
  have hle := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 2 by linarith)
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith

private theorem real_log_three_le : Real.log 3 ≤ (10 : ℝ) / 9 := by
  have he : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hdiv : Real.log (3 / Real.exp 1) ≤ 3 / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by norm_num) (Real.exp_pos 1))
  rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at hdiv
  have hinv : 3 / Real.exp 1 ≤ (10 : ℝ) / 9 := by
    rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  linarith

private theorem one_lt_log_three_le {T : ℕ} (hT : 3 ≤ T) : 1 < Real.log (T : ℝ) :=
  have h3 : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) (by exact_mod_cast hT))

/-- Explicit swap-regret bound $(2.1 + 6 \log \log T + 6 \log g) T / \log T$ of `Swap-ComBCP`
(`appendix.tex:659`) for all $T \ge 3$ and $d \ge 2$. -/
theorem swapComBCP_combSwapRegret_le_explicit {d m T : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) (hd : 2 ≤ d) (hT : 3 ≤ T)
    {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner 2 (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hjohn : ∃ μ' : PMF A,
      1 / (d : ℝ) ≤ minEigenvalue (le_trans (by decide : 1 ≤ 2) hd)
        (isHermitian_coOccurrenceMatrix μ'))
    (hq₀_mem : (fun _ : Fin d ↦ (d : ℝ)⁻¹) ∈ scaledActionPolytope m A)
    (decomp : (Fin d → ℝ) → PMF A) (hdecomp : IsPolytopeDecomp m A decomp)
    (proj : (Fin d → ℝ) → (Fin d → ℝ)) (hproj : IsPolytopeKLProj m A proj)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    let hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
    combSwapRegret hA.nonempty
        (swapComBCPOfHorizon m hd1 T hb hspan decomp proj) R ≤
      (21 / 10 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBCP_g m d)) *
        (T : ℝ) / Real.log (T : ℝ) := by
  intro hd1
  dsimp only [swapComBCPOfHorizon]
  let H := swapComBCPH T m d
  let K := swapComBCPK T H
  have hg12 : 12 ≤ swapComBCP_g m d := twelve_le_swapComBCP_g hA.one_le hd
  have hg_pos : 0 < swapComBCP_g m d := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT1 : 1 < Real.log (T : ℝ) := one_lt_log_three_le hT
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_trans zero_lt_one hlogT1
  let fT : ℕ := Nat.floor (Real.log (T : ℝ))
  have hfT1 : 1 ≤ fT := Nat.le_floor (by simpa using hlogT1.le)
  have hfT_pos : (0 : ℝ) < (fT : ℝ) := by exact_mod_cast hfT1
  have hfT_le : (fT : ℝ) ≤ Real.log (T : ℝ) := Nat.floor_le hlogT_pos.le
  have hhalf_logT : Real.log (T : ℝ) / 2 ≤ (fT : ℝ) := by
    rcases lt_or_ge (Real.log (T : ℝ)) 2 with hlt2 | hge2
    · have : fT = 1 := by
        apply le_antisymm _ hfT1
        exact Nat.le_of_lt_succ (Nat.floor_lt hlogT_pos.le |>.mpr (by exact_mod_cast hlt2))
      rw [this]; norm_num; linarith
    · linarith [Nat.lt_floor_add_one (Real.log (T : ℝ))]
  let u : ℝ := (fT : ℝ) * swapComBCP_g m d
  have hu12 : 12 ≤ u := by nlinarith [show (1 : ℝ) ≤ (fT : ℝ) from by exact_mod_cast hfT1]
  have hu3 : 1728 ≤ u ^ 3 := by
    calc (1728 : ℝ) = (12 : ℝ) ^ 3 := by norm_num
      _ ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu12 3
  have hu3_eq : u ^ 3 = (fT : ℝ) ^ 3 * (swapComBCP_g m d) ^ 3 := by dsimp [u]; ring
  have hH_ge : 1728 ≤ H := by
    dsimp [H, swapComBCPH]
    rw [← hu3_eq]
    exact le_trans (Nat.le_floor hu3) (le_max_right 2 _)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hH_eq : H = Nat.floor (u ^ 3) := by
    dsimp [H, swapComBCPH]
    rw [← hu3_eq]
    exact max_eq_right (le_trans (by decide : 2 ≤ 1728) (Nat.le_floor hu3))
  have hH_le_u3 : (H : ℝ) ≤ u ^ 3 := by rw [hH_eq]; exact Nat.floor_le (by positivity)
  have hH_gt : (1727 / 1728 : ℝ) * u ^ 3 ≤ (H : ℝ) := by
    have h1 : u ^ 3 - 1 < (H : ℝ) := by rw [hH_eq]; linarith [Nat.lt_floor_add_one (u ^ 3)]
    nlinarith
  have hH_le_full : (H : ℝ) ≤ (Real.log (T : ℝ)) ^ 3 * (swapComBCP_g m d) ^ 3 := by
    have hu_le : u ≤ Real.log (T : ℝ) * swapComBCP_g m d :=
      mul_le_mul_of_nonneg_right hfT_le hg_pos.le
    exact hH_le_u3.trans (by
      calc u ^ 3 ≤ (Real.log (T : ℝ) * swapComBCP_g m d) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hu_le 3
        _ = (Real.log (T : ℝ)) ^ 3 * (swapComBCP_g m d) ^ 3 := by ring)
  have hlogH_pos : 0 < Real.log (H : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hlogH_le :
      Real.log (H : ℝ) ≤
        3 * Real.log (Real.log (T : ℝ)) + 3 * Real.log (swapComBCP_g m d) := by
    calc Real.log (H : ℝ)
        ≤ Real.log ((Real.log (T : ℝ)) ^ 3 * (swapComBCP_g m d) ^ 3) :=
          Real.log_le_log hH_pos hH_le_full
      _ = Real.log ((Real.log (T : ℝ)) ^ 3) + Real.log ((swapComBCP_g m d) ^ 3) :=
          Real.log_mul (pow_ne_zero 3 hlogT_pos.ne') (pow_ne_zero 3 hg_pos.ne')
      _ = 3 * Real.log (Real.log (T : ℝ)) + 3 * Real.log (swapComBCP_g m d) := by
          rw [Real.log_pow, Real.log_pow]; push_cast; ring
  have hc_u_le_H13 : (1727 / 1728 : ℝ) * u ≤ (H : ℝ) ^ ((1 : ℝ) / 3) := by
    have hcube : ((1727 / 1728 : ℝ) * u) ^ 3 ≤ (H : ℝ) := by
      have hc_pow : ((1727 / 1728 : ℝ) ^ 3 : ℝ) ≤ 1727 / 1728 := by norm_num
      calc ((1727 / 1728 : ℝ) * u) ^ 3 = (1727 / 1728 : ℝ) ^ 3 * u ^ 3 := by ring
        _ ≤ (1727 / 1728 : ℝ) * u ^ 3 := mul_le_mul_of_nonneg_right hc_pow (by positivity)
        _ ≤ (H : ℝ) := hH_gt
    have hpow : (((1727 / 1728 : ℝ) * u) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (H : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hcube (by norm_num)
    have hcancel : (((1727 / 1728 : ℝ) * u) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) =
        (1727 / 1728 : ℝ) * u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hH13_pos : (0 : ℝ) < (H : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hH_pos _
  have hg_div_H13 : swapComBCP_g m d / (H : ℝ) ^ ((1 : ℝ) / 3) ≤ (1728 / 1727 : ℝ) / (fT : ℝ) := by
    rw [div_le_div_iff₀ hH13_pos hfT_pos]
    calc swapComBCP_g m d * (fT : ℝ)
        = (1728 / 1727 : ℝ) * ((1727 / 1728 : ℝ) * u) := by dsimp [u]; ring
      _ ≤ (1728 / 1727 : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hc_u_le_H13 (by norm_num)
  by_cases hratio : Real.log (T : ℝ) / Real.log (H : ℝ) < 2
  · have hT_lt_logH : (T : ℝ) ≤ 2 * Real.log (H : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by
      have h1 : 1 ≤ 2 * Real.log (H : ℝ) / Real.log (T : ℝ) :=
        (one_le_div hlogT_pos).mpr (by rw [div_lt_iff₀ hlogH_pos] at hratio; linarith)
      calc (T : ℝ) = 1 * (T : ℝ) := (one_mul _).symm
        _ ≤ (2 * Real.log (H : ℝ) / Real.log (T : ℝ)) * (T : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hT_pos.le
        _ = 2 * Real.log (H : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by ring
    calc combSwapRegret hA.nonempty (swapComBCP (m := m) hd1 T K H _ _ hb hspan decomp proj) R
        ≤ (T : ℝ) := combSwapRegret_le_horizon hA.nonempty _ hR
      _ ≤ 2 * Real.log (H : ℝ) * (T : ℝ) / Real.log (T : ℝ) := hT_lt_logH
      _ ≤ (21 / 10 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBCP_g m d)) *
            (T : ℝ) / Real.log (T : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hT_pos.le)
            hlogT_pos.le
          linarith
  · push Not at hratio
    have hK_eq : K = Nat.floor (Real.log (T : ℝ) / Real.log (H : ℝ)) := by
      dsimp [K, swapComBCPK]; exact max_eq_right (Nat.le_floor (by linarith))
    have hK2 : 2 ≤ K := by rw [hK_eq]; exact Nat.le_floor hratio
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hHK_le_T : (H : ℝ) ^ K ≤ (T : ℝ) := by
      have hK_le_ratio : (K : ℝ) ≤ Real.log (T : ℝ) / Real.log (H : ℝ) := by
        rw [hK_eq]; exact Nat.floor_le (by positivity)
      have hmul : (K : ℝ) * Real.log (H : ℝ) ≤ Real.log (T : ℝ) :=
        (le_div_iff₀ hlogH_pos).mp hK_le_ratio
      rw [← Real.log_le_log_iff (pow_pos hH_pos K) hT_pos, Real.log_pow]
      exact hmul
    have hH_K1_le : (H : ℝ) ^ (K - 1) ≤ (T : ℝ) / (H : ℝ) := by
      rw [le_div_iff₀ hH_pos, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]
      exact hHK_le_T
    let μ := spannerUniformPMF hd1 hb hspan
    let γ : ℝ := (H : ℝ) ^ (-(1 : ℝ) / 3)
    let hγ0 : 0 ≤ γ := Real.rpow_nonneg (Nat.cast_nonneg H) _
    let hγ1 : γ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (one_le_swapComBCPH T m d))
        (by norm_num)
    let η : Fin K → ℝ :=
      fun j ↦ ((d : ℝ) ^ 3 * Real.sqrt (m : ℝ) * (H : ℝ) ^ j.1 * (H : ℝ) ^ ((2 : ℝ) / 3))⁻¹
    let scaleAlg := lazyComBCPScaleAlg (H := H) (fun _ ↦ (d : ℝ)⁻¹) μ hγ0 hγ1 η decomp proj
    have hswap_eq :
        swapComBCP (m := m) hd1 T K H (one_le_swapComBCPK T H) (one_le_swapComBCPH T m d)
          hb hspan decomp proj =
        multiScaleMasterLearner T K H (one_le_swapComBCPK T H) (one_le_swapComBCPH T m d)
          scaleAlg := by
      rw [swapComBCP_def, swapComBCPLearner_eq_multiScaleMasterLearner]
    rw [hswap_eq]
    have hdecomp := multiScale_combSwapRegret_le_of_interval_bound hA.nonempty
      (one_le_swapComBCPK T H) (one_le_swapComBCPH T m d) (two_le_swapComBCPH T m d)
      scaleAlg hR hg_pos.le
      (fun k _ l _ ↦ by
        calc lazyIntervalExternalRegret hA.nonempty T K H _ _ scaleAlg k l R
            ≤ 3 * (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) ^ 3 *
                (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ) :=
              thm_combcp_no_regret hA hd (one_le_swapComBCPK T H) (one_le_swapComBCPH T m d)
                hb hspan hjohn hq₀_mem decomp hdecomp proj hproj hR k l
          _ = swapComBCP_g m d * (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) := by
              rw [swapComBCP_g_def]; ring)
    have hterm12 :
        (T : ℝ) * swapComBCP_g m d / (H : ℝ) ^ ((1 : ℝ) / 3) +
            2 * swapComBCP_g m d * (H : ℝ) ^ (K - 1) / ((K : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3)) ≤
          21 / 10 * (T : ℝ) / Real.log (T : ℝ) := by
      have hterm2_le :
          2 * swapComBCP_g m d * (H : ℝ) ^ (K - 1) / ((K : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3)) ≤
            (1 / 1728 : ℝ) * ((T : ℝ) * (swapComBCP_g m d / (H : ℝ) ^ ((1 : ℝ) / 3))) := by
        have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
        have hH_ge_real : (1728 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge
        calc 2 * swapComBCP_g m d * (H : ℝ) ^ (K - 1) / ((K : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3))
            ≤ 2 * swapComBCP_g m d * ((T : ℝ) / (H : ℝ)) / (2 * (H : ℝ) ^ ((1 : ℝ) / 3)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hH_K1_le (by positivity))
                (by positivity) (mul_le_mul_of_nonneg_right hK_ge2 hH13_pos.le)
          _ = (1 / (H : ℝ)) * ((T : ℝ) * (swapComBCP_g m d / (H : ℝ) ^ ((1 : ℝ) / 3))) := by
              field_simp [hH_pos.ne', hH13_pos.ne']
          _ ≤ (1 / 1728 : ℝ) * ((T : ℝ) * (swapComBCP_g m d / (H : ℝ) ^ ((1 : ℝ) / 3))) :=
              mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hH_ge_real)
                (by positivity)
      calc (T : ℝ) * swapComBCP_g m d / (H : ℝ) ^ ((1 : ℝ) / 3) +
              2 * swapComBCP_g m d * (H : ℝ) ^ (K - 1) / ((K : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3))
          ≤ (1729 / 1728 : ℝ) * ((T : ℝ) * (swapComBCP_g m d / (H : ℝ) ^ ((1 : ℝ) / 3))) := by
            linarith [show (T : ℝ) * swapComBCP_g m d / (H : ℝ) ^ ((1 : ℝ) / 3) =
              (T : ℝ) * (swapComBCP_g m d / (H : ℝ) ^ ((1 : ℝ) / 3)) from by ring]
        _ ≤ (1729 / 1728 : ℝ) * ((T : ℝ) * ((1728 / 1727 : ℝ) / (fT : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_div_H13 hT_pos.le)
              (by norm_num)
        _ = (1729 / 1727 : ℝ) * ((T : ℝ) / (fT : ℝ)) := by ring
        _ ≤ (1729 / 1727 : ℝ) * (2 * (T : ℝ) / Real.log (T : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [div_le_div_iff₀ hfT_pos hlogT_pos]
            nlinarith [hhalf_logT]
        _ ≤ 21 / 10 * (T : ℝ) / Real.log (T : ℝ) := by
            have hfrac_nn : 0 ≤ (T : ℝ) / Real.log (T : ℝ) := div_nonneg hT_pos.le hlogT_pos.le
            calc (1729 / 1727 : ℝ) * (2 * (T : ℝ) / Real.log (T : ℝ))
                = (3458 / 1727 : ℝ) * ((T : ℝ) / Real.log (T : ℝ)) := by ring
              _ ≤ (21 / 10 : ℝ) * ((T : ℝ) / Real.log (T : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by norm_num) hfrac_nn
              _ = 21 / 10 * (T : ℝ) / Real.log (T : ℝ) := by ring
    have hterm3 :
        (T : ℝ) / (K : ℝ) ≤
          (6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBCP_g m d)) *
            (T : ℝ) / Real.log (T : ℝ) := by
      have hK_ge_half : Real.log (T : ℝ) / (2 * Real.log (H : ℝ)) ≤ (K : ℝ) := by
        have h1 : Real.log (T : ℝ) / Real.log (H : ℝ) - 1 < (K : ℝ) := by
          rw [hK_eq]
          linarith [Nat.lt_floor_add_one (Real.log (T : ℝ) / Real.log (H : ℝ))]
        linarith [show Real.log (T : ℝ) / (2 * Real.log (H : ℝ)) =
          (Real.log (T : ℝ) / Real.log (H : ℝ)) / 2 from by ring]
      calc (T : ℝ) / (K : ℝ)
          ≤ (T : ℝ) / (Real.log (T : ℝ) / (2 * Real.log (H : ℝ))) :=
            div_le_div_of_nonneg_left hT_pos.le (div_pos hlogT_pos (by positivity)) hK_ge_half
        _ = 2 * Real.log (H : ℝ) * (T : ℝ) / Real.log (T : ℝ) := by
            field_simp [hlogT_pos.ne', hlogH_pos.ne']
        _ ≤ (6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBCP_g m d)) *
              (T : ℝ) / Real.log (T : ℝ) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hT_pos.le)
              hlogT_pos.le
            linarith
    calc combSwapRegret hA.nonempty (multiScaleMasterLearner T K H _ _ scaleAlg) R
        ≤ (T : ℝ) * swapComBCP_g m d / (H : ℝ) ^ ((1 : ℝ) / 3) +
            2 * swapComBCP_g m d * (H : ℝ) ^ (K - 1) / ((K : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 3)) +
            (T : ℝ) / (K : ℝ) := hdecomp
      _ ≤ 21 / 10 * (T : ℝ) / Real.log (T : ℝ) +
            (6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBCP_g m d)) *
              (T : ℝ) / Real.log (T : ℝ) := add_le_add hterm12 hterm3
      _ = (21 / 10 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBCP_g m d)) *
            (T : ℝ) / Real.log (T : ℝ) := by ring

/-- **Theorem 4.1 (`thm: swap_lazy_comband_combcp`)**: `Swap-ComBCP` achieves expected swap regret
at most $45 T \log(d \log T) / \log T$ for all $d \ge 2$, $1 \le m \le d$, and $T \ge 3$ under
John's condition `∃ μ', 1 / d ≤ λ_min(Σ(μ'))` and `q₀ = [1/d, ..., 1/d] ∈ P`. -/
theorem swapComBCP_noSwapRegret {d m T : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) (hd : 2 ≤ d) (hT : 3 ≤ T)
    {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner 2 (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hjohn : ∃ μ' : PMF A,
      1 / (d : ℝ) ≤ minEigenvalue (le_trans (by decide : 1 ≤ 2) hd)
        (isHermitian_coOccurrenceMatrix μ'))
    (hq₀_mem : (fun _ : Fin d ↦ (d : ℝ)⁻¹) ∈ scaledActionPolytope m A)
    (decomp : (Fin d → ℝ) → PMF A) (hdecomp : IsPolytopeDecomp m A decomp)
    (proj : (Fin d → ℝ) → (Fin d → ℝ)) (hproj : IsPolytopeKLProj m A proj)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    let hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
    let H := swapComBCPH T m d
    let K := swapComBCPK T H
    combSwapRegret hA.nonempty
        (swapComBCP (m := m) hd1 T K H (one_le_swapComBCPK T H) (one_le_swapComBCPH T m d)
          hb hspan decomp proj) R ≤
      45 * Real.log ((d : ℝ) * Real.log (T : ℝ)) * (T : ℝ) / Real.log (T : ℝ) := by
  intro hd1 H K
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT1 : 1 < Real.log (T : ℝ) := one_lt_log_three_le hT
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_trans zero_lt_one hlogT1
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_le_d : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hA.le_dim
  have hg12 : 12 ≤ swapComBCP_g m d := twelve_le_swapComBCP_g hA.one_le hd
  have hlogd_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  have hlog_logT_nonneg : 0 ≤ Real.log (Real.log (T : ℝ)) := Real.log_nonneg hlogT1.le
  have hm32_le : (m : ℝ) ^ ((3 : ℝ) / 2) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_d (by norm_num)
  have hg_le : swapComBCP_g m d ≤ 3 * (d : ℝ) ^ 5 := by
    rw [swapComBCP_g_def]
    have hlogd_le_sqrt : Real.log (d : ℝ) ≤ Real.sqrt (d : ℝ) := real_log_le_sqrt (by linarith)
    have hsqrt_rpow : (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (d : ℝ) = (d : ℝ) ^ (2 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
      norm_num
    have hm_mul : (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ) ≤
        (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (d : ℝ) :=
      mul_le_mul hm32_le hlogd_le_sqrt hlogd_nonneg (by positivity)
    calc 3 * (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ)
        = 3 * (d : ℝ) ^ 3 * ((m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ)) := by ring
      _ ≤ 3 * (d : ℝ) ^ 3 * ((d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_mul (by positivity)
      _ = 3 * (d : ℝ) ^ 5 := by rw [hsqrt_rpow]; ring
  have hlogg_le : Real.log (swapComBCP_g m d) ≤ (10 : ℝ) / 9 + 5 * Real.log (d : ℝ) := by
    calc Real.log (swapComBCP_g m d)
        ≤ Real.log (3 * (d : ℝ) ^ 5) := Real.log_le_log (by linarith) hg_le
      _ = Real.log 3 + Real.log ((d : ℝ) ^ 5) :=
          Real.log_mul (by norm_num) (pow_ne_zero 5 (by linarith))
      _ = Real.log 3 + 5 * Real.log (d : ℝ) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (10 : ℝ) / 9 + 5 * Real.log (d : ℝ) := by linarith [real_log_three_le]
  have h2_le : (2 : ℝ) ≤ (d : ℝ) * Real.log (T : ℝ) := by nlinarith
  have h69 : (69 : ℝ) / 100 ≤ Real.log ((d : ℝ) * Real.log (T : ℝ)) := by
    have hlog2_gt : (69 : ℝ) / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlog2_gt.le.trans (Real.log_le_log (by norm_num) h2_le)
  have hsum_logs : Real.log (Real.log (T : ℝ)) + Real.log (d : ℝ) =
      Real.log ((d : ℝ) * Real.log (T : ℝ)) := by
    rw [add_comm, ← Real.log_mul (by linarith) hlogT_pos.ne']
  have hcoeff :
      21 / 10 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBCP_g m d) ≤
        45 * Real.log ((d : ℝ) * Real.log (T : ℝ)) := by
    have h13 : 21 / 10 + 6 * ((10 : ℝ) / 9) ≤ 13 * Real.log ((d : ℝ) * Real.log (T : ℝ)) := by
      linarith
    have h30 : 6 * Real.log (Real.log (T : ℝ)) + 30 * Real.log (d : ℝ) ≤
        30 * Real.log ((d : ℝ) * Real.log (T : ℝ)) := by
      rw [← hsum_logs]; linarith
    have h6g : 6 * Real.log (swapComBCP_g m d) ≤ 6 * ((10 : ℝ) / 9) + 30 * Real.log (d : ℝ) := by
      linarith [hlogg_le]
    linarith
  calc combSwapRegret hA.nonempty (swapComBCP (m := m) hd1 T K H _ _ hb hspan decomp proj) R
      = combSwapRegret hA.nonempty (swapComBCPOfHorizon m hd1 T hb hspan decomp proj) R := by
        rw [swapComBCPOfHorizon_def]
    _ ≤ (21 / 10 + 6 * Real.log (Real.log (T : ℝ)) + 6 * Real.log (swapComBCP_g m d)) *
          (T : ℝ) / Real.log (T : ℝ) :=
        swapComBCP_combSwapRegret_le_explicit hA hd hT hb hspan hjohn hq₀_mem decomp hdecomp
          proj hproj hR
    _ ≤ (45 * Real.log ((d : ℝ) * Real.log (T : ℝ))) * (T : ℝ) / Real.log (T : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hT_pos.le) hlogT_pos.le
    _ = 45 * Real.log ((d : ℝ) * Real.log (T : ℝ)) * (T : ℝ) / Real.log (T : ℝ) := by ring

/-- Explicit $2$-approximate barycentric spanner for $m$-sets constructed via the
Awerbuch–Kleinberg algorithm with greedy linear maximization oracle `mSetLinearMaxOracle`. -/
@[nolint defsWithUnderscore]
noncomputable def mSetTwoApproxSpanner {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    Fin d → Fin d → ℝ :=
  Optimization.awerbuchKleinbergSpanner (mSetLinearMaxOracle hm hmd) 2

/-- Unfolding formula for `mSetTwoApproxSpanner`. -/
theorem mSetTwoApproxSpanner_def {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    mSetTwoApproxSpanner hm hmd =
      Optimization.awerbuchKleinbergSpanner (mSetLinearMaxOracle hm hmd) 2 := by
  rfl

/-- `mSetTwoApproxSpanner` is a $2$-approximate barycentric spanner of `mSetActions d m`. -/
theorem mSetTwoApproxSpanner_isApprox {d m : ℕ} (hm : 1 ≤ m) (hmd : m < d) :
    Optimization.IsApproxBarycentricSpanner 2 (mSetActions d m : Set (Fin d → ℝ))
      (mSetTwoApproxSpanner hm hmd.le) :=
  Optimization.awerbuchKleinbergSpanner_isApproxBarycentricSpanner
    (mSetLinearMaxOracle hm hmd.le) (span_mSetActions_eq_top (Or.inl ⟨hm, hmd⟩))
    (by norm_num : (1 : ℝ) < 2)

/-- Unconditional fixed-horizon swap-regret guarantee for `Swap-ComBCP` on $m$-sets
`mSetActions d m` ($2 \le d$, $1 \le m < d$, $T \ge 3$) using `mSetTwoApproxSpanner`. -/
theorem swapComBCP_mSet_noSwapRegret {d m T : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (hmd : m < d)
    (hT : 3 ≤ T)
    (decomp : (Fin d → ℝ) → PMF (mSetActions d m))
    (hdecomp : IsPolytopeDecomp m (mSetActions d m) decomp)
    (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (hproj : IsPolytopeKLProj m (mSetActions d m) proj)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq (mSetActions d m) R) :
    let hA := isUniformCombActionSet_mSetActions hm hmd.le
    combSwapRegret hA.nonempty
        (swapComBCPOfHorizon m (le_trans (by decide : 1 ≤ 2) hd) T
          (mSetTwoApproxSpanner_isApprox hm hmd) (span_mSetActions_eq_top (Or.inl ⟨hm, hmd⟩))
          decomp proj) R ≤
      45 * Real.log ((d : ℝ) * Real.log (T : ℝ)) * (T : ℝ) / Real.log (T : ℝ) := by
  intro hA
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
  have hjohn : ∃ μ' : PMF (mSetActions d m),
      1 / (d : ℝ) ≤ minEigenvalue hd1 (isHermitian_coOccurrenceMatrix μ') :=
    ⟨mSetUniformPMF hm hmd.le, minEigenvalue_mSetUniformPMF_ge hm hmd⟩
  have hq₀_mem := inv_dim_mem_scaledActionPolytope_mSetActions hm hmd.le
  rw [swapComBCPOfHorizon_def]
  exact swapComBCP_noSwapRegret hA hd hT (mSetTwoApproxSpanner_isApprox hm hmd)
    (span_mSetActions_eq_top (Or.inl ⟨hm, hmd⟩)) hjohn hq₀_mem decomp hdecomp proj hproj hR

/-- Unconditional horizon-free anytime Doubling Trick swap-regret guarantee for `Swap-ComBCP` on
$m$-sets `mSetActions d m` ($2 \le d$, $1 \le m < d$, $T \ge 3$). -/
theorem swapComBCP_mSet_anytime {d m T : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (hmd : m < d)
    (hT : 3 ≤ T)
    (decomp : (Fin d → ℝ) → PMF (mSetActions d m))
    (hdecomp : IsPolytopeDecomp m (mSetActions d m) decomp)
    (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (hproj : IsPolytopeKLProj m (mSetActions d m) proj)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq (mSetActions d m) R) :
    let hA := isUniformCombActionSet_mSetActions hm hmd.le
    let algFam : (N : ℕ) → BanditLearner (mSetActions d m) N := fun N ↦
      swapComBCPOfHorizon m (le_trans (by decide : 1 ≤ 2) hd) N
        (mSetTwoApproxSpanner_isApprox hm hmd) (span_mSetActions_eq_top (Or.inl ⟨hm, hmd⟩))
        decomp proj
    combSwapRegret hA.nonempty (doublingTrickLearner algFam T) R ≤
      doublingTrickRegretConst 45 3 * (T : ℝ) *
        Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) := by
  intro hA algFam
  exact combSwapRegret_doublingTrickLearner_le_explicit hA.nonempty hd (by norm_num) 3 algFam
    (fun N hN _ hRN ↦
      (swapComBCP_mSet_noSwapRegret hd hm hmd hN decomp hdecomp proj hproj hRN).trans_eq
        (by ring))
    hT hR

end Papers.arxiv_2602_02087
