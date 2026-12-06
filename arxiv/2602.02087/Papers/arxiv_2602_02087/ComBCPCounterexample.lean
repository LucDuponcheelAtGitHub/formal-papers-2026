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
public import Papers.arxiv_2602_02087.ComBandCore

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples for `Lazy-ComBCP` and `Lazy-ComBand` Source Discrepancies

This module formalizes explicit counterexamples to unrepaired source claims in Kontogiannis,
Pollatos, Mertikopoulos, and Panageas, *Efficient Swap Regret Minimization in Combinatorial
Bandits* (`arXiv:2602.02087v1`), under standard Lean axioms:

## Main declarations

- `Papers.arxiv_2602_02087.prop_combcp_counterexample`: explicit $\binom{[4]}{2}$
  counterexample with $H = 400^3$, $K = 2$, $T = H$, $k = 0$ ($k_{\mathrm{paper}} = 1$), $l = 0$,
  and $R_t = [0, 0, 0, 1]$, proving that for every valid `decomp`, `proj`, and optimal `Mstar`,
  the unrepaired Proposition 3.11 (`5-combcp.tex:122`) bound with $+\gamma H^{k-1}$ is strictly
  smaller than `lazyIntervalExternalRegret`.
- `Papers.arxiv_2602_02087.variance_step_appendix_counterexample`: explicit $\binom{[3]}{2}$
  counterexample to the intermediate quadratic-form inequality at `appendix.tex:468` and `827`.
- `Papers.arxiv_2602_02087.exists_uniformCombActionSet_john_inv_dim_not_mem_polytope`: explicit
  $d = 10, m = 4$ uniform combinatorial action set satisfying full span, $1$-approximate spanner
  existence, and John's condition $\exists \mu', 1/d \le \lambda_{\min}(\Sigma(\mu'))$ where
  Algorithm 2's unprojected initialization $[1/d, \dots, 1/d]$ lies strictly outside
  `scaledActionPolytope 4 A`.
- `Papers.arxiv_2602_02087.exists_isCombActionSet_one_card_gt_pow`: explicit $d = 2, m = 1$
  action set with $0 \in A$ and $|A| = 3 > 2^1$, witnessing the $m = 1$ edge case of
  `appendix.tex:916`.

## Source correspondence

- `5-combcp.tex:119–124`: `prop_combcp_counterexample`.
- `appendix.tex:468, 827`: `variance_step_appendix_counterexample`.
- `5-combcp.tex:9, 17` & `appendix.tex:916`:
  `exists_uniformCombActionSet_john_inv_dim_not_mem_polytope`,
  `exists_isCombActionSet_one_card_gt_pow`.

## Formalization Notes

- In `5-combcp.tex:122` (Proposition 3.11), `arXiv:2602.02087v1` writes
  the mixing penalty term as $+\gamma H^{k-1}$ instead of $+\gamma H^k$;
  `prop_combcp_counterexample` refutes the $+\gamma H^{k-1}$ bound on `mSetActions 4 2`.
- `exists_uniformCombActionSet_john_inv_dim_not_mem_polytope` shows that Algorithm 2's
  unprojected initialization $q_1 = [1/d, \dots, 1/d] \in \mathcal{P}$ (`5-combcp.tex:9, 17`)
  cannot be derived from full span, spanner existence, and John's eigenvalue condition alone.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2602_02087

private def mSetFourTwoSpanner : Fin 4 → Fin 4 → ℝ
  | 0 => ![1, 1, 0, 0]
  | 1 => ![0, 1, 1, 0]
  | 2 => ![0, 0, 1, 1]
  | 3 => ![1, 0, 1, 0]

private lemma mSetFourTwoSpanner_mem (j : Fin 4) :
    mSetFourTwoSpanner j ∈ mSetActions 4 2 := by
  rw [mem_mSetActions_iff]
  fin_cases j
  · refine ⟨{0, 1}, by decide, ?_⟩; ext i; fin_cases i <;> simp [mSetFourTwoSpanner]
  · refine ⟨{1, 2}, by decide, ?_⟩; ext i; fin_cases i <;> simp [mSetFourTwoSpanner]
  · refine ⟨{2, 3}, by decide, ?_⟩; ext i; fin_cases i <;> simp [mSetFourTwoSpanner]
  · refine ⟨{0, 2}, by decide, ?_⟩; ext i; fin_cases i <;> simp [mSetFourTwoSpanner]

private lemma mSetFourTwoSpanner_repr_lt {a b : Fin 4} (hab : a < b) :
    ∃ c : Fin 4 → ℝ, (∀ j, |c j| ≤ 1) ∧
      Optimization.barycentricSpannerMatrix mSetFourTwoSpanner *ᵥ c = mSetIndicator {a, b} := by
  fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
  · refine ⟨![1, 0, 0, 0], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext i; fin_cases i <;> simp [mSetFourTwoSpanner, Fin.sum_univ_four, mSetIndicator_apply]
  · refine ⟨![0, 0, 0, 1], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext i; fin_cases i <;> simp [mSetFourTwoSpanner, Fin.sum_univ_four, mSetIndicator_apply]
  · refine ⟨![1, -1, 1, 0], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext i; fin_cases i <;> simp [mSetFourTwoSpanner, Fin.sum_univ_four, mSetIndicator_apply]
  · refine ⟨![0, 1, 0, 0], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext i; fin_cases i <;> simp [mSetFourTwoSpanner, Fin.sum_univ_four, mSetIndicator_apply]
  · refine ⟨![1, 0, 1, -1], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext i; fin_cases i <;> simp [mSetFourTwoSpanner, Fin.sum_univ_four, mSetIndicator_apply]
  · refine ⟨![0, 0, 1, 0], fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext i; fin_cases i <;> simp [mSetFourTwoSpanner, Fin.sum_univ_four, mSetIndicator_apply]

private lemma mSetFourTwoSpanner_isOneApprox :
    Optimization.IsApproxBarycentricSpanner 1 (mSetActions 4 2 : Set (Fin 4 → ℝ))
      mSetFourTwoSpanner := by
  rw [Optimization.isApproxBarycentricSpanner_iff]
  refine ⟨fun j ↦ mSetFourTwoSpanner_mem j, fun x hx ↦ ?_⟩
  rcases mem_mSetActions_iff.mp hx with ⟨S, hScard, rfl⟩
  rcases Finset.card_eq_two.mp hScard with ⟨a, b, hab, rfl⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact mSetFourTwoSpanner_repr_lt hlt
  · rw [Finset.pair_comm]
    exact mSetFourTwoSpanner_repr_lt hgt

/-- **Counterexample to Proposition 3.11 (`prop: combcp_`) as stated in `5-combcp.tex:122`**:
on `mSetActions 4 2` ($d = 4$, $m = 2$) with $H = 400^3$, $K = 2$, $T = H$, $k = 0$
($k_{\mathrm{paper}} = 1$), $l = 0$, $R_t = [0, 0, 0, 1]$, spanner `mSetFourTwoSpanner`,
$\gamma = H^{-1/3}$, and $\eta_0 = (64 \sqrt{2} H^{2/3})^{-1}$, for **every** valid `decomp`,
**every** `proj`, and **every** optimal hindsight action `Mstar`, the unrepaired bound with
$+\gamma H^{k-1}$ (`γ * (H : ℝ) ^ k.1`) is strictly smaller than `lazyIntervalExternalRegret`. -/
theorem prop_combcp_counterexample :
    ∃ (A : Finset (Fin 4 → ℝ)) (b : Fin 4 → Fin 4 → ℝ)
      (_hb₁ : Optimization.IsApproxBarycentricSpanner 1 (A : Set (Fin 4 → ℝ)) b)
      (hb₂ : Optimization.IsApproxBarycentricSpanner 2 (A : Set (Fin 4 → ℝ)) b)
      (hspan : Submodule.span ℝ (A : Set (Fin 4 → ℝ)) = ⊤)
      (hA : IsUniformCombActionSet 2 A)
      (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
      (k : Fin K) (l : ℕ) (R : Fin T → Fin 4 → ℝ),
      IsValidRewardSeq A R ∧
      k.1 + 1 < K ∧
      l < numIntervals T H (k.1 + 1) ∧
      (fun _ : Fin 4 ↦ (4 : ℝ)⁻¹) ∈ scaledActionPolytope 2 A ∧
      ∀ {decomp : (Fin 4 → ℝ) → PMF A} (_hdecomp : IsPolytopeDecomp 2 A decomp)
        {proj : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (_hproj : IsPolytopeKLProj 2 A proj)
        {Mstar : Fin 4 → ℝ} (_hMstar : Mstar ∈ A),
        (∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar) =
          A.sup' hA.nonempty
            (fun M ↦ ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M) →
        let qstar : Fin 4 → ℝ := (2 : ℝ)⁻¹ • Mstar
        let q₀ : Fin 4 → ℝ := fun _ ↦ (4 : ℝ)⁻¹
        let γ : ℝ := (H : ℝ) ^ (-(1 : ℝ) / 3)
        let hγ0 : 0 ≤ γ := Real.rpow_nonneg (Nat.cast_nonneg H) _
        let hγ1 : γ ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hH) (by norm_num)
        let η : Fin K → ℝ :=
          fun j ↦ ((4 : ℝ) ^ 3 * Real.sqrt 2 * (H : ℝ) ^ j.1 * (H : ℝ) ^ ((2 : ℝ) / 3))⁻¹
        let μ := spannerUniformPMF (by decide : 1 ≤ 4) hb₂ hspan
        let scaleAlg := lazyComBCPScaleAlg (H := H) q₀ μ hγ0 hγ1 η decomp proj
        let master := multiScaleMasterLearner T K H hK hH scaleAlg
        let qh := fun h : Fin H ↦ lazyComBCPMetaState hK hH q₀ μ hγ0 hγ1 η decomp proj R k l h
        (2 : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H, dotProduct (qstar - qh h ω)
              (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) +
          γ * (H : ℝ) ^ k.1 <
        lazyIntervalExternalRegret hA.nonempty T K H hK hH scaleAlg k l R := by
  let A := mSetActions 4 2
  let b := mSetFourTwoSpanner
  have hb₁ : Optimization.IsApproxBarycentricSpanner 1 (A : Set (Fin 4 → ℝ)) b :=
    mSetFourTwoSpanner_isOneApprox
  have hb₂ : Optimization.IsApproxBarycentricSpanner 2 (A : Set (Fin 4 → ℝ)) b :=
    hb₁.mono (by norm_num)
  have hspan : Submodule.span ℝ (A : Set (Fin 4 → ℝ)) = ⊤ :=
    span_mSetActions_eq_top (Or.inl ⟨by decide, by decide⟩)
  have hA : IsUniformCombActionSet 2 A := isUniformCombActionSet_mSetActions (by decide) (by decide)
  let H : ℕ := 400 ^ 3
  let K : ℕ := 2
  let T : ℕ := H
  have hK : 1 ≤ K := by decide
  have hH : 1 ≤ H := by decide
  let k : Fin K := 0
  let l : ℕ := 0
  let R : Fin T → Fin 4 → ℝ := fun _ ↦ ![0, 0, 0, 1]
  have hR : IsValidRewardSeq A R := by
    rw [isValidRewardSeq_iff]
    intro t M hM
    have hdot : dotProduct (R t) M = M 3 := by
      simp [R, dotProduct, Fin.sum_univ_four]
    rw [hdot]
    exact ⟨(hA.isBinary hM).nonneg 3, (hA.isBinary hM).le_one 3⟩
  have hlt_int : l < numIntervals T H (k.1 + 1) := by
    simp [T, H, k, l, numIntervals_def]
  have hq₀_mem : (fun _ : Fin 4 ↦ (4 : ℝ)⁻¹) ∈ scaledActionPolytope 2 A :=
    inv_dim_mem_scaledActionPolytope_mSetActions (by decide) (by decide)
  refine ⟨A, b, hb₁, hb₂, hspan, hA, T, K, H, hK, hH, k, l, R, hR, by decide, hlt_int, hq₀_mem,
    ?_⟩
  intro decomp hdecomp proj hproj Mstar hMstar hMstar_opt qstar q₀ γ hγ0 hγ1 η μ scaleAlg master
    qh
  have : Nonempty A := hA.nonempty.to_subtype
  have hH_real : (H : ℝ) = (400 : ℝ) ^ (3 : ℕ) := by norm_num [H]
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hγ_eq : γ = 1 / 400 := by
    dsimp only [γ]
    rw [hH_real, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hH23_eq : (H : ℝ) ^ ((2 : ℝ) / 3) = 400 ^ 2 := by
    rw [hH_real, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hγ_pos : 0 < γ := by rw [hγ_eq]; norm_num
  have hμ : IsSpanningExplorationDist A μ :=
    isSpanningExplorationDist_spannerUniformPMF (by decide : 1 ≤ 4) hb₂ hspan
  have hjohn : ∃ μ' : PMF A,
      1 / (4 : ℝ) ≤ minEigenvalue (by decide : 1 ≤ 4) (isHermitian_coOccurrenceMatrix μ') :=
    ⟨mSetUniformPMF (by decide) (by decide),
      minEigenvalue_mSetUniformPMF_ge (by decide) (by decide)⟩
  have hμ_eig : 1 / ((2 : ℝ) ^ 2 * (4 : ℝ) ^ 3) ≤
      minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) := by
    dsimp only [μ]
    rw [minNonzeroEigenvalue_spannerUniformPMF_eq (by decide : 1 ≤ 4) hb₂ hspan]
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      spanner_minEigenvalue_ge_inv_four_cube_of_exists (by decide : 1 ≤ 4) hb₂ hspan hjohn
  let η' : ℝ := ((4 : ℝ) ^ 3 * Real.sqrt 2 * (H : ℝ) ^ ((2 : ℝ) / 3))⁻¹
  have hη'_pos : 0 < η' := by positivity
  have hη'_le : η' ≤ γ / ((2 : ℝ) ^ 2 * (4 : ℝ) ^ 3 * Real.sqrt 2) := by
    dsimp only [η']
    rw [hγ_eq, hH23_eq]
    have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
    rw [div_div, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  have hη_eq : η = fun j ↦ η' / (H : ℝ) ^ j.1 := by
    ext j; dsimp only [η, η']; ring
  have hsur := combcp_surrogate_regret_le hA (by decide : 1 ≤ 4) hK hH hq₀_mem
    (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) (fun _ ↦ le_rfl) (by norm_num : (0 : ℝ) < 2) hγ_pos hγ1
    hη'_pos hμ hμ_eig hη'_le decomp hproj hR k l hMstar
  have hsur' :
      (2 : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H, dotProduct (qstar - qh h ω)
            (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) ≤
        295 * (400 : ℝ) ^ 2 := by
    have hbound_le :
        (H : ℝ) ^ k.1 *
            (η' * (H : ℝ) * 2 * (4 : ℝ) ^ 4 * (2 : ℝ) ^ 2 / γ +
              2 * Real.log ((4 : ℝ)⁻¹)⁻¹ / η') ≤
          295 * (400 : ℝ) ^ 2 := by
      rw [show (H : ℝ) ^ k.1 = 1 from by simp [k], one_mul, inv_inv, hγ_eq, hH_real]
      have hlog4 : Real.log 4 ≤ (7 : ℝ) / 5 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; linarith [Real.log_two_lt_d9]
      have hsqrt2 : Real.sqrt 2 < (3 : ℝ) / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
      have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsimp :
          η' * (400 : ℝ) ^ 3 * 2 * (4 : ℝ) ^ 4 * (2 : ℝ) ^ 2 / (1 / 400) +
              2 * Real.log 4 / η' =
            (400 : ℝ) ^ 2 * (16 * Real.sqrt 2 + 128 * Real.sqrt 2 * Real.log 4) := by
        dsimp only [η']
        rw [hH23_eq]
        field_simp [hsqrt2_pos.ne']
        ring_nf
        rw [hsqrt2_sq]
        ring
      rw [hsimp]
      have hcoef : 16 * Real.sqrt 2 + 128 * Real.sqrt 2 * Real.log 4 ≤ 295 := by
        nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
      nlinarith
    have hsur_rw : (2 : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H, dotProduct (qstar - qh h ω)
            (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) ≤
        (H : ℝ) ^ k.1 *
          (η' * (H : ℝ) * 2 * (4 : ℝ) ^ 4 * (2 : ℝ) ^ 2 / γ +
            2 * Real.log ((4 : ℝ)⁻¹)⁻¹ / η') := by
      dsimp only [master, scaleAlg, qstar, qh]
      rw [hη_eq]
      simpa only [show ((2 : ℕ) : ℝ) = 2 by norm_num,
        show ((4 : ℕ) : ℝ) = 4 by norm_num] using hsur
    exact hsur_rw.trans hbound_le
  have hagg_eq : ∀ h : Fin H, aggTrueReward T H (k.1 + 1) l h.1 R = ![0, 0, 0, 1] := by
    intro h
    have hrounds : metaDayRounds T H (k.1 + 1) l h.1 = {⟨h.1, h.2⟩} := by
      have h1 : k.1 + 1 = 1 := rfl
      have hdiv : (⟨h.1, h.2⟩ : Fin T).1 / H = l := Nat.div_eq_of_lt h.2
      have hmod : (⟨h.1, h.2⟩ : Fin T).1 % H = h.1 := Nat.mod_eq_of_lt h.2
      simpa [h1, hdiv, hmod] using metaDayRounds_scale_one_self hH ⟨h.1, h.2⟩
    rw [aggTrueReward_def, hrounds, Finset.sum_singleton]
  have hopt_val :
      (∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar) = (H : ℝ) := by
    rw [hMstar_opt]
    refine le_antisymm (Finset.sup'_le hA.nonempty _ fun M hM ↦ ?_) ?_
    · calc ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M
          ≤ ∑ _h : Fin H, (1 : ℝ) := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            rw [hagg_eq h]
            simpa [dotProduct, Fin.sum_univ_four] using (hA.isBinary hM).le_one 3
        _ = (H : ℝ) := by simp
    · have h23_mem : mSetFourTwoSpanner 2 ∈ A := mSetFourTwoSpanner_mem 2
      calc (H : ℝ) = ∑ _h : Fin H, (1 : ℝ) := by simp
        _ = ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R)
              (mSetFourTwoSpanner 2) := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [hagg_eq h]
            simp [dotProduct, Fin.sum_univ_four, mSetFourTwoSpanner]
        _ ≤ A.sup' hA.nonempty
              (fun M ↦ ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M) :=
            Finset.le_sup' (f := fun M ↦
              ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M) h23_mem
  have hqstar_eq :
      (2 : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H, dotProduct (qstar - qh h ω)
            (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
        (H : ℝ) - ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H, dotProduct ((2 : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) := by
    have hsplit :
        (2 : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H, dotProduct (qstar - qh h ω)
              (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
          (∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              ∑ h : Fin H, dotProduct Mstar
                (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω)) -
            (2 : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              ∑ h : Fin H, dotProduct (qh h ω)
                (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) := by
      have hM_eq : Mstar = (2 : ℝ) • qstar := by simp [qstar, smul_smul]
      have hsub :
          ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              ∑ h : Fin H, dotProduct (qstar - qh h ω)
                (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
            (∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
                ∑ h : Fin H, dotProduct qstar
                  (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω)) -
              ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
                ∑ h : Fin H, dotProduct (qh h ω)
                  (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) := by
        simp_rw [sub_dotProduct, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
      have hleft :
          (2 : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              ∑ h : Fin H, dotProduct qstar
                (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
            ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              ∑ h : Fin H, dotProduct Mstar
                (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        refine congrArg ((banditTrajectoryPMF master R ω).toReal * ·)
          (Finset.sum_congr rfl fun h _ ↦ ?_)
        dsimp only [qstar]
        rw [smul_dotProduct, smul_eq_mul]
        ring
      rw [hsub, mul_sub, hleft]
    have hdom : ∀ (k' : Fin K) (l' : ℕ) (h' : Fin H) (prev : Fin h'.1 → Fin 4 → ℝ) (M : A),
        γ * (μ M).toReal ≤ (scaleAlg k' l' h' prev M).toReal := fun k' _ h' prev M ↦ by
      dsimp only [scaleAlg]; rw [lazyComBCPScaleAlg_apply]
      exact lazyComBCPPolicy_ge_mul_exploration q₀ μ hγ0 hγ1 (η k') decomp proj h' prev M
    have hqstar_unbias :
        ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H, dotProduct Mstar
              (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
          (H : ℝ) := by
      rw [← hopt_val]
      have hl :
          ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              ∑ h : Fin H, dotProduct Mstar
                (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
            ∑ h : Fin H, ∑ t ∈ metaDayRounds T H (k.1 + 1) l h.1,
              ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
                dotProduct Mstar (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) := by
        simp_rw [aggEstReward_def, dotProduct_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_comm
      rw [hl]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [dotProduct_aggTrueReward]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht_eq :
          ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              dotProduct Mstar (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) =
            ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              ∑ M : A, (banditStepKernel master R t (takePrefix t ω) M).toReal *
                dotProduct (rewardEstimate (banditStepKernel master R t (takePrefix t ω))
                  (dotProduct (R t) M.1) M.1) Mstar := by
        simp_rw [multiScaleBroadcastEst_def, dotProduct_comm Mstar]
        exact expect_bandit_cond_step master R t
          (fun hist M ↦ dotProduct
            (rewardEstimate (banditStepKernel master R t hist) (dotProduct (R t) M.1) M.1) Mstar)
      rw [ht_eq]
      have hinner : ∀ ω : Fin T → A,
          ∑ M : A, (banditStepKernel master R t (takePrefix t ω) M).toReal *
              dotProduct (rewardEstimate (banditStepKernel master R t (takePrefix t ω))
                (dotProduct (R t) M.1) M.1) Mstar =
            dotProduct (R t) Mstar := fun ω ↦
        sum_pmf_dotProduct_rewardEstimate_eq hγ_pos
          (masterStepKernel_ge_mul_exploration hK hH hdom R t ω) hμ (R t) hMstar
      simp_rw [hinner, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hunbias := bcp_properties_unbiased hA.toIsCombActionSet hK hH hq₀_mem
      (fun _ ↦ by norm_num : ∀ i, 0 < q₀ i) hμ hγ_pos hγ1 η decomp hproj R k l
    have hright :
        (2 : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H, dotProduct (qh h ω)
              (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
          ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H, dotProduct ((2 : ℝ) • qh h ω)
              (aggTrueReward T H (k.1 + 1) l h.1 R) := by
      dsimp only [master, scaleAlg, qh] at hunbias ⊢
      rw [hunbias, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [mul_left_comm, Finset.mul_sum]
      refine congrArg ((banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH
          (lazyComBCPScaleAlg q₀ μ hγ0 hγ1 η decomp proj)) R ω).toReal * ·)
        (Finset.sum_congr rfl fun h _ ↦ ?_)
      rw [smul_dotProduct, smul_eq_mul]
    rw [hsplit, hqstar_unbias, hright]
  have hA_sum_ge :
      (H : ℝ) - 295 * (400 : ℝ) ^ 2 ≤
        ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H, dotProduct ((2 : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) := by
    linarith [hsur', hqstar_eq]
  have hμ_payoff : ∀ h : Fin H,
      ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 =
        (1 : ℝ) / 4 := fun h ↦ by
    have hμ_eq : μ = uniformMixturePMF (by decide : 1 ≤ 4)
        (fun j : Fin 4 ↦ PMF.pure ⟨b j, spanner_mem hb₂ j⟩) :=
      spannerUniformPMF_eq_uniformMixturePMF (by decide : 1 ≤ 4) hb₂ hspan
    rw [hμ_eq]
    simp_rw [toReal_uniformMixturePMF_apply, show ((4 : ℕ) : ℝ) = 4 by norm_num,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin 4,
        ∑ M : A, ((4 : ℝ)⁻¹ * (PMF.pure (⟨b j, spanner_mem hb₂ j⟩ : A) M).toReal) *
            dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 =
          (4 : ℝ)⁻¹ * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) (b j) := fun j ↦ by
      rw [Fintype.sum_eq_single (⟨b j, spanner_mem hb₂ j⟩ : A)]
      · simp
      · intro M hM
        simp [PMF.pure_apply_of_ne _ _ hM]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, hagg_eq h, Fin.sum_univ_four]
    simp [dotProduct, Fin.sum_univ_four, b, mSetFourTwoSpanner]
  have hB_sum_eq :
      ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H, ∑ M : A,
            (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 =
        (H : ℝ) / 4 := by
    simp_rw [hμ_payoff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    ring
  have hreg_eq := lazyIntervalExternalRegret_combcp_eq hA hK hH hq₀_mem
    (fun _ ↦ by norm_num : ∀ i, 0 < q₀ i) hμ hγ_pos hγ1 η hdecomp hproj R k l hMstar hMstar_opt
  have hdiff_gt : (H : ℝ) ^ k.1 <
      ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
        ∑ h : Fin H,
          (dotProduct ((2 : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) -
            ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) := by
    have hH_val : (H : ℝ) = 64000000 := by norm_num [H]
    calc (H : ℝ) ^ k.1 = 1 := by simp [k]
      _ < ((H : ℝ) - 295 * (400 : ℝ) ^ 2) - (H : ℝ) / 4 := by rw [hH_val]; norm_num
      _ ≤ (∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H, dotProduct ((2 : ℝ) • qh h ω)
              (aggTrueReward T H (k.1 + 1) l h.1 R)) - (H : ℝ) / 4 :=
          sub_le_sub_right hA_sum_ge _
      _ = ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H,
              (dotProduct ((2 : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) -
                ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) := by
          rw [← hB_sum_eq]
          simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  have hreg_rew :
      lazyIntervalExternalRegret hA.nonempty T K H hK hH scaleAlg k l R =
        (2 : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H, dotProduct (qstar - qh h ω)
              (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) +
          γ * (∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H,
              (dotProduct ((2 : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) -
                ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1)) := by
    simpa only [show ((2 : ℕ) : ℝ) = 2 by norm_num] using hreg_eq
  rw [hreg_rew]
  linarith [mul_lt_mul_of_pos_left hdiff_gt hγ_pos]

private theorem mSetThreeTwo_entry_and_sum {M : Fin 3 → ℝ} (hM : M ∈ mSetActions 3 2) :
    (∀ i : Fin 3, M i = 0 ∨ M i = 1) ∧ M 0 + M 1 + M 2 = 2 := by
  have hA := isUniformCombActionSet_mSetActions (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
  refine ⟨fun i ↦ isBinaryVector_iff.mp (hA.isBinary hM) i, ?_⟩
  simpa [Fin.sum_univ_three] using hA.sum_eq hM

private theorem mSetThreeTwo_coOccurrenceMatrix_mulVec {M : Fin 3 → ℝ} (hM : M ∈ mSetActions 3 2) :
    coOccurrenceMatrix (mSetUniformPMF (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)) *ᵥ
        (fun i : Fin 3 ↦ (3 / 2 : ℝ) * (2 * M i - 1)) =
      M := by
  have hsum := (mSetThreeTwo_entry_and_sum hM).2
  have hd : ∀ i : Fin 3,
      coOccurrenceMatrix (mSetUniformPMF (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)) i i =
        2 / 3 := fun i ↦ by
    rw [coOccurrenceMatrix_mSetUniformPMF_diag]; norm_num
  have ho : ∀ i j : Fin 3, i ≠ j →
      coOccurrenceMatrix (mSetUniformPMF (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)) i j =
        1 / 3 := fun i j hij ↦ by
    rw [coOccurrenceMatrix_mSetUniformPMF_offDiag (by decide) (by decide) hij]; norm_num
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> dsimp
  · rw [hd 0, ho 0 1 (by decide), ho 0 2 (by decide)]; linarith
  · rw [ho 1 0 (by decide), hd 1, ho 1 2 (by decide)]; linarith
  · rw [ho 2 0 (by decide), ho 2 1 (by decide), hd 2]; linarith

private theorem isSpanningExplorationDist_mSetThreeTwo :
    IsSpanningExplorationDist (mSetActions 3 2)
      (mSetUniformPMF (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)) := by
  have hA := isUniformCombActionSet_mSetActions (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
  refine isSpanningExplorationDist_of_forall_ne_zero hA.exists_mem_ne_zero fun M h0 ↦ ?_
  have htr := toReal_mSetUniformPMF_apply (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) M
  rw [h0, ENNReal.toReal_zero, show Nat.choose 3 2 = 3 by decide] at htr
  norm_num at htr

private theorem mSetThreeTwo_pseudoInverse_mulVec {M : Fin 3 → ℝ} (hM : M ∈ mSetActions 3 2) :
    (coOccurrenceMatrix
          (mSetUniformPMF (by decide : 1 ≤ 2) (by decide : 2 ≤ 3))).covariancePseudoInverse *ᵥ
        M =
      fun i : Fin 3 ↦ (3 / 2 : ℝ) * (2 * M i - 1) := by
  let μ := mSetUniformPMF (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
  let v : Fin 3 → ℝ := fun i ↦ (3 / 2 : ℝ) * (2 * M i - 1)
  have hμ : IsSpanningExplorationDist (mSetActions 3 2) μ :=
    isSpanningExplorationDist_mSetThreeTwo
  have hproj :
      (coOccurrenceMatrix μ * (coOccurrenceMatrix μ).covariancePseudoInverse) *ᵥ M = M := by
    rw [coOccurrenceMatrix_mul_pseudoInverse_eq_orthProj (by norm_num : (0 : ℝ) < 1)
      (fun _ ↦ by rw [one_mul]) hμ M]
    have hmem : WithLp.toLp 2 M ∈
        Submodule.span ℝ ((WithLp.toLp 2) '' (mSetActions 3 2 : Set (Fin 3 → ℝ))) :=
      Submodule.subset_span ⟨M, hM, rfl⟩
    rw [Submodule.starProjection_eq_self_iff.mpr hmem]
  let x : Fin 3 → ℝ := (coOccurrenceMatrix μ).covariancePseudoInverse *ᵥ M - v
  have hzero : coOccurrenceMatrix μ *ᵥ x = 0 := by
    dsimp only [x]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hproj,
      mSetThreeTwo_coOccurrenceMatrix_mulVec hM, sub_self]
  have hquad : dotProduct x (coOccurrenceMatrix μ *ᵥ x) = 0 := by rw [hzero, dotProduct_zero]
  have hlb := mSet_coOccurrenceMatrix_dotProduct_ge (by decide : 1 ≤ 2) (by decide : 2 < 3) x
  have hxx : dotProduct x x ≤ 0 := by linarith
  have hx0 : x = 0 := by
    ext i
    have hsum : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 ≤ 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using hxx
    fin_cases i <;> dsimp <;>
      nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  exact sub_eq_zero.mp hx0

private theorem mSetThreeTwo_inv_mulVec {M : Fin 3 → ℝ} (hM : M ∈ mSetActions 3 2) :
    (coOccurrenceMatrix (mSetUniformPMF (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)))⁻¹ *ᵥ M =
      fun i : Fin 3 ↦ (3 / 2 : ℝ) * (2 * M i - 1) := by
  let μ := mSetUniformPMF (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
  have hpos : (coOccurrenceMatrix μ).PosDef := by
    rw [← minEigenvalue_pos_iff_posDef (by decide : 1 ≤ 3) (isHermitian_coOccurrenceMatrix μ)]
    exact lt_of_lt_of_le (by norm_num) (minEigenvalue_mSetUniformPMF_ge (by decide) (by decide))
  have hdet : IsUnit (coOccurrenceMatrix μ).det := hpos.det_pos.ne'.isUnit
  have hMv := mSetThreeTwo_coOccurrenceMatrix_mulVec hM
  calc (coOccurrenceMatrix μ)⁻¹ *ᵥ M
      = (coOccurrenceMatrix μ)⁻¹ *ᵥ
          (coOccurrenceMatrix μ *ᵥ fun i : Fin 3 ↦ (3 / 2 : ℝ) * (2 * M i - 1)) := by
        rw [hMv]
    _ = ((coOccurrenceMatrix μ)⁻¹ * coOccurrenceMatrix μ) *ᵥ
          fun i : Fin 3 ↦ (3 / 2 : ℝ) * (2 * M i - 1) := by rw [Matrix.mulVec_mulVec]
    _ = fun i : Fin 3 ↦ (3 / 2 : ℝ) * (2 * M i - 1) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private theorem mSetThreeTwo_dotProduct_ne {M₁ M₂ : Fin 3 → ℝ} (hM₁ : M₁ ∈ mSetActions 3 2)
    (hM₂ : M₂ ∈ mSetActions 3 2) (hne : M₁ ≠ M₂) : dotProduct M₁ M₂ = 1 := by
  obtain ⟨hb₁, hs₁⟩ := mSetThreeTwo_entry_and_sum hM₁
  obtain ⟨hb₂, hs₂⟩ := mSetThreeTwo_entry_and_sum hM₂
  have hge1 : 1 ≤ M₁ 0 * M₂ 0 + M₁ 1 * M₂ 1 + M₁ 2 * M₂ 2 := by
    have hp : ∀ i : Fin 3, 0 ≤ (1 - M₁ i) * (1 - M₂ i) := fun i ↦ by
      rcases hb₁ i with h | h <;> rcases hb₂ i with k | k <;> simp [h, k]
    linarith [hp 0, hp 1, hp 2]
  have hlt2 : M₁ 0 * M₂ 0 + M₁ 1 * M₂ 1 + M₁ 2 * M₂ 2 < 2 := by
    have hsq : ∀ i : Fin 3, M₁ i ^ 2 = M₁ i ∧ M₂ i ^ 2 = M₂ i := fun i ↦ by
      constructor <;> [rcases hb₁ i with h | h; rcases hb₂ i with h | h] <;> simp [h]
    have hdiff : ∀ i : Fin 3, 0 ≤ (M₁ i - M₂ i) ^ 2 := fun i ↦ sq_nonneg _
    have hle2 : M₁ 0 * M₂ 0 + M₁ 1 * M₂ 1 + M₁ 2 * M₂ 2 ≤ 2 := by
      linarith [hdiff 0, hdiff 1, hdiff 2,
        (hsq 0).1, (hsq 1).1, (hsq 2).1, (hsq 0).2, (hsq 1).2, (hsq 2).2]
    refine lt_of_le_of_ne hle2 fun h2 ↦ hne ?_
    have hsum0 : (M₁ 0 - M₂ 0) ^ 2 + (M₁ 1 - M₂ 1) ^ 2 + (M₁ 2 - M₂ 2) ^ 2 = 0 := by
      linarith [(hsq 0).1, (hsq 1).1, (hsq 2).1, (hsq 0).2, (hsq 1).2, (hsq 2).2]
    ext i
    fin_cases i <;> dsimp <;> nlinarith [hdiff 0, hdiff 1, hdiff 2]
  have hprod : ∀ i : Fin 3, M₁ i * M₂ i = 0 ∨ M₁ i * M₂ i = 1 := fun i ↦ by
    rcases hb₁ i with h | h <;> rcases hb₂ i with k | k <;> simp [h, k]
  simp only [dotProduct, Fin.sum_univ_three]
  rcases hprod 0 with p0 | p0 <;> rcases hprod 1 with p1 | p1 <;> rcases hprod 2 with p2 | p2 <;>
    linarith

private theorem mSetThreeTwo_decomp_unique {decomp : (Fin 3 → ℝ) → PMF (mSetActions 3 2)}
    (hdecomp : IsPolytopeDecomp 2 (mSetActions 3 2) decomp) :
    decomp (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) =
      mSetUniformPMF (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) := by
  let q₀ : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  have hq₀ : q₀ ∈ scaledActionPolytope 2 (mSetActions 3 2) := by
    simpa [q₀] using inv_dim_mem_scaledActionPolytope_mSetActions (by decide : 1 ≤ 2)
      (by decide : 2 ≤ 3)
  have hdec := (isPolytopeDecomp_iff.mp hdecomp) q₀ hq₀
  ext M₀
  have hval :
      (decomp q₀ M₀).toReal =
        (mSetUniformPMF (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) M₀).toReal := by
    obtain ⟨hb₀, hs₀⟩ := mSetThreeTwo_entry_and_sum M₀.2
    have hex : ∃ i₀ : Fin 3, M₀.1 i₀ = 0 := by
      by_contra hnone
      push Not at hnone
      have h1 : ∀ i : Fin 3, M₀.1 i = 1 := fun i ↦ (hb₀ i).resolve_left (hnone i)
      linarith [h1 0, h1 1, h1 2]
    rcases hex with ⟨i₀, hi₀⟩
    have hother : ∀ M : mSetActions 3 2, M ≠ M₀ → M.1 i₀ = 1 := fun M hne ↦ by
      obtain ⟨hbM, hsM⟩ := mSetThreeTwo_entry_and_sum M.2
      refine (hbM i₀).resolve_left fun hM0 ↦ hne (Subtype.ext (funext fun j ↦ ?_))
      by_cases hj : j = i₀
      · simp [hj, hM0, hi₀]
      · have hA32 := isUniformCombActionSet_mSetActions (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
        have hbM_le := fun k ↦ (hA32.isBinary M.2).le_one k
        have hb₀_le := fun k ↦ (hA32.isBinary M₀.2).le_one k
        have hfin : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
        rcases hfin i₀ with rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hj
          | linarith [hbM_le 0, hbM_le 1, hbM_le 2, hb₀_le 0, hb₀_le 1, hb₀_le 2]
    have hev := congr_fun hdec i₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ M₀)] at hev
    have hterm0 : (decomp q₀ M₀).toReal * M₀.1 i₀ = 0 := by simp [hi₀]
    have hrest : ∑ M ∈ Finset.univ.erase M₀, (decomp q₀ M).toReal * M.1 i₀ =
        1 - (decomp q₀ M₀).toReal := by
      have hs : ∑ M ∈ Finset.univ.erase M₀, (decomp q₀ M).toReal * M.1 i₀ =
          ∑ M ∈ Finset.univ.erase M₀, (decomp q₀ M).toReal :=
        Finset.sum_congr rfl fun M hM ↦ by
          rw [hother M (Finset.ne_of_mem_erase hM), mul_one]
      have htot := Finset.add_sum_erase Finset.univ (fun M : mSetActions 3 2 ↦ (decomp q₀ M).toReal)
        (Finset.mem_univ M₀)
      rw [PMF.sum_toReal_eq_one] at htot
      linarith
    rw [hterm0, zero_add, hrest] at hev
    dsimp only [q₀] at hev
    norm_num at hev
    rw [toReal_mSetUniformPMF_apply]
    have hch : Nat.choose 3 2 = 3 := by decide
    rw [hch]
    linarith
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hval

/-- **Counterexample to the intermediate variance step at `appendix.tex:468` and `827`**:
on $2$-sets $\binom{[3]}{2}$ (`mSetActions 3 2`, $d = 3$, $m = 2$) with uniform exploration
$\mu = \mathrm{mSetUniformPMF}$ and constant valid reward $R_t = [1/2, 1/2, 1/2]$ (giving
$r_\tau = R_t \cdot M_\tau = 1$ for all actions), $\Sigma(\mu)$ is positive definite with
$\Sigma(\mu)^{-1} M_\tau = \Sigma(\mu)^+ M_\tau = \frac{3}{2}(2 M_\tau - \mathbf{1})$ having mixed
signs. Consequently:
1. Pointwise for any $\widehat{M} \ne M_\tau$ in $A$, the variance LHS equals $9/2 > 0$ while
   the RHS $M_\tau^\top \Sigma^{-1} \widehat{M} \widehat{M}^\top \Sigma^{-1} M_\tau$ (and with
   $\Sigma^+$) equals $0$;
2. In expectation under the actual meta-day $h = 0$ policies of **every** `Lazy-ComBCP`
   instance (for every valid `decomp`, `proj`) and `Lazy-ComBand` instance on `mSetActions 3 2`
   (where $\widetilde{p}_0 = \widehat{p}_0 = \mu$), the LHS expectation equals $9/2 > 3$, strictly
   exceeding the RHS expectation $3$. -/
theorem variance_step_appendix_counterexample :
    ∃ (A : Finset (Fin 3 → ℝ)) (hA : IsUniformCombActionSet 2 A)
      (μ : PMF A) (R : Fin 1 → Fin 3 → ℝ),
      IsSpanningExplorationDist A μ ∧
      IsValidRewardSeq A R ∧
      (coOccurrenceMatrix μ).PosDef ∧
      (∀ (Mhat Mτ : A), Mhat ≠ Mτ →
        dotProduct (fun i ↦ Mhat.1 i ^ 2)
          (fun i ↦ (rewardEstimate μ (dotProduct (R 0) Mτ.1) Mτ.1 i) ^ 2) = 9 / 2 ∧
        dotProduct Mτ.1 (((coOccurrenceMatrix μ)⁻¹ * outerProdMatrix Mhat.1 *
          (coOccurrenceMatrix μ)⁻¹) *ᵥ Mτ.1) = 0 ∧
        dotProduct Mτ.1 (((coOccurrenceMatrix μ).covariancePseudoInverse * outerProdMatrix Mhat.1 *
          (coOccurrenceMatrix μ).covariancePseudoInverse) *ᵥ Mτ.1) = 0) ∧
      (∀ {decomp : (Fin 3 → ℝ) → PMF A} (_hdecomp : IsPolytopeDecomp 2 A decomp)
        {proj : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
        (η : Fin 1 → ℝ) (ω : Fin 1 → A),
        let q₀ : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
        let scaleAlg := lazyComBCPScaleAlg (H := 1) q₀ μ hγ0 hγ1 η decomp proj
        let master := multiScaleMasterLearner 1 1 1 le_rfl le_rfl scaleAlg
        let pTilde :=
          decomp (lazyComBCPMetaState le_rfl le_rfl q₀ μ hγ0 hγ1 η decomp proj R 0 0 0 ω)
        let pHat := banditStepKernel master R 0 Fin.elim0
        pTilde = μ ∧ pHat = μ ∧
        ∑ Mhat : A, (pTilde Mhat).toReal * ∑ Mτ : A, (pHat Mτ).toReal *
          dotProduct (fun i ↦ Mhat.1 i ^ 2)
            (fun i ↦ (rewardEstimate μ (dotProduct (R 0) Mτ.1) Mτ.1 i) ^ 2) = 9 / 2 ∧
        ∑ Mhat : A, (pTilde Mhat).toReal * ∑ Mτ : A, (pHat Mτ).toReal *
          dotProduct Mτ.1 (((coOccurrenceMatrix pHat)⁻¹ * outerProdMatrix Mhat.1 *
            (coOccurrenceMatrix pHat)⁻¹) *ᵥ Mτ.1) = 3) ∧
      (∀ (lamMin : ℝ) (ω : Fin 1 → A),
        let scaleAlg := swapComBandScaleAlg (K := 1) hA.nonempty le_rfl 2 μ lamMin
        let master := multiScaleMasterLearner 1 1 1 le_rfl le_rfl scaleAlg
        let pTilde := scaleTildePolicy hA.nonempty le_rfl le_rfl scaleAlg
          (lazyComBandEta 1 0 2 lamMin) R 0 0 0 ω
        let pHat := banditStepKernel master R 0 Fin.elim0
        pTilde = μ ∧ pHat = μ ∧
        ∑ Mhat : A, (pTilde Mhat).toReal * ∑ Mτ : A, (pHat Mτ).toReal *
          dotProduct (fun i ↦ Mhat.1 i ^ 2)
            (fun i ↦ (rewardEstimate μ (dotProduct (R 0) Mτ.1) Mτ.1 i) ^ 2) = 9 / 2 ∧
        ∑ Mhat : A, (pTilde Mhat).toReal * ∑ Mτ : A, (pHat Mτ).toReal *
          dotProduct Mτ.1 (((coOccurrenceMatrix pHat).covariancePseudoInverse *
            outerProdMatrix Mhat.1 *
            (coOccurrenceMatrix pHat).covariancePseudoInverse) *ᵥ Mτ.1) = 3) := by
  let A := mSetActions 3 2
  have hA : IsUniformCombActionSet 2 A := isUniformCombActionSet_mSetActions (by decide) (by decide)
  let μ : PMF A := mSetUniformPMF (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
  have hμ : IsSpanningExplorationDist A μ := isSpanningExplorationDist_mSetThreeTwo
  let R : Fin 1 → Fin 3 → ℝ := fun _ _ ↦ 1 / 2
  have hR : IsValidRewardSeq A R := by
    rw [isValidRewardSeq_iff]
    intro t M hM
    have hsum := (mSetThreeTwo_entry_and_sum hM).2
    have hdot : dotProduct (R t) M = 1 := by
      simp only [R, dotProduct, Fin.sum_univ_three]; linarith
    rw [hdot]; norm_num
  have hpos : (coOccurrenceMatrix μ).PosDef := by
    rw [← minEigenvalue_pos_iff_posDef (by decide : 1 ≤ 3) (isHermitian_coOccurrenceMatrix μ)]
    exact lt_of_lt_of_le (by norm_num) (minEigenvalue_mSetUniformPMF_ge (by decide) (by decide))
  have hRdot : ∀ M : A, dotProduct (R 0) M.1 = 1 := fun M ↦ by
    have hsum := (mSetThreeTwo_entry_and_sum M.2).2
    simp only [R, dotProduct, Fin.sum_univ_three]; linarith
  have hLHS : ∀ Mhat Mτ : A,
      dotProduct (fun i ↦ Mhat.1 i ^ 2)
        (fun i ↦ (rewardEstimate μ (dotProduct (R 0) Mτ.1) Mτ.1 i) ^ 2) = 9 / 2 := by
    intro Mhat Mτ
    have hrew : rewardEstimate μ (dotProduct (R 0) Mτ.1) Mτ.1 =
        fun i : Fin 3 ↦ (3 / 2 : ℝ) * (2 * Mτ.1 i - 1) := by
      rw [hRdot Mτ, rewardEstimate_def, one_smul]
      exact mSetThreeTwo_pseudoInverse_mulVec Mτ.2
    rw [hrew]
    obtain ⟨hb_h, hs_h⟩ := mSetThreeTwo_entry_and_sum Mhat.2
    obtain ⟨hb_t, _⟩ := mSetThreeTwo_entry_and_sum Mτ.2
    have hsq : ∀ i : Fin 3, ((3 / 2 : ℝ) * (2 * Mτ.1 i - 1)) ^ 2 = 9 / 4 := fun i ↦ by
      rcases hb_t i with h | h <;> simp [h] <;> norm_num
    have hhatsq : ∀ i : Fin 3, Mhat.1 i ^ 2 = Mhat.1 i := fun i ↦ by
      rcases hb_h i with h | h <;> simp [h]
    simp only [dotProduct, Fin.sum_univ_three, hsq, hhatsq]
    linarith
  have hRHS_eq : ∀ Mhat Mτ : A,
      dotProduct Mτ.1 (((coOccurrenceMatrix μ)⁻¹ * outerProdMatrix Mhat.1 *
          (coOccurrenceMatrix μ)⁻¹) *ᵥ Mτ.1) =
        (3 * (dotProduct Mhat.1 Mτ.1 - 1)) ^ 2 ∧
      dotProduct Mτ.1 (((coOccurrenceMatrix μ).covariancePseudoInverse * outerProdMatrix Mhat.1 *
          (coOccurrenceMatrix μ).covariancePseudoInverse) *ᵥ Mτ.1) =
        (3 * (dotProduct Mhat.1 Mτ.1 - 1)) ^ 2 := by
    intro Mhat Mτ
    let v : (Fin 3 → ℝ) → Fin 3 → ℝ := fun X i ↦ (3 / 2 : ℝ) * (2 * X i - 1)
    have hdot_v : ∀ X Y : A, dotProduct X.1 (v Y.1) = 3 * (dotProduct X.1 Y.1 - 1) := fun X Y ↦ by
      have hs := (mSetThreeTwo_entry_and_sum X.2).2
      simp only [dotProduct, v, Fin.sum_univ_three]; linarith
    have hcomm : dotProduct Mτ.1 Mhat.1 = dotProduct Mhat.1 Mτ.1 := dotProduct_comm _ _
    constructor
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        mSetThreeTwo_inv_mulVec Mτ.2, mulVec_outerProdMatrix, Matrix.mulVec_smul,
        mSetThreeTwo_inv_mulVec Mhat.2, dotProduct_smul, smul_eq_mul]
      change dotProduct Mhat.1 (v Mτ.1) * dotProduct Mτ.1 (v Mhat.1) = _
      rw [hdot_v Mhat Mτ, hdot_v Mτ Mhat, hcomm]; ring
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        mSetThreeTwo_pseudoInverse_mulVec Mτ.2, mulVec_outerProdMatrix, Matrix.mulVec_smul,
        mSetThreeTwo_pseudoInverse_mulVec Mhat.2, dotProduct_smul, smul_eq_mul]
      change dotProduct Mhat.1 (v Mτ.1) * dotProduct Mτ.1 (v Mhat.1) = _
      rw [hdot_v Mhat Mτ, hdot_v Mτ Mhat, hcomm]; ring
  have hRHS_exp :
      ∑ Mhat : A, (μ Mhat).toReal * ∑ Mτ : A, (μ Mτ).toReal *
          (3 * (dotProduct Mhat.1 Mτ.1 - 1)) ^ 2 = 3 := by
    have hch : Nat.choose 3 2 = 3 := by decide
    have hinner : ∀ Mhat : A,
        ∑ Mτ : A, (μ Mτ).toReal * (3 * (dotProduct Mhat.1 Mτ.1 - 1)) ^ 2 = 3 := fun Mhat ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Mhat)]
      have hself : dotProduct Mhat.1 Mhat.1 = 2 := by
        obtain ⟨hb, hs⟩ := mSetThreeTwo_entry_and_sum Mhat.2
        have hsq : ∀ i : Fin 3, Mhat.1 i * Mhat.1 i = Mhat.1 i := fun i ↦ by
          rcases hb i with h | h <;> simp [h]
        simp only [dotProduct, Fin.sum_univ_three, hsq]; linarith
      have hrest : ∑ Mτ ∈ Finset.univ.erase Mhat,
          (μ Mτ).toReal * (3 * (dotProduct Mhat.1 Mτ.1 - 1)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun Mτ hMτ ↦ by
          rw [mSetThreeTwo_dotProduct_ne Mhat.2 Mτ.2
            (Ne.symm (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hMτ)))]
          ring
      rw [hself, hrest, add_zero, toReal_mSetUniformPMF_apply, hch]
      norm_num
    simp_rw [hinner, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hLHS_exp :
      ∑ Mhat : A, (μ Mhat).toReal * ∑ Mτ : A, (μ Mτ).toReal *
          dotProduct (fun i ↦ Mhat.1 i ^ 2)
            (fun i ↦ (rewardEstimate μ (dotProduct (R 0) Mτ.1) Mτ.1 i) ^ 2) = 9 / 2 := by
    have hinner : ∀ Mhat : A,
        ∑ Mτ : A, (μ Mτ).toReal * dotProduct (fun i ↦ Mhat.1 i ^ 2)
            (fun i ↦ (rewardEstimate μ (dotProduct (R 0) Mτ.1) Mτ.1 i) ^ 2) = 9 / 2 := fun Mhat ↦ by
      simp_rw [hLHS Mhat, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    simp_rw [hinner, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  refine ⟨A, hA, μ, R, hμ, hR, hpos, fun Mhat Mτ hne ↦ ?_, ?_, ?_⟩
  · have hne' : Mhat.1 ≠ Mτ.1 := Subtype.coe_ne_coe.mpr hne
    have hdot := mSetThreeTwo_dotProduct_ne Mhat.2 Mτ.2 hne'
    exact ⟨hLHS Mhat Mτ,
      (hRHS_eq Mhat Mτ).1.trans (by rw [hdot]; norm_num),
      (hRHS_eq Mhat Mτ).2.trans (by rw [hdot]; norm_num)⟩
  · intro decomp hdecomp proj γ hγ0 hγ1 η ω q₀ scaleAlg master pTilde pHat
    have hdec : decomp q₀ = μ := mSetThreeTwo_decomp_unique hdecomp
    have hpT : pTilde = μ := by
      dsimp only [pTilde]
      rw [lazyComBCPMetaState_def, Fin.val_zero, lazyComBCPState_zero, hdec]
    have hpH : pHat = μ := by
      have hpref : (Fin.elim0 : Fin (0 : Fin 1).1 → A) = takePrefix (0 : Fin 1) ω := by
        ext i; exact Fin.elim0 i
      have hfin1 : ∀ x : Fin 1, x = 0 := fun x ↦ Subsingleton.elim x 0
      dsimp only [pHat, master]
      rw [hpref, banditStepKernel_multiScaleMasterLearner_eq]
      ext M
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        toReal_uniformMixturePMF_apply]
      simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul,
        scaleMetaDayPolicy_def, hfin1, Fin.val_zero]
      dsimp only [scaleAlg]
      rw [lazyComBCPScaleAlg_apply, lazyComBCPPolicy_apply, toReal_mixPMF_apply]
      simp only [Fin.val_zero, lazyComBCPState_zero, hdec]
      ring
    refine ⟨hpT, hpH, ?_, ?_⟩
    · rw [hpT, hpH]; exact hLHS_exp
    · rw [hpT, hpH]
      simpa only [fun Mhat Mτ ↦ (hRHS_eq Mhat Mτ).1] using hRHS_exp
  · intro lamMin ω scaleAlg master pTilde pHat
    have hcard : A.card = 3 := by
      dsimp only [A]; rw [card_mSetActions]; decide
    have hpT : pTilde = μ := by
      ext M
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      dsimp only [pTilde]
      simp only [scaleTildePolicy_def, Fin.val_zero]
      rw [toReal_lazyComBandTildePMF_zero, toReal_mSetUniformPMF_apply, hcard]
      norm_num
    have hpH : pHat = μ := by
      have hpref : (Fin.elim0 : Fin (0 : Fin 1).1 → A) = takePrefix (0 : Fin 1) ω := by
        ext i; exact Fin.elim0 i
      have hfin1 : ∀ x : Fin 1, x = 0 := fun x ↦ Subsingleton.elim x 0
      dsimp only [pHat, master]
      rw [hpref, banditStepKernel_multiScaleMasterLearner_eq]
      ext M
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        toReal_uniformMixturePMF_apply]
      simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul,
        scaleMetaDayPolicy_def, hfin1, Fin.val_zero]
      dsimp only [scaleAlg]
      rw [swapComBandScaleAlg_apply, lazyComBandPolicy_apply, toReal_mixPMF_apply,
        toReal_lazyComBandTildePMF_zero, toReal_mSetUniformPMF_apply, hcard]
      norm_num; ring
    refine ⟨hpT, hpH, ?_, ?_⟩
    · rw [hpT, hpH]; exact hLHS_exp
    · rw [hpT, hpH]
      simpa only [fun Mhat Mτ ↦ (hRHS_eq Mhat Mτ).2] using hRHS_exp

/-! ### 3. Counterexample to Unprojected Initialization $q_1 = [1/d,\dots,1/d] \in \mathcal{P}$ -/

private def splitFourZeroVec : Fin 10 → ℝ :=
  fun i ↦ if i.1 < 4 then 1 else 0

private def splitTwoTwoVec (S : Finset (Fin 4)) (T : Finset (Fin 6)) : Fin 10 → ℝ :=
  fun i ↦
    if hi : i.1 < 4 then (if ⟨i.1, hi⟩ ∈ S then 1 else 0)
    else (if ⟨i.1 - 4, by omega⟩ ∈ T then 1 else 0)

private lemma sum_fin_ten_split (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i =
      (∑ j : Fin 4, f ⟨j.1, by omega⟩) + (∑ k : Fin 6, f ⟨4 + k.1, by omega⟩) :=
  Fin.sum_univ_add (a := 4) (b := 6) f

private noncomputable def invDimCounterexampleSet : Finset (Fin 10 → ℝ) := by
  classical
  exact insert splitFourZeroVec
    (((Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))) ×ˢ
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)))).image
        fun p ↦ splitTwoTwoVec p.1 p.2)

private lemma splitFourZeroVec_mem_invDimCounterexampleSet :
    splitFourZeroVec ∈ invDimCounterexampleSet := by
  classical
  exact Finset.mem_insert_self _ _

private lemma splitTwoTwoVec_mem_invDimCounterexampleSet
    {S : Finset (Fin 4)} (hS : S.card = 2) {T : Finset (Fin 6)} (hT : T.card = 2) :
    splitTwoTwoVec S T ∈ invDimCounterexampleSet := by
  classical
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(S, T), ?_, rfl⟩)
  exact Finset.mem_product.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩,
     Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩⟩

private lemma isUniformCombActionSet_invDimCounterexampleSet :
    IsUniformCombActionSet 4 invDimCounterexampleSet := by
  classical
  rw [isUniformCombActionSet_iff]
  refine ⟨⟨splitFourZeroVec, splitFourZeroVec_mem_invDimCounterexampleSet⟩,
    by decide, by decide, ?_⟩
  intro M hM
  rcases Finset.mem_insert.mp hM with rfl | himg
  · refine ⟨isBinaryVector_iff.mpr fun i ↦ ?_, ?_⟩
    · simp only [splitFourZeroVec]; split_ifs <;> simp
    · rw [sum_fin_ten_split]; simp [splitFourZeroVec]
  · rcases Finset.mem_image.mp himg with ⟨⟨S, T⟩, hST, rfl⟩
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    have hSc : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    have hTc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
    refine ⟨isBinaryVector_iff.mpr fun i ↦ ?_, ?_⟩
    · simp only [splitTwoTwoVec]; split_ifs <;> simp
    · rw [sum_fin_ten_split]
      have h1 : ∑ j : Fin 4, splitTwoTwoVec S T ⟨j.1, by omega⟩ = (S.card : ℝ) := by
        have : ∀ j : Fin 4, splitTwoTwoVec S T ⟨j.1, by omega⟩ = if j ∈ S then 1 else 0 := by
          intro j; simp [splitTwoTwoVec, j.2]
        simp_rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h2 : ∑ k : Fin 6, splitTwoTwoVec S T ⟨4 + k.1, by omega⟩ = (T.card : ℝ) := by
        have : ∀ k : Fin 6, splitTwoTwoVec S T ⟨4 + k.1, by omega⟩ = if k ∈ T then 1 else 0 := by
          intro k
          have hk : ¬ (4 + k.1 < 4) := by omega
          simp [splitTwoTwoVec, hk]
        simp_rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, h2, hSc, hTc]
      norm_num

private lemma sdiff_pair_fin4_nonempty (j₁ j₂ : Fin 4) :
    (Finset.univ \ {j₁, j₂} : Finset (Fin 4)).Nonempty := by
  revert j₁ j₂; decide

private lemma sdiff_pair_fin6_nonempty (k₁ k₂ : Fin 6) :
    (Finset.univ \ {k₁, k₂} : Finset (Fin 6)).Nonempty := by
  revert k₁ k₂; decide

private lemma span_invDimCounterexampleSet_eq_top :
    Submodule.span ℝ (invDimCounterexampleSet : Set (Fin 10 → ℝ)) = ⊤ := by
  let sp := Submodule.span ℝ (invDimCounterexampleSet : Set (Fin 10 → ℝ))
  have hmem : ∀ {M : Fin 10 → ℝ}, M ∈ invDimCounterexampleSet → M ∈ sp := fun hM ↦
    Submodule.subset_span (Finset.mem_coe.mpr hM)
  have hdiff4 : ∀ j₁ j₂ : Fin 4,
      (Pi.single ⟨j₁.1, by omega⟩ (1 : ℝ) - Pi.single ⟨j₂.1, by omega⟩ (1 : ℝ)) ∈ sp := by
    intro j₁ j₂
    by_cases hjj : j₁ = j₂
    · subst hjj; simp
    · rcases sdiff_pair_fin4_nonempty j₁ j₂ with ⟨a, ha⟩
      have ha1 : a ≠ j₁ := fun h ↦ (Finset.mem_sdiff.mp ha).2 (by simp [h])
      have ha2 : a ≠ j₂ := fun h ↦ (Finset.mem_sdiff.mp ha).2 (by simp [h])
      have hc1 : ({j₁, a} : Finset (Fin 4)).card = 2 := Finset.card_pair ha1.symm
      have hc2 : ({j₂, a} : Finset (Fin 4)).card = 2 := Finset.card_pair ha2.symm
      have hT : ({(0 : Fin 6), 1} : Finset (Fin 6)).card = 2 := by decide
      have hj12 : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hjj
      have ha1' : a.1 ≠ j₁.1 := Fin.val_ne_of_ne ha1
      have ha2' : a.1 ≠ j₂.1 := Fin.val_ne_of_ne ha2
      have hsub :
          splitTwoTwoVec {j₁, a} {0, 1} - splitTwoTwoVec {j₂, a} {0, 1} =
            Pi.single ⟨j₁.1, by omega⟩ (1 : ℝ) - Pi.single ⟨j₂.1, by omega⟩ (1 : ℝ) := by
        ext i
        simp only [Pi.sub_apply, Pi.single_apply, splitTwoTwoVec, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        split_ifs <;> dsimp at * <;> (try omega) <;> ring
      rw [← hsub]
      exact sp.sub_mem
        (hmem (splitTwoTwoVec_mem_invDimCounterexampleSet hc1 hT))
        (hmem (splitTwoTwoVec_mem_invDimCounterexampleSet hc2 hT))
  have hsingle4 : ∀ j : Fin 4, Pi.single ⟨j.1, by omega⟩ (1 : ℝ) ∈ sp := by
    intro j
    have hsum :
        splitFourZeroVec + ∑ j' : Fin 4,
            (Pi.single ⟨j.1, by omega⟩ (1 : ℝ) - Pi.single ⟨j'.1, by omega⟩ (1 : ℝ)) =
          (4 : ℝ) • Pi.single ⟨j.1, by omega⟩ (1 : ℝ) := by
      ext i
      simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, splitFourZeroVec, Fin.ext_iff]
      by_cases hi : i.1 < 4
      · have h1 : (∑ _x : Fin 4, (if i.1 = j.1 then (1 : ℝ) else 0) -
            ∑ x : Fin 4, (if i.1 = x.1 then (1 : ℝ) else 0)) =
            4 * (if i.1 = j.1 then (1 : ℝ) else 0) - 1 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          congr 1
          rw [Finset.sum_eq_single ⟨i.1, hi⟩
            (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hx)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
        rw [Finset.sum_sub_distrib, h1]
        simp only [hi, ite_true]
        ring
      · have h0 : ∀ x : Fin 4, (if i.1 = x.1 then (1 : ℝ) else 0) = 0 := fun x ↦ by
          have : i.1 ≠ x.1 := by omega
          simp [this]
        have hj0 : i.1 ≠ j.1 := by omega
        simp [hi, hj0, h0]
    have h4 : (4 : ℝ) • Pi.single ⟨j.1, by omega⟩ (1 : ℝ) ∈ sp := by
      rw [← hsum]
      exact sp.add_mem (hmem splitFourZeroVec_mem_invDimCounterexampleSet)
        (sp.sum_mem fun j' _ ↦ hdiff4 j j')
    simpa [smul_smul] using sp.smul_mem ((4 : ℝ)⁻¹) h4
  have hdiff6 : ∀ k₁ k₂ : Fin 6,
      (Pi.single ⟨4 + k₁.1, by omega⟩ (1 : ℝ) - Pi.single ⟨4 + k₂.1, by omega⟩ (1 : ℝ)) ∈ sp := by
    intro k₁ k₂
    by_cases hkk : k₁ = k₂
    · subst hkk; simp
    · rcases sdiff_pair_fin6_nonempty k₁ k₂ with ⟨b, hb⟩
      have hb1 : b ≠ k₁ := fun h ↦ (Finset.mem_sdiff.mp hb).2 (by simp [h])
      have hb2 : b ≠ k₂ := fun h ↦ (Finset.mem_sdiff.mp hb).2 (by simp [h])
      have hS : ({(0 : Fin 4), 1} : Finset (Fin 4)).card = 2 := by decide
      have hc1 : ({k₁, b} : Finset (Fin 6)).card = 2 := Finset.card_pair hb1.symm
      have hc2 : ({k₂, b} : Finset (Fin 6)).card = 2 := Finset.card_pair hb2.symm
      have hk12 : k₁.1 ≠ k₂.1 := Fin.val_ne_of_ne hkk
      have hb1' : b.1 ≠ k₁.1 := Fin.val_ne_of_ne hb1
      have hb2' : b.1 ≠ k₂.1 := Fin.val_ne_of_ne hb2
      have hsub :
          splitTwoTwoVec {0, 1} {k₁, b} - splitTwoTwoVec {0, 1} {k₂, b} =
            Pi.single ⟨4 + k₁.1, by omega⟩ (1 : ℝ) - Pi.single ⟨4 + k₂.1, by omega⟩ (1 : ℝ) := by
        ext i
        simp only [Pi.sub_apply, Pi.single_apply, splitTwoTwoVec, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        split_ifs <;> dsimp at * <;> (try omega) <;> ring
      rw [← hsub]
      exact sp.sub_mem
        (hmem (splitTwoTwoVec_mem_invDimCounterexampleSet hS hc1))
        (hmem (splitTwoTwoVec_mem_invDimCounterexampleSet hS hc2))
  have hsingle6 : ∀ k : Fin 6, Pi.single ⟨4 + k.1, by omega⟩ (1 : ℝ) ∈ sp := by
    intro k
    let k' : Fin 6 := ⟨(k.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩
    have hkk' : k ≠ k' := by
      intro h
      have hv := congr_arg Fin.val h
      dsimp [k'] at hv; omega
    have hkk'' : k.1 ≠ k'.1 := Fin.val_ne_of_ne hkk'
    have hS : ({(0 : Fin 4), 1} : Finset (Fin 4)).card = 2 := by decide
    have hT : ({k, k'} : Finset (Fin 6)).card = 2 := Finset.card_pair hkk'
    have hadd :
        splitTwoTwoVec {0, 1} {k, k'} -
            Pi.single (0 : Fin 10) (1 : ℝ) - Pi.single (1 : Fin 10) (1 : ℝ) +
            (Pi.single ⟨4 + k.1, by omega⟩ (1 : ℝ) - Pi.single ⟨4 + k'.1, by omega⟩ (1 : ℝ)) =
          (2 : ℝ) • Pi.single ⟨4 + k.1, by omega⟩ (1 : ℝ) := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        splitTwoTwoVec, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      split_ifs <;> dsimp at * <;> (try omega) <;> ring
    have h2 : (2 : ℝ) • Pi.single ⟨4 + k.1, by omega⟩ (1 : ℝ) ∈ sp := by
      rw [← hadd]
      exact sp.add_mem
        (sp.sub_mem
          (sp.sub_mem (hmem (splitTwoTwoVec_mem_invDimCounterexampleSet hS hT)) (hsingle4 0))
          (hsingle4 1))
        (hdiff6 k k')
    simpa [smul_smul] using sp.smul_mem ((2 : ℝ)⁻¹) h2
  rw [eq_top_iff]
  intro y _
  have hy : y = ∑ i : Fin 10, y i • Pi.single i (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  rw [hy]
  refine sp.sum_mem fun i _ ↦ sp.smul_mem (y i) ?_
  by_cases hi : i.1 < 4
  · simpa using hsingle4 ⟨i.1, hi⟩
  · simpa [show 4 + (i.1 - 4) = i.1 by omega] using hsingle6 ⟨i.1 - 4, by omega⟩

private lemma inv_dim_not_mem_invDimCounterexamplePolytope :
    (fun _ : Fin 10 ↦ (10 : ℝ)⁻¹) ∉ scaledActionPolytope 4 invDimCounterexampleSet := by
  intro hmem
  rcases mem_scaledActionPolytope_iff.mp hmem with ⟨x, hx, hxq⟩
  have hconv : Convex ℝ {y : Fin 10 → ℝ | (2 : ℝ) ≤ ∑ j : Fin 4, y ⟨j.1, by omega⟩} := by
    intro u hu v hv a b ha hb hab
    change (2 : ℝ) ≤ ∑ j : Fin 4, u ⟨j.1, by omega⟩ at hu
    change (2 : ℝ) ≤ ∑ j : Fin 4, v ⟨j.1, by omega⟩ at hv
    change (2 : ℝ) ≤ ∑ j : Fin 4, (a * u ⟨j.1, by omega⟩ + b * v ⟨j.1, by omega⟩)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith
  have hx_ge : (2 : ℝ) ≤ ∑ j : Fin 4, x ⟨j.1, by omega⟩ := by
    refine convexHull_min (fun M hM ↦ ?_) hconv (mem_actionConvexHull_iff.mp hx)
    rcases Finset.mem_insert.mp hM with rfl | himg
    · simp [splitFourZeroVec]; norm_num
    · rcases Finset.mem_image.mp himg with ⟨⟨S, T⟩, hST, rfl⟩
      have hSc : S.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hST).1).2
      have h1 : ∑ j : Fin 4, splitTwoTwoVec S T ⟨j.1, by omega⟩ = (S.card : ℝ) := by
        have : ∀ j : Fin 4, splitTwoTwoVec S T ⟨j.1, by omega⟩ = if j ∈ S then 1 else 0 := by
          intro j; simp [splitTwoTwoVec, j.2]
        simp_rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      change (2 : ℝ) ≤ _
      rw [h1, hSc]
      norm_num
  have hq_ge : (1 : ℝ) / 2 ≤ ∑ j : Fin 4, (10 : ℝ)⁻¹ := by
    have hsum : ∑ j : Fin 4, (4 : ℝ)⁻¹ * x ⟨j.1, by omega⟩ = ∑ j : Fin 4, (10 : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hxq ⟨j.1, by omega⟩
    rw [← hsum, ← Finset.mul_sum]
    linarith
  norm_num at hq_ge

private lemma card_filter_powersetCard_two_fin4 (j₁ j₂ : Fin 4) :
    ((Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))).filter
      fun S ↦ j₁ ∈ S ∧ j₂ ∈ S).card = if j₁ = j₂ then 3 else 1 := by
  revert j₁ j₂; decide

private lemma card_filter_powersetCard_two_fin6 (k₁ k₂ : Fin 6) :
    ((Finset.powersetCard 2 (Finset.univ : Finset (Fin 6))).filter
      fun T ↦ k₁ ∈ T ∧ k₂ ∈ T).card = if k₁ = k₂ then 5 else 1 := by
  revert k₁ k₂; decide

private lemma card_filter_powersetCard_two_fin4_single (j : Fin 4) :
    ((Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))).filter fun S ↦ j ∈ S).card = 3 := by
  revert j; decide

private lemma card_filter_powersetCard_two_fin6_single (k : Fin 6) :
    ((Finset.powersetCard 2 (Finset.univ : Finset (Fin 6))).filter fun T ↦ k ∈ T).card = 5 := by
  revert k; decide

private def invDimP4 : Finset (Finset (Fin 4)) :=
  Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))

private def invDimP6 : Finset (Finset (Fin 6)) :=
  Finset.powersetCard 2 (Finset.univ : Finset (Fin 6))

private def invDimP2 : Finset (Finset (Fin 4) × Finset (Fin 6)) :=
  invDimP4 ×ˢ invDimP6

private lemma card_invDimP4 : invDimP4.card = 6 := by decide
private lemma card_invDimP6 : invDimP6.card = 15 := by decide
private lemma card_invDimP2 : invDimP2.card = 90 := by
  rw [invDimP2, Finset.card_product, card_invDimP4, card_invDimP6]

private lemma isProbDist_uniformInvDimP2 :
    ProbabilityTheory.IsProbDist (fun _ : invDimP2 ↦ (90 : ℝ)⁻¹) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun _ ↦ by positivity, ?_⟩
  simp [card_invDimP2]

private noncomputable def uniformInvDimP2PMF : PMF invDimP2 :=
  isProbDist_uniformInvDimP2.toPMF

private lemma toReal_uniformInvDimP2PMF (p : invDimP2) :
    (uniformInvDimP2PMF p).toReal = (90 : ℝ)⁻¹ :=
  ProbabilityTheory.IsProbDist.toReal_toPMF_apply isProbDist_uniformInvDimP2 p

private noncomputable def invDimMapP2 (p : invDimP2) : invDimCounterexampleSet :=
  ⟨splitTwoTwoVec p.1.1 p.1.2,
    splitTwoTwoVec_mem_invDimCounterexampleSet
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp p.2).1).2
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp p.2).2).2⟩

private noncomputable def invDimS2PMF : PMF invDimCounterexampleSet :=
  uniformInvDimP2PMF.map invDimMapP2

private noncomputable def invDimStarPMF : PMF invDimCounterexampleSet :=
  PMF.pure ⟨splitFourZeroVec, splitFourZeroVec_mem_invDimCounterexampleSet⟩

private noncomputable def invDimJohnPMF : PMF invDimCounterexampleSet :=
  mixPMF (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 : ℝ) / 4 ≤ 1) invDimS2PMF invDimStarPMF

private lemma sum_invDimS2PMF_mul (f : invDimCounterexampleSet → ℝ) :
    ∑ M : invDimCounterexampleSet, (invDimS2PMF M).toReal * f M =
      (90 : ℝ)⁻¹ * ∑ p : invDimP2, f (invDimMapP2 p) := by
  have hmap : ∀ M : invDimCounterexampleSet,
      (invDimS2PMF M).toReal =
        ∑ p : invDimP2, if M = invDimMapP2 p then (uniformInvDimP2PMF p).toReal else 0 := by
    intro M
    rw [invDimS2PMF, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun p _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ p : invDimP2,
      ∑ M : invDimCounterexampleSet,
          (if M = invDimMapP2 p then (uniformInvDimP2PMF p).toReal else 0) * f M =
        (90 : ℝ)⁻¹ * f (invDimMapP2 p) := fun p ↦ by
    rw [Finset.sum_eq_single (invDimMapP2 p)]
    · simp [toReal_uniformInvDimP2PMF]
    · intro M _ hM; simp [hM]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, ← Finset.mul_sum]

private lemma invDimJohnPMF_quad_ge (x : Fin 10 → ℝ) :
    (1 : ℝ) / 10 * dotProduct x x ≤ dotProduct x (coOccurrenceMatrix invDimJohnPMF *ᵥ x) := by
  let y : Fin 4 → ℝ := fun j ↦ x ⟨j.1, by omega⟩
  let z : Fin 6 → ℝ := fun k ↦ x ⟨4 + k.1, by omega⟩
  let sy : ℝ := ∑ j : Fin 4, y j
  let sz : ℝ := ∑ k : Fin 6, z k
  have hxx : dotProduct x x = dotProduct y y + dotProduct z z := by
    simp only [dotProduct]; exact sum_fin_ten_split (fun i ↦ x i * x i)
  have hdot_S2 : ∀ S ∈ invDimP4, ∀ T ∈ invDimP6,
      dotProduct (splitTwoTwoVec S T) x = (∑ j ∈ S, y j) + ∑ k ∈ T, z k := by
    intro S _ T _
    simp only [dotProduct]
    rw [sum_fin_ten_split]
    congr 1
    · have : ∀ j : Fin 4, splitTwoTwoVec S T ⟨j.1, by omega⟩ * x ⟨j.1, by omega⟩ =
          if j ∈ S then y j else 0 := fun j ↦ by simp [splitTwoTwoVec, j.2, y]
      simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]
    · have : ∀ k : Fin 6, splitTwoTwoVec S T ⟨4 + k.1, by omega⟩ * x ⟨4 + k.1, by omega⟩ =
          if k ∈ T then z k else 0 := fun k ↦ by
        have hk : ¬ (4 + k.1 < 4) := by omega
        simp [splitTwoTwoVec, hk, z]
      simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum_y1 : ∑ S ∈ invDimP4, ∑ j ∈ S, y j = 3 * sy := by
    have hrewrite : ∀ S ∈ invDimP4, ∑ j ∈ S, y j = ∑ j : Fin 4, if j ∈ S then y j else 0 :=
      fun S _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hterm : ∀ j : Fin 4, (∑ S ∈ invDimP4, if j ∈ S then y j else 0) = 3 * y j := fun j ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        invDimP4, card_filter_powersetCard_two_fin4_single j]
      norm_num
    simp_rw [hterm, ← Finset.mul_sum]; rfl
  have hsum_z1 : ∑ T ∈ invDimP6, ∑ k ∈ T, z k = 5 * sz := by
    have hrewrite : ∀ T ∈ invDimP6, ∑ k ∈ T, z k = ∑ k : Fin 6, if k ∈ T then z k else 0 :=
      fun T _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hterm : ∀ k : Fin 6, (∑ T ∈ invDimP6, if k ∈ T then z k else 0) = 5 * z k := fun k ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        invDimP6, card_filter_powersetCard_two_fin6_single k]
      norm_num
    simp_rw [hterm, ← Finset.mul_sum]; rfl
  have hsum_y2 : ∑ S ∈ invDimP4, (∑ j ∈ S, y j) ^ 2 = 2 * dotProduct y y + sy ^ 2 := by
    have hsq : ∀ S ∈ invDimP4, (∑ j ∈ S, y j) ^ 2 =
        ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, if j₁ ∈ S ∧ j₂ ∈ S then y j₁ * y j₂ else 0 := by
      intro S _
      have hS_eq : ∑ j ∈ S, y j = ∑ j : Fin 4, if j ∈ S then y j else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hS_eq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    have hswap : ∀ j₁ : Fin 4,
        (∑ S ∈ invDimP4, ∑ j₂ : Fin 4, if j₁ ∈ S ∧ j₂ ∈ S then y j₁ * y j₂ else 0) =
          ∑ j₂ : Fin 4, (if j₁ = j₂ then (3 : ℝ) else 1) * (y j₁ * y j₂) := by
      intro j₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        invDimP4, card_filter_powersetCard_two_fin4 j₁ j₂]
      split_ifs <;> norm_num
    simp_rw [hswap]
    have hsplit : ∀ j₁ j₂ : Fin 4,
        (if j₁ = j₂ then (3 : ℝ) else 1) * (y j₁ * y j₂) =
          (if j₁ = j₂ then 2 * (y j₁ * y j₂) else 0) + y j₁ * y j₂ := by
      intro j₁ j₂; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hd1 : ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, (if j₁ = j₂ then 2 * (y j₁ * y j₂) else 0) =
        2 * dotProduct y y := by
      simp [dotProduct, Finset.mul_sum]
    have hd2 : ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, y j₁ * y j₂ = sy ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sy, sq]
    rw [hd1, hd2]
  have hsum_z2 : ∑ T ∈ invDimP6, (∑ k ∈ T, z k) ^ 2 = 4 * dotProduct z z + sz ^ 2 := by
    have hsq : ∀ T ∈ invDimP6, (∑ k ∈ T, z k) ^ 2 =
        ∑ k₁ : Fin 6, ∑ k₂ : Fin 6, if k₁ ∈ T ∧ k₂ ∈ T then z k₁ * z k₂ else 0 := by
      intro T _
      have hT_eq : ∑ k ∈ T, z k = ∑ k : Fin 6, if k ∈ T then z k else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hT_eq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    have hswap : ∀ k₁ : Fin 6,
        (∑ T ∈ invDimP6, ∑ k₂ : Fin 6, if k₁ ∈ T ∧ k₂ ∈ T then z k₁ * z k₂ else 0) =
          ∑ k₂ : Fin 6, (if k₁ = k₂ then (5 : ℝ) else 1) * (z k₁ * z k₂) := by
      intro k₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        invDimP6, card_filter_powersetCard_two_fin6 k₁ k₂]
      split_ifs <;> norm_num
    simp_rw [hswap]
    have hsplit : ∀ k₁ k₂ : Fin 6,
        (if k₁ = k₂ then (5 : ℝ) else 1) * (z k₁ * z k₂) =
          (if k₁ = k₂ then 4 * (z k₁ * z k₂) else 0) + z k₁ * z k₂ := by
      intro k₁ k₂; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hd1 : ∑ k₁ : Fin 6, ∑ k₂ : Fin 6, (if k₁ = k₂ then 4 * (z k₁ * z k₂) else 0) =
        4 * dotProduct z z := by
      simp [dotProduct, Finset.mul_sum]
    have hd2 : ∑ k₁ : Fin 6, ∑ k₂ : Fin 6, z k₁ * z k₂ = sz ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sz, sq]
    rw [hd1, hd2]
  have hP2_sum : ∑ p : invDimP2, (dotProduct (invDimMapP2 p).1 x) ^ 2 =
      30 * dotProduct y y + 24 * dotProduct z z +
        15 * sy ^ 2 + 30 * sy * sz + 6 * sz ^ 2 := by
    have hg_coe : ∑ p : invDimP2, (dotProduct (invDimMapP2 p).1 x) ^ 2 =
        ∑ p ∈ invDimP2, (dotProduct (splitTwoTwoVec p.1 p.2) x) ^ 2 :=
      Finset.sum_coe_sort invDimP2 fun p ↦ (dotProduct (splitTwoTwoVec p.1 p.2) x) ^ 2
    rw [hg_coe, invDimP2, Finset.sum_product]
    have hinner : ∀ S ∈ invDimP4,
        (∑ T ∈ invDimP6, (dotProduct (splitTwoTwoVec S T) x) ^ 2) =
          15 * (∑ j ∈ S, y j) ^ 2 + 2 * (∑ j ∈ S, y j) * (5 * sz) +
            (4 * dotProduct z z + sz ^ 2) := fun S hS ↦ by
      have hrew : ∀ T ∈ invDimP6, (dotProduct (splitTwoTwoVec S T) x) ^ 2 =
          (∑ j ∈ S, y j) ^ 2 + 2 * (∑ j ∈ S, y j) * (∑ k ∈ T, z k) +
            (∑ k ∈ T, z k) ^ 2 := fun T hT ↦ by
        rw [hdot_S2 S hS T hT]; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, card_invDimP6, nsmul_eq_mul, hsum_z2]
      congr 1
      simp_rw [mul_assoc, ← Finset.mul_sum, hsum_z1]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_y2, Finset.sum_const, card_invDimP4, nsmul_eq_mul]
    have hmid : ∑ S ∈ invDimP4, 2 * (∑ j ∈ S, y j) * (5 * sz) = 30 * sy * sz := by
      simp_rw [show ∀ S : Finset (Fin 4), 2 * (∑ j ∈ S, y j) * (5 * sz) =
          (10 * sz) * (∑ j ∈ S, y j) from fun S ↦ by ring,
        ← Finset.mul_sum, hsum_y1]
      ring
    rw [hmid]
    ring
  have hdot_star : dotProduct splitFourZeroVec x = sy := by
    simp only [dotProduct, sy, y]
    rw [sum_fin_ten_split]
    have h1 : ∑ j : Fin 4, splitFourZeroVec ⟨j.1, by omega⟩ * x ⟨j.1, by omega⟩ =
        ∑ j : Fin 4, x ⟨j.1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by simp [splitFourZeroVec, j.2]
    have h2 : ∑ k : Fin 6, splitFourZeroVec ⟨4 + k.1, by omega⟩ * x ⟨4 + k.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk : ¬ (4 + k.1 < 4) := by omega
        simp [splitFourZeroVec, hk]
    rw [h1, h2, add_zero]
  have hS2_quad : dotProduct x (coOccurrenceMatrix invDimS2PMF *ᵥ x) =
      (1 : ℝ) / 3 * dotProduct y y + 4 / 15 * dotProduct z z +
        1 / 6 * sy ^ 2 + 1 / 3 * sy * sz + 1 / 15 * sz ^ 2 := by
    rw [dotProduct_coOccurrenceMatrix_mulVec,
      sum_invDimS2PMF_mul (fun M ↦ (dotProduct M.1 x) ^ 2), hP2_sum]
    ring
  have hStar_quad : dotProduct x (coOccurrenceMatrix invDimStarPMF *ᵥ x) = sy ^ 2 := by
    rw [dotProduct_coOccurrenceMatrix_mulVec]
    have hsingle : ∀ M : invDimCounterexampleSet,
        (invDimStarPMF M).toReal * (dotProduct M.1 x) ^ 2 =
          if M = ⟨splitFourZeroVec, splitFourZeroVec_mem_invDimCounterexampleSet⟩
          then sy ^ 2 else 0 := fun M ↦ by
      by_cases hM : M = ⟨splitFourZeroVec, splitFourZeroVec_mem_invDimCounterexampleSet⟩
      · subst hM; simp [invDimStarPMF, hdot_star]
      · simp [invDimStarPMF, hM]
    rw [Finset.sum_congr rfl fun M _ ↦ hsingle M, Finset.sum_ite_eq']
    simp
  have hmix : dotProduct x (coOccurrenceMatrix invDimJohnPMF *ᵥ x) =
      (3 / 4 : ℝ) * dotProduct x (coOccurrenceMatrix invDimS2PMF *ᵥ x) +
        (1 / 4 : ℝ) * dotProduct x (coOccurrenceMatrix invDimStarPMF *ᵥ x) := by
    rw [invDimJohnPMF, coOccurrenceMatrix_mixPMF, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hmix, hS2_quad, hStar_quad, hxx]
  have hform :
      (3 / 4 : ℝ) * (1 / 3 * dotProduct y y + 4 / 15 * dotProduct z z +
          1 / 6 * sy ^ 2 + 1 / 3 * sy * sz + 1 / 15 * sz ^ 2) +
        1 / 4 * sy ^ 2 - 1 / 10 * (dotProduct y y + dotProduct z z) =
        3 / 20 * dotProduct y y + 1 / 10 * dotProduct z z +
          3 / 8 * (sy + 1 / 3 * sz) ^ 2 + 1 / 120 * sz ^ 2 := by
    ring
  have hyy : 0 ≤ dotProduct y y := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (y j)
  have hzz : 0 ≤ dotProduct z z := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (z k)
  linarith [sq_nonneg (sy + 1 / 3 * sz), sq_nonneg sz]

/-- Explicit $d = 10, m = 4$ uniform combinatorial action set satisfying full span, exact
barycentric spanner existence, and John's condition $\exists \mu', 1/d \le
\lambda_{\min}(\Sigma(\mu'))$, for which Algorithm 2's unprojected initialization
$q_1 = [1/d, \dots, 1/d]$ (`5-combcp.tex:9, 17`) lies strictly outside `scaledActionPolytope 4 A`.
-/
theorem exists_uniformCombActionSet_john_inv_dim_not_mem_polytope :
    ∃ (A : Finset (Fin 10 → ℝ)) (b : Fin 10 → Fin 10 → ℝ)
      (_hb₁ : Optimization.IsApproxBarycentricSpanner 1 (A : Set (Fin 10 → ℝ)) b)
      (_hb₂ : Optimization.IsApproxBarycentricSpanner 2 (A : Set (Fin 10 → ℝ)) b)
      (_hspan : Submodule.span ℝ (A : Set (Fin 10 → ℝ)) = ⊤),
      IsUniformCombActionSet 4 A ∧
      (∃ μ' : PMF A,
        1 / (10 : ℝ) ≤ minEigenvalue (by decide : 1 ≤ 10) (isHermitian_coOccurrenceMatrix μ')) ∧
      (fun _ : Fin 10 ↦ (10 : ℝ)⁻¹) ∉ scaledActionPolytope 4 A := by
  classical
  have hA := isUniformCombActionSet_invDimCounterexampleSet
  have hspan := span_invDimCounterexampleSet_eq_top
  obtain ⟨b, hb₁⟩ :=
    Optimization.exists_one_approxBarycentricSpanner invDimCounterexampleSet.finite_toSet.isCompact
      hspan
  have hb₂ : Optimization.IsApproxBarycentricSpanner 2
      (invDimCounterexampleSet : Set (Fin 10 → ℝ)) b :=
    hb₁.mono (by norm_num)
  refine ⟨invDimCounterexampleSet, b, hb₁, hb₂, hspan, hA, ⟨invDimJohnPMF, ?_⟩,
    inv_dim_not_mem_invDimCounterexamplePolytope⟩
  let hS := isHermitian_coOccurrenceMatrix invDimJohnPMF
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_minEigenvalue (by decide : 1 ≤ 10) hS
  let u : Fin 10 → ℝ := (hS.eigenvectorBasis i).ofLp
  have huu : dotProduct u u = 1 := by
    have hnorm : inner ℝ (hS.eigenvectorBasis i) (hS.eigenvectorBasis i) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hS.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [PiLp.inner_apply] at hnorm
    simpa only [u, dotProduct, RCLike.inner_apply, conj_trivial] using hnorm
  have hSu :
      dotProduct u (coOccurrenceMatrix invDimJohnPMF *ᵥ u) =
        minEigenvalue (by decide : 1 ≤ 10) hS := by
    have hmul : coOccurrenceMatrix invDimJohnPMF *ᵥ u = hS.eigenvalues i • u := by
      simpa [u] using hS.mulVec_eigenvectorBasis i
    rw [hmul, dotProduct_smul, smul_eq_mul, huu, mul_one, hi]
  have hge := invDimJohnPMF_quad_ge u
  rwa [huu, mul_one, hSu] at hge

/-! ### 4. Counterexample ($m = 1, 0 \in A$) to Unrestricted $|\mathcal{A}| \le d^m$ -/

/-- Explicit full-rank combinatorial action set at $d = 2, m = 1$ containing $0$ with
$|\mathcal{A}| = 3 > 2^1$, witnessing that `appendix.tex:916` ($|\mathcal{A}| \le d^m$) fails
when $m = 1$ and $0 \in \mathcal{A}$. -/
theorem exists_isCombActionSet_one_card_gt_pow :
    ∃ (A : Finset (Fin 2 → ℝ)),
      IsCombActionSet 1 A ∧
      Submodule.span ℝ (A : Set (Fin 2 → ℝ)) = ⊤ ∧
      (2 : ℕ) ^ 1 < A.card := by
  classical
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  let A : Finset (Fin 2 → ℝ) := {0, e0, e1}
  have h0_ne_e0 : (0 : Fin 2 → ℝ) ≠ e0 := fun h ↦ by
    have := congr_fun h 0; simp [e0] at this
  have h0_ne_e1 : (0 : Fin 2 → ℝ) ≠ e1 := fun h ↦ by
    have := congr_fun h 1; simp [e1] at this
  have he0_ne_e1 : e0 ≠ e1 := fun h ↦ by
    have := congr_fun h 0; simp [e0, e1] at this
  have hcard : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h0_ne_e0, h0_ne_e1]),
      Finset.card_pair he0_ne_e1]
  have hA : IsCombActionSet 1 A := by
    rw [isCombActionSet_iff]
    refine ⟨⟨0, by simp [A]⟩, by decide, fun M hM ↦ ?_⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl
    · refine ⟨isBinaryVector_iff.mpr fun i ↦ by simp, by simp⟩
    · refine ⟨isBinaryVector_iff.mpr fun i ↦ ?_, by simp [e0]⟩
      fin_cases i <;> simp [e0]
    · refine ⟨isBinaryVector_iff.mpr fun i ↦ ?_, by simp [e1]⟩
      fin_cases i <;> simp [e1]
  have hspan : Submodule.span ℝ (A : Set (Fin 2 → ℝ)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y = y 0 • e0 + y 1 • e1 := by
      ext i; fin_cases i <;> simp [e0, e1]
    rw [hy]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [A])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [A])))
  exact ⟨A, hA, hspan, by omega⟩

end Papers.arxiv_2602_02087
