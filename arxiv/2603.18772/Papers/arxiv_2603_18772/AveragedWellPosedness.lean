module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On
   single-frequency asymptotics for the Maxwell-Bloch equations: mixed states",
   arXiv:2603.18772v5, https://arxiv.org/abs/2603.18772v5. Original paper copyright (c) 2026
   A. I. Komech, E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_18772.TubularMeasure

import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-!
# Global Well-Posedness and Invariants of the Averaged System

Formalization of the norm conservation laws, a priori Maxwell bounds, and global forward
existence and uniqueness on `[0, \infty)` for the averaged Maxwell--Bloch system `\eqref{aveq}`
(Sections 4 and 7) of Komech and Kopylova, *On single-frequency asymptotics for the
Maxwell--Bloch equations: mixed states* (`arXiv:2603.18772`).

## Main declarations

- `IsAveragedODESol.norm_S_sq_const`, `IsAveragedODESol.norm_S_const`,
  `IsAveragedODESol.mem_blochBall_of_initial`: conservation of $\|\mathbf{S}(t)\|$ and forward
  invariance of the Bloch ball $\mathbb{B}$ along `\eqref{aveq}`.
- `IsAveragedODESol.maxwell_norm_sq_le`: uniform a priori bound
  $\|\overline{\mathbf{M}}(t)\|^2 \le \|\overline{\mathbf{M}}(0)\|^2 + (\varkappa_1/\gamma_1)^2$.
- `avgFieldTrunc`: radially clamped averaged vector field.
- `eqOn_of_isAveragedODESol`, `existsUnique_isAveragedODESol`: global existence and uniqueness on
  `[0, \infty)` of solutions to `\eqref{aveq}`.

## Source correspondence

- §4 / §7 (`\eqref{aveq}`): `IsAveragedODESol.norm_S_const`,
  `IsAveragedODESol.mem_blochBall_of_initial`, `IsAveragedODESol.maxwell_norm_sq_le`,
  `eqOn_of_isAveragedODESol`, `existsUnique_isAveragedODESol`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_18772

private lemma eq_of_hasDerivWithinAt_zero_Ici_right {V : ℝ → ℝ}
    (hV : ContinuousOn V (Ici 0)) (hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V 0 (Ici s) s)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : V t = V 0 := by
  have hle : V t ≤ V 0 := by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hV hVd
      (fun _ _ ↦ by simp) ht
  have hge : -V t ≤ -V 0 := by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hV.neg
      (fun s hs ↦ (hVd s hs).neg) (fun _ _ ↦ by simp) ht
  linarith

private lemma exists_first_ge_of_continuousOn {g : ℝ → ℝ} {t B : ℝ} (ht : 0 ≤ t)
    (hg : ContinuousOn g (Icc 0 t)) (hg0 : g 0 < B) (hgt : B ≤ g t) :
    ∃ tstar ∈ Ioc 0 t, g tstar = B ∧ ∀ s ∈ Ico 0 tstar, g s < B := by
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ g s}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hgt⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hlt : 0 < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hneg : ∀ s ∈ Ico 0 tstar, g s < B := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : g tstar ≤ B := by
    have hcont : ContinuousWithinAt g (Ico 0 tstar) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le)
  exact ⟨tstar, ⟨hlt, hmem.1.2⟩, le_antisymm hle hmem.2, hneg⟩

/-! ### 1. Global Well-Posedness and Invariants of the Averaged System (`\eqref{aveq}`) -/

section AveragedWellPosedness

/-- Conservation of `‖S(t)‖^2` along any solution of the averaged equations `\eqref{aveq}`. -/
theorem IsAveragedODESol.norm_S_sq_const {P : MBEParams} {A0 : ℂ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : ‖S t‖ ^ 2 = ‖S 0‖ ^ 2 := by
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ ‖S τ‖ ^ 2) 0 (Ici u) u := fun u hu ↦ by
    have h1 := ODE.hasDerivWithinAt_norm_sq ((h.hasDerivWithinAt_S hu).mono (Ici_subset_Ici.mpr hu))
    refine h1.congr_deriv ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial, PiLp.smul_apply, smul_eq_mul, avgBlochField_apply_zero,
      avgBlochField_apply_one, avgBlochField_apply_two]
    ring
  exact eq_of_hasDerivWithinAt_zero_Ici_right (h.continuousOn_S.norm.pow 2) hd ht

/-- Conservation of `‖S(t)‖` along any solution of the averaged equations `\eqref{aveq}`. -/
theorem IsAveragedODESol.norm_S_const {P : MBEParams} {A0 : ℂ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : ‖S t‖ = ‖S 0‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.norm_S_sq_const ht)

/-- Forward invariance of `blochBall` under the averaged equations `\eqref{aveq}`. -/
theorem IsAveragedODESol.mem_blochBall_of_initial {P : MBEParams} {A0 : ℂ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S) (h0 : S 0 ∈ blochBall)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : S t ∈ blochBall := by
  rw [mem_blochBall_iff, h.norm_S_const ht]
  exact h0

private lemma avg_maxwell_deriv_bound {p g1 k1 mre mim s0 s1 : ℝ}
    (hp : 0 < p) (hg1 : 0 < g1) (hS : s0 ^ 2 + s1 ^ 2 ≤ 1) :
    -(p * g1) * (mre ^ 2 + mim ^ 2) + p * k1 * (mre * s0 + mim * s1) ≤
      -(p * g1 / 2) * (mre ^ 2 + mim ^ 2) + p * k1 ^ 2 / (2 * g1) := by
  have hsq : 0 ≤ p * ((g1 * mre - k1 * s0) ^ 2 + (g1 * mim - k1 * s1) ^ 2) := by positivity
  have hid : 2 * g1 * (p * k1 * (mre * s0 + mim * s1)) +
      p * ((g1 * mre - k1 * s0) ^ 2 + (g1 * mim - k1 * s1) ^ 2) =
      2 * g1 * ((p * g1 / 2) * (mre ^ 2 + mim ^ 2) +
        (p * k1 ^ 2 / (2 * g1)) * (s0 ^ 2 + s1 ^ 2)) := by
    field_simp [hg1.ne']; ring
  have hc_bd : (p * k1 ^ 2 / (2 * g1)) * (s0 ^ 2 + s1 ^ 2) ≤ p * k1 ^ 2 / (2 * g1) := by
    have hcp : 0 ≤ p * k1 ^ 2 / (2 * g1) := by positivity
    nlinarith
  nlinarith

/-- Uniform a priori bound `‖M(t)‖^2 ≤ ‖M(0)‖^2 + (κ₁/γ₁)^2` for solutions of `\eqref{aveq}`
with `0 < P.p` and `S 0 ∈ blochBall`. -/
theorem IsAveragedODESol.maxwell_norm_sq_le {P : MBEParams} (hp : 0 < P.p) {A0 : ℂ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S) (h0 : S 0 ∈ blochBall)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ‖M t‖ ^ 2 ≤ ‖M 0‖ ^ 2 + (P.kappa1 / P.gamma1) ^ 2 := by
  have hg1 : 0 < P.gamma1 := P.gamma1_pos hp
  let μ : ℝ := P.p * P.gamma1 / 2
  let c : ℝ := P.p * P.kappa1 ^ 2 / (2 * P.gamma1)
  have hμ : 0 < μ := by positivity
  let V : ℝ → ℝ := fun τ ↦ ‖M τ‖ ^ 2
  let V' : ℝ → ℝ := fun τ ↦
    2 * ((M τ).re * (P.p * avgMaxwellField P (M τ) (S τ)).re +
      (M τ).im * (P.p * avgMaxwellField P (M τ) (S τ)).im)
  have hV_cont : ContinuousOn V (Ici 0) := h.continuousOn_M.norm.pow 2
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have h1 := ODE.hasDerivWithinAt_norm_sq ((h.hasDerivWithinAt_M hs).mono (Ici_subset_Ici.mpr hs))
    refine h1.congr_deriv ?_
    dsimp only [V']
    simp only [Complex.inner, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hle : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -μ * V s + c := fun s hs ↦ by
    have hS_sq : S s 0 ^ 2 + S s 1 ^ 2 ≤ 1 := by
      have hB := mem_blochBall_iff_sum_sq.mp (h.mem_blochBall_of_initial h0 hs)
      linarith [sq_nonneg (S s 2)]
    have hM_sq : V s = (M s).re ^ 2 + (M s).im ^ 2 := by
      dsimp only [V]; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have hV'_eq : V' s = -(P.p * P.gamma1) * ((M s).re ^ 2 + (M s).im ^ 2) +
        P.p * P.kappa1 * ((M s).re * S s 0 + (M s).im * S s 1) := by
      dsimp only [V']
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, avgMaxwellField_re, avgMaxwellField_im]
      ring
    rw [hV'_eq, hM_sq]
    exact avg_maxwell_deriv_bound hp hg1 hS_sq
  have hcomp := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ hV_cont hVd hle ht
  have hratio : c / μ = (P.kappa1 / P.gamma1) ^ 2 := by
    dsimp only [c, μ]; field_simp [hp.ne', hg1.ne']
  have hexp_le : 1 - Real.exp (-μ * t) ≤ 1 := by linarith [Real.exp_pos (-μ * t)]
  have hexp0 : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ t from ht])
  have hV0 : 0 ≤ V 0 := sq_nonneg _
  have hcr : 0 ≤ c / μ := div_nonneg (by positivity) hμ.le
  calc V t ≤ V 0 * Real.exp (-μ * t) + (c / μ) * (1 - Real.exp (-μ * t)) := hcomp
    _ ≤ V 0 * 1 + (c / μ) * 1 := by nlinarith
    _ = ‖M 0‖ ^ 2 + (P.kappa1 / P.gamma1) ^ 2 := by rw [hratio]; ring

/-- Clamped averaged vector field making both `M` and `S` globally Lipschitz on
`ℂ × EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def avgFieldTrunc (P : MBEParams) (A0 : ℂ) (R_M R_S : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  avgField P A0 (normClamp R_M X.1, normClamp R_S X.2)

private noncomputable def avgTruncLipConst (P : MBEParams) (A0 : ℂ) (R_M R_S : ℝ) : ℝ :=
  |P.p| * ((|P.gamma1| + P.kappa1) +
    2 * P.bParam * (2 * R_S + 2 * (R_M + ‖A0‖)))

private lemma abs_mul_sub_mul_le {a b a' b' Ba Bb Ba' Bb' : ℝ}
    (ha : |a| ≤ Ba) (hb : |b - b'| ≤ Bb) (ha' : |a - a'| ≤ Ba') (hb' : |b'| ≤ Bb') :
    |a * b - a' * b'| ≤ Ba * Bb + Ba' * Bb' := by
  have hid : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha))
    (mul_le_mul ha' hb' (abs_nonneg _) ((abs_nonneg (a - a')).trans ha'))

private lemma avgFieldTrunc_lip (P : MBEParams) (A0 : ℂ) {R_M R_S : ℝ} (hRM : 0 ≤ R_M)
    (hRS : 0 ≤ R_S) (u v : ℂ × EuclideanSpace ℝ (Fin 3)) :
    ‖P.p • avgFieldTrunc P A0 R_M R_S u - P.p • avgFieldTrunc P A0 R_M R_S v‖ ≤
      avgTruncLipConst P A0 R_M R_S * ‖u - v‖ := by
  have hbP : 0 < P.bParam := P.bParam_pos
  have hk1 : 0 < P.kappa1 := P.kappa1_pos
  have hu1 : ‖u.1 - v.1‖ ≤ ‖u - v‖ := norm_fst_le (u - v)
  have hu2 : ‖u.2 - v.2‖ ≤ ‖u - v‖ := norm_snd_le (u - v)
  let mu := normClamp R_M u.1
  let mv := normClamp R_M v.1
  let su := normClamp R_S u.2
  let sv := normClamp R_S v.2
  have hmu_bd : ‖mu‖ ≤ R_M := norm_normClamp_le hRM u.1
  have hmv_bd : ‖mv‖ ≤ R_M := norm_normClamp_le hRM v.1
  have hsu_bd : ‖su‖ ≤ R_S := norm_normClamp_le hRS u.2
  have hm_diff : ‖mu - mv‖ ≤ 2 * ‖u - v‖ :=
    (norm_normClamp_sub_normClamp_le hRM u.1 v.1).trans (by linarith)
  have hs_diff : ‖su - sv‖ ≤ 2 * ‖u - v‖ :=
    (norm_normClamp_sub_normClamp_le hRS u.2 v.2).trans (by linarith)
  have hs_coord : ∀ k : Fin 3, |su k - sv k| ≤ 2 * ‖u - v‖ := fun k ↦
    (PiLp.norm_apply_le (su - sv) k).trans hs_diff
  have hsu_coord : ∀ k : Fin 3, |su k| ≤ R_S := fun k ↦
    (PiLp.norm_apply_le su k).trans hsu_bd
  have hm_re_diff : |mu.re - mv.re| ≤ 2 * ‖u - v‖ :=
    (Complex.abs_re_le_norm (mu - mv)).trans hm_diff
  have hm_im_diff : |mu.im - mv.im| ≤ 2 * ‖u - v‖ :=
    (Complex.abs_im_le_norm (mu - mv)).trans hm_diff
  have hmv_re : |mv.re + A0.re| ≤ R_M + ‖A0‖ := by
    rw [← Complex.add_re]
    exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add hmv_bd le_rfl))
  have hmv_im : |mv.im + A0.im| ≤ R_M + ‖A0‖ := by
    rw [← Complex.add_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans (add_le_add hmv_bd le_rfl))
  let ds_c : ℂ := ((su 0 - sv 0 : ℝ) : ℂ) + Complex.I * ((su 1 - sv 1 : ℝ) : ℂ)
  have h_re_norm : ‖ds_c‖ ≤ 2 * ‖u - v‖ := by
    have h1 : ‖ds_c‖ ≤ ‖su - sv‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
      dsimp only [ds_c]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im, PiLp.sub_apply]
      nlinarith [sq_nonneg (su 2 - sv 2)]
    exact h1.trans hs_diff
  have hf_diff : ‖avgMaxwellField P mu su - avgMaxwellField P mv sv‖ ≤
      (|P.gamma1| + P.kappa1) * ‖u - v‖ := by
    have heq : avgMaxwellField P mu su - avgMaxwellField P mv sv =
        (-(P.gamma1 / 2 : ℝ) : ℂ) * (mu - mv) + ((P.kappa1 / 2 : ℝ) : ℂ) * ds_c := by
      dsimp only [ds_c]
      refine Complex.ext ?_ ?_ <;> · simp [avgMaxwellField_re, avgMaxwellField_im]; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hk1]
    calc (|P.gamma1| / 2) * ‖mu - mv‖ + (P.kappa1 / 2) * ‖ds_c‖
        ≤ (|P.gamma1| / 2) * (2 * ‖u - v‖) + (P.kappa1 / 2) * (2 * ‖u - v‖) := by gcongr
      _ = (|P.gamma1| + P.kappa1) * ‖u - v‖ := by ring
  have h0 : |(avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 0| ≤
      P.bParam * (R_S + (R_M + ‖A0‖)) * ‖u - v‖ := by
    have hid : (avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 0 =
        -(P.bParam / 2) * (su 2 * (mu.re + A0.re) - sv 2 * (mv.re + A0.re)) := by
      simp [avgBlochField_apply_zero]; ring
    rw [hid, abs_mul, abs_neg, abs_div, abs_of_pos hbP, abs_of_pos two_pos]
    have hb := abs_mul_sub_mul_le (a := su 2) (b := mu.re + A0.re) (a' := sv 2)
      (b' := mv.re + A0.re) (hsu_coord 2) (by simpa using hm_re_diff) (hs_coord 2) hmv_re
    calc (P.bParam / 2) * |su 2 * (mu.re + A0.re) - sv 2 * (mv.re + A0.re)|
        ≤ (P.bParam / 2) * (R_S * (2 * ‖u - v‖) + (2 * ‖u - v‖) * (R_M + ‖A0‖)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = P.bParam * (R_S + (R_M + ‖A0‖)) * ‖u - v‖ := by ring
  have h1 : |(avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 1| ≤
      P.bParam * (R_S + (R_M + ‖A0‖)) * ‖u - v‖ := by
    have hid : (avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 1 =
        -(P.bParam / 2) * (su 2 * (mu.im + A0.im) - sv 2 * (mv.im + A0.im)) := by
      simp [avgBlochField_apply_one]; ring
    rw [hid, abs_mul, abs_neg, abs_div, abs_of_pos hbP, abs_of_pos two_pos]
    have hb := abs_mul_sub_mul_le (a := su 2) (b := mu.im + A0.im) (a' := sv 2)
      (b' := mv.im + A0.im) (hsu_coord 2) (by simpa using hm_im_diff) (hs_coord 2) hmv_im
    calc (P.bParam / 2) * |su 2 * (mu.im + A0.im) - sv 2 * (mv.im + A0.im)|
        ≤ (P.bParam / 2) * (R_S * (2 * ‖u - v‖) + (2 * ‖u - v‖) * (R_M + ‖A0‖)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = P.bParam * (R_S + (R_M + ‖A0‖)) * ‖u - v‖ := by ring
  have h2 : |(avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 2| ≤
      2 * P.bParam * (R_S + (R_M + ‖A0‖)) * ‖u - v‖ := by
    have hid : (avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 2 =
        (P.bParam / 2) * ((su 0 * (mu.re + A0.re) - sv 0 * (mv.re + A0.re)) +
          (su 1 * (mu.im + A0.im) - sv 1 * (mv.im + A0.im))) := by
      simp [avgBlochField_apply_two]; ring
    rw [hid, abs_mul, abs_div, abs_of_pos hbP, abs_of_pos two_pos]
    have hb_re := abs_mul_sub_mul_le (a := su 0) (b := mu.re + A0.re) (a' := sv 0)
      (b' := mv.re + A0.re) (hsu_coord 0) (by simpa using hm_re_diff) (hs_coord 0) hmv_re
    have hb_im := abs_mul_sub_mul_le (a := su 1) (b := mu.im + A0.im) (a' := sv 1)
      (b' := mv.im + A0.im) (hsu_coord 1) (by simpa using hm_im_diff) (hs_coord 1) hmv_im
    have htri := (abs_add_le _ _).trans (add_le_add hb_re hb_im)
    calc (P.bParam / 2) * |(su 0 * (mu.re + A0.re) - sv 0 * (mv.re + A0.re)) +
          (su 1 * (mu.im + A0.im) - sv 1 * (mv.im + A0.im))|
        ≤ (P.bParam / 2) * ((R_S * (2 * ‖u - v‖) + (2 * ‖u - v‖) * (R_M + ‖A0‖)) +
            (R_S * (2 * ‖u - v‖) + (2 * ‖u - v‖) * (R_M + ‖A0‖))) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = 2 * P.bParam * (R_S + (R_M + ‖A0‖)) * ‖u - v‖ := by ring
  have hg_diff : ‖avgBlochField P A0 mu su - avgBlochField P A0 mv sv‖ ≤
      (2 * P.bParam * (2 * R_S + 2 * (R_M + ‖A0‖))) * ‖u - v‖ := by
    have hnorm3 : ‖avgBlochField P A0 mu su - avgBlochField P A0 mv sv‖ ≤
        |(avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 0| +
        |(avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 1| +
        |(avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 2| := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hsq_eq : ∀ x : ℝ, x ^ 2 = |x| ^ 2 := fun x ↦ (sq_abs x).symm
      rw [hsq_eq ((avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 0),
        hsq_eq ((avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 1),
        hsq_eq ((avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 2)]
      let a0 := |(avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 0|
      let a1 := |(avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 1|
      let a2 := |(avgBlochField P A0 mu su - avgBlochField P A0 mv sv) 2|
      change a0 ^ 2 + a1 ^ 2 + a2 ^ 2 ≤ (a0 + a1 + a2) ^ 2
      nlinarith [show 0 ≤ a0 by positivity, show 0 ≤ a1 by positivity, show 0 ≤ a2 by positivity]
    linarith
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, Prod.norm_def, avgTruncLipConst]
  have hmax : max ‖avgMaxwellField P mu su - avgMaxwellField P mv sv‖
      ‖avgBlochField P A0 mu su - avgBlochField P A0 mv sv‖ ≤
      ((|P.gamma1| + P.kappa1) +
        2 * P.bParam * (2 * R_S + 2 * (R_M + ‖A0‖))) * ‖u - v‖ := by
    have hp1 : 0 ≤ (|P.gamma1| + P.kappa1) * ‖u - v‖ := by positivity
    have hp2 : 0 ≤ (2 * P.bParam * (2 * R_S + 2 * (R_M + ‖A0‖))) * ‖u - v‖ := by positivity
    refine max_le ?_ ?_ <;> linarith [show ((|P.gamma1| + P.kappa1) +
        2 * P.bParam * (2 * R_S + 2 * (R_M + ‖A0‖))) * ‖u - v‖ =
        (|P.gamma1| + P.kappa1) * ‖u - v‖ +
          (2 * P.bParam * (2 * R_S + 2 * (R_M + ‖A0‖))) * ‖u - v‖ by ring]
  calc |P.p| * max ‖avgMaxwellField P mu su - avgMaxwellField P mv sv‖
        ‖avgBlochField P A0 mu su - avgBlochField P A0 mv sv‖
      ≤ |P.p| * (((|P.gamma1| + P.kappa1) +
          2 * P.bParam * (2 * R_S + 2 * (R_M + ‖A0‖))) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left hmax (abs_nonneg P.p)
    _ = (|P.p| * ((|P.gamma1| + P.kappa1) +
          2 * P.bParam * (2 * R_S + 2 * (R_M + ‖A0‖)))) * ‖u - v‖ := by ring

/-- Global forward uniqueness on `[0, ∞)` for solutions of the averaged equations `\eqref{aveq}`. -/
theorem eqOn_of_isAveragedODESol {P : MBEParams} {A0 : ℂ} {M₁ M₂ : ℝ → ℂ}
    {S₁ S₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsAveragedODESol P A0 M₁ S₁) (h₂ : IsAveragedODESol P A0 M₂ S₂)
    (hM0 : M₁ 0 = M₂ 0) (hS0 : S₁ 0 = S₂ 0) :
    EqOn M₁ M₂ (Ici 0) ∧ EqOn S₁ S₂ (Ici 0) := by
  let R_S : ℝ := ‖S₁ 0‖ + 1
  have hRS : 0 ≤ R_S := by positivity
  have hS1_bd : ∀ t ∈ Ici (0 : ℝ), ‖S₁ t‖ ≤ R_S := fun t ht ↦ by
    rw [h₁.norm_S_const ht]; dsimp [R_S]; linarith
  have hS2_bd : ∀ t ∈ Ici (0 : ℝ), ‖S₂ t‖ ≤ R_S := fun t ht ↦ by
    rw [h₂.norm_S_const ht, ← hS0]; dsimp [R_S]; linarith
  have hM_cont : ContinuousOn (fun t ↦ ‖M₁ t‖ + ‖M₂ t‖ + 1) (Ici 0) :=
    (h₁.continuousOn_M.norm.add h₂.continuousOn_M.norm).add continuousOn_const
  let L : ℝ → ℝ := fun t ↦ avgTruncLipConst P A0 (‖M₁ t‖ + ‖M₂ t‖ + 1) R_S
  have hL_cont : ContinuousOn L (Ici 0) := by
    dsimp only [L, avgTruncLipConst]
    exact continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul (hM_cont.add continuousOn_const)))))
  have hode1 : ODE.IsGlobalODESolutionIci (fun t X ↦ P.p • avgFieldTrunc P A0
      (‖M₁ t‖ + ‖M₂ t‖ + 1) R_S X) (M₁ 0, S₁ 0) (fun t ↦ (M₁ t, S₁ t)) := by
    rw [ODE.isGlobalODESolutionIci_iff]
    refine ⟨h₁.continuousOn_M.prodMk h₁.continuousOn_S, rfl, fun t ht ↦ ?_⟩
    have hRM : ‖M₁ t‖ ≤ ‖M₁ t‖ + ‖M₂ t‖ + 1 := by linarith [norm_nonneg (M₂ t)]
    have hcl : avgFieldTrunc P A0 (‖M₁ t‖ + ‖M₂ t‖ + 1) R_S (M₁ t, S₁ t) =
        avgField P A0 (M₁ t, S₁ t) := by
      simp [avgFieldTrunc, normClamp_eq_self hRM, normClamp_eq_self (hS1_bd t ht)]
    rw [hcl]
    exact ((isAveragedODESol_iff P A0 M₁ S₁).mp h₁).2.2 t ht
  have hode2 : ODE.IsGlobalODESolutionIci (fun t X ↦ P.p • avgFieldTrunc P A0
      (‖M₁ t‖ + ‖M₂ t‖ + 1) R_S X) (M₁ 0, S₁ 0) (fun t ↦ (M₂ t, S₂ t)) := by
    rw [ODE.isGlobalODESolutionIci_iff]
    refine ⟨h₂.continuousOn_M.prodMk h₂.continuousOn_S, Prod.ext hM0.symm hS0.symm, fun t ht ↦ ?_⟩
    have hRM : ‖M₂ t‖ ≤ ‖M₁ t‖ + ‖M₂ t‖ + 1 := by linarith [norm_nonneg (M₁ t)]
    have hcl : avgFieldTrunc P A0 (‖M₁ t‖ + ‖M₂ t‖ + 1) R_S (M₂ t, S₂ t) =
        avgField P A0 (M₂ t, S₂ t) := by
      simp [avgFieldTrunc, normClamp_eq_self hRM, normClamp_eq_self (hS2_bd t ht)]
    rw [hcl]
    exact ((isAveragedODESol_iff P A0 M₂ S₂).mp h₂).2.2 t ht
  have heq := ODE.eqOn_of_isGlobalODESolutionIci hL_cont
    (fun t _ u v ↦ avgFieldTrunc_lip P A0 (by positivity) hRS u v) hode1 hode2
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

/-- Global existence and uniqueness on `[0, ∞)` of solutions to the averaged equations
`\eqref{aveq}` for every `0 < P.p` and physical initial state `(M₀, S₀) ∈ ℂ × blochBall`. -/
theorem existsUnique_isAveragedODESol {P : MBEParams} (hp : 0 < P.p) (A0 : ℂ)
    (M₀ : ℂ) {S₀ : EuclideanSpace ℝ (Fin 3)} (hS₀ : S₀ ∈ blochBall) :
    ∃ (M : ℝ → ℂ) (S : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsAveragedODESol P A0 M S ∧ M 0 = M₀ ∧ S 0 = S₀ ∧
      ∀ M' S', IsAveragedODESol P A0 M' S' → M' 0 = M₀ → S' 0 = S₀ →
        EqOn M' M (Ici 0) ∧ EqOn S' S (Ici 0) := by
  let R_M : ℝ := Real.sqrt (‖M₀‖ ^ 2 + (P.kappa1 / P.gamma1) ^ 2) + 1
  let R_S : ℝ := ‖S₀‖ + 1
  have hRM : 0 ≤ R_M := by positivity
  have hRS : 0 ≤ R_S := by positivity
  obtain ⟨X, hX, _⟩ := ODE.existsUnique_isGlobalODESolutionIci
    (f := fun _ Y ↦ P.p • avgFieldTrunc P A0 R_M R_S Y) (L := fun _ ↦ avgTruncLipConst P A0 R_M R_S)
    continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ u v ↦ avgFieldTrunc_lip P A0 hRM hRS u v) (M₀, S₀)
  let M : ℝ → ℂ := fun t ↦ (X t).1
  let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (X t).2
  have hX0_M : M 0 = M₀ := congrArg Prod.fst hX.apply_zero
  have hX0_S : S 0 = S₀ := congrArg Prod.snd hX.apply_zero
  have hS_cont : ContinuousOn S (Ici 0) :=
    continuousOn_snd.comp hX.continuousOn (mapsTo_univ _ _)
  have hS_norm_eq : ∀ t ∈ Ici (0 : ℝ), ‖S t‖ = ‖S₀‖ := by
    have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ ‖S τ‖ ^ 2) 0 (Ici u) u := fun u hu ↦ by
      have h1 := ODE.hasDerivWithinAt_norm_sq
        (((hX.hasDerivWithinAt hu).mono (Ici_subset_Ici.mpr hu)).snd)
      refine h1.congr_deriv ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, avgFieldTrunc, avgField_def, Prod.smul_mk, PiLp.smul_apply,
        smul_eq_mul, avgBlochField_apply_zero, avgBlochField_apply_one, avgBlochField_apply_two]
      rw [normClamp_def]; split_ifs <;>
        (try simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]) <;> ring
    intro t ht
    have hsq := eq_of_hasDerivWithinAt_zero_Ici_right (hS_cont.norm.pow 2) hd ht
    rw [← hX0_S]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hS_bd : ∀ t ∈ Ici (0 : ℝ), ‖S t‖ ≤ R_S := fun t ht ↦ by
    rw [hS_norm_eq t ht]; dsimp [R_S]; linarith
  have hM_bd : ∀ t ∈ Ici (0 : ℝ), ‖M t‖ ≤ R_M := by
    have hg1 : 0 < P.gamma1 := P.gamma1_pos hp
    let μ : ℝ := P.p * P.gamma1 / 2
    let c : ℝ := P.p * P.kappa1 ^ 2 / (2 * P.gamma1)
    have hμ : 0 < μ := by positivity
    let V : ℝ → ℝ := fun τ ↦ ‖M τ‖ ^ 2
    let V' : ℝ → ℝ := fun τ ↦
      2 * ((M τ).re * (P.p * avgMaxwellField P (normClamp R_M (M τ)) (normClamp R_S (S τ))).re +
        (M τ).im * (P.p * avgMaxwellField P (normClamp R_M (M τ)) (normClamp R_S (S τ))).im)
    have hV_cont : ContinuousOn V (Ici 0) :=
      (continuousOn_fst.comp hX.continuousOn (mapsTo_univ _ _)).norm.pow 2
    have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
      have h1 := ODE.hasDerivWithinAt_norm_sq
        (((hX.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs)).fst)
      refine h1.congr_deriv ?_
      dsimp only [V', avgFieldTrunc, M, S]
      simp only [Complex.inner, avgField_def, Prod.smul_mk, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    have hV_le_bar : ∀ s ∈ Ici (0 : ℝ), V s ≤ R_M ^ 2 → V' s ≤ -μ * V s + c := fun s hs hVs ↦ by
      have hMs : ‖M s‖ ≤ R_M := (sq_le_sq₀ (norm_nonneg _) hRM).mp hVs
      have hcl_M : normClamp R_M (M s) = M s := normClamp_eq_self hMs
      have hcl_S : normClamp R_S (S s) = S s := normClamp_eq_self (hS_bd s hs)
      have hS_sq : S s 0 ^ 2 + S s 1 ^ 2 ≤ 1 := by
        have hB : S s ∈ blochBall := by
          rw [mem_blochBall_iff, hS_norm_eq s hs]; exact hS₀
        have hsum := mem_blochBall_iff_sum_sq.mp hB
        linarith [sq_nonneg (S s 2)]
      have hM_sq : V s = (M s).re ^ 2 + (M s).im ^ 2 := by
        dsimp only [V]; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      have hV'_eq : V' s = -(P.p * P.gamma1) * ((M s).re ^ 2 + (M s).im ^ 2) +
          P.p * P.kappa1 * ((M s).re * S s 0 + (M s).im * S s 1) := by
        dsimp only [V']; rw [hcl_M, hcl_S]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_im, avgMaxwellField_re, avgMaxwellField_im]
        ring
      rw [hV'_eq, hM_sq]
      exact avg_maxwell_deriv_bound hp hg1 hS_sq
    have hratio : c / μ = (P.kappa1 / P.gamma1) ^ 2 := by
      dsimp only [c, μ]; field_simp [hp.ne', hg1.ne']
    have hsqrt_sq : Real.sqrt (‖M₀‖ ^ 2 + (P.kappa1 / P.gamma1) ^ 2) ^ 2 =
        ‖M₀‖ ^ 2 + (P.kappa1 / P.gamma1) ^ 2 := Real.sq_sqrt (by positivity)
    have hV0_lt : V 0 < R_M ^ 2 := by
      dsimp only [V, R_M]; rw [hX0_M]
      nlinarith [Real.sqrt_nonneg (‖M₀‖ ^ 2 + (P.kappa1 / P.gamma1) ^ 2)]
    intro t ht
    refine (sq_le_sq₀ (norm_nonneg _) hRM).mp ?_
    by_contra hnot
    obtain ⟨tstar, htstar, hVtstar, hlt⟩ := exists_first_ge_of_continuousOn ht
      (hV_cont.mono Icc_subset_Ici_self) hV0_lt (not_le.mp hnot).le
    have hsub : Ico (0 : ℝ) tstar ⊆ Ici 0 := fun _ hs ↦ hs.1
    have haff : ∀ s ∈ Ico (0 : ℝ) tstar,
        V s ≤ V 0 * Real.exp (-μ * s) + (c / μ) * (1 - Real.exp (-μ * s)) := fun s hs ↦
      ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hμ (hV_cont.mono hsub)
        (fun u hu ↦ hVd u hu.1) (fun u hu ↦ hV_le_bar u hu.1 (hlt u hu).le) hs
    have hbound_Ico : ∀ s ∈ Ico (0 : ℝ) tstar, V s ≤ V 0 + c / μ := fun s hs ↦ by
      have hexp0 : Real.exp (-μ * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ s from hs.1])
      have hexp_le : 1 - Real.exp (-μ * s) ≤ 1 := by linarith [Real.exp_pos (-μ * s)]
      have hV0_nn : 0 ≤ V 0 := sq_nonneg _
      have hcr_nn : 0 ≤ c / μ := div_nonneg (by positivity) hμ.le
      have h1 := haff s hs
      nlinarith
    have hcont_at : ContinuousWithinAt V (Ico 0 tstar) tstar :=
      (hV_cont tstar htstar.1.le).mono hsub
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar.1]; infer_instance
    have hVtstar_le : V tstar ≤ V 0 + c / μ :=
      le_of_tendsto hcont_at (eventually_nhdsWithin_of_forall hbound_Ico)
    have hV0_eq : V 0 = ‖M₀‖ ^ 2 := by dsimp [V]; rw [hX0_M]
    dsimp [R_M] at hVtstar
    nlinarith [Real.sqrt_nonneg (‖M₀‖ ^ 2 + (P.kappa1 / P.gamma1) ^ 2)]
  have hsol : IsAveragedODESol P A0 M S := by
    rw [isAveragedODESol_iff]
    refine ⟨continuousOn_fst.comp hX.continuousOn (mapsTo_univ _ _),
      continuousOn_snd.comp hX.continuousOn (mapsTo_univ _ _), fun t ht ↦ ?_⟩
    have hcl : avgFieldTrunc P A0 R_M R_S (M t, S t) = avgField P A0 (M t, S t) := by
      simp [avgFieldTrunc, normClamp_eq_self (hM_bd t ht), normClamp_eq_self (hS_bd t ht)]
    have hd := hX.hasDerivWithinAt ht
    rw [hcl] at hd
    exact hd
  exact ⟨M, S, hsol, hX0_M, hX0_S,
    fun M' S' h' hM0' hS0' ↦ eqOn_of_isAveragedODESol h' hsol (hM0'.trans hX0_M.symm)
      (hS0'.trans hX0_S.symm)⟩

end AveragedWellPosedness

end Papers.arxiv_2603_18772
