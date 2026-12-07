module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace
   To, "Relaxation dynamics of the Inertial Winfree model", arXiv:2605.01695,
   https://arxiv.org/abs/2605.01695. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01695.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Papers.arxiv_2605_01695.TikhonovHigherDerivPoly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Higher-Order Quantitative Tikhonov Convergence (Section 3, Proposition 3.5(3))

Formalizes Part 3 (Eq. (23)) of Proposition 3.5 in
`main_v2.tex` (`arXiv:2605.01695v1`), establishing uniform-in-time
quantitative $C^\infty(0, \infty)$ small-$m$ error bounds between higher derivatives
$\Theta^{(n)}(m, t)$ of the second-order inertial Winfree system and $\Theta^{(n)}(0, t)$ of the
first-order Winfree system for every order $n \ge 1$.

## Main declarations

* `Papers.arxiv_2605_01695.tikhonov_higher_deriv_bound`: Proposition 3.5(3)
  (Eq. (23)).

## Source correspondence

* `main_v2.tex` (`arXiv:2605.01695`, Section 3):
  - Proposition 3.5(3) (Eq. (23)):
    `tikhonov_higher_deriv_bound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2605_01695

section HigherDerivError

private noncomputable def trigPoly {k : ℕ} (R : ℕ → MvPolynomial (Fin k) ℝ) :
    ℕ → MvPolynomial (Fin k) ℝ
  | 0 => MvPolynomial.C 1
  | n + 1 =>
    ∑ q ∈ (Finset.range (n + 1)).attach,
      have : q.1 < n + 1 := Finset.mem_range.mp q.2
      MvPolynomial.C (n.choose q.1 : ℝ) * trigPoly R q.1 * R (n - q.1 + 1)

private lemma trigPoly_succ_eq {k : ℕ} (R : ℕ → MvPolynomial (Fin k) ℝ) (n : ℕ) :
    trigPoly R (n + 1) =
      ∑ q ∈ Finset.range (n + 1),
        MvPolynomial.C (n.choose q : ℝ) * trigPoly R q * R (n - q + 1) := by
  rw [trigPoly]
  exact Finset.sum_attach (Finset.range (n + 1)) fun q ↦
    MvPolynomial.C (n.choose q : ℝ) * trigPoly R q * R (n - q + 1)

private lemma isNonnegPoly_trigPoly {k : ℕ} {R : ℕ → MvPolynomial (Fin k) ℝ}
    (hR : ∀ j, 1 ≤ j → IsNonnegPoly (R j)) :
    ∀ n : ℕ, IsNonnegPoly (trigPoly R n)
  | 0 => by rw [trigPoly]; exact isNonnegPoly_C zero_le_one
  | n + 1 => by
    rw [trigPoly_succ_eq]
    refine isNonnegPoly_sum (Finset.range (n + 1)) fun q hq ↦ ?_
    have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    exact isNonnegPoly_mul
      (isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg _)) (isNonnegPoly_trigPoly hR q))
      (hR (n - q + 1) (by omega))

private lemma hasDegBound_trigPoly {R : ℕ → MvPolynomial (Fin 2) ℝ}
    (hdR : ∀ j, 1 ≤ j → HasDegBound j (R j)) :
    ∀ n : ℕ, HasDegBound n (trigPoly R n)
  | 0 => by rw [trigPoly]; exact hasDegBound_C 0 1
  | n + 1 => by
    rw [trigPoly_succ_eq]
    refine hasDegBound_sum (Finset.range (n + 1)) fun q hq ↦ ?_
    have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have h1 := hasDegBound_mul (hasDegBound_C 0 (n.choose q : ℝ)) (hasDegBound_trigPoly hdR q)
    rw [zero_add] at h1
    have h2 := hasDegBound_mul h1 (hdR (n - q + 1) (by omega))
    have heq : q + (n - q + 1) = n + 1 := by omega
    rwa [heq] at h2

private lemma abs_iteratedDeriv_sin_cos_le_kappa {κ : ℝ} (hκ : 0 ≤ κ)
    {u : Fin 2 → ℝ} (hu : ∀ i, 0 ≤ u i)
    {R : ℕ → MvPolynomial (Fin 2) ℝ} (hR : ∀ j, 1 ≤ j → IsNonnegPoly (R j))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {t : ℝ} :
    ∀ (n : ℕ),
      (∀ j, 1 ≤ j → j ≤ n → |iteratedDeriv j f t| ≤ κ ^ j * MvPolynomial.eval u (R j)) →
      |iteratedDeriv n (fun s ↦ Real.sin (f s)) t| ≤
        κ ^ n * MvPolynomial.eval u (trigPoly R n) ∧
      |iteratedDeriv n (fun s ↦ Real.cos (f s)) t| ≤
        κ ^ n * MvPolynomial.eval u (trigPoly R n)
  | 0, _ => by
    rw [trigPoly]
    simp only [iteratedDeriv_zero, pow_zero, one_mul, map_one]
    exact ⟨Real.abs_sin_le_one (f t), Real.abs_cos_le_one (f t)⟩
  | n + 1, hbound => by
    have hih : ∀ q ≤ n,
        |iteratedDeriv q (fun s ↦ Real.sin (f s)) t| ≤
          κ ^ q * MvPolynomial.eval u (trigPoly R q) ∧
        |iteratedDeriv q (fun s ↦ Real.cos (f s)) t| ≤
          κ ^ q * MvPolynomial.eval u (trigPoly R q) := fun q hq ↦
      abs_iteratedDeriv_sin_cos_le_kappa hκ hu hR hf q fun j hj1 hj2 ↦
        hbound j hj1 (hj2.trans (Nat.le_succ_of_le hq))
    have hstep : ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g →
        (∀ q ≤ n, |iteratedDeriv q g t| ≤ κ ^ q * MvPolynomial.eval u (trigPoly R q)) →
        |iteratedDeriv n (g * deriv f) t| ≤
          κ ^ (n + 1) * MvPolynomial.eval u (trigPoly R (n + 1)) := by
      intro g hg hgb
      have hderiv_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) :=
        (((contDiff_succ_iff_deriv (n := (⊤ : WithTop ℕ∞))).mp hf).2.2).of_le le_top
      have hmul := abs_iteratedDeriv_mul_le_sum (hg.of_le le_top) hderiv_cd n t
          (bf := fun q ↦ κ ^ (q + 1) * MvPolynomial.eval u (R (q + 1))) hgb
          (fun q hq ↦ by
            rw [← iteratedDeriv_succ']
            exact hbound (q + 1) (by omega) (by omega))
      refine hmul.trans_eq ?_
      rw [trigPoly_succ_eq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      simp only [map_mul, MvPolynomial.eval_C]
      have hexp : κ ^ q * κ ^ (n - q + 1) = κ ^ (n + 1) := by rw [← pow_add]; congr 1; omega
      calc (n.choose q : ℝ) * (κ ^ q * MvPolynomial.eval u (trigPoly R q)) *
            (κ ^ (n - q + 1) * MvPolynomial.eval u (R (n - q + 1)))
          = (κ ^ q * κ ^ (n - q + 1)) *
              ((n.choose q : ℝ) * MvPolynomial.eval u (trigPoly R q) *
                MvPolynomial.eval u (R (n - q + 1))) := by ring
        _ = κ ^ (n + 1) *
              ((n.choose q : ℝ) * MvPolynomial.eval u (trigPoly R q) *
                MvPolynomial.eval u (R (n - q + 1))) := by rw [hexp]
    refine ⟨?_, ?_⟩
    · rw [iteratedDeriv_succ', deriv_sin_comp hf]
      exact hstep _ (Real.contDiff_cos.comp hf) fun q hq ↦ (hih q hq).2
    · rw [iteratedDeriv_succ', deriv_cos_comp hf, iteratedDeriv_neg, abs_neg]
      exact hstep _ (Real.contDiff_sin.comp hf) fun q hq ↦ (hih q hq).1

private noncomputable def inertialInitPoly (G : ∀ j, 1 ≤ j → TwoTermPoly j)
    (n : ℕ) (hn : 1 ≤ n) : MvPolynomial (Fin 3) ℝ :=
  (G n hn).a + liftPoly n (G n hn).b

private lemma isNonnegPoly_inertialInitPoly (G : ∀ j, 1 ≤ j → TwoTermPoly j)
    (n : ℕ) (hn : 1 ≤ n) : IsNonnegPoly (inertialInitPoly G n hn) :=
  isNonnegPoly_add (G n hn).ha (isNonnegPoly_liftPoly n (G n hn).hb)

private lemma norm_iteratedDeriv_inertial_zero_le
    (G : ∀ j, 1 ≤ j → TwoTermPoly j)
    (hG_bound : ∀ {N : ℕ}, 0 < N → ∀ {ν : Fin N → ℝ} {κ m : ℝ}, 0 < κ → 0 < m →
      ∀ {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ},
        IsInertialWinfreeSol ν κ m θ₀ ω₀ θm → ∀ {t : ℝ}, 0 ≤ t →
          ∀ (n : ℕ) (hn : 1 ≤ n),
            ‖iteratedDeriv n θm t‖ ≤
              (G n hn).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ])
    {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ}
    (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm) (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n θm 0‖ ≤
      m ^ (-(n : ℤ)) *
        MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] (inertialInitPoly G n hn) := by
  have h0 := hG_bound hN hκ hm hθm le_rfl n hn
  refine h0.trans_eq ?_
  rw [TwoTermPoly.evalAt_def]
  dsimp only [inertialInitPoly]
  rw [map_add, eval_liftPoly hκ n (G n hn).hdb]
  simp only [zero_div, neg_zero, Real.exp_zero, add_zero, one_pow, mul_one]
  have hmk : m ^ (-(n : ℤ)) *
      ((m * κ) ^ n * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (G n hn).b) =
      κ ^ n * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (G n hn).b := by
    rw [mul_pow, ← zpow_natCast m n, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hm.ne',
      neg_add_cancel, zpow_zero, one_mul]
  rw [mul_add, hmk]

private noncomputable def winfreeFieldDiffPoly
    (R : ℕ → MvPolynomial (Fin 2) ℝ) (hR_nonneg : ∀ j, IsNonnegPoly (R j))
    (hR_deg : ∀ j, HasDegBound j (R j)) (G : ∀ j, 1 ≤ j → TwoTermPoly j)
    (E : ∀ j, 1 ≤ j → ErrPoly j) (k : ℕ) :
    FieldDiffPoly k :=
  FieldDiffPoly.sumRange k (fun r ↦
    if hr : r ≤ k then
      let term1 : FieldDiffPoly k :=
        if hr0 : r = 0 then
          FieldDiffPoly.zeroMulFirstOrder k (trigPoly R k)
            (isNonnegPoly_trigPoly (fun j _ ↦ hR_nonneg j) k)
            (hasDegBound_trigPoly (fun j _ ↦ hR_deg j) k)
        else
          FieldDiffPoly.ofTrigErrPoly
            (((trigDiffPoly R hR_nonneg hR_deg G E r (by omega)).mulFirstOrder (k - r)
              (trigPoly R (k - r))
              (isNonnegPoly_trigPoly (fun j _ ↦ hR_nonneg j) (k - r))
              (hasDegBound_trigPoly (fun j _ ↦ hR_deg j) (k - r))).cast (by omega))
      let term2 : FieldDiffPoly k :=
        if hkr0 : k - r = 0 then
          FieldDiffPoly.zeroMulTwoTerm k ((trigTwoTerm G r).cast (by omega))
        else
          (FieldDiffPoly.mulTwoTermKappa (trigTwoTerm G r)
            (trigDiffPoly R hR_nonneg hR_deg G E (k - r) (by omega))).cast (by omega)
      (term1.add term2).smulNat (2 * k.choose r)
    else
      FieldDiffPoly.zero k) (k + 1)

private lemma iteratedDeriv_sum_one_add_cos {N : ℕ} {θ : ℝ → Fin N → ℝ}
    (hθ : ContDiff ℝ ⊤ θ) {r : ℕ} (hr : 0 < r) (s : ℝ) :
    iteratedDeriv r (fun τ ↦ ∑ j : Fin N, (1 + Real.cos (θ τ j))) s =
      ∑ j : Fin N, iteratedDeriv r (fun τ ↦ Real.cos (θ τ j)) s := by
  have hsum := iteratedDeriv_fun_sum (𝕜 := ℝ) (I := Finset.univ) (n := r) (x := s)
    (f := fun j τ ↦ 1 + Real.cos (θ τ j)) fun j _ ↦
    (contDiff_const.add (Real.contDiff_cos.comp (contDiff_apply_pi hθ j))).contDiffAt.of_le le_top
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact iteratedDeriv_const_add hr 1

private lemma abs_iteratedDeriv_winfreeField_diff_le
    (R : ℕ → MvPolynomial (Fin 2) ℝ) (hR_nonneg : ∀ j, IsNonnegPoly (R j))
    (hR_deg : ∀ j, HasDegBound j (R j))
    (hR_bound : ∀ {N : ℕ}, 0 < N → ∀ {ν : Fin N → ℝ} {κ : ℝ}, 0 < κ →
      ∀ {θ₀ ω₀ : Fin N → ℝ} {θ0 : ℝ → Fin N → ℝ},
        IsFirstOrderWinfreeSol ν κ θ₀ θ0 → ∀ (t : ℝ) (n : ℕ), 1 ≤ n →
          ‖iteratedDeriv n θ0 t‖ ≤ κ ^ n * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R n))
    (G : ∀ j, 1 ≤ j → TwoTermPoly j)
    (hG_bound : ∀ {N : ℕ}, 0 < N → ∀ {ν : Fin N → ℝ} {κ m : ℝ}, 0 < κ → 0 < m →
      ∀ {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ},
        IsInertialWinfreeSol ν κ m θ₀ ω₀ θm → ∀ {t : ℝ}, 0 ≤ t →
          ∀ (n : ℕ) (hn : 1 ≤ n),
            ‖iteratedDeriv n θm t‖ ≤
              (G n hn).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ])
    {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ}
    {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θm θ0 : ℝ → Fin N → ℝ}
    (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm) (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0)
    {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (E : ∀ j, 1 ≤ j → ErrPoly j)
    (hE : ∀ j (hj1 : 1 ≤ j), j ≤ k →
      ‖iteratedDeriv j θm s - iteratedDeriv j θ0 s‖ ≤
        (E j hj1).evalAt m κ s ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ])
    (i : Fin N) :
    |iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
      iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s| ≤
      (winfreeFieldDiffPoly R hR_nonneg hR_deg G E k).evalAt m κ s
        ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] := by
  let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
  let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
  have hv := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
  have hu := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcdm : ContDiff ℝ ⊤ θm := isInertialWinfreeSol_contDiff hθm
  have hcd0 : ContDiff ℝ ⊤ θ0 := isFirstOrderWinfreeSol_contDiff hθ0
  let Sm : ℝ → ℝ := fun τ ↦ ∑ j : Fin N, (1 + Real.cos (θm τ j))
  let S0 : ℝ → ℝ := fun τ ↦ ∑ j : Fin N, (1 + Real.cos (θ0 τ j))
  have hSm_cd : ContDiff ℝ ⊤ Sm :=
    ContDiff.sum fun j _ ↦ contDiff_const.add (Real.contDiff_cos.comp (contDiff_apply_pi hcdm j))
  have hS0_cd : ContDiff ℝ ⊤ S0 :=
    ContDiff.sum fun j _ ↦ contDiff_const.add (Real.contDiff_cos.comp (contDiff_apply_pi hcd0 j))
  have hsinm_cd : ContDiff ℝ ⊤ (fun τ ↦ Real.sin (θm τ i)) :=
    Real.contDiff_sin.comp (contDiff_apply_pi hcdm i)
  have hsin0_cd : ContDiff ℝ ⊤ (fun τ ↦ Real.sin (θ0 τ i)) :=
    Real.contDiff_sin.comp (contDiff_apply_pi hcd0 i)
  have hdiff_eq :
      iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
        iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s =
      -((κ / (N : ℝ)) *
        (iteratedDeriv k (Sm * fun τ ↦ Real.sin (θm τ i)) s -
          iteratedDeriv k (S0 * fun τ ↦ Real.sin (θ0 τ i)) s)) := by
    have hsub_fn :
        (fun τ ↦ winfreeField ν κ (θm τ) i) - (fun τ ↦ winfreeField ν κ (θ0 τ) i) =
        fun τ ↦ -(κ / (N : ℝ)) *
          (Sm τ * Real.sin (θm τ i) - S0 τ * Real.sin (θ0 τ i)) := by
      ext τ; simp only [Pi.sub_apply, winfreeField_apply, orderParam_def, Sm, S0]
      ring
    have hsub_cd :
        ContDiffAt ℝ (k : ℕ∞) (fun τ ↦ Sm τ * Real.sin (θm τ i) - S0 τ * Real.sin (θ0 τ i)) s :=
      (((hSm_cd.mul hsinm_cd).sub (hS0_cd.mul hsin0_cd)).contDiffAt).of_le le_top
    have hid_sub := iteratedDeriv_sub (n := k) (x := s)
      (f := Sm * fun τ ↦ Real.sin (θm τ i)) (g := S0 * fun τ ↦ Real.sin (θ0 τ i))
      ((hSm_cd.mul hsinm_cd).contDiffAt.of_le le_top)
      ((hS0_cd.mul hsin0_cd).contDiffAt.of_le le_top)
    rw [← iteratedDeriv_sub
        ((contDiff_apply_pi (contDiff_winfreeField_comp ν κ hcdm) i).contDiffAt.of_le le_top)
        ((contDiff_apply_pi (contDiff_winfreeField_comp ν κ hcd0) i).contDiffAt.of_le le_top),
      hsub_fn, iteratedDeriv_const_mul (-(κ / (N : ℝ))) hsub_cd]
    change -(κ / (N : ℝ)) *
        iteratedDeriv k ((Sm * fun τ ↦ Real.sin (θm τ i)) - (S0 * fun τ ↦ Real.sin (θ0 τ i))) s = _
    rw [hid_sub]
    ring
  rw [hdiff_eq, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < κ / (N : ℝ))]
  have h0_diff : ∀ j : Fin N,
      |θm s j - θ0 s j| ≤ MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s) := fun j ↦ by
    have h1 : |θm s j - θ0 s j| ≤ ‖θm s - θ0 s‖ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θm s - θ0 s) j
    exact h1.trans (norm_sub_sol_le hκ hm hθm hθ0 hs)
  have hS_diff : ∀ r ≤ k,
      |iteratedDeriv r Sm s - iteratedDeriv r S0 s| ≤
        2 * (N : ℝ) * (if hr0 : r = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)
          else (trigDiffPoly R hR_nonneg hR_deg G E r (by omega)).evalAt m κ s v u) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceDIte, iteratedDeriv_zero, Sm, S0, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin N, ((1 + Real.cos (θm s j)) - (1 + Real.cos (θ0 s j)))|
          ≤ ∑ j : Fin N, |(1 + Real.cos (θm s j)) - (1 + Real.cos (θ0 s j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s) :=
            Finset.sum_le_sum fun j _ ↦ by
              have heq : (1 + Real.cos (θm s j)) - (1 + Real.cos (θ0 s j)) =
                  Real.cos (θm s j) - Real.cos (θ0 s j) := by ring
              rw [heq]; exact (Real.abs_cos_sub_cos_le _ _).trans (h0_diff j)
        _ = (N : ℝ) * (MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)) := by simp
        _ ≤ 2 * (N : ℝ) * (MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)) := by
            have hnn : 0 ≤ (N : ℝ) * (MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)) :=
              mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (eval_nonneg_of_isNonnegPoly isNonnegPoly_zeroErrPoly hv)
                  (Real.exp_pos _).le)
            nlinarith
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      rw [dite_eq_right_of_eq_false (eq_false hr0), iteratedDeriv_sum_one_add_cos hcdm hr_pos s,
        iteratedDeriv_sum_one_add_cos hcd0 hr_pos s, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin N, (iteratedDeriv r (fun τ ↦ Real.cos (θm τ j)) s -
              iteratedDeriv r (fun τ ↦ Real.cos (θ0 τ j)) s)|
          ≤ ∑ j : Fin N, |iteratedDeriv r (fun τ ↦ Real.cos (θm τ j)) s -
              iteratedDeriv r (fun τ ↦ Real.cos (θ0 τ j)) s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (trigDiffPoly R hR_nonneg hR_deg G E r hr_pos).evalAt m κ s v u :=
            Finset.sum_le_sum fun j _ ↦
              (abs_iteratedDeriv_sin_cos_diff R hR_nonneg hR_deg hR_bound G hG_bound
                hN hκ hm hθm hθ0 hs E j r hr_pos
                fun q hq1 hq2 ↦ hE q hq1 (hq2.trans hr)).2
        _ = (N : ℝ) * (trigDiffPoly R hR_nonneg hR_deg G E r hr_pos).evalAt m κ s v u := by simp
        _ ≤ 2 * (N : ℝ) * (trigDiffPoly R hR_nonneg hR_deg G E r hr_pos).evalAt m κ s v u := by
            have hnn : 0 ≤ (N : ℝ) *
                (trigDiffPoly R hR_nonneg hR_deg G E r hr_pos).evalAt m κ s v u := by
              have h1 := (abs_iteratedDeriv_sin_cos_diff R hR_nonneg hR_deg hR_bound G hG_bound
                hN hκ hm hθm hθ0 hs E i r hr_pos
                fun q hq1 hq2 ↦ hE q hq1 (hq2.trans hr)).1
              exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans h1)
            nlinarith
  have hSm_bound : ∀ r ≤ k,
      |iteratedDeriv r Sm s| ≤ 2 * (N : ℝ) * (trigTwoTerm G r).evalAt m κ s v u := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [iteratedDeriv_zero, trigTwoTerm_zero_eq, TwoTermPoly.evalAt_def, map_zero,
        mul_zero, zero_mul, zero_add, pow_zero, map_one, one_mul, Sm]
      calc |∑ j : Fin N, (1 + Real.cos (θm s j))|
          ≤ ∑ j : Fin N, |1 + Real.cos (θm s j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_of_nonneg (by linarith [Real.neg_one_le_cos (θm s j)])]
            linarith [Real.cos_le_one (θm s j)]
        _ = 2 * (N : ℝ) * 1 := by simp; ring
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      rw [iteratedDeriv_sum_one_add_cos hcdm hr_pos s]
      calc |∑ j : Fin N, iteratedDeriv r (fun τ ↦ Real.cos (θm τ j)) s|
          ≤ ∑ j : Fin N, |iteratedDeriv r (fun τ ↦ Real.cos (θm τ j)) s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (trigTwoTerm G r).evalAt m κ s v u :=
            Finset.sum_le_sum fun j _ ↦
              (abs_iteratedDeriv_sin_cos_twoTerm hκ hm hs G
                (contDiff_apply_pi hcdm j) r fun q hq1 hq2 ↦ by
                  rw [← iteratedDeriv_apply_pi hcdm q s j]
                  exact (norm_le_pi_norm _ j).trans
                    (hG_bound hN hκ hm hθm hs q hq1)).2
        _ = (N : ℝ) * (trigTwoTerm G r).evalAt m κ s v u := by simp
        _ ≤ 2 * (N : ℝ) * (trigTwoTerm G r).evalAt m κ s v u := by
            have hnn := mul_nonneg (Nat.cast_nonneg N)
              ((trigTwoTerm G r).evalAt_nonneg hm hκ.le hs hv hu)
            nlinarith
  have hmul := abs_iteratedDeriv_mul_sub_mul_le_sum (hSm_cd.of_le le_top) (hsinm_cd.of_le le_top)
    (hS0_cd.of_le le_top) (hsin0_cd.of_le le_top) k s
    hS_diff hSm_bound
    (df := fun r ↦ if hr0 : r = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)
      else (trigDiffPoly R hR_nonneg hR_deg G E r (by omega)).evalAt m κ s v u)
    (bf₂ := fun r ↦ κ ^ r * MvPolynomial.eval u (trigPoly R r))
    (fun r hr ↦ by
      split_ifs with hr0
      · subst hr0; simp only [iteratedDeriv_zero]
        exact (Real.abs_sin_sub_sin_le _ _).trans (h0_diff i)
      · exact (abs_iteratedDeriv_sin_cos_diff R hR_nonneg hR_deg hR_bound G hG_bound
          hN hκ hm hθm hθ0 hs E i r (by omega)
          fun q hq1 hq2 ↦ hE q hq1 (hq2.trans hr)).1)
    (fun r hr ↦ (abs_iteratedDeriv_sin_cos_le_kappa hκ.le hu
      (fun j _ ↦ hR_nonneg j)
      (contDiff_apply_pi hcd0 i) r fun q hq1 hq2 ↦ by
        rw [← iteratedDeriv_apply_pi hcd0 q s i]
        exact (norm_le_pi_norm _ i).trans
          (hR_bound hN hκ hθ0 s q hq1)).1)
  calc (κ / (N : ℝ)) *
        |iteratedDeriv k (Sm * fun τ ↦ Real.sin (θm τ i)) s -
          iteratedDeriv k (S0 * fun τ ↦ Real.sin (θ0 τ i)) s|
      ≤ (κ / (N : ℝ)) *
          ∑ r ∈ Finset.range (k + 1),
            (k.choose r : ℝ) *
              ((2 * (N : ℝ) *
                (if hr0 : r = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)
                  else (trigDiffPoly R hR_nonneg hR_deg G E r (by omega)).evalAt m κ s v u)) *
                (κ ^ (k - r) * MvPolynomial.eval u (trigPoly R (k - r))) +
               (2 * (N : ℝ) * (trigTwoTerm G r).evalAt m κ s v u) *
                (if hkr0 : k - r = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)
                  else (trigDiffPoly R hR_nonneg hR_deg G E (k - r) (by omega)).evalAt
                    m κ s v u)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ ≤ (winfreeFieldDiffPoly R hR_nonneg hR_deg G E k).evalAt m κ s v u := by
        rw [winfreeFieldDiffPoly, FieldDiffPoly.evalAt_sumRange, Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [dite_eq_left_of_eq_true (eq_true hr_le), FieldDiffPoly.evalAt_smulNat, Nat.cast_mul,
          Nat.cast_ofNat]
        have hfact : (κ / (N : ℝ)) *
            ((k.choose r : ℝ) *
              ((2 * (N : ℝ) *
                (if hr0 : r = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)
                  else (trigDiffPoly R hR_nonneg hR_deg G E r (by omega)).evalAt m κ s v u)) *
                (κ ^ (k - r) * MvPolynomial.eval u (trigPoly R (k - r))) +
               (2 * (N : ℝ) * (trigTwoTerm G r).evalAt m κ s v u) *
                (if hkr0 : k - r = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)
                  else (trigDiffPoly R hR_nonneg hR_deg G E (k - r) (by omega)).evalAt
                    m κ s v u))) =
            (2 * (k.choose r : ℝ)) *
              (κ * ((if hr0 : r = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)
                  else (trigDiffPoly R hR_nonneg hR_deg G E r (by omega)).evalAt m κ s v u) *
                (κ ^ (k - r) * MvPolynomial.eval u (trigPoly R (k - r)))) +
               κ * ((trigTwoTerm G r).evalAt m κ s v u *
                (if hkr0 : k - r = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)
                  else (trigDiffPoly R hR_nonneg hR_deg G E (k - r) (by omega)).evalAt
                    m κ s v u))) := by
          have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
          field_simp [hN0]
        rw [hfact]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [FieldDiffPoly.evalAt_def, FieldDiffPoly.add_def]
        simp only [map_add]
        have hp1 : κ * ((if hr0 : r = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)
              else (trigDiffPoly R hR_nonneg hR_deg G E r (by omega)).evalAt m κ s v u) *
              (κ ^ (k - r) * MvPolynomial.eval u (trigPoly R (k - r)))) ≤
            (if hr0 : r = 0 then
              FieldDiffPoly.zeroMulFirstOrder k (trigPoly R k)
                (isNonnegPoly_trigPoly (fun j _ ↦ hR_nonneg j) k)
                (hasDegBound_trigPoly (fun j _ ↦ hR_deg j) k)
            else
              FieldDiffPoly.ofTrigErrPoly
                (((trigDiffPoly R hR_nonneg hR_deg G E r (by omega)).mulFirstOrder (k - r)
                  (trigPoly R (k - r))
                  (isNonnegPoly_trigPoly (fun j _ ↦ hR_nonneg j) (k - r))
                  (hasDegBound_trigPoly (fun j _ ↦ hR_deg j) (k - r))).cast (by omega))).evalAt
              m κ s v u := by
          split_ifs with hr0
          · subst hr0; simp only [Nat.sub_zero]
            exact FieldDiffPoly.evalAt_zeroMulFirstOrder_le k (trigPoly R k)
              (isNonnegPoly_trigPoly (fun j _ ↦ hR_nonneg j) k)
              (hasDegBound_trigPoly (fun j _ ↦ hR_deg j) k) hκ
          · have h1 := (trigDiffPoly R hR_nonneg hR_deg G E r (by omega)).evalAt_mulFirstOrder_le
              (k - r) (trigPoly R (k - r))
              (isNonnegPoly_trigPoly (fun j _ ↦ hR_nonneg j) (k - r))
              (hasDegBound_trigPoly (fun j _ ↦ hR_deg j) (k - r)) hκ hm hs (ν := ν) (ω₀ := ω₀)
            have h2 := FieldDiffPoly.evalAt_ofTrigErrPoly_le
              (((trigDiffPoly R hR_nonneg hR_deg G E r (by omega)).mulFirstOrder (k - r)
                (trigPoly R (k - r))
                (isNonnegPoly_trigPoly (fun j _ ↦ hR_nonneg j) (k - r))
                (hasDegBound_trigPoly (fun j _ ↦ hR_deg j) (k - r))).cast
                  (by omega : r + (k - r) = k))
              hκ hm hs (ν := ν) (ω₀ := ω₀)
            rw [TrigErrPoly.evalAt_cast] at h2
            rw [mul_comm] at h1
            exact (mul_le_mul_of_nonneg_left h1 hκ.le).trans h2
        have hp2 : κ * ((trigTwoTerm G r).evalAt m κ s v u *
              (if hkr0 : k - r = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s)
                else (trigDiffPoly R hR_nonneg hR_deg G E (k - r) (by omega)).evalAt
                  m κ s v u)) ≤
            (if hkr0 : k - r = 0 then
              FieldDiffPoly.zeroMulTwoTerm k ((trigTwoTerm G r).cast (by omega))
            else
              (FieldDiffPoly.mulTwoTermKappa (trigTwoTerm G r)
                (trigDiffPoly R hR_nonneg hR_deg G E (k - r) (by omega))).cast
                (by omega : (k - r) + r = k)).evalAt m κ s v u := by
          split_ifs with hkr0
          · have h1 := FieldDiffPoly.evalAt_zeroMulTwoTerm_le k
              ((trigTwoTerm G r).cast (by omega)) hκ hm hs (ν := ν) (ω₀ := ω₀)
            rwa [TwoTermPoly.evalAt_cast] at h1
          · rw [FieldDiffPoly.evalAt_cast]
            exact FieldDiffPoly.evalAt_mulTwoTermKappa_le (trigTwoTerm G r)
              (trigDiffPoly R hR_nonneg hR_deg G E (k - r) (by omega)) hκ hm hs (ν := ν) (ω₀ := ω₀)
        rw [FieldDiffPoly.evalAt_def] at hp1 hp2
        linarith

private noncomputable def tikhonovErrPoly
    (R : ℕ → MvPolynomial (Fin 2) ℝ) (hR_nonneg : ∀ j, IsNonnegPoly (R j))
    (hR_deg : ∀ j, HasDegBound j (R j))
    (hR_deg_pred : ∀ j, 1 ≤ j → HasDegBound j (R (j + 1)))
    (G : ∀ j, 1 ≤ j → TwoTermPoly j) :
    ∀ n : ℕ, 1 ≤ n → ErrPoly n
  | 0, hn => by omega
  | k + 1, _ =>
    let E_prev : ∀ j, 1 ≤ j → ErrPoly j := fun j hj ↦
      if j ≤ k then tikhonovErrPoly R hR_nonneg hR_deg hR_deg_pred G j hj else ErrPoly.zero j
    let W := winfreeFieldDiffPoly R hR_nonneg hR_deg G E_prev k
    { p1 := inertialInitPoly G (k + 1) (by omega) + liftPoly (k + 1) (R (k + 1))
      p2 := W.p2
      q := W.q + R (k + 2)
      hp1 := isNonnegPoly_add (isNonnegPoly_inertialInitPoly G (k + 1) (by omega))
        (isNonnegPoly_liftPoly (k + 1) (hR_nonneg (k + 1)))
      hp2 := W.hp2
      hq := isNonnegPoly_add W.hq (hR_nonneg (k + 2))
      hdeg := hasDegBound_add W.hdeg (hR_deg_pred (k + 1) (by omega)) }

private lemma norm_iteratedDeriv_diff_le
    (R : ℕ → MvPolynomial (Fin 2) ℝ) (hR_nonneg : ∀ j, IsNonnegPoly (R j))
    (hR_deg : ∀ j, HasDegBound j (R j))
    (hR_deg_pred : ∀ j, 1 ≤ j → HasDegBound j (R (j + 1)))
    (hR_bound : ∀ {N : ℕ}, 0 < N → ∀ {ν : Fin N → ℝ} {κ : ℝ}, 0 < κ →
      ∀ {θ₀ ω₀ : Fin N → ℝ} {θ0 : ℝ → Fin N → ℝ},
        IsFirstOrderWinfreeSol ν κ θ₀ θ0 → ∀ (t : ℝ) (n : ℕ), 1 ≤ n →
          ‖iteratedDeriv n θ0 t‖ ≤ κ ^ n * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R n))
    (G : ∀ j, 1 ≤ j → TwoTermPoly j)
    (hG_bound : ∀ {N : ℕ}, 0 < N → ∀ {ν : Fin N → ℝ} {κ m : ℝ}, 0 < κ → 0 < m →
      ∀ {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ},
        IsInertialWinfreeSol ν κ m θ₀ ω₀ θm → ∀ {t : ℝ}, 0 ≤ t →
          ∀ (n : ℕ) (hn : 1 ≤ n),
            ‖iteratedDeriv n θm t‖ ≤
              (G n hn).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ])
    {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θm θ0 : ℝ → Fin N → ℝ}
    (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm) (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ (n : ℕ) (hn : 1 ≤ n),
      ‖iteratedDeriv n θm t - iteratedDeriv n θ0 t‖ ≤
        (tikhonovErrPoly R hR_nonneg hR_deg hR_deg_pred G n hn).evalAt m κ t
          ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ]
  | 0, hn => by omega
  | k + 1, _ => by
    let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
    let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
    have hv := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
    have hu := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
    rw [pi_norm_le_iff_of_nonneg
      ((tikhonovErrPoly R hR_nonneg hR_deg hR_deg_pred G (k + 1) (by omega)).evalAt_nonneg
        hm hκ.le ht hv hu)]
    intro i
    rw [Real.norm_eq_abs, Pi.sub_apply, iteratedDeriv_inertial_eq_duhamel hm hθm k i t,
      iteratedDeriv_firstOrder_eq_duhamel hm hθ0 k i t]
    have h1t : 1 ≤ (1 + t / m) ^ (k + 1) :=
      one_le_pow₀ (by have := div_nonneg ht hm.le; linarith)
    have hinit : |(iteratedDeriv (k + 1) θm 0 i - iteratedDeriv (k + 1) θ0 0 i) *
        Real.exp (-t / m)| ≤
        MvPolynomial.eval v
          (inertialInitPoly G (k + 1) (by omega) + liftPoly (k + 1) (R (k + 1))) *
          errBasis1 (k + 1) m t := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), map_add]
      have hm_le : |iteratedDeriv (k + 1) θm 0 i| ≤
          MvPolynomial.eval v (inertialInitPoly G (k + 1) (by omega)) *
            (m ^ (-((k + 1 : ℕ) : ℤ)) * (1 + t / m) ^ (k + 1)) := by
        have h0 := (norm_le_pi_norm (iteratedDeriv (k + 1) θm 0) i).trans
          (norm_iteratedDeriv_inertial_zero_le G hG_bound hN hκ hm hθm (k + 1) (by omega))
        have hnn : 0 ≤ m ^ (-((k + 1 : ℕ) : ℤ)) *
            MvPolynomial.eval v (inertialInitPoly G (k + 1) (by omega)) :=
          mul_nonneg (zpow_nonneg hm.le _)
            (eval_nonneg_of_isNonnegPoly
              (isNonnegPoly_inertialInitPoly G (k + 1) (by omega)) hv)
        dsimp [v] at h0 ⊢
        calc |iteratedDeriv (k + 1) θm 0 i|
            ≤ m ^ (-((k + 1 : ℕ) : ℤ)) *
                MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
                  (inertialInitPoly G (k + 1) (by omega)) := h0
          _ = (m ^ (-((k + 1 : ℕ) : ℤ)) *
                MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
                  (inertialInitPoly G (k + 1) (by omega))) * 1 := (mul_one _).symm
          _ ≤ (m ^ (-((k + 1 : ℕ) : ℤ)) *
                MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
                  (inertialInitPoly G (k + 1) (by omega))) * (1 + t / m) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left h1t hnn
          _ = MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
                (inertialInitPoly G (k + 1) (by omega)) *
                (m ^ (-((k + 1 : ℕ) : ℤ)) * (1 + t / m) ^ (k + 1)) := by ring
      have h0_le : |iteratedDeriv (k + 1) θ0 0 i| ≤
          MvPolynomial.eval v (liftPoly (k + 1) (R (k + 1))) *
            (m ^ (-((k + 1 : ℕ) : ℤ)) * (1 + t / m) ^ (k + 1)) := by
        have h0 := (norm_le_pi_norm (iteratedDeriv (k + 1) θ0 0) i).trans
          (hR_bound hN hκ (ω₀ := ω₀) hθ0 0 (k + 1) (by omega))
        rw [eval_liftPoly hκ (k + 1) (hR_deg (k + 1))]
        have hmk : (m * κ) ^ (k + 1) * m ^ (-((k + 1 : ℕ) : ℤ)) = κ ^ (k + 1) := by
          rw [mul_pow, ← zpow_natCast m (k + 1)]
          calc (m ^ ((k + 1 : ℕ) : ℤ) * κ ^ (k + 1)) * m ^ (-((k + 1 : ℕ) : ℤ))
              = (m ^ ((k + 1 : ℕ) : ℤ) * m ^ (-((k + 1 : ℕ) : ℤ))) * κ ^ (k + 1) := by ring
            _ = 1 * κ ^ (k + 1) := by
                rw [← zpow_add₀ hm.ne', add_neg_cancel, zpow_zero]
            _ = κ ^ (k + 1) := one_mul _
        have hnn : 0 ≤ κ ^ (k + 1) * MvPolynomial.eval u (R (k + 1)) :=
          mul_nonneg (pow_nonneg hκ.le _)
            (eval_nonneg_of_isNonnegPoly (hR_nonneg (k + 1)) hu)
        dsimp [v, u] at h0 ⊢
        calc |iteratedDeriv (k + 1) θ0 0 i|
            ≤ κ ^ (k + 1) * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R (k + 1)) := h0
          _ = (κ ^ (k + 1) * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R (k + 1))) * 1 :=
              (mul_one _).symm
          _ ≤ (κ ^ (k + 1) * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R (k + 1))) *
                (1 + t / m) ^ (k + 1) := mul_le_mul_of_nonneg_left h1t hnn
          _ = ((m * κ) ^ (k + 1) * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R (k + 1))) *
                (m ^ (-((k + 1 : ℕ) : ℤ)) * (1 + t / m) ^ (k + 1)) := by
              calc (κ ^ (k + 1) * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R (k + 1))) *
                    (1 + t / m) ^ (k + 1)
                  = (((m * κ) ^ (k + 1) * m ^ (-((k + 1 : ℕ) : ℤ))) *
                      MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R (k + 1))) *
                      (1 + t / m) ^ (k + 1) := by rw [hmk]
                _ = ((m * κ) ^ (k + 1) * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R (k + 1))) *
                      (m ^ (-((k + 1 : ℕ) : ℤ)) * (1 + t / m) ^ (k + 1)) := by ring
      have htri : |iteratedDeriv (k + 1) θm 0 i - iteratedDeriv (k + 1) θ0 0 i| ≤
          |iteratedDeriv (k + 1) θm 0 i| + |iteratedDeriv (k + 1) θ0 0 i| := abs_sub _ _
      rw [errBasis1_def]
      calc |iteratedDeriv (k + 1) θm 0 i - iteratedDeriv (k + 1) θ0 0 i| * Real.exp (-t / m)
          ≤ (|iteratedDeriv (k + 1) θm 0 i| + |iteratedDeriv (k + 1) θ0 0 i|) *
              Real.exp (-t / m) := mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
        _ ≤ (MvPolynomial.eval v (inertialInitPoly G (k + 1) (by omega)) *
                (m ^ (-((k + 1 : ℕ) : ℤ)) * (1 + t / m) ^ (k + 1)) +
              MvPolynomial.eval v (liftPoly (k + 1) (R (k + 1))) *
                (m ^ (-((k + 1 : ℕ) : ℤ)) * (1 + t / m) ^ (k + 1))) * Real.exp (-t / m) := by
              gcongr
        _ = (MvPolynomial.eval v (inertialInitPoly G (k + 1) (by omega)) +
              MvPolynomial.eval v (liftPoly (k + 1) (R (k + 1)))) *
              (m ^ (-((k + 1 : ℕ) : ℤ)) * (1 + t / m) ^ (k + 1) * Real.exp (-t / m)) := by ring
    have hF_cdm : ContDiff ℝ ⊤ (fun s ↦ winfreeField ν κ (θm s) i) :=
      contDiff_apply_pi (contDiff_winfreeField_comp ν κ (isInertialWinfreeSol_contDiff hθm)) i
    have hF_cd0 : ContDiff ℝ ⊤ (fun s ↦ winfreeField ν κ (θ0 s) i) :=
      contDiff_apply_pi (contDiff_winfreeField_comp ν κ (isFirstOrderWinfreeSol_contDiff hθ0)) i
    let E_prev : ∀ j, 1 ≤ j → ErrPoly j := fun j hj ↦
      if j ≤ k then tikhonovErrPoly R hR_nonneg hR_deg hR_deg_pred G j hj else ErrPoly.zero j
    let W := winfreeFieldDiffPoly R hR_nonneg hR_deg G E_prev k
    let A₁ : ℝ := MvPolynomial.eval v W.p2 * (m ^ (-(k : ℤ)) * κ)
    let A₂ : ℝ := MvPolynomial.eval u W.q * (m * κ ^ (k + 2))
    have hA₁_nn : 0 ≤ A₁ := mul_nonneg (eval_nonneg_of_isNonnegPoly W.hp2 hv)
      (mul_nonneg (zpow_nonneg hm.le _) hκ.le)
    have hA₂_nn : 0 ≤ A₂ := mul_nonneg (eval_nonneg_of_isNonnegPoly W.hq hu)
      (mul_nonneg hm.le (pow_nonneg hκ.le _))
    have hduhamel_diff :
        |(1 / m) * ∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) *
              (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
                iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s)| ≤
        MvPolynomial.eval v W.p2 * errBasis2 (k + 1) m κ t +
          MvPolynomial.eval u W.q * errBasis3 (k + 1) m κ t := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / m)]
      have hint_mono :
          |∫ s in (0 : ℝ)..t,
              Real.exp (-(t - s) / m) *
                (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
                  iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s)| ≤
          ∫ s in (0 : ℝ)..t,
              Real.exp (-(t - s) / m) *
                (A₁ * ((1 + s / m) ^ k * Real.exp (4 * κ * s - s / m)) +
                  A₂ * Real.exp (4 * κ * s)) := by
        calc _ ≤ ∫ s in (0 : ℝ)..t,
                |Real.exp (-(t - s) / m) *
                  (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
                    iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s)| :=
              intervalIntegral.abs_integral_le_integral_abs ht
          _ ≤ _ := by
              refine intervalIntegral.integral_mono_on ht
                (Continuous.intervalIntegrable
                  (by have := (hF_cdm.of_le le_top).continuous_iteratedDeriv k le_rfl
                      have := (hF_cd0.of_le le_top).continuous_iteratedDeriv k le_rfl
                      fun_prop) 0 t)
                (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              have hF := abs_iteratedDeriv_winfreeField_diff_le R hR_nonneg hR_deg hR_bound
                G hG_bound hN hκ hm hθm hθ0 hs.1 k E_prev
                (fun j hj1 hj2 ↦ by
                  dsimp [E_prev]; split_ifs
                  exact norm_iteratedDeriv_diff_le R hR_nonneg hR_deg hR_deg_pred hR_bound
                    G hG_bound hN hκ hm hθm hθ0 hs.1 j hj1) i
              refine hF.trans_eq ?_
              dsimp [W, A₁, A₂, FieldDiffPoly.evalAt_def, errBasis3_def, v, u]; ring
      have hsplit :
          ∫ s in (0 : ℝ)..t,
              Real.exp (-(t - s) / m) *
                (A₁ * ((1 + s / m) ^ k * Real.exp (4 * κ * s - s / m)) +
                  A₂ * Real.exp (4 * κ * s)) =
          A₁ * (∫ s in (0 : ℝ)..t,
              Real.exp (-(t - s) / m) * ((1 + s / m) ^ k * Real.exp (4 * κ * s - s / m))) +
          A₂ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * Real.exp (4 * κ * s)) := by
        have hlin : ∀ s : ℝ,
            Real.exp (-(t - s) / m) *
              (A₁ * ((1 + s / m) ^ k * Real.exp (4 * κ * s - s / m)) +
                A₂ * Real.exp (4 * κ * s)) =
            A₁ * (Real.exp (-(t - s) / m) * ((1 + s / m) ^ k * Real.exp (4 * κ * s - s / m))) +
            A₂ * (Real.exp (-(t - s) / m) * Real.exp (4 * κ * s)) := fun s ↦ by ring
        rw [intervalIntegral.integral_congr fun s _ ↦ hlin s,
          intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) 0 t)
            (Continuous.intervalIntegrable (by fun_prop) 0 t),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hq_int : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * Real.exp (4 * κ * s) ≤
          m * Real.exp (4 * κ * t) := by
        have h1 : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * Real.exp (4 * κ * s) ≤
            ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * Real.exp (4 * κ * t) := by
          refine intervalIntegral.integral_mono_on ht
            (Continuous.intervalIntegrable (by fun_prop) 0 t)
            (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (Real.exp_pos _).le
        rw [intervalIntegral.integral_mul_const, integral_exp_sub_div_hd hm] at h1
        have h1m : 1 - Real.exp (-t / m) ≤ 1 := by linarith [(Real.exp_pos (-t / m)).le]
        calc _ ≤ m * (1 - Real.exp (-t / m)) * Real.exp (4 * κ * t) := h1
          _ ≤ m * 1 * Real.exp (4 * κ * t) := by gcongr
          _ = m * Real.exp (4 * κ * t) := by ring
      dsimp [errBasis2_def, errBasis3_def, A₁, A₂] at hA₁_nn hA₂_nn ⊢
      calc (1 / m) * |∫ s in (0 : ℝ)..t,
              Real.exp (-(t - s) / m) *
                (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
                  iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s)|
          ≤ (1 / m) * (A₁ * (m * (1 + t / m) ^ (k + 1) * Real.exp (4 * κ * t - t / m)) +
              A₂ * (m * Real.exp (4 * κ * t))) := by
            refine mul_le_mul_of_nonneg_left (hint_mono.trans ?_) (by positivity)
            rw [hsplit]
            exact add_le_add
              (mul_le_mul_of_nonneg_left
                (integral_exp_mul_one_add_div_exp_sub_le hm hκ.le ht k) hA₁_nn)
              (mul_le_mul_of_nonneg_left hq_int hA₂_nn)
        _ = MvPolynomial.eval v W.p2 * errBasis2 (k + 1) m κ t +
              MvPolynomial.eval u W.q * errBasis3 (k + 1) m κ t := by
            have hm_exp : (1 / m) * (m ^ (-(k : ℤ)) * m) = m ^ (1 - ((k : ℤ) + 1)) := by
              have heq : 1 - ((k : ℤ) + 1) = (-(k : ℤ)) + 0 := by omega
              calc (1 / m) * (m ^ (-(k : ℤ)) * m)
                  = m ^ (-(k : ℤ)) * ((1 / m) * m) := by ring
                _ = m ^ (-(k : ℤ)) * 1 := by rw [one_div_mul_cancel hm.ne']
                _ = m ^ (1 - ((k : ℤ) + 1)) := by
                    rw [mul_one, heq, zpow_add₀ hm.ne', zpow_zero, mul_one]
            dsimp [A₁, A₂, errBasis2_def, errBasis3_def]
            have h1m : (1 / m) * m = 1 := one_div_mul_cancel hm.ne'
            calc (1 / m) * (MvPolynomial.eval v W.p2 * (m ^ (-(k : ℤ)) * κ) *
                    (m * (1 + t / m) ^ (k + 1) * Real.exp (4 * κ * t - t / m)) +
                    MvPolynomial.eval u W.q * (m * κ ^ (k + 2)) * (m * Real.exp (4 * κ * t)))
                = MvPolynomial.eval v W.p2 * ((1 / m) * (m ^ (-(k : ℤ)) * m)) * κ *
                    (1 + t / m) ^ (k + 1) * Real.exp (4 * κ * t - t / m) +
                    MvPolynomial.eval u W.q * (((1 / m) * m) * m * κ ^ (k + 1 + 1) *
                      Real.exp (4 * κ * t)) := by ring
              _ = _ := by
                    rw [hm_exp, h1m, one_mul]; ring
    have hrem : |∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s) / m) *
            iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s| ≤
        MvPolynomial.eval u (R (k + 2)) * errBasis3 (k + 1) m κ t := by
      have hcd0 : ContDiff ℝ ⊤ θ0 := isFirstOrderWinfreeSol_contDiff hθ0
      have hderiv_eq : deriv θ0 = fun τ ↦ winfreeField ν κ (θ0 τ) := funext fun τ ↦ (hθ0.2 τ).deriv
      have hB_nn : 0 ≤ κ ^ (k + 2) * MvPolynomial.eval u (R (k + 2)) :=
        mul_nonneg (pow_nonneg hκ.le _)
          (eval_nonneg_of_isNonnegPoly (hR_nonneg (k + 2)) hu)
      have hint_le : |∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) *
              iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s| ≤
          (κ ^ (k + 2) * MvPolynomial.eval u (R (k + 2))) *
            (m * (1 - Real.exp (-t / m))) := by
        calc _ ≤ ∫ s in (0 : ℝ)..t,
                |Real.exp (-(t - s) / m) *
                  iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s| :=
              intervalIntegral.abs_integral_le_integral_abs ht
          _ ≤ ∫ s in (0 : ℝ)..t,
                Real.exp (-(t - s) / m) *
                  (κ ^ (k + 2) * MvPolynomial.eval u (R (k + 2))) := by
              refine intervalIntegral.integral_mono_on ht
                (Continuous.intervalIntegrable
                  (by have := (hF_cd0.of_le le_top).continuous_iteratedDeriv (k + 1) le_rfl
                      fun_prop) 0 t)
                (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s _ ↦ ?_
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              have hwf_eq : iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s =
                  iteratedDeriv (k + 2) θ0 s i := by
                rw [← iteratedDeriv_apply_pi (contDiff_winfreeField_comp ν κ hcd0) (k + 1) s i,
                  ← hderiv_eq, ← iteratedDeriv_succ']
              rw [hwf_eq]
              exact (norm_le_pi_norm (iteratedDeriv (k + 2) θ0 s) i).trans
                (hR_bound hN hκ hθ0 s (k + 2) (by omega))
          _ = (κ ^ (k + 2) * MvPolynomial.eval u (R (k + 2))) *
                ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
          _ = _ := by rw [integral_exp_sub_div_hd hm]
      have h1m : 1 - Real.exp (-t / m) ≤ 1 := by linarith [(Real.exp_pos (-t / m)).le]
      have hexp : 1 ≤ Real.exp (4 * κ * t) := Real.one_le_exp (by positivity)
      rw [errBasis3_def]
      calc _ ≤ (κ ^ (k + 2) * MvPolynomial.eval u (R (k + 2))) *
              (m * (1 - Real.exp (-t / m))) := hint_le
        _ ≤ (κ ^ (k + 2) * MvPolynomial.eval u (R (k + 2))) * (m * 1) := by
              gcongr
        _ ≤ (κ ^ (k + 2) * MvPolynomial.eval u (R (k + 2))) *
              (m * Real.exp (4 * κ * t)) := by gcongr
        _ = _ := by ring
    have hsub_int :
        (∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s) / m) * iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s) -
        (∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s) / m) * iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s) =
        ∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s) / m) *
            (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
              iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s) := by
      rw [← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable
          (by have := (hF_cdm.of_le le_top).continuous_iteratedDeriv k le_rfl; fun_prop) 0 t)
        (Continuous.intervalIntegrable
          (by have := (hF_cd0.of_le le_top).continuous_iteratedDeriv k le_rfl; fun_prop) 0 t)]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hsplit_eq :
        (iteratedDeriv (k + 1) θm 0 i * Real.exp (-t / m) +
          (1 / m) * ∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) * iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s) -
        ((iteratedDeriv (k + 1) θ0 0 i * Real.exp (-t / m) +
          (1 / m) * ∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) * iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s) +
          ∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) *
              iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s) =
        ((iteratedDeriv (k + 1) θm 0 i - iteratedDeriv (k + 1) θ0 0 i) * Real.exp (-t / m) +
          (1 / m) * ∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) *
              (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
                iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s)) -
        ∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s) / m) *
            iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s := by
      rw [← hsub_int]
      ring
    rw [hsplit_eq]
    have htri1 := abs_sub
      ((iteratedDeriv (k + 1) θm 0 i - iteratedDeriv (k + 1) θ0 0 i) * Real.exp (-t / m) +
        (1 / m) * ∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s) / m) *
            (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
              iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s))
      (∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) / m) *
          iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s)
    have htri2 := abs_add_le
      ((iteratedDeriv (k + 1) θm 0 i - iteratedDeriv (k + 1) θ0 0 i) * Real.exp (-t / m))
      ((1 / m) * ∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) / m) *
          (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
            iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s))
    have hgoal_eq :
        (tikhonovErrPoly R hR_nonneg hR_deg hR_deg_pred G (k + 1) (by omega)).evalAt m κ t v u =
        (MvPolynomial.eval v
          (inertialInitPoly G (k + 1) (by omega) + liftPoly (k + 1) (R (k + 1))) *
            errBasis1 (k + 1) m t +
        (MvPolynomial.eval v W.p2 * errBasis2 (k + 1) m κ t +
          MvPolynomial.eval u W.q * errBasis3 (k + 1) m κ t)) +
        MvPolynomial.eval u (R (k + 2)) * errBasis3 (k + 1) m κ t := by
      rw [tikhonovErrPoly, ErrPoly.evalAt_def]
      dsimp only [W, E_prev]
      simp only [map_add]
      ring
    rw [hgoal_eq]
    calc |((iteratedDeriv (k + 1) θm 0 i - iteratedDeriv (k + 1) θ0 0 i) * Real.exp (-t / m) +
            (1 / m) * ∫ s in (0 : ℝ)..t,
              Real.exp (-(t - s) / m) *
                (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
                  iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s)) -
          ∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) *
              iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s|
        ≤ |(iteratedDeriv (k + 1) θm 0 i - iteratedDeriv (k + 1) θ0 0 i) * Real.exp (-t / m) +
            (1 / m) * ∫ s in (0 : ℝ)..t,
              Real.exp (-(t - s) / m) *
                (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
                  iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s)| +
          |∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) *
              iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s| := htri1
      _ ≤ (|(iteratedDeriv (k + 1) θm 0 i - iteratedDeriv (k + 1) θ0 0 i) * Real.exp (-t / m)| +
            |(1 / m) * ∫ s in (0 : ℝ)..t,
              Real.exp (-(t - s) / m) *
                (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s -
                  iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s)|) +
            |∫ s in (0 : ℝ)..t,
              Real.exp (-(t - s) / m) *
                iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s| :=
          add_le_add htri2 le_rfl
      _ ≤ (MvPolynomial.eval v
            (inertialInitPoly G (k + 1) (by omega) + liftPoly (k + 1) (R (k + 1))) *
              errBasis1 (k + 1) m t +
            (MvPolynomial.eval v W.p2 * errBasis2 (k + 1) m κ t +
              MvPolynomial.eval u W.q * errBasis3 (k + 1) m κ t)) +
            MvPolynomial.eval u (R (k + 2)) * errBasis3 (k + 1) m κ t :=
          add_le_add (add_le_add hinit hduhamel_diff) hrem

end HigherDerivError

/-- **Quantitative Tikhonov theorem, higher-derivative error bound**
(Proposition 3.5, part 3, Eq. (23)):
for every integer $n \ge 1$, there exist multivariate polynomials
$P_n \in \mathbb{R}[x_0, x_1, x_2]$ and $Q_n \in \mathbb{R}[y_0, y_1]$ (depending only on $n$)
such that for every $N \ge 1$,
$\mathcal{V} \in \mathbb{R}^N$, $\kappa > 0$, $m > 0$, initial data $(\Theta^0, \Omega^0)$, and
all $t \ge 0$, setting $C_n := P_n(m\kappa, m\|\mathcal{V}\|_\infty, m\|\Omega^0\|_\infty) \ge 0$
and $C_n' := Q_n(\|\Omega^0\|_\infty / \kappa, \|\mathcal{V}\|_\infty / \kappa) \ge 0$,
$$
\|\Theta^{(n)}(m, t) - \Theta^{(n)}(0, t)\|_\infty \le
C_n \Bigl(m^{-n}\bigl(1 + \tfrac{t}{m}\bigr)^n e^{-t/m}
  + m^{1-n}\kappa \bigl(1 + \tfrac{t}{m}\bigr)^n e^{4\kappa t - t/m}\Bigr)
+ C_n' m \kappa^{n+1} e^{4\kappa t}.
$$ -/
theorem tikhonov_higher_deriv_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ (P_n : MvPolynomial (Fin 3) ℝ) (Q_n : MvPolynomial (Fin 2) ℝ),
      ∀ {N : ℕ}, 0 < N → ∀ {ν : Fin N → ℝ} {κ m : ℝ}, 0 < κ → 0 < m →
        ∀ {θ₀ ω₀ : Fin N → ℝ} {θm θ0 : ℝ → Fin N → ℝ},
          IsInertialWinfreeSol ν κ m θ₀ ω₀ θm →
          IsFirstOrderWinfreeSol ν κ θ₀ θ0 →
          ∀ {t : ℝ}, 0 ≤ t →
            let C_n := MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] P_n
            let C_n' := MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] Q_n
            0 ≤ C_n ∧ 0 ≤ C_n' ∧
            ‖iteratedDeriv n θm t - iteratedDeriv n θ0 t‖ ≤
              C_n * (m ^ (-(n : ℤ)) * (1 + t / m) ^ n * Real.exp (-t / m) +
                m ^ (1 - (n : ℤ)) * κ * (1 + t / m) ^ n * Real.exp (4 * κ * t - t / m)) +
              C_n' * m * κ ^ (n + 1) * Real.exp (4 * κ * t) := by
  obtain ⟨R, hR_nonneg, hR_deg, hR_deg_pred, hR_bound⟩ := exists_firstOrder_higher_deriv_poly
  obtain ⟨G, hG_bound⟩ := exists_inertial_global_higher_deriv_poly
  let E := tikhonovErrPoly R hR_nonneg hR_deg hR_deg_pred G n hn
  refine ⟨E.p1 + E.p2, E.q, fun {N} hN {ν κ m} hκ hm {θ₀ ω₀ θm θ0} hθm hθ0 {t} ht ↦ ?_⟩
  let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
  let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
  have hv := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
  have hu := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
  have hCn : 0 ≤ MvPolynomial.eval v (E.p1 + E.p2) :=
    eval_nonneg_of_isNonnegPoly (isNonnegPoly_add E.hp1 E.hp2) hv
  have hCn' : 0 ≤ MvPolynomial.eval u E.q := eval_nonneg_of_isNonnegPoly E.hq hu
  refine ⟨hCn, hCn', ?_⟩
  have hdiff := norm_iteratedDeriv_diff_le R hR_nonneg hR_deg hR_deg_pred hR_bound G hG_bound
    hN hκ hm hθm hθ0 ht n hn
  have h1t : 0 ≤ 1 + t / m := by have := div_nonneg ht hm.le; linarith
  have hb1 : 0 ≤ errBasis1 n m t :=
    mul_nonneg (mul_nonneg (zpow_nonneg hm.le _) (pow_nonneg h1t _)) (Real.exp_pos _).le
  have hb2 : 0 ≤ errBasis2 n m κ t :=
    mul_nonneg (mul_nonneg (mul_nonneg (zpow_nonneg hm.le _) hκ.le) (pow_nonneg h1t _))
      (Real.exp_pos _).le
  have hp1 := eval_nonneg_of_isNonnegPoly E.hp1 hv
  have hp2 := eval_nonneg_of_isNonnegPoly E.hp2 hv
  rw [ErrPoly.evalAt_def] at hdiff
  rw [map_add]
  have hcomb : MvPolynomial.eval v E.p1 * errBasis1 n m t +
      MvPolynomial.eval v E.p2 * errBasis2 n m κ t ≤
      (MvPolynomial.eval v E.p1 + MvPolynomial.eval v E.p2) *
        (errBasis1 n m t + errBasis2 n m κ t) := by nlinarith
  have hq_eq : MvPolynomial.eval u E.q * errBasis3 n m κ t =
      MvPolynomial.eval u E.q * m * κ ^ (n + 1) * Real.exp (4 * κ * t) := by
    rw [errBasis3_def]; ring
  dsimp [E, v, u] at hdiff hcomb hq_eq
  calc ‖iteratedDeriv n θm t - iteratedDeriv n θ0 t‖
      ≤ MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] E.p1 * errBasis1 n m t +
          MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] E.p2 * errBasis2 n m κ t +
          MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] E.q * errBasis3 n m κ t := hdiff
    _ ≤ (MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] E.p1 +
            MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] E.p2) *
          (errBasis1 n m t + errBasis2 n m κ t) +
          MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] E.q * errBasis3 n m κ t :=
        add_le_add hcomb le_rfl
    _ = _ := by rw [hq_eq, errBasis1_def, errBasis2_def]

end Papers.arxiv_2605_01695
