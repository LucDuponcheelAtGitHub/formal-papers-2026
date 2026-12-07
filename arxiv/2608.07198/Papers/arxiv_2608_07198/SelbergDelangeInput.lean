module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.SelbergDelange.CesaroAsymptotic
public import PaperLib.NumberTheory.Analytic.SelbergDelange.Theorem
public import PaperLib.NumberTheory.Analytic.SelbergDelange.ZetaPower
public import Papers.arxiv_2608_07198.AnalyticKernelTools
public import Papers.arxiv_2608_07198.ArithAppTools
public import Papers.arxiv_2608_07198.FractionalDivisor

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Papers.arxiv_2608_07198.SiegelWalfiszLogBound

/-!
# Selberg–Delange Input and Major-Arc Coefficients

Formalizes Section 5.1 and the preparatory coefficient layer of Section 5.3
(Proposition 5.1, Lemma 5.8, Proposition 5.9(i), Eq. (5.7), and Eq. (5.11)) of Nicolas Robles,
"Heath-Brown identities for fractional powers of $\zeta$" (`arXiv:2608.07198`).

## Main declarations

- `PropertyP`: Paper-level Selberg–Delange Property $\mathcal{P}(w; c_0, \delta, M)$ extending
  `AnalyticNumberTheory.HasPropertyP` with `0 < M` and explicit `LSeriesSummable` convergence on
  `1 < s.re`.
- `prop_LSD`: Paper-level specialization of the Selberg–Delange theorem
  (`AnalyticNumberTheory.selberg_delange_bounded`) together with uniform Cauchy bounds for
  `AnalyticNumberTheory.selbergDelangeKappa`.
- `prop_LSD_false_without_one_le_M`: Disproof of the unguarded `0 < M` form of Proposition 5.1
  (`prop:LSD`) without the lower bound `1 ≤ M`.
- `coprimeDivisorCoeff`, `coprimeEulerCorrection`, `coprimeEulerCorrection_one`, `lem_propertyP`:
  The coprime Dirichlet series $F_q(s) = \sum_{(b,q)=1} d_z(b) b^{-s} = \zeta(s)^z G_q(s)$ and its
  verification of Property $\mathcal{P}(z; 1/4, 1, 3^{\omega(q)})$.
- `localLogMoment`, `majorArcTheta`, `majorArcCoeff`: The logarithmic moments $m_i(q)$ and
  major-arc expansion coefficients $\theta_j(z, q)$ and
  $\lambda_j(z, q)$.
- `majorArcTheta_zero`, `majorArcCoeff_zero`, `exists_norm_majorArcTheta_le`,
  `exists_norm_majorArcCoeff_le`: Leading evaluations $\theta_0(z, q) = \lambda_0(z, q) =
  g_z(q) / \Gamma(z)$ and decay bounds $\ll_{z, j, \varepsilon} q^{-1 + \varepsilon}$
  (Proposition 5.9(i), Eq. (1.12)).
-/

public section

namespace Papers.arxiv_2608_07198

open AnalyticNumberTheory Complex Finset Real

/-! ### Proposition `prop:LSD`: Selberg–Delange Input -/

/-- Analytic Selberg–Delange property $\mathcal{P}(w; c_0, \delta, M)$ (`\S 5.1`,
`main_HB_fractional.tex:3041-3052`): extends `AnalyticNumberTheory.HasPropertyP` with strict
positivity `0 < M` and explicit Dirichlet-series convergence `LSeriesSummable a s` on
`1 < s.re` (guarding against `LSeries` zero-on-divergence totalization). -/
structure PropertyP (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (c₀ δ M : ℝ) : Prop where
  /-- Underlying `AnalyticNumberTheory.HasPropertyP` witness from `PaperLib`. -/
  toHasPropertyP : AnalyticNumberTheory.HasPropertyP a G w c₀ δ M
  /-- Strict positivity `M > 0`. -/
  hM_pos : 0 < M
  /-- Convergence of `\sum_{n \ge 1} a_n n^{-s}` on `1 < s.re`. -/
  hsummable : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s

/-- Proposition `prop:LSD`: uniform Selberg–Delange asymptotic expansion for bounded-coefficient
Dirichlet series satisfying `PropertyP`, bundled with the uniform Cauchy estimate on
`AnalyticNumberTheory.selbergDelangeKappa`. -/
theorem prop_LSD {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j : ℕ, ∃ Cκ : ℝ, 0 < Cκ ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
        ‖w‖ ≤ 1 → PropertyP a G w c₀ δ M → ‖selbergDelangeKappa G w j‖ ≤ Cκ * M) ∧
      ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
        ‖w‖ ≤ 1 → 1 ≤ M → (∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 1) → PropertyP a G w c₀ δ M →
        ∀ x : ℝ, 3 ≤ x →
          ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
            (x : ℂ) * ∑ j ∈ Finset.range J,
              selbergDelangeMu G w j * ((Real.log x : ℂ) ^ (w - 1 - (j : ℂ)))‖ ≤
            C * M * x * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  obtain ⟨C, hC, hsd⟩ := selberg_delange_bounded hc₀ hδ₀ hδ₁ J
  refine ⟨C, hC, fun j ↦ ?_,
    fun a G w M hw hM ha hP x hx ↦ hsd a G w M hw hM hP.toHasPropertyP ha x hx⟩
  obtain ⟨Cκ, hCκ, hκ⟩ := exists_norm_selbergDelangeKappa_le hc₀ hδ₀ hδ₁ j
  exact ⟨Cκ, hCκ, fun a G w M hw hP ↦ hκ a G w M hw hP.toHasPropertyP⟩

/-- Disproof of the unguarded `0 < M` form of Proposition `prop:LSD`: without the lower bound
`1 ≤ M` coming from the majorant parameter `max(M, 1)`, the uniform bound fails already for
`c₀ = 1 / 4`, `δ = 1 / 2`, `J = 1`, and `w = 0`. -/
theorem prop_LSD_false_without_one_le_M :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
      ‖w‖ ≤ 1 → (∀ n : ℕ, ‖a n‖ ≤ 1) → PropertyP a G w (1 / 4) (1 / 2) M →
      ∀ x : ℝ, 3 ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
          (x : ℂ) * ∑ j ∈ Finset.range 1,
            selbergDelangeMu G w j * ((Real.log x : ℂ) ^ (w - 1 - (j : ℂ)))‖ ≤
          C * M * x * (Real.log x) ^ (w.re - 1 - (1 : ℝ)) := by
  rintro ⟨C, hC, h⟩
  let N : ℕ := max 3 (⌈(4 * C + 1) ^ 4⌉₊ + 1)
  have hN3 : 3 ≤ N := le_max_left _ _
  have hN3_r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN_gt : (4 * C + 1) ^ 4 < (N : ℝ) := by
    have h1 : ⌈(4 * C + 1) ^ 4⌉₊ + 1 ≤ N := le_max_right _ _
    have h2 : (4 * C + 1) ^ 4 ≤ (⌈(4 * C + 1) ^ 4⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈(4 * C + 1) ^ 4⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  let a : ℕ → ℂ := fun n ↦ if n = N then 1 else if n = N + 1 then -1 else 0
  let G : ℂ → ℂ := fun s ↦ (N : ℂ) ^ (-s) - ((N + 1 : ℕ) : ℂ) ^ (-s)
  let M : ℝ := 4 * (N : ℝ) ^ (-(5 / 4 : ℝ))
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ 1 := fun n ↦ by
    dsimp only [a]; split_ifs <;> simp
  have hP : PropertyP a G 0 (1 / 4) (1 / 2) M := by
    refine
      { toHasPropertyP := ?_
        hM_pos := hM_pos
        hsummable := fun s hs ↦
          LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ha_le n) hs }
    refine ⟨by norm_num, by norm_num, by norm_num, hM_pos.le, ?_, ?_, ?_⟩
    · have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN10 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact ((differentiable_id.neg.const_cpow (Or.inl hN0)).sub
        (differentiable_id.neg.const_cpow (Or.inl hN10))).differentiableOn
    · intro s hs
      have hre : (3 / 4 : ℝ) ≤ s.re := by
        rw [mem_selbergDelangeRegion] at hs
        have hden : 1 ≤ 1 + max 0 (Real.log |s.im|) := by
          linarith [le_max_left 0 (Real.log |s.im|)]
        have hdiv : (1 / 4 : ℝ) / (1 + max 0 (Real.log |s.im|)) ≤ 1 / 4 :=
          div_le_self (by norm_num) hden
        linarith
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      have h1im : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
      have h1im_pow : (1 : ℝ) ≤ (1 + |s.im|) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow h1im (by norm_num)
      have hN1_ge : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      by_cases hs2 : 2 ≤ s.re
      · have h1 : ‖(N : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (-(2 : ℝ)) := by
          rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        have h2 : ‖((N + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (-(2 : ℝ)) := by
          rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), Complex.neg_re]
          calc ((N + 1 : ℕ) : ℝ) ^ (-s.re)
              ≤ (N : ℝ) ^ (-s.re) := Real.rpow_le_rpow_of_nonpos hN_pos hN1_ge (by linarith)
            _ ≤ (N : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        have hpow : (N : ℝ) ^ (-(2 : ℝ)) ≤ (N : ℝ) ^ (-(5 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        calc ‖G s‖ ≤ ‖(N : ℂ) ^ (-s)‖ + ‖((N + 1 : ℕ) : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 2 * (N : ℝ) ^ (-(2 : ℝ)) := by linarith
          _ ≤ 4 * (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
              have : 0 ≤ (N : ℝ) ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg hN_pos.le _
              linarith
          _ = M * 1 := by dsimp only [M]; ring
          _ ≤ M * (1 + |s.im|) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left h1im_pow hM_pos.le
      · push Not at hs2
        by_cases him : (N : ℝ) ≤ |s.im|
        · have h1 : ‖(N : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
            exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          have h2 : ‖((N + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), Complex.neg_re]
            calc ((N + 1 : ℕ) : ℝ) ^ (-s.re)
                ≤ (N : ℝ) ^ (-s.re) := Real.rpow_le_rpow_of_nonpos hN_pos hN1_ge (by linarith)
              _ ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          have hsplit : (N : ℝ) ^ (-(3 / 4 : ℝ)) =
              (N : ℝ) ^ (-(5 / 4 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; norm_num
          have hN_im : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (1 + |s.im|) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hN_pos.le (by linarith) (by norm_num)
          calc ‖G s‖ ≤ ‖(N : ℂ) ^ (-s)‖ + ‖((N + 1 : ℕ) : ℂ) ^ (-s)‖ := norm_sub_le _ _
            _ ≤ 2 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by linarith
            _ = 2 * (N : ℝ) ^ (-(5 / 4 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hsplit]; ring
            _ ≤ 4 * (N : ℝ) ^ (-(5 / 4 : ℝ)) * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
                have hnn1 : 0 ≤ (N : ℝ) ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg hN_pos.le _
                have hnn2 : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hN_pos.le _
                exact mul_le_mul (by linarith) hN_im hnn2 (by positivity)
        · push Not at him
          let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-s)
          let K : ℝ := 2 * (1 + |s.im|) * (N : ℝ) ^ (-(7 / 4 : ℝ))
          have hderiv : ∀ t ∈ Set.Icc (N : ℝ) ((N : ℝ) + 1),
              HasDerivWithinAt f ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (N : ℝ) ((N : ℝ) + 1)) t := by
            intro t ht
            have ht_pos : 0 < t := lt_of_lt_of_le hN_pos ht.1
            have h1 : HasDerivAt (fun z : ℂ ↦ z ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
              simpa [mul_one] using (hasDerivAt_id (t : ℂ)).cpow_const
                (c := -s) (Or.inl (by simpa using ht_pos))
            exact h1.comp_ofReal.hasDerivWithinAt
          have hbound_d : ∀ t ∈ Set.Icc (N : ℝ) ((N : ℝ) + 1),
              ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ K := by
            intro t ht
            have ht_pos : 0 < t := lt_of_lt_of_le hN_pos ht.1
            have hs_norm : ‖s‖ ≤ 2 * (1 + |s.im|) := by
              have hle := Complex.norm_le_abs_re_add_abs_im s
              rw [abs_of_pos (by linarith : 0 < s.re)] at hle
              linarith
            have ht_pow : ‖(t : ℂ) ^ (-s - 1)‖ ≤ (N : ℝ) ^ (-(7 / 4 : ℝ)) := by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
              have hre_sub : (-s - 1).re = -s.re - 1 := by simp
              rw [hre_sub]
              calc t ^ (-s.re - 1) ≤ (N : ℝ) ^ (-s.re - 1) :=
                    Real.rpow_le_rpow_of_nonpos hN_pos ht.1 (by linarith)
                _ ≤ (N : ℝ) ^ (-(7 / 4 : ℝ)) :=
                    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
            rw [norm_mul, norm_neg]
            exact mul_le_mul hs_norm ht_pow (norm_nonneg _) (by positivity)
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound_d
            (convex_Icc (N : ℝ) ((N : ℝ) + 1)) (Set.right_mem_Icc.mpr (by linarith))
            (Set.left_mem_Icc.mpr (by linarith))
          have hG_eq : ‖G s‖ = ‖f (N : ℝ) - f ((N : ℝ) + 1)‖ := by
            dsimp only [G, f]; push_cast; rfl
          have hdist : ‖(N : ℝ) - ((N : ℝ) + 1)‖ = 1 := by
            rw [show (N : ℝ) - ((N : ℝ) + 1) = -1 by ring, norm_neg, norm_one]
          rw [← hG_eq, hdist, mul_one] at hmvt
          have h1im_sq : 1 + |s.im| =
              (1 + |s.im|) ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add (by linarith)]; norm_num
          have h1im_le : (1 + |s.im|) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
            calc (1 + |s.im|) ^ (1 / 2 : ℝ)
                ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
              _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
                  Real.mul_rpow zero_le_two hN_pos.le
              _ ≤ (2 : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
                    (Real.rpow_nonneg hN_pos.le _)
              _ = 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          have hN_comb : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(7 / 4 : ℝ)) =
              (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
            rw [← Real.rpow_add hN_pos]; norm_num
          calc ‖G s‖ ≤ 2 * (1 + |s.im|) * (N : ℝ) ^ (-(7 / 4 : ℝ)) := hmvt
            _ = 2 * (1 + |s.im|) ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (1 / 2 : ℝ) *
                  (N : ℝ) ^ (-(7 / 4 : ℝ)) := by (conv_lhs => rw [h1im_sq]); ring
            _ ≤ 2 * (1 + |s.im|) ^ (1 / 2 : ℝ) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) *
                  (N : ℝ) ^ (-(7 / 4 : ℝ)) := by
                gcongr
            _ = 4 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(7 / 4 : ℝ))) *
                  (1 + |s.im|) ^ (1 / 2 : ℝ) := by ring
            _ = M * (1 + |s.im|) ^ (1 / 2 : ℝ) := by rw [hN_comb]
    · intro s _
      rw [zetaPow_zero, one_mul, LSeries]
      rw [tsum_eq_sum (s := ({N, N + 1} : Finset ℕ))]
      · rw [Finset.sum_pair (by omega : N ≠ N + 1),
          LSeries.term_of_ne_zero (by omega : N ≠ 0),
          LSeries.term_of_ne_zero (Nat.succ_ne_zero N)]
        have haN : a N = 1 := by simp [a]
        have haN1 : a (N + 1) = -1 := by simp [a]
        rw [haN, haN1, one_div, neg_div, one_div, ← Complex.cpow_neg, ← Complex.cpow_neg]
        dsimp only [G]; ring
      · intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        have han : a n = 0 := by simp [a, hn.1, hn.2]
        simp [LSeries.term, han]
  have hspec := h a G 0 M (by simp) ha_le hP (N : ℝ) hN3_r
  rw [Nat.floor_natCast, Finset.range_one, Finset.sum_singleton, selbergDelangeMu_zero,
    Complex.Gamma_zero, div_zero, zero_mul, mul_zero, sub_zero] at hspec
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, a n = 1 := by
    rw [Finset.sum_eq_single N]
    · simp [a]
    · intro n hn hne
      have hle : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hne1 : n ≠ N + 1 := by omega
      simp [a, hne, hne1]
    · intro hmem; exact (hmem (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim
  rw [hsum_eq, norm_one, Complex.zero_re] at hspec
  have hL_gt1 : 1 < Real.log (N : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hN3_r)
  have hL_pow : (Real.log (N : ℝ)) ^ ((0 : ℝ) - 1 - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL_gt1.le (by norm_num)
  have hN_mul : (N : ℝ) ^ (-(5 / 4 : ℝ)) * (N : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]; norm_num
  have hrhs_le : C * M * (N : ℝ) * (Real.log (N : ℝ)) ^ ((0 : ℝ) - 1 - 1) ≤
      4 * C * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc C * M * (N : ℝ) * (Real.log (N : ℝ)) ^ ((0 : ℝ) - 1 - 1)
        ≤ C * M * (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hL_pow (by positivity)
      _ = 4 * C * ((N : ℝ) ^ (-(5 / 4 : ℝ)) * (N : ℝ)) := by dsimp only [M]; ring
      _ = 4 * C * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hN_mul]
  have h4C_lt : 4 * C < (N : ℝ) ^ (1 / 4 : ℝ) := by
    by_contra hle; push Not at hle
    have h4 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (4 * C) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hle 4
    rw [← Real.rpow_mul_natCast hN_pos.le, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num,
      Real.rpow_one] at h4
    have hlt4 : (4 * C) ^ (4 : ℕ) < (4 * C + 1) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    linarith
  have hprod_lt : 4 * C * (N : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := by
    have h1 := mul_lt_mul_of_pos_right h4C_lt (Real.rpow_pos_of_pos hN_pos (-(1 / 4 : ℝ)))
    rwa [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero] at h1
  exact (hspec.trans hrhs_le).not_gt hprod_lt

/-! ### Lemma `lem:propertyP`: The Coprime Series $F_q(s) = \zeta(s)^z G_q(s)$ -/

/-- Coprime divisor coefficients $a_b = d_z(b)\mathbf{1}_{(b, q) = 1}$. -/
noncomputable def coprimeDivisorCoeff (z : ℝ) (q : ℕ) (b : ℕ) : ℂ :=
  if Nat.Coprime b q then generalizedDivisor (z : ℂ) b else 0

/-- Definitional equality for `coprimeDivisorCoeff`. -/
theorem coprimeDivisorCoeff_def (z : ℝ) (q b : ℕ) :
    coprimeDivisorCoeff z q b =
      if Nat.Coprime b q then generalizedDivisor (z : ℂ) b else 0 := by rfl

/-- Local Euler-factor correction $G_q(s) = \prod_{p \mid q} (1 - p^{-s})^z$. -/
noncomputable def coprimeEulerCorrection (z : ℝ) (q : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, Complex.exp ((z : ℂ) * Complex.log (1 - (p : ℂ) ^ (-s)))

/-- Definitional equality for `coprimeEulerCorrection`. -/
theorem coprimeEulerCorrection_def (z : ℝ) (q : ℕ) (s : ℂ) :
    coprimeEulerCorrection z q s =
      ∏ p ∈ q.primeFactors, Complex.exp ((z : ℂ) * Complex.log (1 - (p : ℂ) ^ (-s))) := by rfl

/-- Value of $G_q(s)$ at $s = 1$: $G_q(1) = \prod_{p \mid q} (1 - 1/p)^z$. -/
theorem coprimeEulerCorrection_one (z : ℝ) (q : ℕ) :
    coprimeEulerCorrection z q 1 =
      ∏ p ∈ q.primeFactors, (((1 - 1 / (p : ℝ)) ^ z : ℝ) : ℂ) := by
  rw [coprimeEulerCorrection_def]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hbase_pos : 0 < 1 - 1 / (p : ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
  rw [Complex.cpow_neg_one, ← one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_log hbase_pos.le,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hbase_pos, mul_comm]

private lemma two_rpow_neg_three_fourths_le' : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
  have h4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) ≤ (2 / 3 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_mul_natCast zero_le_two,
      show -(3 / 4 : ℝ) * (4 : ℕ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
    norm_num
  by_contra hgt; push Not at hgt
  linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)]

private lemma three_fourths_le_re_of_mem_selbergDelangeRegion {s : ℂ}
    (hs : s ∈ selbergDelangeRegion (1 / 4)) : (3 / 4 : ℝ) ≤ s.re := by
  rw [mem_selbergDelangeRegion] at hs
  have hden : 1 ≤ 1 + max 0 (Real.log |s.im|) := by linarith [le_max_left 0 (Real.log |s.im|)]
  have hdiv : (1 / 4 : ℝ) / (1 + max 0 (Real.log |s.im|)) ≤ 1 / 4 :=
    div_le_self (by norm_num) hden
  linarith

private lemma prime_neg_cpow_norm_le {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ 2 / 3 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  calc (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (by linarith)
    _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ ≤ 2 / 3 := two_rpow_neg_three_fourths_le'

private lemma one_sub_prime_cpow_mem_slitPlane {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 3 / 4 ≤ s.re) : 1 - (p : ℂ) ^ (-s) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have hnorm : ‖(p : ℂ) ^ (-s)‖ ≤ 2 / 3 := prime_neg_cpow_norm_le hp hs
  have hre : ((p : ℂ) ^ (-s)).re ≤ 2 / 3 := (Complex.re_le_norm _).trans hnorm
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma norm_exp_mul_log_one_sub_prime_le {z : ℝ} (hz : |z| ≤ 1) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖Complex.exp ((z : ℂ) * Complex.log (1 - (p : ℂ) ^ (-s)))‖ ≤ 3 := by
  have hnorm_p : ‖(p : ℂ) ^ (-s)‖ ≤ 2 / 3 := prime_neg_cpow_norm_le hp hs
  have hlo : (1 / 3 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
    rw [norm_one] at h1
    linarith
  have hhi : ‖1 - (p : ℂ) ^ (-s)‖ ≤ 5 / 3 := by
    calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + 2 / 3 := by rw [norm_one]; linarith
      _ = 5 / 3 := by norm_num
  have hpos : 0 < ‖1 - (p : ℂ) ^ (-s)‖ := by linarith
  have hre : ((z : ℂ) * Complex.log (1 - (p : ℂ) ^ (-s))).re =
      z * Real.log ‖1 - (p : ℂ) ^ (-s)‖ := by
    simp [Complex.mul_re, Complex.log_re]
  rw [Complex.norm_exp, hre, show z * Real.log ‖1 - (p : ℂ) ^ (-s)‖ =
      Real.log ‖1 - (p : ℂ) ^ (-s)‖ * z by ring, ← Real.rpow_def_of_pos hpos]
  by_cases hz0 : 0 ≤ z
  · calc ‖1 - (p : ℂ) ^ (-s)‖ ^ z ≤ (5 / 3 : ℝ) ^ z := Real.rpow_le_rpow hpos.le hhi hz0
      _ ≤ (5 / 3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (abs_le.mp hz).2
      _ ≤ 3 := by norm_num
  · push Not at hz0
    calc ‖1 - (p : ℂ) ^ (-s)‖ ^ z ≤ (1 / 3 : ℝ) ^ z :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hlo hz0.le
      _ ≤ (1 / 3 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (abs_le.mp hz).1
      _ = 3 := by norm_num

private lemma differentiableOn_finset_prod' {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    {U : Set ℂ} (hf : ∀ i ∈ S, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun w ↦ ∏ i ∈ S, f i w) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma LSeries_eulerLogCoeff_one_add_sum_log_eq_logRiemannZeta {q : ℕ} (hq : 1 ≤ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (1 : DirichletCharacter ℂ q).eulerLogCoeff s =
      Complex.logRiemannZeta s + ∑ p ∈ q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s)) := by
  have : NeZero q := ⟨by omega⟩
  have hsum_ζ : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - (p : ℂ) ^ (-s))) :=
    (Complex.hasSum_primes_neg_log_logRiemannZeta hs).summable
  have hsum_q : Summable (fun p : Nat.Primes ↦
      -Complex.log (1 - (1 : DirichletCharacter ℂ q) p * (p : ℂ) ^ (-s))) := by
    have hinj : Function.Injective (fun p : Nat.Primes ↦ (p : ℕ)) := fun _ _ h ↦ Subtype.ext h
    have h1 := (summable_dirichletSummand (1 : DirichletCharacter ℂ q) hs).of_norm.clog_one_sub
      |>.neg.comp_injective hinj
    simpa [Function.comp_def, dirichletSummandHom] using h1
  have hζ_eq : Complex.logRiemannZeta s = ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s)) :=
    Complex.logRiemannZeta_eq_tsum_primes hs
  have hq_eq : LSeries (1 : DirichletCharacter ℂ q).eulerLogCoeff s =
      ∑' p : Nat.Primes, -Complex.log (1 - (1 : DirichletCharacter ℂ q) p * (p : ℂ) ^ (-s)) := by
    rw [funext (1 : DirichletCharacter ℂ q).eulerLogCoeff_apply,
      ← DirichletCharacter.eulerProduct_log_eq_LSeries (1 : DirichletCharacter ℂ q) hs]
  rw [hq_eq, hζ_eq]
  have hdiff : (∑' p : Nat.Primes,
        -Complex.log (1 - (1 : DirichletCharacter ℂ q) p * (p : ℂ) ^ (-s))) -
      (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s))) =
      ∑ p ∈ q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s)) := by
    rw [← hsum_q.tsum_sub hsum_ζ]
    let toPrime : {p : ℕ // p ∈ q.primeFactors} → Nat.Primes :=
      fun p ↦ ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩
    let S : Finset Nat.Primes := q.primeFactors.attach.image toPrime
    rw [tsum_eq_sum (s := S)]
    · dsimp only [S]
      rw [Finset.sum_image (g := toPrime) (by
        intro a _ b _ hab
        exact Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) hab))]
      rw [← Finset.sum_attach q.primeFactors (fun p ↦ Complex.log (1 - (p : ℂ) ^ (-s)))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hnu : ¬IsUnit ((p.1 : ℕ) : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have hpp := Nat.prime_of_mem_primeFactors p.2
        have hpd := Nat.dvd_of_mem_primeFactors p.2
        exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpd)
      simp [toPrime, MulChar.map_nonunit _ hnu]
    · intro p hp
      have hndvd : ¬(p.1 ∣ q) := fun hdvd ↦ hp <| Finset.mem_image.mpr
        ⟨⟨p.1, Nat.mem_primeFactors.mpr ⟨p.2, hdvd, by omega⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hu : IsUnit ((p.1 : ℕ) : ZMod q) :=
        (ZMod.isUnit_iff_coprime p.1 q).mpr (p.2.coprime_iff_not_dvd.mpr hndvd)
      simp [MulChar.one_apply hu]
  linear_combination hdiff

/-- Lemma `lem:propertyP`: for real $|z| \le 1$ and $q \ge 1$, the coprime Dirichlet series
$F_q(s) = \sum_{(b,q)=1} d_z(b) b^{-s}$ satisfies Property $\mathcal{P}(z; 1/4, 1, 3^{\omega(q)})$
with holomorphic factor $G_q(s) = \prod_{p \mid q} (1 - p^{-s})^z$. -/
theorem lem_propertyP {z : ℝ} (hz : |z| ≤ 1) (q : ℕ) (hq : 1 ≤ q) :
    PropertyP (coprimeDivisorCoeff z q) (coprimeEulerCorrection z q) (z : ℂ) (1 / 4) 1
      ((3 : ℝ) ^ q.primeFactors.card) where
  toHasPropertyP :=
    { hc₀ := by norm_num
      hδ₀ := zero_lt_one
      hδ₁ := le_rfl
      hM := by positivity
      hdiff := by
        refine differentiableOn_finset_prod' q.primeFactors _ fun p hp s hs ↦ ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hre : 3 / 4 ≤ s.re := three_fourths_le_re_of_mem_selbergDelangeRegion hs
        have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (p : ℂ) ^ (-w)) s :=
          (differentiableAt_const 1).sub
            (differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hpp.ne_zero)))
        have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 - (p : ℂ) ^ (-w))) s :=
          DifferentiableAt.comp (f := fun w : ℂ ↦ 1 - (p : ℂ) ^ (-w)) (g := Complex.log) s
            (Complex.differentiableAt_log (one_sub_prime_cpow_mem_slitPlane hpp hre)) hpow
        exact ((hlog.const_mul (z : ℂ)).cexp).differentiableWithinAt
      hbound := fun s hs ↦ by
        have hre : 3 / 4 ≤ s.re := three_fourths_le_re_of_mem_selbergDelangeRegion hs
        rw [sub_self, Real.rpow_zero, mul_one, coprimeEulerCorrection_def, norm_prod]
        calc ∏ p ∈ q.primeFactors, ‖Complex.exp ((z : ℂ) * Complex.log (1 - (p : ℂ) ^ (-s)))‖
            ≤ ∏ _p ∈ q.primeFactors, (3 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
                norm_exp_mul_log_one_sub_prime_le hz (Nat.prime_of_mem_primeFactors hp) hre
          _ = (3 : ℝ) ^ q.primeFactors.card := Finset.prod_const _
      hmul := fun s hs ↦ by
        have hcoeff : coprimeDivisorCoeff z q =
            fun n ↦ generalizedDivisor (z : ℂ) n * (1 : DirichletCharacter ℂ q) n := by
          funext n
          rw [coprimeDivisorCoeff_def]
          by_cases hcop : Nat.Coprime n q
          · rw [ite_eq_left hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop),
              mul_one]
          · rw [ite_eq_right hcop,
              MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp hcop), mul_zero]
        rw [hcoeff, LSeries_generalizedDivisor_mul_char hz (1 : DirichletCharacter ℂ q) hs,
          LSeries_eulerLogCoeff_one_add_sum_log_eq_logRiemannZeta hq hs, mul_add,
          Complex.exp_add, ← zetaPow_eq_exp_mul_logRiemannZeta (z : ℂ) hs,
          coprimeEulerCorrection_def, Finset.mul_sum, Complex.exp_sum] }
  hM_pos := by positivity
  hsummable := fun s hs ↦ LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ by
    rw [coprimeDivisorCoeff_def]
    split_ifs
    · exact norm_generalizedDivisor_le_one hz n
    · simp) hs

/-! ### Coefficients $\theta_j(z, q)$ (`eq:theta-def`), $\lambda_j(z, q)$ (`eq:lambda-def`), and
`prop:beta0`(i) -/

/-- Logarithmic local moment $m_i(q) = (-1)^i \Sigma_q^{(i)}(1)$ (`lem:Sigma`(iv)). -/
noncomputable def localLogMoment (z : ℝ) (q i : ℕ) : ℂ :=
  (-1 : ℂ) ^ i * iteratedDeriv i (localModulusSeries z q) 1

/-- Definitional equality for `localLogMoment`. -/
theorem localLogMoment_def (z : ℝ) (q i : ℕ) :
    localLogMoment z q i = (-1 : ℂ) ^ i * iteratedDeriv i (localModulusSeries z q) 1 := by rfl

/-- Sign cancellation $(-1)^i m_i(q) = \Sigma_q^{(i)}(1)$. -/
theorem neg_one_pow_mul_localLogMoment (z : ℝ) (q i : ℕ) :
    (-1 : ℂ) ^ i * localLogMoment z q i = iteratedDeriv i (localModulusSeries z q) 1 := by
  rw [localLogMoment_def, ← mul_assoc, ← mul_pow]; simp

/-- Series identity for `localLogMoment`:
$m_i(q) = \sum_{\mathrm{rad}(a) \mid q} d_z(a) c_q(a) (\log a)^i / a$. -/
theorem localLogMoment_eq_tsum {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    localLogMoment z q i =
      ∑' a : {a : ℕ // 1 ≤ a ∧ rad a ∣ q},
        generalizedDivisor (z : ℂ) a.1 * (ZMod.intRamanujanSum q (a.1 : ℤ) : ℂ) *
          ((Real.log (a.1 : ℝ) : ℂ) ^ i) / (a.1 : ℂ) := by
  rw [localLogMoment_def, iteratedDeriv_localModulusSeries_one hz hq i, ← mul_assoc, ← mul_pow]
  simp

/-- Major-arc $\beta = 0$ expansion coefficient $\theta_j(z, q)$ (`eq:theta-def`). -/
noncomputable def majorArcTheta (z : ℝ) (q j : ℕ) : ℂ :=
  ((q.totient : ℂ)⁻¹) *
    ∑ j' ∈ Finset.range (j + 1),
      selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
        ((realChoose (z - 1 - (j' : ℝ)) (j - j') : ℝ) : ℂ) *
        ((-1 : ℂ) ^ (j - j') * localLogMoment z q (j - j'))

/-- Definitional equality for `majorArcTheta`. -/
theorem majorArcTheta_def (z : ℝ) (q j : ℕ) :
    majorArcTheta z q j =
      ((q.totient : ℂ)⁻¹) *
        ∑ j' ∈ Finset.range (j + 1),
          selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
            ((realChoose (z - 1 - (j' : ℝ)) (j - j') : ℝ) : ℂ) *
            ((-1 : ℂ) ^ (j - j') * localLogMoment z q (j - j')) := by rfl

/-- Derivative form of `majorArcTheta`: the factor $(-1)^i m_i(q)$ simplifies to
$\Sigma_q^{(i)}(1)$. -/
theorem majorArcTheta_eq_sum_iteratedDeriv (z : ℝ) (q j : ℕ) :
    majorArcTheta z q j =
      ((q.totient : ℂ)⁻¹) *
        ∑ j' ∈ Finset.range (j + 1),
          selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
            ((realChoose (z - 1 - (j' : ℝ)) (j - j') : ℝ) : ℂ) *
            iteratedDeriv (j - j') (localModulusSeries z q) 1 := by
  rw [majorArcTheta_def]
  congr 1
  exact Finset.sum_congr rfl fun j' _ ↦ by rw [neg_one_pow_mul_localLogMoment]

/-- Major-arc oscillatory-integral coefficient $\lambda_j(z, q)$ (`eq:lambda-def`):
$\lambda_0 = \theta_0$ and $\lambda_{k+1} = \theta_{k+1} + (z - (k+1))\theta_k$. -/
noncomputable def majorArcCoeff (z : ℝ) (q : ℕ) : ℕ → ℂ
  | 0 => majorArcTheta z q 0
  | k + 1 => majorArcTheta z q (k + 1) + ((z : ℂ) - ((k + 1 : ℕ) : ℂ)) * majorArcTheta z q k

/-- Value of `majorArcCoeff` at $j = 0$. -/
@[simp]
theorem majorArcCoeff_zero_eq (z : ℝ) (q : ℕ) :
    majorArcCoeff z q 0 = majorArcTheta z q 0 := by rfl

/-- Recurrence equation for `majorArcCoeff` at $j = k + 1$. -/
@[simp]
theorem majorArcCoeff_succ (z : ℝ) (q k : ℕ) :
    majorArcCoeff z q (k + 1) =
      majorArcTheta z q (k + 1) + ((z : ℂ) - ((k + 1 : ℕ) : ℂ)) * majorArcTheta z q k := by rfl

/-- Leading evaluation $\theta_0(z, q) = g_z(q) / \Gamma(z)$ (`prop:beta0`(i)). -/
theorem majorArcTheta_zero {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    majorArcTheta z q 0 = (localFactor z q : ℂ) / Complex.Gamma (z : ℂ) := by
  rw [majorArcTheta_eq_sum_iteratedDeriv, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
    iteratedDeriv_zero, selbergDelangeMu_zero, coprimeEulerCorrection_one, realChoose_def,
    Finset.range_zero, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one, div_one,
    Complex.ofReal_one, mul_one]
  have hsum := (hasSum_localModulusSeries hz hq (s := 1) (by norm_num)).2
  have hlf : (localFactor z q : ℂ) =
      (∏ p ∈ q.primeFactors, (((1 - 1 / (p : ℝ)) ^ z : ℝ) : ℂ)) * ((q.totient : ℂ)⁻¹) *
        localModulusSeries z q 1 := by
    rw [localFactor_def, ite_eq_right (by omega), Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_tsum]
    congr 1
    rw [← hsum.tsum_eq]
    refine tsum_congr fun a ↦ ?_
    rw [generalizedDivisor_ofReal, Complex.cpow_neg_one, ← div_eq_mul_inv]
    push_cast; rfl
  rw [hlf]
  ring

/-- Leading evaluation $\lambda_0(z, q) = g_z(q) / \Gamma(z)$ (`eq:lambda-props`). -/
theorem majorArcCoeff_zero {z : ℝ} (hz : |z| ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    majorArcCoeff z q 0 = (localFactor z q : ℂ) / Complex.Gamma (z : ℂ) :=
  majorArcTheta_zero hz hq

/-- Totient ratio bound $q / \varphi(q) \le 2^{\omega(q)}$ for $q \ge 1$. -/
theorem div_totient_le_two_pow_omega {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (q.totient : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card := by
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hq := Nat.totient_eq_mul_prod_factors q
    have hcast := congrArg (Rat.cast (K := ℝ)) hq
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using hcast
  have hprod_ge : ((2 : ℝ) ^ q.primeFactors.card)⁻¹ ≤
      ∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    rw [← inv_pow, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hinv : ((p : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp2
    linarith
  have hprod_pos : 0 < ∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) :=
    lt_of_lt_of_le (by positivity) hprod_ge
  rw [htot, div_mul_eq_div_div, div_self hq_pos.ne', one_div]
  exact (inv_le_comm₀ hprod_pos (by positivity)).mpr hprod_ge

/-- Inverse totient bound $\varphi(q)^{-1} \le 2^{\omega(q)} / q$ for $q \ge 1$. -/
theorem inv_totient_le_two_pow_omega_div {q : ℕ} (hq : 1 ≤ q) :
    ((q.totient : ℝ))⁻¹ ≤ (2 : ℝ) ^ q.primeFactors.card / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [le_div_iff₀ hq_pos, inv_mul_eq_div]
  exact div_totient_le_two_pow_omega hq

/-- Size bound $\theta_j(z, q) \ll_{z, j, \varepsilon} q^{-1 + \varepsilon}$ (`prop:beta0`(i)). -/
theorem exists_norm_majorArcTheta_le {z : ℝ} (hz1 : |z| < 1) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → ‖majorArcTheta z q j‖ ≤ C * (q : ℝ) ^ (-1 + ε) := by
  have hz : |z| ≤ 1 := hz1.le
  let ρ : ℝ := min (ε / 2) (1 / 4)
  have hρ0 : 0 < ρ := lt_min (half_pos hε) (by norm_num)
  have hρ1 : ρ ≤ 1 / 4 := min_le_right _ _
  have hρ_le : ρ ≤ ε / 2 := min_le_left _ _
  choose Cμ hCμ_pos hCμ_bd using fun j' : ℕ ↦
    exists_norm_selbergDelangeMu_le (c₀ := 1 / 4) (δ := 1) (by norm_num) zero_lt_one le_rfl j'
  obtain ⟨K, hK_pos, hK_bd⟩ := exists_pow_omega_le (C := 24) (by norm_num) (half_pos hε)
  let B : ℝ := ∑ j' ∈ Finset.range (j + 1),
    Cμ j' * |realChoose (z - 1 - (j' : ℝ)) (j - j')| *
      (((j - j').factorial : ℝ) * ρ ^ (-((j - j' : ℕ) : ℤ)))
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j' _ ↦ by
    have h1 := (hCμ_pos j').le
    have h2 : 0 ≤ ρ ^ (-((j - j' : ℕ) : ℤ)) := zpow_nonneg hρ0.le _
    positivity
  refine ⟨max (B * K) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun q hq ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hP := lem_propertyP hz q hq
  have hw : ‖(z : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hz
  rw [majorArcTheta_eq_sum_iteratedDeriv, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_le :
      ‖∑ j' ∈ Finset.range (j + 1),
        selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
          ((realChoose (z - 1 - (j' : ℝ)) (j - j') : ℝ) : ℂ) *
          iteratedDeriv (j - j') (localModulusSeries z q) 1‖ ≤
        B * ((12 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ ρ) := by
    calc _ ≤ ∑ j' ∈ Finset.range (j + 1),
          ‖selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
            ((realChoose (z - 1 - (j' : ℝ)) (j - j') : ℝ) : ℂ) *
            iteratedDeriv (j - j') (localModulusSeries z q) 1‖ := norm_sum_le _ _
      _ ≤ ∑ j' ∈ Finset.range (j + 1),
          (Cμ j' * |realChoose (z - 1 - (j' : ℝ)) (j - j')| *
            (((j - j').factorial : ℝ) * ρ ^ (-((j - j' : ℕ) : ℤ)))) *
            ((12 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ ρ) := by
          refine Finset.sum_le_sum fun j' _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hμ := hCμ_bd j' _ _ _ _ hw hP.toHasPropertyP
          have hSig := norm_iteratedDeriv_localModulusSeries_one_le hz hq (j - j') hρ0 hρ1
          have hpow12 : (3 : ℝ) ^ q.primeFactors.card * (4 : ℝ) ^ q.primeFactors.card =
              (12 : ℝ) ^ q.primeFactors.card := by rw [← mul_pow]; norm_num
          have hprod := mul_le_mul
            (mul_le_mul_of_nonneg_right hμ (abs_nonneg (realChoose (z - 1 - (j' : ℝ)) (j - j'))))
            hSig (norm_nonneg _)
            (mul_nonneg (mul_nonneg (hCμ_pos j').le (by positivity))
              (abs_nonneg (realChoose (z - 1 - (j' : ℝ)) (j - j'))))
          calc _ ≤ _ := hprod
            _ = (Cμ j' * |realChoose (z - 1 - (j' : ℝ)) (j - j')| *
                  (((j - j').factorial : ℝ) * ρ ^ (-((j - j' : ℕ) : ℤ)))) *
                  (((3 : ℝ) ^ q.primeFactors.card * (4 : ℝ) ^ q.primeFactors.card) *
                    (q : ℝ) ^ ρ) := by ring
            _ = _ := by rw [hpow12]
      _ = B * ((12 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ ρ) := by rw [← Finset.sum_mul]
  have h24 : (2 : ℝ) ^ q.primeFactors.card * (12 : ℝ) ^ q.primeFactors.card =
      (24 : ℝ) ^ q.primeFactors.card := by rw [← mul_pow]; norm_num
  have hqpow : (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ ρ ≤ (q : ℝ) ^ ε := by
    rw [← Real.rpow_add hq_pos]
    exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
  calc ((q.totient : ℝ))⁻¹ * ‖∑ j' ∈ Finset.range (j + 1),
          selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
            ((realChoose (z - 1 - (j' : ℝ)) (j - j') : ℝ) : ℂ) *
            iteratedDeriv (j - j') (localModulusSeries z q) 1‖
      ≤ ((2 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
          (B * ((12 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ ρ)) :=
        mul_le_mul (inv_totient_le_two_pow_omega_div hq) hsum_le (norm_nonneg _) (by positivity)
    _ = B * (((2 : ℝ) ^ q.primeFactors.card * (12 : ℝ) ^ q.primeFactors.card) *
          (q : ℝ) ^ ρ) / (q : ℝ) := by ring
    _ = B * ((24 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ ρ) / (q : ℝ) := by rw [h24]
    _ ≤ B * ((K * (q : ℝ) ^ (ε / 2)) * (q : ℝ) ^ ρ) / (q : ℝ) := by
        gcongr; exact hK_bd q hq
    _ = (B * K) * ((q : ℝ) ^ (ε / 2) * (q : ℝ) ^ ρ) / (q : ℝ) := by ring
    _ ≤ (B * K) * (q : ℝ) ^ ε / (q : ℝ) := by gcongr
    _ = (B * K) * (q : ℝ) ^ (-1 + ε) := by
        rw [Real.rpow_add hq_pos, Real.rpow_neg_one]; ring
    _ ≤ max (B * K) 1 * (q : ℝ) ^ (-1 + ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq_pos.le _)

/-- Size bound $\lambda_j(z, q) \ll_{z, j, \varepsilon} q^{-1 + \varepsilon}$
(`eq:lambda-props`). -/
theorem exists_norm_majorArcCoeff_le {z : ℝ} (hz1 : |z| < 1) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → ‖majorArcCoeff z q j‖ ≤ C * (q : ℝ) ^ (-1 + ε) := by
  cases j with
  | zero => exact exists_norm_majorArcTheta_le hz1 0 hε
  | succ k =>
    obtain ⟨C₁, hC₁, h1⟩ := exists_norm_majorArcTheta_le hz1 (k + 1) hε
    obtain ⟨C₂, hC₂, h2⟩ := exists_norm_majorArcTheta_le hz1 k hε
    refine ⟨C₁ + ‖(z : ℂ) - ((k + 1 : ℕ) : ℂ)‖ * C₂, by positivity, fun q hq ↦ ?_⟩
    rw [majorArcCoeff]
    calc ‖majorArcTheta z q (k + 1) + ((z : ℂ) - ((k + 1 : ℕ) : ℂ)) * majorArcTheta z q k‖
        ≤ ‖majorArcTheta z q (k + 1)‖ +
            ‖((z : ℂ) - ((k + 1 : ℕ) : ℂ)) * majorArcTheta z q k‖ := norm_add_le _ _
      _ = ‖majorArcTheta z q (k + 1)‖ +
            ‖(z : ℂ) - ((k + 1 : ℕ) : ℂ)‖ * ‖majorArcTheta z q k‖ := by rw [norm_mul]
      _ ≤ C₁ * (q : ℝ) ^ (-1 + ε) +
            ‖(z : ℂ) - ((k + 1 : ℕ) : ℂ)‖ * (C₂ * (q : ℝ) ^ (-1 + ε)) :=
          add_le_add (h1 q hq) (mul_le_mul_of_nonneg_left (h2 q hq) (norm_nonneg _))
      _ = (C₁ + ‖(z : ℂ) - ((k + 1 : ℕ) : ℂ)‖ * C₂) * (q : ℝ) ^ (-1 + ε) := by ring

end Papers.arxiv_2608_07198
