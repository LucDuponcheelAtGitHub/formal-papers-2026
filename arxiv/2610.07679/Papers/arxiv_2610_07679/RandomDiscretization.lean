module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Dai and Andriy Prymak,
   "Sampling discretization of the uniform norm for hyperbolic-cross trigonometric polynomials",
   arXiv:2610.07679v1 (Uniform_discretization_version2.tex), https://arxiv.org/abs/2610.07679v1.
   Original paper copyright (c) 2026 Feng Dai and Andriy Prymak, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07679.AbstractRandomNorming
public import Papers.arxiv_2610_07679.DeterministicNorming
public import Papers.arxiv_2610_07679.MacroPartitions
public import Papers.arxiv_2610_07679.TransferPrinciple

/-!
# Random Sampling Discretization of the Uniform Norm for Hyperbolic-Cross Polynomials

Formalizes the remaining random discretization results of `Uniform_discretization_version2.tex`
(`arXiv:2610.07679`):

1. **Preliminary $N^{2+\varepsilon}$ random-sampling bound (`\label{cor:N2}`)**:
   `minRandomSampleSize_le_poly_two_add_eps` combines the deterministic norming construction
   (`deterministic_norming_hc` at parameter $\varepsilon / 2$) with the transfer principle
   (`minRandomSampleSize_le_of_deterministic`), the hyperbolic-cross cardinality bound
   (`card_hyperbolicCross_le`), and `log_pow_le_const_mul_rpow` to yield
   $m_*(N, d, B_{\varepsilon, d}, \eta) \le
   C(d, \varepsilon) N^{2 + \varepsilon} (1 + \log(1/\eta))$.
2. **Hyperbolic-cross superlevel measure bound (`\label{5-3}`)**:
   `haarTorus_superlevelSet_hc_ge` combines `haarTorus_superlevelSet_ge` with
   `deterministic_norming_hc`.
3. **Optimal $N^{1+\varepsilon} \log(2/\eta)$ random-sampling theorem (`\label{thm:main}`,
   `\label{eq:m-random-intro}`, `\label{eq:random-norming-intro}`, Section 8.3)**:
   `minRandomSampleSize_hc_le`, `random_norming_hc`, and the general i.i.d. uniform probability
   space version `prob_random_norming_hc`, with $B_{d, \varepsilon} \le \exp(C_d \varepsilon^{-d})$
   and $m \ge C(d, \varepsilon) \log(2/\eta) N^{1+\varepsilon}$.
4. **Non-vacuity checks**: explicit verification on $d = 2, N = 2, \varepsilon = 1/2, \eta = 1/2$.

## Main declarations

- `minRandomSampleSize_le_poly_two_add_eps` (`\label{cor:N2}`).
- `haarTorus_superlevelSet_hc_ge` (`\label{5-3}`).
- `minRandomSampleSize_hc_le`, `random_norming_hc`, `prob_random_norming_hc` (`\label{thm:main}`).
- `random_norming_hc_nonvacuity`, `cor_N2_benchmark`.

## Source correspondence

`Uniform_discretization_version2.tex`:
- Section 1 (`\label{thm:main}`, `\label{eq:m-random-intro}`, `\label{eq:random-norming-intro}`,
  lines 709–723): `minRandomSampleSize_hc_le`, `random_norming_hc`, `prob_random_norming_hc`.
- Section 5 (`\label{cor:N2}`, lines 1165–1190; Remark `\label{5-3}`, lines 1246–1258):
  `minRandomSampleSize_le_poly_two_add_eps`, `haarTorus_superlevelSet_hc_ge`.
- Section 8.3 (`\label{sec:proof}`, `\label{eq:ell0-choice}`, `\label{eq:rbound}`, `\label{8-4}`,
  `\label{eq:Vnorming}`, `\label{eq:base-random-norming}`, `\label{eq:rbound-final}`,
  `\label{eq:exponent}`, `\label{eq:m0-bound}`, lines 2547–2739):
  `minRandomSampleSize_hc_le_large_N`, `minRandomSampleSize_hc_le`.
-/

namespace Papers.arxiv_2610_07679

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Papers.arxiv_2610_07679

/-! ### 1. Preliminary Bounds (`\label{cor:N2}` and Remark `\label{5-3}`) -/

section PreliminaryBounds

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

private lemma one_add_log_inv_le_two_log_two_div {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    1 + Real.log (1 / η) ≤ 2 * Real.log (2 / η) := by
  have hlog_eq : Real.log (2 / η) = Real.log 2 + Real.log (1 / η) := by
    rw [show (2 : ℝ) / η = 2 * (1 / η) by ring]
    exact Real.log_mul two_ne_zero (one_div_pos.mpr hη0).ne'
  have hlogη : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη1)
  have h2log2 : 1 ≤ 2 * Real.log 2 := by linarith [half_le_log_two]
  rw [hlog_eq]
  linarith

private lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

/-- Corollary 5.2 (`\label{cor:N2}`): combining Theorem 1.1 (at $\varepsilon / 2$) with the
transfer principle yields $m_*(N, d, B_{\varepsilon, d}, \eta) \le
C(d, \varepsilon) N^{2 + \varepsilon} (1 + \log(1/\eta))$ with
$B_{\varepsilon, d} \le 4 (54 e (1 + 2 \varepsilon^{-1}))^d$. -/
theorem minRandomSampleSize_le_poly_two_add_eps {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ B > (1 : ℝ), ∃ C > (0 : ℝ),
      B ≤ 4 * (54 * Real.exp 1 * (1 + 2 * ε⁻¹)) ^ d ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {η : ℝ}, 0 < η → η < 1 →
        (minRandomSampleSize N d B η : ℝ) ≤
          C * (N : ℝ) ^ (2 + ε) * (1 + Real.log (1 / η)) := by
  have hεh0 : 0 < ε / 2 := by linarith
  have hεh1 : ε / 2 < 1 := by linarith
  set b : ℝ := 54 * Real.exp 1 * (1 + 2 * ε⁻¹)
  have hb_base : 2 ≤ b := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : 1 ≤ 1 + 2 * ε⁻¹ := by linarith [inv_pos.mpr hε0]
    dsimp only [b]
    nlinarith
  set Bdet : ℝ := b ^ (d - 1)
  have hBdet2 : 2 ≤ Bdet :=
    hb_base.trans (le_self_pow₀ (by linarith : (1 : ℝ) ≤ b) (by omega : d - 1 ≠ 0))
  set B : ℝ := 4 * Bdet
  have hB1 : 1 < B := by linarith
  have hB_ub : B ≤ 4 * b ^ d := by
    dsimp only [B, Bdet]
    gcongr
    · linarith
    · omega
  have hb_inv_eq : 1 + (ε / 2)⁻¹ = 1 + 2 * ε⁻¹ := by field_simp [hε0.ne']
  obtain ⟨K₂, hK₂, hlogpow⟩ := log_pow_le_const_mul_rpow (d - 1) hεh0
  set K₁ : ℝ := (1152 * (1 + 2 * ε⁻¹)) ^ (d - 1)
  have hK₁ : 0 < K₁ := by positivity
  set K₃ : ℝ := 2 * (3 * (8 : ℝ) ^ (d - 1) * K₂) * Real.log (5 * Bdet)
  have h5B : 1 < 5 * Bdet := by linarith
  have hK₃ : 0 < K₃ := mul_pos (by positivity) (Real.log_pos h5B)
  set C : ℝ := K₁ * max K₃ 1 + 1
  refine ⟨B, hB1, C, by positivity, hB_ub, fun {N} hN {η} hη0 hη1 ↦ ?_⟩
  set W := hcExplicitNormingSet d N (ε / 2)
  have hW_card : (W.card : ℝ) ≤ K₁ * (N : ℝ) ^ (1 + ε / 2) := by
    simpa only [K₁, hb_inv_eq] using card_hcExplicitNormingSet_le hd hN hεh0 hεh1
  have hW_norm : IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ)) W Bdet := by
    simpa only [b, Bdet, hb_inv_eq] using isNormingSet_hcExplicitNormingSet hd hN hεh0 hεh1
  have hm_nat := minRandomSampleSize_le_of_deterministic (by omega : 1 ≤ N) hBdet2 hη0 hη1 hW_norm
  have hceil_lt : (minRandomSampleSize N d B η : ℝ) <
      (W.card : ℝ) *
        (2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * Bdet) + Real.log (1 / η)) + 1 := by
    have h1 : (minRandomSampleSize N d B η : ℝ) ≤
        ((Nat.ceil ((W.card : ℝ) *
          (2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * Bdet) +
            Real.log (1 / η))) : ℕ) : ℝ) := by
      exact_mod_cast hm_nat
    have hlog5B_nn : 0 ≤ Real.log (5 * Bdet) := (Real.log_pos h5B).le
    have hlogη_nn : 0 ≤ Real.log (1 / η) := (Real.log_pos (one_lt_one_div hη0 hη1)).le
    have harg_nn : 0 ≤ (W.card : ℝ) *
        (2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * Bdet) + Real.log (1 / η)) := by
      positivity
    exact h1.trans_lt (Nat.ceil_lt_add_one harg_nn)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNr1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 + ε / 2) := Real.one_le_rpow hN1 (by positivity)
  have hNr2 : (1 : ℝ) ≤ (N : ℝ) ^ (2 + ε) := Real.one_le_rpow hN1 (by positivity)
  have hNmul : (N : ℝ) ^ (1 + ε / 2) * (N : ℝ) ^ (1 + ε / 2) = (N : ℝ) ^ (2 + ε) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hhc_card : ((hyperbolicCross N d).card : ℝ) ≤
      3 * (8 : ℝ) ^ (d - 1) * K₂ * (N : ℝ) ^ (1 + ε / 2) := by
    have hhc := card_hyperbolicCross_le (by omega : 1 ≤ d) (by omega : 1 ≤ N)
    have hlp := hlogpow hN
    calc ((hyperbolicCross N d).card : ℝ)
        ≤ 3 * (8 : ℝ) ^ (d - 1) * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ (d - 1) := hhc
      _ ≤ 3 * (8 : ℝ) ^ (d - 1) * (N : ℝ) * (K₂ * (N : ℝ) ^ (ε / 2)) := by gcongr
      _ = 3 * (8 : ℝ) ^ (d - 1) * K₂ * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (ε / 2)) := by
          rw [Real.rpow_one]; ring
      _ = 3 * (8 : ℝ) ^ (d - 1) * K₂ * (N : ℝ) ^ (1 + ε / 2) := by
          rw [← Real.rpow_add hNpos]
  have hlogη_pos : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη1)
  have hinner :
      2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * Bdet) + Real.log (1 / η) ≤
        max K₃ 1 * (1 + Real.log (1 / η)) * (N : ℝ) ^ (1 + ε / 2) := by
    have hterm1 : 2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * Bdet) ≤
        K₃ * (N : ℝ) ^ (1 + ε / 2) := by
      calc 2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * Bdet)
          ≤ 2 * (3 * (8 : ℝ) ^ (d - 1) * K₂ * (N : ℝ) ^ (1 + ε / 2)) * Real.log (5 * Bdet) := by
            gcongr; exact (Real.log_pos h5B).le
        _ = K₃ * (N : ℝ) ^ (1 + ε / 2) := by dsimp only [K₃]; ring
    have hterm2 : Real.log (1 / η) ≤ Real.log (1 / η) * (N : ℝ) ^ (1 + ε / 2) :=
      le_mul_of_one_le_right hlogη_pos.le hNr1
    calc 2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * Bdet) + Real.log (1 / η)
        ≤ K₃ * (N : ℝ) ^ (1 + ε / 2) + Real.log (1 / η) * (N : ℝ) ^ (1 + ε / 2) :=
          add_le_add hterm1 hterm2
      _ = (K₃ + Real.log (1 / η)) * (N : ℝ) ^ (1 + ε / 2) := by ring
      _ ≤ (max K₃ 1 * (1 + Real.log (1 / η))) * (N : ℝ) ^ (1 + ε / 2) := by
          gcongr
          have h1 : K₃ ≤ max K₃ 1 := le_max_left K₃ 1
          have h2 : 1 ≤ max K₃ 1 := le_max_right K₃ 1
          nlinarith [hlogη_pos]
  have hprod :
      (W.card : ℝ) *
          (2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * Bdet) + Real.log (1 / η)) ≤
        K₁ * max K₃ 1 * (N : ℝ) ^ (2 + ε) * (1 + Real.log (1 / η)) := by
    have hinner_nn : 0 ≤ 2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * Bdet) +
        Real.log (1 / η) :=
      add_nonneg (mul_nonneg (by positivity) (Real.log_pos h5B).le) hlogη_pos.le
    calc (W.card : ℝ) *
          (2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * Bdet) + Real.log (1 / η))
        ≤ (K₁ * (N : ℝ) ^ (1 + ε / 2)) *
            (max K₃ 1 * (1 + Real.log (1 / η)) * (N : ℝ) ^ (1 + ε / 2)) :=
          mul_le_mul hW_card hinner hinner_nn (by positivity)
      _ = K₁ * max K₃ 1 * ((N : ℝ) ^ (1 + ε / 2) * (N : ℝ) ^ (1 + ε / 2)) *
            (1 + Real.log (1 / η)) := by ring
      _ = K₁ * max K₃ 1 * (N : ℝ) ^ (2 + ε) * (1 + Real.log (1 / η)) := by rw [hNmul]
  have hone_le : (1 : ℝ) ≤ (N : ℝ) ^ (2 + ε) * (1 + Real.log (1 / η)) :=
    one_le_mul_of_one_le_of_one_le hNr2 (by linarith)
  refine hceil_lt.le.trans ?_
  calc (W.card : ℝ) *
          (2 * ((hyperbolicCross N d).card : ℝ) * Real.log (5 * Bdet) + Real.log (1 / η)) + 1
      ≤ K₁ * max K₃ 1 * (N : ℝ) ^ (2 + ε) * (1 + Real.log (1 / η)) +
          (N : ℝ) ^ (2 + ε) * (1 + Real.log (1 / η)) := add_le_add hprod hone_le
    _ = C * (N : ℝ) ^ (2 + ε) * (1 + Real.log (1 / η)) := by dsimp only [C]; ring

/-- Remark `\label{5-3}`: applying `haarTorus_superlevelSet_ge` (`thm:remez`) to the deterministic
norming set supplied by `deterministic_norming_hc` (`thm-1-1`) yields
$\mu_d(S_f(B_\varepsilon)) \ge (A_\varepsilon N^{1 + \varepsilon})^{-1}$ for every
$f \in \mathcal{T}(N, d)$, where $B_\varepsilon = (C_2(1 + \varepsilon^{-1}))^d$ and
$A_\varepsilon = (C_1(1 + \varepsilon^{-1}))^d$. -/
theorem haarTorus_superlevelSet_hc_ge :
    ∃ C₁ ≥ (1 : ℝ), ∃ C₂ ≥ (1 : ℝ),
      ∀ {d N : ℕ}, 2 ≤ d → 2 ≤ N → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ f ∈ hcTrigPolySpace N d,
          ((C₁ * (1 + ε⁻¹)) ^ d * (N : ℝ) ^ (1 + ε))⁻¹ ≤
            (haarTorus d).real (superlevelSet f ((C₂ * (1 + ε⁻¹)) ^ d)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hdet⟩ := deterministic_norming_hc
  refine ⟨C₁, hC₁, C₂, hC₂, fun {d N} hd hN {ε} hε0 hε1 f hf ↦ ?_⟩
  obtain ⟨hcard, hnorm⟩ := hdet hd hN hε0 hε1
  set W := hcExplicitNormingSet d N ε
  set Bε : ℝ := (C₂ * (1 + ε⁻¹)) ^ d
  set Aε : ℝ := (C₁ * (1 + ε⁻¹)) ^ d
  set Bdet := (C₂ * (1 + ε⁻¹)) ^ (d - 1)
  have hBdet_pos : 0 < Bdet := by positivity
  have hBdet_le : Bdet ≤ Bε := by
    have hbase : 1 ≤ C₂ * (1 + ε⁻¹) := by nlinarith [inv_pos.mpr hε0]
    exact pow_le_pow_right₀ hbase (by omega : d - 1 ≤ d)
  have hW_ne : W.Nonempty := isNormingSet_hcTrigPolySpace_nonempty (by omega : 1 ≤ N) hnorm
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW_ne.card_pos
  have hA_ge : (C₁ * (1 + ε⁻¹)) ^ (d - 1) * (N : ℝ) ^ (1 + ε) ≤ Aε * (N : ℝ) ^ (1 + ε) := by
    have hbase1 : 1 ≤ C₁ * (1 + ε⁻¹) := by nlinarith [inv_pos.mpr hε0]
    gcongr
    exact pow_le_pow_right₀ hbase1 (by omega : d - 1 ≤ d)
  have hinv_le : (Aε * (N : ℝ) ^ (1 + ε))⁻¹ ≤ (W.card : ℝ)⁻¹ :=
    inv_anti₀ hW_pos (hcard.trans hA_ge)
  have hsub : superlevelSet f Bdet ⊆ superlevelSet f Bε := fun x hx ↦ by
    rw [mem_superlevelSet] at hx ⊢
    have hinvB : Bε⁻¹ ≤ Bdet⁻¹ := inv_anti₀ hBdet_pos hBdet_le
    exact (mul_le_mul_of_nonneg_right hinvB (norm_nonneg f)).trans hx
  exact hinv_le.trans ((haarTorus_superlevelSet_ge (isTranslationInvariant_hcTrigPolySpace N d)
    hBdet_pos hnorm f hf).trans (measureReal_mono hsub))

end PreliminaryBounds

/-! ### 2. Proof of Theorem 1.2 (`\label{thm:main}`, Section 8.3) -/

section MainTheorem

private lemma two_mul_log_sub_one_pos_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    1 ≤ Real.log (2 * (N : ℝ)) := by
  have hN4 : (8 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 8 ≤ 2 * N)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog8 : Real.log 8 ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by norm_num) hN4
  linarith [half_le_log_two]

private lemma clog_add_one_le_four_log {N : ℕ} (hN : 4 ≤ N) :
    ((Nat.clog 2 N + 1 : ℕ) : ℝ) ≤ 4 * Real.log (2 * (N : ℝ)) := by
  set L := Nat.clog 2 N
  have hL2 : 2 ≤ L := two_le_clog_of_four_le hN
  have hlt : 2 ^ (L - 1) < N := two_pow_clog_sub_one_lt (by omega : 2 ≤ N)
  have hlt_real : (2 : ℝ) ^ (L - 1) < (N : ℝ) := by exact_mod_cast hlt
  have hlog_lt : ((L - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (N : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) hlt_real
  have hhalf : ((L - 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((L - 1 : ℕ) : ℝ) / 2 ≤ ((L - 1 : ℕ) : ℝ) * Real.log 2 := by
      nlinarith [half_le_log_two]
    linarith
  have hcast : ((L + 1 : ℕ) : ℝ) = ((L - 1 : ℕ) : ℝ) + 2 := by
    have hL1 : 1 ≤ L := by omega
    zify [hL1]
    ring
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog2N : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
    Real.log_mul two_ne_zero hNpos.ne'
  rw [hcast, hlog2N]
  linarith [half_le_log_two]

private lemma four_le_of_sq_le_clog_add_one {q N : ℕ} (hq : 16 ≤ q)
    (hqr : q ^ 2 ≤ Nat.clog 2 N + 1) : 4 ≤ N := by
  by_contra hlt
  have hN3 : N ≤ 3 := by omega
  have hclog : Nat.clog 2 N ≤ 2 := Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mpr (by omega)
  have hq2 : 256 ≤ q ^ 2 := by nlinarith
  omega

private lemma norm_le_of_macroSumSpace_norming {d ℓ₀ N q m₀ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ₀)
    (hN : 4 ≤ N) (hq : 1 ≤ q) {B₀ : ℝ} (hB₀ : 0 < B₀)
    (hℓ_lb : 4 * (B₀ + 1) * ((Nat.clog 2 N + 1 : ℕ) : ℝ) ^ d *
      (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d) ≤ (ℓ₀ : ℝ))
    {X : Fin m₀ → Torus d}
    (hX : ∀ F ∈ macroSumSpace (d := d) ℓ₀ (Nat.clog 2 N) q hℓ,
      unifNorm F ≤ B₀ * empSupNorm (fun i ↦ gridProj hℓ (X i)) F) :
    IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ))
      (Finset.univ.image X) ((4 / 3 : ℝ) * B₀) := by
  classical
  set L := Nat.clog 2 N
  set E : ℝ := (4 * (B₀ + 1))⁻¹
  have hE_eq :
      ((L + 1 : ℕ) : ℝ) ^ d * (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d / (ℓ₀ : ℝ)) ≤ E := by
    have hℓpos : (0 : ℝ) < (ℓ₀ : ℝ) := by exact_mod_cast hℓ
    have hB1 : 0 < 4 * (B₀ + 1) := by linarith
    dsimp only [E]
    rw [mul_div_assoc', div_le_iff₀ hℓpos, inv_mul_eq_div, le_div_iff₀ hB1]
    calc ((L + 1 : ℕ) : ℝ) ^ d * (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d) * (4 * (B₀ + 1))
        = 4 * (B₀ + 1) * ((L + 1 : ℕ) : ℝ) ^ d * (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d) := by
          ring
      _ ≤ (ℓ₀ : ℝ) := hℓ_lb
  intro f hf
  rw [SetLike.mem_coe] at hf
  obtain ⟨F, hF_mem, hF_approx⟩ := exists_mem_macroSumSpace_norm_sub_le hd hℓ hN hq hf
  have happrox_E : ∀ x : Torus d, ‖f x - F (gridProj hℓ x)‖ ≤ E * ‖f‖ := fun x ↦
    (hF_approx x).trans (mul_le_mul_of_nonneg_right hE_eq (norm_nonneg f))
  have hfnorm : ‖f‖ ≤ unifNorm F + E * ‖f‖ :=
    (ContinuousMap.norm_le _ (add_nonneg (unifNorm_nonneg F)
      (mul_nonneg (by positivity) (norm_nonneg f)))).mpr fun x ↦ by
      have htri : ‖f x‖ ≤ ‖F (gridProj hℓ x)‖ + ‖f x - F (gridProj hℓ x)‖ := by
        simpa [add_sub_cancel] using norm_add_le (F (gridProj hℓ x)) (f x - F (gridProj hℓ x))
      exact htri.trans (add_le_add (norm_comp_gridProj_le_unifNorm hℓ F x) (happrox_E x))
  have hemp : empSupNorm (fun i ↦ gridProj hℓ (X i)) F ≤
      supNormOn (Finset.univ.image X) f + E * ‖f‖ := by
    refine (empSupNorm_le_iff (fun i ↦ gridProj hℓ (X i))
      (add_nonneg (supNormOn_nonneg _ _)
        (mul_nonneg (by positivity) (norm_nonneg f)))).mpr fun i ↦ ?_
    have htri : ‖F (gridProj hℓ (X i))‖ ≤ ‖f (X i)‖ + ‖f (X i) - F (gridProj hℓ (X i))‖ := by
      have hsub : F (gridProj hℓ (X i)) = f (X i) - (f (X i) - F (gridProj hℓ (X i))) := by abel
      conv_lhs => rw [hsub]
      exact norm_sub_le _ _
    have hfXi : ‖f (X i)‖ ≤ supNormOn (Finset.univ.image X) f :=
      norm_apply_le_supNormOn (Finset.mem_image_of_mem X (Finset.mem_univ i))
    exact htri.trans (add_le_add hfXi (happrox_E (X i)))
  have hF_norm : unifNorm F ≤ B₀ * empSupNorm (fun i ↦ gridProj hℓ (X i)) F := hX F hF_mem
  have hB_prod : (B₀ + 1) * E = 1 / 4 := by
    dsimp only [E]
    have hB1ne : B₀ + 1 ≠ 0 := by linarith
    field_simp [hB1ne]
  have hcomb : ‖f‖ ≤ B₀ * supNormOn (Finset.univ.image X) f + (B₀ + 1) * E * ‖f‖ := by
    have h1 : B₀ * empSupNorm (fun i ↦ gridProj hℓ (X i)) F ≤
        B₀ * (supNormOn (Finset.univ.image X) f + E * ‖f‖) :=
      mul_le_mul_of_nonneg_left hemp hB₀.le
    linarith
  rw [hB_prod] at hcomb
  linarith

private lemma large_N_rpow_log_bound {d N : ℕ} {r K_fac C_r K C_lp dq θ ε : ℝ}
    (hN1 : (1 : ℝ) ≤ (N : ℝ)) (h1log : 1 ≤ Real.log (2 * (N : ℝ)))
    (hr_pos : 0 < r) (hCr : 0 < C_r) (hK_pos : 0 < K) (hKfac : 0 ≤ K_fac)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hdq : dq ≤ ε / 8)
    (hθ0 : 0 < θ) (hθ : θ ≤ ε / 8) (hlog4Kr_nn : 0 ≤ Real.log (4 * K * r))
    (hr_bd : r ≤ C_r * (Real.log (2 * (N : ℝ))) ^ (d * d) * (N : ℝ) ^ (1 + dq))
    (hlogpow : (Real.log (2 * (N : ℝ))) ^ (2 * d * d + 1) ≤ C_lp * (N : ℝ) ^ (2 * ε / 3)) :
    K_fac * r ^ (1 + θ) * Real.log (4 * K * r) ≤
      (K_fac * (max C_r 1) ^ 2 *
          (max (Real.log (4 * K * C_r)) 0 + ((d * d : ℕ) : ℝ) + 2)) *
        C_lp * (N : ℝ) ^ (1 + ε) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := by linarith
  have hexp_le : (1 + dq) * (1 + θ) ≤ 1 + ε / 3 := by
    have h1 : (1 + dq) * (1 + θ) ≤ (1 + ε / 8) * (1 + ε / 8) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hεsq : ε ^ 2 ≤ ε := by nlinarith
    linarith
  have hr_rpow : r ^ (1 + θ) ≤
      (max C_r 1) ^ 2 * (Real.log (2 * (N : ℝ))) ^ (2 * d * d) * (N : ℝ) ^ (1 + ε / 3) := by
    have h1 : r ^ (1 + θ) ≤
        (C_r * (Real.log (2 * (N : ℝ))) ^ (d * d) * (N : ℝ) ^ (1 + dq)) ^ (1 + θ) :=
      Real.rpow_le_rpow hr_pos.le hr_bd (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)] at h1
    have hC_rpow : C_r ^ (1 + θ) ≤ (max C_r 1) ^ 2 := by
      have hm1 : 1 ≤ max C_r 1 := le_max_right C_r 1
      have hCr_le : C_r ≤ max C_r 1 := le_max_left C_r 1
      calc C_r ^ (1 + θ) ≤ (max C_r 1) ^ (1 + θ) :=
            Real.rpow_le_rpow hCr.le hCr_le (by positivity)
        _ ≤ (max C_r 1) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
        _ = (max C_r 1) ^ 2 := Real.rpow_natCast _ 2
    have hlog_rpow : ((Real.log (2 * (N : ℝ))) ^ (d * d)) ^ (1 + θ) ≤
        (Real.log (2 * (N : ℝ))) ^ (2 * d * d) := by
      have hbase1 : 1 ≤ (Real.log (2 * (N : ℝ))) ^ (d * d) := one_le_pow₀ h1log
      calc ((Real.log (2 * (N : ℝ))) ^ (d * d)) ^ (1 + θ)
          ≤ ((Real.log (2 * (N : ℝ))) ^ (d * d)) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
        _ = ((Real.log (2 * (N : ℝ))) ^ (d * d)) ^ (2 : ℕ) := Real.rpow_natCast _ 2
        _ = (Real.log (2 * (N : ℝ))) ^ (2 * d * d) := by rw [← pow_mul]; congr 1; ring
    have hN_rpow : ((N : ℝ) ^ (1 + dq)) ^ (1 + θ) ≤ (N : ℝ) ^ (1 + ε / 3) := by
      rw [← Real.rpow_mul hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 hexp_le
    calc r ^ (1 + θ)
        ≤ C_r ^ (1 + θ) * ((Real.log (2 * (N : ℝ))) ^ (d * d)) ^ (1 + θ) *
            ((N : ℝ) ^ (1 + dq)) ^ (1 + θ) := h1
      _ ≤ (max C_r 1) ^ 2 * (Real.log (2 * (N : ℝ))) ^ (2 * d * d) * (N : ℝ) ^ (1 + ε / 3) := by
          gcongr
  set C_log : ℝ := max (Real.log (4 * K * C_r)) 0 + ((d * d : ℕ) : ℝ) + 2
  have hC_log : 0 < C_log := by positivity
  have hlog_4Kr : Real.log (4 * K * r) ≤ C_log * Real.log (2 * (N : ℝ)) := by
    have harg_le : 4 * K * r ≤
        (4 * K * C_r) * ((Real.log (2 * (N : ℝ))) ^ (d * d) * (N : ℝ) ^ (1 + dq)) := by
      calc 4 * K * r
          ≤ 4 * K * (C_r * (Real.log (2 * (N : ℝ))) ^ (d * d) * (N : ℝ) ^ (1 + dq)) := by gcongr
        _ = (4 * K * C_r) * ((Real.log (2 * (N : ℝ))) ^ (d * d) * (N : ℝ) ^ (1 + dq)) := by ring
    have hlog1 : Real.log (4 * K * r) ≤
        Real.log (4 * K * C_r) +
          ((d * d : ℕ) : ℝ) * Real.log (Real.log (2 * (N : ℝ))) +
          (1 + dq) * Real.log (N : ℝ) := by
      have hmono := Real.log_le_log (by positivity) harg_le
      have heq : Real.log ((4 * K * C_r) * ((Real.log (2 * (N : ℝ))) ^ (d * d) *
          (N : ℝ) ^ (1 + dq))) =
          Real.log (4 * K * C_r) + ((d * d : ℕ) : ℝ) * Real.log (Real.log (2 * (N : ℝ))) +
            (1 + dq) * Real.log (N : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity), add_assoc]
        congr 1
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hNpos]
      linarith
    have hll : Real.log (Real.log (2 * (N : ℝ))) ≤ Real.log (2 * (N : ℝ)) :=
      (Real.log_le_sub_one_of_pos hlog2N_pos).trans (by linarith)
    have hln : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hNpos (by linarith)
    have hlogK_le : Real.log (4 * K * C_r) ≤
        max (Real.log (4 * K * C_r)) 0 * Real.log (2 * (N : ℝ)) :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) h1log)
    have hdd_nn : (0 : ℝ) ≤ ((d * d : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdd_le : ((d * d : ℕ) : ℝ) * Real.log (Real.log (2 * (N : ℝ))) ≤
        ((d * d : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hll hdd_nn
    have hdq_bd : 1 + dq ≤ 2 := by linarith
    have hN_le : (1 + dq) * Real.log (N : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) := by
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      calc (1 + dq) * Real.log (N : ℝ)
          ≤ 2 * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hdq_bd hlogN_nn
        _ ≤ 2 * Real.log (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hln zero_le_two
    dsimp only [C_log]
    linarith
  have h1 : K_fac * r ^ (1 + θ) * Real.log (4 * K * r) ≤
      (K_fac * (max C_r 1) ^ 2 * C_log) * (Real.log (2 * (N : ℝ))) ^ (2 * d * d + 1) *
        (N : ℝ) ^ (1 + ε / 3) := by
    calc K_fac * r ^ (1 + θ) * Real.log (4 * K * r)
        ≤ K_fac * ((max C_r 1) ^ 2 * (Real.log (2 * (N : ℝ))) ^ (2 * d * d) *
            (N : ℝ) ^ (1 + ε / 3)) * (C_log * Real.log (2 * (N : ℝ))) := by
          gcongr
      _ = (K_fac * (max C_r 1) ^ 2 * C_log) * (Real.log (2 * (N : ℝ))) ^ (2 * d * d + 1) *
            (N : ℝ) ^ (1 + ε / 3) := by
          rw [pow_succ]; ring
  have hN_eps : (N : ℝ) ^ (2 * ε / 3) * (N : ℝ) ^ (1 + ε / 3) = (N : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  calc K_fac * r ^ (1 + θ) * Real.log (4 * K * r)
      ≤ (K_fac * (max C_r 1) ^ 2 * C_log) * (Real.log (2 * (N : ℝ))) ^ (2 * d * d + 1) *
          (N : ℝ) ^ (1 + ε / 3) := h1
    _ ≤ (K_fac * (max C_r 1) ^ 2 * C_log) * (C_lp * (N : ℝ) ^ (2 * ε / 3)) *
          (N : ℝ) ^ (1 + ε / 3) := by gcongr
    _ = (K_fac * (max C_r 1) ^ 2 * C_log) * C_lp *
          ((N : ℝ) ^ (2 * ε / 3) * (N : ℝ) ^ (1 + ε / 3)) := by ring
    _ = (K_fac * (max C_r 1) ^ 2 * C_log) * C_lp * (N : ℝ) ^ (1 + ε) := by rw [hN_eps]

/-- Base random norming (`\label{eq:base-random-norming}`–`\label{eq:m0-bound}`) in the large-$N$
regime $q^2 \le L + 1$ at failure probability $\eta_0 = 1/2$. -/
private theorem minRandomSampleSize_hc_le_large_N {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let q : ℕ := Nat.ceil (8 * (d : ℝ) / ε)
    let K : ℕ := d * q ^ (d - 1)
    let θ : ℝ := ε / 8
    let B₀ : ℝ := 2 * (Nat.ceil (3 / θ) : ℝ) * (centralBinomConst K : ℝ) ^ Nat.ceil (3 / θ)
    let B₁ : ℝ := (4 / 3 : ℝ) * B₀
    1 < B₁ ∧
    ∃ C_half > (0 : ℝ), ∀ {N : ℕ}, q ^ 2 ≤ Nat.clog 2 N + 1 →
      (minRandomSampleSize N d B₁ (1 / 2) : ℝ) ≤ C_half * (N : ℝ) ^ (1 + ε) := by
  intro q K θ B₀ B₁
  have hq16 : 16 ≤ q := by
    have hgt : (15 : ℝ) < 8 * (d : ℝ) / ε := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hinv : 1 < ε⁻¹ := one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩
      rw [div_eq_mul_inv]
      nlinarith
    have hceil : (15 : ℝ) < (q : ℝ) := hgt.trans_le (Nat.le_ceil _)
    exact_mod_cast (by exact_mod_cast (show (15 : ℕ) < q from by exact_mod_cast hceil) : 16 ≤ q)
  have hq1 : 1 ≤ q := by omega
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
  have hK1 : 1 ≤ K := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hℓ_pos : 1 ≤ Nat.ceil (3 / θ) := Nat.ceil_pos.mpr (div_pos (by norm_num) hθ0)
  have hM1 : (1 : ℝ) ≤ centralBinomConst K := by exact_mod_cast centralBinomConst_pos K
  have hB₀2 : 2 ≤ B₀ := by
    have h1 : (1 : ℝ) ≤ (Nat.ceil (3 / θ) : ℝ) := by exact_mod_cast hℓ_pos
    have h2 : (1 : ℝ) ≤ (centralBinomConst K : ℝ) ^ Nat.ceil (3 / θ) := one_le_pow₀ hM1
    dsimp only [B₀]
    nlinarith
  have hB₁_gt : 1 < B₁ := by dsimp only [B₁]; linarith
  set C_ℓ : ℝ := 16 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d * (B₀ + 1)
  have hC_ℓ : 0 < C_ℓ := by positivity
  set C_r : ℝ := (2 : ℝ) ^ (4 * d + 1) * C_ℓ ^ d * (4 : ℝ) ^ (d * d)
  have hC_r : 0 < C_r := by positivity
  set K_fac : ℝ := 3 * (polyPerturbConst K : ℝ) ^ 2 * (K : ℝ) ^ 2
  have hK_fac : 0 < K_fac := by
    have hCpos : 0 < (polyPerturbConst K : ℝ) := by exact_mod_cast polyPerturbConst_pos K
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    positivity
  set C_log : ℝ := max (Real.log (4 * (K : ℝ) * C_r)) 0 + ((d * d : ℕ) : ℝ) + 2
  have hC_log : 0 < C_log := by positivity
  set A_const : ℝ := K_fac * (max C_r 1) ^ 2 * C_log
  have hA_const : 0 < A_const := by positivity
  obtain ⟨C_lp, hC_lp, hlogpow⟩ := log_pow_le_const_mul_rpow (2 * d * d + 1)
    (by positivity : 0 < 2 * ε / 3)
  refine ⟨hB₁_gt, A_const * C_lp + 1, by positivity, fun {N} hqr ↦ ?_⟩
  have hN4 : 4 ≤ N := four_le_of_sq_le_clog_add_one hq16 hqr
  have hN2 : 2 ≤ N := by omega
  set L : ℕ := Nat.clog 2 N
  have hL2 : 2 ≤ L := two_le_clog_of_four_le hN4
  set ℓ₀_arg : ℝ :=
    4 * (B₀ + 1) * ((L + 1 : ℕ) : ℝ) ^ d * (2 * Real.pi * (d : ℝ) * (6 : ℝ) ^ d)
  have hℓ₀_arg_ge : 1 ≤ ℓ₀_arg := by
    have hL1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L + 1)
    have hLd : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ d := one_le_pow₀ hL1
    have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h6d : (1 : ℝ) ≤ (6 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    dsimp only [ℓ₀_arg]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hd2 h6d (by norm_num) (by linarith))
      (by positivity : 0 ≤ 2 * Real.pi)]
  set ℓ₀ : ℕ := Nat.ceil ℓ₀_arg
  have hℓ₀1 : 1 ≤ ℓ₀ := Nat.ceil_pos.mpr (by linarith)
  have hℓ₀_lb : ℓ₀_arg ≤ (ℓ₀ : ℝ) := Nat.le_ceil ℓ₀_arg
  have hℓ₀_ub : (ℓ₀ : ℝ) ≤ C_ℓ * ((L + 1 : ℕ) : ℝ) ^ d := by
    have hceil_lt : (ℓ₀ : ℝ) < ℓ₀_arg + 1 := Nat.ceil_lt_add_one (by linarith)
    have hle2 : (ℓ₀ : ℝ) ≤ 2 * ℓ₀_arg := by linarith
    refine hle2.trans_eq ?_
    dsimp only [ℓ₀_arg, C_ℓ]
    ring
  have : Nonempty (DyadicGrid d ℓ₀ L) := nonempty_dyadicGrid hℓ₀1
  let P := macroPartitionTuple (d := d) (ℓ₀ := ℓ₀) (L := L) (q := q) hd hℓ₀1 hL2 hq1
  set r : ℕ := maxPartitionCard P
  have hr2 : 2 ≤ r := two_le_maxPartitionCard_macroPartitionTuple hd hℓ₀1 hL2 hq1
  have hcomm := condExpOp_macroPartitionTuple_comm (ℓ₀ := ℓ₀) hd hℓ₀1 hL2 hq1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  set m₀_arg : ℝ :=
    K_fac * (r : ℝ) ^ (1 + θ) * Real.log (4 * (K : ℝ) * (r : ℝ))
  have h4Kr : 8 ≤ 4 * (K : ℝ) * (r : ℝ) := by
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hr2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    nlinarith
  have hlog4Kr_pos : 0 < Real.log (4 * (K : ℝ) * (r : ℝ)) := Real.log_pos (by linarith)
  have hm₀_arg_pos : 0 < m₀_arg := by positivity
  set m₀ : ℕ := Nat.ceil m₀_arg
  have hm₀1 : 1 ≤ m₀ := Nat.ceil_pos.mpr hm₀_arg_pos
  have hm₀_ge : 3 * (polyPerturbConst K : ℝ) ^ 2 * (K : ℝ) ^ 2 * (r : ℝ) ^ (1 + θ) *
      Real.log (2 * (K : ℝ) * (r : ℝ) / (1 / 2 : ℝ)) ≤ (m₀ : ℝ) := by
    have heq : 3 * (polyPerturbConst K : ℝ) ^ 2 * (K : ℝ) ^ 2 * (r : ℝ) ^ (1 + θ) *
        Real.log (2 * (K : ℝ) * (r : ℝ) / (1 / 2 : ℝ)) = m₀_arg := by
      dsimp only [m₀_arg, K_fac]
      congr 1
      ring_nf
    rw [heq]
    exact Nat.le_ceil m₀_arg
  have hprob_abstract := abstract_random_norming_iid
    (Ω := DyadicGrid d ℓ₀ L) (Ωp := Fin m₀ → Torus d) (Prob := haarProdMeasure d m₀)
    hK1 P hr2 hcomm hθ0 hθ1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hm₀_ge (iIndepFun_gridProj hℓ₀1 (iIndepFun_eval_haarProdMeasure d m₀))
    (fun i ↦ measurePreserving_gridProj_comp hℓ₀1 (measurePreserving_eval_haarProdMeasure d m₀ i))
  have hV_eq : sumPartitionSpace P = macroSumSpace ℓ₀ L q hℓ₀1 :=
    sumPartitionSpace_macroPartitionTuple hd hℓ₀1 hL2 hq1
  rw [hV_eq] at hprob_abstract
  have hsub :
      {X : Fin m₀ → Torus d | ∀ F ∈ macroSumSpace ℓ₀ L q hℓ₀1,
        unifNorm F ≤ B₀ * empSupNorm (fun i ↦ gridProj hℓ₀1 (X i)) F} ⊆
      {X : Fin m₀ → Torus d |
        IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ)) (Finset.univ.image X) B₁} :=
    fun X hX ↦ norm_le_of_macroSumSpace_norming hd hℓ₀1 hN4 hq1 (by linarith) hℓ₀_lb hX
  have hprob_hc : 1 - (1 / 2 : ℝ) ≤ hcRandomNormingProb N d m₀ B₁ := by
    rw [hcRandomNormingProb_eq]
    exact hprob_abstract.trans (measureReal_mono hsub)
  have hm_le : (minRandomSampleSize N d B₁ (1 / 2) : ℝ) ≤ (m₀ : ℝ) := by
    exact_mod_cast minRandomSampleSize_le hm₀1 hprob_hc
  have hm₀_lt : (m₀ : ℝ) < m₀_arg + 1 := Nat.ceil_lt_add_one hm₀_arg_pos.le
  have h1log : 1 ≤ Real.log (2 * (N : ℝ)) := two_mul_log_sub_one_pos_of_four_le hN4
  have hr_bound : (r : ℝ) ≤ C_r * (Real.log (2 * (N : ℝ))) ^ (d * d) *
      (N : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)) := by
    have hr_macro := maxPartitionCard_macroPartitionTuple_le (ℓ₀ := ℓ₀) hd hℓ₀1 hN4 hq1
    have hℓ_pow : (ℓ₀ : ℝ) ^ d ≤ C_ℓ ^ d * ((L + 1 : ℕ) : ℝ) ^ (d * d) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ₀_ub d
      rw [mul_pow, ← pow_mul] at h1
      exact h1
    have hL_log : ((L + 1 : ℕ) : ℝ) ^ (d * d) ≤
        (4 : ℝ) ^ (d * d) * (Real.log (2 * (N : ℝ))) ^ (d * d) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (clog_add_one_le_four_log hN4) (d * d)
      rwa [mul_pow] at h1
    calc (r : ℝ)
        ≤ (2 : ℝ) ^ (4 * d + 1) * (ℓ₀ : ℝ) ^ d * (N : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)) := hr_macro
      _ ≤ (2 : ℝ) ^ (4 * d + 1) * (C_ℓ ^ d * ((L + 1 : ℕ) : ℝ) ^ (d * d)) *
            (N : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)) := by gcongr
      _ ≤ (2 : ℝ) ^ (4 * d + 1) * (C_ℓ ^ d *
            ((4 : ℝ) ^ (d * d) * (Real.log (2 * (N : ℝ))) ^ (d * d))) *
            (N : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)) := by gcongr
      _ = C_r * (Real.log (2 * (N : ℝ))) ^ (d * d) *
            (N : ℝ) ^ (1 + (d : ℝ) / (q : ℝ)) := by dsimp only [C_r]; ring
  have hdq_le : (d : ℝ) / (q : ℝ) ≤ ε / 8 := by
    have hq_ge : 8 * (d : ℝ) / ε ≤ (q : ℝ) := Nat.le_ceil _
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    rw [div_le_iff₀ hq_pos]
    have h1 := (div_le_iff₀ hε0).mp hq_ge
    nlinarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hm₀_arg_le : m₀_arg ≤ A_const * C_lp * (N : ℝ) ^ (1 + ε) :=
    large_N_rpow_log_bound hN1 h1log hr_pos hC_r (by positivity) hK_fac.le hε0 hε1
      hdq_le hθ0 (by dsimp only [θ]; linarith) hlog4Kr_pos.le
      hr_bound (hlogpow hN2)
  have hN1eps : (1 : ℝ) ≤ (N : ℝ) ^ (1 + ε) := Real.one_le_rpow hN1 (by positivity)
  linarith

/-- Theorem 1.2 (`\label{thm:main}`, `\label{eq:m-random-intro}`), sample-size form:
for every dimension $d \ge 2$, there exists a constant $C_d > 0$ depending only on $d$ such that
for every $\varepsilon \in (0, 1)$, there exist constants $C(d, \varepsilon) > 0$ and
$B_{d, \varepsilon} > 1$ with $B_{d, \varepsilon} \le \exp(C_d \varepsilon^{-d})$ satisfying
$m_*(N, d, B_{d, \varepsilon}, \eta) \le C(d, \varepsilon) \log\frac{2}{\eta}\, N^{1 + \varepsilon}$
for all $N \ge 2$ and $\eta \in (0, 1)$. -/
theorem minRandomSampleSize_hc_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ Cd > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ C > (0 : ℝ), ∃ B > (1 : ℝ),
        B ≤ Real.exp (Cd * ε⁻¹ ^ d) ∧
        ∀ {N : ℕ}, 2 ≤ N → ∀ {η : ℝ}, 0 < η → η < 1 →
          (minRandomSampleSize N d B η : ℝ) ≤
            C * Real.log (2 / η) * (N : ℝ) ^ (1 + ε) := by
  set Cd₀ : ℝ := 2 + (d : ℝ) * (162 * Real.exp 1)
  set Cd₁ : ℝ := 1 + 128 * (9 * (d : ℝ)) ^ d
  refine ⟨max Cd₀ Cd₁, by positivity, fun {ε} hε0 hε1 ↦ ?_⟩
  set q : ℕ := Nat.ceil (8 * (d : ℝ) / ε)
  set K : ℕ := d * q ^ (d - 1)
  set θ : ℝ := ε / 8
  set B₀ : ℝ := 2 * (Nat.ceil (3 / θ) : ℝ) * (centralBinomConst K : ℝ) ^ Nat.ceil (3 / θ)
  set B₁ : ℝ := (4 / 3 : ℝ) * B₀
  obtain ⟨B₀', hB₀'_gt, C₀', hC₀'_pos, hB₀'_ub, hcor⟩ :=
    minRandomSampleSize_le_poly_two_add_eps hd hε0 hε1
  obtain ⟨hB₁_gt, C_half, hC_half_pos, hlarge⟩ :=
    minRandomSampleSize_hc_le_large_N hd hε0 hε1
  set B : ℝ := max B₀' B₁
  have hB_gt : 1 < B := lt_of_lt_of_le hB₀'_gt (le_max_left B₀' B₁)
  have hinv_gt : 1 < ε⁻¹ := one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩
  have hinv_le_pow : ε⁻¹ ≤ ε⁻¹ ^ d := by
    calc ε⁻¹ = ε⁻¹ ^ 1 := (pow_one _).symm
      _ ≤ ε⁻¹ ^ d := pow_le_pow_right₀ hinv_gt.le (by omega : 1 ≤ d)
  have h1_le_pow : 1 ≤ ε⁻¹ ^ d := one_le_pow₀ hinv_gt.le
  have hB₀'_exp : B₀' ≤ Real.exp (max Cd₀ Cd₁ * ε⁻¹ ^ d) := by
    have hbase : 54 * Real.exp 1 * (1 + 2 * ε⁻¹) ≤ Real.exp (162 * Real.exp 1 * ε⁻¹) := by
      have h1 : 54 * Real.exp 1 * (1 + 2 * ε⁻¹) ≤ 162 * Real.exp 1 * ε⁻¹ := by
        have h12 : 1 + 2 * ε⁻¹ ≤ 3 * ε⁻¹ := by linarith
        nlinarith [Real.exp_pos 1]
      exact h1.trans (by linarith [Real.add_one_le_exp (162 * Real.exp 1 * ε⁻¹)])
    have hpow : (54 * Real.exp 1 * (1 + 2 * ε⁻¹)) ^ d ≤
        Real.exp ((d : ℝ) * (162 * Real.exp 1) * ε⁻¹) := by
      calc (54 * Real.exp 1 * (1 + 2 * ε⁻¹)) ^ d
          ≤ (Real.exp (162 * Real.exp 1 * ε⁻¹)) ^ d :=
            pow_le_pow_left₀ (by positivity) hbase d
        _ = Real.exp ((d : ℝ) * (162 * Real.exp 1) * ε⁻¹) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul : B₀' ≤ Real.exp (Cd₀ * ε⁻¹ ^ d) := by
      calc B₀' ≤ 4 * (54 * Real.exp 1 * (1 + 2 * ε⁻¹)) ^ d := hB₀'_ub
        _ ≤ Real.exp 2 * Real.exp ((d : ℝ) * (162 * Real.exp 1) * ε⁻¹) :=
            mul_le_mul four_le_exp_two hpow (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 + (d : ℝ) * (162 * Real.exp 1) * ε⁻¹) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Cd₀ * ε⁻¹ ^ d) := by
            refine Real.exp_le_exp.mpr ?_
            dsimp only [Cd₀]
            have h2 : 2 ≤ 2 * ε⁻¹ ^ d := by linarith
            have hd_pos : 0 ≤ (d : ℝ) * (162 * Real.exp 1) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hinv_le_pow hd_pos]
    exact hmul.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)))
  have hB₁_exp : B₁ ≤ Real.exp (max Cd₀ Cd₁ * ε⁻¹ ^ d) := by
    have hq1 : 1 ≤ q := Nat.ceil_pos.mpr (by positivity)
    have hK1 : 1 ≤ K := Nat.mul_pos (by omega) (pow_pos hq1 _)
    have hθ0 : 0 < θ := by dsimp only [θ]; linarith
    have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
    have hB₀_exp := normingConst_le_exp hK1 hθ0 hθ1
    have hq_le : (q : ℝ) ≤ 9 * (d : ℝ) * ε⁻¹ := by
      have hlt : (q : ℝ) < 8 * (d : ℝ) / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : 1 ≤ (d : ℝ) * ε⁻¹ := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        exact one_le_mul_of_one_le_of_one_le hd1 hinv_gt.le
      rw [div_eq_mul_inv] at hlt
      linarith
    have hK_le : (K : ℝ) ≤ (9 * (d : ℝ)) ^ d * ε⁻¹ ^ (d - 1) := by
      have hcast : (K : ℝ) = (d : ℝ) * (q : ℝ) ^ (d - 1) := by push_cast [K]; rfl
      rw [hcast]
      have hqpow : (q : ℝ) ^ (d - 1) ≤ (9 * (d : ℝ)) ^ (d - 1) * ε⁻¹ ^ (d - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le (d - 1)
      have hd_le : (d : ℝ) ≤ 9 * (d : ℝ) := by linarith
      have hd_pow : (9 * (d : ℝ)) * (9 * (d : ℝ)) ^ (d - 1) = (9 * (d : ℝ)) ^ d := by
        set a : ℝ := 9 * (d : ℝ)
        calc a * a ^ (d - 1) = a ^ (d - 1 + 1) := (pow_succ' a (d - 1)).symm
          _ = a ^ d := by congr 1; omega
      calc (d : ℝ) * (q : ℝ) ^ (d - 1)
          ≤ (9 * (d : ℝ)) * ((9 * (d : ℝ)) ^ (d - 1) * ε⁻¹ ^ (d - 1)) :=
            mul_le_mul hd_le hqpow (by positivity) (by positivity)
        _ = (9 * (d : ℝ) * (9 * (d : ℝ)) ^ (d - 1)) * ε⁻¹ ^ (d - 1) := by ring
        _ = (9 * (d : ℝ)) ^ d * ε⁻¹ ^ (d - 1) := by rw [hd_pow]
    have hexp_le : 16 * (K : ℝ) / θ ≤ 128 * (9 * (d : ℝ)) ^ d * ε⁻¹ ^ d := by
      have h1 : 16 * (K : ℝ) / θ = 128 * (K : ℝ) * ε⁻¹ := by
        dsimp only [θ]; field_simp [hε0.ne']; ring
      rw [h1]
      calc 128 * (K : ℝ) * ε⁻¹
          ≤ 128 * ((9 * (d : ℝ)) ^ d * ε⁻¹ ^ (d - 1)) * ε⁻¹ := by gcongr
        _ = 128 * (9 * (d : ℝ)) ^ d * (ε⁻¹ ^ (d - 1) * ε⁻¹) := by ring
        _ = 128 * (9 * (d : ℝ)) ^ d * ε⁻¹ ^ d := by
            congr 1
            conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    have h43_exp : (4 / 3 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul : B₁ ≤ Real.exp (Cd₁ * ε⁻¹ ^ d) := by
      calc B₁ = (4 / 3 : ℝ) * B₀ := rfl
        _ ≤ Real.exp 1 * Real.exp (16 * (K : ℝ) / θ) :=
            mul_le_mul h43_exp hB₀_exp (by positivity) (Real.exp_pos _).le
        _ = Real.exp (1 + 16 * (K : ℝ) / θ) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Cd₁ * ε⁻¹ ^ d) := by
            refine Real.exp_le_exp.mpr ?_
            dsimp only [Cd₁]
            linarith
    exact hmul.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)))
  have hB_exp : B ≤ Real.exp (max Cd₀ Cd₁ * ε⁻¹ ^ d) := max_le hB₀'_exp hB₁_exp
  set C_small : ℝ := 2 * C₀' * (2 : ℝ) ^ (q ^ 2)
  set C : ℝ := max C_small (2 * C_half)
  refine ⟨C, by positivity, B, hB_gt, hB_exp, fun {N} hN {η} hη0 hη1 ↦ ?_⟩
  by_cases hregime : Nat.clog 2 N + 1 < q ^ 2
  · have hm_mono : minRandomSampleSize N d B η ≤ minRandomSampleSize N d B₀' η :=
      minRandomSampleSize_mono_const hB₀'_gt (le_max_left B₀' B₁) hη0
    have hm_cor := hcor hN hη0 hη1
    have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ (q ^ 2) := by
      have h1 : N ≤ 2 ^ Nat.clog 2 N := le_two_pow_clog N
      have h2 : 2 ^ Nat.clog 2 N ≤ 2 ^ (q ^ 2) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast h1.trans h2
    have hNr_nn : 0 ≤ (N : ℝ) ^ (1 + ε) := by positivity
    have hN_split : (N : ℝ) ^ (2 + ε) = (N : ℝ) * (N : ℝ) ^ (1 + ε) := by
      calc (N : ℝ) ^ (2 + ε) = (N : ℝ) ^ (1 + (1 + ε)) := by congr 1; ring
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 + ε) :=
            Real.rpow_add (by positivity : (0 : ℝ) < (N : ℝ)) _ _
        _ = (N : ℝ) * (N : ℝ) ^ (1 + ε) := by rw [Real.rpow_one]
    have hlog_bd := one_add_log_inv_le_two_log_two_div hη0 hη1
    have h1logη_nn : 0 ≤ 1 + Real.log (1 / η) :=
      (by linarith [Real.log_pos (one_lt_one_div hη0 hη1)])
    have hlog2η_pos : 0 < Real.log (2 / η) :=
      Real.log_pos (by rw [one_lt_div hη0]; linarith)
    calc (minRandomSampleSize N d B η : ℝ)
        ≤ (minRandomSampleSize N d B₀' η : ℝ) := by exact_mod_cast hm_mono
      _ ≤ C₀' * (N : ℝ) ^ (2 + ε) * (1 + Real.log (1 / η)) := hm_cor
      _ ≤ C₀' * ((2 : ℝ) ^ (q ^ 2) * (N : ℝ) ^ (1 + ε)) * (2 * Real.log (2 / η)) := by
          rw [hN_split]
          gcongr
      _ = C_small * Real.log (2 / η) * (N : ℝ) ^ (1 + ε) := by dsimp only [C_small]; ring
      _ ≤ C * Real.log (2 / η) * (N : ℝ) ^ (1 + ε) := by
          gcongr; exact le_max_left _ _
  · have hqr : q ^ 2 ≤ Nat.clog 2 N + 1 := by omega
    have hm_large := hlarge hqr
    have hm_monoB : minRandomSampleSize N d B (1 / 2) ≤ minRandomSampleSize N d B₁ (1 / 2) :=
      minRandomSampleSize_mono_const hB₁_gt (le_max_right B₀' B₁) (by norm_num)
    have hm_half : (minRandomSampleSize N d B (1 / 2) : ℝ) ≤ C_half * (N : ℝ) ^ (1 + ε) :=
      (Nat.cast_le.mpr hm_monoB).trans hm_large
    have hm_eta : (minRandomSampleSize N d B η : ℝ) ≤
        2 * Real.log (2 / η) * (minRandomSampleSize N d B (1 / 2) : ℝ) := by
      by_cases hlt : η < 1 / 2
      · have hamp := minRandomSampleSize_amplify (N := N) (d := d) hB_gt hη0 hlt
          (by norm_num : (1 / 2 : ℝ) < 1)
        have hamp_real : (minRandomSampleSize N d B η : ℝ) ≤
            (Nat.ceil (Real.log (1 / η) / Real.log (1 / (1 / 2 : ℝ))) : ℝ) *
              (minRandomSampleSize N d B (1 / 2) : ℝ) := by
          exact_mod_cast hamp
        have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
        have hlogη : 0 ≤ Real.log (1 / η) := (Real.log_pos (one_lt_one_div hη0 hη1)).le
        have hdiv_nn : 0 ≤ Real.log (1 / η) / Real.log (1 / (1 / 2 : ℝ)) := by
          rw [show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num]
          exact div_nonneg hlogη hlog2.le
        have hceil_le :
            (Nat.ceil (Real.log (1 / η) / Real.log (1 / (1 / 2 : ℝ))) : ℝ) ≤
              2 * Real.log (2 / η) := by
          have h1 : (Nat.ceil (Real.log (1 / η) / Real.log (1 / (1 / 2 : ℝ))) : ℝ) <
              Real.log (1 / η) / Real.log 2 + 1 := by
            simpa only [show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num] using
              Nat.ceil_lt_add_one hdiv_nn
          have h2 : Real.log (1 / η) / Real.log 2 + 1 = Real.log (2 / η) / Real.log 2 := by
            rw [show (2 : ℝ) / η = 2 * (1 / η) by ring,
              Real.log_mul two_ne_zero (one_div_pos.mpr hη0).ne', add_div,
              div_self hlog2.ne', add_comm]
          have h3 : Real.log (2 / η) / Real.log 2 ≤ 2 * Real.log (2 / η) := by
            have hlog2η : 0 ≤ Real.log (2 / η) :=
              (Real.log_pos (by rw [one_lt_div hη0]; linarith)).le
            rw [div_le_iff₀ hlog2]
            linarith [mul_le_mul_of_nonneg_left half_le_log_two hlog2η]
          linarith
        exact hamp_real.trans (mul_le_mul_of_nonneg_right hceil_le (Nat.cast_nonneg _))
      · have hge : (1 / 2 : ℝ) ≤ η := by linarith
        have hmonoη : minRandomSampleSize N d B η ≤ minRandomSampleSize N d B (1 / 2) :=
          minRandomSampleSize_mono_eta hB_gt (by norm_num : (0 : ℝ) < 1 / 2) hge
        have hlog_ge : 1 ≤ 2 * Real.log (2 / η) := by
          have h2η : 2 ≤ 2 / η := (le_div_iff₀ hη0).mpr (by linarith)
          have hlog2_le : Real.log 2 ≤ Real.log (2 / η) := Real.log_le_log two_pos h2η
          linarith [half_le_log_two]
        calc (minRandomSampleSize N d B η : ℝ)
            ≤ (minRandomSampleSize N d B (1 / 2) : ℝ) := by exact_mod_cast hmonoη
          _ ≤ (2 * Real.log (2 / η)) * (minRandomSampleSize N d B (1 / 2) : ℝ) :=
              le_mul_of_one_le_left (Nat.cast_nonneg _) hlog_ge
    have hlog2η_pos : 0 < Real.log (2 / η) :=
      Real.log_pos (by rw [one_lt_div hη0]; linarith)
    calc (minRandomSampleSize N d B η : ℝ)
        ≤ 2 * Real.log (2 / η) * (minRandomSampleSize N d B (1 / 2) : ℝ) := hm_eta
      _ ≤ 2 * Real.log (2 / η) * (C_half * (N : ℝ) ^ (1 + ε)) := by gcongr
      _ = (2 * C_half) * Real.log (2 / η) * (N : ℝ) ^ (1 + ε) := by ring
      _ ≤ C * Real.log (2 / η) * (N : ℝ) ^ (1 + ε) := by gcongr; exact le_max_right _ _

/-- Theorem 1.2 (`\label{thm:main}`, `\label{eq:m-random-intro}`,
`\label{eq:random-norming-intro}`),
random norming probability form on $(\mathbb{T}^d)^m$: for every $d \ge 2$, there exists
$C_d > 0$ such that for every $\varepsilon \in (0, 1)$, there exist constants
$C(d, \varepsilon) > 0$ and $B_{d, \varepsilon} > 1$ with
$B_{d, \varepsilon} \le \exp(C_d \varepsilon^{-d})$ such that for all $N \ge 2$,
$\eta \in (0, 1)$, and $m \ge C(d, \varepsilon) \log(2/\eta) N^{1+\varepsilon}$, random points
achieve $B_{d,\varepsilon}$-norming for $\mathcal{T}(N, d)$ with probability at least
$1 - \eta$. -/
theorem random_norming_hc {d : ℕ} (hd : 2 ≤ d) :
    ∃ Cd > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ C > (0 : ℝ), ∃ B > (1 : ℝ),
        B ≤ Real.exp (Cd * ε⁻¹ ^ d) ∧
        ∀ {N : ℕ}, 2 ≤ N → ∀ {η : ℝ}, 0 < η → η < 1 →
          ∀ {m : ℕ}, C * Real.log (2 / η) * (N : ℝ) ^ (1 + ε) ≤ (m : ℝ) →
            1 - η ≤ hcRandomNormingProb N d m B := by
  obtain ⟨Cd, hCd, hmain⟩ := minRandomSampleSize_hc_le hd
  refine ⟨Cd, hCd, fun {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨C, hC, B, hB1, hBexp, hle⟩ := hmain hε0 hε1
  refine ⟨C, hC, B, hB1, hBexp, fun {N} hN {η} hη0 hη1 {m} hm ↦ ?_⟩
  have hm_ge : minRandomSampleSize N d B η ≤ m := by
    exact_mod_cast (hle hN hη0 hη1).trans hm
  exact hcRandomNormingProb_ge_of_ge_minRandomSampleSize hB1 hη0 hm_ge

/-- Theorem 1.2 (`\label{thm:main}`), abstract i.i.d. uniform probability-space form:
for any probability space $(\Omega_p, P)$ and any i.i.d. sequence $\xi^1, \dots, \xi^m$ uniformly
distributed on $\mathbb{T}^d$, if $m \ge C(d, \varepsilon) \log(2/\eta) N^{1+\varepsilon}$, then
$X_m = \{\xi^1, \dots, \xi^m\}$ is a $B_{d,\varepsilon}$-norming set for $\mathcal{T}(N, d)$
with $P$-probability at least $1 - \eta$. -/
theorem prob_random_norming_hc {d : ℕ} (hd : 2 ≤ d) :
    ∃ Cd > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ C > (0 : ℝ), ∃ B > (1 : ℝ),
        B ≤ Real.exp (Cd * ε⁻¹ ^ d) ∧
        ∀ {N : ℕ}, 2 ≤ N → ∀ {η : ℝ}, 0 < η → η < 1 →
          ∀ {m : ℕ}, C * Real.log (2 / η) * (N : ℝ) ^ (1 + ε) ≤ (m : ℝ) →
            ∀ {Ωp : Type*} [MeasurableSpace Ωp] {P : Measure Ωp} [DecidableEq (Torus d)]
              {ξ : Fin m → Ωp → Torus d},
              ProbabilityTheory.iIndepFun ξ P →
              (∀ i : Fin m, MeasurePreserving (ξ i) P (haarTorus d)) →
              1 - η ≤ P.real {ω | IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ))
                (Finset.univ.image fun i ↦ ξ i ω) B} := by
  obtain ⟨Cd, hCd, hmain⟩ := random_norming_hc hd
  refine ⟨Cd, hCd, fun {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨C, hC, B, hB1, hBexp, hprob⟩ := hmain hε0 hε1
  refine ⟨C, hC, B, hB1, hBexp, fun {N} hN {η} hη0 hη1 {m} hm {_Ωp} _ {P} _ {ξ} hindep hlaw ↦ ?_⟩
  rw [prob_hcRandomNorming_eq hindep hlaw]
  exact hprob hN hη0 hη1 hm

end MainTheorem

/-! ### 3. Non-Vacuity Checks -/

section NonVacuity

/-- Non-vacuity check for Theorem 1.2 (`\label{thm:main}`): at $d = 2, N = 2, \varepsilon = 1/2,
\eta = 1/2$, $\mathcal{T}(2, 2)$ is non-trivial ($1 \in \mathcal{T}(2, 2)$ with $\|1\|_\infty = 1$)
and `random_norming_hc` yields concrete $C > 0$ and $B > 1$ guaranteeing
random norming probability at least $1/2$ for $m = \lceil C \log 4 \cdot 2^{3/2} \rceil$. -/
theorem random_norming_hc_nonvacuity :
    ∃ C > (0 : ℝ), ∃ B > (1 : ℝ),
      (1 : C(Torus 2, ℂ)) ∈ hcTrigPolySpace 2 2 ∧
      ‖(1 : C(Torus 2, ℂ))‖ = 1 ∧
      1 / 2 ≤ hcRandomNormingProb 2 2
        (Nat.ceil (C * Real.log 4 * (2 : ℝ) ^ (3 / 2 : ℝ))) B := by
  obtain ⟨Cd, _, hmain⟩ := random_norming_hc (d := 2) (by decide)
  obtain ⟨C, hC, B, hB, _, hprob⟩ := hmain (ε := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, B, hB, one_mem_hcTrigPolySpace (by decide), by simp, ?_⟩
  have hm := Nat.le_ceil (C * Real.log 4 * (2 : ℝ) ^ (3 / 2 : ℝ))
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2div : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
  have h32 : (1 : ℝ) + (1 / 2 : ℝ) = 3 / 2 := by norm_num
  rw [← h12]
  refine hprob (N := 2) (by decide) (η := 1 / 2) (by norm_num) (by norm_num) ?_
  simpa only [h2div, h32, Nat.cast_ofNat] using hm

/-- Non-vacuity check for Corollary 5.2 (`\label{cor:N2}`): at $d = 2, N = 2, \varepsilon = 1/2,
\eta = 1/2$, the minimal sample size bound holds jointly with non-degeneracy of
$\mathcal{T}(2, 2)$. -/
theorem cor_N2_benchmark :
    ∃ B > (1 : ℝ), ∃ C > (0 : ℝ),
      B ≤ 4 * (54 * Real.exp 1 * 5) ^ 2 ∧
      (minRandomSampleSize 2 2 B (1 / 2) : ℝ) ≤
        C * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 + Real.log 2) := by
  obtain ⟨B, hB, C, hC, hBub, hle⟩ :=
    minRandomSampleSize_le_poly_two_add_eps (d := 2) (by decide) (ε := 1 / 2)
      (by norm_num) (by norm_num)
  refine ⟨B, hB, C, hC, by norm_num at hBub; exact hBub, ?_⟩
  simpa only [show (2 : ℝ) + (1 / 2 : ℝ) = 5 / 2 by norm_num,
    show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Nat.cast_ofNat] using
    hle (N := 2) (by decide) (η := 1 / 2) (by norm_num) (by norm_num)

end NonVacuity

end

end

end Papers.arxiv_2610_07679
