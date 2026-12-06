module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "On common values of $F_n$
   and Nathanson's totient function $\Phi(m)$", arXiv:2606.24908 (v1),
   https://arxiv.org/abs/2606.24908v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24908.DujellaPetho
public import Papers.arxiv_2606_24908.LogApproximation
public import Papers.arxiv_2606_24908.MatveevBound
public import Papers.arxiv_2606_24908.NathansonTotient

/-!
# Complete Solution of $F_n = \Phi(m)$ (`arXiv:2606.24908`, Theorem 1.2)

This module completes the proof of **Theorem 1.2** of Sagar Mandal, *On common
values of $F_n$ and Nathanson's totient function $\Phi(m)$* (`arXiv:2606.24908v1`):

1. Starting from Matveev's upper bound $k < 1.91 \times 10^{14}$ (`matveev_bound_k`) and
   Equation (5) (`inequality_five`), it iterates the 100-step Dujella–Pethő continued-fraction
   reduction (`dujellaPetho_reduction`, `redStepsList`) through the paper's intermediate bounds
   ($142817093565758$, $106789121542266$, $79849800853985$, $59706369004064$, \dots) down to
   $k \le 146$ (and hence $k \le 163$).
2. Using the Möbius inversion formula (**Theorem 1.1**, `nathansonTotient_eq_sum_moebius`) and the
   dyadic enclosure $2^{m-1} < \Phi(m) < 2^m$ (**Theorem 2.3**, `nathansonTotient_ge_two_pow_sub`),
   it eliminates all remaining cases $7 \le k \le 146$ ($79 \le m < 12k$) and $3 \le m \le 78$.
3. It concludes that the only solutions $(n, m) \in \mathbb{N}_{\ge 1}^2$ to $F_n = \Phi(m)$ are
   $(1, 1)$, $(2, 1)$, and $(3, 2)$.
-/

public section

namespace Papers.arxiv_2606_24908

/-- Integer floor quotient $x.\mathrm{num} / x.\mathrm{den}$ of a rational number. -/
@[expose] def floorQ (x : ℚ) : ℤ :=
  x.num / (x.den : ℤ)

/-- Computable verifier for a single Dujella–Pethő reduction step $k \le K \implies k \le K'$
using convergent index $s$ of $\gamma = \log 2 / \log \phi$. -/
@[expose] def checkRedStep (K s K' : ℕ) : Bool :=
  let r : ℚ := cfEval (cfListGamma.take (s + 1))
  let q : ℕ := r.den
  let M : ℕ := 12 * K
  let n₀ : ℤ := floorQ (gammaLo * (q : ℚ) + 1 / 2)
  let dGammaHi : ℚ :=
    max |gammaLo * (q : ℚ) - (n₀ : ℚ)| |gammaHi * (q : ℚ) - (n₀ : ℚ)|
  let m₀ : ℤ := floorQ (muLo * (q : ℚ))
  let dMuLo : ℚ := min (muLo * (q : ℚ) - (m₀ : ℚ)) ((m₀ : ℚ) + 1 - muHi * (q : ℚ))
  let lnQHi : ℚ := if q ≤ 200000 then 18 else 44
  decide (s < cfListGamma.length) &&
    decide (6 * M < q) &&
    decide (q ≤ 2 ^ 56) &&
    decide ((m₀ : ℚ) < muLo * (q : ℚ) ∧ muHi * (q : ℚ) < (m₀ : ℚ) + 1) &&
    decide ((1 / 100 : ℚ) ≤ dMuLo - (M : ℚ) * dGammaHi) &&
    decide ((224 / 100 : ℚ) + (4 * K : ℚ) * (1699 / 10000 : ℚ) + lnQHi ≤
      (12 * (K' + 1) : ℚ) * (7574 / 100000 : ℚ))

/-- Soundness of a verified Dujella–Pethő reduction step: if `checkRedStep K s K' = true`, then
any solution $F_{12k} = \Phi(m)$ with $79 \le m$, $7 \le k$, and $k \le K$ satisfies $k \le K'$. -/
theorem dujellaPetho_step_of_check
    {m k K s K' : ℕ} (hm : 79 ≤ m) (hkK : k ≤ K)
    (heq : Nat.fib (12 * k) = nathansonTotient m)
    (hchk : checkRedStep K s K' = true) :
    k ≤ K' := by
  by_contra hnot
  have hK'k : K' + 1 ≤ k := by omega
  simp only [checkRedStep, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hs_lt, hq_gt⟩, hq_le⟩, hm₀_lt, hm₀_gt⟩, hε_q⟩, hlog_q⟩ := hchk
  set r : ℚ := cfEval (cfListGamma.take (s + 1))
  set q : ℕ := r.den
  set M : ℕ := 12 * K
  set n₀ : ℤ := floorQ (gammaLo * (q : ℚ) + 1 / 2)
  set dGammaHi : ℚ := max |gammaLo * (q : ℚ) - (n₀ : ℚ)| |gammaHi * (q : ℚ) - (n₀ : ℚ)|
  set m₀ : ℤ := floorQ (muLo * (q : ℚ))
  set dMuLo : ℚ := min (muLo * (q : ℚ) - (m₀ : ℚ)) ((m₀ : ℚ) + 1 - muHi * (q : ℚ))
  set lnQHi : ℚ := if q ≤ 200000 then 18 else 44
  set γ : ℝ := Real.log 2 / Real.log Real.goldenRatio
  set μ : ℝ := Real.log (Real.sqrt 5) / Real.log Real.goldenRatio
  set A : ℝ := (4.5 / Real.log Real.goldenRatio) * ((32 / 27 : ℝ) ^ (4 * K))
  set B : ℝ := Real.goldenRatio / 1.5
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_gt1 : 1 < B := by
    dsimp [B]
    have hφ_gt : (1.6 : ℝ) < Real.goldenRatio := by
      rw [Real.goldenRatio]
      have hs5 : (2.2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hden : (γ.convergent s).den = q := by
    dsimp [γ, q, r]
    rw [gamma_convergent_eq hs_lt]
  obtain ⟨hgl, hgu⟩ := gammaApprox_mem_Icc
  obtain ⟨hml, hmu⟩ := muApprox_mem_Icc
  have hdGamma_le : distInt (γ * (q : ℝ)) ≤ (dGammaHi : ℝ) := by
    have h1 : distInt (γ * (q : ℝ)) ≤ |γ * (q : ℝ) - (n₀ : ℝ)| :=
      distInt_le_abs_sub_int _ n₀
    have hlo : (gammaLo : ℝ) * (q : ℝ) - (n₀ : ℝ) ≤ γ * (q : ℝ) - (n₀ : ℝ) := by
      nlinarith
    have hhi : γ * (q : ℝ) - (n₀ : ℝ) ≤ (gammaHi : ℝ) * (q : ℝ) - (n₀ : ℝ) := by
      nlinarith
    have habs_le :
        |γ * (q : ℝ) - (n₀ : ℝ)| ≤
          max |(gammaLo : ℝ) * (q : ℝ) - (n₀ : ℝ)| |(gammaHi : ℝ) * (q : ℝ) - (n₀ : ℝ)| := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hneg : -|(gammaLo : ℝ) * (q : ℝ) - (n₀ : ℝ)| ≤ (gammaLo : ℝ) * (q : ℝ) - (n₀ : ℝ) :=
          neg_abs_le _
        have hmax :
            |(gammaLo : ℝ) * (q : ℝ) - (n₀ : ℝ)| ≤
              max |(gammaLo : ℝ) * (q : ℝ) - (n₀ : ℝ)| |(gammaHi : ℝ) * (q : ℝ) - (n₀ : ℝ)| :=
          le_max_left _ _
        linarith
      · have hpos : (gammaHi : ℝ) * (q : ℝ) - (n₀ : ℝ) ≤ |(gammaHi : ℝ) * (q : ℝ) - (n₀ : ℝ)| :=
          le_abs_self _
        have hmax :
            |(gammaHi : ℝ) * (q : ℝ) - (n₀ : ℝ)| ≤
              max |(gammaLo : ℝ) * (q : ℝ) - (n₀ : ℝ)| |(gammaHi : ℝ) * (q : ℝ) - (n₀ : ℝ)| :=
          le_max_right _ _
        linarith
    have hcast :
        (dGammaHi : ℝ) =
          max |(gammaLo : ℝ) * (q : ℝ) - (n₀ : ℝ)| |(gammaHi : ℝ) * (q : ℝ) - (n₀ : ℝ)| := by
      dsimp [dGammaHi]
      push_cast
      rfl
    linarith
  have hdMu_ge : (dMuLo : ℝ) ≤ distInt (μ * (q : ℝ)) := by
    have hl' : (muLo : ℝ) * (q : ℝ) ≤ μ * (q : ℝ) := mul_le_mul_of_nonneg_right hml hqR_pos.le
    have hu' : μ * (q : ℝ) ≤ (muHi : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_right hmu hqR_pos.le
    have hmlR : (m₀ : ℝ) < (muLo : ℝ) * (q : ℝ) := by
      have h := Rat.cast_lt (K := ℝ).mpr hm₀_lt
      push_cast at h
      exact h
    have hmuR : (muHi : ℝ) * (q : ℝ) < (m₀ : ℝ) + 1 := by
      have h := Rat.cast_lt (K := ℝ).mpr hm₀_gt
      push_cast at h
      exact h
    have hle := le_distInt_of_Icc hl' hu' hmlR hmuR
    have hcast :
        (dMuLo : ℝ) =
          min ((muLo : ℝ) * (q : ℝ) - (m₀ : ℝ)) ((m₀ : ℝ) + 1 - (muHi : ℝ) * (q : ℝ)) := by
      dsimp [dMuLo]
      push_cast
      rfl
    linarith
  set ε : ℝ := dujellaPethoEps M γ μ q
  have hε_ge_100 : (1 / 100 : ℝ) ≤ ε := by
    have hε_qR : (1 / 100 : ℝ) ≤ (dMuLo : ℝ) - (M : ℝ) * (dGammaHi : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hε_q
      push_cast at h
      exact h
    have hmul : (M : ℝ) * distInt (γ * (q : ℝ)) ≤ (M : ℝ) * (dGammaHi : ℝ) :=
      mul_le_mul_of_nonneg_left hdGamma_le (Nat.cast_nonneg M)
    dsimp [ε]
    rw [dujellaPethoEps_def]
    linarith
  have hε_pos : 0 < ε := by linarith
  have hlogQ_le : Real.log ((q : ℝ) / ε) ≤ (lnQHi : ℝ) := by
    have hdiv_le : (q : ℝ) / ε ≤ 100 * (q : ℝ) := by
      rw [div_le_iff₀ hε_pos]
      nlinarith
    have hlog2_lt : Real.log 2 < 694 / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
    by_cases hq200 : q ≤ 200000
    · have hlnQ : (lnQHi : ℝ) = 18 := by simp [lnQHi, hq200]
      rw [hlnQ]
      have h100q : (q : ℝ) / ε ≤ (2 : ℝ) ^ 25 := by
        have hqR : (q : ℝ) ≤ 200000 := Nat.cast_le.mpr hq200
        have hpow25 : (20000000 : ℝ) ≤ (2 : ℝ) ^ 25 := by norm_num
        linarith
      calc Real.log ((q : ℝ) / ε) ≤ Real.log ((2 : ℝ) ^ 25) :=
            Real.log_le_log (div_pos hqR_pos hε_pos) h100q
        _ = 25 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 18 := by linarith
    · have hlnQ : (lnQHi : ℝ) = 44 := by simp [lnQHi, hq200]
      rw [hlnQ]
      have h100q : (q : ℝ) / ε ≤ (2 : ℝ) ^ 63 := by
        have hqR : (q : ℝ) ≤ (2 : ℝ) ^ 56 := by exact_mod_cast hq_le
        have hpow63 : (100 : ℝ) * (2 : ℝ) ^ 56 ≤ (2 : ℝ) ^ 63 := by norm_num
        linarith
      calc Real.log ((q : ℝ) / ε) ≤ Real.log ((2 : ℝ) ^ 63) :=
            Real.log_le_log (div_pos hqR_pos hε_pos) h100q
        _ = 63 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 44 := by linarith
  have hlogA_le :
      Real.log A ≤ (224 / 100 : ℝ) + (4 * (K : ℝ)) * (1699 / 10000 : ℝ) := by
    dsimp [A]
    rw [Real.log_mul (div_pos (by norm_num) hlogφ_pos).ne' (by positivity), Real.log_pow]
    push_cast
    have h1 := log_four_point_five_div_log_phi_le
    have h2 := log_32_div_27_le
    have h3 : (4 * (K : ℝ)) * Real.log (32 / 27) ≤ (4 * (K : ℝ)) * (1699 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hlogB_ge : (7574 / 100000 : ℝ) ≤ Real.log B := le_log_goldenRatio_div_15
  have hlogB_pos : 0 < Real.log B := by linarith
  have hw_ge : Real.log (A * (q : ℝ) / ε) / Real.log B ≤ ((12 * k : ℕ) : ℝ) := by
    have hnum_le :
        Real.log (A * (q : ℝ) / ε) ≤
          (224 / 100 : ℝ) + (4 * (K : ℝ)) * (1699 / 10000 : ℝ) + (lnQHi : ℝ) := by
      rw [mul_div_assoc, Real.log_mul hA_pos.ne' (div_pos hqR_pos hε_pos).ne']
      linarith
    have hqR :
        (224 / 100 : ℝ) + (4 * (K : ℝ)) * (1699 / 10000 : ℝ) + (lnQHi : ℝ) ≤
          (12 * ((K' : ℝ) + 1)) * (7574 / 100000 : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hlog_q
      push_cast at h
      exact h
    have hkR : (12 * ((K' : ℝ) + 1)) ≤ ((12 * k : ℕ) : ℝ) := by
      have h : 12 * (K' + 1) ≤ 12 * k := by omega
      have h' : ((12 * (K' + 1) : ℕ) : ℝ) ≤ ((12 * k : ℕ) : ℝ) := Nat.cast_le.mpr h
      push_cast at h' ⊢
      exact h'
    rw [div_le_iff₀ hlogB_pos]
    nlinarith
  obtain ⟨_, _, hm_lt⟩ := exists_twelve_mul_of_fib_eq_nathansonTotient hm heq
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hu_le : m ≤ M := by dsimp [M]; omega
  have h5 := inequality_five hm (by omega : 1 ≤ k) hkK heq
  exact dujellaPetho_reduction hM_pos hq_gt irrational_gamma hden hA_pos hB_gt1 hε_pos
    (by omega : 0 < m) (by omega : 0 < 12 * k) (by omega : 0 < 12 * k) hu_le hw_ge
    (by simpa [γ, μ, A, B] using h5)

/-- Explicit 100-step Dujella–Pethő reduction sequence $(K_i, s_i, K_{i+1})$ reducing
$K_0 = 191 \cdot 10^{12}$ down to $K_{100} = 134 \le 146$ ($\le 163$). -/
@[expose] def redStepsList : List (ℕ × ℕ × ℕ) :=
  [(191000000000000, 36, 142817093565758), (142817093565758, 36, 106789121542266),
   (106789121542266, 36, 79849800853985), (79849800853985, 35, 59706369004064),
   (59706369004064, 35, 44644450725297), (44644450725297, 34, 33382150243110),
   (33382150243110, 34, 24960951176463), (24960951176463, 32, 18664138741715),
   (18664138741715, 32, 13955801303709), (13955801303709, 32, 10435219793643),
   (10435219793643, 32, 7802763150037), (7802763150037, 32, 5834387198322),
   (5834387198322, 32, 4362566609481), (4362566609481, 31, 3262037087238),
   (3262037087238, 31, 2439134324149), (2439134324149, 31, 1823822382204),
   (1823822382204, 31, 1363733046157), (1363733046157, 31, 1019708848488),
   (1019708848488, 31, 762470439968), (762470439968, 31, 570124671077),
   (570124671077, 31, 426301301063), (426301301063, 29, 318759752936),
   (318759752936, 29, 238347337538), (238347337538, 29, 178220282806),
   (178220282806, 29, 133261271280), (133261271280, 29, 99643913396),
   (99643913396, 29, 74507089593), (74507089593, 27, 55711445002),
   (55711445002, 27, 41657312373), (41657312373, 27, 31148566955),
   (31148566955, 27, 23290826235), (23290826235, 27, 17415330467),
   (17415330467, 27, 13022025604), (13022025604, 27, 9737004496),
   (9737004496, 27, 7280684250), (7280684250, 25, 5444011379),
   (5444011379, 25, 4070669592), (4070669592, 25, 3043775967),
   (3043775967, 25, 2275933229), (2275933229, 25, 1701791511),
   (1701791511, 24, 1272486529), (1272486529, 24, 951480824),
   (951480824, 22, 711454113), (711454113, 22, 531978106),
   (531978106, 22, 397777888), (397777888, 22, 297431893),
   (297431893, 22, 222399833), (222399833, 22, 166295850),
   (166295850, 22, 124345024), (124345024, 20, 92976987),
   (92976987, 20, 69522056), (69522056, 20, 51984019),
   (51984019, 19, 38870242), (38870242, 19, 29064631),
   (29064631, 19, 21732648), (21732648, 18, 16250279),
   (16250279, 18, 12150928), (12150928, 18, 9085706),
   (9085706, 18, 6793737), (6793737, 18, 5079955),
   (5079955, 18, 3798503), (3798503, 17, 2840318),
   (2840318, 17, 2123851), (2123851, 17, 1588125),
   (1588125, 17, 1187545), (1187545, 17, 888018),
   (888018, 17, 664051), (664051, 17, 496584),
   (496584, 17, 371363), (371363, 17, 277731),
   (277731, 17, 207719), (207719, 17, 155369),
   (155369, 17, 116225), (116225, 17, 86956),
   (86956, 16, 65070), (65070, 16, 48705),
   (48705, 16, 36469), (36469, 14, 27319),
   (27319, 14, 20478), (20478, 14, 15362),
   (15362, 14, 11537), (11537, 14, 8677),
   (8677, 14, 6538), (6538, 14, 4939),
   (4939, 14, 3743), (3743, 14, 2849),
   (2849, 13, 2181), (2181, 12, 1653),
   (1653, 12, 1258), (1258, 12, 962),
   (962, 11, 741), (741, 11, 576),
   (576, 11, 452), (452, 11, 360),
   (360, 11, 291), (291, 11, 239),
   (239, 11, 200), (200, 11, 171),
   (171, 11, 150), (150, 11, 134)]

/-- Chained verifier for a sequence of Dujella–Pethő reduction steps from `Kstart` to `Kend`. -/
@[expose] def checkRedChain : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | Kstart, [], Kend => decide (Kstart ≤ Kend)
  | Kstart, (K, s, K') :: rest, Kend =>
      decide (Kstart ≤ K) && checkRedStep K s K' && checkRedChain K' rest Kend

private theorem le_end_of_checkRedChain :
    ∀ (steps : List (ℕ × ℕ × ℕ)) (Kstart Kend : ℕ) {m k : ℕ},
      79 ≤ m → Nat.fib (12 * k) = nathansonTotient m →
      k ≤ Kstart → checkRedChain Kstart steps Kend = true → k ≤ Kend
  | [], Kstart, Kend, _, _, _, _, hkK, hchk => by
    unfold checkRedChain at hchk
    simp only [decide_eq_true_eq] at hchk
    omega
  | (K, s, K') :: rest, Kstart, Kend, _, k, hm, heq, hkK, hchk => by
    unfold checkRedChain at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hKK, hstep⟩, hrest⟩ := hchk
    have hkK' : k ≤ K' := dujellaPetho_step_of_check hm (by omega) heq hstep
    exact le_end_of_checkRedChain rest K' Kend hm heq hkK' hrest

private lemma checkRedChain_part1 :
    checkRedChain 191000000000000 (redStepsList.take 20) 570124671077 = true := by
  dsimp [checkRedChain, checkRedStep, redStepsList, floorQ, List.take]
  rw [cfListGamma_def, gammaLo_def, gammaHi_def, muLo_def, muHi_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length, List.take, cfEval_singleton,
    cfEval_cons_cons]
  norm_num

private lemma checkRedChain_part2 :
    checkRedChain 570124671077 ((redStepsList.drop 20).take 20) 1701791511 = true := by
  dsimp [checkRedChain, checkRedStep, redStepsList, floorQ, List.take, List.drop]
  rw [cfListGamma_def, gammaLo_def, gammaHi_def, muLo_def, muHi_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length, List.take, cfEval_singleton,
    cfEval_cons_cons]
  norm_num

private lemma checkRedChain_part3 :
    checkRedChain 1701791511 ((redStepsList.drop 40).take 20) 5079955 = true := by
  dsimp [checkRedChain, checkRedStep, redStepsList, floorQ, List.take, List.drop]
  rw [cfListGamma_def, gammaLo_def, gammaHi_def, muLo_def, muHi_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length, List.take, cfEval_singleton,
    cfEval_cons_cons]
  norm_num

private lemma checkRedChain_part4 :
    checkRedChain 5079955 ((redStepsList.drop 60).take 20) 15362 = true := by
  dsimp [checkRedChain, checkRedStep, redStepsList, floorQ, List.take, List.drop]
  rw [cfListGamma_def, gammaLo_def, gammaHi_def, muLo_def, muHi_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length, List.take, cfEval_singleton,
    cfEval_cons_cons]
  norm_num

private lemma checkRedChain_part5 :
    checkRedChain 15362 (redStepsList.drop 80) 146 = true := by
  dsimp [checkRedChain, checkRedStep, redStepsList, floorQ, List.drop]
  rw [cfListGamma_def, gammaLo_def, gammaHi_def, muLo_def, muHi_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length, List.take, cfEval_singleton,
    cfEval_cons_cons]
  norm_num

/-- Reduction bound: every solution $F_{12k} = \Phi(m)$ with $79 \le m$ satisfies $k \le 146$
(and in particular $k \le 163$). -/
theorem k_le_146_of_solution {m k : ℕ} (hm : 79 ≤ m)
    (heq : Nat.fib (12 * k) = nathansonTotient m) :
    k ≤ 146 := by
  obtain ⟨k', hk'7, h12eq, _⟩ := exists_twelve_mul_of_fib_eq_nathansonTotient hm heq
  have hk_eq : k = k' := by omega
  subst hk_eq
  have hk_init : k ≤ 191000000000000 := (matveev_bound_k hm (by omega) heq).le
  have hk1 := le_end_of_checkRedChain _ 191000000000000 570124671077 hm heq hk_init
    checkRedChain_part1
  have hk2 := le_end_of_checkRedChain _ 570124671077 1701791511 hm heq hk1 checkRedChain_part2
  have hk3 := le_end_of_checkRedChain _ 1701791511 5079955 hm heq hk2 checkRedChain_part3
  have hk4 := le_end_of_checkRedChain _ 5079955 15362 hm heq hk3 checkRedChain_part4
  exact le_end_of_checkRedChain _ 15362 146 hm heq hk4 checkRedChain_part5

private def fibPairAux : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1)
  | fuel + 1, n =>
      if n = 0 then (0, 1)
      else
        let p := fibPairAux fuel (n / 2)
        let a := p.1
        let b := p.2
        let c := a * (2 * b - a)
        let d := a * a + b * b
        if n % 2 = 0 then (c, d) else (d, c + d)

private def fastFib (n : ℕ) : ℕ :=
  (fibPairAux 12 n).1

private lemma fibPairAux_spec :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → fibPairAux fuel n = (Nat.fib n, Nat.fib (n + 1))
  | 0, n, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    rfl
  | fuel + 1, n, hn => by
    unfold fibPairAux
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [hn0, ↓reduceIte]
      have hk_lt : n / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hn
        omega
      rw [fibPairAux_spec fuel (n / 2) hk_lt]
      set k := n / 2
      set a := Nat.fib k
      set b := Nat.fib (k + 1)
      have hab : a ≤ b := Nat.fib_mono (by omega)
      have hd_eq : a * a + b * b = Nat.fib (2 * k + 1) := by
        have h := Nat.fib_add k k
        have hidx : k + k + 1 = 2 * k + 1 := by omega
        rw [hidx] at h
        dsimp [a, b]
        linarith
      have hc_eq : a * (2 * b - a) = Nat.fib (2 * k) := by
        have h := Nat.fib_add k (k + 1)
        have hidx : k + (k + 1) + 1 = 2 * k + 2 := by omega
        rw [hidx, Nat.fib_add_two (n := 2 * k), Nat.fib_add_two (n := k)] at h
        dsimp [a, b] at hd_eq ⊢
        have hmul : Nat.fib k * (2 * Nat.fib (k + 1) - Nat.fib k) + Nat.fib k * Nat.fib k =
            Nat.fib k * (2 * Nat.fib (k + 1) - Nat.fib k + Nat.fib k) := by ring
        have hsub : 2 * Nat.fib (k + 1) - Nat.fib k + Nat.fib k = 2 * Nat.fib (k + 1) := by omega
        rw [hsub] at hmul
        linarith
      by_cases heven : n % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hn_eq : 2 * k = n := by omega
        rw [hc_eq, hd_eq, hn_eq]
      · simp only [heven, ↓reduceIte]
        have hn_eq : 2 * k + 1 = n := by omega
        have hn1_eq : 2 * k + 2 = n + 1 := by omega
        rw [hc_eq, hd_eq, ← Nat.fib_add_two, hn_eq, hn1_eq]

private lemma fastFib_eq_fib {n : ℕ} (hn : n < 4096) : fastFib n = Nat.fib n := by
  dsimp [fastFib]
  rw [fibPairAux_spec 12 n (by omega)]

private def sumRangeAux (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, start, len => if len = 0 then 0 else f start
  | fuel + 1, start, len =>
      if len = 0 then 0
      else if len = 1 then f start
      else
        let half := len / 2
        sumRangeAux f fuel start half + sumRangeAux f fuel (start + half) (len - half)

private lemma sumRangeAux_spec (f : ℕ → ℕ) :
    ∀ (fuel start len : ℕ),
      len ≤ 2 ^ fuel → sumRangeAux f fuel start len = ∑ i ∈ Finset.Ico start (start + len), f i
  | 0, start, len, hlen => by
    simp only [pow_zero] at hlen
    unfold sumRangeAux
    by_cases h0 : len = 0
    · subst h0; simp
    · have h1 : len = 1 := by omega
      subst h1; simp
  | fuel + 1, start, len, hlen => by
    unfold sumRangeAux
    by_cases h0 : len = 0
    · subst h0; simp
    · by_cases h1 : len = 1
      · subst h1; simp
      · simp only [h0, h1, ↓reduceIte]
        have hhalf1 : len / 2 ≤ 2 ^ fuel := by rw [pow_succ'] at hlen; omega
        have hhalf2 : len - len / 2 ≤ 2 ^ fuel := by rw [pow_succ'] at hlen; omega
        rw [sumRangeAux_spec f fuel start (len / 2) hhalf1,
          sumRangeAux_spec f fuel (start + len / 2) (len - len / 2) hhalf2]
        have hend : start + len / 2 + (len - len / 2) = start + len := by omega
        rw [hend, ← Finset.sum_Ico_consecutive f (by omega : start ≤ start + len / 2)
          (by omega : start + len / 2 ≤ start + len)]

private def lookupGrid (rowsRev : List (List ℕ)) (m : ℕ) : ℕ :=
  let r := m / 37
  let c := m % 37
  let row := rowsRev.getD (rowsRev.length - 1 - r) []
  row.getD (36 - c) 0

private def stepSmallVal (rowsRev : List (List ℕ)) (rowRev : List ℕ) : ℕ :=
  let r := rowsRev.length
  let m := 37 * r + rowRev.length
  if m = 0 then 0
  else ((1 <<< m) - 1) -
    sumRangeAux
      (fun d ↦
        if d ∣ m then
          if d / 37 = r then rowRev.getD (rowRev.length - 1 - d % 37) 0
          else lookupGrid rowsRev d
        else 0)
      7 0 m

private def buildSmallRow37 (rowsRev : List (List ℕ)) : ℕ → List ℕ → List ℕ
  | 0, rowRev => rowRev
  | k + 1, rowRev => buildSmallRow37 rowsRev k (stepSmallVal rowsRev rowRev :: rowRev)

private def buildSmallRows3 : ℕ → List (List ℕ) → List (List ℕ)
  | 0, rowsRev => rowsRev
  | n + 1, rowsRev => buildSmallRows3 n (buildSmallRow37 rowsRev 37 [] :: rowsRev)

private def phiSmallGrid : List (List ℕ) :=
  buildSmallRows3 3 []

private lemma stepSmallVal_eq_nathansonTotient
    {rowsRev : List (List ℕ)} {rowRev : List ℕ}
    (hr : rowsRev.length < 3) (hc : rowRev.length < 37)
    (hrows : ∀ r < rowsRev.length, ∀ c < 37,
      (rowsRev.getD (rowsRev.length - 1 - r) []).getD (36 - c) 0 =
        nathansonTotient (37 * r + c))
    (hrow : ∀ c < rowRev.length,
      rowRev.getD (rowRev.length - 1 - c) 0 = nathansonTotient (37 * rowsRev.length + c)) :
    stepSmallVal rowsRev rowRev = nathansonTotient (37 * rowsRev.length + rowRev.length) := by
  unfold stepSmallVal
  dsimp only
  set r := rowsRev.length
  set m := 37 * r + rowRev.length
  by_cases hm0 : m = 0
  · simp [hm0, nathansonTotient_zero]
  · simp only [hm0, ↓reduceIte, Nat.one_shiftLeft]
    have hpos : 1 ≤ m := by omega
    have hsum := sum_divisors_nathansonTotient hpos
    rw [← Nat.insert_self_properDivisors hm0,
      Finset.sum_insert Nat.self_notMem_properDivisors] at hsum
    have hproper :
        sumRangeAux
          (fun d ↦
            if d ∣ m then
              if d / 37 = r then rowRev.getD (rowRev.length - 1 - d % 37) 0
              else lookupGrid rowsRev d
            else 0) 7 0 m =
          ∑ d ∈ m.properDivisors, nathansonTotient d := by
      rw [sumRangeAux_spec _ 7 0 m (by omega), zero_add]
      have hprop_eq : m.properDivisors = (Finset.range m).filter (· ∣ m) := by
        ext d
        simp only [Nat.mem_properDivisors, Finset.mem_filter, Finset.mem_range]
        tauto
      rw [hprop_eq, Finset.sum_filter, Finset.range_eq_Ico]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_lt : d < m := (Finset.mem_Ico.mp hd).2
      split_ifs with hdvd hdiv
      · have hmod_lt : d % 37 < rowRev.length := by omega
        have heq_d : 37 * r + d % 37 = d := by omega
        rw [hrow (d % 37) hmod_lt, heq_d]
      · have hr_lt : d / 37 < r := by omega
        have hc_lt : d % 37 < 37 := Nat.mod_lt d (by norm_num)
        have heq_d : 37 * (d / 37) + d % 37 = d := Nat.div_add_mod d 37
        dsimp [lookupGrid]
        rw [hrows (d / 37) hr_lt (d % 37) hc_lt, heq_d]
      · rfl
    rw [hproper]
    omega

private lemma buildSmallRow37_spec
    {rowsRev : List (List ℕ)} (hr : rowsRev.length < 3)
    (hrows : ∀ r < rowsRev.length, ∀ c < 37,
      (rowsRev.getD (rowsRev.length - 1 - r) []).getD (36 - c) 0 =
        nathansonTotient (37 * r + c)) :
    ∀ (k : ℕ) (rowRev : List ℕ),
      rowRev.length + k = 37 →
      (∀ c < rowRev.length,
        rowRev.getD (rowRev.length - 1 - c) 0 = nathansonTotient (37 * rowsRev.length + c)) →
      (buildSmallRow37 rowsRev k rowRev).length = 37 ∧
        ∀ c < 37,
          (buildSmallRow37 rowsRev k rowRev).getD (36 - c) 0 =
            nathansonTotient (37 * rowsRev.length + c)
  | 0, rowRev, hlen, hrow => by
    unfold buildSmallRow37
    refine ⟨hlen, fun c hc ↦ ?_⟩
    have hidx : 36 - c = rowRev.length - 1 - c := by omega
    rw [hidx]
    exact hrow c (by omega)
  | k + 1, rowRev, hlen, hrow => by
    unfold buildSmallRow37
    have hrow' :
        ∀ c < (stepSmallVal rowsRev rowRev :: rowRev).length,
          (stepSmallVal rowsRev rowRev :: rowRev).getD
            ((stepSmallVal rowsRev rowRev :: rowRev).length - 1 - c) 0 =
            nathansonTotient (37 * rowsRev.length + c) := by
      intro c hc
      simp only [List.length_cons] at hc ⊢
      by_cases hclt : c < rowRev.length
      · have hidx : rowRev.length + 1 - 1 - c = (rowRev.length - 1 - c) + 1 := by omega
        rw [hidx]
        simpa using hrow c hclt
      · have hceq : c = rowRev.length := by omega
        subst hceq
        have hidx : rowRev.length + 1 - 1 - rowRev.length = 0 := by omega
        rw [hidx]
        simpa using stepSmallVal_eq_nathansonTotient hr (by omega) hrows hrow
    exact buildSmallRow37_spec hr hrows k (stepSmallVal rowsRev rowRev :: rowRev)
      (by simp; omega) hrow'

private lemma buildSmallRows3_spec :
    ∀ (n : ℕ) (rowsRev : List (List ℕ)),
      rowsRev.length + n = 3 →
      (∀ r < rowsRev.length, ∀ c < 37,
        (rowsRev.getD (rowsRev.length - 1 - r) []).getD (36 - c) 0 =
          nathansonTotient (37 * r + c)) →
      (buildSmallRows3 n rowsRev).length = 3 ∧
        ∀ r < 3, ∀ c < 37,
          ((buildSmallRows3 n rowsRev).getD (2 - r) []).getD (36 - c) 0 =
            nathansonTotient (37 * r + c)
  | 0, rowsRev, hlen, hrows => by
    unfold buildSmallRows3
    refine ⟨hlen, fun r hr c hc ↦ ?_⟩
    have hidx : 2 - r = rowsRev.length - 1 - r := by omega
    rw [hidx]
    exact hrows r (by omega) c hc
  | n + 1, rowsRev, hlen, hrows => by
    unfold buildSmallRows3
    obtain ⟨_, hrow37⟩ := buildSmallRow37_spec (by omega) hrows 37 [] (by simp) (by simp)
    have hrows' :
        ∀ r < (buildSmallRow37 rowsRev 37 [] :: rowsRev).length, ∀ c < 37,
          ((buildSmallRow37 rowsRev 37 [] :: rowsRev).getD
            ((buildSmallRow37 rowsRev 37 [] :: rowsRev).length - 1 - r) []).getD (36 - c) 0 =
            nathansonTotient (37 * r + c) := by
      intro r hr c hc
      simp only [List.length_cons] at hr ⊢
      by_cases hrlt : r < rowsRev.length
      · have hidx : rowsRev.length + 1 - 1 - r = (rowsRev.length - 1 - r) + 1 := by omega
        rw [hidx]
        simpa using hrows r hrlt c hc
      · have hreq : r = rowsRev.length := by omega
        subst hreq
        have hidx : rowsRev.length + 1 - 1 - rowsRev.length = 0 := by omega
        rw [hidx]
        simpa using hrow37 c hc
    exact buildSmallRows3_spec n (buildSmallRow37 rowsRev 37 [] :: rowsRev)
      (by simp; omega) hrows'

private lemma lookupGrid_phiSmallGrid_eq_nathansonTotient {m : ℕ} (hm : m < 111) :
    lookupGrid phiSmallGrid m = nathansonTotient m := by
  dsimp [lookupGrid, phiSmallGrid]
  obtain ⟨hlen, hget⟩ := buildSmallRows3_spec 3 [] (by simp) (by simp)
  rw [hlen]
  have hr : m / 37 < 3 := by omega
  have hc : m % 37 < 37 := Nat.mod_lt m (by norm_num)
  have hidx : 3 - 1 - m / 37 = 2 - m / 37 := by omega
  rw [hidx, hget (m / 37) hr (m % 37) hc, Nat.div_add_mod]

private def stepModVal (rowsRev : List (List ℕ)) (rowRev : List ℕ) : ℕ :=
  let r := rowsRev.length
  let m := 37 * r + rowRev.length
  if m = 0 then 0
  else
    let base := if m < 16 then (1 <<< m) - 1 else 65535
    let properSum :=
      sumRangeAux
        (fun d ↦
          if d ∣ m then
            if d / 37 = r then rowRev.getD (rowRev.length - 1 - d % 37) 0
            else lookupGrid rowsRev d
          else 0)
        10 0 (m / 2 + 1)
    (base + 65536 * m - properSum) % 65536

private def buildModRow37 (rowsRev : List (List ℕ)) : ℕ → List ℕ → List ℕ
  | 0, rowRev => rowRev
  | k + 1, rowRev => buildModRow37 rowsRev k (stepModVal rowsRev rowRev :: rowRev)

private def buildModRows33 : ℕ → List (List ℕ) → List (List ℕ)
  | 0, rowsRev => rowsRev
  | n + 1, rowsRev => buildModRows33 n (buildModRow37 rowsRev 37 [] :: rowsRev)

private def phiModGrid : List (List ℕ) :=
  buildModRows33 33 []

private lemma stepModVal_eq_nathansonTotient_mod
    {rowsRev : List (List ℕ)} {rowRev : List ℕ}
    (hr : rowsRev.length < 33) (hc : rowRev.length < 37)
    (hrows : ∀ r < rowsRev.length, ∀ c < 37,
      (rowsRev.getD (rowsRev.length - 1 - r) []).getD (36 - c) 0 =
        nathansonTotient (37 * r + c) % 65536)
    (hrow : ∀ c < rowRev.length,
      rowRev.getD (rowRev.length - 1 - c) 0 =
        nathansonTotient (37 * rowsRev.length + c) % 65536) :
    stepModVal rowsRev rowRev =
      nathansonTotient (37 * rowsRev.length + rowRev.length) % 65536 := by
  unfold stepModVal
  dsimp only
  set r := rowsRev.length
  set m := 37 * r + rowRev.length
  by_cases hm0 : m = 0
  · simp [hm0, nathansonTotient_zero]
  · simp only [hm0, ↓reduceIte]
    have hpos : 1 ≤ m := by omega
    have hsum := sum_divisors_nathansonTotient hpos
    rw [← Nat.insert_self_properDivisors hm0,
      Finset.sum_insert Nat.self_notMem_properDivisors] at hsum
    have hproper_eq :
        sumRangeAux
          (fun d ↦
            if d ∣ m then
              if d / 37 = r then rowRev.getD (rowRev.length - 1 - d % 37) 0
              else lookupGrid rowsRev d
            else 0) 10 0 (m / 2 + 1) =
          ∑ d ∈ m.properDivisors, nathansonTotient d % 65536 := by
      rw [sumRangeAux_spec _ 10 0 (m / 2 + 1) (by omega), zero_add]
      have hprop_eq : m.properDivisors = (Finset.range (m / 2 + 1)).filter (· ∣ m) := by
        ext d
        simp only [Nat.mem_properDivisors, Finset.mem_filter, Finset.mem_range]
        refine ⟨fun ⟨hdvd, hlt⟩ ↦ ⟨?_, hdvd⟩, fun ⟨hlt, hdvd⟩ ↦ ⟨hdvd, by omega⟩⟩
        rcases hdvd with ⟨q, hq⟩
        rcases q with _ | _ | q'
        · simp at hq; omega
        · simp at hq; omega
        · have h2d : 2 * d ≤ m := by nlinarith
          omega
      rw [hprop_eq, Finset.sum_filter, Finset.range_eq_Ico]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_lt : d < m := by
        have := (Finset.mem_Ico.mp hd).2
        omega
      split_ifs with hdvd hdiv
      · have hmod_lt : d % 37 < rowRev.length := by omega
        have heq_d : 37 * r + d % 37 = d := by omega
        rw [hrow (d % 37) hmod_lt, heq_d]
      · have hr_lt : d / 37 < r := by omega
        have hc_lt : d % 37 < 37 := Nat.mod_lt d (by norm_num)
        have heq_d : 37 * (d / 37) + d % 37 = d := Nat.div_add_mod d 37
        dsimp [lookupGrid]
        rw [hrows (d / 37) hr_lt (d % 37) hc_lt, heq_d]
      · rfl
    have hproper_le : ∑ d ∈ m.properDivisors, nathansonTotient d % 65536 ≤ 65536 * m := by
      have hcard : m.properDivisors.card ≤ m := by
        have hsub : m.properDivisors ⊆ Finset.range m := fun d hd ↦
          Finset.mem_range.mpr (Nat.mem_properDivisors.mp hd).2
        simpa using Finset.card_le_card hsub
      calc ∑ d ∈ m.properDivisors, nathansonTotient d % 65536
          ≤ ∑ _d ∈ m.properDivisors, 65536 :=
            Finset.sum_le_sum fun d _ ↦ Nat.le_of_lt (Nat.mod_lt _ (by norm_num))
        _ = m.properDivisors.card * 65536 := by simp
        _ ≤ 65536 * m := by nlinarith
    have hbase_eq :
        (if m < 16 then (1 <<< m) - 1 else 65535) = (2 ^ m - 1) % 65536 := by
      split_ifs with hm16
      · rw [Nat.one_shiftLeft]
        have hlt2 : 2 ^ m < 2 ^ 16 := Nat.pow_lt_pow_right (by norm_num) hm16
        have hlt65 : 2 ^ m - 1 < 65536 := by omega
        exact (Nat.mod_eq_of_lt hlt65).symm
      · have hge16 : 16 ≤ m := by omega
        have hpow_eq : 2 ^ m = 65536 * 2 ^ (m - 16) := by
          have : m = 16 + (m - 16) := by omega
          conv_lhs => rw [this, pow_add]
          norm_num
        have hpow_pos : 1 ≤ 2 ^ (m - 16) := Nat.one_le_two_pow
        have hsub_eq : 2 ^ m - 1 = 65536 * (2 ^ (m - 16) - 1) + 65535 := by
          rw [hpow_eq]
          have : 65536 * 2 ^ (m - 16) = 65536 * (2 ^ (m - 16) - 1 + 1) := by
            congr 1; omega
          rw [this]
          ring_nf
          omega
        rw [hsub_eq, Nat.mul_add_mod]
    have hmod_sum :
        (nathansonTotient m + ∑ d ∈ m.properDivisors, nathansonTotient d % 65536) % 65536 =
          (2 ^ m - 1) % 65536 := by
      rw [← Nat.add_mod_mod, ← Finset.sum_nat_mod, Nat.add_mod_mod, hsum]
    rw [hproper_eq, hbase_eq]
    omega

private lemma buildModRow37_spec
    {rowsRev : List (List ℕ)} (hr : rowsRev.length < 33)
    (hrows : ∀ r < rowsRev.length, ∀ c < 37,
      (rowsRev.getD (rowsRev.length - 1 - r) []).getD (36 - c) 0 =
        nathansonTotient (37 * r + c) % 65536) :
    ∀ (k : ℕ) (rowRev : List ℕ),
      rowRev.length + k = 37 →
      (∀ c < rowRev.length,
        rowRev.getD (rowRev.length - 1 - c) 0 =
          nathansonTotient (37 * rowsRev.length + c) % 65536) →
      (buildModRow37 rowsRev k rowRev).length = 37 ∧
        ∀ c < 37,
          (buildModRow37 rowsRev k rowRev).getD (36 - c) 0 =
            nathansonTotient (37 * rowsRev.length + c) % 65536
  | 0, rowRev, hlen, hrow => by
    unfold buildModRow37
    refine ⟨hlen, fun c hc ↦ ?_⟩
    have hidx : 36 - c = rowRev.length - 1 - c := by omega
    rw [hidx]
    exact hrow c (by omega)
  | k + 1, rowRev, hlen, hrow => by
    unfold buildModRow37
    have hrow' :
        ∀ c < (stepModVal rowsRev rowRev :: rowRev).length,
          (stepModVal rowsRev rowRev :: rowRev).getD
            ((stepModVal rowsRev rowRev :: rowRev).length - 1 - c) 0 =
            nathansonTotient (37 * rowsRev.length + c) % 65536 := by
      intro c hc
      simp only [List.length_cons] at hc ⊢
      by_cases hclt : c < rowRev.length
      · have hidx : rowRev.length + 1 - 1 - c = (rowRev.length - 1 - c) + 1 := by omega
        rw [hidx]
        simpa using hrow c hclt
      · have hceq : c = rowRev.length := by omega
        subst hceq
        have hidx : rowRev.length + 1 - 1 - rowRev.length = 0 := by omega
        rw [hidx]
        simpa using stepModVal_eq_nathansonTotient_mod hr (by omega) hrows hrow
    exact buildModRow37_spec hr hrows k (stepModVal rowsRev rowRev :: rowRev)
      (by simp; omega) hrow'

private lemma buildModRows33_spec :
    ∀ (n : ℕ) (rowsRev : List (List ℕ)),
      rowsRev.length + n = 33 →
      (∀ r < rowsRev.length, ∀ c < 37,
        (rowsRev.getD (rowsRev.length - 1 - r) []).getD (36 - c) 0 =
          nathansonTotient (37 * r + c) % 65536) →
      (buildModRows33 n rowsRev).length = 33 ∧
        ∀ r < 33, ∀ c < 37,
          ((buildModRows33 n rowsRev).getD (32 - r) []).getD (36 - c) 0 =
            nathansonTotient (37 * r + c) % 65536
  | 0, rowsRev, hlen, hrows => by
    unfold buildModRows33
    refine ⟨hlen, fun r hr c hc ↦ ?_⟩
    have hidx : 32 - r = rowsRev.length - 1 - r := by omega
    rw [hidx]
    exact hrows r (by omega) c hc
  | n + 1, rowsRev, hlen, hrows => by
    unfold buildModRows33
    obtain ⟨_, hrow37⟩ := buildModRow37_spec (by omega) hrows 37 [] (by simp) (by simp)
    have hrows' :
        ∀ r < (buildModRow37 rowsRev 37 [] :: rowsRev).length, ∀ c < 37,
          ((buildModRow37 rowsRev 37 [] :: rowsRev).getD
            ((buildModRow37 rowsRev 37 [] :: rowsRev).length - 1 - r) []).getD (36 - c) 0 =
            nathansonTotient (37 * r + c) % 65536 := by
      intro r hr c hc
      simp only [List.length_cons] at hr ⊢
      by_cases hrlt : r < rowsRev.length
      · have hidx : rowsRev.length + 1 - 1 - r = (rowsRev.length - 1 - r) + 1 := by omega
        rw [hidx]
        simpa using hrows r hrlt c hc
      · have hreq : r = rowsRev.length := by omega
        subst hreq
        have hidx : rowsRev.length + 1 - 1 - rowsRev.length = 0 := by omega
        rw [hidx]
        simpa using hrow37 c hc
    exact buildModRows33_spec n (buildModRow37 rowsRev 37 [] :: rowsRev)
      (by simp; omega) hrows'

private lemma lookupGrid_phiModGrid_eq_nathansonTotient_mod {m : ℕ} (hm : m < 1221) :
    lookupGrid phiModGrid m = nathansonTotient m % 65536 := by
  dsimp [lookupGrid, phiModGrid]
  obtain ⟨hlen, hget⟩ := buildModRows33_spec 33 [] (by simp) (by simp)
  rw [hlen]
  have hr : m / 37 < 33 := by omega
  have hc : m % 37 < 37 := Nat.mod_lt m (by norm_num)
  have hidx : 33 - 1 - m / 37 = 32 - m / 37 := by omega
  rw [hidx, hget (m / 37) hr (m % 37) hc, Nat.div_add_mod]

private def fastLog2Aux : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, n =>
      let mid := lo + (1 <<< fuel)
      if n < 1 <<< mid then fastLog2Aux fuel lo n
      else fastLog2Aux fuel mid n

private def fastLog2 (n : ℕ) : ℕ :=
  fastLog2Aux 11 0 n

private lemma fastLog2Aux_spec :
    ∀ (fuel lo n : ℕ),
      1 <<< lo ≤ n → n < 1 <<< (lo + (1 <<< fuel)) →
      1 <<< fastLog2Aux fuel lo n ≤ n ∧ n < 1 <<< (fastLog2Aux fuel lo n + 1)
  | 0, lo, n, hlo, hhi => by
    unfold fastLog2Aux
    simp only [Nat.shiftLeft_zero] at hhi
    exact ⟨hlo, hhi⟩
  | fuel + 1, lo, n, hlo, hhi => by
    unfold fastLog2Aux
    dsimp only
    split_ifs with hlt
    · exact fastLog2Aux_spec fuel lo n hlo hlt
    · have hge : 1 <<< (lo + (1 <<< fuel)) ≤ n := Nat.not_lt.mp hlt
      have hhi' : n < 1 <<< (lo + (1 <<< fuel) + (1 <<< fuel)) := by
        have hidx : lo + (1 <<< fuel) + (1 <<< fuel) = lo + (1 <<< (fuel + 1)) := by
          simp only [Nat.one_shiftLeft, pow_succ']
          omega
        rwa [hidx]
      exact fastLog2Aux_spec fuel (lo + (1 <<< fuel)) n hge hhi'

private lemma fastLog2_eq_log2 {n : ℕ} (hpos : n ≠ 0) (hlt : n < 1 <<< 1220) :
    fastLog2 n = Nat.log2 n := by
  have h1 : 1 <<< 0 ≤ n := by simp; omega
  have h2 : n < 1 <<< (0 + (1 <<< 11)) := by
    have h1220 : 1220 ≤ 0 + (1 <<< 11) := by decide
    have hmono : ∀ {a b : ℕ}, a ≤ b → 1 <<< a ≤ 1 <<< b := by
      intro a b hab
      simp only [Nat.one_shiftLeft]
      exact Nat.pow_le_pow_right (by norm_num) hab
    exact lt_of_lt_of_le hlt (hmono h1220)
  obtain ⟨hlo, hhi⟩ := fastLog2Aux_spec 11 0 n h1 h2
  rw [Nat.one_shiftLeft] at hlo hhi
  exact ((Nat.log2_eq_iff hpos).mpr ⟨hlo, hhi⟩).symm

private def checkRange1300Mod (grid : List (List ℕ)) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, k =>
      decide (fastFib (12 * k) % 65536 ≠ lookupGrid grid (fastLog2 (fastFib (12 * k)) + 1)) &&
        checkRange1300Mod grid count (k + 1)

private lemma checkRange1300Mod_spec (grid : List (List ℕ)) :
    ∀ (count start : ℕ),
      checkRange1300Mod grid count start = true →
      ∀ k, start ≤ k → k < start + count →
        fastFib (12 * k) % 65536 ≠ lookupGrid grid (fastLog2 (fastFib (12 * k)) + 1)
  | 0, _, _, _, hk1, hk2 => by omega
  | count + 1, start, hchk, k, hk1, hk2 => by
    unfold checkRange1300Mod at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases heq : k = start
    · subst heq; exact hchk.1
    · exact checkRange1300Mod_spec grid count (start + 1) hchk.2 k (by omega) (by omega)

private def checkRow78 (grid : List (List ℕ)) (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, n =>
      decide (fastFib n ≠ lookupGrid grid m) && checkRow78 grid m count (n + 1)

private lemma checkRow78_spec (grid : List (List ℕ)) (m : ℕ) :
    ∀ (count start : ℕ),
      checkRow78 grid m count start = true →
      ∀ n, start ≤ n → n < start + count → fastFib n ≠ lookupGrid grid m
  | 0, _, _, _, hn1, hn2 => by omega
  | count + 1, start, hchk, n, hn1, hn2 => by
    unfold checkRow78 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases heq : n = start
    · subst heq; exact hchk.1
    · exact checkRow78_spec grid m count (start + 1) hchk.2 n (by omega) (by omega)

private def checkGrid78 (grid : List (List ℕ)) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, m =>
      checkRow78 grid m 120 0 && checkGrid78 grid count (m + 1)

private lemma checkGrid78_spec (grid : List (List ℕ)) :
    ∀ (count start : ℕ),
      checkGrid78 grid count start = true →
      ∀ m, start ≤ m → m < start + count → ∀ n < 120, fastFib n ≠ lookupGrid grid m
  | 0, _, _, _, hm1, hm2, _, _ => by omega
  | count + 1, start, hchk, m, hm1, hm2, n, hn => by
    unfold checkGrid78 at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases heq : m = start
    · subst heq
      exact checkRow78_spec grid m 120 0 hchk.1 n (by omega) hn
    · exact checkGrid78_spec grid count (start + 1) hchk.2 m (by omega) (by omega) n hn

private lemma fastFib_1752_lt : fastFib 1752 < 1 <<< 1220 := by decide

private lemma checkRange1300Mod_holds : checkRange1300Mod phiModGrid 140 7 = true := by decide

private lemma no_solution_of_m_ge_79 {n m : ℕ} (hm : 79 ≤ m) :
    Nat.fib n ≠ nathansonTotient m := by
  intro heq
  obtain ⟨k, hk7, hn_eq, _⟩ := exists_twelve_mul_of_fib_eq_nathansonTotient hm heq
  subst hn_eq
  have hk_le : k ≤ 146 := k_le_146_of_solution hm heq
  have hm_ge4 : 4 ≤ m := by omega
  have hphi_ge : 2 ^ (m - 1) ≤ nathansonTotient m := by
    have h1 := nathansonTotient_ge_two_pow_sub hm_ge4
    have h2 : 2 ^ (m - 1) ≤ 2 ^ m - 2 ^ (m - 2) := by
      have hm_eq : m = (m - 2) + 2 := by omega
      rw [hm_eq]
      simp only [Nat.add_sub_cancel]
      have hpow : 2 ^ (m - 2 + 2) = 4 * 2 ^ (m - 2) := by ring
      have hpow1 : 2 ^ (m - 2 + 2 - 1) = 2 * 2 ^ (m - 2) := by
        have : m - 2 + 2 - 1 = (m - 2) + 1 := by omega
        rw [this, pow_succ]
        ring
      omega
    omega
  have hphi_lt : nathansonTotient m < 2 ^ m := by
    have h1 := nathansonTotient_le_two_pow_sub_one (by omega : 1 ≤ m)
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hfib_pos : Nat.fib (12 * k) ≠ 0 := by
    have := nathansonTotient_pos (by omega : 1 ≤ m)
    omega
  have hlog2 : Nat.log2 (Nat.fib (12 * k)) = m - 1 := by
    rw [Nat.log2_eq_iff hfib_pos]
    refine ⟨?_, ?_⟩
    · omega
    · have : m - 1 + 1 = m := by omega
      rw [this]
      omega
  have hm_eq : m = Nat.log2 (Nat.fib (12 * k)) + 1 := by omega
  have hfib_lt_1220 : Nat.fib (12 * k) < 1 <<< 1220 := by
    have hfib_le : Nat.fib (12 * k) ≤ Nat.fib 1752 := Nat.fib_mono (by omega)
    have hfib_lt : fastFib 1752 < 1 <<< 1220 := fastFib_1752_lt
    rw [fastFib_eq_fib (by omega)] at hfib_lt
    exact lt_of_le_of_lt hfib_le hfib_lt
  have hm_lt_1221 : m < 1221 := by
    have hshift_lt : 2 ^ (m - 1) < 1 <<< 1220 :=
      lt_of_le_of_lt hphi_ge (lt_of_le_of_lt (heq ▸ le_rfl) hfib_lt_1220)
    by_contra hge
    have hmono : 1 <<< 1220 ≤ 2 ^ (m - 1) := by
      have hm_split : m - 1 = 200 * 6 + 20 + (m - 1221) := by omega
      have hpow_split : 2 ^ (m - 1) = (2 ^ 200) ^ 6 * 2 ^ 20 * 2 ^ (m - 1221) := by
        rw [hm_split, pow_add, pow_add, ← pow_mul]
      have hpos_tail : 1 ≤ 2 ^ (m - 1221) := Nat.one_le_two_pow
      have hdec : 1 <<< 1220 = (2 ^ 200) ^ 6 * 2 ^ 20 := by decide
      rw [hdec, hpow_split]
      exact Nat.le_mul_of_pos_right _ hpos_tail
    exact not_lt_of_ge hmono hshift_lt
  have hne := checkRange1300Mod_spec phiModGrid 140 7 checkRange1300Mod_holds k hk7 (by omega)
  rw [fastFib_eq_fib (by omega : 12 * k < 4096), fastLog2_eq_log2 hfib_pos hfib_lt_1220,
    ← hm_eq, lookupGrid_phiModGrid_eq_nathansonTotient_mod hm_lt_1221] at hne
  exact hne (congrArg (· % 65536) heq)

private lemma no_solution_of_three_le_m_le_78 {n m : ℕ} (hm3 : 3 ≤ m) (hm78 : m ≤ 78) :
    Nat.fib n ≠ nathansonTotient m := by
  intro heq
  have hphi_lt : nathansonTotient m < 2 ^ 78 := by
    have h1 := nathansonTotient_le_two_pow_sub_one (by omega : 1 ≤ m)
    have h2 : 2 ^ m ≤ 2 ^ 78 := Nat.pow_le_pow_right (by norm_num) hm78
    have h3 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hn_lt : n < 120 := by
    by_contra hge
    have h120 : 120 ≤ n := by omega
    have hfib_ge : Nat.fib 120 ≤ Nat.fib n := Nat.fib_mono h120
    have hbig : 2 ^ 78 < Nat.fib 120 := by decide
    omega
  have hcheck : checkGrid78 phiSmallGrid 76 3 = true := by decide
  have hne := checkGrid78_spec phiSmallGrid 76 3 hcheck m hm3 (by omega) n hn_lt
  rw [fastFib_eq_fib (by omega : n < 4096),
    lookupGrid_phiSmallGrid_eq_nathansonTotient (by omega : m < 111)] at hne
  exact hne heq

/-- **Theorem 1.2**: The Diophantine equation $F_n = \Phi(m)$ in positive integers
$(n, m) \in \mathbb{N}_{\ge 1}^2$ has the unique solutions $(n, m) = (1, 1)$, $(2, 1)$, and
$(3, 2)$. -/
theorem fib_eq_nathansonTotient_iff {n m : ℕ} (_hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nat.fib n = nathansonTotient m ↔
      (n = 1 ∧ m = 1) ∨ (n = 2 ∧ m = 1) ∨ (n = 3 ∧ m = 2) := by
  constructor
  · intro heq
    by_cases hm79 : 79 ≤ m
    · exact False.elim (no_solution_of_m_ge_79 hm79 heq)
    · by_cases hm3 : 3 ≤ m
      · exact False.elim (no_solution_of_three_le_m_le_78 hm3 (by omega) heq)
      · have hm12 : m = 1 ∨ m = 2 := by omega
        rcases hm12 with rfl | rfl
        · rw [nathansonTotient_one] at heq
          rcases n with _ | _ | _ | u
          · simp at heq
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · have hge : Nat.fib 3 ≤ Nat.fib (u + 3) := Nat.fib_mono (by omega)
            have hf3 : Nat.fib 3 = 2 := by decide
            linarith
        · rw [nathansonTotient_two] at heq
          rcases n with _ | _ | _ | _ | u
          · simp at heq
          · simp at heq
          · simp [Nat.fib_two] at heq
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · have hge : Nat.fib 4 ≤ Nat.fib (u + 4) := Nat.fib_mono (by omega)
            have hf4 : Nat.fib 4 = 3 := by decide
            linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [nathansonTotient_one]
    · simp [Nat.fib_two, nathansonTotient_one]
    · have hf3 : Nat.fib 3 = 2 := by decide
      rw [hf3, nathansonTotient_two]

/-- Equivalent form of **Theorem 1.2** requiring only $1 \le m$ (since
$\Phi(m) \ge 1$ automatically rules out $n = 0$ where $F_0 = 0$). -/
theorem fib_eq_nathansonTotient_iff_of_pos_right {n m : ℕ} (hm : 1 ≤ m) :
    Nat.fib n = nathansonTotient m ↔
      (n = 1 ∧ m = 1) ∨ (n = 2 ∧ m = 1) ∨ (n = 3 ∧ m = 2) := by
  constructor
  · intro heq
    have hn : 1 ≤ n := by
      rcases n with _ | n'
      · have hpos := nathansonTotient_pos hm
        simp at heq
        omega
      · omega
    exact (fib_eq_nathansonTotient_iff hn hm).mp heq
  · intro h
    have hn : 1 ≤ n := by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    exact (fib_eq_nathansonTotient_iff hn hm).mpr h

end Papers.arxiv_2606_24908
