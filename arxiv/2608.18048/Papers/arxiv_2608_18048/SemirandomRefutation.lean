module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_18048.InducedCertificates
public import Papers.arxiv_2608_18048.SemirandomKikuchiCert
public import Papers.arxiv_2608_18048.SemirandomPartition
public import Papers.arxiv_2608_18048.SpectralRefutation

/-!
# Sherali–Adams Refutation of Semirandom $k$-XOR (Theorem 4.2) and $k = 1$ Counterexample

This module formalizes Section 4.2 of `arXiv:2608.18048v1` under standard Lean axioms:

1. **Theorem 4.2**: `semirandom_xor_refutation_whp` proves
   that for any $k \ge 2$, any semirandom $k$-XOR instance with
   $|\mathcal{H}| \ge n^{k/2 + \delta}$, $5 n^{-\delta / 36} \le \gamma \le 1 / 2$, and
   $16384 k^4 \log^3 n \le \gamma^{1/18} n^{\delta / 18}$ is refuted to
   $|\tilde{\mathbb{E}}_D[\psi(x)]| \le 2 \gamma |\mathcal{H}|$ by an explicit
   $n$-independent Sherali–Adams locality bound `semirandomRefutationRoundsBound k γ δ`
   with failure probability at most $6\,n^{-2/3}$.
2. **Compiling $k = 1$ counterexample**: `exists_counterexample_semirandom_k_eq_one` shows that
   every $1$-XOR instance with $\pm 1$ signs has a true assignment achieving
   $\psi(x) = |\mathcal{H}|$, so Theorem 4.2 requires $k \ge 2$ (logged in `README.md`
   `## Formalization Notes`).

## Main declarations

- `semirandomRefutationRoundsBound`.
- `semirandom_xor_refutation_whp`.
- `exists_counterexample_semirandom_k_eq_one`.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`), Section 4 & Section 4.2,
  Theorem 4.2 (lines 490–492, 604–629).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset MeasureTheory ProbabilityTheory Cslib.BitString
open scoped BigOperators ENNReal NNReal

local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 3. Explicit $n$-Independent Sherali–Adams Round Bound and Theorem 4.2 -/

/-- Explicit $n$-independent Sherali–Adams locality bound $R = O_{\gamma, \delta, k}(1)$ for
Theorem 4.2, covering both even and odd $k \ge 2$. -/
@[expose] def semirandomRefutationRoundsBound (k : ℕ) (γ δ : ℝ) : ℕ :=
  let ℓ_even := max 1 ⌈(1 / 4 : ℝ) * (Real.log (25 / (2 * γ ^ 2)) / (((δ / 5) / 2) * Real.log 2) +
    2 * (k : ℝ) / (δ / 5))⌉₊
  let R_even := k * (os19SampleCount γ ℓ_even * ℓ_even + 2)
  let ℓ_ind := max 1 ⌈(1 / 4 : ℝ) *
    (Real.log (25 / (2 * (γ / 2) ^ 2)) / (((δ / 15) / 2) * Real.log 2) +
    2 * (k : ℝ) / (δ / 15))⌉₊
  let R_ind := k * (os19SampleCount (γ / 2) ℓ_ind * ℓ_ind + 2)
  let ℓ_kik := max 1 ⌈(1 / 4 : ℝ) * (Real.log (25 / (2 * ((γ / 2) ^ 2 / 2) ^ 2)) /
    (((δ / 9) / 2) * Real.log 2) + 2 * ((2 * k : ℕ) : ℝ) / (δ / 9))⌉₊
  let R_kik := max ((k - 1) * (os19SampleCount ((γ / 2) ^ 2 / 2) ℓ_kik * ℓ_kik + 2))
    (k * ⌈4 / (γ / 2) ^ 2⌉₊)
  max R_even (max R_ind (max R_kik k))

private lemma log_ind_odd_aux {n k : ℕ} {δ : ℝ} (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    (hlog_plain : 16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 18)) :
    4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) ^ ((δ / 3) / 20) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two_sr.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hlog_ge
  have hpow10 : (4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) ^ 10 ≤
      ((n : ℝ) ^ ((δ / 3) / 20)) ^ 10 := by
    have hL : (4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) ^ 10 =
        4 ^ 10 * (k : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 5 := by
      rw [mul_pow, show (Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) ^ 10 =
        ((Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) ^ 2) ^ 5 by ring,
        Real.sq_sqrt (by positivity)]; ring
    have hR : ((n : ℝ) ^ (δ / 18)) ^ 3 = ((n : ℝ) ^ ((δ / 3) / 20)) ^ 10 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast _ 10, ← Real.rpow_mul hn_pos.le]
      congr 1; push_cast; ring
    have hstep : 4 ^ 10 * (k : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 5 ≤
        (16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3) ^ 3 := by
      have hk7 : (2187 : ℝ) ≤ (k : ℝ) ^ 7 := by
        have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have := pow_le_pow_left₀ (by norm_num) hk_r 7; norm_num at this; exact this
      have hl4 : (1 / 16 : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) hlog_ge 4; norm_num at this; exact this
      have hkl7 : (1 : ℝ) ≤ (k : ℝ) ^ 7 * (Real.log (n : ℝ)) ^ 4 := by nlinarith
      have hconst : (4 : ℝ) ^ 10 ≤ (16384 : ℝ) ^ 3 := by norm_num
      have h1 : 4 ^ 10 * (k : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 5 ≤
          16384 ^ 3 * ((k : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 5) *
            ((k : ℝ) ^ 7 * (Real.log (n : ℝ)) ^ 4) := by
        have hnn : 0 ≤ (k : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 5 := by positivity
        calc 4 ^ 10 * (k : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 5
            = 4 ^ 10 * ((k : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 5) * 1 := by ring
          _ ≤ 16384 ^ 3 * ((k : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 5) *
              ((k : ℝ) ^ 7 * (Real.log (n : ℝ)) ^ 4) := by gcongr
      have h2 : 16384 ^ 3 * ((k : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 5) *
          ((k : ℝ) ^ 7 * (Real.log (n : ℝ)) ^ 4) =
          (16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3) ^ 3 := by ring
      exact h1.trans_eq h2
    exact (hL.le.trans hstep).trans
      ((pow_le_pow_left₀ (by positivity) hlog_plain 3).trans hR.le)
  by_contra hlt; push Not at hlt
  have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 10 ≠ 0)
  linarith

private lemma semirandom_heavy_coef {n : ℕ} {γ δ δ' : ℝ} (hn2 : 2 ≤ n) (hγ0 : 0 < γ)
    (hδ0 : 0 < δ) (hδ'_gt : (35 / 36 : ℝ) * δ < δ') (hγ_lb : 5 * (n : ℝ) ^ (-δ / 36) ≤ γ)
    (hn_d18 : (4 : ℝ) ≤ (n : ℝ) ^ (δ / 18)) :
    2 * (n : ℝ) ^ (-(δ' / 2)) + (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) ≤
      (n : ℝ) ^ (-(δ / 3)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hterm1 : 2 * (n : ℝ) ^ (-(δ' / 2)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(δ / 3)) := by
    have hexp1 : (n : ℝ) ^ (-(δ' / 2)) ≤ (n : ℝ) ^ (-(δ / 3)) * (n : ℝ) ^ (-(δ / 18)) := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hinv : (n : ℝ) ^ (-(δ / 18)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hn_pos.le]
      calc ((n : ℝ) ^ (δ / 18))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn_d18
        _ = 1 / 4 := by norm_num
    nlinarith [Real.rpow_nonneg hn_pos.le (-(δ / 3))]
  have hterm2 : (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(δ / 3)) := by
    have h3γ : 3 / γ ≤ (3 / 5 : ℝ) * (n : ℝ) ^ (δ / 36) := by
      rw [div_le_iff₀ hγ0]
      have hmul := mul_le_mul_of_nonneg_right hγ_lb (Real.rpow_nonneg hn_pos.le (δ / 36))
      rw [mul_assoc, ← Real.rpow_add hn_pos, show -δ / 36 + δ / 36 = 0 by ring, Real.rpow_zero,
        mul_one] at hmul
      linarith
    have hpow' : (n : ℝ) ^ (δ / 36) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) ≤
        (n : ℝ) ^ (-(δ / 3)) * (n : ℝ) ^ (-(δ / 18)) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hinv : (n : ℝ) ^ (-(δ / 18)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hn_pos.le]
      calc ((n : ℝ) ^ (δ / 18))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn_d18
        _ = 1 / 4 := by norm_num
    calc (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ)
        ≤ ((3 / 5 : ℝ) * (n : ℝ) ^ (δ / 36)) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) :=
          mul_le_mul_of_nonneg_right h3γ (by positivity)
      _ = (3 / 5 : ℝ) * ((n : ℝ) ^ (δ / 36) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ)) := by ring
      _ ≤ (3 / 5 : ℝ) * ((n : ℝ) ^ (-(δ / 3)) * (n : ℝ) ^ (-(δ / 18))) :=
          mul_le_mul_of_nonneg_left hpow' (by norm_num)
      _ ≤ (3 / 5 : ℝ) * ((n : ℝ) ^ (-(δ / 3)) * (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity))
            (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(δ / 3)) := by
          nlinarith [Real.rpow_nonneg hn_pos.le (-(δ / 3))]
  linarith

private lemma semirandom_refute_ind_piece {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {H H_sub : Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ} {γ δ : ℝ}
    (hk2 : 2 ≤ k) (hn2 : 2 ≤ n) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ)
    (hsub : H_sub ⊆ H) (hSR : IsSemirandomKXOR P_meas H b)
    (hγ_ind_odd : (n : ℝ) ^ (-(δ / 3) / 2) ≤ γ / 2)
    (hlog_ind_odd : 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) ^ ((δ / 3) / 20))
    (hscale_ind_odd : 5 / (2 * (γ / 2)) ≤ (n : ℝ) ^ (((δ / 3) / 5) / 2))
    (hδ_ind_lt : (5 / 2 : ℝ) * (n : ℝ) ^ (-((δ / 3) / 5)) < γ / 2)
    (φ : InducedTwoXOR H_sub)
    (hnd : ∀ S T : List (Fin n), (S, T) ∈ φ.pairs → (T, S) ∉ φ.pairs)
    (hvc : (φ.vars.card : ℝ) ≤ (n : ℝ) ^ (-(δ / 3)) * (H_sub.card : ℝ)) :
    P_meas.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
      IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
        |pseudoExpect D (xorPoly H_sub (b ω))| ≤ γ * (H_sub.card : ℝ)} ≤
    (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
  obtain ⟨keep, htail⟩ := exists_induced_spectral_certificate_whp_of_no_double_edges
    (by omega) hn2 φ (isSemirandomKXOR_subset hsub hSR) (by positivity) hnd hvc
    hγ_ind_odd hlog_ind_odd
  have hs : {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
      IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
        |pseudoExpect D (xorPoly H_sub (b ω))| ≤ γ * (H_sub.card : ℝ)} ⊆
      {ω | ¬ ∀ U ∈ H_sub, b ω U = 1 ∨ b ω U = -1} ∪
      {ω | ¬ IsInducedSpectralCertificateAt φ (b ω) (γ / 2) ((δ / 3) / 5) keep} := by
    intro ω hω
    by_cases hsigns : ∀ U ∈ H_sub, b ω U = 1 ∨ b ω U = -1
    · right; intro hcert; apply hω; intro D hD
      have hb_abs : ∀ U ∈ H_sub, |b ω U| ≤ 1 :=
        fun U hU ↦ by rcases hsigns U hU with h | h <;> simp [h]
      have hA_int := exists_int_zeroPadSubmatrix_inducedAdjMatrix_apply φ hsigns keep
      have hL1 : matrixL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) ≤
        2 * (n : ℝ) ^ k :=
        (matrixL1Norm_zeroPadSubmatrix_le keep _).trans
          ((matrixL1Norm_inducedAdjMatrix_le φ hb_abs).trans
            (mul_le_mul_of_nonneg_left (by
              have hcard : H_sub.card ≤ n ^ k := by
                simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ H_sub
              exact_mod_cast hcard) (by norm_num)))
      have hloc_le : inducedRefutationRounds φ (b ω) keep (γ / 2) ≤
          semirandomRefutationRoundsBound k γ δ := by
        have h1 := os19PosLocality_le_const_of_int hn2
          (IsSymm_zeroPadSubmatrix keep (inducedAdjMatrix_isSymm φ (b ω)))
          hA_int (by positivity) hL1
          ((isInducedSpectralCertificateAt_def φ (b ω) (γ / 2) ((δ / 3) / 5) keep).mp hcert).2
          (by positivity) (by linarith) hscale_ind_odd
        rw [show (δ / 3) / 5 = δ / 15 by ring] at h1
        exact (Nat.mul_le_mul_left k h1).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      have hres := refute_of_induced_spectral_certificate hb_abs (by positivity) hcert hδ_ind_lt
        (hD.of_le hloc_le)
      linarith
    · exact Or.inl hsigns
  have h0 : P_meas.real {ω | ¬ ∀ U ∈ H_sub, b ω U = 1 ∨ b ω U = -1} = 0 := by
    have h' : P_meas {ω | ¬ ∀ U ∈ H_sub, b ω U = 1 ∨ b ω U = -1} = 0 :=
      ae_iff.mp ((Filter.eventually_all_finset H_sub).mpr fun U hU ↦
        hSR.ae_eq_one_or_neg_one (hsub hU))
    rw [measureReal_def, h', ENNReal.toReal_zero]
  exact (measureReal_mono hs).trans
    ((measureReal_union_le _ _).trans (by rw [h0, zero_add]; exact htail))

private lemma semirandom_refute_Q_piece {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} [NeZero k]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {H H_rem1 H_rem2 H_Q : Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ}
    {γ δ δ' : ℝ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ)
    (hH : (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H.card : ℝ))
    (hγ_lb : 5 * (n : ℝ) ^ (-δ / 36) ≤ γ)
    (hlog : 16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤
      γ ^ ((1 : ℝ) / 18) * (n : ℝ) ^ (δ / 18))
    (hn_d18 : (10 : ℝ) ≤ (n : ℝ) ^ (δ / 18))
    (hδ'_gt : (35 / 36 : ℝ) * δ < δ') (hδ'_pos : 0 < δ')
    (hnd'_eq : (n : ℝ) ^ δ' = (γ / 3) * (n : ℝ) ^ δ)
    (hsub_Q : H_Q ⊆ H) (hsub_Q_rem2 : H_Q ⊆ H_rem2) (hsub_Q_rem1 : H_Q ⊆ H_rem1)
    (hrem_L : ∀ p ∈ (Finset.univ : Finset ((Fin ((k - 1) / 2) → Fin n) × Fin n)),
      ((H_rem1.filter fun U ↦ ((joinOddTupleEquiv hk_odd).symm U).1 = p.1 ∧
          ((joinOddTupleEquiv hk_odd).symm U).2.2 = p.2).card : ℝ) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (δ' / 2))
    (hrem_R : ∀ p ∈ (Finset.univ : Finset ((Fin ((k - 1) / 2) → Fin n) × Fin n)),
      ((H_rem2.filter fun U ↦ ((joinOddTupleEquiv hk_odd).symm U).2.1 = p.1 ∧
          ((joinOddTupleEquiv hk_odd).symm U).2.2 = p.2).card : ℝ) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (δ' / 2))
    (hrem_P : ∀ p ∈ (Finset.univ :
        Finset ((Fin ((k - 1) / 2) → Fin n) × (Fin ((k - 1) / 2) → Fin n))),
      ((H_Q.filter fun U ↦ (((joinOddTupleEquiv hk_odd).symm U).1,
          ((joinOddTupleEquiv hk_odd).symm U).2.1) = p).card : ℝ) ≤ (n : ℝ) ^ (δ' / 2))
    (hSR : IsSemirandomKXOR P_meas H b)
    (hsm : (γ / 3) * (H.card : ℝ) < (H_Q.card : ℝ)) :
    P_meas.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
      IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
        |pseudoExpect D (xorPoly H_Q (b ω))| ≤
          max ((γ / 3) * (H.card : ℝ)) (γ * (H_Q.card : ℝ))} ≤
    1 / (n : ℝ) ^ 2 + (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 24) +
      1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hHQ_ge : (n : ℝ) ^ ((k : ℝ) / 2 + δ') ≤ (H_Q.card : ℝ) := by
    rw [Real.rpow_add hn_pos, hnd'_eq]
    have h1 : (γ / 3) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H_Q.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ γ / 3)
      linarith
    rw [Real.rpow_add hn_pos] at h1; linarith
  have hn_le_HQ : n ≤ H_Q.card := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ ((k : ℝ) / 2 + δ') := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    exact_mod_cast (h1.trans hHQ_ge)
  obtain ⟨P_reg⟩ := exists_regularPartition (by omega) H_Q (Or.inr hn_le_HQ)
  have hdeg1_Q : ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
      ((H_Q.filter fun U ↦ (∃ T, U = joinOddTuple S T i) ∨
        (∃ T, U = joinOddTuple T S i)).card : ℝ) ≤
        (n : ℝ) ^ (δ' / 2) := by
    intro S i
    have hsub_u : (H_Q.filter fun U ↦ (∃ T, U = joinOddTuple S T i) ∨
      (∃ T, U = joinOddTuple T S i)) ⊆
        (H_rem1.filter fun U ↦ ((joinOddTupleEquiv hk_odd).symm U).1 = S ∧
            ((joinOddTupleEquiv hk_odd).symm U).2.2 = i) ∪
        (H_rem2.filter fun U ↦ ((joinOddTupleEquiv hk_odd).symm U).2.1 = S ∧
            ((joinOddTupleEquiv hk_odd).symm U).2.2 = i) := by
      intro U hU
      obtain ⟨hUQ, h1 | h2⟩ := Finset.mem_filter.mp hU
      · obtain ⟨T, rfl⟩ := h1
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsub_Q_rem1 hUQ, ?_⟩)
        simp only [← joinOddTupleEquiv_apply hk_odd, Equiv.symm_apply_apply, and_self]
      · obtain ⟨T, rfl⟩ := h2
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsub_Q_rem2 hUQ, ?_⟩)
        simp only [← joinOddTupleEquiv_apply hk_odd, Equiv.symm_apply_apply, and_self]
    have hle_nat := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    have hle_r : ((H_Q.filter fun U ↦ (∃ T, U = joinOddTuple S T i) ∨
      (∃ T, U = joinOddTuple T S i)).card : ℝ) ≤
        ((H_rem1.filter fun U ↦ ((joinOddTupleEquiv hk_odd).symm U).1 = S ∧
            ((joinOddTupleEquiv hk_odd).symm U).2.2 = i).card : ℝ) +
        ((H_rem2.filter fun U ↦ ((joinOddTupleEquiv hk_odd).symm U).2.1 = S ∧
            ((joinOddTupleEquiv hk_odd).symm U).2.2 = i).card : ℝ) := by exact_mod_cast hle_nat
    linarith [hrem_L (S, i) (Finset.mem_univ _), hrem_R (S, i) (Finset.mem_univ _)]
  have hdeg2_Q : ∀ (S₁ T₁ : Fin ((k - 1) / 2) → Fin n),
      ((H_Q.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple S₁ T₁ i).card : ℝ) ≤
        (n : ℝ) ^ (δ' / 2) := by
    intro S₁ T₁
    have hsub_u : (H_Q.filter fun U ↦ ∃ i : Fin n, U = joinOddTuple S₁ T₁ i) ⊆
        (H_Q.filter fun U ↦ (((joinOddTupleEquiv hk_odd).symm U).1,
          ((joinOddTupleEquiv hk_odd).symm U).2.1) = (S₁, T₁)) := by
      intro U hU
      obtain ⟨hUQ, i, rfl⟩ := Finset.mem_filter.mp hU
      exact Finset.mem_filter.mpr ⟨hUQ, by
        simp only [← joinOddTupleEquiv_apply hk_odd, Equiv.symm_apply_apply]⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub_u)).trans (hrem_P (S₁, T₁) (Finset.mem_univ _))
  have hγ_Q : Real.sqrt 60 * (n : ℝ) ^ (-δ' / 4) ≤ γ / 2 := by
    have hsq : (2 * Real.sqrt 60) ^ 2 ≤ (5 * (n : ℝ) ^ (31 * δ / 144)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow,
        ← Real.rpow_natCast ((n : ℝ) ^ (31 * δ / 144)) 2, ← Real.rpow_mul hn_pos.le]
      have hge : (n : ℝ) ^ (δ / 18) ≤ (n : ℝ) ^ (31 * δ / 144 * (2 : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
      nlinarith
    have hlin : 2 * Real.sqrt 60 ≤ 5 * (n : ℝ) ^ (31 * δ / 144) := by
      nlinarith [Real.sqrt_nonneg 60, Real.rpow_nonneg hn_pos.le (31 * δ / 144)]
    have hmul := mul_le_mul_of_nonneg_right hlin (Real.rpow_nonneg hn_pos.le (-35 * δ / 144))
    rw [mul_assoc 5, ← Real.rpow_add hn_pos,
      show 31 * δ / 144 + -35 * δ / 144 = -δ / 36 by ring] at hmul
    have hpow : (n : ℝ) ^ (-δ' / 4) ≤ (n : ℝ) ^ (-35 * δ / 144) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h1 : 2 * Real.sqrt 60 * (n : ℝ) ^ (-δ' / 4) ≤ 5 * (n : ℝ) ^ (-δ / 36) :=
      (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hmul
    linarith
  have hlog_Q : 8192 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ' / 18) := by
    have h3_lt : (3 : ℝ) ^ ((1 : ℝ) / 18) ≤ 2 := by
      have h1 : ((3 : ℝ) ^ ((1 : ℝ) / 18)) ^ 18 ≤ (2 : ℝ) ^ 18 := by
        rw [← Real.rpow_natCast _ 18, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 18 ≠ 0)
      linarith
    have hmul : (n : ℝ) ^ (δ' / 18) = ((γ / 3) ^ ((1 : ℝ) / 18)) * (n : ℝ) ^ (δ / 18) := by
      rw [show δ' / 18 = δ' * (1 / 18 : ℝ) by ring, Real.rpow_mul hn_pos.le, hnd'_eq,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le]
      congr 2; ring
    have hdiv3 : (γ / 3) ^ ((1 : ℝ) / 18) = γ ^ ((1 : ℝ) / 18) / 3 ^ ((1 : ℝ) / 18) :=
      Real.div_rpow hγ0.le (by norm_num) _
    rw [hmul, hdiv3]
    have h2le : 8192 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 * (3 : ℝ) ^ ((1 : ℝ) / 18) ≤
        16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 := by
      have hnn : 0 ≤ (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 := by positivity
      nlinarith
    have hfin := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ ((1 : ℝ) / 18))).mpr
      (h2le.trans hlog)
    simpa [div_mul_eq_mul_div] using hfin
  obtain ⟨keep, htail⟩ := exists_semirandom_spectral_certificate_whp_quarter hk_odd hk3 hn2
    P_reg (isSemirandomKXOR_subset hsub_Q hSR) hδ'_pos hHQ_ge hdeg1_Q hdeg2_Q hγ_Q hlog_Q
  have hs : {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
        IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
          |pseudoExpect D (xorPoly H_Q (b ω))| ≤
            max ((γ / 3) * (H.card : ℝ)) (γ * (H_Q.card : ℝ))} ⊆
      {ω | ¬ ∀ U ∈ H_Q, b ω U = 1 ∨ b ω U = -1} ∪
      {ω | ¬ IsGammaDeltaSpectralCertificateAt H_Q P_reg (b ω) (γ / 2) (δ' / 4) keep} := by
    intro ω hω
    by_cases hsigns : ∀ U ∈ H_Q, b ω U = 1 ∨ b ω U = -1
    · right; intro hcert; apply hω; intro D hD
      have hHcard_Q : 4 * (n : ℝ) / (γ / 2) ^ 2 ≤ (H_Q.card : ℝ) := by
        have h1 : 4 * (n : ℝ) / (γ / 2) ^ 2 = 16 * (n : ℝ) / γ ^ 2 := by ring
        rw [h1, div_le_iff₀ (pow_pos hγ0 2)]
        have hγ3 : 125 * (n : ℝ) ^ (-δ / 12) ≤ γ ^ 3 := by
          have := pow_le_pow_left₀ (by positivity) hγ_lb 3
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-δ / 36)) 3,
            ← Real.rpow_mul hn_pos.le] at this
          have hrew : -δ / 36 * (3 : ℕ) = -δ / 12 := by push_cast; ring
          rw [hrew] at this; linarith
        have hmul : (γ / 3) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) * γ ^ 2 =
            (1 / 3 : ℝ) * γ ^ 3 * (n : ℝ) ^ ((k : ℝ) / 2 + δ) := by ring
        have hpow : (n : ℝ) ^ (1 : ℝ) ≤
          (n : ℝ) ^ (-δ / 12) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) := by
          rw [← Real.rpow_add hn_pos]
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
          linarith
        have h2 : 16 * (n : ℝ) ≤ (γ / 3) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) * γ ^ 2 := by
          rw [hmul]
          calc 16 * (n : ℝ) = 16 * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ ≤ 16 * ((n : ℝ) ^ (-δ / 12) * (n : ℝ) ^ ((k : ℝ) / 2 + δ)) := by gcongr
            _ ≤ (1 / 3 : ℝ) * (125 * (n : ℝ) ^ (-δ / 12)) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) := by
                rw [show (1 / 3 : ℝ) * (125 * (n : ℝ) ^ (-δ / 12)) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) =
                  (125 / 3 : ℝ) * ((n : ℝ) ^ (-δ / 12) * (n : ℝ) ^ ((k : ℝ) / 2 + δ)) by ring]
                gcongr; norm_num
            _ ≤ (1 / 3 : ℝ) * γ ^ 3 * (n : ℝ) ^ ((k : ℝ) / 2 + δ) := by gcongr
        have h3 : (γ / 3) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H_Q.card : ℝ) := by
          have := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ γ / 3); linarith
        exact h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg γ))
      have hscale_Q : 5 / (2 * ((γ / 2) ^ 2 / 2)) ≤ (n : ℝ) ^ (((δ' / 4) / 2) / 2) := by
        have h1 : 5 / (2 * ((γ / 2) ^ 2 / 2)) = 20 / γ ^ 2 := by ring
        rw [h1]
        have h2 : 20 / γ ^ 2 ≤ (4 / 5 : ℝ) * (n : ℝ) ^ (δ / 18) := by
          rw [div_le_iff₀ (pow_pos hγ0 2)]
          have hγ2 : 25 * (n : ℝ) ^ (-δ / 18) ≤ γ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hγ_lb 2
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-δ / 36)) 2,
              ← Real.rpow_mul hn_pos.le] at this
            have hrew : -δ / 36 * (2 : ℕ) = -δ / 18 := by push_cast; ring
            rw [hrew] at this; linarith
          have hmul := mul_le_mul_of_nonneg_right hγ2 (Real.rpow_nonneg hn_pos.le (δ / 18))
          rw [mul_assoc, ← Real.rpow_add hn_pos, show -δ / 18 + δ / 18 = 0 by ring,
            Real.rpow_zero, mul_one] at hmul
          linarith
        have h3 : (n : ℝ) ^ (δ / 18) ≤ (n : ℝ) ^ (((δ' / 4) / 2) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (δ / 18) by positivity]
      have hδ_Q_lt : 5 * (n : ℝ) ^ (-(δ' / 4) / 2) < (γ / 2) ^ 2 := by
        have h1 : (n : ℝ) ^ (-(δ' / 4) / 2) ≤
          (n : ℝ) ^ (-δ' / 16) * (n : ℝ) ^ (-δ' / 16) := by
          rw [← Real.rpow_add hn_pos]; exact le_of_eq (by congr 1; ring)
        have hlt1 : (n : ℝ) ^ (-δ' / 16) < 1 := by
          rw [show -δ' / 16 = -(δ' / 16) by ring, Real.rpow_neg hn_pos.le]
          exact inv_lt_one_of_one_lt₀
            (Real.one_lt_rpow (by exact_mod_cast hn2) (by positivity))
        have hinv : (20 / γ ^ 2) * (n : ℝ) ^ (-δ' / 16) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hscale_Q (Real.rpow_nonneg hn_pos.le (-δ' / 16))
          rw [show 5 / (2 * ((γ / 2) ^ 2 / 2)) = 20 / γ ^ 2 by ring, ← Real.rpow_add hn_pos,
            show ((δ' / 4) / 2) / 2 + -δ' / 16 = 0 by ring, Real.rpow_zero] at this
          exact this
        have hlt2 : (20 / γ ^ 2) * (n : ℝ) ^ (-(δ' / 4) / 2) < 1 := by
          calc (20 / γ ^ 2) * (n : ℝ) ^ (-(δ' / 4) / 2)
              ≤ (20 / γ ^ 2) * ((n : ℝ) ^ (-δ' / 16) * (n : ℝ) ^ (-δ' / 16)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ((20 / γ ^ 2) * (n : ℝ) ^ (-δ' / 16)) * (n : ℝ) ^ (-δ' / 16) := by ring
            _ ≤ 1 * (n : ℝ) ^ (-δ' / 16) := mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = (n : ℝ) ^ (-δ' / 16) := one_mul _
            _ < 1 := hlt1
        have := mul_lt_mul_of_pos_right hlt2 (pow_pos hγ0 2)
        field_simp [hγ0.ne'] at this ⊢; linarith
      have hloc_le : semirandomOddRefutationRounds hk_odd H_Q P_reg (b ω) keep (γ / 2) ≤
          semirandomRefutationRoundsBound k γ δ := by
        let A_Q := Matrix.reindex (pairIdxEquivTuple hk_odd) (pairIdxEquivTuple hk_odd)
          (zeroPadSubmatrix keep (partKikuchiMatrix H_Q P_reg (b ω)))
        have hAQ_symm : A_Q.IsSymm :=
          isSymm_reindex _ (IsSymm_zeroPadSubmatrix keep
            (partKikuchiMatrix_isSymm H_Q P_reg (b ω)))
        have hAQ_int : ∀ u v, ∃ z : ℤ, A_Q u v = (z : ℝ) := fun u v ↦
          exists_int_zeroPadSubmatrix_partKikuchiMatrix_apply P_reg hsigns keep _ _
        have hb_abs : ∀ U ∈ H_Q, |b ω U| ≤ 1 :=
          fun U hU ↦ by rcases hsigns U hU with h | h <;> simp [h]
        have hL1_Q : matrixL1Norm A_Q ≤ 2 * (n : ℝ) ^ (2 * k) := by
          rw [matrixL1Norm_reindex]
          refine (matrixL1Norm_zeroPadSubmatrix_le keep _).trans
            ((matrixL1Norm_partKikuchiMatrix_le hk_odd P_reg hb_abs).trans ?_)
          have hparts_le :
              (∑ i : Fin n, ∑ j : Fin (P_reg.numParts i),
                ((P_reg.part i j).card : ℝ) * (((P_reg.part i j).card : ℝ) - 1)) ≤
              (H_Q.card : ℝ) ^ 2 := by
            have hsum_c : (∑ i : Fin n, ∑ j : Fin (P_reg.numParts i),
              ((P_reg.part i j).card : ℝ)) =
                (H_Q.card : ℝ) := by
              have hnat : (∑ i : Fin n, ∑ j : Fin (P_reg.numParts i), (P_reg.part i j).card) =
                H_Q.card := by
                simp_rw [P_reg.sum_card_parts, sum_card_lastCoordSlice]
              exact_mod_cast hnat
            calc _ ≤ ∑ i : Fin n, ∑ j : Fin (P_reg.numParts i),
                    (H_Q.card : ℝ) * ((P_reg.part i j).card : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                    have hle : ((P_reg.part i j).card : ℝ) ≤ (H_Q.card : ℝ) := by
                      exact_mod_cast Finset.card_le_card (P_reg.part_subset i j)
                    nlinarith [show (0 : ℝ) ≤
                      ((P_reg.part i j).card : ℝ) from Nat.cast_nonneg _]
              _ = (H_Q.card : ℝ) * (∑ i : Fin n, ∑ j : Fin (P_reg.numParts i),
                ((P_reg.part i j).card : ℝ)) := by
                  simp_rw [← Finset.mul_sum]
              _ = (H_Q.card : ℝ) ^ 2 := by rw [hsum_c, sq]
          have hcard_nk : (H_Q.card : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * k) := by
            have hc : H_Q.card ≤ n ^ k := by
              simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ H_Q
            have hcr : (H_Q.card : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hc
            calc (H_Q.card : ℝ) ^ 2 ≤ ((n : ℝ) ^ k) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hcr 2
              _ = (n : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
          linarith
        have hρ_Q : realMatrixSpectralRadius (normWalkMatrix A_Q) ≤ (n : ℝ) ^ (-(δ / 9)) := by
          rw [show A_Q = Matrix.reindex (pairIdxEquivTuple hk_odd) (pairIdxEquivTuple hk_odd)
              (zeroPadSubmatrix keep (partKikuchiMatrix H_Q P_reg (b ω))) from rfl,
            normWalkMatrix_reindex, realMatrixSpectralRadius_reindex]
          exact ((isGammaDeltaSpectralCertificateAt_def H_Q P_reg (b ω) (γ / 2) (δ' / 4)
            keep).mp hcert).2.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
        have hscale_Q9 : 5 / (2 * ((γ / 2) ^ 2 / 2)) ≤ (n : ℝ) ^ ((δ / 9) / 2) := by
          have h1 : 5 / (2 * ((γ / 2) ^ 2 / 2)) = 20 / γ ^ 2 := by ring
          rw [h1]
          have h2 : 20 / γ ^ 2 ≤ (4 / 5 : ℝ) * (n : ℝ) ^ (δ / 18) := by
            rw [div_le_iff₀ (pow_pos hγ0 2)]
            have hγ2 : 25 * (n : ℝ) ^ (-δ / 18) ≤ γ ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hγ_lb 2
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-δ / 36)) 2,
                ← Real.rpow_mul hn_pos.le] at this
              have hrew : -δ / 36 * (2 : ℕ) = -δ / 18 := by push_cast; ring
              rw [hrew] at this; linarith
            have hmul := mul_le_mul_of_nonneg_right hγ2 (Real.rpow_nonneg hn_pos.le (δ / 18))
            rw [mul_assoc, ← Real.rpow_add hn_pos, show -δ / 18 + δ / 18 = 0 by ring,
              Real.rpow_zero, mul_one] at hmul
            linarith
          have h3 : (n : ℝ) ^ (δ / 18) = (n : ℝ) ^ ((δ / 9) / 2) := by congr 1; ring
          linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (δ / 18) by positivity]
        have hpos_le := os19PosLocality_le_const_of_int hn2 hAQ_symm hAQ_int (by positivity)
          hL1_Q hρ_Q (by positivity) (by nlinarith) hscale_Q9
        have hmax_le : semirandomOddRefutationRounds hk_odd H_Q P_reg (b ω) keep (γ / 2) ≤
            max ((k - 1) * (os19SampleCount ((γ / 2) ^ 2 / 2)
                (max 1 ⌈(1 / 4 : ℝ) * (Real.log (25 / (2 * ((γ / 2) ^ 2 / 2) ^ 2)) /
                  (((δ / 9) / 2) * Real.log 2) + 2 * ((2 * k : ℕ) : ℝ) / (δ / 9))⌉₊) *
                (max 1 ⌈(1 / 4 : ℝ) * (Real.log (25 / (2 * ((γ / 2) ^ 2 / 2) ^ 2)) /
                  (((δ / 9) / 2) * Real.log 2) + 2 * ((2 * k : ℕ) : ℝ) / (δ / 9))⌉₊) + 2))
              (k * ⌈4 / (γ / 2) ^ 2⌉₊) :=
          max_le_max_right _ (Nat.mul_le_mul_left (k - 1) hpos_le)
        exact hmax_le.trans ((le_max_left _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      have hres := semirandom_odd_xor_refutation_of_certificate hk_odd (by omega) hsigns
        (by positivity) (by linarith) hHcard_Q hcert hδ_Q_lt (hD.of_le hloc_le)
      exact (hres.trans_eq (by ring)).trans (le_max_right _ _)
    · exact Or.inl hsigns
  have h0 : P_meas.real {ω | ¬ ∀ U ∈ H_Q, b ω U = 1 ∨ b ω U = -1} = 0 := by
    have h' : P_meas {ω | ¬ ∀ U ∈ H_Q, b ω U = 1 ∨ b ω U = -1} = 0 :=
      ae_iff.mp ((Filter.eventually_all_finset H_Q).mpr fun U hU ↦
        hSR.ae_eq_one_or_neg_one (hsub_Q hU))
    rw [measureReal_def, h', ENNReal.toReal_zero]
  have htail' : P_meas.real {ω | ¬ IsGammaDeltaSpectralCertificateAt H_Q P_reg (b ω) (γ / 2)
      (δ' / 4) keep} ≤ 1 / (n : ℝ) ^ 2 + (n : ℝ) ^ (k - 1) *
      Real.exp (-(n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 24) + 1 / (n : ℝ) := by
    refine htail.trans ?_
    have hexp_q : Real.exp (-(n : ℝ) ^ (δ' / 2) / 24) ≤
        Real.exp (-(n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 24) := by
      refine Real.exp_le_exp.mpr ?_
      have := Real.rpow_le_rpow_of_exponent_le hn1 (show (35 / 72 : ℝ) * δ ≤ δ' / 2 by linarith)
      linarith
    gcongr
  exact (measureReal_mono hs).trans
    ((measureReal_union_le _ _).trans (by rw [h0, zero_add]; exact htail'))

private lemma semirandom_refute_P_piece {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {H H_P : Finset (Fin k → Fin n)}
    {pk_P : Finset ((Fin ((k - 1) / 2) → Fin n) × (Fin ((k - 1) / 2) → Fin n))}
    {b : Ω → (Fin k → Fin n) → ℝ} {γ δ δ' : ℝ}
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n) (hγ0 : 0 < γ)
    (hH : (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H.card : ℝ))
    (hheavy_coef : 2 * (n : ℝ) ^ (-(δ' / 2)) + (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) ≤
      (n : ℝ) ^ (-(δ / 3)))
    (hcard_P : (pk_P.card : ℝ) * (n : ℝ) ^ (δ' / 2) ≤ (H_P.card : ℝ))
    (hcov_P : ∀ U ∈ H_P, ∃ p ∈ pk_P,
      (((joinOddTupleEquiv hk_odd).symm U).1, ((joinOddTupleEquiv hk_odd).symm U).2.1) = p)
    (hsm : (γ / 3) * (H.card : ℝ) < (H_P.card : ℝ))
    (hrefute_ind : ∀ (φ : InducedTwoXOR H_P),
      (∀ S T : List (Fin n), (S, T) ∈ φ.pairs → (T, S) ∉ φ.pairs) →
      (φ.vars.card : ℝ) ≤ (n : ℝ) ^ (-(δ / 3)) * (H_P.card : ℝ) →
      P_meas.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
        IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
          |pseudoExpect D (xorPoly H_P (b ω))| ≤ γ * (H_P.card : ℝ)} ≤
      (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ)))) :
    P_meas.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
      IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
        |pseudoExpect D (xorPoly H_P (b ω))| ≤
          max ((γ / 3) * (H.card : ℝ)) (γ * (H_P.card : ℝ))} ≤
    (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let φ := oddPairInducedTwoXOR hk_odd hk3 H_P pk_P (fun U hU ↦ by
    obtain ⟨p, hp, hinc⟩ := hcov_P U hU; rwa [hinc])
  have hnd : ∀ S T : List (Fin n), (S, T) ∈ φ.pairs → (T, S) ∉ φ.pairs :=
    oddPairInducedTwoXOR_no_double_edges hk_odd hk3 H_P pk_P _
  have hpk_le : (pk_P.card : ℝ) ≤ 2 * (n : ℝ) ^ (-(δ' / 2)) * (H_P.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hcard_P (Real.rpow_nonneg hn_pos.le (-(δ' / 2)))
    rw [mul_assoc, ← Real.rpow_add hn_pos, show δ' / 2 + -(δ' / 2) = 0 by ring,
      Real.rpow_zero, mul_one] at hmul
    linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (-(δ' / 2)) * (H_P.card : ℝ) by positivity]
  have hlight_le : (n : ℝ) ≤ (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) * (H_P.card : ℝ) := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) := by
      rw [← Real.rpow_add hn_pos]
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    have h2 : (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (3 / γ) * (H_P.card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ0]
      have := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ γ / 3)
      linarith
    calc (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) := h1
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) * ((3 / γ) * (H_P.card : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) * (H_P.card : ℝ) := by ring
  have hvc : (φ.vars.card : ℝ) ≤ (n : ℝ) ^ (-(δ / 3)) * (H_P.card : ℝ) := by
    have hcard_u : φ.vars.card ≤ pk_P.card + n :=
      oddPairInducedTwoXOR_vars_card_le hk_odd hk3 H_P pk_P _
    have hcast : (φ.vars.card : ℝ) ≤ (pk_P.card : ℝ) + (n : ℝ) := by exact_mod_cast hcard_u
    calc (φ.vars.card : ℝ) ≤ (pk_P.card : ℝ) + (n : ℝ) := hcast
      _ ≤ (2 * (n : ℝ) ^ (-(δ' / 2)) +
        (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ)) * (H_P.card : ℝ) := by
          linarith
      _ ≤ (n : ℝ) ^ (-(δ / 3)) * (H_P.card : ℝ) :=
          mul_le_mul_of_nonneg_right hheavy_coef (Nat.cast_nonneg _)
  have hmono : {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
        IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
          |pseudoExpect D (xorPoly H_P (b ω))| ≤
            max ((γ / 3) * (H.card : ℝ)) (γ * (H_P.card : ℝ))} ⊆
      {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
        IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
          |pseudoExpect D (xorPoly H_P (b ω))| ≤ γ * (H_P.card : ℝ)} :=
    fun _ hω hgood ↦ hω fun D hD ↦ (hgood D hD).trans (le_max_right _ _)
  exact (measureReal_mono hmono).trans (hrefute_ind φ hnd hvc)

private lemma four_max_le_two {γ S c₁ c₂ c₃ c₄ : ℝ} (hγ : 0 ≤ γ)
    (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) (h4 : 0 ≤ c₄)
    (hsum : c₁ + c₂ + c₃ + c₄ = S) :
    max ((γ / 3) * S) (γ * c₁) + max ((γ / 3) * S) (γ * c₂) +
    max ((γ / 3) * S) (γ * c₃) + max ((γ / 3) * S) (γ * c₄) ≤ 2 * γ * S := by
  have h : ∀ a b c d : ℝ,
      (a = (γ / 3) * S ∨ a = γ * c₁) → (b = (γ / 3) * S ∨ b = γ * c₂) →
      (c = (γ / 3) * S ∨ c = γ * c₃) → (d = (γ / 3) * S ∨ d = γ * c₄) →
      a + b + c + d ≤ 2 * γ * S := by
    intro a b c d ha hb hc hd
    have hc1 : 0 ≤ γ * c₁ := mul_nonneg hγ h1
    have hc2 : 0 ≤ γ * c₂ := mul_nonneg hγ h2
    have hc3 : 0 ≤ γ * c₃ := mul_nonneg hγ h3
    have hc4 : 0 ≤ γ * c₄ := mul_nonneg hγ h4
    have hS : γ * c₁ + γ * c₂ + γ * c₃ + γ * c₄ = γ * S := by rw [← hsum]; ring
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> linarith
  exact h _ _ _ _ (max_choice _ _) (max_choice _ _) (max_choice _ _) (max_choice _ _)

private lemma semirandom_refute_LR_piece {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} [NeZero k]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {H H_sub : Finset (Fin k → Fin n)}
    {pk : Finset ((Fin ((k - 1) / 2) → Fin n) × Fin n)}
    {b : Ω → (Fin k → Fin n) → ℝ} {γ δ δ' : ℝ}
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n) (hγ0 : 0 < γ)
    (hH : (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H.card : ℝ))
    (hheavy_coef : 2 * (n : ℝ) ^ (-(δ' / 2)) + (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) ≤
      (n : ℝ) ^ (-(δ / 3)))
    (hcard_pk : (pk.card : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (δ' / 2)) ≤ (H_sub.card : ℝ))
    (hsm : (γ / 3) * (H.card : ℝ) < (H_sub.card : ℝ))
    (φ : InducedTwoXOR H_sub)
    (hnd : ∀ S T : List (Fin n), (S, T) ∈ φ.pairs → (T, S) ∉ φ.pairs)
    (hcard_u : φ.vars.card ≤ pk.card + n ^ ((k - 1) / 2))
    (hrefute_ind : ∀ (φ : InducedTwoXOR H_sub),
      (∀ S T : List (Fin n), (S, T) ∈ φ.pairs → (T, S) ∉ φ.pairs) →
      (φ.vars.card : ℝ) ≤ (n : ℝ) ^ (-(δ / 3)) * (H_sub.card : ℝ) →
      P_meas.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
        IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
          |pseudoExpect D (xorPoly H_sub (b ω))| ≤ γ * (H_sub.card : ℝ)} ≤
      (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ)))) :
    P_meas.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
      IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
        |pseudoExpect D (xorPoly H_sub (b ω))| ≤
          max ((γ / 3) * (H.card : ℝ)) (γ * (H_sub.card : ℝ))} ≤
    (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpk_le : (pk.card : ℝ) ≤ 2 * (n : ℝ) ^ (-(δ' / 2)) * (H_sub.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hcard_pk (Real.rpow_nonneg hn_pos.le (-(δ' / 2)))
    rw [mul_assoc, mul_assoc, ← Real.rpow_add hn_pos, show δ' / 2 + -(δ' / 2) = 0 by ring,
      Real.rpow_zero, mul_one] at hmul
    linarith
  have hlight_le : ((n : ℝ) ^ ((k - 1) / 2)) ≤
      (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) * (H_sub.card : ℝ) := by
    have hk_sub : (((k - 1) / 2 : ℕ) : ℝ) = ((k : ℝ) - 1) / 2 := by
      obtain ⟨m, rfl⟩ := hk_odd
      have : (2 * m + 1 - 1) / 2 = m := by omega
      rw [this]; push_cast; ring
    have h1 : (n : ℝ) ^ ((k - 1) / 2) =
      (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) := by
      rw [← Real.rpow_natCast (n : ℝ) ((k - 1) / 2), hk_sub, ← Real.rpow_add hn_pos]
      congr 1; ring
    have h2 : (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (3 / γ) * (H_sub.card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ0]
      have := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ γ / 3)
      linarith
    calc (n : ℝ) ^ ((k - 1) / 2) =
      (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) := h1
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) * ((3 / γ) * (H_sub.card : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) * (H_sub.card : ℝ) := by ring
  have hvc : (φ.vars.card : ℝ) ≤ (n : ℝ) ^ (-(δ / 3)) * (H_sub.card : ℝ) := by
    have hcast : (φ.vars.card : ℝ) ≤ (pk.card : ℝ) + (n : ℝ) ^ ((k - 1) / 2) := by
      exact_mod_cast hcard_u
    calc (φ.vars.card : ℝ) ≤ (pk.card : ℝ) + (n : ℝ) ^ ((k - 1) / 2) := hcast
      _ ≤ (2 * (n : ℝ) ^ (-(δ' / 2)) +
        (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ)) * (H_sub.card : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ (-(δ / 3)) * (H_sub.card : ℝ) :=
          mul_le_mul_of_nonneg_right hheavy_coef (Nat.cast_nonneg _)
  have hmono : {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
        IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
          |pseudoExpect D (xorPoly H_sub (b ω))| ≤
            max ((γ / 3) * (H.card : ℝ)) (γ * (H_sub.card : ℝ))} ⊆
      {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
        IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
          |pseudoExpect D (xorPoly H_sub (b ω))| ≤ γ * (H_sub.card : ℝ)} :=
    fun _ hω hgood ↦ hω fun D hD ↦ (hgood D hD).trans (le_max_right _ _)
  exact (measureReal_mono hmono).trans (hrefute_ind φ hnd hvc)

private lemma semirandom_xor_refutation_whp_even {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {n k : ℕ} (hk2 : 2 ≤ k) (hk_even : Even k) (hn2 : 2 ≤ n)
    {H : Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ}
    (hSR : IsSemirandomKXOR P_meas H b) {γ δ : ℝ} (hδ0 : 0 < δ)
    (hH : (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H.card : ℝ))
    (hγ_lb : 5 * (n : ℝ) ^ (-δ / 36) ≤ γ) (hγ_ub : γ ≤ 1 / 2)
    (hlog : 16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤
      γ ^ ((1 : ℝ) / 18) * (n : ℝ) ^ (δ / 18)) :
    P_meas.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
        IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
          |pseudoExpect D (xorPoly H (b ω))| ≤ 2 * γ * (H.card : ℝ)} ≤
      6 * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
  classical
  obtain ⟨hProb, _, _⟩ := (isSemirandomKXOR_def P_meas H b).mp hSR
  have : IsProbabilityMeasure P_meas := hProb
  have : NeZero k := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lb
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two_sr.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hlog_ge
  have hγ_rpow_le1 : γ ^ ((1 : ℝ) / 18) ≤ 1 :=
    Real.rpow_le_one hγ0.le (by linarith) (by positivity)
  have hlog_plain : 16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 18) :=
    hlog.trans (mul_le_of_le_one_left (by positivity) hγ_rpow_le1)
  have hae_signs : P_meas.real {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} = 0 := by
    have h0 : P_meas {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} = 0 :=
      ae_iff.mp ((Filter.eventually_all_finset H).mpr fun U hU ↦ hSR.ae_eq_one_or_neg_one hU)
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hn_m23_ge_inv : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hexp_all := exp_bound_of_hlog hn2 hk2 hδ0 hlog_plain
  let φ := evenInducedTwoXOR hk_even H
  have hvars : (φ.vars.card : ℝ) ≤ (n : ℝ) ^ (-δ) * (H.card : ℝ) := by
    have h1 : (φ.vars.card : ℝ) ≤ (n : ℝ) ^ (k / 2) := by
      exact_mod_cast card_vars_evenInducedTwoXOR_le hk_even H
    have hk2_eq : ((k / 2 : ℕ) : ℝ) = (k : ℝ) / 2 := by
      obtain ⟨m, rfl⟩ := hk_even
      have : (m + m) / 2 = m := by omega
      rw [this]; push_cast; ring
    have h2 : (n : ℝ) ^ (k / 2) = (n : ℝ) ^ (-δ) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) := by
      rw [← Real.rpow_natCast (n : ℝ) (k / 2), hk2_eq, ← Real.rpow_add hn_pos]
      congr 1; ring
    calc (φ.vars.card : ℝ) ≤ (n : ℝ) ^ (k / 2) := h1
      _ = (n : ℝ) ^ (-δ) * (n : ℝ) ^ ((k : ℝ) / 2 + δ) := h2
      _ ≤ (n : ℝ) ^ (-δ) * (H.card : ℝ) := mul_le_mul_of_nonneg_left hH (by positivity)
  have hγ_ind : (n : ℝ) ^ (-δ / 2) ≤ γ := by
    have h1 : (n : ℝ) ^ (-δ / 2) ≤ (n : ℝ) ^ (-δ / 36) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (-δ / 36) by positivity]
  have hlog_ind : 96 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) ^ (δ / 20) := by
    have hpow4 : (96 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) ^ 4 ≤
      ((n : ℝ) ^ (δ / 20)) ^ 4 := by
      have hL : (96 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) ^ 4 =
          96 ^ 4 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        rw [mul_pow, show (Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) ^ 4 =
          ((Real.sqrt ((k : ℝ) * Real.log (n : ℝ))) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]; ring
      have hR : ((n : ℝ) ^ (δ / 18)) ^ 3 ≤ ((n : ℝ) ^ (δ / 20)) ^ 4 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
      have hstep : 96 ^ 4 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤
          (16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3) ^ 3 := by
        have hk10 : (1024 : ℝ) ≤ (k : ℝ) ^ 10 := by
          have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have : (2 : ℝ) ^ 10 ≤ (k : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hk_r 10
          norm_num at this; exact this
        have hl7 : (1 / 128 : ℝ) ≤ (Real.log (n : ℝ)) ^ 7 := by
          have := pow_le_pow_left₀ (by norm_num) hlog_ge 7; norm_num at this; exact this
        have hkl_prod : (8 : ℝ) ≤ (k : ℝ) ^ 10 * (Real.log (n : ℝ)) ^ 7 := by nlinarith
        have hconst : (96 : ℝ) ^ 4 ≤ (16384 : ℝ) ^ 3 * 8 := by norm_num
        have h1 : 96 ^ 4 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤
            16384 ^ 3 * ((k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) *
              ((k : ℝ) ^ 10 * (Real.log (n : ℝ)) ^ 7) := by
          have hnn : 0 ≤ (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by positivity
          calc 96 ^ 4 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2
              = 96 ^ 4 * ((k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) := by ring
            _ ≤ (16384 ^ 3 * 8) * ((k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) := by gcongr
            _ = 16384 ^ 3 * ((k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) * 8 := by ring
            _ ≤ 16384 ^ 3 * ((k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) *
                ((k : ℝ) ^ 10 * (Real.log (n : ℝ)) ^ 7) := by gcongr
        have h2 : 16384 ^ 3 * ((k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) *
            ((k : ℝ) ^ 10 * (Real.log (n : ℝ)) ^ 7) =
            (16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3) ^ 3 := by ring
        exact h1.trans_eq h2
      exact (hL.le.trans hstep).trans ((pow_le_pow_left₀ (by positivity) hlog_plain 3).trans hR)
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    linarith
  obtain ⟨keep, htail⟩ := exists_induced_spectral_certificate_whp (by omega) hn2 φ hSR hδ0
    hvars hγ_ind hlog_ind
  have hsub : {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
      IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
        |pseudoExpect D (xorPoly H (b ω))| ≤ 2 * γ * (H.card : ℝ)} ⊆
      {ω | ¬ ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1} ∪
      {ω | ¬ IsInducedSpectralCertificateAt φ (b ω) γ (δ / 5) keep} := by
    intro ω hω
    by_cases hsigns : ∀ U ∈ H, b ω U = 1 ∨ b ω U = -1
    · right; intro hcert; apply hω
      intro D hD
      have hb_abs : ∀ U ∈ H, |b ω U| ≤ 1 :=
        fun U hU ↦ by rcases hsigns U hU with h | h <;> simp [h]
      have hscale : 5 / (2 * γ) ≤ (n : ℝ) ^ ((δ / 5) / 2) := by
        have h1 : 5 / (2 * γ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (δ / 36) := by
          rw [div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hγ_lb (Real.rpow_nonneg hn_pos.le (δ / 36))
          rw [mul_assoc, ← Real.rpow_add hn_pos, show -δ / 36 + δ / 36 =
            0 by ring, Real.rpow_zero, mul_one] at hmul
          linarith
        have h2 : (n : ℝ) ^ (δ / 36) ≤ (n : ℝ) ^ ((δ / 5) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (δ / 36) by positivity]
      have hA_int : ∀ u v : ↥φ.vars, ∃ z : ℤ,
          zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω)) u v = (z : ℝ) :=
        exists_int_zeroPadSubmatrix_inducedAdjMatrix_apply φ hsigns keep
      have hL1 : matrixL1Norm (zeroPadSubmatrix keep (inducedAdjMatrix φ (b ω))) ≤
        2 * (n : ℝ) ^ k :=
        (matrixL1Norm_zeroPadSubmatrix_le keep _).trans
          ((matrixL1Norm_inducedAdjMatrix_le φ hb_abs).trans
            (mul_le_mul_of_nonneg_left (by
              have hcard : H.card ≤ n ^ k := by
                simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ H
              exact_mod_cast hcard) (by norm_num)))
      have hloc_le : inducedRefutationRounds φ (b ω) keep γ ≤
          semirandomRefutationRoundsBound k γ δ := by
        have h1 := os19PosLocality_le_const_of_int hn2
          (IsSymm_zeroPadSubmatrix keep (inducedAdjMatrix_isSymm φ (b ω))) hA_int (by positivity)
          hL1 ((isInducedSpectralCertificateAt_def φ (b ω) γ (δ / 5) keep).mp hcert).2
          hγ0 (by linarith) hscale
        exact (Nat.mul_le_mul_left k h1).trans (le_max_left _ _)
      have hδ_lt : (5 / 2 : ℝ) * (n : ℝ) ^ (-(δ / 5)) < γ := by
        have h1 : (n : ℝ) ^ (-(δ / 5)) ≤ (n : ℝ) ^ (-δ / 10) * (n : ℝ) ^ (-δ / 10) := by
          rw [← Real.rpow_add hn_pos]; exact le_of_eq (by congr 1; ring)
        have hlt1 : (n : ℝ) ^ (-δ / 10) < 1 := by
          rw [show -δ / 10 = -(δ / 10) by ring, Real.rpow_neg hn_pos.le]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hn2) (by positivity))
        have hinv : (5 / (2 * γ)) * (n : ℝ) ^ (-δ / 10) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hn_pos.le (-δ / 10))
          rw [← Real.rpow_add hn_pos, show (δ / 5) / 2 + -δ / 10 =
            0 by ring, Real.rpow_zero] at this
          exact this
        have hlt2 : (5 / (2 * γ)) * (n : ℝ) ^ (-(δ / 5)) < 1 := by
          calc (5 / (2 * γ)) * (n : ℝ) ^ (-(δ / 5))
              ≤ (5 / (2 * γ)) * ((n : ℝ) ^ (-δ / 10) * (n : ℝ) ^ (-δ / 10)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ((5 / (2 * γ)) * (n : ℝ) ^ (-δ / 10)) * (n : ℝ) ^ (-δ / 10) := by ring
            _ ≤ 1 * (n : ℝ) ^ (-δ / 10) := mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = (n : ℝ) ^ (-δ / 10) := one_mul _
            _ < 1 := hlt1
        have := mul_lt_mul_of_pos_right hlt2 hγ0
        field_simp [hγ0.ne'] at this ⊢; linarith
      exact refute_of_induced_spectral_certificate hb_abs hγ0 hcert hδ_lt (hD.of_le hloc_le)
    · exact Or.inl hsigns
  have hcomb := ((measureReal_mono (μ := P_meas) hsub).trans
    ((measureReal_union_le _ _).trans (by rw [hae_signs, zero_add]))).trans htail
  refine hcomb.trans ?_
  have hexp_e : (n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ (δ / 2) / 288) ≤ 1 / (n : ℝ) := by
    have hle : (n : ℝ) ^ ((35 / 72 : ℝ) * δ) ≤ (n : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (by positivity)).trans hexp_all
  have hnk3 : (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  linarith [hexp_e, hn_m23_ge_inv, hnk3, show (0 : ℝ) ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) by positivity]

/-- **Theorem 4.2**: for any $k \ge 2$, any semirandom $k$-XOR
instance $\psi(x) = \sum_{U \in \mathcal{H}} b_U x^U$ with $|\mathcal{H}| \ge n^{k/2 + \delta}$,
$5 n^{-\delta / 36} \le \gamma \le 1 / 2$, and
$16384 k^4 \log^3 n \le \gamma^{1/18} n^{\delta / 18}$ is certified to have
$|\tilde{\mathbb{E}}_D[\psi(x)]| \le 2 \gamma |\mathcal{H}|$ for all
`semirandomRefutationRoundsBound k γ δ`-local Sherali–Adams pseudodistributions $D$ with failure
probability at most $6\,n^{-2/3}$. -/
theorem semirandom_xor_refutation_whp {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {n k : ℕ} (hk2 : 2 ≤ k) (hn2 : 2 ≤ n)
    {H : Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ}
    (hSR : IsSemirandomKXOR P_meas H b) {γ δ : ℝ} (hδ0 : 0 < δ)
    (hH : (n : ℝ) ^ ((k : ℝ) / 2 + δ) ≤ (H.card : ℝ))
    (hγ_lb : 5 * (n : ℝ) ^ (-δ / 36) ≤ γ) (hγ_ub : γ ≤ 1 / 2)
    (hlog : 16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤
      γ ^ ((1 : ℝ) / 18) * (n : ℝ) ^ (δ / 18)) :
    P_meas.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
        IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
          |pseudoExpect D (xorPoly H (b ω))| ≤ 2 * γ * (H.card : ℝ)} ≤
      6 * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
  classical
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · exact semirandom_xor_refutation_whp_even hk2 hk_even hn2 hSR hδ0 hH hγ_lb hγ_ub hlog
  · obtain ⟨hProb, _, _⟩ := (isSemirandomKXOR_def P_meas H b).mp hSR
    have : IsProbabilityMeasure P_meas := hProb
    have : NeZero k := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lb
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
      half_le_log_two_sr.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hlog_ge
    have hγ_rpow_le1 : γ ^ ((1 : ℝ) / 18) ≤ 1 :=
      Real.rpow_le_one hγ0.le (by linarith) (by positivity)
    have hlog_plain : 16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 18) :=
      hlog.trans (mul_le_of_le_one_left (by positivity) hγ_rpow_le1)
    have hnd18_ge : (2048 : ℝ) ≤ (n : ℝ) ^ (δ / 18) := by
      have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
        have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have h := pow_le_pow_left₀ (by norm_num) h2 4
        norm_num at h; exact h
      have hl3 : (1 / 8 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hlog_ge 3; linarith
      have : (16384 : ℝ) * 16 * (1 / 8 : ℝ) ≤ 16384 * (k : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 3 := by
        nlinarith
      linarith
    have hn_m23_ge_inv : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hn_m23_ge_inv2 : 1 / (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hexp_all := exp_bound_of_hlog hn2 hk2 hδ0 hlog_plain
    have hk3 : 3 ≤ k := by obtain ⟨m, rfl⟩ := hk_odd; omega
    -- Effective exponent `δ''' := δ + log (γ / 3) / log n` so `(γ / 3) * n^δ = n^{δ'''}`:
    let δ' : ℝ := δ + Real.log (γ / 3) / Real.log (n : ℝ)
    have hγ3_gt : (n : ℝ) ^ (-δ / 36) < γ / 3 := by
      have : (0 : ℝ) < (n : ℝ) ^ (-δ / 36) := by positivity
      linarith
    have hδ'_gt : (35 / 36 : ℝ) * δ < δ' := by
      have hlog_gt : (-δ / 36) * Real.log (n : ℝ) < Real.log (γ / 3) := by
        have h1 := Real.log_lt_log (by positivity) hγ3_gt
        rwa [Real.log_rpow hn_pos] at h1
      have hdiv : -δ / 36 < Real.log (γ / 3) / Real.log (n : ℝ) :=
        (lt_div_iff₀ hlog_pos).mpr hlog_gt
      dsimp only [δ']; linarith
    have hδ'_pos : 0 < δ' := by linarith
    have hδ'_le : δ' ≤ δ := by
      have hlog_neg : Real.log (γ / 3) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
      have hdiv : Real.log (γ / 3) / Real.log (n : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hlog_neg hlog_pos.le
      dsimp only [δ']; linarith
    have hnd'_eq : (n : ℝ) ^ δ' = (γ / 3) * (n : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos]
      have : Real.log (n : ℝ) * δ' = Real.log (γ / 3) + Real.log (n : ℝ) * δ := by
        dsimp only [δ']; field_simp [hlog_pos.ne']; ring
      rw [this, Real.exp_add, Real.exp_log (by positivity)]
    -- Step 1a: Peel left-heavy `(S, i)` at threshold `τ₁ = (1/2) * n^{δ'/2}`:
    let τ₁ : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (δ' / 2)
    have hτ₁_pos : 0 < τ₁ := by positivity
    obtain ⟨H_L, H_rem1, pk_L, hun1, hdisj1, _, hcard_L, hcov_L, hrem_L⟩ :=
      exists_peel_family
        (fun (p : (Fin ((k - 1) / 2) → Fin n) × Fin n) (U : Fin k → Fin n) ↦
          ((joinOddTupleEquiv hk_odd).symm U).1 = p.1 ∧
            ((joinOddTupleEquiv hk_odd).symm U).2.2 = p.2)
        τ₁ hτ₁_pos H Finset.univ
    -- Step 1b: Peel right-heavy `(T, i)` from `H_rem1` at threshold `τ₁`:
    obtain ⟨H_R, H_rem2, pk_R, hun2, hdisj2, _, hcard_R, hcov_R, hrem_R⟩ :=
      exists_peel_family
        (fun (p : (Fin ((k - 1) / 2) → Fin n) × Fin n) (U : Fin k → Fin n) ↦
          ((joinOddTupleEquiv hk_odd).symm U).2.1 = p.1 ∧
            ((joinOddTupleEquiv hk_odd).symm U).2.2 = p.2)
        τ₁ hτ₁_pos H_rem1 Finset.univ
    -- Step 2: Peel pair-heavy `(S, T)` from `H_rem2` at threshold `τ₂ = n^{δ'/2}`:
    let τ₂ : ℝ := (n : ℝ) ^ (δ' / 2)
    have hτ₂_pos : 0 < τ₂ := by positivity
    obtain ⟨H_P, H_Q, pk_P, hun3, hdisj3, _, hcard_P, hcov_P, hrem_P⟩ :=
      exists_peel_family
        (fun (p : (Fin ((k - 1) / 2) → Fin n) × (Fin ((k - 1) / 2) → Fin n)) (U : Fin k → Fin n) ↦
          (((joinOddTupleEquiv hk_odd).symm U).1,
            ((joinOddTupleEquiv hk_odd).symm U).2.1) = p)
        τ₂ hτ₂_pos H_rem2 Finset.univ
    -- Verify disjointness and partition `H = H_L ⊔ H_R ⊔ H_P ⊔ H_Q`:
    have hsub_rem1 : H_rem1 ⊆ H := hun1 ▸ Finset.subset_union_right
    have hsub_rem2 : H_rem2 ⊆ H_rem1 := hun2 ▸ Finset.subset_union_right
    have hsub_L : H_L ⊆ H := hun1 ▸ Finset.subset_union_left
    have hsub_R : H_R ⊆ H := (hun2 ▸ Finset.subset_union_left).trans hsub_rem1
    have hsub_P : H_P ⊆ H := ((hun3 ▸ Finset.subset_union_left).trans hsub_rem2).trans hsub_rem1
    have hsub_Q : H_Q ⊆ H := ((hun3 ▸ Finset.subset_union_right).trans hsub_rem2).trans hsub_rem1
    have hdisj_LR : Disjoint H_L H_R := hdisj1.mono_right (hun2 ▸ Finset.subset_union_left)
    have hdisj_LP : Disjoint H_L H_P :=
      hdisj1.mono_right ((hun3 ▸ Finset.subset_union_left).trans hsub_rem2)
    have hdisj_LQ : Disjoint H_L H_Q :=
      hdisj1.mono_right ((hun3 ▸ Finset.subset_union_right).trans hsub_rem2)
    have hdisj_RP : Disjoint H_R H_P := hdisj2.mono_right (hun3 ▸ Finset.subset_union_left)
    have hdisj_RQ : Disjoint H_R H_Q := hdisj2.mono_right (hun3 ▸ Finset.subset_union_right)
    have hdisj_PQ : Disjoint H_P H_Q := hdisj3
    have hsum_cards : H_L.card + H_R.card + H_P.card + H_Q.card = H.card := by
      have h3 := Finset.card_union_of_disjoint hdisj3; rw [hun3] at h3
      have h2 := Finset.card_union_of_disjoint hdisj2; rw [hun2] at h2
      have h1 := Finset.card_union_of_disjoint hdisj1; rw [hun1] at h1
      omega
    have hsum_poly : ∀ ω x, xorPoly H (b ω) x =
        xorPoly H_L (b ω) x + xorPoly H_R (b ω) x + xorPoly H_P (b ω) x + xorPoly H_Q (b ω) x :=
          fun ω x ↦ by
      rw [← hun1, xorPoly_union_disjoint hdisj1, ← hun2, xorPoly_union_disjoint hdisj2,
        ← hun3, xorPoly_union_disjoint hdisj3]; ring
    have hlog_ind_odd : 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) ^ ((δ / 3) / 20) :=
      log_ind_odd_aux hk3 hn2 hlog_plain
    have hγ_ind_odd : (n : ℝ) ^ (-(δ / 3) / 2) ≤ γ / 2 := by
      have h1 : (n : ℝ) ^ (-(δ / 3) / 2) ≤ (n : ℝ) ^ (-δ / 36) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (-δ / 36) by positivity]
    have hscale_ind_odd : 5 / (2 * (γ / 2)) ≤ (n : ℝ) ^ (((δ / 3) / 5) / 2) := by
      have h1 : 5 / (2 * (γ / 2)) ≤ (n : ℝ) ^ (δ / 36) := by
        rw [show 2 * (γ / 2) = γ by ring, div_le_iff₀ hγ0]
        have hmul := mul_le_mul_of_nonneg_right hγ_lb (Real.rpow_nonneg hn_pos.le (δ / 36))
        rw [mul_assoc, ← Real.rpow_add hn_pos, show -δ / 36 + δ / 36 = 0 by ring, Real.rpow_zero,
          mul_one] at hmul
        linarith
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    have hδ_ind_lt : (5 / 2 : ℝ) * (n : ℝ) ^ (-((δ / 3) / 5)) < γ / 2 := by
      have h1 : (n : ℝ) ^ (-((δ / 3) / 5)) ≤ (n : ℝ) ^ (-δ / 30) * (n : ℝ) ^ (-δ / 30) := by
        rw [← Real.rpow_add hn_pos]; exact le_of_eq (by congr 1; ring)
      have hlt1 : (n : ℝ) ^ (-δ / 30) < 1 := by
        rw [show -δ / 30 = -(δ / 30) by ring, Real.rpow_neg hn_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hn2) (by positivity))
      have hinv : (5 / γ) * (n : ℝ) ^ (-δ / 30) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hscale_ind_odd (Real.rpow_nonneg hn_pos.le (-δ / 30))
        rw [show 2 * (γ / 2) = γ by ring, ← Real.rpow_add hn_pos,
          show ((δ / 3) / 5) / 2 + -δ / 30 = 0 by ring, Real.rpow_zero] at this
        exact this
      have hlt2 : (5 / γ) * (n : ℝ) ^ (-((δ / 3) / 5)) < 1 := by
        calc (5 / γ) * (n : ℝ) ^ (-((δ / 3) / 5))
            ≤ (5 / γ) * ((n : ℝ) ^ (-δ / 30) * (n : ℝ) ^ (-δ / 30)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((5 / γ) * (n : ℝ) ^ (-δ / 30)) * (n : ℝ) ^ (-δ / 30) := by ring
          _ ≤ 1 * (n : ℝ) ^ (-δ / 30) := mul_le_mul_of_nonneg_right hinv (by positivity)
          _ = (n : ℝ) ^ (-δ / 30) := one_mul _
          _ < 1 := hlt1
      have := mul_lt_mul_of_pos_right hlt2 hγ0
      field_simp [hγ0.ne'] at this ⊢; linarith
    -- Helper: refuting any no-double-edge induced piece `H_sub` with `|vars| ≤ n^{-δ/3} |H_sub|`
    -- to `γ * |H_sub|` with failure probability `≤ n^{-k/3}`:
    have hrefute_ind : ∀ (H_sub : Finset (Fin k → Fin n)) (hsub : H_sub ⊆ H)
        (φ : InducedTwoXOR H_sub)
        (hnd : ∀ S T : List (Fin n), (S, T) ∈ φ.pairs → (T, S) ∉ φ.pairs)
        (hvc : (φ.vars.card : ℝ) ≤ (n : ℝ) ^ (-(δ / 3)) * (H_sub.card : ℝ)),
        P_meas.real {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
          IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
            |pseudoExpect D (xorPoly H_sub (b ω))| ≤ γ * (H_sub.card : ℝ)} ≤
        (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) :=
      fun _ hsub φ hnd hvc ↦ semirandom_refute_ind_piece (by omega) hn2 hγ0 (by linarith)
        hδ0 hsub hSR hγ_ind_odd hlog_ind_odd hscale_ind_odd hδ_ind_lt φ hnd hvc
    have hn_d18 : (10 : ℝ) ≤ (n : ℝ) ^ (δ / 18) := by
      have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hk4_ge : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) hk_r 4; norm_num at this; exact this
      have hl3_ge : (1 / 8 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hlog_ge 3; norm_num at this; exact this
      nlinarith
    -- Helper: bound on `|vars|` for `H_L`, `H_R`, `H_P` whenever `|piece| ≥ (γ / 3) * |H|`:
    have hheavy_coef : 2 * (n : ℝ) ^ (-(δ' / 2)) + (3 / γ) * (n : ℝ) ^ (-(1 / 2 : ℝ) - δ) ≤
        (n : ℝ) ^ (-(δ / 3)) :=
      semirandom_heavy_coef hn2 hγ0 hδ0 hδ'_gt hγ_lb (by linarith)
    -- Define the 4 bad events (for each piece: either trivial if small, or bad if large):
    let Bad (H_sub : Finset (Fin k → Fin n)) (B : ℝ) : Set Ω :=
      {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
        IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
          |pseudoExpect D (xorPoly H_sub (b ω))| ≤ B}
    have hsmall_bound : ∀ (H_sub : Finset (Fin k → Fin n)), H_sub ⊆ H →
        (H_sub.card : ℝ) ≤ (γ / 3) * (H.card : ℝ) →
        P_meas.real (Bad H_sub ((γ / 3) * (H.card : ℝ))) = 0 := by
      intro H_sub hsub hsmall
      have hs : Bad H_sub ((γ / 3) * (H.card : ℝ)) ⊆
          {ω | ¬ ∀ U ∈ H_sub, b ω U = 1 ∨ b ω U = -1} := by
        intro ω hω hsigns; apply hω; intro D hD
        have hb_abs : ∀ U ∈ H_sub, |b ω U| ≤ 1 :=
          fun U hU ↦ by rcases hsigns U hU with h | h <;> simp [h]
        have hkR : k ≤ semirandomRefutationRoundsBound k γ δ :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact (abs_pseudoExpect_xorPoly_le_card hb_abs hD hkR).trans hsmall
      have h0 : P_meas {ω | ¬ ∀ U ∈ H_sub, b ω U = 1 ∨ b ω U = -1} = 0 :=
        ae_iff.mp ((Filter.eventually_all_finset H_sub).mpr fun U hU ↦
          hSR.ae_eq_one_or_neg_one (hsub hU))
      exact le_antisymm
        ((measureReal_mono hs).trans (by rw [measureReal_def, h0, ENNReal.toReal_zero]))
        measureReal_nonneg
    have hBad_mono : ∀ H_sub B₁ B₂, B₁ ≤ B₂ → Bad H_sub B₂ ⊆ Bad H_sub B₁ :=
      fun _ _ _ hB _ hω hgood ↦ hω fun D hD ↦ (hgood D hD).trans hB
    -- Bound for `H_L`:
    have htail_L : P_meas.real (Bad H_L (max ((γ / 3) * (H.card : ℝ)) (γ * (H_L.card : ℝ)))) ≤
        (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
      by_cases hsm : (H_L.card : ℝ) ≤ (γ / 3) * (H.card : ℝ)
      · exact ((measureReal_mono (hBad_mono _ _ _ (le_max_left _ _))).trans
            (le_of_eq (hsmall_bound H_L hsub_L hsm))).trans (by positivity)
      · push Not at hsm
        exact semirandom_refute_LR_piece hk_odd hk3 hn2 hγ0 hH hheavy_coef hcard_L hsm
          (oddLeftInducedTwoXOR hk_odd hk3 H_L pk_L fun U hU ↦ by
            obtain ⟨p, hp, hinc⟩ := hcov_L U hU; simpa [hinc.1, hinc.2] using hp)
          (oddLeftInducedTwoXOR_no_double_edges hk_odd hk3 H_L pk_L _)
          (oddLeftInducedTwoXOR_vars_card_le hk_odd hk3 H_L pk_L _)
          (hrefute_ind H_L hsub_L)
    -- Bound for `H_R`:
    have htail_R : P_meas.real (Bad H_R (max ((γ / 3) * (H.card : ℝ)) (γ * (H_R.card : ℝ)))) ≤
        (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
      by_cases hsm : (H_R.card : ℝ) ≤ (γ / 3) * (H.card : ℝ)
      · exact ((measureReal_mono (hBad_mono _ _ _ (le_max_left _ _))).trans
            (le_of_eq (hsmall_bound H_R hsub_R hsm))).trans (by positivity)
      · push Not at hsm
        exact semirandom_refute_LR_piece hk_odd hk3 hn2 hγ0 hH hheavy_coef hcard_R hsm
          (oddRightInducedTwoXOR hk_odd hk3 H_R pk_R fun U hU ↦ by
            obtain ⟨p, hp, hinc⟩ := hcov_R U hU; simpa [hinc.1, hinc.2] using hp)
          (oddRightInducedTwoXOR_no_double_edges hk_odd hk3 H_R pk_R _)
          (oddRightInducedTwoXOR_vars_card_le hk_odd hk3 H_R pk_R _)
          (hrefute_ind H_R hsub_R)
    -- Bound for `H_P`:
    have htail_P : P_meas.real (Bad H_P (max ((γ / 3) * (H.card : ℝ)) (γ * (H_P.card : ℝ)))) ≤
        (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) := by
      by_cases hsm : (H_P.card : ℝ) ≤ (γ / 3) * (H.card : ℝ)
      · exact ((measureReal_mono (hBad_mono _ _ _ (le_max_left _ _))).trans
            (le_of_eq (hsmall_bound H_P hsub_P hsm))).trans (by positivity)
      · push Not at hsm
        exact semirandom_refute_P_piece hk_odd hk3 hn2 hγ0 hH hheavy_coef hcard_P hcov_P hsm
          (hrefute_ind H_P hsub_P)
    -- Bound for `H_Q` (Lemma 4.8 sharp `δ'/4` + Lemma 4.7):
    have htail_Q : P_meas.real (Bad H_Q (max ((γ / 3) * (H.card : ℝ)) (γ * (H_Q.card : ℝ)))) ≤
        1 / (n : ℝ) ^ 2 + (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 24) +
          1 / (n : ℝ) := by
      by_cases hsm : (H_Q.card : ℝ) ≤ (γ / 3) * (H.card : ℝ)
      · exact ((measureReal_mono (hBad_mono _ _ _ (le_max_left _ _))).trans
            (le_of_eq (hsmall_bound H_Q hsub_Q hsm))).trans (by positivity)
      · push Not at hsm
        exact semirandom_refute_Q_piece hk_odd hk3 hn2 hγ0 (by linarith) hδ0 hH hγ_lb hlog hn_d18
          hδ'_gt hδ'_pos hnd'_eq hsub_Q (hun3 ▸ Finset.subset_union_right)
          ((hun3 ▸ Finset.subset_union_right).trans hsub_rem2) hrem_L hrem_R hrem_P hSR hsm
    -- Combine all 4 pieces!
    have hsub_final :
        {ω | ¬ ∀ D : Ω[Fin n] → ℝ,
          IsLocalPseudoDist (semirandomRefutationRoundsBound k γ δ) D →
            |pseudoExpect D (xorPoly H (b ω))| ≤ 2 * γ * (H.card : ℝ)} ⊆
        Bad H_L (max ((γ / 3) * (H.card : ℝ)) (γ * (H_L.card : ℝ))) ∪
        (Bad H_R (max ((γ / 3) * (H.card : ℝ)) (γ * (H_R.card : ℝ))) ∪
        (Bad H_P (max ((γ / 3) * (H.card : ℝ)) (γ * (H_P.card : ℝ))) ∪
         Bad H_Q (max ((γ / 3) * (H.card : ℝ)) (γ * (H_Q.card : ℝ))))) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, not_or, Bad, Set.mem_ofPred_eq, not_not] at hnot
      obtain ⟨hL, hR, hP, hQ⟩ := hnot
      apply hω; intro D hD
      have hpe : pseudoExpect D (xorPoly H (b ω)) =
          pseudoExpect D (xorPoly H_L (b ω)) + pseudoExpect D (xorPoly H_R (b ω)) +
          pseudoExpect D (xorPoly H_P (b ω)) + pseudoExpect D (xorPoly H_Q (b ω)) := by
        rw [show xorPoly H (b ω) = fun x ↦
            xorPoly H_L (b ω) x + xorPoly H_R (b ω) x + xorPoly H_P (b ω) x + xorPoly H_Q (b ω) x
          from funext (hsum_poly ω), pseudoExpect_add, pseudoExpect_add, pseudoExpect_add]
      have htri : |pseudoExpect D (xorPoly H (b ω))| ≤
          |pseudoExpect D (xorPoly H_L (b ω))| + |pseudoExpect D (xorPoly H_R (b ω))| +
          |pseudoExpect D (xorPoly H_P (b ω))| + |pseudoExpect D (xorPoly H_Q (b ω))| := by
        rw [hpe]
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      have hsum_r : (H_L.card : ℝ) + (H_R.card : ℝ) + (H_P.card : ℝ) + (H_Q.card : ℝ) =
        (H.card : ℝ) := by
        exact_mod_cast hsum_cards
      -- Any 4 numbers with `aᵢ ≤ max (γ/3 * S) (γ * cᵢ)` and `∑ cᵢ = S` sum to `≤ 2 γ S` (unless
      -- all 4 take left branch, which gives `4/3 γ S ≤ 2 γ S`!):
      have hcase : max ((γ / 3) * (H.card : ℝ)) (γ * (H_L.card : ℝ)) +
          max ((γ / 3) * (H.card : ℝ)) (γ * (H_R.card : ℝ)) +
          max ((γ / 3) * (H.card : ℝ)) (γ * (H_P.card : ℝ)) +
          max ((γ / 3) * (H.card : ℝ)) (γ * (H_Q.card : ℝ)) ≤ 2 * γ * (H.card : ℝ) :=
        four_max_le_two hγ0.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) hsum_r
      linarith [htri, hL D hD, hR D hD, hP D hD, hQ D hD, hcase]
    have hcomb := (measureReal_mono hsub_final (measure_ne_top P_meas _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl
        ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))))
    have hnk3 : (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) ≤ 1 / (n : ℝ) := by
      conv_rhs => rw [one_div, ← Real.rpow_neg_one]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    have hexp_odd : (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 24) ≤
      1 / (n : ℝ) := by
      have h1 : (n : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ k :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (Nat.sub_le k 1)
      have h2 : Real.exp (-(n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 24) ≤
          Real.exp (-(n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 288) :=
        Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg hn_pos.le ((35 / 72 : ℝ) * δ)])
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans hexp_all
    calc P_meas.real _ ≤ (n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) +
            ((n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) +
             ((n : ℝ) ^ (-((1 / 3 : ℝ) * (k : ℝ))) +
              (1 / (n : ℝ) ^ 2 +
                (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ ((35 / 72 : ℝ) * δ) / 24) +
                1 / (n : ℝ)))) := hcomb.trans (by gcongr)
      _ ≤ 1 / (n : ℝ) + (1 / (n : ℝ) + (1 / (n : ℝ) + (1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) +
        1 / (n : ℝ)))) := by
          linarith [hnk3, hexp_odd]
      _ ≤ 6 * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by linarith [hn_m23_ge_inv, hn_m23_ge_inv2]

/-! ### 4. Compiling $k = 1$ Counterexample to Unqualified Theorem 4.2 -/

/-- **Counterexample for $k = 1$ in Theorem 4.2**: for every $1$-XOR clause set
$\mathcal{H} \subseteq [n]^1$ and EVERY $\pm 1$ sign assignment $b$, there exists a Boolean
assignment $x \in \{\pm 1\}^n$ (hence a genuine $R$-local pseudodistribution for EVERY $R$)
satisfying $\psi(x) = |\mathcal{H}|$. For any $\gamma < 1/2$ and nonempty $\mathcal{H}$,
$\psi(x) = |\mathcal{H}| > 2 \gamma |\mathcal{H}|$, showing that Theorem 4.2 requires $k \ge 2$. -/
theorem exists_counterexample_semirandom_k_eq_one {n : ℕ} (H : Finset (Fin 1 → Fin n))
    (b : (Fin 1 → Fin n) → ℝ) (hb : ∀ U ∈ H, b U = 1 ∨ b U = -1)
    {γ : ℝ} (hγ : γ < 1 / 2) (hH : H.Nonempty) (R : ℕ) :
    ∃ D : Ω[Fin n] →
      ℝ, IsLocalPseudoDist R D ∧ 2 * γ * (H.card : ℝ) < pseudoExpect D (xorPoly H b) := by
  classical
  -- Choose `x i = decide (b (fun _ ↦ i) = -1)` so `σ (x i) = b (fun _ ↦ i)` for all `U ∈ H`!
  let x₀ : Ω[Fin n] := fun i ↦ decide (b (fun _ ↦ i) = -1)
  let D : Ω[Fin n] → ℝ := fun x ↦ if x = x₀ then 1 else 0
  have hD : IsLocalPseudoDist R D := by
    rw [isLocalPseudoDist_iff]
    refine ⟨?_, ?_⟩
    · simp [pseudoExpect_def, D]
    · intro f hf _; simp [pseudoExpect_def, D, hf x₀]
  refine ⟨D, hD, ?_⟩
  have hpe : pseudoExpect D (xorPoly H b) = (H.card : ℝ) := by
    rw [show pseudoExpect D (xorPoly H b) = xorPoly H b x₀ by simp [pseudoExpect_def, D],
      xorPoly_def]
    calc (∑ U ∈ H, b U * tupleMonomial U x₀) = ∑ _U ∈ H, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          have hU_eq : U = (fun _ : Fin 1 ↦ U 0) :=
            funext fun j ↦ congrArg U (Subsingleton.elim j 0)
          rw [tupleMonomial_def, Fin.prod_univ_one]
          rcases hb U hU with h1 | hn1
          · have hne : b (fun _ ↦ U 0) ≠ -1 := by rw [← hU_eq, h1]; norm_num
            simp [x₀, h1, hne, signVal_false]
          · have heq : b (fun _ ↦ U 0) = -1 := by rw [← hU_eq, hn1]
            simp [x₀, hn1, heq, signVal_true]
      _ = (H.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hpe]
  have hpos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hH)
  nlinarith

end Papers.arxiv_2608_18048
