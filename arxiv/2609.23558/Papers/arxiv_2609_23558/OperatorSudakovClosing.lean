module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23558.Localization

/-!
# Section 6 Closing Ratio Bound and Equal-Rank Projection Witness

This module formalizes the Section 6 closing deduction of `arXiv:2609.23558v2` (*Operator-norm
Sudakov minoration for Gaussian chaos of order two*) under standard Lean axioms:

1. **Closing operator-norm Sudakov bound from Hilbert–Schmidt Sudakov on subsets
   (`op_sudakov_of_hilbertSchmidt_sudakov_on_subsets`, Section 6, eqs. `(6.3)`–`(6.6)`)**:
   combining dyadic scale localization (`exists_dyadic_op_scale_cluster`), Hilbert–Schmidt net
   pigeonhole localization (`eq:localized-family`), common-row block compression
   (`exists_common_block_compression`), the bounded-radius row estimate
   (`bounded_row_sqrt_log_card_le` with `L = 8704`), and the closing quadratic inequality
   `y ^ 2 ≤ A₀ * x * y + B₀ * Λ_hs ^ 2 * x ^ 2` yields universal constants `D₁, D₂ > 0` such that
   subset Hilbert–Schmidt Sudakov with constant `Λ_hs` implies subset operator-norm Sudakov with
   constant `D₁ + D₂ * Λ_hs`.
2. **Non-degenerate equal-rank orthogonal projection witness
   (`exists_nontrivial_equal_rank_projections_witness`)**:
   explicit pair of non-commuting rank-`1` orthogonal projections in `Matrix (Fin 2) (Fin 2) ℝ`
   separated by `1 / 2` in operator norm, witnessing non-vacuity of Corollary 6.3.

## Main declarations

- `Papers.arxiv_2609_23558.op_sudakov_of_hilbertSchmidt_sudakov_on_subsets`
- `Papers.arxiv_2609_23558.exists_nontrivial_equal_rank_projections_witness`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`:
  - Section 6, Proof of Theorem 1.1 (`\label{thm:main}`, eqs. `(6.3)`–`(6.6)`, lines 821–870):
    `op_sudakov_of_hilbertSchmidt_sudakov_on_subsets`.
  - Section 6, Corollary 6.3 non-vacuity witness (`\label{cor:projections}`, lines 883–891):
    `exists_nontrivial_equal_rank_projections_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_23558

/-! ### 1. Private Helpers for Maximal Frobenius Nets and the Closing Quadratic -/

private lemma exists_maximal_frob_separated {d n : ℕ}
    (E : Finset (Matrix (Fin d) (Fin n) ℝ)) {u : ℝ} (hu : 0 < u) :
    ∃ N ⊆ E,
      (∀ A ∈ N, ∀ B ∈ N, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B)) ∧
      (∀ A ∈ E, ∃ B ∈ N, Matrix.matrixFrobNorm (A - B) < u) := by
  classical
  let ℱ := E.powerset.filter fun U ↦
    ∀ A ∈ U, ∀ B ∈ U, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B)
  obtain ⟨N, hN_mem, hN_max⟩ := Finset.exists_max_image ℱ Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E, by simp⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hN_mem
  refine ⟨N, hN_mem.1, hN_mem.2, fun A hA ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hAN : A ∉ N := fun hAN ↦ by
    have := hno A hAN
    rw [sub_self, Matrix.matrixFrobNorm_zero] at this
    linarith
  have hcard := hN_max (insert A N) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hN_mem.1), fun X hX Y hY hXY ↦ by
      rcases Finset.mem_insert.mp hX with rfl | hXN <;>
        rcases Finset.mem_insert.mp hY with rfl | hYN
      · exact absurd rfl hXY
      · exact hno Y hYN
      · rw [← neg_sub, Matrix.matrixFrobNorm_neg]; exact hno X hXN
      · exact hN_mem.2 X hXN Y hYN hXY⟩)
  rw [Finset.card_insert_of_notMem hAN] at hcard
  omega

private lemma closing_quadratic_le {x y A₀ B₀ Λ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hA : 0 < A₀) (hB : 0 < B₀) (hΛ : 0 < Λ)
    (hquad : y ^ 2 ≤ A₀ * x * y + B₀ * Λ ^ 2 * x ^ 2) :
    y ≤ (A₀ + Real.sqrt B₀ * Λ) * x := by
  by_contra hgt; push Not at hgt
  have hterm_pos : 0 < Real.sqrt B₀ * Λ * x := by positivity
  have hlt1 : Real.sqrt B₀ * Λ * x < y := by nlinarith
  have hsq : B₀ * Λ ^ 2 * x ^ 2 < Real.sqrt B₀ * Λ * x * y := by
    have h1 := mul_lt_mul_of_pos_left hlt1 hterm_pos
    have h2 : (Real.sqrt B₀ * Λ * x) * (Real.sqrt B₀ * Λ * x) = B₀ * Λ ^ 2 * x ^ 2 := by
      calc (Real.sqrt B₀ * Λ * x) * (Real.sqrt B₀ * Λ * x)
          = (Real.sqrt B₀ * Real.sqrt B₀) * Λ ^ 2 * x ^ 2 := by ring
        _ = B₀ * Λ ^ 2 * x ^ 2 := by rw [Real.mul_self_sqrt hB.le]
    linarith
  have hgt_mul : (A₀ + Real.sqrt B₀ * Λ) * x * y < y ^ 2 := by
    rw [sq]; exact mul_lt_mul_of_pos_right hgt hy
  linarith

private lemma log_frob_net_card_le {d n : ℕ}
    {T N : Finset (Matrix (Fin d) (Fin n) ℝ)} {Λ_hs q u : ℝ}
    (hΛ : 0 < Λ_hs) (hM : 0 < bilinearGaussianWidth T) (hq : 0 < q)
    (hN_sub : N ⊆ T)
    (hu_eq : u = 2 * Λ_hs * bilinearGaussianWidth T / (q / 8) ^ ((1 : ℝ) / 4))
    (hN_sep : ∀ A ∈ N, ∀ B ∈ N, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B))
    (hHS : ∀ E ⊆ T, 2 ≤ E.card → ∀ v : ℝ, 0 < v →
      (∀ A ∈ E, ∀ B ∈ E, A ≠ B → v ≤ Matrix.matrixFrobNorm (A - B)) →
      v * (Real.log (E.card : ℝ)) ^ ((1 : ℝ) / 4) ≤ Λ_hs * bilinearGaussianWidth T) :
    Real.log (N.card : ℝ) ≤ q / 8 := by
  by_cases hN2 : 2 ≤ N.card
  · have hq8_pos : 0 < q / 8 := by linarith
    have hdenom_pos : 0 < (q / 8) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hq8_pos _
    have hbound := hHS N hN_sub hN2 u (by rw [hu_eq]; positivity) hN_sep
    rw [hu_eq] at hbound
    have hlogN_pos : 0 < Real.log (N.card : ℝ) :=
      Real.log_pos (by have : (2 : ℝ) ≤ (N.card : ℝ) := (by exact_mod_cast hN2); linarith)
    have hpow_le : (Real.log (N.card : ℝ)) ^ ((1 : ℝ) / 4) ≤ (q / 8) ^ ((1 : ℝ) / 4) := by
      have hmul : 2 * (Λ_hs * bilinearGaussianWidth T) *
          ((Real.log (N.card : ℝ)) ^ ((1 : ℝ) / 4) / (q / 8) ^ ((1 : ℝ) / 4)) ≤
          Λ_hs * bilinearGaussianWidth T := by
        calc 2 * (Λ_hs * bilinearGaussianWidth T) *
              ((Real.log (N.card : ℝ)) ^ ((1 : ℝ) / 4) / (q / 8) ^ ((1 : ℝ) / 4))
            = (2 * Λ_hs * bilinearGaussianWidth T / (q / 8) ^ ((1 : ℝ) / 4)) *
              (Real.log (N.card : ℝ)) ^ ((1 : ℝ) / 4) := by ring
          _ ≤ Λ_hs * bilinearGaussianWidth T := hbound
      have hratio : (Real.log (N.card : ℝ)) ^ ((1 : ℝ) / 4) / (q / 8) ^ ((1 : ℝ) / 4) ≤ 1 := by
        have hLM : 0 < Λ_hs * bilinearGaussianWidth T := mul_pos hΛ hM
        nlinarith [div_nonneg (Real.rpow_nonneg hlogN_pos.le ((1 : ℝ) / 4)) hdenom_pos.le]
      exact (div_le_one hdenom_pos).mp hratio
    have hpow4 := pow_le_pow_left₀ (Real.rpow_nonneg hlogN_pos.le _) hpow_le 4
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlogN_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hq8_pos.le] at hpow4
    norm_num at hpow4; exact hpow4
  · have hlog_le : Real.log (N.card : ℝ) ≤ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : N.card ≤ 1) with h | h <;> simp [h]
    linarith

private lemma frob_sq_ratio_le {Λ_hs M q s u : ℝ}
    (hΛ : 0 < Λ_hs) (hM : 0 < M) (hq : 0 < q) (hs : 0 < s)
    (hu_eq : u = 2 * Λ_hs * M / (q / 8) ^ ((1 : ℝ) / 4)) :
    (2 * u) ^ 2 / s ^ 2 ≤ 48 * Λ_hs ^ 2 * (M / s) ^ 2 / Real.sqrt q := by
  have hq8_pos : 0 < q / 8 := by linarith
  have hy_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsq_denom : ((q / 8) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt q / Real.sqrt 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq8_pos.le]; norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hq.le]
  have hsqrt8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt8_le : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2u_sq : (2 * u) ^ 2 / s ^ 2 =
      16 * Real.sqrt 8 * Λ_hs ^ 2 * (M / s) ^ 2 / Real.sqrt q := by
    rw [hu_eq]
    have hne1 : (q / 8) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hq8_pos _).ne'
    calc (2 * (2 * Λ_hs * M / (q / 8) ^ ((1 : ℝ) / 4))) ^ 2 / s ^ 2
        = (16 * Λ_hs ^ 2 * M ^ 2 / ((q / 8) ^ ((1 : ℝ) / 4)) ^ 2) / s ^ 2 := by
          field_simp [hne1, hs.ne']; ring
      _ = (16 * Λ_hs ^ 2 * M ^ 2 / (Real.sqrt q / Real.sqrt 8)) / s ^ 2 := by rw [hsq_denom]
      _ = 16 * Real.sqrt 8 * Λ_hs ^ 2 * (M / s) ^ 2 / Real.sqrt q := by
          field_simp [hs.ne', hy_pos.ne', hsqrt8_pos.ne']
  rw [h2u_sq]
  have hfac : 0 ≤ Λ_hs ^ 2 * (M / s) ^ 2 := by positivity
  exact div_le_div_of_nonneg_right (by nlinarith) hy_pos.le

/-! ### 2. Section 6 Closing Ratio Bound (`\label{thm:main}`, eqs. `(6.3)`–`(6.6)`) -/

/-- **Section 6 closing ratio bound**: there exist universal constants `D₁, D₂ > 0` such that
for every finite family `T : Finset (Matrix (Fin d) (Fin n) ℝ)` and every `Λ_hs > 0`, if every
`u`-Hilbert–Schmidt-separated subset `E ⊆ T` (`2 ≤ E.card`) satisfies
`u * (log |E|)^(1/4) ≤ Λ_hs * S(T)`, then every `a`-operator-norm-separated subset `E ⊆ T`
(`2 ≤ E.card`) satisfies `a * √(log |E|) ≤ (D₁ + D₂ * Λ_hs) * S(T)`. -/
theorem op_sudakov_of_hilbertSchmidt_sudakov_on_subsets :
    ∃ D₁ D₂ : ℝ, 0 < D₁ ∧ 0 < D₂ ∧
      ∀ {d n : ℕ} {T : Finset (Matrix (Fin d) (Fin n) ℝ)} {Λ_hs : ℝ} (_hΛ : 0 < Λ_hs),
        (∀ E ⊆ T, 2 ≤ E.card → ∀ u : ℝ, 0 < u →
          (∀ A ∈ E, ∀ B ∈ E, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B)) →
          u * (Real.log (E.card : ℝ)) ^ ((1 : ℝ) / 4) ≤ Λ_hs * bilinearGaussianWidth T) →
        ∀ E ⊆ T, 2 ≤ E.card → ∀ a : ℝ, 0 < a →
          (∀ A ∈ E, ∀ B ∈ E, A ≠ B → a ≤ ‖A - B‖) →
          a * Real.sqrt (Real.log (E.card : ℝ)) ≤
            (D₁ + D₂ * Λ_hs) * bilinearGaussianWidth T := by
  classical
  obtain ⟨C_row, hC_row_pos, hrow⟩ :=
    bounded_row_sqrt_log_card_le (L := (8704 : ℝ)) (by norm_num)
  let A₀ : ℝ := max (4 * Real.pi) (2 * C_row * ((1 + (2 : ℝ) ^ 54) * Real.pi + 3072))
  let B₀ : ℝ := 2 * C_row * (48 * (2 : ℝ) ^ 54)
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  refine ⟨A₀, Real.sqrt B₀, hA₀_pos, Real.sqrt_pos.mpr hB₀_pos, ?_⟩
  intro d n T Λ_hs hΛ hHS E hET hE_card a ha hE_sep
  set M : ℝ := bilinearGaussianWidth T
  -- Step 1: Lemma 6.1 (dyadic scale localization)
  obtain ⟨s, q, E₀, has, hq_pos, hE₀E, hE₀_card, hE₀_sep, hdyadic, hE₀_log, hE₀_diam⟩ :=
    exists_dyadic_op_scale_cluster hE_card ha hE_sep
  have hs_pos : 0 < s := lt_of_lt_of_le ha has
  have hE₀T : E₀ ⊆ T := hE₀E.trans hET
  -- Step 2: Two-point lower bound M ≥ s / π
  obtain ⟨A₀', hA₀', B₀', hB₀', hAB₀⟩ := Finset.one_lt_card.mp hE₀_card
  have hM_ge : (1 / Real.pi) * s ≤ M := by
    have h1 := one_div_pi_mul_opNorm_sub_le_bilinearGaussianWidth_pair A₀' B₀'
    have h2 := bilinearGaussianWidth_mono ⟨A₀', Finset.mem_insert_self A₀' {B₀'}⟩
      (Finset.insert_subset (hE₀T hA₀') (Finset.singleton_subset_iff.mpr (hE₀T hB₀')))
    have h3 : (1 / Real.pi) * s ≤ (1 / Real.pi) * ‖A₀' - B₀'‖ :=
      mul_le_mul_of_nonneg_left (hE₀_sep A₀' hA₀' B₀' hB₀' hAB₀) (by positivity)
    exact (h3.trans h1).trans h2
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge
  set x : ℝ := M / s
  set y : ℝ := Real.sqrt q
  have hx_pos : 0 < x := div_pos hM_pos hs_pos
  have hy_pos : 0 < y := Real.sqrt_pos.mpr hq_pos
  have hx_ge_inv_pi : 1 / Real.pi ≤ x := by
    rw [div_le_div_iff₀ Real.pi_pos hs_pos]
    have hpi : s ≤ Real.pi * M := by
      have := mul_le_mul_of_nonneg_left hM_ge Real.pi_pos.le
      field_simp [Real.pi_pos.ne'] at this
      linarith
    linarith
  have hone_le_pi_x : 1 ≤ Real.pi * x := by
    have := mul_le_mul_of_nonneg_left hx_ge_inv_pi Real.pi_pos.le
    field_simp [Real.pi_pos.ne'] at this
    linarith
  -- It suffices to show y ≤ (A₀ + √B₀ * Λ_hs) * x.
  suffices hy_le : y ≤ (A₀ + Real.sqrt B₀ * Λ_hs) * x by
    have hmul : s * y ≤ (A₀ + Real.sqrt B₀ * Λ_hs) * M := by
      calc s * y ≤ s * ((A₀ + Real.sqrt B₀ * Λ_hs) * x) :=
            mul_le_mul_of_nonneg_left hy_le hs_pos.le
        _ = (A₀ + Real.sqrt B₀ * Λ_hs) * M := by dsimp only [x]; field_simp [hs_pos.ne']
    exact hdyadic.trans hmul
  -- Step 3: Small entropy case q ≤ 16
  by_cases hq16 : q ≤ 16
  · have hy4 : y ≤ 4 := by
      dsimp only [y]
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have h4pi_le : 4 * Real.pi ≤ A₀ := le_max_left _ _
    have h1 : y ≤ A₀ * x := by nlinarith [Real.pi_pos]
    have h2 : 0 ≤ Real.sqrt B₀ * Λ_hs * x := by positivity
    linarith
  -- Step 4: Main case 16 < q — Hilbert–Schmidt net and pigeonhole
  push Not at hq16
  set u : ℝ := 2 * Λ_hs * M / (q / 8) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := by
    have hq8 : 0 < q / 8 := by linarith
    have hpow : 0 < (q / 8) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hq8 _
    exact div_pos (by positivity) hpow
  obtain ⟨N, hNE₀, hN_sep, hN_cov⟩ := exists_maximal_frob_separated E₀ hu_pos
  have hNT : N ⊆ T := hNE₀.trans hE₀T
  have hN_log : Real.log (N.card : ℝ) ≤ q / 8 :=
    log_frob_net_card_le hΛ hM_pos hq_pos hNT rfl hN_sep hHS
  have hE₀_ne : E₀.Nonempty := Finset.card_pos.mp (by omega)
  have hN_ne : N.Nonempty := by
    obtain ⟨A, hA⟩ := hE₀_ne
    obtain ⟨B, hB, _⟩ := hN_cov A hA
    exact ⟨B, hB⟩
  let ball : Matrix (Fin d) (Fin n) ℝ → Finset (Matrix (Fin d) (Fin n) ℝ) :=
    fun B ↦ E₀.filter fun A ↦ Matrix.matrixFrobNorm (A - B) < u
  obtain ⟨B_star, hB_star_N, hB_star_max⟩ :=
    Finset.exists_max_image N (fun B ↦ (ball B).card) hN_ne
  let S₁ : Finset (Matrix (Fin d) (Fin n) ℝ) := ball B_star
  have hS₁E₀ : S₁ ⊆ E₀ := Finset.filter_subset _ E₀
  have hS₁T : S₁ ⊆ T := hS₁E₀.trans hE₀T
  have hE₀_sub_union : E₀ ⊆ N.biUnion ball := by
    intro A hA
    obtain ⟨B, hBN, hAB⟩ := hN_cov A hA
    exact Finset.mem_biUnion.mpr ⟨B, hBN, Finset.mem_filter.mpr ⟨hA, hAB⟩⟩
  have hE₀_card_le : E₀.card ≤ N.card * S₁.card := by
    calc E₀.card ≤ (N.biUnion ball).card := Finset.card_le_card hE₀_sub_union
      _ ≤ ∑ B ∈ N, (ball B).card := Finset.card_biUnion_le
      _ ≤ ∑ _B ∈ N, S₁.card := Finset.sum_le_sum fun B hB ↦ hB_star_max B hB
      _ = N.card * S₁.card := by simp
  have hS₁_pos_nat : 0 < S₁.card := by
    by_contra h0
    have hS0 : S₁.card = 0 := by omega
    rw [hS0, mul_zero] at hE₀_card_le; omega
  have hS₁_log : (5 / 8 : ℝ) * q ≤ Real.log (S₁.card : ℝ) := by
    have hN_pos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN_ne.card_pos
    have hS₁_pos : (0 : ℝ) < (S₁.card : ℝ) := Nat.cast_pos.mpr hS₁_pos_nat
    have hE₀_pos : (0 : ℝ) < (E₀.card : ℝ) := Nat.cast_pos.mpr hE₀_ne.card_pos
    have hlog_le := Real.log_le_log hE₀_pos
      (by exact_mod_cast hE₀_card_le : (E₀.card : ℝ) ≤ (N.card : ℝ) * (S₁.card : ℝ))
    rw [Real.log_mul hN_pos.ne' hS₁_pos.ne'] at hlog_le; linarith
  have hS₁_card2 : 2 ≤ S₁.card := by
    by_contra hlt
    have hlog0 : Real.log (S₁.card : ℝ) ≤ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : S₁.card ≤ 1) with h | h <;> simp [h]
    linarith
  -- Step 5: Translate S₁ so that 0 ∈ E₁
  obtain ⟨A_star, hA_star⟩ := Finset.card_pos.mp hS₁_pos_nat
  let E₁ : Finset (Matrix (Fin d) (Fin n) ℝ) := S₁.image (fun A ↦ A - A_star)
  have hE₁_card : E₁.card = S₁.card :=
    Finset.card_image_of_injective S₁ (fun _ _ h ↦ sub_left_inj.mp h)
  have hE₁_card2 : 2 ≤ E₁.card := by omega
  have h0_mem_E₁ : (0 : Matrix (Fin d) (Fin n) ℝ) ∈ E₁ :=
    Finset.mem_image.mpr ⟨A_star, hA_star, sub_self A_star⟩
  have hW_E₁ : absBilinearGaussianWidth E₁ ≤ 2 * M := by
    have h1 := absBilinearGaussianWidth_le_two_mul_bilinearGaussianWidth h0_mem_E₁
    have h2 : bilinearGaussianWidth E₁ = bilinearGaussianWidth S₁ :=
      bilinearGaussianWidth_image_sub S₁ A_star
    have h3 : bilinearGaussianWidth S₁ ≤ M := bilinearGaussianWidth_mono ⟨A_star, hA_star⟩ hS₁T
    linarith
  -- Step 6: Common-row block compression (Lemma 5.1)
  let m : ℕ := E₁.card
  let f : Fin m → Matrix (Fin d) (Fin n) ℝ := fun i ↦ (E₁.equivFin.symm i).1
  have hf_img : Finset.univ.image f = E₁ := by
    ext X
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨i, rfl⟩; exact (E₁.equivFin.symm i).2
    · intro hX; exact ⟨E₁.equivFin ⟨X, hX⟩, by simp⟩
  have hf_sep : ∀ i j : Fin m, i ≠ j → s ≤ ‖f i - f j‖ := by
    intro i j hij
    have hne : f i ≠ f j := fun h ↦ hij (E₁.equivFin.symm.injective (Subtype.ext h))
    obtain ⟨Ai, hAi, hfi⟩ := Finset.mem_image.mp (E₁.equivFin.symm i).2
    obtain ⟨Aj, hAj, hfj⟩ := Finset.mem_image.mp (E₁.equivFin.symm j).2
    have hsub : f i - f j = Ai - Aj := by dsimp only [f]; rw [← hfi, ← hfj]; abel
    rw [hsub]
    exact hE₀_sep Ai (hS₁E₀ hAi) Aj (hS₁E₀ hAj)
      (fun h ↦ hne (by dsimp only [f]; rw [← hfi, ← hfj, h]))
  have hf_op : ∀ i : Fin m, ‖f i‖ ≤ 4 * s := by
    intro i
    obtain ⟨Ai, hAi, hfi⟩ := Finset.mem_image.mp (E₁.equivFin.symm i).2
    dsimp only [f]; rw [← hfi]
    exact hE₀_diam Ai (hS₁E₀ hAi) A_star (hS₁E₀ hA_star)
  have hf_frob : ∀ i : Fin m, Matrix.matrixFrobNorm (f i) ≤ 2 * u := by
    intro i
    obtain ⟨Ai, hAi, hfi⟩ := Finset.mem_image.mp (E₁.equivFin.symm i).2
    have hAi_lt : Matrix.matrixFrobNorm (Ai - B_star) < u := (Finset.mem_filter.mp hAi).2
    have hAs_lt : Matrix.matrixFrobNorm (A_star - B_star) < u := (Finset.mem_filter.mp hA_star).2
    dsimp only [f]; rw [← hfi, show Ai - A_star = (Ai - B_star) + -(A_star - B_star) by abel]
    have htri := Matrix.matrixFrobNorm_add_le (Ai - B_star) (-(A_star - B_star))
    rw [Matrix.matrixFrobNorm_neg] at htri
    linarith
  obtain ⟨k, N_col, F, hk1, hk_ub, hF_sq, hF_log_imp, hF_sep, hF_op, hF_W⟩ :=
    exists_common_block_compression (m := m) (by omega) hs_pos (L := (4 : ℝ)) (by norm_num)
      (H := 2 * u) (by positivity) f hf_sep hf_op hf_frob
  rw [hf_img] at hF_W
  have hF_ne : 1 ≤ F.card := by
    by_contra h0
    have hF0 : F.card = 0 := by omega
    rw [hF0] at hF_sq
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hE₁_card2
    norm_num at hF_sq; linarith
  have hF_log_ge : q / 4 ≤ Real.log (F.card : ℝ) := by
    have hlogm : (5 / 8 : ℝ) * q ≤ Real.log (m : ℝ) := by
      dsimp only [m]; rw [hE₁_card]; exact hS₁_log
    have hlog_div : Real.log ((m : ℝ) / 2) = Real.log (m : ℝ) - Real.log 2 :=
      Real.log_div (by exact_mod_cast (show 0 < m by omega) : (0 : ℝ) < (m : ℝ)).ne' (by norm_num)
    have hlog2_lt : Real.log 2 ≤ (2 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hhalf := hF_log_imp hE₁_card2
    rw [hlog_div] at hhalf; linarith
  -- Step 7: Apply Corollary 4.4 (`bounded_row_sqrt_log_card_le`) with L = 8704
  have hs'_pos : 0 < (1 / 128 : ℝ) * s := by positivity
  have hrow_F := hrow hk1 hs'_pos F hF_ne hF_sep (fun X hX ↦ by linarith [hF_op X hX])
  have hy_half_le : y / 2 ≤ Real.sqrt (Real.log (F.card : ℝ)) := by
    have hsqrt_q4 : y / 2 = Real.sqrt (q / 4) := by
      dsimp only [y]
      rw [Real.sqrt_div hq_pos.le,
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hsqrt_q4]; exact Real.sqrt_le_sqrt hF_log_ge
  have hWF_div : absBilinearGaussianWidth F / ((1 / 128 : ℝ) * s) ≤ 3072 * x := by
    have hWF24 : absBilinearGaussianWidth F ≤ 24 * M := by linarith
    calc absBilinearGaussianWidth F / ((1 / 128 : ℝ) * s)
        ≤ (24 * M) / ((1 / 128 : ℝ) * s) := div_le_div_of_nonneg_right hWF24 hs'_pos.le
      _ = 3072 * x := by dsimp only [x]; field_simp [hs_pos.ne']; ring
  have hk_bound : (k : ℝ) ≤ (2 : ℝ) ^ 54 + 48 * (2 : ℝ) ^ 54 * Λ_hs ^ 2 * x ^ 2 / y := by
    have hfrob_ratio := frob_sq_ratio_le hΛ hM_pos hq_pos hs_pos (u := u) rfl
    have hmul := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hfrob_ratio)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 54)
    refine hk_ub.trans (hmul.trans_eq ?_)
    dsimp only [x, y]; ring
  have hinner : 1 + (k : ℝ) + absBilinearGaussianWidth F / ((1 / 128 : ℝ) * s) ≤
      ((1 + (2 : ℝ) ^ 54) * Real.pi + 3072) * x +
        (48 * (2 : ℝ) ^ 54) * Λ_hs ^ 2 * x ^ 2 / y := by
    have hconst : (1 + (2 : ℝ) ^ 54 : ℝ) ≤ (1 + (2 : ℝ) ^ 54) * (Real.pi * x) :=
      le_mul_of_one_le_right (by positivity) hone_le_pi_x
    linarith
  have hy_bound : y ≤ A₀ * x + B₀ * Λ_hs ^ 2 * x ^ 2 / y := by
    have hA_ge : 2 * C_row * ((1 + (2 : ℝ) ^ 54) * Real.pi + 3072) ≤ A₀ := le_max_right _ _
    have hy2 : y ≤ 2 * C_row * (1 + (k : ℝ) + absBilinearGaussianWidth F / ((1 / 128 : ℝ) * s)) :=
      by linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * C_row)
    have hstep1 : y ≤ 2 * C_row * ((1 + (2 : ℝ) ^ 54) * Real.pi + 3072) * x +
        B₀ * Λ_hs ^ 2 * x ^ 2 / y := by
      dsimp only [B₀]; exact (hy2.trans hmul).trans_eq (by ring)
    have hstep2 : 2 * C_row * ((1 + (2 : ℝ) ^ 54) * Real.pi + 3072) * x ≤ A₀ * x :=
      mul_le_mul_of_nonneg_right hA_ge hx_pos.le
    linarith
  -- Step 8: Solve the closing quadratic inequality
  have hquad : y ^ 2 ≤ A₀ * x * y + B₀ * Λ_hs ^ 2 * x ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hy_bound hy_pos.le
    have hcancel : B₀ * Λ_hs ^ 2 * x ^ 2 / y * y = B₀ * Λ_hs ^ 2 * x ^ 2 :=
      div_mul_cancel₀ _ hy_pos.ne'
    nlinarith
  exact closing_quadratic_le hx_pos hy_pos hA₀_pos hB₀_pos hΛ hquad

/-! ### 3. Non-Degenerate Equal-Rank Orthogonal Projections Witness -/

private lemma abs_entry_le_opNorm {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (i : Fin d) (j : Fin n) : |M i j| ≤ ‖M‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have happly : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M ej).ofLp i =
      M i j := by
    change (M *ᵥ ej.ofLp) i = M i j
    simp [ej, Matrix.mulVec, dotProduct]
  calc |M i j|
      = ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M ej).ofLp i‖ := by
          rw [happly, Real.norm_eq_abs]
    _ ≤ ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M ej‖ :=
          PiLp.norm_apply_le _ i
    _ ≤ ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M‖ * ‖ej‖ :=
          ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M).le_opNorm ej
    _ = ‖M‖ := by rw [hej_norm, mul_one]; rfl

private lemma rank_eq_one_of_range_eq_span {M : Matrix (Fin 2) (Fin 2) ℝ}
    {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hsub : ∀ x : Fin 2 → ℝ, M *ᵥ x ∈ Submodule.span ℝ ({v} : Set (Fin 2 → ℝ)))
    (hmem : ∃ x : Fin 2 → ℝ, M *ᵥ x = v) :
    M.rank = 1 := by
  have hrange : LinearMap.range M.mulVecLin = Submodule.span ℝ ({v} : Set (Fin 2 → ℝ)) := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨x, rfl⟩
      exact hsub x
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hmem
  rw [Matrix.rank, hrange, finrank_span_singleton hv]

/-- **Non-degenerate equal-rank projections witness**: there exist two symmetric, idempotent,
rank-`1`, non-commuting matrices `P 0, P 1 : Matrix (Fin 2) (Fin 2) ℝ` with `1 / 2 ≤ ‖P 0 - P 1‖`,
witnessing non-vacuity of Corollary 6.3. -/
theorem exists_nontrivial_equal_rank_projections_witness :
    ∃ (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i : Fin 2, (P i).IsSymm) ∧
      (∀ i : Fin 2, P i * P i = P i) ∧
      (∀ i : Fin 2, (P i).rank = 1) ∧
      (∀ i j : Fin 2, i ≠ j → (1 / 2 : ℝ) ≤ ‖P i - P j‖) ∧
      P 0 * P 1 ≠ P 1 * P 0 := by
  let P0 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 0]
  let P1 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![P0, P1]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · ext a b; fin_cases a <;> fin_cases b <;> simp [P, P0]
    · ext a b; fin_cases a <;> fin_cases b <;> simp [P, P1]
  · intro i; fin_cases i
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [P, P0, Matrix.mul_apply, Fin.sum_univ_two]
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [P, P1, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro i; fin_cases i
    · refine rank_eq_one_of_range_eq_span (v := ![(1 : ℝ), 0])
        (fun h ↦ by have := congrFun h 0; norm_num at this)
        (fun x ↦ Submodule.mem_span_singleton.mpr ⟨x 0, by
          ext a; fin_cases a <;> simp [P, P0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩)
        ⟨![(1 : ℝ), 0], by
          ext a; fin_cases a <;> simp [P, P0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    · refine rank_eq_one_of_range_eq_span (v := ![(1 : ℝ), 1])
        (fun h ↦ by have := congrFun h 0; norm_num at this)
        (fun x ↦ Submodule.mem_span_singleton.mpr ⟨(x 0 + x 1) / 2, by
          ext a; fin_cases a <;>
            simp [P, P1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring⟩)
        ⟨![(1 : ℝ), 1], by
          ext a; fin_cases a <;>
            simp [P, P1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num⟩
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have h := abs_entry_le_opNorm (P 0 - P 1) 0 0
      rw [show (P 0 - P 1) 0 0 = (1 / 2 : ℝ) by simp [P, P0, P1]; norm_num] at h
      simpa using h
    · have h := abs_entry_le_opNorm (P 1 - P 0) 0 0
      rw [show (P 1 - P 0) 0 0 = -(1 / 2 : ℝ) by simp [P, P0, P1]; norm_num] at h
      simpa using h
    · exact absurd rfl hij
  · intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [P, P0, P1, Matrix.mul_apply, Fin.sum_univ_two] at h01

end Papers.arxiv_2609_23558
