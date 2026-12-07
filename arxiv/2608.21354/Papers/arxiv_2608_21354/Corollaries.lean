module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Verreault, "Almost sure upper bound
   for sums of random multiplicative functions and critical chaos", arXiv:2608.21354 (v2),
   https://arxiv.org/abs/2608.21354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21354.MainTheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Corollaries of the Main Result and Canonical Realizations (Section 1.3)

This module formalizes all corollaries of Section 1.3 (`main.tex:187-241`) and concrete canonical
realizations of William Verreault, *"Almost sure upper bound for sums of random multiplicative
functions and critical chaos"* (`arXiv:2608.21354v2`), under standard Lean axioms:

* **Corollary 1.2 (`main.tex:190-218`)**:
  - `corollary_explicit_bound`: for every `ε > 0`, almost surely eventually
    `‖M_f(x)‖ ≤ C √x (log₂ x)^{1/4} log₃ x log₄ x (log₅ x)^{1/2 + ε}` with deterministic `C > 0`;
  - `corollary_iterated_log_o1`: almost surely, for every `δ > 0`, eventually
    `‖M_f(x)‖ ≤ √x (log₂ x)^{1/4} (log₃ x)^{1 + δ}`;
  - `corollary_harper_conjecture` and `corollary_harper_conjecture_uniform`: resolution of Harper's
    conjecture `M_f(x) ≪_ε √x (log₂ x)^{1/4 + ε}` in both Steinhaus and Rademacher models;
* **Corollary 1.3 (`main.tex:228-235`)**:
  - `corollary_limsup_quarter` (`EReal`-valued `Filter.limsup`) and
    `corollary_limsup_quarter_real` (`ℝ`-valued `Filter.limsup` with proved `IsBoundedUnder` and
    `IsCoboundedUnder`), establishing `limsup_{x → ∞} log(1 + ‖M_f(x)‖ / √x) / log₃ x = 1 / 4` a.s.
    by combining Corollary 1.2 with Harper's almost sure large-fluctuations lower bound;
* **Concrete non-vacuity witnesses (`steinhaus_main_and_corollaries_witness`,
  `rademacher_main_and_corollaries_witness`)**: instantiating `theorem_main`, Corollary 1.2, and
  Corollary 1.3 simultaneously on `(TauCeti.haarProb (ℕ → Circle), canonicalSteinhaus)` and
  `(rademacherMeasure, canonicalRademacher)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_21354

/-! ### Double dyadic condensation for iterated-logarithm series -/

private lemma summable_of_dyadic_blocks {u : ℕ → ℝ} (hu : ∀ n : ℕ, 0 ≤ u n)
    (hB : Summable (fun m : ℕ ↦ ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), u n)) :
    Summable u := by
  let B : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), u n
  have hB_nn : ∀ m : ℕ, 0 ≤ B m := fun m ↦ Finset.sum_nonneg fun n _ ↦ hu n
  have hIco_eq : ∀ M : ℕ, ∑ n ∈ Finset.Ico 1 (2 ^ M), u n = ∑ m ∈ Finset.range M, B m := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      have h2 : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right zero_lt_two (Nat.le_succ M)
      rw [← Finset.sum_Ico_consecutive u h1 h2, ih, Finset.sum_range_succ]
  refine summable_of_sum_le (c := u 0 + ∑' m : ℕ, B m) hu fun s ↦ ?_
  classical
  set M : ℕ := s.sup id + 1
  have hs_sub : s ⊆ insert 0 (Finset.Ico 1 (2 ^ M)) := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Finset.mem_insert_self 0 _
    · refine Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hn0, ?_⟩)
      have hn_le : n ≤ s.sup id := Finset.le_sup (f := id) hn
      have hn_lt_M : n < M := by dsimp [M]; omega
      exact hn_lt_M.trans (Nat.lt_two_pow_self)
  calc ∑ n ∈ s, u n
      ≤ ∑ n ∈ insert 0 (Finset.Ico 1 (2 ^ M)), u n :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun n _ _ ↦ hu n
    _ = u 0 + ∑ n ∈ Finset.Ico 1 (2 ^ M), u n :=
        Finset.sum_insert (by simp)
    _ = u 0 + ∑ m ∈ Finset.range M, B m := by rw [hIco_eq M]
    _ ≤ u 0 + ∑' m : ℕ, B m :=
        add_le_add le_rfl (hB.sum_le_tsum (Finset.range M) fun m _ ↦ hB_nn m)

private lemma summable_inv_mul_log_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ if 4 ≤ k then 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ p) else 0) := by
  let u : ℕ → ℝ := fun k ↦ if 4 ≤ k then 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ p) else 0
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hu_nn : ∀ k : ℕ, 0 ≤ u k := fun k ↦ by
    dsimp [u]
    split_ifs with hk4
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hlog_pos : 0 < Real.log (k : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < k by omega))
      positivity
    · exact le_rfl
  refine summable_of_dyadic_blocks hu_nn ?_
  have hdom : Summable (fun m : ℕ ↦ (2 : ℝ) ^ p * (m : ℝ) ^ (-p)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left ((2 : ℝ) ^ p)
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [Filter.Ici_mem_atTop 2] with m (hm2 : 2 ≤ m)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ hu_nn n)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hterm : ∀ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
      u k ≤ 1 / ((2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ p * (m : ℝ) ^ p)) := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk_lo, _⟩
    have h4_le_2m : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right zero_lt_two hm2
    have hk4 : 4 ≤ k := h4_le_2m.trans hk_lo
    have hk_ge_2m : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hk_lo
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge_2m
    have hlog_ge : (1 / 2 : ℝ) * (m : ℝ) ≤ Real.log (k : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ m) ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by positivity) hk_ge_2m
      rw [Real.log_pow] at h1
      nlinarith
    have hlog_rpow_ge : (1 / 2 : ℝ) ^ p * (m : ℝ) ^ p ≤ (Real.log (k : ℝ)) ^ p := by
      rw [← Real.mul_rpow (by norm_num) hm_pos.le]
      exact Real.rpow_le_rpow (by positivity) hlog_ge hp_pos.le
    dsimp [u]
    simp only [hk4, ↓reduceIte]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hk_ge_2m hlog_rpow_ge (by positivity) hk_pos.le)
  have hcard : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card = 2 ^ m := by
    rw [Nat.card_Ico, pow_succ]
    omega
  calc ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), u k
      ≤ ∑ _k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
          (1 / ((2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ p * (m : ℝ) ^ p))) :=
        Finset.sum_le_sum hterm
    _ = ((2 ^ m : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ p * (m : ℝ) ^ p))) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = (2 : ℝ) ^ p * (m : ℝ) ^ (-p) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg hm_pos.le]
        have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
        have hhalf_eq : (1 / 2 : ℝ) ^ p = ((2 : ℝ) ^ p)⁻¹ := by
          rw [one_div, Real.inv_rpow zero_le_two]
        rw [hhalf_eq]
        have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
        have hmp_ne : (m : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hm_pos p).ne'
        field_simp [h2m_ne, h2p_ne, hmp_ne]

private lemma summable_inv_mul_log_mul_log2_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun ℓ : ℕ ↦
      if 16 ≤ ℓ then 1 / ((ℓ : ℝ) * Real.log (ℓ : ℝ) * (log2 (ℓ : ℝ)) ^ p) else 0) := by
  let v : ℕ → ℝ := fun ℓ ↦
    if 16 ≤ ℓ then 1 / ((ℓ : ℝ) * Real.log (ℓ : ℝ) * (log2 (ℓ : ℝ)) ^ p) else 0
  let u : ℕ → ℝ := fun k ↦ if 4 ≤ k then 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ p) else 0
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hv_nn : ∀ ℓ : ℕ, 0 ≤ v ℓ := fun ℓ ↦ by
    dsimp [v]
    split_ifs with hℓ16
    · have hℓ3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 3 ≤ ℓ by omega)
      have hlog_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos (by linarith)
      have hlog2_pos : 0 < log2 (ℓ : ℝ) := log2_pos_of_three_le hℓ3
      positivity
    · exact le_rfl
  refine summable_of_dyadic_blocks hv_nn ?_
  have hdom : Summable (fun k : ℕ ↦ (2 * (2 : ℝ) ^ p) * u k) :=
    (summable_inv_mul_log_rpow hp).mul_left (2 * (2 : ℝ) ^ p)
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [Filter.Ici_mem_atTop 4] with k (hk4 : 4 ≤ k)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun ℓ _ ↦ hv_nn ℓ)]
  have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hterm : ∀ ℓ ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      v ℓ ≤ 1 / ((2 : ℝ) ^ k * ((1 / 2 : ℝ) * (k : ℝ)) *
        ((1 / 2 : ℝ) ^ p * (Real.log (k : ℝ)) ^ p)) := by
    intro ℓ hℓ
    rcases Finset.mem_Ico.mp hℓ with ⟨hℓ_lo, _⟩
    have h16_le_2k : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right zero_lt_two hk4
    have hℓ16 : 16 ≤ ℓ := h16_le_2k.trans hℓ_lo
    have hℓ_ge_2k : (2 : ℝ) ^ k ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_lo
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le (by positivity) hℓ_ge_2k
    have hlog_ge : (1 / 2 : ℝ) * (k : ℝ) ≤ Real.log (ℓ : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ k) ≤ Real.log (ℓ : ℝ) :=
        Real.log_le_log (by positivity) hℓ_ge_2k
      rw [Real.log_pow] at h1
      nlinarith
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) := by
      have hsq : (k : ℝ) ≤ ((1 / 2 : ℝ) * (k : ℝ)) ^ 2 := by nlinarith
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * (k : ℝ))] at h1
    have hlog2_ge : (1 / 2 : ℝ) * Real.log (k : ℝ) ≤ log2 (ℓ : ℝ) := by
      rw [log2_apply]
      have h1 : Real.log (Real.sqrt (k : ℝ)) ≤ Real.log (Real.log (ℓ : ℝ)) :=
        Real.log_le_log (Real.sqrt_pos.mpr hk_pos) (hsqrt_le.trans hlog_ge)
      rw [Real.log_sqrt hk_pos.le] at h1
      linarith
    have hlog2_rpow : (1 / 2 : ℝ) ^ p * (Real.log (k : ℝ)) ^ p ≤ (log2 (ℓ : ℝ)) ^ p := by
      rw [← Real.mul_rpow (by norm_num) hlogk_pos.le]
      exact Real.rpow_le_rpow (by positivity) hlog2_ge hp_pos.le
    dsimp [v]
    simp only [hℓ16, ↓reduceIte]
    have hprod1 : (2 : ℝ) ^ k * ((1 / 2 : ℝ) * (k : ℝ)) ≤ (ℓ : ℝ) * Real.log (ℓ : ℝ) :=
      mul_le_mul hℓ_ge_2k hlog_ge (by positivity) hℓ_pos.le
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hprod1 hlog2_rpow (by positivity)
        (mul_nonneg hℓ_pos.le (by linarith)))
  have hcard : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
    rw [Nat.card_Ico, pow_succ]
    omega
  have hu_k : u k = 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ p) := by
    simp only [u, hk4, ↓reduceIte]
  rw [hu_k]
  calc ∑ ℓ ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), v ℓ
      ≤ ∑ _ℓ ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          (1 / ((2 : ℝ) ^ k * ((1 / 2 : ℝ) * (k : ℝ)) *
            ((1 / 2 : ℝ) ^ p * (Real.log (k : ℝ)) ^ p))) :=
        Finset.sum_le_sum hterm
    _ = ((2 ^ k : ℕ) : ℝ) *
          (1 / ((2 : ℝ) ^ k * ((1 / 2 : ℝ) * (k : ℝ)) *
            ((1 / 2 : ℝ) ^ p * (Real.log (k : ℝ)) ^ p))) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = (2 * (2 : ℝ) ^ p) * (1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ p)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        have hhalf_eq : (1 / 2 : ℝ) ^ p = ((2 : ℝ) ^ p)⁻¹ := by
          rw [one_div, Real.inv_rpow zero_le_two]
        rw [hhalf_eq]
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
        have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
        have hlogp_ne : (Real.log (k : ℝ)) ^ p ≠ 0 := (Real.rpow_pos_of_pos hlogk_pos p).ne'
        field_simp [h2k_ne, h2p_ne, hk_pos.ne', hlogp_ne]

/-! ### Section 1.3: Corollary 1.2 (`main.tex:190-218`) -/

private lemma eventually_const_mul_log_sq_le_rpow {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, C * (Real.log u) ^ 2 ≤ u ^ δ := by
  have htend_v : Tendsto (fun u : ℝ ↦ u ^ (δ / 4)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  set M : ℝ := max 1 (Real.sqrt C * (4 / δ))
  filter_upwards [Filter.Ioi_mem_atTop (1 : ℝ),
    htend_v.eventually (Filter.Ici_mem_atTop M)] with u (hu1 : 1 < u) (hv_ge : M ≤ u ^ (δ / 4))
  have hu_pos : 0 < u := zero_lt_one.trans hu1
  set v : ℝ := u ^ (δ / 4)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hu_pos _
  have hlog_v : Real.log v = (δ / 4) * Real.log u := Real.log_rpow hu_pos (δ / 4)
  have hlog_u_le : Real.log u ≤ (4 / δ) * v := by
    have hv_sub : Real.log v ≤ v := by linarith [Real.log_le_sub_one_of_pos hv_pos]
    have h1 : Real.log u = (4 / δ) * Real.log v := by
      rw [hlog_v]; field_simp [hδ.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hv_sub (by positivity)
  have hlog_u_nn : 0 ≤ Real.log u := (Real.log_pos hu1).le
  have hM_le_v : Real.sqrt C * (4 / δ) ≤ v := (le_max_right _ _).trans hv_ge
  have hsq_M : C * (4 / δ) ^ 2 ≤ v ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hM_le_v 2
    rwa [mul_pow, Real.sq_sqrt hC.le] at h
  have hv4 : v ^ 4 = u ^ δ := by
    dsimp [v]
    rw [← Real.rpow_natCast (u ^ (δ / 4)) 4, ← Real.rpow_mul hu_pos.le]
    congr 1; ring
  calc C * (Real.log u) ^ 2
      ≤ C * ((4 / δ) * v) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_u_nn hlog_u_le 2) hC.le
    _ = (C * (4 / δ) ^ 2) * v ^ 2 := by ring
    _ ≤ v ^ 2 * v ^ 2 := mul_le_mul_of_nonneg_right hsq_M (sq_nonneg v)
    _ = v ^ 4 := by ring
    _ = u ^ δ := hv4

/-- **Explicit iterated-logarithm upper bound (Corollary 1.2, first claim, `main.tex:190-197`).**
For any Steinhaus or Rademacher RMF `f` and every `ε > 0`, there exists a deterministic constant
`C > 0` such that almost surely eventually as `x → +∞`,
`‖M_f(x)(ω)‖ ≤ C √x (log₂ x)^{1/4} log₃ x log₄ x (log₅ x)^{1/2 + ε}`. -/
theorem corollary_explicit_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ᶠ x : ℝ in atTop,
      ‖RandomMultiplicative.partialSum f x ω‖ ≤
        C * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) *
          log3 x * iterLog 4 x * (iterLog 5 x) ^ (1 / 2 + ε) := by
  set T_base : ℝ := Real.exp (Real.exp 2)
  have hT_base_ge16 : 16 ≤ T_base := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have hp := pow_le_pow_left₀ zero_le_two he1 2
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
    have he4 : (16 : ℝ) ≤ Real.exp 4 := by
      have hp := pow_le_pow_left₀ zero_le_two he1 4
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
    exact he4.trans (Real.exp_le_exp.mpr he2)
  let t₀ : ℝ → ℝ := fun t ↦ max t T_base
  let G : ℝ → ℝ := fun t ↦ t₀ t * Real.log (t₀ t) * (log2 (t₀ t)) ^ (1 / 2 + ε)
  have ht₀_ge : ∀ t : ℝ, 16 ≤ t₀ t := fun t ↦ hT_base_ge16.trans (le_max_right t T_base)
  have hlog2_t₀_ge2 : ∀ t : ℝ, 2 ≤ log2 (t₀ t) := fun t ↦ by
    have h := log2_mono (by linarith : 1 < T_base) (le_max_right t T_base)
    simpa [T_base, log2_apply] using h
  have hG_pos : ∀ t ≥ 3, 0 < G t := fun t _ ↦ by
    dsimp [G]
    have h1 : 0 < t₀ t := lt_of_lt_of_le (by norm_num) (ht₀_ge t)
    have h2 : 0 < Real.log (t₀ t) := Real.log_pos (lt_of_lt_of_le (by norm_num) (ht₀_ge t))
    have h3 : 0 < log2 (t₀ t) := lt_of_lt_of_le zero_lt_two (hlog2_t₀_ge2 t)
    exact mul_pos (mul_pos h1 h2) (Real.rpow_pos_of_pos h3 _)
  have hG_mono : MonotoneOn G (Set.Ici 3) := by
    intro s _ t _ hst
    dsimp [G]
    have hm : t₀ s ≤ t₀ t := max_le_max_right T_base hst
    have hs16 : 16 ≤ t₀ s := ht₀_ge s
    have hlog_m : Real.log (t₀ s) ≤ Real.log (t₀ t) := Real.log_le_log (by linarith) hm
    have hlog2_m : log2 (t₀ s) ≤ log2 (t₀ t) := log2_mono (by linarith) hm
    have hrpow_m : (log2 (t₀ s)) ^ (1 / 2 + ε) ≤ (log2 (t₀ t)) ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow (by linarith [hlog2_t₀_ge2 s]) hlog2_m (by positivity)
    have hlog_nn : 0 ≤ Real.log (t₀ s) := (Real.log_pos (by linarith)).le
    have ht_prod_nn : 0 ≤ t₀ t * Real.log (t₀ t) :=
      mul_nonneg (by linarith [ht₀_ge t]) (hlog_nn.trans hlog_m)
    exact mul_le_mul (mul_le_mul hm hlog_m hlog_nn (by linarith [ht₀_ge t])) hrpow_m
      (Real.rpow_nonneg (by linarith [hlog2_t₀_ge2 s]) _) ht_prod_nn
  have hG_sum : Summable (fun ℓ : ℕ ↦
      if 3 ≤ ℓ then (ℓ : ℝ) * Real.log (ℓ : ℝ) / (G (ℓ : ℝ)) ^ 2 else 0) := by
    have hp_gt1 : 1 < 1 + 2 * ε := by linarith
    have hdom := summable_inv_mul_log_mul_log2_rpow hp_gt1
    refine Summable.of_norm_bounded_eventually_nat hdom ?_
    set N_thr : ℕ := ⌈T_base⌉₊ + 16
    filter_upwards [Filter.Ici_mem_atTop N_thr] with ℓ (hℓ : N_thr ≤ ℓ)
    have hN_eq : N_thr = ⌈T_base⌉₊ + 16 := rfl
    have hℓ16 : 16 ≤ ℓ := by omega
    have hℓ3 : 3 ≤ ℓ := by omega
    have hℓ_T : T_base ≤ (ℓ : ℝ) :=
      (Nat.le_ceil T_base).trans (Nat.cast_le.mpr (show ⌈T_base⌉₊ ≤ ℓ by omega))
    have ht₀_eq : t₀ (ℓ : ℝ) = (ℓ : ℝ) := max_eq_left hℓ_T
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hlog_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos (by linarith [hT_base_ge16.trans hℓ_T])
    have hlog2_pos : 0 < log2 (ℓ : ℝ) := by
      have h := hlog2_t₀_ge2 (ℓ : ℝ)
      rw [ht₀_eq] at h; linarith
    simp only [hℓ3, hℓ16, ↓reduceIte]
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hℓ_pos.le hlog_pos.le) (sq_nonneg _))]
    refine le_of_eq ?_
    dsimp [G]
    rw [ht₀_eq]
    have hrpow_sq : ((log2 (ℓ : ℝ)) ^ (1 / 2 + ε)) ^ 2 = (log2 (ℓ : ℝ)) ^ (1 + 2 * ε) := by
      rw [← Real.rpow_natCast ((log2 (ℓ : ℝ)) ^ (1 / 2 + ε)) 2, ← Real.rpow_mul hlog2_pos.le]
      congr 1; push_cast; ring
    have hG_sq : ((ℓ : ℝ) * Real.log (ℓ : ℝ) * (log2 (ℓ : ℝ)) ^ (1 / 2 + ε)) ^ 2 =
        ((ℓ : ℝ) * Real.log (ℓ : ℝ)) *
          ((ℓ : ℝ) * Real.log (ℓ : ℝ) * (log2 (ℓ : ℝ)) ^ (1 + 2 * ε)) := by
      rw [mul_pow, hrpow_sq]; ring
    rw [hG_sq]
    have hprod_ne : (ℓ : ℝ) * Real.log (ℓ : ℝ) ≠ 0 := (mul_pos hℓ_pos hlog_pos).ne'
    have hden_ne : (ℓ : ℝ) * Real.log (ℓ : ℝ) * (log2 (ℓ : ℝ)) ^ (1 + 2 * ε) ≠ 0 :=
      (mul_pos (mul_pos hℓ_pos hlog_pos) (Real.rpow_pos_of_pos hlog2_pos _)).ne'
    field_simp [hprod_ne, hden_ne]
  obtain ⟨C, hC_pos, hae⟩ := theorem_main hf hG_pos ⟨3, le_rfl, hG_mono⟩ hG_sum
  refine ⟨C, hC_pos, ?_⟩
  have hev_log3 : ∀ᶠ x : ℝ in atTop, T_base < log3 x := by
    simpa [iterLog_three] using eventually_iterLog_gt 3 T_base
  filter_upwards [hae] with ω hω
  filter_upwards [hω, hev_log3] with x hx hlog3_gt
  have ht₀_x : t₀ (log3 x) = log3 x := max_eq_left hlog3_gt.le
  have hG_eval : G (log3 x) = log3 x * iterLog 4 x * (iterLog 5 x) ^ (1 / 2 + ε) := by
    dsimp [G]
    rw [ht₀_x]
    have h4 : Real.log (log3 x) = iterLog 4 x := by simp
    have h5 : log2 (log3 x) = iterLog 5 x := by simp [log2_apply]
    rw [h4, h5]
  calc ‖RandomMultiplicative.partialSum f x ω‖
      ≤ C * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * G (log3 x) := hx
    _ = C * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) *
          log3 x * iterLog 4 x * (iterLog 5 x) ^ (1 / 2 + ε) := by
        rw [hG_eval]; ring

/-- **Iterated-logarithm `(log₃ x)^{1 + o(1)}` bound (Corollary 1.2, second claim,
`main.tex:199-203`).** Almost surely, for every `δ > 0`, eventually as `x → +∞`,
`‖M_f(x)(ω)‖ ≤ √x (log₂ x)^{1/4} (log₃ x)^{1 + δ}`. -/
theorem corollary_iterated_log_o1 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f) :
    ∀ᵐ ω ∂μ, ∀ δ > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      ‖RandomMultiplicative.partialSum f x ω‖ ≤
        Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * (log3 x) ^ (1 + δ) := by
  obtain ⟨C, hC_pos, hae⟩ := corollary_explicit_bound hf (ε := 1 / 2) (by norm_num)
  filter_upwards [hae] with ω hω δ hδ
  have hev_u : ∀ᶠ x : ℝ in atTop, C * (Real.log (log3 x)) ^ 2 ≤ (log3 x) ^ δ := by
    have htend : Tendsto log3 atTop atTop :=
      (tendsto_iterLog_atTop 3).congr (fun x ↦ iterLog_three x)
    exact htend.eventually (eventually_const_mul_log_sq_le_rpow hC_pos hδ)
  have hev_pos5 : ∀ᶠ x : ℝ in atTop, 1 < iterLog 5 x := eventually_iterLog_gt 5 1
  have hev_pos4 : ∀ᶠ x : ℝ in atTop, 1 < iterLog 4 x := eventually_iterLog_gt 4 1
  have hev_pos3 : ∀ᶠ x : ℝ in atTop, 1 < log3 x := by
    simpa [iterLog_three] using eventually_iterLog_gt 3 1
  have hev_pos2 : ∀ᶠ x : ℝ in atTop, 1 < log2 x := by
    simpa [iterLog_two] using eventually_iterLog_gt 2 1
  filter_upwards [hω, hev_u, hev_pos5, hev_pos4, hev_pos3, hev_pos2,
    Filter.Ioi_mem_atTop (1 : ℝ)] with x hx hub h5 h4 h3 h2 hx1
  have h5_eq : (iterLog 5 x) ^ (1 / 2 + (1 / 2 : ℝ)) = iterLog 5 x := by norm_num
  rw [h5_eq] at hx
  have h5_le_4 : iterLog 5 x ≤ iterLog 4 x := by
    rw [iterLog_succ 4 x]
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans h4)]
  have h4_eq : iterLog 4 x = Real.log (log3 x) := by simp
  have hprod_le : C * iterLog 4 x * iterLog 5 x ≤ (log3 x) ^ δ := by
    calc C * iterLog 4 x * iterLog 5 x
        ≤ C * iterLog 4 x * iterLog 4 x :=
          mul_le_mul_of_nonneg_left h5_le_4 (by positivity)
      _ = C * (Real.log (log3 x)) ^ 2 := by rw [h4_eq]; ring
      _ ≤ (log3 x) ^ δ := hub
  have hlog3_pos : 0 < log3 x := zero_lt_one.trans h3
  have hrpow_add : log3 x * (log3 x) ^ δ = (log3 x) ^ (1 + δ) := by
    calc log3 x * (log3 x) ^ δ = (log3 x) ^ (1 : ℝ) * (log3 x) ^ δ := by rw [Real.rpow_one]
      _ = (log3 x) ^ (1 + δ) := (Real.rpow_add hlog3_pos 1 δ).symm
  calc ‖RandomMultiplicative.partialSum f x ω‖
      ≤ Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * log3 x * (C * iterLog 4 x * iterLog 5 x) := by
        linarith [show C * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * log3 x * iterLog 4 x *
            iterLog 5 x =
          Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * log3 x * (C * iterLog 4 x * iterLog 5 x) by ring]
    _ ≤ Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * log3 x * (log3 x) ^ δ :=
        mul_le_mul_of_nonneg_left hprod_le
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg x)
            (Real.rpow_nonneg (zero_lt_one.trans h2).le _)) hlog3_pos.le)
    _ = Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * (log3 x) ^ (1 + δ) := by
        rw [mul_assoc _ (log3 x), hrpow_add]

/-- **Resolution of Harper's conjecture on a single full-measure event (Corollary 1.2, third
claim, `main.tex:203`).** Almost surely, for every `ε > 0`, eventually as `x → +∞`,
`‖M_f(x)(ω)‖ ≤ √x (log₂ x)^{1/4 + ε}`. -/
theorem corollary_harper_conjecture_uniform {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f) :
    ∀ᵐ ω ∂μ, ∀ ε > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      ‖RandomMultiplicative.partialSum f x ω‖ ≤
        Real.sqrt x * (log2 x) ^ (1 / 4 + ε) := by
  filter_upwards [corollary_iterated_log_o1 hf] with ω hω ε hε
  have hω1 := hω 1 zero_lt_one
  have hev_u : ∀ᶠ x : ℝ in atTop, 1 * (Real.log (log2 x)) ^ 2 ≤ (log2 x) ^ ε := by
    have htend : Tendsto log2 atTop atTop :=
      (tendsto_iterLog_atTop 2).congr (fun x ↦ iterLog_two x)
    exact htend.eventually (eventually_const_mul_log_sq_le_rpow zero_lt_one hε)
  have hev_pos2 : ∀ᶠ x : ℝ in atTop, 1 < log2 x := by
    simpa [iterLog_two] using eventually_iterLog_gt 2 1
  filter_upwards [hω1, hev_u, hev_pos2] with x hx hub h2
  have hlog2_pos : 0 < log2 x := zero_lt_one.trans h2
  have hsq : (log3 x) ^ (1 + (1 : ℝ)) = (Real.log (log2 x)) ^ 2 := by
    norm_num [log3_apply, Real.rpow_two]
  rw [hsq] at hx
  rw [one_mul] at hub
  calc ‖RandomMultiplicative.partialSum f x ω‖
      ≤ Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * (Real.log (log2 x)) ^ 2 := hx
    _ ≤ Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * (log2 x) ^ ε :=
        mul_le_mul_of_nonneg_left hub
          (mul_nonneg (Real.sqrt_nonneg x) (Real.rpow_nonneg hlog2_pos.le _))
    _ = Real.sqrt x * (log2 x) ^ (1 / 4 + ε) := by
        rw [mul_assoc, ← Real.rpow_add hlog2_pos]

/-- **Harper's conjecture (`main.tex:174-179` and `203`).** For any Steinhaus or Rademacher RMF `f`
and every `ε > 0`, there exists `C > 0` such that almost surely eventually as `x → +∞`,
`‖M_f(x)(ω)‖ ≤ C √x (log₂ x)^{1/4 + ε}`. -/
theorem corollary_harper_conjecture {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ᶠ x : ℝ in atTop,
      ‖RandomMultiplicative.partialSum f x ω‖ ≤
        C * Real.sqrt x * (log2 x) ^ (1 / 4 + ε) := by
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [corollary_harper_conjecture_uniform hf] with ω hω
  filter_upwards [hω ε hε] with x hx
  simpa only [one_mul] using hx

/-! ### Section 1.3: Corollary 1.3 — Exact `1/4` Exponent (`main.tex:228-235`) -/

private lemma ae_limsup_quarter_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f) :
    ∀ᵐ ω ∂μ,
      (∀ ε > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        Real.log (1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x) / log3 x ≤
          1 / 4 + ε) ∧
      (∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 4),
        ∃ᶠ x : ℝ in atTop,
          1 / 4 - δ ≤
            Real.log (1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x) / log3 x) := by
  let V_seq : ℕ → ℝ → ℝ := fun k x ↦ (Real.log (Real.log x)) ^ (1 / ((k + 5 : ℕ) : ℝ))
  have hV_tend : ∀ k : ℕ, Tendsto (V_seq k) atTop atTop := fun k ↦
    (tendsto_rpow_atTop (by positivity)).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hae_low_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ X : ℝ, ∃ x ≥ X,
      Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ) / V_seq k x ≤
        ‖RandomMultiplicative.partialSum f x ω‖ :=
    ae_all_iff.mpr fun k ↦ RandomMultiplicative.harper_almost_sure_large_fluctuations hf (hV_tend k)
  filter_upwards [corollary_harper_conjecture_uniform hf, hae_low_all] with ω hup hlow
  refine ⟨fun ε hε ↦ ?_, fun δ hδ ↦ ?_⟩
  · have hup_half := hup (ε / 2) (half_pos hε)
    have htend2 : Tendsto (fun x : ℝ ↦ (log2 x) ^ (ε / 2)) atTop atTop :=
      (tendsto_rpow_atTop (half_pos hε)).comp
        ((tendsto_iterLog_atTop 2).congr (fun x ↦ iterLog_two x))
    have hev_ge2 : ∀ᶠ x : ℝ in atTop, 2 ≤ (log2 x) ^ (ε / 2) :=
      htend2.eventually (Filter.Ici_mem_atTop 2)
    have hev_log3 : ∀ᶠ x : ℝ in atTop, 1 < log3 x := by
      simpa [iterLog_three] using eventually_iterLog_gt 3 1
    have hev_log2 : ∀ᶠ x : ℝ in atTop, 1 < log2 x := by
      simpa [iterLog_two] using eventually_iterLog_gt 2 1
    filter_upwards [hup_half, hev_ge2, hev_log3, hev_log2,
      Filter.Ioi_mem_atTop (1 : ℝ)] with x hx hge2 h3 h2 hx1
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog2_pos : 0 < log2 x := zero_lt_one.trans h2
    have hlog3_pos : 0 < log3 x := zero_lt_one.trans h3
    have hdiv_le : ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x ≤
        (log2 x) ^ (1 / 4 + ε / 2) := by
      rw [div_le_iff₀ hsqx_pos]
      linarith
    have hrpow_ge1 : 1 ≤ (log2 x) ^ (1 / 4 + ε / 2) :=
      Real.one_le_rpow h2.le (by positivity)
    have h1add_le : 1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x ≤
        (log2 x) ^ (1 / 4 + ε) := by
      calc 1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x
          ≤ (log2 x) ^ (1 / 4 + ε / 2) + (log2 x) ^ (1 / 4 + ε / 2) := by linarith
        _ = 2 * (log2 x) ^ (1 / 4 + ε / 2) := by ring
        _ ≤ (log2 x) ^ (ε / 2) * (log2 x) ^ (1 / 4 + ε / 2) :=
            mul_le_mul_of_nonneg_right hge2 (by positivity)
        _ = (log2 x) ^ (1 / 4 + ε) := by
            rw [← Real.rpow_add hlog2_pos]; congr 1; ring
    have hlog_le : Real.log (1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x) ≤
        (1 / 4 + ε) * log3 x := by
      calc Real.log (1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x)
          ≤ Real.log ((log2 x) ^ (1 / 4 + ε)) := Real.log_le_log (by positivity) h1add_le
        _ = (1 / 4 + ε) * log3 x := by rw [Real.log_rpow hlog2_pos, log3_apply]
    exact (div_le_iff₀ hlog3_pos).mpr hlog_le
  · rw [Filter.frequently_atTop]
    intro X
    set k : ℕ := ⌈1 / δ⌉₊
    have hδ_pos : 0 < δ := hδ.1
    have hδ_lt : δ < 1 / 4 := hδ.2
    have hk_inv_le : 1 / ((k + 5 : ℕ) : ℝ) ≤ δ := by
      have hk_ge : 1 / δ ≤ ((k + 5 : ℕ) : ℝ) := by
        have h1 : 1 / δ ≤ (k : ℝ) := Nat.le_ceil (1 / δ)
        have h2 : (k : ℝ) ≤ ((k + 5 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right k 5)
        exact h1.trans h2
      have hpos_k5 : (0 : ℝ) < ((k + 5 : ℕ) : ℝ) := by positivity
      exact (one_div_le hpos_k5 hδ_pos).mpr hk_ge
    set X_min : ℝ := max X (Real.exp (Real.exp (Real.exp 1)))
    obtain ⟨x, hx_ge, hx_fluc⟩ := hlow k X_min
    refine ⟨x, (le_max_left X _).trans hx_ge, ?_⟩
    have hx_exp3 : Real.exp (Real.exp (Real.exp 1)) ≤ x := (le_max_right X _).trans hx_ge
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_exp3
    have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog_ge : Real.exp (Real.exp 1) ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos _) hx_exp3
      simpa using h
    have hlog2_ge : Real.exp 1 ≤ log2 x := by
      have h := Real.log_le_log (Real.exp_pos _) hlog_ge
      simpa [log2_apply] using h
    have hlog2_gt1 : 1 < log2 x :=
      lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hlog2_ge
    have hlog2_pos : 0 < log2 x := zero_lt_one.trans hlog2_gt1
    have hlog3_ge1 : 1 ≤ log3 x := by
      have h := Real.log_le_log (Real.exp_pos 1) hlog2_ge
      simpa [log3_apply] using h
    have hlog3_pos : 0 < log3 x := zero_lt_one.trans_le hlog3_ge1
    have hVk_pos : 0 < V_seq k x := by
      dsimp [V_seq]; rw [← log2_apply]; exact Real.rpow_pos_of_pos hlog2_pos _
    have hquot_ge : (log2 x) ^ (1 / 4 - δ) ≤
        ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x := by
      have h1 : (log2 x) ^ (1 / 4 : ℝ) / V_seq k x ≤
          ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x := by
        rw [div_le_div_iff₀ hVk_pos hsqx_pos]
        have hm := (div_le_iff₀ hVk_pos).mp hx_fluc
        linarith [show Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ) =
          (log2 x) ^ (1 / 4 : ℝ) * Real.sqrt x by rw [log2_apply, mul_comm]]
      have h2 : (log2 x) ^ (1 / 4 : ℝ) / V_seq k x =
          (log2 x) ^ ((1 / 4 : ℝ) - 1 / ((k + 5 : ℕ) : ℝ)) := by
        dsimp [V_seq]
        rw [← log2_apply, ← Real.rpow_sub hlog2_pos]
      rw [h2] at h1
      exact (Real.rpow_le_rpow_of_exponent_le hlog2_gt1.le (by linarith)).trans h1
    have h1add_ge : (log2 x) ^ (1 / 4 - δ) ≤
        1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x := by linarith
    have hlog_ge_target : (1 / 4 - δ) * log3 x ≤
        Real.log (1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x) := by
      calc (1 / 4 - δ) * log3 x
          = Real.log ((log2 x) ^ (1 / 4 - δ)) := by
            rw [Real.log_rpow hlog2_pos, log3_apply]
        _ ≤ Real.log (1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x) :=
            Real.log_le_log (Real.rpow_pos_of_pos hlog2_pos _) h1add_ge
    exact (le_div_iff₀ hlog3_pos).mpr hlog_ge_target

/-- **Exact `1 / 4` almost sure `limsup` exponent in `EReal` (Corollary 1.3, `main.tex:228-235`).**
For any Steinhaus or Rademacher random multiplicative function `f`, almost surely
`limsup_{x → +∞} log(1 + ‖M_f(x)‖ / √x) / log₃ x = 1 / 4`. -/
theorem corollary_limsup_quarter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f) :
    ∀ᵐ ω ∂μ,
      Filter.limsup (fun x : ℝ ↦
        ((Real.log (1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x) /
          log3 x : ℝ) : EReal)) atTop = ((1 / 4 : ℝ) : EReal) := by
  filter_upwards [ae_limsup_quarter_bounds hf] with ω ⟨hup, hlow⟩
  let qE : ℝ → EReal := fun x ↦
    ((Real.log (1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x) /
      log3 x : ℝ) : EReal)
  have hL_le : ∀ ε > (0 : ℝ), Filter.limsup qE atTop ≤ ((1 / 4 + ε : ℝ) : EReal) := by
    intro ε hε
    refine Filter.limsup_le_of_le ?_ ?_
    · isBoundedDefault
    · filter_upwards [hup ε hε] with x hx
      exact EReal.coe_le_coe_iff.mpr hx
  have hL_ge : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ((1 / 4 - δ : ℝ) : EReal) ≤ Filter.limsup qE atTop := by
    intro δ hδ
    refine Filter.le_limsup_of_frequently_le ?_ ?_
    · exact (hlow δ hδ).mono fun x hx ↦ EReal.coe_le_coe_iff.mpr hx
    · isBoundedDefault
  generalize hL_eq : Filter.limsup qE atTop = L at hL_le hL_ge ⊢
  induction L using EReal.rec with
  | bot =>
    exfalso
    have h := hL_ge (1 / 8) ⟨by norm_num, by norm_num⟩
    exact not_le_of_gt (EReal.bot_lt_coe _) h
  | top =>
    exfalso
    have h := hL_le 1 zero_lt_one
    exact not_le_of_gt (EReal.coe_lt_top _) h
  | coe r =>
    congr 1
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      exact EReal.coe_le_coe_iff.mp (hL_le ε hε)
    · by_contra hlt
      push Not at hlt
      set δ : ℝ := min ((1 / 4 - r) / 2) (1 / 8)
      have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
        ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
      have hge : 1 / 4 - δ ≤ r := EReal.coe_le_coe_iff.mp (hL_ge δ hδ_mem)
      have hδ_le : δ ≤ (1 / 4 - r) / 2 := min_le_left _ _
      linarith

/-- **Real-valued `Filter.limsup` version of Corollary 1.3 (`main.tex:228-235`)** accompanied by
explicit `IsBoundedUnder` and `IsCoboundedUnder` witnesses so `Filter.limsup` in `ℝ` is non-junk. -/
theorem corollary_limsup_quarter_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f) :
    ∀ᵐ ω ∂μ,
      let q : ℝ → ℝ := fun x ↦
        Real.log (1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x) / log3 x
      Filter.IsBoundedUnder (· ≤ ·) atTop q ∧
        Filter.IsCoboundedUnder (· ≤ ·) atTop q ∧
        Filter.limsup q atTop = 1 / 4 := by
  filter_upwards [ae_limsup_quarter_bounds hf] with ω ⟨hup, hlow⟩
  intro q
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop q := ⟨1 / 4 + 1, hup 1 zero_lt_one⟩
  have hfreq0 : ∃ᶠ x : ℝ in atTop, 1 / 4 - (1 / 8 : ℝ) ≤ q x :=
    hlow (1 / 8) ⟨by norm_num, by norm_num⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop q :=
    ⟨1 / 8, fun b hb ↦ by
      obtain ⟨x, h1, h2⟩ := (hfreq0.and_eventually hb).exists
      have h2' : q x ≤ b := h2
      linarith⟩
  refine ⟨hbdd, hcobdd, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact Filter.limsup_le_of_le hcobdd (hup ε hε)
  · by_contra hlt
    push Not at hlt
    set r : ℝ := Filter.limsup q atTop
    set δ : ℝ := min ((1 / 4 - r) / 2) (1 / 8)
    have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
      ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hge : 1 / 4 - δ ≤ r := Filter.le_limsup_of_frequently_le (hlow δ hδ_mem) hbdd
    have hδ_le : δ ≤ (1 / 4 - r) / 2 := min_le_left _ _
    linarith

/-! ### Concrete Non-Vacuity Witnesses on Canonical Steinhaus and Rademacher Models -/

private lemma canonical_power_test_function_hypotheses :
    let G : ℝ → ℝ := fun t ↦ (max t 3) ^ (5 / 4 : ℝ)
    (∀ t ≥ 3, 0 < G t) ∧
      (∃ T₀ ≥ 3, MonotoneOn G (Set.Ici T₀)) ∧
      Summable (fun ℓ : ℕ ↦
        if 3 ≤ ℓ then (ℓ : ℝ) * Real.log (ℓ : ℝ) / (G (ℓ : ℝ)) ^ 2 else 0) := by
  intro G
  refine ⟨fun t _ ↦ Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (le_max_right t 3)) _,
    ⟨3, le_rfl, fun a _ b _ hab ↦
      Real.rpow_le_rpow (by linarith [le_max_right a 3]) (max_le_max_right 3 hab) (by norm_num)⟩,
    ?_⟩
  have hdom : Summable (fun ℓ : ℕ ↦ 4 * (ℓ : ℝ) ^ (-(5 / 4 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 4
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [Filter.Ici_mem_atTop 3] with ℓ (hℓ3 : 3 ≤ ℓ)
  have hℓ_ge3 : (3 : ℝ) ≤ (ℓ : ℝ) := Nat.ofNat_le_cast.mpr hℓ3
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hG_eq : G (ℓ : ℝ) = (ℓ : ℝ) ^ (5 / 4 : ℝ) := by dsimp [G]; rw [max_eq_left hℓ_ge3]
  have hG_sq : (G (ℓ : ℝ)) ^ 2 = (ℓ : ℝ) ^ (5 / 2 : ℝ) := by
    rw [hG_eq, ← Real.rpow_natCast ((ℓ : ℝ) ^ (5 / 4 : ℝ)) 2, ← Real.rpow_mul hℓ_pos.le]
    norm_num
  simp only [hℓ3, ↓reduceIte]
  rw [Real.norm_of_nonneg
    (div_nonneg (mul_nonneg hℓ_pos.le (Real.log_nonneg (by linarith))) (sq_nonneg _)), hG_sq]
  have hlog_le : Real.log (ℓ : ℝ) ≤ 4 * (ℓ : ℝ) ^ (1 / 4 : ℝ) := by
    set v : ℝ := (ℓ : ℝ) ^ (1 / 4 : ℝ)
    have hv_pos : 0 < v := Real.rpow_pos_of_pos hℓ_pos _
    have h1 : Real.log v = (1 / 4 : ℝ) * Real.log (ℓ : ℝ) := Real.log_rpow hℓ_pos (1 / 4 : ℝ)
    have h2 : Real.log v ≤ v := by linarith [Real.log_le_sub_one_of_pos hv_pos]
    linarith
  calc (ℓ : ℝ) * Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (5 / 2 : ℝ)
      ≤ (ℓ : ℝ) * (4 * (ℓ : ℝ) ^ (1 / 4 : ℝ)) / (ℓ : ℝ) ^ (5 / 2 : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hℓ_pos.le)
          (Real.rpow_nonneg hℓ_pos.le _)
    _ = 4 * ((ℓ : ℝ) ^ (1 : ℝ) * (ℓ : ℝ) ^ (1 / 4 : ℝ) * ((ℓ : ℝ) ^ (5 / 2 : ℝ))⁻¹) := by
        rw [Real.rpow_one]; ring
    _ = 4 * (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) := by
        congr 1
        rw [← Real.rpow_add hℓ_pos, ← Real.rpow_neg hℓ_pos.le, ← Real.rpow_add hℓ_pos]
        norm_num

/-- **Concrete Steinhaus non-vacuity witness:** instantiates Theorem 1.1 (with
`G(t) = max(t, 3)^{5/4}`), Corollary 1.2, and Corollary 1.3 simultaneously on the canonical
Steinhaus space `(ℕ → Circle, TauCeti.haarProb (ℕ → Circle), canonicalSteinhaus)`. -/
theorem steinhaus_main_and_corollaries_witness :
    let μ := TauCeti.haarProb (ℕ → Circle)
    let f := RandomMultiplicative.canonicalSteinhaus
    RandomMultiplicative.IsSteinhausRandomMult μ f ∧
      (∃ C > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ᶠ x : ℝ in atTop,
        ‖RandomMultiplicative.partialSum f x ω‖ ≤
          C * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * (max (log3 x) 3) ^ (5 / 4 : ℝ)) ∧
      (∃ C > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ᶠ x : ℝ in atTop,
        ‖RandomMultiplicative.partialSum f x ω‖ ≤
          C * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) *
            log3 x * iterLog 4 x * (iterLog 5 x) ^ (1 : ℝ)) ∧
      (∀ᵐ ω ∂μ, Filter.limsup (fun x : ℝ ↦
        ((Real.log (1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x) /
          log3 x : ℝ) : EReal)) atTop = ((1 / 4 : ℝ) : EReal)) := by
  intro μ f
  have hS : RandomMultiplicative.IsSteinhausRandomMult μ f :=
    RandomMultiplicative.isSteinhausRandomMult_canonicalSteinhaus
  have hf : RandomMultiplicative.IsRandomMultiplicative μ f :=
    RandomMultiplicative.isRandomMultiplicative_iff.mpr (Or.inl hS)
  obtain ⟨hpos, hmono, hsum⟩ := canonical_power_test_function_hypotheses
  obtain ⟨C₂, hC₂_pos, hcor2⟩ := corollary_explicit_bound hf (ε := 1 / 2) (by norm_num)
  refine ⟨hS, theorem_main hf hpos hmono hsum, ⟨C₂, hC₂_pos, ?_⟩, corollary_limsup_quarter hf⟩
  simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using hcor2

/-- **Concrete Rademacher non-vacuity witness:** instantiates Theorem 1.1 (with
`G(t) = max(t, 3)^{5/4}`), Corollary 1.2, and Corollary 1.3 simultaneously on the canonical
Rademacher space `(ℕ → ℤˣ, rademacherMeasure, canonicalRademacher)`. -/
theorem rademacher_main_and_corollaries_witness :
    let μ := RandomMultiplicative.rademacherMeasure
    let f := RandomMultiplicative.canonicalRademacher
    RandomMultiplicative.IsRademacherRandomMult μ f ∧
      (∃ C > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ᶠ x : ℝ in atTop,
        ‖RandomMultiplicative.partialSum f x ω‖ ≤
          C * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * (max (log3 x) 3) ^ (5 / 4 : ℝ)) ∧
      (∃ C > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ᶠ x : ℝ in atTop,
        ‖RandomMultiplicative.partialSum f x ω‖ ≤
          C * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) *
            log3 x * iterLog 4 x * (iterLog 5 x) ^ (1 : ℝ)) ∧
      (∀ᵐ ω ∂μ, Filter.limsup (fun x : ℝ ↦
        ((Real.log (1 + ‖RandomMultiplicative.partialSum f x ω‖ / Real.sqrt x) /
          log3 x : ℝ) : EReal)) atTop = ((1 / 4 : ℝ) : EReal)) := by
  intro μ f
  have hR : RandomMultiplicative.IsRademacherRandomMult μ f :=
    RandomMultiplicative.isRademacherRandomMult_canonicalRademacher
  have hf : RandomMultiplicative.IsRandomMultiplicative μ f :=
    RandomMultiplicative.isRandomMultiplicative_iff.mpr (Or.inr hR)
  obtain ⟨hpos, hmono, hsum⟩ := canonical_power_test_function_hypotheses
  obtain ⟨C₂, hC₂_pos, hcor2⟩ := corollary_explicit_bound hf (ε := 1 / 2) (by norm_num)
  refine ⟨hR, theorem_main hf hpos hmono hsum, ⟨C₂, hC₂_pos, ?_⟩, corollary_limsup_quarter hf⟩
  simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using hcor2

end Papers.arxiv_2608_21354

end
