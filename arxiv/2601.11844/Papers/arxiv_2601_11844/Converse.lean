module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.ConverseBlockBound

import Mathlib.Order.LiminfLimsup

/-!
# Section V Non-Cooperative Sub-IVA Converse and Theorem 2 (Eq. (13))

Asymptotic rate, $\mathrm{SDoF}_{\mathrm{nc}}$, and $\mathrm{NDT}$ converse for Section V of Bi
and Wigger (`arXiv:2601.11844v1`), building on the finite-blocklength subsystem bound
`sum_subsysSubIvaSet_log_le` (`ConverseBlockBound`):

1. **Subsystem rate-sum upper bound & Lemma 2 (`sum_subsysSubIvaSet_rate_le`,
   `limsup_sum_subsysSubIvaSet_le_one`, `limsup_sum_cyclicSubsysSubIvaSet_le_one`)**:
   $\sum_{a \in \mathcal{V}(\sigma)} R_a \le (1 + (\mathsf{K}-2)p_\delta)
   \log_2(1 + 2(\mathsf{K}-1)^2 \mathsf{H}_{\max}^2 \mathsf{P}) + C(\delta)/\log 2$ for every
   $\delta > 0$, giving high-SNR subsystem DoF $\le 1$ as $\delta \to 0^+$ under atomless bounded
   fading.
2. **Non-cooperative $\mathrm{SDoF}$ converse (`nonCoopSDoF_le`)**: averages over all
   $\mathsf{K}!$ permutations $\sigma \in \mathfrak{S}_{\mathsf{K}}$ (`sum_perm_subsysSubIvaSet_eq`)
   to establish
   $\mathrm{SDoF}_{\mathrm{nc}}(\mathsf{r}) \le \frac{\mathsf{K}(\mathsf{K}-1)\mathsf{r}}
   {(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}$ for all $2 \le \mathsf{K}$ and
   $1 \le \mathsf{r} \le \mathsf{K}$.
3. **Theorem 2 (`nonCoopCombinatorialNDT_ge`)**: bridges `nonCoopSDoF_le` to prove
   $\Delta \ge \frac{1}{\mathsf{K}}(1 - \frac{\mathsf{r}}{\mathsf{K}}) \cdot
   \frac{(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}{\mathsf{r}(\mathsf{K}-1)}$ for all achievable
   non-cooperative NDTs when $2 \le \mathsf{K}$ and $1 \le \mathsf{r} \le \mathsf{K}$.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section V, Lemma 2 (`isit2026_ver7.tex:779–947`): `sum_subsysSubIvaSet_rate_le`,
  `limsup_sum_subsysSubIvaSet_le_one`, `limsup_sum_cyclicSubsysSubIvaSet_le_one`.
- Section V, Eq. (45)–line 988 (`isit2026_ver7.tex:956–988`): `nonCoopSDoF_le`.
- Section III, Theorem 2, Eq. (13) (`isit2026_ver7.tex:319–328`): `nonCoopCombinatorialNDT_ge`.

## Formalization Notes

- Section V, line 951: averaging over all $\mathsf{K}!$ node orderings $\sigma \in
  \mathfrak{S}_{\mathsf{K}}$ (`sum_perm_subsysSubIvaSet_eq`) replaces the nonuniform fixed-cycle
  averaging remark.
- Truncated-shear Lemma 2 bound (`sum_subsysSubIvaSet_log_le` at parameter $\delta > 0$) lets
  $\delta \to 0^+$ via `NullSingletonClass` (`IsBoundedFadingLaw`), avoiding bounded-density
  assumptions on the fading distribution.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix ComplexOrder

/-- **Subsystem rate-sum upper bound** (Section V, Lemma 2): for any `2 ≤ K`, bounded fading law
`IsBoundedFadingLaw H_max μ`, power `P`, achievable rate tuple `R ∈ C_nc(P)`, permutation
$\sigma \in \mathfrak{S}_{\mathsf{K}}$, and truncation parameter $\delta > 0$,
$$\sum_{a \in \mathcal{V}(\sigma)} R_a \le
\bigl(1 + (\mathsf{K}-2)\mathbb{P}(\|H_{j,t}\| \le \delta)\bigr)
\log_2(1 + 2(\mathsf{K}-1)^2 \mathsf{H}_{\max}^2 \mathsf{P}) +
\frac{\log(1 + 2\mathsf{K}\mathsf{H}_{\max}^2 / \delta^2) + \mathsf{K}}{\log 2}.$$ -/
theorem sum_subsysSubIvaSet_rate_le {K r H_max : ℕ} (hK : 2 ≤ K) {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) {P : ℝ}
    {R : SubIvaIdx K r → ℝ} (hR : IsAchievableNonCoopRateTuple K r μ P R)
    (σ : Equiv.Perm (Fin K)) {δ : ℝ} (hδ : 0 < δ) :
    ∑ a ∈ subsysSubIvaSet σ, R a ≤
      (1 + ((K : ℝ) - 2) * (complexFadingMeasure μ).real {z : ℂ | ‖z‖ ≤ δ}) *
          Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) +
        (Real.log (1 + 2 * (K : ℝ) * (H_max : ℝ) ^ 2 / δ ^ 2) + (K : ℝ)) / Real.log 2 := by
  classical
  let _ : IsProbabilityMeasure μ := hμ.isProb
  rcases isAchievableNonCoopRateTuple_iff.mp hR with
    ⟨hR_nn, n, L, hL, code, hn_top, hn1, hPow, hlim, herr⟩
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hH_nn : (0 : ℝ) ≤ H_max := Nat.cast_nonneg H_max
  let A_δ : ℝ := 1 + ((K : ℝ) - 2) * (complexFadingMeasure μ).real {z : ℂ | ‖z‖ ≤ δ}
  let C_δ : ℝ := (Real.log (1 + 2 * (K : ℝ) * (H_max : ℝ) ^ 2 / δ ^ 2) + (K : ℝ)) / Real.log 2
  let B_P : ℝ := A_δ * Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) + C_δ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA_nn : 0 ≤ A_δ := by
    have hp_nn : 0 ≤ (complexFadingMeasure μ).real {z : ℂ | ‖z‖ ≤ δ} := measureReal_nonneg
    dsimp only [A_δ]; nlinarith
  have hC_nn : 0 ≤ C_δ :=
    div_nonneg (add_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      (Nat.cast_nonneg _)) hlog2_pos.le
  let V_card : ℕ := (subsysSubIvaSet (r := r) σ).card
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := ε / (2 * ((V_card : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hcoord : ∀ a ∈ subsysSubIvaSet (r := r) σ,
      ∀ᶠ l in Filter.atTop, R a - η < Real.logb 2 (L l a) / (n l : ℝ) := by
    intro a _
    have hlt : ((R a - η : ℝ) : EReal) <
        Filter.liminf (fun l ↦ ((Real.logb 2 (L l a) / (n l : ℝ) : ℝ) : EReal)) Filter.atTop :=
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (hlim a)
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with l hl
    exact EReal.coe_lt_coe_iff.mp hl
  have hall_a : ∀ᶠ l in Filter.atTop, ∀ a ∈ subsysSubIvaSet (r := r) σ,
      R a - η < Real.logb 2 (L l a) / (n l : ℝ) :=
    (Filter.eventually_all_finset (subsysSubIvaSet (r := r) σ)).mpr hcoord
  have hev_err_half : ∀ᶠ l in Filter.atTop, (code l).errorProb (hL l) μ < 1 / 2 :=
    herr.eventually (Iio_mem_nhds (by norm_num))
  have hten_rhs : Filter.Tendsto (fun l : ℕ ↦
      (B_P + (V_card : ℝ) / (n l : ℝ)) / (1 - (code l).errorProb (hL l) μ))
      Filter.atTop (nhds ((B_P + 0) / (1 - 0))) := by
    have h1 : Filter.Tendsto (fun l : ℕ ↦ (V_card : ℝ) / (n l : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)
    have h2 : Filter.Tendsto (fun l : ℕ ↦ 1 - (code l).errorProb (hL l) μ)
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub herr
    exact (tendsto_const_nhds.add h1).div h2 (by norm_num)
  rw [add_zero, sub_zero, div_one] at hten_rhs
  have hev_rhs_lt : ∀ᶠ l in Filter.atTop,
      (B_P + (V_card : ℝ) / (n l : ℝ)) / (1 - (code l).errorProb (hL l) μ) < B_P + ε / 2 :=
    hten_rhs.eventually (gt_mem_nhds (by linarith))
  obtain ⟨l, hl_a, hl_err, hl_rhs⟩ := (hall_a.and (hev_err_half.and hev_rhs_lt)).exists
  have hn_pos : (0 : ℝ) < n l := Nat.cast_pos.mpr (hn1 l)
  let S_l : ℝ := ∑ a ∈ subsysSubIvaSet (r := r) σ, Real.logb 2 (L l a) / (n l : ℝ)
  have hlog_bound := sum_subsysSubIvaSet_log_le hK (hL l) (code l) σ hμ (hPow l) hδ
  have hdiv_bound : S_l * (1 - (code l).errorProb (hL l) μ) ≤
      B_P + (V_card : ℝ) / (n l : ℝ) := by
    have hmul : (∑ a ∈ subsysSubIvaSet (r := r) σ, Real.log (L l a : ℝ)) *
          (1 - (code l).errorProb (hL l) μ) ≤
        A_δ * ((n l : ℝ) * Real.log (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P)) +
          (n l : ℝ) * (Real.log (1 + 2 * (K : ℝ) * (H_max : ℝ) ^ 2 / δ ^ 2) + (K : ℝ)) +
          (V_card : ℝ) * Real.log 2 := by
      dsimp only [A_δ, V_card]
      linarith
    have hden_pos : 0 < (n l : ℝ) * Real.log 2 := mul_pos hn_pos hlog2_pos
    have hdiv := div_le_div_of_nonneg_right hmul hden_pos.le
    have hS_eq : S_l * (1 - (code l).errorProb (hL l) μ) =
        ((∑ a ∈ subsysSubIvaSet (r := r) σ, Real.log (L l a : ℝ)) *
          (1 - (code l).errorProb (hL l) μ)) / ((n l : ℝ) * Real.log 2) := by
      dsimp only [S_l, Real.logb]
      have hterm : ∀ a, Real.log (L l a : ℝ) / Real.log 2 / (n l : ℝ) =
          Real.log (L l a : ℝ) / ((n l : ℝ) * Real.log 2) := fun a ↦ by
        rw [div_div, mul_comm]
      simp_rw [hterm]
      rw [← Finset.sum_div, div_mul_eq_mul_div]
    have hR_eq :
        (A_δ * ((n l : ℝ) * Real.log (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P)) +
            (n l : ℝ) * (Real.log (1 + 2 * (K : ℝ) * (H_max : ℝ) ^ 2 / δ ^ 2) + (K : ℝ)) +
            (V_card : ℝ) * Real.log 2) /
          ((n l : ℝ) * Real.log 2) =
          B_P + (V_card : ℝ) / (n l : ℝ) := by
      dsimp only [B_P, C_δ, Real.logb]
      field_simp [hn_pos.ne', hlog2_pos.ne']
    rw [← hS_eq, hR_eq] at hdiv
    exact hdiv
  have h1m_pos : 0 < 1 - (code l).errorProb (hL l) μ := by linarith
  have hS_le : S_l ≤ B_P + ε / 2 := (le_div_iff₀ h1m_pos).mpr hdiv_bound |>.trans hl_rhs.le
  have hsum_R_le : ∑ a ∈ subsysSubIvaSet (r := r) σ, R a - ε / 2 ≤ S_l := by
    have hle1 : ∑ a ∈ subsysSubIvaSet (r := r) σ, (R a - η) ≤ S_l :=
      Finset.sum_le_sum fun a ha ↦ (hl_a a ha).le
    have heq1 : ∑ a ∈ subsysSubIvaSet (r := r) σ, (R a - η) =
        (∑ a ∈ subsysSubIvaSet (r := r) σ, R a) - (V_card : ℝ) * η := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hVη : (V_card : ℝ) * η ≤ ε / 2 := by
      dsimp only [η]
      have hpos : (0 : ℝ) < (V_card : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith

private lemma limsup_const_mul_logb2_add_div_le {H_max K : ℕ} (hK : 2 ≤ K) (hH : 0 < H_max)
    (A_scale C_noise : ℝ) (hA : 0 ≤ A_scale) {f : ℝ → ℝ}
    (hf_nn : ∀ᶠ P : ℝ in Filter.atTop, 0 ≤ f P)
    (hf_le : ∀ᶠ P : ℝ in Filter.atTop,
      f P ≤ A_scale * Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) + C_noise) :
    Filter.limsup (fun P : ℝ ↦ f P / Real.logb 2 P) Filter.atTop ≤ A_scale := by
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hH_pos : (0 : ℝ) < H_max := Nat.cast_pos.mpr hH
  let C : ℝ := 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2
  have hC_pos : 0 < C := by positivity
  have hlogP_top : Filter.Tendsto (fun P : ℝ ↦ Real.logb 2 P) Filter.atTop Filter.atTop := by
    simp only [Real.logb]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num)) Real.tendsto_log_atTop
  have hlim_up :
      Filter.Tendsto (fun P : ℝ ↦ (A_scale * Real.logb 2 ((C + 1) * P) + C_noise) / Real.logb 2 P)
        Filter.atTop (nhds A_scale) := by
    have hev : ∀ᶠ P : ℝ in Filter.atTop,
        (A_scale * Real.logb 2 ((C + 1) * P) + C_noise) / Real.logb 2 P =
          A_scale + (A_scale * Real.logb 2 (C + 1) + C_noise) / Real.logb 2 P := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with P hP2
      have hP0 : 0 < P := by linarith
      have hlogP : Real.logb 2 P ≠ 0 := (Real.logb_pos (by norm_num) (by linarith)).ne'
      rw [Real.logb_mul (by positivity) hP0.ne']
      field_simp [hlogP]
      ring
    have hlim : Filter.Tendsto (fun P : ℝ ↦
          A_scale + (A_scale * Real.logb 2 (C + 1) + C_noise) / Real.logb 2 P) Filter.atTop
          (nhds (A_scale + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlogP_top)
    rw [add_zero] at hlim
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have hbd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun P : ℝ ↦ f P / Real.logb 2 P) := by
    refine ⟨(0 : ℝ), Filter.eventually_map.mpr ?_⟩
    filter_upwards [hf_nn, Filter.eventually_gt_atTop (1 : ℝ)] with P hP_nn hP1
    exact div_nonneg hP_nn (Real.logb_nonneg (by norm_num) hP1.le)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun P : ℝ ↦ f P / Real.logb 2 P) :=
    hbd.isCoboundedUnder_le
  have hle_eps : ∀ ε > 0, Filter.limsup (fun P : ℝ ↦ f P / Real.logb 2 P) Filter.atTop ≤
      A_scale + ε := by
    intro ε hε
    have hev_u := hlim_up.eventually (gt_mem_nhds (by linarith : A_scale < A_scale + ε))
    refine Filter.limsup_le_of_le hcob ?_
    filter_upwards [hf_le, hev_u, Filter.eventually_gt_atTop (1 : ℝ)] with P hP_le hP_u hP1
    have hlogP : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) hP1
    have h1CP : 1 + C * P ≤ (C + 1) * P := by nlinarith
    have hlog_le : Real.logb 2 (1 + C * P) ≤ Real.logb 2 ((C + 1) * P) := by
      simp only [Real.logb]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) h1CP) (Real.log_nonneg (by norm_num))
    calc f P / Real.logb 2 P
        ≤ (A_scale * Real.logb 2 (1 + C * P) + C_noise) / Real.logb 2 P :=
          div_le_div_of_nonneg_right hP_le hlogP.le
      _ ≤ (A_scale * Real.logb 2 ((C + 1) * P) + C_noise) / Real.logb 2 P :=
          div_le_div_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left hlog_le hA) le_rfl) hlogP.le
      _ ≤ A_scale + ε := hP_u.le
  exact le_of_forall_pos_le_add fun ε hε ↦ hle_eps ε hε

/-- High-SNR subsystem DoF upper bound for any node ordering $\sigma \in \mathfrak{S}_{\mathsf{K}}$:
$$\varlimsup_{\mathsf{P} \to \infty} \sup_{\mathbf{R} \in \mathcal{C}_{\mathrm{nc}}(\mathsf{P})}
\frac{\sum_{a \in \mathcal{V}(\sigma)} R_a}{\log_2 \mathsf{P}} \le 1.$$ -/
theorem limsup_sum_subsysSubIvaSet_le_one {K r H_max : ℕ} (hK : 2 ≤ K) {μ : Measure ℝ}
    (hμ : IsBoundedFadingLaw H_max μ) (σ : Equiv.Perm (Fin K)) :
    Filter.limsup (fun P : ℝ ↦
      sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a ∈ subsysSubIvaSet σ, R a) ''
        achievableNonCoopRates K r μ P) / Real.logb 2 P) Filter.atTop ≤ 1 := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hH_nn : (0 : ℝ) ≤ H_max := Nat.cast_nonneg H_max
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hprob_lt⟩ := hμ.exists_delta_complexFading_norm_le_lt
    (show 0 < ε / ((K : ℝ) + 1) by positivity)
  let p_δ : ℝ := (complexFadingMeasure μ).real {z : ℂ | ‖z‖ ≤ δ}
  let A_δ : ℝ := 1 + ((K : ℝ) - 2) * p_δ
  let C_δ : ℝ := (Real.log (1 + 2 * (K : ℝ) * (H_max : ℝ) ^ 2 / δ ^ 2) + (K : ℝ)) / Real.log 2
  have hp_nn : 0 ≤ p_δ := measureReal_nonneg
  have hA_nn : 0 ≤ A_δ := by dsimp only [A_δ]; nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_nn : 0 ≤ C_δ :=
    div_nonneg (add_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      (Nat.cast_nonneg _)) hlog2_pos.le
  have hB_nn : ∀ P ≥ (0 : ℝ), 0 ≤
      A_δ * Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) + C_δ :=
    fun P hP0 ↦ add_nonneg (mul_nonneg hA_nn (Real.logb_nonneg (by norm_num)
      (by linarith [show 0 ≤ 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P by positivity]))) hC_nn
  have hsup_le : Filter.limsup (fun P : ℝ ↦
      sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a ∈ subsysSubIvaSet σ, R a) ''
        achievableNonCoopRates K r μ P) / Real.logb 2 P) Filter.atTop ≤ A_δ := by
    refine limsup_const_mul_logb2_add_div_le hK hμ.pos_H_max A_δ C_δ hA_nn ?_ ?_
    · filter_upwards with P
      refine Real.sSup_nonneg ?_
      rintro x ⟨R, hR, rfl⟩
      exact Finset.sum_nonneg fun a _ ↦
        (isAchievableNonCoopRateTuple_iff.mp (mem_achievableNonCoopRates_iff.mp hR)).1 a
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with P hP0
      refine Real.sSup_le ?_ (hB_nn P hP0)
      rintro x ⟨R, hR, rfl⟩
      exact sum_subsysSubIvaSet_rate_le hK hμ (mem_achievableNonCoopRates_iff.mp hR) σ hδ
  have hA_le : A_δ ≤ 1 + ε := by
    have hmul : ((K : ℝ) - 2) * p_δ ≤ ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := by
      have hle : ((K : ℝ) - 2) * p_δ ≤ ((K : ℝ) + 1) * p_δ := by nlinarith
      exact hle.trans (mul_le_mul_of_nonneg_left hprob_lt.le (by linarith))
    have heq : ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) = ε := by
      field_simp [show (K : ℝ) + 1 ≠ 0 by linarith]
    dsimp only [A_δ]; linarith
  exact hsup_le.trans hA_le

/-- **Lemma 2** on the cyclic subsystem $\mathcal{V}(t, j)$:
$$\varlimsup_{\mathsf{P} \to \infty} \sup_{\mathbf{R} \in \mathcal{C}_{\mathrm{nc}}(\mathsf{P})}
\frac{\sum_{a \in \mathcal{V}(t, j)} R_a}{\log_2 \mathsf{P}} \le 1.$$ -/
theorem limsup_sum_cyclicSubsysSubIvaSet_le_one {K r H_max : ℕ} (hK : 2 ≤ K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) (t j : Fin K) (hjt : j ≠ t) :
    Filter.limsup (fun P : ℝ ↦
      sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a ∈ cyclicSubsysSubIvaSet hK t j hjt, R a) ''
        achievableNonCoopRates K r μ P) / Real.logb 2 P) Filter.atTop ≤ 1 := by
  simpa only [cyclicSubsysSubIvaSet_def] using
    limsup_sum_subsysSubIvaSet_le_one hK hμ (cyclicSubsysPerm hK t j hjt)

/-- **Section V Non-Cooperative SDoF Converse** (Eq. (45)–line 988, `isit2026_ver7.tex:956–988`):
under $2 \le \mathsf{K}$, $1 \le \mathsf{r} \le \mathsf{K}$, and bounded fading,
$$\mathrm{SDoF}_{\mathrm{nc}}(\mathsf{r}) \le
\frac{\mathsf{K}(\mathsf{K}-1)\mathsf{r}}{(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}.$$ -/
theorem nonCoopSDoF_le {K r H_max : ℕ} (hK : 2 ≤ K) (hr1 : 1 ≤ r) (hrK : r ≤ K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    nonCoopSDoF K r μ ≤
      ((K : ℝ) * ((K : ℝ) - 1) * (r : ℝ)) / (((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1) := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let B_nc : ℝ := ((K : ℝ) * ((K : ℝ) - 1) * (r : ℝ)) / (((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1)
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hrR_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hden_pos : 0 < ((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1 := by nlinarith
  have hBnc_pos : 0 < B_nc := by dsimp only [B_nc]; positivity
  rcases eq_or_lt_of_le hrK with rfl | hrK_lt
  · rw [nonCoopSDoF_self_eq_zero]
    exact hBnc_pos.le
  · rcases eq_or_lt_of_le hK with rfl | hK3
    · have hr_eq : r = 1 := by omega
      subst hr_eq
      have hB2 :
          ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ) /
            ((((2 : ℕ) : ℝ) - 2) * ((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - 1) = (2 : ℝ) := by norm_num
      rw [hB2]
      exact (nonCoopSDoF_le_sdof hμ).trans (sdof_le_of_boundedFading hμ)
    · have hKm1_pos' : (0 : ℝ) < (K : ℝ) - 1 := hKm1_pos
      have hH_nn : (0 : ℝ) ≤ H_max := Nat.cast_nonneg H_max
      let N_sub : ℝ := ((Nat.choose (K - 2) r + r * Nat.choose (K - 1) r : ℕ) : ℝ)
      let N_tot : ℝ := ((r * Nat.choose K r * (K - r) : ℕ) : ℝ)
      have hN_tot_pos : 0 < N_tot := by
        dsimp only [N_tot]
        exact_mod_cast Nat.mul_pos (Nat.mul_pos hr1 (Nat.choose_pos hrK_lt.le))
          (Nat.sub_pos_of_lt hrK_lt)
      have hN_sub_pos : 0 < N_sub := by
        have h1 : 0 < Nat.choose (K - 1) r := Nat.choose_pos (by omega)
        dsimp only [N_sub]
        exact_mod_cast Nat.add_pos_right _ (Nat.mul_pos hr1 h1)
      have hratio_eq : N_tot / N_sub = B_nc := subIva_card_div_subsys_card_eq hK3 hrK_lt
      rw [nonCoopSDoF_def]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hprob_lt⟩ := hμ.exists_delta_complexFading_norm_le_lt
        (show 0 < ε / (((K : ℝ) + 1) * B_nc) by positivity)
      let p_δ : ℝ := (complexFadingMeasure μ).real {z : ℂ | ‖z‖ ≤ δ}
      let A_δ : ℝ := 1 + ((K : ℝ) - 2) * p_δ
      let C_δ : ℝ := (Real.log (1 + 2 * (K : ℝ) * (H_max : ℝ) ^ 2 / δ ^ 2) + (K : ℝ)) / Real.log 2
      have hp_nn : 0 ≤ p_δ := measureReal_nonneg
      have hA_nn : 0 ≤ A_δ := by dsimp only [A_δ]; nlinarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hC_nn : 0 ≤ C_δ :=
        div_nonneg (add_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
          (Nat.cast_nonneg _)) hlog2_pos.le
      have hB_nn : ∀ P ≥ (0 : ℝ), 0 ≤
          A_δ * Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) + C_δ :=
        fun P hP0 ↦ add_nonneg (mul_nonneg hA_nn (Real.logb_nonneg (by norm_num)
          (by linarith [show 0 ≤ 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P by positivity])))
          hC_nn
      have hsup_P : ∀ P ≥ (0 : ℝ),
          sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) '' achievableNonCoopRates K r μ P) ≤
            (B_nc * A_δ) * Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) +
              (B_nc * C_δ) := by
        intro P hP0
        have hmul_nn : 0 ≤ B_nc * (A_δ * Real.logb 2
            (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) + C_δ) :=
          mul_nonneg hBnc_pos.le (hB_nn P hP0)
        refine Real.sSup_le ?_ (by linarith)
        rintro x ⟨R, hR, rfl⟩
        let B_P : ℝ := A_δ * Real.logb 2 (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) + C_δ
        have hsum_perm :
            (∑ σ : Equiv.Perm (Fin K), ∑ a ∈ subsysSubIvaSet σ, R a) ≤
              (Nat.factorial K : ℝ) * B_P := by
          calc ∑ σ : Equiv.Perm (Fin K), ∑ a ∈ subsysSubIvaSet σ, R a
              ≤ ∑ _σ : Equiv.Perm (Fin K), B_P := Finset.sum_le_sum fun σ _ ↦
                sum_subsysSubIvaSet_rate_le hK hμ (mem_achievableNonCoopRates_iff.mp hR) σ hδ
            _ = (Nat.factorial K : ℝ) * B_P := by simp [Fintype.card_perm]
        rw [sum_perm_subsysSubIvaSet_eq hK3 hr1 hrK_lt R] at hsum_perm
        have hfact_pos : (0 : ℝ) < (Nat.factorial K : ℝ) := by exact_mod_cast Nat.factorial_pos K
        have hcoef_eq :
            ((Nat.factorial K * (Nat.choose (K - 2) r + r * Nat.choose (K - 1) r) : ℕ) : ℝ) /
                ((r * Nat.choose K r * (K - r) : ℕ) : ℝ) =
              (Nat.factorial K : ℝ) * (N_sub / N_tot) := by
          push_cast [N_sub, N_tot]; ring
        rw [hcoef_eq, mul_assoc] at hsum_perm
        have hsub_le := le_of_mul_le_mul_left hsum_perm hfact_pos
        have hB_inv : N_sub / N_tot = B_nc⁻¹ := by rw [← hratio_eq, inv_div]
        rw [hB_inv, inv_mul_le_iff₀ hBnc_pos] at hsub_le
        linarith
      have hlimsup_le :
          Filter.limsup (fun P : ℝ ↦ sSup ((fun R : SubIvaIdx K r → ℝ ↦ ∑ a, R a) ''
              achievableNonCoopRates K r μ P) / Real.logb 2 P) Filter.atTop ≤ B_nc * A_δ := by
        refine limsup_const_mul_logb2_add_div_le hK hμ.pos_H_max (B_nc * A_δ) (B_nc * C_δ)
          (mul_nonneg hBnc_pos.le hA_nn) ?_ ?_
        · filter_upwards with P
          refine Real.sSup_nonneg ?_
          rintro x ⟨R, hR, rfl⟩
          exact Finset.sum_nonneg fun a _ ↦
            (isAchievableNonCoopRateTuple_iff.mp (mem_achievableNonCoopRates_iff.mp hR)).1 a
        · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with P hP0
          exact hsup_P P hP0
      have hBA_le : B_nc * A_δ ≤ B_nc + ε := by
        have hmul : ((K : ℝ) - 2) * p_δ * B_nc ≤
            (((K : ℝ) + 1) * B_nc) * (ε / (((K : ℝ) + 1) * B_nc)) := by
          have hle : ((K : ℝ) - 2) * p_δ * B_nc ≤ (((K : ℝ) + 1) * B_nc) * p_δ := by nlinarith
          exact hle.trans (mul_le_mul_of_nonneg_left hprob_lt.le (by positivity))
        have heq : (((K : ℝ) + 1) * B_nc) * (ε / (((K : ℝ) + 1) * B_nc)) = ε := by
          field_simp [show ((K : ℝ) + 1) * B_nc ≠ 0 by positivity]
        dsimp only [A_δ]; linarith
      exact hlimsup_le.trans hBA_le

/-- **Theorem 2 (Eq. (13), `isit2026_ver7.tex:319–328`)**: under
$2 \le \mathsf{K}$, $1 \le \mathsf{r} \le \mathsf{K}$, and bounded fading
`IsBoundedFadingLaw H_max μ`,
every achievable non-cooperative sub-IVA NDT satisfies
$$\Delta \ge \frac{1}{\mathsf{K}}\left(1 - \frac{\mathsf{r}}{\mathsf{K}}\right) \cdot
\frac{(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}{\mathsf{r}(\mathsf{K}-1)},$$
and whenever the achievable non-cooperative NDT set is nonempty,
$\Delta_{\mathrm{nc}}(\mathsf{r})$ satisfies the same lower bound. -/
theorem nonCoopCombinatorialNDT_ge {K r H_max : ℕ} (hK : 2 ≤ K) (hr1 : 1 ≤ r) (hrK : r ≤ K)
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    (∀ Δ : ℝ, IsAchievableNonCoopNDT K r μ Δ → nonCoopConverseNDTBound K r ≤ Δ) ∧
      ({Δ | IsAchievableNonCoopNDT K r μ Δ}.Nonempty →
        nonCoopConverseNDTBound K r ≤ nonCoopCombinatorialNDT K r μ) := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  rcases eq_or_lt_of_le hrK with rfl | hrK_lt
  · have hbound0 : nonCoopConverseNDTBound r r = 0 := by
      rw [nonCoopConverseNDTBound_def]
      have hrne : (r : ℝ) ≠ 0 := by positivity
      simp [div_self hrne]
    refine ⟨fun Δ hΔ ↦ ?_, fun _ ↦ ?_⟩
    · rw [hbound0]
      exact (isAchievableNonCoopNDT_iff.mp hΔ).1
    · rw [hbound0, nonCoopCombinatorialNDT_def]
      exact Real.sInf_nonneg fun Δ hΔ ↦ (isAchievableNonCoopNDT_iff.mp hΔ).1
  · let B_nc : ℝ :=
      ((K : ℝ) * ((K : ℝ) - 1) * (r : ℝ)) / (((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1)
    have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
    have hrR_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hden_pos : 0 < ((K : ℝ) - 2) * (r : ℝ) + (K : ℝ) - 1 := by nlinarith
    have hBnc_pos : 0 < B_nc := by dsimp only [B_nc]; positivity
    have heq_bound : (1 - (r : ℝ) / (K : ℝ)) / B_nc = nonCoopConverseNDTBound K r := by
      rw [nonCoopConverseNDTBound_def]
      dsimp only [B_nc]
      have hKne : (K : ℝ) ≠ 0 := by linarith
      have hKm1' : (K : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hKne, hKm1', hrR_pos.ne', hden_pos.ne']
    have hbridge := div_le_nonCoopCombinatorialNDT_of_nonCoopSDoF_le hr1 hrK_lt hμ hBnc_pos
      (nonCoopSDoF_le hK hr1 hrK_lt.le hμ)
    rwa [heq_bound] at hbridge

end Papers.arxiv_2601_11844
