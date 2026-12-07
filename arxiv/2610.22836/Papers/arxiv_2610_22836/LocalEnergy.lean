module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Tan, Zhen Zhang, Qing-Long Zhou, "Metric
   Poissonian Pair Correlation Property Part 1: The Case \(n+\log n\)", arXiv:2610.22836 (v2),
   https://arxiv.org/abs/2610.22836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22836.Defs

/-!
# Dyadic Box Energy, Sign Splitting, and Unit-Scale Lower Bound for $n + \log n$

Local approximate additive energy estimates and structural decompositions (`arXiv:2610.22836v2`)
for the sequence $a_n = n + \log n$:

- **Dyadic box energy bound** (`Papers.arxiv_2610_22836.card_localEnergySet_le`): for
  $P, H \ge 1$ and $0 < \gamma \le 1$, the dyadic local energy set $\mathcal{E}_{P,H}(\gamma)$
  satisfies $\#\mathcal{E}_{P,H}(\gamma) \le 5PH + 40\gamma P^2(P + H)$, proved by bounding the
  logarithmic part of $\Delta_{h_1}(n) - \Delta_{h_2}(m)$ within $\log 4$ (restricting $h_2$ to at
  most $5$ integers) and applying the mean value theorem to $x \mapsto \Delta_{h_2}(x)$ on
  $[P, 2P]$.
- **Positive-gap energy and sign splitting** (`Papers.arxiv_2610_22836.posEnergySet`,
  `Papers.arxiv_2610_22836.card_approxEnergySet_eq_sq_add_two_mul`): exact decomposition
  $\#\mathcal{E}_N(\gamma) = N^2 + 2\#E^+_{N,\gamma}$ for $0 < \gamma \le 1$, using the fact
  that every positive difference $a_m - a_n$ ($1 \le n < m$) strictly exceeds $1$.
- **Unit-scale cubic lower bound**
  (`Papers.arxiv_2610_22836.exists_cubic_card_approxEnergySet_one`):
  $\#\mathcal{E}_N(1) \gg N^3$ for $N \ge 8$, showing that unit-scale additive energy criteria do
  not apply to $n + \log n$.

## Main declarations

- `Papers.arxiv_2610_22836.card_localEnergySet_le`: dyadic box estimate
  $\#\mathcal{E}_{P,H}(\gamma) \le 5PH + 40\gamma P^2(P + H)$.
- `Papers.arxiv_2610_22836.posEnergySet`,
  `Papers.arxiv_2610_22836.card_approxEnergySet_eq_sq_add_two_mul`: positive-gap energy set
  $E^+_{N,\gamma}$ and exact identity $\#\mathcal{E}_N(\gamma) = N^2 + 2\#E^+_{N,\gamma}$.
- `Papers.arxiv_2610_22836.exists_cubic_card_approxEnergySet_one`: unit-scale lower bound
  $\#\mathcal{E}_N(1) \ge c N^3$ for $N \ge 8$.

## Source correspondence

- `sec:energy`, `local-energy`: `Papers.arxiv_2610_22836.card_localEnergySet_le`.
- `de:energy`, `eq:adjacent-bins`: `Papers.arxiv_2610_22836.posEnergySet` and
  `Papers.arxiv_2610_22836.card_approxEnergySet_eq_sq_add_two_mul`.
- Section 1 unit-scale lower bound (`n+logn.tex`, lines 375--387):
  `Papers.arxiv_2610_22836.exists_cubic_card_approxEnergySet_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_22836

/-! ### Dyadic local energy estimate -/

private lemma log_four_lt_two : Real.log 4 < 2 := by
  have hlog2 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)
    linarith
  have h4 : (4 : ℝ) = 2 * 2 := by norm_num
  rw [h4, Real.log_mul two_ne_zero two_ne_zero]
  linarith

private lemma log_one_add_div_sub_lt_log_four {P H n h₁ m h₂ : ℕ}
    (hP : 1 ≤ P) (hH : 1 ≤ H)
    (hnP : P ≤ n) (hh₁2H : h₁ < 2 * H) (hmP : P ≤ m) (hm2P : m < 2 * P) (hh₂H : H ≤ h₂) :
    Real.log (1 + (h₁ : ℝ) / (n : ℝ)) - Real.log (1 + (h₂ : ℝ) / (m : ℝ)) < Real.log 4 := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hn_ge : (P : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnP
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hP.trans hmP)
  have hm_lt : (m : ℝ) < 2 * (P : ℝ) := by exact_mod_cast hm2P
  have hh₁_lt : (h₁ : ℝ) < 2 * (H : ℝ) := by exact_mod_cast hh₁2H
  have hh₂_ge : (H : ℝ) ≤ (h₂ : ℝ) := Nat.cast_le.mpr hh₂H
  have hdiv1 : (h₁ : ℝ) / (n : ℝ) < 2 * (H : ℝ) / (P : ℝ) := by
    calc (h₁ : ℝ) / (n : ℝ)
        ≤ (h₁ : ℝ) / (P : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg h₁) hP_pos hn_ge
      _ < 2 * (H : ℝ) / (P : ℝ) := div_lt_div_of_pos_right hh₁_lt hP_pos
  have hdiv2 : (H : ℝ) / (2 * (P : ℝ)) ≤ (h₂ : ℝ) / (m : ℝ) := by
    calc (H : ℝ) / (2 * (P : ℝ))
        ≤ (H : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_left hH_pos.le hm_pos hm_lt.le
      _ ≤ (h₂ : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hh₂_ge hm_pos.le
  have harg1_pos : 0 < 1 + (h₁ : ℝ) / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := hP_pos.trans_le hn_ge
    positivity
  have harg2_pos : 0 < 1 + (h₂ : ℝ) / (m : ℝ) := by
    have : 0 ≤ (H : ℝ) / (2 * (P : ℝ)) := by positivity
    linarith
  have hlt : 1 + (h₁ : ℝ) / (n : ℝ) < 4 * (1 + (h₂ : ℝ) / (m : ℝ)) := by
    have heq : 4 * (1 + (H : ℝ) / (2 * (P : ℝ))) = 4 + 2 * (H : ℝ) / (P : ℝ) := by
      field_simp [hP_pos.ne']
      ring
    linarith
  have hlog := Real.log_lt_log harg1_pos hlt
  rw [Real.log_mul (by norm_num) harg2_pos.ne'] at hlog
  linarith

private lemma abs_log_one_add_div_sub_lt_log_four {P H n h₁ m h₂ : ℕ}
    (hP : 1 ≤ P) (hH : 1 ≤ H)
    (hn : n ∈ Finset.Ico P (2 * P)) (hh₁ : h₁ ∈ Finset.Ico H (2 * H))
    (hm : m ∈ Finset.Ico P (2 * P)) (hh₂ : h₂ ∈ Finset.Ico H (2 * H)) :
    |Real.log (1 + (h₁ : ℝ) / (n : ℝ)) - Real.log (1 + (h₂ : ℝ) / (m : ℝ))| < Real.log 4 := by
  rw [Finset.mem_Ico] at hn hh₁ hm hh₂
  rw [abs_sub_lt_iff]
  exact ⟨log_one_add_div_sub_lt_log_four hP hH hn.1 hh₁.2 hm.1 hm.2 hh₂.1,
    log_one_add_div_sub_lt_log_four hP hH hm.1 hh₂.2 hn.1 hn.2 hh₁.1⟩

private lemma mem_Icc_sub_two_add_two_of_gap_sub_le {P H n h₁ m h₂ : ℕ} {γ : ℝ}
    (hP : 1 ≤ P) (hH : 1 ≤ H) (hγ1 : γ ≤ 1)
    (hn : n ∈ Finset.Ico P (2 * P)) (hh₁ : h₁ ∈ Finset.Ico H (2 * H))
    (hm : m ∈ Finset.Ico P (2 * P)) (hh₂ : h₂ ∈ Finset.Ico H (2 * H))
    (hgap : |gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)| ≤ γ) :
    h₂ ∈ Finset.Icc (h₁ - 2) (h₁ + 2) := by
  have hlog := abs_log_one_add_div_sub_lt_log_four hP hH hn hh₁ hm hh₂
  have hlog4 : Real.log 4 < 2 := log_four_lt_two
  have hsplit : (h₁ : ℝ) - (h₂ : ℝ) =
      (gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)) -
        (Real.log (1 + (h₁ : ℝ) / (n : ℝ)) - Real.log (1 + (h₂ : ℝ) / (m : ℝ))) := by
    rw [gapNAddLog_def, gapNAddLog_def]
    ring
  have habs : |(h₁ : ℝ) - (h₂ : ℝ)| < 3 := by
    rw [hsplit]
    calc |(gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)) -
            (Real.log (1 + (h₁ : ℝ) / (n : ℝ)) - Real.log (1 + (h₂ : ℝ) / (m : ℝ)))|
        ≤ |gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)| +
            |Real.log (1 + (h₁ : ℝ) / (n : ℝ)) - Real.log (1 + (h₂ : ℝ) / (m : ℝ))| :=
          abs_sub _ _
      _ < γ + 2 := by linarith
      _ ≤ 3 := by linarith
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hloZ : (-3 : ℤ) < (h₁ : ℤ) - (h₂ : ℤ) := by exact_mod_cast hlo
  have hhiZ : (h₁ : ℤ) - (h₂ : ℤ) < 3 := by exact_mod_cast hhi
  rw [Finset.mem_Icc]
  omega

private lemma hasDerivAt_gapNAddLog (h : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gapNAddLog h) (-(h : ℝ) / (x * (x + (h : ℝ)))) x := by
  have hxh_pos : 0 < x + (h : ℝ) := by positivity
  have hquot_pos : 0 < 1 + (h : ℝ) / x := by positivity
  have hinv : HasDerivAt (fun t : ℝ ↦ (h : ℝ) / t) ((h : ℝ) * -(x ^ 2)⁻¹) x := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hx.ne').const_mul (h : ℝ)
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + (h : ℝ) / t) (0 + (h : ℝ) * -(x ^ 2)⁻¹) x :=
    (hasDerivAt_const x (1 : ℝ)).add hinv
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + (h : ℝ) / t))
      ((0 + (h : ℝ) * -(x ^ 2)⁻¹) / (1 + (h : ℝ) / x)) x :=
    hinner.log hquot_pos.ne'
  have hsum : HasDerivAt (gapNAddLog h)
      (0 + (0 + (h : ℝ) * -(x ^ 2)⁻¹) / (1 + (h : ℝ) / x)) x := by
    rw [show gapNAddLog h = fun t : ℝ ↦ (h : ℝ) + Real.log (1 + (h : ℝ) / t) from
      funext (gapNAddLog_def h)]
    exact (hasDerivAt_const x (h : ℝ)).add hlog
  refine hsum.congr_deriv ?_
  field_simp [hx.ne', hxh_pos.ne']
  ring

private lemma sub_le_of_gapNAddLog_sub_le {P H h₂ a b : ℕ} {γ : ℝ}
    (hP : 1 ≤ P) (hH : 1 ≤ H) (hγ0 : 0 < γ)
    (hh₂H : H ≤ h₂) (hh₂2H : h₂ < 2 * H)
    (haP : P ≤ a) (hab : a ≤ b) (hb2P : b < 2 * P)
    (hdiff : |gapNAddLog h₂ (b : ℝ) - gapNAddLog h₂ (a : ℝ)| ≤ 2 * γ) :
    (b : ℝ) - (a : ℝ) ≤ 8 * γ * (P : ℝ) * ((P : ℝ) + (H : ℝ)) / (H : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [sub_self]
    positivity
  · have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (hP.trans haP)
    have hab_real : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hlt
    have hcont : ContinuousOn (gapNAddLog h₂) (Set.Icc (a : ℝ) (b : ℝ)) := by
      intro x hx
      exact (hasDerivAt_gapNAddLog h₂ (ha_pos.trans_le hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo (a : ℝ) (b : ℝ),
        HasDerivAt (gapNAddLog h₂) (-(h₂ : ℝ) / (x * (x + (h₂ : ℝ)))) x :=
      fun x hx ↦ hasDerivAt_gapNAddLog h₂ (ha_pos.trans hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gapNAddLog h₂)
      (fun x : ℝ ↦ -(h₂ : ℝ) / (x * (x + (h₂ : ℝ)))) hab_real hcont hderiv
    have hξ_pos : 0 < ξ := ha_pos.trans hξ.1
    have hξ_lt : ξ < 2 * (P : ℝ) := hξ.2.trans (by exact_mod_cast hb2P)
    have hh₂_ge : (H : ℝ) ≤ (h₂ : ℝ) := Nat.cast_le.mpr hh₂H
    have hh₂_lt : (h₂ : ℝ) < 2 * (H : ℝ) := by exact_mod_cast hh₂2H
    have hdenom_pos : 0 < ξ * (ξ + (h₂ : ℝ)) := by positivity
    have hdenom_le : ξ * (ξ + (h₂ : ℝ)) ≤ 4 * (P : ℝ) * ((P : ℝ) + (H : ℝ)) := by
      have h1 : ξ + (h₂ : ℝ) ≤ 2 * ((P : ℝ) + (H : ℝ)) := by linarith
      nlinarith
    have hderiv_lb : (H : ℝ) / (4 * (P : ℝ) * ((P : ℝ) + (H : ℝ))) ≤
        (h₂ : ℝ) / (ξ * (ξ + (h₂ : ℝ))) := by
      calc (H : ℝ) / (4 * (P : ℝ) * ((P : ℝ) + (H : ℝ)))
          ≤ (H : ℝ) / (ξ * (ξ + (h₂ : ℝ))) :=
            div_le_div_of_nonneg_left hH_pos.le hdenom_pos hdenom_le
        _ ≤ (h₂ : ℝ) / (ξ * (ξ + (h₂ : ℝ))) :=
            div_le_div_of_nonneg_right hh₂_ge hdenom_pos.le
    have hba_pos : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab_real
    have heq_diff : gapNAddLog h₂ (b : ℝ) - gapNAddLog h₂ (a : ℝ) =
        (-(h₂ : ℝ) / (ξ * (ξ + (h₂ : ℝ)))) * ((b : ℝ) - (a : ℝ)) := by
      rw [hslope, div_mul_cancel₀ _ hba_pos.ne']
    have habs_eq : |gapNAddLog h₂ (b : ℝ) - gapNAddLog h₂ (a : ℝ)| =
        ((h₂ : ℝ) / (ξ * (ξ + (h₂ : ℝ)))) * ((b : ℝ) - (a : ℝ)) := by
      rw [heq_diff, abs_mul, abs_of_pos hba_pos, neg_div, abs_neg,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg h₂) hdenom_pos.le)]
    have hmul_le : (H : ℝ) / (4 * (P : ℝ) * ((P : ℝ) + (H : ℝ))) * ((b : ℝ) - (a : ℝ)) ≤
        2 * γ := by
      calc (H : ℝ) / (4 * (P : ℝ) * ((P : ℝ) + (H : ℝ))) * ((b : ℝ) - (a : ℝ))
          ≤ ((h₂ : ℝ) / (ξ * (ξ + (h₂ : ℝ)))) * ((b : ℝ) - (a : ℝ)) :=
            mul_le_mul_of_nonneg_right hderiv_lb hba_pos.le
        _ = |gapNAddLog h₂ (b : ℝ) - gapNAddLog h₂ (a : ℝ)| := habs_eq.symm
        _ ≤ 2 * γ := hdiff
    have h4P_pos : 0 < 4 * (P : ℝ) * ((P : ℝ) + (H : ℝ)) := by positivity
    rw [le_div_iff₀ hH_pos]
    rw [div_mul_eq_mul_div, div_le_iff₀ h4P_pos] at hmul_le
    linarith

private lemma card_admissible_m_le {P H n h₁ h₂ : ℕ} {γ : ℝ}
    (hP : 1 ≤ P) (hH : 1 ≤ H) (hγ0 : 0 < γ)
    (hh₂ : h₂ ∈ Finset.Ico H (2 * H)) :
    (((Finset.Ico P (2 * P)).filter
        fun m : ℕ ↦ |gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)| ≤ γ).card : ℝ) ≤
      1 + 8 * γ * (P : ℝ) * ((P : ℝ) + (H : ℝ)) / (H : ℝ) := by
  set S := (Finset.Ico P (2 * P)).filter
    fun m : ℕ ↦ |gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)| ≤ γ
  rcases S.eq_empty_or_nonempty with hS_empty | hS
  · rw [hS_empty, Finset.card_empty, Nat.cast_zero]
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
    positivity
  · let a := S.min' hS
    let b := S.max' hS
    have ha_mem : a ∈ S := S.min'_mem hS
    have hb_mem : b ∈ S := S.max'_mem hS
    have hab : a ≤ b := S.min'_le b hb_mem
    have hsub : S ⊆ Finset.Icc a b := fun m hm ↦
      Finset.mem_Icc.mpr ⟨S.min'_le m hm, S.le_max' m hm⟩
    have hcard_nat : S.card ≤ b - a + 1 := by
      calc S.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
        _ = b + 1 - a := Nat.card_Icc a b
        _ = b - a + 1 := by omega
    have hcard_real : (S.card : ℝ) ≤ 1 + ((b : ℝ) - (a : ℝ)) := by
      have hcast : ((b - a + 1 : ℕ) : ℝ) = ((b : ℝ) - (a : ℝ)) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]
      have hle : (S.card : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
      linarith
    rw [Finset.mem_filter, Finset.mem_Ico] at ha_mem hb_mem
    rw [Finset.mem_Ico] at hh₂
    have hdiff : |gapNAddLog h₂ (b : ℝ) - gapNAddLog h₂ (a : ℝ)| ≤ 2 * γ := by
      have htri := abs_sub_le (gapNAddLog h₂ (b : ℝ)) (gapNAddLog h₁ (n : ℝ))
        (gapNAddLog h₂ (a : ℝ))
      rw [abs_sub_comm (gapNAddLog h₂ (b : ℝ)) (gapNAddLog h₁ (n : ℝ))] at htri
      linarith [ha_mem.2, hb_mem.2]
    have hsub_le := sub_le_of_gapNAddLog_sub_le hP hH hγ0 hh₂.1 hh₂.2 ha_mem.1.1 hab
      hb_mem.1.2 hdiff
    linarith

/-- For $P, H \ge 1$ and $0 < \gamma \le 1$, the dyadic local energy set $\mathcal{E}_{P,H}(\gamma)$
has cardinality at most $5PH + 40\gamma P^2(P + H)$. -/
theorem card_localEnergySet_le {P H : ℕ} {γ : ℝ}
    (hP : 1 ≤ P) (hH : 1 ≤ H) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ((localEnergySet P H γ).card : ℝ) ≤
      5 * (P : ℝ) * (H : ℝ) + 40 * γ * (P : ℝ) ^ 2 * ((P : ℝ) + (H : ℝ)) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  set M_bound : ℝ := 1 + 8 * γ * (P : ℝ) * ((P : ℝ) + (H : ℝ)) / (H : ℝ)
  have hM_nonneg : 0 ≤ M_bound := by positivity
  have hcard_eq : (localEnergySet P H γ).card =
      ∑ n ∈ Finset.Ico P (2 * P), ∑ h₁ ∈ Finset.Ico H (2 * H),
        ∑ h₂ ∈ Finset.Ico H (2 * H),
          ((Finset.Ico P (2 * P)).filter
            fun m : ℕ ↦ |gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)| ≤ γ).card := by
    simp_rw [localEnergySet_def, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun h₁ _ ↦ ?_
    exact Finset.sum_comm
  rw [hcard_eq]
  push_cast
  have hinner : ∀ n ∈ Finset.Ico P (2 * P), ∀ h₁ ∈ Finset.Ico H (2 * H),
      (∑ h₂ ∈ Finset.Ico H (2 * H),
          (((Finset.Ico P (2 * P)).filter
            fun m : ℕ ↦ |gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)| ≤ γ).card : ℝ)) ≤
        5 * M_bound := by
    intro n hn h₁ hh₁
    let K := Finset.Ico H (2 * H) ∩ Finset.Icc (h₁ - 2) (h₁ + 2)
    have hsum_eq :
        (∑ h₂ ∈ Finset.Ico H (2 * H),
          (((Finset.Ico P (2 * P)).filter
            fun m : ℕ ↦ |gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)| ≤ γ).card : ℝ)) =
        ∑ h₂ ∈ K,
          (((Finset.Ico P (2 * P)).filter
            fun m : ℕ ↦ |gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)| ≤ γ).card : ℝ) := by
      refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
      intro h₂ hh₂ hnotK
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm hgap
      exact hnotK (Finset.mem_inter.mpr
        ⟨hh₂, mem_Icc_sub_two_add_two_of_gap_sub_le hP hH hγ1 hn hh₁ hm hh₂ hgap⟩)
    have hK_card : (K.card : ℝ) ≤ 5 := by
      have h1 : K.card ≤ (Finset.Icc (h₁ - 2) (h₁ + 2)).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h2 : (Finset.Icc (h₁ - 2) (h₁ + 2)).card ≤ 5 := by
        rw [Nat.card_Icc]
        omega
      exact_mod_cast h1.trans h2
    rw [hsum_eq]
    calc (∑ h₂ ∈ K,
            (((Finset.Ico P (2 * P)).filter
              fun m : ℕ ↦ |gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)| ≤ γ).card : ℝ))
        ≤ ∑ _h₂ ∈ K, M_bound :=
          Finset.sum_le_sum fun h₂ hh₂ ↦
            card_admissible_m_le hP hH hγ0 (Finset.mem_inter.mp hh₂).1
      _ = (K.card : ℝ) * M_bound := by simp
      _ ≤ 5 * M_bound := mul_le_mul_of_nonneg_right hK_card hM_nonneg
  calc (∑ n ∈ Finset.Ico P (2 * P), ∑ h₁ ∈ Finset.Ico H (2 * H),
          ∑ h₂ ∈ Finset.Ico H (2 * H),
            (((Finset.Ico P (2 * P)).filter
              fun m : ℕ ↦ |gapNAddLog h₁ (n : ℝ) - gapNAddLog h₂ (m : ℝ)| ≤ γ).card : ℝ))
      ≤ ∑ _n ∈ Finset.Ico P (2 * P), ∑ _h₁ ∈ Finset.Ico H (2 * H), 5 * M_bound :=
        Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun h₁ hh₁ ↦ hinner n hn h₁ hh₁
    _ = ((Finset.Ico P (2 * P)).card : ℝ) * ((Finset.Ico H (2 * H)).card : ℝ) * (5 * M_bound) := by
        simp [mul_assoc]
    _ = (P : ℝ) * (H : ℝ) * (5 * M_bound) := by
        rw [Nat.card_Ico, Nat.card_Ico, show 2 * P - P = P by omega, show 2 * H - H = H by omega]
    _ = 5 * (P : ℝ) * (H : ℝ) + 40 * γ * (P : ℝ) ^ 2 * ((P : ℝ) + (H : ℝ)) := by
        dsimp only [M_bound]
        field_simp [hH_pos.ne']
        ring

/-! ### Positive-gap energy set and exact sign-splitting identity -/

/-- Positive-gap four-point energy set $E^+_{N,\gamma}$ consisting of quadruples
$(n, h_1, m, h_2) \in \{1, \dots, N\}^4$ with $n + h_1 \le N$, $m + h_2 \le N$, and
$|\Delta_{h_1}(n) - \Delta_{h_2}(m)| < \gamma$. -/
noncomputable def posEnergySet (N : ℕ) (γ : ℝ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ
    (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))).filter
    fun q ↦ q.1 + q.2.1 ≤ N ∧ q.2.2.1 + q.2.2.2 ≤ N ∧
      |gapNAddLog q.2.1 (q.1 : ℝ) - gapNAddLog q.2.2.2 (q.2.2.1 : ℝ)| < γ

/-- Definitional formula for `Papers.arxiv_2610_22836.posEnergySet`. -/
theorem posEnergySet_def (N : ℕ) (γ : ℝ) :
    posEnergySet N γ =
      (Finset.Icc 1 N ×ˢ
        (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))).filter
        fun q ↦ q.1 + q.2.1 ≤ N ∧ q.2.2.1 + q.2.2.2 ≤ N ∧
          |gapNAddLog q.2.1 (q.1 : ℝ) - gapNAddLog q.2.2.2 (q.2.2.1 : ℝ)| < γ :=
  rfl

@[simp, grind =]
theorem mem_posEnergySet {N : ℕ} {γ : ℝ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ posEnergySet N γ ↔
      1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ q.1 + q.2.1 ≤ N ∧
        1 ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 ∧ q.2.2.1 + q.2.2.2 ≤ N ∧
        |gapNAddLog q.2.1 (q.1 : ℝ) - gapNAddLog q.2.2.2 (q.2.2.1 : ℝ)| < γ := by
  simp only [posEnergySet_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hq1, hq2, hq3, hq4⟩, hsum1, hsum2, hgap⟩
    exact ⟨hq1.1, hq2.1, hsum1, hq3.1, hq4.1, hsum2, hgap⟩
  · rintro ⟨hq1, hq2, hsum1, hq3, hq4, hsum2, hgap⟩
    exact ⟨⟨⟨hq1, by omega⟩, ⟨hq2, by omega⟩, ⟨hq3, by omega⟩, ⟨hq4, by omega⟩⟩,
      hsum1, hsum2, hgap⟩

/-- Exact sign-splitting identity $\#\mathcal{E}_N(\gamma) = N^2 + 2\#E^+_{N,\gamma}$ for
$0 < \gamma \le 1$: because every positive difference $a_m - a_n$ ($1 \le n < m$) exceeds $1$,
positive, negative, and zero differences cannot pair with one another. -/
theorem card_approxEnergySet_eq_sq_add_two_mul {N : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (approxEnergySet N γ).card = N ^ 2 + 2 * (posEnergySet N γ).card := by
  let diagSet := (approxEnergySet N γ).filter fun q ↦ q.1 = q.2.1 ∧ q.2.2.2 = q.2.2.1
  let posSet := (approxEnergySet N γ).filter fun q ↦ q.2.1 < q.1 ∧ q.2.2.1 < q.2.2.2
  let negSet := (approxEnergySet N γ).filter fun q ↦ q.1 < q.2.1 ∧ q.2.2.2 < q.2.2.1
  have hunion : approxEnergySet N γ = diagSet ∪ (posSet ∪ negSet) := by
    ext q
    simp only [diagSet, posSet, negSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      have hmem := mem_approxEnergySet.mp hq
      obtain ⟨hq1, -, hq2, -, hq3, -, hq4, -, hgap⟩ := hmem
      have hgap1 : |(seqNAddLog q.1 - seqNAddLog q.2.1) -
          (seqNAddLog q.2.2.2 - seqNAddLog q.2.2.1)| < 1 := by
        rw [show (seqNAddLog q.1 - seqNAddLog q.2.1) -
            (seqNAddLog q.2.2.2 - seqNAddLog q.2.2.1) =
          seqNAddLog q.1 - seqNAddLog q.2.1 + seqNAddLog q.2.2.1 - seqNAddLog q.2.2.2 by ring]
        exact hgap.trans_le hγ1
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hgap1
      rcases lt_trichotomy q.1 q.2.1 with h12_lt | h12_eq | h12_gt <;>
        rcases lt_trichotomy q.2.2.2 q.2.2.1 with h43_lt | h43_eq | h43_gt
      · exact Or.inr (Or.inr ⟨hq, h12_lt, h43_lt⟩)
      · exfalso
        have hd1 := one_lt_seqNAddLog_sub hq1 h12_lt
        rw [h43_eq] at hlo
        linarith
      · exfalso
        have hd1 := one_lt_seqNAddLog_sub hq1 h12_lt
        have hd2 := one_lt_seqNAddLog_sub hq3 h43_gt
        linarith
      · exfalso
        have hd2 := one_lt_seqNAddLog_sub hq4 h43_lt
        rw [h12_eq] at hhi
        linarith
      · exact Or.inl ⟨hq, h12_eq, h43_eq⟩
      · exfalso
        have hd2 := one_lt_seqNAddLog_sub hq3 h43_gt
        rw [h12_eq] at hlo
        linarith
      · exfalso
        have hd1 := one_lt_seqNAddLog_sub hq2 h12_gt
        have hd2 := one_lt_seqNAddLog_sub hq4 h43_lt
        linarith
      · exfalso
        have hd1 := one_lt_seqNAddLog_sub hq2 h12_gt
        rw [h43_eq] at hhi
        linarith
      · exact Or.inr (Or.inl ⟨hq, h12_gt, h43_gt⟩)
    · rintro (⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
  have hdisj_pn : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [posSet, negSet, Finset.mem_filter] at hq1 hq2
    omega
  have hdisj_d : Disjoint diagSet (posSet ∪ negSet) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [diagSet, posSet, negSet, Finset.mem_union, Finset.mem_filter] at hq1 hq2
    rcases hq2 with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega
  have hcard_diag : diagSet.card = N ^ 2 := by
    have hbij : diagSet.card = (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).card := by
      refine Finset.card_bij (fun q _ ↦ (q.1, q.2.2.1)) ?_ ?_ ?_
      · intro q hq
        simp only [diagSet, Finset.mem_filter, mem_approxEnergySet] at hq
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hq.1.1, hq.1.2.1⟩, ⟨hq.1.2.2.2.2.1, hq.1.2.2.2.2.2.1⟩⟩
      · rintro ⟨n₁, n₂, n₃, n₄⟩ hq₁ ⟨m₁, m₂, m₃, m₄⟩ hq₂ heq
        simp only [diagSet, Finset.mem_filter] at hq₁ hq₂
        simp only [Prod.mk.injEq] at heq ⊢
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨rfl, hq₁.2.1.symm.trans hq₂.2.1, rfl, hq₁.2.2.trans hq₂.2.2.symm⟩
      · rintro ⟨n₁, n₃⟩ hp
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
        refine ⟨(n₁, n₁, n₃, n₃), ?_, rfl⟩
        simp only [diagSet, Finset.mem_filter, mem_approxEnergySet]
        refine ⟨⟨hp.1.1, hp.1.2, hp.1.1, hp.1.2, hp.2.1, hp.2.2, hp.2.1, hp.2.2, ?_⟩,
          trivial, trivial⟩
        simpa using hγ0
    rw [hbij, Finset.card_product, Nat.card_Icc, show N + 1 - 1 = N by omega, sq]
  have hcard_pos : posSet.card = (posEnergySet N γ).card := by
    symm
    refine Finset.card_bij (fun q _ ↦ (q.1 + q.2.1, q.1, q.2.2.1, q.2.2.1 + q.2.2.2)) ?_ ?_ ?_
    · intro q hq
      rw [mem_posEnergySet] at hq
      obtain ⟨hn, hh₁, hnh₁, hm, hh₂, hmh₂, hgap⟩ := hq
      simp only [posSet, Finset.mem_filter, mem_approxEnergySet]
      refine ⟨⟨by omega, hnh₁, hn, by omega, hm, by omega, by omega, hmh₂, ?_⟩,
        by omega, by omega⟩
      rw [gapNAddLog_natCast_eq_sub hn q.2.1, gapNAddLog_natCast_eq_sub hm q.2.2.2] at hgap
      simpa only [sub_sub_eq_add_sub] using hgap
    · rintro ⟨n, h₁, m, h₂⟩ _ ⟨n', h₁', m', h₂'⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢
      omega
    · rintro ⟨n₁, n₂, n₃, n₄⟩ hq
      simp only [posSet, Finset.mem_filter, mem_approxEnergySet] at hq
      obtain ⟨⟨h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, hgap⟩, hlt1, hlt2⟩ := hq
      refine ⟨(n₂, n₁ - n₂, n₃, n₄ - n₃), ?_, ?_⟩
      · rw [mem_posEnergySet]
        dsimp only
        refine ⟨h2a, by omega, by omega, h3a, by omega, by omega, ?_⟩
        rw [gapNAddLog_natCast_eq_sub h2a (n₁ - n₂), gapNAddLog_natCast_eq_sub h3a (n₄ - n₃),
          Nat.add_sub_of_le hlt1.le, Nat.add_sub_of_le hlt2.le]
        rwa [sub_sub_eq_add_sub]
      · dsimp only
        exact Prod.ext (Nat.add_sub_of_le hlt1.le)
          (Prod.ext rfl (Prod.ext rfl (Nat.add_sub_of_le hlt2.le)))
  have hcard_neg : negSet.card = posSet.card := by
    refine Finset.card_bij (fun q _ ↦ (q.2.1, q.1, q.2.2.2, q.2.2.1)) ?_ ?_ ?_
    · intro q hq
      simp only [negSet, posSet, Finset.mem_filter, mem_approxEnergySet] at hq ⊢
      obtain ⟨⟨h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, hgap⟩, hlt1, hlt2⟩ := hq
      refine ⟨⟨h2a, h2b, h1a, h1b, h4a, h4b, h3a, h3b, ?_⟩, hlt1, hlt2⟩
      rw [show seqNAddLog q.2.1 - seqNAddLog q.1 + seqNAddLog q.2.2.2 - seqNAddLog q.2.2.1 =
        -(seqNAddLog q.1 - seqNAddLog q.2.1 + seqNAddLog q.2.2.1 - seqNAddLog q.2.2.2) by ring,
        abs_neg]
      exact hgap
    · rintro ⟨n₁, n₂, n₃, n₄⟩ _ ⟨m₁, m₂, m₃, m₄⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢
      tauto
    · rintro ⟨n₁, n₂, n₃, n₄⟩ hq
      refine ⟨(n₂, n₁, n₄, n₃), ?_, rfl⟩
      simp only [negSet, posSet, Finset.mem_filter, mem_approxEnergySet] at hq ⊢
      obtain ⟨⟨h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, hgap⟩, hlt1, hlt2⟩ := hq
      refine ⟨⟨h2a, h2b, h1a, h1b, h4a, h4b, h3a, h3b, ?_⟩, hlt1, hlt2⟩
      rw [show seqNAddLog n₂ - seqNAddLog n₁ + seqNAddLog n₄ - seqNAddLog n₃ =
        -(seqNAddLog n₁ - seqNAddLog n₂ + seqNAddLog n₃ - seqNAddLog n₄) by ring, abs_neg]
      exact hgap
  rw [hunion, Finset.card_union_of_disjoint hdisj_d, Finset.card_union_of_disjoint hdisj_pn,
    hcard_diag, hcard_neg, hcard_pos]
  ring

/-! ### Unit-scale cubic lower bound -/

/-- At unit tolerance $\gamma = 1$, the sequence $a_n = n + \log n$ has cubic approximate additive
energy: there exists a constant $c > 0$ such that $\#\mathcal{E}_N(1) \ge c N^3$ for all
$N \ge 8$. -/
theorem exists_cubic_card_approxEnergySet_one :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 8 ≤ N →
      c * (N : ℝ) ^ 3 ≤ ((approxEnergySet N 1).card : ℝ) := by
  refine ⟨1 / 512, by norm_num, ?_⟩
  intro N hN
  let Hset := Finset.Icc 1 (N / 4)
  let Aset := Finset.Ioc (N / 2) (3 * N / 4)
  let T := Hset ×ˢ (Aset ×ˢ Aset)
  let ψ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ :=
    fun x ↦ (x.2.1 + x.1, x.2.1, x.2.2, x.2.2 + x.1)
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨h₁, n₁, m₁⟩ ⟨h₂, n₂, m₂⟩ heq
    simp only [ψ, Prod.mk.injEq] at heq ⊢
    omega
  have hsub : T.image ψ ⊆ approxEnergySet N 1 := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨⟨h, n₁, n₂⟩, hx, rfl⟩ := hq
    simp only [T, Hset, Aset, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc] at hx
    obtain ⟨⟨hh1, hhN⟩, ⟨hn1_lo, hn1_hi⟩, ⟨hn2_lo, hn2_hi⟩⟩ := hx
    have hn1_pos_nat : 1 ≤ n₁ := by omega
    have hn2_pos_nat : 1 ≤ n₂ := by omega
    dsimp only [ψ]
    rw [mem_approxEnergySet]
    dsimp only
    refine ⟨by omega, by omega, hn1_pos_nat, by omega, hn2_pos_nat, by omega, by omega, by omega,
      ?_⟩
    have hlog_bound : ∀ n : ℕ, N / 2 < n →
        0 < Real.log (1 + (h : ℝ) / (n : ℝ)) ∧
          Real.log (1 + (h : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
      intro n hn_gt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
      have h2n : N < 2 * n := by omega
      have h4h : 4 * h ≤ N := by omega
      have h2n_real : (N : ℝ) < 2 * (n : ℝ) := by exact_mod_cast h2n
      have h4h_real : 4 * (h : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4h
      have hquot_pos : 0 < (h : ℝ) / (n : ℝ) := div_pos hh_pos hn_pos
      have hquot_le : (h : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]
        linarith
      refine ⟨Real.log_pos (by linarith), ?_⟩
      have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (h : ℝ) / (n : ℝ))
      linarith
    obtain ⟨h1_pos, h1_le⟩ := hlog_bound n₁ hn1_lo
    obtain ⟨h2_pos, h2_le⟩ := hlog_bound n₂ hn2_lo
    have heq_diff : seqNAddLog (n₁ + h) - seqNAddLog n₁ + seqNAddLog n₂ - seqNAddLog (n₂ + h) =
        Real.log (1 + (h : ℝ) / (n₁ : ℝ)) - Real.log (1 + (h : ℝ) / (n₂ : ℝ)) := by
      have hgap1 := gapNAddLog_natCast_eq_sub hn1_pos_nat h
      have hgap2 := gapNAddLog_natCast_eq_sub hn2_pos_nat h
      rw [gapNAddLog_def] at hgap1 hgap2
      linarith
    rw [heq_diff, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hcard_T : T.card ≤ (approxEnergySet N 1).card := by
    rw [← Finset.card_image_of_injective T hψ_inj]
    exact Finset.card_le_card hsub
  have hH_card : N ≤ 8 * Hset.card := by
    dsimp only [Hset]
    rw [Nat.card_Icc]
    omega
  have hA_card : N ≤ 8 * Aset.card := by
    dsimp only [Aset]
    rw [Nat.card_Ioc]
    omega
  have hH_real : (N : ℝ) / 8 ≤ (Hset.card : ℝ) := by
    have : (N : ℝ) ≤ 8 * (Hset.card : ℝ) := by exact_mod_cast hH_card
    linarith
  have hA_real : (N : ℝ) / 8 ≤ (Aset.card : ℝ) := by
    have : (N : ℝ) ≤ 8 * (Aset.card : ℝ) := by exact_mod_cast hA_card
    linarith
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hprod : 1 / 512 * (N : ℝ) ^ 3 ≤ (T.card : ℝ) := by
    dsimp only [T]
    rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
    calc 1 / 512 * (N : ℝ) ^ 3
        = ((N : ℝ) / 8) * (((N : ℝ) / 8) * ((N : ℝ) / 8)) := by ring
      _ ≤ (Hset.card : ℝ) * ((Aset.card : ℝ) * (Aset.card : ℝ)) :=
          mul_le_mul hH_real
            (mul_le_mul hA_real hA_real (by positivity) (Nat.cast_nonneg _))
            (by positivity) (Nat.cast_nonneg _)
  exact hprod.trans (Nat.cast_le.mpr hcard_T)

end Papers.arxiv_2610_22836
