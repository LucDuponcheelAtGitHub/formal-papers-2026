module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophia Li, Shannon Starr, "About the
   Cramér Large Deviation Property for Bell Polynomials", arXiv:2609.06281,
   https://arxiv.org/abs/2609.06281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2609_06281.AnalyticProperties

/-!
# Analytic and Condensation Regimes, the Optimizer $\rho(\kappa)$, and Concavity of $\mathcal{G}$

This module formalizes the second half of Section 3 (`BellPolynomialDraft06.tex:233-238, 263-297`)
and the $\kappa \to 1^-$ boundary limits (`BellPolynomialDraft06.tex:613-621`) of Sophia Li and
Shannon Starr, *About the Cramér Large Deviation Property for Bell Polynomials*
(`arXiv:2609.06281v2`).

## Main declarations

- `Papers.arxiv_2609_06281.tendsto_genFun_div_self_nhdsWithin_zero`,
  `Papers.arxiv_2609_06281.tendsto_pmfMu_nhdsWithin_zero`,
  `Papers.arxiv_2609_06281.tendsto_meanM_nhdsWithin_zero`: small-$r$ asymptotic behavior
  $F(r) \sim Q_{1, 1} r$, $\lim_{r \to 0^+} \mu_n(r) = \delta_{n, 1}$, and
  $\lim_{r \to 0^+} \mathcal{M}(r) = 1$.
- `Papers.arxiv_2609_06281.meanMAtRadius`, `Papers.arxiv_2609_06281.InAnalyticRegime`,
  `Papers.arxiv_2609_06281.InCondensationRegime`: boundary limit $\mathcal{M}(R)$ and
  Definition 3.2 (`BellPolynomialDraft06.tex:263-278`).
- `Papers.arxiv_2609_06281.optRho`: the minimizing radius $\rho(\kappa) \in (0, R]$ and
  attainment $\mathcal{G}(\kappa) = \mathcal{L}(\rho(\kappa), \kappa)$ in both the analytic regime
  (`rateG_eq_rateL_optRho_of_inAnalyticRegime`) and the condensation regime
  (`rateG_eq_rateL_optRho_of_inCondensationRegime`), together with
  $\lim_{\kappa \to 1^-} \rho(\kappa) = 0$ (`tendsto_optRho_nhdsWithin_one`) and
  $\lim_{\kappa \to 1^-} \mathcal{G}(\kappa) = \ln(Q_{1, 1})$ (`tendsto_rateG_nhdsWithin_one`).
- `Papers.arxiv_2609_06281.concaveOn_rateG`,
  `Papers.arxiv_2609_06281.rateG_eq_affine_of_inCondensationRegime`: Remark 3.3
  (`BellPolynomialDraft06.tex:292-296`).
-/

public section

namespace Papers.arxiv_2609_06281

open Finset Filter Topology
open scoped ENNReal

/-! ### Small-$r$ limits as $r \to 0^+$ -/

/-- Upper and lower bounds $Q_{1, 1} r \le F(r) \le Q_{1, 1} r + \frac{F(r_1)}{r_1^2} r^2$ for
$0 \le r \le r_1 < R$. -/
theorem genFun_sub_Q_one_mul_le (w : ℕ → ℕ) {r r₁ : ℝ} (hr0 : 0 ≤ r) (hrr₁ : r ≤ r₁)
    (hr₁0 : 0 < r₁) (hr₁R : ENNReal.ofReal r₁ < convRadius w) :
    Q w 1 1 * r ≤ genFun w r ∧
      genFun w r - Q w 1 1 * r ≤ (genFun w r₁ / r₁ ^ 2) * r ^ 2 := by
  have hsum : Summable (fun n : ℕ ↦ Q w 1 (n + 1) * r ^ (n + 1)) :=
    (summableGenFun_iff w r).1
      (summableGenFun_of_lt_convRadius w hr0
        (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hrr₁) hr₁R))
  have hsum₁ : Summable (fun n : ℕ ↦ Q w 1 (n + 1) * r₁ ^ (n + 1)) :=
    (summableGenFun_iff w r₁).1 (summableGenFun_of_lt_convRadius w hr₁0.le hr₁R)
  have hlow : Q w 1 1 * r ≤ genFun w r := by
    have h0 := Q_one_mul_pow_le_genFun w hr0
      (summableGenFun_of_lt_convRadius w hr0
        (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hrr₁) hr₁R)) 0
    simpa using h0
  refine ⟨hlow, ?_⟩
  have hsplit := hsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.zero_add, pow_one] at hsplit
  have htail : genFun w r - Q w 1 1 * r = ∑' n : ℕ, Q w 1 (n + 2) * r ^ (n + 2) := by
    rw [← genFun_def] at hsplit
    linarith
  rw [htail]
  have hsplit₁ := hsum₁.sum_add_tsum_nat_add 1
  have hsum_shift : Summable (fun n : ℕ ↦ Q w 1 (n + 2) * r ^ (n + 2)) :=
    hsum.comp_injective (add_left_injective 1)
  have hsum₁_shift : Summable (fun n : ℕ ↦ Q w 1 (n + 2) * r₁ ^ (n + 2)) :=
    hsum₁.comp_injective (add_left_injective 1)
  have htail₁_le : (∑' n : ℕ, Q w 1 (n + 2) * r₁ ^ (n + 2)) ≤ genFun w r₁ := by
    have h1 : 0 ≤ ∑ i ∈ Finset.range 1, Q w 1 (i + 1) * r₁ ^ (i + 1) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Q_nonneg w 1 (i + 1)) (pow_nonneg hr₁0.le _)
    rw [← genFun_def] at hsplit₁
    linarith
  calc
    (∑' n : ℕ, Q w 1 (n + 2) * r ^ (n + 2))
        ≤ ∑' n : ℕ, ((r / r₁) ^ 2) * (Q w 1 (n + 2) * r₁ ^ (n + 2)) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_shift
        (hsum₁_shift.mul_left ((r / r₁) ^ 2))
      have hpow :
          r ^ (n + 2) ≤ (r / r₁) ^ 2 * r₁ ^ (n + 2) := by
        have hq0 : 0 ≤ r / r₁ := div_nonneg hr0 hr₁0.le
        have hq1 : r / r₁ ≤ 1 := (div_le_one hr₁0).2 hrr₁
        have h1 : r ^ (n + 2) = (r / r₁) ^ (n + 2) * r₁ ^ (n + 2) := by
          rw [← mul_pow, div_mul_cancel₀ r (ne_of_gt hr₁0)]
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr₁0.le (n + 2))
        rw [pow_add (r / r₁) n 2]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hq0 hq1)
      calc
        Q w 1 (n + 2) * r ^ (n + 2)
            ≤ Q w 1 (n + 2) * ((r / r₁) ^ 2 * r₁ ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left hpow (Q_nonneg w 1 (n + 2))
        _ = (r / r₁) ^ 2 * (Q w 1 (n + 2) * r₁ ^ (n + 2)) := by ring
    _ = (r / r₁) ^ 2 * ∑' n : ℕ, Q w 1 (n + 2) * r₁ ^ (n + 2) := tsum_mul_left
    _ ≤ (r / r₁) ^ 2 * genFun w r₁ :=
      mul_le_mul_of_nonneg_left htail₁_le (sq_nonneg _)
    _ = (genFun w r₁ / r₁ ^ 2) * r ^ 2 := by ring

/-- Small-$r$ asymptotic equivalence $F(r) \sim Q_{1, 1} r$ as $r \to 0^+$
(`BellPolynomialDraft06.tex:615`):
$$\lim_{r \to 0^+} \frac{F(r)}{r} = Q_{1, 1}.$$ -/
theorem tendsto_genFun_div_self_nhdsWithin_zero {w : ℕ → ℕ} (hR : 0 < convRadius w) :
    Tendsto (fun r : ℝ ↦ genFun w r / r) (𝓝[>] 0) (𝓝 (Q w 1 1)) := by
  obtain ⟨r₁, hr₁0, hr₁R⟩ := nonempty_Ioo_convRadius hR
  have hlow : ∀ᶠ r in 𝓝[>] (0 : ℝ), Q w 1 1 ≤ genFun w r / r := by
    refine eventually_nhdsWithin_iff.2 ((eventually_lt_nhds hr₁0).mono fun r hr_lt hr_pos ↦ ?_)
    rw [le_div_iff₀ hr_pos]
    exact (genFun_sub_Q_one_mul_le w hr_pos.le hr_lt.le hr₁0 hr₁R).1
  have hhigh :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), genFun w r / r ≤ Q w 1 1 + (genFun w r₁ / r₁ ^ 2) * r := by
    refine eventually_nhdsWithin_iff.2 ((eventually_lt_nhds hr₁0).mono fun r hr_lt hr_pos ↦ ?_)
    rw [div_le_iff₀ hr_pos]
    have h2 := (genFun_sub_Q_one_mul_le w hr_pos.le hr_lt.le hr₁0 hr₁R).2
    linarith [show (Q w 1 1 + genFun w r₁ / r₁ ^ 2 * r) * r =
      Q w 1 1 * r + (genFun w r₁ / r₁ ^ 2) * r ^ 2 by ring]
  have hlim_high :
      Tendsto (fun r : ℝ ↦ Q w 1 1 + (genFun w r₁ / r₁ ^ 2) * r) (𝓝[>] 0) (𝓝 (Q w 1 1)) := by
    have hcont : Continuous (fun r : ℝ ↦ Q w 1 1 + (genFun w r₁ / r₁ ^ 2) * r) := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_high hlow hhigh

/-- Limit of the probability mass function as $r \to 0^+$ (`BellPolynomialDraft06.tex:234-236`):
$$\lim_{r \to 0^+} \mu_n(r) = \delta_{n, 1}.$$ -/
theorem tendsto_pmfMu_nhdsWithin_zero {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r : ℝ ↦ pmfMu w r n) (𝓝[>] 0) (𝓝 (if n = 1 then 1 else 0)) := by
  have hQ11_ne : Q w 1 1 ≠ 0 := ne_of_gt (Q_pos hw le_rfl le_rfl)
  have hF_div := tendsto_genFun_div_self_nhdsWithin_zero hR
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnum :
      Tendsto (fun r : ℝ ↦ Q w 1 (m + 1) * r ^ m) (𝓝[>] 0)
        (𝓝 (if m = 0 then Q w 1 1 else 0)) := by
    rcases m with _ | m
    · simp
    · have hcont : Continuous (fun r : ℝ ↦ Q w 1 (m + 1 + 1) * r ^ (m + 1)) := by fun_prop
      simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hquot :
      Tendsto (fun r : ℝ ↦ (Q w 1 (m + 1) * r ^ m) / (genFun w r / r)) (𝓝[>] 0)
        (𝓝 ((if m = 0 then Q w 1 1 else 0) / Q w 1 1)) :=
    hnum.div hF_div hQ11_ne
  have hlim_eq' :
      (if m = 0 then Q w 1 1 else 0) / Q w 1 1 = if m + 1 = 1 then 1 else 0 := by
    rcases m with _ | m
    · simp [div_self hQ11_ne]
    · simp
  rw [hlim_eq'] at hquot
  refine hquot.congr' ?_
  refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun r (hr0 : 0 < r) ↦ ?_)
  dsimp only
  rw [pmfMu_succ, pow_succ]
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  field_simp [hr_ne]

/-- Small-$r$ limit of the mean function: $\lim_{r \to 0^+} \mathcal{M}(r) = 1$
(`BellPolynomialDraft06.tex:233-238`). -/
theorem tendsto_meanM_nhdsWithin_zero {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) :
    Tendsto (meanM w) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨r₁, hr₁0, hr₁R⟩ := nonempty_Ioo_convRadius hR
  have hQ11_pos : 0 < Q w 1 1 := Q_pos hw le_rfl le_rfl
  have hsumM₁ := summable_pow_mul_Q_one_mul_pow w 1 hr₁0.le hr₁R
  set M₁ : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 1 * (Q w 1 (n + 1) * r₁ ^ (n + 1))
  have hlow : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 ≤ meanM w r := by
    refine eventually_nhdsWithin_iff.2 ((eventually_lt_nhds hr₁0).mono fun r hr_lt hr_pos ↦ ?_)
    have hrR : ENNReal.ofReal r < convRadius w :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr_lt.le) hr₁R
    exact (one_lt_meanM hw hr_pos hrR).le
  have hhigh :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), meanM w r ≤ 1 + (M₁ / (Q w 1 1 * r₁ ^ 2)) * r := by
    refine eventually_nhdsWithin_iff.2 ((eventually_lt_nhds hr₁0).mono fun r hr_lt hr_pos ↦ ?_)
    have hrR : ENNReal.ofReal r < convRadius w :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr_lt.le) hr₁R
    have hF_ge : Q w 1 1 * r ≤ genFun w r :=
      (genFun_sub_Q_one_mul_le w hr_pos.le hr_lt.le hr₁0 hr₁R).1
    have hsum_mu := summable_pmfMu hw hr_pos hrR
    have hsum_M := summable_mul_pmfMu w hr_pos.le hrR
    have hdiff_eq :
        meanM w r - 1 = (∑' n : ℕ, (n : ℝ) * (Q w 1 (n + 1) * r ^ (n + 1))) / genFun w r := by
      rw [meanM_def, ← tsum_pmfMu hw hr_pos hrR, ← hsum_M.tsum_sub hsum_mu, ← tsum_div_const]
      refine tsum_congr fun n ↦ ?_
      rw [pmfMu_succ]
      push_cast
      ring
    have hnum_le :
        (∑' n : ℕ, (n : ℝ) * (Q w 1 (n + 1) * r ^ (n + 1))) ≤ (r / r₁) ^ 2 * M₁ := by
      have hsplit₁ := hsumM₁.sum_add_tsum_nat_add 1
      have hsum_n : Summable (fun n : ℕ ↦ (n : ℝ) * (Q w 1 (n + 1) * r ^ (n + 1))) := by
        refine Summable.of_nonneg_of_le
          (fun n ↦ mul_nonneg (Nat.cast_nonneg n)
            (mul_nonneg (Q_nonneg w 1 (n + 1)) (pow_nonneg hr_pos.le _)))
          (fun n ↦ ?_) (summable_pow_mul_Q_one_mul_pow w 1 hr_pos.le hrR)
        rw [pow_one]
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (Q_nonneg w 1 (n + 1)) (pow_nonneg hr_pos.le _))
        exact_mod_cast Nat.le_succ n
      have hshift_n := hsum_n.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_mul, zero_add] at hshift_n
      rw [← hshift_n]
      have htail₁_le :
          (∑' n : ℕ,
            ((n + 1 + 1 : ℕ) : ℝ) ^ 1 * (Q w 1 (n + 1 + 1) * r₁ ^ (n + 1 + 1))) ≤ M₁ := by
        have h0 : 0 ≤ ∑ i ∈ Finset.range 1,
            ((i + 1 : ℕ) : ℝ) ^ 1 * (Q w 1 (i + 1) * r₁ ^ (i + 1)) :=
          Finset.sum_nonneg fun i _ ↦
            mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 1)
              (mul_nonneg (Q_nonneg w 1 (i + 1)) (pow_nonneg hr₁0.le _))
        linarith
      calc
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (Q w 1 (n + 1 + 1) * r ^ (n + 1 + 1)))
            ≤ ∑' n : ℕ, (r / r₁) ^ 2 *
                (((n + 1 + 1 : ℕ) : ℝ) ^ 1 * (Q w 1 (n + 1 + 1) * r₁ ^ (n + 1 + 1))) := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_)
            (hsum_n.comp_injective (add_left_injective 1))
            ((hsumM₁.comp_injective (add_left_injective 1)).mul_left ((r / r₁) ^ 2))
          have hq0 : 0 ≤ r / r₁ := div_nonneg hr_pos.le hr₁0.le
          have hq1 : r / r₁ ≤ 1 := (div_le_one hr₁0).2 hr_lt.le
          have hpow :
              r ^ (n + 2) ≤ (r / r₁) ^ 2 * r₁ ^ (n + 2) := by
            have h1 : r ^ (n + 2) = (r / r₁) ^ (n + 2) * r₁ ^ (n + 2) := by
              rw [← mul_pow, div_mul_cancel₀ r (ne_of_gt hr₁0)]
            rw [h1]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr₁0.le (n + 2))
            rw [pow_add (r / r₁) n 2]
            exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hq0 hq1)
          have hn_le : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) ^ 1 := by
            rw [pow_one]
            exact_mod_cast Nat.le_succ (n + 1)
          calc
            ((n + 1 : ℕ) : ℝ) * (Q w 1 (n + 2) * r ^ (n + 2))
                ≤ ((n + 1 + 1 : ℕ) : ℝ) ^ 1 *
                    (Q w 1 (n + 2) * ((r / r₁) ^ 2 * r₁ ^ (n + 2))) :=
              mul_le_mul hn_le
                (mul_le_mul_of_nonneg_left hpow (Q_nonneg w 1 (n + 2)))
                (mul_nonneg (Q_nonneg w 1 (n + 2)) (pow_nonneg hr_pos.le _))
                (pow_nonneg (Nat.cast_nonneg _) 1)
            _ = (r / r₁) ^ 2 *
                  (((n + 1 + 1 : ℕ) : ℝ) ^ 1 * (Q w 1 (n + 2) * r₁ ^ (n + 2))) := by ring
        _ = (r / r₁) ^ 2 *
              ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ 1 * (Q w 1 (n + 1 + 1) * r₁ ^ (n + 1 + 1)) :=
          tsum_mul_left
        _ ≤ (r / r₁) ^ 2 * M₁ := mul_le_mul_of_nonneg_left htail₁_le (sq_nonneg _)
    have hM₁_nonneg : 0 ≤ M₁ :=
      tsum_nonneg fun n ↦
        mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 1)
          (mul_nonneg (Q_nonneg w 1 (n + 1)) (pow_nonneg hr₁0.le _))
    have hdiv :
        meanM w r - 1 ≤ (M₁ / (Q w 1 1 * r₁ ^ 2)) * r := by
      rw [hdiff_eq]
      calc
        (∑' n : ℕ, (n : ℝ) * (Q w 1 (n + 1) * r ^ (n + 1))) / genFun w r
            ≤ ((r / r₁) ^ 2 * M₁) / (Q w 1 1 * r) :=
          div_le_div₀ (mul_nonneg (sq_nonneg _) hM₁_nonneg) hnum_le
            (mul_pos hQ11_pos hr_pos) hF_ge
        _ = (M₁ / (Q w 1 1 * r₁ ^ 2)) * r := by
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁0
          have hQ_ne : Q w 1 1 ≠ 0 := ne_of_gt hQ11_pos
          field_simp [hr_ne, hr₁_ne, hQ_ne]
    linarith
  have hlim_high :
      Tendsto (fun r : ℝ ↦ 1 + (M₁ / (Q w 1 1 * r₁ ^ 2)) * r) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun r : ℝ ↦ 1 + (M₁ / (Q w 1 1 * r₁ ^ 2)) * r) := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_high hlow hhigh

/-! ### Boundary value $\mathcal{M}(R)$, Definition 3.2, and the optimizer $\rho(\kappa)$ -/

/-- The boundary value $\mathcal{M}(R) = \lim_{r \to R^-} \mathcal{M}(r) =
\sup_{r \in (0, R)} \mathcal{M}(r) \in [0, \infty]$ (`BellPolynomialDraft06.tex:263-270`). -/
noncomputable def meanMAtRadius (w : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ r : { r : ℝ // 0 < r ∧ ENNReal.ofReal r < convRadius w }, ENNReal.ofReal (meanM w r.1)

/-- Definitional unfolding of `meanMAtRadius`. -/
theorem meanMAtRadius_def (w : ℕ → ℕ) :
    meanMAtRadius w =
      ⨆ r : { r : ℝ // 0 < r ∧ ENNReal.ofReal r < convRadius w },
        ENNReal.ofReal (meanM w r.1) := by rfl

/-- For every $r \in (0, R)$, $\mathrm{ofReal}(\mathcal{M}(r)) \le \mathcal{M}(R)$. -/
theorem ofReal_meanM_le_meanMAtRadius (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    ENNReal.ofReal (meanM w r) ≤ meanMAtRadius w := by
  rw [meanMAtRadius_def]
  exact le_iSup (fun s : { s : ℝ // 0 < s ∧ ENNReal.ofReal s < convRadius w } ↦
    ENNReal.ofReal (meanM w s.1)) ⟨r, hr0, hrR⟩

/-- Strictly inside $(0, R)$, $\mathrm{ofReal}(\mathcal{M}(r)) < \mathcal{M}(R)$ because
$\mathcal{M}$ is strictly increasing on $(0, R)$. -/
theorem ofReal_meanM_lt_meanMAtRadius {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    ENNReal.ofReal (meanM w r) < meanMAtRadius w := by
  obtain ⟨r₁, hrr₁, hr₁R, _⟩ := exists_gt_lt_convRadius w hr0.le hrR
  have hr₁0 : 0 < r₁ := lt_trans hr0 hrr₁
  have hlt : meanM w r < meanM w r₁ :=
    strictMonoOn_meanM hw ⟨hr0, hrR⟩ ⟨hr₁0, hr₁R⟩ hrr₁
  have hlt_enn : ENNReal.ofReal (meanM w r) < ENNReal.ofReal (meanM w r₁) :=
    (ENNReal.ofReal_lt_ofReal_iff (meanM_pos hw hr₁0 hr₁R)).2 hlt
  exact lt_of_lt_of_le hlt_enn (ofReal_meanM_le_meanMAtRadius w hr₁0 hr₁R)

/-- If $R = \infty$, then $\mathcal{M}(R) = \infty$ by Lemma 3.1. -/
theorem meanMAtRadius_eq_top_of_convRadius_eq_top {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : convRadius w = ⊤) :
    meanMAtRadius w = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  have hc_top : c ≠ ⊤ := ne_of_lt hc
  have hlim := (tendsto_meanM_atTop_of_convRadius_eq_top hw hR).eventually_gt_atTop c.toReal
  rw [Filter.eventually_atTop] at hlim
  obtain ⟨R₀, hR₀⟩ := hlim
  set r : ℝ := max 1 R₀
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hrR : ENNReal.ofReal r < convRadius w := by rw [hR]; exact ENNReal.ofReal_lt_top
  have hlt : c.toReal < meanM w r := hR₀ r (le_max_right 1 R₀)
  have hlt' : c < ENNReal.ofReal (meanM w r) := by
    rw [← ENNReal.ofReal_toReal hc_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (meanM_pos hw hr0 hrR)).2 hlt
  exact lt_of_lt_of_le hlt' (ofReal_meanM_le_meanMAtRadius w hr0 hrR)

/-- If $\mathcal{M}(R) < \infty$, then $R < \infty$ by Lemma 3.1. -/
theorem convRadius_lt_top_of_meanMAtRadius_lt_top {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hM : meanMAtRadius w < ⊤) : convRadius w < ⊤ := by
  refine lt_top_iff_ne_top.2 fun hR_top ↦ ?_
  rw [meanMAtRadius_eq_top_of_convRadius_eq_top hw hR_top] at hM
  exact lt_irrefl ⊤ hM

/-- If $0 < R$ and $\mathcal{M}(R) < \infty$, then $F(r)$ is bounded on $(0, R)$ and the power
series $F(R) = \sum_{n = 1}^\infty Q_{1, n} R^n$ converges (`BellPolynomialDraft06.tex:289-290`). -/
theorem summableGenFun_toReal_convRadius_of_meanMAtRadius_lt_top {w : ℕ → ℕ}
    (hw : IsCombinatorialSeq w) (hR : 0 < convRadius w) (hM : meanMAtRadius w < ⊤) :
    SummableGenFun w (convRadius w).toReal := by
  have hR_lt_top : convRadius w < ⊤ := convRadius_lt_top_of_meanMAtRadius_lt_top hw hM
  set R₀ : ℝ := (convRadius w).toReal
  have hR₀_pos : 0 < R₀ := ENNReal.toReal_pos (ne_of_gt hR) (ne_of_lt hR_lt_top)
  have hR_eq : convRadius w = ENNReal.ofReal R₀ :=
    (ENNReal.ofReal_toReal (ne_of_lt hR_lt_top)).symm
  have hbdd : ∃ B : ℝ, ∀ r : ℝ, 0 < r → r < R₀ → genFun w r ≤ B := by
    by_contra! hunb
    have hF_top : Tendsto (genFun w) (𝓝[<] R₀) atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      obtain ⟨r₁, hr₁0, hr₁_lt, hB_lt⟩ := hunb B
      refine ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hr₁_lt)).and
        self_mem_nhdsWithin).mono fun r ⟨hr_gt, hr_lt⟩ ↦ ?_
      have hr0 : 0 < r := lt_trans hr₁0 hr_gt
      have hr₁R : ENNReal.ofReal r₁ < convRadius w := by
        rw [hR_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).2 hr₁_lt
      have hrR : ENNReal.ofReal r < convRadius w := by
        rw [hR_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).2 hr_lt
      exact le_trans hB_lt.le (strictMonoOn_genFun hw ⟨hr₁0.le, hr₁R⟩ ⟨hr0.le, hrR⟩ hr_gt).le
    have hM_top := tendsto_meanM_atTop_of_tendsto_genFun_atTop hw hR₀_pos hR_eq hF_top
    have hM_ne_top : meanMAtRadius w ≠ ⊤ := ne_of_lt hM
    set C : ℝ := (meanMAtRadius w).toReal + 1
    have hlim := hM_top.eventually_gt_atTop C
    have hpos : ∀ᶠ r in 𝓝[<] R₀, 0 < r :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hR₀_pos)
    have hlt_ev : ∀ᶠ r in 𝓝[<] R₀, r < R₀ := self_mem_nhdsWithin
    obtain ⟨r, hr_lt, hr0, hMr⟩ := (hlt_ev.and (hpos.and hlim)).exists
    have hrR : ENNReal.ofReal r < convRadius w := by
      rw [hR_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).2 hr_lt
    have hle : ENNReal.ofReal (meanM w r) ≤ meanMAtRadius w :=
      ofReal_meanM_le_meanMAtRadius w hr0 hrR
    have hle_real : meanM w r ≤ (meanMAtRadius w).toReal := by
      have := ENNReal.toReal_mono hM_ne_top hle
      rwa [ENNReal.toReal_ofReal (meanM_pos hw hr0 hrR).le] at this
    linarith
  obtain ⟨B, hB⟩ := hbdd
  rw [summableGenFun_iff]
  refine summable_of_sum_range_le (c := B)
    (fun n ↦ mul_nonneg (Q_nonneg w 1 (n + 1)) (pow_nonneg hR₀_pos.le (n + 1))) fun N ↦ ?_
  have hcont :
      Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, Q w 1 (n + 1) * r ^ (n + 1))
        (𝓝[<] R₀) (𝓝 (∑ n ∈ Finset.range N, Q w 1 (n + 1) * R₀ ^ (n + 1))) := by
    have hc : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range N, Q w 1 (n + 1) * r ^ (n + 1)) := by
      fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hcont ?_
  refine ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hR₀_pos)).and
    self_mem_nhdsWithin).mono fun r ⟨hr0, hr_lt⟩ ↦ ?_
  have hrR : ENNReal.ofReal r < convRadius w := by
    rw [hR_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).2 hr_lt
  have hsum_r : Summable (fun n : ℕ ↦ Q w 1 (n + 1) * r ^ (n + 1)) :=
    (summableGenFun_iff w r).1 (summableGenFun_of_lt_convRadius w hr0.le hrR)
  have hpart_le : (∑ n ∈ Finset.range N, Q w 1 (n + 1) * r ^ (n + 1)) ≤ genFun w r := by
    rw [genFun_def]
    exact hsum_r.sum_le_tsum (Finset.range N)
      fun n _ ↦ mul_nonneg (Q_nonneg w 1 (n + 1)) (pow_nonneg hr0.le (n + 1))
  exact le_trans hpart_le (hB r hr0 hr_lt)

/-- Left-continuity of $F$ at $R$ when $\mathcal{M}(R) < \infty$ (monotone convergence for the
nonnegative power series $F(r) = \sum_{n = 1}^\infty Q_{1, n} r^n$). -/
theorem tendsto_genFun_nhdsWithin_convRadius_of_meanMAtRadius_lt_top {w : ℕ → ℕ}
    (hw : IsCombinatorialSeq w) (hR : 0 < convRadius w) (hM : meanMAtRadius w < ⊤) :
    Tendsto (genFun w) (𝓝[<] (convRadius w).toReal) (𝓝 (genFun w (convRadius w).toReal)) := by
  have hR_lt_top : convRadius w < ⊤ := convRadius_lt_top_of_meanMAtRadius_lt_top hw hM
  set R₀ : ℝ := (convRadius w).toReal
  have hR₀_pos : 0 < R₀ := ENNReal.toReal_pos (ne_of_gt hR) (ne_of_lt hR_lt_top)
  have hR_eq : convRadius w = ENNReal.ofReal R₀ :=
    (ENNReal.ofReal_toReal (ne_of_lt hR_lt_top)).symm
  have hsumR : Summable (fun n : ℕ ↦ Q w 1 (n + 1) * R₀ ^ (n + 1)) :=
    (summableGenFun_iff w R₀).1 (summableGenFun_toReal_convRadius_of_meanMAtRadius_lt_top hw hR hM)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhasSum : HasSum (fun n : ℕ ↦ Q w 1 (n + 1) * R₀ ^ (n + 1)) (genFun w R₀) := by
    rw [genFun_def]
    exact hsumR.hasSum
  have hlimN := (hhasSum.tendsto_sum_nat).eventually (eventually_gt_nhds (by linarith :
    genFun w R₀ - ε / 2 < genFun w R₀))
  obtain ⟨N, hN⟩ := hlimN.exists
  have hcontN :
      Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, Q w 1 (n + 1) * r ^ (n + 1))
        (𝓝[<] R₀) (𝓝 (∑ n ∈ Finset.range N, Q w 1 (n + 1) * R₀ ^ (n + 1))) := by
    have hc : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range N, Q w 1 (n + 1) * r ^ (n + 1)) := by
      fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgt_eps := hcontN.eventually (eventually_gt_nhds (by linarith :
    genFun w R₀ - ε < ∑ n ∈ Finset.range N, Q w 1 (n + 1) * R₀ ^ (n + 1)))
  refine (((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hR₀_pos)).and
    self_mem_nhdsWithin).and hgt_eps).mono fun r ⟨⟨hr0, hr_lt⟩, hpart_gt⟩ ↦ ?_
  have hrR : ENNReal.ofReal r < convRadius w := by
    rw [hR_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).2 hr_lt
  have hsum_r : Summable (fun n : ℕ ↦ Q w 1 (n + 1) * r ^ (n + 1)) :=
    (summableGenFun_iff w r).1 (summableGenFun_of_lt_convRadius w hr0.le hrR)
  have hpart_le_r : (∑ n ∈ Finset.range N, Q w 1 (n + 1) * r ^ (n + 1)) ≤ genFun w r := by
    rw [genFun_def]
    exact hsum_r.sum_le_tsum (Finset.range N)
      fun n _ ↦ mul_nonneg (Q_nonneg w 1 (n + 1)) (pow_nonneg hr0.le (n + 1))
  have hFr_le_FR : genFun w r ≤ genFun w R₀ := by
    rw [genFun_def, genFun_def]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_r hsumR
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr0.le hr_lt.le (n + 1)) (Q_nonneg w 1 (n + 1))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Definition 3.2 (`BellPolynomialDraft06.tex:271-278`)**:
A density $\kappa \in (0, 1)$ lies in the *analytic regime* if $1 / \kappa < \mathcal{M}(R)$. -/
def InAnalyticRegime (w : ℕ → ℕ) (κ : ℝ) : Prop :=
  κ ∈ Set.Ioo (0 : ℝ) 1 ∧ ENNReal.ofReal (1 / κ) < meanMAtRadius w

/-- Unfolding lemma for `InAnalyticRegime`. -/
@[simp, grind =]
theorem inAnalyticRegime_iff (w : ℕ → ℕ) (κ : ℝ) :
    InAnalyticRegime w κ ↔
      κ ∈ Set.Ioo (0 : ℝ) 1 ∧ ENNReal.ofReal (1 / κ) < meanMAtRadius w := by rfl

/-- **Definition 3.2 (`BellPolynomialDraft06.tex:276-278`)**:
A density $\kappa \in (0, 1)$ lies in the *condensation regime* if it lies in the complement of
the analytic regime within $(0, 1)$, i.e., $\mathcal{M}(R) \le 1 / \kappa$. -/
def InCondensationRegime (w : ℕ → ℕ) (κ : ℝ) : Prop :=
  κ ∈ Set.Ioo (0 : ℝ) 1 ∧ meanMAtRadius w ≤ ENNReal.ofReal (1 / κ)

/-- Unfolding lemma for `InCondensationRegime`. -/
@[simp, grind =]
theorem inCondensationRegime_iff (w : ℕ → ℕ) (κ : ℝ) :
    InCondensationRegime w κ ↔
      κ ∈ Set.Ioo (0 : ℝ) 1 ∧ meanMAtRadius w ≤ ENNReal.ofReal (1 / κ) := by rfl

/-- For $\kappa \in (0, 1)$, the condensation regime is the exact complement of the analytic
regime (`BellPolynomialDraft06.tex:276-277`). -/
theorem inCondensationRegime_iff_not_inAnalyticRegime (w : ℕ → ℕ) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    InCondensationRegime w κ ↔ ¬ InAnalyticRegime w κ := by
  simp [InCondensationRegime, InAnalyticRegime, hκ]

/-- If the condensation regime is nonempty, then $R < \infty$ and $\mathcal{M}(R) < \infty$
(`BellPolynomialDraft06.tex:289-290`). -/
theorem convRadius_lt_top_of_inCondensationRegime {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    {κ : ℝ} (hcond : InCondensationRegime w κ) :
    convRadius w < ⊤ ∧ meanMAtRadius w < ⊤ := by
  have hM_lt : meanMAtRadius w < ⊤ :=
    lt_of_le_of_lt hcond.2 ENNReal.ofReal_lt_top
  exact ⟨convRadius_lt_top_of_meanMAtRadius_lt_top hw hM_lt, hM_lt⟩

/-- Existence of an interior solution $r \in (0, R)$ to $\mathcal{M}(r) = 1 / \kappa$ when
$\kappa \in (0, 1)$ is in the analytic regime (`BellPolynomialDraft06.tex:228-231, 280-284`). -/
theorem exists_meanM_eq_inv_of_inAnalyticRegime {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {κ : ℝ} (hκ : InAnalyticRegime w κ) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < convRadius w ∧ meanM w r = 1 / κ := by
  obtain ⟨⟨hκ0, hκ1⟩, hlt_M⟩ := hκ
  have h1_lt : 1 < 1 / κ := (one_lt_div hκ0).2 hκ1
  rw [meanMAtRadius_def, lt_iSup_iff] at hlt_M
  obtain ⟨⟨r₂, hr₂0, hr₂R⟩, hr₂_gt⟩ := hlt_M
  have hr₂_M : 1 / κ < meanM w r₂ :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by linarith) (one_lt_meanM hw hr₂0 hr₂R))).1 hr₂_gt
  have hlim0 := (tendsto_meanM_nhdsWithin_zero hw hR).eventually (eventually_lt_nhds h1_lt)
  have hlt_r₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < r₂ :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr₂0)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r₁, hr₁0, hr₁_M, hr₁_lt_r₂⟩ := (hpos.and (hlim0.and hlt_r₂)).exists
  have hcont : ContinuousOn (meanM w) (Set.Icc r₁ r₂) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hr₁0 hx.1
    have hxR : ENNReal.ofReal x < convRadius w :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hx.2) hr₂R
    exact (hasDerivAt_meanM hw hx0 hxR).continuousAt.continuousWithinAt
  have hivt := intermediate_value_Icc hr₁_lt_r₂.le hcont
  obtain ⟨r, ⟨hr₁r, hrr₂⟩, hr_eq⟩ := hivt ⟨hr₁_M.le, hr₂_M.le⟩
  refine ⟨r, lt_of_lt_of_le hr₁0 hr₁r, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hrr₂) hr₂R, hr_eq⟩

/-- The optimal tilting radius $\rho(\kappa) \in [0, R]$ (`BellPolynomialDraft06.tex:228-238,
280-288`):
- in the analytic regime, the unique $\rho(\kappa) \in (0, R)$ satisfying
  $\mathcal{M}(\rho(\kappa)) = 1 / \kappa$;
- at $\kappa \ge 1$, $\rho(\kappa) = 0$;
- in the condensation regime, $\rho(\kappa) = R$. -/
noncomputable def optRho (w : ℕ → ℕ) (κ : ℝ) : ℝ := by
  classical
  exact
    if h : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < convRadius w ∧ meanM w r = 1 / κ then
      Classical.choose h
    else if 1 ≤ κ then 0
    else (convRadius w).toReal

/-- Evaluation $\rho(1) = 0$ (`BellPolynomialDraft06.tex:237`). -/
theorem optRho_one {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) : optRho w 1 = 0 := by
  have hno : ¬ ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < convRadius w ∧ meanM w r = 1 / (1 : ℝ) := by
    rintro ⟨r, hr0, hrR, hM⟩
    have := one_lt_meanM hw hr0 hrR
    linarith
  have h1 : (1 : ℝ) ≤ 1 := le_rfl
  unfold optRho
  split_ifs
  rfl

/-- Specification of $\rho(\kappa)$ in the analytic regime: $\rho(\kappa) \in (0, R)$ and
$\mathcal{M}(\rho(\kappa)) = 1 / \kappa$ (`BellPolynomialDraft06.tex:228-231, 280-281`). -/
theorem optRho_spec_of_inAnalyticRegime {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {κ : ℝ} (hκ : InAnalyticRegime w κ) :
    0 < optRho w κ ∧ ENNReal.ofReal (optRho w κ) < convRadius w ∧
      meanM w (optRho w κ) = 1 / κ := by
  have hex := exists_meanM_eq_inv_of_inAnalyticRegime hw hR hκ
  have hdef : optRho w κ = Classical.choose hex := by
    unfold optRho
    split_ifs
    rfl
  rw [hdef]
  exact Classical.choose_spec hex

/-- If $r \in (0, R)$ satisfies $\mathcal{M}(r) = 1 / \kappa$, then $\rho(\kappa) = r$. -/
theorem optRho_eq_of_meanM_eq {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {κ r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) (hM : meanM w r = 1 / κ) :
    optRho w κ = r := by
  have hex : ∃ s : ℝ, 0 < s ∧ ENNReal.ofReal s < convRadius w ∧ meanM w s = 1 / κ :=
    ⟨r, hr0, hrR, hM⟩
  have hdef : optRho w κ = Classical.choose hex := by
    unfold optRho
    split_ifs
    rfl
  obtain ⟨hs0, hsR, hsM⟩ := Classical.choose_spec hex
  rw [hdef]
  exact (strictMonoOn_meanM hw).injOn ⟨hs0, hsR⟩ ⟨hr0, hrR⟩ (hsM.trans hM.symm)

/-- In the condensation regime, $\rho(\kappa) = R$ (`BellPolynomialDraft06.tex:285`). -/
theorem optRho_eq_toReal_convRadius_of_inCondensationRegime {w : ℕ → ℕ}
    (hw : IsCombinatorialSeq w) {κ : ℝ} (hcond : InCondensationRegime w κ) :
    optRho w κ = (convRadius w).toReal := by
  have hno : ¬ ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < convRadius w ∧ meanM w r = 1 / κ := by
    rintro ⟨r, hr0, hrR, hM⟩
    have hlt := ofReal_meanM_lt_meanMAtRadius hw hr0 hrR
    rw [hM] at hlt
    exact not_le_of_gt hlt hcond.2
  have hnot1 : ¬ (1 ≤ κ) := not_le_of_gt hcond.1.2
  unfold optRho
  split_ifs
  rfl

/-- For every $\kappa \in (0, 1]$, $\mathcal{L}(\cdot, \kappa)$ is bounded below on $(0, R)$. -/
theorem bddBelow_rateL_image {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (hR : 0 < convRadius w)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    BddBelow ((fun r ↦ rateL w r κ) '' { r : ℝ | 0 < r ∧ ENNReal.ofReal r < convRadius w }) := by
  obtain ⟨r₀, hr₀0, hr₀R⟩ := nonempty_Ioo_convRadius hR
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / κ)
  have hm1 : 1 ≤ m := by
    have hpos : 0 < 1 / κ := one_div_pos.2 hκ0
    have : (0 : ℝ) < (m : ℝ) := lt_trans hpos hm_gt
    exact_mod_cast this
  have hκm : 1 ≤ κ * (m : ℝ) := by
    have := (div_lt_iff₀ hκ0).1 hm_gt
    linarith
  have hQ11_pos : 0 < Q w 1 1 := Q_pos hw le_rfl le_rfl
  have hQ1m_pos : 0 < Q w 1 m := Q_pos hw le_rfl hm1
  refine ⟨min (κ * Real.log (Q w 1 1) + (κ - 1) * Real.log r₀)
    (κ * Real.log (Q w 1 m) + (κ * (m : ℝ) - 1) * Real.log r₀), ?_⟩
  rintro _ ⟨r, ⟨hr0, hrR⟩, rfl⟩
  have hsum : SummableGenFun w r := summableGenFun_of_lt_convRadius w hr0.le hrR
  rcases le_total r r₀ with hrr₀ | hr₀r
  · have hF_ge : Q w 1 1 * r ≤ genFun w r := by
      have h0 := Q_one_mul_pow_le_genFun w hr0.le hsum 0
      simpa using h0
    have hlogF : Real.log (Q w 1 1) + Real.log r ≤ Real.log (genFun w r) := by
      rw [← Real.log_mul (ne_of_gt hQ11_pos) (ne_of_gt hr0)]
      exact Real.log_le_log (mul_pos hQ11_pos hr0) hF_ge
    have hL_ge : κ * Real.log (Q w 1 1) + (κ - 1) * Real.log r ≤ rateL w r κ := by
      rw [rateL_apply]
      have := mul_le_mul_of_nonneg_left hlogF hκ0.le
      linarith
    have hlog_le : Real.log r ≤ Real.log r₀ := Real.log_le_log hr0 hrr₀
    have h1 :
        κ * Real.log (Q w 1 1) + (κ - 1) * Real.log r₀ ≤
          κ * Real.log (Q w 1 1) + (κ - 1) * Real.log r := by
      have := mul_le_mul_of_nonpos_left hlog_le (by linarith : κ - 1 ≤ 0)
      linarith
    exact le_trans (min_le_left _ _) (le_trans h1 hL_ge)
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have hFm_ge : Q w 1 (m' + 1) * r ^ (m' + 1) ≤ genFun w r :=
      Q_one_mul_pow_le_genFun w hr0.le hsum m'
    have hlogFm :
        Real.log (Q w 1 (m' + 1)) + ((m' + 1 : ℕ) : ℝ) * Real.log r ≤
          Real.log (genFun w r) := by
      rw [← Real.log_pow, ← Real.log_mul (ne_of_gt hQ1m_pos) (ne_of_gt (pow_pos hr0 _))]
      exact Real.log_le_log (mul_pos hQ1m_pos (pow_pos hr0 _)) hFm_ge
    have hL_ge :
        κ * Real.log (Q w 1 (m' + 1)) + (κ * ((m' + 1 : ℕ) : ℝ) - 1) * Real.log r ≤
          rateL w r κ := by
      rw [rateL_apply]
      have := mul_le_mul_of_nonneg_left hlogFm hκ0.le
      linarith
    have hlog_ge : Real.log r₀ ≤ Real.log r := Real.log_le_log hr₀0 hr₀r
    have h1 :
        κ * Real.log (Q w 1 (m' + 1)) + (κ * ((m' + 1 : ℕ) : ℝ) - 1) * Real.log r₀ ≤
          κ * Real.log (Q w 1 (m' + 1)) + (κ * ((m' + 1 : ℕ) : ℝ) - 1) * Real.log r := by
      have := mul_le_mul_of_nonneg_left hlog_ge (by linarith : 0 ≤ κ * ((m' + 1 : ℕ) : ℝ) - 1)
      linarith
    exact le_trans (min_le_right _ _) (le_trans h1 hL_ge)

/-- Attainment of the Cramér rate function in the analytic regime
(`BellPolynomialDraft06.tex:283`):
$$\mathcal{G}(\kappa) = \mathcal{L}(\rho(\kappa), \kappa).$$ -/
theorem rateG_eq_rateL_optRho_of_inAnalyticRegime {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {κ : ℝ} (hκ : InAnalyticRegime w κ) :
    rateG w κ = rateL w (optRho w κ) κ := by
  obtain ⟨hρ0, hρR, hM⟩ := optRho_spec_of_inAnalyticRegime hw hR hκ
  apply le_antisymm
  · exact rateG_le_rateL w κ hρ0 hρR (bddBelow_rateL_image hw hR hκ.1.1 hκ.1.2.le)
  · rw [rateG_def]
    refine le_csInf
      ((nonempty_Ioo_convRadius hR).image (fun r ↦ rateL w r κ)) ?_
    rintro _ ⟨r, ⟨hr0, hrR⟩, rfl⟩
    exact (rateL_unique_min_of_meanM_eq hw hκ.1.1 hr0 hrR hρ0 hρR hM).1

/-- Attainment of the Cramér rate function in the condensation regime
(`BellPolynomialDraft06.tex:285-290`):
$$\mathcal{G}(\kappa) = \mathcal{L}(\rho(\kappa), \kappa) = \mathcal{L}(R, \kappa).$$ -/
theorem rateG_eq_rateL_optRho_of_inCondensationRegime {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {κ : ℝ} (hcond : InCondensationRegime w κ) :
    rateG w κ = rateL w (optRho w κ) κ := by
  obtain ⟨hR_lt_top, hM_lt_top⟩ := convRadius_lt_top_of_inCondensationRegime hw hcond
  have hcontF :
      Tendsto (genFun w) (𝓝[<] (convRadius w).toReal) (𝓝 (genFun w (convRadius w).toReal)) :=
    tendsto_genFun_nhdsWithin_convRadius_of_meanMAtRadius_lt_top hw hR hM_lt_top
  set R₀ : ℝ := (convRadius w).toReal
  have hR₀_pos : 0 < R₀ := ENNReal.toReal_pos (ne_of_gt hR) (ne_of_lt hR_lt_top)
  have hR_eq : convRadius w = ENNReal.ofReal R₀ :=
    (ENNReal.ofReal_toReal (ne_of_lt hR_lt_top)).symm
  rw [optRho_eq_toReal_convRadius_of_inCondensationRegime hw hcond]
  have hFR_pos : 0 < genFun w R₀ := by
    obtain ⟨r₁, hr₁0, hr₁R⟩ := nonempty_Ioo_convRadius hR
    have hr₁_lt : r₁ < R₀ := by
      rw [hR_eq] at hr₁R
      exact (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).1 hr₁R
    have hFr₁_pos : 0 < genFun w r₁ := genFun_pos hw hr₁0 hr₁R
    have hge : ∀ᶠ r in 𝓝[<] R₀, genFun w r₁ ≤ genFun w r := by
      refine ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hr₁_lt)).and
        self_mem_nhdsWithin).mono fun r ⟨hr_gt, hr_lt⟩ ↦ ?_
      have hr0 : 0 < r := lt_trans hr₁0 hr_gt
      have hrR : ENNReal.ofReal r < convRadius w := by
        rw [hR_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).2 hr_lt
      exact (strictMonoOn_genFun hw ⟨hr₁0.le, hr₁R⟩ ⟨hr0.le, hrR⟩ hr_gt).le
    exact lt_of_lt_of_le hFr₁_pos (ge_of_tendsto hcontF hge)
  have hlimL : Tendsto (fun r ↦ rateL w r κ) (𝓝[<] R₀) (𝓝 (rateL w R₀ κ)) := by
    have hlogF : Tendsto (fun r ↦ Real.log (genFun w r)) (𝓝[<] R₀) (𝓝 (Real.log (genFun w R₀))) :=
      (Real.continuousAt_log (ne_of_gt hFR_pos)).tendsto.comp hcontF
    have hlogr : Tendsto Real.log (𝓝[<] R₀) (𝓝 (Real.log R₀)) :=
      (Real.continuousAt_log (ne_of_gt hR₀_pos)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [rateL_apply] using (hlogF.const_mul κ).sub hlogr
  have hanti :
      StrictAntiOn (fun r ↦ rateL w r κ) { r : ℝ | 0 < r ∧ ENNReal.ofReal r < convRadius w } := by
    rintro r₁ ⟨hr₁0, hr₁R⟩ r₂ ⟨hr₂0, hr₂R⟩ hlt
    have hstrict : StrictAntiOn (fun s ↦ rateL w s κ) (Set.Icc r₁ r₂) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc r₁ r₂) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hs0 : 0 < s := lt_of_lt_of_le hr₁0 hs.1
        have hsR : ENNReal.ofReal s < convRadius w :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hr₂R
        exact (hasDerivAt_rateL hw κ hs0 hsR).continuousAt.continuousWithinAt
      · rw [interior_Icc] at hs
        have hs0 : 0 < s := lt_trans hr₁0 hs.1
        have hsR : ENNReal.ofReal s < convRadius w :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2.le) hr₂R
        rw [deriv_rateL_eq hw κ hs0 hsR]
        have hMs_lt : ENNReal.ofReal (meanM w s) < ENNReal.ofReal (1 / κ) :=
          lt_of_lt_of_le (ofReal_meanM_lt_meanMAtRadius hw hs0 hsR) hcond.2
        have hMs : meanM w s < 1 / κ :=
          (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hcond.1.1)).1 hMs_lt
        have hneg : κ * meanM w s - 1 < 0 := by
          have := (lt_div_iff₀' hcond.1.1).1 hMs
          linarith
        exact mul_neg_of_pos_of_neg (one_div_pos.2 hs0) hneg
    exact hstrict ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds hlimL ?_
    refine eventually_nhdsWithin_iff.2
      ((eventually_gt_nhds hR₀_pos).mono fun r hr0 hr_lt ↦ ?_)
    have hrR : ENNReal.ofReal r < convRadius w := by
      rw [hR_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).2 hr_lt
    exact rateG_le_rateL w κ hr0 hrR (bddBelow_rateL_image hw hR hcond.1.1 hcond.1.2.le)
  · rw [rateG_def]
    refine le_csInf ((nonempty_Ioo_convRadius hR).image (fun r ↦ rateL w r κ)) ?_
    rintro _ ⟨r, ⟨hr0, hrR⟩, rfl⟩
    have hr_lt : r < R₀ := by
      rw [hR_eq] at hrR
      exact (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).1 hrR
    refine le_of_tendsto_of_tendsto hlimL tendsto_const_nhds ?_
    refine ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hr_lt)).and
      self_mem_nhdsWithin).mono fun s ⟨hs_gt, hs_lt⟩ ↦ ?_
    have hs0 : 0 < s := lt_trans hr0 hs_gt
    have hsR : ENNReal.ofReal s < convRadius w := by
      rw [hR_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).2 hs_lt
    exact (hanti ⟨hr0, hrR⟩ ⟨hs0, hsR⟩ hs_gt).le

/-- Unconditional attainment of the Cramér rate function for every $\kappa \in (0, 1)$
(`BellPolynomialDraft06.tex:280-290`):
$$\mathcal{G}(\kappa) = \mathcal{L}(\rho(\kappa), \kappa).$$ -/
theorem rateG_eq_rateL_optRho {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (hR : 0 < convRadius w)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    rateG w κ = rateL w (optRho w κ) κ := by
  by_cases hana : InAnalyticRegime w κ
  · exact rateG_eq_rateL_optRho_of_inAnalyticRegime hw hR hana
  · exact rateG_eq_rateL_optRho_of_inCondensationRegime hw hR
      ((inCondensationRegime_iff_not_inAnalyticRegime w ⟨hκ0, hκ1⟩).2 hana)

/-- Affine form of $\mathcal{G}(\kappa)$ in the condensation regime
(`BellPolynomialDraft06.tex:295`, Remark 3.3):
$$\mathcal{G}(\kappa) = \kappa \ln(F(R)) - \ln(R).$$ -/
theorem rateG_eq_affine_of_inCondensationRegime {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) {κ : ℝ} (hcond : InCondensationRegime w κ) :
    rateG w κ =
      κ * Real.log (genFun w (convRadius w).toReal) - Real.log (convRadius w).toReal := by
  rw [rateG_eq_rateL_optRho_of_inCondensationRegime hw hR hcond,
    optRho_eq_toReal_convRadius_of_inCondensationRegime hw hcond, rateL_apply]

/-! ### Boundary limits $\lim_{\kappa \to 1^-} \rho(\kappa) = 0$ and
$\lim_{\kappa \to 1^-} \mathcal{G}(\kappa) = \ln(Q_{1, 1})$ -/

/-- Boundary limit $\lim_{\kappa \to 1^-} \rho(\kappa) = 0$ (`BellPolynomialDraft06.tex:237`). -/
theorem tendsto_optRho_nhdsWithin_one {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) :
    Tendsto (optRho w) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀, hr₀0, hr₀R⟩ := nonempty_Ioo_convRadius hR
  set r₁ : ℝ := min r₀ (ε / 2)
  have hr₁0 : 0 < r₁ := lt_min hr₀0 (half_pos hε)
  have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left r₀ (ε / 2)
  have hr₁_lt_ε : r₁ < ε := lt_of_le_of_lt (min_le_right r₀ (ε / 2)) (half_lt_self hε)
  have hr₁R : ENNReal.ofReal r₁ < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr₁_le_r₀) hr₀R
  have hMr₁ : 1 < meanM w r₁ := one_lt_meanM hw hr₁0 hr₁R
  have hκ_low : 1 / meanM w r₁ < 1 := (div_lt_one (lt_trans zero_lt_one hMr₁)).2 hMr₁
  refine ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hκ_low)).and
    self_mem_nhdsWithin).mono fun κ ⟨hκ_gt, hκ_lt⟩ ↦ ?_
  have hκ0 : 0 < κ := lt_trans (one_div_pos.2 (lt_trans zero_lt_one hMr₁)) hκ_gt
  have hinv_lt : 1 / κ < meanM w r₁ := (div_lt_iff₀ hκ0).2 ((div_lt_iff₀'
    (lt_trans zero_lt_one hMr₁)).1 hκ_gt)
  have hana : InAnalyticRegime w κ := by
    refine ⟨⟨hκ0, hκ_lt⟩, ?_⟩
    exact lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hMr₁)).2 hinv_lt)
      (ofReal_meanM_le_meanMAtRadius w hr₁0 hr₁R)
  obtain ⟨hρ0, hρR, hMρ⟩ := optRho_spec_of_inAnalyticRegime hw hR hana
  have hρ_lt_r₁ : optRho w κ < r₁ := by
    by_contra! hge
    have hle : meanM w r₁ ≤ meanM w (optRho w κ) :=
      (strictMonoOn_meanM hw).monotoneOn ⟨hr₁0, hr₁R⟩ ⟨hρ0, hρR⟩ hge
    rw [hMρ] at hle
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hρ0]
  exact lt_trans hρ_lt_r₁ hr₁_lt_ε

private lemma tendsto_mul_log_nhdsWithin_zero :
    Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have hlow : ∀ᶠ x in 𝓝[>] (0 : ℝ), -2 * Real.sqrt x ≤ x * Real.log x := by
    refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun x (hx : 0 < x) ↦ ?_)
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have hlog_inv : Real.log ((Real.sqrt x)⁻¹) ≤ (Real.sqrt x)⁻¹ :=
      le_trans (Real.log_le_sub_one_of_pos (inv_pos.2 hsq_pos)) (by linarith)
    have hlog_x : Real.log x = -2 * Real.log ((Real.sqrt x)⁻¹) := by
      have h1 : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx.le).symm
      rw [h1, Real.log_pow, Real.log_inv]
      norm_num
    have hmul := mul_le_mul_of_nonneg_left hlog_inv (by linarith : (0 : ℝ) ≤ 2 * x)
    have hsqrt_div : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
      nth_rw 1 [← Real.mul_self_sqrt hx.le]
      rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hsq_pos), mul_one]
    calc
      -2 * Real.sqrt x = -(2 * (x * (Real.sqrt x)⁻¹)) := by rw [hsqrt_div]; ring
      _ = -(2 * x * (Real.sqrt x)⁻¹) := by ring
      _ ≤ -(2 * x * Real.log ((Real.sqrt x)⁻¹)) := neg_le_neg hmul
      _ = x * Real.log x := by rw [hlog_x]; ring
  have hhigh : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * Real.log x ≤ 0 := by
    refine eventually_nhdsWithin_iff.2 ((eventually_lt_nhds zero_lt_one).mono fun x hx1 hx0 ↦ ?_)
    exact mul_nonpos_of_nonneg_of_nonpos hx0.le (Real.log_nonpos hx0.le hx1.le)
  have hlim_low : Tendsto (fun x : ℝ ↦ -2 * Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ -2 * Real.sqrt x) := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hhigh

/-- Boundary limit $\lim_{\kappa \to 1^-} \mathcal{G}(\kappa) = \ln(Q_{1, 1})$
(`BellPolynomialDraft06.tex:619-620`). -/
theorem tendsto_rateG_nhdsWithin_one {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : 0 < convRadius w) :
    Tendsto (rateG w) (𝓝[<] 1) (𝓝 (Real.log (Q w 1 1))) := by
  have hQ11_pos : 0 < Q w 1 1 := Q_pos hw le_rfl le_rfl
  obtain ⟨r₀, hr₀0, hr₀R⟩ := nonempty_Ioo_convRadius hR
  set r₁ : ℝ := min r₀ (1 / 2)
  have hr₁0 : 0 < r₁ := lt_min hr₀0 (by norm_num)
  have hr₁_le_one : r₁ ≤ 1 := le_trans (min_le_right r₀ (1 / 2)) (by norm_num)
  have hr₁R : ENNReal.ofReal r₁ < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (min_le_left r₀ (1 / 2))) hr₀R
  have hMr₁ : 1 < meanM w r₁ := one_lt_meanM hw hr₁0 hr₁R
  have hκ_low : max (1 / meanM w r₁) (1 - r₁) < 1 :=
    max_lt ((div_lt_one (lt_trans zero_lt_one hMr₁)).2 hMr₁) (by linarith)
  have hwin : ∀ᶠ κ in 𝓝[<] (1 : ℝ), max (1 / meanM w r₁) (1 - r₁) < κ ∧ κ < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hκ_low)).and self_mem_nhdsWithin
  have hlow : ∀ᶠ κ in 𝓝[<] (1 : ℝ), κ * Real.log (Q w 1 1) ≤ rateG w κ := by
    refine hwin.mono fun κ ⟨hκ_gt, hκ_lt⟩ ↦ ?_
    have hκ_gt₁ : 1 / meanM w r₁ < κ := lt_of_le_of_lt (le_max_left _ _) hκ_gt
    have hκ0 : 0 < κ := lt_trans (one_div_pos.2 (lt_trans zero_lt_one hMr₁)) hκ_gt₁
    have hinv_lt : 1 / κ < meanM w r₁ := (div_lt_iff₀ hκ0).2 ((div_lt_iff₀'
      (lt_trans zero_lt_one hMr₁)).1 hκ_gt₁)
    have hana : InAnalyticRegime w κ :=
      ⟨⟨hκ0, hκ_lt⟩, lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hMr₁)).2 hinv_lt)
        (ofReal_meanM_le_meanMAtRadius w hr₁0 hr₁R)⟩
    obtain ⟨hρ0, hρR, hMρ⟩ := optRho_spec_of_inAnalyticRegime hw hR hana
    have hρ_le_r₁ : optRho w κ ≤ r₁ := by
      by_contra! hgt
      have hlt := strictMonoOn_meanM hw ⟨hr₁0, hr₁R⟩ ⟨hρ0, hρR⟩ hgt
      rw [hMρ] at hlt
      linarith
    have hρ_le_one : optRho w κ ≤ 1 := le_trans hρ_le_r₁ hr₁_le_one
    rw [rateG_eq_rateL_optRho_of_inAnalyticRegime hw hR hana, rateL_apply]
    have hF_ge : Q w 1 1 * optRho w κ ≤ genFun w (optRho w κ) := by
      have h0 := Q_one_mul_pow_le_genFun w hρ0.le
        (summableGenFun_of_lt_convRadius w hρ0.le hρR) 0
      simpa using h0
    have hlogF : Real.log (Q w 1 1) + Real.log (optRho w κ) ≤ Real.log (genFun w (optRho w κ)) := by
      rw [← Real.log_mul (ne_of_gt hQ11_pos) (ne_of_gt hρ0)]
      exact Real.log_le_log (mul_pos hQ11_pos hρ0) hF_ge
    have hlogρ_nonpos : Real.log (optRho w κ) ≤ 0 := Real.log_nonpos hρ0.le hρ_le_one
    have hterm_nonneg : 0 ≤ (κ - 1) * Real.log (optRho w κ) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hlogρ_nonpos
    have hmul := mul_le_mul_of_nonneg_left hlogF hκ0.le
    linarith
  have hhigh :
      ∀ᶠ κ in 𝓝[<] (1 : ℝ),
        rateG w κ ≤
          κ * Real.log (genFun w (1 - κ) / (1 - κ)) + (κ - 1) * Real.log (1 - κ) := by
    refine hwin.mono fun κ ⟨hκ_gt, hκ_lt⟩ ↦ ?_
    have hκ_gt₁ : 1 / meanM w r₁ < κ := lt_of_le_of_lt (le_max_left _ _) hκ_gt
    have hκ_gt₂ : 1 - r₁ < κ := lt_of_le_of_lt (le_max_right _ _) hκ_gt
    have hκ0 : 0 < κ := lt_trans (one_div_pos.2 (lt_trans zero_lt_one hMr₁)) hκ_gt₁
    have h1κ_pos : 0 < 1 - κ := sub_pos.2 hκ_lt
    have h1κ_lt : 1 - κ < r₁ := by linarith
    have h1κR : ENNReal.ofReal (1 - κ) < convRadius w :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h1κ_lt.le) hr₁R
    have hF_pos : 0 < genFun w (1 - κ) := genFun_pos hw h1κ_pos h1κR
    have hle := rateG_le_rateL w κ h1κ_pos h1κR (bddBelow_rateL_image hw hR hκ0 hκ_lt.le)
    refine hle.trans_eq ?_
    rw [rateL_apply, Real.log_div (ne_of_gt hF_pos) (ne_of_gt h1κ_pos)]
    ring
  have hlim_low :
      Tendsto (fun κ : ℝ ↦ κ * Real.log (Q w 1 1)) (𝓝[<] 1) (𝓝 (Real.log (Q w 1 1))) := by
    have hcont : Continuous (fun κ : ℝ ↦ κ * Real.log (Q w 1 1)) := by fun_prop
    simpa using hcont.tendsto 1 |>.mono_left nhdsWithin_le_nhds
  have hsub_tendsto : Tendsto (fun κ : ℝ ↦ 1 - κ) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, eventually_nhdsWithin_iff.2 (Eventually.of_forall fun κ (hlt : κ < 1) ↦ sub_pos.2 hlt)⟩
    have hcont : Continuous (fun κ : ℝ ↦ 1 - κ) := by fun_prop
    simpa using hcont.tendsto 1 |>.mono_left nhdsWithin_le_nhds
  have hlim_high :
      Tendsto (fun κ : ℝ ↦ κ * Real.log (genFun w (1 - κ) / (1 - κ)) + (κ - 1) * Real.log (1 - κ))
        (𝓝[<] 1) (𝓝 (Real.log (Q w 1 1))) := by
    have hlog_div :
        Tendsto (fun κ : ℝ ↦ Real.log (genFun w (1 - κ) / (1 - κ))) (𝓝[<] 1)
          (𝓝 (Real.log (Q w 1 1))) :=
      ((Real.continuousAt_log (ne_of_gt hQ11_pos)).tendsto.comp
        (tendsto_genFun_div_self_nhdsWithin_zero hR)).comp hsub_tendsto
    have h1 :
        Tendsto (fun κ : ℝ ↦ κ * Real.log (genFun w (1 - κ) / (1 - κ))) (𝓝[<] 1)
          (𝓝 (1 * Real.log (Q w 1 1))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul hlog_div
    have h2 :
        Tendsto (fun κ : ℝ ↦ (κ - 1) * Real.log (1 - κ)) (𝓝[<] 1) (𝓝 0) := by
      have hcomp := (tendsto_mul_log_nhdsWithin_zero.comp hsub_tendsto).neg
      have hcomp' : Tendsto (fun κ : ℝ ↦ (κ - 1) * Real.log (1 - κ)) (𝓝[<] 1) (𝓝 (-0)) :=
        hcomp.congr fun κ ↦ by dsimp [Function.comp]; ring
      simpa using hcomp'
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low hlim_high hlow hhigh

/-! ### Remark 3.3: Concavity of $\mathcal{G}$ on $(0, 1)$ -/

/-- Superadditivity under convex combinations (`BellPolynomialDraft06.tex:292-295`, Remark 3.3):
for $\kappa_1, \kappa_2 \in (0, 1]$ and $a, b \ge 0$ with $a + b = 1$,
$$a \mathcal{G}(\kappa_1) + b \mathcal{G}(\kappa_2) \le \mathcal{G}(a \kappa_1 + b \kappa_2).$$ -/
theorem rateG_add_mul_le {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (hR : 0 < convRadius w)
    {κ₁ κ₂ : ℝ} (hκ₁0 : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1) (hκ₂0 : 0 < κ₂) (hκ₂1 : κ₂ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * rateG w κ₁ + b * rateG w κ₂ ≤ rateG w (a * κ₁ + b * κ₂) := by
  rw [rateG_def w (a * κ₁ + b * κ₂)]
  refine le_csInf
    ((nonempty_Ioo_convRadius hR).image (fun r ↦ rateL w r (a * κ₁ + b * κ₂))) ?_
  rintro _ ⟨r, ⟨hr0, hrR⟩, rfl⟩
  have h1 : rateG w κ₁ ≤ rateL w r κ₁ :=
    rateG_le_rateL w κ₁ hr0 hrR (bddBelow_rateL_image hw hR hκ₁0 hκ₁1)
  have h2 : rateG w κ₂ ≤ rateL w r κ₂ :=
    rateG_le_rateL w κ₂ hr0 hrR (bddBelow_rateL_image hw hR hκ₂0 hκ₂1)
  have haff : a * rateL w r κ₁ + b * rateL w r κ₂ = rateL w r (a * κ₁ + b * κ₂) := by
    simp only [rateL_apply]
    calc
      a * (κ₁ * Real.log (genFun w r) - Real.log r) +
          b * (κ₂ * Real.log (genFun w r) - Real.log r)
          = (a * κ₁ + b * κ₂) * Real.log (genFun w r) - (a + b) * Real.log r := by ring
      _ = (a * κ₁ + b * κ₂) * Real.log (genFun w r) - Real.log r := by rw [hab, one_mul]
  calc
    a * rateG w κ₁ + b * rateG w κ₂
        ≤ a * rateL w r κ₁ + b * rateL w r κ₂ :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = rateL w r (a * κ₁ + b * κ₂) := haff

/-- **Remark 3.3 (`BellPolynomialDraft06.tex:292-296`)**:
$\mathcal{G}$ is concave on $(0, 1)$, as the infimum of affine functions of $\kappa$. -/
theorem concaveOn_rateG {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (hR : 0 < convRadius w) :
    ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (rateG w) := by
  refine ⟨convex_Ioo 0 1, ?_⟩
  rintro κ₁ ⟨hκ₁0, hκ₁1⟩ κ₂ ⟨hκ₂0, hκ₂1⟩ a b ha hb hab
  exact rateG_add_mul_le hw hR hκ₁0 hκ₁1.le hκ₂0 hκ₂1.le ha hb hab

end Papers.arxiv_2609_06281
