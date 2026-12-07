module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.DeepLinkExpansion

/-!
# Higher-Order Link Poincaré Inequalities and Finite Energy Comparison

This module formalizes the higher-order link Poincaré inequality, its global eigenvalue
corollary, and the bounded-block two-switch connectivity and
Dirichlet energy comparison from `v4.tex` (`arXiv:2610.09506`):

1. **Higher-order link Poincaré inequality and global down-$k$-up-$k$ spectral gap**:
   `higher_order_poincare` and `intro_higher_order_eigenvalue`.
2. **Completion count bounds, auxiliary-edge overlap increment, and finite comparison**:
   `card_switchComplex_link_top_le`, `card_switchComplex_link_two_le_three`, `finiteCompConst`,
   `finite_local_variance`, and `finite_comparison`.

## Main declarations

- `Papers.arxiv_2610_09506.higher_order_poincare`,
  `Papers.arxiv_2610_09506.intro_higher_order_eigenvalue`.
- `Papers.arxiv_2610_09506.card_switchComplex_link_two_le_three`,
  `Papers.arxiv_2610_09506.finiteCompConst`,
  `Papers.arxiv_2610_09506.finite_comparison`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{lem:higher-order-poincare}`,
    `\label{cor:intro-higher-order-eigenvalue}`:
    `higher_order_poincare`, `intro_higher_order_eigenvalue`.
  - `\label{lem:finite-comparison}`,
    `\label{eq:finite-local-variance}`:
    `finite_local_variance`, `finite_comparison`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Higher-Order Link Poincaré Inequality (Lemma 4.3 & Corollary 1.4) -/

section HigherOrderPoincare

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx, prod_insert hx]
    have hih := ih (fun i hi ↦ ha0 i (mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (mem_insert_of_mem hi))
    have hx0 : 0 ≤ a x := ha0 x (mem_insert_self x s)
    have hx1 : 0 ≤ 1 - a x := sub_nonneg.mpr (ha1 x (mem_insert_self x s))
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi ↦ ha0 i (mem_insert_of_mem hi)
    have hmul := mul_le_mul_of_nonneg_left hih hx1
    nlinarith

private lemma inv_pred_mul_sqrt_le_two_sub_inv_sqrt {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    1 / (((ℓ : ℝ) - 1) * Real.sqrt ℓ) ≤
      2 * (1 / Real.sqrt ((ℓ : ℝ) - 2) - 1 / Real.sqrt ((ℓ : ℝ) - 1)) := by
  have hℓ_r : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h2_pos : 0 < (ℓ : ℝ) - 2 := by linarith
  have h1_pos : 0 < (ℓ : ℝ) - 1 := by linarith
  have h0_pos : 0 < (ℓ : ℝ) := by linarith
  have hs2 : 0 < Real.sqrt ((ℓ : ℝ) - 2) := Real.sqrt_pos.mpr h2_pos
  have hs1 : 0 < Real.sqrt ((ℓ : ℝ) - 1) := Real.sqrt_pos.mpr h1_pos
  have hs0 : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr h0_pos
  have hconj :
      1 / Real.sqrt ((ℓ : ℝ) - 2) - 1 / Real.sqrt ((ℓ : ℝ) - 1) =
        1 / (Real.sqrt ((ℓ : ℝ) - 2) * Real.sqrt ((ℓ : ℝ) - 1) *
          (Real.sqrt ((ℓ : ℝ) - 1) + Real.sqrt ((ℓ : ℝ) - 2))) := by
    have hsum_ne : Real.sqrt ((ℓ : ℝ) - 1) + Real.sqrt ((ℓ : ℝ) - 2) ≠ 0 := by positivity
    field_simp [hs2.ne', hs1.ne', hsum_ne]
    nlinarith [Real.sq_sqrt h1_pos.le, Real.sq_sqrt h2_pos.le]
  rw [hconj, mul_one_div]
  have hden_le :
      Real.sqrt ((ℓ : ℝ) - 2) * Real.sqrt ((ℓ : ℝ) - 1) *
        (Real.sqrt ((ℓ : ℝ) - 1) + Real.sqrt ((ℓ : ℝ) - 2)) ≤
        2 * (((ℓ : ℝ) - 1) * Real.sqrt ℓ) := by
    have hexp :
        Real.sqrt ((ℓ : ℝ) - 2) * Real.sqrt ((ℓ : ℝ) - 1) *
          (Real.sqrt ((ℓ : ℝ) - 1) + Real.sqrt ((ℓ : ℝ) - 2)) =
          ((ℓ : ℝ) - 1) * Real.sqrt ((ℓ : ℝ) - 2) +
            ((ℓ : ℝ) - 2) * Real.sqrt ((ℓ : ℝ) - 1) := by
      calc _ = Real.sqrt ((ℓ : ℝ) - 2) * (Real.sqrt ((ℓ : ℝ) - 1)) ^ 2 +
              (Real.sqrt ((ℓ : ℝ) - 2)) ^ 2 * Real.sqrt ((ℓ : ℝ) - 1) := by ring
        _ = _ := by rw [Real.sq_sqrt h1_pos.le, Real.sq_sqrt h2_pos.le]; ring
    rw [hexp]
    have hle1 : Real.sqrt ((ℓ : ℝ) - 2) ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt (by linarith)
    have hle2 : Real.sqrt ((ℓ : ℝ) - 1) ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt (by linarith)
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma sum_inv_pred_mul_sqrt_le {j k : ℕ} (hj : 2 ≤ j) (hjk : j < k) :
    (∑ r ∈ range (k - j),
      1 / (((k - r : ℝ) - 1) * Real.sqrt (k - r : ℝ))) ≤
      2 / Real.sqrt ((j : ℝ) - 1) := by
  -- Set N = k - j ≥ 1; reverse index i = N - 1 - r so k - r = j + 1 + i
  set N := k - j
  have hN_pos : 1 ≤ N := by omega
  have hrev :
      (∑ r ∈ range N, 1 / (((k - r : ℝ) - 1) * Real.sqrt (k - r : ℝ))) =
        ∑ i ∈ range N, 1 / ((((j + 1 + i : ℕ) : ℝ) - 1) * Real.sqrt ((j + 1 + i : ℕ) : ℝ)) := by
    refine sum_bij (fun r hr ↦ N - 1 - r)
      (fun r hr ↦ mem_range.mpr (by have := mem_range.mp hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have := mem_range.mp hr₁; have := mem_range.mp hr₂; omega)
      (fun i hi ↦ ⟨N - 1 - i, mem_range.mpr (by have := mem_range.mp hi; omega),
        by have := mem_range.mp hi; omega⟩)
      (fun r hr ↦ ?_)
    have hr_lt := mem_range.mp hr
    have hnat : k - r = j + 1 + (N - 1 - r) := by omega
    have hkr_cast : (k : ℝ) - (r : ℝ) = ((k - r : ℕ) : ℝ) :=
      (Nat.cast_sub (by omega)).symm
    rw [hkr_cast, hnat]
  rw [hrev]
  have hterm : ∀ i ∈ range N,
      1 / ((((j + 1 + i : ℕ) : ℝ) - 1) * Real.sqrt ((j + 1 + i : ℕ) : ℝ)) ≤
        2 * (1 / Real.sqrt (((j + i : ℕ) : ℝ) - 1) -
          1 / Real.sqrt (((j + (i + 1) : ℕ) : ℝ) - 1)) := by
    intro i _
    have h1 : (((j + 1 + i : ℕ) : ℝ) - 2) = (((j + i : ℕ) : ℝ) - 1) := by push_cast; ring
    have h2 : j + 1 + i = j + (i + 1) := by omega
    have h := inv_pred_mul_sqrt_le_two_sub_inv_sqrt (ℓ := j + 1 + i) (by omega)
    rw [h1] at h
    conv at h => rhs; arg 2; arg 2; rw [h2]
    exact h
  have htele :
      ∑ i ∈ range N,
        (1 / Real.sqrt (((j + i : ℕ) : ℝ) - 1) -
          1 / Real.sqrt (((j + (i + 1) : ℕ) : ℝ) - 1)) =
        1 / Real.sqrt ((j : ℝ) - 1) - 1 / Real.sqrt (((j + N : ℕ) : ℝ) - 1) := by
    have h := sum_range_sub' (fun i ↦ 1 / Real.sqrt (((j + i : ℕ) : ℝ) - 1)) N
    simpa [Nat.add_zero] using h
  calc _ ≤ ∑ i ∈ range N,
          2 * (1 / Real.sqrt (((j + i : ℕ) : ℝ) - 1) -
            1 / Real.sqrt (((j + (i + 1) : ℕ) : ℝ) - 1)) := sum_le_sum hterm
    _ = 2 * (1 / Real.sqrt ((j : ℝ) - 1) - 1 / Real.sqrt (((j + N : ℕ) : ℝ) - 1)) := by
        rw [← mul_sum, htele]
    _ ≤ 2 / Real.sqrt ((j : ℝ) - 1) := by
        have hpos : 0 ≤ 1 / Real.sqrt (((j + N : ℕ) : ℝ) - 1) := by positivity
        have hrw : 2 / Real.sqrt ((j : ℝ) - 1) = 2 * (1 / Real.sqrt ((j : ℝ) - 1)) := by ring
        rw [hrw]; linarith

/-- Higher-order link Poincaré inequality: if $10^6 \Delta^4 \le j \le k \le m$ and
$\sigma \in \mathcal{R}_{\mathbf{d}}(m - k)$ (with $j \ge 1$ when $\Delta = 0$ so $2k / j$ is
non-degenerate), then for every $g \in \ell^2(\mathcal{R}_{\mathbf{d}}^{(\sigma)}(k),
\pi_k^\sigma)$,
$$\mathrm{Var}_{\eta \sim \pi_k^\sigma}(g(\eta)) \le
\frac{2k}{j} \mathcal{E}_{\mathbf{P}_j^{(\sigma)}}(g, g).$$ -/
theorem higher_order_poincare {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {j k : ℕ} (hj1 : 1 ≤ j) (hjΔ : 10 ^ 6 * maxDegree d ^ 4 ≤ j)
    (hjk : j ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (g : ((switchComplex d).link σ).Level k → ℝ) :
    probVar (((switchComplex d).link σ).faceProb k k) g ≤
      (2 * (k : ℝ) / (j : ℝ)) *
        dirichletEnergy (((switchComplex d).link σ).faceProb k k)
          (((switchComplex d).link σ).downUpWalk k j) g := by
  revert g
  set Y := (switchComplex d).link σ
  intro g
  have hY : Y.IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
      hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  have hπk_prob := Y.isProbDist_faceProb hY le_rfl
  by_cases hnt : Nontrivial (Y.Level k)
  · have _ : Nontrivial (Y.Level k) := hnt
    rcases eq_or_lt_of_le hjk with rfl | hj_lt
    · rw [Y.dirichletEnergy_downUpWalk_self hY g,
        mul_div_cancel_right₀ 2 (by positivity : (j : ℝ) ≠ 0)]
      linarith [probVar_nonneg hπk_prob.nonneg g]
    · have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
      have hj_big : 10 ^ 6 ≤ j := by
        have : 1 ≤ maxDegree d ^ 4 := one_le_pow₀ hΔ
        nlinarith
      have hγ_le : ∀ r ∈ range (k - j),
          Y.maxLinkSecondEigenvalue k r ≤
            200 * (maxDegree d : ℝ) ^ 2 / (((k - r : ℝ) - 1) * Real.sqrt (k - r : ℝ)) := by
        intro r hr
        have hr_lt : r < k - j := mem_range.mp hr
        set ℓ := k - r
        have hℓ_gt : j < ℓ := by omega
        have hℓ_le_m : ℓ ≤ edgeCount d := by omega
        have hkr_cast : (k : ℝ) - (r : ℝ) = (ℓ : ℝ) := (Nat.cast_sub (by omega)).symm
        rw [hkr_cast]
        have hℓ2_r : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
        have hB_nn : 0 ≤ 200 * (maxDegree d : ℝ) ^ 2 / (((ℓ : ℝ) - 1) * Real.sqrt (ℓ : ℝ)) :=
          div_nonneg (by positivity) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        refine maxLinkSecondEigenvalue_le k r hB_nn fun ρ ↦ ?_
        have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
        have hσcard := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.2
        obtain ⟨hdisj, hunion, hρcard⟩ :=
          (SimplicialComplex.mem_link_level_iff hσX r ρ.1).mp ρ.2
        have hρL : ρ.1 ∈ (switchComplex d).link σ :=
          (Y.mem_level_iff r ρ.1 |>.mp ρ.2 |>.1)
        have hσρ_lvl : σ ∪ ρ.1 ∈ (switchComplex d).level (edgeCount d - ℓ) := by
          refine ((switchComplex d).mem_level_iff _ _).mpr ⟨hunion, ?_⟩
          rw [card_union_of_disjoint hdisj, hσcard, hρcard]; omega
        have heq_eig :
            (Y.linkWalk k ρ.1).secondEigenvalue =
              ((switchComplex d).linkWalk (edgeCount d) (σ ∪ ρ.1)).secondEigenvalue := by
          rw [Y.linkWalk_def, (switchComplex d).linkWalk_def, hρcard]
          have hcard_u : edgeCount d - (σ ∪ ρ.1).card = ℓ := by
            rw [card_union_of_disjoint hdisj, hσcard, hρcard]; omega
          rw [hcard_u]
          have hll : Y.link ρ.1 = (switchComplex d).link (σ ∪ ρ.1) :=
            SimplicialComplex.link_link hσX hρL
          revert hll; generalize Y.link ρ.1 = L₁; intro hll; subst hll; rfl
        rw [heq_eig]
        have hΔ2_le_Δ4 : maxDegree d ^ 2 ≤ maxDegree d ^ 4 := by
          nlinarith [Nat.one_le_pow 2 (maxDegree d) hΔ]
        have hℓ_10 : 10 * maxDegree d ^ 2 ≤ ℓ := by omega
        have hℓ_half : (maxDegree d : ℝ) ^ 4 / 2 ≤ (ℓ : ℝ) := by
          have : (10 ^ 6 : ℝ) * (maxDegree d : ℝ) ^ 4 ≤ (ℓ : ℝ) := by
            exact_mod_cast (hjΔ.trans hℓ_gt.le)
          linarith
        exact link_eigenvalue_switch_complex hd (by omega) hℓ_le_m hℓ_10 hℓ_half hσρ_lvl
      have hsum_le_half :
          (∑ r ∈ range (k - j),
            200 * (maxDegree d : ℝ) ^ 2 / (((k - r : ℝ) - 1) * Real.sqrt (k - r : ℝ))) ≤
            1 / 2 := by
        have hpull :
            (∑ r ∈ range (k - j),
              200 * (maxDegree d : ℝ) ^ 2 / (((k - r : ℝ) - 1) * Real.sqrt (k - r : ℝ))) =
              200 * (maxDegree d : ℝ) ^ 2 *
                ∑ r ∈ range (k - j), 1 / (((k - r : ℝ) - 1) * Real.sqrt (k - r : ℝ)) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        rw [hpull]
        have htele := sum_inv_pred_mul_sqrt_le (by omega : 2 ≤ j) hj_lt
        have hj1_pos : 0 < (j : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
          linarith
        have hsj1_pos : 0 < Real.sqrt ((j : ℝ) - 1) := Real.sqrt_pos.mpr hj1_pos
        have h800 : 800 * (maxDegree d : ℝ) ^ 2 ≤ Real.sqrt ((j : ℝ) - 1) := by
          rw [Real.le_sqrt (by positivity) hj1_pos.le]
          have hj_r : (10 ^ 6 : ℝ) * (maxDegree d : ℝ) ^ 4 ≤ (j : ℝ) := by exact_mod_cast hjΔ
          have hΔ_r : (1 : ℝ) ≤ (maxDegree d : ℝ) ^ 4 := by
            exact_mod_cast (one_le_pow₀ hΔ : 1 ≤ maxDegree d ^ 4)
          nlinarith
        calc 200 * (maxDegree d : ℝ) ^ 2 *
              ∑ r ∈ range (k - j), 1 / (((k - r : ℝ) - 1) * Real.sqrt (k - r : ℝ))
            ≤ 200 * (maxDegree d : ℝ) ^ 2 * (2 / Real.sqrt ((j : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left htele (by positivity)
          _ = 400 * (maxDegree d : ℝ) ^ 2 / Real.sqrt ((j : ℝ) - 1) := by ring
          _ ≤ 1 / 2 := by rw [div_le_iff₀ hsj1_pos]; linarith
      have har := alev_rao_local_to_global (X := Y) (m := k) (k := j) hY hj1 hjk
      have hprod_ge :
          (1 / 2 : ℝ) ≤ ∏ r ∈ range (k - j), (1 - Y.maxLinkSecondEigenvalue k r) := by
        let a (r : ℕ) : ℝ :=
          200 * (maxDegree d : ℝ) ^ 2 / (((k - r : ℝ) - 1) * Real.sqrt (k - r : ℝ))
        have ha0 : ∀ r ∈ range (k - j), 0 ≤ a r := fun r hr ↦ by
          have hr_lt := mem_range.mp hr
          have hkr2 : (2 : ℝ) ≤ (k : ℝ) - (r : ℝ) := by
            rw [(Nat.cast_sub (by omega)).symm]
            exact_mod_cast (by omega : 2 ≤ k - r)
          exact div_nonneg (by positivity) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        have ha1 : ∀ r ∈ range (k - j), a r ≤ 1 := fun r hr ↦
          (single_le_sum ha0 hr).trans (hsum_le_half.trans (by norm_num))
        have h1_sub_le : ∀ r ∈ range (k - j), 1 - a r ≤ 1 - Y.maxLinkSecondEigenvalue k r :=
          fun r hr ↦ sub_le_sub_left (hγ_le r hr) 1
        have hprod_mono : ∀ n ≤ k - j,
            ∏ r ∈ range n, (1 - a r) ≤
              ∏ r ∈ range n, (1 - Y.maxLinkSecondEigenvalue k r) := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            rw [prod_range_succ, prod_range_succ]
            have hn_mem : n ∈ range (k - j) := mem_range.mpr (by omega)
            have hnn_prod : 0 ≤ ∏ r ∈ range n, (1 - Y.maxLinkSecondEigenvalue k r) :=
              prod_nonneg fun r hr ↦ (sub_nonneg.mpr (ha1 r (mem_range.mpr
                (lt_of_lt_of_le (mem_range.mp hr) (by omega))))).trans
                (h1_sub_le r (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hr) (by omega))))
            exact mul_le_mul (ihn (by omega)) (h1_sub_le n hn_mem)
              (sub_nonneg.mpr (ha1 n hn_mem)) hnn_prod
        calc (1 / 2 : ℝ) ≤ 1 - ∑ r ∈ range (k - j), a r := by linarith
          _ ≤ ∏ r ∈ range (k - j), (1 - a r) := prod_one_sub_ge_one_sub_sum _ ha0 ha1
          _ ≤ ∏ r ∈ range (k - j), (1 - Y.maxLinkSecondEigenvalue k r) := hprod_mono _ le_rfl
      have hgap_ge :
          (j : ℝ) / (2 * (k : ℝ)) ≤ 1 - (Y.downUpWalk k j).secondEigenvalue := by
        calc (j : ℝ) / (2 * (k : ℝ))
            = ((j : ℝ) / (k : ℝ)) * (1 / 2 : ℝ) := by ring
          _ ≤ ((j : ℝ) / (k : ℝ)) *
                ∏ r ∈ range (k - j), (1 - Y.maxLinkSecondEigenvalue k r) :=
              mul_le_mul_of_nonneg_left hprod_ge (by positivity)
          _ ≤ 1 - (Y.downUpWalk k j).secondEigenvalue := har
      have hpoin := spectralGap_mul_probVar_le_dirichletEnergy
        (Y.isStochasticMatrix_downUpWalk hY hjk)
        (Y.isReversibleMeasure_downUpWalk k j)
        hπk_prob (Y.faceProb_pos hY le_rfl) g
      have hj_pos : 0 < (j : ℝ) := by positivity
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep :
          ((j : ℝ) / (2 * (k : ℝ))) * probVar (Y.faceProb k k) g ≤
            dirichletEnergy (Y.faceProb k k) (Y.downUpWalk k j) g :=
        (mul_le_mul_of_nonneg_right hgap_ge (probVar_nonneg hπk_prob.nonneg g)).trans hpoin
      have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 * (k : ℝ) / (j : ℝ))
      have hlhs_cancel :
          (2 * (k : ℝ) / (j : ℝ)) * (((j : ℝ) / (2 * (k : ℝ))) * probVar (Y.faceProb k k) g) =
            probVar (Y.faceProb k k) g := by
        field_simp [hj_pos.ne', hk_pos.ne']
      rwa [hlhs_cancel] at hmul
  · have hsub : Subsingleton (Y.Level k) := not_nontrivial_iff_subsingleton.mp hnt
    have hvar0 : probVar (Y.faceProb k k) g = 0 := by
      rw [probVar_eq_half_sum_sq_sub hπk_prob]
      have hsum0 : ∑ x : Y.Level k, ∑ y : Y.Level k,
          Y.faceProb k k x * Y.faceProb k k y * (g x - g y) ^ 2 = 0 :=
        sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ by rw [hsub.elim x y, sub_self]; ring
      rw [hsum0, mul_zero]
    rw [hvar0]
    exact mul_nonneg (by positivity)
      (dirichletEnergy_nonneg hπk_prob.nonneg (Y.isStochasticMatrix_downUpWalk hY hjk).nonneg g)

/-- Global down-$k$-up-$k$ eigenvalue bound:
there exists an absolute constant $C > 0$ such that for any graphical degree sequence $\mathbf{d}$
with at least two realizations and any integer $2 \le k \le m$ with $k \ge C \Delta^4$,
$$\lambda_2(\mathbf{P}_k) \le 1 - \frac{k}{C m}.$$ -/
theorem intro_higher_order_eigenvalue.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {d : V → ℕ},
        HasTwoRealizations d →
        ∀ {k : ℕ}, 2 ≤ k → k ≤ edgeCount d →
        C * (maxDegree d : ℝ) ^ 4 ≤ (k : ℝ) →
        ((switchComplex d).downUpWalk (edgeCount d) k).secondEigenvalue ≤
          1 - (k : ℝ) / (C * (edgeCount d : ℝ)) := by
  refine ⟨10 ^ 6, by norm_num, ?_⟩
  intro V _ _ d hd2 k hk2 hk hkC
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  have _ : Nontrivial ((switchComplex d).Level (edgeCount d)) :=
    nontrivial_switchComplex_top_of_hasTwoRealizations hd2
  have hpure := isPureOfDim_switchComplex hd
  have hkC_nat : 10 ^ 6 * maxDegree d ^ 4 ≤ k := by exact_mod_cast hkC
  set m := edgeCount d
  have hm_pos : 0 < (m : ℝ) := by
    have : 2 ≤ m := hk2.trans hk
    positivity
  -- Apply higher_order_poincare with σ = ∅ ∈ level (m - m) and j = k, k_outer = m
  have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
  have hgap :
      (k : ℝ) / (2 * (m : ℝ)) ≤
        1 - ((switchComplex d).downUpWalk m k).secondEigenvalue := by
    refine le_one_sub_secondEigenvalue_of_poincare
      ((switchComplex d).isStochasticMatrix_downUpWalk hpure hk)
      ((switchComplex d).isReversibleMeasure_downUpWalk m k)
      ((switchComplex d).isProbDist_faceProb hpure le_rfl)
      ((switchComplex d).faceProb_pos hpure le_rfl)
      fun f ↦ ?_
    have hpoin_all := higher_order_poincare hd (by omega) hkC_nat hk le_rfl hempty
    rw [SimplicialComplex.link_empty] at hpoin_all
    have hpoin := hpoin_all f
    have hk_pos : 0 < (k : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpoin
      (by positivity : 0 ≤ (k : ℝ) / (2 * (m : ℝ)))
    have hcancel :
        ((k : ℝ) / (2 * (m : ℝ))) * ((2 * (m : ℝ) / (k : ℝ)) *
          dirichletEnergy ((switchComplex d).faceProb m m)
            ((switchComplex d).downUpWalk m k) f) =
          dirichletEnergy ((switchComplex d).faceProb m m)
            ((switchComplex d).downUpWalk m k) f := by
      field_simp [hk_pos.ne', hm_pos.ne']
    rwa [hcancel] at hmul
  have hle_div :
      (k : ℝ) / ((10 ^ 6 : ℝ) * (m : ℝ)) ≤ (k : ℝ) / (2 * (m : ℝ)) := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith

end HigherOrderPoincare

/-! ### 2. Completion Count Bounds, Two-Switch Overlap Increment, and Lemma 4.4 -/

section FiniteComparison
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Crude completion count bound $|\mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)| \le
|\mathrm{Pairing}(\mathrm{Fin}(2k))|$ (`v4.tex:1197`). -/
theorem card_switchComplex_link_top_le {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k)) :
    (((switchComplex d).link σ).level k).card ≤ Fintype.card (Pairing (Fin (2 * k))) := by
  -- Every completion has ≥ 1 valid pairing preimage, and ValidPairing injects into Pairing
  have hle_Q : (((switchComplex d).link σ).level k).card ≤ Fintype.card (ValidPairing d σ) := by
    rw [← Fintype.card_coe (((switchComplex d).link σ).level k), ← card_univ, ← card_univ]
    have hcov : (univ : Finset (((switchComplex d).link σ).Level k)) ⊆
        (univ : Finset (ValidPairing d σ)).image
          (fun X ↦ ⟨projPairing X.1, projPairing_mem_link_level hd hk hσ X.2⟩) := by
      intro η _
      have hpos : 0 < (univ.filter (fun X : ValidPairing d σ ↦ projPairing X.1 = η.1)).card := by
        rw [card_validPairing_fiber hd hk hσ η]
        exact prod_pos fun v _ ↦ Nat.factorial_pos _
      obtain ⟨X, hX⟩ := card_pos.mp hpos
      exact mem_image.mpr ⟨X, mem_univ X, Subtype.ext (mem_filter.mp hX).2⟩
    exact (card_le_card hcov).trans card_image_le
  have hle_P : Fintype.card (ValidPairing d σ) ≤ Fintype.card (Pairing (Stub d σ)) :=
    Fintype.card_subtype_le _
  have heqv_S : Nonempty (Stub d σ ≃ Fin (2 * k)) :=
    ⟨Fintype.equivOfCardEq (by rw [card_stub hd hk hσ, Fintype.card_fin])⟩
  rcases heqv_S with ⟨eS⟩
  have hcard_P : Fintype.card (Pairing (Stub d σ)) = Fintype.card (Pairing (Fin (2 * k))) :=
    Fintype.card_congr
      { toFun := fun X ↦
          { partner := fun i ↦ eS (X.partner (eS.symm i))
            involutive := fun i ↦ by simp
            loopless := fun i h ↦ X.loopless (eS.symm i) (eS.injective (by simpa using h)) }
        invFun := fun Y ↦
          { partner := fun s ↦ eS.symm (Y.partner (eS s))
            involutive := fun s ↦ by simp
            loopless := fun s h ↦ Y.loopless (eS s) (eS.symm.injective (by simpa using h)) }
        left_inv := fun X ↦ Pairing.ext (funext fun s ↦ by simp)
        right_inv := fun Y ↦ Pairing.ext (funext fun i ↦ by simp) }
  omega

/-- Every codimension-$2$ face $\rho \in \mathcal{R}_{\mathbf{d}}(m - 2)$ has at most $3$
two-edge completions in $\mathcal{R}_{\mathbf{d}}^{(\rho)}(2)$ (`v4.tex:1264, 1443`). -/
theorem card_switchComplex_link_two_le_three {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hm2 : 2 ≤ edgeCount d)
    {ρ : Finset (Sym2 V)} (hρ : ρ ∈ (switchComplex d).level (edgeCount d - 2)) :
    (((switchComplex d).link ρ).level 2).card ≤ 3 := by
  have h3 : Fintype.card (Pairing (Fin 4)) = 3 := by
    let p₁ : Pairing (Fin 4) :=
      { partner := ![1, 0, 3, 2]
        involutive := show ∀ i : Fin 4, (![1, 0, 3, 2] : Fin 4 → Fin 4) (![1, 0, 3, 2] i) = i
          by decide
        loopless := show ∀ i : Fin 4, (![1, 0, 3, 2] : Fin 4 → Fin 4) i ≠ i by decide }
    let p₂ : Pairing (Fin 4) :=
      { partner := ![2, 3, 0, 1]
        involutive := show ∀ i : Fin 4, (![2, 3, 0, 1] : Fin 4 → Fin 4) (![2, 3, 0, 1] i) = i
          by decide
        loopless := show ∀ i : Fin 4, (![2, 3, 0, 1] : Fin 4 → Fin 4) i ≠ i by decide }
    let p₃ : Pairing (Fin 4) :=
      { partner := ![3, 2, 1, 0]
        involutive := show ∀ i : Fin 4, (![3, 2, 1, 0] : Fin 4 → Fin 4) (![3, 2, 1, 0] i) = i
          by decide
        loopless := show ∀ i : Fin 4, (![3, 2, 1, 0] : Fin 4 → Fin 4) i ≠ i by decide }
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    have huniv : (univ : Finset (Pairing (Fin 4))) = {p₁, p₂, p₃} := by
      ext X; simp only [mem_univ, true_iff, mem_insert, mem_singleton]
      have h0 := X.loopless 0
      have hpart : ∀ i : Fin 4, X.partner (X.partner i) = i := X.involutive
      have hloop : ∀ i : Fin 4, X.partner i ≠ i := X.loopless
      rcases hfin4 (X.partner 0) with h | h01 | h02 | h03
      · exact absurd h h0
      · left
        have h10 : X.partner 1 = 0 := by rw [← h01, hpart 0]
        have h23 : X.partner 2 = 3 := by
          rcases hfin4 (X.partner 2) with h2 | h2 | h2 | h2
          · exfalso; have := X.partner_bijective.injective (h2.trans h10.symm); revert this; decide
          · exfalso; have := X.partner_bijective.injective (h2.trans h01.symm); revert this; decide
          · exact absurd h2 (hloop 2)
          · exact h2
        have h32 : X.partner 3 = 2 := by rw [← h23, hpart 2]
        exact Pairing.ext (funext fun i ↦ by fin_cases i <;> simp [p₁, h01, h10, h23, h32])
      · right; left
        have h20 : X.partner 2 = 0 := by rw [← h02, hpart 0]
        have h13 : X.partner 1 = 3 := by
          rcases hfin4 (X.partner 1) with h1 | h1 | h1 | h1
          · exfalso; have := X.partner_bijective.injective (h1.trans h20.symm); revert this; decide
          · exact absurd h1 (hloop 1)
          · exfalso; have := X.partner_bijective.injective (h1.trans h02.symm); revert this; decide
          · exact h1
        have h31 : X.partner 3 = 1 := by rw [← h13, hpart 1]
        exact Pairing.ext (funext fun i ↦ by fin_cases i <;> simp [p₂, h02, h20, h13, h31])
      · right; right
        have h30 : X.partner 3 = 0 := by rw [← h03, hpart 0]
        have h12 : X.partner 1 = 2 := by
          rcases hfin4 (X.partner 1) with h1 | h1 | h1 | h1
          · exfalso; have := X.partner_bijective.injective (h1.trans h30.symm); revert this; decide
          · exact absurd h1 (hloop 1)
          · exact h1
          · exfalso; have := X.partner_bijective.injective (h1.trans h03.symm); revert this; decide
        have h21 : X.partner 2 = 1 := by rw [← h12, hpart 1]
        exact Pairing.ext (funext fun i ↦ by fin_cases i <;> simp [p₃, h03, h30, h12, h21])
    rw [← card_univ, huniv]
    rw [card_insert_of_notMem, card_pair]
    · intro h; have := congrFun (congrArg Pairing.partner h) 0; revert this; decide
    · simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := congrFun (congrArg Pairing.partner h) 0; revert this; decide
      · have := congrFun (congrArg Pairing.partner h) 0; revert this; decide
  exact (card_switchComplex_link_top_le hd hm2 hρ).trans h3.le

/-- Lower bound $\mathbf{P}_2^{(\sigma)}(\eta, \tau) \ge \frac{1}{3 \binom{k}{2}}$ whenever
$|\eta \cap \tau| \ge k - 2$ (`v4.tex:1263`). -/
theorem downUpWalk_two_ge_of_card_inter {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {η τ : ((switchComplex d).link σ).Level k}
    (hinter : k - 2 ≤ (η.1 ∩ τ.1).card) :
    1 / (3 * (Nat.choose k 2 : ℝ)) ≤
      ((switchComplex d).link σ).downUpWalk k 2 η τ := by
  revert η τ hinter
  set Y := (switchComplex d).link σ
  intro η τ hinter
  obtain ⟨ρ₀, hρ₀_sub, hρ₀_card⟩ := exists_subset_card_eq hinter
  have hηY : η.1 ∈ Y := (Y.mem_level_iff k η.1).mp η.2 |>.1
  have hρ₀_lvl : ρ₀ ∈ Y.level (k - 2) :=
    (Y.mem_level_iff (k - 2) ρ₀).mpr
      ⟨Y.down_closed hηY (hρ₀_sub.trans inter_subset_left), hρ₀_card⟩
  let ρ : Y.Level (k - 2) := ⟨ρ₀, hρ₀_lvl⟩
  have hρη : ρ.1 ⊆ η.1 := hρ₀_sub.trans inter_subset_left
  have hρτ : ρ.1 ⊆ τ.1 := hρ₀_sub.trans inter_subset_right
  -- Show (Y.link ρ.1).level 2 has cardinality ∈ [1, 3]
  have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
  have hσcard := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.2
  obtain ⟨hdisj_σρ, hunion_σρ⟩ := (SimplicialComplex.mem_link_iff hσX ρ.1).mp
    (Y.mem_level_iff _ ρ.1 |>.mp ρ.2 |>.1)
  have hσρ_lvl : σ ∪ ρ.1 ∈ (switchComplex d).level (edgeCount d - 2) :=
    ((switchComplex d).mem_level_iff _ _).mpr
      ⟨hunion_σρ, by rw [card_union_of_disjoint hdisj_σρ, hσcard, hρ₀_card]; omega⟩
  have hll : Y.link ρ.1 = (switchComplex d).link (σ ∪ ρ.1) :=
    SimplicialComplex.link_link hσX (Y.mem_level_iff _ ρ.1 |>.mp ρ.2 |>.1)
  have hcard_le3 : ((Y.link ρ.1).level 2).card ≤ 3 := by
    rw [hll]; exact card_switchComplex_link_two_le_three hd (hk2.trans hk) hσρ_lvl
  have hY : Y.IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
      hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  have hcard_pos : 0 < ((Y.link ρ.1).level 2).card := by
    have hp := Y.isPureOfDim_link hY ρ.2 (Nat.sub_le k 2)
    have hsub2 : k - (k - 2) = 2 := Nat.sub_sub_self hk2
    rw [hsub2] at hp
    exact card_pos.mpr (SimplicialComplex.level_nonempty_of_isPureOfDim hp le_rfl)
  rw [Y.downUpWalk_apply, Nat.choose_symm hk2]
  have hsingle :
      (if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then 1 / (((Y.link ρ.1).level 2).card : ℝ) else 0) ≤
        ∑ ρ' : Y.Level (k - 2),
          if ρ'.1 ⊆ η.1 ∧ ρ'.1 ⊆ τ.1 then 1 / (((Y.link ρ'.1).level 2).card : ℝ) else 0 :=
    single_le_sum (f := fun ρ' : Y.Level (k - 2) ↦
      if ρ'.1 ⊆ η.1 ∧ ρ'.1 ⊆ τ.1 then 1 / (((Y.link ρ'.1).level 2).card : ℝ) else 0)
      (fun ρ' _ ↦ by split_ifs <;> positivity) (mem_univ ρ)
  simp only [hρη, hρτ, and_self, ↓reduceIte] at hsingle
  have hch_pos : 0 < (Nat.choose k 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk2)
  have h1_3 : (1 / 3 : ℝ) ≤ 1 / (((Y.link ρ.1).level 2).card : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hcard_le3)
  calc 1 / (3 * (Nat.choose k 2 : ℝ))
      = (1 / (Nat.choose k 2 : ℝ)) * (1 / 3 : ℝ) := by ring
    _ ≤ (1 / (Nat.choose k 2 : ℝ)) *
          ∑ ρ' : Y.Level (k - 2),
            if ρ'.1 ⊆ η.1 ∧ ρ'.1 ⊆ τ.1 then 1 / (((Y.link ρ'.1).level 2).card : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left (h1_3.trans hsingle) (by positivity)

/-- Degree-preserving $2$-switch inside a link $\mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)$. -/
theorem two_switch_mem_link {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {ζ : Finset (Sym2 V)} (hζ : ζ ∈ ((switchComplex d).link σ).level k)
    {a b c d' : V} (hac : a ≠ c) (hbd : b ≠ d') (had : a ≠ d') (hbc : b ≠ c)
    (he_rem1 : s(a, c) ∈ ζ) (he_rem2 : s(b, d') ∈ ζ) (hne_rem : s(a, c) ≠ s(b, d'))
    (hne_new : s(a, d') ≠ s(b, c))
    (hnot1 : s(a, d') ∉ σ ∪ ζ) (hnot2 : s(b, c) ∉ σ ∪ ζ) :
    let ζ' := (ζ \ {s(a, c), s(b, d')}) ∪ {s(a, d'), s(b, c)}
    ζ' ∈ ((switchComplex d).link σ).level k ∧ k - 2 ≤ (ζ ∩ ζ').card := by
  intro ζ'
  obtain ⟨hdisj_σζ, hreal_ζ⟩ := (mem_switchComplex_link_level_top_iff hd hk hσ ζ).mp hζ
  obtain ⟨hloop_ζ, hdeg_ζ⟩ := isRealizationEdgeSet_def (resDeg d σ) ζ ▸ hreal_ζ
  have hsub_rem : ({s(a, c), s(b, d')} : Finset (Sym2 V)) ⊆ ζ := by
    intro e he; rcases mem_insert.mp he with rfl | h2
    · exact he_rem1
    · exact mem_singleton.mp h2 ▸ he_rem2
  have hdisj_new : Disjoint (ζ \ {s(a, c), s(b, d')}) {s(a, d'), s(b, c)} := by
    rw [disjoint_right]
    intro e he hmem
    rcases mem_insert.mp he with rfl | h2
    · exact hnot1 (mem_union_right _ (mem_sdiff.mp hmem).1)
    · rw [mem_singleton.mp h2] at hmem
      exact hnot2 (mem_union_right _ (mem_sdiff.mp hmem).1)
  have hdeg_single : ∀ {p q : V}, p ≠ q → ∀ x : V,
      edgeSetDeg ({s(p, q)} : Finset (Sym2 V)) x =
        (if x = p then 1 else 0) + (if x = q then 1 else 0) := by
    intro p q hpq x
    rw [edgeSetDeg_def]
    by_cases hxp : x = p
    · subst hxp
      rw [filter_singleton, ite_eq_left (Sym2.mem_mk_left x q), card_singleton,
        ite_eq_left rfl, ite_eq_right hpq]
    by_cases hxq : x = q
    · subst hxq
      rw [filter_singleton, ite_eq_left (Sym2.mem_mk_right p x), card_singleton,
        ite_eq_right hxp, ite_eq_left rfl]
    have hnot : x ∉ s(p, q) := by simp [Sym2.mem_iff, hxp, hxq]
    rw [filter_singleton, ite_eq_right hnot, card_empty, ite_eq_right hxp, ite_eq_right hxq]
  have hdeg_pair_eq : ∀ x : V,
      edgeSetDeg ({s(a, c), s(b, d')} : Finset (Sym2 V)) x =
        edgeSetDeg ({s(a, d'), s(b, c)} : Finset (Sym2 V)) x := fun x ↦ by
    have hd1 : Disjoint ({s(a, c)} : Finset (Sym2 V)) {s(b, d')} :=
      disjoint_singleton.mpr hne_rem
    have hd2 : Disjoint ({s(a, d')} : Finset (Sym2 V)) {s(b, c)} :=
      disjoint_singleton.mpr hne_new
    rw [← singleton_union, ← singleton_union,
      edgeSetDeg_union_of_disjoint hd1, edgeSetDeg_union_of_disjoint hd2,
      hdeg_single hac, hdeg_single hbd, hdeg_single had, hdeg_single hbc]
    omega
  refine ⟨?_, ?_⟩
  · rw [mem_switchComplex_link_level_top_iff hd hk hσ]
    refine ⟨?_, ?_⟩
    · rw [disjoint_right]
      intro e he
      rcases mem_union.mp he with hold | hnew
      · exact disjoint_right.mp hdisj_σζ (mem_sdiff.mp hold).1
      · rcases mem_insert.mp hnew with rfl | h2
        · exact fun hc ↦ hnot1 (mem_union_left _ hc)
        · rw [mem_singleton.mp h2]; exact fun hc ↦ hnot2 (mem_union_left _ hc)
    · rw [isRealizationEdgeSet_def]
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [isLooplessEdgeSet_def]
        intro e he
        rcases mem_union.mp he with hold | hnew
        · exact (isLooplessEdgeSet_def ζ ▸ hloop_ζ) e (mem_sdiff.mp hold).1
        · rcases mem_insert.mp hnew with rfl | h2
          · exact Sym2.mk_isDiag_iff.not.mpr had
          · rw [mem_singleton.mp h2]; exact Sym2.mk_isDiag_iff.not.mpr hbc
      · have hpart_ζ : (ζ \ {s(a, c), s(b, d')}) ∪ {s(a, c), s(b, d')} = ζ :=
          sdiff_union_of_subset hsub_rem
        have hdeg_split := edgeSetDeg_union_of_disjoint
          (sdiff_disjoint : Disjoint (ζ \ {s(a, c), s(b, d')}) {s(a, c), s(b, d')}) x
        rw [hpart_ζ] at hdeg_split
        rw [edgeSetDeg_union_of_disjoint hdisj_new, ← hdeg_pair_eq x, ← hdeg_split, hdeg_ζ x]
  · have hsub_inter : ζ \ {s(a, c), s(b, d')} ⊆ ζ ∩ ζ' :=
      subset_inter sdiff_subset subset_union_left
    have hζcard : ζ.card = k := (((switchComplex d).link σ).mem_level_iff k ζ).mp hζ |>.2
    have hcard_sdiff : (ζ \ {s(a, c), s(b, d')}).card = k - 2 := by
      rw [card_sdiff_of_subset hsub_rem, hζcard, card_pair hne_rem]
    exact hcard_sdiff ▸ card_le_card hsub_inter

private lemma exists_disjoint_aux_edge {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hkΔ : 15 * maxDegree d ^ 2 < k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (η η' : ((switchComplex d).link σ).Level k)
    {S₅ : Finset V} (hS5 : S₅.card ≤ 5) :
    let U := σ ∪ η.1 ∪ η'.1
    let B := S₅.biUnion (fun x ↦ insert x (univ.filter (fun y ↦ s(x, y) ∈ U)))
    ∃ v' w' : V, v' ≠ w' ∧ s(v', w') ∈ η.1 ∧ v' ∉ B ∧ w' ∉ B := by
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  obtain ⟨_, hreal_η⟩ := (mem_switchComplex_link_level_top_iff hd hk hσ η.1).mp η.2
  obtain ⟨hloop_η, hdeg_η⟩ := isRealizationEdgeSet_def (resDeg d σ) η.1 ▸ hreal_η
  have hηcard : η.1.card = k := (((switchComplex d).link σ).mem_level_iff k η.1).mp η.2 |>.2
  have hη'card : η'.1.card = k := (((switchComplex d).link σ).mem_level_iff k η'.1).mp η'.2 |>.2
  let U := σ ∪ η.1 ∪ η'.1
  let B : Finset V := S₅.biUnion (fun x ↦ insert x (univ.filter (fun y ↦ s(x, y) ∈ U)))
  have hreal_ση : IsRealizationEdgeSet d (σ ∪ η.1) := by
    have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
    have hσcard := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.2
    obtain ⟨hdisj, hunion, _⟩ := (SimplicialComplex.mem_link_level_iff hσX k η.1).mp η.2
    exact (mem_switchComplex_level_top_iff hd _).mp (((switchComplex d).mem_level_iff _ _).mpr
      ⟨hunion, by rw [card_union_of_disjoint hdisj, hσcard, hηcard, Nat.sub_add_cancel hk]⟩)
  have hreal_ση' : IsRealizationEdgeSet d (σ ∪ η'.1) := by
    have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
    have hσcard := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.2
    obtain ⟨hdisj, hunion, _⟩ := (SimplicialComplex.mem_link_level_iff hσX k η'.1).mp η'.2
    exact (mem_switchComplex_level_top_iff hd _).mp (((switchComplex d).mem_level_iff _ _).mpr
      ⟨hunion, by rw [card_union_of_disjoint hdisj, hσcard, hη'card, Nat.sub_add_cancel hk]⟩)
  have hB_card : B.card ≤ 5 * (2 * maxDegree d + 1) := by
    have hnb : ∀ x ∈ S₅,
        (insert x (univ.filter (fun y : V ↦ s(x, y) ∈ U))).card ≤ 2 * maxDegree d + 1 := by
      intro x _
      have hsub_u : univ.filter (fun y : V ↦ s(x, y) ∈ U) ⊆
          univ.filter (fun y : V ↦ s(x, y) ∈ σ ∪ η.1) ∪
            univ.filter (fun y : V ↦ s(x, y) ∈ σ ∪ η'.1) := by
        intro y hy
        have hm := (mem_filter.mp hy).2
        dsimp [U] at hm
        rcases mem_union.mp hm with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, mem_union_right _ h2⟩)
      have hdeg_le : ∀ {F : Finset (Sym2 V)}, IsRealizationEdgeSet d F →
          (univ.filter (fun y : V ↦ s(x, y) ∈ F)).card ≤ maxDegree d := by
        intro F hF
        have hinj : (univ.filter (fun y : V ↦ s(x, y) ∈ F)).card ≤
            (F.filter (fun e ↦ x ∈ e)).card :=
          card_le_card_of_injOn (fun y ↦ s(x, y))
            (fun y hy ↦ mem_filter.mpr ⟨(mem_filter.mp hy).2, Sym2.mem_mk_left x y⟩)
            (fun y₁ _ y₂ _ heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
        exact hinj.trans
          ((edgeSetDeg_def F x ▸ (isRealizationEdgeSet_def d F ▸ hF).2 x).trans_le
            (le_maxDegree d x))
      have hc := (card_insert_le x _).trans (Nat.add_le_add_right
        ((card_le_card hsub_u).trans ((card_union_le _ _).trans
          (Nat.add_le_add (hdeg_le hreal_ση) (hdeg_le hreal_ση')))) 1)
      omega
    calc B.card ≤ ∑ x ∈ S₅, (insert x (univ.filter (fun y ↦ s(x, y) ∈ U))).card := card_biUnion_le
      _ ≤ ∑ _x ∈ S₅, (2 * maxDegree d + 1) := sum_le_sum hnb
      _ = S₅.card * (2 * maxDegree d + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ 5 * (2 * maxDegree d + 1) := Nat.mul_le_mul_right _ hS5
  let Meet := η.1.filter (fun e ↦ ∃ b ∈ B, b ∈ e)
  have hMeet_lt : Meet.card < η.1.card := by
    have hcov : Meet ⊆ B.biUnion (fun b ↦ η.1.filter (fun e ↦ b ∈ e)) := by
      intro e he
      obtain ⟨he_η, b, hbB, hbe⟩ := mem_filter.mp he
      exact mem_biUnion.mpr ⟨b, hbB, mem_filter.mpr ⟨he_η, hbe⟩⟩
    have hle : Meet.card ≤ 15 * maxDegree d ^ 2 := by
      calc Meet.card ≤ (B.biUnion (fun b ↦ η.1.filter (fun e ↦ b ∈ e))).card := card_le_card hcov
        _ ≤ ∑ b ∈ B, (η.1.filter (fun e ↦ b ∈ e)).card := card_biUnion_le
        _ ≤ ∑ _b ∈ B, maxDegree d := sum_le_sum fun b _ ↦ by
            rw [← edgeSetDeg_def, hdeg_η b]; exact resDeg_le_maxDegree d σ b
        _ = B.card * maxDegree d := by rw [sum_const, smul_eq_mul]
        _ ≤ 5 * (2 * maxDegree d + 1) * maxDegree d := Nat.mul_le_mul_right _ hB_card
        _ ≤ 15 * maxDegree d ^ 2 := by nlinarith
    rw [hηcard]; exact lt_of_le_of_lt hle hkΔ
  obtain ⟨e_aux, he⟩ := sdiff_nonempty.mpr (fun hsub ↦ not_le_of_gt hMeet_lt (card_le_card hsub))
  obtain ⟨he_aux_η, hnotM⟩ := mem_sdiff.mp he
  have hdisj_B : ∀ b ∈ B, b ∉ e_aux := fun b hb hbe ↦ hnotM (mem_filter.mpr ⟨he_aux_η, b, hb, hbe⟩)
  induction e_aux using Sym2.ind with
  | _ v' w' =>
    refine ⟨v', w',
      Sym2.mk_isDiag_iff.not.mp ((isLooplessEdgeSet_def η.1 ▸ hloop_η) _ he_aux_η),
      he_aux_η,
      fun hb ↦ hdisj_B v' hb (Sym2.mem_mk_left v' w'),
      fun hb ↦ hdisj_B w' hb (Sym2.mem_mk_right v' w')⟩

/-- Auxiliary-edge overlap increment step (`v4.tex:1199-1246`):
for any two distinct completions $\eta \ne \eta'$ in $\mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)$ when
$15 \Delta^2 < k \le m$, there exist $\eta_1, \eta_2, \eta_3 \in
\mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)$ such that each consecutive step in $\eta \to \eta_1 \to
\eta_2$ and $\eta_3 \to \eta'$ changes at most $2$ edges, while $|\eta_2 \cap \eta_3| \ge
|\eta \cap \eta'| + 1$. -/
theorem overlap_increment_step {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hkΔ : 15 * maxDegree d ^ 2 < k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {η η' : ((switchComplex d).link σ).Level k} (hne : η ≠ η') :
    ∃ η₁ η₂ η₃ : ((switchComplex d).link σ).Level k,
      k - 2 ≤ (η.1 ∩ η₁.1).card ∧
      k - 2 ≤ (η₁.1 ∩ η₂.1).card ∧
      k - 2 ≤ (η₃.1 ∩ η'.1).card ∧
      (η.1 ∩ η'.1).card + 1 ≤ (η₂.1 ∩ η₃.1).card := by
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  obtain ⟨_, hreal_η⟩ := (mem_switchComplex_link_level_top_iff hd hk hσ η.1).mp η.2
  obtain ⟨hdisj_ση', hreal_η'⟩ := (mem_switchComplex_link_level_top_iff hd hk hσ η'.1).mp η'.2
  obtain ⟨hloop_η, hdeg_η⟩ := isRealizationEdgeSet_def (resDeg d σ) η.1 ▸ hreal_η
  obtain ⟨hloop_η', hdeg_η'⟩ := isRealizationEdgeSet_def (resDeg d σ) η'.1 ▸ hreal_η'
  have hηcard : η.1.card = k := (((switchComplex d).link σ).mem_level_iff k η.1).mp η.2 |>.2
  have hη'card : η'.1.card = k := (((switchComplex d).link σ).mem_level_iff k η'.1).mp η'.2 |>.2
  have hdeg_sdiff : ∀ z' : V, edgeSetDeg (η.1 \ η'.1) z' = edgeSetDeg (η'.1 \ η.1) z' := by
    intro z'
    have h1 : (η.1 ∩ η'.1) ∪ (η.1 \ η'.1) = η.1 := by ext e; simp
    have h2 : (η.1 ∩ η'.1) ∪ (η'.1 \ η.1) = η'.1 := by ext e; simp; tauto
    have hd1 := edgeSetDeg_union_of_disjoint
      (disjoint_inf_sdiff : Disjoint (η.1 ∩ η'.1) (η.1 \ η'.1)) z'
    have hd2 := edgeSetDeg_union_of_disjoint
      (inter_comm η.1 η'.1 ▸ (disjoint_inf_sdiff : Disjoint (η'.1 ∩ η.1) (η'.1 \ η.1))) z'
    rw [h1, hdeg_η z'] at hd1
    rw [h2, hdeg_η' z'] at hd2
    omega
  have hsdiff_ne : (η'.1 \ η.1).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    exact hne (Subtype.ext (eq_of_subset_of_card_le hemp (by rw [hηcard, hη'card])).symm)
  obtain ⟨e₀, he₀⟩ := hsdiff_ne
  have he₀_nd : ¬ e₀.IsDiag :=
    (isLooplessEdgeSet_def η'.1 ▸ hloop_η') e₀ (mem_sdiff.mp he₀).1
  obtain ⟨v, w, rfl, hvw⟩ : ∃ v w : V, s(v, w) = e₀ ∧ v ≠ w := by
    induction e₀ using Sym2.ind with
    | _ v w => exact ⟨v, w, rfl, Sym2.mk_isDiag_iff.not.mp he₀_nd⟩
  have hex_inc : ∀ {F : Finset (Sym2 V)}, IsLooplessEdgeSet F → ∀ x : V,
      0 < edgeSetDeg F x → ∃ y : V, x ≠ y ∧ s(x, y) ∈ F := by
    intro F hF x hpos
    rw [edgeSetDeg_def] at hpos
    obtain ⟨e, he⟩ := card_pos.mp hpos
    obtain ⟨heF, hxe⟩ := mem_filter.mp he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    exact ⟨y, Sym2.mk_isDiag_iff.not.mp ((isLooplessEdgeSet_def F ▸ hF) _ heF), heF⟩
  have hloop_d1 : IsLooplessEdgeSet (η.1 \ η'.1) := isLooplessEdgeSet_subset hloop_η sdiff_subset
  have hloop_d2 : IsLooplessEdgeSet (η'.1 \ η.1) := isLooplessEdgeSet_subset hloop_η' sdiff_subset
  have hpos_v : 0 < edgeSetDeg (η.1 \ η'.1) v := by
    rw [hdeg_sdiff v, edgeSetDeg_def]
    exact card_pos.mpr ⟨s(v, w), mem_filter.mpr ⟨he₀, Sym2.mem_mk_left v w⟩⟩
  obtain ⟨u, hvu_ne, huv_in⟩ := hex_inc hloop_d1 v hpos_v
  rw [Sym2.eq_swap] at huv_in
  have huv_ne : u ≠ v := hvu_ne.symm
  have hpos_w : 0 < edgeSetDeg (η.1 \ η'.1) w := by
    rw [hdeg_sdiff w, edgeSetDeg_def]
    exact card_pos.mpr ⟨s(v, w), mem_filter.mpr ⟨he₀, Sym2.mem_mk_right v w⟩⟩
  obtain ⟨z, hwz_ne, hwz_in⟩ := hex_inc hloop_d1 w hpos_w
  have hpos_u : 0 < edgeSetDeg (η'.1 \ η.1) u := by
    rw [← hdeg_sdiff u, edgeSetDeg_def]
    exact card_pos.mpr ⟨s(u, v), mem_filter.mpr ⟨huv_in, Sym2.mem_mk_left u v⟩⟩
  obtain ⟨u', huu'_ne, huu'_in⟩ := hex_inc hloop_d2 u hpos_u
  have huw_ne : u ≠ w := fun h ↦ (mem_sdiff.mp huv_in).2
    (by rw [h, Sym2.eq_swap]; exact (mem_sdiff.mp he₀).1)
  have hzv_ne : z ≠ v := fun h ↦ (mem_sdiff.mp hwz_in).2
    (by rw [h, Sym2.eq_swap]; exact (mem_sdiff.mp he₀).1)
  have huv_ne_wz : s(u, v) ≠ s(w, z) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact huw_ne rfl
    · exact hvw rfl
  have huu'_ne_vw : s(u, u') ≠ s(v, w) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact huv_ne rfl
    · exact huw_ne rfl
  let U := σ ∪ η.1 ∪ η'.1
  let S₅ : Finset V := {u, v, w, z, u'}
  let B : Finset V := S₅.biUnion (fun x ↦ insert x (univ.filter (fun y ↦ s(x, y) ∈ U)))
  have hS5_card : S₅.card ≤ 5 := by
    dsimp [S₅]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)) _)) _)
  obtain ⟨v', w', hv'w', he_aux_η, hv'_notB, hw'_notB⟩ :=
    exists_disjoint_aux_edge hd hkΔ hk hσ η η' hS5_card
  have hmem_B_of_S5 : ∀ x ∈ S₅, x ∈ B := fun x hx ↦
    mem_biUnion.mpr ⟨x, hx, mem_insert_self _ _⟩
  have hnot_U_of_S5 : ∀ x ∈ S₅, ∀ y : V, y ∉ B → x ≠ y ∧ s(x, y) ∉ U := fun x hx y hy ↦
    ⟨fun hxy ↦ hy (hxy ▸ hmem_B_of_S5 x hx),
     fun hin ↦ hy (mem_biUnion.mpr ⟨x, hx, mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hin⟩)⟩)⟩
  have hu_S5 : u ∈ S₅ := by simp [S₅]
  have hv_S5 : v ∈ S₅ := by simp [S₅]
  have hw_S5 : w ∈ S₅ := by simp [S₅]
  have hz_S5 : z ∈ S₅ := by simp [S₅]
  have hu'_S5 : u' ∈ S₅ := by simp [S₅]
  have hne_S5_aux : ∀ {x₁ x₂ y₁ y₂ : V}, x₁ ∈ S₅ → x₂ ∈ S₅ → y₁ ∈ S₅ → y₂ ∉ B →
      s(x₁, x₂) ≠ s(y₁, y₂) := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₂ _ hy₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hy₂ (hmem_B_of_S5 x₂ hx₂)
    · exact hy₂ (hmem_B_of_S5 x₁ hx₁)
  have hnot_uv'_U : u ≠ v' ∧ s(u, v') ∉ U := hnot_U_of_S5 u hu_S5 v' hv'_notB
  have hnot_vw'_U : v ≠ w' ∧ s(v, w') ∉ U := hnot_U_of_S5 v hv_S5 w' hw'_notB
  have hnot_zw'_U : z ≠ w' ∧ s(z, w') ∉ U := hnot_U_of_S5 z hz_S5 w' hw'_notB
  have hnot_u'w'_U : u' ≠ w' ∧ s(u', w') ∉ U := hnot_U_of_S5 u' hu'_S5 w' hw'_notB
  have hne_uv_w'v' : s(u, v) ≠ s(w', v') := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hw'_notB (hmem_B_of_S5 _ hu_S5)
    · exact hw'_notB (hmem_B_of_S5 _ hv_S5)
  have hne_uv'_w'v : s(u, v') ≠ s(w', v) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hw'_notB (hmem_B_of_S5 _ hu_S5)
    · exact hv'w' rfl
  have hsw1 := two_switch_mem_link hd hk hσ η.2 huv_ne hv'w'.symm
    hnot_uv'_U.1 hnot_vw'_U.1.symm
    (mem_sdiff.mp huv_in).1 (Sym2.eq_swap ▸ he_aux_η) hne_uv_w'v' hne_uv'_w'v
    (fun hc ↦ hnot_uv'_U.2 (mem_union_left _ hc))
    (fun hc ↦ hnot_vw'_U.2 (mem_union_left _ (Sym2.eq_swap ▸ hc)))
  set η₁_set := (η.1 \ {s(u, v), s(w', v')}) ∪ {s(u, v'), s(w', v)}
  let η₁ : ((switchComplex d).link σ).Level k := ⟨η₁_set, hsw1.1⟩
  have hw'v_in_η₁ : s(v, w') ∈ η₁_set := by
    rw [Sym2.eq_swap]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  have hzw_in_η₁ : s(z, w) ∈ η₁_set := by
    refine mem_union_left _ (mem_sdiff.mpr ⟨Sym2.eq_swap ▸ (mem_sdiff.mp hwz_in).1, ?_⟩)
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h ↦ huv_ne_wz (by rw [Sym2.eq_swap (a := w), ← h]), fun h ↦ ?_⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hw'_notB (hmem_B_of_S5 _ hz_S5)
    · exact hw'_notB (hmem_B_of_S5 _ hw_S5)
  have hne_vw'_zw : s(v, w') ≠ s(z, w) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact hw'_notB (hmem_B_of_S5 _ (by assumption))
  have hne_vw_zw' : s(v, w) ≠ s(z, w') := hne_S5_aux hv_S5 hw_S5 hz_S5 hw'_notB
  have hvw_not_η₁ : s(v, w) ∉ σ ∪ η₁_set := by
    intro hm
    rcases mem_union.mp hm with hσ_in | hη₁_in
    · exact disjoint_right.mp hdisj_ση' (mem_sdiff.mp he₀).1 hσ_in
    · rcases mem_union.mp hη₁_in with hold | hnew
      · exact (mem_sdiff.mp he₀).2 (mem_sdiff.mp hold).1
      · rcases mem_insert.mp hnew with h1 | h2
        · exact hne_S5_aux hv_S5 hw_S5 hu_S5 hv'_notB h1
        · exact hne_S5_aux hw_S5 hv_S5 hv_S5 hw'_notB (by
            rw [Sym2.eq_swap (a := w), mem_singleton.mp h2, Sym2.eq_swap])
  have hzw'_not_η₁ : s(z, w') ∉ σ ∪ η₁_set := by
    intro hm
    rcases mem_union.mp hm with hσ_in | hη₁_in
    · exact hnot_zw'_U.2 (mem_union_left _ (mem_union_left _ hσ_in))
    · rcases mem_union.mp hη₁_in with hold | hnew
      · exact hnot_zw'_U.2 (mem_union_left _ (mem_union_right _ (mem_sdiff.mp hold).1))
      · rcases mem_insert.mp hnew with h1 | h2
        · rcases Sym2.eq_iff.mp h1 with ⟨_, hv'w'0⟩ | ⟨hzv', _⟩
          · exact hv'w' hv'w'0.symm
          · exact hv'_notB (hzv' ▸ hmem_B_of_S5 _ hz_S5)
        · rcases Sym2.eq_iff.mp (mem_singleton.mp h2) with ⟨hzw', _⟩ | ⟨hzv, _⟩
          · exact hw'_notB (hzw' ▸ hmem_B_of_S5 _ hz_S5)
          · exact hzv_ne hzv
  have hsw2 := two_switch_mem_link hd hk hσ hsw1.1
    hnot_vw'_U.1 hwz_ne.symm hvw hnot_zw'_U.1
    hw'v_in_η₁ hzw_in_η₁ hne_vw'_zw hne_vw_zw' hvw_not_η₁ hzw'_not_η₁
  set η₂_set := (η₁_set \ {s(v, w'), s(z, w)}) ∪ {s(v, w), s(z, w')}
  let η₂ : ((switchComplex d).link σ).Level k := ⟨η₂_set, hsw2.1⟩
  have hkeep_η₂ : ∀ e ∈ η.1,
      e ≠ s(u, v) → e ≠ s(w, z) → e ≠ s(v', w') → e ∈ η₂_set := by
    intro e he h1 h2 h3
    have hin1 : e ∈ η₁_set := mem_union_left _ (mem_sdiff.mpr ⟨he, by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨h1, fun hc ↦ h3 (by rwa [Sym2.eq_swap] at hc)⟩⟩)
    refine mem_union_left _ (mem_sdiff.mpr ⟨hin1, ?_⟩)
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun hc ↦ hnot_vw'_U.2 (mem_union_left _ (mem_union_right _ (hc ▸ he))),
      fun hc ↦ h2 (by rwa [Sym2.eq_swap] at hc)⟩
  have hvw_in_η₂ : s(v, w) ∈ η₂_set := mem_union_right _ (mem_insert_self _ _)
  have huv'_in_η₂ : s(u, v') ∈ η₂_set := by
    refine mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ (mem_insert_self _ _), ?_⟩)
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun hc ↦ ?_, fun hc ↦ (hne_S5_aux hz_S5 hw_S5 hu_S5 hv'_notB hc.symm)⟩
    rcases Sym2.eq_iff.mp hc with ⟨_, hv'w'0⟩ | ⟨huw', _⟩
    · exact hv'w' hv'w'0
    · exact hw'_notB (huw' ▸ hmem_B_of_S5 _ hu_S5)
  by_cases haux_η' : s(v', w') ∈ η'.1
  · have hne_uu'_w'v' : s(u, u') ≠ s(w', v') := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hw'_notB (hmem_B_of_S5 _ hu_S5)
      · exact hw'_notB (hmem_B_of_S5 _ hu'_S5)
    have hne_uv'_w'u' : s(u, v') ≠ s(w', u') := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hw'_notB (hmem_B_of_S5 _ hu_S5)
      · exact hv'w' rfl
    have huv'_not_η' : s(u, v') ∉ σ ∪ η'.1 := fun hc ↦
      hnot_uv'_U.2 (by
        rcases mem_union.mp hc with h1 | h2
        · exact mem_union_left _ (mem_union_left _ h1)
        · exact mem_union_right _ h2)
    have hw'u'_not_η' : s(w', u') ∉ σ ∪ η'.1 := fun hc ↦
      hnot_u'w'_U.2 (by
        rw [Sym2.eq_swap] at hc
        rcases mem_union.mp hc with h1 | h2
        · exact mem_union_left _ (mem_union_left _ h1)
        · exact mem_union_right _ h2)
    have hsw3 := two_switch_mem_link hd hk hσ η'.2 huu'_ne hv'w'.symm
      hnot_uv'_U.1 hnot_u'w'_U.1.symm
      (mem_sdiff.mp huu'_in).1 (Sym2.eq_swap ▸ haux_η') hne_uu'_w'v' hne_uv'_w'u'
      huv'_not_η' hw'u'_not_η'
    set η₃_set := (η'.1 \ {s(u, u'), s(w', v')}) ∪ {s(u, v'), s(w', u')}
    let η₃ : ((switchComplex d).link σ).Level k := ⟨η₃_set, hsw3.1⟩
    have h3_inter : k - 2 ≤ (η₃.1 ∩ η'.1).card := by
      rw [inter_comm]; exact hsw3.2
    refine ⟨η₁, η₂, η₃, hsw1.2, hsw2.2, h3_inter, ?_⟩
    have hne_vw_w'v' : s(v, w) ≠ s(w', v') := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hw'_notB (hmem_B_of_S5 _ hv_S5)
      · exact hw'_notB (hmem_B_of_S5 _ hw_S5)
    have hsub_gain :
        ((η.1 ∩ η'.1).erase s(v', w')) ∪ {s(v, w), s(u, v')} ⊆ η₂_set ∩ η₃_set := by
      intro e he
      rcases mem_union.mp he with hold | hnew
      · obtain ⟨hne_aux, hin_inter⟩ := mem_erase.mp hold
        obtain ⟨hin_η, hin_η'⟩ := mem_inter.mp hin_inter
        refine mem_inter.mpr ⟨hkeep_η₂ e hin_η
          (fun h ↦ (mem_sdiff.mp huv_in).2 (h ▸ hin_η'))
          (fun h ↦ (mem_sdiff.mp hwz_in).2 (h ▸ hin_η')) hne_aux, ?_⟩
        refine mem_union_left _ (mem_sdiff.mpr ⟨hin_η', ?_⟩)
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ (mem_sdiff.mp huu'_in).2 (h ▸ hin_η),
          fun h ↦ hne_aux (by rwa [Sym2.eq_swap] at h)⟩
      · rcases mem_insert.mp hnew with rfl | h2
        · refine mem_inter.mpr ⟨hvw_in_η₂,
            mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp he₀).1, ?_⟩)⟩
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨huu'_ne_vw.symm, hne_vw_w'v'⟩
        · rw [mem_singleton.mp h2]
          exact mem_inter.mpr ⟨huv'_in_η₂, mem_union_right _ (mem_insert_self _ _)⟩
    have hdisj_gain : Disjoint ((η.1 ∩ η'.1).erase s(v', w')) {s(v, w), s(u, v')} := by
      rw [disjoint_right]
      intro e he hmem
      have hin_η := (mem_inter.mp (mem_erase.mp hmem).2).1
      rcases mem_insert.mp he with rfl | h2
      · exact (mem_sdiff.mp he₀).2 hin_η
      · rw [mem_singleton.mp h2] at hin_η
        exact hnot_uv'_U.2 (mem_union_left _ (mem_union_right _ hin_η))
    have hc_gain := card_le_card hsub_gain
    rw [card_union_of_disjoint hdisj_gain,
      card_erase_of_mem (mem_inter.mpr ⟨he_aux_η, haux_η'⟩),
      card_pair (hne_S5_aux hv_S5 hw_S5 hu_S5 hv'_notB)] at hc_gain
    have hpos_inter : 1 ≤ (η.1 ∩ η'.1).card :=
      card_pos.mpr ⟨s(v', w'), mem_inter.mpr ⟨he_aux_η, haux_η'⟩⟩
    change (η.1 ∩ η'.1).card + 1 ≤ (η₂_set ∩ η₃_set).card
    omega
  · refine ⟨η₁, η₂, η', hsw1.2, hsw2.2, ?_, ?_⟩
    · rw [inter_self, hη'card]; omega
    · have hsub_gain : insert s(v, w) (η.1 ∩ η'.1) ⊆ η₂_set ∩ η'.1 := by
        intro e he
        rcases mem_insert.mp he with rfl | hold
        · exact mem_inter.mpr ⟨hvw_in_η₂, (mem_sdiff.mp he₀).1⟩
        · obtain ⟨hin_η, hin_η'⟩ := mem_inter.mp hold
          exact mem_inter.mpr ⟨hkeep_η₂ e hin_η
            (fun h ↦ (mem_sdiff.mp huv_in).2 (h ▸ hin_η'))
            (fun h ↦ (mem_sdiff.mp hwz_in).2 (h ▸ hin_η'))
            (fun h ↦ haux_η' (h ▸ hin_η')), hin_η'⟩
      have hnot_in : s(v, w) ∉ η.1 ∩ η'.1 := fun hm ↦
        (mem_sdiff.mp he₀).2 (mem_inter.mp hm).1
      have hc := card_le_card hsub_gain
      rwa [card_insert_of_notMem hnot_in] at hc

/-- Existence of a two-switch walk of length $3k$ between any two completions in
$\mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)$ when $15 \Delta^2 < k \le m$ (`v4.tex:1247`). -/
theorem exists_two_switch_walk {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hkΔ : 15 * maxDegree d ^ 2 < k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (η η' : ((switchComplex d).link σ).Level k) :
    ∃ w : ℕ → ((switchComplex d).link σ).Level k,
      w 0 = η ∧ w (3 * k) = η' ∧
      ∀ i < 3 * k, k - 2 ≤ ((w i).1 ∩ (w (i + 1)).1).card := by
  suffices ∀ (r : ℕ) (a b : ((switchComplex d).link σ).Level k),
      k - (a.1 ∩ b.1).card ≤ r →
      ∃ w : ℕ → ((switchComplex d).link σ).Level k,
        w 0 = a ∧ w (3 * r) = b ∧
        ∀ i < 3 * r, k - 2 ≤ ((w i).1 ∩ (w (i + 1)).1).card from
    this k η η' (Nat.sub_le _ _)
  intro r
  induction r with
  | zero =>
    intro a b h0
    have hacard : a.1.card = k := (((switchComplex d).link σ).mem_level_iff k a.1).mp a.2 |>.2
    have hbcard : b.1.card = k := (((switchComplex d).link σ).mem_level_iff k b.1).mp b.2 |>.2
    have hab : a = b := by
      apply Subtype.ext
      have hge : k ≤ (a.1 ∩ b.1).card := by omega
      have heq1 : a.1 ∩ b.1 = a.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
      have heq2 : a.1 ∩ b.1 = b.1 := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact heq1.symm.trans heq2
    exact ⟨fun _ ↦ a, rfl, hab, fun i hi ↦ by omega⟩
  | succ r ih =>
    intro a b hle
    by_cases hab : a = b
    · subst hab
      have hacard : a.1.card = k := (((switchComplex d).link σ).mem_level_iff k a.1).mp a.2 |>.2
      exact ⟨fun _ ↦ a, rfl, rfl, fun _ _ ↦ by rw [inter_self, hacard]; omega⟩
    · obtain ⟨η₁, η₂, η₃, h01, h12, h3b, hinc⟩ :=
        overlap_increment_step hd hkΔ hk hσ hab
      obtain ⟨w₀, hw₀_0, hw₀_end, hw₀_step⟩ := ih η₂ η₃ (by omega)
      let w : ℕ → ((switchComplex d).link σ).Level k := fun n ↦
        if n = 0 then a
        else if n = 1 then η₁
        else if n ≤ 3 * r + 2 then w₀ (n - 2)
        else b
      refine ⟨w, by simp [w], by simp [w]; omega, fun i hi ↦ ?_⟩
      by_cases hi0 : i = 0
      · subst hi0; simp [w, h01]
      by_cases hi1 : i = 1
      · subst hi1; simp [w, hw₀_0, h12]
      by_cases hi_mid : i + 1 ≤ 3 * r + 2
      · have hi_le : i ≤ 3 * r + 2 := by omega
        have hw_i : w i = w₀ (i - 2) := by
          dsimp [w]; rw [ite_eq_right hi0, ite_eq_right hi1, ite_eq_left hi_le]
        have hw_i1 : w (i + 1) = w₀ (i - 2 + 1) := by
          have h2 : i + 1 ≠ 1 := by omega
          have hsub : i + 1 - 2 = i - 2 + 1 := by omega
          dsimp [w]; rw [ite_eq_right h2, ite_eq_left hi_mid, hsub]
        rw [hw_i, hw_i1]
        exact hw₀_step (i - 2) (by omega)
      · have hi_eq : i = 3 * r + 2 := by omega
        subst hi_eq
        have hw_i : w (3 * r + 2) = η₃ := by
          have h3 : 3 * r + 2 ≤ 3 * r + 2 := le_rfl
          dsimp [w]; rw [ite_eq_left h3, Nat.add_sub_cancel, hw₀_end]
        have hw_i1 : w (3 * r + 2 + 1) = b := by
          have h3 : ¬ (3 * r + 2 + 1 ≤ 3 * r + 2) := by omega
          dsimp [w]; rw [ite_eq_right h3]
        rw [hw_i, hw_i1]; exact h3b

/-- Explicit finite-comparison constant $C_j \ge 1$ depending only on the deletion size $j$
(`v4.tex:1194, 1282`). -/
noncomputable def finiteCompConst (j : ℕ) : ℝ :=
  27 * (j : ℝ) ^ 2 * (Nat.choose j 2 : ℝ) * (Fintype.card (Pairing (Fin (2 * j))) : ℝ) + 1

theorem one_le_finiteCompConst (j : ℕ) : 1 ≤ finiteCompConst j := by
  unfold finiteCompConst
  have : 0 ≤ 27 * (j : ℝ) ^ 2 * (Nat.choose j 2 : ℝ) *
      (Fintype.card (Pairing (Fin (2 * j))) : ℝ) := by positivity
  linarith

/-- Local completion variance comparison:
for $15 \Delta^2 < k \le m$ and $\sigma \in \mathcal{R}_{\mathbf{d}}(m - k)$,
$$\mathrm{Var}_{\eta \sim \pi_k^\sigma}(g(\eta)) \le
C_k \, \mathcal{E}_{\mathbf{P}_2^{(\sigma)}}(g, g).$$ -/
theorem finite_local_variance {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hkΔ : 15 * maxDegree d ^ 2 < k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (g : ((switchComplex d).link σ).Level k → ℝ) :
    probVar (((switchComplex d).link σ).faceProb k k) g ≤
      finiteCompConst k *
        dirichletEnergy (((switchComplex d).link σ).faceProb k k)
          (((switchComplex d).link σ).downUpWalk k 2) g := by
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  have hk2 : 2 ≤ k := by nlinarith
  revert g
  set Y := (switchComplex d).link σ
  intro g
  have hY : Y.IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
      hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  have hπk_prob := Y.isProbDist_faceProb hY le_rfl
  have hL_pos : 0 < (Y.level k).card :=
    card_pos.mpr (SimplicialComplex.level_nonempty_of_isPureOfDim hY le_rfl)
  have hL_le := card_switchComplex_link_top_le hd hk hσ
  set E := dirichletEnergy (Y.faceProb k k) (Y.downUpWalk k 2) g
  have hE_nn : 0 ≤ E :=
    dirichletEnergy_nonneg hπk_prob.nonneg (Y.isStochasticMatrix_downUpWalk hY hk2).nonneg g
  have hpair_sq : ∀ η η' : Y.Level k,
      (g η - g η') ^ 2 ≤
        54 * (k : ℝ) ^ 2 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ) * E := by
    intro η η'
    obtain ⟨w, hw0, hwend, hwstep⟩ := exists_two_switch_walk hd hkΔ hk hσ η η'
    have htele : g η' - g η = ∑ i ∈ range (3 * k), (g (w (i + 1)) - g (w i)) := by
      rw [← hw0, ← hwend]
      exact (sum_range_sub (fun i ↦ g (w i)) (3 * k)).symm
    have hcs := sq_sum_le_card_mul_sum_sq (range (3 * k))
      (fun i ↦ g (w (i + 1)) - g (w i))
    rw [card_range, Nat.cast_mul, Nat.cast_ofNat] at hcs
    -- Bound each step (g (w (i+1)) - g (w i))^2 ≤ 6 * C(k, 2) * |Y.level k| * E
    have hstep_sq : ∀ i ∈ range (3 * k),
        (g (w (i + 1)) - g (w i)) ^ 2 ≤
          6 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ) * E := by
      intro i hi
      have hp_ge := downUpWalk_two_ge_of_card_inter hd hk2 hk hσ (hwstep i (mem_range.mp hi))
      -- Single term (w i, w (i+1)) in dirichletEnergy
      have hsingle_E :
          (1 / 2 : ℝ) *
            (Y.faceProb k k (w i) * Y.downUpWalk k 2 (w i) (w (i + 1)) *
              (g (w i) - g (w (i + 1))) ^ 2) ≤ E := by
        dsimp [E]; rw [dirichletEnergy_def]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h1 :
            Y.faceProb k k (w i) * Y.downUpWalk k 2 (w i) (w (i + 1)) *
              (g (w i) - g (w (i + 1))) ^ 2 ≤
            ∑ τ : Y.Level k,
              Y.faceProb k k (w i) * Y.downUpWalk k 2 (w i) τ * (g (w i) - g τ) ^ 2 :=
          single_le_sum
            (f := fun τ ↦ Y.faceProb k k (w i) * Y.downUpWalk k 2 (w i) τ * (g (w i) - g τ) ^ 2)
            (fun τ _ ↦ mul_nonneg
              (mul_nonneg (hπk_prob.nonneg _) ((Y.isStochasticMatrix_downUpWalk hY hk2).nonneg _ _))
              (sq_nonneg _)) (mem_univ (w (i + 1)))
        exact h1.trans (single_le_sum
          (f := fun a ↦ ∑ b : Y.Level k,
            Y.faceProb k k a * Y.downUpWalk k 2 a b * (g a - g b) ^ 2)
          (fun a _ ↦ sum_nonneg fun b _ ↦ mul_nonneg
            (mul_nonneg (hπk_prob.nonneg _) ((Y.isStochasticMatrix_downUpWalk hY hk2).nonneg _ _))
            (sq_nonneg _)) (mem_univ (w i)))
      rw [Y.faceProb_top k (w i)] at hsingle_E
      have hch_pos : 0 < (Nat.choose k 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk2)
      have hL_ne : ((Y.level k).card : ℝ) ≠ 0 := by positivity
      have hlow_term :
          (1 / (6 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ))) *
            (g (w (i + 1)) - g (w i)) ^ 2 ≤ E := by
        refine le_trans ?_ hsingle_E
        have hsub_symm : (g (w (i + 1)) - g (w i)) ^ 2 = (g (w i) - g (w (i + 1))) ^ 2 := by ring
        rw [hsub_symm]
        have hcoef :
            1 / (6 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ)) ≤
              (1 / 2 : ℝ) *
                ((1 / ((Y.level k).card : ℝ)) * Y.downUpWalk k 2 (w i) (w (i + 1))) := by
          have h1 : 1 / (6 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ)) =
              (1 / 2 : ℝ) * ((1 / ((Y.level k).card : ℝ)) * (1 / (3 * (Nat.choose k 2 : ℝ)))) := by
            field_simp [hch_pos.ne', hL_ne]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hp_ge (by positivity)) (by norm_num)
        calc _ ≤ ((1 / 2 : ℝ) * ((1 / ((Y.level k).card : ℝ)) *
                Y.downUpWalk k 2 (w i) (w (i + 1)))) * (g (w i) - g (w (i + 1))) ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          _ = _ := by ring
      have hmul := mul_le_mul_of_nonneg_left hlow_term
        (by positivity : 0 ≤ 6 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ))
      have hcancel :
          (6 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ)) *
            ((1 / (6 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ))) *
              (g (w (i + 1)) - g (w i)) ^ 2) =
            (g (w (i + 1)) - g (w i)) ^ 2 := by
        field_simp [hch_pos.ne', hL_ne]
      rwa [hcancel] at hmul
    have hneg_sq : (g η - g η') ^ 2 = (g η' - g η) ^ 2 := by ring
    rw [hneg_sq, htele]
    calc (∑ i ∈ range (3 * k), (g (w (i + 1)) - g (w i))) ^ 2
        ≤ (3 * (k : ℝ)) * ∑ i ∈ range (3 * k), (g (w (i + 1)) - g (w i)) ^ 2 := hcs
      _ ≤ (3 * (k : ℝ)) *
            ∑ _i ∈ range (3 * k), (6 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ) * E) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hstep_sq) (by positivity)
      _ = 54 * (k : ℝ) ^ 2 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ) * E := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  -- Average over η, η' ~ π_k^σ (`probVar_eq_half_sum_sq_sub`)
  rw [probVar_eq_half_sum_sq_sub hπk_prob]
  set B := 54 * (k : ℝ) ^ 2 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ) * E
  calc (1 / 2 : ℝ) * ∑ η : Y.Level k, ∑ η' : Y.Level k,
        Y.faceProb k k η * Y.faceProb k k η' * (g η - g η') ^ 2
      ≤ (1 / 2 : ℝ) * ∑ η : Y.Level k, ∑ η' : Y.Level k,
          Y.faceProb k k η * Y.faceProb k k η' * B := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun η _ ↦ sum_le_sum fun η' _ ↦ ?_)
          (by norm_num)
        exact mul_le_mul_of_nonneg_left (hpair_sq η η')
          (mul_nonneg (hπk_prob.nonneg η) (hπk_prob.nonneg η'))
    _ = (1 / 2 : ℝ) * B := by
        have hsum1 : ∑ η : Y.Level k, ∑ η' : Y.Level k,
            Y.faceProb k k η * Y.faceProb k k η' * B =
            (∑ η : Y.Level k, Y.faceProb k k η) *
              (∑ η' : Y.Level k, Y.faceProb k k η') * B := by
          rw [sum_mul, sum_mul]
          refine sum_congr rfl fun η _ ↦ ?_
          rw [mul_sum, sum_mul]
        rw [hsum1, hπk_prob.sum_eq_one, one_mul, one_mul]
    _ = 27 * (k : ℝ) ^ 2 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ) * E := by
        dsimp [B]; ring
    _ ≤ finiteCompConst k * E := by
        unfold finiteCompConst
        have hL_r : ((Y.level k).card : ℝ) ≤ (Fintype.card (Pairing (Fin (2 * k))) : ℝ) := by
          exact_mod_cast hL_le
        have hcoef :
            27 * (k : ℝ) ^ 2 * (Nat.choose k 2 : ℝ) * ((Y.level k).card : ℝ) ≤
              27 * (k : ℝ) ^ 2 * (Nat.choose k 2 : ℝ) *
                (Fintype.card (Pairing (Fin (2 * k))) : ℝ) + 1 := by
          have := mul_le_mul_of_nonneg_left hL_r
            (by positivity : 0 ≤ 27 * (k : ℝ) ^ 2 * (Nat.choose k 2 : ℝ))
          linarith
        exact mul_le_mul_of_nonneg_right hcoef hE_nn

/-- Finite block comparison lemma:
if $15 \Delta^2 < j \le k \le m$ and $\sigma \in \mathcal{R}_{\mathbf{d}}(m - k)$, then for every
$g \in \ell^2(\mathcal{R}_{\mathbf{d}}^{(\sigma)}(k), \pi_k^\sigma)$,
$$\mathcal{E}_{\mathbf{P}_j^{(\sigma)}}(g, g) \le
C_j \, \mathcal{E}_{\mathbf{P}_2^{(\sigma)}}(g, g).$$ -/
theorem finite_comparison {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {j k : ℕ} (hjΔ : 15 * maxDegree d ^ 2 < j) (hjk : j ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (g : ((switchComplex d).link σ).Level k → ℝ) :
    dirichletEnergy (((switchComplex d).link σ).faceProb k k)
      (((switchComplex d).link σ).downUpWalk k j) g ≤
      finiteCompConst j *
        dirichletEnergy (((switchComplex d).link σ).faceProb k k)
          (((switchComplex d).link σ).downUpWalk k 2) g := by
  have hpure := isPureOfDim_switchComplex hd
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
  have hj2 : 2 ≤ j := by nlinarith
  have hdec_v := dirichlet_energy_decomposition_var hpure hjk hk hσ g
  have hdec_e := dirichlet_energy_decomposition_energy hpure hj2 hjk hk hσ g
  rw [hdec_v, hdec_e, ← probExpect_smul]
  have hY : ((switchComplex d).link σ).IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link hpure hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  refine probExpect_mono
    (((switchComplex d).link σ).isProbDist_faceProb hY (Nat.sub_le k j)).nonneg
    fun ρ ↦ ?_
  have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
  have hσcard := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.2
  obtain ⟨hdisj, hunion, hρcard⟩ :=
    (SimplicialComplex.mem_link_level_iff hσX (k - j) ρ.1).mp ρ.2
  have hσρ_lvl : σ ∪ ρ.1 ∈ (switchComplex d).level (edgeCount d - j) :=
    ((switchComplex d).mem_level_iff _ _).mpr
      ⟨hunion, by rw [card_union_of_disjoint hdisj, hσcard, hρcard]; omega⟩
  exact finite_local_variance hd hjΔ (hjk.trans hk) hσρ_lvl (liftSlice hσ hjk ρ g)

end FiniteComparison

end Papers.arxiv_2610_09506

