module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahammad Mostafa Hossain, "Extreme Values of
   Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$",
   arXiv:2609.18452v3, https://arxiv.org/abs/2609.18452. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.QuadraticLFunction
public import Papers.arxiv_2609_18452.NearCentralDefs
public import Papers.arxiv_2609_18452.NearCentralResonator
public import Papers.arxiv_2609_18452.NearCentralLemmas
public import Papers.arxiv_2609_18452.NearCentralMoments

/-!
# Auxiliary Near-Central Extreme Values (v2 Theorem 1.2 / Rescaled Resonator)

Specializes the Section 5.2 moment bounds from `arXiv:2609.18452v2` (`version_2.tex`, superseded
in `arXiv:2609.18452v3` / `New_version.tex` by the unified generalized Gál-sum Theorem 1.1
formalized with sharp constant $2 e^{-\kappa}\sqrt{(1/2 - \varepsilon)\ln q}$ in
`Theorem11Sigma.lean`) to $N = \lfloor e^{a g} \rfloor$ and $\sigma = 1 / 2 + \kappa / \ln g$:
$$\max_{P \in \mathcal{P}_{2g+1}} |L(\sigma, \chi_P)|
  \ge \exp\!\left(e^{-3\kappa}\sqrt{\left(\frac{1}{2} - \varepsilon\right)\ln q}
    \sqrt{\frac{g \ln_2 g}{\ln g}}\right)$$
for every $\kappa > 0$, $\varepsilon \in (0, 1/2)$, and all sufficiently large $g$ (along with
the `- \delta`, `Finset.sup'`, and complex `quadLFunction` corollaries).

## Main declarations

* `theorem_1_2_sharp`, `theorem_1_2`, `theorem_1_2_max`, `theorem_1_2_complex`.
-/

namespace Papers.arxiv_2609_18452

open Polynomial

public section

/-! ### 3. Parameter Specialization and Theorem 1.2 (`\label{main rel near central}`) -/

section Theorem12

private lemma large_g_near_log_bounds {a θ κ : ℝ}
    (ha : 0 < a) (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hκ : 0 < κ)
    {N₀ g : ℕ} (hg_pos : (0 : ℝ) < (g : ℝ))
    (hg_a : Real.log (2 * (N₀ : ℝ) + 4) + Real.log 2 / θ + 2 ≤ a * (g : ℝ))
    (hg_exp2 : Real.exp (Real.exp (max (max (max (|Real.log a| / θ) (|Real.log (a / 2)| / θ)) 2)
      (max (Real.log 2 / θ) 2))) ≤ (g : ℝ)) :
    let N := Nat.floor (Real.exp (a * (g : ℝ)))
    let κ' := κ * Real.log (Real.log (N : ℝ)) / Real.log (g : ℝ)
    N₀ ≤ N ∧ 0 < Real.log (g : ℝ) ∧ 2 ≤ Real.log (Real.log (g : ℝ)) ∧
      1 < Real.log (N : ℝ) ∧ Real.log (N : ℝ) ≤ a * (g : ℝ) ∧
      (1 - θ) * (a * (g : ℝ)) ≤ Real.log (N : ℝ) ∧
      1 < Real.log (Real.log (N : ℝ)) ∧
      Real.log (Real.log (N : ℝ)) ≤ (1 + θ) * Real.log (g : ℝ) ∧
      (1 - θ) * Real.log (g : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      (1 - θ) * Real.log (Real.log (g : ℝ)) ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧
      κ / 2 ≤ κ' ∧ κ' ≤ (1 + θ) * κ ∧ κ' ≤ 2 * κ ∧
      nearSigma N κ' = 1 / 2 + κ / Real.log (g : ℝ) := by
  set T_log : ℝ := max (max (|Real.log a| / θ) (|Real.log (a / 2)| / θ)) 2
  have hg_L₁ : Real.exp (max T_log (max (Real.log 2 / θ) 2)) ≤ Real.log (g : ℝ) :=
    (Real.le_log_iff_exp_le hg_pos).mpr hg_exp2
  have hg_L₁_pos : 0 < Real.log (g : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hg_L₁
  have hg_L₂ : max T_log (max (Real.log 2 / θ) 2) ≤ Real.log (Real.log (g : ℝ)) :=
    (Real.le_log_iff_exp_le hg_L₁_pos).mpr hg_L₁
  have hg_L₂_ge2 : 2 ≤ Real.log (Real.log (g : ℝ)) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hg_L₂)
  have hg_L₁_ge : T_log ≤ Real.log (g : ℝ) :=
    ((le_max_left _ _).trans hg_L₂).trans
      (by linarith [Real.log_le_sub_one_of_pos hg_L₁_pos])
  set X_val : ℝ := Real.exp (a * (g : ℝ))
  set N : ℕ := Nat.floor X_val
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogN_nn : 0 ≤ Real.log (2 * (N₀ : ℝ) + 4) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N₀])
  have hX_ge : 2 * (N₀ : ℝ) + 4 ≤ X_val := by
    dsimp only [X_val]
    rw [← Real.exp_log (by positivity : 0 < 2 * (N₀ : ℝ) + 4)]
    exact Real.exp_le_exp.mpr (by linarith [div_nonneg hlog2_nn hθ0.le])
  have hN_ge_N₀ : N₀ ≤ N := by
    have h1 : (N₀ : ℝ) ≤ (N : ℝ) := by have := Nat.sub_one_lt_floor X_val; linarith
    exact_mod_cast h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := Nat.sub_one_lt_floor X_val; linarith
  have hN_half : X_val / 2 ≤ (N : ℝ) := by have := Nat.sub_one_lt_floor X_val; linarith
  have hL₁_up : Real.log (N : ℝ) ≤ a * (g : ℝ) :=
    (Real.log_le_log hN_pos (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hL₁_lo : (1 - θ) * (a * (g : ℝ)) ≤ Real.log (N : ℝ) := by
    have h1 : a * (g : ℝ) - Real.log 2 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp (a * (g : ℝ)), ← Real.log_div (Real.exp_pos _).ne' two_ne_zero]
      exact Real.log_le_log (by positivity) hN_half
    have h2' : Real.log 2 ≤ θ * (a * (g : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (show Real.log 2 / θ ≤ a * (g : ℝ) by linarith) hθ0.le
      rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    linarith
  have hL₁_pos : 1 < Real.log (N : ℝ) := by
    have hag2 : 2 ≤ a * (g : ℝ) := by linarith [div_nonneg hlog2_nn hθ0.le]
    have hmul := mul_le_mul (show (3 / 4 : ℝ) ≤ 1 - θ by linarith) hag2 (by norm_num) (by linarith)
    linarith
  have hL₂_up : Real.log (Real.log (N : ℝ)) ≤ (1 + θ) * Real.log (g : ℝ) := by
    have h1 : Real.log (Real.log (N : ℝ)) ≤ Real.log a + Real.log (g : ℝ) := by
      rw [← Real.log_mul ha.ne' hg_pos.ne']
      exact Real.log_le_log (by linarith) hL₁_up
    have h2' : Real.log a ≤ θ * Real.log (g : ℝ) := by
      have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ((le_max_left _ _).trans
        hg_L₁_ge)) hθ0.le
      rw [mul_div_cancel₀ _ hθ0.ne'] at this
      exact (le_abs_self _).trans this
    linarith
  have hL₂_lo : (1 - θ) * Real.log (g : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
    have hhalf_g : (a / 2) * (g : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - θ by linarith)
        (mul_nonneg ha.le hg_pos.le)
      linarith
    have h1 : Real.log (a / 2) + Real.log (g : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
      rw [← Real.log_mul (by positivity) hg_pos.ne']
      exact Real.log_le_log (by positivity) hhalf_g
    have h2' : -Real.log (a / 2) ≤ θ * Real.log (g : ℝ) := by
      have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ((le_max_left _ _).trans
        hg_L₁_ge)) hθ0.le
      rw [mul_div_cancel₀ _ hθ0.ne'] at this
      exact (neg_le_abs _).trans this
    linarith
  have hL₂_pos : 1 < Real.log (Real.log (N : ℝ)) := by
    have hgL1_2 : 2 ≤ Real.log (g : ℝ) := (le_max_right _ _).trans hg_L₁_ge
    have hmul := mul_le_mul (show (3 / 4 : ℝ) ≤ 1 - θ by linarith) hgL1_2
      (by norm_num) (by linarith)
    linarith
  have hL₃_lo : (1 - θ) * Real.log (Real.log (g : ℝ)) ≤
      Real.log (Real.log (Real.log (N : ℝ))) := by
    have hhalf_L : Real.log (g : ℝ) / 2 ≤ Real.log (Real.log (N : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - θ by linarith) hg_L₁_pos.le
      linarith
    have h1 : Real.log (Real.log (g : ℝ)) - Real.log 2 ≤
        Real.log (Real.log (Real.log (N : ℝ))) := by
      rw [← Real.log_div hg_L₁_pos.ne' two_ne_zero]
      exact Real.log_le_log (by positivity) hhalf_L
    have h2' : Real.log 2 ≤ θ * Real.log (Real.log (g : ℝ)) := by
      have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ((le_max_right _ _).trans
        hg_L₂)) hθ0.le
      rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    linarith
  set κ' : ℝ := κ * Real.log (Real.log (N : ℝ)) / Real.log (g : ℝ)
  have hκ'_lo : κ / 2 ≤ κ' := by
    dsimp only [κ']
    rw [le_div_iff₀ hg_L₁_pos]
    have h1 : (1 / 2 : ℝ) * Real.log (g : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
      (mul_le_mul_of_nonneg_right (by linarith) hg_L₁_pos.le).trans hL₂_lo
    linarith [mul_le_mul_of_nonneg_left h1 hκ.le]
  have hκ'_hi1 : κ' ≤ (1 + θ) * κ := by
    dsimp only [κ']
    rw [div_le_iff₀ hg_L₁_pos]
    linarith [mul_le_mul_of_nonneg_left hL₂_up hκ.le]
  have hκ'_hi2 : κ' ≤ 2 * κ := hκ'_hi1.trans (mul_le_mul_of_nonneg_right (by linarith) hκ.le)
  have hσ_eq : nearSigma N κ' = 1 / 2 + κ / Real.log (g : ℝ) := by
    rw [nearSigma_def]
    dsimp only [κ']
    have hL₂_ne : Real.log (Real.log (N : ℝ)) ≠ 0 := by linarith
    field_simp [hL₂_ne, hg_L₁_pos.ne']
  exact ⟨hN_ge_N₀, hg_L₁_pos, hg_L₂_ge2, hL₁_pos, hL₁_up, hL₁_lo, hL₂_pos, hL₂_up, hL₂_lo,
    hL₃_lo, hκ'_lo, hκ'_hi1, hκ'_hi2, hσ_eq⟩

private lemma large_g_near_deg_lt_and_err (F : Type*) [Field F] [Finite F]
    {a ε' γ' C_deg : ℝ} (ha : 0 < a) (hε'0 : 0 < ε') (hγ'1 : γ' < 1) (hC_deg : 0 < C_deg)
    {g N : ℕ} (hg1 : 1 ≤ g)
    (hL₁_pos : 1 < Real.log (N : ℝ)) (hL₁_up : Real.log (N : ℝ) ≤ a * (g : ℝ))
    (hL₂_pos : 1 < Real.log (Real.log (N : ℝ)))
    (hL₂_up2 : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (g : ℝ))
    (hg_deg : (8 / Real.log (Nat.card F) + 5) ^ 2 ≤ (g : ℝ))
    (hg_err : 48 * (16 * (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
      (1 + 2 * C_deg * a ^ 2)) / (ε' * Real.log (Nat.card F)) ^ 3 ≤ (g : ℝ)) :
    nearBaseDeg F N + nearKMax N γ' + 1 < 2 * g + 1 ∧
      2 * (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
        ((g : ℝ) + 2 * (C_deg * Real.log N * Real.log (Real.log N))) *
        Real.exp (-(ε' * Real.log (Nat.card F)) * (g : ℝ)) ≤ 1 / 16 := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  set C_q : ℝ := Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)
  set c_exp : ℝ := ε' * Real.log (Nat.card F)
  set M_err : ℝ := 16 * C_q * (1 + 2 * C_deg * a ^ 2)
  set M_deg : ℝ := 8 / Real.log (Nat.card F) + 4
  have hdeg_lt : nearBaseDeg F N + nearKMax N γ' + 1 < 2 * g + 1 := by
    have hlog_sqrt : Real.log (g : ℝ) ≤ 2 * Real.sqrt (g : ℝ) := by
      have hs : 0 < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr hg_pos
      have h1 := Real.log_le_sub_one_of_pos hs
      have h2 : Real.log (g : ℝ) = 2 * Real.log (Real.sqrt (g : ℝ)) := by
        rw [show (g : ℝ) = Real.sqrt (g : ℝ) ^ 2 from (Real.sq_sqrt hg_pos.le).symm, Real.log_pow]
        norm_num
      linarith
    have hL₂_le : Real.log (Real.log (N : ℝ)) ≤ 4 * Real.sqrt (g : ℝ) := by linarith
    have hbase : (nearBaseDeg F N : ℝ) ≤ 8 / Real.log (Nat.card F) * Real.sqrt (g : ℝ) := by
      have h1mul : 1 < Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) :=
        one_lt_mul_of_lt_of_le hL₁_pos hL₂_pos.le
      have hfl : (nearBaseDeg F N : ℝ) ≤
          Real.logb (Nat.card F) (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
        Nat.floor_le (Real.logb_pos hq h1mul).le
      have hlogL₂ : Real.log (Real.log (Real.log (N : ℝ))) ≤
          Real.log (Real.log (N : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (Real.log (N : ℝ)))]
      rw [Real.logb, Real.log_mul (by linarith) (by linarith)] at hfl
      have hnum : Real.log (Real.log (N : ℝ)) + Real.log (Real.log (Real.log (N : ℝ))) ≤
          8 * Real.sqrt (g : ℝ) := by linarith
      exact hfl.trans ((div_le_div_of_nonneg_right hnum hlq.le).trans_eq (by ring))
    have hkmax : (nearKMax N γ' : ℝ) ≤ 4 * Real.sqrt (g : ℝ) := by
      have hfl : (nearKMax N γ' : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ γ' :=
        Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      have hpow : (Real.log (Real.log (N : ℝ))) ^ γ' ≤ Real.log (Real.log (N : ℝ)) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hL₂_pos.le hγ'1.le
      exact hfl.trans (hpow.trans hL₂_le)
    have hsr : M_deg + 1 ≤ Real.sqrt (g : ℝ) := by
      rw [← Real.sqrt_sq (show 0 ≤ M_deg + 1 by dsimp only [M_deg]; positivity)]
      exact Real.sqrt_le_sqrt
        (by dsimp only [M_deg]; rw [add_assoc, show (4 : ℝ) + 1 = 5 by norm_num]; exact hg_deg)
    have hsum : ((nearBaseDeg F N + nearKMax N γ' + 1 : ℕ) : ℝ) < (2 * g + 1 : ℝ) := by
      have h1 : 1 ≤ Real.sqrt (g : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hg1)
      have hmul : (M_deg + 1) * Real.sqrt (g : ℝ) ≤ Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) :=
        mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg _)
      have hsqg : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) := Real.mul_self_sqrt hg_pos.le
      have hle_g : M_deg * Real.sqrt (g : ℝ) + 1 ≤ (g : ℝ) := by linarith
      push_cast; dsimp only [M_deg] at hle_g; linarith
    exact_mod_cast hsum
  have herr_bound : 2 * C_q * ((g : ℝ) + 2 * (C_deg * Real.log N * Real.log (Real.log N))) *
      Real.exp (-c_exp * (g : ℝ)) ≤ 1 / 16 := by
    have hc_pos : 0 < c_exp := by dsimp only [c_exp]; positivity
    have hlogN2 : Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ≤ a ^ 2 * (g : ℝ) ^ 2 := by
      have h1 : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (N : ℝ))]
      have hmul := mul_le_mul hL₁_up (h1.trans hL₁_up) (by linarith) (by positivity)
      linarith [show a * (g : ℝ) * (a * (g : ℝ)) = a ^ 2 * (g : ℝ) ^ 2 by ring]
    have hg_cub : (g : ℝ) ^ 3 * Real.exp (-c_exp * (g : ℝ)) ≤ 6 / c_exp ^ 3 := by
      have h1 := Real.pow_div_factorial_le_exp (c_exp * (g : ℝ)) (by positivity) 3
      rw [mul_pow, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num, div_le_iff₀ (by norm_num)] at h1
      rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
        le_div_iff₀ (pow_pos hc_pos 3)]
      linarith
    have hg_sq : (g : ℝ) ^ 2 * Real.exp (-c_exp * (g : ℝ)) ≤ 6 / (c_exp ^ 3 * (g : ℝ)) := by
      rw [le_div_iff₀ (mul_pos (pow_pos hc_pos 3) hg_pos)]
      have := (le_div_iff₀' (pow_pos hc_pos 3)).mp hg_cub
      linarith [show c_exp ^ 3 * (g : ℝ) * ((g : ℝ) ^ 2 * Real.exp (-c_exp * (g : ℝ))) =
        c_exp ^ 3 * ((g : ℝ) ^ 3 * Real.exp (-c_exp * (g : ℝ))) by ring]
    have hCq_pos : 0 < C_q := by
      have : 1 < Real.sqrt (Nat.card F) := by rw [Real.lt_sqrt zero_le_one]; linarith
      dsimp only [C_q]; positivity
    have hpoly : 2 * C_q * ((g : ℝ) + 2 * (C_deg * Real.log N * Real.log (Real.log N))) ≤
        (M_err / 8) * (g : ℝ) ^ 2 := by
      have h1g : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
      have hg_sq_le : (g : ℝ) ≤ (g : ℝ) ^ 2 :=
        (le_mul_of_one_le_left hg_pos.le h1g).trans_eq (sq _).symm
      have hsub : (g : ℝ) + 2 * (C_deg * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ≤
          (1 + 2 * C_deg * a ^ 2) * (g : ℝ) ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_left hlogN2 (by positivity : 0 ≤ 2 * C_deg)
        linarith
      calc 2 * C_q * ((g : ℝ) + 2 * (C_deg * Real.log N * Real.log (Real.log N)))
          = 2 * C_q * ((g : ℝ) + 2 * (C_deg * (Real.log N * Real.log (Real.log N)))) := by ring
        _ ≤ 2 * C_q * ((1 + 2 * C_deg * a ^ 2) * (g : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (M_err / 8) * (g : ℝ) ^ 2 := by dsimp only [M_err]; ring
    have hM_nn : 0 ≤ M_err := by dsimp only [M_err]; positivity
    have hfrac : M_err * (6 / (c_exp ^ 3 * (g : ℝ))) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (pow_pos hc_pos 3) hg_pos) (by norm_num)]
      have := (div_le_iff₀ (pow_pos hc_pos 3)).mp hg_err
      linarith
    calc 2 * C_q * ((g : ℝ) + 2 * (C_deg * Real.log N * Real.log (Real.log N))) *
          Real.exp (-c_exp * (g : ℝ))
        ≤ ((M_err / 8) * (g : ℝ) ^ 2) * Real.exp (-c_exp * (g : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = (M_err * ((g : ℝ) ^ 2 * Real.exp (-c_exp * (g : ℝ)))) / 8 := by ring
      _ ≤ (M_err * (6 / (c_exp ^ 3 * (g : ℝ)))) / 8 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg_sq hM_nn) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  exact ⟨hdeg_lt, by simpa only [C_q, c_exp, mul_assoc] using herr_bound⟩

private lemma large_g_near_exp_cmp {a θ κ γ' δ₁ C_target Δ : ℝ}
    (ha : 0 < a) (hθ0 : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4) (hκ : 0 < κ) (hγ' : 0 < γ')
    (hδ₁ : 0 ≤ δ₁) (hCt : 0 ≤ C_target) (hΔ : 0 < Δ)
    (hcoef : C_target + Δ ≤
      (γ' * Real.exp (-3 * (1 + θ) * κ) - δ₁) * (1 - 2 * θ) * Real.sqrt a)
    {g N : ℕ} (hg_pos : (0 : ℝ) < (g : ℝ)) (hg_L₁_pos : 0 < Real.log (g : ℝ))
    (hg_L₂_ge2 : 2 ≤ Real.log (Real.log (g : ℝ)))
    (hL₁_lo : (1 - θ) * (a * (g : ℝ)) ≤ Real.log (N : ℝ)) (hL₁_pos : 1 < Real.log (N : ℝ))
    (hL₂_up : Real.log (Real.log (N : ℝ)) ≤ (1 + θ) * Real.log (g : ℝ))
    (hL₂_pos : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_lo : (1 - θ) * Real.log (Real.log (g : ℝ)) ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (hκ'_hi : κ * Real.log (Real.log (N : ℝ)) / Real.log (g : ℝ) ≤ (1 + θ) * κ)
    (hg_Q : (2 * (Real.log 5 / Δ) ^ 2) ^ 2 ≤ (g : ℝ)) :
    Real.exp (C_target *
        Real.sqrt ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ))) ≤
      (1 / 5 : ℝ) * Real.exp ((γ' * Real.exp (-2 * (κ * Real.log (Real.log (N : ℝ)) /
        Real.log (g : ℝ))) - δ₁) *
        ((Real.log (N : ℝ)) ^ (1 - nearSigma N (κ * Real.log (Real.log (N : ℝ)) /
            Real.log (g : ℝ))) *
          (Real.log (Real.log (Real.log (N : ℝ)))) ^
            nearSigma N (κ * Real.log (Real.log (N : ℝ)) / Real.log (g : ℝ)) /
          (Real.log (Real.log (N : ℝ))) ^
            (1 - nearSigma N (κ * Real.log (Real.log (N : ℝ)) / Real.log (g : ℝ))))) := by
  set L₁ := Real.log (N : ℝ)
  set L₂ := Real.log L₁
  set L₃ := Real.log L₂
  set κ' := κ * L₂ / Real.log (g : ℝ)
  set σ := nearSigma N κ'
  set Q_g := Real.sqrt ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ))
  set Q_N := Real.sqrt (L₁ * L₃ / L₂)
  have hL₃_ge1 : 1 ≤ L₃ := by nlinarith
  have hL₃_pos : 0 < L₃ := by linarith
  have hL₂_ge1 : 1 ≤ L₂ := hL₂_pos.le
  have hL₂_pos : 0 < L₂ := by linarith
  have hL₁_p : 0 < L₁ := by linarith
  have hQ_cmp : (1 - 2 * θ) * Real.sqrt a * Q_g ≤ Q_N := by
    have hsq_coef : (1 - 2 * θ) ^ 2 * (1 + θ) ≤ (1 - θ) ^ 2 := by
      have hdiff : (1 - θ) ^ 2 - (1 - 2 * θ) ^ 2 * (1 + θ) = θ * (1 + θ - 4 * θ ^ 2) := by ring
      have h4t : 4 * θ ^ 2 ≤ 1 := by
        have h1 : θ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := sq_le_sq' (by linarith) hθ4; linarith
      have hpos : 0 ≤ θ * (1 + θ - 4 * θ ^ 2) := mul_nonneg hθ0 (by linarith)
      linarith
    have hprod : ((1 - θ) ^ 2 / (1 + θ)) * a *
          ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) ≤ L₁ * L₃ / L₂ := by
      have hnum : (1 - θ) ^ 2 * (a * (g : ℝ) * Real.log (Real.log (g : ℝ))) ≤ L₁ * L₃ := by
        have h1 : (1 - θ) * (a * (g : ℝ)) * ((1 - θ) * Real.log (Real.log (g : ℝ))) ≤ L₁ * L₃ :=
          mul_le_mul hL₁_lo hL₃_lo (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
      have hdiv : ((1 - θ) ^ 2 * (a * (g : ℝ) * Real.log (Real.log (g : ℝ)))) /
            ((1 + θ) * Real.log (g : ℝ)) ≤ L₁ * L₃ / L₂ :=
        div_le_div₀ (mul_nonneg (by linarith) hL₃_pos.le) hnum (by linarith) hL₂_up
      exact hdiv.trans_eq' (by field_simp)
    have hg_rat_nn : 0 ≤ (g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ) :=
      div_nonneg (mul_nonneg hg_pos.le (by linarith)) hg_L₁_pos.le
    have hsq_full : ((1 - 2 * θ) * Real.sqrt a * Q_g) ^ 2 ≤ Q_N ^ 2 := by
      have hQN_nn : 0 ≤ L₁ * L₃ / L₂ := div_nonneg (mul_nonneg hL₁_p.le hL₃_pos.le) hL₂_pos.le
      rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hg_rat_nn, Real.sq_sqrt hQN_nn]
      have hθ1 : 0 < 1 + θ := by linarith
      calc (1 - 2 * θ) ^ 2 * a * ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ))
          ≤ ((1 - θ) ^ 2 / (1 + θ)) * a *
              ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hθ1).mpr hsq_coef)
              (mul_nonneg ha.le hg_rat_nn)
        _ ≤ L₁ * L₃ / L₂ := hprod
    have hsr := Real.sqrt_le_sqrt hsq_full
    rwa [Real.sqrt_sq (mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)), Real.sqrt_sq (Real.sqrt_nonneg _)] at hsr
  have hQ_ge : Real.log 5 / Δ ≤ Q_g := by
    have hTQ_nn : 0 ≤ Real.log 5 / Δ := div_nonneg (Real.log_nonneg (by norm_num)) hΔ.le
    have hsq : 2 * (Real.log 5 / Δ) ^ 2 ≤ Real.sqrt (g : ℝ) := by
      have h2' := Real.sqrt_le_sqrt hg_Q
      rwa [Real.sqrt_sq (by positivity)] at h2'
    have hlog_sqrt : Real.log (g : ℝ) ≤ 2 * Real.sqrt (g : ℝ) := by
      have hs : 0 < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr hg_pos
      have h1 := Real.log_le_sub_one_of_pos hs
      have h2 : Real.log (g : ℝ) = 2 * Real.log (Real.sqrt (g : ℝ)) := by
        rw [show (g : ℝ) = Real.sqrt (g : ℝ) ^ 2 from (Real.sq_sqrt hg_pos.le).symm, Real.log_pow]
        norm_num
      linarith
    have h1 : (Real.log 5 / Δ) ^ 2 * Real.log (g : ℝ) ≤
        (g : ℝ) * Real.log (Real.log (g : ℝ)) := by
      have hg1 : (g : ℝ) ≤ (g : ℝ) * Real.log (Real.log (g : ℝ)) :=
        le_mul_of_one_le_right hg_pos.le (by linarith)
      have hmul1 : (Real.log 5 / Δ) ^ 2 * Real.log (g : ℝ) ≤
          (Real.log 5 / Δ) ^ 2 * (2 * Real.sqrt (g : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_sqrt (sq_nonneg _)
      have hmul2 : (2 * (Real.log 5 / Δ) ^ 2) * Real.sqrt (g : ℝ) ≤
          Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) :=
        mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
      have hsqg : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) :=
        Real.mul_self_sqrt hg_pos.le
      linarith
    have hsr := Real.sqrt_le_sqrt ((le_div_iff₀ hg_L₁_pos).mpr h1)
    rwa [Real.sqrt_sq hTQ_nn] at hsr
  have hlog5 : Real.log 5 ≤ Δ * Q_g := by
    have h1 := mul_le_mul_of_nonneg_left hQ_ge hΔ.le
    rwa [mul_div_cancel₀ _ hΔ.ne'] at h1
  have hκ'_pos : 0 < κ' := by dsimp only [κ']; positivity
  have hσ_gt : 1 / 2 < σ := by
    dsimp only [σ]; rw [nearSigma_def]; linarith [div_pos hκ'_pos hL₂_pos]
  have hL₁_split : L₁ ^ (1 - σ) = Real.sqrt L₁ * Real.exp (-κ') := by
    rw [Real.rpow_def_of_pos hL₁_p, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hL₁_p,
      ← Real.exp_add]
    congr 1; dsimp only [σ, L₂, L₁] at hL₂_pos ⊢
    rw [nearSigma_def]; field_simp [hL₂_pos.ne']; ring
  have hL₃_L₂_ge : Real.sqrt L₃ / Real.sqrt L₂ ≤ L₃ ^ σ / L₂ ^ (1 - σ) := by
    have h1 : Real.sqrt L₃ ≤ L₃ ^ σ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL₃_ge1 hσ_gt.le
    have h2 : L₂ ^ (1 - σ) ≤ Real.sqrt L₂ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL₂_ge1 (by linarith)
    exact div_le_div₀ (Real.rpow_nonneg hL₃_pos.le _) h1 (Real.rpow_pos_of_pos hL₂_pos _) h2
  have hQ_N_le : Q_N ≤ Real.sqrt L₁ * L₃ ^ σ / L₂ ^ (1 - σ) := by
    have hrew : Q_N = Real.sqrt L₁ * (Real.sqrt L₃ / Real.sqrt L₂) := by
      dsimp only [Q_N]
      rw [Real.sqrt_div (mul_nonneg hL₁_p.le hL₃_pos.le),
        Real.sqrt_mul hL₁_p.le, mul_div_assoc]
    rw [hrew, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hL₃_L₂_ge (Real.sqrt_nonneg _)
  have hprod_pos : 0 < (γ' * Real.exp (-3 * (1 + θ) * κ) - δ₁) * ((1 - 2 * θ) * Real.sqrt a) :=
    lt_of_lt_of_le (add_pos_of_nonneg_of_pos hCt hΔ) (hcoef.trans_eq (mul_assoc _ _ _))
  have hfac_pos : 0 < (1 - 2 * θ) * Real.sqrt a :=
    mul_pos (by linarith) (Real.sqrt_pos.mpr ha)
  have hgap_pos : 0 < γ' * Real.exp (-3 * (1 + θ) * κ) - δ₁ :=
    pos_of_mul_pos_left hprod_pos hfac_pos.le
  have hgap_cmp : γ' * Real.exp (-3 * (1 + θ) * κ) - δ₁ ≤
      (γ' * Real.exp (-2 * κ') - δ₁) * Real.exp (-κ') := by
    have hexp3 : Real.exp (-3 * (1 + θ) * κ) ≤ Real.exp (-3 * κ') :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp1 : Real.exp (-κ') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmul_eq : (γ' * Real.exp (-2 * κ') - δ₁) * Real.exp (-κ') =
        γ' * Real.exp (-3 * κ') - δ₁ * Real.exp (-κ') := by
      rw [sub_mul, mul_assoc, ← Real.exp_add]
      congr 2; ring_nf
    rw [hmul_eq]
    have h1 : γ' * Real.exp (-3 * (1 + θ) * κ) ≤ γ' * Real.exp (-3 * κ') :=
      mul_le_mul_of_nonneg_left hexp3 hγ'.le
    have h2' : δ₁ * Real.exp (-κ') ≤ δ₁ := mul_le_of_le_one_right hδ₁ hexp1
    linarith
  have hmain_prod : (C_target + Δ) * Q_g ≤
      ((γ' * Real.exp (-2 * κ') - δ₁) * Real.exp (-κ')) * (Real.sqrt L₁ * L₃ ^ σ / L₂ ^ (1 - σ)) :=
    calc (C_target + Δ) * Q_g
        ≤ (γ' * Real.exp (-3 * (1 + θ) * κ) - δ₁) * ((1 - 2 * θ) * Real.sqrt a * Q_g) := by
          have hQ_g_nn : 0 ≤ Q_g := Real.sqrt_nonneg _
          have h1 := mul_le_mul_of_nonneg_right hcoef hQ_g_nn
          linarith
      _ ≤ ((γ' * Real.exp (-2 * κ') - δ₁) * Real.exp (-κ')) *
            (Real.sqrt L₁ * L₃ ^ σ / L₂ ^ (1 - σ)) :=
          mul_le_mul hgap_cmp (hQ_cmp.trans hQ_N_le)
            (mul_nonneg hfac_pos.le (Real.sqrt_nonneg _)) (le_trans hgap_pos.le hgap_cmp)
  have heq_rhs : ((γ' * Real.exp (-2 * κ') - δ₁) * Real.exp (-κ')) *
        (Real.sqrt L₁ * L₃ ^ σ / L₂ ^ (1 - σ)) =
      (γ' * Real.exp (-2 * κ') - δ₁) * (L₁ ^ (1 - σ) * L₃ ^ σ / L₂ ^ (1 - σ)) := by
    rw [hL₁_split]; ring
  have hexp_le : C_target * Q_g ≤
      (γ' * Real.exp (-2 * κ') - δ₁) * (L₁ ^ (1 - σ) * L₃ ^ σ / L₂ ^ (1 - σ)) - Real.log 5 := by
    linarith [heq_rhs ▸ hmain_prod]
  rw [show (1 / 5 : ℝ) = Real.exp (-Real.log 5) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div],
    ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma exists_large_g_near_params {F : Type*} [Field F] [Finite F]
    {a θ ε' γ' κ δ₁ C_deg C_target Δ : ℝ} (ha : 0 < a) (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hε'0 : 0 < ε') (hγ'0 : 0 < γ') (hγ'1 : γ' < 1) (hκ : 0 < κ) (hδ₁ : 0 ≤ δ₁)
    (hCt : 0 ≤ C_target) (hΔ : 0 < Δ) (hC_deg : 0 < C_deg) (N₀ : ℕ)
    (hcoef : C_target + Δ ≤
      (γ' * Real.exp (-3 * (1 + θ) * κ) - δ₁) * (1 - 2 * θ) * Real.sqrt a) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀,
      1 ≤ g ∧
      let N := Nat.floor (Real.exp (a * (g : ℝ)))
      let κ' := κ * Real.log (Real.log (N : ℝ)) / Real.log (g : ℝ)
      N₀ ≤ N ∧ 1 < Real.log (N : ℝ) ∧ 1 < Real.log (Real.log (N : ℝ)) ∧
      κ / 2 ≤ κ' ∧ κ' ≤ 2 * κ ∧
      nearSigma N κ' = 1 / 2 + κ / Real.log (g : ℝ) ∧
      nearBaseDeg F N + nearKMax N γ' + 1 < 2 * g + 1 ∧
      2 * (Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)) *
          ((g : ℝ) + 2 * (C_deg * Real.log N * Real.log (Real.log N))) *
          Real.exp (-(ε' * Real.log (Nat.card F)) * (g : ℝ)) ≤ 1 / 16 ∧
      Real.exp (C_target *
          Real.sqrt ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ))) ≤
        (1 / 5 : ℝ) * Real.exp ((γ' * Real.exp (-2 * κ') - δ₁) *
          ((Real.log (N : ℝ)) ^ (1 - nearSigma N κ') *
            (Real.log (Real.log (Real.log (N : ℝ)))) ^ nearSigma N κ' /
            (Real.log (Real.log (N : ℝ))) ^ (1 - nearSigma N κ'))) := by
  set C_q : ℝ := Real.sqrt (Nat.card F) / (Real.sqrt (Nat.card F) - 1)
  set c_exp : ℝ := ε' * Real.log (Nat.card F)
  set M_err : ℝ := 16 * C_q * (1 + 2 * C_deg * a ^ 2)
  set M_deg : ℝ := 8 / Real.log (Nat.card F) + 5
  set T_log : ℝ := max (max (|Real.log a| / θ) (|Real.log (a / 2)| / θ)) 2
  set T_Q : ℝ := Real.log 5 / Δ
  set T_g : ℝ := max (max ((Real.log (2 * (N₀ : ℝ) + 4) + Real.log 2 / θ + 2) / a)
      (max (48 * M_err / c_exp ^ 3) (M_deg ^ 2)))
      (max ((2 * T_Q ^ 2) ^ 2)
        (Real.exp (Real.exp (max T_log (max (Real.log 2 / θ) 2)))))
  refine ⟨Nat.ceil T_g + 4, fun g hg ↦ ?_⟩
  have hg1 : 1 ≤ g := by omega
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hg_real : T_g ≤ (g : ℝ) :=
    (Nat.le_ceil T_g).trans (by exact_mod_cast (by omega : Nat.ceil T_g ≤ g))
  have hg_a : Real.log (2 * (N₀ : ℝ) + 4) + Real.log 2 / θ + 2 ≤ a * (g : ℝ) :=
    (div_le_iff₀ ha).mp ((le_max_left _ _).trans ((le_max_left _ _).trans hg_real)) |>.trans_eq
      (by ring)
  have hg_err : 48 * M_err / c_exp ^ 3 ≤ (g : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hg_real))
  have hg_deg : M_deg ^ 2 ≤ (g : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hg_real))
  have hg_Q : (2 * T_Q ^ 2) ^ 2 ≤ (g : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hg_real)
  have hg_exp2 : Real.exp (Real.exp (max T_log (max (Real.log 2 / θ) 2))) ≤ (g : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hg_real)
  obtain ⟨hN_ge, hgL1, hgL2, hL1p, hL1u, hL1l, hL2p, hL2u, _, hL3l,
    hκlo, hκhi1, hκhi2, hσ⟩ := large_g_near_log_bounds ha hθ0 hθ4 hκ hg_pos hg_a hg_exp2
  have hL2u2 : Real.log (Real.log ((Nat.floor (Real.exp (a * (g : ℝ))) : ℝ))) ≤
      2 * Real.log (g : ℝ) :=
    hL2u.trans (mul_le_mul_of_nonneg_right (by linarith) hgL1.le)
  obtain ⟨hdeg, herr⟩ :=
    large_g_near_deg_lt_and_err F ha hε'0 hγ'1 hC_deg hg1 hL1p hL1u hL2p hL2u2 hg_deg hg_err
  have hexp := large_g_near_exp_cmp ha hθ0.le hθ4 hκ hγ'0 hδ₁ hCt hΔ hcoef hg_pos hgL1 hgL2
    hL1l hL1p hL2u hL2p hL3l hκhi1 hg_Q
  exact ⟨hg1, hN_ge, hL1p, hL2p, hκlo, hκhi2, hσ, hdeg, herr, hexp⟩

/-- **Theorem 1.2 (Sharp form, `arXiv:2609.18452v2`, `\label{main rel near central}`)**:
for every odd-characteristic finite field `F`, `κ > 0`, and `ε ∈ (0, 1 / 2)`, for all sufficiently
large `g` there exists `P ∈ monicIrreduciblesFinset F (2 * g + 1)` with
`|L(1 / 2 + κ / ln g, χ_P)| ≥ exp(e^{-3κ} √((1 / 2 - ε) ln q) √(g ln₂ g / ln g))`. -/
theorem theorem_1_2_sharp (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {κ ε : ℝ} (hκ : 0 < κ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀,
      ∃ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        Real.exp (Real.exp (-3 * κ) * Real.sqrt ((1 / 2 - ε) * Real.log (Nat.card F)) *
          Real.sqrt ((g : ℝ) * Real.log (Real.log g) / Real.log g)) ≤
          |Polynomial.quadLFunctionReal P (1 / 2 + κ / Real.log g)| := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  set ε' : ℝ := ε / 2
  have hε'0 : 0 < ε' := half_pos hε0
  set A₀ : ℝ := (1 / 2 - ε) * Real.log (Nat.card F)
  set A : ℝ := (1 / 2 - ε') * Real.log (Nat.card F)
  have hA₀_pos : 0 < A₀ := mul_pos (by linarith) hlq
  have hA₀_lt_A : A₀ < A := by dsimp only [A₀, A, ε']; nlinarith
  have hA_pos : 0 < A := lt_trans hA₀_pos hA₀_lt_A
  have hsqrt_lt : Real.sqrt A₀ < Real.sqrt A := Real.sqrt_lt_sqrt hA₀_pos.le hA₀_lt_A
  set r : ℝ := Real.sqrt A₀ / Real.sqrt A
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr hA₀_pos) (Real.sqrt_pos.mpr hA_pos)
  have hr_lt1 : r < 1 := (div_lt_one (Real.sqrt_pos.mpr hA_pos)).mpr hsqrt_lt
  set γ' : ℝ := (1 + r) / 2
  have hγ'0 : 0 < γ' := by dsimp only [γ']; linarith
  have hr_lt_γ' : r < γ' := by dsimp only [γ']; linarith
  have hγ'1 : γ' < 1 := by dsimp only [γ']; linarith
  set a' : ℝ := (1 + 1 / γ') / 2
  have ha'1 : 1 < a' := by
    have h1 : 1 < 1 / γ' := (one_lt_div hγ'0).mpr hγ'1
    dsimp only [a']; linarith
  have ha'γ' : a' * γ' < 1 := by
    have : a' * γ' = (γ' + 1) / 2 := by dsimp only [a']; field_simp [hγ'0.ne']
    linarith
  set C_target : ℝ := Real.exp (-3 * κ) * Real.sqrt A₀
  set C_upper : ℝ := γ' * Real.exp (-3 * κ) * Real.sqrt A
  have hCt_nn : 0 ≤ C_target := by dsimp only [C_target]; positivity
  have hCt_lt_Cu : C_target < C_upper := by
    have h1 : C_target = r * Real.exp (-3 * κ) * Real.sqrt A := by
      dsimp only [C_target, r]
      field_simp [(Real.sqrt_pos.mpr hA_pos).ne']
    rw [h1]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hr_lt_γ' (Real.exp_pos _)) (Real.sqrt_pos.mpr hA_pos)
  set Δ : ℝ := (C_upper - C_target) / 2
  have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
  set δ₁ : ℝ := Δ / (2 * Real.sqrt A)
  have hδ₁ : 0 < δ₁ := div_pos hΔ (mul_pos two_pos (Real.sqrt_pos.mpr hA_pos))
  set θ : ℝ := min (1 / 4) (Δ / (2 * (3 * κ + 2) * C_upper + 1))
  have hCu_pos : 0 < C_upper := lt_of_le_of_lt hCt_nn hCt_lt_Cu
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hcoef : C_target + Δ ≤
      (γ' * Real.exp (-3 * (1 + θ) * κ) - δ₁) * (1 - 2 * θ) * Real.sqrt A := by
    have hθ_bd : (3 * κ + 2) * θ * C_upper ≤ Δ / 2 := by
      have h1 : θ ≤ Δ / (2 * (3 * κ + 2) * C_upper + 1) := min_le_right _ _
      have hden : 0 < 2 * (3 * κ + 2) * C_upper + 1 := by positivity
      have h2 := (le_div_iff₀ hden).mp h1
      nlinarith [mul_nonneg hθ0.le (by positivity : 0 ≤ (3 * κ + 2) * C_upper)]
    have hexp_ge : 1 - 3 * θ * κ ≤ Real.exp (-3 * θ * κ) := by
      linarith [Real.add_one_le_exp (-3 * θ * κ)]
    have h12 : C_upper * (1 - (3 * κ + 2) * θ) ≤ C_upper * (1 - 3 * θ * κ) * (1 - 2 * θ) := by
      have hpoly : 1 - (3 * κ + 2) * θ ≤ (1 - 3 * θ * κ) * (1 - 2 * θ) := by
        nlinarith [mul_nonneg (sq_nonneg θ) hκ.le]
      nlinarith
    have hsplit_exp : γ' * Real.exp (-3 * (1 + θ) * κ) * Real.sqrt A =
        C_upper * Real.exp (-3 * θ * κ) := by
      dsimp only [C_upper]
      rw [show -3 * (1 + θ) * κ = -3 * κ + -3 * θ * κ by ring, Real.exp_add]
      ring
    have hterm1 : C_upper - Δ / 2 ≤
        γ' * Real.exp (-3 * (1 + θ) * κ) * (1 - 2 * θ) * Real.sqrt A := by
      calc C_upper - Δ / 2 ≤ C_upper - (3 * κ + 2) * θ * C_upper := by linarith
        _ = C_upper * (1 - (3 * κ + 2) * θ) := by ring
        _ ≤ C_upper * (1 - 3 * θ * κ) * (1 - 2 * θ) := h12
        _ ≤ C_upper * Real.exp (-3 * θ * κ) * (1 - 2 * θ) := by
            have h1 := mul_le_mul_of_nonneg_left hexp_ge hCu_pos.le
            exact mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = γ' * Real.exp (-3 * (1 + θ) * κ) * (1 - 2 * θ) * Real.sqrt A := by
            rw [← hsplit_exp]; ring
    have hterm2 : δ₁ * (1 - 2 * θ) * Real.sqrt A ≤ Δ / 2 := by
      have hδA : δ₁ * Real.sqrt A = Δ / 2 := by
        dsimp only [δ₁]; field_simp [(Real.sqrt_pos.mpr hA_pos).ne']
      nlinarith [show 0 ≤ δ₁ * Real.sqrt A by positivity]
    have hΔ_eq : C_target + Δ = C_upper - Δ := by dsimp only [Δ]; ring
    linarith [hΔ_eq, show (γ' * Real.exp (-3 * (1 + θ) * κ) - δ₁) * (1 - 2 * θ) * Real.sqrt A =
      γ' * Real.exp (-3 * (1 + θ) * κ) * (1 - 2 * θ) * Real.sqrt A -
        δ₁ * (1 - 2 * θ) * Real.sqrt A by ring]
  obtain ⟨N₁, hN₁⟩ := card_nearResonatorSet_le_uniform F hκ hγ'0 hγ'1 ha'1 ha'γ'
  obtain ⟨C_deg, hC_deg, N₂, hN₂⟩ :=
    natDegree_le_of_mem_nearResonatorSet_uniform F hκ hγ'0 hγ'1 ha'1
  obtain ⟨N₃, hN₃⟩ := nearAN_lower_uniform F hκ hγ'0 hγ'1 hδ₁
  obtain ⟨N₄, hN₄⟩ := near_restricted_sum_lower_uniform F hκ hγ'0 hγ'1 ha'1
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨g₀, hg₀⟩ := exists_large_g_near_params (F := F) hA_pos hθ0 hθ4 hε'0 hγ'0 hγ'1 hκ
    hδ₁.le hCt_nn hΔ hC_deg (max (max N₁ N₂) (max N₃ N₄)) hcoef
  refine ⟨g₀, fun g hg ↦ ?_⟩
  obtain ⟨hg1, hN_ge, hL₁, hL₂, hκlo, hκhi, hσ_eq, hdeg_lt, herr, hexp⟩ := hg₀ g hg
  set N : ℕ := Nat.floor (Real.exp (A * (g : ℝ)))
  set κ' : ℝ := κ * Real.log (Real.log (N : ℝ)) / Real.log (g : ℝ)
  have hRN := hN₁ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN_ge)) κ' hκlo hκhi
  have hD : ∀ H ∈ nearResonatorSet F N κ' a' γ',
      (H.natDegree : ℝ) ≤ C_deg * Real.log N * Real.log (Real.log N) :=
    hN₂ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN_ge)) κ' hκlo hκhi
  have hAN := hN₃ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN_ge)) κ' hκlo hκhi
  have hrest : (1 / 2 : ℝ) * nearAN F N κ' γ' *
        (∑ H ∈ nearResonatorSet F N κ' a' γ', nearPsi F N κ' γ' H ^ 2) ≤
      ∑ f ∈ nearResonatorSet F N κ' a' γ',
        (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ') *
          ∑ M ∈ (Polynomial.monicDivisors f).filter
              (fun M ↦ (f.natDegree : ℝ) - 1 * Real.logb (Nat.card F) N < (M.natDegree : ℝ)),
            nearPsi F N κ' γ' M * (Polynomial.polyNorm M : ℝ) ^ nearSigma N κ' := by
    have h := hN₄ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN_ge)) κ' hκlo hκhi
    rwa [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  have hN_pow : (N : ℝ) ≤ (Nat.card F : ℝ) ^ ((g : ℝ) * (1 / 2 - ε')) := by
    refine (Nat.floor_le (Real.exp_pos _).le).trans_eq ?_
    rw [Real.rpow_def_of_pos (by linarith)]; congr 1; dsimp only [A]; ring
  have hσ_ge : 1 / 2 ≤ nearSigma N κ' := by
    rw [hσ_eq]
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    have hlogg_pos : 0 < Real.log (g : ℝ) := by
      by_contra h0
      have h1 := not_lt.mp h0
      have : κ * Real.log (Real.log (N : ℝ)) / Real.log (g : ℝ) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (mul_nonneg hκ.le (by linarith)) h1
      have hκ'_pos : 0 < κ' := by linarith
      dsimp only [κ'] at hκ'_pos
      exact (div_pos_iff.mp hκ'_pos).elim (fun h ↦ absurd h.2 h0) (fun h ↦ by linarith)
    linarith [div_pos hκ hlogg_pos]
  obtain ⟨hS1, hrat⟩ := nearS2_div_nearS1_ge h2 hg1 hε'0 hL₁ hL₂ hσ_ge hN_pow hRN
    hdeg_lt hD hrest herr
  obtain ⟨P, hPS, hP⟩ := nearS2_div_nearS1_le_max hS1
  rw [hσ_eq] at hP
  refine ⟨P, hPS, ?_⟩
  calc Real.exp (C_target * Real.sqrt ((g : ℝ) * Real.log (Real.log (g : ℝ)) / Real.log (g : ℝ)))
      ≤ (1 / 5 : ℝ) * Real.exp ((γ' * Real.exp (-2 * κ') - δ₁) *
          ((Real.log (N : ℝ)) ^ (1 - nearSigma N κ') *
            (Real.log (Real.log (Real.log (N : ℝ)))) ^ nearSigma N κ' /
            (Real.log (Real.log (N : ℝ))) ^ (1 - nearSigma N κ'))) := hexp
    _ ≤ (1 / 5 : ℝ) * nearAN F N κ' γ' := mul_le_mul_of_nonneg_left hAN (by norm_num)
    _ ≤ nearS2 F g N κ' a' γ' / nearS1 F g N κ' a' γ' := hrat
    _ ≤ |Polynomial.quadLFunctionReal P (1 / 2 + κ / Real.log (g : ℝ))| := hP

/-- **Theorem 1.2 (`arXiv:2609.18452v2`, `\label{main rel near central}`)**:
for every odd-characteristic finite field `F`, `κ > 0`, `ε ∈ (0, 1 / 2)`, and `δ > 0`,
for all sufficiently large `g` there exists `P ∈ monicIrreduciblesFinset F (2 * g + 1)` with
`|L(1 / 2 + κ / ln g, χ_P)| ≥ exp((e^{-3κ} √((1 / 2 - ε) ln q) - δ) √(g ln₂ g / ln g))`. -/
theorem theorem_1_2 (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {κ ε δ : ℝ} (hκ : 0 < κ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀,
      ∃ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        Real.exp ((Real.exp (-3 * κ) * Real.sqrt ((1 / 2 - ε) * Real.log (Nat.card F)) - δ) *
          Real.sqrt ((g : ℝ) * Real.log (Real.log g) / Real.log g)) ≤
          |Polynomial.quadLFunctionReal P (1 / 2 + κ / Real.log g)| := by
  obtain ⟨g₀, hg₀⟩ := theorem_1_2_sharp F h2 hκ hε0 hε1
  refine ⟨g₀, fun g hg ↦ ?_⟩
  obtain ⟨P, hP, hle⟩ := hg₀ g hg
  refine ⟨P, hP, (Real.exp_le_exp.mpr ?_).trans hle⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Maximum (`Finset.sup'`) version of Theorem 1.2 over
`monicIrreduciblesFinset F (2 * g + 1)`. -/
theorem theorem_1_2_max (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {κ ε : ℝ} (hκ : 0 < κ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀,
      Real.exp (Real.exp (-3 * κ) * Real.sqrt ((1 / 2 - ε) * Real.log (Nat.card F)) *
        Real.sqrt ((g : ℝ) * Real.log (Real.log g) / Real.log g)) ≤
        (Polynomial.monicIrreduciblesFinset F (2 * g + 1)).sup'
          (by rw [← Finset.card_pos, Polynomial.card_monicIrreduciblesFinset]
              exact Polynomial.monicIrreducibleCount_pos F (by omega))
          (fun P ↦ |Polynomial.quadLFunctionReal P (1 / 2 + κ / Real.log g)|) := by
  obtain ⟨g₀, hg₀⟩ := theorem_1_2_sharp F h2 hκ hε0 hε1
  exact ⟨g₀, fun g hg ↦ let ⟨P, hP, hle⟩ := hg₀ g hg
    hle.trans
      (Finset.le_sup' (fun Q ↦ |Polynomial.quadLFunctionReal Q (1 / 2 + κ / Real.log g)|) hP)⟩

/-- Complex `quadLFunction` norm version of Theorem 1.2. -/
theorem theorem_1_2_complex (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {κ ε : ℝ} (hκ : 0 < κ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀,
      ∃ P ∈ Polynomial.monicIrreduciblesFinset F (2 * g + 1),
        Real.exp (Real.exp (-3 * κ) * Real.sqrt ((1 / 2 - ε) * Real.log (Nat.card F)) *
          Real.sqrt ((g : ℝ) * Real.log (Real.log g) / Real.log g)) ≤
          ‖Polynomial.quadLFunction P (1 / 2 + (κ : ℂ) / Real.log g)‖ := by
  obtain ⟨g₀, hg₀⟩ := theorem_1_2_sharp F h2 hκ hε0 hε1
  refine ⟨g₀, fun g hg ↦ ?_⟩
  obtain ⟨P, hP, hle⟩ := hg₀ g hg
  refine ⟨P, hP, hle.trans_eq ?_⟩
  have hcast : ((1 / 2 + κ / Real.log (g : ℝ) : ℝ) : ℂ) = 1 / 2 + (κ : ℂ) / Real.log (g : ℝ) := by
    push_cast; norm_num
  rw [← hcast, ← Polynomial.quadLFunctionReal_cast, Complex.norm_real, Real.norm_eq_abs]

end Theorem12

end

end Papers.arxiv_2609_18452

