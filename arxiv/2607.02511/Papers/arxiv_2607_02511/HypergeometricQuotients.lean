module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Papers.arxiv_2607_02511.HypergeometricKernels

/-!
# Quotients, Determinantal Inequalities, and Log-Convexity of Generalized Hypergeometric Series

This module formalizes Section 1 (Eq. (1)) and Subsection 3.1 of
`arXiv:2607.02511` in Lean with standard axioms.

## Source correspondence

* Section 1 (Eq. (1)): `kummer_quotient_log_deriv_x_nonpos`,
  `kummer_quotient_log_deriv_a_nonpos`, `kummer_quotient_log_deriv_c_nonneg`.
* Subsection 3.1: `hypergeom_quotient_sign_upper_upper`,
  `hypergeom_quotient_sign_lower_lower`, `hypergeom_quotient_sign_upper_lower`,
  `hypergeom_quotient_sign_lower_upper`, `hypergeom_mixed_and_determinant_upper_upper`,
  `hypergeom_mixed_and_determinant_lower_lower`, `hypergeom_mixed_and_determinant_upper_lower`,
  `gauss_two_one_determinant_upper_upper`, `kummer_one_one_determinant_upper_lower`,
  `hypergeom_lower_log_second_deriv_nonneg`, `convexOn_log_hypergeom_lower`,
  `monotoneOn_hypergeom_lower_shift_div`, `hypergeom_upper_kernel_deriv_integral_nonpos`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

/-! ### 1. One-Kernel Quotient Monotonicity & Two-Kernel Mixed Sign Rules (§3.1) -/

private lemma pos_update_one {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 < v i) (k : Fin m)
    {s : ℝ} (hs : 0 < s) (i : Fin m) : 0 < Function.update v k s i := by
  by_cases h : i = k <;> simp [h, hv i, hs]

private lemma pos_update_two {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 < v i)
    {k₁ k₂ : Fin m} (_hk : k₁ ≠ k₂) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (i : Fin m) :
    0 < Function.update (Function.update v k₁ s₁) k₂ s₂ i :=
  pos_update_one (pos_update_one hv k₁ hs₁) k₂ hs₂ i

private lemma prod_ascPochhammer_update_one {m : ℕ} (v : Fin m → ℝ) (k : Fin m) (l : ℝ) (n : ℕ) :
    ∏ i : Fin m, (ascPochhammer ℝ n).eval (Function.update v k l i) =
      (∏ i : Fin m, (ascPochhammer ℝ n).eval (Function.update v k 1 i)) *
        (ascPochhammer ℝ n).eval l / (n.factorial : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), ← ascPochhammer_eval_one,
    ← Finset.mul_prod_erase Finset.univ
      (fun i : Fin m ↦ (ascPochhammer ℝ n).eval (Function.update v k l i)) (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ
      (fun i : Fin m ↦ (ascPochhammer ℝ n).eval (Function.update v k 1 i)) (Finset.mem_univ k),
    Function.update_self, Function.update_self,
    Finset.prod_congr (g := fun i : Fin m ↦ (ascPochhammer ℝ n).eval (Function.update v k 1 i))
      rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1,
        Function.update_of_ne (Finset.mem_erase.mp hi).1]]
  ring

private lemma prod_ascPochhammer_update_two {m : ℕ} (v : Fin m → ℝ) {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂)
    (l θ : ℝ) (n : ℕ) :
    ∏ i : Fin m, (ascPochhammer ℝ n).eval (Function.update (Function.update v k₁ l) k₂ θ i) =
      (∏ i : Fin m, (ascPochhammer ℝ n).eval (Function.update (Function.update v k₁ 1) k₂ 1 i)) *
        (ascPochhammer ℝ n).eval l * (ascPochhammer ℝ n).eval θ / ((n.factorial : ℝ) ^ 2) := by
  rw [prod_ascPochhammer_update_one (Function.update v k₁ l) k₂ θ n,
    prod_ascPochhammer_update_one (Function.update v k₁ 1) k₂ 1 n, ascPochhammer_eval_one,
    Function.update_comm hk, prod_ascPochhammer_update_one (Function.update v k₂ 1) k₁ l n]
  conv_rhs => rw [Function.update_comm hk]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma generalizedCoeff_factor_upper_upper {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) (l θ x : ℝ) (n : ℕ) :
    Hypergeometric.generalizedCoeff (Function.update (Function.update a i₁ l) i₂ θ) b x n =
      (Hypergeometric.generalizedCoeff (Function.update (Function.update a i₁ 1) i₂ 1) b 1 n /
        ((n.factorial : ℝ) ^ 2)) * pochFactor true l n * pochFactor true θ n * x ^ n := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    prod_ascPochhammer_update_two a hi l θ n, pochFactor_true, pochFactor_true]
  simp only [one_pow, mul_one]; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma generalizedCoeff_factor_lower_lower {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    {j₁ j₂ : Fin q} (hj : j₁ ≠ j₂) (l θ x : ℝ) (n : ℕ) :
    Hypergeometric.generalizedCoeff a (Function.update (Function.update b j₁ l) j₂ θ) x n =
      (Hypergeometric.generalizedCoeff a (Function.update (Function.update b j₁ 1) j₂ 1) 1 n *
        ((n.factorial : ℝ) ^ 2)) * pochFactor false l n * pochFactor false θ n * x ^ n := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    prod_ascPochhammer_update_two b hj l θ n, pochFactor_false, pochFactor_false]
  simp only [one_pow, mul_one]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma generalizedCoeff_factor_upper_lower {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (i₀ : Fin p) (j₀ : Fin q) (l θ x : ℝ) (n : ℕ) :
    Hypergeometric.generalizedCoeff (Function.update a i₀ l) (Function.update b j₀ θ) x n =
      Hypergeometric.generalizedCoeff (Function.update a i₀ 1) (Function.update b j₀ 1) 1 n *
        pochFactor true l n * pochFactor false θ n * x ^ n := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    prod_ascPochhammer_update_one a i₀ l n, prod_ascPochhammer_update_one b j₀ θ n,
    pochFactor_true, pochFactor_false]
  simp only [one_pow, mul_one]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma hypergeom_two_slot_all {p q : ℕ} {C₀ : ℕ → ℝ} (hC₀ : ∀ n, 0 < C₀ n)
    (isUpper₁ isUpper₂ : Bool) (sg : ℝ)
    (hsg : (if isUpper₁ then 1 else -1) * (if isUpper₂ then 1 else -1) = sg)
    {x : ℝ} (hx0 : 0 < x) (hconv : HypergeomConverges p q x)
    (a' : ℝ → ℝ → Fin p → ℝ) (b' : ℝ → ℝ → Fin q → ℝ)
    (hb'_pos : ∀ s₁ > 0, ∀ s₂ > 0, ∀ j, 0 < b' s₁ s₂ j)
    (hfac : ∀ s₁ s₂ y n, Hypergeometric.generalizedCoeff (a' s₁ s₂) (b' s₁ s₂) y n =
      C₀ n * pochFactor isUpper₁ s₁ n * pochFactor isUpper₂ s₂ n * y ^ n) :
    TwoSlotSignProps sg (fun s₁ s₂ ↦ Hypergeometric.generalized (a' s₁ s₂) (b' s₁ s₂) x) := by
  obtain ⟨r, ⟨_, hr_conv⟩, hxr⟩ := exists_gt_mem_hypergeomDomain ⟨hx0, hconv⟩
  exact hsg ▸ two_slot_props hC₀ isUpper₁ isUpper₂ hx0
    (hasMixedRegularity_poch_two hC₀ isUpper₁ isUpper₂ hx0 hxr fun s₁ hs₁ s₂ hs₂ ↦
      (summable_generalized_of_converges _ (hb'_pos s₁ hs₁ s₂ hs₂) hr_conv).congr (hfac s₁ s₂ r))
    (fun s₁ s₂ ↦ Hypergeometric.generalized (a' s₁ s₂) (b' s₁ s₂) x)
    fun s₁ _ s₂ _ ↦ (Hypergeometric.generalized_def _ _ _).trans (tsum_congr (hfac s₁ s₂ x))

private lemma hypergeom_slot_uu {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) :
    TwoSlotSignProps 1 (fun s₁ s₂ ↦
      Hypergeometric.generalized (Function.update (Function.update a i₁ s₁) i₂ s₂) b x) :=
  hypergeom_two_slot_all
    (fun n ↦ div_pos (generalizedCoeff_pos (pos_update_two ha hi zero_lt_one zero_lt_one) hb
      zero_lt_one n) (by positivity))
    true true 1 (by norm_num) hx0 hconv
    (fun s₁ s₂ ↦ Function.update (Function.update a i₁ s₁) i₂ s₂)
    (fun _ _ ↦ b) (fun _ _ _ _ ↦ hb) (generalizedCoeff_factor_upper_upper a b hi)

private lemma hypergeom_slot_ll {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {j₁ j₂ : Fin q} (hj : j₁ ≠ j₂) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) :
    TwoSlotSignProps 1 (fun s₁ s₂ ↦
      Hypergeometric.generalized a (Function.update (Function.update b j₁ s₁) j₂ s₂) x) :=
  hypergeom_two_slot_all
    (fun n ↦ mul_pos (generalizedCoeff_pos ha (pos_update_two hb hj zero_lt_one zero_lt_one)
      zero_lt_one n) (by positivity))
    false false 1 (by norm_num) hx0 hconv (fun _ _ ↦ a)
    (fun s₁ s₂ ↦ Function.update (Function.update b j₁ s₁) j₂ s₂)
    (fun _ hs₁ _ hs₂ ↦ pos_update_two hb hj hs₁ hs₂) (generalizedCoeff_factor_lower_lower a b hj)

private lemma hypergeom_slot_ul {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (i₀ : Fin p) (j₀ : Fin q) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) :
    TwoSlotSignProps (-1) (fun s₁ s₂ ↦
      Hypergeometric.generalized (Function.update a i₀ s₁) (Function.update b j₀ s₂) x) :=
  hypergeom_two_slot_all
    (fun n ↦ generalizedCoeff_pos (pos_update_one ha i₀ zero_lt_one)
      (pos_update_one hb j₀ zero_lt_one) zero_lt_one n)
    true false (-1) (by norm_num) hx0 hconv (fun s₁ _ ↦ Function.update a i₀ s₁)
    (fun _ s₂ ↦ Function.update b j₀ s₂) (fun _ _ _ hs₂ ↦ pos_update_one hb j₀ hs₂)
    (generalizedCoeff_factor_upper_lower a b i₀ j₀)

/-- One-kernel quotient monotonicity for ${}_pF_q$ with two distinct upper parameters
($\lambda = a_{i_1}$, $\theta = a_{i_2}$): $\mathrm{sgn}(\theta_1 - \theta_2)\,
\partial_\lambda Q_{\lambda;\theta_1,\theta_2}(x) \ge 0$. -/
theorem hypergeom_quotient_sign_upper_upper {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) {l θ₁ θ₂ : ℝ} (hl : 0 < l)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    0 ≤ sgn (θ₁ - θ₂) * deriv (fun r ↦
      Hypergeometric.generalized (Function.update (Function.update a i₁ r) i₂ θ₁) b x /
        Hypergeometric.generalized (Function.update (Function.update a i₁ r) i₂ θ₂) b x) l := by
  simpa only [one_mul] using (hypergeom_slot_uu ha hb hi hx0 hconv).quotient_sign hl hθ₁ hθ₂

/-- One-kernel quotient monotonicity for ${}_pF_q$ with two distinct lower parameters
($\lambda = b_{j_1}$, $\theta = b_{j_2}$): $\mathrm{sgn}(\theta_1 - \theta_2)\,
\partial_\lambda Q_{\lambda;\theta_1,\theta_2}(x) \ge 0$. -/
theorem hypergeom_quotient_sign_lower_lower {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {j₁ j₂ : Fin q} (hj : j₁ ≠ j₂) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) {l θ₁ θ₂ : ℝ} (hl : 0 < l)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    0 ≤ sgn (θ₁ - θ₂) * deriv (fun r ↦
      Hypergeometric.generalized a (Function.update (Function.update b j₁ r) j₂ θ₁) x /
        Hypergeometric.generalized a (Function.update (Function.update b j₁ r) j₂ θ₂) x) l := by
  simpa only [one_mul] using (hypergeom_slot_ll ha hb hj hx0 hconv).quotient_sign hl hθ₁ hθ₂

/-- One-kernel quotient monotonicity for ${}_pF_q$ with an upper monotonicity parameter
$\lambda = a_{i_0}$ and a lower shifted parameter $\theta = b_{j_0}$:
$\mathrm{sgn}(\theta_1 - \theta_2)\,\partial_\lambda Q_{\lambda;\theta_1,\theta_2}(x) \le 0$. -/
theorem hypergeom_quotient_sign_upper_lower {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (i₀ : Fin p) (j₀ : Fin q) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) {l θ₁ θ₂ : ℝ} (hl : 0 < l)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    sgn (θ₁ - θ₂) * deriv (fun r ↦
      Hypergeometric.generalized (Function.update a i₀ r) (Function.update b j₀ θ₁) x /
        Hypergeometric.generalized (Function.update a i₀ r) (Function.update b j₀ θ₂) x) l ≤ 0 := by
  linarith [(hypergeom_slot_ul ha hb i₀ j₀ hx0 hconv).quotient_sign hl hθ₁ hθ₂]

/-- One-kernel quotient monotonicity for ${}_pF_q$ with a lower monotonicity parameter
$\lambda = b_{j_0}$ and an upper shifted parameter $\theta = a_{i_0}$:
$\mathrm{sgn}(\theta_1 - \theta_2)\,\partial_\lambda Q_{\lambda;\theta_1,\theta_2}(x) \le 0$. -/
theorem hypergeom_quotient_sign_lower_upper {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (j₀ : Fin q) (i₀ : Fin p) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) {l θ₁ θ₂ : ℝ} (hl : 0 < l)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    sgn (θ₁ - θ₂) * deriv (fun r ↦
      Hypergeometric.generalized (Function.update a i₀ θ₁) (Function.update b j₀ r) x /
        Hypergeometric.generalized (Function.update a i₀ θ₂) (Function.update b j₀ r) x) l ≤ 0 := by
  have h := (hypergeom_two_slot_all
    (fun n ↦ generalizedCoeff_pos (pos_update_one ha i₀ zero_lt_one)
      (pos_update_one hb j₀ zero_lt_one) zero_lt_one n)
    false true (-1) (by norm_num) hx0 hconv (fun _ s₂ ↦ Function.update a i₀ s₂)
    (fun s₁ _ ↦ Function.update b j₀ s₁) (fun _ hs₁ _ _ ↦ pos_update_one hb j₀ hs₁)
    (fun s₁ s₂ y n ↦ by
      rw [generalizedCoeff_factor_upper_lower a b i₀ j₀ s₂ s₁ y n]; ring))
  linarith [h.quotient_sign hl hθ₁ hθ₂]

/-- Two-kernel mixed log-derivative sign rule and $2 \times 2$ log-supermodular determinant for
distinct upper parameters of ${}_pF_q$. -/
theorem hypergeom_mixed_and_determinant_upper_upper {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) :
    (∀ l > 0, ∀ θ > 0, 0 ≤ deriv (fun θ' ↦ deriv (fun l' ↦
      Real.log (Hypergeometric.generalized
        (Function.update (Function.update a i₁ l') i₂ θ') b x)) l) θ) ∧
    (∀ l₁ > 0, ∀ l₂ > 0, ∀ θ₁ > 0, ∀ θ₂ > 0, l₁ ≤ l₂ → θ₁ ≤ θ₂ →
      Hypergeometric.generalized (Function.update (Function.update a i₁ l₁) i₂ θ₂) b x *
        Hypergeometric.generalized (Function.update (Function.update a i₁ l₂) i₂ θ₁) b x ≤
      Hypergeometric.generalized (Function.update (Function.update a i₁ l₂) i₂ θ₂) b x *
        Hypergeometric.generalized (Function.update (Function.update a i₁ l₁) i₂ θ₁) b x) := by
  simpa only [one_mul, sub_nonneg] using
    (hypergeom_slot_uu ha hb hi hx0 hconv).mixed_and_determinant

/-- Two-kernel mixed log-derivative sign rule and $2 \times 2$ log-supermodular determinant for
distinct lower parameters of ${}_pF_q$. -/
theorem hypergeom_mixed_and_determinant_lower_lower {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {j₁ j₂ : Fin q} (hj : j₁ ≠ j₂) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) :
    (∀ l > 0, ∀ θ > 0, 0 ≤ deriv (fun θ' ↦ deriv (fun l' ↦
      Real.log (Hypergeometric.generalized
        a (Function.update (Function.update b j₁ l') j₂ θ') x)) l) θ) ∧
    (∀ l₁ > 0, ∀ l₂ > 0, ∀ θ₁ > 0, ∀ θ₂ > 0, l₁ ≤ l₂ → θ₁ ≤ θ₂ →
      Hypergeometric.generalized a (Function.update (Function.update b j₁ l₁) j₂ θ₂) x *
        Hypergeometric.generalized a (Function.update (Function.update b j₁ l₂) j₂ θ₁) x ≤
      Hypergeometric.generalized a (Function.update (Function.update b j₁ l₂) j₂ θ₂) x *
        Hypergeometric.generalized a (Function.update (Function.update b j₁ l₁) j₂ θ₁) x) := by
  simpa only [one_mul, sub_nonneg] using
    (hypergeom_slot_ll ha hb hj hx0 hconv).mixed_and_determinant

/-- Two-kernel mixed log-derivative sign rule and $2 \times 2$ log-submodular determinant for
an upper parameter and a lower parameter of ${}_pF_q$. -/
theorem hypergeom_mixed_and_determinant_upper_lower {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (i₀ : Fin p) (j₀ : Fin q) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) :
    (∀ l > 0, ∀ θ > 0, deriv (fun θ' ↦ deriv (fun l' ↦
      Real.log (Hypergeometric.generalized
        (Function.update a i₀ l') (Function.update b j₀ θ') x)) l) θ ≤ 0) ∧
    (∀ l₁ > 0, ∀ l₂ > 0, ∀ θ₁ > 0, ∀ θ₂ > 0, l₁ ≤ l₂ → θ₁ ≤ θ₂ →
      Hypergeometric.generalized (Function.update a i₀ l₂) (Function.update b j₀ θ₂) x *
        Hypergeometric.generalized (Function.update a i₀ l₁) (Function.update b j₀ θ₁) x ≤
      Hypergeometric.generalized (Function.update a i₀ l₁) (Function.update b j₀ θ₂) x *
        Hypergeometric.generalized (Function.update a i₀ l₂) (Function.update b j₀ θ₁) x) := by
  simpa only [neg_one_mul, Left.nonneg_neg_iff, sub_nonpos] using
    (hypergeom_slot_ul ha hb i₀ j₀ hx0 hconv).mixed_and_determinant

/-- Upper–upper Gauss ${}_2F_1$ determinantal inequality (§3.1): for $0 < x < 1$, $a, b, c > 0$,
and $\alpha, \beta \ge 0$,
${}_2F_1(a + \alpha, b + \beta; c; x)\,{}_2F_1(a, b; c; x) -
{}_2F_1(a, b + \beta; c; x)\,{}_2F_1(a + \alpha, b; c; x) \ge 0$. -/
theorem gauss_two_one_determinant_upper_upper {a b c α β x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ ordinaryHypergeometric (a + α) (b + β) c x * ordinaryHypergeometric a b c x -
      ordinaryHypergeometric a (b + β) c x * ordinaryHypergeometric (a + α) b c x := by
  have hdet := (hypergeom_mixed_and_determinant_upper_upper (a := ![a, b]) (b := ![c])
    (fun i : Fin 2 ↦ by fin_cases i <;> assumption) (fun j : Fin 1 ↦ by fin_cases j; exact hc)
    (by decide : (0 : Fin 2) ≠ 1) hx0 (Or.inr ⟨rfl, abs_lt.mpr ⟨by linarith, hx1⟩⟩)).2
    a ha (a + α) (by linarith) b hb (b + β) (by linarith) (by linarith) (by linarith)
  simp only [show ∀ u v : ℝ, Function.update (Function.update (![a, b] : Fin 2 → ℝ) 0 u) 1 v =
    ![u, v] by intro _ _; ext i; fin_cases i <;> rfl,
    Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric] at hdet; linarith

/-- For $c > 0$, the generalized hypergeometric series ${}_1F_1(a; c; x)$ coincides with
canonical `Real.kummerM a c x`. -/
theorem generalized_one_one_eq_real_kummerM {a c x : ℝ} (hc : 0 < c) :
    Hypergeometric.generalized ![a] ![c] x = Real.kummerM a c x := by
  have hcb : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n h ↦
    (add_pos_of_pos_of_nonneg hc (Nat.cast_nonneg n)).ne'
      (Complex.ofReal_eq_zero.mp (by simpa using h))
  have hterm : (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a : ℂ) /
      ((ascPochhammer ℂ n).eval (c : ℂ) * (n.factorial : ℂ)) * (x : ℂ) ^ n) =
      fun n : ℕ ↦ ((Hypergeometric.generalizedCoeff ![a] ![c] x n : ℝ) : ℂ) := by
    ext n
    have hp : ∀ t : ℝ, (((ascPochhammer ℝ n).eval t : ℝ) : ℂ) =
        (ascPochhammer ℂ n).eval (t : ℂ) := fun t ↦ by
      induction n with
      | zero => simp
      | succ k ih => simp [ascPochhammer_succ_eval, ih]
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, hp]
    ring
  have hsum := Complex.hasSum_kummerM (a : ℂ) hcb (x : ℂ)
  rw [hterm, Real.complex_kummerM_ofReal] at hsum
  apply Complex.ofReal_inj.mp
  rw [Hypergeometric.generalized_def, Complex.ofReal_tsum]
  exact hsum.tsum_eq

private lemma real_kummerM_pos_of_nonneg {a c x : ℝ} (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) :
    0 < Real.kummerM a c x :=
  generalized_one_one_eq_real_kummerM hc ▸ generalized_pos
    (fun i ↦ by fin_cases i; exact ha) (fun j ↦ by fin_cases j; exact hc) hx (Or.inl le_rfl)

/-- Upper–lower Kummer ${}_1F_1$ determinantal inequality (§3.1): for $x > 0$, $a, c > 0$, and
$\alpha, \beta \ge 0$,
$M(a + \alpha; c + \beta; x)\,M(a; c; x) - M(a; c + \beta; x)\,M(a + \alpha; c; x) \le 0$. -/
theorem kummer_one_one_determinant_upper_lower {a c α β x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx : 0 < x) :
    Real.kummerM (a + α) (c + β) x * Real.kummerM a c x -
      Real.kummerM a (c + β) x * Real.kummerM (a + α) c x ≤ 0 := by
  have hcβ : 0 < c + β := by linarith
  have hdet := (hypergeom_mixed_and_determinant_upper_lower (a := ![a]) (b := ![c])
    (fun i : Fin 1 ↦ by fin_cases i; exact ha) (fun j : Fin 1 ↦ by fin_cases j; exact hc)
    0 0 hx (Or.inl le_rfl)).2 a ha (a + α) (by linarith) c hc (c + β) hcβ
    (by linarith) (by linarith)
  simp only [show ∀ z v : ℝ, Function.update (![z] : Fin 1 → ℝ) 0 v = ![v] by
    intro _ _; ext i; fin_cases i; rfl, generalized_one_one_eq_real_kummerM hc,
    generalized_one_one_eq_real_kummerM hcβ] at hdet
  linarith

/-! ### 2. Lower-Parameter Log-Convexity and Upper-Parameter Sign Contrast (§3.1) -/

private lemma generalizedCoeff_factor_lower_one {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (j₀ : Fin q) (l x : ℝ) (n : ℕ) :
    Hypergeometric.generalizedCoeff a (Function.update b j₀ l) x n =
      (Hypergeometric.generalizedCoeff a (Function.update b j₀ 1) 1 n * (n.factorial : ℝ)) *
        pochFactor false l n * x ^ n := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    prod_ascPochhammer_update_one b j₀ l n, pochFactor_false]
  simp only [one_pow, mul_one]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma generalizedCoeff_factor_upper_one {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (i₀ : Fin p) (l x : ℝ) (n : ℕ) :
    Hypergeometric.generalizedCoeff (Function.update a i₀ l) b x n =
      (Hypergeometric.generalizedCoeff (Function.update a i₀ 1) b 1 n / (n.factorial : ℝ)) *
        pochFactor true l n * x ^ n := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    prod_ascPochhammer_update_one a i₀ l n, pochFactor_true]
  simp only [one_pow, mul_one]; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma hypergeom_slot_props {p q : ℕ} {C₀ : ℕ → ℝ} (hC₀ : ∀ n, 0 < C₀ n)
    (isUpper : Bool) {x : ℝ} (hx0 : 0 < x) (hconv : HypergeomConverges p q x)
    (a' : ℝ → Fin p → ℝ) (b' : ℝ → Fin q → ℝ) (hb'_pos : ∀ s > 0, ∀ j, 0 < b' s j)
    (hfac : ∀ s y n, Hypergeometric.generalizedCoeff (a' s) (b' s) y n =
      C₀ n * pochFactor isUpper s n * y ^ n) :
    (∀ {l : ℝ}, 0 < l →
      let P := oneParamLaw Measure.count Set.univ
        (fun r n ↦ Hypergeometric.generalizedCoeff (a' r) (b' r) x n) l
      deriv (deriv (fun r ↦ Real.log (Hypergeometric.generalized (a' r) (b' r) x))) l =
        Var[signedHypergeomKernel isUpper l; P] +
          ∫ n, deriv (fun r ↦ signedHypergeomKernel isUpper r n) l ∂P) ∧
    (isUpper = false → ConvexOn ℝ (Set.Ioi 0)
      (fun r ↦ Real.log (Hypergeometric.generalized (a' r) (b' r) x))) := by
  obtain ⟨r, ⟨_, hr_conv⟩, hxr⟩ := exists_gt_mem_hypergeomDomain ⟨hx0, hconv⟩
  have hsum_r : ∀ s > 0, Summable (fun n : ℕ ↦ C₀ n * pochFactor isUpper s n * r ^ n) :=
    fun s hs ↦ (summable_generalized_of_converges (a' s) (hb'_pos s hs) hr_conv).congr (hfac s r)
  have hreg := hasParamRegularity_poch_one hC₀ isUpper hx0 hxr hsum_r
  have hdom := hasDerivDomination_kernel_mul_poch_one hC₀ isUpper hx0 hxr hsum_r
  have hfun_eq : (fun s ↦ Real.log (Hypergeometric.generalized (a' s) (b' s) x)) =
      fun s ↦ Real.log (oneParamIntegral Measure.count Set.univ
        (fun u n ↦ C₀ n * pochFactor isUpper u n * x ^ n) s) := by
    ext s; rw [oneParamIntegral_count_univ, Hypergeometric.generalized_def]
    exact congrArg Real.log (tsum_congr (hfac s x))
  have hd_ker : ∀ {s : ℝ}, 0 < s → ∀ n : ℕ, deriv (fun t ↦ oneParamKernel
      (fun u k ↦ C₀ k * pochFactor isUpper u k * x ^ k) t n) s =
      deriv (fun t ↦ signedHypergeomKernel isUpper t n) s := fun {s} hs n ↦
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
      exact oneParamKernel_poch_one_eq hC₀ isUpper hx0 ht n)
  refine ⟨fun {l} hl ↦ ?_, fun hfalse ↦ ?_⟩
  · dsimp only
    have hlaw_eq : oneParamLaw Measure.count Set.univ
        (fun u n ↦ C₀ n * pochFactor isUpper u n * x ^ n) l =
        oneParamLaw Measure.count Set.univ
          (fun u n ↦ Hypergeometric.generalizedCoeff (a' u) (b' u) x n) l := by
      congr 1; ext u n; exact (hfac u x n).symm
    rw [hfun_eq, deriv_deriv_log_oneParamIntegral_eq_variance_add_integral
      MeasurableSet.univ (by simp) isOpen_Ioi hreg hdom hl, hlaw_eq,
      funext (oneParamKernel_poch_one_eq hC₀ isUpper hx0 hl)]
    simp_rw [hd_ker hl]
  · subst hfalse; rw [hfun_eq]
    exact convexOn_log_oneParamIntegral_of_deriv_kernel_nonneg MeasurableSet.univ (by simp)
      isOpen_Ioi (convex_Ioi 0) hreg hdom fun s hs n _ ↦ by
        rw [hd_ker hs n]; exact deriv_hypergeomLowerKernel_nonneg hs n

/-- Second logarithmic derivative identity for a lower parameter $b_{j_0} = \lambda > 0$ of
${}_pF_q$: $\partial_\lambda^2 \log {}_pF_q = \mathrm{Var}_{P_\lambda}(K_\lambda^{\mathrm{low}}) +
\mathbb{E}_{P_\lambda}[\partial_\lambda K_\lambda^{\mathrm{low}}]$. -/
theorem hypergeom_lower_log_second_deriv_eq_variance_add_integral {p q : ℕ} {a : Fin p → ℝ}
    {b : Fin q → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (j₀ : Fin q) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) {l : ℝ} (hl : 0 < l) :
    let P := oneParamLaw Measure.count Set.univ
      (fun r n ↦ Hypergeometric.generalizedCoeff a (Function.update b j₀ r) x n) l
    deriv (deriv (fun r ↦ Real.log (Hypergeometric.generalized a (Function.update b j₀ r) x))) l =
      Var[hypergeomLowerKernel l; P] +
        ∫ n, deriv (fun r ↦ hypergeomLowerKernel r n) l ∂P :=
  (hypergeom_slot_props
    (fun k ↦ mul_pos (generalizedCoeff_pos ha (pos_update_one hb j₀ zero_lt_one) zero_lt_one k)
      (by positivity)) false hx0 hconv (fun _ ↦ a) (fun s ↦ Function.update b j₀ s)
    (fun _ hs ↦ pos_update_one hb j₀ hs) (generalizedCoeff_factor_lower_one a b j₀)).1 hl

/-- Lower-parameter log-convexity curvature inequality (§3.1): for any lower parameter
$b_{j_0} = \lambda > 0$ of ${}_pF_q$, $\partial_\lambda^2 \log {}_pF_q \ge 0$. -/
theorem hypergeom_lower_log_second_deriv_nonneg {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (j₀ : Fin q) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) {l : ℝ} (hl : 0 < l) :
    0 ≤ deriv (deriv (fun r ↦
      Real.log (Hypergeometric.generalized a (Function.update b j₀ r) x))) l :=
  (hypergeom_lower_log_second_deriv_eq_variance_add_integral ha hb j₀ hx0 hconv hl).symm ▸
    add_nonneg (variance_nonneg _ _)
      (integral_nonneg fun n ↦ deriv_hypergeomLowerKernel_nonneg hl n)

/-- Log-convexity of ${}_pF_q$ in each lower parameter $b_{j_0} > 0$ (§3.1). -/
theorem convexOn_log_hypergeom_lower {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (j₀ : Fin q) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) :
    ConvexOn ℝ (Set.Ioi 0)
      (fun r ↦ Real.log (Hypergeometric.generalized a (Function.update b j₀ r) x)) :=
  (hypergeom_slot_props
    (fun k ↦ mul_pos (generalizedCoeff_pos ha (pos_update_one hb j₀ zero_lt_one) zero_lt_one k)
      (by positivity)) false hx0 hconv (fun _ ↦ a) (fun s ↦ Function.update b j₀ s)
    (fun _ hs ↦ pos_update_one hb j₀ hs) (generalizedCoeff_factor_lower_one a b j₀)).2 rfl

/-- Monotonicity of the lower-parameter shifted quotient
$\lambda \mapsto {}_pF_q(\mathbf{a}; \dots, \lambda + \delta, \dots; x) /
{}_pF_q(\mathbf{a}; \dots, \lambda, \dots; x)$ on $(0, \infty)$ for $\delta \ge 0$ (§3.1). -/
theorem monotoneOn_hypergeom_lower_shift_div {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (j₀ : Fin q) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) {δ : ℝ} (hδ : 0 ≤ δ) :
    MonotoneOn (fun r ↦
      Hypergeometric.generalized a (Function.update b j₀ (r + δ)) x /
        Hypergeometric.generalized a (Function.update b j₀ r) x) (Set.Ioi 0) := by
  simpa only [show {r ∈ Set.Ioi (0 : ℝ) | r + δ ∈ Set.Ioi (0 : ℝ)} = Set.Ioi 0 by
      ext r; simp only [Set.mem_ofPred_eq, mem_Ioi]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩]
    using monotoneOn_div_shift_of_convexOn_log (convexOn_log_hypergeom_lower ha hb j₀ hx0 hconv)
      (fun r hr ↦ generalized_pos ha (pos_update_one hb j₀ hr) hx0.le hconv) hδ

/-- Second logarithmic derivative identity for an upper parameter $a_{i_0} = \lambda > 0$ of
${}_pF_q$: $\partial_\lambda^2 \log {}_pF_q = \mathrm{Var}_{P_\lambda}(K_\lambda^{\mathrm{up}}) +
\mathbb{E}_{P_\lambda}[\partial_\lambda K_\lambda^{\mathrm{up}}]$. -/
theorem hypergeom_upper_log_second_deriv_eq_variance_add_integral {p q : ℕ} {a : Fin p → ℝ}
    {b : Fin q → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (i₀ : Fin p) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) {l : ℝ} (hl : 0 < l) :
    let P := oneParamLaw Measure.count Set.univ
      (fun r n ↦ Hypergeometric.generalizedCoeff (Function.update a i₀ r) b x n) l
    deriv (deriv (fun r ↦ Real.log (Hypergeometric.generalized (Function.update a i₀ r) b x))) l =
      Var[hypergeomUpperKernel l; P] +
        ∫ n, deriv (fun r ↦ hypergeomUpperKernel r n) l ∂P :=
  (hypergeom_slot_props
    (fun n ↦ div_pos (generalizedCoeff_pos (pos_update_one ha i₀ zero_lt_one) hb zero_lt_one n)
      (Nat.cast_pos.mpr n.factorial_pos)) true hx0 hconv
    (fun s ↦ Function.update a i₀ s) (fun _ ↦ b) (fun _ _ ↦ hb)
    (generalizedCoeff_factor_upper_one a b i₀)).1 hl

/-- Upper-parameter sign contrast (§3.1): in the second log-derivative
$\partial_\lambda^2 \log {}_pF_q = \mathrm{Var}_{P_\lambda}(K_\lambda^{\mathrm{up}}) +
\mathbb{E}_{P_\lambda}[\partial_\lambda K_\lambda^{\mathrm{up}}]$, the induced law $P_\lambda$
is a probability measure, the decomposition holds, the kernel-derivative expectation is nonpositive,
and the variance term is strictly positive. -/
theorem hypergeom_upper_kernel_deriv_integral_nonpos {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (i₀ : Fin p) {x : ℝ}
    (hx0 : 0 < x) (hconv : HypergeomConverges p q x) {l : ℝ} (hl : 0 < l) :
    let P := oneParamLaw Measure.count Set.univ
      (fun r n ↦ Hypergeometric.generalizedCoeff (Function.update a i₀ r) b x n) l
    IsProbabilityMeasure P ∧
      deriv (deriv (fun r ↦
        Real.log (Hypergeometric.generalized (Function.update a i₀ r) b x))) l =
          Var[hypergeomUpperKernel l; P] +
            ∫ n, deriv (fun r ↦ hypergeomUpperKernel r n) l ∂P ∧
      (∫ n, deriv (fun r ↦ hypergeomUpperKernel r n) l ∂P) ≤ 0 ∧
      0 < Var[hypergeomUpperKernel l; P] := by
  dsimp only
  let w : ℝ → ℝ → ℕ → ℝ := fun r _ n ↦
    Hypergeometric.generalizedCoeff (Function.update a i₀ r) b x n
  let a' := Function.update a i₀ l
  have ha' : ∀ i, 0 < a' i := pos_update_one ha i₀ hl
  have hw_pos : ∀ n, 0 < w l 0 n := fun n ↦ generalizedCoeff_pos ha' hb hx0 n
  have hw_sum : Summable (w l 0) := summable_generalized_of_converges a' hb hconv
  have hw_int : IntegrableOn (w l 0) Set.univ Measure.count :=
    (integrable_count_iff.mpr hw_sum.norm).integrableOn
  have hΦ : 0 < weightIntegral Measure.count Set.univ w l 0 :=
    weightIntegral_pos MeasurableSet.univ (by simp) hw_int fun n _ ↦ hw_pos n
  have hprob : IsProbabilityMeasure (inducedLaw Measure.count Set.univ w l 0) :=
    isProbabilityMeasure_inducedLaw MeasurableSet.univ hw_int hΦ fun n _ ↦ (hw_pos n).le
  obtain ⟨r, ⟨hr0, hr_conv⟩, hxr⟩ := exists_gt_mem_hypergeomDomain ⟨hx0, hconv⟩
  have hqr_nn : 0 ≤ x / r := div_nonneg hx0.le hr0.le
  have hqr_lt : x / r < 1 := (div_lt_one hr0).mpr hxr
  have hsum_sq_geom : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * (x / r) ^ n := by
    simpa using (hasSum_sq_mul_geometric_of_norm_lt_one (r := x / r)
      (by rwa [Real.norm_of_nonneg hqr_nn])).summable
  obtain ⟨M, hM⟩ := hsum_sq_geom.tendsto_atTop_zero.bddAbove_range
  have hM_le : ∀ n : ℕ, (n : ℝ) ^ 2 * (x / r) ^ n ≤ M := fun n ↦ hM ⟨n, rfl⟩
  have hsum_r : Summable fun n : ℕ ↦ Hypergeometric.generalizedCoeff a' b r n :=
    summable_generalized_of_converges a' hb hr_conv
  have hw_x_eq : ∀ n : ℕ, w l 0 n =
      Hypergeometric.generalizedCoeff a' b r n * (x / r) ^ n := fun n ↦ by
    dsimp [w, a']
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def, div_pow]
    field_simp [hr0.ne']
  have hK_bd : ∀ n : ℕ, 0 ≤ hypergeomUpperKernel l n ∧
      hypergeomUpperKernel l n ≤ (n : ℝ) / l := fun n ↦ by
    rw [hypergeomUpperKernel_eq_sum_inv hl n]
    refine ⟨Finset.sum_nonneg fun k _ ↦ by positivity, ?_⟩
    calc ∑ k ∈ Finset.range n, 1 / (l + k)
        ≤ ∑ _k ∈ Finset.range n, 1 / l :=
          Finset.sum_le_sum fun k _ ↦ one_div_le_one_div_of_le hl (by linarith)
      _ = (n : ℝ) / l := by simp [div_eq_mul_inv]
  have hr_nn : ∀ n : ℕ, 0 ≤ Hypergeometric.generalizedCoeff a' b r n := fun n ↦
    (generalizedCoeff_pos ha' hb hr0 n).le
  have hK_int : Integrable (hypergeomUpperKernel l)
      (inducedLaw Measure.count Set.univ w l 0) := by
    refine (integrable_inducedLaw_iff MeasurableSet.univ hΦ
      (fun n _ ↦ (hw_pos n).le) hw_int.aestronglyMeasurable).mpr ?_
    refine (integrable_count_iff.mpr ((hsum_r.mul_left (M / l)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)).integrableOn
    have hK_n := hK_bd n
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_n.1, abs_of_pos (hw_pos n), hw_x_eq n]
    calc hypergeomUpperKernel l n * (Hypergeometric.generalizedCoeff a' b r n * (x / r) ^ n)
        ≤ ((n : ℝ) ^ 2 / l) * (Hypergeometric.generalizedCoeff a' b r n * (x / r) ^ n) :=
          mul_le_mul_of_nonneg_right (hK_n.2.trans (div_le_div_of_nonneg_right hn_sq hl.le))
            (mul_nonneg (hr_nn n) (pow_nonneg hqr_nn n))
      _ = Hypergeometric.generalizedCoeff a' b r n * ((n : ℝ) ^ 2 * (x / r) ^ n) / l := by ring
      _ ≤ Hypergeometric.generalizedCoeff a' b r n * M / l :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM_le n) (hr_nn n)) hl.le
      _ = M / l * Hypergeometric.generalizedCoeff a' b r n := by ring
  have hK2_int : Integrable (fun n ↦ hypergeomUpperKernel l n * hypergeomUpperKernel l n)
      (inducedLaw Measure.count Set.univ w l 0) := by
    refine (integrable_inducedLaw_iff MeasurableSet.univ hΦ
      (fun n _ ↦ (hw_pos n).le) hw_int.aestronglyMeasurable).mpr ?_
    refine (integrable_count_iff.mpr ((hsum_r.mul_left (M / l ^ 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)).integrableOn
    have hK_n := hK_bd n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hK_n.1 hK_n.1),
      abs_of_pos (hw_pos n), hw_x_eq n]
    calc (hypergeomUpperKernel l n * hypergeomUpperKernel l n) *
          (Hypergeometric.generalizedCoeff a' b r n * (x / r) ^ n)
        ≤ ((n : ℝ) / l * ((n : ℝ) / l)) *
            (Hypergeometric.generalizedCoeff a' b r n * (x / r) ^ n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hK_n.2 hK_n.2 hK_n.1 (div_nonneg (Nat.cast_nonneg n) hl.le))
            (mul_nonneg (hr_nn n) (pow_nonneg hqr_nn n))
      _ = Hypergeometric.generalizedCoeff a' b r n * ((n : ℝ) ^ 2 * (x / r) ^ n) / l ^ 2 := by ring
      _ ≤ Hypergeometric.generalizedCoeff a' b r n * M / l ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM_le n) (hr_nn n)) (sq_nonneg l)
      _ = M / l ^ 2 * Hypergeometric.generalizedCoeff a' b r n := by ring
  have hsupp : (inducedLaw Measure.count Set.univ w l 0).support.Nontrivial :=
    ⟨0, mem_support_inducedLaw_count trivial hΦ (hw_pos 0),
      1, mem_support_inducedLaw_count trivial hΦ (hw_pos 1), Nat.zero_ne_one⟩
  have hcov := chebyshev_covariance_pos MeasurableSet.univ
    (inducedLaw_compl_eq_zero MeasurableSet.univ w l 0) hK_int hK_int hK2_int
    (Or.inl (strictMonoOn_hypergeomUpperKernel hl))
    (Or.inl (strictMonoOn_hypergeomUpperKernel hl)) hsupp
  rw [monotonicitySign_hypergeomUpperKernel hl, one_mul, one_mul,
    covariance_self hK_int.aemeasurable] at hcov
  exact ⟨hprob, hypergeom_upper_log_second_deriv_eq_variance_add_integral ha hb i₀ hx0 hconv hl,
    integral_nonpos fun n ↦ deriv_hypergeomUpperKernel_nonpos hl n, hcov⟩

/-! ### 3. Section 1 Kummer Confluent Hypergeometric Quotients (Eq. (1)) -/

private lemma real_kummerM_eq_tsum_poch (a c x : ℝ) (hc : 0 < c) :
    Real.kummerM a c x = ∑' n : ℕ,
      (1 / (n.factorial : ℝ)) * pochFactor true a n * pochFactor false c n * x ^ n := by
  rw [← generalized_one_one_eq_real_kummerM hc, Hypergeometric.generalized_def]
  refine tsum_congr fun n ↦ ?_
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Matrix.cons_val_zero,
    pochFactor_true, pochFactor_false]
  ring

private lemma kummerM_summable_poch (a c r : ℝ) (hc : 0 < c) :
    Summable (fun n : ℕ ↦ (1 / (n.factorial : ℝ)) * pochFactor true a n *
      pochFactor false c n * r ^ n) :=
  (summable_generalized_of_le (p := 1) (q := 1) le_rfl (![a] : Fin 1 → ℝ)
    (b := (![c] : Fin 1 → ℝ)) (fun j ↦ by fin_cases j; exact hc) r).congr fun n ↦ by
      simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one,
        Matrix.cons_val_zero, pochFactor_true, pochFactor_false]; ring

private lemma kummer_mixed_regularity {x : ℝ} (hx : 0 < x) :
    HasMixedRegularity Measure.count Set.univ (Set.Ioi 0) (Set.Ioi 0)
      (fun l θ n ↦
        (1 / (n.factorial : ℝ)) * pochFactor true l n * pochFactor false θ n * x ^ n) :=
  hasMixedRegularity_poch_two (fun n ↦ by positivity) true false hx (by linarith : x < x + 1)
    fun s₁ _ s₂ hs₂ ↦ kummerM_summable_poch s₁ s₂ (x + 1) hs₂

private lemma differentiableAt_kummerM_of_reg {v : ℝ → ℕ → ℝ} {f : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hreg : HasParamRegularity Measure.count Set.univ (Set.Ioi 0) v)
    (heq : ∀ t > 0, f t = oneParamIntegral Measure.count Set.univ v t) :
    DifferentiableAt ℝ f t₀ :=
  (hreg.hasDerivAt_weightIntegral MeasurableSet.univ
    isOpen_Ioi ht₀).2.differentiableAt.congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t ht using heq t ht)

private lemma deriv_log_div_sign {f g : ℝ → ℝ} {x : ℝ} (hfx : 0 < f x) (hgx : 0 < g x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    (deriv (fun t ↦ f t / g t) x ≤ 0 → deriv (fun t ↦ Real.log (f t / g t)) x ≤ 0) ∧
    (0 ≤ deriv (fun t ↦ f t / g t) x → 0 ≤ deriv (fun t ↦ Real.log (f t / g t)) x) := by
  have hpos := div_pos hfx hgx
  rw [deriv.log (hf.fun_div hg hgx.ne') hpos.ne']
  exact ⟨fun hd ↦ div_nonpos_of_nonpos_of_nonneg hd hpos.le, fun hd ↦ div_nonneg hd hpos.le⟩

/-- First log-derivative sign in Eq. (1) (§1): for $a, c, \delta, x > 0$,
$\partial_x \log(M(a; c + \delta; x) / M(a; c; x)) \le 0$. -/
theorem kummer_quotient_log_deriv_x_nonpos {a c δ x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hδ : 0 < δ) (hx : 0 < x) :
    deriv (fun t ↦ Real.log (Real.kummerM a (c + δ) t / Real.kummerM a c t)) x ≤ 0 := by
  have hcδ : 0 < c + δ := by linarith
  let coeff : ℝ → ℕ → ℝ :=
    fun θ n ↦ (1 / (n.factorial : ℝ)) * pochFactor true a n * pochFactor false θ n
  have hcoeff_pos : ∀ {θ : ℝ}, 0 < θ → ∀ n : ℕ, 0 < coeff θ n := fun hθ n ↦
    mul_pos (mul_pos (by positivity) (pochFactor_pos true ha n)) (pochFactor_pos false hθ n)
  have hsum : ∀ {θ : ℝ}, 0 < θ → ∀ t ∈ Set.Ioi (0 : ℝ),
      Summable (fun n : ℕ ↦ coeff θ n * t ^ n) := fun hθ t _ ↦ kummerM_summable_poch a _ t hθ
  have hrat_eq : (fun n : ℕ ↦ coeff (c + δ) n / coeff c n) =
      fun n : ℕ ↦ pochFactor false (c + δ) n / pochFactor false c n := by
    ext n; dsimp only [coeff]; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero,
      (pochFactor_pos true ha n).ne', (pochFactor_pos false hc n).ne']
    exact mul_div_mul_left _ _ (pochFactor_pos true ha n).ne'
  have hres := powerSeries_quotient_sign_rule (θ₁ := c + δ) (θ₂ := c) isOpen_Ioi subset_rfl
    (hcoeff_pos hcδ) (hcoeff_pos hc) (hsum hcδ) (hsum hc)
    (fun b hb ↦ ⟨b + 1, Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hb]), by linarith⟩) hx
    (hrat_eq ▸ pochFactor_ratio_mono_of_pos false hcδ hc)
  rw [hrat_eq, monotonicitySign_def, sign_pochFactor_ratio_eq false hcδ hc,
    sgn_of_pos (by linarith : 0 < (c + δ) - c)] at hres
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one, neg_mul, one_mul] at hres
  have hquot_ev : (fun t ↦ powerSeriesSum coeff t (c + δ) / powerSeriesSum coeff t c) =ᶠ[𝓝 x]
      fun t ↦ Real.kummerM a (c + δ) t / Real.kummerM a c t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t _ using by
      simp only [powerSeriesSum_def, coeff, ← real_kummerM_eq_tsum_poch a (c + δ) t hcδ,
        ← real_kummerM_eq_tsum_poch a c t hc]
  rw [hquot_ev.deriv_eq] at hres
  have hdiff_k : ∀ {θ : ℝ}, 0 < θ → DifferentiableAt ℝ (Real.kummerM a θ) x := fun {θ} hθ ↦
    differentiableAt_kummerM_of_reg hx (hasParamRegularity_and_domination_powerSeries_arg
      (hcoeff_pos hθ) isOpen_Ioi subset_rfl (hsum hθ)
      fun b hb ↦ ⟨b + 1, Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hb]), by linarith⟩).1
      fun t _ ↦ by
        simp only [oneParamIntegral_count_univ, coeff, ← real_kummerM_eq_tsum_poch a θ t hθ]
  exact (deriv_log_div_sign (real_kummerM_pos_of_nonneg ha hcδ hx.le)
    (real_kummerM_pos_of_nonneg ha hc hx.le) (hdiff_k hcδ) (hdiff_k hc)).1 (by linarith)

/-- Second log-derivative sign in Eq. (1) (§1): for
$a, c, \delta, x > 0$, $\partial_a \log(M(a; c + \delta; x) / M(a; c; x)) \le 0$. -/
theorem kummer_quotient_log_deriv_a_nonpos {a c δ x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hδ : 0 < δ) (hx : 0 < x) :
    deriv (fun t ↦ Real.log (Real.kummerM t (c + δ) x / Real.kummerM t c x)) a ≤ 0 := by
  have hcδ : 0 < c + δ := by linarith
  have hmix := kummer_mixed_regularity hx
  have hsign := (two_slot_props (fun n ↦ by positivity) true false hx hmix
    (fun r s ↦ Real.kummerM r s x)
    (fun r _ s hs ↦ real_kummerM_eq_tsum_poch r s x hs)).quotient_sign ha hcδ hc
  rw [sgn_of_pos (by linarith : 0 < (c + δ) - c)] at hsign
  simp only [↓reduceIte, Bool.false_eq_true, mul_neg, mul_one, neg_mul] at hsign
  have hdiff_k : ∀ {θ : ℝ}, 0 < θ → DifferentiableAt ℝ (fun t ↦ Real.kummerM t θ x) a :=
    fun {θ} hθ ↦ differentiableAt_kummerM_of_reg ha (hmix.regularity_lambda θ hθ) fun t _ ↦ by
      rw [oneParamIntegral_count_univ, real_kummerM_eq_tsum_poch t θ x hθ]
  exact (deriv_log_div_sign (f := fun t ↦ Real.kummerM t (c + δ) x)
    (g := fun t ↦ Real.kummerM t c x) (real_kummerM_pos_of_nonneg ha hcδ hx.le)
    (real_kummerM_pos_of_nonneg ha hc hx.le) (hdiff_k hcδ) (hdiff_k hc)).1 (by linarith)

/-- Third log-derivative sign in Eq. (1) (§1): for
$a, c, \delta, x > 0$, $\partial_c \log(M(a; c + \delta; x) / M(a; c; x)) \ge 0$. -/
theorem kummer_quotient_log_deriv_c_nonneg {a c δ x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hδ : 0 < δ) (hx : 0 < x) :
    0 ≤ deriv (fun t ↦ Real.log (Real.kummerM a (t + δ) x / Real.kummerM a t x)) c := by
  have hmono : MonotoneOn (fun r ↦ Real.kummerM a (r + δ) x / Real.kummerM a r x) (Set.Ioi 0) :=
    (monotoneOn_hypergeom_lower_shift_div (a := ![a]) (b := ![c])
      (fun i ↦ by fin_cases i; exact ha) (fun j ↦ by fin_cases j; exact hc) 0 hx
      (Or.inl le_rfl) hδ.le).congr fun t ht ↦ by
        simp only [show ∀ v : ℝ, Function.update (![c] : Fin 1 → ℝ) 0 v = ![v] by
          intro _; ext j; fin_cases j; rfl,
          generalized_one_one_eq_real_kummerM (Set.mem_Ioi.mp ht),
          generalized_one_one_eq_real_kummerM (add_pos (Set.mem_Ioi.mp ht) hδ)]
  have hdiff_c : ∀ {t₀ : ℝ}, 0 < t₀ → DifferentiableAt ℝ (fun t ↦ Real.kummerM a t x) t₀ :=
    fun ht₀ ↦ differentiableAt_kummerM_of_reg ht₀
      ((kummer_mixed_regularity hx).regularity_theta a ha)
      fun t ht ↦ by rw [oneParamIntegral_count_univ, real_kummerM_eq_tsum_poch a t x ht]
  have hd_shift : DifferentiableAt ℝ (fun t ↦ Real.kummerM a (t + δ) x) c :=
    ((hdiff_c (by linarith)).hasDerivAt.comp c ((hasDerivAt_id' c).add_const δ)).differentiableAt
  refine (deriv_log_div_sign (f := fun t ↦ Real.kummerM a (t + δ) x)
    (g := fun t ↦ Real.kummerM a t x) (real_kummerM_pos_of_nonneg ha (by linarith) hx.le)
    (real_kummerM_pos_of_nonneg ha hc hx.le) hd_shift (hdiff_c hc)).2 ?_
  exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
    (hd_shift.div (hdiff_c hc) (real_kummerM_pos_of_nonneg ha hc hx.le).ne').hasDerivAt).mono_left
    (nhdsWithin_mono _ fun _ (hy : _ ∈ Set.Ioi c) ↦ ne_of_gt hy))
    (eventually_of_mem self_mem_nhdsWithin fun t (ht : c < t) ↦ by
      rw [slope_def_field]; exact div_nonneg (sub_nonneg.mpr (hmono hc (hc.trans ht) ht.le))
        (sub_nonneg.mpr ht.le))

end Papers.arxiv_2607_02511
