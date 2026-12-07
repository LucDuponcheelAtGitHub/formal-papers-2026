module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Laurent Condat, Peter
   Richtárik, "SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested
   Finite Sums", arXiv:2606.15832 (v2), https://arxiv.org/abs/2606.15832v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15832.Auxiliary

/-!
# Convergence of SILAGE in the `n > m` Regime

One-step table and global estimator conditional mean and variance recursions, nonconvex Lyapunov
descent, and stationarity convergence rates (including pathwise transfer to the shifted
accumulator implementation `alg3Run`) for SILAGE in the `n > m` regime (`arXiv:2606.15832v2`)
under standard Lean axioms.

## Main declarations

* Nonconvex Lyapunov quantity and batch coefficients: `lyapunovNgtMVal`, `lyapunovNgtM`,
  `lyapunovNgtMVal_nonneg`, `lyapunovNgtMVal_exact_init`, `a1Batch`, `a1Batch_nonneg`,
  `a2Batch`, `a2Batch_pos`.
* Conditional mean and variance recursions: `condExp_alg2IterEst_sub_grad`,
  `silage_ngt_m_avg_comp_error`, `silage_ngt_m_global_error`,
  `silage_ngt_m_avg_comp_error_integral`, `silage_ngt_m_global_error_integral`.
* Nonconvex convergence guarantees: `silage_ngt_m_lyapunov_step`,
  `silage_ngt_m_convergence_general`, `silage_ngt_m_convergence`,
  `silage_ngt_m_convergence_alg3`.

## Source correspondence

From `arXiv_SILAGE.tex` (`arXiv:2606.15832v2`):
* `\label{lem:silage_variance_bounds_ngtm}`: `condExp_alg2IterEst_sub_grad`,
  `silage_ngt_m_avg_comp_error`, `silage_ngt_m_global_error`,
  `silage_ngt_m_avg_comp_error_integral`, `silage_ngt_m_global_error_integral`.
* `\label{theo2}`, `\label{eq:b98fdy980fdg}`: `lyapunovNgtMVal`, `lyapunovNgtM`, `a1Batch`,
  `a2Batch`, `silage_ngt_m_lyapunov_step`, `silage_ngt_m_convergence_general`,
  `silage_ngt_m_convergence`, `silage_ngt_m_convergence_alg3`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15832

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Lyapunov function and batch-size variance coefficients -/

/-- State-level nonconvex Lyapunov potential
`f(x) - finf + (γ n / 4) ‖tableAvg g - ∇f(x)‖^2 + (γ / n) ∑_i ‖g_i - ∇f_i(x)‖^2`
for SILAGE in the `n > m` regime. -/
def lyapunovNgtMVal {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (g : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  avgObj fij x - finf + (γ * (n : ℝ) / 4) * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 +
    (γ / (n : ℝ)) * ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2

theorem lyapunovNgtMVal_def {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ : ℝ) : lyapunovNgtMVal fij finf γ = fun x g ↦
      avgObj fij x - finf + (γ * (n : ℝ) / 4) * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 +
        (γ / (n : ℝ)) * ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2 := by rfl

@[simp]
theorem lyapunovNgtMVal_apply {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    lyapunovNgtMVal fij finf γ x g =
      avgObj fij x - finf + (γ * (n : ℝ) / 4) * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 +
        (γ / (n : ℝ)) * ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2 := by rfl

/-- Trajectory-level nonconvex Lyapunov sequence `Ψ^t` along `alg2Run`. -/
def lyapunovNgtM {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) : ℝ :=
  lyapunovNgtMVal fij finf γ (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterTable fij γ x₀ g₀ ξ t)

theorem lyapunovNgtM_def {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    lyapunovNgtM (b_grp := b_grp) fij finf γ x₀ g₀ = fun ξ t ↦
      lyapunovNgtMVal fij finf γ (alg2IterX fij γ x₀ g₀ ξ t)
        (alg2IterTable fij γ x₀ g₀ ξ t) := by rfl

@[simp]
theorem lyapunovNgtM_apply {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg2StepDraw n m b_grp) (t : ℕ) :
    lyapunovNgtM fij finf γ x₀ g₀ ξ t =
      lyapunovNgtMVal fij finf γ (alg2IterX fij γ x₀ g₀ ξ t)
        (alg2IterTable fij γ x₀ g₀ ξ t) := by rfl

/-- Nonnegativity of `lyapunovNgtMVal` when `avgObj fij` is lower bounded by `finf` and `0 ≤ γ`. -/
theorem lyapunovNgtMVal_nonneg {d n m : ℕ} {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {finf γ : ℝ} (hlow : IsLowerBounded fij finf) (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin d)) (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ lyapunovNgtMVal fij finf γ x g := by
  rw [lyapunovNgtMVal_apply]
  have h1 : 0 ≤ avgObj fij x - finf := sub_nonneg.mpr (isLowerBounded_iff.mp hlow x)
  have h2 : 0 ≤ (γ * (n : ℝ) / 4) * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 := by positivity
  have h3 : 0 ≤ (γ / (n : ℝ)) * ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Under exact group-gradient initialization `g_i^0 = ∇f_i(x^0)`, all estimator-error terms in
`lyapunovNgtMVal` vanish and `Ψ^0 = f(x^0) - finf`. -/
theorem lyapunovNgtMVal_exact_init {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (finf γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    lyapunovNgtMVal fij finf γ x₀ (fun i ↦ gradient (groupObj fij i) x₀) =
      avgObj fij x₀ - finf := by
  rw [lyapunovNgtMVal_apply, tableAvg_apply, ← gradient_avgObj hdiff x₀]; simp

/-- Across-group stepsize coefficient `A_1(b_grp) = (n - b_grp) * (5 n + 4) / (n - 1)`. -/
def a1Batch (n b_grp : ℕ) : ℝ :=
  ((n : ℝ) - (b_grp : ℝ)) * (5 * (n : ℝ) + 4) / ((n : ℝ) - 1)

theorem a1Batch_def :
    a1Batch = fun n b_grp : ℕ ↦
      ((n : ℝ) - (b_grp : ℝ)) * (5 * (n : ℝ) + 4) / ((n : ℝ) - 1) := by rfl

@[simp]
theorem a1Batch_apply (n b_grp : ℕ) :
    a1Batch n b_grp = ((n : ℝ) - (b_grp : ℝ)) * (5 * (n : ℝ) + 4) / ((n : ℝ) - 1) := by rfl

/-- `a1Batch n b_grp` is nonnegative whenever `2 ≤ n` and `b_grp ≤ n`. -/
theorem a1Batch_nonneg {n b_grp : ℕ} (hn2 : 2 ≤ n) (hbn : b_grp ≤ n) : 0 ≤ a1Batch n b_grp := by
  rw [a1Batch_apply]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hbn_cast : (b_grp : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- Within-group stepsize coefficient
`A_2(b_grp) = (n^2 + 2 n - 7 b_grp + 4 b_grp^2) / (2 b_grp n)`. -/
def a2Batch (n b_grp : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 7 * (b_grp : ℝ) + 4 * (b_grp : ℝ) ^ 2) /
    (2 * (b_grp : ℝ) * (n : ℝ))

theorem a2Batch_def : a2Batch = fun n b_grp : ℕ ↦
    ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 7 * (b_grp : ℝ) + 4 * (b_grp : ℝ) ^ 2) /
      (2 * (b_grp : ℝ) * (n : ℝ)) := by rfl

@[simp]
theorem a2Batch_apply (n b_grp : ℕ) : a2Batch n b_grp =
    ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 7 * (b_grp : ℝ) + 4 * (b_grp : ℝ) ^ 2) /
      (2 * (b_grp : ℝ) * (n : ℝ)) := by rfl

/-- Strict positivity of `a2Batch n b_grp` for `2 ≤ n` and `1 ≤ b_grp`. -/
theorem a2Batch_pos {n b_grp : ℕ} (hn2 : 2 ≤ n) (hb1 : 1 ≤ b_grp) : 0 < a2Batch n b_grp := by
  rw [a2Batch_apply]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hb_cast : (1 : ℝ) ≤ (b_grp : ℝ) := by exact_mod_cast hb1
  exact div_pos (by nlinarith [sq_nonneg (2 * (b_grp : ℝ) - 7 / 4)]) (by positivity)

/-! ### Lemma 10: One-step conditional mean and variance recursions -/

private def ancAvg {n b_grp : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : AnchoredSubset n b_grp → E) : E :=
  ((n : ℝ) * (Nat.choose (n - 1) (b_grp - 1) : ℝ))⁻¹ • ∑ u : AnchoredSubset n b_grp, G u

private lemma sum_alg2StepPMF_eq {n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : Alg2StepDraw n m b_grp → E) :
    ∑ s : Alg2StepDraw n m b_grp, (alg2StepPMF hn hm hb1 hbn s).toReal • F s =
      ancAvg (fun u ↦ ((m : ℝ) ^ n)⁻¹ • ∑ j : Fin n → Fin m, F (u, j)) := by
  simp_rw [toReal_alg2StepPMF_apply]
  rw [ancAvg, ← Finset.smul_sum, Fintype.sum_prod_type]; simp_rw [← Finset.smul_sum, smul_smul]

private lemma sum_alg2StepPMF_toReal {n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) :
    ∑ s : Alg2StepDraw n m b_grp, (alg2StepPMF hn hm hb1 hbn s).toReal = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hch_ne : (Nat.choose (n - 1) (b_grp - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hm_ne : ((m : ℝ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hm.ne')
  have h := sum_alg2StepPMF_eq hn hm hb1 hbn (fun _ ↦ (1 : ℝ))
  simp only [ancAvg, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, card_anchoredSubset, nsmul_eq_mul] at h
  rw [h, Nat.cast_pow, inv_mul_cancel₀ hm_ne, mul_one, Nat.cast_mul,
    inv_mul_cancel₀ (mul_ne_zero hn_ne hch_ne)]

private lemma ancAvg_const {n b_grp : ℕ} (hn : 0 < n) (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : E) :
    ancAvg (n := n) (b_grp := b_grp) (fun _ ↦ c) = c := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hch_ne : (Nat.choose (n - 1) (b_grp - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [ancAvg, Finset.sum_const, Finset.card_univ, card_anchoredSubset,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero hn_ne hch_ne), one_smul]

private lemma ancAvg_add {n b_grp : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G₁ G₂ : AnchoredSubset n b_grp → E) :
    ancAvg (fun u ↦ G₁ u + G₂ u) = ancAvg G₁ + ancAvg G₂ := by
  rw [ancAvg, ancAvg, ancAvg, Finset.sum_add_distrib, smul_add]

private lemma ancAvg_anchor {n b_grp : ℕ} (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (φ : Fin n → E) :
    ancAvg (n := n) (b_grp := b_grp) (fun u ↦ φ u.1.1) = (n : ℝ)⁻¹ • ∑ i : Fin n, φ i := by
  have hch_ne : (Nat.choose (n - 1) (b_grp - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [ancAvg, sum_anchoredSubset (fun i _ ↦ φ i)]
  have hinner : ∀ i : Fin n, (∑ _Ω ∈ (Finset.univ.erase i).powersetCard (b_grp - 1), φ i) =
      (Nat.choose (n - 1) (b_grp - 1) : ℝ) • φ i := fun i ↦ by
    rw [Finset.sum_const, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
  simp_rw [hinner, ← Finset.smul_sum, smul_smul, mul_inv_rev]
  congr 1; field_simp [hch_ne]

private lemma ancAvg_activeGroups {n b_grp : ℕ} (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (φ : Finset (Fin n) → E) :
    ancAvg (n := n) (b_grp := b_grp) (fun u ↦ φ (activeGroups u)) =
      (Nat.choose n b_grp : ℝ)⁻¹ •
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard b_grp, φ S := by
  have hid : n * Nat.choose (n - 1) (b_grp - 1) = b_grp * Nat.choose n b_grp := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (b_grp - 1)
    rw [Nat.sub_add_cancel (hb1.trans hbn), Nat.sub_add_cancel hb1] at h; linarith
  have hcast : (n : ℝ) * (Nat.choose (n - 1) (b_grp - 1) : ℝ) =
      (b_grp : ℝ) * (Nat.choose n b_grp : ℝ) := by exact_mod_cast hid
  have hb_ne : (b_grp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ancAvg, sum_anchoredSubset_activeGroups hb1 φ, hcast]
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, smul_smul, mul_inv_rev]
  congr 1; field_simp [hb_ne]

private lemma ancAvg_notMem {n b_grp : ℕ} (hb1 : 1 ≤ b_grp) (hbn : b_grp < n)
    (i : Fin n) {E : Type*} [AddCommMonoid E] [Module ℝ E] (φ : Finset (Fin n) → E) :
    ancAvg (n := n) (b_grp := b_grp)
        (fun u ↦ if i ∉ activeGroups u then φ (activeGroups u) else 0) =
      (((n : ℝ) - (b_grp : ℝ)) / (n : ℝ)) • (Nat.choose (n - 1) b_grp : ℝ)⁻¹ •
        ∑ S ∈ (Finset.univ.erase i).powersetCard b_grp, φ S := by
  have hid : Nat.choose (n - 1) b_grp * b_grp =
      Nat.choose (n - 1) (b_grp - 1) * (n - b_grp) := by
    have h := Nat.choose_succ_right_eq (n - 1) (b_grp - 1)
    rw [Nat.sub_add_cancel hb1, show n - 1 - (b_grp - 1) = n - b_grp by omega] at h; exact h
  have hcast : (Nat.choose (n - 1) b_grp : ℝ) * (b_grp : ℝ) =
      (Nat.choose (n - 1) (b_grp - 1) : ℝ) * ((n : ℝ) - (b_grp : ℝ)) := by
    have hc : ((Nat.choose (n - 1) b_grp * b_grp : ℕ) : ℝ) =
        ((Nat.choose (n - 1) (b_grp - 1) * (n - b_grp) : ℕ) : ℝ) := by exact_mod_cast hid
    push_cast [Nat.cast_sub hbn.le] at hc; exact hc
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch1_ne : (Nat.choose (n - 1) (b_grp - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch2_ne : (Nat.choose (n - 1) b_grp : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [ancAvg, sum_anchoredSubset_notMem_activeGroups hb1 i φ]
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, smul_smul]
  congr 1; field_simp [hn_ne, hch1_ne, hch2_ne]; linarith

private lemma activeGroups_eq_univ {n : ℕ} (hn1 : 1 ≤ n) (u : AnchoredSubset n n) :
    activeGroups u = Finset.univ :=
  Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [card_activeGroups hn1 u, Finset.card_univ, Fintype.card_fin])

private lemma ancAvg_mem_rec {n b_grp : ℕ} (hn : 0 < n)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) (i : Fin n) :
    ancAvg (n := n) (b_grp := b_grp) (fun u ↦ if i ∈ u.1.2 then (1 : ℝ) else 0) =
      ((b_grp : ℝ) - 1) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpart : ∀ u : AnchoredSubset n b_grp,
      (if i ∈ u.1.2 then (1 : ℝ) else 0) =
        1 - (if i = u.1.1 then 1 else 0) - (if i ∉ activeGroups u then 1 else 0) := fun u ↦ by
    have hnot : u.1.1 ∉ u.1.2 := anchor_notMem_recSubset u
    by_cases h1 : i = u.1.1
    · subst h1; simp [hnot]
    · by_cases h2 : i ∈ u.1.2 <;> simp [h1, h2]
  rw [ancAvg]; simp_rw [hpart, Finset.sum_sub_distrib, smul_sub]
  change ancAvg (fun _ ↦ (1 : ℝ)) - ancAvg (fun u ↦ if i = u.1.1 then (1 : ℝ) else 0) -
      ancAvg (fun u ↦ if i ∉ activeGroups u then (1 : ℝ) else 0) = _
  have hanc : ancAvg (n := n) (b_grp := b_grp) (fun u ↦ if i = u.1.1 then (1 : ℝ) else 0) =
      (n : ℝ)⁻¹ := by
    simpa [smul_eq_mul] using ancAvg_anchor hb1 hbn (fun k : Fin n ↦ if i = k then (1 : ℝ) else 0)
  have hcompl : ancAvg (n := n) (b_grp := b_grp)
      (fun u ↦ if i ∉ activeGroups u then (1 : ℝ) else 0) =
      ((n : ℝ) - (b_grp : ℝ)) / (n : ℝ) := by
    rcases eq_or_lt_of_le hbn with hbn_eq | hlt
    · subst hbn_eq
      simp_rw [activeGroups_eq_univ hb1]
      simp [ancAvg]
    · have h := ancAvg_notMem hb1 hlt i (fun _ ↦ (1 : ℝ))
      have h2 : (Nat.choose (n - 1) b_grp : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      simp only [smul_eq_mul, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, inv_mul_cancel₀ h2] at h
      exact h
  rw [ancAvg_const hn hb1 hbn (1 : ℝ), hanc, hcompl]; field_simp [hn_ne]; ring

private lemma tableAvg_alg2NextTable_eq {d n m b_grp : ℕ} (hn : 0 < n) (hb1 : 1 ≤ b_grp)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d)) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Alg2StepDraw n m b_grp) :
    tableAvg (alg2NextTable fij x xNext g s) =
      tableAvg g + (n : ℝ)⁻¹ • (gradient (groupObj fij s.1.1.1) xNext - g s.1.1.1 -
        (gradient (fij s.1.1.1 (s.2 s.1.1.1)) xNext - gradient (fij s.1.1.1 (s.2 s.1.1.1)) x)) +
        alg2Drift fij x xNext s := by
  set iAnc := s.1.1.1
  set Ω := s.1.1.2
  set dDrift := alg2Drift fij x xNext s
  let Δ : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ gradient (fij i (s.2 i)) xNext - gradient (fij i (s.2 i)) x
  have hb_ne : (b_grp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnotMem : iAnc ∉ Ω := anchor_notMem_recSubset s.1
  have hb_sum : (b_grp : ℝ) • dDrift = Δ iAnc + ∑ i ∈ Ω, Δ i := by
    simp only [dDrift, alg2Drift_apply, activeGroups_apply, Finset.sum_insert hnotMem,
      smul_smul, mul_inv_cancel₀ hb_ne, one_smul, Δ, iAnc, Ω]
  have hdiff_i : ∀ i : Fin n, alg2NextTable fij x xNext g s i - g i =
      (if i = iAnc then gradient (groupObj fij iAnc) xNext - g iAnc - dDrift
        else if i ∈ Ω then Δ i - dDrift else 0) + dDrift := fun i ↦ by
    rw [alg2NextTable_apply]
    by_cases h1 : i = iAnc
    · subst h1; simp [iAnc]
    · by_cases h2 : i ∈ Ω
      · simp only [h1, ↓reduceIte, h2, Δ, dDrift, iAnc, Ω]; abel
      · simp [h1, h2, dDrift, iAnc, Ω]
  have hsum_diff : ∑ i : Fin n, (alg2NextTable fij x xNext g s i - g i) =
      (gradient (groupObj fij iAnc) xNext - g iAnc - Δ iAnc) + (n : ℝ) • dDrift := by
    simp_rw [hdiff_i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iAnc)]; simp only [↓reduceIte]
    have hsub_Ω : Ω ⊆ Finset.univ.erase iAnc := (Finset.mem_powersetCard.mp s.1.2).1
    have herase : (∑ i ∈ Finset.univ.erase iAnc,
          if i = iAnc then gradient (groupObj fij iAnc) xNext - g iAnc - dDrift
          else if i ∈ Ω then Δ i - dDrift else 0) = ∑ i ∈ Ω, (Δ i - dDrift) := by
      rw [← Finset.sum_subset hsub_Ω]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          simp [show i ≠ iAnc from fun heq ↦ hnotMem (heq ▸ hi), hi]
      · exact fun i hi hni ↦ by simp [(Finset.mem_erase.mp hi).1, hni]
    rw [herase, Finset.sum_sub_distrib, Finset.sum_const, card_recSubset,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub hb1, Nat.cast_one]
    have hlin : (gradient (groupObj fij iAnc) xNext - g iAnc - dDrift +
          ((∑ i ∈ Ω, Δ i) - ((b_grp : ℝ) - 1) • dDrift)) + (n : ℝ) • dDrift =
        gradient (groupObj fij iAnc) xNext - g iAnc +
          ((∑ i ∈ Ω, Δ i) - (b_grp : ℝ) • dDrift) + (n : ℝ) • dDrift := by
      rw [sub_smul, one_smul]; abel
    rw [hlin, hb_sum]; abel
  have hsum_eq : ∑ i : Fin n, alg2NextTable fij x xNext g s i =
      (∑ i : Fin n, g i) +
        ((gradient (groupObj fij iAnc) xNext - g iAnc - Δ iAnc) + (n : ℝ) • dDrift) := by
    rw [← hsum_diff, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by abel
  rw [tableAvg_apply, tableAvg_apply, hsum_eq, smul_add, smul_add, smul_smul,
    inv_mul_cancel₀ hn_ne, one_smul, add_assoc]

private lemma step_mean_est_sub_grad {d n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (x xNext : EuclideanSpace ℝ (Fin d)) (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ s : Alg2StepDraw n m b_grp,
        (alg2StepPMF hn hm hb1 hbn s).toReal •
          (tableAvg (alg2NextTable fij x xNext g s) - gradient (avgObj fij) xNext) =
      (((n : ℝ) - 1) / (n : ℝ)) • (tableAvg g - gradient (avgObj fij) x) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm_ne : ((m : ℝ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hm.ne')
  let δg : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ gradient (groupObj fij i) xNext - gradient (groupObj fij i) x
  have hcomp_avg : ∀ i : Fin n, ((m : ℝ) ^ n)⁻¹ • ∑ j : Fin n → Fin m,
      (gradient (fij i (j i)) xNext - gradient (fij i (j i)) x) = δg i := fun i ↦ by
    rw [avg_fun_fin_coord hm i (fun k ↦ gradient (fij i k) xNext - gradient (fij i k) x),
      Finset.sum_sub_distrib, smul_sub, ← gradient_groupObj hdiff i xNext,
      ← gradient_groupObj hdiff i x]
  have hinner : ∀ u : AnchoredSubset n b_grp,
      ((m : ℝ) ^ n)⁻¹ • ∑ j : Fin n → Fin m,
        (tableAvg (alg2NextTable fij x xNext g (u, j)) - gradient (avgObj fij) xNext) =
      (tableAvg g - gradient (avgObj fij) xNext) +
        (n : ℝ)⁻¹ • (gradient (groupObj fij u.1.1) x - g u.1.1) +
        miniBatchAvg δg (activeGroups u) := fun u ↦ by
    simp_rw [tableAvg_alg2NextTable_eq hn hb1 fij x xNext g (u, _), alg2Drift_apply]
    have hsplit : ∀ j : Fin n → Fin m,
        tableAvg g + (n : ℝ)⁻¹ • (gradient (groupObj fij u.1.1) xNext - g u.1.1 -
            (gradient (fij u.1.1 (j u.1.1)) xNext - gradient (fij u.1.1 (j u.1.1)) x)) +
          (b_grp : ℝ)⁻¹ • ∑ i ∈ activeGroups u,
            (gradient (fij i (j i)) xNext - gradient (fij i (j i)) x) -
          gradient (avgObj fij) xNext =
        (tableAvg g - gradient (avgObj fij) xNext +
            (n : ℝ)⁻¹ • (gradient (groupObj fij u.1.1) xNext - g u.1.1)) -
          (n : ℝ)⁻¹ • (gradient (fij u.1.1 (j u.1.1)) xNext - gradient (fij u.1.1 (j u.1.1)) x) +
          (b_grp : ℝ)⁻¹ • ∑ i ∈ activeGroups u,
            (gradient (fij i (j i)) xNext - gradient (fij i (j i)) x) := fun _ ↦ by
      rw [smul_sub]; abel
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      smul_add, smul_sub]
    have hconst : ((m : ℝ) ^ n)⁻¹ • ∑ _j : Fin n → Fin m,
        (tableAvg g - gradient (avgObj fij) xNext +
          (n : ℝ)⁻¹ • (gradient (groupObj fij u.1.1) xNext - g u.1.1)) =
        tableAvg g - gradient (avgObj fij) xNext +
          (n : ℝ)⁻¹ • (gradient (groupObj fij u.1.1) xNext - g u.1.1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_smul,
        inv_mul_cancel₀ hm_ne, one_smul]
    have hanc_j : ((m : ℝ) ^ n)⁻¹ • ∑ j : Fin n → Fin m,
        (n : ℝ)⁻¹ • (gradient (fij u.1.1 (j u.1.1)) xNext - gradient (fij u.1.1 (j u.1.1)) x) =
        (n : ℝ)⁻¹ • δg u.1.1 := by rw [← Finset.smul_sum, smul_comm, hcomp_avg u.1.1]
    have hdrift_j : ((m : ℝ) ^ n)⁻¹ • ∑ j : Fin n → Fin m,
        (b_grp : ℝ)⁻¹ • ∑ i ∈ activeGroups u,
          (gradient (fij i (j i)) xNext - gradient (fij i (j i)) x) =
        miniBatchAvg δg (activeGroups u) := by
      rw [← Finset.smul_sum, smul_comm, Finset.sum_comm, Finset.smul_sum]
      simp_rw [hcomp_avg]; rw [miniBatchAvg_def, card_activeGroups hb1 u]
    rw [hconst, hanc_j, hdrift_j, add_sub_assoc, ← smul_sub (n : ℝ)⁻¹,
      show gradient (groupObj fij u.1.1) xNext - g u.1.1 - δg u.1.1 =
        gradient (groupObj fij u.1.1) x - g u.1.1 by simp only [δg]; abel]
  have hm_fpc := miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset (Fin n))) hb1
    (by simpa [Finset.card_univ, Fintype.card_fin] using hbn) δg
  simp only [Finset.card_univ, Fintype.card_fin] at hm_fpc
  rw [sum_alg2StepPMF_eq hn hm hb1 hbn]; simp_rw [hinner]
  rw [ancAvg_add, ancAvg_add, ancAvg_const hn hb1 hbn,
    ancAvg_anchor hb1 hbn (fun k ↦ (n : ℝ)⁻¹ • (gradient (groupObj fij k) x - g k)),
    ancAvg_activeGroups hb1 hbn (miniBatchAvg δg), hm_fpc, miniBatchAvg_def, Finset.card_univ,
    Fintype.card_fin, ← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub,
    ← gradient_avgObj hdiff x, ← tableAvg_apply]
  simp only [δg, Finset.sum_sub_distrib, smul_sub, ← gradient_avgObj hdiff xNext,
    ← gradient_avgObj hdiff x]
  rw [show ((n : ℝ) - 1) / (n : ℝ) = 1 - (n : ℝ)⁻¹ by field_simp [hn_ne],
    sub_smul, sub_smul, one_smul, one_smul]
  abel

private lemma sum_centered_inner_zero {d n m : ℕ} (hm : 0 < m)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (x xNext : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ∑ k : Fin m, (gradient (fij i k) xNext - gradient (groupObj fij i) xNext -
      gradient (fij i k) x + gradient (groupObj fij i) x) = 0 := by
  have heq : ∀ k : Fin m,
      gradient (fij i k) xNext - gradient (groupObj fij i) xNext -
        gradient (fij i k) x + gradient (groupObj fij i) x =
      (gradient (fij i k) xNext - gradient (fij i k) x) -
        (gradient (groupObj fij i) xNext - gradient (groupObj fij i) x) := fun _ ↦ by abel
  rw [Finset.sum_congr rfl fun k _ ↦ heq k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    sum_gradient_comp hm hdiff i xNext, sum_gradient_comp hm hdiff i x, smul_sub, sub_self]

private lemma sum_centered_outer_zero {d n m : ℕ} (hn : 0 < n)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (x xNext : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, (gradient (groupObj fij i) xNext - gradient (avgObj fij) xNext -
      gradient (groupObj fij i) x + gradient (avgObj fij) x) = 0 := by
  have heq : ∀ i : Fin n,
      gradient (groupObj fij i) xNext - gradient (avgObj fij) xNext -
        gradient (groupObj fij i) x + gradient (avgObj fij) x =
      (gradient (groupObj fij i) xNext - gradient (groupObj fij i) x) -
        (gradient (avgObj fij) xNext - gradient (avgObj fij) x) := fun _ ↦ by abel
  rw [Finset.sum_congr rfl fun i _ ↦ heq i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    sum_gradient_groupObj hn hdiff xNext, sum_gradient_groupObj hn hdiff x, smul_sub, sub_self]

private lemma sum_erase_centered_sq_eq {d n : ℕ} (hn3 : 3 ≤ n)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (hw : ∑ i : Fin n, w i = 0) :
    ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, ∑ i' ∈ Finset.univ.erase i,
        ‖w i' - miniBatchAvg w (Finset.univ.erase i)‖ ^ 2 =
      ((n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2) * ∑ i : Fin n, ‖w i‖ ^ 2 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3]
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  have hterm : ∀ i : Fin n,
      ∑ i' ∈ Finset.univ.erase i, ‖w i' - miniBatchAvg w (Finset.univ.erase i)‖ ^ 2 =
        (∑ k : Fin n, ‖w k‖ ^ 2) - ((n : ℝ) / ((n : ℝ) - 1)) * ‖w i‖ ^ 2 := fun i ↦ by
    have hcard : (#(Finset.univ.erase i) : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hsum_er : ∑ i' ∈ Finset.univ.erase i, w i' = -w i :=
      eq_neg_of_add_eq_zero_right (hw ▸ Finset.add_sum_erase Finset.univ w (Finset.mem_univ i))
    have havg : miniBatchAvg w (Finset.univ.erase i) = -(((n : ℝ) - 1)⁻¹ • w i) := by
      rw [miniBatchAvg_def, hcard, hsum_er, smul_neg]
    have hsum_sq : ∑ i' ∈ Finset.univ.erase i, ‖w i'‖ ^ 2 =
        (∑ k : Fin n, ‖w k‖ ^ 2) - ‖w i‖ ^ 2 := by
      linarith [Finset.add_sum_erase Finset.univ (fun k ↦ ‖w k‖ ^ 2) (Finset.mem_univ i)]
    rw [sum_norm_sub_miniBatchAvg_sq_eq, hcard, hsum_sq, havg, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn1_pos.le), mul_pow]
    field_simp [hn1_ne]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn1_ne]; ring

private lemma step_avg_comp_error_le {d n m b_grp : ℕ} (hn2 : 2 ≤ n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {δ₁ δ₂ : ℝ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hδ₁ : IsAcrossGroupSimilar fij δ₁) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (x xNext : EuclideanSpace ℝ (Fin d)) (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ s : Alg2StepDraw n m b_grp,
        (alg2StepPMF (by omega) hm hb1 hbn s).toReal *
          ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖alg2NextTable fij x xNext g s i - gradient (groupObj fij i) xNext‖ ^ 2) ≤
      (1 - 1 / (2 * (n : ℝ))) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2) +
        (2 * ((n : ℝ) - (b_grp : ℝ)) * ((n : ℝ) + 1) / ((n : ℝ) - 1)) * δ₁ ^ 2 * ‖xNext - x‖ ^ 2 +
        (((n : ℝ) - 2 * (b_grp : ℝ) + (b_grp : ℝ) ^ 2) / ((b_grp : ℝ) * (n : ℝ))) *
          δ₂ ^ 2 * ‖xNext - x‖ ^ 2 := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hb_pos : (0 : ℝ) < (b_grp : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_ne : (b_grp : ℝ) ≠ 0 := hb_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  let e : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ g i - gradient (groupObj fij i) x
  let δg : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ gradient (groupObj fij i) xNext - gradient (groupObj fij i) x
  let Δbar : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ gradient (groupObj fij i) xNext - gradient (avgObj fij) xNext -
      gradient (groupObj fij i) x + gradient (avgObj fij) x
  let Δtilde : Fin n → Fin m → EuclideanSpace ℝ (Fin d) :=
    fun i k ↦ gradient (fij i k) xNext - gradient (groupObj fij i) xNext -
      gradient (fij i k) x + gradient (groupObj fij i) x
  let σ₂ : Fin n → ℝ := fun i ↦ (m : ℝ)⁻¹ * ∑ k : Fin m, ‖Δtilde i k‖ ^ 2
  have hzero_tilde : ∀ i : Fin n, ∑ k : Fin m, Δtilde i k = 0 :=
    sum_centered_inner_zero hm hdiff x xNext
  have hsum_Δbar : ∑ i : Fin n, Δbar i = 0 := sum_centered_outer_zero hn hdiff x xNext
  have hinner_i : ∀ (i : Fin n) (u : AnchoredSubset n b_grp),
      ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m,
          ‖alg2NextTable fij x xNext g (u, j) i - gradient (groupObj fij i) xNext‖ ^ 2 =
        (if i ∈ u.1.2 then (1 : ℝ) else 0) * (‖e i‖ ^ 2 + σ₂ i) +
          (if i ∉ activeGroups u then
            ‖g i - gradient (groupObj fij i) xNext + miniBatchAvg δg (activeGroups u)‖ ^ 2 +
              (b_grp : ℝ)⁻¹ ^ 2 * ∑ i' ∈ activeGroups u, σ₂ i' else 0) := by
    intro i u
    have hnot : u.1.1 ∉ u.1.2 := anchor_notMem_recSubset u
    by_cases h1 : i = u.1.1
    · subst h1; simp [hnot]
    · by_cases h2 : i ∈ u.1.2
      · simp only [alg2NextTable_apply, activeGroups_apply, Finset.mem_insert, h1, h2, or_true,
          not_true_eq_false, ↓reduceIte, one_mul, add_zero]
        have hrew : ∀ j : Fin n → Fin m,
            g i + (gradient (fij i (j i)) xNext - gradient (fij i (j i)) x) -
              gradient (groupObj fij i) xNext =
            e i + ∑ i' : Fin n, (if i' = i then Δtilde i' (j i') else 0) := fun j ↦ by
          rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
            (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
          simp only [↓reduceIte, e, Δtilde]; abel
        simp_rw [hrew]
        rw [avg_fun_fin_centered_sum_norm_sq hm (e i)
          (fun i' k ↦ if i' = i then Δtilde i' k else 0)
          (fun i' ↦ by by_cases h : i' = i <;> simp [h, hzero_tilde]),
          Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
            (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        simp [σ₂]
      · simp only [alg2NextTable_apply, activeGroups_apply, Finset.mem_insert, h1, h2, or_self,
          not_false_eq_true, ↓reduceIte, zero_mul, zero_add]
        rw [← activeGroups_apply]
        have hrew : ∀ j : Fin n → Fin m,
            g i + alg2Drift fij x xNext (u, j) - gradient (groupObj fij i) xNext =
              (g i - gradient (groupObj fij i) xNext + miniBatchAvg δg (activeGroups u)) +
                ∑ i' : Fin n,
                  (if i' ∈ activeGroups u then (b_grp : ℝ)⁻¹ • Δtilde i' (j i') else 0) := by
          intro j
          rw [alg2Drift_apply]; dsimp only
          rw [miniBatchAvg_def, card_activeGroups hb1 u, ← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun i' : Fin n ↦ i' ∈ activeGroups u) =
              activeGroups u := by ext k; simp
          rw [hfilt, ← Finset.smul_sum, add_assoc (g i - gradient (groupObj fij i) xNext),
            ← smul_add, ← Finset.sum_add_distrib]
          have hterm : ∀ i' ∈ activeGroups u, δg i' + Δtilde i' (j i') =
              gradient (fij i' (j i')) xNext - gradient (fij i' (j i')) x := fun _ _ ↦ by
            simp only [δg, Δtilde]; abel
          rw [Finset.sum_congr rfl hterm]; abel
        simp_rw [hrew]
        rw [avg_fun_fin_centered_sum_norm_sq hm _
          (fun i' k ↦ if i' ∈ activeGroups u then (b_grp : ℝ)⁻¹ • Δtilde i' k else 0)
          (fun i' ↦ by
            by_cases h : i' ∈ activeGroups u
            · simp only [h, ↓reduceIte, ← Finset.smul_sum, hzero_tilde, smul_zero]
            · simp only [h, ↓reduceIte, Finset.sum_const_zero])]
        congr 1
        have hfilt : ∀ i' : Fin n,
            (m : ℝ)⁻¹ * ∑ k : Fin m,
              ‖if i' ∈ activeGroups u then (b_grp : ℝ)⁻¹ • Δtilde i' k else 0‖ ^ 2 =
            if i' ∈ activeGroups u then (b_grp : ℝ)⁻¹ ^ 2 * σ₂ i' else 0 := fun i' ↦ by
          by_cases h : i' ∈ activeGroups u
          · simp only [h, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
              mul_pow, ← Finset.mul_sum, σ₂]; ring
          · simp only [h, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, Finset.sum_const_zero, mul_zero]
        simp_rw [hfilt, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun i' : Fin n ↦ i' ∈ activeGroups u) = activeGroups u := by
          ext k; simp
        rw [hf, ← Finset.mul_sum]
  have hexchange : ∑ s : Alg2StepDraw n m b_grp,
        (alg2StepPMF hn hm hb1 hbn s).toReal * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖alg2NextTable fij x xNext g s i - gradient (groupObj fij i) xNext‖ ^ 2) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ancAvg (fun u : AnchoredSubset n b_grp ↦
        ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m,
          ‖alg2NextTable fij x xNext g (u, j) i - gradient (groupObj fij i) xNext‖ ^ 2) := by
    have h := sum_alg2StepPMF_eq hn hm hb1 hbn (fun s ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖alg2NextTable fij x xNext g s i - gradient (groupObj fij i) xNext‖ ^ 2)
    simp only [ancAvg, smul_eq_mul] at h ⊢
    rw [h]; simp_rw [← Finset.mul_sum]
    have hsum3 : (∑ u : AnchoredSubset n b_grp, ∑ j : Fin n → Fin m, ∑ i : Fin n,
          ‖alg2NextTable fij x xNext g (u, j) i - gradient (groupObj fij i) xNext‖ ^ 2) =
        ∑ i : Fin n, ∑ u : AnchoredSubset n b_grp, ∑ j : Fin n → Fin m,
          ‖alg2NextTable fij x xNext g (u, j) i - gradient (groupObj fij i) xNext‖ ^ 2 :=
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).symm
    rw [hsum3]; ring
  rw [hexchange]; simp_rw [hinner_i, ancAvg_add]
  have hrec_part : ∀ i : Fin n,
      ancAvg (n := n) (b_grp := b_grp)
        (fun u ↦ (if i ∈ u.1.2 then (1 : ℝ) else 0) * (‖e i‖ ^ 2 + σ₂ i)) =
      (((b_grp : ℝ) - 1) / (n : ℝ)) * (‖e i‖ ^ 2 + σ₂ i) := fun i ↦ by
    have hm_rec := ancAvg_mem_rec hn hb1 hbn i
    simp only [ancAvg, smul_eq_mul] at hm_rec ⊢
    rw [← Finset.sum_mul, ← mul_assoc, hm_rec]
  simp_rw [hrec_part, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdrift_sum : ∑ i : Fin n, ancAvg (fun u : AnchoredSubset n b_grp ↦
        if i ∉ activeGroups u then
          ‖g i - gradient (groupObj fij i) xNext + miniBatchAvg δg (activeGroups u)‖ ^ 2 +
            (b_grp : ℝ)⁻¹ ^ 2 * ∑ i' ∈ activeGroups u, σ₂ i' else 0) =
      (((n : ℝ) - (b_grp : ℝ)) / (n : ℝ)) *
          (∑ i : Fin n, ‖e i - ((n : ℝ) / ((n : ℝ) - 1)) • Δbar i‖ ^ 2) +
        (((n : ℝ) - (b_grp : ℝ)) * ((n : ℝ) - 1 - (b_grp : ℝ)) /
          (((n : ℝ) - 1) ^ 2 * (b_grp : ℝ))) * (∑ i : Fin n, ‖Δbar i‖ ^ 2) +
        (((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ))) * ∑ i : Fin n, σ₂ i := by
    rcases eq_or_lt_of_le hbn with hbn_eq | hlt
    · subst hbn_eq
      simp_rw [activeGroups_eq_univ hb1]; simp [ancAvg]
    · have hper_i : ∀ i : Fin n, ancAvg (fun u : AnchoredSubset n b_grp ↦
          if i ∉ activeGroups u then
            ‖g i - gradient (groupObj fij i) xNext + miniBatchAvg δg (activeGroups u)‖ ^ 2 +
              (b_grp : ℝ)⁻¹ ^ 2 * ∑ i' ∈ activeGroups u, σ₂ i' else 0) =
          (((n : ℝ) - (b_grp : ℝ)) / (n : ℝ)) *
            (‖e i - ((n : ℝ) / ((n : ℝ) - 1)) • Δbar i‖ ^ 2 +
              (Nat.choose (n - 1) b_grp : ℝ)⁻¹ *
                (∑ S ∈ (Finset.univ.erase i).powersetCard b_grp,
                  ‖miniBatchAvg Δbar S - miniBatchAvg Δbar (Finset.univ.erase i)‖ ^ 2) +
              ((b_grp : ℝ)⁻¹ * ((n : ℝ) - 1)⁻¹) * ((∑ k : Fin n, σ₂ k) - σ₂ i)) := by
        intro i
        have h := ancAvg_notMem hb1 hlt i (fun S ↦
          ‖g i - gradient (groupObj fij i) xNext + miniBatchAvg δg S‖ ^ 2 +
            (b_grp : ℝ)⁻¹ ^ 2 * ∑ i' ∈ S, σ₂ i')
        simp only [smul_eq_mul] at h; rw [h, Finset.sum_add_distrib, mul_add]
        set Si := Finset.univ.erase i
        have hcard_Si : #Si = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hbSi : b_grp ≤ #Si := by omega
        have hch_ne : (Nat.choose (n - 1) b_grp : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        set ai := miniBatchAvg δg Si
        have hai_eq : g i - gradient (groupObj fij i) xNext + ai =
            e i - ((n : ℝ) / ((n : ℝ) - 1)) • Δbar i := by
          have hsum_er : ∑ i' ∈ Si, δg i' =
              (n : ℝ) • (gradient (avgObj fij) xNext - gradient (avgObj fij) x) - δg i :=
            eq_sub_of_add_eq' <| by
              have ha := Finset.add_sum_erase Finset.univ δg (Finset.mem_univ i)
              simpa only [δg, Finset.sum_sub_distrib, sum_gradient_groupObj hn hdiff xNext,
                sum_gradient_groupObj hn hdiff x, smul_sub] using ha
          have hcardR : (#Si : ℝ) = (n : ℝ) - 1 := by
            rw [hcard_Si, Nat.cast_sub (by omega), Nat.cast_one]
          dsimp only [ai]; rw [miniBatchAvg_def, hcardR, hsum_er, smul_sub]
          have hcoef2 : (1 : ℝ) + ((n : ℝ) - 1)⁻¹ = (n : ℝ) / ((n : ℝ) - 1) := by
            field_simp [hn1_ne]; ring
          simp only [e, δg, Δbar, smul_smul, show ((n : ℝ) - 1)⁻¹ * (n : ℝ) =
            (n : ℝ) / ((n : ℝ) - 1) by ring]
          simp only [← hcoef2, add_smul, one_smul, smul_sub, smul_add]
          abel
        have hmean_S : ∑ S ∈ Si.powersetCard b_grp, (miniBatchAvg δg S - ai) = 0 := by
          have hmS := miniBatchAvg_powersetCard_eq hb1 hbSi δg
          rw [hcard_Si] at hmS
          have hsumS : ∑ S ∈ Si.powersetCard b_grp, miniBatchAvg δg S =
              (Nat.choose (n - 1) b_grp : ℝ) • ai := by
            simpa [ai, smul_smul, mul_inv_cancel₀ hch_ne] using
              congrArg ((Nat.choose (n - 1) b_grp : ℝ) • ·) hmS
          rw [Finset.sum_sub_distrib, hsumS, Finset.sum_const, Finset.card_powersetCard,
            hcard_Si, ← Nat.cast_smul_eq_nsmul ℝ, sub_self]
        have hshift_S : ∀ S ∈ Si.powersetCard b_grp,
            miniBatchAvg δg S - ai = miniBatchAvg Δbar S - miniBatchAvg Δbar Si := fun S hS ↦ by
          have hS_ne : (#S : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by rw [(Finset.mem_powersetCard.mp hS).2]; omega)
          have hSi_ne : (#Si : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          let c := gradient (avgObj fij) xNext - gradient (avgObj fij) x
          have hδ : ∀ k, δg k = Δbar k + c := fun _ ↦ by dsimp only [δg, Δbar, c]; abel
          dsimp only [ai]
          simp only [miniBatchAvg_def, hδ, Finset.sum_add_distrib, Finset.sum_const,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hS_ne,
            inv_mul_cancel₀ hSi_ne, one_smul]
          abel
        have hquad_S : (Nat.choose (n - 1) b_grp : ℝ)⁻¹ *
            (∑ S ∈ Si.powersetCard b_grp,
              ‖g i - gradient (groupObj fij i) xNext + miniBatchAvg δg S‖ ^ 2) =
            ‖e i - ((n : ℝ) / ((n : ℝ) - 1)) • Δbar i‖ ^ 2 +
              (Nat.choose (n - 1) b_grp : ℝ)⁻¹ *
                ∑ S ∈ Si.powersetCard b_grp, ‖miniBatchAvg Δbar S - miniBatchAvg Δbar Si‖ ^ 2 := by
          set u₀ := g i - gradient (groupObj fij i) xNext + ai
          have hexp : ∀ S ∈ Si.powersetCard b_grp,
              ‖g i - gradient (groupObj fij i) xNext + miniBatchAvg δg S‖ ^ 2 =
                ‖u₀‖ ^ 2 + 2 * ⟪u₀, miniBatchAvg δg S - ai⟫_ℝ +
                  ‖miniBatchAvg Δbar S - miniBatchAvg Δbar Si‖ ^ 2 := fun S hS ↦ by
            rw [show g i - gradient (groupObj fij i) xNext + miniBatchAvg δg S =
              u₀ + (miniBatchAvg δg S - ai) by simp only [u₀]; abel,
              norm_add_sq_real, hshift_S S hS]
          rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_powersetCard, hcard_Si, nsmul_eq_mul,
            ← Finset.mul_sum, ← inner_sum, hmean_S, inner_zero_right, mul_zero, add_zero,
            mul_add, inv_mul_cancel_left₀ hch_ne, hai_eq]
        have hsig_S : (Nat.choose (n - 1) b_grp : ℝ)⁻¹ *
            (∑ S ∈ Si.powersetCard b_grp, (b_grp : ℝ)⁻¹ ^ 2 * ∑ i' ∈ S, σ₂ i') =
            ((b_grp : ℝ)⁻¹ * ((n : ℝ) - 1)⁻¹) * ((∑ k : Fin n, σ₂ k) - σ₂ i) := by
          have hrewS : ∀ S ∈ Si.powersetCard b_grp, (b_grp : ℝ)⁻¹ ^ 2 * ∑ i' ∈ S, σ₂ i' =
              (b_grp : ℝ)⁻¹ * miniBatchAvg σ₂ S := fun S hS ↦ by
            rw [miniBatchAvg_def, (Finset.mem_powersetCard.mp hS).2, smul_eq_mul]; ring
          rw [Finset.sum_congr rfl hrewS, ← Finset.mul_sum, ← mul_assoc,
            mul_comm (Nat.choose (n - 1) b_grp : ℝ)⁻¹, mul_assoc]
          have hm_sig := miniBatchAvg_powersetCard_eq hb1 hbSi σ₂
          rw [hcard_Si] at hm_sig; simp only [smul_eq_mul] at hm_sig
          rw [hm_sig, miniBatchAvg_def, hcard_Si, Nat.cast_sub (by omega), Nat.cast_one,
            smul_eq_mul, ← mul_assoc]
          congr 1; linarith [Finset.add_sum_erase Finset.univ σ₂ (Finset.mem_univ i)]
        rw [hquad_S, hsig_S, add_assoc]
      simp_rw [hper_i, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hvar_total : ∑ i : Fin n, (Nat.choose (n - 1) b_grp : ℝ)⁻¹ *
            (∑ S ∈ (Finset.univ.erase i).powersetCard b_grp,
              ‖miniBatchAvg Δbar S - miniBatchAvg Δbar (Finset.univ.erase i)‖ ^ 2) =
          ((n : ℝ) * (((n : ℝ) - 1 - (b_grp : ℝ)) / (((n : ℝ) - 1) ^ 2 * (b_grp : ℝ)))) *
            ∑ i : Fin n, ‖Δbar i‖ ^ 2 := by
        by_cases hn3 : 3 ≤ n
        · have hterm_var : ∀ i : Fin n, (Nat.choose (n - 1) b_grp : ℝ)⁻¹ *
                (∑ S ∈ (Finset.univ.erase i).powersetCard b_grp,
                  ‖miniBatchAvg Δbar S - miniBatchAvg Δbar (Finset.univ.erase i)‖ ^ 2) =
              (((n : ℝ) - 1 - (b_grp : ℝ)) / (((n : ℝ) - 2) * (b_grp : ℝ))) *
                (((n : ℝ) - 1)⁻¹ * ∑ i' ∈ Finset.univ.erase i,
                  ‖Δbar i' - miniBatchAvg Δbar (Finset.univ.erase i)‖ ^ 2) := fun i ↦ by
            have hcard : #(Finset.univ.erase i) = n - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            have hfpc := inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
              (S := Finset.univ.erase i) hb1 (by omega) (by omega) Δbar
            rw [hcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hfpc
            rw [hfpc]; congr 1; ring
          simp_rw [hterm_var, ← Finset.mul_sum, sum_erase_centered_sq_eq hn3 Δbar hsum_Δbar]
          have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
            linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn3]
          field_simp [hn1_ne, hn2_ne, hb_ne]
        · have hn_eq : n = 2 := by omega
          have hb_eq : b_grp = 1 := by omega
          subst hn_eq hb_eq
          have hzero_lhs : ∑ i : Fin 2, (Nat.choose (2 - 1) 1 : ℝ)⁻¹ *
                (∑ S ∈ (Finset.univ.erase i).powersetCard 1,
                  ‖miniBatchAvg Δbar S - miniBatchAvg Δbar (Finset.univ.erase i)‖ ^ 2) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ <|
              Finset.sum_eq_zero fun S hS ↦ by
                have hS_eq : S = Finset.univ.erase i :=
                  Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp hS).1
                    (by rw [(Finset.mem_powersetCard.mp hS).2,
                      Finset.card_erase_of_mem (Finset.mem_univ i)]; norm_num)
                simp [hS_eq]
          rw [hzero_lhs]; norm_num
      have hsig_total : ∑ i : Fin n,
            ((b_grp : ℝ)⁻¹ * ((n : ℝ) - 1)⁻¹) * ((∑ k : Fin n, σ₂ k) - σ₂ i) =
          (b_grp : ℝ)⁻¹ * ∑ i : Fin n, σ₂ i := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; field_simp [hn1_ne, hb_ne]
      rw [hvar_total, hsig_total]; field_simp [hn_ne, hn1_ne, hb_ne]
  rw [hdrift_sum]
  have hyoung_sum : ∑ i : Fin n, ‖e i - ((n : ℝ) / ((n : ℝ) - 1)) • Δbar i‖ ^ 2 ≤
      (1 + 1 / (2 * ((n : ℝ) - 1))) * (∑ i : Fin n, ‖e i‖ ^ 2) +
        ((n : ℝ) ^ 2 / ((n : ℝ) - 1) ^ 2 + 2 * (n : ℝ) ^ 2 / ((n : ℝ) - 1)) *
          ∑ i : Fin n, ‖Δbar i‖ ^ 2 := by
    have hpt : ∀ i : Fin n, ‖e i - ((n : ℝ) / ((n : ℝ) - 1)) • Δbar i‖ ^ 2 ≤
        (1 + 1 / (2 * ((n : ℝ) - 1))) * ‖e i‖ ^ 2 +
          ((n : ℝ) ^ 2 / ((n : ℝ) - 1) ^ 2 + 2 * (n : ℝ) ^ 2 / ((n : ℝ) - 1)) *
            ‖Δbar i‖ ^ 2 := fun i ↦ by
      have hy := young_cross_term (e i) (Δbar i) (by positivity : 0 < 2 * (n : ℝ))
      have hexp : ‖e i - ((n : ℝ) / ((n : ℝ) - 1)) • Δbar i‖ ^ 2 =
          ‖e i‖ ^ 2 + ((n : ℝ) / ((n : ℝ) - 1)) * (-(2 * ⟪e i, Δbar i⟫_ℝ)) +
            ((n : ℝ) ^ 2 / ((n : ℝ) - 1) ^ 2) * ‖Δbar i‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg hn_pos.le hn1_pos.le), mul_pow, div_pow]; ring
      have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg hn_pos.le hn1_pos.le)
      have hsimpl : ((n : ℝ) / ((n : ℝ) - 1)) *
            ((1 / (2 * (n : ℝ))) * ‖e i‖ ^ 2 + 2 * (n : ℝ) * ‖Δbar i‖ ^ 2) =
          (1 / (2 * ((n : ℝ) - 1))) * ‖e i‖ ^ 2 +
            (2 * (n : ℝ) ^ 2 / ((n : ℝ) - 1)) * ‖Δbar i‖ ^ 2 := by
        field_simp [hn_ne, hn1_ne]
      rw [hexp]; linarith
    exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hbn_le : (b_grp : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  have hb1_le : (1 : ℝ) ≤ (b_grp : ℝ) := by exact_mod_cast hb1
  set Se := ∑ i : Fin n, ‖e i‖ ^ 2
  set Sb := ∑ i : Fin n, ‖Δbar i‖ ^ 2
  set Ss := ∑ i : Fin n, σ₂ i
  have hSe : 0 ≤ Se := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSb : 0 ≤ Sb := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let c_e := 1 - 1 / (2 * (n : ℝ))
  let c_1 := 2 * ((n : ℝ) - (b_grp : ℝ)) * ((n : ℝ) + 1) / ((n : ℝ) - 1)
  let c_2 := ((n : ℝ) - 2 * (b_grp : ℝ) + (b_grp : ℝ) ^ 2) / ((b_grp : ℝ) * (n : ℝ))
  have hce : (((b_grp : ℝ) - 1) / (n : ℝ)) +
      (((n : ℝ) - (b_grp : ℝ)) / (n : ℝ)) * (1 + 1 / (2 * ((n : ℝ) - 1))) ≤ c_e := by
    have hd : c_e - ((((b_grp : ℝ) - 1) / (n : ℝ)) +
        (((n : ℝ) - (b_grp : ℝ)) / (n : ℝ)) * (1 + 1 / (2 * ((n : ℝ) - 1)))) =
        ((b_grp : ℝ) - 1) / (2 * (n : ℝ) * ((n : ℝ) - 1)) := by
      dsimp [c_e]; field_simp [hn_ne, hn1_ne]; ring
    linarith [div_nonneg (sub_nonneg.mpr hb1_le) (by positivity : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1))]
  have hc1 : (((n : ℝ) - (b_grp : ℝ)) / (n : ℝ)) *
        ((n : ℝ) ^ 2 / ((n : ℝ) - 1) ^ 2 + 2 * (n : ℝ) ^ 2 / ((n : ℝ) - 1)) +
      (((n : ℝ) - (b_grp : ℝ)) * ((n : ℝ) - 1 - (b_grp : ℝ)) /
        (((n : ℝ) - 1) ^ 2 * (b_grp : ℝ))) ≤ c_1 := by
    have hd : c_1 - ((((n : ℝ) - (b_grp : ℝ)) / (n : ℝ)) *
          ((n : ℝ) ^ 2 / ((n : ℝ) - 1) ^ 2 + 2 * (n : ℝ) ^ 2 / ((n : ℝ) - 1)) +
        (((n : ℝ) - (b_grp : ℝ)) * ((n : ℝ) - 1 - (b_grp : ℝ)) /
          (((n : ℝ) - 1) ^ 2 * (b_grp : ℝ)))) =
        ((n : ℝ) - (b_grp : ℝ)) * ((b_grp : ℝ) - 1) / (((n : ℝ) - 1) * (b_grp : ℝ)) := by
      dsimp [c_1]; field_simp [hn_ne, hn1_ne, hb_ne]; ring
    linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hbn_le) (sub_nonneg.mpr hb1_le))
      (by positivity : 0 ≤ ((n : ℝ) - 1) * (b_grp : ℝ))]
  have hc2 : (((b_grp : ℝ) - 1) / (n : ℝ)) +
      ((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ)) = c_2 := by
    dsimp [c_2]; field_simp [hn_ne, hb_ne]; ring
  have hc2_nn : 0 ≤ c_2 := div_nonneg (by nlinarith [sq_nonneg ((b_grp : ℝ) - 1)]) (by positivity)
  have hd1_nn : 0 ≤ c_1 := div_nonneg (mul_nonneg (by linarith) (by linarith)) hn1_pos.le
  have hsim1 : (n : ℝ)⁻¹ * Sb ≤ δ₁ ^ 2 * ‖xNext - x‖ ^ 2 :=
    (isAcrossGroupSimilar_iff.mp hδ₁).2 xNext x
  have hsim2 : (n : ℝ)⁻¹ * Ss ≤ δ₂ ^ 2 * ‖xNext - x‖ ^ 2 := by
    have hrew : (n : ℝ)⁻¹ * Ss =
        ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ k : Fin m, ‖Δtilde i k‖ ^ 2 := by
      simp only [Ss, σ₂, ← Finset.mul_sum, mul_inv_rev]; ring
    exact hrew.trans_le ((isWithinGroupSimilar_iff.mp hδ₂).2 xNext x)
  have hstep1 := mul_le_mul_of_nonneg_left hyoung_sum (div_nonneg (sub_nonneg.mpr hbn_le) hn_pos.le)
  have hcomb : (((b_grp : ℝ) - 1) / (n : ℝ)) * (Se + Ss) +
        ((((n : ℝ) - (b_grp : ℝ)) / (n : ℝ)) *
            (∑ i, ‖e i - ((n : ℝ) / ((n : ℝ) - 1)) • Δbar i‖ ^ 2) +
          (((n : ℝ) - (b_grp : ℝ)) * ((n : ℝ) - 1 - (b_grp : ℝ)) /
            (((n : ℝ) - 1) ^ 2 * (b_grp : ℝ))) * Sb +
          (((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ))) * Ss) ≤
      c_e * Se + c_1 * Sb + c_2 * Ss := by
    linarith [mul_le_mul_of_nonneg_right hce hSe, mul_le_mul_of_nonneg_right hc1 hSb,
      congrArg (· * Ss) hc2]
  have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hn_pos.le)
  rw [Finset.sum_add_distrib]
  linarith [mul_le_mul_of_nonneg_left hsim1 hd1_nn, mul_le_mul_of_nonneg_left hsim2 hc2_nn,
    show (n : ℝ)⁻¹ * (c_e * Se + c_1 * Sb + c_2 * Ss) =
      c_e * ((n : ℝ)⁻¹ * Se) + c_1 * ((n : ℝ)⁻¹ * Sb) + c_2 * ((n : ℝ)⁻¹ * Ss) by ring]

private lemma step_global_error_le {d n m b_grp : ℕ} (hn2 : 2 ≤ n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {δ₁ δ₂ : ℝ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hδ₁ : IsAcrossGroupSimilar fij δ₁) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (x xNext : EuclideanSpace ℝ (Fin d)) (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ s : Alg2StepDraw n m b_grp,
        (alg2StepPMF (by omega) hm hb1 hbn s).toReal *
          ‖tableAvg (alg2NextTable fij x xNext g s) - gradient (avgObj fij) xNext‖ ^ 2 ≤
      (((n : ℝ) - 2) / (n : ℝ)) * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 +
        (2 / (n : ℝ) ^ 3) * (∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2) +
        (2 * ((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * ((n : ℝ) - 1))) * δ₁ ^ 2 * ‖xNext - x‖ ^ 2 +
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) + (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ) ^ 2)) *
          δ₂ ^ 2 * ‖xNext - x‖ ^ 2 := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hb_pos : (0 : ℝ) < (b_grp : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_ne : (b_grp : ℝ) ≠ 0 := hb_pos.ne'
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  have hbn_le : (b_grp : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  let Z : Alg2StepDraw n m b_grp → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ tableAvg (alg2NextTable fij x xNext g s) - gradient (avgObj fij) xNext
  let M : EuclideanSpace ℝ (Fin d) :=
    (((n : ℝ) - 1) / (n : ℝ)) • (tableAvg g - gradient (avgObj fij) x)
  have hprob_sum := sum_alg2StepPMF_toReal hn hm hb1 hbn
  have hmean_zero : ∑ s : Alg2StepDraw n m b_grp,
      (alg2StepPMF hn hm hb1 hbn s).toReal • (Z s - M) = 0 := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, step_mean_est_sub_grad hn hm hb1 hbn hdiff x xNext g,
      ← Finset.sum_smul, hprob_sum, one_smul, sub_self]
  have hbias_var : ∑ s : Alg2StepDraw n m b_grp, (alg2StepPMF hn hm hb1 hbn s).toReal * ‖Z s‖ ^ 2 =
      (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 +
        ∑ s : Alg2StepDraw n m b_grp, (alg2StepPMF hn hm hb1 hbn s).toReal * ‖Z s - M‖ ^ 2 := by
    have hexp : ∀ s : Alg2StepDraw n m b_grp,
        (alg2StepPMF hn hm hb1 hbn s).toReal * ‖Z s‖ ^ 2 =
          (alg2StepPMF hn hm hb1 hbn s).toReal * ‖M‖ ^ 2 +
            2 * ⟪M, (alg2StepPMF hn hm hb1 hbn s).toReal • (Z s - M)⟫_ℝ +
            (alg2StepPMF hn hm hb1 hbn s).toReal * ‖Z s - M‖ ^ 2 := fun s ↦ by
      conv_lhs => rw [show Z s = M + (Z s - M) by abel]
      rw [norm_add_sq_real, real_inner_smul_right]; ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hprob_sum, one_mul,
      ← Finset.mul_sum, ← inner_sum, hmean_zero, inner_zero_right, mul_zero, add_zero,
      norm_smul, Real.norm_of_nonneg (div_nonneg hn1_pos.le hn_pos.le), mul_pow]
  rw [hbias_var]
  let Δbar : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ gradient (groupObj fij i) xNext - gradient (avgObj fij) xNext -
      gradient (groupObj fij i) x + gradient (avgObj fij) x
  let Δtilde : Fin n → Fin m → EuclideanSpace ℝ (Fin d) :=
    fun i k ↦ gradient (fij i k) xNext - gradient (groupObj fij i) xNext -
      gradient (fij i k) x + gradient (groupObj fij i) x
  let σ₂ : Fin n → ℝ := fun i ↦ (m : ℝ)⁻¹ * ∑ k : Fin m, ‖Δtilde i k‖ ^ 2
  let R : AnchoredSubset n b_grp → EuclideanSpace ℝ (Fin d) := fun u ↦
    (n : ℝ)⁻¹ • (gradient (groupObj fij u.1.1) x - gradient (avgObj fij) x -
      g u.1.1 + tableAvg g) + miniBatchAvg Δbar (activeGroups u)
  let coef : AnchoredSubset n b_grp → Fin n → ℝ := fun u i ↦
    if i = u.1.1 then ((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ))
    else if i ∈ u.1.2 then (b_grp : ℝ)⁻¹ else 0
  have hdecomp : ∀ (u : AnchoredSubset n b_grp) (j : Fin n → Fin m),
      Z (u, j) - M = R u + ∑ i : Fin n, coef u i • Δtilde i (j i) := fun u j ↦ by
    have hnot : u.1.1 ∉ u.1.2 := anchor_notMem_recSubset u
    have hsub_Ω : u.1.2 ⊆ Finset.univ.erase u.1.1 := (Finset.mem_powersetCard.mp u.2).1
    have hsum_coef : ∑ i : Fin n, coef u i • Δtilde i (j i) =
        (((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ))) • Δtilde u.1.1 (j u.1.1) +
          (b_grp : ℝ)⁻¹ • ∑ i ∈ u.1.2, Δtilde i (j i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u.1.1)]
      simp only [coef, ↓reduceIte]; congr 1; rw [← Finset.sum_subset hsub_Ω, Finset.smul_sum]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          simp [show i ≠ u.1.1 from fun heq ↦ hnot (heq ▸ hi), hi]
      · exact fun i hi hni ↦ by simp [(Finset.mem_erase.mp hi).1, hni]
    have hdr : alg2Drift fij x xNext (u, j) =
        (gradient (avgObj fij) xNext - gradient (avgObj fij) x) +
          miniBatchAvg Δbar (activeGroups u) + (b_grp : ℝ)⁻¹ • Δtilde u.1.1 (j u.1.1) +
          (b_grp : ℝ)⁻¹ • ∑ i ∈ u.1.2, Δtilde i (j i) := by
      rw [alg2Drift_apply]; dsimp only
      rw [miniBatchAvg_def, card_activeGroups hb1 u]
      have hterm : ∀ i ∈ activeGroups u,
          gradient (fij i (j i)) xNext - gradient (fij i (j i)) x =
            (gradient (avgObj fij) xNext - gradient (avgObj fij) x) +
              Δbar i + Δtilde i (j i) := fun _ _ ↦ by simp only [Δbar, Δtilde]; abel
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, card_activeGroups hb1 u, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_add, smul_add, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
      conv_lhs => arg 2; rw [activeGroups_apply, Finset.sum_insert hnot, smul_add]
      abel_nf
    have hanc_split : gradient (groupObj fij u.1.1) xNext - g u.1.1 -
        (gradient (fij u.1.1 (j u.1.1)) xNext - gradient (fij u.1.1 (j u.1.1)) x) =
      (gradient (groupObj fij u.1.1) x - g u.1.1) - Δtilde u.1.1 (j u.1.1) := by
      simp only [Δtilde]; abel
    simp only [Z, M, R]
    rw [tableAvg_alg2NextTable_eq hn hb1 fij x xNext g (u, j)]
    dsimp only
    rw [hanc_split, hdr, hsum_coef,
      show ((n : ℝ) - 1) / (n : ℝ) = 1 - (n : ℝ)⁻¹ by field_simp [hn_ne],
      show ((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ)) =
        (b_grp : ℝ)⁻¹ - (n : ℝ)⁻¹ by field_simp [hb_ne, hn_ne],
      sub_smul, one_smul, sub_smul]
    simp only [smul_sub, smul_add]; abel
  have hinner_u : ∀ u : AnchoredSubset n b_grp,
      ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m, ‖Z (u, j) - M‖ ^ 2 =
        ‖R u‖ ^ 2 + ∑ i : Fin n, (coef u i) ^ 2 * σ₂ i := fun u ↦ by
    simp_rw [hdecomp u]
    rw [avg_fun_fin_centered_sum_norm_sq hm (R u) (fun i k ↦ coef u i • Δtilde i k)
      (fun i ↦ by rw [← Finset.smul_sum, sum_centered_inner_zero hm hdiff x xNext i, smul_zero])]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm : ∀ k : Fin m, ‖coef u i • Δtilde i k‖ ^ 2 = (coef u i) ^ 2 * ‖Δtilde i k‖ ^ 2 :=
      fun _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hnorm, ← Finset.mul_sum]; rw [← mul_assoc, mul_comm (m : ℝ)⁻¹, mul_assoc]
  have hvar_split : ∑ s : Alg2StepDraw n m b_grp,
        (alg2StepPMF hn hm hb1 hbn s).toReal * ‖Z s - M‖ ^ 2 =
      ancAvg (fun u ↦ ‖R u‖ ^ 2) +
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) + (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ) ^ 3)) *
          ∑ i : Fin n, σ₂ i := by
    have hs := sum_alg2StepPMF_eq hn hm hb1 hbn (fun s ↦ ‖Z s - M‖ ^ 2)
    simp only [smul_eq_mul] at hs; rw [hs]; simp_rw [hinner_u]; rw [ancAvg_add]; congr 1
    rw [ancAvg, smul_eq_mul, Finset.sum_comm, Finset.mul_sum]
    have hcoef_i : ∀ i : Fin n, ((n : ℝ) * (Nat.choose (n - 1) (b_grp - 1) : ℝ))⁻¹ *
          (∑ u : AnchoredSubset n b_grp, (coef u i) ^ 2 * σ₂ i) =
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) + (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ) ^ 3)) * σ₂ i := by
      intro i
      have hsq_u : ∀ u : AnchoredSubset n b_grp, (coef u i) ^ 2 =
          (if i = u.1.1 then (1 : ℝ) else 0) *
              (((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ))) ^ 2 +
            (if i ∈ u.1.2 then (1 : ℝ) else 0) * (b_grp : ℝ)⁻¹ ^ 2 := fun u ↦ by
        have hnot : u.1.1 ∉ u.1.2 := anchor_notMem_recSubset u
        simp only [coef]
        by_cases h1 : i = u.1.1
        · subst h1; simp [hnot]
        · by_cases h2 : i ∈ u.1.2 <;> simp [h1, h2]
      rw [← Finset.sum_mul, ← mul_assoc]; congr 1
      simp_rw [hsq_u, Finset.sum_add_distrib, mul_add, ← Finset.sum_mul, ← mul_assoc]
      have hanc : ((n : ℝ) * (Nat.choose (n - 1) (b_grp - 1) : ℝ))⁻¹ *
          ∑ u : AnchoredSubset n b_grp, (if i = u.1.1 then (1 : ℝ) else 0) = (n : ℝ)⁻¹ := by
        simpa [ancAvg, smul_eq_mul] using
          ancAvg_anchor hb1 hbn (fun k : Fin n ↦ if i = k then (1 : ℝ) else 0)
      have hrec : ((n : ℝ) * (Nat.choose (n - 1) (b_grp - 1) : ℝ))⁻¹ *
          ∑ u : AnchoredSubset n b_grp, (if i ∈ u.1.2 then (1 : ℝ) else 0) =
          ((b_grp : ℝ) - 1) / (n : ℝ) := by
        simpa [ancAvg, smul_eq_mul] using ancAvg_mem_rec hn hb1 hbn i
      rw [hanc, hrec]; field_simp [hn_ne, hb_ne]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hcoef_i i, ← Finset.mul_sum]
  rw [hvar_split]
  have hR_le : ancAvg (fun u ↦ ‖R u‖ ^ 2) ≤
      (2 / (n : ℝ) ^ 3) * (∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2) -
        (2 / (n : ℝ) ^ 2) * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 +
        (2 * ((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * ((n : ℝ) - 1))) *
          δ₁ ^ 2 * ‖xNext - x‖ ^ 2 := by
    have hsum_le : ancAvg (fun u ↦ ‖R u‖ ^ 2) ≤
        2 * ancAvg (fun u : AnchoredSubset n b_grp ↦ ‖(n : ℝ)⁻¹ • (gradient (groupObj fij u.1.1) x -
          gradient (avgObj fij) x - g u.1.1 + tableAvg g)‖ ^ 2) +
        2 * ancAvg (fun u : AnchoredSubset n b_grp ↦ ‖miniBatchAvg Δbar (activeGroups u)‖ ^ 2) := by
      simp only [ancAvg, smul_eq_mul]
      have h := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun (u : AnchoredSubset n b_grp) (_ : u ∈ Finset.univ) ↦
          norm_add_sq_le_two
            ((n : ℝ)⁻¹ • (gradient (groupObj fij u.1.1) x - gradient (avgObj fij) x -
              g u.1.1 + tableAvg g))
            (miniBatchAvg Δbar (activeGroups u)))
        (by positivity : 0 ≤ ((n : ℝ) * (Nat.choose (n - 1) (b_grp - 1) : ℝ))⁻¹)
      rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum] at h; linarith
    have hU : 2 * ancAvg (n := n) (b_grp := b_grp) (fun u ↦
          ‖(n : ℝ)⁻¹ • (gradient (groupObj fij u.1.1) x - gradient (avgObj fij) x -
            g u.1.1 + tableAvg g)‖ ^ 2) =
        (2 / (n : ℝ) ^ 3) * (∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2) -
          (2 / (n : ℝ) ^ 2) * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 := by
      rw [ancAvg_anchor hb1 hbn (fun i ↦
        ‖(n : ℝ)⁻¹ • (gradient (groupObj fij i) x - gradient (avgObj fij) x -
          g i + tableAvg g)‖ ^ 2), smul_eq_mul]
      let e : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ g i - gradient (groupObj fij i) x
      have he_avg : (n : ℝ)⁻¹ • ∑ k : Fin n, e k = tableAvg g - gradient (avgObj fij) x := by
        simp only [e, Finset.sum_sub_distrib, smul_sub, ← tableAvg_apply,
          ← gradient_avgObj hdiff x]
      have hterm_U : ∀ i : Fin n,
          ‖(n : ℝ)⁻¹ • (gradient (groupObj fij i) x - gradient (avgObj fij) x -
            g i + tableAvg g)‖ ^ 2 =
          (n : ℝ)⁻¹ ^ 2 * ‖e i - (n : ℝ)⁻¹ • ∑ k : Fin n, e k‖ ^ 2 := fun i ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow, he_avg,
          show gradient (groupObj fij i) x - gradient (avgObj fij) x - g i + tableAvg g =
            -(e i - (tableAvg g - gradient (avgObj fij) x)) by simp only [e]; abel, norm_neg]
      simp_rw [hterm_U, ← Finset.mul_sum]
      rw [PaperLib.Optimization.sum_norm_sub_avg_sq e, he_avg]
      simp only [e]; field_simp [hn_ne]
    have hV : 2 * ancAvg (n := n) (b_grp := b_grp)
          (fun u ↦ ‖miniBatchAvg Δbar (activeGroups u)‖ ^ 2) ≤
        (2 * ((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * ((n : ℝ) - 1))) *
          δ₁ ^ 2 * ‖xNext - x‖ ^ 2 := by
      rw [ancAvg_activeGroups hb1 hbn (fun S ↦ ‖miniBatchAvg Δbar S‖ ^ 2), smul_eq_mul]
      have hsum_Δbar : miniBatchAvg Δbar Finset.univ = 0 := by
        rw [miniBatchAvg_def, sum_centered_outer_zero hn hdiff x xNext, smul_zero]
      have hfpc := inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
        (S := (Finset.univ : Finset (Fin n))) hb1
        (by simpa [Finset.card_univ, Fintype.card_fin] using hbn)
        (by simpa [Finset.card_univ, Fintype.card_fin] using hn2) Δbar
      simp only [Finset.card_univ, Fintype.card_fin, hsum_Δbar, sub_zero] at hfpc; rw [hfpc]
      have hm1 := mul_le_mul_of_nonneg_left ((isAcrossGroupSimilar_iff.mp hδ₁).2 xNext x)
        (div_nonneg (by linarith) (by positivity) :
          0 ≤ ((n : ℝ) - (b_grp : ℝ)) / (((n : ℝ) - 1) * (b_grp : ℝ)))
      exact (mul_le_mul_of_nonneg_left hm1 (by norm_num)).trans_eq
        (by field_simp [hb_ne, hn1_ne])
    linarith
  have hsim2_le : (((n : ℝ) ^ 2 - 2 * (n : ℝ) + (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ) ^ 3)) *
        (∑ i : Fin n, σ₂ i) ≤
      (((n : ℝ) ^ 2 - 2 * (n : ℝ) + (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ) ^ 2)) *
        δ₂ ^ 2 * ‖xNext - x‖ ^ 2 := by
    have hc_nn : 0 ≤ ((n : ℝ) ^ 2 - 2 * (n : ℝ) + (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ) ^ 3) :=
      div_nonneg (by
        have : (1 : ℝ) ≤ (b_grp : ℝ) := by exact_mod_cast hb1
        nlinarith [sq_nonneg ((n : ℝ) - 1)]) (by positivity)
    have hsim2 : ∑ i : Fin n, σ₂ i ≤ (n : ℝ) * (δ₂ ^ 2 * ‖xNext - x‖ ^ 2) := by
      have hrew : (n : ℝ)⁻¹ * ∑ i : Fin n, σ₂ i =
          ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ k : Fin m, ‖Δtilde i k‖ ^ 2 := by
        simp only [σ₂, ← Finset.mul_sum, mul_inv_rev]; ring
      have hm2 := mul_le_mul_of_nonneg_left
        (hrew.trans_le ((isWithinGroupSimilar_iff.mp hδ₂).2 xNext x)) hn_pos.le
      rwa [mul_inv_cancel_left₀ hn_ne] at hm2
    exact (mul_le_mul_of_nonneg_left hsim2 hc_nn).trans_eq (by field_simp [hb_ne, hn_ne])
  have hcoef_g : (((n : ℝ) - 1) / (n : ℝ)) ^ 2 - 2 / (n : ℝ) ^ 2 ≤ ((n : ℝ) - 2) / (n : ℝ) := by
    have hd : ((n : ℝ) - 2) / (n : ℝ) - ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 - 2 / (n : ℝ) ^ 2) =
        1 / (n : ℝ) ^ 2 := by field_simp [hn_ne]; ring
    linarith [show 0 ≤ 1 / (n : ℝ) ^ 2 by positivity]
  linarith [mul_le_mul_of_nonneg_right hcoef_g (sq_nonneg ‖tableAvg g - gradient (avgObj fij) x‖)]

/-- Conditional mean recursion for the aggregated gradient estimator error in the `n > m` regime:
`E[g^{t+1} - ∇f(x^{t+1}) | ℱ^t] = ((n - 1) / n) • (g^t - ∇f(x^t))`. -/
theorem condExp_alg2IterEst_sub_grad {d n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (alg2TrajMeasure hn hm hb1 hbn)[fun ξ ↦
        alg2IterEst fij γ x₀ g₀ ξ (t + 1) -
          gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ (t + 1)) |
        alg2Filtration fij γ x₀ g₀ t]
      =ᵐ[alg2TrajMeasure hn hm hb1 hbn]
      fun ξ ↦ (((n : ℝ) - 1) / (n : ℝ)) •
        (alg2IterEst fij γ x₀ g₀ ξ t - gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)) := by
  let Φ : EuclideanSpace ℝ (Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) →
      Alg2StepDraw n m b_grp → EuclideanSpace ℝ (Fin d) :=
    fun x g s ↦ tableAvg (alg2NextTable fij x (x - γ • tableAvg g) g s) -
      gradient (avgObj fij) (x - γ • tableAvg g)
  have hstep := condExp_alg2Step hn hm hb1 hbn fij γ x₀ g₀ Φ t
  have hfn : (fun ξ ↦ alg2IterEst fij γ x₀ g₀ ξ (t + 1) -
        gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ (t + 1))) =
      fun ξ ↦ Φ (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterTable fij γ x₀ g₀ ξ t) (ξ t) := by
    ext ξ; simp only [Φ, alg2IterEst_eq_tableAvg, alg2IterTable_succ, alg2IterX_succ]
  rw [hfn]; filter_upwards [hstep] with ξ hξ; rw [hξ, alg2IterEst_eq_tableAvg]
  exact step_mean_est_sub_grad hn hm hb1 hbn hdiff _ _ _

/-- Average table estimator variance recursion in the `n > m` regime. -/
theorem silage_ngt_m_avg_comp_error {d n m b_grp : ℕ} (hn2 : 2 ≤ n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {δ₁ δ₂ : ℝ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hδ₁ : IsAcrossGroupSimilar fij δ₁) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (alg2TrajMeasure (by omega) hm hb1 hbn)[fun ξ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖alg2IterTable fij γ x₀ g₀ ξ (t + 1) i -
            gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2 |
        alg2Filtration fij γ x₀ g₀ t]
      ≤ᵐ[alg2TrajMeasure (by omega) hm hb1 hbn]
      fun ξ ↦ (1 - 1 / (2 * (n : ℝ))) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖alg2IterTable fij γ x₀ g₀ ξ t i -
            gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) +
        (2 * ((n : ℝ) - (b_grp : ℝ)) * ((n : ℝ) + 1) / ((n : ℝ) - 1)) * δ₁ ^ 2 *
          ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 +
        (((n : ℝ) - 2 * (b_grp : ℝ) + (b_grp : ℝ) ^ 2) / ((b_grp : ℝ) * (n : ℝ))) * δ₂ ^ 2 *
          ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 := by
  let Φ : EuclideanSpace ℝ (Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) →
      Alg2StepDraw n m b_grp → ℝ :=
    fun x g s ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖alg2NextTable fij x (x - γ • tableAvg g) g s i -
        gradient (groupObj fij i) (x - γ • tableAvg g)‖ ^ 2
  have hstep := condExp_alg2Step (by omega) hm hb1 hbn fij γ x₀ g₀ Φ t
  have hfn : (fun ξ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖alg2IterTable fij γ x₀ g₀ ξ (t + 1) i -
          gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2) =
      fun ξ ↦ Φ (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterTable fij γ x₀ g₀ ξ t) (ξ t) := by
    ext ξ; simp only [Φ, alg2IterTable_succ, alg2IterX_succ, alg2IterEst_eq_tableAvg]
  rw [hfn]; filter_upwards [hstep] with ξ hξ
  rw [hξ, alg2IterX_succ, alg2IterEst_eq_tableAvg]; simp only [Φ, smul_eq_mul]
  exact step_avg_comp_error_le hn2 hm hb1 hbn hδ₁ hδ₂ hdiff _ _ _

/-- Global aggregated estimator variance recursion in the `n > m` regime. -/
theorem silage_ngt_m_global_error {d n m b_grp : ℕ} (hn2 : 2 ≤ n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {δ₁ δ₂ : ℝ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hδ₁ : IsAcrossGroupSimilar fij δ₁) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (alg2TrajMeasure (by omega) hm hb1 hbn)[fun ξ ↦
        ‖alg2IterEst fij γ x₀ g₀ ξ (t + 1) -
          gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2 |
        alg2Filtration fij γ x₀ g₀ t]
      ≤ᵐ[alg2TrajMeasure (by omega) hm hb1 hbn]
      fun ξ ↦ (((n : ℝ) - 2) / (n : ℝ)) *
          ‖alg2IterEst fij γ x₀ g₀ ξ t - gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 +
        (2 / (n : ℝ) ^ 3) * (∑ i : Fin n,
          ‖alg2IterTable fij γ x₀ g₀ ξ t i -
            gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) +
        (2 * ((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * ((n : ℝ) - 1))) * δ₁ ^ 2 *
          ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 +
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) + (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ) ^ 2)) * δ₂ ^ 2 *
          ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 := by
  let Φ : EuclideanSpace ℝ (Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) →
      Alg2StepDraw n m b_grp → ℝ :=
    fun x g s ↦ ‖tableAvg (alg2NextTable fij x (x - γ • tableAvg g) g s) -
      gradient (avgObj fij) (x - γ • tableAvg g)‖ ^ 2
  have hstep := condExp_alg2Step (by omega) hm hb1 hbn fij γ x₀ g₀ Φ t
  have hfn : (fun ξ ↦ ‖alg2IterEst fij γ x₀ g₀ ξ (t + 1) -
        gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2) =
      fun ξ ↦ Φ (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterTable fij γ x₀ g₀ ξ t) (ξ t) := by
    ext ξ; simp only [Φ, alg2IterEst_eq_tableAvg, alg2IterTable_succ, alg2IterX_succ]
  rw [hfn]; filter_upwards [hstep] with ξ hξ
  rw [hξ, alg2IterX_succ, alg2IterEst_eq_tableAvg]; simp only [Φ, smul_eq_mul]
  exact step_global_error_le hn2 hm hb1 hbn hδ₁ hδ₂ hdiff _ _ _

private lemma integrable_alg2StepSq {d n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun ξ : ℕ → Alg2StepDraw n m b_grp ↦
      ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2)
      (alg2TrajMeasure hn hm hb1 hbn) := by
  have hfn : (fun ξ : ℕ → Alg2StepDraw n m b_grp ↦
        ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2) =
      fun ξ ↦ ‖alg2IterX fij γ x₀ g₀ ξ t - γ • tableAvg (alg2IterTable fij γ x₀ g₀ ξ t) -
        alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 := by
    ext ξ; simp only [alg2IterX_succ, alg2IterEst_eq_tableAvg]
  rw [hfn]; exact integrable_alg2Iter hn hm hb1 hbn fij γ x₀ g₀
    (fun x g ↦ ‖x - γ • tableAvg g - x‖ ^ 2) t

/-- Unconditional expectation form of `silage_ngt_m_avg_comp_error`. -/
theorem silage_ngt_m_avg_comp_error_integral {d n m b_grp : ℕ} (hn2 : 2 ≤ n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {δ₁ δ₂ : ℝ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hδ₁ : IsAcrossGroupSimilar fij δ₁) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let P := alg2TrajMeasure (by omega) hm hb1 hbn
    ∫ ξ, ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖alg2IterTable fij γ x₀ g₀ ξ (t + 1) i -
          gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2) ∂P ≤
      (1 - 1 / (2 * (n : ℝ))) * (∫ ξ, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖alg2IterTable fij γ x₀ g₀ ξ t i -
            gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) ∂P) +
        (2 * ((n : ℝ) - (b_grp : ℝ)) * ((n : ℝ) + 1) / ((n : ℝ) - 1)) * δ₁ ^ 2 *
          (∫ ξ, ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂P) +
        (((n : ℝ) - 2 * (b_grp : ℝ) + (b_grp : ℝ) ^ 2) / ((b_grp : ℝ) * (n : ℝ))) * δ₂ ^ 2 *
          (∫ ξ, ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂P) := by
  dsimp only; have hn : 0 < n := by omega
  set P := alg2TrajMeasure hn hm hb1 hbn
  have h1 := integrable_alg2Iter hn hm hb1 hbn fij γ x₀ g₀
    (fun x g ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2) t
  have hs := integrable_alg2StepSq hn hm hb1 hbn fij γ x₀ g₀ t
  let c₀ := 1 - 1 / (2 * (n : ℝ))
  let c₁ := (2 * ((n : ℝ) - (b_grp : ℝ)) * ((n : ℝ) + 1) / ((n : ℝ) - 1)) * δ₁ ^ 2
  let c₂ := (((n : ℝ) - 2 * (b_grp : ℝ) + (b_grp : ℝ) ^ 2) / ((b_grp : ℝ) * (n : ℝ))) * δ₂ ^ 2
  have hae := silage_ngt_m_avg_comp_error hn2 hm hb1 hbn hδ₁ hδ₂ hdiff γ x₀ g₀ t
  have hi01 : Integrable (fun ξ ↦ c₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖alg2IterTable fij γ x₀ g₀ ξ t i -
        gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) +
      c₁ * ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2) P :=
    Integrable.add (h1.const_mul c₀) (hs.const_mul c₁)
  have hmono := integral_mono_ae integrable_condExp (Integrable.add hi01 (hs.const_mul c₂)) hae
  dsimp only [Pi.add_apply] at hmono
  rw [integral_condExp ((alg2Filtration fij γ x₀ g₀).le t), integral_add hi01 (hs.const_mul c₂),
    integral_add (h1.const_mul c₀) (hs.const_mul c₁), integral_const_mul c₀, integral_const_mul c₁,
    integral_const_mul c₂] at hmono
  exact hmono

/-- Unconditional expectation form of `silage_ngt_m_global_error`. -/
theorem silage_ngt_m_global_error_integral {d n m b_grp : ℕ} (hn2 : 2 ≤ n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {δ₁ δ₂ : ℝ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hδ₁ : IsAcrossGroupSimilar fij δ₁) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let P := alg2TrajMeasure (by omega) hm hb1 hbn
    ∫ ξ, ‖alg2IterEst fij γ x₀ g₀ ξ (t + 1) -
        gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2 ∂P ≤
      (((n : ℝ) - 2) / (n : ℝ)) * (∫ ξ, ‖alg2IterEst fij γ x₀ g₀ ξ t -
          gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 ∂P) +
        (2 / (n : ℝ) ^ 3) * (∫ ξ, (∑ i : Fin n,
          ‖alg2IterTable fij γ x₀ g₀ ξ t i -
            gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) ∂P) +
        (2 * ((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * ((n : ℝ) - 1))) * δ₁ ^ 2 *
          (∫ ξ, ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂P) +
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) + (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ) ^ 2)) * δ₂ ^ 2 *
          (∫ ξ, ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂P) := by
  dsimp only; have hn : 0 < n := by omega
  set P := alg2TrajMeasure hn hm hb1 hbn
  have h1 : Integrable (fun ξ : ℕ → Alg2StepDraw n m b_grp ↦ ‖alg2IterEst fij γ x₀ g₀ ξ t -
      gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) P := by
    simp_rw [alg2IterEst_eq_tableAvg]
    exact integrable_alg2Iter hn hm hb1 hbn fij γ x₀ g₀
      (fun x g ↦ ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2) t
  have h2 := integrable_alg2Iter hn hm hb1 hbn fij γ x₀ g₀
    (fun x g ↦ ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2) t
  have hs := integrable_alg2StepSq hn hm hb1 hbn fij γ x₀ g₀ t
  let c₀ := ((n : ℝ) - 2) / (n : ℝ)
  let c_t := 2 / (n : ℝ) ^ 3
  let c₁ := (2 * ((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * ((n : ℝ) - 1))) * δ₁ ^ 2
  let c₂ := (((n : ℝ) ^ 2 - 2 * (n : ℝ) + (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ) ^ 2)) * δ₂ ^ 2
  have hae := silage_ngt_m_global_error hn2 hm hb1 hbn hδ₁ hδ₂ hdiff γ x₀ g₀ t
  have hi0t : Integrable (fun ξ ↦ c₀ * ‖alg2IterEst fij γ x₀ g₀ ξ t -
      gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 +
      c_t * ∑ i : Fin n, ‖alg2IterTable fij γ x₀ g₀ ξ t i -
        gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) P :=
    Integrable.add (h1.const_mul c₀) (h2.const_mul c_t)
  have hi01 : Integrable (fun ξ ↦ (c₀ * ‖alg2IterEst fij γ x₀ g₀ ξ t -
      gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 +
      c_t * ∑ i : Fin n, ‖alg2IterTable fij γ x₀ g₀ ξ t i -
        gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) +
      c₁ * ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2) P :=
    Integrable.add hi0t (hs.const_mul c₁)
  have hmono := integral_mono_ae integrable_condExp (Integrable.add hi01 (hs.const_mul c₂)) hae
  dsimp only [Pi.add_apply] at hmono
  rw [integral_condExp ((alg2Filtration fij γ x₀ g₀).le t), integral_add hi01 (hs.const_mul c₂),
    integral_add hi0t (hs.const_mul c₁), integral_add (h1.const_mul c₀) (h2.const_mul c_t),
    integral_const_mul c₀, integral_const_mul c_t, integral_const_mul c₁,
    integral_const_mul c₂] at hmono
  exact hmono

/-! ### Theorem 2: Nonconvex convergence in the `n > m` regime -/

private lemma quadratic_step_nonneg {a L γ : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hγ0 : 0 < γ)
    (hγ : γ * (L + Real.sqrt a) ≤ 1) :
    L / 2 - 1 / (2 * γ) + (γ / 2) * a ≤ 0 := by
  have hs : γ * Real.sqrt a ≤ 1 := by linarith [mul_nonneg hγ0.le hL]
  have hq : a * γ ^ 2 + L * γ ≤ 1 := calc
    a * γ ^ 2 + L * γ = (γ * Real.sqrt a) * (γ * Real.sqrt a) + L * γ := by
      conv_lhs => rw [← Real.sq_sqrt ha]
      ring
    _ ≤ 1 * (γ * Real.sqrt a) + L * γ := by nlinarith [mul_nonneg hγ0.le (Real.sqrt_nonneg a), hs]
    _ = γ * (L + Real.sqrt a) := by ring
    _ ≤ 1 := hγ
  rw [show L / 2 - 1 / (2 * γ) + (γ / 2) * a = (a * γ ^ 2 + L * γ - 1) / (2 * γ) by
    field_simp [hγ0.ne']; ring]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- One-step conditional Lyapunov descent inequality for SILAGE in the `n > m` regime. -/
theorem silage_ngt_m_lyapunov_step {d n m b_grp : ℕ} (hn2 : 2 ≤ n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) (finf : ℝ) {L δ₁ δ₂ γ : ℝ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : IsAvgSmooth fij L) (hδ₁ : IsAcrossGroupSimilar fij δ₁)
    (hδ₂ : IsWithinGroupSimilar fij δ₂) (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (hγ0 : 0 < γ)
    (hγ : γ * (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp)) ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (alg2TrajMeasure (by omega) hm hb1 hbn)[fun ξ ↦
        lyapunovNgtM fij finf γ x₀ g₀ ξ (t + 1) | alg2Filtration fij γ x₀ g₀ t]
      ≤ᵐ[alg2TrajMeasure (by omega) hm hb1 hbn]
      fun ξ ↦ lyapunovNgtM fij finf γ x₀ g₀ ξ t -
        (γ / 2) * ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 := by
  have hn : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb_ne : (b_grp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  have hbn_le : (b_grp : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  have hb1_le : (1 : ℝ) ≤ (b_grp : ℝ) := by exact_mod_cast hb1
  have ha_nn : 0 ≤ δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp :=
    add_nonneg (mul_nonneg (sq_nonneg _) (a1Batch_nonneg hn2 hbn))
      (mul_nonneg (sq_nonneg _) (a2Batch_pos hn2 hb1).le)
  have hstep_coef := quadratic_step_nonneg ha_nn (isAvgSmooth_iff_lipschitz.mp hsmooth).1 hγ0 hγ
  let Φ : EuclideanSpace ℝ (Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) →
      Alg2StepDraw n m b_grp → ℝ :=
    fun x g s ↦ lyapunovNgtMVal fij finf γ (x - γ • tableAvg g)
      (alg2NextTable fij x (x - γ • tableAvg g) g s)
  have hce := condExp_alg2Step hn hm hb1 hbn fij γ x₀ g₀ Φ t
  have hfn : (fun ξ ↦ lyapunovNgtM fij finf γ x₀ g₀ ξ (t + 1)) =
      fun ξ ↦ Φ (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterTable fij γ x₀ g₀ ξ t) (ξ t) := by
    ext ξ; simp only [Φ, lyapunovNgtM_apply, alg2IterX_succ, alg2IterTable_succ,
      alg2IterEst_eq_tableAvg]
  rw [hfn]; filter_upwards [hce] with ξ hξ; rw [hξ, lyapunovNgtM_apply]
  set x := alg2IterX fij γ x₀ g₀ ξ t
  set g := alg2IterTable fij γ x₀ g₀ ξ t
  set xNext := x - γ • tableAvg g
  have hprob := sum_alg2StepPMF_toReal hn hm hb1 hbn
  have hexp_sum : ∑ s : Alg2StepDraw n m b_grp, (alg2StepPMF hn hm hb1 hbn s).toReal • Φ x g s =
      (avgObj fij xNext - finf) + (γ * (n : ℝ) / 4) * (∑ s, (alg2StepPMF hn hm hb1 hbn s).toReal *
          ‖tableAvg (alg2NextTable fij x xNext g s) - gradient (avgObj fij) xNext‖ ^ 2) +
        γ * (∑ s, (alg2StepPMF hn hm hb1 hbn s).toReal * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖alg2NextTable fij x xNext g s i - gradient (groupObj fij i) xNext‖ ^ 2)) := by
    simp only [Φ, lyapunovNgtMVal_apply, smul_eq_mul]
    change ∑ s : Alg2StepDraw n m b_grp,
        (alg2StepPMF hn hm hb1 hbn s).toReal * (avgObj fij xNext - finf +
            (γ * (n : ℝ) / 4) *
              ‖tableAvg (alg2NextTable fij x xNext g s) - gradient (avgObj fij) xNext‖ ^ 2 +
            (γ / (n : ℝ)) * ∑ i : Fin n,
              ‖alg2NextTable fij x xNext g s i - gradient (groupObj fij i) xNext‖ ^ 2) = _
    have hlin : ∀ s : Alg2StepDraw n m b_grp,
        (alg2StepPMF hn hm hb1 hbn s).toReal * (avgObj fij xNext - finf +
            (γ * (n : ℝ) / 4) *
              ‖tableAvg (alg2NextTable fij x xNext g s) - gradient (avgObj fij) xNext‖ ^ 2 +
            (γ / (n : ℝ)) * ∑ i : Fin n,
              ‖alg2NextTable fij x xNext g s i - gradient (groupObj fij i) xNext‖ ^ 2) =
        (alg2StepPMF hn hm hb1 hbn s).toReal * (avgObj fij xNext - finf) +
          (γ * (n : ℝ) / 4) * ((alg2StepPMF hn hm hb1 hbn s).toReal *
            ‖tableAvg (alg2NextTable fij x xNext g s) - gradient (avgObj fij) xNext‖ ^ 2) +
          γ * ((alg2StepPMF hn hm hb1 hbn s).toReal * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖alg2NextTable fij x xNext g s i - gradient (groupObj fij i) xNext‖ ^ 2)) :=
      fun _ ↦ by ring
    simp_rw [hlin]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hprob, one_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp_sum]
  have hdesc := inexact_descent (isAvgSmooth_iff.mp hsmooth) hγ0 x (tableAvg g)
  have hg_err := mul_le_mul_of_nonneg_left
    (step_global_error_le hn2 hm hb1 hbn hδ₁ hδ₂ hdiff x xNext g)
    (by positivity : 0 ≤ γ * (n : ℝ) / 4)
  have ha_err := mul_le_mul_of_nonneg_left
    (step_avg_comp_error_le hn2 hm hb1 hbn hδ₁ hδ₂ hdiff x xNext g) hγ0.le
  have hc_est : γ / 2 + (γ * (n : ℝ) / 4) * (((n : ℝ) - 2) / (n : ℝ)) = γ * (n : ℝ) / 4 := by
    field_simp [hn_ne]; ring
  have hc_tbl : (γ * (n : ℝ) / 4) * (2 / (n : ℝ) ^ 3) +
      γ * (1 - 1 / (2 * (n : ℝ))) * (n : ℝ)⁻¹ = γ / (n : ℝ) := by field_simp [hn_ne]; ring
  let cg1 := 2 * ((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * ((n : ℝ) - 1))
  let ca1 := 2 * ((n : ℝ) - (b_grp : ℝ)) * ((n : ℝ) + 1) / ((n : ℝ) - 1)
  let cg2 := ((n : ℝ) ^ 2 - 2 * (n : ℝ) + (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ) ^ 2)
  let ca2 := ((n : ℝ) - 2 * (b_grp : ℝ) + (b_grp : ℝ) ^ 2) / ((b_grp : ℝ) * (n : ℝ))
  have hc_d1 : (γ * (n : ℝ) / 4) * cg1 + γ * ca1 ≤ (γ / 2) * a1Batch n b_grp := by
    rw [a1Batch_apply]
    have hd : (γ / 2) * (((n : ℝ) - (b_grp : ℝ)) * (5 * (n : ℝ) + 4) / ((n : ℝ) - 1)) -
        ((γ * (n : ℝ) / 4) * cg1 + γ * ca1) =
        γ * (n : ℝ) * ((n : ℝ) - (b_grp : ℝ)) * ((b_grp : ℝ) - 1) /
          (2 * (b_grp : ℝ) * ((n : ℝ) - 1)) := by dsimp [cg1, ca1]; field_simp [hb_ne, hn1_ne]; ring
    have hnum_nn : 0 ≤ γ * (n : ℝ) * ((n : ℝ) - (b_grp : ℝ)) * ((b_grp : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (by positivity : 0 ≤ γ * (n : ℝ)) (by linarith)) (by linarith)
    linarith [div_nonneg hnum_nn (by positivity : 0 ≤ 2 * (b_grp : ℝ) * ((n : ℝ) - 1))]
  have hc_d2 : (γ * (n : ℝ) / 4) * cg2 + γ * ca2 = (γ / 2) * a2Batch n b_grp := by
    rw [a2Batch_apply]; dsimp [cg2, ca2]; field_simp [hb_ne, hn_ne]; ring
  set Eg := ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2
  set Et := ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2
  set Sx := ‖xNext - x‖ ^ 2
  rw [lyapunovNgtMVal_apply]
  have hcomb_rhs : (γ * (n : ℝ) / 4) * ((((n : ℝ) - 2) / (n : ℝ)) * Eg + (2 / (n : ℝ) ^ 3) * Et +
        cg1 * δ₁ ^ 2 * Sx + cg2 * δ₂ ^ 2 * Sx) +
      γ * ((1 - 1 / (2 * (n : ℝ))) * ((n : ℝ)⁻¹ * Et) + ca1 * δ₁ ^ 2 * Sx + ca2 * δ₂ ^ 2 * Sx) =
      ((γ * (n : ℝ) / 4) * (((n : ℝ) - 2) / (n : ℝ))) * Eg +
        ((γ * (n : ℝ) / 4) * (2 / (n : ℝ) ^ 3) + γ * (1 - 1 / (2 * (n : ℝ))) * (n : ℝ)⁻¹) * Et +
        ((γ * (n : ℝ) / 4) * cg1 + γ * ca1) * (δ₁ ^ 2 * Sx) +
        ((γ * (n : ℝ) / 4) * cg2 + γ * ca2) * (δ₂ ^ 2 * Sx) := by ring
  linarith [hcomb_rhs, congrArg (· * Eg) hc_est, congrArg (· * Et) hc_tbl,
    mul_le_mul_of_nonneg_right hc_d1 (mul_nonneg (sq_nonneg δ₁) (sq_nonneg ‖xNext - x‖)),
    congrArg (· * (δ₂ ^ 2 * Sx)) hc_d2,
    mul_le_mul_of_nonneg_right hstep_coef (sq_nonneg ‖xNext - x‖)]

/-- Cleared-denominator nonconvex stationarity bound for SILAGE in the `n > m` regime, valid for
all `L ≥ 0` when `2 ≤ n`, `0 < m`, and `1 ≤ b_grp ≤ n`. -/
theorem silage_ngt_m_convergence_general {d n m b_grp : ℕ} (hn2 : 2 ≤ n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {finf L δ₁ δ₂ γ : ℝ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlow : IsLowerBounded fij finf) (hsmooth : IsAvgSmooth fij L)
    (hδ₁ : IsAcrossGroupSimilar fij δ₁) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (hγ0 : 0 < γ)
    (hγ : γ * (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp)) ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ ω, ‖gradient (avgObj fij) (alg2OutX fij γ x₀ g₀ T ω)‖ ^ 2
        ∂(alg2OutMeasure (by omega) hm hb1 hbn T) ≤
      2 * lyapunovNgtMVal fij finf γ x₀ g₀ / (γ * ((T : ℝ) + 1)) := by
  have hn : 0 < n := by omega
  set P := alg2TrajMeasure hn hm hb1 hbn
  have hint_Ψ : ∀ t, Integrable (fun ξ ↦ lyapunovNgtM fij finf γ x₀ g₀ ξ t) P :=
    fun t ↦ integrable_alg2Iter hn hm hb1 hbn fij γ x₀ g₀ (lyapunovNgtMVal fij finf γ) t
  have hint_G : ∀ t,
      Integrable (fun ξ ↦ ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) P :=
    fun t ↦ integrable_alg2Iter hn hm hb1 hbn fij γ x₀ g₀
      (fun x _ ↦ ‖gradient (avgObj fij) x‖ ^ 2) t
  have htele_step : ∀ t,
      (γ / 2) * (∫ ξ, ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 ∂P) ≤
        (∫ ξ, lyapunovNgtM fij finf γ x₀ g₀ ξ t ∂P) -
          (∫ ξ, lyapunovNgtM fij finf γ x₀ g₀ ξ (t + 1) ∂P) := fun t ↦ by
    have hae := silage_ngt_m_lyapunov_step hn2 hm hb1 hbn finf hsmooth hδ₁ hδ₂ hdiff hγ0 hγ x₀ g₀ t
    have hmono := integral_mono_ae integrable_condExp
      ((hint_Ψ t).sub ((hint_G t).const_mul (γ / 2))) hae
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_condExp ((alg2Filtration fij γ x₀ g₀).le t),
      integral_sub (hint_Ψ t) ((hint_G t).const_mul (γ / 2)), integral_const_mul] at hmono
    linarith
  have hsum_le : (γ / 2) * (∑ t ∈ Finset.range (T + 1),
        ∫ ξ, ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 ∂P) ≤
      (∫ ξ, lyapunovNgtM fij finf γ x₀ g₀ ξ 0 ∂P) -
        (∫ ξ, lyapunovNgtM fij finf γ x₀ g₀ ξ (T + 1) ∂P) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun t _ ↦ htele_step t).trans_eq
      (Finset.sum_range_sub' (fun t ↦ ∫ ξ, lyapunovNgtM fij finf γ x₀ g₀ ξ t ∂P) (T + 1))
  have h0 : ∫ ξ, lyapunovNgtM fij finf γ x₀ g₀ ξ 0 ∂P = lyapunovNgtMVal fij finf γ x₀ g₀ := by
    simp [lyapunovNgtM_apply, integral_const]
  have hnn : 0 ≤ ∫ ξ, lyapunovNgtM fij finf γ x₀ g₀ ξ (T + 1) ∂P :=
    integral_nonneg fun _ ↦ lyapunovNgtMVal_nonneg hlow hγ0.le _ _
  rw [integral_alg2OutMeasure hn hm hb1 hbn fij γ x₀ g₀ T (fun x ↦ ‖gradient (avgObj fij) x‖ ^ 2)]
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hsum_bound : ∑ t ∈ Finset.range (T + 1),
        ∫ ξ, ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 ∂P ≤
      2 * lyapunovNgtMVal fij finf γ x₀ g₀ / γ := by rw [le_div_iff₀ hγ0]; linarith
  exact (mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr hT_pos.le)).trans_eq
    (by field_simp [hγ0.ne', hT_pos.ne'])

/-- Nonconvex convergence guarantee for SILAGE in the `n > m` regime: for any `T ≥ 0` and stepsize
`0 < γ ≤ (L + √(δ₁^2 A_1(b_grp) + δ₂^2 A_2(b_grp)))⁻¹`, the uniformly sampled iterate `x̃^T`
satisfies `E[‖∇f(x̃^T)‖^2] ≤ 2 Ψ^0 / (γ (T + 1))`. -/
theorem silage_ngt_m_convergence {d n m b_grp : ℕ} (hm : 0 < m) (hnm : m < n)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {finf L δ₁ δ₂ γ : ℝ} (hL : 0 < L)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlow : IsLowerBounded fij finf) (hsmooth : IsAvgSmooth fij L)
    (hδ₁ : IsAcrossGroupSimilar fij δ₁) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (hγ0 : 0 < γ)
    (hγ : γ ≤ (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp))⁻¹)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ ω, ‖gradient (avgObj fij) (alg2OutX fij γ x₀ g₀ T ω)‖ ^ 2
        ∂(alg2OutMeasure (hm.trans hnm) hm hb1 hbn T) ≤
      2 * lyapunovNgtMVal fij finf γ x₀ g₀ / (γ * ((T : ℝ) + 1)) := by
  have hpos : 0 < L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp) :=
    add_pos_of_pos_of_nonneg hL (Real.sqrt_nonneg _)
  have hmul : γ * (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hγ hpos.le).trans_eq (inv_mul_cancel₀ hpos.ne')
  exact silage_ngt_m_convergence_general (by omega) hm hb1 hbn hlow hsmooth hδ₁ hδ₂ hdiff
    hγ0 hmul x₀ g₀ T

/-- Nonconvex convergence guarantee transferred to the implementation-efficient shifted recursion
`alg3Run` in the `n > m` regime via exact pathwise iterate equivalence. -/
theorem silage_ngt_m_convergence_alg3 {d n m b_grp : ℕ} (hm : 0 < m) (hnm : m < n)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {finf L δ₁ δ₂ γ : ℝ} (hL : 0 < L)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlow : IsLowerBounded fij finf) (hsmooth : IsAvgSmooth fij L)
    (hδ₁ : IsAcrossGroupSimilar fij δ₁) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (hγ0 : 0 < γ)
    (hγ : γ ≤ (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp))⁻¹)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ ω, ‖gradient (avgObj fij) (alg3Run fij γ x₀ g₀ ω.1 ω.2.1).1‖ ^ 2
        ∂(alg2OutMeasure (hm.trans hnm) hm hb1 hbn T) ≤
      2 * lyapunovNgtMVal fij finf γ x₀ g₀ / (γ * ((T : ℝ) + 1)) := by
  have heq : (fun ω : (ℕ → Alg2StepDraw n m b_grp) × Fin (T + 1) ↦
        ‖gradient (avgObj fij) (alg3Run fij γ x₀ g₀ ω.1 ω.2.1).1‖ ^ 2) =
      fun ω ↦ ‖gradient (avgObj fij) (alg2OutX fij γ x₀ g₀ T ω)‖ ^ 2 := by
    ext ω; rw [alg3_iterX_eq_alg2 (hm.trans hnm) hb1, alg2OutX_apply]
  rw [heq]
  exact silage_ngt_m_convergence hm hnm hb1 hbn hL hlow hsmooth hδ₁ hδ₂ hdiff hγ0 hγ x₀ g₀ T

end Papers.arxiv_2606_15832
