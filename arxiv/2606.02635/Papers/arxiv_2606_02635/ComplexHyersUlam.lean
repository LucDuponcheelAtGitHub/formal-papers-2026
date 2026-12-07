module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Equilibrium stability
   for a continuous time scale with discrete uniform gaps", arXiv:2606.02635,
   https://arxiv.org/abs/2606.02635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2606_02635.TimeScale
public import Papers.arxiv_2606_02635.NablaCalculus
public import Papers.arxiv_2606_02635.NablaExp
public import Papers.arxiv_2606_02635.Defs
public import Papers.arxiv_2606_02635.NablaIntegral

/-!
# Complex Nabla Hyers–Ulam Stability on `ℙ_{α, β}`

This module formalizes the closed-form majorant integrals and Theorem 4.3 of Anderson
(`arXiv:2606.02635`, Section 4), establishing Hyers–Ulam stability (with explicit HUS constant
upper bounds for `ρ > 1` and `0 < ρ < 1`, and instability at `ρ = 1`) for the complex nabla
dynamic equation `x^∇(t) = λ x(t)`, where `ρ = |1 - β λ|⁻¹ exp(α Re(λ))`.

## Main declarations

- `realNablaHUSConst`: explicit real Hyers–Ulam constant `K̂_ℝ` when `1 - β λ < 0`.
- `Papers.arxiv_2606_02635.complexNablaHUSIntegrand`,
  `Papers.arxiv_2606_02635.complexNablaHUSConstGtOne`,
  `Papers.arxiv_2606_02635.complexNablaHUSConstLtOne`: complex Hyers–Ulam constants `K`
  (Eqs. (4.3) and (4.4)) for `ρ > 1` and `0 < ρ < 1`.
- `Papers.arxiv_2606_02635.nablaIntegral_inv_norm_nablaExp_eq`: closed-form majorant integral
  `∫_0^t |ê_λ(ρ(s), 0)|⁻¹ ∇s`.
- `Papers.arxiv_2606_02635.theorem_4_3_eq_one`, `Papers.arxiv_2606_02635.theorem_4_3_gt_one`,
  `Papers.arxiv_2606_02635.theorem_4_3_lt_one`: Theorem 4.3 across all
  three regimes for `ρ`.

## Source correspondence

Corresponds to `Equilibrium-DashGap.tex`, Section 4 (Eq. (4.2) and Theorem 4.3).

## Formalization Notes

See `README.md#formalization-notes` (Theorem 4.3 uses `ρ` in place of the source's `R` in
Eqs. (4.3)–(4.4), adds the `Re(λ) = 0` boundary formula `K = (α + ρ β) / (1 - ρ)` when
`0 < ρ < 1`, and proves the upper bound `HasNablaHUSConstant` across both `Re(λ) ≠ 0` and
`Re(λ) = 0`).
-/

public section

open Filter Topology
open scoped Topology

namespace Papers.arxiv_2606_02635

/-! ### 2. Closed-Form Majorant Integrals and HUS Constants -/

/-- Explicit real HUS constant `K̂_ℝ` when `1 - β λ < 0`. -/
noncomputable def realNablaHUSConst (α β lam : ℝ) : ℝ :=
  (β * lam - 1 + Real.exp (α * lam) * (1 - 2 * β * lam)) /
    (lam * (β * lam - 1 - Real.exp (α * lam)))

theorem realNablaHUSConst_def (α β lam : ℝ) :
    realNablaHUSConst α β lam =
      (β * lam - 1 + Real.exp (α * lam) * (1 - 2 * β * lam)) /
        (lam * (β * lam - 1 - Real.exp (α * lam))) := by rfl

/-- Intra-period majorant profile as a function of `j ∈ [0, α]`. -/
noncomputable def complexNablaHUSIntegrand (α β ρ r j : ℝ) : ℝ :=
  (ρ - 1 + Real.exp (j * r) + ρ * Real.exp ((j - α) * r) * (β * r - 1)) / ((ρ - 1) * r)

theorem complexNablaHUSIntegrand_def (α β ρ r j : ℝ) :
    complexNablaHUSIntegrand α β ρ r j =
      (ρ - 1 + Real.exp (j * r) + ρ * Real.exp ((j - α) * r) * (β * r - 1)) / ((ρ - 1) * r) := by
  rfl

/-- Complex HUS constant `K_{ρ > 1}` for `1 < ρ = ‖nablaBase α β lam‖`. -/
noncomputable def complexNablaHUSConstGtOne (α β ρ : ℝ) (lam : ℂ) : ℝ :=
  if lam.re = 0 then ρ * (β + α) / (ρ - 1)
  else max (complexNablaHUSIntegrand α β ρ lam.re 0) (complexNablaHUSIntegrand α β ρ lam.re α)

theorem complexNablaHUSConstGtOne_def (α β ρ : ℝ) (lam : ℂ) :
    complexNablaHUSConstGtOne α β ρ lam =
      if lam.re = 0 then ρ * (β + α) / (ρ - 1)
      else max (complexNablaHUSIntegrand α β ρ lam.re 0)
        (complexNablaHUSIntegrand α β ρ lam.re α) := by rfl

/-- Complex HUS constant `K_{0 < ρ < 1}` for
`0 < ρ = ‖nablaBase α β lam‖ < 1`. -/
noncomputable def complexNablaHUSConstLtOne (α β ρ : ℝ) (lam : ℂ) : ℝ :=
  if lam.re = 0 then (α + ρ * β) / (1 - ρ)
  else max
    ((ρ - 1 + Real.exp (0 * lam.re) + ρ * Real.exp ((0 - α) * lam.re) * (β * lam.re - 1)) /
      ((1 - ρ) * lam.re))
    ((ρ - 1 + Real.exp (α * lam.re) + ρ * Real.exp ((α - α) * lam.re) * (β * lam.re - 1)) /
      ((1 - ρ) * lam.re))

theorem complexNablaHUSConstLtOne_def (α β ρ : ℝ) (lam : ℂ) :
    complexNablaHUSConstLtOne α β ρ lam =
      if lam.re = 0 then (α + ρ * β) / (1 - ρ)
      else max
        ((ρ - 1 + Real.exp (0 * lam.re) + ρ * Real.exp ((0 - α) * lam.re) * (β * lam.re - 1)) /
          ((1 - ρ) * lam.re))
        ((ρ - 1 + Real.exp (α * lam.re) + ρ * Real.exp ((α - α) * lam.re) * (β * lam.re - 1)) /
          ((1 - ρ) * lam.re)) := by rfl

private lemma complexNablaHUSIntegrand_monotone_or_antitone {α β ρ r : ℝ}
    (hρ : ρ ≠ 1) (hr : r ≠ 0) :
    Monotone (complexNablaHUSIntegrand α β ρ r) ∨ Antitone (complexNablaHUSIntegrand α β ρ r) := by
  set c := (1 + ρ * Real.exp (-α * r) * (β * r - 1)) / ((ρ - 1) * r)
  have haff : ∀ j, complexNablaHUSIntegrand α β ρ r j = 1 / r + c * Real.exp (j * r) := by
    intro j; rw [complexNablaHUSIntegrand]
    rw [show Real.exp ((j - α) * r) = Real.exp (j * r) * Real.exp (-α * r) by
      rw [← Real.exp_add]; congr 1; ring]
    dsimp [c]; field_simp [sub_ne_zero.mpr hρ, hr]; ring
  have hexp : Monotone (fun j : ℝ ↦ Real.exp (j * r)) ∨
      Antitone (fun j : ℝ ↦ Real.exp (j * r)) := by
    rcases le_total 0 r with hr0 | hr0
    · exact Or.inl fun a b hab ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hr0)
    · exact Or.inr fun a b hab ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hab hr0)
  rcases le_total 0 c with hc | hc <;> rcases hexp with h1 | h2
  · exact Or.inl fun a b hab ↦ by rw [haff a, haff b]; have := h1 hab; nlinarith
  · exact Or.inr fun a b hab ↦ by rw [haff a, haff b]; have := h2 hab; nlinarith
  · exact Or.inr fun a b hab ↦ by rw [haff a, haff b]; have := h1 hab; nlinarith
  · exact Or.inl fun a b hab ↦ by rw [haff a, haff b]; have := h2 hab; nlinarith

private lemma complexNablaHUSIntegrand_le_max {α β ρ r j : ℝ}
    (hρ : ρ ≠ 1) (hr : r ≠ 0) (hj : j ∈ Set.Icc 0 α) :
    complexNablaHUSIntegrand α β ρ r j ≤
      max (complexNablaHUSIntegrand α β ρ r 0) (complexNablaHUSIntegrand α β ρ r α) := by
  rcases complexNablaHUSIntegrand_monotone_or_antitone (α := α) (β := β) hρ hr with hmono | hanti
  · exact (hmono hj.2).trans (le_max_right _ _)
  · exact (hanti hj.1).trans (le_max_left _ _)

lemma neg_complexNablaHUSIntegrand_eq {α β ρ r : ℝ} (hρ : ρ ≠ 1) (hr : r ≠ 0) (u : ℝ) :
    (ρ - 1 + Real.exp (u * r) + ρ * Real.exp ((u - α) * r) * (β * r - 1)) / ((1 - ρ) * r) =
      -complexNablaHUSIntegrand α β ρ r u := by
  rw [complexNablaHUSIntegrand, div_eq_iff (mul_ne_zero (sub_ne_zero.mpr hρ.symm) hr)]
  field_simp [sub_ne_zero.mpr hρ, hr]; ring

/-- The `ρ > 1` complex HUS constant equals the supremum of `complexNablaHUSIntegrand` over
`[0, α]` whenever `lam.re ≠ 0`. -/
theorem complexNablaHUSConstGtOne_eq_sSup {α β ρ : ℝ} {lam : ℂ}
    (hα : 0 ≤ α) (hρ : ρ ≠ 1) (hre : lam.re ≠ 0) :
    complexNablaHUSConstGtOne α β ρ lam =
      sSup ((complexNablaHUSIntegrand α β ρ lam.re) '' Set.Icc 0 α) := by
  rw [complexNablaHUSConstGtOne, ite_eq_right hre]; symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨0, Set.left_mem_Icc.mpr hα, rfl⟩⟩
    (by rintro _ ⟨j, hj, rfl⟩; exact complexNablaHUSIntegrand_le_max hρ hre hj) fun w hw ↦ ?_
  rcases lt_max_iff.mp hw with hw0 | hwα
  · exact ⟨_, ⟨0, Set.left_mem_Icc.mpr hα, rfl⟩, hw0⟩
  · exact ⟨_, ⟨α, Set.right_mem_Icc.mpr hα, rfl⟩, hwα⟩

/-- The `0 < ρ < 1` complex HUS constant equals the supremum of its intra-period profile over
`[0, α]` whenever `lam.re ≠ 0`. -/
theorem complexNablaHUSConstLtOne_eq_sSup {α β ρ : ℝ} {lam : ℂ}
    (hα : 0 ≤ α) (hρ : ρ ≠ 1) (hre : lam.re ≠ 0) :
    complexNablaHUSConstLtOne α β ρ lam =
      sSup ((fun j ↦ (ρ - 1 + Real.exp (j * lam.re) +
          ρ * Real.exp ((j - α) * lam.re) * (β * lam.re - 1)) / ((1 - ρ) * lam.re)) ''
        Set.Icc 0 α) := by
  rw [complexNablaHUSConstLtOne, ite_eq_right hre]; simp_rw [neg_complexNablaHUSIntegrand_eq hρ hre]
  symm; refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, ⟨0, Set.left_mem_Icc.mpr hα, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨j, hj, rfl⟩
    rcases complexNablaHUSIntegrand_monotone_or_antitone (α := α) (β := β) hρ hre with hmono | hanti
    · exact (neg_le_neg (hmono hj.1)).trans (le_max_left _ _)
    · exact (neg_le_neg (hanti hj.2)).trans (le_max_right _ _)
  · intro w hw; rcases lt_max_iff.mp hw with hw0 | hwα
    · exact ⟨_, ⟨0, Set.left_mem_Icc.mpr hα, rfl⟩, hw0⟩
    · exact ⟨_, ⟨α, Set.right_mem_Icc.mpr hα, rfl⟩, hwα⟩

private lemma pos_of_one_sub_exp_div_mul {α β ρ s r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ) (hs : 0 < s) (hr : r ≠ 0) :
    0 < Real.exp (-α * r) * β * ρ / s + ρ * (1 - Real.exp (-α * r)) / (s * r) := by
  have h1 : 0 < Real.exp (-α * r) * β * ρ / s := by positivity
  have h2 : 0 < ρ * (1 - Real.exp (-α * r)) / (s * r) := by
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
    · exact div_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg hρ (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith))))
        (mul_neg_of_pos_of_neg hs hr_neg)
    · exact div_pos (mul_pos hρ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))))
        (mul_pos hs hr_pos)
  linarith

/-- Positivity of `complexNablaHUSConstGtOne` whenever `0 < α`, `0 < β`, and `1 < ρ`. -/
theorem complexNablaHUSConstGtOne_pos {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 1 < ρ)
    (lam : ℂ) : 0 < complexNablaHUSConstGtOne α β ρ lam := by
  rw [complexNablaHUSConstGtOne]; split_ifs with hre
  · have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hsub : 0 < ρ - 1 := sub_pos.mpr hρ; positivity
  · have h0_eq : complexNablaHUSIntegrand α β ρ lam.re 0 =
        Real.exp (-α * lam.re) * β * ρ / (ρ - 1) +
          ρ * (1 - Real.exp (-α * lam.re)) / ((ρ - 1) * lam.re) := by
      rw [complexNablaHUSIntegrand]; simp only [zero_mul, Real.exp_zero, zero_sub]
      field_simp [(sub_pos.mpr hρ).ne', hre]; ring
    exact (h0_eq ▸ pos_of_one_sub_exp_div_mul hα hβ (zero_lt_one.trans hρ)
      (sub_pos.mpr hρ) hre).trans_le
      (le_max_left _ _)

/-- Positivity of `complexNablaHUSConstLtOne` whenever `0 < α`, `0 < β`, and `0 < ρ < 1`. -/
theorem complexNablaHUSConstLtOne_pos {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (lam : ℂ) : 0 < complexNablaHUSConstLtOne α β ρ lam := by
  rw [complexNablaHUSConstLtOne]; split_ifs with hre
  · have hsub : 0 < 1 - ρ := sub_pos.mpr hρ1; positivity
  · have h0_eq : (ρ - 1 + Real.exp (0 * lam.re) +
          ρ * Real.exp ((0 - α) * lam.re) * (β * lam.re - 1)) / ((1 - ρ) * lam.re) =
        Real.exp (-α * lam.re) * β * ρ / (1 - ρ) +
          ρ * (1 - Real.exp (-α * lam.re)) / ((1 - ρ) * lam.re) := by
      simp only [zero_mul, Real.exp_zero, zero_sub]; field_simp [(sub_pos.mpr hρ1).ne', hre]; ring
    exact (h0_eq ▸ pos_of_one_sub_exp_div_mul hα hβ hρ0 (sub_pos.mpr hρ1) hre).trans_le
      (le_max_left _ _)

lemma geom_sum_inv_pow {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, (ρ ^ m)⁻¹ = ρ * (ρ ^ k - 1) / (ρ ^ k * (ρ - 1)) := by
  rw [Finset.sum_congr rfl fun m _ ↦ (inv_pow ρ m).symm,
    geom_sum_eq (inv_ne_one.mpr hρ1) k, inv_pow]
  field_simp [hρ0, pow_ne_zero k hρ0, sub_ne_zero.mpr hρ1, sub_ne_zero.mpr (inv_ne_one.mpr hρ1)]
  ring

lemma integral_exp_neg_mul (r b : ℝ) :
    ∫ u in (0 : ℝ)..b, Real.exp (-u * r) = if r = 0 then b else (1 - Real.exp (-b * r)) / r := by
  split_ifs with hr
  · subst hr; simp
  · have hderiv : ∀ x ∈ Set.uIcc 0 b,
        HasDerivAt (fun u : ℝ ↦ -Real.exp (-u * r) / r) (Real.exp (-x * r)) x := fun x _ ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ -u * r) (-r) x := by
        simpa using ((hasDerivAt_id' x).neg.mul_const r)
      convert (hd.exp.neg.div_const r) using 1; field_simp [hr]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u * r)).intervalIntegrable 0 b)]
    simp only [neg_zero, zero_mul, Real.exp_zero]; ring

private lemma norm_nablaExp_add_offset {α β j : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ) (k : ℕ)
    (hj : j ∈ Set.Icc 0 α) :
    ‖nablaExp α β lam ((k : ℝ) * (α + β) + j)‖ =
      ‖nablaBase α β lam‖ ^ k * Real.exp (j * lam.re) := by
  rw [nablaExp_add_offset hα hβ lam k hj, norm_mul, norm_pow, Complex.norm_exp]
  congr 2; simp [Complex.mul_re]; ring

private lemma inv_norm_nablaExp_backwardJump_of_mem_dashIoc {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (lam : ℂ) (m : ℕ) (hs : s ∈ dashIoc α β m) :
    ‖nablaExp α β lam (backwardJump α β s)‖⁻¹ =
      (‖nablaBase α β lam‖ ^ m)⁻¹ * Real.exp (-(s - (m : ℝ) * (α + β)) * lam.re) := by
  have hsj : s - (m : ℝ) * (α + β) ∈ Set.Ioc 0 α := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs_eq : s = (m : ℝ) * (α + β) + (s - (m : ℝ) * (α + β)) := by ring
  conv_lhs => rw [hs_eq]
  rw [backwardJump_of_pos_offset hα hβ m hsj,
    norm_nablaExp_add_offset hα hβ lam m (Set.Ioc_subset_Icc_self hsj), mul_inv, ← Real.exp_neg]
  congr 2; ring

private lemma inv_norm_nablaExp_backwardJump_left_endpoint {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (lam : ℂ) (m : ℕ) :
    ‖nablaExp α β lam (backwardJump α β (((m + 1 : ℕ) : ℝ) * (α + β)))‖⁻¹ =
      (‖nablaBase α β lam‖ ^ m)⁻¹ * Real.exp (-α * lam.re) := by
  rw [backwardJump_of_left_endpoint_pred hα hβ (Nat.succ_pos m), Nat.succ_sub_one,
    norm_nablaExp_add_offset hα hβ lam m ⟨hα.le, le_rfl⟩, mul_inv, ← Real.exp_neg]
  congr 2; ring

private lemma integral_inv_norm_nablaExp_dash {α β b : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (lam : ℂ) (m : ℕ) (hb : b ∈ Set.Icc 0 α) :
    (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + b),
      ‖nablaExp α β lam (backwardJump α β s)‖⁻¹) =
      (‖nablaBase α β lam‖ ^ m)⁻¹ *
        (if lam.re = 0 then b else (1 - Real.exp (-b * lam.re)) / lam.re) := by
  have hcongr : Set.EqOn (fun s ↦ ‖nablaExp α β lam (backwardJump α β s)‖⁻¹)
      (fun s ↦ (‖nablaBase α β lam‖ ^ m)⁻¹ * Real.exp (-(s - (m : ℝ) * (α + β)) * lam.re))
      (Set.uIoc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + b)) := by
    rw [Set.uIoc_of_le (by linarith [hb.1])]; intro s hs
    exact inv_norm_nablaExp_backwardJump_of_mem_dashIoc hα hβ lam m
      ⟨hs.1, by linarith [hs.2, hb.2]⟩
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun _ hs ↦ hcongr hs),
    intervalIntegral.integral_const_mul]
  have hshift : (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + b),
        Real.exp (-(s - (m : ℝ) * (α + β)) * lam.re)) =
      ∫ u in (0 : ℝ)..b, Real.exp (-u * lam.re) := by
    simpa using intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ Real.exp (-u * lam.re)) ((m : ℝ) * (α + β))
      (a := (m : ℝ) * (α + β)) (b := (m : ℝ) * (α + β) + b)
  rw [hshift, integral_exp_neg_mul]

/-- Closed-form majorant integral (Eqs. (4.6) and (4.7)) for
`‖nablaBase α β lam‖ = ρ ≠ 1` at `t = k (α + β) + j` (`j ∈ [0, α]`). -/
theorem nablaIntegral_inv_norm_nablaExp_eq {α β j : ℝ} {lam : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ))
    (hρ1 : ‖nablaBase α β lam‖ ≠ 1) (k : ℕ) (hj : j ∈ Set.Icc 0 α) :
    nablaIntegral α β
        (fun s ↦ ((‖nablaExp α β lam (backwardJump α β s)‖⁻¹ : ℝ) : ℂ))
        ((k : ℝ) * (α + β) + j) =
      if lam.re = 0 then
        ((‖nablaBase α β lam‖ * (‖nablaBase α β lam‖ ^ k - 1) * (α + β) /
            (‖nablaBase α β lam‖ ^ k * (‖nablaBase α β lam‖ - 1)) +
          j / ‖nablaBase α β lam‖ ^ k : ℝ) : ℂ)
      else
        ((‖nablaBase α β lam‖ * (‖nablaBase α β lam‖ ^ k - 1) *
              (1 - Real.exp (-α * lam.re)) /
              (‖nablaBase α β lam‖ ^ k * (‖nablaBase α β lam‖ - 1) * lam.re) +
            Real.exp (-α * lam.re) * β * ‖nablaBase α β lam‖ * (‖nablaBase α β lam‖ ^ k - 1) /
              (‖nablaBase α β lam‖ ^ k * (‖nablaBase α β lam‖ - 1)) +
            (1 - Real.exp (-j * lam.re)) / (‖nablaBase α β lam‖ ^ k * lam.re) : ℝ) : ℂ) := by
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ, ρ = ‖nablaBase α β lam‖ := ⟨_, rfl⟩
  have hρ0 : ρ ≠ 0 := hρ_def ▸ norm_ne_zero_iff.mpr (nablaBase_ne_zero hβ hlam)
  have hρ1' : ρ ≠ 1 := hρ_def ▸ hρ1
  rw [nablaIntegral_ofReal, stepIndex_add_offset hα hβ k hj]
  have hsum1 : (∑ m ∈ Finset.range k, ∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α),
        ‖nablaExp α β lam (backwardJump α β s)‖⁻¹) =
      (ρ * (ρ ^ k - 1) / (ρ ^ k * (ρ - 1))) *
        (if lam.re = 0 then α else (1 - Real.exp (-α * lam.re)) / lam.re) := by
    simp_rw [integral_inv_norm_nablaExp_dash hα hβ lam _ ⟨hα.le, le_rfl⟩, ← hρ_def]
    rw [← Finset.sum_mul, geom_sum_inv_pow hρ0 hρ1' k]
  have hsum2 : (∑ m ∈ Finset.range k,
        β * ‖nablaExp α β lam (backwardJump α β (((m + 1 : ℕ) : ℝ) * (α + β)))‖⁻¹) =
      (ρ * (ρ ^ k - 1) / (ρ ^ k * (ρ - 1))) * (β * Real.exp (-α * lam.re)) := by
    have hcongr : ∀ m ∈ Finset.range k,
        β * ‖nablaExp α β lam (backwardJump α β (((m + 1 : ℕ) : ℝ) * (α + β)))‖⁻¹ =
          (ρ ^ m)⁻¹ * (β * Real.exp (-α * lam.re)) := fun m _ ↦ by
      rw [inv_norm_nablaExp_backwardJump_left_endpoint hα hβ lam m, ← hρ_def]; ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, geom_sum_inv_pow hρ0 hρ1' k]
  rw [hsum1, hsum2, integral_inv_norm_nablaExp_dash hα hβ lam k hj, ← hρ_def]
  split_ifs with hre
  · congr 1; simp only [hre, mul_zero, Real.exp_zero, mul_one]
    field_simp [pow_ne_zero k hρ0, sub_ne_zero.mpr hρ1']
  · congr 1; field_simp [pow_ne_zero k hρ0, sub_ne_zero.mpr hρ1', hre]

/-! ### 3. Complex Eigenvalues and Theorem 4.3 -/

private noncomputable def unitBump (α j : ℝ) : ℝ := 3 * (j / α) ^ 2 - 2 * (j / α) ^ 3

private noncomputable def unitBumpDeriv (α j : ℝ) : ℝ := (6 / α) * (j / α) * (1 - j / α)

private lemma hasDerivAt_unitBump {α : ℝ} (hα : 0 < α) (j : ℝ) :
    HasDerivAt (unitBump α) (unitBumpDeriv α j) j := by
  have hd : HasDerivAt (fun x : ℝ ↦ x / α) (1 / α) j := by
    simpa using (hasDerivAt_id' j).div_const α
  convert ((hd.mul hd).const_mul 3).sub (((hd.mul hd).mul hd).const_mul 2) using 1
  · ext x; simp [unitBump]; ring
  · dsimp [unitBumpDeriv]; field_simp [hα.ne']; ring

private lemma abs_unitBumpDeriv_le {α j : ℝ} (hα : 0 < α) (hj : j ∈ Set.Icc 0 α) :
    |unitBumpDeriv α j| ≤ 6 / α := by
  have hq0 : 0 ≤ j / α := div_nonneg hj.1 hα.le
  have hq1 : j / α ≤ 1 := (div_le_one hα).mpr hj.2
  have hprod_le : (j / α) * (1 - j / α) ≤ 1 := by nlinarith
  dsimp [unitBumpDeriv]; rw [abs_of_nonneg (by positivity)]
  calc
    (6 / α) * (j / α) * (1 - j / α) = (6 / α) * ((j / α) * (1 - j / α)) := by ring
    _ ≤ (6 / α) * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 6 / α := mul_one _

/-- Theorem 4.3 (i): when `‖nablaBase α β lam‖ = 1` (`lam ≠ 1 / β`),
the nabla equation `x^∇(t) = λ x(t)` is not Hyers–Ulam stable on `timeScale α β`. -/
theorem theorem_4_3_eq_one {α β : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : lam ≠ 1 / (β : ℂ)) (hρ : ‖nablaBase α β lam‖ = 1) :
    ¬ IsNablaHyersUlamStable α β lam := by
  rw [isNablaHyersUlamStable_iff]; rintro ⟨K, hK⟩
  obtain ⟨_, hK⟩ := (hasNablaHUSConstant_iff α β lam K).mp hK
  let θ : ℝ → ℂ := fun t ↦ (stepIndex α β t : ℂ) + (unitBump α (stepOffset α β t) : ℂ)
  let B : ℝ := (6 / α) * Real.exp (|lam.re| * α)
  have hB_pos : 0 < B := by positivity
  let c : ℝ := 1 / B
  have hc_pos : 0 < c := div_pos zero_lt_one hB_pos
  let φ : ℝ → ℂ := fun t ↦ (c : ℂ) * (θ t * nablaExp α β lam t)
  have hθ_dash : ∀ (k : ℕ) {j : ℝ}, j ∈ Set.Icc 0 α →
      θ ((k : ℝ) * (α + β) + j) = (k : ℂ) + (unitBump α j : ℂ) := fun k j hj ↦ by
    dsimp [θ]; rw [stepIndex_add_offset hα hβ k hj, stepOffset_add_offset hα hβ k hj]
  have hθ_deriv : ∀ t ∈ timeScale α β,
      HasNablaDerivAt α β θ (unitBumpDeriv α (stepOffset α β t) : ℂ) t := by
    refine hasNablaDerivAt_of_piecewise hα hβ (fun k ↦ ⟨fun s ↦
      (k : ℂ) + (unitBump α (s - (k : ℝ) * (α + β)) : ℂ), fun s hs ↦ ?_, fun s hs ↦ ?_⟩) ?_
    · have hsj : s - (k : ℝ) * (α + β) ∈ Set.Icc 0 α := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs_eq : s = (k : ℝ) * (α + β) + (s - (k : ℝ) * (α + β)) := by ring
      conv_lhs => rw [hs_eq]; exact hθ_dash k hsj
    · have hsj : s - (k : ℝ) * (α + β) ∈ Set.Icc 0 α := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs_eq : s = (k : ℝ) * (α + β) + (s - (k : ℝ) * (α + β)) := by ring
      have hso : stepOffset α β s = s - (k : ℝ) * (α + β) := by
        conv_lhs => rw [hs_eq]; exact stepOffset_add_offset hα hβ k hsj
      rw [hso]
      simpa using (((hasDerivAt_unitBump hα (s - (k : ℝ) * (α + β))).comp s
        ((hasDerivAt_id' s).sub_const _)).ofReal_comp).const_add (k : ℂ)
    · intro k hkpos
      rw [stepOffset_mul_period hα hβ k, show (k : ℝ) * (α + β) = (k : ℝ) * (α + β) + 0 by ring,
        hθ_dash k (Set.left_mem_Icc.mpr hα.le), hθ_dash (k - 1) ⟨hα.le, le_rfl⟩,
        Nat.cast_sub hkpos]
      simp [unitBump, unitBumpDeriv, div_self hα.ne']; ring
  obtain ⟨hφ_diff, hφ_nd0⟩ := isNablaDifferentiableOn_of_hasNablaDerivAt hα hβ fun t ht ↦
    ((hθ_deriv t ht).mul ht
      ((isNablaSolution_iff α β lam _).mp (isNablaSolution_nablaExp hα hβ hlam) t ht)).const_mul
      (c : ℂ)
  have hφ_nd : ∀ t ∈ timeScale α β, nablaDeriv α β φ t =
      lam * φ t + (c : ℂ) * ((unitBumpDeriv α (stepOffset α β t) : ℂ) *
        nablaExp α β lam (backwardJump α β t)) := fun t ht ↦ by
    rw [hφ_nd0 t ht]; dsimp [φ]; ring
  have hφ_has : ∀ t ∈ timeScale α β, HasNablaDerivAt α β φ (nablaDeriv α β φ t) t :=
    (isNablaDifferentiableOn_iff α β φ).mp hφ_diff
  have hφ_deriv_cont : ContinuousOn (nablaDeriv α β φ) (timeScale α β) := by
    have hrem_cont : ContinuousOn
        (fun t ↦ (unitBumpDeriv α (stepOffset α β t) : ℂ) *
          nablaExp α β lam (backwardJump α β t)) (timeScale α β) := by
      refine continuousOn_timeScale_of_piecewise hα hβ fun k ↦ ⟨fun s ↦
        (unitBumpDeriv α (s - (k : ℝ) * (α + β)) : ℂ) *
          (nablaBase α β lam ^ k * Complex.exp (lam * ((s - (k : ℝ) * (α + β) : ℝ) : ℂ))),
        by dsimp [unitBumpDeriv]; fun_prop, fun s hs ↦ ?_⟩
      dsimp only
      have hsj : s - (k : ℝ) * (α + β) ∈ Set.Icc 0 α := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs_eq : s = (k : ℝ) * (α + β) + (s - (k : ℝ) * (α + β)) := by ring
      have hso : stepOffset α β s = s - (k : ℝ) * (α + β) := by
        conv_lhs => rw [hs_eq]; exact stepOffset_add_offset hα hβ k hsj
      rw [hso]
      rcases eq_or_lt_of_le hsj.1 with heq0 | _
      · rw [← heq0]; simp [unitBumpDeriv]
      · congr 1
        exact nablaExp_backwardJump_of_mem_dashIoc hα hβ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcont_rhs : ContinuousOn
        (fun t ↦ lam * φ t + (c : ℂ) * ((unitBumpDeriv α (stepOffset α β t) : ℂ) *
          nablaExp α β lam (backwardJump α β t))) (timeScale α β) :=
      (continuousOn_const.mul (fun t ht ↦ HasNablaDerivAt.continuousWithinAt ht (hφ_has t ht))).add
        (continuousOn_const.mul hrem_cont)
    exact hcont_rhs.congr hφ_nd
  have hnorm_exp_le : ∀ q ∈ timeScale α β, ‖nablaExp α β lam q‖ ≤ Real.exp (|lam.re| * α) := by
    intro q hq; have hqj := stepOffset_mem_Icc hα hβ hq
    conv_lhs => rw [← stepIndex_mul_add_stepOffset α β q]
    rw [norm_nablaExp_add_offset hα hβ lam _ hqj, hρ, one_pow, one_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self lam.re, abs_nonneg lam.re, hqj.1, hqj.2])
  have hres_bound : ∀ t ∈ timeScale α β, ‖nablaDeriv α β φ t - lam * φ t‖ ≤ 1 := by
    intro t ht
    rw [hφ_nd t ht, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, Complex.norm_real, Real.norm_eq_abs]
    have hb1 := abs_unitBumpDeriv_le hα (stepOffset_mem_Icc hα hβ ht)
    have hb2 := hnorm_exp_le _ (backwardJump_mem_timeScale hα hβ ht)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity))
      hc_pos.le).trans_eq (div_mul_cancel₀ 1 hB_pos.ne')
  obtain ⟨x, hx_sol, hx_est⟩ :=
    hK 1 zero_lt_one φ hφ_diff (ContinuousOn.isLdContinuous hφ_deriv_cont) hres_bound
  have hx_eq := (isNablaSolution_iff_eq_mul_nablaExp hα hβ hlam x).mp hx_sol
  have hgrow : ∀ k : ℕ, c * (k : ℝ) ≤ ‖x 0‖ + K := by
    intro k; have htk := mul_period_mem_timeScale (β := β) hα.le k
    have h1 := hx_est _ htk; rw [mul_one, hx_eq _ htk] at h1
    have hφk : ‖φ ((k : ℝ) * (α + β))‖ = c * (k : ℝ) := by
      dsimp [φ, θ]
      rw [stepIndex_mul_period hα hβ k, stepOffset_mul_period hα hβ k, nablaExp_step hα hβ lam k]
      simp [unitBump, norm_pow, hρ, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hxk : ‖x 0 * nablaExp α β lam ((k : ℝ) * (α + β))‖ = ‖x 0‖ := by
      rw [nablaExp_step hα hβ lam k, norm_mul, norm_pow, hρ, one_pow, mul_one]
    have htri : ‖φ ((k : ℝ) * (α + β))‖ ≤
        ‖φ ((k : ℝ) * (α + β)) - x 0 * nablaExp α β lam ((k : ℝ) * (α + β))‖ +
          ‖x 0 * nablaExp α β lam ((k : ℝ) * (α + β))‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (φ ((k : ℝ) * (α + β)) - x 0 * nablaExp α β lam ((k : ℝ) * (α + β)))
        (x 0 * nablaExp α β lam ((k : ℝ) * (α + β)))
    linarith
  obtain ⟨k, hk⟩ :=
    ((Filter.Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (‖x 0‖ + K)).exists
  linarith [hgrow k]

private lemma piecewise_majorant_inv_norm_nablaExp {α β ε : ℝ} {lam : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    ∃ M₀ : ℝ → ℝ, ContinuousOn M₀ (dashIcc α β m) ∧
      Set.EqOn (fun s ↦ ε * ‖nablaExp α β lam (backwardJump α β s)‖⁻¹) M₀ (dashIoc α β m) := by
  refine ⟨fun s ↦ ε * ((‖nablaBase α β lam‖ ^ m)⁻¹ *
      Real.exp (-(s - (m : ℝ) * (α + β)) * lam.re)), by fun_prop, fun s hs ↦ ?_⟩
  dsimp only
  rw [nablaExp_backwardJump_of_mem_dashIoc hα hβ hs, norm_mul, norm_pow, Complex.norm_exp,
    mul_inv, ← Real.exp_neg]
  congr 1; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring_nf

private noncomputable def majorantPartialSum (α β ρ r j : ℝ) (k : ℕ) : ℝ :=
  if r = 0 then ρ * (ρ ^ k - 1) * (α + β) / (ρ ^ k * (ρ - 1)) + j / ρ ^ k
  else ρ * (ρ ^ k - 1) * (1 - Real.exp (-α * r)) / (ρ ^ k * (ρ - 1) * r) +
    Real.exp (-α * r) * β * ρ * (ρ ^ k - 1) / (ρ ^ k * (ρ - 1)) +
    (1 - Real.exp (-j * r)) / (ρ ^ k * r)

private lemma majorant_nablaIntegral_eq {α β ε t : ℝ} {lam : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ))
    (hρ1 : ‖nablaBase α β lam‖ ≠ 1) (ht : t ∈ timeScale α β) :
    let M : ℝ → ℝ := fun s ↦ ε * ‖nablaExp α β lam (backwardJump α β s)‖⁻¹
    ∑ m ∈ Finset.range (stepIndex α β t),
        (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), M s) +
      ∑ m ∈ Finset.range (stepIndex α β t),
        β * M (((m + 1 : ℕ) : ℝ) * (α + β)) +
      ∫ s in ((stepIndex α β t : ℝ) * (α + β))..t, M s =
      ε * majorantPartialSum α β ‖nablaBase α β lam‖ lam.re
        (stepOffset α β t) (stepIndex α β t) := by
  dsimp only [majorantPartialSum]
  have hj := stepOffset_mem_Icc hα hβ ht
  have h1 := nablaIntegral_inv_norm_nablaExp_eq hα hβ hlam hρ1 (stepIndex α β t) hj
  rw [nablaIntegral_ofReal, stepIndex_add_offset hα hβ (stepIndex α β t) hj] at h1
  apply_fun Complex.re at h1
  simp only [Complex.ofReal_re, apply_ite Complex.re] at h1
  rw [stepIndex_mul_add_stepOffset α β t] at h1
  rw [← h1]; simp only [intervalIntegral.integral_const_mul, ← Finset.mul_sum]; ring

private lemma mul_exp_sub_majorant_eq {α β ρ r j : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hr : r ≠ 0)
    (k : ℕ) :
    (ρ ^ k * Real.exp (j * r)) *
      ((ρ * (1 - Real.exp (-α * r)) / ((ρ - 1) * r) + Real.exp (-α * r) * β * ρ / (ρ - 1)) -
        majorantPartialSum α β ρ r j k) =
      complexNablaHUSIntegrand α β ρ r j := by
  rw [majorantPartialSum, ite_eq_right hr, complexNablaHUSIntegrand]
  have hexp1 : Real.exp ((j - α) * r) = Real.exp (j * r) * Real.exp (-α * r) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-j * r) = (Real.exp (j * r))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp1, hexp2]; field_simp [pow_ne_zero k hρ0, sub_ne_zero.mpr hρ1, hr, Real.exp_ne_zero]; ring

/-- Theorem 4.3 (ii): when
`1 < ρ = ‖nablaBase α β lam‖`, `x^∇(t) = λ x(t)` is Hyers–Ulam stable with HUS constant
`complexNablaHUSConstGtOne α β ρ lam`. -/
theorem theorem_4_3_gt_one {α β : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : lam ≠ 1 / (β : ℂ)) (hρ : 1 < ‖nablaBase α β lam‖) :
    HasNablaHUSConstant α β lam
      (complexNablaHUSConstGtOne α β ‖nablaBase α β lam‖ lam) := by
  set ρ := ‖nablaBase α β lam‖
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hρ).ne'
  have hρ1 : ρ ≠ 1 := hρ.ne'
  have hsub_pos : 0 < ρ - 1 := sub_pos.mpr hρ
  rw [hasNablaHUSConstant_iff]
  refine ⟨complexNablaHUSConstGtOne_pos hα hβ hρ lam, fun ε hε φ hφ_diff hφ_ld hbound ↦ ?_⟩
  let q : ℝ → ℂ := fun s ↦
    (nablaDeriv α β φ s - lam * φ s) / nablaExp α β lam (backwardJump α β s)
  let M : ℝ → ℝ := fun s ↦ ε * ‖nablaExp α β lam (backwardJump α β s)‖⁻¹
  have hq_bound : ∀ s ∈ timeScale α β, ‖q s‖ ≤ M s := fun s hs ↦ by
    dsimp [q, M]; rw [norm_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hbound s hs) (inv_nonneg.mpr (norm_nonneg _))
  let u : ℕ → ℂ := fun m ↦
    (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), q s) +
      (β : ℂ) * q (((m + 1 : ℕ) : ℝ) * (α + β))
  let v : ℕ → ℝ := fun m ↦
    (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), M s) +
      β * M (((m + 1 : ℕ) : ℝ) * (α + β))
  have hv_eq : ∀ m : ℕ,
      v m = (ε * (if lam.re = 0 then α + β
        else (1 - Real.exp (-α * lam.re)) / lam.re + β * Real.exp (-α * lam.re))) * (ρ⁻¹) ^ m := by
    intro m; dsimp [v, M]
    rw [intervalIntegral.integral_const_mul,
      integral_inv_norm_nablaExp_dash hα hβ lam m ⟨hα.le, le_rfl⟩,
      inv_norm_nablaExp_backwardJump_left_endpoint hα hβ lam m, ← inv_pow]
    split_ifs with hre
    · simp only [hre, mul_zero, Real.exp_zero, mul_one]; ring
    · ring
  have hu_le_v : ∀ m : ℕ, ‖u m‖ ≤ v m := by
    intro m; dsimp [u, v]
    obtain ⟨M₀, hM₀_cont, hM₀_eq⟩ :=
      piecewise_majorant_inv_norm_nablaExp (ε := ε) (lam := lam) hα hβ m
    have h1 := norm_integral_le_of_eqOn_Ioc le_rfl (by linarith) le_rfl hM₀_cont hM₀_eq fun s hs ↦
      hq_bound s (dashIcc_subset_timeScale m (Set.Ioc_subset_Icc_self hs))
    have h2 : ‖(β : ℂ) * q (((m + 1 : ℕ) : ℝ) * (α + β))‖ ≤
        β * M (((m + 1 : ℕ) : ℝ) * (α + β)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      exact mul_le_mul_of_nonneg_left
        (hq_bound _ (mul_period_mem_timeScale (β := β) hα.le (m + 1))) hβ.le
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hv_summable : Summable v := by
    rw [funext hv_eq]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ)).mul_left _
  have hu_summable : Summable u := hv_summable.of_norm_bounded hu_le_v
  let S_inf : ℂ := ∑' m : ℕ, u m
  refine ⟨fun t ↦ (φ 0 + S_inf) * nablaExp α β lam t,
    isNablaSolution_mul_nablaExp hα hβ hlam _, fun t ht ↦ ?_⟩
  have hj := stepOffset_mem_Icc hα hβ ht
  set k := stepIndex α β t; set j := stepOffset α β t
  have ht_eq : t = (k : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
  have ha : (k : ℝ) * (α + β) ≤ t := (mem_dashIcc_stepIndex hα hβ ht).1
  have hb : t ≤ (k : ℝ) * (α + β) + α := (mem_dashIcc_stepIndex hα hβ ht).2
  have hdiff_eq : φ t - (φ 0 + S_inf) * nablaExp α β lam t =
      nablaExp α β lam t * (nablaIntegral α β q t - S_inf) := by
    rw [variation_of_parameters_nabla hα hβ hlam hφ_diff hφ_ld ht]; ring
  rw [hdiff_eq, norm_mul]
  let I_inf : ℝ :=
    if lam.re = 0 then ρ * (α + β) / (ρ - 1)
    else ρ * (1 - Real.exp (-α * lam.re)) / ((ρ - 1) * lam.re) +
      Real.exp (-α * lam.re) * β * ρ / (ρ - 1)
  have hmaj_t := majorant_nablaIntegral_eq (ε := ε) hα hβ hlam hρ1 ht
  obtain ⟨Mk₀, hMk₀_cont, hMk₀_eq⟩ :=
    piecewise_majorant_inv_norm_nablaExp (ε := ε) (lam := lam) hα hβ k
  have htail_norm :
      ‖∫ s in t..((k : ℝ) * (α + β) + α), q s‖ ≤ ∫ s in t..((k : ℝ) * (α + β) + α), M s :=
    norm_integral_le_of_eqOn_Ioc ha hb le_rfl hMk₀_cont hMk₀_eq fun s hs ↦
      hq_bound s (dashIcc_subset_timeScale k (Set.Ioc_subset_Icc_self hs))
  have hq_adj :
      (∫ s in ((k : ℝ) * (α + β))..t, q s) + (∫ s in t..((k : ℝ) * (α + β) + α), q s) =
        ∫ s in ((k : ℝ) * (α + β))..((k : ℝ) * (α + β) + α), q s := by
    have hφ_cont_T : ContinuousOn φ (timeScale α β) := fun s hs ↦
      HasNablaDerivAt.continuousWithinAt (ht := hs)
        ((isNablaDifferentiableOn_iff α β φ).mp hφ_diff s hs)
    obtain ⟨Gk, hGk_cont, hGk_eq⟩ := (isLdContinuous_iff _ _ _).mp hφ_ld k
    let Gq : ℝ → ℂ := fun s ↦ (Gk s - lam * φ s) /
        (nablaBase α β lam ^ k * Complex.exp (lam * ((s - (k : ℝ) * (α + β) : ℝ) : ℂ)))
    have hGq_cont : ContinuousOn Gq (dashIcc α β k) :=
      ((hGk_cont.sub (continuousOn_const.mul (hφ_cont_T.mono (dashIcc_subset_timeScale k)))).div
        (continuousOn_const.mul (by fun_prop))
        (fun _ _ ↦ mul_ne_zero (pow_ne_zero _ (nablaBase_ne_zero hβ hlam)) (Complex.exp_ne_zero _)))
    refine integral_add_adjacent_of_eqOn_Ioc ha hb q Gq hGq_cont fun s hs ↦ ?_
    dsimp [q, Gq]; rw [nablaExp_backwardJump_of_mem_dashIoc hα hβ hs, hGk_eq hs]
  have hM_adj :
      (∫ s in ((k : ℝ) * (α + β))..t, M s) + (∫ s in t..((k : ℝ) * (α + β) + α), M s) =
        ∫ s in ((k : ℝ) * (α + β))..((k : ℝ) * (α + β) + α), M s :=
    integral_add_adjacent_of_eqOn_Ioc ha hb M Mk₀ hMk₀_cont hMk₀_eq
  have hrem_bound :
      ‖nablaIntegral α β q t - S_inf‖ ≤ ε * I_inf - ε * majorantPartialSum α β ρ lam.re j k := by
    have htend_lhs : Filter.Tendsto
        (fun N : ℕ ↦ ‖nablaIntegral α β q t - ∑ m ∈ Finset.range N, u m‖)
        Filter.atTop (𝓝 ‖nablaIntegral α β q t - S_inf‖) :=
      (tendsto_const_nhds.sub hu_summable.hasSum.tendsto_sum_nat).norm
    have hv_sum_lim :
        Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, v m) Filter.atTop (𝓝 (ε * I_inf)) := by
      have hpartial : ∀ N : ℕ, ∑ m ∈ Finset.range N, v m = ε * I_inf * (1 - (ρ⁻¹) ^ N) := by
        intro N; rw [Finset.sum_congr rfl fun m _ ↦ hv_eq m, ← Finset.mul_sum,
          geom_sum_eq (inv_ne_one.mpr hρ1) N]
        dsimp [I_inf]; split_ifs with hre
        · field_simp [hρ0, hρ1]; ring
        · field_simp [hρ0, hρ1, hre]; ring
      simp_rw [hpartial]
      simpa only [sub_zero, mul_one] using
        (tendsto_const_nhds (x := (1 : ℝ)).sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (inv_lt_one_of_one_lt₀ hρ))).const_mul
          (ε * I_inf)
    have htend_rhs :
        Filter.Tendsto (fun N : ℕ ↦
            (∫ s in t..((k : ℝ) * (α + β) + α), M s) +
              β * M (((k + 1 : ℕ) : ℝ) * (α + β)) + ∑ m ∈ Finset.Ico (k + 1) N, v m)
          Filter.atTop (𝓝 (ε * I_inf - ε * majorantPartialSum α β ρ lam.re j k)) := by
      refine Filter.Tendsto.congr' ?_
        (hv_sum_lim.sub_const (ε * majorantPartialSum α β ρ lam.re j k))
      filter_upwards [Filter.eventually_ge_atTop (k + 1)] with N hN
      have hsplitN : ∑ m ∈ Finset.range N, v m =
          (∑ m ∈ Finset.range k, v m) + v k + ∑ m ∈ Finset.Ico (k + 1) N, v m := by
        rw [← Finset.sum_range_add_sum_Ico v (Nat.le_of_succ_le hN),
          Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_of_succ_le hN) v]; ring
      have hmaj_sub : (∑ m ∈ Finset.range k, v m) + ∫ s in ((k : ℝ) * (α + β))..t, M s =
          ε * majorantPartialSum α β ρ lam.re j k := by
        dsimp [v]; rw [Finset.sum_add_distrib]; exact hmaj_t
      rw [hsplitN, ← hmaj_sub]; dsimp [v]; linear_combination -hM_adj
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with N hN
    have hsplit : nablaIntegral α β q t - ∑ m ∈ Finset.range N, u m =
        -((∫ s in t..((k : ℝ) * (α + β) + α), q s) +
          (β : ℂ) * q (((k + 1 : ℕ) : ℝ) * (α + β)) + ∑ m ∈ Finset.Ico (k + 1) N, u m) := by
      have hsplitN : ∑ m ∈ Finset.range N, u m =
          (∑ m ∈ Finset.range k, u m) + u k + ∑ m ∈ Finset.Ico (k + 1) N, u m := by
        rw [← Finset.sum_range_add_sum_Ico u (Nat.le_of_succ_le hN),
          Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_of_succ_le hN) u]; ring
      rw [nablaIntegral_def, hsplitN]; dsimp [k, u]; rw [Finset.sum_add_distrib, ← hq_adj]; ring
    rw [hsplit, norm_neg]
    calc
      ‖(∫ s in t..((k : ℝ) * (α + β) + α), q s) +
          (β : ℂ) * q (((k + 1 : ℕ) : ℝ) * (α + β)) + ∑ m ∈ Finset.Ico (k + 1) N, u m‖
          ≤ (‖∫ s in t..((k : ℝ) * (α + β) + α), q s‖ +
              ‖(β : ℂ) * q (((k + 1 : ℕ) : ℝ) * (α + β))‖) + ∑ m ∈ Finset.Ico (k + 1) N, v m :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ hu_le_v m)))
      _ ≤ ((∫ s in t..((k : ℝ) * (α + β) + α), M s) +
              β * M (((k + 1 : ℕ) : ℝ) * (α + β))) + ∑ m ∈ Finset.Ico (k + 1) N, v m := by
            refine add_le_add (add_le_add htail_norm ?_) le_rfl
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
            exact mul_le_mul_of_nonneg_left
              (hq_bound _ (mul_period_mem_timeScale (β := β) hα.le (k + 1))) hβ.le
  have hexp_norm : ‖nablaExp α β lam t‖ = ρ ^ k * Real.exp (j * lam.re) := by
    conv_lhs => rw [ht_eq]; exact norm_nablaExp_add_offset hα hβ lam k hj
  calc
    ‖nablaExp α β lam t‖ * ‖nablaIntegral α β q t - S_inf‖
        ≤ (ρ ^ k * Real.exp (j * lam.re)) *
            (ε * I_inf - ε * majorantPartialSum α β ρ lam.re j k) := by
          rw [hexp_norm]; exact mul_le_mul_of_nonneg_left hrem_bound (by positivity)
    _ ≤ complexNablaHUSConstGtOne α β ρ lam * ε := by
          dsimp [I_inf, complexNablaHUSConstGtOne]
          have hρk : ρ ^ k ≠ 0 := pow_ne_zero k hρ0
          split_ifs with hre
          · rw [majorantPartialSum, ite_eq_left hre]
            simp only [hre, mul_zero, Real.exp_zero, mul_one]
            have halg : ρ ^ k *
                (ε * (ρ * (α + β) / (ρ - 1)) -
                  ε * (ρ * (ρ ^ k - 1) * (α + β) / (ρ ^ k * (ρ - 1)) + j / ρ ^ k)) =
                ε * (ρ * (α + β) / (ρ - 1) - j) := by field_simp [hρk, hsub_pos.ne']; ring
            rw [halg]
            have hle : ρ * (α + β) / (ρ - 1) - j ≤ ρ * (β + α) / (ρ - 1) := by
              rw [show α + β = β + α by ring]; linarith [hj.1]
            exact (mul_le_mul_of_nonneg_left hle hε.le).trans_eq (mul_comm _ _)
          · have hfactor :
                (ρ ^ k * Real.exp (j * lam.re)) *
                  (ε * (ρ * (1 - Real.exp (-α * lam.re)) / ((ρ - 1) * lam.re) +
                      Real.exp (-α * lam.re) * β * ρ / (ρ - 1)) -
                    ε * majorantPartialSum α β ρ lam.re j k) =
                complexNablaHUSIntegrand α β ρ lam.re j * ε := by
              rw [← mul_sub, ← mul_assoc, mul_comm _ ε, mul_assoc,
                mul_exp_sub_majorant_eq (α := α) (β := β) hρ0 hρ1 hre k, mul_comm]
            rw [hfactor]
            exact mul_le_mul_of_nonneg_right
              (complexNablaHUSIntegrand_le_max hρ1 hre hj) hε.le

/-- Theorem 4.3 (iii): when
`0 < ρ = ‖nablaBase α β lam‖ < 1`, `x^∇(t) = λ x(t)` is Hyers–Ulam stable with HUS constant
`complexNablaHUSConstLtOne α β ρ lam`. -/
theorem theorem_4_3_lt_one {α β : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : lam ≠ 1 / (β : ℂ)) (hρ0 : 0 < ‖nablaBase α β lam‖)
    (hρ1 : ‖nablaBase α β lam‖ < 1) :
    HasNablaHUSConstant α β lam
      (complexNablaHUSConstLtOne α β ‖nablaBase α β lam‖ lam) := by
  set ρ := ‖nablaBase α β lam‖
  have hρ_ne : ρ ≠ 1 := hρ1.ne
  have hsub_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [hasNablaHUSConstant_iff]
  refine ⟨complexNablaHUSConstLtOne_pos hα hβ hρ0 hρ1 lam, fun ε hε φ hφ_diff hφ_ld hbound ↦ ?_⟩
  let q : ℝ → ℂ := fun s ↦
    (nablaDeriv α β φ s - lam * φ s) / nablaExp α β lam (backwardJump α β s)
  let M : ℝ → ℝ := fun s ↦ ε * ‖nablaExp α β lam (backwardJump α β s)‖⁻¹
  have hq_bound : ∀ s ∈ timeScale α β, ‖q s‖ ≤ M s := fun s hs ↦ by
    dsimp [q, M]; rw [norm_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hbound s hs) (inv_nonneg.mpr (norm_nonneg _))
  let C₀ : ℝ :=
    if lam.re = 0 then ρ * (α + β) / (1 - ρ)
    else Real.exp (-α * lam.re) * β * ρ / (1 - ρ) +
      ρ * (1 - Real.exp (-α * lam.re)) / ((1 - ρ) * lam.re)
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]; split_ifs with hre
    · positivity
    · exact pos_of_one_sub_exp_div_mul hα hβ hρ0 hsub_pos hre
  refine ⟨fun t ↦ (φ 0 - ((ε * C₀ : ℝ) : ℂ)) * nablaExp α β lam t,
    isNablaSolution_mul_nablaExp hα hβ hlam _, fun t ht ↦ ?_⟩
  have hj := stepOffset_mem_Icc hα hβ ht
  set k := stepIndex α β t; set j := stepOffset α β t
  have ht_eq : t = (k : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
  have hdiff_eq : φ t - (φ 0 - ((ε * C₀ : ℝ) : ℂ)) * nablaExp α β lam t =
      nablaExp α β lam t * (nablaIntegral α β q t + ((ε * C₀ : ℝ) : ℂ)) := by
    rw [variation_of_parameters_nabla hα hβ hlam hφ_diff hφ_ld ht]; ring
  rw [hdiff_eq, norm_mul]
  have hint_le : ‖nablaIntegral α β q t‖ ≤ ε * majorantPartialSum α β ρ lam.re j k :=
    (norm_nablaIntegral_le hα hβ ht
      (piecewise_majorant_inv_norm_nablaExp (ε := ε) (lam := lam) hα hβ) hq_bound).trans_eq
      (majorant_nablaIntegral_eq (ε := ε) hα hβ hlam hρ_ne ht)
  have hsum_norm : ‖nablaIntegral α β q t + ((ε * C₀ : ℝ) : ℂ)‖ ≤
      ε * majorantPartialSum α β ρ lam.re j k + ε * C₀ :=
    (norm_add_le _ _).trans (by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hε.le hC₀_pos.le)]
      exact add_le_add_left hint_le _)
  have hexp_norm : ‖nablaExp α β lam t‖ = ρ ^ k * Real.exp (j * lam.re) := by
    conv_lhs => rw [ht_eq]; exact norm_nablaExp_add_offset hα hβ lam k hj
  have hρk : ρ ^ k ≠ 0 := pow_ne_zero k hρ0.ne'
  calc
    ‖nablaExp α β lam t‖ * ‖nablaIntegral α β q t + ((ε * C₀ : ℝ) : ℂ)‖
        ≤ (ρ ^ k * Real.exp (j * lam.re)) *
            (ε * majorantPartialSum α β ρ lam.re j k + ε * C₀) := by
          rw [hexp_norm]; exact mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ ≤ complexNablaHUSConstLtOne α β ρ lam * ε := by
          dsimp [C₀, complexNablaHUSConstLtOne]
          split_ifs with hre
          · rw [majorantPartialSum, ite_eq_left hre]
            simp only [hre, mul_zero, Real.exp_zero, mul_one]
            have halg : ρ ^ k *
                (ε * (ρ * (ρ ^ k - 1) * (α + β) / (ρ ^ k * (ρ - 1)) + j / ρ ^ k) +
                  ε * (ρ * (α + β) / (1 - ρ))) =
                ε * (j + ρ * (α + β) / (1 - ρ)) := by
              field_simp [hρk, hsub_pos.ne', sub_ne_zero.mpr hρ_ne]; ring
            rw [halg]
            have hle : j + ρ * (α + β) / (1 - ρ) ≤ (α + ρ * β) / (1 - ρ) := by
              rw [le_div_iff₀ hsub_pos]
              have h1 : (j + ρ * (α + β) / (1 - ρ)) * (1 - ρ) = j * (1 - ρ) + ρ * (α + β) := by
                field_simp [hsub_pos.ne']
              rw [h1]; nlinarith [hj.2]
            exact (mul_le_mul_of_nonneg_left hle hε.le).trans_eq (mul_comm _ _)
          · have hfactor :
                (ρ ^ k * Real.exp (j * lam.re)) *
                  (ε * majorantPartialSum α β ρ lam.re j k +
                    ε * (Real.exp (-α * lam.re) * β * ρ / (1 - ρ) +
                      ρ * (1 - Real.exp (-α * lam.re)) / ((1 - ρ) * lam.re))) =
                (-complexNablaHUSIntegrand α β ρ lam.re j) * ε := by
              rw [majorantPartialSum, ite_eq_right hre, complexNablaHUSIntegrand]
              have hexp1 : Real.exp ((j - α) * lam.re) =
                  Real.exp (j * lam.re) * Real.exp (-α * lam.re) := by
                rw [← Real.exp_add]; congr 1; ring
              have hexp2 : Real.exp (-j * lam.re) = (Real.exp (j * lam.re))⁻¹ := by
                rw [← Real.exp_neg]; congr 1; ring
              rw [hexp1, hexp2]
              field_simp [hρk, hsub_pos.ne', sub_ne_zero.mpr hρ_ne, hre, Real.exp_ne_zero]; ring
            rw [hfactor, neg_complexNablaHUSIntegrand_eq hρ_ne hre 0,
              neg_complexNablaHUSIntegrand_eq hρ_ne hre α]
            refine mul_le_mul_of_nonneg_right ?_ hε.le
            rcases complexNablaHUSIntegrand_monotone_or_antitone (α := α) (β := β) hρ_ne hre with
              hmono | hanti
            · exact (neg_le_neg (hmono hj.1)).trans (le_max_left _ _)
            · exact (neg_le_neg (hanti hj.2)).trans (le_max_right _ _)


end Papers.arxiv_2606_02635
