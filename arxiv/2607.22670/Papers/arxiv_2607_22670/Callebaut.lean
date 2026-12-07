module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nimai Sarkar, Gobinda Ghosh, "Kernel-Type
   Fractional Extensions of Reverse Callebaut, Rogers Hölder and Cauchy Schwarz Inequalities on
   Time Scales", arXiv:2607.22670v1, https://arxiv.org/abs/2607.22670v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22670.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Kernel-Type Reverse Callebaut and Cauchy--Schwarz Inequalities

Formalization of Theorems 3.1 and 3.4, Corollary 3.6, and the unit-kernel specialization
(Remark 3.2) from Nimai Sarkar and Gobinda Ghosh, *Kernel-Type Fractional Extensions of Reverse
Callebaut, Rogers Hölder and Cauchy Schwarz Inequalities on Time Scales* (`arXiv:2607.22670v1`,
Section 3, lines 260–499):
1. **Theorem 3.1 (`theorem_3_1_kernel_reverse_callebaut`)**: two-sided Kittaneh--Manasrah-type
   kernel reverse Callebaut inequality for $w, f, g \in C([a, b]_{\mathbb{T}}, \mathbb{R})$,
   nonnegative $\diamond_\alpha$-integrable kernel $K(t, \cdot)$, and $\delta \in [0, 1]$.
2. **Theorem 3.4 (`theorem_3_4_bounded_kernel_reverse_callebaut`)**: bounded kernel-type reverse
   Callebaut inequality when $0 < m \le |f(s)| / |g(s)| \le M$ on $[a, t]_{\mathbb{T}}$.
3. **Corollary 3.6 (`corollary_3_6_kernel_reverse_cauchy_schwarz`)**: kernel-type reverse
   Cauchy--Schwarz inequality obtained by specializing Theorem 3.4 to $\delta = 1 / 2$.
4. **Remark 3.2 specialization (`diamondAlpha_reverse_callebaut_unit_kernel`)**: unweighted
   diamond-$\alpha$ reverse Callebaut inequality ($K(t, s) = 1$, $t = b$).

## Main declarations

`Papers.arxiv_2607_22670.theorem_3_1_kernel_reverse_callebaut`,
`Papers.arxiv_2607_22670.theorem_3_4_bounded_kernel_reverse_callebaut`,
`Papers.arxiv_2607_22670.corollary_3_6_kernel_reverse_cauchy_schwarz`,
`Papers.arxiv_2607_22670.diamondAlpha_reverse_callebaut_unit_kernel`.

## Source correspondence

* `main.tex` (Section 3, lines 260–499; compiled shared-counter numbering):
  * Theorem 3.1 (`main.tex:260-294`): `theorem_3_1_kernel_reverse_callebaut`
  * Remark 3.2 (`main.tex:372-376`): `diamondAlpha_reverse_callebaut_unit_kernel`
  * Theorem 3.4 (`main.tex:387-416`): `theorem_3_4_bounded_kernel_reverse_callebaut`
  * Corollary 3.6 (`main.tex:481-499`): `corollary_3_6_kernel_reverse_cauchy_schwarz`
-/

public section

open Filter MeasureTheory Set Real

namespace Papers.arxiv_2607_22670

/-! ### 1. Pointwise Two-Variable Identities and Estimates -/

section PointwiseCallebaut

private lemma rpow_two_mul_one_sub_mul_rpow_two_mul {a b c d δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a ^ 2 * b ^ 2) ^ (1 - δ) * (c ^ 2 * d ^ 2) ^ δ =
      a ^ (2 * (1 - δ)) * c ^ (2 * δ) * (d ^ (2 * δ) * b ^ (2 * (1 - δ))) := by
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  rw [mul_rpow ha2 hb2, mul_rpow hc2 hd2]
  simp only [← rpow_natCast, ← rpow_mul ha, ← rpow_mul hb, ← rpow_mul hc, ← rpow_mul hd,
    Nat.cast_ofNat]
  ring

private lemma callebaut_pointwise_sandwich (f g : ℝ → ℝ) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    (s r : ℝ) :
    reverseYoungLowerWeight δ * (|f s| * |g r| - |g s| * |f r|) ^ 2 ≤
      (1 - δ) * (|f s| ^ 2 * |g r| ^ 2) + δ * (|g s| ^ 2 * |f r| ^ 2) -
        |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ) *
          (|f r| ^ (2 * δ) * |g r| ^ (2 * (1 - δ))) ∧
    (1 - δ) * (|f s| ^ 2 * |g r| ^ 2) + δ * (|g s| ^ 2 * |f r| ^ 2) -
      |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ) *
        (|f r| ^ (2 * δ) * |g r| ^ (2 * (1 - δ))) ≤
      reverseYoungUpperWeight δ * (|f s| * |g r| - |g s| * |f r|) ^ 2 := by
  have hΦ : 0 ≤ |f s| ^ 2 * |g r| ^ 2 := by positivity
  have hΨ : 0 ≤ |g s| ^ 2 * |f r| ^ 2 := by positivity
  have hkm := lemma_2_1_reverse_young_nonneg hΦ hΨ hδ
  have hsqΦ : √(|f s| ^ 2 * |g r| ^ 2) = |f s| * |g r| := by
    rw [sqrt_mul (sq_nonneg _), sqrt_sq (abs_nonneg _), sqrt_sq (abs_nonneg _)]
  have hsqΨ : √(|g s| ^ 2 * |f r| ^ 2) = |g s| * |f r| := by
    rw [sqrt_mul (sq_nonneg _), sqrt_sq (abs_nonneg _), sqrt_sq (abs_nonneg _)]
  rw [hsqΦ, hsqΨ, rpow_two_mul_one_sub_mul_rpow_two_mul
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)] at hkm
  exact hkm

private lemma callebaut_bounded_pointwise {f g : ℝ → ℝ} {m M δ s r : ℝ} (hm : 0 < m)
    (hδ : δ ∈ Set.Icc 0 1)
    (hfs : m ≤ |f s| / |g s|) (hfS : |f s| / |g s| ≤ M)
    (hfr : m ≤ |f r| / |g r|) (hfR : |f r| / |g r| ≤ M) :
    (1 - δ) * (|f s| ^ 2 * |g r| ^ 2) + δ * (|g s| ^ 2 * |f r| ^ 2) -
      |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ) *
        (|f r| ^ (2 * δ) * |g r| ^ (2 * (1 - δ))) ≤
      reverseYoungUpperWeight δ * (M - m) ^ 2 * (|g s| ^ 2 * |g r| ^ 2) := by
  have hgs_pos : 0 < |g s| := by
    by_contra hle
    push Not at hle
    have hgs0 : |g s| = 0 := le_antisymm hle (abs_nonneg _)
    rw [hgs0, div_zero] at hfs
    linarith
  have hgr_pos : 0 < |g r| := by
    by_contra hle
    push Not at hle
    have hgr0 : |g r| = 0 := le_antisymm hle (abs_nonneg _)
    rw [hgr0, div_zero] at hfr
    linarith
  have hmM : m ≤ M := hfs.trans hfS
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hΦ_mem : |f s| ^ 2 / |g s| ^ 2 ∈ Set.Icc (m ^ 2) (M ^ 2) := by
    rw [← div_pow (|f s|) (|g s|) 2]
    exact ⟨pow_le_pow_left₀ hm.le hfs 2, pow_le_pow_left₀ (by positivity) hfS 2⟩
  have hΨ_mem : |f r| ^ 2 / |g r| ^ 2 ∈ Set.Icc (m ^ 2) (M ^ 2) := by
    rw [← div_pow (|f r|) (|g r|) 2]
    exact ⟨pow_le_pow_left₀ hm.le hfr 2, pow_le_pow_left₀ (by positivity) hfR 2⟩
  have hb := lemma_2_2_bounded_reverse_young (sq_pos_of_pos hm) hΦ_mem hΨ_mem hδ
  rw [sqrt_sq hM.le, sqrt_sq hm.le] at hb
  have hmul := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ |g s| ^ 2 * |g r| ^ 2)
  have hgs2 : |g s| ^ 2 ≠ 0 := (sq_pos_of_pos hgs_pos).ne'
  have hgr2 : |g r| ^ 2 ≠ 0 := (sq_pos_of_pos hgr_pos).ne'
  have hlhs : ((1 - δ) * (|f s| ^ 2 / |g s| ^ 2) + δ * (|f r| ^ 2 / |g r| ^ 2) -
      (|f s| ^ 2 / |g s| ^ 2) ^ (1 - δ) * (|f r| ^ 2 / |g r| ^ 2) ^ δ) *
      (|g s| ^ 2 * |g r| ^ 2) =
      (1 - δ) * (|f s| ^ 2 * |g r| ^ 2) + δ * (|g s| ^ 2 * |f r| ^ 2) -
        |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ) *
          (|f r| ^ (2 * δ) * |g r| ^ (2 * (1 - δ))) := by
    rw [div_rpow (sq_nonneg _) (sq_nonneg _), div_rpow (sq_nonneg _) (sq_nonneg _)]
    simp only [← rpow_natCast, ← rpow_mul (abs_nonneg _), Nat.cast_ofNat]
    have hsplit_s : |g s| ^ (2 : ℝ) = |g s| ^ ((2 : ℝ) * (1 - δ)) * |g s| ^ ((2 : ℝ) * δ) := by
      rw [← rpow_add hgs_pos]
      congr 1; ring
    have hsplit_r : |g r| ^ (2 : ℝ) = |g r| ^ ((2 : ℝ) * δ) * |g r| ^ ((2 : ℝ) * (1 - δ)) := by
      rw [← rpow_add hgr_pos]
      congr 1; ring
    rw [sub_mul, add_mul]
    have ht1 : (1 - δ) * (|f s| ^ (2 : ℝ) / |g s| ^ (2 : ℝ)) *
        (|g s| ^ (2 : ℝ) * |g r| ^ (2 : ℝ)) =
        (1 - δ) * (|f s| ^ (2 : ℝ) * |g r| ^ (2 : ℝ)) := by
      field_simp [hgs2]
    have ht2 : δ * (|f r| ^ (2 : ℝ) / |g r| ^ (2 : ℝ)) *
        (|g s| ^ (2 : ℝ) * |g r| ^ (2 : ℝ)) =
        δ * (|g s| ^ (2 : ℝ) * |f r| ^ (2 : ℝ)) := by
      field_simp [hgr2]
    have ht3 : |f s| ^ ((2 : ℝ) * (1 - δ)) / |g s| ^ ((2 : ℝ) * (1 - δ)) *
        (|f r| ^ ((2 : ℝ) * δ) / |g r| ^ ((2 : ℝ) * δ)) *
        (|g s| ^ (2 : ℝ) * |g r| ^ (2 : ℝ)) =
        |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ) *
          (|f r| ^ (2 * δ) * |g r| ^ (2 * (1 - δ))) := by
      rw [hsplit_s, hsplit_r]
      have hgs_ne : |g s| ^ ((2 : ℝ) * (1 - δ)) ≠ 0 := (rpow_pos_of_pos hgs_pos _).ne'
      have hgr_ne : |g r| ^ ((2 : ℝ) * δ) ≠ 0 := (rpow_pos_of_pos hgr_pos _).ne'
      field_simp [hgs_ne, hgr_ne]
    rw [ht1, ht2, ht3]
  linarith

end PointwiseCallebaut

/-! ### 2. Double-Integral Algebraic Expansions -/

section IteratedExpansions

private def callebautSqTerm (K : ℝ → ℝ → ℝ) (w f g : ℝ → ℝ) (t r s : ℝ) : ℝ :=
  kernelWeight K w t s * kernelWeight K w t r * (|f s| * |g r| - |g s| * |f r|) ^ 2

private noncomputable def callebautMidTerm (K : ℝ → ℝ → ℝ) (w f g : ℝ → ℝ) (δ t r s : ℝ) : ℝ :=
  kernelWeight K w t s * kernelWeight K w t r *
    ((1 - δ) * (|f s| ^ 2 * |g r| ^ 2) + δ * (|g s| ^ 2 * |f r| ^ 2) -
      |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ) *
        (|f r| ^ (2 * δ) * |g r| ^ (2 * (1 - δ))))

private def callebautRhsTerm (K : ℝ → ℝ → ℝ) (w g : ℝ → ℝ) (t r s : ℝ) : ℝ :=
  kernelWeight K w t s * kernelWeight K w t r * (|g s| ^ 2 * |g r| ^ 2)

private lemma integrableOn_kernelWeight_sq {𝕋 : TimeScale} {a t : ℝ}
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t)) :
    𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ kernelWeight K w t s * |f s| ^ 2) :=
  diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw (hf.abs.pow 2)

private lemma integrableOn_kernelWeight_mul_abs {𝕋 : TimeScale} {a t : ℝ}
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t)) :
    𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ kernelWeight K w t s * (|f s| * |g s|)) :=
  diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw (hf.abs.mul hg.abs)

private lemma integrableOn_kernelWeight_rpow_pair {𝕋 : TimeScale} {a t p q : ℝ}
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t)) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    𝕋.DiamondAlphaIntegrableOn a t
      (fun s ↦ kernelWeight K w t s * (|f s| ^ p * |g s| ^ q)) :=
  diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw
    ((hf.abs.rpow_const fun _ _ ↦ Or.inr hp).mul (hg.abs.rpow_const fun _ _ ↦ Or.inr hq))

private lemma callebautSqTerm_integrableOn_s {𝕋 : TimeScale} {a t : ℝ}
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t)) (r : ℝ) :
    𝕋.DiamondAlphaIntegrableOn a t (callebautSqTerm K w f g t r) := by
  have hIf2 := integrableOn_kernelWeight_sq hK_int hw hf
  have hIg2 := integrableOn_kernelWeight_sq hK_int hw hg
  have hIfg := integrableOn_kernelWeight_mul_abs hK_int hw hf hg
  have heq : callebautSqTerm K w f g t r = fun s ↦
      ((kernelWeight K w t s * |f s| ^ 2) * (kernelWeight K w t r * |g r| ^ 2) +
       (kernelWeight K w t s * |g s| ^ 2) * (kernelWeight K w t r * |f r| ^ 2)) -
      (kernelWeight K w t s * (|f s| * |g s|)) *
        (2 * (kernelWeight K w t r * (|f r| * |g r|))) := by
    ext s; dsimp only [callebautSqTerm]; ring
  rw [heq]
  exact ((hIf2.mul_const _).add (hIg2.mul_const _)).sub (hIfg.mul_const _)

private lemma inner_callebautSqTerm_eq {𝕋 : TimeScale} {α a t : ℝ}
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t)) (r : ℝ) :
    𝕋.diamondAlphaIntegral α a t (callebautSqTerm K w f g t r) =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
        (kernelWeight K w t r * |g r| ^ 2) +
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t *
        (kernelWeight K w t r * |f r| ^ 2) -
      2 * kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t *
        (kernelWeight K w t r * (|f r| * |g r|)) := by
  have hIf2 := integrableOn_kernelWeight_sq hK_int hw hf
  have hIg2 := integrableOn_kernelWeight_sq hK_int hw hg
  have hIfg := integrableOn_kernelWeight_mul_abs hK_int hw hf hg
  have hsplit : callebautSqTerm K w f g t r = fun s ↦
      ((kernelWeight K w t s * |f s| ^ 2) * (kernelWeight K w t r * |g r| ^ 2) +
       (kernelWeight K w t s * |g s| ^ 2) * (kernelWeight K w t r * |f r| ^ 2)) -
      (kernelWeight K w t s * (|f s| * |g s|)) *
        (2 * (kernelWeight K w t r * (|f r| * |g r|))) := by
    ext s; dsimp only [callebautSqTerm]; ring
  rw [hsplit, 𝕋.diamondAlphaIntegral_sub ((hIf2.mul_const _).add (hIg2.mul_const _))
      (hIfg.mul_const _),
    𝕋.diamondAlphaIntegral_add (hIf2.mul_const _) (hIg2.mul_const _),
    𝕋.diamondAlphaIntegral_mul_const, 𝕋.diamondAlphaIntegral_mul_const,
    𝕋.diamondAlphaIntegral_mul_const,
    ← kernelDiamondAlphaIntegral_abs_mul_eq, ← kernelDiamondAlphaIntegral_abs_mul_eq,
    ← kernelDiamondAlphaIntegral_abs_mul_eq]
  have hfg_assoc : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * (|f s| * |g s|)) t =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t :=
    kernelDiamondAlphaIntegral_congr fun s _ ↦ by ring
  rw [hfg_assoc]
  ring

private lemma callebautSqTerm_integrableOn_r {𝕋 : TimeScale} {α a t : ℝ}
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t)) :
    𝕋.DiamondAlphaIntegrableOn a t
      (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautSqTerm K w f g t r)) := by
  have hIf2 := integrableOn_kernelWeight_sq hK_int hw hf
  have hIg2 := integrableOn_kernelWeight_sq hK_int hw hg
  have hIfg := integrableOn_kernelWeight_mul_abs hK_int hw hf hg
  have heq : (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautSqTerm K w f g t r)) = fun r ↦
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
        (kernelWeight K w t r * |g r| ^ 2) +
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t *
        (kernelWeight K w t r * |f r| ^ 2) -
      2 * kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t *
        (kernelWeight K w t r * (|f r| * |g r|)) := by
    ext r; exact inner_callebautSqTerm_eq hK_int hw hf hg r
  rw [heq]
  exact ((hIg2.const_mul _).add (hIf2.const_mul _)).sub (hIfg.const_mul _)

private lemma double_integral_square_term {𝕋 : TimeScale} {α a t : ℝ}
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t)) :
    𝕋.diamondAlphaIntegral α a t
        (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautSqTerm K w f g t r)) =
      2 * (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
            kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t -
          (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t) ^ 2) := by
  have hIf2 := integrableOn_kernelWeight_sq hK_int hw hf
  have hIg2 := integrableOn_kernelWeight_sq hK_int hw hg
  have hIfg := integrableOn_kernelWeight_mul_abs hK_int hw hf hg
  rw [𝕋.diamondAlphaIntegral_congr fun r _ ↦ inner_callebautSqTerm_eq hK_int hw hf hg r,
    𝕋.diamondAlphaIntegral_sub ((hIg2.const_mul _).add (hIf2.const_mul _)) (hIfg.const_mul _),
    𝕋.diamondAlphaIntegral_add (hIg2.const_mul _) (hIf2.const_mul _),
    𝕋.diamondAlphaIntegral_const_mul, 𝕋.diamondAlphaIntegral_const_mul,
    𝕋.diamondAlphaIntegral_const_mul,
    ← kernelDiamondAlphaIntegral_abs_mul_eq, ← kernelDiamondAlphaIntegral_abs_mul_eq,
    ← kernelDiamondAlphaIntegral_abs_mul_eq]
  have hfg_assoc : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * (|f s| * |g s|)) t =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t :=
    kernelDiamondAlphaIntegral_congr fun s _ ↦ by ring
  rw [hfg_assoc]
  ring

private lemma callebautMidTerm_integrableOn_s {𝕋 : TimeScale} {a t : ℝ}
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t)) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) (r : ℝ) :
    𝕋.DiamondAlphaIntegrableOn a t (callebautMidTerm K w f g δ t r) := by
  have hIf2 := integrableOn_kernelWeight_sq hK_int hw hf
  have hIg2 := integrableOn_kernelWeight_sq hK_int hw hg
  have hIm1 := integrableOn_kernelWeight_rpow_pair (p := 2 * (1 - δ)) (q := 2 * δ)
    hK_int hw hf hg (by linarith [hδ.2]) (by linarith [hδ.1])
  have heq : callebautMidTerm K w f g δ t r = fun s ↦
      ((kernelWeight K w t s * |f s| ^ 2) * ((1 - δ) * (kernelWeight K w t r * |g r| ^ 2)) +
       (kernelWeight K w t s * |g s| ^ 2) * (δ * (kernelWeight K w t r * |f r| ^ 2))) -
      (kernelWeight K w t s * (|f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ))) *
        (kernelWeight K w t r * (|f r| ^ (2 * δ) * |g r| ^ (2 * (1 - δ)))) := by
    ext s; dsimp only [callebautMidTerm]; ring
  rw [heq]
  exact ((hIf2.mul_const _).add (hIg2.mul_const _)).sub (hIm1.mul_const _)

private lemma inner_callebautMidTerm_eq {𝕋 : TimeScale} {α a t : ℝ}
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t)) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) (r : ℝ) :
    𝕋.diamondAlphaIntegral α a t (callebautMidTerm K w f g δ t r) =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
        ((1 - δ) * (kernelWeight K w t r * |g r| ^ 2)) +
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t *
        (δ * (kernelWeight K w t r * |f r| ^ 2)) -
      kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) t *
        (kernelWeight K w t r * (|f r| ^ (2 * δ) * |g r| ^ (2 * (1 - δ)))) := by
  have hIf2 := integrableOn_kernelWeight_sq hK_int hw hf
  have hIg2 := integrableOn_kernelWeight_sq hK_int hw hg
  have hIm1 := integrableOn_kernelWeight_rpow_pair (p := 2 * (1 - δ)) (q := 2 * δ)
    hK_int hw hf hg (by linarith [hδ.2]) (by linarith [hδ.1])
  have hsplit : callebautMidTerm K w f g δ t r = fun s ↦
      ((kernelWeight K w t s * |f s| ^ 2) * ((1 - δ) * (kernelWeight K w t r * |g r| ^ 2)) +
       (kernelWeight K w t s * |g s| ^ 2) * (δ * (kernelWeight K w t r * |f r| ^ 2))) -
      (kernelWeight K w t s * (|f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ))) *
        (kernelWeight K w t r * (|f r| ^ (2 * δ) * |g r| ^ (2 * (1 - δ)))) := by
    ext s; dsimp only [callebautMidTerm]; ring
  rw [hsplit, 𝕋.diamondAlphaIntegral_sub ((hIf2.mul_const _).add (hIg2.mul_const _))
      (hIm1.mul_const _),
    𝕋.diamondAlphaIntegral_add (hIf2.mul_const _) (hIg2.mul_const _),
    𝕋.diamondAlphaIntegral_mul_const, 𝕋.diamondAlphaIntegral_mul_const,
    𝕋.diamondAlphaIntegral_mul_const,
    ← kernelDiamondAlphaIntegral_abs_mul_eq, ← kernelDiamondAlphaIntegral_abs_mul_eq,
    ← kernelDiamondAlphaIntegral_abs_mul_eq]
  have hm1_assoc : kernelDiamondAlphaIntegral 𝕋 α a K
        (fun s ↦ |w s| * (|f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ))) t =
      kernelDiamondAlphaIntegral 𝕋 α a K
        (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) t :=
    kernelDiamondAlphaIntegral_congr fun s _ ↦ by ring
  rw [hm1_assoc]

private lemma callebautMidTerm_integrableOn_r {𝕋 : TimeScale} {α a t : ℝ}
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t)) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) :
    𝕋.DiamondAlphaIntegrableOn a t
      (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautMidTerm K w f g δ t r)) := by
  have hIf2 := integrableOn_kernelWeight_sq hK_int hw hf
  have hIg2 := integrableOn_kernelWeight_sq hK_int hw hg
  have hIm2 := integrableOn_kernelWeight_rpow_pair (p := 2 * δ) (q := 2 * (1 - δ))
    hK_int hw hf hg (by linarith [hδ.1]) (by linarith [hδ.2])
  have heq : (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautMidTerm K w f g δ t r)) = fun r ↦
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
        ((1 - δ) * (kernelWeight K w t r * |g r| ^ 2)) +
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t *
        (δ * (kernelWeight K w t r * |f r| ^ 2)) -
      kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) t *
        (kernelWeight K w t r * (|f r| ^ (2 * δ) * |g r| ^ (2 * (1 - δ)))) := by
    ext r; exact inner_callebautMidTerm_eq hK_int hw hf hg hδ r
  rw [heq]
  exact (((hIg2.const_mul _).const_mul _).add ((hIf2.const_mul _).const_mul _)).sub
    (hIm2.const_mul _)

private lemma double_integral_middle_term {𝕋 : TimeScale} {α a t : ℝ}
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t)) {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) :
    𝕋.diamondAlphaIntegral α a t
        (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautMidTerm K w f g δ t r)) =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
        kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t -
      kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) t *
        kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (2 * δ) * |g s| ^ (2 * (1 - δ))) t := by
  have hIf2 := integrableOn_kernelWeight_sq hK_int hw hf
  have hIg2 := integrableOn_kernelWeight_sq hK_int hw hg
  have hIm2 := integrableOn_kernelWeight_rpow_pair (p := 2 * δ) (q := 2 * (1 - δ))
    hK_int hw hf hg (by linarith [hδ.1]) (by linarith [hδ.2])
  rw [𝕋.diamondAlphaIntegral_congr fun r _ ↦ inner_callebautMidTerm_eq hK_int hw hf hg hδ r,
    𝕋.diamondAlphaIntegral_sub
      (((hIg2.const_mul _).const_mul _).add ((hIf2.const_mul _).const_mul _))
      (hIm2.const_mul _),
    𝕋.diamondAlphaIntegral_add ((hIg2.const_mul _).const_mul _) ((hIf2.const_mul _).const_mul _),
    𝕋.diamondAlphaIntegral_const_mul, 𝕋.diamondAlphaIntegral_const_mul,
    𝕋.diamondAlphaIntegral_const_mul, 𝕋.diamondAlphaIntegral_const_mul,
    𝕋.diamondAlphaIntegral_const_mul,
    ← kernelDiamondAlphaIntegral_abs_mul_eq, ← kernelDiamondAlphaIntegral_abs_mul_eq,
    ← kernelDiamondAlphaIntegral_abs_mul_eq]
  have hm2_assoc : kernelDiamondAlphaIntegral 𝕋 α a K
        (fun s ↦ |w s| * (|f s| ^ (2 * δ) * |g s| ^ (2 * (1 - δ)))) t =
      kernelDiamondAlphaIntegral 𝕋 α a K
        (fun s ↦ |w s| * |f s| ^ (2 * δ) * |g s| ^ (2 * (1 - δ))) t :=
    kernelDiamondAlphaIntegral_congr fun s _ ↦ by ring
  rw [hm2_assoc]
  ring

end IteratedExpansions

/-! ### 3. Kernel-Type Reverse Callebaut and Cauchy--Schwarz Inequalities -/

section MainCallebautTheorems

private lemma Icc_subset_of_mem_Ioc {𝕋 : TimeScale} {a b t : ℝ} (ht : t ∈ 𝕋.Ioc a b) :
    𝕋.Icc a t ⊆ 𝕋.Icc a b := fun _ hx ↦
  TimeScale.mem_Icc.mpr
    ⟨(TimeScale.mem_Icc.mp hx).1, (TimeScale.mem_Icc.mp hx).2.1.trans (TimeScale.mem_Ioc.mp ht).2.1,
      (TimeScale.mem_Icc.mp hx).2.2⟩

/-- **Kernel-type reverse Callebaut inequality** (Theorem 3.1): for $a, b \in \mathbb{T}$ with
$a < b$, $t \in (a, b]_{\mathbb{T}}$, $\alpha \in [0, 1]$, $\delta \in [0, 1]$,
$w, f, g \in C([a, b]_{\mathbb{T}}, \mathbb{R})$, and a $\diamond_\alpha$-integrable kernel
$K(t, \cdot) \ge 0$ on $[a, t]_{\mathbb{T}}$,
$$2\beta\Big[\mathcal{I}_K^{\alpha}(|w||f|^2)(t)\,\mathcal{I}_K^{\alpha}(|w||g|^2)(t) -
\bigl(\mathcal{I}_K^{\alpha}(|w||f||g|)(t)\bigr)^2\Big]$$
$$\le \mathcal{I}_K^{\alpha}(|w||f|^2)(t)\,\mathcal{I}_K^{\alpha}(|w||g|^2)(t) -
\mathcal{I}_K^{\alpha}\bigl(|w||f|^{2(1-\delta)}|g|^{2\delta}\bigr)(t)\,
\mathcal{I}_K^{\alpha}\bigl(|w||f|^{2\delta}|g|^{2(1-\delta)}\bigr)(t)$$
$$\le 2\gamma\Big[\mathcal{I}_K^{\alpha}(|w||f|^2)(t)\,\mathcal{I}_K^{\alpha}(|w||g|^2)(t) -
\bigl(\mathcal{I}_K^{\alpha}(|w||f||g|)(t)\bigr)^2\Big].$$ -/
theorem theorem_3_1_kernel_reverse_callebaut {𝕋 : TimeScale} {a b t α δ : ℝ}
    (ht : t ∈ 𝕋.Ioc a b)
    (hα : α ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Icc 0 1)
    {K : ℝ → ℝ → ℝ} (hK_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ K t s)
    (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a b))
    (hf : ContinuousOn f (𝕋.Icc a b)) (hg : ContinuousOn g (𝕋.Icc a b)) :
    2 * reverseYoungLowerWeight δ *
        (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
          kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t -
          (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t) ^ 2) ≤
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
        kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t -
        kernelDiamondAlphaIntegral 𝕋 α a K
            (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) t *
          kernelDiamondAlphaIntegral 𝕋 α a K
            (fun s ↦ |w s| * |f s| ^ (2 * δ) * |g s| ^ (2 * (1 - δ))) t ∧
    kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t -
      kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) t *
        kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (2 * δ) * |g s| ^ (2 * (1 - δ))) t ≤
      2 * reverseYoungUpperWeight δ *
        (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
          kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t -
          (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t) ^ 2) := by
  have hsub : 𝕋.Icc a t ⊆ 𝕋.Icc a b := Icc_subset_of_mem_Ioc ht
  have hw_t : ContinuousOn w (𝕋.Icc a t) := hw.mono hsub
  have hf_t : ContinuousOn f (𝕋.Icc a t) := hf.mono hsub
  have hg_t : ContinuousOn g (𝕋.Icc a t) := hg.mono hsub
  have hΩ_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ kernelWeight K w t s := fun s hs ↦
    mul_nonneg (hK_nonneg s hs) (abs_nonneg _)
  have hpt : ∀ r ∈ 𝕋.Icc a t, ∀ s ∈ 𝕋.Icc a t,
      reverseYoungLowerWeight δ * callebautSqTerm K w f g t r s ≤
        callebautMidTerm K w f g δ t r s ∧
      callebautMidTerm K w f g δ t r s ≤
        reverseYoungUpperWeight δ * callebautSqTerm K w f g t r s := by
    intro r hr s hs
    have hΩsr : 0 ≤ kernelWeight K w t s * kernelWeight K w t r :=
      mul_nonneg (hΩ_nonneg s hs) (hΩ_nonneg r hr)
    obtain ⟨hlo, hhi⟩ := callebaut_pointwise_sandwich f g hδ s r
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hlo hΩsr
      dsimp only [callebautSqTerm, callebautMidTerm]
      linarith
    · have := mul_le_mul_of_nonneg_left hhi hΩsr
      dsimp only [callebautSqTerm, callebautMidTerm]
      linarith
  have hinner_le : ∀ r ∈ 𝕋.Icc a t,
      reverseYoungLowerWeight δ *
        𝕋.diamondAlphaIntegral α a t (callebautSqTerm K w f g t r) ≤
        𝕋.diamondAlphaIntegral α a t (callebautMidTerm K w f g δ t r) ∧
      𝕋.diamondAlphaIntegral α a t (callebautMidTerm K w f g δ t r) ≤
        reverseYoungUpperWeight δ *
          𝕋.diamondAlphaIntegral α a t (callebautSqTerm K w f g t r) := by
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [← 𝕋.diamondAlphaIntegral_const_mul]
      exact 𝕋.diamondAlphaIntegral_mono hα
        ((callebautSqTerm_integrableOn_s hK_int hw_t hf_t hg_t r).const_mul _)
        (callebautMidTerm_integrableOn_s hK_int hw_t hf_t hg_t hδ r)
        fun s hs ↦ (hpt r hr s hs).1
    · rw [← 𝕋.diamondAlphaIntegral_const_mul]
      exact 𝕋.diamondAlphaIntegral_mono hα
        (callebautMidTerm_integrableOn_s hK_int hw_t hf_t hg_t hδ r)
        ((callebautSqTerm_integrableOn_s hK_int hw_t hf_t hg_t r).const_mul _)
        fun s hs ↦ (hpt r hr s hs).2
  have houter_lo :
      reverseYoungLowerWeight δ *
        𝕋.diamondAlphaIntegral α a t
          (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautSqTerm K w f g t r)) ≤
      𝕋.diamondAlphaIntegral α a t
        (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautMidTerm K w f g δ t r)) := by
    rw [← 𝕋.diamondAlphaIntegral_const_mul]
    exact 𝕋.diamondAlphaIntegral_mono hα
      ((callebautSqTerm_integrableOn_r hK_int hw_t hf_t hg_t).const_mul _)
      (callebautMidTerm_integrableOn_r hK_int hw_t hf_t hg_t hδ)
      fun r hr ↦ (hinner_le r hr).1
  have houter_hi :
      𝕋.diamondAlphaIntegral α a t
        (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautMidTerm K w f g δ t r)) ≤
      reverseYoungUpperWeight δ *
        𝕋.diamondAlphaIntegral α a t
          (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautSqTerm K w f g t r)) := by
    rw [← 𝕋.diamondAlphaIntegral_const_mul]
    exact 𝕋.diamondAlphaIntegral_mono hα
      (callebautMidTerm_integrableOn_r hK_int hw_t hf_t hg_t hδ)
      ((callebautSqTerm_integrableOn_r hK_int hw_t hf_t hg_t).const_mul _)
      fun r hr ↦ (hinner_le r hr).2
  rw [double_integral_square_term hK_int hw_t hf_t hg_t,
    double_integral_middle_term hK_int hw_t hf_t hg_t hδ] at houter_lo houter_hi
  exact ⟨by linarith, by linarith⟩

/-- **Bounded kernel-type reverse Callebaut inequality** (Theorem 3.4): under the hypotheses of
`theorem_3_1_kernel_reverse_callebaut`, if $0 < m \le |f(s)| / |g(s)| \le M$ on
$[a, t]_{\mathbb{T}}$, then for $\delta \in [0, 1]$,
$$\mathcal{I}_K^{\alpha}(|w||f|^2)(t)\,\mathcal{I}_K^{\alpha}(|w||g|^2)(t) -
\mathcal{I}_K^{\alpha}\bigl(|w||f|^{2(1-\delta)}|g|^{2\delta}\bigr)(t)\,
\mathcal{I}_K^{\alpha}\bigl(|w||f|^{2\delta}|g|^{2(1-\delta)}\bigr)(t)
\le \gamma (M - m)^2 \Big[\mathcal{I}_K^{\alpha}(|w||g|^2)(t)\Big]^2.$$ -/
theorem theorem_3_4_bounded_kernel_reverse_callebaut {𝕋 : TimeScale} {a b t α δ m M : ℝ}
    (ht : t ∈ 𝕋.Ioc a b)
    (hα : α ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Icc 0 1)
    {K : ℝ → ℝ → ℝ} (hK_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ K t s)
    (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a b))
    (hf : ContinuousOn f (𝕋.Icc a b)) (hg : ContinuousOn g (𝕋.Icc a b))
    (hm : 0 < m) (hquot : ∀ s ∈ 𝕋.Icc a t, m ≤ |f s| / |g s| ∧ |f s| / |g s| ≤ M) :
    kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t -
      kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) t *
        kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (2 * δ) * |g s| ^ (2 * (1 - δ))) t ≤
      reverseYoungUpperWeight δ * (M - m) ^ 2 *
        (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t) ^ 2 := by
  have hsub : 𝕋.Icc a t ⊆ 𝕋.Icc a b := Icc_subset_of_mem_Ioc ht
  have hw_t : ContinuousOn w (𝕋.Icc a t) := hw.mono hsub
  have hf_t : ContinuousOn f (𝕋.Icc a t) := hf.mono hsub
  have hg_t : ContinuousOn g (𝕋.Icc a t) := hg.mono hsub
  have hIg2 := diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw_t (hg_t.abs.pow 2)
  have hrhs_int_s : ∀ r : ℝ, 𝕋.DiamondAlphaIntegrableOn a t (callebautRhsTerm K w g t r) := by
    intro r
    have heq : callebautRhsTerm K w g t r = fun s ↦
        (kernelWeight K w t s * |g s| ^ 2) * (kernelWeight K w t r * |g r| ^ 2) := by
      ext s; dsimp only [callebautRhsTerm]; ring
    rw [heq]
    exact hIg2.mul_const _
  have hrhs_int_r : 𝕋.DiamondAlphaIntegrableOn a t
      (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautRhsTerm K w g t r)) := by
    have heq : (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautRhsTerm K w g t r)) = fun r ↦
        (kernelWeight K w t r * |g r| ^ 2) *
          kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t := by
      ext r
      have hsplit : callebautRhsTerm K w g t r = fun s ↦
          (kernelWeight K w t s * |g s| ^ 2) * (kernelWeight K w t r * |g r| ^ 2) := by
        ext s; dsimp only [callebautRhsTerm]; ring
      rw [hsplit, 𝕋.diamondAlphaIntegral_mul_const, ← kernelDiamondAlphaIntegral_abs_mul_eq,
        mul_comm]
    rw [heq]
    exact hIg2.mul_const _
  have hΩ_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ kernelWeight K w t s := fun s hs ↦
    mul_nonneg (hK_nonneg s hs) (abs_nonneg _)
  let C : ℝ := reverseYoungUpperWeight δ * (M - m) ^ 2
  have hinner : ∀ r ∈ 𝕋.Icc a t,
      𝕋.diamondAlphaIntegral α a t (callebautMidTerm K w f g δ t r) ≤
        C * 𝕋.diamondAlphaIntegral α a t (callebautRhsTerm K w g t r) := by
    intro r hr
    rw [← 𝕋.diamondAlphaIntegral_const_mul]
    refine 𝕋.diamondAlphaIntegral_mono hα
      (callebautMidTerm_integrableOn_s hK_int hw_t hf_t hg_t hδ r)
      ((hrhs_int_s r).const_mul C) fun s hs ↦ ?_
    have hΩsr : 0 ≤ kernelWeight K w t s * kernelWeight K w t r :=
      mul_nonneg (hΩ_nonneg s hs) (hΩ_nonneg r hr)
    have hb := callebaut_bounded_pointwise hm hδ (hquot s hs).1 (hquot s hs).2
      (hquot r hr).1 (hquot r hr).2
    have hmul := mul_le_mul_of_nonneg_left hb hΩsr
    dsimp only [callebautMidTerm, callebautRhsTerm, C]
    linarith
  have houter :
      𝕋.diamondAlphaIntegral α a t
        (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautMidTerm K w f g δ t r)) ≤
      C * 𝕋.diamondAlphaIntegral α a t
        (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautRhsTerm K w g t r)) := by
    rw [← 𝕋.diamondAlphaIntegral_const_mul]
    exact 𝕋.diamondAlphaIntegral_mono hα
      (callebautMidTerm_integrableOn_r hK_int hw_t hf_t hg_t hδ)
      (hrhs_int_r.const_mul C) hinner
  rw [double_integral_middle_term hK_int hw_t hf_t hg_t hδ] at houter
  have hrhs_eval : 𝕋.diamondAlphaIntegral α a t
        (fun r ↦ 𝕋.diamondAlphaIntegral α a t (callebautRhsTerm K w g t r)) =
      (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t) ^ 2 := by
    rw [sq]
    exact iterated_kernelWeight_product 𝕋 α a t K w (fun s ↦ |g s| ^ 2) (fun r ↦ |g r| ^ 2)
  rw [hrhs_eval] at houter
  exact houter

/-- **Kernel-type reverse Cauchy--Schwarz inequality** (Corollary 3.6): specializing
`theorem_3_4_bounded_kernel_reverse_callebaut` to $\delta = 1 / 2$ yields
$$\mathcal{I}_K^{\alpha}(|w||f|^2)(t)\,\mathcal{I}_K^{\alpha}(|w||g|^2)(t) -
\Big[\mathcal{I}_K^{\alpha}(|w||f||g|)(t)\Big]^2
\le \frac{1}{2} (M - m)^2 \Big[\mathcal{I}_K^{\alpha}(|w||g|^2)(t)\Big]^2.$$ -/
theorem corollary_3_6_kernel_reverse_cauchy_schwarz {𝕋 : TimeScale} {a b t α m M : ℝ}
    (ht : t ∈ 𝕋.Ioc a b)
    (hα : α ∈ Set.Icc 0 1)
    {K : ℝ → ℝ → ℝ} (hK_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ K t s)
    (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a b))
    (hf : ContinuousOn f (𝕋.Icc a b)) (hg : ContinuousOn g (𝕋.Icc a b))
    (hm : 0 < m) (hquot : ∀ s ∈ 𝕋.Icc a t, m ≤ |f s| / |g s| ∧ |f s| / |g s| ≤ M) :
    kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t *
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t -
      (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t) ^ 2 ≤
      (1 / 2 : ℝ) * (M - m) ^ 2 *
        (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t) ^ 2 := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hthm := theorem_3_4_bounded_kernel_reverse_callebaut ht hα hhalf
    hK_nonneg hK_int hw hf hg hm hquot
  have hγ : reverseYoungUpperWeight (1 / 2 : ℝ) = 1 / 2 := by
    rw [reverseYoungUpperWeight_def]
    norm_num
  have h1 : kernelDiamondAlphaIntegral 𝕋 α a K
      (fun s ↦ |w s| * |f s| ^ (2 * (1 - (1 / 2 : ℝ))) * |g s| ^ (2 * (1 / 2 : ℝ))) t =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t := by
    refine kernelDiamondAlphaIntegral_congr fun s _ ↦ ?_
    have he1 : (2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
    have he2 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [he1, he2, rpow_one, rpow_one]
  have h2 : kernelDiamondAlphaIntegral 𝕋 α a K
      (fun s ↦ |w s| * |f s| ^ (2 * (1 / 2 : ℝ)) * |g s| ^ (2 * (1 - (1 / 2 : ℝ)))) t =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t := by
    refine kernelDiamondAlphaIntegral_congr fun s _ ↦ ?_
    have he1 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    have he2 : (2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
    rw [he1, he2, rpow_one, rpow_one]
  rw [hγ, h1, h2, ← sq] at hthm
  exact hthm

/-- Unit-kernel specialization ($K(t, s) = 1$, $t = b$; Remark 3.2): classical
diamond-$\alpha$ reverse Callebaut inequality on $[a, b]_{\mathbb{T}}$. -/
theorem diamondAlpha_reverse_callebaut_unit_kernel {𝕋 : TimeScale} {a b α δ : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a < b)
    (hα : α ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Icc 0 1)
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a b))
    (hf : ContinuousOn f (𝕋.Icc a b)) (hg : ContinuousOn g (𝕋.Icc a b)) :
    2 * reverseYoungLowerWeight δ *
        (𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |f s| ^ 2) *
          𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |g s| ^ 2) -
          (𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |f s| * |g s|)) ^ 2) ≤
      𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |f s| ^ 2) *
        𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |g s| ^ 2) -
        𝕋.diamondAlphaIntegral α a b
            (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) *
          𝕋.diamondAlphaIntegral α a b
            (fun s ↦ |w s| * |f s| ^ (2 * δ) * |g s| ^ (2 * (1 - δ))) ∧
    𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |f s| ^ 2) *
      𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |g s| ^ 2) -
      𝕋.diamondAlphaIntegral α a b
          (fun s ↦ |w s| * |f s| ^ (2 * (1 - δ)) * |g s| ^ (2 * δ)) *
        𝕋.diamondAlphaIntegral α a b
          (fun s ↦ |w s| * |f s| ^ (2 * δ) * |g s| ^ (2 * (1 - δ))) ≤
      2 * reverseYoungUpperWeight δ *
        (𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |f s| ^ 2) *
          𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |g s| ^ 2) -
          (𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |f s| * |g s|)) ^ 2) := by
  have hK_int : 𝕋.DiamondAlphaIntegrableOn a b (fun _ ↦ (1 : ℝ)) :=
    𝕋.continuousOn_diamondAlphaIntegrableOn ha hb continuousOn_const
  have hthm := theorem_3_1_kernel_reverse_callebaut (K := fun _ _ ↦ 1)
    (TimeScale.mem_Ioc.mpr ⟨hab, le_rfl, hb⟩) hα hδ
    (fun _ _ ↦ zero_le_one) hK_int hw hf hg
  simpa only [kernelDiamondAlphaIntegral_one_kernel] using hthm

end MainCallebautTheorems

end Papers.arxiv_2607_22670
