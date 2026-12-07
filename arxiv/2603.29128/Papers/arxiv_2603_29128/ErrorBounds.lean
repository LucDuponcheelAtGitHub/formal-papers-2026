module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Xufeng Cai, Jelena Diakonikolas,
   "Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities", arXiv:2603.29128
   (v1), https://arxiv.org/abs/2603.29128. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29128.ProximalGap
public import Papers.arxiv_2603_29128.AdaptiveStepSize

/-!
# Merit Decomposition and One-Step Error Bounds for ADUCA

Formalization of the merit function decomposition `(4.1)`, full-space proximal characterization
of `ADUCA` iterates, Lemma 4.1 (operator-extrapolation telescoping identity), and Lemma 4.2
(proximal update merit bound) (`arXiv:2603.29128v1`, Section 4).

## Main declarations

- `Papers.arxiv_2603_29128.meritPart1`, `Papers.arxiv_2603_29128.meritPart2`,
  `Papers.arxiv_2603_29128.meritFunc_eq_add_parts`,
  `Papers.arxiv_2603_29128.aducaU_eq_proxLinearStep_concatDiag`,
  `Papers.arxiv_2603_29128.aducaU_ne_top`: merit decomposition `(4.1)` and full-space proximal
  characterization of `ADUCA` iterates.
- `Papers.arxiv_2603_29128.lemma_op_correction`,
  `Papers.arxiv_2603_29128.lemma_update_merit_error`: Lemma 4.1 and Lemma 4.2.

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- `Eq. (4.1)` (`main.tex:893-898`): `meritPart1`, `meritPart2`,
  `meritFunc_eq_add_parts`, `aducaU_eq_proxLinearStep_concatDiag`, `aducaU_ne_top`.
- Lemma 4.1 (`main.tex:904-915`): `lemma_op_correction`.
- Lemma 4.2 (`main.tex:920-982`): `lemma_update_merit_error`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Merit Function Decomposition `(4.1)` and Full-Space Proximal Characterization -/

/-- Operator-extrapolation error component of the merit function (`main.tex:896`):
$h_k^{(1)}(\mathbf{u}) := a_k \langle \mathbf{F}(\mathbf{u}_k) - \overline{\mathbf{F}}_k,
\mathbf{u}_k - \mathbf{u} \rangle$. -/
def meritPart1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (a : ℝ) (fBar uIter u : E) : ℝ :=
  a * ⟪F uIter - fBar, uIter - u⟫_ℝ

theorem meritPart1_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (a : ℝ) (fBar uIter u : E) :
    meritPart1 F a fBar uIter u = a * ⟪F uIter - fBar, uIter - u⟫_ℝ := by rfl

/-- Proximal-update component of the merit function (`main.tex:897`):
$h_k^{(2)}(\mathbf{u}) :=
a_k (\langle \overline{\mathbf{F}}_k, \mathbf{u}_k - \mathbf{u} \rangle +
g(\mathbf{u}_k) - g(\mathbf{u}))$. -/
def meritPart2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → EReal) (a : ℝ) (fBar uIter u : E) : ℝ :=
  a * (⟪fBar, uIter - u⟫_ℝ + (g uIter).toReal - (g u).toReal)

theorem meritPart2_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → EReal) (a : ℝ) (fBar uIter u : E) :
    meritPart2 g a fBar uIter u =
      a * (⟪fBar, uIter - u⟫_ℝ + (g uIter).toReal - (g u).toReal) := by rfl

/-- Merit decomposition (`Eq. (4.1)`, `main.tex:894`):
$h_k(\mathbf{u}) = h_k^{(1)}(\mathbf{u}) + h_k^{(2)}(\mathbf{u})$. -/
theorem meritFunc_eq_add_parts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (g : E → EReal) (a : ℝ) (fBar uIter u : E) :
    meritFunc F g a uIter u = meritPart1 F a fBar uIter u + meritPart2 g a fBar uIter u := by
  rw [meritFunc_def, meritPart1_def, meritPart2_def, inner_sub_left]
  ring

/-- Unified full-space proximal characterization of the `ADUCA` iterates (`Eq. (3.3)`,
`main.tex:780, 805`): for all $k \ge 0$, $\mathbf{u}_{k+1}$ coincides with the full-space
`proxLinearStep` with metric $\boldsymbol{\Lambda}$, step size $a_k$, linearized vector
$\overline{\mathbf{F}}_k$, and prox-center $\mathbf{v}_k$. -/
theorem aducaU_eq_proxLinearStep_concatDiag {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {β ρ μ : ℝ}
    {u₀ : TotalVec d} {a : ℕ → ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) (ha : ∀ k, 0 < a k) (k : ℕ) :
    aducaU lam F gBlock β ρ μ u₀ a (k + 1) =
      proxLinearStep (concatDiag lam) (a k) (aducaFbar lam F gBlock β ρ μ u₀ a k)
        (blockSumEReal gBlock) (aducaV lam F gBlock β ρ μ u₀ a k) := by
  rcases k with _ | n
  · simp
  · rw [aducaU_add_two, ← proxLinearStep_concatDiag_eq_blockReassemble hg (ha (n + 1))]

/-- Every positive-index `ADUCA` iterate $\mathbf{u}_{k+1}$ ($k \ge 0$) belongs to the effective
domain $\mathrm{dom}(g)$. -/
theorem aducaU_ne_top {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {β ρ μ : ℝ}
    {u₀ : TotalVec d} {a : ℕ → ℝ}
    (hg : BlockStronglyConvexReg lam gBlock μ) (ha : ∀ k, 0 < a k) (k : ℕ) :
    blockSumEReal gBlock (aducaU lam F gBlock β ρ μ u₀ a (k + 1)) ≠ ⊤ := by
  rw [aducaU_eq_proxLinearStep_concatDiag hg ha k]
  exact proxLinearStep_ne_top (posDef_concatDiag hg.posDiag) (ha k) _
    (isProper_blockSumEReal hg) (convex_epigraph_blockSumEReal hg) (lsc_blockSumEReal hg) _

/-! ### Lemma 4.1 (Operator-Extrapolation Telescoping Identity) -/

/-- **Lemma 4.1** (`main.tex:904-915`):
decomposition of $h_k^{(1)}(\mathbf{u})$ into two telescoping inner products and a one-step
increment inner product. -/
theorem lemma_op_correction {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal} {β ρ μ : ℝ}
    {u₀ : TotalVec d} {a : ℕ → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (ha : a k ≠ 0) (u : TotalVec d) :
    meritPart1 F (a k) (aducaFbar lam F gBlock β ρ μ u₀ a k)
      (aducaU lam F gBlock β ρ μ u₀ a k) u =
      a k * ⟪F (aducaU lam F gBlock β ρ μ u₀ a k) -
          aducaFtilde lam F gBlock β ρ μ u₀ a k,
        aducaU lam F gBlock β ρ μ u₀ a (k + 1) - u⟫_ℝ -
      a (k - 1) * aducaOmega ρ β μ (a (k - 1)) *
        ⟪F (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) -
          aducaFtilde lam F gBlock β ρ μ u₀ a (k - 1),
        aducaU lam F gBlock β ρ μ u₀ a k - u⟫_ℝ +
      a k * ⟪F (aducaU lam F gBlock β ρ μ u₀ a k) -
          aducaFtilde lam F gBlock β ρ μ u₀ a k,
        aducaU lam F gBlock β ρ μ u₀ a k - aducaU lam F gBlock β ρ μ u₀ a (k + 1)⟫_ℝ := by
  rw [meritPart1_def, aducaFbar_of_pos lam F gBlock β ρ μ u₀ a (by omega)]
  set dk := F (aducaU lam F gBlock β ρ μ u₀ a k) - aducaFtilde lam F gBlock β ρ μ u₀ a k
  set dprev := F (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) -
    aducaFtilde lam F gBlock β ρ μ u₀ a (k - 1)
  set uk := aducaU lam F gBlock β ρ μ u₀ a k
  set uk1 := aducaU lam F gBlock β ρ μ u₀ a (k + 1)
  set c := (a (k - 1) * aducaOmega ρ β μ (a (k - 1))) / a k
  rw [show F uk - (aducaFtilde lam F gBlock β ρ μ u₀ a k + c • dprev) = dk - c • dprev by
    simp only [dk]; abel, inner_sub_left, real_inner_smul_left,
    show ⟪dk, uk - u⟫_ℝ = ⟪dk, uk1 - u⟫_ℝ + ⟪dk, uk - uk1⟫_ℝ by
      rw [← inner_add_right]; congr 1; abel]
  have hmul : a k * c = a (k - 1) * aducaOmega ρ β μ (a (k - 1)) := mul_div_cancel₀ _ ha
  linear_combination -⟪dprev, uk - u⟫_ℝ * hmul

/-! ### Lemma 4.2 (Proximal Update Merit Bound) -/

/-- **Lemma 4.2** (`main.tex:920-982`):
upper bound on $h_k^{(2)}(\mathbf{u})$ combining the proximal three-point inequalities at
steps $k$ and $k - 1$, affine-combination Mahalanobis norm identities, the strong-convexity
step-size cap, and reverse Young's inequality. -/
theorem lemma_update_merit_error {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ τ μ aPrev : ℝ} {L hatL a : ℕ → ℝ} {u₀ u : TotalVec d} {k : ℕ}
    (hp : ValidHyperparams β γ ρ) (hg : BlockStronglyConvexReg lam gBlock μ)
    (hStep : CompleteStepSizeCond β γ ρ τ μ aPrev L hatL a)
    (hk : 1 ≤ k) (hu : blockSumEReal gBlock u ≠ ⊤) :
    meritPart2 (blockSumEReal gBlock) (a k) (aducaFbar lam F gBlock β ρ μ u₀ a k)
      (aducaU lam F gBlock β ρ μ u₀ a k) u ≤
      (1 / (2 * (1 - β))) *
        ((1 + β * μ * a k) *
            Matrix.weightedNorm (concatDiag lam)
              (u - aducaV lam F gBlock β ρ μ u₀ a k) ^ 2 -
          (1 + μ * a k) *
            Matrix.weightedNorm (concatDiag lam)
              (u - aducaV lam F gBlock β ρ μ u₀ a (k + 1)) ^ 2) +
      (γ * β ^ 2 * (1 + β) / (2 * (1 + β ^ 2))) *
        (aducaOmega ρ β μ (a (k - 1)) *
            Matrix.weightedNorm (concatDiag lam)
              (aducaU lam F gBlock β ρ μ u₀ a k -
                aducaV lam F gBlock β ρ μ u₀ a (k - 1)) ^ 2 -
          Matrix.weightedNorm (concatDiag lam)
            (aducaU lam F gBlock β ρ μ u₀ a (k + 1) -
              aducaV lam F gBlock β ρ μ u₀ a k) ^ 2) +
      a k * ⟪aducaFbar lam F gBlock β ρ μ u₀ a k -
          aducaFbar lam F gBlock β ρ μ u₀ a (k - 1),
        aducaU lam F gBlock β ρ μ u₀ a k -
          aducaU lam F gBlock β ρ μ u₀ a (k + 1)⟫_ℝ -
      (γ * aducaOmega ρ β μ (a (k - 1)) * (1 + β) /
          (2 * (1 + aducaOmega ρ β μ (a (k - 1))) * (1 + β ^ 2)) +
        a k * (1 + β * μ * a (k - 1)) / (2 * β * a (k - 1))) *
        Matrix.weightedNorm (concatDiag lam)
          (aducaU lam F gBlock β ρ μ u₀ a (k + 1) -
            aducaU lam F gBlock β ρ μ u₀ a k) ^ 2 := by
  have ha := hStep.a_pos; have hak := ha k; have hak1 := ha (k - 1)
  have hβ := hp.beta_pos; have h1β := hp.one_sub_beta_pos; have hγ := hp.gamma_pos
  have hμ := hg.mu_nonneg
  have hM_psd : (concatDiag lam).PosSemidef := (posDef_concatDiag hg.posDiag).posSemidef
  set M := concatDiag lam; set g := blockSumEReal gBlock
  set uk := aducaU lam F gBlock β ρ μ u₀ a k; set uk1 := aducaU lam F gBlock β ρ μ u₀ a (k + 1)
  set vk := aducaV lam F gBlock β ρ μ u₀ a k; set vk1 := aducaV lam F gBlock β ρ μ u₀ a (k + 1)
  set vk_1 := aducaV lam F gBlock β ρ μ u₀ a (k - 1)
  set fbk := aducaFbar lam F gBlock β ρ μ u₀ a k
  set fbk_1 := aducaFbar lam F gBlock β ρ μ u₀ a (k - 1)
  set ω := aducaOmega ρ β μ (a (k - 1)); have hω : 0 < ω := aducaOmega_pos hp hμ hak1
  rw [meritPart2_def]
  have hdiv : (a k / a (k - 1)) * a (k - 1) = a k := div_mul_cancel₀ _ hak1.ne'
  set Nu_vk := Matrix.weightedNorm M (u - vk) ^ 2
  set Nu_vk1 := Matrix.weightedNorm M (u - vk1) ^ 2
  set Nuk1_u := Matrix.weightedNorm M (uk1 - u) ^ 2
  set Nuk1_vk := Matrix.weightedNorm M (uk1 - vk) ^ 2
  set Nuk1_vk_1 := Matrix.weightedNorm M (uk1 - vk_1) ^ 2
  set Nuk_vk_1 := Matrix.weightedNorm M (uk - vk_1) ^ 2
  set Nuk1_uk := Matrix.weightedNorm M (uk1 - uk) ^ 2
  have hT1 : a k * (⟪fbk, uk1 - u⟫_ℝ + (g uk1).toReal - (g u).toReal) ≤
      (1 / 2) * Nu_vk - (1 / 2) * Nuk1_vk - ((a k * μ + 1) / 2) * Nuk1_u := by
    have h3 := proxLinearStep_concatDiag_three_point hg hak fbk vk u hu
    dsimp only at h3; rw [← aducaU_eq_proxLinearStep_concatDiag hg ha k] at h3
    rwa [← neg_sub uk1 u, Matrix.weightedNorm_neg] at h3
  have hT2 : a k * (⟪fbk_1, uk - uk1⟫_ℝ + (g uk).toReal - (g uk1).toReal) ≤
      (a k / (2 * a (k - 1))) * (Nuk1_vk_1 - Nuk_vk_1 - (a (k - 1) * μ + 1) * Nuk1_uk) := by
    have h3 :=
      proxLinearStep_concatDiag_three_point hg hak1 fbk_1 vk_1 uk1 (aducaU_ne_top hg ha k)
    dsimp only at h3
    rw [← aducaU_eq_proxLinearStep_concatDiag hg ha (k - 1), show (k - 1) + 1 = k by omega] at h3
    have hm := mul_le_mul_of_nonneg_left h3 (div_pos hak hak1).le
    rw [← mul_assoc, hdiv] at hm
    linarith [show (a k / a (k - 1)) * ((1 / 2) * Nuk1_vk_1 - (1 / 2) * Nuk_vk_1 -
        ((a (k - 1) * μ + 1) / 2) * Nuk1_uk) =
        (a k / (2 * a (k - 1))) * (Nuk1_vk_1 - Nuk_vk_1 - (a (k - 1) * μ + 1) * Nuk1_uk) by ring]
  have haff1 : Nuk1_u = (1 / (1 - β)) * Nu_vk1 - (β / (1 - β)) * Nu_vk + β * Nuk1_vk := by
    have hc := weightedNorm_sq_affine_comb hM_psd (u - uk1) (u - vk) (1 - β)
    rw [← show u - vk1 = (1 - β) • (u - uk1) + (1 - (1 - β)) • (u - vk) by
        simp only [vk1, aducaV_succ, uk1, vk]; module,
      show 1 - (1 - β) = β by ring, ← neg_sub uk1 u, Matrix.weightedNorm_neg,
      show -(uk1 - u) - (u - vk) = -(uk1 - vk) by abel, Matrix.weightedNorm_neg] at hc
    field_simp [h1β.ne'] at hc ⊢; linarith
  have hvk_eq : vk = (1 - β) • uk + β • vk_1 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => dsimp only [vk]; rw [hk_eq, aducaV_succ, ← hk_eq]
  have haff2 : Nuk1_vk_1 =
      (1 / β) * Nuk1_vk - ((1 - β) / β) * Nuk1_uk + (1 - β) * Nuk_vk_1 := by
    have hc := weightedNorm_sq_affine_comb hM_psd (uk1 - vk_1) (uk1 - uk) β
    rw [← show uk1 - vk = β • (uk1 - vk_1) + (1 - β) • (uk1 - uk) by rw [hvk_eq]; module,
      show (uk1 - vk_1) - (uk1 - uk) = uk - vk_1 by abel] at hc
    field_simp [hβ.ne'] at hc ⊢; linarith
  have hcoeff_vk : a k / (2 * β * a (k - 1)) - (1 + β + β * μ * a k) / 2 ≤
      -(γ * (1 + β) / 2) := by
    have hlin := hStep.le_gamma_linear hk
    have hdiv2 : a k / (2 * β * a (k - 1)) ≤ (1 - γ) * (1 + β + β * μ * a k) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith [show 0 ≤ γ * β * μ * a k by positivity]
  have hbnd2 : ω / ((1 + β ^ 2) * (1 + ω)) * Nuk1_uk +
      (β ^ 2 / (1 + β ^ 2)) * (Nuk1_vk - ω * Nuk_vk_1) ≤ Nuk1_vk := by
    have hry := weightedNorm_sq_add_ge_reverse_young hM_psd (uk1 - uk) (β • (uk - vk_1)) hω
    rw [← show uk1 - vk = (uk1 - uk) + β • (uk - vk_1) by rw [hvk_eq]; module,
      Matrix.weightedNorm_smul, mul_pow, sq_abs] at hry
    have h1β2 : (0 : ℝ) < 1 + β ^ 2 := by positivity
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hry (inv_nonneg.mpr h1β2.le))
      (le_refl ((β ^ 2 / (1 + β ^ 2)) * Nuk1_vk))
    rw [show (1 + β ^ 2)⁻¹ * (ω / (1 + ω) * Nuk1_uk - ω * (β ^ 2 * Nuk_vk_1)) +
        (β ^ 2 / (1 + β ^ 2)) * Nuk1_vk = ω / ((1 + β ^ 2) * (1 + ω)) * Nuk1_uk +
          (β ^ 2 / (1 + β ^ 2)) * (Nuk1_vk - ω * Nuk_vk_1) by
        field_simp [h1β2.ne', (by linarith : 1 + ω ≠ 0)]; ring,
      show (1 + β ^ 2)⁻¹ * Nuk1_vk + (β ^ 2 / (1 + β ^ 2)) * Nuk1_vk = Nuk1_vk by
        field_simp [h1β2.ne']] at hcomb
    exact hcomb
  have hbnd3 : -(γ * (1 + β) / 2) * Nuk1_vk ≤
      (γ * β ^ 2 * (1 + β) / (2 * (1 + β ^ 2))) * (ω * Nuk_vk_1 - Nuk1_vk) -
        (γ * ω * (1 + β) / (2 * (1 + ω) * (1 + β ^ 2))) * Nuk1_uk := by
    have hm := mul_le_mul_of_nonneg_left hbnd2 (by positivity : 0 ≤ γ * (1 + β) / 2)
    rw [show (γ * (1 + β) / 2) * (ω / ((1 + β ^ 2) * (1 + ω)) * Nuk1_uk +
        (β ^ 2 / (1 + β ^ 2)) * (Nuk1_vk - ω * Nuk_vk_1)) =
        (γ * ω * (1 + β) / (2 * (1 + ω) * (1 + β ^ 2))) * Nuk1_uk -
          (γ * β ^ 2 * (1 + β) / (2 * (1 + β ^ 2))) * (ω * Nuk_vk_1 - Nuk1_vk) by
        field_simp [(by positivity : 1 + β ^ 2 ≠ 0), (by linarith : 1 + ω ≠ 0)]; ring] at hm
    linarith
  have hbnd1 : (a k / (2 * β * a (k - 1)) - (1 + β + β * μ * a k) / 2) * Nuk1_vk ≤
      -(γ * (1 + β) / 2) * Nuk1_vk := mul_le_mul_of_nonneg_right hcoeff_vk (sq_nonneg _)
  have hdrop : 0 ≤ (β * a k / (2 * a (k - 1))) * Nuk_vk_1 := by
    have := sq_nonneg (Matrix.weightedNorm M (uk - vk_1)); positivity
  have hident :
      ((1 / 2) * Nu_vk - (1 / 2) * Nuk1_vk - ((a k * μ + 1) / 2) *
          ((1 / (1 - β)) * Nu_vk1 - (β / (1 - β)) * Nu_vk + β * Nuk1_vk)) +
      (a k / (2 * a (k - 1))) * (((1 / β) * Nuk1_vk - ((1 - β) / β) * Nuk1_uk +
          (1 - β) * Nuk_vk_1) - Nuk_vk_1 - (a (k - 1) * μ + 1) * Nuk1_uk) =
      (1 / (2 * (1 - β))) * ((1 + β * μ * a k) * Nu_vk - (1 + μ * a k) * Nu_vk1) +
        (a k / (2 * β * a (k - 1)) - (1 + β + β * μ * a k) / 2) * Nuk1_vk -
        (a k * (1 + β * μ * a (k - 1)) / (2 * β * a (k - 1))) * Nuk1_uk -
        (β * a k / (2 * a (k - 1))) * Nuk_vk_1 := by
    field_simp [h1β.ne', hβ.ne', hak1.ne']; ring
  have hin : ⟪fbk, uk1 - u⟫_ℝ + ⟪fbk_1, uk - uk1⟫_ℝ + ⟪fbk - fbk_1, uk - uk1⟫_ℝ =
      ⟪fbk, uk - u⟫_ℝ := by
    rw [add_assoc, ← inner_add_left fbk_1 (fbk - fbk_1) (uk - uk1), add_sub_cancel,
      ← inner_add_right]; congr 1; abel
  have hsplit : a k * (⟪fbk, uk - u⟫_ℝ + (g uk).toReal - (g u).toReal) =
      a k * (⟪fbk, uk1 - u⟫_ℝ + (g uk1).toReal - (g u).toReal) +
        a k * (⟪fbk_1, uk - uk1⟫_ℝ + (g uk).toReal - (g uk1).toReal) +
        a k * ⟪fbk - fbk_1, uk - uk1⟫_ℝ := by rw [← hin]; ring
  rw [haff1] at hT1; rw [haff2] at hT2; linarith

end Papers.arxiv_2603_29128

end
