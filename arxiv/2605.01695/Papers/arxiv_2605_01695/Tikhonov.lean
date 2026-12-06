module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace
   To, "Relaxation dynamics of the Inertial Winfree model", arXiv:2605.01695,
   https://arxiv.org/abs/2605.01695. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01695.Defs

import Papers.arxiv_2605_01695.Duhamel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Winfree-to-Kuramoto Embedding and Quantitative Tikhonov Theorem (Section 3)

Formalizes Section 3 of `arXiv:2605.01695`:

1. **Winfree-to-$4N$-Kuramoto embedding** (Lemma 3.3): adjoining
   phase-reflected copies $-\theta_i$ and $2N$ stationary oscillators at $0$ embeds any
   $N$-oscillator first-order or second-order inertial Winfree solution into an exact
   $4N$-oscillator Kuramoto solution with coupling $\tilde{\kappa} = 2\kappa$.
2. **Quantitative higher-order Tikhonov theorem** (Proposition 3.5):
   explicit small-$m$ convergence bounds in $C^0[0, \infty)$ (Part 1), $C^1(0, \infty)$ (Part 2),
   and $C^\infty(0, \infty)$ (Part 3, proved in `Papers.arxiv_2605_01695.TikhonovHigherDeriv`).
3. **Classical qualitative Tikhonov theorem** (Proposition 3.1):
   uniform convergence on compact intervals $[0, T]$ for phases and $[T_1, T_2]$ ($0 < T_1 < T_2$)
   for velocities as $m \to 0^+$.

## Main declarations

* `Papers.arxiv_2605_01695.kuramotoField`,
  `Papers.arxiv_2605_01695.IsFirstOrderKuramotoSol`,
  `Papers.arxiv_2605_01695.IsInertialKuramotoSol`: canonical first-order and second-order
  Kuramoto systems on `Fin M → ℝ`.
* `Papers.arxiv_2605_01695.embedWinfreeToKuramoto`,
  `Papers.arxiv_2605_01695.embedWinfreeFreqs`: the $4N$-embedding map
  $(\Theta, -\Theta, \mathbf{0}_{2N})$.
* `Papers.arxiv_2605_01695.winfree_embeds_into_kuramoto_inertial`,
  `Papers.arxiv_2605_01695.winfree_embeds_into_kuramoto_firstOrder`: Lemma 3.3.
* `Papers.arxiv_2605_01695.tikhonov_phase_bound`,
  `Papers.arxiv_2605_01695.tikhonov_vel_bound`: Proposition 3.5
  (Parts 1–2; Part 3 `tikhonov_higher_deriv_bound` is proved in
  `Papers.arxiv_2605_01695.TikhonovHigherDeriv`; see `README.md#formalization-notes`
  regarding the leading constant in Parts 1–2).
* `Papers.arxiv_2605_01695.classical_tikhonov_convergence`: Proposition 3.1.

## Source correspondence

* `main_v2.tex` (`arXiv:2605.01695`, Section 3):
  - Proposition 3.1: `classical_tikhonov_convergence`.
  - Eqs. (19)–(20), Lemma 3.3:
    `kuramotoField`, `embedWinfreeToKuramoto`, `winfree_embeds_into_kuramoto_inertial`,
    `winfree_embeds_into_kuramoto_firstOrder`.
  - Proposition 3.5 (Parts 1–2): `tikhonov_phase_bound`,
    `tikhonov_vel_bound` (Part 3 `tikhonov_higher_deriv_bound` is in `TikhonovHigherDeriv.lean`).

## Formalization Notes

* In `main_v2.tex`, Proposition 3.5(1) (Eq. (21), line 644) and Proposition 3.5(2)
  (Eq. (22), line 649) state spurious leading factors of $\frac{1}{2}$ on the
  initial-mismatch terms $(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa) e^{4\kappa t}$ and
  $(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa) e^{-t/m}$. The sharp valid bounds proved here
  omit that spurious $\frac{1}{2}$ factor while keeping the exact remaining constants; see
  `README.md#formalization-notes` and `Papers/arxiv_2605_01695/Errata.lean`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2605_01695

/-! ### 1. Winfree-to-$4N$-Kuramoto Embedding (Lemma 3.3) -/

section KuramotoEmbedding

/-- The $M$-oscillator Kuramoto vector field
$K_k(\Phi) = \tilde{\nu}_k + \frac{\tilde{\kappa}}{M} \sum_{l=1}^M \sin(\varphi_l - \varphi_k)$. -/
@[expose] noncomputable def kuramotoField {M : ℕ} (ν : Fin M → ℝ) (κ : ℝ) (φ : Fin M → ℝ) :
    Fin M → ℝ :=
  fun k ↦ ν k + (κ / (M : ℝ)) * ∑ l : Fin M, Real.sin (φ l - φ k)

theorem kuramotoField_apply {M : ℕ} (ν : Fin M → ℝ) (κ : ℝ) (φ : Fin M → ℝ) (k : Fin M) :
    kuramotoField ν κ φ k = ν k + (κ / (M : ℝ)) * ∑ l : Fin M, Real.sin (φ l - φ k) := rfl

/-- Global solution predicate for the first-order Kuramoto model (Eq. (20)). -/
@[expose] def IsFirstOrderKuramotoSol {M : ℕ} (ν : Fin M → ℝ) (κ : ℝ) (φ₀ : Fin M → ℝ)
    (φ : ℝ → Fin M → ℝ) : Prop :=
  φ 0 = φ₀ ∧ ∀ t : ℝ, HasDerivAt φ (kuramotoField ν κ (φ t)) t

/-- Global solution predicate for the second-order inertial Kuramoto model (Eq. (19)). -/
@[expose] def IsInertialKuramotoSol {M : ℕ} (ν : Fin M → ℝ) (κ m : ℝ) (φ₀ ψ₀ : Fin M → ℝ)
    (φ : ℝ → Fin M → ℝ) : Prop :=
  φ 0 = φ₀ ∧ deriv φ 0 = ψ₀ ∧
    ∀ t : ℝ, HasDerivAt φ (deriv φ t) t ∧
      HasDerivAt (deriv φ) (m⁻¹ • (kuramotoField ν κ (φ t) - deriv φ t)) t

/-- The $4N$-oscillator Winfree-to-Kuramoto phase embedding
$\Phi = (\theta_1, \dots, \theta_N, -\theta_1, \dots, -\theta_N, 0, \dots, 0)
\in \mathbb{R}^{4N}$. -/
@[expose] def embedWinfreeToKuramoto {N : ℕ} (θ : Fin N → ℝ) : Fin (4 * N) → ℝ :=
  fun k ↦
    if h1 : k.1 < N then θ ⟨k.1, h1⟩
    else if h2 : k.1 < 2 * N then -θ ⟨k.1 - N, by omega⟩
    else 0

/-- The $4N$-oscillator natural-frequency embedding
$\widetilde{\mathcal{V}} = (\nu_1, \dots, \nu_N, -\nu_1, \dots, -\nu_N, 0, \dots, 0)$. -/
@[expose] def embedWinfreeFreqs {N : ℕ} (ν : Fin N → ℝ) : Fin (4 * N) → ℝ :=
  embedWinfreeToKuramoto ν

@[simp]
theorem embedWinfreeToKuramoto_first {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    embedWinfreeToKuramoto θ ⟨i.1, by omega⟩ = θ i := by
  simp [embedWinfreeToKuramoto, i.2]

@[simp]
theorem embedWinfreeToKuramoto_second {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    embedWinfreeToKuramoto θ ⟨N + i.1, by omega⟩ = -θ i := by
  have h1 : ¬ (N + i.1 < N) := by omega
  have h2 : N + i.1 < 2 * N := by omega
  have hsub : N + i.1 - N = i.1 := by omega
  simp [embedWinfreeToKuramoto, h1, h2, hsub]

@[simp]
theorem embedWinfreeToKuramoto_spectator {N : ℕ} (θ : Fin N → ℝ) (j : Fin (2 * N)) :
    embedWinfreeToKuramoto θ ⟨2 * N + j.1, by omega⟩ = 0 := by
  have h1 : ¬ (2 * N + j.1 < N) := by omega
  have h2 : ¬ (2 * N + j.1 < 2 * N) := by omega
  simp [embedWinfreeToKuramoto, h1, h2]

theorem embedWinfreeToKuramoto_zero {N : ℕ} :
    embedWinfreeToKuramoto (0 : Fin N → ℝ) = 0 := by
  ext k
  dsimp [embedWinfreeToKuramoto]
  split_ifs <;> simp

theorem embedWinfreeToKuramoto_smul {N : ℕ} (c : ℝ) (θ : Fin N → ℝ) :
    embedWinfreeToKuramoto (c • θ) = c • embedWinfreeToKuramoto θ := by
  ext k
  dsimp [embedWinfreeToKuramoto]
  split_ifs <;> simp

theorem embedWinfreeToKuramoto_sub {N : ℕ} (θ₁ θ₂ : Fin N → ℝ) :
    embedWinfreeToKuramoto (θ₁ - θ₂) =
      embedWinfreeToKuramoto θ₁ - embedWinfreeToKuramoto θ₂ := by
  ext k
  dsimp [embedWinfreeToKuramoto]
  split_ifs <;> simp [sub_eq_add_neg, add_comm]

theorem norm_embedWinfreeToKuramoto {N : ℕ} (θ : Fin N → ℝ) :
    ‖embedWinfreeToKuramoto θ‖ = ‖θ‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg θ)]
    intro k
    dsimp [embedWinfreeToKuramoto]
    split_ifs with h1 h2
    · exact norm_le_pi_norm θ ⟨k.1, h1⟩
    · rw [abs_neg]; exact norm_le_pi_norm θ ⟨k.1 - N, by omega⟩
    · simp [norm_nonneg]
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa using norm_le_pi_norm (embedWinfreeToKuramoto θ) ⟨i.1, by omega⟩

private lemma sum_fin_four_mul {N : ℕ} (g : Fin (4 * N) → ℝ) :
    ∑ l : Fin (4 * N), g l =
      (∑ j : Fin N, g ⟨j.1, by omega⟩) +
      (∑ j : Fin N, g ⟨N + j.1, by omega⟩) +
      (∑ r : Fin (2 * N), g ⟨2 * N + r.1, by omega⟩) := by
  have heq : 4 * N = (N + N) + 2 * N := by omega
  let e1 : Fin (N + N) ⊕ Fin (2 * N) ≃ Fin (4 * N) :=
    (finSumFinEquiv).trans (finCongr heq.symm)
  rw [← Equiv.sum_comp e1, Fintype.sum_sum_type]
  refine congr_arg₂ (· + ·) ?_ ?_
  · rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    refine congr_arg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; ext; simp [e1, finSumFinEquiv, finCongr]; omega

/-- Exact vector-field identity for the Winfree-to-$4N$-Kuramoto embedding:
$K_{\widetilde{\mathcal{V}}, 2\kappa}(\Phi(\Theta)) = \Phi(F_{\mathcal{V}, \kappa}(\Theta))$. -/
theorem kuramotoField_embedWinfreeToKuramoto {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ) :
    kuramotoField (embedWinfreeFreqs ν) (2 * κ) (embedWinfreeToKuramoto θ) =
      embedWinfreeToKuramoto (winfreeField ν κ θ) := by
  by_cases hN : N = 0
  · subst hN; ext k; exact Fin.elim0 k
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hcos1 : ∑ j : Fin N, (1 + Real.cos (θ j)) =
        (N : ℝ) + ∑ j : Fin N, Real.cos (θ j) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    ext k
    rw [kuramotoField_apply, sum_fin_four_mul]
    simp only [embedWinfreeToKuramoto_first, embedWinfreeToKuramoto_second,
      embedWinfreeToKuramoto_spectator, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    by_cases h1 : k.1 < N
    · set i : Fin N := ⟨k.1, h1⟩
      have hk_eq : k = ⟨i.1, by omega⟩ := by ext; rfl
      have hΦk : embedWinfreeToKuramoto θ k = θ i := by rw [hk_eq]; simp
      have hνk : embedWinfreeFreqs ν k = ν i := by
        dsimp [embedWinfreeFreqs]; rw [hk_eq]; simp
      have hFk : embedWinfreeToKuramoto (winfreeField ν κ θ) k = winfreeField ν κ θ i := by
        rw [hk_eq]; simp
      rw [hΦk, hνk, hFk, winfreeField_apply, orderParam_def, hcos1]
      have hpair : (∑ j : Fin N, Real.sin (θ j - θ i)) + (∑ j : Fin N, Real.sin (-θ j - θ i)) =
          -(2 * Real.sin (θ i) * ∑ j : Fin N, Real.cos (θ j)) := by
        have hmul : 2 * Real.sin (θ i) * ∑ j : Fin N, Real.cos (θ j) =
            ∑ j : Fin N, 2 * Real.sin (θ i) * Real.cos (θ j) := Finset.mul_sum _ _ _
        rw [← Finset.sum_add_distrib, hmul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hs1 : θ j - θ i = -(θ i - θ j) := by ring
        have hs2 : -θ j - θ i = -(θ i + θ j) := by ring
        rw [hs1, hs2, Real.sin_neg, Real.sin_neg, Real.sin_sub, Real.sin_add]
        ring
      have hspec : (2 * (N : ℝ)) * Real.sin (0 - θ i) = -(2 * (N : ℝ) * Real.sin (θ i)) := by
        rw [zero_sub, Real.sin_neg]; ring
      rw [hpair, hspec]
      field_simp [hN_pos.ne']
      ring
    · by_cases h2 : k.1 < 2 * N
      · set i : Fin N := ⟨k.1 - N, by omega⟩
        have hk_eq : k = ⟨N + i.1, by omega⟩ := by ext; simp [i]; omega
        have hΦk : embedWinfreeToKuramoto θ k = -θ i := by rw [hk_eq]; simp
        have hνk : embedWinfreeFreqs ν k = -ν i := by
          dsimp [embedWinfreeFreqs]; rw [hk_eq]; simp
        have hFk : embedWinfreeToKuramoto (winfreeField ν κ θ) k = -(winfreeField ν κ θ i) := by
          rw [hk_eq]; simp
        rw [hΦk, hνk, hFk, winfreeField_apply, orderParam_def, hcos1]
        have hpair : (∑ j : Fin N, Real.sin (θ j - -θ i)) + (∑ j : Fin N, Real.sin (-θ j - -θ i)) =
            2 * Real.sin (θ i) * ∑ j : Fin N, Real.cos (θ j) := by
          have hmul : 2 * Real.sin (θ i) * ∑ j : Fin N, Real.cos (θ j) =
              ∑ j : Fin N, 2 * Real.sin (θ i) * Real.cos (θ j) := Finset.mul_sum _ _ _
          rw [← Finset.sum_add_distrib, hmul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hs1 : θ j - -θ i = θ i + θ j := by ring
          have hs2 : -θ j - -θ i = θ i - θ j := by ring
          rw [hs1, hs2, Real.sin_add, Real.sin_sub]
          ring
        have h0sub : (0 : ℝ) - -θ i = θ i := by ring
        have hspec : (2 * (N : ℝ)) * Real.sin (0 - -θ i) = 2 * (N : ℝ) * Real.sin (θ i) := by
          rw [h0sub]
        rw [hpair, hspec]
        field_simp [hN_pos.ne']
        ring
      · have hΦk : embedWinfreeToKuramoto θ k = 0 := by
          simp [embedWinfreeToKuramoto, h1, h2]
        have hνk : embedWinfreeFreqs ν k = 0 := by
          simp [embedWinfreeFreqs, embedWinfreeToKuramoto, h1, h2]
        have hFk : embedWinfreeToKuramoto (winfreeField ν κ θ) k = 0 := by
          simp [embedWinfreeToKuramoto, h1, h2]
        rw [hΦk, hνk, hFk]
        have hpair :
            (∑ j : Fin N, Real.sin (θ j - 0)) + (∑ j : Fin N, Real.sin (-θ j - 0)) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [Real.sin_neg]
        rw [hpair]
        simp

/-- **Winfree-to-Kuramoto embedding, inertial case** (Lemma 3.3, part 1):
if $\Theta(t)$ solves the second-order inertial Winfree model (Eq. (4)) with parameters
$(\mathcal{V}, \kappa, m)$ and initial data $(\Theta^0, \Omega^0)$, then
$\Phi(t) = (\Theta(t), -\Theta(t), \mathbf{0}_{2N})$ solves the second-order inertial Kuramoto
model (Eq. (19)) with $(\widetilde{\mathcal{V}}, 2\kappa, m)$. -/
theorem winfree_embeds_into_kuramoto_inertial {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ}
    {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ) :
    IsInertialKuramotoSol (embedWinfreeFreqs ν) (2 * κ) m
      (embedWinfreeToKuramoto θ₀) (embedWinfreeToKuramoto ω₀)
      (fun t ↦ embedWinfreeToKuramoto (θ t)) := by
  let E : (Fin N → ℝ) →L[ℝ] (Fin (4 * N) → ℝ) :=
    { toFun := embedWinfreeToKuramoto
      map_add' := fun x y ↦ by
        ext k; dsimp [embedWinfreeToKuramoto]; split_ifs <;> simp [add_comm]
      map_smul' := fun c x ↦ embedWinfreeToKuramoto_smul c x
      cont := by
        refine continuous_pi fun k ↦ ?_
        dsimp [embedWinfreeToKuramoto]
        split_ifs
        · exact continuous_apply _
        · exact (continuous_apply _).neg
        · exact continuous_const }
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ embedWinfreeToKuramoto (θ s))
      (embedWinfreeToKuramoto (deriv θ t)) t := fun t ↦
    E.hasFDerivAt.comp_hasDerivAt t (hθ.2.2 t).1
  have hderiv_eq : deriv (fun s ↦ embedWinfreeToKuramoto (θ s)) =
      fun t ↦ embedWinfreeToKuramoto (deriv θ t) :=
    funext fun t ↦ (h1 t).deriv
  refine ⟨by simp [hθ.1], by rw [hderiv_eq]; simp [hθ.2.1], fun t ↦ ?_⟩
  rw [hderiv_eq]
  refine ⟨h1 t, ?_⟩
  have h2 : HasDerivAt (fun s ↦ embedWinfreeToKuramoto (deriv θ s))
      (embedWinfreeToKuramoto (m⁻¹ • (winfreeField ν κ (θ t) - deriv θ t))) t :=
    E.hasFDerivAt.comp_hasDerivAt t (hθ.2.2 t).2
  convert h2 using 1
  rw [kuramotoField_embedWinfreeToKuramoto, ← embedWinfreeToKuramoto_sub,
    ← embedWinfreeToKuramoto_smul]

/-- **Winfree-to-Kuramoto embedding, first-order case** (Lemma 3.3, part 2):
if $\Theta(t)$ solves the first-order Winfree model (Eqs. (2)–(3)) with
parameters $(\mathcal{V}, \kappa)$ and initial data $\Theta^0$, then
$\Phi(t) = (\Theta(t), -\Theta(t), \mathbf{0}_{2N})$ solves the first-order Kuramoto model
(Eq. (20)) with $(\widetilde{\mathcal{V}}, 2\kappa)$. -/
theorem winfree_embeds_into_kuramoto_firstOrder {N : ℕ} {ν : Fin N → ℝ} {κ : ℝ}
    {θ₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ} (hθ : IsFirstOrderWinfreeSol ν κ θ₀ θ) :
    IsFirstOrderKuramotoSol (embedWinfreeFreqs ν) (2 * κ)
      (embedWinfreeToKuramoto θ₀) (fun t ↦ embedWinfreeToKuramoto (θ t)) := by
  let E : (Fin N → ℝ) →L[ℝ] (Fin (4 * N) → ℝ) :=
    { toFun := embedWinfreeToKuramoto
      map_add' := fun x y ↦ by
        ext k; dsimp [embedWinfreeToKuramoto]; split_ifs <;> simp [add_comm]
      map_smul' := fun c x ↦ embedWinfreeToKuramoto_smul c x
      cont := by
        refine continuous_pi fun k ↦ ?_
        dsimp [embedWinfreeToKuramoto]
        split_ifs
        · exact continuous_apply _
        · exact (continuous_apply _).neg
        · exact continuous_const }
  refine ⟨by simp [hθ.1], fun t ↦ ?_⟩
  have h1 : HasDerivAt (fun s ↦ embedWinfreeToKuramoto (θ s))
      (embedWinfreeToKuramoto (winfreeField ν κ (θ t))) t :=
    E.hasFDerivAt.comp_hasDerivAt t (hθ.2 t)
  convert h1 using 1
  exact kuramotoField_embedWinfreeToKuramoto ν κ (θ t)

end KuramotoEmbedding

/-! ### 2. Quantitative and Qualitative Tikhonov Theorems (Propositions 3.5 & 3.1) -/

section QuantitativeTikhonov

private lemma integral_exp_sub_div_tik {m t : ℝ} (hm : 0 < m) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) = m * (1 - Real.exp (-t / m)) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ m * Real.exp (-(t - u) / m)) (Real.exp (-(t - s) / m)) s := by
    intro s _
    have h1 : HasDerivAt (fun u ↦ -(t - u) / m) m⁻¹ s := by
      have heq : (fun u ↦ -(t - u)) = fun u ↦ u - t := funext fun u ↦ by ring
      have hd : HasDerivAt (fun u ↦ -(t - u)) 1 s := by
        rw [heq]; simpa using (hasDerivAt_id s).sub_const t
      simpa [div_eq_mul_inv] using hd.div_const m
    convert (h1.exp).const_mul m using 1
    field_simp [hm.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  have h0 : -(t - 0) / m = -t / m := by ring
  have ht : -(t - t) / m = 0 := by ring
  rw [ht, h0, Real.exp_zero]
  ring

private lemma integral_sub_mul_exp_sub_div_tik {m t : ℝ} (hm : 0 < m) :
    ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s) / m) =
      m ^ 2 * (1 - Real.exp (-t / m) - (t / m) * Real.exp (-t / m)) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ (m * (t - u) + m ^ 2) * Real.exp (-(t - u) / m))
        ((t - s) * Real.exp (-(t - s) / m)) s := by
    intro s _
    have hsub : HasDerivAt (fun u ↦ t - u) (-1) s := by
      have heq : (fun u ↦ t - u) = fun u ↦ -u + t := funext fun u ↦ by ring
      rw [heq]; simpa using (hasDerivAt_id s).neg.add_const t
    have h1 : HasDerivAt (fun u ↦ m * (t - u) + m ^ 2) (-m) s := by
      simpa using (hsub.const_mul m).add_const (m ^ 2)
    have hd : HasDerivAt (fun u ↦ -(t - u)) 1 s := by
      have heq : (fun u ↦ -(t - u)) = fun u ↦ u - t := funext fun u ↦ by ring
      rw [heq]; simpa using (hasDerivAt_id s).sub_const t
    have h2 : HasDerivAt (fun u ↦ Real.exp (-(t - u) / m))
        (Real.exp (-(t - s) / m) * (1 / m)) s := by
      simpa [div_eq_mul_inv] using (hd.div_const m).exp
    convert h1.mul h2 using 1
    field_simp [hm.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  have h0 : -(t - 0) / m = -t / m := by ring
  have ht : -(t - t) / m = 0 := by ring
  rw [ht, h0, Real.exp_zero]
  field_simp [hm.ne']; ring

private lemma firstOrderWinfreeSol_sub_norm_le {N : ℕ} {ν : Fin N → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    {θ₀ : Fin N → ℝ} {θ0 : ℝ → Fin N → ℝ} (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0)
    {s t : ℝ} (hst : s ≤ t) :
    ‖θ0 t - θ0 s‖ ≤ fieldBound ν κ * (t - s) := by
  have hθ0_cont : Continuous θ0 := Differentiable.continuous fun τ ↦ (hθ0.2 τ).differentiableAt
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (fieldBound_nonneg ν hκ) (sub_nonneg.mpr hst))]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hd : ∀ τ : ℝ, HasDerivAt (fun u ↦ θ0 u i) (winfreeField ν κ (θ0 τ) i) τ := fun τ ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt τ (hθ0.2 τ)
  have hftc : θ0 t i - θ0 s i = ∫ τ in s..t, winfreeField ν κ (θ0 τ) i :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      (Continuous.intervalIntegrable (by fun_prop) s t)).symm
  rw [hftc]
  calc |∫ τ in s..t, winfreeField ν κ (θ0 τ) i|
      ≤ ∫ τ in s..t, |winfreeField ν κ (θ0 τ) i| :=
        intervalIntegral.abs_integral_le_integral_abs hst
    _ ≤ ∫ _τ in s..t, fieldBound ν κ := by
        refine intervalIntegral.integral_mono_on hst
          (Continuous.intervalIntegrable (by fun_prop) s t)
          (intervalIntegrable_const) fun τ _ ↦ ?_
        simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm _ i).trans (norm_winfreeField_le ν hκ (θ0 τ))
    _ = fieldBound ν κ * (t - s) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma abs_one_add_cos_mul_sin_sub_le (x₁ x₂ y₁ y₂ : ℝ) :
    |(1 + Real.cos y₁) * Real.sin x₁ - (1 + Real.cos y₂) * Real.sin x₂| ≤
      2 * max |x₁ - x₂| |y₁ - y₂| := by
  let g : ℝ → ℝ := fun t ↦ (1 + Real.cos (y₂ + t * (y₁ - y₂))) * Real.sin (x₂ + t * (x₁ - x₂))
  let g' : ℝ → ℝ := fun t ↦
    -Real.sin (y₂ + t * (y₁ - y₂)) * (y₁ - y₂) * Real.sin (x₂ + t * (x₁ - x₂)) +
      (1 + Real.cos (y₂ + t * (y₁ - y₂))) * (Real.cos (x₂ + t * (x₁ - x₂)) * (x₁ - x₂))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by fun_prop
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hX : HasDerivAt (fun s ↦ x₂ + s * (x₁ - x₂)) (x₁ - x₂) t := by
      simpa using ((hasDerivAt_id t).mul_const (x₁ - x₂)).const_add x₂
    have hY : HasDerivAt (fun s ↦ y₂ + s * (y₁ - y₂)) (y₁ - y₂) t := by
      simpa using ((hasDerivAt_id t).mul_const (y₁ - y₂)).const_add y₂
    have hcos : HasDerivAt (fun s ↦ 1 + Real.cos (y₂ + s * (y₁ - y₂)))
        (-Real.sin (y₂ + t * (y₁ - y₂)) * (y₁ - y₂)) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cos (y₂ + t * (y₁ - y₂))).comp t hY).const_add 1
    have hsin : HasDerivAt (fun s ↦ Real.sin (x₂ + s * (x₁ - x₂)))
        (Real.cos (x₂ + t * (x₁ - x₂)) * (x₁ - x₂)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (x₂ + t * (x₁ - x₂))).comp t hX
    exact hcos.mul hsin
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num) hg_cont hg_deriv
  have hg1 : g 1 = (1 + Real.cos y₁) * Real.sin x₁ := by simp [g]
  have hg0 : g 0 = (1 + Real.cos y₂) * Real.sin x₂ := by simp [g]
  have hslope : g' c = (1 + Real.cos y₁) * Real.sin x₁ - (1 + Real.cos y₂) * Real.sin x₂ := by
    rw [hc, hg1, hg0]; ring
  rw [← hslope]
  dsimp [g']
  set X := x₂ + c * (x₁ - x₂)
  set Y := y₂ + c * (y₁ - y₂)
  set M := max |x₁ - x₂| |y₁ - y₂|
  have hxM : |x₁ - x₂| ≤ M := le_max_left _ _
  have hyM : |y₁ - y₂| ≤ M := le_max_right _ _
  have h1c_nn : 0 ≤ 1 + Real.cos Y := by linarith [Real.neg_one_le_cos Y]
  set S := |Real.sin Y| * |Real.sin X| + (1 + Real.cos Y) * |Real.cos X|
  have hS_nn : 0 ≤ S := by positivity
  have hS_sq : S ^ 2 ≤ 4 := by
    have hscX := Real.sin_sq_add_cos_sq X
    have hscY := Real.sin_sq_add_cos_sq Y
    have hcosY_le : Real.cos Y ≤ 1 := Real.cos_le_one Y
    have hcs : (|Real.sin Y| * |Real.sin X| + (1 + Real.cos Y) * |Real.cos X|) ^ 2 ≤
        (Real.sin Y ^ 2 + (1 + Real.cos Y) ^ 2) * (Real.sin X ^ 2 + Real.cos X ^ 2) := by
      have hsq : 0 ≤ (|Real.sin Y| * |Real.cos X| - (1 + Real.cos Y) * |Real.sin X|) ^ 2 :=
        sq_nonneg _
      nlinarith [sq_abs (Real.sin Y), sq_abs (Real.sin X), sq_abs (Real.cos X)]
    nlinarith
  have hS_le : S ≤ 2 := by nlinarith
  calc |-Real.sin Y * (y₁ - y₂) * Real.sin X + (1 + Real.cos Y) * (Real.cos X * (x₁ - x₂))|
      ≤ |-Real.sin Y * (y₁ - y₂) * Real.sin X| +
          |(1 + Real.cos Y) * (Real.cos X * (x₁ - x₂))| := abs_add_le _ _
    _ = |Real.sin Y| * |Real.sin X| * |y₁ - y₂| +
          (1 + Real.cos Y) * |Real.cos X| * |x₁ - x₂| := by
        rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg h1c_nn]
        ring
    _ ≤ |Real.sin Y| * |Real.sin X| * M + (1 + Real.cos Y) * |Real.cos X| * M := by gcongr
    _ = S * M := by dsimp [S]; ring
    _ ≤ 2 * M := mul_le_mul_of_nonneg_right hS_le (by positivity)

private lemma abs_winfreeField_sub_le {N : ℕ} (ν : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (θ₁ θ₂ : Fin N → ℝ) (i : Fin N) :
    |winfreeField ν κ θ₁ i - winfreeField ν κ θ₂ i| ≤ 2 * κ * ‖θ₁ - θ₂‖ := by
  by_cases hN : N = 0
  · subst hN; exact Fin.elim0 i
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [winfreeField_apply, winfreeField_apply, orderParam_def, orderParam_def]
    have hdiff :
        (ν i - κ * ((1 / (N : ℝ)) * ∑ j : Fin N, (1 + Real.cos (θ₁ j))) * Real.sin (θ₁ i)) -
        (ν i - κ * ((1 / (N : ℝ)) * ∑ j : Fin N, (1 + Real.cos (θ₂ j))) * Real.sin (θ₂ i)) =
        -((κ / (N : ℝ)) * ∑ j : Fin N,
          ((1 + Real.cos (θ₁ j)) * Real.sin (θ₁ i) - (1 + Real.cos (θ₂ j)) * Real.sin (θ₂ i))) := by
      have hs1 : (∑ j : Fin N, (1 + Real.cos (θ₁ j))) * Real.sin (θ₁ i) =
          ∑ j : Fin N, (1 + Real.cos (θ₁ j)) * Real.sin (θ₁ i) := Finset.sum_mul _ _ _
      have hs2 : (∑ j : Fin N, (1 + Real.cos (θ₂ j))) * Real.sin (θ₂ i) =
          ∑ j : Fin N, (1 + Real.cos (θ₂ j)) * Real.sin (θ₂ i) := Finset.sum_mul _ _ _
      calc (ν i - κ * ((1 / (N : ℝ)) * ∑ j : Fin N, (1 + Real.cos (θ₁ j))) * Real.sin (θ₁ i)) -
              (ν i - κ * ((1 / (N : ℝ)) * ∑ j : Fin N, (1 + Real.cos (θ₂ j))) * Real.sin (θ₂ i))
          = -((κ / (N : ℝ)) * ((∑ j : Fin N, (1 + Real.cos (θ₁ j))) * Real.sin (θ₁ i) -
              (∑ j : Fin N, (1 + Real.cos (θ₂ j))) * Real.sin (θ₂ i))) := by ring
        _ = -((κ / (N : ℝ)) * ((∑ j : Fin N, (1 + Real.cos (θ₁ j)) * Real.sin (θ₁ i)) -
              ∑ j : Fin N, (1 + Real.cos (θ₂ j)) * Real.sin (θ₂ i))) := by rw [hs1, hs2]
        _ = -((κ / (N : ℝ)) * ∑ j : Fin N,
              ((1 + Real.cos (θ₁ j)) * Real.sin (θ₁ i) -
                (1 + Real.cos (θ₂ j)) * Real.sin (θ₂ i))) := by
              rw [Finset.sum_sub_distrib]
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ / (N : ℝ))]
    have hsum : |∑ j : Fin N,
        ((1 + Real.cos (θ₁ j)) * Real.sin (θ₁ i) - (1 + Real.cos (θ₂ j)) * Real.sin (θ₂ i))| ≤
        (N : ℝ) * (2 * ‖θ₁ - θ₂‖) := by
      calc |∑ j : Fin N,
              ((1 + Real.cos (θ₁ j)) * Real.sin (θ₁ i) - (1 + Real.cos (θ₂ j)) * Real.sin (θ₂ i))|
          ≤ ∑ j : Fin N,
              |(1 + Real.cos (θ₁ j)) * Real.sin (θ₁ i) - (1 + Real.cos (θ₂ j)) * Real.sin (θ₂ i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (2 * ‖θ₁ - θ₂‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hi : |θ₁ i - θ₂ i| ≤ ‖θ₁ - θ₂‖ := by
              simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) i
            have hj : |θ₁ j - θ₂ j| ≤ ‖θ₁ - θ₂‖ := by
              simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ₁ - θ₂) j
            exact (abs_one_add_cos_mul_sin_sub_le (θ₁ i) (θ₂ i) (θ₁ j) (θ₂ j)).trans
              (mul_le_mul_of_nonneg_left (max_le hi hj) (by norm_num))
        _ = (N : ℝ) * (2 * ‖θ₁ - θ₂‖) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    calc (κ / (N : ℝ)) * |∑ j : Fin N,
            ((1 + Real.cos (θ₁ j)) * Real.sin (θ₁ i) - (1 + Real.cos (θ₂ j)) * Real.sin (θ₂ i))|
        ≤ (κ / (N : ℝ)) * ((N : ℝ) * (2 * ‖θ₁ - θ₂‖)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * κ * ‖θ₁ - θ₂‖ := by field_simp [hN_pos.ne']

/-- **Quantitative Tikhonov theorem, phase bound** (Proposition 3.5, part 1, Eq. (21)):
for $\kappa > 0$, $m > 0$, and all $t \ge 0$,
$\|\Theta(m, t) - \Theta(0, t)\|_\infty < m\bigl(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa\bigr)
e^{4\kappa t}$. -/
theorem tikhonov_phase_bound {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ}
    {θm θ0 : ℝ → Fin N → ℝ} (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm)
    (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0) {t : ℝ} (ht : 0 ≤ t) :
    ‖θm t - θ0 t‖ < m * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * t) := by
  have hθm_cont : Continuous θm := Differentiable.continuous fun s ↦ (hθm.2.2 s).1.differentiableAt
  have hθ0_cont : Continuous θ0 := Differentiable.continuous fun s ↦ (hθ0.2 s).differentiableAt
  let err : ℝ → ℝ := fun s ↦ ‖θm s - θ0 s‖
  have herr_cont : Continuous err := (hθm_cont.sub hθ0_cont).norm
  let A : ℝ := m * (‖ω₀ - ν‖ + 2 * κ)
  have hA_pos : 0 < A := by have := norm_nonneg (ω₀ - ν); positivity
  have herr_gronwall : ∀ s ≥ 0,
      err s ≤ A * (1 - Real.exp (-s / m)) + 2 * κ * ∫ u in (0 : ℝ)..s, err u := by
    intro s hs
    rw [pi_norm_le_iff_of_nonneg (by
      have h1 : 0 ≤ 1 - Real.exp (-s / m) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le))
      have h2 : 0 ≤ ∫ u in (0 : ℝ)..s, err u :=
        intervalIntegral.integral_nonneg hs fun _ _ ↦ norm_nonneg _
      positivity)]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    let z : ℝ → ℝ := fun u ↦ θm u i - θ0 u i
    let J : ℝ → ℝ := fun u ↦
      ∫ τ in (0 : ℝ)..u, (winfreeField ν κ (θm τ) i - winfreeField ν κ (θ0 τ) i)
    have hF_cont : Continuous (fun τ ↦ winfreeField ν κ (θm τ) i - winfreeField ν κ (θ0 τ) i) :=
      by fun_prop
    have hJ_deriv : ∀ u : ℝ,
        HasDerivAt J (winfreeField ν κ (θm u) i - winfreeField ν κ (θ0 u) i) u := fun u ↦
      intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 u)
        (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt
    have hJ_cont : Continuous J := Differentiable.continuous fun u ↦ (hJ_deriv u).differentiableAt
    have hθm_i : ∀ u : ℝ, HasDerivAt (fun τ ↦ θm τ i) (deriv θm u i) u ∧
        HasDerivAt (fun τ ↦ deriv θm τ i)
          (m⁻¹ * (winfreeField ν κ (θm u) i - deriv θm u i)) u := fun u ↦ by
      have h1 := hθm.hasDerivAt_coord i u
      simpa [winfreeField_apply] using h1
    have hθ0_i : ∀ u : ℝ, HasDerivAt (fun τ ↦ θ0 τ i) (winfreeField ν κ (θ0 u) i) u := fun u ↦ by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt u (hθ0.2 u)
    have hW_eq : ∀ u : ℝ, m * deriv θm u i + z u = m * ω₀ i + J u := by
      intro u
      have hW_deriv : ∀ τ : ℝ, HasDerivAt (fun r ↦ m * deriv θm r i + (θm r i - θ0 r i))
          (winfreeField ν κ (θm τ) i - winfreeField ν κ (θ0 τ) i) τ := fun τ ↦ by
        have hd := ((hθm_i τ).2.const_mul m).add ((hθm_i τ).1.sub (hθ0_i τ))
        convert hd using 1
        field_simp [hm.ne']; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hW_deriv τ)
        (hF_cont.intervalIntegrable 0 u)
      have hz0 : θm 0 i - θ0 0 i = 0 := by
        rw [congr_fun hθm.1 i, congr_fun hθ0.1 i, sub_self]
      have hdm0 : deriv θm 0 i = ω₀ i := congr_fun hθm.2.1 i
      change J u = (m * deriv θm u i + z u) - (m * deriv θm 0 i + (θm 0 i - θ0 0 i)) at hftc
      rw [hz0, hdm0, add_zero] at hftc
      linarith
    have hexpz_deriv : ∀ u : ℝ, HasDerivAt (fun r ↦ Real.exp (r / m) * z r)
        (Real.exp (u / m) * ((ω₀ i - winfreeField ν κ (θ0 u) i) + (1 / m) * J u)) u := by
      intro u
      have hexp : HasDerivAt (fun r ↦ Real.exp (r / m)) (Real.exp (u / m) * (1 / m)) u := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id u).div_const m).exp
      have hz : HasDerivAt z (deriv θm u i - winfreeField ν κ (θ0 u) i) u :=
        (hθm_i u).1.sub (hθ0_i u)
      convert hexp.mul hz using 1
      have hW := hW_eq u
      field_simp [hm.ne']
      linarith
    have hftc_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hexpz_deriv u)
      (Continuous.intervalIntegrable (by fun_prop) 0 s)
    have hz0 : z 0 = 0 := by dsimp [z]; rw [congr_fun hθm.1 i, congr_fun hθ0.1 i, sub_self]
    rw [hz0, mul_zero, sub_zero] at hftc_exp
    have hz_eq : z s = ∫ u in (0 : ℝ)..s, Real.exp (-(s - u) / m) *
        ((ω₀ i - winfreeField ν κ (θ0 u) i) + (1 / m) * J u) := by
      have hmul := congr_arg (fun x ↦ Real.exp (-s / m) * x) hftc_exp
      have hlhs : Real.exp (-s / m) * (Real.exp (s / m) * z s) = z s := by
        rw [← mul_assoc, ← Real.exp_add, show -s / m + s / m = 0 by ring, Real.exp_zero, one_mul]
      rw [hlhs, ← intervalIntegral.integral_const_mul] at hmul
      rw [← hmul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hexp_mul : Real.exp (-s / m) * Real.exp (u / m) = Real.exp (-(s - u) / m) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-s / m) *
              (Real.exp (u / m) * ((ω₀ i - winfreeField ν κ (θ0 u) i) + (1 / m) * J u))
          = (Real.exp (-s / m) * Real.exp (u / m)) *
              ((ω₀ i - winfreeField ν κ (θ0 u) i) + (1 / m) * J u) := by ring
        _ = Real.exp (-(s - u) / m) * ((ω₀ i - winfreeField ν κ (θ0 u) i) + (1 / m) * J u) := by
            rw [hexp_mul]
    let I_s : ℝ := 2 * κ * ∫ τ in (0 : ℝ)..s, err τ
    have hJ_bound : ∀ u ∈ Set.Icc (0 : ℝ) s, |J u| ≤ I_s := fun u hu ↦ by
      calc |J u|
          ≤ ∫ τ in (0 : ℝ)..u, |winfreeField ν κ (θm τ) i - winfreeField ν κ (θ0 τ) i| :=
            intervalIntegral.abs_integral_le_integral_abs hu.1
        _ ≤ ∫ τ in (0 : ℝ)..u, 2 * κ * err τ := by
            refine intervalIntegral.integral_mono_on hu.1
              (Continuous.intervalIntegrable (hF_cont.abs) 0 u)
              ((herr_cont.const_mul (2 * κ)).intervalIntegrable 0 u) fun τ _ ↦ ?_
            exact abs_winfreeField_sub_le ν hκ.le (θm τ) (θ0 τ) i
        _ = 2 * κ * ∫ τ in (0 : ℝ)..u, err τ := intervalIntegral.integral_const_mul _ _
        _ ≤ 2 * κ * ∫ τ in (0 : ℝ)..s, err τ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (herr_cont.intervalIntegrable 0 u) (herr_cont.intervalIntegrable u s)
            have hrem : 0 ≤ ∫ τ in u..s, err τ :=
              intervalIntegral.integral_nonneg hu.2 fun _ _ ↦ norm_nonneg _
            linarith
    have hmism : ∀ u : ℝ, |ω₀ i - winfreeField ν κ (θ0 u) i| ≤ ‖ω₀ - ν‖ + 2 * κ := fun u ↦ by
      rw [winfreeField_apply]
      have h1 : ω₀ i - (ν i - κ * orderParam (θ0 u) * Real.sin (θ0 u i)) =
          (ω₀ i - ν i) + κ * orderParam (θ0 u) * Real.sin (θ0 u i) := by ring
      rw [h1]
      have h2 : |ω₀ i - ν i| ≤ ‖ω₀ - ν‖ := by
        simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₀ - ν) i
      have h3 : |κ * orderParam (θ0 u) * Real.sin (θ0 u i)| ≤ 2 * κ := by
        rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_nonneg (orderParam_nonneg (θ0 u))]
        calc κ * orderParam (θ0 u) * |Real.sin (θ0 u i)| ≤ κ * 2 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (orderParam_le_two _) hκ.le)
                (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = 2 * κ := by ring
      linarith [abs_add_le (ω₀ i - ν i) (κ * orderParam (θ0 u) * Real.sin (θ0 u i))]
    have hcont_rhs : Continuous (fun u ↦ Real.exp (-(s - u) / m) *
        ((ω₀ i - winfreeField ν κ (θ0 u) i) + (1 / m) * J u)) := by
      fun_prop
    have h1m_le1 : 1 - Real.exp (-s / m) ≤ 1 := by linarith [(Real.exp_pos (-s / m)).le]
    have hIs_nn : 0 ≤ I_s :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hs fun _ _ ↦ norm_nonneg _)
    calc |z s|
        = |∫ u in (0 : ℝ)..s, Real.exp (-(s - u) / m) *
            ((ω₀ i - winfreeField ν κ (θ0 u) i) + (1 / m) * J u)| := by rw [hz_eq]
      _ ≤ ∫ u in (0 : ℝ)..s, |Real.exp (-(s - u) / m) *
            ((ω₀ i - winfreeField ν κ (θ0 u) i) + (1 / m) * J u)| :=
          intervalIntegral.abs_integral_le_integral_abs hs
      _ ≤ ∫ u in (0 : ℝ)..s, Real.exp (-(s - u) / m) *
            ((‖ω₀ - ν‖ + 2 * κ) + (1 / m) * I_s) := by
          refine intervalIntegral.integral_mono_on hs
            (hcont_rhs.abs.intervalIntegrable 0 s)
            (Continuous.intervalIntegrable (by fun_prop) 0 s) fun u hu ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          calc |(ω₀ i - winfreeField ν κ (θ0 u) i) + (1 / m) * J u|
              ≤ |ω₀ i - winfreeField ν κ (θ0 u) i| + |(1 / m) * J u| := abs_add_le _ _
            _ = |ω₀ i - winfreeField ν κ (θ0 u) i| + (1 / m) * |J u| := by
                rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / m)]
            _ ≤ (‖ω₀ - ν‖ + 2 * κ) + (1 / m) * I_s :=
                add_le_add (hmism u) (mul_le_mul_of_nonneg_left (hJ_bound u hu) (by positivity))
      _ = ((‖ω₀ - ν‖ + 2 * κ) + (1 / m) * I_s) * ∫ u in (0 : ℝ)..s, Real.exp (-(s - u) / m) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
      _ = ((‖ω₀ - ν‖ + 2 * κ) + (1 / m) * I_s) * (m * (1 - Real.exp (-s / m))) := by
          rw [integral_exp_sub_div_tik hm]
      _ = A * (1 - Real.exp (-s / m)) + (1 - Real.exp (-s / m)) * I_s := by
          dsimp [A]; field_simp [hm.ne']
      _ ≤ A * (1 - Real.exp (-s / m)) + 1 * I_s := by gcongr
      _ = A * (1 - Real.exp (-s / m)) + 2 * κ * ∫ u in (0 : ℝ)..s, err u := by
          dsimp [I_s]; ring
  -- Integrating-factor Gronwall: `I(s) := Real.exp (-2 * κ * s) * ∫ u in 0..s, err u`
  let I_gron : ℝ → ℝ := fun s ↦ Real.exp (-2 * κ * s) * ∫ u in (0 : ℝ)..s, err u
  have hI_deriv : ∀ s ≥ 0, HasDerivAt I_gron
      (Real.exp (-2 * κ * s) * (err s - 2 * κ * ∫ u in (0 : ℝ)..s, err u)) s := fun s _ ↦ by
    have hexp :
        HasDerivAt (fun u ↦ Real.exp (-2 * κ * u)) (Real.exp (-2 * κ * s) * (-2 * κ)) s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul (-2 * κ)).exp
    have hint : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, err τ) (err s) s :=
      intervalIntegral.integral_hasDerivAt_right (herr_cont.intervalIntegrable 0 s)
        (herr_cont.stronglyMeasurableAtFilter _ _) herr_cont.continuousAt
    convert hexp.mul hint using 1; ring
  have hI_bound : I_gron t ≤ (A / (2 * κ)) * (1 - Real.exp (-2 * κ * t)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hI_deriv s
      ((Set.uIcc_of_le ht) ▸ hs).1)
      ((Continuous.intervalIntegrable (by fun_prop) 0 t))
    have h0 : I_gron 0 = 0 := by simp [I_gron]
    rw [h0, sub_zero] at hftc
    have hmono :
        ∫ s in (0 : ℝ)..t, Real.exp (-2 * κ * s) * (err s - 2 * κ * ∫ u in (0 : ℝ)..s, err u) ≤
        ∫ s in (0 : ℝ)..t, A * Real.exp (-2 * κ * s) := by
      refine intervalIntegral.integral_mono_on ht
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_
      have hg := herr_gronwall s hs.1
      have h1m_le1 : 1 - Real.exp (-s / m) ≤ 1 := by linarith [(Real.exp_pos (-s / m)).le]
      have hdiff_le : err s - 2 * κ * ∫ u in (0 : ℝ)..s, err u ≤ A := by nlinarith
      calc Real.exp (-2 * κ * s) * (err s - 2 * κ * ∫ u in (0 : ℝ)..s, err u)
          ≤ Real.exp (-2 * κ * s) * A := mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos _).le
        _ = A * Real.exp (-2 * κ * s) := mul_comm _ _
    have hint_exp : ∫ s in (0 : ℝ)..t, A * Real.exp (-2 * κ * s) =
        (A / (2 * κ)) * (1 - Real.exp (-2 * κ * t)) := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun u ↦ -(A / (2 * κ)) * Real.exp (-2 * κ * u))
            (A * Real.exp (-2 * κ * s)) s := by
        intro s _
        have hexp :
            HasDerivAt (fun u ↦ Real.exp (-2 * κ * u)) (Real.exp (-2 * κ * s) * (-2 * κ)) s := by
          simpa [mul_one] using ((hasDerivAt_id s).const_mul (-2 * κ)).exp
        convert hexp.const_mul (-(A / (2 * κ))) using 1
        field_simp [hκ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      simp; ring
    linarith
  have hint_t_le : 2 * κ * ∫ u in (0 : ℝ)..t, err u ≤ A * (Real.exp (2 * κ * t) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hI_bound (Real.exp_pos (2 * κ * t)).le
    have hcancel : Real.exp (2 * κ * t) * Real.exp (-2 * κ * t) = 1 := by
      rw [← Real.exp_add, show 2 * κ * t + -2 * κ * t = 0 by ring, Real.exp_zero]
    have hlhs : Real.exp (2 * κ * t) * I_gron t = ∫ u in (0 : ℝ)..t, err u := by
      dsimp [I_gron]; rw [← mul_assoc, hcancel, one_mul]
    have hrhs : Real.exp (2 * κ * t) * ((A / (2 * κ)) * (1 - Real.exp (-2 * κ * t))) =
        (A / (2 * κ)) * (Real.exp (2 * κ * t) - 1) := by
      calc Real.exp (2 * κ * t) * ((A / (2 * κ)) * (1 - Real.exp (-2 * κ * t)))
          = (A / (2 * κ)) *
              (Real.exp (2 * κ * t) - Real.exp (2 * κ * t) * Real.exp (-2 * κ * t)) := by ring
        _ = (A / (2 * κ)) * (Real.exp (2 * κ * t) - 1) := by rw [hcancel]
    rw [hlhs, hrhs] at hmul
    calc 2 * κ * ∫ u in (0 : ℝ)..t, err u
        ≤ 2 * κ * ((A / (2 * κ)) * (Real.exp (2 * κ * t) - 1)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = A * (Real.exp (2 * κ * t) - 1) := by field_simp [hκ.ne']
  have herr_t := herr_gronwall t ht
  have hexp_t_pos : 0 < Real.exp (-t / m) := Real.exp_pos (-t / m)
  have hexp_2_4 : Real.exp (2 * κ * t) ≤ Real.exp (4 * κ * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖θm t - θ0 t‖ = err t := rfl
    _ ≤ A * (1 - Real.exp (-t / m)) + 2 * κ * ∫ u in (0 : ℝ)..t, err u := herr_t
    _ < A * 1 + A * (Real.exp (2 * κ * t) - 1) := by nlinarith
    _ = A * Real.exp (2 * κ * t) := by ring
    _ ≤ A * Real.exp (4 * κ * t) := mul_le_mul_of_nonneg_left hexp_2_4 hA_pos.le

/-- **Quantitative Tikhonov theorem, velocity bound** (Proposition 3.5, part 2, Eq. (22)):
for $\kappa > 0$, $m > 0$, and all $t \ge 0$,
$\|\dot{\Theta}(m, t) - \dot{\Theta}(0, t)\|_\infty <
\bigl(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa\bigr) e^{-t/m} +
2m\kappa\bigl(\|\mathcal{V}\|_\infty + 2\kappa\bigr) +
2m\kappa\bigl(\|\Omega^0 - \mathcal{V}\|_\infty + 2\kappa\bigr) e^{4\kappa t}$. -/
theorem tikhonov_vel_bound {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ}
    {θm θ0 : ℝ → Fin N → ℝ} (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm)
    (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0) {t : ℝ} (ht : 0 ≤ t) :
    ‖deriv θm t - deriv θ0 t‖ <
      (‖ω₀ - ν‖ + 2 * κ) * Real.exp (-t / m) +
        2 * m * κ * (‖ν‖ + 2 * κ) +
        2 * m * κ * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * t) := by
  have hθm_cont : Continuous θm := Differentiable.continuous fun s ↦ (hθm.2.2 s).1.differentiableAt
  have hθ0_cont : Continuous θ0 := Differentiable.continuous fun s ↦ (hθ0.2 s).differentiableAt
  have hderiv0_eq : deriv θ0 t = winfreeField ν κ (θ0 t) := (hθ0.2 t).deriv
  let R_rhs : ℝ := (‖ω₀ - ν‖ + 2 * κ) * Real.exp (-t / m) +
    2 * m * κ * (‖ν‖ + 2 * κ) +
    2 * m * κ * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * t)
  have hR_pos : 0 < R_rhs := by
    have := norm_nonneg (ω₀ - ν); have := norm_nonneg ν; have := Real.exp_pos (-t / m)
    have := Real.exp_pos (4 * κ * t); positivity
  have hcoord_lt : ∀ i : Fin N, |deriv θm t i - deriv θ0 t i| < R_rhs := by
    intro i
    have hduhamel : deriv θm t i = ω₀ i * Real.exp (-t / m) +
        (1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i :=
      inertial_vel_eq_duhamel hm hθm i t
    have hvel0 : deriv θ0 t i = winfreeField ν κ (θ0 t) i := congr_fun hderiv0_eq i
    have hF_t_int : winfreeField ν κ (θ0 t) i =
        winfreeField ν κ (θ0 t) i * Real.exp (-t / m) +
          (1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 t) i := by
      rw [intervalIntegral.integral_mul_const, integral_exp_sub_div_tik hm]
      field_simp [hm.ne']; ring
    have hsub1 : (∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i) -
        (∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 s) i) =
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
          (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i) := by
      rw [← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    have hsub2 : (∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 t) i) -
        (∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 s) i) =
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
          (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i) := by
      rw [← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    have hdecomp : deriv θm t i - deriv θ0 t i =
        (ω₀ i - winfreeField ν κ (θ0 t) i) * Real.exp (-t / m) +
          ((1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
            (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i)) -
          (1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
            (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i) := by
      calc deriv θm t i - deriv θ0 t i
          = (ω₀ i * Real.exp (-t / m) +
              (1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i) -
            (winfreeField ν κ (θ0 t) i * Real.exp (-t / m) +
              (1 / m) * ∫ s in (0 : ℝ)..t,
                Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 t) i) := by
            conv_lhs => rw [hduhamel, hvel0, hF_t_int]
        _ = (ω₀ i - winfreeField ν κ (θ0 t) i) * Real.exp (-t / m) +
              (1 / m) * ((∫ s in (0 : ℝ)..t,
                  Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i) -
                ∫ s in (0 : ℝ)..t,
                  Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 s) i) -
              (1 / m) * ((∫ s in (0 : ℝ)..t,
                  Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 t) i) -
                ∫ s in (0 : ℝ)..t,
                  Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 s) i) := by
            have h_alg :
                ω₀ i * Real.exp (-t / m) - winfreeField ν κ (θ0 t) i * Real.exp (-t / m) =
                (ω₀ i - winfreeField ν κ (θ0 t) i) * Real.exp (-t / m) := by ring
            have h_dist1 :
                (1 / m) * ((∫ s in (0 : ℝ)..t,
                    Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i) -
                  ∫ s in (0 : ℝ)..t,
                    Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 s) i) =
                (1 / m) * (∫ s in (0 : ℝ)..t,
                  Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i) -
                (1 / m) * (∫ s in (0 : ℝ)..t,
                  Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 s) i) := by ring
            have h_dist2 :
                (1 / m) * ((∫ s in (0 : ℝ)..t,
                    Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 t) i) -
                  ∫ s in (0 : ℝ)..t,
                    Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 s) i) =
                (1 / m) * (∫ s in (0 : ℝ)..t,
                  Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 t) i) -
                (1 / m) * (∫ s in (0 : ℝ)..t,
                  Real.exp (-(t - s) / m) * winfreeField ν κ (θ0 s) i) := by ring
            rw [h_dist1, h_dist2, ← h_alg]; abel
        _ = (ω₀ i - winfreeField ν κ (θ0 t) i) * Real.exp (-t / m) +
              ((1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
                (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i)) -
              (1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
                (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i) := by
            rw [hsub1, hsub2]
    have hterm1 : |(ω₀ i - winfreeField ν κ (θ0 t) i) * Real.exp (-t / m)| ≤
        (‖ω₀ - ν‖ + 2 * κ) * Real.exp (-t / m) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hmism : |ω₀ i - winfreeField ν κ (θ0 t) i| ≤ ‖ω₀ - ν‖ + 2 * κ := by
        rw [winfreeField_apply]
        have heq : ω₀ i - (ν i - κ * orderParam (θ0 t) * Real.sin (θ0 t i)) =
            (ω₀ i - ν i) + κ * orderParam (θ0 t) * Real.sin (θ0 t i) := by ring
        rw [heq]
        have h2 : |ω₀ i - ν i| ≤ ‖ω₀ - ν‖ := by
          simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (ω₀ - ν) i
        have h3 : |κ * orderParam (θ0 t) * Real.sin (θ0 t i)| ≤ 2 * κ := by
          rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_nonneg (orderParam_nonneg (θ0 t))]
          calc κ * orderParam (θ0 t) * |Real.sin (θ0 t i)| ≤ κ * 2 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (orderParam_le_two (θ0 t)) hκ.le)
                  (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            _ = 2 * κ := by ring
        linarith [abs_add_le (ω₀ i - ν i) (κ * orderParam (θ0 t) * Real.sin (θ0 t i))]
      exact mul_le_mul_of_nonneg_right hmism (Real.exp_pos _).le
    have hterm2 : |(1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
        (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i)| <
        2 * m * κ * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * t) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / m)]
      let B_tik : ℝ := 2 * κ * (m * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * t))
      have hB_pos : 0 < B_tik := by have := norm_nonneg (ω₀ - ν); positivity
      have hint_le : |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
          (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i)| ≤
          B_tik * (m * (1 - Real.exp (-t / m))) := by
        calc |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
                (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i)|
            ≤ ∫ s in (0 : ℝ)..t, |Real.exp (-(t - s) / m) *
                (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i)| :=
              intervalIntegral.abs_integral_le_integral_abs ht
          _ ≤ ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * B_tik := by
              refine intervalIntegral.integral_mono_on ht
                (Continuous.intervalIntegrable (by fun_prop) 0 t)
                (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              have hLip : |winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i| ≤ B_tik := by
                have h1 := abs_winfreeField_sub_le ν hκ.le (θm s) (θ0 s) i
                have h2 := (tikhonov_phase_bound hκ hm hθm hθ0 hs.1).le
                have h3 : Real.exp (4 * κ * s) ≤ Real.exp (4 * κ * t) :=
                  Real.exp_le_exp.mpr (by nlinarith [hs.2])
                calc |winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i|
                    ≤ 2 * κ * ‖θm s - θ0 s‖ := h1
                  _ ≤ 2 * κ * (m * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * s)) :=
                      mul_le_mul_of_nonneg_left h2 (by positivity)
                  _ ≤ B_tik := by
                      dsimp [B_tik]
                      have := norm_nonneg (ω₀ - ν)
                      gcongr
              exact mul_le_mul_of_nonneg_left hLip (Real.exp_pos _).le
          _ = B_tik * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
          _ = B_tik * (m * (1 - Real.exp (-t / m))) := by rw [integral_exp_sub_div_tik hm]
      have h1m_lt1 : 1 - Real.exp (-t / m) < 1 := by linarith [Real.exp_pos (-t / m)]
      calc (1 / m) * |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
              (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i)|
          ≤ (1 / m) * (B_tik * (m * (1 - Real.exp (-t / m)))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = B_tik * (1 - Real.exp (-t / m)) := by field_simp [hm.ne']
        _ < B_tik * 1 := mul_lt_mul_of_pos_left h1m_lt1 hB_pos
        _ = 2 * m * κ * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * t) := by dsimp [B_tik]; ring
    have hterm3 : |(1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
        (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i)| ≤
        2 * m * κ * (‖ν‖ + 2 * κ) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / m)]
      have hint_le : |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
          (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i)| ≤
          (2 * κ * fieldBound ν κ) *
            (m ^ 2 * (1 - Real.exp (-t / m) - (t / m) * Real.exp (-t / m))) := by
        calc |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
                (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i)|
            ≤ ∫ s in (0 : ℝ)..t, |Real.exp (-(t - s) / m) *
                (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i)| :=
              intervalIntegral.abs_integral_le_integral_abs ht
          _ ≤ ∫ s in (0 : ℝ)..t, (2 * κ * fieldBound ν κ) *
                ((t - s) * Real.exp (-(t - s) / m)) := by
              refine intervalIntegral.integral_mono_on ht
                (Continuous.intervalIntegrable (by fun_prop) 0 t)
                (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              have hLip : |winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i| ≤
                  2 * κ * fieldBound ν κ * (t - s) := by
                have h1 := abs_winfreeField_sub_le ν hκ.le (θ0 t) (θ0 s) i
                have h2 := firstOrderWinfreeSol_sub_norm_le hκ.le hθ0 hs.2
                nlinarith
              calc Real.exp (-(t - s) / m) * |winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i|
                  ≤ Real.exp (-(t - s) / m) * (2 * κ * fieldBound ν κ * (t - s)) :=
                    mul_le_mul_of_nonneg_left hLip (Real.exp_pos _).le
                _ = (2 * κ * fieldBound ν κ) * ((t - s) * Real.exp (-(t - s) / m)) := by ring
          _ = (2 * κ * fieldBound ν κ) * ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(t - s) / m) :=
              intervalIntegral.integral_const_mul _ _
          _ = (2 * κ * fieldBound ν κ) *
                (m ^ 2 * (1 - Real.exp (-t / m) - (t / m) * Real.exp (-t / m))) := by
              rw [integral_sub_mul_exp_sub_div_tik hm]
      have hfactor_le1 : 1 - Real.exp (-t / m) - (t / m) * Real.exp (-t / m) ≤ 1 := by
        have h1 : 0 < Real.exp (-t / m) := Real.exp_pos (-t / m)
        have h2 : 0 ≤ (t / m) * Real.exp (-t / m) := mul_nonneg (div_nonneg ht hm.le) h1.le
        linarith
      have hMF_nn : 0 ≤ fieldBound ν κ := fieldBound_nonneg ν hκ.le
      calc (1 / m) * |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
              (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i)|
          ≤ (1 / m) * ((2 * κ * fieldBound ν κ) *
              (m ^ 2 * (1 - Real.exp (-t / m) - (t / m) * Real.exp (-t / m)))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 2 * m * κ * fieldBound ν κ * (1 - Real.exp (-t / m) - (t / m) * Real.exp (-t / m)) := by
            field_simp [hm.ne']
        _ ≤ 2 * m * κ * fieldBound ν κ * 1 :=
            mul_le_mul_of_nonneg_left hfactor_le1 (by positivity)
        _ = 2 * m * κ * (‖ν‖ + 2 * κ) := by rw [fieldBound_def]; ring
    rw [hdecomp]
    calc |(ω₀ i - winfreeField ν κ (θ0 t) i) * Real.exp (-t / m) +
            ((1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
              (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i)) -
            (1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
              (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i)|
        ≤ |(ω₀ i - winfreeField ν κ (θ0 t) i) * Real.exp (-t / m) +
            (1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
              (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i)| +
          |(1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
            (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i)| :=
          abs_sub
            ((ω₀ i - winfreeField ν κ (θ0 t) i) * Real.exp (-t / m) +
              (1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
                (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i))
            ((1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
              (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i))
      _ ≤ |(ω₀ i - winfreeField ν κ (θ0 t) i) * Real.exp (-t / m)| +
            |(1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
              (winfreeField ν κ (θm s) i - winfreeField ν κ (θ0 s) i)| +
            |(1 / m) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) *
              (winfreeField ν κ (θ0 t) i - winfreeField ν κ (θ0 s) i)| :=
          add_le_add_left (abs_add_le _ _) _
      _ < (‖ω₀ - ν‖ + 2 * κ) * Real.exp (-t / m) +
            2 * m * κ * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * t) +
            2 * m * κ * (‖ν‖ + 2 * κ) :=
          add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hterm1 hterm2) hterm3
      _ = R_rhs := by dsimp [R_rhs]; ring
  have hfin : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hfin (fun i ↦ ‖deriv θm t i - deriv θ0 t i‖₊)
  have hnorm_eq : ‖deriv θm t - deriv θ0 t‖ = |deriv θm t i₀ - deriv θ0 t i₀| := by
    simp [Pi.norm_def, ← Finset.sup'_eq_sup hfin, hi₀, Pi.sub_apply, Real.norm_eq_abs]
  rw [hnorm_eq]
  exact hcoord_lt i₀

/-- **Classical qualitative Tikhonov theorem**:
for fixed initial data $(\Theta^0, \Omega^0)$, natural frequencies $\mathcal{V}$, and coupling
$\kappa > 0$, as $m \to 0^+$, the inertial Winfree phases $\theta_i(m, t)$ converge uniformly on
$[0, T]$ ($T > 0$) to the first-order phases $\theta_i(0, t)$, and the velocities
$\dot{\theta}_i(m, t)$ converge uniformly on $[T_1, T_2]$ ($0 < T_1 < T_2$) to
$\dot{\theta}_i(0, t)$. -/
theorem classical_tikhonov_convergence {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ : ℝ} (hκ : 0 < κ)
    {θ₀ ω₀ : Fin N → ℝ} {θ0 : ℝ → Fin N → ℝ} (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0)
    (θm : ℝ → ℝ → Fin N → ℝ) (hθm : ∀ m > 0, IsInertialWinfreeSol ν κ m θ₀ ω₀ (θm m)) :
    (∀ T > 0, Tendsto (fun m ↦ sSup {d : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) T,
      d = ‖θm m t - θ0 t‖}) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ T₁ T₂ : ℝ, 0 < T₁ → T₁ < T₂ →
      Tendsto (fun m ↦ sSup {d : ℝ | ∃ t ∈ Set.Icc T₁ T₂,
        d = ‖deriv (θm m) t - deriv θ0 t‖}) (𝓝[>] 0) (𝓝 0)) := by
  refine ⟨fun T hT ↦ ?_, fun T₁ T₂ hT₁ hT₁₂ ↦ ?_⟩
  · let C_T : ℝ := (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * T)
    have hCT_pos : 0 < C_T := by have := norm_nonneg (ω₀ - ν); positivity
    have hCT_lim : Tendsto (fun m : ℝ ↦ C_T * m) (𝓝 (0 : ℝ)) (𝓝 (C_T * 0)) :=
      (tendsto_id : Tendsto (fun m : ℝ ↦ m) (𝓝 (0 : ℝ)) (𝓝 0)).const_mul C_T
    rw [mul_zero] at hCT_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hCT_lim.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact (norm_nonneg _).trans (le_csSup ⟨m * C_T, by
        rintro _ ⟨t, ht, rfl⟩
        have h1 := (tikhonov_phase_bound hκ hm (hθm m hm) hθ0 ht.1).le
        have h2 : Real.exp (4 * κ * t) ≤ Real.exp (4 * κ * T) :=
          Real.exp_le_exp.mpr (by nlinarith [ht.2])
        calc ‖θm m t - θ0 t‖ ≤ m * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * t) := h1
          _ ≤ m * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * T) := by
              have := norm_nonneg (ω₀ - ν); have := hm.out; gcongr
          _ = m * C_T := by dsimp [C_T]; ring⟩
        ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
    · filter_upwards [self_mem_nhdsWithin] with m hm
      refine csSup_le ⟨‖θm m 0 - θ0 0‖, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := (tikhonov_phase_bound hκ hm (hθm m hm) hθ0 ht.1).le
      have h2 : Real.exp (4 * κ * t) ≤ Real.exp (4 * κ * T) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2])
      calc ‖θm m t - θ0 t‖ ≤ m * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * t) := h1
        _ ≤ m * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * T) := by
            have := norm_nonneg (ω₀ - ν); have := hm.out; gcongr
        _ = C_T * m := by dsimp [C_T]; ring
  · let A₁ : ℝ := ‖ω₀ - ν‖ + 2 * κ
    let A₂ : ℝ := 2 * κ * (‖ν‖ + 2 * κ) + 2 * κ * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * T₂)
    have hA1_pos : 0 < A₁ := by have := norm_nonneg (ω₀ - ν); positivity
    have hA2_pos : 0 < A₂ := by have := norm_nonneg ν; have := norm_nonneg (ω₀ - ν); positivity
    have hlim_rhs : Tendsto (fun m : ℝ ↦ A₁ * Real.exp (-T₁ / m) + A₂ * m) (𝓝[>] 0) (𝓝 0) := by
      have hexp_lim : Tendsto (fun m : ℝ ↦ Real.exp (-T₁ / m)) (𝓝[>] 0) (𝓝 0) := by
        have hdiv : Tendsto (fun m : ℝ ↦ -T₁ / m) (𝓝[>] 0) atBot := by
          have h1 : (fun m : ℝ ↦ -T₁ / m) = fun m ↦ (-T₁) * m⁻¹ :=
            funext fun m ↦ div_eq_mul_inv _ _
          rw [h1]
          exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_inv_nhdsGT_zero
        exact Real.tendsto_exp_atBot.comp hdiv
      simpa using
        (hexp_lim.const_mul A₁).add ((tendsto_id.const_mul A₂).mono_left nhdsWithin_le_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact (norm_nonneg _).trans (le_csSup ⟨A₁ * Real.exp (-T₁ / m) + A₂ * m, by
        rintro _ ⟨t, ht, rfl⟩
        have h1 := (tikhonov_vel_bound hN hκ hm (hθm m hm) hθ0 (hT₁.le.trans ht.1)).le
        have hexp1 : Real.exp (-t / m) ≤ Real.exp (-T₁ / m) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [ht.1]) hm.le)
        have hexp2 : Real.exp (4 * κ * t) ≤ Real.exp (4 * κ * T₂) :=
          Real.exp_le_exp.mpr (by nlinarith [ht.2])
        calc ‖deriv (θm m) t - deriv θ0 t‖
            ≤ (‖ω₀ - ν‖ + 2 * κ) * Real.exp (-t / m) + 2 * m * κ * (‖ν‖ + 2 * κ) +
                2 * m * κ * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * t) := h1
          _ ≤ (‖ω₀ - ν‖ + 2 * κ) * Real.exp (-T₁ / m) + 2 * m * κ * (‖ν‖ + 2 * κ) +
                2 * m * κ * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * T₂) := by
                have := norm_nonneg (ω₀ - ν); have := norm_nonneg ν; have := hm.out
                gcongr
          _ = A₁ * Real.exp (-T₁ / m) + A₂ * m := by dsimp [A₁, A₂]; ring⟩
        ⟨T₁, ⟨le_rfl, hT₁₂.le⟩, rfl⟩)
    · filter_upwards [self_mem_nhdsWithin] with m hm
      refine csSup_le ⟨‖deriv (θm m) T₁ - deriv θ0 T₁‖, T₁, ⟨le_rfl, hT₁₂.le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := (tikhonov_vel_bound hN hκ hm (hθm m hm) hθ0 (hT₁.le.trans ht.1)).le
      have hexp1 : Real.exp (-t / m) ≤ Real.exp (-T₁ / m) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [ht.1]) hm.le)
      have hexp2 : Real.exp (4 * κ * t) ≤ Real.exp (4 * κ * T₂) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2])
      calc ‖deriv (θm m) t - deriv θ0 t‖
          ≤ (‖ω₀ - ν‖ + 2 * κ) * Real.exp (-t / m) + 2 * m * κ * (‖ν‖ + 2 * κ) +
              2 * m * κ * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * t) := h1
        _ ≤ (‖ω₀ - ν‖ + 2 * κ) * Real.exp (-T₁ / m) + 2 * m * κ * (‖ν‖ + 2 * κ) +
              2 * m * κ * (‖ω₀ - ν‖ + 2 * κ) * Real.exp (4 * κ * T₂) := by
              have := norm_nonneg (ω₀ - ν); have := norm_nonneg ν; have := hm.out
              gcongr
        _ = A₁ * Real.exp (-T₁ / m) + A₂ * m := by dsimp [A₁, A₂]; ring

end QuantitativeTikhonov

end Papers.arxiv_2605_01695
