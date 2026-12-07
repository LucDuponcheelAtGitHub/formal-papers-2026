module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Tahmasebi, Melanie Weber, "Sparse
   Data Augmentation for Optimization with Provable Guarantees", arXiv:2609.08133 (v2),
   https://arxiv.org/abs/2609.08133v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GroupAverageConcentration
public import PaperLib.RepresentationTheory.Rep.UnitaryGroupAverage
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2609_08133.AugmentedRisk

/-!
# Uniform Sparse-to-Full Gradient Approximation

Uniform approximation bounds between the sparsely augmented empirical gradient
`sparseAugmentedGrad n loss x S θ` and the fully augmented empirical gradient
`fullAugmentedGrad (G := G) n loss x θ` over a parameter domain `Θ` for
Behrooz Tahmasebi and Melanie Weber, *"Sparse Data Augmentation for Optimization with Provable
Guarantees"*, `arXiv:2609.08133v2` (2026).

## Main declarations

* `sparseGrad_sub_fullGrad_eq_average`: expresses `sparseAugmentedGrad n loss x S θ -
  fullAugmentedGrad (G := G) n loss x θ` as the sample average of
  `((Representation.sampleGroupAverage U hU S - Representation.fullGroupAverage U hU) (h i)) (x i)`
  for RKHS representatives `h i` of the parameter gradients `z ↦ gradient (loss i z) θ`.
* `norm_sparseGrad_sub_fullGrad_le_of_mem_goodGroupSample_min` and
  `norm_sparseGrad_sub_fullGrad_le_of_mem_goodGroupSample`: deterministic uniform gradient error
  bounds over `θ ∈ Θ` for any sample `S ∈ Representation.goodGroupSample G m δ`.
* `uniform_gradient_approximation_min`, `uniform_gradient_approximation`, and
  `uniform_gradient_approximation_sSup`: high-probability (`≥ 1 - δ`) uniform gradient
  approximation bounds over `Θ` (and for `sSup` over `Θ` when `Θ.Nonempty`) under
  `Representation.groupSampleMeasure G m`.

## Source correspondence

From `main.tex` (`arXiv:2609.08133v2`):
* Augmented gradient formulas and sparse-to-full operator discrepancy identity:
  `sparseGrad_sub_fullGrad_eq_average`.
* Uniform sparse-to-full gradient approximation:
  `norm_sparseGrad_sub_fullGrad_le_of_mem_goodGroupSample_min`,
  `norm_sparseGrad_sub_fullGrad_le_of_mem_goodGroupSample`,
  `uniform_gradient_approximation_min`, `uniform_gradient_approximation`,
  `uniform_gradient_approximation_sSup`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2609_08133

/-! ### 1. Operator Identity for the Sparse-to-Full Gradient Discrepancy -/

section GradientIdentity

/-- Operator representation of the sparse-to-full augmented gradient discrepancy: when the
parameter-gradient fields `z ↦ gradient (loss i z) θ` are represented by `h i : H` in an RKHS
carrying a unitary pullback representation `U`, the difference between the sparse and full
augmented gradients at `θ` equals the sample average of
`((Representation.sampleGroupAverage U hU S - Representation.fullGroupAverage U hU) (h i))`
evaluated at `x i`. -/
theorem sparseGrad_sub_fullGrad_eq_average
    {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X E]
    (U : Representation ℝ G H)
    (hU : ∀ (g : G) (h₁ h₂ : H), ⟪U g h₁, U g h₂⟫_ℝ = ⟪h₁, h₂⟫_ℝ)
    (hU_act : ∀ (g : G) (h : H) (z : X), (U g h) z = h (g⁻¹ • z))
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {m : ℕ} {S : Fin m → G} {θ : E}
    (hdiff : ∀ (i : Fin n) (g : G), DifferentiableAt ℝ (loss i (g • x i)) θ)
    (h : Fin n → H)
    (hh : ∀ (i : Fin n) (z : X), h i z = gradient (loss i z) θ) :
    sparseAugmentedGrad n loss x S θ - fullAugmentedGrad (G := G) n loss x θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        ((Representation.sampleGroupAverage U hU S - Representation.fullGroupAverage U hU) (h i))
          (x i) := by
  have hsparse : sparseAugmentedGrad n loss x S θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (Representation.sampleGroupAverage U hU S (h i)) (x i) := by
    rw [sparseAugmentedGrad_eq (fun i j ↦ hdiff i (S j)), Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Representation.sampleGroupAverage_apply, RKHS.coe_smul, Pi.smul_apply]
    congr 1
    have heval : (∑ j : Fin m, U (S j)⁻¹ (h i)) (x i) =
        ∑ j : Fin m, (U (S j)⁻¹ (h i)) (x i) := by
      simpa only [RKHS.eval_apply] using
        map_sum (RKHS.eval H (x i)) (fun j : Fin m ↦ U (S j)⁻¹ (h i)) Finset.univ
    rw [heval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hU_act, inv_inv, hh]
  have hfull : fullAugmentedGrad (G := G) n loss x θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (Representation.fullGroupAverage U hU (h i)) (x i) := by
    rw [fullAugmentedGrad_eq hdiff, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Representation.fullGroupAverage_apply, RKHS.coe_smul, Pi.smul_apply]
    congr 1
    have heval : (∑ g : G, U g (h i)) (x i) = ∑ g : G, (U g (h i)) (x i) := by
      simpa only [RKHS.eval_apply] using
        map_sum (RKHS.eval H (x i)) (fun g : G ↦ U g (h i)) Finset.univ
    rw [heval]
    have hact : ∑ g : G, (U g (h i)) (x i) = ∑ g : G, gradient (loss i (g • x i)) θ := by
      calc ∑ g : G, (U g (h i)) (x i)
          = ∑ g : G, h i (g⁻¹ • x i) := Finset.sum_congr rfl fun g _ ↦ hU_act g (h i) (x i)
        _ = ∑ g : G, h i (g • x i) := by
            simpa using Equiv.sum_comp (Equiv.inv G) (fun g : G ↦ h i (g • x i))
        _ = ∑ g : G, gradient (loss i (g • x i)) θ :=
            Finset.sum_congr rfl fun g _ ↦ hh i (g • x i)
    exact hact.symm
  rw [hsparse, hfull, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_apply, RKHS.coe_sub, Pi.sub_apply]

end GradientIdentity

/-! ### 2. Deterministic and High-Probability Uniform Gradient Bounds -/

section UniformBounds

/-- Deterministic sharp (`min 1 ...`) uniform gradient approximation bound on the good sampling
event `Representation.goodGroupSample G m δ`. -/
theorem norm_sparseGrad_sub_fullGrad_le_of_mem_goodGroupSample_min
    {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {Θ : Set E} {C_H B_H : ℝ}
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H)
    (hdiff : ∀ (i : Fin n) (g : G) (θ : E), θ ∈ Θ → DifferentiableAt ℝ (loss i (g • x i)) θ)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} {S : Fin m → G}
    (hS : S ∈ Representation.goodGroupSample G m δ)
    {θ : E} (hθ : θ ∈ Θ) :
    ‖sparseAugmentedGrad n loss x S θ - fullAugmentedGrad (G := G) n loss x θ‖ ≤
      C_H * B_H * min 1 (Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ))) := by
  classical
  have hC0 : 0 ≤ C_H := hRKHS.nonneg_C
  obtain ⟨U, hU_act, hU⟩ := hRKHS.exists_unitary
  let h : Fin n → H := fun i ↦ (hRKHS.grad_mem i θ hθ).choose
  have hh : ∀ (i : Fin n) (z : X), h i z = gradient (loss i z) θ :=
    fun i ↦ (hRKHS.grad_mem i θ hθ).choose_spec
  let D : H →L[ℝ] H :=
    Representation.sampleGroupAverage U hU S - Representation.fullGroupAverage U hU
  have heq : sparseAugmentedGrad n loss x S θ - fullAugmentedGrad (G := G) n loss x θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (D (h i)) (x i) :=
    sparseGrad_sub_fullGrad_eq_average U hU hU_act (fun i g ↦ hdiff i g θ hθ) h hh
  let τ : ℝ := min 1 (Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)))
  have hτ0 : 0 ≤ τ := le_min zero_le_one (Real.sqrt_nonneg _)
  have hD : ‖D‖ ≤ τ :=
    Representation.norm_sampleGroupAverage_sub_fullGroupAverage_le_of_mem_goodGroupSample
      U hU hm hS
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  calc ‖sparseAugmentedGrad n loss x S θ - fullAugmentedGrad (G := G) n loss x θ‖
      = ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (D (h i)) (x i)‖ := by rw [heq]
    _ = (n : ℝ)⁻¹ * ‖∑ i : Fin n, (D (h i)) (x i)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hn0]
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(D (h i)) (x i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hn0
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, C_H * ‖D (h i)‖ := by
        gcongr with i
        exact hRKHS.eval_le (D (h i)) (x i)
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, C_H * (‖D‖ * ‖h i‖) := by
        gcongr with i
        exact D.le_opNorm (h i)
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, C_H * (τ * ‖h i‖) := by
        gcongr
    _ = C_H * τ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i‖) := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]
        ring
    _ ≤ C_H * τ * B_H := by
        gcongr
        exact hRKHS.avg_norm_le θ hθ h hh
    _ = C_H * B_H * τ := by ring

/-- Deterministic square-root uniform gradient approximation bound on the good sampling event
`Representation.goodGroupSample G m δ`. -/
theorem norm_sparseGrad_sub_fullGrad_le_of_mem_goodGroupSample
    {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {Θ : Set E} {C_H B_H : ℝ}
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H)
    (hdiff : ∀ (i : Fin n) (g : G) (θ : E), θ ∈ Θ → DifferentiableAt ℝ (loss i (g • x i)) θ)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} {S : Fin m → G}
    (hS : S ∈ Representation.goodGroupSample G m δ)
    {θ : E} (hθ : θ ∈ Θ) :
    ‖sparseAugmentedGrad n loss x S θ - fullAugmentedGrad (G := G) n loss x θ‖ ≤
      C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)) := by
  have hCB : 0 ≤ C_H * B_H := mul_nonneg hRKHS.nonneg_C hRKHS.nonneg_B
  exact (norm_sparseGrad_sub_fullGrad_le_of_mem_goodGroupSample_min hRKHS hdiff hm hS hθ).trans
    (mul_le_mul_of_nonneg_left (min_le_right 1 _) hCB)

/-- Sharp (`min 1 ...`) high-probability uniform sparse-to-full gradient approximation over `Θ`:
with probability at least `1 - δ` under `m` i.i.d. uniform draws from `G`, the gradient discrepancy
`‖sparseAugmentedGrad n loss x S θ - fullAugmentedGrad (G := G) n loss x θ‖` is uniformly bounded
for all `θ ∈ Θ`. -/
theorem uniform_gradient_approximation_min
    {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {Θ : Set E} {C_H B_H : ℝ}
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H)
    (hdiff : ∀ (i : Fin n) (g : G) (θ : E), θ ∈ Θ → DifferentiableAt ℝ (loss i (g • x i)) θ)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Representation.groupSampleMeasure G m).real
      {S : Fin m → G | ∀ θ ∈ Θ,
        ‖sparseAugmentedGrad n loss x S θ - fullAugmentedGrad (G := G) n loss x θ‖ ≤
          C_H * B_H * min 1 (Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ)))} :=
  (Representation.measureReal_goodGroupSample_ge (G := G) hm hδ).trans
    (measureReal_mono fun _ hS _ hθ ↦
      norm_sparseGrad_sub_fullGrad_le_of_mem_goodGroupSample_min hRKHS hdiff hm hS hθ)

/-- High-probability uniform sparse-to-full gradient approximation over `Θ`: with probability at
least `1 - δ` under `m` i.i.d. uniform draws from `G`,
`‖sparseAugmentedGrad n loss x S θ - fullAugmentedGrad (G := G) n loss x θ‖ ≤
C_H * B_H * √(8 / (3 * m) * log (2 * |G| / δ))` simultaneously for all `θ ∈ Θ`. -/
theorem uniform_gradient_approximation
    {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {Θ : Set E} {C_H B_H : ℝ}
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H)
    (hdiff : ∀ (i : Fin n) (g : G) (θ : E), θ ∈ Θ → DifferentiableAt ℝ (loss i (g • x i)) θ)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Representation.groupSampleMeasure G m).real
      {S : Fin m → G | ∀ θ ∈ Θ,
        ‖sparseAugmentedGrad n loss x S θ - fullAugmentedGrad (G := G) n loss x θ‖ ≤
          C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ))} :=
  (Representation.measureReal_goodGroupSample_ge (G := G) hm hδ).trans
    (measureReal_mono fun _ hS _ hθ ↦
      norm_sparseGrad_sub_fullGrad_le_of_mem_goodGroupSample hRKHS hdiff hm hS hθ)

/-- Supremum form of the high-probability uniform sparse-to-full gradient approximation over a
nonempty parameter domain `Θ`: with probability at least `1 - δ` under `m` i.i.d. uniform draws
from `G`, the image of
`θ ↦ ‖sparseAugmentedGrad n loss x S θ - fullAugmentedGrad (G := G) n loss x θ‖` over `Θ` is
bounded above and its `sSup` is at most `C_H * B_H * √(8 / (3 * m) * log (2 * |G| / δ))`. -/
theorem uniform_gradient_approximation_sSup
    {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {Θ : Set E} {C_H B_H : ℝ}
    (hRKHS : IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H)
    (hΘ : Θ.Nonempty)
    (hdiff : ∀ (i : Fin n) (g : G) (θ : E), θ ∈ Θ → DifferentiableAt ℝ (loss i (g • x i)) θ)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Representation.groupSampleMeasure G m).real
      {S : Fin m → G |
        BddAbove ((fun θ ↦ ‖sparseAugmentedGrad n loss x S θ -
          fullAugmentedGrad (G := G) n loss x θ‖) '' Θ) ∧
        sSup ((fun θ ↦ ‖sparseAugmentedGrad n loss x S θ -
          fullAugmentedGrad (G := G) n loss x θ‖) '' Θ) ≤
          C_H * B_H * Real.sqrt (8 / (3 * (m : ℝ)) * Real.log (2 * Fintype.card G / δ))} := by
  refine (uniform_gradient_approximation hRKHS hdiff hm hδ).trans (measureReal_mono fun S hS ↦ ?_)
  refine ⟨⟨_, by rintro _ ⟨θ, hθ, rfl⟩; exact hS θ hθ⟩, ?_⟩
  exact csSup_le (hΘ.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact hS θ hθ)

end UniformBounds

end Papers.arxiv_2609_08133

end
