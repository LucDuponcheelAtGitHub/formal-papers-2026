module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.RelaxationTime
public import Papers.arxiv_2610_25391.SpinPrimitives

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Dirichlet Forms, Markov Chain Comparison, Mixing Time, and Product Tensorization

Dirichlet forms, spectral gaps, relaxation times, block heat-bath kernels, single-site Glauber
dynamics on positive-mass configurations, `lem:Markov-chain-comparison`,
`lem:relaxation-time-to-mixing-time`, `fact:tensor-product-entropic-factoriation`, and
`rem:variance-tensorization` for `arXiv:2610.25391v2`. All declarations reside in
`namespace Papers.arxiv_2610_25391`.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_25391

/-! ### 1. Dirichlet forms, spectral gaps, and finite-state observables -/

section DirichletForms
variable {S : Type*} [Fintype S]

/-- Expectation `∑ x, μ x * f x` on a finite state space `S`. -/
def markovExpect (μ f : S → ℝ) : ℝ := ∑ x : S, μ x * f x

/-- Variance `E_μ[f²] - (E_μ[f])²` on a finite state space `S`. -/
def markovVar (μ f : S → ℝ) : ℝ := markovExpect μ (fun x ↦ f x ^ 2) - (markovExpect μ f) ^ 2

lemma markovVar_eq_l2Inner_sub {μ : S → ℝ} (hμ : IsProbDist μ) (f : S → ℝ) :
    markovVar μ f =
      l2Inner μ (fun x ↦ f x - markovExpect μ f) (fun x ↦ f x - markovExpect μ f) := by
  set m := markovExpect μ f
  have h1 (x) : μ x * ((f x - m) * (f x - m)) =
      μ x * f x ^ 2 - 2 * m * (μ x * f x) + m ^ 2 * μ x := by ring
  simp only [l2Inner_def, h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ.sum_eq_one, mul_one]
  simp only [markovVar, markovExpect, m]; ring

lemma markovVar_nonneg {μ : S → ℝ} (hμ : IsProbDist μ) (f : S → ℝ) : 0 ≤ markovVar μ f :=
  markovVar_eq_l2Inner_sub hμ f ▸ l2Inner_self_nonneg hμ.nonneg _

/-- Bilinear Dirichlet form `(1 / 2) ∑_{x, y} μ(x) L(x, y) (f(x) - f(y)) (g(x) - g(y))`. -/
noncomputable def spinDirichletForm (μ : S → ℝ) (L : Matrix S S ℝ) (f g : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, μ x * L x y * (f x - f y) * (g x - g y)

lemma spinDirichletForm_def (μ : S → ℝ) (L : Matrix S S ℝ) (f g : S → ℝ) :
    spinDirichletForm μ L f g =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, μ x * L x y * (f x - f y) * (g x - g y) := rfl

/-- Dirichlet energy `E_L(f, f)` of an observable `f`. -/
noncomputable def spinDirichletEnergy (μ : S → ℝ) (L : Matrix S S ℝ) (f : S → ℝ) : ℝ :=
  spinDirichletForm μ L f f

lemma spinDirichletEnergy_def (μ : S → ℝ) (L : Matrix S S ℝ) (f : S → ℝ) :
    spinDirichletEnergy μ L f = spinDirichletForm μ L f f := rfl

lemma spinDirichletForm_sub_const (μ : S → ℝ) (L : Matrix S S ℝ) (f g : S → ℝ) (c d : ℝ) :
    spinDirichletForm μ L (fun x ↦ f x - c) (fun x ↦ g x - d) = spinDirichletForm μ L f g :=
  congrArg _ (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)

/-- Inner-product identity for a reversible generator or transition matrix. -/
theorem spinDirichletForm_eq_neg_sum_generator {μ : S → ℝ} {L : Matrix S S ℝ}
    (hrev : ∀ x y, μ x * L x y = μ y * L y x) (f g : S → ℝ) :
    spinDirichletForm μ L f g = -∑ x : S, μ x * (g x * ∑ y : S, L x y * (f y - f x)) := by
  have h1 : (∑ x, ∑ y, μ x * L x y * (f x - f y) * (g x - g y)) =
      (∑ x, ∑ y, μ x * L x y * (f x - f y) * g x) +
      ∑ x, ∑ y, μ x * L x y * (f y - f x) * g y := by
    simp_rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ x, ∑ y, μ x * L x y * (f y - f x) * g y) =
      ∑ x, ∑ y, μ x * L x y * (f x - f y) * g x :=
    sum_comm.trans (sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [hrev x y])
  have hrhs : -∑ x : S, μ x * (g x * ∑ y : S, L x y * (f y - f x)) =
      ∑ x, ∑ y, μ x * L x y * (f x - f y) * g x := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [spinDirichletForm_def, h1, h2, hrhs]; ring

/-- For a reversible continuous-time generator `L` with zero row sums, `E_L(f, g) = -⟨L f, g⟩_μ`. -/
theorem spinDirichletForm_eq_neg_l2Inner {μ : S → ℝ} {L : Matrix S S ℝ}
    (hrev : ∀ x y, μ x * L x y = μ y * L y x) (hrow : ∀ x, ∑ y : S, L x y = 0) (f g : S → ℝ) :
    spinDirichletForm μ L f g = -l2Inner μ (L *ᵥ f) g := by
  rw [spinDirichletForm_eq_neg_sum_generator hrev, l2Inner_def]; congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [show (∑ y, L x y * (f y - f x)) = (L *ᵥ f) x by
    simp [mul_sub, sum_sub_distrib, ← sum_mul, hrow x, Matrix.mulVec, dotProduct]]; ring

/-- For a reversible row-stochastic matrix `P`, `E_P(f, g) = ⟨f, g⟩_μ - ⟨P f, g⟩_μ`. -/
theorem spinDirichletForm_eq_sub_l2Inner {μ : S → ℝ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P μ) (f g : S → ℝ) :
    spinDirichletForm μ P f g = l2Inner μ f g - l2Inner μ (P *ᵥ f) g := by
  rw [spinDirichletForm_eq_neg_sum_generator hrev, l2Inner_def, l2Inner_def,
    ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [show (∑ y, P x y * (f y - f x)) = (P *ᵥ f) x - f x by
    simp [mul_sub, sum_sub_distrib, ← sum_mul, hP.row_sum x, Matrix.mulVec, dotProduct]]; ring

/-- Variational Rayleigh–Ritz spectral gap `inf_{Var_μ(f) > 0} E_L(f, f) / Var_μ(f)`. -/
noncomputable def spinSpectralGap (μ : S → ℝ) (L : Matrix S S ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : S → ℝ, 0 < markovVar μ f ∧ r = spinDirichletEnergy μ L f / markovVar μ f}

/-- Relaxation time `T_rel(M) = Gap(M)⁻¹` from the variational spectral gap. -/
noncomputable def discRelaxationTime (μ : S → ℝ) (L : Matrix S S ℝ) : ℝ := (spinSpectralGap μ L)⁻¹

lemma discRelaxationTime_def (μ : S → ℝ) (L : Matrix S S ℝ) :
    discRelaxationTime μ L = (spinSpectralGap μ L)⁻¹ := rfl

lemma markovVar_le_of_spinSpectralGap {μ : S → ℝ} {L : Matrix S S ℝ} (hμ : IsProbDist μ)
    (hE : ∀ f : S → ℝ, 0 ≤ spinDirichletEnergy μ L f) (hgap : 0 < spinSpectralGap μ L)
    (f : S → ℝ) : markovVar μ f ≤ discRelaxationTime μ L * spinDirichletEnergy μ L f := by
  rcases eq_or_lt_of_le (markovVar_nonneg hμ f) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (inv_nonneg.mpr hgap.le) (hE f)
  · have hle := csInf_le (⟨0, by rintro _ ⟨g, hg, rfl⟩; exact div_nonneg (hE g) hg.le⟩ :
        BddBelow {r | ∃ g, 0 < markovVar μ g ∧ r = spinDirichletEnergy μ L g / markovVar μ g})
      ⟨f, hpos, rfl⟩
    rw [← spinSpectralGap, le_div_iff₀ hpos] at hle
    have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hgap.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hgap.ne', one_mul, ← discRelaxationTime] at hm

lemma discRelaxationTime_le_of_poincare {μ : S → ℝ} {L : Matrix S S ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hPoin : ∀ f : S → ℝ, markovVar μ f ≤ C * spinDirichletEnergy μ L f) :
    discRelaxationTime μ L ≤ C := by
  by_cases hne : ∃ f : S → ℝ, 0 < markovVar μ f
  · obtain ⟨f₀, hf₀⟩ := hne
    have hC_pos : 0 < C := by
      by_contra hC0; have hP := hPoin f₀
      rw [le_antisymm (not_lt.mp hC0) hC, zero_mul] at hP; linarith
    have hgap : 1 / C ≤ spinSpectralGap μ L := le_csInf ⟨_, f₀, hf₀, rfl⟩ <| by
      rintro _ ⟨f, hf, rfl⟩; rw [div_le_div_iff₀ hC_pos hf, one_mul, mul_comm]; exact hPoin f
    exact (inv_anti₀ (div_pos one_pos hC_pos) hgap).trans_eq (by rw [one_div, inv_inv])
  · have hS : {r | ∃ f : S → ℝ, 0 < markovVar μ f ∧
        r = spinDirichletEnergy μ L f / markovVar μ f} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨f, hf, _⟩ ↦ hne ⟨f, hf⟩
    rw [discRelaxationTime, spinSpectralGap, hS, Real.sInf_empty, inv_zero]; exact hC

section SpectralBridge
variable [DecidableEq S]

lemma absSpectralGap_mul_markovVar_le_spinDirichletEnergy {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (f : S → ℝ) :
    P.absSpectralGap * markovVar π f ≤ spinDirichletEnergy π P f := by
  set g : S → ℝ := fun x ↦ f x - markovExpect π f
  have hm : l2Inner π g (fun _ ↦ 1) = 0 := by
    simp [l2Inner_def, mul_sub, sum_sub_distrib, ← sum_mul, hπ_prob.sum_eq_one, g, markovExpect]
  have hc := Matrix.l2Inner_pow_mulVec_le hP hrev hπ_prob hπ 1 hm
  simp only [pow_one, mul_one] at hc
  have hsq := sum_mul_sq_le_sq_mul_sq univ (fun x ↦ √(π x) * (P *ᵥ g) x) (fun x ↦ √(π x) * g x)
  have hL : ∑ x, (√(π x) * (P *ᵥ g) x) * (√(π x) * g x) = l2Inner π (P *ᵥ g) g :=
    sum_congr rfl fun x _ ↦ by rw [mul_mul_mul_comm, Real.mul_self_sqrt (hπ x).le]
  have hs (u : S → ℝ) : ∑ x, (√(π x) * u x) ^ 2 = l2Inner π u u :=
    sum_congr rfl fun x _ ↦ by rw [mul_pow, Real.sq_sqrt (hπ x).le, sq]
  rw [hL, hs, hs] at hsq
  have hgg := l2Inner_self_nonneg hπ_prob.nonneg g
  have hcs := le_of_sq_le_sq (hsq.trans (by nlinarith [Matrix.secondEigenvalueAbs_nonneg P]))
    (mul_nonneg (Matrix.secondEigenvalueAbs_nonneg P) hgg)
  have he : spinDirichletEnergy π P f = l2Inner π g g - l2Inner π (P *ᵥ g) g := by
    rw [spinDirichletEnergy_def, ← spinDirichletForm_sub_const π P f f (markovExpect π f) _,
      spinDirichletForm_eq_sub_l2Inner hP hrev]
  rw [he, markovVar_eq_l2Inner_sub hπ_prob f, Matrix.absSpectralGap_def]; linarith

theorem spinSpectralGap_eq_absSpectralGap [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (hpsd : ∀ w : S → ℝ, 0 ≤ l2Inner π w (P *ᵥ w)) :
    spinSpectralGap π P = P.absSpectralGap := by
  obtain ⟨f, r, hfne, hmean, heig, hreq⟩ :=
    Matrix.exists_meanZero_eigenvector_abs_eq_secondEigenvalueAbs hP hrev hπ_prob hπ
  have hf_pos : 0 < l2Inner π f f := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, f x₀ ≠ 0 := by by_contra h0; push Not at h0; exact hfne (funext h0)
    exact lt_of_lt_of_le (mul_pos (hπ x₀) (mul_self_pos.mpr hx₀))
      (single_le_sum (fun y _ ↦ mul_nonneg (hπ y).le (mul_self_nonneg (f y))) (mem_univ x₀))
  have hr_eq : r = P.secondEigenvalueAbs := by
    have h0 := hpsd f; rw [heig, l2Inner_comm, l2Inner_smul_left] at h0
    rwa [← abs_of_nonneg (nonneg_of_mul_nonneg_left h0 hf_pos)]
  have hvar_eq : markovVar π f = l2Inner π f f := by
    have hm : markovExpect π f = 0 := by simpa [markovExpect, l2Inner_def, mul_one] using hmean
    rw [markovVar, hm]; simp [markovExpect, l2Inner_def, sq]
  have henergy : spinDirichletEnergy π P f = P.absSpectralGap * markovVar π f := by
    rw [spinDirichletEnergy_def, spinDirichletForm_eq_sub_l2Inner hP hrev f f, heig,
      l2Inner_smul_left, hr_eq, ← hvar_eq, Matrix.absSpectralGap_def]; ring
  have hlb : ∀ x ∈ {r | ∃ g : S → ℝ,
      0 < markovVar π g ∧ r = spinDirichletEnergy π P g / markovVar π g}, P.absSpectralGap ≤ x :=
    fun _ ⟨g, hg, hr⟩ ↦ hr ▸ (le_div_iff₀ hg).mpr
      (absSpectralGap_mul_markovVar_le_spinDirichletEnergy hP hrev hπ_prob hπ g)
  exact le_antisymm (csInf_le ⟨P.absSpectralGap, hlb⟩
    ⟨f, hvar_eq ▸ hf_pos, by rw [henergy, mul_div_cancel_right₀ _ (hvar_eq ▸ hf_pos).ne']⟩)
    (le_csInf ⟨_, _, hvar_eq ▸ hf_pos, rfl⟩ hlb)

theorem discRelaxationTime_eq_relaxationTime [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (hpsd : ∀ w : S → ℝ, 0 ≤ l2Inner π w (P *ᵥ w)) :
    discRelaxationTime π P = P.relaxationTime := by
  rw [discRelaxationTime, Matrix.relaxationTime_def, one_div,
    spinSpectralGap_eq_absSpectralGap hP hrev hπ_prob hπ hpsd]

end SpectralBridge
end DirichletForms

/-! ### 2. Block heat-bath kernels and conditional variance identities -/

section HeatBathKernels
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Markov transition kernel `K_S(x, y) = μ(y | y(Sᶜ) = x(Sᶜ))` of the block heat-bath update. -/
noncomputable def blockHeatBathKernel (μ : (V → Fin q) → ℝ) (S : Finset V) :
    Matrix (V → Fin q) (V → Fin q) ℝ := fun x y ↦ condSpinDist μ Sᶜ (fun v ↦ x v.1) y

/-- Dirichlet energy `E_{K_S}(f, f)` of the block heat-bath kernel `K_S`. -/
noncomputable def blockHeatBathDirichlet (μ : (V → Fin q) → ℝ) (S : Finset V)
    (f : (V → Fin q) → ℝ) : ℝ := spinDirichletEnergy μ (blockHeatBathKernel μ S) f

private lemma condSpinDist_apply_of (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q)
    {x : V → Fin q} (hx : ∀ v : Λ, x v.1 = τ v) : condSpinDist μ Λ τ x = μ x / pinMass μ Λ τ := by
  rw [condSpinDist_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma condSpinDist_apply_of_not (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q)
    {x : V → Fin q} (hx : ¬ ∀ v : Λ, x v.1 = τ v) : condSpinDist μ Λ τ x = 0 := by
  rw [condSpinDist_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma sum_fiber_eq_zero_of_pinMass_zero {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {Λ : Finset V} {τ : Λ → Fin q} (h0 : pinMass μ Λ τ = 0) (g : (V → Fin q) → ℝ) :
    ∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : Λ, x v.1 = τ v), μ x * g x = 0 :=
  sum_eq_zero fun x hx ↦ by rw [eq_zero_of_pinMass_eq_zero hμ h0 (mem_filter.mp hx).2, zero_mul]

lemma blockHeatBathKernel_nonneg {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (S : Finset V)
    (x y : V → Fin q) : 0 ≤ blockHeatBathKernel μ S x y := by
  rw [blockHeatBathKernel, condSpinDist_def]; dsimp only
  split_ifs <;> [exact div_nonneg (hμ y) (pinMass_nonneg hμ _ _); exact le_rfl]

lemma blockHeatBathKernel_mulVec (μ : (V → Fin q) → ℝ) (S : Finset V) (f : (V → Fin q) → ℝ) :
    blockHeatBathKernel μ S *ᵥ f = blockHeatBath μ S f := by
  ext x; simp [Matrix.mulVec, dotProduct, blockHeatBathKernel, blockHeatBath_def, spinExpect_def]

lemma isReversibleMeasure_blockHeatBathKernel (μ : (V → Fin q) → ℝ) (S : Finset V) :
    IsReversibleMeasure (blockHeatBathKernel μ S) μ := fun x y ↦ by
  simp only [blockHeatBathKernel, condSpinDist_def]; split_ifs with hy hx hx
  · rw [show (fun v : (Sᶜ : Finset V) ↦ x v.1) = (fun v ↦ y v.1) from funext fun v ↦ (hy v).symm]
    ring
  · exact False.elim (hx fun v ↦ (hy v).symm)
  · exact False.elim (hy fun v ↦ (hx v).symm)
  · simp

lemma sum_mul_blockHeatBathKernel {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (S : Finset V)
    (x : V → Fin q) : ∑ y : V → Fin q, μ x * blockHeatBathKernel μ S x y = μ x := by
  rcases eq_or_lt_of_le (hμ x) with hx0 | hx_pos
  · simp [← hx0]
  · rw [← mul_sum, show ∑ y, blockHeatBathKernel μ S x y = 1 from by
      simp only [blockHeatBathKernel, condSpinDist_def, sum_ite, sum_const_zero, add_zero]
      rw [← sum_div]; exact div_self (pinMass_pos_of_pos hμ hx_pos).ne', mul_one]

private lemma blockHeatBath_eq_on_fiber (μ : (V → Fin q) → ℝ) (S : Finset V) (f : (V → Fin q) → ℝ)
    {τ : (Sᶜ : Finset V) → Fin q} {x : V → Fin q}
    (hx : x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : (Sᶜ : Finset V), x v.1 = τ v)) :
    blockHeatBath μ S f x = spinExpect (condSpinDist μ Sᶜ τ) f := by
  simp only [blockHeatBath_def, show (fun v : (Sᶜ : Finset V) ↦ x v.1) = τ from
    funext (mem_filter.mp hx).2]

private lemma sum_filter_blockHeatBath_sq (μ : (V → Fin q) → ℝ) (S : Finset V)
    (f : (V → Fin q) → ℝ) (τ : (Sᶜ : Finset V) → Fin q) :
    ∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : (Sᶜ : Finset V), x v.1 = τ v),
      μ x * blockHeatBath μ S f x ^ 2 =
    pinMass μ Sᶜ τ * spinExpect (condSpinDist μ Sᶜ τ) f ^ 2 := by
  rw [sum_congr rfl fun x hx ↦ by rw [blockHeatBath_eq_on_fiber μ S f hx], ← sum_mul, ← pinMass_def]

lemma l2Inner_blockHeatBath_eq_spinExpect_sq {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (S : Finset V) (f : (V → Fin q) → ℝ) :
    spinExpect μ (fun x ↦ f x * blockHeatBath μ S f x) =
      spinExpect μ (fun x ↦ (blockHeatBath μ S f x) ^ 2) := by
  rw [spinExpect_def, ← sum_fiberwise_pin (fun x ↦ μ x * (f x * blockHeatBath μ S f x)) Sᶜ,
    spinExpect_def, ← sum_fiberwise_pin (fun x ↦ μ x * (blockHeatBath μ S f x) ^ 2) Sᶜ]
  refine sum_congr rfl fun τ _ ↦ ?_
  by_cases h0 : pinMass μ Sᶜ τ = 0
  · rw [sum_fiber_eq_zero_of_pinMass_zero hμ h0, sum_fiber_eq_zero_of_pinMass_zero hμ h0]
  · have hL : (∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : (Sᶜ : Finset V), x v.1 = τ v),
        μ x * (f x * blockHeatBath μ S f x)) = (∑ x ∈ univ.filter (fun x : V → Fin q ↦
          ∀ v : (Sᶜ : Finset V), x v.1 = τ v), μ x * f x) * spinExpect (condSpinDist μ Sᶜ τ) f := by
      rw [sum_mul]
      exact sum_congr rfl fun x hx ↦ by rw [blockHeatBath_eq_on_fiber μ S f hx, mul_assoc]
    rw [sum_filter_blockHeatBath_sq, hL, spinExpect_condSpinDist_eq_div]; field_simp [h0]

lemma condSpinVar_nonneg {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (S : Finset V)
    (f : (V → Fin q) → ℝ) : 0 ≤ condSpinVar μ S f :=
  sum_nonneg fun τ _ ↦ by
    by_cases h0 : pinMass μ Sᶜ τ = 0
    · simp [marginalSpinDist_def, h0]
    · exact mul_nonneg (pinMass_nonneg hμ.nonneg Sᶜ τ) (spinVar_nonneg (isProbDist_condSpinDist hμ
        (lt_of_le_of_ne (pinMass_nonneg hμ.nonneg Sᶜ τ) (Ne.symm h0))) f)

private lemma spinExpect_sub_blockHeatBath {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (S : Finset V) (f : (V → Fin q) → ℝ) :
    spinExpect μ (fun x ↦ f x ^ 2 - f x * blockHeatBath μ S f x) =
      spinExpect μ (fun x ↦ f x ^ 2) - spinExpect μ (fun x ↦ (blockHeatBath μ S f x) ^ 2) := by
  rw [spinExpect_def]; simp_rw [mul_sub]; rw [sum_sub_distrib, ← spinExpect_def, ← spinExpect_def,
    l2Inner_blockHeatBath_eq_spinExpect_sq hμ S f]

/-- Key identity: `E_{τ ~ μ_{V \ S}}[Var_{μ^τ}(f)] = E_μ[f² - f · K_S f]`. -/
theorem condSpinVar_eq_spinExpect_sub_blockHeatBath {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (S : Finset V) (f : (V → Fin q) → ℝ) :
    condSpinVar μ S f = spinExpect μ (fun x ↦ f x ^ 2 - f x * blockHeatBath μ S f x) := by
  rw [spinExpect_sub_blockHeatBath hμ S f, condSpinVar_def, spinExpect_def,
    ← sum_fiberwise_pin (fun x ↦ μ x * f x ^ 2) Sᶜ, spinExpect_def,
    ← sum_fiberwise_pin (fun x ↦ μ x * (blockHeatBath μ S f x) ^ 2) Sᶜ, ← sum_sub_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  by_cases h0 : pinMass μ Sᶜ τ = 0
  · simp only [marginalSpinDist_def, h0, zero_mul]
    rw [sum_fiber_eq_zero_of_pinMass_zero hμ h0, sum_fiber_eq_zero_of_pinMass_zero hμ h0, sub_zero]
  · rw [sum_filter_blockHeatBath_sq, marginalSpinDist_def, spinVar_def, mul_sub,
      spinExpect_condSpinDist_eq_div, mul_div_cancel₀ _ h0]

/-- Conditional variance equals the Dirichlet energy of the block heat-bath kernel `K_S`. -/
theorem condSpinVar_eq_spinDirichletEnergy_blockHeatBathKernel {μ : (V → Fin q) → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (S : Finset V) (f : (V → Fin q) → ℝ) :
    condSpinVar μ S f = spinDirichletEnergy μ (blockHeatBathKernel μ S) f := by
  rw [condSpinVar_eq_spinExpect_sub_blockHeatBath hμ S f, spinDirichletEnergy_def,
    spinDirichletForm_eq_neg_sum_generator (isReversibleMeasure_blockHeatBathKernel μ S),
    ← sum_neg_distrib, spinExpect_def]
  refine sum_congr rfl fun x _ ↦ ?_
  have hm := congrFun (blockHeatBathKernel_mulVec μ S f) x
  have hs : μ x * ∑ y, blockHeatBathKernel μ S x y = μ x :=
    (mul_sum _ _ _).trans (sum_mul_blockHeatBathKernel hμ S x)
  simp only [Matrix.mulVec, dotProduct] at hm
  simp only [mul_sub, sum_sub_distrib, hm, ← sum_mul]; linear_combination -(f x ^ 2) * hs

/-- Law of total variance: `Var_μ(f) = E_μ[Var(f | Sᶜ)] + Var_μ(K_S f)`. -/
theorem spinVar_eq_condSpinVar_add {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (S : Finset V)
    (f : (V → Fin q) → ℝ) :
    spinVar μ f = condSpinVar μ S f + spinVar μ (blockHeatBath μ S f) := by
  rw [condSpinVar_eq_spinExpect_sub_blockHeatBath hμ.nonneg S f,
    spinExpect_sub_blockHeatBath hμ.nonneg S f, spinVar_def, spinVar_def,
    spinExpect_blockHeatBath hμ S f]; ring

end HeatBathKernels

/-! ### 3. Single-site Glauber dynamics on positive-mass configurations -/

section GlauberDynamics
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Restriction of `μ` to the positive-mass state space `Ω = {x : V → Fin q // 0 < μ x}`. -/
def supportLaw (μ : (V → Fin q) → ℝ) (x : {x : V → Fin q // 0 < μ x}) : ℝ := μ x.1

omit [Fintype V] [DecidableEq V] in
lemma supportLaw_apply (μ : (V → Fin q) → ℝ) (x : {x : V → Fin q // 0 < μ x}) :
    supportLaw μ x = μ x.1 := rfl

omit [Fintype V] [DecidableEq V] in
private noncomputable def extendSupport (μ : (V → Fin q) → ℝ)
    (g : {x : V → Fin q // 0 < μ x} → ℝ) : (V → Fin q) → ℝ :=
  fun x ↦ by classical exact if hx : 0 < μ x then g ⟨x, hx⟩ else 0

omit [Fintype V] [DecidableEq V] in
private lemma extendSupport_apply {μ : (V → Fin q) → ℝ}
    (g : {x : V → Fin q // 0 < μ x} → ℝ) (x : {x : V → Fin q // 0 < μ x}) :
    extendSupport μ g x.1 = g x := by
  dsimp only [extendSupport]; classical split_ifs with h <;> [rfl; exact absurd x.2 h]

private lemma sum_support_eq {μ : (V → Fin q) → ℝ} (g : (V → Fin q) → ℝ)
    (hg : ∀ x, ¬ 0 < μ x → g x = 0) :
    (∑ x : {x : V → Fin q // 0 < μ x}, g x.1) = ∑ x : V → Fin q, g x := by
  have hsub : (∑ x : {x : V → Fin q // 0 < μ x}, g x.1) =
      ∑ x ∈ univ.filter (fun x : V → Fin q ↦ 0 < μ x), g x :=
    (Finset.sum_subtype (univ.filter (fun x : V → Fin q ↦ 0 < μ x)) (fun _ ↦ by simp) g).symm
  rw [hsub, ← sum_filter_add_sum_filter_not univ (fun x : V → Fin q ↦ 0 < μ x) g,
    sum_eq_zero fun x hx ↦ hg x (mem_filter.mp hx).2, add_zero]

lemma isProbDist_supportLaw {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) :
    IsProbDist (supportLaw μ) :=
  ⟨fun x ↦ x.2.le, (sum_support_eq (μ := μ) μ fun x hx ↦
    le_antisymm (not_lt.mp hx) (hμ.nonneg x)).trans hμ.sum_eq_one⟩

/-- Unbundled single-site Glauber kernel `P_GD = |V|⁻¹ ∑_{v ∈ V} K_v` on `V → Fin q`. -/
noncomputable def glauberKernel (μ : (V → Fin q) → ℝ) : Matrix (V → Fin q) (V → Fin q) ℝ :=
  fun x y ↦ (1 / (Fintype.card V : ℝ)) * ∑ v : V, blockHeatBathKernel μ {v} x y

/-- Discrete-time single-site Glauber Markov chain `P_GD` on positive-mass configurations. -/
noncomputable def glauberTransition (μ : (V → Fin q) → ℝ) :
    Matrix {x : V → Fin q // 0 < μ x} {x : V → Fin q // 0 < μ x} ℝ :=
  fun x y ↦ glauberKernel μ x.1 y.1

private lemma blockHeatBathKernel_eq_zero_of_not_pos {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (S : Finset V) (x : V → Fin q) {y : V → Fin q} (hy : ¬ 0 < μ y) :
    blockHeatBathKernel μ S x y = 0 := by
  simp [blockHeatBathKernel, condSpinDist_def, le_antisymm (not_lt.mp hy) (hμ y)]

theorem isStochasticMatrix_glauberTransition [Nonempty V] {μ : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) : IsStochasticMatrix (glauberTransition μ) := by
  refine ⟨fun x y ↦ mul_nonneg (by positivity)
    (sum_nonneg fun v _ ↦ blockHeatBathKernel_nonneg hμ.nonneg {v} x.1 y.1), fun x ↦ ?_⟩
  simp only [glauberTransition, glauberKernel, ← mul_sum]; rw [sum_comm]
  have hrow (v : V) :
      (∑ y : {y : V → Fin q // 0 < μ y}, blockHeatBathKernel μ {v} x.1 y.1) = 1 := by
    rw [sum_support_eq (μ := μ) (fun y ↦ blockHeatBathKernel μ {v} x.1 y)
      (fun _ hy ↦ blockHeatBathKernel_eq_zero_of_not_pos hμ.nonneg {v} x.1 hy)]
    simp only [blockHeatBathKernel, condSpinDist_def, sum_ite, sum_const_zero, add_zero, ← sum_div]
    exact div_self (pinMass_pos_of_pos hμ.nonneg x.2).ne'
  simp_rw [hrow, sum_const, card_univ, nsmul_eq_mul, mul_one, one_div]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem isReversibleMeasure_glauberTransition (μ : (V → Fin q) → ℝ) :
    IsReversibleMeasure (glauberTransition μ) (supportLaw μ) := fun x y ↦ by
  simp only [glauberTransition, glauberKernel, supportLaw]
  have hsum : μ x.1 * ∑ v : V, blockHeatBathKernel μ {v} x.1 y.1 =
      μ y.1 * ∑ v : V, blockHeatBathKernel μ {v} y.1 x.1 := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun v _ ↦ isReversibleMeasure_blockHeatBathKernel μ {v} x.1 y.1
  linear_combination (1 / (Fintype.card V : ℝ)) * hsum

theorem glauberTransition_psd {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (w : {x : V → Fin q // 0 < μ x} → ℝ) :
    0 ≤ l2Inner (supportLaw μ) w (glauberTransition μ *ᵥ w) := by
  set f := extendSupport μ w; have hfc := extendSupport_apply w
  have hmvec (x : {x : V → Fin q // 0 < μ x}) : (glauberTransition μ *ᵥ w) x =
      (1 / (Fintype.card V : ℝ)) * ∑ v : V, blockHeatBath μ {v} f x.1 := by
    simp only [Matrix.mulVec, dotProduct, glauberTransition, glauberKernel, ← hfc]
    simp_rw [mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine congrArg _ (sum_congr rfl fun v _ ↦ ?_)
    rw [sum_support_eq (fun y ↦ blockHeatBathKernel μ {v} x.1 y * f y) fun y hy ↦ by
      rw [blockHeatBathKernel_eq_zero_of_not_pos hμ {v} x.1 hy, zero_mul]]
    exact congrFun (blockHeatBathKernel_mulVec μ {v} f) x.1
  have hin : l2Inner (supportLaw μ) w (glauberTransition μ *ᵥ w) =
      (1 / (Fintype.card V : ℝ)) * ∑ v : V, spinExpect μ (fun x ↦ blockHeatBath μ {v} f x ^ 2) := by
    rw [l2Inner_def]; simp_rw [supportLaw, ← hfc, hmvec]
    rw [sum_support_eq (fun x ↦ μ x * (f x * ((1 / (Fintype.card V : ℝ)) *
      ∑ v : V, blockHeatBath μ {v} f x))) fun x hx ↦ by
      rw [le_antisymm (not_lt.mp hx) (hμ x), zero_mul]]
    simp_rw [← l2Inner_blockHeatBath_eq_spinExpect_sq hμ _ f, spinExpect_def, mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  exact hin ▸ mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ spinExpect_nonneg hμ fun _ ↦ sq_nonneg _)

theorem glauberKernel_dirichletEnergy {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (f : (V → Fin q) → ℝ) :
    spinDirichletEnergy μ (glauberKernel μ) f =
      (1 / (Fintype.card V : ℝ)) * ∑ v : V, condSpinVar μ {v} f := by
  simp only [spinDirichletEnergy_def, spinDirichletForm_def, glauberKernel]
  have hterm (x y : V → Fin q) :
      μ x * ((1 / (Fintype.card V : ℝ)) * ∑ v : V, blockHeatBathKernel μ {v} x y) *
        (f x - f y) * (f x - f y) = (1 / (Fintype.card V : ℝ)) * ∑ v : V,
        (μ x * blockHeatBathKernel μ {v} x y * (f x - f y) * (f x - f y)) := by
    simp only [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm, ← mul_sum]
  rw [mul_left_comm (1 / 2 : ℝ)]
  refine congrArg ((1 / (Fintype.card V : ℝ)) * ·) ?_
  have hsum3 : (∑ x : V → Fin q, ∑ y : V → Fin q, ∑ v : V,
      μ x * blockHeatBathKernel μ {v} x y * (f x - f y) * (f x - f y)) =
      ∑ v : V, ∑ x : V → Fin q, ∑ y : V → Fin q,
        μ x * blockHeatBathKernel μ {v} x y * (f x - f y) * (f x - f y) := by
    calc
      (∑ x : V → Fin q, ∑ y : V → Fin q, ∑ v : V,
          μ x * blockHeatBathKernel μ {v} x y * (f x - f y) * (f x - f y))
          = ∑ x : V → Fin q, ∑ v : V, ∑ y : V → Fin q,
              μ x * blockHeatBathKernel μ {v} x y * (f x - f y) * (f x - f y) :=
            sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ v : V, ∑ x : V → Fin q, ∑ y : V → Fin q,
            μ x * blockHeatBathKernel μ {v} x y * (f x - f y) * (f x - f y) := sum_comm
  rw [hsum3, mul_sum]
  exact sum_congr rfl fun v _ ↦
    (condSpinVar_eq_spinDirichletEnergy_blockHeatBathKernel hμ {v} f).symm

theorem glauberTransition_dirichletEnergy {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (f : (V → Fin q) → ℝ) :
    spinDirichletEnergy (supportLaw μ) (glauberTransition μ) (fun x ↦ f x.1) =
      (1 / (Fintype.card V : ℝ)) * ∑ v : V, condSpinVar μ {v} f := by
  rw [← glauberKernel_dirichletEnergy hμ f, spinDirichletEnergy_def, spinDirichletForm_def,
    spinDirichletEnergy_def, spinDirichletForm_def]; congr 1
  have hinner (x : V → Fin q) :
      (∑ y : {y : V → Fin q // 0 < μ y},
        μ x * glauberKernel μ x y.1 * (f x - f y.1) * (f x - f y.1)) =
        ∑ y, μ x * glauberKernel μ x y * (f x - f y) * (f x - f y) :=
    sum_support_eq (μ := μ) (fun y ↦ μ x * glauberKernel μ x y * (f x - f y) * (f x - f y))
      fun y hy ↦ by simp [glauberKernel,
        sum_eq_zero fun v _ ↦ blockHeatBathKernel_eq_zero_of_not_pos hμ {v} x hy]
  simp_rw [supportLaw, glauberTransition, hinner]
  exact sum_support_eq (μ := μ)
    (fun x ↦ ∑ y, μ x * glauberKernel μ x y * (f x - f y) * (f x - f y))
    fun x hx ↦ sum_eq_zero fun y _ ↦ by
      rw [le_antisymm (not_lt.mp hx) (hμ x), zero_mul, zero_mul, zero_mul]

/-- Connectedness of the support `{x : V → Fin q // 0 < μ x}` under single-site updates. -/
def HasSingleSiteConnectedSupport (μ : (V → Fin q) → ℝ) : Prop :=
  ∀ x y : {x : V → Fin q // 0 < μ x},
    ∃ (m : ℕ) (γ : Fin (m + 1) → {x : V → Fin q // 0 < μ x}), γ 0 = x ∧ γ (Fin.last m) = y ∧
      ∀ i : Fin m, ∃ v : V, ∀ u : V, u ≠ v → (γ i.castSucc).1 u = (γ i.succ).1 u

private lemma glauberTransition_pos_of_differ_at_most_one {μ : (V → Fin q) → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) {x y : {x : V → Fin q // 0 < μ x}}
    {v : V} (hv : ∀ u : V, u ≠ v → x.1 u = y.1 u) : 0 < glauberTransition μ x y := by
  have hv_pos : 0 < blockHeatBathKernel μ {v} x.1 y.1 := by
    rw [blockHeatBathKernel, condSpinDist_apply_of _ _ _ fun (u : ({v}ᶜ : Finset V)) ↦
      (hv u.1 (Finset.notMem_singleton.mp (mem_compl.mp u.2))).symm]
    exact div_pos y.2 (pinMass_pos_of_pos hμ x.2)
  rw [glauberTransition, glauberKernel]
  exact mul_pos (div_pos one_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)))
    (lt_of_lt_of_le hv_pos
      (single_le_sum (fun w _ ↦ blockHeatBathKernel_nonneg hμ {w} x.1 y.1) (mem_univ v)))

theorem glauberTransition_isPrimitive [Nonempty V] {μ : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) (hconn : HasSingleSiteConnectedSupport μ) :
    (glauberTransition μ).IsPrimitive := by
  have hP := isStochasticMatrix_glauberTransition hμ
  have hself (x : {x : V → Fin q // 0 < μ x}) : 0 < glauberTransition μ x x :=
    glauberTransition_pos_of_differ_at_most_one hμ.nonneg (v := Classical.arbitrary V) fun _ _ ↦ rfl
  have hIrr : (glauberTransition μ).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hP.nonneg]
    intro x y; obtain ⟨m, γ, h0, hm, hstep⟩ := hconn x y
    induction m generalizing x with
    | zero =>
      rw [← h0, show y = γ (Fin.last 0) from hm.symm]; exact Matrix.hasAccess_of_pos (hself (γ 0))
    | succ m ih =>
      obtain ⟨v, hv⟩ := hstep 0
      have he : 0 < glauberTransition μ x (γ 1) :=
        h0 ▸ glauberTransition_pos_of_differ_at_most_one hμ.nonneg hv
      obtain ⟨k, hk, hrest⟩ := ih (γ 1) (fun i ↦ γ i.succ) rfl hm fun i ↦ hstep i.succ
      exact ⟨1 + k, by omega, Matrix.pow_apply_add_pos_of_pos hP.nonneg (by simpa using he) hrest⟩
  have hAp : (glauberTransition μ).IsAperiodic := fun x ↦ ⟨1, fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simpa using hself x
    | succ k _ ih => exact Matrix.pow_apply_add_pos_of_pos hP.nonneg ih (by simpa using hself x)⟩
  exact (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr ⟨hIrr, hAp⟩

end GlauberDynamics

/-! ### 4. Markov chain comparison and relaxation-time-to-mixing-time -/

section ComparisonAndMixing
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Continuous-time generator `L_B = ∑_{b ∈ B} w(b) (K_b - I)` of the block dynamics. -/
noncomputable def blockDynamicsGen (μ : (V → Fin q) → ℝ) (B : Finset (Finset V))
    (w : Finset V → ℝ) : Matrix (V → Fin q) (V → Fin q) ℝ :=
  fun x y ↦ ∑ b ∈ B, w b * (blockHeatBathKernel μ b x y - if x = y then 1 else 0)

/-- Within-block single-site generator `L_b^τ = ∑_{v ∈ b} (K_v^{μ^τ} - I)` under `τ` on `bᶜ`. -/
noncomputable def withinBlockGen (μ : (V → Fin q) → ℝ) (b : Finset V)
    (τ : (bᶜ : Finset V) → Fin q) : Matrix (V → Fin q) (V → Fin q) ℝ :=
  fun x y ↦ ∑ v ∈ b,
    (blockHeatBathKernel (condSpinDist μ bᶜ τ) {v} x y - if x = y then 1 else 0)

private lemma spinDirichletEnergy_sum_sub_one {ι S : Type*} [Fintype S] [DecidableEq S]
    (μ : S → ℝ) (B : Finset ι) (w : ι → ℝ) (K : ι → Matrix S S ℝ) (f : S → ℝ) :
    spinDirichletEnergy μ (fun x y ↦ ∑ i ∈ B, w i * (K i x y - if x = y then 1 else 0)) f =
      ∑ i ∈ B, w i * spinDirichletEnergy μ (K i) f := by
  dsimp only [spinDirichletEnergy, spinDirichletForm]
  have hdiag (i : ι) (x y : S) :
      μ x * (w i * (K i x y - if x = y then 1 else 0)) * (f x - f y) * (f x - f y) =
        w i * (μ x * K i x y * (f x - f y) * (f x - f y)) := by
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte, sub_zero]; ring
  have hswap : (∑ x, ∑ y, μ x * (∑ i ∈ B, w i * (K i x y - if x = y then 1 else 0)) *
      (f x - f y) * (f x - f y)) = ∑ i ∈ B, w i *
        ∑ x, ∑ y, μ x * K i x y * (f x - f y) * (f x - f y) := by
    trans ∑ x, ∑ i ∈ B, ∑ y, w i * (μ x * K i x y * (f x - f y) * (f x - f y))
    · refine sum_congr rfl fun x _ ↦ ?_; rw [← sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_; simp_rw [mul_sum, sum_mul]
      exact sum_congr rfl fun i _ ↦ hdiag i x y
    · rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ by simp only [mul_sum]
  rw [hswap, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem spinDirichletEnergy_blockDynamicsGen {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (B : Finset (Finset V)) (w : Finset V → ℝ) (f : (V → Fin q) → ℝ) :
    spinDirichletEnergy μ (blockDynamicsGen μ B w) f = ∑ b ∈ B, w b * condSpinVar μ b f := by
  change spinDirichletEnergy μ (fun x y ↦ ∑ b ∈ B, w b *
    (blockHeatBathKernel μ b x y - if x = y then 1 else 0)) f = _
  rw [spinDirichletEnergy_sum_sub_one]
  exact sum_congr rfl fun b _ ↦
    congrArg (w b * ·) (condSpinVar_eq_spinDirichletEnergy_blockHeatBathKernel hμ b f).symm

theorem spinDirichletEnergy_withinBlockGen {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (b : Finset V) {τ : (bᶜ : Finset V) → Fin q} (hτ : 0 < pinMass μ bᶜ τ)
    (f : (V → Fin q) → ℝ) :
    spinDirichletEnergy (condSpinDist μ bᶜ τ) (withinBlockGen μ b τ) f =
      ∑ v ∈ b, condSpinVar (condSpinDist μ bᶜ τ) {v} f := by
  have hμτ := isProbDist_condSpinDist hμ hτ
  have hL : withinBlockGen μ b τ = fun x y ↦ ∑ v ∈ b,
      (1 : ℝ) * (blockHeatBathKernel (condSpinDist μ bᶜ τ) {v} x y - if x = y then 1 else 0) := by
    ext x y; simp [withinBlockGen]
  rw [hL, spinDirichletEnergy_sum_sub_one]
  exact sum_congr rfl fun v _ ↦ by
    rw [one_mul, condSpinVar_eq_spinDirichletEnergy_blockHeatBathKernel hμτ.nonneg {v} f]

private lemma blockHeatBath_condSpinDist_eq_of_disjoint {μ : (V → Fin q) → ℝ}
    {S₁ Λ : Finset V} (hdisj : Disjoint S₁ Λ) {τ : Λ → Fin q} (hτ : 0 < pinMass μ Λ τ)
    (f : (V → Fin q) → ℝ) {x : V → Fin q} (hx : ∀ v : Λ, x v.1 = τ v) :
    blockHeatBath (condSpinDist μ Λ τ) S₁ f x = blockHeatBath μ S₁ f x := by
  have hsub : Λ ⊆ S₁ᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisj
  rw [blockHeatBath_def, blockHeatBath_def, spinExpect_condSpinDist_eq_div,
    spinExpect_condSpinDist_eq_div]
  have heq (y : V → Fin q)
      (hy : y ∈ univ.filter (fun z : V → Fin q ↦ ∀ v : (S₁ᶜ : Finset V), z v.1 = x v.1)) :
      condSpinDist μ Λ τ y = μ y / pinMass μ Λ τ :=
    condSpinDist_apply_of μ Λ τ fun v ↦ ((mem_filter.mp hy).2 ⟨v.1, hsub v.2⟩).trans (hx v)
  have hnum : (∑ y ∈ univ.filter (fun z : V → Fin q ↦ ∀ v : (S₁ᶜ : Finset V), z v.1 = x v.1),
      condSpinDist μ Λ τ y * f y) = (∑ y ∈ univ.filter (fun z : V → Fin q ↦
        ∀ v : (S₁ᶜ : Finset V), z v.1 = x v.1), μ y * f y) / pinMass μ Λ τ := by
    rw [sum_div]; exact sum_congr rfl fun y hy ↦ by rw [heq y hy, div_mul_eq_mul_div]
  have hden : pinMass (condSpinDist μ Λ τ) S₁ᶜ (fun v ↦ x v.1) =
      pinMass μ S₁ᶜ (fun v ↦ x v.1) / pinMass μ Λ τ := by
    rw [pinMass_def, pinMass_def, sum_div]; exact sum_congr rfl fun y hy ↦ heq y hy
  rw [hnum, hden, div_div_div_cancel_right₀ hτ.ne']

private lemma sum_marginalSpinDist_mul_fiber {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {S₁ Λ : Finset V} (hdisj : Disjoint S₁ Λ) (hfun : ℝ → ℝ → ℝ) (f : (V → Fin q) → ℝ) :
    (∑ τ : Λ → Fin q, marginalSpinDist μ Λ τ *
        spinExpect (condSpinDist μ Λ τ)
          (fun x ↦ hfun (f x) (blockHeatBath (condSpinDist μ Λ τ) S₁ f x))) =
      spinExpect μ (fun x ↦ hfun (f x) (blockHeatBath μ S₁ f x)) := by
  rw [spinExpect_def, ← sum_fiberwise_pin (fun x ↦ μ x * hfun (f x) (blockHeatBath μ S₁ f x)) Λ]
  refine sum_congr rfl fun τ _ ↦ ?_
  by_cases h0 : pinMass μ Λ τ = 0
  · rw [marginalSpinDist_def, h0, zero_mul, sum_fiber_eq_zero_of_pinMass_zero hμ.nonneg h0]
  · have hτ : 0 < pinMass μ Λ τ := lt_of_le_of_ne (pinMass_nonneg hμ.nonneg Λ τ) (Ne.symm h0)
    rw [marginalSpinDist_def, spinExpect_def, ← sum_fiberwise_pin (fun x ↦ condSpinDist μ Λ τ x *
      hfun (f x) (blockHeatBath (condSpinDist μ Λ τ) S₁ f x)) Λ,
      sum_eq_single τ (fun σ _ hne ↦ sum_eq_zero fun x hx ↦ by
        have hnot : ¬ ∀ v : Λ, x v.1 = τ v := fun h ↦
          hne (funext fun v ↦ ((mem_filter.mp hx).2 v).symm.trans (h v))
        rw [condSpinDist_apply_of_not μ Λ τ hnot, zero_mul])
        (fun h ↦ absurd (mem_univ τ) h), mul_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    have hxt := (mem_filter.mp hx).2
    rw [condSpinDist_apply_of μ Λ τ hxt, blockHeatBath_condSpinDist_eq_of_disjoint hdisj hτ f hxt]
    field_simp [h0]

theorem sum_marginalSpinDist_mul_condSpinVar {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {S₁ Λ : Finset V} (hdisj : Disjoint S₁ Λ) (f : (V → Fin q) → ℝ) :
    ∑ τ : Λ → Fin q, marginalSpinDist μ Λ τ * condSpinVar (condSpinDist μ Λ τ) S₁ f =
      condSpinVar μ S₁ f := by
  have h1 := sum_marginalSpinDist_mul_fiber hμ hdisj (fun a b ↦ a ^ 2 - a * b) f
  simp only [← condSpinVar_eq_spinExpect_sub_blockHeatBath hμ.nonneg S₁ f] at h1
  refine Eq.trans (sum_congr rfl fun τ _ ↦ ?_) h1
  by_cases h0 : pinMass μ Λ τ = 0
  · simp [marginalSpinDist_def, h0]
  · have hτ : 0 < pinMass μ Λ τ := lt_of_le_of_ne (pinMass_nonneg hμ.nonneg Λ τ) (Ne.symm h0)
    rw [condSpinVar_eq_spinExpect_sub_blockHeatBath (isProbDist_condSpinDist hμ hτ).nonneg S₁ f]

theorem markov_chain_comparison_poincare [Nonempty V] {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {B : Finset (Finset V)} {w : Finset V → ℝ} (hw : ∀ b ∈ B, 0 ≤ w b) {T_B R : ℝ}
    (hTB : 0 ≤ T_B) (hR : 0 ≤ R)
    (hblock : ∀ f : (V → Fin q) → ℝ, spinVar μ f ≤ T_B * ∑ b ∈ B, w b * condSpinVar μ b f)
    (hwithin : ∀ b ∈ B, ∀ τ : (bᶜ : Finset V) → Fin q, 0 < pinMass μ bᶜ τ →
      ∀ f : (V → Fin q) → ℝ, spinVar (condSpinDist μ bᶜ τ) f ≤
        R * ∑ v ∈ b, condSpinVar (condSpinDist μ bᶜ τ) {v} f) (f : (V → Fin q) → ℝ) :
    spinVar μ f ≤ (Fintype.card V : ℝ) * R * T_B *
      (univ.sup' univ_nonempty (fun v : V ↦ ∑ b ∈ B.filter (v ∈ ·), w b)) *
      ((1 / (Fintype.card V : ℝ)) * ∑ v : V, condSpinVar μ {v} f) := by
  have hb_le (b : Finset V) (hb : b ∈ B) : condSpinVar μ b f ≤ R * ∑ v ∈ b, condSpinVar μ {v} f :=
    calc condSpinVar μ b f = ∑ τ, marginalSpinDist μ bᶜ τ * spinVar (condSpinDist μ bᶜ τ) f := rfl
      _ ≤ ∑ τ, marginalSpinDist μ bᶜ τ * (R * ∑ v ∈ b, condSpinVar (condSpinDist μ bᶜ τ) {v} f) :=
          sum_le_sum fun τ _ ↦ by
            by_cases h0 : pinMass μ bᶜ τ = 0
            · simp [marginalSpinDist_def, h0]
            · exact mul_le_mul_of_nonneg_left (hwithin b hb τ
                (lt_of_le_of_ne (pinMass_nonneg hμ.nonneg bᶜ τ) (Ne.symm h0)) f)
                (pinMass_nonneg hμ.nonneg bᶜ τ)
      _ = R * ∑ v ∈ b, ∑ τ, marginalSpinDist μ bᶜ τ * condSpinVar (condSpinDist μ bᶜ τ) {v} f := by
          simp_rw [mul_sum, mul_left_comm _ R]; rw [sum_comm]
      _ = R * ∑ v ∈ b, condSpinVar μ {v} f := congrArg _ (sum_congr rfl fun v hv ↦
          sum_marginalSpinDist_mul_condSpinVar hμ
            (disjoint_singleton_left.mpr (notMem_compl.mpr hv)) f)
  have hswap : (∑ b ∈ B, w b * ∑ v ∈ b, condSpinVar μ {v} f) =
      ∑ v : V, (∑ b ∈ B.filter (v ∈ ·), w b) * condSpinVar μ {v} f := by
    trans ∑ b ∈ B, ∑ v : V, if v ∈ b then w b * condSpinVar μ {v} f else 0
    · exact sum_congr rfl fun b _ ↦ by rw [mul_sum, ← sum_filter (p := (· ∈ b))]; simp
    · rw [sum_comm]; exact sum_congr rfl fun v _ ↦ by rw [sum_filter, sum_mul]; simp [ite_mul]
  set Wmax : ℝ := univ.sup' univ_nonempty (fun v : V ↦ ∑ b ∈ B.filter (v ∈ ·), w b)
  have hsum_le : (∑ b ∈ B, w b * condSpinVar μ b f) ≤ R * (Wmax * ∑ v : V, condSpinVar μ {v} f) :=
    calc ∑ b ∈ B, w b * condSpinVar μ b f
        ≤ ∑ b ∈ B, w b * (R * ∑ v ∈ b, condSpinVar μ {v} f) :=
          sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hb_le b hb) (hw b hb)
      _ = R * ∑ v : V, (∑ b ∈ B.filter (v ∈ ·), w b) * condSpinVar μ {v} f := by
          rw [← hswap, mul_sum]
          exact sum_congr rfl fun b _ ↦ by simp_rw [mul_sum, mul_left_comm (w b) R]
      _ ≤ R * ∑ v : V, Wmax * condSpinVar μ {v} f := mul_le_mul_of_nonneg_left (sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_right (le_sup' (fun u ↦ ∑ b ∈ B.filter (u ∈ ·), w b) (mem_univ v))
            (condSpinVar_nonneg hμ {v} f)) hR
      _ = R * (Wmax * ∑ v : V, condSpinVar μ {v} f) := by rw [← mul_sum]
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc spinVar μ f ≤ T_B * ∑ b ∈ B, w b * condSpinVar μ b f := hblock f
    _ ≤ T_B * (R * (Wmax * ∑ v : V, condSpinVar μ {v} f)) := mul_le_mul_of_nonneg_left hsum_le hTB
    _ = (Fintype.card V : ℝ) * R * T_B * Wmax *
          ((1 / (Fintype.card V : ℝ)) * ∑ v : V, condSpinVar μ {v} f) := by field_simp [hcard_ne]

/-- **Lemma (`lem:Markov-chain-comparison`)**: Relaxation-time comparison between single-site
Glauber dynamics `P_GD` and the heat-bath block dynamics `L_B`. -/
theorem markov_chain_comparison [Nonempty V] {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (B : Finset (Finset V)) (hcov : B.biUnion id = Finset.univ)
    {w : Finset V → ℝ} (hw : ∀ b ∈ B, 0 < w b) {R : ℝ} (hR : 0 ≤ R)
    (hTB : (∃ f : (V → Fin q) → ℝ, 0 < spinVar μ f) →
      0 < spinSpectralGap μ (blockDynamicsGen μ B w))
    (hwithin : ∀ b ∈ B, ∀ τ : (bᶜ : Finset V) → Fin q, 0 < pinMass μ bᶜ τ →
      (∃ f : (V → Fin q) → ℝ, 0 < spinVar (condSpinDist μ bᶜ τ) f) →
        0 < spinSpectralGap (condSpinDist μ bᶜ τ) (withinBlockGen μ b τ) ∧
          discRelaxationTime (condSpinDist μ bᶜ τ) (withinBlockGen μ b τ) ≤ R) :
    discRelaxationTime (supportLaw μ) (glauberTransition μ) ≤
      (Fintype.card V : ℝ) * R * discRelaxationTime μ (blockDynamicsGen μ B w) *
        (univ.sup' univ_nonempty (fun v : V ↦ ∑ b ∈ B.filter (v ∈ ·), w b)) := by
  have hw_nn : ∀ b ∈ B, 0 ≤ w b := fun b hb ↦ (hw b hb).le
  have hwithin_poin : ∀ b ∈ B, ∀ τ : (bᶜ : Finset V) → Fin q, 0 < pinMass μ bᶜ τ →
      ∀ f : (V → Fin q) → ℝ, spinVar (condSpinDist μ bᶜ τ) f ≤
        R * ∑ v ∈ b, condSpinVar (condSpinDist μ bᶜ τ) {v} f := by
    intro b hb τ hτ f; have hμτ := isProbDist_condSpinDist hμ hτ
    by_cases hf : ∃ g : (V → Fin q) → ℝ, 0 < spinVar (condSpinDist μ bᶜ τ) g
    · obtain ⟨hgap, hleR⟩ := hwithin b hb τ hτ hf
      have hp := markovVar_le_of_spinSpectralGap hμτ (fun g ↦ by
        rw [spinDirichletEnergy_withinBlockGen hμ b hτ g]
        exact sum_nonneg fun v _ ↦ condSpinVar_nonneg hμτ {v} g) hgap f
      rw [spinDirichletEnergy_withinBlockGen hμ b hτ f] at hp
      exact hp.trans
        (mul_le_mul_of_nonneg_right hleR (sum_nonneg fun v _ ↦ condSpinVar_nonneg hμτ {v} f))
    · exact (not_lt.mp fun h ↦ hf ⟨f, h⟩).trans
        (mul_nonneg hR (sum_nonneg fun v _ ↦ condSpinVar_nonneg hμτ {v} f))
  set Wmax := univ.sup' univ_nonempty (fun v : V ↦ ∑ b ∈ B.filter (v ∈ ·), w b)
  have hWmax : 0 < Wmax := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨b₀, hb₀, hv_mem⟩ := mem_biUnion.mp (hcov ▸ mem_univ v₀)
    exact lt_of_lt_of_le (hw b₀ hb₀) ((single_le_sum (fun b hb ↦ hw_nn b (mem_filter.mp hb).1)
      (mem_filter.mpr ⟨hb₀, hv_mem⟩)).trans
      (le_sup' (fun v : V ↦ ∑ b ∈ B.filter (v ∈ ·), w b) (mem_univ v₀)))
  have hTB_nn : 0 ≤ discRelaxationTime μ (blockDynamicsGen μ B w) := by
    rw [discRelaxationTime, inv_nonneg]
    refine Real.sInf_nonneg fun _ ⟨g, hg, hr⟩ ↦ hr ▸ div_nonneg ?_ hg.le
    rw [spinDirichletEnergy_blockDynamicsGen hμ.nonneg]
    exact sum_nonneg fun b hb ↦ mul_nonneg (hw_nn b hb) (condSpinVar_nonneg hμ b g)
  have hC : 0 ≤ (Fintype.card V : ℝ) * R * discRelaxationTime μ (blockDynamicsGen μ B w) * Wmax :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hR) hTB_nn) hWmax.le
  refine discRelaxationTime_le_of_poincare hC fun g ↦ ?_
  set f := extendSupport μ g; have hfg : (fun x : {x : V → Fin q // 0 < μ x} ↦ f x.1) = g :=
    funext (extendSupport_apply g)
  have hvar_eq : markovVar (supportLaw μ) g = spinVar μ f := by
    have hpow (k : ℕ) : markovExpect (supportLaw μ) (fun x ↦ g x ^ k) =
        ∑ x : V → Fin q, μ x * f x ^ k := by
      have hs := sum_support_eq (μ := μ) (fun x ↦ μ x * f x ^ k)
        fun x hx ↦ by rw [le_antisymm (not_lt.mp hx) (hμ.nonneg x), zero_mul]
      rw [← hs]; exact sum_congr rfl fun x _ ↦ by rw [supportLaw, congrFun hfg x]
    have h2 := hpow 2; have h1 := hpow 1; simp only [pow_two] at h2; simp only [pow_one] at h1
    simp only [markovVar, spinVar_def, spinExpect_def, pow_two]; rw [h2, h1]
  have hen_eq := hfg ▸ glauberTransition_dirichletEnergy hμ.nonneg f
  rw [hvar_eq, hen_eq]
  by_cases hf : ∃ h : (V → Fin q) → ℝ, 0 < spinVar μ h
  · have hblock (h : (V → Fin q) → ℝ) : spinVar μ h ≤
        discRelaxationTime μ (blockDynamicsGen μ B w) * ∑ b ∈ B, w b * condSpinVar μ b h := by
      have hp := markovVar_le_of_spinSpectralGap hμ (fun h' ↦ by
        rw [spinDirichletEnergy_blockDynamicsGen hμ.nonneg]
        exact sum_nonneg fun b hb ↦ mul_nonneg (hw_nn b hb) (condSpinVar_nonneg hμ b h')) (hTB hf) h
      rwa [spinDirichletEnergy_blockDynamicsGen hμ.nonneg] at hp
    exact markov_chain_comparison_poincare hμ hw_nn hTB_nn hR hblock hwithin_poin f
  · exact (not_lt.mp fun h ↦ hf ⟨f, h⟩).trans (mul_nonneg hC (mul_nonneg (by positivity)
      (sum_nonneg fun v _ ↦ condSpinVar_nonneg hμ {v} f)))

theorem relaxationTime_glauberTransition_le [Nonempty V] {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    [Nontrivial {x : V → Fin q // 0 < μ x}] (B : Finset (Finset V))
    (hcov : B.biUnion id = Finset.univ) {w : Finset V → ℝ} (hw : ∀ b ∈ B, 0 < w b) {R : ℝ}
    (hR : 0 ≤ R) (hTB : (∃ f : (V → Fin q) → ℝ, 0 < spinVar μ f) →
      0 < spinSpectralGap μ (blockDynamicsGen μ B w))
    (hwithin : ∀ b ∈ B, ∀ τ : (bᶜ : Finset V) → Fin q, 0 < pinMass μ bᶜ τ →
      (∃ f : (V → Fin q) → ℝ, 0 < spinVar (condSpinDist μ bᶜ τ) f) →
        0 < spinSpectralGap (condSpinDist μ bᶜ τ) (withinBlockGen μ b τ) ∧
          discRelaxationTime (condSpinDist μ bᶜ τ) (withinBlockGen μ b τ) ≤ R) :
    (glauberTransition μ).relaxationTime ≤
      (Fintype.card V : ℝ) * R * discRelaxationTime μ (blockDynamicsGen μ B w) *
        (univ.sup' univ_nonempty (fun v : V ↦ ∑ b ∈ B.filter (v ∈ ·), w b)) := by
  rw [← discRelaxationTime_eq_relaxationTime (isStochasticMatrix_glauberTransition hμ)
    (isReversibleMeasure_glauberTransition μ) (isProbDist_supportLaw hμ) (fun x ↦ x.2)
    (glauberTransition_psd hμ.nonneg)]
  exact markov_chain_comparison hμ B hcov hw hR hTB hwithin

section MixingFromRelaxation
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma nonneg_of_mem_spectrum_of_psd {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (hpsd : ∀ w : S → ℝ, 0 ≤ l2Inner π w (P *ᵥ w))
    {r : ℝ} (hr : r ∈ spectrum ℝ P) : 0 ≤ r := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP hrev hπ_prob hπ] at hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, prod_eq_zero_iff, sub_eq_zero] at hr
  rcases hr with rfl | ⟨j, _, rfl⟩
  · exact zero_le_one
  · set u : EuclideanSpace ℝ S :=
      (Matrix.meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S)
    set v : S → ℝ := fun x ↦ u x / √(π x)
    have hmul (x : S) : √(π x) * v x = u x := mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
    have hv_ne : v ≠ 0 := fun hv ↦ by
      have hu0 : u = 0 := by ext x; rw [← hmul x, congrFun hv x, Pi.zero_apply, mul_zero]; rfl
      have h1 : ‖u‖ = 1 := (Matrix.meanZeroEigenvectorBasis hP hrev hπ).orthonormal.norm_eq_one j
      simp [hu0] at h1
    have heig : P *ᵥ v = Matrix.meanZeroEigenvalues hP hrev hπ j • v := by
      rw [Matrix.mulVec_eq_smul_iff_symmetrizedMarkov hπ, funext hmul]
      exact Matrix.mulVec_meanZeroEigenvectorBasis hP hrev hπ j
    have hv_pos : 0 < l2Inner π v v := by
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, v x₀ ≠ 0 := by by_contra h0; push Not at h0; exact hv_ne (funext h0)
      exact lt_of_lt_of_le (mul_pos (hπ x₀) (mul_self_pos.mpr hx₀))
        (single_le_sum (fun y _ ↦ mul_nonneg (hπ y).le (mul_self_nonneg (v y))) (mem_univ x₀))
    have h0 := hpsd v; rw [heig, l2Inner_comm, l2Inner_smul_left] at h0
    exact nonneg_of_mul_nonneg_left h0 hv_pos

theorem secondEigenvalueAbs_eq_secondEigenvalue_of_psd {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (hpsd : ∀ w : S → ℝ, 0 ≤ l2Inner π w (P *ᵥ w)) :
    P.secondEigenvalueAbs = P.secondEigenvalue := by
  rcases subsingleton_or_nontrivial S with hsub | _
  · have hdim : Module.finrank ℝ (Matrix.meanZeroSubmodule π) = 0 := by
      have := Matrix.finrank_meanZeroSubmodule hπ_prob
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub; omega
    have hcp : P.charpoly = Polynomial.X - Polynomial.C (1 : ℝ) := by
      rw [Matrix.charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP hrev hπ_prob hπ,
        prod_eq_one fun j _ ↦ absurd j.isLt (by omega), mul_one]
    have hset : {r : ℝ | (r ≠ 1 ∧ P.charpoly.IsRoot r) ∨
        (r = 1 ∧ 2 ≤ P.charpoly.rootMultiplicity 1)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun r ↦ by
        simp only [hcp, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero, Polynomial.rootMultiplicity_X_sub_C, ↓reduceIte]
        rintro (⟨hne, hr⟩ | ⟨_, hm⟩) <;> [exact hne hr; omega]
    rw [Matrix.secondEigenvalueAbs_eq_zero_of_subsingleton hP hrev hπ_prob hπ,
      Matrix.secondEigenvalue_def, hset, Real.sSup_empty]
  · exact Matrix.secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg hP hrev hπ_prob hπ
      fun _ hr ↦ nonneg_of_mem_spectrum_of_psd hP hrev hπ_prob hπ hpsd hr

theorem relaxationTime_eq_inv_one_sub_secondEigenvalue_of_psd
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (hpsd : ∀ w : S → ℝ, 0 ≤ l2Inner π w (P *ᵥ w)) :
    P.relaxationTime = (1 - P.secondEigenvalue)⁻¹ := by
  rw [Matrix.relaxationTime_def, Matrix.absSpectralGap_def,
    secondEigenvalueAbs_eq_secondEigenvalue_of_psd hP hrev hπ_prob hπ hpsd, one_div]

/-- **Lemma (`lem:relaxation-time-to-mixing-time`)**: Upper bound on mixing time via relaxation
time and `π_min`. -/
theorem relaxation_time_to_mixing_time [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (P.mixingTime π ε : ℝ) ≤
      P.relaxationTime * (Real.log (1 / univ.inf' univ_nonempty π) + Real.log (1 / ε)) := by
  have hπ_pos := hπ.pos_of_isIrreducible_of_isStationaryMeasure hPrim.isIrreducible
    (hrev.isStationaryMeasure hP)
  have hm_pos : 0 < univ.inf' univ_nonempty π := (lt_inf'_iff univ_nonempty).mpr fun y _ ↦ hπ_pos y
  have hbd := Matrix.mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one hP hPrim hrev hπ hε hε1
  rwa [mul_inv, mul_comm ε⁻¹, ← one_div, ← one_div,
    Real.log_mul (one_div_pos.mpr hm_pos).ne' (one_div_pos.mpr hε).ne'] at hbd

theorem relaxation_time_to_mixing_time_psd [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hpsd : ∀ w : S → ℝ, 0 ≤ l2Inner π w (P *ᵥ w))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (P.mixingTime π ε : ℝ) ≤ (1 - P.secondEigenvalue)⁻¹ *
      (Real.log (1 / univ.inf' univ_nonempty π) + Real.log (1 / ε)) := by
  have hπ_pos := hπ.pos_of_isIrreducible_of_isStationaryMeasure hPrim.isIrreducible
    (hrev.isStationaryMeasure hP)
  rw [← relaxationTime_eq_inv_one_sub_secondEigenvalue_of_psd hP hrev hπ hπ_pos hpsd]
  exact relaxation_time_to_mixing_time hP hPrim hrev hπ hε hε1

end MixingFromRelaxation
end ComparisonAndMixing

/-! ### 5. Tensor-product entropic and variance factorization -/

section Tensorization
section PiTensor

private lemma ent_nonneg_single {X : Type*} [Fintype X] {γ : X → ℝ} (hγ : IsProbDist γ)
    {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ (∑ x, γ x * (g x * Real.log (g x))) - (∑ x, γ x * g x) * Real.log (∑ x, γ x * g x) := by
  rcases eq_or_lt_of_le (sum_nonneg fun x _ ↦ mul_nonneg (hγ.nonneg x) (hg x)) with h0 | hp
  · have hz := fun x ↦ (sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (hγ.nonneg y) (hg y)).mp h0.symm x (mem_univ x)
    rw [← h0, zero_mul, sub_zero]
    exact le_of_eq (sum_eq_zero fun x _ ↦ by rw [← mul_assoc, hz x, zero_mul]).symm
  · have hs := sum_le_sum fun x (_ : x ∈ univ) ↦
      mul_le_mul_of_nonneg_left (mul_log_sub_mul_log_ge (hg x) hp) (hγ.nonneg x)
    simp_rw [mul_sub, sum_sub_distrib] at hs
    have hL : ∑ x, γ x * ∑ y, γ y * g y = ∑ y, γ y * g y := by
      rw [← sum_mul, hγ.sum_eq_one, one_mul]
    have hR : ∑ x, γ x * (g x * Real.log (∑ y, γ y * g y)) =
        (∑ y, γ y * g y) * Real.log (∑ y, γ y * g y) := by simp_rw [← mul_assoc, ← sum_mul]
    linarith

private lemma prod_ent_le {A C : Type*} [Fintype A] [Fintype C] {α : A → ℝ} {β : C → ℝ}
    (hα : IsProbDist α) (hβ : IsProbDist β) (F : A × C → ℝ) (hF : ∀ p, 0 ≤ F p) :
    (∑ a, ∑ c, α a * β c * (F (a, c) * Real.log (F (a, c)))) -
        (∑ a, ∑ c, α a * β c * F (a, c)) * Real.log (∑ a, ∑ c, α a * β c * F (a, c)) ≤
      (∑ c, β c * ((∑ a, α a * (F (a, c) * Real.log (F (a, c)))) -
        (∑ a, α a * F (a, c)) * Real.log (∑ a, α a * F (a, c)))) +
      (∑ a, α a * ((∑ c, β c * (F (a, c) * Real.log (F (a, c)))) -
        (∑ c, β c * F (a, c)) * Real.log (∑ c, β c * F (a, c)))) := by
  set E := ∑ a, ∑ c, α a * β c * F (a, c)
  set FA : C → ℝ := fun c ↦ ∑ a, α a * F (a, c); set FC : A → ℝ := fun a ↦ ∑ c, β c * F (a, c)
  have hE_nn : 0 ≤ E := sum_nonneg fun a _ ↦ sum_nonneg fun c _ ↦
    mul_nonneg (mul_nonneg (hα.nonneg a) (hβ.nonneg c)) (hF (a, c))
  rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
  · have hFz (a : A) (c : C) : α a * β c * F (a, c) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun c _ ↦ mul_nonneg (mul_nonneg (hα.nonneg a) (hβ.nonneg c))
        (hF (a, c))).mp ((sum_eq_zero_iff_of_nonneg fun a _ ↦ sum_nonneg fun c _ ↦
          mul_nonneg (mul_nonneg (hα.nonneg a) (hβ.nonneg c)) (hF (a, c))).mp
          hE0.symm a (mem_univ a)) c (mem_univ c)
    rw [show (∑ a, ∑ c, α a * β c * (F (a, c) * Real.log (F (a, c)))) - E * Real.log E = 0 by
      rw [← hE0, zero_mul, sub_zero]
      exact sum_eq_zero fun a _ ↦ sum_eq_zero fun c _ ↦ by rw [← mul_assoc, hFz a c, zero_mul]]
    exact add_nonneg (sum_nonneg fun c _ ↦ mul_nonneg (hβ.nonneg c)
      (ent_nonneg_single hα fun a ↦ hF (a, c)))
      (sum_nonneg fun a _ ↦ mul_nonneg (hα.nonneg a) (ent_nonneg_single hβ fun c ↦ hF (a, c)))
  · have hpt (a : A) (c : C) (ha : 0 < α a) (hc : 0 < β c) :
        F (a, c) - FA c * FC a / E ≤ F (a, c) * Real.log (F (a, c)) - F (a, c) * Real.log (FA c) -
          F (a, c) * Real.log (FC a) + F (a, c) * Real.log E := by
      rcases eq_or_lt_of_le (hF (a, c)) with h0 | hp
      · rw [← h0]
        simp only [zero_sub, Real.log_zero, mul_zero, zero_mul, sub_self, add_zero,
          Left.neg_nonpos_iff]
        exact div_nonneg (mul_nonneg (sum_nonneg fun _ _ ↦
          mul_nonneg (hα.nonneg _) (hF _)) (sum_nonneg fun _ _ ↦ mul_nonneg (hβ.nonneg _) (hF _)))
          hE_pos.le
      · have hFAp : 0 < FA c := lt_of_lt_of_le (mul_pos ha hp) (single_le_sum
          (fun a' _ ↦ mul_nonneg (hα.nonneg a') (hF (a', c))) (mem_univ a))
        have hFCp : 0 < FC a := lt_of_lt_of_le (mul_pos hc hp) (single_le_sum
          (fun c' _ ↦ mul_nonneg (hβ.nonneg c') (hF (a, c'))) (mem_univ c))
        have hg := mul_log_sub_mul_log_ge (hF (a, c)) (div_pos (mul_pos hFAp hFCp) hE_pos)
        rw [Real.log_div (mul_pos hFAp hFCp).ne' hE_pos.ne', Real.log_mul hFAp.ne' hFCp.ne'] at hg
        linarith
    have hsum := sum_le_sum fun a (_ : a ∈ univ) ↦ sum_le_sum fun c (_ : c ∈ univ) ↦
      show α a * β c * (F (a, c) - FA c * FC a / E) ≤
        α a * β c * (F (a, c) * Real.log (F (a, c)) - F (a, c) * Real.log (FA c) -
          F (a, c) * Real.log (FC a) + F (a, c) * Real.log E) from by
        rcases eq_or_lt_of_le (hα.nonneg a) with ha0 | hap
        · rw [← ha0, zero_mul, zero_mul, zero_mul]
        · rcases eq_or_lt_of_le (hβ.nonneg c) with hc0 | hcp
          · rw [← hc0, mul_zero, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hpt a c hap hcp) (mul_pos hap hcp).le
    have hE_FA : ∑ c, β c * FA c = E := by
      simp only [FA, mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    have hE_FC : ∑ a, α a * FC a = E := by
      simp only [FC, mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    have hdiv : ∑ a, ∑ c, α a * β c * (FA c * FC a / E) = E := by
      have hm : ∑ a, ∑ c, α a * β c * (FA c * FC a / E) =
          ((∑ a, α a * FC a) * ∑ c, β c * FA c) / E := by
        rw [sum_mul, sum_div]; refine sum_congr rfl fun a _ ↦ ?_
        rw [mul_sum, sum_div]; exact sum_congr rfl fun c _ ↦ by ring
      rw [hm, hE_FC, hE_FA, mul_div_cancel_right₀ E hE_pos.ne']
    have hFA_t : ∑ a, ∑ c, α a * β c * (F (a, c) * Real.log (FA c)) =
        ∑ c, β c * (FA c * Real.log (FA c)) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ by
        rw [sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hFC_t : ∑ a, ∑ c, α a * β c * (F (a, c) * Real.log (FC a)) =
        ∑ a, α a * (FC a * Real.log (FC a)) :=
      sum_congr rfl fun _ _ ↦ by rw [sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hE_t : ∑ a, ∑ c, α a * β c * (F (a, c) * Real.log E) = E * Real.log E := by
      simp_rw [← mul_assoc, ← sum_mul, E]
    have hF1 : ∑ a, ∑ c, α a * β c * (F (a, c) * Real.log (F (a, c))) =
        ∑ c, β c * ∑ a, α a * (F (a, c) * Real.log (F (a, c))) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hF2 : ∑ a, ∑ c, α a * β c * (F (a, c) * Real.log (F (a, c))) =
        ∑ a, α a * ∑ c, β c * (F (a, c) * Real.log (F (a, c))) :=
      sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, hdiv, hFA_t, hFC_t, hE_t] at hsum
    simp only [mul_sub, sum_sub_distrib]; dsimp only [FA, FC, E] at hsum hF1 hF2 ⊢; linarith

private lemma prod_var_le {A C : Type*} [Fintype A] [Fintype C] {α : A → ℝ} {β : C → ℝ}
    (hα : IsProbDist α) (hβ : IsProbDist β) (F : A × C → ℝ) :
    (∑ a, ∑ c, α a * β c * F (a, c) ^ 2) - (∑ a, ∑ c, α a * β c * F (a, c)) ^ 2 ≤
      (∑ c, β c * ((∑ a, α a * F (a, c) ^ 2) - (∑ a, α a * F (a, c)) ^ 2)) +
      (∑ a, α a * ((∑ c, β c * F (a, c) ^ 2) - (∑ c, β c * F (a, c)) ^ 2)) := by
  set E := ∑ a, ∑ c, α a * β c * F (a, c)
  set FA : C → ℝ := fun c ↦ ∑ a, α a * F (a, c); set FC : A → ℝ := fun a ↦ ∑ c, β c * F (a, c)
  have hE_FA : ∑ c, β c * FA c = E := by
    simp only [FA, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hE_FC : ∑ a, α a * FC a = E := by
    simp only [FC, mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hF2 : ∑ a, ∑ c, α a * β c * F (a, c) ^ 2 = ∑ a, α a * ∑ c, β c * F (a, c) ^ 2 :=
    sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hE_sq : ∑ a, α a * (FC a - E) ^ 2 = (∑ a, α a * FC a ^ 2) - E ^ 2 := by
    simp only [show ∀ a, α a * (FC a - E) ^ 2 = α a * FC a ^ 2 - 2 * E * (α a * FC a) +
        E ^ 2 * α a from fun _ ↦ by ring, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      hα.sum_eq_one, mul_one, hE_FC]
    ring
  have hA : ∑ a, ∑ c, α a * β c * (F (a, c) - FA c) ^ 2 =
      ∑ c, β c * ((∑ a, α a * F (a, c) ^ 2) - FA c ^ 2) := by
    rw [sum_comm]; refine sum_congr rfl fun c _ ↦ ?_
    simp only [show ∀ a, α a * β c * (F (a, c) - FA c) ^ 2 = β c * (α a * F (a, c) ^ 2 -
      2 * FA c * (α a * F (a, c)) + FA c ^ 2 * α a) from fun _ ↦ by ring, ← mul_sum,
      sum_add_distrib, sum_sub_distrib, hα.sum_eq_one, mul_one]
    simp only [FA]; ring
  have hB : ∑ a, ∑ c, β c * (α a * (FC a - E) ^ 2) = (∑ a, α a * FC a ^ 2) - E ^ 2 := by
    rw [sum_congr rfl fun _ _ ↦ by rw [← sum_mul, hβ.sum_eq_one, one_mul], hE_sq]
  have h2AB : ∑ a, ∑ c, 2 * (α a * (FC a - E) * (β c * (F (a, c) - FA c))) =
      2 * ((∑ a, α a * FC a ^ 2) - E ^ 2) := by
    have hr (a : A) : ∑ c, α a * (FC a - E) * (β c * (F (a, c) - FA c)) = α a * (FC a - E) ^ 2 := by
      rw [← mul_sum]; simp only [mul_sub, sum_sub_distrib, hE_FA]; simp only [FC]; ring
    rw [sum_congr rfl fun _ _ ↦ by rw [← mul_sum, hr], ← mul_sum, hE_sq]
  have hnn : 0 ≤ ∑ a, ∑ c, α a * β c * ((F (a, c) - FA c) - (FC a - E)) ^ 2 :=
    sum_nonneg fun a _ ↦ sum_nonneg fun c _ ↦
      mul_nonneg (mul_nonneg (hα.nonneg a) (hβ.nonneg c)) (sq_nonneg _)
  have hexp (a : A) (c : C) : α a * β c * ((F (a, c) - FA c) - (FC a - E)) ^ 2 =
      α a * β c * (F (a, c) - FA c) ^ 2 - 2 * (α a * (FC a - E) * (β c * (F (a, c) - FA c))) +
        β c * (α a * (FC a - E) ^ 2) := by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib] at hnn
  rw [hA, hB, h2AB] at hnn; simp only [mul_sub, sum_sub_distrib] at hnn ⊢; linarith

private noncomputable def piProd {k : ℕ} {α : Fin k → Type*} (ν : ∀ i, α i → ℝ)
    (y : ∀ i, α i) : ℝ := ∏ i : Fin k, ν i (y i)

private noncomputable def piUpdateAvg {k : ℕ} {α : Fin k → Type*} [∀ i, Fintype (α i)]
    (ν : ∀ i, α i → ℝ) (i : Fin k) (F : (∀ j, α j) → ℝ) (y : ∀ j, α j) : ℝ := by
  classical exact ∑ a : α i, ν i a * F (Function.update y i a)

private lemma pi_tensor_le_of.{u} (Φ : ℝ → ℝ) (P : ℝ → Prop)
    (hbin : ∀ {A C : Type u} [Fintype A] [Fintype C] {α : A → ℝ} {β : C → ℝ},
      IsProbDist α → IsProbDist β → ∀ (F : A × C → ℝ), (∀ p, P (F p)) →
        (∑ a, ∑ c, α a * β c * Φ (F (a, c))) - Φ (∑ a, ∑ c, α a * β c * F (a, c)) ≤
          (∑ c, β c * ((∑ a, α a * Φ (F (a, c))) - Φ (∑ a, α a * F (a, c)))) +
          (∑ a, α a * ((∑ c, β c * Φ (F (a, c))) - Φ (∑ c, β c * F (a, c))))) :
    ∀ (k : ℕ) (α : Fin k → Type u) [∀ i, Fintype (α i)] (ν : ∀ i, α i → ℝ),
      (∀ i, IsProbDist (ν i)) → ∀ (F : (∀ i, α i) → ℝ), (∀ y, P (F y)) →
        (∑ y, piProd ν y * Φ (F y)) - Φ (∑ y, piProd ν y * F y) ≤
          ∑ i : Fin k, ∑ y, piProd ν y * (Φ (F y) - Φ (piUpdateAvg ν i F y))
  | 0, α, _, ν, _, F, _ => by
      have : Unique (∀ i : Fin 0, α i) :=
        ⟨⟨fun i ↦ Fin.elim0 i⟩, fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
      simp [piProd]
  | k + 1, α, _, ν, hν, F, hF => by
      classical
      let e := Fin.consEquiv α; let F' : α 0 × (∀ j : Fin k, α j.succ) → ℝ := fun p ↦ F (e p)
      let ν' : ∀ j : Fin k, α j.succ → ℝ := fun j ↦ ν j.succ
      have hν' : ∀ j : Fin k, IsProbDist (ν' j) := fun j ↦ hν j.succ
      have hμ' : IsProbDist (piProd ν') := ⟨fun _ ↦ prod_nonneg fun j _ ↦ (hν' j).nonneg _,
        by simp only [piProd, ← Fintype.prod_sum, fun j ↦ (hν' j).sum_eq_one, prod_const_one]⟩
      have hsum_eq (G : (∀ i : Fin (k + 1), α i) → ℝ) : (∑ y, piProd ν y * G y) =
          ∑ x : α 0, ∑ y' : (∀ j : Fin k, α j.succ), ν 0 x * piProd ν' y' * G (e (x, y')) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y' _ ↦ by
          simp [piProd, Fin.prod_univ_succ, e, ν']
      have havg0 (x : α 0) (y' : ∀ j : Fin k, α j.succ) :
          piUpdateAvg ν 0 F (e (x, y')) = ∑ a : α 0, ν 0 a * F' (a, y') :=
        sum_congr rfl fun a _ ↦ congrArg (ν 0 a * ·) <| congrArg F <|
          funext <| Fin.cases (by simp [e]) (fun j ↦ by simp [e])
      have havgS (x : α 0) (j : Fin k) (y' : ∀ m : Fin k, α m.succ) :
          piUpdateAvg ν j.succ F (e (x, y')) = piUpdateAvg ν' j (fun w ↦ F' (x, w)) y' :=
        sum_congr rfl fun a _ ↦ congrArg (ν j.succ a * ·) <| congrArg F <| funext <|
          Fin.cases (by simp [e, Function.update_of_ne (Fin.succ_ne_zero j).symm]) fun m ↦ by
            by_cases hm : m = j
            · subst hm; simp [e]
            · simp [e, hm, (Fin.succ_injective _).ne hm]
      have h0eq : (∑ y', piProd ν' y' * ((∑ x, ν 0 x * Φ (F' (x, y'))) -
          Φ (∑ x, ν 0 x * F' (x, y')))) =
          ∑ y, piProd ν y * (Φ (F y) - Φ (piUpdateAvg ν 0 F y)) := by
        rw [hsum_eq (fun y ↦ Φ (F y) - Φ (piUpdateAvg ν 0 F y)), sum_comm]
        refine sum_congr rfl fun y' _ ↦ ?_
        have h1 : (∑ x, ν 0 x * piProd ν' y' *
            (Φ (F (e (x, y'))) - Φ (piUpdateAvg ν 0 F (e (x, y'))))) =
            piProd ν' y' * ((∑ x, ν 0 x * Φ (F' (x, y'))) -
              ∑ x, ν 0 x * Φ (piUpdateAvg ν 0 F (e (x, y')))) := by
          simp only [mul_sub, sum_sub_distrib, mul_comm (ν 0 _) (piProd ν' y'),
            mul_assoc, ← mul_sum]
          rfl
        rw [h1]; congr 2; simp_rw [fun x ↦ havg0 x y', ← sum_mul, (hν 0).sum_eq_one, one_mul]
      have hj_eq (j : Fin k) : (∑ x, ν 0 x * ∑ y', piProd ν' y' *
          (Φ (F' (x, y')) - Φ (piUpdateAvg ν' j (fun w ↦ F' (x, w)) y'))) =
          ∑ y, piProd ν y * (Φ (F y) - Φ (piUpdateAvg ν j.succ F y)) := by
        rw [hsum_eq (fun y ↦ Φ (F y) - Φ (piUpdateAvg ν j.succ F y))]
        refine sum_congr rfl fun x _ ↦ ?_; rw [mul_sum]
        exact sum_congr rfl fun y' _ ↦ by rw [havgS x j y', mul_assoc]
      have hbin' := hbin (hν 0) hμ' F' fun p ↦ hF (e p)
      have hih := sum_le_sum fun x (_ : x ∈ univ) ↦ mul_le_mul_of_nonneg_left
        (pi_tensor_le_of Φ P hbin k (fun j ↦ α j.succ) ν' hν' (fun w ↦ F' (x, w))
          fun w ↦ hF (e (x, w))) ((hν 0).nonneg x)
      have hih_rhs : (∑ x, ν 0 x * ∑ j : Fin k, ∑ y', piProd ν' y' *
          (Φ (F' (x, y')) - Φ (piUpdateAvg ν' j (fun w ↦ F' (x, w)) y'))) =
          ∑ j : Fin k, ∑ y, piProd ν y * (Φ (F y) - Φ (piUpdateAvg ν j.succ F y)) := by
        rw [sum_congr rfl fun _ _ ↦ mul_sum _ _ _, sum_comm]; exact sum_congr rfl fun j _ ↦ hj_eq j
      have hL1 := hsum_eq fun y ↦ Φ (F y); have hL2 := hsum_eq F
      rw [hih_rhs] at hih; rw [hL1, hL2, Fin.sum_univ_succ]; linarith

end PiTensor

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

lemma condSpinEnt_eq_sum_sub_blockHeatBath {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (S : Finset V) (f : (V → Fin q) → ℝ) :
    condSpinEnt μ S f = ∑ x : V → Fin q, μ x * (f x * Real.log (f x) -
      blockHeatBath μ S f x * Real.log (blockHeatBath μ S f x)) := by
  have hcr := spinEnt_chain_rule hμ S f
  rw [spinEnt_def, spinEnt_def, spinExpect_blockHeatBath hμ S f] at hcr
  have hsub : condSpinEnt μ S f = (∑ x, μ x * (f x * Real.log (f x))) -
      ∑ x, μ x * (blockHeatBath μ S f x * Real.log (blockHeatBath μ S f x)) := by linarith
  rw [hsub, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring

private lemma condSpinVar_eq_sum_sq_sub_blockHeatBath {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (S : Finset V) (f : (V → Fin q) → ℝ) :
    condSpinVar μ S f = ∑ x : V → Fin q, μ x * (f x ^ 2 - blockHeatBath μ S f x ^ 2) := by
  rw [condSpinVar_eq_spinExpect_sub_blockHeatBath hμ S f, spinExpect_sub_blockHeatBath hμ S f,
    spinExpect_def, spinExpect_def, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem sum_marginalSpinDist_mul_condSpinEnt {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    {S₁ Λ : Finset V} (hdisj : Disjoint S₁ Λ) (f : (V → Fin q) → ℝ) :
    ∑ τ : Λ → Fin q, marginalSpinDist μ Λ τ * condSpinEnt (condSpinDist μ Λ τ) S₁ f =
      condSpinEnt μ S₁ f := by
  have h1 := sum_marginalSpinDist_mul_fiber hμ hdisj (fun a b ↦ a * Real.log a - b * Real.log b) f
  simp only [spinExpect_def] at h1; rw [← condSpinEnt_eq_sum_sub_blockHeatBath hμ S₁ f] at h1
  refine Eq.trans (sum_congr rfl fun τ _ ↦ ?_) h1
  by_cases h0 : pinMass μ Λ τ = 0
  · simp [marginalSpinDist_def, h0]
  · have hτ : 0 < pinMass μ Λ τ := lt_of_le_of_ne (pinMass_nonneg hμ.nonneg Λ τ) (Ne.symm h0)
    rw [condSpinEnt_eq_sum_sub_blockHeatBath (isProbDist_condSpinDist hμ hτ) S₁ f]

private lemma partition_tensor_bridge {k : ℕ} (B : Fin k → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hcov : Finset.univ.biUnion B = Finset.univ)
    (ν : ∀ i : Fin k, (B i → Fin q) → ℝ) (hν : ∀ i, IsProbDist (ν i))
    {μ : (V → Fin q) → ℝ} (hμ : ∀ x : V → Fin q, μ x = ∏ i : Fin k, ν i (fun v : B i ↦ x v.1))
    (f : (V → Fin q) → ℝ) :
    ∃ (e : (V → Fin q) ≃ (∀ i : Fin k, B i → Fin q)),
      IsProbDist μ ∧ (∀ y, μ (e.symm y) = piProd ν y) ∧
      (∀ (i : Fin k) (y : ∀ j, B j → Fin q), 0 < μ (e.symm y) →
        blockHeatBath μ (B i) f (e.symm y) = piUpdateAvg ν i (f ∘ e.symm) y) := by
  let iOf (v : V) : Fin k := Classical.choose (mem_biUnion.mp (hcov ▸ mem_univ v))
  have hv_mem (v : V) : v ∈ B (iOf v) :=
    (Classical.choose_spec (mem_biUnion.mp (hcov ▸ mem_univ v))).2
  have hiOf_eq {i : Fin k} {v : V} (hv : v ∈ B i) : iOf v = i := by
    by_contra hne; exact disjoint_left.mp (hdisj hne) (hv_mem v) hv
  have hi_eq (y : ∀ i : Fin k, B i → Fin q) {i j : Fin k} (h : i = j) {v : V}
      (hi : v ∈ B i) (hj : v ∈ B j) : y i ⟨v, hi⟩ = y j ⟨v, hj⟩ := by subst h; rfl
  let e : (V → Fin q) ≃ (∀ i : Fin k, B i → Fin q) :=
    { toFun := fun x i v ↦ x v.1, invFun := fun y v ↦ y (iOf v) ⟨v, hv_mem v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ funext fun i ↦ funext fun v ↦ hi_eq y (hiOf_eq v.2) (hv_mem v.1) v.2 }
  have hcoe (y : ∀ i : Fin k, B i → Fin q) (i : Fin k) : (fun v : B i ↦ e.symm y v.1) = y i :=
    funext fun v ↦ congrFun (congrFun (e.apply_symm_apply y) i) v
  have hprod (y : ∀ i : Fin k, B i → Fin q) : μ (e.symm y) = piProd ν y := by
    rw [hμ (e.symm y)]; exact prod_congr rfl fun i _ ↦ congrArg (ν i) (hcoe y i)
  have hμ_prob : IsProbDist μ := ⟨fun x ↦ (hμ x).symm ▸ prod_nonneg fun i _ ↦ (hν i).nonneg _, by
    rw [← Equiv.sum_comp e.symm]
    simp_rw [hprod, piProd, ← Fintype.prod_sum, fun i ↦ (hν i).sum_eq_one, prod_const_one]⟩
  refine ⟨e, hμ_prob, hprod, fun i y hy ↦ ?_⟩
  have hν_pos (j : Fin k) : 0 < ν j (y j) := by
    by_contra hle; have h0 := le_antisymm (not_lt.mp hle) ((hν j).nonneg _)
    have hm0 : μ (e.symm y) = 0 := by rw [hprod y, piProd]; exact prod_eq_zero (mem_univ j) h0
    linarith
  have hfilt : univ.filter (fun w : V → Fin q ↦ ∀ v : ((B i)ᶜ : Finset V), w v.1 = e.symm y v.1) =
      univ.image (fun a : B i → Fin q ↦ e.symm (Function.update y i a)) := by
    ext w; simp only [mem_filter, mem_univ, true_and, mem_image]; constructor
    · intro hw; refine ⟨fun v ↦ w v.1, e.injective ?_⟩
      rw [e.apply_symm_apply]; refine funext fun j ↦ funext fun v ↦ ?_
      by_cases hj : j = i
      · subst hj; simp [e]
      · simp only [Function.update_of_ne hj]; change y j v = w v.1
        exact (congrFun (hcoe y j) v).symm.trans
          (hw ⟨v.1, mem_compl.mpr fun hvi ↦ disjoint_left.mp (hdisj hj) v.2 hvi⟩).symm
    · rintro ⟨a, rfl⟩ v
      have hne : iOf v.1 ≠ i := fun h ↦ mem_compl.mp v.2 ((congrArg (v.1 ∈ B ·) h).mp (hv_mem v.1))
      change Function.update y i a (iOf v.1) ⟨v.1, hv_mem v.1⟩ = y (iOf v.1) ⟨v.1, hv_mem v.1⟩
      rw [Function.update_of_ne hne]
  have hsum_filt (G : (V → Fin q) → ℝ) :
      ∑ w ∈ univ.filter (fun w : V → Fin q ↦ ∀ v : ((B i)ᶜ : Finset V), w v.1 = e.symm y v.1),
        G w = ∑ a : B i → Fin q, G (e.symm (Function.update y i a)) := by
    rw [hfilt, sum_image fun a₁ _ a₂ _ h ↦ by simpa using congrFun (e.symm.injective h) i]
  let c : ℝ := ∏ j ∈ univ.erase i, ν j (y j)
  have hc_pos : 0 < c := prod_pos fun j _ ↦ hν_pos j
  have hμ_upd (a : B i → Fin q) : μ (e.symm (Function.update y i a)) = ν i a * c := by
    rw [hprod, piProd,
      ← Finset.mul_prod_erase univ (fun j ↦ ν j (Function.update y i a j)) (mem_univ i)]
    congr 1 <;> [simp; exact prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (mem_erase.mp hj).1]]
  have hpin : pinMass μ (B i)ᶜ (fun v ↦ e.symm y v.1) = c := by
    rw [pinMass_def, hsum_filt μ]; simp_rw [hμ_upd, ← sum_mul, (hν i).sum_eq_one, one_mul]
  rw [blockHeatBath_def, spinExpect_condSpinDist_eq_div, hsum_filt (fun w ↦ μ w * f w), hpin]
  simp_rw [hμ_upd, mul_assoc, mul_left_comm _ c, ← mul_sum, mul_div_cancel_left₀ _ hc_pos.ne']; rfl

/-- **Fact (`fact:tensor-product-entropic-factoriation`)**: Subadditivity of entropy for product
distributions over pairwise disjoint blocks covering `V`. -/
theorem tensor_product_entropic_factorization {k : ℕ} (B : Fin k → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hcov : Finset.univ.biUnion B = Finset.univ)
    (ν : ∀ i : Fin k, (B i → Fin q) → ℝ) (hν : ∀ i, IsProbDist (ν i))
    {μ : (V → Fin q) → ℝ} (hμ : ∀ x : V → Fin q, μ x = ∏ i : Fin k, ν i (fun v : B i ↦ x v.1))
    {f : (V → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    spinEnt μ f ≤ ∑ i : Fin k, condSpinEnt μ (B i) f := by
  obtain ⟨e, hμ_prob, hprod, hbh⟩ := partition_tensor_bridge B hdisj hcov ν hν hμ f
  have hle := pi_tensor_le_of (fun t ↦ t * Real.log t) (0 ≤ ·)
    (fun hα hβ F hF ↦ prod_ent_le hα hβ F hF) k (fun i ↦ B i → Fin q) ν hν (f ∘ e.symm)
    fun y ↦ hf (e.symm y)
  have hL : spinEnt μ f = (∑ y, piProd ν y * ((f ∘ e.symm) y * Real.log ((f ∘ e.symm) y))) -
      (∑ y, piProd ν y * (f ∘ e.symm) y) * Real.log (∑ y, piProd ν y * (f ∘ e.symm) y) := by
    simp only [spinEnt_def, spinExpect_def, ← Equiv.sum_comp e.symm]
    simp_rw [hprod, Function.comp_apply]
  have hR (i : Fin k) : condSpinEnt μ (B i) f =
      ∑ y, piProd ν y * ((f ∘ e.symm) y * Real.log ((f ∘ e.symm) y) -
        piUpdateAvg ν i (f ∘ e.symm) y * Real.log (piUpdateAvg ν i (f ∘ e.symm) y)) := by
    rw [condSpinEnt_eq_sum_sub_blockHeatBath hμ_prob (B i) f, ← Equiv.sum_comp e.symm]
    refine sum_congr rfl fun y _ ↦ ?_
    rcases eq_or_lt_of_le (hμ_prob.nonneg (e.symm y)) with hy0 | hyp
    · rw [← hy0, (hprod y).symm.trans hy0.symm, zero_mul, zero_mul]
    · rw [hprod y, hbh i y hyp]; rfl
  rw [hL]; simp_rw [hR]; exact hle

/-- **Remark (`rem:variance-tensorization`)**: Subadditivity of variance for product distributions
over pairwise disjoint blocks covering `V`. -/
theorem tensor_product_variance_factorization {k : ℕ} (B : Fin k → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hcov : Finset.univ.biUnion B = Finset.univ)
    (ν : ∀ i : Fin k, (B i → Fin q) → ℝ) (hν : ∀ i, IsProbDist (ν i))
    {μ : (V → Fin q) → ℝ} (hμ : ∀ x : V → Fin q, μ x = ∏ i : Fin k, ν i (fun v : B i ↦ x v.1))
    (f : (V → Fin q) → ℝ) :
    spinVar μ f ≤ ∑ i : Fin k, condSpinVar μ (B i) f := by
  obtain ⟨e, hμ_prob, hprod, hbh⟩ := partition_tensor_bridge B hdisj hcov ν hν hμ f
  have hle := pi_tensor_le_of (· ^ 2) (fun _ ↦ True) (fun hα hβ F _ ↦ prod_var_le hα hβ F)
    k (fun i ↦ B i → Fin q) ν hν (f ∘ e.symm) fun _ ↦ trivial
  have hL : spinVar μ f =
      (∑ y, piProd ν y * (f ∘ e.symm) y ^ 2) - (∑ y, piProd ν y * (f ∘ e.symm) y) ^ 2 := by
    simp only [spinVar_def, spinExpect_def, ← Equiv.sum_comp e.symm]
    simp_rw [hprod, Function.comp_apply]
  have hR (i : Fin k) : condSpinVar μ (B i) f =
      ∑ y, piProd ν y * ((f ∘ e.symm) y ^ 2 - piUpdateAvg ν i (f ∘ e.symm) y ^ 2) := by
    rw [condSpinVar_eq_sum_sq_sub_blockHeatBath hμ_prob.nonneg (B i) f, ← Equiv.sum_comp e.symm]
    refine sum_congr rfl fun y _ ↦ ?_
    rcases eq_or_lt_of_le (hμ_prob.nonneg (e.symm y)) with hy0 | hyp
    · rw [← hy0, (hprod y).symm.trans hy0.symm, zero_mul, zero_mul]
    · rw [hprod y, hbh i y hyp]; rfl
  rw [hL]; simp_rw [hR]; exact hle

end Tensorization
end Papers.arxiv_2610_25391
