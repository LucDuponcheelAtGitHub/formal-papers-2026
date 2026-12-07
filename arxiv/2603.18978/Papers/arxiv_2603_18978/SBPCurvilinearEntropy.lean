module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, "On
   Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
   Nonconservative Hyperbolic Systems", arXiv:2603.18978, https://arxiv.org/abs/2603.18978v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha,
"On Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
Nonconservative Hyperbolic Systems", arXiv:2603.18978 (v3), https://arxiv.org/abs/2603.18978v3.
Original paper copyright (c) 2026 Marco Artiano, Hendrik Ranocha, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2603_18978.SBPCurvilinear

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvilinear SBP Entropy Balance, Stability, and Conservation

Formalization of the curvilinear entropy-conservation and entropy-stability theorem in Section 6
of Artiano–Ranocha (`arXiv:2603.18978` v1, lines 84–87) under standard Lean axioms for general
parameter `α ∈ ℝ`, arbitrary space dimension `d`, diagonal mass and boundary operators, and
discrete metric identities.

## Main declarations

* `sbp_weighted_metric_fluxPotential_eq`: metric-averaged flux-potential SBP contraction identity.
* `sbpCurvilinearVolTerm_entropy_eq`, `sbpCurvilinearVol_entropy_eq`: curvilinear volume entropy
  contraction eliminating interior flux-potential terms via discrete metric identities.
* `sbpCurvilinearEntropyFlux`, `sbpCurvilinearEntropyFlux_cartesianMetric`: outward boundary
  numerical entropy flux and Cartesian specialization.
* `sbpCurvilinear_entropy_balance_eq`: exact semi-discrete curvilinear entropy balance identity.
* `sbpCurvilinear_entropy_stable`, `sbpCurvilinear_entropy_conservative`: main curvilinear SBP
  entropy-stability and entropy-conservation theorems (Section 6, Theorem L84–87).
* `sbpCurvilinear_jacobian_entropy_stable`, `sbpCurvilinear_jacobian_entropy_conservative`:
  Jacobian-scaled physical-volume corollaries.

## Source correspondence

* `6_sbp_curvilinear.tex` (Section 6, Theorem 6.1,
  lines 84–87): `sbpCurvilinearVol_entropy_eq`, `sbpCurvilinearEntropyFlux`,
  `sbpCurvilinear_entropy_balance_eq`, `sbpCurvilinear_entropy_stable`,
  `sbpCurvilinear_entropy_conservative`, `sbpCurvilinear_jacobian_entropy_stable`,
  `sbpCurvilinear_jacobian_entropy_conservative`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped Matrix

private lemma sum_sum_sum_comm_curv {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) :
    ∑ i : ι₁, ∑ k : ι₂, ∑ c : ι₃, f i k c = ∑ c : ι₃, ∑ i : ι₁, ∑ k : ι₂, f i k c := by
  calc
    ∑ i : ι₁, ∑ k : ι₂, ∑ c : ι₃, f i k c
      = ∑ i : ι₁, ∑ c : ι₃, ∑ k : ι₂, f i k c := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : ι₃, ∑ i : ι₁, ∑ k : ι₂, f i k c := Finset.sum_comm

section CurvilinearEntropy

variable {d N Nb n m : ℕ}

/-- Metric-averaged flux-potential SBP identity: for diagonal mass weights `mW`, `M D + Dᵀ M = E`
with diagonal `E`, and constant exactness `∑ k, D i k = 0`,
`∑ i, ∑ k, (mW i * D i k) * {{η}}_{i,k} * (ψ i - ψ k) =
  -(∑ k, E k k * η k * ψ k) + ∑ i, mW i * ψ i * (∑ k, D i k * η k)`. -/
theorem sbp_weighted_metric_fluxPotential_eq {D E : Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    (hSBP : Matrix.diagonal mW * D + Dᵀ * Matrix.diagonal mW = E)
    (hEdiag : ∀ i k : Fin N, i ≠ k → E i k = 0)
    (hDrow : ∀ i : Fin N, ∑ k : Fin N, D i k = 0) (η ψ : Fin N → ℝ) :
    ∑ i : Fin N, ∑ k : Fin N, (mW i * D i k) * scalarMean (η i) (η k) * (ψ i - ψ k) =
      -(∑ k : Fin N, E k k * η k * ψ k) +
        ∑ i : Fin N, mW i * ψ i * (∑ k : Fin N, D i k * η k) := by
  have hQSBP : ∀ i k : Fin N, mW i * D i k + mW k * D k i = E i k := fun i k ↦ by
    have h := congr_fun (congr_fun hSBP i) k
    simpa [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
      mul_comm] using h
  have ht1 : ∑ i : Fin N, ∑ k : Fin N, mW i * D i k * η i * ψ i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    calc
      ∑ k : Fin N, mW i * D i k * η i * ψ i
        = (mW i * η i * ψ i) * ∑ k : Fin N, D i k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hDrow i, mul_zero]
  have ht2 : ∑ i : Fin N, ∑ k : Fin N, mW i * D i k * η k * ψ k =
      ∑ k : Fin N, E k k * η k * ψ k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : ∑ i : Fin N, mW i * D i k * η k * ψ k =
        (∑ i : Fin N, E i k * η k * ψ k) - ∑ i : Fin N, mW k * D k i * η k * ψ k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      linear_combination (η k * ψ k) * hQSBP i k
    have hrow : ∑ i : Fin N, mW k * D k i * η k * ψ k = 0 := by
      calc
        ∑ i : Fin N, mW k * D k i * η k * ψ k
          = (mW k * η k * ψ k) * ∑ i : Fin N, D k i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hDrow k, mul_zero]
    rw [hsub, hrow, sub_zero,
      Finset.sum_eq_single k (fun i _ hik ↦ by rw [hEdiag i k hik, zero_mul, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
  have ht3 : ∑ i : Fin N, ∑ k : Fin N, mW i * D i k * η i * ψ k =
      (∑ k : Fin N, E k k * η k * ψ k) -
        ∑ i : Fin N, ∑ k : Fin N, mW i * D i k * η k * ψ i := by
    have hsplit : ∑ i : Fin N, ∑ k : Fin N, mW i * D i k * η i * ψ k =
        (∑ i : Fin N, ∑ k : Fin N, E i k * η i * ψ k) -
          ∑ i : Fin N, ∑ k : Fin N, mW k * D k i * η i * ψ k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      linear_combination (η i * ψ k) * hQSBP i k
    have hE : ∑ i : Fin N, ∑ k : Fin N, E i k * η i * ψ k =
        ∑ k : Fin N, E k k * η k * ψ k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by rw [hEdiag i k hik, zero_mul, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
    have hswap : ∑ i : Fin N, ∑ k : Fin N, mW k * D k i * η i * ψ k =
        ∑ i : Fin N, ∑ k : Fin N, mW i * D i k * η k * ψ i := by
      rw [Finset.sum_comm]
    rw [hsplit, hE, hswap]
  have hexp :
      ∑ i : Fin N, ∑ k : Fin N, (mW i * D i k) * scalarMean (η i) (η k) * (ψ i - ψ k) =
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ k : Fin N, mW i * D i k * η i * ψ i) +
          (1 / 2 : ℝ) * (∑ i : Fin N, ∑ k : Fin N, mW i * D i k * η k * ψ i) -
          (1 / 2 : ℝ) * (∑ i : Fin N, ∑ k : Fin N, mW i * D i k * η k * ψ k) -
          (1 / 2 : ℝ) * (∑ i : Fin N, ∑ k : Fin N, mW i * D i k * η i * ψ k) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [scalarMean_apply]; ring
  have hfact : ∑ i : Fin N, ∑ k : Fin N, mW i * D i k * η k * ψ i =
      ∑ i : Fin N, mW i * ψ i * (∑ k : Fin N, D i k * η k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, ht1, ht2, ht3, hfact]
  ring

/-- Single reference/physical direction curvilinear volume entropy contraction identity for general
`α ∈ ℝ`. -/
theorem sbpCurvilinearVolTerm_entropy_eq {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D E : Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    (hSBP : Matrix.diagonal mW * D + Dᵀ * Matrix.diagonal mW = E)
    (hEdiag : ∀ i k : Fin N, i ≠ k → E i k = 0)
    (hDrow : ∀ i : Fin N, ∑ k : Fin N, D i k = 0) (nJL : Fin N → ℝ)
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hfcons : IsConsistentFlux Y f fVol) (hfsym : IsSymmetricFlux Y fVol)
    (hHsym : IsSymmetricFlux Y HVol)
    (hEC : IsNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    {u : Fin N → Fin n → ℝ} (hu : ∀ i : Fin N, u i ∈ Y) :
    ∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ sbpCurvilinearVolTerm α D nJL fVol H HVol g u i) =
      -(∑ k : Fin N, E k k * nJL k * fluxPotential f F ω (u k)) +
        (∑ i : Fin N, mW i * fluxPotential f F ω (u i) * (∑ k : Fin N, D i k * nJL k)) +
        ∑ k : Fin N, E k k * nJL k * (ω (u k) ⬝ᵥ f (u k)) := by
  let Q : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal mW * D
  have hQ_apply : ∀ i k : Fin N, Q i k = mW i * D i k := fun i k ↦ by
    simp [Q, Matrix.diagonal_mul]
  have hQSBP : ∀ i k : Fin N, Q i k + Q k i = E i k := fun i k ↦ by
    have h := congr_fun (congr_fun hSBP i) k
    simpa [Q, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply, mul_comm] using h
  have hdecomp :
      ∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ sbpCurvilinearVolTerm α D nJL fVol H HVol g u i) =
        (∑ i : Fin N, ∑ k : Fin N,
          2 * Q i k * (scalarMean (nJL i) (nJL k) * (ω (u i) ⬝ᵥ fVol (u i) (u k)))) +
          α * (∑ i : Fin N, ∑ k : Fin N,
            Q i k * (scalarMean (nJL i) (nJL k) *
              (ω (u i) ⬝ᵥ (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))))) +
          (1 - α) * (∑ i : Fin N, ∑ k : Fin N,
            Q i k * (scalarMean (nJL i) (nJL k) *
              (((H (u i))ᵀ *ᵥ ω (u i)) ⬝ᵥ vecJump (g (u i)) (g (u k))))) := by
    have hterm : ∀ i : Fin N,
        mW i * (ω (u i) ⬝ᵥ sbpCurvilinearVolTerm α D nJL fVol H HVol g u i) =
          (∑ k : Fin N,
            2 * Q i k * (scalarMean (nJL i) (nJL k) * (ω (u i) ⬝ᵥ fVol (u i) (u k)))) +
            α * (∑ k : Fin N,
              Q i k * (scalarMean (nJL i) (nJL k) *
                (ω (u i) ⬝ᵥ (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))))) +
            (1 - α) * (∑ k : Fin N,
              Q i k * (scalarMean (nJL i) (nJL k) *
                (((H (u i))ᵀ *ᵥ ω (u i)) ⬝ᵥ vecJump (g (u i)) (g (u k))))) := fun i ↦ by
      simp only [sbpCurvilinearVolTerm_apply, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_sum, mul_add, Finset.mul_sum, hQ_apply]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by ring
        · exact Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hconsPart :
      ∑ i : Fin N, ∑ k : Fin N,
          2 * Q i k * (scalarMean (nJL i) (nJL k) * (ω (u i) ⬝ᵥ fVol (u i) (u k))) =
        (∑ i : Fin N, ∑ k : Fin N,
          Q i k * scalarMean (nJL i) (nJL k) * ((ω (u i) - ω (u k)) ⬝ᵥ fVol (u i) (u k))) +
          ∑ k : Fin N, E k k * nJL k * (ω (u k) ⬝ᵥ f (u k)) := by
    have hcomp : ∀ c : Fin n,
        ∑ i : Fin N, ∑ k : Fin N,
            2 * Q i k * (scalarMean (nJL i) (nJL k) * fVol (u i) (u k) c) * ω (u i) c =
          (∑ i : Fin N, ∑ k : Fin N,
            Q i k * (scalarMean (nJL i) (nJL k) * fVol (u i) (u k) c) * (ω (u i) c - ω (u k) c)) +
            ∑ k : Fin N,
              E k k * (scalarMean (nJL k) (nJL k) * fVol (u k) (u k) c) * ω (u k) c := fun c ↦
      sbp_weighted_symm_split Q E hQSBP hEdiag
        (fun i k ↦ scalarMean (nJL i) (nJL k) * fVol (u i) (u k) c)
        (fun i k ↦ by rw [scalarMean_comm, congr_fun (hfsym.apply (hu i) (hu k)) c])
        (fun i ↦ ω (u i) c)
    calc
      ∑ i : Fin N, ∑ k : Fin N,
          2 * Q i k * (scalarMean (nJL i) (nJL k) * (ω (u i) ⬝ᵥ fVol (u i) (u k)))
        = ∑ c : Fin n, ∑ i : Fin N, ∑ k : Fin N,
            2 * Q i k * (scalarMean (nJL i) (nJL k) * fVol (u i) (u k) c) * ω (u i) c := by
            simp_rw [dotProduct, Finset.mul_sum]
            rw [sum_sum_sum_comm_curv]
            exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ c : Fin n,
            ((∑ i : Fin N, ∑ k : Fin N,
                Q i k * (scalarMean (nJL i) (nJL k) * fVol (u i) (u k) c) *
                  (ω (u i) c - ω (u k) c)) +
              ∑ k : Fin N,
                E k k * (scalarMean (nJL k) (nJL k) * fVol (u k) (u k) c) * ω (u k) c) :=
            Finset.sum_congr rfl fun c _ ↦ hcomp c
      _ = (∑ i : Fin N, ∑ k : Fin N,
            Q i k * scalarMean (nJL i) (nJL k) * ((ω (u i) - ω (u k)) ⬝ᵥ fVol (u i) (u k))) +
            ∑ k : Fin N, E k k * nJL k * (ω (u k) ⬝ᵥ f (u k)) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · simp_rw [dotProduct, Pi.sub_apply, Finset.mul_sum]
              conv_rhs => rw [sum_sum_sum_comm_curv]
              exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun k _ ↦ by ring
            · simp_rw [dotProduct, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
              rw [scalarMean_self, congr_fun (hfcons.apply (hu k)) c]; ring
  have halphaPart :
      ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (scalarMean (nJL i) (nJL k) *
            (ω (u i) ⬝ᵥ (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))))) =
        ∑ i : Fin N, ∑ k : Fin N,
          Q i k * scalarMean (nJL i) (nJL k) *
            (vecMean (ω (u i)) (ω (u k)) ⬝ᵥ
              (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) := by
    have hcomp : ∀ c : Fin n,
        ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (ω (u i) c * (scalarMean (nJL i) (nJL k) *
              (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c)) =
          ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((ω (u i) c + ω (u k) c) / 2) * (scalarMean (nJL i) (nJL k) *
              (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c)) := fun c ↦
      sbp_weighted_diag_vanish_split Q E hQSBP hEdiag (fun i ↦ ω (u i) c)
        (fun i k ↦ scalarMean (nJL i) (nJL k) *
          (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c)
        (fun i k ↦ by
          rw [scalarMean_comm, hHsym.apply (hu k) (hu i), vecJump_swap, Matrix.mulVec_neg,
            Pi.neg_apply, mul_neg])
    calc
      ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (scalarMean (nJL i) (nJL k) *
            (ω (u i) ⬝ᵥ (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))))
        = ∑ c : Fin n, ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (ω (u i) c * (scalarMean (nJL i) (nJL k) *
              (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c)) := by
            simp_rw [dotProduct, Finset.mul_sum]
            rw [sum_sum_sum_comm_curv]
            exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ c : Fin n, ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((ω (u i) c + ω (u k) c) / 2) * (scalarMean (nJL i) (nJL k) *
              (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))) c)) :=
            Finset.sum_congr rfl fun c _ ↦ hcomp c
      _ = ∑ i : Fin N, ∑ k : Fin N,
            Q i k * scalarMean (nJL i) (nJL k) *
              (vecMean (ω (u i)) (ω (u k)) ⬝ᵥ
                (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k)))) := by
            simp_rw [dotProduct, vecMean_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
              Finset.mul_sum]
            conv_rhs => rw [sum_sum_sum_comm_curv]
            exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun k _ ↦ by ring
  have h1alphaPart :
      ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (scalarMean (nJL i) (nJL k) *
            (((H (u i))ᵀ *ᵥ ω (u i)) ⬝ᵥ vecJump (g (u i)) (g (u k)))) =
        ∑ i : Fin N, ∑ k : Fin N,
          Q i k * scalarMean (nJL i) (nJL k) *
            (vecMean ((H (u i))ᵀ *ᵥ ω (u i)) ((H (u k))ᵀ *ᵥ ω (u k)) ⬝ᵥ
              vecJump (g (u i)) (g (u k))) := by
    have hcomp : ∀ r : Fin m,
        ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((H (u i))ᵀ *ᵥ ω (u i)) r *
              (scalarMean (nJL i) (nJL k) * vecJump (g (u i)) (g (u k)) r)) =
          ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((((H (u i))ᵀ *ᵥ ω (u i)) r + ((H (u k))ᵀ *ᵥ ω (u k)) r) / 2) *
              (scalarMean (nJL i) (nJL k) * vecJump (g (u i)) (g (u k)) r)) := fun r ↦
      sbp_weighted_diag_vanish_split Q E hQSBP hEdiag
        (fun i ↦ ((H (u i))ᵀ *ᵥ ω (u i)) r)
        (fun i k ↦ scalarMean (nJL i) (nJL k) * vecJump (g (u i)) (g (u k)) r)
        (fun i k ↦ by rw [scalarMean_comm, vecJump_swap, Pi.neg_apply, mul_neg])
    calc
      ∑ i : Fin N, ∑ k : Fin N,
          Q i k * (scalarMean (nJL i) (nJL k) *
            (((H (u i))ᵀ *ᵥ ω (u i)) ⬝ᵥ vecJump (g (u i)) (g (u k))))
        = ∑ r : Fin m, ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((H (u i))ᵀ *ᵥ ω (u i)) r *
              (scalarMean (nJL i) (nJL k) * vecJump (g (u i)) (g (u k)) r)) := by
            simp_rw [dotProduct, Finset.mul_sum]
            rw [sum_sum_sum_comm_curv]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ r : Fin m, ∑ i : Fin N, ∑ k : Fin N,
            Q i k * (((((H (u i))ᵀ *ᵥ ω (u i)) r + ((H (u k))ᵀ *ᵥ ω (u k)) r) / 2) *
              (scalarMean (nJL i) (nJL k) * vecJump (g (u i)) (g (u k)) r)) :=
            Finset.sum_congr rfl fun r _ ↦ hcomp r
      _ = ∑ i : Fin N, ∑ k : Fin N,
            Q i k * scalarMean (nJL i) (nJL k) *
              (vecMean ((H (u i))ᵀ *ᵥ ω (u i)) ((H (u k))ᵀ *ᵥ ω (u k)) ⬝ᵥ
                vecJump (g (u i)) (g (u k))) := by
            simp_rw [dotProduct, vecMean_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
              Finset.mul_sum]
            conv_rhs => rw [sum_sum_sum_comm_curv]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun k _ ↦ by ring
  have hcomb :
      (∑ i : Fin N, ∑ k : Fin N,
          Q i k * scalarMean (nJL i) (nJL k) * ((ω (u i) - ω (u k)) ⬝ᵥ fVol (u i) (u k))) +
          α * (∑ i : Fin N, ∑ k : Fin N,
            Q i k * scalarMean (nJL i) (nJL k) *
              (vecMean (ω (u i)) (ω (u k)) ⬝ᵥ
                (HVol (u i) (u k) *ᵥ vecJump (g (u i)) (g (u k))))) +
          (1 - α) * (∑ i : Fin N, ∑ k : Fin N,
            Q i k * scalarMean (nJL i) (nJL k) *
              (vecMean ((H (u i))ᵀ *ᵥ ω (u i)) ((H (u k))ᵀ *ᵥ ω (u k)) ⬝ᵥ
                vecJump (g (u i)) (g (u k)))) =
        ∑ i : Fin N, ∑ k : Fin N,
          (mW i * D i k) * scalarMean (nJL i) (nJL k) *
            (fluxPotential f F ω (u i) - fluxPotential f F ω (u k)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hECik := hEC (u i) (hu i) (u k) (hu k)
    simp only [vecJump_apply, scalarJump_apply, sub_dotProduct, hQ_apply] at hECik ⊢
    linear_combination -((mW i * D i k) * scalarMean (nJL i) (nJL k)) * hECik
  have hpsi := sbp_weighted_metric_fluxPotential_eq hSBP hEdiag hDrow nJL
    (fun k ↦ fluxPotential f F ω (u k))
  rw [hdecomp, hconsPart, halphaPart, h1alphaPart]
  linarith

/-- Total curvilinear SBP volume entropy contraction identity under the discrete metric identities:
all interior flux-potential terms cancel identically, leaving only boundary flux-potential and
contravariant physical-flux contributions. -/
theorem sbpCurvilinearVol_entropy_eq {p : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    {R : Matrix (Fin Nb) (Fin N) ℝ} {B : Matrix (Fin Nb) (Fin Nb) ℝ}
    {N_op : Fin d → Matrix (Fin Nb) (Fin Nb) ℝ} {nodes : Fin N → Fin d → ℝ}
    {metric : Fin d → Fin d → Fin N → ℝ}
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) R B N_op nodes)
    (hEdiag : ∀ (j : Fin d) (i k : Fin N), i ≠ k → (Rᵀ * B * N_op j * R) i k = 0)
    (hM : IsDiscreteMetricIdentity D metric)
    {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)} {F : Fin d → (Fin n → ℝ) → ℝ}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hfcons : ∀ l : Fin d, IsConsistentFlux Y (f l) (fVol l))
    (hfsym : ∀ l : Fin d, IsSymmetricFlux Y (fVol l))
    (hHsym : ∀ l : Fin d, IsSymmetricFlux Y (HVol l))
    (hEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    {u : Fin N → Fin n → ℝ} (hu : ∀ i : Fin N, u i ∈ Y) :
    ∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ sbpCurvilinearVol α D metric fVol H HVol g u i) =
      ∑ j : Fin d, ∑ l : Fin d,
        (-(∑ k : Fin N, (Rᵀ * B * N_op j * R) k k * metric j l k *
            fluxPotential (f l) (F l) ω (u k)) +
          ∑ k : Fin N, (Rᵀ * B * N_op j * R) k k * metric j l k * (ω (u k) ⬝ᵥ f l (u k))) := by
  have hsum :
      ∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ sbpCurvilinearVol α D metric fVol H HVol g u i) =
        ∑ j : Fin d, ∑ l : Fin d,
          (-(∑ k : Fin N, (Rᵀ * B * N_op j * R) k k * metric j l k *
              fluxPotential (f l) (F l) ω (u k)) +
            (∑ i : Fin N, mW i * fluxPotential (f l) (F l) ω (u i) *
              (∑ k : Fin N, D j i k * metric j l k)) +
            ∑ k : Fin N, (Rᵀ * B * N_op j * R) k k * metric j l k * (ω (u k) ⬝ᵥ f l (u k))) := by
    have hrearr :
        ∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ sbpCurvilinearVol α D metric fVol H HVol g u i) =
          ∑ j : Fin d, ∑ l : Fin d, ∑ i : Fin N,
            mW i * (ω (u i) ⬝ᵥ sbpCurvilinearVolTerm α (D j) (metric j l) (fVol l) (H l) (HVol l)
              (g l) u i) := by
      simp_rw [sbpCurvilinearVol_apply, dotProduct_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    rw [hrearr]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
      sbpCurvilinearVolTerm_entropy_eq α (hSBP.sbp_eq j) (hEdiag j) (hSBP.row_sum_eq_zero j)
        (metric j l) (hfcons l) (hfsym l) (hHsym l) (hEC l) hu
  have hmetricZero :
      ∑ j : Fin d, ∑ l : Fin d,
          ∑ i : Fin N, mW i * fluxPotential (f l) (F l) ω (u i) *
            (∑ k : Fin N, D j i k * metric j l k) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum, hM.sum_eq_zero l i, mul_zero]
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  linarith

/-- Total outward boundary numerical entropy flux `1ᵀ Rᵀ B F̃^{num}` on a curvilinear element. -/
@[expose] noncomputable def sbpCurvilinearEntropyFlux (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)) (F : Fin d → (Fin n → ℝ) → ℝ)
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) : ℝ :=
  ∑ b : Fin Nb, bW b * ∑ l : Fin d,
    let s := curvilinearBndNormal bndNode nRef metric l b
    s * ncConvexNumericalEntropyFlux α ω (f l) (F l) (H l) (g l) (fNum l) (HNum l)
      (orientedLeft s (u (bndNode b)) (uExt b))
      (orientedRight s (u (bndNode b)) (uExt b))

theorem sbpCurvilinearEntropyFlux_def (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)) (F : Fin d → (Fin n → ℝ) → ℝ)
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCurvilinearEntropyFlux α bndNode bW nRef metric ω f F H g fNum HNum u uExt =
      ∑ b : Fin Nb, bW b * ∑ l : Fin d,
        let s := curvilinearBndNormal bndNode nRef metric l b
        s * ncConvexNumericalEntropyFlux α ω (f l) (F l) (H l) (g l) (fNum l) (HNum l)
          (orientedLeft s (u (bndNode b)) (uExt b))
          (orientedRight s (u (bndNode b)) (uExt b)) := rfl

/-- On `cartesianMetric d N`, `sbpCurvilinearEntropyFlux` equals `sbpCartesianEntropyFlux`. -/
theorem sbpCurvilinearEntropyFlux_cartesianMetric (α : ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)) (F : Fin d → (Fin n → ℝ) → ℝ)
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCurvilinearEntropyFlux α bndNode bW nRef (cartesianMetric d N) ω f F H g fNum HNum u uExt =
      sbpCartesianEntropyFlux α bndNode bW nRef ω f F H g fNum HNum u uExt := by
  simp [sbpCurvilinearEntropyFlux_def, sbpCartesianEntropyFlux_def]

/-- Exact curvilinear SBP element entropy balance identity: under discrete metric identities and
consistent symmetric entropy-conservative volume fluxes,
`ω · M (J ∂_t u) + 1ᵀ Rᵀ B F̃^{num}` equals the boundary-weighted sum of `|n^{phys}_l(b)| / 2`
times the two-point Tadmor nonconservative residual. -/
theorem sbpCurvilinear_entropy_balance_eq {p : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    {bndNode : Fin Nb → Fin N} {bW : Fin Nb → ℝ} {nRef : Fin d → Fin Nb → ℝ}
    {nodes : Fin N → Fin d → ℝ} {metric : Fin d → Fin d → Fin N → ℝ}
    (hmW : ∀ i : Fin N, mW i ≠ 0)
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) (nodalBoundaryMatrix bndNode)
      (Matrix.diagonal bW) (fun j ↦ Matrix.diagonal (nRef j)) nodes)
    (hM : IsDiscreteMetricIdentity D metric)
    {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)} {F : Fin d → (Fin n → ℝ) → ℝ}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    {HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hfcons : ∀ l : Fin d, IsConsistentFlux Y (f l) (fVol l))
    (hfsym : ∀ l : Fin d, IsSymmetricFlux Y (fVol l))
    (hHsym : ∀ l : Fin d, IsSymmetricFlux Y (HVol l))
    (hVolEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    {u : Fin N → Fin n → ℝ} (uExt : Fin Nb → Fin n → ℝ) (hu : ∀ i : Fin N, u i ∈ Y) :
    (∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ
        sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i)) +
        sbpCurvilinearEntropyFlux α bndNode bW nRef metric ω f F H g fNum HNum u uExt =
      ∑ b : Fin Nb, bW b * ∑ l : Fin d,
        let s := curvilinearBndNormal bndNode nRef metric l b
        let uL := orientedLeft s (u (bndNode b)) (uExt b)
        let uR := orientedRight s (u (bndNode b)) (uExt b)
        (|s| / 2) * (vecJump (ω uL) (ω uR) ⬝ᵥ fNum l uL uR -
          α * (vecMean (ω uL) (ω uR) ⬝ᵥ (HNum l uL uR *ᵥ vecJump (g l uL) (g l uR))) -
          (1 - α) * (vecMean ((H l uL)ᵀ *ᵥ ω uL) ((H l uR)ᵀ *ᵥ ω uR) ⬝ᵥ
            vecJump (g l uL) (g l uR)) -
          scalarJump (fluxPotential (f l) (F l) ω uL) (fluxPotential (f l) (F l) ω uR)) := by
  have hvol := sbpCurvilinearVol_entropy_eq α hSBP
    (fun j _ _ hik ↦ nodalBoundaryMatrix_boundaryOp_offDiag bndNode bW (nRef j) hik)
    hM hfcons hfsym hHsym hVolEC hu
  have hrhs :
      ∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ
          sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i) =
        -(∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ sbpCurvilinearVol α D metric fVol H HVol g u i)) -
          ∑ i : Fin N, ω (u i) ⬝ᵥ
            sbpCurvilinearMassSurf α bndNode bW nRef metric f fNum H HNum g u uExt i := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sbpCurvilinearRHS_apply, sbpCurvilinearSurf_apply, dotProduct_sub, dotProduct_neg,
      dotProduct_smul, smul_eq_mul]
    have hmi : mW i * (mW i)⁻¹ = 1 := mul_inv_cancel₀ (hmW i)
    linear_combination -(ω (u i) ⬝ᵥ
      sbpCurvilinearMassSurf α bndNode bW nRef metric f fNum H HNum g u uExt i) * hmi
  have hsurf :
      ∑ i : Fin N, ω (u i) ⬝ᵥ
          sbpCurvilinearMassSurf α bndNode bW nRef metric f fNum H HNum g u uExt i =
        (∑ b : Fin Nb, bW b * ∑ l : Fin d,
            ω (u (bndNode b)) ⬝ᵥ
              sbpBoundaryFluxDir α (curvilinearBndNormal bndNode nRef metric l b)
                (fNum l) (H l) (HNum l) (g l) (u (bndNode b)) (uExt b)) -
          ∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin N,
            ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
              nodalBoundaryMatrix bndNode) k k * metric j l k * (ω (u k) ⬝ᵥ f l (u k)) := by
    simp only [sbpCurvilinearMassSurf_apply, dotProduct_sub, Finset.sum_sub_distrib]
    congr 1
    · simp_rw [dotProduct_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single (bndNode b)
        (fun i _ hi ↦ by simp [Ne.symm hi])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [dotProduct_smul, dotProduct_sum, smul_eq_mul]
    · simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hpsi :
      ∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin N,
          ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
            nodalBoundaryMatrix bndNode) k k * metric j l k *
            fluxPotential (f l) (F l) ω (u k) =
        ∑ b : Fin Nb, bW b * ∑ l : Fin d,
          curvilinearBndNormal bndNode nRef metric l b *
            fluxPotential (f l) (F l) ω (u (bndNode b)) := by
    have hstep : ∀ j l : Fin d,
        ∑ k : Fin N,
            ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
              nodalBoundaryMatrix bndNode) k k * metric j l k *
              fluxPotential (f l) (F l) ω (u k) =
          ∑ b : Fin Nb, bW b * nRef j b *
            (metric j l (bndNode b) * fluxPotential (f l) (F l) ω (u (bndNode b))) := fun j l ↦ by
      have hmul : ∀ k : Fin N,
          ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
            nodalBoundaryMatrix bndNode) k k * metric j l k *
              fluxPotential (f l) (F l) ω (u k) =
          ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
            nodalBoundaryMatrix bndNode) k k *
              (metric j l k * fluxPotential (f l) (F l) ω (u k)) := fun _ ↦ by ring
      simp_rw [hmul, sum_nodalBoundaryOp_diag_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext l; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [curvilinearBndNormal_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrhs, hvol, hsurf]
  simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hcancel :
      -(-(∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin N,
            ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
              nodalBoundaryMatrix bndNode) k k * metric j l k *
              fluxPotential (f l) (F l) ω (u k)) +
          ∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin N,
            ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
              nodalBoundaryMatrix bndNode) k k * metric j l k * (ω (u k) ⬝ᵥ f l (u k))) -
        ((∑ b : Fin Nb, bW b * ∑ l : Fin d,
            ω (u (bndNode b)) ⬝ᵥ
              sbpBoundaryFluxDir α (curvilinearBndNormal bndNode nRef metric l b)
                (fNum l) (H l) (HNum l) (g l) (u (bndNode b)) (uExt b)) -
          ∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin N,
            ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
              nodalBoundaryMatrix bndNode) k k * metric j l k * (ω (u k) ⬝ᵥ f l (u k))) +
        sbpCurvilinearEntropyFlux α bndNode bW nRef metric ω f F H g fNum HNum u uExt =
      (∑ b : Fin Nb, bW b * ∑ l : Fin d,
          curvilinearBndNormal bndNode nRef metric l b *
            fluxPotential (f l) (F l) ω (u (bndNode b))) -
        (∑ b : Fin Nb, bW b * ∑ l : Fin d,
          ω (u (bndNode b)) ⬝ᵥ
            sbpBoundaryFluxDir α (curvilinearBndNormal bndNode nRef metric l b)
              (fNum l) (H l) (HNum l) (g l) (u (bndNode b)) (uExt b)) +
        sbpCurvilinearEntropyFlux α bndNode bW nRef metric ω f F H g fNum HNum u uExt := by
    rw [hpsi]; ring
  rw [hcancel, sbpCurvilinearEntropyFlux_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦
    sbpBoundary_node_entropy_residual_eq α (curvilinearBndNormal bndNode nRef metric l b)
      ω (f l) (F l) (H l) (g l) (fNum l) (HNum l) (u (bndNode b)) (uExt b)

/-- Curvilinear SBP entropy-stability theorem: under discrete metric identities, diagonal mass and
boundary operators, consistent symmetric entropy-conservative volume fluxes, and entropy-stable
surface fluxes, the curvilinear semi-discretization satisfies
`ω · M (J ∂_t u) ≤ -1ᵀ Rᵀ B F̃^{num}`. -/
theorem sbpCurvilinear_entropy_stable {p : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    {bndNode : Fin Nb → Fin N} {bW : Fin Nb → ℝ} {nRef : Fin d → Fin Nb → ℝ}
    {nodes : Fin N → Fin d → ℝ} {metric : Fin d → Fin d → Fin N → ℝ}
    (hmW : ∀ i : Fin N, mW i ≠ 0) (hbW : ∀ b : Fin Nb, 0 ≤ bW b)
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) (nodalBoundaryMatrix bndNode)
      (Matrix.diagonal bW) (fun j ↦ Matrix.diagonal (nRef j)) nodes)
    (hM : IsDiscreteMetricIdentity D metric)
    {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)} {F : Fin d → (Fin n → ℝ) → ℝ}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hfcons : ∀ l : Fin d, IsConsistentFlux Y (f l) (fVol l))
    (hfsym : ∀ l : Fin d, IsSymmetricFlux Y (fVol l))
    (hHsym : ∀ l : Fin d, IsSymmetricFlux Y (HVol l))
    (hVolEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    (hSurfES : IsMultidimNCConvexEntropyStable Y α ω f F H g fNum HNum)
    {u : Fin N → Fin n → ℝ} {uExt : Fin Nb → Fin n → ℝ}
    (hu : ∀ i : Fin N, u i ∈ Y) (huExt : ∀ b : Fin Nb, uExt b ∈ Y) :
    ∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ
        sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i) ≤
      -sbpCurvilinearEntropyFlux α bndNode bW nRef metric ω f F H g fNum HNum u uExt := by
  have hbal := sbpCurvilinear_entropy_balance_eq α hmW hSBP hM fNum HNum hfcons hfsym hHsym
    hVolEC uExt hu
  have hnonpos :
      (∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ
          sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i)) +
        sbpCurvilinearEntropyFlux α bndNode bW nRef metric ω f F H g fNum HNum u uExt ≤ 0 := by
    rw [hbal]
    refine Finset.sum_nonpos fun b _ ↦ mul_nonpos_of_nonneg_of_nonpos (hbW b) ?_
    refine Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    exact sub_nonpos.mpr (hSurfES l
      (orientedLeft (curvilinearBndNormal bndNode nRef metric l b) (u (bndNode b)) (uExt b))
      (orientedLeft_mem (hu (bndNode b)) (huExt b))
      (orientedRight (curvilinearBndNormal bndNode nRef metric l b) (u (bndNode b)) (uExt b))
      (orientedRight_mem (hu (bndNode b)) (huExt b)))
  linarith

/-- Curvilinear SBP entropy-conservation theorem: when the surface fluxes `fNum`, `HNum` are
entropy-conservative, the curvilinear semi-discretization satisfies the exact balance
`ω · M (J ∂_t u) = -1ᵀ Rᵀ B F̃^{num}`. -/
theorem sbpCurvilinear_entropy_conservative {p : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    {bndNode : Fin Nb → Fin N} {bW : Fin Nb → ℝ} {nRef : Fin d → Fin Nb → ℝ}
    {nodes : Fin N → Fin d → ℝ} {metric : Fin d → Fin d → Fin N → ℝ}
    (hmW : ∀ i : Fin N, mW i ≠ 0)
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) (nodalBoundaryMatrix bndNode)
      (Matrix.diagonal bW) (fun j ↦ Matrix.diagonal (nRef j)) nodes)
    (hM : IsDiscreteMetricIdentity D metric)
    {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)} {F : Fin d → (Fin n → ℝ) → ℝ}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hfcons : ∀ l : Fin d, IsConsistentFlux Y (f l) (fVol l))
    (hfsym : ∀ l : Fin d, IsSymmetricFlux Y (fVol l))
    (hHsym : ∀ l : Fin d, IsSymmetricFlux Y (HVol l))
    (hVolEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    (hSurfEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fNum HNum)
    {u : Fin N → Fin n → ℝ} {uExt : Fin Nb → Fin n → ℝ}
    (hu : ∀ i : Fin N, u i ∈ Y) (huExt : ∀ b : Fin Nb, uExt b ∈ Y) :
    ∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ
        sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i) =
      -sbpCurvilinearEntropyFlux α bndNode bW nRef metric ω f F H g fNum HNum u uExt := by
  have hbal := sbpCurvilinear_entropy_balance_eq α hmW hSBP hM fNum HNum hfcons hfsym hHsym
    hVolEC uExt hu
  have hzero :
      (∑ i : Fin N, mW i * (ω (u i) ⬝ᵥ
          sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i)) +
        sbpCurvilinearEntropyFlux α bndNode bW nRef metric ω f F H g fNum HNum u uExt = 0 := by
    rw [hbal]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Finset.sum_eq_zero fun l _ ↦ ?_, mul_zero]
    dsimp only
    rw [sub_eq_zero.mpr (hSurfEC l
      (orientedLeft (curvilinearBndNormal bndNode nRef metric l b) (u (bndNode b)) (uExt b))
      (orientedLeft_mem (hu (bndNode b)) (huExt b))
      (orientedRight (curvilinearBndNormal bndNode nRef metric l b) (u (bndNode b)) (uExt b))
      (orientedRight_mem (hu (bndNode b)) (huExt b))), mul_zero]
  linarith

/-- Jacobian-scaled curvilinear SBP entropy-stability corollary: for non-singular nodal Jacobian
`J i ≠ 0` and physical semi-discrete derivative `∂_t u_i = (J i)⁻¹ • sbpCurvilinearRHS ... i`,
the physical-volume weighted entropy rate satisfies
`∑ i, (mW i * J i) * (ω (u i) ⬝ᵥ ∂_t u_i) ≤ -1ᵀ Rᵀ B F̃^{num}`. -/
theorem sbpCurvilinear_jacobian_entropy_stable {p : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW J : Fin N → ℝ}
    {bndNode : Fin Nb → Fin N} {bW : Fin Nb → ℝ} {nRef : Fin d → Fin Nb → ℝ}
    {nodes : Fin N → Fin d → ℝ} {metric : Fin d → Fin d → Fin N → ℝ}
    (hmW : ∀ i : Fin N, mW i ≠ 0) (hJ : ∀ i : Fin N, J i ≠ 0) (hbW : ∀ b : Fin Nb, 0 ≤ bW b)
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) (nodalBoundaryMatrix bndNode)
      (Matrix.diagonal bW) (fun j ↦ Matrix.diagonal (nRef j)) nodes)
    (hM : IsDiscreteMetricIdentity D metric)
    {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)} {F : Fin d → (Fin n → ℝ) → ℝ}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hfcons : ∀ l : Fin d, IsConsistentFlux Y (f l) (fVol l))
    (hfsym : ∀ l : Fin d, IsSymmetricFlux Y (fVol l))
    (hHsym : ∀ l : Fin d, IsSymmetricFlux Y (HVol l))
    (hVolEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    (hSurfES : IsMultidimNCConvexEntropyStable Y α ω f F H g fNum HNum)
    {u : Fin N → Fin n → ℝ} {uExt : Fin Nb → Fin n → ℝ}
    (hu : ∀ i : Fin N, u i ∈ Y) (huExt : ∀ b : Fin Nb, uExt b ∈ Y) :
    ∑ i : Fin N, (mW i * J i) * (ω (u i) ⬝ᵥ ((J i)⁻¹ •
        sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i)) ≤
      -sbpCurvilinearEntropyFlux α bndNode bW nRef metric ω f F H g fNum HNum u uExt := by
  have hcancel : ∀ i : Fin N,
      (mW i * J i) * (ω (u i) ⬝ᵥ ((J i)⁻¹ •
        sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i)) =
      mW i * (ω (u i) ⬝ᵥ
        sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i) :=
    fun i ↦ by
      rw [dotProduct_smul, smul_eq_mul]
      have hJi : J i * (J i)⁻¹ = 1 := mul_inv_cancel₀ (hJ i)
      linear_combination (mW i * (ω (u i) ⬝ᵥ
        sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i)) * hJi
  simp_rw [hcancel]
  exact sbpCurvilinear_entropy_stable α hmW hbW hSBP hM hfcons hfsym hHsym hVolEC hSurfES hu huExt

/-- Jacobian-scaled curvilinear SBP entropy-conservation corollary. -/
theorem sbpCurvilinear_jacobian_entropy_conservative {p : ℕ} {Y : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW J : Fin N → ℝ}
    {bndNode : Fin Nb → Fin N} {bW : Fin Nb → ℝ} {nRef : Fin d → Fin Nb → ℝ}
    {nodes : Fin N → Fin d → ℝ} {metric : Fin d → Fin d → Fin N → ℝ}
    (hmW : ∀ i : Fin N, mW i ≠ 0) (hJ : ∀ i : Fin N, J i ≠ 0)
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) (nodalBoundaryMatrix bndNode)
      (Matrix.diagonal bW) (fun j ↦ Matrix.diagonal (nRef j)) nodes)
    (hM : IsDiscreteMetricIdentity D metric)
    {ω : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)} {F : Fin d → (Fin n → ℝ) → ℝ}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hfcons : ∀ l : Fin d, IsConsistentFlux Y (f l) (fVol l))
    (hfsym : ∀ l : Fin d, IsSymmetricFlux Y (fVol l))
    (hHsym : ∀ l : Fin d, IsSymmetricFlux Y (HVol l))
    (hVolEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fVol HVol)
    (hSurfEC : IsMultidimNCConvexEntropyConservative Y α ω f F H g fNum HNum)
    {u : Fin N → Fin n → ℝ} {uExt : Fin Nb → Fin n → ℝ}
    (hu : ∀ i : Fin N, u i ∈ Y) (huExt : ∀ b : Fin Nb, uExt b ∈ Y) :
    ∑ i : Fin N, (mW i * J i) * (ω (u i) ⬝ᵥ ((J i)⁻¹ •
        sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i)) =
      -sbpCurvilinearEntropyFlux α bndNode bW nRef metric ω f F H g fNum HNum u uExt := by
  have hcancel : ∀ i : Fin N,
      (mW i * J i) * (ω (u i) ⬝ᵥ ((J i)⁻¹ •
        sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i)) =
      mW i * (ω (u i) ⬝ᵥ
        sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i) :=
    fun i ↦ by
      rw [dotProduct_smul, smul_eq_mul]
      have hJi : J i * (J i)⁻¹ = 1 := mul_inv_cancel₀ (hJ i)
      linear_combination (mW i * (ω (u i) ⬝ᵥ
        sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt i)) * hJi
  simp_rw [hcancel]
  exact sbpCurvilinear_entropy_conservative α hmW hSBP hM hfcons hfsym hHsym hVolEC hSurfEC hu huExt

end CurvilinearEntropy

end Papers.arxiv_2603_18978
