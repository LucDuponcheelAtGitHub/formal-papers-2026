module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.MildSolutions

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Truncated Finite-Dimensional Two-Component Becker--Döring ODEs

This module constructs global smooth solutions to the finite-dimensional truncated two-component
Becker--Döring system on `omegaLe N` ($N \ge 2$) for arbitrary non-negative initial data $c^{0,N}$,
and establishes their fundamental a priori properties under standard Lean axioms.

## Main declarations

* `truncFluxR`, `truncFluxS`, `truncRHS`: reaction fluxes and right-hand side of the $N$-truncated
  Becker--Döring system on `omegaLe N`.
* `TruncatedSolution`: structure bundling a global $C^1$ non-negative solution to the $N$-truncated
  ODE on $[0, \infty)$ that vanishes outside `omegaLe N`.
* `exists_truncatedSolution`: global existence of a `TruncatedSolution` for any $N \ge 2$,
  non-negative rates, and non-negative initial data $c^{0,N}$ on `omegaLe N`.
* `TruncatedSolution.strictPos`: strict positivity preservation on $[0, \infty)$ whenever the
  initial data $c^{0,N}$ is strictly positive on `omegaLe N`.
* `TruncatedSolution.weak_form_deriv`: exact finite-dimensional weak form identity for the time
  derivative of $\sum_{p \in \Omega_{\le N}} g_p c_p^N(t)$.
* `TruncatedSolution.typeIMass_eq`, `TruncatedSolution.typeIIMass_eq`,
  `TruncatedSolution.bdNorm_eq`: exact conservation of truncated Type I and Type II masses.
* `TruncatedSolution.fragmentation_integral_le`: integrated cluster-count fragmentation bound.
* `TruncatedSolution.superlinear_moment_le`: de la Vallée Poussin superlinear moment growth bound.

## Source correspondence

* Finite-dimensional truncated system underlying Theorem 1.2 (`mcBDCauchy`, `Introduction.tex`
  lines 76–78) and Theorem 1.3 (`entropyInequality`, `Introduction.tex` lines 91–103).

## Formalization Notes

None.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2609_29891

/-! ### Truncated Fluxes, Right-Hand Side, and Weak Form Identity -/

/-- Truncated Type I flux at $p \in \Omega$, cut off to zero outside `omegaLe (N - 1)`. -/
@[expose]
def truncFluxR (a b : ℕ × ℕ → ℝ) (N : ℕ) (c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if p ∈ omegaLe (N - 1) then fluxR a b c p else 0

lemma truncFluxR_def (a b : ℕ × ℕ → ℝ) (N : ℕ) (c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    truncFluxR a b N c p = if p ∈ omegaLe (N - 1) then fluxR a b c p else 0 := rfl

/-- Truncated Type II flux at $p \in \Omega$, cut off to zero outside `omegaLe (N - 1)`. -/
@[expose]
def truncFluxS (aDot bDot : ℕ × ℕ → ℝ) (N : ℕ) (c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if p ∈ omegaLe (N - 1) then fluxS aDot bDot c p else 0

lemma truncFluxS_def (aDot bDot : ℕ × ℕ → ℝ) (N : ℕ) (c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    truncFluxS aDot bDot N c p = if p ∈ omegaLe (N - 1) then fluxS aDot bDot c p else 0 := rfl

/-- Right-hand side of the $N$-truncated two-component Becker--Döring ODE at cluster $p$. -/
@[expose]
def truncRHS (a aDot b bDot : ℕ × ℕ → ℝ) (N : ℕ) (c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if p = (1, 0) then
    -(truncFluxR a b N c (1, 0) + truncFluxS aDot bDot N c (1, 0) +
      ∑ q ∈ omegaLe (N - 1), fluxR a b c q)
  else if p = (0, 1) then
    -(truncFluxR a b N c (0, 1) + truncFluxS aDot bDot N c (0, 1) +
      ∑ q ∈ omegaLe (N - 1), fluxS aDot bDot c q)
  else if p ∈ omegaLe N then
    -(delr (truncFluxR a b N c) p + dels (truncFluxS aDot bDot N c) p)
  else 0

lemma truncRHS_def (a aDot b bDot : ℕ × ℕ → ℝ) (N : ℕ) (c : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    truncRHS a aDot b bDot N c p =
      if p = (1, 0) then
        -(truncFluxR a b N c (1, 0) + truncFluxS aDot bDot N c (1, 0) +
          ∑ q ∈ omegaLe (N - 1), fluxR a b c q)
      else if p = (0, 1) then
        -(truncFluxR a b N c (0, 1) + truncFluxS aDot bDot N c (0, 1) +
          ∑ q ∈ omegaLe (N - 1), fluxS aDot bDot c q)
      else if p ∈ omegaLe N then
        -(delr (truncFluxR a b N c) p + dels (truncFluxS aDot bDot N c) p)
      else 0 := rfl

private lemma truncRHS_eq_unified (a aDot b bDot : ℕ × ℕ → ℝ) (N : ℕ)
    (c : ℕ × ℕ → ℝ) {p : ℕ × ℕ} (hp : p ∈ omegaLe N) :
    truncRHS a aDot b bDot N c p =
      -(delr (truncFluxR a b N c) p + dels (truncFluxS aDot bDot N c) p) -
        (if p = (1, 0) then ∑ q ∈ omegaLe (N - 1), fluxR a b c q else 0) -
        (if p = (0, 1) then ∑ q ∈ omegaLe (N - 1), fluxS aDot bDot c q else 0) := by
  rw [truncRHS_def]
  by_cases h10 : p = (1, 0)
  · subst h10
    simp only [↓reduceIte, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_self, sub_zero]
    rw [delr_one_zero, dels_zero_snd_of_pos _ (by omega)]; ring
  · by_cases h01 : p = (0, 1)
    · subst h01
      simp only [↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, sub_zero]
      rw [delr_zero_fst_of_pos _ (by omega), dels_zero_one]; ring
    · simp [h10, h01, hp]

private lemma sum_omegaLe_delr_trunc (g J : ℕ × ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hJ : ∀ p ∈ omegaEq N, J p = 0) :
    -(∑ p ∈ omegaLe N, g p * delr J p) = ∑ q ∈ omegaLe (N - 1), delr g (q.1 + 1, q.2) * J q := by
  have hsplit : omegaLe N = omegaLe (N - 1) ∪ omegaEq N := by
    ext p; simp only [mem_omegaLe_iff, Finset.mem_union, mem_omegaEq_iff]; omega
  have hdisj : Disjoint (omegaLe (N - 1)) (omegaEq N) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rw [mem_omegaLe_iff] at h1; rw [mem_omegaEq_iff] at h2; omega
  have hexp : ∑ p ∈ omegaLe N, g p * delr J p = (∑ p ∈ omegaLe N, g p * J p) -
      ∑ p ∈ omegaLe N, g p * (if p.1 = 0 then 0 else extOmega J (p.1 - 1, p.2)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [delr_def, extOmega_of_mem (mem_omegaLe_iff.mp hp).1]; ring
  have hshift : ∑ p ∈ omegaLe N, g p * (if p.1 = 0 then 0 else extOmega J (p.1 - 1, p.2)) =
      ∑ q ∈ omegaLe (N - 1), g (q.1 + 1, q.2) * J q := by
    have hzero : ∑ p ∈ omegaLe N, g p * (if p.1 = 0 then 0 else extOmega J (p.1 - 1, p.2)) =
        ∑ p ∈ (omegaLe N).filter (fun p ↦ p.1 ≠ 0 ∧ 1 ≤ p.1 - 1 + p.2),
          g p * J (p.1 - 1, p.2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : p.1 = 0
      · simp [h1]
      · by_cases h2 : 1 ≤ p.1 - 1 + p.2
        · simp [h1, h2]
        · simp [h1, h2, extOmega_def]
    rw [hzero]; symm
    exact Finset.sum_bij' (fun q _ ↦ (q.1 + 1, q.2)) (fun p _ ↦ (p.1 - 1, p.2))
      (fun q hq ↦ by
        rw [mem_omegaLe_iff] at hq; simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq]; omega)
      (fun p hp ↦ by simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp ⊢; omega)
      (fun _ _ ↦ by ext <;> simp)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp; ext <;> simp; omega)
      (fun _ _ ↦ rfl)
  have hsum_N : ∑ p ∈ omegaLe N, g p * J p = ∑ q ∈ omegaLe (N - 1), g q * J q := by
    have hEq0 : ∑ p ∈ omegaEq N, g p * J p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [hJ p hp, mul_zero]
    rw [hsplit, Finset.sum_union hdisj, hEq0, add_zero]
  have hdiff : ∑ q ∈ omegaLe (N - 1), g (q.1 + 1, q.2) * J q - ∑ q ∈ omegaLe (N - 1), g q * J q =
      ∑ q ∈ omegaLe (N - 1), delr g (q.1 + 1, q.2) * J q := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q hq ↦ by
      rw [delr_succ_fst g (mem_Omega_of_mem_omegaLe hq)]; ring
  linarith

private lemma sum_omegaLe_dels_trunc (g J : ℕ × ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hJ : ∀ p ∈ omegaEq N, J p = 0) :
    -(∑ p ∈ omegaLe N, g p * dels J p) = ∑ q ∈ omegaLe (N - 1), dels g (q.1, q.2 + 1) * J q := by
  have hsplit : omegaLe N = omegaLe (N - 1) ∪ omegaEq N := by
    ext p; simp only [mem_omegaLe_iff, Finset.mem_union, mem_omegaEq_iff]; omega
  have hdisj : Disjoint (omegaLe (N - 1)) (omegaEq N) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rw [mem_omegaLe_iff] at h1; rw [mem_omegaEq_iff] at h2; omega
  have hexp : ∑ p ∈ omegaLe N, g p * dels J p = (∑ p ∈ omegaLe N, g p * J p) -
      ∑ p ∈ omegaLe N, g p * (if p.2 = 0 then 0 else extOmega J (p.1, p.2 - 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [dels_def, extOmega_of_mem (mem_omegaLe_iff.mp hp).1]; ring
  have hshift : ∑ p ∈ omegaLe N, g p * (if p.2 = 0 then 0 else extOmega J (p.1, p.2 - 1)) =
      ∑ q ∈ omegaLe (N - 1), g (q.1, q.2 + 1) * J q := by
    have hzero : ∑ p ∈ omegaLe N, g p * (if p.2 = 0 then 0 else extOmega J (p.1, p.2 - 1)) =
        ∑ p ∈ (omegaLe N).filter (fun p ↦ p.2 ≠ 0 ∧ 1 ≤ p.1 + (p.2 - 1)),
          g p * J (p.1, p.2 - 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : p.2 = 0
      · simp [h1]
      · by_cases h2 : 1 ≤ p.1 + (p.2 - 1)
        · simp [h1, h2]
        · simp [h1, h2, extOmega_def]
    rw [hzero]; symm
    exact Finset.sum_bij' (fun q _ ↦ (q.1, q.2 + 1)) (fun p _ ↦ (p.1, p.2 - 1))
      (fun q hq ↦ by
        rw [mem_omegaLe_iff] at hq; simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq]; omega)
      (fun p hp ↦ by simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp ⊢; omega)
      (fun _ _ ↦ by ext <;> simp)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp; ext <;> simp; omega)
      (fun _ _ ↦ rfl)
  have hsum_N : ∑ p ∈ omegaLe N, g p * J p = ∑ q ∈ omegaLe (N - 1), g q * J q := by
    have hEq0 : ∑ p ∈ omegaEq N, g p * J p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [hJ p hp, mul_zero]
    rw [hsplit, Finset.sum_union hdisj, hEq0, add_zero]
  have hdiff : ∑ q ∈ omegaLe (N - 1), g (q.1, q.2 + 1) * J q - ∑ q ∈ omegaLe (N - 1), g q * J q =
      ∑ q ∈ omegaLe (N - 1), dels g (q.1, q.2 + 1) * J q := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q hq ↦ by
      rw [dels_succ_snd g (mem_Omega_of_mem_omegaLe hq)]; ring
  linarith

/-- Exact discrete summation-by-parts identity for the truncated right-hand side `truncRHS`. -/
theorem sum_omegaLe_mul_truncRHS (a aDot b bDot : ℕ × ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (g c : ℕ × ℕ → ℝ) :
    ∑ p ∈ omegaLe N, g p * truncRHS a aDot b bDot N c p =
      ∑ q ∈ omegaLe (N - 1),
        ((delr g (q.1 + 1, q.2) - g (1, 0)) * fluxR a b c q +
          (dels g (q.1, q.2 + 1) - g (0, 1)) * fluxS aDot bDot c q) := by
  have h10_mem : (1, 0) ∈ omegaLe N := by rw [mem_omegaLe_iff]; omega
  have h01_mem : (0, 1) ∈ omegaLe N := by rw [mem_omegaLe_iff]; omega
  have hrewrite : ∑ p ∈ omegaLe N, g p * truncRHS a aDot b bDot N c p =
      -(∑ p ∈ omegaLe N, g p * delr (truncFluxR a b N c) p) +
        (-(∑ p ∈ omegaLe N, g p * dels (truncFluxS aDot bDot N c) p)) -
        g (1, 0) * (∑ q ∈ omegaLe (N - 1), fluxR a b c q) -
        g (0, 1) * (∑ q ∈ omegaLe (N - 1), fluxS aDot bDot c q) := by
    calc
      ∑ p ∈ omegaLe N, g p * truncRHS a aDot b bDot N c p
          = ∑ p ∈ omegaLe N, ((-(g p * delr (truncFluxR a b N c) p) +
              -(g p * dels (truncFluxS aDot bDot N c) p)) -
              (if p = (1, 0) then g (1, 0) * ∑ q ∈ omegaLe (N - 1), fluxR a b c q else 0) -
              (if p = (0, 1) then g (0, 1) * ∑ q ∈ omegaLe (N - 1), fluxS aDot bDot c q else 0)) :=
            Finset.sum_congr rfl fun p hp ↦ by
              rw [truncRHS_eq_unified a aDot b bDot N c hp]
              by_cases h1 : p = (1, 0)
              · subst h1; simp only [↓reduceIte, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_self]
                ring
              · by_cases h2 : p = (0, 1)
                · subst h2; simp only [h1, ↓reduceIte]; ring
                · simp only [h1, h2, ↓reduceIte]; ring
      _ = _ := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
              Finset.sum_ite_eq', h10_mem, h01_mem, ↓reduceIte]
  rw [hrewrite,
    sum_omegaLe_delr_trunc g (truncFluxR a b N c) N (by omega) fun p hp ↦ by
      rw [truncFluxR_def, ite_eq_right_iff]; intro h; rw [mem_omegaLe_iff] at h
      rw [mem_omegaEq_iff] at hp; omega,
    sum_omegaLe_dels_trunc g (truncFluxS aDot bDot N c) N (by omega) fun p hp ↦ by
      rw [truncFluxS_def, ite_eq_right_iff]; intro h; rw [mem_omegaLe_iff] at h
      rw [mem_omegaEq_iff] at hp; omega]
  have hR_eq : ∑ q ∈ omegaLe (N - 1), delr g (q.1 + 1, q.2) * truncFluxR a b N c q =
      ∑ q ∈ omegaLe (N - 1), delr g (q.1 + 1, q.2) * fluxR a b c q :=
    Finset.sum_congr rfl fun q hq ↦ by rw [truncFluxR_def, ite_eq_left_iff.mpr fun h ↦ absurd hq h]
  have hS_eq : ∑ q ∈ omegaLe (N - 1), dels g (q.1, q.2 + 1) * truncFluxS aDot bDot N c q =
      ∑ q ∈ omegaLe (N - 1), dels g (q.1, q.2 + 1) * fluxS aDot bDot c q :=
    Finset.sum_congr rfl fun q hq ↦ by rw [truncFluxS_def, ite_eq_left_iff.mpr fun h ↦ absurd hq h]
  rw [hR_eq, hS_eq, Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul]
  ring

/-! ### Clamped Globally Lipschitz Vector Field and Picard--Lindelöf Existence -/

private def clampVal (B x : ℝ) : ℝ := min (max x 0) (B + 1)

private lemma clampVal_nonneg {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : 0 ≤ clampVal B x :=
  le_min (le_max_right _ _) (by linarith)

private lemma clampVal_le (B x : ℝ) : clampVal B x ≤ B + 1 := min_le_right _ _

private lemma clampVal_eq_self {B x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ B + 1) : clampVal B x = x := by
  rw [clampVal, max_eq_left h0, min_eq_left h1]

private lemma abs_clampVal_sub_le (B x y : ℝ) : |clampVal B x - clampVal B y| ≤ |x - y| := by
  have h1 : |max x 0 - max y 0| ≤ |x - y| := by
    simpa [Real.dist_eq] using
      (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))).dist_le_mul x y
  have h2 : |min (max x 0) (B + 1) - min (max y 0) (B + 1)| ≤ |max x 0 - max y 0| := by
    simpa [Real.dist_eq] using
      (LipschitzWith.id.min (LipschitzWith.const (B + 1))).dist_le_mul (max x 0) (max y 0)
  exact h2.trans h1

private def extVec (N : ℕ) (v : omegaLe N → ℝ) (p : ℕ × ℕ) : ℝ :=
  if h : p ∈ omegaLe N then v ⟨p, h⟩ else 0

private def clampedVec (B : ℝ) (N : ℕ) (v : omegaLe N → ℝ) (p : ℕ × ℕ) : ℝ :=
  if h : p ∈ omegaLe N then clampVal B (v ⟨p, h⟩) else 0

private def clampedRHS (a aDot b bDot : ℕ × ℕ → ℝ) (B : ℝ) (N : ℕ)
    (v : omegaLe N → ℝ) : omegaLe N → ℝ :=
  fun p ↦ truncRHS a aDot b bDot N (clampedVec B N v) p.1

private lemma clampedVec_nonneg {B : ℝ} (hB : 0 ≤ B) (N : ℕ) (v : omegaLe N → ℝ) (p : ℕ × ℕ) :
    0 ≤ clampedVec B N v p := by
  dsimp only [clampedVec]; split_ifs; exacts [clampVal_nonneg hB _, le_rfl]

private lemma clampedVec_le {B : ℝ} (hB : 0 ≤ B) (N : ℕ) (v : omegaLe N → ℝ) (p : ℕ × ℕ) :
    clampedVec B N v p ≤ B + 1 := by
  dsimp only [clampedVec]; split_ifs; exacts [clampVal_le _ _, by linarith]

private lemma abs_clampedVec_sub_le (B : ℝ) (N : ℕ) (v w : omegaLe N → ℝ) (p : ℕ × ℕ) :
    |clampedVec B N v p - clampedVec B N w p| ≤ ‖v - w‖ := by
  dsimp only [clampedVec]
  split_ifs with h
  · exact (abs_clampVal_sub_le B _ _).trans (by
      simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (v - w) ⟨p, h⟩)
  · simp

private lemma clamped_bilinear_lip {B : ℝ} (hB : 0 ≤ B) (N : ℕ) (c₁ c₂ : ℝ)
    (m q r : ℕ × ℕ) (v w : omegaLe N → ℝ) :
    |c₁ * clampedVec B N v m * clampedVec B N v q - c₂ * clampedVec B N v r| ≤
        |c₁| * (B + 1) ^ 2 + |c₂| * (B + 1) ∧
    |(c₁ * clampedVec B N v m * clampedVec B N v q - c₂ * clampedVec B N v r) -
        (c₁ * clampedVec B N w m * clampedVec B N w q - c₂ * clampedVec B N w r)| ≤
        (2 * |c₁| * (B + 1) + |c₂|) * ‖v - w‖ := by
  have hB1 : 0 ≤ B + 1 := by linarith
  have h1 := clampedVec_nonneg hB N v m
  have h2 := clampedVec_nonneg hB N v q
  have h3 := clampedVec_nonneg hB N v r
  have hu1 := clampedVec_le hB N v m
  have hu2 := clampedVec_le hB N v q
  have hu3 := clampedVec_le hB N v r
  constructor
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
    have hp12 : clampedVec B N v m * clampedVec B N v q ≤ (B + 1) ^ 2 := by
      rw [sq]; exact mul_le_mul hu1 hu2 h2 hB1
    have hm1 : |c₁| * (clampedVec B N v m * clampedVec B N v q) ≤ |c₁| * (B + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hp12 (abs_nonneg _)
    have hm2 : |c₂| * clampedVec B N v r ≤ |c₂| * (B + 1) :=
      mul_le_mul_of_nonneg_left hu3 (abs_nonneg _)
    linarith
  · have hsplit :
        (c₁ * clampedVec B N v m * clampedVec B N v q - c₂ * clampedVec B N v r) -
          (c₁ * clampedVec B N w m * clampedVec B N w q - c₂ * clampedVec B N w r) =
        c₁ * ((clampedVec B N v m - clampedVec B N w m) * clampedVec B N v q +
          clampedVec B N w m * (clampedVec B N v q - clampedVec B N w q)) -
        c₂ * (clampedVec B N v r - clampedVec B N w r) := by ring
    rw [hsplit]
    have ht1 : |c₁ * ((clampedVec B N v m - clampedVec B N w m) * clampedVec B N v q +
          clampedVec B N w m * (clampedVec B N v q - clampedVec B N w q))| ≤
        2 * |c₁| * (B + 1) * ‖v - w‖ := by
      rw [abs_mul]
      have hinner : |(clampedVec B N v m - clampedVec B N w m) * clampedVec B N v q +
            clampedVec B N w m * (clampedVec B N v q - clampedVec B N w q)| ≤
          2 * (B + 1) * ‖v - w‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h2, abs_of_nonneg (clampedVec_nonneg hB N w m)]
        have hp1 := mul_le_mul (abs_clampedVec_sub_le B N v w m) hu2 h2 (norm_nonneg _)
        have hp2 := mul_le_mul (clampedVec_le hB N w m) (abs_clampedVec_sub_le B N v w q)
          (abs_nonneg _) hB1
        linarith
      have hm := mul_le_mul_of_nonneg_left hinner (abs_nonneg c₁)
      linarith
    have ht2 : |c₂ * (clampedVec B N v r - clampedVec B N w r)| ≤ |c₂| * ‖v - w‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_clampedVec_sub_le B N v w r) (abs_nonneg _)
    exact (abs_sub _ _).trans (by linarith)

private lemma clampedRHS_bounded_and_lipschitz (a aDot b bDot : ℕ × ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (N : ℕ) :
    ∃ (L K : ℝ≥0), (∀ v : omegaLe N → ℝ, ‖clampedRHS a aDot b bDot B N v‖ ≤ L) ∧
      LipschitzWith K (clampedRHS a aDot b bDot B N) := by
  have hB1 : 0 ≤ B + 1 := by linarith
  let M_R : ℕ × ℕ → ℝ := fun q ↦ |a q| * (B + 1) ^ 2 + |b (q.1 + 1, q.2)| * (B + 1)
  let M_S : ℕ × ℕ → ℝ := fun q ↦ |aDot q| * (B + 1) ^ 2 + |bDot (q.1, q.2 + 1)| * (B + 1)
  let K_R : ℕ × ℕ → ℝ := fun q ↦ 2 * |a q| * (B + 1) + |b (q.1 + 1, q.2)|
  let K_S : ℕ × ℕ → ℝ := fun q ↦ 2 * |aDot q| * (B + 1) + |bDot (q.1, q.2 + 1)|
  let SM : ℝ := ∑ q ∈ omegaLe (N - 1), (M_R q + M_S q)
  let SK : ℝ := ∑ q ∈ omegaLe (N - 1), (K_R q + K_S q)
  have hMR_nn : ∀ q, 0 ≤ M_R q := fun q ↦ by dsimp only [M_R]; positivity
  have hMS_nn : ∀ q, 0 ≤ M_S q := fun q ↦ by dsimp only [M_S]; positivity
  have hKR_nn : ∀ q, 0 ≤ K_R q := fun q ↦ by dsimp only [K_R]; positivity
  have hKS_nn : ∀ q, 0 ≤ K_S q := fun q ↦ by dsimp only [K_S]; positivity
  have hSM_nn : 0 ≤ SM := Finset.sum_nonneg fun q _ ↦ add_nonneg (hMR_nn q) (hMS_nn q)
  have hSK_nn : 0 ≤ SK := Finset.sum_nonneg fun q _ ↦ add_nonneg (hKR_nn q) (hKS_nn q)
  have htrR : ∀ v w q,
      |truncFluxR a b N (clampedVec B N v) q| ≤ SM ∧
      |truncFluxR a b N (clampedVec B N v) q - truncFluxR a b N (clampedVec B N w) q| ≤
        SK * ‖v - w‖ := fun v w q ↦ by
    rw [truncFluxR_def, truncFluxR_def]; split_ifs with hq
    · obtain ⟨hb1, hl1⟩ := clamped_bilinear_lip hB N (a q) (b (q.1 + 1, q.2)) (1, 0) q
        (q.1 + 1, q.2) v w
      exact ⟨hb1.trans ((le_add_of_nonneg_right (hMS_nn q)).trans
          (Finset.single_le_sum (fun r _ ↦ add_nonneg (hMR_nn r) (hMS_nn r)) hq)),
        hl1.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (hKS_nn q)).trans
          (Finset.single_le_sum (fun r _ ↦ add_nonneg (hKR_nn r) (hKS_nn r)) hq)) (norm_nonneg _))⟩
    · exact ⟨by simpa using hSM_nn, by
        simp only [sub_self, abs_zero]; exact mul_nonneg hSK_nn (norm_nonneg _)⟩
  have htrS : ∀ v w q,
      |truncFluxS aDot bDot N (clampedVec B N v) q| ≤ SM ∧
      |truncFluxS aDot bDot N (clampedVec B N v) q - truncFluxS aDot bDot N (clampedVec B N w) q| ≤
        SK * ‖v - w‖ := fun v w q ↦ by
    rw [truncFluxS_def, truncFluxS_def]; split_ifs with hq
    · obtain ⟨hb1, hl1⟩ := clamped_bilinear_lip hB N (aDot q) (bDot (q.1, q.2 + 1)) (0, 1) q
        (q.1, q.2 + 1) v w
      exact ⟨hb1.trans ((le_add_of_nonneg_left (hMR_nn q)).trans
          (Finset.single_le_sum (fun r _ ↦ add_nonneg (hMR_nn r) (hMS_nn r)) hq)),
        hl1.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (hKR_nn q)).trans
          (Finset.single_le_sum (fun r _ ↦ add_nonneg (hKR_nn r) (hKS_nn r)) hq)) (norm_nonneg _))⟩
    · exact ⟨by simpa using hSM_nn, by
        simp only [sub_self, abs_zero]; exact mul_nonneg hSK_nn (norm_nonneg _)⟩
  have hdel_aux : ∀ (F : (omegaLe N → ℝ) → ℕ × ℕ → ℝ),
      (∀ v w q, |F v q| ≤ SM ∧ |F v q - F w q| ≤ SK * ‖v - w‖) →
      ∀ v w p,
        (|delr (F v) p| ≤ 2 * SM ∧ |delr (F v) p - delr (F w) p| ≤ 2 * SK * ‖v - w‖) ∧
        (|dels (F v) p| ≤ 2 * SM ∧ |dels (F v) p - dels (F w) p| ≤ 2 * SK * ‖v - w‖) := by
    intro F hF v w p
    have hext : ∀ q, |extOmega (F v) q| ≤ SM ∧
        |extOmega (F v) q - extOmega (F w) q| ≤ SK * ‖v - w‖ := fun q ↦ by
      rw [extOmega_def, extOmega_def]; split_ifs
      · exact hF v w q
      · exact ⟨by simpa using hSM_nn, by
          simp only [sub_self, abs_zero]; exact mul_nonneg hSK_nn (norm_nonneg _)⟩
    have hstep : ∀ (x₁ x₂ y₁ y₂ : ℝ), |x₁| ≤ SM → |y₁| ≤ SM →
        |x₁ - x₂| ≤ SK * ‖v - w‖ → |y₁ - y₂| ≤ SK * ‖v - w‖ →
        |x₁ - y₁| ≤ 2 * SM ∧ |(x₁ - y₁) - (x₂ - y₂)| ≤ 2 * SK * ‖v - w‖ :=
      fun x₁ x₂ y₁ y₂ h1 h2 d1 d2 ↦ by
        refine ⟨(abs_sub _ _).trans (by linarith), ?_⟩
        rw [show (x₁ - y₁) - (x₂ - y₂) = (x₁ - x₂) - (y₁ - y₂) by ring]
        exact (abs_sub _ _).trans (by linarith)
    refine ⟨?_, ?_⟩
    · rw [delr_def, delr_def]
      by_cases h0 : p.1 = 0
      · simp only [h0, ↓reduceIte]; exact hstep _ _ _ _ (hext p).1 (by simpa using hSM_nn)
          (hext p).2 (by
            simp only [sub_self, abs_zero]; exact mul_nonneg hSK_nn (norm_nonneg _))
      · simp only [h0, ↓reduceIte]
        exact hstep _ _ _ _ (hext p).1 (hext _).1 (hext p).2 (hext _).2
    · rw [dels_def, dels_def]
      by_cases h0 : p.2 = 0
      · simp only [h0, ↓reduceIte]; exact hstep _ _ _ _ (hext p).1 (by simpa using hSM_nn)
          (hext p).2 (by
            simp only [sub_self, abs_zero]; exact mul_nonneg hSK_nn (norm_nonneg _))
      · simp only [h0, ↓reduceIte]
        exact hstep _ _ _ _ (hext p).1 (hext _).1 (hext p).2 (hext _).2
  let L0 : ℝ≥0 := ⟨4 * SM, by linarith⟩
  let K0 : ℝ≥0 := ⟨4 * SK, by linarith⟩
  refine ⟨L0, K0, fun v ↦ ?_, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  · change ‖clampedRHS a aDot b bDot B N v‖ ≤ 4 * SM
    rw [pi_norm_le_iff_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * SM)]
    intro p; rw [Real.norm_eq_abs, clampedRHS, truncRHS_def]
    split_ifs with h10 h01
    · rw [abs_neg]
      have hs : |∑ q ∈ omegaLe (N - 1), fluxR a b (clampedVec B N v) q| ≤ SM :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦
          ((clamped_bilinear_lip hB N (a q) (b (q.1 + 1, q.2)) (1, 0) q (q.1 + 1, q.2) v v).1 :
            |fluxR a b (clampedVec B N v) q| ≤ M_R q).trans (le_add_of_nonneg_right (hMS_nn q)))
      have htri : |truncFluxR a b N (clampedVec B N v) (1, 0) +
            truncFluxS aDot bDot N (clampedVec B N v) (1, 0) +
            ∑ q ∈ omegaLe (N - 1), fluxR a b (clampedVec B N v) q| ≤
          |truncFluxR a b N (clampedVec B N v) (1, 0)| +
            |truncFluxS aDot bDot N (clampedVec B N v) (1, 0)| +
            |∑ q ∈ omegaLe (N - 1), fluxR a b (clampedVec B N v) q| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith [(htrR v v (1, 0)).1, (htrS v v (1, 0)).1]
    · rw [abs_neg]
      have hs : |∑ q ∈ omegaLe (N - 1), fluxS aDot bDot (clampedVec B N v) q| ≤ SM :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ by
          have hb := (clamped_bilinear_lip hB N (aDot q) (bDot (q.1, q.2 + 1)) (0, 1) q
            (q.1, q.2 + 1) v v).1
          exact (hb : |fluxS aDot bDot (clampedVec B N v) q| ≤ M_S q).trans
            (le_add_of_nonneg_left (hMR_nn q)))
      have htri : |truncFluxR a b N (clampedVec B N v) (0, 1) +
            truncFluxS aDot bDot N (clampedVec B N v) (0, 1) +
            ∑ q ∈ omegaLe (N - 1), fluxS aDot bDot (clampedVec B N v) q| ≤
          |truncFluxR a b N (clampedVec B N v) (0, 1)| +
            |truncFluxS aDot bDot N (clampedVec B N v) (0, 1)| +
            |∑ q ∈ omegaLe (N - 1), fluxS aDot bDot (clampedVec B N v) q| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith [(htrR v v (0, 1)).1, (htrS v v (0, 1)).1]
    · rw [abs_neg]
      have h1 := (hdel_aux (fun u ↦ truncFluxR a b N (clampedVec B N u)) htrR v v p.1).1.1
      have h2 := (hdel_aux (fun u ↦ truncFluxS aDot bDot N (clampedVec B N u)) htrS v v p.1).2.1
      exact (abs_add_le _ _).trans (by linarith)
    · exact absurd p.2 (by assumption)
  · rw [dist_eq_norm, dist_eq_norm]
    change ‖clampedRHS a aDot b bDot B N v - clampedRHS a aDot b bDot B N w‖ ≤ 4 * SK * ‖v - w‖
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * SK) (norm_nonneg _))]
    intro p
    rw [Pi.sub_apply, Real.norm_eq_abs, clampedRHS, clampedRHS, truncRHS_def, truncRHS_def]
    split_ifs with h10 h01
    · rw [neg_sub_neg]
      have hs : |∑ q ∈ omegaLe (N - 1), fluxR a b (clampedVec B N w) q -
            ∑ q ∈ omegaLe (N - 1), fluxR a b (clampedVec B N v) q| ≤ SK * ‖v - w‖ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ by
          rw [abs_sub_comm]
          have hl := (clamped_bilinear_lip hB N (a q) (b (q.1 + 1, q.2)) (1, 0) q
            (q.1 + 1, q.2) v w).2
          exact (hl : |fluxR a b (clampedVec B N v) q - fluxR a b (clampedVec B N w) q| ≤
            K_R q * ‖v - w‖).trans (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right (hKS_nn q)) (norm_nonneg _)))
      have h1 := (htrR v w (1, 0)).2; rw [abs_sub_comm] at h1
      have h2 := (htrS v w (1, 0)).2; rw [abs_sub_comm] at h2
      have hrew : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : ℝ,
          (x₁ + y₁ + z₁) - (x₂ + y₂ + z₂) = (x₁ - x₂) + (y₁ - y₂) + (z₁ - z₂) := by intros; ring
      rw [hrew]
      have htri := (abs_add_le
          ((truncFluxR a b N (clampedVec B N w) (1, 0) -
            truncFluxR a b N (clampedVec B N v) (1, 0)) +
          (truncFluxS aDot bDot N (clampedVec B N w) (1, 0) -
            truncFluxS aDot bDot N (clampedVec B N v) (1, 0)))
          (∑ q ∈ omegaLe (N - 1), fluxR a b (clampedVec B N w) q -
            ∑ q ∈ omegaLe (N - 1), fluxR a b (clampedVec B N v) q)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      linarith [mul_nonneg hSK_nn (norm_nonneg (v - w))]
    · rw [neg_sub_neg]
      have hs : |∑ q ∈ omegaLe (N - 1), fluxS aDot bDot (clampedVec B N w) q -
            ∑ q ∈ omegaLe (N - 1), fluxS aDot bDot (clampedVec B N v) q| ≤ SK * ‖v - w‖ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ by
          rw [abs_sub_comm]
          have hl : |fluxS aDot bDot (clampedVec B N v) q -
              fluxS aDot bDot (clampedVec B N w) q| ≤ K_S q * ‖v - w‖ :=
            (clamped_bilinear_lip hB N (aDot q) (bDot (q.1, q.2 + 1)) (0, 1) q
              (q.1, q.2 + 1) v w).2
          exact hl.trans (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (hKR_nn q)) (norm_nonneg _)))
      have h1 := (htrR v w (0, 1)).2; rw [abs_sub_comm] at h1
      have h2 := (htrS v w (0, 1)).2; rw [abs_sub_comm] at h2
      have hrew : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : ℝ,
          (x₁ + y₁ + z₁) - (x₂ + y₂ + z₂) = (x₁ - x₂) + (y₁ - y₂) + (z₁ - z₂) := by intros; ring
      rw [hrew]
      have htri := (abs_add_le
          ((truncFluxR a b N (clampedVec B N w) (0, 1) -
            truncFluxR a b N (clampedVec B N v) (0, 1)) +
          (truncFluxS aDot bDot N (clampedVec B N w) (0, 1) -
            truncFluxS aDot bDot N (clampedVec B N v) (0, 1)))
          (∑ q ∈ omegaLe (N - 1), fluxS aDot bDot (clampedVec B N w) q -
            ∑ q ∈ omegaLe (N - 1), fluxS aDot bDot (clampedVec B N v) q)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      linarith [mul_nonneg hSK_nn (norm_nonneg (v - w))]
    · rw [neg_sub_neg]
      have h1 := (hdel_aux (fun u ↦ truncFluxR a b N (clampedVec B N u)) htrR v w p.1).1.2
      have h2 := (hdel_aux (fun u ↦ truncFluxS aDot bDot N (clampedVec B N u)) htrS v w p.1).2.2
      rw [abs_sub_comm] at h1 h2
      have hrew : ∀ x₁ x₂ y₁ y₂ : ℝ, (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by
        intros; ring
      rw [hrew]; exact (abs_add_le _ _).trans (by linarith)
    · exact absurd p.2 (by assumption)

private lemma exists_global_clamped_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L K : ℝ≥0} (hb : ∀ x, ‖f x‖ ≤ L)
    (hl : LipschitzWith K f) (x₀ : E) :
    ∃ y : ℝ → E, y 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt y (f (y t)) t := by
  have hex : ∀ M : ℕ, ∃ y : ℝ → E, y 0 = x₀ ∧
      ∀ t ∈ Set.Icc (-(M + 1 : ℝ)) (M + 1 : ℝ),
        HasDerivWithinAt y (f (y t)) (Set.Icc (-(M + 1 : ℝ)) (M + 1 : ℝ)) t := fun M ↦ by
    have hM1 : (0 : ℝ) ≤ (M + 1 : ℝ) := by positivity
    have hM0 : (0 : ℝ) ∈ Set.Icc (-(M + 1 : ℝ)) (M + 1 : ℝ) := ⟨by linarith, hM1⟩
    let aR : ℝ≥0 := L * ⟨(M + 1 : ℝ), hM1⟩
    have hpl : IsPicardLindelof (fun _ ↦ f) (tmin := -(M + 1 : ℝ)) (tmax := (M + 1 : ℝ))
        ⟨0, hM0⟩ x₀ aR 0 L K :=
      IsPicardLindelof.of_time_independent (fun x _ ↦ hb x) hl.lipschitzOnWith <| by
        simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_zero, aR]
        exact le_of_eq rfl
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose y hy0 hyD using hex
  have huniq_pos : ∀ M₁ M₂ : ℕ, M₁ ≤ M₂ → ∀ t ∈ Set.Icc (0 : ℝ) (M₁ + 1 : ℝ),
      y M₁ t = y M₂ t := fun M₁ M₂ hle t ht ↦ by
    have hsub₁ : Set.Icc (0 : ℝ) (M₁ + 1 : ℝ) ⊆ Set.Icc (-(M₁ + 1 : ℝ)) (M₁ + 1 : ℝ) :=
      Set.Icc_subset_Icc_left (by linarith [show (0 : ℝ) ≤ (M₁ + 1 : ℝ) by positivity])
    have hsub₂ : Set.Icc (0 : ℝ) (M₁ + 1 : ℝ) ⊆ Set.Icc (-(M₂ + 1 : ℝ)) (M₂ + 1 : ℝ) :=
      Set.Icc_subset_Icc (by linarith [show (0 : ℝ) ≤ (M₂ + 1 : ℝ) by positivity])
        (by exact_mod_cast Nat.add_le_add_right hle 1)
    have hIci_sub : ∀ (A : ℝ), ∀ s ∈ Set.Ico (0 : ℝ) (M₁ + 1 : ℝ), (M₁ + 1 : ℝ) ≤ A →
        Set.Icc (-A) A ∈ nhdsWithin s (Set.Ici s) := fun A s hs hA ↦
      Filter.mem_of_superset (Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2⟩) fun u hu ↦
        ⟨by linarith [hu.1, hs.1], hu.2.trans hA⟩
    exact ODE_solution_unique (v := fun _ ↦ f) (K := K) (fun _ ↦ hl)
      (fun s hs ↦ (hyD M₁ s (hsub₁ hs)).continuousWithinAt.mono hsub₁)
      (fun s hs ↦ (hyD M₁ s (hsub₁ ⟨hs.1, hs.2.le⟩)).mono_of_mem_nhdsWithin
        (hIci_sub _ s hs le_rfl))
      (fun s hs ↦ (hyD M₂ s (hsub₂ hs)).continuousWithinAt.mono hsub₂)
      (fun s hs ↦ (hyD M₂ s (hsub₂ ⟨hs.1, hs.2.le⟩)).mono_of_mem_nhdsWithin
        (hIci_sub _ s hs (by exact_mod_cast Nat.add_le_add_right hle 1)))
      (by rw [hy0 M₁, hy0 M₂]) ht
  have huniq_neg : ∀ M₁ M₂ : ℕ, M₁ ≤ M₂ → ∀ t ∈ Set.Icc (-(M₁ + 1 : ℝ)) 0,
      y M₁ t = y M₂ t := fun M₁ M₂ hle t ht ↦ by
    have hneg_mem : -t ∈ Set.Icc (0 : ℝ) (M₁ + 1 : ℝ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp : ∀ M : ℕ, M₁ ≤ M →
        ContinuousOn (fun s ↦ y M (-s)) (Set.Icc (0 : ℝ) (M₁ + 1 : ℝ)) ∧
        ∀ s ∈ Set.Ico (0 : ℝ) (M₁ + 1 : ℝ),
          HasDerivWithinAt (fun u ↦ y M (-u)) (-f (y M (-s))) (Set.Ici s) s := fun M hM ↦ by
      have hM_le : (M₁ + 1 : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hM 1
      have hsub : Set.MapsTo (fun u : ℝ ↦ -u) (Set.Icc (0 : ℝ) (M₁ + 1 : ℝ))
          (Set.Icc (-(M + 1 : ℝ)) (M + 1 : ℝ)) := fun u hu ↦
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hyM_cont : ContinuousOn (y M) (Set.Icc (-(M + 1 : ℝ)) (M + 1 : ℝ)) :=
        fun s hs ↦ (hyD M s hs).continuousWithinAt
      refine ⟨hyM_cont.comp continuous_neg.continuousOn hsub, fun s hs ↦ ?_⟩
      have hmem_nhds : Set.Icc (-(M + 1 : ℝ)) (M + 1 : ℝ) ∈ nhdsWithin (-s) (Set.Iic (-s)) :=
        Filter.mem_of_superset
          (Icc_mem_nhdsLE_of_mem (a := -(M + 1 : ℝ)) (b := -s) ⟨by linarith [hs.2], le_rfl⟩)
          fun u hu ↦ ⟨hu.1, by linarith [hu.2, hs.1]⟩
      have hd := (hyD M (-s) (hsub ⟨hs.1, hs.2.le⟩)).mono_of_mem_nhdsWithin hmem_nhds
      have hneg_d : HasDerivWithinAt (fun u : ℝ ↦ -u) (-1) (Set.Ici s) s :=
        (hasDerivAt_neg s).hasDerivWithinAt
      have hmaps : Set.MapsTo (fun u : ℝ ↦ -u) (Set.Ici s) (Set.Iic (-s)) :=
        fun u hu ↦ neg_le_neg hu
      simpa [Function.comp_def] using hd.scomp s hneg_d hmaps
    have hl_neg : LipschitzWith K (fun x : E ↦ -f x) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_neg_neg]; exact hl.dist_le_mul a b
    have heq := ODE_solution_unique (v := fun _ x ↦ -f x) (K := K) (fun _ ↦ hl_neg)
      (hcomp M₁ le_rfl).1 (hcomp M₁ le_rfl).2 (hcomp M₂ hle).1 (hcomp M₂ hle).2
      (by simp [hy0 M₁, hy0 M₂]) hneg_mem
    simpa using heq
  have huniq : ∀ M₁ M₂ : ℕ, M₁ ≤ M₂ → ∀ t ∈ Set.Icc (-(M₁ + 1 : ℝ)) (M₁ + 1 : ℝ),
      y M₁ t = y M₂ t := fun M₁ M₂ hle t ht ↦ by
    rcases le_total 0 t with h0 | h0
    · exact huniq_pos M₁ M₂ hle t ⟨h0, ht.2⟩
    · exact huniq_neg M₁ M₂ hle t ⟨ht.1, h0⟩
  let z : ℝ → E := fun t ↦ y ⌈|t|⌉₊ t
  have hz_eq : ∀ M : ℕ, ∀ t ∈ Set.Icc (-(M + 1 : ℝ)) (M + 1 : ℝ), z t = y M t := fun M t ht ↦ by
    dsimp only [z]
    rcases le_total ⌈|t|⌉₊ M with hle | hle
    · exact huniq ⌈|t|⌉₊ M hle t (abs_le.mp <| (Nat.le_ceil |t|).trans (by linarith))
    · exact (huniq M ⌈|t|⌉₊ hle t ht).symm
  refine ⟨z, by rw [hz_eq 0 0 ⟨by norm_num, by norm_num⟩, hy0 0], fun t ↦ ?_⟩
  let M : ℕ := ⌈|t|⌉₊ + 1
  have ht_oo : t ∈ Set.Ioo (-(M + 1 : ℝ)) (M + 1 : ℝ) := by
    have hlt : |t| < (M + 1 : ℝ) := by
      have : |t| ≤ (⌈|t|⌉₊ : ℝ) := Nat.le_ceil |t|
      dsimp only [M]; push_cast; linarith
    exact abs_lt.mp hlt
  have hnhds : Set.Icc (-(M + 1 : ℝ)) (M + 1 : ℝ) ∈ nhds t := Icc_mem_nhds ht_oo.1 ht_oo.2
  have hdM : HasDerivAt (y M) (f (y M t)) t :=
    (hyD M t ⟨ht_oo.1.le, ht_oo.2.le⟩).hasDerivAt hnhds
  have hfeq : z =ᶠ[nhds t] y M := Filter.mem_of_superset hnhds fun s hs ↦ hz_eq M s hs
  rw [hz_eq M t ⟨ht_oo.1.le, ht_oo.2.le⟩]
  exact hdM.congr_of_eventuallyEq hfeq

/-! ### Truncated Solution Structure, Non-Negativity, Positivity, and Mass Conservation -/

/-- A global $C^1$ non-negative solution to the $N$-truncated two-component Becker--Döring system
on `omegaLe N`, extended by zero outside `omegaLe N`. -/
structure TruncatedSolution (a aDot b bDot : ℕ × ℕ → ℝ) (N : ℕ) (c0N : ℕ × ℕ → ℝ) where
  /-- Time-dependent truncated cluster densities $c^N(t, p)$. -/
  c : ℝ → ℕ × ℕ → ℝ
  /-- Initial condition on `omegaLe N`. -/
  init : ∀ p ∈ omegaLe N, c 0 p = c0N p
  /-- Vanishing outside `omegaLe N`. -/
  support : ∀ t : ℝ, ∀ p : ℕ × ℕ, p ∉ omegaLe N → c t p = 0
  /-- Non-negativity on $[0, \infty)$. -/
  nonneg : ∀ t : ℝ, 0 ≤ t → ∀ p : ℕ × ℕ, 0 ≤ c t p
  /-- Classical differentiability satisfying the truncated ODE on $[0, \infty)$. -/
  hasDerivAt : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ omegaLe N,
    HasDerivAt (fun τ ↦ c τ p) (truncRHS a aDot b bDot N (c t) p) t

private noncomputable def truncLossCoeff (a aDot b bDot : ℕ × ℕ → ℝ) (B : ℝ) (N : ℕ)
    (p : ℕ × ℕ) : ℝ :=
  if p = (1, 0) then
    (a (1, 0) + aDot (1, 0) + ∑ q ∈ omegaLe (N - 1), a q) * (B + 1)
  else if p = (0, 1) then
    (a (0, 1) + aDot (0, 1) + ∑ q ∈ omegaLe (N - 1), aDot q) * (B + 1)
  else
    (a p + aDot p) * (B + 1) +
      (if p.1 = 0 then 0 else b p) + (if p.2 = 0 then 0 else bDot p)

private lemma truncRHS_lower_coeff {a aDot b bDot : ℕ × ℕ → ℝ} {N : ℕ}
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    {B : ℝ} (hB : 0 ≤ B) (v : omegaLe N → ℝ) (p : omegaLe N) :
    0 ≤ truncLossCoeff a aDot b bDot B N p.1 ∧
      (-truncLossCoeff a aDot b bDot B N p.1) * clampVal B (v p) ≤
        clampedRHS a aDot b bDot B N v p := by
  have hc_nn := clampedVec_nonneg hB N v
  have hc_le := clampedVec_le hB N v
  have hB1 : 0 ≤ B + 1 := by linarith
  have hp_om : p.1 ∈ Omega := mem_Omega_of_mem_omegaLe p.2
  obtain ⟨ha_p, haDot_p, hb_p, hbDot_p⟩ := hRates p.1 hp_om
  have hmul3 : ∀ {r x y z : ℝ}, 0 ≤ r → 0 ≤ x → 0 ≤ y → y ≤ B + 1 → 0 ≤ z →
      r * x * y - z ≤ r * (B + 1) * x := fun {r x y z} hr hx hy hyB hz ↦ by
    have : r * x * y ≤ r * x * (B + 1) := mul_le_mul_of_nonneg_left hyB (mul_nonneg hr hx)
    linarith
  have hmul3' : ∀ {r x y z : ℝ}, 0 ≤ r → 0 ≤ x → x ≤ B + 1 → 0 ≤ y → 0 ≤ z →
      r * x * y - z ≤ r * (B + 1) * y := fun {r x y z} hr hx hxB hy hz ↦ by
    have : r * x * y ≤ r * (B + 1) * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxB hr) hy
    linarith
  dsimp only [clampedRHS, truncLossCoeff]; rw [truncRHS_def]
  have hval_p : clampedVec B N v p.1 = clampVal B (v p) := by simp [clampedVec, p.2]
  by_cases h10 : p.1 = (1, 0)
  · simp only [h10, ↓reduceIte]
    have hval10 : clampedVec B N v (1, 0) = clampVal B (v p) := by rw [← h10, hval_p]
    refine ⟨mul_nonneg (add_nonneg (add_nonneg (hRates (1, 0) one_zero_mem_Omega).1
        (hRates (1, 0) one_zero_mem_Omega).2.1)
        (Finset.sum_nonneg fun q hq ↦ (hRates q (mem_Omega_of_mem_omegaLe hq)).1)) hB1, ?_⟩
    have hR10 : truncFluxR a b N (clampedVec B N v) (1, 0) ≤
        a (1, 0) * (B + 1) * clampedVec B N v (1, 0) := by
      rw [truncFluxR_def]; split_ifs
      · rw [fluxR_apply]
        exact hmul3 (hRates (1, 0) one_zero_mem_Omega).1 (hc_nn _) (hc_nn _) (hc_le _)
          (mul_nonneg (hRates (1, 0) one_zero_mem_Omega).2.2.1 (hc_nn _))
      · exact mul_nonneg (mul_nonneg (hRates (1, 0) one_zero_mem_Omega).1 hB1) (hc_nn _)
    have hS10 : truncFluxS aDot bDot N (clampedVec B N v) (1, 0) ≤
        aDot (1, 0) * (B + 1) * clampedVec B N v (1, 0) := by
      rw [truncFluxS_def]; split_ifs
      · rw [fluxS_apply]
        exact hmul3' (hRates (1, 0) one_zero_mem_Omega).2.1 (hc_nn _) (hc_le _) (hc_nn _)
          (mul_nonneg (hRates (1, 0) one_zero_mem_Omega).2.2.2 (hc_nn _))
      · exact mul_nonneg (mul_nonneg (hRates (1, 0) one_zero_mem_Omega).2.1 hB1) (hc_nn _)
    have hsumR : ∑ q ∈ omegaLe (N - 1), fluxR a b (clampedVec B N v) q ≤
        (∑ q ∈ omegaLe (N - 1), a q) * (B + 1) * clampedVec B N v (1, 0) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [fluxR_apply]; obtain ⟨haq, _, hbq, _⟩ := hRates q (mem_Omega_of_mem_omegaLe hq)
      exact hmul3 haq (hc_nn _) (hc_nn _) (hc_le _) (mul_nonneg hbq (hc_nn _))
    rw [← hval10]; linarith
  · by_cases h01 : p.1 = (0, 1)
    · have h01_ne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
      simp only [h01, h01_ne, ↓reduceIte]
      have hval01 : clampedVec B N v (0, 1) = clampVal B (v p) := by rw [← h01, hval_p]
      refine ⟨mul_nonneg (add_nonneg (add_nonneg (hRates (0, 1) zero_one_mem_Omega).1
          (hRates (0, 1) zero_one_mem_Omega).2.1)
          (Finset.sum_nonneg fun q hq ↦ (hRates q (mem_Omega_of_mem_omegaLe hq)).2.1)) hB1, ?_⟩
      have hR01 : truncFluxR a b N (clampedVec B N v) (0, 1) ≤
          a (0, 1) * (B + 1) * clampedVec B N v (0, 1) := by
        rw [truncFluxR_def]; split_ifs
        · rw [fluxR_apply]
          exact hmul3' (hRates (0, 1) zero_one_mem_Omega).1 (hc_nn _) (hc_le _) (hc_nn _)
            (mul_nonneg (hRates (0, 1) zero_one_mem_Omega).2.2.1 (hc_nn _))
        · exact mul_nonneg (mul_nonneg (hRates (0, 1) zero_one_mem_Omega).1 hB1) (hc_nn _)
      have hS01 : truncFluxS aDot bDot N (clampedVec B N v) (0, 1) ≤
          aDot (0, 1) * (B + 1) * clampedVec B N v (0, 1) := by
        rw [truncFluxS_def]; split_ifs
        · rw [fluxS_apply]
          exact hmul3 (hRates (0, 1) zero_one_mem_Omega).2.1 (hc_nn _) (hc_nn _) (hc_le _)
            (mul_nonneg (hRates (0, 1) zero_one_mem_Omega).2.2.2 (hc_nn _))
        · exact mul_nonneg (mul_nonneg (hRates (0, 1) zero_one_mem_Omega).2.1 hB1) (hc_nn _)
      have hsumS : ∑ q ∈ omegaLe (N - 1), fluxS aDot bDot (clampedVec B N v) q ≤
          (∑ q ∈ omegaLe (N - 1), aDot q) * (B + 1) * clampedVec B N v (0, 1) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [fluxS_apply]; obtain ⟨_, haDotq, _, hbDotq⟩ := hRates q (mem_Omega_of_mem_omegaLe hq)
        exact hmul3 haDotq (hc_nn _) (hc_nn _) (hc_le _) (mul_nonneg hbDotq (hc_nn _))
      rw [← hval01]; linarith
    · simp only [h10, h01, p.2, ↓reduceIte]
      have hp2 : 2 ≤ p.1.1 + p.1.2 := by
        have hge := (mem_omegaLe_iff.mp p.2).1
        by_contra hlt
        rcases (show (p.1.1 = 1 ∧ p.1.2 = 0) ∨ (p.1.1 = 0 ∧ p.1.2 = 1) by omega) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h10 (Prod.ext h1 h2)
        · exact h01 (Prod.ext h1 h2)
      have hb_nn' : 0 ≤ if p.1.1 = 0 then 0 else b p.1 := by
        split_ifs with h0
        · exact le_rfl
        · have hprev : (p.1.1 - 1, p.1.2) ∈ Omega := by rw [mem_Omega_iff]; omega
          simpa [show p.1.1 - 1 + 1 = p.1.1 by omega] using (hRates _ hprev).2.2.1
      have hbDot_nn' : 0 ≤ if p.1.2 = 0 then 0 else bDot p.1 := by
        split_ifs with h0
        · exact le_rfl
        · have hprev : (p.1.1, p.1.2 - 1) ∈ Omega := by rw [mem_Omega_iff]; omega
          simpa [show p.1.2 - 1 + 1 = p.1.2 by omega] using (hRates _ hprev).2.2.2
      refine ⟨add_nonneg (add_nonneg (mul_nonneg (add_nonneg ha_p haDot_p) hB1) hb_nn') hbDot_nn',
        ?_⟩
      have hdelr_le : delr (truncFluxR a b N (clampedVec B N v)) p.1 ≤
          (a p.1 * (B + 1) + if p.1.1 = 0 then 0 else b p.1) * clampedVec B N v p.1 := by
        rw [delr_def, extOmega_of_mem hp_om]
        have h1 : truncFluxR a b N (clampedVec B N v) p.1 ≤
            a p.1 * (B + 1) * clampedVec B N v p.1 := by
          rw [truncFluxR_def]; split_ifs
          · rw [fluxR_apply]
            exact hmul3' ha_p (hc_nn _) (hc_le _) (hc_nn _) (mul_nonneg hb_p (hc_nn _))
          · exact mul_nonneg (mul_nonneg ha_p hB1) (hc_nn _)
        have h2 : -((if p.1.1 = 0 then 0 else b p.1) * clampedVec B N v p.1) ≤
            (if p.1.1 = 0 then 0 else
              extOmega (truncFluxR a b N (clampedVec B N v)) (p.1.1 - 1, p.1.2)) := by
          split_ifs with h0
          · simp
          · have hprev : (p.1.1 - 1, p.1.2) ∈ Omega := by rw [mem_Omega_iff]; omega
            rw [extOmega_of_mem hprev, truncFluxR_def]
            split_ifs
            · rw [fluxR_apply, show (p.1.1 - 1 + 1, p.1.2) = p.1 by ext <;> simp; omega]
              have hprod : 0 ≤ a (p.1.1 - 1, p.1.2) * clampedVec B N v (1, 0) *
                  clampedVec B N v (p.1.1 - 1, p.1.2) :=
                mul_nonneg (mul_nonneg (hRates _ hprev).1 (hc_nn _)) (hc_nn _)
              linarith
            · exact neg_nonpos.mpr (mul_nonneg (by simpa [h0] using hb_nn') (hc_nn _))
        linarith
      have hdels_le : dels (truncFluxS aDot bDot N (clampedVec B N v)) p.1 ≤
          (aDot p.1 * (B + 1) + if p.1.2 = 0 then 0 else bDot p.1) * clampedVec B N v p.1 := by
        rw [dels_def, extOmega_of_mem hp_om]
        have h1 : truncFluxS aDot bDot N (clampedVec B N v) p.1 ≤
            aDot p.1 * (B + 1) * clampedVec B N v p.1 := by
          rw [truncFluxS_def]; split_ifs
          · rw [fluxS_apply]
            exact hmul3' haDot_p (hc_nn _) (hc_le _) (hc_nn _) (mul_nonneg hbDot_p (hc_nn _))
          · exact mul_nonneg (mul_nonneg haDot_p hB1) (hc_nn _)
        have h2 : -((if p.1.2 = 0 then 0 else bDot p.1) * clampedVec B N v p.1) ≤
            (if p.1.2 = 0 then 0 else
              extOmega (truncFluxS aDot bDot N (clampedVec B N v)) (p.1.1, p.1.2 - 1)) := by
          split_ifs with h0
          · simp
          · have hprev : (p.1.1, p.1.2 - 1) ∈ Omega := by rw [mem_Omega_iff]; omega
            rw [extOmega_of_mem hprev, truncFluxS_def]
            split_ifs
            · rw [fluxS_apply, show (p.1.1, p.1.2 - 1 + 1) = p.1 by ext <;> simp; omega]
              have hprod : 0 ≤ aDot (p.1.1, p.1.2 - 1) * clampedVec B N v (0, 1) *
                  clampedVec B N v (p.1.1, p.1.2 - 1) :=
                mul_nonneg (mul_nonneg (hRates _ hprev).2.1 (hc_nn _)) (hc_nn _)
              linarith
            · exact neg_nonpos.mpr (mul_nonneg (by simpa [h0] using hbDot_nn') (hc_nn _))
        linarith
      rw [← hval_p]; linarith

private lemma deriv_negPart_sq_nonpos {y : ℝ → ℝ} {y' : ℝ → ℝ}
    (hd : ∀ t : ℝ, HasDerivAt y (y' t) t) (hneg : ∀ t : ℝ, y t ≤ 0 → 0 ≤ y' t)
    (hy0 : 0 ≤ y 0) : ∀ t : ℝ, 0 ≤ t → 0 ≤ y t := by
  let g : ℝ → ℝ := fun t ↦ (max (-y t) 0) ^ 2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-(2 * max (-y t) 0 * y' t)) t := fun t ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ (max (-x) 0) ^ 2) (-(2 * max (-y t) 0)) (y t) := by
      rcases lt_trichotomy (y t) 0 with hlt | heq | hgt
      · have hev : (fun x : ℝ ↦ (max (-x) 0) ^ 2) =ᶠ[nhds (y t)] fun x ↦ (-x) ^ 2 :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x (hx : x < 0) ↦ by
            dsimp only; rw [max_eq_left (by linarith : 0 ≤ -x)]
        have hd1 : HasDerivAt (fun x : ℝ ↦ (-x) ^ 2) (-(2 * (-y t))) (y t) := by
          convert ((hasDerivAt_neg (y t)).pow 2) using 1; ring
        rw [max_eq_left (by linarith : 0 ≤ -y t)]
        exact hd1.congr_of_eventuallyEq hev
      · rw [heq, neg_zero, max_self, mul_zero, neg_zero]
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
        simp only [zero_add, neg_zero, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs, abs_sq]
        have hm : 0 ≤ max (-h) 0 := le_max_right _ _
        have hle : max (-h) 0 ≤ |h| := max_le (neg_le_abs h) (abs_nonneg h)
        nlinarith [sq_nonneg (max (-h) 0)]
      · have hev : (fun x : ℝ ↦ (max (-x) 0) ^ 2) =ᶠ[nhds (y t)] fun _ ↦ 0 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x (hx : 0 < x) ↦ by
            dsimp only; rw [max_eq_right (by linarith : -x ≤ 0)]; ring
        rw [max_eq_right (by linarith : -y t ≤ 0), mul_zero, neg_zero]
        exact (hasDerivAt_const (y t) (0 : ℝ)).congr_of_eventuallyEq hev
    simpa [g, Function.comp_def, neg_mul] using hsq.comp t (hd t)
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
        rw [(hg_deriv t).deriv]
        rcases le_or_gt (y t) 0 with hle | hgt
        · exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
            (hneg t hle))
        · rw [max_eq_right (by linarith : -y t ≤ 0)]; norm_num
  intro t ht
  have hgt : g t ≤ g 0 := hg_anti (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hg0 : g 0 = 0 := by simp [g, max_eq_right (by linarith : -y 0 ≤ 0)]
  rw [hg0] at hgt
  have hmax0 : max (-y t) 0 = 0 := by nlinarith [sq_nonneg (max (-y t) 0), le_max_right (-y t) 0]
  linarith [le_max_left (-y t) 0]

private lemma exp_mul_lower_bound {y y' : ℝ → ℝ} {Λ : ℝ}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (y' t) t)
    (hge : ∀ t : ℝ, 0 ≤ t → (-Λ) * y t ≤ y' t) :
    ∀ t : ℝ, 0 ≤ t → y 0 * Real.exp (-Λ * t) ≤ y t := by
  intro t ht
  let h : ℝ → ℝ := fun τ ↦ Real.exp (Λ * τ) * y τ
  have hh_d : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt h (Real.exp (Λ * τ) * (y' τ + Λ * y τ)) τ := fun τ hτ ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (Λ * x)) (Real.exp (Λ * τ) * Λ) τ := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (Λ * τ)).comp τ (by simpa using (hasDerivAt_id τ).const_mul Λ)
    convert hexp.mul (hd τ hτ) using 1; ring
  have hmono : MonotoneOn h (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun τ hτ ↦ (hh_d τ hτ.1).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hh_d τ (interior_subset hτ).1).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ by
        have hτ0 : 0 ≤ τ := (interior_subset hτ).1
        rw [(hh_d τ hτ0).deriv]
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hge τ hτ0])
  have hle : h 0 ≤ h t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [h, mul_zero, Real.exp_zero, one_mul] at hle
  have hexp_inv : Real.exp (-Λ * t) * Real.exp (Λ * t) = 1 := by rw [← Real.exp_add]; simp
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-Λ * t)).le
  calc
    y 0 * Real.exp (-Λ * t) = Real.exp (-Λ * t) * y 0 := mul_comm _ _
    _ ≤ Real.exp (-Λ * t) * (Real.exp (Λ * t) * y t) := hmul
    _ = y t := by rw [← mul_assoc, hexp_inv, one_mul]

/-- **Global existence of truncated solutions**: for any $N \ge 2$, non-negative reaction rates, and
non-negative initial data $c^{0,N}$ on `omegaLe N`, the $N$-truncated Becker--Döring system admits
a global $C^1$ non-negative solution on $[0, \infty)$. -/
theorem exists_truncatedSolution {a aDot b bDot : ℕ × ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    {c0N : ℕ × ℕ → ℝ} (hc0 : ∀ p ∈ omegaLe N, 0 ≤ c0N p) :
    Nonempty (TruncatedSolution a aDot b bDot N c0N) := by
  let B : ℝ := ∑ p ∈ omegaLe N, ((p.1 + p.2 : ℕ) : ℝ) * c0N p
  have hB : 0 ≤ B := Finset.sum_nonneg fun p hp ↦ mul_nonneg (Nat.cast_nonneg _) (hc0 p hp)
  obtain ⟨L, K, hLb, hKl⟩ := clampedRHS_bounded_and_lipschitz a aDot b bDot hB N
  let x₀ : omegaLe N → ℝ := fun p ↦ c0N p.1
  obtain ⟨y, hy0, hyD⟩ := exists_global_clamped_ode hLb hKl x₀
  have hy_coord_d : ∀ (t : ℝ) (p : omegaLe N),
      HasDerivAt (fun τ ↦ y τ p) (clampedRHS a aDot b bDot B N (y t) p) t := fun t p ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : omegaLe N ↦ ℝ) p).hasFDerivAt.comp_hasDerivAt
      t (hyD t))
  have hy_nn : ∀ t : ℝ, 0 ≤ t → ∀ p : omegaLe N, 0 ≤ y t p := fun t ht p ↦ by
    refine deriv_negPart_sq_nonpos (fun τ ↦ hy_coord_d τ p) (fun τ hle ↦ ?_)
      (by rw [hy0]; exact hc0 p.1 p.2) t ht
    have hlow := (truncRHS_lower_coeff hRates hB (y τ) p).2
    have hcl0 : clampVal B (y τ p) = 0 := by
      rw [clampVal, max_eq_right hle, min_eq_left (by linarith)]
    rw [hcl0, mul_zero] at hlow; exact hlow
  let M_tot : ℝ → ℝ := fun t ↦ ∑ p ∈ omegaLe N, ((p.1 + p.2 : ℕ) : ℝ) * extVec N (y t) p
  have hM_eq_sum : ∀ t : ℝ, M_tot t =
      ∑ p : omegaLe N, ((p.1.1 + p.1.2 : ℕ) : ℝ) * y t p := fun t ↦ by
    dsimp only [M_tot, extVec]
    rw [← Finset.sum_coe_sort (omegaLe N) (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) *
      if h : p ∈ omegaLe N then y t ⟨p, h⟩ else 0)]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [p.2]
  have hM_deriv : ∀ t : ℝ, HasDerivAt M_tot 0 t := fun t ↦ by
    have hd : HasDerivAt (fun τ ↦ ∑ p : omegaLe N, ((p.1.1 + p.1.2 : ℕ) : ℝ) * y τ p)
        (∑ p : omegaLe N, ((p.1.1 + p.1.2 : ℕ) : ℝ) * clampedRHS a aDot b bDot B N (y t) p) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ (hy_coord_d t p).const_mul _
    rw [show (fun τ ↦ ∑ p : omegaLe N, ((p.1.1 + p.1.2 : ℕ) : ℝ) * y τ p) = M_tot from
      funext fun τ ↦ (hM_eq_sum τ).symm] at hd
    have hsum0 : ∑ p : omegaLe N,
        ((p.1.1 + p.1.2 : ℕ) : ℝ) * clampedRHS a aDot b bDot B N (y t) p = 0 := by
      have heq : (∑ p : omegaLe N,
            ((p.1.1 + p.1.2 : ℕ) : ℝ) * clampedRHS a aDot b bDot B N (y t) p) =
          ∑ p ∈ omegaLe N, ((p.1 + p.2 : ℕ) : ℝ) *
            truncRHS a aDot b bDot N (clampedVec B N (y t)) p :=
        Finset.sum_coe_sort (omegaLe N)
          (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) * truncRHS a aDot b bDot N (clampedVec B N (y t)) p)
      rw [heq, sum_omegaLe_mul_truncRHS a aDot b bDot hN (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ))]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [delr_succ_fst _ (mem_Omega_of_mem_omegaLe hq),
        dels_succ_snd _ (mem_Omega_of_mem_omegaLe hq)]
      push_cast; ring
    rwa [hsum0] at hd
  have hM_const : ∀ t : ℝ, M_tot t = B := fun t ↦ by
    have h0 := is_const_of_deriv_eq_zero (fun τ ↦ (hM_deriv τ).differentiableAt)
      (fun τ ↦ (hM_deriv τ).deriv) t 0
    rw [h0]; dsimp only [M_tot, extVec, B]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [hp, hy0, x₀]
  have hy_le : ∀ t : ℝ, 0 ≤ t → ∀ p : omegaLe N, y t p ≤ B := fun t ht p ↦ by
    have hsingle : ((p.1.1 + p.1.2 : ℕ) : ℝ) * y t p ≤ M_tot t := by
      rw [hM_eq_sum]
      exact Finset.single_le_sum (f := fun q : omegaLe N ↦ ((q.1.1 + q.1.2 : ℕ) : ℝ) * y t q)
        (fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hy_nn t ht q)) (Finset.mem_univ p)
    have hge1 : (1 : ℝ) ≤ ((p.1.1 + p.1.2 : ℕ) : ℝ) := by
      exact_mod_cast (mem_omegaLe_iff.mp p.2).1
    have h1 := mul_le_mul_of_nonneg_right hge1 (hy_nn t ht p)
    linarith [hM_const t]
  have hcl_eq : ∀ t : ℝ, 0 ≤ t → clampedVec B N (y t) = extVec N (y t) := fun t ht ↦
    funext fun p ↦ by
      dsimp only [clampedVec, extVec]
      split_ifs with hp
      · exact clampVal_eq_self (hy_nn t ht ⟨p, hp⟩) (by linarith [hy_le t ht ⟨p, hp⟩])
      · rfl
  refine ⟨⟨fun t ↦ extVec N (y t),
    fun p hp ↦ by simp [extVec, hp, hy0, x₀],
    fun t p hp ↦ by simp [extVec, hp],
    fun t ht p ↦ by dsimp only [extVec]; split_ifs with hp; exacts [hy_nn t ht ⟨p, hp⟩, le_rfl],
    fun t ht p hp ↦ ?_⟩⟩
  have hfun : (fun τ ↦ extVec N (y τ) p) = fun τ ↦ y τ ⟨p, hp⟩ :=
    funext fun τ ↦ by simp [extVec, hp]
  rw [hfun]
  simpa only [clampedRHS, hcl_eq t ht] using hy_coord_d t ⟨p, hp⟩

/-- Exact weak-form derivative identity for any `TruncatedSolution`:
$\frac{\mathrm{d}}{\mathrm{d}t}\sum_{p \in \Omega_{\le N}} g_p c_p^N(t) =
\sum_{q \in \Omega_{\le N-1}} \bigl((\Delta_r g_{q+(1,0)} - g_{1,0}) J_q(c^N(t)) +
(\Delta_s g_{q+(0,1)} - g_{0,1}) \dot{J}_q(c^N(t))\bigr)$. -/
theorem TruncatedSolution.weak_form_deriv {a aDot b bDot c0N : ℕ × ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (sol : TruncatedSolution a aDot b bDot N c0N) (g : ℕ × ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ ∑ p ∈ omegaLe N, g p * sol.c τ p)
      (∑ q ∈ omegaLe (N - 1),
        ((delr g (q.1 + 1, q.2) - g (1, 0)) * fluxR a b (sol.c t) q +
          (dels g (q.1, q.2 + 1) - g (0, 1)) * fluxS aDot bDot (sol.c t) q)) t := by
  have hd : HasDerivAt (fun τ ↦ ∑ p ∈ omegaLe N, g p * sol.c τ p)
      (∑ p ∈ omegaLe N, g p * truncRHS a aDot b bDot N (sol.c t) p) t :=
    HasDerivAt.fun_sum fun p hp ↦ (sol.hasDerivAt t ht p hp).const_mul (g p)
  rwa [sum_omegaLe_mul_truncRHS a aDot b bDot hN g (sol.c t)] at hd

private lemma eq_of_deriv_zero_on_Icc {F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt F 0 τ) : F t = F 0 := by
  have hmono : MonotoneOn F (Set.Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun τ hτ ↦ (hF τ hτ.1).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hF τ (interior_subset hτ).1).differentiableAt.differentiableWithinAt)
    fun τ hτ ↦ by rw [(hF τ (interior_subset hτ).1).deriv]
  have hanti : AntitoneOn F (Set.Icc 0 t) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun τ hτ ↦ (hF τ hτ.1).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hF τ (interior_subset hτ).1).differentiableAt.differentiableWithinAt)
    fun τ hτ ↦ by rw [(hF τ (interior_subset hτ).1).deriv]
  exact le_antisymm (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

/-- Exact conservation of truncated Type I mass $\sum_{p \in \Omega_{\le N}} r c_p^N(t)$ for
$t \ge 0$. -/
theorem TruncatedSolution.typeIMass_eq {a aDot b bDot c0N : ℕ × ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (sol : TruncatedSolution a aDot b bDot N c0N) {t : ℝ} (ht : 0 ≤ t) :
    typeIMassTrunc N (sol.c t) = typeIMassTrunc N c0N := by
  have heq := eq_of_deriv_zero_on_Icc (F := fun τ ↦ typeIMassTrunc N (sol.c τ)) ht fun τ hτ ↦ by
    have hd := sol.weak_form_deriv hN (fun p ↦ (p.1 : ℝ)) hτ
    have h0 : ∑ q ∈ omegaLe (N - 1),
        ((delr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (q.1 + 1, q.2) - (((1, 0) : ℕ × ℕ).1 : ℝ)) *
            fluxR a b (sol.c τ) q +
          (dels (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (q.1, q.2 + 1) - (((0, 1) : ℕ × ℕ).1 : ℝ)) *
            fluxS aDot bDot (sol.c τ) q) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        rw [delr_succ_fst _ (mem_Omega_of_mem_omegaLe hq),
          dels_succ_snd _ (mem_Omega_of_mem_omegaLe hq)]; push_cast; ring
    rw [h0] at hd; exact hd
  rw [heq]; exact Finset.sum_congr rfl fun p hp ↦ by rw [sol.init p hp]

/-- Exact conservation of truncated Type II mass $\sum_{p \in \Omega_{\le N}} s c_p^N(t)$ for
$t \ge 0$. -/
theorem TruncatedSolution.typeIIMass_eq {a aDot b bDot c0N : ℕ × ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (sol : TruncatedSolution a aDot b bDot N c0N) {t : ℝ} (ht : 0 ≤ t) :
    typeIIMassTrunc N (sol.c t) = typeIIMassTrunc N c0N := by
  have heq := eq_of_deriv_zero_on_Icc (F := fun τ ↦ typeIIMassTrunc N (sol.c τ)) ht fun τ hτ ↦ by
    have hd := sol.weak_form_deriv hN (fun p ↦ (p.2 : ℝ)) hτ
    have h0 : ∑ q ∈ omegaLe (N - 1),
        ((delr (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) (q.1 + 1, q.2) - (((1, 0) : ℕ × ℕ).2 : ℝ)) *
            fluxR a b (sol.c τ) q +
          (dels (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) (q.1, q.2 + 1) - (((0, 1) : ℕ × ℕ).2 : ℝ)) *
            fluxS aDot bDot (sol.c τ) q) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        rw [delr_succ_fst _ (mem_Omega_of_mem_omegaLe hq),
          dels_succ_snd _ (mem_Omega_of_mem_omegaLe hq)]; push_cast; ring
    rw [h0] at hd; exact hd
  rw [heq]; exact Finset.sum_congr rfl fun p hp ↦ by rw [sol.init p hp]

/-- Total weighted mass conservation for any `TruncatedSolution` on $[0, \infty)$. -/
theorem TruncatedSolution.bdNorm_eq {a aDot b bDot c0N : ℕ × ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (sol : TruncatedSolution a aDot b bDot N c0N) {t : ℝ} (ht : 0 ≤ t) :
    bdNorm (sol.c t) = typeIMassTrunc N c0N + typeIIMassTrunc N c0N := by
  have hsupp : Function.support (fun p : Omega ↦ ((p.1.1 + p.1.2 : ℕ) : ℝ) * |sol.c t p.1|) ⊆
      (omegaSubFinset N : Set Omega) := fun p hp ↦ by
    by_contra hnot
    have hnotLe : p.1 ∉ omegaLe N := fun hle ↦
      hnot (by simp only [Finset.mem_coe, mem_omegaSubFinset_iff]; exact (mem_omegaLe_iff.mp hle).2)
    simp [Function.mem_support, sol.support t p.1 hnotLe] at hp
  rw [bdNorm_def, tsum_eq_sum (s := omegaSubFinset N) (fun p hp ↦ by
    by_contra hne; exact hp (hsupp hne)),
    sum_omegaSubFinset N (fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) * |sol.c t p|)]
  have heq : ∑ p ∈ omegaLe N, ((p.1 + p.2 : ℕ) : ℝ) * |sol.c t p| =
      typeIMassTrunc N (sol.c t) + typeIIMassTrunc N (sol.c t) := by
    rw [typeIMassTrunc_def, typeIIMassTrunc_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [abs_of_nonneg (sol.nonneg t ht p)]; push_cast; ring
  rw [heq, sol.typeIMass_eq hN ht, sol.typeIIMass_eq hN ht]

/-- Every truncated solution satisfies the uniform coordinate bound
$c_p^N(t) \le \rho^N(c^{0,N}) + \sigma^N(c^{0,N})$ on $[0, \infty)$. -/
theorem TruncatedSolution.coord_le_mass {a aDot b bDot c0N : ℕ × ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (sol : TruncatedSolution a aDot b bDot N c0N) {t : ℝ} (ht : 0 ≤ t) (p : ℕ × ℕ) :
    sol.c t p ≤ typeIMassTrunc N c0N + typeIIMassTrunc N c0N := by
  by_cases hp : p ∈ omegaLe N
  · have hsum : ∑ q ∈ omegaLe N, ((q.1 + q.2 : ℕ) : ℝ) * sol.c t q =
        typeIMassTrunc N c0N + typeIIMassTrunc N c0N := by
      rw [← sol.typeIMass_eq hN ht, ← sol.typeIIMass_eq hN ht,
        typeIMassTrunc_def, typeIIMassTrunc_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    have hsingle : ((p.1 + p.2 : ℕ) : ℝ) * sol.c t p ≤
        ∑ q ∈ omegaLe N, ((q.1 + q.2 : ℕ) : ℝ) * sol.c t q :=
      Finset.single_le_sum (f := fun q ↦ ((q.1 + q.2 : ℕ) : ℝ) * sol.c t q)
        (fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (sol.nonneg t ht q)) hp
    have hge1 : (1 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast (mem_omegaLe_iff.mp hp).1
    nlinarith [sol.nonneg t ht p]
  · rw [sol.support t p hp, ← sol.bdNorm_eq hN ht]; exact bdNorm_nonneg _

/-- **Strict positivity preservation**: if a truncated solution starts from strictly positive
initial data on `omegaLe N` under non-negative rates, then $c_p^N(t) > 0$ for all $t \ge 0$ and
all $p \in \Omega_{\le N}$. -/
theorem TruncatedSolution.strictPos {a aDot b bDot c0N : ℕ × ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    (sol : TruncatedSolution a aDot b bDot N c0N)
    (hc0_pos : ∀ p ∈ omegaLe N, 0 < c0N p) {t : ℝ} (ht : 0 ≤ t) {p : ℕ × ℕ} (hp : p ∈ omegaLe N) :
    0 < sol.c t p := by
  let B : ℝ := typeIMassTrunc N c0N + typeIIMassTrunc N c0N
  have hB : 0 ≤ B := by
    change 0 ≤ typeIMassTrunc N c0N + typeIIMassTrunc N c0N
    rw [← sol.bdNorm_eq hN le_rfl]; exact bdNorm_nonneg _
  have hcl_eq : ∀ τ : ℝ, 0 ≤ τ → clampedVec B N (fun q ↦ sol.c τ q.1) = sol.c τ := fun τ hτ ↦
    funext fun q ↦ by
      dsimp only [clampedVec]
      split_ifs with hq
      · exact clampVal_eq_self (sol.nonneg τ hτ q) (by linarith [sol.coord_le_mass hN hτ q])
      · exact (sol.support τ q hq).symm
  have hlow : ∀ τ : ℝ, 0 ≤ τ →
      (-truncLossCoeff a aDot b bDot B N p) * sol.c τ p ≤
        truncRHS a aDot b bDot N (sol.c τ) p := fun τ hτ ↦ by
    have hstep := (truncRHS_lower_coeff hRates hB (fun q ↦ sol.c τ q.1) ⟨p, hp⟩).2
    have hcl_p : clampVal B (sol.c τ p) = sol.c τ p :=
      clampVal_eq_self (sol.nonneg τ hτ p) (by linarith [sol.coord_le_mass hN hτ p])
    simpa only [clampedRHS, hcl_eq τ hτ, hcl_p] using hstep
  have hexp := exp_mul_lower_bound (fun τ hτ ↦ sol.hasDerivAt τ hτ p hp) hlow t ht
  rw [sol.init p hp] at hexp
  exact lt_of_lt_of_le (mul_pos (hc0_pos p hp) (Real.exp_pos _)) hexp

/-! ### Integrated Fragmentation and De la Vallée Poussin Superlinear Moment Bounds -/

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) : ContinuousOn (fun τ ↦ ∑ i ∈ s, f i τ) A := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have hcongr : (fun τ ↦ ∑ i ∈ insert a t, f i τ) = fun τ ↦ f a τ + ∑ i ∈ t, f i τ :=
      funext fun τ ↦ Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Integrated cluster-count fragmentation bound**: for any $N$-truncated solution under
$a_{r,s} + \dot{a}_{r,s} \le C(r + s)$, the total fragmentation over $[0, t]$ is bounded by
$B + t C B^2$, where $B = \rho^N(c^{0,N}) + \sigma^N(c^{0,N})$. -/
theorem TruncatedSolution.fragmentation_integral_le {a aDot b bDot c0N : ℕ × ℕ → ℝ} {N : ℕ}
    (hN : 2 ≤ N)
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    {C : ℝ} (hC : ∀ p ∈ Omega, a p + aDot p ≤ C * ((p.1 + p.2 : ℕ) : ℝ))
    (sol : TruncatedSolution a aDot b bDot N c0N) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, ∑ q ∈ omegaLe (N - 1),
        (b (q.1 + 1, q.2) * sol.c τ (q.1 + 1, q.2) +
          bDot (q.1, q.2 + 1) * sol.c τ (q.1, q.2 + 1)) ≤
      (typeIMassTrunc N c0N + typeIIMassTrunc N c0N) +
        t * C * (typeIMassTrunc N c0N + typeIIMassTrunc N c0N) ^ 2 := by
  let B : ℝ := typeIMassTrunc N c0N + typeIIMassTrunc N c0N
  have hB_nn : 0 ≤ B := by
    change 0 ≤ typeIMassTrunc N c0N + typeIIMassTrunc N c0N
    rw [← sol.bdNorm_eq hN le_rfl]; exact bdNorm_nonneg _
  let F : ℝ → ℝ := fun τ ↦ ∑ p ∈ omegaLe N, sol.c τ p
  have hF_d : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt F
      (-(∑ q ∈ omegaLe (N - 1), (fluxR a b (sol.c τ) q + fluxS aDot bDot (sol.c τ) q))) τ := by
    intro τ hτ
    have hd := sol.weak_form_deriv hN (fun _ ↦ 1) hτ
    have hsimp : (fun τ ↦ ∑ p ∈ omegaLe N, (1 : ℝ) * sol.c τ p) = F :=
      funext fun τ ↦ Finset.sum_congr rfl fun _ _ ↦ one_mul _
    rw [hsimp] at hd
    convert hd using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [delr_succ_fst _ (mem_Omega_of_mem_omegaLe hq),
      dels_succ_snd _ (mem_Omega_of_mem_omegaLe hq)]; ring
  have hcont_c : ∀ p ∈ omegaLe N, ContinuousOn (fun τ ↦ sol.c τ p) (Set.Icc 0 t) := fun p hp ↦
    fun τ hτ ↦ (sol.hasDerivAt τ hτ.1 p hp).continuousAt.continuousWithinAt
  have hcont_flux : ContinuousOn
      (fun τ ↦ -(∑ q ∈ omegaLe (N - 1), (fluxR a b (sol.c τ) q + fluxS aDot bDot (sol.c τ) q)))
      (Set.Icc 0 t) := by
    refine ContinuousOn.neg (continuousOn_sum_finset (omegaLe (N - 1)) fun q hq ↦ ?_)
    have hqN : q ∈ omegaLe N := by rw [mem_omegaLe_iff] at hq ⊢; omega
    have hqR : (q.1 + 1, q.2) ∈ omegaLe N := by rw [mem_omegaLe_iff] at hq ⊢; omega
    have hqS : (q.1, q.2 + 1) ∈ omegaLe N := by rw [mem_omegaLe_iff] at hq ⊢; omega
    have h10 : (1, 0) ∈ omegaLe N := by rw [mem_omegaLe_iff]; omega
    have h01 : (0, 1) ∈ omegaLe N := by rw [mem_omegaLe_iff]; omega
    exact (((continuousOn_const.mul (hcont_c _ h10)).mul (hcont_c _ hqN)).sub
        (continuousOn_const.mul (hcont_c _ hqR))).add
      (((continuousOn_const.mul (hcont_c _ h01)).mul (hcont_c _ hqN)).sub
        (continuousOn_const.mul (hcont_c _ hqS)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun τ hτ ↦ (hF_d τ hτ.1).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ hF_d τ hτ.1.le) (hcont_flux.intervalIntegrable_of_Icc ht)
  have hF_le_B : F t ≤ B := by
    have h1 : F t ≤ ∑ p ∈ omegaLe N, ((p.1 + p.2 : ℕ) : ℝ) * sol.c t p :=
      Finset.sum_le_sum fun p hp ↦ by
        have hge1 : (1 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast (mem_omegaLe_iff.mp hp).1
        nlinarith [sol.nonneg t ht p]
    have hsum : ∑ p ∈ omegaLe N, ((p.1 + p.2 : ℕ) : ℝ) * sol.c t p = B := by
      dsimp only [B]
      rw [← sol.typeIMass_eq hN ht, ← sol.typeIIMass_eq hN ht,
        typeIMassTrunc_def, typeIIMassTrunc_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    linarith
  have hF0_nn : 0 ≤ F 0 := Finset.sum_nonneg fun p _ ↦ sol.nonneg 0 le_rfl p
  have hC_nn : 0 ≤ C := by
    have h10 := hC (1, 0) one_zero_mem_Omega
    have h0 := hRates (1, 0) one_zero_mem_Omega
    norm_num at h10; linarith
  have hcoag_bd : ∀ τ ∈ Set.Icc 0 t,
      ∑ q ∈ omegaLe (N - 1),
          (a q * sol.c τ (1, 0) * sol.c τ q + aDot q * sol.c τ (0, 1) * sol.c τ q) ≤
        C * B ^ 2 := fun τ hτ ↦ by
    have h10_le : sol.c τ (1, 0) ≤ B := sol.coord_le_mass hN hτ.1 (1, 0)
    have h01_le : sol.c τ (0, 1) ≤ B := sol.coord_le_mass hN hτ.1 (0, 1)
    have hsum_w : ∑ q ∈ omegaLe (N - 1), ((q.1 + q.2 : ℕ) : ℝ) * sol.c τ q ≤ B := by
      have hsub : omegaLe (N - 1) ⊆ omegaLe N := fun q hq ↦ by rw [mem_omegaLe_iff] at hq ⊢; omega
      have hle : ∑ q ∈ omegaLe (N - 1), ((q.1 + q.2 : ℕ) : ℝ) * sol.c τ q ≤
          ∑ q ∈ omegaLe N, ((q.1 + q.2 : ℕ) : ℝ) * sol.c τ q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (sol.nonneg τ hτ.1 q)
      have hB_eq : ∑ q ∈ omegaLe N, ((q.1 + q.2 : ℕ) : ℝ) * sol.c τ q = B := by
        dsimp only [B]
        rw [← sol.typeIMass_eq hN hτ.1, ← sol.typeIIMass_eq hN hτ.1,
          typeIMassTrunc_def, typeIIMassTrunc_def, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
      exact hle.trans_eq hB_eq
    calc
      ∑ q ∈ omegaLe (N - 1),
          (a q * sol.c τ (1, 0) * sol.c τ q + aDot q * sol.c τ (0, 1) * sol.c τ q)
          ≤ ∑ q ∈ omegaLe (N - 1), B * (C * ((q.1 + q.2 : ℕ) : ℝ) * sol.c τ q) :=
            Finset.sum_le_sum fun q hq ↦ by
              obtain ⟨haq, haDotq, _, _⟩ := hRates q (mem_Omega_of_mem_omegaLe hq)
              have hCq := hC q (mem_Omega_of_mem_omegaLe hq)
              have hcq := sol.nonneg τ hτ.1 q
              have hm1 : a q * sol.c τ (1, 0) ≤ a q * B := mul_le_mul_of_nonneg_left h10_le haq
              have hm2 : aDot q * sol.c τ (0, 1) ≤ aDot q * B :=
                mul_le_mul_of_nonneg_left h01_le haDotq
              have hm3 : (a q + aDot q) * B ≤ C * ((q.1 + q.2 : ℕ) : ℝ) * B :=
                mul_le_mul_of_nonneg_right hCq hB_nn
              have h4 : (a q * sol.c τ (1, 0) + aDot q * sol.c τ (0, 1)) * sol.c τ q ≤
                  (C * ((q.1 + q.2 : ℕ) : ℝ) * B) * sol.c τ q :=
                mul_le_mul_of_nonneg_right (by linarith) hcq
              linarith
      _ = B * C * ∑ q ∈ omegaLe (N - 1), ((q.1 + q.2 : ℕ) : ℝ) * sol.c τ q := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ B * C * B := mul_le_mul_of_nonneg_left hsum_w (mul_nonneg hB_nn hC_nn)
      _ = C * B ^ 2 := by ring
  have hfrag_cont : ContinuousOn (fun τ ↦ ∑ q ∈ omegaLe (N - 1),
        (b (q.1 + 1, q.2) * sol.c τ (q.1 + 1, q.2) +
          bDot (q.1, q.2 + 1) * sol.c τ (q.1, q.2 + 1))) (Set.Icc 0 t) :=
    continuousOn_sum_finset (omegaLe (N - 1)) fun q hq ↦
      (continuousOn_const.mul (hcont_c _ (by rw [mem_omegaLe_iff] at hq ⊢; omega))).add
        (continuousOn_const.mul (hcont_c _ (by rw [mem_omegaLe_iff] at hq ⊢; omega)))
  have hstep : ∀ τ ∈ Set.Icc 0 t,
      ∑ q ∈ omegaLe (N - 1),
          (b (q.1 + 1, q.2) * sol.c τ (q.1 + 1, q.2) +
            bDot (q.1, q.2 + 1) * sol.c τ (q.1, q.2 + 1)) ≤
        -(∑ q ∈ omegaLe (N - 1), (fluxR a b (sol.c τ) q + fluxS aDot bDot (sol.c τ) q)) +
          C * B ^ 2 := fun τ hτ ↦ by
    have hsplit : -(∑ q ∈ omegaLe (N - 1), (fluxR a b (sol.c τ) q + fluxS aDot bDot (sol.c τ) q)) =
        (∑ q ∈ omegaLe (N - 1),
            (b (q.1 + 1, q.2) * sol.c τ (q.1 + 1, q.2) +
              bDot (q.1, q.2 + 1) * sol.c τ (q.1, q.2 + 1))) -
        (∑ q ∈ omegaLe (N - 1),
            (a q * sol.c τ (1, 0) * sol.c τ q + aDot q * sol.c τ (0, 1) * sol.c τ q)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [fluxR_apply, fluxS_apply]; ring
    linarith [hcoag_bd τ hτ]
  have hint_le := intervalIntegral.integral_mono_on ht (hfrag_cont.intervalIntegrable_of_Icc ht)
    ((hcont_flux.intervalIntegrable_of_Icc ht).add
      (intervalIntegrable_const (μ := MeasureTheory.volume))) hstep
  rw [intervalIntegral.integral_add (hcont_flux.intervalIntegrable_of_Icc ht)
      (intervalIntegrable_const (μ := MeasureTheory.volume)),
    hftc, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  dsimp only [B] at hF_le_B hint_le ⊢
  linarith

/-- **De la Vallée Poussin superlinear moment bound**: if $g : \mathbb{N} \to \mathbb{R}$ satisfies
$g(1) = 1$, $1 \le g(n + 1) - g(n)$ for $n \ge 1$, and $n (g(n + 1) - g(n)) \le K_g g(n)$ for
$n \ge 1$, then any $N$-truncated solution under $a_{r,s} + \dot{a}_{r,s} \le C(r + s)$ satisfies
$\sum_{p \in \Omega_{\le N}} g(r + s) c_p^N(t) \le \exp(K_g C B t)
\sum_{p \in \Omega_{\le N}} g(r + s) c_p^{0,N}$. -/
theorem TruncatedSolution.superlinear_moment_le {a aDot b bDot c0N : ℕ × ℕ → ℝ} {N : ℕ}
    (hN : 2 ≤ N)
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    {C : ℝ} (hC : ∀ p ∈ Omega, a p + aDot p ≤ C * ((p.1 + p.2 : ℕ) : ℝ))
    (sol : TruncatedSolution a aDot b bDot N c0N)
    {g : ℕ → ℝ} {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hg1 : g 1 = 1) (hg_inc : ∀ n : ℕ, 1 ≤ n → 1 ≤ g (n + 1) - g n)
    (hg_growth : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (g (n + 1) - g n) ≤ Kg * g n)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ p ∈ omegaLe N, g (p.1 + p.2) * sol.c t p ≤
      Real.exp (Kg * C * (typeIMassTrunc N c0N + typeIIMassTrunc N c0N) * t) *
        ∑ p ∈ omegaLe N, g (p.1 + p.2) * c0N p := by
  let B : ℝ := typeIMassTrunc N c0N + typeIIMassTrunc N c0N
  have hB_nn : 0 ≤ B := by
    change 0 ≤ typeIMassTrunc N c0N + typeIIMassTrunc N c0N
    rw [← sol.bdNorm_eq hN le_rfl]; exact bdNorm_nonneg _
  have hC_nn : 0 ≤ C := by
    have h10 := hC (1, 0) one_zero_mem_Omega
    have h0 := hRates (1, 0) one_zero_mem_Omega
    norm_num at h10; linarith
  have hg_pos : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => linarith [hg1]
    | succ k hk ih => linarith [hg_inc k hk]
  let M : ℝ → ℝ := fun τ ↦ ∑ p ∈ omegaLe N, g (p.1 + p.2) * sol.c τ p
  let K : ℝ := Kg * C * B
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg hKg hC_nn) hB_nn
  have hM_deriv : ∀ τ : ℝ, 0 ≤ τ →
      ∃ dM : ℝ, HasDerivAt M dM τ ∧ dM ≤ K * M τ := fun τ hτ ↦ by
    refine ⟨_, sol.weak_form_deriv hN (fun p ↦ g (p.1 + p.2)) hτ, ?_⟩
    have h10_le : sol.c τ (1, 0) ≤ B := sol.coord_le_mass hN hτ (1, 0)
    have h01_le : sol.c τ (0, 1) ≤ B := sol.coord_le_mass hN hτ (0, 1)
    have hterm : ∀ q ∈ omegaLe (N - 1),
        (delr (fun p : ℕ × ℕ ↦ g (p.1 + p.2)) (q.1 + 1, q.2) - g (1 + 0)) * fluxR a b (sol.c τ) q +
          (dels (fun p : ℕ × ℕ ↦ g (p.1 + p.2)) (q.1, q.2 + 1) - g (0 + 1)) *
            fluxS aDot bDot (sol.c τ) q ≤
          K * (g (q.1 + q.2) * sol.c τ q) := fun q hq ↦ by
      have hq_om := mem_Omega_of_mem_omegaLe hq
      have hq1 : 1 ≤ q.1 + q.2 := mem_Omega_iff.mp hq_om
      obtain ⟨haq, haDotq, hbq, hbDotq⟩ := hRates q hq_om
      have hCq := hC q hq_om
      have hcq := sol.nonneg τ hτ q
      have hdiff_r : delr (fun p : ℕ × ℕ ↦ g (p.1 + p.2)) (q.1 + 1, q.2) - g (1 + 0) =
          g (q.1 + q.2 + 1) - g (q.1 + q.2) - 1 := by
        rw [delr_succ_fst _ hq_om, show q.1 + 1 + q.2 = q.1 + q.2 + 1 by omega, add_zero, hg1]
      have hdiff_s : dels (fun p : ℕ × ℕ ↦ g (p.1 + p.2)) (q.1, q.2 + 1) - g (0 + 1) =
          g (q.1 + q.2 + 1) - g (q.1 + q.2) - 1 := by
        rw [dels_succ_snd _ hq_om, zero_add, hg1]; rfl
      rw [hdiff_r, hdiff_s, fluxR_apply, fluxS_apply]
      have hdw_nn : 0 ≤ g (q.1 + q.2 + 1) - g (q.1 + q.2) - 1 := by linarith [hg_inc _ hq1]
      have hdw_le : g (q.1 + q.2 + 1) - g (q.1 + q.2) - 1 ≤ g (q.1 + q.2 + 1) - g (q.1 + q.2) := by
        linarith
      have hflR : a q * sol.c τ (1, 0) * sol.c τ q - b (q.1 + 1, q.2) * sol.c τ (q.1 + 1, q.2) ≤
          a q * B * sol.c τ q := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10_le haq) hcq
        have hb := mul_nonneg hbq (sol.nonneg τ hτ (q.1 + 1, q.2))
        linarith
      have hflS : aDot q * sol.c τ (0, 1) * sol.c τ q -
            bDot (q.1, q.2 + 1) * sol.c τ (q.1, q.2 + 1) ≤
          aDot q * B * sol.c τ q := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h01_le haDotq) hcq
        have hb := mul_nonneg hbDotq (sol.nonneg τ hτ (q.1, q.2 + 1))
        linarith
      have hsum_fl : (a q * sol.c τ (1, 0) * sol.c τ q -
              b (q.1 + 1, q.2) * sol.c τ (q.1 + 1, q.2)) +
            (aDot q * sol.c τ (0, 1) * sol.c τ q -
              bDot (q.1, q.2 + 1) * sol.c τ (q.1, q.2 + 1)) ≤
          C * ((q.1 + q.2 : ℕ) : ℝ) * B * sol.c τ q := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCq hB_nn) hcq
        linarith
      have hCterm_nn : 0 ≤ C * ((q.1 + q.2 : ℕ) : ℝ) * B * sol.c τ q :=
        mul_nonneg (mul_nonneg (mul_nonneg hC_nn (Nat.cast_nonneg _)) hB_nn) hcq
      have hstep1 := (mul_le_mul_of_nonneg_left hsum_fl hdw_nn).trans
        (mul_le_mul_of_nonneg_right hdw_le hCterm_nn)
      have hstep2 : (g (q.1 + q.2 + 1) - g (q.1 + q.2)) *
            (C * ((q.1 + q.2 : ℕ) : ℝ) * B * sol.c τ q) ≤
          K * (g (q.1 + q.2) * sol.c τ q) := by
        have hmul := mul_le_mul_of_nonneg_right (hg_growth (q.1 + q.2) hq1)
          (mul_nonneg (mul_nonneg hC_nn hB_nn) hcq)
        dsimp only [K]; linarith
      linarith
    calc
      ∑ q ∈ omegaLe (N - 1), _ ≤ ∑ q ∈ omegaLe (N - 1), K * (g (q.1 + q.2) * sol.c τ q) :=
        Finset.sum_le_sum hterm
      _ ≤ ∑ q ∈ omegaLe N, K * (g (q.1 + q.2) * sol.c τ q) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun q hq ↦ by rw [mem_omegaLe_iff] at hq ⊢; omega)
          fun q hq _ ↦ mul_nonneg hK_nn (mul_nonneg (hg_pos _ (mem_omegaLe_iff.mp hq).1)
            (sol.nonneg τ hτ q))
      _ = K * M τ := by rw [← Finset.mul_sum]
  let E : ℝ → ℝ := fun τ ↦ Real.exp (-K * τ) * M τ
  have hE_anti : AntitoneOn E (Set.Icc 0 t) := by
    have hd : ∀ τ : ℝ, 0 ≤ τ → ∃ dE : ℝ, HasDerivAt E dE τ ∧ dE ≤ 0 := fun τ hτ ↦ by
      obtain ⟨dM, hdM, hle⟩ := hM_deriv τ hτ
      have hlin : HasDerivAt (fun x : ℝ ↦ -K * x) (-K) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-K)
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-K * x)) (Real.exp (-K * τ) * (-K)) τ :=
        (Real.hasDerivAt_exp (-K * τ)).comp τ hlin
      refine ⟨Real.exp (-K * τ) * (dM - K * M τ), ?_,
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)⟩
      convert hexp.mul hdM using 1; ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun τ hτ ↦ by obtain ⟨_, h, _⟩ := hd τ hτ.1; exact h.continuousAt.continuousWithinAt)
      (fun τ hτ ↦ by
        obtain ⟨_, h, _⟩ := hd τ (interior_subset hτ).1
        exact h.differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ by
        obtain ⟨_, h, hle⟩ := hd τ (interior_subset hτ).1
        rwa [h.deriv]
  have hEt : E t ≤ E 0 := hE_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [E, mul_zero, Real.exp_zero, one_mul] at hEt
  have hM0 : M 0 = ∑ p ∈ omegaLe N, g (p.1 + p.2) * c0N p :=
    Finset.sum_congr rfl fun p hp ↦ by rw [sol.init p hp]
  have hexp_inv : Real.exp (K * t) * Real.exp (-K * t) = 1 := by rw [← Real.exp_add]; simp
  have hmul := mul_le_mul_of_nonneg_left hEt (Real.exp_pos (K * t)).le
  rw [← mul_assoc, hexp_inv, one_mul, hM0] at hmul
  exact hmul

end Papers.arxiv_2609_29891
