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

public import Papers.arxiv_2609_29891.SubseqCompactness

/-!
# Global Cauchy Problem for the Two-Component Becker--Döring System

This module establishes Theorem 1.2 of Jens Scholten, *Long Time Behaviour of the Two-Component
Becker--Döring System* (`arXiv:2609.29891v2`), under standard Lean axioms:

1. **Global existence (`mcBDCauchy`)**: for every initial datum $c^0 \in X^+$ under sublinear
   non-negative coagulation rates (`HasSublinearCoag a aDot`) and non-negative fragmentation rates,
   combines the de la Vallée Poussin superlinear weight (`SuperlinearWeight.lean`), global
   $N$-truncated solutions (`TruncatedODE.lean`), and Arzelà--Ascoli subsequence compactness and
   limit passage (`LimitPassage.lean`, `SubseqCompactness.lean`) to construct a global mild
   solution `IsGlobalMildSolution a aDot b bDot c0 c` on $[0, \infty)$.
2. **Mass conservation (`mcBDCauchy_mass_conservation`)**: every global mild solution conserves
   both Type I and Type II monomer masses for all $t \ge 0$.

Strict positivity of global mild solutions on $(0, \infty) \times \Omega$ under strictly positive
rates and initial masses is established in `StrictPositivity.lean`.

## Main declarations

* `mcBDCauchy`: Theorem 1.2 (global existence for the two-component Becker--Döring Cauchy problem).
* `mcBDCauchy_mass_conservation`: Theorem 1.2 (mass conservation for all global mild solutions).

## Source correspondence

* Theorem 1.2 (`mcBDCauchy`): `Introduction.tex` lines 76–78 (`arXiv:2609.29891v2`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2609_29891

/-- **Theorem 1.2 (Cauchy problem existence)**: under `HasSublinearCoag a aDot` and non-negative
fragmentation rates, for every initial datum $c^0 \in X^+$ there exists a global mild solution
on $[0, \infty)$. -/
theorem mcBDCauchy {a aDot b bDot c0 : ℕ × ℕ → ℝ}
    (hCoag : HasSublinearCoag a aDot)
    (hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    (hc0 : InXPlus c0) :
    ∃ c : ℝ → ℕ × ℕ → ℝ, IsGlobalMildSolution a aDot b bDot c0 c := by
  obtain ⟨g, hg1, hg_inc, hg_growth, hg_super, hg_sum⟩ := exists_superlinear_weight hc0
  have hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧
      0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) := fun p hp ↦
    ⟨(hCoag.1 p hp).1, (hCoag.1 p hp).2, (hb p hp).1, (hb p hp).2⟩
  have hsol_k : ∀ k : ℕ, ∃ s : TruncatedSolution a aDot b bDot (k + 2) c0, True := fun k ↦
    let ⟨s⟩ := exists_truncatedSolution (by omega : 2 ≤ k + 2) hRates
      (fun p hp ↦ hc0.nonneg (mem_Omega_of_mem_omegaLe hp))
    ⟨s, trivial⟩
  choose sol _ using hsol_k
  have hg_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => linarith [hg1]
    | succ m hm ih => linarith [hg_inc m hm]
  have hG₀ : ∀ k : ℕ, ∑ p ∈ omegaLe (k + 2), g (p.1 + p.2) * c0 p ≤
      ∑' p : Omega, g (p.1.1 + p.1.2) * c0 p.1 := fun k ↦ by
    rw [← sum_omegaSubFinset (k + 2) (fun p ↦ g (p.1 + p.2) * c0 p)]
    exact hg_sum.sum_le_tsum (omegaSubFinset (k + 2)) fun p _ ↦
      mul_nonneg (hg_nn _ (mem_Omega_iff.mp p.2)) (hc0.nonneg p.2)
  obtain ⟨_, _, c, hSol, _, _⟩ := exists_subseq_isGlobalMildSolution_of_truncated hCoag hb hc0
    (N := fun k ↦ k + 2) (fun k ↦ by omega) (Filter.tendsto_add_atTop_nat 2)
    (c0N := fun _ ↦ c0) (fun _ _ hp ↦ hc0.nonneg (mem_Omega_of_mem_omegaLe hp))
    (fun _ _ ↦ tendsto_const_nhds) sol (by norm_num : (0 : ℝ) ≤ 2) hg1 hg_inc hg_growth hg_super
    hG₀
  exact ⟨c, hSol⟩

/-- **Theorem 1.2 (Mass conservation)**: every global mild solution under sublinear non-negative
coagulation and non-negative fragmentation conserves Type I and Type II monomer masses for all
$t \ge 0$. -/
theorem mcBDCauchy_mass_conservation {a aDot b bDot c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ}
    (hCoag : HasSublinearCoag a aDot)
    (hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    (hSol : IsGlobalMildSolution a aDot b bDot c0 c) {t : ℝ} (ht : 0 ≤ t) :
    typeIMass (c t) = typeIMass c0 ∧ typeIIMass (c t) = typeIIMass c0 := by
  have hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧
      0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) := fun p hp ↦
    ⟨(hCoag.1 p hp).1, (hCoag.1 p hp).2, (hb p hp).1, (hb p hp).2⟩
  have hdom : t ∈ timeDom ⊤ := by simp [ht]
  exact ⟨typeIMass_eq_of_isMildSolution hSol hRates hdom,
    typeIIMass_eq_of_isMildSolution hSol hRates hdom⟩

end Papers.arxiv_2609_29891
