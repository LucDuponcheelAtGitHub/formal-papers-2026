module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2603_11523.OptimalSymmetric

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Cost, Subset Selection, and Weighted Subset Selection (`arXiv:2603.11523v2`)

This module formalizes Section 4, Section 5.1, Section 5.3, and Appendix C of Mingen Pan,
*"Strict Optimality of Frequency and Distribution Estimation Under Local Differential Privacy"*
(`arXiv:2603.11523v2`):

## Main declarations
- `subsetSelectionSupport`, `subsetSelectionBaseProb`, `subsetSelectionMatrix`,
  `subsetSelectionOSCMechanism`, `subsetSelection_isLDPMechanism`: canonical Subset Selection
  mechanism on all $\binom{d}{k}$ subsets of size $k$ (`usenix.tex:668-673`, `1238-1241`).
- `subsetSelection_choose_le`, `subsetSelection_log2_choose_le`: $\log_2 \binom{d}{k} \le
  k \log_2 (e d / k)$.
- `UpperPair`, `card_upperPair`, `wss_offDiag_implies_col_and_baseSum`, `wssLinearSystem_iff_osc`,
  `wssPairSystem_iff_osc`, `wssPairSystem_simplex_iff_osc`: Weighted Subset Selection (WSS)
  strict upper-triangular linear system equivalence (`usenix.tex:729-752`, `1250-1263`).
- `communication_cost_ub`, `communication_cost_ub_l2`: Theorem `thm:communication_cost_ub`
  (`usenix.tex:655-661`), proving via Carathéodory's theorem on the $\frac{d(d-1)}{2}$-dimensional
  strict upper-triangular space ($2 \le k < d$) and $k = 1$ Subset Selection that at most
  $\frac{d(d-1)}{2} + 1$ outputs suffice, with prior Shannon entropy $\le
  \log_2(\frac{d(d-1)}{2} + 1)$ and a binary prefix-free code of length $\le
  \lceil \log_2(\frac{d(d-1)}{2} + 1) \rceil$.

## Source correspondence
- `usenix.tex` lines 652–673, 729–752, and 1232–1267
  (`arXiv:2603.11523v2`).

## Formalization Notes
None.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory Convexity

namespace Papers.arxiv_2603_11523

section SubsetSelection

/-- Canonical equivalence between `Fin (Nat.choose d k)` and $k$-subsets of `Fin d`. -/
noncomputable def subsetEquiv (d k : ℕ) :
    Fin (Nat.choose d k) ≃ ↥((Finset.univ : Finset (Fin d)).powersetCard k) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- The $k$-element subset of $\mathrm{Fin}\,d$ indexed by $o : \mathrm{Fin}\,\binom{d}{k}$. -/
noncomputable def subsetOfFin (d k : ℕ) (o : Fin (Nat.choose d k)) : Finset (Fin d) :=
  (subsetEquiv d k o).1

/-- Every subset indexed by `subsetOfFin d k` has cardinality $k$. -/
lemma subsetOfFin_card (d k : ℕ) (o : Fin (Nat.choose d k)) : (subsetOfFin d k o).card = k :=
  (Finset.mem_powersetCard.mp (subsetEquiv d k o).2).2

/-- `subsetOfFin d k` is injective on `Fin (Nat.choose d k)`. -/
lemma subsetOfFin_injective (d k : ℕ) : Function.Injective (subsetOfFin d k) :=
  Subtype.val_injective.comp (subsetEquiv d k).injective

/-- Binary support matrix $S^\star \in \{0, 1\}^{\binom{d}{k} \times d}$ of Subset Selection,
with $S^\star_{o, x} = \mathbf{1}(x \in o)$. -/
noncomputable def subsetSelectionSupport (d k : ℕ) :
    Matrix (Fin (Nat.choose d k)) (Fin d) ℝ :=
  Matrix.of fun o x ↦ if x ∈ subsetOfFin d k o then 1 else 0

/-- Unfolding formula for `subsetSelectionSupport`. -/
lemma subsetSelectionSupport_def (d k : ℕ) :
    subsetSelectionSupport d k = Matrix.of fun o x ↦ if x ∈ subsetOfFin d k o then 1 else 0 :=
  by rfl

/-- Pointwise evaluation of `subsetSelectionSupport`. -/
@[simp, grind =]
lemma subsetSelectionSupport_apply (d k : ℕ) (o : Fin (Nat.choose d k)) (x : Fin d) :
    subsetSelectionSupport d k o x = if x ∈ subsetOfFin d k o then 1 else 0 := by rfl

/-- Entries of `subsetSelectionSupport` lie in $\{0, 1\}$. -/
lemma subsetSelectionSupport_binary (d k : ℕ) (o : Fin (Nat.choose d k)) (x : Fin d) :
    subsetSelectionSupport d k o x = 0 ∨ subsetSelectionSupport d k o x = 1 := by
  rw [subsetSelectionSupport_apply]; by_cases hx : x ∈ subsetOfFin d k o <;> simp [hx]

/-- Every row of `subsetSelectionSupport d k` has constant support sum $k$. -/
lemma sum_subsetSelectionSupport_row (d k : ℕ) (o : Fin (Nat.choose d k)) :
    ∑ x : Fin d, subsetSelectionSupport d k o x = (k : ℝ) := by
  simp only [subsetSelectionSupport_apply, Finset.sum_boole]
  rw [show (Finset.univ.filter fun x : Fin d ↦ x ∈ subsetOfFin d k o) = subsetOfFin d k o from
    by ext x; simp, subsetOfFin_card]

private lemma card_subsetOfFin_superset (d k : ℕ) (t : Finset (Fin d)) (ht : t.card ≤ k) :
    ∑ o : Fin (Nat.choose d k), (if t ⊆ subsetOfFin d k o then (1 : ℝ) else 0) =
      (Nat.choose (d - t.card) (k - t.card) : ℝ) := by
  have hsum : ∑ o : Fin (Nat.choose d k), (if t ⊆ subsetOfFin d k o then (1 : ℝ) else 0) =
      (((Finset.univ : Finset (Fin d)).powersetCard k).filter (t ⊆ ·) |>.card : ℝ) := by
    refine (Fintype.sum_equiv (subsetEquiv d k) _ (fun s ↦ if t ⊆ s.1 then (1 : ℝ) else 0)
      (fun _ ↦ rfl)).trans ?_
    rw [Finset.sum_coe_sort _ (fun s ↦ if t ⊆ s then (1 : ℝ) else 0), Finset.sum_boole]
  rw [hsum, Finset.card_filter_powersetCard_subset t Finset.univ k (Finset.subset_univ t) ht,
    Finset.card_univ, Fintype.card_fin]

private lemma choose_pred_mul_eq (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) :
    (d : ℝ) * (Nat.choose (d - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose d k : ℝ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  exact_mod_cast (Nat.add_one_mul_choose_eq d' k').trans (Nat.mul_comm _ _)

/-- Column sum of `subsetSelectionSupport`: $\sum_o S^\star_{o, x} = \frac{k}{d} \binom{d}{k}$ for
$1 \le k \le d$. -/
lemma sum_subsetSelectionSupport_col {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (x : Fin d) :
    ∑ o : Fin (Nat.choose d k), subsetSelectionSupport d k o x =
      (k : ℝ) / (d : ℝ) * (Nat.choose d k : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hcol : ∑ o : Fin (Nat.choose d k), subsetSelectionSupport d k o x =
      (Nat.choose (d - 1) (k - 1) : ℝ) := by
    simpa [subsetSelectionSupport_apply, Finset.singleton_subset_iff] using
      card_subsetOfFin_superset d k {x} (by simpa using hk)
  rw [hcol, div_mul_eq_mul_div, eq_div_iff hd_pos.ne']; linarith [choose_pred_mul_eq d k hk hkd]

/-- Pairwise inner product of distinct columns of `subsetSelectionSupport`:
$\sum_o S^\star_{o, x_1} S^\star_{o, x_2} = \frac{k(k-1)}{d(d-1)} \binom{d}{k}$ for
$2 \le d$, $1 \le k \le d$, and $x_1 \ne x_2$. -/
lemma sum_subsetSelectionSupport_pair {d k : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {x₁ x₂ : Fin d} (hxx : x₁ ≠ x₂) :
    ∑ o : Fin (Nat.choose d k),
        subsetSelectionSupport d k o x₁ * subsetSelectionSupport d k o x₂ =
      ((k : ℝ) * ((k : ℝ) - 1)) / ((d : ℝ) * ((d : ℝ) - 1)) * (Nat.choose d k : ℝ) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hz : ∀ o : Fin (Nat.choose d 1),
        subsetSelectionSupport d 1 o x₁ * subsetSelectionSupport d 1 o x₂ = 0 := fun o ↦ by
      rw [subsetSelectionSupport_apply, subsetSelectionSupport_apply]
      by_cases h1 : x₁ ∈ subsetOfFin d 1 o <;> by_cases h2 : x₂ ∈ subsetOfFin d 1 o
      · exact False.elim (hxx (Finset.card_le_one.mp (subsetOfFin_card d 1 o).le x₁ h1 x₂ h2))
      all_goals simp [h1, h2]
    simp_rw [hz]; simp
  · have hpair_eq : ∑ o : Fin (Nat.choose d k),
        subsetSelectionSupport d k o x₁ * subsetSelectionSupport d k o x₂ =
        (Nat.choose (d - 2) (k - 2) : ℝ) := by
      have hc := card_subsetOfFin_superset d k {x₁, x₂} (by rw [Finset.card_pair hxx]; exact hk2)
      rw [Finset.card_pair hxx] at hc; rw [← hc]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      by_cases h1 : x₁ ∈ subsetOfFin d k o <;> by_cases h2 : x₂ ∈ subsetOfFin d k o <;>
        simp [subsetSelectionSupport_apply, Finset.insert_subset_iff,
          Finset.singleton_subset_iff, h1, h2]
    have h1 := choose_pred_mul_eq (d - 1) (k - 1) (by omega) (by omega)
    have h2 := choose_pred_mul_eq d k hk1 hkd
    have h1_cast : ((d : ℝ) - 1) * (Nat.choose (d - 2) (k - 2) : ℝ) =
        ((k : ℝ) - 1) * (Nat.choose (d - 1) (k - 1) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at h1
      simpa [show d - 1 - 1 = d - 2 by omega, show k - 1 - 1 = k - 2 by omega] using h1
    rw [hpair_eq, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hd_pos.ne' hd1_pos.ne')]; nlinarith

/-- Uniform base probability $p_0 = \frac{d}{\binom{d}{k}(k(e^\varepsilon - 1) + d)}$ of Subset
Selection (`usenix.tex:670`, `1240`). -/
noncomputable def subsetSelectionBaseProb (d : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  (d : ℝ) / ((Nat.choose d k : ℝ) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)))

/-- Unfolding formula for `subsetSelectionBaseProb`. -/
lemma subsetSelectionBaseProb_def (d : ℕ) (ε : ℝ) (k : ℕ) :
    subsetSelectionBaseProb d ε k =
      (d : ℝ) / ((Nat.choose d k : ℝ) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) := by rfl

/-- `subsetSelectionBaseProb` is nonnegative for $0 \le \varepsilon$. -/
lemma subsetSelectionBaseProb_nonneg (d k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ subsetSelectionBaseProb d ε k := by
  have hexp_nn : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  rw [subsetSelectionBaseProb_def]; positivity

/-- Perturbation matrix $P = p_0 [(e^\varepsilon - 1) S^\star + J]$ of Subset Selection. -/
noncomputable def subsetSelectionMatrix (d : ℕ) (ε : ℝ) (k : ℕ) :
    Matrix (Fin (Nat.choose d k)) (Fin d) ℝ :=
  Matrix.diagonal (fun _ ↦ subsetSelectionBaseProb d ε k) *
    ((Real.exp ε - 1) • subsetSelectionSupport d k + allOnesMat (Nat.choose d k) d)

/-- Unfolding formula for `subsetSelectionMatrix`. -/
lemma subsetSelectionMatrix_def (d : ℕ) (ε : ℝ) (k : ℕ) :
    subsetSelectionMatrix d ε k =
      Matrix.diagonal (fun _ ↦ subsetSelectionBaseProb d ε k) *
        ((Real.exp ε - 1) • subsetSelectionSupport d k + allOnesMat (Nat.choose d k) d) := by
  rfl

private lemma diag_mul_extremal_apply {d m : ℕ} (p : Fin m → ℝ) (S : Matrix (Fin m) (Fin d) ℝ)
    (ε : ℝ) (o : Fin m) (x : Fin d) :
    (Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d)) o x =
      p o * ((Real.exp ε - 1) * S o x + 1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single o]
  · simp
  · intro o' _ ho'; simp [ho'.symm]
  · intro ho; exact False.elim (ho (Finset.mem_univ o))

private lemma isDiscreteMarkovKernel_diag_extremal {d m k : ℕ} {ε : ℝ} {p : Fin m → ℝ}
    {S : Matrix (Fin m) (Fin d) ℝ} (hε : 0 ≤ ε) (hp_nn : ∀ o, 0 ≤ p o)
    (hS_bin : ∀ o x, S o x = 0 ∨ S o x = 1)
    (hsp : ∀ x : Fin d, ∑ o : Fin m, p o * S o x =
      (k : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)))
    (hp_sum : ∑ o : Fin m, p o = (d : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)))
    (hden_pos : 0 < (k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) :
    IsDiscreteMarkovKernel
      (kernelOfMatrix (Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d))) := by
  have hexp_nn : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x o ↦ ?_, fun x ↦ ?_⟩
  · rw [kernelOfMatrix_apply, diag_mul_extremal_apply]
    rcases hS_bin o x with h0 | h1 <;> [simpa [h0] using hp_nn o; (rw [h1]; nlinarith [hp_nn o])]
  · simp only [kernelOfMatrix_apply, diag_mul_extremal_apply]
    have hlin : ∑ o : Fin m, p o * ((Real.exp ε - 1) * S o x + 1) =
        (Real.exp ε - 1) * ∑ o : Fin m, p o * S o x + ∑ o : Fin m, p o := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ ↦ by ring
    rw [hlin, hsp x, hp_sum, mul_div_assoc', ← add_div, mul_comm (Real.exp ε - 1),
      div_self hden_pos.ne']

/-- Entrywise evaluation of `subsetSelectionMatrix`. -/
@[simp, grind =]
lemma subsetSelectionMatrix_apply (d : ℕ) (ε : ℝ) (k : ℕ) (o : Fin (Nat.choose d k))
    (x : Fin d) :
    subsetSelectionMatrix d ε k o x =
      subsetSelectionBaseProb d ε k *
        ((Real.exp ε - 1) * subsetSelectionSupport d k o x + 1) := by
  rw [subsetSelectionMatrix_def, diag_mul_extremal_apply]

/-- Column stochasticity of `subsetSelectionMatrix` when $1 \le k \le d$ and
$0 \le \varepsilon$. -/
lemma subsetSelectionMatrix_isDiscreteMarkovKernel {d k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hkd : k ≤ d)
    (hε : 0 ≤ ε) :
    IsDiscreteMarkovKernel (kernelOfMatrix (subsetSelectionMatrix d ε k)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hch_pos : (0 : ℝ) < (Nat.choose d k : ℝ) := by exact_mod_cast Nat.choose_pos hkd
  have hexp_nn : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hden_pos : 0 < (k : ℝ) * (Real.exp ε - 1) + (d : ℝ) := by positivity
  rw [subsetSelectionMatrix_def]
  exact isDiscreteMarkovKernel_diag_extremal hε (fun _ ↦ subsetSelectionBaseProb_nonneg d k hε)
    (subsetSelectionSupport_binary d k)
    (fun x ↦ by
      rw [← Finset.mul_sum, sum_subsetSelectionSupport_col hk hkd x, subsetSelectionBaseProb_def]
      field_simp [hd_pos.ne', hch_pos.ne', hden_pos.ne'])
    (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, subsetSelectionBaseProb_def]
      field_simp [hch_pos.ne', hden_pos.ne'])
    hden_pos

/-- Binomial bound for Subset Selection (`usenix.tex:672`):
$\binom{d}{k} \le (e d / k)^k$ for $1 \le k$. -/
theorem subsetSelection_choose_le (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose d k : ℝ) ≤ (Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k :=
  Real.choose_le_exp_mul_div_pow d hk

/-- Communication-cost bound for Subset Selection (`usenix.tex:672`):
$\log_2 \binom{d}{k} \le k \log_2 \left(\frac{e d}{k}\right)$ for $1 \le k \le d$. -/
theorem subsetSelection_log2_choose_le {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    Real.log (Nat.choose d k : ℝ) / Real.log 2 ≤
      (k : ℝ) * (Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ)) / Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hch_pos : (0 : ℝ) < (Nat.choose d k : ℝ) := by exact_mod_cast Nat.choose_pos hkd
  have hlog_le := Real.log_le_log hch_pos (subsetSelection_choose_le d hk)
  rw [Real.log_pow] at hlog_le
  simpa [mul_div_assoc] using div_le_div_of_nonneg_right hlog_le hlog2_pos.le

end SubsetSelection

section WeightedSubsetSelection

/-- Strict upper-triangular pair index type $\{(i, j) \in [d]^2 : i < j\}$ of cardinality
$\frac{d(d-1)}{2}$ (`usenix.tex:735-736`, `1250`). -/
abbrev UpperPair (d : ℕ) : Type := {p : Fin d × Fin d // p.1 < p.2}

/-- Cardinality of `UpperPair d` equals $d(d - 1)/2$. -/
theorem card_upperPair (d : ℕ) : Fintype.card (UpperPair d) = d * (d - 1) / 2 := by
  have hbij : (Finset.univ : Finset (UpperPair d)).card =
      ((Finset.univ : Finset (Fin d)).powersetCard 2).card := by
    refine Finset.card_bij (fun q _ ↦ ({q.1.1, q.1.2} : Finset (Fin d)))
      (fun q _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair q.2.ne⟩)
      (fun p _ q _ hpq ↦ ?_) (fun s hs ↦ ?_)
    · have hpa : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin d)) := by rw [← hpq]; simp
      have hpb : p.1.2 ∈ ({q.1.1, q.1.2} : Finset (Fin d)) := by rw [← hpq]; simp
      have hqa : q.1.1 ∈ ({p.1.1, p.1.2} : Finset (Fin d)) := by rw [hpq]; simp
      have hqb : q.1.2 ∈ ({p.1.1, p.1.2} : Finset (Fin d)) := by rw [hpq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpa hpb hqa hqb
      have hp := p.2; have hq := q.2
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(b, a), hgt⟩, Finset.mem_univ _, Finset.pair_comm b a⟩
  rw [← Finset.card_univ, hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Nat.choose_two_right]

private lemma support_prod_eq_of_wss {d m k : ℕ} {ε : ℝ}
    {S : Matrix (Fin m) (Fin d) ℝ} {p : Fin m → ℝ}
    (hd : 2 ≤ d) (hε : 0 < ε) (hS_bin : ∀ o x, S o x = 0 ∨ S o x = 1)
    (hsp : ∀ x : Fin d, ∑ o : Fin m, p o * S o x =
      (k : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)))
    (hpair : ∀ q : UpperPair d, ∑ o : Fin m, p o * S o q.1.1 * S o q.1.2 =
      ((k : ℝ) * ((k : ℝ) - 1)) /
        (((d : ℝ) - 1) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)))) :
    Matrix.transpose S * (Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d)) =
      (oscSelfProb d ε k - oscCrossProb d ε k) • 1 + oscCrossProb d ε k • allOnesMat d d := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_pos : 0 < (k : ℝ) * (Real.exp ε - 1) + (d : ℝ) := by positivity
  ext x₁ x₂
  rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply, diag_mul_extremal_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, allOnesMat_apply,
    mul_one]
  have hexp : ∑ o : Fin m, S o x₁ * (p o * ((Real.exp ε - 1) * S o x₂ + 1)) =
      (Real.exp ε - 1) * ∑ o : Fin m, p o * S o x₁ * S o x₂ + ∑ o : Fin m, p o * S o x₁ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ ↦ by ring
  rw [hexp]
  by_cases hxx : x₁ = x₂
  · subst hxx
    have hsq : ∑ o : Fin m, p o * S o x₁ * S o x₁ = ∑ o : Fin m, p o * S o x₁ :=
      Finset.sum_congr rfl fun o _ ↦ by
        rcases hS_bin o x₁ with h0 | h1 <;> [rw [h0]; rw [h1]] <;> ring
    rw [hsq, hsp x₁, oscSelfProb_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    field_simp [hden_pos.ne']; ring
  · have hpair_val : ∑ o : Fin m, p o * S o x₁ * S o x₂ = ((k : ℝ) * ((k : ℝ) - 1)) /
        (((d : ℝ) - 1) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) := by
      rcases lt_or_gt_of_ne hxx with hlt | hgt
      · exact hpair ⟨(x₁, x₂), hlt⟩
      · exact (Finset.sum_congr rfl fun o _ ↦ by ring).trans (hpair ⟨(x₂, x₁), hgt⟩)
    rw [hpair_val, hsp x₁, ite_eq_right_iff.mpr (fun h ↦ absurd h hxx), mul_zero, zero_add,
      oscCrossProb_def]
    field_simp [hd1_pos.ne', hden_pos.ne']

/-- Subset Selection forms an Optimal Symmetric Configuration (`OSCMechanism`) with
$p^* = \mathrm{oscSelfProb}\, d\,\varepsilon\,k$ and
$q^* = \mathrm{oscCrossProb}\, d\,\varepsilon\,k$ (`usenix.tex:672`). -/
noncomputable def subsetSelectionOSCMechanism {d k : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hk1 : 1 ≤ k)
    (hkd : k < d) (hε : 0 < ε) :
    OSCMechanism (subsetSelectionMatrix d ε k) ε k (oscSelfProb d ε k) (oscCrossProb d ε k) where
  toExtremal :=
    { baseProb := fun _ ↦ subsetSelectionBaseProb d ε k
      supportMat := subsetSelectionSupport d k
      baseProb_nonneg := fun _ ↦ subsetSelectionBaseProb_nonneg d k hε.le
      supportMat_binary := subsetSelectionSupport_binary d k
      matrix_eq := subsetSelectionMatrix_def d ε k }
  toSymmetric :=
    { supportMat := subsetSelectionSupport d k
      supportMat_binary := subsetSelectionSupport_binary d k
      support_prod_eq := by
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have hch_pos : (0 : ℝ) < (Nat.choose d k : ℝ) := by exact_mod_cast Nat.choose_pos hkd.le
        have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
        have hden_pos : 0 < (k : ℝ) * (Real.exp ε - 1) + (d : ℝ) := by positivity
        rw [subsetSelectionMatrix_def]
        exact support_prod_eq_of_wss hd hε (subsetSelectionSupport_binary d k)
          (fun x ↦ by
            rw [← Finset.mul_sum, sum_subsetSelectionSupport_col hk1 hkd.le x,
              subsetSelectionBaseProb_def]; field_simp [hd_pos.ne', hch_pos.ne', hden_pos.ne'])
          (fun q ↦ by
            simp_rw [mul_assoc, ← Finset.mul_sum,
              sum_subsetSelectionSupport_pair hd hk1 hkd.le (Fin.ne_of_lt q.2),
              subsetSelectionBaseProb_def]; field_simp [hd_pos.ne', hch_pos.ne', hden_pos.ne']) }
  supportMat_eq := rfl
  const_support := fun o ↦ by
    rw [ExtremalMechanism.supportSize_def]; exact sum_subsetSelectionSupport_row d k o

/-- Subset Selection satisfies $\varepsilon$-pure LDP when $1 \le k \le d$ and
$0 \le \varepsilon$. -/
theorem subsetSelection_isLDPMechanism {d k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hkd : k ≤ d)
    (hε : 0 ≤ ε) :
    IsLDPMechanism (kernelOfMatrix (subsetSelectionMatrix d ε k)) ε := by
  let E : ExtremalMechanism (subsetSelectionMatrix d ε k) ε :=
    { baseProb := fun _ ↦ subsetSelectionBaseProb d ε k
      supportMat := subsetSelectionSupport d k
      baseProb_nonneg := fun _ ↦ subsetSelectionBaseProb_nonneg d k hε
      supportMat_binary := subsetSelectionSupport_binary d k
      matrix_eq := subsetSelectionMatrix_def d ε k }
  exact E.isLDPMechanism
    (fun x ↦ by simpa using (subsetSelectionMatrix_isDiscreteMarkovKernel hk hkd hε).sum_eq_one x)
    hε

private lemma osc_baseProb_and_support_eq {d m k : ℕ} {ε pStar qStar : ℝ}
    {S : Matrix (Fin m) (Fin d) ℝ} {p : Fin m → ℝ}
    (hkd : k < d) (hε : 0 < ε) (hp_nn : ∀ o, 0 ≤ p o)
    (hS_bin : ∀ o x, S o x = 0 ∨ S o x = 1) (hS_row : ∀ o, ∑ x : Fin d, S o x = (k : ℝ))
    (osc : OSCMechanism (Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d))
      ε k pStar qStar) (o : Fin m) :
    osc.toExtremal.baseProb o = p o ∧
      (p o ≠ 0 → ∀ x : Fin d, osc.toExtremal.supportMat o x = S o x) := by
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hex0 : ∀ f : Fin d → ℝ, (∀ x, f x = 0 ∨ f x = 1) → ∑ x, f x = (k : ℝ) → ∃ x₀, f x₀ = 0 :=
    fun f hb hs ↦ by
      by_contra hn; push Not at hn
      have hall : ∀ x, f x = 1 := fun x ↦ (hb x).resolve_left (hn x)
      linarith [show ∑ x : Fin d, f x = (d : ℝ) by simp [hall],
        show (k : ℝ) < d by exact_mod_cast hkd]
  obtain ⟨x₀, hx₀⟩ := hex0 (fun x ↦ S o x) (hS_bin o) (hS_row o)
  have hS'_bin := osc.toExtremal.supportMat_binary o
  obtain ⟨y₀, hy₀⟩ := hex0 (fun x ↦ osc.toExtremal.supportMat o x) hS'_bin
    (by rw [← osc.toExtremal.supportSize_def o, osc.const_support o])
  have hp_le : ∀ x, p o ≤ (Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d)) o x :=
    fun x ↦ by
      rw [diag_mul_extremal_apply]
      rcases hS_bin o x with h0 | h1 <;> [simp [h0]; (rw [h1]; nlinarith [hp_nn o])]
  have hp'_le : ∀ x, osc.toExtremal.baseProb o ≤
      (Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d)) o x := fun x ↦ by
    rw [osc.toExtremal.entry_eq o x]
    rcases hS'_bin x with h0 | h1 <;>
      [simp [h0]; (rw [h1]; nlinarith [osc.toExtremal.baseProb_nonneg o])]
  have hp_eq : osc.toExtremal.baseProb o = p o := by
    have hPx₀ : (Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d)) o x₀ = p o := by
      rw [diag_mul_extremal_apply, hx₀]; ring
    have hPy₀ : (Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d)) o y₀ =
        osc.toExtremal.baseProb o := by rw [osc.toExtremal.entry_eq o y₀, hy₀]; ring
    linarith [hp_le y₀, hp'_le x₀]
  refine ⟨hp_eq, fun hp0 x ↦ ?_⟩
  have h1 := (diag_mul_extremal_apply p S ε o x).symm
  have h2 : (Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d)) o x =
      p o * ((Real.exp ε - 1) * osc.toExtremal.supportMat o x + 1) := by
    rw [osc.toExtremal.entry_eq o x, hp_eq]
  exact (mul_left_cancel₀ hexp_pos.ne' (by linarith [mul_left_cancel₀ hp0 (h1.trans h2)])).symm

/-- Off-diagonal implies diagonal & base-probability sum (`usenix.tex:1252-1263`): for any
$k$-uniform binary support matrix $S$ with $2 \le d$, $2 \le k$, and $\varepsilon > 0$,
satisfying the $\frac{d(d-1)}{2}$ strict upper-triangular equations automatically forces
$\sum_o p_o S_{o, x} = \frac{k}{k(e^\varepsilon - 1) + d}$ for every $x$ and
$\sum_o p_o = \frac{d}{k(e^\varepsilon - 1) + d}$. -/
theorem wss_offDiag_implies_col_and_baseSum {d m k : ℕ} {ε : ℝ}
    {S : Matrix (Fin m) (Fin d) ℝ} {p : Fin m → ℝ}
    (hd : 2 ≤ d) (hk2 : 2 ≤ k) (hε : 0 < ε)
    (hS_bin : ∀ o x, S o x = 0 ∨ S o x = 1) (hS_row : ∀ o, ∑ x : Fin d, S o x = (k : ℝ))
    (hpair : ∀ q : UpperPair d, ∑ o : Fin m, p o * S o q.1.1 * S o q.1.2 =
      ((k : ℝ) * ((k : ℝ) - 1)) / (((d : ℝ) - 1) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)))) :
    (∀ x : Fin d, ∑ o : Fin m, p o * S o x = (k : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) ∧
      ∑ o : Fin m, p o = (d : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk_cast : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_pos : 0 < (k : ℝ) * (Real.exp ε - 1) + (d : ℝ) := by positivity
  have hpair_ne : ∀ i j : Fin d, i ≠ j → ∑ o : Fin m, p o * S o i * S o j =
      ((k : ℝ) * ((k : ℝ) - 1)) / (((d : ℝ) - 1) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) :=
    fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpair ⟨(i, j), hlt⟩
      · exact (Finset.sum_congr rfl fun o _ ↦ by ring).trans (hpair ⟨(j, i), hgt⟩)
  have hcol : ∀ i : Fin d, ∑ o : Fin m, p o * S o i =
      (k : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) := fun i ↦ by
    have hlhs : ∑ j ∈ (Finset.univ.erase i : Finset (Fin d)), ∑ o : Fin m, p o * S o i * S o j =
        ((k : ℝ) - 1) * ∑ o : Fin m, p o * S o i := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun j ↦ S o j) (Finset.mem_univ i)
      rw [hS_row o] at hadd
      rw [← Finset.mul_sum, show ∑ j ∈ (Finset.univ.erase i : Finset (Fin d)), S o j =
        (k : ℝ) - S o i by linarith]
      rcases hS_bin o i with h0 | h1 <;> [simp [h0]; (simp [h1]; ring)]
    have hrhs : ∑ j ∈ (Finset.univ.erase i : Finset (Fin d)), ∑ o : Fin m, p o * S o i * S o j =
        ((k : ℝ) * ((k : ℝ) - 1)) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) := by
      rw [Finset.sum_congr rfl fun j hj ↦ hpair_ne i j (Finset.mem_erase.mp hj).1.symm,
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [hd1_pos.ne', hden_pos.ne']
    have hmul : ((k : ℝ) - 1) * ((∑ o : Fin m, p o * S o i) *
        ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) = ((k : ℝ) - 1) * (k : ℝ) := by
      calc ((k : ℝ) - 1) * ((∑ o : Fin m, p o * S o i) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)))
          = (((k : ℝ) - 1) * ∑ o : Fin m, p o * S o i) *
              ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) := by ring
        _ = (((k : ℝ) * ((k : ℝ) - 1)) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) *
              ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) := by rw [hlhs.symm.trans hrhs]
        _ = ((k : ℝ) - 1) * (k : ℝ) := by field_simp [hden_pos.ne']
    exact eq_div_of_mul_eq hden_pos.ne' (mul_left_cancel₀ hk1_pos.ne' hmul)
  have hbase : ∑ o : Fin m, p o = (d : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) := by
    have hsum_i : ∑ i : Fin d, ∑ o : Fin m, p o * S o i = (k : ℝ) * ∑ o : Fin m, p o := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ ↦ by rw [← Finset.mul_sum, hS_row o]; ring
    have hsum_c : ∑ i : Fin d, ∑ o : Fin m, p o * S o i =
        (k : ℝ) * ((d : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) := by
      simp_rw [hcol, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    exact mul_left_cancel₀ hk_pos.ne' (hsum_i.symm.trans hsum_c)
  exact ⟨hcol, hbase⟩

/-- Full Weighted Subset Selection linear system equivalence for all $1 \le k < d$:
$P = \mathrm{diag}(\mathbf{p})[(e^\varepsilon - 1) S + J]$ is a valid $\varepsilon$-LDP OSC
mechanism iff $(\mathbf{p}, S)$ satisfies the support-sum, base-sum, and pairwise equations. -/
theorem wssLinearSystem_iff_osc {d m k : ℕ} {ε : ℝ}
    {S : Matrix (Fin m) (Fin d) ℝ} {p : Fin m → ℝ}
    (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k < d) (hε : 0 < ε) (hp_nn : ∀ o, 0 ≤ p o)
    (hS_bin : ∀ o x, S o x = 0 ∨ S o x = 1) (hS_row : ∀ o, ∑ x : Fin d, S o x = (k : ℝ)) :
    let P := Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d)
    (IsDiscreteMarkovKernel (kernelOfMatrix P) ∧
        Nonempty (OSCMechanism P ε k (oscSelfProb d ε k) (oscCrossProb d ε k))) ↔
      (∀ x : Fin d, ∑ o : Fin m, p o * S o x =
          (k : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) ∧
        ∑ o : Fin m, p o = (d : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)) ∧
        ∀ q : UpperPair d, ∑ o : Fin m, p o * S o q.1.1 * S o q.1.2 =
          ((k : ℝ) * ((k : ℝ) - 1)) /
            (((d : ℝ) - 1) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) := by
  intro P
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_pos : 0 < (k : ℝ) * (Real.exp ε - 1) + (d : ℝ) := by positivity
  constructor
  · rintro ⟨hP, ⟨osc⟩⟩
    have hid := fun o ↦ osc_baseProb_and_support_eq hkd hε hp_nn hS_bin hS_row osc o
    obtain ⟨hsp, hp_sum⟩ := osc.sum_support_and_baseProb (by omega) hε hP
    refine ⟨fun x ↦ ?_, ?_, fun q ↦ ?_⟩
    · rw [← hsp x]; refine Finset.sum_congr rfl fun o _ ↦ ?_
      by_cases hp0 : p o = 0
      · simp [hp0, (hid o).1]
      · rw [(hid o).1, (hid o).2 hp0 x, mul_comm]
    · rw [← hp_sum]; exact Finset.sum_congr rfl fun o _ ↦ (hid o).1.symm
    · rw [← osc.pairwise_support_sum hd hε hP (Fin.ne_of_lt q.2)]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      by_cases hp0 : p o = 0
      · simp [hp0, (hid o).1]
      · rw [(hid o).1, (hid o).2 hp0 q.1.1, (hid o).2 hp0 q.1.2]; ring
  · rintro ⟨hsp, hp_sum, hpair⟩
    exact ⟨isDiscreteMarkovKernel_diag_extremal hε.le hp_nn hS_bin hsp hp_sum hden_pos, ⟨{
      toExtremal :=
        { baseProb := p, supportMat := S, baseProb_nonneg := hp_nn,
          supportMat_binary := hS_bin, matrix_eq := rfl }
      toSymmetric :=
        { supportMat := S, supportMat_binary := hS_bin,
          support_prod_eq := support_prod_eq_of_wss hd hε hS_bin hsp hpair }
      supportMat_eq := rfl
      const_support := fun o ↦ by rw [ExtremalMechanism.supportSize_def]; exact hS_row o }⟩⟩

/-- Weighted Subset Selection linear system $A \mathbf{p} = \mathbf{y}$ equivalence for
$2 \le k < d$ (`usenix.tex:736-737`, `1250-1263`): solving the $\frac{d(d-1)}{2}$ strict
upper-triangular equations with $\mathbf{p} \ge 0$ is equivalent to forming a valid
$\varepsilon$-LDP OSC mechanism. -/
theorem wssPairSystem_iff_osc {d m k : ℕ} {ε : ℝ}
    {S : Matrix (Fin m) (Fin d) ℝ} {p : Fin m → ℝ}
    (hd : 2 ≤ d) (hk2 : 2 ≤ k) (hkd : k < d) (hε : 0 < ε) (hp_nn : ∀ o, 0 ≤ p o)
    (hS_bin : ∀ o x, S o x = 0 ∨ S o x = 1) (hS_row : ∀ o, ∑ x : Fin d, S o x = (k : ℝ)) :
    let P := Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d)
    (IsDiscreteMarkovKernel (kernelOfMatrix P) ∧
        Nonempty (OSCMechanism P ε k (oscSelfProb d ε k) (oscCrossProb d ε k))) ↔
      ∀ q : UpperPair d, ∑ o : Fin m, p o * S o q.1.1 * S o q.1.2 =
        ((k : ℝ) * ((k : ℝ) - 1)) /
          (((d : ℝ) - 1) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) := by
  intro P
  have hiff := wssLinearSystem_iff_osc hd (by omega) hkd hε hp_nn hS_bin hS_row
  refine ⟨fun h ↦ (hiff.mp h).2.2, fun hpair ↦ ?_⟩
  obtain ⟨hcol, hbase⟩ := wss_offDiag_implies_col_and_baseSum hd hk2 hε hS_bin hS_row hpair
  exact hiff.mpr ⟨hcol, hbase, hpair⟩

/-- Normalized probability-simplex Weighted Subset Selection equivalence for $2 \le k < d$
(`usenix.tex:1236-1263`): scaling $\mathbf{p} = \frac{d}{k(e^\varepsilon - 1) + d} \mathbf{w}$,
a nonnegative weight vector $\mathbf{w} \ge 0$ yields a valid $\varepsilon$-LDP OSC mechanism iff
$\sum_o w_o = 1$ and $\sum_o w_o S_{o, i} S_{o, j} = \frac{k(k-1)}{d(d-1)}$ for all $i < j$. -/
theorem wssPairSystem_simplex_iff_osc {d m k : ℕ} {ε : ℝ}
    {S : Matrix (Fin m) (Fin d) ℝ} {w : Fin m → ℝ}
    (hd : 2 ≤ d) (hk2 : 2 ≤ k) (hkd : k < d) (hε : 0 < ε) (hw_nn : ∀ o, 0 ≤ w o)
    (hS_bin : ∀ o x, S o x = 0 ∨ S o x = 1) (hS_row : ∀ o, ∑ x : Fin d, S o x = (k : ℝ)) :
    let scale := (d : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))
    let p := fun o ↦ scale * w o
    let P := Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d)
    (IsDiscreteMarkovKernel (kernelOfMatrix P) ∧
        Nonempty (OSCMechanism P ε k (oscSelfProb d ε k) (oscCrossProb d ε k))) ↔
      (∑ o : Fin m, w o = 1 ∧
        ∀ q : UpperPair d, ∑ o : Fin m, w o * S o q.1.1 * S o q.1.2 =
          ((k : ℝ) * ((k : ℝ) - 1)) / ((d : ℝ) * ((d : ℝ) - 1))) := by
  intro scale p P
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_pos : 0 < (k : ℝ) * (Real.exp ε - 1) + (d : ℝ) := by positivity
  have hscale_pos : 0 < scale := div_pos hd_pos hden_pos
  have hp_nn : ∀ o, 0 ≤ p o := fun o ↦ mul_nonneg hscale_pos.le (hw_nn o)
  have hpair_iff :
      (∀ q : UpperPair d, ∑ o : Fin m, p o * S o q.1.1 * S o q.1.2 =
        ((k : ℝ) * ((k : ℝ) - 1)) / (((d : ℝ) - 1) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ)))) ↔
      (∀ q : UpperPair d, ∑ o : Fin m, w o * S o q.1.1 * S o q.1.2 =
        ((k : ℝ) * ((k : ℝ) - 1)) / ((d : ℝ) * ((d : ℝ) - 1))) := by
    refine forall_congr' fun q ↦ ?_
    have hlhs : ∑ o : Fin m, p o * S o q.1.1 * S o q.1.2 =
        scale * ∑ o : Fin m, w o * S o q.1.1 * S o q.1.2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun o _ ↦ by dsimp only [p]; ring
    have hrhs : ((k : ℝ) * ((k : ℝ) - 1)) /
          (((d : ℝ) - 1) * ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) =
        scale * (((k : ℝ) * ((k : ℝ) - 1)) / ((d : ℝ) * ((d : ℝ) - 1))) := by
      dsimp only [scale]; field_simp [hd_pos.ne', hd1_pos.ne', hden_pos.ne']
    rw [hlhs, hrhs]; exact mul_right_inj' hscale_pos.ne'
  have hmain := wssPairSystem_iff_osc hd hk2 hkd hε hp_nn hS_bin hS_row
  constructor
  · intro h
    have hpair_p := hmain.mp h
    have hsum_p := (wss_offDiag_implies_col_and_baseSum hd hk2 hε hS_bin hS_row hpair_p).2
    have hsum_w : ∑ o : Fin m, w o = 1 := mul_left_cancel₀ hscale_pos.ne' (by
      calc scale * ∑ o : Fin m, w o = ∑ o : Fin m, p o := Finset.mul_sum _ _ _
        _ = scale * 1 := by rw [hsum_p, mul_one])
    exact ⟨hsum_w, hpair_iff.mp hpair_p⟩
  · intro h
    exact hmain.mpr (hpair_iff.mpr h.2)

end WeightedSubsetSelection

section CommunicationCostUpperBound

/-- For any prior PMF $\rho$ on $\mathrm{Fin}\,m$, the base-$2$ Shannon entropy is bounded by
$\log_2 m$ (`usenix.tex:653`). -/
lemma pmfEntropyBase_two_le_log_card {m : ℕ} (ρ : PMF (Fin m)) :
    InformationTheory.pmfEntropyBase 2 ρ ≤ Real.log (m : ℝ) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle := InformationTheory.pmfRenyiEntropy_le_log_card (1 : ℝ≥0∞) ρ
  rw [pmfRenyiEntropy_one,
    InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase (D := 2) (by decide) ρ,
    Fintype.card_fin] at hle
  exact (le_div_iff₀' hlog2_pos).mpr
    ((ENNReal.ofReal_le_ofReal_iff (Real.log_natCast_nonneg m)).mp hle)

/-- Existence of a binary prefix-free source code on $\mathrm{Fin}\,m$ with every codeword of
length $\le \lceil \log_2 M \rceil$ whenever $1 \le m \le M$. -/
lemma exists_isPrefixFreeCode_length_le_ceil_log2 {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    ∃ c : Fin m → List Bool, InformationTheory.IsPrefixFreeCode c ∧
      ∀ o : Fin m, (c o).length ≤ ⌈Real.log (M : ℝ) / Real.log 2⌉₊ := by
  let L : ℕ := ⌈Real.log (M : ℝ) / Real.log 2⌉₊
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ L := (Real.log_le_log_iff hM_pos (by positivity)).mp (by
    rw [Real.log_pow]; exact (div_le_iff₀ hlog2_pos).mp (Nat.le_ceil _))
  have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ L := (Nat.cast_le (α := ℝ).mpr hmM).trans hM_le_pow
  have hKraft : ∑ _o : Fin m, (1 / (Fintype.card Bool : ℝ)) ^ L ≤ 1 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat,
      one_div, inv_pow, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hm_le_pow (by positivity)
  obtain ⟨c, hpf, hlen⟩ :=
    InformationTheory.exists_isPrefixFreeCode_of_sum_le_one (X := Fin m) (A := Bool)
      (fun _ ↦ L) hKraft
  exact ⟨c, hpf, fun o ↦ (hlen o).le⟩

private noncomputable def wssPairVec (d k : ℕ) (o : Fin (Nat.choose d k)) : UpperPair d → ℝ :=
  fun q ↦ subsetSelectionSupport d k o q.1.1 * subsetSelectionSupport d k o q.1.2

private noncomputable def wssPairTarget (d k : ℕ) : UpperPair d → ℝ :=
  fun _ ↦ ((k : ℝ) * ((k : ℝ) - 1)) / ((d : ℝ) * ((d : ℝ) - 1))

private lemma wssPairTarget_mem_convexHull {d k : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k < d) :
    wssPairTarget d k ∈ convexHull ℝ (Set.range (wssPairVec d k)) := by
  have hch_pos : (0 : ℝ) < (Nat.choose d k : ℝ) := by exact_mod_cast Nat.choose_pos hkd.le
  let w₀ : Fin (Nat.choose d k) → ℝ := fun _ ↦ 1 / (Nat.choose d k : ℝ)
  have hw₀_sum : ∑ o : Fin (Nat.choose d k), w₀ o = 1 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div, mul_inv_cancel₀ hch_pos.ne']
  have hmem : (Finset.univ : Finset (Fin (Nat.choose d k))).centerMass w₀ (wssPairVec d k) ∈
      convexHull ℝ (Set.range (wssPairVec d k)) :=
    (Finset.univ : Finset (Fin (Nat.choose d k))).centerMass_mem_convexHull
      (fun _ _ ↦ by positivity) (by simp [hw₀_sum]) (fun o _ ↦ Set.mem_range_self o)
  have hcenter :
      (Finset.univ : Finset (Fin (Nat.choose d k))).centerMass w₀ (wssPairVec d k) =
        wssPairTarget d k := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw₀_sum]; ext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wssPairVec, wssPairTarget]
    rw [← Finset.mul_sum, sum_subsetSelectionSupport_pair hd hk1 hkd.le (Fin.ne_of_lt q.2)]
    field_simp [hch_pos.ne']
  rwa [← hcenter]

private lemma exists_sparse_osc_two_le_k {d k : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hk2 : 2 ≤ k)
    (hkd : k < d) (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Matrix (Fin m) (Fin d) ℝ),
      1 ≤ m ∧ m ≤ d * (d - 1) / 2 + 1 ∧
        IsLDPMechanism (kernelOfMatrix P) ε ∧
        Nonempty (OSCMechanism P ε k (oscSelfProb d ε k) (oscCrossProb d ε k)) := by
  obtain ⟨ι, _, z, w, hz_sub, haff, hw_pos, hw_sum, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull (wssPairTarget_mem_convexHull hd (by omega) hkd)
  have hcard_le : Fintype.card ι ≤ d * (d - 1) / 2 + 1 := by
    have h1 := haff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
        Module.finrank ℝ (UpperPair d → ℝ) := Submodule.finrank_le _
    rw [Module.finrank_fintype_fun_eq_card, card_upperPair] at h2; omega
  have hm_pos : 1 ≤ Fintype.card ι := by
    by_contra hm0; have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega); simp at hw_sum
  let m : ℕ := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  have hidx_ex : ∀ o : Fin m, ∃ j : Fin (Nat.choose d k), wssPairVec d k j = z (e o) := fun o ↦
    hz_sub (Set.mem_range_self (e o))
  let idx : Fin m → Fin (Nat.choose d k) := fun o ↦ Classical.choose (hidx_ex o)
  let S : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun o x ↦ subsetSelectionSupport d k (idx o) x
  let w' : Fin m → ℝ := fun o ↦ w (e o)
  let p : Fin m → ℝ := fun o ↦ ((d : ℝ) / ((k : ℝ) * (Real.exp ε - 1) + (d : ℝ))) * w' o
  let P : Matrix (Fin m) (Fin d) ℝ := Matrix.diagonal p * ((Real.exp ε - 1) • S + allOnesMat m d)
  have hS_bin : ∀ o x, S o x = 0 ∨ S o x = 1 :=
    fun o x ↦ subsetSelectionSupport_binary d k (idx o) x
  have hS_row : ∀ o, ∑ x : Fin d, S o x = (k : ℝ) :=
    fun o ↦ sum_subsetSelectionSupport_row d k (idx o)
  have hpair_w' : ∀ q : UpperPair d, ∑ o : Fin m, w' o * S o q.1.1 * S o q.1.2 =
      ((k : ℝ) * ((k : ℝ) - 1)) / ((d : ℝ) * ((d : ℝ) - 1)) := fun q ↦ by
    have hq := congr_fun hw_eq q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wssPairTarget] at hq
    rw [← hq, ← e.sum_comp (fun i ↦ w i * z i q)]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    have hoq := congr_fun (Classical.choose_spec (hidx_ex o)) q
    change w (e o) * subsetSelectionSupport d k (idx o) q.1.1 *
        subsetSelectionSupport d k (idx o) q.1.2 = w (e o) * z (e o) q
    rw [← hoq, wssPairVec]; ring
  obtain ⟨hP, ⟨osc⟩⟩ := (wssPairSystem_simplex_iff_osc hd hk2 hkd hε
    (fun o ↦ (hw_pos (e o)).le) hS_bin hS_row).mpr ⟨(e.sum_comp w).trans hw_sum, hpair_w'⟩
  exact ⟨m, P, hm_pos, hcard_le,
    osc.toExtremal.isLDPMechanism (fun x ↦ by simpa using hP.sum_eq_one x) hε.le, ⟨osc⟩⟩

/-- Theorem (`thm:communication_cost_ub`, `usenix.tex:655-661`, Appendix C
`usenix.tex:1232-1267`): For every $d \ge 2$, $\varepsilon > 0$, and $1 \le k < d$, there exists
an $\varepsilon$-LDP Optimal Symmetric Configuration with $1 \le m \le \frac{d(d-1)}{2} + 1$
outputs, logarithmic alphabet cost at most $\log_2(\frac{d(d-1)}{2} + 1)$, prior Shannon entropy
at most $\log_2(\frac{d(d-1)}{2} + 1)$ for every response prior $\rho$, and a binary prefix-free
code of worst-case codeword length at most $\lceil \log_2(\frac{d(d-1)}{2} + 1) \rceil$. -/
theorem communication_cost_ub {d k : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k < d)
    (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Matrix (Fin m) (Fin d) ℝ),
      1 ≤ m ∧ m ≤ d * (d - 1) / 2 + 1 ∧
        IsLDPMechanism (kernelOfMatrix P) ε ∧
        Nonempty (OSCMechanism P ε k (oscSelfProb d ε k) (oscCrossProb d ε k)) ∧
        Real.log (m : ℝ) / Real.log 2 ≤
          Real.log ((d * (d - 1) / 2 + 1 : ℕ) : ℝ) / Real.log 2 ∧
        (∀ ρ : PMF (Fin m),
          InformationTheory.pmfEntropyBase 2 ρ ≤ Real.log (m : ℝ) / Real.log 2 ∧
            InformationTheory.pmfEntropyBase 2 ρ ≤
              Real.log ((d * (d - 1) / 2 + 1 : ℕ) : ℝ) / Real.log 2) ∧
        (∃ c : Fin m → List Bool, InformationTheory.IsPrefixFreeCode c ∧
          ∀ o : Fin m, (c o).length ≤
            ⌈Real.log ((d * (d - 1) / 2 + 1 : ℕ) : ℝ) / Real.log 2⌉₊) := by
  have hexists : ∃ (m : ℕ) (P : Matrix (Fin m) (Fin d) ℝ),
      1 ≤ m ∧ m ≤ d * (d - 1) / 2 + 1 ∧
        IsLDPMechanism (kernelOfMatrix P) ε ∧
        Nonempty (OSCMechanism P ε k (oscSelfProb d ε k) (oscCrossProb d ε k)) := by
    rcases eq_or_lt_of_le hk1 with rfl | hk1_lt
    · refine ⟨Nat.choose d 1, subsetSelectionMatrix d ε 1, ?_, ?_,
        subsetSelection_isLDPMechanism (by omega) hkd.le hε.le,
        ⟨subsetSelectionOSCMechanism hd (by omega) hkd hε⟩⟩
      · rw [Nat.choose_one_right]; omega
      · rw [Nat.choose_one_right]
        have h2 : 2 * (d - 1) ≤ d * (d - 1) := Nat.mul_le_mul_right (d - 1) hd
        have hdiv : d - 1 ≤ d * (d - 1) / 2 :=
          (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
        omega
    · exact exists_sparse_osc_two_le_k hd hk1_lt hkd hε
  obtain ⟨m, P, hm1, hm_le, hldp, hosc⟩ := hexists
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_le : Real.log (m : ℝ) / Real.log 2 ≤
      Real.log ((d * (d - 1) / 2 + 1 : ℕ) : ℝ) / Real.log 2 :=
    div_le_div_of_nonneg_right
      (Real.log_le_log hm_pos (by exact_mod_cast hm_le)) hlog2_pos.le
  refine ⟨m, P, hm1, hm_le, hldp, hosc, hlog_le, fun ρ ↦ ?_,
    exists_isPrefixFreeCode_length_le_ceil_log2 hm1 hm_le⟩
  have hent := pmfEntropyBase_two_le_log_card ρ
  exact ⟨hent, hent.trans hlog_le⟩

/-- Precision-and-communication corollary of `thm:communication_cost_ub`: the sparse OSC mechanism
with $1 \le m \le \frac{d(d-1)}{2} + 1$ outputs realizes the exact OSC worst-case frequency and
distribution $L_2$ risks (`oscFreqL2Loss` and `oscFreqL2Loss + (1 - 1/d)/n`). -/
theorem communication_cost_ub_l2 {d k n : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkd : k < d) (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Matrix (Fin m) (Fin d) ℝ)
        (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
        (osc : OSCMechanism P ε k (oscSelfProb d ε k) (oscCrossProb d ε k)),
      1 ≤ m ∧ m ≤ d * (d - 1) / 2 + 1 ∧
        IsLDPMechanism (kernelOfMatrix P) ε ∧
        worstFreqL2Loss (n := n) hP
          (linearEstimator (symReconMatrix osc.toSymmetric.supportMat
            (oscSelfProb d ε k) (oscCrossProb d ε k))) = oscFreqL2Loss d n ε k ∧
        worstDistL2Loss (n := n) hP
          (linearEstimator (symReconMatrix osc.toSymmetric.supportMat
            (oscSelfProb d ε k) (oscCrossProb d ε k))) =
          oscFreqL2Loss d n ε k + (1 - 1 / (d : ℝ)) / (n : ℝ) := by
  obtain ⟨m, P, hm1, hm_le, hldp, ⟨osc⟩, _⟩ := communication_cost_ub hd hk1 hkd hε
  have hP : IsDiscreteMarkovKernel (kernelOfMatrix P) := (isLDPMechanism_iff.mp hldp).1
  exact ⟨m, P, hP, osc, hm1, hm_le, hldp,
    (osc.worstFreqL2Loss_eq hd hn hε hk1 hkd hP).2,
    (osc.worstDistL2Loss_eq hd hn hε hk1 hkd hP).2⟩

end CommunicationCostUpperBound

end Papers.arxiv_2603_11523
