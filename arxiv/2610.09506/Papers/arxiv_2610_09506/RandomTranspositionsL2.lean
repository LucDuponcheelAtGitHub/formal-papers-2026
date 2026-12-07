module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.MarkovSpectral
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import PaperLib.RepresentationTheory.Character.GroupFourier
import PaperLib.RepresentationTheory.SymmetricGroup.RandomTranspositions
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Continuous-Time $\ell^2$ Mixing of Random Transpositions on the Symmetric Group

This module formalizes the pure random-transpositions Markov kernel $\mathbf{Q}$ on the symmetric
group $\mathfrak{S}_S = \mathrm{Equiv.Perm}(S)$ (`|S| = N \ge 2`), its continuous-time heat-kernel
law $\mu_t = e^{t(\mathbf{Q} - \mathbf{I})}(\iota, \cdot)$, and the Diaconis–Saloff-Coste $\ell^2$
bound from Section 5 of `v4.tex` (`arXiv:2610.09506`):
for all $N \ge 2$ and $t \ge N \log N$,
$$\left\|\frac{\mu_t}{\pi_{\mathfrak{S}}} - \mathbf{1}\right\|_{\pi_{\mathfrak{S}}}^2 \le 1.$$

## Main declarations

- `Papers.arxiv_2610_09506.pureTranspositionDist`,
  `Papers.arxiv_2610_09506.pureTranspositionKernel`,
  `Papers.arxiv_2610_09506.permUniformProb`,
  `Papers.arxiv_2610_09506.pureTranspositionHeatLaw`.
- `Papers.arxiv_2610_09506.random_transposition_l2`,
  `Papers.arxiv_2610_09506.random_transposition_l2_fin`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{thm:random-transposition-l2}`: `pureTranspositionKernel`, `pureTranspositionHeatLaw`,
    `random_transposition_l2`, `random_transposition_l2_fin`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat Matrix Topology
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Pure Random-Transpositions Kernel and Heat-Kernel Law on `Equiv.Perm S` -/

section PermKernelDefs

/-- Uniform probability distribution $\pi_{\mathfrak{S}}$ on $\mathrm{Equiv.Perm}(S)$. -/
noncomputable def permUniformProb (S : Type*) [Fintype S] [DecidableEq S] :
    Equiv.Perm S → ℝ :=
  fun _ ↦ 1 / (Fintype.card (Equiv.Perm S) : ℝ)

lemma permUniformProb_def (S : Type*) [Fintype S] [DecidableEq S] (σ : Equiv.Perm S) :
    permUniformProb S σ = 1 / (Fintype.card (Equiv.Perm S) : ℝ) := by
  unfold permUniformProb; rfl

theorem isProbDist_permUniformProb (S : Type*) [Fintype S] [DecidableEq S] :
    IsProbDist (permUniformProb S) := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [permUniformProb_def]; positivity
  · simp only [permUniformProb_def]
    rw [sum_const, card_univ, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Pure random-transpositions step distribution on $\mathrm{Equiv.Perm}(S)$, choosing an ordered
pair of distinct elements $(a, b)$ uniformly among the $N(N - 1) = 2 \binom{N}{2}$ ordered pairs
and applying the transposition $(a\, b)$. -/
noncomputable def pureTranspositionDist (S : Type*) [Fintype S] [DecidableEq S]
    (θ : Equiv.Perm S) : ℝ :=
  (1 / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1))) *
    ∑ a : S, ∑ b ∈ univ.erase a, if θ = Equiv.swap a b then 1 else 0

lemma pureTranspositionDist_def (S : Type*) [Fintype S] [DecidableEq S] (θ : Equiv.Perm S) :
    pureTranspositionDist S θ =
      (1 / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1))) *
        ∑ a : S, ∑ b ∈ univ.erase a, if θ = Equiv.swap a b then 1 else 0 := by
  unfold pureTranspositionDist; rfl

/-- Evaluation of `pureTranspositionDist S` at any transposition $(x\, y)$ with $x \ne y$ ($N \ge
2$): equal to $1 / \binom{N}{2} = 2 / (N(N - 1))$. -/
theorem pureTranspositionDist_swap {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S) {x y : S} (hxy : x ≠ y) :
    pureTranspositionDist S (Equiv.swap x y) =
      1 / (Nat.choose (Fintype.card S) 2 : ℝ) := by
  set N := Fintype.card S
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN1_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hS
    linarith
  have hch : 2 * (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    have hnat : 2 * Nat.choose N 2 = N * (N - 1) := by
      have hd := Nat.descFactorial_eq_factorial_mul_choose N 2
      simp [Nat.descFactorial_succ] at hd; linarith
    have hc1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hc1]; exact_mod_cast hnat
  -- Count ordered distinct pairs (a, b) with swap x y = swap a b: only (x, y) and (y, x)
  have hinner : ∀ a : S,
      (∑ b ∈ univ.erase a, if Equiv.swap x y = Equiv.swap a b then (1 : ℝ) else 0) =
        if a = x ∨ a = y then 1 else 0 := fun a ↦ by
    by_cases hax : a = x
    · subst hax
      rw [sum_eq_single y]
      · simp
      · intro b hb hby
        have hba : b ≠ a := (mem_erase.mp hb).1
        have hneq : Equiv.swap a y ≠ Equiv.swap a b := fun h ↦ by
          have := Equiv.Perm.ext_iff.mp h a
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left] at this
          exact hby this.symm
        simp [hneq]
      · intro hy; exact absurd (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩) hy
    by_cases hay : a = y
    · subst hay
      rw [sum_eq_single x]
      · simp [Equiv.swap_comm]
      · intro b hb hbx
        have hba : b ≠ a := (mem_erase.mp hb).1
        have hneq : Equiv.swap x a ≠ Equiv.swap a b := fun h ↦ by
          have := Equiv.Perm.ext_iff.mp h a
          rw [Equiv.swap_apply_right, Equiv.swap_apply_left] at this
          exact hbx this.symm
        simp [hneq]
      · intro hx; exact absurd (mem_erase.mpr ⟨hxy, mem_univ x⟩) hx
    · simp only [hax, hay, or_self, ↓reduceIte]
      refine sum_eq_zero fun b hb ↦ ?_
      have hba : b ≠ a := (mem_erase.mp hb).1
      have hneq : Equiv.swap x y ≠ Equiv.swap a b := fun h ↦ by
        have := Equiv.Perm.ext_iff.mp h a
        rw [Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_left] at this
        exact hba this.symm
      simp [hneq]
  have houter : (∑ a : S, if a = x ∨ a = y then (1 : ℝ) else 0) = 2 := by
    have hfilt : univ.filter (fun a : S ↦ a = x ∨ a = y) = {x, y} := by
      ext a; simp
    rw [← sum_filter, hfilt, sum_const, card_pair hxy, nsmul_eq_mul]; ring
  rw [pureTranspositionDist_def, sum_congr rfl fun a _ ↦ hinner a, houter, ← hch]
  have hch_pos : 0 < (Nat.choose N 2 : ℝ) := by linarith [mul_pos hN_pos hN1_pos]
  field_simp [hch_pos.ne']

lemma sum_pureTranspositionDist_mul {R : Type*} [Field R]
    {S : Type*} [Fintype S] [DecidableEq S]
    (f : Equiv.Perm S → R) :
    (∑ θ : Equiv.Perm S,
      ((1 : R) / ((Fintype.card S : R) * ((Fintype.card S : R) - 1))) *
        (∑ a : S, ∑ b ∈ univ.erase a, if θ = Equiv.swap a b then (1 : R) else 0) * f θ) =
      ((1 : R) / ((Fintype.card S : R) * ((Fintype.card S : R) - 1))) *
        ∑ a : S, ∑ b ∈ univ.erase a, f (Equiv.swap a b) := by
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  have hdist : ∀ θ : Equiv.Perm S,
      (∑ a : S, ∑ b ∈ univ.erase a, if θ = Equiv.swap a b then (1 : R) else 0) * f θ =
        ∑ a : S, ∑ b ∈ univ.erase a, (if θ = Equiv.swap a b then (1 : R) else 0) * f θ :=
    fun θ ↦ by simp only [sum_mul]
  simp_rw [hdist]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sum_eq_single (Equiv.swap a b)]
  · simp
  · intro θ _ hne; simp [hne]
  · intro h; exact absurd (mem_univ _) h

theorem isProbDist_pureTranspositionDist {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S) :
    IsProbDist (pureTranspositionDist S) := by
  set N := Fintype.card S
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN1_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hS
    linarith
  refine ⟨fun θ ↦ ?_, ?_⟩
  · rw [pureTranspositionDist_def]
    refine mul_nonneg (by positivity)
      (sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ by split_ifs <;> norm_num)
  · have h := sum_pureTranspositionDist_mul (R := ℝ) (S := S) (fun _ ↦ 1)
    simp only [pureTranspositionDist_def]
    have h1 : ∑ θ : Equiv.Perm S,
        (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ a : S, ∑ b ∈ univ.erase a, if θ = Equiv.swap a b then (1 : ℝ) else 0) =
        (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
          ∑ a : S, ∑ b ∈ univ.erase a, (1 : ℝ) := by
      simpa only [mul_one] using h
    rw [h1]
    have hsum : (∑ a : S, ∑ b ∈ univ.erase a, (1 : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) := by
      have ha_sum : ∀ a : S, (∑ b ∈ univ.erase a, (1 : ℝ)) = (N : ℝ) - 1 := fun a ↦ by
        rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, nsmul_eq_mul, mul_one,
          Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [sum_congr rfl fun a _ ↦ ha_sum a, sum_const, card_univ, nsmul_eq_mul]
    rw [hsum, one_div_mul_cancel (mul_ne_zero hN_pos.ne' hN1_pos.ne')]

theorem pureTranspositionDist_inv {S : Type*} [Fintype S] [DecidableEq S] (θ : Equiv.Perm S) :
    pureTranspositionDist S θ⁻¹ = pureTranspositionDist S θ := by
  simp only [pureTranspositionDist_def]
  congr 1; refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have hiff : θ⁻¹ = Equiv.swap a b ↔ θ = Equiv.swap a b :=
    ⟨fun h ↦ by simpa using congrArg Inv.inv h, fun h ↦ by simp [h]⟩
  simp [hiff]

theorem pureTranspositionDist_conj {S : Type*} [Fintype S] [DecidableEq S]
    (θ τ : Equiv.Perm S) :
    pureTranspositionDist S (τ * θ * τ⁻¹) = pureTranspositionDist S θ := by
  simp only [pureTranspositionDist_def]
  congr 1
  have hconj_swap : ∀ a b : S,
      τ * θ * τ⁻¹ = Equiv.swap (τ a) (τ b) ↔ θ = Equiv.swap a b := fun a b ↦ by
    have hsw : τ⁻¹ * Equiv.swap (τ a) (τ b) * τ = Equiv.swap a b := by
      ext x
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def]
      by_cases hxa : x = a
      · subst hxa; simp
      by_cases hxb : x = b
      · subst hxb; simp
      rw [Equiv.swap_apply_of_ne_of_ne (τ.injective.ne hxa) (τ.injective.ne hxb),
        Equiv.swap_apply_of_ne_of_ne hxa hxb, τ.symm_apply_apply]
    exact ⟨fun h ↦ by rw [← hsw]; simp [← h, mul_assoc],
      fun h ↦ by rw [h, ← hsw]; group⟩
  refine (Fintype.sum_equiv τ _ _ fun a ↦ ?_).symm
  have herase : univ.erase (τ a) = (univ.erase a).map τ.toEmbedding := by
    ext x; simp only [mem_erase, mem_univ, and_true, mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun hx ↦ ⟨τ.symm x, fun h ↦ hx (by rw [← h, τ.apply_symm_apply]),
        τ.apply_symm_apply x⟩,
      fun ⟨y, hya, hyx⟩ ↦ hyx ▸ τ.injective.ne hya⟩
  rw [herase, sum_map]
  exact sum_congr rfl fun b _ ↦ by simp [hconj_swap a b]

/-- Pure random-transpositions Markov kernel $\mathbf{Q}(\sigma, \psi) =
\nu_{\mathrm{pure}}(\sigma^{-1} \psi)$ on $\mathrm{Equiv.Perm}(S)$. -/
noncomputable def pureTranspositionKernel (S : Type*) [Fintype S] [DecidableEq S] :
    Matrix (Equiv.Perm S) (Equiv.Perm S) ℝ :=
  Matrix.of fun σ ψ ↦ pureTranspositionDist S (σ⁻¹ * ψ)

@[simp]
lemma pureTranspositionKernel_apply (S : Type*) [Fintype S] [DecidableEq S]
    (σ ψ : Equiv.Perm S) :
    pureTranspositionKernel S σ ψ = pureTranspositionDist S (σ⁻¹ * ψ) := by
  unfold pureTranspositionKernel; rfl

theorem isStochasticMatrix_pureTranspositionKernel {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S) :
    IsStochasticMatrix (pureTranspositionKernel S) := by
  have hp := isProbDist_pureTranspositionDist hS
  refine ⟨fun σ ψ ↦ hp.nonneg _, fun σ ↦ ?_⟩
  simp only [pureTranspositionKernel_apply]
  exact (Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ fun _ ↦ rfl).trans hp.sum_eq_one

/-- Continuous-time pure random-transpositions law $\mu_t(\sigma) =
e^{t(\mathbf{Q} - \mathbf{I})}(\iota, \sigma)$ started from the identity permutation. -/
noncomputable def pureTranspositionHeatLaw (S : Type*) [Fintype S] [DecidableEq S]
    (t : ℝ) (σ : Equiv.Perm S) : ℝ :=
  NormedSpace.exp (t • (pureTranspositionKernel S - 1)) 1 σ

lemma pureTranspositionHeatLaw_def (S : Type*) [Fintype S] [DecidableEq S]
    (t : ℝ) (σ : Equiv.Perm S) :
    pureTranspositionHeatLaw S t σ =
      NormedSpace.exp (t • (pureTranspositionKernel S - 1)) 1 σ := by
  unfold pureTranspositionHeatLaw; rfl

end PermKernelDefs

/-! ### 2. Specht Dimension Sum Bound and Continuous-Time Plancherel Proof on `Fin N` -/

section SpechtRowSlice
open TauCeti

private lemma rowLen_zero_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  rw [μ.rowLen_eq_card (i := 0)]
  exact card_le_card fun c hc ↦ (YoungDiagram.mem_cells c).mpr (μ.mem_row_iff.mp hc).1

private lemma rowLen_zero_lt_of_ne_indiscrete {n : ℕ} {lam : n.Partition}
    (hne : lam ≠ Nat.Partition.indiscrete n) :
    (YoungDiagram.ofPartition lam).rowLen 0 < n := by
  have hle : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n :=
    (rowLen_zero_le_card _).trans_eq (YoungDiagram.card_ofPartition lam)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso; apply hne; apply YoungDiagram.ofPartition_injective
    have hcard : (YoungDiagram.ofPartition lam).card = n := YoungDiagram.card_ofPartition lam
    have hcol1 : (YoungDiagram.ofPartition lam).colLen 0 ≤ 1 := by
      by_contra hgt
      have hsub : (YoungDiagram.ofPartition lam).row 0 ⊂ (YoungDiagram.ofPartition lam).cells := by
        rw [ssubset_iff_of_subset fun c hc ↦
          (YoungDiagram.mem_cells c).mpr ((YoungDiagram.mem_row_iff.mp hc).1)]
        exact ⟨(1, 0),
          (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr (by omega)),
          fun h ↦ by have := (YoungDiagram.mem_row_iff.mp h).2; omega⟩
      have hlt := card_lt_card hsub
      rw [← YoungDiagram.rowLen_eq_card, heq] at hlt; exact lt_irrefl n (hlt.trans_eq hcard)
    exact (YoungDiagram.eq_rectangle_of_card_eq_of_rowLen_le_of_colLen_le
        (by rw [hcard, one_mul]) heq.le hcol1).trans
      (YoungDiagram.eq_rectangle_of_card_eq_of_rowLen_le_of_colLen_le
        (by rw [YoungDiagram.card_ofPartition, one_mul])
        ((rowLen_zero_le_card _).trans_eq (YoungDiagram.card_ofPartition _))
        (YoungDiagram.colLen_ofPartition_indiscrete_le_one n)).symm

private def eraseFirstRow (μ : YoungDiagram) : YoungDiagram where
  cells := (μ.cells.filter fun c ↦ 0 < c.1).image fun c ↦ (c.1 - 1, c.2)
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hle hmem
    simp only [coe_image, Set.mem_image, mem_coe, mem_filter,
      YoungDiagram.mem_cells] at hmem ⊢
    rcases hmem with ⟨⟨a, b⟩, ⟨hab, ha⟩, hpair⟩
    have ha' : a - 1 = i₁ := (Prod.mk.inj hpair).1
    have hb' : b = j₁ := (Prod.mk.inj hpair).2
    have hle1 : i₂ ≤ i₁ := hle.1; have hle2 : j₂ ≤ j₁ := hle.2
    exact ⟨(i₂ + 1, j₂),
      ⟨μ.up_left_mem (by omega) (by omega) hab, Nat.succ_pos i₂⟩, by simp⟩

private lemma mem_eraseFirstRow_iff (μ : YoungDiagram) (c : ℕ × ℕ) :
    c ∈ eraseFirstRow μ ↔ (c.1 + 1, c.2) ∈ μ := by
  simp only [← YoungDiagram.mem_cells, eraseFirstRow, mem_image, mem_filter]
  exact ⟨fun ⟨⟨a, b⟩, ⟨hab, ha⟩, hpair⟩ ↦ by
      have ha' : a - 1 = c.1 := (Prod.mk.inj hpair).1
      have hb' : b = c.2 := (Prod.mk.inj hpair).2
      rw [show c.1 + 1 = a by omega, ← hb']; exact hab,
    fun hc ↦ ⟨(c.1 + 1, c.2), ⟨hc, Nat.succ_pos c.1⟩, by simp⟩⟩

private lemma card_eraseFirstRow (μ : YoungDiagram) :
    (eraseFirstRow μ).card + μ.rowLen 0 = μ.card := by
  have hpart : μ.cells = μ.row 0 ∪ (μ.cells.filter fun c ↦ 0 < c.1) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, mem_union, YoungDiagram.mem_row_iff, mem_filter]
    exact ⟨fun h ↦ by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        exacts [Or.inl ⟨h, rfl⟩, Or.inr ⟨h, hi⟩],
      fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdisj : Disjoint (μ.row 0) (μ.cells.filter fun c ↦ 0 < c.1) :=
    disjoint_left.mpr fun ⟨i, _⟩ h1 h2 ↦ by
      have := (YoungDiagram.mem_row_iff.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hcard_er : (eraseFirstRow μ).card = (μ.cells.filter fun c ↦ 0 < c.1).card :=
    card_image_of_injOn fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦
      Prod.ext (by
        have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2
        have := (Prod.mk.inj heq).1; omega) (Prod.mk.inj heq).2
  have hcard_tot : μ.card = (μ.row 0).card + (μ.cells.filter fun c ↦ 0 < c.1).card := by
    change μ.cells.card = _; conv_lhs => rw [hpart]; exact card_union_of_disjoint hdisj
  rw [hcard_er, hcard_tot, ← μ.rowLen_eq_card]; omega

private lemma standardCount_le_choose_mul_eraseFirstRow (μ : YoungDiagram) :
    standardCount μ ≤ μ.card.choose (μ.rowLen 0) * standardCount (eraseFirstRow μ) := by
  have hkm := card_eraseFirstRow μ
  have hrow0 : (μ.rowLen 0)! ≤ ∏ c ∈ μ.row 0, μ.hookLength c := by
    have hbij : ∏ c ∈ μ.row 0, μ.hookLength c =
        ∏ j ∈ range (μ.rowLen 0), μ.hookLength (0, j) :=
      (prod_bij (fun j _ ↦ (0, j))
        (fun j hj ↦ μ.mem_row_iff.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (mem_range.mp hj), rfl⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
        (fun ⟨i, j⟩ hc ↦ by
          have ⟨hm, hi⟩ := μ.mem_row_iff.mp hc; subst hi
          exact ⟨j, mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp hm), rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij, ← prod_range_add_one_eq_factorial]
    have hrev : ∏ j ∈ range (μ.rowLen 0), (j + 1) =
        ∏ j ∈ range (μ.rowLen 0), (μ.rowLen 0 - j) :=
      prod_bij (fun j _ ↦ μ.rowLen 0 - 1 - j)
        (fun j hj ↦ mem_range.mpr (by have := mem_range.mp hj; omega))
        (fun j₁ h₁ j₂ h₂ h ↦ by have := mem_range.mp h₁; have := mem_range.mp h₂; omega)
        (fun j hj ↦ ⟨μ.rowLen 0 - 1 - j, mem_range.mpr (by have := mem_range.mp hj; omega),
          by have := mem_range.mp hj; omega⟩)
        (fun j hj ↦ by have := mem_range.mp hj; omega)
    rw [hrev]
    exact prod_le_prod fun j hj ↦ by
      rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def]
      dsimp only; have := mem_range.mp hj; omega
  have hlower : ∏ c ∈ (eraseFirstRow μ).cells, (eraseFirstRow μ).hookLength c =
      ∏ c ∈ μ.cells.filter (fun c ↦ 0 < c.1), μ.hookLength c := by
    refine prod_bij (fun c _ ↦ (c.1 + 1, c.2))
      (fun c hc ↦ mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr
        ((mem_eraseFirstRow_iff μ c).mp ((YoungDiagram.mem_cells c).mp hc)), Nat.succ_pos c.1⟩)
      (fun c₁ _ c₂ _ h ↦ Prod.ext (by have := (Prod.mk.inj h).1; omega) (Prod.mk.inj h).2)
      (fun ⟨i, j⟩ hc ↦ by
        have ⟨hm, hi⟩ := mem_filter.mp hc
        exact ⟨(i - 1, j), (YoungDiagram.mem_cells _).mpr ((mem_eraseFirstRow_iff μ _).mpr
          (by simpa [Nat.sub_add_cancel hi] using (YoungDiagram.mem_cells _).mp hm)),
          Prod.ext (Nat.sub_add_cancel hi) rfl⟩)
      (fun c hc ↦ ?_)
    have hrow_eq : (eraseFirstRow μ).rowLen c.1 = μ.rowLen (c.1 + 1) := by
      have hiff : ∀ j, j < (eraseFirstRow μ).rowLen c.1 ↔ j < μ.rowLen (c.1 + 1) := fun j ↦ by
        rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_rowLen,
          mem_eraseFirstRow_iff]
      apply le_antisymm
      · by_contra hgt; exact absurd ((hiff (μ.rowLen (c.1 + 1))).mp (by omega)) (lt_irrefl _)
      · by_contra hlt
        exact absurd ((hiff ((eraseFirstRow μ).rowLen c.1)).mpr (by omega)) (lt_irrefl _)
    have hcol_eq : (eraseFirstRow μ).colLen c.2 + 1 = μ.colLen c.2 := by
      have h1 : ∀ i, i < (eraseFirstRow μ).colLen c.2 ↔ i + 1 < μ.colLen c.2 := fun i ↦ by
        rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_colLen,
          mem_eraseFirstRow_iff]
      have hmem_c : (c.1 + 1, c.2) ∈ μ :=
        (mem_eraseFirstRow_iff μ c).mp ((YoungDiagram.mem_cells c).mp hc)
      have hpos : 0 < μ.colLen c.2 :=
        lt_of_le_of_lt (Nat.zero_le (c.1 + 1)) (YoungDiagram.mem_iff_lt_colLen.mp hmem_c)
      have hle : (eraseFirstRow μ).colLen c.2 ≤ μ.colLen c.2 - 1 := by
        by_contra hgt; exact absurd ((h1 (μ.colLen c.2 - 1)).mp (by omega)) (by omega)
      have hge : μ.colLen c.2 - 1 ≤ (eraseFirstRow μ).colLen c.2 := by
        by_contra hlt
        exact absurd ((h1 ((eraseFirstRow μ).colLen c.2)).mpr (by omega)) (lt_irrefl _)
      omega
    rw [YoungDiagram.hookLength_def, YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
      YoungDiagram.armLength_def, YoungDiagram.legLength_def, YoungDiagram.legLength_def, hrow_eq]
    dsimp only; omega
  have hpart : μ.cells = μ.row 0 ∪ (μ.cells.filter fun c ↦ 0 < c.1) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, mem_union, YoungDiagram.mem_row_iff, mem_filter]
    exact ⟨fun h ↦ by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        exacts [Or.inl ⟨h, rfl⟩, Or.inr ⟨h, hi⟩],
      fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdisj : Disjoint (μ.row 0) (μ.cells.filter fun c ↦ 0 < c.1) :=
    disjoint_left.mpr fun ⟨i, _⟩ h1 h2 ↦ by
      have := (YoungDiagram.mem_row_iff.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hprod_mul : (μ.rowLen 0)! * ∏ c ∈ (eraseFirstRow μ).cells, (eraseFirstRow μ).hookLength c ≤
      ∏ c ∈ μ.cells, μ.hookLength c := by
    rw [hpart, prod_union hdisj, ← hlower]; exact Nat.mul_le_mul_right _ hrow0
  have hpos_er := YoungDiagram.prod_hookLength_pos (eraseFirstRow μ)
  have hch_eq :
      μ.card ! = μ.card.choose (μ.rowLen 0) * (μ.rowLen 0)! * (eraseFirstRow μ).card ! := by
    have := Nat.choose_mul_factorial_mul_factorial (rowLen_zero_le_card μ)
    rw [show μ.card - μ.rowLen 0 = (eraseFirstRow μ).card by omega] at this
    exact this.symm
  have hmul : standardCount μ * ((μ.rowLen 0)! * ∏ c ∈ (eraseFirstRow μ).cells,
        (eraseFirstRow μ).hookLength c) ≤
      (μ.card.choose (μ.rowLen 0) * standardCount (eraseFirstRow μ)) *
        ((μ.rowLen 0)! * ∏ c ∈ (eraseFirstRow μ).cells, (eraseFirstRow μ).hookLength c) := by
    calc _ ≤ standardCount μ * ∏ c ∈ μ.cells, μ.hookLength c := Nat.mul_le_mul_left _ hprod_mul
      _ = μ.card ! := standardCount_mul_prod_hookLength μ
      _ = μ.card.choose (μ.rowLen 0) * (μ.rowLen 0)! *
            (standardCount (eraseFirstRow μ) *
              ∏ c ∈ (eraseFirstRow μ).cells, (eraseFirstRow μ).hookLength c) := by
          rw [hch_eq, standardCount_mul_prod_hookLength]
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.factorial_pos _) hpos_er)

private lemma sum_sq_finrank_row_codim_le {n r : ℕ} (hrn : r ≤ n) :
    ∑ lam ∈ univ.filter
        (fun lam : n.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = n - r),
        (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 ≤
      (n : ℝ) ^ (2 * r) / (r ! : ℝ) := by
  set m := n - r
  let S := univ.filter fun lam : n.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = m
  have hsum_nat : ∑ lam ∈ S, (Module.finrank ℂ (spechtModuleℂ lam) : ℕ) ^ 2 ≤
      n.choose m ^ 2 * (n - m)! := by
    calc ∑ lam ∈ S, (Module.finrank ℂ (spechtModuleℂ lam) : ℕ) ^ 2
        ≤ ∑ lam ∈ S, n.choose m ^ 2 *
            standardCount (eraseFirstRow (YoungDiagram.ofPartition lam)) ^ 2 :=
          sum_le_sum fun lam hlam ↦ by
            rw [finrank_spechtModuleℂ, finrank_spechtModule]
            have hle := standardCount_le_choose_mul_eraseFirstRow (YoungDiagram.ofPartition lam)
            rw [YoungDiagram.card_ofPartition, (mem_filter.mp hlam).2] at hle
            exact (Nat.pow_le_pow_left hle 2).trans_eq (by ring)
      _ = n.choose m ^ 2 * ∑ lam ∈ S,
            standardCount (eraseFirstRow (YoungDiagram.ofPartition lam)) ^ 2 := by
          rw [← mul_sum]
      _ ≤ n.choose m ^ 2 * (n - m)! := by
          refine Nat.mul_le_mul_left _ ?_; rw [← sum_sq_standardCount (n - m)]
          let ψ : n.Partition → (n - m).Partition := fun lam ↦
            if h : (eraseFirstRow (YoungDiagram.ofPartition lam)).card = n - m then
              Equiv.cast (congrArg Nat.Partition h)
                (shapePartition (eraseFirstRow (YoungDiagram.ofPartition lam)))
            else Nat.Partition.indiscrete (n - m)
          have hof_ψ : ∀ lam ∈ S, YoungDiagram.ofPartition (ψ lam) =
              eraseFirstRow (YoungDiagram.ofPartition lam) := fun lam hlam ↦ by
            have hcard : (eraseFirstRow (YoungDiagram.ofPartition lam)).card = n - m := by
              have h1 := card_eraseFirstRow (YoungDiagram.ofPartition lam)
              rw [YoungDiagram.card_ofPartition, (mem_filter.mp hlam).2] at h1; omega
            have hcast : ∀ {a b : ℕ} (hab : a = b) (p : a.Partition),
                YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition hab) p) =
                  YoungDiagram.ofPartition p := by rintro a _ rfl p; rfl
            have hψ_eq : ψ lam = Equiv.cast (congrArg Nat.Partition hcard)
                (shapePartition (eraseFirstRow (YoungDiagram.ofPartition lam))) := by
              simp [ψ, hcard]
            rw [hψ_eq, hcast hcard, ofPartition_shapePartition]
          have hψ_inj : Set.InjOn ψ S := fun lam₁ h₁ lam₂ h₂ heq ↦ by
            have her : eraseFirstRow (YoungDiagram.ofPartition lam₁) =
                eraseFirstRow (YoungDiagram.ofPartition lam₂) := by
              rw [← hof_ψ lam₁ h₁, heq, hof_ψ lam₂ h₂]
            apply YoungDiagram.ofPartition_injective; ext ⟨i, j⟩
            simp only [YoungDiagram.mem_cells]
            rcases i with _ | i
            · simp only [YoungDiagram.mem_iff_lt_rowLen]
              rw [(mem_filter.mp h₁).2, (mem_filter.mp h₂).2]
            · rw [← mem_eraseFirstRow_iff _ (i, j), ← mem_eraseFirstRow_iff _ (i, j), her]
          calc ∑ lam ∈ S, standardCount (eraseFirstRow (YoungDiagram.ofPartition lam)) ^ 2
              = ∑ κ ∈ S.image ψ, standardCount (YoungDiagram.ofPartition κ) ^ 2 := by
                rw [sum_image hψ_inj]
                exact sum_congr rfl fun lam hlam ↦ by rw [hof_ψ lam hlam]
            _ ≤ ∑ κ : (n - m).Partition, standardCount (YoungDiagram.ofPartition κ) ^ 2 :=
                sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hnm : n - m = r := Nat.sub_sub_self hrn
  have hch_symm : n.choose m = n.choose r := Nat.choose_symm hrn
  rw [hnm, hch_symm] at hsum_nat
  have hsum_r : ∑ lam ∈ S, (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 ≤
      (n.choose r : ℝ) ^ 2 * (r ! : ℝ) := by exact_mod_cast hsum_nat
  have hrf_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hch_nat : n.choose r * r ! ≤ n ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n r
  have hch_r : (n.choose r : ℝ) * (r ! : ℝ) ≤ (n : ℝ) ^ r := by exact_mod_cast hch_nat
  refine hsum_r.trans ((le_div_iff₀ hrf_pos).mpr ?_)
  calc (n.choose r : ℝ) ^ 2 * (r ! : ℝ) * (r ! : ℝ)
      = ((n.choose r : ℝ) * (r ! : ℝ)) ^ 2 := by ring
    _ ≤ ((n : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) hch_r 2
    _ = (n : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm]

/-! ### 3. Pure Transposition Fourier Multipliers and Plancherel Bound on `Fin N` -/

private noncomputable def pureMultiplier {N : ℕ} [NeZero N] (lam : N.Partition) : ℝ :=
  (((N : ℝ) * (randomTranspositionMultiplier lam : ℝ) - 1) / ((N : ℝ) - 1))

private lemma one_sub_pureMultiplier {N : ℕ} [NeZero N] (hN : 2 ≤ N) (lam : N.Partition) :
    1 - pureMultiplier lam =
      ((N : ℝ) / ((N : ℝ) - 1)) * (1 - (randomTranspositionMultiplier lam : ℝ)) := by
  unfold pureMultiplier
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [div_mul_eq_mul_div, sub_eq_iff_eq_add]
  field_simp [hN1]
  ring

private lemma randomTranspositionDist_eq_lazy_pure {N : ℕ} (hN : 2 ≤ N)
    (σ : Equiv.Perm (Fin N)) :
    have : NeZero N := ⟨by omega⟩
    randomTranspositionDist N σ =
      (1 / (N : ℝ)) * (if σ = 1 then 1 else 0) +
        (((N : ℝ) - 1) / (N : ℝ)) * pureTranspositionDist (Fin N) σ := by
  intro
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN1_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  by_cases h1 : σ = 1
  · subst h1
    have h0 : (∑ a : Fin N, ∑ b ∈ univ.erase a,
        if (1 : Equiv.Perm (Fin N)) = Equiv.swap a b then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun a _ ↦ sum_eq_zero fun b hb ↦ by
        have hba := (mem_erase.mp hb).1
        have hne : (1 : Equiv.Perm (Fin N)) ≠ Equiv.swap a b :=
          fun h ↦ hba (Equiv.swap_eq_refl_iff.mp h.symm).symm
        simp [hne]
    rw [randomTranspositionDist_one, pureTranspositionDist_def, h0]
    simp
  · by_cases hsw : σ.IsSwap
    · rcases hsw with ⟨x, y, hxy, rfl⟩
      rw [randomTranspositionDist_swap hxy,
        pureTranspositionDist_swap (by simpa using hN) hxy]
      simp only [h1, ↓reduceIte, mul_zero, zero_add, Fintype.card_fin]
      have hch : 2 * (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
        have hnat : 2 * Nat.choose N 2 = N * (N - 1) := by
          have hd := Nat.descFactorial_eq_factorial_mul_choose N 2
          simp [Nat.descFactorial_succ] at hd; linarith
        have hc1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← hc1]; exact_mod_cast hnat
      have hch_ne : (Nat.choose N 2 : ℝ) ≠ 0 := by linarith [mul_pos hN_pos hN1_pos]
      field_simp [hN_pos.ne', hch_ne]; linarith
    · have h0 : (∑ a : Fin N, ∑ b ∈ univ.erase a,
          if σ = Equiv.swap a b then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun a _ ↦ sum_eq_zero fun b hb ↦ by
          have hba := (mem_erase.mp hb).1
          have hne : σ ≠ Equiv.swap a b := fun h ↦ hsw ⟨a, b, hba.symm, h⟩
          simp [hne]
      rw [randomTranspositionDist_eq_zero h1 hsw, pureTranspositionDist_def, h0]
      simp [h1]

private lemma sum_pureTranspositionDist_mul_spechtChar {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (lam : N.Partition) :
    (∑ σ : Equiv.Perm (Fin N),
        (pureTranspositionDist (Fin N) σ : ℂ) * (spechtModuleℂ lam).character σ) /
        (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) =
      (pureMultiplier lam : ℂ) := by
  have hds :
      (∑ σ : Equiv.Perm (Fin N),
        (randomTranspositionDist N σ : ℂ) * (spechtModuleℂ lam).character σ) /
        (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) =
      (randomTranspositionMultiplier lam : ℂ) :=
    sum_randomTranspositionDist_mul_spechtChar hN lam
  have hexp :
      (∑ σ : Equiv.Perm (Fin N),
        (randomTranspositionDist N σ : ℂ) * (spechtModuleℂ lam).character σ) =
      (1 / (N : ℂ)) * (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) +
        (((N : ℂ) - 1) / (N : ℂ)) *
          ∑ σ : Equiv.Perm (Fin N),
            (pureTranspositionDist (Fin N) σ : ℂ) * (spechtModuleℂ lam).character σ := by
    have hpt : ∀ σ : Equiv.Perm (Fin N),
        (randomTranspositionDist N σ : ℂ) * (spechtModuleℂ lam).character σ =
          (1 / (N : ℂ)) * (if σ = 1 then (spechtModuleℂ lam).character 1 else 0) +
            (((N : ℂ) - 1) / (N : ℂ)) *
              ((pureTranspositionDist (Fin N) σ : ℂ) * (spechtModuleℂ lam).character σ) :=
      fun σ ↦ by
        rw [randomTranspositionDist_eq_lazy_pure hN σ]
        by_cases h1 : σ = 1
        · subst h1; simp only [↓reduceIte]; push_cast; ring
        · simp only [h1, ↓reduceIte]; push_cast; ring
    rw [sum_congr rfl fun σ _ ↦ hpt σ, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_ite_eq' univ (1 : Equiv.Perm (Fin N))]
    simp only [mem_univ, ↓reduceIte, FDRep.char_one]
  rw [hexp] at hds
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (N : ℂ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  have hd_ne : (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) ≠ 0 := by
    rw [finrank_spechtModuleℂ]
    exact Nat.cast_ne_zero.mpr (finrank_spechtModule_pos (R := ℚ) lam).ne'
  unfold pureMultiplier
  push_cast
  set S_pure : ℂ :=
    (∑ σ : Equiv.Perm (Fin N),
      (pureTranspositionDist (Fin N) σ : ℂ) * (spechtModuleℂ lam).character σ) /
      (Module.finrank ℂ (spechtModuleℂ lam) : ℂ)
  have hlin : (1 / (N : ℂ)) + (((N : ℂ) - 1) / (N : ℂ)) * S_pure =
      (randomTranspositionMultiplier lam : ℂ) := by
    dsimp [S_pure]
    rw [← hds]
    field_simp [hd_ne, hN_ne]
  have hsolve : (((N : ℂ) - 1) * S_pure) =
      (N : ℂ) * (randomTranspositionMultiplier lam : ℂ) - 1 := by
    have hm := congrArg ((N : ℂ) * ·) hlin
    field_simp [hN_ne] at hm
    linear_combination hm
  rw [eq_div_iff hN1_ne, mul_comm]
  exact hsolve

private lemma pow_pureTranspositionKernel_left_inv {S : Type*} [Fintype S] [DecidableEq S]
    (s : ℕ) (α σ ψ : Equiv.Perm S) :
    (pureTranspositionKernel S ^ s) (α * σ) (α * ψ) =
      (pureTranspositionKernel S ^ s) σ ψ := by
  induction s generalizing σ ψ with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, mul_right_inj]
  | succ s ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv (Equiv.mulLeft α) _ _ fun τ ↦ ?_).symm
    simp only [Equiv.coe_mulLeft, ih σ τ, pureTranspositionKernel_apply]
    congr 2; group

private lemma pow_pureTranspositionKernel_one_eq_groupConvPow
    {S : Type*} [Fintype S] [DecidableEq S] (s : ℕ) (σ : Equiv.Perm S) :
    (pureTranspositionKernel S ^ s) 1 σ =
      TauCeti.groupConvPow (pureTranspositionDist S) s σ := by
  induction s generalizing σ with
  | zero =>
    rw [pow_zero, TauCeti.groupConvPow_zero]
    by_cases hσ : σ = 1
    · subst hσ; simp
    · simp [hσ, Ne.symm hσ]
  | succ s ih =>
    rw [pow_succ', Matrix.mul_apply, TauCeti.groupConvPow_succ, TauCeti.groupConv_apply]
    refine sum_congr rfl fun τ _ ↦ ?_
    have hshift := pow_pureTranspositionKernel_left_inv s τ 1 (τ⁻¹ * σ)
    rw [mul_one, mul_inv_cancel_left] at hshift
    rw [pureTranspositionKernel_apply, inv_one, one_mul, hshift, ih (τ⁻¹ * σ)]

private lemma hasSum_pureTranspositionHeatLaw {S : Type*} [Fintype S] [DecidableEq S]
    (t : ℝ) (σ : Equiv.Perm S) :
    HasSum (fun s : ℕ ↦
      Real.exp (-t) * (t ^ s / (s.factorial : ℝ)) *
        TauCeti.groupConvPow (pureTranspositionDist S) s σ)
      (pureTranspositionHeatLaw S t σ) := by
  rw [pureTranspositionHeatLaw_def]
  have hunif : Matrix.uniformizedChain (pureTranspositionKernel S - 1) 1 =
      pureTranspositionKernel S := by
    rw [Matrix.uniformizedChain_def, inv_one, one_smul, add_sub_cancel]
  have h := Matrix.hasSum_exp_smul_uniformizedChain_apply
    (pureTranspositionKernel S - 1) one_ne_zero t 1 σ
  rw [one_mul, hunif] at h
  exact h.congr_fun fun s ↦ by rw [pow_pureTranspositionKernel_one_eq_groupConvPow]

private lemma isProbDist_pureTranspositionHeatLaw {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S) {t : ℝ} (ht : 0 ≤ t) :
    IsProbDist (pureTranspositionHeatLaw S t) := by
  have hstoch := isStochasticMatrix_pureTranspositionKernel hS
  have hgen : (pureTranspositionKernel S - 1).IsMarkovGenerator := by
    rw [Matrix.isMarkovGenerator_iff]
    refine ⟨Matrix.isMetzler_iff.mpr fun σ ψ hne ↦ ?_, fun σ ↦ ?_⟩
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]
      exact hstoch.nonneg σ ψ
    · simp only [Matrix.sub_apply, sum_sub_distrib, hstoch.row_sum σ]
      rw [sum_eq_single σ (fun ψ _ h ↦ Matrix.one_apply_ne h.symm) (by simp),
        Matrix.one_apply_eq, sub_self]
  have hexp_stoch := Matrix.isStochasticMatrix_exp_smul hgen ht
  exact ⟨fun σ ↦ hexp_stoch.nonneg 1 σ, hexp_stoch.row_sum 1⟩

private lemma groupConvPow_pureTranspositionDist_inv {S : Type*} [Fintype S] [DecidableEq S]
    (s : ℕ) (σ : Equiv.Perm S) :
    TauCeti.groupConvPow (pureTranspositionDist S) s σ⁻¹ =
      TauCeti.groupConvPow (pureTranspositionDist S) s σ := by
  induction s generalizing σ with
  | zero =>
    rw [TauCeti.groupConvPow_zero]
    by_cases hσ : σ = 1
    · subst hσ; simp
    · have hne_inv : σ⁻¹ ≠ 1 := inv_ne_one.mpr hσ
      simp [Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne hne_inv]
  | succ s _ =>
    rw [← pow_pureTranspositionKernel_one_eq_groupConvPow,
      ← pow_pureTranspositionKernel_one_eq_groupConvPow]
    have hsymm_pow : ∀ k : ℕ, ∀ x y : Equiv.Perm S,
        (pureTranspositionKernel S ^ k) x y = (pureTranspositionKernel S ^ k) y x := by
      intro k
      induction k with
      | zero => intro x y; simp [Matrix.one_apply, eq_comm]
      | succ k ihk =>
        intro x y
        have hk1 : pureTranspositionKernel S ^ (k + 1) =
            pureTranspositionKernel S ^ k * pureTranspositionKernel S := pow_succ _ _
        have hk2 : pureTranspositionKernel S ^ (k + 1) =
            pureTranspositionKernel S * pureTranspositionKernel S ^ k := pow_succ' _ _
        calc (pureTranspositionKernel S ^ (k + 1)) x y
            = (pureTranspositionKernel S ^ k * pureTranspositionKernel S) x y := by rw [hk1]
          _ = (pureTranspositionKernel S * pureTranspositionKernel S ^ k) y x := by
              rw [Matrix.mul_apply, Matrix.mul_apply]
              refine sum_congr rfl fun z _ ↦ ?_
              rw [ihk x z, pureTranspositionKernel_apply, pureTranspositionKernel_apply,
                ← pureTranspositionDist_inv (z⁻¹ * y),
                show (z⁻¹ * y)⁻¹ = y⁻¹ * z by group, mul_comm]
          _ = (pureTranspositionKernel S ^ (k + 1)) y x := by rw [← hk2]
    have hleft := pow_pureTranspositionKernel_left_inv (s + 1) σ 1 σ⁻¹
    rw [mul_one, mul_inv_cancel] at hleft
    rw [← hleft, hsymm_pow (s + 1) σ 1]

private lemma groupConvPow_pureTranspositionDist_conj {S : Type*} [Fintype S] [DecidableEq S]
    (s : ℕ) (σ τ : Equiv.Perm S) :
    TauCeti.groupConvPow (pureTranspositionDist S) s (τ * σ * τ⁻¹) =
      TauCeti.groupConvPow (pureTranspositionDist S) s σ := by
  induction s generalizing σ with
  | zero =>
    rw [TauCeti.groupConvPow_zero]
    by_cases hσ : σ = 1
    · subst hσ; simp
    · have hne : τ * σ * τ⁻¹ ≠ 1 := fun h ↦ hσ (by
        have := congrArg (fun g ↦ τ⁻¹ * g * τ) h
        simpa [mul_assoc] using this)
      simp [Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne hne]
  | succ s ih =>
    rw [TauCeti.groupConvPow_succ, TauCeti.groupConv_apply, TauCeti.groupConv_apply]
    refine (Fintype.sum_equiv (MulAut.conj τ).toEquiv
      (fun y ↦ pureTranspositionDist S y *
        TauCeti.groupConvPow (pureTranspositionDist S) s (y⁻¹ * σ))
      (fun z ↦ pureTranspositionDist S z *
        TauCeti.groupConvPow (pureTranspositionDist S) s (z⁻¹ * (τ * σ * τ⁻¹)))
      fun y ↦ ?_).symm
    change pureTranspositionDist S y *
        TauCeti.groupConvPow (pureTranspositionDist S) s (y⁻¹ * σ) =
      pureTranspositionDist S (τ * y * τ⁻¹) *
        TauCeti.groupConvPow (pureTranspositionDist S) s ((τ * y * τ⁻¹)⁻¹ * (τ * σ * τ⁻¹))
    have harg : (τ * y * τ⁻¹)⁻¹ * (τ * σ * τ⁻¹) = τ * (y⁻¹ * σ) * τ⁻¹ := by group
    rw [pureTranspositionDist_conj y τ, harg, ih (y⁻¹ * σ)]

private lemma pureTranspositionHeatLaw_inv {S : Type*} [Fintype S] [DecidableEq S]
    (t : ℝ) (σ : Equiv.Perm S) :
    pureTranspositionHeatLaw S t σ⁻¹ = pureTranspositionHeatLaw S t σ := by
  have h1 := hasSum_pureTranspositionHeatLaw t σ⁻¹
  have h2 := (hasSum_pureTranspositionHeatLaw t σ).congr_fun fun s ↦ by
    rw [← groupConvPow_pureTranspositionDist_inv s σ]
  exact h1.unique h2

private lemma pureTranspositionHeatLaw_conj {S : Type*} [Fintype S] [DecidableEq S]
    (t : ℝ) (σ τ : Equiv.Perm S) :
    pureTranspositionHeatLaw S t (τ * σ * τ⁻¹) = pureTranspositionHeatLaw S t σ := by
  have h1 := hasSum_pureTranspositionHeatLaw t (τ * σ * τ⁻¹)
  have h2 := (hasSum_pureTranspositionHeatLaw t σ).congr_fun fun s ↦ by
    rw [← groupConvPow_pureTranspositionDist_conj s σ τ]
  exact h1.unique h2

private lemma sum_pureTranspositionHeatLaw_mul_spechtChar {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (t : ℝ) (lam : N.Partition) :
    (∑ σ : Equiv.Perm (Fin N),
        (pureTranspositionHeatLaw (Fin N) t σ : ℂ) * (spechtModuleℂ lam).character σ) /
        (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) =
      (Real.exp (-t * (1 - pureMultiplier lam)) : ℂ) := by
  let ν := pureTranspositionDist (Fin N)
  let ρ : Representation ℂ (Equiv.Perm (Fin N)) (spechtModuleℂ lam) := (spechtModuleℂ lam).ρ
  have _ : ρ.IsIrreducible := (FDRep.simple_iff_isIrreducible (spechtModuleℂ lam)).mp inferInstance
  have hconj_νC : ∀ s τ : Equiv.Perm (Fin N), (ν (τ * s * τ⁻¹) : ℂ) = (ν s : ℂ) :=
    fun s τ ↦ by dsimp [ν]; rw [pureTranspositionDist_conj s τ]
  -- Evaluate character sum of groupConvPow ν s via fourierTransform_groupConvPow
  have hpow_char : ∀ s : ℕ,
      (∑ σ : Equiv.Perm (Fin N),
        ((TauCeti.groupConvPow ν s σ : ℝ) : ℂ) * (spechtModuleℂ lam).character σ) =
        (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) * (pureMultiplier lam : ℂ) ^ s := fun s ↦ by
    have hmap : ∀ σ : Equiv.Perm (Fin N),
        ((TauCeti.groupConvPow ν s σ : ℝ) : ℂ) =
          TauCeti.groupConvPow (fun g ↦ (ν g : ℂ)) s σ := by
      induction s with
      | zero =>
        intro σ; rw [TauCeti.groupConvPow_zero, TauCeti.groupConvPow_zero]
        by_cases hσ : σ = 1 <;> [subst hσ; skip] <;> simp [*]
      | succ s ih =>
        intro σ
        simp [TauCeti.groupConvPow_succ, TauCeti.groupConv_apply, ih]
    have hft_ν : TauCeti.fourierTransform (fun g ↦ (ν g : ℂ)) ρ =
        (pureMultiplier lam : ℂ) • LinearMap.id := by
      rw [TauCeti.fourierTransform_of_isConjInvariant hconj_νC ρ]
      congr 1
      exact sum_pureTranspositionDist_mul_spechtChar hN lam
    have hft_s : TauCeti.fourierTransform (fun g ↦ ((TauCeti.groupConvPow ν s g : ℝ) : ℂ)) ρ =
        ((pureMultiplier lam : ℂ) ^ s) • LinearMap.id := by
      rw [show (fun g ↦ ((TauCeti.groupConvPow ν s g : ℝ) : ℂ)) =
          TauCeti.groupConvPow (fun g ↦ (ν g : ℂ)) s from funext hmap,
        TauCeti.fourierTransform_groupConvPow, hft_ν, smul_pow]
      have hid_pow : (LinearMap.id : Module.End ℂ (spechtModuleℂ lam)) ^ s = LinearMap.id :=
        one_pow s
      rw [hid_pow]
    -- Take LinearMap.trace ℂ on both sides of hft_s
    have htr := congrArg (LinearMap.trace ℂ (spechtModuleℂ lam)) hft_s
    rw [TauCeti.fourierTransform_def, map_sum] at htr
    have htr_lhs :
        (∑ σ : Equiv.Perm (Fin N),
          LinearMap.trace ℂ (spechtModuleℂ lam)
            (((TauCeti.groupConvPow ν s σ : ℝ) : ℂ) • ρ σ)) =
        ∑ σ : Equiv.Perm (Fin N),
          ((TauCeti.groupConvPow ν s σ : ℝ) : ℂ) * (spechtModuleℂ lam).character σ :=
      sum_congr rfl fun σ _ ↦ by rw [map_smul, smul_eq_mul]; rfl
    rw [htr_lhs, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm] at htr
    exact htr
  -- Sum over s : ℕ via finite sum of HasSum
  have hsum_char' :
      HasSum (fun s : ℕ ↦
        (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) *
          (((Real.exp (-t) * ((t * pureMultiplier lam) ^ s / (s.factorial : ℝ)) : ℝ) : ℂ)))
        (∑ σ : Equiv.Perm (Fin N),
          (pureTranspositionHeatLaw (Fin N) t σ : ℂ) * (spechtModuleℂ lam).character σ) := by
    have hterm : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin N))),
        HasSum (fun s : ℕ ↦
          (((Real.exp (-t) * (t ^ s / (s.factorial : ℝ)) *
            TauCeti.groupConvPow ν s σ : ℝ) : ℂ)) * (spechtModuleℂ lam).character σ)
          ((pureTranspositionHeatLaw (Fin N) t σ : ℂ) * (spechtModuleℂ lam).character σ) :=
      fun σ _ ↦ (Complex.hasSum_ofReal.mpr (hasSum_pureTranspositionHeatLaw t σ)).mul_right _
    have hfn_eq :
        (fun s : ℕ ↦
          (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) *
            (((Real.exp (-t) * ((t * pureMultiplier lam) ^ s / (s.factorial : ℝ)) : ℝ) : ℂ))) =
        (fun s : ℕ ↦ ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin N))),
          (((Real.exp (-t) * (t ^ s / (s.factorial : ℝ)) *
            TauCeti.groupConvPow ν s σ : ℝ) : ℂ)) * (spechtModuleℂ lam).character σ) := by
      funext s
      have hpull :
          (∑ σ ∈ (univ : Finset (Equiv.Perm (Fin N))),
            (((Real.exp (-t) * (t ^ s / (s.factorial : ℝ)) *
              TauCeti.groupConvPow ν s σ : ℝ) : ℂ)) * (spechtModuleℂ lam).character σ) =
          (((Real.exp (-t) * (t ^ s / (s.factorial : ℝ)) : ℝ) : ℂ)) *
            ∑ σ : Equiv.Perm (Fin N),
              ((TauCeti.groupConvPow ν s σ : ℝ) : ℂ) * (spechtModuleℂ lam).character σ := by
        rw [mul_sum]
        exact sum_congr rfl fun σ _ ↦ by push_cast; ring
      rw [hpull, hpow_char s, mul_pow]; push_cast; ring
    rw [hfn_eq]
    exact hasSum_sum hterm
  -- Evaluate the scalar exponential series in ℝ
  have hexp_real :
      HasSum (fun s : ℕ ↦ Real.exp (-t) * ((t * pureMultiplier lam) ^ s / (s.factorial : ℝ)))
        (Real.exp (-t * (1 - pureMultiplier lam))) := by
    have hser := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * pureMultiplier lam)
    rw [← Real.exp_eq_exp_ℝ] at hser
    have hmul := hser.mul_left (Real.exp (-t))
    rw [← Real.exp_add, show -t + t * pureMultiplier lam = -t * (1 - pureMultiplier lam) by ring]
      at hmul
    exact hmul.congr_fun fun s ↦ by simp [div_eq_inv_mul]
  have hexp_C :
      HasSum (fun s : ℕ ↦
        (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) *
          (((Real.exp (-t) * ((t * pureMultiplier lam) ^ s / (s.factorial : ℝ)) : ℝ) : ℂ)))
        ((Module.finrank ℂ (spechtModuleℂ lam) : ℂ) *
          (Real.exp (-t * (1 - pureMultiplier lam)) : ℂ)) :=
    (Complex.hasSum_ofReal.mpr hexp_real).mul_left _
  have heq_tot := hsum_char'.unique hexp_C
  have hd_ne : (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) ≠ 0 := by
    rw [finrank_spechtModuleℂ]
    exact Nat.cast_ne_zero.mpr (finrank_spechtModule_pos (R := ℚ) lam).ne'
  rw [heq_tot, mul_div_cancel_left₀ _ hd_ne]

/-- Continuous-time Plancherel identity on $\mathfrak{S}_N$ ($N \ge 2$, $t \ge 0$):
$$\left\|\frac{\mu_t}{\pi_{\mathfrak{S}}} - \mathbf{1}\right\|_{\pi_{\mathfrak{S}}}^2 =
\sum_{\lambda \ne (N)} (f^\lambda)^2 e^{-2 t (1 - \theta_{\mathrm{pure}}(\lambda))}.$$ -/
private theorem plancherel_pureTranspositionHeatLaw {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    weightedNormSq (permUniformProb (Fin N))
      (fun σ ↦ pureTranspositionHeatLaw (Fin N) t σ / permUniformProb (Fin N) σ - 1) =
      ∑ lam ∈ (univ : Finset N.Partition).erase (Nat.Partition.indiscrete N),
        (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
          Real.exp (-2 * t * (1 - pureMultiplier lam)) := by
  let G := Equiv.Perm (Fin N)
  let μ := pureTranspositionHeatLaw (Fin N) t
  have hμ_prob : IsProbDist μ := isProbDist_pureTranspositionHeatLaw (by simpa using hN) ht
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Simplify LHS to |G| * ∑ σ, (μ σ - |G|⁻¹)^2
  have hlhs_simp :
      weightedNormSq (permUniformProb (Fin N))
        (fun σ ↦ μ σ / permUniformProb (Fin N) σ - 1) =
        (Fintype.card G : ℝ) * ∑ σ : G, (μ σ - (Fintype.card G : ℝ)⁻¹) ^ 2 := by
    rw [weightedNormSq_def, mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [permUniformProb_def]
    change (1 / (Fintype.card G : ℝ)) * (μ σ / (1 / (Fintype.card G : ℝ)) - 1) ^ 2 = _
    field_simp [hG_pos.ne']
  rw [hlhs_simp]
  -- Apply TauCeti.plancherel_bilinear with f = g = centered μ
  let ρ : ∀ lam : N.Partition, Representation ℂ G (spechtModuleℂ lam) :=
    fun lam ↦ (spechtModuleℂ lam).ρ
  have _ : ∀ lam : N.Partition, (ρ lam).IsIrreducible := fun lam ↦
    (FDRep.simple_iff_isIrreducible (spechtModuleℂ lam)).mp inferInstance
  have hind : Pairwise fun lam κ : N.Partition ↦ IsEmpty ((ρ lam).Equiv (ρ κ)) :=
    fun lam κ hne ↦
      ⟨fun e ↦ hne ((spechtModuleℂ_iso_iff lam κ).mp (nonempty_fdRepIso_iff.mpr ⟨e⟩))⟩
  have hcard : Nat.card N.Partition = Nat.card (ConjClasses G) :=
    Nat.card_congr (partitionEquivConjClasses N)
  let f : G → ℂ := fun σ ↦ ((μ σ - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)
  have hf_inv : ∀ σ : G, f σ⁻¹ = f σ := fun σ ↦ by
    dsimp [f, μ]; rw [pureTranspositionHeatLaw_inv]
  have hf_conj : ∀ σ τ : G, f (τ * σ * τ⁻¹) = f σ := fun σ τ ↦ by
    dsimp [f, μ]; rw [pureTranspositionHeatLaw_conj]
  -- At indiscrete N, ρ is trivial so fourierTransform f = 0
  have hf_ind : TauCeti.fourierTransform f (ρ (Nat.Partition.indiscrete N)) = 0 := by
    have htriv_c : ∀ σ : G, ρ (Nat.Partition.indiscrete N) σ = LinearMap.id := fun σ ↦ by
      change (spechtModuleℂ (Nat.Partition.indiscrete N)).ρ σ = LinearMap.id
      rw [spechtModuleℂ_def, spechtModule_indiscrete_ρ_eq_trivial N, FDRep.of_ρ',
        Representation.baseChange_apply]
      exact LinearMap.baseChange_id
    ext v
    rw [TauCeti.fourierTransform_apply, LinearMap.zero_apply]
    simp_rw [htriv_c, LinearMap.id_apply, ← sum_smul]
    have hsum0 : ∑ σ : G, (μ σ - (Fintype.card G : ℝ)⁻¹) = 0 := by
      rw [sum_sub_distrib, hμ_prob.sum_eq_one, sum_const, card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hG_pos.ne', sub_self]
    have hsumC : ∑ σ : G, f σ = 0 := by
      dsimp [f]; rw [← Complex.ofReal_sum, hsum0, Complex.ofReal_zero]
    rw [hsumC, zero_smul]
  -- At lam ≠ indiscrete N, fourierTransform f (ρ lam) = exp(-t(1 - pureMultiplier lam)) • id
  have hf_ne : ∀ lam : N.Partition, lam ≠ Nat.Partition.indiscrete N →
      TauCeti.fourierTransform f (ρ lam) =
        (Real.exp (-t * (1 - pureMultiplier lam)) : ℂ) • LinearMap.id := fun lam hne ↦ by
    have hsplit_f : f = (fun σ ↦ (μ σ : ℂ)) - (fun _ ↦ (Fintype.card G : ℂ)⁻¹) := by
      funext σ; simp [f]
    have hi₀_triv : Nonempty ((ρ (Nat.Partition.indiscrete N)).Equiv
        (Representation.trivial ℂ G ℂ)) := by
      have htriv_c : ∀ σ : G, ρ (Nat.Partition.indiscrete N) σ = LinearMap.id := fun σ ↦ by
        change (spechtModuleℂ (Nat.Partition.indiscrete N)).ρ σ = LinearMap.id
        rw [spechtModuleℂ_def, spechtModule_indiscrete_ρ_eq_trivial N, FDRep.of_ρ',
          Representation.baseChange_apply]
        exact LinearMap.baseChange_id
      have hdim1 : Module.finrank ℂ (spechtModuleℂ (Nat.Partition.indiscrete N)) = 1 := by
        rw [finrank_spechtModuleℂ, finrank_spechtModule_indiscrete]
      have hb_c : Module.Basis (Fin 1) ℂ (spechtModuleℂ (Nat.Partition.indiscrete N)) :=
        (Module.finBasis ℂ _).reindex (finCongr hdim1)
      exact ⟨Representation.Equiv.mk
        (hb_c.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ))
        fun σ ↦ by ext v; simp [htriv_c σ]⟩
    have hnot_triv : IsEmpty ((ρ lam).Equiv (Representation.trivial ℂ G ℂ)) :=
      ⟨fun e ↦ (hind hne).elim (e.trans hi₀_triv.some.symm)⟩
    have hconj_μC : ∀ σ τ : G, (μ (τ * σ * τ⁻¹) : ℂ) = (μ σ : ℂ) := fun σ τ ↦ by
      dsimp [μ]; rw [pureTranspositionHeatLaw_conj]
    rw [hsplit_f, TauCeti.fourierTransform_sub,
      TauCeti.fourierTransform_uniform_eq_zero_of_isEmpty_equiv_trivial (ρ lam) hnot_triv,
      sub_zero, TauCeti.fourierTransform_of_isConjInvariant hconj_μC (ρ lam)]
    congr 1
    exact sum_pureTranspositionHeatLaw_mul_spechtChar hN t lam
  -- Conclude via plancherel_bilinear ρ hind hcard f f
  have hbil := TauCeti.plancherel_bilinear ρ hind hcard f f
  have hG_neC : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlhsC : (Fintype.card G : ℂ) * ∑ σ : G, f σ * f σ⁻¹ =
      (((Fintype.card G : ℝ) * ∑ σ : G, (μ σ - (Fintype.card G : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) := by
    push_cast; congr 1
    exact sum_congr rfl fun σ _ ↦ by rw [hf_inv σ]; simp [f, sq]
  have hrhsC :
      (∑ lam : N.Partition, (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) *
        LinearMap.trace ℂ (spechtModuleℂ lam)
          (TauCeti.fourierTransform f (ρ lam) ∘ₗ TauCeti.fourierTransform f (ρ lam))) =
      ((∑ lam ∈ (univ : Finset N.Partition).erase (Nat.Partition.indiscrete N),
        (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
          Real.exp (-2 * t * (1 - pureMultiplier lam)) : ℝ) : ℂ) := by
    rw [← add_sum_erase _ _ (mem_univ (Nat.Partition.indiscrete N)),
      hf_ind, LinearMap.zero_comp, map_zero, mul_zero, zero_add, Complex.ofReal_sum]
    refine sum_congr rfl fun lam hlam ↦ ?_
    rw [hf_ne lam (mem_erase.mp hlam).1, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.id_comp, map_smul, map_smul, LinearMap.trace_id, smul_eq_mul, smul_eq_mul]
    have hexp_sq :
        (Real.exp (-t * (1 - pureMultiplier lam)) : ℂ) *
          (Real.exp (-t * (1 - pureMultiplier lam)) : ℂ) =
          (Real.exp (-2 * t * (1 - pureMultiplier lam)) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    calc (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) *
          ((Real.exp (-t * (1 - pureMultiplier lam)) : ℂ) *
            ((Real.exp (-t * (1 - pureMultiplier lam)) : ℂ) *
              (Module.finrank ℂ (spechtModuleℂ lam) : ℂ)))
        = (Module.finrank ℂ (spechtModuleℂ lam) : ℂ) ^ 2 *
            ((Real.exp (-t * (1 - pureMultiplier lam)) : ℂ) *
              (Real.exp (-t * (1 - pureMultiplier lam)) : ℂ)) := by ring
      _ = _ := by
          rw [hexp_sq, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  exact Complex.ofReal_injective (by rw [← hlhsC, hbil, mul_inv_cancel_left₀ hG_neC, hrhsC])

/-- Diaconis–Saloff-Coste continuous-time $\ell^2$ bound on `Equiv.Perm (Fin N)`:
for $N \ge 2$ and $t \ge N \log N$,
$$\left\|\frac{\mu_t}{\pi_{\mathfrak{S}}} - \mathbf{1}\right\|_{\pi_{\mathfrak{S}}}^2 \le 1.$$ -/
theorem random_transposition_l2_fin {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : (N : ℝ) * Real.log N ≤ t) :
    weightedNormSq (permUniformProb (Fin N))
      (fun σ ↦ pureTranspositionHeatLaw (Fin N) t σ / permUniformProb (Fin N) σ - 1) ≤ 1 := by
  have _ : NeZero N := ⟨by omega⟩
  have hN_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN1_pos : 0 < (N : ℝ) - 1 := by linarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have ht_nn : 0 ≤ t := (mul_nonneg hN_pos.le hlog_nn).trans ht
  rw [plancherel_pureTranspositionHeatLaw hN ht_nn]
  -- Partition E = univ.erase (indiscrete N) by r = N - rowLen 0 ∈ Icc 1 (N - 1)
  let E := (univ : Finset N.Partition).erase (Nat.Partition.indiscrete N)
  let term (lam : N.Partition) : ℝ :=
    (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2 *
      Real.exp (-2 * t * (1 - pureMultiplier lam))
  have hmaps : ∀ lam ∈ E, N - (YoungDiagram.ofPartition lam).rowLen 0 ∈ Icc 1 (N - 1) :=
    fun lam hlam ↦ by
      have hlt := rowLen_zero_lt_of_ne_indiscrete (mem_erase.mp hlam).1
      have hpos : 1 ≤ (YoungDiagram.ofPartition lam).rowLen 0 := by
        by_contra h0
        have hr0 : (YoungDiagram.ofPartition lam).rowLen 0 = 0 := by omega
        have hcol : (YoungDiagram.ofPartition lam).colLen 0 ≤ N := by
          refine ((YoungDiagram.ofPartition lam).colLen_eq_card.trans_le ?_).trans_eq
            (YoungDiagram.card_ofPartition lam)
          exact card_le_card fun c hc ↦
            (YoungDiagram.mem_cells c).mpr ((YoungDiagram.ofPartition lam).mem_col_iff.mp hc).1
        have hsum := YoungDiagram.card_eq_sum_range_rowLen _ hcol
        rw [YoungDiagram.card_ofPartition, sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero
          (((YoungDiagram.ofPartition lam).rowLen_anti 0 i (Nat.zero_le i)).trans_eq hr0)] at hsum
        omega
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  -- Split Icc 1 (N - 1) into r = 1 and Icc 2 (N - 1)
  have hIcc_split : Icc 1 (N - 1) = insert 1 (Icc 2 (N - 1)) := by
    ext r; simp only [mem_Icc, mem_insert]; omega
  have h1_notMem : 1 ∉ Icc 2 (N - 1) := by simp
  rw [hIcc_split, sum_insert h1_notMem]
  -- Bound r = 1 slice by 1 / 4
  have hr1_le :
      (∑ lam ∈ E.filter (fun lam ↦ N - (YoungDiagram.ofPartition lam).rowLen 0 = 1),
        term lam) ≤ 1 / 4 := by
    have hgap1 : ∀ lam ∈ E, 2 / (N : ℝ) ≤ 1 - pureMultiplier lam := fun lam hlam ↦ by
      have habs := randomTranspositionMultiplier_abs_le_one_sub_two_div hN (mem_erase.mp hlam).1
      have hup : (randomTranspositionMultiplier lam : ℝ) ≤ 1 - 2 / (N : ℝ) := (abs_le.mp habs).2
      rw [one_sub_pureMultiplier hN lam]
      have hratio : 1 ≤ (N : ℝ) / ((N : ℝ) - 1) := (one_le_div hN1_pos).mpr (by linarith)
      have h2N : 2 / (N : ℝ) ≤ 1 - (randomTranspositionMultiplier lam : ℝ) := by linarith
      calc 2 / (N : ℝ) = 1 * (2 / (N : ℝ)) := by ring
        _ ≤ ((N : ℝ) / ((N : ℝ) - 1)) * (1 - (randomTranspositionMultiplier lam : ℝ)) :=
            mul_le_mul hratio h2N (by positivity) (by positivity)
    have hexp1 : ∀ lam ∈ E,
        Real.exp (-2 * t * (1 - pureMultiplier lam)) ≤ (N : ℝ) ^ (-4 : ℤ) := fun lam hlam ↦ by
      have hprod : 4 * Real.log (N : ℝ) ≤ 2 * t * (1 - pureMultiplier lam) := by
        have h1 := mul_le_mul ht (hgap1 lam hlam) (by positivity) ht_nn
        calc 4 * Real.log (N : ℝ)
            = 2 * (((N : ℝ) * Real.log (N : ℝ)) * (2 / (N : ℝ))) := by
              field_simp [hN_pos.ne']; ring
          _ ≤ 2 * (t * (1 - pureMultiplier lam)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 2 * t * (1 - pureMultiplier lam) := by ring
      have hn4 : (N : ℝ) ^ (-4 : ℤ) = Real.exp (-4 * Real.log (N : ℝ)) := by
        rw [zpow_neg, zpow_ofNat]
        conv_lhs => rw [← Real.exp_log hN_pos]
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; push_cast; ring
      rw [hn4]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsub1 : E.filter (fun lam ↦ N - (YoungDiagram.ofPartition lam).rowLen 0 = 1) ⊆
        univ.filter (fun lam : N.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = N - 1) :=
      fun lam hlam ↦ by
        obtain ⟨hE, hr1⟩ := mem_filter.mp hlam
        have hlt := rowLen_zero_lt_of_ne_indiscrete (mem_erase.mp hE).1
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    calc ∑ lam ∈ E.filter (fun lam ↦ N - (YoungDiagram.ofPartition lam).rowLen 0 = 1), term lam
        ≤ (∑ lam ∈ E.filter (fun lam ↦ N - (YoungDiagram.ofPartition lam).rowLen 0 = 1),
            (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2) * (N : ℝ) ^ (-4 : ℤ) := by
          rw [sum_mul]
          exact sum_le_sum fun lam hlam ↦
            mul_le_mul_of_nonneg_left (hexp1 lam (mem_filter.mp hlam).1) (sq_nonneg _)
      _ ≤ ((N : ℝ) ^ (2 * 1) / ((1 : ℕ)! : ℝ)) * (N : ℝ) ^ (-4 : ℤ) :=
          mul_le_mul_of_nonneg_right
            ((sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ sq_nonneg _).trans
              (sum_sq_finrank_row_codim_le (by omega : 1 ≤ N))) (by positivity)
      _ = 1 / (N : ℝ) ^ 2 := by
          rw [Nat.factorial_one, Nat.cast_one, div_one, zpow_neg, zpow_ofNat]
          field_simp [hN_pos.ne']
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  -- Bound each r ∈ Icc 2 (N - 1) slice by 1 / r!
  have hr_ge2 : ∀ r ∈ Icc 2 (N - 1),
      (∑ lam ∈ E.filter (fun lam ↦ N - (YoungDiagram.ofPartition lam).rowLen 0 = r),
        term lam) ≤ 1 / (r ! : ℝ) := fun r hr ↦ by
    obtain ⟨hr2, hr_hi⟩ := mem_Icc.mp hr
    have hexp_r : ∀ lam ∈ E.filter (fun lam ↦ N - (YoungDiagram.ofPartition lam).rowLen 0 = r),
        Real.exp (-2 * t * (1 - pureMultiplier lam)) ≤ 1 / (N : ℝ) ^ (2 * r) := fun lam hlam ↦ by
      obtain ⟨hE, hcod⟩ := mem_filter.mp hlam
      have hlt := rowLen_zero_lt_of_ne_indiscrete (mem_erase.mp hE).1
      have hrow : (YoungDiagram.ofPartition lam).rowLen 0 = N - r := by omega
      have hds_le := randomTranspositionMultiplier_le_rowLen_div lam
      rw [hrow, Nat.cast_sub (by omega : r ≤ N)] at hds_le
      have hgap_r : (r : ℝ) / (N : ℝ) ≤ 1 - pureMultiplier lam := by
        rw [one_sub_pureMultiplier hN lam]
        have hratio : 1 ≤ (N : ℝ) / ((N : ℝ) - 1) := (one_le_div hN1_pos).mpr (by linarith)
        have hrN : (r : ℝ) / (N : ℝ) ≤ 1 - (randomTranspositionMultiplier lam : ℝ) := by
          have hdiv : ((N : ℝ) - (r : ℝ)) / (N : ℝ) = 1 - (r : ℝ) / (N : ℝ) := by
            rw [sub_div, div_self hN_pos.ne']
          linarith
        calc (r : ℝ) / (N : ℝ) = 1 * ((r : ℝ) / (N : ℝ)) := by ring
          _ ≤ ((N : ℝ) / ((N : ℝ) - 1)) * (1 - (randomTranspositionMultiplier lam : ℝ)) :=
              mul_le_mul hratio hrN (by positivity) (by positivity)
      have hprod : (2 * r : ℕ) * Real.log (N : ℝ) ≤ 2 * t * (1 - pureMultiplier lam) := by
        have h1 := mul_le_mul ht hgap_r (by positivity) ht_nn
        calc ((2 * r : ℕ) : ℝ) * Real.log (N : ℝ)
            = 2 * (((N : ℝ) * Real.log (N : ℝ)) * ((r : ℝ) / (N : ℝ))) := by
              push_cast; field_simp [hN_pos.ne']
          _ ≤ 2 * (t * (1 - pureMultiplier lam)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 2 * t * (1 - pureMultiplier lam) := by ring
      have hpow_eq : 1 / (N : ℝ) ^ (2 * r) = Real.exp (-((2 * r : ℕ) : ℝ) * Real.log (N : ℝ)) := by
        rw [one_div]
        conv_lhs => rw [← Real.exp_log hN_pos]
        rw [← Real.exp_nat_mul, ← Real.exp_neg, neg_mul]
      rw [hpow_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsub_r : E.filter (fun lam ↦ N - (YoungDiagram.ofPartition lam).rowLen 0 = r) ⊆
        univ.filter (fun lam : N.Partition ↦ (YoungDiagram.ofPartition lam).rowLen 0 = N - r) :=
      fun lam hlam ↦ by
        obtain ⟨hE, hcod⟩ := mem_filter.mp hlam
        have hlt := rowLen_zero_lt_of_ne_indiscrete (mem_erase.mp hE).1
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    calc ∑ lam ∈ E.filter (fun lam ↦ N - (YoungDiagram.ofPartition lam).rowLen 0 = r), term lam
        ≤ (∑ lam ∈ E.filter (fun lam ↦ N - (YoungDiagram.ofPartition lam).rowLen 0 = r),
            (Module.finrank ℂ (spechtModuleℂ lam) : ℝ) ^ 2) * (1 / (N : ℝ) ^ (2 * r)) := by
          rw [sum_mul]
          exact sum_le_sum fun lam hlam ↦
            mul_le_mul_of_nonneg_left (hexp_r lam hlam) (sq_nonneg _)
      _ ≤ ((N : ℝ) ^ (2 * r) / (r ! : ℝ)) * (1 / (N : ℝ) ^ (2 * r)) :=
          mul_le_mul_of_nonneg_right
            ((sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ ↦ sq_nonneg _).trans
              (sum_sq_finrank_row_codim_le (by omega : r ≤ N))) (by positivity)
      _ = 1 / (r ! : ℝ) := by
          have hpow_ne : (N : ℝ) ^ (2 * r) ≠ 0 := pow_ne_zero _ hN_pos.ne'
          field_simp [hpow_ne]
  -- Sum 1 / r! over r ∈ Icc 2 (N - 1) ≤ exp 1 - 2
  have hsum_ge2 : (∑ r ∈ Icc 2 (N - 1), (1 / (r ! : ℝ))) ≤ Real.exp 1 - 2 := by
    have hsub_range : Icc 2 (N - 1) ⊆ (range N \ {0, 1}) := fun r hr ↦ by
      obtain ⟨h2, hhi⟩ := mem_Icc.mp hr
      simp only [mem_sdiff, mem_range, mem_insert, mem_singleton, not_or]
      exact ⟨by omega, by omega, by omega⟩
    have h01_sub : ({0, 1} : Finset ℕ) ⊆ range N := by
      intro r hr; simp only [mem_insert, mem_singleton] at hr
      exact mem_range.mpr (by omega)
    have htot := Real.sum_le_exp_of_nonneg zero_le_one N
    simp only [one_pow] at htot
    have hsplit_range :
        (∑ r ∈ range N, (1 / (r ! : ℝ))) =
          (∑ r ∈ ({0, 1} : Finset ℕ), (1 / (r ! : ℝ))) +
            ∑ r ∈ range N \ {0, 1}, (1 / (r ! : ℝ)) := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset h01_sub]
    have h01_val : (∑ r ∈ ({0, 1} : Finset ℕ), (1 / (r ! : ℝ))) = 2 := by norm_num
    have hrem : (∑ r ∈ Icc 2 (N - 1), (1 / (r ! : ℝ))) ≤
        ∑ r ∈ range N \ {0, 1}, (1 / (r ! : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ by positivity
    linarith
  have h2_tot :
      (∑ r ∈ Icc 2 (N - 1),
        ∑ lam ∈ E.filter (fun lam ↦ N - (YoungDiagram.ofPartition lam).rowLen 0 = r), term lam) ≤
        Real.exp 1 - 2 :=
    (sum_le_sum hr_ge2).trans hsum_ge2
  linarith [Real.exp_one_lt_d9]

end SpechtRowSlice

/-! ### 4. Polymorphic Statement on Arbitrary Finite Ground Set `S` -/

section PolymorphicTheorem

/-- Diaconis–Saloff-Coste $\ell^2$ mixing bound for continuous-time pure random transpositions on
the symmetric group $\mathfrak{S}_S$ (`|S| = N \ge 2`): if $t \ge N \log N$, then
$$\left\|\frac{\mu_t}{\pi_{\mathfrak{S}}} - \mathbf{1}\right\|_{\pi_{\mathfrak{S}}}^2 \le 1.$$ -/
theorem random_transposition_l2 {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 2 ≤ Fintype.card S) {t : ℝ}
    (ht : (Fintype.card S : ℝ) * Real.log (Fintype.card S) ≤ t) :
    weightedNormSq (permUniformProb S)
      (fun σ ↦ pureTranspositionHeatLaw S t σ / permUniformProb S σ - 1) ≤ 1 := by
  set N := Fintype.card S
  let eS : S ≃ Fin N := Fintype.equivFin S
  let Φ : Equiv.Perm S ≃* Equiv.Perm (Fin N) :=
    { toFun := fun σ ↦ eS.symm.trans (σ.trans eS)
      invFun := fun τ ↦ eS.trans (τ.trans eS.symm)
      left_inv := fun σ ↦ by ext x; simp
      right_inv := fun τ ↦ by ext i; simp
      map_mul' := fun σ₁ σ₂ ↦ by ext i; simp [Equiv.Perm.mul_def] }
  have hΦ_swap : ∀ a b : S, Φ (Equiv.swap a b) = Equiv.swap (eS a) (eS b) := fun a b ↦ by
    apply Equiv.ext; intro i
    change eS ((Equiv.swap a b) (eS.symm i)) = (Equiv.swap (eS a) (eS b)) i
    by_cases hia : i = eS a
    · subst hia; simp
    by_cases hib : i = eS b
    · subst hib; simp
    have h1 : eS.symm i ≠ a := fun h ↦ hia (by rw [← h, eS.apply_symm_apply])
    have h2 : eS.symm i ≠ b := fun h ↦ hib (by rw [← h, eS.apply_symm_apply])
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hia hib,
      eS.apply_symm_apply]
  have hdist_eq : ∀ θ : Equiv.Perm S,
      pureTranspositionDist S θ = pureTranspositionDist (Fin N) (Φ θ) := fun θ ↦ by
    simp only [pureTranspositionDist_def, Fintype.card_fin]
    congr 1
    refine Fintype.sum_equiv eS _ _ fun a ↦ ?_
    have herase : univ.erase (eS a) = (univ.erase a).map eS.toEmbedding := by
      ext i; simp only [mem_erase, mem_univ, and_true, mem_map, Equiv.toEmbedding_apply]
      exact ⟨fun hi ↦ ⟨eS.symm i, fun h ↦ hi (by rw [← h, eS.apply_symm_apply]),
          eS.apply_symm_apply i⟩,
        fun ⟨b, hba, hbi⟩ ↦ hbi ▸ eS.injective.ne hba⟩
    rw [herase, sum_map]
    refine sum_congr rfl fun b _ ↦ ?_
    have hiff : θ = Equiv.swap a b ↔ Φ θ = Equiv.swap (eS a) (eS b) := by
      rw [← hΦ_swap a b]
      exact ⟨fun h ↦ congrArg Φ h, fun h ↦ Φ.injective h⟩
    simp [hiff]
  have hconv_eq : ∀ (s : ℕ) (θ : Equiv.Perm S),
      TauCeti.groupConvPow (pureTranspositionDist S) s θ =
        TauCeti.groupConvPow (pureTranspositionDist (Fin N)) s (Φ θ) := by
    intro s
    induction s with
    | zero =>
      intro θ
      rw [TauCeti.groupConvPow_zero, TauCeti.groupConvPow_zero]
      by_cases hθ : θ = 1
      · subst hθ; simp
      · have hΦθ : Φ θ ≠ 1 := fun h ↦ hθ (Φ.injective (h.trans Φ.map_one.symm))
        simp [Pi.single_eq_of_ne hθ, Pi.single_eq_of_ne hΦθ]
    | succ s ih =>
      intro θ
      rw [TauCeti.groupConvPow_succ, TauCeti.groupConvPow_succ,
        TauCeti.groupConv_apply, TauCeti.groupConv_apply]
      refine Fintype.sum_equiv Φ.toEquiv _ _ fun y ↦ ?_
      change pureTranspositionDist S y *
          TauCeti.groupConvPow (pureTranspositionDist S) s (y⁻¹ * θ) =
        pureTranspositionDist (Fin N) (Φ y) *
          TauCeti.groupConvPow (pureTranspositionDist (Fin N)) s ((Φ y)⁻¹ * Φ θ)
      rw [hdist_eq y, ih (y⁻¹ * θ), map_mul, map_inv]
  have hheat_eq : ∀ σ : Equiv.Perm S,
      pureTranspositionHeatLaw S t σ = pureTranspositionHeatLaw (Fin N) t (Φ σ) := fun σ ↦ by
    have h1 := hasSum_pureTranspositionHeatLaw t σ
    have h2 := (hasSum_pureTranspositionHeatLaw t (Φ σ)).congr_fun fun s ↦ by
      rw [← hconv_eq s σ]
    exact h1.unique h2
  have hunif_eq : ∀ σ : Equiv.Perm S,
      permUniformProb S σ = permUniformProb (Fin N) (Φ σ) := fun σ ↦ by
    rw [permUniformProb_def, permUniformProb_def, Fintype.card_congr Φ.toEquiv]
  have hnorm_eq :
      weightedNormSq (permUniformProb S)
        (fun σ ↦ pureTranspositionHeatLaw S t σ / permUniformProb S σ - 1) =
      weightedNormSq (permUniformProb (Fin N))
        (fun ψ ↦ pureTranspositionHeatLaw (Fin N) t ψ / permUniformProb (Fin N) ψ - 1) := by
    rw [weightedNormSq_def, weightedNormSq_def]
    exact Fintype.sum_equiv Φ.toEquiv _ _ fun σ ↦ by
      change permUniformProb S σ * (pureTranspositionHeatLaw S t σ / permUniformProb S σ - 1) ^ 2 =
        permUniformProb (Fin N) (Φ σ) *
          (pureTranspositionHeatLaw (Fin N) t (Φ σ) / permUniformProb (Fin N) (Φ σ) - 1) ^ 2
      rw [hheat_eq σ, hunif_eq σ]
  rw [hnorm_eq]
  exact random_transposition_l2_fin hS ht

end PolymorphicTheorem

end Papers.arxiv_2610_09506
