module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Xu, "Affine Subspace Statistics in
   the Hypercube", arXiv:2604.13402 (v1), https://arxiv.org/abs/2604.13402v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13402.Prelims
public import Mathlib.Data.Nat.PadicValNat

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even Intersection Statistics, Bootstrapping, and Main Asymptotic Bound

This module formalizes the even-intersection upper bounds and bootstrapping analysis from
Zixuan Xu's *Affine Subspace Statistics in the Hypercube* (`arXiv:2604.13402v1`):

## Main declarations

- `hyperplanePts`, `hyperplanePts_def`, `mem_hyperplanePts`, `badDirFinset`,
  `badDirFinset_def`, `mem_badDirFinset`, `flatStat_succ_le_half_of_card_ne`,
  `badDirFinset_eq_fourier_support`, `flatStat_succ_eq_one_sub_badDirFinset`: hyperplane
  parametrization of `affFinset (d + 1) d` and Fourier-support characterization of bad
  directions.
- `fourier_vanish_coset_card_mul_eq`, `fourier_vanish_two_pow_dvd_card`: divisibility of `S.card`
  and coset-intersection equipartition whenever the unnormalized Fourier transform vanishes on
  nonzero vectors of a subspace `L`.
- `localFlatStat_le_half_of_card_ne`, `localFlatStat_even_le_of_card_eq`,
  `localFlatStat_even_le`, `flatStat_even_le`, `flatLimit_even_le_weak`: Bose–Burton upper
  bound on `localFlatStat`, `flatStat`, and `flatLimit`.
- `flatStat_even_recurrence`, `bootstrapFactor`, `bootstrapFactor_def`,
  `flatLimit_even_recurrence`, `flatLimit_le_bootstrap_tsum`: iterative bootstrapping recurrence
  for `flatLimit`.
- `flatLimit_even_le`, `tendsto_even_main_bound`, `eventually_flatLimit_even_le`,
  `flatLimit_even_one_sub_bounds`, `flatLimit_padicValNat_bounds`: main upper bound
  $\lambda^*(d, s) \le 1 - \frac{2}{3}(1 - 2^{-(d - k)}) 2^{-k} + 2 \cdot 2^{-2k}$, fixed-$k$
  $d \to \infty$ asymptotics, and two-sided $1 - \Theta(2^{-\nu_2(s)})$ bounds.

## Source correspondence

- Zixuan Xu, *Affine Subspace Statistics in the Hypercube*, `arXiv:2604.13402v1`:
  - Introduction and Section on even $s$: hyperplane Fourier support
    (`badDirFinset_eq_fourier_support`), subspace coset divisibility
    (`fourier_vanish_coset_card_mul_eq`, `fourier_vanish_two_pow_dvd_card`), Proposition on even
    $s$ (`flatStat_even_le`), bootstrapping recurrence (`flatLimit_le_bootstrap_tsum`), and
    Theorem on even $s$ (`flatLimit_even_le`, `tendsto_even_main_bound`,
    `eventually_flatLimit_even_le`, `flatLimit_even_one_sub_bounds`,
    `flatLimit_padicValNat_bounds`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13402

open Filter
open scoped Topology BigOperators

private lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma neg_eq_self_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    -x = x := by
  calc -x = (-1 : ZMod 2) • x := (neg_one_smul (ZMod 2) x).symm
    _ = (1 : ZMod 2) • x := by rw [show (-1 : ZMod 2) = 1 by decide]
    _ = x := one_smul (ZMod 2) x

private lemma sum_zmod2 (g : ZMod 2 → ℕ) : ∑ b : ZMod 2, g b = g 0 + g 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

section HyperplanesAndFourierSupport

/-- The hyperplane `{x : F2Vec m | dotProduct ξ x = b}` as a `Finset (F2Vec m)`. -/
def hyperplanePts {m : ℕ} (ξ : F2Vec m) (b : ZMod 2) : Finset (F2Vec m) :=
  Finset.univ.filter (fun x ↦ dotProduct ξ x = b)

/-- Definitional expansion of `hyperplanePts`. -/
lemma hyperplanePts_def {m : ℕ} (ξ : F2Vec m) (b : ZMod 2) :
    hyperplanePts ξ b = Finset.univ.filter (fun x ↦ dotProduct ξ x = b) := by rfl

/-- Membership characterization for `hyperplanePts`. -/
@[simp, grind =]
lemma mem_hyperplanePts {m : ℕ} {ξ : F2Vec m} {b : ZMod 2} {x : F2Vec m} :
    x ∈ hyperplanePts ξ b ↔ dotProduct ξ x = b := by
  rw [hyperplanePts_def, Finset.mem_filter]
  simp

private def hyperplaneSubspace {m : ℕ} (ξ : F2Vec m) (b : ZMod 2) :
    AffineSubspace (ZMod 2) (F2Vec m) where
  carrier := {x : F2Vec m | dotProduct ξ x = b}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, dotProduct_add,
      dotProduct_smul, dotProduct_sub, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
    rw [hp₁, hp₂, hp₃, sub_self, mul_zero, zero_add]

private lemma mem_hyperplaneSubspace {m : ℕ} {ξ : F2Vec m} {b : ZMod 2} {x : F2Vec m} :
    x ∈ hyperplaneSubspace ξ b ↔ dotProduct ξ x = b := Iff.rfl

private lemma exists_dotProduct_eq {m : ℕ} {ξ : F2Vec m} (hξ : ξ ≠ 0) (b : ZMod 2) :
    ∃ x₀ : F2Vec m, dotProduct ξ x₀ = b := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
  have hi₀' : ξ i₀ ≠ 0 := by simpa using hi₀
  have hi₁ : ξ i₀ = 1 := (zmod2_cases (ξ i₀)).resolve_left hi₀'
  refine ⟨Pi.single i₀ b, ?_⟩
  rw [dotProduct, Finset.sum_eq_single i₀]
  · simp [hi₁]
  · intro i _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro h
    exact (h (Finset.mem_univ i₀)).elim

private lemma hyperplaneSubspace_nonempty {m : ℕ} {ξ : F2Vec m} (hξ : ξ ≠ 0) (b : ZMod 2) :
    (hyperplaneSubspace ξ b : Set (F2Vec m)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := exists_dotProduct_eq hξ b
  exact ⟨x₀, hx₀⟩

private lemma direction_hyperplaneSubspace {m : ℕ} {ξ : F2Vec m} (hξ : ξ ≠ 0) (b : ZMod 2) :
    (hyperplaneSubspace ξ b).direction = Submodule.euclideanDual (Submodule.span (ZMod 2) {ξ}) := by
  obtain ⟨x₀, hx₀⟩ := exists_dotProduct_eq hξ b
  have hx₀' : x₀ ∈ hyperplaneSubspace ξ b := hx₀
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hx₀', vadd_eq_add, mem_hyperplaneSubspace,
    dotProduct_add, hx₀, Submodule.mem_euclideanDual_span]
  constructor
  · intro h y hy
    rw [Set.mem_singleton_iff.mp hy]
    calc dotProduct ξ v = dotProduct ξ v + b - b := (add_sub_cancel_right _ _).symm
      _ = b - b := by rw [h]
      _ = 0 := sub_self b
  · intro h
    have hv : dotProduct ξ v = 0 := h (Set.mem_singleton ξ)
    rw [hv, zero_add]

private lemma hyperplaneSubspace_mem_affFinset {d : ℕ} {ξ : F2Vec (d + 1)} (hξ : ξ ≠ 0)
    (b : ZMod 2) : hyperplaneSubspace ξ b ∈ affFinset (d + 1) d := by
  rw [mem_affFinset]
  refine ⟨hyperplaneSubspace_nonempty hξ b, ?_⟩
  rw [direction_hyperplaneSubspace hξ b, finrank_euclideanDual_f2Vec, finrank_span_singleton hξ]
  omega

private lemma hyperplaneSubspace_inj {d : ℕ} {ξ₁ ξ₂ : F2Vec (d + 1)} (hξ₁ : ξ₁ ≠ 0)
    (hξ₂ : ξ₂ ≠ 0) {b₁ b₂ : ZMod 2}
    (h : hyperplaneSubspace ξ₁ b₁ = hyperplaneSubspace ξ₂ b₂) : ξ₁ = ξ₂ ∧ b₁ = b₂ := by
  have hdir : (hyperplaneSubspace ξ₁ b₁).direction = (hyperplaneSubspace ξ₂ b₂).direction :=
    congrArg AffineSubspace.direction h
  rw [direction_hyperplaneSubspace hξ₁ b₁, direction_hyperplaneSubspace hξ₂ b₂] at hdir
  have hspan := Submodule.euclideanDual_injective hdir
  have hmem : ξ₁ ∈ Submodule.span (ZMod 2) {ξ₂} := by
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_singleton ξ₁)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hξ_eq : ξ₁ = ξ₂ := by
    rcases zmod2_cases c with rfl | rfl
    · simp only [zero_smul] at hc
      exact (hξ₁ hc.symm).elim
    · simpa using hc.symm
  refine ⟨hξ_eq, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hyperplaneSubspace_nonempty hξ₁ b₁
  have hx₀' : x₀ ∈ hyperplaneSubspace ξ₂ b₂ := h ▸ hx₀
  simp only [SetLike.mem_coe, mem_hyperplaneSubspace] at hx₀ hx₀'
  rw [← hx₀, ← hx₀', hξ_eq]

private lemma exists_hyperplaneSubspace_eq_of_mem_affFinset {d : ℕ}
    {Q : AffineSubspace (ZMod 2) (F2Vec (d + 1))} (hQ : Q ∈ affFinset (d + 1) d) :
    ∃ ξ : F2Vec (d + 1), ξ ≠ 0 ∧ ∃ b : ZMod 2, hyperplaneSubspace ξ b = Q := by
  obtain ⟨⟨x₀, hx₀⟩, hdimQ⟩ := mem_affFinset.mp hQ
  have hdual_dim : Module.finrank (ZMod 2) (Submodule.euclideanDual Q.direction) = 1 := by
    rw [finrank_euclideanDual_f2Vec, hdimQ]
    omega
  have hne_bot : Submodule.euclideanDual Q.direction ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdual_dim
    omega
  obtain ⟨ξ, hξ_mem, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan_le : Submodule.span (ZMod 2) {ξ} ≤ Submodule.euclideanDual Q.direction :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hξ_mem)
  have hspan_eq : Submodule.span (ZMod 2) {ξ} = Submodule.euclideanDual Q.direction :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hξ0, hdual_dim])
  have hdir_eq : Submodule.euclideanDual (Submodule.span (ZMod 2) {ξ}) = Q.direction := by
    rw [hspan_eq, Submodule.euclideanDual_euclideanDual]
  refine ⟨ξ, hξ0, dotProduct ξ x₀, ?_⟩
  ext x
  rw [mem_hyperplaneSubspace]
  constructor
  · intro hx
    have hsub : x - x₀ ∈ Submodule.euclideanDual (Submodule.span (ZMod 2) {ξ}) := by
      rw [Submodule.mem_euclideanDual_span]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy, dotProduct_sub, hx, sub_self]
    rw [hdir_eq] at hsub
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hsub hx₀
  · intro hx
    have hsub : x - x₀ ∈ Submodule.euclideanDual (Submodule.span (ZMod 2) {ξ}) := by
      rw [hdir_eq]
      exact AffineSubspace.vsub_mem_direction hx hx₀
    have hdot := Submodule.mem_euclideanDual_span.mp hsub (Set.mem_singleton ξ)
    rw [dotProduct_sub, sub_eq_zero] at hdot
    exact hdot

/-- The number of $d$-flats in `F2Vec (d + 1)` is `2 * (2 ^ (d + 1) - 1)`. -/
theorem card_affFinset_succ (d : ℕ) : (affFinset (d + 1) d).card = (2 ^ (d + 1) - 1) * 2 := by
  let dom : Finset (F2Vec (d + 1) × ZMod 2) :=
    (Finset.univ.erase (0 : F2Vec (d + 1))) ×ˢ (Finset.univ : Finset (ZMod 2))
  have hbij : dom.card = (affFinset (d + 1) d).card := by
    refine Finset.card_bij (fun p _ ↦ hyperplaneSubspace p.1 p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_erase] at hp
      exact hyperplaneSubspace_mem_affFinset hp.1.1 p.2
    · intro p₁ hp₁ p₂ hp₂ h
      rw [Finset.mem_product, Finset.mem_erase] at hp₁ hp₂
      obtain ⟨h1, h2⟩ := hyperplaneSubspace_inj hp₁.1.1 hp₂.1.1 h
      exact Prod.ext h1 h2
    · intro Q hQ
      obtain ⟨ξ, hξ, b, rfl⟩ := exists_hyperplaneSubspace_eq_of_mem_affFinset hQ
      exact ⟨(ξ, b), Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hξ, Finset.mem_univ _⟩, Finset.mem_univ _⟩, rfl⟩
  rw [← hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Finset.card_univ, card_f2Vec, ZMod.card]

private lemma card_inter_hyperplanePts_add {m : ℕ} (S : Finset (F2Vec m)) (ξ : F2Vec m) :
    (S ∩ hyperplanePts ξ 0).card + (S ∩ hyperplanePts ξ 1).card = S.card := by
  have hdisj : Disjoint (S ∩ hyperplanePts ξ 0) (S ∩ hyperplanePts ξ 1) := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    rw [Finset.mem_inter, mem_hyperplanePts] at hx₀ hx₁
    have h01 : (0 : ZMod 2) = 1 := hx₀.2.symm.trans hx₁.2
    exact (by decide : (0 : ZMod 2) ≠ 1) h01
  have hunion : (S ∩ hyperplanePts ξ 0) ∪ (S ∩ hyperplanePts ξ 1) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, mem_hyperplanePts]
    constructor
    · rintro (⟨hxS, _⟩ | ⟨hxS, _⟩) <;> exact hxS
    · intro hxS
      rcases zmod2_cases (dotProduct ξ x) with h0 | h1
      · exact Or.inl ⟨hxS, h0⟩
      · exact Or.inr ⟨hxS, h1⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_filter_affFinset_succ_eq_sum {d s : ℕ} (S : Finset (F2Vec (d + 1)))
    [∀ Q : AffineSubspace (ZMod 2) (F2Vec (d + 1)), DecidablePred (· ∈ Q)]
    [DecidablePred (fun Q : AffineSubspace (ZMod 2) (F2Vec (d + 1)) ↦
      (S.filter (· ∈ Q)).card = s)] :
    ((affFinset (d + 1) d).filter (fun Q ↦ (S.filter (· ∈ Q)).card = s)).card =
      ∑ ξ ∈ Finset.univ.erase (0 : F2Vec (d + 1)),
        (((if (S ∩ hyperplanePts ξ 0).card = s then 1 else 0) : ℕ) +
          if (S ∩ hyperplanePts ξ 1).card = s then 1 else 0) := by
  classical
  let dom : Finset (F2Vec (d + 1) × ZMod 2) :=
    (Finset.univ.erase (0 : F2Vec (d + 1))) ×ˢ (Finset.univ : Finset (ZMod 2))
  have hinter : ∀ (ξ : F2Vec (d + 1)) (b : ZMod 2),
      S.filter (· ∈ hyperplaneSubspace ξ b) = S ∩ hyperplanePts ξ b := by
    intro ξ b
    ext x
    simp [mem_hyperplaneSubspace]
  have hbij :
      (dom.filter (fun p ↦ (S ∩ hyperplanePts p.1 p.2).card = s)).card =
        ((affFinset (d + 1) d).filter (fun Q ↦ (S.filter (· ∈ Q)).card = s)).card := by
    refine Finset.card_bij (fun p _ ↦ hyperplaneSubspace p.1 p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp
      rw [Finset.mem_filter, Finset.filter_congr_decidable, hinter p.1 p.2]
      exact ⟨hyperplaneSubspace_mem_affFinset hp.1.1.1 p.2, hp.2⟩
    · intro p₁ hp₁ p₂ hp₂ h
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp₁ hp₂
      obtain ⟨h1, h2⟩ := hyperplaneSubspace_inj hp₁.1.1.1 hp₂.1.1.1 h
      exact Prod.ext h1 h2
    · intro Q hQ
      rw [Finset.mem_filter] at hQ
      obtain ⟨ξ, hξ, b, rfl⟩ := exists_hyperplaneSubspace_eq_of_mem_affFinset hQ.1
      refine ⟨(ξ, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hξ, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩, rfl⟩
      rw [← hinter]
      convert hQ.2
  rw [← hbij, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  exact sum_zmod2 (fun b ↦ if (S ∩ hyperplanePts ξ b).card = s then 1 else 0)

/-- The set of nonzero hyperplane directions `ξ : F2Vec (d + 1)` such that the linear
hyperplane `{x | dotProduct ξ x = 0}` does not meet `S` in `s` points. -/
def badDirFinset {d : ℕ} (s : ℕ) (S : Finset (F2Vec (d + 1))) : Finset (F2Vec (d + 1)) :=
  (Finset.univ.erase 0).filter (fun ξ ↦ (S ∩ hyperplanePts ξ 0).card ≠ s)

/-- Definitional expansion of `badDirFinset`. -/
lemma badDirFinset_def {d : ℕ} (s : ℕ) (S : Finset (F2Vec (d + 1))) :
    badDirFinset s S =
      (Finset.univ.erase 0).filter (fun ξ ↦ (S ∩ hyperplanePts ξ 0).card ≠ s) := by rfl

/-- Membership characterization for `badDirFinset`. -/
@[simp, grind =]
lemma mem_badDirFinset {d s : ℕ} {S : Finset (F2Vec (d + 1))} {ξ : F2Vec (d + 1)} :
    ξ ∈ badDirFinset s S ↔ ξ ≠ 0 ∧ (S ∩ hyperplanePts ξ 0).card ≠ s := by
  rw [badDirFinset_def, Finset.mem_filter, Finset.mem_erase]
  simp

/-- If `S : Finset (F2Vec (d + 1))` does not have cardinality `2 * s`, then at most half of the
$d$-flats in `F2Vec (d + 1)` intersect `S` in `s` points. -/
theorem flatStat_succ_le_half_of_card_ne {d s : ℕ} {S : Finset (F2Vec (d + 1))}
    (hS : S.card ≠ 2 * s) : flatStat (d + 1) d s S ≤ 1 / 2 := by
  classical
  have hsum_le :
      ((affFinset (d + 1) d).filter (fun Q ↦ (S.filter (· ∈ Q)).card = s)).card ≤
        2 ^ (d + 1) - 1 := by
    rw [card_filter_affFinset_succ_eq_sum]
    calc ∑ ξ ∈ Finset.univ.erase (0 : F2Vec (d + 1)),
          (((if (S ∩ hyperplanePts ξ 0).card = s then 1 else 0) : ℕ) +
            if (S ∩ hyperplanePts ξ 1).card = s then 1 else 0)
        ≤ ∑ _ξ ∈ Finset.univ.erase (0 : F2Vec (d + 1)), 1 := by
          refine Finset.sum_le_sum fun ξ _ ↦ ?_
          have hadd := card_inter_hyperplanePts_add S ξ
          by_cases h0 : (S ∩ hyperplanePts ξ 0).card = s <;>
            by_cases h1 : (S ∩ hyperplanePts ξ 1).card = s
          · exfalso; omega
          · simp [h0, h1]
          · simp [h0, h1]
          · simp [h0, h1]
      _ = 2 ^ (d + 1) - 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_f2Vec]
  rw [flatStat_eq_div, card_affFinset_succ]
  have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow (d + 1) 2 (by decide)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hcast :
      (((affFinset (d + 1) d).filter (fun Q ↦ (S.filter (· ∈ Q)).card = s)).card : ℝ) ≤
        (2 : ℝ) ^ (d + 1) - 1 := by
    have hnat :
        (((affFinset (d + 1) d).filter (fun Q ↦ (S.filter (· ∈ Q)).card = s)).card : ℝ) ≤
          ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hsum_le
    push_cast [hpow] at hnat
    exact hnat
  have hden : (((2 ^ (d + 1) - 1) * 2 : ℕ) : ℝ) = ((2 : ℝ) ^ (d + 1) - 1) * 2 := by
    push_cast [hpow]; rfl
  rw [hden, div_le_iff₀ (mul_pos hpos (by norm_num))]
  linarith

private lemma f2Fourier_indicator_eq_sub_hyperplanePts {m : ℕ} (S : Finset (F2Vec m))
    (ξ : F2Vec m) :
    f2Fourier (fun x ↦ if x ∈ S then (1 : ℝ) else 0) ξ =
      ((S ∩ hyperplanePts ξ 0).card : ℝ) - ((S ∩ hyperplanePts ξ 1).card : ℝ) := by
  rw [f2Fourier_apply]
  have hite : ∀ x : F2Vec m,
      (if x ∈ S then (1 : ℝ) else 0) * BooleanFunction.zmod2Sign (dotProduct ξ x) =
        if x ∈ S then BooleanFunction.zmod2Sign (dotProduct ξ x) else 0 := by
    intro x
    split_ifs <;> simp
  have hsum :
      ∑ x : F2Vec m,
          (if x ∈ S then (1 : ℝ) else 0) * BooleanFunction.zmod2Sign (dotProduct ξ x) =
        ∑ x ∈ S, BooleanFunction.zmod2Sign (dotProduct ξ x) := by
    simp_rw [hite]
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  have hdisj : Disjoint (S ∩ hyperplanePts ξ 0) (S ∩ hyperplanePts ξ 1) := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    rw [Finset.mem_inter, mem_hyperplanePts] at hx₀ hx₁
    exact (by decide : (0 : ZMod 2) ≠ 1) (hx₀.2.symm.trans hx₁.2)
  have hunion : (S ∩ hyperplanePts ξ 0) ∪ (S ∩ hyperplanePts ξ 1) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, mem_hyperplanePts]
    constructor
    · rintro (⟨hxS, _⟩ | ⟨hxS, _⟩) <;> exact hxS
    · intro hxS
      rcases zmod2_cases (dotProduct ξ x) with h0 | h1
      · exact Or.inl ⟨hxS, h0⟩
      · exact Or.inr ⟨hxS, h1⟩
  have h0 : ∑ _x ∈ S ∩ hyperplanePts ξ 0, (1 : ℝ) = ((S ∩ hyperplanePts ξ 0).card : ℝ) := by
    simp
  have h1 : ∑ _x ∈ S ∩ hyperplanePts ξ 1, (-1 : ℝ) = -((S ∩ hyperplanePts ξ 1).card : ℝ) := by
    simp
  have hs0 : ∑ x ∈ S ∩ hyperplanePts ξ 0, BooleanFunction.zmod2Sign (dotProduct ξ x) =
      ∑ _x ∈ S ∩ hyperplanePts ξ 0, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(mem_hyperplanePts.mp (Finset.mem_inter.mp hx).2), BooleanFunction.zmod2Sign_zero]
  have hs1 : ∑ x ∈ S ∩ hyperplanePts ξ 1, BooleanFunction.zmod2Sign (dotProduct ξ x) =
      ∑ _x ∈ S ∩ hyperplanePts ξ 1, (-1 : ℝ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(mem_hyperplanePts.mp (Finset.mem_inter.mp hx).2), BooleanFunction.zmod2Sign_one]
  rw [hsum]
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj, hs0, hs1, h0, h1, sub_eq_add_neg]

/-- When `S : Finset (F2Vec (d + 1))` has cardinality `2 * s`, the set of bad hyperplane
directions `badDirFinset s S` coincides with the nonzero Fourier support of the indicator
function of `S`. -/
theorem badDirFinset_eq_fourier_support {d s : ℕ} {S : Finset (F2Vec (d + 1))}
    (hS : S.card = 2 * s)
    [DecidablePred
      (fun ξ : F2Vec (d + 1) ↦ f2Fourier (fun x ↦ if x ∈ S then (1 : ℝ) else 0) ξ ≠ 0)] :
    badDirFinset s S =
      (Finset.univ.erase 0).filter
        (fun ξ ↦ f2Fourier (fun x ↦ if x ∈ S then (1 : ℝ) else 0) ξ ≠ 0) := by
  ext ξ
  rw [badDirFinset_def, Finset.mem_filter, Finset.mem_filter,
    f2Fourier_indicator_eq_sub_hyperplanePts]
  refine and_congr_right fun _ ↦ ?_
  have hadd := card_inter_hyperplanePts_add S ξ
  have heq :
      ((S ∩ hyperplanePts ξ 0).card : ℝ) - ((S ∩ hyperplanePts ξ 1).card : ℝ) = 0 ↔
        (S ∩ hyperplanePts ξ 0).card = s := by
    rw [sub_eq_zero, Nat.cast_inj]
    omega
  exact not_congr heq.symm

/-- When `S : Finset (F2Vec (d + 1))` has cardinality `2 * s`, `flatStat (d + 1) d s S` equals
`1 - (badDirFinset s S).card / (2 ^ (d + 1) - 1)`. -/
theorem flatStat_succ_eq_one_sub_badDirFinset {d s : ℕ} {S : Finset (F2Vec (d + 1))}
    (hS : S.card = 2 * s) :
    flatStat (d + 1) d s S =
      1 - ((badDirFinset s S).card : ℝ) / ((2 : ℝ) ^ (d + 1) - 1) := by
  classical
  let goodDir := (Finset.univ.erase (0 : F2Vec (d + 1))).filter
    (fun ξ ↦ (S ∩ hyperplanePts ξ 0).card = s)
  have hpart : goodDir.card + (badDirFinset s S).card = 2 ^ (d + 1) - 1 := by
    have hdisj : Disjoint goodDir (badDirFinset s S) := by
      rw [Finset.disjoint_left]
      intro ξ h1 h2
      rw [Finset.mem_filter] at h1
      rw [mem_badDirFinset] at h2
      exact h2.2 h1.2
    have hunion : goodDir ∪ badDirFinset s S = Finset.univ.erase (0 : F2Vec (d + 1)) := by
      ext ξ
      simp only [goodDir, badDirFinset_def, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_f2Vec]
  have hnum :
      ((affFinset (d + 1) d).filter (fun Q ↦ (S.filter (· ∈ Q)).card = s)).card =
        2 * goodDir.card := by
    rw [card_filter_affFinset_succ_eq_sum]
    have hcongr :
        ∑ ξ ∈ Finset.univ.erase (0 : F2Vec (d + 1)),
            (((if (S ∩ hyperplanePts ξ 0).card = s then 1 else 0) : ℕ) +
              if (S ∩ hyperplanePts ξ 1).card = s then 1 else 0) =
          ∑ ξ ∈ Finset.univ.erase (0 : F2Vec (d + 1)),
            (if (S ∩ hyperplanePts ξ 0).card = s then 2 else 0) := by
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      have hadd := card_inter_hyperplanePts_add S ξ
      have hiff : (S ∩ hyperplanePts ξ 1).card = s ↔ (S ∩ hyperplanePts ξ 0).card = s := by
        omega
      by_cases h0 : (S ∩ hyperplanePts ξ 0).card = s
      · simp [h0, hiff.mpr h0]
      · simp [h0, mt hiff.mp h0]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [flatStat_eq_div, hnum, card_affFinset_succ]
  have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow (d + 1) 2 (by decide)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hpart_r : (goodDir.card : ℝ) + ((badDirFinset s S).card : ℝ) = (2 : ℝ) ^ (d + 1) - 1 := by
    have hcast : ((goodDir.card + (badDirFinset s S).card : ℕ) : ℝ) =
        ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := congrArg Nat.cast hpart
    push_cast [hpow] at hcast
    exact hcast
  have hden : (((2 ^ (d + 1) - 1) * 2 : ℕ) : ℝ) = ((2 : ℝ) ^ (d + 1) - 1) * 2 := by
    push_cast [hpow]; rfl
  rw [Nat.cast_mul, Nat.cast_ofNat, hden]
  have hgood_r : (goodDir.card : ℝ) = (2 : ℝ) ^ (d + 1) - 1 - ((badDirFinset s S).card : ℝ) := by
    linarith
  rw [hgood_r]
  field_simp [hpos.ne']

end HyperplanesAndFourierSupport

section FourierCosetDivisibility

/-- Coset equipartition from Fourier vanishing: for any `m : ℕ`, `S : Finset (F2Vec m)`, and
subspace `L : Submodule (ZMod 2) (F2Vec m)` on whose nonzero vectors the unnormalized Fourier
transform of `1_S` vanishes, every coset `a₀ + L^⊥` contains `S.card / 2 ^ finrank L` points
of `S`. -/
theorem fourier_vanish_coset_card_mul_eq {m : ℕ} {S : Finset (F2Vec m)}
    {L : Submodule (ZMod 2) (F2Vec m)}
    (hL : ∀ ξ ∈ L, ξ ≠ 0 → f2Fourier (fun x ↦ if x ∈ S then (1 : ℝ) else 0) ξ = 0)
    (a₀ : F2Vec m)
    [DecidablePred (fun x : F2Vec m ↦ x - a₀ ∈ Submodule.euclideanDual L)] :
    (S.filter (fun x ↦ x - a₀ ∈ Submodule.euclideanDual L)).card * 2 ^ Module.finrank (ZMod 2) L =
      S.card := by
  classical
  let f : F2Vec m → ℝ := fun x ↦ if x ∈ S then (1 : ℝ) else 0
  let sumL : ℝ := ∑ ξ ∈ Finset.univ.filter (· ∈ L),
    f2Fourier f ξ * BooleanFunction.zmod2Sign (dotProduct ξ a₀)
  have hLHS : sumL = (S.card : ℝ) := by
    have h0_mem : (0 : F2Vec m) ∈ Finset.univ.filter (· ∈ L) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.zero_mem⟩
    have hsingle : sumL = f2Fourier f 0 * BooleanFunction.zmod2Sign (dotProduct 0 a₀) := by
      refine Finset.sum_eq_single (0 : F2Vec m) ?_ fun h0 ↦ (h0 h0_mem).elim
      intro ξ hξ hξ0
      rw [hL ξ (Finset.mem_filter.mp hξ).2 hξ0, zero_mul]
    rw [hsingle, zero_dotProduct, BooleanFunction.zmod2Sign_zero, mul_one, f2Fourier_eval_zero]
    simp [f]
  have hRHS : sumL =
      ((S.filter (fun x ↦ x - a₀ ∈ Submodule.euclideanDual L)).card : ℝ) *
        (2 : ℝ) ^ Module.finrank (ZMod 2) L := by
    have hexp : sumL = ∑ ξ ∈ Finset.univ.filter (· ∈ L), ∑ x ∈ S,
        BooleanFunction.zmod2Sign (dotProduct ξ (x - a₀)) := by
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [f2Fourier_apply, Finset.sum_mul]
      have hite : ∀ x : F2Vec m,
          (f x * BooleanFunction.zmod2Sign (dotProduct ξ x)) *
              BooleanFunction.zmod2Sign (dotProduct ξ a₀) =
            if x ∈ S then
              BooleanFunction.zmod2Sign (dotProduct ξ x) *
                BooleanFunction.zmod2Sign (dotProduct ξ a₀)
            else 0 := by
        intro x
        dsimp only [f]
        split_ifs <;> simp
      have hS_sum :
          ∑ x : F2Vec m,
              (f x * BooleanFunction.zmod2Sign (dotProduct ξ x)) *
                BooleanFunction.zmod2Sign (dotProduct ξ a₀) =
            ∑ x ∈ S,
              BooleanFunction.zmod2Sign (dotProduct ξ x) *
                BooleanFunction.zmod2Sign (dotProduct ξ a₀) := by
        simp_rw [hite]
        rw [← Finset.sum_filter]
        congr 1
        ext x
        simp
      rw [hS_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [dotProduct_sub, sub_eq_add_neg, neg_eq_self_zmod2, BooleanFunction.zmod2Sign_add]
    rw [hexp, Finset.sum_comm]
    have hinner :
        ∑ x ∈ S, ∑ ξ ∈ Finset.univ.filter (· ∈ L),
            BooleanFunction.zmod2Sign (dotProduct ξ (x - a₀)) =
          ∑ x ∈ S,
            (if x - a₀ ∈ Submodule.euclideanDual L then
              (2 : ℝ) ^ Module.finrank (ZMod 2) L else 0) :=
      Finset.sum_congr rfl fun x _ ↦ sum_zmod2Sign_dotProduct_submodule L (x - a₀)
    rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_congr_decidable]
  have hcast :
      (((S.filter (fun x ↦ x - a₀ ∈ Submodule.euclideanDual L)).card *
          2 ^ Module.finrank (ZMod 2) L : ℕ) : ℝ) = (S.card : ℝ) := by
    push_cast
    exact hRHS.symm.trans hLHS
  exact_mod_cast hcast

/-- Divisibility from Fourier vanishing: if the unnormalized Fourier transform of `1_S` vanishes
on `L \ {0}` for a subspace `L : Submodule (ZMod 2) (F2Vec m)`, then
`2 ^ Module.finrank (ZMod 2) L ∣ S.card`. -/
theorem fourier_vanish_two_pow_dvd_card {m : ℕ} {S : Finset (F2Vec m)}
    {L : Submodule (ZMod 2) (F2Vec m)}
    (hL : ∀ ξ ∈ L, ξ ≠ 0 → f2Fourier (fun x ↦ if x ∈ S then (1 : ℝ) else 0) ξ = 0) :
    2 ^ Module.finrank (ZMod 2) L ∣ S.card := by
  classical
  exact dvd_iff_exists_eq_mul_left.mpr
    ⟨(S.filter (fun x ↦ x - 0 ∈ Submodule.euclideanDual L)).card,
      (fourier_vanish_coset_card_mul_eq hL 0).symm⟩

end FourierCosetDivisibility

section PropositionEven

private lemma k_lt_d_of_eq_mul_two_pow {d s j k : ℕ} (hsd : s < 2 ^ d) (hj : Odd j)
    (hs_eq : s = j * 2 ^ k) : k < d := by
  have hj1 : 1 ≤ j := hj.pos
  have hpow : 2 ^ k < 2 ^ d := by
    calc 2 ^ k = 1 * 2 ^ k := (one_mul _).symm
      _ ≤ j * 2 ^ k := Nat.mul_le_mul_right _ hj1
      _ = s := hs_eq.symm
      _ < 2 ^ d := hsd
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow

private lemma not_two_pow_add_two_dvd_two_mul {s j k : ℕ} (hj : Odd j) (hs_eq : s = j * 2 ^ k) :
    ¬ 2 ^ (k + 2) ∣ 2 * s := by
  rintro ⟨m, hm⟩
  have h1 : 2 * s = j * 2 ^ (k + 1) := by rw [hs_eq, pow_succ']; ring
  have h2 : 2 ^ (k + 2) * m = (2 * m) * 2 ^ (k + 1) := by rw [pow_succ']; ring
  rw [h1, h2] at hm
  have hj_even : j = 2 * m := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hm
  have hnot : ¬ Even j := Nat.not_even_iff_odd.mpr hj
  exact hnot ⟨m, by rw [hj_even, two_mul]⟩

private lemma half_lt_one_sub_even_ratio {d k : ℕ} (hkd : k < d) :
    (1 / 2 : ℝ) < 1 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hpow_le : (2 : ℝ) ^ (d - k) ≤ (2 : ℝ) ^ d :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hmul : 2 * ((2 : ℝ) ^ (d - k) - 1) < (2 : ℝ) ^ (d + 1) - 1 := by
    rw [pow_succ']
    linarith
  have hdiv : ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  linarith

private lemma flatStat_succ_even_le_of_card_eq {d s j k : ℕ} (hsd : s < 2 ^ d) (hj : Odd j)
    (hs_eq : s = j * 2 ^ k) {S : Finset (F2Vec (d + 1))} (hS : S.card = 2 * s) :
    flatStat (d + 1) d s S ≤ 1 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1) := by
  classical
  have hkd : k < d := k_lt_d_of_eq_mul_two_pow hsd hj hs_eq
  have hndvd : ¬ 2 ^ (k + 2) ∣ 2 * s := not_two_pow_add_two_dvd_two_mul hj hs_eq
  have hblock :
      ∀ L : Submodule (ZMod 2) (F2Vec (d + 1)),
        Module.finrank (ZMod 2) L = k + 2 → ∃ ξ ∈ L, ξ ≠ 0 ∧ ξ ∈ badDirFinset s S := by
    intro L hL
    by_contra hnone
    push Not at hnone
    have hvan : ∀ ξ ∈ L, ξ ≠ 0 → f2Fourier (fun x ↦ if x ∈ S then (1 : ℝ) else 0) ξ = 0 := by
      intro ξ hξL hξ0
      have hnbad : ξ ∉ badDirFinset s S := hnone ξ hξL hξ0
      rw [badDirFinset_eq_fourier_support hS, Finset.mem_filter, Finset.mem_erase] at hnbad
      by_contra hne0
      exact hnbad ⟨⟨hξ0, Finset.mem_univ _⟩, hne0⟩
    have hdvd := fourier_vanish_two_pow_dvd_card hvan
    rw [hL, hS] at hdvd
    exact hndvd hdvd
  have hbb := bose_burton_f2_card (m := d + 1) (t := k + 2) (by omega) (by omega)
    (badDirFinset s S) hblock
  have h0_nmem : (0 : F2Vec (d + 1)) ∉ badDirFinset s S := by
    simp [mem_badDirFinset]
  rw [Finset.erase_eq_of_notMem h0_nmem, show d + 1 - (k + 2) + 1 = d - k by omega] at hbb
  have hpow1 : 1 ≤ 2 ^ (d - k) := Nat.one_le_pow (d - k) 2 (by decide)
  have hcast : ((2 : ℝ) ^ (d - k) - 1) ≤ ((badDirFinset s S).card : ℝ) := by
    have hnat : ((2 ^ (d - k) - 1 : ℕ) : ℝ) ≤ ((badDirFinset s S).card : ℝ) :=
      Nat.cast_le.mpr hbb
    push_cast [hpow1] at hnat
    exact hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  rw [flatStat_succ_eq_one_sub_badDirFinset hS]
  have hdiv : ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1) ≤
      ((badDirFinset s S).card : ℝ) / ((2 : ℝ) ^ (d + 1) - 1) :=
    div_le_div_of_nonneg_right hcast hpos.le
  linarith

private lemma card_filter_range_eq {n m : ℕ} {F : AffineSubspace (ZMod 2) (F2Vec n)}
    (ι : F2Vec m →ᵃ[ZMod 2] F2Vec n) (hι : Function.Injective ι)
    (hrange : Set.range ι = (F : Set (F2Vec n))) (A : Finset (F2Vec n))
    [DecidablePred (· ∈ F)] :
    (Finset.univ.filter (fun x : F2Vec m ↦ ι x ∈ A)).card = (A.filter (· ∈ F)).card := by
  refine Finset.card_bij (fun x _ ↦ ι x) ?_ (fun _ _ _ _ h ↦ hι h) ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.2, ?_⟩
    change ι x ∈ (F : Set (F2Vec n))
    rw [← hrange]
    exact Set.mem_range_self x
  · intro y hy
    rw [Finset.mem_filter] at hy
    have hyF : y ∈ Set.range ι := hrange ▸ hy.2
    obtain ⟨x, rfl⟩ := hyF
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1⟩, rfl⟩

/-- Local upper bound when the intersection size differs from `2 * s`: for a `(d + 1)`-flat `F`
in `F2Vec n` with `(A.filter (· ∈ F)).card ≠ 2 * s`, `localFlatStat n d s F A ≤ 1 / 2`. -/
theorem localFlatStat_le_half_of_card_ne {n d s : ℕ} {F : AffineSubspace (ZMod 2) (F2Vec n)}
    (hF : F ∈ affFinset n (d + 1)) (A : Finset (F2Vec n)) [DecidablePred (· ∈ F)]
    (hAF : (A.filter (· ∈ F)).card ≠ 2 * s) : localFlatStat n d s F A ≤ 1 / 2 := by
  obtain ⟨ι, hι, hrange⟩ := exists_affineMap_affFinset hF
  rw [localFlatStat_eq_flatStat_of_range ι hι hrange A]
  apply flatStat_succ_le_half_of_card_ne
  rwa [card_filter_range_eq ι hι hrange A]

/-- Local upper bound when the intersection has size `2 * s`: for `s < 2 ^ d`,
`s = j * 2 ^ k` with `j` odd, and a `(d + 1)`-flat `F` meeting `A` in `2 * s` points,
`localFlatStat n d s F A ≤ 1 - (2 ^ (d - k) - 1) / (2 ^ (d + 1) - 1)`. -/
theorem localFlatStat_even_le_of_card_eq {n d s j k : ℕ}
    (hsd : s < 2 ^ d) (hj : Odd j) (hs_eq : s = j * 2 ^ k)
    {F : AffineSubspace (ZMod 2) (F2Vec n)} (hF : F ∈ affFinset n (d + 1))
    (A : Finset (F2Vec n)) [DecidablePred (· ∈ F)] (hAF : (A.filter (· ∈ F)).card = 2 * s) :
    localFlatStat n d s F A ≤ 1 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1) := by
  obtain ⟨ι, hι, hrange⟩ := exists_affineMap_affFinset hF
  rw [localFlatStat_eq_flatStat_of_range ι hι hrange A]
  apply flatStat_succ_even_le_of_card_eq hsd hj hs_eq
  rw [card_filter_range_eq ι hι hrange A, hAF]

/-- Unconditional local bound on every `(d + 1)`-flat `F` when `s < 2 ^ d` and
`s = j * 2 ^ k` with `j` odd. -/
theorem localFlatStat_even_le {n d s j k : ℕ} (hsd : s < 2 ^ d)
    (hj : Odd j) (hs_eq : s = j * 2 ^ k) {F : AffineSubspace (ZMod 2) (F2Vec n)}
    (hF : F ∈ affFinset n (d + 1)) (A : Finset (F2Vec n)) :
    localFlatStat n d s F A ≤ 1 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1) := by
  classical
  by_cases hAF : (A.filter (· ∈ F)).card = 2 * s
  · exact localFlatStat_even_le_of_card_eq hsd hj hs_eq hF A hAF
  · exact (localFlatStat_le_half_of_card_ne hF A hAF).trans
      (half_lt_one_sub_even_ratio (k_lt_d_of_eq_mul_two_pow hsd hj hs_eq)).le

/-- Finite-`n` Bose–Burton upper bound for `s = j * 2 ^ k` (`s < 2 ^ d`, `d + 1 ≤ n`, `j` odd):
for any `A : Finset (F2Vec n)`,
`flatStat n d s A ≤ 1 - (2 ^ (d - k) - 1) / (2 ^ (d + 1) - 1)`. -/
theorem flatStat_even_le {n d s j k : ℕ} (hsd : s < 2 ^ d)
    (hdn : d + 1 ≤ n) (hj : Odd j) (hs_eq : s = j * 2 ^ k) (A : Finset (F2Vec n)) :
    flatStat n d s A ≤ 1 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1) := by
  rw [flatStat_eq_avg_localFlatStat (by omega : d ≤ d + 1) hdn A]
  have hpos : (0 : ℝ) < (affFinset n (d + 1)).card := Nat.cast_pos.mpr (card_affFinset_pos hdn)
  rw [div_le_iff₀ hpos]
  calc ∑ F ∈ affFinset n (d + 1), localFlatStat n d s F A
      ≤ ∑ _F ∈ affFinset n (d + 1),
          (1 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1)) :=
        Finset.sum_le_sum fun F hF ↦ localFlatStat_even_le hsd hj hs_eq hF A
    _ = (1 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1)) *
          ((affFinset n (d + 1)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Asymptotic limit form of the Bose–Burton upper bound:
`flatLimit d s ≤ 1 - (2 ^ (d - k) - 1) / (2 ^ (d + 1) - 1)`. -/
theorem flatLimit_even_le_weak {d s j k : ℕ} (hsd : s < 2 ^ d)
    (hj : Odd j) (hs_eq : s = j * 2 ^ k) :
    flatLimit d s ≤ 1 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1) :=
  (flatLimit_le_maxFlatStat (by omega : d ≤ d + 1)).trans
    (maxFlatStat_le_iff.mpr fun A ↦ flatStat_even_le hsd le_rfl hj hs_eq A)

end PropositionEven

section BootstrappingAndMainTheorem

/-- The bootstrapping contraction factor `1 / 2 - (2 ^ (d - k) - 1) / (2 ^ (d + i + 1) - 1)` at
step `i`. -/
noncomputable def bootstrapFactor (d k i : ℕ) : ℝ :=
  1 / 2 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + i + 1) - 1)

/-- Definitional expansion of `bootstrapFactor`. -/
lemma bootstrapFactor_def (d k i : ℕ) :
    bootstrapFactor d k i = 1 / 2 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + i + 1) - 1) := by
  rfl

/-- When `k < d`, `bootstrapFactor d k i` is strictly positive for every `i : ℕ`. -/
theorem bootstrapFactor_pos {d k : ℕ} (hkd : k < d) (i : ℕ) : 0 < bootstrapFactor d k i := by
  rw [bootstrapFactor_def]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d + i + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (d + i + 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hpow_le : (2 : ℝ) ^ (d - k + 1) ≤ (2 : ℝ) ^ (d + i + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hmul : 2 * ((2 : ℝ) ^ (d - k) - 1) < (2 : ℝ) ^ (d + i + 1) - 1 := by
    have hpow2 : (2 : ℝ) ^ (d - k + 1) = 2 * (2 : ℝ) ^ (d - k) := by rw [pow_succ']
    linarith
  have hdiv : ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + i + 1) - 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  linarith

/-- When `k < d`, `bootstrapFactor d k i < 1 / 2` for every `i : ℕ`. -/
theorem bootstrapFactor_lt_half {d k : ℕ} (hkd : k < d) (i : ℕ) :
    bootstrapFactor d k i < 1 / 2 := by
  rw [bootstrapFactor_def]
  have hnum : (0 : ℝ) < (2 : ℝ) ^ (d - k) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (d - k) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hden : (0 : ℝ) < (2 : ℝ) ^ (d + i + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (d + i + 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hdiv : 0 < ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + i + 1) - 1) := div_pos hnum hden
  linarith

/-- Finite-`n` bootstrapping recurrence:
`flatStat n d s A ≤ 1 / 2 + (1 / 2 - (2 ^ (d - k) - 1) / (2 ^ (d + 1) - 1)) *
flatStat n (d + 1) (2 * s) A`. -/
theorem flatStat_even_recurrence {n d s j k : ℕ} (hsd : s < 2 ^ d)
    (hdn : d + 1 ≤ n) (hj : Odd j) (hs_eq : s = j * 2 ^ k) (A : Finset (F2Vec n)) :
    flatStat n d s A ≤
      1 / 2 +
        (1 / 2 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1)) *
          flatStat n (d + 1) (2 * s) A := by
  classical
  let good := (affFinset n (d + 1)).filter (fun F ↦ (A.filter (· ∈ F)).card = 2 * s)
  let bad := (affFinset n (d + 1)).filter (fun F ↦ (A.filter (· ∈ F)).card ≠ 2 * s)
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_left]
    intro F hg hb
    rw [Finset.mem_filter] at hg hb
    exact hb.2 hg.2
  have hunion : good ∪ bad = affFinset n (d + 1) := by
    ext F
    simp only [good, bad, Finset.mem_union, Finset.mem_filter]
    tauto
  have hcard_add : good.card + bad.card = (affFinset n (d + 1)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard_add_r :
      (good.card : ℝ) + (bad.card : ℝ) = ((affFinset n (d + 1)).card : ℝ) := by
    exact_mod_cast hcard_add
  let r : ℝ := ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1)
  have hsum_split :
      ∑ F ∈ affFinset n (d + 1), localFlatStat n d s F A =
        (∑ F ∈ good, localFlatStat n d s F A) + ∑ F ∈ bad, localFlatStat n d s F A := by
    rw [← hunion, Finset.sum_union hdisj]
  have hgood_le : ∑ F ∈ good, localFlatStat n d s F A ≤ (good.card : ℝ) * (1 - r) := by
    calc ∑ F ∈ good, localFlatStat n d s F A
        ≤ ∑ _F ∈ good, (1 - r) := Finset.sum_le_sum fun F hF ↦ by
          rw [Finset.mem_filter] at hF
          exact localFlatStat_even_le_of_card_eq hsd hj hs_eq hF.1 A hF.2
      _ = (good.card : ℝ) * (1 - r) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbad_le : ∑ F ∈ bad, localFlatStat n d s F A ≤ (bad.card : ℝ) * (1 / 2) := by
    calc ∑ F ∈ bad, localFlatStat n d s F A
        ≤ ∑ _F ∈ bad, (1 / 2 : ℝ) := Finset.sum_le_sum fun F hF ↦ by
          rw [Finset.mem_filter] at hF
          exact localFlatStat_le_half_of_card_ne hF.1 A hF.2
      _ = (bad.card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (affFinset n (d + 1)).card := Nat.cast_pos.mpr (card_affFinset_pos hdn)
  have hstat_eq :
      flatStat n (d + 1) (2 * s) A = (good.card : ℝ) / ((affFinset n (d + 1)).card : ℝ) := by
    rw [flatStat_eq_div]
  rw [flatStat_eq_avg_localFlatStat (by omega : d ≤ d + 1) hdn A, hstat_eq, div_le_iff₀ hpos]
  have hbad_r : (bad.card : ℝ) = ((affFinset n (d + 1)).card : ℝ) - (good.card : ℝ) := by
    linarith
  have halg :
      (1 / 2 + (1 / 2 - r) * ((good.card : ℝ) / ((affFinset n (d + 1)).card : ℝ))) *
          ((affFinset n (d + 1)).card : ℝ) =
        (good.card : ℝ) * (1 - r) +
          (((affFinset n (d + 1)).card : ℝ) - (good.card : ℝ)) * (1 / 2) := by
    field_simp [hpos.ne']
    ring
  rw [halg, ← hbad_r]
  linarith

private lemma flatLimit_even_recurrence_zero {d s j k : ℕ}
    (hsd : s < 2 ^ d) (hj : Odd j) (hs_eq : s = j * 2 ^ k) :
    flatLimit d s ≤ 1 / 2 + bootstrapFactor d k 0 * flatLimit (d + 1) (2 * s) := by
  have hkd : k < d := k_lt_d_of_eq_mul_two_pow hsd hj hs_eq
  have hfac_nonneg : 0 ≤ bootstrapFactor d k 0 := (bootstrapFactor_pos hkd 0).le
  have hmax_rec : ∀ n ≥ d + 1,
      maxFlatStat n d s ≤ 1 / 2 + bootstrapFactor d k 0 * maxFlatStat n (d + 1) (2 * s) := by
    intro n hn
    refine maxFlatStat_le_iff.mpr fun A ↦ ?_
    have hrec := flatStat_even_recurrence hsd hn hj hs_eq A
    have hfac_eq :
        1 / 2 - ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1) = bootstrapFactor d k 0 := by
      rw [bootstrapFactor_def, add_zero]
    rw [hfac_eq] at hrec
    have hstat :=
      mul_le_mul_of_nonneg_left (flatStat_le_maxFlatStat n (d + 1) (2 * s) A) hfac_nonneg
    linarith
  have hrhs_tend :
      Tendsto (fun n ↦ 1 / 2 + bootstrapFactor d k 0 * maxFlatStat n (d + 1) (2 * s))
        atTop (𝓝 (1 / 2 + bootstrapFactor d k 0 * flatLimit (d + 1) (2 * s))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_maxFlatStat (d + 1) (2 * s)))
  exact le_of_tendsto_of_tendsto (tendsto_maxFlatStat d s) hrhs_tend
    (eventually_ge_atTop (d + 1) |>.mono hmax_rec)

/-- Limit bootstrapping recurrence:
`flatLimit (d + t) (2 ^ t * s) ≤ 1 / 2 + bootstrapFactor d k t *
flatLimit (d + t + 1) (2 ^ (t + 1) * s)`. -/
theorem flatLimit_even_recurrence {d s j k : ℕ} (hsd : s < 2 ^ d)
    (hj : Odd j) (hs_eq : s = j * 2 ^ k) (t : ℕ) :
    flatLimit (d + t) (2 ^ t * s) ≤
      1 / 2 + bootstrapFactor d k t * flatLimit (d + t + 1) (2 ^ (t + 1) * s) := by
  have h2t_pos : 0 < 2 ^ t := Nat.pow_pos (by decide)
  have htsd : 2 ^ t * s < 2 ^ (d + t) := by
    rw [pow_add, mul_comm (2 ^ d) (2 ^ t)]
    exact Nat.mul_lt_mul_of_pos_left hsd h2t_pos
  have hts_eq : 2 ^ t * s = j * 2 ^ (k + t) := by
    rw [hs_eq, pow_add]
    ring
  have hrec := flatLimit_even_recurrence_zero htsd hj hts_eq
  have hfac : bootstrapFactor (d + t) (k + t) 0 = bootstrapFactor d k t := by
    simp only [bootstrapFactor_def]
    rw [show d + t - (k + t) = d - k by omega, show d + t + 0 + 1 = d + t + 1 by omega]
  have hmul2 : 2 * (2 ^ t * s) = 2 ^ (t + 1) * s := by rw [pow_succ']; ring
  rwa [hfac, hmul2] at hrec

private lemma prod_bootstrapFactor_le {d k : ℕ} (hkd : k < d) (m : ℕ) :
    ∏ i ∈ Finset.range m, bootstrapFactor d k i ≤ (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, pow_succ]
    refine mul_le_mul ih (bootstrapFactor_lt_half hkd m).le
      (bootstrapFactor_pos hkd m).le (by positivity)

/-- Bootstrapping series upper bound:
`flatLimit d s ≤ (1 / 2) * ∑' m, ∏ i ∈ Finset.range m, bootstrapFactor d k i`. -/
theorem flatLimit_le_bootstrap_tsum {d s j k : ℕ} (hsd : s < 2 ^ d)
    (hj : Odd j) (hs_eq : s = j * 2 ^ k) :
    flatLimit d s ≤ (1 / 2 : ℝ) * ∑' m : ℕ, ∏ i ∈ Finset.range m, bootstrapFactor d k i := by
  have hkd : k < d := k_lt_d_of_eq_mul_two_pow hsd hj hs_eq
  have hpos : ∀ i : ℕ, 0 < bootstrapFactor d k i := bootstrapFactor_pos hkd
  have hprod_nonneg : ∀ m : ℕ, 0 ≤ ∏ i ∈ Finset.range m, bootstrapFactor d k i :=
    fun m ↦ Finset.prod_nonneg fun i _ ↦ (hpos i).le
  have hprod_le : ∀ m : ℕ, ∏ i ∈ Finset.range m, bootstrapFactor d k i ≤ (1 / 2 : ℝ) ^ m :=
    prod_bootstrapFactor_le hkd
  have hsumm : Summable (fun m : ℕ ↦ ∏ i ∈ Finset.range m, bootstrapFactor d k i) :=
    Summable.of_nonneg_of_le hprod_nonneg hprod_le summable_geometric_two
  have hiter : ∀ m : ℕ,
      flatLimit d s ≤
        (1 / 2 : ℝ) * (∑ l ∈ Finset.range m, ∏ i ∈ Finset.range l, bootstrapFactor d k i) +
          (∏ i ∈ Finset.range m, bootstrapFactor d k i) * flatLimit (d + m) (2 ^ m * s) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hrec := flatLimit_even_recurrence hsd hj hs_eq m
      have hmul := mul_le_mul_of_nonneg_left hrec (hprod_nonneg m)
      rw [mul_add, ← mul_assoc, ← Finset.prod_range_succ, add_assoc d m 1] at hmul
      rw [Finset.sum_range_succ, mul_add, add_assoc]
      calc flatLimit d s
          ≤ (1 / 2 : ℝ) * (∑ l ∈ Finset.range m, ∏ i ∈ Finset.range l, bootstrapFactor d k i) +
              (∏ i ∈ Finset.range m, bootstrapFactor d k i) * flatLimit (d + m) (2 ^ m * s) := ih
        _ ≤ (1 / 2 : ℝ) * (∑ l ∈ Finset.range m, ∏ i ∈ Finset.range l, bootstrapFactor d k i) +
              ((∏ i ∈ Finset.range m, bootstrapFactor d k i) * (1 / 2) +
                (∏ i ∈ Finset.range (m + 1), bootstrapFactor d k i) *
                  flatLimit (d + (m + 1)) (2 ^ (m + 1) * s)) := by
            linarith
        _ = (1 / 2 : ℝ) * (∑ l ∈ Finset.range m, ∏ i ∈ Finset.range l, bootstrapFactor d k i) +
              ((1 / 2 : ℝ) * (∏ i ∈ Finset.range m, bootstrapFactor d k i) +
                (∏ i ∈ Finset.range (m + 1), bootstrapFactor d k i) *
                  flatLimit (d + (m + 1)) (2 ^ (m + 1) * s)) := by ring
  have hrem_tend :
      Tendsto
        (fun m : ℕ ↦
          (∏ i ∈ Finset.range m, bootstrapFactor d k i) * flatLimit (d + m) (2 ^ m * s))
        atTop (𝓝 0) := by
    refine squeeze_zero ?_ ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    · intro m
      exact mul_nonneg (hprod_nonneg m) (flatLimit_nonneg _ _)
    · intro m
      calc (∏ i ∈ Finset.range m, bootstrapFactor d k i) * flatLimit (d + m) (2 ^ m * s)
          ≤ (∏ i ∈ Finset.range m, bootstrapFactor d k i) * 1 :=
            mul_le_mul_of_nonneg_left (flatLimit_le_one _ _) (hprod_nonneg m)
        _ = ∏ i ∈ Finset.range m, bootstrapFactor d k i := mul_one _
        _ ≤ (1 / 2 : ℝ) ^ m := hprod_le m
  have hsum_tend :
      Tendsto (fun m : ℕ ↦
        (1 / 2 : ℝ) * (∑ l ∈ Finset.range m, ∏ i ∈ Finset.range l, bootstrapFactor d k i) +
          (∏ i ∈ Finset.range m, bootstrapFactor d k i) * flatLimit (d + m) (2 ^ m * s))
        atTop
        (𝓝 ((1 / 2 : ℝ) * (∑' m : ℕ, ∏ i ∈ Finset.range m, bootstrapFactor d k i) + 0)) :=
    (tendsto_const_nhds.mul hsumm.hasSum.tendsto_sum_nat).add hrem_tend
  have hres := ge_of_tendsto hsum_tend (Eventually.of_forall hiter)
  simpa using hres

private lemma prod_one_sub_le_bonferroni_raw (u : ℕ → ℝ) (m : ℕ)
    (hu : ∀ i < m, 0 ≤ u i ∧ u i ≤ 1) :
    ∏ i ∈ Finset.range m, (1 - u i) ≤
      1 - (∑ i ∈ Finset.range m, u i) +
        ∑ i ∈ Finset.range m, ∑ r ∈ Finset.range i, u r * u i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hu' : ∀ i < m, 0 ≤ u i ∧ u i ≤ 1 := fun i hi ↦ hu i (Nat.lt_succ_of_lt hi)
    have hum : 0 ≤ u m ∧ u m ≤ 1 := hu m (Nat.lt_succ_self m)
    have hT_nonneg : 0 ≤ ∑ i ∈ Finset.range m, ∑ r ∈ Finset.range i, u r * u i :=
      Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun r hr ↦
        mul_nonneg (hu' r ((Finset.mem_range.mp hr).trans (Finset.mem_range.mp hi))).1
          (hu' i (Finset.mem_range.mp hi)).1
    have hmul := mul_le_mul_of_nonneg_right (ih hu') (sub_nonneg.mpr hum.2)
    have hTu : 0 ≤ (∑ i ∈ Finset.range m, ∑ r ∈ Finset.range i, u r * u i) * u m :=
      mul_nonneg hT_nonneg hum.1
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ← Finset.sum_mul]
    nlinarith

private lemma two_mul_sum_pair_le_sq (u : ℕ → ℝ) (m : ℕ) :
    2 * (∑ i ∈ Finset.range m, ∑ r ∈ Finset.range i, u r * u i) ≤
      (∑ i ∈ Finset.range m, u i) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Finset.sum_mul]
    nlinarith [sq_nonneg (u m)]

private lemma prod_one_sub_le_bonferroni (u : ℕ → ℝ) (m : ℕ)
    (hu : ∀ i < m, 0 ≤ u i ∧ u i ≤ 1) :
    ∏ i ∈ Finset.range m, (1 - u i) ≤
      1 - (∑ i ∈ Finset.range m, u i) + (1 / 2 : ℝ) * (∑ i ∈ Finset.range m, u i) ^ 2 := by
  have h1 := prod_one_sub_le_bonferroni_raw u m hu
  have h2 := two_mul_sum_pair_le_sq u m
  linarith

private lemma sum_half_pow_succ (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    ring

/-- Main upper bound for `s = j * 2 ^ k` (`s < 2 ^ d`, `j` odd):
`flatLimit d s ≤ 1 - (2 / 3) * (1 - 2 ^ (-(d - k))) * 2 ^ (-k) + 2 * 2 ^ (-2 * k)`. -/
theorem flatLimit_even_le {d s j k : ℕ} (hsd : s < 2 ^ d)
    (hj : Odd j) (hs_eq : s = j * 2 ^ k) :
    flatLimit d s ≤
      1 - (2 / 3 : ℝ) * (1 - (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ)))) * (2 : ℝ) ^ (-(k : ℤ)) +
        2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
  have hkd : k < d := k_lt_d_of_eq_mul_two_pow hsd hj hs_eq
  let a : ℕ → ℝ := fun i ↦ ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + i + 1) - 1)
  let u : ℕ → ℝ := fun i ↦ 2 * a i
  have hbf_eq : ∀ i : ℕ, bootstrapFactor d k i = (1 / 2 : ℝ) * (1 - u i) := fun i ↦ by
    rw [bootstrapFactor_def]
    dsimp only [u, a]
    ring
  have hu_bounds : ∀ i : ℕ, 0 ≤ u i ∧ u i ≤ 1 := fun i ↦ by
    have h0 := bootstrapFactor_pos hkd i
    have hhalf := bootstrapFactor_lt_half hkd i
    rw [hbf_eq i] at h0 hhalf
    constructor <;> linarith
  have ha_ub : ∀ i : ℕ, a i ≤ (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2 : ℝ) ^ (i + 1) := by
    intro i
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (d + i + 1) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (d + i + 1) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + i + 1) := by positivity
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + i + 1) := one_le_pow₀ (by norm_num)
    have hpow_split : (2 : ℝ) ^ (d - k) * (2 : ℝ) ^ (k + i + 1) = (2 : ℝ) ^ (d + i + 1) := by
      rw [← pow_add]
      congr 1; omega
    have hmul_le : ((2 : ℝ) ^ (d - k) - 1) * (2 : ℝ) ^ (k + i + 1) ≤ (2 : ℝ) ^ (d + i + 1) - 1 := by
      rw [sub_mul, one_mul, hpow_split]
      linarith
    have hdiv_le : a i ≤ ((2 : ℝ) ^ (k + i + 1))⁻¹ := by
      dsimp only [a]
      rw [div_le_iff₀ hden_pos, mul_comm]
      calc (2 : ℝ) ^ (d - k) - 1
          = ((2 : ℝ) ^ (d - k) - 1) * (2 : ℝ) ^ (k + i + 1) * ((2 : ℝ) ^ (k + i + 1))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hpow_pos.ne', mul_one]
        _ ≤ ((2 : ℝ) ^ (d + i + 1) - 1) * ((2 : ℝ) ^ (k + i + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hmul_le (inv_pos.mpr hpow_pos).le
    have hrhs : (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2 : ℝ) ^ (i + 1) = ((2 : ℝ) ^ (k + i + 1))⁻¹ := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, ← mul_inv, ← pow_add, add_assoc]
    rwa [hrhs]
  let C : ℝ := (1 - (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ)))) * (2 : ℝ) ^ (-(k : ℤ))
  have ha_lb : ∀ i : ℕ, C * (1 / 2 : ℝ) ^ (i + 1) ≤ a i := by
    intro i
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (d + i + 1) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (d + i + 1) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (d + i + 1) := by positivity
    have hnum_nn : 0 ≤ (2 : ℝ) ^ (d - k) - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (d - k) := one_le_pow₀ (by norm_num)
      linarith
    have hdiv_le : ((2 : ℝ) ^ (d - k) - 1) / (2 : ℝ) ^ (d + i + 1) ≤ a i :=
      div_le_div_of_nonneg_left hnum_nn hden_pos (by linarith)
    have hC_eq : C * (1 / 2 : ℝ) ^ (i + 1) = ((2 : ℝ) ^ (d - k) - 1) / (2 : ℝ) ^ (d + i + 1) := by
      dsimp only [C]
      have hpow_id : (2 : ℝ) ^ (d - k) * (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ))) = 1 := by
        rw [← zpow_natCast (2 : ℝ) (d - k), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have hexp : ((d - k : ℕ) : ℤ) + -((d : ℤ) - (k : ℤ)) = 0 := by omega
        rw [hexp, zpow_zero]
      have hdiff : 1 - (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ))) =
          ((2 : ℝ) ^ (d - k) - 1) * (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ))) := by
        rw [sub_mul, hpow_id, one_mul]
      have hpow_d :
          (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ))) * (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2 : ℝ) ^ (i + 1) =
            ((2 : ℝ) ^ (d + i + 1))⁻¹ := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), one_div, inv_pow,
          ← zpow_natCast (2 : ℝ) (i + 1), ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [← zpow_natCast (2 : ℝ) (d + i + 1), ← zpow_neg]
        congr 1; omega
      calc (1 - (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ)))) * (2 : ℝ) ^ (-(k : ℤ)) *
            (1 / 2 : ℝ) ^ (i + 1)
          = ((2 : ℝ) ^ (d - k) - 1) * ((2 : ℝ) ^ (-((d : ℤ) - (k : ℤ))) *
              (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2 : ℝ) ^ (i + 1)) := by
            rw [hdiff]; ring
        _ = ((2 : ℝ) ^ (d - k) - 1) / (2 : ℝ) ^ (d + i + 1) := by
            rw [hpow_d, div_eq_mul_inv]
    rwa [hC_eq]
  have hsum_u_ub : ∀ m : ℕ, ∑ i ∈ Finset.range m, u i ≤ 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
    intro m
    calc ∑ i ∈ Finset.range m, u i
        ≤ ∑ i ∈ Finset.range m, 2 * ((2 : ℝ) ^ (-(k : ℤ)) * (1 / 2 : ℝ) ^ (i + 1)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ha_ub i) (by norm_num)
      _ = 2 * (2 : ℝ) ^ (-(k : ℤ)) * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
      _ = 2 * (2 : ℝ) ^ (-(k : ℤ)) * (1 - (1 / 2 : ℝ) ^ m) := by rw [sum_half_pow_succ]
      _ ≤ 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
          have h0 : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
          have h1 : 1 - (1 / 2 : ℝ) ^ m ≤ 1 := by
            have : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
            linarith
          nlinarith
  have hsum_u_lb : ∀ m : ℕ, 2 * C * (1 - (1 / 2 : ℝ) ^ m) ≤ ∑ i ∈ Finset.range m, u i := by
    intro m
    calc 2 * C * (1 - (1 / 2 : ℝ) ^ m)
        = 2 * C * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) := by rw [sum_half_pow_succ]
      _ = ∑ i ∈ Finset.range m, 2 * (C * (1 / 2 : ℝ) ^ (i + 1)) := by
          simp_rw [mul_assoc, Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range m, u i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ha_lb i) (by norm_num)
  let E : ℝ := (2 : ℝ) ^ (-(2 * (k : ℤ)))
  have hE_eq : (1 / 2 : ℝ) * (2 * (2 : ℝ) ^ (-(k : ℤ))) ^ 2 = 2 * E := by
    have hsq : ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 = E := by
      dsimp only [E]
      rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    linarith
  let g : ℕ → ℝ := fun m ↦
    (1 / 2 : ℝ) * (1 + 2 * E) * (1 / 2 : ℝ) ^ m - C * ((1 / 2 : ℝ) ^ m - (1 / 4 : ℝ) ^ m)
  have hterm_le : ∀ m : ℕ, (1 / 2 : ℝ) * ∏ i ∈ Finset.range m, bootstrapFactor d k i ≤ g m := by
    intro m
    have hprod_eq : ∏ i ∈ Finset.range m, bootstrapFactor d k i =
        (1 / 2 : ℝ) ^ m * ∏ i ∈ Finset.range m, (1 - u i) := by
      simp_rw [hbf_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hbonf := prod_one_sub_le_bonferroni u m fun i _ ↦ hu_bounds i
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range m, u i :=
      Finset.sum_nonneg fun i _ ↦ (hu_bounds i).1
    have hsq_le : (1 / 2 : ℝ) * (∑ i ∈ Finset.range m, u i) ^ 2 ≤ 2 * E := by
      rw [← hE_eq]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [hsum_u_ub m]) (hsum_u_ub m)) (by norm_num)
    have hbonf' : ∏ i ∈ Finset.range m, (1 - u i) ≤ 1 + 2 * E - 2 * C * (1 - (1 / 2 : ℝ) ^ m) := by
      linarith [hsum_u_lb m]
    have hpow_m : (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = (1 / 4 : ℝ) ^ m := by
      rw [← mul_pow]
      norm_num
    rw [hprod_eq]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbonf' hnonneg
    dsimp only [g]
    calc (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * ∏ i ∈ Finset.range m, (1 - u i))
        = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * ∏ i ∈ Finset.range m, (1 - u i) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * (1 + 2 * E - 2 * C * (1 - (1 / 2 : ℝ) ^ m)) := hmul
      _ = (1 / 2 : ℝ) * (1 + 2 * E) * (1 / 2 : ℝ) ^ m -
            C * ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) := by ring
      _ = (1 / 2 : ℝ) * (1 + 2 * E) * (1 / 2 : ℝ) ^ m -
            C * ((1 / 2 : ℝ) ^ m - (1 / 4 : ℝ) ^ m) := by rw [hpow_m]
  have h14 : HasSum (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m) (4 / 3) := by
    convert hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1) using 1
    norm_num
  have hg_hasSum : HasSum g ((1 / 2 : ℝ) * (1 + 2 * E) * 2 - C * (2 - 4 / 3)) :=
    (hasSum_geometric_two.mul_left ((1 / 2 : ℝ) * (1 + 2 * E))).sub
      ((hasSum_geometric_two.sub h14).mul_left C)
  have hprod_nonneg : ∀ m : ℕ, 0 ≤ ∏ i ∈ Finset.range m, bootstrapFactor d k i :=
    fun m ↦ Finset.prod_nonneg fun i _ ↦ (bootstrapFactor_pos hkd i).le
  have hsumm : Summable (fun m : ℕ ↦ ∏ i ∈ Finset.range m, bootstrapFactor d k i) :=
    Summable.of_nonneg_of_le hprod_nonneg (prod_bootstrapFactor_le hkd) summable_geometric_two
  have htsum_le :
      (1 / 2 : ℝ) * ∑' m : ℕ, ∏ i ∈ Finset.range m, bootstrapFactor d k i ≤
        (1 / 2 : ℝ) * (1 + 2 * E) * 2 - C * (2 - 4 / 3) := by
    rw [← tsum_mul_left, ← hg_hasSum.tsum_eq]
    exact (hsumm.mul_left (1 / 2 : ℝ)).tsum_le_tsum hterm_le hg_hasSum.summable
  have hval :
      (1 / 2 : ℝ) * (1 + 2 * E) * 2 - C * (2 - 4 / 3) =
        1 - (2 / 3 : ℝ) * (1 - (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ)))) * (2 : ℝ) ^ (-(k : ℤ)) +
          2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) := by
    dsimp only [C, E]
    ring
  exact (flatLimit_le_bootstrap_tsum hsd hj hs_eq).trans (hval ▸ htsum_le)

/-- Fixed-`k`, `d → ∞` convergence of the explicit bootstrapping upper bound to
`1 - (2 / 3) * 2 ^ (-k) + 2 * 2 ^ (-2 * k)`. -/
theorem tendsto_even_main_bound (k : ℕ) :
    Tendsto
      (fun d : ℕ ↦
        1 - (2 / 3 : ℝ) * (1 - (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ)))) * (2 : ℝ) ^ (-(k : ℤ)) +
          2 * (2 : ℝ) ^ (-(2 * (k : ℤ))))
      atTop
      (𝓝 (1 - (2 / 3 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) + 2 * (2 : ℝ) ^ (-(2 * (k : ℤ))))) := by
  have hinv_pow : Tendsto (fun d : ℕ ↦ (2⁻¹ : ℝ) ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2dk : Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ)))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ (k : ℤ) * (2⁻¹ : ℝ) ^ d) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ (k : ℤ))).mul hinv_pow
    refine hmul.congr fun d ↦ ?_
    rw [inv_pow, ← zpow_natCast (2 : ℝ) d, ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  have hlim :
      Tendsto
        (fun d : ℕ ↦
          1 - (2 / 3 : ℝ) * (1 - (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ)))) * (2 : ℝ) ^ (-(k : ℤ)) +
            2 * (2 : ℝ) ^ (-(2 * (k : ℤ))))
        atTop
        (𝓝 (1 - (2 / 3 : ℝ) * (1 - 0) * (2 : ℝ) ^ (-(k : ℤ)) +
          2 * (2 : ℝ) ^ (-(2 * (k : ℤ))))) :=
    ((tendsto_const_nhds.sub
      (((tendsto_const_nhds.mul (tendsto_const_nhds.sub h2dk))).mul
        tendsto_const_nhds))).add tendsto_const_nhds
  simpa using hlim

/-- Asymptotic upper bound for fixed `k` as `d → ∞`: eventually
`flatLimit d s ≤ 1 - (2 / 3) * 2 ^ (-k) + 2 * 2 ^ (-2 * k) + ε` for all `s = j * 2 ^ k`
with `1 < s < 2 ^ d` and `j` odd. -/
theorem eventually_flatLimit_even_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ s j : ℕ, 1 < s → s < 2 ^ d → Odd j → s = j * 2 ^ k →
      flatLimit d s ≤
        1 - (2 / 3 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) + 2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) + ε := by
  let L : ℝ := 1 - (2 / 3 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) + 2 * (2 : ℝ) ^ (-(2 * (k : ℤ)))
  have hL_lt : L < L + ε := lt_add_of_pos_right L hε
  have hlt : ∀ᶠ d : ℕ in atTop,
      1 - (2 / 3 : ℝ) * (1 - (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ)))) * (2 : ℝ) ^ (-(k : ℤ)) +
        2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) < L + ε :=
    (tendsto_even_main_bound k).eventually (gt_mem_nhds hL_lt)
  filter_upwards [hlt] with d hbd s j _ hsd hj hs_eq
  exact (flatLimit_even_le hsd hj hs_eq).trans hbd.le

/-- Two-sided `1 - Θ(2 ^ (-k))` bounds: for `s < 2 ^ d` and
`s = j * 2 ^ k` with `j` odd,
`1 - 2 ^ (-k) ≤ flatLimit d s ≤ 1 - (1 / 4) * 2 ^ (-k)`. -/
theorem flatLimit_even_one_sub_bounds {d s j k : ℕ} (hsd : s < 2 ^ d)
    (hj : Odd j) (hs_eq : s = j * 2 ^ k) :
    1 - (2 : ℝ) ^ (-(k : ℤ)) ≤ flatLimit d s ∧
      flatLimit d s ≤ 1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
  refine ⟨flatLimit_ge_one_sub_two_pow_neg hj hs_eq hsd.le, ?_⟩
  have hkd : k < d := k_lt_d_of_eq_mul_two_pow hsd hj hs_eq
  have hweak := flatLimit_even_le_weak hsd hj hs_eq
  have hnum_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (d - k) ≤ (2 : ℝ) ^ (d - k) - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (d - k) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (d - k) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hnum_nn : 0 ≤ (2 : ℝ) ^ (d - k) - 1 := by
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (d - k) by positivity]
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hden_le : (2 : ℝ) ^ (d + 1) - 1 ≤ (2 : ℝ) ^ (d + 1) := by linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  have hratio_ge :
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
        ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1) := by
    have h1 : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
        ((1 / 2 : ℝ) * (2 : ℝ) ^ (d - k)) / (2 : ℝ) ^ (d + 1) := by
      have hsub : (2 : ℝ) ^ (d - k) * (2 : ℝ) ^ (-(d : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ) (d - k), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [← hsub, pow_succ', zpow_neg, zpow_natCast]
      ring
    rw [h1]
    calc ((1 / 2 : ℝ) * (2 : ℝ) ^ (d - k)) / (2 : ℝ) ^ (d + 1)
        ≤ ((2 : ℝ) ^ (d - k) - 1) / (2 : ℝ) ^ (d + 1) :=
          div_le_div_of_nonneg_right hnum_ge hpow_pos.le
      _ ≤ ((2 : ℝ) ^ (d - k) - 1) / ((2 : ℝ) ^ (d + 1) - 1) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
  linarith

/-- Two-sided $2$-adic valuation form of Theorem 1.1: for `1 < s < 2 ^ d` with `Even s`,
letting `k = padicValNat 2 s`, we have `1 ≤ k`,
`flatLimit d s ≤ 1 - (2 / 3) * (1 - 2 ^ (-(d - k))) * 2 ^ (-k) + 2 * 2 ^ (-2 * k)`, and
`1 - 2 ^ (-k) ≤ flatLimit d s ≤ 1 - (1 / 4) * 2 ^ (-k)`. -/
theorem flatLimit_padicValNat_bounds {d s : ℕ} (hs1 : 1 < s) (hsd : s < 2 ^ d)
    (hs_even : Even s) :
    let k := padicValNat 2 s
    1 ≤ k ∧
      flatLimit d s ≤
        1 - (2 / 3 : ℝ) * (1 - (2 : ℝ) ^ (-((d : ℤ) - (k : ℤ)))) * (2 : ℝ) ^ (-(k : ℤ)) +
          2 * (2 : ℝ) ^ (-(2 * (k : ℤ))) ∧
      1 - (2 : ℝ) ^ (-(k : ℤ)) ≤ flatLimit d s ∧
      flatLimit d s ≤ 1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
  have hs0 : s ≠ 0 := by omega
  have hodd : Odd (Nat.divMaxPow s 2) :=
    Nat.not_even_iff_odd.mp fun hev ↦
      Nat.not_dvd_divMaxPow (by decide) hs0 (even_iff_two_dvd.mp hev)
  have hmul : s = Nat.divMaxPow s 2 * 2 ^ padicValNat 2 s :=
    (Nat.divMaxPow_mul_pow_padicValNat 2 s).symm
  have hk1 : 1 ≤ padicValNat 2 s := by
    rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hs0, pow_one]
    exact even_iff_two_dvd.mp hs_even
  have hub := flatLimit_even_le hsd hodd hmul
  have h2b := flatLimit_even_one_sub_bounds hsd hodd hmul
  exact ⟨hk1, hub, h2b.1, h2b.2⟩

end BootstrappingAndMainTheorem

end Papers.arxiv_2604_13402
