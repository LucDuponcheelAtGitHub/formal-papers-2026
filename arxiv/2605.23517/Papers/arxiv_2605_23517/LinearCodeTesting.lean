module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Stade, "Probabilistically checkable
   proofs for the Existential Theory of the Reals", arXiv:2605.23517,
   https://arxiv.org/abs/2605.23517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_23517.Defs
public import PaperLib.InformationTheory.Coding.MidpointCode
public import PaperLib.LinearAlgebra.Matrix.BoundedKernelBasis

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Midpoint Code Recalls, Multilinear Real Code, and Uniform Linear Tests (Sections 6, 7.1, 8.1)

This module recalls the abelian-group midpoint code and integer kernel-basis pillars from
`PaperLib` (**Lemmas 15–19**), proves the affine-grid DeMillo–Lipton–Schwartz–Zippel bound
(**Lemma 22 / `lem:schwartzzippel`**) together with distance, `{-1, 0, 1}^n` agreement, and
algebraic-subfield `RealBoxAlg d` subset decoding for the multilinear encoding `encodeRealTuple`,
and flattens multiplicative and shifted-additive linear tests onto a uniform coin space `Fin R` of
4-query `C(q)` local tests (`LocalCqTest`, `mkUnifLinearTest`).
-/

public section

namespace Papers.arxiv_2605_23517

open PaperLib PaperLib.InformationTheory PaperLib.Matrix
open scoped BigOperators Matrix

/-! ### Section 6 & Section 7.1 Recalls (Lemmas 15, 16, 17, 18, 19) -/

/-- **Lemma 15 (`lem:gridfraction`, `main.tex` L775–785)**: for `x` chosen uniformly at random in
`Grid n k = {0, …, k}^n` and any `d : Fin n → ℤ`, the fraction of `x` with `x + d ∈ {0, …, k}^n`
is at least `1 - ‖d‖₁ / (k + 1)`. -/
theorem grid_fraction (n k : ℕ) (d : Fin n → ℤ) :
    1 - (vecL1 d : ℝ) / ((k : ℝ) + 1) ≤
      ((Finset.univ.filter fun x : Grid n k ↦ inGrid k (gridToInt x + d)).card : ℝ) /
        (Fintype.card (Grid n k) : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card (Grid n k) := by rw [card_grid]; positivity
  rw [le_div_iff₀ hpos]
  exact grid_shift_inGrid_card_ge n k d

/-- **Lemma 16 (`lem:Bdefinedness`, `main.tex` L789–833)**: if the midpoint test on
`A : Grid n k₁ → G` (`k₂ ≥ 4 ⌈δ⁻¹⌉ r`, `k₁ ≥ 8 ⌈δ⁻¹⌉ n k₂`, `δ ∈ (0, 1]`) passes with probability
at least `1 - δ / 4` and `‖d‖₁ ≤ r`, then both `x + d ∈ {0, …, k₁}^n` and
`A(x + d) - A(x) = B(d)` hold for at least a `1 - δ` fraction of `x ∈ {0, …, k₁}^n`. -/
theorem plurality_diff_definedness {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n r k₁ k₂ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hk₂ : 4 * Nat.ceil (1 / δ) * r ≤ k₂) (hk₁ : 8 * Nat.ceil (1 / δ) * n * k₂ ≤ k₁)
    (A : Grid n k₁ → G) (hpass : 1 - δ / 4 ≤ midpointPassProb k₂ A)
    {d : Fin n → ℤ} (hd : vecL1 d ≤ (r : ℤ)) :
    (1 - δ) * (Fintype.card (Grid n k₁) : ℝ) ≤
      (PaperLib.InformationTheory.diffCount A d (pluralityDiff A d) : ℝ) :=
  pluralityDiff_good_card_ge hδ0 hδ1 hk₂ hk₁ A hpass hd

/-- **Lemma 17 (`lem:Blinearity`, `main.tex` L837–847)**: for `0 < δ ≤ 1 / 4`, if the midpoint test
passes with probability at least `1 - δ / 4`, then for any `d₁, d₂, d₃ ∈ ℤ^n` with
`d₁ + d₂ = d₃` and `‖d_i‖₁ ≤ r`, `B(d₁) + B(d₂) = B(d₃)`. -/
theorem plurality_diff_linearity {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n r k₁ k₂ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hk₂ : 4 * Nat.ceil (1 / δ) * r ≤ k₂) (hk₁ : 8 * Nat.ceil (1 / δ) * n * k₂ ≤ k₁)
    (A : Grid n k₁ → G) (hpass : 1 - δ / 4 ≤ midpointPassProb k₂ A)
    {d₁ d₂ d₃ : Fin n → ℤ} (hsum : d₁ + d₂ = d₃)
    (hd₁ : vecL1 d₁ ≤ (r : ℤ)) (hd₂ : vecL1 d₂ ≤ (r : ℤ)) (hd₃ : vecL1 d₃ ≤ (r : ℤ)) :
    pluralityDiff A d₁ + pluralityDiff A d₂ = pluralityDiff A d₃ :=
  pluralityDiff_add hδ0 hδ4 hk₂ hk₁ A hpass hsum hd₁ hd₂ hd₃

/-- Corollary of Lemma 17 (`main.tex` L849): `B(d) = ∑ i, d_i • B(e_i)` for every `‖d‖₁ ≤ r`. -/
theorem plurality_diff_linear_comb {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n r k₁ k₂ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hk₂ : 4 * Nat.ceil (1 / δ) * r ≤ k₂) (hk₁ : 8 * Nat.ceil (1 / δ) * n * k₂ ≤ k₁)
    (A : Grid n k₁ → G) (hpass : 1 - δ / 4 ≤ midpointPassProb k₂ A)
    {d : Fin n → ℤ} (hd : vecL1 d ≤ (r : ℤ)) :
    pluralityDiff A d = ∑ i : Fin n, d i • pluralityDiff A (Pi.single i 1) :=
  pluralityDiff_eq_sum_zsmul hδ0 hδ4 hk₂ hk₁ A hpass hd

/-- **Lemma 18 (`lem:lineartest`, `main.tex` L875–889)**: if the linear test on `(M, α, A)` passes
with probability at least `1 - ε` where `0 ≤ ε ≤ 1 / 32`, then there exists `β` in the image of
`g ↦ M • g` agreeing with `α` on at least a `1 - 4ε` fraction of indices `i ∈ {0, …, m - 1}`. -/
theorem linear_test_soundness {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m d r k₁ k₂ : ℕ} (hk₂ : 16 * r ≤ k₂) (hk₁ : 32 * d * k₂ ≤ k₁)
    (M : _root_.Matrix (Fin m) (Fin d) ℤ) (α : Fin m → G) (A : Grid d k₁ → G)
    (hM : ∀ i : Fin m, vecL1 (M i) ≤ (r : ℤ)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 32)
    (hpass : 1 - ε ≤ linearTestPassProb k₂ M α A) :
    ∃ g : Fin d → G,
      (1 - 4 * ε) * (m : ℝ) ≤
        ((Finset.univ.filter fun i : Fin m ↦ α i = ∑ j : Fin d, M i j • g j).card : ℝ) :=
  linearTest_exists_image_close hk₂ hk₁ M α A hM hε0 hε hpass

/-- **Lemma 19 (`lem:basisfinding`, `main.tex` L893–907)**: every linear subspace `V = ker B ≤ ℝ^n`
cut out by a finite family of integer rows of `ℓ₁`-norm at most `k ≥ 1` has a basis `b₁, …, b_d`
of integer vectors with entries bounded in absolute value by `k ^ (n - 1)`, together with a
positive integer `1 ≤ D ≤ k ^ n` and pivot map `ρ : Fin d → Fin n` such that
`α = D⁻¹ • ∑ i, α_{ρ(i)} • b_i` for every `α ∈ V`. -/
theorem integer_kernel_basis_finding {m : Type*} [Finite m] {n k : ℕ}
    (B : _root_.Matrix m (Fin n) ℤ) (hk : 1 ≤ k) (hB : ∀ i : m, rowL1 B i ≤ (k : ℤ)) :
    ∃ (d : ℕ) (C : _root_.Matrix (Fin n) (Fin d) ℤ) (D : ℕ) (ρ : Fin d → Fin n)
      (b : Module.Basis (Fin d) ℝ (LinearMap.ker ((B.map (Int.castRingHom ℝ)).mulVecLin))),
      d ≤ n ∧ Function.Injective ρ ∧ 1 ≤ D ∧ D ≤ k ^ n ∧
      (∀ j : Fin n, ∀ p : Fin d, |C j p| ≤ (k : ℤ) ^ (n - 1)) ∧
      (∀ p : Fin d, ∀ j : Fin n, (b p : Fin n → ℝ) j = (C j p : ℝ)) ∧
      (∀ α : Fin n → ℝ, (B.map (Int.castRingHom ℝ)).mulVecLin α = 0 →
        ∀ j : Fin n, α j = ((D : ℝ))⁻¹ * ∑ p : Fin d, α (ρ p) * (C j p : ℝ)) :=
  exists_int_kernel_basis_of_rowL1_le ℝ B hk hB

/-! ### Lemma 22 (`lem:schwartzzippel`): Affine Grid Schwartz–Zippel & Multilinear Real Code -/

/-- **Lemma 22 (`lem:schwartzzippel`, `main.tex` L1020–1022)**: let `S : Finset ℝ` be finite and
let `f, g : (Fin n → S) → ℝ` be two affine functions (`x ↦ c + ∑ i, a_i * x_i`) that differ as
functions on `S^n`. Then `f` and `g` agree on at most `|S| ^ (n - 1)` points in `S^n`. -/
theorem affine_grid_schwartz_zippel {n : ℕ} (S : Finset ℝ)
    (a b : Fin n → ℝ) (c₀ d₀ : ℝ)
    (hne : (fun x : Fin n → S ↦ c₀ + ∑ i, a i * (x i).1) ≠
      (fun x : Fin n → S ↦ d₀ + ∑ i, b i * (x i).1)) :
    (Finset.univ.filter fun x : Fin n → S ↦
      c₀ + ∑ i, a i * (x i).1 = d₀ + ∑ i, b i * (x i).1).card ≤ S.card ^ (n - 1) := by
  classical
  obtain ⟨x₀, hx₀⟩ : ∃ x : Fin n → S,
      c₀ + ∑ i, a i * (x i).1 ≠ d₀ + ∑ i, b i * (x i).1 := Function.ne_iff.mp hne
  by_cases hcoef : ∀ i : Fin n, a i = b i
  · have hsum (x : Fin n → S) : ∑ i, a i * (x i).1 = ∑ i, b i * (x i).1 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hcoef i]
    have hcd : c₀ ≠ d₀ := fun h ↦ hx₀ (by rw [h, hsum x₀])
    have hemp : (Finset.univ.filter fun x : Fin n → S ↦
        c₀ + ∑ i, a i * (x i).1 = d₀ + ∑ i, b i * (x i).1) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        hsum x]
      intro h; exact hcd (add_right_cancel h)
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · push Not at hcoef
    obtain ⟨i₀, hi₀⟩ := hcoef
    let F : Finset (Fin n → S) := Finset.univ.filter fun x : Fin n → S ↦
      c₀ + ∑ i, a i * (x i).1 = d₀ + ∑ i, b i * (x i).1
    let proj : (Fin n → S) → ({j : Fin n // j ≠ i₀} → S) := fun x j ↦ x j.1
    have hinj : Set.InjOn proj (F : Set (Fin n → S)) := by
      intro x₁ hx₁ x₂ hx₂ hp
      have heq1 : c₀ + ∑ i, a i * (x₁ i).1 = d₀ + ∑ i, b i * (x₁ i).1 :=
        (Finset.mem_filter.mp hx₁).2
      have heq2 : c₀ + ∑ i, a i * (x₂ i).1 = d₀ + ∑ i, b i * (x₂ i).1 :=
        (Finset.mem_filter.mp hx₂).2
      have hother (j : Fin n) (hj : j ≠ i₀) : x₁ j = x₂ j := congrFun hp ⟨j, hj⟩
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ a i * (x₁ i).1) (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ b i * (x₁ i).1) (Finset.mem_univ i₀)] at heq1
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ a i * (x₂ i).1) (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ b i * (x₂ i).1) (Finset.mem_univ i₀)] at heq2
      have hrestA : ∑ j ∈ Finset.univ.erase i₀, a j * (x₁ j).1 =
          ∑ j ∈ Finset.univ.erase i₀, a j * (x₂ j).1 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hother j (Finset.ne_of_mem_erase hj)]
      have hrestB : ∑ j ∈ Finset.univ.erase i₀, b j * (x₁ j).1 =
          ∑ j ∈ Finset.univ.erase i₀, b j * (x₂ j).1 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hother j (Finset.ne_of_mem_erase hj)]
      rw [hrestA, hrestB] at heq1
      have hmul : (a i₀ - b i₀) * ((x₁ i₀).1 - (x₂ i₀).1) = 0 := by linarith
      have hval : (x₁ i₀).1 = (x₂ i₀).1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hi₀))
      funext j
      by_cases hj : j = i₀
      · subst hj; exact Subtype.ext hval
      · exact hother j hj
    have hcard_le : F.card ≤ Fintype.card ({j : Fin n // j ≠ i₀} → S) :=
      Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
    have hsub_card : Fintype.card {j : Fin n // j ≠ i₀} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rwa [Fintype.card_fun, Fintype.card_coe, hsub_card] at hcard_le

/-- Elementary multiplicative perturbation bound: if `|δ i| ≤ ε` on `s` and `|s| · ε ≤ 1 / 2`,
then `|∏_{i ∈ s} (1 + δ i) - 1| ≤ 2 · |s| · ε`. -/
theorem abs_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (δ : ι → ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hδ : ∀ i ∈ s, |δ i| ≤ ε) (hsmall : (s.card : ℝ) * ε ≤ 1 / 2) :
    |(∏ i ∈ s, (1 + δ i)) - 1| ≤ 2 * (s.card : ℝ) * ε := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.card_cons, Nat.cast_add, Nat.cast_one] at hsmall ⊢
    rw [Finset.prod_cons]
    set P := ∏ i ∈ t, (1 + δ i)
    have ht_small : (t.card : ℝ) * ε ≤ 1 / 2 := by nlinarith
    have hP : |P - 1| ≤ 2 * (t.card : ℝ) * ε :=
      ih (fun i hi ↦ hδ i (Finset.mem_cons_of_mem hi)) ht_small
    have ha_le : |δ a| ≤ ε := hδ a (Finset.mem_cons_self a t)
    have hsplit : (1 + δ a) * P - 1 = (P - 1) + δ a * (P - 1) + δ a := by ring
    have hmul : |δ a * (P - 1)| ≤ ε := by
      rw [abs_mul]
      calc |δ a| * |P - 1| ≤ ε * (2 * (t.card : ℝ) * ε) :=
            mul_le_mul ha_le hP (abs_nonneg _) hε0
        _ = ε * (2 * ((t.card : ℝ) * ε)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε0
        _ = ε := mul_one ε
    calc |(1 + δ a) * P - 1|
        = |(P - 1) + δ a * (P - 1) + δ a| := by rw [hsplit]
      _ ≤ |(P - 1) + δ a * (P - 1)| + |δ a| := abs_add_le _ _
      _ ≤ |P - 1| + |δ a * (P - 1)| + |δ a| := by linarith [abs_add_le (P - 1) (δ a * (P - 1))]
      _ ≤ 2 * (t.card : ℝ) * ε + ε + ε := by linarith
      _ = 2 * ((t.card : ℝ) + 1) * ε := by ring

theorem inRealBox_of_abs_sub_one_le {x : ℝ} (hx : |x - 1| ≤ 1 / 2) : inRealBox x := by
  have h := abs_le.mp hx
  exact ⟨by linarith, by linarith⟩

theorem inRealBox_exp_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 2) : inRealBox (Real.exp t) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h := abs_le.mp ht
  refine ⟨?_, ?_⟩
  · calc (1 / 2 : ℝ) = Real.exp (Real.log (1 / 2)) := (Real.exp_log (by norm_num)).symm
      _ = Real.exp (-Real.log 2) := by rw [one_div, Real.log_inv]
      _ ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  · calc Real.exp t ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log (by norm_num)

theorem abs_log_one_add_le {α : ℝ} (hα : |α| ≤ 1 / 2) : |Real.log (1 + α)| ≤ 2 * |α| := by
  have hb := abs_le.mp hα
  have hpos : 0 < 1 + α := by linarith
  by_cases h0 : 0 ≤ α
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg h0]
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  · push Not at h0
    rw [abs_of_nonpos (Real.log_nonpos hpos.le (by linarith)), abs_of_neg h0, ← Real.log_inv]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have hsub : (1 + α)⁻¹ - 1 ≤ 2 * (-α) := by
      have hne : 1 + α ≠ 0 := hpos.ne'
      have heq : (1 + α)⁻¹ - 1 = (-α) / (1 + α) := by field_simp [hne]; ring
      rw [heq, div_le_iff₀ hpos]; nlinarith
    linarith

/-- Multilinear encoding `σ ↦ ∏_{i : Fin N} (1 + α_i)^{σ_i}` of `α ∈ ℝ^N` (`main.tex` L917). -/
@[expose]
noncomputable def encodeShifted {N : ℕ} (α : Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, if σ i then 1 + α i else 1

@[simp]
theorem encodeShifted_zero {N : ℕ} (α : Fin N → ℝ) :
    encodeShifted α (fun _ ↦ false) = 1 := by
  simp [encodeShifted]

theorem encodeShifted_pos {N : ℕ} {α : Fin N → ℝ} (hα : ∀ i : Fin N, -1 < α i)
    (σ : Fin N → Bool) : 0 < encodeShifted α σ := by
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs
  · linarith [hα i]
  · norm_num

theorem encodeShifted_update_true {N : ℕ} (α : Fin N → ℝ) {σ : Fin N → Bool} {i : Fin N}
    (hσ : σ i = false) :
    encodeShifted α (Function.update σ i true) = (1 + α i) * encodeShifted α σ := by
  unfold encodeShifted
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ if σ j then 1 + α j else 1) (Finset.mem_univ i)]
  simp only [Function.update_self, ↓reduceIte, hσ, Bool.false_eq_true, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem log_encodeShifted {N : ℕ} {α : Fin N → ℝ} (hα : ∀ i : Fin N, -1 < α i)
    (σ : Fin N → Bool) :
    Real.log (encodeShifted α σ) =
      ∑ i : Fin N, if σ i then Real.log (1 + α i) else 0 := by
  unfold encodeShifted
  rw [Real.log_prod (fun i _ ↦ by
    split_ifs
    · linarith [hα i]
    · norm_num)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

theorem abs_encodeShifted_sub_one_le {N : ℕ} {α : Fin N → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hα : ∀ i : Fin N, |α i| ≤ ε) (hsmall : (N : ℝ) * ε ≤ 1 / 2)
    (σ : Fin N → Bool) :
    |encodeShifted α σ - 1| ≤ 2 * (N : ℝ) * ε := by
  have heq : encodeShifted α σ = ∏ i : Fin N, (1 + if σ i then α i else 0) :=
    Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [heq]
  have h := abs_prod_one_add_sub_one_le (Finset.univ : Finset (Fin N))
    (fun i ↦ if σ i then α i else 0) hε0
    (fun i _ ↦ by
      split_ifs
      · exact hα i
      · simpa using hε0)
    (by simpa using hsmall)
  simpa using h

theorem inRealBox_encodeShifted {N : ℕ} {α : Fin N → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hα : ∀ i : Fin N, |α i| ≤ ε) (hsmall : 2 * (N : ℝ) * ε ≤ 1 / 2)
    (σ : Fin N → Bool) :
    inRealBox (encodeShifted α σ) :=
  inRealBox_of_abs_sub_one_le
    ((abs_encodeShifted_sub_one_le hε0 hα (by linarith) σ).trans hsmall)

/-- Canonical equivalence `(Fin n → Bool) ≃ Fin (2 ^ n)` indexing hypercube vertices. -/
noncomputable def cubeEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Fintype.equivFin (Fin n → Bool)).trans (finCongr (by simp))

/-- Index of the all-`false` vector `0 ∈ {0, 1}^n` inside `Fin (2 ^ n)`. -/
@[expose]
noncomputable def cubeZeroIdx (n : ℕ) : Fin (2 ^ n) :=
  cubeEquiv n (fun _ ↦ false)

/-- Error-correcting encoding `f : [1/2, 2]^n → [1/2, 2]^{2^n}` sending `α` to
`σ ↦ ∏_{i=1}^n (1 +
  q α_i)^{σ_i}` (`main.tex` L1016; clamped to `1` outside the small-`q` regime). -/
noncomputable def encodeRealTuple {n : ℕ} (q : ℝ) (x : Fin n → RealBox)
    (s : Fin (2 ^ n)) : RealBox := by
  classical
  exact if hv : inRealBox (encodeShifted (fun i ↦ q * (x i).1) ((cubeEquiv n).symm s)) then
    ⟨encodeShifted (fun i ↦ q * (x i).1) ((cubeEquiv n).symm s), hv⟩
  else oneRealBox

theorem encodeRealTuple_val {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq : 8 * (n : ℝ) * q ≤ 1)
    (x : Fin n → RealBox) (s : Fin (2 ^ n)) :
    (encodeRealTuple q x s).1 = encodeShifted (fun i ↦ q * (x i).1) ((cubeEquiv n).symm s) := by
  have hv : inRealBox (encodeShifted (fun i ↦ q * (x i).1) ((cubeEquiv n).symm s)) :=
    inRealBox_encodeShifted (ε := 2 * q) (by linarith)
      (fun i ↦ by
        rw [abs_of_nonneg (mul_nonneg hq0 (x i).pos.le)]
        have := (x i).2.2; nlinarith)
      (by linarith) _
  unfold encodeRealTuple
  rw [dite_eq_left hv]

/-- **Distance of `encodeRealTuple` (`main.tex` L1024)**: for `0 < q ≤ 1 / (8 n)`, distinct tuples
`x ≠ y ∈ [1/2, 2]^n` have encodings differing on at least `(1 / 2) · 2^n` coordinates. -/
theorem dist_encodeRealTuple {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq : 8 * (n : ℝ) * q ≤ 1)
    {x y : Fin n → RealBox} (hxy : x ≠ y) :
    (1 / 2 : ℝ) * (2 ^ n : ℝ) ≤
      (tupleDiffCount (encodeRealTuple q x) (encodeRealTuple q y) : ℝ) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, x i ≠ y i := Function.ne_iff.mp hxy
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact i₀.elim0)
  have hx_gt (i : Fin n) : -1 < q * (x i).1 := by linarith [mul_pos hq0 (x i).pos]
  have hy_gt (i : Fin n) : -1 < q * (y i).1 := by linarith [mul_pos hq0 (y i).pos]
  let S : Finset ℝ := {0, 1}
  have hS_card : S.card = 2 := by norm_num [S]
  have h0S : (0 : ℝ) ∈ S := by simp [S]
  have h1S : (1 : ℝ) ∈ S := by simp [S]
  let a : Fin n → ℝ := fun i ↦ Real.log (1 + q * (x i).1)
  let b : Fin n → ℝ := fun i ↦ Real.log (1 + q * (y i).1)
  let bToS : (Fin n → Bool) → (Fin n → S) :=
    fun σ i ↦ if σ i then ⟨1, h1S⟩ else ⟨0, h0S⟩
  have hbToS_inj : Function.Injective bToS := by
    intro σ₁ σ₂ h; funext i
    have hi : (bToS σ₁ i).1 = (bToS σ₂ i).1 := congrArg Subtype.val (congrFun h i)
    cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp [bToS, h1, h2] at hi ⊢
  have haf_ne : (fun z : Fin n → S ↦ (0 : ℝ) + ∑ i, a i * (z i).1) ≠
      (fun z : Fin n → S ↦ (0 : ℝ) + ∑ i, b i * (z i).1) := by
    intro heq
    have hsingle := congrFun heq (bToS (Function.update (fun _ ↦ false) i₀ true))
    have hsum_eq (c : Fin n → ℝ) :
        ∑ i, c i * (bToS (Function.update (fun _ ↦ false) i₀ true) i).1 = c i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [bToS]
      · intro j _ hj; simp [bToS, Function.update_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    simp only [zero_add, hsum_eq] at hsingle
    have hexp := congrArg Real.exp hsingle
    rw [Real.exp_log (by linarith [hx_gt i₀]), Real.exp_log (by linarith [hy_gt i₀])] at hexp
    have hval : (x i₀).1 = (y i₀).1 := mul_left_cancel₀ hq0.ne' (add_left_cancel hexp)
    exact hi₀ (Subtype.ext hval)
  have hsz := affine_grid_schwartz_zippel S a b 0 0 haf_ne
  rw [hS_card] at hsz
  let EqSet : Finset (Fin (2 ^ n)) :=
    Finset.univ.filter fun s : Fin (2 ^ n) ↦ encodeRealTuple q x s = encodeRealTuple q y s
  have hEq_le : EqSet.card ≤ 2 ^ (n - 1) := by
    refine (Finset.card_le_card_of_injOn (fun s ↦ bToS ((cubeEquiv n).symm s))
      (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ (cubeEquiv n).symm.injective (hbToS_inj h))).trans hsz
    have heq : (encodeRealTuple q x s).1 = (encodeRealTuple q y s).1 :=
      congrArg Subtype.val (Finset.mem_filter.mp hs).2
    rw [encodeRealTuple_val hq0.le hq, encodeRealTuple_val hq0.le hq] at heq
    have hlog := congrArg Real.log heq
    rw [log_encodeShifted hx_gt, log_encodeShifted hy_gt] at hlog
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hconv (c : Fin n → ℝ) (σ : Fin n → Bool) :
        (∑ i, c i * (bToS σ i).1) = ∑ i, if σ i then c i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by cases hb : σ i <;> simp [bToS, hb]
    rw [zero_add, zero_add, hconv a, hconv b]; exact hlog
  rw [tupleDiffCount_eq_card_filter]
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ n))))
    (p := fun s ↦ encodeRealTuple q x s = encodeRealTuple q y s)
  rw [Finset.card_univ, Fintype.card_fin] at hadd
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have hdiff_ge : 2 ^ (n - 1) ≤
      (Finset.univ.filter fun s ↦ encodeRealTuple q x s ≠ encodeRealTuple q y s).card := by
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    have hadd' : EqSet.card +
        (Finset.univ.filter fun s ↦ encodeRealTuple q x s ≠ encodeRealTuple q y s).card = 2 ^ n :=
      hadd
    omega
  have hdiffR : ((2 : ℝ) ^ (n - 1)) ≤
      ((Finset.univ.filter fun s ↦ encodeRealTuple q x s ≠ encodeRealTuple q y s).card : ℝ) := by
    exact_mod_cast hdiff_ge
  linarith

/-- Agreement bound on `{-1, 0, 1}^n` (`main.tex` L1086–1090): for distinct `α ≠ β ∈ (-1, ∞)^n`,
`∏_i (1 + α_i)^{μ_i} = ∏_i (1 + β_i)^{μ_i}` holds for at most `(1 / 3) · 3^n` vectors
`μ ∈ {-1, 0, 1}^n` (represented via `Fin n → Fin 3` with `t ↦ (t : ℤ) - 1`). -/
theorem trit_signed_prod_agree_le {n : ℕ} {α β : Fin n → ℝ}
    (hα : ∀ i : Fin n, -1 < α i) (hβ : ∀ i : Fin n, -1 < β i) (hne : α ≠ β) :
    ((Finset.univ.filter fun μ : Fin n → Fin 3 ↦
      (∏ i : Fin n, (1 + α i) ^ ((μ i : ℤ) - 1)) =
      (∏ i : Fin n, (1 + β i) ^ ((μ i : ℤ) - 1))).card : ℝ) ≤
      (1 / 3 : ℝ) * (3 ^ n : ℝ) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, α i ≠ β i := Function.ne_iff.mp hne
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact i₀.elim0)
  let S : Finset ℝ := {-1, 0, 1}
  have hS_card : S.card = 3 := by norm_num [S]
  have hm1 : (-1 : ℝ) ∈ S := by simp [S]
  have h0 : (0 : ℝ) ∈ S := by simp [S]
  have h1 : (1 : ℝ) ∈ S := by simp [S]
  let f3ToS : Fin 3 → S
    | ⟨0, _⟩ => ⟨-1, hm1⟩
    | ⟨1, _⟩ => ⟨0, h0⟩
    | ⟨2, _⟩ => ⟨1, h1⟩
  have hf3_val (t : Fin 3) : (f3ToS t).1 = (((t : ℤ) - 1 : ℤ) : ℝ) := by
    fin_cases t <;> norm_num [f3ToS]
  have hf3_inj : Function.Injective f3ToS := by
    intro t₁ t₂ h
    have hv : (f3ToS t₁).1 = (f3ToS t₂).1 := congrArg Subtype.val h
    fin_cases t₁ <;> fin_cases t₂
    all_goals first | rfl | (norm_num [f3ToS] at hv)
  let a : Fin n → ℝ := fun i ↦ Real.log (1 + α i)
  let b : Fin n → ℝ := fun i ↦ Real.log (1 + β i)
  let mapS : (Fin n → Fin 3) → (Fin n → S) := fun μ i ↦ f3ToS (μ i)
  have haf_ne : (fun z : Fin n → S ↦ (0 : ℝ) + ∑ i, a i * (z i).1) ≠
      (fun z : Fin n → S ↦ (0 : ℝ) + ∑ i, b i * (z i).1) := by
    intro heq
    let μ₀ : Fin n → Fin 3 := Function.update (fun _ ↦ (1 : Fin 3)) i₀ 2
    have hsingle := congrFun heq (mapS μ₀)
    have hsum_eq (c : Fin n → ℝ) : ∑ i, c i * (mapS μ₀ i).1 = c i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [mapS, μ₀, f3ToS]
      · intro j _ hj; simp [mapS, μ₀, Function.update_of_ne hj, f3ToS]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    simp only [zero_add, hsum_eq] at hsingle
    have hexp := congrArg Real.exp hsingle
    rw [Real.exp_log (by linarith [hα i₀]), Real.exp_log (by linarith [hβ i₀])] at hexp
    exact hi₀ (add_left_cancel hexp)
  have hsz := affine_grid_schwartz_zippel S a b 0 0 haf_ne
  rw [hS_card] at hsz
  have hcard_le : (Finset.univ.filter fun μ : Fin n → Fin 3 ↦
      (∏ i : Fin n, (1 + α i) ^ ((μ i : ℤ) - 1)) =
      (∏ i : Fin n, (1 + β i) ^ ((μ i : ℤ) - 1))).card ≤ 3 ^ (n - 1) := by
    refine (Finset.card_le_card_of_injOn mapS (fun μ hμ ↦ ?_)
      (fun μ₁ _ μ₂ _ h ↦ funext fun i ↦ hf3_inj (congrFun h i))).trans hsz
    have heq := (Finset.mem_filter.mp hμ).2
    have hlog := congrArg Real.log heq
    have hlog_prod (γ : Fin n → ℝ) (hγ : ∀ i, -1 < γ i) :
        Real.log (∏ i : Fin n, (1 + γ i) ^ ((μ i : ℤ) - 1)) =
          ∑ i : Fin n, Real.log (1 + γ i) * (mapS μ i).1 := by
      rw [Real.log_prod (fun i _ ↦ (zpow_pos (by linarith [hγ i]) _).ne')]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_zpow, hf3_val (μ i), mul_comm]
    rw [hlog_prod α hα, hlog_prod β hβ] at hlog
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [zero_add, zero_add]; exact hlog
  have hpow : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have hcardR : ((Finset.univ.filter fun μ : Fin n → Fin 3 ↦
      (∏ i : Fin n, (1 + α i) ^ ((μ i : ℤ) - 1)) =
      (∏ i : Fin n, (1 + β i) ^ ((μ i : ℤ) - 1))).card : ℝ) ≤ (3 : ℝ) ^ (n - 1) := by
    exact_mod_cast hcard_le
  linarith

/-- **Algebraic-subfield subset decoding for `encodeRealTuple` (`main.tex` L1114–1119)**:
if `q ∈ A(d)`, `0 < q ≤ 1 / (8 n)`, and `b : Fin (2^n) → RealBox` takes values in `A(d)` and
disagrees with `encodeRealTuple q x` on strictly fewer than `(1 / 2) · 2^n` entries, then every
coordinate `x i` belongs to `A(d)`. -/
theorem subsetDecoding_encodeRealTuple {n d : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq : 8 * (n : ℝ) * q ≤ 1) (hq_alg : q ∈ algebraicSubfield d)
    {b : Fin (2 ^ n) → RealBox} (hb : ∀ s : Fin (2 ^ n), b s ∈ RealBoxAlg d)
    {x : Fin n → RealBox}
    (hclose : (tupleDiffCount b (encodeRealTuple q x) : ℝ) < (1 / 2 : ℝ) * (2 ^ n : ℝ)) :
    ∀ i : Fin n, x i ∈ RealBoxAlg d := by
  classical
  intro i
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact i.elim0)
  let Bad : Finset (Fin (2 ^ n)) :=
    Finset.univ.filter fun s ↦ b s ≠ encodeRealTuple q x s
  have hBad_lt : (Bad.card : ℝ) < (1 / 2 : ℝ) * (2 ^ n : ℝ) := by
    rwa [tupleDiffCount_eq_card_filter] at hclose
  let Base : Finset (Fin n → Bool) := Finset.univ.filter fun σ ↦ σ i = false
  have hBase_card : Base.card = 2 ^ (n - 1) := by
    let e : {σ : Fin n → Bool // σ i = false} ≃ ({j : Fin n // j ≠ i} → Bool) :=
      { toFun := fun σ j ↦ σ.1 j.1
        invFun := fun f ↦ ⟨fun j ↦ if h : j = i then false else f ⟨j, h⟩, by simp⟩
        left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext (funext fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp [hσ]
          · simp [hj])
        right_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
    have hc : Fintype.card {σ : Fin n → Bool // σ ∈ Base} = Base.card := Fintype.card_coe Base
    have he' : {σ : Fin n → Bool // σ ∈ Base} ≃ {σ : Fin n → Bool // σ i = false} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [Base]
    rw [← hc, Fintype.card_congr (he'.trans e), Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hex_good : ∃ σ ∈ Base,
      cubeEquiv n σ ∉ Bad ∧ cubeEquiv n (Function.update σ i true) ∉ Bad := by
    by_contra hall; push Not at hall
    let pickBad : (Fin n → Bool) → Fin (2 ^ n) := fun σ ↦
      if cubeEquiv n σ ∈ Bad then cubeEquiv n σ else cubeEquiv n (Function.update σ i true)
    have hmaps : ∀ σ ∈ Base, pickBad σ ∈ Bad := fun σ hσ ↦ by
      dsimp only [pickBad]
      split_ifs with h1
      · exact h1
      · exact hall σ hσ h1
    have hinj : Set.InjOn pickBad (Base : Set (Fin n → Bool)) := by
      intro σ₁ hσ₁ σ₂ hσ₂ hp
      have h1f : σ₁ i = false := (Finset.mem_filter.mp hσ₁).2
      have h2f : σ₂ i = false := (Finset.mem_filter.mp hσ₂).2
      have heq_vec : (cubeEquiv n).symm (pickBad σ₁) = (cubeEquiv n).symm (pickBad σ₂) :=
        congrArg (cubeEquiv n).symm hp
      have hval_j (σ : Fin n → Bool) (j : Fin n) (hj : j ≠ i) :
          (cubeEquiv n).symm (pickBad σ) j = σ j := by
        dsimp only [pickBad]
        split_ifs <;> simp [Function.update_of_ne hj]
      funext j
      by_cases hj : j = i
      · subst hj; rw [h1f, h2f]
      · rw [← hval_j σ₁ j hj, ← hval_j σ₂ j hj, heq_vec]
    have hle : 2 ^ (n - 1) ≤ Bad.card :=
      hBase_card ▸ Finset.card_le_card_of_injOn pickBad hmaps hinj
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    have hleR : (2 : ℝ) ^ (n - 1) ≤ (Bad.card : ℝ) := by exact_mod_cast hle
    linarith
  obtain ⟨σ, hσB, hg0, hg1⟩ := hex_good
  have hσi : σ i = false := (Finset.mem_filter.mp hσB).2
  have he0 : b (cubeEquiv n σ) = encodeRealTuple q x (cubeEquiv n σ) := by
    simpa [Bad] using hg0
  have he1 : b (cubeEquiv n (Function.update σ i true)) =
      encodeRealTuple q x (Function.update σ i true |> cubeEquiv n) := by
    simpa [Bad] using hg1
  have hv0 : (b (cubeEquiv n σ)).1 = encodeShifted (fun j ↦ q * (x j).1) σ := by
    rw [he0, encodeRealTuple_val hq0.le hq, Equiv.symm_apply_apply]
  have hv1 : (b (cubeEquiv n (Function.update σ i true))).1 =
      (1 + q * (x i).1) * (b (cubeEquiv n σ)).1 := by
    rw [he1, encodeRealTuple_val hq0.le hq, Equiv.symm_apply_apply,
      encodeShifted_update_true _ hσi, hv0]
  have hb0_ne : (b (cubeEquiv n σ)).1 ≠ 0 := (b (cubeEquiv n σ)).pos.ne'
  have hx_formula : (x i).1 =
      ((b (cubeEquiv n (Function.update σ i true))).1 / (b (cubeEquiv n σ)).1 - 1) / q := by
    rw [hv1, mul_div_cancel_right₀ _ hb0_ne, add_sub_cancel_left, mul_div_cancel_left₀ _ hq0.ne']
  change (x i).1 ∈ algebraicSubfield d
  rw [hx_formula]
  let F := algebraicSubfield d
  exact F.div_mem (F.sub_mem (F.div_mem (hb _) (hb _)) F.one_mem) hq_alg

/-! ### Local 4-Query `C(q)` Tests and Uniform `Fin R` Flattening of Linear Tests -/

/-- Direct 4-ary predicate semantics of `op : CqOp` at parameter `q : ℝ`. -/
@[expose]
def CqOp.eval4 (q : ℝ) (op : CqOp) (v : Fin 4 → RealBox) : Prop :=
  match op with
  | .eqxy => (v 0).1 = (v 1).1
  | .scaleOneAdd => (1 + q) * (v 0).1 = (v 1).1
  | .add3 => (v 0).1 + (v 1).1 = (v 2).1
  | .add4 => (v 0).1 + (v 1).1 = (v 2).1 + (v 3).1
  | .mul3 => (v 0).1 * (v 1).1 = (v 2).1
  | .mul4 => (v 0).1 * (v 1).1 = (v 2).1 * (v 3).1
  | .triv => True

theorem CqOp.eval4_mem_constraintSetCq (q : ℝ) (op : CqOp) :
    op.eval4 q ∈ constraintSetCq q :=
  ⟨op, fun v ↦ by cases op <;> simp [CqOp.eval4]⟩

theorem CqOp.eval4_mem_lift4 (q : ℝ) (op : CqOp) :
    op.eval4 q ∈ liftConstraintSet (constraintSetCq q) 4 :=
  ⟨op.eval4 q, op.eval4_mem_constraintSetCq q, id, fun _ ↦ Iff.rfl⟩

/-- A single 4-query `C(q)` local test reading 4 positions of a buffer `Fin W → RealBox`. -/
structure LocalCqTest (W : ℕ) where
  /-- Operation from `C(q)`. -/
  op : CqOp
  /-- 4 queried indices in `Fin W`. -/
  idx : Fin 4 → Fin W

/-- Trivial always-passing `LocalCqTest W` (used for out-of-grid midpoint samples). -/
def LocalCqTest.trivial {W : ℕ} (dflt : Fin W) : LocalCqTest W :=
  ⟨.triv, fun _ ↦ dflt⟩

/-- Whether `buf : Fin W → RealBox` satisfies local test `t : LocalCqTest W` at parameter `q`. -/
@[expose]
def LocalCqTest.Pass {W : ℕ} (q : ℝ) (buf : Fin W → RealBox) (t : LocalCqTest W) : Prop :=
  t.op.eval4 q (fun j ↦ buf (t.idx j))

/-- Remap a `LocalCqTest W₁` into a larger buffer `Fin W₂` along `emb : Fin W₁ → Fin W₂`. -/
def LocalCqTest.map {W₁ W₂ : ℕ} (emb : Fin W₁ → Fin W₂) (t : LocalCqTest W₁) : LocalCqTest W₂ :=
  ⟨t.op, fun j ↦ emb (t.idx j)⟩

@[simp]
theorem LocalCqTest.pass_map {W₁ W₂ : ℕ} (q : ℝ) (emb : Fin W₁ → Fin W₂)
    (buf : Fin W₂ → RealBox) (t : LocalCqTest W₁) :
    (t.map emb).Pass q buf ↔ t.Pass q (fun i ↦ buf (emb i)) :=
  Iff.rfl

/-- Exact passing probability of a uniform random test from `tests : Fin R → LocalCqTest W`. -/
@[expose]
noncomputable def LocalCqTest.passProb {W R : ℕ} (q : ℝ) (tests : Fin R → LocalCqTest W)
    (buf : Fin W → RealBox) : ℝ :=
  (countFin (fun r : Fin R ↦ (tests r).Pass q buf) : ℝ) / (R : ℝ)

theorem LocalCqTest.passProb_le_one {W R : ℕ} (q : ℝ) (tests : Fin R → LocalCqTest W)
    (buf : Fin W → RealBox) : LocalCqTest.passProb q tests buf ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [LocalCqTest.passProb]
  · rw [LocalCqTest.passProb, countFin_eq_card_filter, div_le_one (Nat.cast_pos.mpr hR)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

theorem LocalCqTest.passProb_eq_one_of_forall {W R : ℕ} (hR : 1 ≤ R) (q : ℝ)
    (tests : Fin R → LocalCqTest W) (buf : Fin W → RealBox)
    (hall : ∀ r : Fin R, (tests r).Pass q buf) :
    LocalCqTest.passProb q tests buf = 1 := by
  classical
  rw [LocalCqTest.passProb, countFin_eq_card_filter]
  have hfilt : (Finset.univ.filter fun r : Fin R ↦ (tests r).Pass q buf) = Finset.univ :=
    Finset.filter_true_of_mem fun r _ ↦ hall r
  rw [hfilt, Finset.card_univ, Fintype.card_fin, div_self (by positivity)]

theorem LocalCqTest.forall_pass_of_passProb_eq_one {W R : ℕ} (hR : 1 ≤ R) {q : ℝ}
    {tests : Fin R → LocalCqTest W} {buf : Fin W → RealBox}
    (hp : LocalCqTest.passProb q tests buf = 1) :
    ∀ r : Fin R, (tests r).Pass q buf := by
  classical
  rw [LocalCqTest.passProb, countFin_eq_card_filter,
    div_eq_one_iff_eq (by positivity : (R : ℝ) ≠ 0)] at hp
  have hcard : (Finset.univ.filter fun r : Fin R ↦ (tests r).Pass q buf).card =
      (Finset.univ : Finset (Fin R)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast hp
  have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
  intro r
  have hrmem : r ∈ Finset.univ.filter fun r : Fin R ↦ (tests r).Pass q buf := by
    rw [heq]; exact Finset.mem_univ r
  exact (Finset.mem_filter.mp hrmem).2

theorem LocalCqTest.passProb_map {W₁ W₂ R : ℕ} (q : ℝ) (emb : Fin W₁ → Fin W₂)
    (tests : Fin R → LocalCqTest W₁) (buf : Fin W₂ → RealBox) :
    LocalCqTest.passProb q (fun r ↦ (tests r).map emb) buf =
      LocalCqTest.passProb q tests (fun i ↦ buf (emb i)) := by
  unfold LocalCqTest.passProb LocalCqTest.map; rfl

/-- Uniform-modulo averaging identity: if `c > 0` divides `Q > 0`, then `s % c` for uniform
`s : Fin Q` is identically distributed to uniform `r : Fin c`. -/
theorem countFin_mod_div {Q c : ℕ} (hQ : 0 < Q) (hc : 0 < c) (hdvd : c ∣ Q) (P : Fin c → Prop) :
    (countFin (fun s : Fin Q ↦ P ⟨s.1 % c, Nat.mod_lt _ hc⟩) : ℝ) / (Q : ℝ) =
      (countFin P : ℝ) / (c : ℝ) := by
  classical
  rcases hdvd with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h ↦ by subst h; simp at hQ)
  let e : Fin k × Fin c ≃ Fin (c * k) :=
    { toFun := fun p ↦ ⟨p.1.1 * c + p.2.1, by
        calc p.1.1 * c + p.2.1 < p.1.1 * c + c := by omega
          _ = (p.1.1 + 1) * c := by ring
          _ ≤ k * c := Nat.mul_le_mul_right c p.1.2
          _ = c * k := Nat.mul_comm k c⟩
      invFun := fun s ↦ (⟨s.1 / c, Nat.div_lt_of_lt_mul s.2⟩, ⟨s.1 % c, Nat.mod_lt _ hc⟩)
      left_inv := fun ⟨q, r⟩ ↦ by
        have hdiv : (q.1 * c + r.1) / c = q.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt r.2, Nat.zero_add]
        have hmod : (q.1 * c + r.1) % c = r.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
        exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
      right_inv := fun s ↦ Fin.ext (by
        have := Nat.div_add_mod s.1 c; linarith [Nat.mul_comm c (s.1 / c)]) }
  have hmod (p : Fin k × Fin c) : ⟨(e p).1 % c, Nat.mod_lt _ hc⟩ = p.2 := by
    ext; dsimp [e]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  have hcard : (Finset.univ.filter fun s : Fin (c * k) ↦ P ⟨s.1 % c, Nat.mod_lt _ hc⟩).card =
      k * (Finset.univ.filter P).card := by
    have h1 : (Finset.univ.filter fun s : Fin (c * k) ↦ P ⟨s.1 % c, Nat.mod_lt _ hc⟩).card =
        (Finset.univ.filter fun p : Fin k × Fin c ↦ P p.2).card := by
      refine Finset.card_bij (fun s _ ↦ e.symm s) (fun s hs ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun p hp ↦ ⟨e p, ?_, e.symm_apply_apply p⟩)
      · have hp := (Finset.mem_filter.mp hs).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have := hmod (e.symm s); rw [e.apply_symm_apply] at this; rwa [← this]
      · have hp' := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rwa [hmod]⟩
    rw [h1]
    have hprod : (Finset.univ.filter fun p : Fin k × Fin c ↦ P p.2) =
        (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ.filter P) := by
      ext ⟨q, r⟩; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [countFin_eq_card_filter, countFin_eq_card_filter, hcard]
  have hc0 : (c : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hc0, hk0]

/-- Uniform split of `Fin (c * L)` into `(s % c, s / c) : Fin c × Fin L`. -/
theorem countFin_split_div {c L : ℕ} (hc : 0 < c) (hL : 0 < L)
    (P : Fin c → Fin L → Prop) :
    (countFin (fun s : Fin (c * L) ↦
      P ⟨s.1 % c, Nat.mod_lt _ hc⟩ ⟨s.1 / c, Nat.div_lt_of_lt_mul s.2⟩) : ℝ) / ((c * L : ℕ) : ℝ) =
      (∑ i : Fin c, (countFin (P i) : ℝ) / (L : ℝ)) / (c : ℝ) := by
  classical
  let e : Fin c × Fin L ≃ Fin (c * L) :=
    { toFun := fun p ↦ ⟨p.2.1 * c + p.1.1, by
        calc p.2.1 * c + p.1.1 < p.2.1 * c + c := by omega
          _ = (p.2.1 + 1) * c := by ring
          _ ≤ L * c := Nat.mul_le_mul_right c p.2.2
          _ = c * L := Nat.mul_comm L c⟩
      invFun := fun s ↦ (⟨s.1 % c, Nat.mod_lt _ hc⟩, ⟨s.1 / c, Nat.div_lt_of_lt_mul s.2⟩)
      left_inv := fun ⟨i, j⟩ ↦ by
        have hmod : (j.1 * c + i.1) % c = i.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
        have hdiv : (j.1 * c + i.1) / c = j.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt i.2, Nat.zero_add]
        exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv)
      right_inv := fun s ↦ Fin.ext (by
        have := Nat.div_add_mod s.1 c; linarith [Nat.mul_comm c (s.1 / c)]) }
  have hcard : (Finset.univ.filter fun s : Fin (c * L) ↦
      P ⟨s.1 % c, Nat.mod_lt _ hc⟩ ⟨s.1 / c, Nat.div_lt_of_lt_mul s.2⟩).card =
      ∑ i : Fin c, (Finset.univ.filter (P i)).card := by
    have h1 : (Finset.univ.filter fun s : Fin (c * L) ↦
        P ⟨s.1 % c, Nat.mod_lt _ hc⟩ ⟨s.1 / c, Nat.div_lt_of_lt_mul s.2⟩).card =
        (Finset.univ.filter fun p : Fin c × Fin L ↦ P p.1 p.2).card :=
      Finset.card_bij (fun s _ ↦ e.symm s)
        (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun p hp ↦ ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change P (e.symm (e p)).1 (e.symm (e p)).2
          rw [e.symm_apply_apply]; exact (Finset.mem_filter.mp hp).2⟩, e.symm_apply_apply p⟩)
    rw [h1, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_filter]
  simp only [countFin_eq_card_filter, hcard]
  have hc0 : (c : ℝ) ≠ 0 := by positivity
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  rw [← Finset.sum_div, div_div, mul_comm (L : ℝ) (c : ℝ)]
  push_cast; rfl

/-- Uniform block mixture of `b` equal-size test families `branches : Fin b → Fin L → LocalCqTest W`
into a single `Fin (b * L) → LocalCqTest W` family. -/
def mixLocalTests {W b L : ℕ} (hb : 0 < b)
    (branches : Fin b → Fin L → LocalCqTest W) (s : Fin (b * L)) : LocalCqTest W :=
  branches ⟨s.1 % b, Nat.mod_lt _ hb⟩ ⟨s.1 / b, Nat.div_lt_of_lt_mul s.2⟩

theorem passProb_mixLocalTests {W b L : ℕ} (hb : 0 < b) (hL : 0 < L) (q : ℝ)
    (branches : Fin b → Fin L → LocalCqTest W) (buf : Fin W → RealBox) :
    LocalCqTest.passProb q (mixLocalTests hb branches) buf =
      (∑ i : Fin b, LocalCqTest.passProb q (branches i) buf) / (b : ℝ) :=
  countFin_split_div hb hL (fun i r ↦ (branches i r).Pass q buf)

/-- Repeat a `Fin R → LocalCqTest W` test family onto `Fin Q` when `R ∣ Q` (`R > 0`). -/
def liftLocalTests {W R : ℕ} (Q : ℕ) (hR : 0 < R) (tests : Fin R → LocalCqTest W) (s : Fin Q) :
    LocalCqTest W :=
  tests ⟨s.1 % R, Nat.mod_lt _ hR⟩

theorem passProb_liftLocalTests {W R Q : ℕ} (hQ : 0 < Q) (hR : 0 < R) (hdvd : R ∣ Q) (q : ℝ)
    (tests : Fin R → LocalCqTest W) (buf : Fin W → RealBox) :
    LocalCqTest.passProb q (liftLocalTests Q hR tests) buf =
      LocalCqTest.passProb q tests buf :=
  countFin_mod_div hQ hR hdvd (fun r ↦ (tests r).Pass q buf)

/-- Standard midpoint half-width `k₂ = 16 r` for Lemma 18. -/
@[expose]
def linTestK2 (r : ℕ) : ℕ := 16 * r

/-- Uniform grid width `k₁ = 512 Dmax r = 32 Dmax k₂` (works for all `d ≤ Dmax`). -/
@[expose]
def linTestK1 (Dmax r : ℕ) : ℕ := 32 * Dmax * linTestK2 r

/-- Auxiliary buffer capacity `(k₁ + 1) ^ Dmax` covering `Grid d k₁` for every `d ≤ Dmax`. -/
@[expose]
def linTestAux (Dmax r : ℕ) : ℕ := (linTestK1 Dmax r + 1) ^ Dmax

theorem linTestAux_pos (Dmax r : ℕ) : 0 < linTestAux Dmax r :=
  Nat.pow_pos (Nat.succ_pos _)

/-- Half-randomness budget divisible by both `Fintype.card ((Grid d k₁ × Grid d k₁) × Grid d (2k₂))`
and `m · |valid_i|` for every `d ≤ Dmax` and `1 ≤ |valid_i| ≤ (k₁ + 1)^d`. -/
@[expose]
def linTestHalfR (m Dmax r : ℕ) : ℕ :=
  m * ((linTestAux Dmax r).factorial *
    (linTestK1 Dmax r + 1) ^ (2 * Dmax) * (2 * linTestK2 r + 1) ^ Dmax)

theorem linTestHalfR_pos {m : ℕ} (hm : 0 < m) (Dmax r : ℕ) : 0 < linTestHalfR m Dmax r := by
  unfold linTestHalfR
  exact Nat.mul_pos hm (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
    (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _)))

/-- Injective embedding of `Grid d k₁` into `Fin (linTestAux Dmax r)` for `d ≤ Dmax`. -/
noncomputable def gridEmbed {d Dmax r : ℕ} (hd : d ≤ Dmax) (x : Grid d (linTestK1 Dmax r)) :
    Fin (linTestAux Dmax r) :=
  let s := Fintype.equivFin (Grid d (linTestK1 Dmax r)) x
  ⟨s.1, lt_of_lt_of_le s.2 (by
    rw [card_grid, linTestAux]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) hd)⟩

theorem gridEmbed_injective {d Dmax r : ℕ} (hd : d ≤ Dmax) :
    Function.Injective (gridEmbed (r := r) hd) := by
  intro x y h
  have hv : (gridEmbed hd x).1 = (gridEmbed hd y).1 := congrArg Fin.val h
  exact (Fintype.equivFin _).injective (Fin.ext hv)

/-- Pack a grid table `A : Grid d k₁ → RealBox` into a uniform buffer `Fin (linTestAux Dmax r)`,
padding unused slots with `1 ∈ [1/2, 2]`. -/
noncomputable def packGridTable {d Dmax r : ℕ} (hd : d ≤ Dmax)
    (A : Grid d (linTestK1 Dmax r) → RealBox) (idx : Fin (linTestAux Dmax r)) : RealBox :=
  if h : ∃ x : Grid d (linTestK1 Dmax r), gridEmbed hd x = idx then A h.choose else oneRealBox

@[simp]
theorem packGridTable_gridEmbed {d Dmax r : ℕ} (hd : d ≤ Dmax)
    (A : Grid d (linTestK1 Dmax r) → RealBox) (x : Grid d (linTestK1 Dmax r)) :
    packGridTable hd A (gridEmbed hd x) = A x := by
  have hex : ∃ y, gridEmbed hd y = gridEmbed hd x := ⟨x, rfl⟩
  simp only [packGridTable, dite_eq_left hex]
  rw [gridEmbed_injective hd hex.choose_spec]

private noncomputable def unifMidBranch {W m d Dmax r : ℕ} (hd : d ≤ Dmax) (isMul : Bool)
    (dflt : Fin W) (aPos : Fin (linTestAux Dmax r) → Fin W)
    (s : Fin (linTestHalfR m Dmax r)) : LocalCqTest W :=
  let k₁ := linTestK1 Dmax r
  let k₂ := linTestK2 r
  let MidDom := (Grid d k₁ × Grid d k₁) × Grid d (2 * k₂)
  have hMidPos : 0 < Fintype.card MidDom := by
    simp only [MidDom, Fintype.card_prod, card_grid]; positivity
  let p := (Fintype.equivFin MidDom).symm ⟨s.1 % Fintype.card MidDom, Nat.mod_lt _ hMidPos⟩
  if hx₂ : inGrid k₁ (midpointPartner p.1.1 p.2) then
    if hy₂ : inGrid k₁ (midpointPartner p.1.2 p.2) then
      ⟨if isMul then .mul4 else .add4,
        ![aPos (gridEmbed hd p.1.1),
          aPos (gridEmbed hd (gridOfInt (midpointPartner p.1.1 p.2) hx₂)),
          aPos (gridEmbed hd p.1.2),
          aPos (gridEmbed hd (gridOfInt (midpointPartner p.1.2 p.2) hy₂))]⟩
    else LocalCqTest.trivial dflt
  else LocalCqTest.trivial dflt

private noncomputable def unifRowBranch {W m d Dmax r : ℕ} (hm : 0 < m) (hd : d ≤ Dmax)
    (isMul : Bool) (zeroIdx : Fin m)
    (uPos : Fin m → Fin W) (aPos : Fin (linTestAux Dmax r) → Fin W)
    (M : _root_.Matrix (Fin m) (Fin d) ℤ)
    (s : Fin (linTestHalfR m Dmax r)) : LocalCqTest W :=
  let k₁ := linTestK1 Dmax r
  let i : Fin m := ⟨s.1 % m, Nat.mod_lt _ hm⟩
  let qIdx : ℕ := s.1 / m
  let valid : Finset (Grid d k₁) :=
    Finset.univ.filter fun x : Grid d k₁ ↦ inGrid k₁ (gridToInt x + M i)
  if hvc : 0 < valid.card then
    let vEquiv := Fintype.equivFin {x : Grid d k₁ // x ∈ valid}
    have hidx : qIdx % valid.card < Fintype.card {x : Grid d k₁ // x ∈ valid} := by
      rw [Fintype.card_coe]; exact Nat.mod_lt _ hvc
    let xSub := vEquiv.symm ⟨qIdx % valid.card, hidx⟩
    have hx : inGrid k₁ (gridToInt xSub.1 + M i) := (Finset.mem_filter.mp xSub.2).2
    let y : Grid d k₁ := gridOfInt (gridToInt xSub.1 + M i) hx
    if isMul then
      ⟨.mul3, ![uPos i, aPos (gridEmbed hd xSub.1), aPos (gridEmbed hd y), uPos i]⟩
    else
      ⟨.add4, ![uPos i, aPos (gridEmbed hd xSub.1), aPos (gridEmbed hd y), uPos zeroIdx]⟩
  else LocalCqTest.trivial (uPos zeroIdx)

/-- Uniform `Fin (2 * linTestHalfR m Dmax r)` encoding of the linear test on `(M, u, A)`, in either
multiplicative mode (`isMul = true`, testing `log u` vs. `log A` using `.mul4`/`.mul3`) or
shifted-additive mode (`isMul = false`, testing `u - u_{zeroIdx}` vs. `A` using `.add4`). -/
noncomputable def mkUnifLinearTest {W m d Dmax r : ℕ} (hm : 0 < m) (hd : d ≤ Dmax)
    (isMul : Bool) (zeroIdx : Fin m)
    (uPos : Fin m → Fin W) (aPos : Fin (linTestAux Dmax r) → Fin W)
    (M : _root_.Matrix (Fin m) (Fin d) ℤ) :
    Fin (2 * linTestHalfR m Dmax r) → LocalCqTest W :=
  mixLocalTests (by decide : 0 < 2) fun b ↦
    if b.1 = 0 then unifMidBranch hd isMul (uPos zeroIdx) aPos
    else unifRowBranch hm hd isMul zeroIdx uPos aPos M

private lemma card_midDom_dvd_linTestHalfR {m d Dmax r : ℕ} (hd : d ≤ Dmax) :
    Fintype.card ((Grid d (linTestK1 Dmax r) × Grid d (linTestK1 Dmax r)) ×
      Grid d (2 * linTestK2 r)) ∣ linTestHalfR m Dmax r := by
  simp only [Fintype.card_prod, card_grid, linTestHalfR]
  have h1 : (linTestK1 Dmax r + 1) ^ d * (linTestK1 Dmax r + 1) ^ d ∣
      (linTestK1 Dmax r + 1) ^ (2 * Dmax) := by
    rw [← pow_add]; exact Nat.pow_dvd_pow _ (by omega)
  have h2 : (2 * linTestK2 r + 1) ^ d ∣ (2 * linTestK2 r + 1) ^ Dmax :=
    Nat.pow_dvd_pow _ hd
  rw [Nat.mul_assoc (linTestAux Dmax r).factorial]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.mul_dvd_mul h1 h2) _) _

private lemma valid_card_dvd_linTestRowR {d Dmax r c : ℕ} (hd : d ≤ Dmax) (hc0 : 0 < c)
    (hcle : c ≤ Fintype.card (Grid d (linTestK1 Dmax r))) :
    c ∣ (linTestAux Dmax r).factorial *
      (linTestK1 Dmax r + 1) ^ (2 * Dmax) * (2 * linTestK2 r + 1) ^ Dmax := by
  have hle : c ≤ linTestAux Dmax r :=
    hcle.trans (by rw [card_grid, linTestAux]; exact Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_factorial hc0 hle) _) _

theorem countFin_equiv {α : Type*} [Fintype α] (e : α ≃ Fin (Fintype.card α))
    (P : α → Prop) [DecidablePred P] :
    countFin (fun r : Fin (Fintype.card α) ↦ P (e.symm r)) =
      (Finset.univ.filter P).card := by
  classical
  rw [countFin_eq_card_filter]
  exact Finset.card_bij (fun r _ ↦ e.symm r)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun a ha ↦ ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp ha).2⟩, e.symm_apply_apply a⟩)

private lemma log_add_eq_log_add_iff (a b c w : RealBox) :
    Real.log a.1 + Real.log b.1 = Real.log c.1 + Real.log w.1 ↔ a.1 * b.1 = c.1 * w.1 := by
  rw [← Real.log_mul a.pos.ne' b.pos.ne', ← Real.log_mul c.pos.ne' w.pos.ne']
  exact Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (mul_pos a.pos b.pos))
    (Set.mem_Ioi.mpr (mul_pos c.pos w.pos))

private lemma log_add_eq_log_iff (a b c : RealBox) :
    Real.log a.1 + Real.log b.1 = Real.log c.1 ↔ a.1 * b.1 = c.1 := by
  rw [← Real.log_mul a.pos.ne' b.pos.ne']
  exact Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (mul_pos a.pos b.pos)) (Set.mem_Ioi.mpr c.pos)

/-- Exact passing probability of `mkUnifLinearTest` in multiplicative mode (`isMul = true`). -/
theorem passProb_mkUnifLinearTest_mul {W m d Dmax r : ℕ} [DecidableEq ℝ] (hm : 0 < m)
    (hd : d ≤ Dmax) (zeroIdx : Fin m) (uPos : Fin m → Fin W)
    (aPos : Fin (linTestAux Dmax r) → Fin W) (M : _root_.Matrix (Fin m) (Fin d) ℤ) (q : ℝ)
    (buf : Fin W → RealBox) :
    LocalCqTest.passProb q (mkUnifLinearTest hm hd true zeroIdx uPos aPos M) buf =
      linearTestPassProb (linTestK2 r) M (fun i ↦ Real.log (buf (uPos i)).1)
        (fun x ↦ Real.log (buf (aPos (gridEmbed hd x))).1) := by
  cases Subsingleton.elim ‹DecidableEq ℝ› (Classical.decEq ℝ)
  classical
  set k₁ := linTestK1 Dmax r
  set k₂ := linTestK2 r
  set α : Fin m → ℝ := fun i ↦ Real.log (buf (uPos i)).1
  set A : Grid d k₁ → ℝ := fun x ↦ Real.log (buf (aPos (gridEmbed hd x))).1
  have hL : 0 < linTestHalfR m Dmax r := linTestHalfR_pos hm Dmax r
  unfold mkUnifLinearTest
  rw [passProb_mixLocalTests (by decide) hL, Fin.sum_univ_two]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  have hmid : LocalCqTest.passProb q
      (unifMidBranch (m := m) hd true (uPos zeroIdx) aPos) buf = midpointPassProb k₂ A := by
    let MidDom := (Grid d k₁ × Grid d k₁) × Grid d (2 * k₂)
    have hMidPos : 0 < Fintype.card MidDom := by
      simp only [MidDom, Fintype.card_prod, card_grid]; positivity
    let midEquiv := Fintype.equivFin MidDom
    let P : MidDom → Prop := fun p ↦ midpointTriplePasses A p.1.1 p.1.2 p.2
    have hiff (s : Fin (linTestHalfR m Dmax r)) :
        (unifMidBranch (m := m) hd true (uPos zeroIdx) aPos s).Pass q buf ↔
          P (midEquiv.symm ⟨s.1 % Fintype.card MidDom, Nat.mod_lt _ hMidPos⟩) := by
      set p := midEquiv.symm ⟨s.1 % Fintype.card MidDom, Nat.mod_lt _ hMidPos⟩
      change LocalCqTest.Pass q buf
        (if hx₂ : inGrid k₁ (midpointPartner p.1.1 p.2) then _ else _) ↔ P p
      by_cases hx₂ : inGrid k₁ (midpointPartner p.1.1 p.2)
      · by_cases hy₂ : inGrid k₁ (midpointPartner p.1.2 p.2)
        · rw [dite_eq_left hx₂, dite_eq_left hy₂]
          change (buf (aPos (gridEmbed hd p.1.1))).1 *
              (buf (aPos (gridEmbed hd (gridOfInt (midpointPartner p.1.1 p.2) hx₂)))).1 =
            (buf (aPos (gridEmbed hd p.1.2))).1 *
              (buf (aPos (gridEmbed hd (gridOfInt (midpointPartner p.1.2 p.2) hy₂)))).1 ↔
            midpointTriplePasses A p.1.1 p.1.2 p.2
          exact ⟨fun h _ _ ↦ (log_add_eq_log_add_iff _ _ _ _).mpr h,
            fun h ↦ (log_add_eq_log_add_iff _ _ _ _).mp (h hx₂ hy₂)⟩
        · rw [dite_eq_left hx₂, dite_eq_right hy₂]
          exact ⟨fun _ _ h ↦ absurd h hy₂, fun _ ↦ trivial⟩
      · rw [dite_eq_right hx₂]
        exact ⟨fun _ h _ ↦ absurd h hx₂, fun _ ↦ trivial⟩
    have hcongr : countFin (fun s : Fin (linTestHalfR m Dmax r) ↦
        (unifMidBranch (m := m) hd true (uPos zeroIdx) aPos s).Pass q buf) =
        countFin (fun s : Fin (linTestHalfR m Dmax r) ↦
          P (midEquiv.symm ⟨s.1 % Fintype.card MidDom, Nat.mod_lt _ hMidPos⟩)) := by
      simp only [countFin_eq_card_filter]; congr 1; ext s; simp [hiff s]
    unfold LocalCqTest.passProb
    rw [hcongr, countFin_mod_div hL hMidPos (card_midDom_dvd_linTestHalfR hd)
        (fun r ↦ P (midEquiv.symm r)),
      countFin_equiv midEquiv P]; rfl
  have hrow : LocalCqTest.passProb q (unifRowBranch hm hd true zeroIdx uPos aPos M) buf =
      (∑ i : Fin m, rowConsistencyProb M α A i) / (m : ℝ) := by
    let Lrow := (linTestAux Dmax r).factorial *
      (linTestK1 Dmax r + 1) ^ (2 * Dmax) * (2 * linTestK2 r + 1) ^ Dmax
    have hLrow_pos : 0 < Lrow := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _))
    have hL_eq : linTestHalfR m Dmax r = m * Lrow := by simp [linTestHalfR, Lrow, Nat.mul_assoc]
    let Qp : Fin m → Fin Lrow → Prop := fun i t ↦
      let valid : Finset (Grid d k₁) :=
        Finset.univ.filter fun x : Grid d k₁ ↦ inGrid k₁ (gridToInt x + M i)
      (if hvc : 0 < valid.card then
        let vEquiv := Fintype.equivFin {x : Grid d k₁ // x ∈ valid}
        have hidx : t.1 % valid.card < Fintype.card {x : Grid d k₁ // x ∈ valid} := by
          rw [Fintype.card_coe]; exact Nat.mod_lt _ hvc
        let xSub := vEquiv.symm ⟨t.1 % valid.card, hidx⟩
        have hx : inGrid k₁ (gridToInt xSub.1 + M i) := (Finset.mem_filter.mp xSub.2).2
        ({ op := CqOp.mul3,
           idx := ![uPos i, aPos (gridEmbed hd xSub.1),
             aPos (gridEmbed hd (gridOfInt (gridToInt xSub.1 + M i) hx)), uPos i] } :
          LocalCqTest W)
      else LocalCqTest.trivial (uPos zeroIdx)).Pass q buf
    have hsplit : LocalCqTest.passProb q (unifRowBranch hm hd true zeroIdx uPos aPos M) buf =
        (∑ i : Fin m, (countFin (Qp i) : ℝ) / (Lrow : ℝ)) / (m : ℝ) := by
      rw [← countFin_split_div hm hLrow_pos Qp]; rfl
    rw [hsplit]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let valid : Finset (Grid d k₁) :=
      Finset.univ.filter fun x : Grid d k₁ ↦ inGrid k₁ (gridToInt x + M i)
    by_cases hvc : valid.card = 0
    · have hn0 : ¬ 0 < valid.card := by omega
      have hQtrue : ∀ t : Fin Lrow, Qp i t := fun _ ↦ by
        dsimp only [Qp]; rw [dite_eq_right hn0]; trivial
      rw [countFin_eq_card_filter, Finset.filter_true_of_mem (fun t _ ↦ hQtrue t),
        Finset.card_univ, Fintype.card_fin, div_self (by positivity)]
      change (1 : ℝ) = if valid.card = 0 then 1 else _
      simp [hvc]
    · have hvc_pos : 0 < valid.card := Nat.pos_of_ne_zero hvc
      have hcard_sub : Fintype.card {x : Grid d k₁ // x ∈ valid} = valid.card :=
        Fintype.card_coe valid
      have hsub_pos : 0 < Fintype.card {x : Grid d k₁ // x ∈ valid} := hcard_sub ▸ hvc_pos
      let vEquiv := Fintype.equivFin {x : Grid d k₁ // x ∈ valid}
      let Rsub : {x : Grid d k₁ // x ∈ valid} → Prop := fun xSub ↦
        have hx : inGrid k₁ (gridToInt xSub.1 + M i) := (Finset.mem_filter.mp xSub.2).2
        α i + A xSub.1 = A (gridOfInt (gridToInt xSub.1 + M i) hx)
      have hQp_iff (t : Fin Lrow) :
          Qp i t ↔ Rsub (vEquiv.symm ⟨t.1 % Fintype.card {x : Grid d k₁ // x ∈ valid},
            Nat.mod_lt _ hsub_pos⟩) := by
        simp only [Qp, valid, hvc_pos, ↓reduceDIte, LocalCqTest.Pass, CqOp.eval4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rsub, α, A, hcard_sub]
        exact (log_add_eq_log_iff _ _ _).symm
      have hcnt : countFin (Qp i) =
          countFin (fun t : Fin Lrow ↦ Rsub (vEquiv.symm
            ⟨t.1 % Fintype.card {x : Grid d k₁ // x ∈ valid}, Nat.mod_lt _ hsub_pos⟩)) := by
        simp only [countFin_eq_card_filter]; congr 1; ext t; simp [hQp_iff t]
      have hdvd : Fintype.card {x : Grid d k₁ // x ∈ valid} ∣ Lrow := by
        rw [hcard_sub]
        exact valid_card_dvd_linTestRowR hd hvc_pos (Finset.card_le_univ valid)
      rw [hcnt, countFin_mod_div hLrow_pos hsub_pos hdvd (fun r ↦ Rsub (vEquiv.symm r)),
        countFin_equiv vEquiv Rsub, hcard_sub]
      change _ = (if valid.card = 0 then 1 else _)
      rw [ite_eq_right hvc]; congr 2
      refine Finset.card_bij (fun xSub _ ↦ xSub.1)
        (fun xSub hxS ↦ by
          have hr : Rsub xSub := (Finset.mem_filter.mp hxS).2
          have hx : inGrid k₁ (gridToInt xSub.1 + M i) := (Finset.mem_filter.mp xSub.2).2
          refine Finset.mem_filter.mpr ⟨xSub.2, ?_⟩
          rw [dite_eq_left hx, decide_eq_true_eq]; exact hr)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hxF ↦ by
          rcases Finset.mem_filter.mp hxF with ⟨hxv, hdec⟩
          have hx : inGrid k₁ (gridToInt x + M i) := (Finset.mem_filter.mp hxv).2
          simp only [dite_eq_left hx, decide_eq_true_eq] at hdec
          exact ⟨⟨x, hxv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec⟩, rfl⟩)
  rw [hmid, hrow]
  change _ = if m = 0 then midpointPassProb k₂ A else _
  rw [ite_eq_right hm.ne']
  push_cast; ring

/-- Exact passing probability of `mkUnifLinearTest` in shifted-additive mode (`isMul = false`). -/
theorem passProb_mkUnifLinearTest_shiftAdd {W m d Dmax r : ℕ} [DecidableEq ℝ] (hm : 0 < m)
    (hd : d ≤ Dmax) (zeroIdx : Fin m) (uPos : Fin m → Fin W)
    (aPos : Fin (linTestAux Dmax r) → Fin W) (M : _root_.Matrix (Fin m) (Fin d) ℤ) (q : ℝ)
    (buf : Fin W → RealBox) :
    LocalCqTest.passProb q (mkUnifLinearTest hm hd false zeroIdx uPos aPos M) buf =
      linearTestPassProb (linTestK2 r) M
        (fun i ↦ (buf (uPos i)).1 - (buf (uPos zeroIdx)).1)
        (fun x ↦ (buf (aPos (gridEmbed hd x))).1) := by
  cases Subsingleton.elim ‹DecidableEq ℝ› (Classical.decEq ℝ)
  classical
  set k₁ := linTestK1 Dmax r
  set k₂ := linTestK2 r
  set α : Fin m → ℝ := fun i ↦ (buf (uPos i)).1 - (buf (uPos zeroIdx)).1
  set A : Grid d k₁ → ℝ := fun x ↦ (buf (aPos (gridEmbed hd x))).1
  have hL : 0 < linTestHalfR m Dmax r := linTestHalfR_pos hm Dmax r
  unfold mkUnifLinearTest
  rw [passProb_mixLocalTests (by decide) hL, Fin.sum_univ_two]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  have hmid : LocalCqTest.passProb q
      (unifMidBranch (m := m) hd false (uPos zeroIdx) aPos) buf = midpointPassProb k₂ A := by
    let MidDom := (Grid d k₁ × Grid d k₁) × Grid d (2 * k₂)
    have hMidPos : 0 < Fintype.card MidDom := by
      simp only [MidDom, Fintype.card_prod, card_grid]; positivity
    let midEquiv := Fintype.equivFin MidDom
    let P : MidDom → Prop := fun p ↦ midpointTriplePasses A p.1.1 p.1.2 p.2
    have hiff (s : Fin (linTestHalfR m Dmax r)) :
        (unifMidBranch (m := m) hd false (uPos zeroIdx) aPos s).Pass q buf ↔
          P (midEquiv.symm ⟨s.1 % Fintype.card MidDom, Nat.mod_lt _ hMidPos⟩) := by
      set p := midEquiv.symm ⟨s.1 % Fintype.card MidDom, Nat.mod_lt _ hMidPos⟩
      change LocalCqTest.Pass q buf
        (if hx₂ : inGrid k₁ (midpointPartner p.1.1 p.2) then _ else _) ↔ P p
      by_cases hx₂ : inGrid k₁ (midpointPartner p.1.1 p.2)
      · by_cases hy₂ : inGrid k₁ (midpointPartner p.1.2 p.2)
        · rw [dite_eq_left hx₂, dite_eq_left hy₂]
          change (buf (aPos (gridEmbed hd p.1.1))).1 +
              (buf (aPos (gridEmbed hd (gridOfInt (midpointPartner p.1.1 p.2) hx₂)))).1 =
            (buf (aPos (gridEmbed hd p.1.2))).1 +
              (buf (aPos (gridEmbed hd (gridOfInt (midpointPartner p.1.2 p.2) hy₂)))).1 ↔
            midpointTriplePasses A p.1.1 p.1.2 p.2
          exact ⟨fun h _ _ ↦ h, fun h ↦ h hx₂ hy₂⟩
        · rw [dite_eq_left hx₂, dite_eq_right hy₂]
          exact ⟨fun _ _ h ↦ absurd h hy₂, fun _ ↦ trivial⟩
      · rw [dite_eq_right hx₂]
        exact ⟨fun _ h _ ↦ absurd h hx₂, fun _ ↦ trivial⟩
    have hcongr : countFin (fun s : Fin (linTestHalfR m Dmax r) ↦
        (unifMidBranch (m := m) hd false (uPos zeroIdx) aPos s).Pass q buf) =
        countFin (fun s : Fin (linTestHalfR m Dmax r) ↦
          P (midEquiv.symm ⟨s.1 % Fintype.card MidDom, Nat.mod_lt _ hMidPos⟩)) := by
      simp only [countFin_eq_card_filter]; congr 1; ext s; simp [hiff s]
    unfold LocalCqTest.passProb
    rw [hcongr, countFin_mod_div hL hMidPos (card_midDom_dvd_linTestHalfR hd)
        (fun r ↦ P (midEquiv.symm r)),
      countFin_equiv midEquiv P]; rfl
  have hrow : LocalCqTest.passProb q (unifRowBranch hm hd false zeroIdx uPos aPos M) buf =
      (∑ i : Fin m, rowConsistencyProb M α A i) / (m : ℝ) := by
    let Lrow := (linTestAux Dmax r).factorial *
      (linTestK1 Dmax r + 1) ^ (2 * Dmax) * (2 * linTestK2 r + 1) ^ Dmax
    have hLrow_pos : 0 < Lrow := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.pow_pos (Nat.succ_pos _))) (Nat.pow_pos (Nat.succ_pos _))
    have hL_eq : linTestHalfR m Dmax r = m * Lrow := by simp [linTestHalfR, Lrow, Nat.mul_assoc]
    let Qp : Fin m → Fin Lrow → Prop := fun i t ↦
      let valid : Finset (Grid d k₁) :=
        Finset.univ.filter fun x : Grid d k₁ ↦ inGrid k₁ (gridToInt x + M i)
      (if hvc : 0 < valid.card then
        let vEquiv := Fintype.equivFin {x : Grid d k₁ // x ∈ valid}
        have hidx : t.1 % valid.card < Fintype.card {x : Grid d k₁ // x ∈ valid} := by
          rw [Fintype.card_coe]; exact Nat.mod_lt _ hvc
        let xSub := vEquiv.symm ⟨t.1 % valid.card, hidx⟩
        have hx : inGrid k₁ (gridToInt xSub.1 + M i) := (Finset.mem_filter.mp xSub.2).2
        ({ op := CqOp.add4,
           idx := ![uPos i, aPos (gridEmbed hd xSub.1),
             aPos (gridEmbed hd (gridOfInt (gridToInt xSub.1 + M i) hx)), uPos zeroIdx] } :
          LocalCqTest W)
      else LocalCqTest.trivial (uPos zeroIdx)).Pass q buf
    have hsplit : LocalCqTest.passProb q (unifRowBranch hm hd false zeroIdx uPos aPos M) buf =
        (∑ i : Fin m, (countFin (Qp i) : ℝ) / (Lrow : ℝ)) / (m : ℝ) := by
      rw [← countFin_split_div hm hLrow_pos Qp]; rfl
    rw [hsplit]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let valid : Finset (Grid d k₁) :=
      Finset.univ.filter fun x : Grid d k₁ ↦ inGrid k₁ (gridToInt x + M i)
    by_cases hvc : valid.card = 0
    · have hn0 : ¬ 0 < valid.card := by omega
      have hQtrue : ∀ t : Fin Lrow, Qp i t := fun _ ↦ by
        dsimp only [Qp]; rw [dite_eq_right hn0]; trivial
      rw [countFin_eq_card_filter, Finset.filter_true_of_mem (fun t _ ↦ hQtrue t),
        Finset.card_univ, Fintype.card_fin, div_self (by positivity)]
      change (1 : ℝ) = if valid.card = 0 then 1 else _
      simp [hvc]
    · have hvc_pos : 0 < valid.card := Nat.pos_of_ne_zero hvc
      have hcard_sub : Fintype.card {x : Grid d k₁ // x ∈ valid} = valid.card :=
        Fintype.card_coe valid
      have hsub_pos : 0 < Fintype.card {x : Grid d k₁ // x ∈ valid} := hcard_sub ▸ hvc_pos
      let vEquiv := Fintype.equivFin {x : Grid d k₁ // x ∈ valid}
      let Rsub : {x : Grid d k₁ // x ∈ valid} → Prop := fun xSub ↦
        have hx : inGrid k₁ (gridToInt xSub.1 + M i) := (Finset.mem_filter.mp xSub.2).2
        α i + A xSub.1 = A (gridOfInt (gridToInt xSub.1 + M i) hx)
      have hQp_iff (t : Fin Lrow) :
          Qp i t ↔ Rsub (vEquiv.symm ⟨t.1 % Fintype.card {x : Grid d k₁ // x ∈ valid},
            Nat.mod_lt _ hsub_pos⟩) := by
        simp only [Qp, valid, hvc_pos, ↓reduceDIte, LocalCqTest.Pass, CqOp.eval4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rsub, α, A, hcard_sub]
        constructor <;> (intro h; linarith)
      have hcnt : countFin (Qp i) =
          countFin (fun t : Fin Lrow ↦ Rsub (vEquiv.symm
            ⟨t.1 % Fintype.card {x : Grid d k₁ // x ∈ valid}, Nat.mod_lt _ hsub_pos⟩)) := by
        simp only [countFin_eq_card_filter]; congr 1; ext t; simp [hQp_iff t]
      have hdvd : Fintype.card {x : Grid d k₁ // x ∈ valid} ∣ Lrow := by
        rw [hcard_sub]
        exact valid_card_dvd_linTestRowR hd hvc_pos (Finset.card_le_univ valid)
      rw [hcnt, countFin_mod_div hLrow_pos hsub_pos hdvd (fun r ↦ Rsub (vEquiv.symm r)),
        countFin_equiv vEquiv Rsub, hcard_sub]
      change _ = (if valid.card = 0 then 1 else _)
      rw [ite_eq_right hvc]; congr 2
      refine Finset.card_bij (fun xSub _ ↦ xSub.1)
        (fun xSub hxS ↦ by
          have hr : Rsub xSub := (Finset.mem_filter.mp hxS).2
          have hx : inGrid k₁ (gridToInt xSub.1 + M i) := (Finset.mem_filter.mp xSub.2).2
          refine Finset.mem_filter.mpr ⟨xSub.2, ?_⟩
          rw [dite_eq_left hx, decide_eq_true_eq]; exact hr)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hxF ↦ by
          rcases Finset.mem_filter.mp hxF with ⟨hxv, hdec⟩
          have hx : inGrid k₁ (gridToInt x + M i) := (Finset.mem_filter.mp hxv).2
          simp only [dite_eq_left hx, decide_eq_true_eq] at hdec
          exact ⟨⟨x, hxv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec⟩, rfl⟩)
  rw [hmid, hrow]
  change _ = if m = 0 then midpointPassProb k₂ A else _
  rw [ite_eq_right hm.ne']
  push_cast; ring

@[simp] theorem CqOp.eval4_eqxy (q : ℝ) (v : Fin 4 → RealBox) :
    CqOp.eqxy.eval4 q v ↔ (v 0).1 = (v 1).1 := Iff.rfl
@[simp] theorem CqOp.eval4_scaleOneAdd (q : ℝ) (v : Fin 4 → RealBox) :
    CqOp.scaleOneAdd.eval4 q v ↔ (1 + q) * (v 0).1 = (v 1).1 := Iff.rfl
@[simp] theorem CqOp.eval4_add3 (q : ℝ) (v : Fin 4 → RealBox) :
    CqOp.add3.eval4 q v ↔ (v 0).1 + (v 1).1 = (v 2).1 := Iff.rfl
@[simp] theorem CqOp.eval4_add4 (q : ℝ) (v : Fin 4 → RealBox) :
    CqOp.add4.eval4 q v ↔ (v 0).1 + (v 1).1 = (v 2).1 + (v 3).1 := Iff.rfl
@[simp] theorem CqOp.eval4_mul3 (q : ℝ) (v : Fin 4 → RealBox) :
    CqOp.mul3.eval4 q v ↔ (v 0).1 * (v 1).1 = (v 2).1 := Iff.rfl
@[simp] theorem CqOp.eval4_mul4 (q : ℝ) (v : Fin 4 → RealBox) :
    CqOp.mul4.eval4 q v ↔ (v 0).1 * (v 1).1 = (v 2).1 * (v 3).1 := Iff.rfl
@[simp] theorem CqOp.eval4_triv (q : ℝ) (v : Fin 4 → RealBox) :
    CqOp.triv.eval4 q v ↔ True := Iff.rfl

@[simp]
theorem LocalCqTest.pass_mk {W : ℕ} (q : ℝ) (op : CqOp) (idx : Fin 4 → Fin W)
    (buf : Fin W → RealBox) :
    (LocalCqTest.mk op idx).Pass q buf ↔ op.eval4 q (fun j ↦ buf (idx j)) := Iff.rfl

theorem LocalCqTest.passProb_eq_countFin_div {W R : ℕ} (q : ℝ) (tests : Fin R → LocalCqTest W)
    (buf : Fin W → RealBox) :
    LocalCqTest.passProb q tests buf =
      (countFin (fun r : Fin R ↦ (tests r).Pass q buf) : ℝ) / (R : ℝ) := rfl

@[simp]
theorem cubeEquiv_symm_cubeZeroIdx (n : ℕ) :
    (cubeEquiv n).symm (cubeZeroIdx n) = fun _ ↦ false := by
  simp [cubeZeroIdx]

theorem encodeShifted_eq_prod {n : ℕ} (α : Fin n → ℝ) (σ : Fin n → Bool) :
    encodeShifted α σ = ∏ i : Fin n, if σ i then (1 + α i) else 1 := rfl

theorem linTestK2_eq_mul (r : ℕ) : linTestK2 r = 16 * r := rfl
theorem linTestK1_eq_mul (Dmax r : ℕ) : linTestK1 Dmax r = 32 * Dmax * linTestK2 r := rfl

theorem CqOp.eval4_iff (q : ℝ) (op : CqOp) (v : Fin 4 → RealBox) :
    op.eval4 q v ↔ match op with
      | .eqxy => (v 0).1 = (v 1).1
      | .scaleOneAdd => (1 + q) * (v 0).1 = (v 1).1
      | .add3 => (v 0).1 + (v 1).1 = (v 2).1
      | .add4 => (v 0).1 + (v 1).1 = (v 2).1 + (v 3).1
      | .mul3 => (v 0).1 * (v 1).1 = (v 2).1
      | .mul4 => (v 0).1 * (v 1).1 = (v 2).1 * (v 3).1
      | .triv => True := Iff.rfl

theorem LocalCqTest.pass_iff {W : ℕ} (q : ℝ) (buf : Fin W → RealBox) (t : LocalCqTest W) :
    t.Pass q buf ↔ t.op.eval4 q (fun j ↦ buf (t.idx j)) := Iff.rfl

end Papers.arxiv_2605_23517
