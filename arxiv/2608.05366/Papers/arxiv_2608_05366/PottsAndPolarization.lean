module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo Junior,
   "Subexponential Bohnenblust-Hille Inequalities on Finite Cyclic Groups", arXiv:2608.05366v2,
   https://arxiv.org/abs/2608.05366v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05366.Defs
public import PaperLib.Probability.LogSobolev.CompleteGraph

import PaperLib.Analysis.Polynomial.ChebyshevBernstein
import PaperLib.Probability.LogSobolev.CompleteGraphHypercontractivity
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Potts Hypercontractivity and Q-ary Mixed Polarization

This module formalizes Section 3.1, Appendix A, and Section 3.3 of Pellegrino and Raposo
(`arXiv:2608.05366`), establishing the cyclic Potts hypercontractive inequalities on `C_q^N` and
the mixed polarization estimate for the symmetric `d`-linear form `L_f`.

## Main declarations

* `pottsSingleOp`, `pottsCoordOp`, `pottsProductOp`: single-coordinate Potts/depolarizing operator
  `T_ρ`, coordinate operator `T_{ρ,j}`, and `N`-fold product `T_ρ^{⊗ N}`.
* `pottsExp_eq_completeGraphHyperExp`, `pottsCoordOp_cyclicChar`, `pottsProductOp_cyclicChar`,
  `fourierCoeff_pottsProductOp`, `pottsProductOp_fourier`: matching the Potts exponent `γ_q` with
  `ProbabilityTheory.completeGraphHyperExp q` and the Fourier multiplier formula
  `T_ρ^{⊗ N}(x^α) = ρ^{s(α)} x^α`.
* `potts_hypercontractivity`: Potts hypercontractivity `‖T_ρ^{⊗ N} f‖_2 ≤ ‖f‖_p` for `1 < p ≤ 2`
  and `0 ≤ ρ ≤ (p - 1)^{γ_q}` (`\label{prop:Potts-body}`, `\label{eq:Potts-HC}`).
* `low_interaction_lp_l2`, `potts_recurrence_factor`: low-interaction `L_p`--`L_2` inequality
  `‖f‖_2 ≤ (p - 1)^{-γ_q k} ‖f‖_p` and the recurrence specialization `p = p_m`, `k = d - m`.
* `bernstein_coeff_estimate`: Bernstein-basis coefficient bound
  (`\label{lem:Bernstein-coefficient-estimate}`).
* `polarizationConst`, `qary_mixed_polarization`, `qary_combinatorial_identity`: mixed
  polarization constant `A_{d,m}`, random-mixing inequality
  `‖L_f(ζ(x)^m, ζ(y)^{d-m})‖ ≤ A_{d,m} ‖f‖_∞`, and `A_{d,m} = choose (2d) (2m) / choose d m`.

## Source correspondence

* `DOC-20260820-WA0036_final_black_no_ref_thanks.tex`:
  `\label{sec:potts}`, `\label{eq:Potts-operator}`, `\label{eq:Potts-product-domain}`,
  `\label{eq:Potts-product-Fourier}`, `\label{prop:Potts-body}`, `\label{eq:Potts-HC}`,
  `\label{cor:low-support-Lp-L2}`, `\label{eq:low-support-Lp-L2}`,
  `\label{cor:Potts-factor-body}`, `\label{eq:Potts-factor-body}`, `\label{app:potts-details}`,
  `\label{sec:polarization}`, `\label{lem:Bernstein-coefficient-estimate}`,
  `\label{eq:Bernstein-expansion}`, `\label{eq:Bernstein-coefficient-bound}`,
  `\label{lem:qary-mixed-polarization}`, `\label{eq:qary-mixed-polarization}`,
  `\label{eq:Adm-sum-q}`, `\label{lem:qary-combinatorial-identity}`,
  `\label{eq:qary-combinatorial-identity}`, `\label{eq:Adm-exact-q}`.
-/

namespace Papers.arxiv_2608_05366

public section

noncomputable section

open Finset
open scoped BigOperators Papers.arxiv_2608_05366

/-! ### Potts operators, Fourier action, and hypercontractivity -/

/-- Single-coordinate Potts / depolarizing operator `T_ρ` on `C_q → ℂ`
(`\label{eq:Potts-operator}`). -/
def pottsSingleOp {q : ℕ} [NeZero q] (ρ : ℝ) (g : CyclicGroup q → ℂ) (a : CyclicGroup q) : ℂ :=
  ProbabilityTheory.depolarizingOp ρ g a

lemma pottsSingleOp_def {q : ℕ} [NeZero q] (ρ : ℝ) (g : CyclicGroup q → ℂ)
    (a : CyclicGroup q) :
    pottsSingleOp ρ g a =
      (ρ : ℂ) * g a + ((1 - ρ : ℝ) : ℂ) * ((∑ b : CyclicGroup q, g b) / (q : ℂ)) := by
  dsimp only [pottsSingleOp]
  rw [ProbabilityTheory.depolarizingOp_apply, card_cyclicGroup]

/-- Coordinatewise Potts operator `T_{ρ,j}` acting on coordinate `j` of `C_q^N`. -/
def pottsCoordOp {N q : ℕ} [NeZero q] (j : Fin N) (ρ : ℝ)
    (f : (Fin N → CyclicGroup q) → ℂ) (x : Fin N → CyclicGroup q) : ℂ :=
  ProbabilityTheory.coordDepolarizingOp j ρ f x

lemma pottsCoordOp_def {N q : ℕ} [NeZero q] (j : Fin N) (ρ : ℝ)
    (f : (Fin N → CyclicGroup q) → ℂ) (x : Fin N → CyclicGroup q) :
    pottsCoordOp j ρ f x =
      (ρ : ℂ) * f x +
        ((1 - ρ : ℝ) : ℂ) * ((∑ a : CyclicGroup q, f (Function.update x j a)) / (q : ℂ)) := by
  dsimp only [pottsCoordOp]
  rw [ProbabilityTheory.coordDepolarizingOp_apply, card_cyclicGroup]

/-- Product Potts operator `T_ρ^{⊗ N}` on `C_q^N` (`\label{eq:Potts-product-domain}`). -/
def pottsProductOp {N q : ℕ} [NeZero q] (ρ : ℝ)
    (f : (Fin N → CyclicGroup q) → ℂ) (x : Fin N → CyclicGroup q) : ℂ :=
  ProbabilityTheory.prodDepolarizingOp ρ f x

lemma pottsProductOp_def {N q : ℕ} [NeZero q] (ρ : ℝ)
    (f : (Fin N → CyclicGroup q) → ℂ) (x : Fin N → CyclicGroup q) :
    pottsProductOp ρ f x = ProbabilityTheory.prodDepolarizingOp ρ f x := by rfl

/-- Normalization match between `pottsExp q` and `ProbabilityTheory.completeGraphHyperExp q`
(`\label{app:potts-details}`). -/
theorem pottsExp_eq_completeGraphHyperExp {q : ℕ} (hq : 2 ≤ q) :
    pottsExp q = ProbabilityTheory.completeGraphHyperExp q := by
  rcases eq_or_lt_of_le hq with rfl | hq3
  · rw [pottsExp_two, ProbabilityTheory.completeGraphHyperExp_two]
  · rw [pottsExp_of_three_le hq3, ProbabilityTheory.completeGraphHyperExp_of_three_le hq3]

lemma cyclicLpNorm_eq_uniformLpNorm {N q : ℕ} [NeZero q] (p : ℝ)
    (f : (Fin N → CyclicGroup q) → ℂ) :
    cyclicLpNorm p f = ProbabilityTheory.uniformLpNorm p f := by
  rw [cyclicLpNorm_def, ProbabilityTheory.uniformLpNorm_def]
  congr 1
  rw [cyclicExpectReal_def, ProbabilityTheory.uniformExpect_def]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, card_cyclicGroup, Nat.cast_pow]

private lemma sum_toComplex_pow_zmod {q : ℕ} [NeZero q] (u : ZMod q) :
    ∑ a : CyclicGroup q, toComplex a ^ u.val = if u = 0 then (q : ℂ) else 0 := by
  have h1 := cyclicExpect_cyclicChar_eq_ite (N := 1) (q := q) (fun _ ↦ u)
  rw [cyclicExpect_def, pow_one] at h1
  let e1 : CyclicGroup q ≃ (Fin 1 → CyclicGroup q) :=
    { toFun := fun a _ ↦ a
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ congrArg x (Fin.fin_one_eq_zero i).symm }
  have hsum : (∑ x : Fin 1 → CyclicGroup q, cyclicChar (fun _ ↦ u) x) =
      ∑ a : CyclicGroup q, toComplex a ^ u.val := by
    rw [← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [e1, cyclicChar_def]
  rw [hsum] at h1
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  by_cases hu : u = 0
  · subst hu
    have hfn : (fun _ : Fin 1 ↦ (0 : ZMod q)) = 0 := rfl
    simp only [hfn, ↓reduceIte] at h1 ⊢
    exact (div_eq_one_iff_eq hq_ne).mp h1
  · have hfn : (fun _ : Fin 1 ↦ u) ≠ 0 := fun h ↦ hu (congrFun h 0)
    simp only [hfn, ↓reduceIte] at h1
    simp only [hu, ↓reduceIte]
    exact (div_eq_zero_iff.mp h1).resolve_right hq_ne

/-- Single-coordinate Potts action on a Fourier character `x^α`. -/
theorem pottsCoordOp_cyclicChar {N q : ℕ} [NeZero q] (j : Fin N) (ρ : ℝ)
    (α : Fin N → ZMod q) (x : Fin N → CyclicGroup q) :
    pottsCoordOp j ρ (cyclicChar α) x =
      (if α j = 0 then (1 : ℂ) else (ρ : ℂ)) * cyclicChar α x := by
  rw [pottsCoordOp_def]
  have hchar_upd : ∀ a : CyclicGroup q,
      cyclicChar α (Function.update x j a) =
        toComplex a ^ (α j).val *
          ∏ k ∈ Finset.univ.erase j, toComplex (x k) ^ (α k).val := by
    intro a
    rw [cyclicChar_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hsum : (∑ a : CyclicGroup q, cyclicChar α (Function.update x j a)) / (q : ℂ) =
      if α j = 0 then cyclicChar α x else 0 := by
    simp_rw [hchar_upd, ← Finset.sum_mul, sum_toComplex_pow_zmod]
    split_ifs with hj
    · have hj_val : (α j).val = 0 := (ZMod.val_eq_zero (α j)).mpr hj
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      rw [mul_comm (q : ℂ), mul_div_cancel_right₀ _ hq_ne, cyclicChar_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hj_val, pow_zero, one_mul]
    · simp
  rw [hsum]
  split_ifs with hj
  · push_cast; ring
  · simp

private lemma finsetDepolarizingOp_cyclicChar {N q : ℕ} [NeZero q]
    (s : Finset (Fin N)) (ρ : ℝ) (α : Fin N → ZMod q) (x : Fin N → CyclicGroup q) :
    ProbabilityTheory.finsetDepolarizingOp s ρ (cyclicChar α) x =
      ((ρ : ℂ) ^ (s ∩ charSupp α).card) * cyclicChar α x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp [ProbabilityTheory.finsetDepolarizingOp_empty]
  | @insert j s hj ih =>
    rw [ProbabilityTheory.finsetDepolarizingOp_insert hj]
    have hconst : ProbabilityTheory.finsetDepolarizingOp s ρ (cyclicChar α) =
        fun y ↦ ((ρ : ℂ) ^ (s ∩ charSupp α).card) * cyclicChar α y := by
      ext y; exact ih y
    rw [hconst, ProbabilityTheory.coordDepolarizingOp_apply]
    have hcoord := pottsCoordOp_cyclicChar j ρ α x
    rw [pottsCoordOp_def] at hcoord
    have hlin : (ρ : ℂ) * (((ρ : ℂ) ^ (s ∩ charSupp α).card) * cyclicChar α x) +
        ((1 - ρ : ℝ) : ℂ) *
          ((∑ a : CyclicGroup q,
            ((ρ : ℂ) ^ (s ∩ charSupp α).card) * cyclicChar α (Function.update x j a)) /
            (Fintype.card (CyclicGroup q) : ℂ)) =
        ((ρ : ℂ) ^ (s ∩ charSupp α).card) *
          ((ρ : ℂ) * cyclicChar α x +
            ((1 - ρ : ℝ) : ℂ) *
              ((∑ a : CyclicGroup q, cyclicChar α (Function.update x j a)) / (q : ℂ))) := by
      rw [← Finset.mul_sum, mul_div_assoc, card_cyclicGroup]
      ring
    rw [hlin, hcoord]
    by_cases hjα : α j = 0
    · have hj_not : j ∉ charSupp α := by simp [mem_charSupp, hjα]
      have hinter : insert j s ∩ charSupp α = s ∩ charSupp α :=
        Finset.insert_inter_of_notMem hj_not
      simp [hjα, hinter]
    · have hj_mem : j ∈ charSupp α := mem_charSupp.mpr hjα
      have hinter : insert j s ∩ charSupp α = insert j (s ∩ charSupp α) :=
        Finset.insert_inter_of_mem hj_mem
      have hj_not_inter : j ∉ s ∩ charSupp α := fun h ↦ hj (Finset.mem_inter.mp h).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjα), hinter,
        Finset.card_insert_of_notMem hj_not_inter, pow_succ]
      ring

/-- Action of the product Potts operator on characters (`\label{eq:Potts-product-Fourier}`):
`T_ρ^{⊗ N} x^α = ρ^{s(α)} x^α`. -/
theorem pottsProductOp_cyclicChar {N q : ℕ} [NeZero q] (ρ : ℝ)
    (α : Fin N → ZMod q) (x : Fin N → CyclicGroup q) :
    pottsProductOp ρ (cyclicChar α) x = (ρ : ℂ) ^ interactionOrder α * cyclicChar α x := by
  rw [pottsProductOp_def, ProbabilityTheory.prodDepolarizingOp_def]
  dsimp only
  rw [finsetDepolarizingOp_cyclicChar, Finset.univ_inter, interactionOrder_def]

private lemma finsetDepolarizingOp_add {N q : ℕ} [NeZero q] (s : Finset (Fin N)) (ρ : ℝ)
    (f g : (Fin N → CyclicGroup q) → ℂ) :
    ProbabilityTheory.finsetDepolarizingOp s ρ (fun x ↦ f x + g x) =
      fun x ↦ ProbabilityTheory.finsetDepolarizingOp s ρ f x +
        ProbabilityTheory.finsetDepolarizingOp s ρ g x := by
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [ProbabilityTheory.finsetDepolarizingOp_empty]
  | @insert j s hj ih =>
    ext x
    rw [ProbabilityTheory.finsetDepolarizingOp_insert hj,
      ProbabilityTheory.finsetDepolarizingOp_insert hj,
      ProbabilityTheory.finsetDepolarizingOp_insert hj, ih]
    simp only [ProbabilityTheory.coordDepolarizingOp_apply, Finset.sum_add_distrib, add_div]
    ring

private lemma finsetDepolarizingOp_smul {N q : ℕ} [NeZero q] (s : Finset (Fin N)) (ρ : ℝ)
    (c : ℂ) (f : (Fin N → CyclicGroup q) → ℂ) :
    ProbabilityTheory.finsetDepolarizingOp s ρ (fun x ↦ c * f x) =
      fun x ↦ c * ProbabilityTheory.finsetDepolarizingOp s ρ f x := by
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [ProbabilityTheory.finsetDepolarizingOp_empty]
  | @insert j s hj ih =>
    ext x
    rw [ProbabilityTheory.finsetDepolarizingOp_insert hj,
      ProbabilityTheory.finsetDepolarizingOp_insert hj, ih]
    simp only [ProbabilityTheory.coordDepolarizingOp_apply, ← Finset.mul_sum, mul_div_assoc]
    ring

private lemma finsetDepolarizingOp_sum {N q : ℕ} [NeZero q] {ι : Type*} (u : Finset ι)
    (s : Finset (Fin N)) (ρ : ℝ) (g : ι → (Fin N → CyclicGroup q) → ℂ) :
    ProbabilityTheory.finsetDepolarizingOp s ρ (fun x ↦ ∑ i ∈ u, g i x) =
      fun x ↦ ∑ i ∈ u, ProbabilityTheory.finsetDepolarizingOp s ρ (g i) x := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    ext x
    have hzero : (fun _ : Fin N → CyclicGroup q ↦ (0 : ℂ)) =
        fun y ↦ (0 : ℂ) * (fun _ ↦ 1) y := by ext; ring
    simp only [Finset.sum_empty]
    rw [hzero, finsetDepolarizingOp_smul]
    simp
  | @insert i u hi ih =>
    ext x
    simp only [Finset.sum_insert hi]
    rw [finsetDepolarizingOp_add, ih]

/-- Fourier multiplier formula for `T_ρ^{⊗ N}` (`\label{eq:Potts-product-Fourier}`):
`T_ρ^{⊗ N} f(x) = ∑_α ρ^{s(α)} f̂(α) x^α`. -/
theorem pottsProductOp_fourier {N q : ℕ} [NeZero q] (ρ : ℝ)
    (f : (Fin N → CyclicGroup q) → ℂ) (x : Fin N → CyclicGroup q) :
    pottsProductOp ρ f x =
      ∑ α : Fin N → ZMod q, (ρ : ℂ) ^ interactionOrder α * fourierCoeff f α * cyclicChar α x := by
  have hinv : f = fun y ↦ ∑ α : Fin N → ZMod q, fourierCoeff f α * cyclicChar α y := by
    ext y; exact fourier_inversion f y
  conv_lhs =>
    rw [hinv, pottsProductOp_def, ProbabilityTheory.prodDepolarizingOp_def]
    dsimp only
  rw [finsetDepolarizingOp_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [finsetDepolarizingOp_smul]
  dsimp only
  rw [finsetDepolarizingOp_cyclicChar, Finset.univ_inter, interactionOrder_def]
  ring

/-- Fourier coefficients of `T_ρ^{⊗ N} f`: `(T_ρ^{⊗ N} f)^hat(α) = ρ^{s(α)} f̂(α)`. -/
theorem fourierCoeff_pottsProductOp {N q : ℕ} [NeZero q] (ρ : ℝ)
    (f : (Fin N → CyclicGroup q) → ℂ) (α : Fin N → ZMod q) :
    fourierCoeff (pottsProductOp ρ f) α = (ρ : ℂ) ^ interactionOrder α * fourierCoeff f α := by
  have hfn : pottsProductOp ρ f =
      fun x ↦ ∑ β : Fin N → ZMod q,
        ((ρ : ℂ) ^ interactionOrder β * fourierCoeff f β) * cyclicChar β x := by
    ext x; exact pottsProductOp_fourier ρ f x
  rw [hfn, fourierCoeff_linear_comb]

/-- **Potts hypercontractivity** (`\label{prop:Potts-body}`, `\label{eq:Potts-HC}`):
for `q ≥ 2`, `1 < p ≤ 2`, `0 ≤ ρ ≤ (p - 1)^{γ_q}`, and every `f : C_q^N → ℂ`,
`‖T_ρ^{⊗ N} f‖_2 ≤ ‖f‖_p`. -/
theorem potts_hypercontractivity {N q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {p ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ (p - 1) ^ pottsExp q)
    (f : (Fin N → CyclicGroup q) → ℂ) :
    cyclicLpNorm 2 (pottsProductOp ρ f) ≤ cyclicLpNorm p f := by
  rw [cyclicLpNorm_eq_uniformLpNorm, cyclicLpNorm_eq_uniformLpNorm]
  have hexp :
      pottsExp q = ProbabilityTheory.completeGraphHyperExp (Fintype.card (CyclicGroup q)) := by
    rw [card_cyclicGroup, pottsExp_eq_completeGraphHyperExp hq]
  have hρ1' : ρ ≤ ((p - 1) / (2 - 1)) ^ ProbabilityTheory.completeGraphHyperExp
      (Fintype.card (CyclicGroup q)) := by
    rw [show (2 - 1 : ℝ) = 1 by norm_num, div_one, ← hexp]
    exact hρ1
  exact ProbabilityTheory.prodDepolarizingOp_hypercontractive hp1 hp2 hρ0 hρ1' f

/-- **Low-interaction `L_p`--`L_2` estimate** (`\label{cor:low-support-Lp-L2}`,
`\label{eq:low-support-Lp-L2}`): for `q ≥ 2`, `1 < p ≤ 2`, and `f ∈ V_{≤ k}(C_q^N)`,
`‖f‖_2 ≤ (p - 1)^{-γ_q k} ‖f‖_p`. -/
theorem low_interaction_lp_l2 {N q k : ℕ} [NeZero q] (hq : 2 ≤ q)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE k f) :
    cyclicLpNorm 2 f ≤ (p - 1) ^ (-pottsExp q * (k : ℝ)) * cyclicLpNorm p f := by
  let ρ : ℝ := (p - 1) ^ pottsExp q
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hp_sub _
  have hhc := potts_hypercontractivity hq hp1 hp2 hρ_pos.le le_rfl f
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) N
  have hl2_sq : ρ ^ (2 * k) * cyclicLpNorm 2 f ^ 2 ≤ cyclicLpNorm 2 (pottsProductOp ρ f) ^ 2 := by
    have hnorm_sq : ∀ g : (Fin N → CyclicGroup q) → ℂ,
        cyclicLpNorm 2 g ^ 2 = cyclicExpectReal (fun x ↦ ‖g x‖ ^ 2) := by
      intro g
      rw [cyclicLpNorm_def]
      have hnn : 0 ≤ cyclicExpectReal (fun x ↦ ‖g x‖ ^ (2 : ℝ)) := by
        rw [cyclicExpectReal_def]
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hq_pos.le
      simp only [Real.rpow_two] at hnn ⊢
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
      norm_num
    rw [hnorm_sq, hnorm_sq, parseval_cyclic, parseval_cyclic, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [fourierCoeff_pottsProductOp, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le, mul_pow, ← pow_mul]
    by_cases hα : interactionOrder α ≤ k
    · have hρ_le1 : ρ ≤ 1 := Real.rpow_le_one hp_sub.le (by linarith) (pottsExp_pos hq).le
      have hpow_le : ρ ^ (2 * k) ≤ ρ ^ (2 * interactionOrder α) :=
        pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by omega)
      rw [mul_comm (interactionOrder α) 2]
      exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
    · have hf0 : fourierCoeff f α = 0 :=
        (HasInteractionOrderLE_def k f).mp hf α (Nat.lt_of_not_le hα)
      simp [hf0]
  have hl2_nn : 0 ≤ cyclicLpNorm 2 f := by
    rw [cyclicLpNorm_def, cyclicExpectReal_def]
    exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le) _
  have hpotts_nn : 0 ≤ cyclicLpNorm 2 (pottsProductOp ρ f) := by
    rw [cyclicLpNorm_def, cyclicExpectReal_def]
    exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le) _
  have hpow_le : (ρ ^ k * cyclicLpNorm 2 f) ^ 2 ≤ cyclicLpNorm 2 (pottsProductOp ρ f) ^ 2 := by
    calc (ρ ^ k * cyclicLpNorm 2 f) ^ 2
        = ρ ^ (2 * k) * cyclicLpNorm 2 f ^ 2 := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ cyclicLpNorm 2 (pottsProductOp ρ f) ^ 2 := hl2_sq
  have hmul_le : ρ ^ k * cyclicLpNorm 2 f ≤ cyclicLpNorm p f :=
    (le_of_pow_le_pow_left₀ (by norm_num) hpotts_nn hpow_le).trans hhc
  have hρk_pos : 0 < ρ ^ k := pow_pos hρ_pos k
  have hinv_eq : (ρ ^ k)⁻¹ = (p - 1) ^ (-pottsExp q * (k : ℝ)) := by
    dsimp [ρ]
    rw [← Real.rpow_natCast ((p - 1) ^ pottsExp q) k, ← Real.rpow_mul hp_sub.le,
      ← Real.rpow_neg hp_sub.le]
    congr 1; ring
  calc cyclicLpNorm 2 f
      = (ρ ^ k)⁻¹ * (ρ ^ k * cyclicLpNorm 2 f) := (inv_mul_cancel_left₀ hρk_pos.ne' _).symm
    _ ≤ (ρ ^ k)⁻¹ * cyclicLpNorm p f :=
        mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hρk_pos.le)
    _ = (p - 1) ^ (-pottsExp q * (k : ℝ)) * cyclicLpNorm p f := by rw [hinv_eq]

/-- **Potts factor for the recurrence** (`\label{cor:Potts-factor-body}`,
`\label{eq:Potts-factor-body}`): for `q ≥ 2`, `2 ≤ m < d`, and `g ∈ V_{≤ d - m}(C_q^N)`,
`‖g‖_2 ≤ ((m + 1) / (m - 1))^{γ_q (d - m)} ‖g‖_{p_m}`. -/
theorem potts_recurrence_factor {N q m d : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hm2 : 2 ≤ m) (hmd : m < d)
    {g : (Fin N → CyclicGroup q) → ℂ} (hg : HasInteractionOrderLE (d - m) g) :
    cyclicLpNorm 2 g ≤
      (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ))) *
        cyclicLpNorm (bhExponent m) g := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
  have hp1 : 1 < bhExponent m := by
    rw [bhExponent_def, one_lt_div (by linarith)]
    linarith
  have hp2 : bhExponent m ≤ 2 := (bhExponent_lt_two m).le
  have hlow := low_interaction_lp_l2 hq hp1 hp2 hg
  have hsub : bhExponent m - 1 = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
    rw [bhExponent_def]
    have hden : (m : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hsub_pos : 0 < ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
    exact div_pos (by linarith) (by linarith)
  have hcast : ((d - m : ℕ) : ℝ) = (d : ℝ) - (m : ℝ) := Nat.cast_sub hmd.le
  have hbase_eq : (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ (-pottsExp q * ((d : ℝ) - (m : ℝ))) =
      (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (pottsExp q * ((d : ℝ) - (m : ℝ))) := by
    rw [show -pottsExp q * ((d : ℝ) - (m : ℝ)) = -(pottsExp q * ((d : ℝ) - (m : ℝ))) by ring,
      Real.rpow_neg hsub_pos.le, ← Real.inv_rpow hsub_pos.le, inv_div]
  rwa [hsub, hcast, hbase_eq] at hlow

/-! ### Bernstein coefficients and Q-ary mixed polarization -/

/-- **Bernstein coefficient estimate** (`\label{lem:Bernstein-coefficient-estimate}`,
`\label{eq:Bernstein-expansion}`, `\label{eq:Bernstein-coefficient-bound}`):
for `0 ≤ m ≤ d` and any complex Bernstein-basis polynomial with `|h(t)| ≤ M` on `[0, 1]`,
`choose d m * ‖b_m‖ ≤ (∑_{j=0}^{\min(m, d-m)} 4^j choose d (2j) choose (d-2j) (m-j)) M`. -/
theorem bernstein_coeff_estimate {d m : ℕ} (hm : m ≤ d) (b : Fin (d + 1) → ℂ)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ r : Fin (d + 1),
        b r * (Nat.choose d r : ℂ) * (t : ℂ) ^ (r : ℕ) * ((1 - t : ℝ) : ℂ) ^ (d - r)‖ ≤ M) :
    (Nat.choose d m : ℝ) * ‖b ⟨m, Nat.lt_succ_of_le hm⟩‖ ≤
      (∑ j ∈ Finset.range (min m (d - m) + 1),
        (4 ^ j * Nat.choose d (2 * j) * Nat.choose (d - 2 * j) (m - j) : ℝ)) * M := by
  apply Polynomial.bernstein_coeff_le_sum_chebyshev_sup hm b
  intro t ht
  rw [Polynomial.bernsteinPolyEval_apply]
  exact hM t ht

/-- The mixed polarization constant `A_{d,m}` (`\label{eq:Adm-sum-q}`). -/
def polarizationConst (d m : ℕ) : ℝ :=
  (1 / (Nat.choose d m : ℝ)) *
    ∑ r ∈ Finset.range (min m (d - m) + 1),
      ((4 ^ r * Nat.choose d (2 * r) * Nat.choose (d - 2 * r) (m - r) : ℕ) : ℝ)

lemma polarizationConst_def (d m : ℕ) :
    polarizationConst d m =
      (1 / (Nat.choose d m : ℝ)) *
        ∑ r ∈ Finset.range (min m (d - m) + 1),
          ((4 ^ r * Nat.choose d (2 * r) * Nat.choose (d - 2 * r) (m - r) : ℕ) : ℝ) := by rfl

/-- **Exact polarization identity** (`\label{lem:qary-combinatorial-identity}`,
`\label{eq:qary-combinatorial-identity}`, `\label{eq:Adm-exact-q}`): for `0 ≤ m ≤ d`,
`∑_{r=0}^{\min(m,d-m)} 4^r choose d (2r) choose (d-2r) (m-r) = choose (2d) (2m)` and
`A_{d,m} = choose (2d) (2m) / choose d m`. -/
theorem qary_combinatorial_identity {d m : ℕ} (hm : m ≤ d) :
    ∑ r ∈ Finset.range (min m (d - m) + 1),
        4 ^ r * Nat.choose d (2 * r) * Nat.choose (d - 2 * r) (m - r) =
      Nat.choose (2 * d) (2 * m) ∧
    polarizationConst d m = (Nat.choose (2 * d) (2 * m) : ℝ) / (Nat.choose d m : ℝ) := by
  have hsum := Polynomial.choose_two_mul_eq_sum_four_pow d m hm
  refine ⟨hsum.symm, ?_⟩
  rw [polarizationConst_def, ← Nat.cast_sum, ← hsum, one_div_mul_eq_div]

private lemma prod_bernoulli_mix_sum {N : ℕ} (u v : Fin N → ℂ) (t : ℝ) :
    ∑ ε : Fin N → Bool,
        (∏ j : Fin N, (if ε j then (t : ℂ) else (1 - t : ℂ))) *
          (∏ j : Fin N, if ε j then u j else v j) =
      ∏ j : Fin N, ((t : ℂ) * u j + ((1 - t : ℝ) : ℂ) * v j) := by
  let term : Fin N → Bool → ℂ := fun j b ↦
    (if b then (t : ℂ) else (1 - t : ℂ)) * (if b then u j else v j)
  have hprod_eq : ∀ ε : Fin N → Bool,
      (∏ j : Fin N, (if ε j then (t : ℂ) else (1 - t : ℂ))) *
        (∏ j : Fin N, if ε j then u j else v j) = ∏ j : Fin N, term j (ε j) := by
    intro ε
    rw [← Finset.prod_mul_distrib]
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum term]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [term]

private lemma bernstein_symm_binomial_expansion {d : ℕ} {N q : ℕ} [NeZero q]
    (f : (Fin N → CyclicGroup q) → ℂ) (u v : DecoratedSymbol N q → ℂ) (t : ℝ) :
    symmMultilinearForm d f (fun _ ↦ fun s ↦ (t : ℂ) * u s + ((1 - t : ℝ) : ℂ) * v s) =
      ∑ r : Fin (d + 1),
        symmMultilinearForm d f (fun k : Fin d ↦ if k.val < r.val then u else v) *
          (Nat.choose d r : ℂ) * (t : ℂ) ^ (r : ℕ) * ((1 - t : ℝ) : ℂ) ^ (d - r) := by
  let w : Fin d → Bool → DecoratedSymbol N q → ℂ := fun _ b s ↦
    if b then (t : ℂ) * u s else ((1 - t : ℝ) : ℂ) * v s
  have hlin_sum : (fun _ : Fin d ↦ fun s : DecoratedSymbol N q ↦
      (t : ℂ) * u s + ((1 - t : ℝ) : ℂ) * v s) =
      fun k ↦ ∑ b : Bool, w k b := by
    ext k s
    simp [w]
  rw [hlin_sum, MultilinearMap.map_sum_finset]
  have hterm : ∀ δ : Fin d → Bool,
      symmMultilinearForm d f (fun k ↦ w k (δ k)) =
        (t : ℂ) ^ ((Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) *
          ((1 - t : ℝ) : ℂ) ^ (d - (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) *
          symmMultilinearForm d f (fun k ↦ if δ k then u else v) := by
    intro δ
    let c : Fin d → ℂ := fun k ↦ if δ k then (t : ℂ) else ((1 - t : ℝ) : ℂ)
    let g : Fin d → DecoratedSymbol N q → ℂ := fun k ↦ if δ k then u else v
    have hw : (fun k ↦ w k (δ k)) = fun k ↦ c k • g k := by
      ext k s
      by_cases hδ : δ k = true <;> simp [w, c, g, hδ]
    rw [hw]
    simp only [MultilinearMap.map_smul_univ, RingHom.id_apply, smul_eq_mul]
    have hprod_split : (∏ k : Fin d, c k) =
        (t : ℂ) ^ ((Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) *
          ((1 - t : ℝ) : ℂ) ^ (d - (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin d ↦ δ k = true)]
      have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ δ k = true), c k) =
          (t : ℂ) ^ ((Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) := by
        calc ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ δ k = true), c k
            = ∏ _k ∈ Finset.univ.filter (fun k : Fin d ↦ δ k = true), (t : ℂ) := by
              refine Finset.prod_congr rfl fun k hk ↦ ?_
              simp [c, (Finset.mem_filter.mp hk).2]
          _ = (t : ℂ) ^ ((Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) :=
              Finset.prod_const _
      have hcard_not : (Finset.univ.filter (fun k : Fin d ↦ ¬ δ k = true)).card =
          d - (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card := by
        have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun k : Fin d ↦ δ k = true)
        rw [Finset.card_univ, Fintype.card_fin] at hadd
        omega
      have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ ¬ δ k = true), c k) =
          ((1 - t : ℝ) : ℂ) ^ (d - (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) := by
        calc ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ ¬ δ k = true), c k
            = ∏ _k ∈ Finset.univ.filter (fun k : Fin d ↦ ¬ δ k = true), ((1 - t : ℝ) : ℂ) := by
              refine Finset.prod_congr rfl fun k hk ↦ ?_
              have hfk : δ k = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2
              simp [c, hfk]
          _ = ((1 - t : ℝ) : ℂ) ^ (Finset.univ.filter (fun k : Fin d ↦ ¬ δ k = true)).card :=
              Finset.prod_const _
          _ = ((1 - t : ℝ) : ℂ) ^
              (d - (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) := by rw [hcard_not]
      rw [h1, h2]
    rw [hprod_split]
  have hsymm_card : ∀ (δ : Fin d → Bool),
      symmMultilinearForm d f (fun k ↦ if δ k then u else v) =
        symmMultilinearForm d f
          (fun k : Fin d ↦ if k.val < (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card
            then u else v) := by
    intro δ
    let S := Finset.univ.filter (fun k : Fin d ↦ δ k = true)
    let R : Finset (Fin d) := Finset.univ.filter (fun k : Fin d ↦ k.val < S.card)
    have hR_card : R.card = S.card := by
      have hS_le : S.card ≤ d := (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
      trans (Finset.range S.card).card
      · refine Finset.card_nbij (fun k ↦ k.val) ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        · intro a _ b _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_coe, Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩),
            rfl⟩
      · exact Finset.card_range _
    have hc_compl : (Finset.univ \ S).card = (Finset.univ \ R).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_sdiff_of_subset (Finset.subset_univ R), hR_card]
    let eS : S ≃ R := Fintype.equivOfCardEq (by simp [hR_card])
    let eSc : ({k : Fin d // k ∈ Finset.univ \ S}) ≃ ({k : Fin d // k ∈ Finset.univ \ R}) :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hc_compl)
    let τ : Equiv.Perm (Fin d) :=
      { toFun := fun k ↦ if hk : k ∈ S then (eS ⟨k, hk⟩).1 else
          (eSc ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩).1
        invFun := fun k ↦ if hk : k ∈ R then (eS.symm ⟨k, hk⟩).1 else
          (eSc.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩).1
        left_inv := fun k ↦ by
          dsimp only
          by_cases hk : k ∈ S
          · rw [dite_eq_left hk, dite_eq_left (eS ⟨k, hk⟩).2]
            exact congrArg Subtype.val (eS.symm_apply_apply ⟨k, hk⟩)
          · have hnotR : (eSc ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩).1 ∉ R :=
              (Finset.mem_sdiff.mp (eSc ⟨k, _⟩).2).2
            rw [dite_eq_right hk, dite_eq_right hnotR]
            exact congrArg Subtype.val
              (eSc.symm_apply_apply ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩)
        right_inv := fun k ↦ by
          dsimp only
          by_cases hk : k ∈ R
          · rw [dite_eq_left hk, dite_eq_left (eS.symm ⟨k, hk⟩).2]
            exact congrArg Subtype.val (eS.apply_symm_apply ⟨k, hk⟩)
          · have hnotS : (eSc.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩).1 ∉ S :=
              (Finset.mem_sdiff.mp (eSc.symm ⟨k, _⟩).2).2
            rw [dite_eq_right hk, dite_eq_right hnotS]
            exact congrArg Subtype.val
              (eSc.apply_symm_apply ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩) }
    rw [← symmMultilinearForm_symm d f _ τ.symm]
    congr 1
    ext k s
    by_cases hk : k ∈ R
    · have hk_lt : k.val < (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card :=
        (Finset.mem_filter.mp hk).2
      have hτ_mem : τ.symm k ∈ S := by
        dsimp [τ]
        rw [dite_eq_left hk]
        exact (eS.symm ⟨k, hk⟩).2
      have hδk : δ (τ.symm k) = true := (Finset.mem_filter.mp hτ_mem).2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hδk h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h)]
    · have hk_not : ¬ k.val < (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card :=
        fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hτ_not : τ.symm k ∉ S := by
        dsimp [τ]
        rw [dite_eq_right hk]
        exact (Finset.mem_sdiff.mp (eSc.symm ⟨k, _⟩).2).2
      have hδk : ¬ (δ (τ.symm k) = true) :=
        fun h ↦ hτ_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hδk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk_not)]
  have hrewrite : ∀ δ : Fin d → Bool,
      symmMultilinearForm d f (fun k ↦ w k (δ k)) =
        (t : ℂ) ^ ((Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) *
          ((1 - t : ℝ) : ℂ) ^ (d - (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) *
          symmMultilinearForm d f
            (fun k : Fin d ↦ if k.val < (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card
              then u else v) := by
    intro δ
    rw [hterm δ, hsymm_card δ]
  simp_rw [hrewrite]
  have huniv : (Finset.univ : Finset (Fin d → Bool)) =
      Fintype.piFinset (fun _ : Fin d ↦ (Finset.univ : Finset Bool)) := rfl
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun δ : Fin d → Bool ↦
      (⟨(Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d))⟩ : Fin (d + 1)))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let fib : Finset (Fin d → Bool) := Finset.filter (fun δ : Fin d → Bool ↦
    (⟨(Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d))⟩ :
        Fin (d + 1)) = r) (Fintype.piFinset fun _ ↦ Finset.univ)
  have hfib_card : fib.card = Nat.choose d r := by
    trans (Finset.powersetCard r.val (Finset.univ : Finset (Fin d))).card
    · refine Finset.card_bij
        (fun δ _ ↦ Finset.univ.filter (fun k : Fin d ↦ δ k = true)) ?_ ?_ ?_
      · intro δ hδ
        have hr := congrArg Fin.val (Finset.mem_filter.mp hδ).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hr⟩
      · intro δ₁ _ δ₂ _ heq
        ext k
        have hk : k ∈ Finset.univ.filter (fun k : Fin d ↦ δ₁ k = true) ↔
            k ∈ Finset.univ.filter (fun k : Fin d ↦ δ₂ k = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        cases h1 : δ₁ k <;> cases h2 : δ₂ k <;> simp_all
      · intro S hS
        rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
        refine ⟨fun k ↦ decide (k ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · apply Fin.ext
          dsimp only
          rw [show Finset.univ.filter (fun k : Fin d ↦ decide (k ∈ S) = true) = S by
            ext k; simp, hScard]
        · ext k; simp
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  change (∑ δ ∈ fib,
      (t : ℂ) ^ ((Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) *
        ((1 - t : ℝ) : ℂ) ^ (d - (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) *
        symmMultilinearForm d f
          (fun k : Fin d ↦ if k.val < (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card
            then u else v)) = _
  calc ∑ δ ∈ fib,
        (t : ℂ) ^ ((Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) *
          ((1 - t : ℝ) : ℂ) ^ (d - (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card) *
          symmMultilinearForm d f
            (fun k : Fin d ↦ if k.val < (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card
              then u else v)
      = ∑ _δ ∈ fib,
          (t : ℂ) ^ (r : ℕ) * ((1 - t : ℝ) : ℂ) ^ (d - r) *
            symmMultilinearForm d f (fun k : Fin d ↦ if k.val < r.val then u else v) := by
          refine Finset.sum_congr rfl fun δ hδ ↦ ?_
          have hr_val : (Finset.univ.filter (fun k : Fin d ↦ δ k = true)).card = r.val :=
            congrArg Fin.val (Finset.mem_filter.mp hδ).2
          rw [hr_val]
    _ = (fib.card : ℂ) * ((t : ℂ) ^ (r : ℕ) * ((1 - t : ℝ) : ℂ) ^ (d - r) *
          symmMultilinearForm d f (fun k : Fin d ↦ if k.val < r.val then u else v)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = symmMultilinearForm d f (fun k : Fin d ↦ if k.val < r.val then u else v) *
          (Nat.choose d r : ℂ) * (t : ℂ) ^ (r : ℕ) * ((1 - t : ℝ) : ℂ) ^ (d - r) := by
          rw [hfib_card]; ring

/-- **Mixed polarization** (`\label{lem:qary-mixed-polarization}`,
`\label{eq:qary-mixed-polarization}`): for `f ∈ V_{≤ d}(C_q^N)`, `0 ≤ m ≤ d`, and `x, y ∈ C_q^N`,
`‖L_f(ζ(x)^m, ζ(y)^{d-m})‖ ≤ A_{d,m} ‖f‖_∞`. -/
theorem qary_mixed_polarization {N q d m : ℕ} [NeZero q] (hm : m ≤ d)
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE d f)
    (x y : Fin N → CyclicGroup q) :
    ‖symmMultilinearForm d f
        (fun k : Fin d ↦ if k.val < m then cyclicEmbed x else cyclicEmbed y)‖ ≤
      polarizationConst d m * cyclicSupNorm f := by
  let b : Fin (d + 1) → ℂ := fun r ↦
    symmMultilinearForm d f (fun k : Fin d ↦ if k.val < r.val then cyclicEmbed x else cyclicEmbed y)
  have hbern : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ r : Fin (d + 1),
        b r * (Nat.choose d r : ℂ) * (t : ℂ) ^ (r : ℕ) * ((1 - t : ℝ) : ℂ) ^ (d - r)‖ ≤
      cyclicSupNorm f := by
    intro t ht
    rw [← bernstein_symm_binomial_expansion f (cyclicEmbed x) (cyclicEmbed y) t,
      symmMultilinearForm_diag, homogPoly_def]
    have hpow_char : ∀ (α : Fin N → ZMod q) (_ : interactionOrder α ≤ d),
        ((t : ℂ) * cyclicEmbed x none + ((1 - t : ℝ) : ℂ) * cyclicEmbed y none) ^
            (d - interactionOrder α) *
          ∏ j ∈ (charSupp α).attach,
            ((t : ℂ) * cyclicEmbed x (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))) +
             ((1 - t : ℝ) : ℂ) *
               cyclicEmbed y (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2)))) =
        ∑ ε : Fin N → Bool,
          (∏ j : Fin N, (if ε j then (t : ℂ) else ((1 - t : ℝ) : ℂ))) *
            cyclicChar α (fun j ↦ if ε j then x j else y j) := by
      intro α _
      have hnone : (t : ℂ) * cyclicEmbed x none + ((1 - t : ℝ) : ℂ) * cyclicEmbed y none = 1 := by
        simp only [cyclicEmbed_none, mul_one, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hnone, one_pow, one_mul]
      have hprod_attach :
          (∏ j ∈ (charSupp α).attach,
            ((t : ℂ) * cyclicEmbed x (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))) +
             ((1 - t : ℝ) : ℂ) *
               cyclicEmbed y (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))))) =
          ∏ j ∈ (charSupp α).attach,
            ((t : ℂ) * toComplex (x j.1) ^ (α j.1).val +
             ((1 - t : ℝ) : ℂ) * toComplex (y j.1) ^ (α j.1).val) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [cyclicEmbed_some, val_nonZeroResidue_add_one]
      have hprod_all :
          (∏ j ∈ (charSupp α).attach,
            ((t : ℂ) * cyclicEmbed x (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))) +
             ((1 - t : ℝ) : ℂ) *
               cyclicEmbed y (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))))) =
          ∏ j : Fin N,
            ((t : ℂ) * toComplex (x j) ^ (α j).val +
             ((1 - t : ℝ) : ℂ) * toComplex (y j) ^ (α j).val) := by
        let g : Fin N → ℂ := fun j ↦
          (t : ℂ) * toComplex (x j) ^ (α j).val +
            ((1 - t : ℝ) : ℂ) * toComplex (y j) ^ (α j).val
        rw [hprod_attach, Finset.prod_attach (charSupp α) g, charSupp_def]
        have hsplit := (Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun j : Fin N ↦ α j ≠ 0) g).symm
        have hones : ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ α j ≠ 0), g j = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
          dsimp only [g]
          rw [hj, ZMod.val_zero, pow_zero, mul_one, pow_zero, mul_one, Complex.ofReal_sub,
            Complex.ofReal_one]
          ring
        rw [← mul_one (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ α j ≠ 0), g j), ← hones,
          hsplit]
      rw [hprod_all, ← prod_bernoulli_mix_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hε : ε j = true
        · simp [hε]
        · simp [hε, Complex.ofReal_sub, Complex.ofReal_one]
      · rw [cyclicChar_def]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hε : ε j = true <;> simp [hε]
    have hsum_exp :
        (∑ α : Fin N → ZMod q,
          if interactionOrder α ≤ d then
            fourierCoeff f α *
              ((t : ℂ) * cyclicEmbed x none + ((1 - t : ℝ) : ℂ) * cyclicEmbed y none) ^
                  (d - interactionOrder α) *
                ∏ j ∈ (charSupp α).attach,
                  ((t : ℂ) *
                      cyclicEmbed x (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))) +
                   ((1 - t : ℝ) : ℂ) *
                      cyclicEmbed y (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))))
          else 0) =
        ∑ ε : Fin N → Bool,
          (∏ j : Fin N, (if ε j then (t : ℂ) else ((1 - t : ℝ) : ℂ))) *
            f (fun j ↦ if ε j then x j else y j) := by
      have hα_term : ∀ α : Fin N → ZMod q,
          (if interactionOrder α ≤ d then
            fourierCoeff f α *
              ((t : ℂ) * cyclicEmbed x none + ((1 - t : ℝ) : ℂ) * cyclicEmbed y none) ^
                  (d - interactionOrder α) *
                ∏ j ∈ (charSupp α).attach,
                  ((t : ℂ) *
                      cyclicEmbed x (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))) +
                   ((1 - t : ℝ) : ℂ) *
                      cyclicEmbed y (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))))
          else 0) =
          ∑ ε : Fin N → Bool,
            (∏ j : Fin N, (if ε j then (t : ℂ) else ((1 - t : ℝ) : ℂ))) *
              (fourierCoeff f α * cyclicChar α (fun j ↦ if ε j then x j else y j)) := by
        intro α
        by_cases hα : interactionOrder α ≤ d
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα h), mul_assoc, hpow_char α hα,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          ring
        · have hf0 : fourierCoeff f α = 0 :=
            (HasInteractionOrderLE_def d f).mp hf α (Nat.lt_of_not_le hα)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα), hf0]
          simp
      simp_rw [hα_term]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [← Finset.mul_sum, fourier_inversion f (fun j ↦ if ε j then x j else y j)]
    rw [hsum_exp]
    have hnorm_sum := norm_sum_le (Finset.univ : Finset (Fin N → Bool))
      (fun ε ↦ (∏ j : Fin N, (if ε j then (t : ℂ) else ((1 - t : ℝ) : ℂ))) *
        f (fun j ↦ if ε j then x j else y j))
    refine hnorm_sum.trans ?_
    have hpt : ∀ ε : Fin N → Bool,
        ‖(∏ j : Fin N, (if ε j then (t : ℂ) else ((1 - t : ℝ) : ℂ))) *
          f (fun j ↦ if ε j then x j else y j)‖ ≤
        (∏ j : Fin N, (if ε j then t else 1 - t)) * cyclicSupNorm f := by
      intro ε
      rw [norm_mul, norm_prod]
      have hprod_eq : (∏ j : Fin N, ‖if ε j then (t : ℂ) else ((1 - t : ℝ) : ℂ)‖) =
          ∏ j : Fin N, (if ε j then t else 1 - t) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hε : ε j = true
        · simp [hε, Complex.norm_real, Real.norm_of_nonneg ht.1]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hε),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hε), Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_left
        (norm_apply_le_cyclicSupNorm f (fun j ↦ if ε j then x j else y j))
        (Finset.prod_nonneg fun j _ ↦ by
          by_cases hε : ε j = true <;> simp [hε, ht.1, sub_nonneg.mpr ht.2])
    have hsum_w : (∑ ε : Fin N → Bool, ∏ j : Fin N, (if ε j then t else 1 - t)) = 1 := by
      rw [← Fintype.prod_sum (fun (j : Fin N) (b : Bool) ↦ if b then t else 1 - t)]
      have hcoord : ∀ j : Fin N, (∑ b : Bool, if b then t else 1 - t) = 1 := fun j ↦ by
        simp
      exact Finset.prod_eq_one fun j _ ↦ hcoord j
    calc ∑ ε : Fin N → Bool,
          ‖(∏ j : Fin N, (if ε j then (t : ℂ) else ((1 - t : ℝ) : ℂ))) *
            f (fun j ↦ if ε j then x j else y j)‖
        ≤ ∑ ε : Fin N → Bool,
            (∏ j : Fin N, (if ε j then t else 1 - t)) * cyclicSupNorm f :=
          Finset.sum_le_sum fun ε _ ↦ hpt ε
      _ = (∑ ε : Fin N → Bool, ∏ j : Fin N, (if ε j then t else 1 - t)) * cyclicSupNorm f := by
          rw [Finset.sum_mul]
      _ = cyclicSupNorm f := by rw [hsum_w, one_mul]
  have hest := bernstein_coeff_estimate hm b hbern
  have hch_pos : (0 : ℝ) < (Nat.choose d m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hest' : ‖b ⟨m, Nat.lt_succ_of_le hm⟩‖ ≤
      ((∑ j ∈ Finset.range (min m (d - m) + 1),
        (4 ^ j * Nat.choose d (2 * j) * Nat.choose (d - 2 * j) (m - j) : ℝ)) *
        cyclicSupNorm f) / (Nat.choose d m : ℝ) :=
    (le_div_iff₀' hch_pos).mpr hest
  refine hest'.trans_eq ?_
  rw [polarizationConst_def]
  push_cast
  ring

end

end

end Papers.arxiv_2608_05366
