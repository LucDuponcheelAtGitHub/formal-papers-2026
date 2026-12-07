module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajesh P. Singh, Dinesh Kumar, Jitendra
   Prakash, "Inverses of six classes of permutation polynomials of the form
   $x+γ\mathrm{Tr}_q^{q^2}(h(x))$ over finite fields of even characteristic", arXiv:2601.02919,
   https://arxiv.org/abs/2601.02919. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2601_02919.Defs
public import Papers.arxiv_2601_02919.LinearizedBasis
public import Papers.arxiv_2601_02919.QuadraticTrace

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# Compositional Inverses of the First Four Cubic-Trace Families for `arxiv-2601.02919`

This module formalizes the first four theorems of Section 3 of Singh, Kumar, and Prakash
(`arXiv:2601.02919v2`) under standard Lean axioms, establishing the explicit compositional
inverses of `permF1`, `permF2`, `permF3`, and `permF4` over any quadratic extension $L / K$ of
finite fields with $|K| = 2^m$ via conjugation by the linearized basis maps $T(x)$ and $U(x)$ and
$2 \times 2$ Frobenius matrix row elimination.

## Main declarations

* `Papers.arxiv_2601_02919.isCompositionalInverse_permF1_invG1`: inverse of `permF1` for
  $\gamma \in K$.
* `Papers.arxiv_2601_02919.isCompositionalInverse_permF2_invG2`: inverse of `permF2` for
  $\gamma \in K$.
* `Papers.arxiv_2601_02919.isCompositionalInverse_permF3_invG3Base`,
  `Papers.arxiv_2601_02919.isCompositionalInverse_permF3_invG3TraceOne`,
  `Papers.arxiv_2601_02919.isCompositionalInverse_permF3_invG3`: base-field, trace-one, and
  unified piecewise inverses of `permF3`.
* `Papers.arxiv_2601_02919.isCompositionalInverse_permF4_invG4Base`,
  `Papers.arxiv_2601_02919.isCompositionalInverse_permF4_invG4TraceOne`,
  `Papers.arxiv_2601_02919.isCompositionalInverse_permF4_invG4`: base-field, trace-one, and
  unified piecewise inverses of `permF4`.

## Source correspondence

* `inverse.tex` (`arXiv:2601.02919v2`), Section 3
  (`inverse.tex:234-763`):
  * First family and `\label{a}`–`\label{e}` (`inverse.tex:234-329`): `eval_permF1_tMap`,
    `eq_of_eval_permF1_tMap_eq_tMap`, `eval_tracePoly_mul_permF1_conjInv`,
    `isCompositionalInverse_permF1_invG1`.
  * Second family and `\label{2a}`–`\label{2e}` (`inverse.tex:330-423`): `eval_permF2_tMap`,
    `eq_of_eval_permF2_tMap_eq_tMap`, `isCompositionalInverse_permF2_invG2`.
  * Third family and `\label{3a}`–`\label{3g}` (`inverse.tex:427-596`): `eval_permF3_tMap`,
    `isCompositionalInverse_permF3_invG3Base`, `eval_permF3_tMap_of_trace_one`,
    `eq_of_eval_permF3_tMap_eq_tMap_of_trace_one`, `isCompositionalInverse_permF3_invG3TraceOne`,
    `isCompositionalInverse_permF3_invG3TraceOne_of_one_lt`,
    `isCompositionalInverse_permF3_cubicInvExp`, `isCompositionalInverse_permF3_invG3`,
    `isCompositionalInverse_permF3_piecewise`.
  * Fourth family and `\label{4a}`–`\label{4j}` (`inverse.tex:599-763`): `eval_permF4_tMap`,
    `isCompositionalInverse_permF4_invG4Base`, `eval_permF4_tMap_of_trace_one`,
    `add_sq_add_cube_eq_add_one_cube_add_one`, `eq_of_eval_permF4_tMap_eq_tMap_of_trace_one`,
    `isCompositionalInverse_permF4_invG4TraceOne`,
    `isCompositionalInverse_permF4_invG4TraceOne_of_one_lt`,
    `isCompositionalInverse_permF4_cubicInvExp`, `isCompositionalInverse_permF4_invG4`,
    `isCompositionalInverse_permF4_piecewise`.

## Formalization Notes

* `inverse.tex:430`: the displayed formula writes $\mathrm{Tr}_q^{q^2}(1+\gamma)x$ with missing
  outer parentheses; the derivation at `inverse.tex:594` confirms the intended expression
  $\mathrm{Tr}_q^{q^2}((1+\gamma)x)$ formalized in `invG3TraceOne`.
* `inverse.tex:432` and `inverse.tex:604`: the theorem statements write $3t \equiv 1 \pmod{2^m-1}$
  without repeating $t > 0$ (stated in the proofs at `inverse.tex:537` and `inverse.tex:701`). For
  $m > 1$, $3t \equiv 1 \pmod{2^m-1}$ forces $t > 0$ automatically, whereas for $m = 1$
  ($2^m - 1 = 1$), $t = 0$ satisfies $3t \equiv 1 \pmod{1}$ trivially while failing to invert
  `permF3` or `permF4`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02919

open Polynomial

section CubicInverses

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-! ### 1. Coordinate-Conjugation and Frobenius Elimination Infrastructure -/

/-- When `(tracePoly L (2 ^ m)).eval α = 1`, the relative trace of `(tMap (2 ^ m) α β δ).eval x`
is `(tracePoly L (2 ^ m)).eval (δ * x)`. -/
theorem eval_tracePoly_tMap {m : ℕ} (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2)
    {α : L} (hα : (tracePoly L (2 ^ m)).eval α = 1) (β δ x : L) :
    (tracePoly L (2 ^ m)).eval ((tMap (2 ^ m) α β δ).eval x) =
      (tracePoly L (2 ^ m)).eval (δ * x) := by
  rw [eval_tMap, eval_tracePoly_add hK, eval_tracePoly_eval_tracePoly hK hfin, zero_add,
    mul_comm α _, eval_tracePoly_mul_tracePoly hK hfin, hα, mul_one]

private theorem pow_pow_two_pow_of_eq {m : ℕ} {v : L} (hv : v ^ (2 ^ m) = v) (k : ℕ) :
    (v ^ k) ^ (2 ^ m) = v ^ k := by
  rw [pow_right_comm, hv]

private noncomputable def baseConjInv {m : ℕ} (α β δ γ : L) (φ : L → L) (z : L) : L :=
  (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
    (δ ^ (2 ^ m) * ((tracePoly L (2 ^ m)).eval ((1 + α) * z) +
      γ * φ ((tracePoly L (2 ^ m)).eval z)) +
      β ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval z)

private theorem eq_of_base_tMap_eq_tMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {α β δ γ : L} (hα : (tracePoly L (2 ^ m)).eval α = 1)
    (hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0) (hγ : γ ∈ Set.range (algebraMap K L))
    {φ : L → L} (hφ : ∀ v : L, v ^ (2 ^ m) = v → (φ v) ^ (2 ^ m) = φ v) {f : L[X]} {x y : L}
    (hfT : f.eval ((tMap (2 ^ m) α β δ).eval x) =
      (tracePoly L (2 ^ m)).eval (β * x) + α * (tracePoly L (2 ^ m)).eval (δ * x) +
        γ * φ ((tracePoly L (2 ^ m)).eval (δ * x)))
    (heq : f.eval ((tMap (2 ^ m) α β δ).eval x) = (tMap (2 ^ m) α β δ).eval y) :
    x = (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
      (δ ^ (2 ^ m) * ((tracePoly L (2 ^ m)).eval (β * y) +
        γ * φ ((tracePoly L (2 ^ m)).eval (δ * y))) +
        β ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval (δ * y)) := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have hγq : γ ^ (2 ^ m) = γ := (pow_two_pow_eq_self_iff_mem_range hK γ).mpr hγ
  have hcoord :
      ((tracePoly L (2 ^ m)).eval (β * x) + γ * φ ((tracePoly L (2 ^ m)).eval (δ * x))) +
          α * (tracePoly L (2 ^ m)).eval (δ * x) =
        (tracePoly L (2 ^ m)).eval (β * y) + α * (tracePoly L (2 ^ m)).eval (δ * y) := by
    have h1 := hfT.symm.trans (heq.trans (eval_tMap _ _ _ _ _))
    linear_combination h1
  have ha₁ :
      ((tracePoly L (2 ^ m)).eval (β * x) +
          γ * φ ((tracePoly L (2 ^ m)).eval (δ * x))) ^ (2 ^ m) =
        (tracePoly L (2 ^ m)).eval (β * x) + γ * φ ((tracePoly L (2 ^ m)).eval (δ * x)) := by
    rw [add_pow_two_pow hK, mul_pow, eval_tracePoly_pow_two_pow_self hK hfin, hγq,
      hφ _ (eval_tracePoly_pow_two_pow_self hK hfin _)]
  obtain ⟨hβ, hδ⟩ := eq_of_add_mul_eq_add_mul hK hα ha₁
    (eval_tracePoly_pow_two_pow_self hK hfin (δ * x))
    (eval_tracePoly_pow_two_pow_self hK hfin (β * y))
    (eval_tracePoly_pow_two_pow_self hK hfin (δ * y)) hcoord
  rw [hδ] at hβ
  exact eq_of_eval_tracePoly_mul_system hK hdet (CharTwo.add_eq_iff_eq_add.mp hβ) hδ

private theorem eval_tracePoly_mul_baseConjInv {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {α β δ γ : L} (hα : (tracePoly L (2 ^ m)).eval α = 1)
    (hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0) (hγ : γ ∈ Set.range (algebraMap K L))
    {φ : L → L} (hφ : ∀ v : L, v ^ (2 ^ m) = v → (φ v) ^ (2 ^ m) = φ v) (z : L) :
    (tracePoly L (2 ^ m)).eval (β * baseConjInv (m := m) α β δ γ φ z) =
        (tracePoly L (2 ^ m)).eval ((1 + α) * z) + γ * φ ((tracePoly L (2 ^ m)).eval z) ∧
      (tracePoly L (2 ^ m)).eval (δ * baseConjInv (m := m) α β δ γ φ z) =
        (tracePoly L (2 ^ m)).eval z ∧
      (tMap (2 ^ m) α β δ).eval (baseConjInv (m := m) α β δ γ φ z) =
        z + γ * φ ((tracePoly L (2 ^ m)).eval z) := by
  have hγq : γ ^ (2 ^ m) = γ := (pow_two_pow_eq_self_iff_mem_range hK γ).mpr hγ
  have hr₁ :
      ((tracePoly L (2 ^ m)).eval ((1 + α) * z) +
          γ * φ ((tracePoly L (2 ^ m)).eval z)) ^ (2 ^ m) =
        (tracePoly L (2 ^ m)).eval ((1 + α) * z) + γ * φ ((tracePoly L (2 ^ m)).eval z) := by
    rw [add_pow_two_pow hK, mul_pow, eval_tracePoly_pow_two_pow_self hK hfin, hγq,
      hφ _ (eval_tracePoly_pow_two_pow_self hK hfin _)]
  obtain ⟨h1, h2⟩ := eval_tracePoly_mul_inv_comb hK hfin hdet hr₁
    (eval_tracePoly_pow_two_pow_self hK hfin z)
  refine ⟨h1, h2, ?_⟩
  dsimp [baseConjInv]
  rw [eval_tMap, h1, h2]
  linear_combination eval_tracePoly_one_add_mul_add_mul hK hα z

private theorem isCompositionalInverse_of_base_tMap {m : ℕ}
    (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2)
    {γ : L} (hγ : γ ∈ Set.range (algebraMap K L))
    {φ : L → L} (hφ : ∀ v : L, v ^ (2 ^ m) = v → (φ v) ^ (2 ^ m) = φ v) {f g : L[X]}
    (hfT : ∀ {α : L}, (tracePoly L (2 ^ m)).eval α = 1 → ∀ β δ x : L,
      f.eval ((tMap (2 ^ m) α β δ).eval x) =
        (tracePoly L (2 ^ m)).eval (β * x) + α * (tracePoly L (2 ^ m)).eval (δ * x) +
          γ * φ ((tracePoly L (2 ^ m)).eval (δ * x)))
    (hg : ∀ z : L, g.eval z = z + γ * φ ((tracePoly L (2 ^ m)).eval z)) :
    IsCompositionalInverse f g := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  obtain ⟨α, _, hα⟩ := exists_eval_tracePoly_eq_one hK hfin
  obtain ⟨β, δ, hβ, hδ, hβδ⟩ := exists_nonproportional_pair hK hfin
  have hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0 :=
    mul_pow_two_pow_add_mul_pow_two_pow_ne_zero hK hβ hδ hβδ
  obtain ⟨_, hTinv⟩ := isCompositionalInverse_tMap_tInvMap_of_eval_tracePoly hK hfin hα hβ hδ hβδ
  rw [isCompositionalInverse_iff]
  intro z
  refine ⟨?_, ?_⟩
  · obtain ⟨hβW, hδW, hTW⟩ := eval_tracePoly_mul_baseConjInv hK hfin hα hdet hγ hφ z
    rw [hg z, ← hTW, hfT hα β δ _, hβW, hδW]
    have h2 : γ * φ ((tracePoly L (2 ^ m)).eval z) + γ * φ ((tracePoly L (2 ^ m)).eval z) = 0 :=
      CharTwo.add_self_eq_zero _
    linear_combination eval_tracePoly_one_add_mul_add_mul hK hα z + h2
  · set x := (tInvMap (2 ^ m) α β δ).eval z
    set y := (tInvMap (2 ^ m) α β δ).eval (f.eval z)
    have hTx : (tMap (2 ^ m) α β δ).eval x = z := hTinv.eval_comp_right z
    have hTy : (tMap (2 ^ m) α β δ).eval y = f.eval z := hTinv.eval_comp_right (f.eval z)
    have heq : f.eval ((tMap (2 ^ m) α β δ).eval x) = (tMap (2 ^ m) α β δ).eval y := by
      rw [hTx, hTy]
    have hx := eq_of_base_tMap_eq_tMap hK hfin hα hdet hγ hφ (hfT hα β δ x) heq
    obtain ⟨hβy, hδy⟩ := eval_tracePoly_mul_tInvMap hK hfin α hβ hδ hβδ (f.eval z)
    have hxW : x = baseConjInv (m := m) α β δ γ φ (f.eval z) := by
      rw [hx, hβy, hδy]
      rfl
    obtain ⟨_, _, hTW⟩ := eval_tracePoly_mul_baseConjInv hK hfin hα hdet hγ hφ (f.eval z)
    rw [hg (f.eval z), ← hTW, ← hxW, hTx]

private theorem eq_of_trace_one_tMap_eq_tMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {β δ γ : L}
    (hγ : (tracePoly L (2 ^ m)).eval γ = 1)
    (hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0)
    {ψ θ : L → L} (hψ : ∀ u : L, u ^ (2 ^ m) = u → (ψ u) ^ (2 ^ m) = ψ u)
    (hiff : ∀ u v : L, u ^ (2 ^ m) = u → v ^ (2 ^ m) = v → (ψ u = v ↔ u = θ v))
    {f : L[X]} {x y : L}
    (hfU : f.eval ((tMap (2 ^ m) γ β δ).eval x) =
      (tracePoly L (2 ^ m)).eval (β * x) + γ * ψ ((tracePoly L (2 ^ m)).eval (δ * x)))
    (heq : f.eval ((tMap (2 ^ m) γ β δ).eval x) = (tMap (2 ^ m) γ β δ).eval y) :
    x = (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
      (δ ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval (β * y) +
        β ^ (2 ^ m) * θ ((tracePoly L (2 ^ m)).eval (δ * y))) := by
  have hcoord :
      (tracePoly L (2 ^ m)).eval (β * x) + γ * ψ ((tracePoly L (2 ^ m)).eval (δ * x)) =
        (tracePoly L (2 ^ m)).eval (β * y) + γ * (tracePoly L (2 ^ m)).eval (δ * y) := by
    rw [← hfU, heq, eval_tMap]
  obtain ⟨hβ, hδψ⟩ := eq_of_add_mul_eq_add_mul hK hγ
    (eval_tracePoly_pow_two_pow_self hK hfin (β * x))
    (hψ _ (eval_tracePoly_pow_two_pow_self hK hfin (δ * x)))
    (eval_tracePoly_pow_two_pow_self hK hfin (β * y))
    (eval_tracePoly_pow_two_pow_self hK hfin (δ * y)) hcoord
  have hδ : (tracePoly L (2 ^ m)).eval (δ * x) = θ ((tracePoly L (2 ^ m)).eval (δ * y)) :=
    (hiff _ _ (eval_tracePoly_pow_two_pow_self hK hfin (δ * x))
      (eval_tracePoly_pow_two_pow_self hK hfin (δ * y))).mp hδψ
  exact eq_of_eval_tracePoly_mul_system hK hdet hβ hδ

private theorem isCompositionalInverse_of_trace_one_tMap {m : ℕ}
    (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2)
    {γ : L} (hγ : Algebra.trace K L γ = 1)
    {ψ θ : L → L} (hψ : ∀ u : L, u ^ (2 ^ m) = u → (ψ u) ^ (2 ^ m) = ψ u)
    (hθ : ∀ v : L, v ^ (2 ^ m) = v → (θ v) ^ (2 ^ m) = θ v)
    (hiff : ∀ u v : L, u ^ (2 ^ m) = u → v ^ (2 ^ m) = v → (ψ u = v ↔ u = θ v)) {f g : L[X]}
    (hfU : ∀ β δ x : L,
      f.eval ((tMap (2 ^ m) γ β δ).eval x) =
        (tracePoly L (2 ^ m)).eval (β * x) + γ * ψ ((tracePoly L (2 ^ m)).eval (δ * x)))
    (hg : ∀ z : L, g.eval z =
      (tracePoly L (2 ^ m)).eval ((1 + γ) * z) + γ * θ ((tracePoly L (2 ^ m)).eval z)) :
    IsCompositionalInverse f g := by
  have hγ_eval : (tracePoly L (2 ^ m)).eval γ = 1 :=
    (trace_eq_one_iff_eval_tracePoly hK hfin γ).mp hγ
  obtain ⟨β, δ, hβ, hδ, hβδ⟩ := exists_nonproportional_pair hK hfin
  have hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0 :=
    mul_pow_two_pow_add_mul_pow_two_pow_ne_zero hK hβ hδ hβδ
  obtain ⟨_, hUinv⟩ := isCompositionalInverse_tMap_tInvMap hK hfin hγ hβ hδ hβδ
  rw [isCompositionalInverse_iff]
  intro z
  let w : L → L := fun s ↦
    (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
      (δ ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval ((1 + γ) * s) +
        β ^ (2 ^ m) * θ ((tracePoly L (2 ^ m)).eval s))
  have hw_proj : ∀ s : L,
      (tracePoly L (2 ^ m)).eval (β * w s) = (tracePoly L (2 ^ m)).eval ((1 + γ) * s) ∧
        (tracePoly L (2 ^ m)).eval (δ * w s) = θ ((tracePoly L (2 ^ m)).eval s) ∧
        (tMap (2 ^ m) γ β δ).eval (w s) = g.eval s := fun s ↦ by
    obtain ⟨h1, h2⟩ := eval_tracePoly_mul_inv_comb hK hfin hdet
      (eval_tracePoly_pow_two_pow_self hK hfin ((1 + γ) * s))
      (hθ _ (eval_tracePoly_pow_two_pow_self hK hfin s))
    refine ⟨h1, h2, ?_⟩
    rw [eval_tMap, h1, h2, hg s]
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2, hUw⟩ := hw_proj z
    have hψθ : ψ (θ ((tracePoly L (2 ^ m)).eval z)) = (tracePoly L (2 ^ m)).eval z := by
      have hv := eval_tracePoly_pow_two_pow_self hK hfin z
      exact (hiff _ _ (hθ _ hv) hv).mpr rfl
    rw [← hUw, hfU β δ (w z), h1, h2, hψθ, eval_tracePoly_one_add_mul_add_mul hK hγ_eval z]
  · set x := (tInvMap (2 ^ m) γ β δ).eval z
    set y := (tInvMap (2 ^ m) γ β δ).eval (f.eval z)
    have hUx : (tMap (2 ^ m) γ β δ).eval x = z := hUinv.eval_comp_right z
    have hUy : (tMap (2 ^ m) γ β δ).eval y = f.eval z := hUinv.eval_comp_right (f.eval z)
    have heq : f.eval ((tMap (2 ^ m) γ β δ).eval x) = (tMap (2 ^ m) γ β δ).eval y := by
      rw [hUx, hUy]
    have hx := eq_of_trace_one_tMap_eq_tMap hK hfin hγ_eval hdet hψ hiff (hfU β δ x) heq
    obtain ⟨hβy, hδy⟩ := eval_tracePoly_mul_tInvMap hK hfin γ hβ hδ hβδ (f.eval z)
    have hxw : x = w (f.eval z) := by
      rw [hx, hβy, hδy]
    obtain ⟨_, _, hUw⟩ := hw_proj (f.eval z)
    rw [← hUw, ← hxw, hUx]

/-! ### 2. First Family: `permF1` and `invG1` -/

/-- Evaluating `permF1 (2 ^ m) γ` on `(tMap (2 ^ m) α β δ).eval x` when
`(tracePoly L (2 ^ m)).eval α = 1` yields
`Tr(β * x) + α * Tr(δ * x) + γ * (Tr(δ * x)) ^ 3`. -/
theorem eval_permF1_tMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {α : L}
    (hα : (tracePoly L (2 ^ m)).eval α = 1) (γ β δ x : L) :
    (permF1 (2 ^ m) γ).eval ((tMap (2 ^ m) α β δ).eval x) =
      (tracePoly L (2 ^ m)).eval (β * x) + α * (tracePoly L (2 ^ m)).eval (δ * x) +
        γ * ((tracePoly L (2 ^ m)).eval (δ * x)) ^ 3 := by
  rw [eval_permF1, eval_tracePoly_cube_add_pow_add_two hK hfin,
    eval_tracePoly_tMap hK hfin hα, eval_tMap]

/-- Solving `(permF1 (2 ^ m) γ).eval ((tMap (2 ^ m) α β δ).eval x) = (tMap (2 ^ m) α β δ).eval y`
for `γ ∈ Set.range (algebraMap K L)` by `{1, α}` coordinate comparison and Frobenius matrix row
elimination. -/
theorem eq_of_eval_permF1_tMap_eq_tMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {α β δ γ : L}
    (hα : (tracePoly L (2 ^ m)).eval α = 1)
    (hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0)
    (hγ : γ ∈ Set.range (algebraMap K L)) {x y : L}
    (heq : (permF1 (2 ^ m) γ).eval ((tMap (2 ^ m) α β δ).eval x) =
      (tMap (2 ^ m) α β δ).eval y) :
    x = (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
      (δ ^ (2 ^ m) * ((tracePoly L (2 ^ m)).eval (β * y) +
        γ * ((tracePoly L (2 ^ m)).eval (δ * y)) ^ 3) +
        β ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval (δ * y)) :=
  eq_of_base_tMap_eq_tMap hK hfin hα hdet hγ
    (φ := fun v ↦ v ^ 3) (fun _ hv ↦ pow_pow_two_pow_of_eq hv 3)
    (eval_permF1_tMap hK hfin hα γ β δ x) heq

/-- Trace projections and `tMap` reconstruction of the conjugated inverse candidate for `permF1`
when `γ ∈ Set.range (algebraMap K L)`. -/
theorem eval_tracePoly_mul_permF1_conjInv {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {α β δ γ : L}
    (hα : (tracePoly L (2 ^ m)).eval α = 1)
    (hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0)
    (hγ : γ ∈ Set.range (algebraMap K L)) (z : L) :
    let w := (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
      (δ ^ (2 ^ m) * ((tracePoly L (2 ^ m)).eval ((1 + α) * z) +
        γ * ((tracePoly L (2 ^ m)).eval z) ^ 3) +
        β ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval z)
    (tracePoly L (2 ^ m)).eval (β * w) =
        (tracePoly L (2 ^ m)).eval ((1 + α) * z) + γ * ((tracePoly L (2 ^ m)).eval z) ^ 3 ∧
      (tracePoly L (2 ^ m)).eval (δ * w) = (tracePoly L (2 ^ m)).eval z ∧
      (tMap (2 ^ m) α β δ).eval w = (invG1 (2 ^ m) γ).eval z := by
  dsimp only
  obtain ⟨h1, h2, h3⟩ := eval_tracePoly_mul_baseConjInv hK hfin hα hdet hγ
    (φ := fun v ↦ v ^ 3) (fun _ hv ↦ pow_pow_two_pow_of_eq hv 3) z
  rw [← eval_invG1] at h3
  exact ⟨h1, h2, h3⟩

/-- For `|K| = 2 ^ m`, `[L : K] = 2`, and `γ ∈ K`, the compositional inverse of
`permF1 (2 ^ m) γ` over `L` is `invG1 (2 ^ m) γ`. -/
theorem isCompositionalInverse_permF1_invG1 {m : ℕ}
    (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2)
    {γ : L} (hγ : γ ∈ Set.range (algebraMap K L)) :
    IsCompositionalInverse (permF1 (2 ^ m) γ) (invG1 (2 ^ m) γ) :=
  isCompositionalInverse_of_base_tMap hK hfin hγ
    (φ := fun v ↦ v ^ 3) (fun _ hv ↦ pow_pow_two_pow_of_eq hv 3)
    (fun hα β δ x ↦ eval_permF1_tMap hK hfin hα γ β δ x)
    (eval_invG1 (2 ^ m) γ)

/-! ### 3. Second Family: `permF2` and `invG2` -/

/-- Evaluating `permF2 (2 ^ m) γ` on `(tMap (2 ^ m) α β δ).eval x` when
`(tracePoly L (2 ^ m)).eval α = 1` yields
`Tr(β * x) + α * Tr(δ * x) + γ * (Tr(δ * x) + (Tr(δ * x)) ^ 2 + (Tr(δ * x)) ^ 3)`. -/
theorem eval_permF2_tMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {α : L}
    (hα : (tracePoly L (2 ^ m)).eval α = 1) (γ β δ x : L) :
    (permF2 (2 ^ m) γ).eval ((tMap (2 ^ m) α β δ).eval x) =
      (tracePoly L (2 ^ m)).eval (β * x) + α * (tracePoly L (2 ^ m)).eval (δ * x) +
        γ * ((tracePoly L (2 ^ m)).eval (δ * x) +
          ((tracePoly L (2 ^ m)).eval (δ * x)) ^ 2 +
          ((tracePoly L (2 ^ m)).eval (δ * x)) ^ 3) := by
  let u := (tMap (2 ^ m) α β δ).eval x
  have hsplit : u + u ^ 2 + u ^ 3 + u ^ (2 ^ m + 2) = (u + u ^ 2) + (u ^ 3 + u ^ (2 ^ m + 2)) :=
    by ring
  rw [eval_permF2, hsplit, eval_tracePoly_add hK, eval_tracePoly_add hK, eval_tracePoly_sq hK,
    eval_tracePoly_cube_add_pow_add_two hK hfin, eval_tracePoly_tMap hK hfin hα, eval_tMap]

/-- Solving `(permF2 (2 ^ m) γ).eval ((tMap (2 ^ m) α β δ).eval x) = (tMap (2 ^ m) α β δ).eval y`
for `γ ∈ Set.range (algebraMap K L)` by `{1, α}` coordinate comparison and Frobenius matrix row
elimination. -/
theorem eq_of_eval_permF2_tMap_eq_tMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {α β δ γ : L}
    (hα : (tracePoly L (2 ^ m)).eval α = 1)
    (hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0)
    (hγ : γ ∈ Set.range (algebraMap K L)) {x y : L}
    (heq : (permF2 (2 ^ m) γ).eval ((tMap (2 ^ m) α β δ).eval x) =
      (tMap (2 ^ m) α β δ).eval y) :
    x = (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
      (δ ^ (2 ^ m) * ((tracePoly L (2 ^ m)).eval (β * y) +
        γ * ((tracePoly L (2 ^ m)).eval (δ * y) +
          ((tracePoly L (2 ^ m)).eval (δ * y)) ^ 2 +
          ((tracePoly L (2 ^ m)).eval (δ * y)) ^ 3)) +
        β ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval (δ * y)) :=
  eq_of_base_tMap_eq_tMap hK hfin hα hdet hγ
    (φ := fun v ↦ v + v ^ 2 + v ^ 3)
    (fun _ hv ↦ by
      rw [add_pow_two_pow hK, add_pow_two_pow hK, hv,
        pow_pow_two_pow_of_eq hv 2, pow_pow_two_pow_of_eq hv 3])
    (eval_permF2_tMap hK hfin hα γ β δ x) heq

/-- For `|K| = 2 ^ m`, `[L : K] = 2`, and `γ ∈ K`, the compositional inverse of
`permF2 (2 ^ m) γ` over `L` is `invG2 (2 ^ m) γ`. -/
theorem isCompositionalInverse_permF2_invG2 {m : ℕ}
    (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2)
    {γ : L} (hγ : γ ∈ Set.range (algebraMap K L)) :
    IsCompositionalInverse (permF2 (2 ^ m) γ) (invG2 (2 ^ m) γ) :=
  isCompositionalInverse_of_base_tMap hK hfin hγ
    (φ := fun v ↦ v + v ^ 2 + v ^ 3)
    (fun _ hv ↦ by
      rw [add_pow_two_pow hK, add_pow_two_pow hK, hv,
        pow_pow_two_pow_of_eq hv 2, pow_pow_two_pow_of_eq hv 3])
    (fun hα β δ x ↦ eval_permF2_tMap hK hfin hα γ β δ x)
    (fun z ↦ by rw [eval_invG2]; ring)

/-! ### 4. Third Family: `permF3`, `invG3Base`, and `invG3TraceOne` -/

/-- Evaluating `permF3 (2 ^ m) γ` on `(tMap (2 ^ m) α β δ).eval x` when
`(tracePoly L (2 ^ m)).eval α = 1` yields
`Tr(β * x) + α * Tr(δ * x) + γ * (Tr(δ * x) + (Tr(δ * x)) ^ 3)`. -/
theorem eval_permF3_tMap {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {α : L}
    (hα : (tracePoly L (2 ^ m)).eval α = 1) (γ β δ x : L) :
    (permF3 (2 ^ m) γ).eval ((tMap (2 ^ m) α β δ).eval x) =
      (tracePoly L (2 ^ m)).eval (β * x) + α * (tracePoly L (2 ^ m)).eval (δ * x) +
        γ * ((tracePoly L (2 ^ m)).eval (δ * x) +
          ((tracePoly L (2 ^ m)).eval (δ * x)) ^ 3) := by
  let u := (tMap (2 ^ m) α β δ).eval x
  have hsplit : u + u ^ 3 + u ^ (2 ^ m + 2) = u + (u ^ 3 + u ^ (2 ^ m + 2)) := by ring
  rw [eval_permF3, hsplit, eval_tracePoly_add hK, eval_tracePoly_cube_add_pow_add_two hK hfin,
    eval_tracePoly_tMap hK hfin hα, eval_tMap]

/-- For `|K| = 2 ^ m`, `[L : K] = 2`, and `γ ∈ K`, the compositional inverse of
`permF3 (2 ^ m) γ` over `L` is `invG3Base (2 ^ m) γ`. -/
theorem isCompositionalInverse_permF3_invG3Base {m : ℕ}
    (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2)
    {γ : L} (hγ : γ ∈ Set.range (algebraMap K L)) :
    IsCompositionalInverse (permF3 (2 ^ m) γ) (invG3Base (2 ^ m) γ) :=
  isCompositionalInverse_of_base_tMap hK hfin hγ
    (φ := fun v ↦ v + v ^ 3)
    (fun _ hv ↦ by rw [add_pow_two_pow hK, hv, pow_pow_two_pow_of_eq hv 3])
    (fun hα β δ x ↦ eval_permF3_tMap hK hfin hα γ β δ x)
    (fun z ↦ by rw [eval_invG3Base]; ring)

/-- When `Algebra.trace K L γ = 1`, evaluating `permF3 (2 ^ m) γ` on
`U(x) = (tMap (2 ^ m) γ β δ).eval x` cancels the linear `γ * Tr(δ * x)` term in characteristic
`2`, yielding `Tr(β * x) + γ * (Tr(δ * x)) ^ 3`. -/
theorem eval_permF3_tMap_of_trace_one {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {γ : L} (hγ : Algebra.trace K L γ = 1) (β δ x : L) :
    (permF3 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x) =
      (tracePoly L (2 ^ m)).eval (β * x) + γ * ((tracePoly L (2 ^ m)).eval (δ * x)) ^ 3 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have hγ_eval : (tracePoly L (2 ^ m)).eval γ = 1 :=
    (trace_eq_one_iff_eval_tracePoly hK hfin γ).mp hγ
  rw [eval_permF3_tMap hK hfin hγ_eval γ β δ x]
  have h2 :
      γ * (tracePoly L (2 ^ m)).eval (δ * x) + γ * (tracePoly L (2 ^ m)).eval (δ * x) = 0 :=
    CharTwo.add_self_eq_zero _
  linear_combination h2

/-- Solving `(permF3 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x) = (tMap (2 ^ m) γ β δ).eval y`
when `Algebra.trace K L γ = 1`, `0 < t`, and `3 * t ≡ 1 [MOD 2 ^ m - 1]` via `{1, γ}` coordinate
comparison, cubic inversion on `K`, and Frobenius matrix row elimination. -/
theorem eq_of_eval_permF3_tMap_eq_tMap_of_trace_one {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {β δ γ : L} (hγ : Algebra.trace K L γ = 1)
    (hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0) {x y : L}
    (heq : (permF3 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x) =
      (tMap (2 ^ m) γ β δ).eval y) :
    x = (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
      (δ ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval (β * y) +
        β ^ (2 ^ m) * ((tracePoly L (2 ^ m)).eval (δ * y)) ^ t) :=
  eq_of_trace_one_tMap_eq_tMap hK hfin
    ((trace_eq_one_iff_eval_tracePoly hK hfin γ).mp hγ) hdet
    (ψ := fun u ↦ u ^ 3) (θ := fun v ↦ v ^ t)
    (fun _ hu ↦ pow_pow_two_pow_of_eq hu 3)
    (fun _ _ hu hv ↦ pow_three_eq_iff_eq_pow_of_pow_two_pow_eq hK ht_pos ht hu hv)
    (eval_permF3_tMap_of_trace_one hK hfin hγ β δ x) heq

/-- For `|K| = 2 ^ m`, `[L : K] = 2`, `Algebra.trace K L γ = 1`, and any positive `t` satisfying
`3 * t ≡ 1 [MOD 2 ^ m - 1]`, the compositional inverse of `permF3 (2 ^ m) γ` over `L` is
`invG3TraceOne (2 ^ m) t γ`. -/
theorem isCompositionalInverse_permF3_invG3TraceOne {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {γ : L} (hγ : Algebra.trace K L γ = 1) :
    IsCompositionalInverse (permF3 (2 ^ m) γ) (invG3TraceOne (2 ^ m) t γ) :=
  isCompositionalInverse_of_trace_one_tMap hK hfin hγ (ψ := fun u ↦ u ^ 3) (θ := fun v ↦ v ^ t)
    (fun _ hu ↦ pow_pow_two_pow_of_eq hu 3) (fun _ hv ↦ pow_pow_two_pow_of_eq hv t)
    (fun _ _ hu hv ↦ pow_three_eq_iff_eq_pow_of_pow_two_pow_eq hK ht_pos ht hu hv)
    (eval_permF3_tMap_of_trace_one hK hfin hγ) (eval_invG3TraceOne (2 ^ m) t γ)

/-- When `1 < m`, `3 * t ≡ 1 [MOD 2 ^ m - 1]` automatically implies `0 < t`, so
`invG3TraceOne (2 ^ m) t γ` is the compositional inverse of `permF3 (2 ^ m) γ` whenever
`Algebra.trace K L γ = 1`. -/
theorem isCompositionalInverse_permF3_invG3TraceOne_of_one_lt {m t : ℕ}
    (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2) (hm1 : 1 < m)
    (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1]) {γ : L} (hγ : Algebra.trace K L γ = 1) :
    IsCompositionalInverse (permF3 (2 ^ m) γ) (invG3TraceOne (2 ^ m) t γ) :=
  isCompositionalInverse_permF3_invG3TraceOne hK hfin (pos_of_three_mul_modEq_one hm1 ht) ht hγ

/-- Specialization of `isCompositionalInverse_permF3_invG3TraceOne` to the canonical positive
exponent `cubicInvExp m = (2 * 2 ^ m - 1) / 3` for every odd `m` (including `m = 1`). -/
theorem isCompositionalInverse_permF3_cubicInvExp {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) {γ : L} (hγ : Algebra.trace K L γ = 1) :
    IsCompositionalInverse (permF3 (2 ^ m) γ) (invG3TraceOne (2 ^ m) (cubicInvExp m) γ) :=
  isCompositionalInverse_permF3_invG3TraceOne hK hfin
    (cubicInvExp_pos (pos_of_natCard_eq_two_pow hK)) (three_mul_cubicInvExp_modEq_one hm) hγ

/-- Unified piecewise compositional inverse `invG3 K (2 ^ m) t γ` of `permF3 (2 ^ m) γ` across
both parameter regimes (`γ ∈ Set.range (algebraMap K L)` for arbitrary `m`, or
`Algebra.trace K L γ = 1` with `0 < t` and `3 * t ≡ 1 [MOD 2 ^ m - 1]`). -/
theorem isCompositionalInverse_permF3_invG3 {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {γ : L}
    (hγ : γ ∈ Set.range (algebraMap K L) ∨
      (Algebra.trace K L γ = 1 ∧ 0 < t ∧ 3 * t ≡ 1 [MOD 2 ^ m - 1])) :
    IsCompositionalInverse (permF3 (2 ^ m) γ) (invG3 K (2 ^ m) t γ) := by
  by_cases hmem : γ ∈ Set.range (algebraMap K L)
  · rw [invG3_of_mem _ _ hmem]
    exact isCompositionalInverse_permF3_invG3Base hK hfin hmem
  · rw [invG3_of_notMem _ _ hmem]
    rcases hγ with h | ⟨htr1, ht_pos, ht⟩
    · exact False.elim (hmem h)
    · exact isCompositionalInverse_permF3_invG3TraceOne hK hfin ht_pos ht htr1

/-- Odd-degree unified piecewise compositional inverse `invG3 K (2 ^ m) t γ` of `permF3 (2 ^ m) γ`
whenever `Algebra.trace K L (γ + γ ^ 2) = 0`, `0 < t`, and `3 * t ≡ 1 [MOD 2 ^ m - 1]`. -/
theorem isCompositionalInverse_permF3_piecewise {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {γ : L} (hγ : Algebra.trace K L (γ + γ ^ 2) = 0) :
    IsCompositionalInverse (permF3 (2 ^ m) γ) (invG3 K (2 ^ m) t γ) :=
  isCompositionalInverse_permF3_invG3 hK hfin
    (((trace_add_sq_eq_zero_iff hK hfin γ).mp hγ).imp id fun htr1 ↦ ⟨htr1, ht_pos, ht⟩)

/-! ### 5. Fourth Family: `permF4`, `invG4Base`, and `invG4TraceOne` -/

/-- Evaluating `permF4 (2 ^ m) γ` on `(tMap (2 ^ m) α β δ).eval x` when
`(tracePoly L (2 ^ m)).eval α = 1` yields
`Tr(β * x) + α * Tr(δ * x) + γ * ((Tr(δ * x)) ^ 2 + (Tr(δ * x)) ^ 3)`. -/
theorem eval_permF4_tMap {m : ℕ} (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2)
    {α : L} (hα : (tracePoly L (2 ^ m)).eval α = 1) (γ β δ x : L) :
    (permF4 (2 ^ m) γ).eval ((tMap (2 ^ m) α β δ).eval x) =
      (tracePoly L (2 ^ m)).eval (β * x) + α * (tracePoly L (2 ^ m)).eval (δ * x) +
        γ * (((tracePoly L (2 ^ m)).eval (δ * x)) ^ 2 +
          ((tracePoly L (2 ^ m)).eval (δ * x)) ^ 3) := by
  let u := (tMap (2 ^ m) α β δ).eval x
  have hsplit : u ^ 2 + u ^ 3 + u ^ (2 ^ m + 2) = u ^ 2 + (u ^ 3 + u ^ (2 ^ m + 2)) := by ring
  rw [eval_permF4, hsplit, eval_tracePoly_add hK, eval_tracePoly_sq hK,
    eval_tracePoly_cube_add_pow_add_two hK hfin, eval_tracePoly_tMap hK hfin hα, eval_tMap]

/-- For `|K| = 2 ^ m`, `[L : K] = 2`, and `γ ∈ K`, the compositional inverse of
`permF4 (2 ^ m) γ` over `L` is `invG4Base (2 ^ m) γ`. -/
theorem isCompositionalInverse_permF4_invG4Base {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {γ : L} (hγ : γ ∈ Set.range (algebraMap K L)) :
    IsCompositionalInverse (permF4 (2 ^ m) γ) (invG4Base (2 ^ m) γ) :=
  isCompositionalInverse_of_base_tMap hK hfin hγ (φ := fun v ↦ v ^ 2 + v ^ 3)
    (fun _ hv ↦ by
      rw [add_pow_two_pow hK, pow_pow_two_pow_of_eq hv 2, pow_pow_two_pow_of_eq hv 3])
    (fun hα β δ x ↦ eval_permF4_tMap hK hfin hα γ β δ x) (fun z ↦ by rw [eval_invG4Base]; ring)

/-- When `Algebra.trace K L γ = 1`, evaluating `permF4 (2 ^ m) γ` on
`U(x) = (tMap (2 ^ m) γ β δ).eval x` yields
`Tr(β * x) + γ * (Tr(δ * x) + (Tr(δ * x)) ^ 2 + (Tr(δ * x)) ^ 3)`. -/
theorem eval_permF4_tMap_of_trace_one {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {γ : L} (hγ : Algebra.trace K L γ = 1) (β δ x : L) :
    (permF4 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x) =
      (tracePoly L (2 ^ m)).eval (β * x) +
        γ * ((tracePoly L (2 ^ m)).eval (δ * x) +
          ((tracePoly L (2 ^ m)).eval (δ * x)) ^ 2 +
          ((tracePoly L (2 ^ m)).eval (δ * x)) ^ 3) := by
  rw [eval_permF4_tMap hK hfin ((trace_eq_one_iff_eval_tracePoly hK hfin γ).mp hγ) γ β δ x]
  ring

/-- Characteristic-two shifted-cube identity `u + u ^ 2 + u ^ 3 = (u + 1) ^ 3 + 1`. -/
theorem add_sq_add_cube_eq_add_one_cube_add_one {m : ℕ} (hK : Nat.card K = 2 ^ m) (u : L) :
    u + u ^ 2 + u ^ 3 = (u + 1) ^ 3 + 1 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  linear_combination -(CharTwo.add_self_eq_zero u) - CharTwo.add_self_eq_zero (u ^ 2) -
    CharTwo.add_self_eq_zero (1 : L)

private theorem shifted_cube_eq_iff {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {u v : L} (hu : u ^ (2 ^ m) = u) (hv : v ^ (2 ^ m) = v) :
    u + u ^ 2 + u ^ 3 = v ↔ u = (v + 1) ^ t + 1 := by
  have _ : CharP L 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have hu1 : (u + 1) ^ (2 ^ m) = u + 1 := by rw [add_pow_two_pow hK, hu, one_pow]
  have hv1 : (v + 1) ^ (2 ^ m) = v + 1 := by rw [add_pow_two_pow hK, hv, one_pow]
  rw [add_sq_add_cube_eq_add_one_cube_add_one hK u, CharTwo.add_eq_iff_eq_add,
    pow_three_eq_iff_eq_pow_of_pow_two_pow_eq hK ht_pos ht hu1 hv1, CharTwo.add_eq_iff_eq_add]

/-- Solving `(permF4 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x) = (tMap (2 ^ m) γ β δ).eval y`
when `Algebra.trace K L γ = 1`, `0 < t`, and `3 * t ≡ 1 [MOD 2 ^ m - 1]` via `{1, γ}` coordinate
comparison, the shifted-cube identity `(u + 1) ^ 3 + 1`, and Frobenius matrix row elimination. -/
theorem eq_of_eval_permF4_tMap_eq_tMap_of_trace_one {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {β δ γ : L} (hγ : Algebra.trace K L γ = 1)
    (hdet : β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m) ≠ 0) {x y : L}
    (heq : (permF4 (2 ^ m) γ).eval ((tMap (2 ^ m) γ β δ).eval x) =
      (tMap (2 ^ m) γ β δ).eval y) :
    x = (β * δ ^ (2 ^ m) + δ * β ^ (2 ^ m))⁻¹ *
      (δ ^ (2 ^ m) * (tracePoly L (2 ^ m)).eval (β * y) +
        β ^ (2 ^ m) * (((tracePoly L (2 ^ m)).eval (δ * y) + 1) ^ t + 1)) :=
  eq_of_trace_one_tMap_eq_tMap hK hfin ((trace_eq_one_iff_eval_tracePoly hK hfin γ).mp hγ) hdet
    (ψ := fun u ↦ u + u ^ 2 + u ^ 3) (θ := fun v ↦ (v + 1) ^ t + 1)
    (fun _ hu ↦ by
      rw [add_pow_two_pow hK, add_pow_two_pow hK, hu,
        pow_pow_two_pow_of_eq hu 2, pow_pow_two_pow_of_eq hu 3])
    (fun _ _ hu hv ↦ shifted_cube_eq_iff hK ht_pos ht hu hv)
    (eval_permF4_tMap_of_trace_one hK hfin hγ β δ x) heq

/-- For `|K| = 2 ^ m`, `[L : K] = 2`, `Algebra.trace K L γ = 1`, and any positive `t` satisfying
`3 * t ≡ 1 [MOD 2 ^ m - 1]`, the compositional inverse of `permF4 (2 ^ m) γ` over `L` is
`invG4TraceOne (2 ^ m) t γ`. -/
theorem isCompositionalInverse_permF4_invG4TraceOne {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {γ : L} (hγ : Algebra.trace K L γ = 1) :
    IsCompositionalInverse (permF4 (2 ^ m) γ) (invG4TraceOne (2 ^ m) t γ) :=
  isCompositionalInverse_of_trace_one_tMap hK hfin hγ
    (ψ := fun u ↦ u + u ^ 2 + u ^ 3) (θ := fun v ↦ (v + 1) ^ t + 1)
    (fun _ hu ↦ by
      rw [add_pow_two_pow hK, add_pow_two_pow hK, hu,
        pow_pow_two_pow_of_eq hu 2, pow_pow_two_pow_of_eq hu 3])
    (fun v hv ↦ by
      have hv1 : (v + 1) ^ (2 ^ m) = v + 1 := by rw [add_pow_two_pow hK, hv, one_pow]
      rw [add_pow_two_pow hK, pow_pow_two_pow_of_eq hv1 t, one_pow])
    (fun _ _ hu hv ↦ shifted_cube_eq_iff hK ht_pos ht hu hv)
    (eval_permF4_tMap_of_trace_one hK hfin hγ) (eval_invG4TraceOne (2 ^ m) t γ)

/-- When `1 < m`, `3 * t ≡ 1 [MOD 2 ^ m - 1]` automatically implies `0 < t`, so
`invG4TraceOne (2 ^ m) t γ` is the compositional inverse of `permF4 (2 ^ m) γ` whenever
`Algebra.trace K L γ = 1`. -/
theorem isCompositionalInverse_permF4_invG4TraceOne_of_one_lt {m t : ℕ}
    (hK : Nat.card K = 2 ^ m) (hfin : Module.finrank K L = 2) (hm1 : 1 < m)
    (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1]) {γ : L} (hγ : Algebra.trace K L γ = 1) :
    IsCompositionalInverse (permF4 (2 ^ m) γ) (invG4TraceOne (2 ^ m) t γ) :=
  isCompositionalInverse_permF4_invG4TraceOne hK hfin (pos_of_three_mul_modEq_one hm1 ht) ht hγ

/-- Specialization of `isCompositionalInverse_permF4_invG4TraceOne` to the canonical positive
exponent `cubicInvExp m = (2 * 2 ^ m - 1) / 3` for every odd `m` (including `m = 1`). -/
theorem isCompositionalInverse_permF4_cubicInvExp {m : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (hm : Odd m) {γ : L} (hγ : Algebra.trace K L γ = 1) :
    IsCompositionalInverse (permF4 (2 ^ m) γ) (invG4TraceOne (2 ^ m) (cubicInvExp m) γ) :=
  isCompositionalInverse_permF4_invG4TraceOne hK hfin
    (cubicInvExp_pos (pos_of_natCard_eq_two_pow hK)) (three_mul_cubicInvExp_modEq_one hm) hγ

/-- Unified piecewise compositional inverse `invG4 K (2 ^ m) t γ` of `permF4 (2 ^ m) γ` across
both parameter regimes (`γ ∈ Set.range (algebraMap K L)` for arbitrary `m`, or
`Algebra.trace K L γ = 1` with `0 < t` and `3 * t ≡ 1 [MOD 2 ^ m - 1]`). -/
theorem isCompositionalInverse_permF4_invG4 {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) {γ : L}
    (hγ : γ ∈ Set.range (algebraMap K L) ∨
      (Algebra.trace K L γ = 1 ∧ 0 < t ∧ 3 * t ≡ 1 [MOD 2 ^ m - 1])) :
    IsCompositionalInverse (permF4 (2 ^ m) γ) (invG4 K (2 ^ m) t γ) := by
  by_cases hmem : γ ∈ Set.range (algebraMap K L)
  · rw [invG4_of_mem _ _ hmem]
    exact isCompositionalInverse_permF4_invG4Base hK hfin hmem
  · rw [invG4_of_notMem _ _ hmem]
    rcases hγ with h | ⟨htr1, ht_pos, ht⟩
    · exact False.elim (hmem h)
    · exact isCompositionalInverse_permF4_invG4TraceOne hK hfin ht_pos ht htr1

/-- Odd-degree unified piecewise compositional inverse `invG4 K (2 ^ m) t γ` of `permF4 (2 ^ m) γ`
whenever `Algebra.trace K L (γ + γ ^ 2) = 0`, `0 < t`, and `3 * t ≡ 1 [MOD 2 ^ m - 1]`. -/
theorem isCompositionalInverse_permF4_piecewise {m t : ℕ} (hK : Nat.card K = 2 ^ m)
    (hfin : Module.finrank K L = 2) (ht_pos : 0 < t) (ht : 3 * t ≡ 1 [MOD 2 ^ m - 1])
    {γ : L} (hγ : Algebra.trace K L (γ + γ ^ 2) = 0) :
    IsCompositionalInverse (permF4 (2 ^ m) γ) (invG4 K (2 ^ m) t γ) :=
  isCompositionalInverse_permF4_invG4 hK hfin
    (((trace_add_sq_eq_zero_iff hK hfin γ).mp hγ).imp id fun htr1 ↦ ⟨htr1, ht_pos, ht⟩)

end CubicInverses

end Papers.arxiv_2601_02919
