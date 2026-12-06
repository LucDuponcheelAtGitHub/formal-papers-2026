module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyong Feng, "Inverse problem in difference
   Galois theory", arXiv:2611.11397 (v1), https://arxiv.org/abs/2611.11397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.AlgebraicGroup.RationalChart
public import Mathlib.Algebra.DualNumber
public import Papers.arxiv_2611_11397.OneParamGeneration

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.Dimension
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Hermite Interpolation and Rational-Chart Curves (Section 5.1–5.2)

This module formalizes the Hermite interpolation basis and chart-pulled rational curve from
Section 5 (`\label{sec_original_10}`) of Ruyong Feng's *Inverse problem in difference Galois
theory*:
- Hermite interpolants $u_i(z) = b_i^M (z - b_i) L_i(z)^2 / z^M$ ($M = 2d + 1$, $b_i = i + 1$)
  with $u_i(b_j) = 0$, $u_i'(b_j) = \delta_{ij}$, and $u_i(z) = O(z^{-2})$ (`hermiteBasisFunc`,
  `hermiteBasisFunc_isOrderMinusTwo`, `hermiteBasisFunc_localEval_node`,
  `hermiteBasisFunc_localJet_node`);
- the first-order Taylor jet `localJetHom` on $\mathcal{O}_s \to_C C[\varepsilon]/(\varepsilon^2)$;
- the chart-pulled rational curve $B(z) = F(u_1(z), \dots, u_d(z))$ on a connected smooth closed
  subgroup $H \subseteq \mathrm{GL}_n(C)$ (`AlgebraicGroup.HasDenseRationalChartAtIdentity`),
  satisfying $B(\infty) = I + O(z^{-2})$, $B(b_j) = I$, and first-order jets $B'(b_j)$ forming a
  basis of $\mathrm{Lie}(H)$ (`linearIndependent_hermiteChartTangent`,
  `hopfIdeal_eq_bot_of_hermiteChart_vanish`, `hopfIdeal_eq_bot_of_regular_values_mem`).

The dilated realizations of connected and cyclic-component closed subgroups via `hermiteChartO2`
live in `Papers.arxiv_2611_11397.HermiteRealization`.
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory WithConv

/-! ### Section 5.1: Hermite Interpolation Basis Functions -/

section HermiteBasis

/-- Local Lagrange interpolant $L_i(z) = \prod_{j \ne i} (i - j)^{-1} (z - (j + 1))$. -/
@[expose]
noncomputable def hermiteLagrange (C : Type*) [Field C] {r : ℕ} (i : Fin r) : Polynomial C :=
  ∏ j ∈ Finset.univ.erase i,
    Polynomial.C (((i.1 + 1 : C) - (j.1 + 1 : C))⁻¹) * (Polynomial.X - Polynomial.C (j.1 + 1 : C))

private lemma hermiteLagrange_eval {C : Type*} [Field C] [CharZero C] {r : ℕ} (i j : Fin r) :
    (hermiteLagrange C i).eval (j.1 + 1 : C) = if i = j then 1 else 0 := by
  classical
  rw [hermiteLagrange, Polynomial.eval_prod]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hne : ((i.1 : C) - (k.1 : C)) ≠ 0 := by
      intro h0; apply Finset.ne_of_mem_erase hk; ext
      exact_mod_cast (sub_eq_zero.mp h0).symm
    simp [hne]
  · simp only [hij, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) (by simp)

private lemma hermiteLagrange_natDegree_le {C : Type*} [Field C] {r : ℕ} (i : Fin r) :
    (hermiteLagrange C i).natDegree ≤ r - 1 := by
  classical
  rw [hermiteLagrange]; refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle : ∀ j ∈ Finset.univ.erase i,
      (Polynomial.C (((i.1 + 1 : C) - (j.1 + 1 : C))⁻¹) *
        (Polynomial.X - Polynomial.C (j.1 + 1 : C))).natDegree ≤ 1 := fun j _ ↦
    Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C])
  simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using Finset.sum_le_sum hle

/-- The $i$-th Hermite interpolation basis function
$u_i(z) = \frac{(i + 1)^{2d+1} (z - (i + 1)) L_i(z)^2}{z^{2d+1}} \in C(z)$
for $i \in \mathrm{Fin}\,d$ and $M = 2d + 1$. -/
@[expose]
noncomputable def hermiteBasisFunc (C : Type*) [Field C] {d : ℕ} (i : Fin d) : RatFunc C :=
  RatFunc.C ((i.1 + 1 : C) ^ (2 * d + 1)) *
    algebraMap (Polynomial C) (RatFunc C)
      ((Polynomial.X - Polynomial.C (i.1 + 1 : C)) * hermiteLagrange C i ^ 2) /
    (RatFunc.X : RatFunc C) ^ (2 * d + 1)

theorem hermiteBasisFunc_def (C : Type*) [Field C] {d : ℕ} (i : Fin d) :
    hermiteBasisFunc C i =
      RatFunc.C ((i.1 + 1 : C) ^ (2 * d + 1)) *
        algebraMap (Polynomial C) (RatFunc C)
          ((Polynomial.X - Polynomial.C (i.1 + 1 : C)) * hermiteLagrange C i ^ 2) /
        (RatFunc.X : RatFunc C) ^ (2 * d + 1) := rfl

/-- The Hermite interpolation nodes $b_i = i + 1$ are nonzero in characteristic zero. -/
theorem hermiteNode_ne_zero (C : Type*) [Field C] [CharZero C] (i : ℕ) :
    ((i : C) + 1) ≠ 0 := by
  have hi : (0 : ℤ) < (i : ℤ) + 1 := by omega
  exact_mod_cast hi.ne'

/-- Each Hermite basis function satisfies $u_i(z) = O(z^{-2})$ at $\infty$ for $d > 0$. -/
theorem hermiteBasisFunc_isOrderMinusTwo {C : Type*} [Field C] {d : ℕ} (hd : 0 < d)
    (i : Fin d) : IsOrderMinusTwo (hermiteBasisFunc C i) := by
  rw [isOrderMinusTwo_iff_zero_or_intDegree_le]
  by_cases hu : hermiteBasisFunc C i = 0
  · exact Or.inl hu
  · refine Or.inr ?_
    let pNum : Polynomial C := Polynomial.C ((i.1 + 1 : C) ^ (2 * d + 1)) *
      ((Polynomial.X - Polynomial.C (i.1 + 1 : C)) * hermiteLagrange C i ^ 2)
    have hp_ne : pNum ≠ 0 := fun h0 ↦ hu <| by
      rw [hermiteBasisFunc]
      have hm0 : algebraMap (Polynomial C) (RatFunc C) pNum = 0 := by rw [h0, map_zero]
      rw [map_mul, RatFunc.algebraMap_C] at hm0; rw [hm0, zero_div]
    have hden_ne : (Polynomial.X : Polynomial C) ^ (2 * d + 1) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial C) ≠ 0)
    have heq : hermiteBasisFunc C i = algebraMap (Polynomial C) (RatFunc C) pNum *
        (algebraMap (Polynomial C) (RatFunc C)
          ((Polynomial.X : Polynomial C) ^ (2 * d + 1)))⁻¹ := by
      simp only [hermiteBasisFunc, pNum, div_eq_mul_inv, map_mul, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [heq, RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero hp_ne)
      (inv_ne_zero (RatFunc.algebraMap_ne_zero hden_ne)), RatFunc.intDegree_inv,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    have hL : (hermiteLagrange C i ^ 2).natDegree ≤ 2 * (d - 1) := by
      rw [pow_two]; exact Polynomial.natDegree_mul_le.trans (by
        have := hermiteLagrange_natDegree_le (C := C) i; omega)
    have hp_deg : pNum.natDegree ≤ 1 + 2 * (d - 1) := (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_sub_C]; omega))
    have hden_deg : ((Polynomial.X : Polynomial C) ^ (2 * d + 1)).natDegree = 2 * d + 1 := by simp
    rw [hden_deg]; omega

/-- Every Hermite basis function belongs to `o2Subalgebra C` with infinity value `0`. -/
theorem hermiteBasisFunc_mem_o2Subalgebra {C : Type*} [Field C] {d : ℕ} (hd : 0 < d)
    (i : Fin d) : hermiteBasisFunc C i ∈ o2Subalgebra C :=
  mem_o2Subalgebra.mpr ⟨0, by simpa using hermiteBasisFunc_isOrderMinusTwo hd i⟩

/-- Each Hermite basis function $u_i(z)$ has no pole at any nonzero $s \in C$. -/
theorem hermiteBasisFunc_hasNoPoleAt_of_ne_zero {C : Type*} [Field C] {d : ℕ} (i : Fin d)
    {s : C} (hs : s ≠ 0) : HasNoPoleAt s (hermiteBasisFunc C i) := by
  have heq : hermiteBasisFunc C i =
      algebraMap (Polynomial C) (RatFunc C)
        (Polynomial.C ((i.1 + 1 : C) ^ (2 * d + 1)) *
          ((Polynomial.X - Polynomial.C (i.1 + 1 : C)) * hermiteLagrange C i ^ 2)) /
        algebraMap (Polynomial C) (RatFunc C) ((Polynomial.X : Polynomial C) ^ (2 * d + 1)) := by
    simp only [hermiteBasisFunc, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [heq]; exact hasNoPoleAt_div _ _ (by simp [pow_ne_zero _ hs])

/-- Each Hermite basis function vanishes at every node $b_j = j + 1$. -/
theorem hermiteBasisFunc_localEval_node {C : Type*} [Field C] [CharZero C] {d : ℕ}
    (i j : Fin d) :
    let hne : HasNoPoleAt (j.1 + 1 : C) (hermiteBasisFunc C i) :=
      hermiteBasisFunc_hasNoPoleAt_of_ne_zero i (hermiteNode_ne_zero C j.1)
    localEvalHom (j.1 + 1 : C) ⟨hermiteBasisFunc C i, mem_localRingAt.mpr hne⟩ = 0 := by
  intro hne; let s : C := j.1 + 1; have hs : s ≠ 0 := hermiteNode_ne_zero C j.1
  let num : Polynomial C := Polynomial.C ((i.1 + 1 : C) ^ (2 * d + 1)) *
    ((Polynomial.X - Polynomial.C (i.1 + 1 : C)) * hermiteLagrange C i ^ 2)
  let den : Polynomial C := (Polynomial.X : Polynomial C) ^ (2 * d + 1)
  have hid : algebraMap (Polynomial C) (RatFunc C) num =
      hermiteBasisFunc C i * algebraMap (Polynomial C) (RatFunc C) den := by
    have heq : hermiteBasisFunc C i = algebraMap (Polynomial C) (RatFunc C) num /
        algebraMap (Polynomial C) (RatFunc C) den := by
      simp only [hermiteBasisFunc, num, den, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
    rw [heq, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (pow_ne_zero _
      (Polynomial.X_ne_zero : (Polynomial.X : Polynomial C) ≠ 0)))]
  let fnum : localRingAt C s :=
    ⟨algebraMap (Polynomial C) (RatFunc C) num, mem_localRingAt.mpr (hasNoPoleAt_algebraMap _ num)⟩
  let fden : localRingAt C s :=
    ⟨algebraMap (Polynomial C) (RatFunc C) den, mem_localRingAt.mpr (hasNoPoleAt_algebraMap _ den)⟩
  have hmap := congrArg (localEvalHom s)
    (show fnum = ⟨hermiteBasisFunc C i, mem_localRingAt.mpr hne⟩ * fden from Subtype.ext hid)
  rw [map_mul, show localEvalHom s fnum = num.eval s by
      simp [fnum, RatFunc.num_algebraMap, RatFunc.denom_algebraMap],
    show localEvalHom s fden = den.eval s by
      simp [fden, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]] at hmap
  rw [eq_div_of_mul_eq (by simp [den, pow_ne_zero _ hs]) hmap.symm]
  have hnum0 : num.eval s = 0 := by
    simp only [s, num, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_pow, hermiteLagrange_eval]
    by_cases hij : i = j <;> simp [hij]
  rw [hnum0, zero_div]

end HermiteBasis

/-! ### First-Order Taylor Jet at a Regular Point $\mathcal{O}_s \to_C C[\varepsilon]$ -/

section LocalJet

open TrivSqZeroExt

private noncomputable def polyJet {C : Type*} [CommRing C] (s : C) (p : Polynomial C) :
    DualNumber C :=
  Polynomial.aeval (algebraMap C (DualNumber C) s + DualNumber.eps) p

private lemma polyJet_fst {C : Type*} [CommRing C] (s : C) (p : Polynomial C) :
    fst (polyJet s p) = p.eval s := by
  have hcomp : (fstHom C C C).toRingHom.comp
      (Polynomial.aeval (algebraMap C (DualNumber C) s + DualNumber.eps)).toRingHom =
      Polynomial.evalRingHom s := by
    apply Polynomial.ringHom_ext
    · intro c; simp [Algebra.algebraMap_eq_smul_one]
    · simp [DualNumber.fst_eps, algebraMap_eq_inl]
  simpa [polyJet] using RingHom.congr_fun hcomp p

private lemma polyJet_snd {C : Type*} [CommRing C] (s : C) (p : Polynomial C) :
    snd (polyJet s p) = p.derivative.eval s := by
  induction p using Polynomial.induction_on with
  | C c => simp [polyJet, algebraMap_eq_inl]
  | add p q hp hq =>
    simp only [polyJet, map_add, snd_add, Polynomial.eval_add]
    rw [← polyJet, ← polyJet, hp, hq]
  | monomial n c _ =>
    have hX : polyJet s (Polynomial.X : Polynomial C) = inl s + DualNumber.eps := by
      simp [polyJet, algebraMap_eq_inl]
    have hpow : ∀ k : ℕ, fst (polyJet s (Polynomial.X ^ k)) = s ^ k ∧
        snd (polyJet s (Polynomial.X ^ k)) = (k : C) * s ^ (k - 1) := by
      intro k; induction k with
      | zero => simp [polyJet]
      | succ k ih =>
        rw [pow_succ, polyJet, map_mul, ← polyJet, ← polyJet, hX, fst_mul, snd_mul, ih.1, ih.2]
        simp only [fst_add, fst_inl, DualNumber.fst_eps, add_zero, snd_add, snd_inl,
          DualNumber.snd_eps, zero_add, op_smul_eq_smul, smul_eq_mul, mul_one,
          Nat.add_sub_cancel]
        refine ⟨(pow_succ s k).symm, ?_⟩
        cases k with | zero => simp | succ k => push_cast; rw [pow_succ]; ring
    have hC : polyJet s (Polynomial.C c) = inl c := by simp [polyJet, algebraMap_eq_inl]
    rw [polyJet, map_mul, snd_mul, ← polyJet, ← polyJet, hC, fst_inl, snd_inl, (hpow (n + 1)).2,
      smul_eq_mul, smul_zero, add_zero]
    simp [Polynomial.derivative_mul, Polynomial.derivative_C]

private lemma isUnit_polyJet {C : Type*} [Field C] (s : C) {q : Polynomial C}
    (hq : q.eval s ≠ 0) : IsUnit (polyJet s q) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, polyJet_fst]; exact isUnit_iff_ne_zero.mpr hq

/-- An element of `localRingAt C s` has denominator nonvanishing at `s`. -/
theorem denom_eval_ne_zero_of_mem {C : Type*} [Field C] {s : C} (f : localRingAt C s) :
    f.1.denom.eval s ≠ 0 := hasNoPoleAt_iff.mp (mem_localRingAt.mp f.2)

private lemma ratFunc_cross_mul' {C : Type*} [Field C] (f g : RatFunc C) :
    (f * g).num * (f.denom * g.denom) = (f * g).denom * (f.num * g.num) := by
  have hf0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hg0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hfg0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (f * g))
  apply RatFunc.algebraMap_injective C
  have h1 : algebraMap (Polynomial C) (RatFunc C) (f * g).num /
      algebraMap (Polynomial C) (RatFunc C) (f * g).denom =
      (algebraMap (Polynomial C) (RatFunc C) f.num /
        algebraMap (Polynomial C) (RatFunc C) f.denom) *
        (algebraMap (Polynomial C) (RatFunc C) g.num /
          algebraMap (Polynomial C) (RatFunc C) g.denom) := by
    rw [RatFunc.num_div_denom, RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [div_mul_div_comm, div_eq_div_iff hfg0 (mul_ne_zero hf0 hg0)] at h1
  simp only [map_mul]; linear_combination h1

private lemma ratFunc_cross_add' {C : Type*} [Field C] (f g : RatFunc C) :
    (f + g).num * (f.denom * g.denom) =
      (f + g).denom * (f.num * g.denom + g.num * f.denom) := by
  have hf0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hg0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hfg0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (f + g))
  apply RatFunc.algebraMap_injective C
  have h1 : algebraMap (Polynomial C) (RatFunc C) (f + g).num /
      algebraMap (Polynomial C) (RatFunc C) (f + g).denom =
      algebraMap (Polynomial C) (RatFunc C) f.num /
        algebraMap (Polynomial C) (RatFunc C) f.denom +
        algebraMap (Polynomial C) (RatFunc C) g.num /
          algebraMap (Polynomial C) (RatFunc C) g.denom := by
    rw [RatFunc.num_div_denom, RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [div_add_div _ _ hf0 hg0, div_eq_div_iff hfg0 (mul_ne_zero hf0 hg0)] at h1
  simp only [map_add, map_mul]; linear_combination h1

/-- First-order Taylor jet evaluation $f \mapsto f(s) + f'(s)\varepsilon$ as a $C$-algebra
homomorphism $\mathcal{O}_s \to_C C[\varepsilon]/(\varepsilon^2)$. -/
noncomputable def localJetHom (C : Type*) [Field C] (s : C) :
    localRingAt C s →ₐ[C] DualNumber C where
  toFun f := polyJet s f.1.num * (isUnit_polyJet s (denom_eval_ne_zero_of_mem f)).unit⁻¹.1
  map_one' := by
    have hu : (isUnit_polyJet s (denom_eval_ne_zero_of_mem (1 : localRingAt C s))).unit = 1 := by
      ext1; change polyJet s (1 : RatFunc C).denom = 1
      rw [RatFunc.denom_one]; simp only [polyJet, map_one]
    change polyJet s (1 : RatFunc C).num * _ = 1
    rw [RatFunc.num_one, hu, inv_one, Units.val_one, polyJet, map_one, mul_one]
  map_mul' f g := by
    let ufg := (isUnit_polyJet s (denom_eval_ne_zero_of_mem (f * g))).unit
    let uf := (isUnit_polyJet s (denom_eval_ne_zero_of_mem f)).unit
    let ug := (isUnit_polyJet s (denom_eval_ne_zero_of_mem g)).unit
    have hcr := congrArg (polyJet s) (ratFunc_cross_mul' f.1 g.1)
    simp only [polyJet, map_mul] at hcr
    change polyJet s (f.1 * g.1).num * (uf.1 * ug.1) =
      ufg.1 * (polyJet s f.1.num * polyJet s g.1.num) at hcr
    have h1 : (uf.1 * ug.1) * (uf⁻¹.1 * ug⁻¹.1) = 1 := by
      calc (uf.1 * ug.1) * (uf⁻¹.1 * ug⁻¹.1) = (uf.1 * uf⁻¹.1) * (ug.1 * ug⁻¹.1) := by ring
        _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one,
            ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    calc polyJet s (f.1 * g.1).num * ufg⁻¹.1
        = (polyJet s (f.1 * g.1).num * (uf.1 * ug.1)) * (uf⁻¹.1 * ug⁻¹.1) * ufg⁻¹.1 := by
          rw [mul_assoc (polyJet s (f.1 * g.1).num), h1, mul_one]
      _ = (ufg.1 * ufg⁻¹.1) * ((polyJet s f.1.num * uf⁻¹.1) * (polyJet s g.1.num * ug⁻¹.1)) := by
          rw [hcr]; ring
      _ = (polyJet s f.1.num * uf⁻¹.1) * (polyJet s g.1.num * ug⁻¹.1) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  map_zero' := by
    change polyJet s (0 : RatFunc C).num * _ = 0
    rw [RatFunc.num_zero, polyJet, map_zero, zero_mul]
  map_add' f g := by
    let ufg := (isUnit_polyJet s (denom_eval_ne_zero_of_mem (f + g))).unit
    let uf := (isUnit_polyJet s (denom_eval_ne_zero_of_mem f)).unit
    let ug := (isUnit_polyJet s (denom_eval_ne_zero_of_mem g)).unit
    have hcr := congrArg (polyJet s) (ratFunc_cross_add' f.1 g.1)
    simp only [polyJet, map_add, map_mul] at hcr
    change polyJet s (f.1 + g.1).num * (uf.1 * ug.1) =
      ufg.1 * (polyJet s f.1.num * ug.1 + polyJet s g.1.num * uf.1) at hcr
    have h1 : (uf.1 * ug.1) * (uf⁻¹.1 * ug⁻¹.1) = 1 := by
      calc (uf.1 * ug.1) * (uf⁻¹.1 * ug⁻¹.1) = (uf.1 * uf⁻¹.1) * (ug.1 * ug⁻¹.1) := by ring
        _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one,
            ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    calc polyJet s (f.1 + g.1).num * ufg⁻¹.1
        = (polyJet s (f.1 + g.1).num * (uf.1 * ug.1)) * (uf⁻¹.1 * ug⁻¹.1) * ufg⁻¹.1 := by
          rw [mul_assoc (polyJet s (f.1 + g.1).num), h1, mul_one]
      _ = (ufg.1 * ufg⁻¹.1) * ((polyJet s f.1.num * uf⁻¹.1) * (ug.1 * ug⁻¹.1) +
            (polyJet s g.1.num * ug⁻¹.1) * (uf.1 * uf⁻¹.1)) := by rw [hcr]; ring
      _ = (polyJet s f.1.num * uf⁻¹.1) + (polyJet s g.1.num * ug⁻¹.1) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one,
            ← Units.val_mul, mul_inv_cancel, Units.val_one,
            ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, mul_one, one_mul]
  commutes' c := by
    have hc : (algebraMap C (localRingAt C s) c).1 = RatFunc.C c := RatFunc.algebraMap_C c
    change polyJet s (algebraMap C (localRingAt C s) c).1.num * _ = algebraMap C (DualNumber C) c
    have hnum : (algebraMap C (localRingAt C s) c).1.num = Polynomial.C c := by
      rw [hc, RatFunc.num_C]
    have hu : (isUnit_polyJet s (denom_eval_ne_zero_of_mem
        (algebraMap C (localRingAt C s) c))).unit = 1 := by
      ext1; change polyJet s (algebraMap C (localRingAt C s) c).1.denom = 1
      rw [hc, RatFunc.denom_C, polyJet, map_one]
    rw [hnum, hu, inv_one, Units.val_one, mul_one, polyJet, Polynomial.aeval_C]

private lemma localJetHom_apply {C : Type*} [Field C] (s : C) (f : localRingAt C s) :
    localJetHom C s f =
      polyJet s f.1.num * (isUnit_polyJet s (denom_eval_ne_zero_of_mem f)).unit⁻¹.1 := rfl

@[simp]
theorem fst_localJetHom {C : Type*} [Field C] (s : C) (f : localRingAt C s) :
    fst (localJetHom C s f) = localEvalHom s f := by
  have hden := denom_eval_ne_zero_of_mem f
  rw [localJetHom_apply, localEvalHom_apply, fst_mul, polyJet_fst]
  have hinv : fst ((isUnit_polyJet s hden).unit⁻¹.1) = (f.1.denom.eval s)⁻¹ := by
    apply mul_left_cancel₀ hden
    rw [mul_inv_cancel₀ hden, ← polyJet_fst s f.1.denom, ← fst_mul,
      show polyJet s f.1.denom * (isUnit_polyJet s hden).unit⁻¹.1 = 1 from
        (isUnit_polyJet s hden).unit.mul_inv, fst_one]
  rw [hinv, div_eq_mul_inv]

theorem localJetHom_algebraMap {C : Type*} [Field C] (s : C) (p : Polynomial C) :
    localJetHom C s ⟨algebraMap (Polynomial C) (RatFunc C) p,
        mem_localRingAt.mpr (hasNoPoleAt_algebraMap s p)⟩ =
      (⟨p.eval s, p.derivative.eval s⟩ : DualNumber C) := by
  rw [localJetHom_apply]
  have hu : (isUnit_polyJet s (denom_eval_ne_zero_of_mem
      ⟨algebraMap (Polynomial C) (RatFunc C) p,
        mem_localRingAt.mpr (hasNoPoleAt_algebraMap s p)⟩)).unit = 1 := by
    ext1; change polyJet s (algebraMap (Polynomial C) (RatFunc C) p).denom = 1
    rw [RatFunc.denom_algebraMap, polyJet, map_one]
  rw [hu, inv_one, Units.val_one, mul_one, RatFunc.num_algebraMap]
  ext <;> [exact polyJet_fst s p; exact polyJet_snd s p]

/-- Evaluating `localJetHom C (j + 1)` on the $i$-th Hermite basis function returns
$\delta_{ij} \varepsilon \in C[\varepsilon]/(\varepsilon^2)$, encoding both $u_i(b_j) = 0$ and
$u_i'(b_j) = \delta_{ij}$. -/
theorem hermiteBasisFunc_localJet_node {C : Type*} [Field C] [CharZero C] {d : ℕ}
    (i j : Fin d) :
    let hne : HasNoPoleAt (j.1 + 1 : C) (hermiteBasisFunc C i) :=
      hermiteBasisFunc_hasNoPoleAt_of_ne_zero i (hermiteNode_ne_zero C j.1)
    localJetHom C (j.1 + 1 : C) ⟨hermiteBasisFunc C i, mem_localRingAt.mpr hne⟩ =
      if i = j then DualNumber.eps else 0 := by
  intro hne; let s : C := j.1 + 1; have hs : s ≠ 0 := hermiteNode_ne_zero C j.1
  have hden_ne : ((Polynomial.X : Polynomial C) ^ (2 * d + 1)).eval s ≠ 0 := by
    simp [pow_ne_zero _ hs]
  have hden_rat := RatFunc.algebraMap_ne_zero (pow_ne_zero (2 * d + 1)
    (Polynomial.X_ne_zero : (Polynomial.X : Polynomial C) ≠ 0))
  have hlin_mem : algebraMap (Polynomial C) (RatFunc C)
      (Polynomial.X - Polynomial.C (i.1 + 1 : C)) ∈ localRingAt C s :=
    mem_localRingAt.mpr (hasNoPoleAt_algebraMap s _)
  have hL_mem : algebraMap (Polynomial C) (RatFunc C) (hermiteLagrange C i) ∈ localRingAt C s :=
    mem_localRingAt.mpr (hasNoPoleAt_algebraMap s _)
  let q_loc : localRingAt C s :=
    ⟨(algebraMap (Polynomial C) (RatFunc C) ((Polynomial.X : Polynomial C) ^ (2 * d + 1)))⁻¹,
      mem_localRingAt.mpr (by
        rw [← one_div, ← map_one (algebraMap (Polynomial C) (RatFunc C))]
        exact hasNoPoleAt_div 1 _ hden_ne)⟩
  have hq_inv : (⟨algebraMap (Polynomial C) (RatFunc C)
      ((Polynomial.X : Polynomial C) ^ (2 * d + 1)),
        mem_localRingAt.mpr (hasNoPoleAt_algebraMap s _)⟩ : localRingAt C s) * q_loc = 1 :=
    Subtype.ext (mul_inv_cancel₀ hden_rat)
  have hu_fac : (⟨hermiteBasisFunc C i, mem_localRingAt.mpr hne⟩ : localRingAt C s) =
      algebraMap C (localRingAt C s) ((i.1 + 1 : C) ^ (2 * d + 1)) *
        ⟨algebraMap (Polynomial C) (RatFunc C)
          (Polynomial.X - Polynomial.C (i.1 + 1 : C)), hlin_mem⟩ *
        (⟨algebraMap (Polynomial C) (RatFunc C) (hermiteLagrange C i), hL_mem⟩ ^ 2) * q_loc := by
    apply Subtype.ext
    change hermiteBasisFunc C i = algebraMap C (RatFunc C) ((i.1 + 1 : C) ^ (2 * d + 1)) *
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.X - Polynomial.C (i.1 + 1 : C)) *
      (algebraMap (Polynomial C) (RatFunc C) (hermiteLagrange C i)) ^ 2 *
      (algebraMap (Polynomial C) (RatFunc C) ((Polynomial.X : Polynomial C) ^ (2 * d + 1)))⁻¹
    simp only [hermiteBasisFunc, div_eq_mul_inv, map_mul, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_eq_C]; ring
  rw [hu_fac]; simp only [map_mul, map_pow]
  have hcomm : localJetHom C (j.1 + 1 : C) (algebraMap C (localRingAt C s) (i.1 + 1 : C)) =
      algebraMap C (DualNumber C) (i.1 + 1 : C) := AlgHom.commutes _ _
  rw [hcomm]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hlin : localJetHom C s ⟨algebraMap (Polynomial C) (RatFunc C)
        (Polynomial.X - Polynomial.C (i.1 + 1 : C)), hlin_mem⟩ = DualNumber.eps := by
      rw [localJetHom_algebraMap]; ext <;> simp [s, DualNumber.fst_eps, DualNumber.snd_eps]
    have hL : fst (localJetHom C s ⟨algebraMap (Polynomial C) (RatFunc C) (hermiteLagrange C i),
        hL_mem⟩) = 1 := by rw [localJetHom_algebraMap]; simp [s, hermiteLagrange_eval]
    have hq_fst : fst (localJetHom C s q_loc) = ((s : C) ^ (2 * d + 1))⁻¹ := by
      have h1 := congrArg (fun z : DualNumber C ↦ fst z) (congrArg (localJetHom C s) hq_inv)
      rw [map_mul, map_one, fst_mul, fst_one, localJetHom_algebraMap] at h1
      have hs_pow : ((Polynomial.X : Polynomial C) ^ (2 * d + 1)).eval s = s ^ (2 * d + 1) := by
        simp
      rw [hs_pow] at h1; exact eq_inv_of_mul_eq_one_right h1
    have hprod_fst : fst (algebraMap C (DualNumber C) (i.1 + 1 : C) ^ (2 * d + 1) *
        (localJetHom C s ⟨algebraMap (Polynomial C) (RatFunc C) (hermiteLagrange C i),
          hL_mem⟩ ^ 2 * localJetHom C s q_loc)) = 1 := by
      rw [fst_mul, fst_mul, fst_pow, fst_pow, hL, hq_fst, one_pow, one_mul]
      have hcs : fst (algebraMap C (DualNumber C) (i.1 + 1 : C)) = s := by
        simp [s, algebraMap_eq_inl]
      rw [hcs, mul_inv_cancel₀ (pow_ne_zero _ hs)]
    have hrearr : algebraMap C (DualNumber C) (i.1 + 1 : C) ^ (2 * d + 1) * DualNumber.eps *
        localJetHom C s ⟨algebraMap (Polynomial C) (RatFunc C) (hermiteLagrange C i),
          hL_mem⟩ ^ 2 * localJetHom C s q_loc =
        (algebraMap C (DualNumber C) (i.1 + 1 : C) ^ (2 * d + 1) *
          (localJetHom C s ⟨algebraMap (Polynomial C) (RatFunc C) (hermiteLagrange C i),
            hL_mem⟩ ^ 2 * localJetHom C s q_loc)) * DualNumber.eps := by ring
    rw [hlin, hrearr]; ext
    · simp [DualNumber.fst_eps]
    · simp only [snd_mul, hprod_fst, DualNumber.fst_eps, DualNumber.snd_eps, op_smul_eq_smul,
        smul_eq_mul, one_mul, zero_mul, add_zero]
  · simp only [hij, ↓reduceIte]
    have hL : fst (localJetHom C s ⟨algebraMap (Polynomial C) (RatFunc C) (hermiteLagrange C i),
        hL_mem⟩) = 0 := by rw [localJetHom_algebraMap]; simp [s, hermiteLagrange_eval, hij]
    have hL2 : localJetHom C s ⟨algebraMap (Polynomial C) (RatFunc C) (hermiteLagrange C i),
        hL_mem⟩ ^ 2 = 0 := by ext <;> simp [pow_two, hL]
    rw [hL2, mul_zero, zero_mul]

/-- The algebraic derivative of $u_i$ at $b_j = j + 1$ equals $\delta_{ij}$. -/
theorem hermiteBasisFunc_deriv_node {C : Type*} [Field C] [CharZero C] {d : ℕ}
    (i j : Fin d) :
    let hne : HasNoPoleAt (j.1 + 1 : C) (hermiteBasisFunc C i) :=
      hermiteBasisFunc_hasNoPoleAt_of_ne_zero i (hermiteNode_ne_zero C j.1)
    snd (localJetHom C (j.1 + 1 : C) ⟨hermiteBasisFunc C i, mem_localRingAt.mpr hne⟩) =
      if i = j then 1 else 0 := by
  intro hne; rw [hermiteBasisFunc_localJet_node i j]; split_ifs <;> simp [DualNumber.snd_eps]

end LocalJet

/-! ### Section 5.2: Chart-Pulled Rational Curve and Subgroup Generation -/

section ChartCurve

private lemma isOrderMinusTwo_mul_infty' {C : Type*} [Field C] {a b : RatFunc C}
    (ha : a ∈ inftySubring C) (hb : IsOrderMinusTwo b) : IsOrderMinusTwo (a * b) := by
  let _ : DecidableEq (RatFunc C) := Classical.decEq _
  rw [mem_inftySubring] at ha; rw [isOrderMinusTwo_iff] at hb ⊢
  rw [map_mul]; exact (mul_le_mul_of_nonneg_right ha zero_le).trans (by simpa using hb)

private lemma o2Subalgebra_isUnit_of_evalInftyO2_ne_zero {C : Type*} [Field C]
    {f : o2Subalgebra C} (hf : evalInftyO2 f ≠ 0) : IsUnit f := by
  let c := evalInftyO2 f; let r : RatFunc C := RatFunc.C c⁻¹ * (f.1 - RatFunc.C c)
  have hr : IsOrderMinusTwo r := isOrderMinusTwo_mul_infty'
    (by rw [← RatFunc.algebraMap_eq_C]; exact (inftySubring C).algebraMap_mem c⁻¹)
    (isOrderMinusTwo_sub_evalInftyO2 f)
  obtain ⟨h1r_ne, q, hq_val, _⟩ := inv_mem_o2Subalgebra_of_one_add hr
  have hf_eq : f.1 = RatFunc.C c * (1 + r) := by
    dsimp [r]; rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hf, map_one, one_mul]
    ring
  have hc_ne : RatFunc.C c ≠ 0 := by simpa [c] using RatFunc.C_injective.ne hf
  have hf_ne : f.1 ≠ 0 := by rw [hf_eq]; exact mul_ne_zero hc_ne h1r_ne
  let finv : o2Subalgebra C := algebraMap C (o2Subalgebra C) c⁻¹ * q
  have hfinv_val : finv.1 = f.1⁻¹ := by
    change (algebraMap C (RatFunc C) c⁻¹) * q.1 = f.1⁻¹
    rw [RatFunc.algebraMap_eq_C, hq_val, hf_eq, mul_inv, map_inv₀, mul_comm]
  refine ⟨⟨f, finv,
    Subtype.ext (by change f.1 * finv.1 = 1; rw [hfinv_val, mul_inv_cancel₀ hf_ne]),
    Subtype.ext (by change finv.1 * f.1 = 1; rw [hfinv_val, inv_mul_cancel₀ hf_ne])⟩, rfl⟩

/-- The chart denominator `q(u_1(z), ..., u_d(z))` is nonzero in `RatFunc C` whenever
`q(0)` is a unit in `C`. -/
theorem hermiteCurve_q_ne_zero {C : Type*} [Field C] {d : ℕ} (hd : 0 < d)
    (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q)) :
    MvPolynomial.aeval (hermiteBasisFunc C (d := d)) q ≠ 0 := by
  let u_o2 : Fin d → o2Subalgebra C := fun i ↦
    ⟨hermiteBasisFunc C i, hermiteBasisFunc_mem_o2Subalgebra hd i⟩
  have hu_infty : ∀ i, evalInftyO2 (u_o2 i) = 0 := fun i ↦
    evalInftyO2_eq_of_isOrderMinusTwo (by simpa using hermiteBasisFunc_isOrderMinusTwo hd i)
  let qu_o2 : o2Subalgebra C := MvPolynomial.aeval u_o2 q
  have hqu_infty : evalInftyO2 qu_o2 = MvPolynomial.eval 0 q := by
    change evalInftyO2 (MvPolynomial.aeval u_o2 q) = MvPolynomial.eval 0 q
    rw [← AlgHom.comp_apply,
      show evalInftyO2.comp (MvPolynomial.aeval u_o2) = MvPolynomial.aeval (0 : Fin d → C) by
        apply MvPolynomial.algHom_ext; intro i; simp [hu_infty]]
    simp [MvPolynomial.eval]
  have hqu_unit := o2Subalgebra_isUnit_of_evalInftyO2_ne_zero (hqu_infty ▸ hq.ne_zero)
  have hval : qu_o2.1 = MvPolynomial.aeval (hermiteBasisFunc C (d := d)) q := by
    change (o2Subalgebra C).val (MvPolynomial.aeval u_o2 q) = _
    rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext; intro i; simp [u_o2]
  rw [← hval]; intro h0; have hqu0 : qu_o2 = 0 := Subtype.ext h0
  rw [hqu0] at hqu_unit; exact not_isUnit_zero hqu_unit

private lemma hermiteChartO2_unit {C : Type*} [Field C] {d : ℕ} (hd : 0 < d)
    (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q)) :
    IsUnit (MvPolynomial.aeval (fun i : Fin d ↦
      (⟨hermiteBasisFunc C i, hermiteBasisFunc_mem_o2Subalgebra hd i⟩ : o2Subalgebra C)) q) := by
  have hu_infty : ∀ i : Fin d, evalInftyO2
      ⟨hermiteBasisFunc C i, hermiteBasisFunc_mem_o2Subalgebra hd i⟩ = 0 := fun i ↦
    evalInftyO2_eq_of_isOrderMinusTwo (by simpa using hermiteBasisFunc_isOrderMinusTwo hd i)
  have hqu_infty : evalInftyO2 (MvPolynomial.aeval (fun i : Fin d ↦
      (⟨hermiteBasisFunc C i, hermiteBasisFunc_mem_o2Subalgebra hd i⟩ : o2Subalgebra C)) q) =
      MvPolynomial.eval 0 q := by
    rw [← AlgHom.comp_apply,
      show evalInftyO2.comp (MvPolynomial.aeval _) = MvPolynomial.aeval (0 : Fin d → C) by
        apply MvPolynomial.algHom_ext; intro i; simp [hu_infty]]
    simp [MvPolynomial.eval]
  exact o2Subalgebra_isUnit_of_evalInftyO2_ne_zero (hqu_infty ▸ hq.ne_zero)

/-- Given a dense rational chart `(f, q, φ)` at the identity of a finite-type Hopf algebra `H` of
dimension `d > 0`, `hermiteChartO2` pulls back `MvPolynomial.aeval (hermiteBasisFunc C)` to a
point of `H` valued in `o2Subalgebra C`. -/
noncomputable def hermiteChartO2 {C : Type u} [Field C] {H : Type u} [CommRing H]
    [Bialgebra C H] {d : ℕ} (hd : 0 < d) (f : H)
    (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q) :
    WithConv (H →ₐ[C] o2Subalgebra C) :=
  WithConv.toConv (((IsLocalization.Away.liftAlgHom q (hermiteChartO2_unit hd q hq)).comp
    φ.toAlgHom).comp (IsScalarTower.toAlgHom C H (Localization.Away f)))

private lemma hermiteChartO2_apply {C : Type u} [Field C] {H : Type u} [CommRing H]
    [Bialgebra C H] {d : ℕ} (hd : 0 < d) (f : H)
    (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q) (x : H) :
    (hermiteChartO2 hd f q hq φ).ofConv x =
      IsLocalization.Away.liftAlgHom q (hermiteChartO2_unit hd q hq)
        (φ (IsScalarTower.toAlgHom C H (Localization.Away f) x)) := rfl

/-- The chart-pulled Hermite curve evaluates to the identity (`1`) at $\infty$, hence
$B(\infty) = I + O(z^{-2})$. -/
theorem hermiteChartO2_evalInfty {C : Type u} [Field C] {H : Type u} [CommRing H]
    [Bialgebra C H] {d : ℕ} (hd : 0 < d) (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (AlgebraicGroup.evalZeroLoc q hq).comp φ.toAlgHom =
      AlgebraicGroup.counitLoc f hf) :
    AlgHom.mapValue evalInftyO2 (hermiteChartO2 hd f q hq φ) = 1 := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
  rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply, AlgHom.convOne_apply,
    hermiteChartO2_apply]
  have hcomp_loc : evalInftyO2.comp (IsLocalization.Away.liftAlgHom (S := Localization.Away q) q
      (hermiteChartO2_unit hd q hq)) = AlgebraicGroup.evalZeroLoc q hq := by
    apply IsLocalization.algHom_ext (Submonoid.powers q)
    apply MvPolynomial.algHom_ext; intro i
    change evalInftyO2 (IsLocalization.Away.liftAlgHom (S := Localization.Away q) q
        (hermiteChartO2_unit hd q hq) (algebraMap _ _ (MvPolynomial.X i))) =
      AlgebraicGroup.evalZeroLoc q hq (algebraMap _ _ (MvPolynomial.X i))
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    change evalInftyO2 (MvPolynomial.aeval _ (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X, AlgebraicGroup.evalZeroLoc_algebraMap, MvPolynomial.eval_X]
    exact evalInftyO2_eq_of_isOrderMinusTwo (by simpa using hermiteBasisFunc_isOrderMinusTwo hd i)
  have hev := AlgHom.congr_fun hcomp_loc (φ (IsScalarTower.toAlgHom C H (Localization.Away f) x))
  have hc := AlgHom.congr_fun hcompat (IsScalarTower.toAlgHom C H (Localization.Away f) x)
  dsimp only [AlgHom.comp_apply] at hev hc; rw [φ.coe_toAlgHom] at hc; rw [hev, hc]; simp

private lemma hermiteChartLoc_unit {C : Type*} [Field C] {d : ℕ} (hd : 0 < d)
    (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q)) {s : C} (hs0 : s ≠ 0)
    (hs_q : (MvPolynomial.aeval (hermiteBasisFunc C (d := d)) q).num.eval s ≠ 0) :
    IsUnit (MvPolynomial.aeval (fun i : Fin d ↦ (⟨hermiteBasisFunc C i,
      mem_localRingAt.mpr (hermiteBasisFunc_hasNoPoleAt_of_ne_zero i hs0)⟩ :
        localRingAt C s)) q) := by
  let u_loc : Fin d → localRingAt C s := fun i ↦
    ⟨hermiteBasisFunc C i, mem_localRingAt.mpr (hermiteBasisFunc_hasNoPoleAt_of_ne_zero i hs0)⟩
  let qu_rat : RatFunc C := MvPolynomial.aeval (hermiteBasisFunc C (d := d)) q
  have hqu_val : (MvPolynomial.aeval u_loc q).1 = qu_rat := by
    change (localRingAt C s).val (MvPolynomial.aeval u_loc q) = _
    rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext; intro i; simp [u_loc]
  have hqu_ne : qu_rat ≠ 0 := hermiteCurve_q_ne_zero hd q hq
  have hqu_inv : HasNoPoleAt s qu_rat⁻¹ := by
    have heq : qu_rat⁻¹ = algebraMap (Polynomial C) (RatFunc C) qu_rat.denom /
        algebraMap (Polynomial C) (RatFunc C) qu_rat.num := by
      conv_lhs => rw [← RatFunc.num_div_denom qu_rat, inv_div]
    rw [heq]; exact hasNoPoleAt_div qu_rat.denom qu_rat.num hs_q
  refine ⟨⟨MvPolynomial.aeval u_loc q, ⟨qu_rat⁻¹, mem_localRingAt.mpr hqu_inv⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (by
      change (MvPolynomial.aeval u_loc q).1 * qu_rat⁻¹ = 1
      rw [hqu_val, mul_inv_cancel₀ hqu_ne])
  · exact Subtype.ext (by
      change qu_rat⁻¹ * (MvPolynomial.aeval u_loc q).1 = 1
      rw [hqu_val, inv_mul_cancel₀ hqu_ne])

/-- Local restriction of the chart-pulled Hermite curve to $\mathcal{O}_s$ for any regular
point $s \ne 0$ with $q(u(s)) \ne 0$. -/
noncomputable def hermiteChartLoc {C : Type u} [Field C] {H : Type u} [CommRing H]
    [Bialgebra C H] {d : ℕ} (hd : 0 < d) (f : H)
    (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    {s : C} (hs0 : s ≠ 0)
    (hs_q : (MvPolynomial.aeval (hermiteBasisFunc C (d := d)) q).num.eval s ≠ 0) :
    WithConv (H →ₐ[C] localRingAt C s) :=
  WithConv.toConv (((IsLocalization.Away.liftAlgHom q
    (hermiteChartLoc_unit hd q hq hs0 hs_q)).comp φ.toAlgHom).comp
      (IsScalarTower.toAlgHom C H (Localization.Away f)))

private lemma hermiteChartLoc_apply {C : Type u} [Field C] {H : Type u} [CommRing H]
    [Bialgebra C H] {d : ℕ} (hd : 0 < d) (f : H)
    (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    {s : C} (hs0 : s ≠ 0)
    (hs_q : (MvPolynomial.aeval (hermiteBasisFunc C (d := d)) q).num.eval s ≠ 0) (x : H) :
    (hermiteChartLoc hd f q hq φ hs0 hs_q).ofConv x =
      IsLocalization.Away.liftAlgHom q (hermiteChartLoc_unit hd q hq hs0 hs_q)
        (φ (IsScalarTower.toAlgHom C H (Localization.Away f) x)) := rfl

/-- The local chart-pulled Hermite curve `hermiteChartLoc` restricts the global curve
`hermiteChartO2` into `RatFunc C`. -/
theorem hermiteChartLoc_val_eq {C : Type u} [Field C] {H : Type u} [CommRing H]
    [Bialgebra C H] {d : ℕ} (hd : 0 < d) (f : H)
    (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    {s : C} (hs0 : s ≠ 0)
    (hs_q : (MvPolynomial.aeval (hermiteBasisFunc C (d := d)) q).num.eval s ≠ 0) :
    AlgHom.mapValue (localRingAt C s).val (hermiteChartLoc hd f q hq φ hs0 hs_q) =
      AlgHom.mapValue (o2Subalgebra C).val (hermiteChartO2 hd f q hq φ) := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
  rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
    WithConv.ofConv_toConv, AlgHom.comp_apply, AlgHom.comp_apply, hermiteChartLoc_apply,
    hermiteChartO2_apply]
  have hlift : (localRingAt C s).val.comp (IsLocalization.Away.liftAlgHom (S := Localization.Away q)
      q (hermiteChartLoc_unit hd q hq hs0 hs_q)) =
      (o2Subalgebra C).val.comp (IsLocalization.Away.liftAlgHom (S := Localization.Away q) q
        (hermiteChartO2_unit hd q hq)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers q)
    apply MvPolynomial.algHom_ext; intro i
    change (localRingAt C s).val (IsLocalization.Away.liftAlgHom (S := Localization.Away q) q
        (hermiteChartLoc_unit hd q hq hs0 hs_q) (algebraMap _ _ (MvPolynomial.X i))) =
      (o2Subalgebra C).val (IsLocalization.Away.liftAlgHom (S := Localization.Away q) q
        (hermiteChartO2_unit hd q hq) (algebraMap _ _ (MvPolynomial.X i)))
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
      IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    change (localRingAt C s).val (MvPolynomial.aeval _ (MvPolynomial.X i)) =
      (o2Subalgebra C).val (MvPolynomial.aeval _ (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
  exact AlgHom.congr_fun hlift (φ (IsScalarTower.toAlgHom C H (Localization.Away f) x))

private lemma hermiteNode_q_eval_ne_zero {C : Type*} [Field C] [CharZero C] {d : ℕ}
    (_hd : 0 < d) (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (j : Fin d) :
    (MvPolynomial.aeval (hermiteBasisFunc C (d := d)) q).num.eval (j.1 + 1 : C) ≠ 0 := by
  let s : C := j.1 + 1; have hs0 : s ≠ 0 := hermiteNode_ne_zero C j.1
  let u_loc : Fin d → localRingAt C s := fun i ↦
    ⟨hermiteBasisFunc C i, mem_localRingAt.mpr (hermiteBasisFunc_hasNoPoleAt_of_ne_zero i hs0)⟩
  let qu_loc : localRingAt C s := MvPolynomial.aeval u_loc q
  have hval : qu_loc.1 = MvPolynomial.aeval (hermiteBasisFunc C (d := d)) q := by
    change (localRingAt C s).val (MvPolynomial.aeval u_loc q) = _
    rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext; intro i; simp [u_loc]
  have hev : localEvalHom s qu_loc = MvPolynomial.eval 0 q := by
    change localEvalHom s (MvPolynomial.aeval u_loc q) = MvPolynomial.eval 0 q
    rw [← AlgHom.comp_apply,
      show (localEvalHom s).comp (MvPolynomial.aeval u_loc) =
          MvPolynomial.aeval (0 : Fin d → C) by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, s, u_loc]
        exact hermiteBasisFunc_localEval_node i j]
    simp [MvPolynomial.eval]
  have hne0 : localEvalHom s qu_loc ≠ 0 := by rw [hev]; exact hq.ne_zero
  intro hnum0; apply hne0; rw [localEvalHom_apply, hval, hnum0, zero_div]

private lemma hermiteChartLoc_node_eval {C : Type u} [Field C] [CharZero C] {H : Type u}
    [CommRing H] [Bialgebra C H] {d : ℕ} (hd : 0 < d) (f : H)
    (hf : IsUnit (Coalgebra.counit (R := C) f)) (q : MvPolynomial (Fin d) C)
    (hq : IsUnit (MvPolynomial.eval 0 q)) (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (AlgebraicGroup.evalZeroLoc q hq).comp φ.toAlgHom =
      AlgebraicGroup.counitLoc f hf) (j : Fin d) :
    AlgHom.mapValue (localEvalHom (j.1 + 1 : C))
      (hermiteChartLoc hd f q hq φ (hermiteNode_ne_zero C j.1)
        (hermiteNode_q_eval_ne_zero hd q hq j)) = 1 := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
  rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply, AlgHom.convOne_apply,
    hermiteChartLoc_apply]
  let s : C := j.1 + 1
  have hcomp_loc : (localEvalHom s).comp (IsLocalization.Away.liftAlgHom (S := Localization.Away q)
      q (hermiteChartLoc_unit hd q hq (hermiteNode_ne_zero C j.1)
        (hermiteNode_q_eval_ne_zero hd q hq j))) = AlgebraicGroup.evalZeroLoc q hq := by
    apply IsLocalization.algHom_ext (Submonoid.powers q)
    apply MvPolynomial.algHom_ext; intro i
    change localEvalHom s (IsLocalization.Away.liftAlgHom (S := Localization.Away q) q
        (hermiteChartLoc_unit hd q hq (hermiteNode_ne_zero C j.1)
          (hermiteNode_q_eval_ne_zero hd q hq j)) (algebraMap _ _ (MvPolynomial.X i))) =
      AlgebraicGroup.evalZeroLoc q hq (algebraMap _ _ (MvPolynomial.X i))
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    change localEvalHom s (MvPolynomial.aeval _ (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X, AlgebraicGroup.evalZeroLoc_algebraMap, MvPolynomial.eval_X]
    exact hermiteBasisFunc_localEval_node (C := C) i j
  have hev := AlgHom.congr_fun hcomp_loc (φ (IsScalarTower.toAlgHom C H (Localization.Away f) x))
  have hc := AlgHom.congr_fun hcompat (IsScalarTower.toAlgHom C H (Localization.Away f) x)
  dsimp only [AlgHom.comp_apply] at hev hc; rw [φ.coe_toAlgHom] at hc; rw [hev, hc]; simp

/-- The $j$-th tangent vector $B'(b_j) \in \mathrm{Lie}(H)$ extracted from the first-order jet of
the chart-pulled Hermite curve at $b_j = j + 1$. -/
noncomputable def hermiteChartTangent {C : Type u} [Field C] [CharZero C] {H : Type u}
    [CommRing H] [Bialgebra C H] {d : ℕ} (hd : 0 < d) (f : H)
    (hf : IsUnit (Coalgebra.counit (R := C) f)) (q : MvPolynomial (Fin d) C)
    (hq : IsUnit (MvPolynomial.eval 0 q)) (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (AlgebraicGroup.evalZeroLoc q hq).comp φ.toAlgHom =
      AlgebraicGroup.counitLoc f hf) (j : Fin d) :
    Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C) :=
  let B_j := (hermiteChartLoc hd f q hq φ (hermiteNode_ne_zero C j.1)
    (hermiteNode_q_eval_ne_zero hd q hq j)).ofConv
  let jet : H →ₐ[C] DualNumber C := (localJetHom C (j.1 + 1 : C)).comp B_j
  have hfst : ∀ x : H, TrivSqZeroExt.fst (jet x) = Coalgebra.counit (R := C) x := by
    intro x; change TrivSqZeroExt.fst (localJetHom C (j.1 + 1 : C) (B_j x)) = _
    rw [fst_localJetHom]
    have hev := congrArg (fun p : WithConv (H →ₐ[C] C) ↦ p.ofConv x)
      (hermiteChartLoc_node_eval hd f hf q hq φ hcompat j)
    rw [AlgHom.mapValue_apply, AlgHom.convOne_apply] at hev; exact hev
  Derivation.mk'
    { toFun := fun x ↦ (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C).symm
        (TrivSqZeroExt.snd (jet x))
      map_add' := fun x y ↦ by rw [map_add, TrivSqZeroExt.snd_add, map_add]
      map_smul' := fun c x ↦ by simp only [map_smul, TrivSqZeroExt.snd_smul, RingHom.id_apply] }
    fun x y ↦ by
      apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C).injective
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, AlgEquiv.apply_symm_apply,
        TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul]
      rw [map_mul, TrivSqZeroExt.snd_mul, hfst x, hfst y, op_smul_eq_smul, smul_eq_mul,
        smul_eq_mul]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, add_comm]

private lemma hermiteChartTangent_apply {C : Type u} [Field C] [CharZero C] {H : Type u}
    [CommRing H] [Bialgebra C H] {d : ℕ} (hd : 0 < d) (f : H)
    (hf : IsUnit (Coalgebra.counit (R := C) f)) (q : MvPolynomial (Fin d) C)
    (hq : IsUnit (MvPolynomial.eval 0 q)) (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (AlgebraicGroup.evalZeroLoc q hq).comp φ.toAlgHom =
      AlgebraicGroup.counitLoc f hf) (j : Fin d) (x : H) :
    TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C
        (hermiteChartTangent hd f hf q hq φ hcompat j x) =
      TrivSqZeroExt.snd (localJetHom C (j.1 + 1 : C)
        ((hermiteChartLoc hd f q hq φ (hermiteNode_ne_zero C j.1)
          (hermiteNode_q_eval_ne_zero hd q hq j)).ofConv x)) := by
  change TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C
    ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C).symm _) = _
  exact AlgEquiv.apply_symm_apply _ _

private lemma hermiteChartTangent_coord_numerator {C : Type u} [Field C] [CharZero C]
    {H : Type u} [CommRing H] [Bialgebra C H] {d : ℕ} (hd : 0 < d) (f : H)
    (hf : IsUnit (Coalgebra.counit (R := C) f)) (q : MvPolynomial (Fin d) C)
    (hq : IsUnit (MvPolynomial.eval 0 q)) (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (AlgebraicGroup.evalZeroLoc q hq).comp φ.toAlgHom =
      AlgebraicGroup.counitLoc f hf) {i j : Fin d} {m : ℕ} {h : H}
    (hh : algebraMap H (Localization.Away f) h =
      φ.symm (algebraMap (MvPolynomial (Fin d) C) (Localization.Away q) (MvPolynomial.X i)) *
        algebraMap H (Localization.Away f) f ^ m) :
    TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C
        (hermiteChartTangent hd f hf q hq φ hcompat j h) =
      if i = j then Coalgebra.counit (R := C) f ^ m else 0 := by
  let B_j := (hermiteChartLoc hd f q hq φ (hermiteNode_ne_zero C j.1)
    (hermiteNode_q_eval_ne_zero hd q hq j)).ofConv
  let jet : H →ₐ[C] DualNumber C := (localJetHom C (j.1 + 1 : C)).comp B_j
  rw [hermiteChartTangent_apply]
  let u_loc : Fin d → localRingAt C (j.1 + 1 : C) := fun k ↦
    ⟨hermiteBasisFunc C k, mem_localRingAt.mpr
      (hermiteBasisFunc_hasNoPoleAt_of_ne_zero k (hermiteNode_ne_zero C j.1))⟩
  have hB_h : B_j h = u_loc i * (B_j f) ^ m := by
    dsimp only [B_j]
    rw [hermiteChartLoc_apply, hermiteChartLoc_apply, IsScalarTower.toAlgHom_apply,
      IsScalarTower.toAlgHom_apply, hh, map_mul, map_pow, AlgEquiv.apply_symm_apply, map_mul,
      map_pow]
    simp only [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]; rfl
  have hjet_h : jet h = (if i = j then DualNumber.eps else 0) * (jet f) ^ m := by
    change localJetHom C (j.1 + 1 : C) (B_j h) = _
    rw [hB_h, map_mul, map_pow, hermiteBasisFunc_localJet_node i j]; rfl
  have hfst_f : TrivSqZeroExt.fst (jet f) = Coalgebra.counit (R := C) f := by
    change TrivSqZeroExt.fst (localJetHom C (j.1 + 1 : C) (B_j f)) = _
    rw [fst_localJetHom]
    have hev := congrArg (fun p : WithConv (H →ₐ[C] C) ↦ p.ofConv f)
      (hermiteChartLoc_node_eval hd f hf q hq φ hcompat j)
    rw [AlgHom.mapValue_apply, AlgHom.convOne_apply] at hev; exact hev
  change TrivSqZeroExt.snd (jet h) = _
  rw [hjet_h, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_pow, hfst_f]
  split_ifs <;> simp [DualNumber.fst_eps, DualNumber.snd_eps]

private lemma derivation_finset_sum_apply' {R A M : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module A M] [Module R M]
    {ι : Type*} (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ j ∈ s, f j) a = ∑ j ∈ s, f j a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih => simp [hj, ih]

/-- The tangent vectors $B'(b_0), \dots, B'(b_{d-1})$ of the chart-pulled Hermite curve at the
interpolation nodes are $C$-linearly independent in $\mathrm{Lie}(H)$. -/
theorem linearIndependent_hermiteChartTangent {C : Type u} [Field C] [CharZero C]
    {H : Type u} [CommRing H] [Bialgebra C H] {d : ℕ} (hd : 0 < d) (f : H)
    (hf : IsUnit (Coalgebra.counit (R := C) f)) (q : MvPolynomial (Fin d) C)
    (hq : IsUnit (MvPolynomial.eval 0 q)) (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (AlgebraicGroup.evalZeroLoc q hq).comp φ.toAlgHom =
      AlgebraicGroup.counitLoc f hf) :
    LinearIndependent C (hermiteChartTangent hd f hf q hq φ hcompat) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  obtain ⟨m, h, hh⟩ := IsLocalization.Away.surj f
    (φ.symm (algebraMap (MvPolynomial (Fin d) C) (Localization.Away q) (MvPolynomial.X i)))
  have heval := congrArg
    (fun g : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C) ↦
      TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C (g h)) hc
  rw [derivation_finset_sum_apply', map_sum] at heval
  have hzero : (0 : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) h = 0 := rfl
  rw [hzero, map_zero] at heval
  have heval' : (∑ j : Fin d,
      c j * TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C
        (hermiteChartTangent hd f hf q hq φ hcompat j h)) = 0 := by
    refine Eq.trans ?_ heval; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C
      (c j • hermiteChartTangent hd f hf q hq φ hcompat j h)
    rw [map_smul, smul_eq_mul]
  have hterm : (∑ j : Fin d,
      c j * TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C
        (hermiteChartTangent hd f hf q hq φ hcompat j h)) =
      c i * (Coalgebra.counit (R := C) f ^ m) := by
    rw [Finset.sum_eq_single i]
    · rw [hermiteChartTangent_coord_numerator hd f hf q hq φ hcompat hh.symm,
        ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
    · intro j _ hji
      rw [hermiteChartTangent_coord_numerator hd f hf q hq φ hcompat hh.symm,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hji, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hterm] at heval'
  exact (mul_eq_zero.mp heval').resolve_right (hf.pow m).ne_zero

/-- The quotient of a connected Hopf algebra by `⊥` remains connected. -/
theorem connectedSpace_quotient_bot {C : Type u} [Field C] (H : Type u) [CommRing H]
    [HopfAlgebra C H] (hconn : ConnectedSpace (PrimeSpectrum H)) :
    ConnectedSpace (PrimeSpectrum (H ⧸ (⊥ : TauCeti.HopfIdeal C H).toIdeal)) := by
  let _ := hconn
  let e : (H ⧸ (⊥ : TauCeti.HopfIdeal C H).toIdeal) ≃+* H :=
    ((Ideal.quotientEquivAlgOfEq C TauCeti.HopfIdeal.bot_toIdeal).toRingEquiv).trans
      (RingEquiv.quotientBot H)
  exact e.toRingHom.connectedSpace_primeSpectrum_of_injective e.injective

/-- If a Hopf ideal $J$ of a connected smooth Hopf algebra $H$ over $C$ vanishes on the
chart-pulled Hermite curve $B \in H(C(z))$, then $J = \perp$ (every subgroup $P \subseteq H$
containing $B$ equals $H$). -/
theorem hopfIdeal_eq_bot_of_hermiteChart_vanish {C : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hH_conn : ConnectedSpace (PrimeSpectrum H))
    (hd : 0 < Module.finrank C
      (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))
    (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial (Fin (Module.finrank C
      (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) C)
    (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (AlgebraicGroup.evalZeroLoc q hq).comp φ.toAlgHom =
      AlgebraicGroup.counitLoc f hf)
    (J : TauCeti.HopfIdeal C H)
    (hJ_van : ∀ x ∈ J.toIdeal,
      ((o2Subalgebra C).val ((hermiteChartO2 hd f q hq φ).ofConv x)) = 0) :
    J = ⊥ := by
  let _ : FiniteDimensional C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) :=
    inferInstance
  let b := basisOfLinearIndependentOfCardEqFinrank'
    (hermiteChartTangent hd f hf q hq φ hcompat)
    (linearIndependent_hermiteChartTangent hd f hf q hq φ hcompat) (Fintype.card_fin _)
  have hJ_lie : J.lieSubalgebra (B := C) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v ∈ Submodule.span C (Set.range b) := by rw [b.span_eq]; trivial
    refine Submodule.span_induction ?_ (J.lieSubalgebra (B := C)).zero_mem
      (fun _ _ _ _ ha hb ↦ (J.lieSubalgebra (B := C)).add_mem ha hb)
      (fun c _ _ ha ↦ (J.lieSubalgebra (B := C)).smul_mem c ha) hv
    rintro _ ⟨j, rfl⟩
    have hbj : b j = hermiteChartTangent hd f hf q hq φ hcompat j :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _
        (linearIndependent_hermiteChartTangent hd f hf q hq φ hcompat) (Fintype.card_fin _)) j
    rw [hbj, TauCeti.HopfIdeal.mem_lieSubalgebra_iff]; intro x hx
    have hrat0 : ((o2Subalgebra C).val ((hermiteChartO2 hd f q hq φ).ofConv x)) = 0 := hJ_van x hx
    have hloc_eq := congrArg (fun p : WithConv (H →ₐ[C] RatFunc C) ↦ p.ofConv x)
      (hermiteChartLoc_val_eq hd f q hq φ (hermiteNode_ne_zero C j.1)
        (hermiteNode_q_eval_ne_zero hd q hq j))
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply] at hloc_eq
    have hloc0 : ((hermiteChartLoc hd f q hq φ (hermiteNode_ne_zero C j.1)
        (hermiteNode_q_eval_ne_zero hd q hq j)).ofConv x) = 0 :=
      Subtype.ext (hloc_eq.trans hrat0)
    apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C).injective
    rw [hermiteChartTangent_apply, hloc0, map_zero, TrivSqZeroExt.snd_zero, map_zero]
  let J0 := J.identityComponent
  have hJ0_lie : J0.lieSubalgebra (B := C) = ⊤ := by
    rw [TauCeti.HopfIdeal.lieSubalgebra_identityComponent, hJ_lie]
  have hfin_eq :
      Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) ≤
        Module.finrank C (Derivation C (H ⧸ J0.toIdeal)
          (TauCeti.Bialgebra.CounitAlgebra C (H ⧸ J0.toIdeal) C)) := by
    rw [(TauCeti.HopfIdeal.quotientLieEquiv (B := C) J0).toLinearEquiv.finrank_eq, hJ0_lie]
    exact (finrank_top C _).ge
  have _ : Algebra.FiniteType C (H ⧸ J0.toIdeal) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective C J0.toIdeal)
  have hJ0_smooth :=
    TauCeti.smoothCommHopfAlgProperty_of_charZero C (_root_.CommHopfAlgCat.of C (H ⧸ J0.toIdeal))
  have hJ0_conn : ConnectedSpace (PrimeSpectrum (H ⧸ J0.toIdeal)) := by
    convert TauCeti.geometricallyConnectedCommHopfAlgProperty.connectedSpace
      (TauCeti.HopfIdeal.geometricallyConnected_identityComponent J)
  have hbot_smooth := TauCeti.smoothCommHopfAlgProperty_of_charZero C
    (_root_.CommHopfAlgCat.of C (H ⧸ (⊥ : TauCeti.HopfIdeal C H).toIdeal))
  have hbot_fin : Module.finrank C (Derivation C (H ⧸ (⊥ : TauCeti.HopfIdeal C H).toIdeal)
        (TauCeti.Bialgebra.CounitAlgebra C (H ⧸ (⊥ : TauCeti.HopfIdeal C H).toIdeal) C)) ≤
      Module.finrank C (Derivation C (H ⧸ J0.toIdeal)
        (TauCeti.Bialgebra.CounitAlgebra C (H ⧸ J0.toIdeal) C)) := by
    rw [(TauCeti.HopfIdeal.quotientLieEquiv (B := C)
      (⊥ : TauCeti.HopfIdeal C H)).toLinearEquiv.finrank_eq]
    exact (Submodule.finrank_le
      ((⊥ : TauCeti.HopfIdeal C H).lieSubalgebra (B := C)).toSubmodule).trans hfin_eq
  have hbot_eq_J0 := TauCeti.HopfIdeal.eq_of_le_of_finrank_quotientLie_le bot_le hbot_smooth
    (connectedSpace_quotient_bot H.obj hH_conn) hJ0_smooth hJ0_conn hbot_fin
  exact le_antisymm (J.le_identityComponent.trans hbot_eq_J0.symm.le) bot_le

/-- If a closed subgroup $P = V(J) \subseteq H$ contains all regular values
$B(s) \in H(C)$ ($s \notin P_0$), then $J = \perp$, i.e. $P = H$. -/
theorem hopfIdeal_eq_bot_of_regular_values_mem {C : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hH_conn : ConnectedSpace (PrimeSpectrum H))
    (hd : 0 < Module.finrank C
      (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))
    (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial (Fin (Module.finrank C
      (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) C)
    (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (AlgebraicGroup.evalZeroLoc q hq).comp φ.toAlgHom =
      AlgebraicGroup.counitLoc f hf)
    (J : TauCeti.HopfIdeal C H)
    (hJ_reg : ∀ (s : C) (hs0 : s ≠ 0)
      (hs_q : (MvPolynomial.aeval (hermiteBasisFunc C (d := Module.finrank C
        (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) q).num.eval s ≠ 0),
      ∀ x ∈ J.toIdeal,
        localEvalHom s ((hermiteChartLoc hd f q hq φ hs0 hs_q).ofConv x) = 0) :
    J = ⊥ := by
  classical
  refine hopfIdeal_eq_bot_of_hermiteChart_vanish H hH_conn hd f hf q hq φ hcompat J ?_
  intro x hx; set g : RatFunc C := (o2Subalgebra C).val ((hermiteChartO2 hd f q hq φ).ofConv x)
  by_contra hg0
  let d := Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))
  let qu : RatFunc C := MvPolynomial.aeval (hermiteBasisFunc C (d := d)) q
  let bad : Finset C :=
    insert (0 : C) (qu.num.roots.toFinset ∪ g.denom.roots.toFinset ∪ g.num.roots.toFinset)
  obtain ⟨s, hs_bad⟩ := Infinite.exists_notMem_finset bad
  have hs0 : s ≠ 0 := fun h0 ↦ hs_bad (h0 ▸ Finset.mem_insert_self 0 _)
  have hs_q : qu.num.eval s ≠ 0 := fun h0 ↦ hs_bad <|
    Finset.mem_insert_of_mem <| Finset.mem_union_left _ <| Finset.mem_union_left _ <| by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots
        (RatFunc.num_ne_zero (hermiteCurve_q_ne_zero hd q hq)), Polynomial.IsRoot]; exact h0
  have hgx_eq := congrArg (fun p : WithConv (H →ₐ[C] RatFunc C) ↦ p.ofConv x)
    (hermiteChartLoc_val_eq hd f q hq φ hs0 hs_q)
  rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply] at hgx_eq
  have hev0 := hJ_reg s hs0 hs_q x hx
  have hg_loc : ((hermiteChartLoc hd f q hq φ hs0 hs_q).ofConv x).1 = g := hgx_eq
  rw [localEvalHom_apply, hg_loc, div_eq_zero_iff] at hev0
  rcases hev0 with hnum0 | hden0
  · apply hs_bad; refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (RatFunc.num_ne_zero hg0), Polynomial.IsRoot]
    exact hnum0
  · apply hs_bad; refine Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ ?_))
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (RatFunc.denom_ne_zero g), Polynomial.IsRoot]
    exact hden0

end ChartCurve

end

end Papers.arxiv_2611_11397
