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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Foundations, Fourier Analysis, and Homogenization on Finite Cyclic Groups

This module defines the core objects, Fourier analysis, Bohnenblust--Hille constants, and
homogenization machinery for complex-valued functions on products `C_q^N` of finite cyclic
groups of order `q ≥ 2`.

## Main declarations

* `CyclicGroup`: the group `rootsOfUnity q ℂ` of `q`th roots of unity in `ℂ`.
* `cyclicExpect`, `cyclicExpectReal`, `cyclicSupNorm`, `cyclicLpNorm`: normalized counting
  expectation, supremum norm, and `L^p` norms on `C_q^N`.
* `cyclicChar`, `fourierCoeff`, `fourier_inversion`, `parseval_cyclic`: characters indexed by
  `(ZMod q)^N`, orthogonality, Fourier inversion, and Parseval's identity.
* `totalDegree`, `charSupp`, `interactionOrder`, `HasDegreeLE`, `HasInteractionOrderLE`,
  `HasExactInteractionOrder`, `interactionLayerSubmodule`, `interactionOrderLeSubmodule`:
  degree and interaction-order filtrations.
* `bhExponent`, `pottsExp`, `subexpConst`, `bhDeg`, `bhInt`, `bhDeg_le_bhInt_of_bddAbove`: the
  Bohnenblust--Hille exponents `p_r = 2r/(r+1)`, Potts exponent `γ_q`, subexponential constant
  `c_q = 2√(2γ_q)`, and optimal degree and interaction-order Bohnenblust--Hille constants.
* `DecoratedSymbol`, `homogPoly`, `cyclicEmbed`, `homogPoly_cyclicEmbed`,
  `symmMultilinearForm`, `symmMultilinearForm_symm`, `symmMultilinearForm_diag`: `d`-homogeneous
  polynomial lift `P_f`, coordinate embedding `ζ`, and associated symmetric `d`-linear form `L_f`.

## Source correspondence

* `DOC-20260820-WA0036_final_black_no_ref_thanks.tex`:
  `\label{eq:torus-intro}`, `\label{eq:pd-intro}`, `\label{eq:Cq-intro}`,
  `\label{eq:cyclic-supnorm-intro}`, `\label{eq:Fourier-intro}`, `\label{eq:mod-q-exponents-intro}`,
  `\label{eq:Fourier-coeff-intro}`, `\label{eq:total-degree-intro}`, `\label{eq:degree-BH-intro}`,
  `\label{eq:support-intro}`, `\label{eq:interaction-order-intro}`,
  `\label{eq:interaction-BH-intro}`, `\label{eq:constant-comparison-intro}`,
  `\label{eq:gamma-cq-intro}`, `\label{eq:decorated-set-intro}`,
  `\label{eq:homogenization-intro}`, `\label{eq:zeta-intro}`,
  `\label{eq:homogenization-recovery-intro}`, `\label{eq:Lf-domain-intro}`,
  `\label{eq:Lf-intro}`, `\label{eq:parseval-cyclic}`, `\label{eq:pr}`, `\label{eq:Vr-cyclic}`.
-/

namespace Papers.arxiv_2608_05366

public section

noncomputable section

open scoped BigOperators

/-! ### Finite cyclic group and norms -/

/-- The finite cyclic group `C_q` realized as the `q`th roots of unity in `ℂ`. -/
abbrev CyclicGroup (q : ℕ) := rootsOfUnity q ℂ

/-- Scoped `Fintype` instance for `CyclicGroup q` (`rootsOfUnity q ℂ`). -/
scoped instance instFintypeCyclicGroup (q : ℕ) [NeZero q] : Fintype (CyclicGroup q) :=
  Fintype.ofFinite (CyclicGroup q)

/-- Coercion of an element of `CyclicGroup q` to `ℂ`. -/
@[expose] def toComplex {q : ℕ} (a : CyclicGroup q) : ℂ := ((a : ℂˣ) : ℂ)

@[simp]
lemma toComplex_one {q : ℕ} : toComplex (1 : CyclicGroup q) = 1 := rfl

@[simp]
lemma toComplex_mul {q : ℕ} (a b : CyclicGroup q) :
    toComplex (a * b) = toComplex a * toComplex b := rfl

@[simp]
lemma toComplex_inv {q : ℕ} (a : CyclicGroup q) :
    toComplex a⁻¹ = (toComplex a)⁻¹ :=
  Units.val_inv_eq_inv_val (a : ℂˣ)

lemma toComplex_pow_card {q : ℕ} (a : CyclicGroup q) :
    toComplex a ^ q = 1 := by
  by_cases hq : q = 0
  · subst hq; simp
  · have : NeZero q := ⟨hq⟩
    have h : (a : ℂˣ) ^ q = 1 := (mem_rootsOfUnity q (a : ℂˣ)).mp a.2
    exact congrArg Units.val h

@[simp]
lemma norm_toComplex {q : ℕ} [NeZero q] (a : CyclicGroup q) :
    ‖toComplex a‖ = 1 := by
  have h1 : ‖toComplex a‖ ^ q = 1 := by
    rw [← norm_pow, toComplex_pow_card, norm_one]
  have hpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp h1

lemma star_toComplex {q : ℕ} [NeZero q] (a : CyclicGroup q) :
    star (toComplex a) = toComplex a⁻¹ := by
  have hmul : toComplex a * star (toComplex a) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_toComplex]
    norm_num
  have hne : toComplex a ≠ 0 := by
    intro h0
    have := norm_toComplex a
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_left_cancel₀ hne (by rw [hmul, ← toComplex_mul, mul_inv_cancel, toComplex_one])

lemma card_cyclicGroup (q : ℕ) [NeZero q] :
    Fintype.card (CyclicGroup q) = q := by
  rw [← Nat.card_eq_fintype_card]
  exact Complex.card_rootsOfUnity q

/-- Normalized counting expectation of a complex-valued function on `C_q^N`. -/
def cyclicExpect {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℂ) : ℂ :=
  (∑ x : Fin N → CyclicGroup q, f x) / ((q : ℂ) ^ N)

/-- Normalized counting expectation of a real-valued function on `C_q^N`. -/
def cyclicExpectReal {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℝ) : ℝ :=
  (∑ x : Fin N → CyclicGroup q, f x) / ((q : ℝ) ^ N)

lemma cyclicExpect_def {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℂ) :
    cyclicExpect f = (∑ x : Fin N → CyclicGroup q, f x) / ((q : ℂ) ^ N) := by rfl

lemma cyclicExpectReal_def {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℝ) :
    cyclicExpectReal f = (∑ x : Fin N → CyclicGroup q, f x) / ((q : ℝ) ^ N) := by rfl

/-- The uniform supremum norm `‖f‖_∞ = max_{x ∈ C_q^N} ‖f(x)‖`. -/
def cyclicSupNorm {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ‖f x‖)

lemma cyclicSupNorm_def {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℂ) :
    cyclicSupNorm f = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ ‖f x‖) := by rfl

lemma norm_apply_le_cyclicSupNorm {N q : ℕ} [NeZero q]
    (f : (Fin N → CyclicGroup q) → ℂ) (x : Fin N → CyclicGroup q) :
    ‖f x‖ ≤ cyclicSupNorm f :=
  Finset.le_sup' (fun y ↦ ‖f y‖) (Finset.mem_univ x)

lemma cyclicSupNorm_nonneg {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℂ) :
    0 ≤ cyclicSupNorm f :=
  le_trans (norm_nonneg _) (norm_apply_le_cyclicSupNorm f (fun _ ↦ 1))

lemma cyclicSupNorm_eq_zero_iff {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℂ) :
    cyclicSupNorm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext x
    have hx := norm_apply_le_cyclicSupNorm f x
    rw [h] at hx
    exact norm_le_zero_iff.mp hx
  · rintro rfl
    apply le_antisymm _ (cyclicSupNorm_nonneg 0)
    exact Finset.sup'_le _ _ fun x _ ↦ by simp

/-- The normalized `L^p(C_q^N, μ_q^N)` norm for `p > 0`. -/
def cyclicLpNorm {N q : ℕ} [NeZero q] (p : ℝ)
    (f : (Fin N → CyclicGroup q) → ℂ) : ℝ :=
  (cyclicExpectReal (fun x ↦ ‖f x‖ ^ p)) ^ (1 / p)

lemma cyclicLpNorm_def {N q : ℕ} [NeZero q] (p : ℝ) (f : (Fin N → CyclicGroup q) → ℂ) :
    cyclicLpNorm p f = (cyclicExpectReal (fun x ↦ ‖f x‖ ^ p)) ^ (1 / p) := by rfl

/-! ### Characters, orthogonality, Fourier inversion, and Parseval -/

/-- The Fourier character `x ↦ x^α = ∏_{j=1}^N x_j^{α_j}` indexed by `α ∈ (ZMod q)^N`. -/
def cyclicChar {N q : ℕ} (α : Fin N → ZMod q)
    (x : Fin N → CyclicGroup q) : ℂ :=
  ∏ j : Fin N, toComplex (x j) ^ (α j).val

lemma cyclicChar_apply {N q : ℕ} (α : Fin N → ZMod q) (x : Fin N → CyclicGroup q) :
    cyclicChar α x = ∏ j : Fin N, toComplex (x j) ^ (α j).val := by rfl

lemma cyclicChar_def {N q : ℕ} (α : Fin N → ZMod q) (x : Fin N → CyclicGroup q) :
    cyclicChar α x = ∏ j : Fin N, toComplex (x j) ^ (α j).val := by rfl

@[simp]
lemma cyclicChar_zero {N q : ℕ} (x : Fin N → CyclicGroup q) :
    cyclicChar (0 : Fin N → ZMod q) x = 1 := by
  simp [cyclicChar]

@[simp]
lemma norm_cyclicChar {N q : ℕ} [NeZero q] (α : Fin N → ZMod q) (x : Fin N → CyclicGroup q) :
    ‖cyclicChar α x‖ = 1 := by
  simp [cyclicChar]

private lemma toComplex_pow_zmod_val_add {q : ℕ} [NeZero q] (a : CyclicGroup q)
    (u v : ZMod q) :
    toComplex a ^ (u + v).val = toComplex a ^ u.val * toComplex a ^ v.val := by
  have hval : (u + v).val = (u.val + v.val) % q := ZMod.val_add u v
  rw [hval, ← pow_add]
  have hdiv : u.val + v.val = q * ((u.val + v.val) / q) + (u.val + v.val) % q :=
    (Nat.div_add_mod _ _).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, toComplex_pow_card, one_pow, one_mul]

lemma cyclicChar_add {N q : ℕ} [NeZero q] (α β : Fin N → ZMod q) (x : Fin N → CyclicGroup q) :
    cyclicChar (α + β) x = cyclicChar α x * cyclicChar β x := by
  simp only [cyclicChar, Pi.add_apply, toComplex_pow_zmod_val_add, Finset.prod_mul_distrib]

lemma star_cyclicChar {N q : ℕ} [NeZero q] (α : Fin N → ZMod q) (x : Fin N → CyclicGroup q) :
    star (cyclicChar α x) = cyclicChar (-α) x := by
  have hmul : cyclicChar α x * cyclicChar (-α) x = 1 := by
    rw [← cyclicChar_add, add_neg_cancel, cyclicChar_zero]
  have hconj : cyclicChar α x * star (cyclicChar α x) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cyclicChar]
    norm_num
  have hne : cyclicChar α x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hconj
    exact zero_ne_one hconj
  exact mul_left_cancel₀ hne (hconj.trans hmul.symm)

private def primitiveRootCyclic (q : ℕ) [NeZero q] : CyclicGroup q :=
  ⟨Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))) (Complex.exp_ne_zero _), by
    rw [mem_rootsOfUnity]
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← Complex.exp_nat_mul]
    have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hmul : (q : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hqne]
    rw [hmul, Complex.exp_two_pi_mul_I]⟩

private lemma sum_toComplex_pow_eq_ite {q : ℕ} [NeZero q] (u : ZMod q) :
    ∑ a : CyclicGroup q, toComplex a ^ u.val = if u = 0 then (q : ℂ) else 0 := by
  split_ifs with hu
  · subst hu
    simp [card_cyclicGroup]
  · have huval_pos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦ hu ((ZMod.val_eq_zero u).mp h0)
    have huval_lt : u.val < q := ZMod.val_lt u
    let ζ0 : CyclicGroup q := primitiveRootCyclic q
    have hζ0 : toComplex ζ0 = Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) := rfl
    have hpow_ne : toComplex ζ0 ^ u.val ≠ 1 := by
      rw [hζ0, ← Complex.exp_nat_mul]
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk_eq : (u.val : ℂ) = (k : ℂ) * (q : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc (2 : ℂ) * Real.pi * Complex.I * (u.val : ℂ)
            = ((u.val : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ))) * (q : ℂ) := by
              field_simp [hqne]
          _ = ((k : ℂ) * (2 * Real.pi * Complex.I)) * (q : ℂ) := by rw [hk]
          _ = (2 : ℂ) * Real.pi * Complex.I * ((k : ℂ) * (q : ℂ)) := by ring
      have hk_int : (u.val : ℤ) = k * (q : ℤ) := by exact_mod_cast hk_eq
      have hnonneg : (0 : ℤ) ≤ k * (q : ℤ) := by omega
      have hq_int_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
      have hk_nonneg : 0 ≤ k := nonneg_of_mul_nonneg_left hnonneg hq_int_pos
      lift k to ℕ using hk_nonneg
      have hnat : u.val = k * q := by exact_mod_cast hk_int
      rcases eq_or_ne k 0 with rfl | hk0
      · omega
      · have : q ≤ k * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hk0)
        omega
    have hshift : (∑ a : CyclicGroup q, toComplex a ^ u.val) =
        toComplex ζ0 ^ u.val * ∑ a : CyclicGroup q, toComplex a ^ u.val := by
      calc ∑ a : CyclicGroup q, toComplex a ^ u.val
          = ∑ a : CyclicGroup q, toComplex (ζ0 * a) ^ u.val :=
            (Equiv.sum_comp (Equiv.mulLeft ζ0) fun a ↦ toComplex a ^ u.val).symm
        _ = ∑ a : CyclicGroup q, toComplex ζ0 ^ u.val * toComplex a ^ u.val := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [toComplex_mul, mul_pow]
        _ = toComplex ζ0 ^ u.val * ∑ a : CyclicGroup q, toComplex a ^ u.val := by
            rw [← Finset.mul_sum]
    have hzero : (1 - toComplex ζ0 ^ u.val) * ∑ a : CyclicGroup q, toComplex a ^ u.val = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hpow_ne.symm)

theorem cyclicExpect_cyclicChar_eq_ite {N q : ℕ} [NeZero q] (α : Fin N → ZMod q) :
    cyclicExpect (cyclicChar α) = if α = 0 then 1 else 0 := by
  rw [cyclicExpect_def]
  have hprod : (∑ x : Fin N → CyclicGroup q, cyclicChar α x) =
      ∏ j : Fin N, ∑ a : CyclicGroup q, toComplex a ^ (α j).val :=
    (Fintype.prod_sum fun j (a : CyclicGroup q) ↦ toComplex a ^ (α j).val).symm
  rw [hprod]
  simp_rw [sum_toComplex_pow_eq_ite]
  split_ifs with hα
  · subst hα
    simp [NeZero.ne q]
  · have hex : ∃ j : Fin N, α j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hprod0 : (∏ j : Fin N, if α j = 0 then (q : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hprod0, zero_div]

theorem cyclicChar_orthogonality {N q : ℕ} [NeZero q] (α β : Fin N → ZMod q) :
    cyclicExpect (fun x ↦ cyclicChar α x * star (cyclicChar β x)) = if α = β then 1 else 0 := by
  have h1 : (fun x ↦ cyclicChar α x * star (cyclicChar β x)) = cyclicChar (α - β) := by
    ext x
    rw [star_cyclicChar, ← cyclicChar_add, sub_eq_add_neg]
  rw [h1, cyclicExpect_cyclicChar_eq_ite]
  by_cases hαβ : α = β
  · simp [hαβ]
  · have hsub : α - β ≠ 0 := sub_ne_zero.mpr hαβ
    simp [hαβ, hsub]

private lemma sum_cyclicChar_mul_star_eq_ite {N q : ℕ} [NeZero q]
    (x y : Fin N → CyclicGroup q) :
    ∑ α : Fin N → ZMod q, cyclicChar α x * star (cyclicChar α y) =
      if x = y then (q : ℂ) ^ N else 0 := by
  have hterm : ∀ α : Fin N → ZMod q,
      cyclicChar α x * star (cyclicChar α y) =
        ∏ j : Fin N, (toComplex (x j) * toComplex (y j)⁻¹) ^ (α j).val := by
    intro α
    rw [star_cyclicChar, cyclicChar_def, cyclicChar_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hneg : toComplex (y j) ^ ((-α) j).val = toComplex (y j)⁻¹ ^ (α j).val := by
      have h1 : toComplex (y j) ^ (α j + (-α) j).val =
          toComplex (y j) ^ (α j).val * toComplex (y j) ^ ((-α) j).val :=
        toComplex_pow_zmod_val_add (y j) (α j) ((-α) j)
      have hadd0 : α j + (-α) j = 0 := add_neg_cancel (α j)
      rw [hadd0, ZMod.val_zero, pow_zero] at h1
      have h2 : toComplex (y j) ^ (α j).val * toComplex (y j)⁻¹ ^ (α j).val = 1 := by
        rw [← mul_pow, ← toComplex_mul, mul_inv_cancel, toComplex_one, one_pow]
      have hne : toComplex (y j) ^ (α j).val ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        exact zero_ne_one h2
      exact mul_left_cancel₀ hne (h1.symm.trans h2.symm)
    rw [hneg, mul_pow]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j (u : ZMod q) ↦ (toComplex (x j) * toComplex (y j)⁻¹) ^ u.val)]
  have hcoord : ∀ j : Fin N,
      (∑ u : ZMod q, (toComplex (x j) * toComplex (y j)⁻¹) ^ u.val) =
        if x j = y j then (q : ℂ) else 0 := by
    intro j
    split_ifs with hxy
    · rw [hxy, ← toComplex_mul, mul_inv_cancel, toComplex_one]
      simp [ZMod.card]
    · have hmul_ne : toComplex (x j) * toComplex (y j)⁻¹ ≠ 1 := by
        intro h1
        apply hxy
        apply Subtype.ext
        have h1' : ((x j : ℂˣ) * (y j : ℂˣ)⁻¹ : ℂˣ) = 1 :=
          Units.ext (by simpa [toComplex] using h1)
        exact mul_inv_eq_one.mp h1'
      have hpow_q : (toComplex (x j) * toComplex (y j)⁻¹) ^ q = 1 := by
        rw [mul_pow, toComplex_pow_card, toComplex_pow_card, one_mul]
      have hsum_eq : (∑ u : ZMod q, (toComplex (x j) * toComplex (y j)⁻¹) ^ u.val) =
          ∑ k ∈ Finset.range q, (toComplex (x j) * toComplex (y j)⁻¹) ^ k := by
        refine Finset.sum_nbij ZMod.val (fun u _ ↦ Finset.mem_range.mpr (ZMod.val_lt u))
          (fun _ _ _ _ h ↦ ZMod.val_injective q h) ?_ (fun _ _ ↦ rfl)
        intro k hk
        rw [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨(k : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt hk⟩
      rw [hsum_eq]
      have hgeom := mul_geom_sum (toComplex (x j) * toComplex (y j)⁻¹) q
      rw [hpow_q, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hmul_ne)
  simp_rw [hcoord]
  split_ifs with hxy
  · subst hxy
    simp
  · have hex : ∃ j : Fin N, x j ≠ y j := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- The Fourier coefficient `f̂(α) = ∫ f(x) conj(x^α) dμ_q^N(x)` for `α ∈ (ZMod q)^N`. -/
def fourierCoeff {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℂ)
    (α : Fin N → ZMod q) : ℂ :=
  cyclicExpect (fun x ↦ f x * star (cyclicChar α x))

lemma fourierCoeff_def {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℂ)
    (α : Fin N → ZMod q) :
    fourierCoeff f α = cyclicExpect (fun x ↦ f x * star (cyclicChar α x)) := by rfl

theorem fourier_inversion {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℂ)
    (x : Fin N → CyclicGroup q) :
    f x = ∑ α : Fin N → ZMod q, fourierCoeff f α * cyclicChar α x := by
  symm
  have hqne : ((q : ℂ) ^ N) ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr (NeZero.ne q))
  calc ∑ α : Fin N → ZMod q, fourierCoeff f α * cyclicChar α x
      = ∑ α : Fin N → ZMod q,
          (∑ y : Fin N → CyclicGroup q,
            f y * (cyclicChar α x * star (cyclicChar α y))) * ((q : ℂ) ^ N)⁻¹ := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [fourierCoeff_def, cyclicExpect_def, div_eq_mul_inv,
          mul_right_comm _ ((q : ℂ) ^ N)⁻¹ (cyclicChar α x), Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ by ring
    _ = (∑ α : Fin N → ZMod q,
          ∑ y : Fin N → CyclicGroup q, f y * (cyclicChar α x * star (cyclicChar α y))) *
          ((q : ℂ) ^ N)⁻¹ := by
        rw [Finset.sum_mul]
    _ = (∑ y : Fin N → CyclicGroup q,
          f y * ∑ α : Fin N → ZMod q, cyclicChar α x * star (cyclicChar α y)) *
          ((q : ℂ) ^ N)⁻¹ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ = (∑ y : Fin N → CyclicGroup q, f y * if x = y then (q : ℂ) ^ N else 0) *
          ((q : ℂ) ^ N)⁻¹ := by
        simp_rw [sum_cyclicChar_mul_star_eq_ite]
    _ = (f x * (q : ℂ) ^ N) * ((q : ℂ) ^ N)⁻¹ := by
        congr 1
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx
          simp [Ne.symm hyx]
        · intro hx
          exact absurd (Finset.mem_univ x) hx
    _ = f x := mul_inv_cancel_right₀ hqne (f x)

theorem fourierCoeff_linear_comb {N q : ℕ} [NeZero q]
    (c : (Fin N → ZMod q) → ℂ) (α : Fin N → ZMod q) :
    fourierCoeff (fun x ↦ ∑ β : Fin N → ZMod q, c β * cyclicChar β x) α = c α := by
  rw [fourierCoeff_def, cyclicExpect_def, div_eq_mul_inv]
  have hsum : (∑ x : Fin N → CyclicGroup q,
      (∑ β : Fin N → ZMod q, c β * cyclicChar β x) * star (cyclicChar α x)) =
      ∑ β : Fin N → ZMod q, c β * ∑ x : Fin N → CyclicGroup q,
        cyclicChar β x * star (cyclicChar α x) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum, Finset.sum_mul]
  have horth : ∀ β : Fin N → ZMod q,
      c β * (∑ x : Fin N → CyclicGroup q, cyclicChar β x * star (cyclicChar α x)) *
        ((q : ℂ) ^ N)⁻¹ = if β = α then c α else 0 := by
    intro β
    rw [mul_assoc, ← div_eq_mul_inv, ← cyclicExpect_def, cyclicChar_orthogonality]
    split_ifs with hβα
    · subst hβα; ring
    · ring
  simp_rw [horth]
  rw [Finset.sum_ite_eq']
  simp

theorem parseval_cyclic {N q : ℕ} [NeZero q] (f : (Fin N → CyclicGroup q) → ℂ) :
    cyclicExpectReal (fun x ↦ ‖f x‖ ^ 2) = ∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : (cyclicExpectReal (fun x ↦ ‖f x‖ ^ 2) : ℂ) =
      cyclicExpect (fun x ↦ f x * star (f x)) := by
    rw [cyclicExpectReal_def, cyclicExpect_def]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [h1]
  have h2 : ∀ x : Fin N → CyclicGroup q,
      f x * star (f x) =
        ∑ α : Fin N → ZMod q, ∑ β : Fin N → ZMod q,
          fourierCoeff f α * star (fourierCoeff f β) *
            (cyclicChar α x * star (cyclicChar β x)) := by
    intro x
    conv_lhs => rw [fourier_inversion f x]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [star_mul]
    ring
  simp_rw [h2]
  rw [cyclicExpect_def, div_eq_mul_inv, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  have hinner : ∀ β : Fin N → ZMod q,
      (∑ x : Fin N → CyclicGroup q,
        fourierCoeff f α * star (fourierCoeff f β) *
          (cyclicChar α x * star (cyclicChar β x))) * ((q : ℂ) ^ N)⁻¹ =
      if α = β then ((‖fourierCoeff f α‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro β
    rw [← Finset.mul_sum, mul_assoc, ← div_eq_mul_inv, ← cyclicExpect_def,
      cyclicChar_orthogonality]
    split_ifs with hαβ
    · subst hαβ
      rw [mul_one, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · ring
  simp_rw [hinner]
  rw [Finset.sum_ite_eq]
  simp

/-! ### Degree, support, interaction order, and subspaces -/

/-- Total degree `|α| = ∑_{j=1}^N α_j` using representatives in `{0, …, q - 1}`. -/
def totalDegree {N q : ℕ} (α : Fin N → ZMod q) : ℕ :=
  ∑ j : Fin N, (α j).val

lemma totalDegree_def {N q : ℕ} (α : Fin N → ZMod q) :
    totalDegree α = ∑ j : Fin N, (α j).val := by rfl

@[simp]
lemma totalDegree_zero {N q : ℕ} : totalDegree (0 : Fin N → ZMod q) = 0 := by
  simp [totalDegree]

/-- Support `supp(α) = {j ∈ Fin N | α_j ≠ 0}` of a Fourier multi-index. -/
def charSupp {N q : ℕ} (α : Fin N → ZMod q) : Finset (Fin N) :=
  Finset.univ.filter (fun j ↦ α j ≠ 0)

lemma charSupp_def {N q : ℕ} (α : Fin N → ZMod q) :
    charSupp α = Finset.univ.filter (fun j ↦ α j ≠ 0) := by rfl

@[simp]
lemma mem_charSupp {N q : ℕ} {α : Fin N → ZMod q} {j : Fin N} :
    j ∈ charSupp α ↔ α j ≠ 0 := by
  simp [charSupp]

/-- Interaction order `s(α) = |supp(α)|`, counting active coordinates. -/
def interactionOrder {N q : ℕ} (α : Fin N → ZMod q) : ℕ :=
  (charSupp α).card

lemma interactionOrder_def {N q : ℕ} (α : Fin N → ZMod q) :
    interactionOrder α = (charSupp α).card := by rfl

@[simp]
lemma interactionOrder_zero {N q : ℕ} :
    interactionOrder (0 : Fin N → ZMod q) = 0 := by
  simp [interactionOrder, charSupp]

lemma interactionOrder_le_totalDegree {N q : ℕ} (α : Fin N → ZMod q) :
    interactionOrder α ≤ totalDegree α := by
  rw [interactionOrder, charSupp, totalDegree, Finset.card_filter]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hj
  · exact Nat.pos_of_ne_zero fun h0 ↦ hj ((ZMod.val_eq_zero (α j)).mp h0)
  · exact Nat.zero_le _

lemma interactionOrder_le_dim {N q : ℕ} (α : Fin N → ZMod q) :
    interactionOrder α ≤ N := by
  simpa [interactionOrder] using Finset.card_le_univ (charSupp α)

/-- `f : C_q^N → ℂ` has total degree at most `d`. -/
def HasDegreeLE {N q : ℕ} [NeZero q] (d : ℕ) (f : (Fin N → CyclicGroup q) → ℂ) : Prop :=
  ∀ α : Fin N → ZMod q, d < totalDegree α → fourierCoeff f α = 0

lemma HasDegreeLE_def {N q : ℕ} [NeZero q] (d : ℕ) (f : (Fin N → CyclicGroup q) → ℂ) :
    HasDegreeLE d f ↔ ∀ α : Fin N → ZMod q, d < totalDegree α → fourierCoeff f α = 0 :=
  Iff.rfl

/-- `f : C_q^N → ℂ` has interaction order at most `d` (`f ∈ V_{≤ d}(C_q^N)`). -/
def HasInteractionOrderLE {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) : Prop :=
  ∀ α : Fin N → ZMod q, d < interactionOrder α → fourierCoeff f α = 0

lemma HasInteractionOrderLE_def {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) :
    HasInteractionOrderLE d f ↔
      ∀ α : Fin N → ZMod q, d < interactionOrder α → fourierCoeff f α = 0 :=
  Iff.rfl

/-- `f : C_q^N → ℂ` is supported on the exact interaction layer `s(α) = d` (`f ∈ H_{N,q}^{(d)}`). -/
def HasExactInteractionOrder {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) : Prop :=
  ∀ α : Fin N → ZMod q, interactionOrder α ≠ d → fourierCoeff f α = 0

lemma HasExactInteractionOrder_def {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) :
    HasExactInteractionOrder d f ↔
      ∀ α : Fin N → ZMod q, interactionOrder α ≠ d → fourierCoeff f α = 0 :=
  Iff.rfl

lemma HasDegreeLE.hasInteractionOrderLE {N q d : ℕ} [NeZero q]
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasDegreeLE d f) :
    HasInteractionOrderLE d f :=
  fun α hα ↦ hf α (lt_of_lt_of_le hα (interactionOrder_le_totalDegree α))

lemma HasExactInteractionOrder.hasInteractionOrderLE {N q d : ℕ} [NeZero q]
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasExactInteractionOrder d f) :
    HasInteractionOrderLE d f :=
  fun α hα ↦ hf α (Nat.ne_of_gt hα)

/-- The exact interaction layer subspace `V_r(C_q^N) = span {x^α : s(α) = r}`. -/
def interactionLayerSubmodule (N q r : ℕ) [NeZero q] :
    Submodule ℂ ((Fin N → CyclicGroup q) → ℂ) where
  carrier := {f | HasExactInteractionOrder r f}
  zero_mem' α _ := by simp [fourierCoeff, cyclicExpect]
  add_mem' {f g} hf hg α hα := by
    have hf0 : fourierCoeff f α = 0 := hf α hα
    have hg0 : fourierCoeff g α = 0 := hg α hα
    simp only [fourierCoeff_def, cyclicExpect_def, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, add_div] at hf0 hg0 ⊢
    rw [hf0, hg0, add_zero]
  smul_mem' c {f} hf α hα := by
    have hf0 : fourierCoeff f α = 0 := hf α hα
    simp only [fourierCoeff_def, cyclicExpect_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_div_assoc] at hf0 ⊢
    rw [hf0, mul_zero]

/-- The bounded interaction-order subspace `V_{≤ d}(C_q^N)`. -/
def interactionOrderLeSubmodule (N q d : ℕ) [NeZero q] :
    Submodule ℂ ((Fin N → CyclicGroup q) → ℂ) where
  carrier := {f | HasInteractionOrderLE d f}
  zero_mem' α _ := by simp [fourierCoeff, cyclicExpect]
  add_mem' {f g} hf hg α hα := by
    have hf0 : fourierCoeff f α = 0 := hf α hα
    have hg0 : fourierCoeff g α = 0 := hg α hα
    simp only [fourierCoeff_def, cyclicExpect_def, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, add_div] at hf0 hg0 ⊢
    rw [hf0, hg0, add_zero]
  smul_mem' c {f} hf α hα := by
    have hf0 : fourierCoeff f α = 0 := hf α hα
    simp only [fourierCoeff_def, cyclicExpect_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_div_assoc] at hf0 ⊢
    rw [hf0, mul_zero]

/-- Orthogonal projection `f_r` onto the `r`th interaction layer `V_r(C_q^N)`. -/
def interactionLayerProj {N q : ℕ} [NeZero q] (r : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) (x : Fin N → CyclicGroup q) : ℂ :=
  ∑ α : Fin N → ZMod q, (if interactionOrder α = r then fourierCoeff f α else 0) * cyclicChar α x

lemma fourierCoeff_interactionLayerProj {N q : ℕ} [NeZero q] (r : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) (α : Fin N → ZMod q) :
    fourierCoeff (interactionLayerProj r f) α =
      if interactionOrder α = r then fourierCoeff f α else 0 :=
  fourierCoeff_linear_comb (fun β ↦ if interactionOrder β = r then fourierCoeff f β else 0) α

lemma hasExactInteractionOrder_interactionLayerProj {N q : ℕ} [NeZero q] (r : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) :
    HasExactInteractionOrder r (interactionLayerProj r f) := by
  intro α hα
  rw [fourierCoeff_interactionLayerProj]
  simp [hα]

/-- Interaction-order layer decomposition `f = ∑_{r=0}^d f_r` for `f ∈ V_{≤ d}(C_q^N)`
(`\label{eq:Vr-cyclic}`). -/
theorem sum_interactionLayerProj_eq {N q d : ℕ} [NeZero q]
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE d f)
    (x : Fin N → CyclicGroup q) :
    ∑ r ∈ Finset.range (d + 1), interactionLayerProj r f x = f x := by
  simp only [interactionLayerProj]
  rw [Finset.sum_comm, fourier_inversion f x]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  by_cases hα : interactionOrder α ≤ d
  · rw [Finset.sum_eq_single (interactionOrder α)]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · intro hnotmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hα)) hnotmem
  · rw [hf α (Nat.lt_of_not_le hα), Finset.sum_eq_zero]
    intro r hr
    have hr_le : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp [show interactionOrder α ≠ r by omega]

/-- Orthogonal Parseval decomposition across interaction layers:
`‖f‖_2^2 = ∑_{r=0}^d ‖f_r‖_2^2` for `f ∈ V_{≤ d}(C_q^N)`. -/
theorem parseval_interactionLayerProj {N q d : ℕ} [NeZero q]
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE d f) :
    cyclicExpectReal (fun x ↦ ‖f x‖ ^ 2) =
      ∑ r ∈ Finset.range (d + 1),
        cyclicExpectReal (fun x ↦ ‖interactionLayerProj r f x‖ ^ 2) := by
  rw [parseval_cyclic]
  simp_rw [parseval_cyclic (interactionLayerProj _ f), fourierCoeff_interactionLayerProj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : interactionOrder α ≤ d
  · symm
    rw [Finset.sum_eq_single (interactionOrder α)]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · intro hnotmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hα)) hnotmem
  · rw [hf α (Nat.lt_of_not_le hα)]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_le : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp [show interactionOrder α ≠ r by omega]

/-! ### Bohnenblust--Hille exponents, constants, and optimal constants -/

/-- The Bohnenblust--Hille exponent `p_r = 2r / (r + 1)`. -/
def bhExponent (r : ℕ) : ℝ := (2 * (r : ℝ)) / ((r : ℝ) + 1)

lemma bhExponent_def (r : ℕ) : bhExponent r = (2 * (r : ℝ)) / ((r : ℝ) + 1) := by rfl

@[simp]
lemma bhExponent_zero : bhExponent 0 = 0 := by norm_num [bhExponent]

@[simp]
lemma bhExponent_one : bhExponent 1 = 1 := by norm_num [bhExponent]

lemma bhExponent_pos {r : ℕ} (hr : 1 ≤ r) : 0 < bhExponent r := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  rw [bhExponent_def]
  positivity

lemma bhExponent_ge_one {r : ℕ} (hr : 1 ≤ r) : 1 ≤ bhExponent r := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  rw [bhExponent_def, le_div_iff₀ (by linarith)]
  linarith

lemma bhExponent_lt_two (r : ℕ) : bhExponent r < 2 := by
  have hr' : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [bhExponent_def, div_lt_iff₀ (by linarith)]
  linarith

/-- The Potts hypercontractive exponent `γ_2 = 1/2`, `γ_q = q log(q - 1) / (4(q - 2))` (`q ≥ 3`). -/
def pottsExp (q : ℕ) : ℝ :=
  if q ≤ 2 then 1 / 2 else ((q : ℝ) * Real.log ((q : ℝ) - 1)) / (4 * ((q : ℝ) - 2))

lemma pottsExp_def (q : ℕ) :
    pottsExp q =
      if q ≤ 2 then 1 / 2 else ((q : ℝ) * Real.log ((q : ℝ) - 1)) / (4 * ((q : ℝ) - 2)) := by
  rfl

@[simp]
lemma pottsExp_two : pottsExp 2 = 1 / 2 := by simp [pottsExp]

lemma pottsExp_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    pottsExp q = ((q : ℝ) * Real.log ((q : ℝ) - 1)) / (4 * ((q : ℝ) - 2)) := by
  simp [pottsExp, show ¬ q ≤ 2 by omega]

lemma pottsExp_pos {q : ℕ} (hq : 2 ≤ q) : 0 < pottsExp q := by
  rcases eq_or_lt_of_le hq with rfl | hq3
  · norm_num [pottsExp_two]
  · rw [pottsExp_of_three_le hq3]
    have hq' : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq3
    have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
    have hlog : 0 < Real.log ((q : ℝ) - 1) := Real.log_pos (by linarith)
    positivity

/-- The subexponential constant `c_q = 2√(2γ_q)`. -/
def subexpConst (q : ℕ) : ℝ := 2 * Real.sqrt (2 * pottsExp q)

lemma subexpConst_def (q : ℕ) : subexpConst q = 2 * Real.sqrt (2 * pottsExp q) := by rfl

@[simp]
lemma subexpConst_two : subexpConst 2 = 2 := by
  rw [subexpConst_def, pottsExp_two]
  norm_num

lemma subexpConst_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    subexpConst q = Real.sqrt (2 * (q : ℝ) * Real.log ((q : ℝ) - 1) / ((q : ℝ) - 2)) := by
  rw [subexpConst_def, pottsExp_of_three_le hq]
  have hq' : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hlog : 0 ≤ Real.log ((q : ℝ) - 1) := (Real.log_pos (by linarith)).le
  have hq2 : (q : ℝ) - 2 ≠ 0 := by linarith
  have h1 : 2 * (((q : ℝ) * Real.log ((q : ℝ) - 1)) / (4 * ((q : ℝ) - 2))) =
      (2 * (q : ℝ) * Real.log ((q : ℝ) - 1) / ((q : ℝ) - 2)) / 4 := by
    field_simp [hq2]
  have hpos : 0 ≤ 2 * (q : ℝ) * Real.log ((q : ℝ) - 1) / ((q : ℝ) - 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hlog) (by linarith)
  rw [h1, Real.sqrt_div hpos]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  field_simp [h2ne]

/-- The `ℓ_p` norm of the Fourier coefficients `(∑_α |f̂(α)|^p)^{1/p}`. -/
def fourierLpNorm {N q : ℕ} [NeZero q] (p : ℝ)
    (f : (Fin N → CyclicGroup q) → ℂ) : ℝ :=
  (∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ ^ p) ^ (1 / p)

lemma fourierLpNorm_def {N q : ℕ} [NeZero q] (p : ℝ) (f : (Fin N → CyclicGroup q) → ℂ) :
    fourierLpNorm p f = (∑ α : Fin N → ZMod q, ‖fourierCoeff f α‖ ^ p) ^ (1 / p) := by rfl

lemma fourierLpNorm_nonneg {N q : ℕ} [NeZero q] (p : ℝ) (f : (Fin N → CyclicGroup q) → ℂ) :
    0 ≤ fourierLpNorm p f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Set of achievable Bohnenblust--Hille ratios for total degree at most `d`. -/
def bhDegRatios (d q : ℕ) [NeZero q] : Set ℝ :=
  {C : ℝ | ∃ (N : ℕ) (f : (Fin N → CyclicGroup q) → ℂ),
    1 ≤ N ∧ f ≠ 0 ∧ HasDegreeLE d f ∧ C = fourierLpNorm (bhExponent d) f / cyclicSupNorm f}

/-- Set of achievable Bohnenblust--Hille ratios for interaction order at most `d`. -/
def bhIntRatios (d q : ℕ) [NeZero q] : Set ℝ :=
  {C : ℝ | ∃ (N : ℕ) (f : (Fin N → CyclicGroup q) → ℂ),
    1 ≤ N ∧ f ≠ 0 ∧ HasInteractionOrderLE d f ∧
      C = fourierLpNorm (bhExponent d) f / cyclicSupNorm f}

/-- The optimal total-degree Bohnenblust--Hille constant `BH^{deg}_{d,q}`. -/
def bhDeg (d q : ℕ) [NeZero q] : ℝ := sSup (bhDegRatios d q)

/-- The optimal interaction-order Bohnenblust--Hille constant `BH^{int}_{d,q}`. -/
def bhInt (d q : ℕ) [NeZero q] : ℝ := sSup (bhIntRatios d q)

lemma bhDeg_def (d q : ℕ) [NeZero q] : bhDeg d q = sSup (bhDegRatios d q) := by rfl

lemma bhInt_def (d q : ℕ) [NeZero q] : bhInt d q = sSup (bhIntRatios d q) := by rfl

lemma mem_bhDegRatios_iff {d q : ℕ} [NeZero q] {C : ℝ} :
    C ∈ bhDegRatios d q ↔
      ∃ (N : ℕ) (f : (Fin N → CyclicGroup q) → ℂ),
        1 ≤ N ∧ f ≠ 0 ∧ HasDegreeLE d f ∧
          C = fourierLpNorm (bhExponent d) f / cyclicSupNorm f :=
  Iff.rfl

lemma mem_bhIntRatios_iff {d q : ℕ} [NeZero q] {C : ℝ} :
    C ∈ bhIntRatios d q ↔
      ∃ (N : ℕ) (f : (Fin N → CyclicGroup q) → ℂ),
        1 ≤ N ∧ f ≠ 0 ∧ HasInteractionOrderLE d f ∧
          C = fourierLpNorm (bhExponent d) f / cyclicSupNorm f :=
  Iff.rfl

lemma one_mem_bhDegRatios {d q : ℕ} (hd : 1 ≤ d) [NeZero q] : (1 : ℝ) ∈ bhDegRatios d q := by
  let f₀ : (Fin 1 → CyclicGroup q) → ℂ := fun _ ↦ 1
  refine ⟨1, f₀, le_rfl, ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 (fun _ ↦ 1)
    simp [f₀] at this
  · intro α hα
    rw [fourierCoeff_def, cyclicExpect_def]
    have hα0 : α ≠ 0 := by
      rintro rfl
      simp [totalDegree] at hα
    have h1 := cyclicExpect_cyclicChar_eq_ite (-α)
    have hneg0 : -α ≠ 0 := neg_ne_zero.mpr hα0
    rw [cyclicExpect_def] at h1
    simp only [hneg0, ↓reduceIte] at h1
    have hsum : (∑ x : Fin 1 → CyclicGroup q, f₀ x * star (cyclicChar α x)) = 0 := by
      simp_rw [f₀, one_mul, star_cyclicChar]
      exact (div_eq_zero_iff.mp h1).resolve_right
        (pow_ne_zero 1 (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    rw [hsum, zero_div]
  · have hsup : cyclicSupNorm f₀ = 1 := by
      simp [cyclicSupNorm, f₀]
    have hf₀ : f₀ = cyclicChar 0 := by
      ext x; simp [f₀]
    have hcoeff : ∀ α : Fin 1 → ZMod q,
        fourierCoeff f₀ α = if α = 0 then 1 else 0 := by
      intro α
      rw [fourierCoeff_def, hf₀, cyclicChar_orthogonality]
      by_cases hα : α = 0
      · simp [hα]
      · simp [hα, Ne.symm hα]
    rw [hsup, div_one, fourierLpNorm_def]
    have hp_ne : bhExponent d ≠ 0 := (bhExponent_pos hd).ne'
    have hsum : (∑ α : Fin 1 → ZMod q, ‖fourierCoeff f₀ α‖ ^ bhExponent d) = 1 := by
      simp_rw [hcoeff]
      have hite : ∀ α : Fin 1 → ZMod q,
          ‖if α = (0 : Fin 1 → ZMod q) then (1 : ℂ) else 0‖ ^ bhExponent d =
            if α = 0 then 1 else 0 := by
        intro α
        split_ifs
        · simp
        · simp [Real.zero_rpow hp_ne]
      simp_rw [hite]
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum, Real.one_rpow]

lemma one_mem_bhIntRatios {d q : ℕ} (hd : 1 ≤ d) [NeZero q] : (1 : ℝ) ∈ bhIntRatios d q := by
  obtain ⟨N, f, hN, hf, hdeg, hC⟩ := one_mem_bhDegRatios (q := q) hd
  exact ⟨N, f, hN, hf, hdeg.hasInteractionOrderLE, hC⟩

lemma bhDegRatios_subset_bhIntRatios (d q : ℕ) [NeZero q] :
    bhDegRatios d q ⊆ bhIntRatios d q := by
  rintro C ⟨N, f, hN, hf, hdeg, rfl⟩
  exact ⟨N, f, hN, hf, hdeg.hasInteractionOrderLE, rfl⟩

lemma bhDeg_le_bhInt_of_bddAbove {d q : ℕ} (hd : 1 ≤ d) [NeZero q]
    (hbdd : BddAbove (bhIntRatios d q)) :
    bhDeg d q ≤ bhInt d q :=
  csSup_le_csSup hbdd ⟨1, one_mem_bhDegRatios hd⟩ (bhDegRatios_subset_bhIntRatios d q)

lemma fourierLpNorm_le_bhInt_mul {N q d : ℕ} (hd : 1 ≤ d) [NeZero q] (hN : 1 ≤ N)
    (hbdd : BddAbove (bhIntRatios d q)) {f : (Fin N → CyclicGroup q) → ℂ}
    (hf : HasInteractionOrderLE d f) :
    fourierLpNorm (bhExponent d) f ≤ bhInt d q * cyclicSupNorm f := by
  by_cases hf0 : f = 0
  · subst hf0
    have hp_ne : bhExponent d ≠ 0 := (bhExponent_pos hd).ne'
    have hnorm0 : fourierLpNorm (bhExponent d) (0 : (Fin N → CyclicGroup q) → ℂ) = 0 := by
      simp [fourierLpNorm, fourierCoeff, cyclicExpect, Real.zero_rpow hp_ne,
        Real.zero_rpow (inv_ne_zero hp_ne)]
    rw [hnorm0, (cyclicSupNorm_eq_zero_iff (0 : (Fin N → CyclicGroup q) → ℂ)).mpr rfl, mul_zero]
  · have hsup_pos : 0 < cyclicSupNorm f :=
      lt_of_le_of_ne (cyclicSupNorm_nonneg f)
        (Ne.symm (mt (cyclicSupNorm_eq_zero_iff f).mp hf0))
    have hmem : fourierLpNorm (bhExponent d) f / cyclicSupNorm f ∈ bhIntRatios d q :=
      ⟨N, f, hN, hf0, hf, rfl⟩
    exact (div_le_iff₀ hsup_pos).mp (le_csSup hbdd hmem)

/-! ### Homogenization and symmetric multilinear form -/

/-- The decorated index set `D_{q,N} = {0} ∪ ({1,…,N} × {1,…,q-1})`. -/
abbrev DecoratedSymbol (N q : ℕ) := Option (Fin N × Fin (q - 1))

/-- Coordinate embedding `ζ : C_q^N → ℂ^{D_{q,N}}` with `ζ(x)_0 = 1` and `ζ(x)_{(j,u)} = x_j^u`. -/
def cyclicEmbed {N q : ℕ} (x : Fin N → CyclicGroup q) :
    DecoratedSymbol N q → ℂ
  | none => 1
  | some (j, u) => toComplex (x j) ^ (u.val + 1)

@[simp]
lemma cyclicEmbed_none {N q : ℕ} (x : Fin N → CyclicGroup q) :
    cyclicEmbed x none = 1 := by rfl

@[simp]
lemma cyclicEmbed_some {N q : ℕ} (x : Fin N → CyclicGroup q)
    (j : Fin N) (u : Fin (q - 1)) :
    cyclicEmbed x (some (j, u)) = toComplex (x j) ^ (u.val + 1) := by rfl

/-- Map a nonzero residue `a ∈ ZMod q` (`a ≠ 0`) to its representative in `Fin (q - 1)`. -/
def nonZeroResidue {q : ℕ} [NeZero q] (a : ZMod q) (ha : a ≠ 0) : Fin (q - 1) :=
  ⟨a.val - 1, by
    have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0)
    have hlt : a.val < q := ZMod.val_lt a
    omega⟩

lemma nonZeroResidue_def {q : ℕ} [NeZero q] (a : ZMod q) (ha : a ≠ 0) :
    (nonZeroResidue a ha).val = a.val - 1 := by rfl

@[simp]
lemma val_nonZeroResidue_add_one {q : ℕ} [NeZero q] (a : ZMod q) (ha : a ≠ 0) :
    (nonZeroResidue a ha).val + 1 = a.val := by
  have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0)
  simp only [nonZeroResidue]
  omega

/-- The `d`-homogeneous polynomial `P_f : ℂ^{D_{q,N}} → ℂ` lifting `f ∈ V_{≤ d}(C_q^N)`. -/
def homogPoly {N q : ℕ} [NeZero q] (d : ℕ) (f : (Fin N → CyclicGroup q) → ℂ)
    (z : DecoratedSymbol N q → ℂ) : ℂ :=
  ∑ α : Fin N → ZMod q,
    if interactionOrder α ≤ d then
      fourierCoeff f α * (z none) ^ (d - interactionOrder α) *
        ∏ j ∈ (charSupp α).attach,
          z (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2)))
    else 0

lemma homogPoly_def {N q : ℕ} [NeZero q] (d : ℕ) (f : (Fin N → CyclicGroup q) → ℂ)
    (z : DecoratedSymbol N q → ℂ) :
    homogPoly d f z =
      ∑ α : Fin N → ZMod q,
        if interactionOrder α ≤ d then
          fourierCoeff f α * (z none) ^ (d - interactionOrder α) *
            ∏ j ∈ (charSupp α).attach,
              z (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2)))
        else 0 := by rfl

theorem homogPoly_cyclicEmbed {N q d : ℕ} [NeZero q]
    {f : (Fin N → CyclicGroup q) → ℂ} (hf : HasInteractionOrderLE d f)
    (x : Fin N → CyclicGroup q) :
    homogPoly d f (cyclicEmbed x) = f x := by
  rw [homogPoly, fourier_inversion f x]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : interactionOrder α ≤ d
  · simp only [hα, ↓reduceIte, cyclicEmbed_none, one_pow, mul_one]
    congr 1
    have hprod : (∏ j ∈ (charSupp α).attach,
        cyclicEmbed x (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2)))) =
        ∏ j ∈ charSupp α, toComplex (x j) ^ (α j).val := by
      rw [← Finset.prod_attach (charSupp α) (fun j ↦ toComplex (x j) ^ (α j).val)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [cyclicEmbed_some, val_nonZeroResidue_add_one]
    rw [hprod, cyclicChar_def]
    refine Finset.prod_subset (Finset.filter_subset _ Finset.univ) fun j _ hjnot ↦ ?_
    simp only [charSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjnot
    rw [hjnot, ZMod.val_zero, pow_zero]
  · simp [hα, hf α (Nat.lt_of_not_le hα)]

/-- Canonical nondecreasing ordered `d`-tuple representing a Fourier index `α` with `s(α) ≤ d`. -/
def canonTuple {N q : ℕ} [NeZero q] (d : ℕ) (α : Fin N → ZMod q)
    (hα : interactionOrder α ≤ d) (r : Fin d) : DecoratedSymbol N q :=
  if hr : r.val < d - interactionOrder α then
    none
  else
    let k := interactionOrder α
    have hk : r.val - (d - k) < k := by omega
    let j := (charSupp α).orderIsoOfFin rfl ⟨r.val - (d - k), hk⟩
    some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))

@[simp]
lemma canonTuple_of_lt {N q d : ℕ} [NeZero q] (α : Fin N → ZMod q)
    (hα : interactionOrder α ≤ d) {r : Fin d} (hr : r.val < d - interactionOrder α) :
    canonTuple d α hα r = none :=
  dite_eq_left hr

lemma canonTuple_of_ge {N q d : ℕ} [NeZero q] (α : Fin N → ZMod q)
    (hα : interactionOrder α ≤ d) {r : Fin d} (hr : ¬ r.val < d - interactionOrder α) :
    canonTuple d α hα r =
      let k := interactionOrder α
      let hk : r.val - (d - k) < (charSupp α).card := by
        rw [← interactionOrder_def]; omega
      let j := (charSupp α).orderIsoOfFin rfl ⟨r.val - (d - k), hk⟩
      some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2)) :=
  dite_eq_right hr

private def symmMultilinearFormFun {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) (Z : Fin d → DecoratedSymbol N q → ℂ) : ℂ :=
  ∑ α : Fin N → ZMod q,
    if hα : interactionOrder α ≤ d then
      fourierCoeff f α * ((Nat.factorial d : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin d), ∏ r : Fin d, Z r (canonTuple d α hα (σ r)))
    else 0

private lemma symmMultilinearFormFun_update_add {N q : ℕ} [NeZero q] (d : ℕ)
    [DecidableEq (Fin d)] (f : (Fin N → CyclicGroup q) → ℂ)
    (Z : Fin d → DecoratedSymbol N q → ℂ)
    (i : Fin d) (u v : DecoratedSymbol N q → ℂ) :
    symmMultilinearFormFun d f (Function.update Z i (u + v)) =
      symmMultilinearFormFun d f (Function.update Z i u) +
        symmMultilinearFormFun d f (Function.update Z i v) := by
  simp only [symmMultilinearFormFun, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs with hα
  · simp only [← mul_add, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, Pi.add_apply, add_mul]
    have hrest : ∀ (W : Fin d → DecoratedSymbol N q → ℂ) (w : DecoratedSymbol N q → ℂ),
        (∏ r ∈ Finset.univ.erase i, Function.update W i w r (canonTuple d α hα (σ r))) =
          ∏ r ∈ Finset.univ.erase i, W r (canonTuple d α hα (σ r)) := by
      intro W w
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [hrest Z (u + v), hrest Z u, hrest Z v]
  · ring

private lemma symmMultilinearFormFun_update_smul {N q : ℕ} [NeZero q] (d : ℕ)
    [DecidableEq (Fin d)] (f : (Fin N → CyclicGroup q) → ℂ)
    (Z : Fin d → DecoratedSymbol N q → ℂ)
    (i : Fin d) (c : ℂ) (u : DecoratedSymbol N q → ℂ) :
    symmMultilinearFormFun d f (Function.update Z i (c • u)) =
      c * symmMultilinearFormFun d f (Function.update Z i u) := by
  simp only [symmMultilinearFormFun]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs with hα
  · rw [mul_left_comm c (fourierCoeff f α), mul_left_comm c ((Nat.factorial d : ℂ)⁻¹),
      Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (M := ℂ) rfl fun (σ : Equiv.Perm (Fin d)) _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, mul_assoc]
    refine congrArg (fun p : ℂ ↦ (Nat.factorial d : ℂ)⁻¹ *
      (c * (u (canonTuple d α hα (σ i)) * p))) ?_
    refine Finset.prod_congr (M := ℂ) rfl fun x hx ↦ ?_
    have hxi : x ≠ i := Finset.ne_of_mem_erase hx
    rw [Function.update_of_ne hxi, Function.update_of_ne hxi]
  · ring

/-- The symmetric `d`-linear form `L_f : (ℂ^{D_{q,N}})^d → ℂ` associated with `P_f`. -/
def symmMultilinearForm {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin d ↦ DecoratedSymbol N q → ℂ) ℂ where
  toFun := symmMultilinearFormFun d f
  map_update_add' := @fun _ Z i u v ↦ symmMultilinearFormFun_update_add d f Z i u v
  map_update_smul' := @fun _ Z i c u ↦ by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact symmMultilinearFormFun_update_smul d f Z i c u

lemma symmMultilinearForm_apply {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) (Z : Fin d → DecoratedSymbol N q → ℂ) :
    symmMultilinearForm d f Z =
      ∑ α : Fin N → ZMod q,
        if hα : interactionOrder α ≤ d then
          fourierCoeff f α * ((Nat.factorial d : ℂ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin d), ∏ r : Fin d, Z r (canonTuple d α hα (σ r)))
        else 0 := by
  simp only [symmMultilinearForm, MultilinearMap.coe_mk, symmMultilinearFormFun]

theorem symmMultilinearForm_symm {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ)
    (Z : Fin d → DecoratedSymbol N q → ℂ) (τ : Equiv.Perm (Fin d)) :
    symmMultilinearForm d f (fun r ↦ Z (τ r)) = symmMultilinearForm d f Z := by
  simp only [symmMultilinearForm, MultilinearMap.coe_mk, symmMultilinearFormFun]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs with hα
  · congr 2
    have hperm : ∀ σ : Equiv.Perm (Fin d),
        (∏ r : Fin d, Z (τ r) (canonTuple d α hα (σ r))) =
          ∏ r : Fin d, Z r (canonTuple d α hα ((σ * τ⁻¹) r)) := by
      intro σ
      have hcomp := Equiv.prod_comp τ
        (fun r ↦ Z r (canonTuple d α hα ((σ * τ⁻¹) r)))
      simpa [Equiv.Perm.mul_apply] using hcomp
    simp_rw [hperm]
    exact Equiv.sum_comp (Equiv.mulRight τ⁻¹)
      fun σ ↦ ∏ r : Fin d, Z r (canonTuple d α hα (σ r))
  · rfl

private lemma prod_canonTuple_eq {N q d : ℕ} [NeZero q] (α : Fin N → ZMod q)
    (hα : interactionOrder α ≤ d) (z : DecoratedSymbol N q → ℂ) :
    (∏ r : Fin d, z (canonTuple d α hα r)) =
      (z none) ^ (d - interactionOrder α) *
        ∏ j ∈ (charSupp α).attach,
          z (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))) := by
  let k := interactionOrder α
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin d ↦ r.val < d - k)]
  congr 1
  · have h1 : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < d - k),
        z (canonTuple d α hα r)) =
        ∏ _r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < d - k), z none := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_filter] at hr
      simp [canonTuple, k, hr.2]
    rw [h1, Finset.prod_const]
    congr 1
    trans (Finset.range (d - k)).card
    · refine Finset.card_nbij (fun r ↦ r.val) ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_filter] at hr
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hr.2)
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro m hm
        rw [Finset.mem_coe, Finset.mem_range] at hm
        refine ⟨⟨m, by omega⟩, Finset.mem_coe.mpr ?_, rfl⟩
        simp [hm]
    · exact Finset.card_range _
  · let eTail : {r : Fin d // ¬ r.val < d - k} ≃ Fin k :=
      { toFun := fun r ↦ ⟨r.1.val - (d - k), by have := r.1.isLt; have := r.2; omega⟩
        invFun := fun m ↦ ⟨⟨(d - k) + m.val, by have := m.isLt; omega⟩, by simp⟩
        left_inv := fun r ↦ by
          ext; dsimp; have := r.2; omega
        right_inv := fun m ↦ by
          ext; dsimp; omega }
    have hattach : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ ¬ r.val < d - k),
        z (canonTuple d α hα r)) =
        ∏ r : {r : Fin d // ¬ r.val < d - k}, z (canonTuple d α hα r.1) :=
      Finset.prod_subtype (Finset.univ.filter (fun r : Fin d ↦ ¬ r.val < d - k))
        (fun r ↦ by simp) (fun r ↦ z (canonTuple d α hα r))
    rw [hattach]
    have hbij := Equiv.prod_comp eTail (fun m : Fin k ↦
      let j := (charSupp α).orderIsoOfFin rfl m
      z (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))))
    have hleft : (∏ r : {r : Fin d // ¬ r.val < d - k}, z (canonTuple d α hα r.1)) =
        ∏ m : Fin k,
          let j := (charSupp α).orderIsoOfFin rfl m
          z (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))) := by
      rw [← hbij]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [canonTuple, k, r.2, dite_false, eTail]
      rfl
    rw [hleft]
    let eEmb : Fin k ≃ {x // x ∈ charSupp α} :=
      ((charSupp α).orderIsoOfFin rfl).toEquiv
    exact Equiv.prod_comp eEmb (fun j : {x // x ∈ charSupp α} ↦
      z (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))))

theorem symmMultilinearForm_diag {N q : ℕ} [NeZero q] (d : ℕ)
    (f : (Fin N → CyclicGroup q) → ℂ) (z : DecoratedSymbol N q → ℂ) :
    symmMultilinearForm d f (fun _ ↦ z) = homogPoly d f z := by
  simp only [symmMultilinearForm, MultilinearMap.coe_mk, symmMultilinearFormFun, homogPoly]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs with hα
  · have hprod : ∀ σ : Equiv.Perm (Fin d),
        (∏ r : Fin d, z (canonTuple d α hα (σ r))) =
          (z none) ^ (d - interactionOrder α) *
            ∏ j ∈ (charSupp α).attach,
              z (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2))) := by
      intro σ
      rw [Equiv.prod_comp σ (fun r ↦ z (canonTuple d α hα r)), prod_canonTuple_eq]
    simp_rw [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hfac : (Nat.factorial d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    set P := ∏ j ∈ (charSupp α).attach,
      z (some (j.1, nonZeroResidue (α j.1) (mem_charSupp.mp j.2)))
    calc fourierCoeff f α *
          ((Nat.factorial d : ℂ)⁻¹ *
            ((Nat.factorial d : ℂ) * ((z none) ^ (d - interactionOrder α) * P)))
        = fourierCoeff f α *
            (((Nat.factorial d : ℂ)⁻¹ * (Nat.factorial d : ℂ)) *
              ((z none) ^ (d - interactionOrder α) * P)) := by ring
      _ = fourierCoeff f α * (z none) ^ (d - interactionOrder α) * P := by
        rw [inv_mul_cancel₀ hfac, one_mul, mul_assoc]
  · rfl

end

end

end Papers.arxiv_2608_05366
