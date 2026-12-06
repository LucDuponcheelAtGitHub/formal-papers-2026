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

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Papers.arxiv_2611_11397.Defs
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.FiniteOrder
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import Mathlib.Algebra.DirectSum.LinearMap
import TauCeti.LinearAlgebra.End.FiniteOrder

/-!
# Examples and Counterexamples for the Difference Inverse Problem

This module formalizes Section 4 of Ruyong Feng's *Inverse problem in difference Galois theory*:
- **§4.1**: Realization of $\mathrm{SL}_2$ with a single finite singularity
  $\mathcal{P}(A) = \{0\}$;
- **§4.2**: Realization of $\mathbb{G}_m = \mathrm{GL}_1$ via $A(x) = 1 + t^2 / x^2$ ($t^3 = 2$);
- **§4.3**: Realization of the nonsplit normalizer $N_{\mathrm{SL}_2}(T) = T \cup hT$;
- **§4.4**: Explicit quotient-algebra Picard--Vessiot ring $R = K[t]/(t^m - 1)$ for a finite
  cyclic group $\langle h \rangle$;
- **§4.5–4.7**: Counterexamples showing necessity of the arithmetic singularity condition, the
  poles of $A^{-1}$, semisimplicity of $A(\infty)$, and vanishing of the $x^{-1}$ jet at $\infty$;
- **§4.8**: Lemma 4.1 on integer resonances of scalar coboundaries $\sigma(f)/f$ and constantness
  of rational gauges between rigid systems and constant semisimple systems.
-/

namespace Papers.arxiv_2611_11397

public section

universe u

open CategoryTheory WithConv

/-! ### Shared Auxiliary Lemmas for Singularities, Local Evaluation, and Orders -/

lemma ratFunc_X_ne_zero (C : Type*) [Field C] : (RatFunc.X : RatFunc C) ≠ 0 := by
  intro h
  have h1 := congrArg RatFunc.intDegree h
  simp [RatFunc.intDegree_X, RatFunc.intDegree_zero] at h1

private lemma hasNoPoleAt_inv_X_pow {C : Type*} [Field C] {s : C} (hs : s ≠ 0) (k : ℕ) :
    HasNoPoleAt s ((RatFunc.X : RatFunc C) ^ k)⁻¹ := by
  rw [inv_eq_one_div, ← map_one (algebraMap (Polynomial C) (RatFunc C)),
    ← RatFunc.algebraMap_X, ← map_pow]
  refine hasNoPoleAt_div 1 (Polynomial.X ^ k) ?_
  simpa using pow_ne_zero k hs

private lemma hasNoPoleAt_C_div_X_pow {C : Type*} [Field C] {s : C} (hs : s ≠ 0) (c : C)
    (k : ℕ) : HasNoPoleAt s (RatFunc.C c / RatFunc.X ^ k) := by
  rw [div_eq_mul_inv]
  exact hasNoPoleAt_mul (hasNoPoleAt_C s c) (hasNoPoleAt_inv_X_pow hs k)

private lemma hasNoPoleAt_X {C : Type*} [Field C] (s : C) :
    HasNoPoleAt s (RatFunc.X : RatFunc C) := by
  rw [← RatFunc.algebraMap_X]
  exact hasNoPoleAt_algebraMap s Polynomial.X

private lemma hasNoPoleAt_inv_poly {C : Type*} [Field C] {s : C} (q : Polynomial C)
    (hq : q.eval s ≠ 0) :
    HasNoPoleAt s (algebraMap (Polynomial C) (RatFunc C) q)⁻¹ := by
  rw [inv_eq_one_div, ← map_one (algebraMap (Polynomial C) (RatFunc C))]
  exact hasNoPoleAt_div 1 q hq

lemma intDegree_C_mul_X_pow_inv {C : Type*} [Field C] {c : C} (hc : c ≠ 0) (k : ℕ) :
    (RatFunc.C c / (RatFunc.X : RatFunc C) ^ k).intDegree = -(k : ℤ) := by
  have hXk : (RatFunc.X : RatFunc C) ^ k ≠ 0 := pow_ne_zero k (ratFunc_X_ne_zero C)
  have hCc : (RatFunc.C c : RatFunc C) ≠ 0 := fun h0 ↦ hc (RatFunc.C_injective (by simpa using h0))
  rw [RatFunc.intDegree_div hCc hXk, RatFunc.intDegree_C]
  have hX : ((RatFunc.X : RatFunc C) ^ k).intDegree = (k : ℤ) := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial,
      Polynomial.natDegree_X_pow]
  omega

/-- If all entries of `A` and `A⁻¹` lie in `localRingAt C s`, then evaluating `A` in `GLₙ(C(x))`
and projecting `C(x) ⊇ 𝒪_s → C` sends `f ∈ coeffGroupHopfIdeal A` to `0` at `A(s)`. -/
lemma eval_at_localRing_eq_zero_of_mem_coeffGroup {C : Type u} [Field C] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) (RatFunc C)) (s : C)
    (hA : ∀ i j : Fin n, HasNoPoleAt s ((A : Matrix (Fin n) (Fin n) (RatFunc C)) i j))
    (hAinv : ∀ i j : Fin n,
      HasNoPoleAt s ((↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) i j)) :
    let A_loc : Matrix.GeneralLinearGroup (Fin n) (localRingAt C s) :=
      ⟨Matrix.of fun i j ↦
          ⟨(A : Matrix (Fin n) (Fin n) (RatFunc C)) i j, mem_localRingAt.mpr (hA i j)⟩,
        Matrix.of fun i j ↦
          ⟨(↑A⁻¹ : Matrix (Fin n) (Fin n) (RatFunc C)) i j, mem_localRingAt.mpr (hAinv i j)⟩,
        by
          ext i j
          have hmul := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) (RatFunc C) ↦
            (M : Matrix (Fin n) (Fin n) (RatFunc C)) i j) (mul_inv_cancel A)
          simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_one,
            Matrix.mul_apply, Matrix.one_apply] at hmul ⊢
          split_ifs at hmul ⊢ <;> push_cast <;> simpa [Matrix.of_apply] using hmul,
        by
          ext i j
          have hmul := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) (RatFunc C) ↦
            (M : Matrix (Fin n) (Fin n) (RatFunc C)) i j) (inv_mul_cancel A)
          simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_one,
            Matrix.mul_apply, Matrix.one_apply] at hmul ⊢
          split_ifs at hmul ⊢ <;> push_cast <;> simpa [Matrix.of_apply] using hmul⟩
    let A_s : Matrix.GeneralLinearGroup (Fin n) C :=
      Matrix.GeneralLinearGroup.map (localEvalHom s).toRingHom A_loc
    (TauCeti.GeneralLinear.pointsMulEquiv n).symm A_s ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) (coeffGroupHopfIdeal A)
        (CommAlgCat.of C C) := by
  intro A_loc A_s
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  have hmem := mem_quotientPointsSubgroup_coeffGroupHopfIdeal A
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hmem
  have hxA : ((TauCeti.GeneralLinear.pointsMulEquiv n).symm A).ofConv x = 0 := hmem x hx
  have hval : (TauCeti.GeneralLinear.pointsMulEquiv n).symm A =
      AlgHom.mapValue (Subalgebra.val (localRingAt C s))
        ((TauCeti.GeneralLinear.pointsMulEquiv n).symm A_loc) := by
    apply WithConv.ext
    apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext C n
    intro i j
    simp [TauCeti.GeneralLinear.pointsMulEquiv_symm_apply, AlgHom.mapValue_apply, A_loc]
  have hloc_zero : ((TauCeti.GeneralLinear.pointsMulEquiv n).symm A_loc).ofConv x = 0 := by
    apply Subtype.ext
    change (Subalgebra.val (localRingAt C s))
        (((TauCeti.GeneralLinear.pointsMulEquiv n).symm A_loc).ofConv x) = 0
    have hv : (Subalgebra.val (localRingAt C s))
        (((TauCeti.GeneralLinear.pointsMulEquiv n).symm A_loc).ofConv x) =
        ((TauCeti.GeneralLinear.pointsMulEquiv n).symm A).ofConv x := by
      rw [hval, AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
    rw [hv, hxA]
  have hmap : (TauCeti.GeneralLinear.pointsMulEquiv n).symm A_s =
      AlgHom.mapValue (localEvalHom s)
        ((TauCeti.GeneralLinear.pointsMulEquiv n).symm A_loc) := by
    apply WithConv.ext
    apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext C n
    intro i j
    simp [TauCeti.GeneralLinear.pointsMulEquiv_symm_apply, AlgHom.mapValue_apply, A_s,
      Matrix.GeneralLinearGroup.map_apply]
  rw [hmap, AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply, hloc_zero, map_zero]

lemma not_one_mem_span_rat_of_pole_eq_t2 {C : Type*} [Field C] [CharZero C]
    {t : C} (ht : t ^ 3 = 2) {S : Finset C}
    (hS : ∀ s ∈ S, s = 0 ∨ s ^ 2 + t ^ 2 = 0) :
    (1 : C) ∉ Submodule.span ℚ (S : Set C) := by
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at ht
    exact two_ne_zero ht.symm
  by_cases hi : ∃ i : C, i ^ 2 = -1
  · obtain ⟨i, hi2⟩ := hi
    have hle : Submodule.span ℚ (S : Set C) ≤ Submodule.span ℚ ({i * t} : Set C) := by
      rw [Submodule.span_le]
      intro s hs
      rcases hS s (Finset.mem_coe.mp hs) with rfl | hsq
      · exact zero_mem _
      · have hfac : (s - i * t) * (s + i * t) = 0 := by
          calc
            (s - i * t) * (s + i * t) = s ^ 2 - i ^ 2 * t ^ 2 := by ring
            _ = s ^ 2 + t ^ 2 := by rw [hi2]; ring
            _ = 0 := hsq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · have hsit : s = i * t := sub_eq_zero.mp h1
          rw [hsit]
          exact Submodule.subset_span (Set.mem_singleton (i * t))
        · have hsit : s = -(1 : ℚ) • (i * t) := by
            rw [neg_smul, one_smul]
            exact eq_neg_of_add_eq_zero_left h2
          rw [hsit]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton (i * t)))
    intro h1
    have h1' := hle h1
    rw [Submodule.mem_span_singleton] at h1'
    obtain ⟨q, hq⟩ := h1'
    rw [Rat.smul_def] at hq
    have hpow := congrArg (fun x : C ↦ x ^ 6) hq
    have hpow_lhs : ((q : C) * (i * t)) ^ 6 = (((-4 : ℚ) * q ^ 6 : ℚ) : C) := by
      have hi6 : i ^ 6 = -1 := by
        calc
          i ^ 6 = (i ^ 2) ^ 3 := by ring
          _ = (-1) ^ 3 := by rw [hi2]
          _ = -1 := by norm_num
      have ht6 : t ^ 6 = 4 := by
        calc
          t ^ 6 = (t ^ 3) ^ 2 := by ring
          _ = 2 ^ 2 := by rw [ht]
          _ = 4 := by norm_num
      calc
        ((q : C) * (i * t)) ^ 6 = (q : C) ^ 6 * i ^ 6 * t ^ 6 := by ring
        _ = (q : C) ^ 6 * (-1) * 4 := by rw [hi6, ht6]
        _ = ((-4 : ℚ) : C) * ((q ^ 6 : ℚ) : C) := by push_cast; ring
        _ = (((-4 : ℚ) * q ^ 6 : ℚ) : C) := by push_cast; ring
    rw [one_pow, hpow_lhs] at hpow
    have hq_rat : (-4 : ℚ) * q ^ 6 = 1 :=
      Rat.cast_injective (by simpa only [Rat.cast_one] using hpow)
    have hq_nonneg : 0 ≤ q ^ 6 := by positivity
    linarith
  · have hS0 : ∀ s ∈ S, s = 0 := by
      intro s hs
      rcases hS s (Finset.mem_coe.mp hs) with rfl | hsq
      · rfl
      · exfalso
        apply hi
        refine ⟨s / t, ?_⟩
        have h1 : s ^ 2 = -t ^ 2 := eq_neg_of_add_eq_zero_left hsq
        rw [div_pow, h1, neg_div, div_self (pow_ne_zero 2 ht0)]
    have hle : Submodule.span ℚ (S : Set C) ≤ ⊥ := by
      rw [Submodule.span_le]
      intro s hs
      simp [hS0 s (Finset.mem_coe.mp hs)]
    intro h1
    have hbot : (1 : C) ∈ (⊥ : Submodule ℚ C) := hle h1
    rw [Submodule.mem_bot] at hbot
    exact one_ne_zero hbot

lemma localEvalHom_eq_div_of_eq {C : Type*} [Field C] (s : C) {f : RatFunc C}
    (p q : Polynomial C)
    (hf : f = algebraMap (Polynomial C) (RatFunc C) p /
      algebraMap (Polynomial C) (RatFunc C) q)
    (hq : q.eval s ≠ 0) (hmem : f ∈ localRingAt C s) :
    localEvalHom s ⟨f, hmem⟩ = p.eval s / q.eval s := by
  have hq_ne : algebraMap (Polynomial C) (RatFunc C) q ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun h0 ↦ hq (by simp [h0]))
  have hmul : algebraMap (Polynomial C) (RatFunc C) q * f =
      algebraMap (Polynomial C) (RatFunc C) p := by
    rw [hf, mul_div_cancel₀ _ hq_ne]
  have hmul' : (⟨algebraMap (Polynomial C) (RatFunc C) q,
      mem_localRingAt.mpr (hasNoPoleAt_algebraMap s q)⟩ : localRingAt C s) *
      ⟨f, hmem⟩ =
      ⟨algebraMap (Polynomial C) (RatFunc C) p,
        mem_localRingAt.mpr (hasNoPoleAt_algebraMap s p)⟩ := by
    ext1; exact hmul
  have hmap := congrArg (localEvalHom s) hmul'
  rw [map_mul] at hmap
  have hev_p : localEvalHom s ⟨algebraMap (Polynomial C) (RatFunc C) p,
      mem_localRingAt.mpr (hasNoPoleAt_algebraMap s p)⟩ = p.eval s := by
    simp [localEvalHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  have hev_q : localEvalHom s ⟨algebraMap (Polynomial C) (RatFunc C) q,
      mem_localRingAt.mpr (hasNoPoleAt_algebraMap s q)⟩ = q.eval s := by
    simp [localEvalHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  rw [hev_p, hev_q] at hmap
  exact eq_div_of_mul_eq hq (by simpa [mul_comm] using hmap)

lemma coordinateHopfAlgebra_exists_num_pow_det {C : Type u} [CommRing C] (n : ℕ)
    (x : TauCeti.GeneralLinear.coordinateHopfAlgebra C n) :
    ∃ (P : TauCeti.MatrixMonoid.CoordinateRing C (Fin n)) (m : ℕ),
      x * (TauCeti.GeneralLinear.determinantGroupLike C n :
        TauCeti.GeneralLinear.coordinateHopfAlgebra C n) ^ m =
        TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv C n
          (TauCeti.GeneralLinear.coordinateRingMap C n P) := by
  let x₀ := (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv C n).symm x
  obtain ⟨⟨P, d⟩, hd⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) C))) x₀
  obtain ⟨m, hm⟩ := d.2
  refine ⟨P, m, ?_⟩
  have hx₀ : x₀ * (algebraMap (TauCeti.MatrixMonoid.CoordinateRing C (Fin n))
      (TauCeti.GeneralLinear.CoordinateRing C n)
      (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) C))) ^ m =
      algebraMap (TauCeti.MatrixMonoid.CoordinateRing C (Fin n))
        (TauCeti.GeneralLinear.CoordinateRing C n) P := by
    rw [← hd, ← map_pow]
    have hsp := IsLocalization.mk'_spec' (TauCeti.GeneralLinear.CoordinateRing C n) P d
    simpa [hm, mul_comm] using hsp
  have hmap := congrArg (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv C n) hx₀
  rw [map_mul, AlgEquiv.apply_symm_apply, map_pow] at hmap
  have hdet : TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv C n
      (algebraMap (TauCeti.MatrixMonoid.CoordinateRing C (Fin n))
        (TauCeti.GeneralLinear.CoordinateRing C n)
        (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) C))) =
      (TauCeti.GeneralLinear.determinantGroupLike C n :
        TauCeti.GeneralLinear.coordinateHopfAlgebra C n) := by
    rw [← TauCeti.GeneralLinear.coordinateRingMap_apply,
      ← TauCeti.GeneralLinear.det_localizedGenericMatrix,
      ← TauCeti.GeneralLinear.determinantGroupLike_val]
  rw [hdet] at hmap
  simpa [TauCeti.GeneralLinear.coordinateRingMap_apply] using hmap

lemma eval_coordinateHopfAlgebra_eq_zero_iff {C : Type u} [Field C] (n : ℕ)
    (x : TauCeti.GeneralLinear.coordinateHopfAlgebra C n)
    (P : TauCeti.MatrixMonoid.CoordinateRing C (Fin n)) (m : ℕ)
    (hx : x * (TauCeti.GeneralLinear.determinantGroupLike C n :
        TauCeti.GeneralLinear.coordinateHopfAlgebra C n) ^ m =
      TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv C n
        (TauCeti.GeneralLinear.coordinateRingMap C n P))
    (M : Matrix.GeneralLinearGroup (Fin n) C) :
    ((TauCeti.GeneralLinear.pointsMulEquiv n).symm M).ofConv x = 0 ↔
      MvPolynomial.eval (fun ij : Fin n × Fin n ↦ (M : Matrix (Fin n) (Fin n) C) ij.1 ij.2) P =
        0 := by
  have hmap := congrArg ((TauCeti.GeneralLinear.pointsMulEquiv n).symm M).ofConv hx
  rw [map_mul, map_pow, TauCeti.GeneralLinear.pointsMulEquiv_symm_apply,
    TauCeti.GeneralLinear.point_apply_determinantGroupLike,
    TauCeti.GeneralLinear.pointToGeneralLinear_generalLinearToPoint,
    TauCeti.GeneralLinear.generalLinearToPoint_coordinateRingMap] at hmap
  have hdet : ((M : Matrix (Fin n) (Fin n) C).det) ^ m ≠ 0 :=
    pow_ne_zero m (Matrix.isUnits_det_units M).ne_zero
  change (TauCeti.GeneralLinear.generalLinearToPoint n M).ofConv x *
    (M : Matrix (Fin n) (Fin n) C).det ^ m =
    MvPolynomial.eval (fun ij : Fin n × Fin n ↦ (M : Matrix (Fin n) (Fin n) C) ij.1 ij.2) P
    at hmap
  rw [← hmap, mul_eq_zero]
  simp [TauCeti.GeneralLinear.pointsMulEquiv_symm_apply, hdet]

private lemma aeval_eval_eq {C : Type*} [CommRing C] {σ : Type*}
    (g : σ → Polynomial C) (P : MvPolynomial σ C) (t : C) :
    Polynomial.eval t (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun i ↦ (g i).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p ij hp => simp [map_mul, Polynomial.eval_mul, hp]

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

lemma mvpoly_eval_aeval_X {C : Type*} [CommRing C] {σ : Type*}
    (v : σ → C) (i : σ) (q : Polynomial C) :
    MvPolynomial.eval v (Polynomial.aeval (MvPolynomial.X i) q) = q.eval (v i) := by
  induction q using Polynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [map_add, Polynomial.eval_add, hp, hr]
  | monomial n a ih =>
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]

lemma ideal_mem_of_det_pow_mul {C : Type u} [CommRing C] (n : ℕ)
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (x : TauCeti.GeneralLinear.coordinateHopfAlgebra C n) (m : ℕ)
    (hdet : (TauCeti.GeneralLinear.determinantGroupLike C n :
        TauCeti.GeneralLinear.coordinateHopfAlgebra C n) - 1 ∈ I.toIdeal)
    (hmul : x * (TauCeti.GeneralLinear.determinantGroupLike C n :
        TauCeti.GeneralLinear.coordinateHopfAlgebra C n) ^ m ∈ I.toIdeal) :
    x ∈ I := by
  set d := (TauCeti.GeneralLinear.determinantGroupLike C n :
    TauCeti.GeneralLinear.coordinateHopfAlgebra C n)
  have hone : 1 - d ^ m ∈ I.toIdeal := by
    have hfac : 1 - d ^ m = (1 - d) * ∑ i ∈ Finset.range m, d ^ i := by
      rw [← geom_sum_mul_neg]; ring
    rw [hfac]
    exact Ideal.mul_mem_right _ _ (by rw [← neg_sub d 1]; exact neg_mem hdet)
  have hx : x = x * d ^ m + x * (1 - d ^ m) := by ring
  change x ∈ I.toIdeal
  rw [hx]
  exact Ideal.add_mem _ hmul (Ideal.mul_mem_left _ x hone)

/-! ### Section 4.1: Realization of $\mathrm{SL}_2$ with a Single Finite Singularity -/

/-- The defining Hopf ideal of $\mathrm{SL}_2$ inside $C[\mathrm{GL}_2]$. -/
noncomputable abbrev slTwoHopfIdeal (C : Type u) [CommRing C] :
    TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) :=
  TauCeti.SpecialLinear.definingHopfIdeal C 2

/-- Upper-triangular unipotent shear matrix $u_+(s) = \begin{pmatrix}1 & s \\ 0 & 1\end{pmatrix}$
in $\mathrm{GL}_2(R)$. -/
@[expose] def uPlus (R : Type*) [CommRing R] (s : R) : Matrix.GeneralLinearGroup (Fin 2) R :=
  ⟨!![1, s; 0, 1], !![1, -s; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Lower-triangular unipotent shear matrix $u_-(s) = \begin{pmatrix}1 & 0 \\ s & 1\end{pmatrix}$
in $\mathrm{GL}_2(R)$. -/
@[expose] def uMinus (R : Type*) [CommRing R] (s : R) : Matrix.GeneralLinearGroup (Fin 2) R :=
  ⟨!![1, 0; s, 1], !![1, 0; -s, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

@[simp]
theorem uPlus_coe {R : Type*} [CommRing R] (s : R) :
    (uPlus R s : Matrix (Fin 2) (Fin 2) R) = !![1, s; 0, 1] := rfl

@[simp]
theorem uMinus_coe {R : Type*} [CommRing R] (s : R) :
    (uMinus R s : Matrix (Fin 2) (Fin 2) R) = !![1, 0; s, 1] := rfl

@[simp]
theorem uPlus_mul {R : Type*} [CommRing R] (s t : R) :
    uPlus R s * uPlus R t = uPlus R (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp; ring

@[simp]
theorem uMinus_mul {R : Type*} [CommRing R] (s t : R) :
    uMinus R s * uMinus R t = uMinus R (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem uPlus_pow {R : Type*} [CommRing R] (s : R) (k : ℕ) :
    uPlus R s ^ k = uPlus R ((k : R) * s) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, uPlus_mul]
    congr 1; push_cast; ring

@[simp]
theorem uMinus_pow {R : Type*} [CommRing R] (s : R) (k : ℕ) :
    uMinus R s ^ k = uMinus R ((k : R) * s) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, uMinus_mul]
    congr 1; push_cast; ring

/-- Rational function $p(x) = (2 - x) / x^3$ for §4.1. -/
noncomputable def slTwoExP (C : Type*) [Field C] : RatFunc C :=
  (2 - RatFunc.X) / RatFunc.X ^ 3

/-- Rational function $q(x) = 8(x - 1) / x^3$ for §4.1. -/
noncomputable def slTwoExQ (C : Type*) [Field C] : RatFunc C :=
  8 * (RatFunc.X - 1) / RatFunc.X ^ 3

/-- The $\mathrm{SL}_2(C(x))$-matrix $A(x) = u_+(p(x)) u_-(q(x))$ of §4.1. -/
noncomputable def slTwoExA (C : Type*) [Field C] : Matrix.GeneralLinearGroup (Fin 2) (RatFunc C) :=
  uPlus (RatFunc C) (slTwoExP C) * uMinus (RatFunc C) (slTwoExQ C)

theorem slTwoExA_coe (C : Type*) [Field C] :
    (slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) =
      !![1 + slTwoExP C * slTwoExQ C, slTwoExP C; slTwoExQ C, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slTwoExA]

theorem slTwoExA_inv_coe (C : Type*) [Field C] :
    (↑(slTwoExA C)⁻¹ : Matrix (Fin 2) (Fin 2) (RatFunc C)) =
      !![1, -slTwoExP C; -slTwoExQ C, 1 + slTwoExQ C * slTwoExP C] := by
  have h1 : (uPlus (RatFunc C) (slTwoExP C))⁻¹ = uPlus (RatFunc C) (-slTwoExP C) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [uPlus, Inv.inv]
  have h2 : (uMinus (RatFunc C) (slTwoExQ C))⁻¹ = uMinus (RatFunc C) (-slTwoExQ C) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [uMinus, Inv.inv]
  ext i j
  rw [slTwoExA, mul_inv_rev, h1, h2]
  fin_cases i <;> fin_cases j <;> simp; ring

theorem slTwoExA_det (C : Type*) [Field C] :
    Matrix.GeneralLinearGroup.det (slTwoExA C) = 1 := by
  apply Units.ext
  change (slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)).det = 1
  rw [slTwoExA_coe]
  simp [Matrix.det_fin_two]

theorem slTwoExA_mem_slTwo (C : Type u) [Field C] :
    (TauCeti.GeneralLinear.pointsMulEquiv 2).symm (slTwoExA C) ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (slTwoHopfIdeal C)
        (CommAlgCat.of C (RatFunc C)) := by
  rw [TauCeti.SpecialLinear.mem_definingPointsSubgroup_iff_det_eq_one,
    MulEquiv.apply_symm_apply]
  exact Units.ext_iff.mp (slTwoExA_det C)

/-- The point $A \in \mathrm{SL}_2(C(x))$ of §4.1. -/
noncomputable def slTwoExAPoint (C : Type u) [Field C] :
    TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (slTwoHopfIdeal C)
      (CommAlgCat.of C (RatFunc C)) :=
  ⟨(TauCeti.GeneralLinear.pointsMulEquiv 2).symm (slTwoExA C), slTwoExA_mem_slTwo C⟩

private lemma hasNoPoleAt_slTwoExP {C : Type*} [Field C] {s : C} (hs : s ≠ 0) :
    HasNoPoleAt s (slTwoExP C) := by
  rw [slTwoExP]
  have hnum : (2 - RatFunc.X : RatFunc C) =
      algebraMap (Polynomial C) (RatFunc C) (2 - Polynomial.X) := by
    rw [map_sub, map_ofNat, RatFunc.algebraMap_X]
  have hden : (RatFunc.X ^ 3 : RatFunc C) =
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 3) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [hnum, hden]
  refine hasNoPoleAt_div _ _ ?_
  simpa using pow_ne_zero 3 hs

private lemma hasNoPoleAt_slTwoExQ {C : Type*} [Field C] {s : C} (hs : s ≠ 0) :
    HasNoPoleAt s (slTwoExQ C) := by
  rw [slTwoExQ]
  have hnum : (8 * (RatFunc.X - 1) : RatFunc C) =
      algebraMap (Polynomial C) (RatFunc C) (8 * (Polynomial.X - 1)) := by
    rw [map_mul, map_ofNat, map_sub, map_one, RatFunc.algebraMap_X]
  have hden : (RatFunc.X ^ 3 : RatFunc C) =
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 3) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [hnum, hden]
  refine hasNoPoleAt_div _ _ ?_
  simpa using pow_ne_zero 3 hs

private lemma hasNoPoleAt_slTwoExA {C : Type*} [Field C] {s : C} (hs : s ≠ 0) :
    (∀ i j : Fin 2, HasNoPoleAt s ((slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) i j)) ∧
      (∀ i j : Fin 2,
        HasNoPoleAt s ((↑(slTwoExA C)⁻¹ : Matrix (Fin 2) (Fin 2) (RatFunc C)) i j)) := by
  have hp := hasNoPoleAt_slTwoExP hs
  have hq := hasNoPoleAt_slTwoExQ hs
  constructor
  · intro i j
    rw [slTwoExA_coe]
    fin_cases i <;> fin_cases j <;> dsimp
    · exact hasNoPoleAt_add (hasNoPoleAt_one s) (hasNoPoleAt_mul hp hq)
    · exact hp
    · exact hq
    · exact hasNoPoleAt_one s
  · intro i j
    rw [slTwoExA_inv_coe]
    fin_cases i <;> fin_cases j <;> dsimp
    · exact hasNoPoleAt_one s
    · exact hasNoPoleAt_neg hp
    · exact hasNoPoleAt_neg hq
    · exact hasNoPoleAt_add (hasNoPoleAt_one s) (hasNoPoleAt_mul hq hp)

theorem poleSet_slTwoExA_subset (C : Type*) [Field C] :
    poleSet (slTwoExA C) ⊆ {0} := by
  intro s hs
  rw [Finset.mem_singleton]
  by_contra hs0
  have ⟨h1, h2⟩ := hasNoPoleAt_slTwoExA hs0
  rw [mem_poleSet_iff] at hs
  obtain ⟨i, j, hij | hij⟩ := hs
  · exact hij (h1 i j)
  · exact hij (h2 i j)

theorem hasZeroFirstJetAtInfty_slTwoExA (C : Type*) [Field C] :
    HasZeroFirstJetAtInfty (slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C))
      (1 : Matrix (Fin 2) (Fin 2) C) := by
  have h2X : (2 - RatFunc.X : RatFunc C) =
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.C 2 - Polynomial.X) := by
    rw [map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_ofNat]
  have hqX : (8 * (RatFunc.X - 1) : RatFunc C) =
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.C 8 * (Polynomial.X - 1)) := by
    rw [map_mul, map_sub, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_ofNat]
  have hX3 : ((RatFunc.X : RatFunc C) ^ 3).intDegree = 3 := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial,
      Polynomial.natDegree_X_pow]
    rfl
  have hX3_ne : (RatFunc.X ^ 3 : RatFunc C) ≠ 0 := pow_ne_zero 3 (ratFunc_X_ne_zero C)
  have hp_ord : IsOrderMinusTwo (slTwoExP C) := by
    rw [isOrderMinusTwo_iff_zero_or_intDegree_le]
    by_cases hp0 : slTwoExP C = 0
    · exact Or.inl hp0
    · right
      rw [slTwoExP] at hp0 ⊢
      have hnum_ne : (2 - RatFunc.X : RatFunc C) ≠ 0 := fun h ↦ hp0 (by rw [h, zero_div])
      rw [RatFunc.intDegree_div hnum_ne hX3_ne, h2X, RatFunc.intDegree_polynomial, hX3]
      have hnd : (Polynomial.C (2 : C) - Polynomial.X).natDegree ≤ 1 := by compute_degree!
      omega
  have hq_ord : IsOrderMinusTwo (slTwoExQ C) := by
    rw [isOrderMinusTwo_iff_zero_or_intDegree_le]
    by_cases hq0 : slTwoExQ C = 0
    · exact Or.inl hq0
    · right
      rw [slTwoExQ] at hq0 ⊢
      have hnum_ne : (8 * (RatFunc.X - 1) : RatFunc C) ≠ 0 := fun h ↦ hq0 (by rw [h, zero_div])
      rw [RatFunc.intDegree_div hnum_ne hX3_ne, hqX, RatFunc.intDegree_polynomial, hX3]
      have hnd : (Polynomial.C (8 : C) * (Polynomial.X - 1)).natDegree ≤ 1 := by compute_degree!
      omega
  have hpq_ord : IsOrderMinusTwo (slTwoExP C * slTwoExQ C) := by
    rw [isOrderMinusTwo_iff_zero_or_intDegree_le]
    by_cases hpq0 : slTwoExP C * slTwoExQ C = 0
    · exact Or.inl hpq0
    · right
      have hp0 : slTwoExP C ≠ 0 := left_ne_zero_of_mul hpq0
      have hq0 : slTwoExQ C ≠ 0 := right_ne_zero_of_mul hpq0
      rw [isOrderMinusTwo_iff_zero_or_intDegree_le] at hp_ord hq_ord
      have hp_deg := hp_ord.resolve_left hp0
      have hq_deg := hq_ord.resolve_left hq0
      rw [RatFunc.intDegree_mul hp0 hq0]
      omega
  rw [hasZeroFirstJetAtInfty_iff]
  intro i j
  rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl
  · simpa [slTwoExA_coe] using hpq_ord
  · simpa [slTwoExA_coe] using hp_ord
  · simpa [slTwoExA_coe] using hq_ord
  · simp [slTwoExA_coe]

theorem isRigidityHypothesis_slTwoExA (C : Type u) [Field C] [CharZero C] :
    IsRigidityHypothesis (slTwoHopfIdeal C) (slTwoExAPoint C) := by
  rw [isRigidityHypothesis_iff]
  refine ⟨1, ?_, ?_, ?_⟩
  · have h1 : liftSubgroupPoint (slTwoHopfIdeal C)
        (1 : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (slTwoHopfIdeal C)
          (CommAlgCat.of C C)) = 1 := by
      apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective
      rw [quotientPointsHom_liftSubgroupPoint, map_one]
      rfl
    rw [h1]
    exact TauCeti.HopfAlgebra.isSemisimplePoint_one
  · simpa [slTwoExAPoint] using hasZeroFirstJetAtInfty_slTwoExA C
  · have hle : Submodule.span ℚ ((poleSet (slTwoExA C) : Finset C) : Set C) ≤ ⊥ := by
      rw [Submodule.span_le]
      intro s hs
      have hs0 := poleSet_slTwoExA_subset C (Finset.mem_coe.mp hs)
      simp only [Finset.mem_singleton] at hs0
      simp [hs0]
    intro h1
    have hbot : (1 : C) ∈ (⊥ : Submodule ℚ C) :=
      hle (by simpa [slTwoExAPoint] using h1)
    rw [Submodule.mem_bot] at hbot
    exact one_ne_zero hbot

private lemma slTwoExA_eval_at {C : Type u} [Field C]
    (s : C) (hs : s ≠ 0) (M : Matrix.GeneralLinearGroup (Fin 2) C)
    (hp : localEvalHom s ⟨slTwoExP C, mem_localRingAt.mpr (hasNoPoleAt_slTwoExP hs)⟩ =
      (M : Matrix (Fin 2) (Fin 2) C) 0 1)
    (hq : localEvalHom s ⟨slTwoExQ C, mem_localRingAt.mpr (hasNoPoleAt_slTwoExQ hs)⟩ =
      (M : Matrix (Fin 2) (Fin 2) C) 1 0)
    (h00 : 1 + (M : Matrix (Fin 2) (Fin 2) C) 0 1 * (M : Matrix (Fin 2) (Fin 2) C) 1 0 =
      (M : Matrix (Fin 2) (Fin 2) C) 0 0)
    (h11 : (1 : C) = (M : Matrix (Fin 2) (Fin 2) C) 1 1) :
    (TauCeti.GeneralLinear.pointsMulEquiv 2).symm M ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (coeffGroupHopfIdeal (slTwoExA C))
        (CommAlgCat.of C C) := by
  have ⟨hA, hAinv⟩ := hasNoPoleAt_slTwoExA hs
  have hpt := eval_at_localRing_eq_zero_of_mem_coeffGroup (slTwoExA C) s hA hAinv
  convert hpt using 2
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j
  · have hcoe : ((slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 0 0) =
        1 + slTwoExP C * slTwoExQ C := by rw [slTwoExA_coe]; simp
    have h00' : (⟨(slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 0 0,
        mem_localRingAt.mpr (hA 0 0)⟩ : localRingAt C s) =
        1 + ⟨slTwoExP C, mem_localRingAt.mpr (hasNoPoleAt_slTwoExP hs)⟩ *
          ⟨slTwoExQ C, mem_localRingAt.mpr (hasNoPoleAt_slTwoExQ hs)⟩ := by
      ext1; exact hcoe
    change (M : Matrix (Fin 2) (Fin 2) C) 0 0 =
      localEvalHom s ⟨(slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 0 0,
        mem_localRingAt.mpr (hA 0 0)⟩
    rw [h00', map_add, map_one, map_mul, hp, hq, h00]
  · have hcoe : ((slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 0 1) = slTwoExP C := by
      rw [slTwoExA_coe]; simp
    have h01' : (⟨(slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 0 1,
        mem_localRingAt.mpr (hA 0 1)⟩ : localRingAt C s) =
        ⟨slTwoExP C, mem_localRingAt.mpr (hasNoPoleAt_slTwoExP hs)⟩ := by
      ext1; exact hcoe
    change (M : Matrix (Fin 2) (Fin 2) C) 0 1 =
      localEvalHom s ⟨(slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 0 1,
        mem_localRingAt.mpr (hA 0 1)⟩
    rw [h01', hp]
  · have hcoe : ((slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 1 0) = slTwoExQ C := by
      rw [slTwoExA_coe]; simp
    have h10' : (⟨(slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 1 0,
        mem_localRingAt.mpr (hA 1 0)⟩ : localRingAt C s) =
        ⟨slTwoExQ C, mem_localRingAt.mpr (hasNoPoleAt_slTwoExQ hs)⟩ := by
      ext1; exact hcoe
    change (M : Matrix (Fin 2) (Fin 2) C) 1 0 =
      localEvalHom s ⟨(slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 1 0,
        mem_localRingAt.mpr (hA 1 0)⟩
    rw [h10', hq]
  · have hcoe : ((slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 1 1) = 1 := by
      rw [slTwoExA_coe]; simp
    have h11' : (⟨(slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 1 1,
        mem_localRingAt.mpr (hA 1 1)⟩ : localRingAt C s) = 1 := by
      ext1; exact hcoe
    change (M : Matrix (Fin 2) (Fin 2) C) 1 1 =
      localEvalHom s ⟨(slTwoExA C : Matrix (Fin 2) (Fin 2) (RatFunc C)) 1 1,
        mem_localRingAt.mpr (hA 1 1)⟩
    rw [h11', map_one, h11]

private lemma slTwoExA_eval_one_and_two {C : Type u} [Field C] [CharZero C] :
    (TauCeti.GeneralLinear.pointsMulEquiv 2).symm (uPlus C 1) ∈
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (coeffGroupHopfIdeal (slTwoExA C))
          (CommAlgCat.of C C) ∧
      (TauCeti.GeneralLinear.pointsMulEquiv 2).symm (uMinus C 1) ∈
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (coeffGroupHopfIdeal (slTwoExA C))
          (CommAlgCat.of C C) := by
  have hp_eq : slTwoExP C = algebraMap (Polynomial C) (RatFunc C) (2 - Polynomial.X) /
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 3) := by
    rw [slTwoExP, map_sub, map_ofNat, map_pow, RatFunc.algebraMap_X]
  have hq_eq : slTwoExQ C = algebraMap (Polynomial C) (RatFunc C) (8 * (Polynomial.X - 1)) /
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 3) := by
    rw [slTwoExQ, map_mul, map_ofNat, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
  have hp1 : localEvalHom (1 : C)
      ⟨slTwoExP C, mem_localRingAt.mpr (hasNoPoleAt_slTwoExP one_ne_zero)⟩ = 1 := by
    rw [localEvalHom_eq_div_of_eq 1 (2 - Polynomial.X) (Polynomial.X ^ 3) hp_eq (by simp)]
    norm_num
  have hq1 : localEvalHom (1 : C)
      ⟨slTwoExQ C, mem_localRingAt.mpr (hasNoPoleAt_slTwoExQ one_ne_zero)⟩ = 0 := by
    rw [localEvalHom_eq_div_of_eq 1 (8 * (Polynomial.X - 1)) (Polynomial.X ^ 3) hq_eq (by simp)]
    norm_num
  have hp2 : localEvalHom (2 : C)
      ⟨slTwoExP C, mem_localRingAt.mpr (hasNoPoleAt_slTwoExP two_ne_zero)⟩ = 0 := by
    rw [localEvalHom_eq_div_of_eq 2 (2 - Polynomial.X) (Polynomial.X ^ 3) hp_eq (by norm_num)]
    norm_num
  have hq2 : localEvalHom (2 : C)
      ⟨slTwoExQ C, mem_localRingAt.mpr (hasNoPoleAt_slTwoExQ two_ne_zero)⟩ = 1 := by
    rw [localEvalHom_eq_div_of_eq 2 (8 * (Polynomial.X - 1)) (Polynomial.X ^ 3)
      hq_eq (by norm_num)]
    norm_num
  refine ⟨slTwoExA_eval_at 1 one_ne_zero (uPlus C 1) (by simpa using hp1) (by simpa using hq1)
    (by simp) (by simp),
    slTwoExA_eval_at 2 two_ne_zero (uMinus C 1) (by simpa using hp2) (by simpa using hq2)
    (by simp) (by simp)⟩

private lemma mvpoly_det_div_step {C : Type*} [CommRing C] :
    ∀ (k : ℕ) (f : Polynomial (MvPolynomial (Fin 3) C)),
      f.natDegree ≤ k →
      ∃ (Q : Polynomial (MvPolynomial (Fin 3) C)) (r : MvPolynomial (Fin 3) C),
        Polynomial.C (MvPolynomial.X 1 ^ k) * f =
          Q * (Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 2 - 1) -
            Polynomial.C (MvPolynomial.X 1) * Polynomial.X) + Polynomial.C r := by
  intro k
  induction k with
  | zero =>
    intro f hf
    rw [Nat.le_zero] at hf
    refine ⟨0, f.coeff 0, ?_⟩
    rw [pow_zero, map_one, one_mul, zero_mul, zero_add]
    exact Polynomial.eq_C_of_natDegree_eq_zero hf
  | succ k ih =>
    intro f hf
    by_cases hfk : f.natDegree ≤ k
    · obtain ⟨Q, r, hQr⟩ := ih f hfk
      refine ⟨Polynomial.C (MvPolynomial.X 1) * Q, MvPolynomial.X 1 * r, ?_⟩
      calc
        Polynomial.C (MvPolynomial.X 1 ^ (k + 1)) * f =
            Polynomial.C (MvPolynomial.X 1) * (Polynomial.C (MvPolynomial.X 1 ^ k) * f) := by
          rw [pow_succ', map_mul, mul_assoc]
        _ = Polynomial.C (MvPolynomial.X 1) * (Q * (Polynomial.C
              (MvPolynomial.X 0 * MvPolynomial.X 2 - 1) -
              Polynomial.C (MvPolynomial.X 1) * Polynomial.X) + Polynomial.C r) := by
          rw [hQr]
        _ = (Polynomial.C (MvPolynomial.X 1) * Q) *
              (Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 2 - 1) -
                Polynomial.C (MvPolynomial.X 1) * Polynomial.X) +
              Polynomial.C (MvPolynomial.X 1 * r) := by
          rw [map_mul]; ring
    · have hdeg : f.natDegree = k + 1 := by omega
      let c0 : MvPolynomial (Fin 3) C := f.leadingCoeff
      let g : Polynomial (MvPolynomial (Fin 3) C) :=
        Polynomial.C (MvPolynomial.X 1) * f.eraseLead +
          Polynomial.C (c0 * (MvPolynomial.X 0 * MvPolynomial.X 2 - 1)) * Polynomial.X ^ k
      have hdeg_erase : f.eraseLead.natDegree ≤ k := by
        have := f.eraseLead_natDegree_le
        omega
      have hg_deg : g.natDegree ≤ k := by
        dsimp [g]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hdeg_erase
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le k)
      obtain ⟨Q, r, hQr⟩ := ih g hg_deg
      refine ⟨Q - Polynomial.C (MvPolynomial.X 1 ^ k * c0) * Polynomial.X ^ k, r, ?_⟩
      have hsplit : f = f.eraseLead + Polynomial.C c0 * Polynomial.X ^ (k + 1) := by
        simpa [c0, hdeg] using (f.eraseLead_add_C_mul_X_pow).symm
      have hkey : Polynomial.C (MvPolynomial.X 1 ^ (k + 1)) * f =
          Polynomial.C (MvPolynomial.X 1 ^ k) * g -
            Polynomial.C (MvPolynomial.X 1 ^ k * c0) * Polynomial.X ^ k *
              (Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 2 - 1) -
                Polynomial.C (MvPolynomial.X 1) * Polynomial.X) := by
        conv_lhs => rw [hsplit]
        dsimp [g]
        simp only [pow_succ', map_mul]
        ring
      rw [hkey, hQr]
      ring

private lemma mvpoly_X10_dvd_of_aeval_zero {C : Type*} [Field C]
    (R : MvPolynomial (Fin 2 × Fin 2) C)
    (hR : MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 ↦
      if ij = (1, 0) then (0 : MvPolynomial (Fin 2 × Fin 2) C) else MvPolynomial.X ij) R = 0) :
    MvPolynomial.X (1, 0) ∣ R := by
  let π : MvPolynomial (Fin 2 × Fin 2) C →ₐ[C] MvPolynomial (Fin 2 × Fin 2) C :=
    MvPolynomial.aeval fun ij ↦ if ij = (1, 0) then 0 else MvPolynomial.X ij
  have hpi_mon : ∀ (d : Fin 2 × Fin 2 →₀ ℕ) (c : C),
      π (MvPolynomial.monomial d c) =
        if d (1, 0) = 0 then MvPolynomial.monomial d c else 0 := by
    intro d c
    by_cases hd0 : d (1, 0) = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hd0).elim), MvPolynomial.monomial_eq, map_mul,
        MvPolynomial.aeval_C, map_finsuppProd]
      congr 1
      refine Finset.prod_congr rfl fun ij hij ↦ ?_
      have hij' : ij ≠ (1, 0) := fun h ↦ by
        rw [h] at hij
        exact (Finsupp.mem_support_iff.mp hij) hd0
      simp [π, hij']
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hd0 h).elim)]
      have hd1 : Finsupp.single (1, 0) 1 ≤ d := by
        intro ij
        by_cases hij : ij = (1, 0)
        · subst hij; simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hij]; exact Nat.zero_le _
      have hfac : MvPolynomial.monomial d c =
          MvPolynomial.monomial (d - Finsupp.single (1, 0) 1) c * MvPolynomial.X (1, 0) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
          tsub_add_cancel_of_le hd1]
      rw [hfac, map_mul]
      have hX0 : π (MvPolynomial.X (1, 0)) = 0 := by simp [π]
      rw [hX0, mul_zero]
  have hpi_sum : π R = ∑ d ∈ R.support.filter (fun d ↦ d (1, 0) = 0),
      MvPolynomial.monomial d (R.coeff d) := by
    conv_lhs => rw [R.as_sum]
    rw [map_sum]
    simp_rw [hpi_mon]
    rw [Finset.sum_filter]
  have hsupp : ∀ d ∈ R.support, d (1, 0) ≠ 0 := by
    intro d hd hd0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2 × Fin 2) C ↦ p.coeff d)
      (hpi_sum.symm.trans hR)
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      MvPolynomial.coeff_sum, Finset.sum_eq_single d] at hcoeff
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
      exact (MvPolynomial.mem_support_iff.mp hd) hcoeff
    · intro d' _ hd'
      simp [MvPolynomial.coeff_monomial, hd']
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨hd, hd0⟩)
  refine ⟨∑ d ∈ R.support, MvPolynomial.monomial (d - Finsupp.single (1, 0) 1) (R.coeff d), ?_⟩
  rw [Finset.mul_sum]
  symm
  calc
    (∑ d ∈ R.support,
        MvPolynomial.X (1, 0) * MvPolynomial.monomial (d - Finsupp.single (1, 0) 1) (R.coeff d)) =
        ∑ d ∈ R.support, MvPolynomial.monomial d (R.coeff d) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : Finsupp.single (1, 0) 1 ≤ d := by
        intro ij
        by_cases hij : ij = (1, 0)
        · subst hij
          have := hsupp d hd
          simp only [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hij]; exact Nat.zero_le _
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hd1]
    _ = R := R.as_sum.symm

private lemma mvpoly_cancel_X10_dvd_det_sub_one {C : Type*} [Field C] :
    ∀ (k : ℕ) (P Q : MvPolynomial (Fin 2 × Fin 2) C),
      MvPolynomial.X (1, 0) ^ k * P =
        Q * (Matrix.det (Matrix.mvPolynomialX (Fin 2) (Fin 2) C) - 1) →
      P ∈ Ideal.span {Matrix.det (Matrix.mvPolynomialX (Fin 2) (Fin 2) C) - 1} := by
  intro k
  induction k with
  | zero =>
    intro P Q hPQ
    rw [pow_zero, one_mul] at hPQ
    rw [hPQ]
    exact Ideal.mul_mem_left _ Q (Ideal.subset_span rfl)
  | succ k ih =>
    intro P Q hPQ
    let π : MvPolynomial (Fin 2 × Fin 2) C →ₐ[C] MvPolynomial (Fin 2 × Fin 2) C :=
      MvPolynomial.aeval fun ij ↦ if ij = (1, 0) then 0 else MvPolynomial.X ij
    have hπ_lhs : π (MvPolynomial.X (1, 0) ^ (k + 1) * P) = 0 := by
      rw [map_mul, map_pow]
      have hX : π (MvPolynomial.X (1, 0)) = 0 := by simp [π]
      rw [hX, zero_pow (Nat.succ_ne_zero k), zero_mul]
    have hπ_det : π (Matrix.det (Matrix.mvPolynomialX (Fin 2) (Fin 2) C) - 1) =
        MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - 1 := by
      rw [map_sub, map_one, Matrix.det_fin_two]
      simp [π, Matrix.mvPolynomialX]
    have hπ_det_ne : MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - (1 :
        MvPolynomial (Fin 2 × Fin 2) C) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval fun _ ↦ (0 : C)) h0
      simp only [map_sub, map_mul, MvPolynomial.eval_X, map_one, zero_mul, zero_sub,
        map_zero] at hev
      exact zero_ne_one (neg_eq_zero.mp hev).symm
    have hπ_eq := congrArg π hPQ
    rw [hπ_lhs, map_mul, hπ_det] at hπ_eq
    have hπQ : π Q = 0 := (mul_eq_zero.mp hπ_eq.symm).resolve_right hπ_det_ne
    obtain ⟨Q', rfl⟩ := mvpoly_X10_dvd_of_aeval_zero Q hπQ
    have hX0 : (MvPolynomial.X (1, 0) : MvPolynomial (Fin 2 × Fin 2) C) ≠ 0 :=
      MvPolynomial.X_ne_zero _
    have hPQ' : MvPolynomial.X (1, 0) ^ k * P =
        Q' * (Matrix.det (Matrix.mvPolynomialX (Fin 2) (Fin 2) C) - 1) := by
      apply mul_left_cancel₀ hX0
      calc
        MvPolynomial.X (1, 0) * (MvPolynomial.X (1, 0) ^ k * P) =
            MvPolynomial.X (1, 0) ^ (k + 1) * P := by rw [pow_succ', mul_assoc]
        _ = (MvPolynomial.X (1, 0) * Q') *
              (Matrix.det (Matrix.mvPolynomialX (Fin 2) (Fin 2) C) - 1) := hPQ
        _ = MvPolynomial.X (1, 0) *
              (Q' * (Matrix.det (Matrix.mvPolynomialX (Fin 2) (Fin 2) C) - 1)) := by
          ring
    exact ih P Q' hPQ'

private lemma mvpoly_vanishing_on_bigCell_mem_det_sub_one {C : Type*} [Field C] [CharZero C]
    (P : MvPolynomial (Fin 2 × Fin 2) C)
    (hP : ∀ a c d : C, c ≠ 0 →
      MvPolynomial.eval (fun ij : Fin 2 × Fin 2 ↦
        match ij with
        | (0, 0) => a
        | (0, 1) => (a * d - 1) / c
        | (1, 0) => c
        | (1, 1) => d) P = 0) :
    P ∈ Ideal.span {Matrix.det (Matrix.mvPolynomialX (Fin 2) (Fin 2) C) - 1} := by
  let R₀ := MvPolynomial (Fin 3) C
  let toPoly : MvPolynomial (Fin 2 × Fin 2) C →ₐ[C] Polynomial R₀ :=
    MvPolynomial.aeval fun ij ↦ match ij with
      | (0, 0) => Polynomial.C (MvPolynomial.X 0)
      | (0, 1) => Polynomial.X
      | (1, 0) => Polynomial.C (MvPolynomial.X 1)
      | (1, 1) => Polynomial.C (MvPolynomial.X 2)
  let embedR₀ : R₀ →ₐ[C] MvPolynomial (Fin 2 × Fin 2) C :=
    MvPolynomial.aeval (fun i : Fin 3 ↦ match i with
      | 0 => MvPolynomial.X (0, 0)
      | 1 => MvPolynomial.X (1, 0)
      | 2 => MvPolynomial.X (1, 1))
  let fromPoly : Polynomial R₀ →+* MvPolynomial (Fin 2 × Fin 2) C :=
    (Polynomial.evalRingHom (MvPolynomial.X (0, 1))).comp (Polynomial.mapRingHom embedR₀.toRingHom)
  have hembed : ∀ i : Fin 3, embedR₀ (MvPolynomial.X i) = match i with
      | 0 => MvPolynomial.X (0, 0)
      | 1 => MvPolynomial.X (1, 0)
      | 2 => MvPolynomial.X (1, 1) := fun i ↦ by
    change (MvPolynomial.aeval _) (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X]
  have hleft : ∀ p : MvPolynomial (Fin 2 × Fin 2) C, fromPoly (toPoly p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp [toPoly, fromPoly, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p ij hp =>
      rw [map_mul, map_mul, hp]
      congr 1
      rcases ij with ⟨i, j⟩
      rcases fin2_cases i with rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;>
        simp [toPoly, fromPoly, hembed]
  obtain ⟨Q, r, hQr⟩ := mvpoly_det_div_step (toPoly P).natDegree (toPoly P) le_rfl
  have hr0 : MvPolynomial.X 1 * r = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero, map_mul, MvPolynomial.eval_X]
    by_cases hv1 : v 1 = 0
    · simp [hv1]
    · have heval_toPoly : ∀ f : MvPolynomial (Fin 2 × Fin 2) C,
          Polynomial.eval ((v 0 * v 2 - 1) / v 1)
            (Polynomial.map (MvPolynomial.eval v) (toPoly f)) =
          MvPolynomial.eval (fun ij : Fin 2 × Fin 2 ↦ match ij with
            | (0, 0) => v 0
            | (0, 1) => (v 0 * v 2 - 1) / v 1
            | (1, 0) => v 1
            | (1, 1) => v 2) f := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C a =>
          dsimp [toPoly, R₀]
          simp [MvPolynomial.algebraMap_eq]
        | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
        | mul_X p ij hp =>
          rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]
          congr 1
          rcases ij with ⟨i, j⟩
          rcases fin2_cases i with rfl | rfl <;>
            rcases fin2_cases j with rfl | rfl <;>
            simp [toPoly]
      have hQr_eval := congrArg (fun g : Polynomial R₀ ↦
        Polynomial.eval ((v 0 * v 2 - 1) / v 1) (Polynomial.map (MvPolynomial.eval v) g)) hQr
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, map_pow, map_sub, map_mul, map_one, MvPolynomial.eval_X] at hQr_eval
      rw [heval_toPoly P, hP (v 0) (v 1) (v 2) hv1, mul_zero] at hQr_eval
      have hdet0 : v 0 * v 2 - 1 - v 1 * ((v 0 * v 2 - 1) / v 1) = 0 := by
        rw [mul_div_cancel₀ _ hv1, sub_self]
      rw [hdet0, mul_zero, zero_add] at hQr_eval
      rw [← hQr_eval, mul_zero]
  have hr_eq : r = 0 := (mul_eq_zero.mp hr0).resolve_left (MvPolynomial.X_ne_zero 1)
  rw [hr_eq, map_zero, add_zero] at hQr
  have hfrom := congrArg fromPoly hQr
  rw [map_mul, map_mul, hleft P] at hfrom
  have hfrom_X1 : fromPoly (Polynomial.C (MvPolynomial.X 1 ^ (toPoly P).natDegree)) =
      MvPolynomial.X (1, 0) ^ (toPoly P).natDegree := by
    simp [fromPoly, hembed]
  have hfrom_det : fromPoly (Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 2 - 1) -
      Polynomial.C (MvPolynomial.X 1) * Polynomial.X) =
      Matrix.det (Matrix.mvPolynomialX (Fin 2) (Fin 2) C) - 1 := by
    rw [Matrix.det_fin_two]
    simp [fromPoly, hembed, Matrix.mvPolynomialX]
    ring
  rw [hfrom_X1, hfrom_det] at hfrom
  exact mvpoly_cancel_X10_dvd_det_sub_one (toPoly P).natDegree P (fromPoly Q) hfrom

private lemma mem_quotientPointsSubgroup_of_shear_pow {C : Type u} [Field C] [CharZero C]
    {A : Matrix.GeneralLinearGroup (Fin 2) (RatFunc C)}
    (f : C → Matrix.GeneralLinearGroup (Fin 2) C)
    (hf1 : (TauCeti.GeneralLinear.pointsMulEquiv 2).symm (f 1) ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (coeffGroupHopfIdeal A)
        (CommAlgCat.of C C))
    (hfpow : ∀ k : ℕ, f (k : C) = f 1 ^ k)
    (hfeval : ∃ g : Fin 2 × Fin 2 → Polynomial C, ∀ t : C,
      (fun ij : Fin 2 × Fin 2 ↦ (f t : Matrix (Fin 2) (Fin 2) C) ij.1 ij.2) =
        fun ij ↦ (g ij).eval t)
    (s : C) :
    (TauCeti.GeneralLinear.pointsMulEquiv 2).symm (f s) ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (coeffGroupHopfIdeal A)
        (CommAlgCat.of C C) := by
  obtain ⟨g, hg⟩ := hfeval
  set G := TauCeti.CommHopfAlgCat.quotientPointsSubgroup
    (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (coeffGroupHopfIdeal A) (CommAlgCat.of C C)
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro y hy
  obtain ⟨P, m, hy_eq⟩ := coordinateHopfAlgebra_exists_num_pow_det 2 y
  rw [eval_coordinateHopfAlgebra_eq_zero_iff 2 y P m hy_eq]
  let Q : Polynomial C := MvPolynomial.aeval g P
  have hQ_eval : ∀ t : C, Q.eval t = MvPolynomial.eval
      (fun ij : Fin 2 × Fin 2 ↦ (f t : Matrix (Fin 2) (Fin 2) C) ij.1 ij.2) P := fun t ↦ by
    rw [hg t]
    exact aeval_eval_eq g P t
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q ?_
    refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hQ_eval (k : C)]
    have hk : (TauCeti.GeneralLinear.pointsMulEquiv 2).symm (f (k : C)) ∈ G := by
      rw [hfpow k, map_pow]
      exact G.pow_mem hf1 k
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hk
    exact (eval_coordinateHopfAlgebra_eq_zero_iff 2 y P m hy_eq (f (k : C))).mp (hk y hy)
  rw [← hQ_eval s, hQ0, Polynomial.eval_zero]

theorem coeffGroupHopfIdeal_slTwoExA (C : Type u) [Field C] [CharZero C] :
    coeffGroupHopfIdeal (slTwoExA C) = slTwoHopfIdeal C := by
  apply le_antisymm
  · intro x hx
    set G := TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) (coeffGroupHopfIdeal (slTwoExA C))
      (CommAlgCat.of C C)
    have ⟨hu1, hv1⟩ := slTwoExA_eval_one_and_two (C := C)
    have hu_all : ∀ s : C, (TauCeti.GeneralLinear.pointsMulEquiv 2).symm (uPlus C s) ∈ G :=
      mem_quotientPointsSubgroup_of_shear_pow (uPlus C) hu1
        (fun k ↦ by simp)
        ⟨fun ij ↦ match ij with
            | (0, 0) => 1 | (0, 1) => Polynomial.X | (1, 0) => 0 | (1, 1) => 1,
          fun t ↦ by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp⟩
    have hv_all : ∀ s : C, (TauCeti.GeneralLinear.pointsMulEquiv 2).symm (uMinus C s) ∈ G :=
      mem_quotientPointsSubgroup_of_shear_pow (uMinus C) hv1
        (fun k ↦ by simp)
        ⟨fun ij ↦ match ij with
            | (0, 0) => 1 | (0, 1) => 0 | (1, 0) => Polynomial.X | (1, 1) => 1,
          fun t ↦ by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp⟩
    obtain ⟨P, m, hx_eq⟩ := coordinateHopfAlgebra_exists_num_pow_det 2 x
    have hP_vanish : ∀ a c d : C, c ≠ 0 →
        MvPolynomial.eval (fun ij : Fin 2 × Fin 2 ↦
          match ij with
          | (0, 0) => a
          | (0, 1) => (a * d - 1) / c
          | (1, 0) => c
          | (1, 1) => d) P = 0 := by
      intro a c d hc
      let M : Matrix.GeneralLinearGroup (Fin 2) C :=
        uPlus C ((a - 1) / c) * uMinus C c * uPlus C ((d - 1) / c)
      have hM_mem : (TauCeti.GeneralLinear.pointsMulEquiv 2).symm M ∈ G := by
        rw [map_mul, map_mul]
        exact G.mul_mem (G.mul_mem (hu_all _) (hv_all _)) (hu_all _)
      rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hM_mem
      have hMx := (eval_coordinateHopfAlgebra_eq_zero_iff 2 x P m hx_eq M).mp (hM_mem x hx)
      have hM_entries : (fun ij : Fin 2 × Fin 2 ↦ (M : Matrix (Fin 2) (Fin 2) C) ij.1 ij.2) =
          fun ij : Fin 2 × Fin 2 ↦ match ij with
            | (0, 0) => a | (0, 1) => (a * d - 1) / c | (1, 0) => c | (1, 1) => d := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;>
          simp only [M, Matrix.GeneralLinearGroup.coe_mul, uPlus_coe, uMinus_coe]
        · simp [Matrix.mul_apply]; field_simp; ring
        · simp [Matrix.mul_apply]; field_simp; ring
        · simp [Matrix.mul_apply]
        · simp [Matrix.mul_apply]; field_simp; ring
      rwa [← hM_entries]
    have hP_mem := mvpoly_vanishing_on_bigCell_mem_det_sub_one P hP_vanish
    let φ : TauCeti.MatrixMonoid.CoordinateRing C (Fin 2) →+*
        TauCeti.GeneralLinear.coordinateHopfAlgebra C 2 :=
      (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv C 2).toRingHom.comp
        (TauCeti.GeneralLinear.coordinateRingMap C 2).toRingHom
    have hdet_eq : φ (Matrix.det (Matrix.mvPolynomialX (Fin 2) (Fin 2) C)) =
        (TauCeti.GeneralLinear.determinantGroupLike C 2 :
          TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) := by
      dsimp [φ]
      rw [← TauCeti.GeneralLinear.det_localizedGenericMatrix,
        ← TauCeti.GeneralLinear.determinantGroupLike_val]
    have hdet_ideal : (TauCeti.GeneralLinear.determinantGroupLike C 2 :
        TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) - 1 ∈ (slTwoHopfIdeal C).toIdeal := by
      rw [TauCeti.SpecialLinear.definingHopfIdeal_toIdeal]
      exact Ideal.subset_span rfl
    have hx_det_mem : x * (TauCeti.GeneralLinear.determinantGroupLike C 2 :
        TauCeti.GeneralLinear.coordinateHopfAlgebra C 2) ^ m ∈ (slTwoHopfIdeal C).toIdeal := by
      rw [hx_eq]
      change φ P ∈ (slTwoHopfIdeal C).toIdeal
      rw [Ideal.mem_span_singleton] at hP_mem
      obtain ⟨Q, hQ⟩ := hP_mem
      rw [hQ, map_mul, map_sub, map_one, hdet_eq]
      exact Ideal.mul_mem_right (φ Q) _ hdet_ideal
    exact ideal_mem_of_det_pow_mul 2 (slTwoHopfIdeal C) x m hdet_ideal hx_det_mem
  · exact le_coeffGroupHopfIdeal_of_mem (slTwoExA_mem_slTwo C)

/-! ### Section 4.2: Realization of $\mathrm{GL}_1 = \mathbb{G}_m$ -/

/-- The $\mathrm{GL}_1(C(x))$-matrix $A(x) = (1 + t^2 / x^2)$ of §4.2. -/
@[expose] noncomputable def glOneExA (C : Type*) [Field C] (t : C) :
    Matrix.GeneralLinearGroup (Fin 1) (RatFunc C) :=
  let q : RatFunc C := 1 + RatFunc.C (t ^ 2) / RatFunc.X ^ 2
  have hq : q ≠ 0 := by
    intro h0
    have hpoly : algebraMap (Polynomial C) (RatFunc C)
        (Polynomial.X ^ 2 + Polynomial.C (t ^ 2)) /
        algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 2) = q := by
      simp [q, map_add, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, add_div,
        div_self (pow_ne_zero 2 (ratFunc_X_ne_zero C))]
    have hdiv0 : algebraMap (Polynomial C) (RatFunc C)
        (Polynomial.X ^ 2 + Polynomial.C (t ^ 2)) /
        algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 2) = 0 := hpoly.trans h0
    have hnum0 : algebraMap (Polynomial C) (RatFunc C)
        (Polynomial.X ^ 2 + Polynomial.C (t ^ 2)) = 0 :=
      (div_eq_zero_iff.mp hdiv0).resolve_right
        (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero))
    have hp0 : Polynomial.X ^ 2 + Polynomial.C (t ^ 2) = 0 :=
      RatFunc.algebraMap_injective C (hnum0.trans (map_zero _).symm)
    have hc2 := congrArg (fun p : Polynomial C ↦ p.coeff 2) hp0
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ by cases h), add_zero,
      Polynomial.coeff_zero] at hc2
    exact one_ne_zero hc2
  ⟨!![q], !![q⁻¹],
    by ext i j; fin_cases i; fin_cases j; simp [mul_inv_cancel₀ hq],
    by ext i j; fin_cases i; fin_cases j; simp [inv_mul_cancel₀ hq]⟩

@[simp]
theorem glOneExA_apply {C : Type*} [Field C] (t : C) :
    (glOneExA C t : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0 =
      1 + RatFunc.C (t ^ 2) / RatFunc.X ^ 2 := rfl

lemma glOneExA_ne_zero {C : Type*} [Field C] (t : C) :
    (glOneExA C t : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0 ≠ 0 := by
  have hdet : (glOneExA C t : Matrix (Fin 1) (Fin 1) (RatFunc C)).det ≠ 0 :=
    (Matrix.isUnits_det_units (glOneExA C t)).ne_zero
  simpa [Matrix.det_fin_one] using hdet

lemma hasNoPoleAt_glOneExA {C : Type*} [Field C] (t : C) {s : C}
    (hs0 : s ≠ 0) (hst : s ^ 2 + t ^ 2 ≠ 0) :
    (∀ i j : Fin 1, HasNoPoleAt s ((glOneExA C t : Matrix (Fin 1) (Fin 1) (RatFunc C)) i j)) ∧
      (∀ i j : Fin 1,
        HasNoPoleAt s ((↑(glOneExA C t)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc C)) i j)) := by
  have hA00 : HasNoPoleAt s (1 + RatFunc.C (t ^ 2) / RatFunc.X ^ 2) :=
    hasNoPoleAt_add (hasNoPoleAt_one s) (hasNoPoleAt_C_div_X_pow hs0 (t ^ 2) 2)
  have hinv_eq : (↑(glOneExA C t)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc C)) 0 0 =
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 2) /
        algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 2 + Polynomial.C (t ^ 2)) := by
    change (1 + RatFunc.C (t ^ 2) / RatFunc.X ^ 2)⁻¹ = _
    have hX2_ne : algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 2) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero)
    have hden_ne :
        algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 2 + Polynomial.C (t ^ 2)) ≠
        0 := RatFunc.algebraMap_ne_zero fun h0 ↦ by
      have hc2 := congrArg (fun p : Polynomial C ↦ p.coeff 2) h0
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ by cases h), add_zero,
        Polynomial.coeff_zero] at hc2
      exact one_ne_zero hc2
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C,
      ← map_pow (algebraMap (Polynomial C) (RatFunc C)) Polynomial.X 2,
      map_add (algebraMap (Polynomial C) (RatFunc C)) (Polynomial.X ^ 2) (Polynomial.C (t ^ 2))]
    have hden_ne' : algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 2) +
        algebraMap (Polynomial C) (RatFunc C) (Polynomial.C (t ^ 2)) ≠ 0 := by
      rw [← map_add]; exact hden_ne
    field_simp [hX2_ne, hden_ne']
  constructor
  · intro i j; fin_cases i; fin_cases j; exact hA00
  · intro i j
    rcases Fin.eq_zero i with rfl
    rcases Fin.eq_zero j with rfl
    rw [hinv_eq]
    refine hasNoPoleAt_div _ _ ?_
    simpa using hst

theorem poleSet_glOneExA_subset {C : Type*} [Field C] (t : C) :
    ∀ s ∈ poleSet (glOneExA C t), s = 0 ∨ s ^ 2 + t ^ 2 = 0 := by
  intro s hs
  by_contra h
  push Not at h
  have ⟨h1, h2⟩ := hasNoPoleAt_glOneExA t h.1 h.2
  rw [mem_poleSet_iff] at hs
  obtain ⟨i, j, hij | hij⟩ := hs
  · exact hij (h1 i j)
  · exact hij (h2 i j)

theorem hasZeroFirstJetAtInfty_glOneExA {C : Type*} [Field C] (t : C) :
    HasZeroFirstJetAtInfty (glOneExA C t : Matrix (Fin 1) (Fin 1) (RatFunc C))
      (1 : Matrix (Fin 1) (Fin 1) C) := by
  rw [hasZeroFirstJetAtInfty_iff]
  intro i j
  rcases Fin.eq_zero i with rfl
  rcases Fin.eq_zero j with rfl
  simp only [glOneExA_apply, Matrix.one_apply_eq, map_one, add_sub_cancel_left,
    isOrderMinusTwo_iff_zero_or_intDegree_le]
  by_cases ht : t = 0
  · left; simp [ht]
  · right
    rw [intDegree_C_mul_X_pow_inv (pow_ne_zero 2 ht) 2]
    norm_num

theorem isRigidityHypothesis_glOneExA {C : Type u} [Field C] [CharZero C]
    {t : C} (ht : t ^ 3 = 2) :
    IsRigidityHypothesis
      (⊥ : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1))
      ⟨(TauCeti.GeneralLinear.pointsMulEquiv 1).symm (glOneExA C t), by
        rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; simp⟩ := by
  rw [isRigidityHypothesis_iff]
  refine ⟨1, ?_, ?_, ?_⟩
  · have h1 : liftSubgroupPoint
        (⊥ : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1))
        (1 : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) ⊥ (CommAlgCat.of C C)) = 1 := by
      apply TauCeti.CommHopfAlgCat.quotientPointsHom_injective
      rw [quotientPointsHom_liftSubgroupPoint, map_one]
      rfl
    rw [h1]
    exact TauCeti.HopfAlgebra.isSemisimplePoint_one
  · simpa [TauCeti.GeneralLinear.pointsMulEquiv_apply] using hasZeroFirstJetAtInfty_glOneExA t
  · exact not_one_mem_span_rat_of_pole_eq_t2 ht (fun s hs ↦ poleSet_glOneExA_subset t s (by
      simpa using hs))

theorem coeffGroupHopfIdeal_glOneExA {C : Type u} [Field C] [CharZero C]
    {t : C} (ht : t ^ 3 = 2) :
    coeffGroupHopfIdeal (glOneExA C t) = ⊥ := by
  have ht0 : t ≠ 0 := fun h0 ↦ two_ne_zero (by simpa [h0] using ht.symm)
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨P, m, hx_eq⟩ := coordinateHopfAlgebra_exists_num_pow_det 1 x
  let Q : Polynomial C := MvPolynomial.aeval (fun _ : Fin 1 × Fin 1 ↦ Polynomial.X) P
  have hQ_eval : ∀ c : C, Q.eval c = MvPolynomial.eval (fun _ : Fin 1 × Fin 1 ↦ c) P := by
    intro c
    simpa [Q] using aeval_eval_eq (fun _ : Fin 1 × Fin 1 ↦ Polynomial.X) P c
  have hQ_inf : ∀ k : ℕ, Q.eval (1 + t ^ 2 / ((k + 1 : ℕ) : C) ^ 2) = 0 := by
    intro k
    have hs0 : ((k + 1 : ℕ) : C) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hst : ((k + 1 : ℕ) : C) ^ 2 + t ^ 2 ≠ 0 := by
      intro h0
      have hsq : t ^ 2 = -((k + 1 : ℕ) : C) ^ 2 :=
        eq_neg_of_add_eq_zero_left (add_comm (((k + 1 : ℕ) : C) ^ 2) (t ^ 2) ▸ h0)
      have h6 : (t ^ 3) ^ 2 = (-((k + 1 : ℕ) : C) ^ 2) ^ 3 := by rw [← hsq]; ring
      rw [ht] at h6
      have h6' : ((k + 1 : ℕ) : C) ^ 6 + 4 = 0 := by
        calc
          ((k + 1 : ℕ) : C) ^ 6 + 4 = -((-((k + 1 : ℕ) : C) ^ 2) ^ 3) + (2 : C) ^ 2 := by ring
          _ = 0 := by rw [← h6]; ring
      have hnat : (((k + 1) ^ 6 + 4 : ℕ) : C) = 0 := by
        simpa [Nat.cast_add, Nat.cast_pow] using h6'
      exact Nat.cast_ne_zero.mpr (by positivity) hnat
    have ⟨hAs, hAinvs⟩ := hasNoPoleAt_glOneExA t hs0 hst
    have hval_s : localEvalHom ((k + 1 : ℕ) : C) ⟨1 + RatFunc.C (t ^ 2) / RatFunc.X ^ 2,
        mem_localRingAt.mpr (hAs 0 0)⟩ = 1 + t ^ 2 / ((k + 1 : ℕ) : C) ^ 2 := by
      have heq : 1 + RatFunc.C (t ^ 2) / RatFunc.X ^ 2 =
          algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 2 + Polynomial.C (t ^ 2)) /
            algebraMap (Polynomial C) (RatFunc C) (Polynomial.X ^ 2) := by
        simp [map_add, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, add_div,
          div_self (pow_ne_zero 2 (ratFunc_X_ne_zero C))]
      rw [localEvalHom_eq_div_of_eq ((k + 1 : ℕ) : C) _ _ heq (by simpa using pow_ne_zero 2 hs0)]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      field_simp
    have hu_ne : 1 + t ^ 2 / ((k + 1 : ℕ) : C) ^ 2 ≠ 0 := by
      intro h0
      apply hst
      have := congrArg (fun z : C ↦ z * ((k + 1 : ℕ) : C) ^ 2) h0
      rw [zero_mul, add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hs0)] at this
      linear_combination this
    let M : Matrix.GeneralLinearGroup (Fin 1) C :=
      ⟨!![1 + t ^ 2 / ((k + 1 : ℕ) : C) ^ 2], !![(1 + t ^ 2 / ((k + 1 : ℕ) : C) ^ 2)⁻¹],
        by
          ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
          simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
            Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val_zero, Matrix.one_apply_eq]
          exact mul_inv_cancel₀ hu_ne,
        by
          ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
          simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
            Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val_zero, Matrix.one_apply_eq]
          exact inv_mul_cancel₀ hu_ne⟩
    have hpt := eval_at_localRing_eq_zero_of_mem_coeffGroup (glOneExA C t)
      ((k + 1 : ℕ) : C) hAs hAinvs
    have hM_pt : (TauCeti.GeneralLinear.pointsMulEquiv 1).symm M ∈
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) (coeffGroupHopfIdeal (glOneExA C t))
          (CommAlgCat.of C C) := by
      convert hpt using 2
      ext i j; rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
      rw [Matrix.GeneralLinearGroup.map_apply]
      exact hval_s.symm
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hM_pt
    have hxM := (eval_coordinateHopfAlgebra_eq_zero_iff 1 x P m hx_eq M).mp (hM_pt x hx)
    have hfun : (fun _ : Fin 1 × Fin 1 ↦ 1 + t ^ 2 / ((k + 1 : ℕ) : C) ^ 2) =
        (fun ij : Fin 1 × Fin 1 ↦ (M : Matrix (Fin 1) (Fin 1) C) ij.1 ij.2) := by
      ext ⟨i, j⟩
      rcases Fin.eq_zero i with rfl
      rcases Fin.eq_zero j with rfl
      rfl
    rw [hQ_eval, hfun, hxM]
  have hinj : Function.Injective (fun k : ℕ ↦ 1 + t ^ 2 / ((k + 1 : ℕ) : C) ^ 2) := by
    intro a b hab
    have hdiv : t ^ 2 / ((a + 1 : ℕ) : C) ^ 2 = t ^ 2 / ((b + 1 : ℕ) : C) ^ 2 :=
      add_left_cancel hab
    have hsq : ((a + 1 : ℕ) : C) ^ 2 = ((b + 1 : ℕ) : C) ^ 2 := by
      have ha0 : ((a + 1 : ℕ) : C) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
      have hb0 : ((b + 1 : ℕ) : C) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
      have h1 := congrArg (fun z : C ↦ (t ^ 2)⁻¹ * z) hdiv
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 ht0), one_mul, one_mul] at h1
      rw [inv_eq_one_div, inv_eq_one_div, div_eq_div_iff ha0 hb0, one_mul, one_mul] at h1
      exact h1.symm
    have hnat : ((a + 1) ^ 2 : ℕ) = (b + 1) ^ 2 := by
      apply Nat.cast_injective (R := C)
      rw [Nat.cast_pow, Nat.cast_pow]
      exact hsq
    nlinarith
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q
    ((Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨k, rfl⟩; exact hQ_inf k))
  have hP0 : P = 0 := by
    have hrec : P = Polynomial.aeval (MvPolynomial.X (0, 0)) Q := by
      dsimp [Q]
      clear hx_eq hQ_eval hQ_inf hQ0
      induction P using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
      | add p q hp hq =>
        rw [map_add, map_add, ← hp, ← hq]
      | mul_X p ij hp =>
        rcases ij with ⟨i, j⟩
        rcases Fin.eq_zero i with rfl; rcases Fin.eq_zero j with rfl
        rw [map_mul, MvPolynomial.aeval_X, map_mul, Polynomial.aeval_X, ← hp]
    rw [hrec, hQ0, map_zero]
  rw [hP0, map_zero, map_zero] at hx_eq
  rw [TauCeti.HopfIdeal.mem_bot]
  have hunit : IsUnit (TauCeti.GeneralLinear.determinantGroupLike C 1 :
      TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) := by
    refine ⟨⟨_, (TauCeti.GeneralLinear.determinantGroupLike C 1)⁻¹.val, ?_, ?_⟩, rfl⟩
    · rw [← GroupLike.val_mul, mul_inv_cancel, GroupLike.val_one]
    · rw [← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one]
  exact (hunit.pow m).mul_left_eq_zero.mp hx_eq


end

end Papers.arxiv_2611_11397
