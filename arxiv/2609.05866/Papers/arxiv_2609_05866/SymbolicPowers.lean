module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hoa Dinh, "Demailly's Conjecture in
   Quantum Language and Its Solution", arXiv:2609.05866 (v2), https://arxiv.org/abs/2609.05866.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.SymbolicPower
public import PaperLib.RingTheory.MvPolynomial.Apolarity
public import Mathlib.Analysis.Subadditive
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Projective Fat-Point Ideals, Uniform Symbolic Powers, and Waldschmidt Constants

Formalizes the projective algebraic foundation for Trung Hoa Dinh, *Demailly's Conjecture in
Quantum Language and Its Solution* (`arXiv:2609.05866v2`), under standard Lean axioms:

1. Condensate-point coordinates (`nonZeroDeg`), `(projPointIdeal [e₀])^m`, and `linearSubst`.
2. Fat-point ideals `fatPointIdeal P m`, `I(P)^{(m)} = I(P)^m`, and `I(Z)^{(m)} = ⋂_{P∈Z} I(P)^m`.
3. Initial degree `initialDegree I`, nontriviality in `ℙ^n(K)` (`n ≥ 1`), subadditivity of
   `α(I(Z)^{(r)})`, and Fekete convergence to `waldschmidtConstant I(Z)`.
-/

public section

namespace Papers.arxiv_2609_05866

open MvPolynomial Matrix

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Condensate-Point Coordinates and Linear Coordinate Changes -/

/-- Sum of non-condensate occupation numbers `∑_{j=1}^n α_j` for a multi-index `α`. -/
def nonZeroDeg {n : ℕ} (α : Fin (n + 1) →₀ ℕ) : ℕ :=
  ∑ j : Fin n, α j.succ

/-- Definitional expansion of `nonZeroDeg α`. -/
theorem nonZeroDeg_def {n : ℕ} (α : Fin (n + 1) →₀ ℕ) :
    nonZeroDeg α = ∑ j : Fin n, α j.succ := (rfl)

@[simp, grind =]
theorem nonZeroDeg_add {n : ℕ} (α β : Fin (n + 1) →₀ ℕ) :
    nonZeroDeg (α + β) = nonZeroDeg α + nonZeroDeg β := by
  simp [nonZeroDeg_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem nonZeroDeg_zero {n : ℕ} : nonZeroDeg (0 : Fin (n + 1) →₀ ℕ) = 0 := by
  simp [nonZeroDeg_def]

@[simp, grind =]
theorem nonZeroDeg_single_zero {n : ℕ} (k : ℕ) :
    nonZeroDeg (Finsupp.single (0 : Fin (n + 1)) k) = 0 := by
  simp [nonZeroDeg_def, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _)]

@[simp, grind =]
theorem nonZeroDeg_single_succ {n : ℕ} (j : Fin n) (k : ℕ) :
    nonZeroDeg (Finsupp.single j.succ k) = k := by
  simp [nonZeroDeg_def, Finsupp.single_apply, Fin.succ_inj]

/-- Total degree splits as `α 0 + nonZeroDeg α`. -/
theorem degree_eq_apply_zero_add_nonZeroDeg {n : ℕ} (α : Fin (n + 1) →₀ ℕ) :
    α.degree = α 0 + nonZeroDeg α := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, nonZeroDeg_def]

private lemma eval_single_zero_monomial {K : Type*} [Field K] (n : ℕ) (α : Fin (n + 1) →₀ ℕ)
    (c : K) :
    eval (Pi.single (0 : Fin (n + 1)) (1 : K)) (monomial α c) =
      if nonZeroDeg α = 0 then c else 0 := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ,
    Pi.single_eq_same, one_pow, one_mul]
  by_cases h : nonZeroDeg α = 0
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
    have hall : ∀ j : Fin n, α j.succ = 0 :=
      fun j ↦ (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
    rw [Finset.prod_eq_one fun j _ ↦ by rw [hall j, pow_zero], mul_one]
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
    obtain ⟨j, hj⟩ : ∃ j : Fin n, α j.succ ≠ 0 := by
      by_contra! hall; exact h (Finset.sum_eq_zero fun j _ ↦ hall j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), zero_pow hj]), mul_zero]

/-- Homogeneous-component vanishing at `P.rep` agrees with vanishing at any nonzero
representative `v` of `P`. -/
theorem eval_homogeneousComponent_eq_zero_iff_of_mk_eq {σ K : Type*} [Field K]
    {v : σ → K} (hv : v ≠ 0) {P : Projectivization K (σ → K)}
    (hP : Projectivization.mk K v hv = P) (d : ℕ) (g : MvPolynomial σ K) :
    eval P.rep (homogeneousComponent d g) = 0 ↔ eval v (homogeneousComponent d g) = 0 := by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K P.rep v P.rep_ne_zero hv).mp
    (P.mk_rep.trans hP.symm)
  have hsmul : eval (u • v) (homogeneousComponent d g) =
      (u : K) ^ d * eval v (homogeneousComponent d g) := by
    simpa only [Units.smul_def] using
      (homogeneousComponent_isHomogeneous d g).eval_smul (u : K) v
  rw [← hu, hsmul]; simp [pow_ne_zero d u.ne_zero]

private lemma mem_projPointIdeal_single_zero_iff_support {K : Type*} [Field K] (n : ℕ)
    (g : MvPolynomial (Fin (n + 1)) K) :
    g ∈ projPointIdeal (Projectivization.mk K (Pi.single (0 : Fin (n + 1)) (1 : K))
      (Function.ne_iff.mpr ⟨0, by simp⟩)) ↔ ∀ α ∈ g.support, 1 ≤ nonZeroDeg α := by
  set e0 : Fin (n + 1) → K := Pi.single 0 1
  have he0 : e0 ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [e0]⟩
  constructor
  · intro hg α hα; by_contra! hlt
    have h0 : nonZeroDeg α = 0 := by omega
    have hcomp : eval e0 (homogeneousComponent α.degree g) = 0 :=
      (eval_homogeneousComponent_eq_zero_iff_of_mk_eq he0 rfl α.degree g).mp
        (mem_projPointIdeal_iff.mp hg α.degree)
    rw [homogeneousComponent_apply, map_sum] at hcomp
    have hsum : ∑ β ∈ g.support with β.degree = α.degree, eval e0 (monomial β (g.coeff β)) =
        g.coeff α := by
      rw [Finset.sum_eq_single α]
      · simp [e0, eval_single_zero_monomial, h0]
      · intro β hβ hβα
        have hβdeg : β.degree = α.degree := (Finset.mem_filter.mp hβ).2
        have hβ0 : nonZeroDeg β ≠ 0 := fun h0' ↦ hβα <| by
          ext i; cases i using Fin.cases with
          | zero =>
            have := degree_eq_apply_zero_add_nonZeroDeg β
            have := degree_eq_apply_zero_add_nonZeroDeg α; omega
          | succ j =>
            rw [(Finset.sum_eq_zero_iff.mp h0') j (Finset.mem_univ j),
              (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)]
        simp [e0, eval_single_zero_monomial, hβ0]
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨hα, rfl⟩))
    rw [hsum] at hcomp; exact mem_support_iff.mp hα hcomp
  · intro hsupp; rw [mem_projPointIdeal_iff]; intro d
    rw [eval_homogeneousComponent_eq_zero_iff_of_mk_eq he0 rfl d g,
      homogeneousComponent_apply, map_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have h1 := hsupp α (Finset.mem_filter.mp hα).1
    simp [e0, eval_single_zero_monomial, show nonZeroDeg α ≠ 0 by omega]

private lemma monomial_mem_projPointIdeal_single_zero_pow {K : Type*} [Field K] (n : ℕ) :
    ∀ (m : ℕ) (α : Fin (n + 1) →₀ ℕ) (c : K), m ≤ nonZeroDeg α →
      monomial α c ∈ (projPointIdeal (Projectivization.mk K
        (Pi.single (0 : Fin (n + 1)) (1 : K)) (Function.ne_iff.mpr ⟨0, by simp⟩))).toIdeal ^ m
  | 0, _, _, _ => by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | m + 1, α, c, hm => by
    obtain ⟨j, hj⟩ : ∃ j : Fin n, 1 ≤ α j.succ := by
      by_contra! hall
      have hsum : nonZeroDeg α = 0 := Finset.sum_eq_zero fun j _ ↦ by have := hall j; omega
      omega
    let β : Fin (n + 1) →₀ ℕ := α - Finsupp.single j.succ 1
    have hα_eq : α = Finsupp.single j.succ 1 + β := by
      ext i; by_cases hi : i = j.succ
      · subst hi
        simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [β, hi]
    have hβ_deg : m ≤ nonZeroDeg β := by
      have hd := congrArg nonZeroDeg hα_eq
      rw [nonZeroDeg_add, nonZeroDeg_single_succ] at hd
      omega
    have hXj : (X j.succ : MvPolynomial (Fin (n + 1)) K) ∈
        (projPointIdeal (Projectivization.mk K (Pi.single (0 : Fin (n + 1)) (1 : K))
          (Function.ne_iff.mpr ⟨0, by simp⟩))).toIdeal := by
      rw [HomogeneousIdeal.mem_iff,
        mem_projPointIdeal_iff_of_isHomogeneous (Function.ne_iff.mpr ⟨0, by simp⟩) rfl
          (isHomogeneous_X K j.succ), eval_X, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
    rw [hα_eq, ← one_mul c, ← monomial_mul_monomial, pow_succ']
    exact Ideal.mul_mem_mul hXj (monomial_mem_projPointIdeal_single_zero_pow n m β c hβ_deg)

private def nonZeroDegIdeal (K : Type*) [Field K] (n m : ℕ) :
    Ideal (MvPolynomial (Fin (n + 1)) K) where
  carrier := { f | ∀ α ∈ f.support, m ≤ nonZeroDeg α }
  add_mem' hf hg α hα := (Finset.mem_union.mp (support_add hα)).elim (hf α) (hg α)
  zero_mem' α hα := by simp at hα
  smul_mem' p {f} hf α hα := by
    rw [smul_eq_mul] at hα
    obtain ⟨_, _, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul p f hα)
    rw [← hadd, nonZeroDeg_add]; exact le_add_of_nonneg_of_le (Nat.zero_le _) (hf γ hγ)

private lemma pow_projPointIdeal_single_zero_le_nonZeroDegIdeal {K : Type*} [Field K]
    (n m : ℕ) :
    (projPointIdeal (Projectivization.mk K (Pi.single (0 : Fin (n + 1)) (1 : K))
      (Function.ne_iff.mpr ⟨0, by simp⟩))).toIdeal ^ m ≤ nonZeroDegIdeal K n m := by
  induction m with
  | zero => rw [pow_zero, Ideal.one_eq_top]; intro _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    rw [pow_succ']
    refine Ideal.mul_le.mpr fun p hp q hq α hα ↦ ?_
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul p q hα)
    have hβ1 := (mem_projPointIdeal_single_zero_iff_support n p).mp
      (HomogeneousIdeal.mem_iff.mp hp) β hβ
    have hγk := ih hq γ hγ
    rw [← hadd, nonZeroDeg_add]; omega

/-- Membership in `(projPointIdeal [e₀])^m`: every monomial in the support of `f` has
non-condensate degree at least `m`. -/
theorem mem_projPointIdeal_single_zero_pow_iff {K : Type*} [Field K] (n m : ℕ)
    (f : MvPolynomial (Fin (n + 1)) K) :
    f ∈ (projPointIdeal (Projectivization.mk K (Pi.single (0 : Fin (n + 1)) (1 : K))
      (Function.ne_iff.mpr ⟨0, by simp⟩))).toIdeal ^ m ↔
      ∀ α ∈ f.support, m ≤ nonZeroDeg α := by
  refine ⟨fun hf ↦ pow_projPointIdeal_single_zero_le_nonZeroDegIdeal n m hf, fun hall ↦ ?_⟩
  rw [f.as_sum]
  exact Ideal.sum_mem _ fun α hα ↦
    monomial_mem_projPointIdeal_single_zero_pow n m α (f.coeff α) (hall α hα)

private noncomputable def swapZeroMat (K : Type*) [Field K] (n : ℕ) (i₀ : Fin (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j ↦ if i = Equiv.swap 0 i₀ j then 1 else 0

private lemma swapZeroMat_mul_self (K : Type*) [Field K] (n : ℕ) (i₀ : Fin (n + 1)) :
    swapZeroMat K n i₀ * swapZeroMat K n i₀ = 1 := by
  ext i j; simp only [Matrix.mul_apply, swapZeroMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap 0 i₀ j)]
  · simp [Equiv.swap_apply_self]
  · intro k _ hk; simp [hk]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private noncomputable def colReplaceMat (K : Type*) [Field K] (n : ℕ) (w : Fin (n + 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j ↦ if j = 0 then w i else if i = j then 1 else 0

private noncomputable def colReplaceInvMat (K : Type*) [Field K] (n : ℕ) (w : Fin (n + 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j ↦ if j = 0 then (if i = 0 then (w 0)⁻¹ else -w i * (w 0)⁻¹) else if i = j then 1 else 0

private lemma colReplaceMat_mul_inv (K : Type*) [Field K] (n : ℕ) {w : Fin (n + 1) → K}
    (hw0 : w 0 ≠ 0) : colReplaceMat K n w * colReplaceInvMat K n w = 1 := by
  ext i j; simp only [Matrix.mul_apply, colReplaceMat, colReplaceInvMat, Matrix.one_apply]
  cases j using Fin.cases with
  | zero => cases i using Fin.cases with
    | zero =>
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0) fun k _ hk ↦ by simp [hk, Ne.symm hk]]
      simp [mul_inv_cancel₀ hw0]
    | succ r =>
      rw [Fin.sum_univ_succ]; simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun k _ hkr ↦ by simp [Ne.symm hkr]]
      simp
  | succ s =>
    rw [Finset.sum_eq_single_of_mem s.succ (Finset.mem_univ s.succ)
      fun k _ hks ↦ by simp [Fin.succ_ne_zero, hks]]
    simp [Fin.succ_ne_zero]

private lemma colReplaceInvMat_mul (K : Type*) [Field K] (n : ℕ) {w : Fin (n + 1) → K}
    (hw0 : w 0 ≠ 0) : colReplaceInvMat K n w * colReplaceMat K n w = 1 := by
  ext i j; simp only [Matrix.mul_apply, colReplaceMat, colReplaceInvMat, Matrix.one_apply]
  cases j using Fin.cases with
  | zero => cases i using Fin.cases with
    | zero =>
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0) fun k _ hk ↦ by simp [hk, Ne.symm hk]]
      simp [inv_mul_cancel₀ hw0]
    | succ r =>
      rw [Fin.sum_univ_succ]; simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun k _ hkr ↦ by simp [Ne.symm hkr]]
      simp [mul_assoc, inv_mul_cancel₀ hw0]
  | succ s =>
    rw [Finset.sum_eq_single_of_mem s.succ (Finset.mem_univ s.succ)
      fun k _ hks ↦ by simp [Fin.succ_ne_zero, hks]]
    simp [Fin.succ_ne_zero]

/-- Any nonzero vector `v : Fin (n + 1) → K` is the image of `Pi.single 0 1` under an invertible
matrix `M`. -/
theorem exists_inv_matrix_mulVec_single_zero {K : Type*} [Field K] (n : ℕ)
    {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    ∃ M Minv : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
      M * Minv = 1 ∧ Minv * M = 1 ∧ M *ᵥ Pi.single 0 1 = v := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), v i₀ ≠ 0 := by by_contra! h; exact hv (funext h)
  let S := swapZeroMat K n i₀
  let w : Fin (n + 1) → K := S *ᵥ v
  have hw0 : w 0 ≠ 0 := by
    have hS : S *ᵥ v = fun i ↦ v (Equiv.swap 0 i₀ i) := by
      ext i; simp only [S, Matrix.mulVec, dotProduct, swapZeroMat]
      rw [Finset.sum_eq_single (Equiv.swap 0 i₀ i)]; · simp
      · intro k _ hk; simp [show i ≠ Equiv.swap 0 i₀ k from
          fun h ↦ hk (by rw [h, Equiv.swap_apply_self])]
      · simp
    simpa [w, hS] using hi₀
  let C := colReplaceMat K n w
  have hC0 : C *ᵥ Pi.single 0 1 = w := by
    ext i; simp only [C, Matrix.mulVec, dotProduct, colReplaceMat]
    rw [Finset.sum_eq_single 0]; · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp
  refine ⟨S * C, colReplaceInvMat K n w * S, ?_, ?_, ?_⟩
  · calc S * C * (colReplaceInvMat K n w * S) = S * (C * colReplaceInvMat K n w) * S := by
          simp [Matrix.mul_assoc]
      _ = 1 := by rw [colReplaceMat_mul_inv K n hw0, Matrix.mul_one, swapZeroMat_mul_self]
  · calc colReplaceInvMat K n w * S * (S * C) = colReplaceInvMat K n w * (S * S) * C := by
          simp [Matrix.mul_assoc]
      _ = 1 := by rw [swapZeroMat_mul_self, Matrix.mul_one, colReplaceInvMat_mul K n hw0]
  · calc (S * C) *ᵥ Pi.single 0 1 = S *ᵥ (C *ᵥ Pi.single 0 1) := by rw [Matrix.mulVec_mulVec]
      _ = (S * S) *ᵥ v := by rw [hC0, Matrix.mulVec_mulVec]
      _ = v := by rw [swapZeroMat_mul_self, Matrix.one_mulVec]

/-- Linear substitution commutes with taking homogeneous components. -/
theorem linearSubst_homogeneousComponent {K : Type*} [CommSemiring K] (n k : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (g : MvPolynomial (Fin (n + 1)) K) :
    homogeneousComponent k (linearSubst M g) = linearSubst M (homogeneousComponent k g) := by
  have hsum : linearSubst M g =
      ∑ r ∈ Finset.range (g.totalDegree + 1), linearSubst M (homogeneousComponent r g) := by
    conv_lhs => rw [← sum_homogeneousComponent g]
    rw [map_sum]
  rw [hsum, map_sum, Finset.sum_eq_single k]
  · exact homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous k g).linearSubst M)
  · intro r _ hrk
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule r _).mpr
      ((homogeneousComponent_isHomogeneous r g).linearSubst M))]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hrk.symm
  · intro hknot
    simp [homogeneousComponent_eq_zero k g (by rw [Finset.mem_range] at hknot; omega)]

/-- Linear coordinate change maps `I([v])^m` onto `I([e₀])^m` when `M *ᵥ e₀ = v`. -/
theorem projPointIdeal_subst_iff {K : Type*} [Field K] (n : ℕ)
    {M Minv : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hMM : M * Minv = 1) (hMinvM : Minv * M = 1)
    {v : Fin (n + 1) → K} (hv : v ≠ 0)
    (hMe0 : M *ᵥ Pi.single (0 : Fin (n + 1)) (1 : K) = v)
    {P : Projectivization K (Fin (n + 1) → K)} (hP : Projectivization.mk K v hv = P) (m : ℕ)
    (f : MvPolynomial (Fin (n + 1)) K) :
    f ∈ (projPointIdeal P).toIdeal ^ m ↔
      linearSubst M f ∈ (projPointIdeal (Projectivization.mk K
        (Pi.single (0 : Fin (n + 1)) (1 : K))
        (Function.ne_iff.mpr ⟨0, by simp⟩))).toIdeal ^ m := by
  let e0 : Fin (n + 1) → K := Pi.single 0 1
  have he0 : e0 ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [e0]⟩
  let P0 := Projectivization.mk K e0 he0
  have hsubst_ideal : ∀ g : MvPolynomial (Fin (n + 1)) K,
      g ∈ projPointIdeal P ↔ linearSubst M g ∈ projPointIdeal P0 := fun g ↦ by
    rw [mem_projPointIdeal_iff, mem_projPointIdeal_iff]; refine forall_congr' fun k ↦ ?_
    rw [eval_homogeneousComponent_eq_zero_iff_of_mk_eq hv hP k g,
      eval_homogeneousComponent_eq_zero_iff_of_mk_eq he0 rfl k (linearSubst M g),
      linearSubst_homogeneousComponent, eval_linearSubst, hMe0]
  have himg : (projPointIdeal P0).toIdeal = (projPointIdeal P).toIdeal.map (linearSubst M) := by
    refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr fun g hg ↦ (hsubst_ideal g).mp hg)
    intro q hq
    have hMinv_q : linearSubst Minv q ∈ projPointIdeal P := by
      rw [hsubst_ideal, ← linearSubst_mul_apply, hMinvM, linearSubst_one, AlgHom.id_apply]
      exact hq
    have hback : linearSubst M (linearSubst Minv q) = q := by
      rw [← linearSubst_mul_apply, hMinvM, linearSubst_one, AlgHom.id_apply]
    rw [← hback]; exact Ideal.mem_map_of_mem _ hMinv_q
  rw [himg, ← Ideal.map_pow]
  refine ⟨fun h ↦ Ideal.mem_map_of_mem _ h, fun h ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := (Ideal.mem_map_iff_of_surjective _ (fun q ↦
    ⟨linearSubst Minv q, by
      rw [← linearSubst_mul_apply, hMinvM, linearSubst_one, AlgHom.id_apply]⟩)).mp h
  have hinj : Function.Injective (linearSubst M) := fun a b hab ↦ by
    have h1 := congrArg (linearSubst Minv) hab
    rw [← linearSubst_mul_apply, ← linearSubst_mul_apply, hMM, linearSubst_one,
      AlgHom.id_apply, AlgHom.id_apply] at h1; exact h1
  rwa [← hinj hgf]

/-! ### 2. Fat-Point Ideals and Uniform Symbolic Powers -/

/-- Fat-point vanishing ideal `I(m) = ⋂_i I(P_i)^{m_i}` for projective points `P_i` and
multiplicities `m_i`. -/
noncomputable def fatPointIdeal {σ K : Type*} [Field K] {ι : Type*}
    (P : ι → Projectivization K (σ → K)) (m : ι → ℕ) : Ideal (MvPolynomial σ K) :=
  ⨅ i : ι, (projPointIdeal (P i)).toIdeal ^ m i

/-- Definitional expansion of `fatPointIdeal P m`. -/
theorem fatPointIdeal_def {σ K : Type*} [Field K] {ι : Type*}
    (P : ι → Projectivization K (σ → K)) (m : ι → ℕ) :
    fatPointIdeal P m = ⨅ i : ι, (projPointIdeal (P i)).toIdeal ^ m i := (rfl)

/-- Membership criterion for `fatPointIdeal P m`. -/
@[simp, grind =]
theorem mem_fatPointIdeal_iff {σ K : Type*} [Field K] {ι : Type*}
    {P : ι → Projectivization K (σ → K)} {m : ι → ℕ} {f : MvPolynomial σ K} :
    f ∈ fatPointIdeal P m ↔ ∀ i : ι, f ∈ (projPointIdeal (P i)).toIdeal ^ m i := by
  rw [fatPointIdeal_def, Ideal.mem_iInf]

/-- `fatPointIdeal P m` is a homogeneous ideal in `MvPolynomial σ K`. -/
theorem isHomogeneous_fatPointIdeal {σ K : Type*} [Field K] {ι : Type*}
    (P : ι → Projectivization K (σ → K)) (m : ι → ℕ) :
    (fatPointIdeal P m).IsHomogeneous (homogeneousSubmodule σ K) := by
  refine Ideal.IsHomogeneous.iInf fun i ↦ ?_
  induction m i with
  | zero => simpa using Ideal.IsHomogeneous.top (homogeneousSubmodule σ K)
  | succ _ ih => simpa [pow_succ] using ih.mul (projPointIdeal (P i)).isHomogeneous

/-- Point-ideal inclusion `I(P) ≤ I(Q)` holds iff `P = Q`. -/
theorem projPointIdeal_le_iff_eq {σ K : Type*} [Field K] {P Q : Projectivization K (σ → K)} :
    (projPointIdeal P).toIdeal ≤ (projPointIdeal Q).toIdeal ↔ P = Q := by
  refine ⟨fun hPQ ↦ ?_, fun h ↦ by subst h; exact le_rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : σ, P.rep i ≠ 0 := by by_contra! h; exact P.rep_ne_zero (funext h)
  have hrel : ∀ j : σ, P.rep j * Q.rep i - P.rep i * Q.rep j = 0 := fun j ↦ by
    let L : MvPolynomial σ K := C (P.rep j) * X i - C (P.rep i) * X j
    have hLhom : L.IsHomogeneous 1 :=
      (isHomogeneous_C_mul_X (P.rep j) i).sub (isHomogeneous_C_mul_X (P.rep i) j)
    have hLP : L ∈ (projPointIdeal P).toIdeal := by
      rw [HomogeneousIdeal.mem_iff,
        mem_projPointIdeal_iff_of_isHomogeneous P.rep_ne_zero P.mk_rep hLhom]
      simp only [L, map_sub, map_mul, eval_C, eval_X]; ring
    have hLQ := hPQ hLP
    rw [HomogeneousIdeal.mem_iff,
      mem_projPointIdeal_iff_of_isHomogeneous Q.rep_ne_zero Q.mk_rep hLhom] at hLQ
    simpa only [L, map_sub, map_mul, eval_C, eval_X] using hLQ
  have hQi : Q.rep i ≠ 0 := fun h0 ↦ Q.rep_ne_zero <| funext fun j ↦ by
    simpa [h0, hi] using hrel j
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨P.rep i / Q.rep i, funext fun j ↦ ?_⟩
  have hj := sub_eq_zero.mp (hrel j)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, ← hj, mul_div_cancel_right₀ _ hQi]

private lemma coeff_filter_monomial {σ K : Type*} [CommSemiring K] (p : MvPolynomial σ K)
    (q : (σ →₀ ℕ) → Prop) [DecidablePred q] (γ : σ →₀ ℕ) :
    (∑ β ∈ p.support with q β, monomial β (p.coeff β)).coeff γ =
      if q γ then p.coeff γ else 0 := by
  classical
  rw [coeff_sum]
  by_cases hγ : γ ∈ p.support.filter q
  · rw [Finset.sum_eq_single γ]; · simp [(Finset.mem_filter.mp hγ).2]
    · intro β _ hβ; simp [coeff_monomial, hβ]
    · intro hnot; exact False.elim (hnot hγ)
  · rw [Finset.sum_eq_zero]
    · simp only [Finset.mem_filter, mem_support_iff, not_and] at hγ
      split_ifs with hq
      · by_contra hne; exact hγ (Ne.symm hne) hq
      · rfl
    · intro β hβ; simp only [coeff_monomial, ite_eq_right_iff]
      rintro rfl; exact False.elim (hγ hβ)

private lemma mem_filter_monomial_support {σ K : Type*} [CommSemiring K]
    {p : MvPolynomial σ K} {q : (σ →₀ ℕ) → Prop} [DecidablePred q] {γ : σ →₀ ℕ}
    (hγ : γ ∈ (∑ β ∈ p.support with q β, monomial β (p.coeff β)).support) :
    γ ∈ p.support ∧ q γ := by
  rw [mem_support_iff, coeff_filter_monomial] at hγ
  split_ifs at hγ with hq
  · exact ⟨mem_support_iff.mpr hγ, hq⟩
  · exact absurd rfl hγ

/-- For every projective point `P : ℙ^n(K)`, symbolic powers of `I(P)` coincide with ordinary
powers: `I(P)^{(m)} = I(P)^m`. -/
theorem projPointIdeal_symbolicPow_eq_pow {K : Type*} [Field K] (n m : ℕ)
    (P : Projectivization K (Fin (n + 1) → K)) [(projPointIdeal P).toIdeal.IsPrime] :
    (projPointIdeal P).toIdeal.symbolicPow m = (projPointIdeal P).toIdeal ^ m := by
  refine le_antisymm ?_ (Ideal.pow_le_symbolicPow _ m)
  obtain ⟨M, Minv, hMM, hMinvM, hMe0⟩ := exists_inv_matrix_mulVec_single_zero n P.rep_ne_zero
  let e0 : Fin (n + 1) → K := Pi.single 0 1
  have he0 : e0 ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [e0]⟩
  let P0 := Projectivization.mk K e0 he0
  have hP0 : (projPointIdeal P0).toIdeal.IsPrime := isPrime_projPointIdeal P0
  have hP0_pow : (projPointIdeal P0).toIdeal.symbolicPow m ≤ (projPointIdeal P0).toIdeal ^ m := by
    intro f hf; obtain ⟨s, hs, hsf⟩ := Ideal.mem_symbolicPow_iff.mp hf
    rw [mem_projPointIdeal_single_zero_pow_iff] at hsf ⊢; by_contra! hall
    obtain ⟨α, hα, hαlt⟩ := hall
    have hsupp_ne : s.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (mt support_eq_empty.mp fun h0 ↦ hs (h0 ▸ (projPointIdeal P0).zero_mem))
    have hk0_eq : s.support.inf' hsupp_ne nonZeroDeg = 0 := by
      apply Nat.eq_zero_of_le_zero; by_contra! hpos; apply hs
      rw [HomogeneousIdeal.mem_iff, mem_projPointIdeal_single_zero_iff_support]
      intro β hβ; have hle := Finset.inf'_le nonZeroDeg hβ; omega
    obtain ⟨β₀, hβ₀, hβ₀_eq⟩ := Finset.exists_mem_eq_inf' hsupp_ne nonZeroDeg
    have hf_supp_ne : f.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp fun h0 ↦ by simp [h0] at hα)
    let dmin : ℕ := f.support.inf' hf_supp_ne nonZeroDeg
    have hdmin_lt : dmin < m := lt_of_le_of_lt (Finset.inf'_le nonZeroDeg hα) hαlt
    let s0 := ∑ β ∈ s.support with nonZeroDeg β = 0, monomial β (s.coeff β)
    let f0 := ∑ γ ∈ f.support with nonZeroDeg γ = dmin, monomial γ (f.coeff γ)
    have hs0_ne : s0 ≠ 0 := fun h0 ↦ mem_support_iff.mp hβ₀ <| by
      have hc := congrArg (fun p : MvPolynomial (Fin (n + 1)) K ↦ p.coeff β₀) h0
      rwa [coeff_filter_monomial, ite_eq_left_iff.mpr fun h ↦ absurd (hβ₀_eq.symm.trans hk0_eq) h,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hf0_ne : f0 ≠ 0 := by
      obtain ⟨γ₀, hγ₀, hγ₀_eq⟩ := Finset.exists_mem_eq_inf' hf_supp_ne nonZeroDeg
      intro h0; have hc := congrArg (fun p : MvPolynomial (Fin (n + 1)) K ↦ p.coeff γ₀) h0
      rw [coeff_filter_monomial, ite_eq_left_iff.mpr fun h ↦ absurd hγ₀_eq.symm h,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact mem_support_iff.mp hγ₀ hc
    obtain ⟨δ, hδ⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt support_eq_empty.mp (mul_ne_zero hs0_ne hf0_ne))
    have hδ_deg : nonZeroDeg δ = dmin := by
      obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul s0 f0 hδ)
      rw [← hadd, nonZeroDeg_add, (mem_filter_monomial_support hβ).2,
        (mem_filter_monomial_support hγ).2, zero_add]
    have hcoeff_eq : (s * f).coeff δ = (s0 * f0).coeff δ := by
      let s1 := ∑ β ∈ s.support with nonZeroDeg β ≠ 0, monomial β (s.coeff β)
      let f1 := ∑ γ ∈ f.support with nonZeroDeg γ ≠ dmin, monomial γ (f.coeff γ)
      have hs_split : s = s0 + s1 := by
        ext α'; simp only [s0, s1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          coeff_filter_monomial]; by_cases h : nonZeroDeg α' = 0 <;> simp [h]
      have hf_split : f = f0 + f1 := by
        ext γ'; simp only [f0, f1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          coeff_filter_monomial]; by_cases h : nonZeroDeg γ' = dmin <;> simp [h]
      have h1 : (s0 * f1).coeff δ = 0 := by
        by_contra hne
        obtain ⟨_, _, γ, hγ, hadd⟩ :=
          Finset.mem_add.mp (support_mul s0 f1 (mem_support_iff.mpr hne))
        obtain ⟨hγ_mem, hγ_ne⟩ := mem_filter_monomial_support hγ
        have := Finset.inf'_le nonZeroDeg hγ_mem
        have := congrArg nonZeroDeg hadd; rw [hδ_deg, nonZeroDeg_add] at this; omega
      have h2 : (s1 * f).coeff δ = 0 := by
        by_contra hne
        obtain ⟨β, hβ, γ, hγ, hadd⟩ :=
          Finset.mem_add.mp (support_mul s1 f (mem_support_iff.mpr hne))
        have := (mem_filter_monomial_support hβ).2
        have := Finset.inf'_le nonZeroDeg hγ
        have := congrArg nonZeroDeg hadd; rw [hδ_deg, nonZeroDeg_add] at this; omega
      rw [hs_split, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h2, add_zero,
        hf_split, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, add_zero]
    have hm_le := hsf δ (by rw [mem_support_iff, hcoeff_eq]; exact mem_support_iff.mp hδ)
    omega
  intro f hf; obtain ⟨s, hs, hsf⟩ := Ideal.mem_symbolicPow_iff.mp hf
  have hls : linearSubst M s ∉ projPointIdeal P0 := fun h0 ↦ hs <| by
    have h1 := (projPointIdeal_subst_iff n hMM hMinvM P.rep_ne_zero hMe0 P.mk_rep 1 s).mpr
      (by simpa [pow_one] using h0)
    simpa [pow_one] using h1
  have hlsf : linearSubst M s * linearSubst M f ∈ (projPointIdeal P0).toIdeal ^ m := by
    rw [← map_mul]
    exact (projPointIdeal_subst_iff n hMM hMinvM P.rep_ne_zero hMe0 P.mk_rep m (s * f)).mp hsf
  have hmem0 := hP0_pow (Ideal.mem_symbolicPow_iff.mpr ⟨linearSubst M s, hls, hlsf⟩)
  exact (projPointIdeal_subst_iff n hMM hMinvM P.rep_ne_zero hMe0 P.mk_rep m f).mpr hmem0

/-- Uniform symbolic power identity for finite reduced point sets: for any field `K` and finite
set `Z` of projective points in `ℙ^n(K)`, `I(Z)^{(m)} = ⋂_{P ∈ Z} I(P)^m`. -/
theorem minimalSymbolicPow_projPointsIdeal_eq_iInf_pow {K : Type*} [Field K] (n m : ℕ)
    (Z : Finset (Projectivization K (Fin (n + 1) → K))) :
    (projPointsIdeal (Z : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal.minimalSymbolicPow
        m =
      ⨅ P ∈ Z, (projPointIdeal P).toIdeal ^ m := by
  classical
  set Zset : Set (Projectivization K (Fin (n + 1) → K)) := ↑Z
  set I := (projPointsIdeal Zset).toIdeal
  have hI_eq : I = ⨅ P ∈ Z, (projPointIdeal P).toIdeal := by
    rw [show I = (projPointsIdeal Zset).toIdeal from rfl, projPointsIdeal_def,
      HomogeneousIdeal.toIdeal_iInf₂]
    exact iInf_congr fun P ↦ iInf_congr fun _ ↦ rfl
  have hex_prime : ∀ {r : Ideal (MvPolynomial (Fin (n + 1)) K)}, r.IsPrime →
      (⨅ P ∈ Z, (projPointIdeal P).toIdeal) ≤ r → ∃ P ∈ Z, (projPointIdeal P).toIdeal ≤ r := by
    intro r hr hle; revert hle
    refine Finset.induction_on Z (fun htop ↦ ?_) (fun P S _ ih hinf ↦ ?_)
    · simp only [Finset.notMem_empty, iInf_false, iInf_top] at htop
      exact False.elim (hr.ne_top (top_unique htop))
    · rw [Finset.iInf_insert] at hinf
      rcases hr.mul_le.mp (Ideal.mul_le_inf.trans hinf) with hP | hS
      · exact ⟨P, Finset.mem_insert_self P S, hP⟩
      · obtain ⟨Q, hQS, hQq⟩ := ih hS; exact ⟨Q, Finset.mem_insert_of_mem hQS, hQq⟩
  have hmin : I.minimalPrimes = (fun P ↦ (projPointIdeal P).toIdeal) '' Zset := by
    ext q; simp only [Ideal.minimalPrimes, Ideal.IsMinimalPrime, Minimal, Set.mem_ofPred_eq,
      Set.mem_image, Zset, Finset.mem_coe]
    constructor
    · rintro ⟨⟨hq_prime, hIq⟩, hmin_q⟩
      obtain ⟨P, hPZ, hPq⟩ := hex_prime hq_prime (hI_eq ▸ hIq)
      exact ⟨P, hPZ, le_antisymm hPq
        (hmin_q ⟨isPrime_projPointIdeal P, hI_eq ▸ iInf₂_le P hPZ⟩ hPq)⟩
    · rintro ⟨P, hPZ, rfl⟩
      refine ⟨⟨isPrime_projPointIdeal P, hI_eq ▸ iInf₂_le P hPZ⟩, fun r ⟨hr_prime, hIr⟩ hrP ↦ ?_⟩
      obtain ⟨Q, _, hQr⟩ := hex_prime hr_prime (hI_eq ▸ hIr)
      have hQP : Q = P := projPointIdeal_le_iff_eq.mp (hQr.trans hrP)
      subst hQP; exact hQr
  ext f; rw [Ideal.mem_minimalSymbolicPow_iff_forall]
  simp only [hmin, Set.mem_image, Zset, Finset.mem_coe, Ideal.mem_iInf]
  refine ⟨fun hall P hPZ ↦ ?_, fun hall q hq ⟨P, hPZ, hPq⟩ ↦ ?_⟩
  · have := isPrime_projPointIdeal P; rw [← projPointIdeal_symbolicPow_eq_pow n m P]
    exact hall (projPointIdeal P).toIdeal ⟨P, hPZ, rfl⟩
  · subst hPq; have hsp := hall P hPZ; rwa [← projPointIdeal_symbolicPow_eq_pow n m P] at hsp

/-- Expresses `I(Z)^{(m)}` for finite `Z ⊆ ℙ^n(K)` as a uniform-multiplicity `fatPointIdeal`. -/
theorem minimalSymbolicPow_projPointsIdeal_eq_fatPointIdeal {K : Type*} [Field K] (n m : ℕ)
    (Z : Finset (Projectivization K (Fin (n + 1) → K))) :
    (projPointsIdeal (Z : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal.minimalSymbolicPow
        m =
      fatPointIdeal (fun P : Z ↦ P.1) (fun _ ↦ m) := by
  rw [minimalSymbolicPow_projPointsIdeal_eq_iInf_pow, fatPointIdeal_def, iInf_subtype']

/-! ### 3. Initial Degree and Waldschmidt Constant -/

/-- Initial degree `α(I) = min { d : I_d ≠ 0 }` of an ideal `I` in `MvPolynomial σ K` (`0` if `I`
contains no nonzero homogeneous polynomial). -/
noncomputable def initialDegree {σ K : Type*} [CommSemiring K]
    (I : Ideal (MvPolynomial σ K)) : ℕ :=
  sInf { d : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous d }

/-- Definitional expansion of `initialDegree I`. -/
theorem initialDegree_def {σ K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial σ K)) :
    initialDegree I = sInf { d : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous d } := (rfl)

/-- Any nonzero homogeneous polynomial `f ∈ I` of degree `d` bounds `initialDegree I ≤ d`. -/
theorem initialDegree_le_of_mem {σ K : Type*} [CommSemiring K] {I : Ideal (MvPolynomial σ K)}
    {d : ℕ} {f : MvPolynomial σ K} (hfI : f ∈ I) (hf0 : f ≠ 0) (hfhom : f.IsHomogeneous d) :
    initialDegree I ≤ d := Nat.sInf_le ⟨f, hfI, hf0, hfhom⟩

/-- A homogeneous polynomial in `I` of degree strictly below `initialDegree I` must vanish. -/
theorem eq_zero_of_lt_initialDegree {σ K : Type*} [CommSemiring K] {I : Ideal (MvPolynomial σ K)}
    {d : ℕ} {f : MvPolynomial σ K} (hfI : f ∈ I) (hfhom : f.IsHomogeneous d)
    (hd : d < initialDegree I) : f = 0 := by
  by_contra hf0; exact absurd (initialDegree_le_of_mem hfI hf0 hfhom) (not_le_of_gt hd)

/-- Whenever `I` contains a nonzero homogeneous polynomial, `I` contains a nonzero homogeneous
polynomial of degree `initialDegree I`. -/
theorem exists_mem_initialDegree {σ K : Type*} [CommSemiring K] {I : Ideal (MvPolynomial σ K)}
    (h : ∃ d : ℕ, ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous d) :
    ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous (initialDegree I) :=
  Nat.sInf_mem (s := { d : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous d }) h

/-- The unit ideal has initial degree `0`. -/
@[simp]
theorem initialDegree_top {σ K : Type*} [CommSemiring K] :
    initialDegree (⊤ : Ideal (MvPolynomial σ K)) = 0 := by
  rcases subsingleton_or_nontrivial K with hsub | _
  · rw [initialDegree_def]
    have hempty : { d : ℕ | ∃ f ∈ (⊤ : Ideal (MvPolynomial σ K)), f ≠ 0 ∧ f.IsHomogeneous d } =
        ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro f _ hf0 _; exact hf0 (Subsingleton.elim f 0)
    rw [hempty, Nat.sInf_empty]
  · exact Nat.eq_zero_of_le_zero
      (initialDegree_le_of_mem Submodule.mem_top one_ne_zero (isHomogeneous_one σ K))

/-- If `1 ∉ I` over a field `K` and `I` contains a nonzero homogeneous polynomial, then
`1 ≤ initialDegree I`. -/
theorem initialDegree_pos_of_one_notMem {σ K : Type*} [Field K] {I : Ideal (MvPolynomial σ K)}
    (h1 : (1 : MvPolynomial σ K) ∉ I) (hne : ∃ d : ℕ, ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous d) :
    1 ≤ initialDegree I := by
  by_contra! hlt
  have h0 : initialDegree I = 0 := by omega
  obtain ⟨f, hfI, hf0, hfhom⟩ := exists_mem_initialDegree hne
  rw [h0] at hfhom
  have hfC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hfhom.totalDegree hf0)
  have hc0 : f.coeff 0 ≠ 0 := fun hc ↦ hf0 (by rw [hfC, hc, map_zero])
  have hmul : C (f.coeff 0)⁻¹ * f = 1 := by
    nth_rw 2 [hfC]; rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
  exact h1 (hmul ▸ I.mul_mem_left _ hfI)

/-- When `1 ≤ n`, every finite-index fat-point ideal in `ℙ^n(K)` contains a nonzero homogeneous
polynomial. -/
theorem exists_nonzero_homogeneous_mem_fatPointIdeal {K : Type*} [Field K] {ι : Type*} [Finite ι]
    {n : ℕ} (hn : 1 ≤ n) (P : ι → Projectivization K (Fin (n + 1) → K)) (m : ι → ℕ) :
    ∃ d : ℕ, ∃ f : MvPolynomial (Fin (n + 1)) K,
      f ∈ fatPointIdeal P m ∧ f ≠ 0 ∧ f.IsHomogeneous d := by
  classical
  cases nonempty_fintype ι
  have hlin : ∀ i : ι, ∃ L : MvPolynomial (Fin (n + 1)) K,
      L ∈ (projPointIdeal (P i)).toIdeal ∧ L ≠ 0 ∧ L.IsHomogeneous 1 := fun i ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), (P i).rep j₀ ≠ 0 := by
      by_contra! h; exact (P i).rep_ne_zero (funext h)
    let j₁ : Fin (n + 1) := if j₀ = 0 then ⟨1, by omega⟩ else 0
    have hj₁₀ : j₁ ≠ j₀ := by
      dsimp only [j₁]; split_ifs with h
      · subst h; intro heq; simpa using congrArg Fin.val heq
      · exact Ne.symm h
    let L : MvPolynomial (Fin (n + 1)) K := C ((P i).rep j₀) * X j₁ - C ((P i).rep j₁) * X j₀
    have hLhom : L.IsHomogeneous 1 := (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    refine ⟨L, ?_, fun h0 ↦ ?_, hLhom⟩
    · rw [HomogeneousIdeal.mem_iff,
        mem_projPointIdeal_iff_of_isHomogeneous (P i).rep_ne_zero (P i).mk_rep hLhom]
      simp only [L, map_sub, map_mul, eval_C, eval_X]; ring
    · have hc := congrArg
        (fun p : MvPolynomial (Fin (n + 1)) K ↦ p.coeff (Finsupp.single j₁ 1)) h0
      have hne : Finsupp.single j₀ 1 ≠ Finsupp.single j₁ 1 := fun heq ↦
        hj₁₀ ((Finsupp.single_left_inj (by omega : 1 ≠ 0)).mp heq).symm
      simp only [L, coeff_sub, coeff_C_mul, coeff_X, hne, ↓reduceIte, mul_one, mul_zero,
        sub_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact hj₀ hc
  choose L hLP hLne hLhom using hlin
  refine ⟨∑ i : ι, m i, ∏ i : ι, L i ^ m i, ?_, ?_, ?_⟩
  · rw [mem_fatPointIdeal_iff]; intro i₀
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ L i ^ m i) (Finset.mem_univ i₀)]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hLP i₀) (m i₀))
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (m i) (hLne i)
  · clear hLP hLne
    induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simpa using isHomogeneous_one (Fin (n + 1)) K
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has]
      exact (by simpa only [one_mul] using (hLhom a).pow (m a) :
        (L a ^ m a).IsHomogeneous (m a)).mul ih

/-- If some multiplicity `m i ≥ 1`, then `1 ∉ fatPointIdeal P m`. -/
theorem one_notMem_fatPointIdeal {σ K : Type*} [Field K] {ι : Type*}
    (P : ι → Projectivization K (σ → K)) {m : ι → ℕ} (hm : ∃ i : ι, 1 ≤ m i) :
    (1 : MvPolynomial σ K) ∉ fatPointIdeal P m := by
  obtain ⟨i, hi⟩ := hm; intro h1; rw [mem_fatPointIdeal_iff] at h1
  have hmem : (1 : MvPolynomial σ K) ∈ (projPointIdeal (P i)).toIdeal :=
    Ideal.pow_le_self (by omega) (h1 i)
  exact (isPrime_projPointIdeal (P i)).ne_top
    (top_unique fun x _ ↦ by simpa using Ideal.mul_mem_left _ x hmem)

/-- For `1 ≤ n`, a nonempty finite set `Z ⊆ ℙ^n(K)`, and `1 ≤ r`, `I(Z)^{(r)}` has initial
degree at least `1`. -/
theorem one_le_initialDegree_minimalSymbolicPow {K : Type*} [Field K] {n r : ℕ} (hn : 1 ≤ n)
    (hr : 1 ≤ r) {Z : Finset (Projectivization K (Fin (n + 1) → K))} (hZ : Z.Nonempty) :
    1 ≤ initialDegree
      ((projPointsIdeal (Z : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal
        |>.minimalSymbolicPow r) := by
  rw [minimalSymbolicPow_projPointsIdeal_eq_fatPointIdeal]
  obtain ⟨P₀, hP₀⟩ := hZ
  exact initialDegree_pos_of_one_notMem (one_notMem_fatPointIdeal _ ⟨⟨P₀, hP₀⟩, hr⟩)
    (exists_nonzero_homogeneous_mem_fatPointIdeal hn _ _)

/-- Subadditivity of initial degrees along symbolic powers `r ↦ α(I(Z)^{(r)})` for finite point
sets `Z ⊆ ℙ^n(K)` (`1 ≤ n`). -/
theorem initialDegree_minimalSymbolicPow_subadditive {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (Z : Finset (Projectivization K (Fin (n + 1) → K))) (r t : ℕ) :
    initialDegree
        ((projPointsIdeal (Z : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal
          |>.minimalSymbolicPow (r + t)) ≤
      initialDegree
          ((projPointsIdeal (Z : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal
            |>.minimalSymbolicPow r) +
        initialDegree
          ((projPointsIdeal (Z : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal
            |>.minimalSymbolicPow t) := by
  set I := (projPointsIdeal (Z : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal
  have hne : ∀ k : ℕ, ∃ d : ℕ, ∃ f ∈ I.minimalSymbolicPow k, f ≠ 0 ∧ f.IsHomogeneous d :=
    fun k ↦ by
      rw [show I.minimalSymbolicPow k = fatPointIdeal (fun P : Z ↦ P.1) (fun _ ↦ k) from
        minimalSymbolicPow_projPointsIdeal_eq_fatPointIdeal n k Z]
      exact exists_nonzero_homogeneous_mem_fatPointIdeal hn _ _
  obtain ⟨f, hfI, hf0, hfhom⟩ := exists_mem_initialDegree (hne r)
  obtain ⟨g, hgI, hg0, hghom⟩ := exists_mem_initialDegree (hne t)
  exact initialDegree_le_of_mem (I.minimalSymbolicPow_mul_le r t (Ideal.mul_mem_mul hfI hgI))
    (mul_ne_zero hf0 hg0) (hfhom.mul hghom)

/-- The Waldschmidt constant `α̂(I) = inf_{r ≥ 1} α(I^{(r)}) / r` of an ideal `I` in
`MvPolynomial σ K`. -/
noncomputable def waldschmidtConstant {σ K : Type*} [CommSemiring K]
    (I : Ideal (MvPolynomial σ K)) : ℝ :=
  sInf ((fun r : ℕ ↦ (initialDegree (I.minimalSymbolicPow r) : ℝ) / r) '' Set.Ici 1)

/-- Definitional expansion of `waldschmidtConstant I`. -/
theorem waldschmidtConstant_def {σ K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial σ K)) :
    waldschmidtConstant I =
      sInf ((fun r : ℕ ↦ (initialDegree (I.minimalSymbolicPow r) : ℝ) / r) '' Set.Ici 1) := (rfl)

/-- The Waldschmidt constant is nonnegative. -/
theorem waldschmidtConstant_nonneg {σ K : Type*} [CommSemiring K]
    (I : Ideal (MvPolynomial σ K)) : 0 ≤ waldschmidtConstant I := by
  rw [waldschmidtConstant_def]; refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨k, _, rfl⟩; positivity

/-- For every `r ≥ 1`, `waldschmidtConstant I ≤ α(I^{(r)}) / r`. -/
theorem waldschmidtConstant_le_div {σ K : Type*} [CommSemiring K]
    (I : Ideal (MvPolynomial σ K)) {r : ℕ} (hr : 1 ≤ r) :
    waldschmidtConstant I ≤ (initialDegree (I.minimalSymbolicPow r) : ℝ) / r := by
  rw [waldschmidtConstant_def]; refine csInf_le ⟨0, ?_⟩ ⟨r, hr, rfl⟩
  rintro _ ⟨k, _, rfl⟩; positivity

/-- Lower-bound criterion for `waldschmidtConstant I`. -/
theorem le_waldschmidtConstant {σ K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial σ K)} {c : ℝ}
    (hc : ∀ r : ℕ, 1 ≤ r → c ≤ (initialDegree (I.minimalSymbolicPow r) : ℝ) / r) :
    c ≤ waldschmidtConstant I := by
  rw [waldschmidtConstant_def]; refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩; exact hc r hr

/-- Infimum formulation of `waldschmidtConstant I` over `{ r : ℕ // 1 ≤ r }`. -/
theorem waldschmidtConstant_eq_iInf {σ K : Type*} [CommSemiring K]
    (I : Ideal (MvPolynomial σ K)) :
    waldschmidtConstant I =
      ⨅ r : { r : ℕ // 1 ≤ r }, (initialDegree (I.minimalSymbolicPow r.1) : ℝ) / r.1 := by
  rw [waldschmidtConstant_def, iInf]; congr 1; ext x; simp [Set.mem_Ici]

/-- When `r ↦ (initialDegree (I.minimalSymbolicPow r) : ℝ)` is subadditive, its Fekete limit
`Subadditive.lim` coincides with `waldschmidtConstant I`. -/
theorem subadditive_lim_eq_waldschmidtConstant {σ K : Type*} [CommSemiring K]
    (I : Ideal (MvPolynomial σ K))
    (hsub : Subadditive (fun r : ℕ ↦ (initialDegree (I.minimalSymbolicPow r) : ℝ))) :
    hsub.lim = waldschmidtConstant I := by
  have hbdd : BddBelow
      (Set.range fun r : ℕ ↦ (initialDegree (I.minimalSymbolicPow r) : ℝ) / r) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; positivity⟩
  refine le_antisymm (le_waldschmidtConstant fun r hr ↦ hsub.lim_le_div hbdd (by omega)) ?_
  exact ge_of_tendsto (hsub.tendsto_lim hbdd)
    ((Filter.eventually_ge_atTop 1).mono fun r hr ↦ waldschmidtConstant_le_div I hr)

/-- Fekete convergence of normalized initial degrees to the Waldschmidt constant for any finite
point set `Z ⊆ ℙ^n(K)` (`1 ≤ n`). -/
theorem tendsto_div_waldschmidtConstant {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (Z : Finset (Projectivization K (Fin (n + 1) → K))) :
    Filter.Tendsto
      (fun r : ℕ ↦
        (initialDegree
            ((projPointsIdeal (Z : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal
              |>.minimalSymbolicPow r) :
          ℝ) / r)
      Filter.atTop
      (nhds (waldschmidtConstant
        (projPointsIdeal (Z : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal)) := by
  set I := (projPointsIdeal (Z : Set (Projectivization K (Fin (n + 1) → K)))).toIdeal
  have hsub : Subadditive (fun r : ℕ ↦ (initialDegree (I.minimalSymbolicPow r) : ℝ)) :=
    fun r t ↦ by
      dsimp only [I]
      exact_mod_cast initialDegree_minimalSymbolicPow_subadditive hn Z r t
  have hbdd : BddBelow
      (Set.range fun r : ℕ ↦ (initialDegree (I.minimalSymbolicPow r) : ℝ) / r) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; positivity⟩
  rw [← subadditive_lim_eq_waldschmidtConstant I hsub]; exact hsub.tendsto_lim hbdd

end Papers.arxiv_2609_05866
