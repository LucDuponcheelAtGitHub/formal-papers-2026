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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Papers.arxiv_2611_11397.Defs
public import TauCeti.Algebra.AlgebraicGroup.Representation.FiniteOrder

import Mathlib.Algebra.DirectSum.LinearMap
import TauCeti.LinearAlgebra.End.FiniteOrder

/-!
# Example §4.4: Quotient-Algebra Picard--Vessiot Ring for a Finite Cyclic Group

This module formalizes Section 4.4 of Ruyong Feng's *Inverse problem in difference Galois theory*:
the explicit quotient-algebra presentation $R = K[t]/(t^m - 1)$ with $\sigma_R(t) = \zeta t$
for a finite cyclic group $G = \langle h \rangle \subseteq \mathrm{GL}_n(C)$ of order $m$.
-/

namespace Papers.arxiv_2611_11397

public section

/-! ### §4.4: Explicit Quotient-Algebra Picard--Vessiot Ring for a Finite Cyclic Group -/

section CyclicPV

/-- Diagonal invertible matrix $\mathrm{diag}(d_1, \dots, d_n) \in \mathrm{GL}_n(R)$ from a
family of units `d : Fin n → Rˣ`. -/
@[expose] def glDiagonal {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → Rˣ) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨Matrix.diagonal (fun i ↦ (d i : R)), Matrix.diagonal (fun i ↦ ((d i)⁻¹ : Rˣ).1),
    by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij],
    by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩

@[simp]
theorem glDiagonal_coe {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → Rˣ) :
    (glDiagonal d : Matrix (Fin n) (Fin n) R) = Matrix.diagonal (fun i ↦ (d i : R)) := rfl

/-- Over an algebraically closed field of characteristic zero, any matrix
$h \in \mathrm{GL}_n(C)$ of finite order $m > 0$ is diagonalizable over $C$ with eigenvalues
equal to powers of a primitive $m$-th root of unity $\zeta$. -/
theorem exists_primitiveRoot_and_diag_of_orderOf {C : Type*} [Field C] [IsAlgClosed C]
    [CharZero C] {n m : ℕ} (hm : 0 < m)
    (h : Matrix.GeneralLinearGroup (Fin n) C) (hord : orderOf h = m) :
    ∃ (ζ : C) (hζ : IsPrimitiveRoot ζ m) (P : Matrix.GeneralLinearGroup (Fin n) C)
      (e : Fin n → ℕ),
      (∀ i, e i < m) ∧
        h = P * glDiagonal (fun i ↦ Units.mk0 (ζ ^ e i)
          (pow_ne_zero _ (hζ.ne_zero hm.ne'))) * P⁻¹ := by
  classical
  have : NeZero (m : C) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot C m
  let M : Matrix (Fin n) (Fin n) C := h
  let f : Module.End C (Fin n → C) := Matrix.toLin' M
  have hpow_h : h ^ m = 1 := hord ▸ pow_orderOf_eq_one h
  have hpow_M : M ^ m = 1 := by
    have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) C ↦
      (g : Matrix (Fin n) (Fin n) C)) hpow_h
    simpa [M] using this
  have hpow_f : f ^ m = 1 := by
    change (Matrix.toLin' M) ^ m = 1
    rw [← Matrix.toLin'_pow, hpow_M, Matrix.toLin'_one]
    rfl
  have hInt : DirectSum.IsInternal f.eigenspace :=
    Module.End.isInternal_eigenspace_of_pow_eq_one (Nat.cast_ne_zero.mpr hm.ne') hpow_f
  let ι₀ := {μ : C // f.eigenspace μ ≠ ⊥}
  have hInt₀ : DirectSum.IsInternal (fun μ : ι₀ ↦ f.eigenspace μ.1) :=
    DirectSum.isInternal_ne_bot_iff.mpr hInt
  have hfin_eig : {μ : C | f.eigenspace μ ≠ ⊥}.Finite := by
    simpa [Module.End.hasEigenvalue_iff] using Module.End.finite_hasEigenvalue f
  let _ : Fintype ι₀ := hfin_eig.fintype
  let bμ : (μ : ι₀) → Module.Basis (Fin (Module.finrank C (f.eigenspace μ.1))) C
      (f.eigenspace μ.1) := fun μ ↦ Module.finBasis C (f.eigenspace μ.1)
  let b' := hInt₀.collectedBasis bμ
  have hcard : Fintype.card ((μ : ι₀) × Fin (Module.finrank C (f.eigenspace μ.1))) = n := by
    simp [← Module.finrank_eq_card_basis b']
  let idxEquiv := Fintype.equivFinOfCardEq hcard
  let b : Module.Basis (Fin n) C (Fin n → C) := b'.reindex idxEquiv
  let eigVal : Fin n → C := fun i ↦ (idxEquiv.symm i).1.1
  have hb_mem : ∀ i : Fin n, b i ∈ f.eigenspace (eigVal i) := by
    intro i
    rw [Module.Basis.reindex_apply, DirectSum.IsInternal.collectedBasis_coe]
    exact (bμ (idxEquiv.symm i).1 (idxEquiv.symm i).2).2
  have heig_pow : ∀ i : Fin n, eigVal i ^ m = 1 := fun i ↦
    Module.End.pow_eq_one_of_hasEigenvalue hpow_f
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨hb_mem i, b.ne_zero i⟩)
  have heig_exists : ∀ i : Fin n, ∃ k : ℕ, k < m ∧ ζ ^ k = eigVal i := fun i ↦
    hζ.eq_pow_of_pow_eq_one (heig_pow i)
  choose e he_lt he_eq using heig_exists
  let Pmat : Matrix (Fin n) (Fin n) C := (Pi.basisFun C (Fin n)).toMatrix b
  let Qmat : Matrix (Fin n) (Fin n) C := b.toMatrix (Pi.basisFun C (Fin n))
  have hPQ : Pmat * Qmat = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun C (Fin n)) b
  have hQP : Qmat * Pmat = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun C (Fin n))
  let P : Matrix.GeneralLinearGroup (Fin n) C := ⟨Pmat, Qmat, hPQ, hQP⟩
  refine ⟨ζ, hζ, P, e, he_lt, ?_⟩
  have hMP : M * Pmat = Pmat * Matrix.diagonal (fun k ↦ ζ ^ e k) := by
    ext r c
    have hPmat_col : ∀ k : Fin n, Pmat k c = b c k := by
      intro k
      simp [Pmat, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    have hlhs : (M * Pmat) r c = (f (b c)) r := by
      rw [Matrix.mul_apply]
      simp only [f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hPmat_col]
    have hrhs : (Pmat * Matrix.diagonal (fun k ↦ ζ ^ e k)) r c = (ζ ^ e c) * b c r := by
      rw [Matrix.mul_apply, Finset.sum_eq_single c]
      · simp [hPmat_col, mul_comm]
      · intro k _ hkc; simp [hkc]
      · intro hc; exact (hc (Finset.mem_univ c)).elim
    have hfbc : f (b c) = (ζ ^ e c) • b c := by
      rw [he_eq c]
      exact Module.End.mem_eigenspace_iff.mp (hb_mem c)
    rw [hlhs, hrhs, hfbc, Pi.smul_apply, smul_eq_mul]
  have hM_eq : M = Pmat * Matrix.diagonal (fun k ↦ ζ ^ e k) * Qmat := by
    calc
      M = M * (Pmat * Qmat) := by rw [hPQ, mul_one]
      _ = (M * Pmat) * Qmat := by rw [Matrix.mul_assoc]
      _ = Pmat * Matrix.diagonal (fun k ↦ ζ ^ e k) * Qmat := by rw [hMP]
  ext i j
  have hM_ij := congrFun (congrFun hM_eq i) j
  simpa [M, P, Matrix.GeneralLinearGroup.coe_mul, glDiagonal_coe] using hM_ij

/-- The quotient difference ring $R = K[t] / (t^m - 1)$ of §4.4 over $K = C(x)$. -/
abbrev cyclicPVRing (C : Type*) [Field C] (m : ℕ) : Type _ :=
  Polynomial (RatFunc C) ⧸ Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))}

/-- The distinguished generator $t = X \bmod (X^m - 1) \in K[t]/(t^m - 1)$. -/
noncomputable def cyclicPVVar (C : Type*) [Field C] (m : ℕ) : cyclicPVRing C m :=
  Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))}) Polynomial.X

/-- The shift endomorphism $\sigma_R$ on $R = K[t]/(t^m - 1)$ extending $\sigma_K$ via
$\sigma_R(t) = \zeta t$, where $\zeta^m = 1$. -/
noncomputable def cyclicPVAut {C : Type*} [Field C] {m : ℕ} {ζ : C} (hζm : ζ ^ m = 1) :
    cyclicPVRing C m →+* cyclicPVRing C m :=
  Ideal.Quotient.lift (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
    (Polynomial.eval₂RingHom
      ((Ideal.Quotient.mk
        (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})).comp
        (Polynomial.C.comp (shiftHom C)))
      (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
        (Polynomial.C (RatFunc.C ζ) * Polynomial.X)))
    (fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul]
      suffices hvan : Polynomial.eval₂
          ((Ideal.Quotient.mk
            (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})).comp
            (Polynomial.C.comp (shiftHom C)))
          (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
            (Polynomial.C (RatFunc.C ζ) * Polynomial.X))
          (Polynomial.X ^ m - (1 : Polynomial (RatFunc C))) = 0 by
        change _ * _ = 0
        rw [Polynomial.coe_eval₂RingHom, hvan, zero_mul]
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
        ← map_pow, mul_pow, ← map_pow, hζm, map_one, one_mul]
      rw [← map_one
        (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})),
        ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))

private lemma cyclicPVAut_algebraMap {C : Type*} [Field C] {m : ℕ} {ζ : C} (hζm : ζ ^ m = 1)
    (f : RatFunc C) :
    cyclicPVAut hζm (algebraMap (RatFunc C) (cyclicPVRing C m) f) =
      algebraMap (RatFunc C) (cyclicPVRing C m) (shiftHom C f) := by
  change cyclicPVAut hζm (Ideal.Quotient.mk _ (Polynomial.C f)) =
    Ideal.Quotient.mk _ (Polynomial.C (shiftHom C f))
  simp [cyclicPVAut]

private lemma cyclicPVAut_var {C : Type*} [Field C] {m : ℕ} {ζ : C} (hζm : ζ ^ m = 1) :
    cyclicPVAut hζm (cyclicPVVar C m) =
      algebraMap (RatFunc C) (cyclicPVRing C m) (RatFunc.C ζ) * cyclicPVVar C m := by
  change cyclicPVAut hζm (Ideal.Quotient.mk _ Polynomial.X) =
    Ideal.Quotient.mk _ (Polynomial.C (RatFunc.C ζ)) * Ideal.Quotient.mk _ Polynomial.X
  simp [cyclicPVAut]

private lemma cyclicPVVar_pow_m {C : Type*} [Field C] (m : ℕ) :
    cyclicPVVar C m ^ m = 1 := by
  have hmem : Polynomial.X ^ m - (1 : Polynomial (RatFunc C)) ∈
      Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))} := Ideal.subset_span rfl
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_pow, map_one] at hz
  exact sub_eq_zero.mp hz

/-- The invertible generator $t \in R^\times$ of $R = K[t]/(t^m - 1)$ for $m > 0$. -/
noncomputable def cyclicPVVarUnit {C : Type*} [Field C] {m : ℕ} (hm : 0 < m) :
    (cyclicPVRing C m)ˣ :=
  ⟨cyclicPVVar C m, cyclicPVVar C m ^ (m - 1),
    by rw [← pow_succ', Nat.sub_add_cancel hm, cyclicPVVar_pow_m],
    by rw [← pow_succ, Nat.sub_add_cancel hm, cyclicPVVar_pow_m]⟩

/-- The fundamental matrix $Z = P \mathrm{diag}(t^{e_1}, \dots, t^{e_n}) P^{-1} \in
\mathrm{GL}_n(R)$ of §4.4. -/
noncomputable def cyclicPVZ {C : Type*} [Field C] {n m : ℕ} (hm : 0 < m)
    (P : Matrix.GeneralLinearGroup (Fin n) C) (e : Fin n → ℕ) :
    Matrix.GeneralLinearGroup (Fin n) (cyclicPVRing C m) :=
  Matrix.GeneralLinearGroup.map (algebraMap C (cyclicPVRing C m)) P *
    glDiagonal (fun i ↦ cyclicPVVarUnit hm ^ e i) *
    (Matrix.GeneralLinearGroup.map (algebraMap C (cyclicPVRing C m)) P)⁻¹

private lemma shiftHom_algebraMap_iter {C : Type*} [Field C] (k : ℕ) (p : Polynomial C) :
    ((shiftHom C)^[k]) (algebraMap (Polynomial C) (RatFunc C) p) =
      algebraMap (Polynomial C) (RatFunc C) (((Polynomial.shiftEquiv C)^[k]) p) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    let φ₁ : Polynomial C →ₐ[C] RatFunc C :=
      (shiftAut C).toAlgHom.comp (IsScalarTower.toAlgHom C (Polynomial C) (RatFunc C))
    let φ₂ : Polynomial C →ₐ[C] RatFunc C :=
      (IsScalarTower.toAlgHom C (Polynomial C) (RatFunc C)).comp
        (Polynomial.aeval (Polynomial.X + 1 : Polynomial C))
    have hcomp : φ₁ = φ₂ := by
      apply Polynomial.algHom_ext
      simp [φ₁, φ₂, shiftAut_X, Polynomial.aeval_X]
    have h1 := AlgHom.congr_fun hcomp (((Polynomial.shiftEquiv C)^[k]) p)
    simpa [φ₁, φ₂, shiftHom_apply, Polynomial.shiftEquiv_def] using h1

private lemma shiftEquiv_iter_eq_self_eq_C {C : Type*} [Field C] [CharZero C]
    {m : ℕ} (hm : 0 < m) {q : Polynomial C}
    (hq : ((Polynomial.shiftEquiv C)^[m]) q = q) :
    q = Polynomial.C (q.eval 0) := by
  have heval_step : ∀ (k : ℕ) (p : Polynomial C) (s : C),
      (((Polynomial.shiftEquiv C)^[k]) p).eval s = p.eval (s + (k : C)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro p s
      rw [Function.iterate_succ_apply, ih, Polynomial.shiftEquiv_eval]
      simp [Nat.cast_add, add_assoc]
  have heval : ∀ k : ℕ, q.eval ((k * m : ℕ) : C) = q.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (Polynomial.eval (((k * m : ℕ) : C) + (m : C)) q) = q.eval ((k * m : ℕ) : C) := by
        rw [← heval_step m q ((k * m : ℕ) : C), hq]
      rw [Nat.succ_mul, Nat.cast_add, h1, ih]
  have hinj : Function.Injective (fun k : ℕ ↦ ((k * m : ℕ) : C)) := by
    intro a b hab
    have hab' := Nat.cast_injective (R := C) hab
    exact Nat.mul_right_cancel hm hab'
  have hinf : (Set.range (fun k : ℕ ↦ ((k * m : ℕ) : C))).Infinite :=
    Set.infinite_range_of_injective hinj
  have hsub : q - Polynomial.C (q.eval 0) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono ?_)
    rintro _ ⟨k, rfl⟩
    simpa [Polynomial.IsRoot.def] using sub_eq_zero.mpr (heval k)
  exact sub_eq_zero.mp hsub

private lemma translationAut_nat_hasNoNewConstants {C : Type*} [Field C] [CharZero C]
    {m : ℕ} (hm : 0 < m) {f : RatFunc C} (hf : ((shiftHom C)^[m]) f = f) :
    ∃ c : C, RatFunc.C c = f := by
  let e : Polynomial C ≃+* Polynomial C := Polynomial.shiftEquiv C
  let S : Polynomial C →+* Polynomial C := (e ^ m).toRingHom
  have hS_app : ∀ p : Polynomial C, S p = ((Polynomial.shiftEquiv C)^[m]) p := by
    suffices h : ∀ (k : ℕ) (p : Polynomial C), (e ^ k) p = (e^[k]) p from h m
    intro k
    induction k with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      rw [pow_succ']
      exact (congrArg e (ih p)).trans (Function.iterate_succ_apply' e k p).symm
  have hS_inj : Function.Injective S := (e ^ m).injective
  have hdiv :
      algebraMap (Polynomial C) (RatFunc C) (S f.num) /
        algebraMap (Polynomial C) (RatFunc C) (S f.denom) = f := by
    calc
      algebraMap (Polynomial C) (RatFunc C) (S f.num) /
          algebraMap (Polynomial C) (RatFunc C) (S f.denom)
        = ((shiftHom C)^[m]) (algebraMap (Polynomial C) (RatFunc C) f.num) /
            ((shiftHom C)^[m]) (algebraMap (Polynomial C) (RatFunc C) f.denom) := by
          rw [hS_app, hS_app, shiftHom_algebraMap_iter, shiftHom_algebraMap_iter]
      _ = ((shiftHom C)^[m])
            (algebraMap (Polynomial C) (RatFunc C) f.num /
              algebraMap (Polynomial C) (RatFunc C) f.denom) := by
          have hiter_div : ∀ (k : ℕ) (a b : RatFunc C),
              ((shiftHom C)^[k]) (a / b) = ((shiftHom C)^[k]) a / ((shiftHom C)^[k]) b := by
            intro k a b
            induction k with
            | zero => simp
            | succ k ih => simp [Function.iterate_succ_apply', ih, map_div₀]
          rw [← hiter_div]
      _ = ((shiftHom C)^[m]) f := by rw [RatFunc.num_div_denom]
      _ = f := hf
  have hden_ne : S f.denom ≠ 0 := by
    simpa using hS_inj.ne f.denom_ne_zero
  have hcross : f.num * S f.denom = S f.num * f.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hden_ne).mpr hdiv.symm
  have hdvd : f.denom ∣ S f.denom := by
    have hd : f.denom ∣ f.num * S f.denom := ⟨S f.num, by rw [hcross, mul_comm]⟩
    exact (RatFunc.isCoprime_num_denom f).symm.dvd_of_dvd_mul_left hd
  obtain ⟨u, hu⟩ := hdvd
  have hu_ne : u ≠ 0 := by
    intro hu0; apply hden_ne; rw [hu, hu0, mul_zero]
  have hS_deg : ∀ (k : ℕ) (p : Polynomial C),
      (((Polynomial.shiftEquiv C)^[k]) p).natDegree = p.natDegree := by
    intro k p
    induction k generalizing p with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Polynomial.shiftEquiv_eq_taylor,
        Polynomial.natDegree_taylor, ih]
  have hS_monic : ∀ (k : ℕ) {p : Polynomial C}, p.Monic →
      (((Polynomial.shiftEquiv C)^[k]) p).Monic := by
    intro k p hp
    induction k generalizing p with
    | zero => simpa using hp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Polynomial.shiftEquiv_eq_taylor]
      rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_taylor,
        Polynomial.coeff_taylor_natDegree]
      exact (ih hp).leadingCoeff
  have hdeg_u : u.natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul f.denom_ne_zero hu_ne
    rw [← hu, hS_app, hS_deg] at hmul_deg
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg_u
  have hc_one : c = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [hS_app] at hlc
    rw [(hS_monic m (RatFunc.monic_denom f)).leadingCoeff, Polynomial.leadingCoeff_mul,
      (RatFunc.monic_denom f).leadingCoeff, one_mul, ← hc, Polynomial.leadingCoeff_C] at hlc
    exact hlc.symm
  have hden_eq : S f.denom = f.denom := by
    rw [hu, ← hc, hc_one, map_one, mul_one]
  have hnum_eq : S f.num = f.num :=
    mul_right_cancel₀ f.denom_ne_zero (by simpa [hden_eq] using hcross.symm)
  have hnum_C := shiftEquiv_iter_eq_self_eq_C hm (q := f.num) (by rwa [← hS_app])
  have hden_C := shiftEquiv_iter_eq_self_eq_C hm (q := f.denom) (by rwa [← hS_app])
  refine ⟨f.num.eval 0 / f.denom.eval 0, ?_⟩
  calc
    RatFunc.C (f.num.eval 0 / f.denom.eval 0)
      = algebraMap (Polynomial C) (RatFunc C) (Polynomial.C (f.num.eval 0)) /
          algebraMap (Polynomial C) (RatFunc C) (Polynomial.C (f.denom.eval 0)) := by
        rw [RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_div₀]
    _ = algebraMap (Polynomial C) (RatFunc C) f.num /
          algebraMap (Polynomial C) (RatFunc C) f.denom := by
        congr 2
        · exact hnum_C.symm
        · exact hden_C.symm
    _ = f := RatFunc.num_div_denom f

private lemma gl_inv_eq_det_smul_adjugate {R : Type*} [CommRing R] {n : ℕ}
    (Z : Matrix.GeneralLinearGroup (Fin n) R) :
    (↑Z⁻¹ : Matrix (Fin n) (Fin n) R) =
      (↑Z⁻¹ : Matrix (Fin n) (Fin n) R).det • (Z : Matrix (Fin n) (Fin n) R).adjugate := by
  have h1 : (Z : Matrix (Fin n) (Fin n) R) * (↑Z⁻¹ : Matrix (Fin n) (Fin n) R) = 1 :=
    congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) R ↦ (M : Matrix (Fin n) (Fin n) R))
      (mul_inv_cancel Z)
  have hdet_mul : (Z : Matrix (Fin n) (Fin n) R).det *
      (↑Z⁻¹ : Matrix (Fin n) (Fin n) R).det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  have h2 := congrArg (fun M ↦ (Z : Matrix (Fin n) (Fin n) R).adjugate * M) h1
  rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul] at h2
  have h3 := congrArg (fun M ↦ (↑Z⁻¹ : Matrix (Fin n) (Fin n) R).det • M) h2
  rw [smul_smul, mul_comm _ (Z : Matrix (Fin n) (Fin n) R).det, hdet_mul, one_smul] at h3
  exact h3

private lemma gl_conj_diag_pow {C R : Type*} [Field C] [CommRing R] (f : C →+* R) {n : ℕ}
    (P h : Matrix.GeneralLinearGroup (Fin n) C) (d : Fin n → Cˣ)
    (hdiag : h = P * glDiagonal d * P⁻¹) (k : ℕ) :
    (Matrix.GeneralLinearGroup.map f (h ^ k) : Matrix (Fin n) (Fin n) R) =
      (Matrix.GeneralLinearGroup.map f P : Matrix (Fin n) (Fin n) R) *
        Matrix.diagonal (fun i ↦ f ((d i : C) ^ k)) *
        ((Matrix.GeneralLinearGroup.map f P)⁻¹ : Matrix (Fin n) (Fin n) R) := by
  have hpow : h ^ k = P * glDiagonal (fun i ↦ d i ^ k) * P⁻¹ := by
    rw [hdiag]
    induction k with
    | zero =>
      simp only [pow_zero]
      apply Units.ext
      ext i j
      by_cases hij : i = j <;> simp [glDiagonal_coe, hij]
    | succ k ih =>
      have hdiag_mul : glDiagonal (fun i ↦ d i ^ k) * glDiagonal d =
          glDiagonal (fun i ↦ d i ^ (k + 1)) := by
        ext r s
        by_cases hrs : r = s <;> simp [hrs, pow_succ]
      rw [pow_succ, ih]
      calc
        P * glDiagonal (fun i ↦ d i ^ k) * P⁻¹ * (P * glDiagonal d * P⁻¹)
          = P * (glDiagonal (fun i ↦ d i ^ k) * (P⁻¹ * P) * glDiagonal d) * P⁻¹ := by
            simp only [mul_assoc]
        _ = P * glDiagonal (fun i ↦ d i ^ (k + 1)) * P⁻¹ := by
            rw [inv_mul_cancel, mul_one, hdiag_mul]
  rw [hpow, map_mul, map_mul, map_inv]
  ext i j
  simp [glDiagonal_coe]

private lemma cyclicPV_eval_root_prod {C : Type*} [Field C] {m : ℕ} (hm : 0 < m)
    {ζ : C} (hζ : IsPrimitiveRoot ζ m) :
    (Polynomial.X ^ m - (1 : Polynomial (RatFunc C))) =
      ∏ j : Fin m, (Polynomial.X - Polynomial.C (RatFunc.C (ζ ^ j.val))) := by
  have hroot : ∀ j : Fin m,
      (Polynomial.X ^ m - (1 : Polynomial (RatFunc C))).IsRoot (RatFunc.C (ζ ^ j.val)) := by
    intro j
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X_pow,
      Polynomial.eval_one]
    have hpow : (RatFunc.C (ζ ^ j.val) : RatFunc C) ^ m = 1 := by
      rw [← RatFunc.algebraMap_eq_C, ← map_pow, ← pow_mul, mul_comm j.val m, pow_mul,
        hζ.pow_eq_one, one_pow, map_one]
    rw [hpow, sub_self]
  have hinj : Function.Injective (fun j : Fin m ↦ RatFunc.C (ζ ^ j.val)) := by
    intro a b hab
    exact Fin.ext (hζ.pow_inj a.isLt b.isLt (RatFunc.C_injective hab))
  have hdvd : (∏ j : Fin m, (Polynomial.X - Polynomial.C (RatFunc.C (ζ ^ j.val)))) ∣
      (Polynomial.X ^ m - (1 : Polynomial (RatFunc C))) :=
    Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C hinj hab)
      (fun j _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroot j))
  have hmonic1 : (Polynomial.X ^ m - (1 : Polynomial (RatFunc C))).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hm.ne'
  have hmonic2 : (∏ j : Fin m, (Polynomial.X - Polynomial.C (RatFunc.C (ζ ^ j.val)))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)
  have hdeg1 : (Polynomial.X ^ m - (1 : Polynomial (RatFunc C))).natDegree = m := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hdeg2 : (∏ j : Fin m, (Polynomial.X - Polynomial.C (RatFunc.C (ζ ^ j.val)))).natDegree =
      m := by
    rw [Polynomial.natDegree_prod_of_monic
      (f := fun j : Fin m ↦ Polynomial.X - Polynomial.C (RatFunc.C (ζ ^ j.val)))
      (s := Finset.univ) (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic2 hmonic1 hdvd
    (by rw [hdeg1, hdeg2])

private lemma mat_conj_mul {R : Type*} [CommRing R] {n : ℕ}
    (P Pinv D1 D2 : Matrix (Fin n) (Fin n) R) (hPP : Pinv * P = 1) :
    P * (D1 * D2) * Pinv = (P * D1 * Pinv) * (P * D2 * Pinv) := by
  calc
    P * (D1 * D2) * Pinv
      = P * D1 * (1 * D2) * Pinv := by rw [one_mul]; simp only [Matrix.mul_assoc]
    _ = P * D1 * ((Pinv * P) * D2) * Pinv := by rw [hPP]
    _ = (P * D1 * Pinv) * (P * D2 * Pinv) := by simp only [Matrix.mul_assoc]

private lemma cyclicPV_eval_injective {C : Type*} [Field C] {m : ℕ} (hm : 0 < m)
    {ζ : C} (hζ : IsPrimitiveRoot ζ m) :
    Function.Injective (Ideal.Quotient.lift
      (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
      (RingHom.pi fun j : Fin m ↦ Polynomial.evalRingHom (RatFunc.C (ζ ^ j.val)))
      (fun p hp ↦ by
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        ext j
        simp only [map_mul, RingHom.pi_apply, map_sub, map_pow, map_one, Polynomial.coe_evalRingHom,
          Polynomial.eval_X, Pi.zero_apply]
        have hpow : (RatFunc.C ζ ^ j.val : RatFunc C) ^ m = 1 := by
          simp only [← RatFunc.algebraMap_eq_C, ← map_pow]
          rw [← pow_mul, mul_comm j.val m, pow_mul, hζ.pow_eq_one, one_pow, map_one]
        rw [hpow, sub_self, zero_mul])) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [Ideal.Quotient.lift_mk] at hr
  have hroot : ∀ j : Fin m, p.IsRoot (RatFunc.C (ζ ^ j.val)) := fun j ↦ by
    simpa using congrFun hr j
  have hinj : Function.Injective (fun j : Fin m ↦ RatFunc.C (ζ ^ j.val)) := by
    intro a b hab
    exact Fin.ext (hζ.pow_inj a.isLt b.isLt (RatFunc.C_injective hab))
  have hdvd : (∏ j : Fin m, (Polynomial.X - Polynomial.C (RatFunc.C (ζ ^ j.val)))) ∣ p :=
    Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C hinj hab)
      (fun j _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroot j))
  rw [← cyclicPV_eval_root_prod hm hζ] at hdvd
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)

private noncomputable def cyclicPVDiffGalOfRoot {C : Type*} [Field C] {m : ℕ} {ζ c : C}
    (hζm : ζ ^ m = 1) (hc_pow : c ^ m = 1) (hc0 : c ≠ 0) :
    RingHom.DifferenceGal (shiftHom C) (cyclicPVAut hζm) :=
  let R := cyclicPVRing C m
  let t : R := cyclicPVVar C m
  let σR := cyclicPVAut hζm
  have hc_inv : c⁻¹ ^ m = 1 := by rw [inv_pow, hc_pow, inv_one]
  have hcm : (algebraMap (RatFunc C) R (RatFunc.C c) * t) ^ m = 1 := by
    rw [mul_pow, show t ^ m = 1 from cyclicPVVar_pow_m m, mul_one, ← map_pow,
      ← RatFunc.algebraMap_eq_C, ← map_pow, hc_pow, map_one, map_one]
  have hc_invm : (algebraMap (RatFunc C) R (RatFunc.C c⁻¹) * t) ^ m = 1 := by
    rw [mul_pow, show t ^ m = 1 from cyclicPVVar_pow_m m, mul_one, ← map_pow,
      ← RatFunc.algebraMap_eq_C, ← map_pow, hc_inv, map_one, map_one]
  let toHom : R →ₐ[RatFunc C] R :=
    Ideal.Quotient.liftₐ (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
      (Polynomial.aeval (algebraMap (RatFunc C) R (RatFunc.C c) * t))
      (fun p hp ↦ by
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        rw [map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, hcm, sub_self, zero_mul])
  let invHom : R →ₐ[RatFunc C] R :=
    Ideal.Quotient.liftₐ (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
      (Polynomial.aeval (algebraMap (RatFunc C) R (RatFunc.C c⁻¹) * t))
      (fun p hp ↦ by
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        rw [map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, hc_invm, sub_self, zero_mul])
  have hto_t : toHom t = algebraMap (RatFunc C) R (RatFunc.C c) * t := by
    change Polynomial.aeval (algebraMap (RatFunc C) R (RatFunc.C c) * t) Polynomial.X = _
    exact Polynomial.aeval_X _
  have hinv_t : invHom t = algebraMap (RatFunc C) R (RatFunc.C c⁻¹) * t := by
    change Polynomial.aeval (algebraMap (RatFunc C) R (RatFunc.C c⁻¹) * t) Polynomial.X = _
    exact Polynomial.aeval_X _
  have hcc_inv : algebraMap (RatFunc C) R (RatFunc.C c) *
      algebraMap (RatFunc C) R (RatFunc.C c⁻¹) = 1 := by
    rw [← RatFunc.algebraMap_eq_C, ← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
  have hc_invc : algebraMap (RatFunc C) R (RatFunc.C c⁻¹) *
      algebraMap (RatFunc C) R (RatFunc.C c) = 1 := by
    rw [mul_comm, hcc_inv]
  have hleft_inv : ∀ r : R, invHom (toHom r) = r := by
    intro r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | monomial k a =>
      have hmk : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
          (Polynomial.monomial k a) = algebraMap (RatFunc C) R a * t ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmk, map_mul, map_pow, map_mul, map_pow, toHom.commutes, invHom.commutes]
      rw [hto_t, map_mul, invHom.commutes, hinv_t, ← mul_assoc, hcc_inv, one_mul]
  have hright_inv : ∀ r : R, toHom (invHom r) = r := by
    intro r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | monomial k a =>
      have hmk : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
          (Polynomial.monomial k a) = algebraMap (RatFunc C) R a * t ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmk, map_mul, map_pow, map_mul, map_pow, invHom.commutes, toHom.commutes]
      rw [hinv_t, map_mul, toHom.commutes, hto_t, ← mul_assoc, hc_invc, one_mul]
  let eAlg : R ≃ₐ[RatFunc C] R :=
    { toHom with invFun := invHom, left_inv := hleft_inv, right_inv := hright_inv }
  have hto_comm : ∀ r : R, σR (toHom r) = toHom (σR r) := by
    intro r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | monomial k a =>
      have hmk : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
          (Polynomial.monomial k a) = algebraMap (RatFunc C) R a * t ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      have hto_alg : ∀ f : RatFunc C, toHom (algebraMap (RatFunc C) R f) =
          algebraMap (RatFunc C) R f := fun f ↦ toHom.commutes f
      have hσ_alg : ∀ f : RatFunc C, σR (algebraMap (RatFunc C) R f) =
          algebraMap (RatFunc C) R (shiftHom C f) := cyclicPVAut_algebraMap _
      have hσ_t : σR t = algebraMap (RatFunc C) R (RatFunc.C ζ) * t := cyclicPVAut_var _
      rw [hmk]
      simp only [map_mul, map_pow, hto_alg, hto_t, hσ_alg, hσ_t, shiftHom_C]
      ring
  ⟨eAlg, RingHom.ext hto_comm⟩

private lemma cyclicPVDiffGalOfRoot_var {C : Type*} [Field C] {m : ℕ} {ζ c : C}
    (hζm : ζ ^ m = 1) (hc_pow : c ^ m = 1) (hc0 : c ≠ 0) :
    (cyclicPVDiffGalOfRoot hζm hc_pow hc0).toAlgEquiv (cyclicPVVar C m) =
      algebraMap C (cyclicPVRing C m) c * cyclicPVVar C m := by
  change Polynomial.aeval
      (algebraMap (RatFunc C) (cyclicPVRing C m) (RatFunc.C c) * cyclicPVVar C m)
      Polynomial.X = _
  rw [Polynomial.aeval_X, IsScalarTower.algebraMap_apply C (RatFunc C) (cyclicPVRing C m),
    RatFunc.algebraMap_eq_C]

private lemma cyclicPV_adjoin {C : Type*} [Field C] {n m : ℕ} (hm : 0 < m)
    {ζ : C} (hζ : IsPrimitiveRoot ζ m)
    (P : Matrix.GeneralLinearGroup (Fin n) C) (e : Fin n → ℕ)
    (h : Matrix.GeneralLinearGroup (Fin n) C) (hord : orderOf h = m)
    (hdiag : h = P * glDiagonal (fun i ↦ Units.mk0 (ζ ^ e i)
      (pow_ne_zero _ (hζ.ne_zero hm.ne'))) * P⁻¹) :
    Algebra.adjoin (RatFunc C)
      (Set.range (fun ij : Fin n × Fin n ↦
          ((cyclicPVZ hm P e : Matrix (Fin n) (Fin n) (cyclicPVRing C m))) ij.1 ij.2) ∪
        {((↑(cyclicPVZ hm P e)⁻¹ : Matrix (Fin n) (Fin n) (cyclicPVRing C m))).det}) = ⊤ := by
  let R := cyclicPVRing C m
  let t : R := cyclicPVVar C m
  let Z : Matrix.GeneralLinearGroup (Fin n) R := cyclicPVZ hm P e
  let S := Algebra.adjoin (RatFunc C)
    (Set.range (fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) R) ij.1 ij.2) ∪
      {(↑Z⁻¹ : Matrix (Fin n) (Fin n) R).det})
  have hZ_mem : ∀ i j, (Z : Matrix (Fin n) (Fin n) R) i j ∈ S := fun i j ↦
    Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
  have hZinv_det_mem : (↑Z⁻¹ : Matrix (Fin n) (Fin n) R).det ∈ S :=
    Algebra.subset_adjoin (Or.inr rfl)
  have hZinv_mem : ∀ i j, (↑Z⁻¹ : Matrix (Fin n) (Fin n) R) i j ∈ S := by
    have hadj := gl_inv_eq_det_smul_adjugate Z
    intro i j
    rw [hadj, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
    refine Subalgebra.mul_mem S hZinv_det_mem ?_
    rw [Matrix.det_apply]
    refine Subalgebra.sum_mem S fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Subalgebra.mul_mem S (S.intCast_mem _) ?_
    refine Subalgebra.prod_mem S fun k _ ↦ ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · simp only [Pi.single_apply]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · exact hZ_mem _ _
  have hC_mem : ∀ c : C, algebraMap C R c ∈ S := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply C (RatFunc C) R]
    exact S.algebraMap_mem _
  have hPinvZP : ∀ i : Fin n, (cyclicPVVarUnit hm ^ e i : Rˣ).1 ∈ S := by
    intro i
    have hdiag_entry :
        ((Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ : Matrix (Fin n) (Fin n) R) *
          (Z : Matrix (Fin n) (Fin n) R) *
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R)) i i =
        (cyclicPVVarUnit hm ^ e i : Rˣ).1 := by
      have hZ_eq : Z = Matrix.GeneralLinearGroup.map (algebraMap C R) P *
          glDiagonal (fun k ↦ cyclicPVVarUnit hm ^ e k) *
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P)⁻¹ := rfl
      have heq := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) R ↦
        (M : Matrix (Fin n) (Fin n) R) i i)
        (show Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ * Z *
            Matrix.GeneralLinearGroup.map (algebraMap C R) P =
            glDiagonal (fun k ↦ cyclicPVVarUnit hm ^ e k) by
          rw [hZ_eq, map_inv]; group)
      simpa [Matrix.GeneralLinearGroup.coe_mul, glDiagonal_coe] using heq
    rw [← hdiag_entry]
    simp only [Matrix.mul_apply, Matrix.GeneralLinearGroup.map_apply]
    refine S.sum_mem fun k _ ↦ S.mul_mem
      (S.sum_mem fun l _ ↦ S.mul_mem (hC_mem _) (hZ_mem l k)) (hC_mem _)
  have hPinvZinvP : ∀ i : Fin n, ((cyclicPVVarUnit hm ^ e i)⁻¹ : Rˣ).1 ∈ S := by
    intro i
    let D : Matrix.GeneralLinearGroup (Fin n) R := glDiagonal (fun k ↦ cyclicPVVarUnit hm ^ e k)
    have hdiag_entry :
        ((Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ : Matrix (Fin n) (Fin n) R) *
          (↑Z⁻¹ : Matrix (Fin n) (Fin n) R) *
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R)) i i =
        ((cyclicPVVarUnit hm ^ e i)⁻¹ : Rˣ).1 := by
      have hZinv_eq : Z⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap C R) P * D⁻¹ *
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P)⁻¹ := by
        change (Matrix.GeneralLinearGroup.map (algebraMap C R) P * D *
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P)⁻¹)⁻¹ = _
        rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
      have heq := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) R ↦
        (M : Matrix (Fin n) (Fin n) R) i i)
        (show Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ * Z⁻¹ *
            Matrix.GeneralLinearGroup.map (algebraMap C R) P = D⁻¹ by
          rw [hZinv_eq, map_inv]; group)
      have hdiag_inv : ((D⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
          Matrix (Fin n) (Fin n) R) i i =
          ((cyclicPVVarUnit hm ^ e i)⁻¹ : Rˣ).1 := by
        have h1 : glDiagonal (fun k ↦ (cyclicPVVarUnit hm ^ e k)⁻¹) = D⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          ext a b
          by_cases hab : a = b
          · subst hab; simp [D, ← mul_pow]
          · simp [D, hab]
        rw [← h1, glDiagonal_coe, Matrix.diagonal_apply_eq]
      simpa [Matrix.GeneralLinearGroup.coe_mul, hdiag_inv] using heq
    rw [← hdiag_entry]
    simp only [Matrix.mul_apply, Matrix.GeneralLinearGroup.map_apply]
    refine S.sum_mem fun k _ ↦ S.mul_mem
      (S.sum_mem fun l _ ↦ S.mul_mem (hC_mem _) (hZinv_mem l k)) (hC_mem _)
  have hunit_zpow : ∀ (i : Fin n) (a : ℤ), ((cyclicPVVarUnit hm ^ e i) ^ a : Rˣ).1 ∈ S := by
    intro i a
    induction a with
    | zero => simp [S.one_mem]
    | succ a ih =>
      rw [zpow_add_one, Units.val_mul]
      exact S.mul_mem ih (hPinvZP i)
    | pred a ih =>
      rw [zpow_sub_one, Units.val_mul]
      exact S.mul_mem ih (hPinvZinvP i)
  have hIz : (1 : ℤ) ∈ Ideal.span (Set.insert (m : ℤ) (Set.range fun i : Fin n ↦ (e i : ℤ))) := by
    let Iz : Ideal ℤ :=
      Ideal.span (Set.insert (m : ℤ) (Set.range fun i : Fin n ↦ (e i : ℤ)))
    let d := Submodule.IsPrincipal.generator Iz
    have hd_dvd : ∀ x ∈ Iz, d ∣ x := fun x hx ↦ by
      rw [← Submodule.IsPrincipal.span_singleton_generator Iz] at hx
      exact Ideal.mem_span_singleton.mp hx
    have hdm : d ∣ (m : ℤ) := hd_dvd (m : ℤ) (Ideal.subset_span (Set.mem_insert _ _))
    have hde : ∀ i : Fin n, d ∣ (e i : ℤ) := fun i ↦
      hd_dvd (e i : ℤ) (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    have hd_ne : d ≠ 0 := fun h0 ↦
      Nat.cast_ne_zero.mpr hm.ne' (zero_dvd_iff.mp (h0 ▸ hdm))
    obtain ⟨k_int, hk_eq⟩ := hdm
    have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
    have hpow_k : h ^ k_int.natAbs = 1 := by
      rw [hdiag]
      have hdiag_1 : glDiagonal (fun _ : Fin n ↦ (1 : Cˣ)) = 1 := by
        ext a b
        by_cases hab : a = b <;> simp [hab]
      have hconj : (P * glDiagonal (fun i ↦
          Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) * P⁻¹) ^ k_int.natAbs =
          P * glDiagonal (fun i ↦
            (Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) ^ k_int.natAbs) * P⁻¹ := by
        induction k_int.natAbs with
        | zero => simp [hdiag_1]
        | succ a ih =>
          have hdiag_mul : glDiagonal (fun i ↦
              (Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) ^ a) *
              glDiagonal (fun i ↦ Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) =
              glDiagonal (fun i ↦
                (Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) ^ (a + 1)) := by
            ext r c
            by_cases hrc : r = c <;> simp [hrc, pow_succ]
          rw [pow_succ, ih]
          calc
            P * glDiagonal (fun i ↦
                (Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) ^ a) * P⁻¹ *
                (P * glDiagonal (fun i ↦ Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) * P⁻¹)
              = P * (glDiagonal (fun i ↦
                  (Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) ^ a) * (P⁻¹ * P) *
                  glDiagonal (fun i ↦ Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0))) * P⁻¹ := by
                simp only [mul_assoc]
            _ = P * glDiagonal (fun i ↦
                  (Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) ^ (a + 1)) * P⁻¹ := by
                rw [inv_mul_cancel, mul_one, hdiag_mul]
      rw [hconj]
      have hdiag1 : glDiagonal (fun i ↦
          (Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) ^ k_int.natAbs) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          obtain ⟨q_i, hqi_eq⟩ := hde i
          have hz1 : (Units.mk0 ζ hζ0 : Cˣ) ^ (m : ℤ) = 1 := by
            rw [zpow_natCast]; ext1; exact hζ.pow_eq_one
          have hzd : (Units.mk0 ζ hζ0 : Cˣ) ^ ((e i : ℤ) * k_int) = 1 := by
            calc
              (Units.mk0 ζ hζ0 : Cˣ) ^ ((e i : ℤ) * k_int)
                = (Units.mk0 ζ hζ0 : Cˣ) ^ (q_i * (d * k_int)) := by
                  rw [hqi_eq]; ring_nf
              _ = ((Units.mk0 ζ hζ0 : Cˣ) ^ (m : ℤ)) ^ q_i := by
                  rw [← hk_eq, mul_comm q_i (m : ℤ), zpow_mul]
              _ = 1 := by rw [hz1, one_zpow]
          have hpow1 : (ζ ^ e i) ^ k_int.natAbs = 1 := by
            have hu_pow : (Units.mk0 ζ hζ0 : Cˣ) ^ (e i * k_int.natAbs) = 1 := by
              rcases Int.natAbs_eq k_int with hks | hks
              · rw [← zpow_natCast, Nat.cast_mul, ← hks, hzd]
              · rw [← zpow_natCast, Nat.cast_mul]
                have hek : ((k_int.natAbs : ℕ) : ℤ) = -k_int := by omega
                rw [hek, mul_neg, zpow_neg, hzd, inv_one]
            rw [pow_mul] at hu_pow
            have hv := congrArg Units.val hu_pow
            simpa using hv
          simp [hpow1]
        · simp [hij]
      rw [hdiag1, mul_one, mul_inv_cancel]
    have hm_dvd_k : m ∣ k_int.natAbs := hord ▸ orderOf_dvd_of_pow_eq_one hpow_k
    have hmk_abs : m = d.natAbs * k_int.natAbs := by
      have := congrArg Int.natAbs hk_eq
      simpa [Int.natAbs_mul] using this
    have hk_pos : 0 < k_int.natAbs := Nat.pos_of_ne_zero fun hk0 ↦ by
      rw [hk0, mul_zero] at hmk_abs
      omega
    have hk_le_m : k_int.natAbs ≤ m := by
      have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd_ne
      have hle := Nat.le_mul_of_pos_left k_int.natAbs hd_pos
      rwa [← hmk_abs] at hle
    have hk_eq_m : k_int.natAbs = m :=
      Nat.le_antisymm hk_le_m (Nat.le_of_dvd hk_pos hm_dvd_k)
    have hd_abs_1 : d.natAbs = 1 := by
      nlinarith [hm, hmk_abs, hk_eq_m]
    have hd_unit : IsUnit d := Int.isUnit_iff_natAbs_eq.mpr hd_abs_1
    have htop : Iz = ⊤ :=
      (Submodule.IsPrincipal.span_singleton_generator Iz).symm.trans
        (Ideal.span_singleton_eq_top.mpr hd_unit)
    change (1 : ℤ) ∈ Iz
    rw [htop]
    exact Submodule.mem_top
  change (1 : ℤ) ∈ Ideal.span (insert (m : ℤ) (Set.range fun i : Fin n ↦ (e i : ℤ))) at hIz
  rw [Ideal.mem_span_insert] at hIz
  obtain ⟨cm, z, hz_mem, h1_eq⟩ := hIz
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hz_mem
  obtain ⟨c, hc_eq⟩ := hz_mem
  have hsum_eq : (1 : ℤ) = cm * (m : ℤ) + ∑ i : Fin n, c i * (e i : ℤ) := by
    rw [h1_eq, ← hc_eq]
    simp [Finsupp.sum_fintype]
  have ht_eq : t = (∏ i : Fin n, ((cyclicPVVarUnit hm ^ e i) ^ c i : Rˣ)).1 := by
    have hzsum : ∀ (s : Finset (Fin n)) (g : Fin n → ℤ),
        (∏ i ∈ s, cyclicPVVarUnit hm ^ g i : Rˣ) = cyclicPVVarUnit hm ^ ∑ i ∈ s, g i := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.prod_insert has, Finset.sum_insert has, ih, zpow_add]
    have hpm : cyclicPVVarUnit (C := C) hm ^ m = 1 := by
      ext1; simp [cyclicPVVarUnit, cyclicPVVar_pow_m]
    have hcm_pow : (cyclicPVVarUnit (C := C) hm ^ (cm * (m : ℤ)))⁻¹ = 1 := by
      rw [mul_comm, zpow_mul, zpow_natCast, hpm, one_zpow, inv_one]
    have hu_prod : (∏ i : Fin n, (cyclicPVVarUnit hm ^ e i) ^ c i : Rˣ) =
        cyclicPVVarUnit hm := by
      calc
        (∏ i : Fin n, (cyclicPVVarUnit hm ^ e i) ^ c i)
          = ∏ i : Fin n, cyclicPVVarUnit hm ^ ((e i : ℤ) * c i) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← zpow_natCast, ← zpow_mul]
        _ = cyclicPVVarUnit hm ^ (∑ i : Fin n, (e i : ℤ) * c i) :=
            hzsum Finset.univ (fun i ↦ (e i : ℤ) * c i)
        _ = cyclicPVVarUnit hm ^ ((1 : ℤ) - cm * (m : ℤ)) := by
            congr 1
            simp only [mul_comm (e _ : ℤ) (c _)]
            linear_combination -hsum_eq
        _ = cyclicPVVarUnit hm * (cyclicPVVarUnit hm ^ (cm * (m : ℤ)))⁻¹ := by
            rw [zpow_sub, zpow_one]
        _ = cyclicPVVarUnit hm := by rw [hcm_pow, mul_one]
    rw [hu_prod]; rfl
  have ht_mem : t ∈ S := by
    have hprod_val : (∏ i : Fin n, ((cyclicPVVarUnit hm ^ e i) ^ c i : Rˣ)).1 =
        ∏ i : Fin n, ((cyclicPVVarUnit hm ^ e i) ^ c i : Rˣ).1 :=
      map_prod (Units.coeHom R) _ _
    rw [ht_eq, hprod_val]
    exact S.prod_mem fun i _ ↦ hunit_zpow i (c i)
  suffices hmem : ∀ p : Polynomial (RatFunc C),
      Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))}) p ∈ S by
    rw [eq_top_iff]
    intro r _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact hmem p
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact S.add_mem hp hq
  | monomial k a =>
    have hmk : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
        (Polynomial.monomial k a) = algebraMap (RatFunc C) R a * t ^ k := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rfl
    rw [hmk]
    exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem ht_mem k)

/-- **§4.4** (`\label{sub_original_8_4}`): For a finite cyclic group $G = \langle h \rangle$ of
order $m > 0$ diagonalized over $C$ as $h = P \mathrm{diag}(\zeta^{e_1}, \dots, \zeta^{e_n})
P^{-1}$ with a primitive $m$-th root of unity $\zeta \in C$, $(R, \sigma_R, Z)$ with
$R = K[t]/(t^m - 1)$, $\sigma_R(t) = \zeta t$, and $Z = P \mathrm{diag}(t^{e_i}) P^{-1}$
is a difference Picard--Vessiot ring for $\sigma(Y) = h Y$ over $(K, \sigma)$, and the image of its
difference Galois group is precisely $\langle h \rangle$. -/
theorem cyclicPV_isPV_and_gal_eq {C : Type*} [Field C] [CharZero C] {n m : ℕ} (hm : 0 < m)
    {ζ : C} (hζ : IsPrimitiveRoot ζ m)
    (P : Matrix.GeneralLinearGroup (Fin n) C) (e : Fin n → ℕ)
    (h : Matrix.GeneralLinearGroup (Fin n) C) (hord : orderOf h = m)
    (hdiag : h = P * glDiagonal (fun i ↦ Units.mk0 (ζ ^ e i)
      (pow_ne_zero _ (hζ.ne_zero hm.ne'))) * P⁻¹) :
    (cyclicPVAut hζ.pow_eq_one).IsDifferencePicardVessiotRingFor (shiftHom C)
        (Matrix.GeneralLinearGroup.map RatFunc.C h : Matrix (Fin n) (Fin n) (RatFunc C))
        (cyclicPVZ hm P e) ∧
      Set.range (fun τ : RingHom.DifferenceGal (shiftHom C) (cyclicPVAut hζ.pow_eq_one) ↦
          RingHom.differenceGalMatrix (cyclicPVZ hm P e) τ.toAlgEquiv) =
        Set.range (fun j : ZMod m ↦
          Matrix.GeneralLinearGroup.map (algebraMap C (cyclicPVRing C m)) (h ^ j.val)) := by
  let R := cyclicPVRing C m
  let σR := cyclicPVAut hζ.pow_eq_one
  let t : R := cyclicPVVar C m
  let Z : Matrix.GeneralLinearGroup (Fin n) R := cyclicPVZ hm P e
  let φ : R →+* (Fin m → RatFunc C) :=
    Ideal.Quotient.lift (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
      (RingHom.pi fun j : Fin m ↦ Polynomial.evalRingHom (RatFunc.C (ζ ^ j.val)))
      (fun p hp ↦ by
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        ext j
        simp only [map_mul, RingHom.pi_apply, map_sub, map_pow, map_one, Polynomial.coe_evalRingHom,
          Polynomial.eval_X, Pi.zero_apply]
        have hpow : (RatFunc.C ζ ^ j.val : RatFunc C) ^ m = 1 := by
          simp only [← RatFunc.algebraMap_eq_C, ← map_pow]
          rw [← pow_mul, mul_comm j.val m, pow_mul, hζ.pow_eq_one, one_pow, map_one]
        rw [hpow, sub_self, zero_mul])
  have hφ_inj : Function.Injective φ := cyclicPV_eval_injective hm hζ
  have hφ_alg : ∀ (f : RatFunc C) (j : Fin m),
      φ (algebraMap (RatFunc C) (cyclicPVRing C m) f) j = f := fun f j ↦ by
    dsimp [φ]
    rw [show algebraMap (RatFunc C) (cyclicPVRing C m) f =
        Ideal.Quotient.mk _ (Polynomial.C f) from rfl,
      Ideal.Quotient.lift_mk]
    simp
  have hφ_t : ∀ j : Fin m, φ (cyclicPVVar C m) j = RatFunc.C (ζ ^ j.val) := fun j ↦ by
    dsimp [φ, cyclicPVVar]
    rw [Ideal.Quotient.lift_mk]
    simp
  have hφ_σR : ∀ (r : R) (j : Fin m),
      φ (σR r) j = shiftHom C (φ r ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩) := by
    intro r j
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Pi.add_apply] at hp hq ⊢
      rw [hp, hq]
    | monomial k a =>
      have hmk : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ m - (1 : Polynomial (RatFunc C))})
          (Polynomial.monomial k a) =
          algebraMap (RatFunc C) (cyclicPVRing C m) a * (cyclicPVVar C m) ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      have hpow_z : ζ ^ ((j.val + 1) % m) = ζ * ζ ^ j.val := by
        rw [← pow_succ']
        conv_rhs =>
          rw [← Nat.div_add_mod (j.val + 1) m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      rw [hmk, map_mul, map_pow]
      change φ (σR (algebraMap (RatFunc C) (cyclicPVRing C m) a) *
          σR (cyclicPVVar C m) ^ k) j =
        shiftHom C (φ (algebraMap (RatFunc C) (cyclicPVRing C m) a *
          cyclicPVVar C m ^ k) ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩)
      rw [cyclicPVAut_algebraMap, cyclicPVAut_var]
      simp only [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, hφ_alg, hφ_t, shiftHom_C]
      congr 1
      rw [← map_pow, ← map_pow, ← map_mul, ← hpow_z]
  let idem : Fin m → R := fun j ↦
    algebraMap (RatFunc C) (cyclicPVRing C m) (RatFunc.C (m : C)⁻¹) *
      ∑ k ∈ Finset.range m,
        algebraMap (RatFunc C) (cyclicPVRing C m) (RatFunc.C ((ζ ^ j.val)⁻¹ ^ k)) *
          (cyclicPVVar C m) ^ k
  have hφ_idem : ∀ j l : Fin m, φ (idem j) l = if l = j then 1 else 0 := by
    intro j l
    have hφ_tk : ∀ k : ℕ, φ ((cyclicPVVar C m) ^ k) l = RatFunc.C (ζ ^ l.val) ^ k :=
      fun k ↦ by rw [map_pow, Pi.pow_apply, hφ_t]
    dsimp only [idem]
    rw [map_mul, Pi.mul_apply, hφ_alg, map_sum, Finset.sum_apply]
    simp_rw [map_mul, Pi.mul_apply, hφ_alg, hφ_tk]
    have hsum_eq : (∑ k ∈ Finset.range m,
        RatFunc.C ((ζ ^ j.val)⁻¹ ^ k) * (RatFunc.C (ζ ^ l.val) : RatFunc C) ^ k) =
        RatFunc.C (∑ k ∈ Finset.range m, (ζ ^ l.val * (ζ ^ j.val)⁻¹) ^ k) := by
      symm
      rw [← RatFunc.algebraMap_eq_C, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← map_pow, ← map_mul, mul_pow, mul_comm]
    rw [hsum_eq, ← RatFunc.algebraMap_eq_C, ← map_mul]
    by_cases hlj : l = j
    · subst hlj
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        mul_inv_cancel₀ (pow_ne_zero _ (hζ.ne_zero hm.ne'))]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero (R := C).mpr hm.ne'), map_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hlj h).elim)]
      have hne1 : ζ ^ l.val * (ζ ^ j.val)⁻¹ ≠ 1 := by
        intro h1
        apply hlj
        apply Fin.ext
        exact hζ.pow_inj l.isLt j.isLt (eq_of_mul_inv_eq_one h1)
      have hpowm : (ζ ^ l.val * (ζ ^ j.val)⁻¹) ^ m = 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm l.val m, mul_comm j.val m,
          pow_mul, pow_mul, hζ.pow_eq_one]
        simp
      have hsum0 : ∑ k ∈ Finset.range m, (ζ ^ l.val * (ζ ^ j.val)⁻¹) ^ k = 0 := by
        have hg := geom_sum_mul (ζ ^ l.val * (ζ ^ j.val)⁻¹) m
        rw [hpowm, sub_self] at hg
        exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne1)
      rw [hsum0, mul_zero, map_zero]
  have hidem_sum : ∑ j : Fin m, idem j = 1 := by
    apply hφ_inj
    ext l
    simp only [map_sum, map_one, Finset.sum_apply, Pi.one_apply, hφ_idem]
    simp
  have hσR_idem : ∀ j : Fin m,
      σR (idem j) = idem ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm⟩ := by
    intro j
    apply hφ_inj
    ext l
    rw [hφ_σR, hφ_idem, hφ_idem]
    have : NeZero m := ⟨hm.ne'⟩
    by_cases h1 : ⟨(l.val + 1) % m, Nat.mod_lt _ hm⟩ = j
    · have hl : l = ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm⟩ := by
        have hval := congrArg (fun x : Fin m ↦ (x.val : ZMod m)) h1
        dsimp at hval
        apply Fin.ext
        dsimp
        have hz : (l.val : ZMod m) = (((j.val + m - 1) % m : ℕ) : ZMod m) := by
          rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
            add_zero, Nat.cast_one]
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one] at hval
          rw [← hval]
          ring
        rw [ZMod.natCast_eq_natCast_iff'] at hz
        exact (Nat.mod_eq_of_lt l.isLt).symm.trans (hz.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hm)))
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (by convert hl)).elim), map_one]
    · have hl : l ≠ ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm⟩ := by
        intro heq
        apply h1
        have hval := congrArg (fun x : Fin m ↦ (x.val : ZMod m)) heq
        dsimp at hval
        apply Fin.ext
        dsimp
        have hz : (((l.val + 1) : ℕ) : ZMod m) = (j.val : ZMod m) := by
          rw [Nat.cast_add, Nat.cast_one, hval, ZMod.natCast_mod, Nat.cast_sub (by omega),
            Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
          ring
        rw [ZMod.natCast_eq_natCast_iff'] at hz
        simpa [Nat.mod_eq_of_lt j.isLt] using hz
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hl (by convert h)).elim), map_zero]
  have hcomm : ∀ f : RatFunc C, σR (algebraMap (RatFunc C) R f) =
      algebraMap (RatFunc C) R (shiftHom C f) := cyclicPVAut_algebraMap hζ.pow_eq_one
  have hsimple : σR.IsSimpleDifferenceRing := by
    rw [RingHom.isSimpleDifferenceRing_iff]
    refine ⟨nontrivial_iff.mpr ⟨0, 1, fun h01 ↦ ?_⟩, fun I hI ↦ ?_⟩
    · have h0 : φ 0 ⟨0, hm⟩ = φ 1 ⟨0, hm⟩ := congrArg (fun x ↦ φ x ⟨0, hm⟩) h01
      simp at h0
    · by_cases hbot : I = ⊥
      · exact Or.inl hbot
      · right
        obtain ⟨r, hrI, hr0⟩ := (Submodule.ne_bot_iff I).mp hbot
        have hφr0 : φ r ≠ 0 := fun h0 ↦ hr0 (hφ_inj (h0.trans (map_zero φ).symm))
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hφr0
        have he_mul : r * idem j₀ = algebraMap (RatFunc C) R (φ r j₀) * idem j₀ := by
          apply hφ_inj
          ext l
          simp only [map_mul, Pi.mul_apply, hφ_idem]
          change φ r l * (if l = j₀ then 1 else 0) =
            φ (algebraMap (RatFunc C) (cyclicPVRing C m) (φ r j₀)) l *
              (if l = j₀ then 1 else 0)
          rw [hφ_alg]
          split_ifs with hlj
          · subst hlj; rfl
          · simp
        have hidem_j₀ : idem j₀ ∈ I := by
          have h1 : algebraMap (RatFunc C) R (φ r j₀) * idem j₀ ∈ I :=
            he_mul ▸ I.mul_mem_right (idem j₀) hrI
          have h2 := I.mul_mem_left (algebraMap (RatFunc C) R (φ r j₀)⁻¹) h1
          rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hj₀, map_one, one_mul] at h2
        have hall_idem : ∀ k : ℕ,
            idem ⟨(j₀.val + k * (m - 1)) % m, Nat.mod_lt _ hm⟩ ∈ I := by
          intro k
          induction k with
          | zero =>
            simpa [Nat.mod_eq_of_lt j₀.isLt] using hidem_j₀
          | succ k ih =>
            have hstep := hI ih
            rw [hσR_idem] at hstep
            have hidx : (j₀.val + (k + 1) * (m - 1)) % m =
                ((j₀.val + k * (m - 1)) % m + m - 1) % m := by
              have hsub : (j₀.val + k * (m - 1)) % m + m - 1 =
                  (j₀.val + k * (m - 1)) % m + (m - 1) := by omega
              symm
              rw [hsub, Nat.mod_add_mod]
              congr 1
              ring
            convert hstep using 2
            exact Fin.ext hidx
        have hall : ∀ j : Fin m, idem j ∈ I := by
          intro j
          have : NeZero m := ⟨hm.ne'⟩
          let k := (j₀.val + m - j.val) % m
          have hk : (j₀.val + k * (m - 1)) % m = j.val := by
            have hjlt := j.isLt
            have hz : ((j₀.val + k * (m - 1) : ℕ) : ZMod m) = (j.val : ZMod m) := by
              push_cast [k]
              rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_sub hm,
                Nat.cast_add, ZMod.natCast_self, add_zero]
              ring
            rw [ZMod.natCast_eq_natCast_iff'] at hz
            simpa [Nat.mod_eq_of_lt hjlt] using hz
          have hfin : (⟨(j₀.val + k * (m - 1)) % m, Nat.mod_lt _ hm⟩ : Fin m) = j :=
            Fin.ext hk
          exact hfin ▸ hall_idem k
        rw [Ideal.eq_top_iff_one, ← hidem_sum]
        exact I.sum_mem fun j _ ↦ hall j
  have hfund : σR.IsDifferenceFundamentalMatrix
      ((Matrix.GeneralLinearGroup.map RatFunc.C h : Matrix (Fin n) (Fin n) (RatFunc C)).map
        (algebraMap (RatFunc C) R)) Z := by
    rw [RingHom.isDifferenceFundamentalMatrix_iff]
    have hZ_eq : (Z : Matrix (Fin n) (Fin n) R) =
        (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) *
          Matrix.diagonal (fun i ↦ t ^ e i) *
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
            Matrix (Fin n) (Fin n) R) := by
      dsimp only [Z, cyclicPVZ]
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, ← map_inv]
      have hv : ((cyclicPVVarUnit hm : (cyclicPVRing C m)ˣ) : cyclicPVRing C m) =
          cyclicPVVar C m := rfl
      simp only [glDiagonal_coe, Units.val_pow_eq_pow_val, hv]
      rfl
    have hmapC_fix : ∀ c : C, σR (algebraMap C R c) = algebraMap C R c := by
      intro c
      have heq : algebraMap C R c = algebraMap (RatFunc C) R (RatFunc.C c) := by
        rw [IsScalarTower.algebraMap_apply C (RatFunc C) R, RatFunc.algebraMap_eq_C]
      rw [heq, hcomm, shiftHom_C]
    have hP_map : ((Matrix.GeneralLinearGroup.map (algebraMap C R) P :
        Matrix (Fin n) (Fin n) R)).map σR =
        (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) := by
      ext i j; simp only [Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply, hmapC_fix]
    have hPinv_map : (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
        Matrix (Fin n) (Fin n) R).map σR =
        (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ : Matrix (Fin n) (Fin n) R) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply, hmapC_fix]
    have hD_map : (Matrix.diagonal (fun i ↦ t ^ e i)).map σR =
        Matrix.diagonal (fun i ↦ algebraMap C R (ζ ^ e i)) *
          Matrix.diagonal (fun i ↦ t ^ e i) := by
      have hC : algebraMap (RatFunc C) (cyclicPVRing C m) (RatFunc.C ζ) = algebraMap C R ζ := by
        rw [IsScalarTower.algebraMap_apply C (RatFunc C) (cyclicPVRing C m),
          RatFunc.algebraMap_eq_C]
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.map_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_eq, map_pow]
        change σR (cyclicPVVar C m) ^ e i = algebraMap C R (ζ ^ e i) * t ^ e i
        rw [cyclicPVAut_var, mul_pow, hC, ← map_pow]
      · simp [hij]
    have hh_map : (Matrix.GeneralLinearGroup.map RatFunc.C h :
        Matrix (Fin n) (Fin n) (RatFunc C)).map (algebraMap (RatFunc C) R) =
        (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) *
          Matrix.diagonal (fun i ↦ algebraMap C R (ζ ^ e i)) *
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
            Matrix (Fin n) (Fin n) R) := by
      have h1 : (Matrix.GeneralLinearGroup.map RatFunc.C h :
          Matrix (Fin n) (Fin n) (RatFunc C)).map (algebraMap (RatFunc C) R) =
          (Matrix.GeneralLinearGroup.map (algebraMap C R) h : Matrix (Fin n) (Fin n) R) := by
        ext i j
        simp [IsScalarTower.algebraMap_apply C (RatFunc C) R, RatFunc.algebraMap_eq_C]
      rw [h1, hdiag, map_mul, map_mul, map_inv, Matrix.GeneralLinearGroup.coe_mul,
        Matrix.GeneralLinearGroup.coe_mul]
      ext i j
      simp [glDiagonal_coe, map_pow]
    rw [hZ_eq, Matrix.map_mul, Matrix.map_mul, hP_map, hPinv_map, hD_map, hh_map]
    have hPPinv : (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
        Matrix (Fin n) (Fin n) R) *
        (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one,
        Matrix.GeneralLinearGroup.coe_one]
    exact mat_conj_mul
      (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R)
      (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ : Matrix (Fin n) (Fin n) R)
      (Matrix.diagonal fun i ↦ algebraMap C R (ζ ^ e i))
      (Matrix.diagonal fun i ↦ t ^ e i) hPPinv
  have hadjoin : Algebra.adjoin (RatFunc C)
      (Set.range (fun ij : Fin n × Fin n ↦ (Z : Matrix (Fin n) (Fin n) R) ij.1 ij.2) ∪
        {(↑Z⁻¹ : Matrix (Fin n) (Fin n) R).det}) = ⊤ :=
    cyclicPV_adjoin hm hζ P e h hord hdiag
  have hno : RingHom.HasNoNewConstants (shiftHom C) σR := by
    rw [RingHom.hasNoNewConstants_iff]
    intro r hr
    have hstep : ∀ k : ℕ,
        φ r ⟨0, hm⟩ = ((shiftHom C)^[k]) (φ r ⟨k % m, Nat.mod_lt _ hm⟩) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep1 : φ r ⟨k % m, Nat.mod_lt _ hm⟩ =
            shiftHom C (φ r ⟨(k + 1) % m, Nat.mod_lt _ hm⟩) := by
          conv_lhs => rw [← hr]
          rw [hφ_σR]
          exact congrArg (fun x ↦ shiftHom C (φ r x))
            (Fin.ext (by dsimp; rw [Nat.mod_add_mod]))
        rw [ih, hstep1, ← Function.iterate_succ_apply (shiftHom C) k]
    have hm_fix : ((shiftHom C)^[m]) (φ r ⟨0, hm⟩) = φ r ⟨0, hm⟩ := by
      have h := hstep m
      simpa [Nat.mod_self] using h.symm
    obtain ⟨c, hc⟩ := translationAut_nat_hasNoNewConstants hm hm_fix
    have hall_c : ∀ k : ℕ, φ r ⟨k % m, Nat.mod_lt _ hm⟩ = RatFunc.C c := by
      intro k
      have h1 : ((shiftHom C)^[k]) (φ r ⟨k % m, Nat.mod_lt _ hm⟩) =
          ((shiftHom C)^[k]) (RatFunc.C c) := by
        rw [← hstep k, ← hc]
        induction k with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply', ← ih, shiftHom_C]
      have hinj1 : Function.Injective (shiftHom C) := by
        rw [shiftHom_def]
        exact (shiftAut C).injective
      exact (Function.Injective.iterate hinj1 k) h1
    have hr_eq : r = algebraMap (RatFunc C) (cyclicPVRing C m) (RatFunc.C c) := by
      apply hφ_inj
      ext j
      rw [hφ_alg]
      have hj := hall_c j.val
      simpa [Nat.mod_eq_of_lt j.isLt] using hj
    refine ⟨RatFunc.C c, shiftHom_C C c, hr_eq.symm⟩
  refine ⟨RingHom.isDifferencePicardVessiotRingFor_iff.mpr
      ⟨hcomm, hsimple, hfund, hadjoin, hno⟩, ?_⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have : NeZero m := ⟨hm.ne'⟩
  ext M
  constructor
  · rintro ⟨τ, rfl⟩
    have ht_inv : σR (τ.toAlgEquiv t * (cyclicPVVarUnit hm)⁻¹.1) =
        τ.toAlgEquiv t * (cyclicPVVarUnit hm)⁻¹.1 := by
      have hτ_comm : σR (τ.toAlgEquiv t) = τ.toAlgEquiv (σR t) :=
        congrArg (fun f : R →+* R ↦ f t) τ.commutes'
      have hσ_inv : σR ((cyclicPVVarUnit hm)⁻¹.1) =
          algebraMap (RatFunc C) R (RatFunc.C ζ⁻¹) * (cyclicPVVarUnit hm)⁻¹.1 := by
        have h1 : σR t * σR ((cyclicPVVarUnit hm)⁻¹.1) = 1 := by
          rw [← map_mul]
          have hmul : t * (cyclicPVVarUnit hm)⁻¹.1 = 1 := (cyclicPVVarUnit hm).mul_inv
          rw [hmul, map_one]
        rw [show t = cyclicPVVar C m from rfl, cyclicPVAut_var] at h1
        have h2 : algebraMap (RatFunc C) R (RatFunc.C ζ) *
            algebraMap (RatFunc C) R (RatFunc.C ζ⁻¹) = 1 := by
          rw [← RatFunc.algebraMap_eq_C, ← map_mul, ← map_mul, mul_inv_cancel₀ hζ0,
            map_one, map_one]
        have h3 : (algebraMap (RatFunc C) R (RatFunc.C ζ⁻¹) * (cyclicPVVarUnit hm)⁻¹.1) *
            (algebraMap (RatFunc C) R (RatFunc.C ζ) * t) = 1 := by
          calc
            (algebraMap (RatFunc C) R (RatFunc.C ζ⁻¹) * (cyclicPVVarUnit hm)⁻¹.1) *
                (algebraMap (RatFunc C) R (RatFunc.C ζ) * t)
              = (algebraMap (RatFunc C) R (RatFunc.C ζ) *
                  algebraMap (RatFunc C) R (RatFunc.C ζ⁻¹)) *
                  ((cyclicPVVarUnit hm)⁻¹.1 * t) := by ring
            _ = 1 * 1 := by
                rw [h2, show (cyclicPVVarUnit hm)⁻¹.1 * t = 1 from (cyclicPVVarUnit hm).inv_mul]
            _ = 1 := one_mul 1
        calc
          σR ((cyclicPVVarUnit hm)⁻¹.1)
            = 1 * σR ((cyclicPVVarUnit hm)⁻¹.1) := (one_mul _).symm
          _ = ((algebraMap (RatFunc C) R (RatFunc.C ζ⁻¹) * (cyclicPVVarUnit hm)⁻¹.1) *
                (algebraMap (RatFunc C) R (RatFunc.C ζ) * t)) *
                σR ((cyclicPVVarUnit hm)⁻¹.1) := by rw [h3]
          _ = (algebraMap (RatFunc C) R (RatFunc.C ζ⁻¹) * (cyclicPVVarUnit hm)⁻¹.1) *
                (algebraMap (RatFunc C) R (RatFunc.C ζ) * t *
                  σR ((cyclicPVVarUnit hm)⁻¹.1)) := mul_assoc _ _ _
          _ = algebraMap (RatFunc C) R (RatFunc.C ζ⁻¹) * (cyclicPVVarUnit hm)⁻¹.1 := by
              rw [h1, mul_one]
      rw [map_mul, hτ_comm, show t = cyclicPVVar C m from rfl, cyclicPVAut_var, hσ_inv]
      have hτ_C : τ.toAlgEquiv (algebraMap (RatFunc C) R (RatFunc.C ζ)) =
          algebraMap (RatFunc C) R (RatFunc.C ζ) := τ.toAlgEquiv.commutes _
      rw [map_mul, hτ_C]
      calc
        algebraMap (RatFunc C) R (RatFunc.C ζ) * τ.toAlgEquiv t *
            (algebraMap (RatFunc C) R (RatFunc.C ζ⁻¹) * (cyclicPVVarUnit hm)⁻¹.1)
          = (algebraMap (RatFunc C) R (RatFunc.C ζ) *
              algebraMap (RatFunc C) R (RatFunc.C ζ⁻¹)) *
              (τ.toAlgEquiv t * (cyclicPVVarUnit hm)⁻¹.1) := by ring
        _ = τ.toAlgEquiv t * (cyclicPVVarUnit hm)⁻¹.1 := by
            rw [← RatFunc.algebraMap_eq_C, ← map_mul, ← map_mul, mul_inv_cancel₀ hζ0,
              map_one, map_one, one_mul]
    obtain ⟨f0, hf0_fix, hf0_eq⟩ := (RingHom.hasNoNewConstants_iff.mp hno) _ ht_inv
    obtain ⟨c, _, hc_eq⟩ := (RingHom.hasNoNewConstants_iff.mp
      (RingHom.hasNoNewConstants_ratFunc_translationAut_one C)) f0 (by
        rw [shiftHom_def, shiftAut_def] at hf0_fix
        exact hf0_fix)
    have hτt_eq : τ.toAlgEquiv t = algebraMap C R c * t := by
      have h1 := congrArg (fun x ↦ x * t) hf0_eq.symm
      rw [mul_assoc, show (cyclicPVVarUnit hm)⁻¹.1 * t = 1 from (cyclicPVVarUnit hm).inv_mul,
        mul_one] at h1
      dsimp only [R]
      rw [h1, ← hc_eq, IsScalarTower.algebraMap_apply C (RatFunc C) (cyclicPVRing C m)]
    have hc_pow : c ^ m = 1 := by
      have h1 : (τ.toAlgEquiv t) ^ m = 1 := by
        rw [← map_pow]
        change τ.toAlgEquiv (t ^ m) = 1
        rw [cyclicPVVar_pow_m, map_one]
      rw [hτt_eq, mul_pow, cyclicPVVar_pow_m, mul_one,
        IsScalarTower.algebraMap_apply C (RatFunc C) R, RatFunc.algebraMap_eq_C,
        ← RatFunc.algebraMap_eq_C, ← map_pow, ← map_pow] at h1
      have h2 := congrArg (fun x ↦ φ x ⟨0, hm⟩) h1
      change φ (algebraMap (RatFunc C) (cyclicPVRing C m) (RatFunc.C (c ^ m))) ⟨0, hm⟩ =
        φ 1 ⟨0, hm⟩ at h2
      rw [hφ_alg, map_one, Pi.one_apply] at h2
      exact RatFunc.C_injective (by simpa [RatFunc.algebraMap_eq_C] using h2)
    obtain ⟨j, hjlt, hj_eq⟩ := hζ.eq_pow_of_pow_eq_one hc_pow
    refine ⟨(j : ZMod m), ?_⟩
    dsimp only
    have hjval : ((j : ZMod m) : ZMod m).val = j := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjlt]
    rw [hjval]
    have hτZ : Matrix.GeneralLinearGroup.map (τ.toAlgEquiv : R →+* R) Z =
        Z * Matrix.GeneralLinearGroup.map (algebraMap C R) (h ^ j) := by
      have hZ_mat : (Z : Matrix (Fin n) (Fin n) R) =
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) *
            Matrix.diagonal (fun i ↦ t ^ e i) *
            (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
              Matrix (Fin n) (Fin n) R) := by
        dsimp only [Z, cyclicPVZ]
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, ← map_inv]
        have hv : ((cyclicPVVarUnit hm : (cyclicPVRing C m)ˣ) : cyclicPVRing C m) =
            cyclicPVVar C m := rfl
        simp only [glDiagonal_coe, Units.val_pow_eq_pow_val, hv]
        rfl
      have hP_inv_mat : ((Matrix.GeneralLinearGroup.map (algebraMap C R) P :
          Matrix (Fin n) (Fin n) R))⁻¹ =
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ : Matrix (Fin n) (Fin n) R) := by
        apply Matrix.inv_eq_right_inv
        rw [← Matrix.GeneralLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
          Matrix.GeneralLinearGroup.coe_one]
      have hpow_mat := gl_conj_diag_pow (algebraMap C R) P h
        (fun i ↦ Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) hdiag j
      rw [hP_inv_mat] at hpow_mat
      simp only [Units.val_mk0] at hpow_mat
      have hτP_mat : ((Matrix.GeneralLinearGroup.map (algebraMap C R) P :
          Matrix (Fin n) (Fin n) R)).map (τ.toAlgEquiv : R →+* R) =
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) := by
        ext r s
        simp only [Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe]
        rw [IsScalarTower.algebraMap_apply C (RatFunc C) R]
        exact τ.toAlgEquiv.commutes _
      have hτPinv_mat : (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
          Matrix (Fin n) (Fin n) R).map (τ.toAlgEquiv : R →+* R) =
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ : Matrix (Fin n) (Fin n) R) := by
        ext r s
        simp only [Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe]
        rw [IsScalarTower.algebraMap_apply C (RatFunc C) R]
        exact τ.toAlgEquiv.commutes _
      have hPPinv : (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
          Matrix (Fin n) (Fin n) R) *
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one,
          Matrix.GeneralLinearGroup.coe_one]
      apply Units.ext
      rw [Matrix.GeneralLinearGroup.coe_mul]
      have hLHS : (Matrix.GeneralLinearGroup.map (τ.toAlgEquiv : R →+* R) Z :
          Matrix (Fin n) (Fin n) R) =
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) *
            (Matrix.diagonal (fun i ↦ t ^ e i) *
              Matrix.diagonal (fun i ↦ algebraMap C R ((ζ ^ e i : C) ^ j))) *
            (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
              Matrix (Fin n) (Fin n) R) := by
        change (Z : Matrix (Fin n) (Fin n) R).map (τ.toAlgEquiv : R →+* R) = _
        rw [hZ_mat, Matrix.map_mul, Matrix.map_mul, hτP_mat, hτPinv_mat,
          Matrix.diagonal_mul_diagonal]
        congr 1
        congr 1
        ext r s
        by_cases hrs : r = s
        · subst hrs
          rw [Matrix.map_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
            RingHom.coe_coe, map_pow, hτt_eq, mul_pow, ← map_pow, mul_comm (t ^ e r) _,
            ← hj_eq, ← pow_mul, ← pow_mul, mul_comm (e r) j, map_pow]
        · simp [hrs]
      rw [hLHS, hZ_mat, hpow_mat]
      exact mat_conj_mul
        (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R)
        (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ : Matrix (Fin n) (Fin n) R)
        (Matrix.diagonal fun i ↦ t ^ e i)
        (Matrix.diagonal fun i ↦ algebraMap C R ((ζ ^ e i : C) ^ j)) hPPinv
    rw [RingHom.differenceGalMatrix_def, hτZ, inv_mul_cancel_left]
  · rintro ⟨j, rfl⟩
    let c : C := ζ ^ j.val
    have hc_pow : c ^ m = 1 := by
      dsimp [c]; rw [← pow_mul, mul_comm j.val m, pow_mul, hζ.pow_eq_one, one_pow]
    let τ := cyclicPVDiffGalOfRoot hζ.pow_eq_one hc_pow (pow_ne_zero _ hζ0)
    refine ⟨τ, ?_⟩
    have hτZ : Matrix.GeneralLinearGroup.map (τ.toAlgEquiv : R →+* R) Z =
        Z * Matrix.GeneralLinearGroup.map (algebraMap C R) (h ^ j.val) := by
      have he_t : τ.toAlgEquiv t = algebraMap C R c * t :=
        cyclicPVDiffGalOfRoot_var hζ.pow_eq_one hc_pow (pow_ne_zero _ hζ0)
      have hτP_mat : ((Matrix.GeneralLinearGroup.map (algebraMap C R) P :
          Matrix (Fin n) (Fin n) R)).map (τ.toAlgEquiv : R →+* R) =
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) := by
        ext r s
        simp only [Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe]
        rw [IsScalarTower.algebraMap_apply C (RatFunc C) R]
        exact τ.toAlgEquiv.commutes _
      have hτPinv_mat : (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
          Matrix (Fin n) (Fin n) R).map (τ.toAlgEquiv : R →+* R) =
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ : Matrix (Fin n) (Fin n) R) := by
        ext r s
        simp only [Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe]
        rw [IsScalarTower.algebraMap_apply C (RatFunc C) R]
        exact τ.toAlgEquiv.commutes _
      have hZ_mat : (Z : Matrix (Fin n) (Fin n) R) =
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) *
            Matrix.diagonal (fun i ↦ t ^ e i) *
            (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
              Matrix (Fin n) (Fin n) R) := by
        dsimp only [Z, cyclicPVZ]
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, ← map_inv]
        have hv : ((cyclicPVVarUnit hm : (cyclicPVRing C m)ˣ) : cyclicPVRing C m) =
            cyclicPVVar C m := rfl
        simp only [glDiagonal_coe, Units.val_pow_eq_pow_val, hv]
        rfl
      have hP_inv_mat : ((Matrix.GeneralLinearGroup.map (algebraMap C R) P :
          Matrix (Fin n) (Fin n) R))⁻¹ =
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ : Matrix (Fin n) (Fin n) R) := by
        apply Matrix.inv_eq_right_inv
        rw [← Matrix.GeneralLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
          Matrix.GeneralLinearGroup.coe_one]
      have hpow_mat := gl_conj_diag_pow (algebraMap C R) P h
        (fun i ↦ Units.mk0 (ζ ^ e i) (pow_ne_zero _ hζ0)) hdiag j.val
      rw [hP_inv_mat] at hpow_mat
      simp only [Units.val_mk0] at hpow_mat
      have hPPinv : (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
          Matrix (Fin n) (Fin n) R) *
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one,
          Matrix.GeneralLinearGroup.coe_one]
      apply Units.ext
      rw [Matrix.GeneralLinearGroup.coe_mul]
      have hLHS : (Matrix.GeneralLinearGroup.map (τ.toAlgEquiv : R →+* R) Z :
          Matrix (Fin n) (Fin n) R) =
          (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R) *
            (Matrix.diagonal (fun i ↦ t ^ e i) *
              Matrix.diagonal (fun i ↦ algebraMap C R ((ζ ^ e i : C) ^ j.val))) *
            (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ :
              Matrix (Fin n) (Fin n) R) := by
        change (Z : Matrix (Fin n) (Fin n) R).map (τ.toAlgEquiv : R →+* R) = _
        rw [hZ_mat, Matrix.map_mul, Matrix.map_mul, hτP_mat, hτPinv_mat,
          Matrix.diagonal_mul_diagonal]
        congr 1
        congr 1
        ext r s
        by_cases hrs : r = s
        · subst hrs
          rw [Matrix.map_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
            RingHom.coe_coe, map_pow, he_t, mul_pow, ← map_pow, mul_comm (t ^ e r) _]
          dsimp [c]
          rw [← pow_mul, ← pow_mul, mul_comm (e r) j.val, map_pow]
        · simp [hrs]
      rw [hLHS, hZ_mat, hpow_mat]
      exact mat_conj_mul
        (Matrix.GeneralLinearGroup.map (algebraMap C R) P : Matrix (Fin n) (Fin n) R)
        (Matrix.GeneralLinearGroup.map (algebraMap C R) P⁻¹ : Matrix (Fin n) (Fin n) R)
        (Matrix.diagonal fun i ↦ t ^ e i)
        (Matrix.diagonal fun i ↦ algebraMap C R ((ζ ^ e i : C) ^ j.val)) hPPinv
    dsimp only
    rw [RingHom.differenceGalMatrix_def, hτZ]
    exact inv_mul_cancel_left Z _

end CyclicPV

end

end Papers.arxiv_2611_11397
