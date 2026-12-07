module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Multivariate
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Symbolic Multivariate Polynomial Infrastructure

Reusable effective and analytic lemmas for `MvPolynomial (Fin m) ℚ` needed in Section 5
(`\label{sec:roots}`) of Milan Korda, *"Lyapunov stability of polynomial vector fields is
undecidable"* (`arXiv:2609.22058v2`), under standard Lean axioms.

## Main declarations

* **Effective partial derivative**: `computable_pderiv`.
* **Coefficientwise absolute value**: `absCoeffs`, `computable_absCoeffs`,
  `abs_aeval_le_aeval_absCoeffs`, `nonneg_aeval_of_nonneg_coeff`, `totalDegree_absCoeffs_le`,
  `vars_absCoeffs_subset`.
* **Analytic evaluation & degree/variable bounds**: `hasDerivWithinAt_aeval`,
  `contDiff_aeval_piLp`, `vars_aeval_subset`, `totalDegree_aeval_le`.
* **Finite sum/product computability & uniform degree combinators**:
  `computable_degree_fin_sum`, `computable_degree_fin_prod`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`), Section 5
  (Tools 1–2 in `\label{lem:defects}`, chain rule in `\label{lem:integrals}`, and effective
  rational extraction in Section 6).
-/

@[expose] public section

open Filter Function Real Set Topology
open scoped BigOperators

namespace Papers.arxiv_2609_22058

section SymbolicPoly

private lemma finSuccEquiv_symm_derivative {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) R) :
    (MvPolynomial.finSuccEquiv R n).symm
        (Polynomial.derivative (MvPolynomial.finSuccEquiv R n p)) =
      MvPolynomial.pderiv 0 p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : MvPolynomial.finSuccEquiv R n (MvPolynomial.C a) =
        Polynomial.C (MvPolynomial.C a) := by
      simp [MvPolynomial.finSuccEquiv_apply]
    rw [hC, Polynomial.derivative_C, map_zero, MvPolynomial.pderiv_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [map_mul, MvPolynomial.finSuccEquiv_X_zero, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one, map_add, map_mul, hp,
        ← MvPolynomial.finSuccEquiv_X_zero (R := R) (n := n), AlgEquiv.symm_apply_apply,
        AlgEquiv.symm_apply_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one]
    · rw [map_mul, MvPolynomial.finSuccEquiv_X_succ, Polynomial.derivative_mul,
        Polynomial.derivative_C, mul_zero, add_zero, map_mul, hp,
        ← MvPolynomial.finSuccEquiv_X_succ (R := R) (n := n), AlgEquiv.symm_apply_apply,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j),
        mul_zero, add_zero]

private lemma computable_pderiv_zero {R : Type*} [CommRing R] [Primcodable R]
    [IsComputableRing R] (n : ℕ) :
    Computable (MvPolynomial.pderiv 0 :
      MvPolynomial (Fin (n + 1)) R → MvPolynomial (Fin (n + 1)) R) :=
  ((MvPolynomial.computable_finSuccEquiv_symm n).comp
    ((Polynomial.computable_derivative (R := MvPolynomial (Fin n) R)).comp
      (MvPolynomial.computable_finSuccEquiv n))).of_eq finSuccEquiv_symm_derivative

/-- Partial differentiation `MvPolynomial.pderiv i` is computable over any computable
commutative ring. -/
theorem computable_pderiv {R : Type*} [CommRing R] [Primcodable R] [IsComputableRing R] :
    {n : ℕ} → (i : Fin n) →
      Computable (MvPolynomial.pderiv i : MvPolynomial (Fin n) R → MvPolynomial (Fin n) R)
  | 0, i => Fin.elim0 i
  | m + 1, i => by
    let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i
    have heq : (MvPolynomial.pderiv i :
        MvPolynomial (Fin (m + 1)) R → MvPolynomial (Fin (m + 1)) R) =
        fun p ↦ MvPolynomial.rename e (MvPolynomial.pderiv 0 (MvPolynomial.rename e p)) := by
      ext1 p
      rw [← MvPolynomial.pderiv_rename e.injective 0 (MvPolynomial.rename e p),
        MvPolynomial.rename_rename]
      have hcomp : (e : Fin (m + 1) → Fin (m + 1)) ∘ e = id := by
        ext1 j; exact Equiv.swap_apply_self 0 i j
      rw [hcomp, MvPolynomial.rename_id, AlgHom.id_apply,
        show e 0 = i from Equiv.swap_apply_left 0 i]
    rw [heq]
    exact (MvPolynomial.computable_rename_fin e).comp
      ((computable_pderiv_zero m).comp (MvPolynomial.computable_rename_fin e))

/-- Replace every coefficient `c` of a rational multivariate polynomial by `|c|`. -/
noncomputable def absCoeffs {σ : Type*} (p : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  ∑ μ ∈ p.support, MvPolynomial.monomial μ |p.coeff μ|

lemma absCoeffs_def {σ : Type*} (p : MvPolynomial σ ℚ) :
    absCoeffs p = ∑ μ ∈ p.support, MvPolynomial.monomial μ |p.coeff μ| := rfl

@[simp] lemma absCoeffs_zero {σ : Type*} : absCoeffs (0 : MvPolynomial σ ℚ) = 0 := by
  simp [absCoeffs_def]

lemma coeff_absCoeffs {σ : Type*} (p : MvPolynomial σ ℚ) (μ : σ →₀ ℕ) :
    (absCoeffs p).coeff μ = |p.coeff μ| := by
  classical
  rw [absCoeffs_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hμ : μ ∈ p.support
  · simp [hμ]
  · simp [hμ, MvPolynomial.notMem_support_iff.mp hμ]

lemma absCoeffs_nonneg_coeff {σ : Type*} (p : MvPolynomial σ ℚ) (μ : σ →₀ ℕ) :
    0 ≤ (absCoeffs p).coeff μ := by
  rw [coeff_absCoeffs]; exact abs_nonneg _

lemma totalDegree_absCoeffs_le {σ : Type*} (p : MvPolynomial σ ℚ) :
    (absCoeffs p).totalDegree ≤ p.totalDegree := by
  classical
  rw [absCoeffs_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun μ hμ ↦ ?_
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hμ)

lemma vars_absCoeffs_subset {σ : Type*} (p : MvPolynomial σ ℚ) :
    (absCoeffs p).vars ⊆ p.vars := by
  classical
  intro v hv
  rw [MvPolynomial.mem_vars_iff_mem_support] at hv ⊢
  obtain ⟨μ, hμ, hvμ⟩ := hv
  refine ⟨μ, ?_, hvμ⟩
  rw [MvPolynomial.mem_support_iff, coeff_absCoeffs, abs_ne_zero] at hμ
  exact MvPolynomial.mem_support_iff.mpr hμ

lemma abs_aeval_le_aeval_absCoeffs {σ : Type*} (p : MvPolynomial σ ℚ) {z w : σ → ℝ}
    (hzw : ∀ i, |z i| ≤ w i) :
    |MvPolynomial.aeval z p| ≤ MvPolynomial.aeval w (absCoeffs p) := by
  nth_rw 1 [MvPolynomial.as_sum p]
  rw [map_sum, absCoeffs_def, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  simp only [MvPolynomial.aeval_monomial, eq_ratCast, abs_mul, ← Rat.cast_abs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finsupp.prod, Finsupp.prod, Finset.abs_prod]
  gcongr with i _
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hzw i) _

lemma nonneg_aeval_of_nonneg_coeff {σ : Type*} (p : MvPolynomial σ ℚ)
    (hp : ∀ μ, 0 ≤ p.coeff μ) {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ MvPolynomial.aeval w p := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine Finset.sum_nonneg fun μ _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, eq_ratCast]
  refine mul_nonneg (Rat.cast_nonneg.mpr (hp μ)) ?_
  rw [Finsupp.prod]
  exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw i) _

private lemma absCoeffs_fin_zero (p : MvPolynomial (Fin 0) ℚ) :
    (MvPolynomial.isEmptyRingEquiv ℚ (Fin 0)).symm
        |MvPolynomial.isEmptyRingEquiv ℚ (Fin 0) p| = absCoeffs p := by
  ext μ
  obtain rfl : μ = 0 := Subsingleton.elim μ 0
  simp [coeff_absCoeffs, MvPolynomial.isEmptyRingEquiv_symm_apply, MvPolynomial.coeff_C,
    MvPolynomial.isEmptyRingEquiv_apply]

private lemma absCoeffs_fin_succ {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℚ) :
    (MvPolynomial.finSuccEquiv ℚ n).symm
        (Polynomial.ofList
          ((Polynomial.toNormalizedList (MvPolynomial.finSuccEquiv ℚ n p)).map absCoeffs)) =
      absCoeffs p := by
  have hP : Polynomial.ofList
      ((Polynomial.toNormalizedList (MvPolynomial.finSuccEquiv ℚ n p)).map absCoeffs) =
      MvPolynomial.finSuccEquiv ℚ n (absCoeffs p) := by
    ext i m
    rw [Polynomial.coeff_ofList, List.getD_eq_getElem?_getD]
    have hcoeff : ((Polynomial.toNormalizedList (MvPolynomial.finSuccEquiv ℚ n p)).map
        absCoeffs)[i]?.getD 0 =
        absCoeffs ((MvPolynomial.finSuccEquiv ℚ n p).coeff i) := by
      rw [List.getElem?_map, ← Polynomial.getD_getElem?_toNormalizedList
        (MvPolynomial.finSuccEquiv ℚ n p) i]
      cases hopt : (Polynomial.toNormalizedList (MvPolynomial.finSuccEquiv ℚ n p))[i]? <;>
        simp [absCoeffs_zero]
    rw [hcoeff, coeff_absCoeffs, MvPolynomial.finSuccEquiv_coeff_coeff,
      MvPolynomial.finSuccEquiv_coeff_coeff, coeff_absCoeffs]
  rw [hP, AlgEquiv.symm_apply_apply]

/-- Coefficient-wise absolute value `absCoeffs` is computable on `MvPolynomial (Fin n) ℚ`. -/
theorem computable_absCoeffs : {n : ℕ} → Computable (absCoeffs (σ := Fin n))
  | 0 =>
    ((MvPolynomial.computable_isEmptyRingEquiv_symm).comp
      (Computability.computable_rat_abs.comp
        MvPolynomial.computable_isEmptyRingEquiv)).of_eq absCoeffs_fin_zero
  | m + 1 =>
    ((MvPolynomial.computable_finSuccEquiv_symm m).comp
      ((Polynomial.computable_ofList).comp
        (((Polynomial.computable_toNormalizedList).comp
          (MvPolynomial.computable_finSuccEquiv m)).list_map
          ((computable_absCoeffs (n := m)).comp Computable.snd).to₂))).of_eq
      absCoeffs_fin_succ

/-- Chain rule for differentiating `t ↦ MvPolynomial.aeval (Y t) p` along a curve `Y`. -/
theorem hasDerivWithinAt_aeval {m : ℕ} (p : MvPolynomial (Fin m) ℚ)
    {Y : ℝ → Fin m → ℝ} {Y' : Fin m → ℝ} {s : Set ℝ} {t : ℝ}
    (hY : ∀ v : Fin m, HasDerivWithinAt (fun u ↦ Y u v) (Y' v) s t) :
    HasDerivWithinAt (fun u ↦ MvPolynomial.aeval (Y u) p)
      (∑ v : Fin m, MvPolynomial.aeval (Y t) (MvPolynomial.pderiv v p) * Y' v) s t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, eq_ratCast]
    have hz : ∑ v : Fin m,
        MvPolynomial.aeval (Y t) (MvPolynomial.pderiv v (MvPolynomial.C a)) * Y' v = 0 := by
      simp
    rw [hz]
    exact (hasDerivAt_const t (a : ℝ)).hasDerivWithinAt
  | add p q hp hq =>
    simp only [map_add]
    have hsum : ∑ v : Fin m,
        (MvPolynomial.aeval (Y t) (MvPolynomial.pderiv v p) +
          MvPolynomial.aeval (Y t) (MvPolynomial.pderiv v q)) * Y' v =
        (∑ v : Fin m, MvPolynomial.aeval (Y t) (MvPolynomial.pderiv v p) * Y' v) +
        (∑ v : Fin m, MvPolynomial.aeval (Y t) (MvPolynomial.pderiv v q) * Y' v) := by
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hsum]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine (hp.mul (hY i)).congr_deriv ?_
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add,
      map_mul, MvPolynomial.aeval_X, add_mul, Finset.sum_add_distrib]
    have hδ : ∑ v : Fin m,
        MvPolynomial.aeval (Y t) p * (if i = v then (1 : ℝ) else 0) * Y' v =
        MvPolynomial.aeval (Y t) p * Y' i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro v _ hne; simp [hne.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hrest : ∑ v : Fin m,
        MvPolynomial.aeval (Y t) (MvPolynomial.pderiv v p) * Y t i * Y' v =
        (∑ v : Fin m, MvPolynomial.aeval (Y t) (MvPolynomial.pderiv v p) * Y' v) * Y t i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hrest]
    have hδ' : ∑ v : Fin m, MvPolynomial.aeval (Y t) p *
        MvPolynomial.aeval (Y t) (if i = v then (1 : MvPolynomial (Fin m) ℚ) else 0) *
        Y' v = MvPolynomial.aeval (Y t) p * Y' i := by
      refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hδ
      split_ifs <;> simp
    rw [hδ']

/-- Every `MvPolynomial (Fin m) ℚ` defines a `C^∞` function on `EuclideanSpace ℝ (Fin m)`. -/
theorem contDiff_aeval_piLp {m : ℕ} (p : MvPolynomial (Fin m) ℚ) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.aeval (WithLp.ofLp z) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i).contDiff
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul hi

lemma vars_aeval_subset {σ τ : Type*} {R : Type*} [CommRing R]
    (g : σ → MvPolynomial τ R) (p : MvPolynomial σ R) (s : Finset τ)
    (hs : ∀ v ∈ p.vars, (g v).vars ⊆ s) : (MvPolynomial.aeval g p).vars ⊆ s := by
  classical
  rw [MvPolynomial.as_sum p, map_sum]
  refine (MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun μ hμ ↦ ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) ?_)
  refine (MvPolynomial.vars_prod _).trans (Finset.biUnion_subset.mpr fun i hi ↦ ?_)
  refine (MvPolynomial.vars_pow _ _).trans (hs i ?_)
  exact (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨μ, hμ, hi⟩

lemma totalDegree_aeval_le {σ τ : Type*} {R : Type*} [CommRing R]
    (g : σ → MvPolynomial τ R) (p : MvPolynomial σ R) (B : ℕ)
    (hB : ∀ v : σ, (g v).totalDegree ≤ B) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree * B := by
  classical
  nth_rw 1 [MvPolynomial.as_sum p]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun μ hμ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ μ.support, (g i ^ μ i).totalDegree
      ≤ ∑ i ∈ μ.support, μ i * B := Finset.sum_le_sum fun i _ ↦
          (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hB i))
    _ = (∑ i ∈ μ.support, μ i) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ p.totalDegree * B := Nat.mul_le_mul_right B (MvPolynomial.le_totalDegree hμ)

/-- Finite-indexed sum of computable uniformly degree-bounded polynomials is computable with
uniformly bounded degree. -/
lemma computable_degree_fin_sum {d : ℕ} : {m : ℕ} → {g : Fin m → ℕ → MvPolynomial (Fin d) ℚ} →
    (∀ i, Computable (g i)) → (∀ i, ∃ B : ℕ, ∀ n, (g i n).totalDegree ≤ B) →
    Computable (fun n ↦ ∑ i : Fin m, g i n) ∧
      ∃ B : ℕ, ∀ n, (∑ i : Fin m, g i n).totalDegree ≤ B
  | 0, _, _, _ => ⟨(Computable.const 0).of_eq fun _ ↦ by simp, 0, fun _ ↦ by simp⟩
  | _ + 1, g, hgc, hgB => by
    obtain ⟨hcs, Bs, hBs⟩ :=
      computable_degree_fin_sum (fun i ↦ hgc i.succ) (fun i ↦ hgB i.succ)
    obtain ⟨B0, hB0⟩ := hgB 0
    refine ⟨((hgc 0).add hcs).of_eq fun n ↦ (Fin.sum_univ_succ (fun i ↦ g i n)).symm,
      ⟨max B0 Bs, fun n ↦ ?_⟩⟩
    rw [Fin.sum_univ_succ]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hB0 n) (hBs n))

/-- Finite-indexed product of computable uniformly degree-bounded polynomials is computable with
uniformly bounded degree. -/
lemma computable_degree_fin_prod {d : ℕ} : {m : ℕ} → {g : Fin m → ℕ → MvPolynomial (Fin d) ℚ} →
    (∀ i, Computable (g i)) → (∀ i, ∃ B : ℕ, ∀ n, (g i n).totalDegree ≤ B) →
    Computable (fun n ↦ ∏ i : Fin m, g i n) ∧
      ∃ B : ℕ, ∀ n, (∏ i : Fin m, g i n).totalDegree ≤ B
  | 0, _, _, _ => ⟨(Computable.const 1).of_eq fun _ ↦ by simp, 0, fun _ ↦ by simp⟩
  | _ + 1, g, hgc, hgB => by
    obtain ⟨hcs, Bs, hBs⟩ :=
      computable_degree_fin_prod (fun i ↦ hgc i.succ) (fun i ↦ hgB i.succ)
    obtain ⟨B0, hB0⟩ := hgB 0
    refine ⟨((hgc 0).mul hcs).of_eq fun n ↦ (Fin.prod_univ_succ (fun i ↦ g i n)).symm,
      ⟨B0 + Bs, fun n ↦ ?_⟩⟩
    rw [Fin.prod_univ_succ]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hB0 n) (hBs n))

end SymbolicPoly

end Papers.arxiv_2609_22058
