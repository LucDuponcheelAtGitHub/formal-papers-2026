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

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Multivariate
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Computability.RE
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2609_22058.LyapunovLift
public import Papers.arxiv_2609_22058.PenaltyAndClear
public import Papers.arxiv_2609_22058.RegisterMachine
public import Papers.arxiv_2609_22058.UniqueEquilibrium

import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.Computability.EffectiveAlgebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Computability.Reduce

/-!
# Proof of the Main Theorem and Unique-Equilibrium Undecidability

Formalization of Section 6 (`\label{sec:proof}`, `\eqref{eq:reduction}`, `\begin{mainthm}`) and
the unique-equilibrium Main Theorem corollary of Section 7 (`\label{lem:unique}`) of Milan Korda,
*"Lyapunov stability of polynomial vector fields is undecidable"* (`arXiv:2609.22058v2`), under
standard Lean axioms.

## Main declarations

* **Effective homogenization and projective lift**: `computable₂_homogMvPoly`,
  `computable_homogMvPoly`, `computable_liftPoly`.
* **Uniform reduction `n ↦ F_n`**: `reductionFieldDim`, `liftOddExponent`, `reducedFieldPoly`,
  `odd_liftOddExponent`, `isHomogeneous_reducedFieldPoly`, `computable_reducedFieldPoly`,
  `haltsOn_iff_isLyapunovStable_reducedFieldPoly`.
* **Main Theorem (undecidability of Lyapunov stability)**:
  `exists_undecidable_homogeneous_lyapunovStability`,
  `not_computablePred_homogeneous_lyapunovStability`.
* **Section 7 corollary (unique equilibrium)**:
  `exists_undecidable_uniqueEq_lyapunovStability`,
  `not_computablePred_uniqueEq_lyapunovStability`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`):
  - Section 6 (`\label{sec:proof}`): `liftOddExponent`, `reducedFieldPoly`,
    `haltsOn_iff_isLyapunovStable_reducedFieldPoly` (`\eqref{eq:reduction}`),
    `exists_undecidable_homogeneous_lyapunovStability` (`\begin{mainthm}`).
  - Section 7 (`\label{lem:unique}` + Main Theorem):
    `exists_undecidable_uniqueEq_lyapunovStability`.

-/

@[expose] public section

open Encodable Function
open scoped BigOperators

namespace Papers.arxiv_2609_22058

/-! ### 1. Computability of Homogenization `homogMvPoly` and Lift `liftPoly` -/

section ComputableLift

private lemma fin_succ_castSucc {d : ℕ} (j : Fin d) :
    (j.castSucc : Fin (d + 1)).succ = j.succ.castSucc := rfl

private lemma fin_succ_last {d : ℕ} : (Fin.last d).succ = Fin.last (d + 1) := rfl

private noncomputable def homogRec {R : Type*} [CommSemiring R] [Primcodable R] :
    (d : ℕ) → ℕ → MvPolynomial (Fin d) R → MvPolynomial (Fin (d + 1)) R
  | 0, k, p => MvPolynomial.C (MvPolynomial.isEmptyRingEquiv R (Fin 0) p) *
      MvPolynomial.X (Fin.last 0) ^ k
  | d + 1, k, p =>
    let q := MvPolynomial.finSuccEquiv R d p
    let L := Polynomial.toNormalizedList q
    ((List.range L.length).map fun i ↦
      MvPolynomial.X (0 : Fin (d + 2)) ^ i *
        MvPolynomial.rename Fin.succ (homogRec d (k - i) (L.getD i 0))).sum

private lemma homogRec_eq_homogMvPoly {R : Type*} [CommSemiring R] [Primcodable R] :
    ∀ (d k : ℕ) (p : MvPolynomial (Fin d) R), homogRec d k p = homogMvPoly k p
  | 0, k, p => by
    have hp : p = MvPolynomial.C (MvPolynomial.isEmptyRingEquiv R (Fin 0) p) := by
      have := MvPolynomial.eq_C_of_isEmpty p
      rwa [MvPolynomial.isEmptyRingEquiv_apply]
    by_cases hc : MvPolynomial.isEmptyRingEquiv R (Fin 0) p = 0
    · have hp0 : p = 0 := by rw [hp, hc, map_zero]
      simp [homogRec, hp0, homogMvPoly_def]
    · rw [homogRec, homogMvPoly_def]
      have hsupp : p.support = {0} := by
        ext μ
        obtain rfl : μ = 0 := Subsingleton.elim μ 0
        rw [Finset.mem_singleton, MvPolynomial.mem_support_iff, eq_self, iff_true]
        nth_rw 1 [hp]; rw [MvPolynomial.coeff_C, ite_eq_left rfl]; exact hc
      rw [hsupp, Finset.sum_singleton]
      have hcoeff0 : p.coeff (0 : Fin 0 →₀ ℕ) = MvPolynomial.isEmptyRingEquiv R (Fin 0) p := by
        nth_rw 1 [hp]; exact MvPolynomial.coeff_C _ _
      have hdeg0 : (0 : Fin 0 →₀ ℕ).degree = 0 := by simp [Finsupp.degree_eq_sum]
      simp only [hcoeff0, Finset.univ_eq_empty, Finset.prod_empty, mul_one, hdeg0, Nat.sub_zero]
  | d + 1, k, p => by
    classical
    rw [homogRec]
    set q := MvPolynomial.finSuccEquiv R d p
    set L := Polynomial.toNormalizedList q
    have hsum_range : ∀ (n : ℕ) (f : ℕ → MvPolynomial (Fin (d + 2)) R),
        ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
    have hL_sum :
        ((List.range L.length).map fun i ↦
          MvPolynomial.X (0 : Fin (d + 2)) ^ i *
            MvPolynomial.rename Fin.succ (homogRec d (k - i) (L.getD i 0))).sum =
          ∑ i ∈ Finset.range L.length,
            MvPolynomial.X (0 : Fin (d + 2)) ^ i *
              MvPolynomial.rename Fin.succ (homogMvPoly (k - i) (q.coeff i)) := by
      rw [hsum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [homogRec_eq_homogMvPoly d (k - i) (L.getD i 0), Polynomial.getD_toNormalizedList]
    rw [hL_sum]
    have hcoeff_zero : ∀ i ∉ Finset.range L.length, q.coeff i = 0 := fun i hi ↦ by
      rw [Finset.mem_range, not_lt] at hi
      rw [← Polynomial.getD_toNormalizedList q i, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hi, Option.getD_none]
    have hterm : ∀ i : ℕ,
        MvPolynomial.X (0 : Fin (d + 2)) ^ i *
            MvPolynomial.rename Fin.succ (homogMvPoly (k - i) (q.coeff i)) =
          ∑ m ∈ (q.coeff i).support, MvPolynomial.C ((q.coeff i).coeff m) *
            MvPolynomial.X (0 : Fin (d + 2)) ^ i *
            (∏ j : Fin d, MvPolynomial.X j.succ.castSucc ^ m j) *
            MvPolynomial.X (Fin.last (d + 1)) ^ (k - i - m.degree) := by
      intro i
      simp only [homogMvPoly_def, map_sum, map_mul, map_prod, map_pow, MvPolynomial.rename_C,
        MvPolynomial.rename_X, Finset.mul_sum, fin_succ_castSucc, fin_succ_last]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hterm]
    have hsplit_mon : ∀ (m : Fin d →₀ ℕ) (i : ℕ),
        (∏ j : Fin (d + 1), MvPolynomial.X (R := R) (j.castSucc : Fin (d + 2)) ^ (m.cons i) j) =
          MvPolynomial.X (R := R) (0 : Fin (d + 2)) ^ i *
            (∏ j : Fin d, MvPolynomial.X (R := R) j.succ.castSucc ^ m j) := fun m i ↦ by
      rw [Fin.prod_univ_succ, Finsupp.cons_zero]
      exact congrArg (MvPolynomial.X (R := R) (0 : Fin (d + 2)) ^ i * ·)
        (Finset.prod_congr rfl fun j _ ↦ by rw [Finsupp.cons_succ])
    have hdeg_cons : ∀ (m : Fin d →₀ ℕ) (i : ℕ),
        k - i - m.degree = k - (m.cons i).degree := fun m i ↦ by
      have hdeg : (m.cons i).degree = i + m.degree := by
        simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero]
        refine congrArg (i + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [Finsupp.cons_succ]
      rw [hdeg, Nat.sub_sub]
    have hRHS_pair :
        ∑ i ∈ Finset.range L.length, ∑ m ∈ (q.coeff i).support,
            MvPolynomial.C ((q.coeff i).coeff m) * MvPolynomial.X (0 : Fin (d + 2)) ^ i *
              (∏ j : Fin d, MvPolynomial.X j.succ.castSucc ^ m j) *
              MvPolynomial.X (Fin.last (d + 1)) ^ (k - i - m.degree) =
          ∑ μ ∈ p.support, MvPolynomial.C (p.coeff μ) *
            (∏ j : Fin (d + 1), MvPolynomial.X (j.castSucc : Fin (d + 2)) ^ μ j) *
            MvPolynomial.X (Fin.last (d + 1)) ^ (k - μ.degree) := by
      let fSig : (Σ _i : ℕ, Fin d →₀ ℕ) → MvPolynomial (Fin (d + 2)) R := fun x ↦
        MvPolynomial.C ((q.coeff x.1).coeff x.2) * MvPolynomial.X (0 : Fin (d + 2)) ^ x.1 *
          (∏ j : Fin d, MvPolynomial.X j.succ.castSucc ^ x.2 j) *
          MvPolynomial.X (Fin.last (d + 1)) ^ (k - x.1 - x.2.degree)
      let S := (Finset.range L.length).sigma fun i ↦ (q.coeff i).support
      have hS_eq : ∑ i ∈ Finset.range L.length, ∑ m ∈ (q.coeff i).support, fSig ⟨i, m⟩ =
          ∑ x ∈ S, fSig x :=
        Finset.sum_sigma' (Finset.range L.length)
          (fun i ↦ (q.coeff i).support) fun i m ↦ fSig ⟨i, m⟩
      change ∑ i ∈ Finset.range L.length, ∑ m ∈ (q.coeff i).support, fSig ⟨i, m⟩ = _
      rw [hS_eq]
      refine Finset.sum_nbij'
        (fun x ↦ x.2.cons x.1)
        (fun μ ↦ ⟨μ 0, μ.tail⟩)
        (fun x hx ↦ ?_)
        (fun μ hμ ↦ ?_)
        (fun x _ ↦ ?_)
        (fun μ _ ↦ Finsupp.cons_tail μ)
        (fun x _ ↦ ?_)
      · rcases Finset.mem_sigma.mp hx with ⟨_, hm⟩
        rw [MvPolynomial.mem_support_iff, MvPolynomial.finSuccEquiv_coeff_coeff] at hm
        exact MvPolynomial.mem_support_iff.mpr hm
      · rw [Finset.mem_sigma]
        have hnz : (q.coeff (μ 0)).coeff μ.tail ≠ 0 := by
          rw [MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
          exact MvPolynomial.mem_support_iff.mp hμ
        have hqnz : q.coeff (μ 0) ≠ 0 := fun h0 ↦ hnz (by simp [h0])
        refine ⟨?_, MvPolynomial.mem_support_iff.mpr hnz⟩
        by_contra hnot
        exact hqnz (hcoeff_zero (μ 0) hnot)
      · ext
        · exact Finsupp.cons_zero _ _
        · simp [Finsupp.tail_cons]
      · dsimp only [fSig]
        rw [MvPolynomial.finSuccEquiv_coeff_coeff, hsplit_mon x.2 x.1, ← hdeg_cons x.2 x.1,
          mul_assoc (MvPolynomial.C (p.coeff (x.2.cons x.1)))]
    rw [hRHS_pair, homogMvPoly_def]

private lemma computable₂_homogRec :
    (d : ℕ) → Computable₂ (homogRec (R := ℚ) d)
  | 0 => Computable₂.mk <|
      ((MvPolynomial.computable_C_fin 1).comp
        (MvPolynomial.computable_isEmptyRingEquiv.comp Computable.snd)).mul
        ((Computable.const (MvPolynomial.X (R := ℚ) (Fin.last 0))).pow Computable.fst)
  | d + 1 => by
    have ih : Computable₂ (homogRec (R := ℚ) d) := computable₂_homogRec d
    let evalTerm :
        ((ℕ × MvPolynomial (Fin (d + 1)) ℚ) × ℕ) → MvPolynomial (Fin (d + 2)) ℚ :=
      fun ⟨⟨k, p⟩, i⟩ ↦
        let L := Polynomial.toNormalizedList (MvPolynomial.finSuccEquiv ℚ d p)
        MvPolynomial.X (0 : Fin (d + 2)) ^ i *
          MvPolynomial.rename Fin.succ (homogRec d (k - i) (L.getD i 0))
    have hL : Computable fun kp : ℕ × MvPolynomial (Fin (d + 1)) ℚ ↦
        Polynomial.toNormalizedList (MvPolynomial.finSuccEquiv ℚ d kp.2) :=
      Polynomial.computable_toNormalizedList.comp
        ((MvPolynomial.computable_finSuccEquiv d).comp Computable.snd)
    have hLlen : Computable fun kp : ℕ × MvPolynomial (Fin (d + 1)) ℚ ↦
        List.range (Polynomial.toNormalizedList (MvPolynomial.finSuccEquiv ℚ d kp.2)).length :=
      Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hL)
    have hLi : Computable fun x : (ℕ × MvPolynomial (Fin (d + 1)) ℚ) × ℕ ↦
        (Polynomial.toNormalizedList (MvPolynomial.finSuccEquiv ℚ d x.1.2)).getD x.2 0 :=
      (Primrec.list_getD (0 : MvPolynomial (Fin d) ℚ)).to_comp.comp
        (hL.comp Computable.fst) Computable.snd
    have hki : Computable fun x : (ℕ × MvPolynomial (Fin (d + 1)) ℚ) × ℕ ↦
        x.1.1 - x.2 :=
      Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd
    have hterm : Computable evalTerm :=
      ((Computable.const (MvPolynomial.X (R := ℚ) (0 : Fin (d + 2)))).pow Computable.snd).mul
        ((MvPolynomial.computable_rename_fin Fin.succ).comp (ih.comp hki hLi))
    exact Computable₂.mk <| (Computable.list_sum (Computable.list_map hLlen hterm.to₂)).of_eq
      fun ⟨k, p⟩ ↦ rfl

/-- Homogenization `homogMvPoly (R := ℚ)` is computable jointly in `(k, p)`. -/
theorem computable₂_homogMvPoly (d : ℕ) :
    Computable₂ (homogMvPoly (d := d) (R := ℚ)) :=
  (computable₂_homogRec d).of_eq fun kp ↦ homogRec_eq_homogMvPoly d kp.1 kp.2

/-- Homogenization `homogMvPoly (R := ℚ) k` is computable for fixed `k` and `d`. -/
theorem computable_homogMvPoly (d k : ℕ) :
    Computable (homogMvPoly (d := d) (R := ℚ) k) :=
  (computable₂_homogMvPoly d).comp (Computable.const k) Computable.id

private lemma computable_fin_curry' {α σ : Type*} [Primcodable α] [Primcodable σ] {n : ℕ}
    {f : α → Fin n → σ} (hf : ∀ i : Fin n, Computable fun a ↦ f a i) : Computable f :=
  (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn hf)).of_eq fun a ↦ by ext i; simp

private lemma computable_fin_sum_fn {α A : Type*} [Primcodable α] [Primcodable A]
    [AddCommMonoid A] [IsComputableAddMonoid A] :
    {m : ℕ} → {g : Fin m → α → A} → (∀ j, Computable (g j)) →
      Computable fun a ↦ ∑ j : Fin m, g j a
  | 0, _, _ => (Computable.const 0).of_eq fun _ ↦ by simp
  | _ + 1, g, hg =>
    ((hg 0).add (computable_fin_sum_fn fun j ↦ hg j.succ)).of_eq fun a ↦
      (Fin.sum_univ_succ (fun j ↦ g j a)).symm

private lemma computable_fin_lastCases {α σ : Type*} [Primcodable α] [Primcodable σ]
    {d : ℕ} {z : α → σ} {f : Fin d → α → σ} (hz : Computable z) (hf : ∀ j, Computable (f j))
    (i : Fin (d + 1)) :
    Computable (fun a ↦
      Fin.lastCases (motive := fun _ ↦ σ) (z a) (fun j ↦ f j a) i) := by
  by_cases hi : i.val < d
  · refine (hf ⟨i.val, hi⟩).of_eq fun a ↦ ?_
    have hi_eq : (⟨i.val, hi⟩ : Fin d).castSucc = i := Fin.ext rfl
    conv_rhs => rw [← hi_eq, Fin.lastCases_castSucc]
  · refine hz.of_eq fun a ↦ ?_
    have hi_eq : Fin.last d = i := Fin.ext (by simp; have := i.isLt; omega)
    conv_rhs => rw [← hi_eq, Fin.lastCases_last]

/-- For fixed dimension `d` and exponent `ℓ`, the projective lift `liftPoly ℓ` is computable
jointly in `(P, b)`. -/
theorem computable_liftPoly (d ℓ : ℕ) :
    Computable₂ (liftPoly (d := d) ℓ) := by
  refine Computable₂.mk <| computable_fin_curry' fun i ↦ ?_
  let normSq : MvPolynomial (Fin (d + 1)) ℚ := ∑ j : Fin (d + 1), MvPolynomial.X j ^ 2
  have hHP : ∀ j : Fin d, Computable fun pb : (Fin d → MvPolynomial (Fin d) ℚ) ×
      MvPolynomial (Fin d) ℚ ↦ homogMvPoly ℓ (pb.1 j) := fun j ↦
    (computable_homogMvPoly d ℓ).comp
      (Computable.fin_app.comp Computable.fst (Computable.const j))
  have hDot : Computable fun pb : (Fin d → MvPolynomial (Fin d) ℚ) ×
      MvPolynomial (Fin d) ℚ ↦
      ∑ j : Fin d, MvPolynomial.X j.castSucc * homogMvPoly ℓ (pb.1 j) :=
    computable_fin_sum_fn fun j ↦ (Computable.const (MvPolynomial.X j.castSucc)).mul (hHP j)
  have hBeta : Computable fun pb : (Fin d → MvPolynomial (Fin d) ℚ) ×
      MvPolynomial (Fin d) ℚ ↦ homogMvPoly (ℓ - 1) pb.2 :=
    (computable_homogMvPoly d (ℓ - 1)).comp Computable.snd
  have hLast : Computable fun pb : (Fin d → MvPolynomial (Fin d) ℚ) ×
      MvPolynomial (Fin d) ℚ ↦
      Fin.lastCases (motive := fun _ ↦ MvPolynomial (Fin (d + 1)) ℚ)
        0 (fun j ↦ homogMvPoly ℓ (pb.1 j)) i :=
    computable_fin_lastCases (Computable.const 0) hHP i
  exact (((((Computable.const normSq).mul hLast).sub
      (hDot.mul (Computable.const (MvPolynomial.X i)))).add
      (((Computable.const normSq).mul hBeta).mul
        (Computable.const (MvPolynomial.X i))))).of_eq fun pb ↦ rfl

end ComputableLift

/-! ### 2. The Uniform Reduction `n ↦ F_n` (`\eqref{eq:reduction}`) and Main Theorem -/

section MainTheorem

/-- Dimension `d = d₀ + J` of the polynomial vector field `(P_n, b_n)` before projective lifting. -/
def reductionBaseDim {k S : ℕ} (U : RegMachine k S) : ℕ :=
  3 + 2 * (k + 3) + monitorNumRads U

/-- Dimension `N = d + 1` of the homogeneous polynomial vector field `F_n` (`\S6`). -/
def reductionFieldDim {k S : ℕ} (U : RegMachine k S) : ℕ :=
  reductionBaseDim U + 1

/-- Uniform odd lift exponent `ℓ` strictly exceeding the `n`-independent degree bounds of
`clearedFieldPoly U n` and `1 + deg(clearedOutputPoly U n)` (`\S6`). -/
noncomputable def liftOddExponent {k S : ℕ} (U : RegMachine k S) : ℕ :=
  let BF := Classical.choose (exists_uniform_bound_clearedFieldPoly U)
  let Bb := Classical.choose (computable_clearedPoly U).2.2
  2 * max BF (Bb + 1) + 1
where
  exists_uniform_bound_clearedFieldPoly {k S : ℕ} (U : RegMachine k S) :
      ∃ B : ℕ, ∀ (v : Fin (reductionBaseDim U)) (n : ℕ),
        (clearedFieldPoly U n v).totalDegree ≤ B := by
    have hcomp := (computable_clearedPoly U).1
    choose B hB using fun v ↦ (hcomp v).2
    refine ⟨Finset.univ.sup B, fun v n ↦ (hB v n).trans (Finset.le_sup (Finset.mem_univ v))⟩

private lemma odd_liftOddExponent {k S : ℕ} (U : RegMachine k S) :
    Odd (liftOddExponent U) :=
  ⟨_, rfl⟩

private lemma totalDegree_clearedFieldPoly_lt {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (v : Fin (reductionBaseDim U)) :
    (clearedFieldPoly U n v).totalDegree < liftOddExponent U := by
  have hB := Classical.choose_spec
    (liftOddExponent.exists_uniform_bound_clearedFieldPoly U) v n
  change (clearedFieldPoly U n v).totalDegree <
    2 * max (Classical.choose (liftOddExponent.exists_uniform_bound_clearedFieldPoly U))
      (Classical.choose (computable_clearedPoly U).2.2 + 1) + 1
  have hle := le_max_left
    (Classical.choose (liftOddExponent.exists_uniform_bound_clearedFieldPoly U))
    (Classical.choose (computable_clearedPoly U).2.2 + 1)
  omega

private lemma totalDegree_clearedOutputPoly_lt {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    (clearedOutputPoly U n).totalDegree < liftOddExponent U - 1 := by
  have hB := Classical.choose_spec (computable_clearedPoly U).2.2 n
  change (clearedOutputPoly U n).totalDegree <
    (2 * max (Classical.choose (liftOddExponent.exists_uniform_bound_clearedFieldPoly U))
      (Classical.choose (computable_clearedPoly U).2.2 + 1) + 1) - 1
  have hle := le_max_right
    (Classical.choose (liftOddExponent.exists_uniform_bound_clearedFieldPoly U))
    (Classical.choose (computable_clearedPoly U).2.2 + 1)
  omega

/-- The homogeneous polynomial vector field `F_n` of odd degree `D = liftOddExponent U + 2`
constructed computably from input `n` (`\S6`, steps 1–7). -/
noncomputable def reducedFieldPoly {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    Fin (reductionFieldDim U) → MvPolynomial (Fin (reductionFieldDim U)) ℚ :=
  liftPoly (liftOddExponent U) (clearedFieldPoly U n) (clearedOutputPoly U n)

/-- Every component of `reducedFieldPoly U n` is homogeneous of degree `liftOddExponent U + 2`. -/
theorem isHomogeneous_reducedFieldPoly {k S : ℕ} (U : RegMachine k S) (n : ℕ)
    (i : Fin (reductionFieldDim U)) :
    (reducedFieldPoly U n i).IsHomogeneous (liftOddExponent U + 2) :=
  isHomogeneous_liftPoly (odd_liftOddExponent U).pos
    (fun v ↦ (totalDegree_clearedFieldPoly_lt U n v).le)
    (totalDegree_clearedOutputPoly_lt U n).le i

/-- The map `n ↦ reducedFieldPoly U n` is computable over `ℚ`. -/
theorem computable_reducedFieldPoly {k S : ℕ} (U : RegMachine k S) :
    Computable (reducedFieldPoly U) :=
  have hcP : Computable (fun n ↦ clearedFieldPoly U n) :=
    computable_fin_curry' fun v ↦ ((computable_clearedPoly U).1 v).1
  have hcb : Computable (clearedOutputPoly U) := (computable_clearedPoly U).2.1
  (computable_liftPoly (reductionBaseDim U) (liftOddExponent U)).comp hcP hcb

/-- **Core reduction equivalence (`\eqref{eq:reduction}`)**:
`U.HaltsOn n ↔ ODE.IsLyapunovStable (polyField (reducedFieldPoly U n)) 0`. -/
theorem haltsOn_iff_isLyapunovStable_reducedFieldPoly {k S : ℕ} (U : RegMachine k S) (n : ℕ) :
    U.HaltsOn n ↔ ODE.IsLyapunovStable (polyField (reducedFieldPoly U n)) 0 := by
  have heq : polyField (reducedFieldPoly U n) =
      liftField (liftOddExponent U) (clearedFieldPoly U n) (clearedOutputPoly U n) := by
    ext Y i; rfl
  change U.HaltsOn n ↔ ODE.IsLyapunovStable (polyField (reducedFieldPoly U n)) 0
  rw [heq]
  exact (accumulatedOutput_clearedPoly_lt_top_iff U n).trans
    (isLyapunovStable_liftField_iff (odd_liftOddExponent U)
      (totalDegree_clearedFieldPoly_lt U n) (totalDegree_clearedOutputPoly_lt U n)).symm

/-- **Main Theorem (Arnold's conjecture)**: there exist `N : ℕ` and an odd `D : ℕ` such that no
algorithm decides, given the rational coefficients of a homogeneous polynomial vector field
`F : Fin N → MvPolynomial (Fin N) ℚ` of degree `D`, whether `0` is Lyapunov stable for
`\dot Y = F(Y)`. Equivalently, every computable predicate `p` disagrees with Lyapunov stability on
some homogeneous polynomial vector field `F` of degree `D` in `N` variables. -/
theorem exists_undecidable_homogeneous_lyapunovStability :
    ∃ N D : ℕ, Odd D ∧
      ∀ p : (Fin N → MvPolynomial (Fin N) ℚ) → Prop, ComputablePred p →
        ∃ F : Fin N → MvPolynomial (Fin N) ℚ,
          (∀ i : Fin N, (F i).IsHomogeneous D) ∧
          ¬ (p F ↔ ODE.IsLyapunovStable (polyField F) 0) := by
  obtain ⟨k, S, _, _, U, hU_undec⟩ := exists_universal_regMachine
  refine ⟨reductionFieldDim U, liftOddExponent U + 2, ?_, fun p hp ↦ ?_⟩
  · obtain ⟨m, hm⟩ := odd_liftOddExponent U
    exact ⟨m + 1, by rw [hm]; ring⟩
  · by_contra hagree
    push Not at hagree
    refine hU_undec (ComputablePred.computable_of_manyOneReducible ?_ hp)
    refine ⟨reducedFieldPoly U, computable_reducedFieldPoly U, fun n ↦ ?_⟩
    rw [haltsOn_iff_isLyapunovStable_reducedFieldPoly,
      (hagree (reducedFieldPoly U n) (isHomogeneous_reducedFieldPoly U n)).symm]

/-- Predicate form of the Main Theorem: the set of homogeneous rational polynomial vector fields of
fixed dimension `N` and odd degree `D` whose origin is Lyapunov stable is not computable. -/
theorem not_computablePred_homogeneous_lyapunovStability :
    ∃ N D : ℕ, Odd D ∧
      ¬ ComputablePred (fun F : Fin N → MvPolynomial (Fin N) ℚ ↦
        (∀ i : Fin N, (F i).IsHomogeneous D) ∧ ODE.IsLyapunovStable (polyField F) 0) := by
  obtain ⟨N, D, hD, hmain⟩ := exists_undecidable_homogeneous_lyapunovStability
  refine ⟨N, D, hD, fun hcomp ↦ ?_⟩
  obtain ⟨F, hFhom, hdiff⟩ := hmain _ hcomp
  exact hdiff (by simp [hFhom])

end MainTheorem

/-! ### 3. Section 7 Corollary: Unique-Equilibrium Undecidability -/

section UniqueEquilibriumMainTheorem

/-- **Section 7 Main Theorem (unique equilibrium)**: there exist `N₁ : ℕ` and odd `D₁ : ℕ` such
that every vector field produced by the reduction has `0` as its unique equilibrium, yet no
algorithm decides Lyapunov stability at `0` among homogeneous polynomial vector fields of degree
`D₁` on `ℝ^{N₁}` having `0` as their unique equilibrium. -/
theorem exists_undecidable_uniqueEq_lyapunovStability :
    ∃ N₁ D₁ : ℕ, Odd D₁ ∧
      ∀ p : (Fin N₁ → MvPolynomial (Fin N₁) ℚ) → Prop, ComputablePred p →
        ∃ F : Fin N₁ → MvPolynomial (Fin N₁) ℚ,
          (∀ i : Fin N₁, (F i).IsHomogeneous D₁) ∧
          polyField F ⁻¹' {0} = {0} ∧
          ¬ (p F ↔ ODE.IsLyapunovStable (polyField F) 0) := by
  obtain ⟨k, S, _, _, U, hU_undec⟩ := exists_universal_regMachine
  let N₀ := reductionFieldDim U
  let D₀ := liftOddExponent U + 2
  have hD₀_odd : Odd D₀ := by
    obtain ⟨m, hm⟩ := odd_liftOddExponent U
    exact ⟨m + 1, by dsimp [D₀]; rw [hm]; ring⟩
  have hD₀_ge : 1 ≤ D₀ := Nat.succ_le_of_lt hD₀_odd.pos
  refine ⟨uniqueEqDim N₀, 2 * D₀ + 1, ⟨D₀, rfl⟩, fun p hp ↦ ?_⟩
  let G : ℕ → Fin (uniqueEqDim N₀) → MvPolynomial (Fin (uniqueEqDim N₀)) ℚ :=
    fun n ↦ uniqueEqPoly D₀ (reducedFieldPoly U n)
  have hG_comp : Computable G := computable_uniqueEqPoly.comp (computable_reducedFieldPoly U)
  by_contra hagree
  push Not at hagree
  refine hU_undec (ComputablePred.computable_of_manyOneReducible ?_ hp)
  refine ⟨G, hG_comp, fun n ↦ ?_⟩
  obtain ⟨hhom, hpre, heqv⟩ := unique_equilibrium_by_rotation hD₀_ge
    (isHomogeneous_reducedFieldPoly U n)
  rw [haltsOn_iff_isLyapunovStable_reducedFieldPoly, ← heqv, (hagree (G n) hhom hpre).symm]

/-- Predicate form of the Section 7 unique-equilibrium Main Theorem. -/
theorem not_computablePred_uniqueEq_lyapunovStability :
    ∃ N₁ D₁ : ℕ, Odd D₁ ∧
      ¬ ComputablePred (fun F : Fin N₁ → MvPolynomial (Fin N₁) ℚ ↦
        (∀ i : Fin N₁, (F i).IsHomogeneous D₁) ∧
        polyField F ⁻¹' {0} = {0} ∧
        ODE.IsLyapunovStable (polyField F) 0) := by
  obtain ⟨N₁, D₁, hD₁, hmain⟩ := exists_undecidable_uniqueEq_lyapunovStability
  refine ⟨N₁, D₁, hD₁, fun hcomp ↦ ?_⟩
  obtain ⟨F, hFhom, hFpre, hdiff⟩ := hmain _ hcomp
  exact hdiff (by simp [hFhom, hFpre])

end UniqueEquilibriumMainTheorem

/-! ### 4. Joint Non-Vacuity Witness for the Unique-Equilibrium Homogeneous Reduction -/

section Witnesses

/-- Concrete joint non-vacuity witness showing that the Section 7 unique-equilibrium homogeneous
polynomial family has members of odd degree with `0` as unique equilibrium that are genuinely
Lyapunov stable (so the undecidable stability predicate is neither identically false nor trivial).
-/
theorem uniqueEq_homog_stable_nonvacuous_witness :
    ∃ (N₁ D₁ : ℕ) (F : Fin N₁ → MvPolynomial (Fin N₁) ℚ),
      Odd D₁ ∧
      (∀ i : Fin N₁, (F i).IsHomogeneous D₁) ∧
      polyField F ⁻¹' {0} = {0} ∧
      ODE.IsLyapunovStable (polyField F) 0 := by
  let F₀ : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    liftPoly 3 ![-MvPolynomial.X 0, -MvPolynomial.X 1] (MvPolynomial.C (-1))
  refine ⟨uniqueEqDim 3, 11, uniqueEqPoly 5 F₀, ⟨5, rfl⟩,
    sampleUniqueEq_odd_lift_witness.1, sampleUniqueEq_odd_lift_witness.2.1,
    sampleUniqueEq_odd_lift_witness.2.2.1⟩

/-- Concrete joint non-vacuity witness showing that the same family has members of odd degree with
`0` as unique equilibrium that are genuinely unstable (and neither satisfies asymptotic stability).
-/
theorem uniqueEq_homog_unstable_nonvacuous_witness :
    ∃ (N₁ D₁ : ℕ) (F : Fin N₁ → MvPolynomial (Fin N₁) ℚ),
      Odd D₁ ∧
      (∀ i : Fin N₁, (F i).IsHomogeneous D₁) ∧
      polyField F ⁻¹' {0} = {0} ∧
      ¬ ODE.IsLyapunovStable (polyField F) 0 ∧
      ¬ ODE.IsLocallyAsymptoticallyStable (polyField F) 0 := by
  let F₀ : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    liftPoly 3 ![MvPolynomial.X 0, -MvPolynomial.X 1] (MvPolynomial.C 1)
  refine ⟨uniqueEqDim 3, 11, uniqueEqPoly 5 F₀, ⟨5, rfl⟩,
    sampleUniqueEq_odd_lift_witness.2.2.2.1, sampleUniqueEq_odd_lift_witness.2.2.2.2.1,
    sampleUniqueEq_odd_lift_witness.2.2.2.2.2, not_isLocallyAsymptoticallyStable_uniqueEqPoly F₀⟩

end Witnesses

end Papers.arxiv_2609_22058
