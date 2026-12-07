module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Demin and Fabrice Rouillier,
   "Fast Rational Univariate Representation via Gaussian Elimination", arXiv:2607.06397 (v2),
   https://arxiv.org/abs/2607.06397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06397.BivariateEchelon
public import Papers.arxiv_2607_06397.ExtendedIdeal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Algorithm 1 Shape-Position Synthesis: Bivariate Elimination to RUR

This module connects the linear-algebraic Krylov / echelon-reuse outputs of Algorithm 2
(`Papers.arxiv_2607_06397.MinPolyAndBivariate` and `BivariateEchelon`) with the extended ideal
and bivariate elimination shape-position criterion (`Papers.arxiv_2607_06397.ExtendedIdeal`),
formalizing Algorithm 1 (Steps 4–8, lines 174–217) of Demin and Rouillier,
*Fast Rational Univariate Representation via Gaussian Elimination* (`arXiv:2607.06397v2`), in
the shape-position-of-$I_T$ regime (`hCoord : ∀ i, alg2ReducedVec ... (X i) = 0`), under
standard Lean axioms. This regime covers all radical ideals with a separating linear form (where
$I_T$ is radical and in shape position) as well as shape-position non-radical ideals, whereas the
general non-radical $\sqrt{I_T} \cap k[T, x_i]$ test and coordinate recovery in Steps 6–7
(`main.tex:187-195`) cite external formulas from Demin–Rouillier–Ruiz (`arXiv:2402.07141`) not
stated in `main.tex`. All declarations live in `Papers.arxiv_2607_06397`.

1. **Contraction Compatibility and Bivariate Kernel Identification**:
   * `contractExtended_comp_bivarInclude` and `contractExtended_bivarInclude` prove that
     contracting $T \mapsto t$ after embedding $k[x_i, T] \to k[T, x_\sigma]$ equals
     `bivarSubst a i`.
   * `bivarElimIdeal_extendedIdeal_eq_bivarKernelIdeal` identifies the ideal contraction
     $I_T \cap k[T, x_i]$ (`bivarElimIdeal (extendedIdeal I a) i`) with `bivarKernelIdeal I a i`.

2. **Algorithm 1 Bivariate and Extended-Ideal Shape Position**:
   * `isInShapePosition_bivarElimIdeal_of_alg2` proves that when Algorithm 2 terminates at step
     $d \ge 1$ and the Section 5.3 echelon reuse of $v(x_i)$ vanishes, $I_T \cap k[T, x_i]$ is in
     shape position with respect to $T$ with polynomials `(alg2MinPoly, ![alg2CoordPoly, X])`.
   * `isInShapePosition_extendedIdeal_of_alg2` applies Lemma 1
     (`isInShapePosition_iff_forall_bivarElimIdeal`) to deduce that $I_T$ itself is in shape
     position with respect to $T$.

3. **Shape-Position RUR Synthesis and Radical / Squarefree Specializations**:
   * `isRationalUnivariateRepr_of_alg2` synthesizes an RUR of `I` for any squarefree factor `f`
     dividing `alg2MinPoly` with the same roots in `K`.
   * `isRationalUnivariateRepr_monicSquarefreePart_of_alg2` specializes to
     `Polynomial.monicSquarefreePart (alg2MinPoly ...)` over characteristic-zero fields.
   * `isRadical_extendedIdeal_iff` and `isRationalUnivariateRepr_of_alg2_of_isRadical` handle
     radical ideals over perfect fields directly with `alg2MinPoly`.
   * `isRationalUnivariateRepr_of_alg2_shapeExampleIdeal` runs the Algorithm 1 shape-position
     pipeline on `shapeExampleIdeal` with $t = x_0 + 2 x_1$ over any field extension `K / ℚ`.

## Main declarations

* `contractExtended_comp_bivarInclude`, `contractExtended_bivarInclude`,
  `bivarElimIdeal_extendedIdeal_eq_bivarKernelIdeal`
* `isInShapePosition_bivarElimIdeal_of_alg2`, `isInShapePosition_extendedIdeal_of_alg2`
* `isRationalUnivariateRepr_of_alg2`, `isRationalUnivariateRepr_monicSquarefreePart_of_alg2`,
  `isRadical_extendedIdeal_iff`, `isRationalUnivariateRepr_of_alg2_of_isRadical`,
  `isRationalUnivariateRepr_of_alg2_shapeExampleIdeal`

## Source correspondence

* Algorithm 1, Steps 4–8 (ll. 174–217) in the shape-position-of-$I_T$ regime,
  together with Section 5.3 (ll. 389–397):
  `bivarElimIdeal_extendedIdeal_eq_bivarKernelIdeal`, `isInShapePosition_bivarElimIdeal_of_alg2`,
  `isInShapePosition_extendedIdeal_of_alg2`, `isRationalUnivariateRepr_of_alg2`,
  `isRationalUnivariateRepr_monicSquarefreePart_of_alg2`,
  `isRationalUnivariateRepr_of_alg2_of_isRadical`,
  `isRationalUnivariateRepr_of_alg2_shapeExampleIdeal`.
-/

public section

namespace Papers.arxiv_2607_06397

open scoped Matrix MonomialOrder
open MvPolynomial MonomialOrder Matrix

section Algorithm1Synthesis

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Contraction of the extended polynomial ring along `contractExtended a` composed with
`bivarInclude i` equals the bivariate substitution `bivarSubst a i`. -/
@[simp]
theorem contractExtended_comp_bivarInclude [Fintype σ] (a : σ → k) (i : σ) :
    (contractExtended a).comp (bivarInclude i) = bivarSubst a i := by
  ext j
  fin_cases j <;> simp [linearFormPoly_def]

@[simp, grind =]
theorem contractExtended_bivarInclude [Fintype σ] (a : σ → k) (i : σ)
    (P : MvPolynomial (Fin 2) k) :
    contractExtended a (bivarInclude i P) = bivarSubst a i P :=
  AlgHom.congr_fun (contractExtended_comp_bivarInclude a i) P

/-- The bivariate elimination ideal `bivarElimIdeal (extendedIdeal I a) i` ($I_T \cap k[T, x_i]$)
from Section 2.3 coincides identically with the bivariate substitution kernel
`bivarKernelIdeal I a i` from Section 4.3. -/
theorem bivarElimIdeal_extendedIdeal_eq_bivarKernelIdeal [Fintype σ]
    (I : Ideal (MvPolynomial σ k)) (a : σ → k) (i : σ) :
    bivarElimIdeal (extendedIdeal I a) i = bivarKernelIdeal I a i := by
  ext P
  rw [mem_bivarElimIdeal_iff, mem_bivarKernelIdeal_iff_bivarSubst_mem,
    ← contractExtended_bivarInclude]
  refine ⟨contractExtended_mem_of_mem_extendedIdeal, fun h ↦ ?_⟩
  have hsub := sub_includeVars_contractExtended_mem_extendedIdeal I a (bivarInclude i P)
  have hinc : includeVars (contractExtended a (bivarInclude i P)) ∈ extendedIdeal I a :=
    (includeVars_mem_extendedIdeal_iff I a _).2 h
  simpa using (extendedIdeal I a).add_mem hsub hinc

/-- **Algorithm 1 Step 5 Bivariate Shape Position Theorem**: when Algorithm 2 terminates at step
$d \ge 1$ with minimal polynomial `alg2MinPoly` (`hDecomp`, `hMin`) and the Section 5.3
echelon-reuse reduction of $v(x_i)$ vanishes (`hCoord`), the $i$-th bivariate elimination ideal
`bivarElimIdeal (extendedIdeal I a) i` ($I_T \cap k[T, x_i]$) is in shape position with respect to
`(1 : Fin 2)` ($T$) with polynomials
`(alg2MinPoly m I e L U pivot a, ![alg2CoordPoly m I e L U pivot i, Polynomial.X])`. -/
theorem isInShapePosition_bivarElimIdeal_of_alg2 [Fintype σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))
    {d D : ℕ} (hd : 1 ≤ d) (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} {a : σ → k} {i : σ}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hMin : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0)
    (hCoord : alg2ReducedVec U pivot (quotientReprFinVec m I e (X i)) = 0) :
    IsInShapePosition (1 : Fin 2)
      (bivarElimIdeal (extendedIdeal I a) i)
      (alg2MinPoly m I e L U pivot a)
      ![alg2CoordPoly m I e L U pivot i, Polynomial.X] := by
  have hmonic : (alg2MinPoly m I e L U pivot a).Monic :=
    monic_alg2MinPoly m I e L U pivot a
  have hnatDeg : 1 ≤ (alg2MinPoly m I e L U pivot a).natDegree := by
    rw [natDegree_alg2MinPoly m I e L U pivot a]
    exact hd
  have hdeg_coord :
      ∀ j : Fin 2, j ≠ 1 →
        (![alg2CoordPoly m I e L U pivot i, Polynomial.X] j).degree <
          (alg2MinPoly m I e L U pivot a).degree := by
    intro j hj
    fin_cases j
    · simpa [degree_alg2MinPoly m I e L U pivot a] using
        degree_alg2CoordPoly_lt m I e L U pivot i
    · exact (hj rfl).elim
  have hsub :
      shapeBasis (1 : Fin 2) (alg2MinPoly m I e L U pivot a)
          ![alg2CoordPoly m I e L U pivot i, Polynomial.X] ⊆
        (bivarElimIdeal (extendedIdeal I a) i : Set (MvPolynomial (Fin 2) k)) := by
    rw [bivarElimIdeal_extendedIdeal_eq_bivarKernelIdeal]
    rintro b hb
    rcases mem_shapeBasis_iff.1 hb with rfl | ⟨j, hj, rfl⟩
    · rw [SetLike.mem_coe, univarToMv_def]
      exact univarToMv_alg2MinPoly_mem_bivarKernelIdeal m I e i hDecomp hMin
    · fin_cases j
      · simpa [shapeCoordGen_def, univarToMv_def] using
          X_zero_sub_aeval_X_one_alg2CoordPoly_mem_bivarKernelIdeal m I e hDecomp hCoord
      · exact (hj rfl).elim
  have hdvd :
      ∀ q : Polynomial k,
        univarToMv (1 : Fin 2) q ∈ bivarElimIdeal (extendedIdeal I a) i →
          alg2MinPoly m I e L U pivot a ∣ q := by
    intro q hq
    rw [bivarElimIdeal_extendedIdeal_eq_bivarKernelIdeal,
      mem_bivarKernelIdeal_iff_bivarSubst_mem, univarToMv_def] at hq
    have haeval :
        bivarSubst a i (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) q) =
          Polynomial.aeval (∑ r : σ, C (a r) * X r) q := by
      rw [← Polynomial.aeval_algHom_apply, bivarSubst_X_one]
    rw [haeval, ← Ideal.Quotient.eq_zero_iff_mem,
      ← Ideal.Quotient.mkₐ_eq_mk (R₁ := k) I, ← Polynomial.aeval_algHom_apply,
      Ideal.Quotient.mkₐ_eq_mk] at hq
    rw [alg2MinPoly_eq_minpoly m I e hDecomp hMin]
    exact minpoly.dvd k _ hq
  rw [eq_span_shapeBasis_of_subset_of_univarToMv_mem_imp_dvd
    (fun j ↦ by fin_cases j <;> decide) hmonic hnatDeg hsub hdvd]
  exact isInShapePosition_span_shapeBasis
    (fun j ↦ by fin_cases j <;> decide) hmonic hnatDeg hdeg_coord rfl

/-- **Algorithm 1 Steps 4–6 Extended Ideal Shape Position Theorem**: when Algorithm 2 terminates
at step $d \ge 1$ (`hDecomp`, `hMin`) and for every variable `i : σ` the Section 5.3 echelon-reuse
reduction of $v(x_i)$ vanishes (`hCoord i`), Lemma 1 (`isInShapePosition_iff_forall_bivarElimIdeal`)
implies that `extendedIdeal I a` ($I_T = I + \langle T - t \rangle$) is in shape position with
respect to `⊤ : WithTop σ` ($T$). -/
theorem isInShapePosition_extendedIdeal_of_alg2 [Fintype σ] [LinearOrder σ] [Nonempty σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))
    {d D : ℕ} (hd : 1 ≤ d) (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} {a : σ → k}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hMin : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0)
    (hCoord : ∀ i : σ, alg2ReducedVec U pivot (quotientReprFinVec m I e (X i)) = 0) :
    IsInShapePosition (⊤ : WithTop σ)
      (extendedIdeal I a)
      (alg2MinPoly m I e L U pivot a)
      (WithTop.recTopCoe Polynomial.X (alg2CoordPoly m I e L U pivot)) := by
  rw [isInShapePosition_iff_forall_bivarElimIdeal
    (extendedIdeal I a)
    (alg2MinPoly m I e L U pivot a)
    (WithTop.recTopCoe Polynomial.X (alg2CoordPoly m I e L U pivot)) rfl]
  intro i
  exact isInShapePosition_bivarElimIdeal_of_alg2 m I hd e hDecomp hMin (hCoord i)

private theorem shapeRurCoord_recTopCoe (f : Polynomial k) (g_coord : σ → Polynomial k) :
    (fun i : σ ↦
      shapeRurCoord f (WithTop.recTopCoe Polynomial.X g_coord) (WithTop.some i)) =
      shapeRurCoord f g_coord := by
  funext i
  simp [shapeRurCoord_def]

variable (K) in
/-- **Algorithm 1 Shape-Position Pipeline Theorem (Steps 4–8)**: when Algorithm 2 terminates at
step $d \ge 1$ (`hDecomp`, `hMin`), the Section 5.3 echelon-reuse reduction vanishes for every
variable (`hCoord`), and `f` divides `alg2MinPoly` with the same roots in `K` as `alg2MinPoly` and
all roots simple, `(a, f, shapeRurCoord f (alg2CoordPoly m I e L U pivot))` is a Rational
Univariate Representation of `I` over `K`. -/
theorem isRationalUnivariateRepr_of_alg2 [Fintype σ] [LinearOrder σ] [Nonempty σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))
    {d D : ℕ} (hd : 1 ≤ d) (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} {a : σ → k} {f : Polynomial k}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hMin : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0)
    (hCoord : ∀ i : σ, alg2ReducedVec U pivot (quotientReprFinVec m I e (X i)) = 0)
    (hfg : f ∣ alg2MinPoly m I e L U pivot a)
    (hroots : ∀ β : K, Polynomial.aeval β (alg2MinPoly m I e L U pivot a) = 0 →
      Polynomial.aeval β f = 0 ∧ Polynomial.aeval β (Polynomial.derivative f) ≠ 0) :
    IsRationalUnivariateRepr K I a f
      (shapeRurCoord f (alg2CoordPoly m I e L U pivot)) := by
  have h := isRationalUnivariateRepr_of_isInShapePosition_extendedIdeal K
    (isInShapePosition_extendedIdeal_of_alg2 m I hd e hDecomp hMin hCoord) hfg hroots
  rwa [shapeRurCoord_recTopCoe] at h

variable (K) in
/-- **Algorithm 1 Shape-Position Pipeline via `Polynomial.monicSquarefreePart` (Steps 4–8)**: over
a characteristic-zero field `k`, forming $f := \mathrm{monicSquarefreePart}(f_{\min})$ from the
Step 4 minimal polynomial $f_{\min}$ together with the Section 2.1 / Step 7 coordinate formula
`shapeRurCoord` automatically yields an RUR of `I` over any extension `K / k` without assuming
`I` is radical. -/
theorem isRationalUnivariateRepr_monicSquarefreePart_of_alg2
    [Fintype σ] [LinearOrder σ] [Nonempty σ] [CharZero k]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))
    {d D : ℕ} (hd : 1 ≤ d) (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} {a : σ → k}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hMin : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0)
    (hCoord : ∀ i : σ, alg2ReducedVec U pivot (quotientReprFinVec m I e (X i)) = 0) :
    IsRationalUnivariateRepr K I a
      (Polynomial.monicSquarefreePart (alg2MinPoly m I e L U pivot a))
      (shapeRurCoord (Polynomial.monicSquarefreePart (alg2MinPoly m I e L U pivot a))
        (alg2CoordPoly m I e L U pivot)) := by
  have h := IsRationalUnivariateRepr.of_extendedIdeal
    ((isInShapePosition_extendedIdeal_of_alg2 m I hd e hDecomp hMin
      hCoord).isRationalUnivariateRepr_monicSquarefreePart K)
  rwa [shapeRurCoord_recTopCoe] at h

/-- The extended ideal `extendedIdeal I a` is radical if and only if `I` is radical. -/
@[simp]
theorem isRadical_extendedIdeal_iff [Fintype σ] (I : Ideal (MvPolynomial σ k)) (a : σ → k) :
    (extendedIdeal I a).IsRadical ↔ I.IsRadical := by
  constructor
  · intro hE p ⟨n, hp⟩
    rw [← includeVars_mem_extendedIdeal_iff I a] at hp ⊢
    rw [map_pow] at hp
    exact hE ⟨n, hp⟩
  · intro hI P ⟨n, hP⟩
    have hP' : (contractExtended a P) ^ n ∈ I := by
      rw [← map_pow]
      exact contractExtended_mem_of_mem_extendedIdeal hP
    have hmem : includeVars (contractExtended a P) ∈ extendedIdeal I a :=
      (includeVars_mem_extendedIdeal_iff I a _).2 (hI ⟨n, hP'⟩)
    simpa using (extendedIdeal I a).add_mem
      (sub_includeVars_contractExtended_mem_extendedIdeal I a P) hmem

variable (K) in
/-- **Algorithm 1 Shape-Position Pipeline for Radical Ideals (Steps 4–8)**: when `I` is radical
over a perfect field `k`, `alg2MinPoly` itself directly yields an RUR of `I` over any `K / k`. -/
theorem isRationalUnivariateRepr_of_alg2_of_isRadical
    [Fintype σ] [LinearOrder σ] [Nonempty σ] [PerfectField k]
    (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ k)} (hI : I.IsRadical)
    {d D : ℕ} (hd : 1 ≤ d) (e : Fin D ≃ m.standardMonomials I)
    {L : Matrix (Fin d) (Fin d) k} {U : Matrix (Fin d) (Fin D) k}
    {pivot : Fin d → Fin D} {a : σ → k}
    (hDecomp : IsIncrementalEchelonDecomp (krylovReprFinSeq m I e a) L U pivot)
    (hMin : alg2ReducedVec U pivot (krylovReprFinSeq m I e a d) = 0)
    (hCoord : ∀ i : σ, alg2ReducedVec U pivot (quotientReprFinVec m I e (X i)) = 0) :
    IsRationalUnivariateRepr K I a
      (alg2MinPoly m I e L U pivot a)
      (shapeRurCoord (alg2MinPoly m I e L U pivot a)
        (alg2CoordPoly m I e L U pivot)) := by
  have h := IsRationalUnivariateRepr.of_extendedIdeal
    ((isInShapePosition_extendedIdeal_of_alg2 m I hd e hDecomp hMin
      hCoord).isRationalUnivariateRepr_of_isRadical K ((isRadical_extendedIdeal_iff I a).2 hI))
  rwa [shapeRurCoord_recTopCoe] at h

end Algorithm1Synthesis

section ShapeExampleSynthesis

/-- **Algorithm 1 Shape-Position Synthesis on `shapeExampleIdeal`**: with $t = x_0 + 2 x_1$, the
Algorithm 2 output `f(T) = T^2 - 2T - 3` and Section 5.3 echelon-reuse coordinate polynomials
`g_0(T) = 1`, `g_1(T) = (1/2)T - 1/2` produce a valid Rational Univariate Representation of
`shapeExampleIdeal` over any field extension `K / ℚ` (in particular `AlgebraicClosure ℚ`). -/
theorem isRationalUnivariateRepr_of_alg2_shapeExampleIdeal
    (K : Type*) [Field K] [Algebra ℚ K] :
    let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 3
    let g_coord : Fin 2 → Polynomial ℚ :=
      ![1, Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 2 : ℚ)]
    IsRationalUnivariateRepr K shapeExampleIdeal ![(1 : ℚ), 2] f (shapeRurCoord f g_coord) := by
  intro f g_coord
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  have hf_eq :
      alg2MinPoly m shapeExampleIdeal (shapeExampleBasisEnum m)
        shapeExampleL2 shapeExampleU2 id ![(1 : ℚ), 2] = f :=
    alg2MinPoly_shapeExampleIdeal m
  have hg_eq :
      alg2CoordPoly m shapeExampleIdeal (shapeExampleBasisEnum m) shapeExampleL2 shapeExampleU2 id =
        g_coord := by
    funext i
    fin_cases i
    · exact alg2CoordPoly_zero_shapeExampleIdeal m
    · exact alg2CoordPoly_one_shapeExampleIdeal m
  have hRUR := isRationalUnivariateRepr_of_alg2 K m shapeExampleIdeal (by decide : 1 ≤ 2)
    (shapeExampleBasisEnum m) (isIncrementalEchelonDecomp_shapeExampleIdeal m)
    (alg2ReducedVec_krylov_two_shapeExampleIdeal m) (fun i ↦ by
      fin_cases i
      · exact alg2ReducedVec_X_zero_shapeExampleIdeal m
      · exact alg2ReducedVec_X_one_shapeExampleIdeal m)
    (by rw [hf_eq]) (fun β hβ ↦ by
      rw [hf_eq] at hβ
      refine ⟨hβ, ?_⟩
      have hβ2 : β ^ 2 - 2 * β - 3 = 0 := by simpa [f] using hβ
      have hderiv : Polynomial.aeval β (Polynomial.derivative f) = (2 : K) * β - 2 := by
        simp [f, Polynomial.derivative_pow]
      rw [hderiv]
      intro h2β
      have h16 : (16 : K) = 0 := by linear_combination (2 * β - 2) * h2β - 4 * hβ2
      have h16_ne : (16 : K) ≠ 0 := by
        simpa using (algebraMap ℚ K).injective.ne (by norm_num : (16 : ℚ) ≠ 0)
      exact h16_ne h16)
  rwa [hg_eq] at hRUR

end ShapeExampleSynthesis

end Papers.arxiv_2607_06397
