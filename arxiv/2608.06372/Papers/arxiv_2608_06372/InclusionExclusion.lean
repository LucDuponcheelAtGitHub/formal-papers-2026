module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Jablonowski, "Squarefree Matrix
   Formulas for the CWR Invariant of Alternating Knots and Links", arXiv:2608.06372,
   https://arxiv.org/abs/2608.06372. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.LogDetTrace
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2608_06372.CycleExtraction
public import Papers.arxiv_2608_06372.Defs

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Principal-Submatrix Inclusion–Exclusion Formulas for Simple-Cycle Weights and $CWR_k$

This module formalizes the Boolean Möbius inversion and principal-submatrix inclusion–exclusion
formulas for weighted simple-cycle sums $C_k(M)$ and the alternating-link invariant $CWR_k(L)$
from Michał Jabłonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots
and Links* (`arXiv:2608.06372`, `p19_grmat_17d.tex`,
lines 1131–1284):

1. **Principal submatrices and subset indicator vectors**: defines `principalSubmatrix M S`
   ($M[S] = (m_{i j})_{i, j \in S}$) and `indicatorVec S` ($\mathbf{1}_S \in \{0, 1\}^V$), proves
   compatibility with induced weighted graphs $G[S]$ (`principalSubmatrix_weightedAdjMatrix`) and
   vanishing of empty-submatrix power traces (`trace_principalSubmatrix_empty_pow`), and expresses
   polynomial evaluation at $\mathbf{1}_S$ via monomial support containment (`eval_indicatorVec`).
2. **Vertex-variable restriction and Boolean Möbius inversion**: proves that specializing
   $\mathrm{tr}((X M)^k)$ at $x = \mathbf{1}_S$ recovers $\mathrm{tr}(M[S]^k)$ for $k \ge 1$
   (`eval_indicatorVec_trace_vertexVarMatrix_mul_pow`), and proves that for any homogeneous
   polynomial $P$ of degree $k$ and $k$-element vertex subset $T$, the multilinear coefficient
   $[\prod_{i \in T} x_i] P$ equals $\sum_{S \subseteq T} (-1)^{k - |S|} P(\mathbf{1}_S)$
   (`coeff_prod_X_eq_sum_eval_indicatorVec`).
3. **Inclusion–exclusion trace and log-determinant formulas**: derives both the double-sum and
   binomial-weighted single-sum principal-submatrix trace formulas for $C_k(M)$ ($k \ge 3$) in
   cleared-denominator integral form and exact $\frac{1}{2 k}$ rational form, specializes them to
   $CWR_k(L)$, deduces the formal log-determinant principal-submatrix formula in terms of
   $[t^k](-\log\det(I - t M[S]))$, and identifies the inner subset sum $\gamma(T)$
   (`subsetTraceAltSum M T k`) for $|T| = k$ with $2 k$ times the Hamiltonian-cycle weight sum of
   the induced subgraph $G[T]$.

All matrix, polynomial, and graph-theoretic theorems are proved under standard Lean axioms; the
link-level specializations on `AlternatingLink` inherit the published Reidemeister invariance
megatheorem `PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv` via `cbLink`
and `cwLink`.

## Main declarations

* `Papers.arxiv_2608_06372.principalSubmatrix`,
  `Papers.arxiv_2608_06372.principalSubmatrix_weightedAdjMatrix`,
  `Papers.arxiv_2608_06372.trace_principalSubmatrix_empty_pow`,
  `Papers.arxiv_2608_06372.indicatorVec`,
  `Papers.arxiv_2608_06372.eval_indicatorVec`.
* `Papers.arxiv_2608_06372.eval_indicatorVec_trace_vertexVarMatrix_mul_pow`,
  `Papers.arxiv_2608_06372.coeff_prod_X_eq_sum_eval_indicatorVec`,
  `Papers.arxiv_2608_06372.squarefreeExtract_eq_double_sum_eval_indicatorVec`,
  `Papers.arxiv_2608_06372.squarefreeExtract_eq_binomial_sum_eval_indicatorVec`.
* `Papers.arxiv_2608_06372.two_mul_cycleWeightSum_eq_double_sum_trace`,
  `Papers.arxiv_2608_06372.two_mul_cycleWeightSum_eq_binomial_sum_trace`,
  `Papers.arxiv_2608_06372.cycleWeightSum_eq_div_double_sum_trace`,
  `Papers.arxiv_2608_06372.cycleWeightSum_eq_div_binomial_sum_trace`,
  `Papers.arxiv_2608_06372.cwr_eq_inclExcl_of_presents`,
  `Papers.arxiv_2608_06372.cwrRat_eq_inclExcl_of_presents`,
  `Papers.arxiv_2608_06372.cwrRat_eq_inclExcl_map_of_presents`.
* `Papers.arxiv_2608_06372.two_mul_cycleWeightSum_eq_binomial_sum_logDet`,
  `Papers.arxiv_2608_06372.cycleWeightSum_eq_half_binomial_sum_logDet`,
  `Papers.arxiv_2608_06372.cwrRat_eq_half_binomial_sum_logDet_of_presents`.
* `Papers.arxiv_2608_06372.subsetTraceAltSum`,
  `Papers.arxiv_2608_06372.coeff_prod_X_trace_eq_subsetTraceAltSum`,
  `Papers.arxiv_2608_06372.subsetTraceAltSum_weightedAdjMatrix`,
  `Papers.arxiv_2608_06372.cycleWeightSum_induce_eq_div_subsetTraceAltSum`,
  `Papers.arxiv_2608_06372.subsetTraceAltSum_completeGraph_fin_three`,
  `Papers.arxiv_2608_06372.trefoil_inclExcl_three_witness`.

## Source correspondence

Corresponds to Section 5 (`\label{sec:inclusion-exclusion}`, lines 1131–1284) of
`p19_grmat_17d.tex` (`arXiv:2608.06372`):
* Principal submatrix and indicator vector definition (`p19_grmat_17d.tex:1139-1145`):
  `principalSubmatrix`, `principalSubmatrix_weightedAdjMatrix`, `principalSubmatrix_adjMatrix`,
  `trace_principalSubmatrix_empty_pow`, `indicatorVec`, `eval_indicatorVec`.
* Lemma `\label{lem:restriction}` (`p19_grmat_17d.tex:1147-1160`):
  `eval_indicatorVec_trace_vertexVarMatrix_mul_pow`.
* Lemma `\label{lem:mobius}` (`p19_grmat_17d.tex:1162-1186`):
  `coeff_prod_X_eq_sum_eval_indicatorVec`, `squarefreeExtract_eq_double_sum_eval_indicatorVec`,
  `squarefreeExtract_eq_binomial_sum_eval_indicatorVec`.
* Theorem `\label{thm:incl-excl}` (`p19_grmat_17d.tex:1188-1218`):
  `two_mul_cycleWeightSum_eq_double_sum_trace`, `two_mul_cycleWeightSum_eq_binomial_sum_trace`,
  `cycleWeightSum_eq_div_double_sum_trace`, `cycleWeightSum_eq_div_binomial_sum_trace`,
  `cwr_eq_double_sum_inclExcl_of_presents`, `cwrRat_eq_double_sum_inclExcl_of_presents`,
  `cwr_eq_inclExcl_of_presents`, `cwrRat_eq_inclExcl_of_presents`,
  `cwrRat_eq_inclExcl_map_of_presents`.
* Corollary `\label{cor:incl-excl-det}` (`p19_grmat_17d.tex:1220-1234`):
  `coeff_neg_logOf_charpolyRev_principalSubmatrix`,
  `two_mul_cycleWeightSum_eq_binomial_sum_logDet`,
  `cycleWeightSum_eq_half_binomial_sum_logDet`,
  `cbLinkRat_eq_half_binomial_sum_logDet_of_presents`,
  `cwLinkRat_eq_half_binomial_sum_logDet_of_presents`,
  `cwrRat_eq_half_binomial_sum_logDet_of_presents`, `trefoil_inclExcl_three_witness`.
* Remark `\label{rem:hamiltonian}` (`p19_grmat_17d.tex:1236-1255`):
  `subsetTraceAltSum`, `coeff_prod_X_trace_eq_subsetTraceAltSum`,
  `subsetTraceAltSum_weightedAdjMatrix`, `cycleWeightSum_induce_eq_div_subsetTraceAltSum`,
  `subsetTraceAltSum_adjMatrix`, `subsetTraceAltSum_completeGraph_fin_three`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_06372

open scoped Matrix
open SimpleGraph TauCeti

/-! ### 1. Principal Submatrices and Subset Indicator Vectors -/

section PrincipalSubmatrixAndIndicator

/-- The principal submatrix $M[S] = (m_{i j})_{i, j \in S}$ of `M : Matrix V V R` on rows and
columns indexed by `S : Finset V`. -/
def principalSubmatrix {V R : Type*} (M : Matrix V V R) (S : Finset V) : Matrix S S R :=
  M.submatrix Subtype.val Subtype.val

/-- Definitional formula for `principalSubmatrix`. -/
theorem principalSubmatrix_def {V R : Type*} (M : Matrix V V R) (S : Finset V) :
    principalSubmatrix M S = M.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `principalSubmatrix`. -/
@[simp, grind =]
theorem principalSubmatrix_apply {V R : Type*} (M : Matrix V V R) (S : Finset V) (i j : S) :
    principalSubmatrix M S i j = M i.1 j.1 := by
  rfl

/-- Transposition commutes with `principalSubmatrix`. -/
@[simp]
theorem transpose_principalSubmatrix {V R : Type*} (M : Matrix V V R) (S : Finset V) :
    (principalSubmatrix M S)ᵀ = principalSubmatrix Mᵀ S := by
  rfl

/-- Entrywise `Matrix.map` commutes with `principalSubmatrix`. -/
theorem principalSubmatrix_map {V R R' : Type*} (M : Matrix V V R) (f : R → R') (S : Finset V) :
    (principalSubmatrix M S).map f = principalSubmatrix (M.map f) S := by
  rfl

/-- The principal submatrix of `weightedAdjMatrix G wg` on `S : Finset V` is the weighted adjacency
matrix of the induced subgraph `G.induce (S : Set V)` with restricted edge weights. -/
theorem principalSubmatrix_weightedAdjMatrix {V R : Type*} [Zero R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wg : Sym2 V → R) (S : Finset V) :
    principalSubmatrix (weightedAdjMatrix G wg) S =
      weightedAdjMatrix (G.induce (S : Set V)) (fun e ↦ wg (Sym2.map Subtype.val e)) := by
  ext u v
  simp only [principalSubmatrix_apply, weightedAdjMatrix_apply, SimpleGraph.induce_adj]
  rfl

/-- Unweighted specialization: the principal submatrix of `G.adjMatrix R` on `S` equals the
adjacency matrix of `G.induce (S : Set V)`. -/
theorem principalSubmatrix_adjMatrix {V R : Type*} [Zero R] [One R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    principalSubmatrix (G.adjMatrix R) S = (G.induce (S : Set V)).adjMatrix R := by
  rw [← weightedAdjMatrix_one_eq_adjMatrix, principalSubmatrix_weightedAdjMatrix]
  exact weightedAdjMatrix_const_one_eq_adjMatrix (G.induce (S : Set V))

/-- Empty-subset trace convention: for `S = ∅` and `1 ≤ k`, `((principalSubmatrix M ∅) ^ k).trace`
equals `0`. -/
theorem trace_principalSubmatrix_empty_pow {V R : Type*} [CommSemiring R] (M : Matrix V V R)
    {k : ℕ} (hk : 1 ≤ k) :
    ((principalSubmatrix M ∅) ^ k).trace = 0 := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  rw [Matrix.trace_pow_eq_sum_prod _ hk0]
  have : IsEmpty (Fin k → (∅ : Finset V)) :=
    ⟨fun w ↦ Finset.notMem_empty _ (w ⟨0, hk⟩).2⟩
  exact Fintype.sum_empty _

/-- The `{0, 1}`-valued indicator vector $\mathbf{1}_S : V \to R$ of a finite subset
`S : Finset V`. -/
def indicatorVec {V R : Type*} [DecidableEq V] [Zero R] [One R] (S : Finset V) : V → R :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Definitional formula for `indicatorVec`. -/
theorem indicatorVec_def {V R : Type*} [DecidableEq V] [Zero R] [One R] (S : Finset V) :
    (indicatorVec S : V → R) = fun i ↦ if i ∈ S then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `indicatorVec`. -/
@[simp, grind =]
theorem indicatorVec_apply {V R : Type*} [DecidableEq V] [Zero R] [One R] (S : Finset V) (i : V) :
    (indicatorVec S : V → R) i = if i ∈ S then 1 else 0 := by
  rfl

/-- Evaluation of `indicatorVec S` at a member of `S`. -/
theorem indicatorVec_of_mem {V R : Type*} [DecidableEq V] [Zero R] [One R] {S : Finset V} {i : V}
    (hi : i ∈ S) : (indicatorVec S : V → R) i = 1 := by
  simp [hi]

/-- Evaluation of `indicatorVec S` at a non-member of `S`. -/
theorem indicatorVec_of_notMem {V R : Type*} [DecidableEq V] [Zero R] [One R] {S : Finset V}
    {i : V} (hi : i ∉ S) : (indicatorVec S : V → R) i = 0 := by
  simp [hi]

/-- The indicator vector of `∅` is identically `0`. -/
@[simp]
theorem indicatorVec_empty {V R : Type*} [DecidableEq V] [Zero R] [One R] :
    (indicatorVec (∅ : Finset V) : V → R) = 0 := by
  ext i
  simp

/-- The indicator vector of `Finset.univ` is identically `1`. -/
@[simp]
theorem indicatorVec_univ {V R : Type*} [Fintype V] [DecidableEq V] [Zero R] [One R] :
    (indicatorVec (Finset.univ : Finset V) : V → R) = fun _ ↦ 1 := by
  ext i
  simp

/-- Evaluating a single monomial `monomial d c` at `indicatorVec S` yields `c` when `d.support ⊆ S`
and `0` otherwise. -/
theorem eval_indicatorVec_monomial {V R : Type*} [DecidableEq V] [CommSemiring R] (S : Finset V)
    (d : V →₀ ℕ) (c : R) :
    MvPolynomial.eval (indicatorVec S) (MvPolynomial.monomial d c) =
      if d.support ⊆ S then c else 0 := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  split_ifs with hsub
  · have hprod : (∏ i ∈ d.support, (indicatorVec S : V → R) i ^ d i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [indicatorVec_of_mem (hsub hi), one_pow]
    rw [hprod, mul_one]
  · obtain ⟨i, hi_supp, hi_not⟩ := Finset.not_subset.mp hsub
    have hpow : (indicatorVec S : V → R) i ^ d i = 0 := by
      rw [indicatorVec_of_notMem hi_not, zero_pow (Finsupp.mem_support_iff.mp hi_supp)]
    rw [Finset.prod_eq_zero hi_supp hpow, mul_zero]

/-- Evaluating a multivariate polynomial `P` at `indicatorVec S` sums `P.coeff d` over all
monomials `d ∈ P.support` with `d.support ⊆ S`. -/
theorem eval_indicatorVec {V R : Type*} [DecidableEq V] [CommSemiring R] (S : Finset V)
    (P : MvPolynomial V R) :
    MvPolynomial.eval (indicatorVec S) P =
      ∑ d ∈ P.support with d.support ⊆ S, P.coeff d := by
  rw [MvPolynomial.eval_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hev := eval_indicatorVec_monomial S d (P.coeff d)
  rw [MvPolynomial.eval_monomial, Finsupp.prod] at hev
  exact hev

end PrincipalSubmatrixAndIndicator

/-! ### 2. Restriction of Vertex-Marked Walk Traces to Principal Submatrices -/

section RestrictionLemma

/-- Specializing the vertex-marked trace $\mathrm{tr}((X M)^k)$ at the indicator vector
`indicatorVec S` (`1 ≤ k`) kills closed walks visiting any vertex outside `S` and recovers the
trace $\mathrm{tr}(M[S]^k)$ of the principal submatrix `principalSubmatrix M S`. -/
theorem eval_indicatorVec_trace_vertexVarMatrix_mul_pow {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (M : Matrix V V R) (S : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.eval (indicatorVec S)
        (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace) =
      ((principalSubmatrix M S) ^ k).trace := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  rw [trace_vertexVarMatrix_mul_pow_finRotate M hk0, MvPolynomial.eval_sum]
  have hmap :
      (∑ w : Fin k → V,
          MvPolynomial.eval (indicatorVec S)
            ((∏ j : Fin k, MvPolynomial.X (w j)) *
              MvPolynomial.C (∏ j : Fin k, M (w j) (w (finRotate k j))))) =
        ∑ w : Fin k → V,
          if ∀ j : Fin k, w j ∈ S then ∏ j : Fin k, M (w j) (w (finRotate k j)) else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_mul, map_prod, MvPolynomial.eval_C]
    simp_rw [MvPolynomial.eval_X]
    split_ifs with hw
    · have hprod : (∏ j : Fin k, (indicatorVec S : V → R) (w j)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ indicatorVec_of_mem (hw j)
      rw [hprod, one_mul]
    · push Not at hw
      obtain ⟨j₀, hj₀⟩ := hw
      have hprod : (∏ j : Fin k, (indicatorVec S : V → R) (w j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (indicatorVec_of_notMem hj₀)
      rw [hprod, zero_mul]
  rw [hmap, ← Finset.sum_filter, principalSubmatrix_def, Matrix.trace_pow_eq_sum_prod _ hk0]
  refine (Finset.sum_bij (fun (w' : Fin k → S) _ ↦ Subtype.val ∘ w') ?_ ?_ ?_ ?_).symm
  · intro w' _
    simp
  · intro w₁ _ w₂ _ heq
    ext j
    exact congrFun heq j
  · intro w hw
    rw [Finset.mem_filter] at hw
    exact ⟨fun j ↦ ⟨w j, hw.2 j⟩, Finset.mem_univ _, rfl⟩
  · intro w' _
    rfl

end RestrictionLemma

/-! ### 3. Boolean Möbius Inversion over Vertex Subsets -/

section BooleanMobius

private lemma sum_powerset_neg_one_pow_card_sub {V R : Type*} [DecidableEq V] [CommRing R]
    (A : Finset V) :
    ∑ U ∈ A.powerset, (-1 : R) ^ (A.card - U.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun U hU hUimg ↦ by
        obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hUimg
        exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a W))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset V)) :=
      fun U₁ hU₁ U₂ hU₂ heq ↦ by
        have ha₁ : a ∉ U₁ := fun h ↦ ha (Finset.mem_powerset.mp hU₁ h)
        have ha₂ : a ∉ U₂ := fun h ↦ ha (Finset.mem_powerset.mp hU₂ h)
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congrArg (·.erase a) heq
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have h1 :
        ∑ U ∈ s.powerset, (-1 : R) ^ ((insert a s).card - U.card) =
          -∑ U ∈ s.powerset, (-1 : R) ^ (s.card - U.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hle : U.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
      rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ', neg_one_mul]
    have h2 :
        ∑ U ∈ s.powerset, (-1 : R) ^ ((insert a s).card - (insert a U).card) =
          ∑ U ∈ s.powerset, (-1 : R) ^ (s.card - U.card) :=
      Finset.sum_congr rfl fun U hU ↦ by
        have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.mp hU h)
        rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haU,
          Nat.succ_sub_succ_eq_sub]
    rw [h1, h2, neg_add_cancel,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_ne_empty a s)]

private lemma sum_single_one_apply_local {V : Type*} [DecidableEq V] (T : Finset V) (j : V) :
    (∑ i ∈ T, Finsupp.single i 1) j = if j ∈ T then 1 else 0 := by
  simp [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

/-- **Boolean Möbius inversion for multilinear coefficients**: if `P : MvPolynomial V R` is
homogeneous of degree `k` and `T : Finset V` has cardinality `k`, then the coefficient of
$\prod_{i \in T} x_i$ in `P` equals $\sum_{S \subseteq T} (-1)^{k - |S|} P(\mathbf{1}_S)$. -/
theorem coeff_prod_X_eq_sum_eval_indicatorVec {V R : Type*} [DecidableEq V] [CommRing R]
    {P : MvPolynomial V R} {k : ℕ} (hP : P.IsHomogeneous k) {T : Finset V} (hT : T.card = k) :
    P.coeff (∑ i ∈ T, Finsupp.single i 1) =
      ∑ S ∈ T.powerset, (-1 : R) ^ (k - S.card) * MvPolynomial.eval (indicatorVec S) P := by
  subst hT
  let d₀ : V →₀ ℕ := ∑ i ∈ T, Finsupp.single i 1
  have hinner :
      ∑ S ∈ T.powerset, (-1 : R) ^ (T.card - S.card) * MvPolynomial.eval (indicatorVec S) P =
        ∑ d ∈ P.support,
          P.coeff d * ∑ S ∈ T.powerset with d.support ⊆ S, (-1 : R) ^ (T.card - S.card) := by
    calc ∑ S ∈ T.powerset, (-1 : R) ^ (T.card - S.card) * MvPolynomial.eval (indicatorVec S) P
        = ∑ S ∈ T.powerset, ∑ d ∈ P.support,
            if d.support ⊆ S then (-1 : R) ^ (T.card - S.card) * P.coeff d else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [eval_indicatorVec, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ d ∈ P.support, ∑ S ∈ T.powerset,
            if d.support ⊆ S then P.coeff d * (-1 : R) ^ (T.card - S.card) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
          split_ifs <;> simp [mul_comm]
      _ = ∑ d ∈ P.support,
            P.coeff d * ∑ S ∈ T.powerset with d.support ⊆ S, (-1 : R) ^ (T.card - S.card) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          split_ifs <;> simp
  rw [hinner]
  have hfiber : ∀ d : V →₀ ℕ,
      ∑ S ∈ T.powerset with d.support ⊆ S, (-1 : R) ^ (T.card - S.card) =
        if d.support = T then 1 else 0 := by
    intro d
    by_cases hsub : d.support ⊆ T
    · have hbij :
          T.powerset.filter (d.support ⊆ ·) =
            (T \ d.support).powerset.image (d.support ∪ ·) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        exact ⟨fun ⟨hST, hdS⟩ ↦ ⟨S \ d.support, Finset.sdiff_subset_sdiff hST fun _ h ↦ h,
            Finset.union_sdiff_of_subset hdS⟩,
          fun ⟨U, hU, h⟩ ↦ h ▸ ⟨Finset.union_subset hsub (hU.trans Finset.sdiff_subset),
            Finset.subset_union_left⟩⟩
      have hinj : Set.InjOn (d.support ∪ ·) ((T \ d.support).powerset : Set (Finset V)) := by
        intro U₁ hU₁ U₂ hU₂ heq
        have hd₁ : Disjoint d.support U₁ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU₁ hx₂)).2 hx₁
        have hd₂ : Disjoint d.support U₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU₂ hx₂)).2 hx₁
        simpa only [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using
          congrArg (· \ d.support) heq
      rw [hbij, Finset.sum_image hinj]
      have hcongr :
          ∑ U ∈ (T \ d.support).powerset, (-1 : R) ^ (T.card - (d.support ∪ U).card) =
            ∑ U ∈ (T \ d.support).powerset, (-1 : R) ^ ((T \ d.support).card - U.card) := by
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        have hdU : Disjoint d.support U := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hx₂)).2 hx₁
        rw [Finset.card_union_of_disjoint hdU, Finset.card_sdiff_of_subset hsub]
        congr 1
        omega
      rw [hcongr, sum_powerset_neg_one_pow_card_sub]
      by_cases heq : d.support = T
      · simp [heq]
      · have hnemp : T \ d.support ≠ ∅ := fun h ↦
          heq (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp h))
        simp [heq, hnemp]
    · have hemp : T.powerset.filter (d.support ⊆ ·) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false]
        exact fun ⟨hST, hdS⟩ ↦ hsub (hdS.trans hST)
      rw [hemp, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ (hsub h.subset).elim]
  have heq_supp : ∀ d ∈ P.support, d.support = T ↔ d = d₀ := by
    intro d hd
    refine ⟨fun hsupp ↦ ?_, fun heq ↦ heq ▸ support_sum_single_one T⟩
    have hdeg : d.degree = T.card := by
      rw [Finsupp.degree_eq_weight_one]
      exact hP (MvPolynomial.mem_support_iff.mp hd)
    have hsum_eq : ∑ _i ∈ T, 1 = ∑ i ∈ T, d i := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, ← hdeg, Finsupp.degree_apply, hsupp]
    have h1 : ∀ i ∈ T, 1 = d i := (Finset.sum_eq_sum_iff_of_le fun i hi ↦
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsupp.symm ▸ hi))).mp hsum_eq
    ext i
    rw [sum_single_one_apply_local]
    by_cases hi : i ∈ T
    · simp [hi, (h1 i hi).symm]
    · simp [hi, Finsupp.notMem_support_iff.mp (by rwa [hsupp] : i ∉ d.support)]
  have hterm :
      ∑ d ∈ P.support,
          P.coeff d * ∑ S ∈ T.powerset with d.support ⊆ S, (-1 : R) ^ (T.card - S.card) =
        ∑ d ∈ P.support, if d = d₀ then P.coeff d else 0 := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hfiber d]
    by_cases hds : d.support = T
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hds h, mul_one,
        ite_eq_left_iff.mpr fun h ↦ absurd ((heq_supp d hd).mp hds) h]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hds h).elim, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ (hds ((heq_supp d hd).mpr h)).elim]
  rw [hterm, Finset.sum_ite_eq']
  split_ifs with hd₀
  · rfl
  · exact MvPolynomial.notMem_support_iff.mp hd₀

/-- Double-sum Boolean Möbius formula for `squarefreeExtract P` when `P` is homogeneous of degree
`k`. -/
theorem squarefreeExtract_eq_double_sum_eval_indicatorVec {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] {P : MvPolynomial V R} {k : ℕ} (hP : P.IsHomogeneous k) :
    squarefreeExtract P =
      ∑ T ∈ (Finset.univ : Finset V).powersetCard k,
        ∑ S ∈ T.powerset, (-1 : R) ^ (k - S.card) * MvPolynomial.eval (indicatorVec S) P := by
  rw [squarefreeExtract_eq_sum_powersetCard hP]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  exact coeff_prod_X_eq_sum_eval_indicatorVec hP (Finset.mem_powersetCard.mp hT).2

/-- Binomial-weighted single-sum Boolean Möbius formula for `squarefreeExtract P` when `P` is
homogeneous of degree `k`, obtained by exchanging summation over `T` and `S`. -/
theorem squarefreeExtract_eq_binomial_sum_eval_indicatorVec {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] {P : MvPolynomial V R} {k : ℕ} (hP : P.IsHomogeneous k) :
    squarefreeExtract P =
      ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
        (-1 : R) ^ (k - S.card) *
          (Nat.choose (Fintype.card V - S.card) (k - S.card) : R) *
          MvPolynomial.eval (indicatorVec S) P := by
  rw [squarefreeExtract_eq_double_sum_eval_indicatorVec hP]
  let F : Finset V → R := fun S ↦ (-1 : R) ^ (k - S.card) * MvPolynomial.eval (indicatorVec S) P
  have hexchange :
      ∑ T ∈ (Finset.univ : Finset V).powersetCard k, ∑ S ∈ T.powerset, F S =
        ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
          ∑ _T ∈ ((Finset.univ : Finset V).powersetCard k).filter (S ⊆ ·), F S := by
    have hsplit : ∀ T ∈ (Finset.univ : Finset V).powersetCard k,
        ∑ S ∈ T.powerset, F S =
          ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
            if S ⊆ T then F S else 0 := fun T hT ↦ by
      have hk : T.card = k := (Finset.mem_powersetCard.mp hT).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact ⟨fun hST ↦ ⟨hk ▸ Finset.card_le_card hST, hST⟩, fun h ↦ h.2⟩
    calc ∑ T ∈ (Finset.univ : Finset V).powersetCard k, ∑ S ∈ T.powerset, F S
        = ∑ T ∈ (Finset.univ : Finset V).powersetCard k,
            ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
              if S ⊆ T then F S else 0 := Finset.sum_congr rfl hsplit
      _ = ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
            ∑ T ∈ (Finset.univ : Finset V).powersetCard k,
              if S ⊆ T then F S else 0 := Finset.sum_comm
      _ = ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
            ∑ _T ∈ ((Finset.univ : Finset V).powersetCard k).filter (S ⊆ ·), F S :=
          Finset.sum_congr rfl fun S _ ↦ (Finset.sum_filter _ _).symm
  rw [hexchange]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSk : S.card ≤ k := (Finset.mem_filter.mp hS).2
  rw [Finset.sum_const, Finset.card_filter_powersetCard_subset S Finset.univ k
    (Finset.subset_univ S) hSk, Finset.card_univ, nsmul_eq_mul]
  dsimp [F]
  ring

end BooleanMobius

/-! ### 4. Principal-Submatrix Inclusion–Exclusion Formulas for $C_k(M)$ and $CWR_k(L)$ -/

section InclusionExclusionTheorem

/-- **Integral double-sum inclusion–exclusion identity**: for any finite simple graph `G`, edge
weights `wg : Sym2 V → R`, and `3 ≤ k`, `(2 * k) * cycleWeightSum G wg k` equals the double sum
over `k`-subsets `T` and subsets `S ⊆ T` of `(-1) ^ (k - S.card) * tr(M[S]^k)`. -/
theorem two_mul_cycleWeightSum_eq_double_sum_trace {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) {k : ℕ}
    (hk : 3 ≤ k) :
    (2 * (k : R)) * cycleWeightSum G wg k =
      ∑ T ∈ (Finset.univ : Finset V).powersetCard k,
        ∑ S ∈ T.powerset,
          (-1 : R) ^ (k - S.card) *
            ((principalSubmatrix (weightedAdjMatrix G wg) S) ^ k).trace := by
  let M := weightedAdjMatrix G wg
  rw [two_mul_cycleWeightSum_eq_squarefreeExtract G wg hk,
    squarefreeExtract_eq_double_sum_eval_indicatorVec
      (isHomogeneous_trace_vertexVarMatrix_mul_pow M k)]
  refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  rw [eval_indicatorVec_trace_vertexVarMatrix_mul_pow M S (by omega)]

/-- **Integral binomial-sum inclusion–exclusion identity**: for any finite simple graph `G`, edge
weights `wg : Sym2 V → R`, and `3 ≤ k`, `(2 * k) * cycleWeightSum G wg k` equals the binomial
alternating sum of `tr(M[S]^k)` over subsets `S` with `S.card ≤ k`. -/
theorem two_mul_cycleWeightSum_eq_binomial_sum_trace {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) {k : ℕ}
    (hk : 3 ≤ k) :
    (2 * (k : R)) * cycleWeightSum G wg k =
      ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
        (-1 : R) ^ (k - S.card) *
          (Nat.choose (Fintype.card V - S.card) (k - S.card) : R) *
          ((principalSubmatrix (weightedAdjMatrix G wg) S) ^ k).trace := by
  let M := weightedAdjMatrix G wg
  rw [two_mul_cycleWeightSum_eq_squarefreeExtract G wg hk,
    squarefreeExtract_eq_binomial_sum_eval_indicatorVec
      (isHomogeneous_trace_vertexVarMatrix_mul_pow M k)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [eval_indicatorVec_trace_vertexVarMatrix_mul_pow M S (by omega)]

private lemma one_div_two_mul_smul_two_mul {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (hk : 1 ≤ k) (x : R) :
    (1 / (2 * (k : ℚ)) : ℚ) • ((2 * (k : R)) * x) = x := by
  have hsmul : (2 * (k : R)) * x = (2 * (k : ℚ) : ℚ) • x := by
    rw [Algebra.smul_def, map_mul, map_ofNat, map_natCast]
  have hk0 : (2 * (k : ℚ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [hsmul, smul_smul, one_div_mul_cancel hk0, one_smul]

/-- **Exact $\frac{1}{2 k}$ double-sum inclusion–exclusion formula** over any $\mathbb{Q}$-algebra
`R` for `3 ≤ k`. -/
theorem cycleWeightSum_eq_div_double_sum_trace {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R)
    {k : ℕ} (hk : 3 ≤ k) :
    cycleWeightSum G wg k =
      (1 / (2 * (k : ℚ)) : ℚ) •
        ∑ T ∈ (Finset.univ : Finset V).powersetCard k,
          ∑ S ∈ T.powerset,
            (-1 : R) ^ (k - S.card) *
              ((principalSubmatrix (weightedAdjMatrix G wg) S) ^ k).trace := by
  rw [← two_mul_cycleWeightSum_eq_double_sum_trace G wg hk,
    one_div_two_mul_smul_two_mul (by omega)]

/-- **Exact $\frac{1}{2 k}$ binomial-sum inclusion–exclusion formula** over any $\mathbb{Q}$-algebra
`R` for `3 ≤ k`. -/
theorem cycleWeightSum_eq_div_binomial_sum_trace {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R)
    {k : ℕ} (hk : 3 ≤ k) :
    cycleWeightSum G wg k =
      (1 / (2 * (k : ℚ)) : ℚ) •
        ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
          (-1 : R) ^ (k - S.card) *
            (Nat.choose (Fintype.card V - S.card) (k - S.card) : R) *
            ((principalSubmatrix (weightedAdjMatrix G wg) S) ^ k).trace := by
  rw [← two_mul_cycleWeightSum_eq_binomial_sum_trace G wg hk,
    one_div_two_mul_smul_two_mul (by omega)]

/-- Unweighted specialization of `two_mul_cycleWeightSum_eq_double_sum_trace` to `G.cycleCount k`.
-/
theorem two_mul_cycleCount_eq_double_sum_trace {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) :
    (2 * (k : R)) * (G.cycleCount k : R) =
      ∑ T ∈ (Finset.univ : Finset V).powersetCard k,
        ∑ S ∈ T.powerset,
          (-1 : R) ^ (k - S.card) * ((principalSubmatrix (G.adjMatrix R) S) ^ k).trace := by
  simpa only [cycleWeightSum_one, weightedAdjMatrix_one_eq_adjMatrix] using
    two_mul_cycleWeightSum_eq_double_sum_trace G (1 : Sym2 V → R) hk

/-- Unweighted specialization of `two_mul_cycleWeightSum_eq_binomial_sum_trace` to `G.cycleCount k`.
-/
theorem two_mul_cycleCount_eq_binomial_sum_trace {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) :
    (2 * (k : R)) * (G.cycleCount k : R) =
      ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
        (-1 : R) ^ (k - S.card) *
          (Nat.choose (Fintype.card V - S.card) (k - S.card) : R) *
          ((principalSubmatrix (G.adjMatrix R) S) ^ k).trace := by
  simpa only [cycleWeightSum_one, weightedAdjMatrix_one_eq_adjMatrix] using
    two_mul_cycleWeightSum_eq_binomial_sum_trace G (1 : Sym2 V → R) hk

/-- Integral double-sum principal-submatrix inclusion–exclusion formula for `(2 * k) • cwr L k` in
$\mathbb{Z}[w, r] \times \mathbb{Z}[w, r]$ (`3 ≤ k`). -/
theorem cwr_eq_double_sum_inclExcl_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 3 ≤ k) :
    (2 * k) • cwr L k =
      (∑ T ∈ (Finset.univ : Finset (D.toPDCode.BlackFace hAlt)).powersetCard k,
          ∑ S ∈ T.powerset,
            (-1 : MvPolynomial (Fin 2) ℤ) ^ (k - S.card) *
              ((principalSubmatrix (D.blackWeightedAdjMatrix hAlt) S) ^ k).trace,
        ∑ T ∈ (Finset.univ : Finset (D.toPDCode.WhiteFace hAlt)).powersetCard k,
          ∑ S ∈ T.powerset,
            (-1 : MvPolynomial (Fin 2) ℤ) ^ (k - S.card) *
              ((principalSubmatrix (D.whiteWeightedAdjMatrix hAlt) S) ^ k).trace) := by
  rw [cwr_def, Prod.smul_mk, cbLink_eq_cbPoly_of_presents hDL hAlt k,
    cwLink_eq_cwPoly_of_presents hDL hAlt k, cbPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega),
    cwPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega), nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, blackWeightedAdjMatrix_eq_weightedAdjMatrix,
    whiteWeightedAdjMatrix_eq_weightedAdjMatrix,
    two_mul_cycleWeightSum_eq_double_sum_trace _ _ hk,
    two_mul_cycleWeightSum_eq_double_sum_trace _ _ hk]

/-- Integral binomial-sum principal-submatrix inclusion–exclusion formula for `(2 * k) • cwr L k`
in $\mathbb{Z}[w, r] \times \mathbb{Z}[w, r]$ (`3 ≤ k`). -/
theorem cwr_eq_inclExcl_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : 3 ≤ k) :
    (2 * k) • cwr L k =
      (∑ S ∈ (Finset.univ : Finset (D.toPDCode.BlackFace hAlt)).powerset.filter
          (fun S ↦ S.card ≤ k),
          (-1 : MvPolynomial (Fin 2) ℤ) ^ (k - S.card) *
            (Nat.choose (Fintype.card (D.toPDCode.BlackFace hAlt) - S.card) (k - S.card) :
              MvPolynomial (Fin 2) ℤ) *
            ((principalSubmatrix (D.blackWeightedAdjMatrix hAlt) S) ^ k).trace,
        ∑ S ∈ (Finset.univ : Finset (D.toPDCode.WhiteFace hAlt)).powerset.filter
          (fun S ↦ S.card ≤ k),
          (-1 : MvPolynomial (Fin 2) ℤ) ^ (k - S.card) *
            (Nat.choose (Fintype.card (D.toPDCode.WhiteFace hAlt) - S.card) (k - S.card) :
              MvPolynomial (Fin 2) ℤ) *
            ((principalSubmatrix (D.whiteWeightedAdjMatrix hAlt) S) ^ k).trace) := by
  rw [cwr_def, Prod.smul_mk, cbLink_eq_cbPoly_of_presents hDL hAlt k,
    cwLink_eq_cwPoly_of_presents hDL hAlt k, cbPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega),
    cwPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega), nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, blackWeightedAdjMatrix_eq_weightedAdjMatrix,
    whiteWeightedAdjMatrix_eq_weightedAdjMatrix,
    two_mul_cycleWeightSum_eq_binomial_sum_trace _ _ hk,
    two_mul_cycleWeightSum_eq_binomial_sum_trace _ _ hk]

/-- Exact rational double-sum principal-submatrix inclusion–exclusion formula for `cwrRat L k` in
$\mathbb{Q}[w, r] \times \mathbb{Q}[w, r]$ (`3 ≤ k`). -/
theorem cwrRat_eq_double_sum_inclExcl_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 3 ≤ k) :
    cwrRat L k =
      ((1 / (2 * (k : ℚ)) : ℚ) • polyIntToRat
          (∑ T ∈ (Finset.univ : Finset (D.toPDCode.BlackFace hAlt)).powersetCard k,
            ∑ S ∈ T.powerset,
              (-1 : MvPolynomial (Fin 2) ℤ) ^ (k - S.card) *
                ((principalSubmatrix (D.blackWeightedAdjMatrix hAlt) S) ^ k).trace),
        (1 / (2 * (k : ℚ)) : ℚ) • polyIntToRat
          (∑ T ∈ (Finset.univ : Finset (D.toPDCode.WhiteFace hAlt)).powersetCard k,
            ∑ S ∈ T.powerset,
              (-1 : MvPolynomial (Fin 2) ℤ) ^ (k - S.card) *
                ((principalSubmatrix (D.whiteWeightedAdjMatrix hAlt) S) ^ k).trace)) := by
  have h := cwr_eq_double_sum_inclExcl_of_presents hDL hAlt hk
  rw [cwr_def, Prod.smul_mk, Prod.mk.injEq] at h
  rw [cwrRat_def, cbLinkRat_def, cwLinkRat_def]
  have hsmul : ∀ p : MvPolynomial (Fin 2) ℤ,
      (1 / (2 * (k : ℚ)) : ℚ) • polyIntToRat ((2 * k) • p) = polyIntToRat p := fun p ↦ by
    rw [nsmul_eq_mul, map_mul, Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat, map_natCast,
      one_div_two_mul_smul_two_mul (by omega)]
  rw [← h.1, ← h.2, hsmul, hsmul]

/-- Exact rational binomial-sum principal-submatrix inclusion–exclusion formula for `cwrRat L k` in
$\mathbb{Q}[w, r] \times \mathbb{Q}[w, r]$ (`3 ≤ k`). -/
theorem cwrRat_eq_inclExcl_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : 3 ≤ k) :
    cwrRat L k =
      ((1 / (2 * (k : ℚ)) : ℚ) • polyIntToRat
          (∑ S ∈ (Finset.univ : Finset (D.toPDCode.BlackFace hAlt)).powerset.filter
              (fun S ↦ S.card ≤ k),
            (-1 : MvPolynomial (Fin 2) ℤ) ^ (k - S.card) *
              (Nat.choose (Fintype.card (D.toPDCode.BlackFace hAlt) - S.card) (k - S.card) :
                MvPolynomial (Fin 2) ℤ) *
              ((principalSubmatrix (D.blackWeightedAdjMatrix hAlt) S) ^ k).trace),
        (1 / (2 * (k : ℚ)) : ℚ) • polyIntToRat
          (∑ S ∈ (Finset.univ : Finset (D.toPDCode.WhiteFace hAlt)).powerset.filter
              (fun S ↦ S.card ≤ k),
            (-1 : MvPolynomial (Fin 2) ℤ) ^ (k - S.card) *
              (Nat.choose (Fintype.card (D.toPDCode.WhiteFace hAlt) - S.card) (k - S.card) :
                MvPolynomial (Fin 2) ℤ) *
              ((principalSubmatrix (D.whiteWeightedAdjMatrix hAlt) S) ^ k).trace)) := by
  have h := cwr_eq_inclExcl_of_presents hDL hAlt hk
  rw [cwr_def, Prod.smul_mk, Prod.mk.injEq] at h
  rw [cwrRat_def, cbLinkRat_def, cwLinkRat_def]
  have hsmul : ∀ p : MvPolynomial (Fin 2) ℤ,
      (1 / (2 * (k : ℚ)) : ℚ) • polyIntToRat ((2 * k) • p) = polyIntToRat p := fun p ↦ by
    rw [nsmul_eq_mul, map_mul, Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat, map_natCast,
      one_div_two_mul_smul_two_mul (by omega)]
  rw [← h.1, ← h.2, hsmul, hsmul]

/-- Mapped-matrix rational binomial-sum form of `cwrRat_eq_inclExcl_of_presents` over
$\mathbb{Q}[w, r]$ (`3 ≤ k`). -/
theorem cwrRat_eq_inclExcl_map_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) {k : ℕ}
    (hk : 3 ≤ k) :
    cwrRat L k =
      ((1 / (2 * (k : ℚ)) : ℚ) •
          ∑ S ∈ (Finset.univ : Finset (D.toPDCode.BlackFace hAlt)).powerset.filter
              (fun S ↦ S.card ≤ k),
            (-1 : MvPolynomial (Fin 2) ℚ) ^ (k - S.card) *
              (Nat.choose (Fintype.card (D.toPDCode.BlackFace hAlt) - S.card) (k - S.card) :
                MvPolynomial (Fin 2) ℚ) *
              ((principalSubmatrix ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat) S) ^ k).trace,
        (1 / (2 * (k : ℚ)) : ℚ) •
          ∑ S ∈ (Finset.univ : Finset (D.toPDCode.WhiteFace hAlt)).powerset.filter
              (fun S ↦ S.card ≤ k),
            (-1 : MvPolynomial (Fin 2) ℚ) ^ (k - S.card) *
              (Nat.choose (Fintype.card (D.toPDCode.WhiteFace hAlt) - S.card) (k - S.card) :
                MvPolynomial (Fin 2) ℚ) *
              ((principalSubmatrix
                ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat) S) ^ k).trace) := by
  have hB :
      (D.blackWeightedAdjMatrix hAlt).map polyIntToRat =
        weightedAdjMatrix (D.toPDCode.blackTaitGraph hAlt)
          (polyIntToRat ∘ D.blackEdgeWeight hAlt) := by
    rw [blackWeightedAdjMatrix_eq_weightedAdjMatrix,
      weightedAdjMatrix_map _ _ polyIntToRat (map_zero polyIntToRat)]
  have hW :
      (D.whiteWeightedAdjMatrix hAlt).map polyIntToRat =
        weightedAdjMatrix (D.toPDCode.whiteTaitGraph hAlt)
          (polyIntToRat ∘ D.whiteEdgeWeight hAlt) := by
    rw [whiteWeightedAdjMatrix_eq_weightedAdjMatrix,
      weightedAdjMatrix_map _ _ polyIntToRat (map_zero polyIntToRat)]
  rw [cwrRat_def, cbLinkRat_eq_of_presents hDL hAlt k, cwLinkRat_eq_of_presents hDL hAlt k,
    cbPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega),
    cwPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega),
    map_cycleWeightSum, map_cycleWeightSum, hB, hW,
    cycleWeightSum_eq_div_binomial_sum_trace _ _ hk,
    cycleWeightSum_eq_div_binomial_sum_trace _ _ hk]

end InclusionExclusionTheorem

/-! ### 5. Principal-Submatrix Log-Determinant Inclusion–Exclusion Formulas -/

section LogDetInclusionExclusion

/-- Over any commutative ring `R`, the polynomial determinant $\det(I - t M[S])$ equals the
reverse characteristic polynomial `(principalSubmatrix M S).charpolyRev`. -/
theorem det_one_sub_X_smul_principalSubmatrix {V R : Type*} [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (S : Finset V) :
    ((1 : Matrix S S (Polynomial R)) -
        (Polynomial.X : Polynomial R) • (principalSubmatrix M S).map Polynomial.C).det =
      (principalSubmatrix M S).charpolyRev :=
  Matrix.det_one_sub_X_smul_map_C (principalSubmatrix M S)

/-- For `1 ≤ k` and any `S : Finset V`, the `k`-th coefficient of
$-\log\det(I - t M[S])$ in `PowerSeries R` equals $\frac{1}{k} \mathrm{tr}(M[S]^k)$. -/
theorem coeff_neg_logOf_charpolyRev_principalSubmatrix {V R : Type*} [DecidableEq V] [CommRing R]
    [Algebra ℚ R] (M : Matrix V V R) (S : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k
        (-PowerSeries.logOf (((principalSubmatrix M S).charpolyRev : Polynomial R) :
          PowerSeries R)) =
      algebraMap ℚ R (1 / k) * ((principalSubmatrix M S) ^ k).trace := by
  rw [principalSubmatrix_def]
  exact Matrix.coeff_neg_logOf_charpolyRev_submatrix M S hk

/-- Cleared-denominator form of `coeff_neg_logOf_charpolyRev_principalSubmatrix` for `1 ≤ k`. -/
theorem nat_mul_coeff_neg_logOf_charpolyRev_principalSubmatrix {V R : Type*} [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (M : Matrix V V R) (S : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    (k : R) * PowerSeries.coeff k
        (-PowerSeries.logOf (((principalSubmatrix M S).charpolyRev : Polynomial R) :
          PowerSeries R)) =
      ((principalSubmatrix M S) ^ k).trace := by
  rw [principalSubmatrix_def]
  exact Matrix.nat_mul_coeff_neg_logOf_charpolyRev_submatrix M S hk

/-- **Principal-submatrix log-determinant formula for $2 C_k(M)$**: over any $\mathbb{Q}$-algebra
`R` and for `3 ≤ k`, `2 * cycleWeightSum G wg k` equals the binomial alternating sum of
$[t^k](-\log\det(I - t M[S]))$ over subsets `S` with `S.card ≤ k`. -/
theorem two_mul_cycleWeightSum_eq_binomial_sum_logDet {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R)
    {k : ℕ} (hk : 3 ≤ k) :
    2 * cycleWeightSum G wg k =
      ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
        (-1 : R) ^ (k - S.card) *
          (Nat.choose (Fintype.card V - S.card) (k - S.card) : R) *
          PowerSeries.coeff k
            (-PowerSeries.logOf
              (((principalSubmatrix (weightedAdjMatrix G wg) S).charpolyRev : Polynomial R) :
                PowerSeries R)) := by
  have hrhs :
      (∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
          (-1 : R) ^ (k - S.card) *
            (Nat.choose (Fintype.card V - S.card) (k - S.card) : R) *
            PowerSeries.coeff k
              (-PowerSeries.logOf
                (((principalSubmatrix (weightedAdjMatrix G wg) S).charpolyRev : Polynomial R) :
                  PowerSeries R))) =
        algebraMap ℚ R (1 / k) *
          ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
            (-1 : R) ^ (k - S.card) *
              (Nat.choose (Fintype.card V - S.card) (k - S.card) : R) *
              ((principalSubmatrix (weightedAdjMatrix G wg) S) ^ k).trace := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [coeff_neg_logOf_charpolyRev_principalSubmatrix _ S (by omega)]
    ring
  rw [hrhs, ← two_mul_cycleWeightSum_eq_binomial_sum_trace G wg hk]
  have hkR : (k : R) = algebraMap ℚ R (k : ℚ) := by simp
  have hkQ : (1 / (k : ℚ)) * (k : ℚ) = 1 :=
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
  calc 2 * cycleWeightSum G wg k
      = 2 * ((algebraMap ℚ R (1 / (k : ℚ)) * (k : R)) * cycleWeightSum G wg k) := by
          rw [hkR, ← map_mul, hkQ, map_one, one_mul]
    _ = algebraMap ℚ R (1 / (k : ℚ)) * ((2 * (k : R)) * cycleWeightSum G wg k) := by ring

/-- **Principal-submatrix log-determinant inclusion–exclusion formula**: over any
$\mathbb{Q}$-algebra `R` and for `3 ≤ k`, $C_k(M)$ equals $\frac{1}{2}$ times the binomial
alternating sum of $[t^k](-\log\det(I - t M[S]))$ over subsets `S` with `S.card ≤ k`. -/
theorem cycleWeightSum_eq_half_binomial_sum_logDet {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R)
    {k : ℕ} (hk : 3 ≤ k) :
    cycleWeightSum G wg k =
      (1 / 2 : ℚ) •
        ∑ S ∈ (Finset.univ : Finset V).powerset.filter (fun S ↦ S.card ≤ k),
          (-1 : R) ^ (k - S.card) *
            (Nat.choose (Fintype.card V - S.card) (k - S.card) : R) *
            PowerSeries.coeff k
              (-PowerSeries.logOf
                (((principalSubmatrix (weightedAdjMatrix G wg) S).charpolyRev : Polynomial R) :
                  PowerSeries R)) := by
  rw [← two_mul_cycleWeightSum_eq_binomial_sum_logDet G wg hk]
  have h2 : (2 : R) * cycleWeightSum G wg k = (2 : ℚ) • cycleWeightSum G wg k := by
    rw [Algebra.smul_def, map_ofNat]
  rw [h2, smul_smul]
  norm_num

/-- Link-level log-determinant inclusion–exclusion formula for `cbLinkRat L k` (`3 ≤ k`). -/
theorem cbLinkRat_eq_half_binomial_sum_logDet_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 3 ≤ k) :
    cbLinkRat L k =
      (1 / 2 : ℚ) •
        ∑ S ∈ (Finset.univ : Finset (D.toPDCode.BlackFace hAlt)).powerset.filter
            (fun S ↦ S.card ≤ k),
          (-1 : MvPolynomial (Fin 2) ℚ) ^ (k - S.card) *
            (Nat.choose (Fintype.card (D.toPDCode.BlackFace hAlt) - S.card) (k - S.card) :
              MvPolynomial (Fin 2) ℚ) *
            PowerSeries.coeff k
              (-PowerSeries.logOf
                (((principalSubmatrix
                      ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat) S).charpolyRev :
                    Polynomial (MvPolynomial (Fin 2) ℚ)) :
                  PowerSeries (MvPolynomial (Fin 2) ℚ))) := by
  have hmat :
      (D.blackWeightedAdjMatrix hAlt).map polyIntToRat =
        weightedAdjMatrix (D.toPDCode.blackTaitGraph hAlt)
          (polyIntToRat ∘ D.blackEdgeWeight hAlt) := by
    rw [blackWeightedAdjMatrix_eq_weightedAdjMatrix,
      weightedAdjMatrix_map _ _ polyIntToRat (map_zero polyIntToRat)]
  rw [cbLinkRat_eq_of_presents hDL hAlt k, cbPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega),
    map_cycleWeightSum, hmat, cycleWeightSum_eq_half_binomial_sum_logDet _ _ hk]

/-- Link-level log-determinant inclusion–exclusion formula for `cwLinkRat L k` (`3 ≤ k`). -/
theorem cwLinkRat_eq_half_binomial_sum_logDet_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 3 ≤ k) :
    cwLinkRat L k =
      (1 / 2 : ℚ) •
        ∑ S ∈ (Finset.univ : Finset (D.toPDCode.WhiteFace hAlt)).powerset.filter
            (fun S ↦ S.card ≤ k),
          (-1 : MvPolynomial (Fin 2) ℚ) ^ (k - S.card) *
            (Nat.choose (Fintype.card (D.toPDCode.WhiteFace hAlt) - S.card) (k - S.card) :
              MvPolynomial (Fin 2) ℚ) *
            PowerSeries.coeff k
              (-PowerSeries.logOf
                (((principalSubmatrix
                      ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat) S).charpolyRev :
                    Polynomial (MvPolynomial (Fin 2) ℚ)) :
                  PowerSeries (MvPolynomial (Fin 2) ℚ))) := by
  have hmat :
      (D.whiteWeightedAdjMatrix hAlt).map polyIntToRat =
        weightedAdjMatrix (D.toPDCode.whiteTaitGraph hAlt)
          (polyIntToRat ∘ D.whiteEdgeWeight hAlt) := by
    rw [whiteWeightedAdjMatrix_eq_weightedAdjMatrix,
      weightedAdjMatrix_map _ _ polyIntToRat (map_zero polyIntToRat)]
  rw [cwLinkRat_eq_of_presents hDL hAlt k, cwPoly_eq_cycleWeightSum_of_two_lt D hAlt (by omega),
    map_cycleWeightSum, hmat, cycleWeightSum_eq_half_binomial_sum_logDet _ _ hk]

/-- Link-level log-determinant inclusion–exclusion formula for `cwrRat L k` (`3 ≤ k`). -/
theorem cwrRat_eq_half_binomial_sum_logDet_of_presents {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {k : ℕ} (hk : 3 ≤ k) :
    cwrRat L k =
      ((1 / 2 : ℚ) •
          ∑ S ∈ (Finset.univ : Finset (D.toPDCode.BlackFace hAlt)).powerset.filter
              (fun S ↦ S.card ≤ k),
            (-1 : MvPolynomial (Fin 2) ℚ) ^ (k - S.card) *
              (Nat.choose (Fintype.card (D.toPDCode.BlackFace hAlt) - S.card) (k - S.card) :
                MvPolynomial (Fin 2) ℚ) *
              PowerSeries.coeff k
                (-PowerSeries.logOf
                  (((principalSubmatrix
                        ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat) S).charpolyRev :
                      Polynomial (MvPolynomial (Fin 2) ℚ)) :
                    PowerSeries (MvPolynomial (Fin 2) ℚ))),
        (1 / 2 : ℚ) •
          ∑ S ∈ (Finset.univ : Finset (D.toPDCode.WhiteFace hAlt)).powerset.filter
              (fun S ↦ S.card ≤ k),
            (-1 : MvPolynomial (Fin 2) ℚ) ^ (k - S.card) *
              (Nat.choose (Fintype.card (D.toPDCode.WhiteFace hAlt) - S.card) (k - S.card) :
                MvPolynomial (Fin 2) ℚ) *
              PowerSeries.coeff k
                (-PowerSeries.logOf
                  (((principalSubmatrix
                        ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat) S).charpolyRev :
                      Polynomial (MvPolynomial (Fin 2) ℚ)) :
                    PowerSeries (MvPolynomial (Fin 2) ℚ)))) := by
  rw [cwrRat_def, cbLinkRat_eq_half_binomial_sum_logDet_of_presents hDL hAlt hk,
    cwLinkRat_eq_half_binomial_sum_logDet_of_presents hDL hAlt hk]

end LogDetInclusionExclusion

/-! ### 6. Inner Subset Alternating Sum $\gamma(T)$ and Induced Hamiltonian Cycles -/

section HamiltonianRemark

/-- The inner subset alternating trace sum
$\gamma(T) = \sum_{S \subseteq T} (-1)^{k - |S|} \mathrm{tr}(M[S]^k)$ on `T : Finset V`. -/
def subsetTraceAltSum {V R : Type*} [DecidableEq V] [CommRing R] (M : Matrix V V R)
    (T : Finset V) (k : ℕ) : R :=
  ∑ S ∈ T.powerset, (-1 : R) ^ (k - S.card) * ((principalSubmatrix M S) ^ k).trace

/-- Definitional formula for `subsetTraceAltSum`. -/
theorem subsetTraceAltSum_def {V R : Type*} [DecidableEq V] [CommRing R] (M : Matrix V V R)
    (T : Finset V) (k : ℕ) :
    subsetTraceAltSum M T k =
      ∑ S ∈ T.powerset, (-1 : R) ^ (k - S.card) * ((principalSubmatrix M S) ^ k).trace := by
  rfl

/-- Rewriting the outer $k$-subset sum for `(2 * k) * cycleWeightSum G wg k` (`3 ≤ k`) in terms of
`subsetTraceAltSum`. -/
theorem two_mul_cycleWeightSum_eq_sum_subsetTraceAltSum {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) {k : ℕ}
    (hk : 3 ≤ k) :
    (2 * (k : R)) * cycleWeightSum G wg k =
      ∑ T ∈ (Finset.univ : Finset V).powersetCard k,
        subsetTraceAltSum (weightedAdjMatrix G wg) T k :=
  two_mul_cycleWeightSum_eq_double_sum_trace G wg hk

/-- For `1 ≤ k` and a `k`-element vertex subset `T`, `subsetTraceAltSum M T k` equals the
coefficient of $\prod_{i \in T} x_i$ in $\mathrm{tr}((X M)^k)$, i.e., the total weight of closed
`k`-walks visiting all `k` vertices of `T`. -/
theorem coeff_prod_X_trace_eq_subsetTraceAltSum {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) {k : ℕ} (hk : 1 ≤ k) {T : Finset V} (hT : T.card = k) :
    (((vertexVarMatrix V R * M.map MvPolynomial.C) ^ k).trace).coeff
        (∑ i ∈ T, Finsupp.single i 1) =
      subsetTraceAltSum M T k := by
  rw [coeff_prod_X_eq_sum_eval_indicatorVec (isHomogeneous_trace_vertexVarMatrix_mul_pow M k) hT,
    subsetTraceAltSum_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [eval_indicatorVec_trace_vertexVarMatrix_mul_pow M S hk]

private lemma trace_submatrix_equiv_pow {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [CommSemiring R] (e : α ≃ β) (B : Matrix β β R) (k : ℕ) :
    ((B.submatrix e e) ^ k).trace = (B ^ k).trace := by
  have hpow : (B.submatrix e e) ^ k = (B ^ k).submatrix e e := by
    induction k with
    | zero =>
      ext i j
      simp [Matrix.one_apply, e.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, Matrix.submatrix_mul_equiv]
  rw [hpow, Matrix.trace, Matrix.trace]
  exact e.sum_comp fun j ↦ (B ^ k) j j

/-- **Hamiltonian-cycle interpretation of $\gamma(T)$**: for `M = weightedAdjMatrix G wg`, `3 ≤ k`,
and any `k`-element vertex subset `T : Finset V`, `subsetTraceAltSum M T k` equals `2 * k` times
the total weight of Hamiltonian cycles (simple `k`-cycles) of the induced subgraph
`G.induce (T : Set V)`. -/
theorem subsetTraceAltSum_weightedAdjMatrix {V R : Type*} [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) {k : ℕ} (hk : 3 ≤ k)
    {T : Finset V} (hT : T.card = k) :
    subsetTraceAltSum (weightedAdjMatrix G wg) T k =
      (2 * (k : R)) *
        cycleWeightSum (G.induce (T : Set V)) (fun e ↦ wg (Sym2.map Subtype.val e)) k := by
  have hmain :=
    two_mul_cycleWeightSum_eq_double_sum_trace
      (G.induce (T : Set V)) (fun e ↦ wg (Sym2.map Subtype.val e)) hk
  have huniv : (Finset.univ : Finset (T : Set V)).powersetCard k = {Finset.univ} := by
    ext U
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hU ↦ Finset.eq_of_subset_of_card_le (Finset.subset_univ U) ?_, fun hU ↦ ?_⟩
    · simp [hT, hU]
    · simp [hT, hU]
  rw [huniv, Finset.sum_singleton] at hmain
  rw [hmain, subsetTraceAltSum_def]
  let emb : T ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine (Finset.sum_bij (fun (S' : Finset T) _ ↦ S'.map emb) ?_ ?_ ?_ ?_).symm
  · intro S' _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  · intro S₁ _ S₂ _ heq
    exact Finset.map_injective emb heq
  · intro S hS
    have hST : S ⊆ T := Finset.mem_powerset.mp hS
    refine ⟨Finset.univ.filter (fun x : T ↦ x.1 ∈ S),
      Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, hv⟩ ↦ hv ▸ hx, fun hv ↦ ⟨⟨v, hST hv⟩, hv, rfl⟩⟩
  · intro S' _
    rw [Finset.card_map, ← principalSubmatrix_weightedAdjMatrix G wg T]
    congr 1
    let e : S' ≃ S'.map emb :=
      ⟨fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩,
        fun y ↦ ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩,
        fun x ↦ Subtype.ext (Subtype.ext
          ((Finset.mem_map (f := emb)).mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2),
        fun y ↦ Subtype.ext ((Finset.mem_map (f := emb)).mp y.2).choose_spec.2⟩
    have hsub :
        principalSubmatrix (principalSubmatrix (weightedAdjMatrix G wg) T) S' =
          (principalSubmatrix (weightedAdjMatrix G wg) (S'.map emb)).submatrix e e := by
      ext i j
      rfl
    rw [hsub, trace_submatrix_equiv_pow]

/-- Exact $\frac{1}{2 k}$ $\mathbb{Q}$-algebra form of `subsetTraceAltSum_weightedAdjMatrix`. -/
theorem cycleWeightSum_induce_eq_div_subsetTraceAltSum {V R : Type*} [DecidableEq V] [CommRing R]
    [Algebra ℚ R] (G : SimpleGraph V) [DecidableRel G.Adj] (wg : Sym2 V → R) {k : ℕ}
    (hk : 3 ≤ k) {T : Finset V} (hT : T.card = k) :
    cycleWeightSum (G.induce (T : Set V)) (fun e ↦ wg (Sym2.map Subtype.val e)) k =
      (1 / (2 * (k : ℚ)) : ℚ) • subsetTraceAltSum (weightedAdjMatrix G wg) T k := by
  rw [subsetTraceAltSum_weightedAdjMatrix G wg hk hT, one_div_two_mul_smul_two_mul (by omega)]

/-- Unweighted Hamiltonian-cycle count specialization of `subsetTraceAltSum_weightedAdjMatrix`:
for `3 ≤ k` and `T.card = k`, `subsetTraceAltSum (G.adjMatrix R) T k` equals `2 * k` times the
number of Hamiltonian cycles `(G.induce (T : Set V)).cycleCount k` on `T`. -/
theorem subsetTraceAltSum_adjMatrix {V R : Type*} [DecidableEq V] [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {T : Finset V} (hT : T.card = k) :
    subsetTraceAltSum (G.adjMatrix R) T k =
      (2 * (k : R)) * ((G.induce (T : Set V)).cycleCount k : R) := by
  simpa only [weightedAdjMatrix_one_eq_adjMatrix, Pi.one_apply, cycleWeightSum_const_one] using
    subsetTraceAltSum_weightedAdjMatrix G (1 : Sym2 V → R) hk hT

/-- Concrete witness on $K_3 = \mathrm{completeGraph}(\mathrm{Fin}\ 3)$: the inner subset
alternating sum $\gamma(\{0, 1, 2\})$ at $k = 3$ equals $6 = 2 \cdot 3 \cdot 1$. -/
theorem subsetTraceAltSum_completeGraph_fin_three :
    subsetTraceAltSum ((SimpleGraph.completeGraph (Fin 3)).adjMatrix ℤ) Finset.univ 3 = 6 := by
  rw [subsetTraceAltSum_adjMatrix (SimpleGraph.completeGraph (Fin 3)) (by omega : 3 ≤ 3)
    (by simp : (Finset.univ : Finset (Fin 3)).card = 3)]
  have hiso :
      (SimpleGraph.completeGraph (Fin 3)).induce ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) ≃g
        SimpleGraph.completeGraph (Fin 3) :=
    { toEquiv :=
        ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
      map_rel_iff' := by intro _ _; rfl }
  have hcnt :
      ((SimpleGraph.completeGraph (Fin 3)).induce
          ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))).cycleCount 3 = 1 := by
    have h1 := cycleWeightSum_iso hiso 3 (1 : Sym2 _ → ℤ) (1 : Sym2 (Fin 3) → ℤ) (fun _ ↦ rfl)
    rw [cycleWeightSum_one, cycleWeightSum_one,
      SimpleGraph.cycleCount_three_completeGraph_fin_three] at h1
    exact Int.ofNat.inj h1.symm
  rw [hcnt]
  norm_num

/-- Concrete link-level witness on `trefoilLink` ($K3a1$): both the principal-submatrix trace
inclusion–exclusion formula and the principal-submatrix log-determinant formula evaluate
$CWR_3(K3a1)$ to $(w^3, 0)$. -/
theorem trefoil_inclExcl_three_witness :
    let D := rightHandedTrefoilPDCode
    let hAlt := isReducedAlternatingLinkDiagram_rightHandedTrefoil.isAlternating
    (2 * 3) • cwr trefoilLink 3 = (6 * KnotTheory.cwrW ^ 3, 0) ∧
      cwrRat trefoilLink 3 = ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3, 0) ∧
      ((1 / 2 : ℚ) •
          ∑ S ∈ (Finset.univ : Finset (D.toPDCode.BlackFace hAlt)).powerset.filter
              (fun S ↦ S.card ≤ 3),
            (-1 : MvPolynomial (Fin 2) ℚ) ^ (3 - S.card) *
              (Nat.choose (Fintype.card (D.toPDCode.BlackFace hAlt) - S.card) (3 - S.card) :
                MvPolynomial (Fin 2) ℚ) *
              PowerSeries.coeff 3
                (-PowerSeries.logOf
                  (((principalSubmatrix
                        ((D.blackWeightedAdjMatrix hAlt).map polyIntToRat) S).charpolyRev :
                      Polynomial (MvPolynomial (Fin 2) ℚ)) :
                    PowerSeries (MvPolynomial (Fin 2) ℚ))),
        (1 / 2 : ℚ) •
          ∑ S ∈ (Finset.univ : Finset (D.toPDCode.WhiteFace hAlt)).powerset.filter
              (fun S ↦ S.card ≤ 3),
            (-1 : MvPolynomial (Fin 2) ℚ) ^ (3 - S.card) *
              (Nat.choose (Fintype.card (D.toPDCode.WhiteFace hAlt) - S.card) (3 - S.card) :
                MvPolynomial (Fin 2) ℚ) *
              PowerSeries.coeff 3
                (-PowerSeries.logOf
                  (((principalSubmatrix
                        ((D.whiteWeightedAdjMatrix hAlt).map polyIntToRat) S).charpolyRev :
                      Polynomial (MvPolynomial (Fin 2) ℚ)) :
                    PowerSeries (MvPolynomial (Fin 2) ℚ)))) =
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3, 0) := by
  intro D hAlt
  have hcwr : cwr trefoilLink 3 = (KnotTheory.cwrW ^ 3, 0) := by
    simp only [trefoilLink_def, cwr_ofDiagram, OrientedPDCode.cwrPair_def,
      KnotTheory.cbPoly_rightHandedTrefoilPDCode_three,
      KnotTheory.cwPoly_rightHandedTrefoilPDCode_of_two_lt (by decide : 2 < 3)]
  have hcwrRat : cwrRat trefoilLink 3 = ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3, 0) := by
    rw [cwrRat_def, cbLinkRat_def, cwLinkRat_def, ← cwr_fst, ← cwr_snd, hcwr]
    simp [map_pow]
  refine ⟨?_, hcwrRat, ?_⟩
  · rw [hcwr, Prod.smul_mk, nsmul_eq_mul, smul_zero]
    norm_num
  · rw [← cwrRat_eq_half_binomial_sum_logDet_of_presents presents_rightHandedTrefoil hAlt
      (by omega : 3 ≤ 3), hcwrRat]

end HamiltonianRemark

end Papers.arxiv_2608_06372
