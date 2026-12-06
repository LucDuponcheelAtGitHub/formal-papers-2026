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

public import PaperLib.Combinatorics.SimpleGraph.Sachs.BipartiteSpectrum
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Papers.arxiv_2608_06372.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Odd $CWR$ Components, Bipartiteness, and the Characteristic Polynomial

This module formalizes Section 7 of Michał Jabłonowski, *Squarefree Matrix Formulas for the CWR
Invariant of Alternating Knots and Links* (`arXiv:2608.06372`,
`p19_grmat_17d.tex`, lines 1661–1794):

1. **Eigenvalue multiplicity and eigenspace symmetry for finite simple graphs**: proves that for any
   real symmetric matrix $A$, geometric eigenspace dimension equals characteristic-polynomial root
   multiplicity (`finrank_eigenspace_toLin'_eq_rootMultiplicity` and
   `finrank_eigenspace_adjMatrix_eq_rootMultiplicity`), establishes the characteristic-polynomial
   parity identity $\det(-\lambda I - A) = (-1)^n \det(\lambda I - A)$ characterization
   (`coeff_charpoly_adjMatrix_int_odd_eq_zero_iff_comp_neg_X`), and links root-multiplicity
   symmetry to ordered-eigenvalue and geometric-eigenspace symmetry.
2. **Bipartite $CWR$ vanishing characterization**: establishes the five-way `List.TFAE`
   equivalences for both consolidated Tait graphs $G_B^*$ and $G_W^*$ at the diagram level
   (`blackTaitGraph_cwr_bipartite_tfae`, `whiteTaitGraph_cwr_bipartite_tfae` — proved under
   standard Lean axioms) and at the `AlternatingLink` level
   (`cbLink_bipartite_tfae_of_presents`, `cwLink_bipartite_tfae_of_presents` — invoking
   `PaperLib.KnotTheory.PDCode.TaitGraph.cwrPair_eq_of_reidemeisterEquiv` via `cbLink`/`cwLink`).
3. **First nonvanishing odd $CWR$ component from the characteristic polynomial**: proves both the
   integral formula $2 \, C_{2q+1}(\overline{A})\big|_{w = r = 1} = -c_{2q+1}$ in $\mathbb{Z}$ and
   the exact rational formula $C_{2q+1}(\overline{A})\big|_{w = r = 1} = -\frac{1}{2} c_{2q+1}$ in
   $\mathbb{Q}$ (together with the shortest-odd-cycle `oddGirth` cycle-count specialization) for
   both $G_B^*$ and $G_W^*$ on diagrams and on `AlternatingLink`.
4. **Triangle specialization ($q = 1$) and trefoil witness checks**: proves the unconditional
   $q = 1$ identity $C_3(\overline{A})\big|_{w = r = 1} = -c_3 / 2 = \mathrm{tr}(A^3) / 6$, and
   verifies on `trefoilLink` that $G_W^* \cong K_2$ is bipartite (all odd `cwLink` components
   vanish) while $G_B^* \cong K_3$ is nonbipartite (`cbLink trefoilLink 3 = cwrW ^ 3 ≠ 0`,
   $c_3 = -2$, and $-c_3 / 2 = 1$).

## Main declarations

* `Papers.arxiv_2608_06372.finrank_eigenspace_toLin'_eq_rootMultiplicity`,
  `Papers.arxiv_2608_06372.finrank_eigenspace_adjMatrix_eq_rootMultiplicity`,
  `Papers.arxiv_2608_06372.isBipartite_iff_finrank_eigenspace_adjMatrix_neg`,
  `Papers.arxiv_2608_06372.coeff_charpoly_adjMatrix_int_odd_eq_zero_iff_comp_neg_X`.
* `Papers.arxiv_2608_06372.blackTaitGraph_cwr_bipartite_tfae`,
  `Papers.arxiv_2608_06372.whiteTaitGraph_cwr_bipartite_tfae`,
  `Papers.arxiv_2608_06372.cbLink_bipartite_tfae_of_presents`,
  `Papers.arxiv_2608_06372.cwLink_bipartite_tfae_of_presents`.
* `Papers.arxiv_2608_06372.two_mul_eval_one_cbPoly_first_odd_eq_neg_coeff`,
  `Papers.arxiv_2608_06372.eval_one_cbPoly_first_odd_eq_neg_half_coeff`,
  `Papers.arxiv_2608_06372.two_mul_eval_one_cbLink_first_odd_eq_neg_coeff`,
  `Papers.arxiv_2608_06372.eval_one_cbLink_first_odd_eq_neg_half_coeff`,
  `Papers.arxiv_2608_06372.cycleCount_blackTaitGraph_oddGirth_eq_neg_half_coeff`,
  `Papers.arxiv_2608_06372.two_mul_eval_one_cwPoly_first_odd_eq_neg_coeff`,
  `Papers.arxiv_2608_06372.eval_one_cwPoly_first_odd_eq_neg_half_coeff`,
  `Papers.arxiv_2608_06372.two_mul_eval_one_cwLink_first_odd_eq_neg_coeff`,
  `Papers.arxiv_2608_06372.eval_one_cwLink_first_odd_eq_neg_half_coeff`,
  `Papers.arxiv_2608_06372.cycleCount_whiteTaitGraph_oddGirth_eq_neg_half_coeff`.
* `Papers.arxiv_2608_06372.eval_one_cbPoly_three_eq_neg_half_coeff_and_sixth_trace`,
  `Papers.arxiv_2608_06372.eval_one_cwPoly_three_eq_neg_half_coeff_and_sixth_trace`,
  `Papers.arxiv_2608_06372.eval_one_cbLink_three_eq_neg_half_coeff_and_sixth_trace`,
  `Papers.arxiv_2608_06372.eval_one_cwLink_three_eq_neg_half_coeff_and_sixth_trace`,
  `Papers.arxiv_2608_06372.isBipartite_whiteTaitGraph_rightHandedTrefoil`,
  `Papers.arxiv_2608_06372.cwLink_trefoilLink_odd_eq_zero`,
  `Papers.arxiv_2608_06372.not_isBipartite_blackTaitGraph_rightHandedTrefoil`,
  `Papers.arxiv_2608_06372.trefoil_black_first_odd_witness`.

## Source correspondence

Corresponds to `p19_grmat_17d.tex` (`arXiv:2608.06372`),
Section 7 (`\label{sec:odd-cycles}`, lines 1661–1794):
* Proposition 7.1 (`\label{prop:cwr-bipartite}`, lines 1675–1722):
  `finrank_eigenspace_adjMatrix_eq_rootMultiplicity`,
  `isBipartite_iff_finrank_eigenspace_adjMatrix_neg`,
  `coeff_charpoly_adjMatrix_int_odd_eq_zero_iff_comp_neg_X`,
  `not_exists_odd_isCycle_iff_forall_odd_cycleCount_eq_zero`,
  `rootMultiplicity_charpoly_neg_iff_adjEigenvalues_rev`,
  `blackTaitGraph_cwr_bipartite_tfae`, `whiteTaitGraph_cwr_bipartite_tfae`,
  `cbLink_bipartite_tfae_of_presents`, `cwLink_bipartite_tfae_of_presents`.
* Corollary 7.2 (`\label{cor:first-odd-cwr}`, lines 1725–1784):
  `two_mul_eval_one_cbPoly_first_odd_eq_neg_coeff`,
  `eval_one_cbPoly_first_odd_eq_neg_half_coeff`,
  `two_mul_eval_one_cbLink_first_odd_eq_neg_coeff`,
  `eval_one_cbLink_first_odd_eq_neg_half_coeff`,
  `cycleCount_blackTaitGraph_oddGirth_eq_neg_half_coeff`,
  `two_mul_eval_one_cwPoly_first_odd_eq_neg_coeff`,
  `eval_one_cwPoly_first_odd_eq_neg_half_coeff`,
  `two_mul_eval_one_cwLink_first_odd_eq_neg_coeff`,
  `eval_one_cwLink_first_odd_eq_neg_half_coeff`,
  `cycleCount_whiteTaitGraph_oddGirth_eq_neg_half_coeff`.
* Remark 7.3 (`\label{rem:q1}`, lines 1786–1793) and concrete witness evaluations:
  `coeff_charpoly_blackTaitGraph_sub_three`, `coeff_charpoly_whiteTaitGraph_sub_three`,
  `eval_one_cbPoly_three_eq_neg_half_coeff_and_sixth_trace`,
  `eval_one_cwPoly_three_eq_neg_half_coeff_and_sixth_trace`,
  `eval_one_cbLink_three_eq_neg_half_coeff_and_sixth_trace`,
  `eval_one_cwLink_three_eq_neg_half_coeff_and_sixth_trace`,
  `isBipartite_whiteTaitGraph_rightHandedTrefoil`, `cwLink_trefoilLink_odd_eq_zero`,
  `not_isBipartite_blackTaitGraph_rightHandedTrefoil`, `trefoil_black_first_odd_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_06372

open TauCeti KnotTheory Matrix Polynomial

/-! ### 1. Eigenvalue Multiplicity, Eigenspace Dimension, and Parity Helpers -/

private lemma mulVec_eq_zero_of_mul_self_mulVec_eq_zero {V : Type*} [Fintype V]
    {B : Matrix V V ℝ} (hB : B.IsSymm) {x : V → ℝ} (hx : (B * B).mulVec x = 0) :
    B.mulVec x = 0 := by
  have hdot : dotProduct (B.mulVec x) (B.mulVec x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.eq,
      Matrix.mulVec_mulVec, hx, zero_dotProduct]
  change ∑ i : V, B.mulVec x i * B.mulVec x i = 0 at hdot
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (B.mulVec x i)).mp hdot
  ext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma mulVec_eq_zero_of_pow_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B.IsSymm) :
    ∀ {k : ℕ} {x : V → ℝ}, k ≠ 0 → (B ^ k).mulVec x = 0 → B.mulVec x = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hk hpow
    rcases k with _ | _ | m
    · exact absurd rfl hk
    · simpa using hpow
    · have hsq : (B * B).mulVec ((B ^ m).mulVec x) = 0 := by
        rw [Matrix.mulVec_mulVec, ← pow_two, ← pow_add, show 2 + m = m + 2 by omega]
        exact hpow
      have hstep : (B ^ (m + 1)).mulVec x = 0 := by
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact mulVec_eq_zero_of_mul_self_mulVec_eq_zero hB hsq
      exact ih (m + 1) (by omega) (by omega) hstep

private lemma maxGenEigenspace_toLin'_eq_eigenspace_of_isSymm {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (μ : ℝ) :
    Module.End.maxGenEigenspace (Matrix.toLin' A) μ =
      Module.End.eigenspace (Matrix.toLin' A) μ := by
  refine le_antisymm (fun x hx ↦ ?_) Module.End.eigenspace_le_maxGenEigenspace
  rw [Module.End.mem_maxGenEigenspace] at hx
  obtain ⟨k, hk⟩ := hx
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, one_apply_eq_self] at hk
    rw [hk]
    exact Submodule.zero_mem _
  · let B : Matrix V V ℝ := A - μ • (1 : Matrix V V ℝ)
    have hB : B.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, hA.eq, Matrix.transpose_smul, Matrix.transpose_one]
    have hlin : Matrix.toLin' A - μ • (1 : Module.End ℝ (V → ℝ)) = Matrix.toLin' B := by
      ext v i
      simp [B]
    have hpow : (B ^ k).mulVec x = 0 := by
      have h1 : ((Matrix.toLin' B) ^ k) x = 0 := by rwa [← hlin]
      rwa [← Matrix.toLin'_pow, Matrix.toLin'_apply] at h1
    have hBx : B.mulVec x = 0 := mulVec_eq_zero_of_pow_mulVec_eq_zero hB hk0 hpow
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    simpa [B, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] using hBx

/-- For any real symmetric matrix `A`, the geometric multiplicity
`Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ)` equals the algebraic multiplicity
`A.charpoly.rootMultiplicity μ`. -/
theorem finrank_eigenspace_toLin'_eq_rootMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ) =
      A.charpoly.rootMultiplicity μ := by
  rw [← maxGenEigenspace_toLin'_eq_eigenspace_of_isSymm hA μ, LinearMap.finrank_maxGenEigenspace_eq,
    Matrix.charpoly_toLin']

/-- For any finite simple graph `G`, the dimension of the real `μ`-eigenspace of `G.adjMatrix ℝ`
equals the root multiplicity of `μ` in `(G.adjMatrix ℝ).charpoly`. -/
theorem finrank_eigenspace_adjMatrix_eq_rootMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) μ) =
      ((G.adjMatrix ℝ).charpoly).rootMultiplicity μ :=
  finrank_eigenspace_toLin'_eq_rootMultiplicity (G.isSymm_adjMatrix) μ

/-- A finite simple graph `G` is bipartite if and only if the geometric dimensions of the
`μ`-eigenspace and `(-μ)`-eigenspace of `G.adjMatrix ℝ` coincide for every `μ : ℝ`. -/
theorem isBipartite_iff_finrank_eigenspace_adjMatrix_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔
      ∀ μ : ℝ,
        Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) μ) =
          Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℝ)) (-μ)) := by
  simp only [finrank_eigenspace_adjMatrix_eq_rootMultiplicity]
  exact G.isBipartite_iff_rootMultiplicity_charpoly_neg

/-- Equivalence between absence of odd cycle walks and vanishing of `G.cycleCount k` at all odd
lengths `k`. -/
theorem not_exists_odd_isCycle_iff_forall_odd_cycleCount_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (¬ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length) ↔
      ∀ k : ℕ, Odd k → G.cycleCount k = 0 :=
  G.isBipartite_iff_not_exists_odd_isCycle.symm.trans
    G.isBipartite_iff_forall_odd_cycleCount_eq_zero

/-- Equivalence between root-multiplicity symmetry of `(G.adjMatrix ℝ).charpoly` about `0` and
antitone eigenvalue reversal symmetry `G.adjEigenvalues i.rev = -G.adjEigenvalues i`. -/
theorem rootMultiplicity_charpoly_neg_iff_adjEigenvalues_rev {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ μ : ℝ,
        ((G.adjMatrix ℝ).charpoly).rootMultiplicity μ =
          ((G.adjMatrix ℝ).charpoly).rootMultiplicity (-μ)) ↔
      ∀ i : Fin (Fintype.card V), G.adjEigenvalues i.rev = -G.adjEigenvalues i :=
  G.isBipartite_iff_rootMultiplicity_charpoly_neg.symm.trans G.isBipartite_iff_adjEigenvalues_rev

/-- Odd-indexed coefficients $c_{2j + 1}$ of `(G.adjMatrix ℤ).charpoly` vanish if and only if
$\det(-\lambda I - A) = (-1)^n \det(\lambda I - A)$ in $\mathbb{Z}[\lambda]$. -/
theorem coeff_charpoly_adjMatrix_int_odd_eq_zero_iff_comp_neg_X {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ j : ℕ, 2 * j + 1 ≤ Fintype.card V →
        ((G.adjMatrix ℤ).charpoly).coeff (Fintype.card V - (2 * j + 1)) = 0) ↔
      ((G.adjMatrix ℤ).charpoly).comp (-Polynomial.X) =
        (-1 : ℤ[X]) ^ Fintype.card V * (G.adjMatrix ℤ).charpoly := by
  set p : ℤ[X] := (G.adjMatrix ℤ).charpoly
  set n : ℕ := Fintype.card V
  have hdeg : p.natDegree = n := Matrix.charpoly_natDegree_eq_dim (G.adjMatrix ℤ)
  refine ⟨fun hzero ↦ ?_, fun hcomp j hle ↦ ?_⟩
  · ext m
    rw [Polynomial.comp_neg_X_coeff,
      show (-1 : ℤ[X]) ^ n = Polynomial.C ((-1 : ℤ) ^ n) by simp, Polynomial.coeff_C_mul]
    by_cases hm : m ≤ n
    · by_cases hsame : Even (n - m)
      · obtain ⟨j, hj⟩ := hsame
        have hpow : (-1 : ℤ) ^ m = (-1 : ℤ) ^ n := by
          rw [show n = m + 2 * j by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        rw [hpow]
      · rcases Nat.not_even_iff_odd.mp hsame with ⟨j, hj⟩
        have hm_eq : m = n - (2 * j + 1) := by omega
        rw [hm_eq, hzero j (by omega), mul_zero, mul_zero]
    · have hgt : p.natDegree < m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, mul_zero]
  · have hc := congrArg (fun q : ℤ[X] ↦ q.coeff (n - (2 * j + 1))) hcomp
    rw [Polynomial.comp_neg_X_coeff,
      show (-1 : ℤ[X]) ^ n = Polynomial.C ((-1 : ℤ) ^ n) by simp, Polynomial.coeff_C_mul] at hc
    have hpow : (-1 : ℤ) ^ (n - (2 * j + 1)) = -((-1 : ℤ) ^ n) := by
      have hk_odd : (-1 : ℤ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
      have hprod : (-1 : ℤ) ^ (n - (2 * j + 1)) * (-1 : ℤ) ^ (2 * j + 1) = (-1 : ℤ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hk_odd, mul_neg_one] at hprod
      linarith
    rw [hpow] at hc
    have h2 : (-1 : ℤ) ^ n * p.coeff (n - (2 * j + 1)) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero n (by decide))

/-! ### 2. Five-Way Bipartite Characterizations for Consolidated Tait Graphs -/

private lemma forall_odd_three_le_cbPoly_eq_zero_iff {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (∀ k : ℕ, 3 ≤ k → Odd k → D.cbPoly hAlt k = 0) ↔
      ∀ m : ℕ, Odd m → (D.toPDCode.blackTaitGraph hAlt).cycleCount m = 0 := by
  constructor
  · intro h m hm
    by_cases hm3 : m < 3
    · exact (D.toPDCode.blackTaitGraph hAlt).cycleCount_eq_zero_of_lt_three hm3
    · exact (D.cbPoly_eq_zero_iff_cycleCount_eq_zero hAlt (by omega)).mp
        (h m (by omega) hm)
  · intro h k hk3 hk
    exact (D.cbPoly_eq_zero_iff_cycleCount_eq_zero hAlt (by omega)).mpr (h k hk)

private lemma forall_odd_three_le_cwPoly_eq_zero_iff {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    (∀ k : ℕ, 3 ≤ k → Odd k → D.cwPoly hAlt k = 0) ↔
      ∀ m : ℕ, Odd m → (D.toPDCode.whiteTaitGraph hAlt).cycleCount m = 0 := by
  constructor
  · intro h m hm
    by_cases hm3 : m < 3
    · exact (D.toPDCode.whiteTaitGraph hAlt).cycleCount_eq_zero_of_lt_three hm3
    · exact (D.cwPoly_eq_zero_iff_cycleCount_eq_zero hAlt (by omega)).mp
        (h m (by omega) hm)
  · intro h k hk3 hk
    exact (D.cwPoly_eq_zero_iff_cycleCount_eq_zero hAlt (by omega)).mpr (h k hk)

private lemma isBipartite_iff_forall_two_mul_add_one_coeff_int_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔
      ∀ j : ℕ, 2 * j + 1 ≤ Fintype.card V →
        ((G.adjMatrix ℤ).charpoly).coeff (Fintype.card V - (2 * j + 1)) = 0 := by
  rw [G.isBipartite_iff_coeff_charpoly_adjMatrix_int_eq_zero]
  constructor
  · intro h j hle
    exact h (2 * j + 1) ⟨j, rfl⟩ hle
  · intro h k hk hle
    rcases hk with ⟨j, rfl⟩
    exact h j hle

/-- Five-way spectral and cycle-vanishing characterization of bipartiteness for the consolidated
black Tait graph $G_B^*$ of an alternating diagram `D` (proved under standard Lean axioms). -/
theorem blackTaitGraph_cwr_bipartite_tfae {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    List.TFAE
      [∀ k : ℕ, 3 ≤ k → Odd k → D.cbPoly hAlt k = 0,
       ¬ ∃ (u : D.toPDCode.BlackFace hAlt) (c : (D.toPDCode.blackTaitGraph hAlt).Walk u u),
           c.IsCycle ∧ Odd c.length,
       (D.toPDCode.blackTaitGraph hAlt).IsBipartite,
       ∀ j : ℕ, 2 * j + 1 ≤ Fintype.card (D.toPDCode.BlackFace hAlt) →
         (((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℤ).charpoly).coeff
           (Fintype.card (D.toPDCode.BlackFace hAlt) - (2 * j + 1)) = 0,
       ∀ μ : ℝ,
         (((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℝ).charpoly).rootMultiplicity μ =
           (((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℝ).charpoly).rootMultiplicity (-μ)] := by
  set G := D.toPDCode.blackTaitGraph hAlt
  tfae_have 1 ↔ 3 :=
    (forall_odd_three_le_cbPoly_eq_zero_iff D hAlt).trans
      G.isBipartite_iff_forall_odd_cycleCount_eq_zero.symm
  tfae_have 3 ↔ 2 := G.isBipartite_iff_not_exists_odd_isCycle
  tfae_have 3 ↔ 4 := isBipartite_iff_forall_two_mul_add_one_coeff_int_eq_zero G
  tfae_have 3 ↔ 5 := G.isBipartite_iff_rootMultiplicity_charpoly_neg
  tfae_finish

/-- Five-way spectral and cycle-vanishing characterization of bipartiteness for the consolidated
white Tait graph $G_W^*$ of an alternating diagram `D` (proved under standard Lean axioms). -/
theorem whiteTaitGraph_cwr_bipartite_tfae {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) :
    List.TFAE
      [∀ k : ℕ, 3 ≤ k → Odd k → D.cwPoly hAlt k = 0,
       ¬ ∃ (u : D.toPDCode.WhiteFace hAlt) (c : (D.toPDCode.whiteTaitGraph hAlt).Walk u u),
           c.IsCycle ∧ Odd c.length,
       (D.toPDCode.whiteTaitGraph hAlt).IsBipartite,
       ∀ j : ℕ, 2 * j + 1 ≤ Fintype.card (D.toPDCode.WhiteFace hAlt) →
         (((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℤ).charpoly).coeff
           (Fintype.card (D.toPDCode.WhiteFace hAlt) - (2 * j + 1)) = 0,
       ∀ μ : ℝ,
         (((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℝ).charpoly).rootMultiplicity μ =
           (((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℝ).charpoly).rootMultiplicity (-μ)] := by
  set G := D.toPDCode.whiteTaitGraph hAlt
  tfae_have 1 ↔ 3 :=
    (forall_odd_three_le_cwPoly_eq_zero_iff D hAlt).trans
      G.isBipartite_iff_forall_odd_cycleCount_eq_zero.symm
  tfae_have 3 ↔ 2 := G.isBipartite_iff_not_exists_odd_isCycle
  tfae_have 3 ↔ 4 := isBipartite_iff_forall_two_mul_add_one_coeff_int_eq_zero G
  tfae_have 3 ↔ 5 := G.isBipartite_iff_rootMultiplicity_charpoly_neg
  tfae_finish

/-- Link-level five-way bipartite spectral characterization for the black component `cbLink L` on
any reduced alternating non-split diagram `D` presenting `L`. -/
theorem cbLink_bipartite_tfae_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) :
    List.TFAE
      [∀ k : ℕ, 3 ≤ k → Odd k → cbLink L k = 0,
       ¬ ∃ (u : D.toPDCode.BlackFace hAlt) (c : (D.toPDCode.blackTaitGraph hAlt).Walk u u),
           c.IsCycle ∧ Odd c.length,
       (D.toPDCode.blackTaitGraph hAlt).IsBipartite,
       ∀ j : ℕ, 2 * j + 1 ≤ Fintype.card (D.toPDCode.BlackFace hAlt) →
         (((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℤ).charpoly).coeff
           (Fintype.card (D.toPDCode.BlackFace hAlt) - (2 * j + 1)) = 0,
       ∀ μ : ℝ,
         (((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℝ).charpoly).rootMultiplicity μ =
           (((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℝ).charpoly).rootMultiplicity (-μ)] := by
  set G := D.toPDCode.blackTaitGraph hAlt
  have heq : (∀ k : ℕ, 3 ≤ k → Odd k → cbLink L k = 0) ↔
      (∀ k : ℕ, 3 ≤ k → Odd k → D.cbPoly hAlt k = 0) :=
    forall_congr' fun k ↦ by rw [cbLink_eq_cbPoly_of_presents hDL hAlt k]
  tfae_have 1 ↔ 3 :=
    heq.trans ((forall_odd_three_le_cbPoly_eq_zero_iff D hAlt).trans
      G.isBipartite_iff_forall_odd_cycleCount_eq_zero.symm)
  tfae_have 3 ↔ 2 := G.isBipartite_iff_not_exists_odd_isCycle
  tfae_have 3 ↔ 4 := isBipartite_iff_forall_two_mul_add_one_coeff_int_eq_zero G
  tfae_have 3 ↔ 5 := G.isBipartite_iff_rootMultiplicity_charpoly_neg
  tfae_finish

/-- Link-level five-way bipartite spectral characterization for the white component `cwLink L` on
any reduced alternating non-split diagram `D` presenting `L`. -/
theorem cwLink_bipartite_tfae_of_presents {n : ℕ} {D : OrientedPDCode n} {L : AlternatingLink}
    (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating) :
    List.TFAE
      [∀ k : ℕ, 3 ≤ k → Odd k → cwLink L k = 0,
       ¬ ∃ (u : D.toPDCode.WhiteFace hAlt) (c : (D.toPDCode.whiteTaitGraph hAlt).Walk u u),
           c.IsCycle ∧ Odd c.length,
       (D.toPDCode.whiteTaitGraph hAlt).IsBipartite,
       ∀ j : ℕ, 2 * j + 1 ≤ Fintype.card (D.toPDCode.WhiteFace hAlt) →
         (((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℤ).charpoly).coeff
           (Fintype.card (D.toPDCode.WhiteFace hAlt) - (2 * j + 1)) = 0,
       ∀ μ : ℝ,
         (((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℝ).charpoly).rootMultiplicity μ =
           (((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℝ).charpoly).rootMultiplicity (-μ)] := by
  set G := D.toPDCode.whiteTaitGraph hAlt
  have heq : (∀ k : ℕ, 3 ≤ k → Odd k → cwLink L k = 0) ↔
      (∀ k : ℕ, 3 ≤ k → Odd k → D.cwPoly hAlt k = 0) :=
    forall_congr' fun k ↦ by rw [cwLink_eq_cwPoly_of_presents hDL hAlt k]
  tfae_have 1 ↔ 3 :=
    heq.trans ((forall_odd_three_le_cwPoly_eq_zero_iff D hAlt).trans
      G.isBipartite_iff_forall_odd_cycleCount_eq_zero.symm)
  tfae_have 3 ↔ 2 := G.isBipartite_iff_not_exists_odd_isCycle
  tfae_have 3 ↔ 4 := isBipartite_iff_forall_two_mul_add_one_coeff_int_eq_zero G
  tfae_have 3 ↔ 5 := G.isBipartite_iff_rootMultiplicity_charpoly_neg
  tfae_finish

/-! ### 3. First Nonvanishing Odd Component from the Characteristic Polynomial -/

private lemma coeff_charpoly_adjMatrix_rat_eq_cast_int {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ((G.adjMatrix ℚ).charpoly).coeff d = (((G.adjMatrix ℤ).charpoly).coeff d : ℚ) := by
  have hmap : G.adjMatrix ℚ = (G.adjMatrix ℤ).map (Int.castRingHom ℚ) := by
    ext u v
    by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, h]
  rw [hmap, Matrix.charpoly_map (G.adjMatrix ℤ) (Int.castRingHom ℚ), Polynomial.coeff_map,
    Int.coe_castRingHom]

/-- Diagram-level integral formula in $\mathbb{Z}$ for the first nonvanishing odd black component:
if $2q + 1 \le |V(G_B^*)|$ and $CB_{2i+1}(D) = 0$ for all $1 \le i < q$, then
$2 \, CB_{2q+1}(D)\big|_{w = r = 1} = -c_{2q+1}(A(G_B^*))$. -/
theorem two_mul_eval_one_cbPoly_first_odd_eq_neg_coeff {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {q : ℕ}
    (hle : 2 * q + 1 ≤ Fintype.card (D.toPDCode.BlackFace hAlt))
    (hvan : ∀ i : ℕ, 1 ≤ i → i < q → D.cbPoly hAlt (2 * i + 1) = 0) :
    2 * MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.cbPoly hAlt (2 * q + 1)) =
      -((((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℤ).charpoly).coeff
        (Fintype.card (D.toPDCode.BlackFace hAlt) - (2 * q + 1))) := by
  set G := D.toPDCode.blackTaitGraph hAlt
  have hmin : ∀ j : ℕ, Odd j → j < 2 * q + 1 → G.cycleCount j = 0 := by
    intro j hj hlt
    rcases hj with ⟨i, rfl⟩
    by_cases hi : i = 0
    · subst hi
      exact G.cycleCount_eq_zero_of_lt_three (by decide)
    · exact (D.cbPoly_eq_zero_iff_cycleCount_eq_zero hAlt (by omega)).mp
        (hvan i (by omega) (by omega))
  have hcoeff := G.coeff_charpoly_adjMatrix_int_eq_neg_two_mul_cycleCount ⟨q, rfl⟩ hle hmin
  by_cases hq : q = 0
  · subst hq
    rw [hcoeff]
    simp only [Nat.zero_add, D.cbPoly_of_lt_two hAlt (by decide : 1 < 2), map_zero,
      mul_zero, G.cycleCount_eq_zero_of_lt_three (by decide : 1 < 3), CharP.cast_eq_zero, neg_zero]
  · rw [D.eval_one_cbPoly_of_two_lt hAlt (by omega), hcoeff]
    ring

/-- Diagram-level rational formula in $\mathbb{Q}$ for the first nonvanishing odd black component:
$CB_{2q+1}(D)\big|_{w = r = 1} = -\frac{1}{2} c_{2q+1}(A(G_B^*))$. -/
theorem eval_one_cbPoly_first_odd_eq_neg_half_coeff {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {q : ℕ}
    (hle : 2 * q + 1 ≤ Fintype.card (D.toPDCode.BlackFace hAlt))
    (hvan : ∀ i : ℕ, 1 ≤ i → i < q → D.cbPoly hAlt (2 * i + 1) = 0) :
    (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.cbPoly hAlt (2 * q + 1)) : ℚ) =
      -(1 / 2 : ℚ) * ((((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℚ).charpoly).coeff
        (Fintype.card (D.toPDCode.BlackFace hAlt) - (2 * q + 1))) := by
  have hint := congrArg (Int.cast : ℤ → ℚ)
    (two_mul_eval_one_cbPoly_first_odd_eq_neg_coeff D hAlt hle hvan)
  rw [coeff_charpoly_adjMatrix_rat_eq_cast_int]
  push_cast at hint
  linarith

/-- Link-level integral formula in $\mathbb{Z}$ for the first nonvanishing odd black component
`cbLink L (2 * q + 1)` on any diagram `D` presenting `L`. -/
theorem two_mul_eval_one_cbLink_first_odd_eq_neg_coeff {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {q : ℕ} (hle : 2 * q + 1 ≤ Fintype.card (D.toPDCode.BlackFace hAlt))
    (hvan : ∀ i : ℕ, 1 ≤ i → i < q → cbLink L (2 * i + 1) = 0) :
    2 * MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cbLink L (2 * q + 1)) =
      -((((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℤ).charpoly).coeff
        (Fintype.card (D.toPDCode.BlackFace hAlt) - (2 * q + 1))) := by
  rw [cbLink_eq_cbPoly_of_presents hDL hAlt (2 * q + 1)]
  refine two_mul_eval_one_cbPoly_first_odd_eq_neg_coeff D hAlt hle fun i hi1 hiq ↦ ?_
  rw [← cbLink_eq_cbPoly_of_presents hDL hAlt (2 * i + 1)]
  exact hvan i hi1 hiq

/-- Link-level exact rational formula in $\mathbb{Q}$ for the first nonvanishing odd black
component: $CB_{2q+1}(L)\big|_{w = r = 1} = -\frac{1}{2} c_{2q+1}(A(G_B^*))$. -/
theorem eval_one_cbLink_first_odd_eq_neg_half_coeff {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {q : ℕ} (hle : 2 * q + 1 ≤ Fintype.card (D.toPDCode.BlackFace hAlt))
    (hvan : ∀ i : ℕ, 1 ≤ i → i < q → cbLink L (2 * i + 1) = 0) :
    (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cbLink L (2 * q + 1)) : ℚ) =
      -(1 / 2 : ℚ) * ((((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℚ).charpoly).coeff
        (Fintype.card (D.toPDCode.BlackFace hAlt) - (2 * q + 1))) := by
  rw [cbLink_eq_cbPoly_of_presents hDL hAlt (2 * q + 1)]
  refine eval_one_cbPoly_first_odd_eq_neg_half_coeff D hAlt hle fun i hi1 hiq ↦ ?_
  rw [← cbLink_eq_cbPoly_of_presents hDL hAlt (2 * i + 1)]
  exact hvan i hi1 hiq

/-- Shortest-odd-cycle (`oddGirth`) count recovery on a nonbipartite consolidated black Tait graph
$G_B^*$: when $2q + 1 = \mathrm{oddGirth}(G_B^*)$, the number of shortest odd cycles equals
$-c_{2q+1} / 2$. -/
theorem cycleCount_blackTaitGraph_oddGirth_eq_neg_half_coeff {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (hnb : ¬ (D.toPDCode.blackTaitGraph hAlt).IsBipartite) {q : ℕ}
    (hgirth : 2 * q + 1 = (D.toPDCode.blackTaitGraph hAlt).oddGirth) :
    ((D.toPDCode.blackTaitGraph hAlt).cycleCount (2 * q + 1) : ℚ) =
      -((((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℚ).charpoly).coeff
        (Fintype.card (D.toPDCode.BlackFace hAlt) - (2 * q + 1))) / 2 := by
  set G := D.toPDCode.blackTaitGraph hAlt
  have hc := G.coeff_charpoly_adjMatrix_oddGirth ℚ hnb
  rw [← hgirth] at hc
  linarith

/-- Diagram-level integral formula in $\mathbb{Z}$ for the first nonvanishing odd white component:
if $2q + 1 \le |V(G_W^*)|$ and $CW_{2i+1}(D) = 0$ for all $1 \le i < q$, then
$2 \, CW_{2q+1}(D)\big|_{w = r = 1} = -c_{2q+1}(A(G_W^*))$. -/
theorem two_mul_eval_one_cwPoly_first_odd_eq_neg_coeff {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {q : ℕ}
    (hle : 2 * q + 1 ≤ Fintype.card (D.toPDCode.WhiteFace hAlt))
    (hvan : ∀ i : ℕ, 1 ≤ i → i < q → D.cwPoly hAlt (2 * i + 1) = 0) :
    2 * MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.cwPoly hAlt (2 * q + 1)) =
      -((((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℤ).charpoly).coeff
        (Fintype.card (D.toPDCode.WhiteFace hAlt) - (2 * q + 1))) := by
  set G := D.toPDCode.whiteTaitGraph hAlt
  have hmin : ∀ j : ℕ, Odd j → j < 2 * q + 1 → G.cycleCount j = 0 := by
    intro j hj hlt
    rcases hj with ⟨i, rfl⟩
    by_cases hi : i = 0
    · subst hi
      exact G.cycleCount_eq_zero_of_lt_three (by decide)
    · exact (D.cwPoly_eq_zero_iff_cycleCount_eq_zero hAlt (by omega)).mp
        (hvan i (by omega) (by omega))
  have hcoeff := G.coeff_charpoly_adjMatrix_int_eq_neg_two_mul_cycleCount ⟨q, rfl⟩ hle hmin
  by_cases hq : q = 0
  · subst hq
    rw [hcoeff]
    simp only [Nat.zero_add, D.cwPoly_of_lt_two hAlt (by decide : 1 < 2), map_zero,
      mul_zero, G.cycleCount_eq_zero_of_lt_three (by decide : 1 < 3), CharP.cast_eq_zero, neg_zero]
  · rw [D.eval_one_cwPoly_of_two_lt hAlt (by omega), hcoeff]
    ring

/-- Diagram-level rational formula in $\mathbb{Q}$ for the first nonvanishing odd white component:
$CW_{2q+1}(D)\big|_{w = r = 1} = -\frac{1}{2} c_{2q+1}(A(G_W^*))$. -/
theorem eval_one_cwPoly_first_odd_eq_neg_half_coeff {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating) {q : ℕ}
    (hle : 2 * q + 1 ≤ Fintype.card (D.toPDCode.WhiteFace hAlt))
    (hvan : ∀ i : ℕ, 1 ≤ i → i < q → D.cwPoly hAlt (2 * i + 1) = 0) :
    (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.cwPoly hAlt (2 * q + 1)) : ℚ) =
      -(1 / 2 : ℚ) * ((((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℚ).charpoly).coeff
        (Fintype.card (D.toPDCode.WhiteFace hAlt) - (2 * q + 1))) := by
  have hint := congrArg (Int.cast : ℤ → ℚ)
    (two_mul_eval_one_cwPoly_first_odd_eq_neg_coeff D hAlt hle hvan)
  rw [coeff_charpoly_adjMatrix_rat_eq_cast_int]
  push_cast at hint
  linarith

/-- Link-level integral formula in $\mathbb{Z}$ for the first nonvanishing odd white component
`cwLink L (2 * q + 1)` on any diagram `D` presenting `L`. -/
theorem two_mul_eval_one_cwLink_first_odd_eq_neg_coeff {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {q : ℕ} (hle : 2 * q + 1 ≤ Fintype.card (D.toPDCode.WhiteFace hAlt))
    (hvan : ∀ i : ℕ, 1 ≤ i → i < q → cwLink L (2 * i + 1) = 0) :
    2 * MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cwLink L (2 * q + 1)) =
      -((((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℤ).charpoly).coeff
        (Fintype.card (D.toPDCode.WhiteFace hAlt) - (2 * q + 1))) := by
  rw [cwLink_eq_cwPoly_of_presents hDL hAlt (2 * q + 1)]
  refine two_mul_eval_one_cwPoly_first_odd_eq_neg_coeff D hAlt hle fun i hi1 hiq ↦ ?_
  rw [← cwLink_eq_cwPoly_of_presents hDL hAlt (2 * i + 1)]
  exact hvan i hi1 hiq

/-- Link-level exact rational formula in $\mathbb{Q}$ for the first nonvanishing odd white
component: $CW_{2q+1}(L)\big|_{w = r = 1} = -\frac{1}{2} c_{2q+1}(A(G_W^*))$. -/
theorem eval_one_cwLink_first_odd_eq_neg_half_coeff {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    {q : ℕ} (hle : 2 * q + 1 ≤ Fintype.card (D.toPDCode.WhiteFace hAlt))
    (hvan : ∀ i : ℕ, 1 ≤ i → i < q → cwLink L (2 * i + 1) = 0) :
    (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cwLink L (2 * q + 1)) : ℚ) =
      -(1 / 2 : ℚ) * ((((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℚ).charpoly).coeff
        (Fintype.card (D.toPDCode.WhiteFace hAlt) - (2 * q + 1))) := by
  rw [cwLink_eq_cwPoly_of_presents hDL hAlt (2 * q + 1)]
  refine eval_one_cwPoly_first_odd_eq_neg_half_coeff D hAlt hle fun i hi1 hiq ↦ ?_
  rw [← cwLink_eq_cwPoly_of_presents hDL hAlt (2 * i + 1)]
  exact hvan i hi1 hiq

/-- Shortest-odd-cycle (`oddGirth`) count recovery on a nonbipartite consolidated white Tait graph
$G_W^*$: when $2q + 1 = \mathrm{oddGirth}(G_W^*)$, the number of shortest odd cycles equals
$-c_{2q+1} / 2$. -/
theorem cycleCount_whiteTaitGraph_oddGirth_eq_neg_half_coeff {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (hnb : ¬ (D.toPDCode.whiteTaitGraph hAlt).IsBipartite) {q : ℕ}
    (hgirth : 2 * q + 1 = (D.toPDCode.whiteTaitGraph hAlt).oddGirth) :
    ((D.toPDCode.whiteTaitGraph hAlt).cycleCount (2 * q + 1) : ℚ) =
      -((((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℚ).charpoly).coeff
        (Fintype.card (D.toPDCode.WhiteFace hAlt) - (2 * q + 1))) / 2 := by
  set G := D.toPDCode.whiteTaitGraph hAlt
  have hc := G.coeff_charpoly_adjMatrix_oddGirth ℚ hnb
  rw [← hgirth] at hc
  linarith

/-! ### 4. Triangle Specialization ($q = 1$) and Concrete Trefoil Witness Checks -/

private lemma trace_adjMatrix_rat_cube_eq_six_mul_cycleCount {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (((G.adjMatrix ℚ) ^ 3).trace : ℚ) = 6 * (G.cycleCount 3 : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  have hmap : G.adjMatrix ℝ = (G.adjMatrix ℚ).map (Rat.castHom ℝ) := by
    ext u v
    by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, h]
  have htr : (((G.adjMatrix ℚ) ^ 3).trace : ℝ) = ((G.adjMatrix ℝ) ^ 3).trace := by
    rw [hmap, ← Matrix.map_pow (G.adjMatrix ℚ) (Rat.castHom ℝ) 3]
    simp [Matrix.trace, Matrix.diag]
  rw [htr, G.trace_adjMatrix_cube_eq_six_mul_cycleCount]
  push_cast
  rfl

/-- Unconditional $q = 1$ identity $c_3 = -2 \, c_3(G_B^*)$ on the consolidated black Tait graph
whenever $3 \le |V(G_B^*)|$. -/
theorem coeff_charpoly_blackTaitGraph_sub_three {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (h3 : 3 ≤ Fintype.card (D.toPDCode.BlackFace hAlt)) :
    (((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℤ).charpoly).coeff
        (Fintype.card (D.toPDCode.BlackFace hAlt) - 3) =
      -2 * ((D.toPDCode.blackTaitGraph hAlt).cycleCount 3 : ℤ) := by
  rw [(D.toPDCode.blackTaitGraph hAlt).coeff_charpoly_adjMatrix_sub_three ℤ h3,
    SimpleGraph.cycleCount_three_eq_triangleCount]

/-- Unconditional $q = 1$ identity $c_3 = -2 \, c_3(G_W^*)$ on the consolidated white Tait graph
whenever $3 \le |V(G_W^*)|$. -/
theorem coeff_charpoly_whiteTaitGraph_sub_three {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (h3 : 3 ≤ Fintype.card (D.toPDCode.WhiteFace hAlt)) :
    (((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℤ).charpoly).coeff
        (Fintype.card (D.toPDCode.WhiteFace hAlt) - 3) =
      -2 * ((D.toPDCode.whiteTaitGraph hAlt).cycleCount 3 : ℤ) := by
  rw [(D.toPDCode.whiteTaitGraph hAlt).coeff_charpoly_adjMatrix_sub_three ℤ h3,
    SimpleGraph.cycleCount_three_eq_triangleCount]

/-- Unconditional $q = 1$ specialization on $G_B^*$ (`3 ≤ |V(G_B^*)|`):
$CB_3(D)\big|_{w = r = 1} = -c_3 / 2 = \mathrm{tr}(A(G_B^*)^3) / 6$. -/
theorem eval_one_cbPoly_three_eq_neg_half_coeff_and_sixth_trace {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (h3 : 3 ≤ Fintype.card (D.toPDCode.BlackFace hAlt)) :
    (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.cbPoly hAlt 3) : ℚ) =
        -((((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℚ).charpoly).coeff
          (Fintype.card (D.toPDCode.BlackFace hAlt) - 3)) / 2 ∧
      (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.cbPoly hAlt 3) : ℚ) =
        ((((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℚ) ^ 3).trace) / 6 := by
  constructor
  · have hq1 := eval_one_cbPoly_first_odd_eq_neg_half_coeff D hAlt (q := 1) h3
      (fun i hi1 hilt ↦ absurd hi1 (by omega))
    linarith
  · rw [D.eval_one_cbPoly_of_two_lt hAlt (by decide : 2 < 3),
      trace_adjMatrix_rat_cube_eq_six_mul_cycleCount (D.toPDCode.blackTaitGraph hAlt)]
    push_cast
    ring

/-- Unconditional $q = 1$ specialization on $G_W^*$ (`3 ≤ |V(G_W^*)|`):
$CW_3(D)\big|_{w = r = 1} = -c_3 / 2 = \mathrm{tr}(A(G_W^*)^3) / 6$. -/
theorem eval_one_cwPoly_three_eq_neg_half_coeff_and_sixth_trace {n : ℕ} (D : OrientedPDCode n)
    (hAlt : D.toPDCode.IsAlternating)
    (h3 : 3 ≤ Fintype.card (D.toPDCode.WhiteFace hAlt)) :
    (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.cwPoly hAlt 3) : ℚ) =
        -((((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℚ).charpoly).coeff
          (Fintype.card (D.toPDCode.WhiteFace hAlt) - 3)) / 2 ∧
      (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (D.cwPoly hAlt 3) : ℚ) =
        ((((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℚ) ^ 3).trace) / 6 := by
  constructor
  · have hq1 := eval_one_cwPoly_first_odd_eq_neg_half_coeff D hAlt (q := 1) h3
      (fun i hi1 hilt ↦ absurd hi1 (by omega))
    linarith
  · rw [D.eval_one_cwPoly_of_two_lt hAlt (by decide : 2 < 3),
      trace_adjMatrix_rat_cube_eq_six_mul_cycleCount (D.toPDCode.whiteTaitGraph hAlt)]
    push_cast
    ring

/-- Link-level $q = 1$ specialization for `cbLink L 3` on any presenting diagram `D` of `L`. -/
theorem eval_one_cbLink_three_eq_neg_half_coeff_and_sixth_trace {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    (h3 : 3 ≤ Fintype.card (D.toPDCode.BlackFace hAlt)) :
    (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cbLink L 3) : ℚ) =
        -((((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℚ).charpoly).coeff
          (Fintype.card (D.toPDCode.BlackFace hAlt) - 3)) / 2 ∧
      (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cbLink L 3) : ℚ) =
        ((((D.toPDCode.blackTaitGraph hAlt).adjMatrix ℚ) ^ 3).trace) / 6 := by
  rw [cbLink_eq_cbPoly_of_presents hDL hAlt 3]
  exact eval_one_cbPoly_three_eq_neg_half_coeff_and_sixth_trace D hAlt h3

/-- Link-level $q = 1$ specialization for `cwLink L 3` on any presenting diagram `D` of `L`. -/
theorem eval_one_cwLink_three_eq_neg_half_coeff_and_sixth_trace {n : ℕ} {D : OrientedPDCode n}
    {L : AlternatingLink} (hDL : AlternatingLink.Presents D L) (hAlt : D.toPDCode.IsAlternating)
    (h3 : 3 ≤ Fintype.card (D.toPDCode.WhiteFace hAlt)) :
    (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cwLink L 3) : ℚ) =
        -((((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℚ).charpoly).coeff
          (Fintype.card (D.toPDCode.WhiteFace hAlt) - 3)) / 2 ∧
      (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cwLink L 3) : ℚ) =
        ((((D.toPDCode.whiteTaitGraph hAlt).adjMatrix ℚ) ^ 3).trace) / 6 := by
  rw [cwLink_eq_cwPoly_of_presents hDL hAlt 3]
  exact eval_one_cwPoly_three_eq_neg_half_coeff_and_sixth_trace D hAlt h3

/-- Intended-domain witness: the consolidated white Tait graph $G_W^* \cong K_2$ of
`rightHandedTrefoilPDCode` is bipartite. -/
theorem isBipartite_whiteTaitGraph_rightHandedTrefoil :
    (rightHandedTrefoilPDCode.toPDCode.whiteTaitGraph
      PDCode.isAlternating_rightHandedTrefoilPDCode).IsBipartite := by
  refine ⟨⟨rightHandedTrefoilWhiteFaceEquiv.symm, ?_⟩⟩
  intro u v hadj
  exact rightHandedTrefoilWhiteFaceEquiv.symm.injective.ne hadj.ne

/-- On `trefoilLink`, all odd white $CWR$ components `cwLink trefoilLink (2 * j + 1)` vanish. -/
theorem cwLink_trefoilLink_odd_eq_zero (j : ℕ) :
    cwLink trefoilLink (2 * j + 1) = 0 := by
  by_cases hj : j = 0
  · subst hj
    exact cwLink_of_lt_two trefoilLink (by decide : 1 < 2)
  · rw [cwLink_eq_cwPoly_of_presents presents_rightHandedTrefoil
      PDCode.isAlternating_rightHandedTrefoilPDCode]
    exact rightHandedTrefoilPDCode.cwPoly_eq_zero_of_isBipartite_of_odd
      PDCode.isAlternating_rightHandedTrefoilPDCode
      isBipartite_whiteTaitGraph_rightHandedTrefoil ⟨j, rfl⟩

/-- Intended-domain witness: the consolidated black Tait graph $G_B^* \cong K_3$ of
`rightHandedTrefoilPDCode` is NOT bipartite. -/
theorem not_isBipartite_blackTaitGraph_rightHandedTrefoil :
    ¬ (rightHandedTrefoilPDCode.toPDCode.blackTaitGraph
      PDCode.isAlternating_rightHandedTrefoilPDCode).IsBipartite := by
  intro hbip
  have hz : rightHandedTrefoilPDCode.cbPoly PDCode.isAlternating_rightHandedTrefoilPDCode 3 = 0 :=
    rightHandedTrefoilPDCode.cbPoly_eq_zero_of_isBipartite_of_odd
      PDCode.isAlternating_rightHandedTrefoilPDCode hbip ⟨1, rfl⟩
  simp only [cbPoly_rightHandedTrefoilPDCode_three] at hz
  have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)) hz
  simp [cwrW_def] at hev

/-- Complete concrete verification of the odd-component theory on `rightHandedTrefoilPDCode` /
`trefoilLink` ($G_B^* \cong K_3$, $n = 3$, $q = 1$): `cbLink trefoilLink 3 = cwrW ^ 3 ≠ 0`,
`coeff 0 = -2`, and `eval (1, 1) (cbLink trefoilLink 3) = -coeff 0 / 2 = 1`. -/
theorem trefoil_black_first_odd_witness :
    Fintype.card
        (rightHandedTrefoilPDCode.toPDCode.BlackFace
          PDCode.isAlternating_rightHandedTrefoilPDCode) = 3 ∧
      cbLink trefoilLink 3 = cwrW ^ 3 ∧
      cbLink trefoilLink 3 ≠ 0 ∧
      (((rightHandedTrefoilPDCode.toPDCode.blackTaitGraph
          PDCode.isAlternating_rightHandedTrefoilPDCode).adjMatrix ℤ).charpoly).coeff 0 = -2 ∧
      (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cbLink trefoilLink 3) : ℚ) = 1 ∧
      -((((rightHandedTrefoilPDCode.toPDCode.blackTaitGraph
            PDCode.isAlternating_rightHandedTrefoilPDCode).adjMatrix ℚ).charpoly).coeff 0) / 2 =
        1 := by
  have hcard :
      Fintype.card
        (rightHandedTrefoilPDCode.toPDCode.BlackFace
          PDCode.isAlternating_rightHandedTrefoilPDCode) = 3 := by
    rw [Fintype.card_congr rightHandedTrefoilBlackFaceEquiv.symm, Fintype.card_fin]
  have hcb3 : cbLink trefoilLink 3 = cwrW ^ 3 := by
    simp only [cbLink_eq_cbPoly_of_presents presents_rightHandedTrefoil
      PDCode.isAlternating_rightHandedTrefoilPDCode 3, cbPoly_rightHandedTrefoilPDCode_three]
  have hne : cbLink trefoilLink 3 ≠ 0 := by
    rw [hcb3]
    intro h
    have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)) h
    simp [cwrW_def] at hev
  have hev1 : MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (cbLink trefoilLink 3) = 1 := by
    rw [hcb3, cwrW_def]
    simp
  have hint := two_mul_eval_one_cbLink_first_odd_eq_neg_coeff presents_rightHandedTrefoil
    PDCode.isAlternating_rightHandedTrefoilPDCode (q := 1) (by omega)
    (fun i hi1 hilt ↦ absurd hi1 (by omega))
  have hsub :
      Fintype.card
          (rightHandedTrefoilPDCode.toPDCode.BlackFace
            PDCode.isAlternating_rightHandedTrefoilPDCode) - 3 = 0 := by
    omega
  rw [hsub, hev1] at hint
  have hc0_int :
      (((rightHandedTrefoilPDCode.toPDCode.blackTaitGraph
          PDCode.isAlternating_rightHandedTrefoilPDCode).adjMatrix ℤ).charpoly).coeff 0 = -2 := by
    omega
  have hc0_rat :
      -((((rightHandedTrefoilPDCode.toPDCode.blackTaitGraph
            PDCode.isAlternating_rightHandedTrefoilPDCode).adjMatrix ℚ).charpoly).coeff 0) / 2 =
        1 := by
    rw [coeff_charpoly_adjMatrix_rat_eq_cast_int, hc0_int]
    norm_num
  exact ⟨hcard, hcb3, hne, hc0_int, by simp [hev1], hc0_rat⟩

end Papers.arxiv_2608_06372
