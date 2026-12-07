module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian M. Cioabă, Abhay Jayarajan, M.
   Rajesh Kannan, Rahul Roy, "Maximizing the algebraic connectivity of graphs of given order and
   size: a proof of a conjecture of Kolokolnikov", arXiv:2608.09879 (v2),
   https://arxiv.org/abs/2608.09879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09879.Preliminaries
public import Papers.arxiv_2608_09879.VariationalBounds
public import Papers.arxiv_2608_09879.MatrixInertia

/-!
# Schur-Complement Inertia Analysis and Final Residual Case (`arXiv:2608.09879v2`)

This module formalizes the Schur-complement, Cauchy-interlacing, and double-counting proof of the
final residual case (`algebraicConnectivity_le_two_of_schur_case`) in `arXiv:2608.09879v2`, showing
that every simple graph $G$ on $n \ge 32$ vertices with $2n - 4$ edges (the standing edge-count
assumption of Sections 4 and 5) whose degree-$3$ vertex set $T$ is independent, whose degree-$4$
vertices in $T^c$ each have at most one neighbor in $T$, whose subset
$R = \{u \in T^c : d(u) = 4,\; d_T(u) = 1\}$ is empty or independent, and whose vertices $x \in T$
each satisfy $r_x = d_R(x) \le 2$, has algebraic connectivity $a(G) \le 2$.

## Main declarations

- **Schur complement on $T^c$ and inertia reduction**: `commonDegThreeCount`,
  `crossAdjMatrixTc`, `schurMatrixTc`, `schurPairWeight`, `schurMatrixTc_diag`,
  `schurMatrixTc_offDiag`, `isSymm_schurMatrixTc`, `isHermitian_schurMatrixTc`,
  `matrixInertia_schurMatrixTc_of_two_lt_algebraicConnectivity`,
  `pos_ascEigenvalues_submatrix_schurMatrixTc_one`.
- **Upper bound $|R| \le |T| + 1$**: `eq_of_mem_degThreeSet_of_degIn_degFourOneTSet_eq_two`,
  `card_degFourOneTSet_le_card_degThreeSet_add_one`.
- **Low-$T^c$-degree high-degree subsets and excess-degree bounds**: `lowTcHighDegSet`,
  `lowTcHighDegPart`, `sum_lowTcHighDegSet_degree_sub_four_bound`,
  `fifteen_le_three_mul_card_lowTcHighDegPart`, `five_le_card_lowTcHighDegSet`,
  `highDegSet_nonempty_and_lowTcHighDegSet_nonempty`.
- **$2 \times 2$ principal submatrix determinant bound and weight table**:
  `mul_two_sub_degIn_lt_schurPairWeight_sq`, `three_le_schurPairWeight_of_mem_part_zero`,
  `two_le_schurPairWeight_of_mem_part_zero_one`, `two_le_schurPairWeight_of_mem_part_one`,
  `one_le_schurPairWeight_of_mem_lowTcHighDegSet`.
- **Double-counting bounds, quadratic form, and final theorem**:
  `offDiag_schurPairWeight_lower_bound`, `offDiag_schurPairWeight_upper_bound`,
  `schurQuadForm`, `eleven_div_two_le_three_mul_schurQuadForm`,
  `algebraicConnectivity_le_two_of_schur_case`.

## Source correspondence

- Section 5.2 (`document.tex`, lines 851–1091), Theorem 5.3:
  - Lines 855–908 (partition of $L(G) - 2I$ and Schur complement $M$): `crossAdjMatrixTc`,
    `schurMatrixTc`, `schurMatrixTc_diag`, `schurMatrixTc_offDiag`,
    `matrixInertia_schurMatrixTc_of_two_lt_algebraicConnectivity`.
  - Lines 911–931 (Claim 1, $|R| \le t + 1$):
    `card_degFourOneTSet_le_card_degThreeSet_add_one`.
  - Lines 934–998 (Claims 2 and 3, $H \neq \emptyset$, $U \neq \emptyset$,
    $\sum_{u \in U} (d(u) - 4) \le 4l - l_1 - 2l_2 - 15$, and $3l_0 + 2l_1 + l_2 \ge 15$):
    `lowTcHighDegSet`, `lowTcHighDegPart`, `highDegSet_nonempty_and_lowTcHighDegSet_nonempty`,
    `sum_lowTcHighDegSet_degree_sub_four_bound`, `fifteen_le_three_mul_card_lowTcHighDegPart`.
  - Lines 999–1027 ($2 \times 2$ determinant bound `\eqref{Neg_Det}` and table
    `\eqref{Weight_Table}`): `mul_two_sub_degIn_lt_schurPairWeight_sq` and weight-table lemmas.
  - Lines 1028–1091 (weight-sum inequalities `\eqref{WeightSum_Lower}`–`\eqref{WeightSum_Uppr}`,
    quadratic form `\eqref{Contra}`, and completion of Theorem 5.3):
    `offDiag_schurPairWeight_lower_bound`, `offDiag_schurPairWeight_upper_bound`,
    `schurQuadForm`, `eleven_div_two_le_three_mul_schurQuadForm`,
    `algebraicConnectivity_le_two_of_schur_case`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2608_09879

/-! ### 1. Schur Complement Matrix on $T^c$ and Inertia Reduction -/

section SchurMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number $c_{uv} = |N_T(u) \cap N_T(v)|$ of common neighbors of $u$ and $v$ inside
$T = \mathrm{degThreeSet}(G)$. -/
def commonDegThreeCount (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (neighborsIn G (degThreeSet G) u ∩ neighborsIn G (degThreeSet G) v).card

/-- Definitional unfolding of `commonDegThreeCount`. -/
lemma commonDegThreeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonDegThreeCount G u v =
      (neighborsIn G (degThreeSet G) u ∩ neighborsIn G (degThreeSet G) v).card :=
  rfl

/-- Symmetry of `commonDegThreeCount`. -/
lemma commonDegThreeCount_comm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonDegThreeCount G u v = commonDegThreeCount G v u := by
  rw [commonDegThreeCount_def, commonDegThreeCount_def, Finset.inter_comm]

/-- On the diagonal, `commonDegThreeCount G u u = degIn G (degThreeSet G) u`. -/
@[simp]
lemma commonDegThreeCount_self (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    commonDegThreeCount G u u = degIn G (degThreeSet G) u := by
  rw [commonDegThreeCount_def, Finset.inter_self, degIn_def]

/-- The pair weight $w_{uv} = a_{uv} + c_{uv}$ counting whether $u \sim v$ together with the
number of common neighbors of $u$ and $v$ in $\mathrm{degThreeSet}(G)$. -/
def schurPairWeight (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (if G.Adj u v then 1 else 0) + commonDegThreeCount G u v

/-- Definitional unfolding of `schurPairWeight`. -/
lemma schurPairWeight_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    schurPairWeight G u v = (if G.Adj u v then 1 else 0) + commonDegThreeCount G u v :=
  rfl

/-- Symmetry of `schurPairWeight`. -/
lemma schurPairWeight_comm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    schurPairWeight G u v = schurPairWeight G v u := by
  rw [schurPairWeight_def, schurPairWeight_def, commonDegThreeCount_comm]
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm
    simp [h, h']

/-- The $T \times T^c$ cross-adjacency matrix $B$ with entries $B_{x, u} = 1$ if $x \sim u$ and
$0$ otherwise. -/
noncomputable def crossAdjMatrixTc (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix {x // x ∈ degThreeSet G} {u // u ∈ (degThreeSet G)ᶜ} ℝ :=
  Matrix.of fun x u ↦ if G.Adj x.1 u.1 then 1 else 0

/-- Definitional unfolding of `crossAdjMatrixTc`. -/
lemma crossAdjMatrixTc_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossAdjMatrixTc G = Matrix.of fun x u ↦ if G.Adj x.1 u.1 then (1 : ℝ) else 0 :=
  rfl

/-- Pointwise evaluation of `crossAdjMatrixTc`. -/
@[simp, grind =]
lemma crossAdjMatrixTc_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : {x // x ∈ degThreeSet G}) (u : {u // u ∈ (degThreeSet G)ᶜ}) :
    crossAdjMatrixTc G x u = if G.Adj x.1 u.1 then 1 else 0 :=
  rfl

/-- The Schur complement $M = D_{T^c} - A(G[T^c]) - 2I - B^\top B$ of the $T \times T$ block in
$L(G) - 2I$, indexed by $T^c = (\mathrm{degThreeSet}(G))^c$. -/
noncomputable def schurMatrixTc (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix {u // u ∈ (degThreeSet G)ᶜ} {u // u ∈ (degThreeSet G)ᶜ} ℝ :=
  Matrix.diagonal (fun u ↦ (G.degree u.1 : ℝ)) -
    Matrix.of (fun u v ↦ if G.Adj u.1 v.1 then (1 : ℝ) else 0) -
    (2 : ℝ) • (1 : Matrix {u // u ∈ (degThreeSet G)ᶜ} {u // u ∈ (degThreeSet G)ᶜ} ℝ) -
    (crossAdjMatrixTc G)ᵀ * crossAdjMatrixTc G

/-- Definitional unfolding of `schurMatrixTc`. -/
lemma schurMatrixTc_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    schurMatrixTc G =
      Matrix.diagonal (fun u ↦ (G.degree u.1 : ℝ)) -
        Matrix.of (fun u v ↦ if G.Adj u.1 v.1 then (1 : ℝ) else 0) -
        (2 : ℝ) • (1 : Matrix {u // u ∈ (degThreeSet G)ᶜ} {u // u ∈ (degThreeSet G)ᶜ} ℝ) -
        (crossAdjMatrixTc G)ᵀ * crossAdjMatrixTc G :=
  rfl

/-- Entrywise evaluation of $B^\top B$: `(Bᵀ * B)_{u, v} = c_{u, v}`. -/
theorem transpose_mul_crossAdjMatrixTc_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : {u // u ∈ (degThreeSet G)ᶜ}) :
    ((crossAdjMatrixTc G)ᵀ * crossAdjMatrixTc G) u v =
      (commonDegThreeCount G u.1 v.1 : ℝ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ x : {x // x ∈ degThreeSet G},
      (crossAdjMatrixTc G)ᵀ u x * crossAdjMatrixTc G x v =
        if G.Adj u.1 x.1 ∧ G.Adj v.1 x.1 then (1 : ℝ) else 0 := fun x ↦ by
    simp only [Matrix.transpose_apply, crossAdjMatrixTc_apply]
    by_cases hu : G.Adj x.1 u.1 <;> by_cases hv : G.Adj x.1 v.1
    · simp [hu, hv, hu.symm, hv.symm]
    · have hv' : ¬ G.Adj v.1 x.1 := fun h ↦ hv h.symm
      simp [hu, hv, hu.symm, hv']
    · have hu' : ¬ G.Adj u.1 x.1 := fun h ↦ hu h.symm
      simp [hu, hv, hu']
    · have hu' : ¬ G.Adj u.1 x.1 := fun h ↦ hu h.symm
      simp [hu, hv, hu']
  simp_rw [hterm]
  rw [Finset.sum_coe_sort (degThreeSet G)
    (fun x ↦ if G.Adj u.1 x ∧ G.Adj v.1 x then (1 : ℝ) else 0), Finset.sum_boole]
  congr 1
  rw [commonDegThreeCount_def]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborsIn]
  tauto

/-- Diagonal entries of `schurMatrixTc G`: $M_{u, u} = d_{T^c}(u) - 2$. -/
theorem schurMatrixTc_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : {u // u ∈ (degThreeSet G)ᶜ}) :
    schurMatrixTc G u u = (degIn G (degThreeSet G)ᶜ u.1 : ℝ) - 2 := by
  rw [schurMatrixTc_def]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.of_apply, G.loopless.irrefl u.1,
    ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    transpose_mul_crossAdjMatrixTc_apply, commonDegThreeCount_self]
  have hdeg : (degIn G (degThreeSet G) u.1 : ℝ) + (degIn G (degThreeSet G)ᶜ u.1 : ℝ) =
      (G.degree u.1 : ℝ) := by
    exact_mod_cast degIn_add_degIn_compl G (degThreeSet G) u.1
  linarith

/-- Off-diagonal entries of `schurMatrixTc G`: for $u \neq v$, $M_{u, v} = -w_{u, v}$. -/
theorem schurMatrixTc_offDiag (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : {u // u ∈ (degThreeSet G)ᶜ}} (huv : u ≠ v) :
    schurMatrixTc G u v = -(schurPairWeight G u.1 v.1 : ℝ) := by
  rw [schurMatrixTc_def]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ huv, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul, mul_zero,
    transpose_mul_crossAdjMatrixTc_apply, schurPairWeight_def, Nat.cast_add]
  have hadj :
      ((if G.Adj u.1 v.1 then (1 : ℕ) else 0 : ℕ) : ℝ) =
        if G.Adj u.1 v.1 then (1 : ℝ) else 0 := by
    split_ifs <;> simp
  rw [hadj]
  ring

/-- `schurMatrixTc G` is a symmetric real matrix. -/
theorem isSymm_schurMatrixTc (G : SimpleGraph V) [DecidableRel G.Adj] :
    (schurMatrixTc G).IsSymm := by
  ext u v
  rw [Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · rw [schurMatrixTc_offDiag G (Ne.symm huv), schurMatrixTc_offDiag G huv, schurPairWeight_comm]

/-- `schurMatrixTc G` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_schurMatrixTc (G : SimpleGraph V) [DecidableRel G.Adj] :
    (schurMatrixTc G).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.star_eq_conjTranspose] using (isSymm_schurMatrixTc G).eq

private def degThreeSumComplEquiv (G : SimpleGraph V) [DecidableRel G.Adj] :
    {x // x ∈ degThreeSet G} ⊕ {u // u ∈ (degThreeSet G)ᶜ} ≃ V :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)).trans
    (Equiv.sumCompl (· ∈ degThreeSet G))

@[simp]
private lemma degThreeSumComplEquiv_inl (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : {x // x ∈ degThreeSet G}) :
    degThreeSumComplEquiv G (Sum.inl x) = x.1 :=
  rfl

@[simp]
private lemma degThreeSumComplEquiv_inr (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : {u // u ∈ (degThreeSet G)ᶜ}) :
    degThreeSumComplEquiv G (Sum.inr u) = u.1 :=
  rfl

private lemma lapMatrix_sub_two_submatrix_degThreeSumComplEquiv (G : SimpleGraph V)
    [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V)) :
    (G.lapMatrix ℝ - (2 : ℝ) • (1 : Matrix V V ℝ)).submatrix
        (degThreeSumComplEquiv G) (degThreeSumComplEquiv G) =
      Matrix.fromBlocks
        (1 : Matrix {x // x ∈ degThreeSet G} {x // x ∈ degThreeSet G} ℝ)
        (-crossAdjMatrixTc G)
        (-crossAdjMatrixTc G)ᵀ
        (Matrix.diagonal (fun u : {u // u ∈ (degThreeSet G)ᶜ} ↦ (G.degree u.1 : ℝ)) -
          Matrix.of (fun u v : {u // u ∈ (degThreeSet G)ᶜ} ↦
            if G.Adj u.1 v.1 then (1 : ℝ) else 0) -
          (2 : ℝ) • (1 : Matrix {u // u ∈ (degThreeSet G)ᶜ} {u // u ∈ (degThreeSet G)ᶜ} ℝ)) := by
  ext i j
  rcases i with x | u <;> rcases j with y | v
  · simp only [Matrix.submatrix_apply, degThreeSumComplEquiv_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.sub_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      have hdeg3 : G.degree x.1 = 3 := mem_degThreeSet.mp x.2
      simp [hdeg3]
      norm_num
    · have hval : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      have hnadj : ¬ G.Adj x.1 y.1 := hindT x.2 y.2 hval
      simp [hxy, hval, hnadj]
  · have hne : x.1 ≠ v.1 := fun h ↦ (Finset.mem_compl.mp v.2) (h ▸ x.2)
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hne]
  · have hne : u.1 ≠ y.1 := fun h ↦ (Finset.mem_compl.mp u.2) (h ▸ y.2)
    simp only [Matrix.submatrix_apply, degThreeSumComplEquiv_inr, degThreeSumComplEquiv_inl,
      Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      Matrix.diagonal_apply_ne _ hne, SimpleGraph.adjMatrix_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_eq_mul, mul_zero, zero_sub, sub_zero, Matrix.transpose_neg,
      Matrix.neg_apply, Matrix.transpose_apply, crossAdjMatrixTc_apply]
    by_cases hadj : G.Adj u.1 y.1
    · simp [hadj, hadj.symm]
    · have hadj' : ¬ G.Adj y.1 u.1 := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  · simp only [Matrix.submatrix_apply, degThreeSumComplEquiv_inr, Matrix.fromBlocks_apply₂₂,
      Matrix.sub_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have hval : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      simp [huv, hval]

/-- When $T = \mathrm{degThreeSet}(G)$ is independent and $a(G) > 2$, `(degThreeSet G)ᶜ` is
nonempty and the Schur complement `schurMatrixTc G` has inertia `(|T^c| - 1, 1, 0)`. -/
theorem matrixInertia_schurMatrixTc_of_two_lt_algebraicConnectivity [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (ha : 2 < G.algebraicConnectivity) :
    (degThreeSet G)ᶜ.Nonempty ∧
      matrixInertia (isHermitian_schurMatrixTc G) = ((degThreeSet G)ᶜ.card - 1, 1, 0) := by
  have hL_inert :
      matrixInertia (isHermitian_lapMatrix_sub_smul_one G 2) = (Fintype.card V - 1, 1, 0) :=
    (lt_algebraicConnectivity_iff_matrixInertia G (by norm_num : (0 : ℝ) < 2)).mp ha
  let e := degThreeSumComplEquiv G
  have hsub_inert :
      matrixInertia ((isHermitian_lapMatrix_sub_smul_one G 2).submatrix e) =
        (Fintype.card V - 1, 1, 0) := by
    rw [matrixInertia_submatrix_equiv (isHermitian_lapMatrix_sub_smul_one G 2) e, hL_inert]
  let Z₂₂ : Matrix {u // u ∈ (degThreeSet G)ᶜ} {u // u ∈ (degThreeSet G)ᶜ} ℝ :=
    Matrix.diagonal (fun u ↦ (G.degree u.1 : ℝ)) -
      Matrix.of (fun u v ↦ if G.Adj u.1 v.1 then (1 : ℝ) else 0) -
      (2 : ℝ) • 1
  have hschur_eq :
      Z₂₂ - (-crossAdjMatrixTc G)ᵀ *
          (1 : Matrix {x // x ∈ degThreeSet G} {x // x ∈ degThreeSet G} ℝ)⁻¹ *
          (-crossAdjMatrixTc G) =
        schurMatrixTc G := by
    simp [Z₂₂, schurMatrixTc_def]
  have hcongr_blk :
      IsCongruent
        ((G.lapMatrix ℝ - (2 : ℝ) • (1 : Matrix V V ℝ)).submatrix e e)
        (Matrix.fromBlocks
          (1 : Matrix {x // x ∈ degThreeSet G} {x // x ∈ degThreeSet G} ℝ)
          0 0 (schurMatrixTc G)) := by
    rw [lapMatrix_sub_two_submatrix_degThreeSumComplEquiv G hindT]
    have hc :=
      isCongruent_fromBlocks_schurComplement (-crossAdjMatrixTc G) Z₂₂ Matrix.isSymm_one
        (by simp : IsUnit (1 : Matrix {x // x ∈ degThreeSet G} {x // x ∈ degThreeSet G} ℝ).det)
    rwa [hschur_eq] at hc
  let hDiagH :
      (Matrix.fromBlocks
        (1 : Matrix {x // x ∈ degThreeSet G} {x // x ∈ degThreeSet G} ℝ)
        0 0 (schurMatrixTc G)).IsHermitian :=
    Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one (by simp) (isHermitian_schurMatrixTc G)
  have heq_inert :
      matrixInertia ((isHermitian_lapMatrix_sub_smul_one G 2).submatrix e) =
        matrixInertia hDiagH :=
    (isCongruent_iff_matrixInertia_eq
      ((isHermitian_lapMatrix_sub_smul_one G 2).submatrix e) hDiagH).mp hcongr_blk
  rw [hsub_inert, matrixInertia_fromBlocks_zero Matrix.isHermitian_one
    (isHermitian_schurMatrixTc G), matrixInertia_one] at heq_inert
  have h1 : Fintype.card {x // x ∈ degThreeSet G} + (matrixInertia (isHermitian_schurMatrixTc G)).1
      = Fintype.card V - 1 := (congrArg Prod.fst heq_inert).symm
  have h2 : (matrixInertia (isHermitian_schurMatrixTc G)).2.1 = 1 := by
    have h := (congrArg Prod.fst (congrArg Prod.snd heq_inert)).symm
    dsimp at h
    omega
  have h3 : (matrixInertia (isHermitian_schurMatrixTc G)).2.2 = 0 := by
    have h := (congrArg Prod.snd (congrArg Prod.snd heq_inert)).symm
    dsimp at h
    omega
  have hsumM := matrixInertia_sum (isHermitian_schurMatrixTc G)
  have hcard_sum :
      Fintype.card {x // x ∈ degThreeSet G} + Fintype.card {u // u ∈ (degThreeSet G)ᶜ} =
        Fintype.card V := by
    rw [← Fintype.card_sum, Fintype.card_congr e]
  rw [Fintype.card_coe] at hsumM hcard_sum
  rw [Fintype.card_coe] at h1
  have hTc_pos : 0 < (degThreeSet G)ᶜ.card := by omega
  refine ⟨Finset.card_pos.mp hTc_pos, Prod.ext ?_ (Prod.ext h2 h3)⟩
  omega

/-- When $T = \mathrm{degThreeSet}(G)$ is independent and $a(G) > 2$, every $k \times k$ principal
submatrix of `schurMatrixTc G` ($k \ge 2$) has strictly positive second smallest eigenvalue. -/
theorem pos_ascEigenvalues_submatrix_schurMatrixTc_one [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (ha : 2 < G.algebraicConnectivity) {k : ℕ} (hk : 2 ≤ k)
    (f : Fin k ↪ {u // u ∈ (degThreeSet G)ᶜ}) :
    0 < ascEigenvalues ((isHermitian_schurMatrixTc G).submatrix f)
      ⟨1, by rw [Fintype.card_fin]; omega⟩ := by
  obtain ⟨hTc_ne, hinert⟩ :=
    matrixInertia_schurMatrixTc_of_two_lt_algebraicConnectivity G hindT ha
  have hne_sub : Nonempty {u // u ∈ (degThreeSet G)ᶜ} := hTc_ne.coe_sort
  have hinert' :
      matrixInertia (isHermitian_schurMatrixTc G) =
        (Fintype.card {u // u ∈ (degThreeSet G)ᶜ} - 1, 1, 0) := by
    rwa [Fintype.card_coe]
  have hpos_all := ((matrixInertia_eq_sub_one_one_zero_iff (isHermitian_schurMatrixTc G)).mp
    hinert').2
  let idx : Fin (Fintype.card (Fin k)) := ⟨1, by rw [Fintype.card_fin]; omega⟩
  have hinter := (ascEigenvalues_submatrix_interlacing (isHermitian_schurMatrixTc G) f idx).1
  exact (hpos_all _ le_rfl).trans_le hinter

end SchurMatrix

/-! ### 2. Claim 1: Upper Bound $|R| \le |T| + 1$ -/

section ClaimOne

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def claimOneBlock4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -1, 0, 0; -1, 1, 0, 0; 0, 0, 1, -1; 0, 0, -1, 1]

private lemma isHermitian_claimOneBlock4 : claimOneBlock4.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [claimOneBlock4]

private lemma ascEigenvalues_claimOneBlock4_one_le_zero :
    ascEigenvalues isHermitian_claimOneBlock4 ⟨1, by decide⟩ ≤ 0 := by
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1]
  let Pinv : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0; -1, 1, 0, 0; 0, 0, 1, 0; 0, 0, -1, 1]
  have hmul : P * Pinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_four]
  have hP_det : IsUnit P.det := by
    have hd : P.det * Pinv.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd)
  let d : Fin 4 → ℝ := ![1, 0, 1, 0]
  have hcongr_eq : Matrix.diagonal d = P * claimOneBlock4 * Pᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, P, claimOneBlock4, Matrix.mul_apply, Fin.sum_univ_four]
  have hcongr : IsCongruent claimOneBlock4 (Matrix.diagonal d) := ⟨P, hP_det, hcongr_eq⟩
  have hinert :=
    (isCongruent_iff_matrixInertia_eq isHermitian_claimOneBlock4
      (Matrix.isHermitian_diagonal d)).mp hcongr
  rw [matrixInertia_diagonal, matrixInertia_eq_card_ascEigenvalues] at hinert
  have hpos_card :
      (Finset.univ.filter fun k : Fin (Fintype.card (Fin 4)) ↦
        0 < ascEigenvalues isHermitian_claimOneBlock4 k).card = 2 := by
    have hd_pos : (Finset.univ.filter fun i : Fin 4 ↦ 0 < d i).card = 2 := by
      have hset : (Finset.univ.filter fun i : Fin 4 ↦ 0 < d i) = {0, 2} := by
        ext i; fin_cases i <;> simp [d]
      rw [hset]; decide
    exact (congrArg Prod.fst hinert).trans hd_pos
  by_contra hgt
  push Not at hgt
  let k₁ : Fin (Fintype.card (Fin 4)) := ⟨1, by decide⟩
  let k₂ : Fin (Fintype.card (Fin 4)) := ⟨2, by decide⟩
  let k₃ : Fin (Fintype.card (Fin 4)) := ⟨3, by decide⟩
  have hk₂ : 0 < ascEigenvalues isHermitian_claimOneBlock4 k₂ :=
    hgt.trans_le (ascEigenvalues_mono isHermitian_claimOneBlock4 (by decide : k₁ ≤ k₂))
  have hk₃ : 0 < ascEigenvalues isHermitian_claimOneBlock4 k₃ :=
    hgt.trans_le (ascEigenvalues_mono isHermitian_claimOneBlock4 (by decide : k₁ ≤ k₃))
  have hsub :
      ({k₁, k₂, k₃} : Finset (Fin (Fintype.card (Fin 4)))) ⊆
        Finset.univ.filter (fun k ↦ 0 < ascEigenvalues isHermitian_claimOneBlock4 k) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hk with rfl | rfl | rfl <;> assumption
  have hle3 : 3 ≤ ({k₁, k₂, k₃} : Finset (Fin (Fintype.card (Fin 4)))).card := by decide
  have hle2 := hle3.trans (Finset.card_le_card hsub)
  omega

private lemma neighborsIn_degThreeSet_eq_singleton_of_mem_degFourOneTSet {G : SimpleGraph V}
    [DecidableRel G.Adj] {w x : V} (hw : w ∈ degFourOneTSet G) (hx : x ∈ degThreeSet G)
    (hadj : G.Adj x w) :
    neighborsIn G (degThreeSet G) w = {x} := by
  have hw1 : (neighborsIn G (degThreeSet G) w).card = 1 := by
    rw [← degIn_def]; exact (mem_degFourOneTSet.mp hw).2
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hw1
  have hx_mem : x ∈ neighborsIn G (degThreeSet G) w := mem_neighborsIn.mpr ⟨hx, hadj.symm⟩
  rw [hz, Finset.mem_singleton] at hx_mem
  subst hx_mem
  exact hz

/-- When $T$ and $R = \mathrm{degFourOneTSet}(G)$ are independent sets and $a(G) > 2$, at most one
vertex $x \in T$ satisfies $d_R(x) = 2$. -/
theorem eq_of_mem_degThreeSet_of_degIn_degFourOneTSet_eq_two [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (hR_indep : G.IsIndepSet (degFourOneTSet G : Set V)) (ha : 2 < G.algebraicConnectivity)
    {x y : V} (hx : x ∈ degThreeSet G) (hy : y ∈ degThreeSet G)
    (hrx : degIn G (degFourOneTSet G) x = 2) (hry : degIn G (degFourOneTSet G) y = 2) :
    x = y := by
  by_contra hxy
  rw [degIn_def, Finset.card_eq_two] at hrx hry
  obtain ⟨u₁, v₁, huv₁, hNx⟩ := hrx
  obtain ⟨u₂, v₂, huv₂, hNy⟩ := hry
  have hu₁_mem : u₁ ∈ neighborsIn G (degFourOneTSet G) x := by rw [hNx]; simp
  have hv₁_mem : v₁ ∈ neighborsIn G (degFourOneTSet G) x := by rw [hNx]; simp
  have hu₂_mem : u₂ ∈ neighborsIn G (degFourOneTSet G) y := by rw [hNy]; simp
  have hv₂_mem : v₂ ∈ neighborsIn G (degFourOneTSet G) y := by rw [hNy]; simp
  obtain ⟨hu₁R, hadj_xu₁⟩ := mem_neighborsIn.mp hu₁_mem
  obtain ⟨hv₁R, hadj_xv₁⟩ := mem_neighborsIn.mp hv₁_mem
  obtain ⟨hu₂R, hadj_yu₂⟩ := mem_neighborsIn.mp hu₂_mem
  obtain ⟨hv₂R, hadj_yv₂⟩ := mem_neighborsIn.mp hv₂_mem
  have hNu₁ := neighborsIn_degThreeSet_eq_singleton_of_mem_degFourOneTSet hu₁R hx hadj_xu₁
  have hNv₁ := neighborsIn_degThreeSet_eq_singleton_of_mem_degFourOneTSet hv₁R hx hadj_xv₁
  have hNu₂ := neighborsIn_degThreeSet_eq_singleton_of_mem_degFourOneTSet hu₂R hy hadj_yu₂
  have hNv₂ := neighborsIn_degThreeSet_eq_singleton_of_mem_degFourOneTSet hv₂R hy hadj_yv₂
  have hne_12 : u₁ ≠ u₂ := fun h ↦ hxy <| Finset.singleton_injective <| by rw [← hNu₁, h, hNu₂]
  have hne_1v2 : u₁ ≠ v₂ := fun h ↦ hxy <| Finset.singleton_injective <| by rw [← hNu₁, h, hNv₂]
  have hne_v12 : v₁ ≠ u₂ := fun h ↦ hxy <| Finset.singleton_injective <| by rw [← hNv₁, h, hNu₂]
  have hne_v1v2 : v₁ ≠ v₂ := fun h ↦ hxy <| Finset.singleton_injective <| by rw [← hNv₁, h, hNv₂]
  have hsubR := degFourOneTSet_subset_compl_degThreeSet G
  let w : Fin 4 → {u // u ∈ (degThreeSet G)ᶜ} :=
    ![⟨u₁, hsubR hu₁R⟩, ⟨v₁, hsubR hv₁R⟩, ⟨u₂, hsubR hu₂R⟩, ⟨v₂, hsubR hv₂R⟩]
  have hw_inj : Function.Injective w := by
    intro i j hij
    have hval : (w i).1 = (w j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> dsimp [w] at hval
    all_goals first | rfl | exact False.elim (huv₁ hval) | exact False.elim (huv₁ hval.symm) |
      exact False.elim (huv₂ hval) | exact False.elim (huv₂ hval.symm) |
      exact False.elim (hne_12 hval) | exact False.elim (hne_12 hval.symm) |
      exact False.elim (hne_1v2 hval) | exact False.elim (hne_1v2 hval.symm) |
      exact False.elim (hne_v12 hval) | exact False.elim (hne_v12 hval.symm) |
      exact False.elim (hne_v1v2 hval) | exact False.elim (hne_v1v2 hval.symm)
  let f : Fin 4 ↪ {u // u ∈ (degThreeSet G)ᶜ} := ⟨w, hw_inj⟩
  have hdegTc_R : ∀ z ∈ degFourOneTSet G, degIn G (degThreeSet G)ᶜ z = 3 := fun z hz ↦ by
    obtain ⟨hz4, hz1⟩ := mem_degFourOneTSet.mp hz
    have hadd := degIn_add_degIn_compl G (degThreeSet G) z
    omega
  have hw_R : ∀ i : Fin 4, (f i).1 ∈ degFourOneTSet G := fun i ↦ by
    fin_cases i <;> dsimp [f, w] <;> assumption
  have hc_xy : ({x} ∩ {y} : Finset V).card = 0 := by simp [hxy]
  have hc_yx : ({y} ∩ {x} : Finset V).card = 0 := by simp [Ne.symm hxy]
  have hc_xx : ({x} ∩ {x} : Finset V).card = 1 := by simp
  have hc_yy : ({y} ∩ {y} : Finset V).card = 1 := by simp
  have hsub_eq : (schurMatrixTc G).submatrix f f = claimOneBlock4 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hd3 : degIn G (degThreeSet G)ᶜ (f i).1 = 3 := hdegTc_R _ (hw_R i)
      rw [Matrix.submatrix_apply, schurMatrixTc_diag, hd3]
      fin_cases i <;> norm_num [claimOneBlock4]
    · have hfij : f i ≠ f j := fun h ↦ hij (f.injective h)
      have hval_ne : (f i).1 ≠ (f j).1 := fun h ↦ hfij (Subtype.ext h)
      have hnadj : ¬ G.Adj (f i).1 (f j).1 := hR_indep (hw_R i) (hw_R j) hval_ne
      rw [Matrix.submatrix_apply, schurMatrixTc_offDiag G hfij]
      simp only [schurPairWeight_def, hnadj, ↓reduceIte, zero_add]
      fin_cases i <;> fin_cases j
      all_goals try exact False.elim (hij rfl)
      · change -(commonDegThreeCount G u₁ v₁ : ℝ) = claimOneBlock4 0 1
        rw [commonDegThreeCount_def, hNu₁, hNv₁, hc_xx]; norm_num [claimOneBlock4]
      · change -(commonDegThreeCount G u₁ u₂ : ℝ) = claimOneBlock4 0 2
        rw [commonDegThreeCount_def, hNu₁, hNu₂, hc_xy]; norm_num [claimOneBlock4]
      · change -(commonDegThreeCount G u₁ v₂ : ℝ) = claimOneBlock4 0 3
        rw [commonDegThreeCount_def, hNu₁, hNv₂, hc_xy]; norm_num [claimOneBlock4]
      · change -(commonDegThreeCount G v₁ u₁ : ℝ) = claimOneBlock4 1 0
        rw [commonDegThreeCount_def, hNv₁, hNu₁, hc_xx]; norm_num [claimOneBlock4]
      · change -(commonDegThreeCount G v₁ u₂ : ℝ) = claimOneBlock4 1 2
        rw [commonDegThreeCount_def, hNv₁, hNu₂, hc_xy]; norm_num [claimOneBlock4]
      · change -(commonDegThreeCount G v₁ v₂ : ℝ) = claimOneBlock4 1 3
        rw [commonDegThreeCount_def, hNv₁, hNv₂, hc_xy]; norm_num [claimOneBlock4]
      · change -(commonDegThreeCount G u₂ u₁ : ℝ) = claimOneBlock4 2 0
        rw [commonDegThreeCount_def, hNu₂, hNu₁, hc_yx]; norm_num [claimOneBlock4]
      · change -(commonDegThreeCount G u₂ v₁ : ℝ) = claimOneBlock4 2 1
        rw [commonDegThreeCount_def, hNu₂, hNv₁, hc_yx]; norm_num [claimOneBlock4]
      · change -(commonDegThreeCount G u₂ v₂ : ℝ) = claimOneBlock4 2 3
        rw [commonDegThreeCount_def, hNu₂, hNv₂, hc_yy]; norm_num [claimOneBlock4]
      · change -(commonDegThreeCount G v₂ u₁ : ℝ) = claimOneBlock4 3 0
        rw [commonDegThreeCount_def, hNv₂, hNu₁, hc_yx]; norm_num [claimOneBlock4]
      · change -(commonDegThreeCount G v₂ v₁ : ℝ) = claimOneBlock4 3 1
        rw [commonDegThreeCount_def, hNv₂, hNv₁, hc_yx]; norm_num [claimOneBlock4]
      · change -(commonDegThreeCount G v₂ u₂ : ℝ) = claimOneBlock4 3 2
        rw [commonDegThreeCount_def, hNv₂, hNu₂, hc_yy]; norm_num [claimOneBlock4]
  have hpos := pos_ascEigenvalues_submatrix_schurMatrixTc_one G hindT ha (by decide : 2 ≤ 4) f
  have heq_eig :
      ascEigenvalues ((isHermitian_schurMatrixTc G).submatrix f) ⟨1, by decide⟩ =
        ascEigenvalues isHermitian_claimOneBlock4 ⟨1, by decide⟩ := by
    congr 1
  linarith [ascEigenvalues_claimOneBlock4_one_le_zero]

/-- When $T$ is independent, $R$ is empty or independent, every $x \in T$ satisfies
$d_R(x) \le 2$, and $a(G) > 2$, we have $|R| \le |T| + 1$. -/
theorem card_degFourOneTSet_le_card_degThreeSet_add_one [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (hR : degFourOneTSet G = ∅ ∨ G.IsIndepSet (degFourOneTSet G : Set V))
    (hrx : ∀ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x ≤ 2)
    (ha : 2 < G.algebraicConnectivity) :
    (degFourOneTSet G).card ≤ (degThreeSet G).card + 1 := by
  have hR_indep : G.IsIndepSet (degFourOneTSet G : Set V) := by
    rcases hR with h_empty | h_ind
    · simp [h_empty, SimpleGraph.IsIndepSet]
    · exact h_ind
  have hTR : Disjoint (degThreeSet G) (degFourOneTSet G) :=
    Disjoint.mono_right (degFourOneTSet_subset_compl_degThreeSet G) disjoint_compl_right
  have hcardR : (degFourOneTSet G).card = ∑ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x := by
    have h1 : (degFourOneTSet G).card = ∑ u ∈ degFourOneTSet G, degIn G (degThreeSet G) u := by
      have hon : ∀ u ∈ degFourOneTSet G, degIn G (degThreeSet G) u = 1 :=
        fun u hu ↦ (mem_degFourOneTSet.mp hu).2
      rw [Finset.sum_congr rfl hon, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, ← edgeCountBetween_eq_sum_degIn_right_of_disjoint G hTR,
      edgeCountBetween_eq_sum_degIn_of_disjoint G hTR]
  let T₂ := (degThreeSet G).filter fun x ↦ degIn G (degFourOneTSet G) x = 2
  have hT₂_sub : T₂ ⊆ degThreeSet G := Finset.filter_subset _ _
  have hT₂_le1 : T₂.card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro x y hx hy
    rw [Finset.mem_filter] at hx hy
    exact eq_of_mem_degThreeSet_of_degIn_degFourOneTSet_eq_two G hindT hR_indep ha
      hx.1 hy.1 hx.2 hy.2
  have hsplit := (Finset.sum_sdiff hT₂_sub (f := fun x ↦ degIn G (degFourOneTSet G) x)).symm
  have hsum_T₂ : ∑ x ∈ T₂, degIn G (degFourOneTSet G) x = 2 * T₂.card := by
    have h2 : ∀ x ∈ T₂, degIn G (degFourOneTSet G) x = 2 := fun x hx ↦ (Finset.mem_filter.mp hx).2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_rest : ∑ x ∈ degThreeSet G \ T₂, degIn G (degFourOneTSet G) x ≤
      (degThreeSet G \ T₂).card := by
    calc
      ∑ x ∈ degThreeSet G \ T₂, degIn G (degFourOneTSet G) x ≤
          ∑ _x ∈ degThreeSet G \ T₂, 1 := Finset.sum_le_sum fun x hx ↦ by
        dsimp [T₂] at hx
        rw [Finset.mem_sdiff, Finset.mem_filter] at hx
        have hle := hrx x hx.1
        have hne2 : degIn G (degFourOneTSet G) x ≠ 2 := fun h2 ↦ hx.2 ⟨hx.1, h2⟩
        omega
      _ = (degThreeSet G \ T₂).card := by simp
  have hcard_part := Finset.card_sdiff_add_card_eq_card hT₂_sub
  omega

end ClaimOne

/-! ### 3. Claims 2 & 3: Nonemptiness of $H, U$ and Excess-Degree Bounds -/

section ClaimsTwoAndThree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The subset $U = \{u \in H : d_{T^c}(u) \le 2\}$ of vertices of degree at least $5$ having at
most $2$ neighbors in $T^c = (\mathrm{degThreeSet}(G))^c$. -/
def lowTcHighDegSet (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (highDegSet G).filter fun u ↦ degIn G (degThreeSet G)ᶜ u ≤ 2

/-- Definitional unfolding of `lowTcHighDegSet`. -/
lemma lowTcHighDegSet_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowTcHighDegSet G = (highDegSet G).filter fun u ↦ degIn G (degThreeSet G)ᶜ u ≤ 2 :=
  rfl

/-- Membership in `lowTcHighDegSet G`. -/
@[simp, grind =]
lemma mem_lowTcHighDegSet {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} :
    u ∈ lowTcHighDegSet G ↔ 5 ≤ G.degree u ∧ degIn G (degThreeSet G)ᶜ u ≤ 2 := by
  simp [lowTcHighDegSet]

/-- `lowTcHighDegSet G` is contained in `highDegSet G`. -/
lemma lowTcHighDegSet_subset_highDegSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowTcHighDegSet G ⊆ highDegSet G :=
  Finset.filter_subset _ _

/-- `lowTcHighDegSet G` is contained in `(degThreeSet G)ᶜ`. -/
lemma lowTcHighDegSet_subset_compl_degThreeSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowTcHighDegSet G ⊆ (degThreeSet G)ᶜ :=
  (lowTcHighDegSet_subset_highDegSet G).trans (highDegSet_subset_compl_degThreeSet G)

/-- The stratum $U_i = \{u \in U : d_{T^c}(u) = i\}$ of `lowTcHighDegSet G`. -/
def lowTcHighDegPart (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) : Finset V :=
  (lowTcHighDegSet G).filter fun u ↦ degIn G (degThreeSet G)ᶜ u = i

/-- Definitional unfolding of `lowTcHighDegPart`. -/
lemma lowTcHighDegPart_def (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    lowTcHighDegPart G i = (lowTcHighDegSet G).filter fun u ↦ degIn G (degThreeSet G)ᶜ u = i :=
  rfl

/-- Membership in `lowTcHighDegPart G i`. -/
@[simp, grind =]
lemma mem_lowTcHighDegPart {G : SimpleGraph V} [DecidableRel G.Adj] {i : ℕ} {u : V} :
    u ∈ lowTcHighDegPart G i ↔ u ∈ lowTcHighDegSet G ∧ degIn G (degThreeSet G)ᶜ u = i :=
  Finset.mem_filter

/-- Distinct strata `lowTcHighDegPart G i` and `lowTcHighDegPart G j` are disjoint. -/
lemma disjoint_lowTcHighDegPart (G : SimpleGraph V) [DecidableRel G.Adj] {i j : ℕ} (hij : i ≠ j) :
    Disjoint (lowTcHighDegPart G i) (lowTcHighDegPart G j) := by
  rw [Finset.disjoint_left]
  intro u hui huj
  rw [mem_lowTcHighDegPart] at hui huj
  exact hij (hui.2.symm.trans huj.2)

/-- Partition of `lowTcHighDegSet G` into $U_0 \cup U_1 \cup U_2$. -/
theorem lowTcHighDegSet_eq_union_parts (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowTcHighDegSet G =
      lowTcHighDegPart G 0 ∪ lowTcHighDegPart G 1 ∪ lowTcHighDegPart G 2 := by
  ext u
  simp only [Finset.mem_union, mem_lowTcHighDegPart, mem_lowTcHighDegSet]
  omega

/-- Cardinality decomposition $|U| = l_0 + l_1 + l_2$. -/
theorem card_lowTcHighDegSet_eq_add_parts (G : SimpleGraph V) [DecidableRel G.Adj] :
    (lowTcHighDegSet G).card =
      (lowTcHighDegPart G 0).card + (lowTcHighDegPart G 1).card +
        (lowTcHighDegPart G 2).card := by
  have h01 := disjoint_lowTcHighDegPart G (by decide : 0 ≠ 1)
  have h02 := disjoint_lowTcHighDegPart G (by decide : 0 ≠ 2)
  have h12 := disjoint_lowTcHighDegPart G (by decide : 1 ≠ 2)
  have h01_2 : Disjoint (lowTcHighDegPart G 0 ∪ lowTcHighDegPart G 1) (lowTcHighDegPart G 2) :=
    Finset.disjoint_union_left.mpr ⟨h02, h12⟩
  conv_lhs => rw [lowTcHighDegSet_eq_union_parts G]
  rw [Finset.card_union_of_disjoint h01_2, Finset.card_union_of_disjoint h01]

/-- Sum of $d_{T^c}(u)$ over $u \in U$: $\sum_{u \in U} d_{T^c}(u) = l_1 + 2 l_2$. -/
theorem sum_degIn_compl_lowTcHighDegSet (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u ∈ lowTcHighDegSet G, degIn G (degThreeSet G)ᶜ u =
      (lowTcHighDegPart G 1).card + 2 * (lowTcHighDegPart G 2).card := by
  have h01 := disjoint_lowTcHighDegPart G (by decide : 0 ≠ 1)
  have h02 := disjoint_lowTcHighDegPart G (by decide : 0 ≠ 2)
  have h12 := disjoint_lowTcHighDegPart G (by decide : 1 ≠ 2)
  have h01_2 : Disjoint (lowTcHighDegPart G 0 ∪ lowTcHighDegPart G 1) (lowTcHighDegPart G 2) :=
    Finset.disjoint_union_left.mpr ⟨h02, h12⟩
  conv_lhs => rw [lowTcHighDegSet_eq_union_parts G]
  rw [Finset.sum_union h01_2, Finset.sum_union h01]
  have hs0 : ∑ u ∈ lowTcHighDegPart G 0, degIn G (degThreeSet G)ᶜ u = 0 :=
    Finset.sum_eq_zero fun u hu ↦ (mem_lowTcHighDegPart.mp hu).2
  have hs1 : ∑ u ∈ lowTcHighDegPart G 1, degIn G (degThreeSet G)ᶜ u =
      (lowTcHighDegPart G 1).card := by
    rw [Finset.sum_congr rfl fun u hu ↦ (mem_lowTcHighDegPart.mp hu).2, Finset.sum_const,
      smul_eq_mul, mul_one]
  have hs2 : ∑ u ∈ lowTcHighDegPart G 2, degIn G (degThreeSet G)ᶜ u =
      2 * (lowTcHighDegPart G 2).card := by
    rw [Finset.sum_congr rfl fun u hu ↦ (mem_lowTcHighDegPart.mp hu).2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  omega

/-- Cross-edge decomposition $3 |T| = |R| + \sum_{u \in H} d_T(u)$ when $\delta(G) \ge 3$, $T$ is
independent, and every degree-$4$ vertex in $T^c$ has at most one neighbor in $T$. -/
theorem three_mul_card_degThreeSet_eq_card_degFourOneTSet_add_sum_highDegSet (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg3 : ∀ v : V, 3 ≤ G.degree v)
    (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (hdeg4 : ∀ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 → degIn G (degThreeSet G) u ≤ 1) :
    3 * (degThreeSet G).card =
      (degFourOneTSet G).card + ∑ u ∈ highDegSet G, degIn G (degThreeSet G) u := by
  have h3t : 3 * (degThreeSet G).card = ∑ u ∈ (degThreeSet G)ᶜ, degIn G (degThreeSet G) u := by
    rw [← edgeCountBetween_degThreeSet_compl_of_isIndepSet G hindT,
      edgeCountBetween_eq_sum_degIn_right_of_disjoint G disjoint_compl_right]
  have hsub : degFourOneTSet G ∪ highDegSet G ⊆ (degThreeSet G)ᶜ :=
    Finset.union_subset (degFourOneTSet_subset_compl_degThreeSet G)
      (highDegSet_subset_compl_degThreeSet G)
  have hzero : ∀ u ∈ (degThreeSet G)ᶜ, u ∉ degFourOneTSet G ∪ highDegSet G →
      degIn G (degThreeSet G) u = 0 := by
    intro u huTc hnot
    rw [Finset.mem_union, mem_degFourOneTSet, mem_highDegSet] at hnot
    push Not at hnot
    have hne3 : G.degree u ≠ 3 := by simpa [mem_degThreeSet] using huTc
    have h3 := hdeg3 u
    have hdeg_eq4 : G.degree u = 4 := by omega
    have hle1 := hdeg4 u huTc hdeg_eq4
    have hne1 := hnot.1 hdeg_eq4
    omega
  rw [h3t, ← Finset.sum_subset hsub hzero,
    Finset.sum_union (disjoint_degFourOneTSet_highDegSet G)]
  have hR_sum : ∑ u ∈ degFourOneTSet G, degIn G (degThreeSet G) u = (degFourOneTSet G).card := by
    rw [Finset.sum_congr rfl fun u hu ↦ (mem_degFourOneTSet.mp hu).2, Finset.sum_const,
      smul_eq_mul, mul_one]
  rw [hR_sum]

/-- Additive degree-sum identity on $U$:
$(\sum_{u \in U} d_T(u)) + l_1 + 2 l_2 = (\sum_{u \in U} (d(u) - 4)) + 4 |U|$. -/
theorem sum_degIn_degThreeSet_lowTcHighDegSet_add (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u ∈ lowTcHighDegSet G, degIn G (degThreeSet G) u) +
        (lowTcHighDegPart G 1).card + 2 * (lowTcHighDegPart G 2).card =
      (∑ u ∈ lowTcHighDegSet G, (G.degree u - 4)) + 4 * (lowTcHighDegSet G).card := by
  have hsum_deg :
      (∑ u ∈ lowTcHighDegSet G, degIn G (degThreeSet G) u) +
          ∑ u ∈ lowTcHighDegSet G, degIn G (degThreeSet G)ᶜ u =
        ∑ u ∈ lowTcHighDegSet G, G.degree u := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ degIn_add_degIn_compl G (degThreeSet G) u
  have hexcess :
      (∑ u ∈ lowTcHighDegSet G, (G.degree u - 4)) + 4 * (lowTcHighDegSet G).card =
        ∑ u ∈ lowTcHighDegSet G, G.degree u := by
    have h4 : 4 * (lowTcHighDegSet G).card = ∑ _u ∈ lowTcHighDegSet G, 4 := by simp [mul_comm]
    rw [h4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have h5 : 5 ≤ G.degree u := (mem_lowTcHighDegSet.mp hu).1
    omega
  rw [sum_degIn_compl_lowTcHighDegSet G] at hsum_deg
  omega

/-- Upper bound on $T$-degrees over $H \setminus U$:
$\sum_{u \in H \setminus U} d_T(u) \le 2 \sum_{u \in H \setminus U} (d(u) - 4)$. -/
theorem sum_degIn_degThreeSet_highDegSet_sdiff_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u ∈ highDegSet G \ lowTcHighDegSet G, degIn G (degThreeSet G) u ≤
      2 * ∑ u ∈ highDegSet G \ lowTcHighDegSet G, (G.degree u - 4) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  rw [Finset.mem_sdiff, mem_highDegSet, mem_lowTcHighDegSet] at hu
  have h5 : 5 ≤ G.degree u := hu.1
  have hge3 : 3 ≤ degIn G (degThreeSet G)ᶜ u := by omega
  have hadd := degIn_add_degIn_compl G (degThreeSet G) u
  omega

/-- Excess-degree upper bound on $U$:
$(\sum_{u \in U} (d(u) - 4)) + 15 + l_1 + 2 l_2 \le 4 |U|$. -/
theorem sum_lowTcHighDegSet_degree_sub_four_bound [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg3 : ∀ v : V, 3 ≤ G.degree v)
    (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (hdeg4 : ∀ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 → degIn G (degThreeSet G) u ≤ 1)
    (hR : degFourOneTSet G = ∅ ∨ G.IsIndepSet (degFourOneTSet G : Set V))
    (hrx : ∀ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x ≤ 2)
    (ha : 2 < G.algebraicConnectivity) :
    (∑ u ∈ lowTcHighDegSet G, (G.degree u - 4)) + 15 +
        (lowTcHighDegPart G 1).card + 2 * (lowTcHighDegPart G 2).card ≤
      4 * (lowTcHighDegSet G).card := by
  have ht8 := eight_le_card_degThreeSet G Fintype.one_lt_card hm hdeg3
  have hclaim1 := card_degFourOneTSet_le_card_degThreeSet_add_one G hindT hR hrx ha
  have hcross :=
    three_mul_card_degThreeSet_eq_card_degFourOneTSet_add_sum_highDegSet G hdeg3 hindT hdeg4
  have hUH := lowTcHighDegSet_subset_highDegSet G
  have hsplit_dT :=
    (Finset.sum_sdiff hUH (f := fun u ↦ degIn G (degThreeSet G) u)).symm
  have hsplit_ex :
      (∑ u ∈ highDegSet G \ lowTcHighDegSet G, (G.degree u - 4)) +
          ∑ u ∈ lowTcHighDegSet G, (G.degree u - 4) =
        (degThreeSet G).card - 8 := by
    rw [Finset.sum_sdiff hUH, sum_highDegSet_degree_sub_four_eq G Fintype.one_lt_card hm hdeg3]
  have hdegU := sum_degIn_degThreeSet_lowTcHighDegSet_add G
  have hdegHU := sum_degIn_degThreeSet_highDegSet_sdiff_le G
  omega

/-- Weighted stratum lower bound $15 \le 3 l_0 + 2 l_1 + l_2$ on `lowTcHighDegPart G`. -/
theorem fifteen_le_three_mul_card_lowTcHighDegPart [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg3 : ∀ v : V, 3 ≤ G.degree v)
    (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (hdeg4 : ∀ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 → degIn G (degThreeSet G) u ≤ 1)
    (hR : degFourOneTSet G = ∅ ∨ G.IsIndepSet (degFourOneTSet G : Set V))
    (hrx : ∀ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x ≤ 2)
    (ha : 2 < G.algebraicConnectivity) :
    15 ≤ 3 * (lowTcHighDegPart G 0).card + 2 * (lowTcHighDegPart G 1).card +
      (lowTcHighDegPart G 2).card := by
  have hex := sum_lowTcHighDegSet_degree_sub_four_bound G hm hdeg3 hindT hdeg4 hR hrx ha
  have hcard_le_ex : (lowTcHighDegSet G).card ≤ ∑ u ∈ lowTcHighDegSet G, (G.degree u - 4) := by
    calc
      (lowTcHighDegSet G).card = ∑ _u ∈ lowTcHighDegSet G, 1 := by simp
      _ ≤ ∑ u ∈ lowTcHighDegSet G, (G.degree u - 4) := Finset.sum_le_sum fun u hu ↦ by
        have h5 := (mem_lowTcHighDegSet.mp hu).1
        omega
  have hl := card_lowTcHighDegSet_eq_add_parts G
  omega

/-- Lower bound $5 \le |U|$ deduced from $15 \le 3 l_0 + 2 l_1 + l_2 \le 3 |U|$. -/
theorem five_le_card_lowTcHighDegSet [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg3 : ∀ v : V, 3 ≤ G.degree v) (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (hdeg4 : ∀ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 → degIn G (degThreeSet G) u ≤ 1)
    (hR : degFourOneTSet G = ∅ ∨ G.IsIndepSet (degFourOneTSet G : Set V))
    (hrx : ∀ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x ≤ 2)
    (ha : 2 < G.algebraicConnectivity) :
    5 ≤ (lowTcHighDegSet G).card := by
  have h15 := fifteen_le_three_mul_card_lowTcHighDegPart G hm hdeg3 hindT hdeg4 hR hrx ha
  have hl := card_lowTcHighDegSet_eq_add_parts G
  omega

/-- Both `highDegSet G` and `lowTcHighDegSet G` are nonempty under $a(G) > 2$. -/
theorem highDegSet_nonempty_and_lowTcHighDegSet_nonempty [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg3 : ∀ v : V, 3 ≤ G.degree v)
    (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (hdeg4 : ∀ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 → degIn G (degThreeSet G) u ≤ 1)
    (hR : degFourOneTSet G = ∅ ∨ G.IsIndepSet (degFourOneTSet G : Set V))
    (hrx : ∀ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x ≤ 2)
    (ha : 2 < G.algebraicConnectivity) :
    (highDegSet G).Nonempty ∧ (lowTcHighDegSet G).Nonempty := by
  have h5 := five_le_card_lowTcHighDegSet G hm hdeg3 hindT hdeg4 hR hrx ha
  have hU_ne : (lowTcHighDegSet G).Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨hU_ne.mono (lowTcHighDegSet_subset_highDegSet G), hU_ne⟩

end ClaimsTwoAndThree

/-! ### 4. $2 \times 2$ Principal Submatrix Determinant Bound and Weight Table -/

section TwoByTwoDetBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma det_neg_of_isHermitian_fin_two {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsHermitian)
    (h00 : S 0 0 ≤ 0) (h11 : S 1 1 ≤ 0)
    (hpos : 0 < ascEigenvalues hS ⟨1, by decide⟩) :
    S.det < 0 := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm
  let τ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  let σ : Fin 2 ≃ Fin 2 := (e.trans Fin.revPerm).trans τ
  let g : Fin 2 → ℝ := fun k ↦ ascEigenvalues hS (τ.symm k)
  have heig_eq : ∀ i : Fin 2, hS.eigenvalues i = g (σ i) := fun i ↦ by
    simp [g, σ, τ, e, Matrix.IsHermitian.eigenvalues, ascEigenvalues_apply]
  have hg0 : g 0 = ascEigenvalues hS ⟨0, by decide⟩ := rfl
  have hg1 : g 1 = ascEigenvalues hS ⟨1, by decide⟩ := rfl
  have htr : S.trace = ascEigenvalues hS ⟨0, by decide⟩ + ascEigenvalues hS ⟨1, by decide⟩ := by
    rw [hS.trace_eq_sum_eigenvalues]
    simp_rw [RCLike.ofReal_real_eq_id, id_eq, heig_eq]
    rw [Fintype.sum_equiv σ _ g (fun _ ↦ rfl), Fin.sum_univ_two, hg0, hg1]
  have hdet : S.det = ascEigenvalues hS ⟨0, by decide⟩ * ascEigenvalues hS ⟨1, by decide⟩ := by
    rw [hS.det_eq_prod_eigenvalues]
    simp_rw [RCLike.ofReal_real_eq_id, id_eq, heig_eq]
    rw [Fintype.prod_equiv σ _ g (fun _ ↦ rfl), Fin.prod_univ_two, hg0, hg1]
  have htr_le : S.trace ≤ 0 := by
    rw [Matrix.trace_fin_two]
    linarith
  have hneg0 : ascEigenvalues hS ⟨0, by decide⟩ < 0 := by linarith
  rw [hdet]
  exact mul_neg_of_neg_of_pos hneg0 hpos

/-- Strict determinant inequality `(2 - d_{T^c}(u)) * (2 - d_{T^c}(v)) < w_{uv}^2` for distinct
vertices $u, v \in U$ when $T$ is independent and $a(G) > 2$. -/
theorem mul_two_sub_degIn_lt_schurPairWeight_sq [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (ha : 2 < G.algebraicConnectivity) {u v : V} (hu : u ∈ lowTcHighDegSet G)
    (hv : v ∈ lowTcHighDegSet G) (huv : u ≠ v) :
    (2 - degIn G (degThreeSet G)ᶜ u) * (2 - degIn G (degThreeSet G)ᶜ v) <
      schurPairWeight G u v ^ 2 := by
  have huTc : u ∈ (degThreeSet G)ᶜ := lowTcHighDegSet_subset_compl_degThreeSet G hu
  have hvTc : v ∈ (degThreeSet G)ᶜ := lowTcHighDegSet_subset_compl_degThreeSet G hv
  have hdu_le : degIn G (degThreeSet G)ᶜ u ≤ 2 := (mem_lowTcHighDegSet.mp hu).2
  have hdv_le : degIn G (degThreeSet G)ᶜ v ≤ 2 := (mem_lowTcHighDegSet.mp hv).2
  let w : Fin 2 → {z // z ∈ (degThreeSet G)ᶜ} := ![⟨u, huTc⟩, ⟨v, hvTc⟩]
  have hw_inj : Function.Injective w := by
    intro i j hij
    have hval : (w i).1 = (w j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> dsimp [w] at hval
    · rfl
    · exact False.elim (huv hval)
    · exact False.elim (huv hval.symm)
    · rfl
  let f : Fin 2 ↪ {z // z ∈ (degThreeSet G)ᶜ} := ⟨w, hw_inj⟩
  let hS := (isHermitian_schurMatrixTc G).submatrix f
  have hpos := pos_ascEigenvalues_submatrix_schurMatrixTc_one G hindT ha (by decide : 2 ≤ 2) f
  have hf0 : (f 0).1 = u := rfl
  have hf1 : (f 1).1 = v := rfl
  have hS00 : ((schurMatrixTc G).submatrix f f) 0 0 =
      -((2 - degIn G (degThreeSet G)ᶜ u : ℕ) : ℝ) := by
    rw [Matrix.submatrix_apply, schurMatrixTc_diag, hf0, Nat.cast_sub hdu_le, Nat.cast_ofNat]
    ring
  have hS11 : ((schurMatrixTc G).submatrix f f) 1 1 =
      -((2 - degIn G (degThreeSet G)ᶜ v : ℕ) : ℝ) := by
    rw [Matrix.submatrix_apply, schurMatrixTc_diag, hf1, Nat.cast_sub hdv_le, Nat.cast_ofNat]
    ring
  have hf01 : f 0 ≠ f 1 := fun h ↦ huv (congrArg Subtype.val h)
  have hS01 : ((schurMatrixTc G).submatrix f f) 0 1 = -(schurPairWeight G u v : ℝ) := by
    simpa [Matrix.submatrix_apply, hf0, hf1] using schurMatrixTc_offDiag G hf01
  have hS10 : ((schurMatrixTc G).submatrix f f) 1 0 = -(schurPairWeight G u v : ℝ) := by
    have h := schurMatrixTc_offDiag G hf01.symm
    simpa [Matrix.submatrix_apply, hf0, hf1, schurPairWeight_comm G v u] using h
  have h00_le : ((schurMatrixTc G).submatrix f f) 0 0 ≤ 0 := by rw [hS00]; linarith
  have h11_le : ((schurMatrixTc G).submatrix f f) 1 1 ≤ 0 := by rw [hS11]; linarith
  have hdet_neg := det_neg_of_isHermitian_fin_two hS h00_le h11_le hpos
  rw [Matrix.det_fin_two, hS00, hS11, hS01, hS10] at hdet_neg
  have hreal :
      ((2 - degIn G (degThreeSet G)ᶜ u : ℕ) : ℝ) *
          ((2 - degIn G (degThreeSet G)ᶜ v : ℕ) : ℝ) <
        (schurPairWeight G u v : ℝ) ^ 2 := by
    nlinarith
  exact_mod_cast hreal

private lemma le_schurPairWeight_of_mem_part [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (ha : 2 < G.algebraicConnectivity) {i j k : ℕ} {u v : V}
    (hu : u ∈ lowTcHighDegPart G i) (hv : v ∈ lowTcHighDegPart G j) (huv : u ≠ v)
    (hk : k ^ 2 ≤ (2 - i) * (2 - j)) :
    k + 1 ≤ schurPairWeight G u v := by
  obtain ⟨huU, hdu⟩ := mem_lowTcHighDegPart.mp hu
  obtain ⟨hvU, hdv⟩ := mem_lowTcHighDegPart.mp hv
  have hlt := mul_two_sub_degIn_lt_schurPairWeight_sq G hindT ha huU hvU huv
  rw [hdu, hdv] at hlt
  by_contra hle
  have hwk : schurPairWeight G u v ≤ k := by omega
  nlinarith

/-- Weight table entry $(0, 0)$: for distinct $u, v \in U_0$, $3 \le w_{uv}$. -/
theorem three_le_schurPairWeight_of_mem_part_zero [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (ha : 2 < G.algebraicConnectivity) {u v : V} (hu : u ∈ lowTcHighDegPart G 0)
    (hv : v ∈ lowTcHighDegPart G 0) (huv : u ≠ v) :
    3 ≤ schurPairWeight G u v :=
  le_schurPairWeight_of_mem_part G hindT ha hu hv huv (by decide : 2 ^ 2 ≤ (2 - 0) * (2 - 0))

/-- Weight table entry $(0, 1)$: for $u \in U_0$ and $v \in U_1$, $2 \le w_{uv}$. -/
theorem two_le_schurPairWeight_of_mem_part_zero_one [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (ha : 2 < G.algebraicConnectivity) {u v : V} (hu : u ∈ lowTcHighDegPart G 0)
    (hv : v ∈ lowTcHighDegPart G 1) :
    2 ≤ schurPairWeight G u v := by
  have huv : u ≠ v := fun heq ↦
    Finset.disjoint_left.mp (disjoint_lowTcHighDegPart G (by decide : 0 ≠ 1)) hu (heq ▸ hv)
  exact le_schurPairWeight_of_mem_part G hindT ha hu hv huv
    (by decide : 1 ^ 2 ≤ (2 - 0) * (2 - 1))

/-- Weight table entry $(1, 1)$: for distinct $u, v \in U_1$, $2 \le w_{uv}$. -/
theorem two_le_schurPairWeight_of_mem_part_one [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (ha : 2 < G.algebraicConnectivity) {u v : V} (hu : u ∈ lowTcHighDegPart G 1)
    (hv : v ∈ lowTcHighDegPart G 1) (huv : u ≠ v) :
    2 ≤ schurPairWeight G u v :=
  le_schurPairWeight_of_mem_part G hindT ha hu hv huv (by decide : 1 ^ 2 ≤ (2 - 1) * (2 - 1))

/-- General weight table bound: for any distinct $u, v \in U$, $1 \le w_{uv}$. -/
theorem one_le_schurPairWeight_of_mem_lowTcHighDegSet [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (ha : 2 < G.algebraicConnectivity) {u v : V} (hu : u ∈ lowTcHighDegSet G)
    (hv : v ∈ lowTcHighDegSet G) (huv : u ≠ v) :
    1 ≤ schurPairWeight G u v := by
  have hlt := mul_two_sub_degIn_lt_schurPairWeight_sq G hindT ha hu hv huv
  by_contra hle
  have hw0 : schurPairWeight G u v = 0 := by omega
  rw [hw0] at hlt
  omega

end TwoByTwoDetBound

/-! ### 5. Double-Counting Weight Sums, Quadratic Form, and Final Theorem -/

section FinalTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma sum_offDiag_eq_sum_ite {α : Type*} [AddCommMonoid α] (S : Finset V)
    (f : V → V → α) :
    ∑ uv ∈ S.offDiag, f uv.1 uv.2 = ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then f u v else 0 := by
  have hset : S.offDiag = (S ×ˢ S).filter (fun uv ↦ uv.1 ≠ uv.2) := by
    ext ⟨u, v⟩
    simp [Finset.mem_offDiag, and_assoc]
  rw [hset, Finset.sum_filter, Finset.sum_product]

omit [Fintype V] in
private lemma sum_offDiag_ge_const_mul {S : Finset V} {f : V → V → ℕ} {c : ℕ}
    (hc : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c ≤ f u v) :
    c * (S.card * (S.card - 1)) ≤ ∑ u ∈ S, ∑ v ∈ S, if u ≠ v then f u v else 0 := by
  rw [← sum_offDiag_eq_sum_ite]
  calc
    c * (S.card * (S.card - 1)) = c * S.offDiag.card := by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    _ = ∑ _uv ∈ S.offDiag, c := by simp [mul_comm]
    _ ≤ ∑ uv ∈ S.offDiag, f uv.1 uv.2 := Finset.sum_le_sum fun uv huv ↦ by
      rw [Finset.mem_offDiag] at huv
      exact hc uv.1 huv.1 uv.2 huv.2.1 huv.2.2

omit [Fintype V] in
private lemma sum_disjoint_ge_const_mul {A B : Finset V} (hAB : Disjoint A B) {f : V → V → ℕ}
    {c : ℕ} (hc : ∀ u ∈ A, ∀ v ∈ B, c ≤ f u v) :
    c * A.card * B.card ≤ ∑ u ∈ A, ∑ v ∈ B, if u ≠ v then f u v else 0 := by
  calc
    c * A.card * B.card = ∑ _u ∈ A, ∑ _v ∈ B, c := by
      simp [Finset.sum_const, smul_eq_mul, mul_left_comm, mul_comm]
    _ ≤ ∑ u ∈ A, ∑ v ∈ B, if u ≠ v then f u v else 0 :=
      Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ by
        have huv : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hAB hu (heq ▸ hv)
        simp [huv, hc u hu v hv]

/-- Ordered-pair lower bound on $\sum_{(u, v) \in U.\mathrm{offDiag}} w_{uv}$ in terms of the
stratum sizes $l_0, l_1, l_2$. -/
theorem offDiag_schurPairWeight_lower_bound [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (ha : 2 < G.algebraicConnectivity) :
    let l₀ := (lowTcHighDegPart G 0).card
    let l₁ := (lowTcHighDegPart G 1).card
    let l₂ := (lowTcHighDegPart G 2).card
    3 * (l₀ * (l₀ - 1)) + 4 * l₀ * l₁ + 2 * l₀ * l₂ + 2 * (l₁ * (l₁ - 1)) +
        2 * l₁ * l₂ + l₂ * (l₂ - 1) ≤
      ∑ uv ∈ (lowTcHighDegSet G).offDiag, schurPairWeight G uv.1 uv.2 := by
  intro l₀ l₁ l₂
  let U₀ := lowTcHighDegPart G 0
  let U₁ := lowTcHighDegPart G 1
  let U₂ := lowTcHighDegPart G 2
  let g : V → V → ℕ := fun u v ↦ if u ≠ v then schurPairWeight G u v else 0
  have h01 : Disjoint U₀ U₁ := disjoint_lowTcHighDegPart G (by decide : 0 ≠ 1)
  have h02 : Disjoint U₀ U₂ := disjoint_lowTcHighDegPart G (by decide : 0 ≠ 2)
  have h12 : Disjoint U₁ U₂ := disjoint_lowTcHighDegPart G (by decide : 1 ≠ 2)
  have h01_2 : Disjoint (U₀ ∪ U₁) U₂ := Finset.disjoint_union_left.mpr ⟨h02, h12⟩
  have hsplit : ∀ h : V → ℕ,
      ∑ u ∈ lowTcHighDegSet G, h u = (∑ u ∈ U₀, h u) + (∑ u ∈ U₁, h u) + ∑ u ∈ U₂, h u := by
    intro h
    rw [lowTcHighDegSet_eq_union_parts G, Finset.sum_union h01_2, Finset.sum_union h01]
  have hoff :
      (∑ uv ∈ (lowTcHighDegSet G).offDiag, schurPairWeight G uv.1 uv.2) =
        ∑ u ∈ lowTcHighDegSet G, ∑ v ∈ lowTcHighDegSet G, g u v :=
    sum_offDiag_eq_sum_ite (lowTcHighDegSet G) (schurPairWeight G)
  rw [hoff, hsplit (fun u ↦ ∑ v ∈ lowTcHighDegSet G, g u v)]
  have hinner_split : ∀ u : V,
      ∑ v ∈ lowTcHighDegSet G, g u v = (∑ v ∈ U₀, g u v) + (∑ v ∈ U₁, g u v) + ∑ v ∈ U₂, g u v :=
    fun u ↦ hsplit (g u)
  simp_rw [hinner_split, Finset.sum_add_distrib]
  have hb00 : 3 * (l₀ * (l₀ - 1)) ≤ ∑ u ∈ U₀, ∑ v ∈ U₀, g u v :=
    sum_offDiag_ge_const_mul fun u hu v hv huv ↦
      three_le_schurPairWeight_of_mem_part_zero G hindT ha hu hv huv
  have hb11 : 2 * (l₁ * (l₁ - 1)) ≤ ∑ u ∈ U₁, ∑ v ∈ U₁, g u v :=
    sum_offDiag_ge_const_mul fun u hu v hv huv ↦
      two_le_schurPairWeight_of_mem_part_one G hindT ha hu hv huv
  have hb22 : 1 * (l₂ * (l₂ - 1)) ≤ ∑ u ∈ U₂, ∑ v ∈ U₂, g u v :=
    sum_offDiag_ge_const_mul fun u hu v hv huv ↦
      one_le_schurPairWeight_of_mem_lowTcHighDegSet G hindT ha
        (mem_lowTcHighDegPart.mp hu).1 (mem_lowTcHighDegPart.mp hv).1 huv
  have hb01 : 2 * l₀ * l₁ ≤ ∑ u ∈ U₀, ∑ v ∈ U₁, g u v :=
    sum_disjoint_ge_const_mul h01 fun u hu v hv ↦
      two_le_schurPairWeight_of_mem_part_zero_one G hindT ha hu hv
  have hb10 : 2 * l₁ * l₀ ≤ ∑ u ∈ U₁, ∑ v ∈ U₀, g u v :=
    sum_disjoint_ge_const_mul h01.symm fun u hu v hv ↦ by
      rw [schurPairWeight_comm]
      exact two_le_schurPairWeight_of_mem_part_zero_one G hindT ha hv hu
  have hb02 : 1 * l₀ * l₂ ≤ ∑ u ∈ U₀, ∑ v ∈ U₂, g u v :=
    sum_disjoint_ge_const_mul h02 fun u hu v hv ↦
      one_le_schurPairWeight_of_mem_lowTcHighDegSet G hindT ha
        (mem_lowTcHighDegPart.mp hu).1 (mem_lowTcHighDegPart.mp hv).1
        (fun heq ↦ Finset.disjoint_left.mp h02 hu (heq ▸ hv))
  have hb20 : 1 * l₂ * l₀ ≤ ∑ u ∈ U₂, ∑ v ∈ U₀, g u v :=
    sum_disjoint_ge_const_mul h02.symm fun u hu v hv ↦
      one_le_schurPairWeight_of_mem_lowTcHighDegSet G hindT ha
        (mem_lowTcHighDegPart.mp hu).1 (mem_lowTcHighDegPart.mp hv).1
        (fun heq ↦ Finset.disjoint_left.mp h02.symm hu (heq ▸ hv))
  have hb12 : 1 * l₁ * l₂ ≤ ∑ u ∈ U₁, ∑ v ∈ U₂, g u v :=
    sum_disjoint_ge_const_mul h12 fun u hu v hv ↦
      one_le_schurPairWeight_of_mem_lowTcHighDegSet G hindT ha
        (mem_lowTcHighDegPart.mp hu).1 (mem_lowTcHighDegPart.mp hv).1
        (fun heq ↦ Finset.disjoint_left.mp h12 hu (heq ▸ hv))
  have hb21 : 1 * l₂ * l₁ ≤ ∑ u ∈ U₂, ∑ v ∈ U₁, g u v :=
    sum_disjoint_ge_const_mul h12.symm fun u hu v hv ↦
      one_le_schurPairWeight_of_mem_lowTcHighDegSet G hindT ha
        (mem_lowTcHighDegPart.mp hu).1 (mem_lowTcHighDegPart.mp hv).1
        (fun heq ↦ Finset.disjoint_left.mp h12.symm hu (heq ▸ hv))
  have hc01 : 2 * l₁ * l₀ = 2 * l₀ * l₁ := by ring
  have hc02 : 1 * l₂ * l₀ = l₀ * l₂ := by ring
  have hc12 : 1 * l₂ * l₁ = l₁ * l₂ := by ring
  have hc02' : 1 * l₀ * l₂ = l₀ * l₂ := by ring
  have hc12' : 1 * l₁ * l₂ = l₁ * l₂ := by ring
  have hc22' : 1 * (l₂ * (l₂ - 1)) = l₂ * (l₂ - 1) := by ring
  linarith

private lemma sum_offDiag_adj_le_lowTcHighDegPart (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ uv ∈ (lowTcHighDegSet G).offDiag, (if G.Adj uv.1 uv.2 then 1 else 0) ≤
      (lowTcHighDegPart G 1).card + 2 * (lowTcHighDegPart G 2).card := by
  let U := lowTcHighDegSet G
  have heq :
      (∑ uv ∈ U.offDiag, (if G.Adj uv.1 uv.2 then 1 else 0)) = ∑ u ∈ U, degIn G U u := by
    rw [sum_offDiag_eq_sum_ite U (fun u v ↦ if G.Adj u v then 1 else 0)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [degIn_def, neighborsIn_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  rw [heq, ← sum_degIn_compl_lowTcHighDegSet G]
  exact Finset.sum_le_sum fun u _ ↦ degIn_mono (lowTcHighDegSet_subset_compl_degThreeSet G) u

private lemma sum_offDiag_commonDegThreeCount_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ uv ∈ (lowTcHighDegSet G).offDiag, commonDegThreeCount G uv.1 uv.2 ≤
      2 * ∑ u ∈ lowTcHighDegSet G, degIn G (degThreeSet G) u := by
  let U := lowTcHighDegSet G
  let T := degThreeSet G
  have hpoint : ∀ uv : V × V,
      commonDegThreeCount G uv.1 uv.2 =
        ∑ x ∈ T, if G.Adj x uv.1 ∧ G.Adj x uv.2 then 1 else 0 := fun uv ↦ by
    rw [commonDegThreeCount_def, Finset.card_eq_sum_ones]
    have hset :
        neighborsIn G T uv.1 ∩ neighborsIn G T uv.2 =
          T.filter (fun x ↦ G.Adj x uv.1 ∧ G.Adj x uv.2) := by
      ext x
      simp only [Finset.mem_inter, mem_neighborsIn, Finset.mem_filter]
      exact ⟨fun ⟨⟨hxT, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hxT, h1.symm, h2.symm⟩,
        fun ⟨hxT, h1, h2⟩ ↦ ⟨⟨hxT, h1.symm⟩, ⟨hxT, h2.symm⟩⟩⟩
    rw [hset, Finset.sum_filter]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ T,
      (∑ uv ∈ U.offDiag, if G.Adj x uv.1 ∧ G.Adj x uv.2 then 1 else 0) =
        degIn G U x * (degIn G U x - 1) := by
    intro x _
    rw [← Finset.card_filter]
    have hset :
        U.offDiag.filter (fun uv ↦ G.Adj x uv.1 ∧ G.Adj x uv.2) =
          (neighborsIn G U x).offDiag := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, mem_neighborsIn]
      tauto
    rw [hset, Finset.offDiag_card, degIn_def, Nat.mul_sub_one]
  rw [Finset.sum_congr rfl hinner]
  have hle_two : ∑ x ∈ T, degIn G U x * (degIn G U x - 1) ≤ ∑ x ∈ T, 2 * degIn G U x :=
    Finset.sum_le_sum fun x hx ↦ by
      have hd3 : G.degree x = 3 := mem_degThreeSet.mp hx
      have hdU : degIn G U x ≤ 3 := hd3 ▸ degIn_le_degree G U x
      calc
        degIn G U x * (degIn G U x - 1) ≤ degIn G U x * 2 :=
          Nat.mul_le_mul_left _ (by omega)
        _ = 2 * degIn G U x := mul_comm _ _
  have hTU : Disjoint T U :=
    Disjoint.mono_right (lowTcHighDegSet_subset_compl_degThreeSet G) disjoint_compl_right
  have hswap : ∑ x ∈ T, degIn G U x = ∑ u ∈ U, degIn G T u := by
    rw [← edgeCountBetween_eq_sum_degIn_of_disjoint G hTU,
      edgeCountBetween_eq_sum_degIn_right_of_disjoint G hTU]
  rw [← Finset.mul_sum, hswap] at hle_two
  exact hle_two

/-- Ordered-pair upper bound on $\sum_{(u, v) \in U.\mathrm{offDiag}} w_{uv}$:
$(\sum_{(u, v) \in U.\mathrm{offDiag}} w_{uv}) + 3 l_1 + 6 l_2 + 30 \le 16 (l_0 + l_1 + l_2)$. -/
theorem offDiag_schurPairWeight_upper_bound [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdeg3 : ∀ v : V, 3 ≤ G.degree v)
    (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (hdeg4 : ∀ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 → degIn G (degThreeSet G) u ≤ 1)
    (hR : degFourOneTSet G = ∅ ∨ G.IsIndepSet (degFourOneTSet G : Set V))
    (hrx : ∀ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x ≤ 2)
    (ha : 2 < G.algebraicConnectivity) :
    (∑ uv ∈ (lowTcHighDegSet G).offDiag, schurPairWeight G uv.1 uv.2) +
        3 * (lowTcHighDegPart G 1).card + 6 * (lowTcHighDegPart G 2).card + 30 ≤
      16 * ((lowTcHighDegPart G 0).card + (lowTcHighDegPart G 1).card +
        (lowTcHighDegPart G 2).card) := by
  have hsplit :
      (∑ uv ∈ (lowTcHighDegSet G).offDiag, schurPairWeight G uv.1 uv.2) =
        (∑ uv ∈ (lowTcHighDegSet G).offDiag, (if G.Adj uv.1 uv.2 then 1 else 0)) +
          ∑ uv ∈ (lowTcHighDegSet G).offDiag, commonDegThreeCount G uv.1 uv.2 := by
    simp_rw [schurPairWeight_def, Finset.sum_add_distrib]
  have hadj := sum_offDiag_adj_le_lowTcHighDegPart G
  have hcom := sum_offDiag_commonDegThreeCount_le G
  have hdegU := sum_degIn_degThreeSet_lowTcHighDegSet_add G
  have hexU := sum_lowTcHighDegSet_degree_sub_four_bound G hm hdeg3 hindT hdeg4 hR hrx ha
  have hl := card_lowTcHighDegSet_eq_add_parts G
  omega

/-- The quadratic form
$F(l_0, l_1, l_2) = 3 l_0^2 + 4 l_0 l_1 + 2 l_0 l_2 + 2 l_1^2 + 2 l_1 l_2 + l_2^2
- 19 l_0 - 15 l_1 - 11 l_2 + 30$ used in the final double-counting contradiction. -/
def schurQuadForm (l₀ l₁ l₂ : ℝ) : ℝ :=
  3 * l₀ ^ 2 + 4 * l₀ * l₁ + 2 * l₀ * l₂ + 2 * l₁ ^ 2 + 2 * l₁ * l₂ + l₂ ^ 2 -
    19 * l₀ - 15 * l₁ - 11 * l₂ + 30

/-- Definitional unfolding of `schurQuadForm`. -/
lemma schurQuadForm_def (l₀ l₁ l₂ : ℝ) :
    schurQuadForm l₀ l₁ l₂ =
      3 * l₀ ^ 2 + 4 * l₀ * l₁ + 2 * l₀ * l₂ + 2 * l₁ ^ 2 + 2 * l₁ * l₂ + l₂ ^ 2 -
        19 * l₀ - 15 * l₁ - 11 * l₂ + 30 :=
  rfl

/-- Whenever $15 \le 3 l_0 + 2 l_1 + l_2$, the quadratic form satisfies
$\frac{11}{2} \le 3 F(l_0, l_1, l_2)$, hence $F(l_0, l_1, l_2) > 0$. -/
theorem eleven_div_two_le_three_mul_schurQuadForm {l₀ l₁ l₂ : ℝ}
    (hσ : 15 ≤ 3 * l₀ + 2 * l₁ + l₂) :
    (11 : ℝ) / 2 ≤ 3 * schurQuadForm l₀ l₁ l₂ := by
  set σ : ℝ := 3 * l₀ + 2 * l₁ + l₂
  have hident :
      3 * schurQuadForm l₀ l₁ l₂ - (11 : ℝ) / 2 =
        (σ - 15) * (σ - 4) +
          2 * (l₁ + l₂ / 2 - 7 / 4) ^ 2 +
          (3 : ℝ) / 2 * (l₂ - 7 / 2) ^ 2 := by
    rw [schurQuadForm_def]
    dsimp [σ]
    ring
  have hσ_prod : 0 ≤ (σ - 15) * (σ - 4) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [hident, hσ_prod, sq_nonneg (l₁ + l₂ / 2 - 7 / 4), sq_nonneg (l₂ - 7 / 2)]

private lemma cast_mul_nat_sub_one (k : ℕ) :
    (k : ℝ) * ((k - 1 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  rcases k with _ | k
  · simp
  · simp

end FinalTheorem

/-- Final Schur-complement bound: let $G$ be a simple graph on $n \ge 32$ vertices with
$2n - 4$ edges. Suppose $T = \mathrm{degThreeSet}(G)$ is independent, every degree-$4$ vertex in
$T^c$ has at most one neighbor in $T$, $R = \mathrm{degFourOneTSet}(G)$ is empty or an independent
set, and every $x \in T$ satisfies $d_R(x) \le 2$. Then $a(G) \le 2$. -/
theorem algebraicConnectivity_le_two_of_schur_case
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 32 ≤ Fintype.card V)
    (hm : G.edgeFinset.card = 2 * Fintype.card V - 4)
    (hindT : G.IsIndepSet (degThreeSet G : Set V))
    (hdeg4 : ∀ u ∈ (degThreeSet G)ᶜ, G.degree u = 4 → degIn G (degThreeSet G) u ≤ 1)
    (hR : degFourOneTSet G = ∅ ∨ G.IsIndepSet (degFourOneTSet G : Set V))
    (hrx : ∀ x ∈ degThreeSet G, degIn G (degFourOneTSet G) x ≤ 2) :
    G.algebraicConnectivity ≤ 2 := by
  by_cases hlow : ∃ v : V, G.degree v ≤ 2
  · exact algebraicConnectivity_le_two_of_exists_degree_le_two G (by omega) hm hlow
  · push Not at hlow
    have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v ↦ hlow v
    by_contra hgt
    have ha : 2 < G.algebraicConnectivity := not_le.mp hgt
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hlow_sum := offDiag_schurPairWeight_lower_bound G hindT ha
    have hupp_sum := offDiag_schurPairWeight_upper_bound G hm hdeg3 hindT hdeg4 hR hrx ha
    have hclaim3 :=
      fifteen_le_three_mul_card_lowTcHighDegPart G hm hdeg3 hindT hdeg4 hR hrx ha
    set l₀ := (lowTcHighDegPart G 0).card
    set l₁ := (lowTcHighDegPart G 1).card
    set l₂ := (lowTcHighDegPart G 2).card
    have hnat_ineq :
        3 * (l₀ * (l₀ - 1)) + 4 * l₀ * l₁ + 2 * l₀ * l₂ + 2 * (l₁ * (l₁ - 1)) +
            2 * l₁ * l₂ + l₂ * (l₂ - 1) + 3 * l₁ + 6 * l₂ + 30 ≤
          16 * (l₀ + l₁ + l₂) := by
      dsimp [l₀, l₁, l₂] at hlow_sum ⊢
      linarith
    have hreal_ineq :
        ((3 * (l₀ * (l₀ - 1)) + 4 * l₀ * l₁ + 2 * l₀ * l₂ + 2 * (l₁ * (l₁ - 1)) +
            2 * l₁ * l₂ + l₂ * (l₂ - 1) + 3 * l₁ + 6 * l₂ + 30 : ℕ) : ℝ) ≤
          ((16 * (l₀ + l₁ + l₂) : ℕ) : ℝ) := by
      exact_mod_cast hnat_ineq
    push_cast at hreal_ineq
    rw [cast_mul_nat_sub_one l₀, cast_mul_nat_sub_one l₁, cast_mul_nat_sub_one l₂] at hreal_ineq
    have hF_eq :
        schurQuadForm (l₀ : ℝ) (l₁ : ℝ) (l₂ : ℝ) =
          3 * ((l₀ : ℝ) * ((l₀ : ℝ) - 1)) + 4 * (l₀ : ℝ) * (l₁ : ℝ) +
            2 * (l₀ : ℝ) * (l₂ : ℝ) + 2 * ((l₁ : ℝ) * ((l₁ : ℝ) - 1)) +
            2 * (l₁ : ℝ) * (l₂ : ℝ) + (l₂ : ℝ) * ((l₂ : ℝ) - 1) +
            3 * (l₁ : ℝ) + 6 * (l₂ : ℝ) + 30 - 16 * ((l₀ : ℝ) + (l₁ : ℝ) + (l₂ : ℝ)) := by
      rw [schurQuadForm_def]
      ring
    have hF_nonpos : schurQuadForm (l₀ : ℝ) (l₁ : ℝ) (l₂ : ℝ) ≤ 0 := by
      linarith
    have hσ_real : (15 : ℝ) ≤ 3 * (l₀ : ℝ) + 2 * (l₁ : ℝ) + (l₂ : ℝ) := by
      exact_mod_cast hclaim3
    have hF_pos := eleven_div_two_le_three_mul_schurQuadForm hσ_real
    linarith

end Papers.arxiv_2608_09879
