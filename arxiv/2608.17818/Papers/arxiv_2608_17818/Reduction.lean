module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anton Herrmann, "Integer Quadratic Programming is W[1]-Hard Parameterized by the Number of
Variables", arXiv:2608.17818 (v1), https://arxiv.org/abs/2608.17818. Original paper copyright
(c) 2026 Anton Herrmann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_17818.ChoiceConstraints

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent Set Constraints and the IQP Reduction Instance

Formalizes the second half of Section 2 ("Independent Set Constraints" and the algebraic
equivalence of "Deriving the Main Theorem") of Anton Herrmann, *Integer Quadratic Programming is
W[1]-Hard Parameterized by the Number of Variables* (`arXiv:2608.17818v1`,
`main.tex` lines 148--151, 275--325):

1. **Tangent linear functions $\phi_v(x, y) := 2vx - y$** (`tangentFun`): for every integer $v$ and
   parabola point $(t, t^2)$,
   $$\phi_v(t, t^2) = 2vt - t^2 = v^2 - (t - v)^2 \le v^2,$$
   with equality $\phi_v(t, t^2) = v^2$ if and only if $t = v$ (`tangentFun_sq_eq`,
   `tangentFun_sq_le`, `tangentFun_sq_eq_iff`, `tangentFun_sq_le_sub_one_iff`).
2. **Independent Set Constraints (3) and (4)** (`SatisfiesIdentityConstraints`,
   `SatisfiesEdgeConstraints`):
   - Constraint (3):
     $\phi_v(x_i, y_i) + \phi_v(x_j, y_j) \le 2v^2 - 1$ for all $i \ne j \in [k]$ and
     $v \in [1, n]$; when $y_i = x_i^2$ and $1 \le x_i \le n$, this holds if and only if
     $x : \mathrm{Fin}\,k \to \mathbb{Z}$ is injective
     (`satisfiesIdentityConstraints_sq_iff_injective`).
   - Constraint (4):
     $\phi_u(x_i, y_i) + \phi_v(x_j, y_j) \le v^2 + u^2 - 1$ for all $i \ne j \in [k]$ and
     $\{u, v\} \in E(G)$; when $y_i = x_i^2$, this holds if and only if no two distinct indices
     $i \ne j$ select adjacent vertices of $G$ (`satisfiesEdgeConstraints_sq_iff_not_adj`).
3. **Explicit IQP Construction** (`indepSetToIQP`, `indepSetToIQPDecision`): given an Independent
   Set instance $(G, k)$ on $n$ vertices, constructs an `IQPInstance` (and decision instance with
   threshold $d = 0$) having:
   - $2k$ variables (`indepSetToIQP_numVars`),
   - $2k + kn + k^2 n + k^2 n^2 = O(k^2 n^2)$ linear constraints (`indepSetToIQP_numConstraints`,
     `indepSetToIQP_numConstraints_le`),
   - separable concave objective $\sum_{i=1}^k (y_i - x_i^2)$ (`indepSetToIQP_isSeparableConcave`,
     `indepSetToIQP_objective_eq`),
   - maximum matrix entry magnitude $\alpha \le 2n + 1$ and right-hand side magnitude $\le 2n^2 + 1$
     (`indepSetToIQP_maxCoeffAbs_le`, `indepSetToIQP_natAbs_b_le`), and
   - exact feasibility equivalence with Constraints (1)--(4) (`indepSetToIQP_isFeasible_iff`).
4. **Main Reduction Equivalence** (`exists_isNIndepSet_iff_attainsMinLe_zero`,
   `indepSetToIQPDecision_mem_iff`): $G$ contains an independent set of size $k$ if and only if
   `indepSetToIQP G k` attains a feasible objective value $\le 0$.

## Source correspondence

- `main.tex`, tangent function $\phi_v$ (lines 279--288),
  Constraint (3) (lines 289--294), Constraint (4) (lines 295--300),
  separable-concave remark (lines 168--170), and main reduction soundness and
  completeness (lines 304--325).
-/

public section

namespace Papers.arxiv_2608_17818

open Computability Matrix

/-! ### Section 1: Tangent Linear Function $\phi_v(x, y) := 2vx - y$ -/

/-- The tangent linear function $\phi_v(x, y) := 2vx - y$ associated with vertex value
$v \in \mathbb{Z}$ (`main.tex` line 281). -/
@[expose] def tangentFun (v x y : ℤ) : ℤ :=
  2 * v * x - y

lemma tangentFun_def (v x y : ℤ) :
    tangentFun v x y = 2 * v * x - y := rfl

@[simp, grind =]
lemma tangentFun_apply (v x y : ℤ) :
    tangentFun v x y = 2 * v * x - y := rfl

/-- Completion-of-the-square identity for $\phi_v$ on the parabola $(t, t^2)$ (`main.tex`
line 286):
$$\phi_v(t, t^2) = 2vt - t^2 = v^2 - (t - v)^2.$$ -/
theorem tangentFun_sq_eq (v t : ℤ) :
    tangentFun v t (t ^ 2) = v ^ 2 - (t - v) ^ 2 := by
  unfold tangentFun; ring

/-- Upper bound for $\phi_v$ on the parabola (`main.tex` line 286):
$\phi_v(t, t^2) \le v^2$ for all integers $v, t \in \mathbb{Z}$. -/
theorem tangentFun_sq_le (v t : ℤ) :
    tangentFun v t (t ^ 2) ≤ v ^ 2 := by
  rw [tangentFun_sq_eq]
  have h : 0 ≤ (t - v) ^ 2 := sq_nonneg (t - v)
  linarith

/-- Equality characterization for $\phi_v$ on the parabola (`main.tex` line 288):
$\phi_v(t, t^2) = v^2$ if and only if $t = v$. -/
theorem tangentFun_sq_eq_iff (v t : ℤ) :
    tangentFun v t (t ^ 2) = v ^ 2 ↔ t = v := by
  rw [tangentFun_sq_eq]
  constructor
  · intro h
    have hsq : (t - v) ^ 2 = 0 := by linarith
    have hsub : t - v = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · rintro rfl
    ring

/-- Strict integer gap for $\phi_v$ on the parabola:
$\phi_v(t, t^2) \le v^2 - 1$ if and only if $t \ne v$. -/
theorem tangentFun_sq_le_sub_one_iff {v t : ℤ} :
    tangentFun v t (t ^ 2) ≤ v ^ 2 - 1 ↔ t ≠ v := by
  constructor
  · intro h heq
    have hEq := (tangentFun_sq_eq_iff v t).mpr heq
    linarith
  · intro hne
    have hle := tangentFun_sq_le v t
    have hne' : tangentFun v t (t ^ 2) ≠ v ^ 2 :=
      fun hEq ↦ hne ((tangentFun_sq_eq_iff v t).mp hEq)
    omega

/-! ### Section 2: 1-Based Vertex Coordinates and Independent Set Constraints (3) and (4) -/

/-- The 1-indexed integer coordinate $u \mapsto (u : \mathbb{Z}) + 1 \in \{1, \dots, n\}$ of a
vertex $u \in \mathrm{Fin}\,n$ (`main.tex` line 156). -/
@[expose] def vertexInt {n : ℕ} (u : Fin n) : ℤ :=
  (u.1 : ℤ) + 1

lemma vertexInt_def {n : ℕ} (u : Fin n) :
    vertexInt u = (u.1 : ℤ) + 1 := rfl

@[grind =]
lemma vertexInt_apply {n : ℕ} (u : Fin n) :
    vertexInt u = (u.1 : ℤ) + 1 := rfl

theorem one_le_vertexInt {n : ℕ} (u : Fin n) : 1 ≤ vertexInt u := by
  dsimp [vertexInt]; omega

theorem vertexInt_le {n : ℕ} (u : Fin n) : vertexInt u ≤ (n : ℤ) := by
  have hu := u.2
  dsimp [vertexInt]; omega

theorem vertexInt_mem_Icc {n : ℕ} (u : Fin n) :
    vertexInt u ∈ Finset.Icc (1 : ℤ) (n : ℤ) :=
  Finset.mem_Icc.mpr ⟨one_le_vertexInt u, vertexInt_le u⟩

theorem vertexInt_injective {n : ℕ} : Function.Injective (@vertexInt n) := by
  intro u v h
  dsimp [vertexInt] at h
  exact Fin.ext (by omega)

/-- Inverse of `vertexInt`, mapping an integer $t \in [1, n]$ to the corresponding vertex in
`Fin n`. -/
@[expose] def intToVertex {n : ℕ} (t : ℤ) (ht : 1 ≤ t ∧ t ≤ (n : ℤ)) : Fin n :=
  ⟨(t - 1).toNat, by omega⟩

@[simp, grind =]
theorem vertexInt_intToVertex {n : ℕ} (t : ℤ) (ht : 1 ≤ t ∧ t ≤ (n : ℤ)) :
    vertexInt (intToVertex t ht) = t := by
  dsimp [vertexInt, intToVertex]; omega

@[simp, grind =]
theorem intToVertex_vertexInt {n : ℕ} (u : Fin n) :
    intToVertex (vertexInt u) ⟨one_le_vertexInt u, vertexInt_le u⟩ = u := by
  ext; dsimp [vertexInt, intToVertex]; omega

/-- **Constraint (3)** (`main.tex` line 291):
for every pair of distinct indices $i \ne j \in [k]$ and every vertex $v \in [1, n]$,
$$\phi_v(x_i, y_i) + \phi_v(x_j, y_j) \le 2v^2 - 1.$$ -/
@[expose] def SatisfiesIdentityConstraints {k : ℕ} (n : ℕ) (x y : Fin k → ℤ) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∀ v ∈ Finset.Icc (1 : ℤ) (n : ℤ),
    tangentFun v (x i) (y i) + tangentFun v (x j) (y j) ≤ 2 * v ^ 2 - 1

lemma satisfiesIdentityConstraints_def {k : ℕ} (n : ℕ) (x y : Fin k → ℤ) :
    SatisfiesIdentityConstraints n x y =
      (∀ i j : Fin k, i ≠ j → ∀ v ∈ Finset.Icc (1 : ℤ) (n : ℤ),
        tangentFun v (x i) (y i) + tangentFun v (x j) (y j) ≤ 2 * v ^ 2 - 1) := rfl

@[simp, grind =]
lemma satisfiesIdentityConstraints_iff {k n : ℕ} {x y : Fin k → ℤ} :
    SatisfiesIdentityConstraints n x y ↔
      ∀ i j : Fin k, i ≠ j → ∀ v ∈ Finset.Icc (1 : ℤ) (n : ℤ),
        tangentFun v (x i) (y i) + tangentFun v (x j) (y j) ≤ 2 * v ^ 2 - 1 := Iff.rfl

/-- Single-constraint characterization for Constraint (3) when $y_i = x_i^2$ and
$y_j = x_j^2$ (`main.tex` line 293):
$\phi_v(t_1, t_1^2) + \phi_v(t_2, t_2^2) \le 2v^2 - 1$ if and only if $t_1 \ne v$ or $t_2 \ne v$. -/
theorem tangentFun_add_sq_le_iff {v t₁ t₂ : ℤ} :
    tangentFun v t₁ (t₁ ^ 2) + tangentFun v t₂ (t₂ ^ 2) ≤ 2 * v ^ 2 - 1 ↔
      t₁ ≠ v ∨ t₂ ≠ v := by
  constructor
  · intro h
    by_cases h₁ : t₁ = v
    · right
      intro h₂
      rw [h₁, h₂, (tangentFun_sq_eq_iff v v).mpr rfl] at h
      linarith
    · exact Or.inl h₁
  · rintro (h₁ | h₂)
    · have hle₁ := tangentFun_sq_le_sub_one_iff.mpr h₁
      have hle₂ := tangentFun_sq_le v t₂
      linarith
    · have hle₁ := tangentFun_sq_le v t₁
      have hle₂ := tangentFun_sq_le_sub_one_iff.mpr h₂
      linarith

/-- Global characterization of Constraint (3) on the parabola (`main.tex`
lines 293, 317--324): when $1 \le x_i \le n$ and $y_i = x_i^2$ for all $i \in [k]$,
`SatisfiesIdentityConstraints n x y` holds if and only if $x$ is injective ($x_i \ne x_j$ for all
$i \ne j$). -/
theorem satisfiesIdentityConstraints_sq_iff_injective {k n : ℕ} {x y : Fin k → ℤ}
    (hx : SatisfiesXBounds n x) (hy : ∀ i : Fin k, y i = (x i) ^ 2) :
    SatisfiesIdentityConstraints n x y ↔ Function.Injective x := by
  constructor
  · intro hid i j hxeq
    by_contra hij
    have hmem : x i ∈ Finset.Icc (1 : ℤ) (n : ℤ) := mem_Icc_of_satisfiesXBounds hx i
    have hineq := hid i j hij (x i) hmem
    rw [hy i, hy j] at hineq
    rcases tangentFun_add_sq_le_iff.mp hineq with hne | hne
    · exact hne rfl
    · exact hne hxeq.symm
  · intro hinj i j hij v _
    rw [hy i, hy j, tangentFun_add_sq_le_iff]
    by_cases hxi : x i = v
    · right
      intro hxj
      exact hij (hinj (hxi.trans hxj.symm))
    · exact Or.inl hxi

/-- **Constraint (4)** (`main.tex` line 297):
for every pair of distinct indices $i \ne j \in [k]$ and every pair of adjacent vertices
$(u, v) \in V(G)^2$ with $\{u, v\} \in E(G)$,
$$\phi_u(x_i, y_i) + \phi_v(x_j, y_j) \le v^2 + u^2 - 1.$$ -/
@[expose] def SatisfiesEdgeConstraints {k n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin k → ℤ) :
    Prop :=
  ∀ i j : Fin k, i ≠ j → ∀ u v : Fin n, G.Adj u v →
    tangentFun (vertexInt u) (x i) (y i) + tangentFun (vertexInt v) (x j) (y j) ≤
      (vertexInt v) ^ 2 + (vertexInt u) ^ 2 - 1

lemma satisfiesEdgeConstraints_def {k n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin k → ℤ) :
    SatisfiesEdgeConstraints G x y =
      (∀ i j : Fin k, i ≠ j → ∀ u v : Fin n, G.Adj u v →
        tangentFun (vertexInt u) (x i) (y i) + tangentFun (vertexInt v) (x j) (y j) ≤
          (vertexInt v) ^ 2 + (vertexInt u) ^ 2 - 1) := rfl

@[simp, grind =]
lemma satisfiesEdgeConstraints_iff {k n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin k → ℤ} :
    SatisfiesEdgeConstraints G x y ↔
      ∀ i j : Fin k, i ≠ j → ∀ u v : Fin n, G.Adj u v →
        tangentFun (vertexInt u) (x i) (y i) + tangentFun (vertexInt v) (x j) (y j) ≤
          (vertexInt v) ^ 2 + (vertexInt u) ^ 2 - 1 := Iff.rfl

/-- Single-constraint characterization for Constraint (4) when $y_i = x_i^2$ and
$y_j = x_j^2$ (`main.tex` line 299):
$\phi_u(t_1, t_1^2) + \phi_v(t_2, t_2^2) \le v^2 + u^2 - 1$ if and only if
$(t_1, t_2) \ne (u, v)$. -/
theorem tangentFun_edge_sq_le_iff {u v t₁ t₂ : ℤ} :
    tangentFun u t₁ (t₁ ^ 2) + tangentFun v t₂ (t₂ ^ 2) ≤ v ^ 2 + u ^ 2 - 1 ↔
      (t₁, t₂) ≠ (u, v) := by
  rw [ne_eq, Prod.mk.injEq, not_and_or]
  constructor
  · intro h
    by_cases h₁ : t₁ = u
    · right
      intro h₂
      rw [h₁, h₂, (tangentFun_sq_eq_iff u u).mpr rfl, (tangentFun_sq_eq_iff v v).mpr rfl] at h
      linarith
    · exact Or.inl h₁
  · rintro (h₁ | h₂)
    · have hle₁ := tangentFun_sq_le_sub_one_iff.mpr h₁
      have hle₂ := tangentFun_sq_le v t₂
      linarith
    · have hle₁ := tangentFun_sq_le u t₁
      have hle₂ := tangentFun_sq_le_sub_one_iff.mpr h₂
      linarith

/-- Global characterization of Constraint (4) on the parabola (`main.tex`
lines 299, 317--324): when $y_i = x_i^2$ for all $i \in [k]$, `SatisfiesEdgeConstraints G x y`
holds if and only if no two distinct indices $i \ne j$ select adjacent vertices of $G$. -/
theorem satisfiesEdgeConstraints_sq_iff_not_adj {k n : ℕ} {G : SimpleGraph (Fin n)}
    {x y : Fin k → ℤ} (hy : ∀ i : Fin k, y i = (x i) ^ 2) :
    SatisfiesEdgeConstraints G x y ↔
      ∀ i j : Fin k, i ≠ j → ∀ u v : Fin n,
        x i = vertexInt u → x j = vertexInt v → ¬ G.Adj u v := by
  constructor
  · intro hedge i j hij u v hxi hxj hadj
    have hineq := hedge i j hij u v hadj
    rw [hy i, hy j] at hineq
    exact (tangentFun_edge_sq_le_iff.mp hineq) (Prod.ext hxi hxj)
  · intro hnotadj i j hij u v hadj
    rw [hy i, hy j, tangentFun_edge_sq_le_iff]
    rintro hprod
    rcases Prod.mk.injEq _ _ _ _ |>.mp hprod with ⟨hxi, hxj⟩
    exact hnotadj i j hij u v hxi hxj hadj

/-! ### Section 3: Variable Indexing and Explicit IQP Instance Construction -/

/-- Index of the variable $x_i$ ($i \in [k]$) among the $2k$ variables
$(x_1, \dots, x_k, y_1, \dots, y_k) \in \mathbb{Z}^{2k}$. -/
@[expose] def xVarIdx {k : ℕ} (i : Fin k) : Fin (2 * k) :=
  ⟨i.1, by omega⟩

/-- Index of the variable $y_i$ ($i \in [k]$) among the $2k$ variables
$(x_1, \dots, x_k, y_1, \dots, y_k) \in \mathbb{Z}^{2k}$. -/
@[expose] def yVarIdx {k : ℕ} (i : Fin k) : Fin (2 * k) :=
  ⟨k + i.1, by omega⟩

@[simp, grind =]
lemma xVarIdx_val {k : ℕ} (i : Fin k) : (xVarIdx i).1 = i.1 := rfl

@[simp, grind =]
lemma yVarIdx_val {k : ℕ} (i : Fin k) : (yVarIdx i).1 = k + i.1 := rfl

lemma xVarIdx_lt {k : ℕ} (i : Fin k) : (xVarIdx i).1 < k := i.2

lemma not_yVarIdx_lt {k : ℕ} (i : Fin k) : ¬ (yVarIdx i).1 < k := by
  dsimp [yVarIdx]; omega

lemma xVarIdx_ne_yVarIdx {k : ℕ} (i j : Fin k) : xVarIdx i ≠ yVarIdx j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [xVarIdx, yVarIdx] at hv
  omega

lemma xVarIdx_inj {k : ℕ} {i j : Fin k} : xVarIdx i = xVarIdx j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hv := congrArg Fin.val h
  dsimp [xVarIdx] at hv
  exact Fin.ext hv

lemma yVarIdx_inj {k : ℕ} {i j : Fin k} : yVarIdx i = yVarIdx j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hv := congrArg Fin.val h
  dsimp [yVarIdx] at hv
  exact Fin.ext (by omega)

/-- Extracts the first $k$ variables $(x_1, \dots, x_k)$ from $z \in \mathbb{Z}^{2k}$. -/
@[expose] def extractX {k : ℕ} (z : Fin (2 * k) → ℤ) : Fin k → ℤ :=
  fun i ↦ z (xVarIdx i)

/-- Extracts the last $k$ variables $(y_1, \dots, y_k)$ from $z \in \mathbb{Z}^{2k}$. -/
@[expose] def extractY {k : ℕ} (z : Fin (2 * k) → ℤ) : Fin k → ℤ :=
  fun i ↦ z (yVarIdx i)

/-- Combines $x, y : \mathrm{Fin}\,k \to \mathbb{Z}$ into a single vector
$z \in \mathbb{Z}^{2k}$. -/
@[expose] def combineXY {k : ℕ} (x y : Fin k → ℤ) : Fin (2 * k) → ℤ :=
  fun idx ↦ if h : idx.1 < k then x ⟨idx.1, h⟩ else y ⟨idx.1 - k, by omega⟩

@[simp, grind =]
lemma extractX_apply {k : ℕ} (z : Fin (2 * k) → ℤ) (i : Fin k) :
    extractX z i = z (xVarIdx i) := rfl

@[simp, grind =]
lemma extractY_apply {k : ℕ} (z : Fin (2 * k) → ℤ) (i : Fin k) :
    extractY z i = z (yVarIdx i) := rfl

@[simp, grind =]
lemma combineXY_xVarIdx {k : ℕ} (x y : Fin k → ℤ) (i : Fin k) :
    combineXY x y (xVarIdx i) = x i := by
  dsimp [combineXY, xVarIdx]
  simp only [i.2, ↓reduceDIte]

@[simp, grind =]
lemma combineXY_yVarIdx {k : ℕ} (x y : Fin k → ℤ) (i : Fin k) :
    combineXY x y (yVarIdx i) = y i := by
  dsimp [combineXY, yVarIdx]
  have hnot : ¬ (k + i.1 < k) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1; ext; dsimp; omega

@[simp, grind =]
lemma extractX_combineXY {k : ℕ} (x y : Fin k → ℤ) :
    extractX (combineXY x y) = x :=
  funext fun i ↦ combineXY_xVarIdx x y i

@[simp, grind =]
lemma extractY_combineXY {k : ℕ} (x y : Fin k → ℤ) :
    extractY (combineXY x y) = y :=
  funext fun i ↦ combineXY_yVarIdx x y i

@[simp, grind =]
lemma combineXY_extract {k : ℕ} (z : Fin (2 * k) → ℤ) :
    combineXY (extractX z) (extractY z) = z := by
  funext idx
  dsimp [combineXY, extractX, extractY, xVarIdx, yVarIdx]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp; omega

private def finSumEquivTwoMul (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun := Sum.elim xVarIdx yVarIdx
  invFun idx := if h : idx.1 < k then Sum.inl ⟨idx.1, h⟩ else Sum.inr ⟨idx.1 - k, by omega⟩
  left_inv s := by
    rcases s with i | i
    · dsimp [xVarIdx]; simp only [i.2, ↓reduceDIte]
    · dsimp [yVarIdx]
      have hnot : ¬ (k + i.1 < k) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv idx := by
    dsimp
    split_ifs with h
    · ext; rfl
    · ext; dsimp [yVarIdx]; omega

private lemma sum_fin_two_mul {k : ℕ} (f : Fin (2 * k) → ℤ) :
    (∑ idx : Fin (2 * k), f idx) =
      (∑ i : Fin k, f (xVarIdx i)) + (∑ i : Fin k, f (yVarIdx i)) := by
  rw [← Equiv.sum_comp (finSumEquivTwoMul k) f, Fintype.sum_sum_type]
  rfl

/-- Single-column row vector in $\mathbb{Z}^N$ with coefficient `coeff` in column `col` and `0`
elsewhere. -/
@[expose] def singleCol {N : ℕ} (col : Fin N) (coeff : ℤ) : Fin N → ℤ :=
  fun j ↦ if j = col then coeff else 0

lemma singleCol_def {N : ℕ} (col : Fin N) (coeff : ℤ) (j : Fin N) :
    singleCol col coeff j = if j = col then coeff else 0 := rfl

@[simp]
lemma sum_singleCol_mul {N : ℕ} (col : Fin N) (coeff : ℤ) (z : Fin N → ℤ) :
    (∑ j : Fin N, singleCol col coeff j * z j) = coeff * z col := by
  simp [singleCol]

/-- Total number of linear constraints in `indepSetToIQP G k`:
$$2k + kn + k^2 n + k^2 n^2,$$
comprising $2k$ variable-bound constraints (1), $kn$ secant lower-bound
constraints (2), $k^2 n$ vertex-distinctness slots (3), and
$k^2 n^2$ edge-non-adjacency slots (4). -/
@[expose] def indepSetIQPNumConstraints (n k : ℕ) : ℕ :=
  2 * k + k * n + k * k * n + k * k * n * n

lemma indepSetIQPNumConstraints_def (n k : ℕ) :
    indepSetIQPNumConstraints n k = 2 * k + k * n + k * k * n + k * k * n * n := rfl

@[simp, grind =]
lemma indepSetIQPNumConstraints_apply (n k : ℕ) :
    indepSetIQPNumConstraints n k = 2 * k + k * n + k * k * n + k * k * n * n := rfl

/-- The number of constraints `indepSetIQPNumConstraints n k` is $O(k^2 n^2)$ (`main.tex`
line 307): for all $n, k \ge 1$, `indepSetIQPNumConstraints n k ≤ 5 * k ^ 2 * n ^ 2`. -/
theorem indepSetIQPNumConstraints_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    indepSetIQPNumConstraints n k ≤ 5 * k ^ 2 * n ^ 2 := by
  have hk2 : k ≤ k * k := Nat.le_mul_of_pos_right k hk
  have hn2 : n ≤ n * n := Nat.le_mul_of_pos_right n hn
  have h1 : k ≤ k * k * (n * n) := by
    calc k ≤ k * k := hk2
      _ = (k * k) * 1 := (Nat.mul_one _).symm
      _ ≤ (k * k) * (n * n) := Nat.mul_le_mul_left _ (by nlinarith)
  have h2 : k * n ≤ (k * k) * (n * n) := Nat.mul_le_mul hk2 hn2
  have h3 : k * k * n ≤ (k * k) * (n * n) := Nat.mul_le_mul_left (k * k) hn2
  rw [indepSetIQPNumConstraints_def]
  nlinarith

/-- Row `r` of the constraint matrix $A$ of `indepSetToIQP G k`. -/
@[expose] noncomputable def indepSetIQPMatrixA {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (r : Fin (indepSetIQPNumConstraints n k)) : Fin (2 * k) → ℤ :=
  if h1 : r.1 < k then
    singleCol (xVarIdx ⟨r.1, h1⟩) (-1)
  else if h2 : r.1 < 2 * k then
    singleCol (xVarIdx ⟨r.1 - k, by omega⟩) 1
  else if h3 : r.1 < 2 * k + k * n then
    let m₂ := r.1 - 2 * k
    have hm₂ : m₂ < k * n := by omega
    have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
    let i : Fin k := ⟨m₂ / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₂)⟩
    let u : Fin n := ⟨m₂ % n, Nat.mod_lt _ hn⟩
    fun col ↦
      singleCol (xVarIdx i) (2 * vertexInt u + 1) col +
        singleCol (yVarIdx i) (-1) col
  else if h4 : r.1 < 2 * k + k * n + k * k * n then
    let m₃ := r.1 - (2 * k + k * n)
    have hm₃ : m₃ < k * k * n := by omega
    have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
    have hm₃_div : m₃ / n < k * k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃)
    have hk : 0 < k := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃_div
    let i : Fin k := ⟨(m₃ / n) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃_div)⟩
    let j : Fin k := ⟨(m₃ / n) % k, Nat.mod_lt _ hk⟩
    let w : Fin n := ⟨m₃ % n, Nat.mod_lt _ hn⟩
    if i ≠ j then
      fun col ↦
        singleCol (xVarIdx i) (2 * vertexInt w) col +
          singleCol (yVarIdx i) (-1) col +
          singleCol (xVarIdx j) (2 * vertexInt w) col +
          singleCol (yVarIdx j) (-1) col
    else
      0
  else
    let m₄ := r.1 - (2 * k + k * n + k * k * n)
    have hm₄ : m₄ < k * k * n * n := by
      have hr : r.1 < 2 * k + k * n + k * k * n + k * k * n * n := r.2; omega
    have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
    have hm₄_1 : m₄ / n < k * k * n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
    have hm₄_2 : (m₄ / n) / n < k * k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
    have hk : 0 < k := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
    let i : Fin k := ⟨((m₄ / n) / n) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
    let j : Fin k := ⟨((m₄ / n) / n) % k, Nat.mod_lt _ hk⟩
    let u : Fin n := ⟨(m₄ / n) % n, Nat.mod_lt _ hn⟩
    let v : Fin n := ⟨m₄ % n, Nat.mod_lt _ hn⟩
    let _ := Classical.decRel G.Adj
    if i ≠ j ∧ G.Adj u v then
      fun col ↦
        singleCol (xVarIdx i) (2 * vertexInt u) col +
          singleCol (yVarIdx i) (-1) col +
          singleCol (xVarIdx j) (2 * vertexInt v) col +
          singleCol (yVarIdx j) (-1) col
    else
      0

lemma indepSetIQPMatrixA_def {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (r : Fin (indepSetIQPNumConstraints n k)) (col : Fin (2 * k)) :
    indepSetIQPMatrixA G k r col =
      (if h1 : r.1 < k then
        singleCol (xVarIdx ⟨r.1, h1⟩) (-1)
      else if h2 : r.1 < 2 * k then
        singleCol (xVarIdx ⟨r.1 - k, by omega⟩) 1
      else if h3 : r.1 < 2 * k + k * n then
        let m₂ := r.1 - 2 * k
        have hm₂ : m₂ < k * n := by omega
        have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
        let i : Fin k := ⟨m₂ / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₂)⟩
        let u : Fin n := ⟨m₂ % n, Nat.mod_lt _ hn⟩
        fun col ↦
          singleCol (xVarIdx i) (2 * vertexInt u + 1) col +
            singleCol (yVarIdx i) (-1) col
      else if h4 : r.1 < 2 * k + k * n + k * k * n then
        let m₃ := r.1 - (2 * k + k * n)
        have hm₃ : m₃ < k * k * n := by omega
        have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
        have hm₃_div : m₃ / n < k * k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃)
        have hk : 0 < k := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃_div
        let i : Fin k := ⟨(m₃ / n) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃_div)⟩
        let j : Fin k := ⟨(m₃ / n) % k, Nat.mod_lt _ hk⟩
        let w : Fin n := ⟨m₃ % n, Nat.mod_lt _ hn⟩
        if i ≠ j then
          fun col ↦
            singleCol (xVarIdx i) (2 * vertexInt w) col +
              singleCol (yVarIdx i) (-1) col +
              singleCol (xVarIdx j) (2 * vertexInt w) col +
              singleCol (yVarIdx j) (-1) col
        else
          0
      else
        let m₄ := r.1 - (2 * k + k * n + k * k * n)
        have hm₄ : m₄ < k * k * n * n := by
          have hr : r.1 < 2 * k + k * n + k * k * n + k * k * n * n := r.2; omega
        have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
        have hm₄_1 : m₄ / n < k * k * n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
        have hm₄_2 : (m₄ / n) / n < k * k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
        have hk : 0 < k := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
        let i : Fin k :=
          ⟨((m₄ / n) / n) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
        let j : Fin k := ⟨((m₄ / n) / n) % k, Nat.mod_lt _ hk⟩
        let u : Fin n := ⟨(m₄ / n) % n, Nat.mod_lt _ hn⟩
        let v : Fin n := ⟨m₄ % n, Nat.mod_lt _ hn⟩
        let _ := Classical.decRel G.Adj
        if i ≠ j ∧ G.Adj u v then
          fun col ↦
            singleCol (xVarIdx i) (2 * vertexInt u) col +
              singleCol (yVarIdx i) (-1) col +
              singleCol (xVarIdx j) (2 * vertexInt v) col +
              singleCol (yVarIdx j) (-1) col
        else
          0) col := rfl

/-- Entry `r` of the right-hand side constraint vector $b$ of `indepSetToIQP G k`. -/
@[expose] noncomputable def indepSetIQPVecB {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (r : Fin (indepSetIQPNumConstraints n k)) : ℤ :=
  if _ : r.1 < k then
    -1
  else if _ : r.1 < 2 * k then
    (n : ℤ)
  else if h3 : r.1 < 2 * k + k * n then
    let m₂ := r.1 - 2 * k
    have hm₂ : m₂ < k * n := by omega
    have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
    let u : Fin n := ⟨m₂ % n, Nat.mod_lt _ hn⟩
    vertexInt u * (vertexInt u + 1)
  else if h4 : r.1 < 2 * k + k * n + k * k * n then
    let m₃ := r.1 - (2 * k + k * n)
    have hm₃ : m₃ < k * k * n := by omega
    have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
    have hm₃_div : m₃ / n < k * k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃)
    have hk : 0 < k := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃_div
    let i : Fin k := ⟨(m₃ / n) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃_div)⟩
    let j : Fin k := ⟨(m₃ / n) % k, Nat.mod_lt _ hk⟩
    let w : Fin n := ⟨m₃ % n, Nat.mod_lt _ hn⟩
    if i ≠ j then
      2 * (vertexInt w) ^ 2 - 1
    else
      0
  else
    let m₄ := r.1 - (2 * k + k * n + k * k * n)
    have hm₄ : m₄ < k * k * n * n := by
      have hr : r.1 < 2 * k + k * n + k * k * n + k * k * n * n := r.2; omega
    have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
    have hm₄_1 : m₄ / n < k * k * n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
    have hm₄_2 : (m₄ / n) / n < k * k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
    have hk : 0 < k := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
    let i : Fin k := ⟨((m₄ / n) / n) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
    let j : Fin k := ⟨((m₄ / n) / n) % k, Nat.mod_lt _ hk⟩
    let u : Fin n := ⟨(m₄ / n) % n, Nat.mod_lt _ hn⟩
    let v : Fin n := ⟨m₄ % n, Nat.mod_lt _ hn⟩
    let _ := Classical.decRel G.Adj
    if i ≠ j ∧ G.Adj u v then
      (vertexInt v) ^ 2 + (vertexInt u) ^ 2 - 1
    else
      0

lemma indepSetIQPVecB_def {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (r : Fin (indepSetIQPNumConstraints n k)) :
    indepSetIQPVecB G k r =
      if _ : r.1 < k then
        -1
      else if _ : r.1 < 2 * k then
        (n : ℤ)
      else if h3 : r.1 < 2 * k + k * n then
        let m₂ := r.1 - 2 * k
        have hm₂ : m₂ < k * n := by omega
        have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
        let u : Fin n := ⟨m₂ % n, Nat.mod_lt _ hn⟩
        vertexInt u * (vertexInt u + 1)
      else if h4 : r.1 < 2 * k + k * n + k * k * n then
        let m₃ := r.1 - (2 * k + k * n)
        have hm₃ : m₃ < k * k * n := by omega
        have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
        have hm₃_div : m₃ / n < k * k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃)
        have hk : 0 < k := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃_div
        let i : Fin k := ⟨(m₃ / n) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃_div)⟩
        let j : Fin k := ⟨(m₃ / n) % k, Nat.mod_lt _ hk⟩
        let w : Fin n := ⟨m₃ % n, Nat.mod_lt _ hn⟩
        if i ≠ j then
          2 * (vertexInt w) ^ 2 - 1
        else
          0
      else
        let m₄ := r.1 - (2 * k + k * n + k * k * n)
        have hm₄ : m₄ < k * k * n * n := by
          have hr : r.1 < 2 * k + k * n + k * k * n + k * k * n * n := r.2; omega
        have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
        have hm₄_1 : m₄ / n < k * k * n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
        have hm₄_2 : (m₄ / n) / n < k * k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
        have hk : 0 < k := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
        let i : Fin k :=
          ⟨((m₄ / n) / n) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
        let j : Fin k := ⟨((m₄ / n) / n) % k, Nat.mod_lt _ hk⟩
        let u : Fin n := ⟨(m₄ / n) % n, Nat.mod_lt _ hn⟩
        let v : Fin n := ⟨m₄ % n, Nat.mod_lt _ hn⟩
        let _ := Classical.decRel G.Adj
        if i ≠ j ∧ G.Adj u v then
          (vertexInt v) ^ 2 + (vertexInt u) ^ 2 - 1
        else
          0 := rfl

/-- The Integer Quadratic Programming instance constructed from an Independent Set instance
$(G, k)$ on $n$ vertices (`main.tex` Section 2, lines 145, 161--177, 289--308). -/
noncomputable abbrev indepSetToIQP {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : IQPInstance where
  numVars := 2 * k
  numConstraints := indepSetIQPNumConstraints n k
  Q := Matrix.diagonal (fun idx : Fin (2 * k) ↦ if idx.1 < k then -1 else 0)
  isSymm_Q := Matrix.isSymm_diagonal _
  A := indepSetIQPMatrixA G k
  c := fun idx : Fin (2 * k) ↦ if idx.1 < k then 0 else 1
  b := indepSetIQPVecB G k

@[simp]
lemma indepSetToIQP_numVars {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (indepSetToIQP G k).numVars = 2 * k := rfl

@[simp]
lemma indepSetToIQP_numConstraints {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (indepSetToIQP G k).numConstraints = indepSetIQPNumConstraints n k := rfl

lemma indepSetToIQP_Q {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (indepSetToIQP G k).Q =
      Matrix.diagonal (fun idx : Fin (2 * k) ↦ if idx.1 < k then -1 else 0) := rfl

lemma indepSetToIQP_c {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (indepSetToIQP G k).c = fun idx : Fin (2 * k) ↦ if idx.1 < k then 0 else 1 := rfl

/-- The decision IQP instance with threshold $d = 0$ constructed from an `IndependentSetInstance`
$(G, k)$ (`main.tex` line 145). -/
noncomputable abbrev indepSetToIQPDecision (I : IndependentSetInstance) :
    IQPDecisionInstance where
  toIQPInstance := indepSetToIQP I.1.2 I.2
  d := 0

@[simp, grind =]
lemma indepSetToIQPDecision_toIQPInstance (I : IndependentSetInstance) :
    (indepSetToIQPDecision I).toIQPInstance = indepSetToIQP I.1.2 I.2 := rfl

@[simp]
lemma indepSetToIQPDecision_d (I : IndependentSetInstance) :
    (indepSetToIQPDecision I).d = 0 := rfl

@[simp, grind =]
lemma indepSetToIQPDecision_numVars (I : IndependentSetInstance) :
    (indepSetToIQPDecision I).numVars = 2 * I.2 := rfl

@[grind =]
lemma indepSetToIQPDecision_numVarsParam (I : IndependentSetInstance) :
    (indepSetToIQPDecision I).numVarsParam = 2 * independentSetParam I := rfl

/-! ### Section 4: Structural Properties of `indepSetToIQP` -/

/-- The quadratic objective of `indepSetToIQP G k` is separable concave (`main.tex` line 168:
*"We remark that the objective function $f$ is separable concave and therefore our hardness
result even holds when restricted to separable concave functions"*). -/
theorem indepSetToIQP_isSeparableConcave {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (indepSetToIQP G k).IsSeparableConcave := by
  refine ⟨fun i j hij ↦ Matrix.diagonal_apply_ne _ hij, fun i ↦ ?_⟩
  dsimp [indepSetToIQP]
  rw [Matrix.diagonal_apply_eq]
  split_ifs <;> omega

/-- The quadratic objective `(indepSetToIQP G k).objective z` equals
$\sum_{i=1}^k (y_i - x_i^2) = \mathrm{indepSetIQPObj}(\mathrm{extractX}\,z, \mathrm{extractY}\,z)$
(`main.tex` line 163). -/
theorem indepSetToIQP_objective_eq {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (z : Fin (2 * k) → ℤ) :
    (indepSetToIQP G k).objective z = indepSetIQPObj (extractX z) (extractY z) := by
  rw [(indepSetToIQP G k).objective_eq_sum_of_isDiag
    (indepSetToIQP_isSeparableConcave G k).1 z]
  change (∑ idx : Fin (2 * k),
      ((indepSetToIQP G k).Q idx idx * (z idx) ^ 2 + (indepSetToIQP G k).c idx * z idx)) =
    ∑ i : Fin k, (extractY z i - (extractX z i) ^ 2)
  rw [sum_fin_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxlt : (xVarIdx i).1 < k := xVarIdx_lt i
  have hylt : ¬ (yVarIdx i).1 < k := not_yVarIdx_lt i
  dsimp only [indepSetToIQP, extractX, extractY]
  simp only [Matrix.diagonal_apply_eq, hxlt, hylt, ↓reduceIte]
  ring

@[simp, grind =]
theorem indepSetToIQP_objective_combineXY {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (x y : Fin k → ℤ) :
    (indepSetToIQP G k).objective (combineXY x y) = indepSetIQPObj x y := by
  rw [indepSetToIQP_objective_eq, extractX_combineXY, extractY_combineXY]

lemma singleCol_two_disjoint {k : ℕ} (i : Fin k) (c₁ c₂ : ℤ) (col : Fin (2 * k)) :
    singleCol (xVarIdx i) c₁ col + singleCol (yVarIdx i) c₂ col =
      if col = xVarIdx i then c₁ else if col = yVarIdx i then c₂ else 0 := by
  have hne : xVarIdx i ≠ yVarIdx i := xVarIdx_ne_yVarIdx i i
  dsimp [singleCol]
  by_cases h1 : col = xVarIdx i
  · subst h1; simp [hne]
  · simp [h1]

lemma singleCol_four_disjoint {k : ℕ} {i j : Fin k} (hij : i ≠ j)
    (c₁ c₂ : ℤ) (col : Fin (2 * k)) :
    singleCol (xVarIdx i) c₁ col + singleCol (yVarIdx i) (-1) col +
        singleCol (xVarIdx j) c₂ col + singleCol (yVarIdx j) (-1) col =
      if col = xVarIdx i then c₁
      else if col = xVarIdx j then c₂
      else if col = yVarIdx i ∨ col = yVarIdx j then -1
      else 0 := by
  have h_xi_xj : xVarIdx i ≠ xVarIdx j := fun h ↦ hij (xVarIdx_inj.mp h)
  have h_yi_yj : yVarIdx i ≠ yVarIdx j := fun h ↦ hij (yVarIdx_inj.mp h)
  have h_xi_yi : xVarIdx i ≠ yVarIdx i := xVarIdx_ne_yVarIdx i i
  have h_xi_yj : xVarIdx i ≠ yVarIdx j := xVarIdx_ne_yVarIdx i j
  have h_xj_yi : xVarIdx j ≠ yVarIdx i := xVarIdx_ne_yVarIdx j i
  have h_xj_yj : xVarIdx j ≠ yVarIdx j := xVarIdx_ne_yVarIdx j j
  dsimp [singleCol]
  by_cases h1 : col = xVarIdx i
  · subst h1
    simp [h_xi_xj, h_xi_yi, h_xi_yj]
  · by_cases h2 : col = xVarIdx j
    · subst h2
      simp [h1, h_xj_yi, h_xj_yj]
    · by_cases h3 : col = yVarIdx i
      · subst h3
        simp [h1, h2, h_yi_yj]
      · by_cases h4 : col = yVarIdx j
        · subst h4
          simp [h1, h2, h3]
        · simp [h1, h2, h3, h4]

/-- Every entry of the quadratic and linear constraint matrices $Q$ and $A$ of `indepSetToIQP G k`
has absolute value at most $2n + 1$ (`main.tex` line 308). -/
theorem indepSetToIQP_maxCoeffAbs_le {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (indepSetToIQP G k).maxCoeffAbs ≤ 2 * n + 1 := by
  rw [IQPInstance.maxCoeffAbs_def, max_le_iff]
  constructor
  · refine Finset.sup_le fun ij _ ↦ ?_
    dsimp [indepSetToIQP, Matrix.diagonal]
    split_ifs <;> omega
  · refine Finset.sup_le fun rcol _ ↦ ?_
    rcases rcol with ⟨r, col⟩
    dsimp only [indepSetToIQP, indepSetIQPMatrixA]
    split_ifs with h1 h2 h3 h4 h4_ne h5_adj
    · dsimp [singleCol]; split_ifs <;> omega
    · dsimp [singleCol]; split_ifs <;> omega
    · dsimp only
      let m₂ := r.1 - 2 * k
      have hm₂ : m₂ < k * n := by omega
      have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
      let u : Fin n := ⟨m₂ % n, Nat.mod_lt _ hn⟩
      rw [singleCol_two_disjoint _ (2 * vertexInt u + 1) (-1) col]
      have hu1 : 1 ≤ vertexInt u := one_le_vertexInt u
      have hu2 : vertexInt u ≤ (n : ℤ) := vertexInt_le u
      split_ifs <;> omega
    · dsimp only
      let m₃ := r.1 - (2 * k + k * n)
      have hm₃ : m₃ < k * k * n := by omega
      have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
      let w : Fin n := ⟨m₃ % n, Nat.mod_lt _ hn⟩
      rw [singleCol_four_disjoint h4_ne (2 * vertexInt w) (2 * vertexInt w) col]
      have hw1 : 1 ≤ vertexInt w := one_le_vertexInt w
      have hw2 : vertexInt w ≤ (n : ℤ) := vertexInt_le w
      split_ifs <;> omega
    · simp
    · dsimp only
      let m₄ := r.1 - (2 * k + k * n + k * k * n)
      have hm₄ : m₄ < k * k * n * n := by
        have hr : r.1 < 2 * k + k * n + k * k * n + k * k * n * n := r.2; omega
      have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      let u : Fin n := ⟨(m₄ / n) % n, Nat.mod_lt _ hn⟩
      let v : Fin n := ⟨m₄ % n, Nat.mod_lt _ hn⟩
      rw [singleCol_four_disjoint h5_adj.1 (2 * vertexInt u) (2 * vertexInt v) col]
      have hu1 : 1 ≤ vertexInt u := one_le_vertexInt u
      have hu2 : vertexInt u ≤ (n : ℤ) := vertexInt_le u
      have hv1 : 1 ≤ vertexInt v := one_le_vertexInt v
      have hv2 : vertexInt v ≤ (n : ℤ) := vertexInt_le v
      split_ifs <;> omega
    · simp

/-- Every right-hand side entry $b_r$ of `indepSetToIQP G k` has magnitude at most
$2n^2 + 1 = O(n^2)$ (`main.tex` line 308: *"Moreover, the largest coefficient is of order
$O(n^2)$"*). -/
theorem indepSetToIQP_natAbs_b_le {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (r : Fin (indepSetIQPNumConstraints n k)) :
    ((indepSetToIQP G k).b r).natAbs ≤ 2 * n ^ 2 + 1 := by
  dsimp only [indepSetToIQP, indepSetIQPVecB]
  split_ifs with h1 h2 h3 h4 h4_ne h5_adj
  · omega
  · have : n ≤ 2 * n ^ 2 + 1 := by nlinarith
    omega
  · let m₂ := r.1 - 2 * k
    have hm₂ : m₂ < k * n := by omega
    have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
    let u : Fin n := ⟨m₂ % n, Nat.mod_lt _ hn⟩
    have hu1 : 1 ≤ vertexInt u := one_le_vertexInt u
    have hu2 : vertexInt u ≤ (n : ℤ) := vertexInt_le u
    have hprod : vertexInt u * (vertexInt u + 1) ≤ ((2 * n ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast; nlinarith
    have hnonneg : 0 ≤ vertexInt u * (vertexInt u + 1) := by nlinarith
    dsimp only [u, m₂] at hprod hnonneg
    omega
  · let m₃ := r.1 - (2 * k + k * n)
    have hm₃ : m₃ < k * k * n := by omega
    have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
    let w : Fin n := ⟨m₃ % n, Nat.mod_lt _ hn⟩
    have hw1 : 1 ≤ vertexInt w := one_le_vertexInt w
    have hw2 : vertexInt w ≤ (n : ℤ) := vertexInt_le w
    have hbd : 2 * (vertexInt w) ^ 2 - 1 ≤ ((2 * n ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast; nlinarith
    have hnonneg : 0 ≤ 2 * (vertexInt w) ^ 2 - 1 := by nlinarith
    dsimp only [w, m₃] at hbd hnonneg
    omega
  · omega
  · let m₄ := r.1 - (2 * k + k * n + k * k * n)
    have hm₄ : m₄ < k * k * n * n := by
      have hr : r.1 < 2 * k + k * n + k * k * n + k * k * n * n := r.2; omega
    have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
    let u : Fin n := ⟨(m₄ / n) % n, Nat.mod_lt _ hn⟩
    let v : Fin n := ⟨m₄ % n, Nat.mod_lt _ hn⟩
    have hu1 : 1 ≤ vertexInt u := one_le_vertexInt u
    have hu2 : vertexInt u ≤ (n : ℤ) := vertexInt_le u
    have hv1 : 1 ≤ vertexInt v := one_le_vertexInt v
    have hv2 : vertexInt v ≤ (n : ℤ) := vertexInt_le v
    have hbd : (vertexInt v) ^ 2 + (vertexInt u) ^ 2 - 1 ≤ ((2 * n ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast; nlinarith
    have hnonneg : 0 ≤ (vertexInt v) ^ 2 + (vertexInt u) ^ 2 - 1 := by nlinarith
    dsimp only [u, v, m₄] at hbd hnonneg
    omega
  · omega

/-! ### Section 5: Exact Feasibility Equivalence for `indepSetToIQP` -/

private lemma mul_add_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) :
    a * B + b < A * B := by
  calc a * B + b < a * B + B := Nat.add_lt_add_left hb _
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right B ha

private lemma mul_add_div {a b B : ℕ} (hb : b < B) :
    (a * B + b) / B = a := by
  have hB : 0 < B := Nat.pos_of_ne_zero (by omega)
  rw [mul_comm a B, Nat.mul_add_div hB, Nat.div_eq_of_lt hb, add_zero]

private lemma mul_add_mod {a b B : ℕ} (hb : b < B) :
    (a * B + b) % B = b := by
  rw [mul_comm a B, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma mulVec_singleCol_two {N : ℕ} (col₁ col₂ : Fin N) (c₁ c₂ : ℤ) (z : Fin N → ℤ) :
    (∑ j : Fin N, (singleCol col₁ c₁ j + singleCol col₂ c₂ j) * z j) =
      c₁ * z col₁ + c₂ * z col₂ := by
  simp only [add_mul, Finset.sum_add_distrib, sum_singleCol_mul]

private lemma mulVec_singleCol_four {N : ℕ} (col₁ col₂ col₃ col₄ : Fin N) (c₁ c₂ c₃ c₄ : ℤ)
    (z : Fin N → ℤ) :
    (∑ j : Fin N,
        (singleCol col₁ c₁ j + singleCol col₂ c₂ j +
          singleCol col₃ c₃ j + singleCol col₄ c₄ j) * z j) =
      c₁ * z col₁ + c₂ * z col₂ + c₃ * z col₃ + c₄ * z col₄ := by
  simp only [add_mul, Finset.sum_add_distrib, sum_singleCol_mul]

/-- Exact feasibility equivalence for `indepSetToIQP G k`: a vector $z \in \mathbb{Z}^{2k}$ with
$x = \mathrm{extractX}\,z$ and $y = \mathrm{extractY}\,z$ satisfies $Az \le b$ if and only if
$(x, y)$ satisfies the choice constraints (1)--(2), the identity
constraints (3), and the edge constraints (4). -/
theorem indepSetToIQP_isFeasible_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (z : Fin (2 * k) → ℤ) :
    (indepSetToIQP G k).IsFeasible z ↔
      SatisfiesChoiceConstraints n (extractX z) (extractY z) ∧
        SatisfiesIdentityConstraints n (extractX z) (extractY z) ∧
        SatisfiesEdgeConstraints G (extractX z) (extractY z) := by
  constructor
  · intro hfeas
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i
      have h1 := hfeas ⟨i.1, by
        have := i.2; change i.1 < 2 * k + k * n + k * k * n + k * k * n * n; omega⟩
      have h2 := hfeas ⟨k + i.1, by
        have := i.2; change k + i.1 < 2 * k + k * n + k * k * n + k * k * n * n; omega⟩
      have h1_lt : i.1 < k := i.2
      have h1_eq : (⟨i.1, h1_lt⟩ : Fin k) = i := Fin.ext rfl
      have h2_not : ¬ (k + i.1 < k) := by omega
      have h2_lt : k + i.1 < 2 * k := by omega
      have h2_sub : (⟨k + i.1 - k, by omega⟩ : Fin k) = i := by ext; dsimp; omega
      change (∑ col : Fin (2 * k),
        indepSetIQPMatrixA G k ⟨i.1, _⟩ col * z col) ≤ indepSetIQPVecB G k ⟨i.1, _⟩ at h1
      change (∑ col : Fin (2 * k),
        indepSetIQPMatrixA G k ⟨k + i.1, _⟩ col * z col) ≤ indepSetIQPVecB G k ⟨k + i.1, _⟩ at h2
      dsimp only [indepSetIQPMatrixA, indepSetIQPVecB] at h1 h2
      simp only [h1_lt, ↓reduceDIte, h1_eq, sum_singleCol_mul] at h1
      simp only [h2_not, h2_lt, ↓reduceDIte, h2_sub, sum_singleCol_mul] at h2
      dsimp [extractX]
      omega
    · intro i r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrn⟩
      let u : Fin n := intToVertex r ⟨hr1, hrn⟩
      have hu_eq : vertexInt u = r := vertexInt_intToVertex r ⟨hr1, hrn⟩
      have hm₂_lt : i.1 * n + u.1 < k * n := mul_add_lt i.2 u.2
      let row : Fin (indepSetIQPNumConstraints n k) :=
        ⟨2 * k + (i.1 * n + u.1), by rw [indepSetIQPNumConstraints_def]; omega⟩
      have hrow := hfeas row
      change (∑ col : Fin (2 * k),
        indepSetIQPMatrixA G k row col * z col) ≤ indepSetIQPVecB G k row at hrow
      have hnot1 : ¬ (row.1 < k) := by dsimp [row]; omega
      have hnot2 : ¬ (row.1 < 2 * k) := by dsimp [row]; omega
      have hlt3 : row.1 < 2 * k + k * n := by dsimp [row]; omega
      have hm₂_eq : row.1 - 2 * k = i.1 * n + u.1 := by dsimp [row]; omega
      dsimp only [indepSetIQPMatrixA, indepSetIQPVecB] at hrow
      simp only [hnot1, hnot2, hlt3, ↓reduceDIte] at hrow
      have hi_eq : (⟨(row.1 - 2 * k) / n,
          Nat.div_lt_of_lt_mul (by rw [mul_comm n k, hm₂_eq]; exact hm₂_lt)⟩ : Fin k) = i := by
        ext; dsimp; rw [hm₂_eq, mul_add_div u.2]
      have hu_fin : (⟨(row.1 - 2 * k) % n,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := u.2; omega))⟩ : Fin n) = u := by
        ext; dsimp; rw [hm₂_eq, mul_add_mod u.2]
      rw [hi_eq, hu_fin, mulVec_singleCol_two, hu_eq] at hrow
      rw [secantFun_def]
      dsimp only [extractX, extractY]
      linarith
    · intro i j hij v hv
      rcases Finset.mem_Icc.mp hv with ⟨hv1, hvn⟩
      let w : Fin n := intToVertex v ⟨hv1, hvn⟩
      have hw_eq : vertexInt w = v := vertexInt_intToVertex v ⟨hv1, hvn⟩
      have hij_lt : i.1 * k + j.1 < k * k := mul_add_lt i.2 j.2
      have hm₃_lt : (i.1 * k + j.1) * n + w.1 < k * k * n := mul_add_lt hij_lt w.2
      let row : Fin (indepSetIQPNumConstraints n k) :=
        ⟨2 * k + k * n + ((i.1 * k + j.1) * n + w.1), by
          rw [indepSetIQPNumConstraints_def]; omega⟩
      have hrow := hfeas row
      change (∑ col : Fin (2 * k),
        indepSetIQPMatrixA G k row col * z col) ≤ indepSetIQPVecB G k row at hrow
      have hnot1 : ¬ (row.1 < k) := by dsimp [row]; omega
      have hnot2 : ¬ (row.1 < 2 * k) := by dsimp [row]; omega
      have hnot3 : ¬ (row.1 < 2 * k + k * n) := by dsimp [row]; omega
      have hlt4 : row.1 < 2 * k + k * n + k * k * n := by dsimp [row]; omega
      have hm₃_eq : row.1 - (2 * k + k * n) = (i.1 * k + j.1) * n + w.1 := by dsimp [row]; omega
      dsimp only [indepSetIQPMatrixA, indepSetIQPVecB] at hrow
      simp only [hnot1, hnot2, hnot3, hlt4, ↓reduceDIte] at hrow
      have hi_eq : (⟨((row.1 - (2 * k + k * n)) / n) / k,
          Nat.div_lt_of_lt_mul (by
            rw [mul_comm k k, hm₃_eq, mul_add_div w.2]; exact hij_lt)⟩ : Fin k) = i := by
        ext; dsimp; rw [hm₃_eq, mul_add_div w.2, mul_add_div j.2]
      have hj_eq : (⟨((row.1 - (2 * k + k * n)) / n) % k,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := j.2; omega))⟩ : Fin k) = j := by
        ext; dsimp; rw [hm₃_eq, mul_add_div w.2, mul_add_mod j.2]
      have hw_fin : (⟨(row.1 - (2 * k + k * n)) % n,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := w.2; omega))⟩ : Fin n) = w := by
        ext; dsimp; rw [hm₃_eq, mul_add_mod w.2]
      rw [hi_eq, hj_eq, hw_fin] at hrow
      simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, mulVec_singleCol_four, hw_eq] at hrow
      dsimp only [tangentFun, extractX, extractY]
      linarith
    · intro i j hij u v hadj
      have hij_lt : i.1 * k + j.1 < k * k := mul_add_lt i.2 j.2
      have hiju_lt : (i.1 * k + j.1) * n + u.1 < k * k * n := mul_add_lt hij_lt u.2
      have hm₄_lt : ((i.1 * k + j.1) * n + u.1) * n + v.1 < k * k * n * n :=
        mul_add_lt hiju_lt v.2
      let row : Fin (indepSetIQPNumConstraints n k) :=
        ⟨2 * k + k * n + k * k * n + (((i.1 * k + j.1) * n + u.1) * n + v.1), by
          rw [indepSetIQPNumConstraints_def]; omega⟩
      have hrow := hfeas row
      change (∑ col : Fin (2 * k),
        indepSetIQPMatrixA G k row col * z col) ≤ indepSetIQPVecB G k row at hrow
      have hnot1 : ¬ (row.1 < k) := by dsimp [row]; omega
      have hnot2 : ¬ (row.1 < 2 * k) := by dsimp [row]; omega
      have hnot3 : ¬ (row.1 < 2 * k + k * n) := by dsimp [row]; omega
      have hnot4 : ¬ (row.1 < 2 * k + k * n + k * k * n) := by dsimp [row]; omega
      have hm₄_eq : row.1 - (2 * k + k * n + k * k * n) =
          ((i.1 * k + j.1) * n + u.1) * n + v.1 := by dsimp [row]; omega
      dsimp only [indepSetIQPMatrixA, indepSetIQPVecB] at hrow
      simp only [hnot1, hnot2, hnot3, hnot4, ↓reduceDIte] at hrow
      have hi_eq : (⟨(((row.1 - (2 * k + k * n + k * k * n)) / n) / n) / k,
          Nat.div_lt_of_lt_mul (by
            rw [mul_comm k k, hm₄_eq, mul_add_div v.2, mul_add_div u.2]; exact hij_lt)⟩ : Fin k) =
          i := by
        ext; dsimp; rw [hm₄_eq, mul_add_div v.2, mul_add_div u.2, mul_add_div j.2]
      have hj_eq : (⟨(((row.1 - (2 * k + k * n + k * k * n)) / n) / n) % k,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := j.2; omega))⟩ : Fin k) = j := by
        ext; dsimp; rw [hm₄_eq, mul_add_div v.2, mul_add_div u.2, mul_add_mod j.2]
      have hu_fin : (⟨((row.1 - (2 * k + k * n + k * k * n)) / n) % n,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := u.2; omega))⟩ : Fin n) = u := by
        ext; dsimp; rw [hm₄_eq, mul_add_div v.2, mul_add_mod u.2]
      have hv_fin : (⟨(row.1 - (2 * k + k * n + k * k * n)) % n,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := v.2; omega))⟩ : Fin n) = v := by
        ext; dsimp; rw [hm₄_eq, mul_add_mod v.2]
      rw [hi_eq, hj_eq, hu_fin, hv_fin] at hrow
      simp only [ne_eq, hij, not_false_eq_true, hadj, and_self, ↓reduceIte,
        mulVec_singleCol_four] at hrow
      dsimp only [tangentFun, extractX, extractY]
      linarith
  · rintro ⟨⟨hx, hy⟩, hid, hedge⟩ r
    change (∑ col : Fin (2 * k),
      indepSetIQPMatrixA G k r col * z col) ≤ indepSetIQPVecB G k r
    dsimp only [indepSetIQPMatrixA, indepSetIQPVecB]
    split_ifs with h1 h2 h3 h4 h4_ne h5_adj
    · rw [sum_singleCol_mul]
      have := (hx ⟨r.1, h1⟩).1
      dsimp [extractX] at this
      linarith
    · rw [sum_singleCol_mul]
      have := (hx ⟨r.1 - k, by omega⟩).2
      dsimp [extractX] at this
      linarith
    · rw [mulVec_singleCol_two]
      let m₂ := r.1 - 2 * k
      have hm₂ : m₂ < k * n := by omega
      have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
      let i : Fin k := ⟨m₂ / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₂)⟩
      let u : Fin n := ⟨m₂ % n, Nat.mod_lt _ hn⟩
      have hsec := hy i (vertexInt u) (vertexInt_mem_Icc u)
      rw [secantFun_def] at hsec
      dsimp only [extractX, extractY] at hsec
      linarith
    · rw [mulVec_singleCol_four]
      let m₃ := r.1 - (2 * k + k * n)
      have hm₃ : m₃ < k * k * n := by omega
      have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
      have hm₃_div : m₃ / n < k * k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃)
      have hk : 0 < k := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃_div
      let i : Fin k := ⟨(m₃ / n) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃_div)⟩
      let j : Fin k := ⟨(m₃ / n) % k, Nat.mod_lt _ hk⟩
      let w : Fin n := ⟨m₃ % n, Nat.mod_lt _ hn⟩
      have hid_w := hid i j h4_ne (vertexInt w) (vertexInt_mem_Icc w)
      dsimp only [tangentFun, extractX, extractY] at hid_w
      linarith
    · simp
    · rw [mulVec_singleCol_four]
      let m₄ := r.1 - (2 * k + k * n + k * k * n)
      have hm₄ : m₄ < k * k * n * n := by
        have hr : r.1 < 2 * k + k * n + k * k * n + k * k * n * n := r.2; omega
      have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / n < k * k * n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / n) / n < k * k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < k := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin k :=
        ⟨((m₄ / n) / n) / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin k := ⟨((m₄ / n) / n) % k, Nat.mod_lt _ hk⟩
      let u : Fin n := ⟨(m₄ / n) % n, Nat.mod_lt _ hn⟩
      let v : Fin n := ⟨m₄ % n, Nat.mod_lt _ hn⟩
      have hedge_uv := hedge i j h5_adj.1 u v h5_adj.2
      dsimp only [tangentFun, extractX, extractY] at hedge_uv
      linarith
    · simp

/-! ### Section 6: Soundness and Completeness of the Reduction (`main.tex` lines 309--325) -/

/-- **Main Reduction Equivalence** (`main.tex` lines 145, 309--325):
$G$ contains an independent set of size $k$ (`∃ s : Finset (Fin n), G.IsNIndepSet k s`) if and only
if the constructed IQP instance `indepSetToIQP G k` attains a feasible objective value $\le 0$
(`(indepSetToIQP G k).AttainsMinLe 0`). -/
theorem exists_isNIndepSet_iff_attainsMinLe_zero {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (∃ s : Finset (Fin n), G.IsNIndepSet k s) ↔ (indepSetToIQP G k).AttainsMinLe 0 := by
  constructor
  · rintro ⟨s, hs⟩
    rw [SimpleGraph.isNIndepSet_iff] at hs
    rcases hs with ⟨hindep, hcard⟩
    have hbij := Finset.equivOfCardEq (s := (Finset.univ : Finset (Fin k))) (t := s)
      (by simp [hcard])
    let vOf : Fin k → Fin n := fun i ↦ (hbij ⟨i, Finset.mem_univ i⟩).1
    have hvOf_mem : ∀ i : Fin k, vOf i ∈ (s : Set (Fin n)) :=
      fun i ↦ (hbij ⟨i, Finset.mem_univ i⟩).2
    have hvOf_inj : Function.Injective vOf := by
      intro i j h
      exact Subtype.ext_iff.mp (hbij.injective (Subtype.ext h))
    let x : Fin k → ℤ := fun i ↦ vertexInt (vOf i)
    let y : Fin k → ℤ := fun i ↦ (x i) ^ 2
    have hx_bounds : SatisfiesXBounds n x := fun i ↦
      ⟨one_le_vertexInt (vOf i), vertexInt_le (vOf i)⟩
    have hy_sq : ∀ i : Fin k, y i = (x i) ^ 2 := fun _ ↦ rfl
    have hx_inj : Function.Injective x := vertexInt_injective.comp hvOf_inj
    refine ⟨combineXY x y, ?_, ?_⟩
    · rw [indepSetToIQP_isFeasible_iff, extractX_combineXY, extractY_combineXY]
      refine ⟨choiceConstraints_of_sq hx_bounds hy_sq,
        (satisfiesIdentityConstraints_sq_iff_injective hx_bounds hy_sq).mpr hx_inj,
        (satisfiesEdgeConstraints_sq_iff_not_adj hy_sq).mpr ?_⟩
      intro i j hij u v hxi hxj hadj
      obtain rfl : u = vOf i := vertexInt_injective hxi.symm
      obtain rfl : v = vOf j := vertexInt_injective hxj.symm
      exact hindep (hvOf_mem i) (hvOf_mem j) (fun h ↦ hij (hvOf_inj h)) hadj
    · rw [indepSetToIQP_objective_combineXY]
      exact le_of_eq (indepSetIQPObj_sq x)
  · rintro ⟨z, hfeas, hobj⟩
    rw [indepSetToIQP_isFeasible_iff] at hfeas
    rw [indepSetToIQP_objective_eq] at hobj
    rcases hfeas with ⟨hchoice, hid, hedge⟩
    have hsq := indepSetIQPObj_le_zero_iff_sq.mp ⟨hchoice, hobj⟩
    have hx_bounds : SatisfiesXBounds n (extractX z) := fun i ↦ (hsq i).1
    have hy_sq : ∀ i : Fin k, extractY z i = (extractX z i) ^ 2 := fun i ↦ (hsq i).2
    have hx_inj : Function.Injective (extractX z) :=
      (satisfiesIdentityConstraints_sq_iff_injective hx_bounds hy_sq).mp hid
    have hnot_adj := (satisfiesEdgeConstraints_sq_iff_not_adj hy_sq).mp hedge
    let vOf : Fin k → Fin n := fun i ↦ intToVertex (extractX z i) (hx_bounds i)
    have hvOf_eq : ∀ i : Fin k, vertexInt (vOf i) = extractX z i :=
      fun i ↦ vertexInt_intToVertex (extractX z i) (hx_bounds i)
    have hvOf_inj : Function.Injective vOf := by
      intro i j h
      apply hx_inj
      rw [← hvOf_eq i, ← hvOf_eq j, h]
    let s : Finset (Fin n) := Finset.univ.image vOf
    refine ⟨s, (G.isNIndepSet_iff k s).mpr ⟨?_, ?_⟩⟩
    · intro u hu v hv huv hadj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hij : i ≠ j := fun h ↦ huv (congrArg vOf h)
      exact hnot_adj i j hij (vOf i) (vOf j) (hvOf_eq i).symm (hvOf_eq j).symm hadj
    · rw [Finset.card_image_of_injective _ hvOf_inj, Finset.card_univ, Fintype.card_fin]

/-- Decision-language equivalence for `indepSetToIQPDecision`:
`I ∈ independentSetLanguage ↔ indepSetToIQPDecision I ∈ iqpDecisionLanguage`. -/
theorem indepSetToIQPDecision_mem_iff (I : IndependentSetInstance) :
    I ∈ independentSetLanguage ↔ indepSetToIQPDecision I ∈ iqpDecisionLanguage := by
  rw [mem_independentSetLanguage_iff, mem_iqpDecisionLanguage_iff_attainsMinLe]
  exact exists_isNIndepSet_iff_attainsMinLe_zero I.1.2 I.2

end Papers.arxiv_2608_17818
