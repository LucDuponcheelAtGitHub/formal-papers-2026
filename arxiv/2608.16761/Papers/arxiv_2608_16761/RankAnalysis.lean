module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavan Kumar, Shayan Srinivasa Garani,
   "Non-Binary Quasi-Cyclic LDPC Codes with Entanglement Assistance", arXiv:2608.16761 (v1),
   https://arxiv.org/abs/2608.16761. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2608_16761.Defs

/-!
# Array-Based Non-Binary QC-LDPC Codes, Girth $> 4$, and Exact Parity-Check Rank

This module formalizes Section II (part 2, `main.tex:239-468`) of
*Non-Binary Quasi-Cyclic LDPC Codes with Entanglement Assistance* (`arXiv:2608.16761v1`) by
Pavan Kumar and Shayan Srinivasa Garani:

1. **Model matrix class $C_M$ (`main.tex:241-294`) and block matrix class
   $\mathcal{C}_A$ (`main.tex:294-315`)**:
   - `IsModelMatrixCM`, `classCM`: the class $C_M$ of $r \times r$ model matrices $M = [b_{i,j}]$
     over $\mathbb{F}_r$ (for an odd prime $r$), where $b_{i,j} = k_i x_j$ for bijections
     $k, x : \mathbb{F}_r \simeq \mathbb{F}_r$ with $k_0 = 0, k_1 = 1, x_0 = 0$.
   - `blockMatrixAM`, `classCA`: the associated $r^2 \times r^2$ block matrices
     $\mathbf{A}_M = [D^{(b_{i,j})}]$ and class $\mathcal{C}_A = \{\mathbf{A}_M : M \in C_M\}$.
   - `canonicalModelMatrixH`, `canonicalBlockMatrixH`: the canonical multiplication model matrix
     $M_{\mathbf{H}}(i,j) = ij \bmod r$ and block matrix $\mathbf{H} = [D^{(\mathrm{mod}(ij,r))}]$.
   - `no_fourCycle_blockRowSubmatrix`, `four_lt_egirth_blockRowSubmatrix`,
     `four_lt_girth_blockRowSubmatrix`, `isAcyclic_blockRowSubmatrix_of_subsingleton`: every
     submatrix of $\mathbf{A}_M \in \mathcal{C}_A$ with distinct block-rows is $4$-cycle-free in
     `Matrix.tannerGraph` and has extended girth $> 4$ (`main.tex:312-313`; when at least two
     block-rows are selected its `SimpleGraph.girth` exceeds $4$, whereas with $\le 1$ block-row
     the Tanner graph is acyclic).
2. **Lemma 1 (`main.tex:323-349`) and Remark 1 (`main.tex:350-352`)**:
   - `lemma1_dotProduct_row_canonicalBlockMatrixH` and `remark1_dotProduct_row_blockMatrixAM`:
     Euclidean inner products $\langle R_i^{(k)}, R_j^{(l)} \rangle$ between rows of $\mathbf{H}$
     and of any $\mathbf{A}_M \in \mathcal{C}_A$.
3. **Theorem 2 (`main.tex:353-433`), Corollary 2 (`main.tex:443-450`), and Remark 2
   (`main.tex:451-468`)**:
   - `theorem1_rank_submatrix_canonicalBlockMatrixH` and `corollary1_rank_submatrix_blockMatrixAM`:
     any submatrix of $\mathbf{H}$ or $\mathbf{A}_M \in \mathcal{C}_A$ consisting of $k$
     ($1 \le k \le r$) distinct block-rows has rank $r + (k - 1)(r - 1)$ over $\mathbb{F}_q$
     whenever $\mathrm{char}(\mathbb{F}_q) \nmid r$.
   - `remark2Matrix`, `remark2Matrix_det_ne_zero`, `remark2Matrix_rank_eq_nine`: the explicit
     $9 \times 9$ matrix over $\mathbb{F}_{11}$ in Remark 2 (`main.tex:453-465`) attains full rank
     $9$.
-/

public section

namespace Papers.arxiv_2608_16761

open Finset Matrix SimpleGraph TauCeti

/-! ### 1. Model Matrix Class $C_M$, Block Matrix Class $\mathcal{C}_A$, and Girth $> 4$ -/

section ModelAndBlockClasses

variable {r : ℕ} {F : Type*}

/-- A matrix $M \in \mathbb{F}_r^{r \times r}$ belongs to the model matrix class $C_M$
(Equation (6), `main.tex:243-254`, `312`) if there exist bijections
$k, x : \mathbb{F}_r \simeq \mathbb{F}_r$ with $k(0) = 0$, $k(1) = 1$, and $x(0) = 0$ such that
$M_{i,j} = k(i) \cdot x(j)$ for all $i, j \in \mathbb{F}_r$. -/
def IsModelMatrixCM (M : Matrix (ZMod r) (ZMod r) (ZMod r)) : Prop :=
  ∃ (k x : ZMod r ≃ ZMod r),
    k 0 = 0 ∧ k 1 = 1 ∧ x 0 = 0 ∧ ∀ i j : ZMod r, M i j = k i * x j

/-- Definitional unfolding of `IsModelMatrixCM`. -/
theorem isModelMatrixCM_def (M : Matrix (ZMod r) (ZMod r) (ZMod r)) :
    IsModelMatrixCM M ↔
      ∃ (k x : ZMod r ≃ ZMod r),
        k 0 = 0 ∧ k 1 = 1 ∧ x 0 = 0 ∧ ∀ i j : ZMod r, M i j = k i * x j :=
  Iff.rfl

/-- The set $C_M$ of all $r \times r$ model matrices constructed as in `main.tex:243-294`. -/
def classCM (r : ℕ) : Set (Matrix (ZMod r) (ZMod r) (ZMod r)) :=
  {M | IsModelMatrixCM M}

/-- Membership in `classCM r` is `IsModelMatrixCM`. -/
@[simp]
theorem mem_classCM_iff (M : Matrix (ZMod r) (ZMod r) (ZMod r)) :
    M ∈ classCM r ↔ IsModelMatrixCM M :=
  Iff.rfl

/-- The $r^2 \times r^2$ block parity-check matrix $\mathbf{A}_M = [D^{(b_{i,j})}]$ (Equation
(7), `main.tex:295-305`) associated to a model matrix $M \in C_M$. -/
def blockMatrixAM [Zero F] (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r)) :
    Matrix (ZMod r × ZMod r) (ZMod r × ZMod r) F :=
  qcParityCheckMatrix a M

/-- Definitional unfolding of `blockMatrixAM`. -/
theorem blockMatrixAM_def [Zero F] (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r)) :
    blockMatrixAM a M = qcParityCheckMatrix a M := by
  rfl

/-- Entry of `blockMatrixAM a M` at row `(k, i)` and column `(m, v)`. -/
@[simp]
theorem blockMatrixAM_apply [Zero F] (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r))
    (k i m v : ZMod r) :
    blockMatrixAM a M (k, i) (m, v) = if v = i + M k m then a i else 0 := by
  rw [blockMatrixAM_def, qcParityCheckMatrix_apply]

/-- The class $\mathcal{C}_A = \{\mathbf{A}_M : M \in C_M\}$ of block parity-check matrices
(Equation (8), `main.tex:308-310`). -/
def classCA [Zero F] (a : ZMod r → F) :
    Set (Matrix (ZMod r × ZMod r) (ZMod r × ZMod r) F) :=
  blockMatrixAM a '' classCM r

/-- Membership in `classCA a`. -/
@[simp]
theorem mem_classCA_iff [Zero F] (a : ZMod r → F)
    (A : Matrix (ZMod r × ZMod r) (ZMod r × ZMod r) F) :
    A ∈ classCA a ↔ ∃ M ∈ classCM r, blockMatrixAM a M = A :=
  Iff.rfl

/-- The canonical multiplication model matrix $M_{\mathbf{H}}(i,j) = i \cdot j \in \mathbb{F}_r$
underlying the specific block matrix $\mathbf{H} = [D^{(\mathrm{mod}(ij, r))}]$
(`main.tex:314-315`). -/
def canonicalModelMatrixH (r : ℕ) : Matrix (ZMod r) (ZMod r) (ZMod r) :=
  Matrix.of fun i j ↦ i * j

/-- Entry of `canonicalModelMatrixH r` at `(i, j)`. -/
@[simp]
theorem canonicalModelMatrixH_apply (i j : ZMod r) :
    canonicalModelMatrixH r i j = i * j := by
  rfl

/-- The canonical multiplication model matrix $M_{\mathbf{H}}$ belongs to $C_M$. -/
theorem isModelMatrixCM_canonicalModelMatrixH :
    IsModelMatrixCM (canonicalModelMatrixH r) :=
  ⟨Equiv.refl (ZMod r), Equiv.refl (ZMod r), rfl, rfl, rfl, fun _ _ ↦ rfl⟩

/-- The specific block matrix $\mathbf{H} = [D^{(\mathrm{mod}(ij, r))}]_{0 \le i,j \le r-1}$
(`main.tex:314-315`). -/
def canonicalBlockMatrixH [Zero F] (a : ZMod r → F) :
    Matrix (ZMod r × ZMod r) (ZMod r × ZMod r) F :=
  blockMatrixAM a (canonicalModelMatrixH r)

/-- Definitional unfolding of `canonicalBlockMatrixH`. -/
theorem canonicalBlockMatrixH_def [Zero F] (a : ZMod r → F) :
    canonicalBlockMatrixH a = blockMatrixAM a (canonicalModelMatrixH r) := by
  rfl

/-- The specific block matrix $\mathbf{H}$ belongs to the class $\mathcal{C}_A$
(`main.tex:314-315`). -/
theorem canonicalBlockMatrixH_mem_classCA [Zero F] (a : ZMod r → F) :
    canonicalBlockMatrixH a ∈ classCA a :=
  ⟨canonicalModelMatrixH r, isModelMatrixCM_canonicalModelMatrixH, rfl⟩

/-- The submatrix of $\mathbf{A}_M$ consisting of the block-rows indexed by $f : \iota \to
\mathbb{Z}_r$ (`main.tex:353`, `443`, `473`, `569`). -/
def blockRowSubmatrix [Zero F] {ι : Type*}
    (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r)) (f : ι → ZMod r) :
    Matrix (ι × ZMod r) (ZMod r × ZMod r) F :=
  qcParityCheckMatrix a (M.submatrix f id)

/-- Definitional unfolding of `blockRowSubmatrix`. -/
theorem blockRowSubmatrix_def [Zero F] {ι : Type*}
    (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r)) (f : ι → ZMod r) :
    blockRowSubmatrix a M f = qcParityCheckMatrix a (M.submatrix f id) := by
  rfl

/-- Entry of `blockRowSubmatrix a M f` at row `(s, i)` and column `(m, v)`. -/
@[simp]
theorem blockRowSubmatrix_apply [Zero F] {ι : Type*}
    (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r)) (f : ι → ZMod r)
    (s : ι) (i m v : ZMod r) :
    blockRowSubmatrix a M f (s, i) (m, v) = blockMatrixAM a M (f s, i) (m, v) := by
  rw [blockRowSubmatrix_def, blockMatrixAM_def, qcParityCheckMatrix_apply,
    qcParityCheckMatrix_apply, Matrix.submatrix_apply, id_eq]

/-- Row `(s, i)` of `blockRowSubmatrix a M f` is row `(f s, i)` of `blockMatrixAM a M`. -/
theorem row_blockRowSubmatrix [Zero F] {ι : Type*}
    (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r)) (f : ι → ZMod r)
    (s : ι) (i : ZMod r) :
    (blockRowSubmatrix a M f).row (s, i) = (blockMatrixAM a M).row (f s, i) := by
  ext ⟨m, v⟩
  exact blockRowSubmatrix_apply a M f s i m v

/-- For any model matrix $M \in C_M$ and any two distinct rows $i_0 \ne i_1$, the difference vector
$R_{i_1} - R_{i_0}$ has all distinct entries in $\mathbb{F}_r$ (`main.tex:312`). -/
theorem IsModelMatrixCM.sub_ne_sub [Fact (Nat.Prime r)]
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {i₀ i₁ j₀ j₁ : ZMod r} (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁) :
    M i₁ j₀ - M i₀ j₀ ≠ M i₁ j₁ - M i₀ j₁ := by
  obtain ⟨k, x, -, -, -, hM_eq⟩ := hM
  intro hEq
  have hfac : (k i₁ - k i₀) * (x j₀ - x j₁) = 0 := by
    calc
      (k i₁ - k i₀) * (x j₀ - x j₁) =
          (k i₁ * x j₀ - k i₀ * x j₀) - (k i₁ * x j₁ - k i₀ * x j₁) := by ring
      _ = (M i₁ j₀ - M i₀ j₀) - (M i₁ j₁ - M i₀ j₁) := by
          simp only [hM_eq]
      _ = 0 := sub_eq_zero.mpr hEq
  rcases mul_eq_zero.mp hfac with hk0 | hx0
  · exact hi (k.injective (sub_eq_zero.mp hk0).symm)
  · exact hj (x.injective (sub_eq_zero.mp hx0))

/-- By Corollary 1, for any $M \in C_M$ and any injective selection
$f : \iota \to \mathbb{Z}_r$ of distinct block-rows, the Tanner graph of the submatrix
`blockRowSubmatrix a M f` has no $4$-cycles (`main.tex:312-313`, `502`, `571`). -/
theorem no_fourCycle_blockRowSubmatrix [Fact (Nat.Prime r)] [Zero F] {ι : Type*}
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : ι → ZMod r} (hf : Function.Injective f) :
    ¬ ∃ (v : (ZMod r × ZMod r) ⊕ (ι × ZMod r))
        (w : (blockRowSubmatrix a M f).tannerGraph.Walk v v),
        w.IsCycle ∧ w.length = 4 := by
  rw [blockRowSubmatrix_def, corollary_4_cycle_free ha]
  intro i₀ i₁ j₀ j₁ hi hj
  exact hM.sub_ne_sub (hf.ne hi) hj

/-- The Tanner graph of $\mathbf{A}_M$ for $M \in C_M$ has no $4$-cycles (`main.tex:312-313`). -/
theorem no_fourCycle_blockMatrixAM [Fact (Nat.Prime r)] [Zero F]
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M) :
    ¬ ∃ (v : (ZMod r × ZMod r) ⊕ (ZMod r × ZMod r))
        (w : (blockMatrixAM a M).tannerGraph.Walk v v),
        w.IsCycle ∧ w.length = 4 :=
  no_fourCycle_blockRowSubmatrix ha hM Function.injective_id

/-- The extended girth of the Tanner graph of any distinct-block-row submatrix of
$\mathbf{A}_M \in \mathcal{C}_A$ satisfies `4 < (blockRowSubmatrix a M f).tannerGraph.egirth`
(`main.tex:312-313`, `485`, `571`). -/
theorem four_lt_egirth_blockRowSubmatrix [Fact (Nat.Prime r)] [Zero F] {ι : Type*}
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : ι → ZMod r} (hf : Function.Injective f) :
    4 < (blockRowSubmatrix a M f).tannerGraph.egirth :=
  four_lt_egirth_tannerGraph_of_no_fourCycle _ (no_fourCycle_blockRowSubmatrix ha hM hf)

/-- The extended girth of `(blockMatrixAM a M).tannerGraph` for $M \in C_M$ satisfies
`4 < (blockMatrixAM a M).tannerGraph.egirth` (`main.tex:312-313`). -/
theorem four_lt_egirth_blockMatrixAM [Fact (Nat.Prime r)] [Zero F]
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M) :
    4 < (blockMatrixAM a M).tannerGraph.egirth :=
  four_lt_egirth_blockRowSubmatrix ha hM Function.injective_id

/-- When $r \ge 3$ is an odd prime and the block-row index type $\iota$ has at least two distinct
elements, `(blockRowSubmatrix a M f).tannerGraph` contains an explicit $8$-cycle and is therefore
not acyclic. -/
theorem not_isAcyclic_blockRowSubmatrix [Fact (Nat.Prime r)] (hr : 3 ≤ r) [Zero F]
    {ι : Type*} [Nontrivial ι]
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : ι → ZMod r} (hf : Function.Injective f) :
    ¬ (blockRowSubmatrix a M f).tannerGraph.IsAcyclic := by
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne ι
  obtain ⟨k, x, -, -, -, hM_eq⟩ := hM
  let d : ZMod r := k (f i₁) - k (f i₀)
  have hd : d ≠ 0 := sub_ne_zero.mpr (k.injective.ne (hf.ne hi.symm))
  let j₀ : ZMod r := x.symm 0
  let j₁ : ZMod r := x.symm d⁻¹
  let j₂ : ZMod r := x.symm (d⁻¹ * 2)
  have hδ : ∀ m : ZMod r, M (f i₁) m - M (f i₀) m = d * x m := fun m ↦ by
    simp only [hM_eq, d]
    ring
  have hδ₀ : M (f i₁) j₀ - M (f i₀) j₀ = 0 := by
    rw [hδ, Equiv.apply_symm_apply, mul_zero]
  have hδ₁ : M (f i₁) j₁ - M (f i₀) j₁ = 1 := by
    rw [hδ, Equiv.apply_symm_apply, mul_inv_cancel₀ hd]
  have hδ₂ : M (f i₁) j₂ - M (f i₀) j₂ = 2 := by
    rw [hδ, Equiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have h10 : (1 : ZMod r) ≠ 0 := one_ne_zero
  have h20 : (2 : ZMod r) ≠ 0 := by
    intro h2
    have hvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h2)
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hvd
    omega
  have h21 : (2 : ZMod r) ≠ 1 := by
    intro h21
    apply h10
    calc
      (1 : ZMod r) = 2 - 1 := by ring
      _ = 1 - 1 := by rw [h21]
      _ = 0 := sub_self 1
  have hj₀₁ : j₀ ≠ j₁ := by
    intro h
    have : M (f i₁) j₀ - M (f i₀) j₀ = M (f i₁) j₁ - M (f i₀) j₁ := by rw [h]
    rw [hδ₀, hδ₁] at this
    exact h10 this.symm
  have hj₀₂ : j₀ ≠ j₂ := by
    intro h
    have : M (f i₁) j₀ - M (f i₀) j₀ = M (f i₁) j₂ - M (f i₀) j₂ := by rw [h]
    rw [hδ₀, hδ₂] at this
    exact h20 this.symm
  have hj₁₂ : j₁ ≠ j₂ := by
    intro h
    have : M (f i₁) j₁ - M (f i₀) j₁ = M (f i₁) j₂ - M (f i₀) j₂ := by rw [h]
    rw [hδ₁, hδ₂] at this
    exact h21 this.symm
  let A₀ : ZMod r := M (f i₀) j₀
  let A₁ : ZMod r := M (f i₀) j₁
  let A₂ : ZMod r := M (f i₀) j₂
  let r₀ : ZMod r := 0
  let r₁ : ZMod r := -1
  let r₂ : ZMod r := 1
  let r₃ : ZMod r := 0
  let c₀ : ZMod r := A₀
  let c₁ : ZMod r := A₁
  let c₂ : ZMod r := A₂ + 1
  let c₃ : ZMod r := A₁ + 1
  let v₀ : (ZMod r × ZMod r) ⊕ (ι × ZMod r) := .inl (j₀, c₀)
  let v₁ : (ZMod r × ZMod r) ⊕ (ι × ZMod r) := .inr (i₀, r₀)
  let v₂ : (ZMod r × ZMod r) ⊕ (ι × ZMod r) := .inl (j₁, c₁)
  let v₃ : (ZMod r × ZMod r) ⊕ (ι × ZMod r) := .inr (i₁, r₁)
  let v₄ : (ZMod r × ZMod r) ⊕ (ι × ZMod r) := .inl (j₂, c₂)
  let v₅ : (ZMod r × ZMod r) ⊕ (ι × ZMod r) := .inr (i₀, r₂)
  let v₆ : (ZMod r × ZMod r) ⊕ (ι × ZMod r) := .inl (j₁, c₃)
  let v₇ : (ZMod r × ZMod r) ⊕ (ι × ZMod r) := .inr (i₁, r₃)
  have hadj₁ : (blockRowSubmatrix a M f).tannerGraph.Adj v₀ v₁ := by
    rw [blockRowSubmatrix_def, qcParityCheckMatrix_tannerGraph_adj_iff ha]
    simp [c₀, r₀, A₀]
  have hadj₂ : (blockRowSubmatrix a M f).tannerGraph.Adj v₁ v₂ := by
    rw [adj_comm, blockRowSubmatrix_def, qcParityCheckMatrix_tannerGraph_adj_iff ha]
    simp [c₁, r₀, A₁]
  have hadj₃ : (blockRowSubmatrix a M f).tannerGraph.Adj v₂ v₃ := by
    rw [blockRowSubmatrix_def, qcParityCheckMatrix_tannerGraph_adj_iff ha]
    dsimp [c₁, r₁, A₁]
    calc
      M (f i₀) j₁ = M (f i₁) j₁ - (M (f i₁) j₁ - M (f i₀) j₁) := by ring
      _ = M (f i₁) j₁ - 1 := by rw [hδ₁]
      _ = -1 + M (f i₁) j₁ := by ring
  have hadj₄ : (blockRowSubmatrix a M f).tannerGraph.Adj v₃ v₄ := by
    rw [adj_comm, blockRowSubmatrix_def, qcParityCheckMatrix_tannerGraph_adj_iff ha]
    dsimp [c₂, r₁, A₂]
    calc
      M (f i₀) j₂ + 1 = M (f i₁) j₂ - (M (f i₁) j₂ - M (f i₀) j₂) + 1 := by ring
      _ = M (f i₁) j₂ - 2 + 1 := by rw [hδ₂]
      _ = -1 + M (f i₁) j₂ := by ring
  have hadj₅ : (blockRowSubmatrix a M f).tannerGraph.Adj v₄ v₅ := by
    rw [blockRowSubmatrix_def, qcParityCheckMatrix_tannerGraph_adj_iff ha]
    dsimp [c₂, r₂, A₂]
    ring
  have hadj₆ : (blockRowSubmatrix a M f).tannerGraph.Adj v₅ v₆ := by
    rw [adj_comm, blockRowSubmatrix_def, qcParityCheckMatrix_tannerGraph_adj_iff ha]
    dsimp [c₃, r₂, A₁]
    ring
  have hadj₇ : (blockRowSubmatrix a M f).tannerGraph.Adj v₆ v₇ := by
    rw [blockRowSubmatrix_def, qcParityCheckMatrix_tannerGraph_adj_iff ha]
    dsimp [c₃, r₃, A₁]
    calc
      M (f i₀) j₁ + 1 = M (f i₁) j₁ - (M (f i₁) j₁ - M (f i₀) j₁) + 1 := by ring
      _ = M (f i₁) j₁ - 1 + 1 := by rw [hδ₁]
      _ = 0 + M (f i₁) j₁ := by ring
  have hadj₈ : (blockRowSubmatrix a M f).tannerGraph.Adj v₇ v₀ := by
    rw [adj_comm, blockRowSubmatrix_def, qcParityCheckMatrix_tannerGraph_adj_iff ha]
    dsimp [c₀, r₃, A₀]
    calc
      M (f i₀) j₀ = M (f i₁) j₀ - (M (f i₁) j₀ - M (f i₀) j₀) := by ring
      _ = M (f i₁) j₀ - 0 := by rw [hδ₀]
      _ = 0 + M (f i₁) j₀ := by ring
  let p : (blockRowSubmatrix a M f).tannerGraph.Walk v₁ v₀ :=
    .cons hadj₂ (.cons hadj₃ (.cons hadj₄ (.cons hadj₅ (.cons hadj₆ (.cons hadj₇
      (.cons hadj₈ .nil))))))
  let w : (blockRowSubmatrix a M f).tannerGraph.Walk v₀ v₀ := .cons hadj₁ p
  have hr₀₂ : r₀ ≠ r₂ := h10.symm
  have hr₁₃ : r₁ ≠ r₃ := neg_ne_zero.mpr h10
  have hc₁₃ : c₁ ≠ c₃ := by
    dsimp [c₁, c₃]
    intro h
    exact h10 (add_left_cancel (h.symm.trans (add_zero A₁).symm))
  have hp_nodup : p.support.Nodup := by
    dsimp [p, Walk.support, v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇]
    simp [hi, hi.symm, hj₀₁.symm, hj₀₂.symm, hj₁₂, hj₁₂.symm, hr₀₂, hr₁₃, hc₁₃]
  have hw_cycle : w.IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    refine ⟨hp_nodup, ?_⟩
    dsimp [p, Walk.edges, v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇]
    simp [hi, hj₀₁, hj₀₂, hr₀₂]
  intro hacyc
  exact hacyc w hw_cycle

/-- When $r \ge 3$ is an odd prime and the submatrix has at least two distinct block-rows, the
girth (`SimpleGraph.girth`) of `(blockRowSubmatrix a M f).tannerGraph` satisfies
`4 < (blockRowSubmatrix a M f).tannerGraph.girth` (`main.tex:312-313`, `485`, `571`). -/
theorem four_lt_girth_blockRowSubmatrix [Fact (Nat.Prime r)] (hr : 3 ≤ r) [Zero F]
    {ι : Type*} [Nontrivial ι]
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : ι → ZMod r} (hf : Function.Injective f) :
    4 < (blockRowSubmatrix a M f).tannerGraph.girth :=
  four_lt_girth_tannerGraph_of_no_fourCycle _
    (no_fourCycle_blockRowSubmatrix ha hM hf)
    (not_isAcyclic_blockRowSubmatrix hr ha hM hf)

/-- When $r \ge 3$ is an odd prime, the girth (`SimpleGraph.girth`) of
`(blockMatrixAM a M).tannerGraph` for $M \in C_M$ satisfies
`4 < (blockMatrixAM a M).tannerGraph.girth` (`main.tex:312-313`). -/
theorem four_lt_girth_blockMatrixAM [Fact (Nat.Prime r)] (hr : 3 ≤ r) [Zero F]
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M) :
    4 < (blockMatrixAM a M).tannerGraph.girth := by
  have : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr (by omega)
  exact four_lt_girth_blockRowSubmatrix hr ha hM Function.injective_id

/-- When at most one block-row is selected (`[Subsingleton ι]`, in particular $\ell = 1$), each
variable node `(m, v')` in `(blockRowSubmatrix a M f).tannerGraph` has at most one neighbor, so
the Tanner graph is acyclic. -/
theorem isAcyclic_blockRowSubmatrix_of_subsingleton [Zero F] {ι : Type*} [Subsingleton ι]
    (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r)) (f : ι → ZMod r) :
    (blockRowSubmatrix a M f).tannerGraph.IsAcyclic := by
  let G := (blockRowSubmatrix a M f).tannerGraph
  have hadj_inl_unique :
      ∀ {x : ZMod r × ZMod r} {y₁ y₂ : (ZMod r × ZMod r) ⊕ (ι × ZMod r)},
        G.Adj (.inl x) y₁ → G.Adj (.inl x) y₂ → y₁ = y₂ := by
    intro ⟨m, v'⟩ y₁ y₂ h₁ h₂
    rcases y₁ with ⟨_, _⟩ | ⟨s₁, i₁⟩
    · exact False.elim ((Matrix.tannerGraph_adj_inl_inl _ _ _).mp h₁)
    rcases y₂ with ⟨_, _⟩ | ⟨s₂, i₂⟩
    · exact False.elim ((Matrix.tannerGraph_adj_inl_inl _ _ _).mp h₂)
    have hs : s₁ = s₂ := Subsingleton.elim s₁ s₂
    subst hs
    rw [Matrix.tannerGraph_adj_inl_inr] at h₁ h₂
    simp only [blockRowSubmatrix_apply, blockMatrixAM_apply] at h₁ h₂
    have hv₁ : v' = i₁ + M (f s₁) m := by
      by_contra hne
      simp [hne] at h₁
    have hv₂ : v' = i₂ + M (f s₁) m := by
      by_contra hne
      simp [hne] at h₂
    have hi : i₁ = i₂ := by
      calc
        i₁ = v' - M (f s₁) m := by rw [hv₁]; ring
        _ = i₂ := by rw [hv₂]; ring
    subst hi
    rfl
  intro v w hw
  have hlen3 : 3 ≤ w.length := hw.three_le_length
  have hsupp_len : w.support.length = w.length + 1 := Walk.length_support w
  have hchain := List.isChain_iff_getElem.mp w.isChain_adj_support
  have hnodup := hw.support_nodup
  have htail_len : w.support.tail.length = w.length := by
    rw [List.length_tail, hsupp_len]
    omega
  cases hv : v with
  | inl x =>
    have hadj1 : G.Adj (.inl x) (w.support[1]'(by omega)) := by
      simpa [hv] using hchain 0 (by omega)
    have hadj2 : G.Adj (.inl x) (w.support[w.length - 1]'(by omega)) := by
      have hlast_adj := hchain (w.length - 1) (by omega)
      have hsub : w.length - 1 + 1 = w.length := by omega
      have hlast_vert : w.support[w.length - 1 + 1]'(by omega) = .inl x := by
        simp [hsub, hv]
      rw [hlast_vert] at hlast_adj
      exact hlast_adj.symm
    have heq := hadj_inl_unique hadj1 hadj2
    have hidx1 : w.support[1]'(by omega) = w.support.tail[0]'(by omega) := by
      rw [List.getElem_tail]
    have hidx2 :
        w.support[w.length - 1]'(by omega) = w.support.tail[w.length - 2]'(by omega) := by
      rw [List.getElem_tail]
      have hsub2 : w.length - 2 + 1 = w.length - 1 := by omega
      simp [hsub2]
    rw [hidx1, hidx2] at heq
    have hinj :=
      (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨w.length - 2, by omega⟩) heq
    have hval := congrArg Fin.val hinj
    dsimp only at hval
    omega
  | inr y =>
    have hadj0 : G.Adj (.inr y) (w.support[1]'(by omega)) := by
      simpa [hv] using hchain 0 (by omega)
    rcases h1 : w.support[1]'(by omega) with x | y'
    · have hadj_v : G.Adj (.inl x) (w.support[0]'(by omega)) := by
        rw [Walk.support_getElem_zero, hv, ← h1]
        exact hadj0.symm
      have hadj_2 : G.Adj (.inl x) (w.support[2]'(by omega)) := by
        rw [← h1]
        exact hchain 1 (by omega)
      have heq := hadj_inl_unique hadj_v hadj_2
      have hidx_end : w.support[0]'(by omega) = w.support.tail[w.length - 1]'(by omega) := by
        rw [List.getElem_tail, Walk.support_getElem_zero]
        have hsub : w.length - 1 + 1 = w.length := by omega
        simp [hsub]
      have hidx2 : w.support[2]'(by omega) = w.support.tail[1]'(by omega) := by
        rw [List.getElem_tail]
      rw [hidx_end, hidx2] at heq
      have hinj :=
        (List.nodup_iff_injective_getElem.mp hnodup)
          (a₁ := ⟨w.length - 1, by omega⟩) (a₂ := ⟨1, by omega⟩) heq
      have hval := congrArg Fin.val hinj
      dsimp only at hval
      omega
    · rw [h1] at hadj0
      exact False.elim ((Matrix.tannerGraph_adj_inr_inr _ _ _).mp hadj0)

/-- When at most one block-row is selected (`[Subsingleton ι]`, in particular $\ell = 1$), the
extended girth of `(blockRowSubmatrix a M f).tannerGraph` is `⊤`. -/
theorem egirth_blockRowSubmatrix_eq_top_of_subsingleton [Zero F] {ι : Type*} [Subsingleton ι]
    (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r)) (f : ι → ZMod r) :
    (blockRowSubmatrix a M f).tannerGraph.egirth = ⊤ :=
  (isAcyclic_blockRowSubmatrix_of_subsingleton a M f).egirth_eq_top

/-- When at most one block-row is selected (`[Subsingleton ι]`, in particular $\ell = 1$), Mathlib's
`ℕ`-valued `SimpleGraph.girth` totalizes `egirth = ⊤` to `0`. -/
theorem girth_blockRowSubmatrix_eq_zero_of_subsingleton [Zero F] {ι : Type*} [Subsingleton ι]
    (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r)) (f : ι → ZMod r) :
    (blockRowSubmatrix a M f).tannerGraph.girth = 0 :=
  (isAcyclic_blockRowSubmatrix_of_subsingleton a M f).girth_eq_zero

end ModelAndBlockClasses

/-! ### 2. Lemma 1 and Remark 1: Row Inner Products -/

section RowInnerProducts

variable {r : ℕ} {F : Type*}

/-- **Remark 1** (`main.tex:350-352`) generalizing **Lemma 1** (`main.tex:323-331`) to every block
matrix $\mathbf{A}_M \in \mathcal{C}_A$:
For $0 \le i, j, k, l \le r - 1$, let $R_i^{(k)}$ denote the $i$-th row in the $k$-th block-row of
$\mathbf{A}_M$. Under the Euclidean inner product $\langle v, u \rangle = \sum v_m u_m$,
$$\langle R_i^{(k)}, R_j^{(l)} \rangle = \begin{cases}
  r a_i^2, & \text{if } i = j \text{ and } k = l, \\
  0, & \text{if } i \ne j \text{ and } k = l, \\
  a_i a_j, & \text{if } k \ne l.
\end{cases}$$ -/
theorem remark1_dotProduct_row_blockMatrixAM [Fact (Nat.Prime r)] [Field F]
    (a : ZMod r → F) {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    (k l i j : ZMod r) :
    (blockMatrixAM a M).row (k, i) ⬝ᵥ (blockMatrixAM a M).row (l, j) =
      if k = l then (if i = j then (r : F) * (a i) ^ 2 else 0)
      else a i * a j := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hinner :
      ∀ m : ZMod r,
        (∑ v : ZMod r,
          (blockMatrixAM a M).row (k, i) (m, v) * (blockMatrixAM a M).row (l, j) (m, v)) =
        if i + M k m = j + M l m then a i * a j else 0 := fun m ↦ by
    rw [Finset.sum_eq_single (i + M k m)]
    · simp only [Matrix.row_apply, blockMatrixAM_apply, ↓reduceIte, mul_ite, mul_zero]
    · intro v _ hv
      simp [Matrix.row_apply, blockMatrixAM_apply, hv]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  simp_rw [hinner]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp [sq]
    · simp [hij]
  · simp only [hkl, ↓reduceIte]
    obtain ⟨kPerm, xPerm, -, -, -, hM_eq⟩ := hM
    let d : ZMod r := kPerm l - kPerm k
    have hd : d ≠ 0 := sub_ne_zero.mpr (kPerm.injective.ne (Ne.symm hkl))
    let m₀ : ZMod r := xPerm.symm (d⁻¹ * (i - j))
    rw [Finset.sum_eq_single m₀]
    · have hm₀ : i + M k m₀ = j + M l m₀ := by
        simp only [hM_eq, m₀, Equiv.apply_symm_apply]
        have hd_inv : d * (d⁻¹ * (i - j)) = i - j := by
          rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
        calc
          i + kPerm k * (d⁻¹ * (i - j)) = j + (i - j) + kPerm k * (d⁻¹ * (i - j)) := by ring
          _ = j + d * (d⁻¹ * (i - j)) + kPerm k * (d⁻¹ * (i - j)) := by rw [hd_inv]
          _ = j + kPerm l * (d⁻¹ * (i - j)) := by
              dsimp [d]
              ring
      simp [hm₀]
    · intro m _ hm
      have hne : i + M k m ≠ j + M l m := by
        intro hEq
        apply hm
        have hdx : d * xPerm m = i - j := by
          dsimp [d]
          calc
            (kPerm l - kPerm k) * xPerm m =
                (j + kPerm l * xPerm m) - (i + kPerm k * xPerm m) + (i - j) := by ring
            _ = (j + M l m) - (i + M k m) + (i - j) := by simp only [hM_eq]
            _ = i - j := by rw [hEq, sub_self, zero_add]
        have hx : xPerm m = d⁻¹ * (i - j) := by
          rw [← hdx, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
        exact (Equiv.eq_symm_apply xPerm).mpr hx
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))

/-- **Lemma 1** (`main.tex:323-331`):
For $0 \le i, j, k, l \le r - 1$, let $R_i^{(k)}$ represent the $i$-th row in the $k$-th block-row
of $\mathbf{H}$. Then
$$\langle R_i^{(k)}, R_j^{(l)} \rangle = \begin{cases}
  r a_i^2, & \text{if } i = j \text{ and } k = l, \\
  0, & \text{if } i \ne j \text{ and } k = l, \\
  a_i a_j, & \text{if } k \ne l.
\end{cases}$$ -/
theorem lemma1_dotProduct_row_canonicalBlockMatrixH [Fact (Nat.Prime r)] [Field F]
    (a : ZMod r → F) (k l i j : ZMod r) :
    (canonicalBlockMatrixH a).row (k, i) ⬝ᵥ (canonicalBlockMatrixH a).row (l, j) =
      if k = l then (if i = j then (r : F) * (a i) ^ 2 else 0)
      else a i * a j :=
  remark1_dotProduct_row_blockMatrixAM a isModelMatrixCM_canonicalModelMatrixH k l i j

end RowInnerProducts

/-! ### 3. Theorem 2, Corollary 2, and Remark 2 -/

section RankTheorems

variable {r k : ℕ} {F : Type*}

/-- Predicate selecting the $r + (k - 1)(r - 1)$ independent rows in $k$ block-rows of
$\mathbf{A}_M$ (`main.tex:360`): keep all $r$ rows in the first block-row ($s = 0$) and remove the
last row ($i = -1 \in \mathbb{Z}_r$) from each subsequent block-row ($s \ge 1$). -/
def IsBasisRowIdx (p : Fin k × ZMod r) : Prop :=
  p.1.val = 0 ∨ p.2 ≠ (-1 : ZMod r)

/-- Definitional unfolding of `IsBasisRowIdx`. -/
theorem isBasisRowIdx_iff (p : Fin k × ZMod r) :
    IsBasisRowIdx p ↔ p.1.val = 0 ∨ p.2 ≠ (-1 : ZMod r) :=
  Iff.rfl

/-- Decidable instance for `IsBasisRowIdx`. -/
instance instDecidablePredIsBasisRowIdx :
    DecidablePred (IsBasisRowIdx (r := r) (k := k)) :=
  fun p ↦ inferInstanceAs (Decidable (p.1.val = 0 ∨ p.2 ≠ (-1 : ZMod r)))

/-- The number of basis row indices `{p : Fin k × ZMod r // IsBasisRowIdx p}` when $1 \le k$ is
$r + (k - 1)(r - 1)$. -/
theorem card_isBasisRowIdx [NeZero r] (hk : 1 ≤ k) :
    Fintype.card {p : Fin k × ZMod r // IsBasisRowIdx p} = r + (k - 1) * (r - 1) := by
  have hr : 1 ≤ r := Nat.succ_le_of_lt (NeZero.pos r)
  have hcompl :
      Fintype.card {p : Fin k × ZMod r // ¬ IsBasisRowIdx p} = k - 1 := by
    let e : {p : Fin k × ZMod r // ¬ IsBasisRowIdx p} ≃ {s : Fin k // s.val ≠ 0} :=
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p.1, fun h0 ↦ hp (Or.inl h0)⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨(s, -1), fun h ↦ h.elim hs (fun hne ↦ hne rfl)⟩
        left_inv := fun ⟨⟨s, i⟩, hp⟩ ↦ by
          have hi : i = -1 := Decidable.not_not.mp (not_or.mp hp).2
          subst hi
          rfl
        right_inv := fun ⟨s, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_fin]
    have hzero : Fintype.card {s : Fin k // s.val = 0} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, by omega⟩, rfl⟩, ?_⟩
      rintro ⟨⟨s, hs⟩, hs0⟩
      ext
      exact hs0
    rw [hzero]
  have htotal := Fintype.card_subtype_compl (IsBasisRowIdx (r := r) (k := k))
  rw [hcompl, Fintype.card_prod, Fintype.card_fin, ZMod.card] at htotal
  have hle : Fintype.card {p : Fin k × ZMod r // IsBasisRowIdx p} ≤ k * r := by
    simpa [Fintype.card_prod, Fintype.card_fin, ZMod.card] using
      (Fintype.card_subtype_le (IsBasisRowIdx (r := r) (k := k)))
  have halg : r + (k - 1) * (r - 1) + (k - 1) = k * r := by
    zify [hk, hr]
    ring
  omega

/-- For any block-row $s$, the weighted sum $\sum_{i \in \mathbb{Z}_r} a_i^{-1} R_i^{(s)}$ of the
$r$ rows in block-row $s$ of `blockRowSubmatrix a M f` equals the all-ones vector on
$\mathbb{Z}_r \times \mathbb{Z}_r$. -/
theorem sum_inv_smul_row_blockRowSubmatrix [NeZero r] [Field F] {ι : Type*}
    {a : ZMod r → F} (ha : ∀ i, a i ≠ 0) (M : Matrix (ZMod r) (ZMod r) (ZMod r))
    (f : ι → ZMod r) (s : ι) :
    (∑ i : ZMod r, (a i)⁻¹ • (blockRowSubmatrix a M f).row (s, i)) = fun _ ↦ 1 := by
  ext ⟨m, v⟩
  have hrow := congrFun (sum_inv_smul_row_circShiftDiag ha (M (f s) m)) v
  simpa [Finset.sum_apply, Matrix.row_apply] using hrow

/-- Every row of `blockRowSubmatrix a M f` lies in the span of the $r + (k - 1)(r - 1)$ basis rows
indexed by `IsBasisRowIdx` (`main.tex:358-360`). -/
theorem span_isBasisRowIdx_eq_span_row [NeZero r] [Field F] (hk : 1 ≤ k)
    {a : ZMod r → F} (ha : ∀ i, a i ≠ 0) (M : Matrix (ZMod r) (ZMod r) (ZMod r))
    (f : Fin k → ZMod r) :
    Submodule.span F
        (Set.range fun p : {p : Fin k × ZMod r // IsBasisRowIdx p} ↦
          (blockRowSubmatrix a M f).row p.1) =
      Submodule.span F (Set.range (blockRowSubmatrix a M f).row) := by
  let H := blockRowSubmatrix a M f
  let S := Submodule.span F
    (Set.range fun p : {p : Fin k × ZMod r // IsBasisRowIdx p} ↦ H.row p.1)
  apply le_antisymm
  · refine Submodule.span_mono ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨s, i⟩, rfl⟩
    by_cases hbasis : IsBasisRowIdx (s, i)
    · exact Submodule.subset_span ⟨⟨(s, i), hbasis⟩, rfl⟩
    · have hs0 : s.val ≠ 0 := fun h0 ↦ hbasis (Or.inl h0)
      have hi : i = -1 := Decidable.not_not.mp (not_or.mp hbasis).2
      subst hi
      let s₀ : Fin k := ⟨0, by omega⟩
      have hsum_eq :
          (∑ j : ZMod r, (a j)⁻¹ • H.row (s, j)) =
            (∑ j : ZMod r, (a j)⁻¹ • H.row (s₀, j)) := by
        rw [sum_inv_smul_row_blockRowSubmatrix ha M f s,
          sum_inv_smul_row_blockRowSubmatrix ha M f s₀]
      have hsplit :
          (∑ j : ZMod r, (a j)⁻¹ • H.row (s, j)) =
            (a (-1))⁻¹ • H.row (s, -1) +
              ∑ j ∈ Finset.univ.erase (-1 : ZMod r), (a j)⁻¹ • H.row (s, j) :=
        (Finset.add_sum_erase Finset.univ (fun j : ZMod r ↦ (a j)⁻¹ • H.row (s, j))
          (Finset.mem_univ (-1 : ZMod r))).symm
      have hmem_rhs :
          (∑ j : ZMod r, (a j)⁻¹ • H.row (s₀, j)) -
            (∑ j ∈ Finset.univ.erase (-1 : ZMod r), (a j)⁻¹ • H.row (s, j)) ∈ S := by
        refine Submodule.sub_mem S ?_ ?_
        · refine Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S _ ?_
          exact Submodule.subset_span ⟨⟨(s₀, j), Or.inl rfl⟩, rfl⟩
        · refine Submodule.sum_mem S fun j hj ↦ Submodule.smul_mem S _ ?_
          have hj_ne : j ≠ -1 := (Finset.mem_erase.mp hj).1
          exact Submodule.subset_span ⟨⟨(s, j), Or.inr hj_ne⟩, rfl⟩
      have hinv_eq :
          (a (-1))⁻¹ • H.row (s, -1) =
            (∑ j : ZMod r, (a j)⁻¹ • H.row (s₀, j)) -
              (∑ j ∈ Finset.univ.erase (-1 : ZMod r), (a j)⁻¹ • H.row (s, j)) := by
        rw [← hsum_eq, hsplit, add_sub_cancel_right]
      have hsmul_mem : a (-1) • ((a (-1))⁻¹ • H.row (s, -1)) ∈ S := by
        rw [hinv_eq]
        exact Submodule.smul_mem S (a (-1)) hmem_rhs
      rw [smul_smul, mul_inv_cancel₀ (ha (-1)), one_smul] at hsmul_mem
      exact hsmul_mem

/-- The $r + (k - 1)(r - 1)$ basis rows of `blockRowSubmatrix a M f` indexed by `IsBasisRowIdx`
are linearly independent over $\mathbb{F}_q$ whenever $\mathrm{char}(\mathbb{F}_q) \nmid r$
(`main.tex:360-433`). -/
theorem linearIndependent_isBasisRowIdx_row [Fact (Nat.Prime r)] [Field F]
    (hk : 1 ≤ k) (hrF : (r : F) ≠ 0)
    {a : ZMod r → F} (ha : ∀ i, a i ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : Fin k → ZMod r} (hf : Function.Injective f) :
    LinearIndependent F
      (fun p : {p : Fin k × ZMod r // IsBasisRowIdx p} ↦
        (blockRowSubmatrix a M f).row p.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let α : Fin k → ZMod r → F := fun s i ↦
    if h : IsBasisRowIdx (s, i) then c ⟨(s, i), h⟩ else 0
  let β : Fin k → ZMod r → F := fun s i ↦ α s i * a i
  let S : Fin k → F := fun s ↦ ∑ i : ZMod r, β s i
  let Stot : F := ∑ s : Fin k, S s
  have hβ_neg_one : ∀ s : Fin k, s.val ≠ 0 → β s (-1) = 0 := fun s hs0 ↦ by
    have hnot : ¬ IsBasisRowIdx (s, (-1 : ZMod r)) := by
      simp [IsBasisRowIdx, hs0]
    simp [β, α, hnot]
  have hsum_zero :
      (∑ s : Fin k, ∑ i : ZMod r, α s i • (blockRowSubmatrix a M f).row (s, i)) = 0 := by
    rw [← Fintype.sum_prod_type']
    let g : Fin k × ZMod r → (ZMod r × ZMod r → F) :=
      fun p ↦ α p.1 p.2 • (blockRowSubmatrix a M f).row p
    have h0 :
        (∑ p : {p : Fin k × ZMod r // IsBasisRowIdx p},
          c p • (blockRowSubmatrix a M f).row p.1) =
        ∑ p : {p : Fin k × ZMod r // IsBasisRowIdx p}, g p.1 :=
      Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ by simp [g, α, hp]
    have h1 :
        (∑ p : {p : Fin k × ZMod r // IsBasisRowIdx p}, g p.1) =
        ∑ p ∈ Finset.univ.filter (IsBasisRowIdx (r := r) (k := k)), g p :=
      (Finset.sum_subtype (Finset.univ.filter (IsBasisRowIdx (r := r) (k := k)))
        (fun _ ↦ by simp) g).symm
    have h2 :
        (∑ p ∈ Finset.univ.filter (IsBasisRowIdx (r := r) (k := k)), g p) =
          ∑ p : Fin k × ZMod r, g p := by
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
      have hnot : ¬ IsBasisRowIdx p := by simpa using hp
      simp [g, α, hnot]
    rw [← h2, ← h1, ← h0, hc]
  have hgram :
      ∀ (t : Fin k) (j : ZMod r),
        (r : F) * β t j + (Stot - S t) = 0 := fun t j ↦ by
    have hdot :
        ((∑ s : Fin k, ∑ i : ZMod r, α s i • (blockRowSubmatrix a M f).row (s, i)) ⬝ᵥ
          (blockRowSubmatrix a M f).row (t, j)) = 0 := by
      rw [hsum_zero, zero_dotProduct]
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, row_blockRowSubmatrix,
      remark1_dotProduct_row_blockMatrixAM a hM, hf.eq_iff] at hdot
    have hrow_dot :
        ∀ s : Fin k,
          (∑ i : ZMod r,
            α s i * (if s = t then if i = j then (r : F) * a i ^ 2 else 0 else a i * a j)) =
          a j * (if s = t then (r : F) * β t j else S s) := fun s ↦ by
      by_cases hst : s = t
      · subst hst
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          dsimp [β]
          ring
        · intro i _ hij
          simp [hij]
        · intro h
          exact False.elim (h (Finset.mem_univ j))
      · simp only [hst, ↓reduceIte]
        dsimp [S, β]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hrow_dot, ← Finset.mul_sum] at hdot
    have hsum_s :
        (∑ s : Fin k, if s = t then (r : F) * β t j else S s) =
          (r : F) * β t j + (Stot - S t) := by
      have h1 :
          (∑ s : Fin k, if s = t then (r : F) * β t j else S s) + S t =
            (r : F) * β t j + Stot := by
        dsimp [Stot]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t),
          ← Finset.sum_erase_add Finset.univ S (Finset.mem_univ t)]
        simp only [↓reduceIte]
        have hcongr :
            (∑ s ∈ Finset.univ.erase t, if s = t then (r : F) * β t j else S s) =
              ∑ s ∈ Finset.univ.erase t, S s := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hne : s ≠ t := (Finset.mem_erase.mp hs).1
          simp [hne]
        rw [hcongr]
        ring
      calc
        (∑ s : Fin k, if s = t then (r : F) * β t j else S s) =
            ((∑ s : Fin k, if s = t then (r : F) * β t j else S s) + S t) - S t := by ring
        _ = ((r : F) * β t j + Stot) - S t := by rw [h1]
        _ = (r : F) * β t j + (Stot - S t) := by ring
    rw [hsum_s] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left (ha j)
  let t₀ : Fin k := ⟨0, by omega⟩
  have hStot : Stot = 0 := by
    have hsum_t₀ :
        (∑ j : ZMod r, ((r : F) * β t₀ j + (Stot - S t₀))) = 0 := by
      simp [hgram t₀]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul] at hsum_t₀
    have hcancel : (r : F) * Stot = 0 := by
      change (r : F) * S t₀ + (r : F) * (Stot - S t₀) = 0 at hsum_t₀
      calc
        (r : F) * Stot = (r : F) * S t₀ + (r : F) * (Stot - S t₀) := by ring
        _ = 0 := hsum_t₀
    exact (mul_eq_zero.mp hcancel).resolve_left hrF
  have hβ_eq : ∀ (t : Fin k) (j : ZMod r), (r : F) * β t j = S t := fun t j ↦ by
    have h := hgram t j
    rw [hStot, zero_sub] at h
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
  have hS_zero : ∀ t : Fin k, S t = 0 := fun t ↦ by
    by_cases ht0 : t.val = 0
    · have hOther : ∀ s : Fin k, s ≠ t → S s = 0 := fun s hst ↦ by
        have hs0 : s.val ≠ 0 := fun h0 ↦ hst (Fin.ext (h0.trans ht0.symm))
        have h1 := hβ_eq s (-1)
        rw [hβ_neg_one s hs0, mul_zero] at h1
        exact h1.symm
      rw [← hStot]
      dsimp [Stot]
      rw [Finset.sum_eq_single t]
      · intro s _ hst
        exact hOther s hst
      · intro h
        exact False.elim (h (Finset.mem_univ t))
    · have h1 := hβ_eq t (-1)
      rw [hβ_neg_one t ht0, mul_zero] at h1
      exact h1.symm
  intro p
  have hβ_p : (r : F) * β p.1.1 p.1.2 = 0 := by
    rw [hβ_eq, hS_zero]
  have hβ0 : β p.1.1 p.1.2 = 0 := (mul_eq_zero.mp hβ_p).resolve_left hrF
  have hα0 : α p.1.1 p.1.2 = 0 := (mul_eq_zero.mp hβ0).resolve_right (ha p.1.2)
  simpa [α, p.2] using hα0

/-- **Corollary 2** (`main.tex:443-450`):
Let $B = \mathrm{blockRowSubmatrix}\ a\ M\ f$ be any submatrix of $\mathbf{A}_M \in \mathcal{C}_A$
consisting of $k$ ($1 \le k \le r$) distinct block-rows. When $\mathrm{char}(\mathbb{F}_q) \nmid r$,
$$\mathrm{rank}_{\mathbb{F}_q}(B) = r + (k - 1)(r - 1).$$ -/
theorem corollary1_rank_submatrix_blockMatrixAM [Fact (Nat.Prime r)] [Field F]
    (hk : 1 ≤ k) (hrF : (r : F) ≠ 0)
    {a : ZMod r → F} (ha : ∀ i, a i ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : Fin k → ZMod r} (hf : Function.Injective f) :
    (blockRowSubmatrix a M f).rank = r + (k - 1) * (r - 1) := by
  rw [Matrix.rank_eq_finrank_span_row, ← span_isBasisRowIdx_eq_span_row hk ha M f,
    finrank_span_eq_card (linearIndependent_isBasisRowIdx_row hk hrF ha hM hf),
    card_isBasisRowIdx hk]

/-- **Theorem 2** (`main.tex:353-355`):
Let $H = \mathrm{blockRowSubmatrix}\ a\ (\mathrm{canonicalModelMatrixH}\ r)\ f$ be a submatrix of
$\mathbf{H}$ consisting of $k$ ($1 \le k \le r$) distinct block-rows. When
$\mathrm{char}(\mathbb{F}_q) \nmid r$,
$$\mathrm{rank}_{\mathbb{F}_q}(H) = r + (k - 1)(r - 1).$$ -/
theorem theorem1_rank_submatrix_canonicalBlockMatrixH [Fact (Nat.Prime r)] [Field F]
    (hk : 1 ≤ k) (hrF : (r : F) ≠ 0)
    {a : ZMod r → F} (ha : ∀ i, a i ≠ 0)
    {f : Fin k → ZMod r} (hf : Function.Injective f) :
    (blockRowSubmatrix a (canonicalModelMatrixH r) f).rank = r + (k - 1) * (r - 1) :=
  corollary1_rank_submatrix_blockMatrixAM hk hrF ha isModelMatrixCM_canonicalModelMatrixH hf

/-- The full $r^2 \times r^2$ block matrix $\mathbf{A}_M \in \mathcal{C}_A$ has rank
$r + (r - 1)^2 = r^2 - r + 1$ over $\mathbb{F}_q$ (`main.tex:443-452`). -/
theorem rank_blockMatrixAM [Fact (Nat.Prime r)] [Field F] (hrF : (r : F) ≠ 0)
    {a : ZMod r → F} (ha : ∀ i, a i ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M) :
    (blockMatrixAM a M).rank = r + (r - 1) * (r - 1) := by
  have hr : 1 ≤ r := Nat.succ_le_of_lt (Fact.out : Nat.Prime r).pos
  let e : Fin r ≃ ZMod r := ZMod.finEquiv r
  have hrange :
      Set.range (blockRowSubmatrix a M e).row = Set.range (blockMatrixAM a M).row := by
    ext v
    simp only [Set.mem_range, Prod.exists, row_blockRowSubmatrix]
    exact ⟨fun ⟨s, i, h⟩ ↦ ⟨e s, i, h⟩, fun ⟨k, i, h⟩ ↦ ⟨e.symm k, i, by simpa using h⟩⟩
  have hrank : (blockRowSubmatrix a M e).rank = (blockMatrixAM a M).rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hrange]
  rw [← hrank]
  exact corollary1_rank_submatrix_blockMatrixAM hr hrF ha hM e.injective

/-- The classical non-binary QC-LDPC code checked by $k$ ($1 \le k \le r$) distinct block-rows of
$\mathbf{A}_M \in \mathcal{C}_A$ has exact dimension
$r^2 - (r + (k - 1)(r - 1)) = (r - 1)(r - k + 1)$ over $\mathbb{F}_q$ (`main.tex:314-322`,
`443-447`). -/
theorem finrank_checkedBy_blockRowSubmatrix [Fact (Nat.Prime r)] [Field F]
    (hk : 1 ≤ k) (hkr : k ≤ r) (hrF : (r : F) ≠ 0)
    {a : ZMod r → F} (ha : ∀ i, a i ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : Fin k → ZMod r} (hf : Function.Injective f) :
    Module.finrank F (blockRowSubmatrix a M f).checkedBy = (r - 1) * (r - k + 1) := by
  have hr : 1 ≤ r := Nat.succ_le_of_lt (Fact.out : Nat.Prime r).pos
  rw [Matrix.finrank_checkedBy, Fintype.card_prod, ZMod.card,
    corollary1_rank_submatrix_blockMatrixAM hk hrF ha hM hf]
  have halg : r + (k - 1) * (r - 1) + (r - 1) * (r - k + 1) = r * r := by
    zify [hk, hkr, hr]
    ring
  omega

/-- **Remark 2** (`main.tex:451-468`):
The explicit $9 \times 9$ block-circulant matrix over $\mathbb{F}_{11}$ (`ZMod 11`) with arbitrary
nonzero circulant entries exhibited in Remark 2. -/
@[expose] def remark2Matrix : Matrix (Fin 9) (Fin 9) (ZMod 11) :=
  !![4, 0, 0, 1, 0, 0, 2, 0, 0;
     0, 5, 0, 0, 5, 0, 0, 4, 0;
     0, 0, 6, 0, 0, 1, 0, 0, 5;
     4, 0, 0, 0, 0, 7, 0, 2, 0;
     0, 3, 0, 5, 0, 0, 0, 0, 7;
     0, 0, 3, 0, 4, 0, 5, 0, 0;
     4, 0, 0, 0, 6, 0, 0, 0, 1;
     0, 5, 0, 0, 0, 7, 2, 0, 0;
     0, 0, 2, 6, 0, 0, 0, 1, 0]

private def remark2MatrixInv : Matrix (Fin 9) (Fin 9) (ZMod 11) :=
  !![6, 2, 0, 9, 8, 10, 10, 2, 7;
     10, 3, 7, 1, 6, 10, 0, 9, 8;
     2, 3, 5, 0, 3, 2, 9, 4, 10;
     3, 4, 4, 8, 5, 6, 0, 4, 1;
     1, 8, 7, 0, 3, 0, 10, 10, 1;
     6, 9, 5, 4, 1, 1, 1, 8, 0;
     9, 5, 9, 0, 9, 10, 2, 5, 2;
     0, 3, 10, 7, 8, 4, 4, 1, 8;
     3, 10, 2, 8, 5, 4, 0, 9, 10]

private theorem remark2Matrix_mul_inv :
    remark2Matrix * remark2MatrixInv = 1 := by
  decide

private theorem remark2MatrixInv_mul :
    remark2MatrixInv * remark2Matrix = 1 := by
  decide

/-- The $9 \times 9$ matrix in Remark 2 (`main.tex:453-465`) has nonzero
determinant over $\mathbb{F}_{11}$. -/
theorem remark2Matrix_det_ne_zero : remark2Matrix.det ≠ 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro h0
  have h1 : remark2Matrix.det * remark2MatrixInv.det = 1 := by
    rw [← Matrix.det_mul, remark2Matrix_mul_inv, Matrix.det_one]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Unlike $\mathbf{A}_M$ for $r = 3$ (which has rank $3 + 2 \cdot 2 = 7 < 9$), the $9 \times 9$
matrix in Remark 2 (`main.tex:452-466`) attains full rank $9$ over
$\mathbb{F}_{11}$. -/
theorem remark2Matrix_rank_eq_nine : remark2Matrix.rank = 9 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hker : remark2Matrix.mulVecLin.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro u v huv
    have hmul : (remark2MatrixInv * remark2Matrix) *ᵥ u =
        (remark2MatrixInv * remark2Matrix) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (remark2MatrixInv *ᵥ ·) huv
    simpa [remark2MatrixInv_mul] using hmul
  have hrange := remark2Matrix.mulVecLin.finrank_range_add_finrank_ker
  rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrange
  exact hrange

end RankTheorems

end Papers.arxiv_2608_16761
