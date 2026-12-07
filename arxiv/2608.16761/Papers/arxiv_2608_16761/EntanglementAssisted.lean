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

public import PaperLib.InformationTheory.Coding.Hull
public import Papers.arxiv_2608_16761.RankAnalysis

/-!
# Non-Binary Entanglement-Assisted QC-QLDPC Codes (Section III)

This module formalizes Section III (`main.tex:469-635`) of
*Non-Binary Quasi-Cyclic LDPC Codes with Entanglement Assistance* (`arXiv:2608.16761v1`) by
Pavan Kumar and Shayan Srinivasa Garani:

1. **Two-code and single-code CSS EAQECC parameter formulas (`main.tex:470-491`)**:
   - `twoCodeCSSEAQECC C₁ C₂`: the CSS EAQECC stabilizer submodule
     $\mathcal{C}_1^\perp \times \mathcal{C}_2^\perp \le (\iota \to \mathbb{F}_q) \times
     (\iota \to \mathbb{F}_q)$ associated with two classical linear codes $\mathcal{C}_1,
     \mathcal{C}_2$ over $\mathbb{F}_q$ (generalizing `TauCeti.cssEAQECC`).
   - `stabilizerEbits`, `stabilizerLogicalDim`, `stabilizerEbits_cssEAQECC`,
     `stabilizerLogicalDim_cssEAQECC`, `stabilizerEbits_twoCodeCSSEAQECC_checkedBy`,
     `stabilizerLogicalDim_twoCodeCSSEAQECC_checkedBy`: proof of Galindo et al. (2019, Theorem 4)
     on symplectic phase space (`TauCeti.symplecticDual`, `TauCeti.symplecticHull`,
     `TauCeti.eaqeccEbits`, `TauCeti.eaqeccLogicalDim`): for $\mathcal{C}_1 = \ker(H_1)$ and
     $\mathcal{C}_2 = \ker(H_2)$, the required number of ebits is
     $c = \mathrm{rank}_{\mathbb{F}_q}(H_1 H_2^T)$ and the logical qudit dimension is
     $|\iota| - \mathrm{rank}(H_1) - \mathrm{rank}(H_2) + \mathrm{rank}(H_1 H_2^T)$.
2. **Theorem 3 (`main.tex:483-503`) and Example 1 (`main.tex:504-507`)**:
   - `thetaMatrix`, `mul_transpose_disjoint_blockRowSubmatrix`,
     `rank_mul_transpose_disjoint_blockRowSubmatrix`: for any two block-disjoint submatrices
     $H_1, H_2$ of $\mathbf{A}_M \in \mathcal{C}_A$ with $\ell_1 \ge 1$ and $\ell_2 \ge 1$
     distinct block-rows, every $r \times r$ block of $H_1 H_2^T$ equals
     $\Theta = [a_u a_v]_{0 \le u,v \le r-1}$ and $c = \mathrm{rank}_{\mathbb{F}_q}(H_1 H_2^T) = 1$
     (Equation (13)).
   - `theorem3_eaqecc_from_pair`: the resulting non-binary EA-QC-QLDPC code has parameters
     $[[r^2, r^2 - 2r - (r - 1)(\ell_1 + \ell_2 - 2) + 1; 1]]_q$, and the unassisted portion of its
     overall Tanner graph `(Matrix.fromRows H₁ H₂).tannerGraph` is $4$-cycle-free and has girth
     $> 4$.
   - `example1_eaqecc_r7`: concrete instantiation for $r = 7$, $\ell_1 = \ell_2 = 3$ over any
     field of characteristic $2$ (such as $\mathbb{F}_8$), yielding an $[[49, 12; 1]]_8$ code.
3. **Lemma 2 (`main.tex:509-568`) and Theorem 4 (`main.tex:569-629`)**:
   - `matrixL`, `lemma2_rank_matrixL`: for an odd prime $r$ with $\mathrm{char}(\mathbb{F}_q)
     \nmid r$ and $a_i \in \mathbb{F}_q \setminus \{0\}$, the $r \times r$ matrix
     $L = [(r \delta_{i,j} - 1) a_j]$ has $\mathrm{rank}_{\mathbb{F}_q}(L) = r - 1$.
   - `diagDrMatrix`, `mul_transpose_self_blockRowSubmatrix`, `rowReducedHHT_apply`,
     `rank_mul_transpose_self_blockRowSubmatrix`, `theorem4_eaqecc_from_single_code`: for a single
     classical non-binary QC-LDPC code $C = \ker(H)$ with $\ell$ distinct block-rows from
     $\mathbf{A}_M \in \mathcal{C}_A$ ($1 \le \ell$ and $2\ell < r$), $H H^T$ has diagonal blocks
     $D_r$ and off-diagonal blocks $\Theta$ (Equation (14)), row-reduces to the block
     upper-triangular matrix with diagonal blocks $(D_r, L, \ldots, L)$ (Equation (15)), and has
     rank $r + (\ell - 1)(r - 1)$, yielding a non-binary EA-QC-QLDPC code
     `TauCeti.cssEAQECC C` with parameters
     $[[r^2, (r - 1)(r - \ell + 1); r + (\ell - 1)(r - 1)]]_q$ and Tanner graph extended girth
     $> 4$ (and `SimpleGraph.girth > 4` for $\ell \ge 2$, while at $\ell = 1$ the Tanner graph
     is acyclic).
-/

public section

namespace Papers.arxiv_2608_16761

open Finset Matrix SimpleGraph TauCeti

/-! ### 1. Two-Code CSS EAQECC Stabilizer Submodule and Galindo et al. (2019) Theorem 4 -/

section GalindoEAQECC

variable {F ι ρ₁ ρ₂ : Type*} [Field F] [Fintype ι]

/-- The **two-code CSS entanglement-assisted quantum error-correcting code** stabilizer submodule
$\mathcal{C}_1^\perp \times \mathcal{C}_2^\perp \le (\iota \to F) \times (\iota \to F)$ associated
to two classical linear codes $\mathcal{C}_1, \mathcal{C}_2 \le (\iota \to F)$ (`main.tex:470-485`,
Galindo et al. 2019, Theorem 4). When $\mathcal{C}_1 = \mathcal{C}_2 = \mathcal{C}$, this coincides
with `TauCeti.cssEAQECC C`. -/
def twoCodeCSSEAQECC (C₁ C₂ : LinearCode F ι) : Submodule F ((ι → F) × (ι → F)) :=
  C₁.euclideanDual.prod C₂.euclideanDual

/-- Definitional unfolding of `twoCodeCSSEAQECC`. -/
theorem twoCodeCSSEAQECC_def (C₁ C₂ : LinearCode F ι) :
    twoCodeCSSEAQECC C₁ C₂ = C₁.euclideanDual.prod C₂.euclideanDual := by
  rfl

/-- When both classical codes are identical, `twoCodeCSSEAQECC C C` equals `TauCeti.cssEAQECC C`. -/
@[simp]
theorem twoCodeCSSEAQECC_self (C : LinearCode F ι) :
    twoCodeCSSEAQECC C C = cssEAQECC C := by
  rw [twoCodeCSSEAQECC_def, cssEAQECC_def]

/-- The symplectic dual of `twoCodeCSSEAQECC C₁ C₂` is `C₂.prod C₁`. -/
@[simp]
theorem symplecticDual_twoCodeCSSEAQECC (C₁ C₂ : LinearCode F ι) :
    symplecticDual (twoCodeCSSEAQECC C₁ C₂) = C₂.prod C₁ := by
  rw [twoCodeCSSEAQECC_def, symplecticDual_prod, Submodule.euclideanDual_euclideanDual,
    Submodule.euclideanDual_euclideanDual]

/-- The symplectic hull of `twoCodeCSSEAQECC C₁ C₂` is
`(C₁.euclideanDual ⊓ C₂).prod (C₂.euclideanDual ⊓ C₁)`. -/
@[simp]
theorem symplecticHull_twoCodeCSSEAQECC (C₁ C₂ : LinearCode F ι) :
    symplecticHull (twoCodeCSSEAQECC C₁ C₂) =
      (C₁.euclideanDual ⊓ C₂).prod (C₂.euclideanDual ⊓ C₁) := by
  rw [twoCodeCSSEAQECC_def, symplecticHull_prod, Submodule.euclideanDual_euclideanDual,
    Submodule.euclideanDual_euclideanDual]

/-- The number of pre-shared entanglement pairs (*ebits*) required by a symplectic phase-space
stabilizer submodule `S ≤ (ι → F) × (ι → F)`:
`c = (Module.finrank F S - Module.finrank F (symplecticHull S)) / 2`. -/
noncomputable def stabilizerEbits (S : Submodule F ((ι → F) × (ι → F))) : ℕ :=
  (Module.finrank F S - Module.finrank F (symplecticHull S)) / 2

/-- Definitional unfolding of `stabilizerEbits`. -/
theorem stabilizerEbits_def (S : Submodule F ((ι → F) × (ι → F))) :
    stabilizerEbits S = (Module.finrank F S - Module.finrank F (symplecticHull S)) / 2 := by
  rfl

/-- The number of logical qudits encoded by a symplectic phase-space stabilizer submodule
`S ≤ (ι → F) × (ι → F)`:
`k_Q = (Module.finrank F (symplecticDual S) - Module.finrank F (symplecticHull S)) / 2`. -/
noncomputable def stabilizerLogicalDim (S : Submodule F ((ι → F) × (ι → F))) : ℕ :=
  (Module.finrank F (symplecticDual S) - Module.finrank F (symplecticHull S)) / 2

/-- Definitional unfolding of `stabilizerLogicalDim`. -/
theorem stabilizerLogicalDim_def (S : Submodule F ((ι → F) × (ι → F))) :
    stabilizerLogicalDim S =
      (Module.finrank F (symplecticDual S) - Module.finrank F (symplecticHull S)) / 2 := by
  rfl

/-- On any single-code CSS EAQECC `TauCeti.cssEAQECC C`, `stabilizerEbits` coincides with
`TauCeti.eaqeccEbits`. -/
@[simp]
theorem stabilizerEbits_cssEAQECC (C : LinearCode F ι) :
    stabilizerEbits (cssEAQECC C) = eaqeccEbits (cssEAQECC C) := by
  have hdual : Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C := by
    have := Submodule.finrank_add_finrank_euclideanDual C
    omega
  rw [stabilizerEbits_def, eaqeccEbits_cssEAQECC, symplecticHull_cssEAQECC, cssEAQECC_def,
    (Submodule.prodEquiv C.euclideanDual C.euclideanDual).finrank_eq, Module.finrank_prod,
    ← two_mul, (Submodule.prodEquiv C.euclideanHull C.euclideanHull).finrank_eq,
    Module.finrank_prod, ← two_mul, hdual, ← Submodule.hullDim_def, ← Nat.mul_sub]
  exact Nat.mul_div_right _ two_pos

/-- On any single-code CSS EAQECC `TauCeti.cssEAQECC C`, `stabilizerLogicalDim` coincides with
`TauCeti.eaqeccLogicalDim`. -/
@[simp]
theorem stabilizerLogicalDim_cssEAQECC (C : LinearCode F ι) :
    stabilizerLogicalDim (cssEAQECC C) = eaqeccLogicalDim (cssEAQECC C) := by
  rw [stabilizerLogicalDim_def, eaqeccLogicalDim_cssEAQECC, symplecticDual_cssEAQECC,
    symplecticHull_cssEAQECC, (Submodule.prodEquiv C C).finrank_eq, Module.finrank_prod,
    ← two_mul, (Submodule.prodEquiv C.euclideanHull C.euclideanHull).finrank_eq,
    Module.finrank_prod, ← two_mul, ← Submodule.hullDim_def, ← Nat.mul_sub]
  exact Nat.mul_div_right _ two_pos

/-- The code checked by a parity-check matrix $H$ is the Euclidean dual of the row space generated
by $H$. -/
theorem checkedBy_eq_euclideanDual_generatedBy [Fintype ρ₁] (H : Matrix ρ₁ ι F) :
    H.checkedBy = H.generatedBy.euclideanDual := by
  rw [Matrix.checkedBy_eq_orthogonal_generatedBy, Submodule.euclideanDual_eq_orthogonalBilin]
  rfl

/-- The Euclidean dual of the code checked by $H$ is the row space `H.generatedBy`. -/
theorem euclideanDual_checkedBy [Fintype ρ₁] (H : Matrix ρ₁ ι F) :
    H.checkedBy.euclideanDual = H.generatedBy := by
  rw [checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]

/-- Fundamental rank identity for a pair of parity-check matrices $H_1, H_2$:
$$\mathrm{rank}(H_1 H_2^T) + \dim_{\mathbb{F}_q}(\mathrm{rowspace}(H_1) \cap \ker(H_2)) =
  \mathrm{rank}(H_1).$$ -/
theorem rank_mul_transpose_add_finrank_inf [Fintype ρ₁] [Fintype ρ₂]
    (H₁ : Matrix ρ₁ ι F) (H₂ : Matrix ρ₂ ι F) :
    (H₁ * H₂ᵀ).rank + Module.finrank F ↥(H₁.generatedBy ⊓ H₂.checkedBy) = H₁.rank := by
  let φ : ↥H₁.generatedBy →ₗ[F] (ρ₂ → F) := H₂.mulVecLin.domRestrict H₁.generatedBy
  have hker_equiv : ↥(LinearMap.ker φ) ≃ₗ[F] ↥(H₁.generatedBy ⊓ H₂.checkedBy) :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, Matrix.mem_checkedBy_iff.mpr x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, Matrix.mem_checkedBy_iff.mp y.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrange_eq : LinearMap.range φ = LinearMap.range (H₂ * H₁ᵀ).mulVecLin := by
    ext y
    simp only [φ, LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
      Matrix.mem_generatedBy_iff, exists_prop, exists_exists_eq_and, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
    · rw [← ha, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    · rw [← ha, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  have hrank_comm : (H₂ * H₁ᵀ).rank = (H₁ * H₂ᵀ).rank := by
    rw [← Matrix.rank_transpose (H₁ * H₂ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  have hrn := φ.finrank_range_add_finrank_ker
  rw [hker_equiv.finrank_eq, hrange_eq, ← Matrix.rank, hrank_comm,
    Matrix.finrank_generatedBy] at hrn
  exact hrn

/-- **Galindo et al. (2019, Theorem 4) — Entanglement bits formula** (`main.tex:486-491`):
For two classical linear codes $\mathcal{C}_1 = \ker(H_1)$ and $\mathcal{C}_2 = \ker(H_2)$ over
$\mathbb{F}_q$, the number of pre-shared ebits required by `twoCodeCSSEAQECC C₁ C₂` is
$$c = \mathrm{rank}_{\mathbb{F}_q}(H_1 H_2^T).$$ -/
theorem stabilizerEbits_twoCodeCSSEAQECC_checkedBy [Finite ρ₁] [Fintype ρ₂]
    (H₁ : Matrix ρ₁ ι F) (H₂ : Matrix ρ₂ ι F) :
    stabilizerEbits (twoCodeCSSEAQECC H₁.checkedBy H₂.checkedBy) = (H₁ * H₂ᵀ).rank := by
  cases nonempty_fintype ρ₁
  have h1 := rank_mul_transpose_add_finrank_inf H₁ H₂
  have h2 := rank_mul_transpose_add_finrank_inf H₂ H₁
  have hcomm : (H₂ * H₁ᵀ).rank = (H₁ * H₂ᵀ).rank := by
    rw [← Matrix.rank_transpose (H₁ * H₂ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hcomm] at h2
  rw [stabilizerEbits_def, symplecticHull_twoCodeCSSEAQECC, twoCodeCSSEAQECC_def,
    euclideanDual_checkedBy, euclideanDual_checkedBy,
    (Submodule.prodEquiv H₁.generatedBy H₂.generatedBy).finrank_eq, Module.finrank_prod,
    (Submodule.prodEquiv (H₁.generatedBy ⊓ H₂.checkedBy)
      (H₂.generatedBy ⊓ H₁.checkedBy)).finrank_eq, Module.finrank_prod,
    Matrix.finrank_generatedBy, Matrix.finrank_generatedBy]
  omega

/-- **Galindo et al. (2019, Theorem 4) — Logical dimension formula** (`main.tex:484-502`):
For two classical linear codes $\mathcal{C}_1 = \ker(H_1)$ and $\mathcal{C}_2 = \ker(H_2)$ of
length $N = |\iota|$ over $\mathbb{F}_q$, the logical qudit dimension of
`twoCodeCSSEAQECC C₁ C₂` is
$$k_Q = N + \mathrm{rank}_{\mathbb{F}_q}(H_1 H_2^T) - \mathrm{rank}_{\mathbb{F}_q}(H_1) -
  \mathrm{rank}_{\mathbb{F}_q}(H_2).$$ -/
theorem stabilizerLogicalDim_twoCodeCSSEAQECC_checkedBy [Finite ρ₁] [Fintype ρ₂]
    (H₁ : Matrix ρ₁ ι F) (H₂ : Matrix ρ₂ ι F) :
    stabilizerLogicalDim (twoCodeCSSEAQECC H₁.checkedBy H₂.checkedBy) =
      Fintype.card ι + (H₁ * H₂ᵀ).rank - H₁.rank - H₂.rank := by
  cases nonempty_fintype ρ₁
  have h1 := rank_mul_transpose_add_finrank_inf H₁ H₂
  have h2 := rank_mul_transpose_add_finrank_inf H₂ H₁
  have hcomm : (H₂ * H₁ᵀ).rank = (H₁ * H₂ᵀ).rank := by
    rw [← Matrix.rank_transpose (H₁ * H₂ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hcomm] at h2
  have hle1 : H₁.rank ≤ Fintype.card ι := by
    rw [← Matrix.finrank_generatedBy, ← Module.finrank_fintype_fun_eq_card F]
    exact Submodule.finrank_le H₁.generatedBy
  have hle2 : H₂.rank ≤ Fintype.card ι := by
    rw [← Matrix.finrank_generatedBy, ← Module.finrank_fintype_fun_eq_card F]
    exact Submodule.finrank_le H₂.generatedBy
  rw [stabilizerLogicalDim_def, symplecticDual_twoCodeCSSEAQECC, symplecticHull_twoCodeCSSEAQECC,
    euclideanDual_checkedBy, euclideanDual_checkedBy,
    (Submodule.prodEquiv H₂.checkedBy H₁.checkedBy).finrank_eq, Module.finrank_prod,
    (Submodule.prodEquiv (H₁.generatedBy ⊓ H₂.checkedBy)
      (H₂.generatedBy ⊓ H₁.checkedBy)).finrank_eq, Module.finrank_prod,
    Matrix.finrank_checkedBy, Matrix.finrank_checkedBy]
  omega

/-- Specializing to a single code $\mathcal{C} = \ker(H)$, the number of ebits
`TauCeti.eaqeccEbits (TauCeti.cssEAQECC H.checkedBy)` equals $\mathrm{rank}_{\mathbb{F}_q}(H H^T)$
(`main.tex:570-628`). -/
theorem eaqeccEbits_cssEAQECC_checkedBy [Fintype ρ₁]
    (H : Matrix ρ₁ ι F) :
    eaqeccEbits (cssEAQECC H.checkedBy) = (H * Hᵀ).rank := by
  rw [← stabilizerEbits_cssEAQECC, ← twoCodeCSSEAQECC_self,
    stabilizerEbits_twoCodeCSSEAQECC_checkedBy]

/-- Specializing to a single code $\mathcal{C} = \ker(H)$, the logical dimension
`TauCeti.eaqeccLogicalDim (TauCeti.cssEAQECC H.checkedBy)` equals
$|\iota| + \mathrm{rank}(H H^T) - 2\,\mathrm{rank}(H)$. -/
theorem eaqeccLogicalDim_cssEAQECC_checkedBy [Fintype ρ₁]
    (H : Matrix ρ₁ ι F) :
    eaqeccLogicalDim (cssEAQECC H.checkedBy) =
      Fintype.card ι + (H * Hᵀ).rank - H.rank - H.rank := by
  rw [← stabilizerLogicalDim_cssEAQECC, ← twoCodeCSSEAQECC_self,
    stabilizerLogicalDim_twoCodeCSSEAQECC_checkedBy]

end GalindoEAQECC

/-! ### 2. Theorem 3 and Example 1: Single-Ebit Family from Two Codes -/

section Theorem3

variable {r ℓ₁ ℓ₂ : ℕ} {F : Type*}

/-- The $r \times r$ rank-$1$ matrix $\Theta = [a_u a_v]_{0 \le u,v \le r-1}$ appearing as every
block $T_{i,j}$ of $H_1 H_2^T$ in Equation (13) (`main.tex:493-500`) and as every off-diagonal
block of $H H^T$ in Equation (14) (`main.tex:590-597`). -/
def thetaMatrix [Mul F] (a : ZMod r → F) : Matrix (ZMod r) (ZMod r) F :=
  Matrix.of fun u v ↦ a u * a v

/-- Entry of `thetaMatrix a` at `(u, v)`. -/
@[simp]
theorem thetaMatrix_apply [Mul F] (a : ZMod r → F) (u v : ZMod r) :
    thetaMatrix a u v = a u * a v := by
  rfl

/-- **Equation (13), block structure** (`main.tex:489-501`):
When $H_1 = \mathrm{blockRowSubmatrix}\ a\ M\ f_1$ and
$H_2 = \mathrm{blockRowSubmatrix}\ a\ M\ f_2$ have no block-rows in common
($f_1(i) \ne f_2(j)$ for all $i, j$), every $(i, j)$-block $T_{i,j}$ of $H_1 H_2^T$ equals
$\Theta = [a_u a_v]$. -/
theorem mul_transpose_disjoint_blockRowSubmatrix [Fact (Nat.Prime r)] [Field F]
    (a : ZMod r → F) {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f₁ : Fin ℓ₁ → ZMod r} {f₂ : Fin ℓ₂ → ZMod r}
    (hdisj : ∀ i j, f₁ i ≠ f₂ j)
    (i : Fin ℓ₁) (u : ZMod r) (j : Fin ℓ₂) (v : ZMod r) :
    (blockRowSubmatrix a M f₁ * (blockRowSubmatrix a M f₂)ᵀ) (i, u) (j, v) =
      thetaMatrix a u v := by
  change (blockRowSubmatrix a M f₁).row (i, u) ⬝ᵥ (blockRowSubmatrix a M f₂).row (j, v) =
    thetaMatrix a u v
  rw [row_blockRowSubmatrix, row_blockRowSubmatrix,
    remark1_dotProduct_row_blockMatrixAM a hM]
  simp [hdisj i j, thetaMatrix_apply]

/-- **Equation (13), exact rank** (`main.tex:489-502`):
When $\ell_1 \ge 1$, $\ell_2 \ge 1$, $a_u \ne 0$ for all $u \in \mathbb{Z}_r$, and $H_1, H_2$ have
no block-rows in common,
$$c = \mathrm{rank}_{\mathbb{F}_q}(H_1 H_2^T) = 1.$$ -/
theorem rank_mul_transpose_disjoint_blockRowSubmatrix [Fact (Nat.Prime r)] [Field F]
    (hℓ₁ : 1 ≤ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂)
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f₁ : Fin ℓ₁ → ZMod r} {f₂ : Fin ℓ₂ → ZMod r}
    (hdisj : ∀ i j, f₁ i ≠ f₂ j) :
    (blockRowSubmatrix a M f₁ * (blockRowSubmatrix a M f₂)ᵀ).rank = 1 := by
  let P := blockRowSubmatrix a M f₁ * (blockRowSubmatrix a M f₂)ᵀ
  let w : Fin ℓ₂ × ZMod r → F := fun q ↦ a q.2
  have hw_ne : w ≠ 0 := by
    intro h0
    have h00 : w (⟨0, by omega⟩, 0) = 0 := congrFun h0 _
    exact ha 0 h00
  have hrow_eq : ∀ p : Fin ℓ₁ × ZMod r, P.row p = a p.2 • w := fun ⟨i, u⟩ ↦ by
    ext ⟨j, v⟩
    exact mul_transpose_disjoint_blockRowSubmatrix a hM hdisj i u j v
  have hspan : Submodule.span F (Set.range P.row) = Submodule.span F {w} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      rw [hrow_eq p]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w))
    · rw [Submodule.span_singleton_le_iff_mem]
      let p₀ : Fin ℓ₁ × ZMod r := (⟨0, by omega⟩, 0)
      have hp₀ : P.row p₀ ∈ Submodule.span F (Set.range P.row) :=
        Submodule.subset_span ⟨p₀, rfl⟩
      have hsmul := Submodule.smul_mem (Submodule.span F (Set.range P.row)) (a 0)⁻¹ hp₀
      rw [hrow_eq p₀, smul_smul, inv_mul_cancel₀ (ha 0), one_smul] at hsmul
      exact hsmul
  rw [Matrix.rank_eq_finrank_span_row, hspan, finrank_span_singleton hw_ne]

/-- The unassisted overall parity-check matrix $[H_1^T \mid H_2^T]^T$ (`Matrix.fromRows H₁ H₂`)
has Tanner graph isomorphic to `blockRowSubmatrix a M (Sum.elim f₁ f₂)`. -/
def fromRowsBlockRowSubmatrixTannerIso [Zero F]
    (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r))
    (f₁ : Fin ℓ₁ → ZMod r) (f₂ : Fin ℓ₂ → ZMod r) :
    (Matrix.fromRows (blockRowSubmatrix a M f₁) (blockRowSubmatrix a M f₂)).tannerGraph ≃g
      (blockRowSubmatrix a M (Sum.elim f₁ f₂)).tannerGraph where
  toEquiv := Equiv.sumCongr (Equiv.refl (ZMod r × ZMod r))
    (Equiv.sumProdDistrib (Fin ℓ₁) (Fin ℓ₂) (ZMod r)).symm
  map_rel_iff' := by
    rintro (⟨m₁, v₁⟩ | (⟨i₁, u₁⟩ | ⟨j₁, u₁⟩)) (⟨m₂, v₂⟩ | (⟨i₂, u₂⟩ | ⟨j₂, u₂⟩)) <;>
      simp

/-- Underlying vertex equivalence of `fromRowsBlockRowSubmatrixTannerIso`. -/
theorem fromRowsBlockRowSubmatrixTannerIso_apply [Zero F]
    (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r))
    (f₁ : Fin ℓ₁ → ZMod r) (f₂ : Fin ℓ₂ → ZMod r) :
    (fromRowsBlockRowSubmatrixTannerIso a M f₁ f₂).toEquiv =
      Equiv.sumCongr (Equiv.refl (ZMod r × ZMod r))
        (Equiv.sumProdDistrib (Fin ℓ₁) (Fin ℓ₂) (ZMod r)).symm := by
  rfl

/-- **Theorem 3** (`main.tex:483-503`):
Let $H_1 = \mathrm{blockRowSubmatrix}\ a\ M\ f_1$ and
$H_2 = \mathrm{blockRowSubmatrix}\ a\ M\ f_2$ be the parity-check matrices of two non-binary
classical QC-LDPC codes $\mathcal{C}_1 = \ker(H_1)$ and $\mathcal{C}_2 = \ker(H_2)$, consisting of
$\ell_1 \ge 1$ and $\ell_2 \ge 1$ distinct, disjoint block-rows of $\mathbf{A}_M \in \mathcal{C}_A$
over $\mathbb{F}_q$ with $\mathrm{char}(\mathbb{F}_q) \nmid r$. Then the two-code non-binary
EA-QC-QLDPC code `S = twoCodeCSSEAQECC C₁ C₂` on $r^2$ physical qudits satisfies:
1. Required pre-shared ebits: `stabilizerEbits S = 1` (a single Bell pair / ebit),
2. Logical qudits: `stabilizerLogicalDim S = r ^ 2 - 2 * r - (r - 1) * (ℓ₁ + ℓ₂ - 2) + 1`,
   realizing the code parameters $[[r^2, r^2 - 2r - (r - 1)(\ell_1 + \ell_2 - 2) + 1; 1]]_q$,
3. The unassisted portion of the overall Tanner graph `(Matrix.fromRows H₁ H₂).tannerGraph` has no
   $4$-cycles and has girth $> 4$ (`4 < (Matrix.fromRows H₁ H₂).tannerGraph.girth` and
   `4 < (Matrix.fromRows H₁ H₂).tannerGraph.egirth`). -/
theorem theorem3_eaqecc_from_pair [Fact (Nat.Prime r)] (hr : 3 ≤ r) [Field F]
    (hℓ₁ : 1 ≤ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂) (hrF : (r : F) ≠ 0)
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f₁ : Fin ℓ₁ → ZMod r} {f₂ : Fin ℓ₂ → ZMod r}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : ∀ i j, f₁ i ≠ f₂ j) :
    let H₁ := blockRowSubmatrix a M f₁
    let H₂ := blockRowSubmatrix a M f₂
    let S := twoCodeCSSEAQECC H₁.checkedBy H₂.checkedBy
    Fintype.card (ZMod r × ZMod r) = r ^ 2 ∧
      stabilizerEbits S = 1 ∧
      stabilizerLogicalDim S = r ^ 2 - 2 * r - (r - 1) * (ℓ₁ + ℓ₂ - 2) + 1 ∧
      4 < (Matrix.fromRows H₁ H₂).tannerGraph.egirth ∧
      4 < (Matrix.fromRows H₁ H₂).tannerGraph.girth := by
  dsimp only
  have hsum_inj : Function.Injective (Sum.elim f₁ f₂) :=
    hf₁.sumElim hf₂ hdisj
  have hsum_le : ℓ₁ + ℓ₂ ≤ r := by
    have hcard := Fintype.card_le_of_injective (Sum.elim f₁ f₂) hsum_inj
    simpa [Fintype.card_sum, Fintype.card_fin, ZMod.card] using hcard
  have hcard_qudits : Fintype.card (ZMod r × ZMod r) = r ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have hebits :
      stabilizerEbits (twoCodeCSSEAQECC (blockRowSubmatrix a M f₁).checkedBy
        (blockRowSubmatrix a M f₂).checkedBy) = 1 := by
    rw [stabilizerEbits_twoCodeCSSEAQECC_checkedBy,
      rank_mul_transpose_disjoint_blockRowSubmatrix hℓ₁ hℓ₂ ha hM hdisj]
  have hdim :
      stabilizerLogicalDim (twoCodeCSSEAQECC (blockRowSubmatrix a M f₁).checkedBy
        (blockRowSubmatrix a M f₂).checkedBy) =
      r ^ 2 - 2 * r - (r - 1) * (ℓ₁ + ℓ₂ - 2) + 1 := by
    rw [stabilizerLogicalDim_twoCodeCSSEAQECC_checkedBy, hcard_qudits,
      corollary1_rank_submatrix_blockMatrixAM hℓ₁ hrF ha hM hf₁,
      corollary1_rank_submatrix_blockMatrixAM hℓ₂ hrF ha hM hf₂,
      rank_mul_transpose_disjoint_blockRowSubmatrix hℓ₁ hℓ₂ ha hM hdisj]
    rw [Nat.sub_sub, Nat.sub_sub]
    have hsum_eq :
        (r + (ℓ₁ - 1) * (r - 1)) + (r + (ℓ₂ - 1) * (r - 1)) =
          2 * r + (r - 1) * (ℓ₁ + ℓ₂ - 2) := by
      have hℓ_add : (ℓ₁ - 1) + (ℓ₂ - 1) = ℓ₁ + ℓ₂ - 2 := by omega
      calc
        (r + (ℓ₁ - 1) * (r - 1)) + (r + (ℓ₂ - 1) * (r - 1)) =
            2 * r + (r - 1) * ((ℓ₁ - 1) + (ℓ₂ - 1)) := by ring
        _ = 2 * r + (r - 1) * (ℓ₁ + ℓ₂ - 2) := by rw [hℓ_add]
    have hle_r2 : 2 * r + (r - 1) * (ℓ₁ + ℓ₂ - 2) ≤ r ^ 2 := by
      have h1 : 2 * r + (r - 1) * (ℓ₁ + ℓ₂ - 2) ≤ 2 * r + (r - 1) * (r - 2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (r - 1) (by omega)) (2 * r)
      have h2 : 2 * r + (r - 1) * (r - 2) ≤ r ^ 2 := by
        have h3 : 2 * r + (r - 1) * (r - 2) + (r - 2) = r ^ 2 := by
          zify [show 1 ≤ r by omega, show 2 ≤ r by omega]
          ring
        omega
      exact h1.trans h2
    rw [hsum_eq]
    omega
  have iso := fromRowsBlockRowSubmatrixTannerIso a M f₁ f₂
  have hegirth :
      4 < (Matrix.fromRows (blockRowSubmatrix a M f₁)
        (blockRowSubmatrix a M f₂)).tannerGraph.egirth := by
    rw [iso.egirth_eq]
    exact four_lt_egirth_blockRowSubmatrix ha hM hsum_inj
  have hgirth :
      4 < (Matrix.fromRows (blockRowSubmatrix a M f₁)
        (blockRowSubmatrix a M f₂)).tannerGraph.girth := by
    rw [iso.girth_eq]
    have : Nontrivial (Fin ℓ₁ ⊕ Fin ℓ₂) :=
      ⟨.inl ⟨0, by omega⟩, .inr ⟨0, by omega⟩, by simp⟩
    exact four_lt_girth_blockRowSubmatrix hr ha hM hsum_inj
  exact ⟨hcard_qudits, hebits, hdim, hegirth, hgirth⟩

/-- **Example 1** (`main.tex:504-507`):
For $r = 7$, $H_1 = [D^{\mathrm{mod}(ij, 7)}]_{0 \le i \le 2, 0 \le j \le 6}$ ($\ell_1 = 3$) and
$H_2 = [D^{\mathrm{mod}(ij, 7)}]_{4 \le i \le 6, 0 \le j \le 6}$ ($\ell_2 = 3$) over any field $F$
of characteristic $2$ (such as $\mathbb{F}_8$) with nonzero entries $a_u \in F \setminus \{0\}$,
Theorem 3 yields a non-binary EA-QC-QLDPC code with parameters $[[49, 12; 1]]_8$ and unassisted
Tanner graph girth $> 4$. -/
theorem example1_eaqecc_r7 [Field F] [CharP F 2]
    {a : ZMod 7 → F} (ha : ∀ u, a u ≠ 0) :
    let f₁ : Fin 3 → ZMod 7 := fun i ↦ (i.val : ZMod 7)
    let f₂ : Fin 3 → ZMod 7 := fun i ↦ ((i.val + 4 : ℕ) : ZMod 7)
    let H₁ := blockRowSubmatrix a (canonicalModelMatrixH 7) f₁
    let H₂ := blockRowSubmatrix a (canonicalModelMatrixH 7) f₂
    let S := twoCodeCSSEAQECC H₁.checkedBy H₂.checkedBy
    Fintype.card (ZMod 7 × ZMod 7) = 49 ∧
      stabilizerLogicalDim S = 12 ∧
      stabilizerEbits S = 1 ∧
      4 < (Matrix.fromRows H₁ H₂).tannerGraph.girth := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hf₁ : Function.Injective (fun i : Fin 3 ↦ (i.val : ZMod 7)) := by decide +revert
  have hf₂ : Function.Injective (fun i : Fin 3 ↦ ((i.val + 4 : ℕ) : ZMod 7)) := by decide +revert
  have hdisj : ∀ (i j : Fin 3), (i.val : ZMod 7) ≠ ((j.val + 4 : ℕ) : ZMod 7) := by
    decide +revert
  have hrF : ((7 : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F 2]
    decide
  obtain ⟨hcard, hebits, hdim, -, hgirth⟩ :=
    theorem3_eaqecc_from_pair (r := 7) (ℓ₁ := 3) (ℓ₂ := 3) (by decide) (by decide) (by decide)
      hrF ha isModelMatrixCM_canonicalModelMatrixH hf₁ hf₂ hdisj
  exact ⟨hcard, hdim, hebits, hgirth⟩

end Theorem3

/-! ### 3. Lemma 2 and Theorem 4: Single-Code Family -/

section Lemma2AndTheorem4

variable {r ℓ : ℕ} {F : Type*}

/-- The $r \times r$ matrix $L$ from **Lemma 2** (`main.tex:510-516`, `620-626`), with
diagonal entries $(r - 1) a_i$ and off-diagonal entries $-a_j$ in column $j$:
$$L_{i,j} = \begin{cases}
  (r - 1) a_j, & \text{if } i = j, \\
  -a_j, & \text{if } i \ne j.
\end{cases}$$ -/
def matrixL [Ring F] (a : ZMod r → F) : Matrix (ZMod r) (ZMod r) F :=
  Matrix.of fun i j ↦ (if i = j then (r : F) - 1 else -1) * a j

/-- Entry of `matrixL a` at `(i, j)`. -/
@[simp]
theorem matrixL_apply [Ring F] (a : ZMod r → F) (i j : ZMod r) :
    matrixL a i j = (if i = j then (r : F) - 1 else -1) * a j := by
  rfl

/-- Alternative expression for `matrixL a i j` as $((r : F) \delta_{i,j} - 1) a_j$. -/
theorem matrixL_apply_eq_sub [Ring F] (a : ZMod r → F) (i j : ZMod r) :
    matrixL a i j = ((if i = j then (r : F) else 0) - 1) * a j := by
  rw [matrixL_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- **Lemma 2** (`main.tex:509-568`):
Let $r$ be an odd prime, with standing hypotheses $\mathrm{char}(\mathbb{F}_q) \nmid r$
(`main.tex:241`) and $a_i \in \mathbb{F}_q \setminus \{0\}$ (`main.tex:110`, omitted in the local
statement at `main.tex:517`) for all $0 \le i \le r - 1$. Then
$$\mathrm{rank}_{\mathbb{F}_q}(L) = r - 1.$$ -/
theorem lemma2_rank_matrixL [Fact (Nat.Prime r)] [Field F] (hrF : (r : F) ≠ 0)
    {a : ZMod r → F} (ha : ∀ i, a i ≠ 0) :
    (matrixL a).rank = r - 1 := by
  let w : ZMod r → F := fun j ↦ (a j)⁻¹
  have hw_ne : w ≠ 0 := by
    intro h0
    exact inv_ne_zero (ha 0) (congrFun h0 0)
  have hmulVec_iff :
      ∀ v : ZMod r → F,
        (matrixL a) *ᵥ v = 0 ↔
          ∀ i : ZMod r, (r : F) * (a i * v i) = ∑ j : ZMod r, a j * v j := fun v ↦ by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum :
        (∑ j : ZMod r, matrixL a i j * v j) =
          (r : F) * (a i * v i) - ∑ j : ZMod r, a j * v j := by
      simp_rw [matrixL_apply_eq_sub, sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · intro h
        exact False.elim (h (Finset.mem_univ i))
    rw [hsum, sub_eq_zero]
  have hker : LinearMap.ker (matrixL a).mulVecLin = Submodule.span F {w} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmulVec_iff, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨a 0 * v 0, ?_⟩
      ext i
      have hi : (r : F) * (a i * v i) = (r : F) * (a 0 * v 0) :=
        (hv i).trans (hv 0).symm
      have hai : a i * v i = a 0 * v 0 := mul_left_cancel₀ hrF hi
      dsimp [w]
      calc
        a 0 * v 0 * (a i)⁻¹ = (a i * v i) * (a i)⁻¹ := by rw [hai]
        _ = v i * (a i * (a i)⁻¹) := by ring
        _ = v i := by rw [mul_inv_cancel₀ (ha i), mul_one]
    · rintro ⟨c, rfl⟩ i
      have hterm : ∀ j : ZMod r, a j * (c • w) j = c := fun j ↦ by
        dsimp [w]
        rw [mul_comm c, ← mul_assoc, mul_inv_cancel₀ (ha j), one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hrn := (matrixL a).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, hker, finrank_span_singleton hw_ne, Module.finrank_fintype_fun_eq_card,
    ZMod.card] at hrn
  omega

/-- When $\mathrm{char}(\mathbb{F}_q) \mid r$ (i.e., $(r : F) = 0$) and at least one $a_j \ne 0$,
every row of $L$ equals $(-a_0, \ldots, -a_{r-1})$, so $\mathrm{rank}_F(L) = 1$. -/
theorem rank_matrixL_of_char_dvd [NeZero r] [Field F] (hrF : (r : F) = 0)
    {a : ZMod r → F} (ha : ∃ j, a j ≠ 0) :
    (matrixL a).rank = 1 := by
  let w : ZMod r → F := fun j ↦ -a j
  have hw_ne : w ≠ 0 := by
    obtain ⟨j, hj⟩ := ha
    intro h0
    exact hj (neg_eq_zero.mp (congrFun h0 j))
  have hrow : ∀ i : ZMod r, (matrixL a).row i = w := fun i ↦ by
    ext j
    simp [Matrix.row_apply, matrixL_apply, hrF, w]
  have hspan : Submodule.span F (Set.range (matrixL a).row) = Submodule.span F {w} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [hrow i]
      exact Submodule.subset_span (Set.mem_singleton w)
    · rw [Submodule.span_singleton_le_iff_mem]
      rw [← hrow 0]
      exact Submodule.subset_span ⟨0, rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, hspan, finrank_span_singleton hw_ne]

/-- **Counterexample to the characteristic-dividing-$r$ remark in the proof of Lemma 2**
(`main.tex:567`, `arXiv:2608.16761v1`; see `README.md#formalization-notes`):
For any odd prime $r \ge 3$ and field $F$ with $\mathrm{char}(F) \mid r$ (for instance $r = 3$,
$F = \mathbb{F}_3$), if $a_j \in F \setminus \{0\}$ for all $j$, then
$\mathrm{rank}_F(L) = 1 \ne r - 1$. Thus the standing hypothesis $\mathrm{char}(\mathbb{F}_q)
\nmid r$ (`main.tex:241`) is necessary in Lemma 2. -/
theorem lemma2_rank_matrixL_char_dvd_counterexample [Fact (Nat.Prime r)] (hr : 3 ≤ r) [Field F]
    (hrF : (r : F) = 0) {a : ZMod r → F} (ha : ∀ j, a j ≠ 0) :
    (matrixL a).rank = 1 ∧ (matrixL a).rank ≠ r - 1 := by
  have h1 : (matrixL a).rank = 1 := rank_matrixL_of_char_dvd hrF ⟨0, ha 0⟩
  exact ⟨h1, by omega⟩

/-- **Necessity of the nonzero hypothesis $a_i \ne 0$ in Lemma 2**
(`main.tex:110, 517`, `arXiv:2608.16761v1`; see `README.md#formalization-notes`):
When $a = 0$, the matrix `matrixL 0` is zero and therefore has rank `0 ≠ r - 1` whenever
`2 ≤ r`. Thus Lemma 2 implicitly requires the standing condition $a_i \in \mathbb{F}_q \setminus
\{0\}$ (`main.tex:110`, omitted in `main.tex:517`). -/
theorem lemma2_rank_matrixL_zero_eq_zero [NeZero r] [Field F] (hr : 2 ≤ r) :
    (matrixL (0 : ZMod r → F)).rank = 0 ∧ (matrixL (0 : ZMod r → F)).rank ≠ r - 1 := by
  have hzero : matrixL (0 : ZMod r → F) = 0 := by
    ext i j
    simp [matrixL_apply]
  rw [hzero, Matrix.rank_zero]
  exact ⟨rfl, by omega⟩

/-- The $r \times r$ diagonal matrix $D_r = \mathrm{diag}(r a_0^2, r a_1^2, \ldots, r a_{r-1}^2)$
appearing as every diagonal block of $H H^T$ in Equation (14) (`main.tex:598-605`). -/
def diagDrMatrix [Semiring F] (a : ZMod r → F) : Matrix (ZMod r) (ZMod r) F :=
  Matrix.diagonal fun u ↦ (r : F) * (a u) ^ 2

/-- Entry of `diagDrMatrix a` at `(u, v)`. -/
@[simp]
theorem diagDrMatrix_apply [Semiring F] (a : ZMod r → F) (u v : ZMod r) :
    diagDrMatrix a u v = if u = v then (r : F) * (a u) ^ 2 else 0 := by
  rfl

/-- **Equation (14)** (`main.tex:582-605`):
For $H = \mathrm{blockRowSubmatrix}\ a\ M\ f$ with $\ell$ distinct block-rows from
$\mathbf{A}_M \in \mathcal{C}_A$, the $(\ell r) \times (\ell r)$ matrix $H H^T$ has diagonal blocks
$D_r = \mathrm{diag}(r a_0^2, \ldots, r a_{r-1}^2)$ and off-diagonal blocks
$\Theta = [a_u a_v]_{0 \le u,v \le r-1}$. -/
theorem mul_transpose_self_blockRowSubmatrix [Fact (Nat.Prime r)] [Field F]
    (a : ZMod r → F) {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : Fin ℓ → ZMod r} (hf : Function.Injective f)
    (v₁ : Fin ℓ) (u₁ : ZMod r) (v₂ : Fin ℓ) (u₂ : ZMod r) :
    (blockRowSubmatrix a M f * (blockRowSubmatrix a M f)ᵀ) (v₁, u₁) (v₂, u₂) =
      if v₁ = v₂ then diagDrMatrix a u₁ u₂ else thetaMatrix a u₁ u₂ := by
  change (blockRowSubmatrix a M f).row (v₁, u₁) ⬝ᵥ (blockRowSubmatrix a M f).row (v₂, u₂) =
    if v₁ = v₂ then diagDrMatrix a u₁ u₂ else thetaMatrix a u₁ u₂
  rw [row_blockRowSubmatrix, row_blockRowSubmatrix,
    remark1_dotProduct_row_blockMatrixAM a hM]
  by_cases h : v₁ = v₂
  · subst h
    simp [diagDrMatrix_apply]
  · simp [h, hf.ne h, thetaMatrix_apply]

/-- **Equation (15)** (`main.tex:606-627`):
Performing the row operation
$$R_u^{(v)} \longleftarrow a_u^{-1} R_u^{(v)} - r^{-1} \sum_{w=0}^{r-1} a_w^{-1} R_w^{(0)}$$
on block-rows $1 \le v \le \ell - 1$ of $H H^T$ annihilates all off-diagonal blocks ($v' \ne v$)
and transforms every diagonal block ($v' = v$) into the matrix $L$ of Lemma 2. -/
theorem rowReducedHHT_apply [Fact (Nat.Prime r)] [Field F] (hℓ : 1 ≤ ℓ) (hrF : (r : F) ≠ 0)
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : Fin ℓ → ZMod r} (hf : Function.Injective f)
    (v v' : Fin ℓ) (u u' : ZMod r) :
    let H := blockRowSubmatrix a M f
    let v₀ : Fin ℓ := ⟨0, by omega⟩
    ((a u)⁻¹ • (H * Hᵀ).row (v, u) -
      (r : F)⁻¹ • ∑ w : ZMod r, (a w)⁻¹ • (H * Hᵀ).row (v₀, w)) (v', u') =
    if v' = v then matrixL a u u' else 0 := by
  dsimp only
  let v₀ : Fin ℓ := ⟨0, by omega⟩
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Matrix.row_apply, smul_eq_mul,
    mul_transpose_self_blockRowSubmatrix a hM hf]
  have hsum_v₀ :
      (r : F)⁻¹ * (∑ w : ZMod r,
        (a w)⁻¹ * (if v₀ = v' then diagDrMatrix a w u' else thetaMatrix a w u')) =
      a u' := by
    by_cases hv₀ : v₀ = v'
    · subst hv₀
      simp only [↓reduceIte, diagDrMatrix_apply]
      rw [Finset.sum_eq_single u']
      · simp only [↓reduceIte, sq]
        calc
          (r : F)⁻¹ * ((a u')⁻¹ * ((r : F) * (a u' * a u'))) =
              ((r : F)⁻¹ * (r : F)) * ((a u')⁻¹ * a u') * a u' := by ring
          _ = a u' := by rw [inv_mul_cancel₀ hrF, inv_mul_cancel₀ (ha u'), one_mul, one_mul]
      · intro w _ hwu
        simp [hwu]
      · intro h
        exact False.elim (h (Finset.mem_univ u'))
    · simp only [hv₀, ↓reduceIte, thetaMatrix_apply]
      have hterm : ∀ w : ZMod r, (a w)⁻¹ * (a w * a u') = a u' := fun w ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ (ha w), one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hrF, one_mul]
  rw [hsum_v₀]
  by_cases hvv' : v' = v
  · subst hvv'
    simp only [↓reduceIte, diagDrMatrix_apply, matrixL_apply_eq_sub]
    split_ifs with huu'
    · subst huu'
      rw [sq]
      calc
        (a u)⁻¹ * ((r : F) * (a u * a u)) - a u =
            ((a u)⁻¹ * a u) * (r : F) * a u - a u := by ring
        _ = ((r : F) - 1) * a u := by rw [inv_mul_cancel₀ (ha u)]; ring
    · ring
  · have hvv'' : v ≠ v' := Ne.symm hvv'
    simp only [hvv', hvv'', ↓reduceIte, thetaMatrix_apply]
    rw [← mul_assoc, inv_mul_cancel₀ (ha u), one_mul, sub_self]

/-- The row space and kernel of $H = \mathrm{blockRowSubmatrix}\ a\ M\ f$ have trivial intersection
(so the classical QC-LDPC code $C = \ker(H)$ is an LCD code with trivial Euclidean hull). -/
theorem generatedBy_inf_checkedBy_blockRowSubmatrix_eq_bot [Fact (Nat.Prime r)] [Field F]
    (hℓ : 1 ≤ ℓ) (hrF : (r : F) ≠ 0)
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : Fin ℓ → ZMod r} (hf : Function.Injective f) :
    (blockRowSubmatrix a M f).generatedBy ⊓ (blockRowSubmatrix a M f).checkedBy = ⊥ := by
  let H := blockRowSubmatrix a M f
  rw [eq_bot_iff]
  rintro x ⟨hx_gen, hx_chk⟩
  rw [Submodule.mem_bot]
  have hx_mul : H *ᵥ x = 0 := Matrix.mem_checkedBy_iff.mp hx_chk
  obtain ⟨α, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx_gen
  let β : Fin ℓ → ZMod r → F := fun s i ↦ α (s, i) * a i
  let S : Fin ℓ → F := fun s ↦ ∑ i : ZMod r, β s i
  let Stot : F := ∑ s : Fin ℓ, S s
  have hsum_x :
      (∑ s : Fin ℓ, ∑ i : ZMod r, α (s, i) • H.row (s, i)) = α ᵥ* H := by
    ext q
    simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  have hgram :
      ∀ (t : Fin ℓ) (j : ZMod r),
        (r : F) * β t j + (Stot - S t) = 0 := fun t j ↦ by
    have hdot :
        ((∑ s : Fin ℓ, ∑ i : ZMod r, α (s, i) • H.row (s, i)) ⬝ᵥ H.row (t, j)) = 0 := by
      rw [hsum_x, dotProduct_comm]
      exact congrFun hx_mul (t, j)
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, H, row_blockRowSubmatrix,
      remark1_dotProduct_row_blockMatrixAM a hM, hf.eq_iff] at hdot
    have hrow_dot :
        ∀ s : Fin ℓ,
          (∑ i : ZMod r,
            α (s, i) * (if s = t then if i = j then (r : F) * a i ^ 2 else 0 else a i * a j)) =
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
        (∑ s : Fin ℓ, if s = t then (r : F) * β t j else S s) =
          (r : F) * β t j + (Stot - S t) := by
      have h1 :
          (∑ s : Fin ℓ, if s = t then (r : F) * β t j else S s) + S t =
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
        (∑ s : Fin ℓ, if s = t then (r : F) * β t j else S s) =
            ((∑ s : Fin ℓ, if s = t then (r : F) * β t j else S s) + S t) - S t := by ring
        _ = ((r : F) * β t j + Stot) - S t := by rw [h1]
        _ = (r : F) * β t j + (Stot - S t) := by ring
    rw [hsum_s] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left (ha j)
  let t₀ : Fin ℓ := ⟨0, by omega⟩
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
  have hβ_eq : ∀ (t : Fin ℓ) (j : ZMod r), (r : F) * β t j = S t := fun t j ↦ by
    have h := hgram t j
    rw [hStot, zero_sub] at h
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
  have hα_eq : ∀ (t : Fin ℓ) (j : ZMod r),
      α (t, j) = (r : F)⁻¹ * S t * (a j)⁻¹ := fun t j ↦ by
    have h1 : (r : F) * (α (t, j) * a j) = S t := hβ_eq t j
    calc
      α (t, j) = ((r : F)⁻¹ * ((r : F) * (α (t, j) * a j))) * (a j)⁻¹ := by
        rw [← mul_assoc, inv_mul_cancel₀ hrF, one_mul, mul_assoc,
          mul_inv_cancel₀ (ha j), mul_one]
      _ = (r : F)⁻¹ * S t * (a j)⁻¹ := by rw [h1]
  rw [← hsum_x]
  have hblock_row :
      ∀ s : Fin ℓ,
        (∑ i : ZMod r, α (s, i) • H.row (s, i)) = ((r : F)⁻¹ * S s) • fun _ ↦ 1 := fun s ↦ by
    have hrew :
        (∑ i : ZMod r, α (s, i) • H.row (s, i)) =
          ((r : F)⁻¹ * S s) • ∑ i : ZMod r, (a i)⁻¹ • H.row (s, i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hα_eq s i, smul_smul]
    rw [hrew, sum_inv_smul_row_blockRowSubmatrix ha M f s]
  simp_rw [hblock_row, ← Finset.sum_smul, ← Finset.mul_sum]
  change ((r : F)⁻¹ * Stot) • (fun _ : ZMod r × ZMod r ↦ (1 : F)) = 0
  rw [hStot, mul_zero, zero_smul]

/-- **Exact rank of $H H^T$ in Theorem 4** (`main.tex:628`):
For $H = \mathrm{blockRowSubmatrix}\ a\ M\ f$ consisting of $\ell \ge 1$ distinct block-rows of
$\mathbf{A}_M \in \mathcal{C}_A$ with $\mathrm{char}(\mathbb{F}_q) \nmid r$,
$$\mathrm{rank}_{\mathbb{F}_q}(H H^T) = r + (\ell - 1)(r - 1).$$ -/
theorem rank_mul_transpose_self_blockRowSubmatrix [Fact (Nat.Prime r)] [Field F]
    (hℓ : 1 ≤ ℓ) (hrF : (r : F) ≠ 0)
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : Fin ℓ → ZMod r} (hf : Function.Injective f) :
    (blockRowSubmatrix a M f * (blockRowSubmatrix a M f)ᵀ).rank = r + (ℓ - 1) * (r - 1) := by
  have hrn := rank_mul_transpose_add_finrank_inf
    (blockRowSubmatrix a M f) (blockRowSubmatrix a M f)
  rw [generatedBy_inf_checkedBy_blockRowSubmatrix_eq_bot hℓ hrF ha hM hf,
    finrank_bot, add_zero,
    corollary1_rank_submatrix_blockMatrixAM hℓ hrF ha hM hf] at hrn
  exact hrn

/-- **Theorem 4** (`main.tex:569-629`):
Let $C = \ker(H)$ be a classical non-binary QC-LDPC code with parity-check matrix
$H = \mathrm{blockRowSubmatrix}\ a\ M\ f$ containing $\ell$ ($1 \le \ell$ and $2\ell < r$) distinct
block-rows from $\mathbf{A}_M \in \mathcal{C}_A$ over $\mathbb{F}_q$ with
$\mathrm{char}(\mathbb{F}_q) \nmid r$. Then the single-code non-binary EA-QC-QLDPC code
`cssEAQECC C` satisfies:
1. Physical qudits: `Fintype.card (ZMod r × ZMod r) = r ^ 2`,
2. Logical qudits: `eaqeccLogicalDim (cssEAQECC C) = (r - 1) * (r - ℓ + 1)`,
3. Required pre-shared ebits: `eaqeccEbits (cssEAQECC C) = r + (ℓ - 1) * (r - 1)`,
   realizing the parameters $[[r^2, (r - 1)(r - \ell + 1); r + (\ell - 1)(r - 1)]]_q$,
4. The Tanner graph `H.tannerGraph` of $C$ has no $4$-cycles and has extended girth
   `4 < H.tannerGraph.egirth` for all $\ell \ge 1$ (and `4 < H.tannerGraph.girth` whenever
   $2 \le \ell$; at $\ell = 1$, `H.tannerGraph` is acyclic with `egirth = ⊤ > 4`, whereas Mathlib's
   `ℕ`-valued `SimpleGraph.girth` totalizes `⊤` to `0`, see `theorem4_ell_one_tannerGraph_acyclic`).
-/
theorem theorem4_eaqecc_from_single_code [Fact (Nat.Prime r)] [Field F]
    (hℓ : 1 ≤ ℓ) (h2ℓ : 2 * ℓ < r) (hrF : (r : F) ≠ 0)
    {a : ZMod r → F} (ha : ∀ u, a u ≠ 0)
    {M : Matrix (ZMod r) (ZMod r) (ZMod r)} (hM : IsModelMatrixCM M)
    {f : Fin ℓ → ZMod r} (hf : Function.Injective f) :
    let H := blockRowSubmatrix a M f
    let C := H.checkedBy
    Fintype.card (ZMod r × ZMod r) = r ^ 2 ∧
      eaqeccLogicalDim (cssEAQECC C) = (r - 1) * (r - ℓ + 1) ∧
      eaqeccEbits (cssEAQECC C) = r + (ℓ - 1) * (r - 1) ∧
      4 < H.tannerGraph.egirth ∧
      (2 ≤ ℓ → 4 < H.tannerGraph.girth) := by
  dsimp only
  have hr : 3 ≤ r := by omega
  have hℓr : ℓ ≤ r := by omega
  have hcard_qudits : Fintype.card (ZMod r × ZMod r) = r ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have hebits :
      eaqeccEbits (cssEAQECC (blockRowSubmatrix a M f).checkedBy) =
        r + (ℓ - 1) * (r - 1) := by
    rw [eaqeccEbits_cssEAQECC_checkedBy,
      rank_mul_transpose_self_blockRowSubmatrix hℓ hrF ha hM hf]
  have hhull : (blockRowSubmatrix a M f).checkedBy.hullDim = 0 := by
    rw [Submodule.hullDim_def, Submodule.euclideanHull_def, euclideanDual_checkedBy,
      inf_comm, generatedBy_inf_checkedBy_blockRowSubmatrix_eq_bot hℓ hrF ha hM hf,
      finrank_bot]
  have hdim :
      eaqeccLogicalDim (cssEAQECC (blockRowSubmatrix a M f).checkedBy) =
        (r - 1) * (r - ℓ + 1) := by
    rw [eaqeccLogicalDim_cssEAQECC, hhull, Nat.sub_zero,
      finrank_checkedBy_blockRowSubmatrix hℓ hℓr hrF ha hM hf]
  have hegirth : 4 < (blockRowSubmatrix a M f).tannerGraph.egirth :=
    four_lt_egirth_blockRowSubmatrix ha hM hf
  have hgirth : 2 ≤ ℓ → 4 < (blockRowSubmatrix a M f).tannerGraph.girth := fun h2 ↦ by
    have : Nontrivial (Fin ℓ) := Fin.nontrivial_iff_two_le.mpr h2
    exact four_lt_girth_blockRowSubmatrix hr ha hM hf
  exact ⟨hcard_qudits, hdim, hebits, hegirth, hgirth⟩

/-- **Single-block-row ($\ell = 1$) Tanner graph behavior in Theorem 4** (`main.tex:570`):
When $\ell = 1$, each column of $H = \mathrm{blockRowSubmatrix}\ a\ M\ f$ has weight at most $1$, so
`H.tannerGraph` is acyclic (`IsAcyclic`), its extended girth is `egirth = ⊤ > 4`, and Mathlib's
`ℕ`-valued `SimpleGraph.girth` totalizes `⊤` to `0`. -/
theorem theorem4_ell_one_tannerGraph_acyclic [Zero F]
    (a : ZMod r → F) (M : Matrix (ZMod r) (ZMod r) (ZMod r)) (f : Fin 1 → ZMod r) :
    let H := blockRowSubmatrix a M f
    H.tannerGraph.IsAcyclic ∧
      H.tannerGraph.egirth = ⊤ ∧
      4 < H.tannerGraph.egirth ∧
      H.tannerGraph.girth = 0 := by
  refine ⟨isAcyclic_blockRowSubmatrix_of_subsingleton a M f,
    egirth_blockRowSubmatrix_eq_top_of_subsingleton a M f, ?_,
    girth_blockRowSubmatrix_eq_zero_of_subsingleton a M f⟩
  rw [egirth_blockRowSubmatrix_eq_top_of_subsingleton]
  exact WithTop.coe_lt_top 4

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Joint non-vacuity witness for **Theorem 3** and **Theorem 4** on $r = 5$ over $\mathbb{F}_7$:
both constructions are jointly inhabited by concrete non-binary QC-LDPC codes with non-trivial
logical dimensions, verified ebit counts, and Tanner graph girth $> 4$. -/
theorem nonvacuity_theorem3_and_theorem4_r5 :
    ∃ (a : ZMod 5 → ZMod 7) (M : Matrix (ZMod 5) (ZMod 5) (ZMod 5))
      (f₁ f₂ : Fin 2 → ZMod 5),
      (∀ u, a u ≠ 0) ∧
      IsModelMatrixCM M ∧
      Function.Injective f₁ ∧
      Function.Injective f₂ ∧
      (∀ i j, f₁ i ≠ f₂ j) ∧
      stabilizerEbits (twoCodeCSSEAQECC (blockRowSubmatrix a M f₁).checkedBy
        (blockRowSubmatrix a M f₂).checkedBy) = 1 ∧
      stabilizerLogicalDim (twoCodeCSSEAQECC (blockRowSubmatrix a M f₁).checkedBy
        (blockRowSubmatrix a M f₂).checkedBy) = 8 ∧
      4 < (Matrix.fromRows (blockRowSubmatrix a M f₁)
        (blockRowSubmatrix a M f₂)).tannerGraph.girth ∧
      eaqeccEbits (cssEAQECC (blockRowSubmatrix a M f₁).checkedBy) = 9 ∧
      eaqeccLogicalDim (cssEAQECC (blockRowSubmatrix a M f₁).checkedBy) = 16 ∧
      4 < (blockRowSubmatrix a M f₁).tannerGraph.girth := by
  let a : ZMod 5 → ZMod 7 := fun _ ↦ 1
  let M := canonicalModelMatrixH 5
  let f₁ : Fin 2 → ZMod 5 := fun i ↦ (i.val : ZMod 5)
  let f₂ : Fin 2 → ZMod 5 := fun i ↦ ((i.val + 2 : ℕ) : ZMod 5)
  have ha : ∀ u : ZMod 5, (1 : ZMod 7) ≠ 0 := fun _ ↦ by decide
  have hM : IsModelMatrixCM M := isModelMatrixCM_canonicalModelMatrixH
  have hf₁ : Function.Injective (fun i : Fin 2 ↦ (i.val : ZMod 5)) := by decide
  have hf₂ : Function.Injective (fun i : Fin 2 ↦ ((i.val + 2 : ℕ) : ZMod 5)) := by decide
  have hdisj : ∀ (i j : Fin 2), (i.val : ZMod 5) ≠ ((j.val + 2 : ℕ) : ZMod 5) := by decide
  have hrF : ((5 : ℕ) : ZMod 7) ≠ 0 := by decide
  obtain ⟨-, hebits3, hdim3, -, hgirth3⟩ :=
    theorem3_eaqecc_from_pair (r := 5) (ℓ₁ := 2) (ℓ₂ := 2) (by decide) (by decide) (by decide)
      hrF ha hM hf₁ hf₂ hdisj
  obtain ⟨-, hdim4, hebits4, -, hgirth4⟩ :=
    theorem4_eaqecc_from_single_code (r := 5) (ℓ := 2) (by decide) (by decide)
      hrF ha hM hf₁
  exact ⟨a, M, f₁, f₂, ha, hM, hf₁, hf₂, hdisj, hebits3, hdim3, hgirth3,
    hebits4, hdim4, hgirth4 (by decide)⟩

end Lemma2AndTheorem4

end Papers.arxiv_2608_16761
