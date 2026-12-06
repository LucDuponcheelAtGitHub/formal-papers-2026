module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Rakhi Pratihar, Adrien
   Vinçotte, "Code distances of matrix rank-metric codes under Add-and-Remove transformations",
   arXiv:2610.03460 (v1), https://arxiv.org/abs/2610.03460. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Gabidulin
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Preliminaries: Matrix Rank-Metric Codes, Add-and-Remove Codes, and Subcode Distances

This module formalizes Section 2 of
*"Code distances of matrix rank-metric codes under Add-and-Remove transformations"*
(`arXiv:2610.03460v1`) by Gianira N. Alfarano, Rakhi Pratihar, and Adrien Vinçotte.

## Main Definitions and Results

* `Papers.arxiv_2610_03460.rankWeight`: matrix rank weight $\mathrm{wt}_{\mathrm{rk}}(X) =
  \mathrm{rk}(X)$.
* `finrank_delsarteDual_eq`: Delsarte dual dimension identity
  $\dim_{\mathbb{F}_q}(\mathcal{C}^\perp) = mn - \dim_{\mathbb{F}_q}(\mathcal{C})$.
* `Papers.arxiv_2610_03460.psiExpansion`, `rank_psiExpansion`: the piecewise $\gamma$-expansion
  isometry $\Psi_\gamma : \mathbb{F}_{q^\mu}^\nu \to \mathbb{F}_q^{m \times n}$ (Eq. (3)).
* `Papers.arxiv_2610_03460.gabidulinSubcodeChain_mono`, `finrank_gabidulinSubcode`,
  `minRankDist_gabidulinSubcode`: the nested chain of matrix Gabidulin subcodes
  $\mathcal{C}_1 \subseteq \cdots \subseteq \mathcal{C}_\kappa = \mathcal{C}$ with
  $\dim_{\mathbb{F}_q}(\mathcal{C}_a) = m a$ and $d(\mathcal{C}_a) = n - a + 1$ (Eq. (4)).
* `Papers.arxiv_2610_03460.AddRemoveDecomposition`, `InAddRemove`: Definition 2
  ($\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A} \in
  \mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$), common subcode characterization
  $\mathcal{C} \cap \mathcal{D} = \mathcal{C}_s$ (`AddRemoveDecomposition.inf_eq_Cs`), and the
  converse codimension characterization (`inAddRemove_iff`, `inAddRemove_of_any_pair`).
* `Papers.arxiv_2610_03460.rankDistSubspace`, `subspaceRankDelta`, `subspaceRankDeltaNat`:
  point-to-subspace rank distance $d_{\mathrm{rk}}(X, \mathcal{U})$ and subspace-to-subspace
  minimum rank distance $\Delta(\mathcal{A}, \mathcal{U})$, together with the direct-sum
  characterization $\Delta(\mathcal{A}, \mathcal{U}) =
  \min\{\mathrm{rk}(Z) : Z \in (\mathcal{A} \oplus \mathcal{U}) \setminus \mathcal{U}\}$
  (`subspaceRankDeltaNat_eq_sInf_sup_diff`).
* `Papers.arxiv_2610_03460.subcodeDist`: Definition 3 (the $i$-th subcode distance
  $\alpha_i(\mathcal{C})$), attainment, monotonicity (`subcodeDist_anti_index`,
  `subcodeDist_mono_subcode`), Singleton bound (`subcodeDist_le_singleton_bound`, Eq. (5)),
  and Proposition 4 (`subcodeDist_matrixGabidulinCode`, Eq. (6)).
-/

public section

namespace Papers.arxiv_2610_03460

open Module Matrix RankMetric

/-! ### Section 2.1: Matrix Rank-Metric Codes, Singleton-Like Bounds, and Delsarte Duals -/

section MatrixRankCodes

variable {m n F : Type*} [Fintype n] [Field F]

/-- The matrix rank weight $\mathrm{wt}_{\mathrm{rk}}(X) := \mathrm{rk}(X)$ of a matrix
$X \in \mathbb{F}_q^{m \times n}$ (Section 2.1). -/
@[nolint defsWithUnderscore]
noncomputable def rankWeight (X : Matrix m n F) : ℕ :=
  X.rank

@[simp, grind =]
theorem rankWeight_def (X : Matrix m n F) : rankWeight X = X.rank := by rfl

@[grind =]
theorem rankDist_eq_rankWeight_sub (X Y : Matrix m n F) :
    rankDist X Y = rankWeight (X - Y) := by rfl

variable [Fintype m]

/-- Eq. (1): for any nonzero linear matrix code
$\mathcal{C} \le \mathbb{F}_q^{m \times n}$ of dimension $k$ and minimum rank distance $d$,
$k \le \max\{m, n\}(\min\{m, n\} - d + 1)$. -/
theorem singletonCardinalityBound {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤
      max (Fintype.card m) (Fintype.card n) *
        (min (Fintype.card m) (Fintype.card n) - minRankDist (C : Set (Matrix m n F)) + 1) :=
  finrank_le_singleton_bound hC

/-- Eq. (2): for any nonzero linear matrix code
$\mathcal{C} \le \mathbb{F}_q^{m \times n}$,
$d(\mathcal{C}) \le \min\{m, n\} - \lceil \dim(\mathcal{C}) / \max\{m, n\} \rceil + 1$. -/
theorem singletonDistanceBound {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥) :
    minRankDist (C : Set (Matrix m n F)) ≤
      min (Fintype.card m) (Fintype.card n) -
        (Module.finrank F C + max (Fintype.card m) (Fintype.card n) - 1) /
          max (Fintype.card m) (Fintype.card n) + 1 :=
  minRankDist_le_singleton_bound hC

/-- Section 2.1: the dimension of an $\mathbb{F}_q$-linear MRD code is a multiple of
$\mu = \max\{m, n\}$. -/
theorem mrd_max_dvd_finrank {C : Submodule F (Matrix m n F)} (hC : IsMRD C) :
    max (Fintype.card m) (Fintype.card n) ∣ Module.finrank F C :=
  hC.max_dvd_finrank

/-- Section 2.1: the Delsarte dual $\mathcal{C}^\perp$ satisfies
$\dim_{\mathbb{F}_q}(\mathcal{C}^\perp) = m n - \dim_{\mathbb{F}_q}(\mathcal{C})$. -/
theorem finrank_delsarteDual_eq (C : Submodule F (Matrix m n F)) :
    Module.finrank F (delsarteDual C) =
      Fintype.card m * Fintype.card n - Module.finrank F C :=
  RankMetric.finrank_delsarteDual C

end MatrixRankCodes

/-! ### Section 2.2: Vector Rank Metric, Piecewise $\gamma$-Expansion, and Gabidulin Subcodes -/

section ExpansionAndGabidulin

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

variable (F) in
/-- The vector rank distance $d_{\mathrm{rk}}(x, y) := \mathrm{wt}_{\mathrm{rk}}(x - y)$ on
$E^\nu$ (Section 2.2). -/
@[nolint defsWithUnderscore]
noncomputable def vectorRankDist {ν : Type*} (x y : ν → E) : ℕ :=
  vectorRankWeight F (x - y)

@[simp, grind =]
theorem vectorRankDist_def {ν : Type*} (x y : ν → E) :
    vectorRankDist F x y = vectorRankWeight F (x - y) := by rfl

/-- Eq. (3): the piecewise $\gamma$-expansion map
$\Psi_\gamma : E^{\min(m, n)} \to \mathrm{Matrix}(\mathrm{Fin}\, m, \mathrm{Fin}\, n, F)$,
returning $M_\gamma(x)$ when $m \ge n$ and $M_\gamma(x)^{\mathsf T}$ when $m < n$. -/
@[nolint defsWithUnderscore]
noncomputable def psiExpansion {m n : ℕ}
    (γ : Module.Basis (Fin (max m n)) F E) (x : Fin (min m n) → E) :
    Matrix (Fin m) (Fin n) F :=
  if h : n ≤ m then
    (basisCoordMatrix γ x).submatrix
      (finCongr (Nat.max_eq_left h).symm)
      (finCongr (Nat.min_eq_right h).symm)
  else
    ((basisCoordMatrix γ x)ᵀ).submatrix
      (finCongr (Nat.min_eq_left (le_of_not_ge h)).symm)
      (finCongr (Nat.max_eq_right (le_of_not_ge h)).symm)

/-- Section 2.2: the piecewise $\gamma$-expansion map (Eq. (3)) is a rank-metric
isometry: $\mathrm{rk}(\Psi_\gamma(x)) = \mathrm{wt}_{\mathrm{rk}}(x)$ for both
$m \ge n$ and $m < n$. -/
theorem rank_psiExpansion {m n : ℕ}
    (γ : Module.Basis (Fin (max m n)) F E) (x : Fin (min m n) → E) :
    (psiExpansion γ x).rank = vectorRankWeight F x := by
  dsimp [psiExpansion]
  split_ifs with h
  · rw [(basisCoordMatrix γ x).rank_submatrix _ _, rank_basisCoordMatrix]
  · rw [(basisCoordMatrix γ x)ᵀ.rank_submatrix _ _, rank_transpose_basisCoordMatrix]

/-- Section 2.2: the piecewise $\gamma$-expansion map (Eq. (3)) as an
$\mathbb{F}_q$-linear equivalence
$E^{\min(m, n)} \simeq_{\mathbb{F}_q} \mathbb{F}_q^{m \times n}$. -/
@[nolint defsWithUnderscore]
noncomputable def psiExpansionLinearEquiv {m n : ℕ}
    (γ : Module.Basis (Fin (max m n)) F E) :
    (Fin (min m n) → E) ≃ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun := psiExpansion γ
  invFun M :=
    if h : n ≤ m then
      (basisCoordMatrixLinearEquiv γ).symm
        (M.submatrix (finCongr (Nat.max_eq_left h)) (finCongr (Nat.min_eq_right h)))
    else
      (basisCoordMatrixLinearEquiv γ).symm
        ((M.submatrix
          (finCongr (Nat.min_eq_left (le_of_not_ge h)))
          (finCongr (Nat.max_eq_right (le_of_not_ge h))))ᵀ)
  left_inv x := by
    dsimp [psiExpansion]
    split_ifs with h
    · rw [show ((basisCoordMatrix γ x).submatrix _ _).submatrix _ _ = basisCoordMatrix γ x from by
          ext i j; simp,
        ← basisCoordMatrixLinearEquiv_apply γ, (basisCoordMatrixLinearEquiv γ).symm_apply_apply]
    · rw [show ((basisCoordMatrix γ x)ᵀ.submatrix _ _).submatrix _ _ = (basisCoordMatrix γ x)ᵀ
          from by ext i j; simp,
        Matrix.transpose_transpose, ← basisCoordMatrixLinearEquiv_apply γ,
        (basisCoordMatrixLinearEquiv γ).symm_apply_apply]
  right_inv M := by
    dsimp [psiExpansion]
    split_ifs with h
    · rw [← basisCoordMatrixLinearEquiv_apply γ, (basisCoordMatrixLinearEquiv γ).apply_symm_apply]
      ext i j; simp
    · rw [← basisCoordMatrixLinearEquiv_apply γ, (basisCoordMatrixLinearEquiv γ).apply_symm_apply,
        Matrix.transpose_transpose]
      ext i j; simp
  map_add' x y := by
    dsimp [psiExpansion]
    split_ifs with h
    · rw [← basisCoordMatrixLinearEquiv_apply γ, map_add, basisCoordMatrixLinearEquiv_apply,
        basisCoordMatrixLinearEquiv_apply, Matrix.submatrix_add]; rfl
    · rw [← basisCoordMatrixLinearEquiv_apply γ, map_add, basisCoordMatrixLinearEquiv_apply,
        basisCoordMatrixLinearEquiv_apply, Matrix.transpose_add, Matrix.submatrix_add]; rfl
  map_smul' c x := by
    dsimp [psiExpansion]
    split_ifs with h
    · rw [← basisCoordMatrixLinearEquiv_apply γ, map_smul, basisCoordMatrixLinearEquiv_apply,
        Matrix.submatrix_smul]; rfl
    · rw [← basisCoordMatrixLinearEquiv_apply γ, map_smul, basisCoordMatrixLinearEquiv_apply,
        Matrix.transpose_smul, Matrix.submatrix_smul]; rfl

@[simp, grind =]
theorem psiExpansionLinearEquiv_apply {m n : ℕ}
    (γ : Module.Basis (Fin (max m n)) F E) (x : Fin (min m n) → E) :
    psiExpansionLinearEquiv γ x = psiExpansion γ x := by rfl

/-- Section 2.2: an $E$-linear code $\mathcal{C} \le E^{\min(m, n)}$ of $E$-dimension $\kappa$
expands under $\Psi_\gamma$ to an $F$-linear matrix code of $F$-dimension
$\max(m, n) \cdot \kappa$. -/
theorem finrank_map_psiExpansion {m n : ℕ}
    (γ : Module.Basis (Fin (max m n)) F E) (C : Submodule E (Fin (min m n) → E)) :
    Module.finrank F
        ((C.restrictScalars F).map (psiExpansionLinearEquiv γ).toLinearMap) =
      max m n * Module.finrank E C := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  rw [LinearEquiv.finrank_map_eq (psiExpansionLinearEquiv γ) (C.restrictScalars F)]
  have hmul : Module.finrank F E * Module.finrank E C = Module.finrank F C :=
    Module.finrank_mul_finrank F E C
  change Module.finrank F C = max m n * Module.finrank E C
  rw [← hmul, Module.finrank_eq_card_basis γ, Fintype.card_fin]

/-- Section 2.2: an $E$-linear code $\mathcal{C} \le E^{\min(m, n)}$ expands under $\Psi_\gamma$ to
an $F$-linear matrix code with the exact same minimum rank distance as $\mathcal{C}$ in the vector
rank metric. -/
theorem minRankDist_map_psiExpansion {m n : ℕ}
    (γ : Module.Basis (Fin (max m n)) F E) (C : Submodule E (Fin (min m n) → E)) :
    minRankDist
        (((C.restrictScalars F).map (psiExpansionLinearEquiv γ).toLinearMap :
          Submodule F (Matrix (Fin m) (Fin n) F)) : Set (Matrix (Fin m) (Fin n) F)) =
      sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ vectorRankDist F x y = d} := by
  rw [minRankDist_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_map, Submodule.restrictScalars_mem,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨X, ⟨x, hx, rfl⟩, Y, ⟨y, hy, rfl⟩, hne, rfl⟩
    refine ⟨x, hx, y, hy, fun hxy ↦ hne (by rw [hxy]), ?_⟩
    rw [← map_sub, psiExpansionLinearEquiv_apply, rank_psiExpansion, vectorRankDist_def]
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    refine ⟨psiExpansionLinearEquiv γ x, ⟨x, hx, rfl⟩,
      psiExpansionLinearEquiv γ y, ⟨y, hy, rfl⟩,
      fun hxy ↦ hne ((psiExpansionLinearEquiv γ).injective hxy), ?_⟩
    rw [← map_sub, psiExpansionLinearEquiv_apply, rank_psiExpansion, vectorRankDist_def]

variable [Fintype F] {m n : Type*} [Fintype m]

/-- Section 2.2: nested chain of matrix Gabidulin subcodes
$\mathcal{C}_a = \Psi_\gamma(\mathrm{Gab}(g, a))$ satisfies
$\mathcal{C}_a \subseteq \mathcal{C}_b$ for $a \le b$. -/
theorem gabidulinSubcodeChain_mono (γ : Module.Basis m F E) (g : n → E) {a b : ℕ} (hab : a ≤ b) :
    matrixGabidulinCode γ g a ≤ matrixGabidulinCode γ g b :=
  matrixGabidulinCode_mono γ g hab

variable [Fintype n]

/-- Section 2.2: for $1 \le a \le \kappa \le |n|$, the $a$-th Gabidulin subcode
$\mathcal{C}_a = \Psi_\gamma(\mathrm{Gab}(g, a))$ has $\mathbb{F}_q$-dimension
$|m| \cdot a$. -/
theorem finrank_gabidulinSubcode (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {a : ℕ} (han : a ≤ Fintype.card n) :
    Module.finrank F (matrixGabidulinCode γ g a) = Fintype.card m * a :=
  finrank_matrixGabidulinCode γ hg han

/-- Eq. (4): for $1 \le a \le \kappa \le |n|$, the $a$-th Gabidulin
subcode $\mathcal{C}_a = \Psi_\gamma(\mathrm{Gab}(g, a))$ has minimum rank distance
$d(\mathcal{C}_a) = |n| - a + 1$. -/
theorem minRankDist_gabidulinSubcode (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {a : ℕ} (ha : 1 ≤ a) (han : a ≤ Fintype.card n) :
    minRankDist (matrixGabidulinCode γ g a : Set (Matrix m n F)) = Fintype.card n - a + 1 :=
  minRankDist_matrixGabidulinCode γ hg ha han

end ExpansionAndGabidulin

/-! ### Section 2.3: The Add-and-Remove Construction -/

section AddAndRemove

variable {m n F : Type*} [Field F]

/-- **Definition 2 (Add-and-Remove decomposition)**: concrete witness data presenting a matrix code
$\mathcal{D} \le \mathbb{F}_q^{m \times n}$ as $\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A}$,
where $\mathcal{C}_s \le \mathcal{C}$ has codimension $\ell_s$ in $\mathcal{C}$ and
$\mathcal{A} \le \mathbb{F}_q^{m \times n}$ has dimension $\ell_a$ with
$\mathcal{A} \cap \mathcal{C} = \{0\}$. -/
structure AddRemoveDecomposition (C D : Submodule F (Matrix m n F)) (la ls : ℕ) where
  /-- The kept subcode $\mathcal{C}_s \le \mathcal{C}$ of codimension $\ell_s$. -/
  Cs : Submodule F (Matrix m n F)
  /-- The added subspace $\mathcal{A}$ of dimension $\ell_a$ disjoint from $\mathcal{C}$. -/
  A : Submodule F (Matrix m n F)
  /-- $\mathcal{C}_s$ is a subcode of $\mathcal{C}$. -/
  Cs_le_C : Cs ≤ C
  /-- $\mathcal{C}_s$ has codimension $\ell_s$ in $\mathcal{C}$:
  $\dim(\mathcal{C}_s) + \ell_s = \dim(\mathcal{C})$. -/
  finrank_Cs_add_ls : Module.finrank F Cs + ls = Module.finrank F C
  /-- $\mathcal{A}$ has dimension $\ell_a$. -/
  finrank_A : Module.finrank F A = la
  /-- $\mathcal{A} \cap \mathcal{C} = \{0\}$. -/
  disjoint_A_C : Disjoint A C
  /-- $\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A}$. -/
  sup_eq_D : Cs ⊔ A = D

attribute [nolint defsWithUnderscore] AddRemoveDecomposition.Cs AddRemoveDecomposition.A

/-- **Definition 2 ($\mathcal{D} \in \mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$)**:
$\mathcal{D}$ is obtained from $\mathcal{C}$ by removing a codimension-$\ell_s$ subcode and adding a
dimension-$\ell_a$ subspace disjoint from $\mathcal{C}$. -/
@[expose, nolint defsWithUnderscore]
def InAddRemove (C : Submodule F (Matrix m n F)) (la ls : ℕ)
    (D : Submodule F (Matrix m n F)) : Prop :=
  Nonempty (AddRemoveDecomposition C D la ls)

namespace AddRemoveDecomposition

variable {C D : Submodule F (Matrix m n F)} {la ls : ℕ}

/-- An `AddRemoveDecomposition` witnesses `InAddRemove C la ls D`. -/
theorem inAddRemove (d : AddRemoveDecomposition C D la ls) : InAddRemove C la ls D := ⟨d⟩

/-- Since $\mathcal{C}_s \le \mathcal{C}$ and $\mathcal{A} \cap \mathcal{C} = \{0\}$, the sum
$\mathcal{C}_s + \mathcal{A}$ is direct ($\mathcal{C}_s \cap \mathcal{A} = \{0\}$). -/
theorem disjoint_Cs_A (d : AddRemoveDecomposition C D la ls) : Disjoint d.Cs d.A :=
  (d.disjoint_A_C.mono_right d.Cs_le_C).symm

/-- The removal parameter $\ell_s$ is at most $\dim_{\mathbb{F}_q}(\mathcal{C})$. -/
theorem ls_le_finrank_C (d : AddRemoveDecomposition C D la ls) : ls ≤ Module.finrank F C := by
  have h := d.finrank_Cs_add_ls
  omega

/-- The kept subcode $\mathcal{C}_s$ has dimension $\dim_{\mathbb{F}_q}(\mathcal{C}) - \ell_s$. -/
theorem finrank_Cs (d : AddRemoveDecomposition C D la ls) :
    Module.finrank F d.Cs = Module.finrank F C - ls := by
  have h := d.finrank_Cs_add_ls
  omega

/-- $\mathcal{C}_s$ is a subcode of $\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A}$. -/
theorem Cs_le_D (d : AddRemoveDecomposition C D la ls) : d.Cs ≤ D :=
  le_sup_left.trans_eq d.sup_eq_D

/-- $\mathcal{A}$ is a subcode of $\mathcal{D} = \mathcal{C}_s \oplus \mathcal{A}$. -/
theorem A_le_D (d : AddRemoveDecomposition C D la ls) : d.A ≤ D :=
  le_sup_right.trans_eq d.sup_eq_D

/-- Section 2.3: $\mathcal{C} \cap \mathcal{D} = \mathcal{C}_s$. Indeed, if
$X = S + A \in \mathcal{C} \cap \mathcal{D}$ with $S \in \mathcal{C}_s$ and $A \in \mathcal{A}$,
then $A = X - S \in \mathcal{A} \cap \mathcal{C} = \{0\}$, so $X = S \in \mathcal{C}_s$. -/
theorem inf_eq_Cs (d : AddRemoveDecomposition C D la ls) : C ⊓ D = d.Cs := by
  apply le_antisymm
  · rintro X ⟨hXC, hXD⟩
    rw [← d.sup_eq_D] at hXD
    rcases Submodule.mem_sup.mp hXD with ⟨S, hS, A, hA, rfl⟩
    have hAC : A ∈ C := by
      have hSA : S + A - S ∈ C := C.sub_mem hXC (d.Cs_le_C hS)
      simpa using hSA
    have hA0 : A = 0 :=
      (Submodule.mem_bot F).mp (d.disjoint_A_C.le_bot ⟨hA, hAC⟩)
    simpa [hA0] using hS
  · exact le_inf d.Cs_le_C d.Cs_le_D

/-- Section 2.3: $\ell_s = \dim_{\mathbb{F}_q}(\mathcal{C}) -
\dim_{\mathbb{F}_q}(\mathcal{C} \cap \mathcal{D})$ depends only on $(\mathcal{C}, \mathcal{D})$. -/
theorem ls_eq_codim (d : AddRemoveDecomposition C D la ls) :
    ls = Module.finrank F C - Module.finrank F (C ⊓ D : Submodule F (Matrix m n F)) := by
  rw [d.inf_eq_Cs]
  have h := d.finrank_Cs_add_ls
  omega

variable [Finite m] [Finite n]

/-- $\dim_{\mathbb{F}_q}(\mathcal{D}) = \dim_{\mathbb{F}_q}(\mathcal{C}_s) + \ell_a$. -/
theorem finrank_D_eq_finrank_Cs_add_la (d : AddRemoveDecomposition C D la ls) :
    Module.finrank F D = Module.finrank F d.Cs + la := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq d.Cs d.A
  rw [d.sup_eq_D, d.disjoint_Cs_A.eq_bot, finrank_bot, add_zero, d.finrank_A] at h1
  exact h1

/-- Definition 2: the Add-and-Remove code $\mathcal{D}$ has dimension
$\dim_{\mathbb{F}_q}(\mathcal{D}) = k - \ell_s + \ell_a$ where
$k = \dim_{\mathbb{F}_q}(\mathcal{C})$. -/
theorem finrank_D (d : AddRemoveDecomposition C D la ls) :
    Module.finrank F D = Module.finrank F C - ls + la := by
  rw [d.finrank_D_eq_finrank_Cs_add_la, d.finrank_Cs]

/-- Section 2.3: $\ell_a = \dim_{\mathbb{F}_q}(\mathcal{D}) -
\dim_{\mathbb{F}_q}(\mathcal{C} \cap \mathcal{D})$ depends only on $(\mathcal{C}, \mathcal{D})$. -/
theorem la_eq_codim (d : AddRemoveDecomposition C D la ls) :
    la = Module.finrank F D - Module.finrank F (C ⊓ D : Submodule F (Matrix m n F)) := by
  rw [d.inf_eq_Cs, d.finrank_D_eq_finrank_Cs_add_la, Nat.add_sub_cancel_left]

end AddRemoveDecomposition

variable [Finite m] [Finite n]

/-- Section 2.3 (converse characterization of Add-and-Remove): for any two matrix codes
$\mathcal{C}, \mathcal{D} \le \mathbb{F}_q^{m \times n}$, taking $\mathcal{C}_s := \mathcal{C} \cap
\mathcal{D}$ and a complement $\mathcal{A}$ of $\mathcal{C}_s$ in $\mathcal{D}$ yields an
`AddRemoveDecomposition` whenever $\ell_s$ and $\ell_a$ are the codimensions of
$\mathcal{C} \cap \mathcal{D}$ in $\mathcal{C}$ and $\mathcal{D}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def addRemoveDecompositionOfCodim {C D : Submodule F (Matrix m n F)} {la ls : ℕ}
    (hls : Module.finrank F (C ⊓ D : Submodule F (Matrix m n F)) + ls = Module.finrank F C)
    (hla : Module.finrank F (C ⊓ D : Submodule F (Matrix m n F)) + la = Module.finrank F D) :
    AddRemoveDecomposition C D la ls := by
  let Cs_in_D : Submodule F D := (C ⊓ D).comap D.subtype
  have hcompl := Submodule.exists_isCompl Cs_in_D
  let A_in_D : Submodule F D := Classical.choose hcompl
  have hA_compl : IsCompl Cs_in_D A_in_D := Classical.choose_spec hcompl
  let A : Submodule F (Matrix m n F) := A_in_D.map D.subtype
  have hCs_map : Cs_in_D.map D.subtype = C ⊓ D :=
    Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact inf_le_right)
  have hsup : (C ⊓ D) ⊔ A = D := by
    calc (C ⊓ D) ⊔ A
      _ = Cs_in_D.map D.subtype ⊔ A_in_D.map D.subtype := by rw [hCs_map]
      _ = (Cs_in_D ⊔ A_in_D).map D.subtype := (Submodule.map_sup _ _ _).symm
      _ = (⊤ : Submodule F D).map D.subtype := by rw [hA_compl.sup_eq_top]
      _ = D := by simp
  have hdisj_CA : Disjoint A C := by
    rw [disjoint_iff_inf_le]
    rintro X ⟨hXA, hXC⟩
    rcases Submodule.mem_map.mp hXA with ⟨y, hyA, rfl⟩
    have hyCs : y ∈ Cs_in_D := ⟨hXC, y.2⟩
    have hy0 : y = 0 := (Submodule.mem_bot F).mp (hA_compl.disjoint.le_bot ⟨hyCs, hyA⟩)
    simp [hy0]
  have hdisj_CsA : Disjoint (C ⊓ D) A :=
    (hdisj_CA.mono_right inf_le_left).symm
  have hdim_sup :
      Module.finrank F (C ⊓ D : Submodule F (Matrix m n F)) + Module.finrank F A =
        Module.finrank F D := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (C ⊓ D) A
    rw [hsup, hdisj_CsA.eq_bot, finrank_bot, add_zero] at h1
    exact h1.symm
  refine
    { Cs := C ⊓ D
      A := A
      Cs_le_C := inf_le_left
      finrank_Cs_add_ls := hls
      finrank_A := by omega
      disjoint_A_C := hdisj_CA
      sup_eq_D := hsup }

/-- Section 2.3: $\mathcal{D} \in \mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$ if and only
if $\ell_s$ and $\ell_a$ are the codimensions of $\mathcal{C} \cap \mathcal{D}$ in $\mathcal{C}$ and
$\mathcal{D}$, respectively. -/
theorem inAddRemove_iff (C D : Submodule F (Matrix m n F)) (la ls : ℕ) :
    InAddRemove C la ls D ↔
      Module.finrank F (C ⊓ D : Submodule F (Matrix m n F)) + ls = Module.finrank F C ∧
        Module.finrank F (C ⊓ D : Submodule F (Matrix m n F)) + la = Module.finrank F D := by
  constructor
  · rintro ⟨d⟩
    rw [d.inf_eq_Cs]
    exact ⟨d.finrank_Cs_add_ls, d.finrank_D_eq_finrank_Cs_add_la.symm⟩
  · rintro ⟨hls, hla⟩
    exact ⟨addRemoveDecompositionOfCodim hls hla⟩

/-- Section 2.3: any two matrix codes $\mathcal{C}, \mathcal{D} \le \mathbb{F}_q^{m \times n}$
satisfy $\mathcal{D} \in \mathrm{AddRemove}(\mathcal{C}, \ell_a, \ell_s)$ with
$\ell_a = \dim(\mathcal{D}) - \dim(\mathcal{C} \cap \mathcal{D})$ and
$\ell_s = \dim(\mathcal{C}) - \dim(\mathcal{C} \cap \mathcal{D})$. -/
theorem inAddRemove_of_any_pair (C D : Submodule F (Matrix m n F)) :
    InAddRemove C
      (Module.finrank F D - Module.finrank F (C ⊓ D : Submodule F (Matrix m n F)))
      (Module.finrank F C - Module.finrank F (C ⊓ D : Submodule F (Matrix m n F))) D := by
  rw [inAddRemove_iff]
  have hleC : Module.finrank F (C ⊓ D : Submodule F (Matrix m n F)) ≤ Module.finrank F C :=
    Submodule.finrank_mono inf_le_left
  have hleD : Module.finrank F (C ⊓ D : Submodule F (Matrix m n F)) ≤ Module.finrank F D :=
    Submodule.finrank_mono inf_le_right
  exact ⟨Nat.add_sub_of_le hleC, Nat.add_sub_of_le hleD⟩

end AddAndRemove

/-! ### Point-to-Subspace Distance $d_{\mathrm{rk}}(X, \mathcal{U})$ and
$\Delta(\mathcal{A}, \mathcal{U})$ -/

section SubspaceRankDistance

variable {m n F : Type*} [Fintype n] [Field F]

/-- Section 2.3: point-to-subspace rank distance
$d_{\mathrm{rk}}(X, \mathcal{U}) := \min_{U \in \mathcal{U}} \mathrm{rk}(X - U)$. -/
@[nolint defsWithUnderscore]
noncomputable def rankDistSubspace (X : Matrix m n F) (U : Submodule F (Matrix m n F)) : ℕ :=
  sInf {d : ℕ | ∃ Y ∈ U, (X - Y).rank = d}

theorem rankDistSubspace_def (X : Matrix m n F) (U : Submodule F (Matrix m n F)) :
    rankDistSubspace X U = sInf {d : ℕ | ∃ Y ∈ U, (X - Y).rank = d} := by rfl

/-- For every $Y \in \mathcal{U}$,
$d_{\mathrm{rk}}(X, \mathcal{U}) \le \mathrm{rk}(X - Y)$. -/
theorem rankDistSubspace_le_rank_sub (X : Matrix m n F) {U : Submodule F (Matrix m n F)}
    {Y : Matrix m n F} (hY : Y ∈ U) :
    rankDistSubspace X U ≤ (X - Y).rank :=
  Nat.sInf_le ⟨Y, hY, rfl⟩

/-- Since $0 \in \mathcal{U}$, $d_{\mathrm{rk}}(X, \mathcal{U})$ is always attained by some
$Y \in \mathcal{U}$. -/
theorem exists_mem_rank_sub_eq_rankDistSubspace (X : Matrix m n F)
    (U : Submodule F (Matrix m n F)) :
    ∃ Y ∈ U, (X - Y).rank = rankDistSubspace X U :=
  Nat.sInf_mem (s := {d : ℕ | ∃ Y ∈ U, (X - Y).rank = d}) ⟨X.rank, 0, U.zero_mem, by simp⟩

/-- $d_{\mathrm{rk}}(X, \mathcal{U}) \le \mathrm{rk}(X)$. -/
theorem rankDistSubspace_le_rank (X : Matrix m n F) (U : Submodule F (Matrix m n F)) :
    rankDistSubspace X U ≤ X.rank := by
  simpa using rankDistSubspace_le_rank_sub X U.zero_mem

/-- Adding an element of $\mathcal{U}$ to $X$ leaves $d_{\mathrm{rk}}(X, \mathcal{U})$ unchanged. -/
theorem rankDistSubspace_add_mem (X : Matrix m n F) {U : Submodule F (Matrix m n F)}
    {Y : Matrix m n F} (hY : Y ∈ U) :
    rankDistSubspace (X + Y) U = rankDistSubspace X U := by
  rw [rankDistSubspace_def, rankDistSubspace_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨Z - Y, U.sub_mem hZ hY, ?_⟩
    rw [sub_sub_eq_add_sub]
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨Z + Y, U.add_mem hZ hY, ?_⟩
    rw [add_sub_add_right_eq_sub]

/-- Section 2.3: the `ℕ`-valued subspace-to-subspace minimum rank distance
$\Delta_{\mathbb{N}}(\mathcal{A}, \mathcal{U}) :=
\min_{0 \ne X \in \mathcal{A}} d_{\mathrm{rk}}(X, \mathcal{U})$. -/
@[nolint defsWithUnderscore]
noncomputable def subspaceRankDeltaNat (A U : Submodule F (Matrix m n F)) : ℕ :=
  sInf {d : ℕ | ∃ X ∈ A, X ≠ 0 ∧ rankDistSubspace X U = d}

theorem subspaceRankDeltaNat_def (A U : Submodule F (Matrix m n F)) :
    subspaceRankDeltaNat A U = sInf {d : ℕ | ∃ X ∈ A, X ≠ 0 ∧ rankDistSubspace X U = d} := by
  rfl

/-- Section 2.3: the `WithTop ℕ`-valued subspace-to-subspace rank distance
$\Delta(\mathcal{A}, \mathcal{U})$, equal to
$\min_{0 \ne X \in \mathcal{A}} d_{\mathrm{rk}}(X, \mathcal{U})$ when $\mathcal{A} \ne \{0\}$ and
$+\infty$ (`⊤`) when $\mathcal{A} = \{0\}$. -/
@[nolint defsWithUnderscore]
noncomputable def subspaceRankDelta (A U : Submodule F (Matrix m n F)) : WithTop ℕ :=
  if A = ⊥ then ⊤ else ↑(subspaceRankDeltaNat A U)

@[simp, grind =]
theorem subspaceRankDelta_bot (U : Submodule F (Matrix m n F)) :
    subspaceRankDelta (⊥ : Submodule F (Matrix m n F)) U = ⊤ :=
  ite_eq_left rfl

theorem subspaceRankDelta_eq_coe {A : Submodule F (Matrix m n F)} (hA : A ≠ ⊥)
    (U : Submodule F (Matrix m n F)) :
    subspaceRankDelta A U = (subspaceRankDeltaNat A U : WithTop ℕ) :=
  ite_eq_right hA

/-- For any nonzero $X \in \mathcal{A}$, $\Delta_{\mathbb{N}}(\mathcal{A}, \mathcal{U}) \le
d_{\mathrm{rk}}(X, \mathcal{U})$. -/
theorem subspaceRankDeltaNat_le {A U : Submodule F (Matrix m n F)} {X : Matrix m n F}
    (hX : X ∈ A) (hne : X ≠ 0) :
    subspaceRankDeltaNat A U ≤ rankDistSubspace X U :=
  Nat.sInf_le ⟨X, hX, hne, rfl⟩

/-- When $\mathcal{A} \ne \{0\}$, $\Delta_{\mathbb{N}}(\mathcal{A}, \mathcal{U})$ is attained by
some nonzero $X \in \mathcal{A}$. -/
theorem exists_mem_ne_zero_rankDistSubspace_eq {A : Submodule F (Matrix m n F)} (hA : A ≠ ⊥)
    (U : Submodule F (Matrix m n F)) :
    ∃ X ∈ A, X ≠ 0 ∧ rankDistSubspace X U = subspaceRankDeltaNat A U := by
  obtain ⟨X₀, hX₀, hne₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  exact Nat.sInf_mem (s := {d : ℕ | ∃ X ∈ A, X ≠ 0 ∧ rankDistSubspace X U = d})
    ⟨rankDistSubspace X₀ U, X₀, hX₀, hne₀, rfl⟩

/-- Section 2.3: when $\mathcal{A} \cap \mathcal{U} = \{0\}$, $\Delta(\mathcal{A}, \mathcal{U})$ is
equivalently the minimum rank of an element of $(\mathcal{A} \oplus \mathcal{U}) \setminus
\mathcal{U}$; in particular, it depends on $\mathcal{A}$ only through
$\mathcal{A} \oplus \mathcal{U}$. -/
theorem subspaceRankDeltaNat_eq_sInf_sup_diff {A U : Submodule F (Matrix m n F)}
    (hdisj : Disjoint A U) :
    subspaceRankDeltaNat A U =
      sInf {d : ℕ | ∃ Z ∈ A ⊔ U, Z ∉ U ∧ Z.rank = d} := by
  have hset :
      {d : ℕ | ∃ X ∈ A, X ≠ 0 ∧ rankDistSubspace X U = d} ⊆
        {d : ℕ | ∃ Z ∈ A ⊔ U, Z ∉ U ∧ Z.rank = d} := by
    rintro d ⟨X, hXA, hXne, rfl⟩
    obtain ⟨Y, hYU, hrk⟩ := exists_mem_rank_sub_eq_rankDistSubspace X U
    refine ⟨X - Y, Submodule.sub_mem_sup hXA hYU, ?_, hrk⟩
    intro hmem
    have hXU : X ∈ U := by
      have := U.add_mem hmem hYU
      simpa using this
    exact hXne ((Submodule.mem_bot F).mp (hdisj.le_bot ⟨hXA, hXU⟩))
  have hle_rhs :
      ∀ d ∈ {d : ℕ | ∃ Z ∈ A ⊔ U, Z ∉ U ∧ Z.rank = d},
        ∃ d' ∈ {d : ℕ | ∃ X ∈ A, X ≠ 0 ∧ rankDistSubspace X U = d}, d' ≤ d := by
    rintro d ⟨Z, hZ, hZnotU, rfl⟩
    rcases Submodule.mem_sup.mp hZ with ⟨X, hXA, Y, hYU, rfl⟩
    have hXne : X ≠ 0 := by
      rintro rfl
      exact hZnotU (by simpa using hYU)
    refine ⟨rankDistSubspace X U, ⟨X, hXA, hXne, rfl⟩, ?_⟩
    have hsub : X + Y = X - (-Y) := by abel
    rw [hsub]
    exact rankDistSubspace_le_rank_sub X (U.neg_mem hYU)
  by_cases hA : A = ⊥
  · subst hA
    have hemp₁ : {d : ℕ | ∃ X ∈ (⊥ : Submodule F (Matrix m n F)),
        X ≠ 0 ∧ rankDistSubspace X U = d} = ∅ := by
      ext d; simp
    have hemp₂ : {d : ℕ | ∃ Z ∈ (⊥ : Submodule F (Matrix m n F)) ⊔ U,
        Z ∉ U ∧ Z.rank = d} = ∅ := by
      ext d
      simp only [bot_sup_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro Z hZU hZnotU _
      exact hZnotU hZU
    rw [subspaceRankDeltaNat_def, hemp₁, hemp₂]
  · obtain ⟨X, hXA, hXne, hrk⟩ := exists_mem_ne_zero_rankDistSubspace_eq hA U
    have hmem₁ : subspaceRankDeltaNat A U ∈
        {d : ℕ | ∃ X ∈ A, X ≠ 0 ∧ rankDistSubspace X U = d} := ⟨X, hXA, hXne, hrk⟩
    have hmem₂ : subspaceRankDeltaNat A U ∈
        {d : ℕ | ∃ Z ∈ A ⊔ U, Z ∉ U ∧ Z.rank = d} := hset hmem₁
    apply le_antisymm
    · refine le_csInf ⟨_, hmem₂⟩ fun d hd ↦ ?_
      obtain ⟨d', hd', hle⟩ := hle_rhs d hd
      exact (Nat.sInf_le hd').trans hle
    · exact Nat.sInf_le hmem₂

/-- Section 2.3: $\Delta(\mathcal{A}, \mathcal{U})$ depends on $\mathcal{A}$ only through
$\mathcal{A} \oplus \mathcal{U}$. -/
theorem subspaceRankDelta_congr_sup {A₁ A₂ U : Submodule F (Matrix m n F)}
    (hdisj₁ : Disjoint A₁ U) (hdisj₂ : Disjoint A₂ U) (hsup : A₁ ⊔ U = A₂ ⊔ U) :
    subspaceRankDelta A₁ U = subspaceRankDelta A₂ U := by
  have hbot_iff : A₁ = ⊥ ↔ A₂ = ⊥ := by
    constructor <;> rintro rfl
    · rw [bot_sup_eq] at hsup
      have hle : A₂ ≤ U := hsup ▸ le_sup_left
      exact disjoint_self.mp (hdisj₂.mono_right hle)
    · rw [bot_sup_eq] at hsup
      have hle : A₁ ≤ U := hsup.symm ▸ le_sup_left
      exact disjoint_self.mp (hdisj₁.mono_right hle)
  by_cases hA₁ : A₁ = ⊥
  · have hA₂ : A₂ = ⊥ := hbot_iff.mp hA₁
    simp [hA₁, hA₂]
  · have hA₂ : A₂ ≠ ⊥ := mt hbot_iff.mpr hA₁
    rw [subspaceRankDelta_eq_coe hA₁, subspaceRankDelta_eq_coe hA₂,
      subspaceRankDeltaNat_eq_sInf_sup_diff hdisj₁,
      subspaceRankDeltaNat_eq_sInf_sup_diff hdisj₂, hsup]

/-- Section 2.3: $\Delta_{\mathbb{N}}(\mathcal{A}, \mathcal{U})$ depends on $\mathcal{A}$ only
through $\mathcal{A} \oplus \mathcal{U}$. -/
theorem subspaceRankDeltaNat_congr_sup {A₁ A₂ U : Submodule F (Matrix m n F)}
    (hdisj₁ : Disjoint A₁ U) (hdisj₂ : Disjoint A₂ U) (hsup : A₁ ⊔ U = A₂ ⊔ U) :
    subspaceRankDeltaNat A₁ U = subspaceRankDeltaNat A₂ U := by
  rw [subspaceRankDeltaNat_eq_sInf_sup_diff hdisj₁,
    subspaceRankDeltaNat_eq_sInf_sup_diff hdisj₂, hsup]

/-- Section 2.3: when $\mathcal{A} \cap \mathcal{U} = \{0\}$, $\Delta(\mathcal{A}, \mathcal{U})$
equals $\inf\{\mathrm{rk}(Z) : Z \in (\mathcal{A} \oplus \mathcal{U}) \setminus \mathcal{U}\}$
directly in `WithTop ℕ`. -/
theorem subspaceRankDelta_eq_sInf_sup_diff {A U : Submodule F (Matrix m n F)}
    (hdisj : Disjoint A U) :
    subspaceRankDelta A U =
      sInf ((↑) '' {d : ℕ | ∃ Z ∈ A ⊔ U, Z ∉ U ∧ Z.rank = d}) := by
  by_cases hA : A = ⊥
  · subst hA
    have hemp : {d : ℕ | ∃ Z ∈ (⊥ : Submodule F (Matrix m n F)) ⊔ U,
        Z ∉ U ∧ Z.rank = d} = ∅ := by
      ext d
      simp only [bot_sup_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro Z hZU hZnotU _
      exact hZnotU hZU
    rw [subspaceRankDelta_bot, hemp, Set.image_empty, sInf_empty]
  · have hne : {d : ℕ | ∃ Z ∈ A ⊔ U, Z ∉ U ∧ Z.rank = d}.Nonempty := by
      obtain ⟨X, hXA, hXne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
      refine ⟨X.rank, X, Submodule.mem_sup_left hXA, ?_, rfl⟩
      intro hXU
      exact hXne ((Submodule.mem_bot F).mp (hdisj.le_bot ⟨hXA, hXU⟩))
    rw [subspaceRankDelta_eq_coe hA, subspaceRankDeltaNat_eq_sInf_sup_diff hdisj]
    exact WithTop.coe_sInf' hne (OrderBot.bddBelow _)

end SubspaceRankDistance

/-! ### Section 2.4: Subcode Distances and Proposition 4 -/

section SubcodeDistances

variable {m n F : Type*} [Fintype n] [Field F]

/-- **Definition 3 (Subcode distances)**: for a matrix code
$\mathcal{C} \le \mathbb{F}_q^{m \times n}$ and $i \in \mathbb{N}$, the $i$-th subcode distance is
$\alpha_i(\mathcal{C}) := \max\{d(\mathcal{E}) : \mathcal{E} \le \mathcal{C},\
\dim_{\mathbb{F}_q}(\mathcal{E}) = i\}$. -/
@[nolint defsWithUnderscore]
noncomputable def subcodeDist (C : Submodule F (Matrix m n F)) (i : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ E ≤ C, Module.finrank F E = i ∧ minRankDist (E : Set (Matrix m n F)) = d}

theorem subcodeDist_def (C : Submodule F (Matrix m n F)) (i : ℕ) :
    subcodeDist C i =
      sSup {d : ℕ | ∃ E ≤ C, Module.finrank F E = i ∧
        minRankDist (E : Set (Matrix m n F)) = d} := by
  rfl

/-- Every $i$-dimensional subcode $\mathcal{E} \le \mathcal{C}$ has minimum rank distance at most
$|n|$, so the set of subcode distances is bounded above. -/
private lemma bddAbove_subcodeDist_set (C : Submodule F (Matrix m n F)) (i : ℕ) :
    BddAbove {d : ℕ | ∃ E ≤ C, Module.finrank F E = i ∧
      minRankDist (E : Set (Matrix m n F)) = d} := by
  refine ⟨Fintype.card n, ?_⟩
  rintro d ⟨E, -, -, rfl⟩
  by_cases hE : E = ⊥
  · subst hE
    rw [minRankDist_bot]
    exact Nat.zero_le _
  · obtain ⟨X, hX, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
    exact (minRankDist_le_rank_of_mem hX hne).trans X.rank_le_card_width

/-- For every $i$-dimensional subcode $\mathcal{E} \le \mathcal{C}$,
$d(\mathcal{E}) \le \alpha_i(\mathcal{C})$. -/
theorem minRankDist_le_subcodeDist {C E : Submodule F (Matrix m n F)} (hE : E ≤ C) :
    minRankDist (E : Set (Matrix m n F)) ≤ subcodeDist C (Module.finrank F E) :=
  le_csSup (bddAbove_subcodeDist_set C (Module.finrank F E)) ⟨E, hE, rfl, rfl⟩

/-- Explicit index variant of `minRankDist_le_subcodeDist`. -/
theorem minRankDist_le_subcodeDist_of_finrank_eq {C E : Submodule F (Matrix m n F)}
    (hE : E ≤ C) {i : ℕ} (hi : Module.finrank F E = i) :
    minRankDist (E : Set (Matrix m n F)) ≤ subcodeDist C i :=
  hi ▸ minRankDist_le_subcodeDist hE

/-- Inclusion of codes $\mathcal{C}_1 \le \mathcal{C}_2$ gives
$\alpha_i(\mathcal{C}_1) \le \alpha_i(\mathcal{C}_2)$. -/
theorem subcodeDist_mono_subcode {C₁ C₂ : Submodule F (Matrix m n F)} (hle : C₁ ≤ C₂) (i : ℕ) :
    subcodeDist C₁ i ≤ subcodeDist C₂ i := by
  refine csSup_le' ?_
  rintro d ⟨E, hE, hdim, rfl⟩
  exact le_csSup (bddAbove_subcodeDist_set C₂ i) ⟨E, hE.trans hle, hdim, rfl⟩

variable [Finite m]

/-- Every $i \le \dim_{\mathbb{F}_q}(\mathcal{C})$ is realized by some $i$-dimensional subcode
$\mathcal{E} \le \mathcal{C}$ attaining $d(\mathcal{E}) = \alpha_i(\mathcal{C})$. -/
theorem exists_subcode_finrank_eq_and_minRankDist_eq_subcodeDist
    {C : Submodule F (Matrix m n F)} {i : ℕ} (hi : i ≤ Module.finrank F C) :
    ∃ E ≤ C, Module.finrank F E = i ∧
      minRankDist (E : Set (Matrix m n F)) = subcodeDist C i := by
  obtain ⟨E₀, hE₀, hdim₀⟩ := Submodule.exists_le_and_finrank_eq C hi
  have hne : {d : ℕ | ∃ E ≤ C, Module.finrank F E = i ∧
      minRankDist (E : Set (Matrix m n F)) = d}.Nonempty :=
    ⟨minRankDist (E₀ : Set (Matrix m n F)), E₀, hE₀, hdim₀, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_subcodeDist_set C i)

/-- For $i \le \dim_{\mathbb{F}_q}(\mathcal{C})$, $\alpha_i(\mathcal{C}) \le d$ iff every
$i$-dimensional subcode $\mathcal{E} \le \mathcal{C}$ satisfies $d(\mathcal{E}) \le d$. -/
theorem subcodeDist_le_iff {C : Submodule F (Matrix m n F)} {i d : ℕ}
    (hi : i ≤ Module.finrank F C) :
    subcodeDist C i ≤ d ↔
      ∀ E ≤ C, Module.finrank F E = i → minRankDist (E : Set (Matrix m n F)) ≤ d := by
  constructor
  · intro h E hE hdim
    exact (minRankDist_le_subcodeDist_of_finrank_eq hE hdim).trans h
  · intro h
    obtain ⟨E, hE, hdim, hrk⟩ := exists_subcode_finrank_eq_and_minRankDist_eq_subcodeDist hi
    exact hrk ▸ h E hE hdim

/-- For $i \le \dim_{\mathbb{F}_q}(\mathcal{C})$, $d \le \alpha_i(\mathcal{C})$ iff there exists an
$i$-dimensional subcode $\mathcal{E} \le \mathcal{C}$ with $d \le d(\mathcal{E})$. -/
theorem le_subcodeDist_iff {C : Submodule F (Matrix m n F)} {i d : ℕ}
    (hi : i ≤ Module.finrank F C) :
    d ≤ subcodeDist C i ↔
      ∃ E ≤ C, Module.finrank F E = i ∧ d ≤ minRankDist (E : Set (Matrix m n F)) := by
  constructor
  · intro h
    obtain ⟨E, hE, hdim, hrk⟩ := exists_subcode_finrank_eq_and_minRankDist_eq_subcodeDist hi
    exact ⟨E, hE, hdim, hrk.symm ▸ h⟩
  · rintro ⟨E, hE, hdim, hd⟩
    exact hd.trans (minRankDist_le_subcodeDist_of_finrank_eq hE hdim)

/-- Section 2.4: $\alpha_k(\mathcal{C}) = d(\mathcal{C})$ where
$k = \dim_{\mathbb{F}_q}(\mathcal{C})$. -/
@[simp, grind =]
theorem subcodeDist_finrank_self (C : Submodule F (Matrix m n F)) :
    subcodeDist C (Module.finrank F C) = minRankDist (C : Set (Matrix m n F)) := by
  apply le_antisymm
  · rw [subcodeDist_le_iff le_rfl]
    intro E hE hdim
    have hEC : E = C := Submodule.eq_of_le_of_finrank_eq hE hdim
    rw [hEC]
  · exact minRankDist_le_subcodeDist le_rfl

/-- Section 2.4: $\alpha_1(\mathcal{C}) \ge \cdots \ge \alpha_k(\mathcal{C})$, since passing to a
subcode cannot decrease the minimum rank distance. -/
theorem subcodeDist_anti_index {C : Submodule F (Matrix m n F)} {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ Module.finrank F C) :
    subcodeDist C j ≤ subcodeDist C i := by
  obtain ⟨E, hEC, hdimE, hrkE⟩ := exists_subcode_finrank_eq_and_minRankDist_eq_subcodeDist hj
  obtain ⟨W, hWE, hdimW⟩ := Submodule.exists_le_and_finrank_eq E (hdimE ▸ hij)
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdimW
    omega
  calc subcodeDist C j
    _ = minRankDist (E : Set (Matrix m n F)) := hrkE.symm
    _ ≤ minRankDist (W : Set (Matrix m n F)) := minRankDist_anti hW_ne hWE
    _ ≤ subcodeDist C i := minRankDist_le_subcodeDist_of_finrank_eq (hWE.trans hEC) hdimW

end SubcodeDistances

section SubcodeSingletonAndGabidulin

variable {m n F : Type*} [Fintype m] [Fintype n] [Field F]

/-- Eq. (5): applying the Singleton bound (Eq. (2))
to each $i$-dimensional subcode gives, for $1 \le i \le \dim_{\mathbb{F}_q}(\mathcal{C})$,
$\alpha_i(\mathcal{C}) \le \min\{m, n\} - \lceil i / \max\{m, n\} \rceil + 1$. -/
theorem subcodeDist_le_singleton_bound {C : Submodule F (Matrix m n F)} {i : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ Module.finrank F C) :
    subcodeDist C i ≤
      min (Fintype.card m) (Fintype.card n) -
        (i + max (Fintype.card m) (Fintype.card n) - 1) /
          max (Fintype.card m) (Fintype.card n) + 1 := by
  rw [subcodeDist_le_iff hik]
  intro E _ hdim
  have hE_ne : E ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  simpa [hdim] using minRankDist_le_singleton_bound hE_ne

variable [Fintype F] {E : Type*} [Field E] [Algebra F E]

/-- **Proposition 4, Eq. (6)**: let $m \ge n$ and
$\mathcal{C} = \Psi_\gamma(\mathrm{Gab}(g, \kappa)) \le \mathbb{F}_q^{m \times n}$. Then for
every $1 \le i \le m \kappa$,
$$\alpha_i(\mathcal{C}) = n - \left\lceil \frac{i}{m} \right\rceil + 1.$$ -/
theorem subcodeDist_matrixGabidulinCode (γ : Module.Basis m F E) {g : n → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκn : κ ≤ Fintype.card n)
    {i : ℕ} (hi : 1 ≤ i) (him : i ≤ Fintype.card m * κ) :
    subcodeDist (matrixGabidulinCode γ g κ) i =
      Fintype.card n - (i + Fintype.card m - 1) / Fintype.card m + 1 := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  have hnm : Fintype.card n ≤ Fintype.card m := by
    have h1 := hg.fintype_card_le_finrank
    rwa [Module.finrank_eq_card_basis γ] at h1
  have hm_pos : 0 < Fintype.card m :=
    Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at him; omega
  have hdimC : Module.finrank F (matrixGabidulinCode γ g κ) = Fintype.card m * κ :=
    finrank_matrixGabidulinCode γ hg hκn
  have hik : i ≤ Module.finrank F (matrixGabidulinCode γ g κ) := hdimC ▸ him
  apply le_antisymm
  · have hsing := subcodeDist_le_singleton_bound hi hik
    rwa [min_eq_right hnm, max_eq_left hnm] at hsing
  · set a : ℕ := (i + Fintype.card m - 1) / Fintype.card m
    have ha_pos : 1 ≤ a := by
      dsimp [a]
      exact (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
    have ha_le_κ : a ≤ κ := by
      dsimp [a]
      rw [Nat.div_le_iff_le_mul_add_pred hm_pos]
      omega
    have han : a ≤ Fintype.card n := ha_le_κ.trans hκn
    have hi_le_ma : i ≤ Fintype.card m * a := by
      have hmod :
          Fintype.card m * a + (i + Fintype.card m - 1) % Fintype.card m =
            i + Fintype.card m - 1 :=
        Nat.div_add_mod (i + Fintype.card m - 1) (Fintype.card m)
      have hlt : (i + Fintype.card m - 1) % Fintype.card m < Fintype.card m :=
        Nat.mod_lt (i + Fintype.card m - 1) hm_pos
      omega
    let Ca := matrixGabidulinCode γ g a
    have hCa_le : Ca ≤ matrixGabidulinCode γ g κ := matrixGabidulinCode_mono γ g ha_le_κ
    have hdimCa : Module.finrank F Ca = Fintype.card m * a :=
      finrank_matrixGabidulinCode γ hg han
    obtain ⟨W, hWCa, hdimW⟩ := Submodule.exists_le_and_finrank_eq Ca (hdimCa ▸ hi_le_ma)
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdimW
      omega
    calc Fintype.card n - a + 1
      _ = minRankDist (Ca : Set (Matrix m n F)) :=
        (minRankDist_matrixGabidulinCode γ hg ha_pos han).symm
      _ ≤ minRankDist (W : Set (Matrix m n F)) := minRankDist_anti hW_ne hWCa
      _ ≤ subcodeDist (matrixGabidulinCode γ g κ) i :=
        minRankDist_le_subcodeDist_of_finrank_eq (hWCa.trans hCa_le) hdimW

end SubcodeSingletonAndGabidulin

end Papers.arxiv_2610_03460
