module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanxiang Lyu, "Symplectic Barnes-Wall GKP
   Codes: Deterministic $O(N \log^2 N)$ Decoding and Logarithmic Rate Scaling", arXiv:2608.00601
   (v1), https://arxiv.org/abs/2608.00601v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2608_00601.LatticeEquivalence
public import Papers.arxiv_2608_00601.SymplecticIntegrality

/-!
# Minimum Euclidean Distance and Dual Lattice Structure of the Barnes-Wall Lattice

This module formalizes the minimum Euclidean distance of the Barnes-Wall lattice
$\Lambda_{\mathrm{BW}, m}$
(Remark 1, lines 614–618) and the algebraic scaled-isoduality and dual
lattice characterizations from Supplemental Material Appendix B (lines 606–611)
of `arXiv:2608.00601v1`, using standard Lean axioms:

1. **Minimum Euclidean Distance of the Barnes-Wall Lattice (Remark 1, lines 614–618)**:
   - Closure of $\Lambda_{\mathrm{BW}, m}$ under addition, negation, and scalar multiplication by
     $1 + i \in \mathbb{Z}[i]$.
   - Inductive proof that every nonzero vector $\mathbf{v} \in \Lambda_{\mathrm{BW}, m} \setminus
     \{0\}$ satisfies $\|\mathbf{v}\|_{\mathbb{C}}^2 \ge 2^{m-1}$, attained by the all-ones first
     column of $B_m$, establishing $\mu(\Lambda_{\mathrm{BW}, m})^2 =
     \mu(\Lambda_{\mathrm{SBW}, m})^2 = 2^{m-1}$.
2. **Algebraic Scaled-Isoduality and Unitary Operator $Q_m$ (Appendix B, line 609)**:
   - Explicit recursive anti-diagonal permutation matrix $Q_m$ and unimodular Gaussian-integer
     matrix $W_m \in \mathrm{GL}_{2^{m-1}}(\mathbb{Z}[i])$ satisfying
     $B_m^\dagger Q_m B_m = (1 + i)^{m-1} W_m$.
   - Scaling factor $c_m = (\sqrt{2})^{-(m-1)} = 2^{-(m-1)/2}$ and unitary matrix
     $Q_m = \bar{\zeta}^{m-1} P_m \in U(2^{m-1})$ with associated vector operators
     `dualUnitaryVec` and `dualUnitaryAdjVec`.
3. **Dual Lattice Characterizations (Appendix B, lines 609–611)**:
   - Euclidean dual lattices `sbwDualLattice` ($\Lambda_{\mathrm{SBW}, m}^*$) and
     `barnesWallDualLattice` ($\Lambda_{\mathrm{BW}, m}^*$), and symplectic dual lattice
     `sbwSympDualLattice`
     ($\Lambda_{\mathrm{SBW}, m}^\perp = \Omega_{2^m} \Lambda_{\mathrm{SBW}, m}^*$).
   - Standard inner-product characterizations (`mem_sbwDualLattice_iff`,
     `mem_barnesWallDualLattice_iff`, `mem_sbwSympDualLattice_iff`) and primal-in-dual inclusion
     `sbwRealLattice_subset_sbwSympDualLattice`
     ($\Lambda_{\mathrm{SBW}, m} \subseteq \Lambda_{\mathrm{SBW}, m}^\perp$).

## Main declarations

- `Papers.arxiv_2608_00601.gaussianVecNormSq`,
  `Papers.arxiv_2608_00601.two_pow_le_gaussianVecNormSq_of_mem_barnesWallLattice`,
  `Papers.arxiv_2608_00601.exists_mem_barnesWallLattice_gaussianVecNormSq_eq_two_pow`,
  `Papers.arxiv_2608_00601.two_pow_le_complexNormSq_of_mem_barnesWallComplexLattice`,
  `Papers.arxiv_2608_00601.two_pow_le_realNormSq_of_mem_sbwRealLattice`:
  minimum squared Euclidean distance $\mu(\Lambda_{\mathrm{BW}, m})^2 = 2^{m-1}$.
- `Papers.arxiv_2608_00601.barnesWallDualPerm`,
  `Papers.arxiv_2608_00601.barnesWallDualUnimodular`,
  `Papers.arxiv_2608_00601.conjTranspose_barnesWall_mul_perm_mul_self`,
  `Papers.arxiv_2608_00601.dualScaleFactor`,
  `Papers.arxiv_2608_00601.dualUnitaryMatrix`,
  `Papers.arxiv_2608_00601.dualUnitaryMatrix_mem_unitaryGroup`,
  `Papers.arxiv_2608_00601.dualUnitaryVec`,
  `Papers.arxiv_2608_00601.dualUnitaryAdjVec`:
  algebraic scaled-isoduality $B_m^\dagger Q_m B_m = (1 + i)^{m-1} W_m$ and unitary $Q_m \in
  U(2^{m-1})$.
- `Papers.arxiv_2608_00601.sbwDualLattice`,
  `Papers.arxiv_2608_00601.barnesWallDualLattice`,
  `Papers.arxiv_2608_00601.sbwSympDualLattice`,
  `Papers.arxiv_2608_00601.mem_sbwDualLattice_iff`,
  `Papers.arxiv_2608_00601.mem_barnesWallDualLattice_iff`,
  `Papers.arxiv_2608_00601.mem_sbwSympDualLattice_iff`,
  `Papers.arxiv_2608_00601.sbwRealLattice_subset_sbwSympDualLattice`:
  dual lattice definitions and characterizations.

## Source correspondence

Corresponds to `sbw_gkp_arxiv_merged.tex` (`arXiv:2608.00601v1`),
Remark 1 (lines 614–618) and Supplemental Material Appendix B (lines 606–611):
- Minimum distance $\mu(\Lambda_{\mathrm{BW}, m})^2 = 2^{m-1}$:
  `two_pow_le_gaussianVecNormSq_of_mem_barnesWallLattice`,
  `exists_mem_barnesWallLattice_gaussianVecNormSq_eq_two_pow`,
  `two_pow_le_complexNormSq_of_mem_barnesWallComplexLattice`,
  `two_pow_le_realNormSq_of_mem_sbwRealLattice`.
- Algebraic scaled-isoduality and dual lattice characterizations:
  `barnesWallDualPerm`, `barnesWallDualUnimodular`, `conjTranspose_barnesWall_mul_perm_mul_self`,
  `dualScaleFactor`, `dualUnitaryMatrix`, `dualUnitaryMatrix_mem_unitaryGroup`, `dualUnitaryVec`,
  `dualUnitaryAdjVec`, `sbwDualLattice`, `barnesWallDualLattice`, `sbwSympDualLattice`,
  `mem_sbwDualLattice_iff`, `mem_barnesWallDualLattice_iff`, `mem_sbwSympDualLattice_iff`,
  `sbwRealLattice_subset_sbwSympDualLattice`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_00601

open Matrix Complex
open scoped ComplexConjugate

private lemma sum_elim_comp_inl_inr {α β γ : Type*} (f : α ⊕ β → γ) :
    Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
  funext x
  rcases x with x | x <;> rfl

/-! ## 1. Minimum Euclidean Distance of $\Lambda_{\mathrm{BW}}$ ($\mu^2 = 2^{m-1}$) -/

/-- Integer squared Euclidean norm $\sum_j N(v_j) = \sum_j ((\Re v_j)^2 + (\Im v_j)^2)$ of a
Gaussian-integer vector $v \in \mathbb{Z}[i]^{2^{m-1}}$ at recursion depth $n = m - 1$. -/
def gaussianVecNormSq (n : ℕ) (v : ModeIdx n → GaussianInt) : ℤ :=
  ∑ j : ModeIdx n, (v j).norm

/-- Definitional unfolding of `gaussianVecNormSq`. -/
theorem gaussianVecNormSq_def (n : ℕ) (v : ModeIdx n → GaussianInt) :
    gaussianVecNormSq n v = ∑ j : ModeIdx n, (v j).norm := by rfl

/-- Strict positivity of `Zsqrtd.norm` for nonzero `z : GaussianInt`. -/
theorem one_le_gaussianInt_norm_of_ne_zero {z : GaussianInt} (hz : z ≠ 0) :
    1 ≤ z.norm := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    ext <;> simp [h.1, h.2]
  simp only [Zsqrtd.norm]
  rcases hne with hre | him
  · have h1 : 1 ≤ z.re * z.re := by
      have : 1 ≤ |z.re| := Int.one_le_abs hre
      nlinarith [sq_abs z.re]
    nlinarith [mul_self_nonneg z.im]
  · have h1 : 1 ≤ z.im * z.im := by
      have : 1 ≤ |z.im| := Int.one_le_abs him
      nlinarith [sq_abs z.im]
    nlinarith [mul_self_nonneg z.re]

/-- Block decomposition of `gaussianVecNormSq (n + 1)` on `Sum.elim u w`. -/
@[simp]
theorem gaussianVecNormSq_succ_elim (n : ℕ) (u w : ModeIdx n → GaussianInt) :
    gaussianVecNormSq (n + 1) (Sum.elim u w) =
      gaussianVecNormSq n u + gaussianVecNormSq n w := by
  simp [gaussianVecNormSq_def, Fintype.sum_sum_type]

/-- Norm of $1 + i \in \mathbb{Z}[i]$ is $|1 + i|^2 = 2$ (Remark 1, line 618). -/
@[simp]
theorem norm_oneAddGaussianI : oneAddGaussianI.norm = 2 := by
  simp [oneAddGaussianI_def, Zsqrtd.norm]

/-- Scalar multiplication by $1 + i$ doubles `gaussianVecNormSq` (Remark 1, line 618). -/
@[simp]
theorem gaussianVecNormSq_oneAddGaussianI_smul (n : ℕ) (w : ModeIdx n → GaussianInt) :
    gaussianVecNormSq n (oneAddGaussianI • w) = 2 * gaussianVecNormSq n w := by
  simp only [gaussianVecNormSq_def, Pi.smul_apply, smul_eq_mul, Zsqrtd.norm_mul,
    norm_oneAddGaussianI, ← Finset.mul_sum]

/-- Compatibility between `complexNormSq` and `gaussianVecNormSq` under
`GaussianInt.toComplex`. -/
@[simp]
theorem complexNormSq_toComplex_eq_gaussianVecNormSq (n : ℕ) (v : ModeIdx n → GaussianInt) :
    complexNormSq n (fun j ↦ (v j : ℂ)) = (gaussianVecNormSq n v : ℝ) := by
  simp only [complexNormSq_def, gaussianVecNormSq_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [GaussianInt.toComplex_def, Complex.normSq_apply, Zsqrtd.norm,
    Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.intCast_im, Complex.mul_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add, Int.cast_sub, Int.cast_mul, Int.cast_neg]
  ring

/-- The Barnes-Wall lattice $\Lambda_{\mathrm{BW}}$ is closed under addition. -/
theorem add_mem_barnesWallLattice {n : ℕ} {u w : ModeIdx n → GaussianInt}
    (hu : u ∈ barnesWallLattice n) (hw : w ∈ barnesWallLattice n) :
    u + w ∈ barnesWallLattice n := by
  rw [barnesWallLattice_def, Set.mem_range] at hu hw ⊢
  rcases hu with ⟨x, rfl⟩
  rcases hw with ⟨y, rfl⟩
  exact ⟨x + y, mulVec_add _ x y⟩

/-- The Barnes-Wall lattice $\Lambda_{\mathrm{BW}}$ is closed under negation. -/
theorem neg_mem_barnesWallLattice {n : ℕ} {u : ModeIdx n → GaussianInt}
    (hu : u ∈ barnesWallLattice n) :
    -u ∈ barnesWallLattice n := by
  rw [barnesWallLattice_def, Set.mem_range] at hu ⊢
  rcases hu with ⟨x, rfl⟩
  exact ⟨-x, mulVec_neg x (barnesWallGenerator n)⟩

/-- The Barnes-Wall lattice $\Lambda_{\mathrm{BW}}$ is a $\mathbb{Z}[i]$-submodule: it is closed
under scalar multiplication by any $c \in \mathbb{Z}[i]$. -/
theorem smul_mem_barnesWallLattice {n : ℕ} (c : GaussianInt) {u : ModeIdx n → GaussianInt}
    (hu : u ∈ barnesWallLattice n) :
    c • u ∈ barnesWallLattice n := by
  rw [barnesWallLattice_def, Set.mem_range] at hu ⊢
  rcases hu with ⟨x, rfl⟩
  exact ⟨c • x, mulVec_smul _ c x⟩

/-- Recursive Plotkin-type decomposition of vectors in $\Lambda_{\mathrm{BW}, m+1}$
(Remark 1, Eq. (S7), line 616): every vector in `barnesWallLattice (n + 1)`
has the form $(u, u + (1 + i) w)$ with $u, w \in \mathrm{barnesWallLattice}(n)$. -/
theorem mem_barnesWallLattice_succ_iff (n : ℕ) (v : ModeIdx (n + 1) → GaussianInt) :
    v ∈ barnesWallLattice (n + 1) ↔
      ∃ u ∈ barnesWallLattice n, ∃ w ∈ barnesWallLattice n,
        v = Sum.elim u (u + oneAddGaussianI • w) := by
  simp only [barnesWallLattice_def, Set.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨barnesWallGenerator n *ᵥ (z ∘ Sum.inl), ⟨z ∘ Sum.inl, rfl⟩,
      barnesWallGenerator n *ᵥ (z ∘ Sum.inr), ⟨z ∘ Sum.inr, rfl⟩, ?_⟩
    conv_lhs => rw [← sum_elim_comp_inl_inr z, barnesWallGenerator_succ, fromBlocks_mulVec]
    simp [smul_mulVec]
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    refine ⟨Sum.elim x y, ?_⟩
    rw [barnesWallGenerator_succ, fromBlocks_mulVec]
    simp [smul_mulVec]

/-- **Minimum Squared Euclidean Distance Lower Bound for $\Lambda_{\mathrm{BW}, m}$
(Remark 1, line 618)**: every nonzero vector
$v \in \Lambda_{\mathrm{BW}, m} \setminus \{0\}$ has squared Euclidean norm
$\|v\|^2 \ge 2^{m-1} = 2^n$. -/
theorem two_pow_le_gaussianVecNormSq_of_mem_barnesWallLattice (n : ℕ)
    {v : ModeIdx n → GaussianInt} (hv : v ∈ barnesWallLattice n) (hne : v ≠ 0) :
    (2 : ℤ) ^ n ≤ gaussianVecNormSq n v := by
  induction n with
  | zero =>
    have h0 : v () ≠ 0 := fun h ↦ hne (funext fun ⟨⟩ ↦ h)
    simpa [gaussianVecNormSq_def] using one_le_gaussianInt_norm_of_ne_zero h0
  | succ n ih =>
    rcases (mem_barnesWallLattice_succ_iff n v).mp hv with ⟨u, hu, w, hw, rfl⟩
    rw [gaussianVecNormSq_succ_elim, pow_succ, mul_two]
    by_cases hu0 : u = 0
    · have hw0 : w ≠ 0 := by
        intro hw0
        apply hne
        rw [hu0, hw0, smul_zero, add_zero]
        funext j
        rcases j with j | j <;> rfl
      have h1 := ih hw hw0
      rw [hu0, zero_add, gaussianVecNormSq_oneAddGaussianI_smul]
      have h0_norm : gaussianVecNormSq n 0 = 0 := by simp [gaussianVecNormSq_def]
      rw [h0_norm]
      linarith
    · by_cases hsum0 : u + oneAddGaussianI • w = 0
      · have heq : u = oneAddGaussianI • (-w) := by
          funext j
          have hj := congrFun hsum0 j
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply,
            smul_eq_mul, mul_neg] at hj ⊢
          exact eq_neg_of_add_eq_zero_left hj
        have hnw0 : -w ≠ 0 := by
          intro hnw
          apply hu0
          rw [heq, hnw, smul_zero]
        have h1 := ih (neg_mem_barnesWallLattice hw) hnw0
        rw [hsum0]
        have h0_norm : gaussianVecNormSq n 0 = 0 := by simp [gaussianVecNormSq_def]
        rw [h0_norm, heq, gaussianVecNormSq_oneAddGaussianI_smul]
        linarith
      · have h1 := ih hu hu0
        have h2 := ih (add_mem_barnesWallLattice hu (smul_mem_barnesWallLattice _ hw)) hsum0
        linarith

/-- First-mode basis vector in $\mathbb{Z}[i]^{2^n}$ used to witness the minimum distance of
$\Lambda_{\mathrm{BW}, m}$. -/
def firstModeVec : (n : ℕ) → ModeIdx n → GaussianInt
  | 0 => fun _ ↦ 1
  | n + 1 => Sum.elim (firstModeVec n) 0

/-- All-ones vector $(1, 1, \dots, 1) \in \mathbb{Z}[i]^{2^n}$. -/
def allOnesModeVec (n : ℕ) : ModeIdx n → GaussianInt :=
  fun _ ↦ 1

/-- The first column of $B_m$ is the all-ones vector $(1, \dots, 1) \in \mathbb{Z}[i]^{2^{m-1}}$. -/
theorem barnesWallGenerator_mulVec_firstModeVec (n : ℕ) :
    barnesWallGenerator n *ᵥ firstModeVec n = allOnesModeVec n := by
  induction n with
  | zero =>
    funext ⟨⟩
    simp [firstModeVec, allOnesModeVec, mulVec, dotProduct]
  | succ n ih =>
    rw [barnesWallGenerator_succ, firstModeVec, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero, ih]
    funext j
    rcases j with j | j <;> rfl

/-- The all-ones vector belongs to $\Lambda_{\mathrm{BW}, m}$. -/
theorem allOnesModeVec_mem_barnesWallLattice (n : ℕ) :
    allOnesModeVec n ∈ barnesWallLattice n := by
  rw [barnesWallLattice_def, Set.mem_range]
  exact ⟨firstModeVec n, barnesWallGenerator_mulVec_firstModeVec n⟩

/-- The all-ones vector in $\mathbb{Z}[i]^{2^n}$ is nonzero. -/
theorem allOnesModeVec_ne_zero (n : ℕ) : allOnesModeVec n ≠ 0 := by
  intro h
  have h0 : (1 : GaussianInt) = 0 := congrFun h default
  revert h0
  decide

/-- The squared Euclidean norm of the all-ones vector in $\mathbb{Z}[i]^{2^n}$ equals $2^n$. -/
@[simp]
theorem gaussianVecNormSq_allOnesModeVec (n : ℕ) :
    gaussianVecNormSq n (allOnesModeVec n) = (2 : ℤ) ^ n := by
  have h1 : (1 : GaussianInt).norm = 1 := by decide
  simp [gaussianVecNormSq_def, allOnesModeVec, h1]

/-- **Attainment of Minimum Squared Distance $\mu(\Lambda_{\mathrm{BW}, m})^2 = 2^{m-1}$
(Remark 1, line 618)**: there exists a nonzero vector in
$\Lambda_{\mathrm{BW}, m}$ with squared Euclidean norm equal to $2^{m-1} = 2^n$. -/
theorem exists_mem_barnesWallLattice_gaussianVecNormSq_eq_two_pow (n : ℕ) :
    ∃ v ∈ barnesWallLattice n, v ≠ 0 ∧ gaussianVecNormSq n v = (2 : ℤ) ^ n :=
  ⟨allOnesModeVec n, allOnesModeVec_mem_barnesWallLattice n,
    allOnesModeVec_ne_zero n, gaussianVecNormSq_allOnesModeVec n⟩

/-- Every nonzero vector in the complex Barnes-Wall lattice $\Lambda_{\mathrm{BW}, m}^{\mathbb{C}}$
has squared Euclidean norm at least $2^{m-1} = 2^n$. -/
theorem two_pow_le_complexNormSq_of_mem_barnesWallComplexLattice (n : ℕ)
    {u : ModeIdx n → ℂ} (hu : u ∈ barnesWallComplexLattice n) (hne : u ≠ 0) :
    (2 : ℝ) ^ n ≤ complexNormSq n u := by
  rw [barnesWallComplexLattice_def, Set.mem_ofPred_eq] at hu
  rcases hu with ⟨w, rfl⟩
  have hmul : (GaussianInt.toComplex.mapMatrix (barnesWallGenerator n)) *ᵥ
        (fun j ↦ (w j : ℂ)) =
      fun j ↦ ((barnesWallGenerator n *ᵥ w) j : ℂ) := by
    funext j
    simp [mulVec, dotProduct]
  rw [hmul, complexNormSq_toComplex_eq_gaussianVecNormSq]
  have hbw_ne : barnesWallGenerator n *ᵥ w ≠ 0 := by
    intro h0
    apply hne
    rw [hmul, h0]
    funext j
    simp
  have hwmem : barnesWallGenerator n *ᵥ w ∈ barnesWallLattice n := by
    rw [barnesWallLattice_def, Set.mem_range]
    exact ⟨w, rfl⟩
  exact_mod_cast two_pow_le_gaussianVecNormSq_of_mem_barnesWallLattice n hwmem hbw_ne

/-- Every nonzero vector in the real SBW lattice $\Lambda_{\mathrm{SBW}, m}^{\mathbb{R}}$ has
squared Euclidean norm at least $2^{m-1} = 2^n$. -/
theorem two_pow_le_realNormSq_of_mem_sbwRealLattice (n : ℕ)
    {x : PhaseIdx n → ℝ} (hx : x ∈ sbwRealLattice n) (hne : x ≠ 0) :
    (2 : ℝ) ^ n ≤ realNormSq n x := by
  rw [← complexNormSq_phiMap_eq_realNormSq]
  have hmem : phiMap n x ∈ barnesWallComplexLattice n := by
    rw [← image_phiMap_sbwRealLattice_eq_barnesWallComplexLattice]
    exact ⟨x, hx, rfl⟩
  have hphi_ne : phiMap n x ≠ 0 := by
    intro h0
    apply hne
    have hinv := congrArg (phiInv n) h0
    rw [phiInv_phiMap] at hinv
    have hinv0 : phiInv n 0 = 0 := by
      rw [← phiLinearEquiv_symm_apply]
      exact (phiLinearEquiv n).symm.map_zero
    exact hinv.trans hinv0
  exact two_pow_le_complexNormSq_of_mem_barnesWallComplexLattice n hmem hphi_ne

/-! ## 2. Scaled-Isoduality of $\Lambda_{\mathrm{BW}, m}$ and Symplectic Dual -/

/-- Recursive anti-diagonal permutation matrix $Q_m$ over $\mathbb{Z}[i]$ defined by $Q_1 = 1$
and $Q_{m+1} = \begin{pmatrix} 0 & Q_m \\ Q_m & 0 \end{pmatrix}$ (Appendix B, line 609). -/
def barnesWallDualPerm : (n : ℕ) → Matrix (ModeIdx n) (ModeIdx n) GaussianInt
  | 0 => 1
  | n + 1 => Matrix.fromBlocks 0 (barnesWallDualPerm n) (barnesWallDualPerm n) 0

/-- Base case $Q_1 = 1$ at depth `0`. -/
@[simp]
theorem barnesWallDualPerm_zero : barnesWallDualPerm 0 = 1 := by rfl

/-- Recursive block step $Q_{m+1} = \begin{pmatrix} 0 & Q_m \\ Q_m & 0 \end{pmatrix}$. -/
theorem barnesWallDualPerm_succ (n : ℕ) :
    barnesWallDualPerm (n + 1) =
      Matrix.fromBlocks 0 (barnesWallDualPerm n) (barnesWallDualPerm n) 0 := by rfl

/-- $Q_m$ is Hermitian ($Q_m^\dagger = Q_m$). -/
@[simp]
theorem conjTranspose_barnesWallDualPerm (n : ℕ) :
    (barnesWallDualPerm n)ᴴ = barnesWallDualPerm n := by
  induction n with
  | zero => simp [barnesWallDualPerm]
  | succ n ih =>
    rw [barnesWallDualPerm_succ, fromBlocks_conjTranspose, ih]
    simp

/-- $Q_m$ is involutive and unitary ($Q_m^2 = I_{2^{m-1}}$). -/
@[simp]
theorem barnesWallDualPerm_mul_self (n : ℕ) :
    barnesWallDualPerm n * barnesWallDualPerm n = 1 := by
  induction n with
  | zero => simp [barnesWallDualPerm]
  | succ n ih =>
    rw [barnesWallDualPerm_succ, fromBlocks_multiply]
    simp [ih, ← fromBlocks_one]

/-- Recursive unimodular matrix $W_m \in \mathrm{GL}_{2^{m-1}}(\mathbb{Z}[i])$ for the
scaled-isoduality relation $B_m^\dagger Q_m B_m = (1 + i)^{m-1} W_m$:
$$W_1 = 1, \quad W_{m+1} = \begin{pmatrix} (1 - i) W_m & W_m \\ -i W_m & 0 \end{pmatrix}.$$ -/
def barnesWallDualUnimodular : (n : ℕ) → Matrix (ModeIdx n) (ModeIdx n) GaussianInt
  | 0 => 1
  | n + 1 =>
    Matrix.fromBlocks (oneSubGaussianI • barnesWallDualUnimodular n) (barnesWallDualUnimodular n)
      ((-gaussianI) • barnesWallDualUnimodular n) 0

/-- Explicit inverse $W_m^{-1}$ over $\mathbb{Z}[i]$:
$$W_1^{-1} = 1, \quad W_{m+1}^{-1} = \begin{pmatrix} 0 & i W_m^{-1} \\
W_m^{-1} & -(1 + i) W_m^{-1} \end{pmatrix}.$$ -/
def barnesWallDualUnimodularInv : (n : ℕ) → Matrix (ModeIdx n) (ModeIdx n) GaussianInt
  | 0 => 1
  | n + 1 =>
    Matrix.fromBlocks 0 (gaussianI • barnesWallDualUnimodularInv n)
      (barnesWallDualUnimodularInv n) ((-oneAddGaussianI) • barnesWallDualUnimodularInv n)

/-- Right inverse identity $W_m W_m^{-1} = I_{2^{m-1}}$ over $\mathbb{Z}[i]$. -/
@[simp]
theorem barnesWallDualUnimodular_mul_inv (n : ℕ) :
    barnesWallDualUnimodular n * barnesWallDualUnimodularInv n = 1 := by
  induction n with
  | zero => simp [barnesWallDualUnimodular, barnesWallDualUnimodularInv]
  | succ n ih =>
    rw [barnesWallDualUnimodular, barnesWallDualUnimodularInv, fromBlocks_multiply]
    have h12 : (oneSubGaussianI • barnesWallDualUnimodular n) *
          (gaussianI • barnesWallDualUnimodularInv n) +
        barnesWallDualUnimodular n *
          ((-oneAddGaussianI) • barnesWallDualUnimodularInv n) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ih]
      have hscalar : oneSubGaussianI * gaussianI + -oneAddGaussianI = 0 := by
        ext <;> simp [oneSubGaussianI_def, oneAddGaussianI_def, gaussianI_def]
      rw [← add_smul, hscalar, zero_smul]
    have h22 : ((-gaussianI) • barnesWallDualUnimodular n) *
          (gaussianI • barnesWallDualUnimodularInv n) = 1 := by
      rw [smul_mul_smul, neg_gaussianI_mul_gaussianI, ih, one_smul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h12, h22, ih, fromBlocks_one]

/-- Left inverse identity $W_m^{-1} W_m = I_{2^{m-1}}$ over $\mathbb{Z}[i]$. -/
@[simp]
theorem barnesWallDualUnimodularInv_mul_self (n : ℕ) :
    barnesWallDualUnimodularInv n * barnesWallDualUnimodular n = 1 := by
  induction n with
  | zero => simp [barnesWallDualUnimodular, barnesWallDualUnimodularInv]
  | succ n ih =>
    rw [barnesWallDualUnimodular, barnesWallDualUnimodularInv, fromBlocks_multiply]
    have h11 : (gaussianI • barnesWallDualUnimodularInv n) *
          ((-gaussianI) • barnesWallDualUnimodular n) = 1 := by
      rw [smul_mul_smul, gaussianI_mul_neg_gaussianI, ih, one_smul]
    have h21 : barnesWallDualUnimodularInv n *
          (oneSubGaussianI • barnesWallDualUnimodular n) +
        ((-oneAddGaussianI) • barnesWallDualUnimodularInv n) *
          ((-gaussianI) • barnesWallDualUnimodular n) = 0 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ih]
      have hscalar : oneSubGaussianI + -oneAddGaussianI * -gaussianI = 0 := by
        ext <;> simp [oneSubGaussianI_def, oneAddGaussianI_def, gaussianI_def]
      rw [← add_smul, hscalar, zero_smul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h11, h21, ih, fromBlocks_one]

/-- Star (complex conjugate) of $1 + i \in \mathbb{Z}[i]$ is $1 - i$. -/
@[simp]
theorem star_oneAddGaussianI : star oneAddGaussianI = oneSubGaussianI := by
  ext <;> simp [oneAddGaussianI_def, oneSubGaussianI_def]

/-- Star (complex conjugate) of $1 - i \in \mathbb{Z}[i]$ is $1 + i$. -/
@[simp]
theorem star_oneSubGaussianI : star oneSubGaussianI = oneAddGaussianI := by
  ext <;> simp [oneSubGaussianI_def, oneAddGaussianI_def]

/-- **Algebraic Scaled-Isoduality Identity over $\mathbb{Z}[i]$ (Appendix B, line 609)**:
$B_m^\dagger Q_m B_m = (1 + i)^{m-1} W_m$ for all $m \ge 1$ ($n = m - 1$). -/
theorem conjTranspose_barnesWall_mul_perm_mul_self (n : ℕ) :
    (barnesWallGenerator n)ᴴ * barnesWallDualPerm n * barnesWallGenerator n =
      (oneAddGaussianI ^ n) • barnesWallDualUnimodular n := by
  induction n with
  | zero => simp [barnesWallDualUnimodular]
  | succ n ih =>
    rw [barnesWallGenerator_succ, barnesWallDualPerm_succ, fromBlocks_conjTranspose,
      conjTranspose_zero, conjTranspose_smul, star_oneAddGaussianI,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h11 : (barnesWallGenerator n)ᴴ * barnesWallDualPerm n * barnesWallGenerator n +
          (barnesWallGenerator n)ᴴ * barnesWallDualPerm n * barnesWallGenerator n =
        (oneAddGaussianI ^ (n + 1)) • (oneSubGaussianI • barnesWallDualUnimodular n) := by
      rw [ih, ← add_smul, smul_smul]
      have hscalar : oneAddGaussianI ^ n + oneAddGaussianI ^ n =
          oneAddGaussianI ^ (n + 1) * oneSubGaussianI := by
        have h2 : (1 + 1 : GaussianInt) = oneAddGaussianI * oneSubGaussianI := by
          ext <;> simp [oneAddGaussianI_def, oneSubGaussianI_def]
        calc oneAddGaussianI ^ n + oneAddGaussianI ^ n
            = oneAddGaussianI ^ n * (1 + 1) := by ring
          _ = oneAddGaussianI ^ (n + 1) * oneSubGaussianI := by
            rw [h2, pow_succ]
            ring
      rw [hscalar]
    have h12 : (barnesWallGenerator n)ᴴ * barnesWallDualPerm n *
          (oneAddGaussianI • barnesWallGenerator n) =
        (oneAddGaussianI ^ (n + 1)) • barnesWallDualUnimodular n := by
      rw [Matrix.mul_smul, ih, smul_smul, pow_succ']
    have h21 : oneSubGaussianI • (barnesWallGenerator n)ᴴ * barnesWallDualPerm n *
          barnesWallGenerator n =
        (oneAddGaussianI ^ (n + 1)) • ((-gaussianI) • barnesWallDualUnimodular n) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, ih, smul_smul, smul_smul]
      have hscalar : oneSubGaussianI * oneAddGaussianI ^ n =
          oneAddGaussianI ^ (n + 1) * (-gaussianI) := by
        rw [oneSubGaussianI_eq_neg_gaussianI_mul_oneAddGaussianI, pow_succ]
        ring
      rw [hscalar]
    rw [h11, h12, h21, barnesWallDualUnimodular, fromBlocks_smul, smul_zero]

/-- The dual lattice scaling factor $c_m = 2^{-(m-1)/2} = (\sqrt{2})^{-n}$ at recursion depth
$n = m - 1$ (Appendix B, line 609; Remark 1, line 620). -/
noncomputable def dualScaleFactor (n : ℕ) : ℝ :=
  (Real.sqrt 2)⁻¹ ^ n

/-- Definitional unfolding of `dualScaleFactor`. -/
theorem dualScaleFactor_def (n : ℕ) : dualScaleFactor n = (Real.sqrt 2)⁻¹ ^ n := by rfl

/-- Strict positivity of `dualScaleFactor n`. -/
theorem dualScaleFactor_pos (n : ℕ) : 0 < dualScaleFactor n := by
  rw [dualScaleFactor_def]
  positivity

/-- Nonvanishing of `dualScaleFactor n`. -/
theorem dualScaleFactor_ne_zero (n : ℕ) : dualScaleFactor n ≠ 0 :=
  (dualScaleFactor_pos n).ne'

/-- Exact square formula $c_m^2 = (2^{-(m-1)/2})^2 = 2^{-(m-1)} = (2^n)^{-1}$
(Remark 1, line 620). -/
@[simp]
theorem dualScaleFactor_sq (n : ℕ) : dualScaleFactor n ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [dualScaleFactor_def, ← pow_mul, pow_mul', inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]

/-- Exact geometric cancellation $c_m^2 \cdot 2^{m-1} = 1$ (Remark 1, Eq. (S8), line 622). -/
theorem dualScaleFactor_sq_mul_two_pow (n : ℕ) :
    dualScaleFactor n ^ 2 * (2 : ℝ) ^ n = 1 := by
  rw [dualScaleFactor_sq, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)]

/-- Unit-modulus eighth root of unity $\bar{\zeta} = (1 - i) / \sqrt{2} \in \mathbb{C}$. -/
noncomputable def dualPhaseUnit : ℂ :=
  (1 - Complex.I) / Real.sqrt 2

/-- Definitional unfolding of `dualPhaseUnit`. -/
theorem dualPhaseUnit_def : dualPhaseUnit = (1 - Complex.I) / Real.sqrt 2 := by rfl

/-- Unit norm squared $|\bar{\zeta}|^2 = 1$ of `dualPhaseUnit`. -/
@[simp]
theorem normSq_dualPhaseUnit : Complex.normSq dualPhaseUnit = 1 := by
  rw [dualPhaseUnit, map_div₀, Complex.normSq_apply, Complex.normSq_ofReal]
  simp

/-- Product identity $(1 + i) \cdot (c_1 \bar{\zeta}) = 1$ in $\mathbb{C}$. -/
theorem oneAddI_mul_inv_sqrt_two_mul_dualPhaseUnit :
    (1 + Complex.I) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * dualPhaseUnit) = 1 := by
  rw [dualPhaseUnit]
  have h1 : (1 + Complex.I) * (1 - Complex.I) = (2 : ℂ) := by
    calc (1 + Complex.I) * (1 - Complex.I) = 1 - Complex.I ^ 2 := by ring
      _ = 2 := by rw [Complex.I_sq]; ring
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  calc (1 + Complex.I) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((1 - Complex.I) / Real.sqrt 2))
      = ((1 + Complex.I) * (1 - Complex.I)) /
          (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) := by
        field_simp [hne]
    _ = 1 := by rw [h1, hsqrt, div_self two_ne_zero]

/-- Power product identity $(1 + i)^n \cdot (c_n \bar{\zeta}^n) = 1$ in $\mathbb{C}$. -/
theorem oneAddI_pow_mul_dualScaleFactor_mul_dualPhaseUnit_pow (n : ℕ) :
    (1 + Complex.I) ^ n * ((dualScaleFactor n : ℂ) * dualPhaseUnit ^ n) = 1 := by
  rw [dualScaleFactor_def]
  push_cast
  rw [← mul_pow, ← mul_pow, oneAddI_mul_inv_sqrt_two_mul_dualPhaseUnit, one_pow]

/-- Action of the complex unitary transformation $Q_m$ on $\mathbb{C}^{2^{m-1}}$
(Appendix B, line 609). -/
noncomputable def dualUnitaryVec (n : ℕ) (x : ModeIdx n → ℂ) : ModeIdx n → ℂ :=
  (dualPhaseUnit ^ n) •
    ((GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n)) *ᵥ x)

/-- Definitional unfolding of `dualUnitaryVec`. -/
theorem dualUnitaryVec_def (n : ℕ) (x : ModeIdx n → ℂ) :
    dualUnitaryVec n x =
      (dualPhaseUnit ^ n) •
        ((GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n)) *ᵥ x) := by rfl

/-- Action of the inverse (adjoint) unitary transformation $Q_m^\dagger$ on
$\mathbb{C}^{2^{m-1}}$ (Theorem 4, line 630). -/
noncomputable def dualUnitaryAdjVec (n : ℕ) (v : ModeIdx n → ℂ) : ModeIdx n → ℂ :=
  (conj dualPhaseUnit ^ n) •
    ((GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n)) *ᵥ v)

/-- Conjugation cancelation $\bar{\zeta}^n \zeta^n = 1$. -/
@[simp]
theorem dualPhaseUnit_pow_mul_conj_pow (n : ℕ) :
    dualPhaseUnit ^ n * conj dualPhaseUnit ^ n = 1 := by
  rw [← mul_pow, Complex.mul_conj, normSq_dualPhaseUnit, Complex.ofReal_one, one_pow]

/-- Explicit complex unitary matrix $Q_m = \bar{\zeta}^{m-1} P_m \in U(2^{m-1})$ witnessing
Conway--Sloane scaled-isoduality $\Lambda_{\mathrm{BW}, m}^* = c_m Q_m \Lambda_{\mathrm{BW}, m}$
(Appendix B, line 609). -/
noncomputable def dualUnitaryMatrix (n : ℕ) : Matrix (ModeIdx n) (ModeIdx n) ℂ :=
  (dualPhaseUnit ^ n) • GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n)

/-- Definitional unfolding of `dualUnitaryMatrix`. -/
theorem dualUnitaryMatrix_def (n : ℕ) :
    dualUnitaryMatrix n =
      (dualPhaseUnit ^ n) • GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n) := by rfl

/-- Conjugate transpose of `dualUnitaryMatrix n`: $Q_m^\dagger = \zeta^{m-1} P_m$. -/
theorem conjTranspose_dualUnitaryMatrix (n : ℕ) :
    (dualUnitaryMatrix n)ᴴ =
      (conj dualPhaseUnit ^ n) • GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n) := by
  rw [dualUnitaryMatrix, conjTranspose_smul, star_pow]
  have hperm : (GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n))ᴴ =
      GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n) := by
    have hH : (GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n))ᴴ =
        GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n)ᴴ := by
      ext i j
      simp only [conjTranspose_apply, RingHom.mapMatrix_apply, map_apply, Complex.star_def,
        GaussianInt.toComplex_def]
      rcases barnesWallDualPerm n j i with ⟨a, b⟩
      apply Complex.ext <;>
        simp only [Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
          Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
          Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Zsqrtd.star_mk,
          Int.cast_neg] <;>
        ring
    rw [hH, conjTranspose_barnesWallDualPerm]
  rw [hperm]
  rfl

/-- `dualUnitaryMatrix n` belongs to Mathlib's canonical unitary group
`Matrix.unitaryGroup (ModeIdx n) ℂ` (Appendix B, line 609; Theorem 4 proof, line 645). -/
theorem dualUnitaryMatrix_mem_unitaryGroup (n : ℕ) :
    dualUnitaryMatrix n ∈ Matrix.unitaryGroup (ModeIdx n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change dualUnitaryMatrix n * (dualUnitaryMatrix n)ᴴ = 1
  rw [conjTranspose_dualUnitaryMatrix, dualUnitaryMatrix, smul_mul_smul,
    dualPhaseUnit_pow_mul_conj_pow, one_smul,
    ← map_mul GaussianInt.toComplex.mapMatrix, barnesWallDualPerm_mul_self, map_one]

/-- `dualUnitaryVec n` is matrix-vector multiplication by the unitary matrix
`dualUnitaryMatrix n`. -/
theorem dualUnitaryVec_eq_mulVec (n : ℕ) (x : ModeIdx n → ℂ) :
    dualUnitaryVec n x = dualUnitaryMatrix n *ᵥ x := by
  rw [dualUnitaryVec, dualUnitaryMatrix, smul_mulVec]

/-- `dualUnitaryAdjVec n` is matrix-vector multiplication by the adjoint matrix
`(dualUnitaryMatrix n)ᴴ`. -/
theorem dualUnitaryAdjVec_eq_mulVec (n : ℕ) (v : ModeIdx n → ℂ) :
    dualUnitaryAdjVec n v = (dualUnitaryMatrix n)ᴴ *ᵥ v := by
  rw [dualUnitaryAdjVec, conjTranspose_dualUnitaryMatrix, smul_mulVec]

/-- Left inverse identity $Q_m^\dagger (Q_m x) = x$. -/
@[simp]
theorem dualUnitaryAdjVec_dualUnitaryVec (n : ℕ) (x : ModeIdx n → ℂ) :
    dualUnitaryAdjVec n (dualUnitaryVec n x) = x := by
  rw [dualUnitaryAdjVec, dualUnitaryVec, mulVec_smul, mulVec_mulVec,
    ← map_mul GaussianInt.toComplex.mapMatrix, barnesWallDualPerm_mul_self,
    map_one, one_mulVec, smul_smul, mul_comm, dualPhaseUnit_pow_mul_conj_pow, one_smul]

/-- Right inverse identity $Q_m (Q_m^\dagger v) = v$. -/
@[simp]
theorem dualUnitaryVec_dualUnitaryAdjVec (n : ℕ) (v : ModeIdx n → ℂ) :
    dualUnitaryVec n (dualUnitaryAdjVec n v) = v := by
  rw [dualUnitaryVec, dualUnitaryAdjVec, mulVec_smul, mulVec_mulVec,
    ← map_mul GaussianInt.toComplex.mapMatrix, barnesWallDualPerm_mul_self,
    map_one, one_mulVec, smul_smul, dualPhaseUnit_pow_mul_conj_pow, one_smul]

/-- Subtraction preservation of `dualUnitaryAdjVec`. -/
theorem dualUnitaryAdjVec_sub (n : ℕ) (u v : ModeIdx n → ℂ) :
    dualUnitaryAdjVec n (u - v) = dualUnitaryAdjVec n u - dualUnitaryAdjVec n v := by
  simp [dualUnitaryAdjVec, mulVec_sub, smul_sub]

/-- Complex scalar homogeneity of `dualUnitaryAdjVec`. -/
theorem dualUnitaryAdjVec_smul (n : ℕ) (c : ℂ) (v : ModeIdx n → ℂ) :
    dualUnitaryAdjVec n (c • v) = c • dualUnitaryAdjVec n v := by
  rw [dualUnitaryAdjVec, dualUnitaryAdjVec, mulVec_smul, smul_comm]

/-- Permutation matrix `barnesWallDualPerm n` preserves `complexNormSq`. -/
theorem complexNormSq_barnesWallDualPerm_mulVec (n : ℕ) (x : ModeIdx n → ℂ) :
    complexNormSq n ((GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n)) *ᵥ x) =
      complexNormSq n x := by
  induction n with
  | zero =>
    have h1 : GaussianInt.toComplex.mapMatrix (barnesWallDualPerm 0) = 1 :=
      map_one GaussianInt.toComplex.mapMatrix
    rw [h1, one_mulVec]
  | succ n ih =>
    have hQ : GaussianInt.toComplex.mapMatrix (barnesWallDualPerm (n + 1)) =
        Matrix.fromBlocks 0 (GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n))
          (GaussianInt.toComplex.mapMatrix (barnesWallDualPerm n)) 0 := by
      ext (i | i) (j | j) <;> simp [barnesWallDualPerm_succ]
    conv_lhs => rw [← sum_elim_comp_inl_inr x, hQ, fromBlocks_mulVec]
    simp only [zero_mulVec, zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [complexNormSq_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have ih₁ := ih (x ∘ Sum.inl)
    have ih₂ := ih (x ∘ Sum.inr)
    simp only [complexNormSq_def] at ih₁ ih₂
    exact (add_comm _ _).trans (congrArg₂ (· + ·) ih₁ ih₂)

/-- **Unitary Norm Preservation of $Q_m$**: $\|Q_m x\|_{\mathbb{C}}^2 = \|x\|_{\mathbb{C}}^2$. -/
@[simp]
theorem complexNormSq_dualUnitaryVec (n : ℕ) (x : ModeIdx n → ℂ) :
    complexNormSq n (dualUnitaryVec n x) = complexNormSq n x := by
  rw [dualUnitaryVec]
  have hsmul : ∀ (c : ℂ) (v : ModeIdx n → ℂ),
      complexNormSq n (c • v) = Complex.normSq c * complexNormSq n v := by
    intro c v
    simp [complexNormSq_def, Finset.mul_sum]
  rw [hsmul, map_pow, normSq_dualPhaseUnit, one_pow, one_mul,
    complexNormSq_barnesWallDualPerm_mulVec]

/-- **Unitary Norm Preservation of $Q_m^\dagger$**:
$\|Q_m^\dagger v\|_{\mathbb{C}}^2 = \|v\|_{\mathbb{C}}^2$. -/
@[simp]
theorem complexNormSq_dualUnitaryAdjVec (n : ℕ) (v : ModeIdx n → ℂ) :
    complexNormSq n (dualUnitaryAdjVec n v) = complexNormSq n v := by
  rw [← complexNormSq_dualUnitaryVec n (dualUnitaryAdjVec n v),
    dualUnitaryVec_dualUnitaryAdjVec]

/-- The complex Barnes-Wall generator matrix $B_m$ over $\mathbb{C}$. -/
def barnesWallComplex (n : ℕ) : Matrix (ModeIdx n) (ModeIdx n) ℂ :=
  GaussianInt.toComplex.mapMatrix (barnesWallGenerator n)

/-- Conjugate transpose of `barnesWallComplex n` is the complex image of
`(barnesWallGenerator n)ᴴ`. -/
theorem conjTranspose_barnesWallComplex (n : ℕ) :
    (barnesWallComplex n)ᴴ =
      GaussianInt.toComplex.mapMatrix (barnesWallGenerator n)ᴴ := by
  ext i j
  simp [barnesWallComplex]

/-- Definitional unfolding of `barnesWallComplex`. -/
theorem barnesWallComplex_def (n : ℕ) :
    barnesWallComplex n = GaussianInt.toComplex.mapMatrix (barnesWallGenerator n) := by rfl

/-- The Euclidean dual lattice $\Lambda_{\mathrm{SBW}, m}^* = G_m^{-T} \mathbb{Z}^{2^m}$ in
$\mathbb{R}^{2^m}$ at recursion depth $n = m - 1$ (Appendix B, line 611). -/
def sbwDualLattice (n : ℕ) : Set (PhaseIdx n → ℝ) :=
  {u | ∃ z : PhaseIdx n → ℤ, (sbwGeneratorReal n)ᵀ *ᵥ u = fun i ↦ (z i : ℝ)}

/-- Definitional unfolding of `sbwDualLattice`. -/
theorem sbwDualLattice_def (n : ℕ) :
    sbwDualLattice n =
      {u | ∃ z : PhaseIdx n → ℤ, (sbwGeneratorReal n)ᵀ *ᵥ u = fun i ↦ (z i : ℝ)} := by rfl

/-- The Euclidean dual lattice $\Lambda_{\mathrm{BW}, m}^* = B_m^{-\dagger} \mathbb{Z}[i]^{2^{m-1}}$
in $\mathbb{C}^{2^{m-1}}$ at recursion depth $n = m - 1$ (Appendix B, line 609). -/
def barnesWallDualLattice (n : ℕ) : Set (ModeIdx n → ℂ) :=
  {v | ∃ w : ModeIdx n → GaussianInt, (barnesWallComplex n)ᴴ *ᵥ v = fun j ↦ (w j : ℂ)}

/-- Definitional unfolding of `barnesWallDualLattice`. -/
theorem barnesWallDualLattice_def (n : ℕ) :
    barnesWallDualLattice n =
      {v | ∃ w : ModeIdx n → GaussianInt, (barnesWallComplex n)ᴴ *ᵥ v = fun j ↦ (w j : ℂ)} := by rfl

/-- The symplectic dual lattice
$\Lambda_{\mathrm{SBW}, m}^\perp = \Omega_{2^m} \Lambda_{\mathrm{SBW}, m}^*$
in $\mathbb{R}^{2^m}$ at recursion depth $n = m - 1$ (Appendix B, line 611). -/
def sbwSympDualLattice (n : ℕ) : Set (PhaseIdx n → ℝ) :=
  (sympFormReal n).mulVec '' sbwDualLattice n

/-- Definitional unfolding of `sbwSympDualLattice`. -/
theorem sbwSympDualLattice_def (n : ℕ) :
    sbwSympDualLattice n = (sympFormReal n).mulVec '' sbwDualLattice n := by rfl

/-- Standard Euclidean dual lattice characterization of `sbwDualLattice n`:
$u \in \Lambda_{\mathrm{SBW}, m}^* \iff \forall x \in \Lambda_{\mathrm{SBW}, m},\;
x^T u \in \mathbb{Z}$ (Appendix B, line 611). -/
theorem mem_sbwDualLattice_iff (n : ℕ) (u : PhaseIdx n → ℝ) :
    u ∈ sbwDualLattice n ↔ ∀ x ∈ sbwRealLattice n, ∃ k : ℤ, dotProduct x u = (k : ℝ) := by
  constructor
  · rintro ⟨z, hz⟩ _ hw
    rw [sbwRealLattice_def, Set.mem_ofPred_eq] at hw
    rcases hw with ⟨w, rfl⟩
    refine ⟨dotProduct w z, ?_⟩
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, hz]
    simp [dotProduct]
  · intro h
    have hcoord : ∀ i : PhaseIdx n, ∃ k : ℤ, ((sbwGeneratorReal n)ᵀ *ᵥ u) i = (k : ℝ) := by
      intro i
      let e : PhaseIdx n → ℤ := fun j ↦ if j = i then 1 else 0
      have he : sbwGeneratorReal n *ᵥ (fun j ↦ (e j : ℝ)) ∈ sbwRealLattice n := by
        rw [sbwRealLattice_def, Set.mem_ofPred_eq]
        exact ⟨e, rfl⟩
      obtain ⟨k, hk⟩ := h (sbwGeneratorReal n *ᵥ fun j ↦ (e j : ℝ)) he
      refine ⟨k, ?_⟩
      rw [← hk, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      simp [dotProduct, e]
    choose z hz using hcoord
    exact ⟨z, funext hz⟩

/-- Standard Euclidean dual lattice characterization of `barnesWallDualLattice n`:
$v \in \Lambda_{\mathrm{BW}, m}^* \iff \forall x \in \Lambda_{\mathrm{BW}, m},\;
\Re(x^\dagger v) \in \mathbb{Z}$ (Appendix B, line 609). -/
theorem mem_barnesWallDualLattice_iff (n : ℕ) (v : ModeIdx n → ℂ) :
    v ∈ barnesWallDualLattice n ↔
      ∀ x ∈ barnesWallComplexLattice n, ∃ k : ℤ, (complexInner n x v).re = (k : ℝ) := by
  have hinner : ∀ w : ModeIdx n → ℂ,
      complexInner n (barnesWallComplex n *ᵥ w) v =
        complexInner n w ((barnesWallComplex n)ᴴ *ᵥ v) := by
    intro w
    simp only [complexInner_def, mulVec, dotProduct, conjTranspose_apply, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum, Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  constructor
  · rintro ⟨z, hz⟩ _ hw
    rw [barnesWallComplexLattice_def, Set.mem_ofPred_eq] at hw
    rcases hw with ⟨w, rfl⟩
    have hEq := hinner (fun j ↦ (w j : ℂ))
    rw [hz] at hEq
    refine ⟨∑ j : ModeIdx n, ((w j).re * (z j).re + (w j).im * (z j).im), ?_⟩
    change (complexInner n (barnesWallComplex n *ᵥ fun j ↦ (w j : ℂ)) v).re = _
    rw [hEq, complexInner_def, Complex.re_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [GaussianInt.toComplex_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, Int.cast_add, Int.cast_mul]
    ring
  · intro h
    have hre : ∀ j : ModeIdx n, ∃ a : ℤ, (((barnesWallComplex n)ᴴ *ᵥ v) j).re = (a : ℝ) := by
      intro j
      let e : ModeIdx n → GaussianInt := fun i ↦ if i = j then 1 else 0
      have he : barnesWallComplex n *ᵥ (fun i ↦ (e i : ℂ)) ∈ barnesWallComplexLattice n := by
        rw [barnesWallComplexLattice_def, Set.mem_ofPred_eq]
        exact ⟨e, rfl⟩
      obtain ⟨a, ha⟩ := h (barnesWallComplex n *ᵥ fun i ↦ (e i : ℂ)) he
      refine ⟨a, ?_⟩
      rw [← ha, hinner, complexInner_def]
      have hsum : ∑ i : ModeIdx n, conj ((e i : ℂ)) * ((barnesWallComplex n)ᴴ *ᵥ v) i =
          ((barnesWallComplex n)ᴴ *ᵥ v) j := by
        rw [Finset.sum_eq_single j]
        · simp [e]
        · intro i _ hij
          simp [e, hij]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hsum]
    have him : ∀ j : ModeIdx n, ∃ b : ℤ, (((barnesWallComplex n)ᴴ *ᵥ v) j).im = (b : ℝ) := by
      intro j
      let e : ModeIdx n → GaussianInt := fun i ↦ if i = j then gaussianI else 0
      have he : barnesWallComplex n *ᵥ (fun i ↦ (e i : ℂ)) ∈ barnesWallComplexLattice n := by
        rw [barnesWallComplexLattice_def, Set.mem_ofPred_eq]
        exact ⟨e, rfl⟩
      obtain ⟨b, hb⟩ := h (barnesWallComplex n *ᵥ fun i ↦ (e i : ℂ)) he
      refine ⟨b, ?_⟩
      rw [← hb, hinner, complexInner_def]
      have hsum : ∑ i : ModeIdx n, conj ((e i : ℂ)) * ((barnesWallComplex n)ᴴ *ᵥ v) i =
          (-Complex.I) * ((barnesWallComplex n)ᴴ *ᵥ v) j := by
        rw [Finset.sum_eq_single j]
        · simp [e]
        · intro i _ hij
          simp [e, hij]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hsum]
      simp
    choose a ha using hre
    choose b hb using him
    refine ⟨fun j ↦ ⟨a j, b j⟩, funext fun j ↦ ?_⟩
    apply Complex.ext
    · simp [GaussianInt.toComplex_def, ha j]
    · simp [GaussianInt.toComplex_def, hb j]

/-- Standard symplectic dual lattice characterization of `sbwSympDualLattice n`:
$\lambda \in \Lambda_{\mathrm{SBW}, m}^\perp \iff \forall x \in \Lambda_{\mathrm{SBW}, m},\;
x^T \Omega_{2^m} \lambda \in \mathbb{Z}$ (line 152; Appendix B, line 611). -/
theorem mem_sbwSympDualLattice_iff (n : ℕ) (lam : PhaseIdx n → ℝ) :
    lam ∈ sbwSympDualLattice n ↔
      ∀ x ∈ sbwRealLattice n, ∃ k : ℤ, dotProduct x (sympFormReal n *ᵥ lam) = (k : ℝ) := by
  have hmem : lam ∈ sbwSympDualLattice n ↔ (sympFormReal n)ᵀ *ᵥ lam ∈ sbwDualLattice n := by
    rw [sbwSympDualLattice_def]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rwa [mulVec_mulVec, transpose_sympFormReal_mul_self, one_mulVec]
    · intro h
      refine ⟨(sympFormReal n)ᵀ *ᵥ lam, h, ?_⟩
      rw [mulVec_mulVec, sympFormReal_mul_transpose_self, one_mulVec]
  rw [hmem, mem_sbwDualLattice_iff]
  constructor
  · intro h x hx
    obtain ⟨k, hk⟩ := h x hx
    refine ⟨-k, ?_⟩
    have hneg : sympFormReal n *ᵥ lam = -((sympFormReal n)ᵀ *ᵥ lam) := by
      rw [transpose_sympFormReal, neg_mulVec, neg_neg]
    rw [hneg, dotProduct_neg, hk, Int.cast_neg]
  · intro h x hx
    obtain ⟨k, hk⟩ := h x hx
    refine ⟨-k, ?_⟩
    have hneg : (sympFormReal n)ᵀ *ᵥ lam = -(sympFormReal n *ᵥ lam) := by
      rw [transpose_sympFormReal, neg_mulVec]
    rw [hneg, dotProduct_neg, hk, Int.cast_neg]

/-- Symplectic integrality implies the primal lattice is contained in its symplectic dual:
$\Lambda_{\mathrm{SBW}, m} \subseteq \Lambda_{\mathrm{SBW}, m}^\perp$ (Theorem 1 &
Corollary 1). -/
theorem sbwRealLattice_subset_sbwSympDualLattice (n : ℕ) :
    sbwRealLattice n ⊆ sbwSympDualLattice n := by
  intro _ hz₂
  rw [sbwRealLattice_def, Set.mem_ofPred_eq] at hz₂
  rcases hz₂ with ⟨z₂, rfl⟩
  rw [mem_sbwSympDualLattice_iff]
  intro _ hz₁
  rw [sbwRealLattice_def, Set.mem_ofPred_eq] at hz₁
  rcases hz₁ with ⟨z₁, rfl⟩
  refine ⟨dotProduct z₁ (sbwOverlap n *ᵥ z₂), ?_⟩
  rw [mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec, ← Matrix.mul_assoc]
  have hK : (sbwGeneratorReal n)ᵀ * sympFormReal n * sbwGeneratorReal n =
      (sbwOverlap n).map (Int.cast : ℤ → ℝ) := by
    have hGT : (sbwGeneratorReal n)ᵀ =
        (Int.castRingHom ℝ).mapMatrix (sbwGenerator n)ᵀ := by
      ext i j
      simp [sbwGeneratorReal_def]
    rw [hGT, sympFormReal_eq_cast, sbwGeneratorReal_eq_cast,
      ← map_mul ((Int.castRingHom ℝ).mapMatrix),
      ← map_mul ((Int.castRingHom ℝ).mapMatrix), ← sbwOverlap_def]
    rfl
  rw [hK, ← dotProduct_mulVec]
  have hmap : ((sbwOverlap n).map (Int.cast : ℤ → ℝ) *ᵥ fun i ↦ (z₂ i : ℝ)) =
      fun i ↦ ((sbwOverlap n *ᵥ z₂) i : ℝ) := by
    ext i
    simp [mulVec, dotProduct]
  rw [hmap]
  simp [dotProduct]

end Papers.arxiv_2608_00601
