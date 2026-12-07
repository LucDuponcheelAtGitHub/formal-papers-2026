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

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2608_00601.Defs

/-!
# Unimodular Lattice Equivalence Over the Gaussian Integers

This module formalizes Appendix A (`sbw_gkp_arxiv_merged.tex`, Supplemental Material) of
`arXiv:2608.00601v1`, proving that the real recursive symplectic Barnes-Wall generator $G_m$ over
$\mathbb{Z}$ generates the same lattice under the bijective complex coordinate map
$\Phi : \mathbb{R}^{2^m} \to \mathbb{C}^{2^{m-1}}$ as the classical Barnes-Wall generator $B_m$
over the Gaussian integers $\mathbb{Z}[i]$ (`GaussianInt`):

1. **Complex Coordinate Isometry $\Phi$ and Integer Restriction (line 548)**:
   - $\Phi(\mathbf{x})_j = q_j + i p_j$ bundled as the $\mathbb{R}$-linear equivalence
     `phiLinearEquiv` between `PhaseIdx n → ℝ` and `ModeIdx n → ℂ`, together with its additive
     equivalence restriction `phiIntEquiv` between `PhaseIdx n → ℤ` and `ModeIdx n → GaussianInt`
     establishing $\Phi(\mathbb{Z}^{2^m}) = \mathbb{Z}[i]^{2^{m-1}}$.
   - Real inner-product and Euclidean norm preservation:
     $\mathbf{x}^T \mathbf{y} = \Re[\Phi(\mathbf{x})^\dagger \Phi(\mathbf{y})]$ and
     $\|\Phi(\mathbf{x})\|_{\mathbb{C}}^2 = \|\mathbf{x}\|_{\mathbb{R}}^2$.
2. **Symplectic Structure Preservation (Lemma 1)**:
   - For all $\mathbf{x}, \mathbf{y} \in \mathbb{R}^{2^m}$,
     $\mathbf{x}^T \Omega_{2^m} \mathbf{y} = \Im[\Phi(\mathbf{x})^\dagger \Phi(\mathbf{y})]$.
   - Intertwining identities $\Phi(\Omega_{2^m} \mathbf{x}) = -i \Phi(\mathbf{x})$ and
     $\Phi(R_m \mathbf{x}) = (1 - i) \Phi(\mathbf{x})$.
3. **Complexified Generator $\mathcal{G}_m$, Barnes-Wall Generator $B_m$, and Exact Lattice
   Equality (Theorem 3)**:
   - Recursive generators $\mathcal{G}_{m+1} = \begin{pmatrix} \mathcal{G}_m & 0 \\
     \mathcal{G}_m & (1 - i) \mathcal{G}_m \end{pmatrix}$ and
     $B_{m+1} = \begin{pmatrix} B_m & 0 \\ B_m & (1 + i) B_m \end{pmatrix}$ over `GaussianInt`,
     intertwined with $G_m$ via $\Phi(G_m \mathbf{x}) = \mathcal{G}_m \Phi(\mathbf{x})$.
   - Recursive block-diagonal unimodular matrix $U_{m+1} = \mathrm{diag}(U_m, -i U_m)$ over
     `GaussianInt` satisfying $\mathcal{G}_m = B_m U_m$,
     $\det(U_{m+1}) = (-i)^{2^{m-1}} (\det U_m)^2$, and `IsUnit (sbwToBWUnimodular n)`.
   - Exact lattice equality $\Lambda_{\mathrm{SBW}} = \Lambda_{\mathrm{BW}}$ over $\mathbb{Z}[i]$
     and under $\Phi : \mathbb{R}^{2^m} \to \mathbb{C}^{2^{m-1}}$.

## Main declarations

- `Papers.arxiv_2608_00601.phiMap`, `Papers.arxiv_2608_00601.phiInv`,
  `Papers.arxiv_2608_00601.phiLinearEquiv`, `Papers.arxiv_2608_00601.phiIntEquiv`,
  `Papers.arxiv_2608_00601.complexInner`, `Papers.arxiv_2608_00601.realNormSq`,
  `Papers.arxiv_2608_00601.complexNormSq`,
  `Papers.arxiv_2608_00601.dotProduct_eq_re_complexInner`,
  `Papers.arxiv_2608_00601.complexNormSq_phiMap_eq_realNormSq`: coordinate map $\Phi$ and its
  isometric properties.
- `Papers.arxiv_2608_00601.dotProduct_sympFormReal_eq_im_complexInner`,
  `Papers.arxiv_2608_00601.phiMap_sympFormReal_mulVec`,
  `Papers.arxiv_2608_00601.phiMap_sympRotationReal_mulVec`: Lemma 1.
- `Papers.arxiv_2608_00601.complexSBWGenerator`, `Papers.arxiv_2608_00601.barnesWallGenerator`,
  `Papers.arxiv_2608_00601.sbwToBWUnimodular`,
  `Papers.arxiv_2608_00601.phiInt_sbwGenerator_mulVec`,
  `Papers.arxiv_2608_00601.phiMap_sbwGeneratorReal_mulVec`,
  `Papers.arxiv_2608_00601.complexSBWGenerator_eq_barnesWall_mul_unimodular`,
  `Papers.arxiv_2608_00601.det_sbwToBWUnimodular_succ`,
  `Papers.arxiv_2608_00601.isUnit_det_sbwToBWUnimodular`,
  `Papers.arxiv_2608_00601.isUnit_sbwToBWUnimodular`,
  `Papers.arxiv_2608_00601.complexSBWLattice_eq_barnesWallLattice`,
  `Papers.arxiv_2608_00601.image_phiIntEquiv_sbwIntLattice_eq_barnesWallLattice`,
  `Papers.arxiv_2608_00601.image_phiMap_sbwRealLattice_eq_barnesWallComplexLattice`,
  `Papers.arxiv_2608_00601.exists_gl_complexSBWGenerator_eq`:
  Theorem 3.

## Source correspondence

Corresponds to `sbw_gkp_arxiv_merged.tex` (`arXiv:2608.00601v1`),
Supplemental Material Appendix A (lines 543–603):
- Coordinate bijection $\Phi : \mathbb{R}^{2^m} \to \mathbb{C}^{2^{m-1}}$ and
  $\Phi(\mathbb{Z}^{2^m}) = \mathbb{Z}[i]^{2^{m-1}}$ (line 548):
  `phiMap`, `phiInv`, `phiLinearEquiv`, `phiIntEquiv`, `phiMap_apply`, `phiMap_intCast`.
- Lemma 1 (lines 550–569):
  `dotProduct_sympFormReal_eq_im_complexInner`, `phiMap_sympFormReal_mulVec`,
  `phiMap_sympRotationReal_mulVec`.
- Complexified recursion over $\mathbb{Z}[i]$ (Eqs. (S3)–(S4), lines 571–579):
  `complexSBWGenerator`, `barnesWallGenerator`, `phiInt_sbwGenerator_mulVec`,
  `phiMap_sbwGeneratorReal_mulVec`.
- Theorem 3 (lines 581–603):
  `sbwToBWUnimodular`, `complexSBWGenerator_eq_barnesWall_mul_unimodular`,
  `det_sbwToBWUnimodular_succ`, `isUnit_det_sbwToBWUnimodular`, `isUnit_sbwToBWUnimodular`,
  `exists_gl_complexSBWGenerator_eq`, `complexSBWLattice_eq_barnesWallLattice`,
  `image_phiIntEquiv_sbwIntLattice_eq_barnesWallLattice`,
  `image_phiMap_sbwRealLattice_eq_barnesWallComplexLattice`,
  `complexNormSq_phiMap_eq_realNormSq`.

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

/-! ## 1. Bijective Coordinate Transformation $\Phi : \mathbb{R}^{2^m} \to \mathbb{C}^{2^{m-1}}$ -/

/-- The coordinate transformation $\Phi : \mathbb{R}^{2^m} \to \mathbb{C}^{2^{m-1}}$ mapping
interleaved phase-space quadratures $(q_j, p_j)$ to $q_j + i p_j$ at recursion depth $n = m - 1$
(Appendix A, line 548). -/
def phiMap : (n : ℕ) → (PhaseIdx n → ℝ) → (ModeIdx n → ℂ)
  | 0 => fun x _ ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  | n + 1 => fun x ↦ Sum.elim (phiMap n (x ∘ Sum.inl)) (phiMap n (x ∘ Sum.inr))

/-- Inverse coordinate transformation $\Phi^{-1} : \mathbb{C}^{2^{m-1}} \to \mathbb{R}^{2^m}$
extracting real and imaginary quadratures $(q_j, p_j) = (\Re z_j, \Im z_j)$. -/
def phiInv : (n : ℕ) → (ModeIdx n → ℂ) → (PhaseIdx n → ℝ)
  | 0 => fun z i ↦ if i = 0 then (z ()).re else (z ()).im
  | n + 1 => fun z ↦ Sum.elim (phiInv n (z ∘ Sum.inl)) (phiInv n (z ∘ Sum.inr))

/-- Action of `phiMap (n + 1)` on a block vector `Sum.elim x₁ x₂`. -/
@[simp]
theorem phiMap_succ_elim (n : ℕ) (x₁ x₂ : PhaseIdx n → ℝ) :
    phiMap (n + 1) (Sum.elim x₁ x₂) = Sum.elim (phiMap n x₁) (phiMap n x₂) := by rfl

/-- Action of `phiInv (n + 1)` on a block vector `Sum.elim z₁ z₂`. -/
@[simp]
theorem phiInv_succ_elim (n : ℕ) (z₁ z₂ : ModeIdx n → ℂ) :
    phiInv (n + 1) (Sum.elim z₁ z₂) = Sum.elim (phiInv n z₁) (phiInv n z₂) := by rfl

/-- Base-depth action of `phiInv 0`. -/
theorem phiInv_zero (z : ModeIdx 0 → ℂ) (i : PhaseIdx 0) :
    phiInv 0 z i = if i = 0 then (z ()).re else (z ()).im := by rfl

/-- Block decomposition of `phiInv (n + 1)`. -/
theorem phiInv_succ (n : ℕ) (z : ModeIdx (n + 1) → ℂ) :
    phiInv (n + 1) z = Sum.elim (phiInv n (z ∘ Sum.inl)) (phiInv n (z ∘ Sum.inr)) := by rfl

/-- Mode-wise coordinate formula $\Phi(\mathbf{x})_j = q_j + i p_j$ in terms of `phaseModeEquiv`
(Appendix A, line 548). -/
theorem phiMap_apply (n : ℕ) (x : PhaseIdx n → ℝ) (j : ModeIdx n) :
    phiMap n x j =
      (x ((phaseModeEquiv n).symm (j, 0)) : ℂ) +
        (x ((phaseModeEquiv n).symm (j, 1)) : ℂ) * Complex.I := by
  induction n with
  | zero =>
    rw [phaseModeEquiv_zero_symm, phaseModeEquiv_zero_symm]
    rfl
  | succ n ih =>
    rcases j with j | j
    · rw [phaseModeEquiv_succ_symm_inl, phaseModeEquiv_succ_symm_inl]
      exact ih (x ∘ Sum.inl) j
    · rw [phaseModeEquiv_succ_symm_inr, phaseModeEquiv_succ_symm_inr]
      exact ih (x ∘ Sum.inr) j

/-- Left inverse identity $\Phi^{-1}(\Phi(\mathbf{x})) = \mathbf{x}$. -/
@[simp]
theorem phiInv_phiMap (n : ℕ) (x : PhaseIdx n → ℝ) :
    phiInv n (phiMap n x) = x := by
  induction n with
  | zero =>
    funext i
    fin_cases i <;> simp [phiInv, phiMap]
  | succ n ih =>
    funext i
    rcases i with i | i
    · exact congrFun (ih (x ∘ Sum.inl)) i
    · exact congrFun (ih (x ∘ Sum.inr)) i

/-- Right inverse identity $\Phi(\Phi^{-1}(\mathbf{z})) = \mathbf{z}$. -/
@[simp]
theorem phiMap_phiInv (n : ℕ) (z : ModeIdx n → ℂ) :
    phiMap n (phiInv n z) = z := by
  induction n with
  | zero =>
    funext ⟨⟩
    simp [phiMap, phiInv, Complex.re_add_im]
  | succ n ih =>
    funext j
    rcases j with j | j
    · exact congrFun (ih (z ∘ Sum.inl)) j
    · exact congrFun (ih (z ∘ Sum.inr)) j

/-- Additivity of $\Phi$: $\Phi(\mathbf{x} + \mathbf{y}) = \Phi(\mathbf{x}) + \Phi(\mathbf{y})$. -/
theorem phiMap_add (n : ℕ) (x y : PhaseIdx n → ℝ) :
    phiMap n (x + y) = phiMap n x + phiMap n y := by
  funext j
  simp only [phiMap_apply, Pi.add_apply, Complex.ofReal_add]
  ring

/-- Real scalar homogeneity of $\Phi$: $\Phi(c \mathbf{x}) = c \Phi(\mathbf{x})$ for
$c \in \mathbb{R}$. -/
theorem phiMap_smul (n : ℕ) (c : ℝ) (x : PhaseIdx n → ℝ) :
    phiMap n (c • x) = (c : ℂ) • phiMap n x := by
  funext j
  simp only [phiMap_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- The coordinate transformation $\Phi : \mathbb{R}^{2^m} \simeq_{\mathbb{R}} \mathbb{C}^{2^{m-1}}$
bundled as an $\mathbb{R}$-linear equivalence. -/
def phiLinearEquiv (n : ℕ) : (PhaseIdx n → ℝ) ≃ₗ[ℝ] (ModeIdx n → ℂ) where
  toFun := phiMap n
  invFun := phiInv n
  map_add' := phiMap_add n
  map_smul' c x := by
    funext j
    exact congrFun (phiMap_smul n c x) j
  left_inv := phiInv_phiMap n
  right_inv := phiMap_phiInv n

/-- Forward application of `phiLinearEquiv` is `phiMap`. -/
@[simp]
theorem phiLinearEquiv_apply (n : ℕ) (x : PhaseIdx n → ℝ) :
    phiLinearEquiv n x = phiMap n x := by rfl

/-- Inverse application of `phiLinearEquiv` is `phiInv`. -/
@[simp]
theorem phiLinearEquiv_symm_apply (n : ℕ) (z : ModeIdx n → ℂ) :
    (phiLinearEquiv n).symm z = phiInv n z := by rfl

/-- Integer coordinate restriction $\Phi_{\mathbb{Z}} : \mathbb{Z}^{2^m} \to
\mathbb{Z}[i]^{2^{m-1}}$ mapping $(q_j, p_j) \in \mathbb{Z}^2$ to $q_j + i p_j \in \mathbb{Z}[i]$
(Appendix A, line 548). -/
def phiInt : (n : ℕ) → (PhaseIdx n → ℤ) → (ModeIdx n → GaussianInt)
  | 0 => fun z _ ↦ ⟨z 0, z 1⟩
  | n + 1 => fun z ↦ Sum.elim (phiInt n (z ∘ Sum.inl)) (phiInt n (z ∘ Sum.inr))

/-- Inverse integer coordinate map $\Phi_{\mathbb{Z}}^{-1} : \mathbb{Z}[i]^{2^{m-1}} \to
\mathbb{Z}^{2^m}$. -/
def phiIntInv : (n : ℕ) → (ModeIdx n → GaussianInt) → (PhaseIdx n → ℤ)
  | 0 => fun w i ↦ if i = 0 then (w ()).re else (w ()).im
  | n + 1 => fun w ↦ Sum.elim (phiIntInv n (w ∘ Sum.inl)) (phiIntInv n (w ∘ Sum.inr))

/-- Action of `phiInt (n + 1)` on a block vector `Sum.elim z₁ z₂`. -/
@[simp]
theorem phiInt_succ_elim (n : ℕ) (z₁ z₂ : PhaseIdx n → ℤ) :
    phiInt (n + 1) (Sum.elim z₁ z₂) = Sum.elim (phiInt n z₁) (phiInt n z₂) := by rfl

/-- Action of `phiIntInv (n + 1)` on a block vector `Sum.elim w₁ w₂`. -/
@[simp]
theorem phiIntInv_succ_elim (n : ℕ) (w₁ w₂ : ModeIdx n → GaussianInt) :
    phiIntInv (n + 1) (Sum.elim w₁ w₂) = Sum.elim (phiIntInv n w₁) (phiIntInv n w₂) := by rfl

/-- Left inverse identity $\Phi_{\mathbb{Z}}^{-1}(\Phi_{\mathbb{Z}}(z)) = z$. -/
@[simp]
theorem phiIntInv_phiInt (n : ℕ) (z : PhaseIdx n → ℤ) :
    phiIntInv n (phiInt n z) = z := by
  induction n with
  | zero =>
    funext i
    fin_cases i <;> rfl
  | succ n ih =>
    funext i
    rcases i with i | i
    · exact congrFun (ih (z ∘ Sum.inl)) i
    · exact congrFun (ih (z ∘ Sum.inr)) i

/-- Right inverse identity $\Phi_{\mathbb{Z}}(\Phi_{\mathbb{Z}}^{-1}(w)) = w$. -/
@[simp]
theorem phiInt_phiIntInv (n : ℕ) (w : ModeIdx n → GaussianInt) :
    phiInt n (phiIntInv n w) = w := by
  induction n with
  | zero =>
    funext ⟨⟩
    ext <;> rfl
  | succ n ih =>
    funext j
    rcases j with j | j
    · exact congrFun (ih (w ∘ Sum.inl)) j
    · exact congrFun (ih (w ∘ Sum.inr)) j

/-- Additivity of $\Phi_{\mathbb{Z}}$. -/
theorem phiInt_add (n : ℕ) (z₁ z₂ : PhaseIdx n → ℤ) :
    phiInt n (z₁ + z₂) = phiInt n z₁ + phiInt n z₂ := by
  induction n with
  | zero =>
    funext ⟨⟩
    rfl
  | succ n ih =>
    funext j
    rcases j with j | j
    · exact congrFun (ih (z₁ ∘ Sum.inl) (z₂ ∘ Sum.inl)) j
    · exact congrFun (ih (z₁ ∘ Sum.inr) (z₂ ∘ Sum.inr)) j

/-- The integer restriction $\Phi_{\mathbb{Z}} : \mathbb{Z}^{2^m} \simeq_{+}
\mathbb{Z}[i]^{2^{m-1}}$ bundled as an additive equivalence (Appendix A, line 548). -/
def phiIntEquiv (n : ℕ) : (PhaseIdx n → ℤ) ≃+ (ModeIdx n → GaussianInt) where
  toFun := phiInt n
  invFun := phiIntInv n
  left_inv := phiIntInv_phiInt n
  right_inv := phiInt_phiIntInv n
  map_add' := phiInt_add n

/-- Forward application of `phiIntEquiv` is `phiInt`. -/
@[simp]
theorem phiIntEquiv_apply (n : ℕ) (z : PhaseIdx n → ℤ) :
    phiIntEquiv n z = phiInt n z := by rfl

/-- Inverse application of `phiIntEquiv` is `phiIntInv`. -/
@[simp]
theorem phiIntEquiv_symm_apply (n : ℕ) (w : ModeIdx n → GaussianInt) :
    (phiIntEquiv n).symm w = phiIntInv n w := by rfl

/-- Compatibility of $\Phi$ with the embeddings $\mathbb{Z} \hookrightarrow \mathbb{R}$ and
$\mathbb{Z}[i] \hookrightarrow \mathbb{C}$:
$\Phi(z)_j = (\Phi_{\mathbb{Z}}(z)_j : \mathbb{C})$ (Appendix A, line 548). -/
theorem phiMap_intCast (n : ℕ) (z : PhaseIdx n → ℤ) :
    phiMap n (fun i ↦ (z i : ℝ)) = fun j ↦ (phiInt n z j : ℂ) := by
  induction n with
  | zero =>
    funext ⟨⟩
    simp [phiMap, phiInt, GaussianInt.toComplex_def]
  | succ n ih =>
    funext j
    rcases j with j | j
    · exact congrFun (ih (z ∘ Sum.inl)) j
    · exact congrFun (ih (z ∘ Sum.inr)) j

/-! ## 2. Lemma 1: Symplectic Structure Preservation and Isometry of $\Phi$ -/

/-- Standard Hermitian inner product
$\mathbf{u}^\dagger \mathbf{v} = \sum_{j=1}^N \overline{u_j} v_j$
on $\mathbb{C}^{2^{m-1}}$ (Appendix A, Lemma 1, line 553). -/
def complexInner (n : ℕ) (u v : ModeIdx n → ℂ) : ℂ :=
  ∑ j : ModeIdx n, conj (u j) * v j

/-- Definitional unfolding of `complexInner`. -/
theorem complexInner_def (n : ℕ) (u v : ModeIdx n → ℂ) :
    complexInner n u v = ∑ j : ModeIdx n, conj (u j) * v j := by rfl

/-- Block decomposition of `complexInner (n + 1)`. -/
theorem complexInner_succ (n : ℕ) (u v : ModeIdx (n + 1) → ℂ) :
    complexInner (n + 1) u v =
      complexInner n (u ∘ Sum.inl) (v ∘ Sum.inl) +
        complexInner n (u ∘ Sum.inr) (v ∘ Sum.inr) := by
  simp [complexInner_def, Fintype.sum_sum_type]

/-- Squared Euclidean norm $\|\mathbf{x}\|_{\mathbb{R}}^2 = \sum_i x_i^2$ on $\mathbb{R}^{2^m}$. -/
def realNormSq (n : ℕ) (x : PhaseIdx n → ℝ) : ℝ :=
  ∑ i : PhaseIdx n, x i ^ 2

/-- Definitional unfolding of `realNormSq`. -/
theorem realNormSq_def (n : ℕ) (x : PhaseIdx n → ℝ) :
    realNormSq n x = ∑ i : PhaseIdx n, x i ^ 2 := by rfl

/-- Squared Euclidean norm $\|\mathbf{u}\|_{\mathbb{C}}^2 = \sum_j |u_j|^2$ on
$\mathbb{C}^{2^{m-1}}$. -/
def complexNormSq (n : ℕ) (u : ModeIdx n → ℂ) : ℝ :=
  ∑ j : ModeIdx n, Complex.normSq (u j)

/-- Definitional unfolding of `complexNormSq`. -/
theorem complexNormSq_def (n : ℕ) (u : ModeIdx n → ℂ) :
    complexNormSq n u = ∑ j : ModeIdx n, Complex.normSq (u j) := by rfl

/-- Block recursion for `sympFormReal (n + 1)`. -/
theorem sympFormReal_succ (n : ℕ) :
    sympFormReal (n + 1) = Matrix.fromBlocks (sympFormReal n) 0 0 (sympFormReal n) := by
  ext (i | i) (j | j) <;> simp [sympFormReal_def, sympForm_succ]

/-- **Lemma 1 (Symplectic Structure Preservation, Eq. (S1),
line 553)**: the map $\Phi$ intertwines the symplectic form $\Omega_{2^m}$ with the imaginary part
of the Hermitian inner product:
$$\mathbf{x}^T \Omega_{2^m} \mathbf{y} =
  \Im\left[\Phi(\mathbf{x})^\dagger \Phi(\mathbf{y})\right].$$ -/
theorem dotProduct_sympFormReal_eq_im_complexInner (n : ℕ) (x y : PhaseIdx n → ℝ) :
    dotProduct x (sympFormReal n *ᵥ y) =
      (complexInner n (phiMap n x) (phiMap n y)).im := by
  induction n with
  | zero =>
    simp only [dotProduct, sympFormReal_def, sympForm_zero, sympForm2_def, mulVec,
      Fin.sum_univ_two, Fin.isValue, Matrix.map_apply, Matrix.of_apply, complexInner,
      Fintype.sum_unique, phiMap]
    simp [Complex.add_im, Complex.mul_im]
  | succ n ih =>
    have hmul : sympFormReal (n + 1) *ᵥ y =
        Sum.elim (sympFormReal n *ᵥ (y ∘ Sum.inl)) (sympFormReal n *ᵥ (y ∘ Sum.inr)) := by
      conv_lhs => rw [← sum_elim_comp_inl_inr y, sympFormReal_succ, fromBlocks_mulVec]
      simp
    have hdot : dotProduct x (sympFormReal (n + 1) *ᵥ y) =
        dotProduct (x ∘ Sum.inl) (sympFormReal n *ᵥ (y ∘ Sum.inl)) +
          dotProduct (x ∘ Sum.inr) (sympFormReal n *ᵥ (y ∘ Sum.inr)) := by
      rw [hmul]
      simp [dotProduct, Fintype.sum_sum_type]
    have him : (complexInner (n + 1) (phiMap (n + 1) x) (phiMap (n + 1) y)).im =
        (complexInner n (phiMap n (x ∘ Sum.inl)) (phiMap n (y ∘ Sum.inl))).im +
          (complexInner n (phiMap n (x ∘ Sum.inr)) (phiMap n (y ∘ Sum.inr))).im := by
      rw [complexInner_succ, Complex.add_im]
      rfl
    rw [hdot, him, ih (x ∘ Sum.inl) (y ∘ Sum.inl), ih (x ∘ Sum.inr) (y ∘ Sum.inr)]

/-- Real inner product preservation under $\Phi$:
$$\mathbf{x}^T \mathbf{y} = \Re\left[\Phi(\mathbf{x})^\dagger \Phi(\mathbf{y})\right].$$ -/
theorem dotProduct_eq_re_complexInner (n : ℕ) (x y : PhaseIdx n → ℝ) :
    dotProduct x y = (complexInner n (phiMap n x) (phiMap n y)).re := by
  induction n with
  | zero =>
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, complexInner, Fintype.sum_unique, phiMap]
    simp [Complex.add_re, Complex.mul_re]
  | succ n ih =>
    have hdot : dotProduct x y =
        dotProduct (x ∘ Sum.inl) (y ∘ Sum.inl) + dotProduct (x ∘ Sum.inr) (y ∘ Sum.inr) := by
      simp [dotProduct, Fintype.sum_sum_type]
    have hre : (complexInner (n + 1) (phiMap (n + 1) x) (phiMap (n + 1) y)).re =
        (complexInner n (phiMap n (x ∘ Sum.inl)) (phiMap n (y ∘ Sum.inl))).re +
          (complexInner n (phiMap n (x ∘ Sum.inr)) (phiMap n (y ∘ Sum.inr))).re := by
      rw [complexInner_succ, Complex.add_re]
      rfl
    rw [hdot, hre, ih (x ∘ Sum.inl) (y ∘ Sum.inl), ih (x ∘ Sum.inr) (y ∘ Sum.inr)]

/-- **Isometry of $\Phi$ (Theorem 3 proof, line 602)**:
$\|\Phi(\mathbf{x})\|_{\mathbb{C}}^2 = \|\mathbf{x}\|_{\mathbb{R}}^2$ for all
$\mathbf{x} \in \mathbb{R}^{2^m}$. -/
@[simp]
theorem complexNormSq_phiMap_eq_realNormSq (n : ℕ) (x : PhaseIdx n → ℝ) :
    complexNormSq n (phiMap n x) = realNormSq n x := by
  induction n with
  | zero =>
    simp only [complexNormSq, Fintype.sum_unique, phiMap, realNormSq,
      Fin.sum_univ_two, Fin.isValue, Complex.normSq_apply]
    simp
    ring
  | succ n ih =>
    simp only [complexNormSq, realNormSq, Fintype.sum_sum_type]
    have ih₁ := ih (x ∘ Sum.inl)
    have ih₂ := ih (x ∘ Sum.inr)
    simp only [complexNormSq, realNormSq] at ih₁ ih₂
    exact congrArg₂ (· + ·) ih₁ ih₂

/-- **Isometry of $\Phi^{-1}$**:
$\|\Phi^{-1}(\mathbf{u})\|_{\mathbb{R}}^2 = \|\mathbf{u}\|_{\mathbb{C}}^2$ for all
$\mathbf{u} \in \mathbb{C}^{2^{m-1}}$. -/
@[simp]
theorem realNormSq_phiInv_eq_complexNormSq (n : ℕ) (u : ModeIdx n → ℂ) :
    realNormSq n (phiInv n u) = complexNormSq n u := by
  rw [← complexNormSq_phiMap_eq_realNormSq n (phiInv n u), phiMap_phiInv]

/-- **Lemma 1 (Complex Multiplication Intertwining, line 555)**:
$\Phi(\Omega_{2^m} \mathbf{x}) = -i \Phi(\mathbf{x})$ for all $\mathbf{x} \in \mathbb{R}^{2^m}$. -/
@[simp]
theorem phiMap_sympFormReal_mulVec (n : ℕ) (x : PhaseIdx n → ℝ) :
    phiMap n (sympFormReal n *ᵥ x) = (-Complex.I) • phiMap n x := by
  induction n with
  | zero =>
    funext ⟨⟩
    simp only [phiMap, sympFormReal_def, sympForm_zero, sympForm2_def, mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.map_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    simp
    ring_nf
    simp [Complex.I_sq]
  | succ n ih =>
    conv_lhs => rw [← sum_elim_comp_inl_inr x, sympFormReal_succ, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
      phiMap_succ_elim, ih (x ∘ Sum.inl), ih (x ∘ Sum.inr)]
    funext j
    rcases j with j | j <;> rfl

/-- Rotation intertwining (Appendix A, line 569): the scaled rotation $R_m = I_{2^m} + \Omega_{2^m}$
maps under $\Phi$ to scalar multiplication by $\phi = 1 - i$:
$$\Phi(R_m \mathbf{x}) = (1 - i) \Phi(\mathbf{x}).$$ -/
@[simp]
theorem phiMap_sympRotationReal_mulVec (n : ℕ) (x : PhaseIdx n → ℝ) :
    phiMap n (sympRotationReal n *ᵥ x) = (1 - Complex.I) • phiMap n x := by
  have hrot : sympRotationReal n = 1 + sympFormReal n := by
    rw [sympRotationReal_eq_cast, sympRotation_def, map_add, map_one, ← sympFormReal_eq_cast]
  rw [hrot, add_mulVec, one_mulVec, phiMap_add, phiMap_sympFormReal_mulVec]
  funext j
  simp [Pi.add_apply, Pi.smul_apply, sub_mul]
  ring

/-! ## 3. Complexified Generator $\mathcal{G}_m$, Barnes-Wall Generator $B_m$, and Theorem 3 -/

/-- The Gaussian integer unit $i = \langle 0, 1 \rangle \in \mathbb{Z}[i]$. -/
def gaussianI : GaussianInt :=
  ⟨0, 1⟩

/-- The Gaussian integer $\phi = 1 - i = \langle 1, -1 \rangle \in \mathbb{Z}[i]$
(Appendix A, line 569). -/
def oneSubGaussianI : GaussianInt :=
  ⟨1, -1⟩

/-- The Gaussian integer $1 + i = \langle 1, 1 \rangle \in \mathbb{Z}[i]$
(Appendix A, line 578). -/
def oneAddGaussianI : GaussianInt :=
  ⟨1, 1⟩

/-- Definitional unfolding of `gaussianI`. -/
theorem gaussianI_def : gaussianI = ⟨0, 1⟩ := by rfl

/-- Definitional unfolding of `oneSubGaussianI`. -/
theorem oneSubGaussianI_def : oneSubGaussianI = ⟨1, -1⟩ := by rfl

/-- Definitional unfolding of `oneAddGaussianI`. -/
theorem oneAddGaussianI_def : oneAddGaussianI = ⟨1, 1⟩ := by rfl

/-- Complex coercion of `gaussianI` is `Complex.I`. -/
@[simp]
theorem toComplex_gaussianI : (gaussianI : ℂ) = Complex.I := by
  simp [gaussianI, GaussianInt.toComplex_def]

/-- Complex coercion of `oneSubGaussianI` is `1 - Complex.I`. -/
@[simp]
theorem toComplex_oneSubGaussianI : (oneSubGaussianI : ℂ) = 1 - Complex.I := by
  simp [oneSubGaussianI, GaussianInt.toComplex_def, sub_eq_add_neg]

/-- Complex coercion of `oneAddGaussianI` is `1 + Complex.I`. -/
@[simp]
theorem toComplex_oneAddGaussianI : (oneAddGaussianI : ℂ) = 1 + Complex.I := by
  simp [oneAddGaussianI, GaussianInt.toComplex_def]

/-- Exact Gaussian-integer identity $1 - i = (-i)(1 + i)$ (Theorem 3 proof, line 596). -/
theorem oneSubGaussianI_eq_neg_gaussianI_mul_oneAddGaussianI :
    oneSubGaussianI = -gaussianI * oneAddGaussianI := by
  decide

/-- Commuted Gaussian-integer identity $(1 + i)(-i) = 1 - i$. -/
theorem oneAddGaussianI_mul_neg_gaussianI :
    oneAddGaussianI * -gaussianI = oneSubGaussianI := by
  decide

/-- The Gaussian integer $-i$ has inverse $i$: $(-i) \cdot i = 1$. -/
theorem neg_gaussianI_mul_gaussianI : -gaussianI * gaussianI = 1 := by
  decide

/-- Right inverse identity $i \cdot (-i) = 1$ in `GaussianInt`. -/
theorem gaussianI_mul_neg_gaussianI : gaussianI * -gaussianI = 1 := by
  decide

/-- $-i$ is a unit in `GaussianInt` (Theorem 3 proof, line 596). -/
theorem isUnit_neg_gaussianI : IsUnit (-gaussianI) :=
  isUnit_iff_exists_inv.mpr ⟨gaussianI, neg_gaussianI_mul_gaussianI⟩

/-- Integer action of $\Omega_{2^m}$ under $\Phi_{\mathbb{Z}}$:
$\Phi_{\mathbb{Z}}(\Omega_{2^m} z) = (-i) \Phi_{\mathbb{Z}}(z)$. -/
@[simp]
theorem phiInt_sympForm_mulVec (n : ℕ) (z : PhaseIdx n → ℤ) :
    phiInt n (sympForm n *ᵥ z) = (-gaussianI) • phiInt n z := by
  induction n with
  | zero =>
    funext ⟨⟩
    ext <;> simp [phiInt, sympForm_zero, sympForm2_def, mulVec, dotProduct,
      Fin.sum_univ_two, gaussianI]
  | succ n ih =>
    conv_lhs => rw [← sum_elim_comp_inl_inr z, sympForm_succ, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
      phiInt_succ_elim, ih (z ∘ Sum.inl), ih (z ∘ Sum.inr)]
    funext j
    rcases j with j | j <;> rfl

/-- Integer action of $R_m = I_{2^m} + \Omega_{2^m}$ under $\Phi_{\mathbb{Z}}$:
$\Phi_{\mathbb{Z}}(R_m z) = (1 - i) \Phi_{\mathbb{Z}}(z)$ (Appendix A, line 569). -/
@[simp]
theorem phiInt_sympRotation_mulVec (n : ℕ) (z : PhaseIdx n → ℤ) :
    phiInt n (sympRotation n *ᵥ z) = oneSubGaussianI • phiInt n z := by
  rw [sympRotation_def, add_mulVec, one_mulVec, phiInt_add, phiInt_sympForm_mulVec]
  funext j
  change phiInt n z j + -gaussianI * phiInt n z j = oneSubGaussianI * phiInt n z j
  have h1 : (1 + -gaussianI : GaussianInt) = oneSubGaussianI := by decide
  rw [← h1, add_mul, one_mul]

/-- The complexified symplectic Barnes-Wall generator matrix $\mathcal{G}_m$ over $\mathbb{Z}[i]$
at recursion depth $n = m - 1$ (Appendix A, Eq. (S3), line 573):
$$\mathcal{G}_1 = 1, \quad \mathcal{G}_{m+1} = \begin{pmatrix} \mathcal{G}_m & 0 \\
\mathcal{G}_m & (1 - i) \mathcal{G}_m \end{pmatrix}.$$ -/
def complexSBWGenerator : (n : ℕ) → Matrix (ModeIdx n) (ModeIdx n) GaussianInt
  | 0 => 1
  | n + 1 =>
    Matrix.fromBlocks (complexSBWGenerator n) 0
      (complexSBWGenerator n) (oneSubGaussianI • complexSBWGenerator n)

/-- Base case $\mathcal{G}_1 = 1$ at depth `0` ($m = 1$). -/
@[simp]
theorem complexSBWGenerator_zero : complexSBWGenerator 0 = 1 := by rfl

/-- Recursive block step for $\mathcal{G}_{m+1}$ (Appendix A, Eq. (S3), line 573). -/
theorem complexSBWGenerator_succ (n : ℕ) :
    complexSBWGenerator (n + 1) =
      Matrix.fromBlocks (complexSBWGenerator n) 0
        (complexSBWGenerator n) (oneSubGaussianI • complexSBWGenerator n) := by rfl

/-- The classical Barnes-Wall generator matrix $B_m$ over $\mathbb{Z}[i]$ at recursion depth
$n = m - 1$ (Appendix A, Eq. (S4), line 578):
$$B_1 = 1, \quad B_{m+1} = \begin{pmatrix} B_m & 0 \\ B_m & (1 + i) B_m \end{pmatrix}.$$ -/
def barnesWallGenerator : (n : ℕ) → Matrix (ModeIdx n) (ModeIdx n) GaussianInt
  | 0 => 1
  | n + 1 =>
    Matrix.fromBlocks (barnesWallGenerator n) 0
      (barnesWallGenerator n) (oneAddGaussianI • barnesWallGenerator n)

/-- Base case $B_1 = 1$ at depth `0` ($m = 1$). -/
@[simp]
theorem barnesWallGenerator_zero : barnesWallGenerator 0 = 1 := by rfl

/-- Recursive block step for $B_{m+1}$ (Appendix A, Eq. (S4), line 578). -/
theorem barnesWallGenerator_succ (n : ℕ) :
    barnesWallGenerator (n + 1) =
      Matrix.fromBlocks (barnesWallGenerator n) 0
        (barnesWallGenerator n) (oneAddGaussianI • barnesWallGenerator n) := by rfl

/-- Exact intertwining between the real integer generator $G_m$ and the complexified Gaussian
integer generator $\mathcal{G}_m$ under $\Phi_{\mathbb{Z}}$ (Appendix A, lines 571–574):
$$\Phi_{\mathbb{Z}}(G_m z) = \mathcal{G}_m \Phi_{\mathbb{Z}}(z).$$ -/
theorem phiInt_sbwGenerator_mulVec (n : ℕ) (z : PhaseIdx n → ℤ) :
    phiInt n (sbwGenerator n *ᵥ z) = complexSBWGenerator n *ᵥ phiInt n z := by
  induction n with
  | zero =>
    rw [sbwGenerator_zero, complexSBWGenerator_zero, one_mulVec, one_mulVec]
  | succ n ih =>
    conv_lhs => rw [← sum_elim_comp_inl_inr z, sbwGenerator_succ, fromBlocks_mulVec]
    have hphi : phiInt (n + 1) z =
        Sum.elim (phiInt n (z ∘ Sum.inl)) (phiInt n (z ∘ Sum.inr)) := rfl
    rw [hphi, complexSBWGenerator_succ, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr,
      ← mulVec_mulVec, smul_mulVec, phiInt_succ_elim,
      phiInt_add, phiInt_sympRotation_mulVec, ih (z ∘ Sum.inl), ih (z ∘ Sum.inr)]

/-- Block recursion for `sbwGeneratorReal (n + 1)`. -/
theorem sbwGeneratorReal_succ (n : ℕ) :
    sbwGeneratorReal (n + 1) =
      Matrix.fromBlocks (sbwGeneratorReal n) 0
        (sbwGeneratorReal n) (sympRotationReal n * sbwGeneratorReal n) := by
  have hmul : (sympRotation n * sbwGenerator n).map (Int.cast : ℤ → ℝ) =
      sympRotationReal n * sbwGeneratorReal n := by
    rw [sympRotationReal_def, sbwGeneratorReal_def]
    exact map_mul ((Int.castRingHom ℝ).mapMatrix) (sympRotation n) (sbwGenerator n)
  ext (i | i) (j | j)
  · simp [sbwGeneratorReal_def, sbwGenerator_succ]
  · simp [sbwGeneratorReal_def, sbwGenerator_succ]
  · simp [sbwGeneratorReal_def, sbwGenerator_succ]
  · rw [sbwGeneratorReal_def, sbwGenerator_succ]
    exact congrFun (congrFun hmul i) j

/-- Exact intertwining between the real generator $G_m$ on $\mathbb{R}^{2^m}$ and the complexified
generator $\mathcal{G}_m$ on $\mathbb{C}^{2^{m-1}}$ under $\Phi$:
$$\Phi(G_m \mathbf{x}) = \mathcal{G}_m \Phi(\mathbf{x}).$$ -/
theorem phiMap_sbwGeneratorReal_mulVec (n : ℕ) (x : PhaseIdx n → ℝ) :
    phiMap n (sbwGeneratorReal n *ᵥ x) =
      (GaussianInt.toComplex.mapMatrix (complexSBWGenerator n)) *ᵥ phiMap n x := by
  induction n with
  | zero =>
    have h1 : sbwGeneratorReal 0 = 1 := by
      rw [sbwGeneratorReal_def, sbwGenerator_zero]
      exact map_one ((Int.castRingHom ℝ).mapMatrix)
    have h2 : GaussianInt.toComplex.mapMatrix (complexSBWGenerator 0) = 1 :=
      map_one GaussianInt.toComplex.mapMatrix
    rw [h1, h2, one_mulVec, one_mulVec]
  | succ n ih =>
    conv_lhs => rw [← sum_elim_comp_inl_inr x, sbwGeneratorReal_succ, fromBlocks_mulVec]
    have hphi : phiMap (n + 1) x =
        Sum.elim (phiMap n (x ∘ Sum.inl)) (phiMap n (x ∘ Sum.inr)) := rfl
    have hC : GaussianInt.toComplex.mapMatrix (complexSBWGenerator (n + 1)) =
        Matrix.fromBlocks (GaussianInt.toComplex.mapMatrix (complexSBWGenerator n)) 0
          (GaussianInt.toComplex.mapMatrix (complexSBWGenerator n))
          ((1 - Complex.I) • GaussianInt.toComplex.mapMatrix (complexSBWGenerator n)) := by
      ext (i | i) (j | j) <;>
        simp [complexSBWGenerator_succ]
    rw [hphi, hC, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr,
      ← mulVec_mulVec, smul_mulVec, phiMap_succ_elim,
      phiMap_add, phiMap_sympRotationReal_mulVec, ih (x ∘ Sum.inl), ih (x ∘ Sum.inr)]

/-- The recursive block-diagonal unimodular transition matrix
$U_m \in \mathrm{GL}_{2^{m-1}}(\mathbb{Z}[i])$ defined by $U_1 = 1$ and
$U_{m+1} = \mathrm{diag}(U_m, -i U_m)$ (Theorem 3, lines 586–596). -/
def sbwToBWUnimodular : (n : ℕ) → Matrix (ModeIdx n) (ModeIdx n) GaussianInt
  | 0 => 1
  | n + 1 =>
    Matrix.fromBlocks (sbwToBWUnimodular n) 0 0 ((-gaussianI) • sbwToBWUnimodular n)

/-- Base case $U_1 = 1$ at depth `0` ($m = 1$). -/
@[simp]
theorem sbwToBWUnimodular_zero : sbwToBWUnimodular 0 = 1 := by rfl

/-- Recursive block-diagonal step $U_{m+1} = \mathrm{diag}(U_m, -i U_m)$
(Theorem 3 proof, line 596). -/
theorem sbwToBWUnimodular_succ (n : ℕ) :
    sbwToBWUnimodular (n + 1) =
      Matrix.fromBlocks (sbwToBWUnimodular n) 0 0 ((-gaussianI) • sbwToBWUnimodular n) := by rfl

/-- The explicit inverse matrix $U_m^{-1}$ over $\mathbb{Z}[i]$ defined by $U_1^{-1} = 1$ and
$U_{m+1}^{-1} = \mathrm{diag}(U_m^{-1}, i U_m^{-1})$. -/
def sbwToBWUnimodularInv : (n : ℕ) → Matrix (ModeIdx n) (ModeIdx n) GaussianInt
  | 0 => 1
  | n + 1 =>
    Matrix.fromBlocks (sbwToBWUnimodularInv n) 0 0 (gaussianI • sbwToBWUnimodularInv n)

/-- Base case $U_1^{-1} = 1$ at depth `0` ($m = 1$). -/
@[simp]
theorem sbwToBWUnimodularInv_zero : sbwToBWUnimodularInv 0 = 1 := by rfl

/-- Recursive block-diagonal step $U_{m+1}^{-1} = \mathrm{diag}(U_m^{-1}, i U_m^{-1})$. -/
theorem sbwToBWUnimodularInv_succ (n : ℕ) :
    sbwToBWUnimodularInv (n + 1) =
      Matrix.fromBlocks (sbwToBWUnimodularInv n) 0 0 (gaussianI • sbwToBWUnimodularInv n) := by rfl

/-- Right inverse identity $U_m U_m^{-1} = I_{2^{m-1}}$ over $\mathbb{Z}[i]$. -/
@[simp]
theorem sbwToBWUnimodular_mul_inv (n : ℕ) :
    sbwToBWUnimodular n * sbwToBWUnimodularInv n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sbwToBWUnimodular_succ, sbwToBWUnimodularInv_succ, fromBlocks_multiply]
    have hlow : ((-gaussianI) • sbwToBWUnimodular n) *
          (gaussianI • sbwToBWUnimodularInv n) = 1 := by
      rw [smul_mul_smul, neg_gaussianI_mul_gaussianI, ih, one_smul]
    rw [ih, hlow]
    simp [← fromBlocks_one]

/-- Left inverse identity $U_m^{-1} U_m = I_{2^{m-1}}$ over $\mathbb{Z}[i]$. -/
@[simp]
theorem sbwToBWUnimodularInv_mul_self (n : ℕ) :
    sbwToBWUnimodularInv n * sbwToBWUnimodular n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sbwToBWUnimodular_succ, sbwToBWUnimodularInv_succ, fromBlocks_multiply]
    have hlow : (gaussianI • sbwToBWUnimodularInv n) *
          ((-gaussianI) • sbwToBWUnimodular n) = 1 := by
      rw [smul_mul_smul, gaussianI_mul_neg_gaussianI, ih, one_smul]
    rw [ih, hlow]
    simp [← fromBlocks_one]

/-- **Theorem 3 (Factorization $\mathcal{G}_m = B_m U_m$,
lines 581–595)**: for all recursion levels $m \ge 1$ ($n = m - 1$),
$\mathcal{G}_m = B_m U_m$ over $\mathbb{Z}[i]$. -/
theorem complexSBWGenerator_eq_barnesWall_mul_unimodular (n : ℕ) :
    complexSBWGenerator n = barnesWallGenerator n * sbwToBWUnimodular n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [complexSBWGenerator_succ, barnesWallGenerator_succ, sbwToBWUnimodular_succ,
      fromBlocks_multiply, ih]
    have hlow : (oneAddGaussianI • barnesWallGenerator n) *
          ((-gaussianI) • sbwToBWUnimodular n) =
        oneSubGaussianI • (barnesWallGenerator n * sbwToBWUnimodular n) := by
      rw [smul_mul_smul, oneAddGaussianI_mul_neg_gaussianI]
    rw [hlow]
    simp

/-- Determinant recursion $\det(U_{m+1}) = (-i)^{2^{m-1}} (\det U_m)^2$
(Theorem 3 proof, Eq. (S6), line 598). -/
theorem det_sbwToBWUnimodular_succ (n : ℕ) :
    (sbwToBWUnimodular (n + 1)).det =
      (-gaussianI) ^ (2 ^ n) * (sbwToBWUnimodular n).det ^ 2 := by
  rw [sbwToBWUnimodular_succ, det_fromBlocks_zero₁₂, det_smul, card_modeIdx, sq]
  ring

/-- The determinant $\det(U_m)$ is a unit in $\mathbb{Z}[i]$ for every level $m \ge 1$
(Theorem 3 proof, line 600). -/
theorem isUnit_det_sbwToBWUnimodular (n : ℕ) :
    IsUnit (sbwToBWUnimodular n).det := by
  induction n with
  | zero =>
    rw [sbwToBWUnimodular_zero, det_one]
    exact isUnit_one
  | succ n ih =>
    rw [det_sbwToBWUnimodular_succ]
    exact (isUnit_neg_gaussianI.pow (2 ^ n)).mul (ih.pow 2)

/-- $U_m$ is an invertible (unimodular) matrix over $\mathbb{Z}[i]$:
$U_m \in \mathrm{GL}_{2^{m-1}}(\mathbb{Z}[i])$ (Theorem 3, line 582). -/
theorem isUnit_sbwToBWUnimodular (n : ℕ) : IsUnit (sbwToBWUnimodular n) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_sbwToBWUnimodular n)

/-- The complexified SBW lattice $\Lambda_{\mathrm{SBW}} = \mathcal{G}_m \mathbb{Z}[i]^{2^{m-1}}$
over $\mathbb{Z}[i]$ at recursion depth $n = m - 1$. -/
def complexSBWLattice (n : ℕ) : Set (ModeIdx n → GaussianInt) :=
  Set.range (complexSBWGenerator n).mulVec

/-- The classical Barnes-Wall lattice $\Lambda_{\mathrm{BW}} = B_m \mathbb{Z}[i]^{2^{m-1}}$ over
$\mathbb{Z}[i]$ at recursion depth $n = m - 1$. -/
def barnesWallLattice (n : ℕ) : Set (ModeIdx n → GaussianInt) :=
  Set.range (barnesWallGenerator n).mulVec

/-- Definitional unfolding of `barnesWallLattice`. -/
theorem barnesWallLattice_def (n : ℕ) :
    barnesWallLattice n = Set.range (barnesWallGenerator n).mulVec := by rfl

/-- The integer SBW lattice $G_m \mathbb{Z}^{2^m}$ at recursion depth $n = m - 1$. -/
def sbwIntLattice (n : ℕ) : Set (PhaseIdx n → ℤ) :=
  Set.range (sbwGenerator n).mulVec

/-- The real SBW lattice $\Lambda_{\mathrm{SBW}}^{\mathbb{R}} = G_m \mathbb{Z}^{2^m} \subset
\mathbb{R}^{2^m}$ at recursion depth $n = m - 1$. -/
def sbwRealLattice (n : ℕ) : Set (PhaseIdx n → ℝ) :=
  {x | ∃ z : PhaseIdx n → ℤ, (sbwGeneratorReal n *ᵥ fun i ↦ (z i : ℝ)) = x}

/-- The complex Barnes-Wall lattice
$\Lambda_{\mathrm{BW}}^{\mathbb{C}} = B_m \mathbb{Z}[i]^{2^{m-1}} \subset \mathbb{C}^{2^{m-1}}$
at recursion depth $n = m - 1$. -/
def barnesWallComplexLattice (n : ℕ) : Set (ModeIdx n → ℂ) :=
  {u | ∃ w : ModeIdx n → GaussianInt,
    ((GaussianInt.toComplex.mapMatrix (barnesWallGenerator n)) *ᵥ fun j ↦ (w j : ℂ)) = u}

/-- Definitional unfolding of `sbwRealLattice`. -/
theorem sbwRealLattice_def (n : ℕ) :
    sbwRealLattice n =
      {x | ∃ z : PhaseIdx n → ℤ, (sbwGeneratorReal n *ᵥ fun i ↦ (z i : ℝ)) = x} := by
  rfl

/-- Definitional unfolding of `barnesWallComplexLattice`. -/
theorem barnesWallComplexLattice_def (n : ℕ) :
    barnesWallComplexLattice n =
      {u | ∃ w : ModeIdx n → GaussianInt,
        ((GaussianInt.toComplex.mapMatrix (barnesWallGenerator n)) *ᵥ fun j ↦ (w j : ℂ)) = u} := by
  rfl

/-- **Theorem 3 (Exact Lattice Equality over $\mathbb{Z}[i]$,
lines 581–602)**: $\Lambda_{\mathrm{SBW}} = \Lambda_{\mathrm{BW}}$ over $\mathbb{Z}[i]$. -/
@[simp]
theorem complexSBWLattice_eq_barnesWallLattice (n : ℕ) :
    complexSBWLattice n = barnesWallLattice n := by
  ext v
  simp only [complexSBWLattice, barnesWallLattice, Set.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨sbwToBWUnimodular n *ᵥ w, ?_⟩
    rw [complexSBWGenerator_eq_barnesWall_mul_unimodular, mulVec_mulVec]
  · rintro ⟨w, rfl⟩
    refine ⟨sbwToBWUnimodularInv n *ᵥ w, ?_⟩
    rw [complexSBWGenerator_eq_barnesWall_mul_unimodular, mulVec_mulVec,
      Matrix.mul_assoc, sbwToBWUnimodular_mul_inv, Matrix.mul_one]

/-- Under $\Phi_{\mathbb{Z}}$, the integer lattice $G_m \mathbb{Z}^{2^m}$ maps bijectively onto
the Gaussian-integer Barnes-Wall lattice $\Lambda_{\mathrm{BW}} = B_m \mathbb{Z}[i]^{2^{m-1}}$
(Theorem 3). -/
theorem image_phiIntEquiv_sbwIntLattice_eq_barnesWallLattice (n : ℕ) :
    phiInt n '' sbwIntLattice n = barnesWallLattice n := by
  rw [← complexSBWLattice_eq_barnesWallLattice]
  ext v
  simp only [Set.mem_image, sbwIntLattice, complexSBWLattice, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨phiInt n z, (phiInt_sbwGenerator_mulVec n z).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨sbwGenerator n *ᵥ phiIntInv n w, ⟨phiIntInv n w, rfl⟩, ?_⟩
    rw [phiInt_sbwGenerator_mulVec, phiInt_phiIntInv]

/-- Under the coordinate isometry $\Phi : \mathbb{R}^{2^m} \to \mathbb{C}^{2^{m-1}}$, the real SBW
lattice $\Lambda_{\mathrm{SBW}}^{\mathbb{R}} = G_m \mathbb{Z}^{2^m}$ maps onto the complex
Barnes-Wall lattice $\Lambda_{\mathrm{BW}}^{\mathbb{C}} = B_m \mathbb{Z}[i]^{2^{m-1}}$
(Theorem 3, line 602). -/
theorem image_phiMap_sbwRealLattice_eq_barnesWallComplexLattice (n : ℕ) :
    phiMap n '' sbwRealLattice n = barnesWallComplexLattice n := by
  ext u
  simp only [Set.mem_image, sbwRealLattice, barnesWallComplexLattice, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [phiMap_sbwGeneratorReal_mulVec, phiMap_intCast]
    have hmul : (GaussianInt.toComplex.mapMatrix (complexSBWGenerator n)) *ᵥ
          (fun j ↦ (phiInt n z j : ℂ)) =
        fun j ↦ ((complexSBWGenerator n *ᵥ phiInt n z) j : ℂ) := by
      funext j
      simp [mulVec, dotProduct]
    have hmem : complexSBWGenerator n *ᵥ phiInt n z ∈ barnesWallLattice n := by
      rw [← complexSBWLattice_eq_barnesWallLattice]
      exact ⟨phiInt n z, rfl⟩
    rcases hmem with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [hmul, ← hw]
    funext j
    simp [mulVec, dotProduct]
  · rintro ⟨w, rfl⟩
    have hmem : barnesWallGenerator n *ᵥ w ∈ complexSBWLattice n := by
      rw [complexSBWLattice_eq_barnesWallLattice]
      exact ⟨w, rfl⟩
    rcases hmem with ⟨w', hw'⟩
    refine ⟨sbwGeneratorReal n *ᵥ fun i ↦ (phiIntInv n w' i : ℝ), ⟨phiIntInv n w', rfl⟩, ?_⟩
    rw [phiMap_sbwGeneratorReal_mulVec, phiMap_intCast, phiInt_phiIntInv]
    have h1 : (GaussianInt.toComplex.mapMatrix (complexSBWGenerator n)) *ᵥ
          (fun j ↦ (w' j : ℂ)) =
        fun j ↦ ((complexSBWGenerator n *ᵥ w') j : ℂ) := by
      funext j
      simp [mulVec, dotProduct]
    have h2 : (GaussianInt.toComplex.mapMatrix (barnesWallGenerator n)) *ᵥ
          (fun j ↦ (w j : ℂ)) =
        fun j ↦ ((barnesWallGenerator n *ᵥ w) j : ℂ) := by
      funext j
      simp [mulVec, dotProduct]
    rw [h1, h2, hw']

/-- **Theorem 3 (Unimodular Equivalence over $\mathbb{Z}[i]$,
line 582)**: for every level $m \ge 1$ ($n = m - 1$), there exists a unimodular matrix
$U_m \in \mathrm{GL}_{2^{m-1}}(\mathbb{Z}[i])$ such that $\mathcal{G}_m = B_m U_m$. -/
theorem exists_gl_complexSBWGenerator_eq (n : ℕ) :
    ∃ U : Matrix.GeneralLinearGroup (ModeIdx n) GaussianInt,
      complexSBWGenerator n =
        barnesWallGenerator n * (U : Matrix (ModeIdx n) (ModeIdx n) GaussianInt) :=
  ⟨(isUnit_sbwToBWUnimodular n).unit,
    (complexSBWGenerator_eq_barnesWall_mul_unimodular n).trans
      (by rw [(isUnit_sbwToBWUnimodular n).unit_spec])⟩

end Papers.arxiv_2608_00601
