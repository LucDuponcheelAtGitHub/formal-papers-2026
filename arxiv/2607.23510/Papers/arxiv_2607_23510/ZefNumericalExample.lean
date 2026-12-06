module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dick Maryopi, "Lossless Address Coding for
Quantum Networks", arXiv:2607.23510 (v1), https://arxiv.org/abs/2607.23510. Original paper
copyright (c) 2026 Dick Maryopi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Papers.arxiv_2607_23510.HierarchicalCoding
public import Papers.arxiv_2607_23510.NumericalExample
public import Papers.arxiv_2607_23510.QuantumMessageSpace

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Zero-Extended Form (ZEF) Fixed-Length Realization (`arXiv:2607.23510`, Section VI & Table II)

This module formalizes the zero-extended form (ZEF) padding of variable-length prefix-free
codewords into fixed-length qubit registers and instantiates the concrete Section VI encoders
$S_1, S_2, \widehat{C}_1, \widehat{C}_2, \widehat{C}$ on $\mathbb{C}^8 = \mathrm{QubitSpace}\,3$
and $\mathbb{C}^{16} \cong \mathbb{C}^2 \otimes \mathbb{C}^8$, matching the exact matrix
dimensions ($2 \times 2$, $8 \times 4$, $16 \times 4$, $16 \times 8$) of Table II in Dick Maryopi,
*Lossless Address Coding for Quantum Networks* (`arXiv:2607.23510v1`).

## Main declarations

- `Papers.arxiv_2607_23510.zefPadBitstring`,
  `Papers.arxiv_2607_23510.zefPadBitstring_injective_of_isPrefixFreeCode`,
  `Papers.arxiv_2607_23510.orthonormal_ket_zefPadBitstring_of_isPrefixFreeCode`:
  right-zero-padding of bounded bitstrings of length $\le \ell_{\max}$ into fixed-length
  `Fin ℓ_max → Bool` registers, injectivity on any prefix-free code, and orthonormality of the
  resulting fixed-length computational basis kets in `QubitSpace ℓ_max`.
- `Papers.arxiv_2607_23510.zefFockToQubit`, `Papers.arxiv_2607_23510.zefBasisMatrix`,
  `Papers.arxiv_2607_23510.zefCodewordMatrix`:
  linear ZEF projection from `BoundedFockSpace ℓ_max` to `QubitSpace ℓ_max`, unitary eigenvector
  column matrix $\Phi$, and isometric ZEF codeword matrix $\Gamma$.
- `Papers.arxiv_2607_23510.finrank_espSpace`, `Papers.arxiv_2607_23510.finrank_clusterSpace`,
  `Papers.arxiv_2607_23510.finrank_qubitSpace_three`,
  `Papers.arxiv_2607_23510.finrank_zefHierarchicalSpace`,
  `Papers.arxiv_2607_23510.finrank_twoClusterDomain`:
  exact Table II register dimensions ($2, 4, 8, 16, 8$).
- `Papers.arxiv_2607_23510.huffmanFourZefMatrix`,
  `Papers.arxiv_2607_23510.clusterOneEigenMatrix`,
  `Papers.arxiv_2607_23510.clusterTwoEigenMatrix`,
  `Papers.arxiv_2607_23510.clusterOneZefSuffixEncoder`,
  `Papers.arxiv_2607_23510.clusterTwoZefSuffixEncoder`,
  `Papers.arxiv_2607_23510.clusterOneZefHierarchicalEncoder`,
  `Papers.arxiv_2607_23510.clusterTwoZefHierarchicalEncoder`,
  `Papers.arxiv_2607_23510.twoClusterZefCombinedEncoder`,
  `Papers.arxiv_2607_23510.espClusterPrefix_two_ne_espState_two`:
  Section VI ZEF realization $S_j = P\Gamma_j\Phi_j^\dagger$ ($8 \times 4$) and hierarchical
  encoders $\widehat{C}_1, \widehat{C}_2$ ($16 \times 4$) and $\widehat{C}$ ($16 \times 8$),
  certified with exact Table II Hilbert-space dimensions, zero isometry errors, unit recovery
  fidelities, cross-cluster orthogonality, and Table I row 13 separation.

## Source correspondence

- Section V (p. 7) and Section VI (`mainDoc.tex:1087–1092, 1148–1164`, Table I row 13, Table II):
  all ZEF definitions, Table II dimension theorems, and exact isometry/fidelity validations.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2607_23510

open QuantumInformation

/-! ### 1. General Zero-Extended Form (ZEF) Padding of Prefix-Free Fock Codes -/

section GeneralZefPadding

/-- Right-zero-extension (ZEF) of a bounded bitstring $w \in \mathrm{BoundedBitstring}\,\ell_{\max}$
to a fixed-length $\ell_{\max}$-bit tuple `Fin ℓ_max → Bool`, padding unused trailing positions
with `false` (`0`). -/
@[expose] def zefPadBitstring {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) : Fin ℓ_max → Bool :=
  fun i ↦ if h : i.1 < w.1.length then w.1[i.1] else false

/-- Definitional unfolding of `zefPadBitstring`. -/
lemma zefPadBitstring_def {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) :
    zefPadBitstring w = fun i ↦ if h : i.1 < w.1.length then w.1[i.1] else false := rfl

/-- Pointwise evaluation of `zefPadBitstring` at an index inside the codeword length. -/
lemma zefPadBitstring_of_lt {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) {i : ℕ}
    (hi : i < w.1.length) :
    zefPadBitstring w ⟨i, lt_of_lt_of_le hi w.2⟩ = w.1[i] := by
  simp [zefPadBitstring, hi]

private lemma isPrefix_of_zefPadBitstring_eq {ℓ_max : ℕ} {w₁ w₂ : BoundedBitstring ℓ_max}
    (hlen : w₁.1.length ≤ w₂.1.length) (heq : zefPadBitstring w₁ = zefPadBitstring w₂) :
    w₁.1 <+: w₂.1 := by
  refine ⟨w₂.1.drop w₁.1.length, List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_⟩
  rcases lt_or_ge i w₁.1.length with hlt | hge
  · rw [List.getElem_append_left hlt]
    have h1 := zefPadBitstring_of_lt w₁ hlt
    have h2 := zefPadBitstring_of_lt w₂ (lt_of_lt_of_le hlt hlen)
    have hcongr := congrFun heq ⟨i, lt_of_lt_of_le hlt w₁.2⟩
    rw [h1, h2] at hcongr
    exact hcongr
  · rw [List.getElem_append_right hge, List.getElem_drop]
    congr 1
    omega

/-- **Injectivity of ZEF padding on prefix-free codes**: if $h : X \to
\mathrm{BoundedBitstring}\,\ell_{\max}$ is prefix-free, then right-padding with zeros maps
distinct codewords to distinct fixed-length bitstrings in `Fin ℓ_max → Bool`. -/
theorem zefPadBitstring_injective_of_isPrefixFreeCode {X : Type*} {ℓ_max : ℕ}
    {h : X → BoundedBitstring ℓ_max}
    (hh : InformationTheory.IsPrefixFreeCode (fun x ↦ (h x).1)) :
    Function.Injective (fun x ↦ zefPadBitstring (h x)) := by
  intro x₁ x₂ heq
  rcases le_total (h x₁).1.length (h x₂).1.length with hle | hle
  · exact (InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hh) x₁ x₂
      (isPrefix_of_zefPadBitstring_eq hle heq)
  · exact ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hh) x₂ x₁
      (isPrefix_of_zefPadBitstring_eq hle heq.symm)).symm

/-- **Orthonormality of ZEF-padded quantum codewords**: embedding a prefix-free code $h$ via
zero-extended padding into the fixed-length register `QubitSpace ℓ_max` produces an orthonormal
family $\{|\mathrm{ZEF}(h(x))\rangle\}_{x \in X}$. -/
theorem orthonormal_ket_zefPadBitstring_of_isPrefixFreeCode {X : Type*} {ℓ_max : ℕ}
    {h : X → BoundedBitstring ℓ_max}
    (hh : InformationTheory.IsPrefixFreeCode (fun x ↦ (h x).1)) :
    Orthonormal ℂ (fun x ↦ ket (zefPadBitstring (h x))) := by
  have horth : Orthonormal ℂ (ket (n := ℓ_max)) := by
    simpa [coe_qubitKetBasis] using (qubitKetBasis ℓ_max).orthonormal
  exact horth.comp _ (zefPadBitstring_injective_of_isPrefixFreeCode hh)

/-- Linear ZEF projection operator mapping variable-length basis kets $|w\rangle \in
\mathcal{H}^{\oplus \ell_{\max}}$ to their fixed-length zero-extended kets
$|\mathrm{ZEF}(w)\rangle \in \mathcal{H}^{\otimes \ell_{\max}}$. -/
@[expose] def zefFockToQubit (ℓ_max : ℕ) : BoundedFockSpace ℓ_max →ₗ[ℂ] QubitSpace ℓ_max :=
  basisCodeIsometry (fockKetBasis ℓ_max) (fun w ↦ ket (zefPadBitstring w))

/-- Definitional expansion of `zefFockToQubit`. -/
lemma zefFockToQubit_def (ℓ_max : ℕ) :
    zefFockToQubit ℓ_max =
      basisCodeIsometry (fockKetBasis ℓ_max) (fun w ↦ ket (zefPadBitstring w)) := rfl

/-- On every Fock basis ket $|w\rangle$, `zefFockToQubit ℓ_max` outputs the zero-extended
fixed-length ket $|\mathrm{ZEF}(w)\rangle$. -/
@[simp, grind =]
theorem zefFockToQubit_fockKet {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) :
    zefFockToQubit ℓ_max (fockKet w) = ket (zefPadBitstring w) := by
  rw [zefFockToQubit, ← fockKetBasis_apply ℓ_max w]
  exact basisCodeIsometry_apply_basis (fockKetBasis ℓ_max).orthonormal _ w

/-- Composing `zefFockToQubit ℓ_max` with a Fock-space suffix encoder
`basisCodeIsometry b (fun k ↦ fockKet (h k))` gives the fixed-length ZEF encoder
`basisCodeIsometry b (fun k ↦ ket (zefPadBitstring (h k)))`. -/
theorem zefFockToQubit_comp_basisCodeIsometry {ι V_H : Type*} [Fintype ι]
    [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H]
    (ℓ_max : ℕ) (b : OrthonormalBasis ι ℂ V_H) (h : ι → BoundedBitstring ℓ_max) :
    zefFockToQubit ℓ_max ∘ₗ basisCodeIsometry b (fun k ↦ fockKet (h k)) =
      basisCodeIsometry b (fun k ↦ ket (zefPadBitstring (h k))) := by
  ext v i
  simp only [LinearMap.comp_apply, basisCodeIsometry_apply, map_sum, map_smul,
    zefFockToQubit_fockKet]

/-- Unitary eigenvector column operator $\Phi : \mathbb{C}^\iota \to_{\mathbb{C}} V_H$ stacking the
vectors of an orthonormal basis $b : \mathrm{OrthonormalBasis}\,\iota\,\mathbb{C}\,V_H$ as
columns. -/
@[expose] def zefBasisMatrix {ι V_H : Type*} [Fintype ι]
    [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H]
    (b : OrthonormalBasis ι ℂ V_H) : EuclideanSpace ℂ ι →ₗ[ℂ] V_H :=
  basisCodeIsometry (EuclideanSpace.basisFun ι ℂ) b

/-- Definitional expansion of `zefBasisMatrix`. -/
lemma zefBasisMatrix_def {ι V_H : Type*} [Fintype ι]
    [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H]
    (b : OrthonormalBasis ι ℂ V_H) :
    zefBasisMatrix b = basisCodeIsometry (EuclideanSpace.basisFun ι ℂ) b := rfl

/-- Left-unitarity $\Phi^\dagger \Phi = I_{\mathbb{C}^\iota}$ for `zefBasisMatrix b`. -/
theorem adjoint_comp_zefBasisMatrix {ι V_H : Type*} [Fintype ι]
    [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H] [FiniteDimensional ℂ V_H]
    (b : OrthonormalBasis ι ℂ V_H) :
    (zefBasisMatrix b).adjoint ∘ₗ zefBasisMatrix b = LinearMap.id :=
  adjoint_comp_basisCodeIsometry (EuclideanSpace.basisFun ι ℂ) b.orthonormal

/-- Right-unitarity $\Phi \Phi^\dagger = I_{V_H}$ for `zefBasisMatrix b`. -/
theorem zefBasisMatrix_comp_adjoint {ι V_H : Type*} [Fintype ι]
    [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H] [FiniteDimensional ℂ V_H]
    (b : OrthonormalBasis ι ℂ V_H) :
    zefBasisMatrix b ∘ₗ (zefBasisMatrix b).adjoint = LinearMap.id := by
  have hadj :
      (basisCodeIsometry b (EuclideanSpace.basisFun ι ℂ)).adjoint =
        basisCodeIsometry (EuclideanSpace.basisFun ι ℂ) b :=
    adjoint_basisCodeIsometry b (EuclideanSpace.basisFun ι ℂ)
  rw [zefBasisMatrix, adjoint_basisCodeIsometry, ← hadj]
  exact adjoint_comp_basisCodeIsometry b (EuclideanSpace.basisFun ι ℂ).orthonormal

/-- Zero-extended codeword embedding matrix
$\Gamma : \mathbb{C}^\iota \to_{\mathbb{C}} \mathrm{QubitSpace}\,\ell_{\max}$ whose $k$-th
column is $|\mathrm{ZEF}(h(k))\rangle$. -/
@[expose] def zefCodewordMatrix {ι : Type*} [Fintype ι] {ℓ_max : ℕ}
    (h : ι → BoundedBitstring ℓ_max) :
    EuclideanSpace ℂ ι →ₗ[ℂ] QubitSpace ℓ_max :=
  basisCodeIsometry (EuclideanSpace.basisFun ι ℂ) (fun k ↦ ket (zefPadBitstring (h k)))

/-- Definitional expansion of `zefCodewordMatrix`. -/
lemma zefCodewordMatrix_def {ι : Type*} [Fintype ι] {ℓ_max : ℕ}
    (h : ι → BoundedBitstring ℓ_max) :
    zefCodewordMatrix h =
      basisCodeIsometry (EuclideanSpace.basisFun ι ℂ) (fun k ↦ ket (zefPadBitstring (h k))) :=
  rfl

/-- When $h$ is prefix-free, the ZEF codeword matrix $\Gamma$ is an exact isometry
($\Gamma^\dagger \Gamma = I_{\mathbb{C}^\iota}$). -/
theorem adjoint_comp_zefCodewordMatrix {ι : Type*} [Fintype ι] {ℓ_max : ℕ}
    {h : ι → BoundedBitstring ℓ_max}
    (hh : InformationTheory.IsPrefixFreeCode (fun k ↦ (h k).1)) :
    (zefCodewordMatrix h).adjoint ∘ₗ zefCodewordMatrix h = LinearMap.id :=
  adjoint_comp_basisCodeIsometry (EuclideanSpace.basisFun ι ℂ)
    (orthonormal_ket_zefPadBitstring_of_isPrefixFreeCode hh)

/-- The ZEF factorization $P \circ \Gamma \circ \Phi^\dagger$ equals
$P \circ \mathrm{zefFockToQubit}(\ell_{\max}) \circ \mathrm{basisCodeIsometry}(b, |h(\cdot)\rangle)$
for any orthonormal basis $b$ and post-permutation/row-selection map $P$. -/
theorem zefEncoder_eq_comp_basisCodeIsometry {ι V_H A₃ : Type*} [Fintype ι]
    [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H] [FiniteDimensional ℂ V_H]
    [NormedAddCommGroup A₃] [InnerProductSpace ℂ A₃]
    {ℓ_max : ℕ} (P : QubitSpace ℓ_max →ₗ[ℂ] A₃)
    (b : OrthonormalBasis ι ℂ V_H) (h : ι → BoundedBitstring ℓ_max) :
    zefEncoder P (zefCodewordMatrix h) (zefBasisMatrix b) =
      P ∘ₗ zefFockToQubit ℓ_max ∘ₗ basisCodeIsometry b (fun k ↦ fockKet (h k)) := by
  ext v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, zefEncoder_apply, zefBasisMatrix,
    adjoint_basisCodeIsometry, zefCodewordMatrix]
  simp only [basisCodeIsometry_apply, map_sum, map_smul, zefFockToQubit_fockKet,
    basisCodeIsometry_apply_basis (EuclideanSpace.basisFun ι ℂ).orthonormal]

end GeneralZefPadding

/-! ### 2. Section VI Concrete ZEF Realization and Table II Matrix Dimensions -/

section SectionSixZef

/-- Exact Hilbert-space dimension $2$ of the prefix space $\mathbb{C}^2$ ($K$ has size
$2 \times 2$). -/
theorem finrank_espSpace :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by
  simp

/-- Exact Hilbert-space dimension $4$ of each cluster source space $\mathbb{C}^4$ (domain of
$S_1, S_2, \widehat{C}_1, \widehat{C}_2$). -/
theorem finrank_clusterSpace :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin 4)) = 4 := by
  simp

/-- Exact Hilbert-space dimension $8 = 2^3$ of `QubitSpace 3` (codomain of $S_1, S_2$, giving
size $8 \times 4$). -/
theorem finrank_qubitSpace_three :
    Module.finrank ℂ (QubitSpace 3) = 8 := by
  change Module.finrank ℂ (EuclideanSpace ℂ (Fin 3 → Bool)) = 8
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- Exact Hilbert-space dimension $16 = 2 \cdot 8$ of
`PrefixSuffixSpace (Fin 2) (Fin 3 → Bool)` (codomain of $\widehat{C}_1, \widehat{C}_2,
\widehat{C}$, giving sizes $16 \times 4$ and $16 \times 8$). -/
theorem finrank_zefHierarchicalSpace :
    Module.finrank ℂ (PrefixSuffixSpace (Fin 2) (Fin 3 → Bool)) = 16 := by
  change Module.finrank ℂ (EuclideanSpace ℂ (Fin 2 × (Fin 3 → Bool))) = 16
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- Exact Hilbert-space dimension $8 = 4 + 4$ of the combined two-cluster domain
$\mathbb{C}^4 \oplus \mathbb{C}^4$ (domain of $\widehat{C}$, giving size $16 \times 8$). -/
theorem finrank_twoClusterDomain :
    Module.finrank ℂ (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 4))) = 8 := by
  let e : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 4)) ≃ₗ[ℂ]
      (Fin 2 → EuclideanSpace ℂ (Fin 4)) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 4))).toLinearEquiv
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
  simp

/-- ZEF codeword embedding matrix $\Gamma_1 = \Gamma_2 : \mathbb{C}^4 \to_{\mathbb{C}} \mathbb{C}^8$
mapping the four canonical Huffman basis indices to `|100⟩, |010⟩, |000⟩, |001⟩` in
`QubitSpace 3`. -/
@[expose] def huffmanFourZefMatrix : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] QubitSpace 3 :=
  zefCodewordMatrix huffmanFourCode

/-- Definitional expansion of `huffmanFourZefMatrix`. -/
lemma huffmanFourZefMatrix_def :
    huffmanFourZefMatrix = zefCodewordMatrix huffmanFourCode := rfl

/-- The ZEF codeword matrix $\Gamma_1$ is an exact $8 \times 4$ isometry:
$\Gamma_1^\dagger \Gamma_1 = I_{\mathbb{C}^4}$. -/
@[simp, grind =]
theorem adjoint_comp_huffmanFourZefMatrix :
    huffmanFourZefMatrix.adjoint ∘ₗ huffmanFourZefMatrix = LinearMap.id :=
  adjoint_comp_zefCodewordMatrix isPrefixFreeCode_huffmanFourCode

/-- Orthonormal basis corresponding to `clusterTwoEigenvec` on $\mathbb{C}^4$. -/
private noncomputable def clusterTwoEigenBasis :
    OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4)) :=
  OrthonormalBasis.mk orthonormal_clusterTwoEigenvec (by
    have hli : LinearIndependent ℂ clusterTwoEigenvec :=
      orthonormal_clusterTwoEigenvec.linearIndependent
    have hfr : Module.finrank ℂ (Submodule.span ℂ (Set.range clusterTwoEigenvec)) = 4 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact (Submodule.eq_top_of_finrank_eq (by rw [hfr]; simp)).symm.le)

private lemma coe_clusterTwoEigenBasis :
    ⇑clusterTwoEigenBasis = clusterTwoEigenvec :=
  OrthonormalBasis.coe_mk orthonormal_clusterTwoEigenvec _

/-- Unitary eigenvector matrix $\Phi_1 : \mathbb{C}^4 \to_{\mathbb{C}} \mathbb{C}^4$ of Cluster 1
(`clusterOneEigenBasis` stacked as columns). -/
@[expose] def clusterOneEigenMatrix : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  zefBasisMatrix clusterOneEigenBasis

/-- Definitional expansion of `clusterOneEigenMatrix`. -/
lemma clusterOneEigenMatrix_def :
    clusterOneEigenMatrix = zefBasisMatrix clusterOneEigenBasis := rfl

/-- Unitary eigenvector matrix $\Phi_2 : \mathbb{C}^4 \to_{\mathbb{C}} \mathbb{C}^4$ of Cluster 2
(`clusterTwoEigenvec` stacked as columns). -/
def clusterTwoEigenMatrix : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  zefBasisMatrix clusterTwoEigenBasis

/-- The $k$-th column of `clusterTwoEigenMatrix` ($\Phi_2$) is `clusterTwoEigenvec k`. -/
@[simp, grind =]
lemma clusterTwoEigenMatrix_apply (k : Fin 4) :
    clusterTwoEigenMatrix (EuclideanSpace.single k 1) = clusterTwoEigenvec k := by
  rw [← EuclideanSpace.basisFun_apply, clusterTwoEigenMatrix, zefBasisMatrix_def,
    basisCodeIsometry_apply_basis (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal,
    coe_clusterTwoEigenBasis]

/-- Right-unitarity $\Phi_1 \Phi_1^\dagger = I_{\mathbb{C}^4}$ for Cluster 1. -/
@[simp, grind =]
theorem clusterOneEigenMatrix_comp_adjoint :
    clusterOneEigenMatrix ∘ₗ clusterOneEigenMatrix.adjoint = LinearMap.id :=
  zefBasisMatrix_comp_adjoint clusterOneEigenBasis

/-- Right-unitarity $\Phi_2 \Phi_2^\dagger = I_{\mathbb{C}^4}$ for Cluster 2. -/
@[simp, grind =]
theorem clusterTwoEigenMatrix_comp_adjoint :
    clusterTwoEigenMatrix ∘ₗ clusterTwoEigenMatrix.adjoint = LinearMap.id :=
  zefBasisMatrix_comp_adjoint clusterTwoEigenBasis

/-- Parametrized ZEF Cluster 1 suffix encoder $S_1(P) = P \Gamma_1 \Phi_1^\dagger :
\mathbb{C}^4 \to_{\mathbb{C}} \mathrm{QubitSpace}\,3$ ($8 \times 4$) for an arbitrary
row-selection/permutation isometry $P : \mathbb{C}^8 \to_{\mathbb{C}} \mathbb{C}^8$. -/
@[expose] def clusterOneZefSuffixEncoderOfPerm (P : QubitSpace 3 →ₗ[ℂ] QubitSpace 3) :
    EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] QubitSpace 3 :=
  zefEncoder P huffmanFourZefMatrix clusterOneEigenMatrix

/-- Definitional expansion of `clusterOneZefSuffixEncoderOfPerm`. -/
lemma clusterOneZefSuffixEncoderOfPerm_def (P : QubitSpace 3 →ₗ[ℂ] QubitSpace 3) :
    clusterOneZefSuffixEncoderOfPerm P =
      zefEncoder P huffmanFourZefMatrix clusterOneEigenMatrix := rfl

/-- Canonical ZEF Cluster 1 suffix encoder $S_1^{\mathrm{ZEF}} = \Gamma_1 \Phi_1^\dagger :
\mathbb{C}^4 \to_{\mathbb{C}} \mathrm{QubitSpace}\,3$ (Table II, row $S_1$, size $8 \times 4$). -/
@[expose] def clusterOneZefSuffixEncoder : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] QubitSpace 3 :=
  clusterOneZefSuffixEncoderOfPerm LinearMap.id

/-- Definitional expansion of `clusterOneZefSuffixEncoder`. -/
lemma clusterOneZefSuffixEncoder_def :
    clusterOneZefSuffixEncoder = clusterOneZefSuffixEncoderOfPerm LinearMap.id := rfl

/-- Parametrized ZEF Cluster 2 suffix encoder $S_2(P) = P \Gamma_2 \Phi_2^\dagger :
\mathbb{C}^4 \to_{\mathbb{C}} \mathrm{QubitSpace}\,3$ ($8 \times 4$). -/
@[expose] def clusterTwoZefSuffixEncoderOfPerm (P : QubitSpace 3 →ₗ[ℂ] QubitSpace 3) :
    EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] QubitSpace 3 :=
  zefEncoder P huffmanFourZefMatrix clusterTwoEigenMatrix

/-- Definitional expansion of `clusterTwoZefSuffixEncoderOfPerm`. -/
lemma clusterTwoZefSuffixEncoderOfPerm_def (P : QubitSpace 3 →ₗ[ℂ] QubitSpace 3) :
    clusterTwoZefSuffixEncoderOfPerm P =
      zefEncoder P huffmanFourZefMatrix clusterTwoEigenMatrix := rfl

/-- Canonical ZEF Cluster 2 suffix encoder $S_2^{\mathrm{ZEF}} = \Gamma_2 \Phi_2^\dagger :
\mathbb{C}^4 \to_{\mathbb{C}} \mathrm{QubitSpace}\,3$ (Table II, row $S_2$, size $8 \times 4$). -/
@[expose] def clusterTwoZefSuffixEncoder : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] QubitSpace 3 :=
  clusterTwoZefSuffixEncoderOfPerm LinearMap.id

/-- Definitional expansion of `clusterTwoZefSuffixEncoder`. -/
lemma clusterTwoZefSuffixEncoder_def :
    clusterTwoZefSuffixEncoder = clusterTwoZefSuffixEncoderOfPerm LinearMap.id := rfl

/-- Consistency bridge: projecting the Fock-space Cluster 1 encoder `clusterOneSuffixEncoder`
via `zefFockToQubit 3` yields `clusterOneZefSuffixEncoder`. -/
theorem zefFockToQubit_comp_clusterOneSuffixEncoder :
    zefFockToQubit 3 ∘ₗ clusterOneSuffixEncoder = clusterOneZefSuffixEncoder := by
  simpa [clusterOneZefSuffixEncoder, clusterOneZefSuffixEncoderOfPerm, clusterOneEigenMatrix,
    huffmanFourZefMatrix, clusterOneSuffixEncoder_def] using
    (zefEncoder_eq_comp_basisCodeIsometry LinearMap.id clusterOneEigenBasis huffmanFourCode).symm

/-- Consistency bridge: projecting the Fock-space Cluster 2 encoder `clusterTwoSuffixEncoder`
via `zefFockToQubit 3` yields `clusterTwoZefSuffixEncoder`. -/
theorem zefFockToQubit_comp_clusterTwoSuffixEncoder :
    zefFockToQubit 3 ∘ₗ clusterTwoSuffixEncoder = clusterTwoZefSuffixEncoder := by
  have hS : clusterTwoSuffixEncoder =
      basisCodeIsometry clusterTwoEigenBasis (fun k ↦ fockKet (huffmanFourCode k)) := by
    rw [clusterTwoSuffixEncoder_def, coe_clusterTwoEigenBasis]
  rw [hS]
  simpa [clusterTwoZefSuffixEncoder, clusterTwoZefSuffixEncoderOfPerm, clusterTwoEigenMatrix,
    huffmanFourZefMatrix] using
    (zefEncoder_eq_comp_basisCodeIsometry LinearMap.id clusterTwoEigenBasis huffmanFourCode).symm

/-- Any row-selection/permutation isometry $P^\dagger P = I_{\mathbb{C}^8}$ yields an exact
$8 \times 4$ ZEF suffix isometry $S_1(P)^\dagger S_1(P) = I_{\mathbb{C}^4}$. -/
theorem adjoint_comp_clusterOneZefSuffixEncoderOfPerm {P : QubitSpace 3 →ₗ[ℂ] QubitSpace 3}
    (hP : P.adjoint ∘ₗ P = LinearMap.id) :
    (clusterOneZefSuffixEncoderOfPerm P).adjoint ∘ₗ clusterOneZefSuffixEncoderOfPerm P =
      LinearMap.id :=
  adjoint_comp_zefEncoder hP adjoint_comp_huffmanFourZefMatrix clusterOneEigenMatrix_comp_adjoint

/-- Any row-selection/permutation isometry $P^\dagger P = I_{\mathbb{C}^8}$ yields an exact
$8 \times 4$ ZEF suffix isometry $S_2(P)^\dagger S_2(P) = I_{\mathbb{C}^4}$. -/
theorem adjoint_comp_clusterTwoZefSuffixEncoderOfPerm {P : QubitSpace 3 →ₗ[ℂ] QubitSpace 3}
    (hP : P.adjoint ∘ₗ P = LinearMap.id) :
    (clusterTwoZefSuffixEncoderOfPerm P).adjoint ∘ₗ clusterTwoZefSuffixEncoderOfPerm P =
      LinearMap.id :=
  adjoint_comp_zefEncoder hP adjoint_comp_huffmanFourZefMatrix clusterTwoEigenMatrix_comp_adjoint

/-- Exact isometry $(S_1^{\mathrm{ZEF}})^\dagger S_1^{\mathrm{ZEF}} = I_{\mathbb{C}^4}$
(Table II, row $S_1$, $8 \times 4$). -/
@[simp, grind =]
theorem adjoint_comp_clusterOneZefSuffixEncoder :
    clusterOneZefSuffixEncoder.adjoint ∘ₗ clusterOneZefSuffixEncoder = LinearMap.id :=
  adjoint_comp_clusterOneZefSuffixEncoderOfPerm (by simp)

/-- Exact zero isometry error $\epsilon_{\mathrm{iso}}(S_1^{\mathrm{ZEF}}) = 0$
(Table II, row $S_1$, $8 \times 4$). -/
@[simp, grind =]
theorem isometryError_clusterOneZefSuffixEncoder :
    isometryError clusterOneZefSuffixEncoder = 0 :=
  (isometryError_eq_zero_iff clusterOneZefSuffixEncoder).mpr
    adjoint_comp_clusterOneZefSuffixEncoder

/-- Exact isometry $(S_2^{\mathrm{ZEF}})^\dagger S_2^{\mathrm{ZEF}} = I_{\mathbb{C}^4}$
(Table II, row $S_2$, $8 \times 4$). -/
@[simp, grind =]
theorem adjoint_comp_clusterTwoZefSuffixEncoder :
    clusterTwoZefSuffixEncoder.adjoint ∘ₗ clusterTwoZefSuffixEncoder = LinearMap.id :=
  adjoint_comp_clusterTwoZefSuffixEncoderOfPerm (by simp)

/-- Exact zero isometry error $\epsilon_{\mathrm{iso}}(S_2^{\mathrm{ZEF}}) = 0$
(Table II, row $S_2$, $8 \times 4$). -/
@[simp, grind =]
theorem isometryError_clusterTwoZefSuffixEncoder :
    isometryError clusterTwoZefSuffixEncoder = 0 :=
  (isometryError_eq_zero_iff clusterTwoZefSuffixEncoder).mpr
    adjoint_comp_clusterTwoZefSuffixEncoder

/-- ZEF Cluster 1 hierarchical encoder
$\widehat{C}_1^{\mathrm{ZEF}} = |\kappa_1\rangle \otimes S_1^{\mathrm{ZEF}} :
\mathbb{C}^4 \to_{\mathbb{C}} \mathbb{C}^2 \otimes \mathbb{C}^8 \cong \mathbb{C}^{16}$
(Table II, row $\widehat{C}_1$, size $16 \times 4$). -/
@[expose] def clusterOneZefHierarchicalEncoder :
    EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] PrefixSuffixSpace (Fin 2) (Fin 3 → Bool) :=
  localClusterEncoder (espClusterPrefix 0) clusterOneZefSuffixEncoder

/-- Definitional expansion of `clusterOneZefHierarchicalEncoder`. -/
lemma clusterOneZefHierarchicalEncoder_def :
    clusterOneZefHierarchicalEncoder =
      localClusterEncoder (espClusterPrefix 0) clusterOneZefSuffixEncoder := rfl

/-- ZEF Cluster 2 hierarchical encoder
$\widehat{C}_2^{\mathrm{ZEF}} = |\kappa_2\rangle \otimes S_2^{\mathrm{ZEF}} :
\mathbb{C}^4 \to_{\mathbb{C}} \mathbb{C}^2 \otimes \mathbb{C}^8 \cong \mathbb{C}^{16}$
(Table II, row $\widehat{C}_2$, size $16 \times 4$). -/
@[expose] def clusterTwoZefHierarchicalEncoder :
    EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] PrefixSuffixSpace (Fin 2) (Fin 3 → Bool) :=
  localClusterEncoder (espClusterPrefix 1) clusterTwoZefSuffixEncoder

/-- Definitional expansion of `clusterTwoZefHierarchicalEncoder`. -/
lemma clusterTwoZefHierarchicalEncoder_def :
    clusterTwoZefHierarchicalEncoder =
      localClusterEncoder (espClusterPrefix 1) clusterTwoZefSuffixEncoder := rfl

/-- Exact isometry $(\widehat{C}_1^{\mathrm{ZEF}})^\dagger \widehat{C}_1^{\mathrm{ZEF}} =
I_{\mathbb{C}^4}$ ($16 \times 4$). -/
@[simp, grind =]
theorem adjoint_comp_clusterOneZefHierarchicalEncoder :
    clusterOneZefHierarchicalEncoder.adjoint ∘ₗ clusterOneZefHierarchicalEncoder = LinearMap.id :=
  localClusterDecoder_comp_localClusterEncoder (isNormalizedState_espClusterPrefix 0)
    adjoint_comp_clusterOneZefSuffixEncoder

/-- Exact isometry $(\widehat{C}_2^{\mathrm{ZEF}})^\dagger \widehat{C}_2^{\mathrm{ZEF}} =
I_{\mathbb{C}^4}$ ($16 \times 4$). -/
@[simp, grind =]
theorem adjoint_comp_clusterTwoZefHierarchicalEncoder :
    clusterTwoZefHierarchicalEncoder.adjoint ∘ₗ clusterTwoZefHierarchicalEncoder = LinearMap.id :=
  localClusterDecoder_comp_localClusterEncoder (isNormalizedState_espClusterPrefix 1)
    adjoint_comp_clusterTwoZefSuffixEncoder

/-- Exact zero isometry error $\epsilon_{\mathrm{iso}}(\widehat{C}_1^{\mathrm{ZEF}}) = 0$
(Table II, row $\widehat{C}_1$, $16 \times 4$). -/
@[simp, grind =]
theorem isometryError_clusterOneZefHierarchicalEncoder :
    isometryError clusterOneZefHierarchicalEncoder = 0 :=
  isometryError_localClusterEncoder_eq_zero (isNormalizedState_espClusterPrefix 0)
    adjoint_comp_clusterOneZefSuffixEncoder

/-- Exact zero isometry error $\epsilon_{\mathrm{iso}}(\widehat{C}_2^{\mathrm{ZEF}}) = 0$
(Table II, row $\widehat{C}_2$, $16 \times 4$). -/
@[simp, grind =]
theorem isometryError_clusterTwoZefHierarchicalEncoder :
    isometryError clusterTwoZefHierarchicalEncoder = 0 :=
  isometryError_localClusterEncoder_eq_zero (isNormalizedState_espClusterPrefix 1)
    adjoint_comp_clusterTwoZefSuffixEncoder

/-- Every Cluster 1 node state $|v_{i, 1}\rangle$ ($i \in \mathrm{Fin}\,7$) achieves unit recovery
fidelity $F(v_{i, 1}) = 1$ under the $16 \times 4$ ZEF encoder $\widehat{C}_1^{\mathrm{ZEF}}$. -/
theorem recoveryFidelity_clusterOneZefState (i : Fin 7) :
    recoveryFidelity clusterOneZefHierarchicalEncoder (clusterOneState i) = 1 :=
  recoveryFidelity_localClusterEncoder_eq_one (isNormalizedState_espClusterPrefix 0)
    adjoint_comp_clusterOneZefSuffixEncoder (isNormalizedState_clusterOneState i)

/-- Every Cluster 2 node state $|v_{i, 2}\rangle$ ($i \in \mathrm{Fin}\,5$) achieves unit recovery
fidelity $F(v_{i, 2}) = 1$ under the $16 \times 4$ ZEF encoder $\widehat{C}_2^{\mathrm{ZEF}}$. -/
theorem recoveryFidelity_clusterTwoZefState (i : Fin 5) :
    recoveryFidelity clusterTwoZefHierarchicalEncoder (clusterTwoState i) = 1 :=
  recoveryFidelity_localClusterEncoder_eq_one (isNormalizedState_espClusterPrefix 1)
    adjoint_comp_clusterTwoZefSuffixEncoder (isNormalizedState_clusterTwoState i)

/-- Cross-cluster orthogonality in the $16$-dimensional ZEF register $\mathbb{C}^{16}$. -/
@[simp, grind =]
theorem inner_clusterOneZefHierarchicalEncoder_clusterTwoZefHierarchicalEncoder
    (u w : EuclideanSpace ℂ (Fin 4)) :
    ⟪clusterOneZefHierarchicalEncoder u, clusterTwoZefHierarchicalEncoder w⟫_ℂ = 0 :=
  inner_localClusterEncoder_espClusterPrefix_zero_one
    clusterOneZefSuffixEncoder clusterTwoZefSuffixEncoder u w

/-- ZEF suffix encoder family $(S_1^{\mathrm{ZEF}}, S_2^{\mathrm{ZEF}})$ for Clusters 1 and 2. -/
@[expose] def twoClusterZefSuffix : (j : Fin 2) → EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] QubitSpace 3
  | 0 => clusterOneZefSuffixEncoder
  | 1 => clusterTwoZefSuffixEncoder

@[simp, grind =] lemma twoClusterZefSuffix_zero :
    twoClusterZefSuffix 0 = clusterOneZefSuffixEncoder := rfl

@[simp, grind =] lemma twoClusterZefSuffix_one :
    twoClusterZefSuffix 1 = clusterTwoZefSuffixEncoder := rfl

/-- Each ZEF suffix encoder in `twoClusterZefSuffix` is an exact $8 \times 4$ isometry. -/
theorem adjoint_comp_twoClusterZefSuffix (j : Fin 2) :
    (twoClusterZefSuffix j).adjoint ∘ₗ twoClusterZefSuffix j = LinearMap.id := by
  fin_cases j
  · exact adjoint_comp_clusterOneZefSuffixEncoder
  · exact adjoint_comp_clusterTwoZefSuffixEncoder

/-- Combined-space ZEF hierarchical encoder
$\widehat{C}^{\mathrm{ZEF}} = \widehat{C}_1^{\mathrm{ZEF}} + \widehat{C}_2^{\mathrm{ZEF}} :
\mathbb{C}^4 \oplus \mathbb{C}^4 \to_{\mathbb{C}} \mathbb{C}^2 \otimes \mathbb{C}^8 \cong
\mathbb{C}^{16}$ (Table II, row $\widehat{C}$, size $16 \times 8$). -/
@[expose] def twoClusterZefCombinedEncoder :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 4)) →ₗ[ℂ]
      PrefixSuffixSpace (Fin 2) (Fin 3 → Bool) :=
  hierarchicalCombinedEncoder twoClusterPrefix twoClusterZefSuffix

/-- Definitional expansion of `twoClusterZefCombinedEncoder`. -/
lemma twoClusterZefCombinedEncoder_def :
    twoClusterZefCombinedEncoder =
      hierarchicalCombinedEncoder twoClusterPrefix twoClusterZefSuffix := rfl

/-- Exact isometry $(\widehat{C}^{\mathrm{ZEF}})^\dagger \widehat{C}^{\mathrm{ZEF}} =
I_{\mathbb{C}^4 \oplus \mathbb{C}^4}$ ($16 \times 8$). -/
@[simp, grind =]
theorem adjoint_comp_twoClusterZefCombinedEncoder :
    twoClusterZefCombinedEncoder.adjoint ∘ₗ twoClusterZefCombinedEncoder = LinearMap.id :=
  hierarchicalCombinedDecoder_comp_hierarchicalCombinedEncoder
    orthonormal_twoClusterPrefix adjoint_comp_twoClusterZefSuffix

/-- Exact zero isometry error $\epsilon_{\mathrm{iso}}(\widehat{C}^{\mathrm{ZEF}}) = 0$
(Table II, row $\widehat{C}$, $16 \times 8$). -/
@[simp, grind =]
theorem isometryError_twoClusterZefCombinedEncoder :
    isometryError twoClusterZefCombinedEncoder = 0 :=
  isometryError_hierarchicalCombinedEncoder_eq_zero
    orthonormal_twoClusterPrefix adjoint_comp_twoClusterZefSuffix

/-- Any normalized global source state $v \in \mathbb{C}^4 \oplus \mathbb{C}^4$ achieves unit
recovery fidelity $F(v) = 1$ under the $16 \times 8$ ZEF encoder $\widehat{C}^{\mathrm{ZEF}}$. -/
theorem recoveryFidelity_twoClusterZefCombinedEncoder
    {v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 4))} (hv : IsNormalizedState v) :
    recoveryFidelity twoClusterZefCombinedEncoder v = 1 :=
  recoveryFidelity_hierarchicalCombinedEncoder_eq_one
    orthonormal_twoClusterPrefix adjoint_comp_twoClusterZefSuffix hv

/-- The encoded Cluster 3 ESP prefix $|\kappa_3\rangle = K|v_{\mathrm{e}, 3}\rangle$ differs
from the unencoded source state $|v_{\mathrm{e}, 3}\rangle = \frac{1}{\sqrt{2}}(|0\rangle +
|1\rangle)$ printed in the encoded column of Table I row 13: the source expectation
$\langle v_{\mathrm{e}, 3}, \rho_{\mathrm{e}} v_{\mathrm{e}, 3}\rangle = 3/5$, whereas
$\kappa_3 = v_{\mathrm{e}, 3}$ would imply equal weights on $|\omega_1\rangle$ and
$|\omega_2\rangle$ and hence expectation $(\lambda_1 + \lambda_2)/2 = 1/2$. -/
theorem espClusterPrefix_two_ne_espState_two :
    espClusterPrefix 2 ≠ espState 2 := by
  intro heq
  let c₀ : ℂ := ⟪espEigenvec 0, espState 2⟫_ℂ
  let c₁ : ℂ := ⟪espEigenvec 1, espState 2⟫_ℂ
  have hc_eq : c₀ = c₁ := by
    have h01 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0 - x.ofLp 1) heq
    have hs01 : (espState 2).ofLp 0 - (espState 2).ofLp 1 = 0 := by
      simp [espState_two_apply]
    have hp0 : (espClusterPrefix 2).ofLp 0 = c₀ := by
      simp [c₀, espClusterPrefix_def, espPrefixEncoder_def, basisCodeIsometry_apply,
        Fin.sum_univ_two]
    have hp1 : (espClusterPrefix 2).ofLp 1 = c₁ := by
      simp [c₁, espClusterPrefix_def, espPrefixEncoder_def, basisCodeIsometry_apply,
        Fin.sum_univ_two]
    rw [hs01, hp0, hp1] at h01
    exact sub_eq_zero.mp h01
  have hnorm_sum : ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 = 1 := by
    have h1 : ‖espClusterPrefix 2‖ ^ 2 = 1 := by
      rw [(isNormalizedState_espClusterPrefix 2).norm_eq_one, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    have hp0 : (espClusterPrefix 2).ofLp 0 = c₀ := by
      simp [c₀, espClusterPrefix_def, espPrefixEncoder_def, basisCodeIsometry_apply,
        Fin.sum_univ_two]
    have hp1 : (espClusterPrefix 2).ofLp 1 = c₁ := by
      simp [c₁, espClusterPrefix_def, espPrefixEncoder_def, basisCodeIsometry_apply,
        Fin.sum_univ_two]
    simpa [hp0, hp1] using h1
  have hc_sq : ‖c₀‖ ^ 2 = 1 / 2 ∧ ‖c₁‖ ^ 2 = 1 / 2 := by
    rw [hc_eq] at hnorm_sum
    have h1 : ‖c₁‖ ^ 2 = 1 / 2 := by linarith
    exact ⟨by rw [hc_eq]; exact h1, h1⟩
  have hexp_eig : ⟪espState 2, espSourceDensity (espState 2)⟫_ℂ =
      ((espEigenval₁ + espEigenval₂ : ℝ) : ℂ) / 2 := by
    have hdecomp : espState 2 = c₀ • espEigenvec 0 + c₁ • espEigenvec 1 := by
      have hid := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        f (espState 2)) adjoint_comp_espPrefixEncoder
      have hK : espPrefixEncoder (espState 2) =
          c₀ • EuclideanSpace.basisFun (Fin 2) ℂ 0 +
            c₁ • EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
        simp [c₀, c₁, espPrefixEncoder_def, basisCodeIsometry_apply, Fin.sum_univ_two]
      have hKadj : espPrefixEncoder.adjoint =
          basisCodeIsometry (EuclideanSpace.basisFun (Fin 2) ℂ) espEigenvec := by
        rw [espPrefixEncoder_def]
        exact adjoint_basisCodeIsometry espEigenvec (EuclideanSpace.basisFun (Fin 2) ℂ)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hK, hKadj, map_add, map_smul,
        basisCodeIsometry_apply_basis (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal] at hid
      exact hid.symm
    have heig0 := espSourceDensity_espEigenvec_zero
    have heig1 := espSourceDensity_espEigenvec_one
    have hρ : espSourceDensity (espState 2) =
        (c₀ * (espEigenval₁ : ℂ)) • espEigenvec 0 +
          (c₁ * (espEigenval₂ : ℂ)) • espEigenvec 1 := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul, heig0, heig1, smul_smul, smul_smul]
    rw [hρ]
    conv_lhs => rw [hdecomp]
    have horth := orthonormal_espEigenvec
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    have h00 : ⟪espEigenvec 0, espEigenvec 0⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, horth.1 0]; simp
    have h11 : ⟪espEigenvec 1, espEigenvec 1⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, horth.1 1]; simp
    have h01 : ⟪espEigenvec 0, espEigenvec 1⟫_ℂ = 0 := horth.2 (by decide)
    have h10 : ⟪espEigenvec 1, espEigenvec 0⟫_ℂ = 0 := horth.2 (by decide)
    rw [h00, h11, h01, h10]
    have hm0 : starRingEnd ℂ c₀ * (c₀ * (espEigenval₁ : ℂ)) =
        ((‖c₀‖ ^ 2 * espEigenval₁ : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.conj_mul']
      push_cast; rfl
    have hm1 : starRingEnd ℂ c₁ * (c₁ * (espEigenval₂ : ℂ)) =
        ((‖c₁‖ ^ 2 * espEigenval₂ : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.conj_mul']
      push_cast; rfl
    simp only [mul_zero, mul_one, add_zero, zero_add]
    rw [mul_comm (c₀ * _), hm0, mul_comm (c₁ * _), hm1, hc_sq.1, hc_sq.2]
    push_cast
    ring
  rw [espEigenval₁_add_espEigenval₂] at hexp_eig
  have hexp_direct : ⟪espState 2, espSourceDensity (espState 2)⟫_ℂ = (3 / 5 : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, espSourceDensity_apply_zero, espSourceDensity_apply_one]
    simp only [RCLike.inner_apply, espState_two_apply, map_inv₀, Complex.conj_ofReal]
    have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv]
      have hm : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [hm]
    linear_combination (norm := ring) (6 / 5 : ℂ) * hsqrt
  rw [hexp_direct] at hexp_eig
  norm_num at hexp_eig

end SectionSixZef

attribute [nolint defsWithUnderscore]
  zefPadBitstring zefFockToQubit zefBasisMatrix zefCodewordMatrix huffmanFourZefMatrix
  clusterOneEigenMatrix clusterTwoEigenMatrix clusterOneZefSuffixEncoderOfPerm
  clusterOneZefSuffixEncoder clusterTwoZefSuffixEncoderOfPerm clusterTwoZefSuffixEncoder
  clusterOneZefHierarchicalEncoder clusterTwoZefHierarchicalEncoder twoClusterZefSuffix
  twoClusterZefCombinedEncoder

end Papers.arxiv_2607_23510

end
