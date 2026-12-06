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

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Quantum Message Spaces, Isometric Address Encoders, and Prefix-Free Fock Concatenation

This module formalizes Section IV-A ("Quantum Message Space"), Section IV-B Part 1 ("Encoder"),
and Section V Observations 1–3 ("Encoding Procedure": visible coding, prefix-free codewords in
bounded Fock space, and length-eigenstate isometric concatenation) of Dick Maryopi,
*Lossless Address Coding for Quantum Networks* (`arXiv:2607.23510`).

1. **Multi-qubit message spaces and the bounded quantum bitstring Fock space**
   ($\mathcal{H}^{\otimes \ell}$ and $\mathcal{H}^{\oplus \ell_{\max}} :=
   \bigoplus_{\ell=0}^{\ell_{\max}} \mathcal{H}^{\otimes \ell}$, Equations (11)–(15)):
   - Orthonormal basis `qubitKetBasis ℓ` on `QubitSpace ℓ` and completeness
     `span_range_ket : Submodule.span ℂ (Set.range (ket (n := ℓ))) = ⊤`.
   - Bounded bitstrings `BoundedBitstring ℓ_max`, sigma-type equivalence
     `boundedBitstringEquivSigma`, cardinality formula
     `card_boundedBitstring : Fintype.card (BoundedBitstring ℓ_max) =
     ∑ ℓ ∈ Finset.range (ℓ_max + 1), 2 ^ ℓ`, and the vacuum/empty bitstring `emptyBitstring`.
   - Bounded Fock space `BoundedFockSpace ℓ_max`, computational basis kets `fockKet`, orthonormal
     basis `fockKetBasis`, and the isometric sector embedding
     `blockEmbed : QubitSpace ℓ →ₗᵢ[ℂ] BoundedFockSpace ℓ_max` with distinct-sector orthogonality
     `inner_blockEmbed_eq_zero_of_ne` and direct-sum completeness `iSup_range_blockEmbed_eq_top`.
2. **General isometric quantum address encoder** ($C := \sum_{\omega \in \mathcal{B}_V^r}
   |c(\omega)\rangle\langle\omega|$, Equations (10), (16)–(19)):
   - Linear encoding operator `quantumCodeEncoder b c : V_H →ₗ[ℂ] A_H` and bundled linear isometry
     `quantumCodeLinearIsometry b hc : V_H →ₗᵢ[ℂ] A_H`.
   - Basis action `quantumCodeEncoder_apply_basis`, inner-product preservation
     `inner_quantumCodeEncoder`, norm preservation `norm_quantumCodeEncoder`, state normalization
     `isNormalizedState_quantumCodeEncoder`, injectivity `injective_quantumCodeEncoder` and
     distinctness `quantumCodeEncoder_ne_of_ne`.
   - Explicit adjoint formula `adjoint_quantumCodeEncoder_apply`, left-inverse identity
     `adjoint_comp_quantumCodeEncoder` ($C^\dagger C = I_{\mathcal{V}}$), range projection identity
     `quantumCodeEncoder_comp_adjoint_apply_encode`, self-adjoint projection property
     `isStarProjection_quantumCodeEncoder_comp_adjoint` ($C C^\dagger = \Pi_{\mathcal{A}}$), and
     range identification `range_quantumCodeEncoder_comp_adjoint`.
3. **Visible coding, prefix-free Fock states, and length-eigenstate concatenation**
   (Section V Observations 1–3):
   - Observation 1: `VisibleQuantumSource` ensemble $\{p(v_i), |v_i\rangle\}_{v_i \in V}$ with
     strictly positive probabilities summing to $1$, canonical multi-qubit instantiation
     `uniformVisibleQuantumSource`, and isometric visible encoding `VisibleQuantumSource.encode`.
   - Observation 2: Prefix-free codeword orthogonality `orthonormal_fockKet_of_isPrefixFreeCode`
     and arbitrary-suffix concatenation separation `append_ne_append_of_isPrefixFreeCode` and
     `inner_fockKet_append_eq_zero_of_isPrefixFreeCode`.
   - Observation 3: Fock length observable `fockLengthOp`, length-eigenstate predicate
     `IsLengthEigenstate`, basis and sector eigenstate theorems `isLengthEigenstate_fockKet` and
     `isLengthEigenstate_blockEmbed`, support characterization
     `isLengthEigenstate_iff_support_length`, quantum bitstring concatenation operator
     `fockConcatOp`, Müller–Rogers Lemma 2.5 isometric concatenation
     `inner_fockConcatOp_of_isLengthEigenstate` and
     `adjoint_comp_fockConcatOp_of_isLengthEigenstate`, and hypothesis-sharpness counterexample
     `exists_not_isometry_fockConcatOp` when the first state is not a length eigenstate.

## Main declarations

- `Papers.arxiv_2607_23510.qubitKetBasis`, `Papers.arxiv_2607_23510.span_range_ket`:
  computational orthonormal basis on `QubitSpace ℓ` and its span completeness.
- `Papers.arxiv_2607_23510.BoundedBitstring`, `Papers.arxiv_2607_23510.boundedBitstringEquivSigma`,
  `Papers.arxiv_2607_23510.card_boundedBitstring`, `Papers.arxiv_2607_23510.emptyBitstring`,
  `Papers.arxiv_2607_23510.BoundedFockSpace`, `Papers.arxiv_2607_23510.fockKet`,
  `Papers.arxiv_2607_23510.fockKetBasis`:
  bounded quantum bitstrings of length $\le \ell_{\max}$, exact cardinality
  $\sum_{\ell=0}^{\ell_{\max}} 2^\ell$, bounded Fock Hilbert space
  $\mathcal{H}^{\oplus \ell_{\max}}$, and basis kets.
- `Papers.arxiv_2607_23510.bitstringToBounded`, `Papers.arxiv_2607_23510.blockEmbed`,
  `blockEmbed_ket`, `inner_blockEmbed_eq_zero_of_ne`,
  `Papers.arxiv_2607_23510.iSup_range_blockEmbed_eq_top`:
  isometric embedding of each fixed-length $n$-qubit space $\mathcal{H}^{\otimes \ell}$ into
  $\mathcal{H}^{\oplus \ell_{\max}}$, mutual orthogonality of distinct length sectors, and span
  completeness of the direct sum.
- `Papers.arxiv_2607_23510.quantumCodeEncoder`, `Papers.arxiv_2607_23510.quantumCodeLinearIsometry`,
  `Papers.arxiv_2607_23510.quantumCodeEncoder_apply_basis`,
  `inner_quantumCodeEncoder`, `injective_quantumCodeEncoder`,
  `Papers.arxiv_2607_23510.adjoint_quantumCodeEncoder_apply`,
  `Papers.arxiv_2607_23510.adjoint_comp_quantumCodeEncoder`,
  `Papers.arxiv_2607_23510.isStarProjection_quantumCodeEncoder_comp_adjoint`,
  `Papers.arxiv_2607_23510.range_quantumCodeEncoder_comp_adjoint`:
  Boström-style isometric quantum code encoder $C = \sum_\omega |c(\omega)\rangle\langle\omega|$,
  its adjoint $C^\dagger$, $C^\dagger C = I_{\mathcal{V}}$, and $C C^\dagger = \Pi_{\mathcal{A}}$.
- `VisibleQuantumSource`, `uniformVisibleQuantumSource`,
  `Papers.arxiv_2607_23510.VisibleQuantumSource.encode`:
  visible quantum source ensemble and isometric visible address encoding.
- `Papers.arxiv_2607_23510.boundedBitstringAppend`,
  `Papers.arxiv_2607_23510.orthonormal_fockKet_of_isPrefixFreeCode`,
  `Papers.arxiv_2607_23510.append_ne_append_of_isPrefixFreeCode`,
  `Papers.arxiv_2607_23510.inner_fockKet_append_eq_zero_of_isPrefixFreeCode`:
  orthogonality of prefix-free codewords and arbitrary suffix extensions in bounded Fock space.
- `Papers.arxiv_2607_23510.fockLengthOp`, `Papers.arxiv_2607_23510.IsLengthEigenstate`,
  `Papers.arxiv_2607_23510.isLengthEigenstate_fockKet`,
  `Papers.arxiv_2607_23510.isLengthEigenstate_iff_support_length`,
  `Papers.arxiv_2607_23510.fockConcatOp`,
  `Papers.arxiv_2607_23510.inner_fockConcatOp_of_isLengthEigenstate`,
  `Papers.arxiv_2607_23510.adjoint_comp_fockConcatOp_of_isLengthEigenstate`,
  `Papers.arxiv_2607_23510.exists_not_isometry_fockConcatOp`:
  length observable, length eigenstates, quantum bitstring concatenation, Müller–Rogers Lemma 2.5,
  and sharpness of the length-eigenstate requirement.

## Source correspondence

- `mainDoc.tex`:
  - Section IV, Equation (10):
    `inner_quantumCodeEncoder`, `VisibleQuantumSource.inner_encode_quantumCodeEncoder`
  - Section IV-A, Equations (10)–(15):
    `qubitKetBasis`, `qubitKetBasis_def`, `qubitKetBasis_apply`, `coe_qubitKetBasis`,
    `qubitKetBasis_repr_apply`, `span_range_ket`, `BoundedBitstring`,
    `boundedBitstringEquivSigma`, `card_boundedBitstring`, `emptyBitstring`,
    `emptyBitstring_def`, `emptyBitstring_val`, `emptyBitstring_length`, `BoundedFockSpace`,
    `fockKet`, `fockKet_def`, `fockKet_apply`, `inner_fockKet_left`, `inner_fockKet_right`,
    `inner_fockKet_fockKet`, `inner_fockKet_self`, `inner_fockKet_of_ne`, `fockKet_eq_basisFun`,
    `orthonormal_fockKet`, `norm_fockKet`, `isNormalizedState_fockKet`, `fockKet_ne_zero`,
    `fockKet_injective`, `fockKet_inj`, `fockKetBasis`, `fockKetBasis_def`, `fockKetBasis_apply`,
    `bitstringToBounded`, `bitstringToBounded_def`, `bitstringToBounded_val`,
    `bitstringToBounded_length`, `bitstringToBounded_injective`, `blockEmbedLinear`,
    `blockEmbedLinear_def`, `blockEmbedLinear_apply`, `blockEmbedLinear_ket`,
    `inner_blockEmbedLinear_same`, `inner_blockEmbedLinear_eq_zero_of_ne`, `blockEmbed`,
    `blockEmbed_apply`, `blockEmbed_toLinearMap`, `blockEmbed_ket`,
    `inner_blockEmbed_eq_zero_of_ne`, `iSup_range_blockEmbed_eq_top`
  - Section IV-B, Equations (15)–(19):
    `orthonormal_inner_eq_ite`, `quantumCodeEncoder`, `quantumCodeEncoder_def`,
    `quantumCodeEncoder_apply`, `quantumCodeEncoder_apply_basis`, `inner_quantumCodeEncoder`,
    `norm_quantumCodeEncoder`, `isNormalizedState_quantumCodeEncoder_iff`,
    `isNormalizedState_quantumCodeEncoder`, `quantumCodeLinearIsometry`,
    `quantumCodeLinearIsometry_apply`, `quantumCodeLinearIsometry_toLinearMap`,
    `injective_quantumCodeEncoder`, `quantumCodeEncoder_ne_of_ne`,
    `adjoint_quantumCodeEncoder_apply`, `adjoint_comp_quantumCodeEncoder`,
    `quantumCodeEncoder_comp_adjoint_apply_encode`,
    `isStarProjection_quantumCodeEncoder_comp_adjoint`,
    `range_quantumCodeEncoder_comp_adjoint`
  - Section V Observation 1:
    `VisibleQuantumSource`, `uniformVisibleQuantumSource`, `VisibleQuantumSource.encode`,
    `VisibleQuantumSource.encode_def`, `VisibleQuantumSource.encode_apply`,
    `VisibleQuantumSource.inner_encode_quantumCodeEncoder`,
    `VisibleQuantumSource.norm_encode_quantumCodeEncoder`,
    `VisibleQuantumSource.isNormalizedState_encode_quantumCodeEncoder`
  - Section V Observation 2:
    `boundedBitstringAppend`, `boundedBitstringAppend_def`, `boundedBitstringAppend_val`,
    `boundedBitstringAppend_length`, `injective_of_isPrefixFreeCode_val`,
    `orthonormal_fockKet_of_isPrefixFreeCode`, `append_ne_append_of_isPrefixFreeCode`,
    `boundedBitstringAppend_ne_of_isPrefixFreeCode`,
    `inner_fockKet_append_eq_zero_of_isPrefixFreeCode`
  - Section V Observation 3:
    `fockLengthOp`, `fockLengthOp_def`, `fockLengthOp_apply`, `fockLengthOp_fockKet`,
    `IsLengthEigenstate`, `isLengthEigenstate_def`, `isLengthEigenstate_iff`,
    `isLengthEigenstate_fockKet`, `isLengthEigenstate_iff_support_length`,
    `IsLengthEigenstate.ofLp_eq_zero_of_length_ne`, `isLengthEigenstate_blockEmbed`,
    `fockConcatOp`, `fockConcatOp_def`, `fockConcatOp_apply`, `fockConcatOp_fockKet`,
    `fockConcatOp_add_left`, `fockConcatOp_smul_left`,
    `boundedBitstringAppend_eq_iff_of_length_eq`, `inner_fockConcatOp_of_isLengthEigenstate`,
    `norm_fockConcatOp_of_isLengthEigenstate`, `adjoint_comp_fockConcatOp_of_isLengthEigenstate`,
    `exists_not_isometry_fockConcatOp`
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2607_23510

open QuantumInformation

/-! ### 1. Multi-Qubit Computational Basis and Bounded Quantum Bitstring Fock Space -/

section QuantumMessageSpace

/-- The canonical computational orthonormal basis $\mathcal{B}^\ell = \{|\omega\rangle :
\omega \in \{0, 1\}^\ell\}$ on the $\ell$-qubit message Hilbert space
`QubitSpace ℓ = EuclideanSpace ℂ (Fin ℓ → Bool)`. -/
@[expose] def qubitKetBasis (ℓ : ℕ) : OrthonormalBasis (Fin ℓ → Bool) ℂ (QubitSpace ℓ) :=
  EuclideanSpace.basisFun (Fin ℓ → Bool) ℂ

/-- Definitional identification of `qubitKetBasis ℓ` with `EuclideanSpace.basisFun`. -/
lemma qubitKetBasis_def (ℓ : ℕ) :
    qubitKetBasis ℓ = EuclideanSpace.basisFun (Fin ℓ → Bool) ℂ :=
  rfl

/-- Evaluating `qubitKetBasis ℓ` at a bitstring $x : \mathrm{Fin}\,\ell \to \mathrm{Bool}$ gives
the computational basis ket $|x\rangle$. -/
@[simp, grind =]
lemma qubitKetBasis_apply (ℓ : ℕ) (x : Fin ℓ → Bool) :
    qubitKetBasis ℓ x = ket x := by
  rw [qubitKetBasis_def, ← ket_eq_basisFun]

/-- Function-level identification of `qubitKetBasis ℓ` with `ket`. -/
@[simp]
lemma coe_qubitKetBasis (ℓ : ℕ) :
    ⇑(qubitKetBasis ℓ) = ket (n := ℓ) :=
  funext (qubitKetBasis_apply ℓ)

/-- Coordinates of a state $\psi \in \mathrm{QubitSpace}(\ell)$ in the computational basis
`qubitKetBasis ℓ` agree with $\psi.\mathrm{ofLp}$. -/
@[simp, grind =]
lemma qubitKetBasis_repr_apply (ℓ : ℕ) (ψ : QubitSpace ℓ) (x : Fin ℓ → Bool) :
    (qubitKetBasis ℓ).repr ψ x = ψ.ofLp x :=
  rfl

/-- The $\ell$-qubit message space $\mathcal{H}^{\otimes \ell} = \mathrm{QubitSpace}(\ell)$ equals
the $\mathbb{C}$-linear span of the computational basis $\mathcal{B}^\ell$. -/
theorem span_range_ket (ℓ : ℕ) :
    Submodule.span ℂ (Set.range (ket (n := ℓ))) = ⊤ := by
  rw [← coe_qubitKetBasis ℓ, ← (qubitKetBasis ℓ).coe_toBasis, (qubitKetBasis ℓ).toBasis.span_eq]

/-- A bounded binary bitstring of length at most $\ell_{\max}$, indexing the computational basis of
the bounded quantum bitstring Fock space $\mathcal{H}^{\oplus \ell_{\max}} =
\bigoplus_{\ell=0}^{\ell_{\max}} \mathcal{H}^{\otimes \ell}$. -/
abbrev BoundedBitstring (ℓ_max : ℕ) : Type :=
  { w : List Bool // w.length ≤ ℓ_max }

/-- Canonical equivalence decomposing a bounded bitstring of length $\le \ell_{\max}$ into its
length sector $\ell \in \mathrm{Fin}(\ell_{\max} + 1)$ and fixed-length bitstring
$x : \mathrm{Fin}\,\ell \to \mathrm{Bool}$. -/
def boundedBitstringEquivSigma (ℓ_max : ℕ) :
    BoundedBitstring ℓ_max ≃ Σ ℓ : Fin (ℓ_max + 1), (Fin ℓ.1 → Bool) where
  toFun w := ⟨⟨w.1.length, Nat.lt_succ_of_le w.2⟩, fun i ↦ w.1.get i⟩
  invFun s := ⟨List.ofFn s.2, by simp [Nat.le_of_lt_succ s.1.2]⟩
  left_inv w := by
    ext1
    exact List.ofFn_get w.1
  right_inv := by
    rintro ⟨⟨ℓ, hℓ⟩, x⟩
    have hlen : (List.ofFn x).length = ℓ := List.length_ofFn
    refine Sigma.ext (Fin.ext hlen) ?_
    rw [Fin.heq_fun_iff hlen]
    intro i
    simp

instance instFintypeBoundedBitstring (ℓ_max : ℕ) : Fintype (BoundedBitstring ℓ_max) :=
  Fintype.ofEquiv (Σ ℓ : Fin (ℓ_max + 1), (Fin ℓ.1 → Bool))
    (boundedBitstringEquivSigma ℓ_max).symm

/-- The number of bounded binary bitstrings of length at most $\ell_{\max}$ equals
$\sum_{\ell=0}^{\ell_{\max}} 2^\ell$. -/
theorem card_boundedBitstring (ℓ_max : ℕ) :
    Fintype.card (BoundedBitstring ℓ_max) = ∑ ℓ ∈ Finset.range (ℓ_max + 1), 2 ^ ℓ := by
  rw [Fintype.card_congr (boundedBitstringEquivSigma ℓ_max), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun ℓ ↦ 2 ^ ℓ) (ℓ_max + 1)

/-- The empty bitstring (vacuum sector $\ell = 0$) in `BoundedBitstring ℓ_max`. -/
@[expose] def emptyBitstring (ℓ_max : ℕ) : BoundedBitstring ℓ_max :=
  ⟨[], Nat.zero_le _⟩

/-- Definitional expansion of `emptyBitstring`. -/
lemma emptyBitstring_def (ℓ_max : ℕ) :
    emptyBitstring ℓ_max = ⟨[], Nat.zero_le _⟩ :=
  rfl

/-- Underlying list of `emptyBitstring ℓ_max`. -/
@[simp, grind =]
lemma emptyBitstring_val (ℓ_max : ℕ) :
    (emptyBitstring ℓ_max).1 = [] :=
  rfl

/-- The length of `emptyBitstring ℓ_max` is $0$. -/
@[simp, grind =]
lemma emptyBitstring_length (ℓ_max : ℕ) :
    (emptyBitstring ℓ_max).1.length = 0 :=
  rfl

/-- The bounded quantum bitstring Fock space
$\mathcal{H}^{\oplus \ell_{\max}} := \bigoplus_{\ell=0}^{\ell_{\max}} \mathcal{H}^{\otimes \ell}$,
modeled as $\ell^2(\mathrm{BoundedBitstring}\,\ell_{\max}, \mathbb{C})$. -/
abbrev BoundedFockSpace (ℓ_max : ℕ) : Type :=
  EuclideanSpace ℂ (BoundedBitstring ℓ_max)

/-- Computational basis ket $|w\rangle \in \mathcal{H}^{\oplus \ell_{\max}}$ associated with a
bounded bitstring $w \in \mathrm{BoundedBitstring}\,\ell_{\max}$. -/
@[expose] def fockKet {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) : BoundedFockSpace ℓ_max :=
  EuclideanSpace.single w 1

/-- Definitional unfolding of `fockKet w` as `EuclideanSpace.single w 1`. -/
lemma fockKet_def {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) :
    fockKet w = EuclideanSpace.single w 1 :=
  rfl

/-- Coordinate evaluation of a Fock basis ket $|w\rangle$. -/
@[simp, grind =]
lemma fockKet_apply {ℓ_max : ℕ} (w u : BoundedBitstring ℓ_max) :
    (fockKet w).ofLp u = if u = w then 1 else 0 := by
  simp [fockKet_def]

/-- Inner product with a Fock basis ket $|w\rangle$ on the left extracts the $w$-th amplitude. -/
lemma inner_fockKet_left {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) (ψ : BoundedFockSpace ℓ_max) :
    ⟪fockKet w, ψ⟫_ℂ = ψ.ofLp w := by
  rw [fockKet_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Inner product with a Fock basis ket $|w\rangle$ on the right extracts the conjugate of the
$w$-th amplitude. -/
lemma inner_fockKet_right {ℓ_max : ℕ} (ψ : BoundedFockSpace ℓ_max) (w : BoundedBitstring ℓ_max) :
    ⟪ψ, fockKet w⟫_ℂ = starRingEnd ℂ (ψ.ofLp w) := by
  rw [fockKet_def, EuclideanSpace.inner_single_right, one_mul]

/-- Orthonormality relation for Fock basis kets: $\langle w | u \rangle = \delta_{w, u}$. -/
lemma inner_fockKet_fockKet {ℓ_max : ℕ} (w u : BoundedBitstring ℓ_max) :
    ⟪fockKet w, fockKet u⟫_ℂ = if w = u then 1 else 0 := by
  rw [inner_fockKet_left, fockKet_apply, eq_comm]

/-- Self-inner product of any Fock basis ket equals $1$. -/
lemma inner_fockKet_self {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) :
    ⟪fockKet w, fockKet w⟫_ℂ = 1 := by
  rw [inner_fockKet_fockKet]
  simp

/-- Distinct Fock basis kets are orthogonal. -/
lemma inner_fockKet_of_ne {ℓ_max : ℕ} {w u : BoundedBitstring ℓ_max} (h : w ≠ u) :
    ⟪fockKet w, fockKet u⟫_ℂ = 0 := by
  rw [inner_fockKet_fockKet]
  simp [h]

/-- Identification of `fockKet w` with `EuclideanSpace.basisFun`. -/
lemma fockKet_eq_basisFun {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) :
    fockKet w = EuclideanSpace.basisFun (BoundedBitstring ℓ_max) ℂ w := by
  rw [EuclideanSpace.basisFun_apply, fockKet_def]

/-- The Fock basis kets $\{|w\rangle\}_{w \in \mathrm{BoundedBitstring}\,\ell_{\max}}$ form an
orthonormal family in `BoundedFockSpace ℓ_max`. -/
lemma orthonormal_fockKet (ℓ_max : ℕ) :
    Orthonormal ℂ (fockKet (ℓ_max := ℓ_max)) :=
  funext fockKet_eq_basisFun ▸ (EuclideanSpace.basisFun (BoundedBitstring ℓ_max) ℂ).orthonormal

/-- Every Fock basis ket $|w\rangle$ has unit norm. -/
@[simp]
lemma norm_fockKet {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) :
    ‖fockKet w‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_fockKet_self]
  simp

/-- Every Fock basis ket $|w\rangle$ is a normalized state. -/
lemma isNormalizedState_fockKet {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) :
    IsNormalizedState (fockKet w) :=
  (isNormalizedState_iff (fockKet w)).mpr (norm_fockKet w)

/-- Every Fock basis ket $|w\rangle$ is nonzero. -/
lemma fockKet_ne_zero {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) :
    fockKet w ≠ 0 :=
  (isNormalizedState_fockKet w).ne_zero

/-- The Fock basis ket map $w \mapsto |w\rangle$ is injective. -/
lemma fockKet_injective {ℓ_max : ℕ} :
    Function.Injective (fockKet (ℓ_max := ℓ_max)) :=
  funext fockKet_eq_basisFun ▸
    (EuclideanSpace.basisFun (BoundedBitstring ℓ_max) ℂ).toBasis.injective

/-- Two Fock basis kets are equal if and only if their bounded bitstrings are equal. -/
@[simp]
lemma fockKet_inj {ℓ_max : ℕ} {w u : BoundedBitstring ℓ_max} :
    fockKet w = fockKet u ↔ w = u :=
  fockKet_injective.eq_iff

/-- Canonical orthonormal basis of `BoundedFockSpace ℓ_max` indexed by `BoundedBitstring ℓ_max`. -/
@[expose] def fockKetBasis (ℓ_max : ℕ) :
    OrthonormalBasis (BoundedBitstring ℓ_max) ℂ (BoundedFockSpace ℓ_max) :=
  EuclideanSpace.basisFun (BoundedBitstring ℓ_max) ℂ

/-- Definitional identification of `fockKetBasis` with `EuclideanSpace.basisFun`. -/
lemma fockKetBasis_def (ℓ_max : ℕ) :
    fockKetBasis ℓ_max = EuclideanSpace.basisFun (BoundedBitstring ℓ_max) ℂ :=
  rfl

/-- Evaluating `fockKetBasis ℓ_max` at $w$ returns `fockKet w`. -/
@[simp, grind =]
lemma fockKetBasis_apply (ℓ_max : ℕ) (w : BoundedBitstring ℓ_max) :
    fockKetBasis ℓ_max w = fockKet w := by
  rw [fockKetBasis_def, ← fockKet_eq_basisFun]

/-- Embedding of an $\ell$-bit tuple $x : \mathrm{Fin}\,\ell \to \mathrm{Bool}$ into
`BoundedBitstring ℓ_max` when $\ell \le \ell_{\max}$. -/
@[expose] def bitstringToBounded {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) (x : Fin ℓ → Bool) :
    BoundedBitstring ℓ_max :=
  ⟨List.ofFn x, by simp [hℓ]⟩

/-- Definitional unfolding of `bitstringToBounded`. -/
lemma bitstringToBounded_def {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) (x : Fin ℓ → Bool) :
    bitstringToBounded hℓ x = ⟨List.ofFn x, by simp [hℓ]⟩ :=
  rfl

/-- Underlying list of `bitstringToBounded hℓ x`. -/
@[simp, grind =]
lemma bitstringToBounded_val {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) (x : Fin ℓ → Bool) :
    (bitstringToBounded hℓ x).1 = List.ofFn x :=
  rfl

/-- Every embedded $\ell$-bit tuple `bitstringToBounded hℓ x` has length $\ell$. -/
lemma bitstringToBounded_length {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) (x : Fin ℓ → Bool) :
    (bitstringToBounded hℓ x).1.length = ℓ := by
  simp

/-- The bitstring sector inclusion `bitstringToBounded hℓ` is injective. -/
lemma bitstringToBounded_injective {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) :
    Function.Injective (bitstringToBounded hℓ) := by
  intro x y hxy
  exact List.ofFn_injective (Subtype.ext_iff.mp hxy)

/-- Underlying $\mathbb{C}$-linear map embedding the $\ell$-qubit space
$\mathcal{H}^{\otimes \ell} = \mathrm{QubitSpace}(\ell)$ into the length-$\ell$ sector of
$\mathcal{H}^{\oplus \ell_{\max}} = \mathrm{BoundedFockSpace}(\ell_{\max})$. -/
@[expose] def blockEmbedLinear {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) :
    QubitSpace ℓ →ₗ[ℂ] BoundedFockSpace ℓ_max where
  toFun ψ := ∑ x : Fin ℓ → Bool, ψ.ofLp x • fockKet (bitstringToBounded hℓ x)
  map_add' ψ φ := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp [mul_smul, Finset.smul_sum]

/-- Definitional expansion of `blockEmbedLinear`. -/
lemma blockEmbedLinear_def {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) (ψ : QubitSpace ℓ) :
    blockEmbedLinear hℓ ψ =
      ∑ x : Fin ℓ → Bool, ψ.ofLp x • fockKet (bitstringToBounded hℓ x) :=
  rfl

/-- Action of `blockEmbedLinear hℓ` on a state $\psi \in \mathrm{QubitSpace}(\ell)$. -/
@[simp, grind =]
lemma blockEmbedLinear_apply {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) (ψ : QubitSpace ℓ) :
    blockEmbedLinear hℓ ψ =
      ∑ x : Fin ℓ → Bool, ψ.ofLp x • fockKet (bitstringToBounded hℓ x) :=
  rfl

/-- `blockEmbedLinear hℓ` sends the computational basis ket
$|x\rangle \in \mathcal{H}^{\otimes \ell}$ to $|x\rangle \in \mathcal{H}^{\oplus \ell_{\max}}$. -/
lemma blockEmbedLinear_ket {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) (x : Fin ℓ → Bool) :
    blockEmbedLinear hℓ (ket x) = fockKet (bitstringToBounded hℓ x) := by
  rw [blockEmbedLinear_apply]
  simp [ket_apply]

/-- `blockEmbedLinear hℓ` preserves complex inner products on $\mathrm{QubitSpace}(\ell)$. -/
lemma inner_blockEmbedLinear_same {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) (ψ φ : QubitSpace ℓ) :
    ⟪blockEmbedLinear hℓ ψ, blockEmbedLinear hℓ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [blockEmbedLinear_apply, blockEmbedLinear_apply, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, inner_fockKet_fockKet,
    (bitstringToBounded_injective hℓ).eq_iff]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

/-- Distinct length blocks $\ell \ne \ell'$ are mutually orthogonal in
$\mathcal{H}^{\oplus \ell_{\max}}$. -/
theorem inner_blockEmbedLinear_eq_zero_of_ne {ℓ ℓ' ℓ_max : ℕ}
    (hℓ : ℓ ≤ ℓ_max) (hℓ' : ℓ' ≤ ℓ_max) (hne : ℓ ≠ ℓ')
    (ψ : QubitSpace ℓ) (φ : QubitSpace ℓ') :
    ⟪blockEmbedLinear hℓ ψ, blockEmbedLinear hℓ' φ⟫_ℂ = 0 := by
  rw [blockEmbedLinear_apply, blockEmbedLinear_apply, sum_inner]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_fockKet_of_ne]
  · simp
  · intro hxy
    have hlen := congr_arg (fun w : BoundedBitstring ℓ_max ↦ w.1.length) hxy
    simp only [bitstringToBounded_length] at hlen
    exact hne hlen

/-- Isometric sector embedding $\mathcal{H}^{\otimes \ell} \hookrightarrow
\mathcal{H}^{\oplus \ell_{\max}}$ embedding `QubitSpace ℓ` into the length-$\ell$ subspace of
`BoundedFockSpace ℓ_max`. -/
@[expose] def blockEmbed {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) :
    QubitSpace ℓ →ₗᵢ[ℂ] BoundedFockSpace ℓ_max where
  toLinearMap := blockEmbedLinear hℓ
  norm_map' ψ := by
    change ‖blockEmbedLinear hℓ ψ‖ = ‖ψ‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (x := ψ),
      inner_blockEmbedLinear_same]

/-- Expansion of `blockEmbed hℓ ψ` as a sum over computational basis bitstrings. -/
@[simp, grind =]
lemma blockEmbed_apply {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) (ψ : QubitSpace ℓ) :
    blockEmbed hℓ ψ =
      ∑ x : Fin ℓ → Bool, ψ.ofLp x • fockKet (bitstringToBounded hℓ x) :=
  rfl

/-- Coercion of `blockEmbed hℓ` to a linear map equals `blockEmbedLinear hℓ`. -/
@[simp]
lemma blockEmbed_toLinearMap {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) :
    (blockEmbed hℓ).toLinearMap = blockEmbedLinear hℓ :=
  rfl

/-- `blockEmbed hℓ` maps the computational basis ket $|x\rangle \in \mathrm{QubitSpace}(\ell)$ to
$|x\rangle \in \mathrm{BoundedFockSpace}(\ell_{\max})$. -/
theorem blockEmbed_ket {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) (x : Fin ℓ → Bool) :
    blockEmbed hℓ (ket x) = fockKet (bitstringToBounded hℓ x) :=
  blockEmbedLinear_ket hℓ x

/-- States embedded from distinct length sectors $\ell \ne \ell'$ are mutually orthogonal in
`BoundedFockSpace ℓ_max`. -/
theorem inner_blockEmbed_eq_zero_of_ne {ℓ ℓ' ℓ_max : ℕ}
    (hℓ : ℓ ≤ ℓ_max) (hℓ' : ℓ' ≤ ℓ_max) (hne : ℓ ≠ ℓ')
    (ψ : QubitSpace ℓ) (φ : QubitSpace ℓ') :
    ⟪blockEmbed hℓ ψ, blockEmbed hℓ' φ⟫_ℂ = 0 :=
  inner_blockEmbedLinear_eq_zero_of_ne hℓ hℓ' hne ψ φ

/-- The direct sum (supremum) of the embedded block message spaces
$\mathcal{H}^{\otimes \ell}$ for $0 \le \ell \le \ell_{\max}$ spans the entire bounded quantum
bitstring space $\mathcal{H}^{\oplus \ell_{\max}}$. -/
theorem iSup_range_blockEmbed_eq_top (ℓ_max : ℕ) :
    (⨆ ℓ : Fin (ℓ_max + 1),
      LinearMap.range (blockEmbed (Nat.le_of_lt_succ ℓ.2)).toLinearMap) = ⊤ := by
  rw [eq_top_iff]
  have hspan : Submodule.span ℂ (Set.range (fockKet (ℓ_max := ℓ_max))) = ⊤ := by
    have hcoe : ⇑(fockKetBasis ℓ_max) = fockKet (ℓ_max := ℓ_max) :=
      funext (fockKetBasis_apply ℓ_max)
    rw [← hcoe, ← (fockKetBasis ℓ_max).coe_toBasis, (fockKetBasis ℓ_max).toBasis.span_eq]
  rw [← hspan, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  let ℓ : Fin (ℓ_max + 1) := ⟨w.1.length, Nat.lt_succ_of_le w.2⟩
  let x : Fin ℓ.1 → Bool := fun i ↦ w.1.get i
  have hw : bitstringToBounded (Nat.le_of_lt_succ ℓ.2) x = w := by
    ext1
    exact List.ofFn_get w.1
  refine Submodule.mem_iSup_of_mem ℓ ⟨ket x, ?_⟩
  rw [blockEmbed_toLinearMap, blockEmbedLinear_ket, hw]

end QuantumMessageSpace

/-! ### 2. General Isometric Quantum Address Encoder -/

section GeneralQuantumEncoder

variable {ι V_H A_H : Type*}
  [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H]
  [NormedAddCommGroup A_H] [InnerProductSpace ℂ A_H]

/-- Kronecker delta inner-product formula for an orthonormal family `c : ι → A_H`. -/
lemma orthonormal_inner_eq_ite [DecidableEq ι] {c : ι → A_H} (hc : Orthonormal ℂ c) (i j : ι) :
    ⟪c i, c j⟫_ℂ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [inner_self_eq_norm_sq_to_K, hc.1 i]
    simp
  · exact hc.2 h

variable [Fintype ι]

/-- The general quantum encoding operator
$C := \sum_{\omega \in \mathcal{B}_V^r} |c(\omega)\rangle\langle\omega| : \mathcal{V} \to
\mathcal{A}$ associated with an orthonormal source basis `b : OrthonormalBasis ι ℂ V_H` and a
codeword assignment `c : ι → A_H`. -/
@[expose] def quantumCodeEncoder (b : OrthonormalBasis ι ℂ V_H) (c : ι → A_H) :
    V_H →ₗ[ℂ] A_H where
  toFun v := ∑ ω : ι, ⟪b ω, v⟫_ℂ • c ω
  map_add' v₁ v₂ := by
    simp [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' α v := by
    simp [inner_smul_right, mul_smul, Finset.smul_sum]

/-- Definitional expansion of `quantumCodeEncoder`. -/
lemma quantumCodeEncoder_def (b : OrthonormalBasis ι ℂ V_H) (c : ι → A_H) (v : V_H) :
    quantumCodeEncoder b c v = ∑ ω : ι, ⟪b ω, v⟫_ℂ • c ω :=
  rfl

/-- Evaluating `quantumCodeEncoder b c` on a source message $v \in \mathcal{V}$ gives
$\sum_\omega \langle b_\omega, v \rangle_{\mathbb{C}}\,c(\omega)$. -/
@[simp, grind =]
lemma quantumCodeEncoder_apply (b : OrthonormalBasis ι ℂ V_H) (c : ι → A_H) (v : V_H) :
    quantumCodeEncoder b c v = ∑ ω : ι, ⟪b ω, v⟫_ℂ • c ω :=
  rfl

/-- The quantum encoder $C$ maps each source basis state $|\omega\rangle = b(\omega)$ to its
assigned codeword $|c(\omega)\rangle = c(\omega)$. -/
theorem quantumCodeEncoder_apply_basis (b : OrthonormalBasis ι ℂ V_H) (c : ι → A_H) (ω : ι) :
    quantumCodeEncoder b c (b ω) = c ω := by
  classical
  rw [quantumCodeEncoder_apply]
  simp [orthonormal_inner_eq_ite b.orthonormal]

/-- When the codewords `c : ι → A_H` form an orthonormal family, the quantum encoder
$C = \mathrm{quantumCodeEncoder}\,b\,c$ preserves complex inner products:
$\langle C v, C v' \rangle_{\mathbb{C}} = \langle v, v' \rangle_{\mathbb{C}}$. -/
theorem inner_quantumCodeEncoder (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) (v v' : V_H) :
    ⟪quantumCodeEncoder b c v, quantumCodeEncoder b c v'⟫_ℂ = ⟪v, v'⟫_ℂ := by
  classical
  rw [quantumCodeEncoder_apply, quantumCodeEncoder_apply, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, orthonormal_inner_eq_ite hc, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, inner_conj_symm]
  have hcomm :
      (∑ x : ι, ⟪b x, v'⟫_ℂ * ⟪v, b x⟫_ℂ) = ∑ x : ι, ⟪v, b x⟫_ℂ * ⟪b x, v'⟫_ℂ :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hcomm, b.sum_inner_mul_inner]

/-- When the codewords `c : ι → A_H` form an orthonormal family, `quantumCodeEncoder b c` preserves
norms: $\|C v\| = \|v\|$. -/
theorem norm_quantumCodeEncoder (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) (v : V_H) :
    ‖quantumCodeEncoder b c v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (x := v),
    inner_quantumCodeEncoder b hc]

/-- When the codewords `c : ι → A_H` form an orthonormal family, `quantumCodeEncoder b c` preserves
and reflects normalized quantum states. -/
theorem isNormalizedState_quantumCodeEncoder_iff (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) (v : V_H) :
    IsNormalizedState (quantumCodeEncoder b c v) ↔ IsNormalizedState v := by
  rw [isNormalizedState_iff, isNormalizedState_iff, norm_quantumCodeEncoder b hc]

/-- When the codewords `c : ι → A_H` form an orthonormal family, `quantumCodeEncoder b c` maps every
normalized source message $|v\rangle \in \mathcal{V}$ to a normalized codeword
$|c(v)\rangle \in \mathcal{A}$. -/
theorem isNormalizedState_quantumCodeEncoder (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) {v : V_H} (hv : IsNormalizedState v) :
    IsNormalizedState (quantumCodeEncoder b c v) :=
  (isNormalizedState_quantumCodeEncoder_iff b hc v).mpr hv

/-- The quantum code encoder bundled as a $\mathbb{C}$-linear isometry
`V_H →ₗᵢ[ℂ] A_H` when the codewords `c : ι → A_H` are orthonormal. -/
@[expose] def quantumCodeLinearIsometry (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) : V_H →ₗᵢ[ℂ] A_H where
  toLinearMap := quantumCodeEncoder b c
  norm_map' := norm_quantumCodeEncoder b hc

/-- Applying `quantumCodeLinearIsometry b hc` agrees with `quantumCodeEncoder b c`. -/
@[simp, grind =]
lemma quantumCodeLinearIsometry_apply (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) (v : V_H) :
    quantumCodeLinearIsometry b hc v = quantumCodeEncoder b c v :=
  rfl

/-- The underlying linear map of `quantumCodeLinearIsometry b hc` is `quantumCodeEncoder b c`. -/
@[simp]
lemma quantumCodeLinearIsometry_toLinearMap (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) :
    (quantumCodeLinearIsometry b hc).toLinearMap = quantumCodeEncoder b c :=
  rfl

/-- When the codewords `c : ι → A_H` form an orthonormal family, the quantum encoder
`quantumCodeEncoder b c` is injective. -/
theorem injective_quantumCodeEncoder (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) :
    Function.Injective (quantumCodeEncoder b c) :=
  (quantumCodeLinearIsometry b hc).injective

/-- Distinct source messages $|v\rangle \ne |v'\rangle$ are mapped by `quantumCodeEncoder b c` to
distinct address codewords $|c(v)\rangle \ne |c(v')\rangle$. -/
theorem quantumCodeEncoder_ne_of_ne (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) {v v' : V_H} (h : v ≠ v') :
    quantumCodeEncoder b c v ≠ quantumCodeEncoder b c v' :=
  (injective_quantumCodeEncoder b hc).ne h

/-- Explicit action of the Hilbert-space adjoint $C^\dagger = \sum_\omega |\omega\rangle\langle
c(\omega)|$ of `quantumCodeEncoder b c` on an address vector $a \in \mathcal{A}$. -/
theorem adjoint_quantumCodeEncoder_apply [FiniteDimensional ℂ V_H] [FiniteDimensional ℂ A_H]
    (b : OrthonormalBasis ι ℂ V_H) (c : ι → A_H) (a : A_H) :
    (quantumCodeEncoder b c).adjoint a = ∑ ω : ι, ⟪c ω, a⟫_ℂ • b ω := by
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [LinearMap.adjoint_inner_right, quantumCodeEncoder_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

/-- Isometric left-inverse identity $C^\dagger C = I_{\mathcal{V}}$ for `quantumCodeEncoder b c`
when the codewords `c : ι → A_H` are orthonormal. -/
@[simp]
theorem adjoint_comp_quantumCodeEncoder [FiniteDimensional ℂ V_H] [FiniteDimensional ℂ A_H]
    (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H} (hc : Orthonormal ℂ c) :
    (quantumCodeEncoder b c).adjoint ∘ₗ quantumCodeEncoder b c = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_quantumCodeEncoder b hc,
    LinearMap.id_apply]

/-- The operator $C C^\dagger$ acts as the identity on every encoded state $C v$ in the address
subspace $\mathcal{A} = \mathrm{range}(C)$. -/
theorem quantumCodeEncoder_comp_adjoint_apply_encode
    [FiniteDimensional ℂ V_H] [FiniteDimensional ℂ A_H]
    (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H} (hc : Orthonormal ℂ c) (v : V_H) :
    (quantumCodeEncoder b c ∘ₗ (quantumCodeEncoder b c).adjoint)
      (quantumCodeEncoder b c v) = quantumCodeEncoder b c v := by
  change quantumCodeEncoder b c
    (((quantumCodeEncoder b c).adjoint ∘ₗ quantumCodeEncoder b c) v) =
    quantumCodeEncoder b c v
  rw [adjoint_comp_quantumCodeEncoder b hc, LinearMap.id_apply]

/-- When the codewords `c : ι → A_H` are orthonormal, $C C^\dagger$ is a self-adjoint projection
(`IsStarProjection`) onto the address subspace $\mathcal{A}$. -/
theorem isStarProjection_quantumCodeEncoder_comp_adjoint
    [FiniteDimensional ℂ V_H] [FiniteDimensional ℂ A_H]
    (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H} (hc : Orthonormal ℂ c) :
    IsStarProjection (quantumCodeEncoder b c ∘ₗ (quantumCodeEncoder b c).adjoint) := by
  let C := quantumCodeEncoder b c
  refine ⟨?_, ?_⟩
  · change (C ∘ₗ C.adjoint) ∘ₗ (C ∘ₗ C.adjoint) = C ∘ₗ C.adjoint
    calc
      (C ∘ₗ C.adjoint) ∘ₗ (C ∘ₗ C.adjoint) = C ∘ₗ (C.adjoint ∘ₗ C) ∘ₗ C.adjoint := by
        ext x; rfl
      _ = C ∘ₗ LinearMap.id ∘ₗ C.adjoint := by
        rw [adjoint_comp_quantumCodeEncoder b hc]
      _ = C ∘ₗ C.adjoint := by
        ext x; rfl
  · rw [isSelfAdjoint_iff, LinearMap.star_eq_adjoint, LinearMap.adjoint_comp,
      LinearMap.adjoint_adjoint]

/-- The range of the address-subspace projector $C C^\dagger$ equals the address subspace
$\mathcal{A} = \mathrm{range}(C)$. -/
theorem range_quantumCodeEncoder_comp_adjoint
    [FiniteDimensional ℂ V_H] [FiniteDimensional ℂ A_H]
    (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H} (hc : Orthonormal ℂ c) :
    LinearMap.range (quantumCodeEncoder b c ∘ₗ (quantumCodeEncoder b c).adjoint) =
      LinearMap.range (quantumCodeEncoder b c) := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨quantumCodeEncoder b c v, quantumCodeEncoder_comp_adjoint_apply_encode b hc v⟩

end GeneralQuantumEncoder

/-! ### 3. Section V Observations 1–3: Visible Coding, Prefix-Free Fock Codes, and Concatenation -/

section VisibleCoding

/-- A visible quantum information source $V = \{p, \mathcal{V}\}$ modeling a network node set $V$
where each node $v_i \in V$ is prepared with probability $p(v_i) > 0$
($\sum_{v_i \in V} p(v_i) = 1$) in an a priori known normalized quantum message state
$|v_i\rangle \in \mathcal{V}$. -/
structure VisibleQuantumSource (V V_H : Type*) [Fintype V]
    [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H] where
  /-- Node appearance probability distribution $p : V \to \mathbb{R}$. -/
  prob : V → ℝ
  /-- Every node $v \in V$ has strictly positive probability $p(v) > 0$. -/
  prob_pos : ∀ v : V, 0 < prob v
  /-- The node probabilities sum to $1$. -/
  sum_prob : ∑ v : V, prob v = 1
  /-- A priori known pure quantum message state $|v\rangle \in \mathcal{V}$ assigned to node $v$. -/
  message : V → V_H
  /-- Every node's source message state $|v\rangle$ is normalized ($\||v\rangle\| = 1$). -/
  message_normalized : ∀ v : V, IsNormalizedState (message v)

/-- Canonical uniform visible quantum source on the $n$-qubit computational basis `Fin n → Bool`,
with uniform probability $2^{-n}$ and message states $|x\rangle = \mathrm{ket}(x)$. -/
def uniformVisibleQuantumSource (n : ℕ) :
    VisibleQuantumSource (Fin n → Bool) (QubitSpace n) where
  prob _ := ((2 : ℝ) ^ n)⁻¹
  prob_pos _ := inv_pos.mpr (by positivity)
  sum_prob := by simp
  message := ket
  message_normalized := isNormalizedState_ket

variable {V V_H A_H : Type*} [Fintype V]
  [NormedAddCommGroup V_H] [InnerProductSpace ℂ V_H]
  [NormedAddCommGroup A_H] [InnerProductSpace ℂ A_H]

/-- Visible encoding of a node $v \in V$ under a linear encoding operator $C : \mathcal{V} \to
\mathcal{A}$, mapping $v$ to $|c(v)\rangle = C|v\rangle$. -/
@[expose]
def VisibleQuantumSource.encode (S : VisibleQuantumSource V V_H) (C : V_H →ₗ[ℂ] A_H) (v : V) :
    A_H :=
  C (S.message v)

/-- Definitional expansion of `VisibleQuantumSource.encode`. -/
lemma VisibleQuantumSource.encode_def (S : VisibleQuantumSource V V_H) (C : V_H →ₗ[ℂ] A_H)
    (v : V) :
    S.encode C v = C (S.message v) :=
  rfl

/-- Evaluating `S.encode C v` applies $C$ to `S.message v`. -/
@[simp, grind =]
lemma VisibleQuantumSource.encode_apply (S : VisibleQuantumSource V V_H) (C : V_H →ₗ[ℂ] A_H)
    (v : V) :
    S.encode C v = C (S.message v) :=
  rfl

/-- Visible encoding under an isometric `quantumCodeEncoder b c` preserves all pairwise node-message
inner products $\langle c(v_1) | c(v_2) \rangle = \langle v_1 | v_2 \rangle$. -/
theorem VisibleQuantumSource.inner_encode_quantumCodeEncoder {ι : Type*} [Fintype ι]
    (S : VisibleQuantumSource V V_H) (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) (v₁ v₂ : V) :
    ⟪S.encode (quantumCodeEncoder b c) v₁, S.encode (quantumCodeEncoder b c) v₂⟫_ℂ =
      ⟪S.message v₁, S.message v₂⟫_ℂ :=
  inner_quantumCodeEncoder b hc (S.message v₁) (S.message v₂)

/-- Visible encoding under an isometric `quantumCodeEncoder b c` produces unit-norm address states
for every node $v \in V$. -/
theorem VisibleQuantumSource.norm_encode_quantumCodeEncoder {ι : Type*} [Fintype ι]
    (S : VisibleQuantumSource V V_H) (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) (v : V) :
    ‖S.encode (quantumCodeEncoder b c) v‖ = 1 := by
  rw [VisibleQuantumSource.encode_apply, norm_quantumCodeEncoder b hc]
  exact (S.message_normalized v).norm_eq_one

/-- Visible encoding under an isometric `quantumCodeEncoder b c` produces a normalized quantum
address state for every node $v \in V$. -/
theorem VisibleQuantumSource.isNormalizedState_encode_quantumCodeEncoder {ι : Type*} [Fintype ι]
    (S : VisibleQuantumSource V V_H) (b : OrthonormalBasis ι ℂ V_H) {c : ι → A_H}
    (hc : Orthonormal ℂ c) (v : V) :
    IsNormalizedState (S.encode (quantumCodeEncoder b c) v) :=
  isNormalizedState_quantumCodeEncoder b hc (S.message_normalized v)

end VisibleCoding

section PrefixFreeFockCode

/-- Concatenation of two bounded bitstrings $u \in \mathrm{BoundedBitstring}\,\ell_1$ and
$v \in \mathrm{BoundedBitstring}\,\ell_2$ as a bounded bitstring in
$\mathrm{BoundedBitstring}(\ell_1 + \ell_2)$. -/
@[expose] def boundedBitstringAppend {ℓ₁ ℓ₂ : ℕ}
    (u : BoundedBitstring ℓ₁) (v : BoundedBitstring ℓ₂) :
    BoundedBitstring (ℓ₁ + ℓ₂) :=
  ⟨u.1 ++ v.1, by
    rw [List.length_append]
    exact Nat.add_le_add u.2 v.2⟩

/-- Definitional expansion of `boundedBitstringAppend`. -/
lemma boundedBitstringAppend_def {ℓ₁ ℓ₂ : ℕ}
    (u : BoundedBitstring ℓ₁) (v : BoundedBitstring ℓ₂) :
    boundedBitstringAppend u v =
      ⟨u.1 ++ v.1, by rw [List.length_append]; exact Nat.add_le_add u.2 v.2⟩ :=
  rfl

/-- Underlying list of `boundedBitstringAppend u v`. -/
@[simp, grind =]
lemma boundedBitstringAppend_val {ℓ₁ ℓ₂ : ℕ}
    (u : BoundedBitstring ℓ₁) (v : BoundedBitstring ℓ₂) :
    (boundedBitstringAppend u v).1 = u.1 ++ v.1 :=
  rfl

/-- Length of `boundedBitstringAppend u v` is the sum of the lengths of $u$ and $v$. -/
lemma boundedBitstringAppend_length {ℓ₁ ℓ₂ : ℕ}
    (u : BoundedBitstring ℓ₁) (v : BoundedBitstring ℓ₂) :
    (boundedBitstringAppend u v).1.length = u.1.length + v.1.length := by
  simp

/-- If `fun x ↦ (h x).1` is a prefix-free code, then
$h : X \to \mathrm{BoundedBitstring}\,\ell_{\max}$ is injective. -/
lemma injective_of_isPrefixFreeCode_val {X : Type*} {ℓ_max : ℕ}
    {h : X → BoundedBitstring ℓ_max}
    (hh : InformationTheory.IsPrefixFreeCode (fun x ↦ (h x).1)) :
    Function.Injective h := by
  intro x₁ x₂ h12
  exact hh.injective (congr_arg Subtype.val h12)

/-- When a prefix-free code $h : X \to \mathrm{BoundedBitstring}\,\ell_{\max}$ is embedded into the
bounded quantum bitstring space $\mathcal{H}^{\oplus \ell_{\max}}$ via `fockKet`, the resulting
quantum codeword states $\{|h(x)\rangle\}_{x \in X}$ form an orthonormal family. -/
theorem orthonormal_fockKet_of_isPrefixFreeCode {X : Type*} {ℓ_max : ℕ}
    {h : X → BoundedBitstring ℓ_max}
    (hh : InformationTheory.IsPrefixFreeCode (fun x ↦ (h x).1)) :
    Orthonormal ℂ (fun x ↦ fockKet (h x)) :=
  (orthonormal_fockKet ℓ_max).comp h (injective_of_isPrefixFreeCode_val hh)

/-- For any prefix-free code $c : X \to \mathrm{List}\,A$, distinct source symbols $x_1 \ne x_2$,
and arbitrary suffix strings $s_1, s_2$, the concatenated strings $c(x_1) \mathbin{++} s_1$ and
$c(x_2) \mathbin{++} s_2$ are distinct. -/
theorem append_ne_append_of_isPrefixFreeCode {X A : Type*} {c : X → List A}
    (hc : InformationTheory.IsPrefixFreeCode c) {x₁ x₂ : X} (hne : x₁ ≠ x₂)
    (s₁ s₂ : List A) :
    c x₁ ++ s₁ ≠ c x₂ ++ s₂ := by
  intro heq
  rcases List.append_eq_append_iff.mp heq with ⟨t, ht, _⟩ | ⟨t, ht, _⟩
  · exact hne (InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hc x₁ x₂ ⟨t, ht.symm⟩)
  · exact hne (InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp hc x₂ x₁ ⟨t, ht.symm⟩).symm

/-- For any prefix-free bounded bitstring code $h : X \to \mathrm{BoundedBitstring}\,\ell_1$,
distinct symbols $x_1 \ne x_2$, and arbitrary bounded suffix bitstrings $s_1, s_2$, the concatenated
bounded bitstrings are distinct. -/
lemma boundedBitstringAppend_ne_of_isPrefixFreeCode {X : Type*} {ℓ₁ ℓ₂ : ℕ}
    {h : X → BoundedBitstring ℓ₁}
    (hh : InformationTheory.IsPrefixFreeCode (fun x ↦ (h x).1)) {x₁ x₂ : X} (hne : x₁ ≠ x₂)
    (s₁ s₂ : BoundedBitstring ℓ₂) :
    boundedBitstringAppend (h x₁) s₁ ≠ boundedBitstringAppend (h x₂) s₂ := by
  intro heq
  exact append_ne_append_of_isPrefixFreeCode hh hne s₁.1 s₂.1 (congr_arg Subtype.val heq)

/-- Prefix-free codewords concatenated with arbitrary suffixes occupy mutually orthogonal quantum
states in $\mathcal{H}^{\oplus (\ell_1 + \ell_2)}$: for $x_1 \ne x_2$ and any suffixes $s_1, s_2$,
$\langle h(x_1) s_1 | h(x_2) s_2 \rangle = 0$. -/
theorem inner_fockKet_append_eq_zero_of_isPrefixFreeCode {X : Type*} {ℓ₁ ℓ₂ : ℕ}
    {h : X → BoundedBitstring ℓ₁}
    (hh : InformationTheory.IsPrefixFreeCode (fun x ↦ (h x).1)) {x₁ x₂ : X} (hne : x₁ ≠ x₂)
    (s₁ s₂ : BoundedBitstring ℓ₂) :
    ⟪fockKet (boundedBitstringAppend (h x₁) s₁),
      fockKet (boundedBitstringAppend (h x₂) s₂)⟫_ℂ = 0 :=
  inner_fockKet_of_ne (boundedBitstringAppend_ne_of_isPrefixFreeCode hh hne s₁ s₂)

end PrefixFreeFockCode

section LengthEigenstateConcatenation

/-- The bitstring length observable on $\mathcal{H}^{\oplus \ell_{\max}}$, acting diagonally in the
computational bitstring basis by $|w\rangle \mapsto |w|\,|w\rangle$ where
$|w| = w.\mathrm{length}$. -/
@[expose] def fockLengthOp (ℓ_max : ℕ) : BoundedFockSpace ℓ_max →ₗ[ℂ] BoundedFockSpace ℓ_max where
  toFun ψ := WithLp.toLp 2 (fun w ↦ (w.1.length : ℂ) * ψ.ofLp w)
  map_add' ψ φ := by
    ext w
    simp [mul_add]
  map_smul' c ψ := by
    ext w
    simp [mul_left_comm]

/-- Definitional expansion of `fockLengthOp`. -/
lemma fockLengthOp_def (ℓ_max : ℕ) (ψ : BoundedFockSpace ℓ_max) :
    fockLengthOp ℓ_max ψ = WithLp.toLp 2 (fun w ↦ (w.1.length : ℂ) * ψ.ofLp w) :=
  rfl

/-- Coordinate evaluation of `fockLengthOp ℓ_max ψ` at a bitstring $w$. -/
@[simp, grind =]
lemma fockLengthOp_apply (ℓ_max : ℕ) (ψ : BoundedFockSpace ℓ_max) (w : BoundedBitstring ℓ_max) :
    (fockLengthOp ℓ_max ψ).ofLp w = (w.1.length : ℂ) * ψ.ofLp w :=
  rfl

/-- Every Fock basis ket $|w\rangle$ is an eigenvector of `fockLengthOp ℓ_max` with eigenvalue
`w.1.length`. -/
@[simp]
lemma fockLengthOp_fockKet {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) :
    fockLengthOp ℓ_max (fockKet w) = (w.1.length : ℂ) • fockKet w := by
  ext u
  simp only [fockLengthOp_apply, PiLp.smul_apply, fockKet_apply, smul_eq_mul]
  split_ifs with h
  · simp [h]
  · simp

/-- Predicate asserting that $\psi \in \mathcal{H}^{\oplus \ell_{\max}}$ is a length eigenstate of
definite bitstring length $\ell$, i.e., $\mathrm{fockLengthOp}(\ell_{\max})\,\psi = \ell\,\psi$. -/
@[expose] def IsLengthEigenstate {ℓ_max : ℕ} (ℓ : ℕ) (ψ : BoundedFockSpace ℓ_max) : Prop :=
  fockLengthOp ℓ_max ψ = (ℓ : ℂ) • ψ

/-- Definitional expansion of `IsLengthEigenstate`. -/
lemma isLengthEigenstate_def {ℓ_max : ℕ} (ℓ : ℕ) (ψ : BoundedFockSpace ℓ_max) :
    IsLengthEigenstate ℓ ψ = (fockLengthOp ℓ_max ψ = (ℓ : ℂ) • ψ) :=
  rfl

/-- Equivalence characterization of `IsLengthEigenstate`. -/
@[simp, grind =]
lemma isLengthEigenstate_iff {ℓ_max : ℕ} (ℓ : ℕ) (ψ : BoundedFockSpace ℓ_max) :
    IsLengthEigenstate ℓ ψ ↔ fockLengthOp ℓ_max ψ = (ℓ : ℂ) • ψ :=
  Iff.rfl

/-- Every basis codeword ket $|w\rangle \in \mathcal{H}^{\oplus \ell_{\max}}$ has definite length
$w.\mathrm{length}$ and is therefore a length eigenstate. -/
theorem isLengthEigenstate_fockKet {ℓ_max : ℕ} (w : BoundedBitstring ℓ_max) :
    IsLengthEigenstate w.1.length (fockKet w) :=
  fockLengthOp_fockKet w

/-- A state $\psi \in \mathcal{H}^{\oplus \ell_{\max}}$ is a length-$\ell$ eigenstate if and only if
its amplitude $\psi(w)$ vanishes on every bitstring $w$ of length $w.\mathrm{length} \ne \ell$. -/
theorem isLengthEigenstate_iff_support_length {ℓ_max : ℕ} (ℓ : ℕ) (ψ : BoundedFockSpace ℓ_max) :
    IsLengthEigenstate ℓ ψ ↔
      ∀ w : BoundedBitstring ℓ_max, w.1.length ≠ ℓ → ψ.ofLp w = 0 := by
  rw [isLengthEigenstate_iff]
  constructor
  · intro h w hw
    have hcoord := congr_arg (fun φ : BoundedFockSpace ℓ_max ↦ φ.ofLp w) h
    simp only [fockLengthOp_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
    have hsub : ((w.1.length : ℂ) - (ℓ : ℂ)) * ψ.ofLp w = 0 := by
      linear_combination hcoord
    rcases mul_eq_zero.mp hsub with hlen | hψw
    · exfalso
      apply hw
      exact Nat.cast_injective (sub_eq_zero.mp hlen)
    · exact hψw
  · intro h
    ext w
    simp only [fockLengthOp_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hw : w.1.length = ℓ
    · rw [hw]
    · rw [h w hw, mul_zero, mul_zero]

/-- If $\psi$ is a length-$\ell$ eigenstate, then $\psi(w) = 0$ for every bitstring $w$ with
$w.\mathrm{length} \ne \ell$. -/
lemma IsLengthEigenstate.ofLp_eq_zero_of_length_ne {ℓ_max ℓ : ℕ} {ψ : BoundedFockSpace ℓ_max}
    (hψ : IsLengthEigenstate ℓ ψ) {w : BoundedBitstring ℓ_max} (hw : w.1.length ≠ ℓ) :
    ψ.ofLp w = 0 :=
  (isLengthEigenstate_iff_support_length ℓ ψ).mp hψ w hw

/-- Every state in the image of the $\ell$-qubit block embedding `blockEmbed hℓ` is a length-$\ell$
eigenstate in $\mathcal{H}^{\oplus \ell_{\max}}$. -/
theorem isLengthEigenstate_blockEmbed {ℓ ℓ_max : ℕ} (hℓ : ℓ ≤ ℓ_max) (ψ : QubitSpace ℓ) :
    IsLengthEigenstate ℓ (blockEmbed hℓ ψ) := by
  rw [isLengthEigenstate_iff_support_length]
  intro w hw
  rw [blockEmbed_apply]
  have hsum : (∑ x : Fin ℓ → Bool, ψ.ofLp x • fockKet (bitstringToBounded hℓ x)).ofLp w =
      ∑ x : Fin ℓ → Bool, ψ.ofLp x * (fockKet (bitstringToBounded hℓ x)).ofLp w := by
    simp
  rw [hsum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [fockKet_apply]
  split_ifs with hwx
  · exfalso
    apply hw
    rw [hwx, bitstringToBounded_length]
  · simp

/-- The quantum bitstring concatenation operator on bounded Fock spaces, bilinearly extending
$|u\rangle \otimes |v\rangle \mapsto |u \mathbin{++} v\rangle$ from
$\mathcal{H}^{\oplus \ell_1} \times \mathcal{H}^{\oplus \ell_2}$ to
$\mathcal{H}^{\oplus (\ell_1 + \ell_2)}$. -/
@[expose] def fockConcatOp {ℓ₁ ℓ₂ : ℕ} (ψ : BoundedFockSpace ℓ₁) :
    BoundedFockSpace ℓ₂ →ₗ[ℂ] BoundedFockSpace (ℓ₁ + ℓ₂) where
  toFun φ :=
    ∑ u : BoundedBitstring ℓ₁, ∑ v : BoundedBitstring ℓ₂,
      (ψ.ofLp u * φ.ofLp v) • fockKet (boundedBitstringAppend u v)
  map_add' φ₁ φ₂ := by
    simp only [PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mul_left_comm, smul_smul]

/-- Definitional expansion of `fockConcatOp`. -/
lemma fockConcatOp_def {ℓ₁ ℓ₂ : ℕ} (ψ : BoundedFockSpace ℓ₁) (φ : BoundedFockSpace ℓ₂) :
    fockConcatOp ψ φ =
      ∑ u : BoundedBitstring ℓ₁, ∑ v : BoundedBitstring ℓ₂,
        (ψ.ofLp u * φ.ofLp v) • fockKet (boundedBitstringAppend u v) :=
  rfl

/-- Evaluating `fockConcatOp ψ φ` expands in the computational bitstring basis. -/
@[simp, grind =]
lemma fockConcatOp_apply {ℓ₁ ℓ₂ : ℕ} (ψ : BoundedFockSpace ℓ₁) (φ : BoundedFockSpace ℓ₂) :
    fockConcatOp ψ φ =
      ∑ u : BoundedBitstring ℓ₁, ∑ v : BoundedBitstring ℓ₂,
        (ψ.ofLp u * φ.ofLp v) • fockKet (boundedBitstringAppend u v) :=
  rfl

/-- On Fock basis kets $|u\rangle$ and $|v\rangle$, `fockConcatOp` acts by bitstring concatenation:
$\mathrm{fockConcatOp}(|u\rangle)(|v\rangle) = |u \mathbin{++} v\rangle$. -/
theorem fockConcatOp_fockKet {ℓ₁ ℓ₂ : ℕ}
    (u : BoundedBitstring ℓ₁) (v : BoundedBitstring ℓ₂) :
    fockConcatOp (fockKet u) (fockKet v) = fockKet (boundedBitstringAppend u v) := by
  rw [fockConcatOp_apply]
  simp [fockKet_apply]

/-- Linearity of `fockConcatOp` in its first argument (addition). -/
lemma fockConcatOp_add_left {ℓ₁ ℓ₂ : ℕ}
    (ψ₁ ψ₂ : BoundedFockSpace ℓ₁) (φ : BoundedFockSpace ℓ₂) :
    fockConcatOp (ψ₁ + ψ₂) φ = fockConcatOp ψ₁ φ + fockConcatOp ψ₂ φ := by
  simp [fockConcatOp_apply, add_mul, add_smul, Finset.sum_add_distrib]

/-- Linearity of `fockConcatOp` in its first argument (scalar multiplication). -/
lemma fockConcatOp_smul_left {ℓ₁ ℓ₂ : ℕ}
    (c : ℂ) (ψ : BoundedFockSpace ℓ₁) (φ : BoundedFockSpace ℓ₂) :
    fockConcatOp (c • ψ) φ = c • fockConcatOp ψ φ := by
  simp [fockConcatOp_apply, mul_assoc, smul_smul, Finset.smul_sum]

/-- When two bounded bitstrings $u_1, u_2 \in \mathrm{BoundedBitstring}\,\ell_1$ have the same
length $\ell_0$, concatenating them with $v_1, v_2 \in \mathrm{BoundedBitstring}\,\ell_2$ yields
equal bitstrings if and only if $u_1 = u_2$ and $v_1 = v_2$. -/
lemma boundedBitstringAppend_eq_iff_of_length_eq {ℓ₁ ℓ₂ ℓ₀ : ℕ}
    {u₁ u₂ : BoundedBitstring ℓ₁} (hu₁ : u₁.1.length = ℓ₀) (hu₂ : u₂.1.length = ℓ₀)
    (v₁ v₂ : BoundedBitstring ℓ₂) :
    boundedBitstringAppend u₁ v₁ = boundedBitstringAppend u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    have hval : u₁.1 ++ v₁.1 = u₂.1 ++ v₂.1 := congr_arg Subtype.val h
    have hinj := List.append_inj hval (hu₁.trans hu₂.symm)
    exact ⟨Subtype.ext hinj.1, Subtype.ext hinj.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Müller–Rogers Lemma 2.5** (Observation 3): If $\psi \in \mathcal{H}^{\oplus \ell_1}$ is a
normalized length eigenstate of definite length $\ell_0$, then quantum bitstring concatenation
`fockConcatOp ψ` preserves inner products on $\mathcal{H}^{\oplus \ell_2}$:
$\langle \mathrm{fockConcatOp}\,\psi\,\varphi_1, \mathrm{fockConcatOp}\,\psi\,\varphi_2 \rangle =
\langle \varphi_1, \varphi_2 \rangle$. -/
theorem inner_fockConcatOp_of_isLengthEigenstate {ℓ₁ ℓ₂ ℓ₀ : ℕ}
    {ψ : BoundedFockSpace ℓ₁} (hψ : IsLengthEigenstate ℓ₀ ψ) (hnorm : IsNormalizedState ψ)
    (φ₁ φ₂ : BoundedFockSpace ℓ₂) :
    ⟪fockConcatOp ψ φ₁, fockConcatOp ψ φ₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ := by
  have hterm :
      ∀ (u₁ u₂ : BoundedBitstring ℓ₁) (v₁ v₂ : BoundedBitstring ℓ₂),
        ⟪(ψ.ofLp u₁ * φ₁.ofLp v₁) • fockKet (boundedBitstringAppend u₁ v₁),
          (ψ.ofLp u₂ * φ₂.ofLp v₂) • fockKet (boundedBitstringAppend u₂ v₂)⟫_ℂ =
        if u₁ = u₂ ∧ v₁ = v₂ then
          (starRingEnd ℂ (ψ.ofLp u₁) * ψ.ofLp u₁) *
            (starRingEnd ℂ (φ₁.ofLp v₁) * φ₂.ofLp v₁)
        else 0 := by
    intro u₁ u₂ v₁ v₂
    rw [inner_smul_left, inner_smul_right, inner_fockKet_fockKet]
    by_cases hu₁ : u₁.1.length = ℓ₀
    · by_cases hu₂ : u₂.1.length = ℓ₀
      · simp only [boundedBitstringAppend_eq_iff_of_length_eq hu₁ hu₂]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          simp only [map_mul, mul_one]
          ring
        · simp
      · have h0 : ψ.ofLp u₂ = 0 := hψ.ofLp_eq_zero_of_length_ne hu₂
        have hne : ¬(u₁ = u₂ ∧ v₁ = v₂) := fun ⟨h12, _⟩ ↦ hu₂ (h12 ▸ hu₁)
        simp [h0, hne]
    · have h0 : ψ.ofLp u₁ = 0 := hψ.ofLp_eq_zero_of_length_ne hu₁
      simp [h0]
  rw [fockConcatOp_apply, fockConcatOp_apply]
  simp only [sum_inner, inner_sum, hterm, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum]
  have hψ_inner : (∑ u : BoundedBitstring ℓ₁, starRingEnd ℂ (ψ.ofLp u) * ψ.ofLp u) = ⟪ψ, ψ⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  have hφ_inner :
      (∑ v : BoundedBitstring ℓ₂, starRingEnd ℂ (φ₁.ofLp v) * φ₂.ofLp v) = ⟪φ₁, φ₂⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  rw [hψ_inner, hφ_inner, hnorm.inner_self_eq_one, one_mul]

/-- If $\psi \in \mathcal{H}^{\oplus \ell_1}$ is a normalized length eigenstate, then
`fockConcatOp ψ` preserves norms: $\|\mathrm{fockConcatOp}\,\psi\,\varphi\| = \|\varphi\|$. -/
theorem norm_fockConcatOp_of_isLengthEigenstate {ℓ₁ ℓ₂ ℓ₀ : ℕ}
    {ψ : BoundedFockSpace ℓ₁} (hψ : IsLengthEigenstate ℓ₀ ψ) (hnorm : IsNormalizedState ψ)
    (φ : BoundedFockSpace ℓ₂) :
    ‖fockConcatOp ψ φ‖ = ‖φ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (x := φ),
    inner_fockConcatOp_of_isLengthEigenstate hψ hnorm]

/-- Isometric left-inverse identity $(\mathrm{fockConcatOp}\,\psi)^\dagger \circ
(\mathrm{fockConcatOp}\,\psi) = I$ when $\psi$ is a normalized length eigenstate. -/
theorem adjoint_comp_fockConcatOp_of_isLengthEigenstate {ℓ₁ ℓ₂ ℓ₀ : ℕ}
    {ψ : BoundedFockSpace ℓ₁} (hψ : IsLengthEigenstate ℓ₀ ψ) (hnorm : IsNormalizedState ψ) :
    (fockConcatOp (ℓ₂ := ℓ₂) ψ).adjoint ∘ₗ fockConcatOp (ℓ₂ := ℓ₂) ψ = LinearMap.id := by
  refine LinearMap.ext fun φ₂ ↦ ext_inner_left ℂ fun φ₁ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    inner_fockConcatOp_of_isLengthEigenstate hψ hnorm, LinearMap.id_apply]

/-- **Sharpness of the length-eigenstate hypothesis in Observation 3**: there exist a normalized
state $\psi \in \mathcal{H}^{\oplus 2}$ that is not a length eigenstate (an equal superposition of
$|0\rangle$ of length $1$ and $|00\rangle$ of length $2$) and orthogonal states
$\varphi_1 = |00\rangle$, $\varphi_2 = |0\rangle \in \mathcal{H}^{\oplus 2}$ such that
$\langle \mathrm{fockConcatOp}\,\psi\,\varphi_1, \mathrm{fockConcatOp}\,\psi\,\varphi_2 \rangle
\ne 0$. -/
theorem exists_not_isometry_fockConcatOp :
    ∃ (ψ φ₁ φ₂ : BoundedFockSpace 2),
      IsNormalizedState ψ ∧
      (∀ ℓ : ℕ, ¬ IsLengthEigenstate ℓ ψ) ∧
      ⟪φ₁, φ₂⟫_ℂ = 0 ∧
      ⟪fockConcatOp ψ φ₁, fockConcatOp ψ φ₂⟫_ℂ ≠ 0 := by
  let w₁ : BoundedBitstring 2 := ⟨[false], by decide⟩
  let w₂ : BoundedBitstring 2 := ⟨[false, false], by decide⟩
  have hw₁₂ : w₁ ≠ w₂ := by decide
  have hw₁_len : w₁.1.length = 1 := rfl
  have hw₂_len : w₂.1.length = 2 := rfl
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc_ne : c ≠ 0 := by
    have hsqrt : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt)
  have hc_sq : starRingEnd ℂ c * c = (2 : ℂ)⁻¹ := by
    dsimp [c]
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  let ψ : BoundedFockSpace 2 := c • (fockKet w₁ + fockKet w₂)
  have hψ_w₁ : ψ.ofLp w₁ = c := by
    simp [ψ, hw₁₂]
  have hψ_w₂ : ψ.ofLp w₂ = c := by
    simp [ψ, hw₁₂.symm]
  refine ⟨ψ, fockKet w₂, fockKet w₁, ?_, ?_, ?_, ?_⟩
  · rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ)]
    dsimp [ψ]
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_fockKet_self, inner_fockKet_self, inner_fockKet_of_ne hw₁₂,
      inner_fockKet_of_ne hw₁₂.symm]
    calc
      starRingEnd ℂ c * (c * (1 + 0 + (0 + 1))) = (starRingEnd ℂ c * c) * 2 := by ring
      _ = (2 : ℂ)⁻¹ * 2 := by rw [hc_sq]
      _ = 1 := by norm_num
  · intro ℓ hℓ
    by_cases h1 : ℓ = 1
    · have h0 : ψ.ofLp w₂ = 0 := hℓ.ofLp_eq_zero_of_length_ne (by omega)
      rw [hψ_w₂] at h0
      exact hc_ne h0
    · have h0 : ψ.ofLp w₁ = 0 := hℓ.ofLp_eq_zero_of_length_ne (by omega)
      rw [hψ_w₁] at h0
      exact hc_ne h0
  · exact inner_fockKet_of_ne hw₁₂.symm
  · have hcat₁ :
        fockConcatOp ψ (fockKet w₂) =
          c • (fockKet (boundedBitstringAppend w₁ w₂) +
            fockKet (boundedBitstringAppend w₂ w₂)) := by
      change fockConcatOp (c • (fockKet w₁ + fockKet w₂)) (fockKet w₂) = _
      rw [fockConcatOp_smul_left, fockConcatOp_add_left, fockConcatOp_fockKet,
        fockConcatOp_fockKet]
    have hcat₂ :
        fockConcatOp ψ (fockKet w₁) =
          c • (fockKet (boundedBitstringAppend w₁ w₁) +
            fockKet (boundedBitstringAppend w₂ w₁)) := by
      change fockConcatOp (c • (fockKet w₁ + fockKet w₂)) (fockKet w₁) = _
      rw [fockConcatOp_smul_left, fockConcatOp_add_left, fockConcatOp_fockKet,
        fockConcatOp_fockKet]
    have heq_mid : boundedBitstringAppend w₁ w₂ = boundedBitstringAppend w₂ w₁ := by decide
    have hne_12_11 : boundedBitstringAppend w₁ w₂ ≠ boundedBitstringAppend w₁ w₁ := by decide
    have hne_22_11 : boundedBitstringAppend w₂ w₂ ≠ boundedBitstringAppend w₁ w₁ := by decide
    have hne_22_21 : boundedBitstringAppend w₂ w₂ ≠ boundedBitstringAppend w₂ w₁ := by decide
    rw [hcat₁, hcat₂, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right, inner_fockKet_of_ne hne_12_11, heq_mid, inner_fockKet_self,
      inner_fockKet_of_ne hne_22_11, inner_fockKet_of_ne hne_22_21]
    have hval : starRingEnd ℂ c * (c * (0 + 1 + (0 + 0))) = (2 : ℂ)⁻¹ := by
      calc
        starRingEnd ℂ c * (c * (0 + 1 + (0 + 0))) = starRingEnd ℂ c * c := by ring
        _ = (2 : ℂ)⁻¹ := hc_sq
    rw [hval]
    norm_num

end LengthEigenstateConcatenation

attribute [nolint defsWithUnderscore]
  qubitKetBasis BoundedBitstring boundedBitstringEquivSigma instFintypeBoundedBitstring
  emptyBitstring BoundedFockSpace fockKet fockKetBasis bitstringToBounded blockEmbedLinear
  blockEmbed quantumCodeEncoder quantumCodeLinearIsometry VisibleQuantumSource.prob
  VisibleQuantumSource.message uniformVisibleQuantumSource VisibleQuantumSource.encode
  boundedBitstringAppend fockLengthOp IsLengthEigenstate fockConcatOp

end Papers.arxiv_2607_23510
