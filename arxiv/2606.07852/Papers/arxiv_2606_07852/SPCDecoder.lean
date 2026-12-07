module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avijit Mandal, Noah Shutty, Henry D.
   Pfister, Stephen P. Jordan, "Affine Filtering Measurements and Their Applications to Quantum
   Decoding", arXiv:2606.07852 (v1), https://arxiv.org/abs/2606.07852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_2606_07852.Channels
public import Papers.arxiv_2606_07852.SDPLPEquivalence
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# I.I.D. Pure-State Channels, SPC Specialization, and Affine Filtering + GE Decoder

This module formalizes Section 4 (lines 21–336 of `affine_spc_decoder.tex`) of
`arXiv:2606.07852v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **I.I.D. pure-state channel seed & tensor factorization**: `iidSeedSingle`, `iidSeedState`,
   normalization (`sum_norm_sq_iidSeedSingle_eq_one`, `sum_norm_sq_iidSeedState_eq_one`),
   single-qudit output `singleQuditOutput`, `codewordState_iidSeedState`, and product-projector
   factorization `pureStateProjector_codewordState_iidSeedState`.
2. **Exact Gram spectrum & positivity for interior seeds**: dual character map `dotAddChar`,
   surjectivity `surjective_dotAddChar`, exact spectrum formula `gramEigenvalue_eq_card_mul_sum`,
   positivity `gramEigenvalue_pos_of_forall_ne_zero` and `gramEigenvalue_iidSeedState_pos`, and
   binary `q = 2, S = {0}` correlation formula `gramCorr_iidSeedState_binary`.
3. **SPC specialization & outcome probabilities**: `spcOutcomeProb`,
   `betaLPObj_eq_sum_spcOutcomeProb`, POVM Born probabilities
   (`re_trace_povmFromBeta_mul_codewordState`, `spcOutcomeProb_eq_re_trace`,
   `re_trace_povmFromBeta_erasure_mul_codewordState`), specialization to
   `TauCeti.singleParityCheckCode (ZMod q) I` (`finrank_singleParityCheckCode`,
   `betaLPObj_singleParityCheckCode`), and the decoding threshold condition `spcThresholdCond`.
4. **Algorithm 1 (`Affine-Filtering+GE`) linear-system soundness**: local matrix embedding
   `embedLocalMatrix`, local subspace parity-check extension `subspaceCheckMatrix` and
   `subspaceSyndrome`, disjoint SPC partition `SPCDisjointPartition`, decoder transcript
   `AffineDecoderTranscript`, global updated system `updatedCheckMatrix` / `updatedRHS`, exact
   consistency equivalence `updatedCheckMatrix_mulVec_eq_updatedRHS_iff`, and Gaussian elimination
   unique-recovery soundness `eq_of_updatedCheckMatrix_ker_eq_bot`.

## Main declarations

- `Papers.arxiv_2606_07852.iidSeedSingle`, `iidSeedState`, `singleQuditOutput`
- `Papers.arxiv_2606_07852.codewordState_iidSeedState`,
  `pureStateProjector_codewordState_iidSeedState`
- `Papers.arxiv_2606_07852.dotAddChar`, `surjective_dotAddChar`,
  `gramEigenvalue_eq_card_mul_sum`, `gramEigenvalue_iidSeedState_pos`
- `Papers.arxiv_2606_07852.spcOutcomeProb`, `re_trace_povmFromBeta_mul_codewordState`,
  `betaLPObj_singleParityCheckCode`, `spcThresholdCond`
- `Papers.arxiv_2606_07852.embedLocalMatrix`, `subspaceCheckMatrix`, `subspaceSyndrome`,
  `SPCDisjointPartition`, `AffineDecoderTranscript`, `updatedCheckMatrix`, `updatedRHS`,
  `updatedCheckMatrix_mulVec_eq_updatedRHS`, `eq_of_updatedCheckMatrix_ker_eq_bot`

## Source correspondence

`affine_spc_decoder.tex`, Section 4 (lines 21–336):
- Eq. (43)–(55): `iidSeedSingle`, `iidSeedState`, `singleQuditOutput`,
  `codewordState_iidSeedState`, `pureStateProjector_codewordState_iidSeedState`.
- Eq. (60)–(69): `betaLPObj_singleParityCheckCode`, `spcThresholdCond`.
- Eq. (274)–(281) and Algorithm 1: `spcOutcomeProb`,
  `spcOutcomeProb_eq_re_trace`, `embedLocalMatrix`, `subspaceCheckMatrix`, `SPCDisjointPartition`,
  `AffineDecoderTranscript`, `updatedCheckMatrix`, `updatedRHS`,
  `updatedCheckMatrix_mulVec_eq_updatedRHS`, `eq_of_updatedCheckMatrix_ker_eq_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07852

noncomputable section

open Matrix
open scoped ComplexOrder Matrix

/-! ### Part 1: I.I.D. Pure-State Channel Seed and Product-State Factorization -/

section IIDSeed

/-- Single-qudit seed state `|ψ'⟩ = √(α/|S|) ∑_{i ∈ S} |i⟩ + √((1-α)/(q-|S|)) ∑_{j ∉ S} |j⟩`
defining an i.i.d. pure-state channel over `ZMod q` (Eq. `(43)–(49)`). -/
def iidSeedSingle {q : ℕ} (α : ℝ) (S : Finset (ZMod q)) (i : ZMod q) : ℂ :=
  if i ∈ S then (Real.sqrt (α / (S.card : ℝ)) : ℂ)
  else (Real.sqrt ((1 - α) / ((q - S.card : ℕ) : ℝ)) : ℂ)

theorem iidSeedSingle_def {q : ℕ} (α : ℝ) (S : Finset (ZMod q)) (i : ZMod q) :
    iidSeedSingle α S i =
      if i ∈ S then (Real.sqrt (α / (S.card : ℝ)) : ℂ)
      else (Real.sqrt ((1 - α) / ((q - S.card : ℕ) : ℝ)) : ℂ) := by rfl

@[simp, grind =]
theorem iidSeedSingle_of_mem {q : ℕ} (α : ℝ) {S : Finset (ZMod q)} {i : ZMod q} (hi : i ∈ S) :
    iidSeedSingle α S i = (Real.sqrt (α / (S.card : ℝ)) : ℂ) := by
  simp [iidSeedSingle_def, hi]

@[simp, grind =]
theorem iidSeedSingle_of_notMem {q : ℕ} (α : ℝ) {S : Finset (ZMod q)} {i : ZMod q}
    (hi : i ∉ S) :
    iidSeedSingle α S i = (Real.sqrt ((1 - α) / ((q - S.card : ℕ) : ℝ)) : ℂ) := by
  simp [iidSeedSingle_def, hi]

/-- Unit normalization of the single-qudit i.i.d. seed `iidSeedSingle α S` whenever
`0 ≤ α ≤ 1` and `S` is a nonempty proper subset of `ZMod q`. -/
theorem sum_norm_sq_iidSeedSingle_eq_one {q : ℕ} [NeZero q] {α : ℝ}
    {S : Finset (ZMod q)} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    ∑ i : ZMod q, ‖iidSeedSingle α S i‖ ^ 2 = 1 := by
  have hlt : S.card < q := by
    calc S.card < (Finset.univ : Finset (ZMod q)).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSuniv)
      _ = q := by rw [Finset.card_univ, ZMod.card]
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hcomp_pos : (0 : ℝ) < ((q - S.card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hcompl_card : (Finset.univ \ S).card = q - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, ZMod.card]
  have hsplit : (∑ i : ZMod q, ‖iidSeedSingle α S i‖ ^ 2) =
      (∑ i ∈ S, ‖iidSeedSingle α S i‖ ^ 2) +
        ∑ i ∈ Finset.univ \ S, ‖iidSeedSingle α S i‖ ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hS_sum : ∑ i ∈ S, ‖iidSeedSingle α S i‖ ^ 2 = α := by
    have hterm : ∀ i ∈ S, ‖iidSeedSingle α S i‖ ^ 2 = α / (S.card : ℝ) := fun i hi ↦ by
      rw [iidSeedSingle_of_mem α hi, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg hα0 hScard_pos.le)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hScard_pos.ne']
  have hcomp_sum : ∑ i ∈ Finset.univ \ S, ‖iidSeedSingle α S i‖ ^ 2 = 1 - α := by
    have hterm : ∀ i ∈ Finset.univ \ S,
        ‖iidSeedSingle α S i‖ ^ 2 = (1 - α) / ((q - S.card : ℕ) : ℝ) := fun i hi ↦ by
      rw [iidSeedSingle_of_notMem α (Finset.mem_sdiff.mp hi).2, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hα1) hcomp_pos.le)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcompl_card, nsmul_eq_mul,
      mul_div_cancel₀ _ hcomp_pos.ne']
  rw [hsplit, hS_sum, hcomp_sum, add_sub_cancel]

/-- For interior parameters `0 < α < 1` and nonempty proper `S`, every entry of `iidSeedSingle`
is nonzero. -/
theorem iidSeedSingle_ne_zero {q : ℕ} [NeZero q] {α : ℝ} {S : Finset (ZMod q)}
    (hα0 : 0 < α) (hα1 : α < 1) (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ)
    (i : ZMod q) : iidSeedSingle α S i ≠ 0 := by
  by_cases hi : i ∈ S
  · rw [iidSeedSingle_of_mem α hi, Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (div_pos hα0 (Nat.cast_pos.mpr hSne.card_pos))).ne'
  · have hlt : S.card < q := by
      calc S.card < (Finset.univ : Finset (ZMod q)).card :=
            Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSuniv)
        _ = q := by rw [Finset.card_univ, ZMod.card]
    rw [iidSeedSingle_of_notMem α hi, Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr
      (div_pos (sub_pos.mpr hα1) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)))).ne'

/-- Product seed state `|ψ'⟩^{⊗ |I|}` on `I → ZMod q` for the i.i.d. pure-state channel. -/
def iidSeedState {q : ℕ} (I : Type*) [Fintype I] (α : ℝ) (S : Finset (ZMod q))
    (x : I → ZMod q) : ℂ :=
  ∏ i : I, iidSeedSingle α S (x i)

theorem iidSeedState_def {q : ℕ} (I : Type*) [Fintype I] (α : ℝ) (S : Finset (ZMod q))
    (x : I → ZMod q) :
    iidSeedState I α S x = ∏ i : I, iidSeedSingle α S (x i) := by rfl

@[simp, grind =]
theorem iidSeedState_apply {q : ℕ} (I : Type*) [Fintype I] (α : ℝ) (S : Finset (ZMod q))
    (x : I → ZMod q) :
    iidSeedState I α S x = ∏ i : I, iidSeedSingle α S (x i) := by rfl

/-- Unit normalization of the product seed state `iidSeedState I α S`. -/
theorem sum_norm_sq_iidSeedState_eq_one {q : ℕ} [NeZero q] (I : Type*) [Fintype I]
    [DecidableEq I] {α : ℝ} {S : Finset (ZMod q)} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    ∑ x : I → ZMod q, ‖iidSeedState I α S x‖ ^ 2 = 1 := by
  have hprod : ∀ x : I → ZMod q,
      ‖iidSeedState I α S x‖ ^ 2 = ∏ i : I, ‖iidSeedSingle α S (x i)‖ ^ 2 := fun x ↦ by
    rw [iidSeedState_def, norm_prod, Finset.prod_pow]
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (_ : I) y ↦ ‖iidSeedSingle α S y‖ ^ 2]
  simp [sum_norm_sq_iidSeedSingle_eq_one hα0 hα1 hSne hSuniv]

/-- For interior parameters `0 < α < 1` and nonempty proper `S`, `iidSeedState I α S` is
everywhere nonzero. -/
theorem iidSeedState_ne_zero {q : ℕ} [NeZero q] (I : Type*) [Fintype I] {α : ℝ}
    {S : Finset (ZMod q)} (hα0 : 0 < α) (hα1 : α < 1) (hSne : S.Nonempty)
    (hSuniv : S ≠ Finset.univ) (x : I → ZMod q) :
    iidSeedState I α S x ≠ 0 := by
  rw [iidSeedState_def, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ iidSeedSingle_ne_zero hα0 hα1 hSne hSuniv (x i)

/-- Single-qudit pure-state channel output `|φ_a⟩ = X^a QFT |ψ'⟩` for seed `ψ' : ZMod q → ℂ`. -/
def singleQuditOutput {q : ℕ} [NeZero q] (ψ' : ZMod q → ℂ) (a : ZMod q) : ZMod q → ℂ :=
  (quditX a * quditQFT) *ᵥ ψ'

theorem singleQuditOutput_def {q : ℕ} [NeZero q] (ψ' : ZMod q → ℂ) (a : ZMod q) :
    singleQuditOutput ψ' a = (quditX a * quditQFT) *ᵥ ψ' := by rfl

/-- The single-qudit i.i.d. pure-state channel `a ↦ X^a QFT |ψ'⟩` associated with `(α, S)`. -/
def iidSingleQuditChannel {q : ℕ} [NeZero q] (α : ℝ) (S : Finset (ZMod q))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    PureStateChannel (ZMod q) (ZMod q) where
  vec a := singleQuditOutput (iidSeedSingle α S) a
  inner_self_eq_one a := by
    rw [singleQuditOutput_def, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (quditX a)ᴴ,
      quditX_conjTranspose_mul, Matrix.one_mul, quditQFT_conjTranspose_mul, Matrix.one_mulVec,
      dotProduct]
    change ∑ x : ZMod q, star (iidSeedSingle α S x) * iidSeedSingle α S x = 1
    have hnorm : ∑ x : ZMod q, star (iidSeedSingle α S x) * iidSeedSingle α S x =
        ∑ x : ZMod q, (‖iidSeedSingle α S x‖ ^ 2 : ℂ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [RCLike.star_def, RCLike.conj_mul]; rfl
    rw [hnorm]
    exact_mod_cast sum_norm_sq_iidSeedSingle_eq_one hα0 hα1 hSne hSuniv

/-- Product-seed factorization of `codewordState` into single-qudit outputs
`X^{c_i} QFT |ψ'_i⟩`. -/
theorem codewordState_prod {q : ℕ} [NeZero q] {I : Type*} [Fintype I] [DecidableEq I]
    (ψ' : I → ZMod q → ℂ) (c : I → ZMod q) :
    codewordState (fun x ↦ ∏ i : I, ψ' i (x i)) c =
      fun x ↦ ∏ i : I, singleQuditOutput (ψ' i) (c i) (x i) := by
  rw [codewordState_def, multiQuditX_def, multiQuditQFT_def, Matrix.piKronecker_mul]
  ext x
  exact piKronecker_mulVec_prod (fun i ↦ quditX (c i) * quditQFT) ψ' x

/-- Product factorization of the i.i.d. codeword state `|ψ_c⟩ = ⨂_{i ∈ I} X^{c_i} QFT |ψ'⟩`
(Eq. `(51)–(55)`). -/
theorem codewordState_iidSeedState {q : ℕ} [NeZero q] {I : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (S : Finset (ZMod q)) (c : I → ZMod q) :
    codewordState (iidSeedState I α S) c =
      fun x ↦ ∏ i : I, singleQuditOutput (iidSeedSingle α S) (c i) (x i) :=
  codewordState_prod (fun _ ↦ iidSeedSingle α S) c

/-- Tensor-product factorization of the rank-one codeword density matrix `|ψ_c⟩⟨ψ_c|`. -/
theorem pureStateProjector_prod {q : ℕ} [NeZero q] {I : Type*} [Fintype I] [DecidableEq I]
    (ψ' : I → ZMod q → ℂ) (c : I → ZMod q) :
    pureStateProjector (codewordState (fun x ↦ ∏ i : I, ψ' i (x i)) c) =
      Matrix.piKronecker fun i : I ↦ pureStateProjector (singleQuditOutput (ψ' i) (c i)) := by
  ext x y
  rw [pureStateProjector_apply, codewordState_prod, Matrix.piKronecker_apply, star_prod,
    ← Finset.prod_mul_distrib]
  simp_rw [pureStateProjector_apply]

/-- Tensor-product factorization of `|ψ_c⟩⟨ψ_c|` for the i.i.d. seed `iidSeedState I α S`. -/
theorem pureStateProjector_codewordState_iidSeedState {q : ℕ} [NeZero q] {I : Type*}
    [Fintype I] [DecidableEq I] (α : ℝ) (S : Finset (ZMod q)) (c : I → ZMod q) :
    pureStateProjector (codewordState (iidSeedState I α S) c) =
      Matrix.piKronecker
        fun i : I ↦ pureStateProjector (singleQuditOutput (iidSeedSingle α S) (c i)) :=
  pureStateProjector_prod (fun _ ↦ iidSeedSingle α S) c

end IIDSeed

/-! ### Part 2: Exact Gram Spectrum Formula and Positivity for Interior Seeds -/

section GramSpectrumFormula

/-- The additive character `c ↦ ω^{x ⬝ᵥ c}` on a code `C ≤ (I → ZMod q)` induced by an
ambient vector `x : I → ZMod q`. -/
def dotAddChar {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (C : TauCeti.LinearCode (ZMod q) I) (x : I → ZMod q) : AddChar C ℂ where
  toFun c := WeylHeisenberg.rootOfUnity (x ⬝ᵥ c.1)
  map_zero_eq_one' := by simp
  map_add_eq_mul' c₁ c₂ := by
    rw [Submodule.coe_add, dotProduct_add, WeylHeisenberg.rootOfUnity_add]

theorem dotAddChar_def {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (C : TauCeti.LinearCode (ZMod q) I) (x : I → ZMod q) :
    dotAddChar C x =
      { toFun := fun c ↦ WeylHeisenberg.rootOfUnity (x ⬝ᵥ c.1)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun c₁ c₂ ↦ by
          rw [Submodule.coe_add, dotProduct_add, WeylHeisenberg.rootOfUnity_add] } := by rfl

@[simp, grind =]
theorem dotAddChar_apply {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (C : TauCeti.LinearCode (ZMod q) I) (x : I → ZMod q) (c : C) :
    (dotAddChar C x) c = WeylHeisenberg.rootOfUnity (x ⬝ᵥ c.1) := by rfl

theorem dotAddChar_zero {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (C : TauCeti.LinearCode (ZMod q) I) :
    dotAddChar C 0 = 1 := by
  ext c; simp

theorem dotAddChar_add {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (C : TauCeti.LinearCode (ZMod q) I) (x y : I → ZMod q) :
    dotAddChar C (x + y) = dotAddChar C x * dotAddChar C y := by
  ext c; simp [add_dotProduct, WeylHeisenberg.rootOfUnity_add]

theorem dotAddChar_neg {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (C : TauCeti.LinearCode (ZMod q) I) (x : I → ZMod q) :
    dotAddChar C (-x) = (dotAddChar C x)⁻¹ := by
  ext c; simp

theorem dotAddChar_sub {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (C : TauCeti.LinearCode (ZMod q) I) (x y : I → ZMod q) :
    dotAddChar C (x - y) = dotAddChar C x * (dotAddChar C y)⁻¹ := by
  rw [sub_eq_add_neg, dotAddChar_add, dotAddChar_neg]

/-- The kernel of `x ↦ dotAddChar C x` is precisely the Euclidean dual `C.euclideanDual`. -/
theorem dotAddChar_eq_one_iff {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (C : TauCeti.LinearCode (ZMod q) I) (x : I → ZMod q) :
    dotAddChar C x = 1 ↔ x ∈ C.euclideanDual := by
  rw [Submodule.mem_euclideanDual']
  constructor
  · intro h c hc
    have h1 := DFunLike.congr_fun h ⟨c, hc⟩
    rw [dotAddChar_apply, one_apply, WeylHeisenberg.rootOfUnity_eq_one_iff] at h1
    exact h1
  · intro h
    ext c
    rw [dotAddChar_apply, one_apply, WeylHeisenberg.rootOfUnity_eq_one_iff]
    exact h c.1 c.2

/-- Two ambient vectors induce the same character on `C` iff their difference lies in
`C.euclideanDual`. -/
theorem dotAddChar_eq_iff {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (C : TauCeti.LinearCode (ZMod q) I) (x y : I → ZMod q) :
    dotAddChar C x = dotAddChar C y ↔ x - y ∈ C.euclideanDual := by
  rw [← dotAddChar_eq_one_iff, dotAddChar_sub, mul_inv_eq_one]

/-- Every complex additive character on `C ≤ (I → ZMod q)` over a prime field `ZMod q` is realized
as `dotAddChar C x` for some `x : I → ZMod q`. -/
theorem surjective_dotAddChar {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
    (C : TauCeti.LinearCode (ZMod q) I) :
    Function.Surjective (dotAddChar C) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype (AddChar C ℂ) := Fintype.ofFinite (AddChar C ℂ)
  let _ : Fintype ((I → ZMod q) ⧸ C.euclideanDual) :=
    Fintype.ofFinite ((I → ZMod q) ⧸ C.euclideanDual)
  let ψ : ((I → ZMod q) ⧸ C.euclideanDual) → AddChar C ℂ :=
    Quotient.lift (dotAddChar C) fun x y hxy ↦
      (dotAddChar_eq_iff C x y).mpr
        ((Submodule.Quotient.eq C.euclideanDual).mp (Quotient.sound hxy))
  have hψ_inj : Function.Injective ψ := by
    intro q₁ q₂ hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective C.euclideanDual q₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective C.euclideanDual q₂
    change dotAddChar C x = dotAddChar C y at hq
    exact (Submodule.Quotient.eq C.euclideanDual).mpr ((dotAddChar_eq_iff C x y).mp hq)
  have hcard_quot :
      Fintype.card ((I → ZMod q) ⧸ C.euclideanDual) = Fintype.card (AddChar C ℂ) := by
    have hmul : Nat.card ((I → ZMod q) ⧸ C.euclideanDual) * Nat.card C.euclideanDual =
        Nat.card (I → ZMod q) :=
      (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup C.euclideanDual.toAddSubgroup).symm
    have hdual := Submodule.natCard_mul_natCard_euclideanDual C
    have hambient : Nat.card (I → ZMod q) = Nat.card (ZMod q) ^ Fintype.card I := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Nat.card_eq_fintype_card]
    have hpos : 0 < Nat.card C.euclideanDual := Nat.card_pos
    have hnat : Nat.card ((I → ZMod q) ⧸ C.euclideanDual) = Nat.card C := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [hmul, hambient, ← hdual]
    rw [← Nat.card_eq_fintype_card, hnat, Nat.card_eq_fintype_card, AddChar.card_eq]
  have hψ_surj : Function.Surjective ψ :=
    ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_quot⟩).2
  intro χ
  obtain ⟨s, rfl⟩ := hψ_surj χ
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective C.euclideanDual s
  exact ⟨x, rfl⟩

/-- Exact formula for the Gram eigenvalue `κ_χ` in terms of the squared amplitudes `‖ψ x‖ ^ 2`
over the dual coset `{x | dotAddChar C x = χ}`. -/
theorem gramEigenvalue_eq_card_mul_sum {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (χ : AddChar C ℂ) [DecidablePred (fun x ↦ dotAddChar C x = χ)] :
    gramEigenvalue C ψ χ = ((codewords C).card : ℝ) *
      ∑ x : I → ZMod q, if dotAddChar C x = χ then ‖ψ x‖ ^ 2 else 0 := by
  classical
  have hcomplex : (gramEigenvalue C ψ χ : ℂ) = ((codewords C).card : ℂ) *
      ∑ x : I → ZMod q, if dotAddChar C x = χ then (‖ψ x‖ ^ 2 : ℂ) else 0 := by
    rw [← sum_gramCorr_mul_eq_coe_gramEigenvalue]
    have hterm : ∀ c ∈ codewords C, gramCorr ψ c.1 * χ c = ∑ x : I → ZMod q,
        (‖ψ x‖ ^ 2 : ℂ) * ((dotAddChar C x)⁻¹ c * χ c) := fun c _ ↦ by
      rw [gramCorr_def, inner_codewordState_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_assoc, zero_sub, AddChar.inv_apply, dotAddChar_apply, Submodule.coe_neg]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, sum_addChar_inv_mul (dotAddChar C x) χ]
    split_ifs <;> simp [mul_comm]
  have hreal : (gramEigenvalue C ψ χ : ℂ) = (((codewords C).card : ℝ) *
      ∑ x : I → ZMod q, if dotAddChar C x = χ then ‖ψ x‖ ^ 2 else 0 : ℝ) := by
    rw [hcomplex]; push_cast
    refine congrArg (((codewords C).card : ℂ) * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
    split_ifs <;> simp
  exact_mod_cast hreal

/-- If a seed state `ψ` has no zero amplitudes, then every Gram eigenvalue `gramEigenvalue C ψ χ`
is strictly positive. -/
theorem gramEigenvalue_pos_of_forall_ne_zero {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (C : TauCeti.LinearCode (ZMod q) I) {ψ : (I → ZMod q) → ℂ}
    (hψ : ∀ x : I → ZMod q, ψ x ≠ 0) (χ : AddChar C ℂ) :
    0 < gramEigenvalue C ψ χ := by
  classical
  rw [gramEigenvalue_eq_card_mul_sum]
  obtain ⟨x₀, hx₀⟩ := surjective_dotAddChar C χ
  have hcard : (0 : ℝ) < ((codewords C).card : ℝ) := by
    rw [card_codewords]; exact_mod_cast Nat.pow_pos (Fact.out : q.Prime).pos
  have hsum : 0 < ∑ x : I → ZMod q, if dotAddChar C x = χ then ‖ψ x‖ ^ 2 else 0 := by
    refine Finset.sum_pos' (fun x _ ↦ by split_ifs <;> positivity) ⟨x₀, Finset.mem_univ _, ?_⟩
    simp only [hx₀, ↓reduceIte]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hψ x₀))
  exact mul_pos hcard hsum

/-- If `∀ x, ψ x ≠ 0`, then the codeword Gram matrix `codewordGram C ψ` is positive definite. -/
theorem posDef_codewordGram_of_forall_ne_zero {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (C : TauCeti.LinearCode (ZMod q) I) {ψ : (I → ZMod q) → ℂ}
    (hψ : ∀ x : I → ZMod q, ψ x ≠ 0) :
    (codewordGram C ψ).PosDef :=
  (posDef_codewordGram_iff_forall_gramEigenvalue_pos C ψ).mpr
    (gramEigenvalue_pos_of_forall_ne_zero C hψ)

/-- For an interior i.i.d. PSC (`0 < α < 1`, `S` nonempty and proper), every Gram eigenvalue is
strictly positive. -/
theorem gramEigenvalue_iidSeedState_pos {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (C : TauCeti.LinearCode (ZMod q) I) {α : ℝ} {S : Finset (ZMod q)}
    (hα0 : 0 < α) (hα1 : α < 1) (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ)
    (χ : AddChar C ℂ) :
    0 < gramEigenvalue C (iidSeedState I α S) χ :=
  gramEigenvalue_pos_of_forall_ne_zero C (iidSeedState_ne_zero I hα0 hα1 hSne hSuniv) χ

/-- Positive definiteness of `codewordGram C (iidSeedState I α S)` for interior i.i.d. PSCs. -/
theorem posDef_codewordGram_iidSeedState {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (C : TauCeti.LinearCode (ZMod q) I) {α : ℝ} {S : Finset (ZMod q)}
    (hα0 : 0 < α) (hα1 : α < 1) (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ) :
    (codewordGram C (iidSeedState I α S)).PosDef :=
  posDef_codewordGram_of_forall_ne_zero C (iidSeedState_ne_zero I hα0 hα1 hSne hSuniv)

/-- Product factorization of the Gram correlation `gramCorr` for product seeds. -/
theorem gramCorr_prod {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (ψ' : I → ZMod q → ℂ) (c : I → ZMod q) :
    gramCorr (fun x ↦ ∏ i : I, ψ' i (x i)) c =
      ∏ i : I, ∑ y : ZMod q, (‖ψ' i y‖ ^ 2 : ℂ) * WeylHeisenberg.rootOfUnity (y * (-c i)) := by
  rw [gramCorr_def, inner_codewordState_eq_sum, zero_sub]
  have hterm : ∀ x : I → ZMod q,
      (‖∏ i : I, ψ' i (x i)‖ ^ 2 : ℂ) * WeylHeisenberg.rootOfUnity (x ⬝ᵥ (-c)) =
        ∏ i : I, (‖ψ' i (x i)‖ ^ 2 : ℂ) * WeylHeisenberg.rootOfUnity (x i * (-c i)) := by
    intro x
    rw [norm_prod, Complex.ofReal_prod, ← Finset.prod_pow,
      show x ⬝ᵥ (-c) = ∑ i : I, x i * (-c i) from rfl, ← WeylHeisenberg.rootOfUnity_prod,
      Finset.prod_mul_distrib]
  simp_rw [hterm]
  exact (Fintype.prod_sum fun i y ↦
    (‖ψ' i y‖ ^ 2 : ℂ) * WeylHeisenberg.rootOfUnity (y * (-c i))).symm

/-- Binary `q = 2, S = {0}` specialization: `gramCorr (iidSeedState I α {0}) c = (2α - 1)^{wt(c)}`
for `0 ≤ α ≤ 1`. -/
theorem gramCorr_iidSeedState_binary {I : Type*} [Fintype I] [DecidableEq I] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (c : I → ZMod 2) :
    gramCorr (iidSeedState I α ({0} : Finset (ZMod 2))) c =
      ((2 * α - 1 : ℝ) : ℂ) ^ (Finset.univ.filter (fun i ↦ c i ≠ 0)).card := by
  change gramCorr (fun x ↦ ∏ i : I, iidSeedSingle α ({0} : Finset (ZMod 2)) (x i)) c = _
  rw [gramCorr_prod]
  have hroot1 : WeylHeisenberg.rootOfUnity (1 : ZMod 2) = -1 := by
    rw [WeylHeisenberg.rootOfUnity_def, show (1 : ZMod 2).val = 1 from by decide]
    push_cast; ring_nf
    exact Complex.exp_pi_mul_I
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hfactor : ∀ i : I,
      (∑ y : ZMod 2, (‖iidSeedSingle α ({0} : Finset (ZMod 2)) y‖ ^ 2 : ℂ) *
          WeylHeisenberg.rootOfUnity (y * (-c i))) =
        if c i ≠ 0 then ((2 * α - 1 : ℝ) : ℂ) else 1 := fun i ↦ by
    have h0 : ‖iidSeedSingle α ({0} : Finset (ZMod 2)) 0‖ ^ 2 = α := by
      rw [iidSeedSingle_of_mem α (Finset.mem_singleton_self 0), Finset.card_singleton]
      simp [Real.sq_sqrt hα0]
    have h1 : ‖iidSeedSingle α ({0} : Finset (ZMod 2)) 1‖ ^ 2 = 1 - α := by
      rw [iidSeedSingle_of_notMem α (by decide), Finset.card_singleton]
      simp [Real.sq_sqrt (sub_nonneg.mpr hα1)]
    have h0c : (‖iidSeedSingle α ({0} : Finset (ZMod 2)) 0‖ : ℂ) ^ 2 = (α : ℂ) := by
      exact_mod_cast h0
    have h1c : (‖iidSeedSingle α ({0} : Finset (ZMod 2)) 1‖ : ℂ) ^ 2 = ((1 - α : ℝ) : ℂ) := by
      exact_mod_cast h1
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (c i) with hci | hci <;> rw [hci]
    · rw [huniv2, Finset.sum_pair (by decide), h0c, h1c]
      simp
    · rw [huniv2, Finset.sum_pair (by decide), h0c, h1c, zero_mul,
        WeylHeisenberg.rootOfUnity_zero, mul_one,
        show (1 : ZMod 2) * -(1 : ZMod 2) = (1 : ZMod 2) from by decide, hroot1]
      simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
      push_cast; ring
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

end GramSpectrumFormula

/-! ### Part 3: SPC Specialization and Outcome Probabilities -/

section SPCSpecialization

section OutcomeProbabilities

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]

/-- Conclusive affine-subspace outcome probability
`p_V(β) = ∑_M β_V(M) |V^⊥|^2 / (η_V(M) |C|)` (Eq. `(274)–(281)`). -/
def spcOutcomeProb (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) : ℝ :=
  ∑ m ∈ dualCosets V,
    β V m * ((charAnnihilatorFinset V).card : ℝ) ^ 2 /
      (etaValue C κ V m * ((codewords C).card : ℝ))

theorem spcOutcomeProb_def (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) :
    spcOutcomeProb C κ β V = ∑ m ∈ dualCosets V,
      β V m * ((charAnnihilatorFinset V).card : ℝ) ^ 2 /
        (etaValue C κ V m * ((codewords C).card : ℝ)) := by rfl

/-- Exact equality between `spcOutcomeProb` and the subspace term inside `betaLPObj`
(Eq. `(60)–(69)` vs Eq. `(274)–(281)`). -/
theorem spcOutcomeProb_eq_betaLPObj_term (C : TauCeti.LinearCode (ZMod q) I)
    (κ : AddChar C ℂ → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) :
    spcOutcomeProb C κ β V = ∑ m ∈ dualCosets V,
      β V m *
        (((q ^ (2 * (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)) : ℕ) : ℝ) /
          (etaValue C κ V m * ((codewords C).card : ℝ))) := by
  rw [spcOutcomeProb_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpow : ((charAnnihilatorFinset V).card : ℝ) ^ 2 =
      ((q ^ (2 * (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)) : ℕ) : ℝ) := by
    rw [card_charAnnihilatorFinset]
    push_cast
    rw [← pow_mul, mul_comm 2]
  rw [hpow, mul_div_assoc]

/-- Decomposition of the `β`-LP objective as a sum of `spcOutcomeProb` weighted by rewards. -/
theorem betaLPObj_eq_sum_spcOutcomeProb (C : TauCeti.LinearCode (ZMod q) I)
    (κ : AddChar C ℂ → ℝ) (R : Submodule (ZMod q) C → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    betaLPObj C κ R β = ∑ V ∈ properCodeSubspaces C, spcOutcomeProb C κ β V * R V := by
  rw [betaLPObj_def]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [spcOutcomeProb_eq_betaLPObj_term, Finset.sum_mul]

/-- Uniqueness of the syndrome coset `s : C ⧸ V` containing a given codeword `c : C`. -/
theorem existsUnique_mem_affineCoset {C : TauCeti.LinearCode (ZMod q) I}
    (V : Submodule (ZMod q) C) (c : C) :
    ∃! s : C ⧸ V, c ∈ affineCoset V s :=
  ⟨Submodule.Quotient.mk c, mem_affineCoset_iff.mpr rfl,
    fun _ hs ↦ (mem_affineCoset_iff.mp hs).symm⟩

end OutcomeProbabilities

section POVMOutcomeTraces

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- Born probability `Re Tr(Π_{V, s} |ψ_c⟩⟨ψ_c|)` of `povmFromBeta C ψ β` on codeword `c`,
evaluating to `spcOutcomeProb` when `c ∈ affineCoset V s` and `0` otherwise. -/
theorem re_trace_povmFromBeta_mul_codewordState {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) (c : C) :
    RCLike.re ((povmFromBeta C ψ β).«Π» V s * pureStateProjector (codewordState ψ c.1)).trace =
      if c ∈ affineCoset V s then spcOutcomeProb C (gramEigenvalue C ψ) β V else 0 := by
  rw [«povmFromBeta_Π», Finset.sum_mul, trace_sum, map_sum]
  split_ifs with hc
  · rw [spcOutcomeProb_eq_betaLPObj_term]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul,
      trace_pureStateProjector_zetaVec_mul_codewordState_of_mem hκ m hc]
    norm_cast
  · exact Finset.sum_eq_zero fun m _ ↦ by
      rw [Matrix.smul_mul, trace_smul,
        trace_pureStateProjector_zetaVec_mul_codewordState_of_notMem hκ m hc, smul_zero, map_zero]

/-- On the matching syndrome coset `c ∈ affineCoset V s`, `spcOutcomeProb` equals the Born
probability `Re Tr((povmFromBeta C ψ β).«Π» V s * |ψ_c⟩⟨ψ_c|)`. -/
theorem spcOutcomeProb_eq_re_trace {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    {V : Submodule (ZMod q) C} {s : C ⧸ V} {c : C} (hc : c ∈ affineCoset V s) :
    spcOutcomeProb C (gramEigenvalue C ψ) β V =
      RCLike.re ((povmFromBeta C ψ β).«Π» V s *
        pureStateProjector (codewordState ψ c.1)).trace := by
  rw [re_trace_povmFromBeta_mul_codewordState hκ β V s c, ite_eq_left_iff.mpr fun h ↦ absurd hc h]

/-- Erasure probability `Re Tr((povmFromBeta C ψ β).«Π_e» * |ψ_c⟩⟨ψ_c|)` on any normalized
codeword state `|ψ_c⟩`. -/
theorem re_trace_povmFromBeta_erasure_mul_codewordState {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hψ : ∑ x : I → ZMod q, ‖ψ x‖ ^ 2 = 1)
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) (c : C) :
    RCLike.re ((povmFromBeta C ψ β).«Π_e» * pureStateProjector (codewordState ψ c.1)).trace =
      1 - ∑ V ∈ properCodeSubspaces C, spcOutcomeProb C (gramEigenvalue C ψ) β V := by
  classical
  rw [«povmFromBeta_Π_e», Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_pureStateProjector,
    inner_codewordState_self_eq_one hψ c.1, map_sub, RCLike.one_re, Finset.sum_mul, trace_sum,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [Finset.sum_mul, trace_sum, map_sum]
  simp_rw [re_trace_povmFromBeta_mul_codewordState hκ β V _ c, mem_affineCoset_iff,
    eq_comm (b := _)]
  rw [Finset.sum_ite_eq']
  simp only [mem_syndromeCosets, ↓reduceIte]

end POVMOutcomeTraces

section SPCBounds

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]

/-- Dimension of the single-parity-check code over `ZMod q` on a nonempty finite
coordinate set. -/
theorem finrank_singleParityCheckCode [Nonempty I] :
    Module.finrank (ZMod q) (TauCeti.singleParityCheckCode (ZMod q) I) = Fintype.card I - 1 :=
  TauCeti.finrank_singleParityCheckCode

/-- Cardinality of `codewords (TauCeti.singleParityCheckCode (ZMod q) I)`. -/
theorem card_codewords_singleParityCheckCode [Nonempty I] :
    (codewords (TauCeti.singleParityCheckCode (ZMod q) I)).card = q ^ (Fintype.card I - 1) := by
  rw [card_codewords, finrank_singleParityCheckCode]

/-- Canonical linear-equation reward for a subspace `V` of a single-parity-check code. -/
theorem canonicalReward_singleParityCheckCode [Nonempty I]
    (V : Submodule (ZMod q) (TauCeti.singleParityCheckCode (ZMod q) I)) :
    canonicalReward (TauCeti.singleParityCheckCode (ZMod q) I) V =
      ((Fintype.card I - 1 - Module.finrank (ZMod q) V : ℕ) : ℝ) := by
  rw [canonicalReward_def, finrank_singleParityCheckCode]

/-- Specialization of `betaLPObj` to `TauCeti.singleParityCheckCode (ZMod q) I` and
`canonicalReward` (Eq. `(60)–(69)`). -/
theorem betaLPObj_singleParityCheckCode [Nonempty I]
    (κ : AddChar (TauCeti.singleParityCheckCode (ZMod q) I) ℂ → ℝ)
    (β : (V : Submodule (ZMod q) (TauCeti.singleParityCheckCode (ZMod q) I)) →
      (AddChar (TauCeti.singleParityCheckCode (ZMod q) I) ℂ ⧸ charAnnihilator V) → ℝ) :
    betaLPObj (TauCeti.singleParityCheckCode (ZMod q) I) κ
        (canonicalReward (TauCeti.singleParityCheckCode (ZMod q) I)) β =
      ∑ V ∈ properCodeSubspaces (TauCeti.singleParityCheckCode (ZMod q) I),
        spcOutcomeProb (TauCeti.singleParityCheckCode (ZMod q) I) κ β V *
          ((Fintype.card I - 1 - Module.finrank (ZMod q) V : ℕ) : ℝ) := by
  rw [betaLPObj_eq_sum_spcOutcomeProb]
  simp_rw [canonicalReward_singleParityCheckCode]

end SPCBounds

/-- Threshold equation characterizing `α_{(k, D)}^{Affine-Filtering}` where the SPC LP objective
equals `D - k` (Eq. `(60)–(69)`). -/
def spcThresholdCond (q : ℕ) [Fact q.Prime] (I : Type*) [Fintype I]
    (κ : AddChar (TauCeti.singleParityCheckCode (ZMod q) I) ℂ → ℝ)
    (β : (V : Submodule (ZMod q) (TauCeti.singleParityCheckCode (ZMod q) I)) →
      (AddChar (TauCeti.singleParityCheckCode (ZMod q) I) ℂ ⧸ charAnnihilator V) → ℝ)
    (k : ℝ) : Prop :=
  betaLPObj (TauCeti.singleParityCheckCode (ZMod q) I) κ
    (canonicalReward (TauCeti.singleParityCheckCode (ZMod q) I)) β = (Fintype.card I : ℝ) - k

theorem spcThresholdCond_def (q : ℕ) [Fact q.Prime] (I : Type*) [Fintype I]
    (κ : AddChar (TauCeti.singleParityCheckCode (ZMod q) I) ℂ → ℝ)
    (β : (V : Submodule (ZMod q) (TauCeti.singleParityCheckCode (ZMod q) I)) →
      (AddChar (TauCeti.singleParityCheckCode (ZMod q) I) ℂ ⧸ charAnnihilator V) → ℝ)
    (k : ℝ) :
    spcThresholdCond q I κ β k =
      (betaLPObj (TauCeti.singleParityCheckCode (ZMod q) I) κ
        (canonicalReward (TauCeti.singleParityCheckCode (ZMod q) I)) β =
          (Fintype.card I : ℝ) - k) := by rfl

theorem spcThresholdCond_iff_sum {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [Nonempty I]
    (κ : AddChar (TauCeti.singleParityCheckCode (ZMod q) I) ℂ → ℝ)
    (β : (V : Submodule (ZMod q) (TauCeti.singleParityCheckCode (ZMod q) I)) →
      (AddChar (TauCeti.singleParityCheckCode (ZMod q) I) ℂ ⧸ charAnnihilator V) → ℝ)
    (k : ℝ) :
    spcThresholdCond q I κ β k ↔
      (∑ V ∈ properCodeSubspaces (TauCeti.singleParityCheckCode (ZMod q) I),
        spcOutcomeProb (TauCeti.singleParityCheckCode (ZMod q) I) κ β V *
          ((Fintype.card I - 1 - Module.finrank (ZMod q) V : ℕ) : ℝ)) =
        (Fintype.card I : ℝ) - k := by
  rw [spcThresholdCond_def, betaLPObj_singleParityCheckCode]

/-- When `β` is optimal for the i.i.d. PSC `iidSeedState I α S`, `spcThresholdCond` holds iff the
optimal affine filtering SDP value equals `|I| - k`. -/
theorem spcThresholdCond_optimal_iid_iff {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] {α : ℝ} {S : Finset (ZMod q)}
    (hα0 : 0 < α) (hα1 : α < 1) (hSne : S.Nonempty) (hSuniv : S ≠ Finset.univ)
    {β : (V : Submodule (ZMod q) (TauCeti.singleParityCheckCode (ZMod q) I)) →
      (AddChar (TauCeti.singleParityCheckCode (ZMod q) I) ℂ ⧸ charAnnihilator V) → ℝ}
    (hopt : betaLPObj (TauCeti.singleParityCheckCode (ZMod q) I)
        (gramEigenvalue (TauCeti.singleParityCheckCode (ZMod q) I) (iidSeedState I α S))
        (canonicalReward (TauCeti.singleParityCheckCode (ZMod q) I)) β =
      optimalBetaLP (TauCeti.singleParityCheckCode (ZMod q) I)
        (gramEigenvalue (TauCeti.singleParityCheckCode (ZMod q) I) (iidSeedState I α S))
        (canonicalReward (TauCeti.singleParityCheckCode (ZMod q) I)))
    (k : ℝ) :
    spcThresholdCond q I
        (gramEigenvalue (TauCeti.singleParityCheckCode (ZMod q) I) (iidSeedState I α S)) β k ↔
      optimalAffineFilteringSDP (TauCeti.singleParityCheckCode (ZMod q) I) (iidSeedState I α S)
        (canonicalReward (TauCeti.singleParityCheckCode (ZMod q) I)) =
        (Fintype.card I : ℝ) - k := by
  have hκ := gramEigenvalue_iidSeedState_pos (TauCeti.singleParityCheckCode (ZMod q) I)
    hα0 hα1 hSne hSuniv
  rw [spcThresholdCond_def, hopt, ← optimalAffineFilteringSDP_eq_optimalBetaLP hκ]

end SPCSpecialization

/-! ### Part 4: Algorithm 1 (`Affine-Filtering+GE`) Embedding and Soundness -/

section Algorithm1Decoder

/-- Column embedding `(H_loc)^{I_j}` placing column `m` of `H_loc` at global coordinate
`I_j m` and setting all columns outside `Set.range I_j` to `0` (Eq. `(289)`). -/
def embedLocalMatrix {ι_loc ι_glob ρ F : Type*} [Fintype ι_loc] [DecidableEq ι_glob]
    [Semiring F] (I_j : ι_loc ↪ ι_glob) (H_loc : Matrix ρ ι_loc F) : Matrix ρ ι_glob F :=
  Matrix.of fun r n ↦ ∑ m : ι_loc, if I_j m = n then H_loc r m else 0

theorem embedLocalMatrix_def {ι_loc ι_glob ρ F : Type*} [Fintype ι_loc] [DecidableEq ι_glob]
    [Semiring F] (I_j : ι_loc ↪ ι_glob) (H_loc : Matrix ρ ι_loc F) :
    embedLocalMatrix I_j H_loc =
      Matrix.of fun r n ↦ ∑ m : ι_loc, if I_j m = n then H_loc r m else 0 := by rfl

@[simp, grind =]
theorem embedLocalMatrix_apply_embedding {ι_loc ι_glob ρ F : Type*} [Fintype ι_loc]
    [DecidableEq ι_glob] [Semiring F] (I_j : ι_loc ↪ ι_glob) (H_loc : Matrix ρ ι_loc F)
    (r : ρ) (m : ι_loc) :
    embedLocalMatrix I_j H_loc r (I_j m) = H_loc r m := by
  classical
  rw [embedLocalMatrix_def, Matrix.of_apply]
  have hiff : ∀ m' : ι_loc, (I_j m' = I_j m) ↔ (m' = m) := fun m' ↦ I_j.injective.eq_iff
  simp_rw [hiff]
  simp

theorem embedLocalMatrix_apply_of_notMem_range {ι_loc ι_glob ρ F : Type*} [Fintype ι_loc]
    [DecidableEq ι_glob] [Semiring F] (I_j : ι_loc ↪ ι_glob) (H_loc : Matrix ρ ι_loc F)
    (r : ρ) {n : ι_glob} (hn : n ∉ Set.range I_j) :
    embedLocalMatrix I_j H_loc r n = 0 := by
  rw [embedLocalMatrix_def, Matrix.of_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hne : I_j m ≠ n := fun h ↦ hn ⟨m, h⟩
  simp [hne]

@[simp]
theorem embedLocalMatrix_mulVec {ι_loc ι_glob ρ F : Type*} [Fintype ι_loc] [Fintype ι_glob]
    [DecidableEq ι_glob] [Semiring F] (I_j : ι_loc ↪ ι_glob) (H_loc : Matrix ρ ι_loc F)
    (c : ι_glob → F) :
    embedLocalMatrix I_j H_loc *ᵥ c = H_loc *ᵥ (c ∘ I_j) := by
  ext r
  simp only [mulVec, dotProduct, embedLocalMatrix_def, Matrix.of_apply, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp

/-- Existence of a `(dim C_loc - dim V) × |ι_loc|` parity-check matrix `H_V` over `ZMod q`
representing `parityCheckMap V` on `C_loc`. -/
theorem exists_subspaceParityCheckMatrix {q : ℕ} [Fact q.Prime] {ι_loc : Type*}
    [Fintype ι_loc] (C_loc : TauCeti.LinearCode (ZMod q) ι_loc)
    (V : Submodule (ZMod q) C_loc) :
    ∃ H_V : Matrix (Fin (Module.finrank (ZMod q) C_loc - Module.finrank (ZMod q) V))
        ι_loc (ZMod q),
      (∀ c : C_loc, H_V *ᵥ c.1 = parityCheckMap V c) ∧
      (∀ c₁ c₂ : C_loc, H_V *ᵥ c₁.1 = H_V *ᵥ c₂.1 ↔
        (Submodule.Quotient.mk c₁ : C_loc ⧸ V) = Submodule.Quotient.mk c₂) ∧
      (∀ c : C_loc, H_V *ᵥ c.1 = 0 ↔ c ∈ V) := by
  classical
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl C_loc
  let L : (ι_loc → ZMod q) →ₗ[ZMod q]
      (Fin (Module.finrank (ZMod q) C_loc - Module.finrank (ZMod q) V) → ZMod q) :=
    (parityCheckMap V).comp (C_loc.projectionOnto W hcompl)
  let H_V : Matrix (Fin (Module.finrank (ZMod q) C_loc - Module.finrank (ZMod q) V))
      ι_loc (ZMod q) := Matrix.of fun r m ↦ L (Pi.single m (1 : ZMod q)) r
  have hmulVec : ∀ x : ι_loc → ZMod q, H_V *ᵥ x = L x := fun x ↦ by
    have hx : x = ∑ m : ι_loc, x m • Pi.single m (1 : ZMod q) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    ext r
    conv_rhs => rw [hx, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, H_V,
      Matrix.of_apply, mul_comm]
  have hcoe : ∀ c : C_loc, H_V *ᵥ c.1 = parityCheckMap V c := fun c ↦ by
    rw [hmulVec]
    change parityCheckMap V (C_loc.projectionOnto W hcompl c.1) = parityCheckMap V c
    rw [Submodule.projectionOnto_apply_left hcompl c]
  refine ⟨H_V, hcoe, fun c₁ c₂ ↦ ?_, fun c ↦ ?_⟩
  · rw [hcoe c₁, hcoe c₂, parityCheckMap_eq_iff]
  · rw [hcoe c, ← LinearMap.mem_ker, ker_parityCheckMap]

/-- Chosen ambient parity-check matrix `H_V` for a subspace `V` of `C_loc`. -/
def subspaceCheckMatrix {q : ℕ} [Fact q.Prime] {ι_loc : Type*} [Fintype ι_loc]
    {C_loc : TauCeti.LinearCode (ZMod q) ι_loc} (V : Submodule (ZMod q) C_loc) :
    Matrix (Fin (Module.finrank (ZMod q) C_loc - Module.finrank (ZMod q) V)) ι_loc (ZMod q) :=
  Classical.choose (exists_subspaceParityCheckMatrix C_loc V)

theorem subspaceCheckMatrix_mulVec_coe {q : ℕ} [Fact q.Prime] {ι_loc : Type*} [Fintype ι_loc]
    {C_loc : TauCeti.LinearCode (ZMod q) ι_loc} (V : Submodule (ZMod q) C_loc) (c : C_loc) :
    subspaceCheckMatrix V *ᵥ c.1 = parityCheckMap V c :=
  (Classical.choose_spec (exists_subspaceParityCheckMatrix C_loc V)).1 c

theorem subspaceCheckMatrix_mulVec_eq_iff {q : ℕ} [Fact q.Prime] {ι_loc : Type*} [Fintype ι_loc]
    {C_loc : TauCeti.LinearCode (ZMod q) ι_loc} (V : Submodule (ZMod q) C_loc) (c₁ c₂ : C_loc) :
    subspaceCheckMatrix V *ᵥ c₁.1 = subspaceCheckMatrix V *ᵥ c₂.1 ↔
      (Submodule.Quotient.mk c₁ : C_loc ⧸ V) = Submodule.Quotient.mk c₂ :=
  (Classical.choose_spec (exists_subspaceParityCheckMatrix C_loc V)).2.1 c₁ c₂

theorem subspaceCheckMatrix_mulVec_eq_zero_iff {q : ℕ} [Fact q.Prime] {ι_loc : Type*}
    [Fintype ι_loc] {C_loc : TauCeti.LinearCode (ZMod q) ι_loc} (V : Submodule (ZMod q) C_loc)
    (c : C_loc) :
    subspaceCheckMatrix V *ᵥ c.1 = 0 ↔ c ∈ V :=
  (Classical.choose_spec (exists_subspaceParityCheckMatrix C_loc V)).2.2 c

/-- Syndrome vector `s ∈ Fin (dim C_loc - dim V) → ZMod q` associated with `s : C_loc ⧸ V`. -/
def subspaceSyndrome {q : ℕ} [Fact q.Prime] {ι_loc : Type*} [Fintype ι_loc]
    {C_loc : TauCeti.LinearCode (ZMod q) ι_loc} (V : Submodule (ZMod q) C_loc)
    (s : C_loc ⧸ V) :
    Fin (Module.finrank (ZMod q) C_loc - Module.finrank (ZMod q) V) → ZMod q :=
  subspaceCheckMatrix V *ᵥ (Quotient.out s).1

theorem subspaceSyndrome_def {q : ℕ} [Fact q.Prime] {ι_loc : Type*} [Fintype ι_loc]
    {C_loc : TauCeti.LinearCode (ZMod q) ι_loc} (V : Submodule (ZMod q) C_loc)
    (s : C_loc ⧸ V) :
    subspaceSyndrome V s = subspaceCheckMatrix V *ᵥ (Quotient.out s).1 := by rfl

theorem subspaceSyndrome_eq_parityCheckEquiv {q : ℕ} [Fact q.Prime] {ι_loc : Type*}
    [Fintype ι_loc] {C_loc : TauCeti.LinearCode (ZMod q) ι_loc} (V : Submodule (ZMod q) C_loc)
    (s : C_loc ⧸ V) :
    subspaceSyndrome V s = parityCheckEquiv V s := by
  have hout : (Submodule.Quotient.mk (Quotient.out s) : C_loc ⧸ V) = s := Quotient.out_eq s
  rw [subspaceSyndrome_def, subspaceCheckMatrix_mulVec_coe, parityCheckMap_apply, hout]

/-- A local codeword `c : C_loc` belongs to `affineCoset V s` iff `subspaceCheckMatrix V *ᵥ c.1`
equals `subspaceSyndrome V s` (Eq. `(286)`). -/
theorem subspaceCheckMatrix_mulVec_eq_subspaceSyndrome_iff {q : ℕ} [Fact q.Prime]
    {ι_loc : Type*} [Fintype ι_loc] {C_loc : TauCeti.LinearCode (ZMod q) ι_loc}
    (V : Submodule (ZMod q) C_loc) (s : C_loc ⧸ V) (c : C_loc) :
    subspaceCheckMatrix V *ᵥ c.1 = subspaceSyndrome V s ↔ c ∈ affineCoset V s := by
  have hout : (Submodule.Quotient.mk (Quotient.out s) : C_loc ⧸ V) = s := Quotient.out_eq s
  rw [subspaceSyndrome_def, subspaceCheckMatrix_mulVec_eq_iff, hout, mem_affineCoset_iff]

/-- Every syndrome vector in `Fin (dim C_loc - dim V) → ZMod q` arises as
`subspaceSyndrome V s`. -/
theorem surjective_subspaceSyndrome {q : ℕ} [Fact q.Prime] {ι_loc : Type*} [Fintype ι_loc]
    {C_loc : TauCeti.LinearCode (ZMod q) ι_loc} (V : Submodule (ZMod q) C_loc) :
    Function.Surjective (subspaceSyndrome V) := by
  intro y
  exact ⟨(parityCheckEquiv V).symm y, by simp [subspaceSyndrome_eq_parityCheckEquiv]⟩

/-- Disjoint local SPC partition `⊔_{j ∈ J} I_j ⊔ I_single = ι_glob` of a global code
`H.checkedBy` with global-to-local codeword compatibility (Algorithm 1, lines 194–195). -/
structure SPCDisjointPartition {q : ℕ} [Fact q.Prime]
    {M_glob ι_glob ι_loc : Type*} (J : Type*) [Fintype ι_glob]
    (H : Matrix M_glob ι_glob (ZMod q)) (C_loc : TauCeti.LinearCode (ZMod q) ι_loc) where
  /-- Disjoint local support embeddings `I_j : ι_loc ↪ ι_glob`. -/
  I_sup : J → ι_loc ↪ ι_glob
  /-- Unpaired coordinates `I_single ⊆ ι_glob` measured by single-qudit USD. -/
  I_single : Finset ι_glob
  /-- Distinct SPC supports `I_{j₁}` and `I_{j₂}` have disjoint coordinate ranges. -/
  pairwise_disjoint : Pairwise fun j₁ j₂ ↦
    Disjoint (Set.range (I_sup j₁)) (Set.range (I_sup j₂))
  /-- Every coordinate in `I_single` lies outside all SPC supports `I_j`. -/
  disjoint_single : ∀ j m, I_sup j m ∉ I_single
  /-- Every global coordinate lies in `I_single` or in some SPC support `I_j`. -/
  cover : ∀ n : ι_glob, n ∈ I_single ∨ ∃ j m, I_sup j m = n
  /-- Global codewords `c ∈ H.checkedBy` restrict to local codewords `c ∘ I_j ∈ C_loc`. -/
  codeword_compat : ∀ j (c : ι_glob → ZMod q), c ∈ H.checkedBy → (c ∘ I_sup j) ∈ C_loc

/-- Partition identity `|J| * |ι_loc| + |I_single| = |ι_glob|` and `|J| ≤ |ι_glob| / |ι_loc|`
for any `SPCDisjointPartition` (line 140 of `affine_spc_decoder.tex`). -/
theorem SPCDisjointPartition.card_mul_add_card_single_eq {q : ℕ} [Fact q.Prime]
    {M_glob ι_glob ι_loc J : Type*} [Fintype ι_glob] [Fintype ι_loc] [Fintype J]
    {H : Matrix M_glob ι_glob (ZMod q)} {C_loc : TauCeti.LinearCode (ZMod q) ι_loc}
    (P : SPCDisjointPartition J H C_loc) :
    Fintype.card J * Fintype.card ι_loc + P.I_single.card = Fintype.card ι_glob := by
  classical
  let e : (J × ι_loc) ⊕ P.I_single → ι_glob :=
    Sum.elim (fun jm ↦ P.I_sup jm.1 jm.2) Subtype.val
  have he_inj : Function.Injective e := by
    rintro (⟨j₁, m₁⟩ | ⟨k₁, hk₁⟩) (⟨j₂, m₂⟩ | ⟨k₂, hk₂⟩) heq
    · dsimp only [e, Sum.elim_inl] at heq
      by_cases hj : j₁ = j₂
      · subst hj
        rw [(P.I_sup j₁).injective heq]
      · exfalso
        exact Set.disjoint_left.mp (P.pairwise_disjoint hj) ⟨m₁, rfl⟩ ⟨m₂, heq.symm⟩
    · dsimp only [e, Sum.elim_inl, Sum.elim_inr] at heq
      exact absurd (heq ▸ hk₂) (P.disjoint_single j₁ m₁)
    · dsimp only [e, Sum.elim_inr, Sum.elim_inl] at heq
      exact absurd (heq.symm ▸ hk₁) (P.disjoint_single j₂ m₂)
    · dsimp only [e, Sum.elim_inr] at heq
      subst heq; rfl
  have he_surj : Function.Surjective e := by
    intro n
    rcases P.cover n with hn | ⟨j, m, rfl⟩
    · exact ⟨Sum.inr ⟨n, hn⟩, rfl⟩
    · exact ⟨Sum.inl (j, m), rfl⟩
  have hbij := Fintype.card_of_bijective ⟨he_inj, he_surj⟩
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe] at hbij
  exact hbij

theorem SPCDisjointPartition.card_le_div {q : ℕ} [Fact q.Prime]
    {M_glob ι_glob ι_loc J : Type*} [Fintype ι_glob] [Fintype ι_loc] [Nonempty ι_loc]
    [Fintype J] {H : Matrix M_glob ι_glob (ZMod q)} {C_loc : TauCeti.LinearCode (ZMod q) ι_loc}
    (P : SPCDisjointPartition J H C_loc) :
    Fintype.card J ≤ Fintype.card ι_glob / Fintype.card ι_loc := by
  have hle : Fintype.card J * Fintype.card ι_loc ≤ Fintype.card ι_glob := by
    linarith [P.card_mul_add_card_single_eq]
  exact (Nat.le_div_iff_mul_le Fintype.card_pos).mpr hle

/-- Measurement outcomes collected during Algorithm 1 (`algo:affine usd decoding`) on a fixed
`SPCDisjointPartition`: affine subspace outcomes `spcOut` (`none` = erasure) on SPC supports and
single-qudit USD outcomes `singleOut` (`none` = erasure) on `P.I_single`. -/
structure AffineDecoderTranscript {q : ℕ} [Fact q.Prime]
    {M_glob ι_glob ι_loc J : Type*} [Fintype ι_glob]
    {H : Matrix M_glob ι_glob (ZMod q)} {C_loc : TauCeti.LinearCode (ZMod q) ι_loc}
    (P : SPCDisjointPartition J H C_loc) where
  /-- Affine filtering outcome on each SPC support `I_j`. -/
  spcOut : J → Option ((V : Submodule (ZMod q) C_loc) × (C_loc ⧸ V))
  /-- Single-qudit USD outcome on each coordinate `k ∈ P.I_single`. -/
  singleOut : P.I_single → Option (ZMod q)

/-- Number of parity-check rows contributed by an SPC measurement outcome (`0` on erasure). -/
def spcOutcomeRowCount {q : ℕ} [Fact q.Prime] {ι_loc : Type*}
    {C_loc : TauCeti.LinearCode (ZMod q) ι_loc} :
    Option ((V : Submodule (ZMod q) C_loc) × (C_loc ⧸ V)) → ℕ
  | none => 0
  | some ⟨V, _⟩ => Module.finrank (ZMod q) C_loc - Module.finrank (ZMod q) V

/-- Number of rows contributed by a single-qudit USD outcome (`0` on erasure, `1` on symbol). -/
def singleOutcomeRowCount {q : ℕ} : Option (ZMod q) → ℕ
  | none => 0
  | some _ => 1

/-- Embedded local matrix rows contributed by one SPC outcome. -/
def spcOutcomeMatrix {q : ℕ} [Fact q.Prime] {ι_loc ι_glob : Type*} [Fintype ι_loc]
    [DecidableEq ι_glob] {C_loc : TauCeti.LinearCode (ZMod q) ι_loc}
    (I_j : ι_loc ↪ ι_glob) :
    (out : Option ((V : Submodule (ZMod q) C_loc) × (C_loc ⧸ V))) →
      Matrix (Fin (spcOutcomeRowCount out)) ι_glob (ZMod q)
  | none => Matrix.of fun r _ ↦ Fin.elim0 r
  | some ⟨V, _⟩ => embedLocalMatrix I_j (subspaceCheckMatrix V)

/-- Syndrome RHS vector contributed by one SPC outcome. -/
def spcOutcomeRHS {q : ℕ} [Fact q.Prime] {ι_loc : Type*} [Fintype ι_loc]
    {C_loc : TauCeti.LinearCode (ZMod q) ι_loc} :
    (out : Option ((V : Submodule (ZMod q) C_loc) × (C_loc ⧸ V))) →
      Fin (spcOutcomeRowCount out) → ZMod q
  | none => Fin.elim0
  | some ⟨V, s⟩ => subspaceSyndrome V s

/-- Unit row `e_k^T` contributed by a conclusive single-qudit USD outcome. -/
def singleOutcomeMatrix {q : ℕ} {ι_glob : Type*} [DecidableEq ι_glob] (k : ι_glob) :
    (out : Option (ZMod q)) → Matrix (Fin (singleOutcomeRowCount out)) ι_glob (ZMod q)
  | none => Matrix.of fun r _ ↦ Fin.elim0 r
  | some _ => Matrix.of fun _ n ↦ if n = k then 1 else 0

/-- RHS entry contributed by one single-qudit USD outcome. -/
def singleOutcomeRHS {q : ℕ} : (out : Option (ZMod q)) → Fin (singleOutcomeRowCount out) → ZMod q
  | none => Fin.elim0
  | some u => fun _ ↦ u

namespace AffineDecoderTranscript

section Consistent

variable {q : ℕ} [Fact q.Prime] {M_glob ι_glob ι_loc J : Type*}
  [Fintype ι_glob] [Finite ι_loc]
  {H : Matrix M_glob ι_glob (ZMod q)} {C_loc : TauCeti.LinearCode (ZMod q) ι_loc}
  {P : SPCDisjointPartition J H C_loc}

/-- Unambiguous consistency of a global codeword `c ∈ H.checkedBy` with all conclusive outcomes in
the Algorithm 1 transcript `T`. -/
def IsConsistentFor (T : AffineDecoderTranscript P) {c : ι_glob → ZMod q}
    (hc : c ∈ H.checkedBy) : Prop :=
  (∀ j V s, T.spcOut j = some ⟨V, s⟩ →
    (⟨c ∘ P.I_sup j, P.codeword_compat j c hc⟩ : C_loc) ∈ affineCoset V s) ∧
  (∀ k u, T.singleOut k = some u → c k.1 = u)

theorem isConsistentFor_def (T : AffineDecoderTranscript P) {c : ι_glob → ZMod q}
    (hc : c ∈ H.checkedBy) :
    T.IsConsistentFor hc =
      ((∀ j V s, T.spcOut j = some ⟨V, s⟩ →
        (⟨c ∘ P.I_sup j, P.codeword_compat j c hc⟩ : C_loc) ∈ affineCoset V s) ∧
      (∀ k u, T.singleOut k = some u → c k.1 = u)) := by rfl

end Consistent

variable {q : ℕ} [Fact q.Prime] {M_glob ι_glob ι_loc J : Type*}
  [Fintype ι_glob] [DecidableEq ι_glob] [Fintype ι_loc]
  {H : Matrix M_glob ι_glob (ZMod q)} {C_loc : TauCeti.LinearCode (ZMod q) ι_loc}
  {P : SPCDisjointPartition J H C_loc}

/-- Global updated parity-check matrix `H_update` assembled by Algorithm 1 from `H`, the embedded
conclusive SPC subspace matrices `(H_V)^{I_j}`, and the single-qudit unit rows `e_k^T`. -/
def updatedCheckMatrix (T : AffineDecoderTranscript P) :
    Matrix (M_glob ⊕
      (((j : J) × Fin (spcOutcomeRowCount (T.spcOut j))) ⊕
        ((k : P.I_single) × Fin (singleOutcomeRowCount (T.singleOut k)))))
      ι_glob (ZMod q) :=
  Matrix.fromRows H
    (Matrix.fromRows
      (Matrix.of fun ⟨j, r⟩ n ↦ spcOutcomeMatrix (P.I_sup j) (T.spcOut j) r n)
      (Matrix.of fun ⟨k, r⟩ n ↦ singleOutcomeMatrix k.1 (T.singleOut k) r n))

/-- Global updated RHS vector `b` assembled by Algorithm 1 from `0`, `subspaceSyndrome V s`, and
conclusive single-qudit outcomes `u`. -/
def updatedRHS (T : AffineDecoderTranscript P) :
    M_glob ⊕
      (((j : J) × Fin (spcOutcomeRowCount (T.spcOut j))) ⊕
        ((k : P.I_single) × Fin (singleOutcomeRowCount (T.singleOut k)))) → ZMod q :=
  Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun ⟨j, r⟩ ↦ spcOutcomeRHS (T.spcOut j) r)
      (fun ⟨k, r⟩ ↦ singleOutcomeRHS (T.singleOut k) r))

/-- Exact soundness characterization of Algorithm 1's global linear system: `H_update *ᵥ x = b`
holds if and only if `x ∈ H.checkedBy` and `x` is consistent with every conclusive SPC and
single-qudit measurement outcome in `T`. -/
theorem updatedCheckMatrix_mulVec_eq_updatedRHS_iff (T : AffineDecoderTranscript P)
    (x : ι_glob → ZMod q) :
    T.updatedCheckMatrix *ᵥ x = T.updatedRHS ↔
      ∃ hc : x ∈ H.checkedBy, T.IsConsistentFor hc := by
  rw [updatedCheckMatrix, updatedRHS, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec]
  constructor
  · intro heq
    have htop : H *ᵥ x = 0 := by
      ext r; exact congrFun heq (Sum.inl r)
    have hx : x ∈ H.checkedBy := Matrix.mem_checkedBy_iff.mpr htop
    refine ⟨hx, fun j V s hj ↦ ?_, fun k u hk ↦ ?_⟩
    · rw [← subspaceCheckMatrix_mulVec_eq_subspaceSyndrome_iff]
      ext r
      have hrow := congrFun heq (Sum.inr (Sum.inl ⟨j, by rw [hj]; exact r⟩))
      simp only [Sum.elim_inr, Sum.elim_inl, mulVec, dotProduct, Matrix.of_apply] at hrow
      have hrow' : (spcOutcomeMatrix (P.I_sup j) (T.spcOut j) *ᵥ x) (by rw [hj]; exact r) =
          spcOutcomeRHS (T.spcOut j) (by rw [hj]; exact r) := hrow
      have hcast : ∀ out (hout : out = some ⟨V, s⟩),
          (spcOutcomeMatrix (P.I_sup j) out *ᵥ x) (by rw [hout]; exact r) =
            spcOutcomeRHS out (by rw [hout]; exact r) →
          (embedLocalMatrix (P.I_sup j) (subspaceCheckMatrix V) *ᵥ x) r =
            subspaceSyndrome V s r := by
        rintro _ rfl h; exact h
      have hloc := hcast (T.spcOut j) hj hrow'
      rwa [embedLocalMatrix_mulVec] at hloc
    · have hrow := congrFun heq
        (Sum.inr (Sum.inr ⟨k, ⟨0, by simp [hk, singleOutcomeRowCount]⟩⟩))
      simp only [Sum.elim_inr, mulVec, dotProduct, Matrix.of_apply] at hrow
      have hcast : ∀ out (hout : out = some u) (r' : Fin (singleOutcomeRowCount out)),
          (∑ n : ι_glob, singleOutcomeMatrix k.1 out r' n * x n) =
            singleOutcomeRHS out r' → x k.1 = u := by
        rintro _ rfl r' h
        simpa [singleOutcomeMatrix, singleOutcomeRHS] using h
      exact hcast (T.singleOut k) hk ⟨0, by simp [hk, singleOutcomeRowCount]⟩ hrow
  · rintro ⟨hx, hspc, hsingle⟩
    ext (r | ⟨j, r⟩ | ⟨k, r⟩)
    · simp [Matrix.mem_checkedBy_iff.mp hx]
    · simp only [Sum.elim_inr, Sum.elim_inl, mulVec, dotProduct, Matrix.of_apply]
      suffices hgen : ∀ out (hout : T.spcOut j = out) (r' : Fin (spcOutcomeRowCount out)),
          (∑ n : ι_glob, spcOutcomeMatrix (P.I_sup j) out r' n * x n) =
            spcOutcomeRHS out r' from
        hgen (T.spcOut j) rfl r
      rintro (_ | ⟨V, s⟩) hj r'
      · exact Fin.elim0 r'
      · change (embedLocalMatrix (P.I_sup j) (subspaceCheckMatrix V) *ᵥ x) r' =
            subspaceSyndrome V s r'
        rw [embedLocalMatrix_mulVec]
        exact congrFun ((subspaceCheckMatrix_mulVec_eq_subspaceSyndrome_iff V s
          ⟨x ∘ P.I_sup j, P.codeword_compat j x hx⟩).mpr (hspc j V s hj)) r'
    · simp only [Sum.elim_inr, mulVec, dotProduct, Matrix.of_apply]
      suffices hgen : ∀ out (hout : T.singleOut k = out)
          (r' : Fin (singleOutcomeRowCount out)),
          (∑ n : ι_glob, singleOutcomeMatrix k.1 out r' n * x n) =
            singleOutcomeRHS out r' from
        hgen (T.singleOut k) rfl r
      rintro (_ | u) hk r'
      · exact Fin.elim0 r'
      · simp [singleOutcomeMatrix, singleOutcomeRHS, hsingle k u hk]

/-- Soundness of Algorithm 1: any codeword `c ∈ H.checkedBy` consistent with all conclusive
measurement outcomes satisfies the global updated linear system `H_update *ᵥ c = b`. -/
theorem updatedCheckMatrix_mulVec_eq_updatedRHS (T : AffineDecoderTranscript P)
    {c : ι_glob → ZMod q} (hc : c ∈ H.checkedBy) (hcons : T.IsConsistentFor hc) :
    T.updatedCheckMatrix *ᵥ c = T.updatedRHS :=
  (T.updatedCheckMatrix_mulVec_eq_updatedRHS_iff c).mpr ⟨hc, hcons⟩

/-- Gaussian-elimination recovery soundness: if `H_update` has trivial kernel (full column rank),
then any solution `x` to `H_update *ᵥ x = b` equals the true transmitted codeword `c`. -/
theorem eq_of_updatedCheckMatrix_ker_eq_bot (T : AffineDecoderTranscript P)
    (hker : LinearMap.ker T.updatedCheckMatrix.mulVecLin = ⊥)
    {c x : ι_glob → ZMod q} (hc : c ∈ H.checkedBy) (hcons : T.IsConsistentFor hc)
    (hx : T.updatedCheckMatrix *ᵥ x = T.updatedRHS) :
    x = c := by
  have hdiff : T.updatedCheckMatrix.mulVecLin (x - c) = 0 := by
    change T.updatedCheckMatrix *ᵥ (x - c) = 0
    rw [Matrix.mulVec_sub, hx, T.updatedCheckMatrix_mulVec_eq_updatedRHS hc hcons, sub_self]
  exact sub_eq_zero.mp
    ((Submodule.mem_bot (R := ZMod q)).mp (hker ▸ LinearMap.mem_ker.mpr hdiff))

/-- Unique-solution soundness: when `ker H_update = ⊥`, the true codeword `c` is the unique
solution to `H_update *ᵥ x = b`. -/
theorem existsUnique_of_updatedCheckMatrix_ker_eq_bot (T : AffineDecoderTranscript P)
    (hker : LinearMap.ker T.updatedCheckMatrix.mulVecLin = ⊥)
    {c : ι_glob → ZMod q} (hc : c ∈ H.checkedBy) (hcons : T.IsConsistentFor hc) :
    ∃! x : ι_glob → ZMod q, T.updatedCheckMatrix *ᵥ x = T.updatedRHS :=
  ⟨c, T.updatedCheckMatrix_mulVec_eq_updatedRHS hc hcons,
    fun _ hx ↦ T.eq_of_updatedCheckMatrix_ker_eq_bot hker hc hcons hx⟩

end AffineDecoderTranscript

end Algorithm1Decoder

/-! ### Non-vacuity and concrete Algorithm 1 recovery witness -/

section Witness

/-- Joint non-vacuity witness connecting Parts 1–4 on a genuine binary `(q = 2)` code on `Fin 4`:
1. The i.i.d. PSC with `α = 3/4` and `S = {0}` on `Fin 3` yields positive Gram eigenvalues for
   `singleParityCheckCode (ZMod 2) (Fin 3)` and binary correlation `1/2` at weight `1`.
2. A global parity-check matrix `H` on `Fin 4` admits a nontrivial `SPCDisjointPartition` into one
   degree-`3` SPC block (`Fin 3`) plus one single-qubit coordinate `{3}`, with a transcript whose
   `updatedCheckMatrix` has trivial kernel and uniquely recovers the nonzero codeword
   `![1, 0, 1, 1]`. -/
theorem exists_spcDecoder_nonvacuity_witness :
    let α : ℝ := 3 / 4
    let S : Finset (ZMod 2) := {0}
    let C3 := TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)
    (∑ x : Fin 3 → ZMod 2, ‖iidSeedState (Fin 3) α S x‖ ^ 2 = 1) ∧
    (∀ χ : AddChar C3 ℂ, 0 < gramEigenvalue C3 (iidSeedState (Fin 3) α S) χ) ∧
    (gramCorr (iidSeedState (Fin 3) α S) ![1, 0, 0] = (1 / 2 : ℂ)) ∧
    (∃ (H : Matrix (Fin 2) (Fin 4) (ZMod 2)) (P : SPCDisjointPartition Unit H C3)
        (T : AffineDecoderTranscript P) (c : Fin 4 → ZMod 2) (hc : c ∈ H.checkedBy),
        c ≠ 0 ∧ T.IsConsistentFor hc ∧
          LinearMap.ker T.updatedCheckMatrix.mulVecLin = ⊥ ∧
          (∀ x : Fin 4 → ZMod 2, T.updatedCheckMatrix *ᵥ x = T.updatedRHS ↔ x = c)) := by
  let α : ℝ := 3 / 4
  let S : Finset (ZMod 2) := {0}
  let C3 := TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)
  have hα0 : (0 : ℝ) < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hSne : S.Nonempty := Finset.singleton_nonempty 0
  have hSuniv : S ≠ Finset.univ := by decide
  have hnorm := sum_norm_sq_iidSeedState_eq_one (Fin 3) hα0.le hα1.le hSne hSuniv
  have hκ := gramEigenvalue_iidSeedState_pos C3 hα0 hα1 hSne hSuniv
  have hcorr : gramCorr (iidSeedState (Fin 3) α S) ![1, 0, 0] = (1 / 2 : ℂ) := by
    rw [gramCorr_iidSeedState_binary hα0.le hα1.le]
    have hcard : (Finset.univ.filter fun i : Fin 3 ↦ (![1, 0, 0] : Fin 3 → ZMod 2) i ≠ 0).card =
        1 := by decide
    rw [hcard, pow_one]
    norm_num [α]
  let H : Matrix (Fin 2) (Fin 4) (ZMod 2) := ![![1, 1, 1, 0], ![0, 0, 1, 1]]
  let I0 : Fin 3 ↪ Fin 4 := ⟨Fin.castSucc, Fin.castSucc_injective 3⟩
  let P : SPCDisjointPartition Unit H C3 :=
    { I_sup := fun _ : Unit ↦ I0
      I_single := {3}
      pairwise_disjoint := fun j₁ j₂ h ↦ absurd (Subsingleton.elim j₁ j₂) h
      disjoint_single := fun _ m hm ↦ by
        simp only [I0, Function.Embedding.coeFn_mk, Finset.mem_singleton] at hm
        have hlt : (m : ℕ) < 3 := m.isLt
        have heq : (m : ℕ) = 3 := by simpa using congrArg Fin.val hm
        omega
      cover := fun n ↦ by
        fin_cases n
        · exact Or.inr ⟨(), 0, rfl⟩
        · exact Or.inr ⟨(), 1, rfl⟩
        · exact Or.inr ⟨(), 2, rfl⟩
        · exact Or.inl (by simp)
      codeword_compat := fun _ c hc ↦ by
        rw [Matrix.mem_checkedBy_iff] at hc
        have hrow0 := congrFun hc 0
        simp only [mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_four, H,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hrow0
        rw [TauCeti.mem_singleParityCheckCode, Fin.sum_univ_three]
        simpa [I0, add_assoc] using hrow0 }
  let c : Fin 4 → ZMod 2 := ![1, 0, 1, 1]
  have hc : c ∈ H.checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext r; fin_cases r <;> decide
  have hc0 : c ≠ 0 := by decide
  let s0 : C3 ⧸ (⊥ : Submodule (ZMod 2) C3) :=
    Submodule.Quotient.mk ⟨c ∘ I0, P.codeword_compat () c hc⟩
  let T : AffineDecoderTranscript P :=
    { spcOut := fun _ ↦ some ⟨⊥, s0⟩
      singleOut := fun _ ↦ some 1 }
  have hcons : T.IsConsistentFor hc := ⟨fun () V s h ↦ by
      simp only [T, Option.some.injEq, Sigma.mk.injEq] at h
      rcases h with ⟨rfl, hs⟩
      have hss : s0 = s := eq_of_heq hs
      subst hss
      simp [s0, affineCoset_bot_mk, P],
    fun k u h ↦ by
      simp only [T, Option.some.injEq] at h
      subst h
      have hk3 : k.1 = 3 := Finset.mem_singleton.mp k.2
      simp [hk3, c]⟩
  have hker : LinearMap.ker T.updatedCheckMatrix.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hmul : T.updatedCheckMatrix *ᵥ x = 0 := hx
    have hx_mem : x ∈ H.checkedBy := Matrix.mem_checkedBy_iff.mpr <| by
      ext r; simpa [AffineDecoderTranscript.updatedCheckMatrix] using congrFun hmul (Sum.inl r)
    have hrow_spc : ∀ r, (subspaceCheckMatrix (⊥ : Submodule (ZMod 2) C3) *ᵥ (x ∘ I0)) r = 0 :=
      fun r ↦ by
        have h1 := congrFun hmul (Sum.inr (Sum.inl ⟨(), r⟩))
        simp only [AffineDecoderTranscript.updatedCheckMatrix, mulVec, dotProduct,
          spcOutcomeMatrix, T, P, Pi.zero_apply] at h1
        rw [← embedLocalMatrix_mulVec I0]
        exact h1
    have hx_sub : (⟨x ∘ I0, P.codeword_compat () x hx_mem⟩ : C3) ∈ (⊥ : Submodule (ZMod 2) C3) :=
      (subspaceCheckMatrix_mulVec_eq_zero_iff (⊥ : Submodule (ZMod 2) C3) _).mp (funext hrow_spc)
    have hx_I0 : x ∘ I0 = 0 :=
      congrArg Subtype.val ((Submodule.mem_bot (R := ZMod 2)).mp hx_sub)
    have hx_3 : x 3 = 0 := by
      have h1 := congrFun hmul
        (Sum.inr (Sum.inr ⟨⟨3, by simp [P]⟩, ⟨0, by simp [T, singleOutcomeRowCount]⟩⟩))
      simpa [AffineDecoderTranscript.updatedCheckMatrix, singleOutcomeMatrix, T, mulVec,
        dotProduct] using h1
    ext i
    fin_cases i
    · exact congrFun hx_I0 0
    · exact congrFun hx_I0 1
    · exact congrFun hx_I0 2
    · exact hx_3
  refine ⟨hnorm, hκ, hcorr, H, P, T, c, hc, hc0, hcons, hker, fun x ↦ ⟨fun hx ↦
    T.eq_of_updatedCheckMatrix_ker_eq_bot hker hc hcons hx,
    fun hx ↦ hx ▸ T.updatedCheckMatrix_mulVec_eq_updatedRHS hc hcons⟩⟩

end Witness

end

end Papers.arxiv_2606_07852
