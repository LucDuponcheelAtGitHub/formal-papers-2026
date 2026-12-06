module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Mendoza-Smith, "Expander Sparse
   Autoencoders: Parameter-Efficient Dictionaries for Mechanistic Interpretability",
   arXiv:2607.01799 (v1), https://arxiv.org/abs/2607.01799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_01799.CollisionBounds
public import Papers.arxiv_2607_01799.DecoderGeometry
public import Papers.arxiv_2607_01799.OMPTheory
public import Papers.arxiv_2607_01799.Identifiability
public import Papers.arxiv_2607_01799.CoherenceOMP

/-!
# Concrete Overcomplete Witnesses and Non-Tautology Controls (`arXiv:2607.01799v1`)

This module constructs explicit intended-domain non-vacuity and anti-tautology witnesses for
`arXiv:2607.01799v1`:

1. **Concrete strictly overcomplete $4 \times 6$ Expander SAE dictionary**: `overcompleteMask4x6`
   ($m = 4 < 6 = n$, degree $d = 2$), `overcompleteDecoder4x6`, and tied `SparseAutoencoder`
   instance `overcompleteSAE4x6`, proving `isLeftRegularMask_overcompleteMask4x6`,
   `isExpanderMask_overcompleteMask4x6` (`(2, 1/4, 2)`-expansion),
   `isExpanderDecoder_overcompleteDecoder4x6`, and `decoderFlatness_overcompleteDecoder4x6`
   ($\beta = 1$).
2. **Joint hypothesis witnesses for Theorem 3.1, Corollaries 3.2, I.3, I.4, and I.5**:
   `overcompleteDecoder4x6_identifiability_witness` (including canonical `Matrix.spark` and
   `Matrix.sparkNat` bounds and `overcompleteSAE4x6` wiring), `overcompleteDecoder4x6_omp_witness`
   (cumulative-coherence certificate and exact $1$-step OMP recovery on `overcompleteSAE4x6`), and
   `overcompleteDecoder4x6_stability_witness`.
3. **Anti-tautology controls**:
   - `topK_one_signed_neg_witness`: signed `topK 1 ![-1, -2]` selects index `0` (largest signed
     value `-1 < 0`) rather than index `1` (largest magnitude `|-2| = 2`).
   - `clusteredControlMask4x6_not_isExpanderMask`: on the identical `(Fin 4, Fin 6, d = 2)`
     geometry, a disjoint $2$-block clustered mask is left $2$-regular yet fails
     $(2, 1/4, 2)$-expansion, matching Appendix C.1.

## Main declarations

- `Papers.arxiv_2607_01799.overcompleteMask4x6Entry`,
  `Papers.arxiv_2607_01799.overcompleteMask4x6`,
  `Papers.arxiv_2607_01799.overcompleteDecoder4x6`,
  `Papers.arxiv_2607_01799.overcompleteSAE4x6`
- `Papers.arxiv_2607_01799.isExpanderMask_overcompleteMask4x6`,
  `Papers.arxiv_2607_01799.isExpanderDecoder_overcompleteDecoder4x6`,
  `Papers.arxiv_2607_01799.decoderFlatness_overcompleteDecoder4x6`
- `Papers.arxiv_2607_01799.overcompleteDecoder4x6_identifiability_witness`,
  `Papers.arxiv_2607_01799.overcompleteDecoder4x6_omp_witness`,
  `Papers.arxiv_2607_01799.overcompleteDecoder4x6_stability_witness`
- `Papers.arxiv_2607_01799.topK_one_signed_neg_witness`,
  `Papers.arxiv_2607_01799.clusteredControlMask4x6_not_isExpanderMask`

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.01799v1`):
- Section 3 (`\label{eq:esae}`, line 330): `overcompleteSAE4x6`,
  `overcompleteDecoder4x6_identifiability_witness`, `overcompleteDecoder4x6_omp_witness`,
  `topK_one_signed_neg_witness`.
- Appendix C.1: `clusteredControlMask4x6_not_isExpanderMask`.
- Appendix I.4: `overcompleteDecoder4x6_identifiability_witness`,
  `overcompleteDecoder4x6_omp_witness`, `overcompleteDecoder4x6_stability_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01799

open scoped NNReal Matrix

/-! ### 1. Strictly overcomplete $4 \times 6$ Expander SAE dictionary -/

section OvercompleteWitness

/-- Boolean adjacency table of the $4 \times 6$ left $2$-regular mask whose $6$ columns correspond
to the $\binom{4}{2} = 6$ distinct $2$-element subsets of $\mathrm{Fin}\,4$: $\{0,1\}$, $\{0,2\}$,
$\{0,3\}$, $\{1,2\}$, $\{1,3\}$, and $\{2,3\}$. -/
def overcompleteMask4x6Entry (i : Fin 4) (j : Fin 6) : Bool :=
  match i.1, j.1 with
  | 0, 0 | 1, 0 => true
  | 0, 1 | 2, 1 => true
  | 0, 2 | 3, 2 => true
  | 1, 3 | 2, 3 => true
  | 1, 4 | 3, 4 => true
  | 2, 5 | 3, 5 => true
  | _, _ => false

/-- Concrete strictly overcomplete ($m = 4 < 6 = n$) binary mask $M \in \{0, 1\}^{4 \times 6}$
whose $6$ columns have $1$s on the $6$ distinct $2$-element subsets of $\mathrm{Fin}\,4$. -/
def overcompleteMask4x6 : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if overcompleteMask4x6Entry i j then 1 else 0

@[simp, grind =]
lemma overcompleteMask4x6_apply (i : Fin 4) (j : Fin 6) :
    overcompleteMask4x6 i j = if overcompleteMask4x6Entry i j then 1 else 0 := by rfl

/-- Concrete balanced unit-column decoder $W = \frac{1}{\sqrt{2}} M \in \mathbb{R}^{4 \times 6}$
supported on `overcompleteMask4x6`. -/
noncomputable def overcompleteDecoder4x6 : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ (Real.sqrt 2)⁻¹ * overcompleteMask4x6 i j

@[simp, grind =]
lemma overcompleteDecoder4x6_apply (i : Fin 4) (j : Fin 6) :
    overcompleteDecoder4x6 i j = (Real.sqrt 2)⁻¹ * overcompleteMask4x6 i j := by rfl

/-- Tied-weight `SparseAutoencoder` instance for the $4 \times 6$ expander dictionary built via
`expanderSAE` from `V = M = overcompleteMask4x6`. -/
noncomputable def overcompleteSAE4x6 (b_enc : Fin 6 → ℝ) (b_dec : Fin 4 → ℝ) :
    SparseAutoencoder (Fin 4) (Fin 6) :=
  expanderSAE overcompleteMask4x6 overcompleteMask4x6 b_enc b_dec

private lemma colNeighbors_overcompleteMask4x6 (j : Fin 6) :
    colNeighbors overcompleteMask4x6 j =
      Finset.univ.filter fun i : Fin 4 ↦ overcompleteMask4x6Entry i j = true := by
  ext i
  simp

private lemma neighborhood_overcompleteMask4x6 (S : Finset (Fin 6)) :
    neighborhood overcompleteMask4x6 S =
      Finset.univ.filter fun i : Fin 4 ↦ ∃ j ∈ S, overcompleteMask4x6Entry i j = true := by
  ext i
  simp

/-- The $4 \times 6$ mask `overcompleteMask4x6` is left $2$-regular. -/
theorem isLeftRegularMask_overcompleteMask4x6 :
    IsLeftRegularMask 2 overcompleteMask4x6 := by
  refine isLeftRegularMask_iff.mpr ⟨isBinaryMask_iff.mpr fun i j ↦ ?_, fun j ↦ ?_⟩
  · simp only [overcompleteMask4x6_apply]
    split_ifs <;> simp
  · rw [colNeighbors_overcompleteMask4x6]
    revert j
    decide

private lemma overcompleteMask4x6_nat_expansion :
    ∀ S : Finset (Fin 6), S.card ≤ 2 →
      3 * S.card ≤
        2 * (Finset.univ.filter fun i : Fin 4 ↦
          ∃ j ∈ S, overcompleteMask4x6Entry i j = true).card := by
  decide

/-- The $4 \times 6$ strictly overcomplete mask `overcompleteMask4x6` is a $(2, 1/4, 2)$-expander.
-/
theorem isExpanderMask_overcompleteMask4x6 :
    IsExpanderMask 2 (1 / 4) 2 overcompleteMask4x6 := by
  refine isExpanderMask_iff.mpr ⟨isLeftRegularMask_overcompleteMask4x6, fun S hS ↦ ?_⟩
  rw [neighborhood_overcompleteMask4x6]
  have hnat : (3 * S.card : ℝ) ≤
      (2 * (Finset.univ.filter fun i : Fin 4 ↦
        ∃ j ∈ S, overcompleteMask4x6Entry i j = true).card : ℝ) := by
    exact_mod_cast overcompleteMask4x6_nat_expansion S hS
  linarith

/-- Each masked column of `Matrix.hadamard overcompleteMask4x6 overcompleteMask4x6` has $\ell_2$
norm equal to $\sqrt{2} \ne 0$. -/
theorem colNorms_overcompleteMask4x6 (j : Fin 6) :
    colNorms overcompleteMask4x6 overcompleteMask4x6 j = Real.sqrt 2 := by
  have hcol : (Matrix.hadamard overcompleteMask4x6 overcompleteMask4x6).col j =
      overcompleteMask4x6.col j := by
    ext i
    simp only [Matrix.col_apply, Matrix.hadamard_apply, ← sq]
    exact isLeftRegularMask_overcompleteMask4x6.isBinaryMask.sq_eq_self i j
  have hsq : Matrix.vecL2NormSq (overcompleteMask4x6.col j) = 2 := by
    simpa using isLeftRegularMask_overcompleteMask4x6.vecL2NormSq_col j
  rw [colNorms_apply, hcol, Matrix.vecL2Norm_def, hsq]

/-- The decoder matrix of `overcompleteSAE4x6 b_enc b_dec` equals `overcompleteDecoder4x6`. -/
theorem overcompleteSAE4x6_decWeight (b_enc : Fin 6 → ℝ) (b_dec : Fin 4 → ℝ) :
    (overcompleteSAE4x6 b_enc b_dec).decWeight = overcompleteDecoder4x6 := by
  ext i j
  rw [overcompleteSAE4x6, expanderSAE_decWeight, expanderDecoder_apply,
    overcompleteDecoder4x6_apply]
  have hsq : overcompleteMask4x6 i j * overcompleteMask4x6 i j = overcompleteMask4x6 i j := by
    rw [← sq]
    exact isLeftRegularMask_overcompleteMask4x6.isBinaryMask.sq_eq_self i j
  have hnorm :
      Matrix.vecL2Norm ((Matrix.hadamard overcompleteMask4x6 overcompleteMask4x6).col j) =
      Real.sqrt 2 := by
    simpa [colNorms_apply] using colNorms_overcompleteMask4x6 j
  rw [hnorm, hsq, mul_comm]

/-- The balanced $4 \times 6$ decoder `overcompleteDecoder4x6` is an Expander SAE decoder supported
on `overcompleteMask4x6` with degree $d = 2$. -/
theorem isExpanderDecoder_overcompleteDecoder4x6 :
    IsExpanderDecoder 2 overcompleteMask4x6 overcompleteDecoder4x6 := by
  rw [← overcompleteSAE4x6_decWeight 0 0, overcompleteSAE4x6]
  refine isExpanderDecoder_expanderSAE isLeftRegularMask_overcompleteMask4x6 (fun j ↦ ?_) 0 0
  rw [colNorms_overcompleteMask4x6 j]
  exact (Real.sqrt_pos.mpr two_pos).ne'

/-- The balanced $4 \times 6$ decoder `overcompleteDecoder4x6` achieves minimal column flatness
$\beta(W) = 1$. -/
theorem decoderFlatness_overcompleteDecoder4x6 :
    decoderFlatness 2 overcompleteMask4x6 overcompleteDecoder4x6 = 1 := by
  apply le_antisymm
  · classical
    rw [decoderFlatness_def]
    have hsqrt_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr two_pos
    have hsup_nn : (Finset.univ.filter fun p : Fin 4 × Fin 6 ↦
        overcompleteMask4x6 p.1 p.2 = 1).sup
        (fun p ↦ (⟨|overcompleteDecoder4x6 p.1 p.2|, abs_nonneg _⟩ : ℝ≥0)) ≤
        ⟨(Real.sqrt (2 : ℝ))⁻¹, inv_nonneg.mpr hsqrt_pos.le⟩ := by
      refine Finset.sup_le fun p hp ↦ ?_
      change |overcompleteDecoder4x6 p.1 p.2| ≤ (Real.sqrt (2 : ℝ))⁻¹
      have hM : overcompleteMask4x6 p.1 p.2 = 1 := (Finset.mem_filter.mp hp).2
      simp only [overcompleteDecoder4x6_apply, hM, mul_one, abs_inv, abs_of_pos hsqrt_pos, le_rfl]
    have hsup : (((Finset.univ.filter fun p : Fin 4 × Fin 6 ↦
        overcompleteMask4x6 p.1 p.2 = 1).sup
        fun p ↦ (⟨|overcompleteDecoder4x6 p.1 p.2|, abs_nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ) ≤
        (Real.sqrt (2 : ℝ))⁻¹ := hsup_nn
    calc Real.sqrt ((2 : ℕ) : ℝ) *
          (((Finset.univ.filter fun p : Fin 4 × Fin 6 ↦
            overcompleteMask4x6 p.1 p.2 = 1).sup
            fun p ↦ (⟨|overcompleteDecoder4x6 p.1 p.2|, abs_nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ)
      _ ≤ Real.sqrt (2 : ℝ) * (Real.sqrt (2 : ℝ))⁻¹ := by
          simpa using mul_le_mul_of_nonneg_left hsup hsqrt_pos.le
      _ = 1 := mul_inv_cancel₀ hsqrt_pos.ne'
  · exact isExpanderDecoder_overcompleteDecoder4x6.one_le_decoderFlatness

end OvercompleteWitness

/-! ### 2. Joint intended-domain witnesses for Theorem 3.1, OMP, spark, and stability -/

section JointWitnesses

/-- Joint intended-domain witness for Expander SAE identifiability, ideal $\ell_0$ recovery, and
canonical spark on the strictly overcomplete $4 \times 6$ ($m = 4 < 6 = n$) dictionary
`(overcompleteMask4x6, overcompleteDecoder4x6)` and tied SAE `overcompleteSAE4x6` with $d = 2$,
$k = 1$, $\varepsilon = 1/4$, and $\beta = 1$. -/
theorem overcompleteDecoder4x6_identifiability_witness :
    Fintype.card (Fin 4) < Fintype.card (Fin 6) ∧
      IsExpanderDecoder 2 overcompleteMask4x6 overcompleteDecoder4x6 ∧
      IsExpanderMask (2 * 1) (1 / 4) 2 overcompleteMask4x6 ∧
      2 * (decoderFlatness 2 overcompleteMask4x6 overcompleteDecoder4x6) ^ 2 * (1 / 4) < 1 ∧
      ((2 * 1 : ℕ) : ℕ∞) < overcompleteDecoder4x6.spark ∧
      2 * 1 < overcompleteDecoder4x6.sparkNat ∧
      (∀ (b_enc : Fin 6 → ℝ) (b_dec : Fin 4 → ℝ) {x_star z : Fin 6 → ℝ},
        Matrix.IsSparseVec 1 x_star → Matrix.IsSparseVec 1 z →
          (overcompleteSAE4x6 b_enc b_dec).decode z =
            (overcompleteSAE4x6 b_enc b_dec).decode x_star → z = x_star) ∧
      ∀ (b_dec : Fin 4 → ℝ) {x_star z : Fin 6 → ℝ},
        Matrix.IsSparseVec 1 x_star →
          (IsSparseDecoderMinimizer overcompleteDecoder4x6 b_dec
            (b_dec + overcompleteDecoder4x6 *ᵥ x_star) 1 z ↔ z = x_star) := by
  have hmn : Fintype.card (Fin 4) < Fintype.card (Fin 6) := by decide
  have hW := isExpanderDecoder_overcompleteDecoder4x6
  have hM := isExpanderMask_overcompleteMask4x6
  have hβ : 2 * (decoderFlatness 2 overcompleteMask4x6 overcompleteDecoder4x6) ^ 2 * (1 / 4) < 1 :=
    by rw [decoderFlatness_overcompleteDecoder4x6]; norm_num
  refine ⟨hmn, hW, hM, hβ, two_mul_lt_spark hW hM hβ, two_mul_lt_sparkNat hW hM hβ hmn, ?_, ?_⟩
  · intro b_enc b_dec x_star z hx hz hrec
    rw [SparseAutoencoder.decode_def, SparseAutoencoder.decode_def, overcompleteSAE4x6_decWeight,
      overcompleteSAE4x6, expanderSAE_decBias, add_comm _ b_dec, add_comm _ b_dec] at hrec
    exact expander_sae_identifiability hW hM hβ b_dec hx hz hrec
  · intro b_dec x_star z hx
    exact expander_sae_unique_sparse_decoder hW hM hβ b_dec hx

/-- Joint intended-domain witness for cumulative coherence and exact $1$-step OMP recovery on
the strictly overcomplete $4 \times 6$ dictionary `overcompleteDecoder4x6` and `overcompleteSAE4x6`.
-/
theorem overcompleteDecoder4x6_omp_witness :
    IsExpanderDecoder 2 overcompleteMask4x6 overcompleteDecoder4x6 ∧
      IsExpanderMask (1 + 1) (1 / 4) 2 overcompleteMask4x6 ∧
      (decoderFlatness 2 overcompleteMask4x6 overcompleteDecoder4x6) ^ 2 * (1 / 4) *
        (2 * (1 : ℝ) + 1) < 1 ∧
      cumulativeCoherence 1 overcompleteDecoder4x6 +
        cumulativeCoherence 0 overcompleteDecoder4x6 < 1 ∧
      ∀ (b_enc : Fin 6 → ℝ) (b_dec : Fin 4 → ℝ) (x_star : Fin 6 → ℝ),
        (Matrix.sparseSupport x_star).card = 1 →
        ∀ S : ℕ → Finset (Fin 6),
          IsOMPTrace (overcompleteSAE4x6 b_enc b_dec).decWeight
            ((overcompleteSAE4x6 b_enc b_dec).decode x_star)
            (overcompleteSAE4x6 b_enc b_dec).decBias 1 S →
          S 1 = Matrix.sparseSupport x_star ∧
            ompResidual (overcompleteSAE4x6 b_enc b_dec).decWeight
              ((overcompleteSAE4x6 b_enc b_dec).decode x_star)
              (overcompleteSAE4x6 b_enc b_dec).decBias (S 1) = 0 := by
  have hW := isExpanderDecoder_overcompleteDecoder4x6
  have hM := isExpanderMask_overcompleteMask4x6
  have hcond : (decoderFlatness 2 overcompleteMask4x6 overcompleteDecoder4x6) ^ 2 * (1 / 4) *
      (2 * ((1 : ℕ) : ℝ) + 1) < 1 := by
    rw [decoderFlatness_overcompleteDecoder4x6]
    norm_num
  refine ⟨hW, hM, by simpa using hcond,
    cumulativeCoherence_add_lt_one_of_isExpanderMask hW hM hcond, ?_⟩
  intro b_enc b_dec x_star hx S htrace
  rw [overcompleteSAE4x6_decWeight, SparseAutoencoder.decode_def, overcompleteSAE4x6_decWeight,
    overcompleteSAE4x6, expanderSAE_decBias, add_comm _ b_dec] at htrace ⊢
  exact expander_sae_omp_recovery_in_k_steps hW hM hcond b_dec hx htrace

/-- Intended-domain witness for Corollary I.5 $\ell_1$ stability on `overcompleteDecoder4x6`
with explicit positive constant $c = \sqrt{2} / 2 > 0$. -/
theorem overcompleteDecoder4x6_stability_witness (η : ℝ) {x_star z : Fin 6 → ℝ}
    (hx : Matrix.IsSparseVec 1 x_star) (hz : Matrix.IsSparseVec 1 z)
    (hres : Matrix.vecL1Norm (overcompleteDecoder4x6 *ᵥ z - overcompleteDecoder4x6 *ᵥ x_star) ≤
      η) :
    Matrix.vecL1Norm (z - x_star) ≤ η / (Real.sqrt 2 / 2) := by
  have hβ : 2 * (decoderFlatness 2 overcompleteMask4x6 overcompleteDecoder4x6) ^ 2 * (1 / 4) < 1 :=
    by rw [decoderFlatness_overcompleteDecoder4x6]; norm_num
  have hst := l1_sub_le_of_l1_mulVec_sub_le isExpanderDecoder_overcompleteDecoder4x6
    isExpanderMask_overcompleteMask4x6 hβ hx hz hres
  have hc : Real.sqrt ((2 : ℕ) : ℝ) *
      (1 / decoderFlatness 2 overcompleteMask4x6 overcompleteDecoder4x6 -
        2 * decoderFlatness 2 overcompleteMask4x6 overcompleteDecoder4x6 * (1 / 4)) =
      Real.sqrt 2 / 2 := by
    rw [decoderFlatness_overcompleteDecoder4x6]
    push_cast
    ring
  rwa [hc] at hst

end JointWitnesses

/-! ### 3. Concrete anti-tautology controls: signed $\mathrm{TopK}_k$ and clustered masks -/

section AntiTautologyControls

/-- Signed $\mathrm{TopK}_1$ witness: on `![-1, -2]`, `topK 1` selects index `0` (the largest signed
entry `-1 < 0`) rather than index `1` (the entry of largest magnitude `|-2| = 2`). -/
theorem topK_one_signed_neg_witness :
    let z : Fin 2 → ℝ := ![(-1 : ℝ), -2]
    topK 1 z 0 = -1 ∧ topK 1 z 1 = 0 ∧ topK 1 z 0 < 0 := by
  intro z
  have hS := isTopSignedSupport_iff.mp (isTopSignedSupport_topKSupport 1 z)
  have hcard : (topKSupport 1 z).card = 1 := by simpa using hS.1
  have h1_notMem : (1 : Fin 2) ∉ topKSupport 1 z := by
    intro h1
    have heq : topKSupport 1 z = {1} :=
      (Finset.card_eq_one.mp hcard).elim fun a ha ↦ by
        have h1a : (1 : Fin 2) ∈ ({a} : Finset (Fin 2)) := ha ▸ h1
        rw [Finset.mem_singleton] at h1a
        subst h1a
        exact ha
    have h0_notMem : (0 : Fin 2) ∉ topKSupport 1 z := by simp [heq]
    have hle := hS.2 1 h1 0 h0_notMem
    norm_num [z] at hle
  have h0_mem : (0 : Fin 2) ∈ topKSupport 1 z := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    fin_cases a
    · simp [ha]
    · exfalso; apply h1_notMem; simp [ha]
  simp only [topK_apply, h0_mem, h1_notMem, ↓reduceIte, z, Matrix.cons_val_zero]
  norm_num

/-- Two disjoint $2$-row blocks in `Fin 4` used for the concrete clustered-sparse control. -/
def clusteredBlock4 (a : Fin 2) : Finset (Fin 4) :=
  if a = 0 then {0, 1} else {2, 3}

/-- Balanced cyclic assignment of $6$ columns to the $2$ blocks of `Fin 4`. -/
def clusteredAssign6 (j : Fin 6) : Fin 2 :=
  ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩

/-- Concrete clustered-sparse control witness on `(Fin 4, Fin 6)` with $d = 2$: unlike
`overcompleteMask4x6`, `blockClusteredMask clusteredBlock4 clusteredAssign6` is left $2$-regular yet
fails $(2, 1/4, 2)$-expansion. -/
theorem clusteredControlMask4x6_not_isExpanderMask :
    IsLeftRegularMask 2 (blockClusteredMask clusteredBlock4 clusteredAssign6) ∧
      ¬ IsExpanderMask 2 (1 / 4) 2 (blockClusteredMask clusteredBlock4 clusteredAssign6) := by
  have hblock : ∀ a : Fin 2, (clusteredBlock4 a).card = 2 := by
    intro a
    fin_cases a <;> decide
  refine ⟨isLeftRegularMask_blockClusteredMask clusteredBlock4 hblock clusteredAssign6, ?_⟩
  exact blockClusteredMask_not_isExpanderMask clusteredBlock4 hblock clusteredAssign6
    (by decide) (by decide) (by decide) (by norm_num)

end AntiTautologyControls

end Papers.arxiv_2607_01799
