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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_00601.Defs

/-!
# Symplectic Integrality and Logarithmic Encoding Rate

This module formalizes Theorem 1 and Corollary 1 of `arXiv:2608.00601v1` under standard Lean
axioms:

1. **Symplectic Integrality (Theorem 1)**:
   - Explicit block recursion for the normalized overlap matrix
     $K_m = G_m^T \Omega_{2^m} G_m$ in terms of $K_m$ and the symmetric Gram matrix
     $S_m = G_m^T G_m$:
     $$K_{m+1} = \begin{pmatrix} 2 K_m & K_m - S_m \\ K_m + S_m & 2 K_m \end{pmatrix}.$$
   - Antisymmetry $K_m^T = -K_m$, determinant recursion
     $\det(G_{m+1}) = (\det G_m)^2 \det(R_m)$, exact determinant evaluation
     $\det(G_m) = 2^{k_m}$ and $\det(K_m) = (\det G_m)^2 = 2^{2 k_m}$ with
     $k_m = (m - 1) 2^{m - 2}$, and invertibility of $G_m$ and $K_m$ over $\mathbb{R}$.
   - Physical GKP symplectic integrality $\tilde{M}_m^T \Omega_{2^m} \tilde{M}_m = 2\pi K_m$ for
     $\tilde{M}_m = \sqrt{2\pi}\, G_m$ and vanishing of the Weyl displacement commutation phase
     $\exp(-i \mathbf{u}^T \Omega_{2^m} \mathbf{v}) = 1$ for all lattice displacements
     $\mathbf{u}, \mathbf{v} \in \tilde{M}_m \mathbb{Z}^{2^m}$.
2. **Encoding Rate and Logical Dimension (Corollary 1)**:
   - Logical Hilbert-space dimension $\mathcal{D}_m = \sqrt{\det K_m} = \det(G_m) = 2^{k_m}$
     with $k_m = (m - 1) 2^{m - 2}$.
   - Logarithmic encoding rate $R_m = k_m / N_m = (m - 1) / 2 = \frac{1}{2} \log_2 N_m$ for
     $N_m = 2^{m-1}$ modes, strict exceedance $R_m > 1$ for $N_m \ge 8$ ($m \ge 4$), and concrete
     evaluations at $m = 4$ ($N = 8$, $BW_{16}$) and $m = 8$ ($N = 128$, $BW_{256}$).

## Main declarations

- `Papers.arxiv_2608_00601.sbwOverlap_succ`, `Papers.arxiv_2608_00601.transpose_sbwOverlap`,
  `Papers.arxiv_2608_00601.det_sbwGenerator_succ`, `Papers.arxiv_2608_00601.logicalQubits`,
  `Papers.arxiv_2608_00601.det_sbwGenerator`, `Papers.arxiv_2608_00601.det_sbwOverlap`,
  `Papers.arxiv_2608_00601.isUnit_sbwGeneratorReal`,
  `Papers.arxiv_2608_00601.isUnit_sbwOverlapReal`,
  `Papers.arxiv_2608_00601.isUnit_gkpGenerator`,
  `Papers.arxiv_2608_00601.gkpGenerator_symplectic_overlap`,
  `Papers.arxiv_2608_00601.weylPhase_gkpGenerator_eq_one`,
  `Papers.arxiv_2608_00601.theorem_symplectic_integrality`: Theorem 1.
- `Papers.arxiv_2608_00601.logicalDimension`, `Papers.arxiv_2608_00601.numModes`,
  `Papers.arxiv_2608_00601.encodingRate`,
  `Papers.arxiv_2608_00601.logicalDimension_eq_det_sbwGenerator`,
  `Papers.arxiv_2608_00601.logicalDimension_eq_two_pow`,
  `Papers.arxiv_2608_00601.encodingRate_eq_half_depth`,
  `Papers.arxiv_2608_00601.encodingRate_eq_half_logb`,
  `Papers.arxiv_2608_00601.one_lt_encodingRate`,
  `Papers.arxiv_2608_00601.benchmark_m4_bw16`,
  `Papers.arxiv_2608_00601.benchmark_m8_bw256`: Corollary 1.

## Source correspondence

Corresponds to `sbw_gkp_arxiv_merged.tex` (`arXiv:2608.00601v1`):
- Theorem 1 (lines 169–204) and Eq. (5) (line 199):
  `sbwOverlap_succ`, `transpose_sbwOverlap`, `det_sbwGenerator_succ`, `det_sbwGenerator`,
  `det_sbwGenerator_ne_zero`, `isUnit_sbwGeneratorReal`, `det_sbwOverlap`,
  `det_sbwOverlap_ne_zero`, `isUnit_sbwOverlapReal`, `isUnit_gkpGenerator`,
  `gkpGenerator_symplectic_overlap`, `weylPhase_gkpGenerator_eq_one`,
  `theorem_symplectic_integrality`.
- Corollary 1 (lines 206–210) and text benchmarks (lines 326–328, Fig. 3):
  `logicalQubits`, `logicalDimension`, `logicalDimension_eq_det_sbwGenerator`,
  `logicalDimension_eq_two_pow`, `numModes`, `encodingRate`, `encodingRate_eq_half_depth`,
  `encodingRate_eq_half_logb`, `one_lt_encodingRate`, `benchmark_m4_bw16`, `benchmark_m8_bw256`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_00601

open Matrix
open scoped Real

/-! ## 1. Theorem 1: Symplectic Integrality and Block Recursion -/

/-- Block recursion for the normalized symplectic overlap matrix $K_{m+1}$
(Eq. (5), Theorem 1 proof, line 199):
$$K_{m+1} = \begin{pmatrix} 2 K_m & K_m - S_m \\ K_m + S_m & 2 K_m \end{pmatrix}.$$ -/
theorem sbwOverlap_succ (n : ℕ) :
    sbwOverlap (n + 1) =
      Matrix.fromBlocks ((2 : ℤ) • sbwOverlap n) (sbwOverlap n - sbwGram n)
        (sbwOverlap n + sbwGram n) ((2 : ℤ) • sbwOverlap n) := by
  rw [sbwOverlap_def, sbwGenerator_succ, sympForm_succ, fromBlocks_transpose, transpose_zero,
    fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · simp only [Matrix.mul_zero, add_zero, zero_add, ← sbwOverlap_def, two_smul]
  · simp only [Matrix.mul_zero, add_zero, zero_add]
    calc (sbwGenerator n)ᵀ * sympForm n * (sympRotation n * sbwGenerator n)
        = (sbwGenerator n)ᵀ * (sympForm n * sympRotation n) * sbwGenerator n := by
          simp only [Matrix.mul_assoc]
      _ = (sbwGenerator n)ᵀ * (sympForm n - 1) * sbwGenerator n := by
          rw [sympForm_mul_sympRotation]
      _ = sbwOverlap n - sbwGram n := by
          rw [mul_sub, sub_mul, mul_one, sbwOverlap_def, sbwGram_def]
  · simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, transpose_mul]
    calc (sbwGenerator n)ᵀ * (sympRotation n)ᵀ * sympForm n * sbwGenerator n
        = (sbwGenerator n)ᵀ * ((sympRotation n)ᵀ * sympForm n) * sbwGenerator n := by
          simp only [Matrix.mul_assoc]
      _ = (sbwGenerator n)ᵀ * (sympForm n + 1) * sbwGenerator n := by
          rw [transpose_sympRotation_mul_sympForm]
      _ = sbwOverlap n + sbwGram n := by
          rw [mul_add, add_mul, mul_one, sbwOverlap_def, sbwGram_def]
  · simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, transpose_mul]
    calc (sbwGenerator n)ᵀ * (sympRotation n)ᵀ * sympForm n *
          (sympRotation n * sbwGenerator n)
        = (sbwGenerator n)ᵀ * ((sympRotation n)ᵀ * sympForm n * sympRotation n) *
          sbwGenerator n := by
          simp only [Matrix.mul_assoc]
      _ = (sbwGenerator n)ᵀ * ((2 : ℤ) • sympForm n) * sbwGenerator n := by
          rw [transpose_sympRotation_mul_sympForm_mul_self]
      _ = (2 : ℤ) • sbwOverlap n := by
          rw [Matrix.mul_smul, Matrix.smul_mul, sbwOverlap_def]

/-- Antisymmetry of the normalized overlap matrix $K_m$: $K_m^T = -K_m$ (Theorem 1, line 201). -/
@[simp]
theorem transpose_sbwOverlap (n : ℕ) : (sbwOverlap n)ᵀ = -sbwOverlap n := by
  rw [sbwOverlap_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_sympForm, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Determinant recursion for $G_{m+1}$: $\det(G_{m+1}) = (\det G_m)^2 \det(R_m)$
(Theorem 1 proof, line 201). -/
theorem det_sbwGenerator_succ (n : ℕ) :
    (sbwGenerator (n + 1)).det = (sbwGenerator n).det ^ 2 * (sympRotation n).det := by
  rw [sbwGenerator_succ, det_fromBlocks_zero₁₂, det_mul, sq]
  ring

/-- Number of encoded logical qubits $k_m = (m - 1) 2^{m - 2}$ at recursion depth $n = m - 1$
(Corollary 1, line 207). -/
def logicalQubits (n : ℕ) : ℕ :=
  n * 2 ^ (n - 1)

/-- Definitional unfolding of `logicalQubits`. -/
theorem logicalQubits_def (n : ℕ) : logicalQubits n = n * 2 ^ (n - 1) := by rfl

/-- Base case $k_1 = 0$ at recursion depth `0` ($m = 1$). -/
@[simp]
theorem logicalQubits_zero : logicalQubits 0 = 0 := by rfl

/-- At recursion depth `n + 1` ($m = n + 2 \ge 2$), $k_{n+2} = (n + 1) 2^n$. -/
theorem logicalQubits_succ_eq (n : ℕ) : logicalQubits (n + 1) = (n + 1) * 2 ^ n := by
  simp [logicalQubits]

/-- Linear recurrence for the logical qubit count: $k_{m+1} = 2 k_m + 2^{m-1}$ for all $m \ge 1$. -/
theorem logicalQubits_succ (n : ℕ) :
    logicalQubits (n + 1) = 2 * logicalQubits n + 2 ^ n := by
  rcases n with _ | k
  · rfl
  · simp only [logicalQubits_succ_eq]
    ring

/-- Exact determinant formula for the integer generator $G_m$: $\det(G_m) = 2^{k_m}$
(Corollary 1, line 207). -/
@[simp]
theorem det_sbwGenerator (n : ℕ) : (sbwGenerator n).det = 2 ^ logicalQubits n := by
  induction n with
  | zero => simp [sbwGenerator_zero, logicalQubits_def]
  | succ n ih =>
    rw [det_sbwGenerator_succ, ih, det_sympRotation, logicalQubits_succ,
      pow_add, pow_mul', sq]

/-- Strict positivity of $\det(G_m)$ over $\mathbb{Z}$ for all $m \ge 1$. -/
theorem det_sbwGenerator_pos (n : ℕ) : 0 < (sbwGenerator n).det := by
  rw [det_sbwGenerator]
  positivity

/-- Non-singularity of $G_m$ over $\mathbb{Z}$: $\det(G_m) \neq 0$ (Theorem 1). -/
theorem det_sbwGenerator_ne_zero (n : ℕ) : (sbwGenerator n).det ≠ 0 :=
  (det_sbwGenerator_pos n).ne'

/-- Exact determinant formula for the real generator `sbwGeneratorReal`:
$\det(G_m) = 2^{k_m}$ over $\mathbb{R}$. -/
@[simp]
theorem det_sbwGeneratorReal (n : ℕ) :
    (sbwGeneratorReal n).det = (2 : ℝ) ^ logicalQubits n := by
  rw [sbwGeneratorReal_eq_cast, ← RingHom.map_det, det_sbwGenerator, map_pow, map_ofNat]

/-- Strict positivity of $\det(G_m)$ over $\mathbb{R}$. -/
theorem det_sbwGeneratorReal_pos (n : ℕ) : 0 < (sbwGeneratorReal n).det := by
  rw [det_sbwGeneratorReal]
  positivity

/-- Non-singularity of `sbwGeneratorReal`: $\det(G_m) \neq 0$ over $\mathbb{R}$. -/
theorem det_sbwGeneratorReal_ne_zero (n : ℕ) : (sbwGeneratorReal n).det ≠ 0 :=
  (det_sbwGeneratorReal_pos n).ne'

private theorem isUnit_sympRotationReal (n : ℕ) : IsUnit (sympRotationReal n) := by
  have hmul : sympRotationReal n * (sympRotationReal n)ᵀ =
      (2 : ℝ) • (1 : Matrix (PhaseIdx n) (PhaseIdx n) ℝ) := by
    rw [transpose_sympRotationReal_eq_cast, sympRotationReal_eq_cast,
      ← map_mul ((Int.castRingHom ℝ).mapMatrix), sympRotation_mul_transpose_self,
      map_zsmul, map_one]
    ext i j
    simp [two_smul]
    ring
  refine ⟨⟨sympRotationReal n, (1 / 2 : ℝ) • (sympRotationReal n)ᵀ, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, hmul, smul_smul]
    norm_num
  · rw [Matrix.smul_mul, transpose_sympRotationReal_mul_self, smul_smul]
    norm_num

/-- The real generator matrix $G_m$ is invertible for every recursion level $m \ge 1$
(Theorem 1, line 170). -/
theorem isUnit_sbwGeneratorReal (n : ℕ) : IsUnit (sbwGeneratorReal n) := by
  induction n with
  | zero =>
    have h0 : sbwGeneratorReal 0 = 1 := by
      rw [sbwGeneratorReal_eq_cast, sbwGenerator_zero, map_one]
    rw [h0]
    exact isUnit_one
  | succ n ih =>
    obtain ⟨uG, huG⟩ := ih
    obtain ⟨uR, huR⟩ := isUnit_sympRotationReal n
    have hsucc : sbwGeneratorReal (n + 1) =
        Matrix.fromBlocks 1 0 1 (sympRotationReal n) *
          Matrix.fromBlocks (sbwGeneratorReal n) 0 0 (sbwGeneratorReal n) := by
      rw [sbwGeneratorReal_eq_cast, sbwGenerator_succ_eq_butterfly,
        map_mul ((Int.castRingHom ℝ).mapMatrix)]
      congr 1 <;> ext i j <;> cases i <;> cases j <;>
        simp [butterflyLayer_def, sympRotationReal_def, sbwGeneratorReal_def, Matrix.one_apply]
    rw [hsucc]
    refine IsUnit.mul ?_ ?_
    · refine ⟨⟨Matrix.fromBlocks 1 0 1 (sympRotationReal n),
          Matrix.fromBlocks 1 0 (-uR.inv) uR.inv, ?_, ?_⟩, rfl⟩ <;>
        rw [fromBlocks_multiply] <;>
        simp [← huR]
    · refine ⟨⟨Matrix.fromBlocks (sbwGeneratorReal n) 0 0 (sbwGeneratorReal n),
          Matrix.fromBlocks uG.inv 0 0 uG.inv, ?_, ?_⟩, rfl⟩ <;>
        rw [fromBlocks_multiply] <;>
        simp [← huG]

/-- Symplectic determinant formula $\det(K_m) = (\det G_m)^2$ (Corollary 1, line 207). -/
theorem det_sbwOverlap (n : ℕ) : (sbwOverlap n).det = (sbwGenerator n).det ^ 2 := by
  rw [sbwOverlap_def, det_mul, det_mul, det_transpose, det_sympForm, mul_one, sq]

/-- Exact power-of-two evaluation of $\det(K_m) = 2^{2 k_m}$ (Corollary 1, line 207). -/
@[simp]
theorem det_sbwOverlap_eq_two_pow (n : ℕ) :
    (sbwOverlap n).det = 2 ^ (2 * logicalQubits n) := by
  rw [det_sbwOverlap, det_sbwGenerator, ← pow_mul']

/-- Strict positivity of $\det(K_m)$ for all $m \ge 1$. -/
theorem det_sbwOverlap_pos (n : ℕ) : 0 < (sbwOverlap n).det := by
  rw [det_sbwOverlap_eq_two_pow]
  positivity

/-- Non-singularity of the normalized overlap matrix $K_m$: $\det(K_m) \neq 0$ (Theorem 1, line
174). -/
theorem det_sbwOverlap_ne_zero (n : ℕ) : (sbwOverlap n).det ≠ 0 :=
  (det_sbwOverlap_pos n).ne'

/-- Non-singularity (invertibility over $\mathbb{R}$) of the normalized overlap matrix $K_m$
(Theorem 1, line 174). -/
theorem isUnit_sbwOverlapReal (n : ℕ) :
    IsUnit ((sbwOverlap n).map (Int.cast : ℤ → ℝ)) := by
  have hcast : (sbwOverlap n).map (Int.cast : ℤ → ℝ) =
      (sbwGeneratorReal n)ᵀ * sympFormReal n * sbwGeneratorReal n := by
    have hGT : (sbwGeneratorReal n)ᵀ =
        (Int.castRingHom ℝ).mapMatrix (sbwGenerator n)ᵀ := by
      ext i j
      simp [sbwGeneratorReal_def]
    rw [hGT, sympFormReal_eq_cast, sbwGeneratorReal_eq_cast,
      ← map_mul ((Int.castRingHom ℝ).mapMatrix),
      ← map_mul ((Int.castRingHom ℝ).mapMatrix), ← sbwOverlap_def]
    rfl
  obtain ⟨uG, huG⟩ := isUnit_sbwGeneratorReal n
  have huGT : IsUnit (sbwGeneratorReal n)ᵀ := by
    refine ⟨⟨(sbwGeneratorReal n)ᵀ, (↑uG⁻¹ : Matrix (PhaseIdx n) (PhaseIdx n) ℝ)ᵀ, ?_, ?_⟩, rfl⟩ <;>
      rw [← transpose_mul]
    · rw [← huG, uG.inv_mul, transpose_one]
    · rw [← huG, uG.mul_inv, transpose_one]
  have huΩ : IsUnit (sympFormReal n) := by
    refine ⟨⟨sympFormReal n, -sympFormReal n, ?_, ?_⟩, rfl⟩
    · rw [Matrix.mul_neg, sympFormReal_mul_self, neg_neg]
    · rw [Matrix.neg_mul, sympFormReal_mul_self, neg_neg]
  rw [hcast]
  exact (huGT.mul huΩ).mul ⟨uG, huG⟩

/-- Invertibility of the physical GKP stabilizer generator $\tilde{M}_m = \sqrt{2\pi}\, G_m$
over $\mathbb{R}$ (Theorem 1, line 174). -/
theorem isUnit_gkpGenerator (n : ℕ) : IsUnit (gkpGenerator n) := by
  obtain ⟨u, hu⟩ := isUnit_sbwGeneratorReal n
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨⟨gkpGenerator n, (Real.sqrt (2 * Real.pi))⁻¹ • (↑u⁻¹ : Matrix _ _ ℝ), ?_, ?_⟩, rfl⟩
  · rw [gkpGenerator_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hs, one_smul, ← hu, u.mul_inv]
  · rw [gkpGenerator_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hs, one_smul, ← hu, u.inv_mul]

/-- Symplectic integrality of the physical GKP generator $\tilde{M}_m = \sqrt{2\pi}\, G_m$:
$\tilde{M}_m^T \Omega_{2^m} \tilde{M}_m = 2\pi K_m$ (Theorem 1,
lines 174, 203). -/
theorem gkpGenerator_symplectic_overlap (n : ℕ) :
    (gkpGenerator n)ᵀ * sympFormReal n * gkpGenerator n =
      (2 * Real.pi) • (sbwOverlap n).map Int.cast := by
  rw [gkpGenerator_def, transpose_smul, smul_mul, smul_mul_smul,
    Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
  congr 1
  have hGT : (sbwGeneratorReal n)ᵀ =
      (Int.castRingHom ℝ).mapMatrix (sbwGenerator n)ᵀ := by
    ext i j
    simp [sbwGeneratorReal_def]
  rw [hGT, sympFormReal_eq_cast, sbwGeneratorReal_eq_cast,
    ← map_mul ((Int.castRingHom ℝ).mapMatrix),
    ← map_mul ((Int.castRingHom ℝ).mapMatrix), ← sbwOverlap_def]
  rfl

/-- Symplectic pairing of any two physical GKP stabilizer lattice vectors
$\mathbf{u} = \tilde{M}_m z_1$ and $\mathbf{v} = \tilde{M}_m z_2$ ($z_1, z_2 \in \mathbb{Z}^{2^m}$)
is an integer multiple of $2\pi$:
$\mathbf{u}^T \Omega_{2^m} \mathbf{v} = 2\pi (z_1^T K_m z_2)$ (Theorem 1 proof, line 203). -/
theorem gkpGenerator_symplectic_pairing (n : ℕ) (z₁ z₂ : PhaseIdx n → ℤ) :
    dotProduct (gkpGenerator n *ᵥ fun i ↦ (z₁ i : ℝ))
        (sympFormReal n *ᵥ (gkpGenerator n *ᵥ fun i ↦ (z₂ i : ℝ))) =
      2 * Real.pi * ((dotProduct z₁ (sbwOverlap n *ᵥ z₂) : ℤ) : ℝ) := by
  rw [mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec, ← Matrix.mul_assoc,
    gkpGenerator_symplectic_overlap, ← dotProduct_mulVec, smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  congr 1
  have hmap : ((sbwOverlap n).map (Int.cast : ℤ → ℝ) *ᵥ fun i ↦ (z₂ i : ℝ)) =
      fun i ↦ ((sbwOverlap n *ᵥ z₂) i : ℝ) := by
    ext i
    simp [mulVec, dotProduct]
  rw [hmap]
  simp [dotProduct]

/-- **Weyl Displacement Commutativity (Theorem 1, line 203)**: for any two
stabilizer lattice coordinate vectors $z_1, z_2 \in \mathbb{Z}^{2^m}$, the Weyl commutation phase
factor $\exp(-i \mathbf{u}^T \Omega_{2^m} \mathbf{v})$ between
$\mathbf{u} = \tilde{M}_m z_1$ and $\mathbf{v} = \tilde{M}_m z_2$ equals $1$. -/
theorem weylPhase_gkpGenerator_eq_one (n : ℕ) (z₁ z₂ : PhaseIdx n → ℤ) :
    Complex.exp (-Complex.I *
      ((dotProduct (gkpGenerator n *ᵥ fun i ↦ (z₁ i : ℝ))
        (sympFormReal n *ᵥ (gkpGenerator n *ᵥ fun i ↦ (z₂ i : ℝ))) : ℝ) : ℂ)) = 1 := by
  rw [gkpGenerator_symplectic_pairing]
  set k : ℤ := dotProduct z₁ (sbwOverlap n *ᵥ z₂)
  have harg : -Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- **Theorem 1: Symplectic Integrality (`sbw_gkp_arxiv_merged.tex:169-176`)**: at every recursion
depth $n \ge 0$ ($m = n + 1 \ge 1$), the Barnes--Wall generator $G_m$ is invertible over
$\mathbb{R}$, the integer overlap matrix $K_m$ is antisymmetric and invertible over $\mathbb{R}$,
the physical GKP generator $\tilde{M}_m = \sqrt{2\pi}\, G_m$ is invertible and satisfies
$\tilde{M}_m^T \Omega_{2^m} \tilde{M}_m = 2\pi K_m$, and all lattice Weyl displacement operators
commute. -/
theorem theorem_symplectic_integrality (n : ℕ) :
    IsUnit (sbwGeneratorReal n) ∧ (sbwOverlap n)ᵀ = -sbwOverlap n ∧
      IsUnit ((sbwOverlap n).map (Int.cast : ℤ → ℝ)) ∧ IsUnit (gkpGenerator n) ∧
      (gkpGenerator n)ᵀ * sympFormReal n * gkpGenerator n =
        (2 * Real.pi) • (sbwOverlap n).map Int.cast ∧
      ∀ z₁ z₂ : PhaseIdx n → ℤ,
        Complex.exp (-Complex.I *
          ((dotProduct (gkpGenerator n *ᵥ fun i ↦ (z₁ i : ℝ))
            (sympFormReal n *ᵥ (gkpGenerator n *ᵥ fun i ↦ (z₂ i : ℝ))) : ℝ) : ℂ)) = 1 :=
  ⟨isUnit_sbwGeneratorReal n, transpose_sbwOverlap n, isUnit_sbwOverlapReal n,
    isUnit_gkpGenerator n, gkpGenerator_symplectic_overlap n, weylPhase_gkpGenerator_eq_one n⟩

/-! ## 2. Corollary 1: Logical Dimension, Logarithmic Encoding Rate, and Benchmarks -/

/-- Logical Hilbert-space dimension $\mathcal{D}_m = \sqrt{\det K_m}$ at recursion depth
$n = m - 1$ (Corollary 1, line 207). -/
noncomputable def logicalDimension (n : ℕ) : ℝ :=
  Real.sqrt ((sbwOverlap n).det : ℝ)

/-- Definitional unfolding of `logicalDimension`. -/
theorem logicalDimension_def (n : ℕ) :
    logicalDimension n = Real.sqrt ((sbwOverlap n).det : ℝ) := by rfl

/-- The logical Hilbert-space dimension equals $\det(G_m)$:
$\mathcal{D}_m = \sqrt{\det K_m} = \det(G_m)$ (Corollary 1, line 207). -/
theorem logicalDimension_eq_det_sbwGenerator (n : ℕ) :
    logicalDimension n = ((sbwGenerator n).det : ℝ) := by
  have hpos : (0 : ℝ) ≤ ((sbwGenerator n).det : ℝ) := by
    exact_mod_cast (det_sbwGenerator_pos n).le
  rw [logicalDimension_def, det_sbwOverlap, Int.cast_pow, Real.sqrt_sq hpos]

/-- Exact power-of-two formula for the logical Hilbert-space dimension:
$\mathcal{D}_m = 2^{k_m}$ with $k_m = (m - 1) 2^{m - 2}$ (Corollary 1,
line 207). -/
@[simp]
theorem logicalDimension_eq_two_pow (n : ℕ) :
    logicalDimension n = (2 : ℝ) ^ logicalQubits n := by
  rw [logicalDimension_eq_det_sbwGenerator, det_sbwGenerator, Int.cast_pow, Int.cast_ofNat]

/-- Number of physical bosonic modes $N_m = 2^{m-1} = 2^n$ at recursion depth $n = m - 1$
(line 160, Corollary 1, line 207). -/
def numModes (n : ℕ) : ℕ :=
  2 ^ n

/-- Definitional unfolding of `numModes`. -/
theorem numModes_def (n : ℕ) : numModes n = 2 ^ n := by rfl

/-- Strict positivity of the mode count $N_m = 2^n$. -/
theorem numModes_pos (n : ℕ) : 0 < numModes n := by
  rw [numModes_def]
  positivity

/-- Encoding rate $R_m = k_m / N_m$ (logical qubits per physical bosonic mode) at recursion depth
$n = m - 1$ (Corollary 1, line 207). -/
noncomputable def encodingRate (n : ℕ) : ℝ :=
  (logicalQubits n : ℝ) / (numModes n : ℝ)

/-- Definitional unfolding of `encodingRate`. -/
theorem encodingRate_def (n : ℕ) :
    encodingRate n = (logicalQubits n : ℝ) / (numModes n : ℝ) := by rfl

/-- Exact linear evaluation of the encoding rate in recursion depth $n = m - 1$:
$R_m = (m - 1) / 2 = n / 2$ for all $m \ge 1$ (Corollary 1, line 207). -/
@[simp]
theorem encodingRate_eq_half_depth (n : ℕ) : encodingRate n = (n : ℝ) / 2 := by
  rcases n with _ | k
  · simp [encodingRate_def, logicalQubits_zero]
  · rw [encodingRate_def, logicalQubits_succ_eq, numModes_def, pow_succ']
    push_cast
    have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    field_simp [hpow]

/-- Exact logarithmic scaling of the encoding rate with the number of physical modes $N = 2^n$:
$R = \frac{1}{2} \log_2 N$ (Abstract, line 55; Corollary 1, line 207). -/
theorem encodingRate_eq_half_logb (n : ℕ) :
    encodingRate n = (1 / 2 : ℝ) * Real.logb 2 (numModes n : ℝ) := by
  rw [encodingRate_eq_half_depth, numModes_def, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    one_div_mul_eq_div]

/-- Identity $\mathcal{D}_m = 2^{R_m N_m}$ relating logical dimension, encoding rate, and number
of physical modes (Theorem 2 setup, line 219). -/
theorem logicalDimension_eq_two_rpow_rate_mul_modes (n : ℕ) :
    logicalDimension n = (2 : ℝ) ^ (encodingRate n * (numModes n : ℝ)) := by
  have hN : (numModes n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (numModes_pos n).ne'
  rw [encodingRate_def, div_mul_cancel₀ _ hN, Real.rpow_natCast, logicalDimension_eq_two_pow]

/-- The encoding rate exceeds one logical qubit per physical mode ($R_m > 1$) for all $m \ge 4$
($n \ge 3$, $N = 2^n \ge 8$ physical modes, line 210). -/
theorem one_lt_encodingRate {n : ℕ} (hn : 3 ≤ n) : 1 < encodingRate n := by
  rw [encodingRate_eq_half_depth]
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Concrete benchmark at $m = 4$ ($n = 3$, $N = 8$ modes, $BW_{16}$, line 326): $k_4 = 12$
logical qubits and $R_4 = 3/2 = 1.5$. -/
theorem benchmark_m4_bw16 :
    numModes 3 = 8 ∧ logicalQubits 3 = 12 ∧ encodingRate 3 = 3 / 2 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [encodingRate_eq_half_depth]
  norm_num

/-- Concrete benchmark at $m = 8$ ($n = 7$, $N = 128$ modes, $BW_{256}$, line 328): $k_8 = 448$
logical qubits and $R_8 = 7/2 = 3.5$. -/
theorem benchmark_m8_bw256 :
    numModes 7 = 128 ∧ logicalQubits 7 = 448 ∧ encodingRate 7 = 7 / 2 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [encodingRate_eq_half_depth]
  norm_num

end Papers.arxiv_2608_00601
