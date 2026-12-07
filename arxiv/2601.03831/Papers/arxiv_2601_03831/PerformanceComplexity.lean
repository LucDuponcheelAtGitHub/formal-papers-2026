module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Zheyu Wu, Shanpu Shen, Bruno
   Clerckx, "Low-Complexity Planar Beyond-Diagonal RIS Architecture Design Using Graph Theory",
   arXiv:2601.03831 (v1), https://arxiv.org/abs/2601.03831. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Matrix.Cayley
public import TauCeti.Analysis.Matrix.Frobenius
public import Papers.arxiv_2601_03831.MaximalPlanar

/-!
# Performance and Complexity Evaluation of Planar BD-RIS Architectures

Formalizes Section V (Sum Rate Maximization Problem Eqs. (5)–(10) and Circuit Complexity Formulas
of Section V-B) of *Low-Complexity Planar Beyond-Diagonal RIS Architecture Design Using Graph
Theory* (`arXiv:2601.03831v2`) by M. Nerini, Z. Wu, S. Shen, and B. Clerckx:

1. **Multi-User MISO Signal Model and Sum-Rate Objective (Section V-A)**:
   - Effective channel vector $\mathbf{h}_k = \mathbf{h}_{RI,k} \boldsymbol{\Theta} \mathbf{H}_{IT}$
     (`effectiveChannel`).
   - Precoding transmit-power constraint $\|\mathbf{W}\|_F^2 \le P_T$ via `TauCeti` / `Mathlib`
     Frobenius norm (`open scoped Matrix.Norms.Frobenius`) and inner products
     `Matrix.vecMul h_k W i`, together with per-user SINR `sinr` and sum rate `sumRate`.
2. **Lossless Reciprocal Susceptance Subspace $\mathcal{B}_{\mathcal{G}}$ (Eqs. (5)–(10)) &
   Section II–V Bridge**:
   - Susceptance matrix set `susceptanceSet G` consisting of real symmetric matrices
     $\mathbf{B} \in \mathbb{R}^{N \times N}$ satisfying $[\mathbf{B}]_{n,m} = 0$ whenever
     $n \neq m$ and $(v_n, v_m) \notin \mathcal{E}$.
   - Exact bidirectional correspondence between `susceptanceSet G` and purely imaginary reciprocal
     multiport admittances `admittanceMatrix` / `bdrisGraph` from Section II
     (`susceptanceSet_realizes_admittanceMatrix`, `admittanceMatrix_realizes_susceptance`).
   - Lossless scattering matrix `losslessScattering Z₀ B` bridged to `Matrix.cayley`
     (`losslessScattering_eq_cayley`), proving invertibility (`losslessScattering_isUnit_det`),
     symmetry (`losslessScattering_isSymm`), and unitarity (`losslessScattering_mem_unitaryGroup`,
     `losslessScattering_unitary`) via `Matrix.IsHermitian.cayley_mem_unitaryGroup`.
   - Feasible design predicate `IsFeasibleBDRIS` and achievable sum rate `maxAchievableSumRate`,
     proving monotonicity under graph inclusion $G_1 \le G_2$ (`maxAchievableSumRate_mono`).
3. **Exact Circuit Complexity Formulas (Section V-B, line 363)**:
   - Single-connected (`N`), tree-connected ($N \ge 1$, `2 * N - 1`), maximal-planar ($N \ge 3$,
     `4 * N - 6`), $Q$-band-connected (`(Q + 1) * (2 * N - Q) / 2`, and `8 * N - 28` for $Q = 7$),
     fully-connected (`N * (N + 1) / 2`), and the strict ordering `circuitComplexity_hierarchy`.
4. **Non-Vacuity Witness on Section V-B Baseline System ($M = 4, K = 4, N = 8, Z_0 = 50\;\Omega,
   P_T = 10\;\mathrm{dBm}, \sigma^2 = -80\;\mathrm{dBm}$)**:
   - Uses nonzero Laplacian susceptance matrices `B₁, B₂, B₃` realizing the exact edge sets of
     `example1Graph 8`, `example2Graph 8`, and `example3Graph 8` on $P_T = 0.01\;\mathrm{W}$ and
     $\sigma^2 = 10^{-11}\;\mathrm{W}$, proving strictly positive achievable sum rate across all
     three examples (`intendedDomain_sumRate_nonvacuous`).

## Main declarations

* `Papers.arxiv_2601_03831.effectiveChannel`
* `Papers.arxiv_2601_03831.sinr`
* `Papers.arxiv_2601_03831.sumRate`
* `Papers.arxiv_2601_03831.susceptanceSet`
* `Papers.arxiv_2601_03831.susceptanceSet_realizes_admittanceMatrix`
* `Papers.arxiv_2601_03831.admittanceMatrix_realizes_susceptance`
* `Papers.arxiv_2601_03831.losslessScattering`
* `Papers.arxiv_2601_03831.losslessScattering_eq_cayley`
* `Papers.arxiv_2601_03831.losslessScattering_isUnit_det`
* `Papers.arxiv_2601_03831.losslessScattering_mem_unitaryGroup`
* `Papers.arxiv_2601_03831.losslessScattering_unitary`
* `Papers.arxiv_2601_03831.IsFeasibleBDRIS`
* `Papers.arxiv_2601_03831.maxAchievableSumRate`
* `Papers.arxiv_2601_03831.maxAchievableSumRate_mono`
* `Papers.arxiv_2601_03831.circuitComplexity_singleConnectedGraph`
* `Papers.arxiv_2601_03831.circuitComplexity_of_isTree`
* `Papers.arxiv_2601_03831.circuitComplexity_bandConnectedGraph`
* `Papers.arxiv_2601_03831.circuitComplexity_bandConnectedGraph_seven`
* `Papers.arxiv_2601_03831.circuitComplexity_fullyConnectedGraph`
* `Papers.arxiv_2601_03831.circuitComplexity_hierarchy`
* `Papers.arxiv_2601_03831.intendedDomain_sumRate_nonvacuous`

## Source correspondence

* `main.tex` (`arXiv:2601.03831v2`), Section V:
  Subsection V-A (Eqs. (5)–(10)) and Subsection V-B (circuit complexity formulas and $M = 4,
  K = 4, P_T = 10\;\mathrm{dBm}, \sigma^2 = -80\;\mathrm{dBm}$ multi-user MISO system).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_03831

open Complex Matrix SimpleGraph
open scoped Matrix.Norms.Frobenius

/-! ### 1. Multi-User MISO Signal Model, Lossless Susceptance Set, and Sum Rate -/

section SumRateModel

/-- Effective channel vector $\mathbf{h}_k = \mathbf{h}_{RI,k} \boldsymbol{\Theta} \mathbf{H}_{IT}
\in \mathbb{C}^M$ seen by the $k$-th receiver. -/
@[expose]
def effectiveChannel {M N : ℕ} (h_RI : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H_IT : Matrix (Fin N) (Fin M) ℂ) : Fin M → ℂ :=
  Matrix.vecMul (Matrix.vecMul h_RI Θ) H_IT

/-- Definitional expansion of `effectiveChannel`. -/
theorem effectiveChannel_def {M N : ℕ} (h_RI : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H_IT : Matrix (Fin N) (Fin M) ℂ) :
    effectiveChannel h_RI Θ H_IT = Matrix.vecMul (Matrix.vecMul h_RI Θ) H_IT := rfl

/-- Squared Frobenius norm identity $\|\mathbf{W}\|_F^2 = \sum_{m,k} \|W_{m,k}\|^2$ matching
Eq. (7). -/
theorem frobenius_norm_sq_eq_sum_norm_sq {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) :
    ‖W‖ ^ 2 = ∑ m : Fin M, ∑ k : Fin K, ‖W m k‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp [Complex.normSq_eq_norm_sq]

/-- Per-user SINR $\gamma_k(\mathbf{W}, \boldsymbol{\Theta}) =
|\mathbf{h}_k \mathbf{w}_k|^2 / (\sum_{i \neq k} |\mathbf{h}_k \mathbf{w}_i|^2 + \sigma^2)$ at
receiver $k$ under noise power $\sigma^2$. -/
@[expose]
noncomputable def sinr {M K N : ℕ} (H_IT : Matrix (Fin N) (Fin M) ℂ)
    (h_RI : Fin K → Fin N → ℂ) (sigmaSq : ℝ) (W : Matrix (Fin M) (Fin K) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : ℝ :=
  let h_k := effectiveChannel (h_RI k) Θ H_IT
  ‖Matrix.vecMul h_k W k‖ ^ 2 /
    ((∑ i ∈ Finset.univ.erase k, ‖Matrix.vecMul h_k W i‖ ^ 2) + sigmaSq)

/-- Definitional expansion of `sinr`. -/
theorem sinr_def {M K N : ℕ} (H_IT : Matrix (Fin N) (Fin M) ℂ)
    (h_RI : Fin K → Fin N → ℂ) (sigmaSq : ℝ) (W : Matrix (Fin M) (Fin K) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    sinr H_IT h_RI sigmaSq W Θ k =
      ‖Matrix.vecMul (effectiveChannel (h_RI k) Θ H_IT) W k‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase k,
          ‖Matrix.vecMul (effectiveChannel (h_RI k) Θ H_IT) W i‖ ^ 2) + sigmaSq) := rfl

/-- When the noise variance satisfies $0 < \sigma^2$, every per-user SINR is non-negative and its
denominator is strictly positive. -/
theorem sinr_nonneg {M K N : ℕ} (H_IT : Matrix (Fin N) (Fin M) ℂ)
    (h_RI : Fin K → Fin N → ℂ) {sigmaSq : ℝ} (hσ : 0 < sigmaSq)
    (W : Matrix (Fin M) (Fin K) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    0 ≤ sinr H_IT h_RI sigmaSq W Θ k := by
  rw [sinr_def]
  have hden : 0 < (∑ i ∈ Finset.univ.erase k,
      ‖Matrix.vecMul (effectiveChannel (h_RI k) Θ H_IT) W i‖ ^ 2) + sigmaSq :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ
  exact div_nonneg (sq_nonneg _) hden.le

/-- Multi-user MISO sum rate $\sum_{k=1}^K \log_2(1 + \gamma_k(\mathbf{W}, \boldsymbol{\Theta}))$
(bits/s/Hz). -/
@[expose]
noncomputable def sumRate {M K N : ℕ} (H_IT : Matrix (Fin N) (Fin M) ℂ)
    (h_RI : Fin K → Fin N → ℂ) (sigmaSq : ℝ) (W : Matrix (Fin M) (Fin K) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ k : Fin K, Real.logb 2 (1 + sinr H_IT h_RI sigmaSq W Θ k)

/-- Definitional expansion of `sumRate`. -/
theorem sumRate_def {M K N : ℕ} (H_IT : Matrix (Fin N) (Fin M) ℂ)
    (h_RI : Fin K → Fin N → ℂ) (sigmaSq : ℝ) (W : Matrix (Fin M) (Fin K) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    sumRate H_IT h_RI sigmaSq W Θ =
      ∑ k : Fin K, Real.logb 2 (1 + sinr H_IT h_RI sigmaSq W Θ k) := rfl

/-- Non-negativity of `sumRate` whenever $0 < \sigma^2$. -/
theorem sumRate_nonneg {M K N : ℕ} (H_IT : Matrix (Fin N) (Fin M) ℂ)
    (h_RI : Fin K → Fin N → ℂ) {sigmaSq : ℝ} (hσ : 0 < sigmaSq)
    (W : Matrix (Fin M) (Fin K) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ sumRate H_IT h_RI sigmaSq W Θ := by
  rw [sumRate_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have h1 : 1 ≤ 1 + sinr H_IT h_RI sigmaSq W Θ k := by
    linarith [sinr_nonneg H_IT h_RI hσ W Θ k]
  exact Real.logb_nonneg (by norm_num) h1

/-- **Susceptance Matrix Space $\mathcal{B}_{\mathcal{G}}$ (Eq. (5))**: the set of real symmetric
susceptance matrices $\mathbf{B} \in \mathbb{R}^{N \times N}$ satisfying $[\mathbf{B}]_{n,m} = 0$
for all $n \neq m$ with $(v_n, v_m) \notin \mathcal{E}$. -/
@[expose]
def susceptanceSet {N : ℕ} (G : SimpleGraph (Fin N)) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {B : Matrix (Fin N) (Fin N) ℝ |
    B.IsSymm ∧ ∀ n m : Fin N, n ≠ m → ¬ G.Adj n m → B n m = 0}

/-- Definitional expansion of `susceptanceSet`. -/
theorem susceptanceSet_def {N : ℕ} (G : SimpleGraph (Fin N)) :
    susceptanceSet G =
      {B : Matrix (Fin N) (Fin N) ℝ |
        B.IsSymm ∧ ∀ n m : Fin N, n ≠ m → ¬ G.Adj n m → B n m = 0} := rfl

/-- Membership characterization for `susceptanceSet`. -/
@[simp, grind =]
theorem mem_susceptanceSet_iff {N : ℕ} (G : SimpleGraph (Fin N)) (B : Matrix (Fin N) (Fin N) ℝ) :
    B ∈ susceptanceSet G ↔ B.IsSymm ∧ ∀ n m : Fin N, n ≠ m → ¬ G.Adj n m → B n m = 0 := Iff.rfl

/-- Subgraph monotonicity of $\mathcal{B}_{\mathcal{G}}$: adding edges $G_1 \le G_2$ enlarges the
feasible susceptance space $\mathcal{B}_{G_1} \subseteq \mathcal{B}_{G_2}$. -/
theorem susceptanceSet_mono {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)} (h : G₁ ≤ G₂) :
    susceptanceSet G₁ ⊆ susceptanceSet G₂ := by
  rintro B ⟨hSymm, hzero⟩
  exact ⟨hSymm, fun n m hne hnadj ↦ hzero n m hne fun hadj ↦ hnadj (h hadj)⟩

/-- **Lossless BD-RIS Scattering Matrix (Eq. (9))**: for real reference impedance $Z_0$ and
susceptance matrix $\mathbf{B} \in \mathbb{R}^{N \times N}$,
$\boldsymbol{\Theta}(\mathbf{B}) = (\mathbf{I} + j Z_0 \mathbf{B})^{-1}
(\mathbf{I} - j Z_0 \mathbf{B})$. -/
@[expose]
noncomputable def losslessScattering {N : ℕ} (Z₀ : ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  scatteringMatrix (Z₀ : ℂ) (Complex.I • B.map Complex.ofReal)

/-- Definitional expansion of `losslessScattering`. -/
theorem losslessScattering_def {N : ℕ} (Z₀ : ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    losslessScattering Z₀ B =
      (1 + (Z₀ : ℂ) • (Complex.I • B.map Complex.ofReal))⁻¹ *
        (1 - (Z₀ : ℂ) • (Complex.I • B.map Complex.ofReal)) := by
  rw [losslessScattering, scatteringMatrix_def]

/-- **Section II–V Realization Bridge**: any susceptance matrix `B ∈ susceptanceSet G` is
realized as `admittanceMatrix Y_gnd Y_int = Complex.I • B.map Complex.ofReal` with reciprocal
purely imaginary component admittances `Y_int.IsSymm` whose associated graph satisfies
`bdrisGraph Y_int hSymm ≤ G`, matching
`losslessScattering Z₀ B = scatteringMatrix (Z₀ : ℂ) (admittanceMatrix Y_gnd Y_int)`. -/
theorem susceptanceSet_realizes_admittanceMatrix {N : ℕ} {G : SimpleGraph (Fin N)}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B ∈ susceptanceSet G) :
    ∃ (Y_gnd : Fin N → ℂ) (Y_int : Matrix (Fin N) (Fin N) ℂ) (hSymm : Y_int.IsSymm),
      bdrisGraph Y_int hSymm ≤ G ∧
        admittanceMatrix Y_gnd Y_int = Complex.I • B.map Complex.ofReal ∧
        ∀ Z₀ : ℝ, losslessScattering Z₀ B =
          scatteringMatrix (Z₀ : ℂ) (admittanceMatrix Y_gnd Y_int) := by
  let Y_gnd : Fin N → ℂ := fun n ↦ Complex.I * (∑ k : Fin N, (B n k : ℂ))
  let Y_int : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun n m ↦ if n = m then 0 else -Complex.I * (B n m : ℂ)
  have hSymm : Y_int.IsSymm := by
    ext n m
    simp only [transpose_apply, Y_int, Matrix.of_apply]
    by_cases hnm : m = n
    · subst hnm; simp
    · have hmn : n ≠ m := Ne.symm hnm
      have hBij : B n m = B m n := hB.1.apply m n
      simp [hnm, hmn, hBij]
  have hadm : admittanceMatrix Y_gnd Y_int = Complex.I • B.map Complex.ofReal := by
    ext n m
    by_cases hnm : n = m
    · subst hnm
      rw [admittanceMatrix_apply_self]
      have hsum : ∑ k ∈ Finset.univ.erase n, Y_int n k =
          -Complex.I * ∑ k ∈ Finset.univ.erase n, (B n k : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hnk : n ≠ k := (Finset.mem_erase.mp hk).1.symm
        simp [Y_int, hnk]
      have hsplit : ∑ k : Fin N, (B n k : ℂ) =
          (B n n : ℂ) + ∑ k ∈ Finset.univ.erase n, (B n k : ℂ) :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ (B n k : ℂ)) (Finset.mem_univ n)).symm
      simp only [Y_gnd, hsum, hsplit, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      ring
    · rw [admittanceMatrix_apply_of_ne Y_gnd Y_int hnm]
      simp [Y_int, hnm]
  refine ⟨Y_gnd, Y_int, hSymm, ?_, hadm, fun Z₀ ↦ by rw [hadm, losslessScattering]⟩
  intro n m ⟨hne, hnm⟩
  by_contra hnadj
  have hzero : B n m = 0 := hB.2 n m hnm hnadj
  exact hne (by simp [Y_int, hnm, hzero])

/-- **Section II–V Converse Bridge**: any lossless reciprocal network built from purely imaginary
ground admittances (`(Y_gnd n).re = 0`) and reciprocal purely imaginary interconnecting
admittances (`Y_int.IsSymm`, `(Y_int n m).re = 0`) whose circuit topology graph satisfies
`bdrisGraph Y_int hY_symm ≤ G` induces a real symmetric susceptance matrix
`B ∈ susceptanceSet G` satisfying `admittanceMatrix Y_gnd Y_int = Complex.I • B.map Complex.ofReal`.
-/
theorem admittanceMatrix_realizes_susceptance {N : ℕ} {G : SimpleGraph (Fin N)}
    (Y_gnd : Fin N → ℂ) (Y_int : Matrix (Fin N) (Fin N) ℂ) (hY_symm : Y_int.IsSymm)
    (hG : bdrisGraph Y_int hY_symm ≤ G)
    (hY_gnd : ∀ n : Fin N, (Y_gnd n).re = 0)
    (hY_int : ∀ n m : Fin N, (Y_int n m).re = 0) :
    ∃ B ∈ susceptanceSet G,
      admittanceMatrix Y_gnd Y_int = Complex.I • B.map Complex.ofReal ∧
      ∀ Z₀ : ℝ, scatteringMatrix (Z₀ : ℂ) (admittanceMatrix Y_gnd Y_int) =
        losslessScattering Z₀ B := by
  let b_gnd : Fin N → ℝ := fun n ↦ (Y_gnd n).im
  let b_int : Matrix (Fin N) (Fin N) ℝ := Y_int.map Complex.im
  have hb : b_int.IsSymm := by
    ext i j
    simp [b_int, hY_symm.apply i j]
  have hY_gnd_eq : Y_gnd = fun n ↦ Complex.I * (b_gnd n : ℂ) := by
    ext n
    apply Complex.ext <;> simp [b_gnd, hY_gnd n]
  have hY_int_eq : Y_int = Complex.I • b_int.map Complex.ofReal := by
    ext n m
    apply Complex.ext <;> simp [b_int, hY_int n m]
  let B : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun n m ↦
      if n = m then b_gnd n + ∑ k ∈ Finset.univ.erase n, b_int n k else -b_int n m
  have hB_symm : B.IsSymm := by
    ext n m
    simp only [transpose_apply, B, Matrix.of_apply]
    by_cases hnm : m = n
    · subst hnm; simp
    · have hmn : n ≠ m := Ne.symm hnm
      have hbij : b_int n m = b_int m n := hb.apply m n
      simp [hnm, hmn, hbij]
  have hB_mem : B ∈ susceptanceSet G := by
    refine ⟨hB_symm, fun n m hnm hnadj ↦ ?_⟩
    have hnedge : ¬ (bdrisGraph Y_int hY_symm).Adj n m := fun hadj ↦ hnadj (hG hadj)
    rw [bdrisGraph_adj, not_and_or] at hnedge
    have hzero : Y_int n m = 0 := by
      rcases hnedge with h | h
      · exact not_not.mp h
      · exact absurd hnm h
    have hbij : b_int n m = 0 := by
      simp [b_int, hzero]
    simp [B, hnm, hbij]
  have hEq : admittanceMatrix Y_gnd Y_int = Complex.I • B.map Complex.ofReal := by
    ext n m
    by_cases hnm : n = m
    · subst hnm
      rw [admittanceMatrix_apply_self, hY_gnd_eq, hY_int_eq]
      simp only [B, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_sum, mul_add, Finset.mul_sum]
    · rw [admittanceMatrix_apply_of_ne Y_gnd Y_int hnm, hY_int_eq]
      simp [B, hnm]
  refine ⟨B, hB_mem, hEq, fun Z₀ ↦ ?_⟩
  rw [losslessScattering, hEq]

private lemma neg_ofReal_isHermitian {N : ℕ} (Z₀ : ℝ) {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : B.IsSymm) :
    (-((Z₀ : ℂ) • B.map Complex.ofReal)).IsHermitian := by
  ext i j
  have hBij : B j i = B i j := hB.apply i j
  simp [hBij]

/-- Expresses `losslessScattering Z₀ B` via `TauCeti`'s `Matrix.cayley`:
`losslessScattering Z₀ B = Matrix.cayley (-((Z₀ : ℂ) • B.map Complex.ofReal))`. -/
theorem losslessScattering_eq_cayley {N : ℕ} (Z₀ : ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    losslessScattering Z₀ B = Matrix.cayley (-((Z₀ : ℂ) • B.map Complex.ofReal)) := by
  rw [losslessScattering, scatteringMatrix_eq_cayley]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply, smul_eq_mul]
  trans (Complex.I * Complex.I) * ((Z₀ : ℂ) * (B i j : ℂ))
  · ring
  · rw [Complex.I_mul_I]
    ring

/-- For every real symmetric susceptance matrix $\mathbf{B} = \mathbf{B}^T$ and real impedance
$Z_0 \in \mathbb{R}$, the Cayley-denominator $\mathbf{I} + j Z_0 \mathbf{B}$ is invertible
(`IsUnit det`), derived via `Matrix.IsHermitian.isUnit_det_one_sub_I_smul` from `TauCeti`. -/
theorem losslessScattering_isUnit_det {N : ℕ} (Z₀ : ℝ) {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : B.IsSymm) :
    IsUnit (1 + (Z₀ : ℂ) • (Complex.I • B.map Complex.ofReal)).det := by
  have hEq : 1 + (Z₀ : ℂ) • (Complex.I • B.map Complex.ofReal) =
      1 - Complex.I • (-((Z₀ : ℂ) • B.map Complex.ofReal)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [hEq]
  exact (neg_ofReal_isHermitian Z₀ hB).isUnit_det_one_sub_I_smul

/-- Any lossless reciprocal scattering matrix $\boldsymbol{\Theta}(\mathbf{B})$ with $Z_0 \in
\mathbb{R}$ and $\mathbf{B} = \mathbf{B}^T$ is symmetric
($\boldsymbol{\Theta}^T = \boldsymbol{\Theta}$). -/
theorem losslessScattering_isSymm {N : ℕ} (Z₀ : ℝ) {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : B.IsSymm) : (losslessScattering Z₀ B).IsSymm := by
  have hY : (Complex.I • B.map Complex.ofReal).IsSymm := by
    rw [Matrix.IsSymm, transpose_smul, ← transpose_map, hB.eq]
  exact scatteringMatrix_isSymm (Z₀ : ℂ) hY (losslessScattering_isUnit_det Z₀ hB)

/-- Any lossless reciprocal scattering matrix $\boldsymbol{\Theta}(\mathbf{B})$ with $Z_0 \in
\mathbb{R}$ and $\mathbf{B} = \mathbf{B}^T$ belongs to `Matrix.unitaryGroup (Fin N) ℂ`, derived
via `Matrix.IsHermitian.cayley_mem_unitaryGroup`. -/
theorem losslessScattering_mem_unitaryGroup {N : ℕ} (Z₀ : ℝ) {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : B.IsSymm) :
    losslessScattering Z₀ B ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [losslessScattering_eq_cayley]
  exact (neg_ofReal_isHermitian Z₀ hB).cayley_mem_unitaryGroup

/-- Any lossless reciprocal scattering matrix $\boldsymbol{\Theta}(\mathbf{B})$ with $Z_0 \in
\mathbb{R}$ and $\mathbf{B} = \mathbf{B}^T$ satisfies
$\boldsymbol{\Theta}^H \boldsymbol{\Theta} = \mathbf{I}$ and
$\boldsymbol{\Theta} \boldsymbol{\Theta}^H = \mathbf{I}$ (unitary / lossless multiport property).
-/
theorem losslessScattering_unitary {N : ℕ} (Z₀ : ℝ) {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : B.IsSymm) :
    (losslessScattering Z₀ B)ᴴ * losslessScattering Z₀ B = 1 ∧
      losslessScattering Z₀ B * (losslessScattering Z₀ B)ᴴ = 1 := by
  have hu := losslessScattering_mem_unitaryGroup Z₀ hB
  exact ⟨by simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hu,
    by simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hu⟩

/-- Feasibility predicate for the sum-rate maximization problem (Eqs. (6)–(10)) over precoder
$\mathbf{W}$ (using the canonical Frobenius norm constraint $\|\mathbf{W}\|_F^2 \le P_T$) and
lossless scattering matrix $\boldsymbol{\Theta}$ realizable by BD-RIS graph $G$. -/
@[expose]
def IsFeasibleBDRIS {M K N : ℕ} (G : SimpleGraph (Fin N)) (Z₀ P_T : ℝ)
    (W : Matrix (Fin M) (Fin K) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ‖W‖ ^ 2 ≤ P_T ∧ ∃ B ∈ susceptanceSet G, Θ = losslessScattering Z₀ B

/-- Definitional expansion of `IsFeasibleBDRIS`. -/
theorem isFeasibleBDRIS_def {M K N : ℕ} (G : SimpleGraph (Fin N)) (Z₀ P_T : ℝ)
    (W : Matrix (Fin M) (Fin K) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    IsFeasibleBDRIS G Z₀ P_T W Θ =
      (‖W‖ ^ 2 ≤ P_T ∧ ∃ B ∈ susceptanceSet G, Θ = losslessScattering Z₀ B) := rfl

/-- Graph monotonicity of BD-RIS feasibility: if $G_1 \le G_2$, every feasible $(\mathbf{W},
\boldsymbol{\Theta})$ for $G_1$ is feasible for $G_2$. -/
theorem IsFeasibleBDRIS.mono {M K N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)} (h : G₁ ≤ G₂)
    {Z₀ P_T : ℝ} {W : Matrix (Fin M) (Fin K) ℂ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hf : IsFeasibleBDRIS G₁ Z₀ P_T W Θ) :
    IsFeasibleBDRIS G₂ Z₀ P_T W Θ :=
  ⟨hf.1, hf.2.choose, susceptanceSet_mono h hf.2.choose_spec.1, hf.2.choose_spec.2⟩

/-- For any $P_T \ge 0$, the trivial zero precoder and zero susceptance $(\mathbf{0}, \mathbf{I})$
is always feasible for every BD-RIS graph $G$. -/
theorem isFeasibleBDRIS_zero_one {M K N : ℕ} (G : SimpleGraph (Fin N)) (Z₀ : ℝ) {P_T : ℝ}
    (hPT : 0 ≤ P_T) :
    IsFeasibleBDRIS G Z₀ P_T (0 : Matrix (Fin M) (Fin K) ℂ) 1 := by
  refine ⟨?_, 0, ⟨by simp [Matrix.IsSymm], fun _ _ _ _ ↦ rfl⟩, ?_⟩
  · simpa using hPT
  · simp [losslessScattering_def]

private lemma sum_norm_sq_vecMul_of_unitary {N : ℕ} (v : Fin N → ℂ)
    {Θ : Matrix (Fin N) (Fin N) ℂ} (hΘ : Θ * Θᴴ = 1) :
    ∑ n : Fin N, ‖Matrix.vecMul v Θ n‖ ^ 2 = ∑ n : Fin N, ‖v n‖ ^ 2 := by
  have hstar_dot : ∀ w : Fin N → ℂ, (star w ⬝ᵥ w).re = ∑ n : Fin N, ‖w n‖ ^ 2 := by
    intro w
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hdot : star (Matrix.vecMul v Θ) ⬝ᵥ Matrix.vecMul v Θ = star v ⬝ᵥ v := by
    calc star (Matrix.vecMul v Θ) ⬝ᵥ Matrix.vecMul v Θ
        = ∑ m : Fin N, (∑ i : Fin N, star (v i) * Θᴴ m i) * (∑ j : Fin N, v j * Θ j m) := by
          simp only [dotProduct, Pi.star_apply, Matrix.vecMul, star_sum, star_mul,
            conjTranspose_apply]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ i : Fin N, ∑ j : Fin N, star (v i) * ((Θ * Θᴴ) j i) * v j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
      _ = ∑ i : Fin N, ∑ j : Fin N, star (v i) * ((1 : Matrix (Fin N) (Fin N) ℂ) j i) * v j := by
          rw [hΘ]
      _ = star v ⬝ᵥ v := by
          simp [dotProduct, Matrix.one_apply]
  rw [← hstar_dot (Matrix.vecMul v Θ), hdot, hstar_dot v]

private lemma norm_sum_mul_sq_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ i : ι, a i * b i‖ ^ 2 ≤ (∑ i : ι, ‖a i‖ ^ 2) * (∑ i : ι, ‖b i‖ ^ 2) := by
  have htri : ‖∑ i : ι, a i * b i‖ ≤ ∑ i : ι, ‖a i‖ * ‖b i‖ := by
    refine (norm_sum_le Finset.univ fun i ↦ a i * b i).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ ‖a i‖) (fun i ↦ ‖b i‖)
  have hsq : ‖∑ i : ι, a i * b i‖ ^ 2 ≤ (∑ i : ι, ‖a i‖ * ‖b i‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (∑ i : ι, a i * b i),
      Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦
        mul_nonneg (norm_nonneg (a i)) (norm_nonneg (b i))]) htri
  exact hsq.trans hcs

/-- When $P_T \ge 0$ and $\sigma^2 > 0$, the achievable sum-rate set of a lossless BD-RIS with
graph $G$ is bounded above. -/
theorem bddAbove_sumRate_feasible {M K N : ℕ} (G : SimpleGraph (Fin N))
    (H_IT : Matrix (Fin N) (Fin M) ℂ) (h_RI : Fin K → Fin N → ℂ)
    (Z₀ : ℝ) {P_T sigmaSq : ℝ} (hσ : 0 < sigmaSq) :
    BddAbove
      {r : ℝ | ∃ W Θ, IsFeasibleBDRIS G Z₀ P_T W Θ ∧ r = sumRate H_IT h_RI sigmaSq W Θ} := by
  let C_h : Fin K → ℝ := fun k ↦
    (∑ n : Fin N, ‖h_RI k n‖ ^ 2) * (∑ n : Fin N, ∑ m : Fin M, ‖H_IT n m‖ ^ 2)
  let bound : ℝ :=
    ∑ k : Fin K, Real.logb 2 (1 + C_h k * (max P_T 0) / sigmaSq)
  refine ⟨bound, ?_⟩
  rintro _ ⟨W, Θ, ⟨hW, B, hB, rfl⟩, rfl⟩
  have hΘ_unitary : losslessScattering Z₀ B * (losslessScattering Z₀ B)ᴴ = 1 :=
    (losslessScattering_unitary Z₀ hB.1).2
  rw [sumRate_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsinr_le :
      sinr H_IT h_RI sigmaSq W (losslessScattering Z₀ B) k ≤ C_h k * max P_T 0 / sigmaSq := by
    rw [sinr_def]
    let h_k := effectiveChannel (h_RI k) (losslessScattering Z₀ B) H_IT
    have hnum_le_hkW : ‖Matrix.vecMul h_k W k‖ ^ 2 ≤
        (∑ m : Fin M, ‖h_k m‖ ^ 2) * (∑ m : Fin M, ‖W m k‖ ^ 2) :=
      norm_sum_mul_sq_le h_k (fun m ↦ W m k)
    have hW_col : ∑ m : Fin M, ‖W m k‖ ^ 2 ≤ max P_T 0 := by
      have h1 : ∑ m : Fin M, ‖W m k‖ ^ 2 ≤ ∑ m : Fin M, ∑ j : Fin K, ‖W m j‖ ^ 2 :=
        Finset.sum_le_sum fun m _ ↦
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖W m j‖)) (Finset.mem_univ k)
      rw [← frobenius_norm_sq_eq_sum_norm_sq W] at h1
      exact h1.trans (hW.trans (le_max_left P_T 0))
    have h_hk_norm : ∑ m : Fin M, ‖h_k m‖ ^ 2 ≤ C_h k := by
      let u := Matrix.vecMul (h_RI k) (losslessScattering Z₀ B)
      have hu_norm : ∑ n : Fin N, ‖u n‖ ^ 2 = ∑ n : Fin N, ‖h_RI k n‖ ^ 2 :=
        sum_norm_sq_vecMul_of_unitary (h_RI k) hΘ_unitary
      have hterm : ∀ m : Fin M, ‖h_k m‖ ^ 2 ≤
          (∑ n : Fin N, ‖u n‖ ^ 2) * (∑ n : Fin N, ‖H_IT n m‖ ^ 2) := fun m ↦ by
        change ‖∑ n : Fin N, u n * H_IT n m‖ ^ 2 ≤ _
        exact norm_sum_mul_sq_le u (fun n ↦ H_IT n m)
      calc ∑ m : Fin M, ‖h_k m‖ ^ 2
          ≤ ∑ m : Fin M, (∑ n : Fin N, ‖u n‖ ^ 2) * (∑ n : Fin N, ‖H_IT n m‖ ^ 2) :=
            Finset.sum_le_sum fun m _ ↦ hterm m
        _ = (∑ n : Fin N, ‖u n‖ ^ 2) * ∑ m : Fin M, ∑ n : Fin N, ‖H_IT n m‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = C_h k := by
            rw [hu_norm, Finset.sum_comm]
    have hnum_le : ‖Matrix.vecMul h_k W k‖ ^ 2 ≤ C_h k * max P_T 0 :=
      hnum_le_hkW.trans (mul_le_mul h_hk_norm hW_col
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hden_ge : sigmaSq ≤ (∑ i ∈ Finset.univ.erase k,
        ‖Matrix.vecMul h_k W i‖ ^ 2) + sigmaSq :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hdiv1 : ‖Matrix.vecMul h_k W k‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase k, ‖Matrix.vecMul h_k W i‖ ^ 2) + sigmaSq) ≤
        ‖Matrix.vecMul h_k W k‖ ^ 2 / sigmaSq :=
      div_le_div_of_nonneg_left (sq_nonneg _) hσ hden_ge
    exact hdiv1.trans (div_le_div_of_nonneg_right hnum_le hσ.le)
  have h1_pos : 0 < 1 + sinr H_IT h_RI sigmaSq W (losslessScattering Z₀ B) k := by
    have hs := sinr_nonneg H_IT h_RI hσ W (losslessScattering Z₀ B) k
    linarith
  exact Real.logb_le_logb_of_le (by norm_num) h1_pos (by linarith)

/-- **Maximum Achievable Sum Rate (Eqs. (6)–(10))**: supremum of `sumRate` over all feasible pairs
`(W, Θ)` satisfying `IsFeasibleBDRIS G Z₀ P_T W Θ`. -/
@[expose]
noncomputable def maxAchievableSumRate {M K N : ℕ} (G : SimpleGraph (Fin N))
    (H_IT : Matrix (Fin N) (Fin M) ℂ) (h_RI : Fin K → Fin N → ℂ)
    (Z₀ P_T sigmaSq : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ W Θ, IsFeasibleBDRIS G Z₀ P_T W Θ ∧ r = sumRate H_IT h_RI sigmaSq W Θ}

/-- Definitional expansion of `maxAchievableSumRate`. -/
theorem maxAchievableSumRate_def {M K N : ℕ} (G : SimpleGraph (Fin N))
    (H_IT : Matrix (Fin N) (Fin M) ℂ) (h_RI : Fin K → Fin N → ℂ)
    (Z₀ P_T sigmaSq : ℝ) :
    maxAchievableSumRate G H_IT h_RI Z₀ P_T sigmaSq =
      sSup {r : ℝ | ∃ W Θ, IsFeasibleBDRIS G Z₀ P_T W Θ ∧ r = sumRate H_IT h_RI sigmaSq W Θ} :=
  rfl

/-- **Sum-Rate Monotonicity Across BD-RIS Architectures**: if $G_1 \le G_2$ (e.g. single-connected
$\le$ tree-connected $\le$ maximal-planar-connected $\le$ band-connected $\le$ fully-connected),
and $P_T \ge 0$, $\sigma^2 > 0$, then `maxAchievableSumRate G₁ ≤ maxAchievableSumRate G₂`. -/
theorem maxAchievableSumRate_mono {M K N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)} (h : G₁ ≤ G₂)
    (H_IT : Matrix (Fin N) (Fin M) ℂ) (h_RI : Fin K → Fin N → ℂ)
    (Z₀ : ℝ) {P_T sigmaSq : ℝ} (hPT : 0 ≤ P_T) (hσ : 0 < sigmaSq) :
    maxAchievableSumRate G₁ H_IT h_RI Z₀ P_T sigmaSq ≤
      maxAchievableSumRate G₂ H_IT h_RI Z₀ P_T sigmaSq := by
  rw [maxAchievableSumRate_def, maxAchievableSumRate_def]
  refine csSup_le_csSup (bddAbove_sumRate_feasible G₂ H_IT h_RI Z₀ hσ) ?_ ?_
  · exact ⟨_, 0, 1, isFeasibleBDRIS_zero_one G₁ Z₀ hPT, rfl⟩
  · rintro r ⟨W, Θ, hf, rfl⟩
    exact ⟨W, Θ, hf.mono h, rfl⟩

end SumRateModel

/-! ### 2. Exact Circuit Complexity Formulas (Section V-B) -/

section CircuitComplexityFormulas

/-- **Single-Connected RIS Circuit Complexity (Section V-B)**: $N$ tunable admittance components. -/
theorem circuitComplexity_singleConnectedGraph (N : ℕ) :
    circuitComplexity (singleConnectedGraph N) = N := by
  rw [circuitComplexity_def, singleConnectedGraph_def, edgeSet_bot, Set.ncard_empty, zero_add]

/-- A finite tree `T` on $N \ge 1$ vertices has $N - 1$ edges (`edgeFinset.card = N - 1`), and hence
circuit complexity `2 * N - 1`. -/
theorem circuitComplexity_of_isTree {N : ℕ} (hN : 1 ≤ N) {T : SimpleGraph (Fin N)}
    (hT : T.IsTree) :
    circuitComplexity T = 2 * N - 1 := by
  classical
  have hedge := hT.card_edgeFinset
  rw [Fintype.card_fin] at hedge
  rw [circuitComplexity_eq_card_edgeFinset_add]
  omega

/-- **Fully-Connected RIS Circuit Complexity (Section V-B)**: $N(N + 1)/2$ tunable admittance
components ($N(N - 1)/2$ interconnections plus $N$ ground admittances). -/
theorem circuitComplexity_fullyConnectedGraph (N : ℕ) :
    circuitComplexity (fullyConnectedGraph N) = N * (N + 1) / 2 := by
  classical
  have hsum := (fullyConnectedGraph N).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin N, (fullyConnectedGraph N).degree v = N - 1 := by
    intro v
    rw [← (fullyConnectedGraph N).card_neighborFinset_eq_degree]
    have heq : (fullyConnectedGraph N).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [fullyConnectedGraph_adj, ne_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hsum_deg : ∑ v : Fin N, (fullyConnectedGraph N).degree v = N * (N - 1) := by
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum_deg] at hsum
  have hedge : (fullyConnectedGraph N).edgeFinset.card = N * (N - 1) / 2 := by
    have : 2 * (fullyConnectedGraph N).edgeFinset.card = N * (N - 1) := hsum.symm
    omega
  rw [circuitComplexity_eq_card_edgeFinset_add, hedge]
  have h2 : 2 * (N * (N - 1) / 2 + N) = N * (N + 1) := by
    have hdiv : 2 * (N * (N - 1) / 2) = N * (N - 1) := by
      have hmul : N * (N - 1) = 2 * (fullyConnectedGraph N).edgeFinset.card := hsum
      omega
    rcases N with _ | N
    · simp
    · simp only [Nat.add_sub_cancel] at hdiv ⊢
      linarith
  omega

/-- Exact edge count of `bandConnectedGraph Q N` for $Q \le N$:
$|E| = Q (2N - Q - 1) / 2$ (summing the upper-diagonal edges $|m - n| \in \{1, \dots, Q\}$). -/
theorem card_edgeFinset_bandConnectedGraph {Q N : ℕ} (hQN : Q ≤ N) :
    (bandConnectedGraph Q N).edgeFinset.card = Q * (2 * N - Q - 1) / 2 := by
  classical
  have htwo : 2 * (bandConnectedGraph Q N).edgeFinset.card = Q * (2 * N - Q - 1) := by
    induction Q with
    | zero =>
      have h0 : (bandConnectedGraph 0 N).edgeFinset = ∅ := by
        ext e
        induction e using Sym2.ind with | _ u v =>
        simp [mem_edgeFinset, bandConnectedGraph_zero]
      rw [h0, Finset.card_empty]
      simp
    | succ Q ih =>
      have ih' := ih (Nat.le_of_succ_le hQN)
      let f : Fin (N - (Q + 1)) → Sym2 (Fin N) := fun i ↦
        s(⟨i.val, by omega⟩, ⟨i.val + (Q + 1), by omega⟩)
      have hf_inj : Function.Injective f := by
        intro i j hEq
        change s((⟨i.val, by omega⟩ : Fin N), (⟨i.val + (Q + 1), by omega⟩ : Fin N)) =
            s(⟨j.val, by omega⟩, ⟨j.val + (Q + 1), by omega⟩) at hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hv := congrArg Fin.val h1
          exact Fin.ext hv
        · have hv1 := congrArg Fin.val h1
          have hv2 := congrArg Fin.val h2
          dsimp at hv1 hv2
          omega
      let newEdges : Finset (Sym2 (Fin N)) := Finset.univ.image f
      have hpart : (bandConnectedGraph (Q + 1) N).edgeFinset =
          (bandConnectedGraph Q N).edgeFinset ∪ newEdges := by
        ext e
        induction e using Sym2.ind with | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, bandConnectedGraph_adj, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and, newEdges, f]
        constructor
        · rintro ⟨hne, h1, h2⟩
          by_cases hle : u.val ≤ v.val + Q ∧ v.val ≤ u.val + Q
          · exact Or.inl ⟨hne, hle.1, hle.2⟩
          · right
            have hdiff : u.val = v.val + (Q + 1) ∨ v.val = u.val + (Q + 1) := by omega
            rcases hdiff with h | h
            · refine ⟨⟨v.val, by omega⟩, ?_⟩
              rw [Sym2.eq_iff]
              exact Or.inr ⟨Fin.ext rfl, Fin.ext h.symm⟩
            · refine ⟨⟨u.val, by omega⟩, ?_⟩
              rw [Sym2.eq_iff]
              exact Or.inl ⟨Fin.ext rfl, Fin.ext h.symm⟩
        · rintro (⟨hne, h1, h2⟩ | ⟨i, hEq⟩)
          · exact ⟨hne, by omega, by omega⟩
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              dsimp at hv1 hv2
              exact ⟨Fin.ext_iff.ne.mpr (by omega), by omega, by omega⟩
            · have hv1 := congrArg Fin.val h1
              have hv2 := congrArg Fin.val h2
              dsimp at hv1 hv2
              exact ⟨Fin.ext_iff.ne.mpr (by omega), by omega, by omega⟩
      have hdisj : Disjoint (bandConnectedGraph Q N).edgeFinset newEdges := by
        rw [Finset.disjoint_left]
        intro e he hnew
        simp only [newEdges, Finset.mem_image, Finset.mem_univ, true_and, f] at hnew
        rcases hnew with ⟨i, rfl⟩
        simp only [mem_edgeFinset, mem_edgeSet, bandConnectedGraph_adj] at he
        omega
      have hnew_card : newEdges.card = N - (Q + 1) := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      rw [hpart, Finset.card_union_of_disjoint hdisj, hnew_card]
      have hmul : (Q + 1) * (2 * N - (Q + 1) - 1) =
          Q * (2 * N - Q - 1) + 2 * (N - (Q + 1)) := by
        have h3 : 2 * N - (Q + 1) - 1 = 2 * N - Q - 2 := by omega
        have h4 : 2 * N - Q - 1 = (2 * N - Q - 2) + 1 := by omega
        have h5 : 2 * (N - (Q + 1)) = (2 * N - Q - 2) - Q := by omega
        rw [h3, h4, h5]
        have hle : Q ≤ 2 * N - Q - 2 := by omega
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, one_mul]
        omega
      omega
  omega

/-- **$Q$-Band-Connected RIS Circuit Complexity (Section V-B)**: for $Q \le N$,
`circuitComplexity (bandConnectedGraph Q N) = (Q + 1) * (2 * N - Q) / 2`. -/
theorem circuitComplexity_bandConnectedGraph {Q N : ℕ} (hQN : Q ≤ N) :
    circuitComplexity (bandConnectedGraph Q N) = (Q + 1) * (2 * N - Q) / 2 := by
  rw [circuitComplexity_eq_card_edgeFinset_add, card_edgeFinset_bandConnectedGraph hQN]
  have htwo : 2 * (Q * (2 * N - Q - 1) / 2 + N) = (Q + 1) * (2 * N - Q) := by
    have hdiv : 2 * (Q * (2 * N - Q - 1) / 2) = Q * (2 * N - Q - 1) := by
      have heven : Even (Q * (2 * N - Q - 1)) := by
        rcases Nat.even_or_odd Q with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (2 * N - (k + k) - 1), by ring⟩
        · have hdiff : Even (2 * N - (2 * k + 1) - 1) := ⟨N - k - 1, by omega⟩
          exact hdiff.mul_left _
      rcases heven with ⟨m, hm⟩
      omega
    have hq1 : Q + 1 ≤ 2 * N ∨ Q = 0 := by omega
    rcases hq1 with hle | rfl
    · have h1 : Q * (2 * N - Q - 1) + 2 * N = (Q + 1) * (2 * N - Q) := by
        have hq : 1 ≤ 2 * N - Q := by omega
        have hq' : Q + 1 ≤ 2 * N := hle
        zify [hQN, hq, hq', show Q ≤ 2 * N from by omega]
        ring
      omega
    · simp
  omega

/-- **Section V-B Specialization ($Q = 7$, $N \ge 7$)**: for $N \ge 7$, the $7$-band-connected RIS
has circuit complexity `8 * N - 28`. -/
theorem circuitComplexity_bandConnectedGraph_seven {N : ℕ} (hN : 7 ≤ N) :
    circuitComplexity (bandConnectedGraph 7 N) = 8 * N - 28 := by
  rw [circuitComplexity_bandConnectedGraph hN]
  omega

/-- **Section V-B Circuit Complexity Hierarchy**: for every $N \ge 8$, any tree $T$ on `Fin N` and
any maximal-planar-connected architecture `arch` satisfy the exact complexity ordering:
single-connected ($N$) $<$ tree-connected ($2N - 1$) $<$ maximal-planar ($4N - 6$)
$<$ $7$-band-connected ($8N - 28$) $\le$ fully-connected ($N(N+1)/2$). -/
theorem circuitComplexity_hierarchy {N : ℕ} (hN : 8 ≤ N) {T : SimpleGraph (Fin N)}
    (hT : T.IsTree) {arch : ∀ k : ℕ, SimpleGraph (Fin k)}
    (hmax : IsMaximalPlanarConnectedFamily arch) :
    circuitComplexity (singleConnectedGraph N) < circuitComplexity T ∧
      circuitComplexity T < circuitComplexity (arch N) ∧
      circuitComplexity (arch N) < circuitComplexity (bandConnectedGraph 7 N) ∧
      circuitComplexity (bandConnectedGraph 7 N) ≤ circuitComplexity (fullyConnectedGraph N) := by
  rw [circuitComplexity_singleConnectedGraph, circuitComplexity_of_isTree (by omega) hT,
    hmax.circuitComplexity_eq (by omega), circuitComplexity_bandConnectedGraph_seven (by omega),
    circuitComplexity_fullyConnectedGraph]
  refine ⟨by omega, by omega, by omega, ?_⟩
  have h1 : 2 * (8 * N - 28) ≤ N * (N + 1) := by
    zify [show 4 ≤ N from by omega, show 28 ≤ 8 * N from by omega]
    nlinarith
  omega

end CircuitComplexityFormulas

/-! ### 3. Joint Intended-Domain Non-Vacuity Check (Section V-B Baseline System) -/

section IntendedDomainNonVacuity

private def graphLaplacian {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun n m ↦
    if n = m then ∑ k : Fin N, if G.Adj n k then (1 : ℝ) else 0
    else if G.Adj n m then -1 else 0

private lemma graphLaplacian_mem {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    graphLaplacian G ∈ susceptanceSet G := by
  refine ⟨?_, fun n m hnm hnadj ↦ by simp [graphLaplacian, hnm, hnadj]⟩
  ext n m
  simp only [transpose_apply, graphLaplacian, Matrix.of_apply]
  by_cases hnm : m = n
  · subst hnm; simp
  · have hmn : n ≠ m := Ne.symm hnm
    have hadj : G.Adj n m ↔ G.Adj m n := G.adj_comm n m
    simp [hnm, hmn, hadj]

private lemma graphLaplacian_ne_zero_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {n m : Fin N} (hnm : n ≠ m) :
    graphLaplacian G n m ≠ 0 ↔ G.Adj n m := by
  simp only [graphLaplacian, Matrix.of_apply, hnm, ↓reduceIte]
  split_ifs with hadj
  · exact iff_of_true (by norm_num) hadj
  · exact iff_of_false (by norm_num) hadj

private lemma graphLaplacian_mulVec_one {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (graphLaplacian G) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext n
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, graphLaplacian, Matrix.of_apply]
  have hdiag : (∑ k : Fin N, if G.Adj n k then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.univ.erase n, if G.Adj n k then (1 : ℝ) else 0 := by
    have h0 := (Finset.add_sum_erase Finset.univ (fun k ↦ if G.Adj n k then (1 : ℝ) else 0)
      (Finset.mem_univ n)).symm
    have hirr : ¬ G.Adj n n := G.loopless.irrefl n
    simpa [hirr] using h0
  have hoff : (∑ m : Fin N, if n = m then ∑ k : Fin N, if G.Adj n k then (1 : ℝ) else 0
      else if G.Adj n m then -1 else 0) =
      (∑ k : Fin N, if G.Adj n k then (1 : ℝ) else 0) +
        ∑ m ∈ Finset.univ.erase n, (if G.Adj n m then (-1 : ℝ) else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hnm : n ≠ m := (Finset.mem_erase.mp hm).1.symm
    simp [hnm]
  rw [hoff, hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  split_ifs <;> norm_num

private lemma vecMul_losslessScattering_one_of_mulVec_zero {N : ℕ} (Z₀ : ℝ)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) (hzero : B *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    Matrix.vecMul (fun _ ↦ (1 : ℂ)) (losslessScattering Z₀ B) = fun _ ↦ 1 := by
  let v1 : Fin N → ℂ := fun _ ↦ 1
  let S : Matrix (Fin N) (Fin N) ℂ := (Z₀ : ℂ) • (Complex.I • B.map Complex.ofReal)
  have hS_mulVec : S *ᵥ v1 = 0 := by
    ext n
    have hn : ((B *ᵥ (fun _ ↦ (1 : ℝ))) n : ℂ) = 0 := by
      simpa using congrArg (fun f : Fin N → ℝ ↦ (f n : ℂ)) hzero
    simp only [S, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      v1, mul_one, Pi.zero_apply] at hn ⊢
    rw [← Finset.mul_sum]
    simpa [← Finset.mul_sum] using congrArg ((Z₀ : ℂ) * Complex.I * ·) hn
  have h1S_plus : (1 + S) *ᵥ v1 = v1 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hS_mulVec, add_zero]
  have h1S_minus : (1 - S) *ᵥ v1 = v1 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hS_mulVec, sub_zero]
  have hU : IsUnit (1 + S).det := losslessScattering_isUnit_det Z₀ hB
  have hinv_mulVec : (1 + S)⁻¹ *ᵥ v1 = v1 := by
    calc (1 + S)⁻¹ *ᵥ v1
        = (1 + S)⁻¹ *ᵥ ((1 + S) *ᵥ v1) := by rw [h1S_plus]
      _ = ((1 + S)⁻¹ * (1 + S)) *ᵥ v1 := Matrix.mulVec_mulVec _ _ _
      _ = (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ v1 := by rw [Matrix.nonsing_inv_mul _ hU]
      _ = v1 := Matrix.one_mulVec v1
  have hΘ_mulVec : losslessScattering Z₀ B *ᵥ v1 = v1 := by
    rw [losslessScattering_def]
    change ((1 + S)⁻¹ * (1 - S)) *ᵥ v1 = v1
    rw [← Matrix.mulVec_mulVec, h1S_minus, hinv_mulVec]
  have hSymm : (losslessScattering Z₀ B).IsSymm := losslessScattering_isSymm Z₀ hB
  rw [← Matrix.mulVec_transpose, hSymm.eq]
  exact hΘ_mulVec

/-- **Joint Intended-Domain Witness ($M = 4, K = 4, N = 8, Z_0 = 50\;\Omega, P_T = 10\;\mathrm{dBm},
\sigma^2 = -80\;\mathrm{dBm}$)**: on the baseline multi-user MISO system from Section V-B with
$P_T = 0.01\;\mathrm{W}$ and $\sigma^2 = 10^{-11}\;\mathrm{W}$, nonzero graph-Laplacian
susceptances $\mathbf{B}_1, \mathbf{B}_2, \mathbf{B}_3$ realizing the exact edge sets of
`example1Graph 8`, `example2Graph 8`, and `example3Graph 8` satisfy feasibility under the
Frobenius norm constraint $\|\mathbf{W}\|_F^2 \le P_T$, circuit complexity $26$, lossless unitarity,
and strictly positive achievable sum rate across all three architectures. -/
theorem intendedDomain_sumRate_nonvacuous :
    let M : ℕ := 4
    let K : ℕ := 4
    let N : ℕ := 8
    let P_T : ℝ := (1 : ℝ) / 100
    let sigmaSq : ℝ := (1 : ℝ) / 10 ^ 11
    let H_IT : Matrix (Fin N) (Fin M) ℂ := Matrix.of fun n m ↦ if n.val = m.val then 1 else 0
    let h_RI : Fin K → Fin N → ℂ := fun k _ ↦ if k.val = 0 then 1 else 0
    let W : Matrix (Fin M) (Fin K) ℂ := ((1 / 20 : ℝ) : ℂ) • 1
    ∃ B₁ B₂ B₃ : Matrix (Fin N) (Fin N) ℝ,
      let Θ₁ := losslessScattering (50 : ℝ) B₁
      let Θ₂ := losslessScattering (50 : ℝ) B₂
      let Θ₃ := losslessScattering (50 : ℝ) B₃
      (example1Graph N).IsTopologicallyPlanar ∧
      (example2Graph N).IsTopologicallyPlanar ∧
      (example3Graph N).IsTopologicallyPlanar ∧
      circuitComplexity (example1Graph N) = 26 ∧
      circuitComplexity (example2Graph N) = 26 ∧
      circuitComplexity (example3Graph N) = 26 ∧
      (∀ n m : Fin N, n ≠ m → (B₁ n m ≠ 0 ↔ (example1Graph N).Adj n m)) ∧
      (∀ n m : Fin N, n ≠ m → (B₂ n m ≠ 0 ↔ (example2Graph N).Adj n m)) ∧
      (∀ n m : Fin N, n ≠ m → (B₃ n m ≠ 0 ↔ (example3Graph N).Adj n m)) ∧
      B₁ ≠ 0 ∧ B₂ ≠ 0 ∧ B₃ ≠ 0 ∧
      IsFeasibleBDRIS (example1Graph N) 50 P_T W Θ₁ ∧
      IsFeasibleBDRIS (example2Graph N) 50 P_T W Θ₂ ∧
      IsFeasibleBDRIS (example3Graph N) 50 P_T W Θ₃ ∧
      0 < maxAchievableSumRate (example1Graph N) H_IT h_RI 50 P_T sigmaSq ∧
      0 < maxAchievableSumRate (example2Graph N) H_IT h_RI 50 P_T sigmaSq ∧
      0 < maxAchievableSumRate (example3Graph N) H_IT h_RI 50 P_T sigmaSq := by
  intro M K N P_T sigmaSq H_IT h_RI W
  let B₁ : Matrix (Fin N) (Fin N) ℝ := graphLaplacian (example1Graph N)
  let B₂ : Matrix (Fin N) (Fin N) ℝ := graphLaplacian (example2Graph N)
  let B₃ : Matrix (Fin N) (Fin N) ℝ := graphLaplacian (example3Graph N)
  refine ⟨B₁, B₂, B₃, ?_⟩
  dsimp only
  let Θ₁ := losslessScattering (50 : ℝ) B₁
  let Θ₂ := losslessScattering (50 : ℝ) B₂
  let Θ₃ := losslessScattering (50 : ℝ) B₃
  have hσ : 0 < sigmaSq := by norm_num [sigmaSq]
  have hW : ‖W‖ ^ 2 ≤ P_T := by
    rw [frobenius_norm_sq_eq_sum_norm_sq W]
    have hsum : ∑ m : Fin 4, ∑ k : Fin 4,
        ‖(((1 / 20 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) m k‖ ^ 2 = (1 : ℝ) / 100 := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      norm_num [Fin.sum_univ_four]
    exact hsum.le
  have hB₁_mem : B₁ ∈ susceptanceSet (example1Graph N) := graphLaplacian_mem _
  have hB₂_mem : B₂ ∈ susceptanceSet (example2Graph N) := graphLaplacian_mem _
  have hB₃_mem : B₃ ∈ susceptanceSet (example3Graph N) := graphLaplacian_mem _
  have hfeas₁ : IsFeasibleBDRIS (example1Graph N) 50 P_T W Θ₁ := ⟨hW, B₁, hB₁_mem, rfl⟩
  have hfeas₂ : IsFeasibleBDRIS (example2Graph N) 50 P_T W Θ₂ := ⟨hW, B₂, hB₂_mem, rfl⟩
  have hfeas₃ : IsFeasibleBDRIS (example3Graph N) 50 P_T W Θ₃ := ⟨hW, B₃, hB₃_mem, rfl⟩
  have hB₁_ne : B₁ ≠ 0 := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    have hadj : (example1Graph 8).Adj 0 1 := by
      rw [example1Graph_adj]
      exact ⟨by decide, by decide, by decide⟩
    exact (graphLaplacian_ne_zero_iff (example1Graph 8) (by decide)).mpr hadj h01
  have hB₂_ne : B₂ ≠ 0 := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    have hadj : (example2Graph 8).Adj 0 1 := by
      rw [example2Graph_adj]
      exact ⟨by decide, Or.inl rfl⟩
    exact (graphLaplacian_ne_zero_iff (example2Graph 8) (by decide)).mpr hadj h01
  have hB₃_ne : B₃ ≠ 0 := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    have hadj : (example3Graph 8).Adj 0 1 := by
      rw [example3Graph_adj]
      exact ⟨by decide, Or.inl (by decide)⟩
    exact (graphLaplacian_ne_zero_iff (example3Graph 8) (by decide)).mpr hadj h01
  have hrate_pos_of : ∀ Θ : Matrix (Fin N) (Fin N) ℂ,
      Matrix.vecMul (fun _ ↦ (1 : ℂ)) Θ = (fun _ ↦ 1) →
      0 < sumRate H_IT h_RI sigmaSq W Θ := by
    intro Θ hΘ
    have heff0 : effectiveChannel (h_RI 0) Θ H_IT = fun _ ↦ 1 := by
      rw [effectiveChannel_def]
      have hri0 : h_RI 0 = fun _ ↦ 1 := by ext n; simp [h_RI]
      rw [hri0, hΘ]
      ext m
      simp only [Matrix.vecMul, dotProduct, one_mul, H_IT, Matrix.of_apply]
      have hm : (⟨m.val, by omega⟩ : Fin 8) ∈ (Finset.univ : Finset (Fin 8)) := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨m.val, by omega⟩]
      · simp
      · intro n _ hne
        have hval : n.val ≠ m.val := fun h ↦ hne (Fin.ext h)
        simp [hval]
      · intro hm'; exact absurd hm hm'
    have hvecW : ∀ j : Fin 4,
        Matrix.vecMul (effectiveChannel (h_RI 0) Θ H_IT) W j = (1 / 20 : ℂ) :=
      fun j ↦ by
        rw [heff0]
        simp only [W, Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          one_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        norm_num
    have hsinr0 : 0 < sinr H_IT h_RI sigmaSq W Θ 0 := by
      rw [sinr_def, hvecW 0]
      have hnum : (0 : ℝ) < ‖((1 / 20 : ℂ))‖ ^ 2 := by norm_num
      have hden : 0 < (∑ i ∈ Finset.univ.erase (0 : Fin 4),
          ‖Matrix.vecMul (effectiveChannel (h_RI 0) Θ H_IT) W i‖ ^ 2) + sigmaSq :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ
      exact div_pos hnum hden
    have hlog0 : 0 < Real.logb 2 (1 + sinr H_IT h_RI sigmaSq W Θ 0) :=
      Real.logb_pos (by norm_num) (by linarith)
    have hle : Real.logb 2 (1 + sinr H_IT h_RI sigmaSq W Θ 0) ≤
        sumRate H_IT h_RI sigmaSq W Θ := by
      rw [sumRate_def]
      exact Finset.single_le_sum (f := fun k : Fin 4 ↦
        Real.logb 2 (1 + sinr H_IT h_RI sigmaSq W Θ k))
        (fun k _ ↦ Real.logb_nonneg (by norm_num) (by linarith [sinr_nonneg H_IT h_RI hσ W Θ k]))
        (Finset.mem_univ (0 : Fin 4))
    exact lt_of_lt_of_le hlog0 hle
  have hΘ₁ : Matrix.vecMul (fun _ ↦ (1 : ℂ)) Θ₁ = fun _ ↦ 1 :=
    vecMul_losslessScattering_one_of_mulVec_zero 50 hB₁_mem.1 (graphLaplacian_mulVec_one _)
  have hΘ₂ : Matrix.vecMul (fun _ ↦ (1 : ℂ)) Θ₂ = fun _ ↦ 1 :=
    vecMul_losslessScattering_one_of_mulVec_zero 50 hB₂_mem.1 (graphLaplacian_mulVec_one _)
  have hΘ₃ : Matrix.vecMul (fun _ ↦ (1 : ℂ)) Θ₃ = fun _ ↦ 1 :=
    vecMul_losslessScattering_one_of_mulVec_zero 50 hB₃_mem.1 (graphLaplacian_mulVec_one _)
  have hmax₁ : 0 < maxAchievableSumRate (example1Graph N) H_IT h_RI 50 P_T sigmaSq :=
    lt_of_lt_of_le (hrate_pos_of Θ₁ hΘ₁)
      (le_csSup (bddAbove_sumRate_feasible (example1Graph N) H_IT h_RI 50 hσ)
        ⟨W, Θ₁, hfeas₁, rfl⟩)
  have hmax₂ : 0 < maxAchievableSumRate (example2Graph N) H_IT h_RI 50 P_T sigmaSq :=
    lt_of_lt_of_le (hrate_pos_of Θ₂ hΘ₂)
      (le_csSup (bddAbove_sumRate_feasible (example2Graph N) H_IT h_RI 50 hσ)
        ⟨W, Θ₂, hfeas₂, rfl⟩)
  have hmax₃ : 0 < maxAchievableSumRate (example3Graph N) H_IT h_RI 50 P_T sigmaSq :=
    lt_of_lt_of_le (hrate_pos_of Θ₃ hΘ₃)
      (le_csSup (bddAbove_sumRate_feasible (example3Graph N) H_IT h_RI 50 hσ)
        ⟨W, Θ₃, hfeas₃, rfl⟩)
  exact ⟨examples_fin8_circuitComplexity.1,
    examples_fin8_circuitComplexity.2.2.1,
    examples_fin8_circuitComplexity.2.2.2.2.1,
    examples_fin8_circuitComplexity.2.1,
    examples_fin8_circuitComplexity.2.2.2.1,
    examples_fin8_circuitComplexity.2.2.2.2.2,
    fun _ _ hnm ↦ graphLaplacian_ne_zero_iff (example1Graph N) hnm,
    fun _ _ hnm ↦ graphLaplacian_ne_zero_iff (example2Graph N) hnm,
    fun _ _ hnm ↦ graphLaplacian_ne_zero_iff (example3Graph N) hnm,
    hB₁_ne, hB₂_ne, hB₃_ne,
    hfeas₁, hfeas₂, hfeas₃,
    hmax₁, hmax₂, hmax₃⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2601_03831
