module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2610_24191.SDPRelaxation
public import Papers.arxiv_2610_24191.Synchronization

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Spectral and Semidefinite Relaxations for Cyclic Group Actions

Formalization of Section 4.4 (`sec:cyclic`, `Relaxations.tex:422-527`) of Mixon, Needham, and
Willey, *Certifiably Correct Fréchet Means in Orbit Spaces* (`arXiv:2610.24191v2`), under standard
Lean axioms:
* Unitary diagonalization $g = U D U^*$, data slices $\mathcal{Z}_m$, `eqn:cyclic_frechet`, and
  specialization to $\{\pm I_d\}$.
* Spectral relaxation (`sec:cyclic_spectral_algo`): `cyclicModeSliceSum`, rank-$\le 1$ property
  for $p = 1$, DFT modes `dftMode`, pairwise score `cyclicPairScore`, and synchronization matrix
  `cyclicSyncMatrix`.
* Cyclic Fréchet mean SDP (`eqn:cyclic_SDP`): `IsCyclicSDPFeasible`, `cyclicSDPObj`, explicit
  feasibility- and objective-preserving maps with `eqn:fullSDP`, supremum equality, and a $C_4$
  witness on $\mathbb{R}^2$.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped Matrix Kronecker InnerProductSpace Topology ComplexOrder

/-! ## Section 4.4: Cyclic Actions, Unitary Diagonalization, and Objective Equivalence -/

/-- Complex Frobenius inner product $\langle A, B \rangle_F = \mathrm{Tr}(A^* B)$. -/
def complexFrobInner {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) : ℂ :=
  (Aᴴ * B).trace
theorem complexFrobInner_def {ι κ : Type*} [Fintype ι] [Fintype κ] :
    complexFrobInner (ι := ι) (κ := κ) = fun A B : Matrix ι κ ℂ ↦ (Aᴴ * B).trace := by rfl
@[simp, grind =] theorem complexFrobInner_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℂ) : complexFrobInner A B = (Aᴴ * B).trace := by rfl

theorem complexFrobInner_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    complexFrobInner A B = ∑ r : ι, ∑ c : κ, star (A r c) * B r c := by
  simp only [complexFrobInner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact Finset.sum_comm

theorem complexFrobInner_re_eq_trace_mul_conjTranspose {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) : (complexFrobInner A B).re = (A * Bᴴ).trace.re := by
  have h : (A * Bᴴ).trace = star (complexFrobInner A B) := by
    rw [complexFrobInner_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [h, Complex.star_def, Complex.conj_re]

theorem norm_eq_one_of_pow_eq_one {z : ℂ} {k : ℕ} (hk : 0 < k) (hz : z ^ k = 1) : ‖z‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg z) hk.ne').mp (by rw [← norm_pow, hz, norm_one])

theorem star_mul_self_of_pow_eq_one {z : ℂ} {k : ℕ} (hk : 0 < k) (hz : z ^ k = 1) :
    star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_eq_one_of_pow_eq_one hk hz]
  norm_num

private lemma unitary_conjTranspose_mul_self {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
private lemma unitary_mul_conjTranspose_self {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2

private lemma map_one_complex (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ).map (algebraMap ℝ ℂ) =
    1 := by
  ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
private lemma map_transpose_eq_conjTranspose {ι κ : Type*} (A : Matrix ι κ ℝ) :
    Aᵀ.map (algebraMap ℝ ℂ) = (A.map (algebraMap ℝ ℂ))ᴴ := by ext i j; simp
private lemma map_re_map_algebraMap {ι κ : Type*} (A : Matrix ι κ ℝ) :
    (A.map (algebraMap ℝ ℂ)).map Complex.re = A := by ext i j; simp
private lemma conj_unitary_diag {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (v : Fin d → ℂ) :
    U.1ᴴ * (U.1 * Matrix.diagonal v * U.1ᴴ) * U.1 = Matrix.diagonal v := by
  calc U.1ᴴ * (U.1 * Matrix.diagonal v * U.1ᴴ) * U.1
      = (U.1ᴴ * U.1) * Matrix.diagonal v * (U.1ᴴ * U.1) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal v := by
      rw [unitary_conjTranspose_mul_self U, Matrix.one_mul, Matrix.mul_one]
private lemma trace_unitary_conj {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) : (U.1 * A * U.1ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_comm (U.1 * A), ← Matrix.mul_assoc, unitary_conjTranspose_mul_self U,
    Matrix.one_mul]

/-- Unitary diagonalization of powers $g^t = U D^t U^*$ for $t \in \mathbb{N}$. -/
theorem orthMat_pow_map_complex {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℂ)
    (hg : g.1.map (algebraMap ℝ ℂ) = U.1 * Matrix.diagonal ω * U.1ᴴ) (t : ℕ) :
    (g ^ t).1.map (algebraMap ℝ ℂ) = U.1 * Matrix.diagonal (fun m ↦ ω m ^ t) * U.1ᴴ := by
  induction t with
  | zero => simp only [pow_zero, OneMemClass.coe_one, map_one_complex, Matrix.diagonal_one,
      Matrix.mul_one, unitary_mul_conjTranspose_self]
  | succ t ih =>
    rw [pow_succ, Submonoid.coe_mul, Matrix.map_mul, ih, hg]
    calc (U.1 * Matrix.diagonal (fun m ↦ ω m ^ t) * U.1ᴴ) * (U.1 * Matrix.diagonal ω * U.1ᴴ)
        = U.1 * (Matrix.diagonal (fun m ↦ ω m ^ t) * (U.1ᴴ * U.1) * Matrix.diagonal ω) *
            U.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U.1 * Matrix.diagonal (fun m ↦ ω m ^ (t + 1)) * U.1ᴴ := by
          simp [unitary_conjTranspose_mul_self U, pow_succ]

/-- If $g \in O(d)$ is unitarily diagonalized with $k$th roots of unity on the diagonal, then
$g^k = I_d$. -/
theorem orthMat_pow_eq_one_of_diagonal {d k : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℂ)
    (hg : g.1.map (algebraMap ℝ ℂ) = U.1 * Matrix.diagonal ω * U.1ᴴ)
    (hω : ∀ m : Fin d, ω m ^ k = 1) : g ^ k = 1 := by
  apply Subtype.ext; ext a b; apply RingHom.injective (algebraMap ℝ ℂ)
  have hdiag : Matrix.diagonal (fun m : Fin d ↦ ω m ^ k) = 1 := by
    ext m₁ m₂; by_cases hm : m₁ = m₂ <;> simp [Matrix.one_apply, hm, hω]
  have hmap := congrFun (congrFun (orthMat_pow_map_complex g U ω hg k) a) b
  rw [hdiag, Matrix.mul_one, unitary_mul_conjTranspose_self U] at hmap
  simpa [Matrix.one_apply] using hmap

/-- Unitary diagonalization of pairwise products $(g^a)^\top g^b = U D^b (D^a)^* U^*$. -/
theorem orthMat_transpose_pow_mul_pow_map_complex {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℂ)
    (hg : g.1.map (algebraMap ℝ ℂ) = U.1 * Matrix.diagonal ω * U.1ᴴ) (a b : ℕ) :
    (((g ^ a).1)ᵀ * (g ^ b).1).map (algebraMap ℝ ℂ) =
      U.1 * Matrix.diagonal (fun m ↦ ω m ^ b * star (ω m ^ a)) * U.1ᴴ := by
  rw [Matrix.map_mul, map_transpose_eq_conjTranspose, orthMat_pow_map_complex g U ω hg a,
    orthMat_pow_map_complex g U ω hg b]
  calc (U.1 * Matrix.diagonal (fun m ↦ ω m ^ a) * U.1ᴴ)ᴴ *
        (U.1 * Matrix.diagonal (fun m ↦ ω m ^ b) * U.1ᴴ)
      = U.1 * ((Matrix.diagonal (fun m ↦ ω m ^ a))ᴴ * (U.1ᴴ * U.1) *
          Matrix.diagonal (fun m ↦ ω m ^ b)) * U.1ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = U.1 * Matrix.diagonal (fun m ↦ ω m ^ b * star (ω m ^ a)) * U.1ᴴ := by
        rw [unitary_conjTranspose_mul_self U, Matrix.mul_one, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_mul_diagonal]
        exact congrArg (fun d ↦ U.1 * Matrix.diagonal d * U.1ᴴ) (funext fun m ↦ mul_comm _ _)

/-- Unitarily transformed sample matrix $z_i = U^* x_i \in \mathbb{C}^{d \times p}$. -/
noncomputable def cyclicTransformData {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (i : Fin n) : Matrix (Fin d) (Fin p) ℂ :=
  U.1ᴴ * (x i).map (algebraMap ℝ ℂ)
theorem cyclicTransformData_def {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) :
    cyclicTransformData U x = fun i ↦ U.1ᴴ * (x i).map (algebraMap ℝ ℂ) := by rfl
@[simp, grind =] theorem cyclicTransformData_apply {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (i : Fin n) :
    cyclicTransformData U x i = U.1ᴴ * (x i).map (algebraMap ℝ ℂ) := by rfl

/-- Mode-$m$ data Gram slice $\mathcal{Z}_m = [(z_i z_j^*)_{m,m}]_{i,j=1}^n \in
\mathbb{C}^{n \times n}$. -/
noncomputable def cyclicDataSlice {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (m : Fin d) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (cyclicTransformData U x i * (cyclicTransformData U x j)ᴴ) m m
theorem cyclicDataSlice_def {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) : cyclicDataSlice U x = fun m ↦
      Matrix.of fun i j ↦ (cyclicTransformData U x i * (cyclicTransformData U x j)ᴴ) m m := by rfl
@[simp, grind =] theorem cyclicDataSlice_apply {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (m : Fin d) (i j : Fin n) :
    cyclicDataSlice U x m i j =
      (cyclicTransformData U x i * (cyclicTransformData U x j)ᴴ) m m := by rfl
theorem cyclicDataSlice_apply_eq_sum {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (m : Fin d) (i j : Fin n) : cyclicDataSlice U x m i j =
      ∑ r : Fin p, cyclicTransformData U x i m r * star (cyclicTransformData U x j m r) := by
  rw [cyclicDataSlice_apply, Matrix.mul_apply]; rfl

/-- Every data slice $\mathcal{Z}_m$ is positive semidefinite ($\mathcal{Z}_m \succeq 0$). -/
theorem posSemidef_cyclicDataSlice {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (m : Fin d) : (cyclicDataSlice U x m).PosSemidef := by
  let R : Matrix (Fin p) (Fin n) ℂ := Matrix.of fun r i ↦ star (cyclicTransformData U x i m r)
  have hRR : Rᴴ * R = cyclicDataSlice U x m := by
    ext i j; rw [Matrix.mul_apply, cyclicDataSlice_apply_eq_sum]; simp [R]
  rw [← hRR]; exact Matrix.posSemidef_conjTranspose_mul_self R
theorem isHermitian_cyclicDataSlice {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (m : Fin d) :
    (cyclicDataSlice U x m).IsHermitian := (posSemidef_cyclicDataSlice U x m).isHermitian
theorem star_cyclicDataSlice_apply {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (m : Fin d) (i j : Fin n) :
    star (cyclicDataSlice U x m i j) = cyclicDataSlice U x m j i := by
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (isHermitian_cyclicDataSlice U x m).eq j) i

/-- Mode-$m$ phase matrix $[\omega_m^{\kappa_j - \kappa_i}]_{i,j=1}^n$. -/
def cyclicPhaseMatrix {d n : ℕ} (ω : Fin d → ℂ) (κ : Fin n → ℕ) (m : Fin d) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ω m ^ κ j * star (ω m ^ κ i)
theorem cyclicPhaseMatrix_def {d n : ℕ} (ω : Fin d → ℂ) (κ : Fin n → ℕ) :
    cyclicPhaseMatrix ω κ = fun m ↦ Matrix.of fun i j ↦ ω m ^ κ j * star (ω m ^ κ i) := by rfl
@[simp, grind =] theorem cyclicPhaseMatrix_apply {d n : ℕ} (ω : Fin d → ℂ) (κ : Fin n → ℕ)
    (m : Fin d) (i j : Fin n) :
    cyclicPhaseMatrix ω κ m i j = ω m ^ κ j * star (ω m ^ κ i) := by rfl
theorem cyclicPhaseMatrix_diag {d n : ℕ} (ω : Fin d → ℂ) {k : ℕ} (hk : 0 < k)
    (hω : ∀ m : Fin d, ω m ^ k = 1) (κ : Fin n → ℕ) (m : Fin d) (i : Fin n) :
    cyclicPhaseMatrix ω κ m i i = 1 := by
  rw [cyclicPhaseMatrix_apply, mul_comm]
  exact star_mul_self_of_pow_eq_one hk (by rw [← pow_mul, mul_comm, pow_mul, hω m, one_pow])
theorem posSemidef_cyclicPhaseMatrix {d n : ℕ} (ω : Fin d → ℂ) (κ : Fin n → ℕ) (m : Fin d) :
    (cyclicPhaseMatrix ω κ m).PosSemidef := by
  have heq : cyclicPhaseMatrix ω κ m =
      Matrix.vecMulVec (fun i ↦ star (ω m ^ κ i)) (star fun i ↦ star (ω m ^ κ i)) := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [heq]; exact Matrix.posSemidef_vecMulVec_self_star _

private lemma frobInner_mul_transpose_eq_sum_slice {d n p : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin n → Matrix (Fin d) (Fin p) ℝ)
    (i j : Fin n) (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℂ)
    (hM : M.map (algebraMap ℝ ℂ) = U.1 * Matrix.diagonal v * U.1ᴴ) :
    ((frobInner (x i * (x j)ᵀ) M : ℝ) : ℂ) =
      ∑ m : Fin d, star (cyclicDataSlice U x m i j) * v m := by
  have htrace : ((frobInner (x i * (x j)ᵀ) M : ℝ) : ℂ) =
      (((x i * (x j)ᵀ).map (algebraMap ℝ ℂ))ᴴ * M.map (algebraMap ℝ ℂ)).trace := by
    rw [frobInner_apply, ← map_transpose_eq_conjTranspose, ← Matrix.map_mul]
    simp [Matrix.trace, Matrix.diag]
  have hprod : ((x i * (x j)ᵀ).map (algebraMap ℝ ℂ))ᴴ * M.map (algebraMap ℝ ℂ) =
      U.1 * (cyclicTransformData U x j * (cyclicTransformData U x i)ᴴ * Matrix.diagonal v) *
        U.1ᴴ := by
    symm
    calc U.1 * (cyclicTransformData U x j * (cyclicTransformData U x i)ᴴ * Matrix.diagonal v) *
          U.1ᴴ
        = U.1 * (U.1ᴴ * ((x j).map (algebraMap ℝ ℂ) * (((x i).map (algebraMap ℝ ℂ))ᴴ *
            (U.1 * Matrix.diagonal v * U.1ᴴ)))) := by
          simp only [cyclicTransformData_apply, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (U.1 * U.1ᴴ) * ((x j).map (algebraMap ℝ ℂ) * (((x i).map (algebraMap ℝ ℂ))ᴴ *
            M.map (algebraMap ℝ ℂ))) := by
          rw [← hM]; simp only [Matrix.mul_assoc]
      _ = ((x i * (x j)ᵀ).map (algebraMap ℝ ℂ))ᴴ * M.map (algebraMap ℝ ℂ) := by
          rw [unitary_mul_conjTranspose_self U, Matrix.one_mul, Matrix.map_mul,
            map_transpose_eq_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [htrace, hprod, trace_unitary_conj]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [← Matrix.mul_apply, star_cyclicDataSlice_apply, cyclicDataSlice_apply]

private lemma sum_real_eq_sum_complex_re {n d : ℕ} (f : Fin n → Fin n → ℝ)
    (g : Fin d → Fin n → Fin n → ℂ) (h : ∀ i j, ((f i j : ℝ) : ℂ) = ∑ m : Fin d, g m i j) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) = (∑ m : Fin d, ∑ i : Fin n, ∑ j : Fin n, g m i j).re := by
  have hC : ((∑ i : Fin n, ∑ j : Fin n, f i j : ℝ) : ℂ) =
      ∑ m : Fin d, ∑ i : Fin n, ∑ j : Fin n, g m i j := by
    simp_rw [Complex.ofReal_sum, h]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact congrArg Complex.re hC

/-- Exact objective equivalence (`eqn:cyclic_frechet`) for matrix samples
$x_1, \dots, x_n \in \mathbb{R}^{d \times p}$ under a cyclic action generated by $g = U D U^*$. -/
theorem cyclicFrechetObjective_eq {d n p : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℂ)
    (hg : g.1.map (algebraMap ℝ ℂ) = U.1 * Matrix.diagonal ω * U.1ᴴ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (κ : Fin n → ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, frobInner (x i * (x j)ᵀ) (((g ^ κ i).1)ᵀ * (g ^ κ j).1)) =
      (∑ m : Fin d, complexFrobInner (cyclicDataSlice U x m) (cyclicPhaseMatrix ω κ m)).re := by
  rw [sum_real_eq_sum_complex_re _
    (fun m i j ↦ star (cyclicDataSlice U x m i j) * cyclicPhaseMatrix ω κ m i j)
    (fun i j ↦ frobInner_mul_transpose_eq_sum_slice U x i j _ _
      (orthMat_transpose_pow_mul_pow_map_complex g U ω hg (κ i) (κ j)))]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ (complexFrobInner_eq_sum _ _).symm

/-- Equivalence with `syncMatrixBlockObjective` for matrix samples in
`EuclideanSpace ℝ (Fin d × Fin p)`. -/
theorem syncMatrixBlockObjective_cyclic_eq {d n p : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℂ)
    (hg : g.1.map (algebraMap ℝ ℂ) = U.1 * Matrix.diagonal ω * U.1ᴴ)
    (X : Fin n → EuclideanSpace ℝ (Fin d × Fin p)) (κ : Fin n → ℕ) :
    syncMatrixBlockObjective X (fun i ↦ (g ^ κ i).1) = (∑ m : Fin d, complexFrobInner
      (cyclicDataSlice U (fun i ↦ matSampleToMatrix (X i)) m) (cyclicPhaseMatrix ω κ m)).re := by
  rw [syncMatrixBlockObjective_apply]
  exact cyclicFrechetObjective_eq g U ω hg (fun i ↦ matSampleToMatrix (X i)) κ

/-- View a vector sample $v \in \mathbb{R}^d$ as a $d \times 1$ column matrix. -/
def vecToColMatrix {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun a _ ↦ v.ofLp a
theorem vecToColMatrix_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecToColMatrix v = Matrix.of fun a _ ↦ v.ofLp a := by rfl
@[simp, grind =] theorem vecToColMatrix_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (a : Fin d) (r : Fin 1) : vecToColMatrix v a r = v.ofLp a := by rfl
theorem vecToColMatrix_mul_transpose {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    vecToColMatrix u * (vecToColMatrix v)ᵀ = Matrix.vecMulVec u.ofLp v.ofLp := by
  ext a b; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- Vector-sample specialization ($p = 1$) of `eqn:cyclic_frechet` matching
`syncBlockObjective`. -/
theorem syncBlockObjective_cyclic_eq {d n : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℂ)
    (hg : g.1.map (algebraMap ℝ ℂ) = U.1 * Matrix.diagonal ω * U.1ᴴ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (κ : Fin n → ℕ) :
    syncBlockObjective x (fun i ↦ (g ^ κ i).1) = (∑ m : Fin d, complexFrobInner
      (cyclicDataSlice U (fun i ↦ vecToColMatrix (x i)) m) (cyclicPhaseMatrix ω κ m)).re := by
  rw [syncBlockObjective_apply,
    ← cyclicFrechetObjective_eq g U ω hg (fun i ↦ vecToColMatrix (x i)) κ]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [vecToColMatrix_mul_transpose]

/-- The antipodal orthogonal matrix $-I_d \in O(d)$ generating the sign-invariance group $C_2$. -/
def negOneOrthMat (d : ℕ) : Matrix.orthogonalGroup (Fin d) ℝ :=
  ⟨-1, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by simp)⟩
theorem negOneOrthMat_map_complex (d : ℕ) :
    (negOneOrthMat d).1.map (algebraMap ℝ ℂ) =
      (1 : Matrix.unitaryGroup (Fin d) ℂ).1 * Matrix.diagonal (fun _ : Fin d ↦ (-1 : ℂ)) *
        (1 : Matrix.unitaryGroup (Fin d) ℂ).1ᴴ := by
  ext a b; by_cases hab : a = b <;> simp [negOneOrthMat, hab]

/-- Sign-invariance special case ($k = 2$, $g = -I_d$, $U = I_d$, $\omega_m = -1$): the cyclic
objective reduces to the sign-invariant synchronization objective. -/
theorem cyclicObjective_negOne_eq_signSum {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (κ : Fin n → ℕ) :
    (∑ m : Fin d, complexFrobInner
        (cyclicDataSlice (1 : Matrix.unitaryGroup (Fin d) ℂ) (fun i ↦ vecToColMatrix (x i)) m)
        (cyclicPhaseMatrix (fun _ : Fin d ↦ (-1 : ℂ)) κ m)).re =
      ∑ i : Fin n, ∑ j : Fin n, ⟪x i, x j⟫_ℝ *
        ((if Even (κ i) then (1 : ℝ) else -1) * (if Even (κ j) then (1 : ℝ) else -1)) := by
  rw [← syncBlockObjective_cyclic_eq (negOneOrthMat d) 1 (fun _ ↦ (-1 : ℂ))
    (negOneOrthMat_map_complex d) x κ, syncBlockObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : ∀ t : ℕ, ((negOneOrthMat d ^ t).1) =
      (if Even t then (1 : ℝ) else -1) • (1 : Matrix (Fin d) (Fin d) ℝ) := fun t ↦ by
    change (-1 : Matrix (Fin d) (Fin d) ℝ) ^ t = _
    rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩ <;> simp [pow_succ, pow_mul]
  rw [hpow (κ i), hpow (κ j), Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, smul_smul, frobInner_smul_right, frobInner_vecMulVec_left]
  have h1x : WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (x j).ofLp) = x j := by ext a; simp
  rw [h1x, mul_comm]

/-! ## Section 4.4.1: Spectral Relaxation for Cyclic Actions -/

/-- Mode-grouped PSD slice matrix $\sum_{m : \omega_m = w} \mathcal{Z}_m$ for a common eigenmode
$w \in \mathbb{C}$. -/
noncomputable def cyclicModeSliceSum {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (ω : Fin d → ℂ) (w : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  let _ := Classical.decEq ℂ
  ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ ω m = w), cyclicDataSlice U x m
theorem cyclicModeSliceSum_def {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (ω : Fin d → ℂ) : cyclicModeSliceSum U x ω = fun w ↦
      let _ := Classical.decEq ℂ
      ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ ω m = w), cyclicDataSlice U x m := by rfl
@[simp, grind =] theorem cyclicModeSliceSum_apply {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (ω : Fin d → ℂ) (w : ℂ) : cyclicModeSliceSum U x ω w =
      let _ := Classical.decEq ℂ
      ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ ω m = w), cyclicDataSlice U x m := by rfl

private lemma posSemidef_sum {ι α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Every mode-grouped matrix $\sum_{m : \omega_m = w} \mathcal{Z}_m$ is positive semidefinite. -/
theorem posSemidef_cyclicModeSliceSum {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (ω : Fin d → ℂ) (w : ℂ) :
    (cyclicModeSliceSum U x ω w).PosSemidef :=
  posSemidef_sum _ _ fun m _ ↦ posSemidef_cyclicDataSlice U x m
theorem isHermitian_cyclicModeSliceSum {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (ω : Fin d → ℂ) (w : ℂ) :
    (cyclicModeSliceSum U x ω w).IsHermitian := (posSemidef_cyclicModeSliceSum U x ω w).isHermitian
theorem sum_cyclicModeSliceSum_eq {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (ω : Fin d → ℂ) :
    let _ := Classical.decEq ℂ
    ∑ w ∈ Finset.univ.image ω, cyclicModeSliceSum U x ω w = ∑ m : Fin d, cyclicDataSlice U x m := by
  let _ := Classical.decEq ℂ; simp only [cyclicModeSliceSum_apply]
  exact Finset.sum_fiberwise_of_maps_to (fun m _ ↦ Finset.mem_image_of_mem ω (Finset.mem_univ m))
    (cyclicDataSlice U x)

private lemma finrank_range_vecMulVec_le_one {n : ℕ} (u v : Fin n → ℂ) :
    Module.finrank ℂ (LinearMap.range (Matrix.vecMulVec u v).mulVecLin) ≤ 1 := by
  have hle : LinearMap.range (Matrix.vecMulVec u v).mulVecLin ≤ Submodule.span ℂ {u} := by
    rintro _ ⟨w, rfl⟩
    have hvec : (Matrix.vecMulVec u v) *ᵥ w = (∑ j : Fin n, v j * w j) • u := by
      ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul,
        Pi.smul_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Matrix.mulVecLin_apply, hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({u} : Set (Fin n →
    ℂ))).trans (by simp))

/-- When $p = 1$, each data slice $\mathcal{Z}_m$ is a rank-$\le 1$ outer product. -/
theorem cyclicDataSlice_p_one_eq_vecMulVec {d n : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin 1) ℝ) (m : Fin d) : cyclicDataSlice U x m = Matrix.vecMulVec
      (fun i ↦ cyclicTransformData U x i m 0) (fun j ↦ star (cyclicTransformData U x j m 0)) := by
  ext i j; rw [cyclicDataSlice_apply_eq_sum, Fin.sum_univ_one, Matrix.vecMulVec_apply]

/-- Rank-$\le 1$ remark (`sec:cyclic_spectral_algo`): when $p = 1$, each $\mathcal{Z}_m$ has rank
at most $1$. -/
theorem finrank_range_cyclicDataSlice_p_one_le_one {d n : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin 1) ℝ) (m : Fin d) :
    Module.finrank ℂ (LinearMap.range (cyclicDataSlice U x m).mulVecLin) ≤ 1 := by
  rw [cyclicDataSlice_p_one_eq_vecMulVec]; exact finrank_range_vecMulVec_le_one _ _

theorem cyclicModeSliceSum_eq_of_injective {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) {ω : Fin d → ℂ} (hω : Function.Injective ω)
    (m : Fin d) : cyclicModeSliceSum U x ω (ω m) = cyclicDataSlice U x m := by
  let _ := Classical.decEq ℂ; rw [cyclicModeSliceSum_apply]; dsimp
  have hfilt : Finset.univ.filter (fun m' : Fin d ↦ ω m' = ω m) = {m} := by
    ext m'; simp [hω.eq_iff]
  rw [hfilt, Finset.sum_singleton]

/-- When $p = 1$ and no mode is repeated (`Function.Injective ω`), each mode-grouped matrix
`cyclicModeSliceSum U x ω (ω m)` already has rank at most $1$. -/
theorem finrank_range_cyclicModeSliceSum_p_one_le_one_of_injective {d n : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin n → Matrix (Fin d) (Fin 1) ℝ)
    {ω : Fin d → ℂ} (hω : Function.Injective ω) (m : Fin d) :
    Module.finrank ℂ (LinearMap.range (cyclicModeSliceSum U x ω (ω m)).mulVecLin) ≤ 1 := by
  rw [cyclicModeSliceSum_eq_of_injective U x hω m]
  exact finrank_range_cyclicDataSlice_p_one_le_one U x m

/-- Discrete Fourier modes $\omega_m = e^{2\pi i m / d}$ for cyclic coordinate shifts of order
$k = d$. -/
noncomputable def dftMode (d : ℕ) (m : Fin d) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (m.1 : ℂ) / (d : ℂ))

theorem dftMode_pow_eq_one (d : ℕ) [NeZero d] (m : Fin d) : dftMode d m ^ d = 1 := by
  rw [dftMode, ← Complex.exp_nat_mul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hexp : (d : ℂ) * (2 * ↑Real.pi * Complex.I * (m.1 : ℂ) / (d : ℂ)) =
      ((m.1 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [mul_div_cancel₀ _ hd]; push_cast; ring
  rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I m.1

theorem dftMode_injective (d : ℕ) : Function.Injective (dftMode d) := by
  intro m₁ m₂ hm; rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim m₁ m₂
  · obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hm
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hZ : (m₁.1 : ℤ) = (m₂.1 : ℤ) + q * (d : ℤ) := by
      apply Int.cast_injective (α := ℂ); push_cast
      calc ((m₁.1 : ℕ) : ℂ)
          = (d : ℂ) * (2 * ↑Real.pi * Complex.I * (m₁.1 : ℂ) / (d : ℂ)) /
              (2 * ↑Real.pi * Complex.I) := by field_simp [hdC, h2piI]
        _ = (d : ℂ) * (2 * ↑Real.pi * Complex.I * (m₂.1 : ℂ) / (d : ℂ) +
              q * (2 * ↑Real.pi * Complex.I)) / (2 * ↑Real.pi * Complex.I) := by rw [hq]
        _ = (m₂.1 : ℂ) + (q : ℂ) * (d : ℂ) := by field_simp [hdC, h2piI]
    have hq0 : q = 0 := by nlinarith [m₁.isLt, m₂.isLt]
    subst hq0; exact Fin.ext (by omega)

/-- Pairwise shift objective
$\mathrm{Re}\big(\sum_{w \in \{\omega_1,\dots,\omega_d\}} (\Omega_w)_{ij} w^t\big)$
from Step 2 of `sec:cyclic_spectral_algo`. -/
noncomputable def cyclicPairScore {d n : ℕ} (Ω : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (ω : Fin d → ℂ) (i j : Fin n) (t : ℕ) : ℝ :=
  let _ := Classical.decEq ℂ; (∑ w ∈ Finset.univ.image ω, Ω w i j * w ^ t).re
theorem cyclicPairScore_def {d n : ℕ} (Ω : ℂ → Matrix (Fin n) (Fin n) ℂ) (ω : Fin d → ℂ) :
    cyclicPairScore Ω ω = fun i j t ↦
      let _ := Classical.decEq ℂ; (∑ w ∈ Finset.univ.image ω, Ω w i j * w ^ t).re := by rfl
@[simp, grind =] theorem cyclicPairScore_apply {d n : ℕ} (Ω : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (ω : Fin d → ℂ) (i j : Fin n) (t : ℕ) : cyclicPairScore Ω ω i j t =
      let _ := Classical.decEq ℂ; (∑ w ∈ Finset.univ.image ω, Ω w i j * w ^ t).re := by rfl

private lemma pow_add_eq_of_modEq {w : ℂ} {k : ℕ} (hw : w ^ k = 1) {a b : ℕ}
    (hab : ((a : ℤ) ≡ (b : ℤ) [ZMOD (k : ℤ)])) : w ^ a = w ^ b := by
  obtain ⟨q, hq⟩ := hab.symm.dvd; rcases Int.eq_nat_or_neg q with ⟨m, rfl | rfl⟩
  · have hnat : a = b + k * m := by exact_mod_cast (by linarith : (a : ℤ) = b + k * m)
    rw [hnat, pow_add, pow_mul, hw, one_pow, mul_one]
  · have hnat : a + k * m = b := by exact_mod_cast (by linarith : (a : ℤ) + k * m = b)
    calc w ^ a = w ^ a * (w ^ k) ^ m := by rw [hw, one_pow, mul_one]
      _ = w ^ (a + k * m) := by rw [← pow_mul, ← pow_add]
      _ = w ^ b := by rw [hnat]

/-- Noiseless optimality of the pairwise shift score: when
$(\Omega_w)_{ij} = c_w w^{\kappa_j - \kappa_i}$ with $c_w \ge 0$, any shift
$t_0 \equiv \kappa_i - \kappa_j \pmod k$ maximizes `cyclicPairScore Ω ω i j`. -/
theorem cyclicPairScore_le_of_modEq {d n k : ℕ} (hk : 0 < k) (ω : Fin d → ℂ)
    (hω : ∀ m : Fin d, ω m ^ k = 1) (Ω : ℂ → Matrix (Fin n) (Fin n) ℂ) (c : ℂ → ℝ)
    (hc : ∀ w ∈ (let _ := Classical.decEq ℂ; Finset.univ.image ω), 0 ≤ c w)
    (κ : Fin n → ℕ) (i j : Fin n)
    (hΩ : ∀ w ∈ (let _ := Classical.decEq ℂ; Finset.univ.image ω),
      Ω w i j = (c w : ℂ) * w ^ κ j * star (w ^ κ i))
    {t₀ : ℕ} (ht₀ : ((t₀ : ℤ) ≡ (κ i : ℤ) - (κ j : ℤ) [ZMOD (k : ℤ)])) (t : ℕ) :
    cyclicPairScore Ω ω i j t ≤ cyclicPairScore Ω ω i j t₀ := by
  let _ := Classical.decEq ℂ; simp only [cyclicPairScore_apply, Complex.re_sum]
  refine Finset.sum_le_sum fun w hw ↦ ?_; obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hw
  have hnorm : ‖ω m‖ = 1 := norm_eq_one_of_pow_eq_one hk (hω m)
  have hstar : star (ω m ^ κ i) * ω m ^ κ i = 1 :=
    star_mul_self_of_pow_eq_one hk (by rw [← pow_mul, mul_comm, pow_mul, hω m, one_pow])
  have hmod : (((t₀ + κ j : ℕ) : ℤ) ≡ (κ i : ℤ) [ZMOD (k : ℤ)]) := by
    push_cast; simpa [sub_add_cancel] using ht₀.add_right (κ j : ℤ)
  have ht0 : Ω (ω m) i j * ω m ^ t₀ = (c (ω m) : ℂ) := by
    rw [hΩ (ω m) hw]
    calc (c (ω m) : ℂ) * ω m ^ κ j * star (ω m ^ κ i) * ω m ^ t₀
        = (c (ω m) : ℂ) * (star (ω m ^ κ i) * ω m ^ (t₀ + κ j)) := by rw [pow_add]; ring
      _ = (c (ω m) : ℂ) := by rw [pow_add_eq_of_modEq (hω m) hmod, hstar, mul_one]
  rw [ht0, Complex.ofReal_re, hΩ (ω m) hw, mul_assoc (c (ω m) : ℂ), mul_assoc (c (ω m) : ℂ),
    Complex.re_ofReal_mul]
  exact mul_le_of_le_one_right (hc (ω m) hw) ((Complex.re_le_norm _).trans_eq (by simp [hnorm]))

/-- Angular synchronization Hermitian matrix $H \in \mathbb{C}^{n \times n}$ from Step 3 of
`sec:cyclic_spectral_algo`. -/
noncomputable def cyclicSyncMatrix {n : ℕ} (k : ℕ) (K : Fin n → Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = j then 1
  else if i < j then Complex.exp (2 * ↑Real.pi * Complex.I * (K i j : ℂ) / (k : ℂ))
  else star (Complex.exp (2 * ↑Real.pi * Complex.I * (K j i : ℂ) / (k : ℂ)))
theorem cyclicSyncMatrix_def {n : ℕ} (k : ℕ) (K : Fin n → Fin n → ℕ) :
    cyclicSyncMatrix k K = Matrix.of fun i j ↦ if i = j then 1
      else if i < j then Complex.exp (2 * ↑Real.pi * Complex.I * (K i j : ℂ) / (k : ℂ))
      else star (Complex.exp (2 * ↑Real.pi * Complex.I * (K j i : ℂ) / (k : ℂ))) := by rfl
@[simp, grind =] theorem cyclicSyncMatrix_apply {n : ℕ} (k : ℕ) (K : Fin n → Fin n → ℕ)
    (i j : Fin n) : cyclicSyncMatrix k K i j = if i = j then 1
      else if i < j then Complex.exp (2 * ↑Real.pi * Complex.I * (K i j : ℂ) / (k : ℂ))
      else star (Complex.exp (2 * ↑Real.pi * Complex.I * (K j i : ℂ) / (k : ℂ))) := by rfl

theorem isHermitian_cyclicSyncMatrix {n : ℕ} (k : ℕ) (K : Fin n → Fin n → ℕ) :
    (cyclicSyncMatrix k K).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, cyclicSyncMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, hij, hij.ne', not_lt_of_gt hij]
  · simp
  · simp [hji.ne', not_lt_of_gt hji, hji.ne, hji]

/-- Reference phase vector $v_i = e^{-2\pi i \kappa_i / k}$ for angular synchronization recovery. -/
noncomputable def cyclicSyncEigvec {n : ℕ} (k : ℕ) (κ : Fin n → ℕ) (i : Fin n) : ℂ :=
  Complex.exp (-2 * ↑Real.pi * Complex.I * (κ i : ℂ) / (k : ℂ))
theorem cyclicSyncEigvec_def {n : ℕ} (k : ℕ) (κ : Fin n → ℕ) : cyclicSyncEigvec k κ = fun i ↦
    Complex.exp (-2 * ↑Real.pi * Complex.I * (κ i : ℂ) / (k : ℂ)) := by rfl
@[simp, grind =] theorem cyclicSyncEigvec_apply {n : ℕ} (k : ℕ) (κ : Fin n → ℕ) (i : Fin n) :
    cyclicSyncEigvec k κ i =
      Complex.exp (-2 * ↑Real.pi * Complex.I * (κ i : ℂ) / (k : ℂ)) := by rfl

private lemma star_cyclicSyncEigvec {n : ℕ} (k : ℕ) (κ : Fin n → ℕ) (i : Fin n) :
    star (cyclicSyncEigvec k κ i) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (κ i : ℂ) / (k : ℂ)) := by
  rw [cyclicSyncEigvec_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]
  ring

private lemma star_cyclicSyncEigvec_mul_self {n : ℕ} (k : ℕ) (κ : Fin n → ℕ) (i : Fin n) :
    star (cyclicSyncEigvec k κ i) * cyclicSyncEigvec k κ i = 1 := by
  have h0 : 2 * ↑Real.pi * Complex.I * (κ i : ℂ) / (k : ℂ) +
      -2 * ↑Real.pi * Complex.I * (κ i : ℂ) / (k : ℂ) = 0 := by ring
  rw [star_cyclicSyncEigvec, cyclicSyncEigvec_apply, ← Complex.exp_add, h0, Complex.exp_zero]

/-- Exact rank-1 outer-product decomposition $H = v v^*$ of the angular synchronization matrix in
the noiseless regime $K_{ij} \equiv \kappa_j - \kappa_i \pmod k$. -/
theorem cyclicSyncMatrix_eq_vecMulVec {n k : ℕ} (hk : 0 < k) (κ : Fin n → ℕ) (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j : Fin n, i < j → ((K i j : ℤ) ≡ (κ j : ℤ) - (κ i : ℤ) [ZMOD (k : ℤ)])) :
    cyclicSyncMatrix k K =
      Matrix.vecMulVec (cyclicSyncEigvec k κ) (star (cyclicSyncEigvec k κ)) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hpair : ∀ i j : Fin n, i < j →
      Complex.exp (2 * ↑Real.pi * Complex.I * (K i j : ℂ) / (k : ℂ)) =
        cyclicSyncEigvec k κ i * star (cyclicSyncEigvec k κ j) := fun i j hij ↦ by
    obtain ⟨q, hq⟩ := (hK i j hij).symm.dvd
    have hKC : (K i j : ℂ) = ((κ j : ℂ) - (κ i : ℂ)) + (q : ℂ) * (k : ℂ) := by
      exact_mod_cast (by linarith : (K i j : ℤ) = ((κ j : ℤ) - (κ i : ℤ)) + q * (k : ℤ))
    have hexp : 2 * ↑Real.pi * Complex.I * (K i j : ℂ) / (k : ℂ) =
        (-2 * ↑Real.pi * Complex.I * (κ i : ℂ) / (k : ℂ) +
          2 * ↑Real.pi * Complex.I * (κ j : ℂ) / (k : ℂ)) +
            (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by rw [hKC]; field_simp [hkC]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add,
      cyclicSyncEigvec_apply, star_cyclicSyncEigvec]
  ext i j; rw [cyclicSyncMatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, hij, hpair i j hij]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact (star_cyclicSyncEigvec_mul_self k κ i).symm.trans (mul_comm _ _)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji.ne',
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hji), hpair j i hji, star_mul', star_star,
        mul_comm]

theorem posSemidef_cyclicSyncMatrix_of_modEq {n k : ℕ} (hk : 0 < k) (κ : Fin n → ℕ)
    (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j : Fin n, i < j → ((K i j : ℤ) ≡ (κ j : ℤ) - (κ i : ℤ) [ZMOD (k : ℤ)])) :
    (cyclicSyncMatrix k K).PosSemidef := by
  rw [cyclicSyncMatrix_eq_vecMulVec hk κ K hK]; exact Matrix.posSemidef_vecMulVec_self_star _

theorem finrank_range_cyclicSyncMatrix_of_modEq {n k : ℕ} (hk : 0 < k) (κ : Fin n → ℕ)
    (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j : Fin n, i < j → ((K i j : ℤ) ≡ (κ j : ℤ) - (κ i : ℤ) [ZMOD (k : ℤ)])) :
    Module.finrank ℂ (LinearMap.range (cyclicSyncMatrix k K).mulVecLin) ≤ 1 := by
  rw [cyclicSyncMatrix_eq_vecMulVec hk κ K hK]; exact finrank_range_vecMulVec_le_one _ _

/-- Exact eigenvector recovery $H v = n v$ for `cyclicSyncMatrix` in the noiseless regime. -/
theorem cyclicSyncMatrix_mulVec_eigvec {n k : ℕ} (hk : 0 < k) (κ : Fin n → ℕ)
    (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j : Fin n, i < j → ((K i j : ℤ) ≡ (κ j : ℤ) - (κ i : ℤ) [ZMOD (k : ℤ)])) :
    cyclicSyncMatrix k K *ᵥ cyclicSyncEigvec k κ = (n : ℂ) • cyclicSyncEigvec k κ := by
  rw [cyclicSyncMatrix_eq_vecMulVec hk κ K hK]; ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul]
  have hterm : ∀ j : Fin n,
      cyclicSyncEigvec k κ i * star (cyclicSyncEigvec k κ j) * cyclicSyncEigvec k κ j =
        cyclicSyncEigvec k κ i := fun j ↦ by
    rw [mul_assoc, star_cyclicSyncEigvec_mul_self, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Rayleigh quotient optimality: $n$ is the top eigenvalue of $H$ in the noiseless regime,
attained by `cyclicSyncEigvec k κ`. -/
theorem rayleigh_cyclicSyncMatrix_le {n k : ℕ} (hk : 0 < k) (κ : Fin n → ℕ)
    (K : Fin n → Fin n → ℕ)
    (hK : ∀ i j : Fin n, i < j → ((K i j : ℤ) ≡ (κ j : ℤ) - (κ i : ℤ) [ZMOD (k : ℤ)]))
    (w : Fin n → ℂ) : (star w ⬝ᵥ (cyclicSyncMatrix k K *ᵥ w)).re ≤
      (n : ℝ) * ∑ i : Fin n, ‖w i‖ ^ 2 := by
  rw [cyclicSyncMatrix_eq_vecMulVec hk κ K hK]; let v := cyclicSyncEigvec k κ
  have hv : ∀ i : Fin n, ‖v i‖ = 1 := fun i ↦ by
    have h := congrArg Complex.re (star_cyclicSyncEigvec_mul_self k κ i)
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
      Complex.one_re] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  let S : ℂ := ∑ i : Fin n, star (w i) * v i
  have hquad : (star w ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ w)).re = ‖S‖ ^ 2 := by
    have hS : star w ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ w) = S * star S := by
      have hst : star S = ∑ j : Fin n, star (v j) * w j := by
        simp [S, star_sum, star_mul', mul_comm]
      rw [hst, Finset.sum_mul]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hS, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ ‖w i‖)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at hcs
  have htri : ‖S‖ ≤ ∑ i : Fin n, ‖w i‖ := (norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_star, hv i, mul_one])
  exact hquad ▸ (pow_le_pow_left₀ (norm_nonneg S) htri 2).trans hcs

/-! ## Section 4.4.2: Cyclic Action Fréchet Mean SDP and Equivalence with `eqn:fullSDP` -/

/-- Mode character vector $\chi_t = \mathrm{diag}(D^t) = (\omega_1^t, \dots, \omega_d^t)$ for
$t \in \mathbb{N}$. -/
def cyclicModeVec {d : ℕ} (ω : Fin d → ℂ) (t : ℕ) : Fin d → ℂ := fun m ↦ ω m ^ t
theorem cyclicModeVec_def {d : ℕ} (ω : Fin d → ℂ) (t : ℕ) :
    cyclicModeVec ω t = fun m ↦ ω m ^ t := by rfl
@[simp, grind =] theorem cyclicModeVec_apply {d : ℕ} (ω : Fin d → ℂ) (t : ℕ) (m : Fin d) :
    cyclicModeVec ω t m = ω m ^ t := by rfl
@[simp] theorem cyclicModeVec_zero {d : ℕ} (ω : Fin d → ℂ) :
    cyclicModeVec ω 0 = fun _ ↦ 1 := by ext m; simp

/-- Feasibility predicate for the cyclic action Fréchet mean SDP (`eqn:cyclic_SDP`). -/
def IsCyclicSDPFeasible {d n : ℕ} (k : ℕ) (ω : Fin d → ℂ) (Ω : Fin d →
    Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ (m : Fin d) (i : Fin n), Ω m i i = 1) ∧
    (∀ i j : Fin n, (fun m : Fin d ↦ Ω m i j) ∈
      convexHull ℝ (Set.range (fun t : Fin k ↦ cyclicModeVec ω t.1))) ∧
    (∀ m : Fin d, (Ω m).PosSemidef)
theorem isCyclicSDPFeasible_def {d n : ℕ} (k : ℕ) (ω : Fin d → ℂ) :
    IsCyclicSDPFeasible (n := n) k ω = fun Ω ↦ (∀ (m : Fin d) (i : Fin n), Ω m i i = 1) ∧
      (∀ i j : Fin n, (fun m : Fin d ↦ Ω m i j) ∈
        convexHull ℝ (Set.range (fun t : Fin k ↦ cyclicModeVec ω t.1))) ∧
      (∀ m : Fin d, (Ω m).PosSemidef) := by rfl
@[simp, grind =] theorem isCyclicSDPFeasible_iff {d n : ℕ} (k : ℕ) (ω : Fin d → ℂ)
    (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ) : IsCyclicSDPFeasible k ω Ω ↔
      (∀ (m : Fin d) (i : Fin n), Ω m i i = 1) ∧
        (∀ i j : Fin n, (fun m : Fin d ↦ Ω m i j) ∈
          convexHull ℝ (Set.range (fun t : Fin k ↦ cyclicModeVec ω t.1))) ∧
        (∀ m : Fin d, (Ω m).PosSemidef) := by rfl

theorem IsCyclicSDPFeasible.isHermitian {d n k : ℕ} {ω : Fin d → ℂ}
    {Ω : Fin d → Matrix (Fin n) (Fin n) ℂ} (hΩ : IsCyclicSDPFeasible k ω Ω) (m : Fin d) :
    (Ω m).IsHermitian := (hΩ.2.2 m).isHermitian

/-- The all-ones tensor $\Omega_{i,j,m} = 1$ is feasible for `IsCyclicSDPFeasible k ω` whenever
$k > 0$. -/
theorem isCyclicSDPFeasible_allOnes {d n k : ℕ} (hk : 0 < k) (ω : Fin d → ℂ) :
    IsCyclicSDPFeasible k ω (fun _ : Fin d ↦ Matrix.of fun _ _ : Fin n ↦ (1 : ℂ)) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ ?_, fun _ ↦ ?_⟩
  · have hmem : (fun _ : Fin d ↦ (1 : ℂ)) = cyclicModeVec ω (⟨0, hk⟩ : Fin k).1 := by ext m; simp
    change (fun _ : Fin d ↦ (1 : ℂ)) ∈
      convexHull ℝ (Set.range (fun t : Fin k ↦ cyclicModeVec ω t.1))
    rw [hmem]; exact subset_convexHull ℝ _ ⟨⟨0, hk⟩, rfl⟩
  · have heq : (Matrix.of fun _ _ : Fin n ↦ (1 : ℂ)) =
        Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℂ)) (star fun _ : Fin n ↦ (1 : ℂ)) := by
      ext i j; simp [Matrix.vecMulVec_apply]
    rw [heq]; exact Matrix.posSemidef_vecMulVec_self_star _

theorem nonempty_isCyclicSDPFeasible {d n k : ℕ} (hk : 0 < k) (ω : Fin d → ℂ) :
    ({Ω : Fin d → Matrix (Fin n) (Fin n) ℂ | IsCyclicSDPFeasible k ω Ω}).Nonempty :=
  ⟨_, isCyclicSDPFeasible_allOnes hk ω⟩

/-- Cyclic action Fréchet mean SDP objective $\mathrm{Re} \langle \mathcal{Z}, \Omega \rangle$
(`eqn:cyclic_SDP`). -/
noncomputable def cyclicSDPObj {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (∑ m : Fin d, complexFrobInner (cyclicDataSlice U x m) (Ω m)).re
theorem cyclicSDPObj_def {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) : cyclicSDPObj U x = fun Ω ↦
      (∑ m : Fin d, complexFrobInner (cyclicDataSlice U x m) (Ω m)).re := by rfl
@[simp, grind =] theorem cyclicSDPObj_apply {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    cyclicSDPObj U x Ω = (∑ m : Fin d, complexFrobInner (cyclicDataSlice U x m) (Ω m)).re := by rfl

theorem cyclicSDPObj_eq_sum_re_trace_mul_conjTranspose {d n p : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin n → Matrix (Fin d) (Fin p) ℝ)
    (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    cyclicSDPObj U x Ω = ∑ m : Fin d, (cyclicDataSlice U x m * (Ω m)ᴴ).trace.re := by
  rw [cyclicSDPObj_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun m _ ↦ complexFrobInner_re_eq_trace_mul_conjTranspose _ _

theorem cyclicSDPObj_eq_sum_re {d n p : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin p) ℝ) (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    cyclicSDPObj U x Ω =
      ∑ m : Fin d, ∑ i : Fin n, ∑ j : Fin n, (star (cyclicDataSlice U x m i j) * Ω m i j).re := by
  rw [cyclicSDPObj_apply, Complex.re_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [complexFrobInner_eq_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.re_sum _ _

/-- Forward map from `eqn:fullSDP` matrices $Y \in \mathbb{R}^{nd \times nd}$ to
`eqn:cyclic_SDP` tensors $\Omega \in \mathbb{C}^{n \times n \times d}$. -/
noncomputable def fullSDPToCyclic {d n : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) : Fin d → Matrix (Fin n) (Fin n) ℂ :=
  fun m ↦ Matrix.of fun i j ↦ (U.1ᴴ * (blockExtract Y i j).map (algebraMap ℝ ℂ) * U.1) m m
theorem fullSDPToCyclic_def {d n : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) : fullSDPToCyclic U Y = fun m ↦
      Matrix.of fun i j ↦ (U.1ᴴ * (blockExtract Y i j).map (algebraMap ℝ ℂ) * U.1) m m := by rfl
@[simp, grind =] theorem fullSDPToCyclic_apply {d n : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (m : Fin d) (i j : Fin n) :
    fullSDPToCyclic U Y m i j =
      (U.1ᴴ * (blockExtract Y i j).map (algebraMap ℝ ℂ) * U.1) m m := by rfl

/-- Backward map from `eqn:cyclic_SDP` tensors $\Omega \in \mathbb{C}^{n \times n \times d}$ to
real block matrices $Y \in \mathbb{R}^{nd \times nd}$. -/
noncomputable def cyclicToFullSDP {d n : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun p q ↦ ((U.1 * Matrix.diagonal (fun m ↦ Ω m p.1 q.1) * U.1ᴴ) p.2 q.2).re
theorem cyclicToFullSDP_def {d n : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ) : cyclicToFullSDP U Ω = Matrix.of fun p q ↦
      ((U.1 * Matrix.diagonal (fun m ↦ Ω m p.1 q.1) * U.1ᴴ) p.2 q.2).re := by rfl
@[simp, grind =] theorem cyclicToFullSDP_apply {d n : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ) (p q : Fin n × Fin d) : cyclicToFullSDP U Ω p q =
      ((U.1 * Matrix.diagonal (fun m ↦ Ω m p.1 q.1) * U.1ᴴ) p.2 q.2).re := by rfl
@[simp] theorem blockExtract_cyclicToFullSDP {d n : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : blockExtract (cyclicToFullSDP U Ω) i j =
      (U.1 * Matrix.diagonal (fun m ↦ Ω m i j) * U.1ᴴ).map Complex.re := by
  ext a b; simp [blockExtract_apply, cyclicToFullSDP_apply]

private noncomputable def unitConjDiagLinear {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℂ) where
  toFun M m := (U.1ᴴ * M.map (algebraMap ℝ ℂ) * U.1) m m
  map_add' A B := by ext m; simp [Matrix.map_add, Matrix.add_mul, Matrix.mul_add]
  map_smul' r A := by
    ext m; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.coe_algebraMap, Complex.ofReal_mul, Pi.smul_apply,
      Complex.real_smul, RingHom.id_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma posSemidef_map_complex {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : (A.map (algebraMap ℝ ℂ)).PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let V : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let R : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) * Vᵀ
  have hspec : A = Rᵀ * R := by
    have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) =
        Matrix.diagonal hA.isHermitian.eigenvalues := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
      · simp [hij]
    calc A = V * Matrix.diagonal hA.isHermitian.eigenvalues * star V :=
          hA.isHermitian.spectral_theorem
      _ = (V * Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i))) *
            (Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) * Vᵀ) := by
          rw [← hdiag]; change V * (Matrix.diagonal _ * Matrix.diagonal _) * Vᵀ = _
          simp only [Matrix.mul_assoc]
      _ = Rᵀ * R := by simp [R, Matrix.transpose_mul]
  rw [hspec, Matrix.map_mul, map_transpose_eq_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma posSemidef_of_map_complex {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℝ} (hA : (A.map (algebraMap ℝ ℂ)).PosSemidef) : A.PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j; apply RingHom.injective (algebraMap ℝ ℂ)
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrFun (congrFun hA.isHermitian.eq i) j
  · let vC : ι → ℂ := fun i ↦ (v i : ℂ)
    have hq : ((star v ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) = star vC ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ vC) := by
      simp [dotProduct, Matrix.mulVec, vC, Finset.mul_sum]
    have hre := (Complex.le_def.mp (hA.dotProduct_mulVec_nonneg vC)).1
    rw [← hq, Complex.ofReal_re] at hre; exact hre

private lemma posSemidef_slice_of_real_posSemidef {d n : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    {Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hY : Y.PosSemidef) (m : Fin d) :
    (fullSDPToCyclic U Y m).PosSemidef := by
  let E : Matrix (Fin n × Fin d) (Fin n) ℂ :=
    Matrix.of fun p j ↦ if p.1 = j then U.1 p.2 m else 0
  have hEq : fullSDPToCyclic U Y m = Eᴴ * Y.map (algebraMap ℝ ℂ) * E := by
    ext i j; simp only [fullSDPToCyclic_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, E,
      blockExtract_apply, Matrix.map_apply, Complex.coe_algebraMap, Matrix.of_apply]
    have h1 : ∀ x : Fin n × Fin d, (∑ y : Fin n × Fin d, star (if y.1 = i then U.1 y.2 m else 0) *
        (Y y x : ℂ)) = ∑ a : Fin d, star (U.1 a m) * (Y (i, a) x : ℂ) := fun x ↦ by
      rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [apply_ite star, ite_mul]
    simp_rw [h1]; rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [mul_ite]
  rw [hEq]; exact (posSemidef_map_complex hY).conjTranspose_mul_mul_same E

private lemma frobInner_stackedDataGram_eq_of_block_diag {d n : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hblk : ∀ i j : Fin n, (blockExtract Y i j).map (algebraMap ℝ ℂ) =
      U.1 * Matrix.diagonal (fun m ↦ Ω m i j) * U.1ᴴ) :
    frobInner (stackedDataGram x) Y = cyclicSDPObj U (fun i ↦ vecToColMatrix (x i)) Ω := by
  rw [frobInner_eq_sum_blockExtract, sum_real_eq_sum_complex_re _
    (fun m i j ↦ star (cyclicDataSlice U (fun i ↦ vecToColMatrix (x i)) m i j) * Ω m i j)
    (fun i j ↦ by
      rw [blockExtract_stackedDataGram, ← vecToColMatrix_mul_transpose]
      exact frobInner_mul_transpose_eq_sum_slice U (fun i ↦ vecToColMatrix (x i)) i j
        (blockExtract Y i j) (fun m ↦ Ω m i j) (hblk i j))]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ (complexFrobInner_eq_sum _ _).symm

section
variable {d n k : ℕ}
  (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (g : Matrix.orthogonalGroup (Fin d) ℝ)
  (hG : (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)) = Set.range (fun t : Fin k ↦ g ^ t.1))
  (U : Matrix.unitaryGroup (Fin d) ℂ) (ω : Fin d → ℂ)
  (hg : g.1.map (algebraMap ℝ ℂ) = U.1 * Matrix.diagonal ω * U.1ᴴ)
include G g hG U ω hg

private lemma unitConjDiagLinear_image_group :
    unitConjDiagLinear U '' ((fun h : G ↦ h.1.1) '' Set.univ) =
      Set.range (fun t : Fin k ↦ cyclicModeVec ω t.1) := by
  have hdiag : ∀ t : Fin k, unitConjDiagLinear U (g ^ t.1).1 = cyclicModeVec ω t.1 := fun t ↦ by
    ext m; change (U.1ᴴ * (g ^ t.1).1.map (algebraMap ℝ ℂ) * U.1) m m = ω m ^ t.1
    rw [orthMat_pow_map_complex g U ω hg t.1, conj_unitary_diag, Matrix.diagonal_apply_eq]
  ext v; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨h, rfl⟩
    have hh : h.1 ∈ (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)) := h.2
    rw [hG] at hh; rcases hh with ⟨t, ht⟩; exact ⟨t, by rw [← ht, hdiag t]⟩
  · rintro ⟨t, rfl⟩
    have ht : g ^ t.1 ∈ (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)) := by rw [hG]; exact ⟨t, rfl⟩
    exact ⟨⟨g ^ t.1, ht⟩, hdiag t⟩

/-- Forward feasibility preservation: if $Y$ is feasible for `IsFrechetSDPFeasible G Y` for
cyclic $G = \langle g \rangle$, then `fullSDPToCyclic U Y` is feasible for
`IsCyclicSDPFeasible k ω`. -/
theorem isCyclicSDPFeasible_fullSDPToCyclic
    {Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hY : IsFrechetSDPFeasible G Y) :
    IsCyclicSDPFeasible k ω (fullSDPToCyclic U Y) := by
  rw [isFrechetSDPFeasible_iff] at hY; rw [isCyclicSDPFeasible_iff]
  refine ⟨fun m i ↦ ?_, fun i j ↦ ?_, fun m ↦ posSemidef_slice_of_real_posSemidef U hY.1 m⟩
  · rw [fullSDPToCyclic_apply, hY.2.1 i, map_one_complex, Matrix.mul_one,
      unitary_conjTranspose_mul_self U, Matrix.one_apply_eq]
  · have himg : (fun m : Fin d ↦ fullSDPToCyclic U Y m i j) =
        unitConjDiagLinear U (blockExtract Y i j) := rfl
    rw [himg, ← unitConjDiagLinear_image_group G g hG U ω hg, ← LinearMap.image_convexHull]
    exact Set.mem_image_of_mem _ (hY.2.2 i j)

private lemma fullSDPToCyclic_map_complex_eq
    {Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hY : IsFrechetSDPFeasible G Y) (i j : Fin n) :
    (blockExtract Y i j).map (algebraMap ℝ ℂ) =
      U.1 * Matrix.diagonal (fun m ↦ fullSDPToCyclic U Y m i j) * U.1ᴴ := by
  rw [isFrechetSDPFeasible_iff] at hY
  let C : Set (Matrix (Fin d) (Fin d) ℝ) :=
    {M | U.1ᴴ * M.map (algebraMap ℝ ℂ) * U.1 =
      Matrix.diagonal (fun m ↦ (U.1ᴴ * M.map (algebraMap ℝ ℂ) * U.1) m m)}
  have hCconv : Convex ℝ C := fun A hA B hB a b _ _ _ ↦ by
    have hm : (a • A + b • B).map (algebraMap ℝ ℂ) =
        (a : ℂ) • A.map (algebraMap ℝ ℂ) + (b : ℂ) • B.map (algebraMap ℝ ℂ) := by
      ext p q; simp [Complex.real_smul]
    change U.1ᴴ * (a • A + b • B).map (algebraMap ℝ ℂ) * U.1 = _
    rw [hm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hA, hB]
    ext p q; by_cases h : p = q <;> simp [h]
  have hsub : ((fun h : G ↦ h.1.1) '' Set.univ) ⊆ C := by
    rintro _ ⟨h, -, rfl⟩
    have hh : h.1 ∈ (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)) := h.2
    rw [hG] at hh; rcases hh with ⟨t, ht⟩
    have hd : U.1ᴴ * h.1.1.map (algebraMap ℝ ℂ) * U.1 = Matrix.diagonal (fun m ↦ ω m ^ t.1) := by
      rw [← ht, orthMat_pow_map_complex g U ω hg t.1, conj_unitary_diag]
    change U.1ᴴ * h.1.1.map (algebraMap ℝ ℂ) * U.1 = _
    rw [hd]; ext p q; by_cases hm : p = q <;> simp [hm]
  have hmem := convexHull_min hsub hCconv (hY.2.2 i j)
  calc (blockExtract Y i j).map (algebraMap ℝ ℂ)
      = (U.1 * U.1ᴴ) * (blockExtract Y i j).map (algebraMap ℝ ℂ) * (U.1 * U.1ᴴ) := by
        rw [unitary_mul_conjTranspose_self U, Matrix.one_mul, Matrix.mul_one]
    _ = U.1 * (U.1ᴴ * (blockExtract Y i j).map (algebraMap ℝ ℂ) * U.1) * U.1ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U.1 * Matrix.diagonal (fun m ↦ fullSDPToCyclic U Y m i j) * U.1ᴴ := by rw [hmem]; rfl

/-- Left-inverse property: `cyclicToFullSDP U (fullSDPToCyclic U Y) = Y` for every
`IsFrechetSDPFeasible G Y`. -/
theorem cyclicToFullSDP_fullSDPToCyclic
    {Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hY : IsFrechetSDPFeasible G Y) :
    cyclicToFullSDP U (fullSDPToCyclic U Y) = Y := by
  apply blockMatrix_ext; intro i j
  rw [blockExtract_cyclicToFullSDP, ← fullSDPToCyclic_map_complex_eq G g hG U ω hg hY i j,
    map_re_map_algebraMap]

/-- Objective agreement under the forward map:
$\langle x x^\top, Y \rangle_F = \mathrm{Re} \langle \mathcal{Z}, \Omega \rangle$. -/
theorem frobInner_stackedDataGram_eq_cyclicSDPObj_fullSDPToCyclic
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hY : IsFrechetSDPFeasible G Y) :
    frobInner (stackedDataGram x) Y =
      cyclicSDPObj U (fun i ↦ vecToColMatrix (x i)) (fullSDPToCyclic U Y) :=
  frobInner_stackedDataGram_eq_of_block_diag U x Y (fullSDPToCyclic U Y)
    (fullSDPToCyclic_map_complex_eq G g hG U ω hg hY)

private lemma blockExtract_cyclicToFullSDP_mem_convexHull
    (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hconv : ∀ i j : Fin n, (fun m : Fin d ↦ Ω m i j) ∈
      convexHull ℝ (Set.range (fun t : Fin k ↦ cyclicModeVec ω t.1))) (i j : Fin n) :
    blockExtract (cyclicToFullSDP U Ω) i j ∈ convexHull ℝ ((fun h : G ↦ h.1.1) '' Set.univ) ∧
      (blockExtract (cyclicToFullSDP U Ω) i j).map (algebraMap ℝ ℂ) =
        U.1 * Matrix.diagonal (fun m ↦ Ω m i j) * U.1ᴴ := by
  let S : Set (Matrix (Fin d) (Fin d) ℝ) := (fun h : G ↦ h.1.1) '' Set.univ
  let C : Set (Fin d → ℂ) :=
    {v | ∃ A ∈ convexHull ℝ S, U.1 * Matrix.diagonal v * U.1ᴴ = A.map (algebraMap ℝ ℂ)}
  have hCconv : Convex ℝ C := fun v₁ ⟨A₁, hA₁, hv₁⟩ v₂ ⟨A₂, hA₂, hv₂⟩ a b ha hb hab ↦ by
    refine ⟨a • A₁ + b • A₂, (convex_convexHull ℝ S) hA₁ hA₂ ha hb hab, ?_⟩
    have hdiag : Matrix.diagonal (a • v₁ + b • v₂) =
        (a : ℂ) • Matrix.diagonal v₁ + (b : ℂ) • Matrix.diagonal v₂ := by
      ext p q; by_cases h : p = q <;> simp [h, Complex.real_smul]
    have hmap : (a • A₁ + b • A₂).map (algebraMap ℝ ℂ) =
        (a : ℂ) • A₁.map (algebraMap ℝ ℂ) + (b : ℂ) • A₂.map (algebraMap ℝ ℂ) := by
      ext p q; simp [Complex.real_smul]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hv₁, hv₂, hmap]
  have hsub : Set.range (fun t : Fin k ↦ cyclicModeVec ω t.1) ⊆ C := by
    rintro _ ⟨t, rfl⟩
    have ht : g ^ t.1 ∈ (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)) := by rw [hG]; exact ⟨t, rfl⟩
    exact ⟨(g ^ t.1).1, subset_convexHull ℝ S ⟨⟨g ^ t.1, ht⟩, Set.mem_univ _, rfl⟩,
      (orthMat_pow_map_complex g U ω hg t.1).symm⟩
  obtain ⟨A, hA, hAeq⟩ := convexHull_min hsub hCconv (hconv i j)
  have hblk : blockExtract (cyclicToFullSDP U Ω) i j = A := by
    rw [blockExtract_cyclicToFullSDP, hAeq, map_re_map_algebraMap]
  rw [hblk]; exact ⟨hA, hAeq.symm⟩

/-- Right-inverse property: `fullSDPToCyclic U (cyclicToFullSDP U Ω) = Ω` whenever each slice
fiber lies in $\mathrm{conv}\{\chi_t\}_{t=0}^{k-1}$. -/
theorem fullSDPToCyclic_cyclicToFullSDP (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hconv : ∀ i j : Fin n, (fun m : Fin d ↦ Ω m i j) ∈
      convexHull ℝ (Set.range (fun t : Fin k ↦ cyclicModeVec ω t.1))) :
    fullSDPToCyclic U (cyclicToFullSDP U Ω) = Ω := by
  ext m i j
  rw [fullSDPToCyclic_apply,
    (blockExtract_cyclicToFullSDP_mem_convexHull G g hG U ω hg Ω hconv i j).2,
    conj_unitary_diag, Matrix.diagonal_apply_eq]

private lemma posSemidef_cyclicToFullSDP
    {Ω : Fin d → Matrix (Fin n) (Fin n) ℂ} (hΩ : IsCyclicSDPFeasible k ω Ω) :
    (cyclicToFullSDP U Ω).PosSemidef := by
  refine posSemidef_of_map_complex ?_
  let F : Fin d → Matrix (Fin n × Fin d) (Fin n) ℂ :=
    fun m ↦ Matrix.of fun p j ↦ if p.1 = j then U.1 p.2 m else 0
  have hsum : (cyclicToFullSDP U Ω).map (algebraMap ℝ ℂ) = ∑ m : Fin d, F m * Ω m * (F m)ᴴ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hblk := (blockExtract_cyclicToFullSDP_mem_convexHull G g hG U ω hg Ω hΩ.2.1 i j).2
    have hcentry : (cyclicToFullSDP U Ω (i, a) (j, b) : ℂ) =
        ∑ m : Fin d, U.1 a m * Ω m i j * star (U.1 b m) := by
      simpa [blockExtract_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, Finset.mul_sum] using congrFun (congrFun hblk a) b
    have hm_entry : ∀ m : Fin d, (F m * Ω m * (F m)ᴴ) (i, a) (j, b) =
        U.1 a m * Ω m i j * star (U.1 b m) := fun m ↦ by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, F, Matrix.of_apply]
      have h1 : ∀ x : Fin n, (∑ y : Fin n, (if i = y then U.1 a m else 0) * Ω m y x) =
          U.1 a m * Ω m i x := fun x ↦ by simp [ite_mul]
      simp_rw [h1]; simp [apply_ite star, mul_ite]
    simp only [Matrix.map_apply, Complex.coe_algebraMap, Matrix.sum_apply, hm_entry, hcentry]
  rw [hsum]; exact posSemidef_sum _ _ fun m _ ↦ (hΩ.2.2 m).mul_mul_conjTranspose_same (F m)

/-- Backward feasibility preservation: if $\Omega$ is feasible for `IsCyclicSDPFeasible k ω`, then
`cyclicToFullSDP U Ω` is feasible for `IsFrechetSDPFeasible G`. -/
theorem isFrechetSDPFeasible_cyclicToFullSDP
    {Ω : Fin d → Matrix (Fin n) (Fin n) ℂ} (hΩ : IsCyclicSDPFeasible k ω Ω) :
    IsFrechetSDPFeasible G (cyclicToFullSDP U Ω) := by
  rw [isFrechetSDPFeasible_iff]
  refine ⟨posSemidef_cyclicToFullSDP G g hG U ω hg hΩ, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hdiag : Matrix.diagonal (fun m : Fin d ↦ Ω m i i) = 1 := by
      ext m₁ m₂; by_cases hm : m₁ = m₂ <;> simp [Matrix.one_apply, hm, hΩ.1 _ i]
    rw [blockExtract_cyclicToFullSDP, hdiag, Matrix.mul_one, unitary_mul_conjTranspose_self U]
    ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  · exact (blockExtract_cyclicToFullSDP_mem_convexHull G g hG U ω hg Ω hΩ.2.1 i j).1

/-- Objective agreement under the backward map:
$\langle x x^\top, \mathrm{cyclicToFullSDP}(U, \Omega) \rangle_F =
\mathrm{Re} \langle \mathcal{Z}, \Omega \rangle$. -/
theorem frobInner_stackedDataGram_cyclicToFullSDP
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (Ω : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hconv : ∀ i j : Fin n, (fun m : Fin d ↦ Ω m i j) ∈
      convexHull ℝ (Set.range (fun t : Fin k ↦ cyclicModeVec ω t.1))) :
    frobInner (stackedDataGram x) (cyclicToFullSDP U Ω) =
      cyclicSDPObj U (fun i ↦ vecToColMatrix (x i)) Ω :=
  frobInner_stackedDataGram_eq_of_block_diag U x (cyclicToFullSDP U Ω) Ω
    fun i j ↦ (blockExtract_cyclicToFullSDP_mem_convexHull G g hG U ω hg Ω hconv i j).2

/-- Explicit equivalence between the primal feasible set of `eqn:fullSDP` and the primal feasible
set of `eqn:cyclic_SDP`. -/
noncomputable def cyclicSDPFeasibleEquiv :
    {Y : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ // IsFrechetSDPFeasible G Y} ≃
      {Ω : Fin d → Matrix (Fin n) (Fin n) ℂ // IsCyclicSDPFeasible k ω Ω} where
  toFun Y := ⟨fullSDPToCyclic U Y.1, isCyclicSDPFeasible_fullSDPToCyclic G g hG U ω hg Y.2⟩
  invFun Ω := ⟨cyclicToFullSDP U Ω.1, isFrechetSDPFeasible_cyclicToFullSDP G g hG U ω hg Ω.2⟩
  left_inv Y := Subtype.ext (cyclicToFullSDP_fullSDPToCyclic G g hG U ω hg Y.2)
  right_inv Ω := Subtype.ext (fullSDPToCyclic_cyclicToFullSDP G g hG U ω hg Ω.1 Ω.2.2.1)

/-- Exact equality of achievable objective value sets between `eqn:fullSDP` and
`eqn:cyclic_SDP`. -/
theorem image_frechetSDP_eq_image_cyclicSDP (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (frobInner (stackedDataGram x)) '' {Y | IsFrechetSDPFeasible G Y} =
      (cyclicSDPObj U (fun i ↦ vecToColMatrix (x i))) '' {Ω | IsCyclicSDPFeasible k ω Ω} := by
  ext r; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨fullSDPToCyclic U Y, isCyclicSDPFeasible_fullSDPToCyclic G g hG U ω hg hY,
      (frobInner_stackedDataGram_eq_cyclicSDPObj_fullSDPToCyclic G g hG U ω hg x hY).symm⟩
  · rintro ⟨Ω, hΩ, rfl⟩
    exact ⟨cyclicToFullSDP U Ω, isFrechetSDPFeasible_cyclicToFullSDP G g hG U ω hg hΩ,
      frobInner_stackedDataGram_cyclicToFullSDP G g hG U ω hg x Ω hΩ.2.1⟩

theorem bddAbove_image_cyclicSDP (x : Fin n → EuclideanSpace ℝ (Fin d)) : BddAbove
    ((cyclicSDPObj U (fun i ↦ vecToColMatrix (x i))) '' {Ω | IsCyclicSDPFeasible k ω Ω}) := by
  rw [← image_frechetSDP_eq_image_cyclicSDP G g hG U ω hg x]; exact bddAbove_image_frechetSDP G x

/-- Main equivalence theorem (`eqn:cyclic_SDP` ↔ `eqn:fullSDP`): for any cyclic orthogonal
group $G = \langle g \rangle \le O(d)$ with unitary diagonalization $g = U D U^*$, the supremum
of the full $nd \times nd$ Fréchet mean SDP equals the supremum of the $n \times n \times d$ cyclic
action Fréchet mean SDP. -/
theorem sSup_frechetSDP_eq_sSup_cyclicSDP (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sSup ((frobInner (stackedDataGram x)) '' {Y | IsFrechetSDPFeasible G Y}) = sSup
      ((cyclicSDPObj U (fun i ↦ vecToColMatrix (x i))) '' {Ω | IsCyclicSDPFeasible k ω Ω}) := by
  rw [image_frechetSDP_eq_image_cyclicSDP G g hG U ω hg x]

/-- Fréchet mean optimality via the cyclic SDP: if `fullSDPToCyclic U (tupleBlockMatrix h)`
maximizes `cyclicSDPObj` over `IsCyclicSDPFeasible k ω`, then the $G$-orbit of the aligned
Euclidean mean $\frac{1}{n} \sum_{i=1}^n h_i x_i$ is a Fréchet mean of $[x_1], \dots, [x_n]$ in
$\mathbb{R}^d / G$. -/
theorem isFrechetMeanMetric_of_isCyclicSDPOptimal_tupleBlockMatrix
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (h : Fin n → G)
    (hOpt : ∀ Ω : Fin d → Matrix (Fin n) (Fin n) ℂ, IsCyclicSDPFeasible k ω Ω →
      cyclicSDPObj U (fun i ↦ vecToColMatrix (x i)) Ω ≤
        cyclicSDPObj U (fun i ↦ vecToColMatrix (x i)) (fullSDPToCyclic U (tupleBlockMatrix h))) :
    IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i))
      (orbitMk (orthMatSubgroup G) (euclideanMean fun i ↦ orthMatToLIE (h i).1 (x i))) := by
  have hGcomp : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)) :=
    (@Set.toFinite _ _ (by rw [hG]; exact Set.finite_range _)).isCompact
  refine isFrechetMeanMetric_of_isFrechetSDPOptimal_tupleBlockMatrix hGcomp x h fun Y hY ↦ ?_
  rw [frobInner_stackedDataGram_eq_cyclicSDPObj_fullSDPToCyclic G g hG U ω hg x hY,
    frobInner_stackedDataGram_eq_cyclicSDPObj_fullSDPToCyclic G g hG U ω hg x
      (isFrechetSDPFeasible_tupleBlockMatrix h)]
  exact hOpt _ (isCyclicSDPFeasible_fullSDPToCyclic G g hG U ω hg hY)

end

/-! ## Non-Vacuity Witness: Order-4 Planar Rotation Group $C_4 \le O(2)$ -/

/-- Counterclockwise $90^\circ$ rotation matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}
\in O(2)$ of order $4$. -/
def rot4OrthMat : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mpr (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])⟩

private lemma rot4OrthMat_pow_four : rot4OrthMat ^ 4 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rot4OrthMat, pow_succ]

/-- Cyclic subgroup $C_4 \le O(2)$ generated by $90^\circ$ rotation `rot4OrthMat`. -/
def rot4Subgroup : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ) where
  carrier := Set.range (fun t : Fin 4 ↦ rot4OrthMat ^ t.1)
  one_mem' := ⟨⟨0, by decide⟩, pow_zero _⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; refine ⟨⟨(a.1 + b.1) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [← pow_add]; have hdiv := Nat.div_add_mod (a.1 + b.1) 4
    conv_rhs => rw [← hdiv, pow_add, pow_mul, rot4OrthMat_pow_four, one_pow, one_mul]
  inv_mem' := by
    rintro _ ⟨a, rfl⟩; refine ⟨⟨(4 - a.1) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [eq_comm, inv_eq_iff_mul_eq_one, ← pow_add]; fin_cases a <;> simp [rot4OrthMat_pow_four]

private lemma inv_sqrt_two_mul_star_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hst : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  rw [hst, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Unitary eigenvector matrix
$U = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ -i & i \end{pmatrix} \in U(2)$ diagonalizing
`rot4OrthMat`. -/
noncomputable def rot4Unitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; -Complex.I, Complex.I],
    Matrix.mem_unitaryGroup_iff.mpr (by
      let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -Complex.I, Complex.I]
      have hM : M * Mᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply] <;> norm_num
      change (((Real.sqrt 2 : ℂ)⁻¹) • M) * (((Real.sqrt 2 : ℂ)⁻¹) • M)ᴴ = 1
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_sqrt_two_mul_star_self, hM, smul_smul]; norm_num)⟩

/-- Eigenvalue tuple $\omega = (i, -i)$ of `rot4OrthMat` satisfying $\omega_m^4 = 1$. -/
def rot4Eigvals : Fin 2 → ℂ := ![Complex.I, -Complex.I]

theorem rot4Eigvals_pow_four (m : Fin 2) : rot4Eigvals m ^ 4 = 1 := by
  fin_cases m
  · change Complex.I ^ 4 = 1
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  · change (-Complex.I) ^ 4 = 1
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num

theorem rot4OrthMat_diagonalization :
    rot4OrthMat.1.map (algebraMap ℝ ℂ) =
      rot4Unitary.1 * Matrix.diagonal rot4Eigvals * rot4Unitary.1ᴴ := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -Complex.I, Complex.I]
  have hM : M * Matrix.diagonal rot4Eigvals * Mᴴ =
      (2 : ℂ) • rot4OrthMat.1.map (algebraMap ℝ ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, rot4OrthMat, rot4Eigvals, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two] <;> norm_num
  have hU : rot4Unitary.1 = ((Real.sqrt 2 : ℂ)⁻¹) • M := rfl
  rw [hU, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_star_self, hM, smul_smul]; norm_num

/-- Non-vacuity witness: the order-4 planar rotation group `rot4Subgroup` on $\mathbb{R}^2$ is
non-trivial, satisfies all hypotheses of `sSup_frechetSDP_eq_sSup_cyclicSDP`, and has equal
primal SDP suprema on a non-trivial 2-point dataset. -/
theorem cyclicSDP_nonvacuity_witness :
    rot4OrthMat ≠ 1 ∧
      (rot4Subgroup : Set (Matrix.orthogonalGroup (Fin 2) ℝ)) =
        Set.range (fun t : Fin 4 ↦ rot4OrthMat ^ t.1) ∧
      (∀ m : Fin 2, rot4Eigvals m ^ 4 = 1) ∧
      rot4OrthMat.1.map (algebraMap ℝ ℂ) =
        rot4Unitary.1 * Matrix.diagonal rot4Eigvals * rot4Unitary.1ᴴ ∧
      let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
      sSup ((frobInner (stackedDataGram x)) '' {Y | IsFrechetSDPFeasible rot4Subgroup Y}) =
        sSup ((cyclicSDPObj rot4Unitary (fun i ↦ vecToColMatrix (x i))) ''
          {Ω | IsCyclicSDPFeasible 4 rot4Eigvals Ω}) := by
  refine ⟨?_, rfl, rot4Eigvals_pow_four, rot4OrthMat_diagonalization, ?_⟩
  · intro h; have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1; simp [rot4OrthMat] at h01
  · intro x; exact sSup_frechetSDP_eq_sSup_cyclicSDP rot4Subgroup rot4OrthMat rfl
      rot4Unitary rot4Eigvals rot4OrthMat_diagonalization x

end Papers.arxiv_2610_24191
