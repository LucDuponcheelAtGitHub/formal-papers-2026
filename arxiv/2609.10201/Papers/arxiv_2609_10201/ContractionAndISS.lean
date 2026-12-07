module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diana Vieira Fernandes and Carlos Santos Silva, "Distributed Vector Assembly via Selector-Anchored
Diffusion with Local Innovation", arXiv:2609.10201 (v2), https://arxiv.org/abs/2609.10201v2.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2609_10201.RecurrenceGain
public import Papers.arxiv_2609_10201.SelectorDynamics

/-!
# Inner-Loop Contraction, Input-to-State Stability, and Tracking Bounds

Formalizes Euclidean norm identities for selector-assembled and consensus-stacked vectors, the
operator-norm contraction factor $\sigma = \|\mathbf A_{\mathrm{sys}}\|_2$, failure of additive
source averaging without selector anchoring (`prop:no_avg`), coordinate-subspace invariance and
grounded diffusion spectral characterization (`rem:subspace`), global inner-loop contraction
(`lem:contraction`), finite-$T$ contraction and outer-step input-to-state stability
(`thm:iss_2ts`), and ultimate tracking under bounded outer variation (`cor:tracking`) from
Section IV and Appendix B of `arXiv:2609.10201v2` under standard Lean axioms.

## Main declarations

- **Euclidean conversions and block-norm identities**:
  - `Papers.arxiv_2609_10201.toEucl`, `Papers.arxiv_2609_10201.ofEucl`,
    `Papers.arxiv_2609_10201.norm_toEucl_sq`, `Papers.arxiv_2609_10201.inner_toEucl`,
    `Papers.arxiv_2609_10201.norm_toEucl_consensusStack`,
    `Papers.arxiv_2609_10201.norm_toEucl_assembleVec`.
- **Contraction factor and grounded diffusion (`rem:subspace`)**:
  - `Papers.arxiv_2609_10201.dliContractionFactor`,
    `Papers.arxiv_2609_10201.groundedDiffusionMat`,
    `Papers.arxiv_2609_10201.norm_stackedSystemMat_mulVec_le`,
    `Papers.arxiv_2609_10201.dliContractionFactor_eq_sup_grounded`.
- **Failure of additive-source averaging (`prop:no_avg`)**:
  - `Papers.arxiv_2609_10201.no_fixed_point_additive_averaging_of_ne_zero`,
    `Papers.arxiv_2609_10201.fixed_point_additive_averaging_zero_iff`,
    `Papers.arxiv_2609_10201.failure_of_additive_averaging`.
- **Global inner-loop contraction (`lem:contraction`)**:
  - `Papers.arxiv_2609_10201.lapMatrix_isHermitian`,
    `Papers.arxiv_2609_10201.lapMatrix_eigenvalues_nonneg`,
    `Papers.arxiv_2609_10201.lapMatrix_eigenvalue_pos_of_connected`,
    `Papers.arxiv_2609_10201.dliContractionFactor_lt_one`,
    `Papers.arxiv_2609_10201.unique_fixed_point_dliStackedStep`.
- **Two-time-scale ISS and bounded-variation tracking (`thm:iss_2ts`, `cor:tracking`)**:
  - `Papers.arxiv_2609_10201.inner_contraction_T`,
    `Papers.arxiv_2609_10201.outer_step_iss`,
    `Papers.arxiv_2609_10201.dliOuterRun`,
    `Papers.arxiv_2609_10201.tracking_bound_of_bounded_variation`,
    `Papers.arxiv_2609_10201.tracking_bound_of_bounded_variation_of_spectral`.

## Source correspondence

- `arXiv_version_1.tex` (`arXiv:2609.10201v2`):
  - Section IV.B (`lem:contraction`, `prop:no_avg`, `rem:subspace`) and Appendix B.1–B.3:
    `dliContractionFactor`, `groundedDiffusionMat`,
    `no_fixed_point_additive_averaging_of_ne_zero`,
    `fixed_point_additive_averaging_zero_iff`, `failure_of_additive_averaging`,
    `dliContractionFactor_eq_sup_grounded`,
    `lapMatrix_isHermitian`, `lapMatrix_eigenvalues_nonneg`,
    `lapMatrix_eigenvalue_pos_of_connected`, `dliContractionFactor_lt_one`,
    `unique_fixed_point_dliStackedStep`.
  - Section IV.C–D (`thm:iss_2ts`, `cor:tracking`) and Appendix B.5, B.7:
    `inner_contraction_T`, `outer_step_iss`, `dliOuterRun`,
    `tracking_bound_of_bounded_variation`, `tracking_bound_of_bounded_variation_of_spectral`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2609_10201

/-! ### Euclidean vector conversions and block-norm identities -/

/-- Embed a coordinate vector `v : ι → ℝ` into `EuclideanSpace ℝ ι`. -/
def toEucl {ι : Type*} (v : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 v

/-- Extract the underlying coordinate function `ι → ℝ` from `EuclideanSpace ℝ ι`. -/
def ofEucl {ι : Type*} (v : EuclideanSpace ℝ ι) : ι → ℝ :=
  v.ofLp

/-- Defining equation for `toEucl`. -/
theorem toEucl_def {ι : Type*} (v : ι → ℝ) :
    toEucl v = WithLp.toLp 2 v := rfl

/-- Defining equation for `ofEucl`. -/
theorem ofEucl_def {ι : Type*} (v : EuclideanSpace ℝ ι) :
    ofEucl v = v.ofLp := rfl

/-- Coordinate evaluation of `toEucl v`. -/
@[simp]
theorem toEucl_apply {ι : Type*} (v : ι → ℝ) (i : ι) :
    toEucl v i = v i := rfl

/-- Coordinate evaluation of `ofEucl v`. -/
@[simp]
theorem ofEucl_apply {ι : Type*} (v : EuclideanSpace ℝ ι) (i : ι) :
    ofEucl v i = v i := rfl

/-- Left inverse between `ofEucl` and `toEucl`. -/
@[simp]
theorem ofEucl_toEucl {ι : Type*} (v : ι → ℝ) :
    ofEucl (toEucl v) = v := rfl

/-- Right inverse between `toEucl` and `ofEucl`. -/
@[simp]
theorem toEucl_ofEucl {ι : Type*} (v : EuclideanSpace ℝ ι) :
    toEucl (ofEucl v) = v := rfl

@[simp]
theorem toEucl_zero {ι : Type*} :
    toEucl (0 : ι → ℝ) = 0 := rfl

@[simp]
theorem toEucl_add {ι : Type*} (u v : ι → ℝ) :
    toEucl (u + v) = toEucl u + toEucl v := rfl

@[simp]
theorem toEucl_sub {ι : Type*} (u v : ι → ℝ) :
    toEucl (u - v) = toEucl u - toEucl v := rfl

@[simp]
theorem toEucl_neg {ι : Type*} (v : ι → ℝ) :
    toEucl (-v) = -toEucl v := rfl

@[simp]
theorem toEucl_smul {ι : Type*} (c : ℝ) (v : ι → ℝ) :
    toEucl (c • v) = c • toEucl v := rfl

@[simp]
theorem toEucl_eq_zero_iff {ι : Type*} (v : ι → ℝ) :
    toEucl v = 0 ↔ v = 0 :=
  ⟨fun h ↦ congrArg ofEucl h, fun h ↦ by rw [h, toEucl_zero]⟩

/-- Squared Euclidean norm of `toEucl v` expressed as a finite sum of squares. -/
theorem norm_toEucl_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖toEucl v‖ ^ 2 = ∑ i : ι, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Real inner product on `EuclideanSpace ℝ ι` agrees with the matrix `dotProduct`. -/
theorem inner_toEucl {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ⟪toEucl u, toEucl v⟫_ℝ = u ⬝ᵥ v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Euclidean norm of a consensus replica stack:
$\|\mathbf 1_N \otimes v\|_2 = \sqrt{N}\,\|v\|_2$. -/
theorem norm_toEucl_consensusStack (N : ℕ) {d : ℕ} (v : Fin d → ℝ) :
    ‖toEucl (consensusStack N v)‖ = Real.sqrt (N : ℝ) * ‖toEucl v‖ := by
  have hsq : ‖toEucl (consensusStack N v)‖ ^ 2 = (Real.sqrt (N : ℝ) * ‖toEucl v‖) ^ 2 := by
    rw [norm_toEucl_sq, Fintype.sum_prod_type, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg N), norm_toEucl_sq]
    simp [consensusStack_def]
  have h1 : 0 ≤ ‖toEucl (consensusStack N v)‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt (N : ℝ) * ‖toEucl v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith

/-- Block-orthogonality norm identity for assembled vectors (`eq:assembled_vector`):
$\|\sum_{i=1}^N \mathbf E_i u_i\|_2^2 = \sum_{i=1}^N \|u_i\|_2^2$. -/
theorem norm_toEucl_assembleVec {N d : ℕ} (P : SelectorPartition N d)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) :
    ‖toEucl (assembleVec P u)‖ ^ 2 = ∑ i : Fin N, ‖toEucl (u i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toEucl, assembleVec_def,
    dotProduct_sum_selectorMat_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_toEucl, real_inner_self_eq_norm_sq]

/-! ### Contraction factor and grounded diffusion matrix -/

/-- Spectral contraction factor $\sigma := \|\mathbf A_{\mathrm{sys}}\|_2$ of the stacked D+LI
system matrix in the Euclidean operator norm. -/
noncomputable def dliContractionFactor {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α)‖

/-- Defining equation for `dliContractionFactor`. -/
theorem dliContractionFactor_def {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ) :
    dliContractionFactor G P α =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α)‖ := rfl

/-- Non-negativity of `dliContractionFactor`. -/
theorem dliContractionFactor_nonneg {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ) :
    0 ≤ dliContractionFactor G P α :=
  norm_nonneg _

/-- Operator-norm bound for `stackedSystemMat` acting on `EuclideanSpace ℝ (Fin N × Fin d)`. -/
theorem norm_stackedSystemMat_mulVec_le {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖toEucl (stackedSystemMat G P α *ᵥ x.ofLp)‖ ≤ dliContractionFactor G P α * ‖x‖ := by
  have hact : toEucl (stackedSystemMat G P α *ᵥ x.ofLp) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α) x := rfl
  rw [hact, dliContractionFactor_def]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α)).le_opNorm x

/-- Operator-norm bound for `stackedSystemMat` acting on coordinate vectors `Fin N × Fin d → ℝ`. -/
theorem norm_toEucl_stackedSystemMat_mulVec_le {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ) (e : Fin N × Fin d → ℝ) :
    ‖toEucl (stackedSystemMat G P α *ᵥ e)‖ ≤ dliContractionFactor G P α * ‖toEucl e‖ :=
  norm_stackedSystemMat_mulVec_le G P α (toEucl e)

/-- Owner-grounded diffusion matrix $W - \chi_i \chi_i^\top \in \mathbb R^{N \times N}$
obtained by subtracting the rank-one selector anchor at agent $i$. -/
def groundedDiffusionMat {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : ℝ) (i : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  diffusionMat G α - Matrix.single i i 1

/-- Defining equation for `groundedDiffusionMat`. -/
theorem groundedDiffusionMat_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : ℝ) (i : Fin N) :
    groundedDiffusionMat G α i = diffusionMat G α - Matrix.single i i 1 := rfl

/-- Entry formula for `groundedDiffusionMat G α i`. -/
@[simp]
theorem groundedDiffusionMat_apply {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : ℝ) (i a b : Fin N) :
    groundedDiffusionMat G α i a b =
      diffusionMat G α a b - if i = a ∧ i = b then 1 else 0 := by
  rw [groundedDiffusionMat_def, Matrix.sub_apply, Matrix.single_apply]

/-- The owner-grounded diffusion matrix $W - \chi_i \chi_i^\top$ is symmetric. -/
theorem groundedDiffusionMat_isSymm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : ℝ) (i : Fin N) :
    (groundedDiffusionMat G α i).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, groundedDiffusionMat_def,
    Matrix.sub_apply, Matrix.sub_apply, (diffusionMat_isSymm G α).apply a b]
  congr 1
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp [Matrix.single_apply, ha, hb]

/-! ### Proposition 1 (`prop:no_avg`): Failure of additive-source averaging -/

/-- **Proposition 1 (`prop:no_avg`, part 1)**: When $u = \sum_{i=1}^N \mathbf E_i u_i \neq 0$,
the pure additive-source averaging recursion $\mathbf s^{t+1} = (W \otimes I_d)\mathbf s^t +
\mathbf b(u)$ admits no fixed point (by double stochasticity of $W = I_N - \alpha L$). -/
theorem no_fixed_point_additive_averaging_of_ne_zero {N d : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ)
    {u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ} (hu : assembleVec P u ≠ 0) :
    ¬ ∃ s : Fin N × Fin d → ℝ,
      (diffusionMat G α ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ s + stackedSource P u = s := by
  rintro ⟨s, hs⟩
  have hcol : ∀ j : Fin N, ∑ i : Fin N, diffusionMat G α i j = 1 := by
    intro j
    have hrow : ∑ i : Fin N, diffusionMat G α j i = 1 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun (diffusionMat_mulVec_one G α) j
    simpa [(diffusionMat_isSymm G α).apply] using hrow
  apply hu
  ext l
  have hsum_eq := congrArg (fun f : Fin N × Fin d → ℝ ↦ ∑ i : Fin N, f (i, l)) hs
  simp only [Pi.add_apply] at hsum_eq
  rw [Finset.sum_add_distrib] at hsum_eq
  have hw_sum :
      ∑ i : Fin N, ((diffusionMat G α ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ s) (i, l) =
        ∑ j : Fin N, s (j, l) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    have hinner : ∀ i : Fin N,
        ∑ x : Fin N, ∑ y : Fin d, (diffusionMat G α i x * if l = y then 1 else 0) * s (x, y) =
          ∑ x : Fin N, diffusionMat G α i x * s (x, l) := by
      intro i
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul, hcol x, one_mul]
  have hb_sum : ∑ i : Fin N, stackedSource P u (i, l) = assembleVec P u l := by
    rw [assembleVec_def, Finset.sum_apply]
    rfl
  rw [hw_sum, hb_sum] at hsum_eq
  simp only [Pi.zero_apply]
  linarith

/-- **Proposition 1 (`prop:no_avg`, part 2)**: When $u = 0$ (so $\mathbf b(u) = 0$) and
$\alpha > 0$ on a connected graph with $N \ge 2$, the fixed-point set of
$\mathbf s^{t+1} = (W \otimes I_d)\mathbf s^t$ is the entire consensus subspace
$\{\mathbf 1_N \otimes v : v \in \mathbb R^d\}$. -/
theorem fixed_point_additive_averaging_zero_iff {N d : ℕ} (hN : 2 ≤ N)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    {α : ℝ} (hα : 0 < α) (s : Fin N × Fin d → ℝ) :
    (diffusionMat G α ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ s = s ↔
      ∃ v : Fin d → ℝ, s = consensusStack N v := by
  constructor
  · intro hs
    have hconst : ∀ (i j : Fin N) (l : Fin d), s (i, l) = s (j, l) := by
      intro i j l
      have hlap_zero : G.lapMatrix ℝ *ᵥ (fun a : Fin N ↦ s (a, l)) = 0 := by
        ext a
        have ha := congrFun hs (a, l)
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at ha
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply] at ha
        have hw : (diffusionMat G α *ᵥ (fun b : Fin N ↦ s (b, l))) a = s (a, l) := by
          rw [Matrix.mulVec, dotProduct]
          calc
            ∑ b : Fin N, diffusionMat G α a b * s (b, l) =
                ∑ b : Fin N, ∑ y : Fin d,
                  (diffusionMat G α a b * if l = y then 1 else 0) * s (b, y) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp
            _ = s (a, l) := ha
        rw [diffusionMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hw
        have hmul0 : α * (G.lapMatrix ℝ *ᵥ (fun b : Fin N ↦ s (b, l))) a = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left hα.ne'
      exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hlap_zero) i j
        (hG.preconnected i j)
    let i₀ : Fin N := ⟨0, by omega⟩
    refine ⟨fun l ↦ s (i₀, l), ?_⟩
    ext ⟨i, l⟩
    exact hconst i i₀ l
  · rintro ⟨v, rfl⟩
    exact diffusionKronecker_mulVec_consensusStack G α v

/-- **Proposition 1 (`prop:no_avg`, full 3-part statement)**: Under Assumption 1 (`hN : 2 ≤ N`,
`hG : G.Connected`) and `0 < α` with nontrivial dimension `1 ≤ d`, let $F(u) = \{\mathbf s :
(W \otimes I_d)\mathbf s + \mathbf b(u) = \mathbf s\}$ be the fixed-point set of the pure
additive-source averaging recursion. Then:
1. If $u \neq 0$, then $F(u) = \emptyset$;
2. If $u = 0$, then $F(u) = \{\mathbf 1_N \otimes v : v \in \mathbb R^d\}$;
3. $\mathbf 1_N \otimes u$ is never an isolated fixed point of the pure-averaging recursion. -/
theorem failure_of_additive_averaging {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    (P : SelectorPartition N d) {α : ℝ} (hα : 0 < α)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) :
    let fixSet : Set (Fin N × Fin d → ℝ) :=
      {s | (diffusionMat G α ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ s + stackedSource P u = s}
    (assembleVec P u ≠ 0 → fixSet = ∅) ∧
      (assembleVec P u = 0 → fixSet = {s | ∃ v : Fin d → ℝ, s = consensusStack N v}) ∧
      ¬ (consensusStack N (assembleVec P u) ∈ fixSet ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ fixSet,
          ‖toEucl (s - consensusStack N (assembleVec P u))‖ < ε →
            s = consensusStack N (assembleVec P u)) := by
  intro fixSet
  have hzero_src : assembleVec P u = 0 → stackedSource P u = 0 := by
    intro hu
    rw [stackedSource_eq_stackedProj_consensusStack, hu]
    have hcs0 : consensusStack N (0 : Fin d → ℝ) = 0 := by ext ⟨i, l⟩; rfl
    rw [hcs0, Matrix.mulVec_zero]
  have hp1 : assembleVec P u ≠ 0 → fixSet = ∅ := fun hu ↦
    Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦
      no_fixed_point_additive_averaging_of_ne_zero G P α hu ⟨s, hs⟩
  have hp2 : assembleVec P u = 0 → fixSet = {s | ∃ v : Fin d → ℝ, s = consensusStack N v} := by
    intro hu
    ext s
    simp only [fixSet, Set.mem_ofPred_eq, hzero_src hu, add_zero]
    exact fixed_point_additive_averaging_zero_iff hN hG hα s
  refine ⟨hp1, hp2, ?_⟩
  rintro ⟨hmem, ε, hε, hiso⟩
  by_cases hu : assembleVec P u = 0
  · have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    let l₀ : Fin d := ⟨0, by omega⟩
    let i₀ : Fin N := ⟨0, by omega⟩
    let δ : ℝ := ε / (2 * Real.sqrt (N : ℝ))
    have hδ_pos : 0 < δ := by positivity
    let v : Fin d → ℝ := Pi.single l₀ δ
    let s' : Fin N × Fin d → ℝ := consensusStack N v
    have hs'_mem : s' ∈ fixSet := by
      rw [hp2 hu]
      exact ⟨v, rfl⟩
    have hv_norm : ‖toEucl v‖ = δ := by
      have hsq : ‖toEucl v‖ ^ 2 = δ ^ 2 := by
        rw [norm_toEucl_sq, Finset.sum_eq_single l₀]
        · simp [v]
        · intro l _ hl; simp [v, Pi.single_eq_of_ne hl]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      nlinarith [norm_nonneg (toEucl v), hδ_pos]
    have hdist : ‖toEucl (s' - consensusStack N (assembleVec P u))‖ < ε := by
      have hdiff : s' - consensusStack N (assembleVec P u) = s' := by
        ext ⟨i, l⟩
        simp [s', hu, consensusStack_def]
      rw [hdiff, show s' = consensusStack N v from rfl, norm_toEucl_consensusStack, hv_norm]
      have hprod : Real.sqrt (N : ℝ) * δ = ε / 2 := by
        dsimp [δ]; field_simp [hsqrt_pos.ne']
      linarith
    have heq := hiso s' hs'_mem hdist
    have hval := congrFun heq (i₀, l₀)
    simp only [s', consensusStack_def, v, Pi.single_eq_same, hu, Pi.zero_apply] at hval
    linarith
  · exact no_fixed_point_additive_averaging_of_ne_zero G P α hu ⟨_, hmem⟩

/-! ### Remark 3 (`rem:subspace`): Coordinate-subspace invariance and grounded spectrum -/

/-- Coordinate-slice action of `stackedSystemMat`: on global coordinate $\ell$,
$\mathbf A_{\mathrm{sys}}$ acts across agents via the owner-grounded matrix
$W - \chi_{o(\ell)} \chi_{o(\ell)}^\top$. -/
theorem stackedSystemMat_mulVec_apply {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ)
    (x : Fin N × Fin d → ℝ) (i : Fin N) (l : Fin d) :
    (stackedSystemMat G P α *ᵥ x) (i, l) =
      (groundedDiffusionMat G α (P.owner l) *ᵥ (fun j ↦ x (j, l))) i := by
  rw [stackedSystemMat_def, Matrix.sub_mulVec, Pi.sub_apply]
  have hw : ((diffusionMat G α ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) (i, l) =
      (diffusionMat G α *ᵥ (fun j ↦ x (j, l))) i := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hp : (stackedProj P *ᵥ x) (i, l) =
      ((Matrix.single (P.owner l) (P.owner l) (1 : ℝ)) *ᵥ (fun j ↦ x (j, l))) i := by
    rw [stackedProj_mulVec_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    simp_rw [blockProj_apply]
    by_cases ho : P.owner l = i
    · subst ho
      rw [Finset.sum_eq_single l, Finset.sum_eq_single (P.owner l)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro m _ hm; simp [Ne.symm hm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have h1 : ∑ m : Fin d, (if l = m ∧ P.owner l = i then (1 : ℝ) else 0) * x (i, m) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        simp [ho]
      have h2 : ∑ j : Fin N, Matrix.single (P.owner l) (P.owner l) (1 : ℝ) i j * x (j, l) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [ho]
      rw [h1, h2]
  rw [hw, hp, groundedDiffusionMat_def, Matrix.sub_mulVec, Pi.sub_apply]

/-- **Remark 3 (`rem:subspace`)**: The contraction factor $\sigma = \|\mathbf A_{\mathrm{sys}}\|_2$
equals the maximum Euclidean operator norm of the owner-grounded diffusion matrices over all
active owning agents $i$ with $d_i > 0$. -/
theorem dliContractionFactor_eq_sup_grounded {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ) :
    dliContractionFactor G P α =
      (((Finset.univ.filter fun i : Fin N ↦ 0 < P.blockDim i).sup fun i ↦
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α i)‖₊ : NNReal) : ℝ) := by
  let S := Finset.univ.filter fun i : Fin N ↦ 0 < P.blockDim i
  let M : NNReal := S.sup fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α i)‖₊
  change dliContractionFactor G P α = (M : ℝ)
  refine le_antisymm ?_ ?_
  · rw [dliContractionFactor_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg M) fun x ↦ ?_
    have hsq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α) x‖ ^ 2 ≤
          ((M : ℝ) * ‖x‖) ^ 2 := by
      have hlhs :
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α) x‖ ^ 2 =
            ∑ l : Fin d,
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α (P.owner l))
                (toEucl fun j ↦ x.ofLp (j, l))‖ ^ 2 := by
        have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α) x =
            toEucl (stackedSystemMat G P α *ᵥ x.ofLp) := rfl
        rw [h1, norm_toEucl_sq, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have h2 : Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α (P.owner l))
            (toEucl fun j ↦ x.ofLp (j, l)) =
              toEucl (groundedDiffusionMat G α (P.owner l) *ᵥ (fun j ↦ x.ofLp (j, l))) := rfl
        rw [h2, norm_toEucl_sq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [stackedSystemMat_mulVec_apply]
      have hrhs : ((M : ℝ) * ‖x‖) ^ 2 =
          ∑ l : Fin d, (M : ℝ) ^ 2 * ‖toEucl fun j ↦ x.ofLp (j, l)‖ ^ 2 := by
        rw [mul_pow, ← Finset.mul_sum]
        congr 1
        rw [← toEucl_ofEucl x, norm_toEucl_sq, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [norm_toEucl_sq]
        rfl
      rw [hlhs, hrhs]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hmem : P.owner l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P.localCoord l).pos⟩
      have hleM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α (P.owner l))‖ ≤
          (M : ℝ) := by
        rw [← coe_nnNorm, NNReal.coe_le_coe]
        exact Finset.le_sup
          (f := fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α i)‖₊) hmem
      have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α (P.owner l))).le_opNorm
        (toEucl fun j ↦ x.ofLp (j, l))
      have hmul :
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α (P.owner l))
            (toEucl fun j ↦ x.ofLp (j, l))‖ ≤ (M : ℝ) * ‖toEucl fun j ↦ x.ofLp (j, l)‖ :=
        hop.trans (mul_le_mul_of_nonneg_right hleM (norm_nonneg _))
      calc
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α (P.owner l))
              (toEucl fun j ↦ x.ofLp (j, l))‖ ^ 2 ≤
            ((M : ℝ) * ‖toEucl fun j ↦ x.ofLp (j, l)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hmul 2
        _ = (M : ℝ) ^ 2 * ‖toEucl fun j ↦ x.ofLp (j, l)‖ ^ 2 := by ring
    have h1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α) x‖ := norm_nonneg _
    have h2 : 0 ≤ (M : ℝ) * ‖x‖ := mul_nonneg (NNReal.coe_nonneg M) (norm_nonneg _)
    nlinarith
  · rw [dliContractionFactor_def, ← coe_nnNorm, NNReal.coe_le_coe]
    refine Finset.sup_le fun i hi ↦ ?_
    have hdim : 0 < P.blockDim i := (Finset.mem_filter.mp hi).2
    rw [← NNReal.coe_le_coe]
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α i)‖ ≤
      dliContractionFactor G P α
    refine ContinuousLinearMap.opNorm_le_bound _ (dliContractionFactor_nonneg G P α) fun z ↦ ?_
    let l₀ : Fin d := P.idx i ⟨0, hdim⟩
    have ho : P.owner l₀ = i := P.owner_idx i ⟨0, hdim⟩
    let x : EuclideanSpace ℝ (Fin N × Fin d) :=
      toEucl fun p ↦ if p.2 = l₀ then z.ofLp p.1 else 0
    have hx_norm : ‖x‖ = ‖z‖ := by
      have hsq : ‖x‖ ^ 2 = ‖z‖ ^ 2 := by
        have hz : z = toEucl z.ofLp := rfl
        rw [norm_toEucl_sq, Fintype.sum_prod_type, Finset.sum_comm, hz, norm_toEucl_sq]
        rw [Finset.sum_eq_single l₀]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp
        · intro l _ hl
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [hl]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have h1 : 0 ≤ ‖x‖ := norm_nonneg _
      have h2 : 0 ≤ ‖z‖ := norm_nonneg _
      nlinarith
    have hy_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α i) z‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α) x‖ := by
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α i) z‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α) x‖ ^ 2 := by
        have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α i) z =
            toEucl (groundedDiffusionMat G α i *ᵥ z.ofLp) := rfl
        have h2 : Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α) x =
            toEucl (stackedSystemMat G P α *ᵥ x.ofLp) := rfl
        rw [h1, h2, norm_toEucl_sq, norm_toEucl_sq, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single l₀]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [stackedSystemMat_mulVec_apply, ho]
          have hslice : (fun k ↦ x.ofLp (k, l₀)) = z.ofLp := by
            ext k; simp [x]
          rw [hslice]
        · intro l _ hl
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [stackedSystemMat_mulVec_apply]
          have hslice : (fun k ↦ x.ofLp (k, l)) = 0 := by
            ext k; simp [x, hl]
          rw [hslice, Matrix.mulVec_zero, Pi.zero_apply, sq, zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have h1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α i) z‖ :=
        norm_nonneg _
      have h2 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedSystemMat G P α) x‖ := norm_nonneg _
      nlinarith
    rw [hy_norm, ← hx_norm]
    exact norm_stackedSystemMat_mulVec_le G P α x

/-! ### Lemma 1 (`lem:contraction`): Laplacian spectrum and global contraction -/

/-- Hermitian witness for the real symmetric graph Laplacian `G.lapMatrix ℝ`. -/
theorem lapMatrix_isHermitian {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_lapMatrix (R := ℝ)

/-- All eigenvalues of the real graph Laplacian $L$ are non-negative. -/
theorem lapMatrix_eigenvalues_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin N) :
    0 ≤ (lapMatrix_isHermitian G).eigenvalues i := by
  let hL := lapMatrix_isHermitian G
  rw [hL.eigenvalues_eq i, RCLike.re_to_real]
  have hquad : star ⇑(hL.eigenvectorBasis i) ⬝ᵥ (G.lapMatrix ℝ *ᵥ ⇑(hL.eigenvectorBasis i)) =
      Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) ⇑(hL.eigenvectorBasis i)
        ⇑(hL.eigenvectorBasis i) := by
    simp [Matrix.toLinearMap₂'_apply']
  rw [hquad, G.lapMatrix_toLinearMap₂' ℝ]
  positivity

/-- For a connected graph on $N \ge 2$ vertices, the graph Laplacian has at least one strictly
positive eigenvalue ($\lambda_2(L) > 0$). -/
theorem lapMatrix_eigenvalue_pos_of_connected {N : ℕ} (hN : 2 ≤ N)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ i : Fin N, 0 < (lapMatrix_isHermitian G).eigenvalues i := by
  by_contra hno
  push Not at hno
  let hL := lapMatrix_isHermitian G
  have heig_zero : hL.eigenvalues = 0 := by
    ext i
    exact le_antisymm (hno i) (lapMatrix_eigenvalues_nonneg G i)
  have hL_zero : G.lapMatrix ℝ = 0 := hL.eigenvalues_eq_zero_iff.mp heig_zero
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let x : Fin N → ℝ := Pi.single i₀ 1
  have hx : G.lapMatrix ℝ *ᵥ x = 0 := by rw [hL_zero, Matrix.zero_mulVec]
  have hreach := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hx) i₀ i₁
    (hG.preconnected i₀ i₁)
  simp [x, hne] at hreach

private lemma groundedDiffusionMat_norm_lt_one {N : ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : ∀ j : Fin N, α * (lapMatrix_isHermitian G).eigenvalues j < 1)
    (i : Fin N) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat G α i)‖ < 1 := by
  let B := groundedDiffusionMat G α i
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact groundedDiffusionMat_isSymm G α i
  let hL := lapMatrix_isHermitian G
  have heig_bound : ∀ k : Fin N, |hB.eigenvalues k| < 1 := by
    intro k
    rw [abs_lt]
    let v : EuclideanSpace ℝ (Fin N) := hB.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.1 k
    have hv_sq : ∑ a : Fin N, (v.ofLp a) ^ 2 = 1 := by
      have hv1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      have hv2 : v = toEucl v.ofLp := rfl
      rw [hv2, norm_toEucl_sq] at hv1
      exact hv1
    have hmu : hB.eigenvalues k = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) B v⟫_ℝ := by
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) B v = hB.eigenvalues k • v := by
        apply PiLp.ext fun a ↦ ?_
        have hmul := congrFun (hB.mulVec_eigenvectorBasis k) a
        simpa [Matrix.toLpLin_apply, v] using hmul
      rw [h1, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have hquad : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) B v⟫_ℝ =
        ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (diffusionMat G α) v⟫_ℝ - (v.ofLp i) ^ 2 := by
      rw [Matrix.inner_toEuclideanCLM]
      dsimp only [B]
      rw [groundedDiffusionMat_def, Matrix.sub_mulVec, dotProduct_sub,
        ← Matrix.inner_toEuclideanCLM]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro a _ ha
        simp [Ne.symm ha]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    let c : Fin N → ℝ := fun j ↦ hL.eigenvectorBasis.repr v j
    have hc_sq : ∑ j : Fin N, (c j) ^ 2 = 1 := by
      have hrepr : ‖hL.eigenvectorBasis.repr v‖ ^ 2 = 1 := by
        rw [LinearIsometryEquiv.norm_map, hv_norm, one_pow]
      have hr2 : hL.eigenvectorBasis.repr v = toEucl c := by
        ext j; rfl
      rw [hr2, norm_toEucl_sq] at hrepr
      exact hrepr
    have hv_expand : v = ∑ j : Fin N, c j • hL.eigenvectorBasis j :=
      (hL.eigenvectorBasis.sum_repr v).symm
    have hw_basis : ∀ j : Fin N,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (diffusionMat G α) (hL.eigenvectorBasis j) =
          (1 - α * hL.eigenvalues j) • hL.eigenvectorBasis j := by
      intro j
      apply PiLp.ext fun a ↦ ?_
      have hlj := congrFun (hL.mulVec_eigenvectorBasis j) a
      simp only [Matrix.ofLp_toEuclideanCLM, diffusionMat_def, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hlj,
        PiLp.smul_apply]
      ring
    have hw_quad : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (diffusionMat G α) v⟫_ℝ =
        ∑ j : Fin N, (1 - α * hL.eigenvalues j) * (c j) ^ 2 := by
      conv_lhs => rw [hv_expand]
      rw [map_sum]
      simp_rw [map_smul, hw_basis, smul_smul]
      rw [hL.eigenvectorBasis.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [starRingEnd_apply, star_trivial]
      ring
    refine ⟨?_, ?_⟩
    · have hw_pos : 0 < ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (diffusionMat G α) v⟫_ℝ := by
        rw [hw_quad]
        have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
            0 ≤ (1 - α * hL.eigenvalues j) * (c j) ^ 2 := by
          intro j _
          exact mul_nonneg (sub_nonneg.mpr (hα₁ j).le) (sq_nonneg _)
        by_contra hle
        push Not at hle
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (le_antisymm hle
          (Finset.sum_nonneg hnonneg))
        have hc0 : ∀ j : Fin N, (c j) ^ 2 = 0 := by
          intro j
          have hj := hzero j (Finset.mem_univ j)
          rcases mul_eq_zero.mp hj with h1 | h2
          · have hlt := hα₁ j
            linarith
          · exact h2
        simp [hc0] at hc_sq
      have hvi_le : (v.ofLp i) ^ 2 ≤ 1 := by
        rw [← hv_sq]
        exact Finset.single_le_sum (fun a _ ↦ sq_nonneg (v.ofLp a)) (Finset.mem_univ i)
      linarith
    · have hw_le : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (diffusionMat G α) v⟫_ℝ ≤ 1 := by
        calc
          ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (diffusionMat G α) v⟫_ℝ =
              ∑ j : Fin N, (1 - α * hL.eigenvalues j) * (c j) ^ 2 := hw_quad
          _ ≤ ∑ j : Fin N, (c j) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 : 1 - α * hL.eigenvalues j ≤ 1 := by
              have := mul_nonneg hα₀.le (lapMatrix_eigenvalues_nonneg G j)
              linarith
            exact mul_le_of_le_one_left (sq_nonneg _) h1
          _ = 1 := hc_sq
      have hvi_nonneg : 0 ≤ (v.ofLp i) ^ 2 := sq_nonneg _
      have hlt1 : hB.eigenvalues k ≤ 1 := by linarith
      refine lt_of_le_of_ne hlt1 fun heq ↦ ?_
      have hvi0 : v.ofLp i = 0 := by
        have hvi_sq0 : (v.ofLp i) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hvi_sq0
      have hw1 : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (diffusionMat G α) v⟫_ℝ = 1 := by linarith
      have hdiff0 : ∑ j : Fin N, (α * hL.eigenvalues j) * (c j) ^ 2 = 0 := by
        have hsum : ∑ j : Fin N, (1 - α * hL.eigenvalues j) * (c j) ^ 2 =
            ∑ j : Fin N, (c j) ^ 2 := by rw [← hw_quad, hw1, hc_sq]
        have hsub : ∑ j : Fin N, ((c j) ^ 2 - (1 - α * hL.eigenvalues j) * (c j) ^ 2) = 0 := by
          rw [Finset.sum_sub_distrib, hsum, sub_self]
        convert hsub using 2 with j
        ring
      have hterm0 : ∀ j : Fin N, hL.eigenvalues j * c j = 0 := by
        intro j
        have hnonneg : ∀ m ∈ (Finset.univ : Finset (Fin N)),
            0 ≤ (α * hL.eigenvalues m) * (c m) ^ 2 := fun m _ ↦
          mul_nonneg (mul_nonneg hα₀.le (lapMatrix_eigenvalues_nonneg G m)) (sq_nonneg _)
        have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff0 j (Finset.mem_univ j)
        rcases mul_eq_zero.mp hj with h1 | h2
        · have hl0 : hL.eigenvalues j = 0 := (mul_eq_zero.mp h1).resolve_left hα₀.ne'
          simp [hl0]
        · have hc0 : c j = 0 := sq_eq_zero_iff.mp h2
          simp [hc0]
      have hLv : G.lapMatrix ℝ *ᵥ v.ofLp = 0 := by
        have hv_ofLp : v.ofLp = ∑ j : Fin N, c j • ⇑(hL.eigenvectorBasis j) := by
          ext a
          have ha := congrFun (congrArg ofEucl hv_expand) a
          simpa using ha
        rw [hv_ofLp, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Matrix.mulVec_smul, hL.mulVec_eigenvectorBasis j, smul_smul,
          mul_comm (c j), hterm0 j, zero_smul]
      have hv_const : ∀ a : Fin N, v.ofLp a = v.ofLp i := fun a ↦
        (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hLv) a i (hG.preconnected a i)
      have hv_zero : v = 0 := by
        apply PiLp.ext fun a ↦ ?_
        change v.ofLp a = 0
        rw [hv_const a, hvi0]
      rw [hv_zero, norm_zero] at hv_norm
      norm_num at hv_norm
  let r : NNReal := Finset.univ.sup fun k : Fin N ↦ ‖hB.eigenvalues k‖₊
  have hr_lt : (r : ℝ) < 1 := by
    rw [← NNReal.coe_one, NNReal.coe_lt_coe, Finset.sup_lt_iff (show (0 : NNReal) < 1 by norm_num)]
    intro k _
    rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs]
    exact heig_bound k
  refine lt_of_le_of_lt ?_ hr_lt
  refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg r) fun z ↦ ?_
  let d_coord : Fin N → ℝ := fun k ↦ hB.eigenvectorBasis.repr z k
  have hz_expand : z = ∑ k : Fin N, d_coord k • hB.eigenvectorBasis k :=
    (hB.eigenvectorBasis.sum_repr z).symm
  have hz_sq : ‖z‖ ^ 2 = ∑ k : Fin N, (d_coord k) ^ 2 := by
    have hrepr : ‖hB.eigenvectorBasis.repr z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
    have hr2 : hB.eigenvectorBasis.repr z = toEucl d_coord := by
      ext k; rfl
    rw [← hrepr, hr2, norm_toEucl_sq]
  have hBz : Matrix.toEuclideanCLM (𝕜 := ℝ) B z =
      ∑ k : Fin N, (hB.eigenvalues k * d_coord k) • hB.eigenvectorBasis k := by
    conv_lhs => rw [hz_expand]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hBk : Matrix.toEuclideanCLM (𝕜 := ℝ) B (hB.eigenvectorBasis k) =
        hB.eigenvalues k • hB.eigenvectorBasis k := by
      apply PiLp.ext fun a ↦ ?_
      have hmul := congrFun (hB.mulVec_eigenvectorBasis k) a
      simpa [Matrix.toLpLin_apply] using hmul
    rw [map_smul, hBk, smul_smul, mul_comm (d_coord k)]
  have hBz_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B z‖ ^ 2 =
      ∑ k : Fin N, (hB.eigenvalues k * d_coord k) ^ 2 := by
    rw [hBz, ← real_inner_self_eq_norm_sq, hB.eigenvectorBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B z‖ ^ 2 ≤ ((r : ℝ) * ‖z‖) ^ 2 := by
    rw [hBz_sq, mul_pow, hz_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : |hB.eigenvalues k| ≤ (r : ℝ) := by
      have hsup : ‖hB.eigenvalues k‖₊ ≤ r :=
        Finset.le_sup (f := fun j ↦ ‖hB.eigenvalues j‖₊) (Finset.mem_univ k)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at hsup
      exact hsup
    rw [mul_pow, ← sq_abs (hB.eigenvalues k)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hk_le 2) (sq_nonneg _)
  have h1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B z‖ := norm_nonneg _
  have h2 : 0 ≤ (r : ℝ) * ‖z‖ := mul_nonneg (NNReal.coe_nonneg r) (norm_nonneg _)
  nlinarith

/-- **Lemma 1 (`lem:contraction`, strict contraction)**: For a connected graph on $N \ge 2$
vertices and step size $0 < \alpha < 1 / \lambda_{\max}(L)$ (expressed equivalently as
$\alpha \lambda_i(L) < 1$ for every $i$), the stacked D+LI operator has Euclidean operator norm
$\sigma = \|\mathbf A_{\mathrm{sys}}\|_2 < 1$. -/
theorem dliContractionFactor_lt_one {N d : ℕ} (hN : 2 ≤ N)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    (P : SelectorPartition N d) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : ∀ i : Fin N, α * (lapMatrix_isHermitian G).eigenvalues i < 1) :
    dliContractionFactor G P α < 1 := by
  obtain ⟨j_pos, hj_pos⟩ := lapMatrix_eigenvalue_pos_of_connected hN hG
  have hspec_pos : 0 < α * (lapMatrix_isHermitian G).eigenvalues j_pos := mul_pos hα₀ hj_pos
  rw [dliContractionFactor_eq_sup_grounded, ← NNReal.coe_one, NNReal.coe_lt_coe,
    Finset.sup_lt_iff (show (0 : NNReal) < 1 by norm_num)]
  intro i _
  rw [← NNReal.coe_lt_coe]
  exact groundedDiffusionMat_norm_lt_one hG hα₀ hα₁ i

/-- **Lemma 1 (`lem:contraction`, unique fixed point)**: Whenever $\sigma < 1$, the consensus
replica $\mathbf 1_N \otimes u$ of the assembled vector is the unique fixed point of the
stacked D+LI update `dliStackedStep G P α u`. -/
theorem unique_fixed_point_dliStackedStep {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) (s : Fin N × Fin d → ℝ) :
    dliStackedStep G P α u s = s ↔ s = consensusStack N (assembleVec P u) := by
  constructor
  · intro hs
    let e := s - consensusStack N (assembleVec P u)
    have he_fix : stackedSystemMat G P α *ᵥ e = e := by
      have hsub := dliStackedStep_sub_consensusStack G P α u s
      rw [hs] at hsub
      exact hsub.symm
    have hnorm : ‖toEucl e‖ ≤ dliContractionFactor G P α * ‖toEucl e‖ := by
      calc
        ‖toEucl e‖ = ‖toEucl (stackedSystemMat G P α *ᵥ e)‖ := by rw [he_fix]
        _ ≤ dliContractionFactor G P α * ‖toEucl e‖ :=
          norm_toEucl_stackedSystemMat_mulVec_le G P α e
    have hzero : ‖toEucl e‖ = 0 := by nlinarith [norm_nonneg (toEucl e)]
    have he0 : e = 0 := (toEucl_eq_zero_iff e).mp (norm_eq_zero.mp hzero)
    exact sub_eq_zero.mp he0
  · rintro rfl
    exact dliStackedStep_consensusStack G P α u

/-! ### Theorem 1 (`thm:iss_2ts`) and Corollary 1 (`cor:tracking`) -/

/-- **Theorem 1 (`thm:iss_2ts`, inner contraction)**: After $T$ inner D+LI rounds, the
estimation error contracts geometrically:
$\|\mathbf e^{k,T}\|_2 \le \sigma^T \|\mathbf e^{k,0}\|_2$. -/
theorem inner_contraction_T {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (T : ℕ)
    (u : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) (s₀ : Fin N × Fin d → ℝ) :
    ‖toEucl (dliInnerRun G P α T u s₀ - consensusStack N (assembleVec P u))‖ ≤
      dliContractionFactor G P α ^ T *
        ‖toEucl (s₀ - consensusStack N (assembleVec P u))‖ := by
  rw [dliInnerRun_sub_consensusStack]
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc
      ‖toEucl (stackedSystemMat G P α *ᵥ
            ((stackedSystemMat G P α ^ T) *ᵥ
              (s₀ - consensusStack N (assembleVec P u))))‖ ≤
          dliContractionFactor G P α *
            ‖toEucl ((stackedSystemMat G P α ^ T) *ᵥ
              (s₀ - consensusStack N (assembleVec P u)))‖ :=
        norm_toEucl_stackedSystemMat_mulVec_le G P α _
      _ ≤ dliContractionFactor G P α *
            (dliContractionFactor G P α ^ T *
              ‖toEucl (s₀ - consensusStack N (assembleVec P u))‖) :=
        mul_le_mul_of_nonneg_left ih (dliContractionFactor_nonneg G P α)
      _ = dliContractionFactor G P α ^ (T + 1) *
            ‖toEucl (s₀ - consensusStack N (assembleVec P u))‖ := by ring

/-- **Theorem 1 (`thm:iss_2ts`, outer-step ISS)**: Under warm start
$\mathbf s^{k+1,0} = \mathbf s^{k,T}$, the outer-iteration estimation error satisfies
$\|\mathbf e^{k+1,0}\|_2 \le \sigma^T \|\mathbf e^{k,0}\|_2 + \sqrt{N}\,\|\Delta u^k\|_2$. -/
theorem outer_step_iss {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (T : ℕ)
    (u_curr : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) (u_next : Fin d → ℝ)
    (s₀ : Fin N × Fin d → ℝ) :
    ‖toEucl (dliInnerRun G P α T u_curr s₀ - consensusStack N u_next)‖ ≤
      dliContractionFactor G P α ^ T *
        ‖toEucl (s₀ - consensusStack N (assembleVec P u_curr))‖ +
      Real.sqrt (N : ℝ) * ‖toEucl (u_next - assembleVec P u_curr)‖ := by
  rw [outer_error_warmstart N (dliInnerRun G P α T u_curr s₀)
    (assembleVec P u_curr) u_next, toEucl_sub]
  calc
    ‖toEucl (dliInnerRun G P α T u_curr s₀ - consensusStack N (assembleVec P u_curr)) -
          toEucl (consensusStack N (u_next - assembleVec P u_curr))‖ ≤
        ‖toEucl (dliInnerRun G P α T u_curr s₀ - consensusStack N (assembleVec P u_curr))‖ +
          ‖toEucl (consensusStack N (u_next - assembleVec P u_curr))‖ :=
      norm_sub_le _ _
    _ ≤ dliContractionFactor G P α ^ T *
          ‖toEucl (s₀ - consensusStack N (assembleVec P u_curr))‖ +
        Real.sqrt (N : ℝ) * ‖toEucl (u_next - assembleVec P u_curr)‖ := by
      rw [norm_toEucl_consensusStack]
      exact add_le_add_left (inner_contraction_T G P α T u_curr s₀) _

/-- Warm-started outer trajectory $\mathbf s^{k,0}$ generated by running $T$ inner D+LI rounds
at each outer iterate $u^k$ (`eq:warmstart`). -/
def dliOuterRun {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (T : ℕ)
    (u : ℕ → ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s₀ : Fin N × Fin d → ℝ) : ℕ → Fin N × Fin d → ℝ
  | 0 => s₀
  | k + 1 => dliInnerRun G P α T (u k) (dliOuterRun G P α T u s₀ k)

/-- Initial-step specification for `dliOuterRun`. -/
@[simp]
theorem dliOuterRun_zero {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (T : ℕ)
    (u : ℕ → ∀ i : Fin N, Fin (P.blockDim i) → ℝ) (s₀ : Fin N × Fin d → ℝ) :
    dliOuterRun G P α T u s₀ 0 = s₀ := rfl

/-- Warm-start recursive step for `dliOuterRun`. -/
@[simp]
theorem dliOuterRun_succ {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) (α : ℝ) (T : ℕ)
    (u : ℕ → ∀ i : Fin N, Fin (P.blockDim i) → ℝ) (s₀ : Fin N × Fin d → ℝ) (k : ℕ) :
    dliOuterRun G P α T u s₀ (k + 1) =
      dliInnerRun G P α T (u k) (dliOuterRun G P α T u s₀ k) := rfl

/-- **Corollary 1 (`cor:tracking`, contraction-factor form)**: When $\sigma < 1$, $T \ge 1$, and
the outer decision increments satisfy $\|\Delta u^k\|_2 \le \bar\Delta$ for all $k$, both the
initial and terminal inner-loop estimation errors are bounded at every finite step $k$ and
satisfy $\limsup_{k \to \infty} \|\mathbf e^{k,0}\|_2 \le \frac{\sqrt N}{1 - \sigma^T}\bar\Delta$
and $\limsup_{k \to \infty} \|\mathbf e^{k,T}\|_2 \le \frac{\sqrt N\,\sigma^T}{1 - \sigma^T}
\bar\Delta$. -/
theorem tracking_bound_of_bounded_variation {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ)
    (hσ : dliContractionFactor G P α < 1) {T : ℕ} (hT : 1 ≤ T)
    (u : ℕ → ∀ i : Fin N, Fin (P.blockDim i) → ℝ) (s₀ : Fin N × Fin d → ℝ)
    {barDelta : ℝ} (hDelta : 0 ≤ barDelta)
    (hu : ∀ k : ℕ, ‖toEucl (assembleVec P (u (k + 1)) - assembleVec P (u k))‖ ≤ barDelta) :
    let e₀ : ℕ → ℝ := fun k ↦
      ‖toEucl (dliOuterRun G P α T u s₀ k - consensusStack N (assembleVec P (u k)))‖
    let eT : ℕ → ℝ := fun k ↦
      ‖toEucl (dliInnerRun G P α T (u k) (dliOuterRun G P α T u s₀ k) -
        consensusStack N (assembleVec P (u k)))‖
    let σ := dliContractionFactor G P α
    (∀ k : ℕ, e₀ k ≤ (σ ^ T) ^ k * e₀ 0 +
        (Real.sqrt (N : ℝ) * barDelta) * (1 - (σ ^ T) ^ k) / (1 - σ ^ T)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop e₀ ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop e₀ ∧
      Filter.limsup e₀ Filter.atTop ≤ Real.sqrt (N : ℝ) * barDelta / (1 - σ ^ T) ∧
      (∀ k : ℕ, eT k ≤ σ ^ T * (σ ^ T) ^ k * e₀ 0 +
        σ ^ T * (Real.sqrt (N : ℝ) * barDelta) * (1 - (σ ^ T) ^ k) / (1 - σ ^ T)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop eT ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop eT ∧
      Filter.limsup eT Filter.atTop ≤
        Real.sqrt (N : ℝ) * σ ^ T * barDelta / (1 - σ ^ T) := by
  intro e₀ eT σ
  have hσ0 : 0 ≤ σ := dliContractionFactor_nonneg G P α
  have hT0 : T ≠ 0 := by omega
  have ha0 : 0 ≤ σ ^ T := pow_nonneg hσ0 T
  have ha1 : σ ^ T < 1 := pow_lt_one₀ hσ0 hσ hT0
  have hB0 : 0 ≤ Real.sqrt (N : ℝ) * barDelta := mul_nonneg (Real.sqrt_nonneg _) hDelta
  have he₀_nonneg : ∀ k, 0 ≤ e₀ k := fun _ ↦ norm_nonneg _
  have heT_nonneg : ∀ k, 0 ≤ eT k := fun _ ↦ norm_nonneg _
  have hrec : ∀ k, e₀ (k + 1) ≤ σ ^ T * e₀ k + Real.sqrt (N : ℝ) * barDelta := by
    intro k
    calc
      e₀ (k + 1) ≤ σ ^ T * e₀ k +
          Real.sqrt (N : ℝ) * ‖toEucl (assembleVec P (u (k + 1)) - assembleVec P (u k))‖ :=
        outer_step_iss G P α T (u k) (assembleVec P (u (k + 1))) (dliOuterRun G P α T u s₀ k)
      _ ≤ σ ^ T * e₀ k + Real.sqrt (N : ℝ) * barDelta :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hu k) (Real.sqrt_nonneg _)) _
  have hTe : ∀ k, eT k ≤ σ ^ T * e₀ k := fun k ↦
    inner_contraction_T G P α T (u k) (dliOuterRun G P α T u s₀ k)
  obtain ⟨he₀_fin, he₀_le, he₀_ge, he₀_ls⟩ :=
    affine_recurrence_const_bound_and_limsup ha0 ha1 hB0 he₀_nonneg hrec
  obtain ⟨heT_fin, heT_le, heT_ge, heT_ls⟩ :=
    affine_recurrence_scaled_bound_and_limsup ha0 ha1 hB0 ha0 he₀_nonneg hrec heT_nonneg hTe
  refine ⟨he₀_fin, he₀_le, he₀_ge, he₀_ls, heT_fin, heT_le, heT_ge, ?_⟩
  calc
    Filter.limsup eT Filter.atTop ≤
        σ ^ T * (Real.sqrt (N : ℝ) * barDelta) / (1 - σ ^ T) := heT_ls
    _ = Real.sqrt (N : ℝ) * σ ^ T * barDelta / (1 - σ ^ T) := by ring

/-- **Corollary 1 (`cor:tracking`, full spectral-hypothesis form)**: Under the graph and
step-size hypotheses of Lemma 1 ($N \ge 2$, $G$ connected, $0 < \alpha$ with
$\alpha \lambda_i(L) < 1$ for all $i$) and $T \ge 1$, bounded outer increments
$\|\Delta u^k\|_2 \le \bar\Delta$ imply the ultimate tracking bounds of `cor:tracking`. -/
theorem tracking_bound_of_bounded_variation_of_spectral {N d : ℕ} (hN : 2 ≤ N)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    (P : SelectorPartition N d) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : ∀ i : Fin N, α * (lapMatrix_isHermitian G).eigenvalues i < 1)
    {T : ℕ} (hT : 1 ≤ T)
    (u : ℕ → ∀ i : Fin N, Fin (P.blockDim i) → ℝ) (s₀ : Fin N × Fin d → ℝ)
    {barDelta : ℝ} (hDelta : 0 ≤ barDelta)
    (hu : ∀ k : ℕ, ‖toEucl (assembleVec P (u (k + 1)) - assembleVec P (u k))‖ ≤ barDelta) :
    let e₀ : ℕ → ℝ := fun k ↦
      ‖toEucl (dliOuterRun G P α T u s₀ k - consensusStack N (assembleVec P (u k)))‖
    let eT : ℕ → ℝ := fun k ↦
      ‖toEucl (dliInnerRun G P α T (u k) (dliOuterRun G P α T u s₀ k) -
        consensusStack N (assembleVec P (u k)))‖
    let σ := dliContractionFactor G P α
    Filter.limsup e₀ Filter.atTop ≤ Real.sqrt (N : ℝ) * barDelta / (1 - σ ^ T) ∧
      Filter.limsup eT Filter.atTop ≤
        Real.sqrt (N : ℝ) * σ ^ T * barDelta / (1 - σ ^ T) := by
  obtain ⟨_, _, _, h0, _, _, _, hT_bound⟩ :=
    tracking_bound_of_bounded_variation G P α
      (dliContractionFactor_lt_one hN hG P hα₀ hα₁) hT u s₀ hDelta hu
  exact ⟨h0, hT_bound⟩

end Papers.arxiv_2609_10201
