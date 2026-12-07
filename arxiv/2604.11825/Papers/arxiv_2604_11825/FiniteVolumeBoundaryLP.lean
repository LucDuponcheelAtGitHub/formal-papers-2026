module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Shi
Jin, Nana Liu, Maria Lukacova-Medvidova, and Yuhuan Yuan, "Quantum algorithms for Young measures --
applications to nonlinear partial differential equations", arXiv:2604.11825 (v1),
https://arxiv.org/abs/2604.11825. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2604_11825.FiniteVolumeLP

/-!
# General-Boundary Kronecker Finite-Volume LP and Periodic Specialization

Lean 4 formalization of the abstract boundary-matrix formulation `R^i` of Section 2.3 (lines
445–509) of Shi Jin, Nana Liu, Mária Lukáčová-Medviďová, and Yuhuan Yuan, *Quantum algorithms for
Young measures -- applications to nonlinear partial differential equations* (`arXiv:2604.11825v1`),
and its specialization to periodic boundary conditions in `FiniteVolumeLP.lean`:

1. **General-boundary Kronecker blocks**: `detSingleStepDWithBoundary`, `detAllStepBWithBoundary`,
   `detAllStepMatrixWithBoundary`, and `detAllStepRHSWithBoundary` parameterized by arbitrary
   directional boundary matrices `R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol ...) ℝ`.
2. **Exact periodic specialization**: `detSingleStepDWithBoundary_periodic`,
   `detAllStepBWithBoundary_periodic`, `detAllStepMatrixWithBoundary_periodic`, and
   `detAllStepRHSWithBoundary_periodic`.
3. **Sparsity and primal-feasibility equivalence for arbitrary `R`**:
   `nnz_detSingleStepDWithBoundary_le`, `nnz_detAllStepMatrixWithBoundary_le`, and
   `isPrimalFeasible_detAllStepMatrixWithBoundary_iff`.

## Main declarations

- `Papers.arxiv_2604_11825.detPeriodicBoundaryBlock`,
  `Papers.arxiv_2604_11825.detSingleStepDWithBoundary`,
  `Papers.arxiv_2604_11825.detAllStepBWithBoundary`,
  `Papers.arxiv_2604_11825.detAllStepMatrixWithBoundary`,
  `Papers.arxiv_2604_11825.detAllStepRHSWithBoundary`.
- `Papers.arxiv_2604_11825.detSingleStepDWithBoundary_periodic`,
  `Papers.arxiv_2604_11825.detAllStepMatrixWithBoundary_periodic`,
  `Papers.arxiv_2604_11825.detAllStepRHSWithBoundary_periodic`.
- `Papers.arxiv_2604_11825.nnz_detSingleStepDWithBoundary_le`,
  `Papers.arxiv_2604_11825.nnz_detAllStepMatrixWithBoundary_le`,
  `Papers.arxiv_2604_11825.isPrimalFeasible_detAllStepMatrixWithBoundary_iff`.
-/

public section

namespace Papers.arxiv_2604_11825

open scoped Kronecker Matrix

/-- Directional periodic boundary matrix `\mathbb{R}^i` for `detSingleStepD`. -/
noncomputable def detPeriodicBoundaryBlock {d n Nξ : ℕ} (Nx : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (i : Fin d) :
    Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ :=
  (dirBoundaryPlusMatrix d Nx i)ᵀ ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i) +
    dirBoundaryPlusMatrix d Nx i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i)

theorem detPeriodicBoundaryBlock_def {d n Nξ : ℕ} (Nx : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (i : Fin d) :
    detPeriodicBoundaryBlock Nx dt hx uAvg fAvg εVisc i =
      (dirBoundaryPlusMatrix d Nx i)ᵀ ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i) +
        dirBoundaryPlusMatrix d Nx i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i) := by
  rfl

/-- General-boundary single-step block `\widetilde{D}` with arbitrary boundary matrices `R`
(Section 2.3, lines 445–509). -/
noncomputable def detSingleStepDWithBoundary {d n Nξ : ℕ} (Nx : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ) :
    Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ :=
  (1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ Matrix.of (stencilB d dt hx uAvg εVisc) +
    ∑ i : Fin d, ((dirJordanMatrix d Nx i)ᵀ ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i) +
      dirJordanMatrix d Nx i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i) + R i)

theorem detSingleStepDWithBoundary_def {d n Nξ : ℕ} (Nx : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ) :
    detSingleStepDWithBoundary Nx dt hx uAvg fAvg εVisc R =
      (1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ
          Matrix.of (stencilB d dt hx uAvg εVisc) +
        ∑ i : Fin d, ((dirJordanMatrix d Nx i)ᵀ ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i) +
          dirJordanMatrix d Nx i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i) + R i) := by
  rfl

/-- Specializing `detSingleStepDWithBoundary` to `detPeriodicBoundaryBlock` recovers
`detSingleStepD`. -/
theorem detSingleStepDWithBoundary_periodic {d n Nξ : ℕ} (Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    detSingleStepDWithBoundary Nx dt hx uAvg fAvg εVisc
        (detPeriodicBoundaryBlock Nx dt hx uAvg fAvg εVisc) =
      detSingleStepD Nx dt hx uAvg fAvg εVisc := by
  ext ⟨k, a⟩ ⟨k', l⟩
  simp only [detSingleStepDWithBoundary_def, detSingleStepD_def, detPeriodicBoundaryBlock_def,
    dirMinusMatrix_eq_transpose, dirPlusMatrix_eq_dirJordanMatrix_add_dirBoundaryPlusMatrix,
    Matrix.transpose_add, Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- All-time-steps conservation block with arbitrary directional boundary matrices `R`. -/
noncomputable def detAllStepBWithBoundary {d n Nξ : ℕ} (Nt Nx : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ) :
    Matrix (Fin Nt × (SpaceGrid d Nx × Fin n)) (DetAllCol d n Nt Nx Nξ) ℝ :=
  (jordanNilpotent Nt)ᵀ ⊗ₖ detSingleStepDWithBoundary Nx dt hx uAvg fAvg εVisc R +
    (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ detSingleStepB d Nx uAvg

theorem detAllStepBWithBoundary_def {d n Nξ : ℕ} (Nt Nx : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ) :
    detAllStepBWithBoundary Nt Nx dt hx uAvg fAvg εVisc R =
      (jordanNilpotent Nt)ᵀ ⊗ₖ detSingleStepDWithBoundary Nx dt hx uAvg fAvg εVisc R +
        (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ detSingleStepB d Nx uAvg := by
  rfl

/-- Full space-time Kronecker LP matrix `M = (A; B)` with arbitrary boundary matrices `R`. -/
noncomputable def detAllStepMatrixWithBoundary {d n Nξ : ℕ} (Nt Nx : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ) :
    Matrix (DetAllRow d n Nt Nx) (DetAllCol d n Nt Nx Nξ) ℝ :=
  Matrix.fromRows (detAllStepA d n Nt Nx Nξ)
    (detAllStepBWithBoundary Nt Nx dt hx uAvg fAvg εVisc R)

theorem detAllStepMatrixWithBoundary_def {d n Nξ : ℕ} (Nt Nx : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ) :
    detAllStepMatrixWithBoundary Nt Nx dt hx uAvg fAvg εVisc R =
      Matrix.fromRows (detAllStepA d n Nt Nx Nξ)
        (detAllStepBWithBoundary Nt Nx dt hx uAvg fAvg εVisc R) := by
  rfl

/-- Right-hand side vector for `detAllStepMatrixWithBoundary`. -/
noncomputable def detAllStepRHSWithBoundary {d n Nx Nξ : ℕ} (Nt : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ)
    (F0 : DetSingleCol d n Nx Nξ → ℝ) :
    DetAllRow d n Nt Nx → ℝ
  | Sum.inl _ => 1
  | Sum.inr (j, ka) =>
      if j.1 = 0 then -(detSingleStepDWithBoundary Nx dt hx uAvg fAvg εVisc R *ᵥ F0) ka else 0

@[simp] theorem detAllStepRHSWithBoundary_inl {d n Nx Nξ : ℕ} (Nt : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ)
    (F0 : DetSingleCol d n Nx Nξ → ℝ) (r : Fin Nt × (SpaceGrid d Nx × Unit)) :
    detAllStepRHSWithBoundary Nt dt hx uAvg fAvg εVisc R F0 (Sum.inl r) = 1 := by rfl

@[simp] theorem detAllStepRHSWithBoundary_inr {d n Nx Nξ : ℕ} (Nt : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ)
    (F0 : DetSingleCol d n Nx Nξ → ℝ) (j : Fin Nt) (ka : SpaceGrid d Nx × Fin n) :
    detAllStepRHSWithBoundary Nt dt hx uAvg fAvg εVisc R F0 (Sum.inr (j, ka)) =
      if j.1 = 0 then -(detSingleStepDWithBoundary Nx dt hx uAvg fAvg εVisc R *ᵥ F0) ka else 0 := by
  rfl

theorem detAllStepBWithBoundary_periodic {d n Nξ : ℕ} (Nt Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    detAllStepBWithBoundary Nt Nx dt hx uAvg fAvg εVisc
        (detPeriodicBoundaryBlock Nx dt hx uAvg fAvg εVisc) =
      detAllStepB Nt Nx dt hx uAvg fAvg εVisc := by
  rw [detAllStepBWithBoundary_def, detSingleStepDWithBoundary_periodic, detAllStepB_def]

theorem detAllStepMatrixWithBoundary_periodic {d n Nξ : ℕ} (Nt Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    detAllStepMatrixWithBoundary Nt Nx dt hx uAvg fAvg εVisc
        (detPeriodicBoundaryBlock Nx dt hx uAvg fAvg εVisc) =
      detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc := by
  rw [detAllStepMatrixWithBoundary_def, detAllStepBWithBoundary_periodic, detAllStepMatrix_def]

theorem detAllStepRHSWithBoundary_periodic {d n Nx Nξ : ℕ} [NeZero Nx] (Nt : ℕ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) (F0 : DetSingleCol d n Nx Nξ → ℝ) :
    detAllStepRHSWithBoundary Nt dt hx uAvg fAvg εVisc
        (detPeriodicBoundaryBlock Nx dt hx uAvg fAvg εVisc) F0 =
      detAllStepRHS Nt dt hx uAvg fAvg εVisc F0 := by
  ext r; cases r with
  | inl _ => simp [detAllStepRHSWithBoundary, detAllStepRHS_inl]
  | inr jka =>
      rcases jka with ⟨j, ka⟩
      simp [detAllStepRHSWithBoundary, detAllStepRHS_inr, detSingleStepDWithBoundary_periodic]

private lemma dirJordanMatrix_apply_eq_one_iff {d Nx : ℕ} [NeZero Nx] (i : Fin d)
    (k k' : SpaceGrid d Nx) :
    (dirJordanMatrix d Nx i k k' ≠ 0 → k' = periodicShiftPlus i k ∧ (k i).1 + 1 < Nx) ∧
      (k' = periodicShiftPlus i k ∧ (k i).1 + 1 < Nx → dirJordanMatrix d Nx i k k' = 1) := by
  constructor
  · intro hne
    have hall : ∀ m : Fin d,
        (if m = i then jordanNilpotent Nx (k m) (k' m)
          else (1 : Matrix (Fin Nx) (Fin Nx) ℝ) (k m) (k' m)) ≠ 0 := by
      intro m hm
      apply hne
      simp only [dirJordanMatrix_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ m) hm
    have hi := hall i
    simp only [↓reduceIte, jordanNilpotent_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hi
    have hlt : (k i).1 + 1 < Nx := by omega
    refine ⟨?_, hlt⟩
    ext m
    by_cases hm : m = i
    · subst hm; simp only [periodicShiftPlus_apply_same, hi]
      exact (Nat.mod_eq_of_lt (k' m).2).symm
    · have hm' := hall m
      simp only [hm, ↓reduceIte, Matrix.one_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at hm'
      rw [periodicShiftPlus_apply_of_ne i m k hm, hm']
  · rintro ⟨rfl, hlt⟩
    simp only [dirJordanMatrix_apply]
    refine Finset.prod_eq_one fun m _ ↦ ?_
    by_cases hm : m = i
    · subst hm; simp [jordanNilpotent_apply, periodicShiftPlus_apply_same, Nat.mod_eq_of_lt hlt]
    · rw [periodicShiftPlus_apply_of_ne i m k hm]; simp [hm]

/-- Nonzero count bound `(dirJordanMatrix d Nx i).nnz ≤ Nx ^ d`. -/
theorem nnz_dirJordanMatrix_le (d Nx : ℕ) [NeZero Nx] (i : Fin d) :
    (dirJordanMatrix d Nx i).nnz ≤ Nx ^ d := by
  rw [← nnz_dirPlusMatrix d Nx i, Matrix.nnz_def, Matrix.nnz_def]
  refine Set.ncard_le_ncard (fun ⟨k, k'⟩ hk ↦ ?_) (Set.toFinite _)
  have h1 := (dirJordanMatrix_apply_eq_one_iff i k k').1 hk
  simp [Matrix.mem_supportPattern_iff, dirPlusMatrix_apply, h1.1]

/-- Nonzero upper bound for `detSingleStepDWithBoundary` in terms of `∑ i, (R i).nnz`. -/
theorem nnz_detSingleStepDWithBoundary_le {d n Nξ : ℕ} (Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ) :
    (detSingleStepDWithBoundary Nx dt hx uAvg fAvg εVisc R).nnz ≤
      Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) + ∑ i : Fin d, (R i).nnz := by
  rw [detSingleStepDWithBoundary_def]
  have hst : ∀ M : Matrix (Fin n) (PhaseGrid n Nξ) ℝ, M.nnz ≤ n * Nξ ^ n := fun M ↦ by
    simpa using Matrix.nnz_le_card_mul M
  have hsum : (∑ i : Fin d,
      ((dirJordanMatrix d Nx i)ᵀ ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i) +
        dirJordanMatrix d Nx i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i) + R i)).nnz ≤
      ∑ i : Fin d, (Nx ^ d * (n * Nξ ^ n) + Nx ^ d * (n * Nξ ^ n) + (R i).nnz) := by
    refine (nnz_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Matrix.nnz_add_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Matrix.nnz_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [nnz_kronecker, Matrix.nnz_transpose]
      exact Nat.mul_le_mul (nnz_dirJordanMatrix_le d Nx i) (hst _)
    · rw [nnz_kronecker]
      exact Nat.mul_le_mul (nnz_dirJordanMatrix_le d Nx i) (hst _)
  refine (Matrix.nnz_add_le _ _).trans ?_
  calc ((1 : Matrix (SpaceGrid d Nx) (SpaceGrid d Nx) ℝ) ⊗ₖ
          Matrix.of (stencilB d dt hx uAvg εVisc)).nnz +
        Matrix.nnz (∑ i : Fin d,
          ((dirJordanMatrix d Nx i)ᵀ ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i) +
            dirJordanMatrix d Nx i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i) + R i))
      ≤ Nx ^ d * (n * Nξ ^ n) +
          ∑ i : Fin d, (Nx ^ d * (n * Nξ ^ n) + Nx ^ d * (n * Nξ ^ n) + (R i).nnz) := by
        refine Nat.add_le_add ?_ hsum
        rw [nnz_kronecker, nnz_one, card_spaceGrid]; exact Nat.mul_le_mul_left _ (hst _)
    _ = Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) + ∑ i : Fin d, (R i).nnz := by
        simp [Finset.sum_add_distrib]; ring

/-- Nonzero upper bound for `detAllStepMatrixWithBoundary` tracking `Nt - 1` time steps. -/
theorem nnz_detAllStepMatrixWithBoundary_le {d n Nξ : ℕ} (Nt Nx : ℕ) [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ) :
    (detAllStepMatrixWithBoundary Nt Nx dt hx uAvg fAvg εVisc R).nnz ≤
      Nt * Nx ^ d * Nξ ^ n * (n + 1) +
        (Nt - 1) * (Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) + ∑ i : Fin d, (R i).nnz) := by
  rw [detAllStepMatrixWithBoundary_def, nnz_fromRows, nnz_detAllStepA, detAllStepBWithBoundary_def]
  have hB : ((jordanNilpotent Nt)ᵀ ⊗ₖ detSingleStepDWithBoundary Nx dt hx uAvg fAvg εVisc R +
      (1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ detSingleStepB d Nx uAvg).nnz ≤
      (Nt - 1) * (Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) + ∑ i : Fin d, (R i).nnz) +
        Nt * (Nx ^ d * Nξ ^ n * n) := by
    refine (Matrix.nnz_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [nnz_kronecker, Matrix.nnz_transpose, nnz_jordanNilpotent]
      exact Nat.mul_le_mul_left _ (nnz_detSingleStepDWithBoundary_le Nx dt hx uAvg fAvg εVisc R)
    · rw [nnz_kronecker, nnz_one, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (nnz_detSingleStepB_le d Nx uAvg)
  calc Nt * Nx ^ d * Nξ ^ n + _ ≤ Nt * Nx ^ d * Nξ ^ n +
      ((Nt - 1) * (Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) + ∑ i : Fin d, (R i).nnz) +
        Nt * (Nx ^ d * Nξ ^ n * n)) := Nat.add_le_add_left hB _
    _ = Nt * Nx ^ d * Nξ ^ n * (n + 1) +
        (Nt - 1) * (Nx ^ d * Nξ ^ n * ((2 * d + 1) * n) + ∑ i : Fin d, (R i).nnz) := by ring

/-- Interior Lax–Friedrichs finite-volume residual plus arbitrary directional boundary terms `R`. -/
noncomputable def detCellResidualWithBoundary {d n Nx Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ)
    (Fprev Fnext : DetSingleCol d n Nx Nξ → ℝ) (k : SpaceGrid d Nx) (a : Fin n) : ℝ :=
  (∑ l : PhaseGrid n Nξ,
    (uAvg l a * ((Fnext (k, l) - Fprev (k, l)) / dt) +
      ∑ i : Fin d,
        (stencilA dt hx uAvg fAvg εVisc i a l / dt *
            (if 0 < (k i).1 then Fprev (periodicShiftMinus i k, l) else 0) +
          2 * εVisc l * uAvg l a / hx ^ 2 * Fprev (k, l) +
          stencilC dt hx uAvg fAvg εVisc i a l / dt *
            (if (k i).1 + 1 < Nx then Fprev (periodicShiftPlus i k, l) else 0)))) +
    (∑ i : Fin d, (R i *ᵥ Fprev) (k, a)) / dt

theorem detCellResidualWithBoundary_def {d n Nx Nξ : ℕ} [NeZero Nx] (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ)
    (Fprev Fnext : DetSingleCol d n Nx Nξ → ℝ) (k : SpaceGrid d Nx) (a : Fin n) :
    detCellResidualWithBoundary dt hx uAvg fAvg εVisc R Fprev Fnext k a =
      (∑ l : PhaseGrid n Nξ,
        (uAvg l a * ((Fnext (k, l) - Fprev (k, l)) / dt) +
          ∑ i : Fin d,
            (stencilA dt hx uAvg fAvg εVisc i a l / dt *
                (if 0 < (k i).1 then Fprev (periodicShiftMinus i k, l) else 0) +
              2 * εVisc l * uAvg l a / hx ^ 2 * Fprev (k, l) +
              stencilC dt hx uAvg fAvg εVisc i a l / dt *
                (if (k i).1 + 1 < Nx then Fprev (periodicShiftPlus i k, l) else 0)))) +
        (∑ i : Fin d, (R i *ᵥ Fprev) (k, a)) / dt := by rfl

private lemma dirJordanMatrix_mulVec_apply {d Nx : ℕ} [NeZero Nx] (i : Fin d)
    (v : SpaceGrid d Nx → ℝ) (k : SpaceGrid d Nx) :
    (dirJordanMatrix d Nx i *ᵥ v) k =
      if (k i).1 + 1 < Nx then v (periodicShiftPlus i k) else 0 := by
  by_cases hlt : (k i).1 + 1 < Nx
  · simp only [hlt, ↓reduceIte, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (periodicShiftPlus i k)]
    · rw [(dirJordanMatrix_apply_eq_one_iff i k (periodicShiftPlus i k)).2 ⟨rfl, hlt⟩, one_mul]
    · intro k' _ hk'
      have hz : dirJordanMatrix d Nx i k k' = 0 := by
        by_contra hne
        exact hk' ((dirJordanMatrix_apply_eq_one_iff i k k').1 hne).1
      rw [hz, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hlt, ↓reduceIte, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    have hz : dirJordanMatrix d Nx i k k' = 0 := by
      by_contra hne
      exact hlt ((dirJordanMatrix_apply_eq_one_iff i k k').1 hne).2
    rw [hz, zero_mul]

private lemma dirJordanMatrix_transpose_mulVec_apply {d Nx : ℕ} [NeZero Nx] (i : Fin d)
    (v : SpaceGrid d Nx → ℝ) (k : SpaceGrid d Nx) :
    ((dirJordanMatrix d Nx i)ᵀ *ᵥ v) k =
      if 0 < (k i).1 then v (periodicShiftMinus i k) else 0 := by
  by_cases hpos : 0 < (k i).1
  · simp only [hpos, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hlt : (periodicShiftMinus i k i).1 + 1 < Nx := by
      rw [periodicShiftMinus_apply_same]
      have hk : (k i).1 < Nx := (k i).isLt
      have h1 : (k i).1 + Nx - 1 = (k i).1 - 1 + Nx := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hk_eq : k = periodicShiftPlus i (periodicShiftMinus i k) :=
      (periodicShiftPlus_periodicShiftMinus i k).symm
    rw [Finset.sum_eq_single (periodicShiftMinus i k)]
    · rw [(dirJordanMatrix_apply_eq_one_iff i (periodicShiftMinus i k) k).2 ⟨hk_eq, hlt⟩, one_mul]
    · intro k' _ hk'
      have hz : dirJordanMatrix d Nx i k' k = 0 := by
        by_contra hne
        have heq := ((dirJordanMatrix_apply_eq_one_iff i k' k).1 hne).1
        apply hk'
        rw [heq, periodicShiftMinus_periodicShiftPlus]
      rw [hz, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hpos, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    have hz : dirJordanMatrix d Nx i k' k = 0 := by
      by_contra hne
      have h1 := (dirJordanMatrix_apply_eq_one_iff i k' k).1 hne
      have hki : (k i).1 = (k' i).1 + 1 := by
        rw [h1.1, periodicShiftPlus_apply_same, Nat.mod_eq_of_lt h1.2]
      omega
    rw [hz, zero_mul]

/-- Single-step matrix balance with arbitrary boundary matrices `R` equals `dt` times
`detCellResidualWithBoundary`. -/
theorem detSingleStepWithBoundary_mulVec_eq_dt_mul_residual {d n Nx Nξ : ℕ} [NeZero Nx]
    {dt hx : ℝ} (hdt : 0 < dt) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ) (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ)
    (Fprev Fnext : DetSingleCol d n Nx Nξ → ℝ) (k : SpaceGrid d Nx) (a : Fin n) :
    (detSingleStepB d Nx uAvg *ᵥ Fnext +
        detSingleStepDWithBoundary Nx dt hx uAvg fAvg εVisc R *ᵥ Fprev) (k, a) =
      dt * detCellResidualWithBoundary dt hx uAvg fAvg εVisc R Fprev Fnext k a := by
  have hdt0 : dt ≠ 0 := hdt.ne'
  rw [Pi.add_apply, detSingleStepB_mulVec_apply, detSingleStepDWithBoundary_def,
    Matrix.add_mulVec, Pi.add_apply, one_kronecker_mulVec_apply, Matrix.sum_mulVec,
    Finset.sum_apply]
  have hBterm : (Matrix.of (stencilB d dt hx uAvg εVisc) *ᵥ fun l ↦ Fprev (k, l)) a =
      ∑ l : PhaseGrid n Nξ,
        (-uAvg l a + ∑ _i : Fin d, 2 * εVisc l * uAvg l a * (dt / hx ^ 2)) * Fprev (k, l) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, stencilB_def, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  have hDsum : (∑ i : Fin d,
      (((dirJordanMatrix d Nx i)ᵀ ⊗ₖ Matrix.of (stencilA dt hx uAvg fAvg εVisc i) +
          dirJordanMatrix d Nx i ⊗ₖ Matrix.of (stencilC dt hx uAvg fAvg εVisc i) +
          R i) *ᵥ Fprev) (k, a)) =
      (∑ i : Fin d,
        ((∑ l : PhaseGrid n Nξ, stencilA dt hx uAvg fAvg εVisc i a l *
            (if 0 < (k i).1 then Fprev (periodicShiftMinus i k, l) else 0)) +
          ∑ l : PhaseGrid n Nξ, stencilC dt hx uAvg fAvg εVisc i a l *
            (if (k i).1 + 1 < Nx then Fprev (periodicShiftPlus i k, l) else 0))) +
        ∑ i : Fin d, (R i *ᵥ Fprev) (k, a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.add_mulVec, Pi.add_apply]
    congr 1
    have hL : (((dirJordanMatrix d Nx i)ᵀ ⊗ₖ
        Matrix.of (stencilA dt hx uAvg fAvg εVisc i)) *ᵥ Fprev) (k, a) =
        ∑ l : PhaseGrid n Nξ, stencilA dt hx uAvg fAvg εVisc i a l *
          (if 0 < (k i).1 then Fprev (periodicShiftMinus i k, l) else 0) := by
      rw [mulVec_kronecker_apply]
      have hswap_l : (∑ b : SpaceGrid d Nx, (dirJordanMatrix d Nx i)ᵀ k b *
          (Matrix.of (stencilA dt hx uAvg fAvg εVisc i) *ᵥ fun l ↦ Fprev (b, l)) a) =
          ∑ l : PhaseGrid n Nξ, stencilA dt hx uAvg fAvg εVisc i a l *
            ((dirJordanMatrix d Nx i)ᵀ *ᵥ fun b ↦ Fprev (b, l)) k := by
        simp_rw [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hswap_l]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [dirJordanMatrix_transpose_mulVec_apply]
    have hR : ((dirJordanMatrix d Nx i ⊗ₖ
        Matrix.of (stencilC dt hx uAvg fAvg εVisc i)) *ᵥ Fprev) (k, a) =
        ∑ l : PhaseGrid n Nξ, stencilC dt hx uAvg fAvg εVisc i a l *
          (if (k i).1 + 1 < Nx then Fprev (periodicShiftPlus i k, l) else 0) := by
      rw [mulVec_kronecker_apply]
      have hswap_r : (∑ b : SpaceGrid d Nx, dirJordanMatrix d Nx i k b *
          (Matrix.of (stencilC dt hx uAvg fAvg εVisc i) *ᵥ fun l ↦ Fprev (b, l)) a) =
          ∑ l : PhaseGrid n Nξ, stencilC dt hx uAvg fAvg εVisc i a l *
            (dirJordanMatrix d Nx i *ᵥ fun b ↦ Fprev (b, l)) k := by
        simp_rw [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hswap_r]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [dirJordanMatrix_mulVec_apply]
    rw [hL, hR]
  rw [hBterm, hDsum]
  simp only [detCellResidualWithBoundary, mul_add, Finset.mul_sum, mul_div_cancel₀ _ hdt0]
  have hswap : ∀ (g : PhaseGrid n Nξ → Fin d → ℝ),
      (∑ l : PhaseGrid n Nξ, ∑ i : Fin d, g l i) = ∑ i : Fin d, ∑ l : PhaseGrid n Nξ, g l i :=
    fun _ ↦ Finset.sum_comm
  simp only [Finset.sum_add_distrib]
  rw [hswap (fun l i ↦ dt * (stencilA dt hx uAvg fAvg εVisc i a l / dt *
      if 0 < (k i).1 then Fprev (periodicShiftMinus i k, l) else 0)),
    hswap (fun l i ↦ dt * (2 * εVisc l * uAvg l a / hx ^ 2 * Fprev (k, l))),
    hswap (fun l i ↦ dt * (stencilC dt hx uAvg fAvg εVisc i a l / dt *
      if (k i).1 + 1 < Nx then Fprev (periodicShiftPlus i k, l) else 0))]
  have h1 : (∑ x : PhaseGrid n Nξ, uAvg x a * Fnext (k, x)) +
      ((∑ x : PhaseGrid n Nξ,
        (-uAvg x a + ∑ _i : Fin d, 2 * εVisc x * uAvg x a * (dt / hx ^ 2)) * Fprev (k, x)) +
        ∑ i : Fin d,
          ((∑ x : PhaseGrid n Nξ, stencilA dt hx uAvg fAvg εVisc i a x *
              if 0 < (k i).1 then Fprev (periodicShiftMinus i k, x) else 0) +
            ∑ x : PhaseGrid n Nξ, stencilC dt hx uAvg fAvg εVisc i a x *
              if (k i).1 + 1 < Nx then Fprev (periodicShiftPlus i k, x) else 0)) =
      (∑ x : PhaseGrid n Nξ, dt * (uAvg x a * ((Fnext (k, x) - Fprev (k, x)) / dt))) +
        ((∑ i : Fin d, ∑ x : PhaseGrid n Nξ,
            dt * (stencilA dt hx uAvg fAvg εVisc i a x / dt *
              if 0 < (k i).1 then Fprev (periodicShiftMinus i k, x) else 0)) +
          (∑ i : Fin d, ∑ x : PhaseGrid n Nξ,
            dt * (2 * εVisc x * uAvg x a / hx ^ 2 * Fprev (k, x))) +
          ∑ i : Fin d, ∑ x : PhaseGrid n Nξ,
            dt * (stencilC dt hx uAvg fAvg εVisc i a x / dt *
              if (k i).1 + 1 < Nx then Fprev (periodicShiftPlus i k, x) else 0)) := by
    have hsplit : (∑ x : PhaseGrid n Nξ,
        (-uAvg x a + ∑ _i : Fin d, 2 * εVisc x * uAvg x a * (dt / hx ^ 2)) * Fprev (k, x)) =
        (∑ x : PhaseGrid n Nξ, -uAvg x a * Fprev (k, x)) +
          ∑ i : Fin d, ∑ x : PhaseGrid n Nξ,
            2 * εVisc x * uAvg x a * (dt / hx ^ 2) * Fprev (k, x) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1; exact Finset.sum_comm
    rw [hsplit]
    have hA_eq : ∀ i x, dt * (stencilA dt hx uAvg fAvg εVisc i a x / dt *
        if 0 < (k i).1 then Fprev (periodicShiftMinus i k, x) else 0) =
        stencilA dt hx uAvg fAvg εVisc i a x *
          if 0 < (k i).1 then Fprev (periodicShiftMinus i k, x) else 0 := by
      intro i x; field_simp [hdt0]
    have hC_eq : ∀ i x, dt * (stencilC dt hx uAvg fAvg εVisc i a x / dt *
        if (k i).1 + 1 < Nx then Fprev (periodicShiftPlus i k, x) else 0) =
        stencilC dt hx uAvg fAvg εVisc i a x *
          if (k i).1 + 1 < Nx then Fprev (periodicShiftPlus i k, x) else 0 := by
      intro i x; field_simp [hdt0]
    have hU_eq : (∑ x : PhaseGrid n Nξ, uAvg x a * Fnext (k, x)) +
        ∑ x : PhaseGrid n Nξ, -uAvg x a * Fprev (k, x) =
        ∑ x : PhaseGrid n Nξ, dt * (uAvg x a * ((Fnext (k, x) - Fprev (k, x)) / dt)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; field_simp [hdt0]; ring
    have hE_eq : ∀ x,
        2 * εVisc x * uAvg x a * (dt / hx ^ 2) * Fprev (k, x) =
          dt * (2 * εVisc x * uAvg x a / hx ^ 2 * Fprev (k, x)) := fun x ↦ by ring
    simp_rw [hA_eq, hC_eq, hE_eq]
    rw [Finset.sum_add_distrib, ← hU_eq]
    ring
  rw [← add_assoc, ← add_assoc]
  rw [show (∑ l, uAvg l a * Fnext (k, l)) +
      ∑ l, (-uAvg l a + ∑ _i, 2 * εVisc l * uAvg l a * (dt / hx ^ 2)) * Fprev (k, l) +
      ((∑ x, ∑ l, stencilA dt hx uAvg fAvg εVisc x a l *
          if 0 < (k x).1 then Fprev (periodicShiftMinus x k, l) else 0) +
        ∑ x, ∑ l, stencilC dt hx uAvg fAvg εVisc x a l *
          if (k x).1 + 1 < Nx then Fprev (periodicShiftPlus x k, l) else 0) =
      (∑ x, uAvg x a * Fnext (k, x)) +
        ((∑ x, (-uAvg x a + ∑ _i, 2 * εVisc x * uAvg x a * (dt / hx ^ 2)) * Fprev (k, x)) +
          ∑ i, ((∑ x, stencilA dt hx uAvg fAvg εVisc i a x *
              if 0 < (k i).1 then Fprev (periodicShiftMinus i k, x) else 0) +
            ∑ x, stencilC dt hx uAvg fAvg εVisc i a x *
              if (k i).1 + 1 < Nx then Fprev (periodicShiftPlus i k, x) else 0)) by
      simp only [Finset.sum_add_distrib]; ring]
  rw [h1]

/-- **General-Boundary Primal Feasibility Equivalence**: for `0 < dt`,
`detAllStepMatrixWithBoundary` is primal-feasible iff `F ≥ 0`, `∑ l, F_{kl}^j = 1`, and
`detCellResidualWithBoundary` vanishes on every `(j, k, a)`. -/
theorem isPrimalFeasible_detAllStepMatrixWithBoundary_iff {d n Nt Nx Nξ : ℕ} [NeZero Nx]
    {dt hx : ℝ} (hdt : 0 < dt) (uAvg : PhaseGrid n Nξ → Fin n → ℝ)
    (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ) (εVisc : PhaseGrid n Nξ → ℝ)
    (R : Fin d → Matrix (SpaceGrid d Nx × Fin n) (DetSingleCol d n Nx Nξ) ℝ)
    (F0 : DetSingleCol d n Nx Nξ → ℝ) (F : DetAllCol d n Nt Nx Nξ → ℝ) :
    LinearProgramming.IsPrimalFeasible
        (detAllStepMatrixWithBoundary Nt Nx dt hx uAvg fAvg εVisc R)
        (detAllStepRHSWithBoundary Nt dt hx uAvg fAvg εVisc R F0) F ↔
      (∀ j k l, 0 ≤ F (j, (k, l))) ∧ (∀ j k, ∑ l : PhaseGrid n Nξ, F (j, (k, l)) = 1) ∧
        ∀ (j : Fin Nt) (k : SpaceGrid d Nx) (a : Fin n),
          detCellResidualWithBoundary dt hx uAvg fAvg εVisc R
            (prevTimeSlice F0 F j) (fun kl ↦ F (j, kl)) k a = 0 := by
  have hB : ∀ j ka, (detAllStepBWithBoundary Nt Nx dt hx uAvg fAvg εVisc R *ᵥ F) (j, ka) =
      (if hj : j.1 = 0 then 0
        else (detSingleStepDWithBoundary Nx dt hx uAvg fAvg εVisc R *ᵥ
          fun kl ↦ F (⟨j.1 - 1, by omega⟩, kl)) ka) +
        (detSingleStepB d Nx uAvg *ᵥ fun kl ↦ F (j, kl)) ka := by
    intro j ka
    rw [detAllStepBWithBoundary_def, Matrix.add_mulVec, Pi.add_apply, one_kronecker_mulVec_apply,
      mulVec_kronecker_apply]
    congr 1
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have h0 : (jordanNilpotent Nt)ᵀ j j' = 0 := by simp [jordanNilpotent_apply]; omega
      rw [h0, zero_mul]
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
      · have h1 : (jordanNilpotent Nt)ᵀ j ⟨j.1 - 1, by omega⟩ = 1 := by
          simp [jordanNilpotent_apply]; omega
        rw [h1, one_mul]
      · intro j' _ hj'
        have h0 : (jordanNilpotent Nt)ᵀ j j' = 0 := by
          simp only [Matrix.transpose_apply, jordanNilpotent_apply, ite_eq_right_iff, one_ne_zero,
            imp_false]
          intro hsucc; apply hj'; exact Fin.ext (by simp; omega)
        rw [h0, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  constructor
  · intro hF
    refine ⟨fun j k l ↦ hF.nonneg (j, (k, l)), fun j k ↦ ?_, fun j k a ↦ ?_⟩
    · have hrow := congrFun hF.mulVec_eq (Sum.inl (j, (k, ())))
      simpa [detAllStepMatrixWithBoundary_def, detAllStepRHSWithBoundary] using hrow
    · have hrow := congrFun hF.mulVec_eq (Sum.inr (j, (k, a)))
      simp only [detAllStepMatrixWithBoundary_def, Matrix.fromRows_mulVec, Sum.elim_inr,
        detAllStepRHSWithBoundary] at hrow
      rw [hB] at hrow
      have hbal : (detSingleStepB d Nx uAvg *ᵥ fun kl ↦ F (j, kl)) (k, a) +
          (detSingleStepDWithBoundary Nx dt hx uAvg fAvg εVisc R *ᵥ
            prevTimeSlice F0 F j) (k, a) = 0 := by
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceDIte, ↓reduceIte, zero_add] at hrow
          rw [prevTimeSlice_of_zero _ _ j hj]; linarith
        · simp only [hj, ↓reduceDIte, ↓reduceIte] at hrow
          rw [prevTimeSlice_of_ne_zero _ _ j hj]; linarith
      rw [← Pi.add_apply, detSingleStepWithBoundary_mulVec_eq_dt_mul_residual hdt] at hbal
      exact (mul_eq_zero.mp hbal).resolve_left hdt.ne'
  · rintro ⟨hnn, hsum, hres⟩
    refine ⟨?_, fun ⟨j, k, l⟩ ↦ hnn j k l⟩
    ext r
    cases r with
    | inl jku =>
        rcases jku with ⟨j, k, u⟩
        simpa [detAllStepMatrixWithBoundary_def, detAllStepRHSWithBoundary] using hsum j k
    | inr jka =>
        rcases jka with ⟨j, k, a⟩
        simp only [detAllStepMatrixWithBoundary_def, Matrix.fromRows_mulVec, Sum.elim_inr,
          detAllStepRHSWithBoundary]
        rw [hB]
        have hbal := detSingleStepWithBoundary_mulVec_eq_dt_mul_residual (hx := hx) hdt uAvg fAvg
          εVisc R (prevTimeSlice F0 F j) (fun kl ↦ F (j, kl)) k a
        rw [hres j k a, mul_zero] at hbal
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceDIte, ↓reduceIte, zero_add]
          rw [prevTimeSlice_of_zero _ _ j hj, Pi.add_apply] at hbal; linarith
        · simp only [hj, ↓reduceDIte, ↓reduceIte]
          rw [prevTimeSlice_of_ne_zero _ _ j hj, Pi.add_apply] at hbal; linarith

end Papers.arxiv_2604_11825
