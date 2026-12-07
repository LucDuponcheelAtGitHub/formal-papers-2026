module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, Xiaokuan Zhao, "Design of Transit Networks:
Global Optimization of Continuous Approximation Models via Geometric Programming",
arXiv:2603.16710 (v1), https://arxiv.org/abs/2603.16710v1. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.GeometricProgramming.Basic
public import Papers.arxiv_2603_16710.Heterogeneous
public import Papers.arxiv_2603_16710.HomogeneousGP

/-!
# Heterogeneous Grid Transit Network Geometric Programming and Global Optimality

Standard-form geometric programming formulation and log-coordinate global optimality (Section 3,
Section 4.1), together with an asymmetric `N = 2` benchmark joint-satisfiability witness, for
cell-discretized heterogeneous grid-based transit network design from Haoyang Mao, Weihua Gu,
Wenbo Fan, Zhicheng Jin, and Xiaokuan Zhao, *Design of Transit Networks: Global Optimization of
Continuous Approximation Models via Geometric Programming* (`arXiv:2603.16710v1`).

## Main declarations

- **Standard-form GP formulation and global optimality (Section 3 & Section 4.1)**:
  - `TransitNetwork.HetTermIdx`, `TransitNetwork.hetnetTermCoeff`,
    `TransitNetwork.hetnetTermExp`, `TransitNetwork.hetnetCapCoeff`,
    `TransitNetwork.hetnetCapExp`, `TransitNetwork.hetnetGP`,
    `TransitNetwork.hetnetGP_obj_eval`, `TransitNetwork.hetnetGP_isFeasible_iff`,
    `TransitNetwork.hetnetGP_isFeasible_iff_ofVec`,
    `TransitNetwork.hetnetGP_convex_logFeasibleSet`,
    `TransitNetwork.hetnet_isOptimal_of_isLocalOptimal`,
    `TransitNetwork.hetPolicy_isOptimal_of_isLocalOptimal`.
- **Asymmetric `N = 2` benchmark joint-satisfiability witness (Section 4.1)**:
  - `TransitNetwork.asymmetricBenchmarkDemand`, `TransitNetwork.benchmarkDiscreteHetPolicy`,
    `TransitNetwork.hetnet_benchmark_joint_satisfiability`.

## Source correspondence

- `IEEE-conference-template-062824.tex`:
  - Section 3:
    `hetnetGP`, `hetnetGP_obj_eval`, `hetnetGP_isFeasible_iff`, `hetnetGP_convex_logFeasibleSet`,
    `hetnet_isOptimal_of_isLocalOptimal`, `hetPolicy_isOptimal_of_isLocalOptimal`.
  - Section 4.1: `asymmetricBenchmarkDemand`,
    `benchmarkDiscreteHetPolicy`, `hetnet_benchmark_joint_satisfiability`.

## Formalization Notes

None.
-/

public section

open scoped Topology

namespace Papers.arxiv_2603_16710

namespace TransitNetwork

open Optimization

/-! ### 1. Monomial Term Indexing and Exponent Algebra Helpers -/

section HetGP

/-- Index type for all candidate monomial terms in the `N × N` cell-discretized heterogeneous
total system cost `Z = Z_A / \mu + Z_P`. -/
inductive HetTermIdx (N : ℕ) : Type
  | lineEW (n' : Fin N)
  | lineNS (n : Fin N)
  | stop (n' n : Fin N)
  | distEW (n' : Fin N)
  | distNS (n : Fin N)
  | cruiseEW (n' : Fin N)
  | cruiseNS (n : Fin N)
  | dwellEW (n' n : Fin N)
  | dwellNS (n n' : Fin N)
  | accessEW (n' : Fin N)
  | accessNS (n : Fin N)
  | waitEW (n' : Fin N)
  | waitNS (n : Fin N)
  | rideCruise
  | rideDwellNS (n : Fin N)
  | rideDwellEW (n' : Fin N)
  | transfer
  deriving DecidableEq

/-- Equivalence between the 17-block sum type and `HetTermIdx N`. -/
@[expose] def hetTermIdxEquiv (N : ℕ) :
    ((((((((((((((((Fin N ⊕ Fin N) ⊕ (Fin N × Fin N)) ⊕ Fin N) ⊕ Fin N) ⊕ Fin N) ⊕ Fin N) ⊕
      (Fin N × Fin N)) ⊕ (Fin N × Fin N)) ⊕ Fin N) ⊕ Fin N) ⊕ Fin N) ⊕ Fin N) ⊕ Unit) ⊕
      Fin N) ⊕ Fin N) ⊕ Unit) ≃ HetTermIdx N where
  toFun := fun s ↦ by
    rcases s with (((((((((((((((n' | n) | ⟨n', n⟩) | n') | n) | n') | n) |
      ⟨n', n⟩) | ⟨n, n'⟩) | n') | n) | n') | n) | ⟨⟩) | n) | n') | ⟨⟩
    · exact .lineEW n'
    · exact .lineNS n
    · exact .stop n' n
    · exact .distEW n'
    · exact .distNS n
    · exact .cruiseEW n'
    · exact .cruiseNS n
    · exact .dwellEW n' n
    · exact .dwellNS n n'
    · exact .accessEW n'
    · exact .accessNS n
    · exact .waitEW n'
    · exact .waitNS n
    · exact .rideCruise
    · exact .rideDwellNS n
    · exact .rideDwellEW n'
    · exact .transfer
  invFun := fun
    | .lineEW n' => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl n')))))))))))))))
    | .lineNS n => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr n)))))))))))))))
    | .stop n' n => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (n', n)))))))))))))))
    | .distEW n' => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr n')))))))))))))
    | .distNS n => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr n))))))))))))
    | .cruiseEW n' => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr n')))))))))))
    | .cruiseNS n => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr n))))))))))
    | .dwellEW n' n => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inr (n', n))))))))))
    | .dwellNS n n' => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr (n, n')))))))))
    | .accessEW n' => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr n')))))))
    | .accessNS n => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr n))))))
    | .waitEW n' => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr n')))))
    | .waitNS n => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr n))))
    | .rideCruise => Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))
    | .rideDwellNS n => Sum.inl (Sum.inl (Sum.inr n))
    | .rideDwellEW n' => Sum.inl (Sum.inr n')
    | .transfer => Sum.inr ()
  left_inv := fun s ↦ by
    rcases s with (((((((((((((((n' | n) | ⟨n', n⟩) | n') | n) | n') | n) |
      ⟨n', n⟩) | ⟨n, n'⟩) | n') | n) | n') | n) | ⟨⟩) | n) | n') | ⟨⟩ <;> rfl
  right_inv := fun t ↦ by cases t <;> rfl

/-- Finite enumeration of `HetTermIdx N`. -/
noncomputable instance HetTermIdx.instFintype (N : ℕ) : Fintype (HetTermIdx N) :=
  Fintype.ofEquiv _ (hetTermIdxEquiv N)

/-- Coefficients of the candidate monomial terms in the `N × N` cell-discretized heterogeneous
total system cost `Z = Z_A / \mu + Z_P`. -/
@[expose] noncomputable def hetnetTermCoeff {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N) :
    HetTermIdx N → ℝ
  | .lineEW _ => 2 * p.unitLineCost * (N : ℝ) * g.cellWidth ^ 2 / p.vot
  | .lineNS _ => 2 * p.unitLineCost * (N : ℝ) * g.cellWidth ^ 2 / p.vot
  | .stop _ _ => 4 * p.unitStopCost * g.cellWidth ^ 2 / p.vot
  | .distEW _ => 2 * p.unitVehDistCost * (N : ℝ) * g.cellWidth ^ 2 / p.vot
  | .distNS _ => 2 * p.unitVehDistCost * (N : ℝ) * g.cellWidth ^ 2 / p.vot
  | .cruiseEW _ => 2 * p.unitVehTimeCost * (N : ℝ) * g.cellWidth ^ 2 / (p.vot * p.cruiseSpeed)
  | .cruiseNS _ => 2 * p.unitVehTimeCost * (N : ℝ) * g.cellWidth ^ 2 / (p.vot * p.cruiseSpeed)
  | .dwellEW _ _ => 2 * p.unitVehTimeCost * g.cellWidth ^ 2 * p.stopDelay / p.vot
  | .dwellNS _ _ => 2 * p.unitVehTimeCost * g.cellWidth ^ 2 * p.stopDelay / p.vot
  | .accessEW n' => p.walkFactor * g.boAlEW n' / (4 * p.walkSpeed)
  | .accessNS n => p.walkFactor * g.boAlNS n / (4 * p.walkSpeed)
  | .waitEW n' => g.boTrEW n' / 2
  | .waitNS n => g.boTrNS n / 2
  | .rideCruise => g.totalFl / p.cruiseSpeed
  | .rideDwellNS n => p.stopDelay * g.flNS n
  | .rideDwellEW n' => p.stopDelay * g.flEW n'
  | .transfer => p.transferPenalty * g.totalTr

/-- Exponent vectors in `Fin 4 × Fin N → ℝ` for the candidate monomial terms of `hetnetGP`. -/
@[expose] noncomputable def hetnetTermExp {N : ℕ} : HetTermIdx N → Fin 4 × Fin N → ℝ
  | .lineEW n' => Pi.single (0, n') 1
  | .lineNS n => Pi.single (1, n) 1
  | .stop n' n => Pi.single (0, n') 1 + Pi.single (1, n) 1
  | .distEW n' => Pi.single (0, n') 1 + Pi.single (2, n') (-1)
  | .distNS n => Pi.single (1, n) 1 + Pi.single (3, n) (-1)
  | .cruiseEW n' => Pi.single (0, n') 1 + Pi.single (2, n') (-1)
  | .cruiseNS n => Pi.single (1, n) 1 + Pi.single (3, n) (-1)
  | .dwellEW n' n => Pi.single (0, n') 1 + Pi.single (1, n) 1 + Pi.single (2, n') (-1)
  | .dwellNS n n' => Pi.single (1, n) 1 + Pi.single (0, n') 1 + Pi.single (3, n) (-1)
  | .accessEW n' => Pi.single (0, n') (-1)
  | .accessNS n => Pi.single (1, n) (-1)
  | .waitEW n' => Pi.single (2, n') 1
  | .waitNS n => Pi.single (3, n) 1
  | .rideCruise => 0
  | .rideDwellNS n => Pi.single (1, n) 1
  | .rideDwellEW n' => Pi.single (0, n') 1
  | .transfer => 0

/-- Nonnegativity of all candidate coefficients in `hetnetTermCoeff`. -/
theorem hetnetTermCoeff_nonneg {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    (hp : p.IsPos) (hg : g.IsNonneg) (t : HetTermIdx N) :
    0 ≤ hetnetTermCoeff p g t := by
  cases t with
  | lineEW _ | lineNS _ =>
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp.unitLineCost_nonneg)
      (Nat.cast_nonneg N)) (sq_nonneg g.cellWidth)) hp.vot_pos.le
  | stop _ _ =>
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.unitStopCost_nonneg)
      (sq_nonneg g.cellWidth)) hp.vot_pos.le
  | distEW _ | distNS _ =>
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp.unitVehDistCost_nonneg)
      (Nat.cast_nonneg N)) (sq_nonneg g.cellWidth)) hp.vot_pos.le
  | cruiseEW _ | cruiseNS _ =>
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp.unitVehTimeCost_nonneg)
      (Nat.cast_nonneg N)) (sq_nonneg g.cellWidth)) (mul_pos hp.vot_pos hp.cruiseSpeed_pos).le
  | dwellEW _ _ | dwellNS _ _ =>
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp.unitVehTimeCost_nonneg)
      (sq_nonneg g.cellWidth)) hp.stopDelay_nonneg) hp.vot_pos.le
  | accessEW n' =>
    exact div_nonneg (mul_nonneg hp.walkFactor_pos.le (hg.2.1 n'))
      (mul_nonneg (by norm_num) hp.walkSpeed_pos.le)
  | accessNS n =>
    exact div_nonneg (mul_nonneg hp.walkFactor_pos.le (hg.2.2.1 n))
      (mul_nonneg (by norm_num) hp.walkSpeed_pos.le)
  | waitEW n' => exact div_nonneg (hg.2.2.2.1 n') (by norm_num)
  | waitNS n => exact div_nonneg (hg.2.2.2.2.1 n) (by norm_num)
  | rideCruise => exact div_nonneg hg.2.2.2.2.2.2.2.1 hp.cruiseSpeed_pos.le
  | rideDwellNS n => exact mul_nonneg hp.stopDelay_nonneg (hg.2.2.2.2.2.2.1 n)
  | rideDwellEW n' => exact mul_nonneg hp.stopDelay_nonneg (hg.2.2.2.2.2.1 n')
  | transfer => exact mul_nonneg hp.transferPenalty_nonneg hg.2.2.2.2.2.2.2.2.1

private theorem prod_rpow_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (j : ι) (a : ℝ) :
    (∏ i : ι, (x i) ^ ((Pi.single j a : ι → ℝ) i)) = (x j) ^ a := by
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem prod_rpow_add {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (u v : ι → ℝ) :
    (∏ i : ι, (x i) ^ ((u + v) i)) = (∏ i : ι, (x i) ^ (u i)) * (∏ i : ι, (x i) ^ (v i)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Real.rpow_add (hx i)]

/-- Normalized capacity constraint coefficients `\lambda_{fl}^{EW}(y_{n'}) / C` (`(0, n')`) and
`\lambda_{fl}^{NS}(x_n) / C` (`(1, n)`). -/
@[expose] noncomputable def hetnetCapCoeff {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N) :
    Fin 2 × Fin N → ℝ
  | (0, n') => g.peakFlEW n' / p.vehCapacity
  | (1, n) => g.peakFlNS n / p.vehCapacity

/-- Exponent vectors for the normalized capacity constraints of `hetnetGP`. -/
@[expose] noncomputable def hetnetCapExp {N : ℕ} : Fin 2 × Fin N → Fin 4 × Fin N → ℝ
  | (0, n') => Pi.single (0, n') (-1) + Pi.single (2, n') 1
  | (1, n) => Pi.single (1, n) (-1) + Pi.single (3, n) 1

/-- Standard-form geometric program for the `N × N`
cell-discretized heterogeneous transit network design problem over `4 N` decision variables
(`Fin 4 × Fin N`) and active normalized capacity constraints. -/
@[expose] noncomputable def hetnetGP {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N) :
    GeometricProgram (Fin 4 × Fin N) {t : HetTermIdx N // 0 < hetnetTermCoeff p g t}
      Empty {u : Fin 2 × Fin N // 0 < hetnetCapCoeff p g u} (fun _ ↦ Unit) where
  obj := nonnegPosynomial (hetnetTermCoeff p g) hetnetTermExp
  eqCon := Empty.elim
  ineqCon u := singleTermPosynomial (hetnetCapCoeff p g u.1) u.2 (hetnetCapExp u.1)

/-- Definitional unfolding of `hetnetGP`. -/
theorem hetnetGP_def {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N) :
    hetnetGP p g =
      { obj := nonnegPosynomial (hetnetTermCoeff p g) hetnetTermExp
        eqCon := Empty.elim
        ineqCon := fun u ↦ singleTermPosynomial (hetnetCapCoeff p g u.1) u.2 (hetnetCapExp u.1) } :=
  rfl

private theorem sum_hetnetTermIdx {N : ℕ} (f : HetTermIdx N → ℝ) :
    (∑ t : HetTermIdx N, f t) =
      (∑ n' : Fin N, f (.lineEW n')) + (∑ n : Fin N, f (.lineNS n)) +
      (∑ n' : Fin N, ∑ n : Fin N, f (.stop n' n)) +
      (∑ n' : Fin N, f (.distEW n')) + (∑ n : Fin N, f (.distNS n)) +
      (∑ n' : Fin N, f (.cruiseEW n')) + (∑ n : Fin N, f (.cruiseNS n)) +
      (∑ n' : Fin N, ∑ n : Fin N, f (.dwellEW n' n)) +
      (∑ n : Fin N, ∑ n' : Fin N, f (.dwellNS n n')) +
      (∑ n' : Fin N, f (.accessEW n')) + (∑ n : Fin N, f (.accessNS n)) +
      (∑ n' : Fin N, f (.waitEW n')) + (∑ n : Fin N, f (.waitNS n)) +
      f .rideCruise + (∑ n : Fin N, f (.rideDwellNS n)) +
      (∑ n' : Fin N, f (.rideDwellEW n')) + f .transfer := by
  rw [← Equiv.sum_comp (hetTermIdxEquiv N)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, hetTermIdxEquiv]
  rfl

private theorem hetnetGP_obj_agency_eq {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} :
    (∑ n' : Fin N, (2 * p.unitLineCost * (N : ℝ) * g.cellWidth ^ 2 / p.vot) * pol.deltaEW n') +
    (∑ n : Fin N, (2 * p.unitLineCost * (N : ℝ) * g.cellWidth ^ 2 / p.vot) * pol.deltaNS n) +
    (∑ n' : Fin N, ∑ n : Fin N,
      (4 * p.unitStopCost * g.cellWidth ^ 2 / p.vot) * (pol.deltaEW n' * pol.deltaNS n)) +
    (∑ n' : Fin N, (2 * p.unitVehDistCost * (N : ℝ) * g.cellWidth ^ 2 / p.vot) *
      (pol.deltaEW n' * (pol.hEW n')⁻¹)) +
    (∑ n : Fin N, (2 * p.unitVehDistCost * (N : ℝ) * g.cellWidth ^ 2 / p.vot) *
      (pol.deltaNS n * (pol.hNS n)⁻¹)) +
    (∑ n' : Fin N, (2 * p.unitVehTimeCost * (N : ℝ) * g.cellWidth ^ 2 / (p.vot * p.cruiseSpeed)) *
      (pol.deltaEW n' * (pol.hEW n')⁻¹)) +
    (∑ n : Fin N, (2 * p.unitVehTimeCost * (N : ℝ) * g.cellWidth ^ 2 / (p.vot * p.cruiseSpeed)) *
      (pol.deltaNS n * (pol.hNS n)⁻¹)) +
    (∑ n' : Fin N, ∑ n : Fin N,
      (2 * p.unitVehTimeCost * g.cellWidth ^ 2 * p.stopDelay / p.vot) *
        (pol.deltaEW n' * pol.deltaNS n * (pol.hEW n')⁻¹)) +
    (∑ n : Fin N, ∑ n' : Fin N,
      (2 * p.unitVehTimeCost * g.cellWidth ^ 2 * p.stopDelay / p.vot) *
        (pol.deltaNS n * pol.deltaEW n' * (pol.hNS n)⁻¹)) =
    discreteHetAgencyCost p g pol / p.vot := by
  rw [discreteHetAgencyCost_def]
  simp only [DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def, div_eq_mul_inv, mul_inv,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem hetnetGP_obj_passenger_eq {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} :
    (∑ n' : Fin N, (p.walkFactor * g.boAlEW n' / (4 * p.walkSpeed)) * (pol.deltaEW n')⁻¹) +
    (∑ n : Fin N, (p.walkFactor * g.boAlNS n / (4 * p.walkSpeed)) * (pol.deltaNS n)⁻¹) +
    (∑ n' : Fin N, (g.boTrEW n' / 2) * pol.hEW n') +
    (∑ n : Fin N, (g.boTrNS n / 2) * pol.hNS n) +
    (g.totalFl / p.cruiseSpeed) +
    (∑ n : Fin N, (p.stopDelay * g.flNS n) * pol.deltaNS n) +
    (∑ n' : Fin N, (p.stopDelay * g.flEW n') * pol.deltaEW n') +
    (p.transferPenalty * g.totalTr) =
    discreteHetPassengerCost p g pol := by
  rw [discreteHetPassengerCost_def]
  simp only [div_eq_mul_inv, mul_inv, mul_add, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  ring

/-- Exact equality between `(hetnetGP p g).obj.eval pol.toVec` and `discreteHetTotalCost p g pol`
for positive parameters, nonnegative grid data, and positive discrete policies. -/
theorem hetnetGP_obj_eval {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos) :
    (hetnetGP p g).obj.eval pol.toVec = discreteHetTotalCost p g pol := by
  have hx : ∀ i : Fin 4 × Fin N, 0 < pol.toVec i :=
    (DiscreteHetPolicy.toVec_mem_posOrthant_iff pol).mpr hpol
  rw [hetnetGP_def, nonnegPosynomial_eval (hetnetTermCoeff_nonneg hp hg), sum_hetnetTermIdx]
  simp only [hetnetTermCoeff, hetnetTermExp, prod_rpow_add hx, prod_rpow_single,
    DiscreteHetPolicy.toVec_zero, DiscreteHetPolicy.toVec_one, DiscreteHetPolicy.toVec_two,
    DiscreteHetPolicy.toVec_three, Pi.zero_apply, Real.rpow_zero, Finset.prod_const_one,
    Real.rpow_one, Real.rpow_neg_one, mul_one]
  rw [discreteHetTotalCost_def, ← hetnetGP_obj_agency_eq, ← hetnetGP_obj_passenger_eq]
  ring

private theorem hetnetGP_ineq_zero_eval {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hpol : pol.IsPos) (n' : Fin N)
    (h0 : 0 < hetnetCapCoeff p g (0, n')) :
    ((hetnetGP p g).ineqCon ⟨(0, n'), h0⟩).eval pol.toVec =
      (g.peakFlEW n' / pol.qEW n') / p.vehCapacity := by
  have hx := (DiscreteHetPolicy.toVec_mem_posOrthant_iff pol).mpr hpol
  simp only [hetnetGP_def, singleTermPosynomial_eval, hetnetCapCoeff, hetnetCapExp,
    prod_rpow_add hx, prod_rpow_single, DiscreteHetPolicy.toVec_zero, DiscreteHetPolicy.toVec_two,
    Real.rpow_neg_one, Real.rpow_one, DiscreteHetPolicy.qEW_def]
  have hd : pol.deltaEW n' ≠ 0 := (hpol.1 n').ne'
  have hh : pol.hEW n' ≠ 0 := (hpol.2.2.1 n').ne'
  field_simp

private theorem hetnetGP_ineq_one_eval {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hpol : pol.IsPos) (n : Fin N)
    (h1 : 0 < hetnetCapCoeff p g (1, n)) :
    ((hetnetGP p g).ineqCon ⟨(1, n), h1⟩).eval pol.toVec =
      (g.peakFlNS n / pol.qNS n) / p.vehCapacity := by
  have hx := (DiscreteHetPolicy.toVec_mem_posOrthant_iff pol).mpr hpol
  simp only [hetnetGP_def, singleTermPosynomial_eval, hetnetCapCoeff, hetnetCapExp,
    prod_rpow_add hx, prod_rpow_single, DiscreteHetPolicy.toVec_one, DiscreteHetPolicy.toVec_three,
    Real.rpow_neg_one, Real.rpow_one, DiscreteHetPolicy.qNS_def]
  have hd : pol.deltaNS n ≠ 0 := (hpol.2.1 n).ne'
  have hh : pol.hNS n ≠ 0 := (hpol.2.2.2 n).ne'
  field_simp

/-- Equivalence between GP feasibility of `pol.toVec` for `hetnetGP p g` and positivity plus
discrete capacity satisfaction of `pol`. -/
theorem hetnetGP_isFeasible_iff {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) :
    (hetnetGP p g).IsFeasible pol.toVec ↔ pol.IsPos ∧ discreteHetSatisfiesCapacity p g pol := by
  rw [GeometricProgram.isFeasible_iff, DiscreteHetPolicy.toVec_mem_posOrthant_iff]
  refine ⟨fun ⟨hpol, _, hineq⟩ ↦ ⟨hpol, ?_⟩, fun ⟨hpol, hcap⟩ ↦ ⟨hpol, fun w ↦ Empty.elim w, ?_⟩⟩
  · rw [discreteHetSatisfiesCapacity_iff]
    refine ⟨fun n' ↦ ?_, fun n ↦ ?_⟩
    · by_cases h0 : 0 < hetnetCapCoeff p g (0, n')
      · have h := hineq ⟨(0, n'), h0⟩
        rwa [hetnetGP_ineq_zero_eval hpol n' h0, div_le_one hp.vehCapacity_pos] at h
      · have hfl0 : g.peakFlEW n' = 0 := by
          have hle : g.peakFlEW n' ≤ 0 :=
            (div_nonpos_iff.mp (not_lt.mp h0)).resolve_left
              (fun h ↦ not_le.mpr hp.vehCapacity_pos h.2) |>.1
          exact le_antisymm hle (hg.2.2.2.2.2.2.2.2.2.1 n')
        rw [hfl0, zero_div]
        exact hp.vehCapacity_pos.le
    · by_cases h1 : 0 < hetnetCapCoeff p g (1, n)
      · have h := hineq ⟨(1, n), h1⟩
        rwa [hetnetGP_ineq_one_eval hpol n h1, div_le_one hp.vehCapacity_pos] at h
      · have hfl1 : g.peakFlNS n = 0 := by
          have hle : g.peakFlNS n ≤ 0 :=
            (div_nonpos_iff.mp (not_lt.mp h1)).resolve_left
              (fun h ↦ not_le.mpr hp.vehCapacity_pos h.2) |>.1
          exact le_antisymm hle (hg.2.2.2.2.2.2.2.2.2.2 n)
        rw [hfl1, zero_div]
        exact hp.vehCapacity_pos.le
  · rw [discreteHetSatisfiesCapacity_iff] at hcap
    rintro ⟨⟨i, k⟩, hu⟩
    rcases i with ⟨_ | _ | i, hi⟩
    · change ((hetnetGP p g).ineqCon ⟨(0, k), hu⟩).eval pol.toVec ≤ 1
      rw [hetnetGP_ineq_zero_eval hpol k hu, div_le_one hp.vehCapacity_pos]
      exact hcap.1 k
    · change ((hetnetGP p g).ineqCon ⟨(1, k), hu⟩).eval pol.toVec ≤ 1
      rw [hetnetGP_ineq_one_eval hpol k hu, div_le_one hp.vehCapacity_pos]
      exact hcap.2 k
    · omega

/-- Vector-form feasibility equivalence for `hetnetGP p g`. -/
theorem hetnetGP_isFeasible_iff_ofVec {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    (hp : p.IsPos) (hg : g.IsNonneg) (r : Fin 4 × Fin N → ℝ) :
    (hetnetGP p g).IsFeasible r ↔
      (DiscreteHetPolicy.ofVec r).IsPos ∧
        discreteHetSatisfiesCapacity p g (DiscreteHetPolicy.ofVec r) := by
  simpa only [DiscreteHetPolicy.toVec_ofVec] using
    hetnetGP_isFeasible_iff (pol := DiscreteHetPolicy.ofVec r) hp hg

/-- Unconditional convexity of the log-domain feasible set `(hetnetGP p g).logFeasibleSet`
in `ℝ^{4 N}`. -/
theorem hetnetGP_convex_logFeasibleSet {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N) :
    Convex ℝ (hetnetGP p g).logFeasibleSet :=
  GeometricProgram.convex_logFeasibleSet (hetnetGP p g)

private theorem discreteHetTotalCost_nonneg_of_isPos {N : ℕ} {p : TransitParams}
    {g : DiscreteHetGrid N} {pol : DiscreteHetPolicy N}
    (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos) :
    0 ≤ discreteHetTotalCost p g pol := by
  have hag : 0 ≤ discreteHetAgencyCost p g pol := by
    rw [discreteHetAgencyCost_def]
    have h1 : 0 ≤ p.unitLineCost *
        (2 * (N : ℝ) * g.cellWidth ^ 2 * ((∑ n', pol.deltaEW n') + (∑ n, pol.deltaNS n))) :=
      mul_nonneg hp.unitLineCost_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg N))
          (sq_nonneg g.cellWidth))
          (add_nonneg (Finset.sum_nonneg fun n' _ ↦ (hpol.1 n').le)
            (Finset.sum_nonneg fun n _ ↦ (hpol.2.1 n).le)))
    have h2 : 0 ≤ p.unitStopCost *
        (4 * g.cellWidth ^ 2 * (∑ n', ∑ n, pol.deltaEW n' * pol.deltaNS n)) :=
      mul_nonneg hp.unitStopCost_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg g.cellWidth))
          (Finset.sum_nonneg fun n' _ ↦ Finset.sum_nonneg fun n _ ↦
            mul_nonneg (hpol.1 n').le (hpol.2.1 n).le))
    have h3 : 0 ≤ p.unitVehDistCost *
        (2 * (N : ℝ) * g.cellWidth ^ 2 * ((∑ n', pol.qEW n') + (∑ n, pol.qNS n))) :=
      mul_nonneg hp.unitVehDistCost_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg N))
          (sq_nonneg g.cellWidth))
          (add_nonneg (Finset.sum_nonneg fun n' _ ↦ (DiscreteHetPolicy.qEW_pos hpol n').le)
            (Finset.sum_nonneg fun n _ ↦ (DiscreteHetPolicy.qNS_pos hpol n).le)))
    have h4 : 0 ≤ p.unitVehTimeCost * (2 * g.cellWidth ^ 2 *
        ((∑ n', pol.qEW n' * ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n, pol.deltaNS n)) +
         (∑ n, pol.qNS n * ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n', pol.deltaEW n')))) :=
      mul_nonneg hp.unitVehTimeCost_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg g.cellWidth))
          (add_nonneg
            (Finset.sum_nonneg fun n' _ ↦ mul_nonneg (DiscreteHetPolicy.qEW_pos hpol n').le
              (add_nonneg (div_nonneg (Nat.cast_nonneg N) hp.cruiseSpeed_pos.le)
                (mul_nonneg hp.stopDelay_nonneg
                  (Finset.sum_nonneg fun n _ ↦ (hpol.2.1 n).le))))
            (Finset.sum_nonneg fun n _ ↦ mul_nonneg (DiscreteHetPolicy.qNS_pos hpol n).le
              (add_nonneg (div_nonneg (Nat.cast_nonneg N) hp.cruiseSpeed_pos.le)
                (mul_nonneg hp.stopDelay_nonneg
                  (Finset.sum_nonneg fun n' _ ↦ (hpol.1 n').le))))))
    linarith
  rw [discreteHetTotalCost_def]
  exact add_nonneg (div_nonneg hag hp.vot_pos.le) (discreteHetPassengerCost_nonneg hp hg hpol)

/-- Main global optimality theorem (Section 3): for positive parameters and nonnegative grid data,
every local minimum of `discreteHetTotalCost` on the primal feasible set in `Fin 4 × Fin N → ℝ`
is a global minimum. -/
theorem hetnet_isOptimal_of_isLocalOptimal {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    (hp : p.IsPos) (hg : g.IsNonneg) {r : Fin 4 × Fin N → ℝ}
    (hr : r ∈ {x : Fin 4 × Fin N → ℝ |
      (DiscreteHetPolicy.ofVec x).IsPos ∧
        discreteHetSatisfiesCapacity p g (DiscreteHetPolicy.ofVec x)})
    (hloc : IsLocalMinOn
      (fun x : Fin 4 × Fin N → ℝ ↦ discreteHetTotalCost p g (DiscreteHetPolicy.ofVec x))
      {x : Fin 4 × Fin N → ℝ |
        (DiscreteHetPolicy.ofVec x).IsPos ∧
          discreteHetSatisfiesCapacity p g (DiscreteHetPolicy.ofVec x)} r) :
    IsMinOn
      (fun x : Fin 4 × Fin N → ℝ ↦ discreteHetTotalCost p g (DiscreteHetPolicy.ofVec x))
      {x : Fin 4 × Fin N → ℝ |
        (DiscreteHetPolicy.ofVec x).IsPos ∧
          discreteHetSatisfiesCapacity p g (DiscreteHetPolicy.ofVec x)} r := by
  let S : Set (Fin 4 × Fin N → ℝ) := {x : Fin 4 × Fin N → ℝ |
    (DiscreteHetPolicy.ofVec x).IsPos ∧
      discreteHetSatisfiesCapacity p g (DiscreteHetPolicy.ofVec x)}
  have hfeasSet : {z | (hetnetGP p g).IsFeasible z} = S := by
    ext x
    exact hetnetGP_isFeasible_iff_ofVec hp hg x
  have hevalOn : ∀ x ∈ S,
      discreteHetTotalCost p g (DiscreteHetPolicy.ofVec x) = (hetnetGP p g).obj.eval x := by
    intro x hx
    simpa only [DiscreteHetPolicy.toVec_ofVec] using
      (hetnetGP_obj_eval (pol := DiscreteHetPolicy.ofVec x) hp hg hx.1).symm
  have hcost_nonneg : 0 ≤ discreteHetTotalCost p g (DiscreteHetPolicy.ofVec r) :=
    discreteHetTotalCost_nonneg_of_isPos hp hg hr.1
  rcases eq_or_lt_of_le hcost_nonneg with hzero | hpos
  · intro x hx
    change discreteHetTotalCost p g (DiscreteHetPolicy.ofVec r) ≤
      discreteHetTotalCost p g (DiscreteHetPolicy.ofVec x)
    rw [← hzero]
    exact discreteHetTotalCost_nonneg_of_isPos hp hg hx.1
  · have hobj_pos : 0 < (hetnetGP p g).obj.eval r := by rwa [← hevalOn r hr]
    have : Nonempty {t : HetTermIdx N // 0 < hetnetTermCoeff p g t} :=
      nonempty_of_nonnegPosynomial_eval_pos hobj_pos
    have hlocGP : IsLocalMinOn (hetnetGP p g).obj.eval {z | (hetnetGP p g).IsFeasible z} r := by
      rw [hfeasSet]
      exact hloc.congr (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hevalOn x hx) hr
    have hoptGP := geometricProgram_isPrimalOpt_of_isLocalMinOn (hetnetGP p g)
      ((Set.ext_iff.mp hfeasSet r).mpr hr) hlocGP
    intro x hx
    change discreteHetTotalCost p g (DiscreteHetPolicy.ofVec r) ≤
      discreteHetTotalCost p g (DiscreteHetPolicy.ofVec x)
    rw [hevalOn r hr, hevalOn x hx]
    exact hoptGP.2 x ((Set.ext_iff.mp hfeasSet x).mpr hx)

/-- Policy-space formulation of global optimality from local optimality on `DiscreteHetPolicy N`. -/
theorem hetPolicy_isOptimal_of_isLocalOptimal {N : ℕ} {p : TransitParams}
    {g : DiscreteHetGrid N} (hp : p.IsPos) (hg : g.IsNonneg) {pol : DiscreteHetPolicy N}
    (hpol : pol ∈ {q : DiscreteHetPolicy N | q.IsPos ∧ discreteHetSatisfiesCapacity p g q})
    (hloc : IsLocalMinOn (fun q : DiscreteHetPolicy N ↦ discreteHetTotalCost p g q)
      {q : DiscreteHetPolicy N | q.IsPos ∧ discreteHetSatisfiesCapacity p g q} pol) :
    IsMinOn (fun q : DiscreteHetPolicy N ↦ discreteHetTotalCost p g q)
      {q : DiscreteHetPolicy N | q.IsPos ∧ discreteHetSatisfiesCapacity p g q} pol := by
  let S : Set (Fin 4 × Fin N → ℝ) := {x : Fin 4 × Fin N → ℝ |
    (DiscreteHetPolicy.ofVec x).IsPos ∧
      discreteHetSatisfiesCapacity p g (DiscreteHetPolicy.ofVec x)}
  have hpol_eq : DiscreteHetPolicy.ofVec pol.toVec = pol := DiscreteHetPolicy.ofVec_toVec pol
  have hr : pol.toVec ∈ S := by
    change (DiscreteHetPolicy.ofVec pol.toVec).IsPos ∧
      discreteHetSatisfiesCapacity p g (DiscreteHetPolicy.ofVec pol.toVec); rwa [hpol_eq]
  have hloc' : IsLocalMinOn (fun q : DiscreteHetPolicy N ↦ discreteHetTotalCost p g q)
      {q : DiscreteHetPolicy N | q.IsPos ∧ discreteHetSatisfiesCapacity p g q}
      (DiscreteHetPolicy.ofVec pol.toVec) := by rwa [hpol_eq]
  have hmin_vec := hetnet_isOptimal_of_isLocalOptimal hp hg hr
    (hloc'.comp_continuousOn (fun _ hx ↦ hx) DiscreteHetPolicy.continuous_ofVec.continuousOn hr)
  intro q hq
  have hqS : q.toVec ∈ S := by
    change (DiscreteHetPolicy.ofVec q.toVec).IsPos ∧
      discreteHetSatisfiesCapacity p g (DiscreteHetPolicy.ofVec q.toVec)
    rwa [DiscreteHetPolicy.ofVec_toVec]
  have hle : discreteHetTotalCost p g (DiscreteHetPolicy.ofVec pol.toVec) ≤
      discreteHetTotalCost p g (DiscreteHetPolicy.ofVec q.toVec) := hmin_vec hqS
  rwa [DiscreteHetPolicy.ofVec_toVec, DiscreteHetPolicy.ofVec_toVec] at hle

end HetGP

/-! ### 2. Asymmetric `N = 2` Benchmark Joint-Satisfiability Witness (Section 4.1) -/

section BenchmarkWitness

/-- Asymmetric spatially varying demand field on `[0, 10]^2` with higher core density in
`x < 5` / `y < 5` and distinct east/west vs north/south on-board fluxes. -/
@[expose] noncomputable def asymmetricBenchmarkDemand : DemandField where
  bo _ xy := if xy.1 < 5 ∧ xy.2 < 5 then 200 else 80
  al _ xy := if xy.1 < 5 ∧ xy.2 < 5 then 180 else 70
  fl
    | .east, xy => if xy.2 < 5 then 1600 else 600
    | .west, xy => if xy.2 < 5 then 1400 else 500
    | .north, xy => if xy.1 < 5 then 1200 else 400
    | .south, xy => if xy.1 < 5 then 1000 else 350
  tr _ xy := if xy.1 < 5 ∧ xy.2 < 5 then 60 else 20

@[simp] theorem asymmetricBenchmarkDemand_bo (i : Direction) (xy : ℝ × ℝ) :
    asymmetricBenchmarkDemand.bo i xy = if xy.1 < 5 ∧ xy.2 < 5 then 200 else 80 := rfl

@[simp] theorem asymmetricBenchmarkDemand_al (i : Direction) (xy : ℝ × ℝ) :
    asymmetricBenchmarkDemand.al i xy = if xy.1 < 5 ∧ xy.2 < 5 then 180 else 70 := rfl

@[simp] theorem asymmetricBenchmarkDemand_fl_east (xy : ℝ × ℝ) :
    asymmetricBenchmarkDemand.fl .east xy = if xy.2 < 5 then 1600 else 600 := rfl

@[simp] theorem asymmetricBenchmarkDemand_fl_west (xy : ℝ × ℝ) :
    asymmetricBenchmarkDemand.fl .west xy = if xy.2 < 5 then 1400 else 500 := rfl

@[simp] theorem asymmetricBenchmarkDemand_fl_north (xy : ℝ × ℝ) :
    asymmetricBenchmarkDemand.fl .north xy = if xy.1 < 5 then 1200 else 400 := rfl

@[simp] theorem asymmetricBenchmarkDemand_fl_south (xy : ℝ × ℝ) :
    asymmetricBenchmarkDemand.fl .south xy = if xy.1 < 5 then 1000 else 350 := rfl

@[simp] theorem asymmetricBenchmarkDemand_tr (i : Direction) (xy : ℝ × ℝ) :
    asymmetricBenchmarkDemand.tr i xy = if xy.1 < 5 ∧ xy.2 < 5 then 60 else 20 := rfl

/-- Spatially asymmetric `N = 2` heterogeneous transit policy tailored to
`asymmetricBenchmarkDemand` on `[0, 10]^2` with `\Delta = 5` km. -/
@[expose] noncomputable def benchmarkDiscreteHetPolicy : DiscreteHetPolicy 2 where
  deltaEW := ![3, 2]
  deltaNS := ![5 / 2, 3 / 2]
  hEW := ![1 / 12, 1 / 8]
  hNS := ![1 / 10, 1 / 6]

@[simp] theorem benchmarkDiscreteHetPolicy_deltaEW :
    benchmarkDiscreteHetPolicy.deltaEW = ![3, 2] := rfl

@[simp] theorem benchmarkDiscreteHetPolicy_deltaNS :
    benchmarkDiscreteHetPolicy.deltaNS = ![5 / 2, 3 / 2] := rfl

@[simp] theorem benchmarkDiscreteHetPolicy_hEW :
    benchmarkDiscreteHetPolicy.hEW = ![1 / 12, 1 / 8] := rfl

@[simp] theorem benchmarkDiscreteHetPolicy_hNS :
    benchmarkDiscreteHetPolicy.hNS = ![1 / 10, 1 / 6] := rfl

/-- Concrete `N = 2` asymmetric benchmark joint-satisfiability witness on `paperBenchmarkParams 25`
(`|R| = 10` km, `\Delta = 5` km, `\mu = 25` $/hr, `C = 80` pas/veh). -/
theorem hetnet_benchmark_joint_satisfiability :
    let p := paperBenchmarkParams 25
    let g := DiscreteHetGrid.ofDemandField 2 5 asymmetricBenchmarkDemand
    let pol := benchmarkDiscreteHetPolicy
    p.IsPos ∧ (2 : ℝ) * g.cellWidth = p.sideLen ∧ g.IsNonneg ∧ pol.IsPos ∧
      pol.deltaEW 0 ≠ pol.deltaEW 1 ∧ pol.deltaNS 0 ≠ pol.deltaNS 1 ∧
      pol.qEW 0 ≠ pol.qEW 1 ∧ pol.qNS 0 ≠ pol.qNS 1 ∧
      discreteHetSatisfiesCapacity p g pol ∧ (hetnetGP p g).IsFeasible pol.toVec ∧
      0 < (hetnetGP p g).obj.eval pol.toVec ∧
      (hetnetGP p g).obj.eval pol.toVec = discreteHetTotalCost p g pol ∧
      (∀ u : {u : Fin 2 × Fin 2 // 0 < hetnetCapCoeff p g u},
        0 < ((hetnetGP p g).ineqCon u).eval pol.toVec ∧
        ((hetnetGP p g).ineqCon u).eval pol.toVec ≤ 1) ∧
      Convex ℝ (hetnetGP p g).logFeasibleSet := by
  intro p g pol
  have hp : p.IsPos := paperBenchmarkParams_25_isPos
  have hlen : (2 : ℝ) * g.cellWidth = p.sideLen := by
    simp only [g, DiscreteHetGrid.ofDemandField_cellWidth, p, paperBenchmarkParams_sideLen]
    norm_num
  have hlam : asymmetricBenchmarkDemand.IsNonnegOn ((2 : ℕ) * (5 : ℝ)) := by
    rw [DemandField.isNonnegOn_iff]; intro i x y _ _
    cases i <;> dsimp only [asymmetricBenchmarkDemand] <;> split_ifs <;> norm_num
  have hg : g.IsNonneg := DiscreteHetGrid.ofDemandField_isNonneg (by norm_num) hlam
  have hpol : pol.IsPos := by
    rw [DiscreteHetPolicy.isPos_iff]
    exact ⟨Fin.forall_fin_two.mpr ⟨by simp [pol, benchmarkDiscreteHetPolicy],
        by simp [pol, benchmarkDiscreteHetPolicy]⟩,
      Fin.forall_fin_two.mpr ⟨by simp [pol, benchmarkDiscreteHetPolicy],
        by simp [pol, benchmarkDiscreteHetPolicy]⟩,
      Fin.forall_fin_two.mpr ⟨by simp [pol, benchmarkDiscreteHetPolicy],
        by simp [pol, benchmarkDiscreteHetPolicy]⟩,
      Fin.forall_fin_two.mpr ⟨by simp [pol, benchmarkDiscreteHetPolicy],
        by simp [pol, benchmarkDiscreteHetPolicy]⟩⟩
  have hdEW_asym : pol.deltaEW 0 ≠ pol.deltaEW 1 := by simp [pol, benchmarkDiscreteHetPolicy]
  have hdNS_asym : pol.deltaNS 0 ≠ pol.deltaNS 1 := by simp [pol, benchmarkDiscreteHetPolicy]
  have hqEW0 : pol.qEW 0 = 36 := by
    rw [DiscreteHetPolicy.qEW_def]; simp [pol, benchmarkDiscreteHetPolicy]; norm_num
  have hqEW1 : pol.qEW 1 = 16 := by
    rw [DiscreteHetPolicy.qEW_def]; simp [pol, benchmarkDiscreteHetPolicy]; norm_num
  have hqNS0 : pol.qNS 0 = 25 := by
    rw [DiscreteHetPolicy.qNS_def]; simp [pol, benchmarkDiscreteHetPolicy]; norm_num
  have hqNS1 : pol.qNS 1 = 9 := by
    rw [DiscreteHetPolicy.qNS_def]; simp [pol, benchmarkDiscreteHetPolicy]; norm_num
  have hqEW_asym : pol.qEW 0 ≠ pol.qEW 1 := by rw [hqEW0, hqEW1]; norm_num
  have hqNS_asym : pol.qNS 0 ≠ pol.qNS 1 := by rw [hqNS0, hqNS1]; norm_num
  have hpeakEW0 : g.peakFlEW 0 = 1600 := by
    simp only [g, DiscreteHetGrid.ofDemandField_peakFlEW]
    refine le_antisymm (Finset.sup'_le ⟨0, Finset.mem_univ _⟩ _ fun n _ ↦ ?_)
      (le_trans (by simp [asymmetricBenchmarkDemand, cellCenter_def]; norm_num)
        (Finset.le_sup' (f := fun n ↦
          max (asymmetricBenchmarkDemand.fl .east (cellCenter 2 5 n, cellCenter 2 5 0))
            (asymmetricBenchmarkDemand.fl .west (cellCenter 2 5 n, cellCenter 2 5 0)))
          (Finset.mem_univ (0 : Fin 2))))
    fin_cases n <;> simp [asymmetricBenchmarkDemand, cellCenter_def] <;> norm_num
  have hpeakEW1 : g.peakFlEW 1 = 600 := by
    simp only [g, DiscreteHetGrid.ofDemandField_peakFlEW]
    refine le_antisymm (Finset.sup'_le ⟨1, Finset.mem_univ _⟩ _ fun n _ ↦ ?_)
      (le_trans (by simp [asymmetricBenchmarkDemand, cellCenter_def]; norm_num)
        (Finset.le_sup' (f := fun n ↦
          max (asymmetricBenchmarkDemand.fl .east (cellCenter 2 5 n, cellCenter 2 5 1))
            (asymmetricBenchmarkDemand.fl .west (cellCenter 2 5 n, cellCenter 2 5 1)))
          (Finset.mem_univ (0 : Fin 2))))
    fin_cases n <;> simp [asymmetricBenchmarkDemand, cellCenter_def] <;> norm_num
  have hpeakNS0 : g.peakFlNS 0 = 1200 := by
    simp only [g, DiscreteHetGrid.ofDemandField_peakFlNS]
    refine le_antisymm (Finset.sup'_le ⟨0, Finset.mem_univ _⟩ _ fun n' _ ↦ ?_)
      (le_trans (by simp [asymmetricBenchmarkDemand, cellCenter_def]; norm_num)
        (Finset.le_sup' (f := fun n' ↦
          max (asymmetricBenchmarkDemand.fl .north (cellCenter 2 5 0, cellCenter 2 5 n'))
            (asymmetricBenchmarkDemand.fl .south (cellCenter 2 5 0, cellCenter 2 5 n')))
          (Finset.mem_univ (0 : Fin 2))))
    fin_cases n' <;> simp [asymmetricBenchmarkDemand, cellCenter_def] <;> norm_num
  have hpeakNS1 : g.peakFlNS 1 = 400 := by
    simp only [g, DiscreteHetGrid.ofDemandField_peakFlNS]
    refine le_antisymm (Finset.sup'_le ⟨1, Finset.mem_univ _⟩ _ fun n' _ ↦ ?_)
      (le_trans (by simp [asymmetricBenchmarkDemand, cellCenter_def]; norm_num)
        (Finset.le_sup' (f := fun n' ↦
          max (asymmetricBenchmarkDemand.fl .north (cellCenter 2 5 1, cellCenter 2 5 n'))
            (asymmetricBenchmarkDemand.fl .south (cellCenter 2 5 1, cellCenter 2 5 n')))
          (Finset.mem_univ (0 : Fin 2))))
    fin_cases n' <;> simp [asymmetricBenchmarkDemand, cellCenter_def] <;> norm_num
  have hcap : discreteHetSatisfiesCapacity p g pol := by
    rw [discreteHetSatisfiesCapacity_iff]
    exact ⟨Fin.forall_fin_two.mpr ⟨by rw [hpeakEW0, hqEW0]; simp [p]; norm_num,
        by rw [hpeakEW1, hqEW1]; simp [p]; norm_num⟩,
      Fin.forall_fin_two.mpr ⟨by rw [hpeakNS0, hqNS0]; simp [p]; norm_num,
        by rw [hpeakNS1, hqNS1]; simp [p]; norm_num⟩⟩
  have hfeas : (hetnetGP p g).IsFeasible pol.toVec :=
    (hetnetGP_isFeasible_iff hp hg).mpr ⟨hpol, hcap⟩
  have heval_eq : (hetnetGP p g).obj.eval pol.toVec = discreteHetTotalCost p g pol :=
    hetnetGP_obj_eval hp hg hpol
  have hcost_pos : 0 < discreteHetTotalCost p g pol := by
    have hag : 0 < discreteHetAgencyCost p g pol := by
      simp only [discreteHetAgencyCost_def, DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def,
        Fin.sum_univ_two, p, g, pol, paperBenchmarkParams_unitLineCost,
        paperBenchmarkParams_unitStopCost, paperBenchmarkParams_unitVehDistCost,
        paperBenchmarkParams_unitVehTimeCost, paperBenchmarkParams_cruiseSpeed,
        paperBenchmarkParams_stopDelay, DiscreteHetGrid.ofDemandField_cellWidth,
        benchmarkDiscreteHetPolicy_deltaEW, benchmarkDiscreteHetPolicy_deltaNS,
        benchmarkDiscreteHetPolicy_hEW, benchmarkDiscreteHetPolicy_hNS,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [discreteHetTotalCost_def]
    exact add_pos_of_pos_of_nonneg (div_pos hag hp.vot_pos)
      (discreteHetPassengerCost_nonneg hp hg hpol)
  have hobj_eval_pos : 0 < (hetnetGP p g).obj.eval pol.toVec := by rwa [heval_eq]
  have hineq_all : ∀ u : {u : Fin 2 × Fin 2 // 0 < hetnetCapCoeff p g u},
      0 < ((hetnetGP p g).ineqCon u).eval pol.toVec ∧
      ((hetnetGP p g).ineqCon u).eval pol.toVec ≤ 1 := by
    rintro ⟨⟨i, k⟩, hu⟩
    refine ⟨?_, hfeas.2.2 ⟨(i, k), hu⟩⟩
    rcases i with ⟨_ | _ | i, hi⟩
    · rcases k with ⟨_ | _ | k, hk⟩
      · change 0 < ((hetnetGP p g).ineqCon ⟨(0, 0), hu⟩).eval pol.toVec
        rw [hetnetGP_ineq_zero_eval hpol 0 hu, hpeakEW0, hqEW0]; simp [p]
      · change 0 < ((hetnetGP p g).ineqCon ⟨(0, 1), hu⟩).eval pol.toVec
        rw [hetnetGP_ineq_zero_eval hpol 1 hu, hpeakEW1, hqEW1]; simp [p]
      · omega
    · rcases k with ⟨_ | _ | k, hk⟩
      · change 0 < ((hetnetGP p g).ineqCon ⟨(1, 0), hu⟩).eval pol.toVec
        rw [hetnetGP_ineq_one_eval hpol 0 hu, hpeakNS0, hqNS0]; simp [p]
      · change 0 < ((hetnetGP p g).ineqCon ⟨(1, 1), hu⟩).eval pol.toVec
        rw [hetnetGP_ineq_one_eval hpol 1 hu, hpeakNS1, hqNS1]; simp [p]
      · omega
    · omega
  exact ⟨hp, hlen, hg, hpol, hdEW_asym, hdNS_asym, hqEW_asym, hqNS_asym, hcap, hfeas,
    hobj_eval_pos, heval_eq, hineq_all, hetnetGP_convex_logFeasibleSet p g⟩

end BenchmarkWitness

end TransitNetwork

end Papers.arxiv_2603_16710
