module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Nam T. Nguyen, Truong X.
   Nghiem, "Structure- and Stability-Preserving Learning of Port-Hamiltonian Systems",
   arXiv:2604.13297 (v1), https://arxiv.org/abs/2604.13297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13297.LocalStability
public import Papers.arxiv_2604_13297.NeuralHamiltonian
public import Papers.arxiv_2604_13297.ROABound

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Stability Preservation and Region of Attraction Analysis for Learned Port-Hamiltonian Systems

Formalization of Section IV (`4-Analysis.tex`) of `arXiv:2604.13297v1`:

1. **Smooth neural network (`4-Analysis.tex:38-40`)**: $L$-layer `SmoothMLP`, `IsC1`, and
   `HasPositiveOutput`, proving `SmoothMLP.contDiff_evalScalar` and `SmoothMLP.evalScalar_pos`.
2. **Threshold $\beta(\Delta\mathbf{x})$ and region $\mathcal{R}$ (Eq. (18),
   `4-Analysis.tex:43-48`)**: `supNorm` norm bounds, `roaBeta` positivity (`roaBeta_pos`),
   divergence (`tendsto_roaBeta_atTop`), and
   $\mathbf{x}_{\mathrm{eq}} \in \mathrm{int}(\mathcal{R})$
   (`exists_closedBall_subset_roaRegion`, `mem_interior_roaRegion`).
3. **Unique critical point on $\mathcal{R}$ (`4-Analysis.tex:76-86`)**: strict gradient bound and
   $\nabla_{\mathbf{x}} \hat{H}(\mathbf{x}) = \mathbf{0} \iff \mathbf{x} = \mathbf{x}_{\mathrm{eq}}$
   (`gradient_neuralHamiltonian_ne_zero_of_mem_roaRegion`,
   `gradient_neuralHamiltonian_eq_zero_iff_on_roaRegion`).
4. **Theorem 3 (`4-Analysis.tex:7-24`)**: Lyapunov and local asymptotic
   stability for single-equilibrium neural Hamiltonians under `ContinuousAt S.R x_eq`, plus the
   continuity counterexample (`not_isAsymptoticallyStable_neuralHamiltonian_of_discontinuous_R`).
5. **Proposition 4 (`4-Analysis.tex:28-35`)**: Lyapunov and local asymptotic stability for
   multiple equilibria with disjoint active balls $\Omega_{b_i}$.
6. **Proposition 5 (`4-Analysis.tex:69-88`)**: sublevel sets `roaSublevelSet`,
   openness and strict containment `roaRegion_subset_ball` / `isOpen_roaRegion`, nonexistence of
   a greatest closed sublevel set inside $\mathcal{R}$ (`not_exists_greatest_roaSublevelSet`),
   maximal sublevel union `roaMaxSublevelSet`, existence of nontrivial sublevel sets inside
   $\mathcal{R}$ (`exists_pos_roaSublevelSet_subset_roaRegion`), forward invariance and convergence
   along `IsAutonomousTrajectoryOn` on $[t_0, \infty)$ under region-wide $R \succ 0$ and
   continuity (`mem_roaSublevelSet_of_autonomousTrajectory`,
   `tendsto_autonomousTrajectory_of_mem_roaSublevelSet`,
   `tendsto_autonomousTrajectory_of_mem_roaSublevelSet_of_subset`,
   `mem_roaMaxSublevelSet_of_autonomousTrajectory`,
   `tendsto_autonomousTrajectory_of_mem_roaMaxSublevelSet`), asymptotic stability recovery
   (`isAsymptoticallyStable_of_roaSublevelSet_posDef`), counterexample without region-wide
   $R \succ 0$ (`not_propROA_without_posDef_on_roaSublevelSet`,
   `not_propROA_maxSublevelSet_without_posDef`), and the Toda witness
   (`propROA_exampleLearnedTodaPHS_witness`).

## Main declarations

- `SmoothMLP`, `SmoothMLP.eval`, `SmoothMLP.evalScalar`, `SmoothMLP.IsC1`,
  `SmoothMLP.HasPositiveOutput`, `SmoothMLP.contDiff_evalScalar`, `SmoothMLP.evalScalar_pos`.
- `supNorm`, `roaBeta`, `roaRegion`, `tendsto_roaBeta_atTop`, `exists_closedBall_subset_roaRegion`,
  `mem_interior_roaRegion`, `roaRegion_subset_ball`, `isOpen_roaRegion`,
  `gradient_neuralHamiltonian_eq_zero_iff_on_roaRegion`.
- `isLyapunovStable_of_neuralHamiltonian`, `isAsymptoticallyStable_of_neuralHamiltonian_of_posDef`,
  `isLyapunovStable_learnedPHS_neuralHamiltonian`,
  `isAsymptoticallyStable_learnedPHS_neuralHamiltonian`,
  `not_isAsymptoticallyStable_neuralHamiltonian_of_discontinuous_R`.
- `isLyapunovStable_of_multiNeuralHamiltonian`,
  `isAsymptoticallyStable_of_multiNeuralHamiltonian_of_posDef`,
  `isLyapunovStable_learnedPHS_multiNeuralHamiltonian`,
  `isAsymptoticallyStable_learnedPHS_multiNeuralHamiltonian`.
- `roaSublevelSet`, `not_exists_greatest_roaSublevelSet`, `roaMaxSublevelSet`,
  `exists_pos_roaSublevelSet_subset_roaRegion`, `unique_gradient_eq_zero_on_roaSublevelSet`,
  `mem_roaSublevelSet_of_autonomousTrajectory`,
  `tendsto_autonomousTrajectory_of_mem_roaSublevelSet`,
  `tendsto_autonomousTrajectory_of_mem_roaSublevelSet_of_subset`,
  `mem_roaMaxSublevelSet_of_autonomousTrajectory`,
  `tendsto_autonomousTrajectory_of_mem_roaMaxSublevelSet`,
  `isAsymptoticallyStable_of_roaSublevelSet_posDef`,
  `not_propROA_without_posDef_on_roaSublevelSet`, `not_propROA_maxSublevelSet_without_posDef`,
  `exampleSmoothMLP`, `exampleLearnedTodaPHS`,
  `isAsymptoticallyStable_exampleLearnedTodaPHS`, `propROA_exampleLearnedTodaPHS_witness`.

## Source correspondence

In `4-Analysis.tex` (`arXiv:2604.13297v1`):
- Theorem 3 (`4-Analysis.tex:7-24`): `isLyapunovStable_of_neuralHamiltonian`,
  `isAsymptoticallyStable_of_neuralHamiltonian_of_posDef`,
  `isLyapunovStable_learnedPHS_neuralHamiltonian`,
  `isAsymptoticallyStable_learnedPHS_neuralHamiltonian`,
  `not_isAsymptoticallyStable_neuralHamiltonian_of_discontinuous_R`.
- Proposition 4 (`4-Analysis.tex:28-35`): `isLyapunovStable_of_multiNeuralHamiltonian`,
  `isAsymptoticallyStable_of_multiNeuralHamiltonian_of_posDef`,
  `isLyapunovStable_learnedPHS_multiNeuralHamiltonian`,
  `isAsymptoticallyStable_learnedPHS_multiNeuralHamiltonian`.
- Network (`4-Analysis.tex:38-40`): `SmoothMLP`, `SmoothMLP.evalScalar`,
  `SmoothMLP.contDiff_evalScalar`, `SmoothMLP.evalScalar_pos`, `exampleSmoothMLP`.
- Equation (18) (`4-Analysis.tex:43-48`): `supNorm`, `roaBeta`, `roaRegion`,
  `tendsto_roaBeta_atTop`, `exists_closedBall_subset_roaRegion`, `mem_interior_roaRegion`,
  `roaRegion_subset_ball`, `isOpen_roaRegion`,
  `gradient_neuralHamiltonian_eq_zero_iff_on_roaRegion`.
- Proposition 5 (`4-Analysis.tex:69-88`): `roaSublevelSet`, `not_exists_greatest_roaSublevelSet`,
  `roaMaxSublevelSet`, `exists_pos_roaSublevelSet_subset_roaRegion`,
  `unique_gradient_eq_zero_on_roaSublevelSet`, `mem_roaSublevelSet_of_autonomousTrajectory`,
  `tendsto_autonomousTrajectory_of_mem_roaSublevelSet`,
  `tendsto_autonomousTrajectory_of_mem_roaSublevelSet_of_subset`,
  `mem_roaMaxSublevelSet_of_autonomousTrajectory`,
  `tendsto_autonomousTrajectory_of_mem_roaMaxSublevelSet`,
  `isAsymptoticallyStable_of_roaSublevelSet_posDef`,
  `not_propROA_without_posDef_on_roaSublevelSet`, `not_propROA_maxSublevelSet_without_posDef`,
  `propROA_exampleLearnedTodaPHS_witness`.
-/

public section

namespace Papers.arxiv_2604_13297

open Matrix Filter Topology Set
open scoped RealInnerProductSpace Gradient

noncomputable section

/-! ### 4. Theorem 3: Stability Preservation for a Single Equilibrium -/

section Theorem3SingleEquilibrium

variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]

/-- For $b > 0$, $\delta > 0$, and $\mathbf{NN}_H(\mathbf{x}) > 0$, $\mathbf{x}_{\mathrm{eq}}$ is a
strict local minimum of the proposed neural Hamiltonian $\hat{H}$ (`4-Analysis.tex`, lines 18--22).
-/
theorem isStrictLocalMin_neuralHamiltonian {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ}
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) {x_eq : EuclideanSpace ℝ n}
    (hnnH_pos : ∀ x, 0 < nnH x) :
    IsStrictLocalMin (neuralHamiltonian nnH d b δ x_eq) x_eq := by
  refine ⟨b, hb, fun x hx ↦ ?_⟩
  rw [neuralHamiltonian_eq_zero_at_eq nnH d b hδ.le x_eq]
  exact neuralHamiltonian_pos_of_ne hnnH_pos d hb hδ hx.2

/-- When $\mathbf{NN}_H$ is $C^1$ and strictly positive, there exists a punctured closed ball
$\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon) \setminus \{\mathbf{x}_{\mathrm{eq}}\}$ on which
$\nabla_{\mathbf{x}} \hat{H}(\mathbf{x}) \neq \mathbf{0}$. -/
theorem exists_puncturedBall_gradient_neuralHamiltonian_ne_zero
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    {x_eq : EuclideanSpace ℝ n} (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x) :
    ∃ ε > 0, ∀ x ∈ Metric.closedBall x_eq ε \ {x_eq},
      ∇ (neuralHamiltonian nnH d b δ x_eq) x ≠ 0 := by
  have hcomp : IsCompact (Metric.closedBall x_eq b) := isCompact_closedBall x_eq b
  have hne : (Metric.closedBall x_eq b).Nonempty := ⟨x_eq, Metric.mem_closedBall_self hb.le⟩
  obtain ⟨x₀, _, hx₀_min⟩ := hcomp.exists_isMinOn hne hnnH_diff.continuous.continuousOn
  let c_L : ℝ := nnH x₀
  have hc_pos : 0 < c_L := hnnH_pos x₀
  obtain ⟨ε₁, hε₁_pos, _, hsub⟩ :=
    exists_closedBall_subset_roaRegion hnnH_diff hc_pos hd hb hδ x_eq
  let ε : ℝ := min ε₁ (b / 2)
  refine ⟨ε, lt_min hε₁_pos (half_pos hb), fun x hx ↦ ?_⟩
  have hx_roa : x ∈ roaRegion nnH c_L d b δ x_eq :=
    hsub (Metric.closedBall_subset_closedBall (min_le_left ε₁ (b / 2)) hx.1)
  have hx_lt : ‖x - x_eq‖ < b := by
    have hle : ‖x - x_eq‖ ≤ b / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall (min_le_right ε₁ (b / 2)) hx.1
    exact lt_of_le_of_lt hle (half_lt_self hb)
  exact gradient_neuralHamiltonian_ne_zero_of_mem_roaRegion hd hb hδ
    (hnnH_diff.differentiable one_ne_zero) (fun y hy ↦ hx₀_min hy) hx_roa hx_lt hx.2

/-- Theorem 3, Part 1 (`4-Analysis.tex`, lines 7--10):
Any port-Hamiltonian system equipped with the proposed neural Hamiltonian $\hat{H}$ (Equation (6))
has a Lyapunov-stable equilibrium at $\mathbf{x}_{\mathrm{eq}}$. -/
theorem isLyapunovStable_of_neuralHamiltonian (S : PortHamiltonianSystem n m)
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} {b δ : ℝ} {x_eq : EuclideanSpace ℝ n}
    (hd : 1 ≤ d) (hb : 0 < b) (hδ : 0 < δ)
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    (hSH : S.H = neuralHamiltonian nnH d b δ x_eq) :
    S.IsLyapunovStable x_eq := by
  refine S.isLyapunovStable_of_isStrictLocalMin ?_ ?_
  · rw [hSH]
    exact (contDiff_neuralHamiltonian hd hb hδ x_eq hnnH_diff).differentiable one_ne_zero
  · rw [hSH]
    exact isStrictLocalMin_neuralHamiltonian hb hδ hnnH_pos

/-- Theorem 3, Part 2 (`4-Analysis.tex`, lines 11--12):
Under the tacit regularity assumption `ContinuousAt S.R x_eq` (consistent with `7-Appendix.tex:57`,
where $R(\mathbf{x}) \succ 0$ is propagated to a neighborhood of $\mathbf{x}_{\mathrm{eq}}$), if
$R(\mathbf{x}_{\mathrm{eq}}) \succ 0$, then $\mathbf{x}_{\mathrm{eq}}$ is a locally asymptotically
stable equilibrium. -/
theorem isAsymptoticallyStable_of_neuralHamiltonian_of_posDef (S : PortHamiltonianSystem n m)
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} {b δ : ℝ} {x_eq : EuclideanSpace ℝ n}
    (hd : 1 ≤ d) (hb : 0 < b) (hδ : 0 < δ)
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    (hSH : S.H = neuralHamiltonian nnH d b δ x_eq)
    (hR_cont : ContinuousAt S.R x_eq) (hR_pos : (S.R x_eq).PosDef) :
    S.IsAsymptoticallyStable x_eq := by
  refine S.isAsymptoticallyStable_of_isStrictLocalMin_of_posDef ?_ ?_ ?_ hR_cont hR_pos
  · rw [hSH]
    exact contDiff_neuralHamiltonian hd hb hδ x_eq hnnH_diff
  · rw [hSH]
    exact isStrictLocalMin_neuralHamiltonian hb hδ hnnH_pos
  · rw [hSH]
    exact exists_puncturedBall_gradient_neuralHamiltonian_ne_zero hd hb hδ hnnH_diff hnnH_pos

/-- Specialization of Theorem 3 (Lyapunov stability) to the learned PHS model `learnedPHS`
(Equation (13)). -/
theorem isLyapunovStable_learnedPHS_neuralHamiltonian
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} {b δ : ℝ} {x_eq : EuclideanSpace ℝ n}
    (hd : 1 ≤ d) (hb : 0 < b) (hδ : 0 < δ)
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    (T_J : EuclideanSpace ℝ n → Matrix n n ℝ)
    (T_R : EuclideanSpace ℝ n → Matrix n k ℝ)
    (G_hat : EuclideanSpace ℝ n → Matrix n m ℝ) :
    (learnedPHS (neuralHamiltonian nnH d b δ x_eq)
      (neuralHamiltonian_nonneg (fun x ↦ (hnnH_pos x).le) d hb hδ x_eq)
      T_J T_R G_hat).IsLyapunovStable x_eq :=
  isLyapunovStable_of_neuralHamiltonian _ hd hb hδ hnnH_diff hnnH_pos rfl

/-- Specialization of Theorem 3 (asymptotic stability) to the learned PHS model `learnedPHS`
(Equation (13)), under the tacit regularity assumption that $R = T_R T_R^\top$
is continuous at $\mathbf{x}_{\mathrm{eq}}$ (`7-Appendix.tex:57`). -/
theorem isAsymptoticallyStable_learnedPHS_neuralHamiltonian
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} {b δ : ℝ} {x_eq : EuclideanSpace ℝ n}
    (hd : 1 ≤ d) (hb : 0 < b) (hδ : 0 < δ)
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    (T_J : EuclideanSpace ℝ n → Matrix n n ℝ)
    (T_R : EuclideanSpace ℝ n → Matrix n k ℝ)
    (G_hat : EuclideanSpace ℝ n → Matrix n m ℝ)
    (hR_cont : ContinuousAt (fun x ↦ dissipativeParam (T_R x)) x_eq)
    (hR_pos : (dissipativeParam (T_R x_eq)).PosDef) :
    (learnedPHS (neuralHamiltonian nnH d b δ x_eq)
      (neuralHamiltonian_nonneg (fun x ↦ (hnnH_pos x).le) d hb hδ x_eq)
      T_J T_R G_hat).IsAsymptoticallyStable x_eq :=
  isAsymptoticallyStable_of_neuralHamiltonian_of_posDef _ hd hb hδ hnnH_diff hnnH_pos rfl
    hR_cont hR_pos

/-- Counterexample showing that Theorem 3, Part 2 (`neuralHamiltonian`) fails without the tacit
continuity assumption `ContinuousAt S.R x_eq` (`7-Appendix.tex:57`): on `Fin 1` with `nnH ≡ 1`,
`T_J = 0`, and `T_R x = if x = 0 then 1 else 0`, all structural hypotheses of Theorem 3 hold and
`S.R 0 = 1 ≻ 0`, yet stationary trajectories `t ↦ x₀ ≠ 0` prevent local asymptotic stability at
`0`. -/
theorem not_isAsymptoticallyStable_neuralHamiltonian_of_discontinuous_R :
    ∃ (S : PortHamiltonianSystem (Fin 1) (Fin 1))
      (nnH : EuclideanSpace ℝ (Fin 1) → ℝ) (d : ℕ) (b δ : ℝ)
      (x_eq : EuclideanSpace ℝ (Fin 1))
      (T_J T_R G_hat : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
      1 ≤ d ∧ 0 < b ∧ 0 < δ ∧ ContDiff ℝ 1 nnH ∧ (∀ x, 0 < nnH x) ∧
      S.H = neuralHamiltonian nnH d b δ x_eq ∧ S.J = (fun x ↦ skewSymmetricParam (T_J x)) ∧
      S.R = (fun x ↦ dissipativeParam (T_R x)) ∧ S.G = G_hat ∧
      (S.R x_eq).PosDef ∧ ¬ S.IsAsymptoticallyStable x_eq := by
  classical
  let nnH : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let T_J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let T_R : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦ if x = 0 then 1 else 0
  let G_hat : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let S := learnedPHS (neuralHamiltonian nnH 2 1 1 0)
    (neuralHamiltonian_nonneg (fun _ ↦ zero_le_one) 2 one_pos one_pos 0) T_J T_R G_hat
  refine ⟨S, nnH, 2, 1, 1, 0, T_J, T_R, G_hat, by decide, one_pos, one_pos,
    contDiff_const, fun _ ↦ zero_lt_one, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [S, learnedPHS_R, T_R, ↓reduceIte]
    exact posDef_dissipativeParam_of_vecMul_injective fun u v h ↦ by simpa using h
  · intro hstab
    obtain ⟨_, δ₀, hδ₀, hattr⟩ := (S.isAsymptoticallyStable_iff 0).mp hstab
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ δ₀ / 2)
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
      have hv : x₀ 0 = 0 := by simp [h]
      simp [x₀] at hv; linarith
    have hx₀_norm : ‖x₀ - 0‖ = δ₀ / 2 := by
      rw [sub_zero, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Real.norm_eq_abs, sq_abs, Finset.sum_singleton]
      exact Real.sqrt_sq (half_pos hδ₀).le
    have hJ0 : S.J x₀ = 0 := by rw [learnedPHS_J, skewSymmetricParam_def]; simp [T_J]
    have hR0 : S.R x₀ = 0 := by rw [learnedPHS_R, dissipativeParam_def]; simp [T_R, hx₀_ne]
    have hfield : S.autonomousField x₀ = 0 := by
      ext i; simp [PortHamiltonianSystem.ofLp_autonomousField, hJ0, hR0]
    have hx_traj : S.IsAutonomousTrajectoryOn (fun _ ↦ x₀) (Set.Ici 0) := fun t _ ↦
      hfield ▸ hasDerivWithinAt_const t (Set.Ici 0) x₀
    have hzero : ‖x₀ - 0‖ = 0 :=
      tendsto_nhds_unique tendsto_const_nhds (hattr 0 (fun _ ↦ x₀) hx_traj (by linarith))
    linarith

end Theorem3SingleEquilibrium

/-! ### 5. Proposition 4: Stability Preservation for Multiple Equilibria -/

section Proposition4MultipleEquilibria

variable {n m k ι : Type*} [Fintype n] [Fintype m] [Fintype k] [Fintype ι]

/-- Under pairwise disjoint active balls $\Omega_{b_i} = \mathcal{B}(\mathbf{x}_{\mathrm{eq}}^{(i)},
b_i)$ and $\mathbf{NN}_H(\mathbf{x}) > 0$, each equilibrium $\mathbf{x}_{\mathrm{eq}}^{(i)}$ is a
strict local minimum of the multi-equilibrium neural Hamiltonian $\hat{H}_{\mathrm{mul}}$
(Equation (15), `4-Analysis.tex`, lines 33--35). -/
theorem isStrictLocalMin_multiNeuralHamiltonian {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ}
    {δ : ℝ} {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) (hδ : 0 < δ)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    (hnnH_pos : ∀ x, 0 < nnH x) (i : ι) :
    IsStrictLocalMin (multiNeuralHamiltonian nnH d δ x_eq b) (x_eq i) := by
  refine ⟨b i, hb i, fun x hx ↦ ?_⟩
  rw [multiNeuralHamiltonian_at_eq nnH d hδ hb hdisj i]
  exact multiNeuralHamiltonian_pos_on_punctured_closedBall hnnH_pos d hδ hb hdisj hx

/-- Near each equilibrium $\mathbf{x}_{\mathrm{eq}}^{(i)}$, the multi-equilibrium neural Hamiltonian
$\hat{H}_{\mathrm{mul}}$ has no critical points in a punctured closed ball
$\mathcal{B}(\mathbf{x}_{\mathrm{eq}}^{(i)}, \varepsilon) \setminus
\{\mathbf{x}_{\mathrm{eq}}^{(i)}\}$. -/
theorem exists_puncturedBall_gradient_multiNeuralHamiltonian_ne_zero
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ} (hb : ∀ i, 0 < b i) (hδ : 0 < δ)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x) (i : ι) :
    ∃ ε > 0, ∀ x ∈ Metric.closedBall (x_eq i) ε \ {x_eq i},
      ∇ (multiNeuralHamiltonian nnH d δ x_eq b) x ≠ 0 := by
  obtain ⟨ε₁, hε₁_pos, hgrad_single⟩ :=
    exists_puncturedBall_gradient_neuralHamiltonian_ne_zero (x_eq := x_eq i)
      hd (hb i) hδ hnnH_diff hnnH_pos
  let ε : ℝ := min ε₁ (b i)
  refine ⟨ε, lt_min hε₁_pos (hb i), fun x hx ↦ ?_⟩
  have hx_bi : x ∈ Metric.closedBall (x_eq i) (b i) :=
    Metric.closedBall_subset_closedBall (min_le_right ε₁ (b i)) hx.1
  have hx_ε₁ : x ∈ Metric.closedBall (x_eq i) ε₁ \ {x_eq i} :=
    ⟨Metric.closedBall_subset_closedBall (min_le_left ε₁ (b i)) hx.1, hx.2⟩
  have hdiff_x : DifferentiableAt ℝ nnH x := (hnnH_diff.differentiable one_ne_zero) x
  have hgrad_eq :
      ∇ (multiNeuralHamiltonian nnH d δ x_eq b) x =
        ∇ (neuralHamiltonian nnH d (b i) δ (x_eq i)) x := by
    rw [gradient_multiNeuralHamiltonian_eq_on_closedBall hd hδ hb hdisj hdiff_x hx_bi,
      gradient_neuralHamiltonian hd (hb i) hδ (x_eq i) hdiff_x]
  rw [hgrad_eq]
  exact hgrad_single x hx_ε₁

/-- Proposition 4, Part 1 (`4-Analysis.tex`, lines 28--30):
With the multi-equilibrium neural Hamiltonian $\hat{H}_{\mathrm{mul}}$ (Equation (15)) over pairwise
disjoint active balls $\Omega_{b_i}$, every prescribed equilibrium $\mathbf{x}_{\mathrm{eq}}^{(i)}$
is Lyapunov-stable. -/
theorem isLyapunovStable_of_multiNeuralHamiltonian (S : PortHamiltonianSystem n m)
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} {δ : ℝ}
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ}
    (hd : 1 ≤ d) (hb : ∀ i, 0 < b i) (hδ : 0 < δ)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    (hSH : S.H = multiNeuralHamiltonian nnH d δ x_eq b) (i : ι) :
    S.IsLyapunovStable (x_eq i) := by
  refine S.isLyapunovStable_of_isStrictLocalMin ?_ ?_
  · rw [hSH]
    exact (contDiff_multiNeuralHamiltonian hd hδ x_eq hb hnnH_diff).differentiable one_ne_zero
  · rw [hSH]
    exact isStrictLocalMin_multiNeuralHamiltonian hb hδ hdisj hnnH_pos i

/-- Proposition 4, Part 2 (`4-Analysis.tex`, lines 31--32):
Under the tacit regularity assumption `ContinuousAt S.R (x_eq i)` (consistent with
`7-Appendix.tex:57`, where $R(\mathbf{x}) \succ 0$ is propagated to a neighborhood of
$\mathbf{x}_{\mathrm{eq}}^{(i)}$), if $R(\mathbf{x}_{\mathrm{eq}}^{(i)}) \succ 0$, then
$\mathbf{x}_{\mathrm{eq}}^{(i)}$ is locally asymptotically stable. -/
theorem isAsymptoticallyStable_of_multiNeuralHamiltonian_of_posDef
    (S : PortHamiltonianSystem n m) {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} {δ : ℝ}
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ}
    (hd : 1 ≤ d) (hb : ∀ i, 0 < b i) (hδ : 0 < δ)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    (hSH : S.H = multiNeuralHamiltonian nnH d δ x_eq b) (i : ι)
    (hR_cont : ContinuousAt S.R (x_eq i)) (hR_pos : (S.R (x_eq i)).PosDef) :
    S.IsAsymptoticallyStable (x_eq i) := by
  refine S.isAsymptoticallyStable_of_isStrictLocalMin_of_posDef ?_ ?_ ?_ hR_cont hR_pos
  · rw [hSH]
    exact contDiff_multiNeuralHamiltonian hd hδ x_eq hb hnnH_diff
  · rw [hSH]
    exact isStrictLocalMin_multiNeuralHamiltonian hb hδ hdisj hnnH_pos i
  · rw [hSH]
    exact exists_puncturedBall_gradient_multiNeuralHamiltonian_ne_zero hd hb hδ hdisj hnnH_diff
      hnnH_pos i

/-- Specialization of Proposition 4 (Lyapunov stability) to `learnedPHS` (Equation (13)). -/
theorem isLyapunovStable_learnedPHS_multiNeuralHamiltonian
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} {δ : ℝ}
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ}
    (hd : 1 ≤ d) (hb : ∀ i, 0 < b i) (hδ : 0 < δ)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    (T_J : EuclideanSpace ℝ n → Matrix n n ℝ)
    (T_R : EuclideanSpace ℝ n → Matrix n k ℝ)
    (G_hat : EuclideanSpace ℝ n → Matrix n m ℝ) (i : ι) :
    (learnedPHS (multiNeuralHamiltonian nnH d δ x_eq b)
      (multiNeuralHamiltonian_nonneg (fun x ↦ (hnnH_pos x).le) d hδ hb hdisj)
      T_J T_R G_hat).IsLyapunovStable (x_eq i) :=
  isLyapunovStable_of_multiNeuralHamiltonian _ hd hb hδ hdisj hnnH_diff hnnH_pos rfl i

/-- Specialization of Proposition 4 (asymptotic stability) to `learnedPHS` (Equation (13)), under
the tacit continuity assumption `ContinuousAt (fun x ↦ dissipativeParam (T_R x)) (x_eq i)`
(`7-Appendix.tex:57`). -/
theorem isAsymptoticallyStable_learnedPHS_multiNeuralHamiltonian
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} {δ : ℝ}
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ}
    (hd : 1 ≤ d) (hb : ∀ i, 0 < b i) (hδ : 0 < δ)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    (T_J : EuclideanSpace ℝ n → Matrix n n ℝ)
    (T_R : EuclideanSpace ℝ n → Matrix n k ℝ)
    (G_hat : EuclideanSpace ℝ n → Matrix n m ℝ) (i : ι)
    (hR_cont : ContinuousAt (fun x ↦ dissipativeParam (T_R x)) (x_eq i))
    (hR_pos : (dissipativeParam (T_R (x_eq i))).PosDef) :
    (learnedPHS (multiNeuralHamiltonian nnH d δ x_eq b)
      (multiNeuralHamiltonian_nonneg (fun x ↦ (hnnH_pos x).le) d hδ hb hdisj)
      T_J T_R G_hat).IsAsymptoticallyStable (x_eq i) :=
  isAsymptoticallyStable_of_multiNeuralHamiltonian_of_posDef _ hd hb hδ hdisj hnnH_diff hnnH_pos
    rfl i hR_cont hR_pos

end Proposition4MultipleEquilibria

/-! ### 6. Proposition 5: Region of Attraction Sublevel Set $\mathcal{H}_{\mathcal{R}}$ -/

section Proposition5ROA

variable {n m : Type*} [Fintype n] [Fintype m]

/-- A sublevel set
$\mathcal{H}_{\mathcal{R}}(c) = \{\mathbf{x} \in \Omega_b \mid \hat{H}(\mathbf{x}) \le c\}$ of the
proposed neural Hamiltonian inside the active ball $\Omega_b = \mathcal{B}(\mathbf{x}_{\mathrm{eq}},
b)$ (`4-Analysis.tex`, lines 67--88). -/
@[expose]
def roaSublevelSet (nnH : EuclideanSpace ℝ n → ℝ) (d : ℕ) (b δ : ℝ)
    (x_eq : EuclideanSpace ℝ n) (c : ℝ) : Set (EuclideanSpace ℝ n) :=
  {x ∈ Metric.closedBall x_eq b | neuralHamiltonian nnH d b δ x_eq x ≤ c}

theorem roaSublevelSet_def (nnH : EuclideanSpace ℝ n → ℝ) (d : ℕ) (b δ : ℝ)
    (x_eq : EuclideanSpace ℝ n) (c : ℝ) :
    roaSublevelSet nnH d b δ x_eq c =
      {x ∈ Metric.closedBall x_eq b | neuralHamiltonian nnH d b δ x_eq x ≤ c} :=
  rfl

theorem mem_roaSublevelSet_self (nnH : EuclideanSpace ℝ n → ℝ) (d : ℕ) {b δ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (x_eq : EuclideanSpace ℝ n) {c : ℝ} (hc : 0 ≤ c) :
    x_eq ∈ roaSublevelSet nnH d b δ x_eq c := by
  refine ⟨Metric.mem_closedBall_self hb, ?_⟩
  rw [neuralHamiltonian_eq_zero_at_eq nnH d b hδ x_eq]
  exact hc

/-- For a $C^1$ network $\mathbf{NN}_H$, every sublevel set $\mathcal{H}_{\mathcal{R}}(c)$ is
compact. -/
theorem isCompact_roaSublevelSet {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq : EuclideanSpace ℝ n) (c : ℝ)
    (hnnH : ContDiff ℝ 1 nnH) :
    IsCompact (roaSublevelSet nnH d b δ x_eq c) :=
  (isCompact_closedBall x_eq b).inter_right
    (isClosed_Iic.preimage (contDiff_neuralHamiltonian hd hb hδ x_eq hnnH).continuous)

private theorem smoothStep_lt_of_lt {d : ℕ} {σ_b σ₁ σ₂ : ℝ}
    (hσb : 0 < σ_b) (hσ₁ : 0 < σ₁) (hσ₁b : σ₁ < σ_b) (hlt : σ₁ < σ₂) :
    smoothStep d σ_b σ₁ < smoothStep d σ_b σ₂ := by
  by_cases h₂ : σ₂ < σ_b
  · rw [smoothStep_of_mem_Ioo d hσ₁ hσ₁b, smoothStep_of_mem_Ioo d (lt_trans hσ₁ hlt) h₂]
    exact strictMonoOn_stepPoly d
      ⟨(div_pos hσ₁ hσb).le, ((div_lt_one hσb).mpr hσ₁b).le⟩
      ⟨(div_pos (lt_trans hσ₁ hlt) hσb).le, ((div_lt_one hσb).mpr h₂).le⟩
      ((div_lt_div_iff_of_pos_right hσb).mpr hlt)
  · rw [smoothStep_of_mem_Ioo d hσ₁ hσ₁b, smoothStep_of_ge d hσb (not_lt.mp h₂)]
    exact stepPoly_lt_one d (div_pos hσ₁ hσb) ((div_lt_one hσb).mpr hσ₁b)

/-- Existence of a nontrivial positive sublevel set $\mathcal{H}_{\mathcal{R}}(c)$ ($c > 0$)
strictly contained inside $\mathcal{R} \cap \mathcal{B}(\mathbf{x}_{\mathrm{eq}}, r)$ for some
$r \in (0, b)$ (`4-Analysis.tex`, lines 64--67). -/
theorem exists_pos_roaSublevelSet_subset_roaRegion {nnH : EuclideanSpace ℝ n → ℝ}
    (hnnH : ContDiff ℝ 1 nnH) {c_L : ℝ} (hc : 0 < c_L) {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq : EuclideanSpace ℝ n)
    (hnnH_pos : ∀ x, 0 < nnH x) (hc_bound : ∀ y ∈ Metric.closedBall x_eq b, c_L ≤ nnH y) :
    ∃ r > 0, r < b ∧ ∃ c > 0,
      roaSublevelSet nnH d b δ x_eq c ⊆ roaRegion nnH c_L d b δ x_eq ∧
        roaSublevelSet nnH d b δ x_eq c ⊆ Metric.closedBall x_eq r := by
  obtain ⟨ε, hε_pos, _, hε_sub⟩ := exists_closedBall_subset_roaRegion hnnH hc hd hb hδ x_eq
  let r : ℝ := min (ε / 2) (b / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε_pos) (half_pos hb)
  have hr_lt_b : r < b := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hb)
  have hr_le_ε : r ≤ ε := le_trans (min_le_left _ _) (half_lt_self hε_pos).le
  let σ_b : ℝ := smoothDist δ b
  let σ_r : ℝ := smoothDist δ r
  have hσb_pos : 0 < σ_b := smoothDist_pos hδ hb.ne'
  have hσr_pos : 0 < σ_r := smoothDist_pos hδ hr_pos.ne'
  have hσr_lt_σb : σ_r < σ_b := (smoothDist_lt_iff hδ hr_pos.le hb.le).mpr hr_lt_b
  have hstep_r_pos : 0 < smoothStep d σ_b σ_r := smoothStep_pos_of_pos d hσb_pos hσr_pos
  let c : ℝ := c_L * smoothStep d σ_b σ_r / 2
  have hc_pos : 0 < c := half_pos (mul_pos hc hstep_r_pos)
  have hsub_ball : roaSublevelSet nnH d b δ x_eq c ⊆ Metric.closedBall x_eq r := by
    intro y hy
    by_contra hy_not
    have hlt : r < ‖y - x_eq‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_not
    have hσ_lt : σ_r < smoothNormDist δ x_eq y :=
      (smoothDist_lt_iff hδ hr_pos.le (norm_nonneg _)).mpr hlt
    have hstep_le : smoothStep d σ_b σ_r ≤ smoothStep d σ_b (smoothNormDist δ x_eq y) :=
      (smoothStep_lt_of_lt hσb_pos hσr_pos hσr_lt_σb hσ_lt).le
    have hH_ge : c_L * smoothStep d σ_b σ_r ≤ neuralHamiltonian nnH d b δ x_eq y := by
      rw [neuralHamiltonian_def]
      exact mul_le_mul (hc_bound y hy.1) hstep_le hstep_r_pos.le (hnnH_pos y).le
    have hy_le : neuralHamiltonian nnH d b δ x_eq y ≤ c := hy.2
    dsimp [c] at hy_le
    linarith [half_lt_self (mul_pos hc hstep_r_pos)]
  refine ⟨r, hr_pos, hr_lt_b, c, hc_pos, ?_, hsub_ball⟩
  exact fun y hy ↦ hε_sub (Metric.closedBall_subset_closedBall hr_le_ε (hsub_ball hy))

/-- Over any sublevel set $\mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{R} \cap
\mathrm{int}(\Omega_b)$, $\mathbf{x}_{\mathrm{eq}}$ is the unique critical point of
$\hat{H}$ (`4-Analysis.tex`, lines 76--86). -/
theorem unique_gradient_eq_zero_on_roaSublevelSet {nnH : EuclideanSpace ℝ n → ℝ}
    {c_L : ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hnnH : Differentiable ℝ nnH) {x_eq : EuclideanSpace ℝ n} {c : ℝ}
    (hc_bound : ∀ y ∈ Metric.closedBall x_eq b, c_L ≤ nnH y)
    (hsub : roaSublevelSet nnH d b δ x_eq c ⊆ roaRegion nnH c_L d b δ x_eq ∩ Metric.ball x_eq b) :
    ∀ x ∈ roaSublevelSet nnH d b δ x_eq c,
      ∇ (neuralHamiltonian nnH d b δ x_eq) x = 0 ↔ x = x_eq := by
  intro x hx
  have hx' := hsub hx
  have hx_lt : ‖x - x_eq‖ < b := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx'.2
  exact gradient_neuralHamiltonian_eq_zero_iff_on_roaRegion hd hb hδ hnnH hc_bound hx'.1 hx_lt

/-- Forward invariance of $\mathcal{H}_{\mathcal{R}}(c)$ (Proposition 5, first part,
`4-Analysis.tex`, lines 69--71 and 87--88):
If $\mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{B}(\mathbf{x}_{\mathrm{eq}}, r)$ for some
$r < b$, then every forward autonomous trajectory $\mathbf{x}(t)$ of $S$ on $[t_0, \infty)$
starting in $\mathcal{H}_{\mathcal{R}}(c)$ at $t_0$ remains in $\mathcal{H}_{\mathcal{R}}(c)$
for all $t \ge t_0$. -/
theorem mem_roaSublevelSet_of_autonomousTrajectory (S : PortHamiltonianSystem n m)
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ r c : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hrb : r < b)
    (hnnH : ContDiff ℝ 1 nnH) {x_eq : EuclideanSpace ℝ n}
    (hSH : S.H = neuralHamiltonian nnH d b δ x_eq)
    (hsub_r : roaSublevelSet nnH d b δ x_eq c ⊆ Metric.closedBall x_eq r)
    {x : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hx : S.IsAutonomousTrajectoryOn x (Set.Ici t₀))
    (hxt₀ : x t₀ ∈ roaSublevelSet nnH d b δ x_eq c)
    {t : ℝ} (ht : t₀ ≤ t) :
    x t ∈ roaSublevelSet nnH d b δ x_eq c := by
  have hH_diff : Differentiable ℝ S.H := by
    rw [hSH]
    exact (contDiff_neuralHamiltonian hd hb hδ x_eq hnnH).differentiable one_ne_zero
  have hH_le : ∀ {s : ℝ}, t₀ ≤ s → neuralHamiltonian nnH d b δ x_eq (x s) ≤ c := by
    intro s hs
    have hant := hx.antitoneOn_hamiltonian (convex_Ici t₀) hH_diff le_rfl hs hs
    rw [hSH] at hant
    exact le_trans hant hxt₀.2
  refine ⟨?_, hH_le ht⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra! hgt
  have hr_t₀ : ‖x t₀ - x_eq‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hsub_r hxt₀
  let mid : ℝ := (r + b) / 2
  have hr_lt_mid : r < mid := by dsimp [mid]; linarith
  have hmid_lt_b : mid < b := by dsimp [mid]; linarith
  have hcont_norm : ContinuousOn (fun s : ℝ ↦ ‖x s - x_eq‖) (Icc t₀ t) :=
    ((hx.continuousOn.mono Icc_subset_Ici_self).sub continuousOn_const).norm
  obtain ⟨s, ⟨hs_lo, _⟩, hs_eq⟩ := intermediate_value_Icc ht hcont_norm
    ⟨le_trans hr_t₀ hr_lt_mid.le, le_trans hmid_lt_b.le hgt.le⟩
  have hxs_r : ‖x s - x_eq‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      hsub_r ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_trans hs_eq.le hmid_lt_b.le,
        hH_le hs_lo⟩
  linarith

private theorem continuousOn_dissipationRate_of_contDiff (S : PortHamiltonianSystem n m)
    {s : Set (EuclideanSpace ℝ n)} (hH : ContDiff ℝ 1 S.H) (hR : ContinuousOn S.R s) :
    ContinuousOn S.dissipationRate s := by
  have hgrad_cont : Continuous (∇ S.H) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).symm.continuous.comp
      (hH.continuous_fderiv one_ne_zero)
  rw [funext S.dissipationRate_def]
  dsimp only [dotProduct, mulVec]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  have hπi : Continuous fun v : EuclideanSpace ℝ n ↦ v.ofLp i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine ContinuousOn.mul (hπi.comp hgrad_cont).continuousOn ?_
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  have hπj : Continuous fun v : EuclideanSpace ℝ n ↦ v.ofLp j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hproj : Continuous fun M : Matrix n n ℝ ↦ M i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact ContinuousOn.mul (hproj.comp_continuousOn hR) (hπj.comp hgrad_cont).continuousOn

/-- Proposition 5 (`4-Analysis.tex`, lines 69--88):
TeX Proposition 5 (`4-Analysis.tex:69-71`) requires region-wide positive definiteness and
continuity of $R$ on $\mathcal{H}_{\mathcal{R}}(c)$ (from which `S.IsAsymptoticallyStable x_eq`
also follows when $c \ge 0$; see `isAsymptoticallyStable_of_roaSublevelSet_posDef`). Specifically,
for $\mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{R} \cap \mathcal{B}(\mathbf{x}_{\mathrm{eq}},
r)$ with $r < b$, if $R$ is continuous on $\Omega_b$ and positive definite on
$\mathcal{H}_{\mathcal{R}}(c)$, then $\mathcal{H}_{\mathcal{R}}(c)$ is positively forward
invariant and every forward autonomous trajectory $\mathbf{x}(t)$ of $S$ on $[t_0, \infty)$
starting in $\mathcal{H}_{\mathcal{R}}(c)$ converges asymptotically to $\mathbf{x}_{\mathrm{eq}}$
as $t \to \infty$. -/
theorem tendsto_autonomousTrajectory_of_mem_roaSublevelSet (S : PortHamiltonianSystem n m)
    {nnH : EuclideanSpace ℝ n → ℝ} {c_L : ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ r c : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hrb : r < b)
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    {x_eq : EuclideanSpace ℝ n}
    (hc_bound : ∀ y ∈ Metric.closedBall x_eq b, c_L ≤ nnH y)
    (hSH : S.H = neuralHamiltonian nnH d b δ x_eq)
    (hsub_roa : roaSublevelSet nnH d b δ x_eq c ⊆ roaRegion nnH c_L d b δ x_eq)
    (hsub_r : roaSublevelSet nnH d b δ x_eq c ⊆ Metric.closedBall x_eq r)
    (hR_cont : ContinuousOn S.R (Metric.closedBall x_eq b))
    (hR_pos : ∀ y ∈ roaSublevelSet nnH d b δ x_eq c, (S.R y).PosDef)
    {x : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hx : S.IsAutonomousTrajectoryOn x (Set.Ici t₀))
    (hxt₀ : x t₀ ∈ roaSublevelSet nnH d b δ x_eq c) :
    (∀ t ≥ t₀, x t ∈ roaSublevelSet nnH d b δ x_eq c) ∧
      Tendsto (fun t ↦ ‖x t - x_eq‖) atTop (𝓝 0) := by
  have hinv : ∀ t ≥ t₀, x t ∈ roaSublevelSet nnH d b δ x_eq c :=
    fun t ht ↦ mem_roaSublevelSet_of_autonomousTrajectory S hd hb hδ hrb hnnH_diff hSH hsub_r
      hx hxt₀ ht
  refine ⟨hinv, ?_⟩
  let K := roaSublevelSet nnH d b δ x_eq c
  have hK_comp : IsCompact K := isCompact_roaSublevelSet hd hb hδ x_eq c hnnH_diff
  have hH_contDiff : ContDiff ℝ 1 S.H := by
    rw [hSH]
    exact contDiff_neuralHamiltonian hd hb hδ x_eq hnnH_diff
  have hH_diff : Differentiable ℝ S.H := hH_contDiff.differentiable one_ne_zero
  have hH_eq_zero : S.H x_eq = 0 := by
    rw [hSH, neuralHamiltonian_eq_zero_at_eq nnH d b hδ.le x_eq]
  have hH_pos : ∀ y ∈ K, y ≠ x_eq → 0 < S.H y := by
    intro y _ hne
    rw [hSH]
    exact neuralHamiltonian_pos_of_ne hnnH_pos d hb hδ hne
  have hdiss_cont : ContinuousOn S.dissipationRate K :=
    (continuousOn_dissipationRate_of_contDiff S hH_contDiff hR_cont).mono (fun _ hy ↦ hy.1)
  have hdiss_pos : ∀ y ∈ K, y ≠ x_eq → 0 < S.dissipationRate y := by
    intro y hy hne
    apply S.dissipationRate_pos_of_posDef (hR_pos y hy)
    rw [hSH]
    have hy_lt : ‖y - x_eq‖ < b := by
      have hy_r : ‖y - x_eq‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hsub_r hy
      exact lt_of_le_of_lt hy_r hrb
    exact gradient_neuralHamiltonian_ne_zero_of_mem_roaRegion hd hb hδ
      (hnnH_diff.differentiable one_ne_zero) hc_bound (hsub_roa hy) hy_lt hne
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ρ : ℝ := ε / 2
  have hρ_pos : 0 < ρ := half_pos hε
  have hρ_lt_ε : ρ < ε := half_lt_self hε
  let K_ρ : Set (EuclideanSpace ℝ n) := K ∩ (Metric.ball x_eq ρ)ᶜ
  by_cases hKρ_ne : K_ρ.Nonempty
  · obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      (hK_comp.inter_right Metric.isOpen_ball.isClosed_compl).exists_isMinOn hKρ_ne
        (hH_diff.continuous.continuousOn.mono inter_subset_left)
    let δ_H : ℝ := S.H y₀
    have hy₀_ne : y₀ ≠ x_eq := fun h ↦ hy₀_mem.2 (h ▸ Metric.mem_ball_self hρ_pos)
    have hδH_pos : 0 < δ_H := hH_pos y₀ hy₀_mem.1 hy₀_ne
    obtain ⟨ρ', hρ'_pos, hρ'⟩ := Metric.continuousAt_iff.mp hH_diff.continuous.continuousAt
      δ_H hδH_pos
    have hex_T : ∃ T ≥ t₀, ‖x T - x_eq‖ < ρ' := by
      by_contra! hall
      let K_ρ' : Set (EuclideanSpace ℝ n) := K ∩ (Metric.ball x_eq ρ')ᶜ
      have hxt₀_Kρ' : x t₀ ∈ K_ρ' :=
        ⟨hxt₀, by simp [Metric.mem_ball, dist_eq_norm, hall t₀ le_rfl]⟩
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
        (hK_comp.inter_right Metric.isOpen_ball.isClosed_compl).exists_isMinOn
          ⟨x t₀, hxt₀_Kρ'⟩ (hdiss_cont.mono inter_subset_left)
      let c_d : ℝ := S.dissipationRate z₀
      have hcd_pos : 0 < c_d :=
        hdiss_pos z₀ hz₀_mem.1 (fun h ↦ hz₀_mem.2 (h ▸ Metric.mem_ball_self hρ'_pos))
      let T₁ : ℝ := t₀ + S.H (x t₀) / c_d + 1
      have hT₁_gt : t₀ < T₁ := by
        have : 0 ≤ S.H (x t₀) / c_d := div_nonneg (S.hamiltonian_nonneg (x t₀)) hcd_pos.le
        dsimp [T₁]; linarith
      obtain ⟨ξ, hξ_mem, hξ_slope⟩ :=
        exists_hasDerivAt_eq_slope (fun s ↦ S.H (x s)) (fun t ↦ -S.dissipationRate (x t)) hT₁_gt
          (fun t ht ↦ (hx.hasDerivWithinAt_hamiltonian ht.1 (hH_diff (x t))).continuousWithinAt.mono
            Set.Icc_subset_Ici_self)
          (fun t ht ↦ (hx.hasDerivWithinAt_hamiltonian ht.1.le (hH_diff (x t))).hasDerivAt
            (Ici_mem_nhds ht.1))
      have hξ_Icc : ξ ∈ Icc t₀ T₁ := Ioo_subset_Icc_self hξ_mem
      have hcd_le : c_d ≤ S.dissipationRate (x ξ) := hz₀_min ⟨hinv ξ hξ_Icc.1,
        by simp [Metric.mem_ball, dist_eq_norm, hall ξ hξ_Icc.1]⟩
      have hT₁_sub : T₁ - t₀ = S.H (x t₀) / c_d + 1 := by dsimp [T₁]; ring
      have hmul : S.H (x T₁) - S.H (x t₀) ≤ -c_d * (T₁ - t₀) := by
        rw [← div_le_iff₀ (sub_pos.mpr hT₁_gt), ← hξ_slope]; linarith
      have hcalc : -c_d * (T₁ - t₀) = -S.H (x t₀) - c_d := by
        rw [hT₁_sub, mul_add, mul_one, neg_mul, mul_div_cancel₀ _ hcd_pos.ne']; ring
      linarith [S.hamiltonian_nonneg (x T₁)]
    rcases hex_T with ⟨T, hT_ge, hT_lt⟩
    have hHT_lt : S.H (x T) < δ_H := by
      have hlt := hρ' (by rwa [dist_eq_norm] : dist (x T) x_eq < ρ')
      rwa [hH_eq_zero, Real.dist_eq, sub_zero, abs_of_nonneg (S.hamiltonian_nonneg (x T))] at hlt
    refine ⟨T, fun t ht ↦ ?_⟩
    have hHt_lt : S.H (x t) < δ_H := lt_of_le_of_lt
      (hx.antitoneOn_hamiltonian (convex_Ici t₀) hH_diff hT_ge (le_trans hT_ge ht) ht) hHT_lt
    have hxt_lt_ρ : ‖x t - x_eq‖ < ρ := by
      by_contra! hge
      have hle : δ_H ≤ S.H (x t) :=
        hy₀_min ⟨hinv t (le_trans hT_ge ht), by simp [Metric.mem_ball, dist_eq_norm, hge]⟩
      linarith
    rw [Real.dist_eq, sub_zero, abs_norm]
    exact lt_trans hxt_lt_ρ hρ_lt_ε
  · refine ⟨t₀, fun t ht ↦ ?_⟩
    have hxt_lt_ρ : ‖x t - x_eq‖ < ρ := by
      by_contra! hge
      exact hKρ_ne ⟨x t, hinv t ht, by simp [Metric.mem_ball, dist_eq_norm, hge]⟩
    rw [Real.dist_eq, sub_zero, abs_norm]
    exact lt_trans hxt_lt_ρ hρ_lt_ε

/-- When $c \ge 0$, the region-wide hypotheses of Proposition 5 (`ContinuousOn S.R
(Metric.closedBall x_eq b)` and `∀ y ∈ roaSublevelSet nnH d b δ x_eq c, (S.R y).PosDef`) imply
local asymptotic stability `S.IsAsymptoticallyStable x_eq` via Theorem 3
(`isAsymptoticallyStable_of_neuralHamiltonian_of_posDef`). -/
theorem isAsymptoticallyStable_of_roaSublevelSet_posDef (S : PortHamiltonianSystem n m)
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ c : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hc : 0 ≤ c)
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    {x_eq : EuclideanSpace ℝ n}
    (hSH : S.H = neuralHamiltonian nnH d b δ x_eq)
    (hR_cont : ContinuousOn S.R (Metric.closedBall x_eq b))
    (hR_pos : ∀ y ∈ roaSublevelSet nnH d b δ x_eq c, (S.R y).PosDef) :
    S.IsAsymptoticallyStable x_eq :=
  isAsymptoticallyStable_of_neuralHamiltonian_of_posDef S hd hb hδ hnnH_diff hnnH_pos hSH
    (hR_cont.continuousAt (Metric.closedBall_mem_nhds x_eq hb))
    (hR_pos x_eq (mem_roaSublevelSet_self nnH d hb.le hδ.le x_eq hc))

/-- Because $\mathcal{R}$ is open and strictly contained in the closed ball $\Omega_b$, there is
no largest closed sublevel set $\mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{R}$: the set
$\{c \ge 0 \mid \mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{R}\}$ is $[0, c_*)$ for the
positive minimum
$c_* = \min_{\mathbf{x} \in \Omega_b \setminus \mathcal{R}} \hat{H}(\mathbf{x}) > 0$. -/
theorem not_exists_greatest_roaSublevelSet [Nonempty n]
    {nnH : EuclideanSpace ℝ n → ℝ} (hnnH : ContDiff ℝ 1 nnH)
    {c_L : ℝ} (hc : 0 < c_L) {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (x_eq : EuclideanSpace ℝ n) :
    ¬ ∃ c_max : ℝ,
      roaSublevelSet nnH d b δ x_eq c_max ⊆ roaRegion nnH c_L d b δ x_eq ∧
        ∀ c : ℝ, roaSublevelSet nnH d b δ x_eq c ⊆ roaRegion nnH c_L d b δ x_eq →
          c ≤ c_max := by
  rintro ⟨c_max, hc_sub, hc_max⟩
  let F : Set (EuclideanSpace ℝ n) := Metric.closedBall x_eq b \ roaRegion nnH c_L d b δ x_eq
  have hF_comp : IsCompact F :=
    (isCompact_closedBall x_eq b).diff (isOpen_roaRegion hnnH hc hd hb hδ x_eq)
  have hF_ne : F.Nonempty := by
    classical
    obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
    let x_bnd : EuclideanSpace ℝ n := x_eq + b • EuclideanSpace.single i₀ (1 : ℝ)
    have hnorm : ‖x_bnd - x_eq‖ = b := by
      simp [x_bnd, norm_smul, abs_of_pos hb]
    refine ⟨x_bnd, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, hnorm]
    · intro hmem
      have hlt : ‖x_bnd - x_eq‖ < b := by
        simpa [Metric.mem_ball, dist_eq_norm] using roaRegion_subset_ball hd hb hδ x_eq hmem
      linarith
  have hH_cont : Continuous (neuralHamiltonian nnH d b δ x_eq) :=
    (contDiff_neuralHamiltonian hd hb hδ x_eq hnnH).continuous
  obtain ⟨x_star, hx_star_mem, hx_star_min⟩ := hF_comp.exists_isMinOn hF_ne hH_cont.continuousOn
  have hc_lt : c_max < neuralHamiltonian nnH d b δ x_eq x_star := by
    by_contra! hle
    exact hx_star_mem.2 (hc_sub ⟨hx_star_mem.1, hle⟩)
  let c' : ℝ := (c_max + neuralHamiltonian nnH d b δ x_eq x_star) / 2
  have hc_lt_c' : c_max < c' := by dsimp [c']; linarith
  have hc'_lt : c' < neuralHamiltonian nnH d b δ x_eq x_star := by dsimp [c']; linarith
  have hc'_sub : roaSublevelSet nnH d b δ x_eq c' ⊆ roaRegion nnH c_L d b δ x_eq := by
    intro y hy
    by_contra hy_not
    have hle : neuralHamiltonian nnH d b δ x_eq x_star ≤ neuralHamiltonian nnH d b δ x_eq y :=
      hx_star_min ⟨hy.1, hy_not⟩
    have hy_le : neuralHamiltonian nnH d b δ x_eq y ≤ c' := hy.2
    linarith
  linarith [hc_max c' hc'_sub]

/-- Helper deriving a strict closed-ball bound $r < b$ from compactness of
$\mathcal{H}_{\mathcal{R}}(c)$ and `roaRegion_subset_ball`. -/
theorem exists_r_lt_of_roaSublevelSet_subset_roaRegion
    {nnH : EuclideanSpace ℝ n → ℝ} {c_L : ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ c : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hnnH : ContDiff ℝ 1 nnH) {x_eq : EuclideanSpace ℝ n}
    (hsub : roaSublevelSet nnH d b δ x_eq c ⊆ roaRegion nnH c_L d b δ x_eq) :
    ∃ r > 0, r < b ∧ roaSublevelSet nnH d b δ x_eq c ⊆ Metric.closedBall x_eq r := by
  let K := roaSublevelSet nnH d b δ x_eq c
  by_cases hK : K.Nonempty
  · have hK_comp : IsCompact K := isCompact_roaSublevelSet hd hb hδ x_eq c hnnH
    obtain ⟨y_max, hy_mem, hy_max⟩ :=
      hK_comp.exists_isMaxOn hK (continuous_id.dist continuous_const).continuousOn
    have hy_ball : y_max ∈ Metric.ball x_eq b := roaRegion_subset_ball hd hb hδ x_eq (hsub hy_mem)
    have hdist_lt : dist y_max x_eq < b := Metric.mem_ball.mp hy_ball
    let r : ℝ := max (b / 2) (dist y_max x_eq)
    refine ⟨r, lt_of_lt_of_le (half_pos hb) (le_max_left _ _),
      max_lt (half_lt_self hb) hdist_lt, fun y hy ↦ ?_⟩
    exact Metric.mem_closedBall.mpr ((hy_max hy).trans (le_max_right _ _))
  · refine ⟨b / 2, half_pos hb, half_lt_self hb, fun y hy ↦ ?_⟩
    exact False.elim (hK ⟨y, hy⟩)

/-- Proposition 5 (`4-Analysis.tex`, lines 69--88) without the redundant
radius parameter $r < b$: any compact sublevel set $\mathcal{H}_{\mathcal{R}}(c) \subseteq
\mathcal{R}$ automatically lies in $\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, r)$ for some $r < b$,
is positively forward invariant, and every forward autonomous trajectory starting in it converges
to $\mathbf{x}_{\mathrm{eq}}$. -/
theorem tendsto_autonomousTrajectory_of_mem_roaSublevelSet_of_subset
    (S : PortHamiltonianSystem n m)
    {nnH : EuclideanSpace ℝ n → ℝ} {c_L : ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ c : ℝ}
    (hb : 0 < b) (hδ : 0 < δ)
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    {x_eq : EuclideanSpace ℝ n}
    (hc_bound : ∀ y ∈ Metric.closedBall x_eq b, c_L ≤ nnH y)
    (hSH : S.H = neuralHamiltonian nnH d b δ x_eq)
    (hsub_roa : roaSublevelSet nnH d b δ x_eq c ⊆ roaRegion nnH c_L d b δ x_eq)
    (hR_cont : ContinuousOn S.R (Metric.closedBall x_eq b))
    (hR_pos : ∀ y ∈ roaSublevelSet nnH d b δ x_eq c, (S.R y).PosDef)
    {x : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hx : S.IsAutonomousTrajectoryOn x (Set.Ici t₀))
    (hxt₀ : x t₀ ∈ roaSublevelSet nnH d b δ x_eq c) :
    (∀ t ≥ t₀, x t ∈ roaSublevelSet nnH d b δ x_eq c) ∧
      Tendsto (fun t ↦ ‖x t - x_eq‖) atTop (𝓝 0) := by
  obtain ⟨r, _, hrb, hsub_r⟩ :=
    exists_r_lt_of_roaSublevelSet_subset_roaRegion hd hb hδ hnnH_diff hsub_roa
  exact tendsto_autonomousTrajectory_of_mem_roaSublevelSet S hd hb hδ hrb hnnH_diff hnnH_pos
    hc_bound hSH hsub_roa hsub_r hR_cont hR_pos hx hxt₀

/-- The maximal sublevel region inside $\mathcal{R}$ (`4-Analysis.tex`, line 67):
$\mathcal{H}_{\mathcal{R}} = \bigcup \{ \mathcal{H}_{\mathcal{R}}(c) \mid
\mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{R} \}$. -/
@[expose]
def roaMaxSublevelSet (nnH : EuclideanSpace ℝ n → ℝ) (c_L : ℝ) (d : ℕ) (b δ : ℝ)
    (x_eq : EuclideanSpace ℝ n) : Set (EuclideanSpace ℝ n) :=
  ⋃ (c : ℝ) (_ : roaSublevelSet nnH d b δ x_eq c ⊆ roaRegion nnH c_L d b δ x_eq),
    roaSublevelSet nnH d b δ x_eq c

theorem mem_roaMaxSublevelSet_iff {nnH : EuclideanSpace ℝ n → ℝ} {c_L : ℝ} {d : ℕ}
    {b δ : ℝ} {x_eq x : EuclideanSpace ℝ n} :
    x ∈ roaMaxSublevelSet nnH c_L d b δ x_eq ↔
      ∃ c : ℝ, roaSublevelSet nnH d b δ x_eq c ⊆ roaRegion nnH c_L d b δ x_eq ∧
        x ∈ roaSublevelSet nnH d b δ x_eq c := by
  simp [roaMaxSublevelSet]

theorem roaMaxSublevelSet_subset_roaRegion (nnH : EuclideanSpace ℝ n → ℝ) (c_L : ℝ) (d : ℕ)
    (b δ : ℝ) (x_eq : EuclideanSpace ℝ n) :
    roaMaxSublevelSet nnH c_L d b δ x_eq ⊆ roaRegion nnH c_L d b δ x_eq := by
  intro x hx
  obtain ⟨c, hc_sub, hxc⟩ := mem_roaMaxSublevelSet_iff.mp hx
  exact hc_sub hxc

theorem roaSublevelSet_subset_roaMaxSublevelSet {nnH : EuclideanSpace ℝ n → ℝ} {c_L : ℝ}
    {d : ℕ} {b δ c : ℝ} {x_eq : EuclideanSpace ℝ n}
    (hsub : roaSublevelSet nnH d b δ x_eq c ⊆ roaRegion nnH c_L d b δ x_eq) :
    roaSublevelSet nnH d b δ x_eq c ⊆ roaMaxSublevelSet nnH c_L d b δ x_eq :=
  fun _ hx ↦ mem_roaMaxSublevelSet_iff.mpr ⟨c, hsub, hx⟩

/-- Forward invariance of the maximal sublevel region $\mathcal{H}_{\mathcal{R}}$ (`4-Analysis.tex`,
lines 69--71). -/
theorem mem_roaMaxSublevelSet_of_autonomousTrajectory (S : PortHamiltonianSystem n m)
    {nnH : EuclideanSpace ℝ n → ℝ} {c_L : ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hnnH : ContDiff ℝ 1 nnH) {x_eq : EuclideanSpace ℝ n}
    (hSH : S.H = neuralHamiltonian nnH d b δ x_eq)
    {x : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hx : S.IsAutonomousTrajectoryOn x (Set.Ici t₀))
    (hxt₀ : x t₀ ∈ roaMaxSublevelSet nnH c_L d b δ x_eq)
    {t : ℝ} (ht : t₀ ≤ t) :
    x t ∈ roaMaxSublevelSet nnH c_L d b δ x_eq := by
  obtain ⟨c, hc_sub, hxt₀_c⟩ := mem_roaMaxSublevelSet_iff.mp hxt₀
  obtain ⟨r, _, hrb, hsub_r⟩ :=
    exists_r_lt_of_roaSublevelSet_subset_roaRegion hd hb hδ hnnH hc_sub
  exact roaSublevelSet_subset_roaMaxSublevelSet hc_sub
    (mem_roaSublevelSet_of_autonomousTrajectory S hd hb hδ hrb hnnH hSH hsub_r hx hxt₀_c ht)

/-- Proposition 5 (`4-Analysis.tex`, lines 69--88) on the maximal sublevel
region $\mathcal{H}_{\mathcal{R}}$ (`roaMaxSublevelSet`): if $R$ is continuous on $\Omega_b$ and
positive definite on $\mathcal{H}_{\mathcal{R}}$, then $\mathcal{H}_{\mathcal{R}}$ is
positively forward invariant and every forward autonomous trajectory starting in
$\mathcal{H}_{\mathcal{R}}$ converges asymptotically to $\mathbf{x}_{\mathrm{eq}}$. -/
theorem tendsto_autonomousTrajectory_of_mem_roaMaxSublevelSet (S : PortHamiltonianSystem n m)
    {nnH : EuclideanSpace ℝ n → ℝ} {c_L : ℝ} {d : ℕ} (hd : 1 ≤ d) {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ)
    (hnnH_diff : ContDiff ℝ 1 nnH) (hnnH_pos : ∀ x, 0 < nnH x)
    {x_eq : EuclideanSpace ℝ n}
    (hc_bound : ∀ y ∈ Metric.closedBall x_eq b, c_L ≤ nnH y)
    (hSH : S.H = neuralHamiltonian nnH d b δ x_eq)
    (hR_cont : ContinuousOn S.R (Metric.closedBall x_eq b))
    (hR_pos : ∀ y ∈ roaMaxSublevelSet nnH c_L d b δ x_eq, (S.R y).PosDef)
    {x : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hx : S.IsAutonomousTrajectoryOn x (Set.Ici t₀))
    (hxt₀ : x t₀ ∈ roaMaxSublevelSet nnH c_L d b δ x_eq) :
    (∀ t ≥ t₀, x t ∈ roaMaxSublevelSet nnH c_L d b δ x_eq) ∧
      Tendsto (fun t ↦ ‖x t - x_eq‖) atTop (𝓝 0) := by
  obtain ⟨c, hc_sub, hxt₀_c⟩ := mem_roaMaxSublevelSet_iff.mp hxt₀
  obtain ⟨hinv_c, htend⟩ := tendsto_autonomousTrajectory_of_mem_roaSublevelSet_of_subset
    S hd hb hδ hnnH_diff hnnH_pos hc_bound hSH hc_sub hR_cont
    (fun y hy ↦ hR_pos y (roaSublevelSet_subset_roaMaxSublevelSet hc_sub hy)) hx hxt₀_c
  exact ⟨fun t ht ↦ roaSublevelSet_subset_roaMaxSublevelSet hc_sub (hinv_c t ht), htend⟩

/-- Counterexample showing that Proposition 5 (`4-Analysis.tex:69-71`) fails
without region-wide positive definiteness of $R$ on $\mathcal{H}_{\mathcal{R}}(c)$, even when
`S.IsAsymptoticallyStable 0` holds and `T_R` is $C^1$: on `Fin 1` with `SmoothMLP.single 0 0
Real.exp`, `d = 2`, `b = 1`, `δ = 1`, `r = 3 / 4`, `x₀ = (1 / 2)`, `c = H_hat x₀ > 0`, and
`T_R x = 1 - smoothStep 1 (smoothDist 1 (1 / 10)) (smoothNormDist 1 0 x)`, the learned PHS is
locally asymptotically stable at `0`, `x₀ ∈ H_R(c) ⊆ R ∩ B(0, r)`, and `t ↦ x₀` is a forward
autonomous trajectory that does not converge to `0`. -/
theorem not_propROA_without_posDef_on_roaSublevelSet :
    ∃ (S : PortHamiltonianSystem (Fin 1) (Fin 1)) (net : SmoothMLP 1 1)
      (T_J T_R G_hat : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (c_L : ℝ) (d : ℕ) (b δ r c : ℝ) (x_eq : EuclideanSpace ℝ (Fin 1))
      (x : ℝ → EuclideanSpace ℝ (Fin 1)) (t₀ : ℝ),
      net.IsC1 ∧ net.HasPositiveOutput ∧
      0 < c_L ∧ 1 ≤ d ∧ 0 < b ∧ 0 < δ ∧ 0 < r ∧ r < b ∧ 0 < c ∧
      (∀ y ∈ Metric.closedBall x_eq b, c_L ≤ net.evalScalar y) ∧
      S.H = neuralHamiltonian net.evalScalar d b δ x_eq ∧
      S.J = (fun y ↦ skewSymmetricParam (T_J y)) ∧
      S.R = (fun y ↦ dissipativeParam (T_R y)) ∧ S.G = G_hat ∧
      S.IsAsymptoticallyStable x_eq ∧ ContinuousOn S.R (Metric.closedBall x_eq b) ∧
      (∀ i j, ContDiff ℝ 1 fun y ↦ T_R y i j) ∧
      roaSublevelSet net.evalScalar d b δ x_eq c ⊆
        roaRegion net.evalScalar c_L d b δ x_eq ∩ Metric.closedBall x_eq r ∧
      x t₀ ∈ roaSublevelSet net.evalScalar d b δ x_eq c ∧
      S.IsAutonomousTrajectoryOn x (Set.Ici t₀) ∧
      ¬ Tendsto (fun t ↦ ‖x t - x_eq‖) atTop (𝓝 0) := by
  let net : SmoothMLP 1 1 := .single 0 0 Real.exp
  have hnet_c1 : net.IsC1 := Real.contDiff_exp
  have hnet_pos : net.HasPositiveOutput := Real.exp_pos
  have heval_eq : net.evalScalar = fun _ ↦ (1 : ℝ) := by
    ext y; rw [SmoothMLP.evalScalar_eq, SmoothMLP.eval_single]; simp
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have hv : x₀ 0 = 0 := by simp [h]
    norm_num [x₀] at hv
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by rw [EuclideanSpace.norm_eq]; simp [x₀]
  let c : ℝ := neuralHamiltonian net.evalScalar 2 1 1 0 x₀
  have hc_pos : 0 < c :=
    neuralHamiltonian_pos_of_ne (net.evalScalar_pos hnet_pos) 2 one_pos one_pos hx₀_ne
  let f_R : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y ↦ 1 - smoothStep 1 (smoothDist 1 (1 / 10)) (smoothNormDist 1 0 y)
  have hf_R_cd : ContDiff ℝ 1 f_R := contDiff_const.sub
    ((contDiff_smoothStep 1 (smoothDist_pos one_pos (by norm_num))).comp
      (contDiff_smoothNormDist one_pos 0))
  let T_J : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let T_R : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun y ↦ Matrix.of fun _ _ ↦ f_R y
  let G_hat : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let S := learnedPHS (neuralHamiltonian net.evalScalar 2 1 1 0)
    (neuralHamiltonian_nonneg (fun y ↦ (net.evalScalar_pos hnet_pos y).le) 2 one_pos one_pos 0)
    T_J T_R G_hat
  have hTR_zero : T_R 0 = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [T_R, f_R, smoothStep_of_nonpos 1 _ le_rfl]
  have hTR_x₀ : T_R x₀ = 0 := by
    have hσ_pos : 0 < smoothDist 1 (1 / 10) := smoothDist_pos one_pos (by norm_num)
    have hσ_ge : smoothDist 1 (1 / 10) ≤ smoothNormDist 1 0 x₀ :=
      (smoothDist_le_iff one_pos (by norm_num) (norm_nonneg _)).mpr
        (by rw [sub_zero, hx₀_norm]; norm_num)
    ext i j
    change 1 - smoothStep 1 (smoothDist 1 (1 / 10)) (smoothNormDist 1 0 x₀) = 0
    rw [smoothStep_of_ge 1 hσ_pos hσ_ge, sub_self]
  have hR_cont : Continuous fun y ↦ dissipativeParam (T_R y) := by
    refine continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_
    have heq : (fun y ↦ dissipativeParam (T_R y) i j) = fun y ↦ f_R y * f_R y := by
      ext y; rw [dissipativeParam_def]; simp [Matrix.mul_apply, T_R]
    exact heq ▸ hf_R_cd.continuous.mul hf_R_cd.continuous
  have hS_stab : S.IsAsymptoticallyStable 0 := by
    refine isAsymptoticallyStable_learnedPHS_neuralHamiltonian (by decide) one_pos one_pos
      (net.contDiff_evalScalar hnet_c1) (net.evalScalar_pos hnet_pos) T_J T_R G_hat
      hR_cont.continuousAt ?_
    rw [hTR_zero]
    exact posDef_dissipativeParam_of_vecMul_injective fun u v h ↦ by simpa using h
  have hsub : roaSublevelSet net.evalScalar 2 1 1 0 c ⊆
      roaRegion net.evalScalar 1 2 1 1 0 ∩ Metric.closedBall 0 (3 / 4) := by
    intro y hy
    have hy_ball : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (3 / 4) := by
      by_contra hy_not
      have hy_gt : 3 / 4 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_not
      have hxy : ‖x₀ - 0‖ < ‖y - 0‖ := by rw [sub_zero, sub_zero, hx₀_norm]; linarith
      have hσ₀_lt : smoothNormDist 1 0 x₀ < smoothDist 1 1 :=
        (smoothDist_lt_iff one_pos (norm_nonneg _) zero_le_one).mpr
          (by rw [sub_zero, hx₀_norm]; norm_num)
      have hstep_lt := smoothStep_lt_of_lt (d := 2) (smoothDist_pos one_pos one_ne_zero)
        (smoothNormDist_pos one_pos hx₀_ne) hσ₀_lt
        ((smoothDist_lt_iff one_pos (norm_nonneg _) (norm_nonneg _)).mpr hxy)
      have hy_le : smoothStep 2 (smoothDist 1 1) (smoothDist 1 ‖y - 0‖) ≤
          smoothStep 2 (smoothDist 1 1) (smoothNormDist 1 0 x₀) := by
        have h2 := hy.2
        dsimp only [c] at h2
        rw [neuralHamiltonian_def, neuralHamiltonian_def, heval_eq, one_mul, one_mul,
          smoothNormDist_def (x := y)] at h2
        exact h2
      linarith
    refine ⟨⟨hy.1, ?_⟩, hy_ball⟩
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · right
      have hgrad0 : ∇ net.evalScalar y = 0 :=
        heval_eq ▸ (hasGradientAt_const y (1 : ℝ)).gradient
      have hy_lt : ‖y - 0‖ < 1 :=
        lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball) (by norm_num)
      rw [hgrad0, supNorm_zero]
      exact roaBeta_pos one_pos (by decide) one_pos one_pos (sub_ne_zero.mpr hy0) hy_lt
  have hx₀_sub : x₀ ∈ roaSublevelSet net.evalScalar 2 1 1 0 c :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm]; norm_num, le_rfl⟩
  have hJ0 : S.J x₀ = 0 := by rw [learnedPHS_J, skewSymmetricParam_def]; simp [T_J]
  have hR0 : S.R x₀ = 0 := by rw [learnedPHS_R, dissipativeParam_def, hTR_x₀]; simp
  have hfield : S.autonomousField x₀ = 0 := by
    ext i; simp [PortHamiltonianSystem.ofLp_autonomousField, hJ0, hR0]
  have hx_traj : S.IsAutonomousTrajectoryOn (fun _ ↦ x₀) (Set.Ici 0) := fun t _ ↦
    hfield ▸ hasDerivWithinAt_const t (Set.Ici 0) x₀
  have hno_tend : ¬ Tendsto (fun t ↦ ‖(fun _ : ℝ ↦ x₀) t - 0‖) atTop (𝓝 0) := fun hlim ↦ by
    have h0 : ‖x₀ - 0‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    rw [sub_zero, hx₀_norm] at h0; norm_num at h0
  exact ⟨S, net, T_J, T_R, G_hat, 1, 2, 1, 1, 3 / 4, c, 0, fun _ ↦ x₀, 0, hnet_c1, hnet_pos,
    one_pos, by decide, one_pos, one_pos, by norm_num, by norm_num, hc_pos,
    fun y _ ↦ by simp [heval_eq], rfl, rfl, rfl, rfl, hS_stab, hR_cont.continuousOn,
    fun _ _ ↦ hf_R_cd, hsub, hx₀_sub, hx_traj, hno_tend⟩

/-- Corollary of `not_propROA_without_posDef_on_roaSublevelSet` for the maximal sublevel region
$\mathcal{H}_{\mathcal{R}}$ (`roaMaxSublevelSet`). -/
theorem not_propROA_maxSublevelSet_without_posDef :
    ∃ (S : PortHamiltonianSystem (Fin 1) (Fin 1)) (net : SmoothMLP 1 1)
      (T_J T_R G_hat : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (c_L : ℝ) (d : ℕ) (b δ : ℝ) (x_eq : EuclideanSpace ℝ (Fin 1))
      (x : ℝ → EuclideanSpace ℝ (Fin 1)) (t₀ : ℝ),
      net.IsC1 ∧ net.HasPositiveOutput ∧
      0 < c_L ∧ 1 ≤ d ∧ 0 < b ∧ 0 < δ ∧
      (∀ y ∈ Metric.closedBall x_eq b, c_L ≤ net.evalScalar y) ∧
      S.H = neuralHamiltonian net.evalScalar d b δ x_eq ∧
      S.J = (fun y ↦ skewSymmetricParam (T_J y)) ∧
      S.R = (fun y ↦ dissipativeParam (T_R y)) ∧ S.G = G_hat ∧
      S.IsAsymptoticallyStable x_eq ∧ ContinuousOn S.R (Metric.closedBall x_eq b) ∧
      (∀ i j, ContDiff ℝ 1 fun y ↦ T_R y i j) ∧
      x t₀ ∈ roaMaxSublevelSet net.evalScalar c_L d b δ x_eq ∧
      S.IsAutonomousTrajectoryOn x (Set.Ici t₀) ∧
      ¬ Tendsto (fun t ↦ ‖x t - x_eq‖) atTop (𝓝 0) := by
  obtain ⟨S, net, T_J, T_R, G_hat, c_L, d, b, δ, r, c, x_eq, x, t₀, h1, h2, h3, h4, h5, h6,
    _, _, _, h10, h11, h12, h13, h14, h15, h16, h17, hsub, hxt₀, htraj, hno⟩ :=
    not_propROA_without_posDef_on_roaSublevelSet
  refine ⟨S, net, T_J, T_R, G_hat, c_L, d, b, δ, x_eq, x, t₀, h1, h2, h3, h4, h5, h6,
    h10, h11, h12, h13, h14, h15, h16, h17, ?_, htraj, hno⟩
  exact roaSublevelSet_subset_roaMaxSublevelSet (hsub.trans Set.inter_subset_left) hxt₀

end Proposition5ROA

/-! ### 7. Concrete SmoothMLP and Learned PHS Instantiation -/

section ConcreteLearnedPHS

/-- A concrete two-layer smooth multilayer perceptron `SmoothMLP n 1` with hidden layer width $h$,
unit weights, zero biases, smooth $\sin$ hidden activation, and strictly positive $\exp$ output
activation (`4-Analysis.tex`, lines 38--40). -/
@[expose]
def exampleSmoothMLP (n h : ℕ) : SmoothMLP n 1 :=
  .cons (h := h) (Matrix.of fun _ _ ↦ 1) 0 Real.sin
    (.single (Matrix.of fun _ _ ↦ 1) 0 Real.exp)

/-- `exampleSmoothMLP n h` has $C^1$ layer activations. -/
theorem isC1_exampleSmoothMLP (n h : ℕ) : (exampleSmoothMLP n h).IsC1 :=
  ⟨Real.contDiff_sin, Real.contDiff_exp⟩

/-- `exampleSmoothMLP n h` has strictly positive output activation $\exp(z) > 0$. -/
theorem hasPositiveOutput_exampleSmoothMLP (n h : ℕ) :
    (exampleSmoothMLP n h).HasPositiveOutput :=
  Real.exp_pos

/-- Concrete 10-dimensional ($5$-particle Toda lattice state dimension, $d = 2$, $b = 1$,
$\delta = 1/10$, 32 hidden neurons as in Section V-A, lines 67--78) learned PHS model with
unit damping factor $T_R(\mathbf{x}) = I_{10}$. -/
@[expose]
def exampleLearnedTodaPHS : PortHamiltonianSystem (Fin 10) (Fin 1) :=
  learnedPHS
    (neuralHamiltonian (exampleSmoothMLP 10 32).evalScalar 2 1 (1 / 10) 0)
    (neuralHamiltonian_nonneg
      (fun x ↦ ((exampleSmoothMLP 10 32).evalScalar_pos
        (hasPositiveOutput_exampleSmoothMLP 10 32) x).le)
      2 (by norm_num) (by norm_num) 0)
    (fun _ ↦ 0)
    (fun _ ↦ (1 : Matrix (Fin 10) (Fin 10) ℝ))
    (fun _ ↦ 0)

/-- By Theorem 3, the concrete 10-dimensional learned Toda lattice PHS
model (`exampleLearnedTodaPHS`, $d = 2$, $b = 1$) is both Lyapunov-stable and locally
asymptotically stable at the origin equilibrium $\mathbf{x}_{\mathrm{eq}} = \mathbf{0}$. -/
theorem isAsymptoticallyStable_exampleLearnedTodaPHS :
    exampleLearnedTodaPHS.IsAsymptoticallyStable 0 := by
  refine isAsymptoticallyStable_learnedPHS_neuralHamiltonian
    (by decide) (by norm_num) (by norm_num)
    ((exampleSmoothMLP 10 32).contDiff_evalScalar (isC1_exampleSmoothMLP 10 32))
    ((exampleSmoothMLP 10 32).evalScalar_pos (hasPositiveOutput_exampleSmoothMLP 10 32))
    (fun _ ↦ 0) (fun _ ↦ (1 : Matrix (Fin 10) (Fin 10) ℝ)) (fun _ ↦ 0)
    continuousAt_const ?_
  apply posDef_dissipativeParam_of_vecMul_injective
  intro u v huv
  simpa using huv

/-- Non-vacuity witness for Proposition 5: `exampleLearnedTodaPHS` satisfies
all hypotheses of `exists_pos_roaSublevelSet_subset_roaRegion` and
`tendsto_autonomousTrajectory_of_mem_roaSublevelSet` with $c_L = e^{-32}$, $d = 2$, $b = 1$,
$\delta = 1/10$, and $\mathbf{x}_{\mathrm{eq}} = \mathbf{0}$, admitting a nontrivial positively
invariant sublevel set $\mathcal{H}_{\mathcal{R}}(c) \subseteq \mathcal{R} \cap
\mathcal{B}(\mathbf{0}, r)$ ($r < 1$) on which all forward autonomous trajectories converge to
$\mathbf{0}$. -/
theorem propROA_exampleLearnedTodaPHS_witness :
    let nnH := (exampleSmoothMLP 10 32).evalScalar
    let c_L : ℝ := Real.exp (-32)
    ContDiff ℝ 1 nnH ∧ 0 < c_L ∧ (1 : ℕ) ≤ 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 10 ∧
      (∀ x, 0 < nnH x) ∧
      (∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1, c_L ≤ nnH y) ∧
      ∃ r > 0, r < 1 ∧ ∃ c > 0,
        roaSublevelSet nnH 2 1 (1 / 10) 0 c ⊆ roaRegion nnH c_L 2 1 (1 / 10) 0 ∧
        roaSublevelSet nnH 2 1 (1 / 10) 0 c ⊆ Metric.closedBall 0 r ∧
        (∃ x_nz ∈ roaSublevelSet nnH 2 1 (1 / 10) 0 c, x_nz ≠ 0) ∧
        exampleLearnedTodaPHS.H = neuralHamiltonian nnH 2 1 (1 / 10) 0 ∧
        ContinuousOn exampleLearnedTodaPHS.R (Metric.closedBall 0 1) ∧
        (∀ y ∈ roaSublevelSet nnH 2 1 (1 / 10) 0 c, (exampleLearnedTodaPHS.R y).PosDef) ∧
        ∀ (x : ℝ → EuclideanSpace ℝ (Fin 10)) (t₀ : ℝ),
          exampleLearnedTodaPHS.IsAutonomousTrajectoryOn x (Set.Ici t₀) →
          x t₀ ∈ roaSublevelSet nnH 2 1 (1 / 10) 0 c →
          (∀ t ≥ t₀, x t ∈ roaSublevelSet nnH 2 1 (1 / 10) 0 c) ∧
            Tendsto (fun t ↦ ‖x t - 0‖) atTop (𝓝 0) := by
  let nnH := (exampleSmoothMLP 10 32).evalScalar
  let c_L : ℝ := Real.exp (-32)
  have hnnH : ContDiff ℝ 1 nnH :=
    (exampleSmoothMLP 10 32).contDiff_evalScalar (isC1_exampleSmoothMLP 10 32)
  have hc_pos : 0 < c_L := Real.exp_pos (-32)
  have hnnH_pos : ∀ x, 0 < nnH x :=
    (exampleSmoothMLP 10 32).evalScalar_pos (hasPositiveOutput_exampleSmoothMLP 10 32)
  have hc_bound : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1, c_L ≤ nnH y := by
    intro y _
    dsimp [nnH, c_L, exampleSmoothMLP]
    rw [SmoothMLP.evalScalar_eq, SmoothMLP.eval_cons, SmoothMLP.eval_single]
    refine Real.exp_le_exp.mpr ?_
    have hsum : (-32 : ℝ) = ∑ _i : Fin 32, (-1 : ℝ) := by norm_num
    rw [add_zero, Matrix.mulVec, dotProduct, hsum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simp only [Matrix.of_apply, one_mul]
      exact Real.neg_one_le_sin _
  obtain ⟨r, hr_pos, hr_lt, c, hc_sub_pos, hsub_roa, hsub_r⟩ :=
    exists_pos_roaSublevelSet_subset_roaRegion hnnH hc_pos (d := 2) (by decide) (b := 1)
      one_pos (δ := 1 / 10) (by norm_num) 0 hnnH_pos hc_bound
  have hH_cont : ContinuousAt (neuralHamiltonian nnH 2 1 (1 / 10) 0) 0 :=
    (contDiff_neuralHamiltonian (by decide) one_pos (by norm_num) 0 hnnH).continuous.continuousAt
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hH_cont c hc_sub_pos
  let ρ' : ℝ := min (ρ / 2) (1 / 2)
  have hρ'_pos : 0 < ρ' := lt_min (half_pos hρ_pos) (by norm_num)
  let x_nz : EuclideanSpace ℝ (Fin 10) := ρ' • EuclideanSpace.single (0 : Fin 10) 1
  have hx_nz_norm : ‖x_nz‖ = ρ' := by simp [x_nz, norm_smul, abs_of_pos hρ'_pos]
  have hx_nz_ne : x_nz ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_nz_norm; linarith
  have hx_nz_ball : x_nz ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1 :=
    Metric.mem_closedBall.mpr <| by
      rw [dist_zero_right, hx_nz_norm]
      exact (min_le_right _ _).trans (by norm_num)
  have hx_nz_H : neuralHamiltonian nnH 2 1 (1 / 10) 0 x_nz ≤ c := by
    have hlt := hρ <| by
      rw [dist_zero_right, hx_nz_norm]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_pos)
    rw [neuralHamiltonian_eq_zero_at_eq nnH 2 1 (by norm_num) 0, Real.dist_eq, sub_zero,
      abs_of_nonneg (neuralHamiltonian_nonneg (fun z ↦ (hnnH_pos z).le) 2 one_pos
        (by norm_num) 0 x_nz)] at hlt
    exact hlt.le
  have hR_cont : ContinuousOn exampleLearnedTodaPHS.R
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10)) 1) := continuousOn_const
  have hR_pos : ∀ y ∈ roaSublevelSet nnH 2 1 (1 / 10) 0 c, (exampleLearnedTodaPHS.R y).PosDef :=
    fun _ _ ↦ posDef_dissipativeParam_of_vecMul_injective fun u v h ↦ by simpa using h
  refine ⟨hnnH, hc_pos, by decide, one_pos, by norm_num, hnnH_pos, hc_bound,
    r, hr_pos, hr_lt, c, hc_sub_pos, hsub_roa, hsub_r, ⟨x_nz, ⟨hx_nz_ball, hx_nz_H⟩, hx_nz_ne⟩,
    rfl, hR_cont, hR_pos, fun x t₀ hx hxt₀ ↦ ?_⟩
  exact tendsto_autonomousTrajectory_of_mem_roaSublevelSet exampleLearnedTodaPHS
    (by decide) one_pos (by norm_num) hr_lt hnnH hnnH_pos hc_bound rfl hsub_roa hsub_r
    hR_cont hR_pos hx hxt₀

end ConcreteLearnedPHS

end

end Papers.arxiv_2604_13297
