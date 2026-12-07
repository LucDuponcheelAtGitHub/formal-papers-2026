module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tao, "Counterexamples to Whole-Sequence
   Convergence of Variable-Smoothing Full-Splitting Methods", arXiv:2608.20859v3,
   https://arxiv.org/abs/2608.20859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20859.MoreauEstimates
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import TauCeti.Analysis.Convex.SubgradientImage

/-!
# S-FSPS Algorithm, Reduced Composite Scheme, and Lipschitz Subgradient Remark

This module formalizes the smoothing-based full-splitting proximal subgradient algorithm (S-FSPS),
the remark after the standing assumption on globally Lipschitz convex functions, and the reduced
variable-smoothing full-splitting scheme for nonconvex composite optimization from Sections 2 and 5
of Min Tao, *Counterexamples to Whole-Sequence Convergence of Variable-Smoothing Full-Splitting
Methods*, `arXiv:2608.20859v3`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_20859.subdifferential_coe_subset_closedBall_of_lipschitz`,
  `Papers.arxiv_2608_20859.nonempty_and_infDist_subdifferential_of_convexOn_lipschitz`:
  global Lipschitz subdifferential inclusion `∂g(u) ⊆ L B̄` and automatic satisfaction of
  subgradient boundedness.
- `Papers.arxiv_2608_20859.IsSFSPSSchedule`: positive, nonincreasing, vanishing, nonsummable
  smoothing-parameter schedule `{γ_k}_{k ≥ 0}`.
- `Papers.arxiv_2608_20859.sfspsDelta`, `Papers.arxiv_2608_20859.IsSFSPSOrbit`: S-FSPS step
  denominators `δ_k = χ (L_h + ‖A‖^2 / γ_k)` and primal-dual-auxiliary orbit updates.
- `Papers.arxiv_2608_20859.IsReducedSFSPSOrbit`,
  `Papers.arxiv_2608_20859.IsCompositeLiftedStationary`,
  `Papers.arxiv_2608_20859.IsCompositeStationary`: reduced composite full-splitting iteration,
  exact composite lifted/primal stationarity, and specialization bridges from `f ≡ 1`.

## Source correspondence

Anchored to `FGCounter20260827f.tex`:

- Remark 2.2 (globally Lipschitz `g`):
  `subdifferential_coe_subset_closedBall_of_lipschitz`,
  `nonempty_and_infDist_subdifferential_of_convexOn_lipschitz`.
- Algorithm 2.5 (S-FSPS, Equations (2.3)–(2.8)): `IsSFSPSSchedule`, `sfspsDelta`,
  `IsSFSPSOrbit`.
- Section 5 (reduced composite scheme and stationarity):
  `IsReducedSFSPSOrbit`, `IsCompositeLiftedStationary`, `IsCompositeStationary`,
  `IsSFSPSOrbit.toReduced_of_const_one`, `isLimitingLiftedStationary_const_one_iff`.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2608_20859

/-! ### Remark on globally Lipschitz functions and subdifferential boundedness -/

section LipschitzSubdifferentialRemark

/-- For any real-valued `L`-Lipschitz function `g₀ : E → ℝ` on a real inner product space, every
subgradient of `u ↦ (g₀ u : EReal)` at `u` lies in the closed ball of radius `L`. -/
theorem subdifferential_coe_subset_closedBall_of_lipschitz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g₀ : E → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y : E, |g₀ x - g₀ y| ≤ L * ‖x - y‖) (u : E) :
    TauCeti.subdifferential (innerₗ E) (fun w ↦ (g₀ w : EReal)) u ⊆ Metric.closedBall 0 L := by
  intro v hv
  rw [TauCeti.mem_subdifferential_coe_iff] at hv
  rw [Metric.mem_closedBall, dist_zero_right]
  have hstep := hv (u + v)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hstep
  have hdiff : g₀ (u + v) - g₀ u ≤ L * ‖v‖ := by
    have habs := (le_abs_self _).trans (hlip (u + v) u)
    simpa only [add_sub_cancel_left] using habs
  have hsq : ‖v‖ ^ 2 ≤ L * ‖v‖ := by linarith
  rcases (norm_nonneg v).eq_or_lt with hv0 | hvpos
  · linarith
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) hvpos

/-- If `g₀ : ℝ^s → ℝ` is convex and globally `L`-Lipschitz (`0 ≤ L`), then `u ↦ (g₀ u : EReal)` has
nonempty subdifferential everywhere with `dist(0, ∂g(u)) ≤ L`; in particular, the subgradient
boundedness condition holds on `A(S)` with `ℓ = max L 1 > 0`. -/
theorem nonempty_and_infDist_subdifferential_of_convexOn_lipschitz {s : ℕ}
    {g₀ : EuclideanSpace ℝ (Fin s) → ℝ} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ g₀) (hL : 0 ≤ L)
    (hlip : ∀ x y : EuclideanSpace ℝ (Fin s), |g₀ x - g₀ y| ≤ L * ‖x - y‖)
    (u : EuclideanSpace ℝ (Fin s)) :
    (TauCeti.subdifferential (innerₗ _) (fun w ↦ (g₀ w : EReal)) u).Nonempty ∧
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) (fun w ↦ (g₀ w : EReal)) u) ≤ L := by
  obtain ⟨v, hv_all⟩ := hconv.exists_forall_add_inner_le isOpen_univ (Set.mem_univ u)
  have hv_mem : v ∈ TauCeti.subdifferential (innerₗ _) (fun w ↦ (g₀ w : EReal)) u := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    rw [innerₗ_apply_apply]
    exact hv_all w (Set.mem_univ w)
  have hv_norm : ‖v‖ ≤ L := by
    have hball := subdifferential_coe_subset_closedBall_of_lipschitz hL hlip u hv_mem
    rwa [Metric.mem_closedBall, dist_zero_right] at hball
  refine ⟨⟨v, hv_mem⟩, ?_⟩
  exact (Metric.infDist_le_dist_of_mem hv_mem).trans (by simpa only [dist_zero_left] using hv_norm)

end LipschitzSubdifferentialRemark

/-! ### Smoothing schedule and S-FSPS step-size sequence -/

section ScheduleAndStepsize

/-- Admissible variable-smoothing schedule `{γ_k}_{k ≥ 0}`: strictly positive, nonincreasing,
converging to `0`, and nonsummable (`∑_{k=0}^∞ γ_k = +∞`). -/
structure IsSFSPSSchedule (γ : ℕ → ℝ) : Prop where
  /-- Every smoothing parameter is strictly positive. -/
  pos : ∀ k, 0 < γ k
  /-- The smoothing parameters are nonincreasing. -/
  antitone : Antitone γ
  /-- The smoothing parameters converge to `0`. -/
  tendsto_zero : Tendsto γ atTop (𝓝 0)
  /-- The smoothing parameters are nonsummable. -/
  not_summable : ¬ Summable γ

theorem isSFSPSSchedule_def (γ : ℕ → ℝ) :
    IsSFSPSSchedule γ =
      ((∀ k, 0 < γ k) ∧ Antitone γ ∧ Tendsto γ atTop (𝓝 0) ∧ ¬ Summable γ) := by
  ext
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

@[simp, grind =]
theorem isSFSPSSchedule_iff {γ : ℕ → ℝ} :
    IsSFSPSSchedule γ ↔
      (∀ k, 0 < γ k) ∧ Antitone γ ∧ Tendsto γ atTop (𝓝 0) ∧ ¬ Summable γ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Under `IsSFSPSSchedule γ`, the partial sums `∑_{k < N} γ_k` diverge to `+∞`. -/
theorem IsSFSPSSchedule.tendsto_sum_atTop {γ : ℕ → ℝ} (hγ : IsSFSPSSchedule γ) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, γ k) atTop atTop :=
  not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ (hγ.pos k).le) |>.1 hγ.not_summable

/-- Under `IsSFSPSSchedule γ`, every parameter satisfies `γ_k ≤ γ_0`. -/
theorem IsSFSPSSchedule.le_zero {γ : ℕ → ℝ} (hγ : IsSFSPSSchedule γ) (k : ℕ) :
    γ k ≤ γ 0 :=
  hγ.antitone (Nat.zero_le k)

/-- Step-size denominator `δ_k = χ * (L_h + ‖A‖ ^ 2 / γ_k)` of S-FSPS and its composite
specialization. -/
noncomputable def sfspsDelta {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (L_h χ : ℝ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  χ * (L_h + ‖A‖ ^ 2 / γ k)

theorem sfspsDelta_def {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (L_h χ : ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    sfspsDelta A L_h χ γ k = χ * (L_h + ‖A‖ ^ 2 / γ k) := by rfl

@[simp, grind =]
theorem sfspsDelta_apply {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (L_h χ : ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    sfspsDelta A L_h χ γ k = χ * (L_h + ‖A‖ ^ 2 / γ k) := by rfl

/-- Uniform lower bound `χ * L_h ≤ δ_k` when `0 < χ` and `0 < γ_k`. -/
theorem mul_le_sfspsDelta {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    {L_h χ : ℝ} {γ : ℕ → ℝ} (hχ : 0 < χ) {k : ℕ} (hγk : 0 < γ k) :
    χ * L_h ≤ sfspsDelta A L_h χ γ k := by
  rw [sfspsDelta_def, mul_add]
  exact le_add_of_nonneg_right (by positivity)

/-- Strict positivity `0 < δ_k` when `0 < L_h`, `0 < χ`, and `0 < γ_k`. -/
theorem sfspsDelta_pos {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    {L_h χ : ℝ} {γ : ℕ → ℝ} (hL : 0 < L_h) (hχ : 0 < χ) {k : ℕ} (hγk : 0 < γ k) :
    0 < sfspsDelta A L_h χ γ k :=
  (mul_pos hχ hL).trans_le (mul_le_sfspsDelta A hχ hγk)

/-- Under `IsSFSPSSchedule γ`, `0 < L_h`, and `1 < χ`, the step sizes `1 / δ_k` are nonsummable. -/
theorem not_summable_one_div_sfspsDelta {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    {L_h χ : ℝ} {γ : ℕ → ℝ} (hL : 0 < L_h) (hχ : 1 < χ) (hγ : IsSFSPSSchedule γ) :
    ¬ Summable (fun k ↦ 1 / sfspsDelta A L_h χ γ k) := by
  have hχ_pos : 0 < χ := zero_lt_one.trans hχ
  have hγ0_pos : 0 < γ 0 := hγ.pos 0
  set C : ℝ := χ * (L_h * γ 0 + ‖A‖ ^ 2)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  intro hsum
  have hbound : ∀ k, γ k / C ≤ 1 / sfspsDelta A L_h χ γ k := fun k ↦ by
    have hγk : 0 < γ k := hγ.pos k
    have hδk : 0 < sfspsDelta A L_h χ γ k := sfspsDelta_pos A hL hχ_pos hγk
    have hle : γ k * sfspsDelta A L_h χ γ k ≤ C := by
      have h1 : sfspsDelta A L_h χ γ k * γ k = χ * (L_h * γ k + ‖A‖ ^ 2) := by
        rw [sfspsDelta_def]
        field_simp [hγk.ne']
      rw [mul_comm, h1]
      dsimp only [C]
      gcongr
      exact hγ.le_zero k
    exact (div_le_div_iff₀ hC_pos hδk).2 (by simpa only [one_mul] using hle)
  have hsum_div : Summable (fun k ↦ γ k / C) :=
    Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hγ.pos k).le hC_pos.le) hbound hsum
  have hsum_γ : Summable γ := by
    simpa only [div_mul_cancel₀ _ hC_pos.ne'] using hsum_div.mul_right C
  exact hγ.not_summable hsum_γ

end ScheduleAndStepsize

/-! ### S-FSPS orbit and optimality properties -/

section SFSPSOrbit

/-- Predicate asserting that sequences `(x, y, z, θ)` are generated by the S-FSPS algorithm
with smoothing schedule `γ`, over-relaxation parameter `χ > 1`, and gradient-Lipschitz bound
`L_h > 0`. -/
structure IsSFSPSOrbit {n p s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (f : EuclideanSpace ℝ (Fin p) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (L_h χ : ℝ) (γ : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin p))
    (z : ℕ → EuclideanSpace ℝ (Fin s))
    (θ : ℕ → ℝ) : Prop where
  /-- Smoothing schedule conditions on `{γ_k}`. -/
  schedule : IsSFSPSSchedule γ
  /-- Over-relaxation parameter satisfies `1 < χ`. -/
  one_lt_chi : 1 < χ
  /-- Initial fractional parameter satisfies `0 < θ_0`. -/
  theta_zero_pos : 0 < θ 0
  /-- Positive Lipschitz upper bound `0 < L_h`. -/
  L_h_pos : 0 < L_h
  /-- Feasibility of the initial primal iterate `x^0 ∈ S`. -/
  x_zero_mem : x 0 ∈ S
  /-- Denominator subgradient selection `y^{k+1} ∈ ∂f(K x^k)`. -/
  y_succ_mem : ∀ k, y (k + 1) ∈ TauCeti.subdifferential (innerₗ _) f (K (x k))
  /-- Projected proximal-gradient primal update for `x^{k+1}`. -/
  x_succ_eq : ∀ k, x (k + 1) = Optimization.metricProj S
    (x k + (θ k / sfspsDelta A L_h χ γ k) • K.adjoint (y (k + 1)) -
      (1 / sfspsDelta A L_h χ γ k) • gradient h (x k) -
      (1 / sfspsDelta A L_h χ γ k) • A.adjoint (z k))
  /-- Dual proximal update `z^{k+1} = prox_{g^* / γ_k}(A x^{k+1} / γ_k)`. -/
  z_succ_eq : ∀ k, z (k + 1) =
    VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ _) g)
      (Real.toNNReal (γ k))⁻¹ ((γ k)⁻¹ • A (x (k + 1)))
  /-- Fractional ratio update `θ_{k+1} = Ψ(x^{k+1}, z^{k+1}; γ_k) / f(K x^{k+1})`. -/
  theta_succ_eq : ∀ k, θ (k + 1) =
    smoothedPotentialReal A g h (x (k + 1)) (z (k + 1)) (γ k) / (f (K (x (k + 1)))).toReal

theorem isSFSPSOrbit_def {n p s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (f : EuclideanSpace ℝ (Fin p) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (L_h χ : ℝ) (γ : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin p))
    (z : ℕ → EuclideanSpace ℝ (Fin s))
    (θ : ℕ → ℝ) :
    IsSFSPSOrbit S A K g f h L_h χ γ x y z θ =
      (IsSFSPSSchedule γ ∧ 1 < χ ∧ 0 < θ 0 ∧ 0 < L_h ∧ x 0 ∈ S ∧
        (∀ k, y (k + 1) ∈ TauCeti.subdifferential (innerₗ _) f (K (x k))) ∧
        (∀ k, x (k + 1) = Optimization.metricProj S
          (x k + (θ k / sfspsDelta A L_h χ γ k) • K.adjoint (y (k + 1)) -
            (1 / sfspsDelta A L_h χ γ k) • gradient h (x k) -
            (1 / sfspsDelta A L_h χ γ k) • A.adjoint (z k))) ∧
        (∀ k, z (k + 1) =
          VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ _) g)
            (Real.toNNReal (γ k))⁻¹ ((γ k)⁻¹ • A (x (k + 1)))) ∧
        (∀ k, θ (k + 1) =
          smoothedPotentialReal A g h (x (k + 1)) (z (k + 1)) (γ k) /
            (f (K (x (k + 1)))).toReal)) := by
  ext
  exact ⟨fun o ↦ ⟨o.1, o.2, o.3, o.4, o.5, o.6, o.7, o.8, o.9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

@[simp, grind =]
theorem isSFSPSOrbit_iff {n p s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {f : EuclideanSpace ℝ (Fin p) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)}
    {θ : ℕ → ℝ} :
    IsSFSPSOrbit S A K g f h L_h χ γ x y z θ ↔
      IsSFSPSSchedule γ ∧ 1 < χ ∧ 0 < θ 0 ∧ 0 < L_h ∧ x 0 ∈ S ∧
        (∀ k, y (k + 1) ∈ TauCeti.subdifferential (innerₗ _) f (K (x k))) ∧
        (∀ k, x (k + 1) = Optimization.metricProj S
          (x k + (θ k / sfspsDelta A L_h χ γ k) • K.adjoint (y (k + 1)) -
            (1 / sfspsDelta A L_h χ γ k) • gradient h (x k) -
            (1 / sfspsDelta A L_h χ γ k) • A.adjoint (z k))) ∧
        (∀ k, z (k + 1) =
          VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ _) g)
            (Real.toNNReal (γ k))⁻¹ ((γ k)⁻¹ • A (x (k + 1)))) ∧
        (∀ k, θ (k + 1) =
          smoothedPotentialReal A g h (x (k + 1)) (z (k + 1)) (γ k) /
            (f (K (x (k + 1)))).toReal) :=
  ⟨fun o ↦ ⟨o.1, o.2, o.3, o.4, o.5, o.6, o.7, o.8, o.9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

section OrbitProperties

variable {n p s : ℕ}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
  {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
  {g : EuclideanSpace ℝ (Fin s) → EReal}
  {f : EuclideanSpace ℝ (Fin p) → EReal}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {L_h χ : ℝ} {γ : ℕ → ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)}
  {y : ℕ → EuclideanSpace ℝ (Fin p)}
  {z : ℕ → EuclideanSpace ℝ (Fin s)}
  {θ : ℕ → ℝ}

/-- Every primal iterate `x^k` of an S-FSPS orbit belongs to `S` when `S` is closed and convex. -/
theorem IsSFSPSOrbit.x_mem (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) :
    ∀ k, x k ∈ S
  | 0 => hOrbit.x_zero_mem
  | k + 1 => by
      rw [hOrbit.x_succ_eq k]
      exact Optimization.metricProj_mem ⟨x 0, hOrbit.x_zero_mem⟩ hS_cl hS_conv _

/-- Positivity of `δ_k` along any S-FSPS orbit. -/
theorem IsSFSPSOrbit.delta_pos (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ) (k : ℕ) :
    0 < sfspsDelta A L_h χ γ k :=
  sfspsDelta_pos A hOrbit.L_h_pos (zero_lt_one.trans hOrbit.one_lt_chi) (hOrbit.schedule.pos k)

/-- Moreau-gradient identity `z^{k+1} = ∇g_{γ_k}(A x^{k+1})` along any S-FSPS orbit. -/
theorem IsSFSPSOrbit.z_succ_eq_gradient_moreauYosida
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (k : ℕ) :
    z (k + 1) = gradient
      (fun u ↦ (TauCeti.moreauYosida g (Real.toNNReal (γ k)) u).toReal) (A (x (k + 1))) := by
  have hγk : 0 < γ k := hOrbit.schedule.pos k
  have hγ_nn : 0 < Real.toNNReal (γ k) := Real.toNNReal_pos.2 hγk
  have heq := proximalOp_fenchelConjugate_eq_gradient_toReal_moreauYosida
    hg_prop hg_conv hg_lsc hγ_nn (A (x (k + 1)))
  rw [Real.coe_toNNReal (γ k) hγk.le] at heq
  rw [hOrbit.z_succ_eq k, heq]

/-- Normal-cone optimality inclusion for the `x^{k+1}` projection step of S-FSPS:
`-δ_k (x^{k+1} - x^k) - A^* z^k - ∇h(x^k) + θ_k K^* y^{k+1} ∈ N_S(x^{k+1})`. -/
theorem IsSFSPSOrbit.normalCone_optimality
    (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) (k : ℕ) :
    -(sfspsDelta A L_h χ γ k • (x (k + 1) - x k)) - A.adjoint (z k) - gradient h (x k) +
      θ k • K.adjoint (y (k + 1)) ∈ Optimization.normalCone S (x (k + 1)) := by
  have hSne : S.Nonempty := ⟨x 0, hOrbit.x_zero_mem⟩
  have hδ : 0 < sfspsDelta A L_h χ γ k := hOrbit.delta_pos k
  set w := x k + (θ k / sfspsDelta A L_h χ γ k) • K.adjoint (y (k + 1)) -
    (1 / sfspsDelta A L_h χ γ k) • gradient h (x k) -
    (1 / sfspsDelta A L_h χ γ k) • A.adjoint (z k)
  have hx1 : x (k + 1) = Optimization.metricProj S w := hOrbit.x_succ_eq k
  have hmem : w - x (k + 1) ∈ Optimization.normalCone S (x (k + 1)) := by
    rw [Optimization.mem_normalCone_iff]
    refine ⟨hOrbit.x_mem hS_cl hS_conv (k + 1), fun u hu ↦ ?_⟩
    rw [hx1]
    exact Optimization.inner_sub_metricProj_le_zero hSne hS_cl hS_conv w hu
  have hsmul := Optimization.smul_mem_normalCone hδ.le hmem
  have hid : sfspsDelta A L_h χ γ k • (w - x (k + 1)) =
      -(sfspsDelta A L_h χ γ k • (x (k + 1) - x k)) - A.adjoint (z k) - gradient h (x k) +
        θ k • K.adjoint (y (k + 1)) := by
    dsimp only [w]
    rw [smul_sub, smul_sub, smul_sub, smul_add, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ hδ.ne', mul_one_div_cancel hδ.ne']
    module
  rwa [hid] at hsmul

/-- Variational inner-product bound for the `x^{k+1}` projection step against `x^k ∈ S`. -/
theorem IsSFSPSOrbit.inner_step_le (hOrbit : IsSFSPSOrbit S A K g f h L_h χ γ x y z θ)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) (k : ℕ) :
    ⟪A.adjoint (z k) + gradient h (x k), x (k + 1) - x k⟫_ℝ ≤
      θ k * ⟪K.adjoint (y (k + 1)), x (k + 1) - x k⟫_ℝ -
        sfspsDelta A L_h χ γ k * ‖x k - x (k + 1)‖ ^ 2 := by
  have hnc := (Optimization.mem_normalCone_iff.1
    (hOrbit.normalCone_optimality hS_cl hS_conv k)).2 (x k)
    (hOrbit.x_mem hS_cl hS_conv k)
  have hrev : x k - x (k + 1) = -(x (k + 1) - x k) := by abel
  rw [hrev, inner_neg_right, inner_add_left, inner_sub_left, inner_sub_left, inner_neg_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_sub_rev (x (k + 1)) (x k)] at hnc
  linarith [inner_add_left (𝕜 := ℝ) (A.adjoint (z k)) (gradient h (x k)) (x (k + 1) - x k)]

end OrbitProperties

end SFSPSOrbit

/-! ### Reduced composite full-splitting scheme and specialization from `f ≡ 1` -/

section ReducedScheme

/-- Predicate asserting that `(x, z)` is generated by the reduced variable-smoothing
full-splitting iteration for the nonconvex composite problem `min_{x ∈ S} g(Ax) + h(x)`. -/
structure IsReducedSFSPSOrbit {n s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (L_h χ : ℝ) (γ : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin s)) : Prop where
  /-- Smoothing schedule conditions on `{γ_k}`. -/
  schedule : IsSFSPSSchedule γ
  /-- Over-relaxation parameter satisfies `1 < χ`. -/
  one_lt_chi : 1 < χ
  /-- Positive Lipschitz upper bound `0 < L_h`. -/
  L_h_pos : 0 < L_h
  /-- Feasibility of the initial primal iterate `x^0 ∈ S`. -/
  x_zero_mem : x 0 ∈ S
  /-- Projected gradient primal update `x^{k+1} = Proj_S(x^k - (1 / δ_k) (∇h(x^k) + A^* z^k))`. -/
  x_succ_eq : ∀ k, x (k + 1) = Optimization.metricProj S
    (x k - (1 / sfspsDelta A L_h χ γ k) • (gradient h (x k) + A.adjoint (z k)))
  /-- Dual proximal update `z^{k+1} = prox_{g^* / γ_k}(A x^{k+1} / γ_k)`. -/
  z_succ_eq : ∀ k, z (k + 1) =
    VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ _) g)
      (Real.toNNReal (γ k))⁻¹ ((γ k)⁻¹ • A (x (k + 1)))

theorem isReducedSFSPSOrbit_def {n s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (L_h χ : ℝ) (γ : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (z : ℕ → EuclideanSpace ℝ (Fin s)) :
    IsReducedSFSPSOrbit S A g h L_h χ γ x z =
      (IsSFSPSSchedule γ ∧ 1 < χ ∧ 0 < L_h ∧ x 0 ∈ S ∧
        (∀ k, x (k + 1) = Optimization.metricProj S
          (x k - (1 / sfspsDelta A L_h χ γ k) • (gradient h (x k) + A.adjoint (z k)))) ∧
        (∀ k, z (k + 1) =
          VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ _) g)
            (Real.toNNReal (γ k))⁻¹ ((γ k)⁻¹ • A (x (k + 1))))) := by
  ext
  exact ⟨fun o ↦ ⟨o.1, o.2, o.3, o.4, o.5, o.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

@[simp, grind =]
theorem isReducedSFSPSOrbit_iff {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)} :
    IsReducedSFSPSOrbit S A g h L_h χ γ x z ↔
      IsSFSPSSchedule γ ∧ 1 < χ ∧ 0 < L_h ∧ x 0 ∈ S ∧
        (∀ k, x (k + 1) = Optimization.metricProj S
          (x k - (1 / sfspsDelta A L_h χ γ k) • (gradient h (x k) + A.adjoint (z k)))) ∧
        (∀ k, z (k + 1) =
          VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ _) g)
            (Real.toNNReal (γ k))⁻¹ ((γ k)⁻¹ • A (x (k + 1)))) :=
  ⟨fun o ↦ ⟨o.1, o.2, o.3, o.4, o.5, o.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Every primal iterate `x^k` of a reduced S-FSPS orbit belongs to `S` when `S` is closed and
convex. -/
theorem IsReducedSFSPSOrbit.x_mem {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)}
    (hOrbit : IsReducedSFSPSOrbit S A g h L_h χ γ x z)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) :
    ∀ k, x k ∈ S
  | 0 => hOrbit.x_zero_mem
  | k + 1 => by
      rw [hOrbit.x_succ_eq k]
      exact Optimization.metricProj_mem ⟨x 0, hOrbit.x_zero_mem⟩ hS_cl hS_conv _

/-- Exact primal-dual lifted stationarity for the composite problem `min_{x ∈ S} g(Ax) + h(x)`:
`x̄ ∈ S`, `z̄ ∈ ∂g(Ax̄)`, and `0 ∈ ∇h(x̄) + A^* z̄ + N_S(x̄)`. -/
def IsCompositeLiftedStationary {n s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x_bar : EuclideanSpace ℝ (Fin n))
    (z_bar : EuclideanSpace ℝ (Fin s)) : Prop :=
  x_bar ∈ S ∧
    z_bar ∈ TauCeti.subdifferential (innerₗ _) g (A x_bar) ∧
    ∃ ξ ∈ Optimization.normalCone S x_bar, gradient h x_bar + A.adjoint z_bar + ξ = 0

theorem isCompositeLiftedStationary_def {n s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x_bar : EuclideanSpace ℝ (Fin n))
    (z_bar : EuclideanSpace ℝ (Fin s)) :
    IsCompositeLiftedStationary S A g h x_bar z_bar =
      (x_bar ∈ S ∧
        z_bar ∈ TauCeti.subdifferential (innerₗ _) g (A x_bar) ∧
        ∃ ξ ∈ Optimization.normalCone S x_bar, gradient h x_bar + A.adjoint z_bar + ξ = 0) := by
  rfl

@[simp, grind =]
theorem isCompositeLiftedStationary_iff {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_bar : EuclideanSpace ℝ (Fin n)}
    {z_bar : EuclideanSpace ℝ (Fin s)} :
    IsCompositeLiftedStationary S A g h x_bar z_bar ↔
      x_bar ∈ S ∧
        z_bar ∈ TauCeti.subdifferential (innerₗ _) g (A x_bar) ∧
        ∃ ξ ∈ Optimization.normalCone S x_bar, gradient h x_bar + A.adjoint z_bar + ξ = 0 := by
  rfl

/-- Exact stationarity for the composite problem `min_{x ∈ S} g(Ax) + h(x)`:
`0 ∈ ∇h(x̄) + A^* ∂g(Ax̄) + N_S(x̄)`. -/
def IsCompositeStationary {n s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x_bar : EuclideanSpace ℝ (Fin n)) : Prop :=
  x_bar ∈ S ∧
    ∃ z_bar ∈ TauCeti.subdifferential (innerₗ _) g (A x_bar),
      ∃ ξ ∈ Optimization.normalCone S x_bar, gradient h x_bar + A.adjoint z_bar + ξ = 0

theorem isCompositeStationary_def {n s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x_bar : EuclideanSpace ℝ (Fin n)) :
    IsCompositeStationary S A g h x_bar =
      (x_bar ∈ S ∧
        ∃ z_bar ∈ TauCeti.subdifferential (innerₗ _) g (A x_bar),
          ∃ ξ ∈ Optimization.normalCone S x_bar, gradient h x_bar + A.adjoint z_bar + ξ = 0) := by
  rfl

@[simp, grind =]
theorem isCompositeStationary_iff {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_bar : EuclideanSpace ℝ (Fin n)} :
    IsCompositeStationary S A g h x_bar ↔
      x_bar ∈ S ∧
        ∃ z_bar ∈ TauCeti.subdifferential (innerₗ _) g (A x_bar),
          ∃ ξ ∈ Optimization.normalCone S x_bar, gradient h x_bar + A.adjoint z_bar + ξ = 0 := by
  rfl

/-- Composite lifted stationarity implies composite stationarity. -/
theorem IsCompositeLiftedStationary.toStationary {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_bar : EuclideanSpace ℝ (Fin n)}
    {z_bar : EuclideanSpace ℝ (Fin s)}
    (hstat : IsCompositeLiftedStationary S A g h x_bar z_bar) :
    IsCompositeStationary S A g h x_bar :=
  ⟨hstat.1, z_bar, hstat.2.1, hstat.2.2⟩

private theorem subdifferential_const_ereal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (u : E) :
    TauCeti.subdifferential (innerₗ E) (fun _ ↦ (c : EReal)) u = {0} := by
  ext v
  simp only [TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv x' ↦ by simp [hv]⟩
  have hstep := hv (u + v)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hstep
  have h0 : ‖v‖ ^ 2 ≤ 0 := by linarith
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg ‖v‖)))

private theorem subdifferential_one_ereal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    TauCeti.subdifferential (innerₗ E) (fun _ ↦ (1 : EReal)) u = {0} := by
  simpa only [EReal.coe_one] using subdifferential_const_ereal (1 : ℝ) u

/-- When `f ≡ 1`, every S-FSPS orbit reduces to a reduced composite S-FSPS orbit. -/
theorem IsSFSPSOrbit.toReduced_of_const_one {n p s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h χ : ℝ} {γ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {z : ℕ → EuclideanSpace ℝ (Fin s)}
    {θ : ℕ → ℝ}
    (hOrbit : IsSFSPSOrbit S A K g (fun _ ↦ (1 : EReal)) h L_h χ γ x y z θ) :
    IsReducedSFSPSOrbit S A g h L_h χ γ x z := by
  refine ⟨hOrbit.schedule, hOrbit.one_lt_chi, hOrbit.L_h_pos, hOrbit.x_zero_mem, fun k ↦ ?_,
    hOrbit.z_succ_eq⟩
  have hy0 : y (k + 1) = 0 := by
    have hmem := hOrbit.y_succ_mem k
    rwa [subdifferential_one_ereal, Set.mem_singleton_iff] at hmem
  rw [hOrbit.x_succ_eq k, hy0, map_zero, smul_zero, add_zero, smul_add, sub_sub]

/-- Uniqueness of the deterministic reduced S-FSPS orbit given initial state `(x^0, z^0)`. -/
theorem IsReducedSFSPSOrbit.unique {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h χ : ℝ} {γ : ℕ → ℝ}
    {x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin n)}
    {z₁ z₂ : ℕ → EuclideanSpace ℝ (Fin s)}
    (ho₁ : IsReducedSFSPSOrbit S A g h L_h χ γ x₁ z₁)
    (ho₂ : IsReducedSFSPSOrbit S A g h L_h χ γ x₂ z₂)
    (hx0 : x₁ 0 = x₂ 0) (hz0 : z₁ 0 = z₂ 0) :
    x₁ = x₂ ∧ z₁ = z₂ := by
  have hxz : ∀ k, x₁ k = x₂ k ∧ z₁ k = z₂ k := by
    intro k
    induction k with
    | zero => exact ⟨hx0, hz0⟩
    | succ k ih =>
        have hx_eq : x₁ (k + 1) = x₂ (k + 1) := by
          rw [ho₁.x_succ_eq k, ho₂.x_succ_eq k, ih.1, ih.2]
        have hz_eq : z₁ (k + 1) = z₂ (k + 1) := by
          rw [ho₁.z_succ_eq k, ho₂.z_succ_eq k, hx_eq]
        exact ⟨hx_eq, hz_eq⟩
  exact ⟨funext fun k ↦ (hxz k).1, funext fun k ↦ (hxz k).2⟩

/-- When `f ≡ 1`, limiting lifted stationarity coincides with composite stationarity. -/
theorem isLimitingLiftedStationary_const_one_iff {n p s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x_bar : EuclideanSpace ℝ (Fin n)} :
    IsLimitingLiftedStationary S A K g (fun _ ↦ (1 : EReal)) h x_bar ↔
      IsCompositeStationary S A g h x_bar := by
  rw [isLimitingLiftedStationary_iff_normalCone, isCompositeStationary_iff]
  simp only [subdifferential_one_ereal, Set.mem_singleton_iff, exists_eq_left, map_zero,
    smul_zero, sub_zero, zero_lt_one, EReal.toReal_one, one_smul, true_and]
  refine ⟨fun ⟨hx, vg, hvg, ξ, hξ, heq⟩ ↦ ⟨hx, vg, hvg, ξ, hξ, ?_⟩,
    fun ⟨hx, vg, hvg, ξ, hξ, heq⟩ ↦ ⟨hx, vg, hvg, ξ, hξ, ?_⟩⟩ <;>
    (rw [← heq]; abel_nf)

end ReducedScheme

end Papers.arxiv_2608_20859

end
