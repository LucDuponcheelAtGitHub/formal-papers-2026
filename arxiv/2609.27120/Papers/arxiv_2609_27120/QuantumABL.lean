module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Razo and Eliahu Cohen, "Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its
Implications", arXiv:2609.27120 (v1), https://arxiv.org/abs/2609.27120v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Papers.arxiv_2609_27120.Operator

import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Quantum Rank-One ABL Reduction, Born/Bayes Limits, and Degenerate Counterexamples

This module formalizes Section 3 ("The Quantum Selection") and the Born-rule and ABL–Bayes limits
of Section 9 ("Discussion and Scope") of `arXiv:2609.27120v1`:

1. Rank-one orthonormal-basis projectors `rankOneProjector`, their measurement family
   `rankOneMeasurement` (`QuantumInformation.IsProjectiveMeasurement`), and basis Born weights
   `bornProbBasis`, bridged to `QuantumInformation.bornFinsupp` and `QuantumInformation.bornProb`.
2. The pure-state Aharonov–Bergmann–Lebowitz (ABL) rule `ablPureProb`, polar-coordinate state
   expansions `phaseState`, explicit phase cancellation in $\langle\phi|\hat P_n|\psi\rangle$, and
   Proposition `ablPureProb_rankOneMeasurement` identifying the rank-one ABL distribution with
   `dbciOperator`.
3. The general density-operator and positive-effect Lüders ABL formulation `ablLudersProb`,
   establishing $\mathrm{Tr}(E P_x \rho P_x) = \langle x|\rho|x\rangle\langle x|E|x\rangle$,
   positivity and normalization, and reduction to `dbciOperator` without normalizing the effect $E$.
4. Section 9 single-boundary limits: recovery of the Born distribution under uniform/identity
   effects (`ablLudersProb_smul_one`, `ablPureProb_rankOneMeasurement_const_bwd`, and summing over
   final basis states `sum_luders_basis_eq_bornFinsupp`) and identification of rank-one ABL with
   Bayes' rule (`ablLudersProb_eq_bayesianUpdate`).
5. Failure of the reduction on degenerate projectors: coherent cross-term cancellation in rank-$2$
   projectors (`exists_degenerate_coherent_ablPureProb_ne_dbciOperator`), incoherent diagonal
   non-factorization on rank-$2^1$ two-qubit stabilizer syndrome projectors `syndromeMeasurement` on
   `QuantumInformation.QubitSpace 2` (`exists_syndrome_diagonal_ablLudersProb_ne_dbciOperator`),
   and the equal-rank scalar-effect exception
   (`ablLudersProb_eq_dbciOperator_of_equal_rank_scalar_effect`).

## Main declarations

- `Papers.arxiv_2609_27120.rankOneProjector`,
  `Papers.arxiv_2609_27120.rankOneMeasurement`,
  `Papers.arxiv_2609_27120.isProjectiveMeasurement_rankOneMeasurement`,
  `Papers.arxiv_2609_27120.bornProbBasis`: rank-one projective measurements and basis Born
  weights.
- `Papers.arxiv_2609_27120.ablPureProb`,
  `Papers.arxiv_2609_27120.phaseState`,
  `Papers.arxiv_2609_27120.inner_phaseState_rankOneProjector`,
  `Papers.arxiv_2609_27120.ablPureProb_rankOneMeasurement`,
  `Papers.arxiv_2609_27120.ablPureProb_phaseState`: pure-state ABL rule, phase
  cancellation, and DBCI reduction.
- `Papers.arxiv_2609_27120.ablLudersProb`,
  `Papers.arxiv_2609_27120.trace_mul_rankOneProjector_mul_rankOneProjector`,
  `Papers.arxiv_2609_27120.ablLudersProb_rankOneMeasurement`,
  `Papers.arxiv_2609_27120.ablLudersProb_rankOne_pure`: general density-operator and
  positive-effect Lüders ABL reduction.
- `Papers.arxiv_2609_27120.ablLudersProb_smul_one`,
  `Papers.arxiv_2609_27120.sum_luders_basis_eq_bornFinsupp`,
  `Papers.arxiv_2609_27120.ablPureProb_rankOneMeasurement_const_bwd`,
  `Papers.arxiv_2609_27120.ablLudersProb_eq_bayesianUpdate`: Section 9 Born-rule and
  ABL–Bayes identifications.
- `Papers.arxiv_2609_27120.exists_degenerate_coherent_ablPureProb_ne_dbciOperator`,
  `Papers.arxiv_2609_27120.syndromeMeasurement`,
  `Papers.arxiv_2609_27120.isProjectiveMeasurement_syndromeMeasurement`,
  `Papers.arxiv_2609_27120.exists_syndrome_diagonal_ablLudersProb_ne_dbciOperator`,
  `Papers.arxiv_2609_27120.ablLudersProb_eq_dbciOperator_of_equal_rank_scalar_effect`,
  `Papers.arxiv_2609_27120.exists_abl_rankOne_and_born_bayes_witness`: degenerate-projector
  counterexamples, equal-rank scalar exception, and joint intended-domain witness.

## Source correspondence

In `main.tex` (`arXiv:2609.27120v1`):
- Section 3:
  `rankOneProjector`, `rankOneMeasurement`, `isProjectiveMeasurement_rankOneMeasurement`,
  `bornProbBasis`, `ablPureProb`, `phaseState`, `inner_basis_phaseState`,
  `bornProbBasis_phaseState`, `isNormalizedState_phaseState`, `exists_phase_representation`.
- Proposition 7:
  `inner_rankOneProjector`, `norm_sq_inner_rankOneProjector`, `ablPureProb_rankOneMeasurement`,
  `inner_phaseState_rankOneProjector`, `ablPureProb_phaseState`.
- Density-operator / Lüders past-quantum-state extension:
  `ablLudersProb`, `isProbDist_ablLudersProb`,
  `trace_mul_rankOneProjector_mul_rankOneProjector`, `re_trace_luders_rankOneProjector`,
  `ablLudersProb_rankOneMeasurement`, `ablLudersProb_rankOne_pure`.
- Remark 8 & Remark 9:
  `exists_degenerate_coherent_ablPureProb_ne_dbciOperator`, `syndromeMeasurement`,
  `isProjectiveMeasurement_syndromeMeasurement`, `trace_syndromeMeasurement`,
  `exists_syndrome_diagonal_ablLudersProb_ne_dbciOperator`,
  `ablLudersProb_eq_dbciOperator_of_equal_rank_scalar_effect`.
- Section 9 (Born rule and Bayes' rule ABL limits):
  `ablLudersProb_smul_one`, `sum_luders_basis_eq_bornFinsupp`,
  `ablPureProb_rankOneMeasurement_const_bwd`, `ablLudersProb_eq_bayesianUpdate`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27120

open ProbabilityTheory
open scoped BigOperators InnerProductSpace ComplexOrder

section RankOneBasis

variable {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rank-one projector $\hat P_x = |b_x\rangle\langle b_x| : H \to_{\mathbb{C}} H$ onto the $x$-th
vector of an orthonormal basis `b`. -/
@[expose]
def rankOneProjector (b : OrthonormalBasis X ℂ H) (x : X) : H →ₗ[ℂ] H :=
  (InnerProductSpace.rankOne ℂ (b x) (b x) : H →ₗ[ℂ] H)

/-- Definitional unfolding of `rankOneProjector`. -/
lemma rankOneProjector_def (b : OrthonormalBasis X ℂ H) (x : X) :
    rankOneProjector b x = (InnerProductSpace.rankOne ℂ (b x) (b x) : H →ₗ[ℂ] H) :=
  rfl

/-- Action of `rankOneProjector b x` on a state vector $\psi \in H$. -/
@[simp, grind =]
lemma rankOneProjector_apply (b : OrthonormalBasis X ℂ H) (x : X) (ψ : H) :
    rankOneProjector b x ψ = ⟪b x, ψ⟫_ℂ • b x := by
  rw [rankOneProjector_def]
  exact InnerProductSpace.rankOne_apply (b x) (b x) ψ

/-- Every rank-one basis projector is symmetric (`LinearMap.IsSymmetric`). -/
lemma isSymmetric_rankOneProjector (b : OrthonormalBasis X ℂ H) (x : X) :
    (rankOneProjector b x).IsSymmetric := by
  intro u v
  simp only [rankOneProjector_apply, inner_smul_left, inner_smul_right]
  rw [← inner_conj_symm u (b x)]
  ring

/-- Distinct rank-one basis projectors multiply to zero. -/
lemma rankOneProjector_mul_of_ne (b : OrthonormalBasis X ℂ H) {x y : X} (hxy : x ≠ y) :
    rankOneProjector b x * rankOneProjector b y = 0 := by
  ext ψ
  change rankOneProjector b x (rankOneProjector b y ψ) = 0
  rw [rankOneProjector_apply, rankOneProjector_apply, inner_smul_right,
    b.orthonormal.2 hxy, mul_zero, zero_smul]

/-- The rank-one projectors of an orthonormal basis sum to the identity operator. -/
lemma sum_rankOneProjector (b : OrthonormalBasis X ℂ H) :
    ∑ x : X, rankOneProjector b x = 1 := by
  ext ψ
  simp only [LinearMap.sum_apply, rankOneProjector_apply, b.sum_repr']
  rfl

/-- The finitely supported projective measurement family associated with an orthonormal basis
`b`. -/
@[expose]
def rankOneMeasurement (b : OrthonormalBasis X ℂ H) : X →₀ (H →ₗ[ℂ] H) :=
  Finsupp.equivFunOnFinite.symm (rankOneProjector b)

/-- Definitional unfolding of `rankOneMeasurement`. -/
lemma rankOneMeasurement_def (b : OrthonormalBasis X ℂ H) :
    rankOneMeasurement b = Finsupp.equivFunOnFinite.symm (rankOneProjector b) :=
  rfl

/-- Pointwise operator evaluation of `rankOneMeasurement b`. -/
@[simp, grind =]
lemma rankOneMeasurement_apply (b : OrthonormalBasis X ℂ H) (x : X) :
    rankOneMeasurement b x = rankOneProjector b x :=
  rfl

/-- Basis Born weight $p_\psi(x) = |\langle b_x, \psi\rangle|^2$ relative to an orthonormal basis
`b`. -/
@[expose]
def bornProbBasis (b : OrthonormalBasis X ℂ H) (ψ : H) (x : X) : ℝ :=
  ‖⟪b x, ψ⟫_ℂ‖ ^ 2

/-- Definitional unfolding of `bornProbBasis`. -/
lemma bornProbBasis_def (b : OrthonormalBasis X ℂ H) (ψ : H) :
    bornProbBasis b ψ = fun x ↦ ‖⟪b x, ψ⟫_ℂ‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `bornProbBasis`. -/
@[simp, grind =]
lemma bornProbBasis_apply (b : OrthonormalBasis X ℂ H) (ψ : H) (x : X) :
    bornProbBasis b ψ x = ‖⟪b x, ψ⟫_ℂ‖ ^ 2 :=
  rfl

/-- Every basis Born weight is nonnegative. -/
lemma bornProbBasis_nonneg (b : OrthonormalBasis X ℂ H) (ψ : H) (x : X) :
    0 ≤ bornProbBasis b ψ x :=
  sq_nonneg _

/-- By Parseval's identity, the basis Born weights sum to $\|\psi\|^2$. -/
lemma sum_bornProbBasis_eq_norm_sq (b : OrthonormalBasis X ℂ H) (ψ : H) :
    ∑ x : X, bornProbBasis b ψ x = ‖ψ‖ ^ 2 := by
  have hsum := b.sum_sq_norm_inner_right ψ
  simpa only [bornProbBasis_apply] using hsum

/-- `bornProbBasis b ψ` is a probability distribution if and only if $\psi$ is normalized. -/
theorem isProbDist_bornProbBasis_iff (b : OrthonormalBasis X ℂ H) (ψ : H) :
    IsProbDist (bornProbBasis b ψ) ↔ QuantumInformation.IsNormalizedState ψ := by
  rw [isProbDist_iff, QuantumInformation.isNormalizedState_iff, sum_bornProbBasis_eq_norm_sq]
  refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun hnorm ↦ ⟨bornProbBasis_nonneg b ψ, by rw [hnorm, one_pow]⟩⟩
  exact (sq_eq_sq₀ (norm_nonneg ψ) zero_le_one).mp (by simpa using hsum)

/-- Every normalized state has a probability distribution of basis Born weights. -/
lemma isProbDist_bornProbBasis_of_normalized (b : OrthonormalBasis X ℂ H) {ψ : H}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    IsProbDist (bornProbBasis b ψ) :=
  (isProbDist_bornProbBasis_iff b ψ).mpr hψ

/-- In the standard basis `EuclideanSpace.basisFun X ℂ`, `bornProbBasis` coincides with
`QuantumInformation.bornProb`. -/
theorem bornProbBasis_basisFun (ψ : EuclideanSpace ℂ X) :
    bornProbBasis (EuclideanSpace.basisFun X ℂ) ψ = QuantumInformation.bornProb ψ := by
  ext x
  rw [bornProbBasis_apply, QuantumInformation.bornProb_apply,
    ← (EuclideanSpace.basisFun X ℂ).repr_apply_apply ψ x, EuclideanSpace.basisFun_repr]

section FiniteDim

variable [FiniteDimensional ℂ H]

/-- Every rank-one basis projector is a self-adjoint projection (`IsStarProjection`). -/
lemma isStarProjection_rankOneProjector (b : OrthonormalBasis X ℂ H) (x : X) :
    IsStarProjection (rankOneProjector b x) := by
  rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
  refine ⟨?_, isSymmetric_rankOneProjector b x⟩
  ext ψ
  change rankOneProjector b x (rankOneProjector b x ψ) = rankOneProjector b x ψ
  rw [rankOneProjector_apply, rankOneProjector_apply, inner_smul_right, b.inner_eq_one x, mul_one]

/-- Every rank-one basis projector is positive (`LinearMap.IsPositive`). -/
lemma isPositive_rankOneProjector (b : OrthonormalBasis X ℂ H) (x : X) :
    (rankOneProjector b x).IsPositive :=
  (LinearMap.isStarProjection_iff_isSymmetricProjection.mp
    (isStarProjection_rankOneProjector b x)).isPositive

/-- Every rank-one basis projector has algebraic trace $1$. -/
lemma trace_rankOneProjector (b : OrthonormalBasis X ℂ H) (x : X) :
    LinearMap.trace ℂ H (rankOneProjector b x) = 1 := by
  rw [rankOneProjector_def, QuantumInformation.trace_rankOne_self_eq_norm_sq,
    b.orthonormal.1 x, Complex.ofReal_one, one_pow]

/-- An orthonormal basis induces a genuine `QuantumInformation.IsProjectiveMeasurement`. -/
theorem isProjectiveMeasurement_rankOneMeasurement (b : OrthonormalBasis X ℂ H) :
    QuantumInformation.IsProjectiveMeasurement (rankOneMeasurement b) := by
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  refine ⟨fun u ↦ isStarProjection_rankOneProjector b u,
    fun u v huv ↦ rankOneProjector_mul_of_ne b huv, ?_⟩
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simpa only [rankOneMeasurement_apply] using sum_rankOneProjector b

/-- For any operator $\rho$, `QuantumInformation.bornFinsupp ρ (rankOneMeasurement b) x` equals
$\mathrm{Re}\,\langle b_x, \rho\,b_x\rangle$. -/
theorem bornFinsupp_rankOneMeasurement (b : OrthonormalBasis X ℂ H) (ρ : H →ₗ[ℂ] H) (x : X) :
    QuantumInformation.bornFinsupp ρ (rankOneMeasurement b) x = (⟪b x, ρ (b x)⟫_ℂ).re := by
  rw [QuantumInformation.bornFinsupp_apply, rankOneMeasurement_apply, rankOneProjector_def,
    QuantumInformation.trace_mul_rankOne_self]

/-- For a pure rank-one operator $|\psi\rangle\langle\psi|$, `QuantumInformation.bornFinsupp` on
`rankOneMeasurement b` recovers `bornProbBasis b ψ`. -/
theorem bornFinsupp_rankOneMeasurement_rankOne (b : OrthonormalBasis X ℂ H) (ψ : H) (x : X) :
    QuantumInformation.bornFinsupp (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)
        (rankOneMeasurement b) x =
      bornProbBasis b ψ x := by
  rw [bornFinsupp_rankOneMeasurement, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm ψ (b x),
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, bornProbBasis_apply]

end FiniteDim

end RankOneBasis

section PureABL

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pure-state Aharonov–Bergmann–Lebowitz (ABL) probability for an intermediate projective
measurement `P`, pre-selected state $\psi$, and post-selected state $\phi$:
$P_{\mathrm{ABL}}(u) = |\langle\phi|\hat P_u|\psi\rangle|^2 /
\sum_j |\langle\phi|\hat P_j|\psi\rangle|^2$. -/
@[expose]
def ablPureProb {U : Type*} [Fintype U] (P : U →₀ (H →ₗ[ℂ] H)) (ψ φ : H) (u : U) : ℝ :=
  ‖⟪φ, P u ψ⟫_ℂ‖ ^ 2 / ∑ j : U, ‖⟪φ, P j ψ⟫_ℂ‖ ^ 2

/-- Definitional unfolding of `ablPureProb`. -/
lemma ablPureProb_def {U : Type*} [Fintype U] (P : U →₀ (H →ₗ[ℂ] H)) (ψ φ : H) :
    ablPureProb P ψ φ =
      fun u ↦ ‖⟪φ, P u ψ⟫_ℂ‖ ^ 2 / ∑ j : U, ‖⟪φ, P j ψ⟫_ℂ‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `ablPureProb`. -/
@[simp, grind =]
lemma ablPureProb_apply {U : Type*} [Fintype U] (P : U →₀ (H →ₗ[ℂ] H)) (ψ φ : H) (u : U) :
    ablPureProb P ψ φ u = ‖⟪φ, P u ψ⟫_ℂ‖ ^ 2 / ∑ j : U, ‖⟪φ, P j ψ⟫_ℂ‖ ^ 2 :=
  rfl

/-- Every coordinate of `ablPureProb` is nonnegative. -/
lemma ablPureProb_nonneg {U : Type*} [Fintype U] (P : U →₀ (H →ₗ[ℂ] H)) (ψ φ : H) (u : U) :
    0 ≤ ablPureProb P ψ φ u :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When the ABL denominator is positive, `ablPureProb P ψ φ` is a probability distribution. -/
theorem isProbDist_ablPureProb {U : Type*} [Fintype U] (P : U →₀ (H →ₗ[ℂ] H)) (ψ φ : H)
    (hZ : 0 < ∑ j : U, ‖⟪φ, P j ψ⟫_ℂ‖ ^ 2) :
    IsProbDist (ablPureProb P ψ φ) := by
  refine isProbDist_iff.mpr ⟨ablPureProb_nonneg P ψ φ, ?_⟩
  simp_rw [ablPureProb_apply, ← Finset.sum_div]
  exact div_self hZ.ne'

/-- When `P` sums to $1$ and $\langle\phi, \psi\rangle \ne 0$, the pure-state ABL denominator is
strictly positive. -/
lemma sum_norm_sq_inner_pos_of_isProjectiveMeasurement [FiniteDimensional ℂ H]
    {U : Type*} [Fintype U] {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P)
    {ψ φ : H} (hinner : ⟪φ, ψ⟫_ℂ ≠ 0) :
    0 < ∑ j : U, ‖⟪φ, P j ψ⟫_ℂ‖ ^ 2 := by
  have hsum : ∑ j : U, ⟪φ, P j ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
    rw [← inner_sum, ← LinearMap.sum_apply, hP.sum_univ_eq_one]
    rfl
  have hex : ∃ j : U, ⟪φ, P j ψ⟫_ℂ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hinner (hsum.symm.trans (Finset.sum_eq_zero fun j _ ↦ hnone j))
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩

/-- For a rank-one basis projector $\hat P_x = |b_x\rangle\langle b_x|$,
$\langle\phi, \hat P_x \psi\rangle = \langle\phi, b_x\rangle\langle b_x, \psi\rangle$. -/
lemma inner_rankOneProjector [Fintype X] (b : OrthonormalBasis X ℂ H) (x : X) (ψ φ : H) :
    ⟪φ, rankOneProjector b x ψ⟫_ℂ = ⟪φ, b x⟫_ℂ * ⟪b x, ψ⟫_ℂ := by
  rw [rankOneProjector_apply, inner_smul_right, mul_comm]

/-- Squared modulus of the transition amplitude across a rank-one basis projector factors into the
product of the forward and backward basis Born weights. -/
theorem norm_sq_inner_rankOneProjector [Fintype X] (b : OrthonormalBasis X ℂ H) (x : X)
    (ψ φ : H) :
    ‖⟪φ, rankOneProjector b x ψ⟫_ℂ‖ ^ 2 = bornProbBasis b ψ x * bornProbBasis b φ x := by
  rw [inner_rankOneProjector, norm_mul, mul_pow, bornProbBasis_apply, bornProbBasis_apply,
    mul_comm, ← inner_conj_symm (b x) φ, RCLike.norm_conj]

/-- **Proposition (ABL Rank-One Reduction)**: for arbitrary pure boundary states $\psi, \phi \in H$
and any rank-one basis measurement `rankOneMeasurement b`, the ABL probability distribution equals
`dbciOperator (bornProbBasis b ψ) (bornProbBasis b φ)`. -/
theorem ablPureProb_rankOneMeasurement [Fintype X] (b : OrthonormalBasis X ℂ H) (ψ φ : H) :
    ablPureProb (rankOneMeasurement b) ψ φ =
      dbciOperator (bornProbBasis b ψ) (bornProbBasis b φ) := by
  ext x
  simp only [ablPureProb_apply, dbciOperator_apply, rankOneMeasurement_apply,
    norm_sq_inner_rankOneProjector]

/-- Nonvanishing of the rank-one pure-state ABL denominator is equivalent to overlapping support of
the forward and backward basis Born distributions. -/
theorem sum_norm_sq_inner_rankOneProjector_pos_iff [Fintype X] (b : OrthonormalBasis X ℂ H)
    (ψ φ : H) :
    (0 < ∑ j : X, ‖⟪φ, rankOneProjector b j ψ⟫_ℂ‖ ^ 2) ↔
      (Function.support (bornProbBasis b ψ) ∩ Function.support (bornProbBasis b φ)).Nonempty := by
  simp_rw [norm_sq_inner_rankOneProjector]
  exact sum_mul_pos_iff_nonempty_inter_support (bornProbBasis_nonneg b ψ)
    (bornProbBasis_nonneg b φ)

/-- Quantum state constructed in polar form $|\psi\rangle = \sum_x e^{i \alpha_x}
\sqrt{p(x)}\,|b_x\rangle$ relative to an orthonormal basis `b`. -/
@[expose]
def phaseState [Fintype X] (b : OrthonormalBasis X ℂ H) (α p : X → ℝ) : H :=
  ∑ x : X, (Complex.exp (Complex.I * (α x : ℂ)) * (Real.sqrt (p x) : ℂ)) • b x

/-- Definitional unfolding of `phaseState`. -/
lemma phaseState_def [Fintype X] (b : OrthonormalBasis X ℂ H) (α p : X → ℝ) :
    phaseState b α p =
      ∑ x : X, (Complex.exp (Complex.I * (α x : ℂ)) * (Real.sqrt (p x) : ℂ)) • b x :=
  rfl

/-- Coordinate inner product $\langle b_x, \psi\rangle$ of a polar `phaseState`. -/
@[simp, grind =]
lemma inner_basis_phaseState [Fintype X] (b : OrthonormalBasis X ℂ H) (α p : X → ℝ) (x : X) :
    ⟪b x, phaseState b α p⟫_ℂ = Complex.exp (Complex.I * (α x : ℂ)) * (Real.sqrt (p x) : ℂ) := by
  rw [phaseState_def, inner_sum]
  rw [Finset.sum_eq_single x]
  · rw [inner_smul_right, b.inner_eq_one x, mul_one]
  · intro y _ hyx
    rw [inner_smul_right, b.orthonormal.2 hyx.symm, mul_zero]
  · intro hx
    exact False.elim (hx (Finset.mem_univ x))

/-- For any nonnegative weight function $p$, `bornProbBasis b (phaseState b α p) = p`. -/
theorem bornProbBasis_phaseState [Fintype X] (b : OrthonormalBasis X ℂ H) (α : X → ℝ)
    {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) :
    bornProbBasis b (phaseState b α p) = p := by
  ext x
  rw [bornProbBasis_apply, inner_basis_phaseState, norm_mul, Complex.norm_exp_I_mul_ofReal,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hp x)]

/-- A polar state `phaseState b α p` built from a probability distribution $p$ is normalized. -/
theorem isNormalizedState_phaseState [Fintype X] (b : OrthonormalBasis X ℂ H) (α : X → ℝ)
    {p : X → ℝ} (hp : IsProbDist p) :
    QuantumInformation.IsNormalizedState (phaseState b α p) := by
  rw [← isProbDist_bornProbBasis_iff b, bornProbBasis_phaseState b α hp.nonneg]
  exact hp

/-- Every state $\psi \in H$ admits a polar phase representation
$\psi = \sum_x e^{i\alpha_x}\sqrt{p_\psi(x)}\,|b_x\rangle$. -/
theorem exists_phase_representation [Fintype X] (b : OrthonormalBasis X ℂ H) (ψ : H) :
    ∃ α : X → ℝ, ψ = phaseState b α (bornProbBasis b ψ) := by
  refine ⟨fun x ↦ Complex.arg ⟪b x, ψ⟫_ℂ, ?_⟩
  rw [phaseState_def]
  conv_lhs => rw [← b.sum_repr' ψ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  have hnorm : Real.sqrt (bornProbBasis b ψ x) = ‖⟪b x, ψ⟫_ℂ‖ := by
    rw [bornProbBasis_apply, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm, mul_comm Complex.I, mul_comm (Complex.exp _), Complex.norm_mul_exp_arg_mul_I]

/-- Explicit phase-cancellation identity in the proof of the rank-one ABL reduction (whenever
$0 \le p_{\mathrm{fwd}}(n)$):
$\langle\phi|\hat P_n|\psi\rangle = e^{i(\alpha_n - \beta_n)}\sqrt{p_{\mathrm{fwd}}(n)
p_{\mathrm{bwd}}(n)}$. -/
theorem inner_phaseState_rankOneProjector [Fintype X] (b : OrthonormalBasis X ℂ H)
    (α β pfwd pbwd : X → ℝ) {n : X} (hfwd : 0 ≤ pfwd n) :
    ⟪phaseState b β pbwd, rankOneProjector b n (phaseState b α pfwd)⟫_ℂ =
      Complex.exp (Complex.I * ((α n - β n : ℝ) : ℂ)) *
        (Real.sqrt (pfwd n * pbwd n) : ℂ) := by
  rw [inner_rankOneProjector, inner_basis_phaseState, ← inner_conj_symm (phaseState b β pbwd) (b n),
    inner_basis_phaseState, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal]
  have hsqrt : (Real.sqrt (pbwd n) : ℂ) * (Real.sqrt (pfwd n) : ℂ) =
      (Real.sqrt (pfwd n * pbwd n) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_comm (Real.sqrt (pbwd n)), ← Real.sqrt_mul hfwd]
  calc
    Complex.exp (-Complex.I * (β n : ℂ)) * (Real.sqrt (pbwd n) : ℂ) *
        (Complex.exp (Complex.I * (α n : ℂ)) * (Real.sqrt (pfwd n) : ℂ))
      = (Complex.exp (Complex.I * (α n : ℂ)) * Complex.exp (-Complex.I * (β n : ℂ))) *
          ((Real.sqrt (pbwd n) : ℂ) * (Real.sqrt (pfwd n) : ℂ)) := by ring
    _ = Complex.exp (Complex.I * ((α n - β n : ℝ) : ℂ)) *
          (Real.sqrt (pfwd n * pbwd n) : ℂ) := by
        rw [← Complex.exp_add, hsqrt]
        congr 2
        push_cast
        ring

/-- For polar boundary states `phaseState b α pfwd` and `phaseState b β pbwd` with nonnegative
weights, the rank-one ABL distribution equals `dbciOperator pfwd pbwd` identically (independent of
all phases $\alpha, \beta$). -/
theorem ablPureProb_phaseState [Fintype X] (b : OrthonormalBasis X ℂ H) (α β : X → ℝ)
    {pfwd pbwd : X → ℝ} (hfwd : ∀ x, 0 ≤ pfwd x) (hbwd : ∀ x, 0 ≤ pbwd x) :
    ablPureProb (rankOneMeasurement b) (phaseState b α pfwd) (phaseState b β pbwd) =
      dbciOperator pfwd pbwd := by
  rw [ablPureProb_rankOneMeasurement, bornProbBasis_phaseState b α hfwd,
    bornProbBasis_phaseState b β hbwd]

end PureABL

section LudersABL

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- General density-operator and positive-effect Lüders ABL probability:
$P_{\mathrm{ABL}}(u) = \mathrm{Re}\,\mathrm{Tr}(E P_u \rho P_u) /
\sum_j \mathrm{Re}\,\mathrm{Tr}(E P_j \rho P_j)$. -/
@[expose]
def ablLudersProb {U : Type*} [Fintype U] (P : U →₀ (H →ₗ[ℂ] H)) (ρ E : H →ₗ[ℂ] H)
    (u : U) : ℝ :=
  (LinearMap.trace ℂ H (E * P u * ρ * P u)).re /
    ∑ j : U, (LinearMap.trace ℂ H (E * P j * ρ * P j)).re

/-- Definitional unfolding of `ablLudersProb`. -/
lemma ablLudersProb_def {U : Type*} [Fintype U] (P : U →₀ (H →ₗ[ℂ] H)) (ρ E : H →ₗ[ℂ] H) :
    ablLudersProb P ρ E = fun u ↦
      (LinearMap.trace ℂ H (E * P u * ρ * P u)).re /
        ∑ j : U, (LinearMap.trace ℂ H (E * P j * ρ * P j)).re :=
  rfl

/-- Pointwise evaluation of `ablLudersProb`. -/
@[simp, grind =]
lemma ablLudersProb_apply {U : Type*} [Fintype U] (P : U →₀ (H →ₗ[ℂ] H)) (ρ E : H →ₗ[ℂ] H)
    (u : U) :
    ablLudersProb P ρ E u =
      (LinearMap.trace ℂ H (E * P u * ρ * P u)).re /
        ∑ j : U, (LinearMap.trace ℂ H (E * P j * ρ * P j)).re :=
  rfl

/-- Conjugating a positive linear operator by a symmetric operator yields a positive operator. -/
lemma isPositive_conj_symmetric {S ρ : H →ₗ[ℂ] H} (hS : S.IsSymmetric) (hρ : ρ.IsPositive) :
    (S * ρ * S).IsPositive := by
  refine ⟨fun u v ↦ ?_, fun x ↦ ?_⟩
  · calc
      ⟪(S * ρ * S) u, v⟫_ℂ = ⟪S (ρ (S u)), v⟫_ℂ := rfl
      _ = ⟪ρ (S u), S v⟫_ℂ := hS (ρ (S u)) v
      _ = ⟪S u, ρ (S v)⟫_ℂ := hρ.isSymmetric (S u) (S v)
      _ = ⟪u, S (ρ (S v))⟫_ℂ := hS u (ρ (S v))
      _ = ⟪u, (S * ρ * S) v⟫_ℂ := rfl
  · calc
      (0 : ℝ) ≤ RCLike.re ⟪ρ (S x), S x⟫_ℂ := hρ.re_inner_nonneg_left (S x)
      _ = RCLike.re ⟪S (ρ (S x)), x⟫_ℂ := by rw [← hS (ρ (S x)) x]
      _ = RCLike.re ⟪(S * ρ * S) x, x⟫_ℂ := rfl

section FiniteDim

variable [FiniteDimensional ℂ H]

/-- When $P_u$ is symmetric and $\rho, E$ are positive, $\mathrm{Tr}(E P_u \rho P_u)$ is real and
nonnegative. -/
lemma re_trace_luders_nonneg {P_u ρ E : H →ₗ[ℂ] H}
    (hPu : P_u.IsSymmetric) (hρ : ρ.IsPositive) (hE : E.IsPositive) :
    0 ≤ (LinearMap.trace ℂ H (E * P_u * ρ * P_u)).re := by
  have hconj : (P_u * ρ * P_u).IsPositive := isPositive_conj_symmetric hPu hρ
  rw [mul_assoc E P_u ρ, mul_assoc E (P_u * ρ) P_u]
  exact QuantumInformation.re_trace_mul_nonneg_of_isPositive hE hconj

/-- For a projective measurement `P`, positive $\rho$ and $E$, and nonzero post-selection
probability, `ablLudersProb P ρ E` is a probability distribution. -/
theorem isProbDist_ablLudersProb {U : Type*} [Fintype U] {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {ρ E : H →ₗ[ℂ] H}
    (hρ : ρ.IsPositive) (hE : E.IsPositive)
    (hZ : 0 < ∑ j : U, (LinearMap.trace ℂ H (E * P j * ρ * P j)).re) :
    IsProbDist (ablLudersProb P ρ E) := by
  refine isProbDist_iff.mpr ⟨fun u ↦ ?_, ?_⟩
  · exact div_nonneg (re_trace_luders_nonneg (hP.isSymmetric u) hρ hE) hZ.le
  · simp_rw [ablLudersProb_apply, ← Finset.sum_div]
    exact div_self hZ.ne'

/-- **Rank-one trace factorization** (past-quantum-state identity): for any linear operators
$\rho, E : H \to_{\mathbb{C}} H$ and rank-one projector $\hat P_x = |b_x\rangle\langle b_x|$,
$\mathrm{Tr}(E \hat P_x \rho \hat P_x) =
\langle b_x, \rho\,b_x\rangle\langle b_x, E\,b_x\rangle$. -/
theorem trace_mul_rankOneProjector_mul_rankOneProjector [Fintype X] (b : OrthonormalBasis X ℂ H)
    (x : X) (ρ E : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (E * rankOneProjector b x * ρ * rankOneProjector b x) =
      ⟪b x, ρ (b x)⟫_ℂ * ⟪b x, E (b x)⟫_ℂ := by
  have hmid : (rankOneProjector b x * ρ * rankOneProjector b x : H →ₗ[ℂ] H) =
      ⟪b x, ρ (b x)⟫_ℂ • rankOneProjector b x := by
    ext v
    change rankOneProjector b x (ρ (rankOneProjector b x v)) =
      ⟪b x, ρ (b x)⟫_ℂ • rankOneProjector b x v
    simp only [rankOneProjector_apply, map_smul, smul_smul]
    ring_nf
  calc
    LinearMap.trace ℂ H (E * rankOneProjector b x * ρ * rankOneProjector b x)
      = LinearMap.trace ℂ H (E * (rankOneProjector b x * ρ * rankOneProjector b x)) := by
          simp only [mul_assoc]
    _ = LinearMap.trace ℂ H (E * (⟪b x, ρ (b x)⟫_ℂ • rankOneProjector b x)) := by rw [hmid]
    _ = ⟪b x, ρ (b x)⟫_ℂ * LinearMap.trace ℂ H (E * rankOneProjector b x) := by
          rw [mul_smul_comm, map_smul, smul_eq_mul]
    _ = ⟪b x, ρ (b x)⟫_ℂ * ⟪b x, E (b x)⟫_ℂ := by
          rw [rankOneProjector_def, QuantumInformation.trace_mul_rankOne_self]

/-- On positive operators $\rho, E$, the real part of $\mathrm{Tr}(E \hat P_x \rho \hat P_x)$
factors as the product of real diagonal expectations $\mathrm{Re}\langle b_x, \rho\,b_x\rangle$
and $\mathrm{Re}\langle b_x, E\,b_x\rangle$. -/
theorem re_trace_luders_rankOneProjector [Fintype X] (b : OrthonormalBasis X ℂ H) (x : X)
    {ρ E : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) (hE : E.IsPositive) :
    (LinearMap.trace ℂ H (E * rankOneProjector b x * ρ * rankOneProjector b x)).re =
      (⟪b x, ρ (b x)⟫_ℂ).re * (⟪b x, E (b x)⟫_ℂ).re := by
  have hρ_im : (⟪b x, ρ (b x)⟫_ℂ).im = 0 :=
    (Complex.nonneg_iff.mp (hρ.inner_nonneg_right (b x))).2.symm
  have hE_im : (⟪b x, E (b x)⟫_ℂ).im = 0 :=
    (Complex.nonneg_iff.mp (hE.inner_nonneg_right (b x))).2.symm
  rw [trace_mul_rankOneProjector_mul_rankOneProjector, Complex.mul_re, hρ_im, hE_im, mul_zero,
    sub_zero]

/-- **Rank-one Lüders ABL reduction**: for an arbitrary positive operator $\rho$ (in particular any
density operator) and positive post-selection effect $E$, the Lüders ABL rule for
`rankOneMeasurement b` equals `dbciOperator` applied to the forward Born weights
`bornFinsupp ρ (rankOneMeasurement b)` and backward effect diagonal weights
$x \mapsto \mathrm{Re}\langle b_x, E\,b_x\rangle$. -/
theorem ablLudersProb_rankOneMeasurement [Fintype X] (b : OrthonormalBasis X ℂ H)
    {ρ E : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) (hE : E.IsPositive) :
    ablLudersProb (rankOneMeasurement b) ρ E =
      dbciOperator (fun x ↦ QuantumInformation.bornFinsupp ρ (rankOneMeasurement b) x)
        (fun x ↦ (⟪b x, E (b x)⟫_ℂ).re) := by
  ext x
  simp only [ablLudersProb_apply, dbciOperator_apply, rankOneMeasurement_apply,
    re_trace_luders_rankOneProjector b _ hρ hE, bornFinsupp_rankOneMeasurement]

/-- The Lüders ABL rule for pure rank-one operators $\rho = |\psi\rangle\langle\psi|$ and
$E = |\phi\rangle\langle\phi|$ with symmetric measurement operators recovers `ablPureProb`. -/
theorem ablLudersProb_rankOne_pure {U : Type*} [Fintype U] {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : ∀ u, (P u).IsSymmetric) (ψ φ : H) :
    ablLudersProb P (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)
        (InnerProductSpace.rankOne ℂ φ φ : H →ₗ[ℂ] H) =
      ablPureProb P ψ φ := by
  have hterm : ∀ u : U,
      (LinearMap.trace ℂ H ((InnerProductSpace.rankOne ℂ φ φ : H →ₗ[ℂ] H) * P u *
        (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) * P u)).re = ‖⟪φ, P u ψ⟫_ℂ‖ ^ 2 := by
    intro u
    have hcomp : P u * (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) * P u =
        (InnerProductSpace.rankOne ℂ (P u ψ) (P u ψ) : H →ₗ[ℂ] H) := by
      ext v
      change P u (InnerProductSpace.rankOne ℂ ψ ψ (P u v)) =
        InnerProductSpace.rankOne ℂ (P u ψ) (P u ψ) v
      rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul, ← hP u ψ v]
    have htr : LinearMap.trace ℂ H ((InnerProductSpace.rankOne ℂ φ φ : H →ₗ[ℂ] H) *
        (P u * (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) * P u)) =
        ((‖⟪φ, P u ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hcomp, QuantumInformation.trace_mul_rankOne_self, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm (P u ψ) φ,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hassoc : (InnerProductSpace.rankOne ℂ φ φ : H →ₗ[ℂ] H) * P u *
        (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) * P u =
        (InnerProductSpace.rankOne ℂ φ φ : H →ₗ[ℂ] H) *
          (P u * (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) * P u) := by
      simp only [mul_assoc]
    rw [hassoc, htr, Complex.ofReal_re]
  ext u
  simp only [ablLudersProb_apply, ablPureProb_apply, hterm]

end FiniteDim

end LudersABL

section BornAndBayesLimits

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- When the post-selection effect is a positive scalar multiple of the identity $E = c\,I$
($c > 0$), the Lüders ABL rule for any projective measurement `P` reduces to the normalized Born
weights of $\rho$. -/
theorem ablLudersProb_smul_one_of_isPositive {U : Type*} [Fintype U] {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) (ρ : H →ₗ[ℂ] H)
    {c : ℝ} (hc : 0 < c) :
    ablLudersProb P ρ ((c : ℂ) • (1 : H →ₗ[ℂ] H)) =
      normalizeWeight (fun u ↦ QuantumInformation.bornFinsupp ρ P u) := by
  have hterm : ∀ u : U,
      (LinearMap.trace ℂ H (((c : ℂ) • (1 : H →ₗ[ℂ] H)) * P u * ρ * P u)).re =
        c * QuantumInformation.bornFinsupp ρ P u := fun u ↦ by
    have hidem : P u * P u = P u := (hP.isStarProjection u).isIdempotentElem.eq
    calc
      (LinearMap.trace ℂ H (((c : ℂ) • (1 : H →ₗ[ℂ] H)) * P u * ρ * P u)).re
        = (LinearMap.trace ℂ H ((c : ℂ) • (P u * ρ * P u))).re := by
            simp only [smul_mul_assoc, one_mul]
      _ = ((c : ℂ) * LinearMap.trace ℂ H (P u * ρ * P u)).re := by rw [map_smul, smul_eq_mul]
      _ = ((c : ℂ) * LinearMap.trace ℂ H (ρ * (P u * P u))).re := by
            congr 2
            rw [LinearMap.trace_mul_comm, ← mul_assoc, LinearMap.trace_mul_comm ℂ ρ, mul_assoc]
      _ = c * QuantumInformation.bornFinsupp ρ P u := by
            rw [hidem, Complex.re_ofReal_mul, QuantumInformation.bornFinsupp_apply]
  ext u
  simp_rw [ablLudersProb_apply, normalizeWeight_apply, hterm, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

/-- **Born Rule Limit**: for any density operator $\rho$, any projective measurement `P`, and an
uninformative post-selection effect proportional to the identity $E = c\,I$ ($c > 0$), the ABL
distribution recovers `QuantumInformation.bornFinsupp ρ P`. -/
theorem ablLudersProb_smul_one {U : Type*} [Fintype U] {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) {c : ℝ} (hc : 0 < c) :
    ablLudersProb P ρ ((c : ℂ) • (1 : H →ₗ[ℂ] H)) =
      fun u ↦ QuantumInformation.bornFinsupp ρ P u := by
  rw [ablLudersProb_smul_one_of_isPositive hP ρ hc]
  ext u
  have hsum : ∑ y : U, QuantumInformation.bornFinsupp ρ P y = 1 := by
    rw [← Finsupp.sum_fintype (QuantumInformation.bornFinsupp ρ P) (fun _ r ↦ r) (fun _ ↦ rfl)]
    exact hρ.bornFinsupp_sum_eq_one hP
  rw [normalizeWeight_apply, hsum, div_one]

/-- Summing the unnormalized Lüders joint weights over a complete orthonormal basis of final
states expresses indifference to post-selection and returns the forward Born probability. -/
theorem sum_luders_basis_eq_bornFinsupp {Y U : Type*} [Fintype Y]
    (e : OrthonormalBasis Y ℂ H) {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) (ρ : H →ₗ[ℂ] H)
    (u : U) :
    ∑ y : Y, (LinearMap.trace ℂ H (rankOneProjector e y * P u * ρ * P u)).re =
      QuantumInformation.bornFinsupp ρ P u := by
  have hsum : ∑ y : Y, (LinearMap.trace ℂ H (rankOneProjector e y * P u * ρ * P u)).re =
      (LinearMap.trace ℂ H ((∑ y : Y, rankOneProjector e y) * P u * ρ * P u)).re := by
    simp_rw [Finset.sum_mul, map_sum, Complex.re_sum]
  rw [hsum, sum_rankOneProjector, one_mul, LinearMap.trace_mul_comm ℂ (P u * ρ),
    ← mul_assoc, (hP.isStarProjection u).isIdempotentElem.eq, LinearMap.trace_mul_comm ℂ (P u),
    QuantumInformation.bornFinsupp_apply]

/-- **ABL–Bayes Rule**: for a rank-one basis measurement `rankOneMeasurement b`, reading the forward
Born probabilities $P(x) = \langle b_x | \rho | b_x\rangle$ as the prior and the backward effect
weights $P(F \mid x) = \langle b_x | E | b_x\rangle$ as the final-event likelihood identifies the
Lüders ABL distribution with `bayesianUpdate`. -/
theorem ablLudersProb_eq_bayesianUpdate [Fintype X] (b : OrthonormalBasis X ℂ H)
    {ρ E : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) (hE : E.IsPositive) :
    ablLudersProb (rankOneMeasurement b) ρ E =
      bayesianUpdate (fun x ↦ (⟪b x, E (b x)⟫_ℂ).re)
        (fun x ↦ QuantumInformation.bornFinsupp ρ (rankOneMeasurement b) x) := by
  rw [ablLudersProb_rankOneMeasurement b hρ hE, dbciOperator_comm, bayesianUpdate_eq_dbciOperator]

end BornAndBayesLimits

section PureBornLimit

/-- For pure states on a rank-one basis measurement, a post-selection state $\phi$ with constant
nonzero Born weight recovers the forward Born probabilities `bornProbBasis b ψ`. -/
theorem ablPureProb_rankOneMeasurement_const_bwd {X H : Type*} [Fintype X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : OrthonormalBasis X ℂ H)
    {ψ φ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    {c : ℝ} (hc : c ≠ 0) (hbwd : ∀ x, bornProbBasis b φ x = c) :
    ablPureProb (rankOneMeasurement b) ψ φ = bornProbBasis b ψ := by
  rw [ablPureProb_rankOneMeasurement, show bornProbBasis b φ = fun _ ↦ c from funext hbwd,
    dbciOperator_const_right hc,
    normalizeWeight_eq_of_isProbDist (isProbDist_bornProbBasis_of_normalized b hψ)]

end PureBornLimit

section DegenerateFailure

private noncomputable def fin3Basis : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  EuclideanSpace.basisFun (Fin 3) ℂ

/-- Two-outcome projective measurement on $\mathbb{C}^3$ consisting of a rank-$2$ projector on
`true` and a rank-$1$ projector on `false`. -/
@[expose]
def degenerateFin3Measurement :
    Bool →₀ (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
  Finsupp.equivFunOnFinite.symm fun b ↦
    if b then
      rankOneProjector (EuclideanSpace.basisFun (Fin 3) ℂ) 0 +
        rankOneProjector (EuclideanSpace.basisFun (Fin 3) ℂ) 1
    else
      rankOneProjector (EuclideanSpace.basisFun (Fin 3) ℂ) 2

@[simp, grind =]
private lemma degenerateFin3Measurement_apply (b : Bool) :
    degenerateFin3Measurement b =
      if b then rankOneProjector fin3Basis 0 + rankOneProjector fin3Basis 1
      else rankOneProjector fin3Basis 2 :=
  rfl

private lemma isStarProjection_degFin3 (b : Bool) :
    IsStarProjection (degenerateFin3Measurement b) := by
  rw [degenerateFin3Measurement_apply]
  cases b
  · exact isStarProjection_rankOneProjector fin3Basis 2
  · have hp0 : IsStarProjection (rankOneProjector fin3Basis 0) :=
      isStarProjection_rankOneProjector fin3Basis 0
    have hp1 : IsStarProjection (rankOneProjector fin3Basis 1) :=
      isStarProjection_rankOneProjector fin3Basis 1
    have horth : rankOneProjector fin3Basis 0 * rankOneProjector fin3Basis 1 = 0 :=
      rankOneProjector_mul_of_ne fin3Basis (by decide)
    simpa using hp0.add hp1 horth

private lemma isProjectiveMeasurement_degenerateFin3Measurement :
    QuantumInformation.IsProjectiveMeasurement degenerateFin3Measurement := by
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  refine ⟨fun u ↦ isStarProjection_degFin3 u, fun u v huv ↦ ?_, ?_⟩
  · have h02 : rankOneProjector fin3Basis 0 * rankOneProjector fin3Basis 2 = 0 :=
      rankOneProjector_mul_of_ne fin3Basis (by decide)
    have h12 : rankOneProjector fin3Basis 1 * rankOneProjector fin3Basis 2 = 0 :=
      rankOneProjector_mul_of_ne fin3Basis (by decide)
    have h20 : rankOneProjector fin3Basis 2 * rankOneProjector fin3Basis 0 = 0 :=
      rankOneProjector_mul_of_ne fin3Basis (by decide)
    have h21 : rankOneProjector fin3Basis 2 * rankOneProjector fin3Basis 1 = 0 :=
      rankOneProjector_mul_of_ne fin3Basis (by decide)
    cases u <;> cases v
    · exact absurd rfl huv
    · simp only [degenerateFin3Measurement_apply, Bool.false_eq_true, ↓reduceIte, mul_add,
        h20, h21, add_zero]
    · simp only [degenerateFin3Measurement_apply, Bool.false_eq_true, ↓reduceIte, add_mul,
        h02, h12, add_zero]
    · exact absurd rfl huv
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_bool]
    simp only [degenerateFin3Measurement_apply, Bool.false_eq_true, ↓reduceIte]
    rw [← Fin.sum_univ_three (rankOneProjector fin3Basis)]
    exact sum_rankOneProjector fin3Basis

/-- **Coherent degeneracy counterexample** (Remark "Where the reduction fails"): for a degenerate
rank-$2$ projective measurement on $\mathbb{C}^3$, coherent cross-terms inside the rank-$2$
eigenspace cancel in `ablPureProb`, violating reduction to `dbciOperator` of the forward and
backward outcome probabilities even when both denominators are strictly positive. -/
theorem exists_degenerate_coherent_ablPureProb_ne_dbciOperator :
    ∃ (P : Bool →₀ (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)))
      (ψ φ : EuclideanSpace ℂ (Fin 3)),
      QuantumInformation.IsProjectiveMeasurement P ∧
        QuantumInformation.IsNormalizedState ψ ∧ QuantumInformation.IsNormalizedState φ ∧
        (0 < ∑ u : Bool, ‖⟪φ, P u ψ⟫_ℂ‖ ^ 2) ∧
        (0 < ∑ u : Bool,
          QuantumInformation.bornFinsupp (InnerProductSpace.rankOne ℂ ψ ψ :
            EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) P u *
          QuantumInformation.bornFinsupp (InnerProductSpace.rankOne ℂ φ φ :
            EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) P u) ∧
        ablPureProb P ψ φ ≠
          dbciOperator
            (fun u ↦ QuantumInformation.bornFinsupp (InnerProductSpace.rankOne ℂ ψ ψ :
              EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) P u)
            (fun u ↦ QuantumInformation.bornFinsupp (InnerProductSpace.rankOne ℂ φ φ :
              EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) P u) := by
  let invS3 : ℂ := ((Real.sqrt 3)⁻¹ : ℝ)
  let ψ : EuclideanSpace ℂ (Fin 3) := invS3 • (fin3Basis 0 + fin3Basis 1 + fin3Basis 2)
  let φ : EuclideanSpace ℂ (Fin 3) := invS3 • (fin3Basis 0 - fin3Basis 1 + fin3Basis 2)
  have hinv_sq : ((Real.sqrt 3)⁻¹ : ℝ) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hcoord_ψ : ∀ i : Fin 3, ⟪fin3Basis i, ψ⟫_ℂ = invS3 := fun i ↦ by
    dsimp [ψ]
    rw [inner_smul_right, inner_add_right, inner_add_right]
    fin_cases i <;>
      simp [fin3Basis.orthonormal.1, fin3Basis.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
        fin3Basis.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2),
        fin3Basis.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0),
        fin3Basis.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2),
        fin3Basis.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
        fin3Basis.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
  have hcoord_φ : ∀ i : Fin 3, ⟪fin3Basis i, φ⟫_ℂ = if i = 1 then -invS3 else invS3 := fun i ↦ by
    dsimp [φ]
    rw [inner_smul_right, inner_add_right, inner_sub_right]
    fin_cases i <;>
      simp [fin3Basis.orthonormal.1, fin3Basis.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
        fin3Basis.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2),
        fin3Basis.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0),
        fin3Basis.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2),
        fin3Basis.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
        fin3Basis.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
  have hnorm_invS3 : ‖invS3‖ ^ 2 = 1 / 3 := by
    dsimp [invS3]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      hinv_sq]
  have hψ_norm : QuantumInformation.IsNormalizedState ψ := by
    rw [← isProbDist_bornProbBasis_iff fin3Basis ψ, isProbDist_iff]
    refine ⟨bornProbBasis_nonneg fin3Basis ψ, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [bornProbBasis_apply, hcoord_ψ, hnorm_invS3]
    norm_num
  have hφ_norm : QuantumInformation.IsNormalizedState φ := by
    rw [← isProbDist_bornProbBasis_iff fin3Basis φ, isProbDist_iff]
    refine ⟨bornProbBasis_nonneg fin3Basis φ, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [bornProbBasis_apply, hcoord_φ, Fin.isValue]
    norm_num [hnorm_invS3]
  have hinner_true : ⟪φ, degenerateFin3Measurement true ψ⟫_ℂ = 0 := by
    simp only [degenerateFin3Measurement_apply, ↓reduceIte, LinearMap.add_apply, inner_add_right,
      inner_rankOneProjector, hcoord_ψ]
    rw [← inner_conj_symm φ (fin3Basis 0), ← inner_conj_symm φ (fin3Basis 1),
      hcoord_φ 0, hcoord_φ 1]
    simp [invS3]
  have hinner_false : ‖⟪φ, degenerateFin3Measurement false ψ⟫_ℂ‖ ^ 2 = 1 / 9 := by
    simp only [degenerateFin3Measurement_apply, Bool.false_eq_true, ↓reduceIte,
      norm_sq_inner_rankOneProjector, bornProbBasis_apply, hcoord_ψ, hcoord_φ]
    norm_num [hnorm_invS3]
  have hP := isProjectiveMeasurement_degenerateFin3Measurement
  have hre_invS3 : (starRingEnd ℂ invS3 * invS3).re = 1 / 3 := by
    dsimp [invS3]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, ← sq, hinv_sq]
  have hborn_ψ : ∀ u : Bool,
      QuantumInformation.bornFinsupp (InnerProductSpace.rankOne ℂ ψ ψ :
        EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) degenerateFin3Measurement u =
        if u then 2 / 3 else 1 / 3 := fun u ↦ by
    rw [QuantumInformation.bornFinsupp_apply, LinearMap.trace_mul_comm,
      QuantumInformation.trace_mul_rankOne_self]
    cases u
    · simp only [degenerateFin3Measurement_apply, Bool.false_eq_true, ↓reduceIte,
        rankOneProjector_apply, inner_smul_right, hcoord_ψ]
      rw [← inner_conj_symm ψ (fin3Basis 2), hcoord_ψ 2, mul_comm, hre_invS3]
    · simp only [degenerateFin3Measurement_apply, ↓reduceIte, LinearMap.add_apply, inner_add_right,
        rankOneProjector_apply, inner_smul_right, hcoord_ψ]
      rw [← inner_conj_symm ψ (fin3Basis 0), ← inner_conj_symm ψ (fin3Basis 1),
        hcoord_ψ 0, hcoord_ψ 1, Complex.add_re, mul_comm invS3 _, hre_invS3]
      norm_num
  have hborn_φ : ∀ u : Bool,
      QuantumInformation.bornFinsupp (InnerProductSpace.rankOne ℂ φ φ :
        EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) degenerateFin3Measurement u =
        if u then 2 / 3 else 1 / 3 := fun u ↦ by
    rw [QuantumInformation.bornFinsupp_apply, LinearMap.trace_mul_comm,
      QuantumInformation.trace_mul_rankOne_self]
    have hre_neg : (starRingEnd ℂ (-invS3) * (-invS3)).re = 1 / 3 := by
      simpa using hre_invS3
    cases u
    · simp only [degenerateFin3Measurement_apply, Bool.false_eq_true, ↓reduceIte,
        rankOneProjector_apply, inner_smul_right]
      rw [← inner_conj_symm φ (fin3Basis 2), hcoord_φ 2]
      simp only [Fin.isValue, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      rw [mul_comm, hre_invS3]
    · simp only [degenerateFin3Measurement_apply, ↓reduceIte, LinearMap.add_apply, inner_add_right,
        rankOneProjector_apply, inner_smul_right]
      rw [← inner_conj_symm φ (fin3Basis 0), ← inner_conj_symm φ (fin3Basis 1),
        hcoord_φ 0, hcoord_φ 1]
      simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
      rw [Complex.add_re, mul_comm invS3 _, mul_comm (-invS3) _, hre_invS3, hre_neg]
      norm_num
  refine ⟨degenerateFin3Measurement, ψ, φ, hP, hψ_norm, hφ_norm, ?_, ?_, fun heq ↦ ?_⟩
  · rw [Fintype.sum_bool, hinner_true, norm_zero, sq, zero_mul, hinner_false]
    norm_num
  · rw [Fintype.sum_bool]
    simp only [hborn_ψ, hborn_φ]
    norm_num
  · have htrue := congr_fun heq true
    simp only [ablPureProb_apply, dbciOperator_apply, Fintype.sum_bool, hinner_true, hborn_ψ,
      hborn_φ] at htrue
    norm_num at htrue

/-- Two-qubit parity stabilizer syndrome projective measurement associated with $Z_0 Z_1$ on
`QuantumInformation.QubitSpace 2` (projecting onto rank-$2^1 = 2$ parity subspaces). -/
@[expose]
def syndromeMeasurement :
    Bool →₀ (QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2) :=
  Finsupp.equivFunOnFinite.symm fun s ↦
    ((1 / 2 : ℝ) : ℂ) •
      (1 + (if s then (-1 : ℂ) else 1) •
        (QuantumInformation.pauliZOp (0 : Fin 2) * QuantumInformation.pauliZOp (1 : Fin 2)))

/-- Definitional unfolding of `syndromeMeasurement`. -/
lemma syndromeMeasurement_def :
    syndromeMeasurement = Finsupp.equivFunOnFinite.symm fun s ↦
      ((1 / 2 : ℝ) : ℂ) •
        (1 + (if s then (-1 : ℂ) else 1) •
          (QuantumInformation.pauliZOp (0 : Fin 2) * QuantumInformation.pauliZOp (1 : Fin 2))) :=
  rfl

/-- Pointwise operator evaluation of `syndromeMeasurement`. -/
lemma syndromeMeasurement_apply (s : Bool) :
    syndromeMeasurement s =
      ((1 / 2 : ℝ) : ℂ) •
        (1 + (if s then (-1 : ℂ) else 1) •
          (QuantumInformation.pauliZOp (0 : Fin 2) * QuantumInformation.pauliZOp (1 : Fin 2))) :=
  rfl

/-- Pointwise evaluation of `syndromeMeasurement` as a diagonal computational-basis projector. -/
lemma syndromeMeasurement_apply_eq_diagBasisOp (s : Bool) :
    syndromeMeasurement s =
      QuantumInformation.diagBasisOp
        (fun x : Fin 2 → Bool ↦ if xor (x 0) (x 1) = s then 1 else 0) := by
  ext ψ x
  rw [syndromeMeasurement_apply, LinearMap.smul_apply, PiLp.smul_apply, LinearMap.add_apply,
    PiLp.add_apply, LinearMap.smul_apply, PiLp.smul_apply, mul_apply_eq_comp,
    QuantumInformation.pauliZOp_apply, QuantumInformation.pauliZOp_apply,
    QuantumInformation.diagBasisOp_apply]
  change ((1 / 2 : ℝ) : ℂ) •
      (ψ.ofLp x + (if s then (-1 : ℂ) else 1) •
        ((QuantumInformation.bitSpin (x 0) : ℂ) *
          ((QuantumInformation.bitSpin (x 1) : ℂ) * ψ.ofLp x))) =
    ((if xor (x 0) (x 1) = s then (1 : ℝ) else 0 : ℝ) : ℂ) * ψ.ofLp x
  simp only [smul_eq_mul]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases s <;>
    simp <;> ring

/-- `syndromeMeasurement` is a genuine `QuantumInformation.IsProjectiveMeasurement`. -/
theorem isProjectiveMeasurement_syndromeMeasurement :
    QuantumInformation.IsProjectiveMeasurement syndromeMeasurement := by
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_, ?_⟩
  · rw [syndromeMeasurement_apply_eq_diagBasisOp,
      LinearMap.isStarProjection_iff_isSymmetricProjection]
    refine ⟨?_, QuantumInformation.isSymmetric_diagBasisOp _⟩
    rw [IsIdempotentElem]
    change QuantumInformation.diagBasisOp _ ∘ₗ QuantumInformation.diagBasisOp _ = _
    rw [QuantumInformation.diagBasisOp_comp]
    congr 1
    ext x
    by_cases hx : xor (x 0) (x 1) = s <;> simp [hx]
  · rw [syndromeMeasurement_apply_eq_diagBasisOp, syndromeMeasurement_apply_eq_diagBasisOp]
    change QuantumInformation.diagBasisOp _ ∘ₗ QuantumInformation.diagBasisOp _ = 0
    rw [QuantumInformation.diagBasisOp_comp]
    convert QuantumInformation.diagBasisOp_zero
    ext x
    by_cases hx : xor (x 0) (x 1) = s
    · simp [hx, hst]
    · simp [hx]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_bool]
    simp_rw [syndromeMeasurement_apply_eq_diagBasisOp]
    change QuantumInformation.diagBasisOp _ + QuantumInformation.diagBasisOp _ = 1
    rw [← QuantumInformation.diagBasisOp_add]
    have h1 : (fun x : Fin 2 → Bool ↦ if xor (x 0) (x 1) = true then (1 : ℝ) else 0) +
        (fun x : Fin 2 → Bool ↦ if xor (x 0) (x 1) = false then (1 : ℝ) else 0) = 1 := by
      ext x
      by_cases hx : x 0 = x 1 <;> simp [hx]
    rw [h1, QuantumInformation.diagBasisOp_one]
    rfl

private lemma sum_fin_two_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ x : Fin 2 → Bool, g x =
      g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  dsimp [e]
  abel

private lemma trace_diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    LinearMap.trace ℂ (QuantumInformation.QubitSpace n) (QuantumInformation.diagBasisOp f) =
      ∑ x : Fin n → Bool, (f x : ℂ) := by
  let b := EuclideanSpace.basisFun (Fin n → Bool) ℂ
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hket : b x = QuantumInformation.ket x := by
    dsimp [b]
    rw [EuclideanSpace.basisFun_apply, QuantumInformation.ket_def]
  rw [hket, ← QuantumInformation.complexExpectation_apply,
    QuantumInformation.complexExpectation_diagBasisOp_ket f x]

/-- Each syndrome projector in `syndromeMeasurement` has algebraic trace $2 = 2^1$, reflecting the
$k = 1$ encoded logical qubit. -/
theorem trace_syndromeMeasurement (s : Bool) :
    LinearMap.trace ℂ (QuantumInformation.QubitSpace 2) (syndromeMeasurement s) = 2 := by
  rw [syndromeMeasurement_apply_eq_diagBasisOp, trace_diagBasisOp, sum_fin_two_bool]
  cases s <;> norm_num

private lemma isPositive_diagBasisOp {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (QuantumInformation.diagBasisOp f).IsPositive := by
  refine ⟨QuantumInformation.isSymmetric_diagBasisOp f, fun ψ ↦ ?_⟩
  rw [RCLike.re_to_complex, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, QuantumInformation.diagBasisOp_apply, Pi.star_apply, RCLike.star_def,
    Complex.re_sum]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  have hterm : (ψ.ofLp x * starRingEnd ℂ ((f x : ℂ) * ψ.ofLp x)).re = f x * ‖ψ.ofLp x‖ ^ 2 := by
    calc
      (ψ.ofLp x * starRingEnd ℂ ((f x : ℂ) * ψ.ofLp x)).re
        = ((f x : ℂ) * (ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x))).re := by
            rw [map_mul, Complex.conj_ofReal]
            ring_nf
      _ = ((f x : ℂ) * ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ)).re := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = f x * ‖ψ.ofLp x‖ ^ 2 := by
            rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hterm]
  exact mul_nonneg (hf x) (sq_nonneg _)

/-- **Stabilizer syndrome counterexample** (Remark "A case where the restriction bites"): for the
two-qubit parity syndrome measurement `syndromeMeasurement` (rank $2^1 = 2$), even
computational-basis diagonal states $\rho$ and diagonal effects $E$ (carrying no coherence within
any syndrome subspace) need not satisfy `ablLudersProb syndromeMeasurement ρ E =
dbciOperator (bornFinsupp ρ syndromeMeasurement) (bornFinsupp E syndromeMeasurement)`. -/
theorem exists_syndrome_diagonal_ablLudersProb_ne_dbciOperator :
    ∃ (ρ E : QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2),
      QuantumInformation.IsDensityOperator ρ ∧ E.IsPositive ∧
        (∃ dE : (Fin 2 → Bool) → ℝ, E = QuantumInformation.diagBasisOp dE ∧
          ∀ x, 0 ≤ dE x ∧ dE x ≤ 1) ∧
        (0 < ∑ s : Bool, (LinearMap.trace ℂ (QuantumInformation.QubitSpace 2)
          (E * syndromeMeasurement s * ρ * syndromeMeasurement s)).re) ∧
        (0 < ∑ s : Bool,
          QuantumInformation.bornFinsupp ρ syndromeMeasurement s *
          QuantumInformation.bornFinsupp E syndromeMeasurement s) ∧
        ablLudersProb syndromeMeasurement ρ E ≠
          dbciOperator
            (fun s ↦ QuantumInformation.bornFinsupp ρ syndromeMeasurement s)
            (fun s ↦ QuantumInformation.bornFinsupp E syndromeMeasurement s) := by
  let dρ : (Fin 2 → Bool) → ℝ := fun x ↦ if x 1 = false then 1 / 2 else 0
  let dE : (Fin 2 → Bool) → ℝ := fun x ↦ if x = ![false, false] then 0 else 1
  let ρ : QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2 :=
    QuantumInformation.diagBasisOp dρ
  let E : QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2 :=
    QuantumInformation.diagBasisOp dE
  have hdρ_nn : ∀ x, 0 ≤ dρ x := fun x ↦ by dsimp [dρ]; split_ifs <;> norm_num
  have hdE_nn : ∀ x, 0 ≤ dE x := fun x ↦ by dsimp [dE]; split_ifs <;> norm_num
  have hdE_le : ∀ x, dE x ≤ 1 := fun x ↦ by dsimp [dE]; split_ifs <;> norm_num
  have hρ_dens : QuantumInformation.IsDensityOperator ρ := by
    rw [QuantumInformation.isDensityOperator_iff]
    refine ⟨isPositive_diagBasisOp hdρ_nn, ?_⟩
    rw [trace_diagBasisOp, sum_fin_two_bool]
    simp [dρ]
    norm_num
  have hE_pos : E.IsPositive := isPositive_diagBasisOp hdE_nn
  have hluders : ∀ s : Bool,
      (LinearMap.trace ℂ (QuantumInformation.QubitSpace 2)
        (E * syndromeMeasurement s * ρ * syndromeMeasurement s)).re =
        if s then 1 / 2 else 0 := fun s ↦ by
    rw [syndromeMeasurement_apply_eq_diagBasisOp]
    change (LinearMap.trace ℂ (QuantumInformation.QubitSpace 2)
      (QuantumInformation.diagBasisOp dE ∘ₗ QuantumInformation.diagBasisOp _ ∘ₗ
        QuantumInformation.diagBasisOp dρ ∘ₗ QuantumInformation.diagBasisOp _)).re = _
    simp_rw [QuantumInformation.diagBasisOp_comp, trace_diagBasisOp, sum_fin_two_bool]
    cases s <;> norm_num [dρ, dE]
  have hborn_ρ : ∀ s : Bool, QuantumInformation.bornFinsupp ρ syndromeMeasurement s = 1 / 2 := by
    intro s
    rw [QuantumInformation.bornFinsupp_apply, syndromeMeasurement_apply_eq_diagBasisOp]
    change (LinearMap.trace ℂ (QuantumInformation.QubitSpace 2)
      (QuantumInformation.diagBasisOp dρ ∘ₗ QuantumInformation.diagBasisOp _)).re = 1 / 2
    rw [QuantumInformation.diagBasisOp_comp, trace_diagBasisOp, sum_fin_two_bool]
    cases s <;> norm_num [dρ]
  have hborn_E : ∀ s : Bool,
      QuantumInformation.bornFinsupp E syndromeMeasurement s = if s then 2 else 1 := by
    intro s
    rw [QuantumInformation.bornFinsupp_apply, syndromeMeasurement_apply_eq_diagBasisOp]
    change (LinearMap.trace ℂ (QuantumInformation.QubitSpace 2)
      (QuantumInformation.diagBasisOp dE ∘ₗ QuantumInformation.diagBasisOp _)).re = _
    rw [QuantumInformation.diagBasisOp_comp, trace_diagBasisOp, sum_fin_two_bool]
    have h01 : (![false, true] : Fin 2 → Bool) ≠ ![false, false] := by decide
    have h10 : (![true, false] : Fin 2 → Bool) ≠ ![false, false] := by decide
    have h11 : (![true, true] : Fin 2 → Bool) ≠ ![false, false] := by decide
    cases s <;> simp [dE, h01, h10, h11]; norm_num
  refine ⟨ρ, E, hρ_dens, hE_pos, ⟨dE, rfl, fun x ↦ ⟨hdE_nn x, hdE_le x⟩⟩, ?_, ?_, fun heq ↦ ?_⟩
  · rw [Fintype.sum_bool, hluders, hluders]
    norm_num
  · rw [Fintype.sum_bool, hborn_ρ, hborn_ρ, hborn_E, hborn_E]
    norm_num
  · have hfalse := congr_fun heq false
    simp only [ablLudersProb_apply, dbciOperator_apply, Fintype.sum_bool, hluders, hborn_ρ,
      hborn_E] at hfalse
    norm_num at hfalse

/-- **Equal-rank scalar-effect exception**: if every projector `P u` in a projective measurement has
the same nonzero rank `d` (`LinearMap.trace ℂ H (P u) = d`) and the effect $E$ acts
proportionally to the identity on each projected subspace ($P_u E P_u = c_u P_u$), then the common
dimension factor $d$ cancels under normalization and `ablLudersProb P ρ E` equals
`dbciOperator (bornFinsupp ρ P) (bornFinsupp E P)`. -/
theorem ablLudersProb_eq_dbciOperator_of_equal_rank_scalar_effect
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {U : Type*} [Fintype U] {P : U →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P)
    {ρ E : H →ₗ[ℂ] H} (hρ : ρ.IsPositive)
    {d : ℝ} (hd : 0 < d) (hrank : ∀ u : U, LinearMap.trace ℂ H (P u) = d)
    (c : U → ℝ) (hscalar : ∀ u : U, P u * E * P u = (c u : ℂ) • P u) :
    ablLudersProb P ρ E =
      dbciOperator (fun u ↦ QuantumInformation.bornFinsupp ρ P u)
        (fun u ↦ QuantumInformation.bornFinsupp E P u) := by
  have hluders : ∀ u : U,
      (LinearMap.trace ℂ H (E * P u * ρ * P u)).re =
        c u * QuantumInformation.bornFinsupp ρ P u := fun u ↦ by
    have htr : LinearMap.trace ℂ H (E * P u * ρ * P u) =
        (c u : ℂ) * LinearMap.trace ℂ H (ρ * P u) := by
      calc
        LinearMap.trace ℂ H (E * P u * ρ * P u)
          = LinearMap.trace ℂ H (P u * (E * P u * ρ)) := LinearMap.trace_mul_comm ℂ _ _
        _ = LinearMap.trace ℂ H ((P u * E * P u) * ρ) := by simp only [mul_assoc]
        _ = LinearMap.trace ℂ H (((c u : ℂ) • P u) * ρ) := by rw [hscalar u]
        _ = (c u : ℂ) * LinearMap.trace ℂ H (P u * ρ) := by
              rw [smul_mul_assoc, map_smul, smul_eq_mul]
        _ = (c u : ℂ) * LinearMap.trace ℂ H (ρ * P u) := by rw [LinearMap.trace_mul_comm]
    rw [htr, ← QuantumInformation.coe_bornFinsupp_apply_of_isPositive hρ hP.isPositive u,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hborn_E : ∀ u : U, QuantumInformation.bornFinsupp E P u = c u * d := fun u ↦ by
    have hidem : P u * P u = P u := (hP.isStarProjection u).isIdempotentElem.eq
    have htr : LinearMap.trace ℂ H (E * P u) = ((c u * d : ℝ) : ℂ) := by
      calc
        LinearMap.trace ℂ H (E * P u)
          = LinearMap.trace ℂ H (E * (P u * P u)) := by rw [hidem]
        _ = LinearMap.trace ℂ H (P u * E * P u) := by
              rw [← mul_assoc, LinearMap.trace_mul_comm ℂ (E * P u) (P u), ← mul_assoc]
        _ = LinearMap.trace ℂ H ((c u : ℂ) • P u) := by rw [hscalar u]
        _ = (c u : ℂ) * LinearMap.trace ℂ H (P u) := by rw [map_smul, smul_eq_mul]
        _ = ((c u * d : ℝ) : ℂ) := by rw [hrank u, Complex.ofReal_mul]
    rw [QuantumInformation.bornFinsupp_apply, htr, Complex.ofReal_re]
  have hdbci_num : dbciOperator (fun u ↦ QuantumInformation.bornFinsupp ρ P u) c =
      ablLudersProb P ρ E := by
    ext u
    simp only [dbciOperator_apply, ablLudersProb_apply, hluders, mul_comm (c _)]
  rw [← hdbci_num, show (fun u ↦ QuantumInformation.bornFinsupp E P u) = fun u ↦ d * c u from
    funext fun u ↦ (hborn_E u).trans (mul_comm (c u) d), dbciOperator_smul_right hd.ne']

end DegenerateFailure

section Witnesses

/-- Joint intended-domain non-vacuity witness on $\mathbb{C}^2$: a mixed non-pure density operator
$\rho$, a non-proportional positive post-selection effect $E$, and the standard rank-one basis
measurement satisfy the Lüders ABL reduction to `dbciOperator` and `bayesianUpdate` with strictly
positive post-selection probability, while replacing $E$ by $I$ recovers `bornFinsupp`. -/
theorem exists_abl_rankOne_and_born_bayes_witness :
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    ∃ (ρ E : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      QuantumInformation.IsDensityOperator ρ ∧ E.IsPositive ∧
        (0 < ∑ x : Fin 2, (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
          (E * rankOneMeasurement b x * ρ * rankOneMeasurement b x)).re) ∧
        IsProbDist (ablLudersProb (rankOneMeasurement b) ρ E) ∧
        ablLudersProb (rankOneMeasurement b) ρ E =
          dbciOperator (fun x ↦ QuantumInformation.bornFinsupp ρ (rankOneMeasurement b) x)
            (fun x ↦ (⟪b x, E (b x)⟫_ℂ).re) ∧
        ablLudersProb (rankOneMeasurement b) ρ E =
          bayesianUpdate (fun x ↦ (⟪b x, E (b x)⟫_ℂ).re)
            (fun x ↦ QuantumInformation.bornFinsupp ρ (rankOneMeasurement b) x) ∧
        ablLudersProb (rankOneMeasurement b) ρ E ≠
          (fun x ↦ QuantumInformation.bornFinsupp ρ (rankOneMeasurement b) x) ∧
        ablLudersProb (rankOneMeasurement b) ρ (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin 2)) =
          fun x ↦ QuantumInformation.bornFinsupp ρ (rankOneMeasurement b) x := by
  intro b
  let ρ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ((3 / 4 : ℝ) : ℂ) • rankOneProjector b 0 + ((1 / 4 : ℝ) : ℂ) • rankOneProjector b 1
  let E : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ((1 / 5 : ℝ) : ℂ) • rankOneProjector b 0 + ((4 / 5 : ℝ) : ℂ) • rankOneProjector b 1
  have hpos_smul : ∀ {c : ℝ} {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)},
      0 ≤ c → T.IsPositive → ((c : ℂ) • T).IsPositive := fun {c T} hc hT ↦ by
    refine ⟨fun u v ↦ ?_, fun x ↦ ?_⟩
    · simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      rw [hT.isSymmetric u v]
    · simp only [LinearMap.smul_apply, inner_smul_left, RCLike.re_to_complex,
        Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact mul_nonneg hc (by simpa [RCLike.re_to_complex] using hT.re_inner_nonneg_left x)
  have hpos_add : ∀ {A B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)},
      A.IsPositive → B.IsPositive → (A + B).IsPositive := fun {A B} hA hB ↦ by
    refine ⟨fun u v ↦ ?_, fun x ↦ ?_⟩
    · simp only [LinearMap.add_apply, inner_add_left, inner_add_right,
        hA.isSymmetric u v, hB.isSymmetric u v]
    · simp only [LinearMap.add_apply, inner_add_left, map_add]
      exact add_nonneg (hA.re_inner_nonneg_left x) (hB.re_inner_nonneg_left x)
  have hρ_pos : ρ.IsPositive := hpos_add
    (hpos_smul (by norm_num) (isPositive_rankOneProjector b 0))
    (hpos_smul (by norm_num) (isPositive_rankOneProjector b 1))
  have hE_pos : E.IsPositive := hpos_add
    (hpos_smul (by norm_num) (isPositive_rankOneProjector b 0))
    (hpos_smul (by norm_num) (isPositive_rankOneProjector b 1))
  have hρ_dens : QuantumInformation.IsDensityOperator ρ := by
    rw [QuantumInformation.isDensityOperator_iff]
    refine ⟨hρ_pos, ?_⟩
    simp only [ρ, map_add, map_smul, smul_eq_mul, trace_rankOneProjector, mul_one]
    norm_num
  have hdiag_ρ : ∀ x : Fin 2, (⟪b x, ρ (b x)⟫_ℂ).re = if x = 0 then 3 / 4 else 1 / 4 := fun x ↦ by
    fin_cases x <;>
      simp [ρ, rankOneProjector_apply, inner_smul_right,
        b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
        b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
  have hdiag_E : ∀ x : Fin 2, (⟪b x, E (b x)⟫_ℂ).re = if x = 0 then 1 / 5 else 4 / 5 := fun x ↦ by
    fin_cases x <;>
      simp [E, rankOneProjector_apply, inner_smul_right,
        b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
        b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
  have hZ : 0 < ∑ x : Fin 2, (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
      (E * rankOneMeasurement b x * ρ * rankOneMeasurement b x)).re := by
    simp_rw [rankOneMeasurement_apply, re_trace_luders_rankOneProjector b _ hρ_pos hE_pos,
      hdiag_ρ, hdiag_E, Fin.sum_univ_two]
    norm_num
  have hP := isProjectiveMeasurement_rankOneMeasurement b
  refine ⟨ρ, E, hρ_dens, hE_pos, hZ, isProbDist_ablLudersProb hP hρ_pos hE_pos hZ,
    ablLudersProb_rankOneMeasurement b hρ_pos hE_pos,
    ablLudersProb_eq_bayesianUpdate b hρ_pos hE_pos, fun hne ↦ ?_, ?_⟩
  · have h0 := congr_fun hne 0
    rw [ablLudersProb_rankOneMeasurement b hρ_pos hE_pos, dbciOperator_apply] at h0
    simp_rw [bornFinsupp_rankOneMeasurement] at h0
    rw [Fin.sum_univ_two, hdiag_ρ 0, hdiag_ρ 1, hdiag_E 0, hdiag_E 1] at h0
    norm_num at h0
  · simpa using ablLudersProb_smul_one hP hρ_dens zero_lt_one

end Witnesses

end Papers.arxiv_2609_27120
