module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Scarlatti, "Second order mixed
   moment inequalities based on Gram matrices", arXiv:2606.21636,
   https://arxiv.org/abs/2606.21636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# Definitions for Gram-Matrix Mixed Moment Inequalities and Cramér–Rao Bounds

This module defines the principal Gram matrix blocks, projection inner products, residual squared
norms, and parametric estimation quantities used in Sergio Scarlatti, *"Second order mixed moment
inequalities based on Gram matrices"* (`arXiv:2606.21636`, June 2026).

## Main declarations

* `offPairSet`: complement $\{1, \dots, N\} \setminus \{i, j\}$ of two indices.
* `gramBlock`: principal Gram submatrix $G_S = (\langle X_h, X_k \rangle)_{h,k \in S}$.
* `gramCrossVec`: cross inner-product vector $g_i = (\langle X_i, X_h \rangle)_{h \in S}$.
* `gramProjInner`: projection inner product $\pi_{ij \mid S} = g_i^T G_S^{-1} g_j$.
* `gramResidualSq`: residual squared norm $\Delta_{i \mid S} = g_{ii} - g_i^T G_S^{-1} g_i$.
* `scoreAt`, `estError`, `estBias`, `estMSE`, `fisherInfoFromScore`: one-dimensional parametric
  estimation quantities for Section 3.
* `walkerLowerBound`, `generalCRLowerBound`: Walker's biased Cramér–Rao lower bound and the
  generalized auxiliary-variable Cramér–Rao lower bound.

## Source correspondence

* Equations (1)–(4) (`Sesca_Gram_CR.tex`, lines 32–49): `offPairSet`, `gramBlock`, `gramCrossVec`,
  `gramProjInner`, `gramResidualSq`.
* Section 3 (`Sesca_Gram_CR.tex`, lines 310–354): `scoreAt`, `estError`, `estBias`, `estMSE`,
  `fisherInfoFromScore`, `walkerLowerBound`, `generalCRLowerBound`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2606_21636

section GramDefinitions

variable {n E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The index set $S_{ij}^- = \mathrm{univ} \setminus \{i, j\}$ obtained by removing two indices
$i$ and $j$ from a finite index type `n`. -/
@[expose, nolint defsWithUnderscore]
def offPairSet [Fintype n] [DecidableEq n] (i j : n) : Finset n :=
  (Finset.univ.erase i).erase j

lemma offPairSet_def [Fintype n] [DecidableEq n] (i j : n) :
    offPairSet i j = (Finset.univ.erase i).erase j := rfl

@[simp]
lemma mem_offPairSet [Fintype n] [DecidableEq n] {i j k : n} :
    k ∈ offPairSet i j ↔ k ≠ j ∧ k ≠ i := by
  simp [offPairSet]

lemma card_offPairSet [Fintype n] [DecidableEq n] {i j : n} (hij : i ≠ j) :
    (offPairSet i j).card + 2 = Fintype.card n := by
  have hi : i ∈ (Finset.univ : Finset n) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ.erase i : Finset n) :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [offPairSet, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_univ]
  have h2 : 2 ≤ Fintype.card n := by
    have : ({i, j} : Finset n).card ≤ Fintype.card n := Finset.card_le_univ _
    simpa [Finset.card_pair hij] using this
  omega

/-- Principal Gram block $G_S = (\langle X_h, X_k \rangle)_{h,k \in S}$ indexed by `S : Finset n`.
-/
@[expose, nolint defsWithUnderscore]
def gramBlock (X : n → E) (S : Finset n) : Matrix S S ℝ :=
  Matrix.gram ℝ (fun s : S ↦ X s.1)

lemma gramBlock_def (X : n → E) (S : Finset n) :
    gramBlock X S = Matrix.gram ℝ (fun s : S ↦ X s.1) := rfl

@[simp]
lemma gramBlock_apply (X : n → E) (S : Finset n) (s t : S) :
    gramBlock X S s t = ⟪X s.1, X t.1⟫_ℝ := rfl

lemma gramBlock_isSymm (X : n → E) (S : Finset n) : (gramBlock X S).IsSymm :=
  Matrix.isHermitian_gram ℝ (fun s : S ↦ X s.1)

lemma gramBlock_posSemidef (X : n → E) (S : Finset n) : (gramBlock X S).PosSemidef :=
  Matrix.posSemidef_gram ℝ (fun s : S ↦ X s.1)

/-- Cross inner-product vector $g_i = (\langle X_i, X_h \rangle)_{h \in S}$. -/
@[expose, nolint defsWithUnderscore]
def gramCrossVec (X : n → E) (S : Finset n) (i : n) : S → ℝ :=
  fun s ↦ ⟪X i, X s.1⟫_ℝ

lemma gramCrossVec_def (X : n → E) (S : Finset n) (i : n) :
    gramCrossVec X S i = fun s ↦ ⟪X i, X s.1⟫_ℝ := rfl

@[simp]
lemma gramCrossVec_apply (X : n → E) (S : Finset n) (i : n) (s : S) :
    gramCrossVec X S i s = ⟪X i, X s.1⟫_ℝ := rfl

/-- Projection inner product $\pi_{ij \mid S} = g_i^T G_S^{-1} g_j$ of $X_i$ and $X_j$ onto
$\mathrm{span}\{X_h : h \in S\}$. Evaluates to `0` when `S = ∅`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gramProjInner [DecidableEq n] (X : n → E) (S : Finset n) (i j : n) : ℝ :=
  gramCrossVec X S i ⬝ᵥ (gramBlock X S)⁻¹ *ᵥ gramCrossVec X S j

lemma gramProjInner_def [DecidableEq n] (X : n → E) (S : Finset n) (i j : n) :
    gramProjInner X S i j =
      gramCrossVec X S i ⬝ᵥ (gramBlock X S)⁻¹ *ᵥ gramCrossVec X S j := rfl

@[simp]
lemma gramProjInner_empty [DecidableEq n] (X : n → E) (i j : n) :
    gramProjInner X ∅ i j = 0 := by
  simp [gramProjInner]

/-- Residual squared norm $\Delta_{i \mid S} = g_{ii} - g_i^T G_S^{-1} g_i$ of $X_i$ orthogonal
to $\mathrm{span}\{X_h : h \in S\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gramResidualSq [DecidableEq n] (X : n → E) (S : Finset n) (i : n) : ℝ :=
  ⟪X i, X i⟫_ℝ - gramProjInner X S i i

lemma gramResidualSq_def [DecidableEq n] (X : n → E) (S : Finset n) (i : n) :
    gramResidualSq X S i = ⟪X i, X i⟫_ℝ - gramProjInner X S i i := rfl

@[simp]
lemma gramResidualSq_empty [DecidableEq n] (X : n → E) (i : n) :
    gramResidualSq X ∅ i = ⟪X i, X i⟫_ℝ := by
  simp [gramResidualSq]

/-- In $L^2(\Omega, \mu)$, the inner product of two elements equals the expectation of their
pointwise product. -/
lemma lp_inner_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (U V : Lp ℝ 2 μ) :
    ⟪U, V⟫_ℝ = ∫ ω, U ω * V ω ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards with ω
  simp [mul_comm]

end GramDefinitions

section ErrorDefinitions

variable {Ω : Type*}

/-- Estimation error $A_\theta(\omega) = T(\omega) - \theta$. -/
@[expose, nolint defsWithUnderscore]
def estError (T : Ω → ℝ) (θ : ℝ) (ω : Ω) : ℝ :=
  T ω - θ

lemma estError_def (T : Ω → ℝ) (θ : ℝ) (ω : Ω) :
    estError T θ ω = T ω - θ := rfl

@[simp]
lemma estError_apply (T : Ω → ℝ) (θ : ℝ) (ω : Ω) :
    estError T θ ω = T ω - θ := rfl

/-- Parametric score $U_\theta(\omega) = \partial_\theta \log f(\theta, \omega) =
(\partial_\theta f(\theta, \omega)) / f(\theta, \omega)$ at $\theta \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def scoreAt (f : ℝ → Ω → ℝ) (θ : ℝ) (ω : Ω) : ℝ :=
  deriv (fun ϑ ↦ f ϑ ω) θ / f θ ω

lemma scoreAt_def (f : ℝ → Ω → ℝ) (θ : ℝ) (ω : Ω) :
    scoreAt f θ ω = deriv (fun ϑ ↦ f ϑ ω) θ / f θ ω := rfl

/-- Walker's biased Cramér–Rao lower bound $b(\theta)^2 + (1 + b'(\theta))^2 / I(\theta)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def walkerLowerBound (b db I : ℝ) : ℝ :=
  b ^ 2 + (1 + db) ^ 2 / I

lemma walkerLowerBound_def (b db I : ℝ) :
    walkerLowerBound b db I = b ^ 2 + (1 + db) ^ 2 / I := rfl

/-- Generalized auxiliary-variable Cramér–Rao lower bound (Equation 14):
$$a_\theta^T M_\theta^{-1} a_\theta +
\frac{(1 + b'(\theta) - a_\theta^T M_\theta^{-1} u_\theta)^2}
{I(\theta) - u_\theta^T M_\theta^{-1} u_\theta}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def generalCRLowerBound {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (a u : m → ℝ) (db I : ℝ) : ℝ :=
  a ⬝ᵥ M⁻¹ *ᵥ a + (1 + db - a ⬝ᵥ M⁻¹ *ᵥ u) ^ 2 / (I - u ⬝ᵥ M⁻¹ *ᵥ u)

lemma generalCRLowerBound_def {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (a u : m → ℝ) (db I : ℝ) :
    generalCRLowerBound M a u db I =
      a ⬝ᵥ M⁻¹ *ᵥ a + (1 + db - a ⬝ᵥ M⁻¹ *ᵥ u) ^ 2 / (I - u ⬝ᵥ M⁻¹ *ᵥ u) := rfl

end ErrorDefinitions

section CramerRaoDefinitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bias $b(\theta) = E_\theta[T - \theta]$ of an estimator $T$ under $P_\theta$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def estBias (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) : ℝ :=
  ∫ ω, estError T θ ω ∂(P θ)

lemma estBias_def (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) :
    estBias P T θ = ∫ ω, estError T θ ω ∂(P θ) := rfl

/-- Mean squared error $\mathrm{MSE}(T) = E_\theta[(T - \theta)^2]$ under $P_\theta$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def estMSE (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) : ℝ :=
  ∫ ω, (estError T θ ω) ^ 2 ∂(P θ)

lemma estMSE_def (P : ℝ → Measure Ω) (T : Ω → ℝ) (θ : ℝ) :
    estMSE P T θ = ∫ ω, (estError T θ ω) ^ 2 ∂(P θ) := rfl

/-- Fisher information $I(\theta) = E_\theta[U_\theta^2]$ computed from a score family `U`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fisherInfoFromScore (P : ℝ → Measure Ω) (U : ℝ → Ω → ℝ) (θ : ℝ) : ℝ :=
  ∫ ω, (U θ ω) ^ 2 ∂(P θ)

lemma fisherInfoFromScore_def (P : ℝ → Measure Ω) (U : ℝ → Ω → ℝ) (θ : ℝ) :
    fisherInfoFromScore P U θ = ∫ ω, (U θ ω) ^ 2 ∂(P θ) := rfl

/-- Auxiliary Gram matrix $M_\theta = E_\theta[H H^T]$ for auxiliary random variables
$H_1, \dots, H_m$ under $P_\theta$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def auxGramMatrix {m : Type*}
    (P : ℝ → Measure Ω) (H : m → Ω → ℝ) (θ : ℝ) : Matrix m m ℝ :=
  Matrix.of fun r s ↦ ∫ ω, H r ω * H s ω ∂(P θ)

lemma auxGramMatrix_def {m : Type*} (P : ℝ → Measure Ω) (H : m → Ω → ℝ) (θ : ℝ) :
    auxGramMatrix P H θ = Matrix.of fun r s ↦ ∫ ω, H r ω * H s ω ∂(P θ) := rfl

@[simp]
lemma auxGramMatrix_apply {m : Type*} (P : ℝ → Measure Ω) (H : m → Ω → ℝ) (θ : ℝ) (r s : m) :
    auxGramMatrix P H θ r s = ∫ ω, H r ω * H s ω ∂(P θ) := rfl

/-- Auxiliary error cross-expectation vector $a_\theta = E_\theta[A_\theta H]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def auxCrossErr {m : Type*} (P : ℝ → Measure Ω) (T : Ω → ℝ) (H : m → Ω → ℝ)
    (θ : ℝ) : m → ℝ :=
  fun r ↦ ∫ ω, estError T θ ω * H r ω ∂(P θ)

lemma auxCrossErr_def {m : Type*} (P : ℝ → Measure Ω) (T : Ω → ℝ) (H : m → Ω → ℝ) (θ : ℝ) :
    auxCrossErr P T H θ = fun r ↦ ∫ ω, estError T θ ω * H r ω ∂(P θ) := rfl

@[simp]
lemma auxCrossErr_apply {m : Type*} (P : ℝ → Measure Ω) (T : Ω → ℝ) (H : m → Ω → ℝ)
    (θ : ℝ) (r : m) :
    auxCrossErr P T H θ r = ∫ ω, estError T θ ω * H r ω ∂(P θ) := rfl

/-- Auxiliary score cross-expectation vector $u_\theta = E_\theta[U_\theta H]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def auxCrossScore {m : Type*}
    (P : ℝ → Measure Ω) (U : ℝ → Ω → ℝ) (H : m → Ω → ℝ) (θ : ℝ) : m → ℝ :=
  fun r ↦ ∫ ω, U θ ω * H r ω ∂(P θ)

lemma auxCrossScore_def {m : Type*} (P : ℝ → Measure Ω) (U : ℝ → Ω → ℝ) (H : m → Ω → ℝ) (θ : ℝ) :
    auxCrossScore P U H θ = fun r ↦ ∫ ω, U θ ω * H r ω ∂(P θ) := rfl

@[simp]
lemma auxCrossScore_apply {m : Type*} (P : ℝ → Measure Ω) (U : ℝ → Ω → ℝ) (H : m → Ω → ℝ)
    (θ : ℝ) (r : m) :
    auxCrossScore P U H θ r = ∫ ω, U θ ω * H r ω ∂(P θ) := rfl

end CramerRaoDefinitions

end Papers.arxiv_2606_21636
