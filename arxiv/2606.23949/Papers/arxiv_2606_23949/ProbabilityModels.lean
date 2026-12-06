module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Lexing Ying,
   "Variational inference and density estimation with non-negative tensor of hierarchical tucker
   format", arXiv:2606.23949 (v1), https://arxiv.org/abs/2606.23949v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Probability Models, Potentials, Quantum Born Distributions, and Gibbs Optimality

Formalization of the continuous and discrete probability models, lattice geometries,
quantum transverse-field Ising Hamiltonian, Born distributions, and negative log-likelihood /
Gibbs optimality from `main.tex` (arXiv:2606.23949v1):

1. Boltzmann weights, partition sums, and normalized finite `PMF`s.
2. Continuous 2D Ginzburg–Landau potential on `[0, 1]²` (`EuclideanSpace ℝ (Fin 2)`).
3. Open grid `openGridGraph` and periodic torus `periodicTorusGraph`, with unordered-edge sums
   `edgeSum` and factor-of-2 conversion to ordered adjacent-pair sums `orderedAdjSum`.
4. Discrete Ginzburg–Landau potential, Boltzmann tensor, and Example 1 periodic GL tensor
   (`4 × 8`, `d = 32, n = 21, β = 16, γ = 1/10, λ = 1/4`).
5. Example 2 heavy-tailed multivariate Cauchy tensor (`d = 30, n = 50`) and `S_d` symmetry.
6. Example 3 ferromagnetic 2D Ising weight and `PMF` (`4 × 8`, `β = 1/10`) and `ℤ/2ℤ` flip
   invariance.
7. Example 4 2D TFIM Pauli algebra, Hamiltonian, Hermiticity, and Born `PMF` (`8 × 8`,
   `d = 64, h = 4`).
8. Empirical and expected negative log-likelihood and Gibbs optimality via
   `PaperLib.InformationTheory.Entropy.Shannon`.

## Main declarations

- `boltzmannWeight`, `partitionSum`, `normalizedPMF`,
  `boltzmannPMF`.
- `unitSquare`, `glContinuousPotential`,
  `glContinuousPotential_eq_sum_partial`, `glContinuousPotential_nonneg`.
- `openGridGraph`, `periodicTorusGraph`, `edgeSum`,
  `orderedAdjSum`, `orderedAdjSum_eq_two_nsmul_edgeSum`,
  `card_edgeFinset_periodicTorusGraph`.
- `glDiscretePotential`, `glBoltzmannTensor`, `glPeriodicPotential`,
  `glPeriodicTensor`, `glPeriodicPMF`, `glExampleGrid`,
  `glExampleTensor`, `glExamplePMF`.
- `cauchyTensor`, `cauchyTensor_perm`, `cauchyPMF`,
  `cauchyExampleGrid`, `cauchyExampleTensor`, `cauchyExamplePMF`.
- `isingSpin`, `isingEnergy`, `isingWeight`,
  `isingWeight_flip`, `isingPMF`, `isingExamplePMF`.
- `pauliZ`, `pauliX`, `pauliZ_sq_eq_one`, `pauliX_sq_eq_one`,
  `pauliX_pauliZ_anticomm`, `commute_pauli_ne`, `tfimHamiltonian`,
  `tfimHamiltonian_isHermitian`, `bornProb`, `bornPMF`,
  `tfimExampleHamiltonian`, `tfimExampleBornPMF`.
- `empiricalNLL`, `empiricalPMF`, `expectedNLL`,
  `pmfShannonEntropyReal_le_expectedNLL`,
  `expectedNLL_eq_pmfShannonEntropyReal_iff`,
  `pmfShannonEntropyReal_le_empiricalNLL`.

## Source correspondence

In `main.tex`:
- `\label{sec:alg}` (motivating example): `boltzmannWeight`, `partitionSum`, `normalizedPMF`,
  `boltzmannPMF`.
- `\label{eqn: GL potential continuous}`: `unitSquare`, `glContinuousPotential`,
  `glContinuousPotential_eq_sum_partial`, `glContinuousPotential_nonneg`.
- `\label{eqn: GL potential discrete}`: `openGridGraph`, `periodicTorusGraph`,
  `glDiscretePotential`, `glDiscretePotential_nonneg`, `glBoltzmannTensor`.
- `\label{sec: VI numerics}`, `\label{eqn: GL formula}` (Example 1): `glPeriodicPotential`,
  `glPeriodicTensor`, `glPeriodicPMF`, `glExampleGrid`, `glExampleTensor`, `glExamplePMF`.
- `\label{eqn: cauchy numerics}` (Example 2): `cauchyTensor`, `cauchyTensor_pos`,
  `cauchyTensor_le_one`, `cauchyTensor_perm`, `cauchyPMF`, `cauchyExampleGrid`,
  `cauchyExampleTensor`, `cauchyExamplePMF`.
- `\label{sec: DE numerics}`, `\label{eqn: nll}`: `empiricalNLL`, `empiricalPMF`, `expectedNLL`,
  `empiricalNLL_eq_expectedNLL`, `expectedNLL_eq_shannonEntropy_add_klDiv`,
  `pmfShannonEntropyReal_le_expectedNLL`, `expectedNLL_eq_pmfShannonEntropyReal_iff`,
  `pmfShannonEntropyReal_le_empiricalNLL`.
- `\label{eqn: ising numerics}` (Example 3): `isingSpin`, `isingEnergy`, `isingWeight`,
  `isingWeight_pos`, `isingWeight_flip`, `isingPMF`, `isingExamplePMF`.
- Section 3.2 Example 4 (2D TFIM): `pauliZ`, `pauliX`, `pauliZ_sq_eq_one`,
  `pauliX_sq_eq_one`, `pauliX_pauliZ_anticomm`, `commute_pauli_ne`, `tfimHamiltonian`,
  `tfimHamiltonian_isHermitian`, `bornProb`, `bornPMF`, `tfimExampleHamiltonian`,
  `tfimExampleBornPMF`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory

namespace Papers.arxiv_2606_23949

/-! ### Section 1: Boltzmann Weights, Partition Sums, and Finite `PMF`s -/

section BoltzmannAndPMF

variable {α : Type*}

/-- Unnormalized Boltzmann weight $\exp(-V(i))$ of a potential $V : \alpha \to \mathbb{R}$
at state $i \in \alpha$. -/
def boltzmannWeight (V : α → ℝ) (i : α) : ℝ := Real.exp (-V i)
lemma boltzmannWeight_def (V : α → ℝ) (i : α) : boltzmannWeight V i = Real.exp (-V i) := rfl

@[simp, grind =] lemma boltzmannWeight_apply (V : α → ℝ) (i : α) :
    boltzmannWeight V i = Real.exp (-V i) := rfl

/-- Every Boltzmann weight $\exp(-V(i))$ is strictly positive. -/
theorem boltzmannWeight_pos (V : α → ℝ) (i : α) : 0 < boltzmannWeight V i :=
  Real.exp_pos (-V i)

/-- If $0 \le V(i)$, then $\exp(-V(i)) \le 1$. -/
theorem boltzmannWeight_le_one_of_nonneg {V : α → ℝ} {i : α} (hV : 0 ≤ V i) :
    boltzmannWeight V i ≤ 1 := by
  rw [boltzmannWeight_def, Real.exp_le_one_iff]; linarith

/-- Partition sum $Z = \sum_{i \in \alpha} P(i)$ of a real-valued tensor $P$ on a finite type. -/
def partitionSum [Fintype α] (P : α → ℝ) : ℝ := ∑ i : α, P i
lemma partitionSum_def [Fintype α] (P : α → ℝ) : partitionSum P = ∑ i : α, P i := rfl

/-- A partition sum of nonnegative weights is nonnegative. -/
theorem partitionSum_nonneg [Fintype α] {P : α → ℝ} (hnn : ∀ i, 0 ≤ P i) :
    0 ≤ partitionSum P := Finset.sum_nonneg fun i _ ↦ hnn i

/-- On a nonempty finite type, a partition sum of strictly positive weights is positive. -/
theorem partitionSum_pos [Fintype α] [Nonempty α] {P : α → ℝ} (hpos : ∀ i, 0 < P i) :
    0 < partitionSum P := Finset.sum_pos (fun i _ ↦ hpos i) Finset.univ_nonempty

/-- Normalized probability mass function $p(i) = P(i) / \sum_j P(j)$ associated with a
nonnegative weight function $P : \alpha \to \mathbb{R}_{\ge 0}$ having positive total sum. -/
def normalizedPMF [Fintype α] (P : α → ℝ) (hnn : ∀ i, 0 ≤ P i) (hpos : 0 < ∑ i, P i) :
    PMF α :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (P i / ∑ j, P j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hnn i) hpos.le,
      ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one])
lemma normalizedPMF_def [Fintype α] (P : α → ℝ) (hnn : ∀ i, 0 ≤ P i) (hpos : 0 < ∑ i, P i) :
    normalizedPMF P hnn hpos =
      PMF.ofFintype (fun i ↦ ENNReal.ofReal (P i / ∑ j, P j)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hnn i) hpos.le,
          ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one]) := rfl

@[simp, grind =] lemma normalizedPMF_apply [Fintype α] (P : α → ℝ) (hnn : ∀ i, 0 ≤ P i)
    (hpos : 0 < ∑ i, P i) (i : α) :
    normalizedPMF P hnn hpos i = ENNReal.ofReal (P i / ∑ j, P j) := rfl

@[grind =] lemma normalizedPMF_apply_toReal [Fintype α] (P : α → ℝ) (hnn : ∀ i, 0 ≤ P i)
    (hpos : 0 < ∑ i, P i) (i : α) :
    (normalizedPMF P hnn hpos i).toReal = P i / ∑ j, P j := by
  rw [normalizedPMF_apply, ENNReal.toReal_ofReal (div_nonneg (hnn i) hpos.le)]

/-- Under `normalizedPMF`, any state with positive weight has positive real probability. -/
theorem normalizedPMF_apply_pos [Fintype α] {P : α → ℝ} (hnn : ∀ i, 0 ≤ P i)
    (hpos : 0 < ∑ i, P i) {i : α} (hi : 0 < P i) :
    0 < (normalizedPMF P hnn hpos i).toReal := by
  rw [normalizedPMF_apply_toReal]; exact div_pos hi hpos
/-- Support characterization for `normalizedPMF`. -/
theorem mem_support_normalizedPMF_iff [Fintype α] (P : α → ℝ)
    (hnn : ∀ i, 0 ≤ P i) (hpos : 0 < ∑ i, P i) (i : α) :
    i ∈ (normalizedPMF P hnn hpos).support ↔ P i ≠ 0 := by
  rw [normalizedPMF_def, PMF.mem_support_ofFintype_iff, ne_eq, ENNReal.ofReal_eq_zero,
    div_le_iff₀ hpos, zero_mul, not_le]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (hnn i) (Ne.symm h)⟩
/-- If every weight is strictly positive, the support of `normalizedPMF` is `Set.univ`. -/
theorem support_normalizedPMF_eq_univ [Fintype α] {P : α → ℝ} (hnn : ∀ i, 0 ≤ P i)
    (hpos : 0 < ∑ i, P i) (hstrict : ∀ i, 0 < P i) :
    (normalizedPMF P hnn hpos).support = Set.univ := by
  ext i; simp only [Set.mem_univ, iff_true]
  rw [mem_support_normalizedPMF_iff]; exact (hstrict i).ne'

/-- Boltzmann probability mass function $p(i) = \exp(-V(i)) / \sum_j \exp(-V(j))$ of a
potential $V : \alpha \to \mathbb{R}$ on a nonempty finite type. -/
def boltzmannPMF [Fintype α] [Nonempty α] (V : α → ℝ) : PMF α :=
  normalizedPMF (boltzmannWeight V) (fun i ↦ (boltzmannWeight_pos V i).le)
    (by simpa [partitionSum_def] using partitionSum_pos fun i ↦ boltzmannWeight_pos V i)
lemma boltzmannPMF_def [Fintype α] [Nonempty α] (V : α → ℝ) :
    boltzmannPMF V =
      normalizedPMF (boltzmannWeight V) (fun i ↦ (boltzmannWeight_pos V i).le)
        (by simpa [partitionSum_def] using partitionSum_pos fun i ↦ boltzmannWeight_pos V i) := rfl

@[simp, grind =] lemma boltzmannPMF_apply_toReal [Fintype α] [Nonempty α] (V : α → ℝ) (i : α) :
    (boltzmannPMF V i).toReal = boltzmannWeight V i / partitionSum (boltzmannWeight V) := by
  rw [boltzmannPMF_def, normalizedPMF_apply_toReal, partitionSum_def]

/-- Every state has strictly positive mass under `boltzmannPMF`. -/
@[simp] theorem support_boltzmannPMF [Fintype α] [Nonempty α] (V : α → ℝ) :
    (boltzmannPMF V).support = Set.univ :=
  support_normalizedPMF_eq_univ _ _ (boltzmannWeight_pos V)

end BoltzmannAndPMF

/-! ### Section 2: Continuous 2D Ginzburg–Landau Potential -/

section ContinuousGinzburgLandau

/-- The closed unit square $[0, 1]^2 \subset \mathbb{R}^2$ inside `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | s 0 ∈ Set.Icc 0 1 ∧ s 1 ∈ Set.Icc 0 1}
lemma unitSquare_def :
    unitSquare = {s : EuclideanSpace ℝ (Fin 2) | s 0 ∈ Set.Icc 0 1 ∧ s 1 ∈ Set.Icc 0 1} := rfl
@[simp, grind =] lemma mem_unitSquare {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ unitSquare ↔ s 0 ∈ Set.Icc 0 1 ∧ s 1 ∈ Set.Icc 0 1 := Iff.rfl
private lemma unitSquare_eq_preimage_pi :
    unitSquare = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)) ⁻¹'
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
  ext s; simp only [mem_unitSquare, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
    Fin.forall_fin_two]; rfl

/-- The unit square `unitSquare` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitSquare : IsCompact unitSquare := by
  rw [unitSquare_eq_preimage_pi]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The unit square `unitSquare` is Borel measurable. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare := isCompact_unitSquare.measurableSet

/-- The Lebesgue volume of `unitSquare` equals `1`. -/
theorem volume_unitSquare : MeasureTheory.volume unitSquare = 1 := by
  have hpre : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' unitSquare =
      Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by
    ext s; simp only [Set.mem_preimage, mem_unitSquare, Set.mem_pi, Set.mem_univ, forall_const,
      Fin.forall_fin_two]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    measurableSet_unitSquare.nullMeasurableSet, hpre, volume_pi_pi]; simp

/-- Continuous two-dimensional Ginzburg–Landau potential
$V(x) = \frac{\lambda}{2} \int_{[0, 1]^2} \|\nabla_s x(s)\|^2\,ds +
\frac{1}{4\lambda} \int_{[0, 1]^2} (1 - x(s)^2)^2\,ds$ for a scalar field
$x : \mathbb{R}^2 \to \mathbb{R}$ and coupling parameter $\lambda > 0$. -/
def glContinuousPotential (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (lam / 2) * (∫ s in unitSquare, ‖fderiv ℝ x s‖ ^ 2) +
    (1 / (4 * lam)) * (∫ s in unitSquare, (1 - x s ^ 2) ^ 2)
lemma glContinuousPotential_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2) → ℝ) :
    glContinuousPotential lam x =
      (lam / 2) * (∫ s in unitSquare, ‖fderiv ℝ x s‖ ^ 2) +
        (1 / (4 * lam)) * (∫ s in unitSquare, (1 - x s ^ 2) ^ 2) := rfl
private lemma norm_clm_sq_eq_sum_single_sq (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L (EuclideanSpace.single 0 1)) ^ 2 + (L (EuclideanSpace.single 1 1)) ^ 2 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hdecomp : ∀ v : EuclideanSpace ℝ (Fin 2), v = v 0 • e₀ + v 1 • e₁ := fun v ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hL_apply : ∀ v : EuclideanSpace ℝ (Fin 2), L v = v 0 * L e₀ + v 1 * L e₁ := fun v ↦ by
    conv_lhs => rw [hdecomp v]; simp [map_add, map_smul, smul_eq_mul]
  have hle : ‖L‖ ^ 2 ≤ (L e₀) ^ 2 + (L e₁) ^ 2 := by
    have hsqrt : ‖L‖ ≤ Real.sqrt ((L e₀) ^ 2 + (L e₁) ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun v ↦ ?_
      rw [Real.norm_eq_abs, hL_apply v]
      have hcs : (v 0 * L e₀ + v 1 * L e₁) ^ 2 ≤
          ‖v‖ ^ 2 * ((L e₀) ^ 2 + (L e₁) ^ 2) := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_nonneg (v 0 * L e₁ - v 1 * L e₀)]
      have hsq_rhs : (Real.sqrt ((L e₀) ^ 2 + (L e₁) ^ 2) * ‖v‖) ^ 2 =
          ‖v‖ ^ 2 * ((L e₀) ^ 2 + (L e₁) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
      exact abs_le.2 (abs_le_of_sq_le_sq' (hcs.trans_eq hsq_rhs.symm) (by positivity))
    calc ‖L‖ ^ 2 ≤ (Real.sqrt ((L e₀) ^ 2 + (L e₁) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg L) hsqrt 2
      _ = (L e₀) ^ 2 + (L e₁) ^ 2 := Real.sq_sqrt (by positivity)
  have hge : (L e₀) ^ 2 + (L e₁) ^ 2 ≤ ‖L‖ ^ 2 := by
    let w : EuclideanSpace ℝ (Fin 2) := (L e₀) • e₀ + (L e₁) • e₁
    have hw_sq : ‖w‖ ^ 2 = (L e₀) ^ 2 + (L e₁) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [w, e₀, e₁]
    have hLw : L w = ‖w‖ ^ 2 := by rw [hL_apply w, hw_sq]; simp [w, e₀, e₁]; ring
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · rw [← hw_sq, ← hw0]; norm_num
    · have hbd : ‖w‖ ^ 2 ≤ ‖L‖ * ‖w‖ := by
        calc ‖w‖ ^ 2 = ‖L w‖ := by rw [hLw, Real.norm_of_nonneg (sq_nonneg _)]
          _ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
      rw [← hw_sq]; exact pow_le_pow_left₀ (norm_nonneg w)
        (le_of_mul_le_mul_right (by simpa [sq] using hbd) hw_pos) 2
  exact le_antisymm hle hge

/-- For any field $x : \mathbb{R}^2 \to \mathbb{R}$ and point $s$, the squared operator norm of the
Fréchet derivative `fderiv ℝ x s` equals the sum of squared directional partial derivatives along
the standard basis vectors. -/
theorem norm_fderiv_sq_eq_sum_partial_sq (x : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ x s‖ ^ 2 =
      (fderiv ℝ x s (EuclideanSpace.single 0 1)) ^ 2 +
        (fderiv ℝ x s (EuclideanSpace.single 1 1)) ^ 2 :=
  norm_clm_sq_eq_sum_single_sq (fderiv ℝ x s)

/-- Coordinate partial-derivative formula for `glContinuousPotential`. -/
theorem glContinuousPotential_eq_sum_partial (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2) → ℝ) :
    glContinuousPotential lam x =
      (lam / 2) * (∫ s in unitSquare,
          ((fderiv ℝ x s (EuclideanSpace.single 0 1)) ^ 2 +
            (fderiv ℝ x s (EuclideanSpace.single 1 1)) ^ 2)) +
        (1 / (4 * lam)) * (∫ s in unitSquare, (1 - x s ^ 2) ^ 2) := by
  rw [glContinuousPotential_def]; simp_rw [norm_fderiv_sq_eq_sum_partial_sq]

/-- The continuous Ginzburg–Landau potential is nonnegative for all $\lambda > 0$. -/
theorem glContinuousPotential_nonneg {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2) → ℝ) : 0 ≤ glContinuousPotential lam x := by
  rw [glContinuousPotential_def]
  exact add_nonneg
    (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_unitSquare fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_unitSquare fun _ _ ↦ sq_nonneg _))

/-- The gradient-squared integrand of `glContinuousPotential` is integrable on
`unitSquare` whenever `fderiv ℝ x` is continuous on `unitSquare`. -/
theorem integrableOn_fderiv_norm_sq_unitSquare {x : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hdx : ContinuousOn (fderiv ℝ x) unitSquare) :
    IntegrableOn (fun s ↦ ‖fderiv ℝ x s‖ ^ 2) unitSquare volume :=
  (hdx.norm.pow 2).integrableOn_compact isCompact_unitSquare

/-- The double-well integrand of `glContinuousPotential` is integrable on
`unitSquare` whenever `x` is continuous on `unitSquare`. -/
theorem integrableOn_doubleWell_unitSquare {x : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hx : ContinuousOn x unitSquare) :
    IntegrableOn (fun s ↦ (1 - x s ^ 2) ^ 2) unitSquare volume :=
  ((continuousOn_const.sub (hx.pow 2)).pow 2).integrableOn_compact isCompact_unitSquare

/-- Any `C¹` scalar field has integrable gradient and double-well terms on `unitSquare`. -/
theorem integrableOn_glContinuous_of_contDiff {x : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hx : ContDiff ℝ 1 x) :
    IntegrableOn (fun s ↦ ‖fderiv ℝ x s‖ ^ 2) unitSquare volume ∧
      IntegrableOn (fun s ↦ (1 - x s ^ 2) ^ 2) unitSquare volume :=
  ⟨integrableOn_fderiv_norm_sq_unitSquare (hx.continuous_fderiv (by simp)).continuousOn,
    integrableOn_doubleWell_unitSquare hx.continuous.continuousOn⟩

/-- The constant vacuum field $x \equiv 1$ has zero continuous Ginzburg–Landau potential. -/
theorem glContinuousPotential_const_one (lam : ℝ) :
    glContinuousPotential lam (fun _ ↦ 1) = 0 := by simp [glContinuousPotential_def]

/-- The constant vacuum field $x \equiv -1$ has zero continuous Ginzburg–Landau potential. -/
theorem glContinuousPotential_const_neg_one (lam : ℝ) :
    glContinuousPotential lam (fun _ ↦ -1) = 0 := by simp [glContinuousPotential_def]

/-- The linear coordinate field $x(s) = s_0$ has strictly positive Ginzburg–Landau potential
for all $\lambda > 0$. -/
theorem glContinuousPotential_coord_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < glContinuousPotential lam (fun s ↦ s 0) := by
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfderiv : ∀ s : EuclideanSpace ℝ (Fin 2), fderiv ℝ (fun t ↦ t 0) s = proj₀ :=
    fun s ↦ proj₀.fderiv
  have hnorm_proj : ‖proj₀‖ ^ 2 = 1 := by
    rw [norm_clm_sq_eq_sum_single_sq]; simp [proj₀]
  have hgrad_int : ∫ s in unitSquare, ‖fderiv ℝ (fun t ↦ t 0) s‖ ^ 2 = 1 := by
    simp_rw [hfderiv, hnorm_proj]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitSquare,
      ENNReal.toReal_one]
  have hdw_nn : 0 ≤ ∫ s in unitSquare, (1 - (s 0) ^ 2) ^ 2 :=
    setIntegral_nonneg measurableSet_unitSquare fun _ _ ↦ sq_nonneg _
  rw [glContinuousPotential_def, hgrad_int, mul_one]
  linarith [mul_nonneg (show 0 ≤ 1 / (4 * lam) by positivity) hdw_nn]

end ContinuousGinzburgLandau

/-! ### Section 3: 2D Open and Periodic Lattice Graphs and Edge Sums -/

section LatticeGraphs

/-- The finite $m_1 \times m_2$ open rectangular grid graph on `Fin m₁ × Fin m₂`, where two
vertices are adjacent iff their Manhattan ($\ell_1$) distance is `1`. -/
def openGridGraph (m₁ m₂ : ℕ) : SimpleGraph (Fin m₁ × Fin m₂) where
  Adj u v := ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1
  symm := ⟨fun u v h ↦ by
    rwa [← Int.natAbs_neg ((u.1 : ℤ) - v.1), neg_sub,
      ← Int.natAbs_neg ((u.2 : ℤ) - v.2), neg_sub] at h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩
lemma openGridGraph_def (m₁ m₂ : ℕ) :
    openGridGraph m₁ m₂ =
      { Adj := fun u v ↦ ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1
        symm := ⟨fun u v h ↦ by
          rwa [← Int.natAbs_neg ((u.1 : ℤ) - v.1), neg_sub,
            ← Int.natAbs_neg ((u.2 : ℤ) - v.2), neg_sub] at h⟩
        loopless := ⟨fun _ h ↦ by simp at h⟩ } := rfl
@[simp, grind =] lemma openGridGraph_adj {m₁ m₂ : ℕ} {u v : Fin m₁ × Fin m₂} :
    (openGridGraph m₁ m₂).Adj u v ↔
      ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 := Iff.rfl
lemma openGridGraph_adj_iff {m₁ m₂ : ℕ} {u v : Fin m₁ × Fin m₂} :
    (openGridGraph m₁ m₂).Adj u v ↔
      (u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) ∨
        (u.2 = v.2 ∧ ((u.1 : ℕ) + 1 = v.1 ∨ (v.1 : ℕ) + 1 = u.1)) := by
  rw [openGridGraph_adj, Fin.ext_iff, Fin.ext_iff]; omega

/-- Decidability of adjacency in `openGridGraph`. -/
instance instDecidableRelOpenGridGraphAdj (m₁ m₂ : ℕ) :
    DecidableRel (openGridGraph m₁ m₂).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1))

/-- Periodic nearest-neighbor adjacency on a discrete cycle `Fin m` (`a ≠ b` prevents self-loops
when `m ≤ 1`). -/
def cycleAdj (m : ℕ) (a b : Fin m) : Prop :=
  a ≠ b ∧ ((a.1 + 1) % m = b.1 ∨ (b.1 + 1) % m = a.1)
lemma cycleAdj_def (m : ℕ) (a b : Fin m) :
    cycleAdj m a b = (a ≠ b ∧ ((a.1 + 1) % m = b.1 ∨ (b.1 + 1) % m = a.1)) := rfl
@[simp, grind =] lemma cycleAdj_iff {m : ℕ} {a b : Fin m} :
    cycleAdj m a b ↔ a ≠ b ∧ ((a.1 + 1) % m = b.1 ∨ (b.1 + 1) % m = a.1) := Iff.rfl
lemma cycleAdj_symm {m : ℕ} {a b : Fin m} (h : cycleAdj m a b) : cycleAdj m b a :=
  ⟨h.1.symm, h.2.symm⟩
lemma cycleAdj_irrefl {m : ℕ} (a : Fin m) : ¬ cycleAdj m a a := fun h ↦ h.1 rfl

/-- Decidability of `cycleAdj`. -/
instance instDecidableRelCycleAdj (m : ℕ) : DecidableRel (cycleAdj m) :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ ((a.1 + 1) % m = b.1 ∨ (b.1 + 1) % m = a.1)))

/-- The finite $m_1 \times m_2$ periodic torus lattice graph on `Fin m₁ × Fin m₂`. -/
def periodicTorusGraph (m₁ m₂ : ℕ) : SimpleGraph (Fin m₁ × Fin m₂) where
  Adj u v := (u.1 = v.1 ∧ cycleAdj m₂ u.2 v.2) ∨ (u.2 = v.2 ∧ cycleAdj m₁ u.1 v.1)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, cycleAdj_symm h2⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, cycleAdj_symm h2⟩)⟩
  loopless := ⟨fun u h ↦ h.elim (fun ⟨_, h2⟩ ↦ cycleAdj_irrefl u.2 h2)
    (fun ⟨_, h2⟩ ↦ cycleAdj_irrefl u.1 h2)⟩
lemma periodicTorusGraph_def (m₁ m₂ : ℕ) :
    periodicTorusGraph m₁ m₂ =
      { Adj := fun u v ↦ (u.1 = v.1 ∧ cycleAdj m₂ u.2 v.2) ∨ (u.2 = v.2 ∧ cycleAdj m₁ u.1 v.1)
        symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, cycleAdj_symm h2⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, cycleAdj_symm h2⟩)⟩
        loopless := ⟨fun u h ↦ h.elim (fun ⟨_, h2⟩ ↦ cycleAdj_irrefl u.2 h2)
          (fun ⟨_, h2⟩ ↦ cycleAdj_irrefl u.1 h2)⟩ } := rfl
@[simp, grind =] lemma periodicTorusGraph_adj {m₁ m₂ : ℕ} {u v : Fin m₁ × Fin m₂} :
    (periodicTorusGraph m₁ m₂).Adj u v ↔
      (u.1 = v.1 ∧ cycleAdj m₂ u.2 v.2) ∨ (u.2 = v.2 ∧ cycleAdj m₁ u.1 v.1) := Iff.rfl

/-- Decidability of adjacency in `periodicTorusGraph`. -/
instance instDecidableRelPeriodicTorusGraphAdj (m₁ m₂ : ℕ) :
    DecidableRel (periodicTorusGraph m₁ m₂).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u.1 = v.1 ∧ cycleAdj m₂ u.2 v.2) ∨ (u.2 = v.2 ∧ cycleAdj m₁ u.1 v.1)))
private lemma cycleAdj_of_succ_eq {m : ℕ} {a b : Fin m}
    (h : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) : cycleAdj m a b := by
  rcases h with h | h
  · exact ⟨Fin.ne_of_val_ne (by omega), Or.inl (by rw [h, Nat.mod_eq_of_lt b.2])⟩
  · exact ⟨Fin.ne_of_val_ne (by omega), Or.inr (by rw [h, Nat.mod_eq_of_lt a.2])⟩

/-- The open rectangular grid graph is a subgraph of the periodic torus graph. -/
theorem openGridGraph_le_periodicTorusGraph (m₁ m₂ : ℕ) :
    openGridGraph m₁ m₂ ≤ periodicTorusGraph m₁ m₂ := by
  intro u v huv; rw [openGridGraph_adj_iff] at huv
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, cycleAdj_of_succ_eq h2⟩
  · exact Or.inr ⟨h1, cycleAdj_of_succ_eq h2⟩
private lemma cycle_succ_val {m : ℕ} (a : Fin m) :
    (a.1 + 1) % m = if a.1 + 1 < m then a.1 + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a.1 + 1 = m by omega, Nat.mod_self]
private lemma cycle_pred_val {m : ℕ} (hm : 3 ≤ m) (a : Fin m) :
    (a.1 + (m - 1)) % m = if a.1 = 0 then m - 1 else a.1 - 1 := by
  split_ifs with h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show a.1 + (m - 1) = (a.1 - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
private lemma cycleAdj_iff_fin_add_sub {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    cycleAdj m a b ↔
      b = ⟨(a.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
        b = ⟨(a.1 + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inl (Fin.ext h.symm)
    · refine Or.inr (Fin.ext ?_); change b.1 = (a.1 + (m - 1)) % m
      rw [cycle_pred_val hm a]; rw [cycle_succ_val b] at h; split_ifs at h ⊢ <;> omega
  · rintro (rfl | rfl)
    · refine ⟨Fin.ne_of_val_ne ?_, Or.inl rfl⟩
      change a.1 ≠ (a.1 + 1) % m; rw [cycle_succ_val a]; split_ifs <;> omega
    · refine ⟨Fin.ne_of_val_ne ?_, Or.inr ?_⟩
      · change a.1 ≠ (a.1 + (m - 1)) % m; rw [cycle_pred_val hm a]; split_ifs <;> omega
      · change (((a.1 + (m - 1)) % m) + 1) % m = a.1; rw [cycle_pred_val hm a]
        split_ifs with h0
        · rw [show m - 1 + 1 = m by omega, Nat.mod_self]; omega
        · rw [show a.1 - 1 + 1 = a.1 by omega, Nat.mod_eq_of_lt a.2]
private lemma cycle_neighbors_ne {m : ℕ} (hm : 3 ≤ m) (a : Fin m) :
    (⟨(a.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠
      ⟨(a.1 + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
  intro h; have hv : (a.1 + 1) % m = (a.1 + (m - 1)) % m := congrArg Fin.val h
  rw [cycle_succ_val a, cycle_pred_val hm a] at hv; split_ifs at hv <;> omega

/-- Every vertex of `periodicTorusGraph m₁ m₂` has degree `4` whenever `3 ≤ m₁` and
`3 ≤ m₂`. -/
theorem degree_periodicTorusGraph_eq_four {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂)
    (u : Fin m₁ × Fin m₂) : (periodicTorusGraph m₁ m₂).degree u = 4 := by
  classical
  let nR : Fin m₁ × Fin m₂ := (u.1, ⟨(u.2.1 + 1) % m₂, Nat.mod_lt _ (by omega)⟩)
  let nL : Fin m₁ × Fin m₂ := (u.1, ⟨(u.2.1 + (m₂ - 1)) % m₂, Nat.mod_lt _ (by omega)⟩)
  let nD : Fin m₁ × Fin m₂ := (⟨(u.1.1 + 1) % m₁, Nat.mod_lt _ (by omega)⟩, u.2)
  let nU : Fin m₁ × Fin m₂ := (⟨(u.1.1 + (m₁ - 1)) % m₁, Nat.mod_lt _ (by omega)⟩, u.2)
  have hnRL : nR ≠ nL := fun h ↦ cycle_neighbors_ne hm₂ u.2 (congrArg Prod.snd h)
  have hnDU : nD ≠ nU := fun h ↦ cycle_neighbors_ne hm₁ u.1 (congrArg Prod.fst h)
  have hu_nD : u.1 ≠ nD.1 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [show nD.1.1 = (u.1.1 + 1) % m₁ by rfl, cycle_succ_val u.1] at hv
    split_ifs at hv <;> omega
  have hu_nU : u.1 ≠ nU.1 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [show nU.1.1 = (u.1.1 + (m₁ - 1)) % m₁ by rfl, cycle_pred_val hm₁ u.1] at hv
    split_ifs at hv <;> omega
  have hmem : (periodicTorusGraph m₁ m₂).neighborFinset u = {nR, nL, nD, nU} := by
    ext v; rw [SimpleGraph.mem_neighborFinset, periodicTorusGraph_adj,
      cycleAdj_iff_fin_add_sub hm₂, cycleAdj_iff_fin_add_sub hm₁]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
      · exact Or.inl (Prod.ext h1.symm h2)
      · exact Or.inr (Or.inl (Prod.ext h1.symm h2))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext h2 h1.symm)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext h2 h1.symm)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hmem]
  have hnRD : nR ≠ nD := fun h ↦ hu_nD (by simpa [nR, nD] using congrArg Prod.fst h)
  have hnRU : nR ≠ nU := fun h ↦ hu_nU (by simpa [nR, nU] using congrArg Prod.fst h)
  have hnLD : nL ≠ nD := fun h ↦ hu_nD (by simpa [nL, nD] using congrArg Prod.fst h)
  have hnLU : nL ≠ nU := fun h ↦ hu_nU (by simpa [nL, nU] using congrArg Prod.fst h)
  rw [Finset.card_insert_of_notMem (by simp [hnRL, hnRD, hnRU]),
    Finset.card_insert_of_notMem (by simp [hnLD, hnLU]),
    Finset.card_insert_of_notMem (by simp [hnDU]), Finset.card_singleton]

/-- A periodic torus lattice of dimensions `m₁, m₂ ≥ 3` has `2 * m₁ * m₂` unordered edges. -/
theorem card_edgeFinset_periodicTorusGraph {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂) :
    (periodicTorusGraph m₁ m₂).edgeFinset.card = 2 * m₁ * m₂ := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (periodicTorusGraph m₁ m₂)
  simp_rw [degree_periodicTorusGraph_eq_four hm₁ hm₂] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul] at hsum
  nlinarith

/-- Sum of a symmetric vertex-pair observable $f(v, w) = f(w, v)$ over all unordered edges
$e = \{v, w\} \in E(G)$ of a finite graph $G$. -/
def edgeSum {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → M) (hf : ∀ v w, f v w = f w v) : M :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e
lemma edgeSum_def {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → M) (hf : ∀ v w, f v w = f w v) :
    edgeSum G f hf = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := rfl

/-- Sum of $f(v, w)$ over all ordered adjacent vertex pairs $(v, w)$ with `G.Adj v w`. -/
def orderedAdjSum {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → M) : M :=
  ∑ v : V, ∑ w : V, if G.Adj v w then f v w else 0
lemma orderedAdjSum_def {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → M) :
    orderedAdjSum G f = ∑ v : V, ∑ w : V, if G.Adj v w then f v w else 0 := rfl

/-- For any symmetric pair observable $f(v, w) = f(w, v)$, the ordered adjacent-pair sum is
twice the unordered edge sum: $\sum_{v} \sum_{w : v \sim w} f(v, w) =
2 \cdot \sum_{e \in E(G)} f(e)$. -/
theorem orderedAdjSum_eq_two_nsmul_edgeSum {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → M) (hf : ∀ v w, f v w = f w v) :
    orderedAdjSum G f = 2 • edgeSum G f hf := by
  classical
  have hord : orderedAdjSum G f = ∑ d : G.Dart, f d.fst d.snd := by
    rw [orderedAdjSum_def, ← Fintype.sum_prod_type',
      ← Finset.sum_filter (p := fun p : V × V ↦ G.Adj p.1 p.2) (s := Finset.univ)]
    refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.1 hp).2⟩ : G.Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg SimpleGraph.Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.2 ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hord, edgeSum_def, Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to
    (g := SimpleGraph.Dart.edge) (s := Finset.univ) (t := G.edgeFinset)
    (fun d _ ↦ SimpleGraph.mem_edgeFinset.2 d.edge_mem) (fun d ↦ f d.fst d.snd)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ v w =>
    let d₀ : G.Dart := ⟨(v, w), SimpleGraph.mem_edgeFinset.1 he⟩
    have hfib : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(v, w)) = {d₀, d₀.symm} := by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, SimpleGraph.Dart.ext_iff, Prod.ext_iff, d₀]
      change s(d.fst, d.snd) = s(v, w) ↔
        d.toProd.1 = v ∧ d.toProd.2 = w ∨ d.toProd.1 = w ∧ d.toProd.2 = v
      rw [Sym2.eq_iff]
    rw [hfib, Finset.sum_pair d₀.symm_ne.symm]; simp [d₀, hf v w, two_nsmul]

/-- Real-scalar form of `orderedAdjSum_eq_two_nsmul_edgeSum`. -/
theorem orderedAdjSum_eq_two_mul_edgeSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ) (hf : ∀ v w, f v w = f w v) :
    orderedAdjSum G f = 2 * edgeSum G f hf := by
  rw [orderedAdjSum_eq_two_nsmul_edgeSum, nsmul_eq_mul, Nat.cast_ofNat]

/-- An unordered edge sum of nonnegative real terms is nonnegative. -/
theorem edgeSum_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : V → V → ℝ} (hf : ∀ v w, f v w = f w v) (hnn : ∀ v w, 0 ≤ f v w) :
    0 ≤ edgeSum G f hf := by
  rw [edgeSum_def]; refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with | _ v w => exact hnn v w

/-- Congruence of `edgeSum` under agreement on adjacent vertex pairs. -/
theorem edgeSum_congr {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {f g : V → V → M} (hf : ∀ v w, f v w = f w v) (hg : ∀ v w, g v w = g w v)
    (hfg : ∀ v w, G.Adj v w → f v w = g v w) : edgeSum G f hf = edgeSum G g hg := by
  rw [edgeSum_def, edgeSum_def]; refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ v w => exact hfg v w (SimpleGraph.mem_edgeFinset.1 he)

end LatticeGraphs

/-! ### Section 4: Discrete Ginzburg–Landau Potential and Periodic Example 1 -/

section DiscreteGinzburgLandau

/-- Discrete Ginzburg–Landau potential on a finite graph $G$ with grid spacing $h > 0$ and
coupling $\lambda > 0$:
$V(x) = \frac{\lambda}{2} \sum_{\{v, w\} \in E(G)} \left(\frac{x_v - x_w}{h}\right)^2 +
\frac{1}{4\lambda} \sum_{v \in V} (1 - x_v^2)^2$. -/
def glDiscretePotential {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h lam : ℝ) (x : V → ℝ) : ℝ :=
  (lam / 2) * edgeSum G (fun v w ↦ ((x v - x w) / h) ^ 2)
      (fun v w ↦ by rw [← neg_sub (x w) (x v), neg_div, neg_sq]) +
    (1 / (4 * lam)) * ∑ v : V, (1 - x v ^ 2) ^ 2
lemma glDiscretePotential_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h lam : ℝ) (x : V → ℝ) :
    glDiscretePotential G h lam x =
      (lam / 2) * edgeSum G (fun v w ↦ ((x v - x w) / h) ^ 2)
          (fun v w ↦ by rw [← neg_sub (x w) (x v), neg_div, neg_sq]) +
        (1 / (4 * lam)) * ∑ v : V, (1 - x v ^ 2) ^ 2 := rfl

/-- Ordered adjacent-pair expression for `glDiscretePotential`, introducing a factor of
`1/2` (`lam / 4`) to compensate double counting of unordered edges. -/
theorem glDiscretePotential_eq_orderedAdjSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h lam : ℝ) (x : V → ℝ) :
    glDiscretePotential G h lam x =
      (lam / 4) * orderedAdjSum G (fun v w ↦ ((x v - x w) / h) ^ 2) +
        (1 / (4 * lam)) * ∑ v : V, (1 - x v ^ 2) ^ 2 := by
  rw [glDiscretePotential_def, orderedAdjSum_eq_two_mul_edgeSum G _
    (fun v w ↦ by rw [← neg_sub (x w) (x v), neg_div, neg_sq])]; ring

/-- The discrete Ginzburg–Landau potential is nonnegative for $h > 0$ and $\lambda > 0$. -/
theorem glDiscretePotential_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam)
    (x : V → ℝ) : 0 ≤ glDiscretePotential G h lam x := by
  rw [glDiscretePotential_def]
  have h1 : 0 ≤ edgeSum G (fun v w ↦ ((x v - x w) / h) ^ 2)
      (fun v w ↦ by rw [← neg_sub (x w) (x v), neg_div, neg_sq]) :=
    edgeSum_nonneg G _ fun v w ↦ by
      rw [div_pow]; exact div_nonneg (sq_nonneg _) (pow_nonneg hh.le 2)
  exact add_nonneg (mul_nonneg (by positivity) h1)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Unnormalized discrete Boltzmann tensor $P(i) = \exp(-V(x_{i_\bullet}))$ associated with
`glDiscretePotential` on state values `grid : Fin n → ℝ`. -/
def glBoltzmannTensor {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h lam : ℝ) {n : ℕ} (grid : Fin n → ℝ) (i : V → Fin n) : ℝ :=
  boltzmannWeight (fun j : V → Fin n ↦ glDiscretePotential G h lam (fun v ↦ grid (j v))) i
lemma glBoltzmannTensor_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h lam : ℝ) {n : ℕ} (grid : Fin n → ℝ) (i : V → Fin n) :
    glBoltzmannTensor G h lam grid i =
      Real.exp (-glDiscretePotential G h lam (fun v ↦ grid (i v))) := rfl
/-- Every entry of `glBoltzmannTensor` is strictly positive. -/
theorem glBoltzmannTensor_pos {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h lam : ℝ) {n : ℕ} (grid : Fin n → ℝ) (i : V → Fin n) :
    0 < glBoltzmannTensor G h lam grid i := boltzmannWeight_pos _ i
/-- Every entry of `glBoltzmannTensor` is at most `1` when $h > 0$ and $\lambda > 0$. -/
theorem glBoltzmannTensor_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) {n : ℕ} (grid : Fin n → ℝ) (i : V → Fin n) :
    glBoltzmannTensor G h lam grid i ≤ 1 :=
  boltzmannWeight_le_one_of_nonneg (glDiscretePotential_nonneg G hh hlam _)

/-- Periodic-lattice Ginzburg–Landau potential
$V_{\mathrm{per}}(x) = \frac{\gamma}{2d} \sum_{\{v, w\} \in E(G)} (x_v - x_w)^2 +
\frac{\lambda}{d} \sum_{v \in V} (x_v^2 - 1)^2$, where $d = |V|$.
Here `edgeSum` sums over unordered nearest-neighbor edges $\{v, w\} \in E(G)$; see
`glPeriodicPotential_eq_orderedAdjSum` for the factor-of-2 conversion to ordered
adjacent pairs. -/
def glPeriodicPotential {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ lam : ℝ) (x : V → ℝ) : ℝ :=
  (γ / (2 * (Fintype.card V : ℝ))) *
      edgeSum G (fun v w ↦ (x v - x w) ^ 2) (fun v w ↦ by rw [← neg_sub (x w) (x v), neg_sq]) +
    (lam / (Fintype.card V : ℝ)) * ∑ v : V, (x v ^ 2 - 1) ^ 2
lemma glPeriodicPotential_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ lam : ℝ) (x : V → ℝ) :
    glPeriodicPotential G γ lam x =
      (γ / (2 * (Fintype.card V : ℝ))) *
          edgeSum G (fun v w ↦ (x v - x w) ^ 2)
            (fun v w ↦ by rw [← neg_sub (x w) (x v), neg_sq]) +
        (lam / (Fintype.card V : ℝ)) * ∑ v : V, (x v ^ 2 - 1) ^ 2 := rfl

/-- Ordered adjacent-pair form of `glPeriodicPotential`. -/
theorem glPeriodicPotential_eq_orderedAdjSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ lam : ℝ) (x : V → ℝ) :
    glPeriodicPotential G γ lam x =
      (γ / (4 * (Fintype.card V : ℝ))) * orderedAdjSum G (fun v w ↦ (x v - x w) ^ 2) +
        (lam / (Fintype.card V : ℝ)) * ∑ v : V, (x v ^ 2 - 1) ^ 2 := by
  rw [glPeriodicPotential_def, orderedAdjSum_eq_two_mul_edgeSum G _
    (fun v w ↦ by rw [← neg_sub (x w) (x v), neg_sq])]; ring

/-- `glPeriodicPotential` is nonnegative on a nonempty vertex set for
$\gamma, \lambda \ge 0$. -/
theorem glPeriodicPotential_nonneg {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (x : V → ℝ) : 0 ≤ glPeriodicPotential G γ lam x := by
  rw [glPeriodicPotential_def]
  have hd : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  exact add_nonneg
    (mul_nonneg (div_nonneg hγ (by linarith)) (edgeSum_nonneg G _ fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (div_nonneg hlam hd.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Unnormalized periodic Ginzburg–Landau tensor
$P(i) = \exp(-\beta V_{\mathrm{per}}(x_{i_\bullet}))$. -/
def glPeriodicTensor {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β γ lam : ℝ) {n : ℕ} (grid : Fin n → ℝ) (i : V → Fin n) : ℝ :=
  boltzmannWeight (fun j : V → Fin n ↦ β * glPeriodicPotential G γ lam (fun v ↦ grid (j v))) i
lemma glPeriodicTensor_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β γ lam : ℝ) {n : ℕ} (grid : Fin n → ℝ) (i : V → Fin n) :
    glPeriodicTensor G β γ lam grid i =
      Real.exp (-(β * glPeriodicPotential G γ lam (fun v ↦ grid (i v)))) := rfl

/-- Every entry of `glPeriodicTensor` is strictly positive. -/
theorem glPeriodicTensor_pos {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β γ lam : ℝ) {n : ℕ} (grid : Fin n → ℝ) (i : V → Fin n) :
    0 < glPeriodicTensor G β γ lam grid i := boltzmannWeight_pos _ i

/-- Every entry of `glPeriodicTensor` is at most `1` when $0 < |V|$ and
$\beta, \gamma, \lambda \ge 0$. -/
theorem glPeriodicTensor_le_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β γ lam : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) {n : ℕ} (grid : Fin n → ℝ) (i : V → Fin n) :
    glPeriodicTensor G β γ lam grid i ≤ 1 :=
  boltzmannWeight_le_one_of_nonneg (mul_nonneg hβ (glPeriodicPotential_nonneg G hγ hlam _))

/-- Normalized probability mass function for the periodic Ginzburg–Landau tensor. -/
def glPeriodicPMF {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β γ lam : ℝ) {n : ℕ} [NeZero n] (grid : Fin n → ℝ) :
    PMF (V → Fin n) :=
  normalizedPMF (glPeriodicTensor G β γ lam grid)
    (fun i ↦ (glPeriodicTensor_pos G β γ lam grid i).le)
    (by simpa [partitionSum_def] using
      partitionSum_pos fun i ↦ glPeriodicTensor_pos G β γ lam grid i)

@[simp, grind =] lemma glPeriodicPMF_apply_toReal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ lam : ℝ) {n : ℕ} [NeZero n]
    (grid : Fin n → ℝ) (i : V → Fin n) :
    (glPeriodicPMF G β γ lam grid i).toReal =
      glPeriodicTensor G β γ lam grid i / partitionSum (glPeriodicTensor G β γ lam grid) := by
  rw [glPeriodicPMF, normalizedPMF_apply_toReal, partitionSum_def]

/-- Uniformly spaced 21-point grid on $[-2, 2]$ for the `4 × 8` periodic Ginzburg–Landau
example. -/
def glExampleGrid : Fin 21 → ℝ := fun i ↦ -2 + (i : ℝ) / 5
/-- Endpoints of `glExampleGrid` are `-2` and `2`. -/
theorem glExampleGrid_endpoints :
    glExampleGrid 0 = -2 ∧ glExampleGrid ⟨20, by decide⟩ = 2 := by norm_num [glExampleGrid]
/-- Unnormalized `4 × 8` (`d = 32, n = 21`) periodic Ginzburg–Landau tensor at
$\beta = 16, \gamma = 0.10, \lambda = 0.25$. -/
def glExampleTensor : (Fin 4 × Fin 8 → Fin 21) → ℝ :=
  glPeriodicTensor (periodicTorusGraph 4 8) 16 (1 / 10) (1 / 4) glExampleGrid
/-- Normalized `PMF` of the `4 × 8` periodic Ginzburg–Landau example. -/
def glExamplePMF : PMF (Fin 4 × Fin 8 → Fin 21) :=
  glPeriodicPMF (periodicTorusGraph 4 8) 16 (1 / 10) (1 / 4) glExampleGrid

/-- The `4 × 8` Ginzburg–Landau lattice has dimension `d = 32`, `64` unordered edges,
every entry in `(0, 1]`, attains `1` at the uniform vacuum `x ≡ 1`, and is strictly less than
`1` at `x ≡ 0`. -/
theorem glExampleTensor_properties :
    Fintype.card (Fin 4 × Fin 8) = 32 ∧
      (periodicTorusGraph 4 8).edgeFinset.card = 64 ∧
      (∀ i, 0 < glExampleTensor i ∧ glExampleTensor i ≤ 1) ∧
      glExampleTensor (fun _ ↦ ⟨15, by decide⟩) = 1 ∧
      glExampleTensor (fun _ ↦ ⟨10, by decide⟩) < 1 := by
  refine ⟨by decide, card_edgeFinset_periodicTorusGraph (by decide) (by decide), fun i ↦
    ⟨glPeriodicTensor_pos _ _ _ _ _ _,
      glPeriodicTensor_le_one _ (by norm_num) (by norm_num) (by norm_num) _ _⟩, ?_, ?_⟩
  · have hconst1 : (fun _ : Fin 4 × Fin 8 ↦ glExampleGrid ⟨15, by decide⟩) = fun _ ↦ 1 := by
      ext; norm_num [glExampleGrid]
    have hpot1 : glPeriodicPotential (periodicTorusGraph 4 8) (1 / 10) (1 / 4)
        (fun _ ↦ glExampleGrid ⟨15, by decide⟩) = 0 := by
      rw [hconst1, glPeriodicPotential_def, edgeSum_def]
      rw [Finset.sum_eq_zero fun e _ ↦ by induction e using Sym2.ind; simp]; simp
    rw [glExampleTensor, glPeriodicTensor_def, hpot1]; simp
  · have hconst0 : (fun _ : Fin 4 × Fin 8 ↦ glExampleGrid ⟨10, by decide⟩) = fun _ ↦ 0 := by
      ext; norm_num [glExampleGrid]
    have hpot : glPeriodicPotential (periodicTorusGraph 4 8) (1 / 10) (1 / 4)
        (fun _ ↦ glExampleGrid ⟨10, by decide⟩) = 1 / 4 := by
      rw [hconst0, glPeriodicPotential_def, edgeSum_def]
      rw [Finset.sum_eq_zero fun e _ ↦ by induction e using Sym2.ind; simp, mul_zero, zero_add]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [glExampleTensor, glPeriodicTensor_def, hpot]; norm_num [Real.exp_lt_one_iff]

end DiscreteGinzburgLandau

/-! ### Section 5: Example 2 — Heavy-Tailed Multivariate Cauchy Tensor -/

section MultivariateCauchy

/-- Heavy-tailed multivariate Cauchy tensor
$P(i_1, \ldots, i_d) = \left(1 + \sum_{k=1}^d x_{i_k}^2\right)^{-1}$ for grid values
`x : Fin n → ℝ` and multi-index `i : Fin d → Fin n`. -/
def cauchyTensor {d n : ℕ} (x : Fin n → ℝ) (i : Fin d → Fin n) : ℝ :=
  1 / (1 + ∑ k : Fin d, (x (i k)) ^ 2)
lemma cauchyTensor_def {d n : ℕ} (x : Fin n → ℝ) (i : Fin d → Fin n) :
    cauchyTensor x i = 1 / (1 + ∑ k : Fin d, (x (i k)) ^ 2) := rfl
/-- Every entry of `cauchyTensor` is strictly positive. -/
theorem cauchyTensor_pos {d n : ℕ} (x : Fin n → ℝ) (i : Fin d → Fin n) :
    0 < cauchyTensor x i := by
  have hsum : 0 ≤ ∑ k : Fin d, (x (i k)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [cauchyTensor_def]; exact div_pos zero_lt_one (by linarith)
/-- Every entry of `cauchyTensor` is at most `1`. -/
theorem cauchyTensor_le_one {d n : ℕ} (x : Fin n → ℝ) (i : Fin d → Fin n) :
    cauchyTensor x i ≤ 1 := by
  have hsum : 0 ≤ ∑ k : Fin d, (x (i k)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [cauchyTensor_def]; exact div_le_one_of_le₀ (by linarith) (by linarith)
/-- Full permutation symmetry of `cauchyTensor` under any permutation
$\sigma \in S_d$ of coordinates. -/
theorem cauchyTensor_perm {d n : ℕ} (x : Fin n → ℝ) (i : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    cauchyTensor x (i ∘ σ) = cauchyTensor x i := by
  rw [cauchyTensor_def, cauchyTensor_def]; congr 2; exact Equiv.sum_comp σ fun k ↦ (x (i k)) ^ 2
/-- Normalized probability mass function associated with `cauchyTensor`. -/
def cauchyPMF {d n : ℕ} [NeZero n] (x : Fin n → ℝ) : PMF (Fin d → Fin n) :=
  normalizedPMF (cauchyTensor x) (fun i ↦ (cauchyTensor_pos x i).le)
    (by simpa [partitionSum_def] using partitionSum_pos fun i ↦ cauchyTensor_pos x i)
@[simp, grind =] lemma cauchyPMF_apply_toReal {d n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (i : Fin d → Fin n) :
    (cauchyPMF x i).toReal = cauchyTensor x i / partitionSum (cauchyTensor (d := d) x) := by
  rw [cauchyPMF, normalizedPMF_apply_toReal, partitionSum_def]
/-- Uniformly spaced 50-point grid on $[0, 2]$ for the `d = 30` multivariate Cauchy example. -/
def cauchyExampleGrid : Fin 50 → ℝ := fun i ↦ 2 * (i : ℝ) / 49
/-- Endpoints of `cauchyExampleGrid` are `0` and `2`. -/
theorem cauchyExampleGrid_endpoints :
    cauchyExampleGrid 0 = 0 ∧ cauchyExampleGrid ⟨49, by decide⟩ = 2 := by
  norm_num [cauchyExampleGrid]
/-- Unnormalized `d = 30, n = 50` multivariate Cauchy tensor. -/
def cauchyExampleTensor : (Fin 30 → Fin 50) → ℝ := cauchyTensor cauchyExampleGrid
/-- Normalized `PMF` of the `d = 30, n = 50` multivariate Cauchy example. -/
def cauchyExamplePMF : PMF (Fin 30 → Fin 50) := cauchyPMF cauchyExampleGrid
/-- Exact boundary evaluations of `cauchyExampleTensor` at the origin `(0, …, 0)`
and corner `(2, …, 2)`. -/
theorem cauchyExampleTensor_values :
    cauchyExampleTensor (fun _ ↦ 0) = 1 ∧
      cauchyExampleTensor (fun _ ↦ ⟨49, by decide⟩) = 1 / 121 := by
  have h0 : cauchyExampleGrid 0 = 0 := by norm_num [cauchyExampleGrid]
  have h49 : cauchyExampleGrid ⟨49, by decide⟩ = 2 := by norm_num [cauchyExampleGrid]
  constructor
  · simp [cauchyExampleTensor, cauchyTensor_def, h0]
  · simp only [cauchyExampleTensor, cauchyTensor_def, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [h49]; norm_num

end MultivariateCauchy

/-! ### Section 6: Example 3 — Ferromagnetic 2D Ising Model -/

section IsingModel

/-- Binary Ising spin value $s_i \in \{-1, +1\}$ mapping `0 ↦ -1` and `1 ↦ 1`. -/
def isingSpin (i : Fin 2) : ℝ := if i = 0 then -1 else 1
lemma isingSpin_def (i : Fin 2) : isingSpin i = if i = 0 then -1 else 1 := rfl
@[simp, grind =] lemma isingSpin_zero : isingSpin 0 = -1 := by simp [isingSpin_def]
@[simp, grind =] lemma isingSpin_one : isingSpin 1 = 1 := by simp [isingSpin_def]

/-- Every Ising spin lies in `{-1, 1}`. -/
theorem isingSpin_mem (i : Fin 2) : isingSpin i = -1 ∨ isingSpin i = 1 := by
  fin_cases i <;> simp

@[simp, grind =] theorem isingSpin_sq (i : Fin 2) : (isingSpin i) ^ 2 = 1 := by
  fin_cases i <;> simp

@[simp, grind =] theorem isingSpin_flip (i : Fin 2) : isingSpin (1 - i) = -isingSpin i := by
  fin_cases i <;> simp

/-- Ferromagnetic Ising energy $E(s) = -\sum_{\{v, w\} \in E(G)} s_{v} s_{w}$ on a finite
graph $G$. -/
def isingEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → Fin 2) : ℝ :=
  -edgeSum G (fun v w ↦ isingSpin (s v) * isingSpin (s w)) (fun _ _ ↦ mul_comm _ _)
lemma isingEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → Fin 2) : isingEnergy G s =
      -edgeSum G (fun v w ↦ isingSpin (s v) * isingSpin (s w)) (fun _ _ ↦ mul_comm _ _) := rfl

/-- Unnormalized ferromagnetic Ising Boltzmann weight
$P(s) = \exp(\beta \sum_{\{v, w\} \in E(G)} s_{v} s_{w})$. -/
def isingWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (s : V → Fin 2) : ℝ :=
  Real.exp (β * edgeSum G (fun v w ↦ isingSpin (s v) * isingSpin (s w)) (fun _ _ ↦ mul_comm _ _))
lemma isingWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (s : V → Fin 2) : isingWeight G β s =
      Real.exp (β * edgeSum G (fun v w ↦ isingSpin (s v) * isingSpin (s w))
        (fun _ _ ↦ mul_comm _ _)) := rfl

/-- Bridge expressing `isingWeight` as a `boltzmannWeight` of
$\beta E_{\mathrm{Ising}}(s)$. -/
theorem isingWeight_eq_boltzmannWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (s : V → Fin 2) :
    isingWeight G β s = boltzmannWeight (fun σ ↦ β * isingEnergy G σ) s := by
  rw [isingWeight_def, boltzmannWeight_def, isingEnergy_def]; ring_nf

/-- Every Ising Boltzmann weight is strictly positive. -/
theorem isingWeight_pos {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (s : V → Fin 2) : 0 < isingWeight G β s := Real.exp_pos _

/-- Global $\mathbb{Z}/2\mathbb{Z}$ spin-flip invariance of the ferromagnetic Ising weight under
$s \mapsto (v \mapsto 1 - s_v)$. -/
theorem isingWeight_flip {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (s : V → Fin 2) :
    isingWeight G β (fun v ↦ 1 - s v) = isingWeight G β s := by
  rw [isingWeight_def, isingWeight_def]; congr 2
  exact edgeSum_congr G _ _ fun _ _ _ ↦ by simp

/-- Normalized Ising probability mass function on a finite graph $G$ at inverse temperature
$\beta$. -/
def isingPMF {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) : PMF (V → Fin 2) :=
  normalizedPMF (isingWeight G β) (fun s ↦ (isingWeight_pos G β s).le)
    (by simpa [partitionSum_def] using partitionSum_pos fun s ↦ isingWeight_pos G β s)

@[simp, grind =] lemma isingPMF_apply_toReal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (s : V → Fin 2) :
    (isingPMF G β s).toReal = isingWeight G β s / partitionSum (isingWeight G β) := by
  rw [isingPMF, normalizedPMF_apply_toReal, partitionSum_def]

/-- Global $\mathbb{Z}/2\mathbb{Z}$ spin-flip invariance of `isingPMF`. -/
theorem isingPMF_flip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (s : V → Fin 2) :
    isingPMF G β (fun v ↦ 1 - s v) = isingPMF G β s := by simp [isingPMF, isingWeight_flip]

/-- Normalized `PMF` of the `4 × 8` periodic Ising model at $\beta = 0.10$. -/
def isingExamplePMF : PMF (Fin 4 × Fin 8 → Fin 2) :=
  isingPMF (periodicTorusGraph 4 8) (1 / 10)

/-- Checkerboard spin configuration on a `Fin m₁ × Fin m₂` lattice. -/
def checkerboardSpin {m₁ m₂ : ℕ} : Fin m₁ × Fin m₂ → Fin 2 :=
  fun v ↦ ⟨(v.1.1 + v.2.1) % 2, Nat.mod_lt _ (by decide)⟩
private lemma cycleAdj_mod_two {m : ℕ} (hm : m % 2 = 0) {a b : Fin m} (h : cycleAdj m a b) :
    (a.1 + b.1) % 2 = 1 := by
  have h2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm
  rcases h with ⟨_, hc | hc⟩ <;>
    · have hm2 := congrArg (· % 2) hc; rw [Nat.mod_mod_of_dvd _ h2] at hm2; omega
private lemma checkerboardSpin_adj_4x8 (u v : Fin 4 × Fin 8)
    (h : (periodicTorusGraph 4 8).Adj u v) :
    isingSpin (checkerboardSpin u) * isingSpin (checkerboardSpin v) = -1 := by
  have hsum : ((u.1.1 + u.2.1) + (v.1.1 + v.2.1)) % 2 = 1 := by
    rcases h with ⟨hrow, hc⟩ | ⟨hcol, hc⟩
    · have hc2 := cycleAdj_mod_two (by decide : 8 % 2 = 0) hc
      have hr : u.1.1 = v.1.1 := congrArg Fin.val hrow; omega
    · have hr2 := cycleAdj_mod_two (by decide : 4 % 2 = 0) hc
      have hc' : u.2.1 = v.2.1 := congrArg Fin.val hcol; omega
  rcases Nat.mod_two_eq_zero_or_one (u.1.1 + u.2.1) with hu | hu <;>
    rcases Nat.mod_two_eq_zero_or_one (v.1.1 + v.2.1) with hv | hv <;>
    first | omega | simp [checkerboardSpin, hu, hv]

/-- On the `4 × 8` torus at $\beta = 1/10$, the ferromagnetic all-spin-down configuration has
weight $\exp(32/5)$ while the checkerboard antiferromagnetic configuration has weight
$\exp(-32/5) < 1 < \exp(32/5)$. -/
theorem isingExample_weights :
    isingWeight (periodicTorusGraph 4 8) (1 / 10) (fun _ ↦ 0) = Real.exp (32 / 5) ∧
      isingWeight (periodicTorusGraph 4 8) (1 / 10) checkerboardSpin = Real.exp (-(32 / 5)) ∧
      isingWeight (periodicTorusGraph 4 8) (1 / 10) checkerboardSpin < 1 ∧
      1 < isingWeight (periodicTorusGraph 4 8) (1 / 10) (fun _ ↦ 0) := by
  have hedges : (periodicTorusGraph 4 8).edgeFinset.card = 64 :=
    card_edgeFinset_periodicTorusGraph (by decide) (by decide)
  have hall0 : isingWeight (periodicTorusGraph 4 8) (1 / 10) (fun _ ↦ 0) = Real.exp (32 / 5) := by
    rw [isingWeight_def, edgeSum_def]
    have hconst : ∀ e ∈ (periodicTorusGraph 4 8).edgeFinset,
        Sym2.lift ⟨fun _ _ : Fin 4 × Fin 8 ↦ isingSpin 0 * isingSpin 0,
          fun _ _ ↦ mul_comm _ _⟩ e = 1 := fun e _ ↦ by induction e using Sym2.ind; simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hedges, nsmul_eq_mul, mul_one]; norm_num
  have hchk : isingWeight (periodicTorusGraph 4 8) (1 / 10) checkerboardSpin =
      Real.exp (-(32 / 5)) := by
    rw [isingWeight_def, edgeSum_def]
    have hconst : ∀ e ∈ (periodicTorusGraph 4 8).edgeFinset,
        Sym2.lift ⟨fun v w ↦ isingSpin (checkerboardSpin v) * isingSpin (checkerboardSpin w),
          fun _ _ ↦ mul_comm _ _⟩ e = -1 := fun e he ↦ by
      induction e using Sym2.ind with
      | _ v w => exact checkerboardSpin_adj_4x8 v w (SimpleGraph.mem_edgeFinset.1 he)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hedges, nsmul_eq_mul]; norm_num
  exact ⟨hall0, hchk, by rw [hchk, Real.exp_lt_one_iff]; norm_num,
    by rw [hall0, Real.one_lt_exp_iff]; norm_num⟩

end IsingModel

/-! ### Section 7: Example 4 — 2D Transverse-Field Ising Model (TFIM) and Born Distribution -/

section QuantumTFIM

/-- Single-site spin flip $\sigma \mapsto \sigma[v \mapsto 1 - \sigma(v)]$ on `V → Fin 2`. -/
def spinFlip {V : Type*} [DecidableEq V] (v : V) (σ : V → Fin 2) : V → Fin 2 :=
  Function.update σ v (1 - σ v)
lemma spinFlip_def {V : Type*} [DecidableEq V] (v : V) (σ : V → Fin 2) :
    spinFlip v σ = Function.update σ v (1 - σ v) := rfl
@[simp, grind =] lemma spinFlip_apply_self {V : Type*} [DecidableEq V]
    (v : V) (σ : V → Fin 2) : spinFlip v σ v = 1 - σ v := by simp [spinFlip_def]
@[simp, grind =] lemma spinFlip_apply_ne {V : Type*} [DecidableEq V]
    {u v : V} (huv : u ≠ v) (σ : V → Fin 2) : spinFlip v σ u = σ u := by simp [spinFlip_def, huv]
@[simp, grind =] theorem spinFlip_involutive {V : Type*} [DecidableEq V] (v : V) :
    Function.Involutive (spinFlip v) := by
  intro σ; ext u
  by_cases huv : u = v
  · subst huv; simp only [spinFlip_apply_self]
    exact congrArg Fin.val ((by decide : ∀ x : Fin 2, 1 - (1 - x) = x) (σ u))
  · simp [huv]

/-- `spinFlip v` bundled as an equivalence `(V → Fin 2) ≃ (V → Fin 2)`. -/
def spinFlipEquiv {V : Type*} [DecidableEq V] (v : V) : (V → Fin 2) ≃ (V → Fin 2) :=
  (spinFlip_involutive v).toPerm
@[simp, grind =] lemma spinFlipEquiv_apply {V : Type*} [DecidableEq V]
    (v : V) (σ : V → Fin 2) : spinFlipEquiv v σ = spinFlip v σ := rfl

/-- Single-site Pauli-$Z$ operator $Z_v$ on `(V → Fin 2) → ℂ`, acting diagonally in the
computational spin basis via $(Z_v \psi)(\sigma) = s_{\sigma(v)} \psi(\sigma)$. -/
def pauliZ {V : Type*} (v : V) : ((V → Fin 2) → ℂ) →ₗ[ℂ] ((V → Fin 2) → ℂ) where
  toFun ψ σ := (isingSpin (σ v) : ℂ) * ψ σ
  map_add' ψ φ := by ext σ; simp [mul_add]
  map_smul' c ψ := by ext σ; simp [mul_left_comm]
lemma pauliZ_def {V : Type*} (v : V) (ψ : (V → Fin 2) → ℂ) (σ : V → Fin 2) :
    pauliZ v ψ σ = (isingSpin (σ v) : ℂ) * ψ σ := rfl
@[simp, grind =] lemma pauliZ_apply {V : Type*} (v : V) (ψ : (V → Fin 2) → ℂ) (σ : V → Fin 2) :
    pauliZ v ψ σ = (isingSpin (σ v) : ℂ) * ψ σ := rfl

/-- Single-site Pauli-$X$ operator $X_v$ on `(V → Fin 2) → ℂ`, acting by flipping the spin at
site $v$: $(X_v \psi)(\sigma) = \psi(\mathrm{spinFlip}\,v\,\sigma)$. -/
def pauliX {V : Type*} [DecidableEq V] (v : V) :
    ((V → Fin 2) → ℂ) →ₗ[ℂ] ((V → Fin 2) → ℂ) where
  toFun ψ σ := ψ (spinFlip v σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma pauliX_def {V : Type*} [DecidableEq V] (v : V) (ψ : (V → Fin 2) → ℂ) (σ : V → Fin 2) :
    pauliX v ψ σ = ψ (spinFlip v σ) := rfl
@[simp, grind =] lemma pauliX_apply {V : Type*} [DecidableEq V]
    (v : V) (ψ : (V → Fin 2) → ℂ) (σ : V → Fin 2) :
    pauliX v ψ σ = ψ (spinFlip v σ) := rfl

/-- $Z_v^2 = I$. -/
@[simp] theorem pauliZ_sq_eq_one {V : Type*} (v : V) :
    pauliZ v ∘ₗ pauliZ v = LinearMap.id := by
  ext ψ σ; simp only [LinearMap.comp_apply, pauliZ_apply, LinearMap.id_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, isingSpin_sq, Complex.ofReal_one, one_mul]

/-- $X_v^2 = I$. -/
@[simp] theorem pauliX_sq_eq_one {V : Type*} [DecidableEq V] (v : V) :
    pauliX v ∘ₗ pauliX v = LinearMap.id := by ext ψ σ; simp [spinFlip_involutive v σ]

/-- On-site Pauli anticommutation $X_v Z_v = - Z_v X_v$. -/
theorem pauliX_pauliZ_anticomm {V : Type*} [DecidableEq V] (v : V) :
    pauliX v ∘ₗ pauliZ v = -(pauliZ v ∘ₗ pauliX v) := by ext ψ σ; simp

/-- Commutation of Pauli-$Z$ operators at arbitrary sites $Z_u Z_v = Z_v Z_u$. -/
theorem commute_pauliZ_pauliZ {V : Type*} (u v : V) :
    pauliZ u ∘ₗ pauliZ v = pauliZ v ∘ₗ pauliZ u := by ext ψ σ; simp [mul_left_comm]

/-- Commutation of Pauli-$X$ operators at arbitrary sites $X_u X_v = X_v X_u$. -/
theorem commute_pauliX_pauliX {V : Type*} [DecidableEq V] (u v : V) :
    pauliX u ∘ₗ pauliX v = pauliX v ∘ₗ pauliX u := by
  ext ψ σ; simp only [LinearMap.comp_apply, pauliX_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · congr 1; ext w
    by_cases hwu : w = u
    · subst hwu; simp [huv]
    · by_cases hwv : w = v
      · subst hwv; simp [Ne.symm huv]
      · simp [hwu, hwv]

/-- Distinct-site Pauli commutation relations: for $u \ne v$, $X_u$ commutes with $Z_v$ (and
with $X_v$, while $Z_u$ commutes with $Z_v$). -/
theorem commute_pauli_ne {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v) :
    pauliX u ∘ₗ pauliZ v = pauliZ v ∘ₗ pauliX u ∧
      pauliX u ∘ₗ pauliX v = pauliX v ∘ₗ pauliX u ∧
      pauliZ u ∘ₗ pauliZ v = pauliZ v ∘ₗ pauliZ u :=
  ⟨by ext ψ σ; simp [Ne.symm huv], commute_pauliX_pauliX u v, commute_pauliZ_pauliZ u v⟩

/-- Quantum transverse-field Ising model (TFIM) Hamiltonian
$H = -\sum_{\{v, w\} \in E(G)} Z_v Z_w - h \sum_{v \in V} X_v$ acting on the computational-basis
Hilbert space `(V → Fin 2) → ℂ`. -/
def tfimHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) :
    ((V → Fin 2) → ℂ) →ₗ[ℂ] ((V → Fin 2) → ℂ) :=
  -(edgeSum G (fun v w ↦ pauliZ v ∘ₗ pauliZ w) commute_pauliZ_pauliZ) -
    (h : ℂ) • ∑ v : V, pauliX v
lemma tfimHamiltonian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) :
    tfimHamiltonian G h =
      -(edgeSum G (fun v w ↦ pauliZ v ∘ₗ pauliZ w) commute_pauliZ_pauliZ) -
        (h : ℂ) • ∑ v : V, pauliX v := rfl

/-- Ordered adjacent-pair form of `tfimHamiltonian`. -/
theorem tfimHamiltonian_eq_orderedAdjSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) :
    tfimHamiltonian G h =
      -((1 / 2 : ℝ) : ℂ) • orderedAdjSum G (fun v w ↦ pauliZ v ∘ₗ pauliZ w) -
        (h : ℂ) • ∑ v : V, pauliX v := by
  rw [tfimHamiltonian_def, orderedAdjSum_eq_two_nsmul_edgeSum G _ commute_pauliZ_pauliZ,
    ← Nat.cast_smul_eq_nsmul ℂ 2, ← mul_smul]; norm_num

private lemma isHermitian_pauliZ_mul_pauliZ {V : Type*} [Fintype V] [DecidableEq V] (v w : V)
    (ψ φ : (V → Fin 2) → ℂ) :
    ∑ σ : V → Fin 2, star (ψ σ) * ((pauliZ v ∘ₗ pauliZ w) φ σ) =
      ∑ σ : V → Fin 2, star ((pauliZ v ∘ₗ pauliZ w) ψ σ) * φ σ := by
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [LinearMap.comp_apply, pauliZ_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

private lemma isHermitian_pauliX {V : Type*} [Fintype V] [DecidableEq V] (v : V)
    (ψ φ : (V → Fin 2) → ℂ) :
    ∑ σ : V → Fin 2, star (ψ σ) * (pauliX v φ σ) =
      ∑ σ : V → Fin 2, star (pauliX v ψ σ) * φ σ := by
  simp only [pauliX_apply]
  rw [← (spinFlipEquiv v).sum_comp fun σ ↦ star (ψ (spinFlip v σ)) * φ σ]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp [spinFlip_involutive v σ]

/-- The TFIM Hamiltonian is Hermitian with respect to the canonical $\ell^2$ inner product
on `(V → Fin 2) → ℂ`. -/
theorem tfimHamiltonian_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) (ψ φ : (V → Fin 2) → ℂ) :
    ∑ σ : V → Fin 2, star (ψ σ) * (tfimHamiltonian G h φ σ) =
      ∑ σ : V → Fin 2, star (tfimHamiltonian G h ψ σ) * φ σ := by
  let Hzz : ((V → Fin 2) → ℂ) →ₗ[ℂ] ((V → Fin 2) → ℂ) :=
    edgeSum G (fun v w ↦ pauliZ v ∘ₗ pauliZ w) commute_pauliZ_pauliZ
  let Hx : ((V → Fin 2) → ℂ) →ₗ[ℂ] ((V → Fin 2) → ℂ) := ∑ v : V, pauliX v
  have hzz_herm : ∑ σ, star (ψ σ) * (Hzz φ σ) = ∑ σ, star (Hzz ψ σ) * φ σ := by
    have heval : ∀ ξ σ, Hzz ξ σ = ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun v w ↦ pauliZ v ∘ₗ pauliZ w, commute_pauliZ_pauliZ⟩ e ξ σ := fun ξ σ ↦ by
      dsimp only [Hzz]; rw [edgeSum_def, LinearMap.sum_apply, Finset.sum_apply]
    simp_rw [heval, star_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ v w => exact isHermitian_pauliZ_mul_pauliZ v w ψ φ
  have hx_herm : ∑ σ, star (ψ σ) * (Hx φ σ) = ∑ σ, star (Hx ψ σ) * φ σ := by
    have heval : ∀ ξ σ, Hx ξ σ = ∑ v : V, pauliX v ξ σ := fun ξ σ ↦ by
      dsimp only [Hx]; rw [LinearMap.sum_apply, Finset.sum_apply]
    simp_rw [heval, star_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ isHermitian_pauliX v ψ φ
  have hdecomp : ∀ ξ σ, tfimHamiltonian G h ξ σ = -(Hzz ξ σ) - (h : ℂ) * (Hx ξ σ) :=
    fun _ _ ↦ rfl
  have hstar_h : star (h : ℂ) = (h : ℂ) := Complex.conj_ofReal h
  simp_rw [hdecomp, star_sub, star_neg, star_mul', hstar_h, mul_sub, mul_neg, sub_mul, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hh_lhs : ∑ σ, star (ψ σ) * ((h : ℂ) * Hx φ σ) =
      (h : ℂ) * ∑ σ, star (ψ σ) * Hx φ σ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hh_rhs : ∑ σ, (h : ℂ) * star (Hx ψ σ) * φ σ =
      (h : ℂ) * ∑ σ, star (Hx ψ σ) * φ σ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hzz_herm, hh_lhs, hh_rhs, hx_herm]

/-- Quantum Born probability $|\psi(\sigma)|^2$ of spin configuration
$\sigma : V \to \mathrm{Fin}\,2$ in state $\psi : (V \to \mathrm{Fin}\,2) \to \mathbb{C}$. -/
def bornProb {V : Type*} (ψ : (V → Fin 2) → ℂ) (σ : V → Fin 2) : ℝ := Complex.normSq (ψ σ)
lemma bornProb_def {V : Type*} (ψ : (V → Fin 2) → ℂ) (σ : V → Fin 2) :
    bornProb ψ σ = Complex.normSq (ψ σ) := rfl
/-- Every Born probability $|\psi(\sigma)|^2$ is nonnegative. -/
theorem bornProb_nonneg {V : Type*} (ψ : (V → Fin 2) → ℂ) (σ : V → Fin 2) :
    0 ≤ bornProb ψ σ := Complex.normSq_nonneg (ψ σ)

/-- Born probability mass function associated with any normalized quantum state
$\psi : (V \to \mathrm{Fin}\,2) \to \mathbb{C}$ satisfying $\sum_\sigma |\psi(\sigma)|^2 = 1$. -/
def bornPMF {V : Type*} [Fintype V] [DecidableEq V] (ψ : (V → Fin 2) → ℂ)
    (hunit : ∑ σ : V → Fin 2, Complex.normSq (ψ σ) = 1) : PMF (V → Fin 2) :=
  normalizedPMF (bornProb ψ) (bornProb_nonneg ψ) (by simp [bornProb_def, hunit])
lemma bornPMF_def {V : Type*} [Fintype V] [DecidableEq V] (ψ : (V → Fin 2) → ℂ)
    (hunit : ∑ σ : V → Fin 2, Complex.normSq (ψ σ) = 1) :
    bornPMF ψ hunit =
      normalizedPMF (bornProb ψ) (bornProb_nonneg ψ) (by simp [bornProb_def, hunit]) := rfl
@[simp, grind =] lemma bornPMF_apply_toReal {V : Type*} [Fintype V] [DecidableEq V]
    (ψ : (V → Fin 2) → ℂ) (hunit : ∑ σ : V → Fin 2, Complex.normSq (ψ σ) = 1)
    (σ : V → Fin 2) :
    (bornPMF ψ hunit σ).toReal = bornProb ψ σ := by
  rw [bornPMF_def, normalizedPMF_apply_toReal,
    show ∑ τ : V → Fin 2, bornProb ψ τ = 1 by simpa [bornProb_def] using hunit, div_one]

/-- TFIM Hamiltonian on the `8 × 8` periodic torus (`d = 64`) at transverse field $h = 4$. -/
def tfimExampleHamiltonian :
    ((Fin 8 × Fin 8 → Fin 2) → ℂ) →ₗ[ℂ] ((Fin 8 × Fin 8 → Fin 2) → ℂ) :=
  tfimHamiltonian (periodicTorusGraph 8 8) 4
/-- Uniform superposition state $|+\rangle^{\otimes 64}$ on the `8 × 8` lattice. -/
def tfimPlusState : (Fin 8 × Fin 8 → Fin 2) → ℂ := fun _ ↦ ((2 : ℝ) ^ 32 : ℂ)⁻¹
private lemma normSq_tfimPlusCoeff :
    Complex.normSq (((2 : ℝ) ^ 32 : ℂ)⁻¹) = ((2 : ℝ) ^ 64)⁻¹ := by
  rw [show ((2 : ℝ) ^ 32 : ℂ) = (((2 : ℝ) ^ 32 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_inv, Complex.normSq_ofReal]; norm_num
/-- Normalization of `tfimPlusState`. -/
theorem tfimPlusState_unit :
    ∑ σ : Fin 8 × Fin 8 → Fin 2, Complex.normSq (tfimPlusState σ) = 1 := by
  have hcard : Fintype.card (Fin 8 × Fin 8 → Fin 2) = 2 ^ 64 := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]; norm_num
  dsimp only [tfimPlusState]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, normSq_tfimPlusCoeff]; norm_num
/-- Born `PMF` of `tfimPlusState` on the `8 × 8` lattice. -/
def tfimExampleBornPMF : PMF (Fin 8 × Fin 8 → Fin 2) :=
  bornPMF tfimPlusState tfimPlusState_unit

private lemma tfimPlusState_zz_zero {v w : Fin 8 × Fin 8} (hvw : v ≠ w) :
    ∑ σ : Fin 8 × Fin 8 → Fin 2,
      star (tfimPlusState σ) * ((pauliZ v ∘ₗ pauliZ w) tfimPlusState σ) = 0 := by
  have hflip :
      ∑ σ : Fin 8 × Fin 8 → Fin 2, star (tfimPlusState (spinFlip v σ)) *
          ((pauliZ v ∘ₗ pauliZ w) tfimPlusState (spinFlip v σ)) =
        ∑ σ : Fin 8 × Fin 8 → Fin 2,
          star (tfimPlusState σ) * ((pauliZ v ∘ₗ pauliZ w) tfimPlusState σ) :=
    (spinFlipEquiv v).sum_comp fun σ ↦
      star (tfimPlusState σ) * ((pauliZ v ∘ₗ pauliZ w) tfimPlusState σ)
  have hneg :
      ∑ σ : Fin 8 × Fin 8 → Fin 2, star (tfimPlusState (spinFlip v σ)) *
          ((pauliZ v ∘ₗ pauliZ w) tfimPlusState (spinFlip v σ)) =
        -(∑ σ : Fin 8 × Fin 8 → Fin 2,
          star (tfimPlusState σ) * ((pauliZ v ∘ₗ pauliZ w) tfimPlusState σ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [LinearMap.comp_apply, pauliZ_apply, tfimPlusState, spinFlip_apply_self,
      spinFlip_apply_ne hvw.symm, isingSpin_flip, Complex.ofReal_neg]; ring
  have h2 : (2 : ℂ) * ∑ σ : Fin 8 × Fin 8 → Fin 2,
      star (tfimPlusState σ) * ((pauliZ v ∘ₗ pauliZ w) tfimPlusState σ) = 0 := by
    calc (2 : ℂ) * ∑ σ, star (tfimPlusState σ) * ((pauliZ v ∘ₗ pauliZ w) tfimPlusState σ)
        = (∑ σ, star (tfimPlusState σ) * ((pauliZ v ∘ₗ pauliZ w) tfimPlusState σ)) +
            (∑ σ, star (tfimPlusState σ) * ((pauliZ v ∘ₗ pauliZ w) tfimPlusState σ)) := by ring
      _ = 0 := by
        (conv_lhs => arg 1; rw [← hflip, hneg]); rw [neg_add_cancel]
  exact (mul_eq_zero.1 h2).resolve_left (by norm_num)

/-- The `8 × 8` TFIM lattice has `d = 64` spins and `128` edges, `tfimExampleBornPMF` equals
the uniform `PMF` over $2^{64}$ configurations, and $\langle +, H_{\mathrm{TFIM}} + \rangle = -256$
at $h = 4$. -/
theorem tfimExample_properties :
    Fintype.card (Fin 8 × Fin 8) = 64 ∧
      (periodicTorusGraph 8 8).edgeFinset.card = 128 ∧
      tfimExampleBornPMF = PMF.uniformFintype (Fin 8 × Fin 8 → Fin 2) ∧
      ∑ σ, star (tfimPlusState σ) * (tfimExampleHamiltonian tfimPlusState σ) = (-256 : ℂ) := by
  refine ⟨by decide, card_edgeFinset_periodicTorusGraph (by decide) (by decide), ?_, ?_⟩
  · ext σ
    rw [tfimExampleBornPMF, PMF.uniformFintype_apply, bornPMF_def, normalizedPMF_apply]
    have hsum : ∑ τ : Fin 8 × Fin 8 → Fin 2, bornProb tfimPlusState τ = 1 := by
      simpa [bornProb_def] using tfimPlusState_unit
    have hcard : (Fintype.card (Fin 8 × Fin 8 → Fin 2) : ℝ≥0∞) = (2 ^ 64 : ℝ≥0∞) := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]; norm_num
    rw [hsum, div_one, bornProb_def, tfimPlusState, normSq_tfimPlusCoeff, hcard,
      ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_num
  · have hx_one : ∀ v : Fin 8 × Fin 8,
        ∑ σ : Fin 8 × Fin 8 → Fin 2, star (tfimPlusState σ) * (pauliX v tfimPlusState σ) = 1 := by
      intro v; rw [show pauliX v tfimPlusState = tfimPlusState by ext σ; simp [tfimPlusState]]
      have hterm : ∀ σ, star (tfimPlusState σ) * tfimPlusState σ =
          (Complex.normSq (tfimPlusState σ) : ℂ) :=
        fun σ ↦ by rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp_rw [hterm, ← Complex.ofReal_sum, tfimPlusState_unit, Complex.ofReal_one]
    rw [tfimExampleHamiltonian, tfimHamiltonian_def]
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, edgeSum_def,
      Finset.sum_apply, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.mul_sum]
    have hzz : ∑ σ, ∑ e ∈ (periodicTorusGraph 8 8).edgeFinset, star (tfimPlusState σ) *
        (Sym2.lift ⟨fun v w ↦ pauliZ v ∘ₗ pauliZ w, commute_pauliZ_pauliZ⟩ e tfimPlusState σ) =
        0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ v w => exact tfimPlusState_zz_zero ((periodicTorusGraph 8 8).ne_of_adj
          ((SimpleGraph.mem_edgeSet (periodicTorusGraph 8 8)).1 (SimpleGraph.mem_edgeFinset.1 he)))
    have hxx : ∑ σ, ∑ v : Fin 8 × Fin 8,
        star (tfimPlusState σ) * ((4 : ℂ) * pauliX v tfimPlusState σ) = 256 := by
      rw [Finset.sum_comm]
      have hterm : ∀ v : Fin 8 × Fin 8,
          ∑ σ : Fin 8 × Fin 8 → Fin 2,
            star (tfimPlusState σ) * ((4 : ℂ) * pauliX v tfimPlusState σ) = 4 := fun v ↦ by
        rw [show (∑ σ, star (tfimPlusState σ) * ((4 : ℂ) * pauliX v tfimPlusState σ)) =
            (4 : ℂ) * ∑ σ, star (tfimPlusState σ) * pauliX v tfimPlusState σ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [hx_one v, mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      norm_num
    rw [hzz, neg_zero, zero_sub]; simpa using congrArg Neg.neg hxx

end QuantumTFIM

/-! ### Section 8: Negative Log-Likelihood and Gibbs Optimality -/

section NLLAndGibbs

variable {α : Type*}

/-- Empirical negative log-likelihood
$\mathrm{NLL}(P) = -\frac{1}{N} \sum_{j=1}^{N} \log\frac{P(y^{(j)})}{Z}$
of an unnormalized weight function $P : \alpha \to \mathbb{R}$ evaluated on samples
$y : \mathrm{Fin}\,N \to \alpha$. -/
def empiricalNLL [Fintype α] {N : ℕ} (P : α → ℝ) (y : Fin N → α) : ℝ :=
  -(∑ j : Fin N, Real.log (P (y j) / partitionSum P)) / (N : ℝ)
lemma empiricalNLL_def [Fintype α] {N : ℕ} (P : α → ℝ) (y : Fin N → α) :
    empiricalNLL P y = -(∑ j : Fin N, Real.log (P (y j) / partitionSum P)) / (N : ℝ) := rfl

/-- Empirical probability mass function $\hat{p}_N(x) = \frac{1}{N} \#\{j : y^{(j)} = x\}$
induced by a nonempty sample sequence $y : \mathrm{Fin}\,N \to \alpha$ ($0 < N$). -/
def empiricalPMF [Fintype α] {N : ℕ} (hN : 0 < N) (y : Fin N → α) : PMF α :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal
      (((by classical exact (Finset.univ.filter fun j : Fin N ↦ y j = x).card : ℕ) : ℝ) /
        (N : ℝ)))
    (by
      classical
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.sum_div]
      have hpart :
          ∑ x : α, ((Finset.univ.filter fun j : Fin N ↦ y j = x).card : ℝ) = (N : ℝ) := by
        exact_mod_cast ((Finset.card_eq_sum_card_fiberwise (f := y) (s := Finset.univ)
          (t := Finset.univ) fun j _ ↦ Finset.mem_univ (y j)).symm.trans (Fintype.card_fin N))
      rw [hpart, div_self (Nat.cast_ne_zero.2 hN.ne'), ENNReal.ofReal_one])
@[simp, grind =] lemma empiricalPMF_apply_toReal [Fintype α] {N : ℕ} (hN : 0 < N)
    (y : Fin N → α) (x : α) :
    (empiricalPMF hN y x).toReal =
      ((by classical exact (Finset.univ.filter fun j : Fin N ↦ y j = x).card : ℕ) : ℝ) /
        (N : ℝ) := by
  rw [empiricalPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Expected negative log-likelihood (cross-entropy)
$\mathbb{E}_{x \sim p}[-\log q(x)] = -\sum_{x \in \alpha} p(x) \log q(x)$ of a model `q`
under a target `p`. Matches `InformationTheory.pmfCrossEntropy` when `p.support ⊆ q.support`
(off `q.support`, Mathlib's `Real.log 0 = 0` convention evaluates terms to `0`). -/
def expectedNLL [Fintype α] (p q : PMF α) : ℝ :=
  -∑ x : α, (p x).toReal * Real.log (q x).toReal
lemma expectedNLL_def [Fintype α] (p q : PMF α) :
    expectedNLL p q = -∑ x : α, (p x).toReal * Real.log (q x).toReal := rfl

/-- `expectedNLL` is always nonnegative. -/
theorem expectedNLL_nonneg [Fintype α] (p q : PMF α) : 0 ≤ expectedNLL p q := by
  rw [expectedNLL_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  have hlog : Real.log (q x).toReal ≤ 0 :=
    Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x))
  nlinarith [ENNReal.toReal_nonneg (a := p x)]

@[simp, grind =] theorem expectedNLL_self [Fintype α] (p : PMF α) :
    expectedNLL p p = pmfShannonEntropyReal p := by
  rw [expectedNLL_def, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog]; ring

/-- The empirical NLL of a nonnegative unnormalized model $P$ on samples $y$ equals the expected
NLL of `empiricalPMF hN y` relative to `normalizedPMF P hnn hpos`. -/
theorem empiricalNLL_eq_expectedNLL [Fintype α] {N : ℕ} (hN : 0 < N) (y : Fin N → α)
    {P : α → ℝ} (hnn : ∀ i, 0 ≤ P i) (hpos : 0 < partitionSum P) :
    empiricalNLL P y =
      expectedNLL (empiricalPMF hN y)
        (normalizedPMF P hnn (by simpa [partitionSum_def] using hpos)) := by
  classical
  have hsum_pos : 0 < ∑ i, P i := by simpa [partitionSum_def] using hpos
  rw [empiricalNLL_def, expectedNLL_def, partitionSum_def]
  simp_rw [normalizedPMF_apply_toReal P hnn hsum_pos, empiricalPMF_apply_toReal]
  have hfib :
      ∑ j : Fin N, Real.log (P (y j) / ∑ i, P i) =
        ∑ x : α, ((Finset.univ.filter fun j : Fin N ↦ y j = x).card : ℝ) *
          Real.log (P x / ∑ i, P i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := y) (s := Finset.univ) (t := Finset.univ)
      fun j _ ↦ Finset.mem_univ (y j)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcongr :
        ∑ j ∈ Finset.univ with y j = x, Real.log (P (y j) / ∑ i, P i) =
          ∑ _j ∈ Finset.univ with y _j = x, Real.log (P x / ∑ i, P i) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfib, neg_div, Finset.sum_div]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `p.support ⊆ q.support`, `ENNReal.ofReal (expectedNLL p q)` equals
`InformationTheory.pmfCrossEntropy p q`. -/
theorem ofReal_expectedNLL_eq_pmfCrossEntropy [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    ENNReal.ofReal (expectedNLL p q) = pmfCrossEntropy p q := by
  rw [pmfCrossEntropy_fintype hsub, expectedNLL_def, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `p.support ⊆ q.support`, expected NLL decomposes into Shannon entropy plus KL divergence:
$\mathrm{NLL}(p, q) = H_{\mathbb{R}}(p) + D_{\mathrm{KL}}(p \Vert q)$. -/
theorem expectedNLL_eq_shannonEntropy_add_klDiv [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    expectedNLL p q =
      pmfShannonEntropyReal p +
        (@klDiv α ⊤ (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q)).toReal := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv p q
  rw [← ofReal_expectedNLL_eq_pmfCrossEntropy hsub,
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at hce
  have hkl_ne_top : klDiv p.toMeasure q.toMeasure ≠ ∞ := fun htop ↦ by
    rw [htop, add_top] at hce; exact ENNReal.ofReal_ne_top hce
  have hto := congrArg ENNReal.toReal hce
  rwa [ENNReal.toReal_ofReal (expectedNLL_nonneg p q),
    ENNReal.toReal_add ENNReal.ofReal_ne_top hkl_ne_top,
    ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg p)] at hto

/-- **Gibbs' inequality for expected NLL**: whenever `p.support ⊆ q.support`,
$H_{\mathbb{R}}(p) \le \mathrm{expectedNLL}(p, q)$. -/
theorem pmfShannonEntropyReal_le_expectedNLL [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    pmfShannonEntropyReal p ≤ expectedNLL p q := by
  have hle := pmfShannonEntropy_le_pmfCrossEntropy p q
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ← ofReal_expectedNLL_eq_pmfCrossEntropy hsub] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (expectedNLL_nonneg p q)).1 hle

/-- **Gibbs optimality characterization of expected NLL**: whenever `p.support ⊆ q.support`,
$\mathrm{expectedNLL}(p, q) = H_{\mathbb{R}}(p)$ if and only if $q = p$. -/
theorem expectedNLL_eq_pmfShannonEntropyReal_iff [Fintype α] {p q : PMF α}
    (hsub : p.support ⊆ q.support) :
    expectedNLL p q = pmfShannonEntropyReal p ↔ p = q := by
  have hp_fin : pmfShannonEntropy p ≠ ∞ :=
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p ▸ ENNReal.ofReal_ne_top
  rw [← pmfCrossEntropy_eq_pmfShannonEntropy_iff hp_fin,
    ← ofReal_expectedNLL_eq_pmfCrossEntropy hsub,
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    have hto := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal (expectedNLL_nonneg p q),
      ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg p)] at hto⟩

/-- Gibbs optimality of expected NLL for any strictly positive unnormalized tensor $P > 0$. -/
theorem pmfShannonEntropyReal_le_expectedNLL_normalizedPMF [Fintype α] [Nonempty α]
    (p : PMF α) {P : α → ℝ} (hstrict : ∀ i, 0 < P i) :
    pmfShannonEntropyReal p ≤
      expectedNLL p (normalizedPMF P (fun i ↦ (hstrict i).le)
        (by simpa [partitionSum_def] using partitionSum_pos hstrict)) :=
  pmfShannonEntropyReal_le_expectedNLL
    (by rw [support_normalizedPMF_eq_univ _ _ hstrict]; exact Set.subset_univ _)

/-- Equality characterization in Gibbs optimality for any strictly positive unnormalized tensor
$P > 0$: expected NLL attains $H_{\mathbb{R}}(p)$ iff the normalized model equals $p$. -/
theorem expectedNLL_normalizedPMF_eq_iff [Fintype α] [Nonempty α]
    (p : PMF α) {P : α → ℝ} (hstrict : ∀ i, 0 < P i) :
    expectedNLL p (normalizedPMF P (fun i ↦ (hstrict i).le)
        (by simpa [partitionSum_def] using partitionSum_pos hstrict)) =
      pmfShannonEntropyReal p ↔
      p = normalizedPMF P (fun i ↦ (hstrict i).le)
        (by simpa [partitionSum_def] using partitionSum_pos hstrict) :=
  expectedNLL_eq_pmfShannonEntropyReal_iff
    (by rw [support_normalizedPMF_eq_univ _ _ hstrict]; exact Set.subset_univ _)

/-- **Empirical NLL Gibbs optimality**: for any sample sequence $y : \mathrm{Fin}\,N \to \alpha$
with $N > 0$ and any strictly positive model $P > 0$,
$H_{\mathbb{R}}(\hat{p}_N) \le \mathrm{empiricalNLL}(P, y)$, with equality iff the normalized
model matches the empirical distribution $\hat{p}_N$. -/
theorem pmfShannonEntropyReal_le_empiricalNLL [Fintype α] {N : ℕ} (hN : 0 < N)
    (y : Fin N → α) {P : α → ℝ} (hstrict : ∀ i, 0 < P i) :
    have hne : Nonempty α := ⟨y ⟨0, hN⟩⟩
    pmfShannonEntropyReal (empiricalPMF hN y) ≤ empiricalNLL P y ∧
      (empiricalNLL P y = pmfShannonEntropyReal (empiricalPMF hN y) ↔
        empiricalPMF hN y =
          normalizedPMF P (fun i ↦ (hstrict i).le)
            (by simpa [partitionSum_def] using partitionSum_pos hstrict)) := by
  have hne : Nonempty α := ⟨y ⟨0, hN⟩⟩
  rw [empiricalNLL_eq_expectedNLL hN y (fun i ↦ (hstrict i).le) (partitionSum_pos hstrict)]
  exact ⟨pmfShannonEntropyReal_le_expectedNLL_normalizedPMF _ hstrict,
    expectedNLL_normalizedPMF_eq_iff _ hstrict⟩

/-- Sharpness witness for the support hypothesis `p.support ⊆ q.support`: without it, Mathlib's
totalization `Real.log 0 = 0` yields `expectedNLL (uniformFintype Bool) (pure false) = 0 < log 2`.
-/
theorem exists_expectedNLL_lt_pmfShannonEntropyReal :
    ∃ (p q : PMF Bool), ¬ p.support ⊆ q.support ∧
      expectedNLL p q < pmfShannonEntropyReal p := by
  refine ⟨PMF.uniformFintype Bool, PMF.pure false, ?_, ?_⟩
  · intro hsub
    have hq := hsub (by simp : true ∈ (PMF.uniformFintype Bool).support)
    simp at hq
  · have hnll : expectedNLL (PMF.uniformFintype Bool) (PMF.pure false) = 0 := by
      simp [expectedNLL_def, PMF.pure_apply]
    have hent : pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
      simpa using (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).2 rfl
    rw [hnll, hent]
    exact Real.log_pos (by norm_num)

end NLLAndGibbs

end Papers.arxiv_2606_23949

end
