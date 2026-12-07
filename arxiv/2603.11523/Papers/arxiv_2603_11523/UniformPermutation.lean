module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2603_11523.Configurations
public import Papers.arxiv_2603_11523.Permutations

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniformly Random Permutation (URP) Estimators (`arXiv:2603.11523v2`)

This module formalizes Section 2.6 (and Eq. `eq:L2_to_QP_norm` of Section 3.1/3.2) of Mingen Pan,
*"Strict Optimality of Frequency and Distribution Estimation Under Local Differential Privacy"*
(`arXiv:2603.11523v2`):

## Main declarations
- `urpCard`, `urpAlphabetEquiv`, `urpPerturb` (`Definition 2.6`, `usenix.tex:381`), `urpRecon`
  (`Definition 2.6`, `usenix.tex:381`), `urpSupportMat`: uniformly random permutation
  perturbation and reconstruction matrices (`URP(P, Q)`).
- `urpSymmetricMechanism` (`thm:URP_sym`) and `urp_unbiasedRecon` (`thm:perm_Q_unbiased`): symmetry
  and unbiasedness of `URP(P, Q)`.
- `urp_var_formula` (`lem:var_m_mean`, `usenix.tex:396` and `thm:perm_var_aI+bJ`,
  `usenix.tex:411`): permutation-averaged and explicit coordinate variance formulas for `URP(P, Q)`.
- `avgRowVec`, `avgDiag`, `uniformSimplex`, `urp_distL2Loss`, `urp_worstDistL2Loss`,
  `urp_freqL2Loss`, `urp_worstFreqL2Loss`: exact $L_2$ and worst-case $\mathcal{L}_2$ identities
  $\mathrm{Tr}(Q \overline{P} Q^T) - 1/d$ and $\mathrm{Tr}(Q \overline{P} Q^T) - 1$
  (Eq. `eq:L2_to_QP_norm`).

## Source correspondence
- `usenix.tex` lines 346–420, 469–477, and 526–530
  (`arXiv:2603.11523v2`).
-/

public section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Convexity TauCeti.Probability

namespace Papers.arxiv_2603_11523

section UniformlyRandomPermutation

variable {d m n : ℕ}

/-- URP response index alphabet `Fin (d! * m)`, canonically equivalent to
`Equiv.Perm (Fin d) × Fin m`. -/
abbrev urpCard (d m : ℕ) : ℕ := Nat.factorial d * m

/-- Canonical equivalence between `Fin (d! * m)` and `(σ, o) ∈ Equiv.Perm (Fin d) × Fin m`. -/
noncomputable def urpAlphabetEquiv (d m : ℕ) :
    Fin (urpCard d m) ≃ Equiv.Perm (Fin d) × Fin m :=
  ((Equiv.prodCongr
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_perm]))
    (Equiv.refl (Fin m))).trans finProdFinEquiv).symm

/-- Definition 2.6 (`usenix.tex:381`): Perturbation matrix
$P_U \in \mathbb{R}^{(d! \cdot m) \times d}$ of `URP(P, Q)`:
$(P_U)_{(\sigma, o), x} = \frac{1}{d!} P_{o, \sigma(x)}$. -/
noncomputable def urpPerturb (P : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin (urpCard d m)) (Fin d) ℝ :=
  Matrix.of fun k x ↦
    let r := urpAlphabetEquiv d m k
    (1 / (Nat.factorial d : ℝ)) * (P * permColMatrix r.1) r.2 x

/-- Entrywise evaluation of `urpPerturb`. -/
@[simp, grind =]
lemma urpPerturb_apply (P : Matrix (Fin m) (Fin d) ℝ) (k : Fin (urpCard d m)) (x : Fin d) :
    urpPerturb P k x =
      (1 / (Nat.factorial d : ℝ)) *
        P (urpAlphabetEquiv d m k).2 ((urpAlphabetEquiv d m k).1 x) := by
  simp [urpPerturb]

/-- Definition 2.6 (`usenix.tex:381`): Unbiased reconstruction matrix
$Q_U \in \mathbb{R}^{d \times (d! \cdot m)}$ of `URP(P, Q)`:
$(Q_U)_{x, (\sigma, o)} = (Z_\sigma^T Q)_{x, o} = Q_{\sigma(x), o}$. -/
noncomputable def urpRecon (Q : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin (urpCard d m)) ℝ :=
  Matrix.of fun x k ↦
    let r := urpAlphabetEquiv d m k
    ((permColMatrix r.1)ᵀ * Q) x r.2

/-- Entrywise evaluation of `urpRecon`. -/
@[simp, grind =]
lemma urpRecon_apply (Q : Matrix (Fin d) (Fin m) ℝ) (x : Fin d) (k : Fin (urpCard d m)) :
    urpRecon Q x k = Q ((urpAlphabetEquiv d m k).1 x) (urpAlphabetEquiv d m k).2 := by
  simp [urpRecon]

/-- Support matrix $S_U$ of `URP(P, Q)` when $P$ has support matrix $S$:
$(S_U)_{(\sigma, o), x} = S_{o, \sigma(x)}$. -/
noncomputable def urpSupportMat (S : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin (urpCard d m)) (Fin d) ℝ :=
  Matrix.of fun k x ↦ S (urpAlphabetEquiv d m k).2 ((urpAlphabetEquiv d m k).1 x)

/-- Entrywise evaluation of `urpSupportMat`. -/
@[simp, grind =]
lemma urpSupportMat_apply (S : Matrix (Fin m) (Fin d) ℝ) (k : Fin (urpCard d m)) (x : Fin d) :
    urpSupportMat S k x = S (urpAlphabetEquiv d m k).2 ((urpAlphabetEquiv d m k).1 x) := by rfl

/-- Summing a function of `urpAlphabetEquiv d m k` over `k : Fin (urpCard d m)` splits as a double
sum over `σ : Equiv.Perm (Fin d)` and `o : Fin m`. -/
lemma sum_urpCard {α : Type*} [AddCommMonoid α]
    (f : Equiv.Perm (Fin d) → Fin m → α) :
    (∑ k : Fin (urpCard d m), f (urpAlphabetEquiv d m k).1 (urpAlphabetEquiv d m k).2) =
      ∑ σ : Equiv.Perm (Fin d), ∑ o : Fin m, f σ o := by
  calc
    (∑ k : Fin (urpCard d m), f (urpAlphabetEquiv d m k).1 (urpAlphabetEquiv d m k).2)
        = ∑ p : Equiv.Perm (Fin d) × Fin m, f p.1 p.2 :=
      Fintype.sum_equiv (urpAlphabetEquiv d m) _ _ fun _ ↦ rfl
    _ = ∑ σ : Equiv.Perm (Fin d), ∑ o : Fin m, f σ o := Fintype.sum_prod_type _

/-- `urpPerturb P` defines a valid discrete Markov kernel whenever $P$ does. -/
lemma urpPerturb_isDiscreteMarkovKernel {P : Matrix (Fin m) (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) :
    IsDiscreteMarkovKernel (kernelOfMatrix (urpPerturb P)) := by
  have hD_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by positivity
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x k ↦ ?_, fun x ↦ ?_⟩
  · rw [kernelOfMatrix_apply, urpPerturb_apply]
    exact mul_nonneg (by positivity)
      (by simpa using hP.nonneg ((urpAlphabetEquiv d m k).1 x) (urpAlphabetEquiv d m k).2)
  · simp_rw [kernelOfMatrix_apply, urpPerturb_apply]
    rw [sum_urpCard (fun σ o ↦ (1 / (Nat.factorial d : ℝ)) * P o (σ x))]
    calc
      ∑ σ : Equiv.Perm (Fin d), ∑ o : Fin m, (1 / (Nat.factorial d : ℝ)) * P o (σ x)
          = ∑ σ : Equiv.Perm (Fin d), (1 / (Nat.factorial d : ℝ)) * ∑ o : Fin m, P o (σ x) :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ _σ : Equiv.Perm (Fin d), (1 / (Nat.factorial d : ℝ)) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hs : ∑ o : Fin m, P o (σ x) = 1 := by simpa using hP.sum_eq_one (σ x)
        rw [hs, mul_one]
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hD_pos.ne']

lemma isDiscreteMarkovKernel_perturbMatrix {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) :
    IsDiscreteMarkovKernel (kernelOfMatrix (perturbMatrix M)) := by
  simpa [kernelOfMatrix_perturbMatrix] using hM

/-- `urpPerturb (perturbMatrix M)` preserves $\varepsilon$-pure LDP whenever $M$ is
$\varepsilon$-LDP. -/
lemma urpPerturb_isLDPMechanism {M : Fin d → Fin m → ℝ} {ε : ℝ} (hM : IsLDPMechanism M ε) :
    IsLDPMechanism (kernelOfMatrix (urpPerturb (perturbMatrix M))) ε := by
  obtain ⟨hM_ker, hM_ldp⟩ := isLDPMechanism_iff.mp hM
  rw [isLDPMechanism_iff]
  refine ⟨urpPerturb_isDiscreteMarkovKernel (isDiscreteMarkovKernel_perturbMatrix hM_ker),
    fun x x' k ↦ ?_⟩
  simp only [kernelOfMatrix_apply, urpPerturb_apply, perturbMatrix_apply]
  have hle := hM_ldp ((urpAlphabetEquiv d m k).1 x) ((urpAlphabetEquiv d m k).1 x')
    (urpAlphabetEquiv d m k).2
  have hpos : (0 : ℝ) ≤ 1 / (Nat.factorial d : ℝ) := by positivity
  nlinarith

/-- Each permutation slice `P_σ = P * Z_σ` defines a valid discrete Markov kernel whenever $P$
does. -/
lemma permPerturb_isDiscreteMarkovKernel {P : Matrix (Fin m) (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (σ : Equiv.Perm (Fin d)) :
    IsDiscreteMarkovKernel (kernelOfMatrix (P * permColMatrix σ)) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x o ↦ ?_, fun x ↦ ?_⟩
  · rw [kernelOfMatrix_apply, mul_permColMatrix_apply]
    simpa using hP.nonneg (σ x) o
  · simp_rw [kernelOfMatrix_apply, mul_permColMatrix_apply]
    simpa using hP.sum_eq_one (σ x)

/-- Theorem (`thm:URP_sym`, `usenix.tex:346`): For any perturbation matrix $P$ and binary support
matrix $S$ ($d \ge 2$), the URP perturbation `urpPerturb P` with support `urpSupportMat S` has a
symmetric configuration with self-support probability $a = \frac{1}{d} \sum_i (S^T P)_{i, i}$ and
cross-support probability $b = \frac{1}{d(d - 1)} \sum_{i \ne j} (S^T P)_{i, j}$. -/
noncomputable def urpSymmetricMechanism (hd : 2 ≤ d) (P S : Matrix (Fin m) (Fin d) ℝ)
    (hS : ∀ o x, S o x = 0 ∨ S o x = 1) :
    let A := Sᵀ * P
    let a : ℝ := (∑ i : Fin d, A i i) / d
    let b : ℝ := (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else A i j) / (d * (d - 1 : ℕ))
    SymmetricMechanism (urpPerturb P) a b where
  supportMat := urpSupportMat S
  supportMat_binary := fun k x ↦ hS (urpAlphabetEquiv d m k).2 ((urpAlphabetEquiv d m k).1 x)
  support_prod_eq := by
    have havg := perm_conj_avg hd (Sᵀ * P)
    rw [← havg]
    ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    simp_rw [Matrix.transpose_apply, urpSupportMat_apply, urpPerturb_apply,
      transpose_permColMatrix_mul_apply]
    rw [sum_urpCard (fun σ o ↦ S o (σ x) * ((1 / (Nat.factorial d : ℝ)) * P o (σ y))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Matrix.transpose_apply]; ring

/-- Theorem (`thm:perm_Q_unbiased`, `usenix.tex:356`): If $Q P = I_d$, then `urpRecon Q` is an
unbiased reconstruction matrix for `urpPerturb P` ($Q_U P_U = I_d$). -/
theorem urp_unbiasedRecon {P : Matrix (Fin m) (Fin d) ℝ} {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon P Q) :
    IsUnbiasedRecon (urpPerturb P) (urpRecon Q) := by
  have hD_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by positivity
  rw [isUnbiasedRecon_iff] at hQ ⊢
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [urpRecon_apply, urpPerturb_apply]
  rw [sum_urpCard (fun σ o ↦ Q (σ x) o * ((1 / (Nat.factorial d : ℝ)) * P o (σ y)))]
  have hinner : ∀ σ : Equiv.Perm (Fin d),
      ∑ o : Fin m, Q (σ x) o * ((1 / (Nat.factorial d : ℝ)) * P o (σ y)) =
        (1 / (Nat.factorial d : ℝ)) * (if x = y then 1 else 0) := fun σ ↦ by
    calc
      ∑ o : Fin m, Q (σ x) o * ((1 / (Nat.factorial d : ℝ)) * P o (σ y))
          = (1 / (Nat.factorial d : ℝ)) * ∑ o : Fin m, Q (σ x) o * P o (σ y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ ↦ by ring
      _ = (1 / (Nat.factorial d : ℝ)) * (Q * P) (σ x) (σ y) := by rw [Matrix.mul_apply]
      _ = (1 / (Nat.factorial d : ℝ)) * (if x = y then 1 else 0) := by
        simp only [hQ, Matrix.one_apply, σ.injective.eq_iff]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hD_pos.ne']

/-- Key Hadamard identity `(Q_U ∘ Q_U) * P_U = (1 / d!) • ∑ σ, Z_σᵀ * ((Q ∘ Q) * P) * Z_σ`
(`usenix.tex:392`). -/
lemma hadamardSq_urpRecon_mul_urpPerturb (P : Matrix (Fin m) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin m) ℝ) :
    hadamardSq (urpRecon Q) * urpPerturb P =
      (1 / (Nat.factorial d : ℝ)) •
        ∑ σ : Equiv.Perm (Fin d), (permColMatrix σ)ᵀ * (hadamardSq Q * P) * permColMatrix σ := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp_rw [hadamardSq_apply, urpRecon_apply, urpPerturb_apply, transpose_permColMatrix_mul_apply]
  rw [sum_urpCard (fun σ o ↦ (Q (σ x) o) ^ 2 * ((1 / (Nat.factorial d : ℝ)) * P o (σ y))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  simp only [hadamardSq_apply]; ring

/-- Lemma (`lem:var_m_mean`, `usenix.tex:396`) & Theorem (`thm:perm_var_aI+bJ`, `usenix.tex:411`):
For $d \ge 2$, $n \ge 1$, kernel $M$ with perturbation matrix $P$, and $Q P = I_d$, let
$A = (Q \circ Q) P$, $\alpha = \frac{1}{d} \sum_i A_{i, i}$, and
$\beta = \frac{1}{d(d - 1)} \sum_{i \ne j} A_{i, j}$. Then the variance of `URP(P, Q)` equals
the average across all $d!$ permutations and satisfies:
- $\mathrm{Var}(\hat{f}_U(x)) = \frac{1}{n} [(\alpha - \beta) f(x) + \beta - f(x)]$,
- $\mathrm{Var}(\hat{\theta}_U(x)) = \frac{1}{n} [(\alpha - \beta)\theta(x) + \beta - \theta(x)^2]$.
-/
theorem urp_var_formula (hd : 2 ≤ d) (hn : 1 ≤ n) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) :
    let P := perturbMatrix M
    let PU := urpPerturb P
    let QU := urpRecon Q
    let hMU : IsDiscreteMarkovKernel (kernelOfMatrix PU) :=
      urpPerturb_isDiscreteMarkovKernel (isDiscreteMarkovKernel_perturbMatrix hM)
    let A := hadamardSq Q * P
    let α : ℝ := (∑ i : Fin d, A i i) / d
    let β : ℝ := (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else A i j) / (d * (d - 1 : ℕ))
    (∀ (X : Fin n → Fin d) (x : Fin d),
      Var[fun O ↦ linearEstimator QU O x; clientResponseMeasure hMU X] =
        (1 / (Nat.factorial d : ℝ)) * ∑ σ : Equiv.Perm (Fin d),
          Var[fun O ↦ linearEstimator ((permColMatrix σ)ᵀ * Q) O x;
            clientResponseMeasure
              (permPerturb_isDiscreteMarkovKernel
                (isDiscreteMarkovKernel_perturbMatrix hM) σ) X] ∧
      Var[fun O ↦ linearEstimator QU O x; clientResponseMeasure hMU X] =
        ((α - β) * empiricalFreq X x + β - empiricalFreq X x) / (n : ℝ)) ∧
    (∀ (θ : StdSimplex NNReal (Fin d)) (x : Fin d),
      Var[fun O ↦ linearEstimator QU O x; distResponseMeasure hMU θ n] =
        (1 / (Nat.factorial d : ℝ)) * ∑ σ : Equiv.Perm (Fin d),
          Var[fun O ↦ linearEstimator ((permColMatrix σ)ᵀ * Q) O x;
            distResponseMeasure
              (permPerturb_isDiscreteMarkovKernel
                (isDiscreteMarkovKernel_perturbMatrix hM) σ) θ n] ∧
      Var[fun O ↦ linearEstimator QU O x; distResponseMeasure hMU θ n] =
        ((α - β) * (θ.weights x : ℝ) + β - ((θ.weights x : ℝ)) ^ 2) / (n : ℝ)) := by
  intro P PU QU hMU A α β
  have hP_ker : IsDiscreteMarkovKernel (kernelOfMatrix P) :=
    isDiscreteMarkovKernel_perturbMatrix hM
  have hQU : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix PU)) QU := by
    rw [perturbMatrix_kernelOfMatrix]
    exact urp_unbiasedRecon hQ
  have hhad : hadamardSq QU * PU =
      (α - β) • (1 : Matrix (Fin d) (Fin d) ℝ) + β • allOnesMat d d := by
    rw [hadamardSq_urpRecon_mul_urpPerturb]
    exact perm_conj_avg hd A
  have hQ_perm : ∀ σ : Equiv.Perm (Fin d),
      IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (P * permColMatrix σ)))
        ((permColMatrix σ)ᵀ * Q) := fun σ ↦ by
    rw [perturbMatrix_kernelOfMatrix, isUnbiasedRecon_iff, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q P _, isUnbiasedRecon_iff.mp hQ, Matrix.one_mul,
      transpose_permColMatrix_mul_self]
  have hhad_perm : ∀ σ : Equiv.Perm (Fin d),
      hadamardSq ((permColMatrix σ)ᵀ * Q) * (P * permColMatrix σ) =
        (permColMatrix σ)ᵀ * A * permColMatrix σ := fun σ ↦ by
    ext x y
    rw [Matrix.mul_apply, transpose_permColMatrix_mul_apply]
    simp only [hadamardSq_apply, transpose_permColMatrix_mul_left_apply, mul_permColMatrix_apply]
    dsimp only [A]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    simp [hadamardSq_apply]
  have hD_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by positivity
  have hsum_v : ∀ (v : Fin d → ℝ) (hv : ∑ x' : Fin d, v x' = 1) (x : Fin d),
      Matrix.mulVec (hadamardSq QU * PU) v x = (α - β) * v x + β := by
    intro v hv x
    rw [hhad, Matrix.mulVec, dotProduct]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnesMat_apply, smul_eq_mul,
      mul_one, add_mul, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hv, mul_one]
  have hmul_vec : ∀ (v : Fin d → ℝ) (x : Fin d),
      ∑ σ : Equiv.Perm (Fin d),
          Matrix.mulVec ((permColMatrix σ)ᵀ * A * permColMatrix σ) v x =
        (Nat.factorial d : ℝ) * Matrix.mulVec (hadamardSq QU * PU) v x := fun v x ↦ by
    rw [hadamardSq_urpRecon_mul_urpPerturb]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    calc
      ∑ σ : Equiv.Perm (Fin d), ∑ x' : Fin d,
          ((permColMatrix σ)ᵀ * A * permColMatrix σ) x x' * v x'
          = ∑ x' : Fin d, ∑ σ : Equiv.Perm (Fin d),
              ((permColMatrix σ)ᵀ * A * permColMatrix σ) x x' * v x' := Finset.sum_comm
      _ = ∑ x' : Fin d, (Nat.factorial d : ℝ) *
              ((1 / (Nat.factorial d : ℝ)) *
                (∑ σ : Equiv.Perm (Fin d),
                  ((permColMatrix σ)ᵀ * (hadamardSq Q * P) * permColMatrix σ) x x') *
                v x') := by
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [← Finset.sum_mul]
        dsimp only [A]
        field_simp [hD_pos.ne']
  have hn_pos : (0 : ℝ) < n := by positivity
  refine ⟨fun X x ↦ ?_, fun θ x ↦ ?_⟩
  · have hvarU := var_linearEstimator_freq hMU hQU X hn x
    rw [perturbMatrix_kernelOfMatrix] at hvarU
    have hvar_avg : (1 / (Nat.factorial d : ℝ)) * ∑ σ : Equiv.Perm (Fin d),
        Var[fun O ↦ linearEstimator ((permColMatrix σ)ᵀ * Q) O x;
          clientResponseMeasure (permPerturb_isDiscreteMarkovKernel hP_ker σ) X] =
        Var[fun O ↦ linearEstimator QU O x; clientResponseMeasure hMU X] := by
      have hterm : ∀ σ : Equiv.Perm (Fin d),
          Var[fun O ↦ linearEstimator ((permColMatrix σ)ᵀ * Q) O x;
            clientResponseMeasure (permPerturb_isDiscreteMarkovKernel hP_ker σ) X] =
            (Matrix.mulVec ((permColMatrix σ)ᵀ * A * permColMatrix σ) (empiricalFreq X) x -
              empiricalFreq X x) / (n : ℝ) := fun σ ↦ by
        have h := var_linearEstimator_freq
          (permPerturb_isDiscreteMarkovKernel hP_ker σ) (hQ_perm σ) X hn x
        rwa [perturbMatrix_kernelOfMatrix, hhad_perm σ] at h
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      rw [hvarU, hmul_vec (empiricalFreq X) x]
      field_simp [hD_pos.ne', hn_pos.ne']
    refine ⟨hvar_avg.symm, ?_⟩
    rw [hvarU, hsum_v (empiricalFreq X) (sum_empiricalFreq X hn) x]
  · obtain ⟨_, hvarU⟩ := expectation_and_var_linearEstimator_dist hMU hQU θ hn x
    rw [perturbMatrix_kernelOfMatrix] at hvarU
    have hθ_sum : ∑ x' : Fin d, (θ.weights x' : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
    have hvar_avg : (1 / (Nat.factorial d : ℝ)) * ∑ σ : Equiv.Perm (Fin d),
        Var[fun O ↦ linearEstimator ((permColMatrix σ)ᵀ * Q) O x;
          distResponseMeasure (permPerturb_isDiscreteMarkovKernel hP_ker σ) θ n] =
        Var[fun O ↦ linearEstimator QU O x; distResponseMeasure hMU θ n] := by
      have hterm : ∀ σ : Equiv.Perm (Fin d),
          Var[fun O ↦ linearEstimator ((permColMatrix σ)ᵀ * Q) O x;
            distResponseMeasure (permPerturb_isDiscreteMarkovKernel hP_ker σ) θ n] =
            (Matrix.mulVec ((permColMatrix σ)ᵀ * A * permColMatrix σ)
              (fun x' ↦ (θ.weights x' : ℝ)) x - ((θ.weights x : ℝ)) ^ 2) / (n : ℝ) := fun σ ↦ by
        have h := (expectation_and_var_linearEstimator_dist
          (permPerturb_isDiscreteMarkovKernel hP_ker σ) (hQ_perm σ) θ hn x).2
        rwa [perturbMatrix_kernelOfMatrix, hhad_perm σ] at h
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      rw [hvarU, hmul_vec (fun x' ↦ (θ.weights x' : ℝ)) x]
      field_simp [hD_pos.ne', hn_pos.ne']
    refine ⟨hvar_avg.symm, ?_⟩
    rw [hvarU, hsum_v (fun x' ↦ (θ.weights x' : ℝ)) hθ_sum x]

/-- Average row probability vector $\overline{p}_o = \frac{1}{d} \sum_{x=1}^d P_{o, x}$. -/
noncomputable def avgRowVec (P : Matrix (Fin m) (Fin d) ℝ) (o : Fin m) : ℝ :=
  (∑ x : Fin d, P o x) / (d : ℝ)

/-- Pointwise evaluation of `avgRowVec`. -/
@[simp, grind =]
lemma avgRowVec_apply (P : Matrix (Fin m) (Fin d) ℝ) (o : Fin m) :
    avgRowVec P o = (∑ x : Fin d, P o x) / (d : ℝ) := by rfl

/-- Diagonal average perturbation matrix $\overline{P} = \mathrm{diag}(\frac{1}{d} P \mathbf{1})$.
-/
noncomputable def avgDiag (P : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (avgRowVec P)

/-- Unfolding formula for `avgDiag`. -/
lemma avgDiag_def (P : Matrix (Fin m) (Fin d) ℝ) :
    avgDiag P = Matrix.diagonal (avgRowVec P) := by rfl

/-- Uniform simplex distribution $\frac{1}{d} \mathbf{1} \in \Delta_{d-1}$ for $d \ge 1$. -/
noncomputable def uniformSimplex (hd : 1 ≤ d) : StdSimplex NNReal (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ Real.toNNReal (1 / (d : ℝ))
  nonneg := fun _ ↦ bot_le
  total := by
    have hd_pos : (0 : ℝ) < d := by positivity
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one, Finsupp.coe_equivFunOnFinite_symm]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Real.coe_toNNReal _ (by positivity)]
    field_simp [hd_pos.ne']

/-- Weights of `uniformSimplex` equal $1 / d$. -/
@[simp, grind =]
lemma uniformSimplex_weights (hd : 1 ≤ d) (x : Fin d) :
    ((uniformSimplex hd).weights x : ℝ) = 1 / (d : ℝ) := by
  change (Real.toNNReal (1 / (d : ℝ)) : ℝ) = 1 / (d : ℝ)
  exact Real.coe_toNNReal _ (by positivity)

/-- Algebraic trace identity $\alpha + (d - 1)\beta = \mathrm{Tr}(Q \overline{P} Q^T)$
(Eq. `eq:L2_to_QP_norm`, `usenix.tex:470-473`). -/
lemma urp_alpha_add_beta_eq_trace (hd : 2 ≤ d) (P : Matrix (Fin m) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin m) ℝ) :
    let A := hadamardSq Q * P
    let α : ℝ := (∑ i : Fin d, A i i) / d
    let β : ℝ := (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else A i j) / (d * (d - 1 : ℕ))
    α + ((d : ℝ) - 1) * β = Matrix.trace (Q * avgDiag P * Qᵀ) := by
  intro A α β
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    simpa using (Nat.cast_sub (show 1 ≤ d by omega) : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - (1 : ℕ))
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hsum_all : α + ((d : ℝ) - 1) * β = (∑ i : Fin d, ∑ j : Fin d, A i j) / (d : ℝ) := by
    dsimp only [α, β]
    rw [hd1_eq]
    have hsplit : ∑ i : Fin d, ∑ j : Fin d, A i j =
        (∑ i : Fin d, A i i) + ∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else A i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : A i i = ∑ j : Fin d, if i = j then A i j else 0 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j <;> simp [hij]
    rw [hsplit]
    field_simp [hd_pos.ne', hd1_pos.ne']
  rw [hsum_all]
  calc
    (∑ i : Fin d, ∑ j : Fin d, A i j) / (d : ℝ)
        = ∑ i : Fin d, (∑ j : Fin d, ∑ o : Fin m, (Q i o) ^ 2 * P o j) / (d : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [A, Matrix.mul_apply, hadamardSq_apply]
    _ = ∑ i : Fin d, ∑ o : Fin m, (Q i o) ^ 2 * avgRowVec P o := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [← Finset.mul_sum, avgRowVec_apply, mul_div_assoc]
    _ = Matrix.trace (Q * avgDiag P * Qᵀ) := by
      rw [Matrix.trace, avgDiag_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [Finset.sum_eq_single o]
      · simp; ring
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ o) hmem

/-- Distribution $L_2$ loss of `URP(P, Q)` at $\theta$ equals
$\frac{1}{n}(\mathrm{Tr}(Q \overline{P} Q^T) - \sum_x \theta_x^2)$ (`usenix.tex:470-473`). -/
theorem urp_distL2Loss (hd : 2 ≤ d) (hn : 1 ≤ n) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (θ : StdSimplex NNReal (Fin d)) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel (P := P) (isDiscreteMarkovKernel_perturbMatrix hM)
    distL2Loss (n := n) hMU (linearEstimator (urpRecon Q)) θ =
      (Matrix.trace (Q * avgDiag P * Qᵀ) - ∑ x : Fin d, ((θ.weights x : ℝ)) ^ 2) / (n : ℝ) := by
  intro P hMU
  have hQU : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (urpPerturb P))) (urpRecon Q) := by
    rw [perturbMatrix_kernelOfMatrix]
    exact urp_unbiasedRecon hQ
  have hunb : ∀ (θ' : StdSimplex NNReal (Fin d)) (x : Fin d),
      ∫ O, linearEstimator (urpRecon Q) O x ∂distResponseMeasure hMU θ' n =
        (θ'.weights x : ℝ) :=
    fun θ' x ↦ (expectation_and_var_linearEstimator_dist hMU hQU θ' hn x).1
  rw [distL2Loss_eq_sum_var hMU hunb θ]
  have hvar := (urp_var_formula hd hn hM hQ).2 θ
  simp_rw [fun x ↦ (hvar x).2, ← Finset.sum_div]
  have hθ_sum : ∑ x : Fin d, (θ.weights x : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
  have hnum :
      (∑ x : Fin d,
          (((∑ i : Fin d, (hadamardSq Q * P) i i) / d -
              (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else (hadamardSq Q * P) i j) /
                (d * (d - 1 : ℕ))) * (θ.weights x : ℝ) +
            (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else (hadamardSq Q * P) i j) /
              (d * (d - 1 : ℕ)) - ((θ.weights x : ℝ)) ^ 2)) =
        Matrix.trace (Q * avgDiag P * Qᵀ) - ∑ x : Fin d, ((θ.weights x : ℝ)) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hθ_sum, mul_one,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← urp_alpha_add_beta_eq_trace hd P Q]
    ring
  rw [hnum]

/-- Worst-case distribution $\mathcal{L}_2$ loss of `URP(P, Q)` equals
$\frac{1}{n}(\mathrm{Tr}(Q \overline{P} Q^T) - 1/d)$, attained at $\theta = \frac{1}{d}\mathbf{1}$
(`usenix.tex:476`). -/
theorem urp_worstDistL2Loss (hd : 2 ≤ d) (hn : 1 ≤ n) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel (P := P) (isDiscreteMarkovKernel_perturbMatrix hM)
    worstDistL2Loss (n := n) hMU (linearEstimator (urpRecon Q)) =
      (Matrix.trace (Q * avgDiag P * Qᵀ) - 1 / (d : ℝ)) / (n : ℝ) := by
  intro P hMU
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hunif : distL2Loss (n := n) hMU (linearEstimator (urpRecon Q)) (uniformSimplex hd1) =
      (Matrix.trace (Q * avgDiag P * Qᵀ) - 1 / (d : ℝ)) / (n : ℝ) := by
    rw [urp_distL2Loss hd hn hM hQ (uniformSimplex hd1)]
    congr 2
    simp only [uniformSimplex_weights, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  have hle : ∀ θ : StdSimplex NNReal (Fin d),
      distL2Loss (n := n) hMU (linearEstimator (urpRecon Q)) θ ≤
        (Matrix.trace (Q * avgDiag P * Qᵀ) - 1 / (d : ℝ)) / (n : ℝ) := fun θ ↦ by
    rw [urp_distL2Loss hd hn hM hQ θ]
    have hθ_sum : ∑ x : Fin d, (θ.weights x : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
    have hcs : 1 / (d : ℝ) ≤ ∑ x : Fin d, ((θ.weights x : ℝ)) ^ 2 := by
      have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
        (f := fun x : Fin d ↦ (θ.weights x : ℝ))
      rw [hθ_sum, Finset.card_fin, one_pow] at hsq
      exact (div_le_iff₀' hd_pos).mpr hsq
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  rw [worstDistL2Loss_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨uniformSimplex hd1, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨θ, rfl⟩; exact hle θ
  · intro w hw
    exact ⟨_, ⟨uniformSimplex hd1, rfl⟩, hw.trans_eq hunif.symm⟩

/-- Pointwise frequency $L_2$ loss of `URP(P, Q)` is independent of dataset $X$ and equals
$\frac{1}{n}(\mathrm{Tr}(Q \overline{P} Q^T) - 1)$ (`usenix.tex:526`). -/
theorem urp_freqL2Loss (hd : 2 ≤ d) (hn : 1 ≤ n) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (X : Fin n → Fin d) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel (P := P) (isDiscreteMarkovKernel_perturbMatrix hM)
    freqL2Loss hMU (linearEstimator (urpRecon Q)) X =
      (Matrix.trace (Q * avgDiag P * Qᵀ) - 1) / (n : ℝ) := by
  intro P hMU
  have hQU : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (urpPerturb P))) (urpRecon Q) := by
    rw [perturbMatrix_kernelOfMatrix]
    exact urp_unbiasedRecon hQ
  have hunb : ∀ (X' : Fin n → Fin d) (x : Fin d),
      ∫ O, linearEstimator (urpRecon Q) O x ∂clientResponseMeasure hMU X' =
        empiricalFreq X' x :=
    fun X' x ↦ linearEstimator_unbiased_freq hMU hQU X' hn x
  rw [freqL2Loss_eq_sum_var hMU hunb X]
  have hvar := (urp_var_formula hd hn hM hQ).1 X
  simp_rw [fun x ↦ (hvar x).2, ← Finset.sum_div]
  have hf_sum : ∑ x : Fin d, empiricalFreq X x = 1 := sum_empiricalFreq X hn
  let A := hadamardSq Q * P
  let α : ℝ := (∑ i : Fin d, A i i) / d
  let β : ℝ := (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else A i j) / (d * (d - 1 : ℕ))
  congr 1
  calc
    (∑ x : Fin d, ((α - β) * empiricalFreq X x + β - empiricalFreq X x))
        = (α + ((d : ℝ) - 1) * β) - 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hf_sum, mul_one,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    _ = Matrix.trace (Q * avgDiag P * Qᵀ) - 1 := by
      rw [urp_alpha_add_beta_eq_trace hd P Q]

/-- Worst-case frequency $\mathcal{L}_2$ loss of `URP(P, Q)` equals
$\frac{1}{n}(\mathrm{Tr}(Q \overline{P} Q^T) - 1)$ (`usenix.tex:526`). -/
theorem urp_worstFreqL2Loss (hd : 2 ≤ d) (hn : 1 ≤ n) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel (P := P) (isDiscreteMarkovKernel_perturbMatrix hM)
    worstFreqL2Loss (n := n) hMU (linearEstimator (urpRecon Q)) =
      (Matrix.trace (Q * avgDiag P * Qᵀ) - 1) / (n : ℝ) := by
  intro P hMU
  let X₀ : Fin n → Fin d := fun _ ↦ ⟨0, by omega⟩
  rw [worstFreqL2Loss_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨X₀, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨X, rfl⟩; exact (urp_freqL2Loss hd hn hM hQ X).le
  · intro w hw
    exact ⟨_, ⟨X₀, rfl⟩, hw.trans_eq (urp_freqL2Loss hd hn hM hQ X₀).symm⟩

end UniformlyRandomPermutation

end Papers.arxiv_2603_11523
