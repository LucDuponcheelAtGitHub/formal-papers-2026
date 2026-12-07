module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Limin Xu, and Zhenyi Zhu,
"Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties",
arXiv:2602.06808 (v2), https://arxiv.org/abs/2602.06808.
Original paper copyright (c) 2026 Liu Liu, Limin Xu, and Zhenyi Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_06808.SchrodingerSplitting

/-!
# Schrödinger Projector-Splitting and Unconventional Integrators (Algorithms 1 & 2)

This module formalizes the projector-splitting integrator (Algorithm 1) and the unconventional
integrator (Algorithm 2, both printed and Ceruti–Lubich-repaired signs) for the semiclassical
Schrödinger equation with uncertainties (`DLR.tex`, lines 404–457) of `arXiv:2602.06808v2`. All
statements are proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.06808».IsSchrodingerProjSplitStep`,
  `Papers.«arxiv-2602.06808».IsSchrodingerProjSplitRollout`: single-step and multi-step trajectory
  relations for Algorithm 1.
* `Papers.«arxiv-2602.06808».isSchrodingerProjSplitStep_iff_operator`,
  `Papers.«arxiv-2602.06808».exists_substeps_of_isSchrodingerProjSplitStep`: equivalence with the
  projected operator form and reconstruction of the three Lie–Trotter splitting PDE substeps.
* `Papers.«arxiv-2602.06808».IsSchrodingerUnconvPrintedStep`,
  `Papers.«arxiv-2602.06808».IsSchrodingerUnconvPrintedRollout`: printed Algorithm 2
  (`-\frac{1}{i\varepsilon}` in the core $S$-step ODE).
* `Papers.«arxiv-2602.06808».IsSchrodingerUnconvRepairedStep`,
  `Papers.«arxiv-2602.06808».IsSchrodingerUnconvRepairedRollout`: Ceruti–Lubich-repaired Algorithm 2
  (`+\frac{1}{i\varepsilon}` in the core $S$-step ODE).
* `Papers.«arxiv-2602.06808».unconv_init_core_eq_jointInner`: exact projection identity relating the
  unconventional initializer $\sum_{k,l} a_{ki} S^n_{kl} b_{lj}$ to `jointInner`.

## Source correspondence

* `DLR.tex`, Algorithm 1 (`\label{alg: PS_integrator_Schrodinger}`,
  lines 404–430): `IsSchrodingerProjSplitStep`, `IsSchrodingerProjSplitRollout`,
  `isSchrodingerProjSplitStep_iff_operator`, `exists_substeps_of_isSchrodingerProjSplitStep`.
* `DLR.tex`, Algorithm 2 (`\label{alg: UI_integrator_Schrodinger}`,
  lines 433–457): `IsSchrodingerUnconvPrintedStep`, `IsSchrodingerUnconvPrintedRollout`,
  `IsSchrodingerUnconvRepairedStep`, `IsSchrodingerUnconvRepairedRollout`,
  `unconv_init_core_eq_jointInner`.

## Formalization notes

* Sign discrepancy in Algorithm 2 (`DLR.tex`, line 451): the printed $S$-step ODE reads
  $\dot S_{ij} = -\frac{1}{i\varepsilon}\sum_{l,k}[-\frac{\varepsilon^2}{2}\mathcal C^{(21)}_{il}
  \delta_{kj} + \mathcal D^{(22)}_{iljk}] S_{lk}$, duplicating the backward-in-time sign of
  Algorithm 1 rather than the forward-in-time sign $+\frac{1}{i\varepsilon}$ of the unconventional
  integrator (Ceruti and Lubich, 2022). Both the printed (`IsSchrodingerUnconvPrintedStep`) and
  repaired (`IsSchrodingerUnconvRepairedStep`) formulations are preserved here; a full continuous
  1D quantum harmonic oscillator counterexample is proved in `SchrodingerErratum.lean`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ComplexConjugate Matrix

namespace Papers.arxiv_2602_06808

private lemma laplacian_finset_sum_integrators {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Finset ι} {f : ι → E → F} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Laplacian.laplacian (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, Laplacian.laplacian (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : ContDiffAt ℝ 2 (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, f i y) x :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [heq, hfa.laplacian_add hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

private lemma memJointL2_schrodingerRHS_lowRankEval {m n r : ℕ} {ε : ℝ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} (S : Matrix (Fin r) (Fin r) ℂ)
    {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} (hπ : IsProbDensity π)
    (hW : IsRandomOrthonormal π W) (hX_cd : ∀ l, ContDiff ℝ 2 (X l))
    (hX_lap : ∀ l, MemLp (Laplacian.laplacian (X l)) 2 volume)
    (hVXW : ∀ l k, MemJointL2 π (fun x ξ ↦ (V x ξ : ℂ) * X l x * W k ξ)) :
    MemJointL2 π (schrodingerRHS ε V (lowRankEval X S W)) := by
  have hRHS : schrodingerRHS ε V (lowRankEval X S W) =
      (1 / (Complex.I * (ε : ℂ))) • fun x ξ ↦ ∑ l : Fin r, ∑ k : Fin r, S l k *
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (X l) x * W k ξ) +
          (V x ξ : ℂ) * X l x * W k ξ) := by
    ext x ξ
    let c : Fin r → ℂ := fun l ↦ ∑ k : Fin r, S l k * W k ξ
    have hsum : (fun y ↦ lowRankEval X S W y ξ) = fun y ↦ ∑ l : Fin r, c l • X l y := by
      ext y; rw [lowRankEval_def]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [c, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hlap : Laplacian.laplacian (fun y ↦ lowRankEval X S W y ξ) x =
        ∑ l : Fin r, c l * Laplacian.laplacian (X l) x := by
      rw [hsum, laplacian_finset_sum_integrators (f := fun l y ↦ c l • X l y)
        (fun l _ ↦ ((hX_cd l).const_smul (c l)).contDiffAt)]
      exact Finset.sum_congr rfl fun l _ ↦
        InnerProductSpace.laplacian_smul (𝕜 := ℂ) (c l) (hX_cd l).contDiffAt
    rw [schrodingerRHS_def, hlap]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    simp_rw [c, lowRankEval_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hRHS]
  refine MemJointL2.const_smul (memJointL2_finset_sum Finset.univ fun l _ ↦
    memJointL2_finset_sum Finset.univ fun k _ ↦ ?_) _
  have h1 : MemJointL2 π (fun x ξ ↦ Laplacian.laplacian (X l) x * W k ξ) :=
    memJointL2_mul hπ (hX_lap l) (hW.memRandomL2 hπ k)
  have hadd : (fun x ξ ↦ -(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (X l) x * W k ξ) +
      (V x ξ : ℂ) * X l x * W k ξ) =
      (-((ε ^ 2 / 2 : ℝ) : ℂ)) • (fun x ξ ↦ Laplacian.laplacian (X l) x * W k ξ) +
        (fun x ξ ↦ (V x ξ : ℂ) * X l x * W k ξ) := by
    ext x ξ; simp [smul_eq_mul, mul_assoc]
  change MemJointL2 π (S l k • fun x ξ ↦
    -(((ε ^ 2 / 2 : ℝ) : ℂ) * Laplacian.laplacian (X l) x * W k ξ) +
      (V x ξ : ℂ) * X l x * W k ξ)
  rw [hadd]
  exact ((h1.const_smul _).add (hVXW l k)).const_smul (S l k)

/-! ### 1. Projector-splitting integrator (Algorithm 1) -/

/-- Single-step trajectory relation of the **projector-splitting integrator** for the uncertain
semiclassical Schrödinger equation:
1. K-step ODE on `[t₀, t₁]` from `∑ᵢ X_n(i) S_n(i, j)` followed by spatial orthonormalization
   `K(t₁, j) = ∑ᵢ X_n1(i) S_hat(i, j)`;
2. S-step ODE on `[t₀, t₁]` with the backward sign `-(1/(iε))` from `S_hat` to `S_tilde`;
3. L-step ODE on `[t₀, t₁]` from `∑ⱼ S_tilde(i, j) W_n(j)` followed by random orthonormalization
   `L(t₁, i) = ∑ⱼ S_n1(i, j) W_n1(j)`. -/
def IsSchrodingerProjSplitStep {m n r : ℕ} (ε : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ t₁ : ℝ)
    (X_n : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n : Matrix (Fin r) (Fin r) ℂ)
    (W_n : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n1 : Matrix (Fin r) (Fin r) ℂ)
    (W_n1 : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∃ (K : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_hat : Matrix (Fin r) (Fin r) ℂ)
    (S : ℝ → Matrix (Fin r) (Fin r) ℂ) (S_tilde : Matrix (Fin r) (Fin r) ℂ)
    (L : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ),
    (∀ j x, K t₀ j x = ∑ i : Fin r, X_n i x * S_n i j) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ j, ContDiff ℝ 2 (K t j)) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ j x, HasDerivAt (fun s ↦ K s j x)
      ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) * Laplacian.laplacian (K t l) x) +
          schrodingerKCoeff π V W_n x j l * K t l x)) t) ∧
    IsSpatialOrthonormal X_n1 ∧
    (∀ j x, K t₁ j x = ∑ i : Fin r, X_n1 i x * S_hat i j) ∧
    S t₀ = S_hat ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun s ↦ S s i j)
      (-(1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r, ∑ k : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n1 i l *
            (if k = j then 1 else 0)) +
          schrodingerPotentialTensor π V X_n1 W_n i l j k) * S t l k) t) ∧
    S_tilde = S t₁ ∧
    (∀ i ξ, L t₀ i ξ = ∑ j : Fin r, S_tilde i j * W_n j ξ) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
      ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n1 i l) +
          schrodingerLCoeff V X_n1 ξ i l) * L t l ξ) t) ∧
    IsRandomOrthonormal π W_n1 ∧
    (∀ i ξ, L t₁ i ξ = ∑ j : Fin r, S_n1 i j * W_n1 j ξ)

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsSchrodingerProjSplitStep`. -/
theorem isSchrodingerProjSplitStep_def {m n r : ℕ} (ε : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ t₁ : ℝ)
    (X_n : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n : Matrix (Fin r) (Fin r) ℂ)
    (W_n : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n1 : Matrix (Fin r) (Fin r) ℂ)
    (W_n1 : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsSchrodingerProjSplitStep ε π V t₀ t₁ X_n S_n W_n X_n1 S_n1 W_n1 ↔
      ∃ (K : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_hat : Matrix (Fin r) (Fin r) ℂ)
        (S : ℝ → Matrix (Fin r) (Fin r) ℂ) (S_tilde : Matrix (Fin r) (Fin r) ℂ)
        (L : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ),
        (∀ j x, K t₀ j x = ∑ i : Fin r, X_n i x * S_n i j) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ j, ContDiff ℝ 2 (K t j)) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ j x, HasDerivAt (fun s ↦ K s j x)
          ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
            (-(((ε ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) *
                Laplacian.laplacian (K t l) x) +
              schrodingerKCoeff π V W_n x j l * K t l x)) t) ∧
        IsSpatialOrthonormal X_n1 ∧
        (∀ j x, K t₁ j x = ∑ i : Fin r, X_n1 i x * S_hat i j) ∧
        S t₀ = S_hat ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun s ↦ S s i j)
          (-(1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r, ∑ k : Fin r,
            (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n1 i l *
                (if k = j then 1 else 0)) +
              schrodingerPotentialTensor π V X_n1 W_n i l j k) * S t l k) t) ∧
        S_tilde = S t₁ ∧
        (∀ i ξ, L t₀ i ξ = ∑ j : Fin r, S_tilde i j * W_n j ξ) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
          ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
            (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n1 i l) +
              schrodingerLCoeff V X_n1 ξ i l) * L t l ξ) t) ∧
        IsRandomOrthonormal π W_n1 ∧
        (∀ i ξ, L t₁ i ξ = ∑ j : Fin r, S_n1 i j * W_n1 j ξ) := Iff.rfl

/-- Multi-step rollout of `IsSchrodingerProjSplitStep` over `N` uniform steps of size `dt` starting
at `t₀`. -/
def IsSchrodingerProjSplitRollout {m n r : ℕ} (ε : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ dt : ℝ) (N : ℕ)
    (X : ℕ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (S : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (W : ℕ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∀ k < N, IsSchrodingerProjSplitStep ε π V (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
    (X k) (S k) (W k) (X (k + 1)) (S (k + 1)) (W (k + 1))

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsSchrodingerProjSplitRollout`. -/
theorem isSchrodingerProjSplitRollout_def {m n r : ℕ} (ε : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ dt : ℝ) (N : ℕ)
    (X : ℕ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (S : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (W : ℕ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsSchrodingerProjSplitRollout ε π V t₀ dt N X S W ↔
      ∀ k < N, IsSchrodingerProjSplitStep ε π V (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
        (X k) (S k) (W k) (X (k + 1)) (S (k + 1)) (W (k + 1)) := Iff.rfl

/-- Equivalence between the matrix/tensor PDE/ODE formulation `IsSchrodingerProjSplitStep` and the
projected `schrodingerRHS` inner-product formulation under `L²` and `C²` regularity hypotheses. -/
theorem isSchrodingerProjSplitStep_iff_operator {m n r : ℕ} {ε : ℝ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ} {t₀ t₁ : ℝ}
    {X_n X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {S_n S_n1 : Matrix (Fin r) (Fin r) ℂ}
    {W_n W_n1 : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hW_n : IsRandomOrthonormal π W_n)
    (hX_cd : ∀ l, ContDiff ℝ 2 (X_n1 l))
    (hX_lap : ∀ l, MemLp (Laplacian.laplacian (X_n1 l)) 2 volume)
    (hVW : ∀ x l, MemRandomL2 π (fun ξ ↦ (V x ξ : ℂ) * W_n l ξ))
    (hVXW : ∀ l k, MemJointL2 π (fun x ξ ↦ (V x ξ : ℂ) * X_n1 l x * W_n k ξ))
    (hVX : ∀ ξ l, MemLp (fun x ↦ (V x ξ : ℂ) * X_n1 l x) 2 volume) :
    IsSchrodingerProjSplitStep ε π V t₀ t₁ X_n S_n W_n X_n1 S_n1 W_n1 ↔
      ∃ (K : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_hat : Matrix (Fin r) (Fin r) ℂ)
        (S : ℝ → Matrix (Fin r) (Fin r) ℂ) (S_tilde : Matrix (Fin r) (Fin r) ℂ)
        (L : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ),
        (∀ j x, K t₀ j x = ∑ i : Fin r, X_n i x * S_n i j) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ j, ContDiff ℝ 2 (K t j)) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ j x, HasDerivAt (fun s ↦ K s j x)
          (partialInnerXi π (schrodingerRHS ε V (fun y η ↦ ∑ l : Fin r, K t l y * W_n l η))
            (W_n j) x) t) ∧
        IsSpatialOrthonormal X_n1 ∧
        (∀ j x, K t₁ j x = ∑ i : Fin r, X_n1 i x * S_hat i j) ∧
        S t₀ = S_hat ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun s ↦ S s i j)
          (-jointInner π (schrodingerRHS ε V (lowRankEval X_n1 (S t) W_n))
            (fun y η ↦ X_n1 i y * W_n j η)) t) ∧
        S_tilde = S t₁ ∧
        (∀ i ξ, L t₀ i ξ = ∑ j : Fin r, S_tilde i j * W_n j ξ) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
          (partialInnerX (schrodingerRHS ε V (fun y η ↦ ∑ l : Fin r, X_n1 l y * L t l η))
            (X_n1 i) ξ) t) ∧
        IsRandomOrthonormal π W_n1 ∧
        (∀ i ξ, L t₁ i ξ = ∑ j : Fin r, S_n1 i j * W_n1 j ξ) := by
  constructor
  · rintro ⟨K, S_hat, S, S_tilde, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨K, S_hat, S, S_tilde, L, h1, h2, fun t ht j x ↦ ?_, h4, h5, h6, fun t ht i j ↦ ?_,
      h8, h9, fun t ht i ξ ↦ ?_, h11, h12⟩
    · rw [partialInnerXi_schrodingerRHS_eq hπ hW_n (h2 t ht) x (hVW x) j]
      exact h3 t ht j x
    · rw [jointInner_schrodingerRHS_lowRankEval_eq (S t) hπ h4 hW_n hX_cd hX_lap hVXW i j,
        ← neg_mul]
      exact h7 t ht i j
    · rw [partialInnerX_schrodingerRHS_eq h4 hX_cd hX_lap ξ (hVX ξ) i]
      exact h10 t ht i ξ
  · rintro ⟨K, S_hat, S, S_tilde, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨K, S_hat, S, S_tilde, L, h1, h2, fun t ht j x ↦ ?_, h4, h5, h6, fun t ht i j ↦ ?_,
      h8, h9, fun t ht i ξ ↦ ?_, h11, h12⟩
    · have hk := h3 t ht j x
      rwa [partialInnerXi_schrodingerRHS_eq hπ hW_n (h2 t ht) x (hVW x) j] at hk
    · have hs := h7 t ht i j
      rwa [jointInner_schrodingerRHS_lowRankEval_eq (S t) hπ h4 hW_n hX_cd hX_lap hVXW i j,
        ← neg_mul] at hs
    · have hl := h10 t ht i ξ
      rwa [partialInnerX_schrodingerRHS_eq h4 hX_cd hX_lap ξ (hVX ξ) i] at hl

/-- **Projector-splitting substep reconstruction**: every valid `IsSchrodingerProjSplitStep`
realizes the three Lie–Trotter projector-splitting PDE substeps (`ψ₁`, `ψ₂`, `ψ₃`) chaining
`lowRankEval X_n S_n W_n` at `t₀` to `lowRankEval X_n1 S_n1 W_n1` at `t₁`. -/
theorem exists_substeps_of_isSchrodingerProjSplitStep {m n r : ℕ} {ε : ℝ}
    {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ} {t₀ t₁ : ℝ}
    {X_n X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {S_n S_n1 : Matrix (Fin r) (Fin r) ℂ}
    {W_n W_n1 : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hW_n : IsRandomOrthonormal π W_n)
    (hX_cd : ∀ l, ContDiff ℝ 2 (X_n1 l))
    (hX_lap : ∀ l, MemLp (Laplacian.laplacian (X_n1 l)) 2 volume)
    (hVW : ∀ x l, MemRandomL2 π (fun ξ ↦ (V x ξ : ℂ) * W_n l ξ))
    (hVXW : ∀ l k, MemJointL2 π (fun x ξ ↦ (V x ξ : ℂ) * X_n1 l x * W_n k ξ))
    (hVX : ∀ ξ l, MemLp (fun x ↦ (V x ξ : ℂ) * X_n1 l x) 2 volume)
    (hstep : IsSchrodingerProjSplitStep ε π V t₀ t₁ X_n S_n W_n X_n1 S_n1 W_n1) :
    ∃ ψ₁ ψ₂ ψ₃ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ,
      ψ₁ t₀ = lowRankEval X_n S_n W_n ∧
      (∀ t ∈ Set.Icc t₀ t₁, ∀ x ξ, HasDerivAt (fun s ↦ ψ₁ s x ξ)
        (projRandom π W_n (schrodingerRHS ε V (ψ₁ t)) x ξ) t) ∧
      ψ₂ t₀ = ψ₁ t₁ ∧
      (∀ t ∈ Set.Icc t₀ t₁, ∀ x ξ, HasDerivAt (fun s ↦ ψ₂ s x ξ)
        (-projRandom π W_n (projSpatial X_n1 (schrodingerRHS ε V (ψ₂ t))) x ξ) t) ∧
      ψ₃ t₀ = ψ₂ t₁ ∧
      (∀ t ∈ Set.Icc t₀ t₁, ∀ x ξ, HasDerivAt (fun s ↦ ψ₃ s x ξ)
        (projSpatial X_n1 (schrodingerRHS ε V (ψ₃ t)) x ξ) t) ∧
      ψ₃ t₁ = lowRankEval X_n1 S_n1 W_n1 := by
  obtain ⟨K, S_hat, S, S_tilde, L, hK0, _, hK, hX_n1, hK1, hS0, hS, hS1, hL0, hL, _, hL1⟩ :=
    (isSchrodingerProjSplitStep_iff_operator hπ hW_n hX_cd hX_lap hVW hVXW hVX).mp hstep
  obtain ⟨h1_init, h1_ode, _⟩ :=
    schrodingerKStep_converse (fun _ ↦ schrodingerRHS ε V) hπ hW_n hK0 hK
  obtain ⟨h2_init, h2_ode, _⟩ :=
    schrodingerSStep_converse (fun _ ↦ schrodingerRHS ε V) hπ hX_n1 hW_n hS0
      (fun t _ ↦ memJointL2_schrodingerRHS_lowRankEval (S t) hπ hW_n hX_cd hX_lap hVXW) hS
  obtain ⟨h3_init, h3_ode, _⟩ :=
    schrodingerLStep_converse (fun _ ↦ schrodingerRHS ε V) hX_n1 hL0 hL
  refine ⟨fun t x ξ ↦ ∑ j : Fin r, K t j x * W_n j ξ, fun t ↦ lowRankEval X_n1 (S t) W_n,
    fun t x ξ ↦ ∑ i : Fin r, X_n1 i x * L t i ξ, h1_init, h1_ode, ?_, h2_ode, ?_, h3_ode, ?_⟩
  · ext x ξ
    rw [h2_init, lowRankEval_def]
    simp_rw [hK1, Finset.sum_mul]
    rw [Finset.sum_comm]
  · rw [h3_init, hS1]
  · ext x ξ
    rw [lowRankEval_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hL1 i ξ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 2. Unconventional integrator (Algorithm 2: printed and repaired) -/

/-- Single-step trajectory relation of the **printed unconventional integrator** for the uncertain
semiclassical Schrödinger equation, using the leading minus sign `-\frac{1}{i\varepsilon}` in the
core $S$-step ODE. -/
def IsSchrodingerUnconvPrintedStep {m n r : ℕ} (ε : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ t₁ : ℝ)
    (X_n : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n : Matrix (Fin r) (Fin r) ℂ)
    (W_n : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n1 : Matrix (Fin r) (Fin r) ℂ)
    (W_n1 : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∃ (K : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_hat : Matrix (Fin r) (Fin r) ℂ)
    (L : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ) (S_tilde : Matrix (Fin r) (Fin r) ℂ)
    (S : ℝ → Matrix (Fin r) (Fin r) ℂ),
    (∀ j x, K t₀ j x = ∑ i : Fin r, X_n i x * S_n i j) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ j, ContDiff ℝ 2 (K t j)) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ j x, HasDerivAt (fun s ↦ K s j x)
      ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) * Laplacian.laplacian (K t l) x) +
          schrodingerKCoeff π V W_n x j l * K t l x)) t) ∧
    IsSpatialOrthonormal X_n1 ∧
    (∀ j x, K t₁ j x = ∑ i : Fin r, X_n1 i x * S_hat i j) ∧
    (∀ i ξ, L t₀ i ξ = ∑ j : Fin r, S_n i j * W_n j ξ) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
      ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n i l) +
          schrodingerLCoeff V X_n ξ i l) * L t l ξ) t) ∧
    IsRandomOrthonormal π W_n1 ∧
    (∀ i ξ, L t₁ i ξ = ∑ j : Fin r, S_tilde i j * W_n1 j ξ) ∧
    (∀ i j, S t₀ i j = ∑ k : Fin r, ∑ l : Fin r,
      spatialInner (X_n k) (X_n1 i) * S_n k l * randomInner π (W_n l) (W_n1 j)) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun s ↦ S s i j)
      (-(1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r, ∑ k : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n1 i l *
            (if k = j then 1 else 0)) +
          schrodingerPotentialTensor π V X_n1 W_n1 i l j k) * S t l k) t) ∧
    S_n1 = S t₁

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsSchrodingerUnconvPrintedStep`. -/
theorem isSchrodingerUnconvPrintedStep_def {m n r : ℕ} (ε : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ t₁ : ℝ)
    (X_n : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n : Matrix (Fin r) (Fin r) ℂ)
    (W_n : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n1 : Matrix (Fin r) (Fin r) ℂ)
    (W_n1 : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsSchrodingerUnconvPrintedStep ε π V t₀ t₁ X_n S_n W_n X_n1 S_n1 W_n1 ↔
      ∃ (K : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_hat : Matrix (Fin r) (Fin r) ℂ)
        (L : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ) (S_tilde : Matrix (Fin r) (Fin r) ℂ)
        (S : ℝ → Matrix (Fin r) (Fin r) ℂ),
        (∀ j x, K t₀ j x = ∑ i : Fin r, X_n i x * S_n i j) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ j, ContDiff ℝ 2 (K t j)) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ j x, HasDerivAt (fun s ↦ K s j x)
          ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
            (-(((ε ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) *
                Laplacian.laplacian (K t l) x) +
              schrodingerKCoeff π V W_n x j l * K t l x)) t) ∧
        IsSpatialOrthonormal X_n1 ∧
        (∀ j x, K t₁ j x = ∑ i : Fin r, X_n1 i x * S_hat i j) ∧
        (∀ i ξ, L t₀ i ξ = ∑ j : Fin r, S_n i j * W_n j ξ) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
          ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
            (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n i l) +
              schrodingerLCoeff V X_n ξ i l) * L t l ξ) t) ∧
        IsRandomOrthonormal π W_n1 ∧
        (∀ i ξ, L t₁ i ξ = ∑ j : Fin r, S_tilde i j * W_n1 j ξ) ∧
        (∀ i j, S t₀ i j = ∑ k : Fin r, ∑ l : Fin r,
          spatialInner (X_n k) (X_n1 i) * S_n k l * randomInner π (W_n l) (W_n1 j)) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun s ↦ S s i j)
          (-(1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r, ∑ k : Fin r,
            (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n1 i l *
                (if k = j then 1 else 0)) +
              schrodingerPotentialTensor π V X_n1 W_n1 i l j k) * S t l k) t) ∧
        S_n1 = S t₁ := Iff.rfl

/-- Multi-step rollout of `IsSchrodingerUnconvPrintedStep` over `N` uniform steps of size `dt`. -/
def IsSchrodingerUnconvPrintedRollout {m n r : ℕ} (ε : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ dt : ℝ) (N : ℕ)
    (X : ℕ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (S : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (W : ℕ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∀ k < N, IsSchrodingerUnconvPrintedStep ε π V (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
    (X k) (S k) (W k) (X (k + 1)) (S (k + 1)) (W (k + 1))

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsSchrodingerUnconvPrintedRollout`. -/
theorem isSchrodingerUnconvPrintedRollout_def {m n r : ℕ} (ε : ℝ)
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ dt : ℝ) (N : ℕ)
    (X : ℕ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (S : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (W : ℕ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsSchrodingerUnconvPrintedRollout ε π V t₀ dt N X S W ↔
      ∀ k < N, IsSchrodingerUnconvPrintedStep ε π V (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
        (X k) (S k) (W k) (X (k + 1)) (S (k + 1)) (W (k + 1)) := Iff.rfl

/-- Single-step trajectory relation of the **repaired unconventional integrator** (Ceruti and
Lubich, 2022) for the uncertain semiclassical Schrödinger equation, using the forward sign
`+\frac{1}{i\varepsilon}` in the core $S$-step ODE. -/
def IsSchrodingerUnconvRepairedStep {m n r : ℕ} (ε : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ t₁ : ℝ)
    (X_n : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n : Matrix (Fin r) (Fin r) ℂ)
    (W_n : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n1 : Matrix (Fin r) (Fin r) ℂ)
    (W_n1 : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∃ (K : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_hat : Matrix (Fin r) (Fin r) ℂ)
    (L : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ) (S_tilde : Matrix (Fin r) (Fin r) ℂ)
    (S : ℝ → Matrix (Fin r) (Fin r) ℂ),
    (∀ j x, K t₀ j x = ∑ i : Fin r, X_n i x * S_n i j) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ j, ContDiff ℝ 2 (K t j)) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ j x, HasDerivAt (fun s ↦ K s j x)
      ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) * Laplacian.laplacian (K t l) x) +
          schrodingerKCoeff π V W_n x j l * K t l x)) t) ∧
    IsSpatialOrthonormal X_n1 ∧
    (∀ j x, K t₁ j x = ∑ i : Fin r, X_n1 i x * S_hat i j) ∧
    (∀ i ξ, L t₀ i ξ = ∑ j : Fin r, S_n i j * W_n j ξ) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
      ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n i l) +
          schrodingerLCoeff V X_n ξ i l) * L t l ξ) t) ∧
    IsRandomOrthonormal π W_n1 ∧
    (∀ i ξ, L t₁ i ξ = ∑ j : Fin r, S_tilde i j * W_n1 j ξ) ∧
    (∀ i j, S t₀ i j = ∑ k : Fin r, ∑ l : Fin r,
      spatialInner (X_n k) (X_n1 i) * S_n k l * randomInner π (W_n l) (W_n1 j)) ∧
    (∀ t ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun s ↦ S s i j)
      ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r, ∑ k : Fin r,
        (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n1 i l *
            (if k = j then 1 else 0)) +
          schrodingerPotentialTensor π V X_n1 W_n1 i l j k) * S t l k) t) ∧
    S_n1 = S t₁

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsSchrodingerUnconvRepairedStep`. -/
theorem isSchrodingerUnconvRepairedStep_def {m n r : ℕ} (ε : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ t₁ : ℝ)
    (X_n : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n : Matrix (Fin r) (Fin r) ℂ)
    (W_n : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_n1 : Matrix (Fin r) (Fin r) ℂ)
    (W_n1 : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsSchrodingerUnconvRepairedStep ε π V t₀ t₁ X_n S_n W_n X_n1 S_n1 W_n1 ↔
      ∃ (K : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S_hat : Matrix (Fin r) (Fin r) ℂ)
        (L : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ) (S_tilde : Matrix (Fin r) (Fin r) ℂ)
        (S : ℝ → Matrix (Fin r) (Fin r) ℂ),
        (∀ j x, K t₀ j x = ∑ i : Fin r, X_n i x * S_n i j) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ j, ContDiff ℝ 2 (K t j)) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ j x, HasDerivAt (fun s ↦ K s j x)
          ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
            (-(((ε ^ 2 / 2 : ℝ) : ℂ) * (if j = l then 1 else 0) *
                Laplacian.laplacian (K t l) x) +
              schrodingerKCoeff π V W_n x j l * K t l x)) t) ∧
        IsSpatialOrthonormal X_n1 ∧
        (∀ j x, K t₁ j x = ∑ i : Fin r, X_n1 i x * S_hat i j) ∧
        (∀ i ξ, L t₀ i ξ = ∑ j : Fin r, S_n i j * W_n j ξ) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ i ξ, HasDerivAt (fun s ↦ L s i ξ)
          ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r,
            (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n i l) +
              schrodingerLCoeff V X_n ξ i l) * L t l ξ) t) ∧
        IsRandomOrthonormal π W_n1 ∧
        (∀ i ξ, L t₁ i ξ = ∑ j : Fin r, S_tilde i j * W_n1 j ξ) ∧
        (∀ i j, S t₀ i j = ∑ k : Fin r, ∑ l : Fin r,
          spatialInner (X_n k) (X_n1 i) * S_n k l * randomInner π (W_n l) (W_n1 j)) ∧
        (∀ t ∈ Set.Icc t₀ t₁, ∀ i j, HasDerivAt (fun s ↦ S s i j)
          ((1 / (Complex.I * (ε : ℂ))) * ∑ l : Fin r, ∑ k : Fin r,
            (-(((ε ^ 2 / 2 : ℝ) : ℂ) * schrodingerLaplacianCoeff X_n1 i l *
                (if k = j then 1 else 0)) +
              schrodingerPotentialTensor π V X_n1 W_n1 i l j k) * S t l k) t) ∧
        S_n1 = S t₁ := Iff.rfl

/-- Multi-step rollout of `IsSchrodingerUnconvRepairedStep` over `N` uniform steps of size `dt`. -/
def IsSchrodingerUnconvRepairedRollout {m n r : ℕ} (ε : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ dt : ℝ) (N : ℕ)
    (X : ℕ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (S : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (W : ℕ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∀ k < N, IsSchrodingerUnconvRepairedStep ε π V (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
    (X k) (S k) (W k) (X (k + 1)) (S (k + 1)) (W (k + 1))

/-- Unfolded definition of `Papers.«arxiv-2602.06808».IsSchrodingerUnconvRepairedRollout`. -/
theorem isSchrodingerUnconvRepairedRollout_def {m n r : ℕ} (ε : ℝ)
    (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) (t₀ dt : ℝ) (N : ℕ)
    (X : ℕ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (S : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (W : ℕ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsSchrodingerUnconvRepairedRollout ε π V t₀ dt N X S W ↔
      ∀ k < N, IsSchrodingerUnconvRepairedStep ε π V (t₀ + k * dt) (t₀ + (k + 1 : ℕ) * dt)
        (X k) (S k) (W k) (X (k + 1)) (S (k + 1)) (W (k + 1)) := Iff.rfl

/-- The unconventional core-matrix initializer
`∑_{k,l} ⟨X_n k, X_n1 i⟩_x S_n(k, l) ⟨W_n l, W_n1 j⟩_ξ` equals the orthogonal projection
`⟨lowRankEval X_n S_n W_n, X_n1 i W_n1 j⟩_{x,ξ}` of the previous step onto the updated basis. -/
theorem unconv_init_core_eq_jointInner {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {X_n X_n1 : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} (S_n : Matrix (Fin r) (Fin r) ℂ)
    {W_n W_n1 : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} {i j : Fin r} (hπ : IsProbDensity π)
    (hX_n : ∀ k, MemLp (X_n k) 2 volume) (hW_n : ∀ l, MemRandomL2 π (W_n l))
    (hX_n1 : MemLp (X_n1 i) 2 volume) (hW_n1 : MemRandomL2 π (W_n1 j)) :
    (∑ k : Fin r, ∑ l : Fin r,
      spatialInner (X_n k) (X_n1 i) * S_n k l * randomInner π (W_n l) (W_n1 j)) =
      jointInner π (lowRankEval X_n S_n W_n) (fun x ξ ↦ X_n1 i x * W_n1 j ξ) := by
  have hmem_kl : ∀ k l : Fin r, MemJointL2 π (fun x ξ ↦ X_n k x * S_n k l * W_n l ξ) :=
    fun k l ↦ by
      have heq : (fun x ξ ↦ X_n k x * S_n k l * W_n l ξ) =
          S_n k l • fun x ξ ↦ X_n k x * W_n l ξ := by
        ext x ξ; simp [smul_eq_mul, mul_left_comm, mul_assoc]
      rw [heq]; exact (memJointL2_mul hπ (hX_n k) (hW_n l)).const_smul (S_n k l)
  have hij : MemJointL2 π (fun x ξ ↦ X_n1 i x * W_n1 j ξ) := memJointL2_mul hπ hX_n1 hW_n1
  change _ = jointInner π (fun x ξ ↦ ∑ k : Fin r, ∑ l : Fin r, X_n k x * S_n k l * W_n l ξ)
    (fun x ξ ↦ X_n1 i x * W_n1 j ξ)
  rw [jointInner_sum_left Finset.univ hπ
    (fun k _ ↦ memJointL2_finset_sum Finset.univ fun l _ ↦ hmem_kl k l) hij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [jointInner_sum_left Finset.univ hπ (fun l _ ↦ hmem_kl k l) hij]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have heq : (fun x ξ ↦ X_n k x * S_n k l * W_n l ξ) =
      S_n k l • fun x ξ ↦ X_n k x * W_n l ξ := by
    ext x ξ; simp [smul_eq_mul, mul_left_comm, mul_assoc]
  rw [heq, jointInner_smul_left, jointInner_mul_mul]; ring

end Papers.arxiv_2602_06808
