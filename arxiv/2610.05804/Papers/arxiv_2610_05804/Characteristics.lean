module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden,
"Multi-type branching diffusions with small mutation rates", arXiv:2610.05804,
https://arxiv.org/abs/2610.05804. Original paper copyright (c) 2026 Conrad J. Burden,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2610_05804.FellerOneAllele

import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Exact Multi-Type Backward Characteristics and Exact Laplace Transform Solution

This module formalizes the exact multi-type characteristic ODE system and
exact Laplace transform solution formula from Appendix A of Conrad J. Burden,
*Multi-type branching diffusions with small mutation rates* (`arXiv:2610.05804`), under standard
Lean axioms.

## Main declarations

* `nonnegBox`, `maxCoord`: coordinate box
  $\{ \psi \in \mathbb{R}^d \mid \forall i, 0 \le \psi_i \le R \}$ and coordinate supremum
  $\max_i \phi_i$ in `EuclideanSpace ℝ (Fin d)`.
* `charVectorField`: characteristic vector field
  $V_i(s, \psi) = \frac{1}{2} e^{-\alpha s} \psi_i^2 - \sum_{j} \gamma_{ij} \psi_j$ on
  `EuclideanSpace ℝ (Fin d)`.
* `IsBackwardCharCurve`: predicate characterizing solutions to the backward
  terminal-value ODE $\psi'(s) = V(s, \psi(s))$ on $[0, t]$ with $\psi(t) = \phi$ inside the
  nonnegative box $[0, M]^d$.
* `backwardCharCurve`, `backwardCharInit`,
  `backwardCharCurve_spec`, `isBackwardCharCurve_unique`,
  `backwardCharCurve_mem_box`, `backwardCharCurve_cocycle`,
  `backwardCharCurve_zero_gamma`, `backwardCharCurve_diag`:
  global existence, uniqueness, box-invariance ($0 \le \psi_i(s) \le \max_j \phi_j$), cocycle
  splitting, unperturbed ($\gamma = 0$) 1-allele collapse, and diagonal neutrality evaluation.
* `exactBranchingLT`, `eq_exactBranchingLT_of_laplaceDualOp`,
  `integral_exp_neg_eq_exactBranchingLT_of_forward`: exact Laplace transform formula
  $\zeta(t, \phi; \mathbf{x}(0)) = \exp(-\mathbf{x}(0) \cdot \psi(0; t, \phi))$ with
  zero-initial-value, unperturbed ($\gamma = 0$), and diagonal neutrality evaluations, plus the
  uniqueness bridge identifying the Laplace transform of any forward-equation solution with
  `exactBranchingLT`.

## Source correspondence

`Multitype_branching_paper_ArXiv.tex`:
* Appendix A (Eq. (25), lines 649–684) and Section 2.1 (Eq. (7),
  lines 219–222): all declarations above.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2610_05804

open ProbabilityTheory

section Characteristics

/-- Nonnegative coordinate box $\{ \psi \in \mathbb{R}^d \mid \forall i, 0 \le \psi_i \le R \}$
in `EuclideanSpace ℝ (Fin d)` used for global Lipschitz clamping of the Riccati-coupled
characteristic ODE. -/
def nonnegBox (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ψ | ∀ i : Fin d, 0 ≤ ψ i ∧ ψ i ≤ R}

/-- Membership characterization of `nonnegBox`. -/
@[simp, grind =] theorem mem_nonnegBox {d : ℕ} {R : ℝ} {ψ : EuclideanSpace ℝ (Fin d)} :
    ψ ∈ nonnegBox d R ↔ ∀ i : Fin d, 0 ≤ ψ i ∧ ψ i ≤ R := Iff.rfl

/-- Coordinate supremum $\max_i \phi_i$ on a vector in `EuclideanSpace ℝ (Fin d)` (0 when `d = 0`),
providing the sharp invariant upper bound for the backward characteristic box. -/
noncomputable def maxCoord {d : ℕ} (φ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.fold max 0 φ

/-- Definitional expansion of `maxCoord`. -/
theorem maxCoord_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d)) :
    maxCoord φ = Finset.univ.fold max 0 φ := by rfl

/-- Nonnegativity of `maxCoord`. -/
theorem maxCoord_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d)) : 0 ≤ maxCoord φ := by
  have hfold : ∀ (s : Finset (Fin d)), 0 ≤ s.fold max 0 φ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)
  exact hfold Finset.univ

/-- Every coordinate of `φ` is bounded above by `maxCoord φ`. -/
theorem coord_le_maxCoord {d : ℕ} (φ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    φ i ≤ maxCoord φ := by
  have hfold : ∀ (s : Finset (Fin d)), i ∈ s → φ i ≤ s.fold max 0 φ := fun s his ↦ by
    induction s using Finset.induction_on with
    | empty => simp at his
    | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp his with rfl | his'
        · exact le_max_left _ _
        · exact (ih his').trans (le_max_right _ _)
  exact hfold Finset.univ (Finset.mem_univ i)

/-- `maxCoord (WithLp.toLp 2 fun _ ↦ c) = c` for `0 ≤ c` when `0 < d`. -/
theorem maxCoord_const {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c) :
    maxCoord (WithLp.toLp 2 (fun _ : Fin d ↦ c)) = c := by
  let φ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ c
  have hle : maxCoord φ ≤ c := by
    have hfold : ∀ (s : Finset (Fin d)), s.fold max 0 φ ≤ c := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using hc
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact max_le le_rfl ih
    exact hfold Finset.univ
  exact le_antisymm hle (coord_le_maxCoord φ ⟨0, hd⟩)

/-- Right-hand side of the multi-type backward characteristic ODE:
`charVectorField α γ s ψ i = (1 / 2) * exp (-α * s) * (ψ i) ^ 2 - ∑ j, γ i j * ψ j`. -/
noncomputable def charVectorField {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (s : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (1 / 2 : ℝ) * Real.exp (-α * s) * (ψ i) ^ 2 - ∑ j, γ i j * ψ j

/-- Definitional expansion of `charVectorField`. -/
theorem charVectorField_def {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (s : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d)) :
    charVectorField α γ s ψ =
      WithLp.toLp 2 fun i ↦
        (1 / 2 : ℝ) * Real.exp (-α * s) * (ψ i) ^ 2 - ∑ j, γ i j * ψ j := by rfl

/-- Coordinatewise evaluation of `charVectorField`. -/
@[simp, grind =] theorem charVectorField_apply {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (ψ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    charVectorField α γ s ψ i =
      (1 / 2 : ℝ) * Real.exp (-α * s) * (ψ i) ^ 2 - ∑ j, γ i j * ψ j := by rfl

/-- Predicate stating that `ψ : ℝ → EuclideanSpace ℝ (Fin d)` is a solution on `[0, t]` to the
backward characteristic ODE (Eq. (25)) with terminal value `ψ t = φ` remaining in
`[0, M]^d`. -/
def IsBackwardCharCurve {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) (M : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn ψ (Set.Icc 0 t) ∧ ψ t = φ ∧
    (∀ s ∈ Set.Icc 0 t, ψ s ∈ nonnegBox d M) ∧
    (∀ s ∈ Set.Icc 0 t, HasDerivWithinAt ψ (charVectorField α γ s (ψ s)) (Set.Icc 0 t) s) ∧
    (∀ s ∈ Set.Ioo 0 t, HasDerivAt ψ (charVectorField α γ s (ψ s)) s)

/-- Logical characterization of `IsBackwardCharCurve`. -/
theorem isBackwardCharCurve_iff {d : ℕ} {α : ℝ} {γ : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {φ : EuclideanSpace ℝ (Fin d)} {M : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsBackwardCharCurve α γ t φ M ψ ↔
      ContinuousOn ψ (Set.Icc 0 t) ∧ ψ t = φ ∧
        (∀ s ∈ Set.Icc 0 t, ψ s ∈ nonnegBox d M) ∧
        (∀ s ∈ Set.Icc 0 t, HasDerivWithinAt ψ (charVectorField α γ s (ψ s)) (Set.Icc 0 t) s) ∧
        (∀ s ∈ Set.Ioo 0 t, HasDerivAt ψ (charVectorField α γ s (ψ s)) s) := Iff.rfl

private noncomputable def charClamp {d : ℕ} (M : ℝ) (ψ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ min (max (ψ i) 0) M

private lemma charClamp_apply {d : ℕ} (M : ℝ) (ψ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    charClamp M ψ i = min (max (ψ i) 0) M := rfl

private lemma charClamp_mem_nonnegBox {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (ψ : EuclideanSpace ℝ (Fin d)) : charClamp M ψ ∈ nonnegBox d M := fun i ↦ by
  rw [charClamp_apply]; exact ⟨le_min (le_max_right _ _) hM, min_le_right _ _⟩

private lemma charClamp_eq_self {d : ℕ} {M : ℝ} {ψ : EuclideanSpace ℝ (Fin d)}
    (hψ : ψ ∈ nonnegBox d M) : charClamp M ψ = ψ := by
  ext i; rw [charClamp_apply, max_eq_left (hψ i).1, min_eq_left (hψ i).2]

private lemma abs_charClamp_sub_le {d : ℕ} {M : ℝ}
    (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |charClamp M ψ₁ i - charClamp M ψ₂ i| ≤ |ψ₁ i - ψ₂ i| := by
  rw [charClamp_apply, charClamp_apply]
  have h1 : |min (max (ψ₁ i) 0) M - min (max (ψ₂ i) 0) M| ≤
      |max (ψ₁ i) 0 - max (ψ₂ i) 0| := by
    rcases le_total (max (ψ₁ i) 0) M with a1 | a1 <;>
      rcases le_total (max (ψ₂ i) 0) M with a2 | a2 <;>
      simp only [min_eq_left, min_eq_right, a1, a2]
    · exact le_rfl
    · rw [abs_of_nonpos (sub_nonpos.mpr (a1.trans a2)), abs_of_nonpos (sub_nonpos.mpr a1)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (a2.trans a1)), abs_of_nonneg (sub_nonneg.mpr a2)]
      linarith
    · rw [sub_self, abs_zero]; exact abs_nonneg _
  have h2 : |max (ψ₁ i) 0 - max (ψ₂ i) 0| ≤ |ψ₁ i - ψ₂ i| := by
    rcases le_total (ψ₁ i) 0 with a1 | a1 <;> rcases le_total (ψ₂ i) 0 with a2 | a2 <;>
      simp only [max_eq_left, max_eq_right, a1, a2]
    · rw [sub_self, abs_zero]; exact abs_nonneg _
    · rw [abs_of_nonpos (sub_nonpos.mpr a2), abs_of_nonpos (sub_nonpos.mpr (a1.trans a2))]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr a1), abs_of_nonneg (sub_nonneg.mpr (a2.trans a1))]
      linarith
    · exact le_rfl
  exact h1.trans h2

private lemma norm_charClamp_sub_le {d : ℕ} {M : ℝ}
    (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖charClamp M ψ₁ - charClamp M ψ₂‖ ≤ ‖ψ₁ - ψ₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply]
  exact sq_le_sq.2 (by simpa [Real.norm_eq_abs] using abs_charClamp_sub_le ψ₁ ψ₂ i)

private lemma norm_coord_le_euclidean {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
    have hs := Finset.single_le_sum (f := fun j : Fin d ↦ ‖x j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs, sq_abs] using hs
  exact le_of_sq_le_sq hsq (norm_nonneg x)

private lemma charVectorField_lipschitzOn_box {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ L : ℝ≥0, ∀ s ∈ Set.Icc 0 t, ∀ ψ₁ ∈ nonnegBox d M, ∀ ψ₂ ∈ nonnegBox d M,
      ‖charVectorField α γ s ψ₁ - charVectorField α γ s ψ₂‖ ≤ L * ‖ψ₁ - ψ₂‖ := by
  set Emax : ℝ := max 1 (Real.exp (-α * t))
  set Cγ : ℝ := ∑ i : Fin d, ∑ j : Fin d, |γ i j|
  set Lreal : ℝ := (d : ℝ) * (M * Emax + Cγ)
  have hLnn : 0 ≤ Lreal := by positivity
  let L : ℝ≥0 := ⟨Lreal, hLnn⟩
  refine ⟨L, fun s hs ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
  have hexp_le : Real.exp (-α * s) ≤ Emax := by
    by_cases hα : 0 ≤ α
    · exact le_trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hα) hs.1)) (le_max_left 1 _)
    · exact le_trans (Real.exp_le_exp.mpr (by nlinarith [hs.2, not_le.mp hα])) (le_max_right 1 _)
  have hcoord : ∀ i : Fin d,
      |charVectorField α γ s ψ₁ i - charVectorField α γ s ψ₂ i| ≤
        (M * Emax + Cγ) * ‖ψ₁ - ψ₂‖ := fun i ↦ by
    rw [charVectorField_apply, charVectorField_apply]
    have hquad : |(1 / 2 : ℝ) * Real.exp (-α * s) * ((ψ₁ i) ^ 2 - (ψ₂ i) ^ 2)| ≤
        M * Emax * ‖ψ₁ - ψ₂‖ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.exp_pos _),
        show (ψ₁ i) ^ 2 - (ψ₂ i) ^ 2 = (ψ₁ i + ψ₂ i) * (ψ₁ i - ψ₂ i) by ring, abs_mul]
      have hsum_le : |ψ₁ i + ψ₂ i| ≤ 2 * M := by
        rw [abs_of_nonneg (add_nonneg (hψ₁ i).1 (hψ₂ i).1)]; linarith [(hψ₁ i).2, (hψ₂ i).2]
      have hdiff_le : |ψ₁ i - ψ₂ i| ≤ ‖ψ₁ - ψ₂‖ := by
        simpa [PiLp.sub_apply] using norm_coord_le_euclidean (ψ₁ - ψ₂) i
      calc (1 / 2 : ℝ) * Real.exp (-α * s) * (|ψ₁ i + ψ₂ i| * |ψ₁ i - ψ₂ i|)
        _ ≤ (1 / 2 : ℝ) * Emax * (2 * M * ‖ψ₁ - ψ₂‖) := by gcongr
        _ = M * Emax * ‖ψ₁ - ψ₂‖ := by ring
    have hlin : |∑ j : Fin d, γ i j * (ψ₁ j - ψ₂ j)| ≤ Cγ * ‖ψ₁ - ψ₂‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : Fin d, |γ i j * (ψ₁ j - ψ₂ j)| ≤ |γ i j| * ‖ψ₁ - ψ₂‖ := fun j ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [PiLp.sub_apply] using norm_coord_le_euclidean (ψ₁ - ψ₂) j) (abs_nonneg _)
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun k ↦ ∑ j : Fin d, |γ k j|)
          (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
        (norm_nonneg _)
    have hdiff_eq : (1 / 2 : ℝ) * Real.exp (-α * s) * (ψ₁ i) ^ 2 - ∑ j, γ i j * ψ₁ j -
        ((1 / 2 : ℝ) * Real.exp (-α * s) * (ψ₂ i) ^ 2 - ∑ j, γ i j * ψ₂ j) =
        (1 / 2 : ℝ) * Real.exp (-α * s) * ((ψ₁ i) ^ 2 - (ψ₂ i) ^ 2) -
          ∑ j : Fin d, γ i j * (ψ₁ j - ψ₂ j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdiff_eq]; exact (abs_sub _ _).trans (by linarith)
  have hLcoe : ((L : ℝ≥0) : ℝ) = (d : ℝ) * (M * Emax + Cγ) := rfl
  have hsq_le : ‖charVectorField α γ s ψ₁ - charVectorField α γ s ψ₂‖ ^ 2 ≤
      ((d : ℝ) * (M * Emax + Cγ) * ‖ψ₁ - ψ₂‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : (∑ i : Fin d, ((charVectorField α γ s ψ₁ - charVectorField α γ s ψ₂) i) ^ 2) ≤
        (d : ℝ) * ((M * Emax + Cγ) * ‖ψ₁ - ψ₂‖) ^ 2 := by
      calc (∑ i : Fin d, ((charVectorField α γ s ψ₁ - charVectorField α γ s ψ₂) i) ^ 2)
        _ ≤ ∑ _i : Fin d, ((M * Emax + Cγ) * ‖ψ₁ - ψ₂‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              simp only [PiLp.sub_apply]
              exact sq_le_sq' (neg_le_of_abs_le (hcoord i))
                (le_trans (le_abs_self _) (hcoord i))
        _ = (d : ℝ) * ((M * Emax + Cγ) * ‖ψ₁ - ψ₂‖) ^ 2 := by simp
    refine hsum.trans ?_
    have hd1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      by_cases hd0 : d = 0
      · subst hd0; norm_num
      · have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
        nlinarith
    calc (d : ℝ) * ((M * Emax + Cγ) * ‖ψ₁ - ψ₂‖) ^ 2
      _ ≤ (d : ℝ) ^ 2 * ((M * Emax + Cγ) * ‖ψ₁ - ψ₂‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hd1 (sq_nonneg _)
      _ = ((d : ℝ) * (M * Emax + Cγ) * ‖ψ₁ - ψ₂‖) ^ 2 := by ring
  rw [hLcoe]
  exact le_of_sq_le_sq hsq_le (mul_nonneg hLnn (norm_nonneg _))

private lemma hasDerivAt_sq_min_zero_local (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
      continuous_abs.continuousAt.tendsto
    rw [abs_zero] at h0
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ (h0.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin hmin (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

private lemma hasDerivAt_sq_max_sub_local (M r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max (s - M) 0) ^ 2) (2 * max (r - M) 0) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (min (M - s) 0) ^ 2) (2 * min (M - r) 0 * (-1)) r :=
    (hasDerivAt_sq_min_zero_local (M - r)).comp r (by simpa using (hasDerivAt_id r).const_sub M)
  have hmin_eq : ∀ s : ℝ, min (M - s) 0 = -max (s - M) 0 := fun s ↦ by
    rcases le_total s M with h | h
    · rw [min_eq_right (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), neg_zero]
    · rw [min_eq_left (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  have heq_f : (fun s : ℝ ↦ (max (s - M) 0) ^ 2) = fun s ↦ (min (M - s) 0) ^ 2 :=
    funext fun s ↦ by rw [hmin_eq s, neg_sq]
  have heq_d : 2 * max (r - M) 0 = 2 * min (M - r) 0 * (-1) := by rw [hmin_eq r]; ring
  rw [heq_f, heq_d]; exact h1

/-- Uniqueness of backward characteristic curves inside any box `nonnegBox d M` on `[0, t]`. -/
theorem isBackwardCharCurve_unique {d : ℕ} {α : ℝ} {γ : Matrix (Fin d) (Fin d) ℝ}
    {t M : ℝ} (hM : 0 ≤ M) {φ : EuclideanSpace ℝ (Fin d)}
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsBackwardCharCurve α γ t φ M ψ₁) (h₂ : IsBackwardCharCurve α γ t φ M ψ₂) :
    Set.EqOn ψ₁ ψ₂ (Set.Icc 0 t) := by
  obtain ⟨L, hL⟩ := charVectorField_lipschitzOn_box α γ t hM
  intro s hs
  have hgr := ODE.norm_sol_sub_le_of_perturbed_right
    (v₁ := charVectorField α γ) (v₂ := charVectorField α γ)
    (s := fun _ ↦ nonnegBox d M) (L := L) (δ := 0)
    h₁.1 h₁.2.2.2.2 (fun r hr ↦ h₁.2.2.1 r (Ioo_subset_Icc_self hr))
    h₂.1 h₂.2.2.2.2 (fun r hr ↦ h₂.2.2.1 r (Ioo_subset_Icc_self hr))
    (fun r hr u hu w hw ↦ hL r (Ioo_subset_Icc_self hr) u hu w hw)
    (fun _ _ ↦ by simp) s hs
  rw [h₁.2.1, h₂.2.1, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Global existence of the backward characteristic ODE solution on `[0, t]` staying inside
`nonnegBox d (maxCoord φ)`. -/
theorem exists_isBackwardCharCurve {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) {φ : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, 0 ≤ φ i) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin d), IsBackwardCharCurve α γ t φ (maxCoord φ) ψ := by
  let M : ℝ := maxCoord φ
  have hM : 0 ≤ M := maxCoord_nonneg φ
  obtain ⟨L, hL⟩ := charVectorField_lipschitzOn_box α γ t hM
  let vRev : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun r z ↦
    -charVectorField α γ (t - r) (charClamp M z)
  have hmap_rev : Set.MapsTo (fun r : ℝ ↦ t - r) (Set.Icc 0 t) (Set.Icc 0 t) :=
    fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hvRev_cont : ∀ z, ContinuousOn (fun r ↦ vRev r z) (Set.Icc 0 t) := fun z ↦ by
    rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_continuousOn_iff]
    refine continuousOn_pi.2 fun i ↦ ?_
    change ContinuousOn (fun r ↦ -(charVectorField α γ (t - r) (charClamp M z) i)) (Set.Icc 0 t)
    simp only [charVectorField_apply]; fun_prop
  have hvRev_lip : ∀ r ∈ Set.Icc 0 t, LipschitzWith L (vRev r) := fun r hr ↦
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖-charVectorField α γ (t - r) (charClamp M z₁) -
          -charVectorField α γ (t - r) (charClamp M z₂)‖ ≤ (L : ℝ) * ‖z₁ - z₂‖
      rw [neg_sub_neg, norm_sub_rev (charVectorField α γ (t - r) (charClamp M z₂))]
      have h1 := hL (t - r) (hmap_rev hr) (charClamp M z₁) (charClamp_mem_nonnegBox hM z₁)
        (charClamp M z₂) (charClamp_mem_nonnegBox hM z₂)
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_charClamp_sub_le z₁ z₂) L.coe_nonneg)
  obtain ⟨q, hq_cont, hq_0, hq_dIcc, hq_dIoo, -, -⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz ht hvRev_cont hvRev_lip φ
  let E : ℝ → ℝ := fun r ↦ ∑ i : Fin d, ((min (q r i) 0) ^ 2 + (max (q r i - M) 0) ^ 2)
  have hE_cont : ContinuousOn E (Set.Icc 0 t) := by
    have hq_i : ∀ i : Fin d, ContinuousOn (fun r ↦ q r i) (Set.Icc 0 t) := fun i ↦
      (EuclideanSpace.proj i).continuous.comp_continuousOn hq_cont
    have hterm : ∀ i : Fin d,
        ContinuousOn (fun r ↦ (min (q r i) 0) ^ 2 + (max (q r i - M) 0) ^ 2) (Set.Icc 0 t) :=
      fun i ↦ by
        have hi := hq_i i
        fun_prop
    change ContinuousOn (fun r ↦ ∑ i : Fin d, ((min (q r i) 0) ^ 2 + (max (q r i - M) 0) ^ 2))
      (Set.Icc 0 t)
    fun_prop
  have hE_0 : E 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hq_0, min_eq_right (hφ i), max_eq_right (sub_nonpos.mpr (coord_le_maxCoord φ i))]
    norm_num
  have hE_deriv : ∀ r ∈ Set.Ioo 0 t, HasDerivAt E (∑ i : Fin d,
      (2 * min (q r i) 0 + 2 * max (q r i - M) 0) * (vRev r (q r) i)) r := fun r hr ↦ by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hqi : HasDerivAt (fun s ↦ q s i) (vRev r (q r) i) r := by
      change HasDerivAt ((EuclideanSpace.proj i) ∘ q) ((EuclideanSpace.proj i) (vRev r (q r))) r
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt r (hq_dIoo r hr)
    have h1 : HasDerivAt (fun s ↦ (min (q s i) 0) ^ 2)
        (2 * min (q r i) 0 * vRev r (q r) i) r :=
      (hasDerivAt_sq_min_zero_local (q r i)).comp (h := fun s ↦ q s i) r hqi
    have h2 : HasDerivAt (fun s ↦ (max (q s i - M) 0) ^ 2)
        (2 * max (q r i - M) 0 * vRev r (q r) i) r :=
      (hasDerivAt_sq_max_sub_local M (q r i)).comp (h := fun s ↦ q s i) r hqi
    convert h1.add h2 using 1; ring
  have hE_deriv_nonpos : ∀ r ∈ interior (Set.Icc 0 t),
      (∑ i : Fin d, (2 * min (q r i) 0 + 2 * max (q r i - M) 0) * (vRev r (q r) i)) ≤ 0 := by
    intro r hr
    rw [interior_Icc] at hr
    let y : EuclideanSpace ℝ (Fin d) := charClamp M (q r)
    have hbox_y : y ∈ nonnegBox d M := charClamp_mem_nonnegBox hM (q r)
    have hinward_min : ∀ i : Fin d, q r i < 0 → 2 * min (q r i) 0 * (vRev r (q r) i) ≤ 0 := by
      intro i hqi
      have hyi : y i = 0 := by
        change min (max (q r i) 0) M = 0
        rw [max_eq_right hqi.le, min_eq_left hM]
      have hv_nonneg : 0 ≤ vRev r (q r) i := by
        change 0 ≤ -charVectorField α γ (t - r) y i
        rw [charVectorField_apply, hyi]
        have hsum_nonneg : 0 ≤ ∑ j : Fin d, γ i j * y j := by
          have h1 : (∑ j : Fin d, γ i j * y j) =
              γ i i * y i + ∑ j ∈ Finset.univ.erase i, γ i j * y j :=
            (Finset.add_sum_erase _ (fun j ↦ γ i j * y j) (Finset.mem_univ i)).symm
          rw [h1, hyi, mul_zero, zero_add]
          exact Finset.sum_nonneg fun j hj ↦
            mul_nonneg (hγ.offDiag (Finset.ne_of_mem_erase hj).symm) (hbox_y j).1
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [min_eq_left hqi.le]) hv_nonneg
    have hinward_max : ∀ i : Fin d, M < q r i →
        2 * max (q r i - M) 0 * (vRev r (q r) i) ≤
          2 * max (q r i - M) 0 * (-(1 / 2 : ℝ) * Real.exp (-α * (t - r)) * M ^ 2) := by
      intro i hqi
      have hyi : y i = M := by
        change min (max (q r i) 0) M = M
        rw [max_eq_left (hM.trans hqi.le), min_eq_right (by linarith)]
      have hsum_nonpos : ∑ j : Fin d, γ i j * y j ≤ 0 := by
        have hrow : ∑ j : Fin d, γ i j * M = 0 := by
          rw [← Finset.sum_mul, hγ.row_sum i, zero_mul]
        have h1 : (∑ j : Fin d, γ i j * y j) =
            γ i i * M + ∑ j ∈ Finset.univ.erase i, γ i j * y j := by
          rw [← Finset.add_sum_erase _ (fun j ↦ γ i j * y j) (Finset.mem_univ i), hyi]
        have h2 : (∑ j : Fin d, γ i j * M) =
            γ i i * M + ∑ j ∈ Finset.univ.erase i, γ i j * M := by
          rw [← Finset.add_sum_erase _ (fun j ↦ γ i j * M) (Finset.mem_univ i)]
        have hdiff : ∑ j ∈ Finset.univ.erase i, γ i j * y j ≤
            ∑ j ∈ Finset.univ.erase i, γ i j * M := Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hbox_y j).2 (hγ.offDiag (Finset.ne_of_mem_erase hj).symm)
        linarith
      have hv_le : vRev r (q r) i ≤ -(1 / 2 : ℝ) * Real.exp (-α * (t - r)) * M ^ 2 := by
        change -charVectorField α γ (t - r) y i ≤ _
        rw [charVectorField_apply, hyi]; linarith
      exact mul_le_mul_of_nonneg_left hv_le (by linarith [le_max_right (q r i - M) 0])
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rcases lt_or_ge (q r i) 0 with h1 | h1
    · have h2 : q r i - M ≤ 0 := by linarith
      rw [max_eq_right h2, mul_zero, add_zero]; exact hinward_min i h1
    · rw [min_eq_right h1, mul_zero, zero_add]
      rcases lt_or_ge M (q r i) with h2 | h2
      · refine (hinward_max i h2).trans ?_
        have hpos_m : 0 ≤ 2 * max (q r i - M) 0 := by positivity
        have hneg : -(1 / 2 : ℝ) * Real.exp (-α * (t - r)) * M ^ 2 ≤ 0 := by
          have := Real.exp_pos (-α * (t - r)); nlinarith [sq_nonneg M]
        exact mul_nonpos_of_nonneg_of_nonpos hpos_m hneg
      · rw [max_eq_right (sub_nonpos.mpr h2), mul_zero, zero_mul]
  have hE_anti : AntitoneOn E (Set.Icc 0 t) := by
    by_cases ht0 : t = 0
    · subst ht0; intro a ha b hb _; rw [Set.Icc_self] at ha hb; rw [ha, hb]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hE_cont
        (fun r hr ↦ (hE_deriv r (interior_Icc (a := (0 : ℝ)) (b := t) ▸ hr)).hasDerivWithinAt)
        hE_deriv_nonpos
  have hq_box : ∀ r ∈ Set.Icc 0 t, q r ∈ nonnegBox d M := fun r hr ↦ by
    have hE_le : E r ≤ 0 := hE_0 ▸ hE_anti ⟨le_rfl, ht⟩ hr hr.1
    have hE_eq0 : E r = 0 := le_antisymm hE_le
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    intro i
    have hi0 : (min (q r i) 0) ^ 2 + (max (q r i - M) 0) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)).mp hE_eq0 i (Finset.mem_univ i)
    have hmin0 : min (q r i) 0 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (max (q r i - M) 0)]) (sq_nonneg _))
    have hmax0 : max (q r i - M) 0 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (min (q r i) 0)]) (sq_nonneg _))
    exact ⟨min_eq_right_iff.mp hmin0, by linarith [max_eq_right_iff.mp hmax0]⟩
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ q (t - s)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) :=
    hq_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_rev
  have hψ_t : ψ t = φ := by simp [ψ, hq_0]
  have hψ_box : ∀ s ∈ Set.Icc 0 t, ψ s ∈ nonnegBox d M := fun s hs ↦ hq_box (t - s) (hmap_rev hs)
  have hψ_dIcc : ∀ s ∈ Set.Icc 0 t,
      HasDerivWithinAt ψ (charVectorField α γ s (ψ s)) (Set.Icc 0 t) s := fun s hs ↦ by
    have hsub_d : HasDerivWithinAt (fun r : ℝ ↦ t - r) (-1 : ℝ) (Set.Icc 0 t) s :=
      (by simpa only [zero_sub] using (hasDerivAt_id' s).const_sub t :
        HasDerivAt (fun r : ℝ ↦ t - r) (-1 : ℝ) s).hasDerivWithinAt
    have hcomp := (hq_dIcc (t - s) (hmap_rev hs)).scomp s hsub_d hmap_rev
    have hclamp : charClamp M (q (t - s)) = q (t - s) := charClamp_eq_self (hψ_box s hs)
    simpa only [Function.comp_def, ψ, vRev, sub_sub_cancel, hclamp, neg_one_smul, neg_neg] using
      hcomp
  have hψ_dIoo : ∀ s ∈ Set.Ioo 0 t, HasDerivAt ψ (charVectorField α γ s (ψ s)) s := fun s hs ↦
    (hψ_dIcc s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact ⟨ψ, hψ_cont, hψ_t, hψ_box, hψ_dIcc, hψ_dIoo⟩

/-- Canonical backward characteristic curve $\psi(\cdot; t, \phi)$ on `[0, t]` starting backward
from terminal data `φ` at time `t`. Defaults to `0` if `t < 0` or `φ` has a
negative coordinate. -/
noncomputable def backwardCharCurve {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : ℝ → EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.propDecidable
  if h : (0 ≤ t ∧ ∀ i, 0 ≤ φ i) ∧ γ.IsMarkovGenerator then
    (exists_isBackwardCharCurve α h.2 h.1.1 h.1.2).choose
  else fun _ ↦ 0

/-- Initial value $\psi(0; t, \phi)$ of the backward characteristic curve at `s = 0`. -/
noncomputable def backwardCharInit {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  backwardCharCurve α γ t φ 0

/-- Definitional expansion of `backwardCharInit`. -/
theorem backwardCharInit_def {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) :
    backwardCharInit α γ t φ = backwardCharCurve α γ t φ 0 := by rfl

/-- Specification theorem for `backwardCharCurve`: for any Markov generator `γ`,
`0 ≤ t`, and nonnegative `φ`, `backwardCharCurve α γ t φ` satisfies
`IsBackwardCharCurve α γ t φ (maxCoord φ)`. -/
theorem backwardCharCurve_spec {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) {φ : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, 0 ≤ φ i) :
    IsBackwardCharCurve α γ t φ (maxCoord φ) (backwardCharCurve α γ t φ) := by
  classical
  have hcond : (0 ≤ t ∧ ∀ i, 0 ≤ φ i) ∧ γ.IsMarkovGenerator := ⟨⟨ht, hφ⟩, hγ⟩
  have hdef : backwardCharCurve α γ t φ =
      (exists_isBackwardCharCurve α hγ ht hφ).choose := by
    rw [backwardCharCurve]; exact dite_eq_left_of_eq_true (eq_true hcond)
  rw [hdef]
  exact (exists_isBackwardCharCurve α hγ ht hφ).choose_spec

/-- Uniqueness characterization of `backwardCharCurve`: any solution
`IsBackwardCharCurve α γ t φ M ψ` with `0 ≤ M` agrees with `backwardCharCurve α γ t φ` on
`[0, t]`. -/
theorem backwardCharCurve_unique {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) {ψ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsBackwardCharCurve α γ t φ M ψ) :
    Set.EqOn ψ (backwardCharCurve α γ t φ) (Set.Icc 0 t) := by
  let M' : ℝ := max M (maxCoord φ)
  have hM' : 0 ≤ M' := le_trans hM (le_max_left _ _)
  have h1 : IsBackwardCharCurve α γ t φ M' ψ :=
    ⟨hψ.1, hψ.2.1, fun s hs i ↦ ⟨(hψ.2.2.1 s hs i).1, (hψ.2.2.1 s hs i).2.trans (le_max_left _ _)⟩,
      hψ.2.2.2⟩
  have hspec := backwardCharCurve_spec α hγ ht hφ
  have h2 : IsBackwardCharCurve α γ t φ M' (backwardCharCurve α γ t φ) :=
    ⟨hspec.1, hspec.2.1,
      fun s hs i ↦ ⟨(hspec.2.2.1 s hs i).1, (hspec.2.2.1 s hs i).2.trans (le_max_right _ _)⟩,
      hspec.2.2.2⟩
  exact isBackwardCharCurve_unique hM' h1 h2

/-- Box invariance of `backwardCharCurve`:
`0 ≤ backwardCharCurve α γ t φ s i ≤ maxCoord φ` for all `s ∈ [0, t]` and `i`. -/
theorem backwardCharCurve_mem_box {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) {φ : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, 0 ≤ φ i) {s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    backwardCharCurve α γ t φ s ∈ nonnegBox d (maxCoord φ) :=
  (backwardCharCurve_spec α hγ ht hφ).2.2.1 s hs

/-- Terminal value of `backwardCharCurve`: `backwardCharCurve α γ t φ t = φ`. -/
theorem backwardCharCurve_terminal {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) {φ : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, 0 ≤ φ i) :
    backwardCharCurve α γ t φ t = φ :=
  (backwardCharCurve_spec α hγ ht hφ).2.1

/-- Nonnegativity of `backwardCharInit`. -/
theorem backwardCharInit_nonneg {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) {φ : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, 0 ≤ φ i) (i : Fin d) :
    0 ≤ backwardCharInit α γ t φ i :=
  (backwardCharCurve_mem_box α hγ ht hφ ⟨le_rfl, ht⟩ i).1

/-- Box upper bound for `backwardCharInit`. -/
theorem backwardCharInit_le_maxCoord {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) {φ : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, 0 ≤ φ i) (i : Fin d) :
    backwardCharInit α γ t φ i ≤ maxCoord φ :=
  (backwardCharCurve_mem_box α hγ ht hφ ⟨le_rfl, ht⟩ i).2

/-- Flow cocycle / semigroup splitting: for `0 ≤ s ≤ t`, restricting
`backwardCharCurve α γ t φ` to `[0, s]` equals
`backwardCharCurve α γ s (backwardCharCurve α γ t φ s)`. -/
theorem backwardCharCurve_cocycle {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) :
    Set.EqOn (backwardCharCurve α γ t φ)
      (backwardCharCurve α γ s (backwardCharCurve α γ t φ s)) (Set.Icc 0 s) := by
  have ht : 0 ≤ t := hs.trans hst
  have hspec := backwardCharCurve_spec α hγ ht hφ
  have hsub : Set.Icc 0 s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hst
  have h_mid : ∀ i, 0 ≤ backwardCharCurve α γ t φ s i :=
    fun i ↦ (hspec.2.2.1 s ⟨hs, hst⟩ i).1
  have hrest : IsBackwardCharCurve α γ s (backwardCharCurve α γ t φ s) (maxCoord φ)
      (backwardCharCurve α γ t φ) := by
    refine ⟨hspec.1.mono hsub, rfl, fun r hr ↦ hspec.2.2.1 r (hsub hr),
      fun r hr ↦ (hspec.2.2.2.1 r (hsub hr)).mono hsub,
      fun r hr ↦ hspec.2.2.2.2 r ⟨hr.1, hr.2.trans_le hst⟩⟩
  exact backwardCharCurve_unique α hγ hs (maxCoord_nonneg φ) h_mid hrest

private lemma hasDerivWithinAt_Icc_of_continuousOn_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt f (f' x) (Set.Icc a b) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hct := (hf'_cont x hx).tendsto
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp (hct (Metric.ball_mem_nhds (f' x) hε))
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Metric.ball x δ ∩ (Set.Icc a b \ {x}),
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)) self_mem_nhdsWithin, ?_⟩
  intro y hy
  have hy_mem : y ∈ Set.Icc a b := hy.2.1
  have hy_ne : y ≠ x := hy.2.2
  rcases lt_or_gt_of_ne hy_ne with hlt | hgt
  · have hsub : Set.Icc y x ⊆ Set.Icc a b := Set.Icc_subset_Icc hy_mem.1 hx.2
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt (hf_cont.mono hsub)
      (fun z hz ↦ hf_deriv z ⟨hy_mem.1.trans_lt hz.1, hz.2.trans_le hx.2⟩)
    have hc_Icc : c ∈ Set.Icc a b := hsub (Ioo_subset_Icc_self hc_mem)
    have hc_dist : c ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hc_mem.2)]
      have hy_dist : x - y < δ := by
        have := hy.1
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at this
        linarith
      linarith [hc_mem.1]
    have hsl : slope f x y = f' c := by
      rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub, hc_eq]
    rw [hsl]
    exact hδ_ball ⟨hc_dist, hc_Icc⟩
  · have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy_mem.2
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hgt (hf_cont.mono hsub)
      (fun z hz ↦ hf_deriv z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy_mem.2⟩)
    have hc_Icc : c ∈ Set.Icc a b := hsub (Ioo_subset_Icc_self hc_mem)
    have hc_dist : c ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
      have hy_dist : y - x < δ := by
        have := hy.1
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at this
        linarith
      linarith [hc_mem.2]
    have hsl : slope f x y = f' c := by rw [slope_def_field, hc_eq]
    rw [hsl]
    exact hδ_ball ⟨hc_dist, hc_Icc⟩

/-- Unperturbed ($\gamma = 0$) collapse to the exact 1-allele Feller characteristic curve
(Eq. (8), line 239): when `γ = 0`, `0 < t`, and `0 ≤ φ`,
`backwardCharCurve α 0 t φ s i = φ i / (1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹))`
for `s ∈ (0, t]`, and `backwardCharInit α 0 t φ i = φ i / (1 + φ i / fellerMu α t)`. -/
theorem backwardCharCurve_zero_gamma {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) :
    (∀ s ∈ Set.Ioc 0 t, ∀ i : Fin d,
      backwardCharCurve α 0 t φ s i =
        φ i / (1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹))) ∧
      ∀ i : Fin d, backwardCharInit α 0 t φ i = φ i / (1 + φ i / fellerMu α t) := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ WithLp.toLp 2 fun i ↦
    if s = 0 then φ i / (1 + φ i / fellerMu α t)
    else φ i / (1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹))
  have hcurve : ∀ i : Fin d,
      (∀ s ∈ Set.Ioc 0 t,
        1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹) ≠ 0 ∧
        HasDerivAt (fun s ↦ φ i / (1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹)))
          ((1 / 2 : ℝ) * Real.exp (-α * s) *
            (φ i / (1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹))) ^ 2) s) ∧
        φ i / (1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α t)⁻¹)) = φ i ∧
        Tendsto (fun s ↦ φ i / (1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹)))
          (𝓝[>] 0) (𝓝 (φ i / (1 + φ i / fellerMu α t))) :=
    fun i ↦ hasDerivAt_charOneAllele α ht (hφ i)
  have hψ_cont_i : ∀ i : Fin d, ContinuousOn (fun s ↦ ψ s i) (Set.Icc 0 t) := fun i ↦ by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have hlim : Tendsto (fun r ↦ ψ r i) (𝓝[>] 0) (𝓝 (ψ 0 i)) := by
        have heq : (fun r ↦ ψ r i) =ᶠ[𝓝[>] (0 : ℝ)]
            fun r ↦ φ i / (1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α r)⁻¹)) :=
          eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by simp [ψ, hr.ne']
        have h_lim := (hcurve i).2.2.congr' heq.symm
        simpa [ψ] using h_lim
      rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE ht, ← nhdsGT_sup_nhdsWithin_singleton]
      refine tendsto_sup.2 ⟨hlim, ?_⟩
      exact tendsto_pure_nhds (fun r ↦ ψ r i) 0 |>.mono_left
        (le_of_eq (nhdsWithin_singleton (0 : ℝ)))
    · have hd := ((hcurve i).1 s ⟨hs0, hs.2⟩).2
      have h_ev : (fun r ↦ ψ r i) =ᶠ[𝓝 s]
          fun r ↦ φ i / (1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α r)⁻¹)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hs0) fun r (hr : 0 < r) ↦ by simp [ψ, hr.ne']
      exact (hd.congr_of_eventuallyEq h_ev).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) := by
    rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_continuousOn_iff]
    exact continuousOn_pi.2 hψ_cont_i
  have hψ_t : ψ t = φ := by
    ext i; change (if t = 0 then _ else _) = φ i
    simp [ht.ne']
  have hψ_dIoo : ∀ s ∈ Set.Ioo 0 t, HasDerivAt ψ (charVectorField α 0 s (ψ s)) s := fun s hs ↦ by
    have hcoord : ∀ i : Fin d,
        HasDerivAt (fun r ↦ ψ r i) (charVectorField α 0 s (ψ s) i) s := fun i ↦ by
      have h_ev : (fun r ↦ ψ r i) =ᶠ[𝓝 s]
          fun r ↦ φ i / (1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α r)⁻¹)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hs.1) fun r (hr : 0 < r) ↦ by simp [ψ, hr.ne']
      have hd := (((hcurve i).1 s (Ioo_subset_Ioc_self hs)).2).congr_of_eventuallyEq h_ev
      convert hd using 1
      simp [ψ, hs.1.ne', charVectorField_apply]
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.2 hcoord)
  have hψ_dIcc : ∀ s ∈ Set.Icc 0 t,
      HasDerivWithinAt ψ (charVectorField α 0 s (ψ s)) (Set.Icc 0 t) s := fun s hs ↦ by
    have hcoord : ∀ i : Fin d,
        HasDerivWithinAt (fun r ↦ ψ r i) (charVectorField α 0 s (ψ s) i) (Set.Icc 0 t) s := by
      intro i
      refine hasDerivWithinAt_Icc_of_continuousOn_of_hasDerivAt
        (f' := fun r ↦ charVectorField α 0 r (ψ r) i) (hψ_cont_i i) ?_ (fun r hr ↦ ?_) s hs
      · have hci := hψ_cont_i i
        have heq_f : (fun r ↦ (charVectorField α 0 r (ψ r)) i) =
            fun r ↦ (1 / 2 : ℝ) * Real.exp (-α * r) * (ψ r i) ^ 2 := funext fun r ↦ by
          simp [charVectorField_apply]
        rw [heq_f]; fun_prop
      · have hd := hψ_dIoo r hr
        change HasDerivAt ((EuclideanSpace.proj i) ∘ ψ)
          ((EuclideanSpace.proj i) (charVectorField α 0 r (ψ r))) r
        exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt r hd
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt s
      (hasDerivWithinAt_pi.2 hcoord)
  have hψ_box : ∀ s ∈ Set.Icc 0 t, ψ s ∈ nonnegBox d (maxCoord φ) := fun s hs i ↦ by
    have hμt : 0 < fellerMu α t := fellerMu_pos α ht
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have hden : 1 ≤ 1 + φ i / fellerMu α t := by linarith [div_nonneg (hφ i) hμt.le]
      have hpos : 0 < 1 + φ i / fellerMu α t := by linarith
      simp only [ψ, ite_true]
      exact ⟨div_nonneg (hφ i) hpos.le,
        (div_le_self (hφ i) hden).trans (coord_le_maxCoord φ i)⟩
    · have hμ_inv : (fellerMu α s)⁻¹ ≤ (fellerMu α t)⁻¹ := by
        have hcont : ContinuousOn (fun r ↦ (fellerMu α r)⁻¹) (Set.Icc s t) := fun r hr ↦
          (hasDerivAt_fellerMu_inv α (hs0.trans_le hr.1)).continuousAt.continuousWithinAt
        have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t) hcont
          (fun r hr ↦ (hasDerivAt_fellerMu_inv α
            (hs0.trans_le (interior_Icc (a := s) (b := t) ▸ hr).1.le)).hasDerivWithinAt)
          (fun r _ ↦ mul_nonneg (by norm_num) (Real.exp_pos _).le)
        exact hmono ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
      have hden : 1 ≤ 1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹) := by
        linarith [mul_nonneg (hφ i) (sub_nonneg.mpr hμ_inv)]
      have hpos : 0 < 1 + φ i * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹) := by linarith
      simp only [ψ, hs0.ne', ite_false]
      exact ⟨div_nonneg (hφ i) hpos.le,
        (div_le_self (hφ i) hden).trans (coord_le_maxCoord φ i)⟩
  have huniq : Set.EqOn ψ (backwardCharCurve α 0 t φ) (Set.Icc 0 t) :=
    backwardCharCurve_unique α Matrix.isMarkovGenerator_zero ht.le (maxCoord_nonneg φ) hφ
      ⟨hψ_cont, hψ_t, hψ_box, hψ_dIcc, hψ_dIoo⟩
  refine ⟨fun s hs i ↦ ?_, fun i ↦ ?_⟩
  · have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (huniq (Ioc_subset_Icc_self hs))
    simpa [ψ, hs.1.ne'] using h.symm
  · have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (huniq ⟨le_rfl, ht.le⟩)
    simpa [backwardCharInit_def, ψ] using h.symm

/-- Diagonal neutrality theorem: when `φ` is constant across alleles
(`φ = WithLp.toLp 2 fun _ ↦ c` with `0 ≤ c`), for ANY Markov generator `γ` (regardless of
mutation rates), the backward characteristic curve stays on the diagonal and equals the 1-allele
Feller characteristic curve. -/
theorem backwardCharCurve_diag {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    let φ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ c
    (∀ s ∈ Set.Ioc 0 t, ∀ i : Fin d,
      backwardCharCurve α γ t φ s i =
        c / (1 + c * ((fellerMu α t)⁻¹ - (fellerMu α s)⁻¹))) ∧
      ∀ i : Fin d, backwardCharInit α γ t φ i = c / (1 + c / fellerMu α t) := by
  intro φ
  have hφ : ∀ i, 0 ≤ φ i := fun _ ↦ hc
  have h0 := backwardCharCurve_zero_gamma α (d := d) ht hφ
  have hspec0 := backwardCharCurve_spec α Matrix.isMarkovGenerator_zero ht.le hφ
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) := backwardCharCurve α 0 t φ
  have hconst_diag : ∀ s ∈ Set.Icc 0 t, ∀ i j : Fin d, ψ s i = ψ s j := by
    intro s hs i j
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp only [ψ, ← backwardCharInit_def, h0.2]; rfl
    · simp only [ψ, h0.1 s ⟨hs0, hs.2⟩]; rfl
  have hfield_eq : ∀ s ∈ Set.Icc 0 t,
      charVectorField α γ s (ψ s) = charVectorField α 0 s (ψ s) := by
    intro s hs; ext i
    simp only [charVectorField_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    have hsum0 : (∑ j : Fin d, γ i j * ψ s j) = 0 := by
      have hsame : (∑ j : Fin d, γ i j * ψ s j) = ∑ j : Fin d, γ i j * ψ s i :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hconst_diag s hs j i]
      rw [hsame, ← Finset.sum_mul, hγ.row_sum i, zero_mul]
    rw [hsum0, sub_zero]
  have h_isSol : IsBackwardCharCurve α γ t φ (maxCoord φ) ψ :=
    ⟨hspec0.1, hspec0.2.1, hspec0.2.2.1,
      fun s hs ↦ (hfield_eq s hs) ▸ hspec0.2.2.2.1 s hs,
      fun s hs ↦ (hfield_eq s (Ioo_subset_Icc_self hs)) ▸ hspec0.2.2.2.2 s hs⟩
  have huniq : Set.EqOn ψ (backwardCharCurve α γ t φ) (Set.Icc 0 t) :=
    backwardCharCurve_unique α hγ ht.le (maxCoord_nonneg φ) hφ h_isSol
  refine ⟨fun s hs i ↦ ?_, fun i ↦ ?_⟩
  · have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (huniq (Ioc_subset_Icc_self hs))
    simpa [ψ, h0.1 s hs] using h.symm
  · have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (huniq ⟨le_rfl, ht.le⟩)
    change backwardCharCurve α 0 t φ 0 i = backwardCharCurve α γ t φ 0 i at h
    rw [backwardCharInit_def, ← h, ← backwardCharInit_def, h0.2 i]

/-- Exact Laplace transform solution formula $\zeta(t, \phi; \mathbf{x}(0)) =
\exp(-\mathbf{x}(0) \cdot \psi(0; t, \phi))$. -/
noncomputable def exactBranchingLT {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (φ x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-∑ i : Fin d, x₀ i * backwardCharInit α γ t φ i)

/-- Definitional expansion of `exactBranchingLT`. -/
theorem exactBranchingLT_def {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (φ x₀ : EuclideanSpace ℝ (Fin d)) :
    exactBranchingLT α γ t φ x₀ =
      Real.exp (-∑ i : Fin d, x₀ i * backwardCharInit α γ t φ i) := by rfl

/-- At `t = 0`, `exactBranchingLT α γ 0 φ x₀ = exp (-∑ i, x₀ i * φ i)` (the initial condition
Eq. (14)). -/
theorem exactBranchingLT_zero {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    exactBranchingLT α γ 0 φ x₀ = Real.exp (-∑ i : Fin d, x₀ i * φ i) := by
  rw [exactBranchingLT_def, backwardCharInit_def, backwardCharCurve_terminal α hγ le_rfl hφ]

/-- Exact range bound: when `0 ≤ x₀ i` and `0 ≤ φ i`, `0 < exactBranchingLT α γ t φ x₀ ≤ 1`. -/
theorem exactBranchingLT_pos_le_one {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) {φ x₀ : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, 0 ≤ φ i) (hx₀ : ∀ i, 0 ≤ x₀ i) :
    0 < exactBranchingLT α γ t φ x₀ ∧ exactBranchingLT α γ t φ x₀ ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hx₀ i) (backwardCharInit_nonneg α hγ ht hφ i)

/-- Unperturbed ($\gamma = 0$) exact LT factorization into a product of `zetaOneAllele` factors. -/
theorem exactBranchingLT_zero_gamma {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) (x₀ : EuclideanSpace ℝ (Fin d)) :
    exactBranchingLT α 0 t φ x₀ = ∏ i : Fin d, zetaOneAllele α (x₀ i) t (φ i) := by
  rw [exactBranchingLT_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(backwardCharCurve_zero_gamma α ht hφ).2 i, zetaOneAllele_def]
  congr 1; ring

/-- Total-population diagonal neutrality reduction for `exactBranchingLT`: when `φ` takes the
constant value `c ≥ 0` across all alleles, for any Markov generator `γ` and `0 < t`,
`exactBranchingLT α γ t (WithLp.toLp 2 fun _ ↦ c) x₀ = zetaOneAllele α (∑ i, x₀ i) t c`. -/
theorem exactBranchingLT_diag {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    exactBranchingLT α γ t (WithLp.toLp 2 fun _ ↦ c) x₀ =
      zetaOneAllele α (∑ i : Fin d, x₀ i) t c := by
  rw [exactBranchingLT_def, zetaOneAllele_def]
  have hdiag := (backwardCharCurve_diag α hγ ht hc).2
  have hsum : (∑ i : Fin d, x₀ i * backwardCharInit α γ t (WithLp.toLp 2 fun _ ↦ c) i) =
      (∑ i : Fin d, x₀ i) * (c / (1 + c / fellerMu α t)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiag i]
  rw [hsum]; congr 1; ring

/-- Uniqueness bridge from the Laplace-transformed forward Kolmogorov PDE
$\partial_t \zeta = \mathcal{L}_{\text{dual}}\,\zeta$ (Eq. (7)) to `exactBranchingLT`:
if `ζ : ℝ → (Fin d → ℝ) → ℝ` is continuous along `s ↦ (s, backwardCharCurve α γ t φ s)`,
jointly Fréchet-differentiable at `(s, backwardCharCurve α γ t φ s)` on `(0, t)` with time
derivative `laplaceDualOp α s γ (ζ s) (fun i ↦ backwardCharCurve α γ t φ s i)`, and matches the
initial value `exp (-∑ i, x₀ i * backwardCharInit α γ t φ i)` at `s = 0`, then
`ζ t (fun i ↦ φ i) = exactBranchingLT α γ t φ x₀`. -/
theorem eq_exactBranchingLT_of_laplaceDualOp {d : ℕ} (α : ℝ) {γ : Matrix (Fin d) (Fin d) ℝ}
    (hγ : γ.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) {φ x₀ : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, 0 ≤ φ i) (ζ : ℝ → (Fin d → ℝ) → ℝ)
    (hcont : ContinuousOn (fun s ↦ ζ s (fun i ↦ backwardCharCurve α γ t φ s i)) (Set.Icc 0 t))
    (hderiv : ∀ s ∈ Set.Ioo 0 t,
      let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α γ t φ s i
      ∃ D : ℝ × (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (Function.uncurry ζ) D (s, ψs) ∧
        D (1, 0) = laplaceDualOp α s γ (ζ s) ψs)
    (hinit : ζ 0 (fun i ↦ backwardCharInit α γ t φ i) =
      Real.exp (-∑ i : Fin d, x₀ i * backwardCharInit α γ t φ i)) :
    ζ t (fun i ↦ φ i) = exactBranchingLT α γ t φ x₀ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hterm := backwardCharCurve_terminal α hγ le_rfl hφ
    have hinit0 : backwardCharInit α γ 0 φ = φ := by rw [backwardCharInit_def, hterm]
    rw [hinit0] at hinit
    rw [hinit, exactBranchingLT_zero α hγ hφ x₀]
  · set g : ℝ → ℝ := fun s ↦ ζ s (fun i ↦ backwardCharCurve α γ t φ s i)
    have hg_zero : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦ by
      let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α γ t φ s i
      obtain ⟨D, hD, hD1⟩ := hderiv s hs
      have hψ_deriv : HasDerivAt (fun r ↦ (fun i ↦ backwardCharCurve α γ t φ r i))
          (fun i ↦ charVectorField α γ s (backwardCharCurve α γ t φ s) i) s := by
        have hb := (backwardCharCurve_spec α hγ ht hφ).2.2.2.2 s hs
        exact (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
          s hb
      have hpair : HasDerivAt (fun r ↦ (r, fun i ↦ backwardCharCurve α γ t φ r i))
          ((1 : ℝ), fun i ↦ charVectorField α γ s (backwardCharCurve α γ t φ s) i) s :=
        (hasDerivAt_id s).prodMk hψ_deriv
      have hg_s :
          HasDerivAt g (D (1, fun i ↦ charVectorField α γ s (backwardCharCurve α γ t φ s) i))
            s := by
        change HasDerivAt
          (Function.uncurry ζ ∘ fun r ↦ (r, fun i ↦ backwardCharCurve α γ t φ r i)) _ s
        exact hD.comp_hasDerivAt s hpair
      have hpart : ∀ j : Fin d, coordPartial j (ζ s) ψs = D (0, Pi.single j 1) := fun j ↦ by
        have hline : HasDerivAt (fun u : ℝ ↦ (s, Function.update ψs j u)) (0, Pi.single j 1)
            (ψs j) := by
          have heq : (fun u : ℝ ↦ (s, Function.update ψs j u)) =
              fun u ↦ (s, ψs) + (u - ψs j) • ((0 : ℝ), Pi.single j (1 : ℝ)) := by
            ext u
            · simp
            · rename_i i
              simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Function.update_apply, Pi.single_apply]
              split_ifs with hij
              · subst hij; ring
              · simp
          rw [heq]
          have hsub : HasDerivAt (fun u : ℝ ↦ u - ψs j) 1 (ψs j) :=
            (hasDerivAt_id (ψs j)).sub_const _
          have hadd := (hasDerivAt_const (ψs j) (s, ψs)).add
            (hsub.smul_const ((0 : ℝ), Pi.single j (1 : ℝ)))
          exact hadd.congr_deriv (by ext <;> simp)
        have hD' : HasFDerivAt (Function.uncurry ζ) D (s, Function.update ψs j (ψs j)) := by
          simpa [Function.update_eq_self] using hD
        have hcomp : HasDerivAt (fun u ↦ ζ s (Function.update ψs j u)) (D (0, Pi.single j 1))
            (ψs j) := by
          change HasDerivAt (Function.uncurry ζ ∘ fun u ↦ (s, Function.update ψs j u)) _ _
          exact hD'.comp_hasDerivAt (ψs j) hline
        rw [coordPartial_eq_deriv_update, hcomp.deriv]
      let v : Fin d → ℝ := fun i ↦ charVectorField α γ s (backwardCharCurve α γ t φ s) i
      have hv_decomp : ((1 : ℝ), v) = (1, 0) + ∑ j : Fin d, v j • ((0 : ℝ), Pi.single j 1) := by
        ext
        · simp [Prod.fst_sum]
        · rename_i i
          simp [Prod.snd_sum, Pi.single_apply]
      have hD_zero : D (1, v) = 0 := by
        rw [hv_decomp, map_add, map_sum]
        simp_rw [map_smul, smul_eq_mul, hD1, ← hpart, laplaceDualOp_apply]
        have hv_term : ∀ j : Fin d, v j * coordPartial j (ζ s) ψs =
            (1 / 2 : ℝ) * Real.exp (-α * s) * (ψs j) ^ 2 * coordPartial j (ζ s) ψs -
              ∑ i : Fin d, γ j i * ψs i * coordPartial j (ζ s) ψs := fun j ↦ by
          have hvj : v j =
              (1 / 2 : ℝ) * Real.exp (-α * s) * (ψs j) ^ 2 - ∑ i : Fin d, γ j i * ψs i := rfl
          rw [hvj, sub_mul, Finset.sum_mul]
        have hsum_v : (∑ j : Fin d, v j * coordPartial j (ζ s) ψs) =
            (1 / 2 : ℝ) * Real.exp (-α * s) *
                (∑ j : Fin d, (ψs j) ^ 2 * coordPartial j (ζ s) ψs) -
              ∑ i : Fin d, ∑ j : Fin d, γ j i * ψs i * coordPartial j (ζ s) ψs := by
          simp_rw [hv_term, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          · exact Finset.sum_comm
        rw [hsum_v]
        ring
      have hg_zero_s : HasDerivAt g 0 s := by
        rw [show (fun i ↦ charVectorField α γ s (backwardCharCurve α γ t φ s) i) = v from rfl,
          hD_zero] at hg_s
        exact hg_s
      exact hg_zero_s
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) ht_pos hcont hg_zero
    have hgt : g t = g 0 := by
      have ht0 : t - 0 ≠ 0 := sub_ne_zero.mpr ht_pos.ne'
      have := (div_eq_zero_iff.mp hslope.symm).resolve_right ht0
      linarith
    have hterm := backwardCharCurve_terminal α hγ ht hφ
    have hg_t : g t = ζ t (fun i ↦ φ i) := by dsimp only [g]; rw [hterm]
    have hg_0 : g 0 = exactBranchingLT α γ t φ x₀ := by
      dsimp only [g]; rw [← backwardCharInit_def, hinit, exactBranchingLT_def]
    rw [← hg_t, hgt, hg_0]

/-- Forward-equation measure bridge: any measure-valued solution `ν : ℝ → Measure (Fin d → ℝ)`
starting at `ν 0 = Measure.dirac (fun i ↦ x₀ i)` whose Laplace transform satisfies the forward
Kolmogorov equation (`hasDerivAt_laplaceTransform_of_forward`) and is jointly
Fréchet-differentiable along the backward characteristic curve `backwardCharCurve α γ t φ` has
exact Laplace transform `exactBranchingLT α γ t φ x₀`. -/
theorem integral_exp_neg_eq_exactBranchingLT_of_forward {d : ℕ} (α : ℝ)
    {γ : Matrix (Fin d) (Fin d) ℝ} (hγ : γ.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t)
    {φ x₀ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) (ν : ℝ → Measure (Fin d → ℝ))
    (hν_zero : ν 0 = Measure.dirac (fun i ↦ x₀ i))
    (hcont : ContinuousOn
      (fun s ↦ ∫ z, Real.exp (-dotProduct (fun i ↦ backwardCharCurve α γ t φ s i) z) ∂(ν s))
      (Set.Icc 0 t))
    (hfderiv : ∀ s ∈ Set.Ioo 0 t,
      ∃ D : ℝ × (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt
          (Function.uncurry fun r (psi : Fin d → ℝ) ↦
            ∫ z, Real.exp (-dotProduct psi z) ∂(ν r))
          D (s, fun i ↦ backwardCharCurve α γ t φ s i))
    (hfwd : ∀ s ∈ Set.Ioo 0 t,
      let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α γ t φ s i
      HasDerivAt (fun r ↦ ∫ z, Real.exp (-dotProduct ψs z) ∂(ν r))
        (∫ z, scaledBranchingGen α s γ (fun w ↦ Real.exp (-dotProduct ψs w)) z ∂(ν s)) s)
    (hd1 : ∀ s ∈ Set.Ioo 0 t, ∀ j : Fin d,
      let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α γ t φ s i
      coordPartial j (fun psi ↦ ∫ z, Real.exp (-dotProduct psi z) ∂(ν s)) ψs =
        ∫ z, (-z j) * Real.exp (-dotProduct ψs z) ∂(ν s))
    (hint : ∀ s ∈ Set.Ioo 0 t, ∀ j : Fin d,
      let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α γ t φ s i
      Integrable (fun z ↦ (-z j) * Real.exp (-dotProduct ψs z)) (ν s)) :
    ∫ z, Real.exp (-dotProduct (fun i ↦ φ i) z) ∂(ν t) = exactBranchingLT α γ t φ x₀ := by
  let ζ : ℝ → (Fin d → ℝ) → ℝ := fun s psi ↦ ∫ z, Real.exp (-dotProduct psi z) ∂(ν s)
  refine eq_exactBranchingLT_of_laplaceDualOp α hγ ht hφ ζ hcont (fun s hs ↦ ?_) ?_
  · obtain ⟨D, hD⟩ := hfderiv s hs
    let ψs : Fin d → ℝ := fun i ↦ backwardCharCurve α γ t φ s i
    have hD_time : HasDerivAt (fun r ↦ ζ r ψs) (D (1, 0)) s := by
      have hpair : HasDerivAt (fun r ↦ (r, ψs)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s ψs)
      change HasDerivAt (Function.uncurry ζ ∘ fun r ↦ (r, ψs)) _ s
      exact hD.comp_hasDerivAt s hpair
    have h_pde : HasDerivAt (fun r ↦ ζ r ψs) (laplaceDualOp α s γ (ζ s) ψs) s :=
      hasDerivAt_laplaceTransform_of_forward α s γ ν ζ ψs (hfwd s hs) (hd1 s hs) (hint s hs)
    exact ⟨D, hD, hD_time.unique h_pde⟩
  · dsimp only [ζ]
    rw [hν_zero, integral_dirac]
    congr 1
    simp only [dotProduct]
    exact neg_inj.mpr (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

end Characteristics

end Papers.arxiv_2610_05804
