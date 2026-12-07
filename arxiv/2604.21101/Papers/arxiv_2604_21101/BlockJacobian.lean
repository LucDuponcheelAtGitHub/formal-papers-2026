module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Kinch, Xiaozhe Hu, Yilong Huang,
   Martine Dyring Hansen, Sunniva Meltzer, Nathaniel Donald Hamlin, David Sirajuddin, Eric C.
   Cyr, Nathaniel Trask, "A Hybridizable Neural Time Integrator for Stable Autoregressive
   Forecasting", arXiv:2604.21101 (v1), https://arxiv.org/abs/2604.21101v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.WhitneyDeRham
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Jacobian Matrices, Exact Block Inverse, and Interface Operator Norm Bounds

Exact $4 \times 4$ block structure of the unperturbed rollout Jacobian $\mathbf{J}$ for the
$dg\mathbf{P}_0 \times \mathbf{P}_1$ mixed finite element discretization with boundary mortars,
its explicit two-sided block inverse $\mathbf{J}^{-1}$, the coupling identity
$\mathbf{K}\mathbf{P} = -\mathbf{Q}$, the interface propagator $\mathbf{P}^\top \mathbf{J}^{-1}
\mathbf{Q}$, and explicit Euclidean $\ell^2$ operator norm bounds (`main_ncs.tex`, Appendix B–C.1).

## Source notes

* In Lemma 6 (`arXiv:2604.21101v1`, `main_ncs.tex:487–564`), $\mathbf{h}_1$, $\mathbf{h}_2$, and
  the $(3,3)$ block of $\mathbf{J}^{-1}$ are printed with $-\frac{h}{6}\mathbf{1}$ and
  $1 + \frac{2}{3}h$; exact inversion of $\mathbf{J}$ uses $-\frac{h}{2}\mathbf{1}$ and $M h$
  (counterexample in `Counterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21101

open Matrix Finset
open scoped BigOperators

/-! ### Block Index Types and Elementary Finite-Element Matrices -/

/-- Block index decomposition for `(J_hat, u_hat, lambda_{i,i+1}, lambda_{i,i})` in `ℝ^{2M+3}`. -/
abbrev BlockIdx (M : ℕ) : Type := (Fin (M + 1) ⊕ Fin M) ⊕ (Unit ⊕ Unit)

/-- Index type for interface variables `(J_{i,M}, lambda_{i,i+1})` in `ℝ²`. -/
abbrev InterfaceIdx : Type := Unit ⊕ Unit

open FiniteElement.WhitneyDeRham (
  massVMatrix massQMatrix incidenceMatrix derivMatrix lowerCumSum
)

/-- Column vector of all ones of length `n`. -/
@[expose] def onesCol (n : ℕ) : Matrix (Fin n) Unit ℝ := Matrix.of fun _ _ ↦ 1

@[simp]
theorem onesCol_apply (n : ℕ) (r : Fin n) (j : Unit) : onesCol n r j = 1 := rfl

/-- Column basis vector `e_1 = (1, 0, ..., 0)^T` in `ℝ^{(M+1) × 1}`. -/
def firstNodeVec (M : ℕ) : Matrix (Fin (M + 1)) Unit ℝ :=
  Matrix.of fun r _ ↦ if (r : ℕ) = 0 then 1 else 0

@[simp]
theorem firstNodeVec_apply (M : ℕ) (r : Fin (M + 1)) (j : Unit) :
    firstNodeVec M r j = if (r : ℕ) = 0 then 1 else 0 := by
  unfold firstNodeVec; rfl

/-- Column basis vector `e_{M+1} = (0, ..., 0, 1)^T` in `ℝ^{(M+1) × 1}`. -/
def lastNodeVec (M : ℕ) : Matrix (Fin (M + 1)) Unit ℝ :=
  Matrix.of fun r _ ↦ if (r : ℕ) = M then 1 else 0

@[simp]
theorem lastNodeVec_apply (M : ℕ) (r : Fin (M + 1)) (j : Unit) :
    lastNodeVec M r j = if (r : ℕ) = M then 1 else 0 := by
  unfold lastNodeVec; rfl

/-- Lower-triangular negative cumulative sum matrix `L_2` of size `M × (M + 1)`. -/
@[expose] def negPrefixSum (M : ℕ) : Matrix (Fin M) (Fin (M + 1)) ℝ :=
  Matrix.of fun a c ↦ if (c : ℕ) ≤ (a : ℕ) then -1 else 0

/-- Lower-triangular step matrix `L_3` of size `M × M` (`h / 6` diag, `(a - c) * h` subdiag). -/
@[expose] def lowerStepMat (M : ℕ) (h : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a c ↦ if (a : ℕ) < (c : ℕ) then 0 else if a = c then h / 6
    else (((a : ℕ) - (c : ℕ) : ℕ) : ℝ) * h

/-- Column vector `h_1` of length `M` with entries `(a + 1) * h - h / 2`. -/
@[expose] def vecH1 (M : ℕ) (h : ℝ) : Matrix (Fin M) Unit ℝ :=
  Matrix.of fun a _ ↦ (((a : ℕ) + 1 : ℕ) : ℝ) * h - h / 2

/-- Column vector `h_2` of length `M` with entries `(M - c) * h - h / 2`. -/
@[expose] def vecH2 (M : ℕ) (h : ℝ) : Matrix (Fin M) Unit ℝ :=
  Matrix.of fun c _ ↦ ((M - (c : ℕ) : ℕ) : ℝ) * h - h / 2

/-! ### Unperturbed Rollout Jacobian, Explicit Inverse, and Interface Operators -/

/-- Unperturbed $4 \times 4$ block Jacobian matrix $\mathbf{J}$ of size `(2M + 3) × (2M + 3)`. -/
def jacobianBase (M : ℕ) (h : ℝ) : Matrix (BlockIdx M) (BlockIdx M) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (massVMatrix M h) (incidenceMatrix M)ᵀ (incidenceMatrix M) 0)
    (Matrix.fromBlocks (-lastNodeVec M) (firstNodeVec M) 0 0)
    (Matrix.fromBlocks (firstNodeVec M)ᵀ 0 0 0) (Matrix.fromBlocks 0 0 0 (1 : Matrix Unit Unit ℝ))

theorem jacobianBase_def (M : ℕ) (h : ℝ) :
    jacobianBase M h = Matrix.fromBlocks
      (Matrix.fromBlocks (massVMatrix M h) (incidenceMatrix M)ᵀ (incidenceMatrix M) 0)
      (Matrix.fromBlocks (-lastNodeVec M) (firstNodeVec M) 0 0)
      (Matrix.fromBlocks (firstNodeVec M)ᵀ 0 0 0)
      (Matrix.fromBlocks 0 0 0 (1 : Matrix Unit Unit ℝ)) := by
  unfold jacobianBase; rfl

/-- Exact $4 \times 4$ block inverse $\mathbf{J}^{-1}$ of `jacobianBase M h`. -/
@[expose] def jacobianBaseInv (M : ℕ) (h : ℝ) : Matrix (BlockIdx M) (BlockIdx M) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks 0 (lowerCumSum M) (negPrefixSum M) (lowerStepMat M h))
    (Matrix.fromBlocks (onesCol (M + 1)) 0 (vecH1 M h) (onesCol M))
    (Matrix.fromBlocks (-(onesCol (M + 1))ᵀ) (vecH2 M h)ᵀ 0 0)
    (Matrix.fromBlocks (((M : ℝ) * h) • (1 : Matrix Unit Unit ℝ)) (1 : Matrix Unit Unit ℝ) 0
      (1 : Matrix Unit Unit ℝ))

/-- Interface restriction matrix $\mathbf{P} \in \mathbb{R}^{(2M + 3) \times 2}$. -/
def interfaceProj (M : ℕ) : Matrix (BlockIdx M) InterfaceIdx ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun r j ↦ match r with | Sum.inl r => lastNodeVec M r j | Sum.inr _ => 0)
    0 0 (Matrix.of fun r _ ↦ match r with | Sum.inl _ => (1 : ℝ) | Sum.inr _ => 0)

theorem interfaceProj_def (M : ℕ) :
    interfaceProj M = Matrix.fromBlocks
      (Matrix.of fun r j ↦ match r with | Sum.inl r => lastNodeVec M r j | Sum.inr _ => 0)
      0 0 (Matrix.of fun r _ ↦ match r with | Sum.inl _ => (1 : ℝ) | Sum.inr _ => 0) := by
  unfold interfaceProj; rfl

/-- Mortar lift matrix $\mathbf{Q} \in \mathbb{R}^{(2M + 3) \times 2}$. -/
def mortarLift (M : ℕ) : Matrix (BlockIdx M) InterfaceIdx ℝ :=
  Matrix.fromBlocks 0 0
    (Matrix.of fun r _ ↦ match r with | Sum.inl _ => (1 : ℝ) | Sum.inr _ => 0)
    (Matrix.of fun r _ ↦ match r with | Sum.inl _ => (0 : ℝ) | Sum.inr _ => 1)

theorem mortarLift_def (M : ℕ) :
    mortarLift M = Matrix.fromBlocks 0 0
      (Matrix.of fun r _ ↦ match r with | Sum.inl _ => (1 : ℝ) | Sum.inr _ => 0)
      (Matrix.of fun r _ ↦ match r with | Sum.inl _ => (0 : ℝ) | Sum.inr _ => 1) := by
  unfold mortarLift; rfl

/-- Coupling Jacobian $\mathbf{K} = \partial H / \partial Z$ relating consecutive states. -/
def couplingMat (M : ℕ) : Matrix (BlockIdx M) (BlockIdx M) ℝ :=
  Matrix.fromBlocks 0 0 (Matrix.fromBlocks (-lastNodeVec M)ᵀ 0 0 0)
    (Matrix.fromBlocks 0 0 (-(1 : Matrix Unit Unit ℝ)) 0)

theorem couplingMat_def (M : ℕ) :
    couplingMat M = Matrix.fromBlocks 0 0 (Matrix.fromBlocks (-lastNodeVec M)ᵀ 0 0 0)
      (Matrix.fromBlocks 0 0 (-(1 : Matrix Unit Unit ℝ)) 0) := by
  unfold couplingMat; rfl

/-! ### Sub-Block Algebraic Identities -/

private lemma sum_eq_add_of_pair {ι : Type*} [Fintype ι] (a b : ι) (hab : a ≠ b)
    (f : ι → ℝ) (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) : ∑ x : ι, f x = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset ι)) (fun x _ hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact h0 x hx.1 hx.2),
    Finset.sum_pair hab]

private lemma sum_eq_single_univ {ι : Type*} [Fintype ι] (a : ι) (f : ι → ℝ)
    (h0 : ∀ x, x ≠ a → f x = 0) : ∑ x : ι, f x = f a :=
  Finset.sum_eq_single a (fun x _ hx ↦ h0 x hx) (fun h ↦ absurd (Finset.mem_univ a) h)

private lemma massVMatrix_mul_vec_row (M : ℕ) (h : ℝ) (v : Fin (M + 1) → ℝ) (r : Fin (M + 1)) :
    (massVMatrix M h *ᵥ v) r =
      (if (r : ℕ) = 0 then 0 else h / 3) * v r + (if (r : ℕ) = M then 0 else h / 3) * v r +
      (if hrM : (r : ℕ) = M then 0 else (h / 6) * v ⟨(r : ℕ) + 1, by omega⟩) +
      (if hr0 : (r : ℕ) = 0 then 0 else (h / 6) * v ⟨(r : ℕ) - 1, by omega⟩) := by
  have hr_le : (r : ℕ) ≤ M := Nat.le_of_lt_succ r.isLt
  simp only [mulVec, dotProduct, FiniteElement.WhitneyDeRham.massVMatrix_apply,
    add_mul, Finset.sum_add_distrib]
  have s1 : ∑ c : Fin (M + 1), (if r = c then (if (r : ℕ) = 0 then 0 else h / 3) +
      (if (r : ℕ) = M then 0 else h / 3) else 0) * v c =
      (if (r : ℕ) = 0 then 0 else h / 3) * v r + (if (r : ℕ) = M then 0 else h / 3) * v r := by
    rw [sum_eq_single_univ r _ (fun c hcr ↦ by simp [hcr.symm])]; simp [add_mul]
  have s2 : ∑ c : Fin (M + 1), (if (r : ℕ) + 1 = (c : ℕ) then h / 6 else 0) * v c =
      if hrM : (r : ℕ) = M then 0 else (h / 6) * v ⟨(r : ℕ) + 1, by omega⟩ := by
    split_ifs with hrM
    · exact Finset.sum_eq_zero fun c _ ↦ by simp [hrM, show ¬ (M + 1 = (c : ℕ)) by omega]
    · rw [sum_eq_single_univ ⟨(r : ℕ) + 1, by omega⟩ _ (fun c hc ↦ by
        rw [ite_eq_right (fun h0 ↦ hc (Fin.ext h0.symm)), zero_mul])]; simp
  have s3 : ∑ c : Fin (M + 1), (if (c : ℕ) + 1 = (r : ℕ) then h / 6 else 0) * v c =
      if hr0 : (r : ℕ) = 0 then 0 else (h / 6) * v ⟨(r : ℕ) - 1, by omega⟩ := by
    split_ifs with hr0
    · exact Finset.sum_eq_zero fun c _ ↦ by simp [hr0]
    · rw [sum_eq_single_univ ⟨(r : ℕ) - 1, by omega⟩ _ (fun c hc ↦ by
        have hc' : (c : ℕ) ≠ (r : ℕ) - 1 := fun h0 ↦ hc (Fin.ext h0)
        rw [ite_eq_right (by omega), zero_mul])]
      simp [show (r : ℕ) - 1 + 1 = (r : ℕ) by omega]
  rw [s1, s2, s3]

private lemma incidenceTranspose_mul_vec_row (M : ℕ) (u : Fin M → ℝ) (r : Fin (M + 1)) :
    ((incidenceMatrix M)ᵀ *ᵥ u) r =
      (if hr0 : (r : ℕ) = 0 then 0 else u ⟨(r : ℕ) - 1, by omega⟩) -
      (if hrM : (r : ℕ) = M then 0 else u ⟨(r : ℕ), by omega⟩) := by
  have hr_le : (r : ℕ) ≤ M := Nat.le_of_lt_succ r.isLt
  simp only [mulVec, dotProduct, transpose_apply,
    FiniteElement.WhitneyDeRham.incidenceMatrix_apply]
  have s1 : ∑ a : Fin M, (if (r : ℕ) = (a : ℕ) + 1 then (1 : ℝ)
       else if (r : ℕ) = (a : ℕ) then -1 else 0) * u a =
      (∑ a : Fin M, (if (r : ℕ) = (a : ℕ) + 1 then (1 : ℝ) else 0) * u a) -
      (∑ a : Fin M, (if (r : ℕ) = (a : ℕ) then (1 : ℝ) else 0) * u a) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h1 : (r : ℕ) = (a : ℕ) + 1
    · simp [h1]
    · by_cases h2 : (r : ℕ) = (a : ℕ) <;> simp [h1, h2]
  have t1 : ∑ a : Fin M, (if (r : ℕ) = (a : ℕ) + 1 then (1 : ℝ) else 0) * u a =
      if hr0 : (r : ℕ) = 0 then 0 else u ⟨(r : ℕ) - 1, by omega⟩ := by
    split_ifs with hr0
    · exact Finset.sum_eq_zero fun a _ ↦ by simp [hr0]
    · rw [sum_eq_single_univ ⟨(r : ℕ) - 1, by omega⟩ _ (fun a ha ↦ by
        have ha' : (a : ℕ) ≠ (r : ℕ) - 1 := fun h0 ↦ ha (Fin.ext h0)
        rw [ite_eq_right (by omega), zero_mul])]
      simp [show (r : ℕ) - 1 + 1 = (r : ℕ) by omega]
  have t2 : ∑ a : Fin M, (if (r : ℕ) = (a : ℕ) then (1 : ℝ) else 0) * u a =
      if hrM : (r : ℕ) = M then 0 else u ⟨(r : ℕ), by omega⟩ := by
    split_ifs with hrM
    · exact Finset.sum_eq_zero fun a _ ↦ by simp [show (r : ℕ) ≠ (a : ℕ) by omega]
    · rw [sum_eq_single_univ ⟨(r : ℕ), by omega⟩ _ (fun a ha ↦ by
        rw [ite_eq_right (fun h0 ↦ ha (Fin.ext h0.symm)), zero_mul])]; simp
  rw [s1, t1, t2]

private lemma incidenceMatrix_mul_onesCol (M : ℕ) : incidenceMatrix M * onesCol (M + 1) = 0 := by
  ext a _
  simp only [Matrix.mul_apply, FiniteElement.WhitneyDeRham.incidenceMatrix_apply,
    onesCol, of_apply, mul_one]
  rw [sum_eq_add_of_pair ⟨(a : ℕ) + 1, by omega⟩ ⟨(a : ℕ), by omega⟩ (by simp [Fin.ext_iff])]
  · norm_num
  · intro x hx1 hx2
    simp [show (x : ℕ) ≠ (a : ℕ) + 1 from fun h ↦ hx1 (Fin.ext h),
      show (x : ℕ) ≠ (a : ℕ) from fun h ↦ hx2 (Fin.ext h)]

private lemma incidenceTranspose_mul_negPrefixSum_add (M : ℕ) :
    (incidenceMatrix M)ᵀ * negPrefixSum M + lastNodeVec M * (onesCol (M + 1))ᵀ = 1 := by
  ext r c; have hr_le : (r : ℕ) ≤ M := Nat.le_of_lt_succ r.isLt
  change ((incidenceMatrix M)ᵀ *ᵥ (fun a ↦ negPrefixSum M a c)) r +
    (lastNodeVec M * (onesCol (M + 1))ᵀ) r c = (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) r c
  rw [incidenceTranspose_mul_vec_row]
  simp only [negPrefixSum, lastNodeVec, onesCol, Matrix.mul_apply, transpose_apply, of_apply,
    Finset.univ_unique, Finset.sum_singleton, mul_one, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; split_ifs <;> first | exact False.elim (by omega) | norm_num
  · have hval : (r : ℕ) ≠ (c : ℕ) := fun h ↦ hrc (Fin.ext h)
    simp only [hrc, ↓reduceIte]; split_ifs <;> first | exact False.elim (by omega) | norm_num

private lemma incidenceTranspose_mul_onesCol (M : ℕ) :
    (incidenceMatrix M)ᵀ * onesCol M - lastNodeVec M + firstNodeVec M = 0 := by
  ext r _; have hr_le : (r : ℕ) ≤ M := Nat.le_of_lt_succ r.isLt
  change ((incidenceMatrix M)ᵀ *ᵥ (fun _ ↦ (1 : ℝ))) r -
    lastNodeVec M r () + firstNodeVec M r () = 0
  rw [incidenceTranspose_mul_vec_row]; simp only [lastNodeVec, firstNodeVec, of_apply]
  split_ifs <;> norm_num

private lemma massVMatrix_mul_onesCol_identity (M : ℕ) (h : ℝ) :
    massVMatrix M h * onesCol (M + 1) + (incidenceMatrix M)ᵀ * vecH1 M h -
      lastNodeVec M * (((M : ℝ) * h) • (1 : Matrix Unit Unit ℝ)) = 0 := by
  ext r _; have hr_le : (r : ℕ) ≤ M := Nat.le_of_lt_succ r.isLt
  change (massVMatrix M h *ᵥ (fun _ ↦ (1 : ℝ))) r +
      ((incidenceMatrix M)ᵀ *ᵥ (fun a ↦ vecH1 M h a ())) r -
      (lastNodeVec M * (((M : ℝ) * h) • (1 : Matrix Unit Unit ℝ))) r () = 0
  rw [massVMatrix_mul_vec_row, incidenceTranspose_mul_vec_row]
  simp only [vecH1, lastNodeVec, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, of_apply,
    ↓reduceIte, smul_eq_mul, Finset.univ_unique, Finset.sum_singleton, mul_one]
  by_cases hr0 : (r : ℕ) = 0
  · by_cases hrM : (r : ℕ) = M
    · simp [hr0, show M = 0 by omega]
    · simp only [hr0, show (0 : ℕ) ≠ M from fun h0 ↦ hrM (hr0.trans h0), ↓reduceDIte, ↓reduceIte,
        zero_add]; ring
  · by_cases hrM : (r : ℕ) = M
    · simp only [hrM, show M ≠ 0 from fun h0 ↦ hr0 (hrM.trans h0), ↓reduceDIte, ↓reduceIte,
        Nat.cast_add, Nat.cast_one]
      rw [show ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) by exact_mod_cast (by omega : M - 1 + 1 = M)]; ring
    · simp only [hr0, hrM, ↓reduceDIte, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [show (((r : ℕ) - 1 : ℕ) : ℝ) + 1 = ((r : ℕ) : ℝ) by
        exact_mod_cast (by omega : (r : ℕ) - 1 + 1 = (r : ℕ))]; ring

private lemma lowerStepMat_eq (M : ℕ) (h : ℝ) (a c : Fin M) :
    lowerStepMat M h a c = if (a : ℕ) < (c : ℕ) then 0
      else if (a : ℕ) = (c : ℕ) then h / 6 else (((a : ℕ) - (c : ℕ) : ℕ) : ℝ) * h := by
  simp [lowerStepMat, Fin.ext_iff]

private lemma massVMatrix_mul_lowerCumSum_identity (M : ℕ) (h : ℝ) :
    massVMatrix M h * lowerCumSum M + (incidenceMatrix M)ᵀ * lowerStepMat M h -
      lastNodeVec M * (vecH2 M h)ᵀ = 0 := by
  ext r c; have hr_le : (r : ℕ) ≤ M := Nat.le_of_lt_succ r.isLt
  have hc_lt : (c : ℕ) < M := c.isLt; have hM0 : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hc_lt
  change (massVMatrix M h *ᵥ (fun x ↦ lowerCumSum M x c)) r +
    ((incidenceMatrix M)ᵀ *ᵥ (fun a ↦ lowerStepMat M h a c)) r -
      (lastNodeVec M * (vecH2 M h)ᵀ) r c = 0
  rw [massVMatrix_mul_vec_row, incidenceTranspose_mul_vec_row]
  simp only [lastNodeVec, vecH2, FiniteElement.WhitneyDeRham.lowerCumSum_apply,
    lowerStepMat_eq, Matrix.mul_apply, transpose_apply, of_apply, Finset.univ_unique,
    Finset.sum_singleton]
  by_cases hr0 : (r : ℕ) = 0
  · simp only [hr0, hM0.ne, ↓reduceDIte, ↓reduceIte]
    rcases eq_or_ne (c : ℕ) 0 with hc0 | hc0
    · simp [hc0]
    · simp [show ¬ ((c : ℕ) < 0 + 1) by omega, show 0 < (c : ℕ) by omega]
  · by_cases hrM : (r : ℕ) = M
    · simp only [hrM, hM0.ne', ↓reduceDIte, ↓reduceIte]
      rw [ite_eq_left hc_lt, ite_eq_right (by omega : ¬ (M - 1 < (c : ℕ)))]
      by_cases hcM1 : (c : ℕ) = M - 1
      · rw [ite_eq_right (by omega : ¬ ((c : ℕ) < M - 1)),
          ite_eq_left (by simp [hcM1] : (M - 1 : ℕ) = (c : ℕ)),
          show ((M - (c : ℕ) : ℕ) : ℝ) = 1 by exact_mod_cast (by omega : M - (c : ℕ) = 1)]; ring
      · have hcast : ((M - 1 - (c : ℕ) : ℕ) : ℝ) + 1 = ((M - (c : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : M - 1 - (c : ℕ) + 1 = M - (c : ℕ))
        rw [ite_eq_left (by omega : (c : ℕ) < M - 1),
          ite_eq_right (fun h0 ↦ hcM1 h0.symm : M - 1 ≠ (c : ℕ)), ← hcast]; ring
    · simp only [hr0, hrM, ↓reduceDIte, ↓reduceIte]
      have hk_gt : 0 < (r : ℕ) := Nat.pos_of_ne_zero hr0
      by_cases hrc : (r : ℕ) = (c : ℕ)
      · rw [ite_eq_right (by omega : ¬ ((c : ℕ) < (r : ℕ))),
          ite_eq_left (by omega : (c : ℕ) < (r : ℕ) + 1),
          ite_eq_right (by omega : ¬ ((c : ℕ) < (r : ℕ) - 1)),
          ite_eq_left (by omega : (r : ℕ) - 1 < (c : ℕ)),
          ite_eq_right (by omega : ¬ ((r : ℕ) < (c : ℕ))), ite_eq_left hrc]; ring
      · by_cases hrc1 : (r : ℕ) = (c : ℕ) + 1
        · rw [ite_eq_left (by omega : (c : ℕ) < (r : ℕ)),
            ite_eq_left (by omega : (c : ℕ) < (r : ℕ) + 1),
            ite_eq_right (by omega : ¬ ((c : ℕ) < (r : ℕ) - 1)),
            ite_eq_right (by omega : ¬ ((r : ℕ) - 1 < (c : ℕ))),
            ite_eq_left (by omega : (r : ℕ) - 1 = (c : ℕ)),
            ite_eq_right (by omega : ¬ ((r : ℕ) < (c : ℕ))), ite_eq_right hrc,
            show (((r : ℕ) - (c : ℕ) : ℕ) : ℝ) = 1 by
              exact_mod_cast (by omega : (r : ℕ) - (c : ℕ) = 1)]; ring
        · by_cases hlt : (r : ℕ) < (c : ℕ)
          · rw [ite_eq_right (by omega : ¬ ((c : ℕ) < (r : ℕ))),
              ite_eq_right (by omega : ¬ ((c : ℕ) < (r : ℕ) + 1)),
              ite_eq_right (by omega : ¬ ((c : ℕ) < (r : ℕ) - 1)),
              ite_eq_left (by omega : (r : ℕ) - 1 < (c : ℕ)), ite_eq_left hlt]; ring
          · have hcast : (((r : ℕ) - 1 - (c : ℕ) : ℕ) : ℝ) + 1 =
                (((r : ℕ) - (c : ℕ) : ℕ) : ℝ) := by
              exact_mod_cast (by omega : (r : ℕ) - 1 - (c : ℕ) + 1 = (r : ℕ) - (c : ℕ))
            rw [ite_eq_left (by omega : (c : ℕ) < (r : ℕ)),
              ite_eq_left (by omega : (c : ℕ) < (r : ℕ) + 1),
              ite_eq_left (by omega : (c : ℕ) < (r : ℕ) - 1),
              ite_eq_right (by omega : ¬ ((r : ℕ) - 1 < (c : ℕ))),
              ite_eq_right (by omega : (r : ℕ) - 1 ≠ (c : ℕ)), ite_eq_right hlt, ite_eq_right hrc,
              ← hcast]; ring

/-! ### Main Block Inverse and Interface Propagator Theorems (Lemma 6) -/

/-- Coupling identity $\mathbf{K} \mathbf{P} = -\mathbf{Q}$ (Appendix C.1). -/
theorem couplingMat_mul_interfaceProj (M : ℕ) :
    couplingMat M * interfaceProj M = -mortarLift M := by
  ext i j
  rcases i with (r | a) | (⟨⟩ | ⟨⟩) <;> rcases j with ⟨⟩ | ⟨⟩ <;>
    simp only [couplingMat, interfaceProj, mortarLift, Matrix.mul_apply, Fintype.sum_sum_type,
      lastNodeVec, Finset.univ_unique, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.neg_apply, Matrix.zero_apply, Matrix.of_apply, transpose_apply, Matrix.one_apply,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero, neg_zero,
      mul_one, neg_mul]
  rw [sum_eq_single_univ ⟨M, Nat.lt_succ_self M⟩ _ (fun r hr ↦ by
    rw [ite_eq_right (fun h0 ↦ hr (Fin.ext h0)), zero_mul, neg_zero])]
  simp

/-- Exact right-inverse verification $\mathbf{J} \mathbf{J}^{-1} = \mathbf{I}$ (Lemma 6). -/
theorem jacobianBase_mul_inv (M : ℕ) (h : ℝ) :
    jacobianBase M h * jacobianBaseInv M h = 1 := by
  have hf1 : (firstNodeVec M)ᵀ * lowerCumSum M = 0 := by
    ext _ c; simp only [Matrix.mul_apply, transpose_apply, firstNodeVec,
      FiniteElement.WhitneyDeRham.lowerCumSum_apply, of_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun r _ ↦ by by_cases hr0 : (r : ℕ) = 0 <;> simp [hr0]
  have hf2 : (firstNodeVec M)ᵀ * onesCol (M + 1) = 1 := by
    ext _ _; simp only [Matrix.mul_apply, transpose_apply, firstNodeVec, onesCol, of_apply,
      mul_one, Matrix.one_apply, ↓reduceIte]
    rw [sum_eq_single_univ ⟨0, Nat.succ_pos M⟩ _ (fun r hr ↦ by
      simp [show (r : ℕ) ≠ 0 from fun h0 ↦ hr (Fin.ext h0)])]; simp
  simp only [jacobianBase, jacobianBaseInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
  rw [← Matrix.fromBlocks_one]; congr 1
  · rw [← Matrix.fromBlocks_one]; congr 1
    · simpa [add_comm] using incidenceTranspose_mul_negPrefixSum_add M
    · simpa [sub_eq_add_neg] using massVMatrix_mul_lowerCumSum_identity M h
    · exact FiniteElement.WhitneyDeRham.incidenceMatrix_mul_lowerCumSum M
  · rw [← Matrix.fromBlocks_zero]; congr 1
    · simpa [sub_eq_add_neg] using massVMatrix_mul_onesCol_identity M h
    · simpa [sub_eq_add_neg, add_assoc] using incidenceTranspose_mul_onesCol M
    · exact incidenceMatrix_mul_onesCol M
  · rw [← Matrix.fromBlocks_zero]; simp [hf1]
  · rw [← Matrix.fromBlocks_one]; simp [hf2]

/-- Exact left-inverse verification $\mathbf{J}^{-1} \mathbf{J} = \mathbf{I}$. -/
theorem jacobianBaseInv_mul (M : ℕ) (h : ℝ) : jacobianBaseInv M h * jacobianBase M h = 1 :=
  mul_eq_one_comm.mp (jacobianBase_mul_inv M h)

/-- The unperturbed rollout Jacobian $\mathbf{J}$ is invertible (`IsUnit`) for every `M, h`. -/
theorem isUnit_jacobianBase (M : ℕ) (h : ℝ) : IsUnit (jacobianBase M h) :=
  ⟨⟨jacobianBase M h, jacobianBaseInv M h, jacobianBase_mul_inv M h, jacobianBaseInv_mul M h⟩, rfl⟩

/-- Explicit $2 \times 4$ block formula for $\mathbf{P}^\top \mathbf{J}^{-1}$
(`main_ncs.tex:554-558`). -/
theorem interfaceProj_transpose_mul_inv (M : ℕ) (h : ℝ) :
    (interfaceProj M)ᵀ * jacobianBaseInv M h =
      Matrix.fromBlocks
        (Matrix.of fun _ ↦ Sum.elim (fun _ ↦ (0 : ℝ)) (fun c ↦ (onesCol M)ᵀ () c))
        (Matrix.of fun _ ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)))
        (Matrix.of fun _ ↦
          Sum.elim (fun r ↦ -(onesCol (M + 1))ᵀ () r) (fun c ↦ (vecH2 M h)ᵀ () c))
        (Matrix.of fun _ ↦ Sum.elim (fun _ ↦ (M : ℝ) * h) (fun _ ↦ (1 : ℝ))) := by
  ext i j
  rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with (r | c) | (⟨⟩ | ⟨⟩) <;>
    simp only [interfaceProj, jacobianBaseInv, Matrix.mul_apply, Fintype.sum_sum_type, onesCol,
      lastNodeVec, Finset.univ_unique, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      transpose_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul,
      add_zero, zero_add, Finset.sum_const_zero, mul_one, one_mul, mul_neg, ite_mul]
  · rw [sum_eq_single_univ ⟨M, Nat.lt_succ_self M⟩ _ (fun x hx ↦ by
      rw [ite_eq_right (fun h0 ↦ hx (Fin.ext h0))])]; simp
  · rw [sum_eq_single_univ ⟨M, Nat.lt_succ_self M⟩ _ (fun x hx ↦ by
      rw [ite_eq_right (fun h0 ↦ hx (Fin.ext h0))])]; simp

/-- Exact $2 \times 2$ block formula for $\mathbf{P}^\top \mathbf{J}^{-1} \mathbf{Q}$
(`main_ncs.tex:560-564`). -/
theorem interfacePropagator_eq (M : ℕ) (h : ℝ) :
    (interfaceProj M)ᵀ * jacobianBaseInv M h * mortarLift M =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0
        (((M : ℝ) * h) • (1 : Matrix Unit Unit ℝ)) (1 : Matrix Unit Unit ℝ) := by
  rw [interfaceProj_transpose_mul_inv]; ext i j
  rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
    simp [mortarLift, Matrix.mul_apply, Fintype.sum_sum_type]

/-! ### Euclidean `l2` Operator Norm Bounds -/

private lemma toEuclideanLin_apply_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = ∑ j : n, A i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Frobenius upper bound on the Euclidean $\ell^2$ operator norm of a real matrix. -/
theorem opNorm_toEuclideanLin_le_sqrt_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := by
  have hsum_nn : 0 ≤ ∑ i : m, ∑ j : n, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hsum_nn, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_apply_coord, Real.norm_eq_abs, sq_abs]
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)

private lemma sum_vecH_sq_le_aux (M : ℕ) {h : ℝ} (f : Fin M → ℝ)
    (hf : ∀ i : Fin M, 0 ≤ f i ∧ f i ≤ (M : ℝ) * h) :
    ∑ i : Fin M, (f i) ^ 2 ≤ (M : ℝ) ^ 3 * h ^ 2 :=
  (Finset.sum_le_sum (g := fun _ : Fin M ↦ ((M : ℝ) * h) ^ 2) fun i _ ↦ by
    obtain ⟨h0, h1⟩ := hf i; nlinarith).trans_eq (by simp; ring)

private lemma sum_vecH2_sq_le (M : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ∑ c : Fin M, (vecH2 M h c ()) ^ 2 ≤ (M : ℝ) ^ 3 * h ^ 2 :=
  sum_vecH_sq_le_aux M (fun c ↦ vecH2 M h c ()) fun c ↦ by
    have h1 : ((M - (c : ℕ) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M c
    have h2 : (1 : ℝ) ≤ ((M - (c : ℕ) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - (c : ℕ))
    simp only [vecH2, of_apply]; exact ⟨by nlinarith, by nlinarith⟩

private lemma sum_vecH1_sq_le (M : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ∑ a : Fin M, (vecH1 M h a ()) ^ 2 ≤ (M : ℝ) ^ 3 * h ^ 2 :=
  sum_vecH_sq_le_aux M (fun a ↦ vecH1 M h a ()) fun a ↦ by
    have h1 : (((a : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast a.isLt
    have h2 : (1 : ℝ) ≤ (((a : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
    simp only [vecH1, of_apply]; exact ⟨by nlinarith, by nlinarith⟩

private lemma sum_lowerStepMat_sq_le (M : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ∑ a : Fin M, ∑ c : Fin M, (lowerStepMat M h a c) ^ 2 ≤ (M : ℝ) ^ 4 * h ^ 2 := by
  have hentry : ∀ a c : Fin M, (lowerStepMat M h a c) ^ 2 ≤ ((M : ℝ) * h) ^ 2 := fun a c ↦ by
    simp only [lowerStepMat, of_apply]; split_ifs
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      nlinarith [mul_le_mul_of_nonneg_right hM1 hh]
    · have h1 : (((a : ℕ) - (c : ℕ) : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (Nat.sub_le a c).trans a.isLt.le
      nlinarith [mul_le_mul_of_nonneg_right h1 hh, mul_nonneg (Nat.cast_nonneg ((a : ℕ) - c)) hh]
  exact (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ hentry a c).trans_eq (by
    simp; ring)

/-- Exact Euclidean $\ell^2$ operator norm bound on $\mathbf{P}^\top \mathbf{J}^{-1} \mathbf{Q}$
(`main_ncs.tex:568`). -/
theorem norm_interfacePropagator_le (M : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ‖((interfaceProj M)ᵀ * jacobianBaseInv M h * mortarLift M).toEuclideanLin.toContinuousLinearMap‖
      ≤ 1 + (M : ℝ) * h := by
  set A := (interfaceProj M)ᵀ * jacobianBaseInv M h * mortarLift M
  have hA := interfacePropagator_eq M h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_singleton, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
  have hx0 : (A.toEuclideanLin.toContinuousLinearMap x).ofLp (Sum.inl ()) =
      x.ofLp (Sum.inl ()) := by
    rw [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_apply_coord]; dsimp [A]; rw [hA]
    simp [Fintype.sum_sum_type]
  have hx1 : (A.toEuclideanLin.toContinuousLinearMap x).ofLp (Sum.inr ()) =
      (M : ℝ) * h * x.ofLp (Sum.inl ()) + x.ofLp (Sum.inr ()) := by
    rw [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_apply_coord]; dsimp [A]; rw [hA]
    simp [Fintype.sum_sum_type]
  rw [hx0, hx1]; simp only [Real.norm_eq_abs, sq_abs]
  set u := x.ofLp (Sum.inl ()); set v := x.ofLp (Sum.inr ()); set c := (M : ℝ) * h
  have h1 : 0 ≤ u ^ 2 + v ^ 2 - u * v := by nlinarith [sq_nonneg (u - v)]
  have hc_nn : 0 ≤ c := mul_nonneg (Nat.cast_nonneg M) hh
  linarith [show 0 ≤ 2 * c * (u ^ 2 + v ^ 2 - u * v) + c ^ 2 * v ^ 2 by positivity]

/-- Constant-`c` form of `norm_interfacePropagator_le` (`c = M`). -/
theorem norm_interfacePropagator_le_const (M : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ∃ c : ℝ, 0 ≤ c ∧ ‖((interfaceProj M)ᵀ * jacobianBaseInv M h *
      mortarLift M).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 + c * h :=
  ⟨(M : ℝ), Nat.cast_nonneg M, norm_interfacePropagator_le M hh⟩

private lemma interfaceProj_mul_inv_sum_sq (M : ℕ) (h : ℝ) :
    ∑ i : InterfaceIdx, ∑ j : BlockIdx M, (((interfaceProj M)ᵀ * jacobianBaseInv M h) i j) ^ 2 =
      2 * (M : ℝ) + 3 + (∑ c : Fin M, (vecH2 M h c ()) ^ 2) + ((M : ℝ) * h) ^ 2 := by
  rw [interfaceProj_transpose_mul_inv M h, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, Finset.sum_singleton]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, onesCol, transpose_apply, neg_sq, one_pow,
    zero_pow two_ne_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin, Finset.card_singleton, Nat.cast_one]; push_cast; ring

private lemma norm_interfaceProj_mul_inv_of_sum_le (M : ℕ) {h C : ℝ} (hh0 : 0 < h) (hC : 0 ≤ C)
    (hsum : ∑ i : InterfaceIdx, ∑ j : BlockIdx M,
      (((interfaceProj M)ᵀ * jacobianBaseInv M h) i j) ^ 2 ≤ C * h⁻¹) :
    ‖((interfaceProj M)ᵀ * jacobianBaseInv M h).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt C * h ^ (-(1 / 2 : ℝ)) := by
  calc ‖((interfaceProj M)ᵀ * jacobianBaseInv M h).toEuclideanLin.toContinuousLinearMap‖
      ≤ Real.sqrt (∑ i : InterfaceIdx, ∑ j : BlockIdx M,
          (((interfaceProj M)ᵀ * jacobianBaseInv M h) i j) ^ 2) :=
        opNorm_toEuclideanLin_le_sqrt_sum_sq _
    _ ≤ Real.sqrt (C * h⁻¹) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt C * h ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_mul hC h⁻¹, Real.sqrt_inv, Real.rpow_neg hh0.le]
        simp only [Real.sqrt_eq_rpow]

/-- Euclidean $\ell^2$ operator norm bound on $\mathbf{P}^\top \mathbf{J}^{-1}$ (`0 < h ≤ 1`). -/
theorem norm_interfaceProj_mul_inv_le (M : ℕ) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ‖((interfaceProj M)ᵀ * jacobianBaseInv M h).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt (2 * (M : ℝ) + 3 + (M : ℝ) ^ 3 + (M : ℝ) ^ 2) * h ^ (-(1 / 2 : ℝ)) := by
  refine norm_interfaceProj_mul_inv_of_sum_le M hh0 (by positivity) ?_
  rw [interfaceProj_mul_inv_sum_sq]
  have hv2 := sum_vecH2_sq_le M hh0.le; have h1_le : (1 : ℝ) ≤ h⁻¹ := (one_le_inv₀ hh0).mpr hh1
  have h3 : h ^ 3 ≤ 1 := by nlinarith
  have hh_sq : h ^ 2 ≤ h⁻¹ := by
    calc h ^ 2 = h ^ 3 * h⁻¹ := by field_simp [hh0.ne']
      _ ≤ 1 * h⁻¹ := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hh0.le)
      _ = h⁻¹ := one_mul _
  have h2M3 : 2 * (M : ℝ) + 3 ≤ (2 * (M : ℝ) + 3) * h⁻¹ :=
    le_mul_of_one_le_right (by positivity) h1_le
  nlinarith [sq_nonneg (M : ℝ), pow_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) 3]

/-- Macro time-step `Δt = M * h` form of `norm_interfaceProj_mul_inv_le` (`0 < h ≤ 1`). -/
theorem norm_interfaceProj_mul_inv_dt_le (M : ℕ) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ‖((interfaceProj M)ᵀ * jacobianBaseInv M h).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt (2 * ((M : ℝ) * h) + 3 + ((M : ℝ) * h) ^ 3 + ((M : ℝ) * h) ^ 2) *
        h ^ (-(1 / 2 : ℝ)) := by
  set dt := (M : ℝ) * h; have hdt_nn : 0 ≤ dt := mul_nonneg (Nat.cast_nonneg M) hh0.le
  refine norm_interfaceProj_mul_inv_of_sum_le M hh0 (by positivity) ?_
  rw [interfaceProj_mul_inv_sum_sq]
  have hv2 : ∑ c : Fin M, (vecH2 M h c ()) ^ 2 ≤ dt ^ 3 * h⁻¹ := by
    have h2 : (M : ℝ) ^ 3 * h ^ 2 = dt ^ 3 * h⁻¹ := by dsimp [dt]; field_simp [hh0.ne']
    linarith [sum_vecH2_sq_le M hh0.le]
  have hMh : (M : ℝ) = dt * h⁻¹ := by dsimp [dt]; field_simp [hh0.ne']
  have h1_le : (1 : ℝ) ≤ h⁻¹ := (one_le_inv₀ hh0).mpr hh1
  have h3 : (3 : ℝ) ≤ 3 * h⁻¹ := by nlinarith
  have hdt2 : dt ^ 2 ≤ dt ^ 2 * h⁻¹ := le_mul_of_one_le_right (sq_nonneg dt) h1_le
  change 2 * (M : ℝ) + 3 + ∑ c : Fin M, (vecH2 M h c ()) ^ 2 + dt ^ 2 ≤ _; linarith

/-- Euclidean $\ell^2$ operator norm bound on $\mathbf{J}^{-1}$ for `0 ≤ h ≤ 1`. -/
theorem norm_jacobianBaseInv_le (M : ℕ) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ‖(jacobianBaseInv M h).toEuclideanLin.toContinuousLinearMap‖ ≤
      (2 * (M : ℝ) + 3) * ((M : ℝ) + 1) := by
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hsum_le : ∑ i : BlockIdx M, ∑ j : BlockIdx M, (jacobianBaseInv M h i j) ^ 2 ≤
      ((2 * (M : ℝ) + 3) * ((M : ℝ) + 1)) ^ 2 := by
    have hcum : ∑ r : Fin (M + 1), ∑ c : Fin M, (lowerCumSum M r c) ^ 2 ≤
        ((M : ℝ) + 1) * (M : ℝ) :=
      (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ by
        change (lowerCumSum M r c) ^ 2 ≤ (1 : ℝ)
        simp [FiniteElement.WhitneyDeRham.lowerCumSum_apply]; split_ifs <;> norm_num).trans_eq
        (by simp)
    have hneg : ∑ a : Fin M, ∑ c : Fin (M + 1), (negPrefixSum M a c) ^ 2 ≤
        (M : ℝ) * ((M : ℝ) + 1) :=
      (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ by
        change (negPrefixSum M a c) ^ 2 ≤ (1 : ℝ)
        simp [negPrefixSum]; split_ifs <;> norm_num).trans_eq (by simp; ring)
    have hh2 : h ^ 2 ≤ 1 := by nlinarith
    have hstep : ∑ a : Fin M, ∑ c : Fin M, (lowerStepMat M h a c) ^ 2 ≤ (M : ℝ) ^ 4 := by
      nlinarith [sum_lowerStepMat_sq_le M hh0, pow_nonneg hM_nn 4]
    have hv1 : ∑ a : Fin M, (vecH1 M h a ()) ^ 2 ≤ (M : ℝ) ^ 3 := by
      nlinarith [sum_vecH1_sq_le M hh0, pow_nonneg hM_nn 3]
    have hv2 : ∑ c : Fin M, (vecH2 M h c ()) ^ 2 ≤ (M : ℝ) ^ 3 := by
      nlinarith [sum_vecH2_sq_le M hh0, pow_nonneg hM_nn 3]
    have hMh2 : ((M : ℝ) * h) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith [sq_nonneg (M : ℝ)]
    have hexp : ∑ i : BlockIdx M, ∑ j : BlockIdx M, (jacobianBaseInv M h i j) ^ 2 =
        (∑ r : Fin (M + 1), ∑ c : Fin M, (lowerCumSum M r c) ^ 2) +
        (∑ a : Fin M, ∑ c : Fin (M + 1), (negPrefixSum M a c) ^ 2) +
        (∑ a : Fin M, ∑ c : Fin M, (lowerStepMat M h a c) ^ 2) +
        (∑ a : Fin M, (vecH1 M h a ()) ^ 2) + (∑ c : Fin M, (vecH2 M h c ()) ^ 2) +
        3 * (M : ℝ) + ((M : ℝ) * h) ^ 2 + 4 := by
      simp only [jacobianBaseInv, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, transpose_apply, onesCol,
        of_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, one_pow, neg_sq,
        zero_pow two_ne_zero, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton, Nat.cast_one]; push_cast; ring
    rw [hexp]; nlinarith [sq_nonneg (M : ℝ), sq_nonneg ((M : ℝ) ^ 2 - (M : ℝ))]
  exact (opNorm_toEuclideanLin_le_sqrt_sum_sq _).trans
    ((Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (by positivity)))

/-- Euclidean $\ell^2$ operator norm bound on $\mathbf{P}^\top$: `‖Pᵀ‖ ≤ 1`. -/
theorem norm_interfaceProj_transpose_le (M : ℕ) :
    ‖(interfaceProj M)ᵀ.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_one (norm_nonneg x))
  rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h0 : ((interfaceProj M)ᵀ.toEuclideanLin.toContinuousLinearMap x).ofLp (Sum.inl ()) =
      x.ofLp (Sum.inl (Sum.inl ⟨M, Nat.lt_succ_self M⟩)) := by
    rw [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_apply_coord]
    simp only [transpose_apply, interfaceProj, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [sum_eq_single_univ ⟨M, Nat.lt_succ_self M⟩ _ (fun r hr ↦ by
      simp [lastNodeVec, show (r : ℕ) ≠ M from fun h0 ↦ hr (Fin.ext h0)])]; simp [lastNodeVec]
  have h1 : ((interfaceProj M)ᵀ.toEuclideanLin.toContinuousLinearMap x).ofLp (Sum.inr ()) =
      x.ofLp (Sum.inr (Sum.inl ())) := by
    rw [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_apply_coord]; simp [interfaceProj,
      Fintype.sum_sum_type]
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton, h0, h1]
  simp only [Real.norm_eq_abs, sq_abs]
  have hle1 : x.ofLp (Sum.inl (Sum.inl ⟨M, Nat.lt_succ_self M⟩)) ^ 2 ≤
      ∑ r : Fin (M + 1), x.ofLp (Sum.inl (Sum.inl r)) ^ 2 :=
    Finset.single_le_sum (f := fun r : Fin (M + 1) ↦ x.ofLp (Sum.inl (Sum.inl r)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hsum : ∑ i : BlockIdx M, x.ofLp i ^ 2 =
      (∑ r : Fin (M + 1), x.ofLp (Sum.inl (Sum.inl r)) ^ 2) +
      (∑ a : Fin M, x.ofLp (Sum.inl (Sum.inr a)) ^ 2) +
      x.ofLp (Sum.inr (Sum.inl ())) ^ 2 + x.ofLp (Sum.inr (Sum.inr ())) ^ 2 := by
    simp [Fintype.sum_sum_type]; ring
  linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin M)))
    (fun a _ ↦ sq_nonneg (x.ofLp (Sum.inl (Sum.inr a)))), sq_nonneg (x.ofLp (Sum.inr (Sum.inr ())))]

/-- Euclidean $\ell^2$ operator norm bound on $\mathbf{Q}$: `‖Q‖ ≤ 1`. -/
theorem norm_mortarLift_le (M : ℕ) : ‖(mortarLift M).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_one (norm_nonneg x))
  rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hq : ∀ i : BlockIdx M, ((mortarLift M).toEuclideanLin.toContinuousLinearMap x).ofLp i =
      Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ x.ofLp (Sum.inl ())) (fun _ ↦ x.ofLp (Sum.inr ())))
        i := fun i ↦ by
    rw [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_apply_coord]
    rcases i with (_ | _) | (⟨⟩ | ⟨⟩) <;> simp [mortarLift, Fintype.sum_sum_type]
  simp_rw [hq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type]; simp

end Papers.arxiv_2604_21101
