module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   generalized Stirling operators of the first kind arising from generalized Heisenberg
   algebra", arXiv:2606.09015, https://arxiv.org/abs/2606.09015v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09015.StirlingOperators
public import Papers.arxiv_2606_09015.RStirlingOperators
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Fock Space Representations and Eigenvalue Identities for Generalized Heisenberg Algebras

Algebraic and real square-root Fock space representations of the generalized Heisenberg algebra
$\mathrm{GHA}_f$ on finitely supported sequences $\mathbb{N} \to_0 R$ and
$\mathbb{N} \to_0 \mathbb{R}$, linear and genuinely nonlinear infinite-dimensional non-vacuity
witnesses, Fock-state and scalar eigenvalue evaluations for normal-ordered powers and $r$-Stirling
shifting identities, and concrete counterexamples to the unedited summation formula printed in
Theorem 3.4, all proved under standard Lean axioms.

## Main declarations

- `fockKet`, `fockOpOfSeq`, `fockEnergy`, `fockH`, `fockDiagMap`, `fockShiftPerm`,
  `fockShiftPerm_zpow_H_apply_ket`: Fock basis kets $|m\rangle$, diagonal Hamiltonian
  $H |m\rangle = \alpha_m |m\rangle$, and diagonal shift permutation on endomorphisms.
- `fockAlgA`, `fockAlgADag`, `fockAlgNumberOp_apply_ket`, `isGenHeisenbergTriple_fockAlg`:
  algebraic Fock space representation over any commutative ring $R$.
- `fockRealA`, `fockRealADag`, `fockRealNumberOp_apply_ket`, `isGenHeisenbergTriple_fockReal`,
  `fockReal_normalOrder_apply_ket`, `fockReal_degFallingFactorial_apply_ket`: real square-root Fock
  space representation $a |m\rangle = \sqrt{[m]_f(\alpha_0)} |m-1\rangle$ and
  $a^\dagger |m\rangle = \sqrt{[m+1]_f(\alpha_0)} |m+1\rangle$.
- `exists_fockReal_heisenberg_witness`, `exists_fockReal_nonlinear_heisenberg_witness`:
  infinite-dimensional real Fock space witnesses for both classical ($f_0(x) = x + 1$) and
  genuinely nonlinear $q$-deformed ($f_0(x) = 2x + 1$) generalized Heisenberg algebras.
- `genQuantumFallingFactorial`, `theorem_3_4_fock`, `theorem_3_4_real_fock`, `theorem_3_4_scalar`,
  `theorem_3_4_printed_counterexample`, `theorem_3_4_printed_fockReal_counterexample`: generalized
  quantum falling factorials $[m]_{f,n}(\alpha_0)$, Fock-state and scalar eigenvalue identities,
  and scalar and real-Fock operator disproofs of the unedited preprint equation.
- `theorem_3_5_fock`, `theorem_3_5_real_fock`: Fock-state evaluations of the operational
  $r$-Stirling shifting identity on $|m\rangle$.

## Source correspondence

Compiled source `TK_Kim_151.tex` (Section 2, compiled Eqs. (12)--(15), lines 176--195, and
Section 3, Theorem 3.4, compiled Eqs. (28)--(29) and (32), lines 317--350, 371--376):

- Fock space spectrum and ladder actions compiled Eqs. (12)--(15): `fockH_apply_ket`,
  `fockAlgNumberOp_apply_ket`, `fockRealNumberOp_apply_ket`, `fockRealA_apply_zero`,
  `fockRealA_apply_succ`, `fockRealADag_apply_ket`.
- Theorem 3.4 and compiled Eqs. (28)--(29): `fockAlg_normalOrder_apply_ket`,
  `fockAlg_degFallingFactorial_apply_ket`, `fockReal_normalOrder_apply_ket`,
  `fockReal_degFallingFactorial_apply_ket`, `theorem_3_4_fock`, `theorem_3_4_real_fock`,
  `theorem_3_4_scalar`.
- Fock-state shifting derivation compiled Eq. (32): `theorem_3_5_fock`, `theorem_3_5_real_fock`.

## Formalization Notes

Theorem 3.4 (`TK_Kim_151.tex`, line 348) prints
$[m]_{f,n}(\alpha_0) = \sum_{k=0}^m S_{f,\lambda}(n, k, H) ([m]_f(\alpha_0))_{n,\lambda}$ with
upper limit $m$ instead of $n$, subscript $n,\lambda$ instead of $k,\lambda$, and operator argument
$H$ in place of $\alpha_m = f^m(\alpha_0)$; see `theorem_3_4_printed_counterexample`,
`theorem_3_4_printed_fockReal_counterexample`, and `README.md#formalization-notes` (which also
documents the real square-root nonnegativity assumption
`∀ m : ℕ, 0 ≤ quantumOpFirst f₀ (m : ℤ) α₀`).
-/

public section

namespace Papers.arxiv_2606_09015

open Finset

/-! ### Algebraic Fock space representation of $\mathrm{GHA}_f$ -/

section AlgebraicFockSpace

universe u

/-- Dimensionless energy eigenvalue $\alpha_m = f_0^m(\alpha_0)$ of the $m$-th Fock state. -/
def fockEnergy {R : Type u} (f₀ : Equiv.Perm R) (α₀ : R) (m : ℕ) : R :=
  (f₀ ^ (m : ℤ)) α₀

/-- Definitional unfolding of `fockEnergy`. -/
theorem fockEnergy_def {R : Type u} (f₀ : Equiv.Perm R) (α₀ : R) (m : ℕ) :
    fockEnergy f₀ α₀ m = (f₀ ^ (m : ℤ)) α₀ := by
  rfl

/-- Ground-state energy evaluation `fockEnergy f₀ α₀ 0 = α₀`. -/
@[simp, grind =] theorem fockEnergy_zero {R : Type u} (f₀ : Equiv.Perm R) (α₀ : R) :
    fockEnergy f₀ α₀ 0 = α₀ := by
  simp [fockEnergy_def]

variable {R : Type u} [CommRing R]

/-- The $m$-th number basis ket $|m\rangle \in \mathbb{N} \to_0 R$ in Fock space. -/
noncomputable def fockKet (m : ℕ) : ℕ →₀ R :=
  Finsupp.single m 1

/-- Definitional unfolding of `fockKet`. -/
theorem fockKet_def (m : ℕ) : (fockKet m : ℕ →₀ R) = Finsupp.single m 1 := by
  rfl

/-- Coordinate evaluation of `fockKet m` at index `m`. -/
@[simp, grind =] theorem fockKet_apply_self (m : ℕ) : (fockKet m : ℕ →₀ R) m = 1 := by
  simp [fockKet_def]

/-- Linear endomorphism on $\mathbb{N} \to_0 R$ sending each basis ket $|m\rangle$ to `g m`. -/
noncomputable def fockOpOfSeq (g : ℕ → ℕ →₀ R) : Module.End R (ℕ →₀ R) :=
  Finsupp.lsum R fun m ↦ LinearMap.toSpanSingleton R (ℕ →₀ R) (g m)

/-- Definitional unfolding of `fockOpOfSeq`. -/
theorem fockOpOfSeq_def (g : ℕ → ℕ →₀ R) :
    fockOpOfSeq g = Finsupp.lsum R fun m ↦ LinearMap.toSpanSingleton R (ℕ →₀ R) (g m) := by
  rfl

/-- Action of `fockOpOfSeq g` on the basis ket $|m\rangle$. -/
@[simp, grind =] theorem fockOpOfSeq_apply_ket (g : ℕ → ℕ →₀ R) (m : ℕ) :
    fockOpOfSeq g (fockKet m) = g m := by
  simp [fockOpOfSeq_def, fockKet_def]

/-- Extensionality of Fock space endomorphisms via their action on basis kets $|m\rangle$. -/
theorem fockOpOfSeq_ext {T₁ T₂ : Module.End R (ℕ →₀ R)}
    (h : ∀ m : ℕ, T₁ (fockKet m) = T₂ (fockKet m)) : T₁ = T₂ := by
  refine LinearMap.ext fun v ↦ ?_
  induction v using Finsupp.induction with
  | zero => simp
  | single_add m c u _ _ ih =>
    have hsingle : Finsupp.single m c = c • (fockKet m : ℕ →₀ R) := by
      simp [fockKet_def, Finsupp.smul_single]
    rw [map_add, map_add, hsingle, map_smul, map_smul, h m, ih]

/-- Diagonal Hamiltonian $H |m\rangle = \alpha_m |m\rangle$ on $\mathbb{N} \to_0 R$. -/
noncomputable def fockH (f₀ : Equiv.Perm R) (α₀ : R) : Module.End R (ℕ →₀ R) :=
  fockOpOfSeq fun m ↦ fockEnergy f₀ α₀ m • fockKet m

/-- Definitional unfolding of `fockH`. -/
theorem fockH_def (f₀ : Equiv.Perm R) (α₀ : R) :
    fockH f₀ α₀ = fockOpOfSeq fun m ↦ fockEnergy f₀ α₀ m • fockKet m := by
  rfl

/-- Eigenvalue action $H |m\rangle = \alpha_m |m\rangle$ of `fockH` on $|m\rangle$. -/
@[simp, grind =] theorem fockH_apply_ket (f₀ : Equiv.Perm R) (α₀ : R) (m : ℕ) :
    fockH f₀ α₀ (fockKet m) = fockEnergy f₀ α₀ m • fockKet m :=
  fockOpOfSeq_apply_ket _ m

/-- Diagonal-entry transformation map on Fock space endomorphisms preserving all off-diagonal
matrix elements while applying $f_0$ to each diagonal entry. -/
noncomputable def fockDiagMap (f₀ : Equiv.Perm R) (T : Module.End R (ℕ →₀ R)) :
    Module.End R (ℕ →₀ R) :=
  fockOpOfSeq fun m ↦
    T (fockKet m) + (f₀ ((T (fockKet m)) m) - (T (fockKet m)) m) • fockKet m

/-- Definitional unfolding of `fockDiagMap`. -/
theorem fockDiagMap_def (f₀ : Equiv.Perm R) (T : Module.End R (ℕ →₀ R)) :
    fockDiagMap f₀ T =
      fockOpOfSeq fun m ↦
        T (fockKet m) + (f₀ ((T (fockKet m)) m) - (T (fockKet m)) m) • fockKet m := by
  rfl

/-- Action of `fockDiagMap f₀ T` on $|m\rangle$. -/
theorem fockDiagMap_apply_ket (f₀ : Equiv.Perm R) (T : Module.End R (ℕ →₀ R)) (m : ℕ) :
    fockDiagMap f₀ T (fockKet m) =
      T (fockKet m) + (f₀ ((T (fockKet m)) m) - (T (fockKet m)) m) • fockKet m :=
  fockOpOfSeq_apply_ket _ m

/-- Diagonal matrix element of `fockDiagMap f₀ T` at index `m`. -/
theorem fockDiagMap_apply_ket_self (f₀ : Equiv.Perm R) (T : Module.End R (ℕ →₀ R)) (m : ℕ) :
    (fockDiagMap f₀ T (fockKet m)) m = f₀ ((T (fockKet m)) m) := by
  rw [fockDiagMap_apply_ket]
  simp [fockKet_def]

/-- Permutation on Fock space endomorphisms induced by $f_0$ on diagonal entries. -/
noncomputable def fockShiftPerm (f₀ : Equiv.Perm R) : Equiv.Perm (Module.End R (ℕ →₀ R)) where
  toFun := fockDiagMap f₀
  invFun := fockDiagMap f₀.symm
  left_inv T := by
    refine fockOpOfSeq_ext fun m ↦ ?_
    rw [fockDiagMap_apply_ket, fockDiagMap_apply_ket_self, fockDiagMap_apply_ket]
    simp [add_assoc, ← add_smul]
  right_inv T := by
    refine fockOpOfSeq_ext fun m ↦ ?_
    rw [fockDiagMap_apply_ket, fockDiagMap_apply_ket_self, fockDiagMap_apply_ket]
    simp [add_assoc, ← add_smul]

/-- Forward application of `fockShiftPerm`. -/
@[simp, grind =] theorem fockShiftPerm_apply (f₀ : Equiv.Perm R) (T : Module.End R (ℕ →₀ R)) :
    fockShiftPerm f₀ T = fockDiagMap f₀ T := by
  rfl

/-- Inverse application of `fockShiftPerm`. -/
@[simp, grind =] theorem fockShiftPerm_symm_apply (f₀ : Equiv.Perm R)
    (T : Module.End R (ℕ →₀ R)) :
    (fockShiftPerm f₀).symm T = fockDiagMap f₀.symm T := by
  rfl

private lemma fockDiagMap_smul_ket (f₀ : Equiv.Perm R) {T : Module.End R (ℕ →₀ R)} {c : R} {m : ℕ}
    (hT : T (fockKet m) = c • fockKet m) :
    fockDiagMap f₀ T (fockKet m) = f₀ c • fockKet m := by
  rw [fockDiagMap_apply_ket, hT]
  simp only [fockKet_def, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same,
    ← Finsupp.single_add]
  congr 1
  ring

/-- Integer powers of `fockShiftPerm f₀` shift the energy eigenvalues of `fockH f₀ α₀`:
$(f^j(H)) |m\rangle = f_0^{m+j}(\alpha_0) |m\rangle$. -/
theorem fockShiftPerm_zpow_H_apply_ket (f₀ : Equiv.Perm R) (α₀ : R) (j : ℤ) (m : ℕ) :
    ((fockShiftPerm f₀ ^ j) (fockH f₀ α₀)) (fockKet m) =
      ((f₀ ^ ((m : ℤ) + j)) α₀) • fockKet m := by
  induction j using Int.induction_on with
  | zero =>
    simp [fockEnergy_def]
  | succ n ih =>
    have hexp : (n : ℤ) + 1 = 1 + (n : ℤ) := add_comm _ _
    rw [hexp, zpow_add, zpow_one, Equiv.Perm.mul_apply, fockShiftPerm_apply,
      fockDiagMap_smul_ket f₀ ih]
    have hidx : (1 : ℤ) + ((m : ℤ) + (n : ℤ)) = (m : ℤ) + ((1 : ℤ) + (n : ℤ)) := by omega
    have hstep : f₀ ((f₀ ^ ((m : ℤ) + (n : ℤ))) α₀) =
        (f₀ ^ ((m : ℤ) + ((1 : ℤ) + (n : ℤ)))) α₀ := by
      calc
        f₀ ((f₀ ^ ((m : ℤ) + (n : ℤ))) α₀)
            = (f₀ ^ (1 : ℤ)) ((f₀ ^ ((m : ℤ) + (n : ℤ))) α₀) := by rw [zpow_one]
        _ = (f₀ ^ ((1 : ℤ) + ((m : ℤ) + (n : ℤ)))) α₀ := by
            rw [← Equiv.Perm.mul_apply, ← zpow_add]
        _ = (f₀ ^ ((m : ℤ) + ((1 : ℤ) + (n : ℤ)))) α₀ := by rw [hidx]
    rw [hstep]
  | pred n ih =>
    have hexp : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by omega
    have hinv : fockShiftPerm f₀ ^ (-1 : ℤ) = (fockShiftPerm f₀).symm := zpow_neg_one _
    rw [hexp, zpow_add, Equiv.Perm.mul_apply, hinv, fockShiftPerm_symm_apply,
      fockDiagMap_smul_ket f₀.symm ih]
    have hidx : (-1 : ℤ) + ((m : ℤ) + -(n : ℤ)) = (m : ℤ) + ((-1 : ℤ) + -(n : ℤ)) := by omega
    have hstep : f₀.symm ((f₀ ^ ((m : ℤ) + -(n : ℤ))) α₀) =
        (f₀ ^ ((m : ℤ) + ((-1 : ℤ) + -(n : ℤ)))) α₀ := by
      calc
        f₀.symm ((f₀ ^ ((m : ℤ) + -(n : ℤ))) α₀)
            = (f₀ ^ (-1 : ℤ)) ((f₀ ^ ((m : ℤ) + -(n : ℤ))) α₀) := by rw [zpow_neg_one]; rfl
        _ = (f₀ ^ ((-1 : ℤ) + ((m : ℤ) + -(n : ℤ)))) α₀ := by
            rw [← Equiv.Perm.mul_apply, ← zpow_add]
        _ = (f₀ ^ ((m : ℤ) + ((-1 : ℤ) + -(n : ℤ)))) α₀ := by rw [hidx]
    rw [hstep]

private lemma fockNumberOp_apply_ket_of_weights (f₀ : Equiv.Perm R) (α₀ : R)
    {a aDag : Module.End R (ℕ →₀ R)} {u v : ℕ → R}
    (ha0 : a (fockKet 0) = 0)
    (has : ∀ m : ℕ, a (fockKet (m + 1)) = u m • fockKet m)
    (hd : ∀ m : ℕ, aDag (fockKet m) = v m • fockKet (m + 1))
    (huv : ∀ m : ℕ, v m * u m = quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀) (m : ℕ) :
    (aDag * a) (fockKet m) = quantumOpFirst f₀ (m : ℤ) α₀ • fockKet m := by
  cases m with
  | zero =>
    rw [mul_apply_eq_comp, ha0, map_zero, Int.ofNat_zero, quantumOpFirst_zero, zero_smul]
  | succ m =>
    rw [mul_apply_eq_comp, has m, map_smul, hd m, smul_smul, mul_comm, huv m]

private lemma isGenHeisenbergTriple_of_weights (f₀ : Equiv.Perm R) (α₀ : R)
    {a aDag : Module.End R (ℕ →₀ R)} {u v : ℕ → R}
    (ha0 : a (fockKet 0) = 0)
    (has : ∀ m : ℕ, a (fockKet (m + 1)) = u m • fockKet m)
    (hd : ∀ m : ℕ, aDag (fockKet m) = v m • fockKet (m + 1))
    (huv : ∀ m : ℕ, v m * u m = quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀) :
    IsGenHeisenbergTriple a aDag (fockH f₀ α₀) (fockShiftPerm f₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    refine fockOpOfSeq_ext fun m ↦ ?_
    cases m with
    | zero =>
      rw [mul_apply_eq_comp, fockShiftPerm_zpow_H_apply_ket, map_smul, ha0, smul_zero,
        mul_apply_eq_comp, ha0, map_zero]
    | succ m =>
      have hidx : ((m + 1 : ℕ) : ℤ) + j = (m : ℤ) + (j + 1) := by omega
      rw [mul_apply_eq_comp, fockShiftPerm_zpow_H_apply_ket, map_smul, has m,
        mul_apply_eq_comp, has m, map_smul, fockShiftPerm_zpow_H_apply_ket, smul_smul,
        smul_smul, mul_comm, hidx]
  · intro j
    refine fockOpOfSeq_ext fun m ↦ ?_
    have hidx : ((m + 1 : ℕ) : ℤ) + j = (m : ℤ) + (j + 1) := by omega
    rw [mul_apply_eq_comp, hd m, map_smul, fockShiftPerm_zpow_H_apply_ket,
      mul_apply_eq_comp, fockShiftPerm_zpow_H_apply_ket, map_smul, hd m, smul_smul, smul_smul,
      mul_comm, hidx]
  · refine fockOpOfSeq_ext fun m ↦ ?_
    have haaDag : (a * aDag) (fockKet m) =
        quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀ • fockKet m := by
      rw [mul_apply_eq_comp, hd m, map_smul, has m, smul_smul, huv m]
    have haDaga : (aDag * a) (fockKet m) = quantumOpFirst f₀ (m : ℤ) α₀ • fockKet m :=
      fockNumberOp_apply_ket_of_weights f₀ α₀ ha0 has hd huv m
    have hfH : fockShiftPerm f₀ (fockH f₀ α₀) (fockKet m) =
        ((f₀ ^ ((m : ℤ) + 1)) α₀) • fockKet m := by
      simpa using fockShiftPerm_zpow_H_apply_ket f₀ α₀ 1 m
    rw [LinearMap.sub_apply, haaDag, haDaga, ← sub_smul, LinearMap.sub_apply, hfH,
      fockH_apply_ket, fockEnergy_def, ← sub_smul]
    congr 1
    rw [quantumOpFirst_def, quantumOpFirst_def, Nat.cast_succ]
    abel
  · intro j k
    refine fockOpOfSeq_ext fun m ↦ ?_
    simp only [mul_apply_eq_comp, fockShiftPerm_zpow_H_apply_ket, map_smul, smul_smul, mul_comm]

/-- Algebraic Fock-space annihilation operator $a |0\rangle = 0$, $a |m+1\rangle = |m\rangle$. -/
noncomputable def fockAlgA : Module.End R (ℕ →₀ R) :=
  fockOpOfSeq fun m ↦ match m with
    | 0 => 0
    | m + 1 => fockKet m

/-- Definitional unfolding of `fockAlgA`. -/
theorem fockAlgA_def :
    (fockAlgA : Module.End R (ℕ →₀ R)) =
      fockOpOfSeq fun m ↦ match m with
        | 0 => 0
        | m + 1 => fockKet m := by
  rfl

/-- Algebraic Fock-space creation operator
$a^\dagger |m\rangle = [m+1]_{f_0}(\alpha_0) |m+1\rangle$. -/
noncomputable def fockAlgADag (f₀ : Equiv.Perm R) (α₀ : R) : Module.End R (ℕ →₀ R) :=
  fockOpOfSeq fun m ↦ quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀ • fockKet (m + 1)

/-- Definitional unfolding of `fockAlgADag`. -/
theorem fockAlgADag_def (f₀ : Equiv.Perm R) (α₀ : R) :
    fockAlgADag f₀ α₀ =
      fockOpOfSeq fun m ↦ quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀ • fockKet (m + 1) := by
  rfl

/-- Vacuum annihilation `fockAlgA |0⟩ = 0`. -/
@[simp, grind =] theorem fockAlgA_apply_zero :
    (fockAlgA : Module.End R (ℕ →₀ R)) (fockKet 0) = 0 :=
  fockOpOfSeq_apply_ket _ 0

/-- Step annihilation `fockAlgA |m+1⟩ = |m⟩`. -/
@[simp, grind =] theorem fockAlgA_apply_succ (m : ℕ) :
    (fockAlgA : Module.End R (ℕ →₀ R)) (fockKet (m + 1)) = fockKet m :=
  fockOpOfSeq_apply_ket _ (m + 1)

/-- Creation action `fockAlgADag f₀ α₀ |m⟩ = [m+1]_{f₀}(α₀) |m+1⟩`. -/
@[simp, grind =] theorem fockAlgADag_apply_ket (f₀ : Equiv.Perm R) (α₀ : R) (m : ℕ) :
    fockAlgADag f₀ α₀ (fockKet m) = quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀ • fockKet (m + 1) :=
  fockOpOfSeq_apply_ket _ m

/-- Number operator eigenvalue on the algebraic Fock space:
$a^\dagger a |m\rangle = [m]_{f_0}(\alpha_0) |m\rangle$. -/
theorem fockAlgNumberOp_apply_ket (f₀ : Equiv.Perm R) (α₀ : R) (m : ℕ) :
    (fockAlgADag f₀ α₀ * (fockAlgA : Module.End R (ℕ →₀ R))) (fockKet m) =
      quantumOpFirst f₀ (m : ℤ) α₀ • fockKet m :=
  fockNumberOp_apply_ket_of_weights f₀ α₀ fockAlgA_apply_zero
    (fun k ↦ by simp) (fockAlgADag_apply_ket f₀ α₀) (fun k ↦ mul_one _) m

/-- The algebraic Fock-space operators satisfy `IsGenHeisenbergTriple` for every commutative ring
$R$, permutation $f_0$, and ground-state energy $\alpha_0$. -/
theorem isGenHeisenbergTriple_fockAlg (f₀ : Equiv.Perm R) (α₀ : R) :
    IsGenHeisenbergTriple (fockAlgA : Module.End R (ℕ →₀ R))
      (fockAlgADag f₀ α₀) (fockH f₀ α₀) (fockShiftPerm f₀) :=
  isGenHeisenbergTriple_of_weights f₀ α₀ fockAlgA_apply_zero
    (fun k ↦ by simp) (fockAlgADag_apply_ket f₀ α₀) (fun k ↦ mul_one _)

/-- Generalized quantum falling factorial
$[m]_{f_0, n}(\alpha_0) = \prod_{l=0}^{n-1} [m - l]_{f_0}(\alpha_0)$. -/
def genQuantumFallingFactorial (f₀ : Equiv.Perm R) (α₀ : R) (m n : ℕ) : R :=
  ∏ l ∈ Finset.range n, quantumOpFirst f₀ ((m : ℤ) - (l : ℤ)) α₀

/-- Definitional unfolding of `genQuantumFallingFactorial`. -/
theorem genQuantumFallingFactorial_def (f₀ : Equiv.Perm R) (α₀ : R) (m n : ℕ) :
    genQuantumFallingFactorial f₀ α₀ m n =
      ∏ l ∈ Finset.range n, quantumOpFirst f₀ ((m : ℤ) - (l : ℤ)) α₀ := by
  rfl

/-- Base value $[m]_{f_0, 0}(\alpha_0) = 1$. -/
@[simp, grind =] theorem genQuantumFallingFactorial_zero (f₀ : Equiv.Perm R) (α₀ : R) (m : ℕ) :
    genQuantumFallingFactorial f₀ α₀ m 0 = 1 := by
  simp [genQuantumFallingFactorial_def]

/-- Right-factor recurrence
$[m]_{f_0, n+1}(\alpha_0) = [m]_{f_0, n}(\alpha_0) [m - n]_{f_0}(\alpha_0)$. -/
theorem genQuantumFallingFactorial_succ (f₀ : Equiv.Perm R) (α₀ : R) (m n : ℕ) :
    genQuantumFallingFactorial f₀ α₀ m (n + 1) =
      genQuantumFallingFactorial f₀ α₀ m n * quantumOpFirst f₀ ((m : ℤ) - (n : ℤ)) α₀ := by
  simp [genQuantumFallingFactorial_def, Finset.prod_range_succ]

private lemma normalOrder_apply_ket_of_weights (f₀ : Equiv.Perm R) (α₀ : R)
    {a aDag : Module.End R (ℕ →₀ R)} {u v : ℕ → R}
    (ha0 : a (fockKet 0) = 0)
    (has : ∀ m : ℕ, a (fockKet (m + 1)) = u m • fockKet m)
    (hd : ∀ m : ℕ, aDag (fockKet m) = v m • fockKet (m + 1))
    (huv : ∀ m : ℕ, v m * u m = quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀) (m n : ℕ) :
    (aDag ^ n * a ^ n) (fockKet m) = genQuantumFallingFactorial f₀ α₀ m n • fockKet m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero =>
      rw [pow_succ a n, ← mul_assoc, mul_apply_eq_comp, ha0, map_zero,
        genQuantumFallingFactorial_def, Finset.prod_range_succ']
      simp
    | succ m =>
      have hstep : (aDag ^ (n + 1) * a ^ (n + 1)) (fockKet (m + 1)) =
          u m • aDag ((aDag ^ n * a ^ n) (fockKet m)) := by
        have hmul : aDag ^ (n + 1) * a ^ (n + 1) = (aDag * (aDag ^ n * a ^ n)) * a := by
          rw [pow_succ' aDag n, pow_succ a n]
          simp only [mul_assoc]
        rw [hmul, mul_apply_eq_comp, has m, map_smul, mul_apply_eq_comp]
      have hcomm : u m * genQuantumFallingFactorial f₀ α₀ m n * v m =
          (v m * u m) * genQuantumFallingFactorial f₀ α₀ m n := by ring
      rw [hstep, ih m, map_smul, hd m, smul_smul, smul_smul, hcomm, huv m,
        genQuantumFallingFactorial_def, genQuantumFallingFactorial_def, Finset.prod_range_succ']
      congr 1
      simp only [Nat.cast_zero, sub_zero, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hidx : ((m + 1 : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) = (m : ℤ) - (l : ℤ) := by omega
      rw [hidx]

private lemma degFallingFactorial_apply_eigenket {T : Module.End R (ℕ →₀ R)} {c : R} {m : ℕ}
    (hT : T (fockKet m) = c • fockKet m) (lam : R) (k : ℕ) :
    degFallingFactorial T k (algebraMap R (Module.End R (ℕ →₀ R)) lam) (fockKet m) =
      degenerateDescFactorial lam c k • fockKet m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degFallingFactorial_succ_left_algebraMap, mul_apply_eq_comp, ih, map_smul,
      LinearMap.sub_apply, hT, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, ← sub_smul, smul_smul, degenerateDescFactorial_succ, mul_comm]

end AlgebraicFockSpace

/-! ### Real square-root Fock space representation and non-vacuity witnesses -/

section RealFockSpace

/-- Real Fock-space annihilation operator
$a |m\rangle = \sqrt{[m]_{f_0}(\alpha_0)} |m-1\rangle$ ($m \ge 1$) and $a |0\rangle = 0$. -/
noncomputable def fockRealA (f₀ : Equiv.Perm ℝ) (α₀ : ℝ) : Module.End ℝ (ℕ →₀ ℝ) :=
  fockOpOfSeq fun m ↦ match m with
    | 0 => 0
    | m + 1 => Real.sqrt (quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀) • fockKet m

/-- Definitional unfolding of `fockRealA`. -/
theorem fockRealA_def (f₀ : Equiv.Perm ℝ) (α₀ : ℝ) :
    fockRealA f₀ α₀ =
      fockOpOfSeq fun m ↦ match m with
        | 0 => 0
        | m + 1 => Real.sqrt (quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀) • fockKet m := by
  rfl

/-- Real Fock-space creation operator
$a^\dagger |m\rangle = \sqrt{[m+1]_{f_0}(\alpha_0)} |m+1\rangle$. -/
noncomputable def fockRealADag (f₀ : Equiv.Perm ℝ) (α₀ : ℝ) : Module.End ℝ (ℕ →₀ ℝ) :=
  fockOpOfSeq fun m ↦ Real.sqrt (quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀) • fockKet (m + 1)

/-- Definitional unfolding of `fockRealADag`. -/
theorem fockRealADag_def (f₀ : Equiv.Perm ℝ) (α₀ : ℝ) :
    fockRealADag f₀ α₀ =
      fockOpOfSeq fun m ↦
        Real.sqrt (quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀) • fockKet (m + 1) := by
  rfl

/-- Vacuum annihilation `fockRealA f₀ α₀ |0⟩ = 0`. -/
@[simp, grind =] theorem fockRealA_apply_zero (f₀ : Equiv.Perm ℝ) (α₀ : ℝ) :
    fockRealA f₀ α₀ (fockKet 0) = 0 :=
  fockOpOfSeq_apply_ket _ 0

/-- Step annihilation `fockRealA f₀ α₀ |m+1⟩ = √([m+1]_{f₀}(α₀)) |m⟩`. -/
@[simp, grind =] theorem fockRealA_apply_succ (f₀ : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    fockRealA f₀ α₀ (fockKet (m + 1)) =
      Real.sqrt (quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀) • fockKet m :=
  fockOpOfSeq_apply_ket _ (m + 1)

/-- Creation action `fockRealADag f₀ α₀ |m⟩ = √([m+1]_{f₀}(α₀)) |m+1⟩`. -/
@[simp, grind =] theorem fockRealADag_apply_ket (f₀ : Equiv.Perm ℝ) (α₀ : ℝ) (m : ℕ) :
    fockRealADag f₀ α₀ (fockKet m) =
      Real.sqrt (quantumOpFirst f₀ ((m + 1 : ℕ) : ℤ) α₀) • fockKet (m + 1) :=
  fockOpOfSeq_apply_ket _ m

/-- Real Fock-space number operator eigenvalue
$a^\dagger a |m\rangle = [m]_{f_0}(\alpha_0) |m\rangle$ under nonnegativity of
$[m]_{f_0}(\alpha_0)$. -/
theorem fockRealNumberOp_apply_ket (f₀ : Equiv.Perm ℝ) (α₀ : ℝ)
    (hpos : ∀ m : ℕ, 0 ≤ quantumOpFirst f₀ (m : ℤ) α₀) (m : ℕ) :
    (fockRealADag f₀ α₀ * fockRealA f₀ α₀) (fockKet m) =
      quantumOpFirst f₀ (m : ℤ) α₀ • fockKet m :=
  fockNumberOp_apply_ket_of_weights f₀ α₀ (fockRealA_apply_zero f₀ α₀)
    (fockRealA_apply_succ f₀ α₀) (fockRealADag_apply_ket f₀ α₀)
    (fun k ↦ Real.mul_self_sqrt (hpos (k + 1))) m

/-- The real square-root Fock space operators satisfy `IsGenHeisenbergTriple` whenever
$[m]_{f_0}(\alpha_0) \ge 0$ for all $m \in \mathbb{N}$. -/
theorem isGenHeisenbergTriple_fockReal (f₀ : Equiv.Perm ℝ) (α₀ : ℝ)
    (hpos : ∀ m : ℕ, 0 ≤ quantumOpFirst f₀ (m : ℤ) α₀) :
    IsGenHeisenbergTriple (fockRealA f₀ α₀) (fockRealADag f₀ α₀)
      (fockH f₀ α₀) (fockShiftPerm f₀) :=
  isGenHeisenbergTriple_of_weights f₀ α₀ (fockRealA_apply_zero f₀ α₀)
    (fockRealA_apply_succ f₀ α₀) (fockRealADag_apply_ket f₀ α₀)
    (fun k ↦ Real.mul_self_sqrt (hpos (k + 1)))

/-- Action of $(a^\dagger)^n a^n$ on $|m\rangle$ in the real square-root Fock representation:
$(a^\dagger)^n a^n |m\rangle = [m]_{f_0, n}(\alpha_0) |m\rangle$. -/
theorem fockReal_normalOrder_apply_ket (f₀ : Equiv.Perm ℝ) (α₀ : ℝ)
    (hpos : ∀ m : ℕ, 0 ≤ quantumOpFirst f₀ (m : ℤ) α₀) (m n : ℕ) :
    ((fockRealADag f₀ α₀) ^ n * (fockRealA f₀ α₀) ^ n) (fockKet m) =
      genQuantumFallingFactorial f₀ α₀ m n • fockKet m :=
  normalOrder_apply_ket_of_weights f₀ α₀ (fockRealA_apply_zero f₀ α₀)
    (fockRealA_apply_succ f₀ α₀) (fockRealADag_apply_ket f₀ α₀)
    (fun k ↦ Real.mul_self_sqrt (hpos (k + 1))) m n

/-- Action of $(a^\dagger a)_{k, \lambda}$ on $|m\rangle$ in the real square-root Fock
representation: $(a^\dagger a)_{k, \lambda} |m\rangle = ([m]_{f_0}(\alpha_0))_{k, \lambda}
|m\rangle$. -/
theorem fockReal_degFallingFactorial_apply_ket (f₀ : Equiv.Perm ℝ) (α₀ lam : ℝ)
    (hpos : ∀ m : ℕ, 0 ≤ quantumOpFirst f₀ (m : ℤ) α₀) (m k : ℕ) :
    degFallingFactorial (fockRealADag f₀ α₀ * fockRealA f₀ α₀) k
        (algebraMap ℝ (Module.End ℝ (ℕ →₀ ℝ)) lam) (fockKet m) =
      degenerateDescFactorial lam (quantumOpFirst f₀ (m : ℤ) α₀) k • fockKet m :=
  degFallingFactorial_apply_eigenket (fockRealNumberOp_apply_ket f₀ α₀ hpos m) lam k

/-- Infinite-dimensional non-vacuity witness for the standard real Heisenberg Fock space
($f_0(x) = x + 1$, $\alpha_0 = 0$) on $\mathbb{N} \to_0 \mathbb{R}$. -/
theorem exists_fockReal_heisenberg_witness :
    ∃ (a aDag H : Module.End ℝ (ℕ →₀ ℝ)) (f : Equiv.Perm (Module.End ℝ (ℕ →₀ ℝ))),
      IsGenHeisenbergTriple a aDag H f ∧ H (fockKet 0) = 0 ∧ H (fockKet 1) = fockKet 1 := by
  let f₀ : Equiv.Perm ℝ := Equiv.addRight (1 : ℝ)
  have hpos : ∀ m : ℕ, 0 ≤ quantumOpFirst f₀ (m : ℤ) (0 : ℝ) := fun m ↦ by
    simp [f₀]
  refine ⟨fockRealA f₀ 0, fockRealADag f₀ 0, fockH f₀ 0, fockShiftPerm f₀,
    isGenHeisenbergTriple_fockReal f₀ 0 hpos, ?_, ?_⟩
  · simp [fockH_apply_ket, fockEnergy_def]
  · simp [fockH_apply_ket, fockEnergy_def, f₀]

/-- Infinite-dimensional non-vacuity witness for a genuinely nonlinear $q$-deformed generalized
Heisenberg algebra ($f_0(x) = 2x + 1$ with inverse $(y - 1) / 2$ and $\alpha_0 = 0$) on the real
square-root Fock space $\mathbb{N} \to_0 \mathbb{R}$, satisfying $[m]_{f_0}(0) = 2^m - 1 \ge 0$
and $[2]_{f_0}(0) = 3 \ne 2$. -/
theorem exists_fockReal_nonlinear_heisenberg_witness :
    ∃ f₀ : Equiv.Perm ℝ,
      f₀ ≠ Equiv.addRight (1 : ℝ) ∧
      (∀ m : ℕ, quantumOpFirst f₀ (m : ℤ) (0 : ℝ) = (2 : ℝ) ^ m - 1 ∧
        0 ≤ quantumOpFirst f₀ (m : ℤ) (0 : ℝ)) ∧
      IsGenHeisenbergTriple (fockRealA f₀ 0) (fockRealADag f₀ 0)
        (fockH f₀ 0) (fockShiftPerm f₀) ∧
      quantumOpFirst f₀ 2 (0 : ℝ) = 3 ∧
      quantumOpFirst f₀ 2 (0 : ℝ) ≠ 2 ∧
      (fockRealADag f₀ 0 * fockRealA f₀ 0) (fockKet 2) = (3 : ℝ) • fockKet 2 ∧
      (fockRealADag f₀ 0 * fockRealA f₀ 0) (fockKet 2) ≠ (2 : ℝ) • fockKet 2 := by
  let f₀ : Equiv.Perm ℝ :=
    { toFun := fun x ↦ 2 * x + 1
      invFun := fun y ↦ (y - 1) / 2
      left_inv := fun x ↦ by ring
      right_inv := fun y ↦ by ring }
  have hzpow : ∀ m : ℕ, (f₀ ^ (m : ℤ)) (0 : ℝ) = (2 : ℝ) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
      change 2 * ((2 : ℝ) ^ m - 1) + 1 = (2 : ℝ) ^ (m + 1) - 1
      ring
  have hq : ∀ m : ℕ, quantumOpFirst f₀ (m : ℤ) (0 : ℝ) = (2 : ℝ) ^ m - 1 := fun m ↦ by
    rw [quantumOpFirst_def, hzpow m, sub_zero]
  have hpos : ∀ m : ℕ, 0 ≤ quantumOpFirst f₀ (m : ℤ) (0 : ℝ) := fun m ↦ by
    rw [hq m, sub_nonneg]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hne : f₀ ≠ Equiv.addRight (1 : ℝ) := by
    intro heq
    have hval := congrArg (fun g : Equiv.Perm ℝ ↦ g 1) heq
    change (2 : ℝ) * 1 + 1 = 1 + 1 at hval
    norm_num at hval
  have hq2 : quantumOpFirst f₀ 2 (0 : ℝ) = 3 := by
    simpa [Nat.cast_ofNat] using (hq 2).trans (by norm_num)
  have hnum2 : (fockRealADag f₀ 0 * fockRealA f₀ 0) (fockKet 2) = (3 : ℝ) • fockKet 2 := by
    simpa [hq2] using fockRealNumberOp_apply_ket f₀ 0 hpos 2
  refine ⟨f₀, hne, fun m ↦ ⟨hq m, hpos m⟩, isGenHeisenbergTriple_fockReal f₀ 0 hpos,
    hq2, by rw [hq2]; norm_num, hnum2, ?_⟩
  rw [hnum2]
  intro hket
  have hcoord := congrArg (fun v : ℕ →₀ ℝ ↦ v 2) hket
  simp only [Finsupp.smul_apply, fockKet_apply_self, smul_eq_mul, mul_one] at hcoord
  norm_num at hcoord

end RealFockSpace

/-! ### Eigenvalue identities, counterexamples, and Fock-state shifting -/

section EigenvalueIdentities

universe u

variable {R : Type u} [CommRing R]

/-- Action of $(a^\dagger)^n a^n$ on $|m\rangle$ in the algebraic Fock representation:
$(a^\dagger)^n a^n |m\rangle = [m]_{f_0, n}(\alpha_0) |m\rangle$. -/
theorem fockAlg_normalOrder_apply_ket (f₀ : Equiv.Perm R) (α₀ : R) (m n : ℕ) :
    ((fockAlgADag f₀ α₀) ^ n * (fockAlgA : Module.End R (ℕ →₀ R)) ^ n) (fockKet m) =
      genQuantumFallingFactorial f₀ α₀ m n • fockKet m :=
  normalOrder_apply_ket_of_weights f₀ α₀ fockAlgA_apply_zero
    (fun k ↦ by simp) (fockAlgADag_apply_ket f₀ α₀) (fun k ↦ mul_one _) m n

/-- Action of $(a^\dagger a)_{k, \lambda}$ on $|m\rangle$ in the algebraic Fock representation:
$(a^\dagger a)_{k, \lambda} |m\rangle = ([m]_{f_0}(\alpha_0))_{k, \lambda} |m\rangle$. -/
theorem fockAlg_degFallingFactorial_apply_ket (f₀ : Equiv.Perm R) (α₀ lam : R) (m k : ℕ) :
    degFallingFactorial (fockAlgADag f₀ α₀ * (fockAlgA : Module.End R (ℕ →₀ R))) k
        (algebraMap R (Module.End R (ℕ →₀ R)) lam) (fockKet m) =
      degenerateDescFactorial lam (quantumOpFirst f₀ (m : ℤ) α₀) k • fockKet m :=
  degFallingFactorial_apply_eigenket (fockAlgNumberOp_apply_ket f₀ α₀ m) lam k

/-- Eigenvalue action of $S_{f,\lambda}(n, k, f^j(H))$ on $|m\rangle$:
$S_{f,\lambda}(n, k, f^j(H)) |m\rangle = S_{f_0,\lambda}(n, k, f_0^{m+j}(\alpha_0)) |m\rangle$. -/
theorem fockAlg_degGenStirlingFirst_apply_ket (f₀ : Equiv.Perm R) (α₀ lam : R)
    (n k m : ℕ) (j : ℤ) :
    degGenStirlingFirst (fockShiftPerm f₀) lam n k
        ((fockShiftPerm f₀ ^ j) (fockH f₀ α₀)) (fockKet m) =
      degGenStirlingFirst f₀ lam n k ((f₀ ^ ((m : ℤ) + j)) α₀) • fockKet m := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hq : quantumOpSecond (fockShiftPerm f₀) (n : ℤ)
          ((fockShiftPerm f₀ ^ j) (fockH f₀ α₀)) (fockKet m) =
          quantumOpSecond f₀ (n : ℤ) ((f₀ ^ ((m : ℤ) + j)) α₀) • fockKet m := by
        have hidx : -(n : ℤ) + ((m : ℤ) + j) = (m : ℤ) + (-(n : ℤ) + j) := by omega
        rw [quantumOpSecond_eq_sub, quantumOpSecond_eq_sub, ← Equiv.Perm.mul_apply, ← zpow_add,
          ← Equiv.Perm.mul_apply, ← zpow_add, LinearMap.sub_apply, fockShiftPerm_zpow_H_apply_ket,
          fockShiftPerm_zpow_H_apply_ket, ← sub_smul, hidx]
      rw [degGenStirlingFirst_succ_succ, LinearMap.add_apply, mul_apply_eq_comp,
        ih k, ih (k + 1), map_smul, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, one_apply_eq_self, hq, ← sub_smul, smul_smul, ← add_smul,
        degGenStirlingFirst_succ_succ, Algebra.algebraMap_self, RingHom.id_apply]
      congr 1
      ring

/-- Fock-state expansion identity on $|m\rangle$:
$\left(\sum_{k=0}^n S_{f,\lambda}(n, k, H) ([m]_{f_0}(\alpha_0))_{k,\lambda}\right) |m\rangle =
[m]_{f_0, n}(\alpha_0) |m\rangle$. -/
theorem theorem_3_4_fock (f₀ : Equiv.Perm R) (α₀ lam : R) (m n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      degGenStirlingFirst (fockShiftPerm f₀) lam n k (fockH f₀ α₀) *
        algebraMap R (Module.End R (ℕ →₀ R))
          (degenerateDescFactorial lam (quantumOpFirst f₀ (m : ℤ) α₀) k)) (fockKet m) =
      genQuantumFallingFactorial f₀ α₀ m n • fockKet m := by
  have h1 := congrArg (fun T : Module.End R (ℕ →₀ R) ↦ T (fockKet m))
    (normalOrder_eq_sum_degGenStirlingFirst (isGenHeisenbergTriple_fockAlg f₀ α₀) lam n)
  rw [fockAlg_normalOrder_apply_ket, LinearMap.sum_apply] at h1
  rw [h1, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, fockAlg_degFallingFactorial_apply_ket,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]

/-- Real square-root Fock-state expansion identity on $|m\rangle$:
$\left(\sum_{k=0}^n S_{f,\lambda}(n, k, H) (a^\dagger a)_{k,\lambda}\right) |m\rangle =
[m]_{f_0, n}(\alpha_0) |m\rangle$ under nonnegativity of $[m]_{f_0}(\alpha_0)$. -/
theorem theorem_3_4_real_fock (f₀ : Equiv.Perm ℝ) (α₀ lam : ℝ)
    (hpos : ∀ m : ℕ, 0 ≤ quantumOpFirst f₀ (m : ℤ) α₀) (m n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      degGenStirlingFirst (fockShiftPerm f₀) lam n k (fockH f₀ α₀) *
        degFallingFactorial (fockRealADag f₀ α₀ * fockRealA f₀ α₀) k
          (algebraMap ℝ (Module.End ℝ (ℕ →₀ ℝ)) lam)) (fockKet m) =
      genQuantumFallingFactorial f₀ α₀ m n • fockKet m := by
  have h1 := congrArg (fun T : Module.End ℝ (ℕ →₀ ℝ) ↦ T (fockKet m))
    (normalOrder_eq_sum_degGenStirlingFirst (isGenHeisenbergTriple_fockReal f₀ α₀ hpos) lam n)
  rw [fockReal_normalOrder_apply_ket f₀ α₀ hpos] at h1
  exact h1.symm

private lemma fock_sum_stirling_smul_apply_ket (f₀ : Equiv.Perm R) (α₀ lam : R)
    (s n m : ℕ) (c : ℕ → R) :
    (∑ k ∈ Finset.range (s + 1),
      degGenStirlingFirst (fockShiftPerm f₀) lam n k (fockH f₀ α₀) *
        algebraMap R (Module.End R (ℕ →₀ R)) (c k)) (fockKet m) =
      (∑ k ∈ Finset.range (s + 1),
        degGenStirlingFirst f₀ lam n k ((f₀ ^ (m : ℤ)) α₀) * c k) • fockKet m := by
  rw [LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0 := fockAlg_degGenStirlingFirst_apply_ket f₀ α₀ lam n k m 0
  simp only [zpow_zero, Equiv.Perm.coe_one, id_eq, add_zero] at h0
  rw [mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    one_apply_eq_self, map_smul, h0, smul_smul, mul_comm]

/-- Scalar eigenvalue expansion of the generalized quantum falling factorial:
$[m]_{f_0, n}(\alpha_0) = \sum_{k=0}^n S_{f_0, \lambda}(n, k, f_0^m(\alpha_0))
([m]_{f_0}(\alpha_0))_{k, \lambda}$. -/
theorem theorem_3_4_scalar (f₀ : Equiv.Perm R) (α₀ lam : R) (m n : ℕ) :
    genQuantumFallingFactorial f₀ α₀ m n =
      ∑ k ∈ Finset.range (n + 1),
        degGenStirlingFirst f₀ lam n k ((f₀ ^ (m : ℤ)) α₀) *
          degenerateDescFactorial lam (quantumOpFirst f₀ (m : ℤ) α₀) k := by
  have h1 := theorem_3_4_fock f₀ α₀ lam m n
  rw [fock_sum_stirling_smul_apply_ket] at h1
  have hcoord := congrArg (fun v : ℕ →₀ R ↦ v m) h1
  simpa using hcoord.symm

private lemma printed_counterexample_eval :
    let f₀ : Equiv.Perm ℝ := Equiv.addRight (1 : ℝ)
    genQuantumFallingFactorial f₀ 0 1 2 = 0 ∧
      ∑ k ∈ Finset.range (1 + 1),
          degGenStirlingFirst f₀ (2 : ℝ) 2 k ((f₀ ^ (1 : ℤ)) 0) *
            degenerateDescFactorial (2 : ℝ) (quantumOpFirst f₀ (1 : ℤ) 0) 2 = -1 := by
  intro f₀
  have hq1 : quantumOpFirst f₀ (1 : ℤ) 0 = 1 := by
    simp [f₀]
  refine ⟨?_, ?_⟩
  · rw [genQuantumFallingFactorial_def, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]
    simp [hq1]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have hS0 : degGenStirlingFirst f₀ (2 : ℝ) 2 0 ((f₀ ^ (1 : ℤ)) 0) = 0 :=
      degGenStirlingFirst_succ_zero f₀ 2 1 _
    have hS1 : degGenStirlingFirst f₀ (2 : ℝ) 2 1 ((f₀ ^ (1 : ℤ)) 0) = 1 := by
      rw [degGenStirlingFirst_succ_succ, degGenStirlingFirst_self, degGenStirlingFirst_succ_zero]
      simp [f₀]
      norm_num
    have hF2 : degenerateDescFactorial (2 : ℝ) (quantumOpFirst f₀ (1 : ℤ) 0) 2 = -1 := by
      rw [hq1, degenerateDescFactorial_two]
      norm_num
    rw [hS0, hS1, hF2]
    norm_num

/-- Disproof over $\mathbb{R}$ of the unedited summation formula with upper limit $m$ and
factorial order $n$: at $f_0(x) = x + 1$, $\alpha_0 = 0$, $\lambda = 2$, $n = 2$, and $m = 1$,
$[1]_{f_0, 2}(0) = 0$ whereas $\sum_{k=0}^1 S_{f_0, 2}(2, k, f_0(0)) ([1]_{f_0}(0))_{2, 2} = -1$.
-/
theorem theorem_3_4_printed_counterexample :
    let f₀ : Equiv.Perm ℝ := Equiv.addRight (1 : ℝ)
    genQuantumFallingFactorial f₀ 0 1 2 ≠
      ∑ k ∈ Finset.range (1 + 1),
        degGenStirlingFirst f₀ (2 : ℝ) 2 k ((f₀ ^ (1 : ℤ)) 0) *
          degenerateDescFactorial (2 : ℝ) (quantumOpFirst f₀ (1 : ℤ) 0) 2 := by
  obtain ⟨hlhs, hrhs⟩ := printed_counterexample_eval
  intro f₀ heq
  change genQuantumFallingFactorial (Equiv.addRight (1 : ℝ)) 0 1 2 = _ at heq
  rw [hlhs, hrhs] at heq
  norm_num at heq

/-- Disproof on the real square-root Fock space of the unedited operator-ket formula at
$|1\rangle$: at $f_0(x) = x + 1$, $\alpha_0 = 0$, $\lambda = 2$, $n = 2$, and $m = 1$,
`IsGenHeisenbergTriple` holds simultaneously while $[1]_{f_0, 2}(0) |1\rangle = 0$ and
$\left(\sum_{k=0}^1 S_{f, 2}(2, k, H) ([1]_{f_0}(0))_{2, 2}\right) |1\rangle = -|1\rangle$. -/
theorem theorem_3_4_printed_fockReal_counterexample :
    let f₀ : Equiv.Perm ℝ := Equiv.addRight (1 : ℝ)
    IsGenHeisenbergTriple (fockRealA f₀ 0) (fockRealADag f₀ 0)
        (fockH f₀ 0) (fockShiftPerm f₀) ∧
      genQuantumFallingFactorial f₀ 0 1 2 • (fockKet 1 : ℕ →₀ ℝ) = 0 ∧
      (∑ k ∈ Finset.range (1 + 1),
        degGenStirlingFirst (fockShiftPerm f₀) (2 : ℝ) 2 k (fockH f₀ 0) *
          algebraMap ℝ (Module.End ℝ (ℕ →₀ ℝ))
            (degenerateDescFactorial (2 : ℝ) (quantumOpFirst f₀ (1 : ℤ) 0) 2)) (fockKet 1) =
        (-1 : ℝ) • fockKet 1 ∧
      genQuantumFallingFactorial f₀ 0 1 2 • (fockKet 1 : ℕ →₀ ℝ) ≠
        (∑ k ∈ Finset.range (1 + 1),
          degGenStirlingFirst (fockShiftPerm f₀) (2 : ℝ) 2 k (fockH f₀ 0) *
            algebraMap ℝ (Module.End ℝ (ℕ →₀ ℝ))
              (degenerateDescFactorial (2 : ℝ) (quantumOpFirst f₀ (1 : ℤ) 0) 2)) (fockKet 1) := by
  intro f₀
  obtain ⟨hlhs, hrhs⟩ := printed_counterexample_eval
  have hpos : ∀ m : ℕ, 0 ≤ quantumOpFirst f₀ (m : ℤ) (0 : ℝ) := fun m ↦ by
    simp [f₀]
  have hop :
      (∑ k ∈ Finset.range (1 + 1),
        degGenStirlingFirst (fockShiftPerm f₀) (2 : ℝ) 2 k (fockH f₀ 0) *
          algebraMap ℝ (Module.End ℝ (ℕ →₀ ℝ))
            (degenerateDescFactorial (2 : ℝ) (quantumOpFirst f₀ (1 : ℤ) 0) 2)) (fockKet 1) =
        (-1 : ℝ) • fockKet 1 := by
    rw [fock_sum_stirling_smul_apply_ket]
    exact congrArg (· • (fockKet 1 : ℕ →₀ ℝ)) hrhs
  have hket0 : genQuantumFallingFactorial f₀ 0 1 2 • (fockKet 1 : ℕ →₀ ℝ) = 0 := by
    change genQuantumFallingFactorial (Equiv.addRight (1 : ℝ)) 0 1 2 • (fockKet 1 : ℕ →₀ ℝ) = 0
    rw [hlhs, zero_smul]
  refine ⟨isGenHeisenbergTriple_fockReal f₀ 0 hpos, hket0, hop, ?_⟩
  rw [hket0, hop]
  intro heq
  have hcoord := congrArg (fun v : ℕ →₀ ℝ ↦ v 1) heq
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, fockKet_apply_self,
    smul_eq_mul, mul_one] at hcoord
  norm_num at hcoord

private lemma theorem_3_5_apply_ket {a aDag H : Module.End R (ℕ →₀ R)}
    {f : Equiv.Perm (Module.End R (ℕ →₀ R))}
    (hG : IsGenHeisenbergTriple a aDag H f) (lam : R) (r n m : ℕ) :
    (aDag ^ r * degFallingFactorial (aDag * a) n 1) (fockKet m) =
      ∑ k ∈ Finset.range (n + 1),
        (degGenRStirlingFirst f lam r (n + r) (k + r) ((f ^ (-(r : ℤ))) H) *
          degFallingFactorial (aDag * a) k (algebraMap R (Module.End R (ℕ →₀ R)) lam) *
          aDag ^ r) (fockKet m) := by
  have h := congrArg (fun T : Module.End R (ℕ →₀ R) ↦ T (fockKet m)) (theorem_3_5 hG lam r n)
  simpa [LinearMap.sum_apply] using h

/-- Fock-state shifting identity on $|m\rangle$ in the algebraic Fock representation:
$(a^\dagger)^r (a^\dagger a)_n |m\rangle =
\sum_{k=0}^n S_{f,\lambda}^{(r)}(n + r, k + r, f^{-r}(H)) (a^\dagger a)_{k,\lambda}
(a^\dagger)^r |m\rangle$. -/
theorem theorem_3_5_fock (f₀ : Equiv.Perm R) (α₀ lam : R) (r n m : ℕ) :
    ((fockAlgADag f₀ α₀) ^ r *
        degFallingFactorial
          (fockAlgADag f₀ α₀ * (fockAlgA : Module.End R (ℕ →₀ R))) n 1) (fockKet m) =
      ∑ k ∈ Finset.range (n + 1),
        (degGenRStirlingFirst (fockShiftPerm f₀) lam r (n + r) (k + r)
            ((fockShiftPerm f₀ ^ (-(r : ℤ))) (fockH f₀ α₀)) *
          degFallingFactorial (fockAlgADag f₀ α₀ * (fockAlgA : Module.End R (ℕ →₀ R))) k
            (algebraMap R (Module.End R (ℕ →₀ R)) lam) *
          (fockAlgADag f₀ α₀) ^ r) (fockKet m) :=
  theorem_3_5_apply_ket (isGenHeisenbergTriple_fockAlg f₀ α₀) lam r n m

/-- Fock-state shifting identity on $|m\rangle$ in the real square-root Fock representation:
$(a^\dagger)^r (a^\dagger a)_n |m\rangle =
\sum_{k=0}^n S_{f,\lambda}^{(r)}(n + r, k + r, f^{-r}(H)) (a^\dagger a)_{k,\lambda}
(a^\dagger)^r |m\rangle$ under nonnegativity of $[m]_{f_0}(\alpha_0)$. -/
theorem theorem_3_5_real_fock (f₀ : Equiv.Perm ℝ) (α₀ lam : ℝ)
    (hpos : ∀ m : ℕ, 0 ≤ quantumOpFirst f₀ (m : ℤ) α₀) (r n m : ℕ) :
    ((fockRealADag f₀ α₀) ^ r *
        degFallingFactorial (fockRealADag f₀ α₀ * fockRealA f₀ α₀) n 1) (fockKet m) =
      ∑ k ∈ Finset.range (n + 1),
        (degGenRStirlingFirst (fockShiftPerm f₀) lam r (n + r) (k + r)
            ((fockShiftPerm f₀ ^ (-(r : ℤ))) (fockH f₀ α₀)) *
          degFallingFactorial (fockRealADag f₀ α₀ * fockRealA f₀ α₀) k
            (algebraMap ℝ (Module.End ℝ (ℕ →₀ ℝ)) lam) *
          (fockRealADag f₀ α₀) ^ r) (fockKet m) :=
  theorem_3_5_apply_ket (isGenHeisenbergTriple_fockReal f₀ α₀ hpos) lam r n m

end EigenvalueIdentities

end Papers.arxiv_2606_09015
