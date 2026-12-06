module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.Basic
public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import PaperLib.Analysis.SymmetricFock.NumberOperator
public import PaperLib.Analysis.SymmetricFock.SecondQuantization
public import PaperLib.Analysis.SymmetricFock.Weyl
public import PaperLib.Analysis.SymmetricFock.WeylConjugation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2602_02106.TightBinding

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Square-Root Hopping Model on Bosonic Fock Space

Formalization of Section 5.1 (*Square-root hopping*, `arXiv:2602.02106v2`, lines 429--576)
on the canonical 1-mode symmetric bosonic Fock space `SymmetricFock.SymFock ℂ`:
* **Fock Number Basis & Ladder Operators**: `fockNumberState n`, `annihilOp 1`, `createOp 1`, and
  `sqrtHoppingHamiltonian g = (g : ℂ) • SymmetricFock.fieldOp 1` with $b_{n+1} = g\sqrt{n+1}$.
* **Coherent-State Evolution, Poisson Spread & Krylov Complexity**: `sqrtHoppingState g t`,
  Schrödinger ODE & uniqueness on `numberOpSqrt.domain`, Poisson `sqrtSpreadProb`, and
  `sqrtKrylovComplexity g t = (g * t) ^ 2`.
* **Schwinger--Keldysh Generating Functional**: `numberPhaseOp χ`, `numberPhaseOp_conj_weylOp`,
  `weylOp_neg_comp_phase_weylOp`, `inner_vacuum_weylOp_vacuum`, `sqrtSKGenFun`, characteristic
  series, and cumulant derivatives at $\chi = 0$ (noting time-ordering of final-time sources in
  eqs. (494), (517), (525), (532) via `naiveInitialPhaseOverlap_eq_one`).

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

open Complex Filter PaperLib Set Submodule
open scoped ComplexConjugate InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2602_02106

/-! ### 1. 1-Mode Fock Number Basis and Ladder Operators -/

/-- The $n$-th Fock number basis state $|n\rangle$ in `SymmetricFock.SymFock ℂ`. -/
@[expose, nolint defsWithUnderscore]
def fockNumberState (n : ℕ) : SymmetricFock.SymFock ℂ :=
  SymmetricFock.sectorIncl n (SymmetricFock.symPow n (1 : ℂ))

theorem fockNumberState_def (n : ℕ) :
    fockNumberState n = SymmetricFock.sectorIncl n (SymmetricFock.symPow n (1 : ℂ)) := rfl

@[simp] theorem fockNumberState_apply_same (n : ℕ) :
    fockNumberState n n = SymmetricFock.symPow n (1 : ℂ) :=
  SymmetricFock.sectorIncl_apply_same n _

theorem fockNumberState_apply_of_ne {n m : ℕ} (h : m ≠ n) : fockNumberState n m = 0 :=
  SymmetricFock.sectorIncl_apply_of_ne h _

@[simp] theorem fockNumberState_zero : fockNumberState 0 = SymmetricFock.vacuum := by
  rw [fockNumberState_def, SymmetricFock.vacuum_def, SymmetricFock.symPow_zero_eq_const 1 0]

@[simp] theorem norm_fockNumberState (n : ℕ) : ‖fockNumberState n‖ = 1 := by
  rw [fockNumberState_def, SymmetricFock.norm_sectorIncl, SymmetricFock.norm_symPow]; simp

theorem inner_fockNumberState_self (n : ℕ) : ⟪fockNumberState n, fockNumberState n⟫_ℂ = 1 := by
  rw [fockNumberState_def, SymmetricFock.inner_sectorIncl_left,
    SymmetricFock.sectorIncl_apply_same, SymmetricFock.inner_symPow]; simp

theorem inner_fockNumberState_of_ne {m n : ℕ} (h : m ≠ n) :
    ⟪fockNumberState m, fockNumberState n⟫_ℂ = 0 := by
  have h1 := SymmetricFock.inner_sectorIncl_left m (SymmetricFock.symPow m (1 : ℂ))
    (fockNumberState n)
  rw [← fockNumberState_def] at h1; rw [h1, fockNumberState_apply_of_ne h, inner_zero_right]

theorem fockNumberState_mem_numberOp_domain (n : ℕ) :
    fockNumberState n ∈ (SymmetricFock.numberOp (H := ℂ)).domain := by
  rw [fockNumberState_def, SymmetricFock.numberOp_def, SymmetricFock.fockWeightOp_domain]
  exact SymmetricFock.sectorIncl_mem_fockWeightDomain _ n _

theorem fockNumberState_mem_numberOpSqrt_domain (n : ℕ) :
    fockNumberState n ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
  SymmetricFock.numberOp_domain_le_numberOpSqrt_domain (fockNumberState_mem_numberOp_domain n)

/-- Eigenvalue equation `numberOp |n⟩ = n |n⟩`. -/
theorem numberOp_fockNumberState (n : ℕ) :
    SymmetricFock.numberOp ⟨fockNumberState n, fockNumberState_mem_numberOp_domain n⟩ =
      (n : ℂ) • fockNumberState n := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [SymmetricFock.numberOp_apply, lp.coeFn_smul, Pi.smul_apply]
  rcases eq_or_ne k n with rfl | hne
  · simp [fockNumberState_apply_same]
  · simp [fockNumberState_apply_of_ne hne]

/-- Lowering action on the vacuum: `annihilOp 1 |0⟩ = 0`. -/
theorem annihilOp_fockNumberState_zero :
    SymmetricFock.annihilOp (1 : ℂ)
        ⟨fockNumberState 0, fockNumberState_mem_numberOpSqrt_domain 0⟩ = 0 := by
  have h : (⟨fockNumberState 0, fockNumberState_mem_numberOpSqrt_domain 0⟩ :
      (SymmetricFock.annihilOp (1 : ℂ)).domain) =
      ⟨SymmetricFock.vacuum, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩ :=
    Subtype.ext fockNumberState_zero
  rw [h, SymmetricFock.annihilOp_vacuum]

/-- Lowering action on excited states: `annihilOp 1 |n + 1⟩ = √(n + 1) |n⟩`. -/
theorem annihilOp_fockNumberState_succ (n : ℕ) :
    SymmetricFock.annihilOp (1 : ℂ)
        ⟨fockNumberState (n + 1), fockNumberState_mem_numberOpSqrt_domain (n + 1)⟩ =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • fockNumberState n := by
  refine lp.ext (funext fun k ↦ ?_)
  change SymmetricFock.annihilSector k 1 (fockNumberState (n + 1) (k + 1)) =
    (Real.sqrt (n + 1 : ℝ) : ℂ) • fockNumberState n k
  rcases eq_or_ne k n with rfl | hne
  · rw [fockNumberState_apply_same, fockNumberState_apply_same,
      SymmetricFock.annihilSector_symPow]; simp
  · rw [fockNumberState_apply_of_ne (Nat.succ_ne_succ_iff.mpr hne), map_zero,
      fockNumberState_apply_of_ne hne, smul_zero]

/-- Unified lowering action `annihilOp 1 |n⟩ = √n |n - 1⟩` for all `n : ℕ`. -/
theorem annihilOp_fockNumberState (n : ℕ) :
    SymmetricFock.annihilOp (1 : ℂ)
        ⟨fockNumberState n, fockNumberState_mem_numberOpSqrt_domain n⟩ =
      (Real.sqrt (n : ℝ) : ℂ) • fockNumberState (n - 1) := by
  cases n with
  | zero => rw [annihilOp_fockNumberState_zero]; simp
  | succ m => simpa [Nat.cast_add, Nat.cast_one] using annihilOp_fockNumberState_succ m

/-- Raising action on Fock number states: `createOp 1 |n⟩ = √(n + 1) |n + 1⟩`. -/
theorem createOp_fockNumberState (n : ℕ) :
    SymmetricFock.createOp (1 : ℂ)
        ⟨fockNumberState n, fockNumberState_mem_numberOpSqrt_domain n⟩ =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • fockNumberState (n + 1) := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [lp.coeFn_smul, Pi.smul_apply]
  cases k with
  | zero =>
    change 0 = (Real.sqrt (n + 1 : ℝ) : ℂ) • fockNumberState (n + 1) 0
    rw [fockNumberState_apply_of_ne (Nat.zero_ne_add_one n), smul_zero]
  | succ m =>
    change SymmetricFock.createSector m 1 (fockNumberState n m) = _
    rcases eq_or_ne m n with rfl | hne
    · rw [fockNumberState_apply_same, fockNumberState_apply_same,
        SymmetricFock.createSector_symPow_self]
    · rw [fockNumberState_apply_of_ne hne, map_zero,
        fockNumberState_apply_of_ne (Nat.succ_ne_succ_iff.mpr hne), smul_zero]

/-- Square-root hopping Hamiltonian $\hat H = g (a + a^\dagger)$ on `SymmetricFock.SymFock ℂ`
with Lanczos coefficients $b_{n+1} = g\sqrt{n+1}$. -/
@[expose, nolint defsWithUnderscore]
def sqrtHoppingHamiltonian (g : ℝ) :
    SymmetricFock.SymFock ℂ →ₗ.[ℂ] SymmetricFock.SymFock ℂ where
  domain := (SymmetricFock.numberOpSqrt (H := ℂ)).domain
  toFun := (g : ℂ) • (SymmetricFock.fieldOp (1 : ℂ)).toFun

theorem sqrtHoppingHamiltonian_def (g : ℝ) :
    sqrtHoppingHamiltonian g = (g : ℂ) • SymmetricFock.fieldOp (1 : ℂ) := rfl

@[simp] theorem sqrtHoppingHamiltonian_domain (g : ℝ) :
    (sqrtHoppingHamiltonian g).domain = (SymmetricFock.numberOpSqrt (H := ℂ)).domain := rfl

@[simp] theorem sqrtHoppingHamiltonian_apply (g : ℝ)
    (Ψ : (SymmetricFock.numberOpSqrt (H := ℂ)).domain) :
    sqrtHoppingHamiltonian g Ψ = (g : ℂ) • SymmetricFock.fieldOp (1 : ℂ) Ψ := rfl

/-- Symmetry of `sqrtHoppingHamiltonian g` on `numberOpSqrt.domain`. -/
theorem inner_sqrtHoppingHamiltonian_left (g : ℝ)
    (Ψ Φ : (SymmetricFock.numberOpSqrt (H := ℂ)).domain) :
    ⟪sqrtHoppingHamiltonian g Ψ, (Φ : SymmetricFock.SymFock ℂ)⟫_ℂ =
      ⟪(Ψ : SymmetricFock.SymFock ℂ), sqrtHoppingHamiltonian g Φ⟫_ℂ := by
  change ⟪(g : ℂ) • SymmetricFock.fieldOp (1 : ℂ) Ψ, (Φ : SymmetricFock.SymFock ℂ)⟫_ℂ =
    ⟪(Ψ : SymmetricFock.SymFock ℂ), (g : ℂ) • SymmetricFock.fieldOp (1 : ℂ) Φ⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    SymmetricFock.fieldOp_isSymmetric (1 : ℂ) Ψ Φ]

/-- Action of `sqrtHoppingHamiltonian g` on `|0⟩`: $\hat H |0\rangle = g |1\rangle$. -/
theorem sqrtHoppingHamiltonian_fockNumberState_zero (g : ℝ) :
    sqrtHoppingHamiltonian g
        ⟨fockNumberState 0, fockNumberState_mem_numberOpSqrt_domain 0⟩ =
      (g : ℂ) • fockNumberState 1 := by
  change (g : ℂ) • (SymmetricFock.createOp (1 : ℂ)
      ⟨fockNumberState 0, fockNumberState_mem_numberOpSqrt_domain 0⟩ +
      SymmetricFock.annihilOp (1 : ℂ)
        ⟨fockNumberState 0, fockNumberState_mem_numberOpSqrt_domain 0⟩) = _
  rw [createOp_fockNumberState 0, annihilOp_fockNumberState_zero, add_zero]; simp

/-- Tridiagonal action $\hat H |n + 1\rangle =
g\sqrt{n + 2}\,|n + 2\rangle + g\sqrt{n + 1}\,|n\rangle$. -/
theorem sqrtHoppingHamiltonian_fockNumberState_succ (g : ℝ) (n : ℕ) :
    sqrtHoppingHamiltonian g
        ⟨fockNumberState (n + 1), fockNumberState_mem_numberOpSqrt_domain (n + 1)⟩ =
      ((g * Real.sqrt (n + 2 : ℝ) : ℝ) : ℂ) • fockNumberState (n + 2) +
        ((g * Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockNumberState n := by
  change (g : ℂ) • (SymmetricFock.createOp (1 : ℂ)
      ⟨fockNumberState (n + 1), fockNumberState_mem_numberOpSqrt_domain (n + 1)⟩ +
      SymmetricFock.annihilOp (1 : ℂ)
        ⟨fockNumberState (n + 1), fockNumberState_mem_numberOpSqrt_domain (n + 1)⟩) = _
  rw [createOp_fockNumberState (n + 1), annihilOp_fockNumberState_succ n, smul_add,
    smul_smul, smul_smul]; push_cast; ring_nf

/-- Upper-diagonal Lanczos matrix element `⟪fockNumberState n, H |n + 1⟩⟫_ℂ = g * √(n + 1)`. -/
theorem inner_fockNumberState_sqrtHoppingHamiltonian_succ_right (g : ℝ) (n : ℕ) :
    ⟪fockNumberState n, sqrtHoppingHamiltonian g
        ⟨fockNumberState (n + 1), fockNumberState_mem_numberOpSqrt_domain (n + 1)⟩⟫_ℂ =
      ((g * Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) := by
  rw [sqrtHoppingHamiltonian_fockNumberState_succ, inner_add_right, inner_smul_right,
    inner_smul_right, inner_fockNumberState_of_ne (by omega), inner_fockNumberState_self]; simp

/-- Lower-diagonal Lanczos matrix element `⟪fockNumberState (n + 1), H |n⟩⟫_ℂ = g * √(n + 1)`. -/
theorem inner_fockNumberState_sqrtHoppingHamiltonian_succ_left (g : ℝ) (n : ℕ) :
    ⟪fockNumberState (n + 1), sqrtHoppingHamiltonian g
        ⟨fockNumberState n, fockNumberState_mem_numberOpSqrt_domain n⟩⟫_ℂ =
      ((g * Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) := by
  let v1 : (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    ⟨fockNumberState (n + 1), fockNumberState_mem_numberOpSqrt_domain (n + 1)⟩
  let v0 : (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    ⟨fockNumberState n, fockNumberState_mem_numberOpSqrt_domain n⟩
  have hs := inner_sqrtHoppingHamiltonian_left g v1 v0
  have hc : ⟪sqrtHoppingHamiltonian g v1, (v0 : SymmetricFock.SymFock ℂ)⟫_ℂ =
      starRingEnd ℂ ⟪(v0 : SymmetricFock.SymFock ℂ), sqrtHoppingHamiltonian g v1⟫_ℂ :=
    (inner_conj_symm _ _).symm
  change ⟪(v1 : SymmetricFock.SymFock ℂ), sqrtHoppingHamiltonian g v0⟫_ℂ = _
  rw [← hs, hc, show ⟪(v0 : SymmetricFock.SymFock ℂ), sqrtHoppingHamiltonian g v1⟫_ℂ =
      ((g * Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) from
    inner_fockNumberState_sqrtHoppingHamiltonian_succ_right g n, Complex.conj_ofReal]

/-- Vanishing of non-adjacent matrix elements of `sqrtHoppingHamiltonian g`. -/
theorem inner_fockNumberState_sqrtHoppingHamiltonian_of_ne {m n : ℕ} (g : ℝ)
    (h1 : m ≠ n + 1) (h2 : n ≠ m + 1) :
    ⟪fockNumberState m, sqrtHoppingHamiltonian g
        ⟨fockNumberState n, fockNumberState_mem_numberOpSqrt_domain n⟩⟫_ℂ = 0 := by
  cases n with
  | zero => rw [sqrtHoppingHamiltonian_fockNumberState_zero, inner_smul_right,
      inner_fockNumberState_of_ne h1, mul_zero]
  | succ k =>
    rw [sqrtHoppingHamiltonian_fockNumberState_succ, inner_add_right, inner_smul_right,
      inner_smul_right, inner_fockNumberState_of_ne h1, inner_fockNumberState_of_ne (by omega)]
    simp

/-! ### 2. Coherent-State Schrödinger Evolution, Poisson Spread, and Krylov Complexity -/

/-- Exact time-evolved Krylov state $|\psi(t)\rangle = D(-igt)|0\rangle$ for the square-root
hopping Hamiltonian $\hat H = g(a + a^\dagger)$ starting from $|\psi_0\rangle = |0\rangle$. -/
@[expose, nolint defsWithUnderscore]
def sqrtHoppingState (g t : ℝ) : SymmetricFock.SymFock ℂ :=
  SymmetricFock.weylOp (-Complex.I * ((g * t : ℝ) : ℂ)) SymmetricFock.vacuum

theorem sqrtHoppingState_def (g t : ℝ) :
    sqrtHoppingState g t =
      SymmetricFock.weylOp (-Complex.I * ((g * t : ℝ) : ℂ)) SymmetricFock.vacuum := rfl

@[simp] theorem sqrtHoppingState_zero (g : ℝ) :
    sqrtHoppingState g 0 = SymmetricFock.vacuum := by
  rw [sqrtHoppingState_def]; simp [SymmetricFock.weylOp_zero]

@[simp] theorem norm_sqrtHoppingState (g t : ℝ) : ‖sqrtHoppingState g t‖ = 1 := by
  rw [sqrtHoppingState_def, (SymmetricFock.weylOp _).norm_map, SymmetricFock.norm_vacuum]

/-- Identification $|\psi(t)\rangle = |-igt\rangle$ as a normalized coherent state. -/
theorem sqrtHoppingState_eq_coherentState (g t : ℝ) :
    sqrtHoppingState g t =
      SymmetricFock.coherentState (-Complex.I * ((g * t : ℝ) : ℂ)) :=
  SymmetricFock.weylOp_vacuum_eq_coherentState (-Complex.I * ((g * t : ℝ) : ℂ))

theorem sqrtHoppingState_mem_numberOp_domain (g t : ℝ) :
    sqrtHoppingState g t ∈ (SymmetricFock.numberOp (H := ℂ)).domain := by
  rw [sqrtHoppingState_eq_coherentState, SymmetricFock.coherentState_def]
  exact Submodule.smul_mem _ _ (SymmetricFock.expVec_mem_numberOp_domain _)

theorem sqrtHoppingState_mem_numberOpSqrt_domain (g t : ℝ) :
    sqrtHoppingState g t ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
  SymmetricFock.numberOp_domain_le_numberOpSqrt_domain (sqrtHoppingState_mem_numberOp_domain g t)

private lemma createOp_smul_one (c : ℂ) (Ψ : (SymmetricFock.numberOpSqrt (H := ℂ)).domain) :
    SymmetricFock.createOp c Ψ = c • SymmetricFock.createOp (1 : ℂ) Ψ := by
  refine lp.ext (funext fun n ↦ ?_)
  cases n with
  | zero => simp
  | succ m =>
    rw [SymmetricFock.createOp_apply_succ, lp.coeFn_smul, Pi.smul_apply,
      SymmetricFock.createOp_apply_succ,
      show c = c • (1 : ℂ) from (smul_eq_mul c 1).trans (mul_one c) |>.symm,
      SymmetricFock.createSector_smul_vec]; simp

/-- Exact Schrödinger ODE `HasDerivAt (sqrtHoppingState g) (-I • H (sqrtHoppingState g t)) t`
on `(SymmetricFock.numberOpSqrt (H := ℂ)).domain`. -/
theorem hasDerivAt_sqrtHoppingState (g t : ℝ) :
    HasDerivAt (sqrtHoppingState g)
      (-Complex.I • sqrtHoppingHamiltonian g
        ⟨sqrtHoppingState g t, sqrtHoppingState_mem_numberOpSqrt_domain g t⟩) t := by
  let γ : ℝ → ℂ := fun s ↦ -Complex.I * ((g * s : ℝ) : ℂ)
  let γ' : ℂ := -Complex.I * (g : ℂ)
  have hγ : HasDerivAt γ γ' t := by
    simpa [γ, γ', mul_assoc] using
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul γ'
  let vacDom : (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    ⟨SymmetricFock.vacuum, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩
  have hd := SymmetricFock.hasDerivAt_weylOp_comp hγ vacDom
  have him : (⟪γ t, γ'⟫_ℂ).im = 0 := by
    have hmul : ⟪γ t, γ'⟫_ℂ = (((g * t) * g : ℝ) : ℂ) := by
      rw [RCLike.inner_apply]; dsimp [γ, γ']
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [hmul, Complex.ofReal_im]
  have hanti : SymmetricFock.antiFieldOp γ' vacDom =
      γ' • SymmetricFock.fieldOp (1 : ℂ) vacDom := by
    change SymmetricFock.createOp γ' vacDom -
        SymmetricFock.annihilOp γ'
          ⟨SymmetricFock.vacuum, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩ =
      γ' • (SymmetricFock.createOp (1 : ℂ) vacDom +
        SymmetricFock.annihilOp (1 : ℂ)
          ⟨SymmetricFock.vacuum, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩)
    rw [SymmetricFock.annihilOp_vacuum γ', SymmetricFock.annihilOp_vacuum 1,
      sub_zero, add_zero, createOp_smul_one]
  let stDom : (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    ⟨sqrtHoppingState g t, sqrtHoppingState_mem_numberOpSqrt_domain g t⟩
  have hcomm : SymmetricFock.weylOp (γ t) (SymmetricFock.fieldOp (1 : ℂ) vacDom) =
      SymmetricFock.fieldOp (1 : ℂ) stDom := by
    have hconj := SymmetricFock.weylOp_symm_fieldOp_weylOp (γ t) (1 : ℂ) vacDom
    have hre : (⟪(1 : ℂ), γ t⟫_ℂ).re = 0 := by rw [RCLike.inner_apply]; simp [γ]
    rw [hre, mul_zero, Complex.ofReal_zero, zero_smul, add_zero] at hconj
    have happ := congrArg (SymmetricFock.weylOp (γ t)) hconj
    rw [(SymmetricFock.weylOp (γ t)).apply_symm_apply] at happ; exact happ.symm
  refine hd.congr_deriv ?_
  have hrhs : γ' • SymmetricFock.fieldOp (1 : ℂ) stDom =
      -Complex.I • sqrtHoppingHamiltonian g
        ⟨sqrtHoppingState g t, sqrtHoppingState_mem_numberOpSqrt_domain g t⟩ := by
    change γ' • SymmetricFock.fieldOp (1 : ℂ) stDom =
      -Complex.I • ((g : ℂ) • SymmetricFock.fieldOp (1 : ℂ) stDom); rw [smul_smul]
  rw [him, Complex.ofReal_zero, mul_zero, zero_smul, add_zero, hanti, map_smul, hcomm, hrhs]

/-- Uniqueness of solutions to the Schrödinger equation for `sqrtHoppingHamiltonian g` on
`SymmetricFock.numberOpSqrt.domain` via symmetry of `fieldOp 1`. -/
theorem eq_sqrtHoppingState_of_hasDerivAt {g : ℝ} {ψ : ℝ → SymmetricFock.SymFock ℂ}
    (hdom : ∀ s : ℝ, ψ s ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain)
    (hderiv : ∀ s : ℝ, HasDerivAt ψ
      (-Complex.I • sqrtHoppingHamiltonian g ⟨ψ s, hdom s⟩) s)
    (hzero : ψ 0 = SymmetricFock.vacuum) (t : ℝ) : ψ t = sqrtHoppingState g t := by
  let φ : ℝ → SymmetricFock.SymFock ℂ := fun s ↦ ψ s - sqrtHoppingState g s
  have hφ_dom : ∀ s : ℝ, φ s ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain := fun s ↦
    (SymmetricFock.numberOpSqrt (H := ℂ)).domain.sub_mem
      (hdom s) (sqrtHoppingState_mem_numberOpSqrt_domain g s)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ
      (-Complex.I • sqrtHoppingHamiltonian g ⟨φ s, hφ_dom s⟩) s := fun s ↦ by
    refine ((hderiv s).sub (hasDerivAt_sqrtHoppingState g s)).congr_deriv ?_
    let ψs : (SymmetricFock.numberOpSqrt (H := ℂ)).domain := ⟨ψ s, hdom s⟩
    let sts : (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
      ⟨sqrtHoppingState g s, sqrtHoppingState_mem_numberOpSqrt_domain g s⟩
    let φs : (SymmetricFock.numberOpSqrt (H := ℂ)).domain := ⟨φ s, hφ_dom s⟩
    have hsub_dom : ψs - sts = φs := Subtype.ext rfl
    change -Complex.I • ((g : ℂ) • (SymmetricFock.createOpLinear (1 : ℂ) +
        SymmetricFock.annihilOpLinear (1 : ℂ)) ψs) -
        -Complex.I • ((g : ℂ) • (SymmetricFock.createOpLinear (1 : ℂ) +
          SymmetricFock.annihilOpLinear (1 : ℂ)) sts) =
      -Complex.I • ((g : ℂ) • (SymmetricFock.createOpLinear (1 : ℂ) +
        SymmetricFock.annihilOpLinear (1 : ℂ)) φs)
    rw [← smul_sub, ← smul_sub, ← map_sub, hsub_dom]
  have hnorm_deriv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ‖φ u‖ ^ 2) 0 s := fun s ↦ by
    let φs : (SymmetricFock.numberOpSqrt (H := ℂ)).domain := ⟨φ s, hφ_dom s⟩
    have hinn : HasDerivAt (fun u : ℝ ↦ ⟪φ u, φ u⟫_ℂ)
        (⟪(φs : SymmetricFock.SymFock ℂ), -Complex.I • sqrtHoppingHamiltonian g φs⟫_ℂ +
          ⟪-Complex.I • sqrtHoppingHamiltonian g φs, (φs : SymmetricFock.SymFock ℂ)⟫_ℂ) s :=
      (hφ_deriv s).inner ℂ (hφ_deriv s)
    have hzero_sum : ⟪(φs : SymmetricFock.SymFock ℂ),
          -Complex.I • sqrtHoppingHamiltonian g φs⟫_ℂ +
        ⟪-Complex.I • sqrtHoppingHamiltonian g φs, (φs : SymmetricFock.SymFock ℂ)⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg,
        inner_sqrtHoppingHamiltonian_left g φs φs]; ring
    rw [hzero_sum] at hinn
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hinn).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ ?_)
    dsimp; rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
  have hconst : ‖φ t‖ ^ 2 = ‖φ 0‖ ^ 2 := is_const_of_deriv_eq_zero
    (fun s ↦ (hnorm_deriv s).differentiableAt) (fun s ↦ (hnorm_deriv s).deriv) t 0
  have hφ0 : φ 0 = 0 := by simp [φ, hzero]
  rw [hφ0, norm_zero, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at hconst
  exact sub_eq_zero.mp hconst

/-- Tight-binding Schrödinger ODE (eq. (111)) satisfied by the Krylov amplitudes
$\varphi_n(t) = \langle n | \psi(t) \rangle$ for $b_{n+1} = g\sqrt{n+1}$. -/
theorem hasDerivAt_inner_fockNumberState_sqrtHoppingState (g t : ℝ) (n : ℕ) :
    HasDerivAt (fun s : ℝ ↦ ⟪fockNumberState n, sqrtHoppingState g s⟫_ℂ)
      (-Complex.I * ⟪sqrtHoppingHamiltonian g
          ⟨fockNumberState n, fockNumberState_mem_numberOpSqrt_domain n⟩,
        sqrtHoppingState g t⟫_ℂ) t := by
  have hd := ((innerSL ℂ (fockNumberState n)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_sqrtHoppingState g t)
  refine hd.congr_deriv ?_
  let fn : (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    ⟨fockNumberState n, fockNumberState_mem_numberOpSqrt_domain n⟩
  let st : (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
    ⟨sqrtHoppingState g t, sqrtHoppingState_mem_numberOpSqrt_domain g t⟩
  change ⟪(fn : SymmetricFock.SymFock ℂ), -Complex.I • sqrtHoppingHamiltonian g st⟫_ℂ =
    -Complex.I * ⟪sqrtHoppingHamiltonian g fn, (st : SymmetricFock.SymFock ℂ)⟫_ℂ
  rw [inner_smul_right, inner_sqrtHoppingHamiltonian_left g fn st]

/-- Exact coherent-state Krylov amplitude (eq. (453)):
$\varphi_n(t) = \langle n | \psi(t) \rangle = e^{-g^2 t^2 / 2} \frac{(-igt)^n}{\sqrt{n!}}$. -/
theorem sqrtHoppingAmplitude (g t : ℝ) (n : ℕ) :
    ⟪fockNumberState n, sqrtHoppingState g t⟫_ℂ =
      Complex.exp (-(((g * t) ^ 2 : ℝ) : ℂ) / 2) *
        ((-Complex.I * ((g * t : ℝ) : ℂ)) ^ n) / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  let α : ℂ := -Complex.I * ((g * t : ℝ) : ℂ)
  have hnorm_sq : ‖α‖ ^ 2 = (g * t) ^ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [sqrtHoppingState_eq_coherentState, SymmetricFock.coherentState_def, inner_smul_right,
    fockNumberState_def, SymmetricFock.inner_sectorIncl_left, SymmetricFock.expVec_apply,
    inner_smul_right, SymmetricFock.inner_symPow, hnorm_sq, RCLike.inner_apply, map_one,
    mul_one, Complex.ofReal_inv]
  change Complex.exp (-(((g * t) ^ 2 : ℝ) : ℂ) / 2) *
      ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ * α ^ n) = _; ring

/-- Spread probability $P(n, t) = |\langle n | \psi(t) \rangle|^2$ on the Krylov chain. -/
@[expose, nolint defsWithUnderscore]
def sqrtSpreadProb (g t : ℝ) (n : ℕ) : ℝ :=
  ‖⟪fockNumberState n, sqrtHoppingState g t⟫_ℂ‖ ^ 2

theorem sqrtSpreadProb_def (g t : ℝ) (n : ℕ) :
    sqrtSpreadProb g t n = ‖⟪fockNumberState n, sqrtHoppingState g t⟫_ℂ‖ ^ 2 := rfl

theorem sqrtSpreadProb_nonneg (g t : ℝ) (n : ℕ) : 0 ≤ sqrtSpreadProb g t n := sq_nonneg _

/-- Poisson distribution of spread probabilities (eq. (458)):
$P(n, t) = e^{-g^2 t^2} \frac{(g^2 t^2)^n}{n!}$. -/
theorem sqrtSpreadProb_eq_poisson (g t : ℝ) (n : ℕ) :
    sqrtSpreadProb g t n =
      Real.exp (-(g * t) ^ 2) * ((g * t) ^ 2) ^ n / (n.factorial : ℝ) := by
  rw [sqrtSpreadProb_def, sqrtHoppingAmplitude, norm_div, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show (-(((g * t) ^ 2 : ℝ) : ℂ) / 2) = ((-(g * t) ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n.factorial), ← Real.exp_nat_mul, ← pow_mul, mul_comm n 2,
    pow_mul, sq_abs]; ring_nf

theorem hasSum_sqrtSpreadProb (g t : ℝ) : HasSum (sqrtSpreadProb g t) 1 := by
  have hexp := (NormedSpace.expSeries_div_hasSum_exp ((g * t) ^ 2)).mul_left
    (Real.exp (-(g * t) ^ 2))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hexp
  exact hexp.congr_fun fun n ↦ by rw [sqrtSpreadProb_eq_poisson, mul_div_assoc']

@[simp] theorem tsum_sqrtSpreadProb (g t : ℝ) : ∑' n : ℕ, sqrtSpreadProb g t n = 1 :=
  (hasSum_sqrtSpreadProb g t).tsum_eq

/-- Krylov complexity $K(t) = \sum_{n \ge 0} n \, P(n, t)$ for square-root hopping. -/
@[expose, nolint defsWithUnderscore]
def sqrtKrylovComplexity (g t : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) * sqrtSpreadProb g t n

theorem sqrtKrylovComplexity_def (g t : ℝ) :
    sqrtKrylovComplexity g t = ∑' n : ℕ, (n : ℝ) * sqrtSpreadProb g t n := rfl

/-- Exact quadratic Krylov complexity growth (eq. (462)): $K(t) = g^2 t^2$. -/
theorem sqrtKrylovComplexity_eq (g t : ℝ) : sqrtKrylovComplexity g t = (g * t) ^ 2 := by
  rw [sqrtKrylovComplexity_def]
  have hshift : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * sqrtSpreadProb g t (k + 1))
      ((g * t) ^ 2) := by
    have hs := (hasSum_sqrtSpreadProb g t).mul_left ((g * t) ^ 2); rw [mul_one] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [sqrtSpreadProb_eq_poisson, sqrtSpreadProb_eq_poisson, Nat.factorial_succ,
      Nat.cast_mul, pow_succ']
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk]; rw [← pow_succ']
  exact (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * sqrtSpreadProb g t n) 1).mp
    (by simpa using hshift) |>.tsum_eq

/-! ### 3. Symmetric Final-Time Schwinger--Keldysh Generating Functional -/

private def phaseEquiv (χ : ℝ) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun z := Complex.exp (Complex.I * (χ : ℂ)) * z
  invFun z := Complex.exp (-Complex.I * (χ : ℂ)) * z
  map_add' _ _ := mul_add _ _ _
  map_smul' c z := mul_left_comm (Complex.exp (Complex.I * (χ : ℂ))) c z
  left_inv z := by dsimp; rw [← mul_assoc, ← Complex.exp_add]; simp
  right_inv z := by dsimp; rw [← mul_assoc, ← Complex.exp_add]; simp
  norm_map' z := by
    dsimp; rw [norm_mul, show Complex.I * (χ : ℂ) = ((χ : ℝ) : ℂ) * Complex.I from mul_comm _ _,
      Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Counting-field phase unitary $e^{i\chi \hat n} = \Gamma(e^{i\chi})$ on
`SymmetricFock.SymFock ℂ`. -/
@[nolint defsWithUnderscore]
def numberPhaseOp (χ : ℝ) : SymmetricFock.SymFock ℂ ≃ₗᵢ[ℂ] SymmetricFock.SymFock ℂ :=
  SymmetricFock.secondQuantUnitary (phaseEquiv χ)

@[simp] theorem numberPhaseOp_symm (χ : ℝ) : (numberPhaseOp χ).symm = numberPhaseOp (-χ) := by
  rw [numberPhaseOp, numberPhaseOp, SymmetricFock.secondQuantUnitary_symm]
  congr 1; apply LinearIsometryEquiv.ext; intro z
  change Complex.exp (-Complex.I * (χ : ℂ)) * z =
    Complex.exp (Complex.I * ((-χ : ℝ) : ℂ)) * z; push_cast; rw [mul_neg, neg_mul]

@[simp] theorem numberPhaseOp_vacuum (χ : ℝ) :
    numberPhaseOp χ SymmetricFock.vacuum = SymmetricFock.vacuum := by
  rw [numberPhaseOp]; exact SymmetricFock.secondQuantUnitary_vacuum (phaseEquiv χ)

@[simp] theorem numberPhaseOp_expVec (χ : ℝ) (α : ℂ) :
    numberPhaseOp χ (SymmetricFock.expVec α) =
      SymmetricFock.expVec (Complex.exp (Complex.I * (χ : ℂ)) * α) := by
  rw [numberPhaseOp]; exact SymmetricFock.secondQuantUnitary_expVec (phaseEquiv χ) α

@[simp] theorem numberPhaseOp_zero :
    numberPhaseOp 0 = LinearIsometryEquiv.refl ℂ (SymmetricFock.SymFock ℂ) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  let L : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ :=
    ((numberPhaseOp 0).toContinuousLinearEquiv :
      SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ)
  change L Ψ = ContinuousLinearMap.id ℂ (SymmetricFock.SymFock ℂ) Ψ
  exact DFunLike.congr_fun (SymmetricFock.hom_ext_expVec fun α ↦ by simp [L]) Ψ

theorem numberPhaseOp_comp_apply (χ₁ χ₂ : ℝ) (Ψ : SymmetricFock.SymFock ℂ) :
    numberPhaseOp χ₁ (numberPhaseOp χ₂ Ψ) = numberPhaseOp (χ₁ + χ₂) Ψ := by
  let U (χ : ℝ) : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ :=
    ((numberPhaseOp χ).toContinuousLinearEquiv :
      SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ)
  change (U χ₁).comp (U χ₂) Ψ = U (χ₁ + χ₂) Ψ
  refine DFunLike.congr_fun (SymmetricFock.hom_ext_expVec fun α ↦ ?_) Ψ
  simp [U, ← mul_assoc, ← Complex.exp_add, mul_add]

/-- Eigenvalue action $e^{i\chi \hat n} |n\rangle = e^{i\chi n} |n\rangle$. -/
theorem numberPhaseOp_fockNumberState (χ : ℝ) (n : ℕ) :
    numberPhaseOp χ (fockNumberState n) =
      Complex.exp (Complex.I * (χ : ℂ) * (n : ℂ)) • fockNumberState n := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [numberPhaseOp, SymmetricFock.secondQuantUnitary_apply, lp.coeFn_smul, Pi.smul_apply]
  rcases eq_or_ne n k with rfl | hne
  · rw [fockNumberState_apply_same, SymmetricFock.symEquiv_symPow]
    change SymmetricFock.symPow n (Complex.exp (Complex.I * (χ : ℂ)) • (1 : ℂ)) = _
    rw [SymmetricFock.symPow_smul, ← Complex.exp_nat_mul]
    congr 1; rw [mul_comm (n : ℂ) (Complex.I * (χ : ℂ))]
  · rw [fockNumberState_apply_of_ne hne.symm, map_zero, smul_zero]

/-- Displacement conjugation $e^{i\chi \hat n} D(\alpha) e^{-i\chi \hat n} = D(e^{i\chi}\alpha)$
(eq. (550)). -/
theorem numberPhaseOp_conj_weylOp (χ : ℝ) (α : ℂ) (Ψ : SymmetricFock.SymFock ℂ) :
    numberPhaseOp χ (SymmetricFock.weylOp α (numberPhaseOp (-χ) Ψ)) =
      SymmetricFock.weylOp (Complex.exp (Complex.I * (χ : ℂ)) * α) Ψ := by
  let U (s : ℝ) : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ :=
    ((numberPhaseOp s).toContinuousLinearEquiv :
      SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ)
  let W (z : ℂ) : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ :=
    ((SymmetricFock.weylOp z).toContinuousLinearEquiv :
      SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ)
  change (U χ).comp ((W α).comp (U (-χ))) Ψ = W (Complex.exp (Complex.I * (χ : ℂ)) * α) Ψ
  refine DFunLike.congr_fun (SymmetricFock.hom_ext_expVec fun β ↦ ?_) Ψ
  dsimp [U, W]
  rw [numberPhaseOp_expVec, SymmetricFock.weylOp_expVec, map_smul, numberPhaseOp_expVec,
    SymmetricFock.weylOp_expVec]
  have hnorm : ‖Complex.exp (Complex.I * (χ : ℂ)) * α‖ = ‖α‖ := by
    rw [norm_mul, show Complex.I * (χ : ℂ) = ((χ : ℝ) : ℂ) * Complex.I from mul_comm _ _,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hinn : ⟪Complex.exp (Complex.I * (χ : ℂ)) * α, β⟫_ℂ =
      ⟪α, Complex.exp (Complex.I * ((-χ : ℝ) : ℂ)) * β⟫_ℂ := by
    rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    push_cast; rw [show Complex.I * -(χ : ℂ) = -Complex.I * (χ : ℂ) from by ring]; ring
  have harg : Complex.exp (Complex.I * (χ : ℂ)) *
      (Complex.exp (Complex.I * ((-χ : ℝ) : ℂ)) * β + α) =
      β + Complex.exp (Complex.I * (χ : ℂ)) * α := by
    rw [mul_add, ← mul_assoc, ← Complex.exp_add]; simp
  rw [hnorm, hinn, harg]

theorem numberPhaseOp_weylOp_vacuum (χ : ℝ) (α : ℂ) :
    numberPhaseOp χ (SymmetricFock.weylOp α SymmetricFock.vacuum) =
      SymmetricFock.weylOp (Complex.exp (Complex.I * (χ : ℂ)) * α) SymmetricFock.vacuum := by simp

/-- Weyl product $D(-\alpha) D(e^{i\chi}\alpha) = e^{i|\alpha|^2\sin\chi}
D((e^{i\chi}-1)\alpha)$ (eq. (561)). -/
theorem weylOp_neg_comp_phase_weylOp (χ : ℝ) (α : ℂ) (Ψ : SymmetricFock.SymFock ℂ) :
    SymmetricFock.weylOp (-α)
        (SymmetricFock.weylOp (Complex.exp (Complex.I * (χ : ℂ)) * α) Ψ) =
      Complex.exp (Complex.I * ((‖α‖ ^ 2 : ℝ) : ℂ) * Complex.sin (χ : ℂ)) •
        SymmetricFock.weylOp ((Complex.exp (Complex.I * (χ : ℂ)) - 1) * α) Ψ := by
  rw [SymmetricFock.weylOp_comp_apply]
  have him : (⟪-α, Complex.exp (Complex.I * (χ : ℂ)) * α⟫_ℂ).im =
      -(‖α‖ ^ 2 * Real.sin χ) := by
    have hconj : conj α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; rfl
    have h1 : ⟪-α, Complex.exp (Complex.I * (χ : ℂ)) * α⟫_ℂ =
        (((-(‖α‖ ^ 2) * Real.cos χ : ℝ) : ℂ)) +
          (((-(‖α‖ ^ 2) * Real.sin χ : ℝ) : ℂ)) * Complex.I := by
      rw [RCLike.inner_apply, map_neg,
        show Complex.I * (χ : ℂ) = ((χ : ℝ) : ℂ) * Complex.I from mul_comm _ _,
        Complex.exp_ofReal_mul_I]
      have hring : (Real.cos χ + Real.sin χ * Complex.I) * α * -conj α =
          -(conj α * α) * (Real.cos χ : ℂ) +
            (-(conj α * α) * (Real.sin χ : ℂ)) * Complex.I := by ring
      rw [hring, hconj]; push_cast; ring
    rw [h1, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [him, show -α + Complex.exp (Complex.I * (χ : ℂ)) * α =
    (Complex.exp (Complex.I * (χ : ℂ)) - 1) * α from by ring]
  congr 2; rw [← Complex.ofReal_sin]; push_cast; ring

/-- Coherent-state vacuum overlap $\langle 0 | D(\delta) | 0 \rangle = e^{-|\delta|^2 / 2}$
(eq. (564)). -/
theorem inner_vacuum_weylOp_vacuum (δ : ℂ) :
    ⟪SymmetricFock.vacuum, SymmetricFock.weylOp δ SymmetricFock.vacuum⟫_ℂ =
      Complex.exp (-((‖δ‖ ^ 2 : ℝ) : ℂ) / 2) := by
  rw [SymmetricFock.weylOp_vacuum, inner_smul_right, ← SymmetricFock.expVec_zero_vec,
    SymmetricFock.inner_expVec, inner_zero_left, Complex.exp_zero, mul_one, neg_div]

/-- Symmetric final-time Schwinger--Keldysh counting-field generating functional
$Z(\chi) = \langle U_{J_-}(t,0)|0\rangle, U_{J_+}(t,0)|0\rangle \rangle$
for $U_{J_\pm}(t,0) = e^{\pm i(\chi/2)\hat n} D(-igt)$. -/
@[expose, nolint defsWithUnderscore]
def sqrtSKGenFun (g t χ : ℝ) : ℂ :=
  ⟪numberPhaseOp (-χ / 2)
      (SymmetricFock.weylOp (-Complex.I * ((g * t : ℝ) : ℂ)) SymmetricFock.vacuum),
    numberPhaseOp (χ / 2)
      (SymmetricFock.weylOp (-Complex.I * ((g * t : ℝ) : ℂ)) SymmetricFock.vacuum)⟫_ℂ

theorem sqrtSKGenFun_def (g t χ : ℝ) :
    sqrtSKGenFun g t χ =
      ⟪numberPhaseOp (-χ / 2)
          (SymmetricFock.weylOp (-Complex.I * ((g * t : ℝ) : ℂ)) SymmetricFock.vacuum),
        numberPhaseOp (χ / 2)
          (SymmetricFock.weylOp (-Complex.I * ((g * t : ℝ) : ℂ)) SymmetricFock.vacuum)⟫_ℂ := rfl

/-- In-in expectation value $Z(\chi) = \langle \psi(t) | e^{i\chi\hat n} | \psi(t) \rangle$
(eq. (541)). -/
theorem sqrtSKGenFun_eq_inner_numberPhaseOp (g t χ : ℝ) :
    sqrtSKGenFun g t χ = ⟪sqrtHoppingState g t, numberPhaseOp χ (sqrtHoppingState g t)⟫_ℂ := by
  rw [sqrtSKGenFun_def, ← sqrtHoppingState_def, show -χ / 2 = -(χ / 2) from by ring,
    ← numberPhaseOp_symm, ← (numberPhaseOp (χ / 2)).inner_map_map,
    (numberPhaseOp (χ / 2)).apply_symm_apply, numberPhaseOp_comp_apply, add_halves]

/-- Displacement sandwich $Z(\chi) = \langle 0 | D^\dagger(\alpha) e^{i\chi\hat n} D(\alpha)
| 0 \rangle$ for $\alpha = -igt$ (eq. (546)). -/
theorem sqrtSKGenFun_eq_vacuum_conj (g t χ : ℝ) :
    sqrtSKGenFun g t χ =
      ⟪SymmetricFock.vacuum, SymmetricFock.weylOp (Complex.I * ((g * t : ℝ) : ℂ))
        (numberPhaseOp χ
          (SymmetricFock.weylOp (-Complex.I * ((g * t : ℝ) : ℂ)) SymmetricFock.vacuum))⟫_ℂ := by
  rw [sqrtSKGenFun_eq_inner_numberPhaseOp, sqrtHoppingState_def]
  let α : ℂ := -Complex.I * ((g * t : ℝ) : ℂ)
  have hneg : -α = Complex.I * ((g * t : ℝ) : ℂ) := by simp [α]
  rw [← hneg, ← (SymmetricFock.weylOp (-α)).inner_map_map, ← SymmetricFock.weylOp_symm,
    (SymmetricFock.weylOp α).symm_apply_apply]

/-- Closed-form Schwinger--Keldysh generating functional
$Z(\chi) = \exp\big(g^2 t^2 (e^{i\chi} - 1)\big)$ (eq. (567)). -/
theorem sqrtSKGenFun_eq_exp (g t χ : ℝ) :
    sqrtSKGenFun g t χ =
      Complex.exp (((g * t) ^ 2 : ℂ) * (Complex.exp (Complex.I * (χ : ℂ)) - 1)) := by
  rw [sqrtSKGenFun_eq_vacuum_conj]
  let α : ℂ := -Complex.I * ((g * t : ℝ) : ℂ)
  have hneg : -α = Complex.I * ((g * t : ℝ) : ℂ) := by simp [α]
  change ⟪SymmetricFock.vacuum, SymmetricFock.weylOp (Complex.I * ((g * t : ℝ) : ℂ))
    (numberPhaseOp χ (SymmetricFock.weylOp α SymmetricFock.vacuum))⟫_ℂ = _
  rw [← hneg, numberPhaseOp_weylOp_vacuum, weylOp_neg_comp_phase_weylOp, inner_smul_right,
    inner_vacuum_weylOp_vacuum, ← Complex.exp_add]
  congr 1
  have hα : ‖α‖ ^ 2 = (g * t) ^ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hphase_norm : ‖Complex.exp (Complex.I * (χ : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos χ := by
    rw [show Complex.I * (χ : ℂ) = ((χ : ℝ) : ℂ) * Complex.I from mul_comm _ _,
      Complex.exp_ofReal_mul_I,
      show (Real.cos χ : ℂ) + (Real.sin χ : ℂ) * Complex.I - 1 =
        ((Real.cos χ - 1 : ℝ) : ℂ) + (Real.sin χ : ℂ) * Complex.I from by push_cast; ring,
      Complex.sq_norm, Complex.normSq_add_mul_I]
    linarith [Real.cos_sq_add_sin_sq χ]
  rw [show ‖(Complex.exp (Complex.I * (χ : ℂ)) - 1) * α‖ ^ 2 =
      ‖Complex.exp (Complex.I * (χ : ℂ)) - 1‖ ^ 2 * ‖α‖ ^ 2 from by rw [norm_mul, mul_pow],
    hphase_norm, hα, ← Complex.ofReal_sin,
    show Complex.I * (χ : ℂ) = ((χ : ℝ) : ℂ) * Complex.I from mul_comm _ _,
    Complex.exp_ofReal_mul_I]; push_cast; ring

/-- Characteristic-series expansion $Z(\chi) = \sum_{n \ge 0} P(n, t) e^{i\chi n}$ (eq. (478)). -/
theorem sqrtSKGenFun_eq_tsum (g t χ : ℝ) :
    sqrtSKGenFun g t χ =
      ∑' n : ℕ, (sqrtSpreadProb g t n : ℂ) * Complex.exp (Complex.I * (χ : ℂ) * (n : ℂ)) := by
  rw [sqrtSKGenFun_eq_exp]
  have hexp := (NormedSpace.expSeries_div_hasSum_exp
    ((((g * t) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (χ : ℂ)))).mul_left
    (Complex.exp (-(((g * t) ^ 2 : ℝ) : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add,
    show -(((g * t) ^ 2 : ℝ) : ℂ) +
        (((g * t) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (χ : ℂ)) =
      ((g * t) ^ 2 : ℂ) * (Complex.exp (Complex.I * (χ : ℂ)) - 1) from by push_cast; ring]
    at hexp
  refine hexp.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  rw [sqrtSpreadProb_eq_poisson, mul_pow, mul_comm (Complex.I * (χ : ℂ)) (n : ℂ),
    Complex.exp_nat_mul]; push_cast; ring

@[simp] theorem sqrtSKGenFun_zero (g t : ℝ) : sqrtSKGenFun g t 0 = 1 := by
  simp [sqrtSKGenFun_eq_exp]

/-- Derivative $\left.\frac{d}{d\chi} Z(\chi)\right|_{\chi = 0} = i g^2 t^2$ (eq. (572)). -/
theorem sqrtSKGenFun_complexity_from_deriv (g t : ℝ) :
    HasDerivAt (fun χ : ℝ ↦ sqrtSKGenFun g t χ) (Complex.I * ((g * t) ^ 2 : ℂ)) 0 := by
  rw [show (fun χ : ℝ ↦ sqrtSKGenFun g t χ) = fun χ : ℝ ↦ Complex.exp
    (((g * t) ^ 2 : ℂ) * (Complex.exp (Complex.I * (χ : ℂ)) - 1)) from
      funext (sqrtSKGenFun_eq_exp g t)]
  have h1 : HasDerivAt (fun χ : ℝ ↦ Complex.I * (χ : ℂ)) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
  refine (((h1.cexp.sub_const 1).const_mul ((g * t) ^ 2 : ℂ))).cexp.congr_deriv ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]; ring

/-- Log generating functional $\ln Z(\chi) = g^2 t^2 (e^{i\chi} - 1)$ for cumulants. -/
@[expose, nolint defsWithUnderscore]
def logSqrtSKGenFun (g t χ : ℝ) : ℂ :=
  ((g * t) ^ 2 : ℂ) * (Complex.exp (Complex.I * (χ : ℂ)) - 1)

theorem logSqrtSKGenFun_def (g t χ : ℝ) :
    logSqrtSKGenFun g t χ = ((g * t) ^ 2 : ℂ) * (Complex.exp (Complex.I * (χ : ℂ)) - 1) := rfl

theorem cexp_logSqrtSKGenFun (g t χ : ℝ) :
    Complex.exp (logSqrtSKGenFun g t χ) = sqrtSKGenFun g t χ := (sqrtSKGenFun_eq_exp g t χ).symm

theorem hasDerivAt_logSqrtSKGenFun (g t χ : ℝ) :
    HasDerivAt (logSqrtSKGenFun g t)
      (Complex.I * ((g * t) ^ 2 : ℂ) * Complex.exp (Complex.I * (χ : ℂ))) χ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I χ := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := χ)).const_mul Complex.I
  refine ((h1.cexp.sub_const 1).const_mul ((g * t) ^ 2 : ℂ)).congr_deriv ?_; ring

/-- First cumulant $\frac{1}{i}\partial_\chi\ln Z(0) = g^2 t^2$ (eqs. (486) & (572)). -/
theorem sqrtKrylovComplexity_from_logGenFun (g t : ℝ) :
    (-Complex.I) * deriv (logSqrtSKGenFun g t) 0 = ((g * t) ^ 2 : ℂ) := by
  rw [(hasDerivAt_logSqrtSKGenFun g t 0).deriv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring_nf; simp [Complex.I_sq]

/-- Second cumulant $-\partial_\chi^2\ln Z(0) = g^2 t^2$ (spread variance, eq. (489)). -/
theorem sqrtSpreadVariance_from_logGenFun (g t : ℝ) :
    -iteratedDeriv 2 (logSqrtSKGenFun g t) 0 = ((g * t) ^ 2 : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv : deriv (logSqrtSKGenFun g t) =
      fun χ : ℝ ↦ Complex.I * ((g * t) ^ 2 : ℂ) * Complex.exp (Complex.I * (χ : ℂ)) :=
    funext fun χ ↦ (hasDerivAt_logSqrtSKGenFun g t χ).deriv
  have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
  rw [hderiv, (h1.cexp.const_mul (Complex.I * ((g * t) ^ 2 : ℂ))).deriv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring_nf; simp [Complex.I_sq]

/-- Time-ordering note on eqs. (494), (517), (525), and (532): placing $e^{\pm i(\chi/2)\hat n}$
to the right of $D(-igt)$ on $|0\rangle$ leaves $|0\rangle$ invariant and yields overlap `1`. -/
theorem naiveInitialPhaseOverlap_eq_one (g t χ : ℝ) :
    ⟪SymmetricFock.weylOp (-Complex.I * ((g * t : ℝ) : ℂ))
        (numberPhaseOp (-χ / 2) SymmetricFock.vacuum),
      SymmetricFock.weylOp (-Complex.I * ((g * t : ℝ) : ℂ))
        (numberPhaseOp (χ / 2) SymmetricFock.vacuum)⟫_ℂ = 1 := by
  rw [numberPhaseOp_vacuum, numberPhaseOp_vacuum, (SymmetricFock.weylOp _).inner_map_map,
    SymmetricFock.inner_vacuum_self]

/-! ### 4. Bridges to the General Tight-Binding Chain -/

/-- Exact bridge to `IsTightBindingWavefunction`: the Fock amplitudes
`t n ↦ ⟪fockNumberState n, sqrtHoppingState g t⟫_ℂ` solve the tight-binding Schrödinger ODE with
Lanczos coefficients `b 0 = 0`, `b n = g * √n` (`n ≥ 1`). -/
theorem isTightBindingWavefunction_sqrtHopping (g : ℝ) :
    IsTightBindingWavefunction (fun n ↦ if n = 0 then 0 else g * Real.sqrt n)
      (fun t n ↦ ⟪fockNumberState n, sqrtHoppingState g t⟫_ℂ) := by
  intro t n
  refine (hasDerivAt_inner_fockNumberState_sqrtHoppingState g t n).congr_deriv ?_
  rcases n with _ | k
  · rw [sqrtHoppingHamiltonian_fockNumberState_zero, inner_smul_left, Complex.conj_ofReal,
      tightBindingAction_apply]
    simp
  · rw [sqrtHoppingHamiltonian_fockNumberState_succ, inner_add_left, inner_smul_left,
      inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal, tightBindingAction_apply]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    push_cast; ring_nf

/-- Identification of `spreadProb` on Fock amplitudes with `sqrtSpreadProb`. -/
theorem spreadProb_sqrtHopping (g t : ℝ) (n : ℕ) :
    spreadProb (fun m ↦ ⟪fockNumberState m, sqrtHoppingState g t⟫_ℂ) n = sqrtSpreadProb g t n := rfl

/-- Identification of `krylovComplexity` on Fock amplitudes with `(g * t) ^ 2`. -/
theorem krylovComplexity_sqrtHopping (g t : ℝ) :
    krylovComplexity (fun m ↦ ⟪fockNumberState m, sqrtHoppingState g t⟫_ℂ) = (g * t) ^ 2 :=
  sqrtKrylovComplexity_eq g t

/-- Exact Poisson variance `krylovVariance = (g * t) ^ 2` for square-root hopping. -/
theorem krylovVariance_sqrtHopping (g t : ℝ) :
    krylovVariance (fun m ↦ ⟪fockNumberState m, sqrtHoppingState g t⟫_ℂ) = (g * t) ^ 2 := by
  have h1 : HasSum (fun n : ℕ ↦ (n : ℝ) * sqrtSpreadProb g t n) ((g * t) ^ 2) := by
    have hshift : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * sqrtSpreadProb g t (k + 1))
        ((g * t) ^ 2) := by
      have hs := (hasSum_sqrtSpreadProb g t).mul_left ((g * t) ^ 2); rw [mul_one] at hs
      refine hs.congr_fun fun k ↦ ?_
      rw [sqrtSpreadProb_eq_poisson, sqrtSpreadProb_eq_poisson, Nat.factorial_succ,
        Nat.cast_mul, pow_succ']
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk]; rw [← pow_succ']
    exact (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * sqrtSpreadProb g t n) 1).mp
      (by simpa using hshift)
  have hdesc : HasSum (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * sqrtSpreadProb g t n)
      ((g * t) ^ 4) := by
    have hshift : HasSum (fun k : ℕ ↦
        ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * sqrtSpreadProb g t (k + 2))
        ((g * t) ^ 4) := by
      have hs := (hasSum_sqrtSpreadProb g t).mul_left ((g * t) ^ 4); rw [mul_one] at hs
      refine hs.congr_fun fun k ↦ ?_
      rw [sqrtSpreadProb_eq_poisson, sqrtSpreadProb_eq_poisson, Nat.factorial_succ,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ', pow_succ']
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hk1, hk2]; ring
    rw [← hasSum_nat_add_iff' 2]
    simpa [Finset.sum_range_succ] using hshift
  have h2 : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * sqrtSpreadProb g t n)
      ((g * t) ^ 4 + (g * t) ^ 2) :=
    (hdesc.add h1).congr_fun fun n ↦ by ring
  rw [krylovVariance_apply, krylovComplexity_sqrtHopping]
  change (∑' n : ℕ, (n : ℝ) ^ 2 * sqrtSpreadProb g t n) - ((g * t) ^ 2) ^ 2 = (g * t) ^ 2
  rw [h2.tsum_eq]; ring

end Papers.arxiv_2602_02106
end
end
