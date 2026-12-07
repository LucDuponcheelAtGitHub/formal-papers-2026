module

/- Source paper attribution (adapted work):
Title: A Non-Autonomous Model for Parabolic Implosion
Authors: Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas
Source: arXiv:2601.16311 (v1), https://arxiv.org/abs/2601.16311
Copyright: Copyright (c) 2026 Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# Möbius Transformations, Composition Recurrences, and Uniform Convergence

Foundational Section 2 infrastructure for `arXiv:2601.16311v1` (*A Non-Autonomous Model for
Parabolic Implosion*, by Katelynn Huneycutt, Samantha Sandberg-Clark, and Liz Vivas).

We represent Möbius transformations on the Riemann sphere `OnePoint ℂ` via the canonical
`GL (Fin 2) ℂ` action `OnePoint.instGLAction`, relate finite-plane values through
`OnePoint.affineChart`, prove the composition recurrence formulas of Section 2, and establish
general compact uniform convergence and non-convergence criteria for sequences of Möbius maps.

## Main declarations

* `Papers.arxiv_2601_16311.mobiusGL`: constructive `GL (Fin 2) ℂ` element from entries
  `α, β, γ, δ` with `α * δ - β * γ ≠ 0`.
* `Papers.arxiv_2601_16311.mobiusSeqProd`: left-composed product `g_N * ⋯ * g_1` matching
  iterative composition on `OnePoint ℂ`.
* `Papers.arxiv_2601_16311.parabolicPerturbGL`, `Papers.arxiv_2601_16311.parabolicCompMap`:
  the perturbed parabolic Möbius maps `z ↦ ρ_k z / (1 - z) + ε_k^2` and their `N`-fold
  compositions.
* `Papers.arxiv_2601_16311.generalFormComposition`: matrix and Riemann-sphere representation of a
  composition of Möbius transformations with `γ_k ≠ 0` via the recurrences `genCompC`, `genCompD`,
  `genCompA`, `genCompB`.
* `Papers.arxiv_2601_16311.pertRec`, `Papers.arxiv_2601_16311.polyQ`,
  `Papers.arxiv_2601_16311.polyR`, `Papers.arxiv_2601_16311.unpertT`,
  `Papers.arxiv_2601_16311.shiftedPoly`: general three-term perturbation recurrence and its
  specializations `q_k`, `r_k`, `T_k`, `s_k`.
* `Papers.arxiv_2601_16311.recursivePoly_composition`,
  `Papers.arxiv_2601_16311.onlyRho_composition`: explicit `q_k`, `r_k` formulas for compositions
  of `ρ_k z / (1 - z) + ε_k^2` and `ρ_k z / (1 - z)`.
* `Papers.arxiv_2601_16311.tendstoUniformlyOn_id_of_mobius`,
  `Papers.arxiv_2601_16311.tendstoUniformlyOn_id_of_polyQ_polyR`: convergence of Möbius
  sequences to the identity uniformly on compact subsets of `ℂ`.
* `Papers.arxiv_2601_16311.not_tendsto_pureMult_of_tendsto_ne_zero`,
  `Papers.arxiv_2601_16311.tendsto_one_zero_zero_of_det_one_of_tendsto_three_pts`:
  non-convergence and entry-vanishing separation criteria.

## Source correspondence

`arXiv:2601.16311v1`, Section 2 (`sec:compositionoflineartransformations`):

* `generalFormComposition`: `\label{generalFormComposition}`, Eqs. (2)–(3).
* `recursivePoly_composition`: `\label{lem:recursivepoly}`.
* `onlyRho_composition`: `\label{cor:onlyrho}`.

## Formalization Notes

None. Note on the proof of `\label{lem:recursivepoly}` (`arxiv_version-3.tex`, line 301): the text
lists `α_k = ρ_k, β_k = ε_k^2, γ_k = -ρ_k, δ_k = 1`, which corresponds to
`(ρ_k z + ε_k^2) / (-ρ_k z + 1)` rather than
`ρ_k z / (1 - z) + ε_k^2 = ((ρ_k - ε_k^2) z + ε_k^2) / (-z + 1)`;
the statement and recurrence formulas in the lemma match `α_k = ρ_k - ε_k^2, β_k = ε_k^2,
γ_k = -1, δ_k = 1`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Topology
open scoped OnePoint

namespace Papers.arxiv_2601_16311

/-! ### Explicit `2 × 2` matrices and `GL (Fin 2) ℂ` Möbius maps -/

/-- Construct an invertible `2 × 2` complex matrix with entries `[[α, β], [γ, δ]]` from the
non-vanishing determinant condition `α * δ - β * γ ≠ 0`, using the explicit adjugate inverse. -/
def mobiusGL (α β γ δ : ℂ) (hdet : α * δ - β * γ ≠ 0) : GL (Fin 2) ℂ where
  val := Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => α
    | 0, 1 => β
    | 1, 0 => γ
    | 1, 1 => δ
  inv := Matrix.of fun i j : Fin 2 ↦
    let d := (α * δ - β * γ)⁻¹
    match i, j with
    | 0, 0 => d * δ
    | 0, 1 => -(d * β)
    | 1, 0 => -(d * γ)
    | 1, 1 => d * α
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
        not_false_eq_true, one_ne_zero]
    · have h : (α * δ - β * γ) * (α * δ - β * γ)⁻¹ = 1 := mul_inv_cancel₀ hdet
      linear_combination h
    · ring
    · ring
    · have h : (α * δ - β * γ) * (α * δ - β * γ)⁻¹ = 1 := mul_inv_cancel₀ hdet
      linear_combination h
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
        not_false_eq_true, one_ne_zero]
    · have h : (α * δ - β * γ) * (α * δ - β * γ)⁻¹ = 1 := mul_inv_cancel₀ hdet
      linear_combination h
    · ring
    · ring
    · have h : (α * δ - β * γ) * (α * δ - β * γ)⁻¹ = 1 := mul_inv_cancel₀ hdet
      linear_combination h

lemma mobiusGL_def (α β γ δ : ℂ) (hdet : α * δ - β * γ ≠ 0) :
    (mobiusGL α β γ δ hdet : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => α
        | 0, 1 => β
        | 1, 0 => γ
        | 1, 1 => δ := rfl

@[simp, grind =]
lemma mobiusGL_zero_zero (α β γ δ : ℂ) (hdet : α * δ - β * γ ≠ 0) :
    mobiusGL α β γ δ hdet 0 0 = α := rfl

@[simp, grind =]
lemma mobiusGL_zero_one (α β γ δ : ℂ) (hdet : α * δ - β * γ ≠ 0) :
    mobiusGL α β γ δ hdet 0 1 = β := rfl

@[simp, grind =]
lemma mobiusGL_one_zero (α β γ δ : ℂ) (hdet : α * δ - β * γ ≠ 0) :
    mobiusGL α β γ δ hdet 1 0 = γ := rfl

@[simp, grind =]
lemma mobiusGL_one_one (α β γ δ : ℂ) (hdet : α * δ - β * γ ≠ 0) :
    mobiusGL α β γ δ hdet 1 1 = δ := rfl

@[simp]
lemma mobiusGL_det_val (α β γ δ : ℂ) (hdet : α * δ - β * γ ≠ 0) :
    (mobiusGL α β γ δ hdet : Matrix (Fin 2) (Fin 2) ℂ).det = α * δ - β * γ := by
  simp [Matrix.det_fin_two]

/-- Action of `mobiusGL α β γ δ hdet` on a finite complex number `z : ℂ`. -/
lemma mobiusGL_smul_coe (α β γ δ : ℂ) (hdet : α * δ - β * γ ≠ 0) (z : ℂ) :
    mobiusGL α β γ δ hdet • (z : OnePoint ℂ) =
      if γ * z + δ = 0 then ∞ else (((α * z + β) / (γ * z + δ) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  rfl

/-- Action of `mobiusGL α β γ δ hdet` on `∞ : OnePoint ℂ`. -/
lemma mobiusGL_smul_infty (α β γ δ : ℂ) (hdet : α * δ - β * γ ≠ 0) :
    mobiusGL α β γ δ hdet • (∞ : OnePoint ℂ) =
      if γ = 0 then ∞ else ((α / γ : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]
  rfl

/-! ### Left-ordered products and `N`-fold Möbius compositions -/

/-- Left-ordered matrix product `g N * ⋯ * g 1` in `GL (Fin 2) ℂ` representing the composition
`z ↦ g N • (⋯ (g 1 • z))`. -/
def mobiusSeqProd (g : ℕ → GL (Fin 2) ℂ) : ℕ → GL (Fin 2) ℂ
  | 0 => 1
  | n + 1 => g (n + 1) * mobiusSeqProd g n

lemma mobiusSeqProd_def (g : ℕ → GL (Fin 2) ℂ) :
    mobiusSeqProd g = Nat.rec 1 (fun n acc ↦ g (n + 1) * acc) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [mobiusSeqProd, ih]

@[simp, grind =]
lemma mobiusSeqProd_zero (g : ℕ → GL (Fin 2) ℂ) : mobiusSeqProd g 0 = 1 := rfl

@[simp, grind =]
lemma mobiusSeqProd_succ (g : ℕ → GL (Fin 2) ℂ) (n : ℕ) :
    mobiusSeqProd g (n + 1) = g (n + 1) * mobiusSeqProd g n := rfl

/-- The group action of `mobiusSeqProd g N` on `OnePoint ℂ` equals the `N`-fold functional
composition `f_N ∘ ⋯ ∘ f_1` of the individual Möbius transformations `f_k(z) = g k • z`. -/
theorem mobiusSeqProd_smul_eq_comp (g : ℕ → GL (Fin 2) ℂ) (N : ℕ) (z : OnePoint ℂ) :
    mobiusSeqProd g N • z = Nat.rec id (fun k F w ↦ g (k + 1) • F w) N z := by
  induction N with
  | zero => simp
  | succ n ih => simp [mul_smul, ih]

/-! ### Parabolic perturbation matrices and maps -/

/-- Unconditional `2 × 2` matrix representing `f(z) = ρ * z / (1 - z) + ε ^ 2`. -/
def parabolicPerturbMatrix (ρ ε : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => ρ - ε ^ 2
    | 0, 1 => ε ^ 2
    | 1, 0 => -1
    | 1, 1 => 1

lemma parabolicPerturbMatrix_def (ρ ε : ℂ) :
    parabolicPerturbMatrix ρ ε =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => ρ - ε ^ 2
        | 0, 1 => ε ^ 2
        | 1, 0 => -1
        | 1, 1 => 1 := rfl

@[simp, grind =]
lemma parabolicPerturbMatrix_zero_zero (ρ ε : ℂ) :
    parabolicPerturbMatrix ρ ε 0 0 = ρ - ε ^ 2 := rfl

@[simp, grind =]
lemma parabolicPerturbMatrix_zero_one (ρ ε : ℂ) :
    parabolicPerturbMatrix ρ ε 0 1 = ε ^ 2 := rfl

@[simp, grind =]
lemma parabolicPerturbMatrix_one_zero (ρ ε : ℂ) :
    parabolicPerturbMatrix ρ ε 1 0 = -1 := rfl

@[simp, grind =]
lemma parabolicPerturbMatrix_one_one (ρ ε : ℂ) :
    parabolicPerturbMatrix ρ ε 1 1 = 1 := rfl

@[simp]
lemma parabolicPerturbMatrix_det (ρ ε : ℂ) : (parabolicPerturbMatrix ρ ε).det = ρ := by
  simp [Matrix.det_fin_two]

/-- The perturbed parabolic Möbius transformation `z ↦ ρ * z / (1 - z) + ε ^ 2` as an element of
`GL (Fin 2) ℂ` whenever `ρ ≠ 0`. -/
def parabolicPerturbGL (ρ ε : ℂ) (hρ : ρ ≠ 0) : GL (Fin 2) ℂ :=
  mobiusGL (ρ - ε ^ 2) (ε ^ 2) (-1) 1 (by simpa using hρ)

lemma parabolicPerturbGL_def (ρ ε : ℂ) (hρ : ρ ≠ 0) :
    parabolicPerturbGL ρ ε hρ =
      mobiusGL (ρ - ε ^ 2) (ε ^ 2) (-1) 1 (by simpa using hρ) := rfl

@[simp, grind =]
lemma parabolicPerturbGL_coe (ρ ε : ℂ) (hρ : ρ ≠ 0) :
    (parabolicPerturbGL ρ ε hρ : Matrix (Fin 2) (Fin 2) ℂ) = parabolicPerturbMatrix ρ ε := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parabolicPerturbGL_def]

@[simp, grind =]
lemma parabolicPerturbGL_zero_zero (ρ ε : ℂ) (hρ : ρ ≠ 0) :
    parabolicPerturbGL ρ ε hρ 0 0 = ρ - ε ^ 2 := rfl

@[simp, grind =]
lemma parabolicPerturbGL_zero_one (ρ ε : ℂ) (hρ : ρ ≠ 0) :
    parabolicPerturbGL ρ ε hρ 0 1 = ε ^ 2 := rfl

@[simp, grind =]
lemma parabolicPerturbGL_one_zero (ρ ε : ℂ) (hρ : ρ ≠ 0) :
    parabolicPerturbGL ρ ε hρ 1 0 = -1 := rfl

@[simp, grind =]
lemma parabolicPerturbGL_one_one (ρ ε : ℂ) (hρ : ρ ≠ 0) :
    parabolicPerturbGL ρ ε hρ 1 1 = 1 := rfl

/-- Evaluation of `parabolicPerturbGL ρ ε hρ` on `z ∈ ℂ` away from the pole `z = 1`. -/
lemma parabolicPerturbGL_smul_coe (ρ ε : ℂ) (hρ : ρ ≠ 0) {z : ℂ} (hz : z ≠ 1) :
    parabolicPerturbGL ρ ε hρ • (z : OnePoint ℂ) =
      ((ρ * z / (1 - z) + ε ^ 2 : ℂ) : OnePoint ℂ) := by
  have hden : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [parabolicPerturbGL_def, mobiusGL_smul_coe]
  have hcond : (-1 : ℂ) * z + 1 ≠ 0 := by
    intro h
    apply hden
    linear_combination h
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
  congr 1
  have hden' : (-1 : ℂ) * z + 1 = 1 - z := by ring
  rw [hden']
  field_simp [hden]
  ring

/-- `parabolicPerturbGL ρ ε hρ` sends `1` to `∞`. -/
@[simp]
lemma parabolicPerturbGL_smul_one (ρ ε : ℂ) (hρ : ρ ≠ 0) :
    parabolicPerturbGL ρ ε hρ • ((1 : ℂ) : OnePoint ℂ) = ∞ := by
  rw [parabolicPerturbGL_def, mobiusGL_smul_coe]
  simp

/-- `parabolicPerturbGL ρ ε hρ` sends `∞` to `-ρ + ε ^ 2`. -/
@[simp]
lemma parabolicPerturbGL_smul_infty (ρ ε : ℂ) (hρ : ρ ≠ 0) :
    parabolicPerturbGL ρ ε hρ • (∞ : OnePoint ℂ) = ((-ρ + ε ^ 2 : ℂ) : OnePoint ℂ) := by
  rw [parabolicPerturbGL_def, mobiusGL_smul_infty]
  simp only [neg_eq_zero, one_ne_zero, ↓reduceIte]
  congr 1
  ring

/-- The `GL (Fin 2) ℂ` element representing the `N`-fold composition `f_N ∘ ⋯ ∘ f_1` of perturbed
parabolic Möbius maps `f_k(z) = ρ_k z / (1 - z) + ε_k^2`. -/
def parabolicCompGL (ρ ε : ℕ → ℂ) (hρ : ∀ k, ρ k ≠ 0) (N : ℕ) : GL (Fin 2) ℂ :=
  mobiusSeqProd (fun k ↦ parabolicPerturbGL (ρ k) (ε k) (hρ k)) N

lemma parabolicCompGL_def (ρ ε : ℕ → ℂ) (hρ : ∀ k, ρ k ≠ 0) (N : ℕ) :
    parabolicCompGL ρ ε hρ N =
      mobiusSeqProd (fun k ↦ parabolicPerturbGL (ρ k) (ε k) (hρ k)) N := rfl

@[simp, grind =]
lemma parabolicCompGL_zero (ρ ε : ℕ → ℂ) (hρ : ∀ k, ρ k ≠ 0) :
    parabolicCompGL ρ ε hρ 0 = 1 := rfl

@[simp, grind =]
lemma parabolicCompGL_succ (ρ ε : ℕ → ℂ) (hρ : ∀ k, ρ k ≠ 0) (N : ℕ) :
    parabolicCompGL ρ ε hρ (N + 1) =
      parabolicPerturbGL (ρ (N + 1)) (ε (N + 1)) (hρ (N + 1)) * parabolicCompGL ρ ε hρ N := rfl

/-- The `N`-fold composition `f_N ∘ ⋯ ∘ f_1` acting on the Riemann sphere `OnePoint ℂ`. -/
def parabolicCompMap (ρ ε : ℕ → ℂ) (hρ : ∀ k, ρ k ≠ 0) (N : ℕ) (z : OnePoint ℂ) :
    OnePoint ℂ :=
  parabolicCompGL ρ ε hρ N • z

lemma parabolicCompMap_def (ρ ε : ℕ → ℂ) (hρ : ∀ k, ρ k ≠ 0) (N : ℕ) (z : OnePoint ℂ) :
    parabolicCompMap ρ ε hρ N z = parabolicCompGL ρ ε hρ N • z := rfl

@[simp, grind =]
lemma parabolicCompMap_zero (ρ ε : ℕ → ℂ) (hρ : ∀ k, ρ k ≠ 0) (z : OnePoint ℂ) :
    parabolicCompMap ρ ε hρ 0 z = z := by
  simp [parabolicCompMap_def]

@[simp, grind =]
lemma parabolicCompMap_succ (ρ ε : ℕ → ℂ) (hρ : ∀ k, ρ k ≠ 0) (N : ℕ) (z : OnePoint ℂ) :
    parabolicCompMap ρ ε hρ (N + 1) z =
      parabolicPerturbGL (ρ (N + 1)) (ε (N + 1)) (hρ (N + 1)) •
        parabolicCompMap ρ ε hρ N z := by
  simp [parabolicCompMap_def, mul_smul]

theorem parabolicCompMap_eq_comp (ρ ε : ℕ → ℂ) (hρ : ∀ k, ρ k ≠ 0) (N : ℕ) (z : OnePoint ℂ) :
    parabolicCompMap ρ ε hρ N z =
      Nat.rec id (fun k F w ↦ parabolicPerturbGL (ρ (k + 1)) (ε (k + 1)) (hρ (k + 1)) • F w)
        N z :=
  mobiusSeqProd_smul_eq_comp _ N z

/-! ### General composition recurrence (Lemma `generalFormComposition`) -/

/-- General three-term recurrence for the lower row entries `C_k, D_k` in a composition of Möbius
transformations with nonzero lower-left entries `γ_k`. -/
def genCompRec (α β γ δ : ℕ → ℂ) (x₀ x₁ : ℂ) : ℕ → ℂ
  | 0 => x₀
  | 1 => x₁
  | k + 2 =>
      (δ (k + 2) + γ (k + 2) * α (k + 1) / γ (k + 1)) * genCompRec α β γ δ x₀ x₁ (k + 1) -
        (γ (k + 2) / γ (k + 1)) * (α (k + 1) * δ (k + 1) - β (k + 1) * γ (k + 1)) *
          genCompRec α β γ δ x₀ x₁ k

@[simp, grind =]
lemma genCompRec_zero (α β γ δ : ℕ → ℂ) (x₀ x₁ : ℂ) :
    genCompRec α β γ δ x₀ x₁ 0 = x₀ := rfl

@[simp, grind =]
lemma genCompRec_one (α β γ δ : ℕ → ℂ) (x₀ x₁ : ℂ) :
    genCompRec α β γ δ x₀ x₁ 1 = x₁ := rfl

@[simp, grind =]
lemma genCompRec_add_two (α β γ δ : ℕ → ℂ) (x₀ x₁ : ℂ) (k : ℕ) :
    genCompRec α β γ δ x₀ x₁ (k + 2) =
      (δ (k + 2) + γ (k + 2) * α (k + 1) / γ (k + 1)) * genCompRec α β γ δ x₀ x₁ (k + 1) -
        (γ (k + 2) / γ (k + 1)) * (α (k + 1) * δ (k + 1) - β (k + 1) * γ (k + 1)) *
          genCompRec α β γ δ x₀ x₁ k := rfl

/-- Sequence `C_k` of lower-left entries in the composition `f_k ∘ ⋯ ∘ f_1`. -/
def genCompC (α β γ δ : ℕ → ℂ) (k : ℕ) : ℂ :=
  genCompRec α β γ δ 0 (γ 1) k

lemma genCompC_def (α β γ δ : ℕ → ℂ) (k : ℕ) :
    genCompC α β γ δ k = genCompRec α β γ δ 0 (γ 1) k := rfl

@[simp, grind =]
lemma genCompC_zero (α β γ δ : ℕ → ℂ) : genCompC α β γ δ 0 = 0 := rfl

@[simp, grind =]
lemma genCompC_one (α β γ δ : ℕ → ℂ) : genCompC α β γ δ 1 = γ 1 := rfl

@[simp, grind =]
lemma genCompC_add_two (α β γ δ : ℕ → ℂ) (k : ℕ) :
    genCompC α β γ δ (k + 2) =
      (δ (k + 2) + γ (k + 2) * α (k + 1) / γ (k + 1)) * genCompC α β γ δ (k + 1) -
        (γ (k + 2) / γ (k + 1)) * (α (k + 1) * δ (k + 1) - β (k + 1) * γ (k + 1)) *
          genCompC α β γ δ k := rfl

/-- Sequence `D_k` of lower-right entries in the composition `f_k ∘ ⋯ ∘ f_1`. -/
def genCompD (α β γ δ : ℕ → ℂ) (k : ℕ) : ℂ :=
  genCompRec α β γ δ 1 (δ 1) k

lemma genCompD_def (α β γ δ : ℕ → ℂ) (k : ℕ) :
    genCompD α β γ δ k = genCompRec α β γ δ 1 (δ 1) k := rfl

@[simp, grind =]
lemma genCompD_zero (α β γ δ : ℕ → ℂ) : genCompD α β γ δ 0 = 1 := rfl

@[simp, grind =]
lemma genCompD_one (α β γ δ : ℕ → ℂ) : genCompD α β γ δ 1 = δ 1 := rfl

@[simp, grind =]
lemma genCompD_add_two (α β γ δ : ℕ → ℂ) (k : ℕ) :
    genCompD α β γ δ (k + 2) =
      (δ (k + 2) + γ (k + 2) * α (k + 1) / γ (k + 1)) * genCompD α β γ δ (k + 1) -
        (γ (k + 2) / γ (k + 1)) * (α (k + 1) * δ (k + 1) - β (k + 1) * γ (k + 1)) *
          genCompD α β γ δ k := rfl

/-- Sequence `A_k` of upper-left entries in the composition `f_k ∘ ⋯ ∘ f_1`. -/
def genCompA (α β γ δ : ℕ → ℂ) (k : ℕ) : ℂ :=
  (genCompC α β γ δ (k + 1) - δ (k + 1) * genCompC α β γ δ k) / γ (k + 1)

lemma genCompA_def (α β γ δ : ℕ → ℂ) (k : ℕ) :
    genCompA α β γ δ k =
      (genCompC α β γ δ (k + 1) - δ (k + 1) * genCompC α β γ δ k) / γ (k + 1) := rfl

/-- Sequence `B_k` of upper-right entries in the composition `f_k ∘ ⋯ ∘ f_1`. -/
def genCompB (α β γ δ : ℕ → ℂ) (k : ℕ) : ℂ :=
  (genCompD α β γ δ (k + 1) - δ (k + 1) * genCompD α β γ δ k) / γ (k + 1)

lemma genCompB_def (α β γ δ : ℕ → ℂ) (k : ℕ) :
    genCompB α β γ δ k =
      (genCompD α β γ δ (k + 1) - δ (k + 1) * genCompD α β γ δ k) / γ (k + 1) := rfl

@[simp]
lemma genCompA_zero (α β γ δ : ℕ → ℂ) (hγ : γ 1 ≠ 0) : genCompA α β γ δ 0 = 1 := by
  simp [genCompA_def, hγ]

@[simp]
lemma genCompB_zero (α β γ δ : ℕ → ℂ) : genCompB α β γ δ 0 = 0 := by
  simp [genCompB_def]

/-- Matrix entries of `mobiusSeqProd` for `f_k(z) = (α_k z + β_k) / (γ_k z + δ_k)` with `γ_k ≠ 0`
satisfy the general recurrence relations of `genCompA`, `genCompB`, `genCompC`, `genCompD`. -/
lemma mobiusSeqProd_entries_eq_genComp (α β γ δ : ℕ → ℂ) (hγ : ∀ k, γ k ≠ 0)
    (hdet : ∀ k, α k * δ k - β k * γ k ≠ 0) (N : ℕ) :
    let G := mobiusSeqProd (fun k ↦ mobiusGL (α k) (β k) (γ k) (δ k) (hdet k)) N
    G 0 0 = genCompA α β γ δ N ∧ G 0 1 = genCompB α β γ δ N ∧
      G 1 0 = genCompC α β γ δ N ∧ G 1 1 = genCompD α β γ δ N := by
  induction N with
  | zero =>
    simp [hγ 1]
  | succ N ih =>
    rcases ih with ⟨ihA, ihB, ihC, ihD⟩
    have hγ1 : γ (N + 1) ≠ 0 := hγ (N + 1)
    have hγ2 : γ (N + 2) ≠ 0 := hγ (N + 2)
    have hC1 : genCompC α β γ δ (N + 1) =
        γ (N + 1) * genCompA α β γ δ N + δ (N + 1) * genCompC α β γ δ N := by
      rw [genCompA_def]
      field_simp [hγ1]
      ring
    have hD1 : genCompD α β γ δ (N + 1) =
        γ (N + 1) * genCompB α β γ δ N + δ (N + 1) * genCompD α β γ δ N := by
      rw [genCompB_def]
      field_simp [hγ1]
      ring
    have hC2 : genCompC α β γ δ (N + 2) =
        γ (N + 2) * (α (N + 1) * genCompA α β γ δ N + β (N + 1) * genCompC α β γ δ N) +
          δ (N + 2) * (γ (N + 1) * genCompA α β γ δ N + δ (N + 1) * genCompC α β γ δ N) := by
      rw [genCompC_add_two, hC1, genCompA_def]
      field_simp [hγ1]
      ring
    have hD2 : genCompD α β γ δ (N + 2) =
        γ (N + 2) * (α (N + 1) * genCompB α β γ δ N + β (N + 1) * genCompD α β γ δ N) +
          δ (N + 2) * (γ (N + 1) * genCompB α β γ δ N + δ (N + 1) * genCompD α β γ δ N) := by
      rw [genCompD_add_two, hD1, genCompB_def]
      field_simp [hγ1]
      ring
    have hA1 : genCompA α β γ δ (N + 1) =
        α (N + 1) * genCompA α β γ δ N + β (N + 1) * genCompC α β γ δ N := by
      rw [genCompA_def, hC2, hC1]
      field_simp [hγ2]
      ring
    have hB1 : genCompB α β γ δ (N + 1) =
        α (N + 1) * genCompB α β γ δ N + β (N + 1) * genCompD α β γ δ N := by
      rw [genCompB_def, hD2, hD1]
      field_simp [hγ2]
      ring
    dsimp only
    rw [mobiusSeqProd_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mobiusGL_zero_zero, mobiusGL_zero_one,
        ihA, ihC, hA1]
    · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mobiusGL_zero_zero, mobiusGL_zero_one,
        ihB, ihD, hB1]
    · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mobiusGL_one_zero, mobiusGL_one_one,
        ihA, ihC, hC1]
    · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mobiusGL_one_zero, mobiusGL_one_one,
        ihB, ihD, hD1]

/-- **Composition of general Möbius transformations**: when `γ_k ≠ 0` and
`α_k δ_k - β_k γ_k ≠ 0` for all `k`, the `N`-fold composition `f_N ∘ ⋯ ∘ f_1` acts on
`OnePoint ℂ` via the matrix `[[A_N, B_N], [C_N, D_N]]` determined by `genCompA`, `genCompB`,
`genCompC`, `genCompD`. -/
theorem generalFormComposition (α β γ δ : ℕ → ℂ) (hγ : ∀ k, γ k ≠ 0)
    (hdet : ∀ k, α k * δ k - β k * γ k ≠ 0) (N : ℕ) :
    let G := mobiusSeqProd (fun k ↦ mobiusGL (α k) (β k) (γ k) (δ k) (hdet k)) N
    G 0 0 = genCompA α β γ δ N ∧ G 0 1 = genCompB α β γ δ N ∧
      G 1 0 = genCompC α β γ δ N ∧ G 1 1 = genCompD α β γ δ N ∧
      (∀ z : ℂ, G • (z : OnePoint ℂ) =
        if genCompC α β γ δ N * z + genCompD α β γ δ N = 0 then ∞
        else (((genCompA α β γ δ N * z + genCompB α β γ δ N) /
          (genCompC α β γ δ N * z + genCompD α β γ δ N) : ℂ) : OnePoint ℂ)) ∧
      (G • (∞ : OnePoint ℂ) =
        if genCompC α β γ δ N = 0 then ∞
        else ((genCompA α β γ δ N / genCompC α β γ δ N : ℂ) : OnePoint ℂ)) := by
  have h := mobiusSeqProd_entries_eq_genComp α β γ δ hγ hdet N
  rcases h with ⟨hA, hB, hC, hD⟩
  refine ⟨hA, hB, hC, hD, ?_, ?_⟩
  · intro z
    rw [OnePoint.smul_some_eq_ite, hA, hB, hC, hD]
  · rw [OnePoint.smul_infty_eq_ite, hA, hC]

/-! ### Perturbation recurrences `q_k`, `r_k`, `T_k`, and `s_k` -/

/-- General second-order perturbation recurrence
`x_{k+2} = (1 + ρ₀ + a (k + 1)) x_{k+1} - (ρ₀ + b (k + 1)) x_k`. -/
def pertRec (ρ₀ : ℂ) (a b : ℕ → ℂ) (x₀ x₁ : ℂ) : ℕ → ℂ
  | 0 => x₀
  | 1 => x₁
  | k + 2 =>
      (1 + ρ₀ + a (k + 1)) * pertRec ρ₀ a b x₀ x₁ (k + 1) -
        (ρ₀ + b (k + 1)) * pertRec ρ₀ a b x₀ x₁ k

lemma pertRec_def (ρ₀ : ℂ) (a b : ℕ → ℂ) (x₀ x₁ : ℂ) :
    pertRec ρ₀ a b x₀ x₁ =
      Nat.rec x₀ (fun k _ ↦ Nat.rec x₁
        (fun m _ ↦ (1 + ρ₀ + a (m + 1)) * pertRec ρ₀ a b x₀ x₁ (m + 1) -
          (ρ₀ + b (m + 1)) * pertRec ρ₀ a b x₀ x₁ m) k) := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

@[simp, grind =]
lemma pertRec_zero (ρ₀ : ℂ) (a b : ℕ → ℂ) (x₀ x₁ : ℂ) : pertRec ρ₀ a b x₀ x₁ 0 = x₀ := rfl

@[simp, grind =]
lemma pertRec_one (ρ₀ : ℂ) (a b : ℕ → ℂ) (x₀ x₁ : ℂ) : pertRec ρ₀ a b x₀ x₁ 1 = x₁ := rfl

@[simp, grind =]
lemma pertRec_add_two (ρ₀ : ℂ) (a b : ℕ → ℂ) (x₀ x₁ : ℂ) (k : ℕ) :
    pertRec ρ₀ a b x₀ x₁ (k + 2) =
      (1 + ρ₀ + a (k + 1)) * pertRec ρ₀ a b x₀ x₁ (k + 1) -
        (ρ₀ + b (k + 1)) * pertRec ρ₀ a b x₀ x₁ k := rfl

/-- The sequence `q_k` starting at `q_0 = 0, q_1 = 1` with recurrence
`q_{k+1} = (1 + ρ_k - ε_k^2) q_k - ρ_k q_{k-1}`. -/
def polyQ (ρ ε : ℕ → ℂ) (k : ℕ) : ℂ :=
  pertRec 0 (fun j ↦ ρ j - ε j ^ 2) ρ 0 1 k

lemma polyQ_def (ρ ε : ℕ → ℂ) (k : ℕ) :
    polyQ ρ ε k = pertRec 0 (fun j ↦ ρ j - ε j ^ 2) ρ 0 1 k := rfl

@[simp, grind =]
lemma polyQ_zero (ρ ε : ℕ → ℂ) : polyQ ρ ε 0 = 0 := rfl

@[simp, grind =]
lemma polyQ_one (ρ ε : ℕ → ℂ) : polyQ ρ ε 1 = 1 := rfl

@[simp, grind =]
lemma polyQ_add_two (ρ ε : ℕ → ℂ) (k : ℕ) :
    polyQ ρ ε (k + 2) =
      (1 + ρ (k + 1) - ε (k + 1) ^ 2) * polyQ ρ ε (k + 1) -
        ρ (k + 1) * polyQ ρ ε k := by
  simp only [polyQ_def, pertRec_add_two, add_zero, zero_add]
  ring

/-- The sequence `r_k` starting at `r_0 = 1, r_1 = 1` with recurrence
`r_{k+1} = (1 + ρ_k - ε_k^2) r_k - ρ_k r_{k-1}`. -/
def polyR (ρ ε : ℕ → ℂ) (k : ℕ) : ℂ :=
  pertRec 0 (fun j ↦ ρ j - ε j ^ 2) ρ 1 1 k

lemma polyR_def (ρ ε : ℕ → ℂ) (k : ℕ) :
    polyR ρ ε k = pertRec 0 (fun j ↦ ρ j - ε j ^ 2) ρ 1 1 k := rfl

@[simp, grind =]
lemma polyR_zero (ρ ε : ℕ → ℂ) : polyR ρ ε 0 = 1 := rfl

@[simp, grind =]
lemma polyR_one (ρ ε : ℕ → ℂ) : polyR ρ ε 1 = 1 := rfl

@[simp, grind =]
lemma polyR_add_two (ρ ε : ℕ → ℂ) (k : ℕ) :
    polyR ρ ε (k + 2) =
      (1 + ρ (k + 1) - ε (k + 1) ^ 2) * polyR ρ ε (k + 1) -
        ρ (k + 1) * polyR ρ ε k := by
  simp only [polyR_def, pertRec_add_two, add_zero, zero_add]
  ring

/-- Unperturbed autonomous sequence `T_k` with `T_0 = 0, T_1 = 1` and
`T_{k+1} = (1 + ρ₀) T_k - ρ₀ T_{k-1}`. -/
def unpertT (ρ₀ : ℂ) (k : ℕ) : ℂ :=
  pertRec ρ₀ 0 0 0 1 k

lemma unpertT_def (ρ₀ : ℂ) (k : ℕ) : unpertT ρ₀ k = pertRec ρ₀ 0 0 0 1 k := rfl

@[simp, grind =]
lemma unpertT_zero (ρ₀ : ℂ) : unpertT ρ₀ 0 = 0 := rfl

@[simp, grind =]
lemma unpertT_one (ρ₀ : ℂ) : unpertT ρ₀ 1 = 1 := rfl

@[simp, grind =]
lemma unpertT_add_two (ρ₀ : ℂ) (k : ℕ) :
    unpertT ρ₀ (k + 2) = (1 + ρ₀) * unpertT ρ₀ (k + 1) - ρ₀ * unpertT ρ₀ k := by
  simp [unpertT_def]

/-- Shifted sequence `s_k` with `s_0 = 0, s_1 = 1` and shifted coefficients
`a (k + 1), b (k + 1)`. -/
def shiftedPoly (ρ₀ : ℂ) (a b : ℕ → ℂ) (k : ℕ) : ℂ :=
  pertRec ρ₀ (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) 0 1 k

lemma shiftedPoly_def (ρ₀ : ℂ) (a b : ℕ → ℂ) (k : ℕ) :
    shiftedPoly ρ₀ a b k = pertRec ρ₀ (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) 0 1 k := rfl

@[simp, grind =]
lemma shiftedPoly_zero (ρ₀ : ℂ) (a b : ℕ → ℂ) : shiftedPoly ρ₀ a b 0 = 0 := rfl

@[simp, grind =]
lemma shiftedPoly_one (ρ₀ : ℂ) (a b : ℕ → ℂ) : shiftedPoly ρ₀ a b 1 = 1 := rfl

@[simp, grind =]
lemma shiftedPoly_add_two (ρ₀ : ℂ) (a b : ℕ → ℂ) (k : ℕ) :
    shiftedPoly ρ₀ a b (k + 2) =
      (1 + ρ₀ + a (k + 2)) * shiftedPoly ρ₀ a b (k + 1) -
        (ρ₀ + b (k + 2)) * shiftedPoly ρ₀ a b k := by
  simp [shiftedPoly_def]

/-- Re-expressing `polyQ` in shifted perturbation form around `ρ₀`. -/
lemma polyQ_eq_pertRec (ρ₀ : ℂ) (ρ ε : ℕ → ℂ) (k : ℕ) :
    polyQ ρ ε k = pertRec ρ₀ (fun j ↦ ρ j - ρ₀ - ε j ^ 2) (fun j ↦ ρ j - ρ₀) 0 1 k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    simp only [polyQ_add_two, pertRec_add_two, ih0, ih1]
    ring

/-- Re-expressing `polyR` in shifted perturbation form around `ρ₀`. -/
lemma polyR_eq_pertRec (ρ₀ : ℂ) (ρ ε : ℕ → ℂ) (k : ℕ) :
    polyR ρ ε k = pertRec ρ₀ (fun j ↦ ρ j - ρ₀ - ε j ^ 2) (fun j ↦ ρ j - ρ₀) 1 1 k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    simp only [polyR_add_two, pertRec_add_two, ih0, ih1]
    ring

/-! ### Unconditional matrix product and Section 2 parabolic composition lemmas -/

/-- Auxiliary `2 × 2` matrix `[[q_{N+1} - q_N, r_N - r_{N+1}], [-q_N, r_N]]` formed by `polyQ` and
`polyR`. -/
def polyQRMatrix (ρ ε : ℕ → ℂ) (N : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => polyQ ρ ε (N + 1) - polyQ ρ ε N
    | 0, 1 => polyR ρ ε N - polyR ρ ε (N + 1)
    | 1, 0 => -polyQ ρ ε N
    | 1, 1 => polyR ρ ε N

lemma polyQRMatrix_def (ρ ε : ℕ → ℂ) (N : ℕ) :
    polyQRMatrix ρ ε N =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => polyQ ρ ε (N + 1) - polyQ ρ ε N
        | 0, 1 => polyR ρ ε N - polyR ρ ε (N + 1)
        | 1, 0 => -polyQ ρ ε N
        | 1, 1 => polyR ρ ε N := rfl

@[simp, grind =]
lemma polyQRMatrix_zero_zero (ρ ε : ℕ → ℂ) (N : ℕ) :
    polyQRMatrix ρ ε N 0 0 = polyQ ρ ε (N + 1) - polyQ ρ ε N := rfl

@[simp, grind =]
lemma polyQRMatrix_zero_one (ρ ε : ℕ → ℂ) (N : ℕ) :
    polyQRMatrix ρ ε N 0 1 = polyR ρ ε N - polyR ρ ε (N + 1) := rfl

@[simp, grind =]
lemma polyQRMatrix_one_zero (ρ ε : ℕ → ℂ) (N : ℕ) :
    polyQRMatrix ρ ε N 1 0 = -polyQ ρ ε N := rfl

@[simp, grind =]
lemma polyQRMatrix_one_one (ρ ε : ℕ → ℂ) (N : ℕ) :
    polyQRMatrix ρ ε N 1 1 = polyR ρ ε N := rfl

/-- Unconditional left matrix product `M N * ⋯ * M 1` for `parabolicPerturbMatrix`. -/
private def parabolicMatrixProd (ρ ε : ℕ → ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => parabolicPerturbMatrix (ρ (n + 1)) (ε (n + 1)) * parabolicMatrixProd ρ ε n

/-- Unconditional matrix product formula: for any sequences `ρ ε : ℕ → ℂ`, the left product of
`parabolicPerturbMatrix (ρ k) (ε k)` over `k = 1, …, N` equals `polyQRMatrix ρ ε N`. -/
theorem parabolicPerturbMatrixProd (ρ ε : ℕ → ℂ) (N : ℕ) :
    Nat.rec (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (fun k acc ↦ parabolicPerturbMatrix (ρ (k + 1)) (ε (k + 1)) * acc) N =
      polyQRMatrix ρ ε N := by
  have haux : ∀ n : ℕ, parabolicMatrixProd ρ ε n = polyQRMatrix ρ ε n := by
    intro n
    induction n with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [parabolicMatrixProd]
    | succ n ih =>
      rw [parabolicMatrixProd, ih]
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
          parabolicPerturbMatrix_zero_zero, parabolicPerturbMatrix_zero_one,
          polyQRMatrix_zero_zero, polyQRMatrix_one_zero, polyQ_add_two]
        ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          parabolicPerturbMatrix_zero_zero, parabolicPerturbMatrix_zero_one,
          polyQRMatrix_zero_one, polyQRMatrix_one_one, polyR_add_two]
        ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          parabolicPerturbMatrix_one_zero, parabolicPerturbMatrix_one_one,
          polyQRMatrix_zero_zero, polyQRMatrix_one_zero]
        ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_one,
          parabolicPerturbMatrix_one_zero, parabolicPerturbMatrix_one_one,
          polyQRMatrix_zero_one, polyQRMatrix_one_one]
        ring
  have heq : ∀ n : ℕ,
      Nat.rec (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (fun k acc ↦ parabolicPerturbMatrix (ρ (k + 1)) (ε (k + 1)) * acc) n =
        parabolicMatrixProd ρ ε n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (parabolicPerturbMatrix (ρ (n + 1)) (ε (n + 1)) * ·) ih
  rw [heq N, haux N]

/-- Determinant identity for `polyQRMatrix ρ ε N` (Casorati determinant of `q_k, r_k`):
`(q_{N+1} - q_N) * r_N - (r_N - r_{N+1}) * (-q_N) = ∏ k ∈ Finset.Icc 1 N, ρ k`. -/
theorem det_polyQRMatrix (ρ ε : ℕ → ℂ) (N : ℕ) :
    (polyQ ρ ε (N + 1) - polyQ ρ ε N) * polyR ρ ε N -
        (polyR ρ ε N - polyR ρ ε (N + 1)) * (-polyQ ρ ε N) =
      ∏ k ∈ Finset.Icc 1 N, ρ k := by
  have hdet : ∀ n : ℕ, (parabolicMatrixProd ρ ε n).det = ∏ k ∈ Finset.Icc 1 n, ρ k := by
    intro n
    induction n with
    | zero => simp [parabolicMatrixProd]
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [parabolicMatrixProd, Matrix.det_mul, ih, parabolicPerturbMatrix_det, hIcc,
        Finset.prod_insert (by simp)]
  have haux : Nat.rec (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (fun k acc ↦ parabolicPerturbMatrix (ρ (k + 1)) (ε (k + 1)) * acc) N =
      parabolicMatrixProd ρ ε N := by
    induction N with
    | zero => rfl
    | succ n ih => exact congrArg (parabolicPerturbMatrix (ρ (n + 1)) (ε (n + 1)) * ·) ih
  have hdetN : (polyQRMatrix ρ ε N).det = ∏ k ∈ Finset.Icc 1 N, ρ k := by
    rw [← parabolicPerturbMatrixProd, haux, hdet N]
  rw [Matrix.det_fin_two] at hdetN
  simpa using hdetN

/-- **Composition of perturbed parabolic Möbius maps**:
for `hρ : ∀ k, ρ k ≠ 0`, `parabolicCompGL ρ ε hρ N` has matrix `polyQRMatrix ρ ε N`, and
`parabolicCompMap ρ ε hρ N` acts on `z : ℂ` as
`((q_{N+1} - q_N) z + (r_N - r_{N+1})) / (-q_N z + r_N)` (and `∞` when the denominator vanishes). -/
theorem recursivePoly_composition (ρ ε : ℕ → ℂ) (hρ : ∀ k, ρ k ≠ 0) (N : ℕ) :
    (parabolicCompGL ρ ε hρ N : Matrix (Fin 2) (Fin 2) ℂ) = polyQRMatrix ρ ε N ∧
      (∀ z : ℂ, parabolicCompMap ρ ε hρ N (z : OnePoint ℂ) =
        if (-polyQ ρ ε N * z + polyR ρ ε N) = 0 then ∞
        else ((((polyQ ρ ε (N + 1) - polyQ ρ ε N) * z + (polyR ρ ε N - polyR ρ ε (N + 1))) /
          (-polyQ ρ ε N * z + polyR ρ ε N) : ℂ) : OnePoint ℂ)) ∧
      (parabolicCompMap ρ ε hρ N ∞ =
        if polyQ ρ ε N = 0 then ∞
        else (((polyQ ρ ε (N + 1) - polyQ ρ ε N) / (-polyQ ρ ε N) : ℂ) : OnePoint ℂ)) := by
  have hmat : ∀ n : ℕ, (parabolicCompGL ρ ε hρ n : Matrix (Fin 2) (Fin 2) ℂ) =
      polyQRMatrix ρ ε n := by
    intro n
    have hprod : (parabolicCompGL ρ ε hρ n : Matrix (Fin 2) (Fin 2) ℂ) =
        parabolicMatrixProd ρ ε n := by
      induction n with
      | zero => simp [parabolicMatrixProd]
      | succ n ih =>
        rw [parabolicCompGL_succ, Units.val_mul, ih, parabolicPerturbGL_coe, parabolicMatrixProd]
    have hrec : ∀ m : ℕ, Nat.rec (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (fun k acc ↦ parabolicPerturbMatrix (ρ (k + 1)) (ε (k + 1)) * acc) m =
        parabolicMatrixProd ρ ε m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => exact congrArg (parabolicPerturbMatrix (ρ (m + 1)) (ε (m + 1)) * ·) ih
    rw [hprod, ← hrec n, parabolicPerturbMatrixProd]
  refine ⟨hmat N, ?_, ?_⟩
  · intro z
    rw [parabolicCompMap_def, OnePoint.smul_some_eq_ite]
    have h00 : parabolicCompGL ρ ε hρ N 0 0 = polyQ ρ ε (N + 1) - polyQ ρ ε N := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hmat N)
    have h01 : parabolicCompGL ρ ε hρ N 0 1 = polyR ρ ε N - polyR ρ ε (N + 1) := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (hmat N)
    have h10 : parabolicCompGL ρ ε hρ N 1 0 = -polyQ ρ ε N := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) (hmat N)
    have h11 : parabolicCompGL ρ ε hρ N 1 1 = polyR ρ ε N := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) (hmat N)
    rw [h00, h01, h10, h11]
  · rw [parabolicCompMap_def, OnePoint.smul_infty_eq_ite]
    have h00 : parabolicCompGL ρ ε hρ N 0 0 = polyQ ρ ε (N + 1) - polyQ ρ ε N := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hmat N)
    have h10 : parabolicCompGL ρ ε hρ N 1 0 = -polyQ ρ ε N := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) (hmat N)
    rw [h00, h10]
    simp only [neg_eq_zero]

/-- When `ε ≡ 0`, the sequence `r_k` is identically `1`. -/
@[simp]
lemma polyR_zero_eps (ρ : ℕ → ℂ) (k : ℕ) : polyR ρ 0 k = 1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    simp only [polyR_add_two, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, ih1, ih0, mul_one]
    ring

/-- Explicit formula for `q_{N+1} - q_N` when `ε ≡ 0`:
`polyQ ρ 0 (N + 1) - polyQ ρ 0 N = ∏ k ∈ Finset.Icc 1 N, ρ k`. -/
lemma polyQ_diff_zero_eps (ρ : ℕ → ℂ) (N : ℕ) :
    polyQ ρ 0 (N + 1) - polyQ ρ 0 N = ∏ k ∈ Finset.Icc 1 N, ρ k := by
  have h := det_polyQRMatrix ρ 0 N
  simpa using h

/-- **Purely multiplicative specialization**:
when `ε ≡ 0`, `polyR ρ 0 N = 1`, `B_N = 0`, `D_N = 1`,
`A_N = q_{N+1} - q_N = ∏ k ∈ Finset.Icc 1 N, ρ k`, and
`parabolicCompMap ρ 0 hρ N z = ((q_{N+1} - q_N) z) / (-q_N z + 1)`. -/
theorem onlyRho_composition (ρ : ℕ → ℂ) (hρ : ∀ k, ρ k ≠ 0) (N : ℕ) :
    polyR ρ 0 N = 1 ∧
      polyQ ρ 0 (N + 1) - polyQ ρ 0 N = ∏ k ∈ Finset.Icc 1 N, ρ k ∧
      (parabolicCompGL ρ 0 hρ N : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        polyQ ρ 0 (N + 1) - polyQ ρ 0 N ∧
      (parabolicCompGL ρ 0 hρ N : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧
      (parabolicCompGL ρ 0 hρ N : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -polyQ ρ 0 N ∧
      (parabolicCompGL ρ 0 hρ N : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 ∧
      (∀ z : ℂ, parabolicCompMap ρ 0 hρ N (z : OnePoint ℂ) =
        if (-polyQ ρ 0 N * z + 1) = 0 then ∞
        else (((polyQ ρ 0 (N + 1) - polyQ ρ 0 N) * z / (-polyQ ρ 0 N * z + 1) : ℂ) :
          OnePoint ℂ)) := by
  have hrec := recursivePoly_composition ρ 0 hρ N
  rcases hrec with ⟨hmat, hz, -⟩
  have h00 : (parabolicCompGL ρ 0 hρ N : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      polyQ ρ 0 (N + 1) - polyQ ρ 0 N := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmat
  have h01 : (parabolicCompGL ρ 0 hρ N : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmat
    simpa using this
  have h10 : (parabolicCompGL ρ 0 hρ N : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -polyQ ρ 0 N := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hmat
  have h11 : (parabolicCompGL ρ 0 hρ N : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hmat
    simpa using this
  refine ⟨polyR_zero_eps ρ N, polyQ_diff_zero_eps ρ N, h00, h01, h10, h11, fun z ↦ ?_⟩
  simpa using hz z

/-! ### Compact uniform convergence to the identity -/

/-- **Compact uniform convergence criterion for Möbius sequences**:
if `g N : GL (Fin 2) ℂ` has entries `(0, 0) → α` (`α ≠ 0`), `(0, 1) → 0`, `(1, 0) → 0`,
`(1, 1) → α`, then on every compact set `K ⊆ ℂ`, eventually `(g N) • (z : OnePoint ℂ) ≠ ∞` for
all `z ∈ K`, and `OnePoint.affineChart ((g N) • (z : OnePoint ℂ))` converges uniformly on `K` to
`id`. -/
theorem tendstoUniformlyOn_id_of_mobius (g : ℕ → GL (Fin 2) ℂ) {α : ℂ} (hα : α ≠ 0)
    (h00 : Tendsto (fun N ↦ g N 0 0) atTop (𝓝 α))
    (h01 : Tendsto (fun N ↦ g N 0 1) atTop (𝓝 0))
    (h10 : Tendsto (fun N ↦ g N 1 0) atTop (𝓝 0))
    (h11 : Tendsto (fun N ↦ g N 1 1) atTop (𝓝 α))
    {K : Set ℂ} (hK : IsCompact K) :
    (∀ᶠ N in atTop, ∀ z ∈ K, g N • (z : OnePoint ℂ) ≠ ∞) ∧
      TendstoUniformlyOn (fun N (z : ℂ) ↦ OnePoint.affineChart (g N • (z : OnePoint ℂ)))
        id atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hK_norm : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz ↦ by
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    exact le_trans hzR (le_max_left R 1)
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hev_c : ∀ᶠ N in atTop, ‖g N 1 0‖ * M ≤ ‖α‖ / 4 := by
    have hlim : Tendsto (fun N ↦ ‖g N 1 0‖ * M) atTop (𝓝 0) := by
      simpa using h10.norm.mul_const M
    exact ((tendsto_order.mp hlim).2 (‖α‖ / 4) (by positivity)).mono fun _ h ↦ h.le
  have hev_d : ∀ᶠ N in atTop, ‖g N 1 1 - α‖ ≤ ‖α‖ / 4 := by
    have hlim : Tendsto (fun N ↦ ‖g N 1 1 - α‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h11
    exact ((tendsto_order.mp hlim).2 (‖α‖ / 4) (by positivity)).mono fun _ h ↦ h.le
  have hden_lb : ∀ᶠ N in atTop, ∀ z ∈ K, ‖α‖ / 2 ≤ ‖g N 1 0 * z + g N 1 1‖ := by
    filter_upwards [hev_c, hev_d] with N hc hd z hz
    have hcz : ‖g N 1 0 * z‖ ≤ ‖α‖ / 4 := by
      rw [norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hK_norm z hz) (norm_nonneg _)) hc
    have htri : ‖α‖ ≤ ‖g N 1 0 * z + g N 1 1‖ + ‖g N 1 0 * z‖ + ‖g N 1 1 - α‖ := by
      have heq : α = (g N 1 0 * z + g N 1 1) - g N 1 0 * z - (g N 1 1 - α) := by ring
      have h1 : ‖(g N 1 0 * z + g N 1 1) - g N 1 0 * z‖ ≤ ‖g N 1 0 * z + g N 1 1‖ + ‖g N 1 0 * z‖ :=
        norm_sub_le _ _
      have h2 : ‖(g N 1 0 * z + g N 1 1) - g N 1 0 * z - (g N 1 1 - α)‖ ≤
          ‖(g N 1 0 * z + g N 1 1) - g N 1 0 * z‖ + ‖g N 1 1 - α‖ :=
        norm_sub_le _ _
      rw [← heq] at h2
      linarith
    linarith
  have hne_inf : ∀ᶠ N in atTop, ∀ z ∈ K, g N • (z : OnePoint ℂ) ≠ ∞ := by
    filter_upwards [hden_lb] with N hN z hz
    rw [OnePoint.smul_some_eq_ite]
    have hne : g N 1 0 * z + g N 1 1 ≠ 0 := by
      intro h0
      have hle := hN z hz
      rw [h0, norm_zero] at hle
      linarith
    simp [hne]
  refine ⟨hne_inf, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  let δ : ℝ := min 1 (ε * ‖α‖ / (7 * (M + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hev_a : ∀ᶠ N in atTop, ‖g N 0 0 - α‖ < δ := by
    have hlim : Tendsto (fun N ↦ ‖g N 0 0 - α‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h00
    exact (tendsto_order.mp hlim).2 δ hδ_pos
  have hev_b : ∀ᶠ N in atTop, ‖g N 0 1‖ < δ := by
    have hlim : Tendsto (fun N ↦ ‖g N 0 1‖) atTop (𝓝 0) := by simpa using h01.norm
    exact (tendsto_order.mp hlim).2 δ hδ_pos
  have hev_c' : ∀ᶠ N in atTop, ‖g N 1 0‖ < δ / M := by
    have hlim : Tendsto (fun N ↦ ‖g N 1 0‖) atTop (𝓝 0) := by simpa using h10.norm
    exact (tendsto_order.mp hlim).2 (δ / M) (by positivity)
  have hev_d' : ∀ᶠ N in atTop, ‖g N 1 1 - α‖ < δ := by
    have hlim : Tendsto (fun N ↦ ‖g N 1 1 - α‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h11
    exact (tendsto_order.mp hlim).2 δ hδ_pos
  filter_upwards [hden_lb, hev_a, hev_b, hev_c', hev_d'] with N hden ha hb hc hd z hz
  have hden_pos : 0 < ‖g N 1 0 * z + g N 1 1‖ := lt_of_lt_of_le (by positivity) (hden z hz)
  have hden_ne : g N 1 0 * z + g N 1 1 ≠ 0 := norm_pos_iff.mp hden_pos
  have hval : OnePoint.affineChart (g N • (z : OnePoint ℂ)) =
      (g N 0 0 * z + g N 0 1) / (g N 1 0 * z + g N 1 1) := by
    simp [OnePoint.smul_some_eq_ite, hden_ne]
  rw [dist_comm, dist_eq_norm, hval, id_eq]
  have hnum_eq :
      (g N 0 0 * z + g N 0 1) / (g N 1 0 * z + g N 1 1) - z =
        ((g N 0 0 - α) * z + g N 0 1 - g N 1 0 * z * z - (g N 1 1 - α) * z) /
          (g N 1 0 * z + g N 1 1) := by
    rw [eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]
    ring
  rw [hnum_eq, norm_div]
  have hzM : ‖z‖ ≤ M := hK_norm z hz
  have hc' : ‖g N 1 0‖ * ‖z‖ ≤ δ := by
    calc
      ‖g N 1 0‖ * ‖z‖ ≤ ‖g N 1 0‖ * M := mul_le_mul_of_nonneg_left hzM (norm_nonneg _)
      _ ≤ (δ / M) * M := mul_le_mul_of_nonneg_right hc.le hM_pos.le
      _ = δ := div_mul_cancel₀ δ hM_pos.ne'
  have hnum_le : ‖(g N 0 0 - α) * z + g N 0 1 - g N 1 0 * z * z - (g N 1 1 - α) * z‖ ≤
      δ * (3 * M + 1) := by
    have ht1 : ‖(g N 0 0 - α) * z + g N 0 1 - g N 1 0 * z * z - (g N 1 1 - α) * z‖ ≤
        ‖(g N 0 0 - α) * z + g N 0 1 - g N 1 0 * z * z‖ + ‖(g N 1 1 - α) * z‖ :=
      norm_sub_le _ _
    have ht2 : ‖(g N 0 0 - α) * z + g N 0 1 - g N 1 0 * z * z‖ ≤
        ‖(g N 0 0 - α) * z + g N 0 1‖ + ‖g N 1 0 * z * z‖ :=
      norm_sub_le _ _
    have ht3 : ‖(g N 0 0 - α) * z + g N 0 1‖ ≤ ‖(g N 0 0 - α) * z‖ + ‖g N 0 1‖ :=
      norm_add_le _ _
    have hn1 : ‖(g N 0 0 - α) * z‖ ≤ δ * M := by
      rw [norm_mul]
      exact mul_le_mul ha.le hzM (norm_nonneg _) hδ_pos.le
    have hn2 : ‖g N 0 1‖ ≤ δ := hb.le
    have hn3 : ‖g N 1 0 * z * z‖ ≤ δ * M := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul hc' hzM (norm_nonneg _) hδ_pos.le
    have hn4 : ‖(g N 1 1 - α) * z‖ ≤ δ * M := by
      rw [norm_mul]
      exact mul_le_mul hd.le hzM (norm_nonneg _) hδ_pos.le
    linarith
  have hfrac_le :
      ‖(g N 0 0 - α) * z + g N 0 1 - g N 1 0 * z * z - (g N 1 1 - α) * z‖ /
          ‖g N 1 0 * z + g N 1 1‖ ≤
        δ * (3 * M + 1) / (‖α‖ / 2) :=
    div_le_div₀ (by positivity) hnum_le (by positivity) (hden z hz)
  have hδ_bound : δ ≤ ε * ‖α‖ / (7 * (M + 1)) := min_le_right _ _
  have hcoeff : (3 * M + 1) / (‖α‖ / 2) ≤ 6 * (M + 1) / ‖α‖ := by
    have : 3 * M + 1 ≤ 3 * (M + 1) := by linarith
    calc
      (3 * M + 1) / (‖α‖ / 2) = 2 * (3 * M + 1) / ‖α‖ := by ring
      _ ≤ 2 * (3 * (M + 1)) / ‖α‖ := by gcongr
      _ = 6 * (M + 1) / ‖α‖ := by ring
  have hfinal : δ * (3 * M + 1) / (‖α‖ / 2) < ε := by
    calc
      δ * (3 * M + 1) / (‖α‖ / 2) = δ * ((3 * M + 1) / (‖α‖ / 2)) := by ring
      _ ≤ (ε * ‖α‖ / (7 * (M + 1))) * (6 * (M + 1) / ‖α‖) :=
        mul_le_mul hδ_bound hcoeff (by positivity) (by positivity)
      _ = (6 / 7 : ℝ) * ε := by field_simp [hα_pos.ne', show (M + 1) ≠ 0 by linarith]
      _ < ε := by linarith
  exact lt_of_le_of_lt hfrac_le hfinal

/-- Compact uniform convergence of `parabolicCompMap` to the identity when `q_N → 0`,
`q_{N+1} → α`, `r_N → α`, and `r_{N+1} → α` for some `α ≠ 0`. -/
theorem tendstoUniformlyOn_id_of_polyQ_polyR (ρ ε : ℕ → ℕ → ℂ)
    (hρ : ∀ N k, ρ N k ≠ 0) {α : ℂ} (hα : α ≠ 0)
    (hqN : Tendsto (fun N ↦ polyQ (ρ N) (ε N) N) atTop (𝓝 0))
    (hqN1 : Tendsto (fun N ↦ polyQ (ρ N) (ε N) (N + 1)) atTop (𝓝 α))
    (hrN : Tendsto (fun N ↦ polyR (ρ N) (ε N) N) atTop (𝓝 α))
    (hrN1 : Tendsto (fun N ↦ polyR (ρ N) (ε N) (N + 1)) atTop (𝓝 α))
    {K : Set ℂ} (hK : IsCompact K) :
    (∀ᶠ N in atTop, ∀ z ∈ K,
      parabolicCompMap (ρ N) (ε N) (hρ N) N (z : OnePoint ℂ) ≠ ∞) ∧
      TendstoUniformlyOn
        (fun N (z : ℂ) ↦ OnePoint.affineChart
          (parabolicCompMap (ρ N) (ε N) (hρ N) N (z : OnePoint ℂ)))
        id atTop K := by
  let g : ℕ → GL (Fin 2) ℂ := fun N ↦ parabolicCompGL (ρ N) (ε N) (hρ N) N
  have hmat : ∀ N, (g N : Matrix (Fin 2) (Fin 2) ℂ) = polyQRMatrix (ρ N) (ε N) N :=
    fun N ↦ (recursivePoly_composition (ρ N) (ε N) (hρ N) N).1
  have h00 : Tendsto (fun N ↦ g N 0 0) atTop (𝓝 α) := by
    have heq : (fun N ↦ g N 0 0) = fun N ↦ polyQ (ρ N) (ε N) (N + 1) - polyQ (ρ N) (ε N) N := by
      funext N
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hmat N)
      simpa using this
    rw [heq]
    simpa using hqN1.sub hqN
  have h01 : Tendsto (fun N ↦ g N 0 1) atTop (𝓝 0) := by
    have heq : (fun N ↦ g N 0 1) = fun N ↦ polyR (ρ N) (ε N) N - polyR (ρ N) (ε N) (N + 1) := by
      funext N
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (hmat N)
      simpa using this
    rw [heq]
    simpa using hrN.sub hrN1
  have h10 : Tendsto (fun N ↦ g N 1 0) atTop (𝓝 0) := by
    have heq : (fun N ↦ g N 1 0) = fun N ↦ -polyQ (ρ N) (ε N) N := by
      funext N
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) (hmat N)
      simpa using this
    rw [heq]
    simpa using hqN.neg
  have h11 : Tendsto (fun N ↦ g N 1 1) atTop (𝓝 α) := by
    have heq : (fun N ↦ g N 1 1) = fun N ↦ polyR (ρ N) (ε N) N := by
      funext N
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) (hmat N)
      simpa using this
    rw [heq]
    exact hrN
  simpa [g, parabolicCompMap_def] using tendstoUniformlyOn_id_of_mobius g hα h00 h01 h10 h11 hK

/-! ### Non-convergence and three-point separation criteria -/

/-- **Non-convergence criterion for purely multiplicative Möbius sequences**:
if `g N` has entries `A N, 0, C N, 1` with `A N → 1` and `C N → L ≠ 0`, then for every
`z : ℂ` with `z ≠ 0`, `(g N) • (z : OnePoint ℂ)` does not converge to `(z : OnePoint ℂ)` in
`OnePoint ℂ`, nor does its `OnePoint.affineChart` projection converge to `z` in `ℂ`. -/
theorem not_tendsto_pureMult_of_tendsto_ne_zero (g : ℕ → GL (Fin 2) ℂ) {L : ℂ} (hL : L ≠ 0)
    (h00 : Tendsto (fun N ↦ g N 0 0) atTop (𝓝 1))
    (h01 : ∀ N, g N 0 1 = 0)
    (h10 : Tendsto (fun N ↦ g N 1 0) atTop (𝓝 L))
    (h11 : ∀ N, g N 1 1 = 1)
    {z : ℂ} (hz : z ≠ 0) :
    ¬ Tendsto (fun N ↦ g N • (z : OnePoint ℂ)) atTop (𝓝 (z : OnePoint ℂ)) ∧
      ¬ Tendsto (fun N ↦ OnePoint.affineChart (g N • (z : OnePoint ℂ))) atTop (𝓝 z) := by
  have hden_lim : Tendsto (fun N ↦ g N 1 0 * z + g N 1 1) atTop (𝓝 (L * z + 1)) := by
    simpa [h11] using (h10.mul_const z).add_const (1 : ℂ)
  have hnum_lim : Tendsto (fun N ↦ g N 0 0 * z + g N 0 1) atTop (𝓝 z) := by
    simpa [h01] using (h00.mul_const z).add_const (0 : ℂ)
  by_cases hden0 : L * z + 1 = 0
  · -- Pole case: `L * z + 1 = 0`.
    have hinf : Tendsto (fun N ↦ g N • (z : OnePoint ℂ)) atTop (𝓝 (∞ : OnePoint ℂ)) := by
      rw [Filter.tendsto_iff_eventually]
      intro s hs
      obtain ⟨t, ht_pair, ht_sub⟩ := (OnePoint.hasBasis_nhds_infty.mem_iff).mp hs
      obtain ⟨_, ht_cpt⟩ := ht_pair
      obtain ⟨R, hR⟩ := ht_cpt.isBounded.subset_closedBall (0 : ℂ)
      let M : ℝ := max R 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hnum_lb : ∀ᶠ N in atTop, ‖z‖ / 2 ≤ ‖g N 0 0 * z + g N 0 1‖ := by
        have hlim : Tendsto (fun N ↦ ‖g N 0 0 * z + g N 0 1‖) atTop (𝓝 ‖z‖) := hnum_lim.norm
        exact ((tendsto_order.mp hlim).1 (‖z‖ / 2) (half_lt_self hz_pos)).mono
          fun _ h ↦ h.le
      have hden_ub : ∀ᶠ N in atTop, ‖g N 1 0 * z + g N 1 1‖ < ‖z‖ / (2 * (M + 1)) := by
        have hlim : Tendsto (fun N ↦ ‖g N 1 0 * z + g N 1 1‖) atTop (𝓝 0) := by
          simpa [hden0] using hden_lim.norm
        exact (tendsto_order.mp hlim).2 (‖z‖ / (2 * (M + 1)))
          (div_pos hz_pos (by linarith))
      filter_upwards [hnum_lb, hden_ub] with N hnum hden
      apply ht_sub
      rw [OnePoint.smul_some_eq_ite]
      split_ifs with h0
      · exact Set.mem_union_right _ rfl
      · refine Set.mem_union_left _ ⟨_, fun hmem ↦ ?_, rfl⟩
        have hwR : ‖(g N 0 0 * z + g N 0 1) / (g N 1 0 * z + g N 1 1)‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have hwM : ‖(g N 0 0 * z + g N 0 1) / (g N 1 0 * z + g N 1 1)‖ ≤ M :=
          le_trans hwR (le_max_left R 1)
        have hden_pos : 0 < ‖g N 1 0 * z + g N 1 1‖ := norm_pos_iff.mpr h0
        have hw_gt : M < ‖(g N 0 0 * z + g N 0 1) / (g N 1 0 * z + g N 1 1)‖ := by
          rw [norm_div, lt_div_iff₀ hden_pos]
          have h1 : M * ‖g N 1 0 * z + g N 1 1‖ < M * (‖z‖ / (2 * (M + 1))) :=
            mul_lt_mul_of_pos_left hden hM_pos
          have h2 : M * (‖z‖ / (2 * (M + 1))) ≤ ‖z‖ / 2 := by
            have hdiv1 : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            have heq : M * (‖z‖ / (2 * (M + 1))) = (M / (M + 1)) * (‖z‖ / 2) := by
              field_simp [show M + 1 ≠ 0 by linarith]
            rw [heq]
            calc
              (M / (M + 1)) * (‖z‖ / 2) ≤ 1 * (‖z‖ / 2) :=
                mul_le_mul_of_nonneg_right hdiv1 (by positivity)
              _ = ‖z‖ / 2 := one_mul _
          exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hnum
        linarith
    refine ⟨fun hconv ↦ OnePoint.infty_ne_coe z (tendsto_nhds_unique hinf hconv), fun haff ↦ ?_⟩
    have hev_ne_zero : ∀ᶠ N in atTop, OnePoint.affineChart (g N • (z : OnePoint ℂ)) ≠ 0 :=
      haff.eventually_ne hz
    have hcoe_conv : Tendsto (fun N ↦ g N • (z : OnePoint ℂ)) atTop (𝓝 (z : OnePoint ℂ)) := by
      refine (OnePoint.continuous_coe.continuousAt.tendsto.comp haff).congr' ?_
      filter_upwards [hev_ne_zero] with N hN
      cases hval : g N • (z : OnePoint ℂ) with
      | infty =>
        simp [hval] at hN
      | coe w =>
        simp [hval]
    exact OnePoint.infty_ne_coe z (tendsto_nhds_unique hinf hcoe_conv)
  · -- Non-pole case: `L * z + 1 ≠ 0`, so limit in `OnePoint ℂ` is `z / (L * z + 1) ≠ z`.
    have hev_ne : ∀ᶠ N in atTop, g N 1 0 * z + g N 1 1 ≠ 0 :=
      hden_lim.eventually_ne hden0
    have hdiv : Tendsto (fun N ↦ (g N 0 0 * z + g N 0 1) / (g N 1 0 * z + g N 1 1))
        atTop (𝓝 (z / (L * z + 1))) := hnum_lim.div hden_lim hden0
    have hne_lim : z / (L * z + 1) ≠ z := by
      intro heq
      have hmul := (div_eq_iff hden0).mp heq
      have hLz : L * z * z = 0 := by linear_combination -hmul
      exact absurd hLz (mul_ne_zero (mul_ne_zero hL hz) hz)
    have hcoe_lim : Tendsto (fun N ↦ g N • (z : OnePoint ℂ)) atTop
        (𝓝 ((z / (L * z + 1) : ℂ) : OnePoint ℂ)) := by
      refine (OnePoint.continuous_coe.continuousAt.tendsto.comp hdiv).congr' ?_
      filter_upwards [hev_ne] with N hN
      simp [OnePoint.smul_some_eq_ite, hN]
    have haff_lim : Tendsto (fun N ↦ OnePoint.affineChart (g N • (z : OnePoint ℂ))) atTop
        (𝓝 (z / (L * z + 1))) := by
      refine hdiv.congr' ?_
      filter_upwards [hev_ne] with N hN
      simp [OnePoint.smul_some_eq_ite, hN]
    exact ⟨fun hconv ↦ hne_lim (OnePoint.coe_injective (tendsto_nhds_unique hcoe_lim hconv)),
      fun haff ↦ hne_lim (tendsto_nhds_unique haff_lim haff)⟩

/-- **Three-point separation criterion for determinant-1 Möbius sequences**:
if `(g N).val.det = 1` and `g N • (z : OnePoint ℂ)` converges to `(z : OnePoint ℂ)` in
`OnePoint ℂ` (or equivalently `OnePoint.affineChart (g N • (z : OnePoint ℂ)) → z` in `ℂ`) at
`z = 0`, `z = 1`, and `z = -1`, then `g N 1 0 → 0`. -/
theorem tendsto_one_zero_zero_of_det_one_of_tendsto_three_pts (g : ℕ → GL (Fin 2) ℂ)
    (hdet : ∀ N, (g N : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (h0 : Tendsto (fun N ↦ g N • ((0 : ℂ) : OnePoint ℂ)) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)))
    (h1 : Tendsto (fun N ↦ g N • ((1 : ℂ) : OnePoint ℂ)) atTop (𝓝 ((1 : ℂ) : OnePoint ℂ)))
    (hm1 : Tendsto (fun N ↦ g N • ((-1 : ℂ) : OnePoint ℂ)) atTop (𝓝 ((-1 : ℂ) : OnePoint ℂ))) :
    Tendsto (fun N ↦ g N 1 0) atTop (𝓝 0) := by
  have haff {z : ℂ}
      (hz : Tendsto (fun N ↦ g N • (z : OnePoint ℂ)) atTop (𝓝 (z : OnePoint ℂ))) :
      (∀ᶠ N in atTop, g N 1 0 * z + g N 1 1 ≠ 0) ∧
        Tendsto (fun N ↦ (g N 0 0 * z + g N 0 1) / (g N 1 0 * z + g N 1 1)) atTop (𝓝 z) := by
    have hev : ∀ᶠ N in atTop, g N • (z : OnePoint ℂ) ≠ ∞ :=
      hz.eventually_ne (OnePoint.coe_ne_infty z)
    have hev_den : ∀ᶠ N in atTop, g N 1 0 * z + g N 1 1 ≠ 0 := by
      filter_upwards [hev] with N hN
      intro h0
      exact hN (by simp [OnePoint.smul_some_eq_ite, h0])
    have hcont : ContinuousAt (OnePoint.affineChart : OnePoint ℂ → ℂ) (z : OnePoint ℂ) :=
      OnePoint.affineChart.continuousAt (by simp)
    have hlim_aff : Tendsto (fun N ↦ OnePoint.affineChart (g N • (z : OnePoint ℂ))) atTop
        (𝓝 z) := by
      simpa [Function.comp_def] using hcont.tendsto.comp hz
    refine ⟨hev_den, hlim_aff.congr' ?_⟩
    filter_upwards [hev_den] with N hN
    simp [OnePoint.smul_some_eq_ite, hN]
  rcases haff h0 with ⟨hden0, hlim0⟩
  rcases haff h1 with ⟨hden1, hlim1⟩
  rcases haff hm1 with ⟨hdenm1, hlimm1⟩
  have h_inv_plus : ∀ᶠ N in atTop,
      ((g N 0 0 * 1 + g N 0 1) / (g N 1 0 * 1 + g N 1 1) -
          (g N 0 0 * 0 + g N 0 1) / (g N 1 0 * 0 + g N 1 1))⁻¹ =
        g N 1 1 ^ 2 + g N 1 1 * g N 1 0 := by
    filter_upwards [hden0, hden1] with N hd0 hd1
    have hd0' : g N 1 1 ≠ 0 := by simpa using hd0
    have hd1' : g N 1 0 + g N 1 1 ≠ 0 := by simpa using hd1
    have hdetN : g N 0 0 * g N 1 1 - g N 0 1 * g N 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet N
    have hdiff :
        (g N 0 0 * 1 + g N 0 1) / (g N 1 0 * 1 + g N 1 1) -
            (g N 0 0 * 0 + g N 0 1) / (g N 1 0 * 0 + g N 1 1) =
          (g N 1 1 * (g N 1 0 + g N 1 1))⁻¹ := by
      calc
        (g N 0 0 * 1 + g N 0 1) / (g N 1 0 * 1 + g N 1 1) -
            (g N 0 0 * 0 + g N 0 1) / (g N 1 0 * 0 + g N 1 1)
            = (g N 0 0 * g N 1 1 - g N 0 1 * g N 1 0) / (g N 1 1 * (g N 1 0 + g N 1 1)) := by
          field_simp [hd0', hd1']
          ring
        _ = (g N 1 1 * (g N 1 0 + g N 1 1))⁻¹ := by
          rw [hdetN, one_div]
    rw [hdiff, inv_inv]
    ring
  have h_inv_minus : ∀ᶠ N in atTop,
      ((g N 0 0 * (-1) + g N 0 1) / (g N 1 0 * (-1) + g N 1 1) -
          (g N 0 0 * 0 + g N 0 1) / (g N 1 0 * 0 + g N 1 1))⁻¹ =
        -(g N 1 1 ^ 2) + g N 1 1 * g N 1 0 := by
    filter_upwards [hden0, hdenm1] with N hd0 hdm1
    have hd0' : g N 1 1 ≠ 0 := by simpa using hd0
    have hdm1' : g N 1 1 - g N 1 0 ≠ 0 := by
      intro h
      apply hdm1
      linear_combination h
    have hdetN : g N 0 0 * g N 1 1 - g N 0 1 * g N 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet N
    have hdiff :
        (g N 0 0 * (-1) + g N 0 1) / (g N 1 0 * (-1) + g N 1 1) -
            (g N 0 0 * 0 + g N 0 1) / (g N 1 0 * 0 + g N 1 1) =
          (-(g N 1 1 * (g N 1 1 - g N 1 0)))⁻¹ := by
      have hsub_eq : g N 1 0 * (-1 : ℂ) + g N 1 1 = g N 1 1 - g N 1 0 := by ring
      calc
        (g N 0 0 * (-1) + g N 0 1) / (g N 1 0 * (-1) + g N 1 1) -
            (g N 0 0 * 0 + g N 0 1) / (g N 1 0 * 0 + g N 1 1)
            = -(g N 0 0 * g N 1 1 - g N 0 1 * g N 1 0) /
                (g N 1 1 * (g N 1 1 - g N 1 0)) := by
          rw [hsub_eq]
          field_simp [hd0', hdm1']
          ring
        _ = (-(g N 1 1 * (g N 1 1 - g N 1 0)))⁻¹ := by
          rw [hdetN, neg_div, inv_neg, one_div]
    rw [hdiff, inv_inv]
    ring
  have hlim_plus : Tendsto (fun N ↦ g N 1 1 ^ 2 + g N 1 1 * g N 1 0) atTop (𝓝 1) := by
    have hinv : Tendsto
        (fun N ↦ ((g N 0 0 * 1 + g N 0 1) / (g N 1 0 * 1 + g N 1 1) -
          (g N 0 0 * 0 + g N 0 1) / (g N 1 0 * 0 + g N 1 1))⁻¹) atTop (𝓝 (1 - 0 : ℂ)⁻¹) :=
      (hlim1.sub hlim0).inv₀ (by norm_num)
    simpa using hinv.congr' h_inv_plus
  have hlim_minus : Tendsto (fun N ↦ -(g N 1 1 ^ 2) + g N 1 1 * g N 1 0) atTop (𝓝 (-1)) := by
    have hinv : Tendsto
        (fun N ↦ ((g N 0 0 * (-1) + g N 0 1) / (g N 1 0 * (-1) + g N 1 1) -
          (g N 0 0 * 0 + g N 0 1) / (g N 1 0 * 0 + g N 1 1))⁻¹) atTop (𝓝 (-1 - 0 : ℂ)⁻¹) :=
      (hlimm1.sub hlim0).inv₀ (by norm_num)
    simpa using hinv.congr' h_inv_minus
  have h_d_sq : Tendsto (fun N ↦ g N 1 1 ^ 2) atTop (𝓝 (1 : ℂ)) := by
    have hdiff : Tendsto (fun N ↦
        (g N 1 1 ^ 2 + g N 1 1 * g N 1 0) - (-(g N 1 1 ^ 2) + g N 1 1 * g N 1 0))
        atTop (𝓝 ((1 : ℂ) - (-1))) := hlim_plus.sub hlim_minus
    have htwo : Tendsto (fun N ↦ (2 : ℂ) * g N 1 1 ^ 2) atTop (𝓝 (2 : ℂ)) := by
      have heq : (fun N ↦ (g N 1 1 ^ 2 + g N 1 1 * g N 1 0) -
          (-(g N 1 1 ^ 2) + g N 1 1 * g N 1 0)) = fun N ↦ (2 : ℂ) * g N 1 1 ^ 2 := by
        funext N
        ring
      have h2eq : (1 : ℂ) - (-1 : ℂ) = 2 := by norm_num
      rw [heq, h2eq] at hdiff
      exact hdiff
    simpa using htwo.const_mul (1 / 2 : ℂ)
  have h_dc : Tendsto (fun N ↦ g N 1 1 * g N 1 0) atTop (𝓝 (0 : ℂ)) := by
    have hsum : Tendsto (fun N ↦
        (g N 1 1 ^ 2 + g N 1 1 * g N 1 0) + (-(g N 1 1 ^ 2) + g N 1 1 * g N 1 0))
        atTop (𝓝 ((1 : ℂ) + (-1))) := hlim_plus.add hlim_minus
    have htwo : Tendsto (fun N ↦ (2 : ℂ) * (g N 1 1 * g N 1 0)) atTop (𝓝 (0 : ℂ)) := by
      have heq : (fun N ↦ (g N 1 1 ^ 2 + g N 1 1 * g N 1 0) +
          (-(g N 1 1 ^ 2) + g N 1 1 * g N 1 0)) = fun N ↦ (2 : ℂ) * (g N 1 1 * g N 1 0) := by
        funext N
        ring
      have h0eq : (1 : ℂ) + (-1 : ℂ) = 0 := by norm_num
      rw [heq, h0eq] at hsum
      exact hsum
    simpa using htwo.const_mul (1 / 2 : ℂ)
  -- Since `‖g N 1 1‖ ^ 2 → 1`, eventually `1 / 2 ≤ ‖g N 1 1‖`,
  -- so `‖g N 1 0‖ ≤ 2 * ‖g N 1 1 * g N 1 0‖ → 0`.
  have h_norm_d : Tendsto (fun N ↦ ‖g N 1 1‖ ^ 2) atTop (𝓝 1) := by
    have hlim : Tendsto (fun N ↦ ‖g N 1 1 ^ 2‖) atTop (𝓝 ‖(1 : ℂ)‖) := h_d_sq.norm
    simpa [norm_pow] using hlim
  have hd_lb : ∀ᶠ N in atTop, (1 / 2 : ℝ) ≤ ‖g N 1 1‖ := by
    have hsq_lb : ∀ᶠ N in atTop, (1 / 4 : ℝ) < ‖g N 1 1‖ ^ 2 :=
      (tendsto_order.mp h_norm_d).1 (1 / 4) (by norm_num)
    filter_upwards [hsq_lb] with N hN
    nlinarith [norm_nonneg (g N 1 1)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have h2_lim : Tendsto (fun N ↦ 2 * ‖g N 1 1 * g N 1 0‖) atTop (𝓝 0) := by
    simpa using h_dc.norm.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hd_lb] with N hN
  calc
    ‖g N 1 0‖ = 2 * ((1 / 2 : ℝ) * ‖g N 1 0‖) := by ring
    _ ≤ 2 * (‖g N 1 1‖ * ‖g N 1 0‖) := by gcongr
    _ = 2 * ‖g N 1 1 * g N 1 0‖ := by rw [norm_mul]

/-- Variant of `tendsto_one_zero_zero_of_det_one_of_tendsto_three_pts` stated in terms of
`OnePoint.affineChart` convergence in `ℂ` at `0`, `1`, and `-1`, assuming `g N • 0 ≠ ∞`
eventually (needed because `OnePoint.affineChart ∞ = 0` by totalization). -/
theorem tendsto_one_zero_zero_of_det_one_of_tendsto_affineChart_three_pts (g : ℕ → GL (Fin 2) ℂ)
    (hdet : ∀ N, (g N : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (h0_ne : ∀ᶠ N in atTop, g N • ((0 : ℂ) : OnePoint ℂ) ≠ ∞)
    (h0 : Tendsto (fun N ↦ OnePoint.affineChart (g N • ((0 : ℂ) : OnePoint ℂ))) atTop (𝓝 0))
    (h1 : Tendsto (fun N ↦ OnePoint.affineChart (g N • ((1 : ℂ) : OnePoint ℂ))) atTop (𝓝 1))
    (hm1 : Tendsto (fun N ↦ OnePoint.affineChart (g N • ((-1 : ℂ) : OnePoint ℂ))) atTop
      (𝓝 (-1))) :
    Tendsto (fun N ↦ g N 1 0) atTop (𝓝 0) := by
  have to_onePoint_of_ne_inf {z : ℂ}
      (hne : ∀ᶠ N in atTop, g N • (z : OnePoint ℂ) ≠ ∞)
      (h : Tendsto (fun N ↦ OnePoint.affineChart (g N • (z : OnePoint ℂ))) atTop (𝓝 z)) :
      Tendsto (fun N ↦ g N • (z : OnePoint ℂ)) atTop (𝓝 (z : OnePoint ℂ)) := by
    refine (OnePoint.continuous_coe.continuousAt.tendsto.comp h).congr' ?_
    filter_upwards [hne] with N hN
    cases hval : g N • (z : OnePoint ℂ) with
    | infty => exact absurd hval hN
    | coe w => simp [hval]
  have to_onePoint_of_ne_zero {z : ℂ} (hz : z ≠ 0)
      (h : Tendsto (fun N ↦ OnePoint.affineChart (g N • (z : OnePoint ℂ))) atTop (𝓝 z)) :
      Tendsto (fun N ↦ g N • (z : OnePoint ℂ)) atTop (𝓝 (z : OnePoint ℂ)) := by
    refine to_onePoint_of_ne_inf ?_ h
    filter_upwards [h.eventually_ne hz] with N hN hinf
    simp [hinf] at hN
  exact tendsto_one_zero_zero_of_det_one_of_tendsto_three_pts g hdet
    (to_onePoint_of_ne_inf h0_ne h0)
    (to_onePoint_of_ne_zero one_ne_zero h1)
    (to_onePoint_of_ne_zero (by norm_num) hm1)

end Papers.arxiv_2601_16311

end
