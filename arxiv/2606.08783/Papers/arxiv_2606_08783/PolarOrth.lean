module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.MeasureTheory.MeasurableSpace.Basic

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Polar-Factor Orthogonalization Operator for OptMuon

Formalization of the polar-factor orthogonalization operator $\mathrm{Orth}(M)$ and its
specification `(P1)`–`(P3)` from Section 3.1 of Ganzhao Yuan, *OptMuon: Closed-Loop
Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality*
(`arXiv:2606.08783`, v1).

## Main declarations

* `Papers.arxiv_2606_08783.IsPolarOrth`: predicate capturing Borel measurability together with
  spectral norm $1$, squared Frobenius norm $n$, and nuclear-norm alignment.
* `Papers.arxiv_2606_08783.IsPolarOrth.frobenius_le_inner`: alignment lower bound
  $\|M\|_F \le \langle \mathrm{Orth}(M), M\rangle$.
* `Papers.arxiv_2606_08783.polarOrth`: explicit Borel-measurable polar-factor orthogonalization
  with Gram–Schmidt null-space completion on `Matrix (Fin m) (Fin n) ℝ`.
* `Papers.arxiv_2606_08783.isPolarOrth_polarOrth`: proof that `polarOrth` satisfies `IsPolarOrth`
  whenever `1 ≤ n` and `n ≤ m`.

## Source correspondence

* Section 3.1 (`main.tex:393-406`, properties `(P1)`–`(P3)`): `IsPolarOrth`,
  `IsPolarOrth.l2_opNorm_eq_one`, `IsPolarOrth.frobenius_norm_sq_eq`,
  `IsPolarOrth.inner_eq_nuclearNorm`, `IsPolarOrth.frobenius_le_inner`, `polarOrth`,
  `isPolarOrth_polarOrth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace MatrixOrder

/-! ### 1. Specification of Polar-Factor Orthogonalization `(P1)`–`(P3)` -/

/-- Specification of a measurable polar-factor orthogonalization map
`orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ`:
* Measurability: `Measurable orth`.
* Spectral boundedness: `‖orth M‖_op = 1`.
* Squared Frobenius norm: `‖orth M‖_F ^ 2 = n`.
* Nuclear-norm alignment: `⟨orth M, M⟩ = ‖M‖_*`. -/
def IsPolarOrth {m n : ℕ}
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  Measurable orth ∧
    (∀ M, @Norm.norm (Matrix (Fin m) (Fin n) ℝ)
      Matrix.instL2OpNormedAddCommGroup.toNorm (orth M) = 1) ∧
    (∀ M, ‖orth M‖ ^ 2 = (n : ℝ)) ∧
    (∀ M, Matrix.frobeniusBilin (Fin m) (Fin n) (orth M) M = Matrix.nuclearNorm M)

theorem isPolarOrth_def {m n : ℕ}
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :
    IsPolarOrth orth =
      (Measurable orth ∧
        (∀ M, @Norm.norm (Matrix (Fin m) (Fin n) ℝ)
          Matrix.instL2OpNormedAddCommGroup.toNorm (orth M) = 1) ∧
        (∀ M, ‖orth M‖ ^ 2 = (n : ℝ)) ∧
        (∀ M, Matrix.frobeniusBilin (Fin m) (Fin n) (orth M) M = Matrix.nuclearNorm M)) := by
  rfl

/-- Characterization of `IsPolarOrth`. -/
@[simp, grind =]
theorem isPolarOrth_iff {m n : ℕ}
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :
    IsPolarOrth orth ↔
      Measurable orth ∧
        (∀ M, @Norm.norm (Matrix (Fin m) (Fin n) ℝ)
          Matrix.instL2OpNormedAddCommGroup.toNorm (orth M) = 1) ∧
        (∀ M, ‖orth M‖ ^ 2 = (n : ℝ)) ∧
        (∀ M, Matrix.frobeniusBilin (Fin m) (Fin n) (orth M) M = Matrix.nuclearNorm M) :=
  Iff.rfl

namespace IsPolarOrth

variable {m n : ℕ} {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}

/-- Borel measurability of an orthogonalization map satisfying `IsPolarOrth`. -/
theorem measurable (h : IsPolarOrth orth) : Measurable orth := h.1

/-- Spectral norm equals `1`. -/
theorem l2_opNorm_eq_one (h : IsPolarOrth orth) (M : Matrix (Fin m) (Fin n) ℝ) :
    @Norm.norm (Matrix (Fin m) (Fin n) ℝ)
      Matrix.instL2OpNormedAddCommGroup.toNorm (orth M) = 1 := h.2.1 M

/-- Squared Frobenius norm equals `n`. -/
theorem frobenius_norm_sq_eq (h : IsPolarOrth orth) (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖orth M‖ ^ 2 = (n : ℝ) := h.2.2.1 M

/-- Frobenius alignment with `M` equals the nuclear norm of `M`. -/
theorem inner_eq_nuclearNorm (h : IsPolarOrth orth) (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.frobeniusBilin (Fin m) (Fin n) (orth M) M = Matrix.nuclearNorm M := h.2.2.2 M

/-- Frobenius norm lower bound `‖M‖_F ≤ ⟨orth M, M⟩` via `Matrix.frobeniusBilin`. -/
theorem frobenius_le_inner (h : IsPolarOrth orth) (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ≤ Matrix.frobeniusBilin (Fin m) (Fin n) (orth M) M := by
  rw [h.inner_eq_nuclearNorm M]
  exact Matrix.frobenius_norm_le_nuclearNorm M

/-- Real Frobenius inner-product lower bound `‖M‖_F ≤ ⟪orth M, M⟫_ℝ`. -/
theorem frobenius_le_real_inner (h : IsPolarOrth orth) (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ≤ ⟪orth M, M⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, ← Matrix.frobeniusBilin_apply]
  exact h.frobenius_le_inner M

/-- Dual pairing bound `|⟪orth M, S⟫_ℝ| ≤ ‖S‖_*` from unit spectral norm. -/
theorem abs_real_inner_le_nuclearNorm (h : IsPolarOrth orth)
    (M S : Matrix (Fin m) (Fin n) ℝ) :
    |⟪orth M, S⟫_ℝ| ≤ Matrix.nuclearNorm S := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hbd := Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (orth M) S
  simpa only [h.l2_opNorm_eq_one M, one_mul] using hbd

end IsPolarOrth

/-- Squared nuclear norm of an `m × n` matrix is at most `n * ‖S‖_F ^ 2`. -/
theorem nuclearNorm_sq_le_mul_frobenius_sq {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.nuclearNorm S ^ 2 ≤ (n : ℝ) * ‖S‖ ^ 2 := by
  have h1 := Matrix.nuclearNorm_le_sqrt_mul_frobeniusNorm S
  have hnn : 0 ≤ Matrix.nuclearNorm S := Matrix.nuclearNorm_nonneg S
  have hsq := pow_le_pow_left₀ hnn h1 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Fintype.card_fin, Fintype.card_fin] at hsq
  have hmin : ((min m n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.min_le_right m n
  exact hsq.trans (mul_le_mul_of_nonneg_right hmin (sq_nonneg _))

/-! ### 2. Measurable Gram–Schmidt Column Orthonormalization -/

section GramSchmidt

/-- Iterative Gram–Schmidt prefix up to `k` on the columns of `K : Matrix (Fin d) (Fin d) ℝ`,
producing zero at linearly dependent columns via the totalized `0⁻¹ = 0`. -/
noncomputable def gsUpTo {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) : ℕ → ℕ → (Fin d → ℝ)
  | 0 => fun _ ↦ 0
  | k + 1 =>
    let prev := gsUpTo K k
    if hk : k < d then
      let col : Fin d → ℝ := fun i ↦ K i ⟨k, hk⟩
      let r : Fin d → ℝ := col - ∑ l ∈ Finset.range k, (prev l ⬝ᵥ col) • prev l
      let u : Fin d → ℝ := (Real.sqrt (r ⬝ᵥ r))⁻¹ • r
      fun j ↦ if j = k then u else prev j
    else prev

/-- The `j`-th Gram–Schmidt column vector of `K : Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def gsCol {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) : Fin d → ℝ :=
  gsUpTo K d j.1

private lemma measurable_gsUpTo (d : ℕ) :
    ∀ k j, Measurable (fun K : Matrix (Fin d) (Fin d) ℝ ↦ gsUpTo K k j)
  | 0, _ => measurable_const
  | k + 1, j => by
    have ih := measurable_gsUpTo d k
    simp only [gsUpTo]
    split_ifs with hk
    · have hcol : Measurable (fun K : Matrix (Fin d) (Fin d) ℝ ↦ fun i : Fin d ↦ K i ⟨k, hk⟩) :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply (⟨k, hk⟩ : Fin d)).comp (measurable_pi_apply i)
      have hdot : ∀ l, Measurable (fun K : Matrix (Fin d) (Fin d) ℝ ↦
          gsUpTo K k l ⬝ᵥ (fun i : Fin d ↦ K i ⟨k, hk⟩)) := fun l ↦
        Finset.measurable_sum _ fun i _ ↦
          ((measurable_pi_apply i).comp (ih l)).mul
            ((measurable_pi_apply (⟨k, hk⟩ : Fin d)).comp (measurable_pi_apply i))
      have hr : Measurable (fun K : Matrix (Fin d) (Fin d) ℝ ↦
          (fun i ↦ K i ⟨k, hk⟩) - ∑ l ∈ Finset.range k,
            (gsUpTo K k l ⬝ᵥ (fun i ↦ K i ⟨k, hk⟩)) • gsUpTo K k l) :=
        hcol.sub (Finset.measurable_sum _ fun l _ ↦ (hdot l).smul (ih l))
      have hrnorm : Measurable (fun K : Matrix (Fin d) (Fin d) ℝ ↦
          let r := (fun i ↦ K i ⟨k, hk⟩) - ∑ l ∈ Finset.range k,
            (gsUpTo K k l ⬝ᵥ (fun i ↦ K i ⟨k, hk⟩)) • gsUpTo K k l
          (Real.sqrt (r ⬝ᵥ r))⁻¹) :=
        ((Finset.measurable_sum _ fun i _ ↦
          ((measurable_pi_apply i).comp hr).mul ((measurable_pi_apply i).comp hr)).sqrt).inv
      have hu : Measurable (fun K : Matrix (Fin d) (Fin d) ℝ ↦
          let r := (fun i ↦ K i ⟨k, hk⟩) - ∑ l ∈ Finset.range k,
            (gsUpTo K k l ⬝ᵥ (fun i ↦ K i ⟨k, hk⟩)) • gsUpTo K k l
          (Real.sqrt (r ⬝ᵥ r))⁻¹ • r) := hrnorm.smul hr
      by_cases hjk : j = k
      · simpa [hjk] using hu
      · simpa [hjk] using ih j
    · exact ih j

private lemma measurable_gsCol {d : ℕ} (j : Fin d) :
    Measurable (fun K : Matrix (Fin d) (Fin d) ℝ ↦ gsCol K j) :=
  measurable_gsUpTo d d j.1

private lemma dotProduct_self_eq_zero_iff {d : ℕ} (v : Fin d → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    ext i
    have hle : v i * v i ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (f := fun j ↦ v j * v j) (fun j _ ↦ mul_self_nonneg (v j))
        (Finset.mem_univ i)
    have hsq : v i * v i = 0 := le_antisymm (hv ▸ hle) (mul_self_nonneg (v i))
    exact mul_self_eq_zero.mp hsq
  · rintro rfl; simp

private lemma dotProduct_self_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma gsUpTo_invariants {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    ∀ n ≤ d,
      (∀ l < n, ∃ _ : l < d, gsUpTo K n l ∈ LinearMap.range K.mulVecLin) ∧
      (∀ a b, a < n → b < n → a ≠ b → gsUpTo K n a ⬝ᵥ gsUpTo K n b = 0) ∧
      (∀ l < n, gsUpTo K n l = 0 ∨ gsUpTo K n l ⬝ᵥ gsUpTo K n l = 1) ∧
      (∀ j < n, ∀ hj : j < d,
        (fun i ↦ K i ⟨j, hj⟩) ∈ Submodule.span ℝ (Set.range (fun l : Fin n ↦ gsUpTo K n l.1)))
  | 0, _ => ⟨fun _ h ↦ by omega, fun _ _ h _ _ ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega⟩
  | n + 1, hn1 => by
    have hn : n ≤ d := by omega
    rcases gsUpTo_invariants K n hn with ⟨ih_mem, ih_orth, ih_norm, ih_span⟩
    have hn_lt : n < d := by omega
    let prev := gsUpTo K n
    let col : Fin d → ℝ := fun i ↦ K i ⟨n, hn_lt⟩
    let r : Fin d → ℝ := col - ∑ l ∈ Finset.range n, (prev l ⬝ᵥ col) • prev l
    let u : Fin d → ℝ := (Real.sqrt (r ⬝ᵥ r))⁻¹ • r
    have hstep_eq : ∀ j, gsUpTo K (n + 1) j = if j = n then u else prev j := fun j ↦ by
      simp only [gsUpTo, hn_lt, ↓reduceDIte]; rfl
    have hu_mem : u ∈ LinearMap.range K.mulVecLin := by
      have hcol_mem : col ∈ LinearMap.range K.mulVecLin := by
        refine ⟨Pi.single ⟨n, hn_lt⟩ 1, ?_⟩
        ext i; simp [col, Matrix.mulVec_single]
      have hsum_mem : (∑ l ∈ Finset.range n, (prev l ⬝ᵥ col) • prev l) ∈
          LinearMap.range K.mulVecLin :=
        Submodule.sum_mem _ fun l hl ↦
          Submodule.smul_mem _ _ (ih_mem l (Finset.mem_range.mp hl)).2
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hcol_mem hsum_mem)
    have hr_orth : ∀ l < n, prev l ⬝ᵥ r = 0 := fun l hl ↦ by
      have hl_mem : l ∈ Finset.range n := Finset.mem_range.mpr hl
      have hdot_sum : prev l ⬝ᵥ (∑ k ∈ Finset.range n, (prev k ⬝ᵥ col) • prev k) =
          prev l ⬝ᵥ col := by
        simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
        rw [Finset.sum_eq_single l]
        · rcases ih_norm l hl with h0 | h1
          · change (gsUpTo K n l ⬝ᵥ col) * (gsUpTo K n l ⬝ᵥ gsUpTo K n l) =
              gsUpTo K n l ⬝ᵥ col
            rw [h0, dotProduct_zero, zero_dotProduct, mul_zero]
          · change _ * (gsUpTo K n l ⬝ᵥ gsUpTo K n l) = _
            rw [h1, mul_one]
        · intro k hk hkl
          rw [ih_orth l k hl (Finset.mem_range.mp hk) hkl.symm, mul_zero]
        · intro h; exact absurd hl_mem h
      rw [dotProduct_sub, hdot_sum, sub_self]
    have hu_orth : ∀ l < n, prev l ⬝ᵥ u = 0 := fun l hl ↦ by
      simp only [u, dotProduct_smul, smul_eq_mul, hr_orth l hl, mul_zero]
    have hu_norm : u = 0 ∨ u ⬝ᵥ u = 1 := by
      by_cases hr0 : r = 0
      · left; simp [u, hr0]
      · right
        have hpos : 0 < r ⬝ᵥ r := lt_of_le_of_ne (dotProduct_self_nonneg r)
          (Ne.symm ((dotProduct_self_eq_zero_iff r).not.mpr hr0))
        simp only [u, dotProduct_smul, smul_eq_mul, smul_dotProduct]
        have hsq_eq : Real.sqrt (r ⬝ᵥ r) * Real.sqrt (r ⬝ᵥ r) = r ⬝ᵥ r :=
          Real.mul_self_sqrt hpos.le
        rw [← mul_assoc, ← mul_inv, hsq_eq, inv_mul_cancel₀ hpos.ne']
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl
      rw [hstep_eq]
      split_ifs with hln
      · subst hln; exact ⟨hn_lt, hu_mem⟩
      · exact ⟨by omega, (ih_mem l (by omega)).2⟩
    · intro a b ha hb hab
      rw [hstep_eq a, hstep_eq b]
      by_cases han : a = n
      · by_cases hbn : b = n
        · omega
        · simp only [han, hbn, ↓reduceIte]; rw [dotProduct_comm]; exact hu_orth b (by omega)
      · by_cases hbn : b = n
        · simp only [han, hbn, ↓reduceIte]; exact hu_orth a (by omega)
        · simp only [han, hbn, ↓reduceIte]; exact ih_orth a b (by omega) (by omega) hab
    · intro l hl
      rw [hstep_eq]
      split_ifs with hln
      · exact hu_norm
      · exact ih_norm l (by omega)
    · intro j hj hj'
      let S := Submodule.span ℝ (Set.range (fun l : Fin (n + 1) ↦ gsUpTo K (n + 1) l.1))
      have hprev_in_S : ∀ l : Fin n, prev l.1 ∈ S := fun l ↦ by
        refine Submodule.subset_span ⟨⟨l.1, by omega⟩, ?_⟩
        change gsUpTo K (n + 1) l.1 = prev l.1
        rw [hstep_eq]
        have hne : l.1 ≠ n := by omega
        simp [hne, prev]
      have hu_in_S : u ∈ S := by
        refine Submodule.subset_span ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
        change gsUpTo K (n + 1) n = u
        rw [hstep_eq]; simp
      by_cases hjn : j = n
      · subst hjn
        have hcol_eq : (fun i ↦ K i ⟨j, hj'⟩) =
            r + ∑ l ∈ Finset.range j, (prev l ⬝ᵥ col) • prev l := by
          simp only [r, col, sub_add_cancel]
        have hr_in_S : r ∈ S := by
          by_cases hr0 : r = 0
          · rw [hr0]; exact S.zero_mem
          · have hpos : 0 < r ⬝ᵥ r := lt_of_le_of_ne (dotProduct_self_nonneg r)
              (Ne.symm ((dotProduct_self_eq_zero_iff r).not.mpr hr0))
            have hsq : Real.sqrt (r ⬝ᵥ r) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            have hr_eq : r = Real.sqrt (r ⬝ᵥ r) • u := by
              simp only [u, smul_smul, mul_inv_cancel₀ hsq, one_smul]
            rw [hr_eq]
            exact S.smul_mem _ hu_in_S
        have hsum_in_S : (∑ l ∈ Finset.range j, (prev l ⬝ᵥ col) • prev l) ∈ S :=
          S.sum_mem fun l hl ↦ S.smul_mem _ (hprev_in_S ⟨l, Finset.mem_range.mp hl⟩)
        rw [hcol_eq]
        exact S.add_mem hr_in_S hsum_in_S
      · have hj_lt : j < n := by omega
        have hsub : Submodule.span ℝ (Set.range (fun l : Fin n ↦ prev l.1)) ≤ S := by
          rw [Submodule.span_le]
          rintro _ ⟨l, rfl⟩
          exact hprev_in_S l
        exact hsub (ih_span j hj_lt hj')

private lemma gsCol_mem_range {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    gsCol K j ∈ LinearMap.range K.mulVecLin :=
  ((gsUpTo_invariants K d le_rfl).1 j.1 j.2).2

private lemma gsCol_dotProduct_eq_zero {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    {a b : Fin d} (hab : a ≠ b) : gsCol K a ⬝ᵥ gsCol K b = 0 :=
  (gsUpTo_invariants K d le_rfl).2.1 a.1 b.1 a.2 b.2 (Fin.val_ne_of_ne hab)

private lemma gsCol_dotProduct_self {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    gsCol K j = 0 ∨ gsCol K j ⬝ᵥ gsCol K j = 1 :=
  (gsUpTo_invariants K d le_rfl).2.2.1 j.1 j.2

private lemma span_gsCol_eq_range {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    Submodule.span ℝ (Set.range (gsCol K)) = LinearMap.range K.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact gsCol_mem_range K j
  · rintro _ ⟨x, rfl⟩
    have hx : K *ᵥ x = ∑ j : Fin d, x j • (fun i ↦ K i j) := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    change K *ᵥ x ∈ Submodule.span ℝ (Set.range (gsCol K))
    rw [hx]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact (gsUpTo_invariants K d le_rfl).2.2.2 j.1 j.2 j.2

private lemma card_gsCol_ne_zero_eq_rank {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    (Finset.univ.filter (fun j : Fin d ↦ gsCol K j ≠ 0)).card = K.rank := by
  let S := Finset.univ.filter (fun j : Fin d ↦ gsCol K j ≠ 0)
  have hli : LinearIndependent ℝ (fun j : S ↦ gsCol K j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hdot : (∑ k : S, c k • gsCol K k.1) ⬝ᵥ gsCol K j.1 = 0 := by rw [hc]; simp
    rw [sum_dotProduct] at hdot
    simp only [smul_dotProduct, smul_eq_mul] at hdot
    rw [Finset.sum_eq_single j] at hdot
    · rcases gsCol_dotProduct_self K j.1 with h0 | h1
      · exact absurd h0 (Finset.mem_filter.mp j.2).2
      · simpa [h1] using hdot
    · intro k _ hkj
      have hne : k.1 ≠ j.1 := fun h ↦ hkj (Subtype.ext h)
      rw [gsCol_dotProduct_eq_zero K hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hspan : Submodule.span ℝ (Set.range (fun j : S ↦ gsCol K j.1)) =
      LinearMap.range K.mulVecLin := by
    rw [← span_gsCol_eq_range K]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩
    · rintro _ ⟨j, rfl⟩
      by_cases hj : gsCol K j = 0
      · rw [hj]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩, rfl⟩
  have hfin : Module.finrank ℝ (LinearMap.range K.mulVecLin) = Fintype.card S := by
    rw [← hspan, finrank_span_eq_card hli]
  simpa [Matrix.rank, Fintype.card_coe] using hfin.symm

private lemma sum_vecMulVec_gsCol_eq_of_proj {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hKs : Kᵀ = K) (hKi : K * K = K) :
    (∑ j : Fin d, if gsCol K j ≠ 0 then Matrix.vecMulVec (gsCol K j) (gsCol K j) else 0) = K := by
  apply Matrix.mulVec_injective
  ext x i
  have hKx_mem : K *ᵥ x ∈ LinearMap.range K.mulVecLin := ⟨x, rfl⟩
  rw [← span_gsCol_eq_range K, Submodule.mem_span_range_iff_exists_fun] at hKx_mem
  obtain ⟨c, hc⟩ := hKx_mem
  have hc_dot : ∀ j : Fin d, gsCol K j ≠ 0 → c j = gsCol K j ⬝ᵥ (K *ᵥ x) := by
    intro j hj
    have hdot : gsCol K j ⬝ᵥ (K *ᵥ x) = gsCol K j ⬝ᵥ ∑ k : Fin d, c k • gsCol K k := by
      rw [hc]
    rw [dotProduct_sum] at hdot
    simp only [dotProduct_smul, smul_eq_mul] at hdot
    rw [Finset.sum_eq_single j] at hdot
    · rcases gsCol_dotProduct_self K j with h0 | h1
      · exact absurd h0 hj
      · simpa [h1] using hdot.symm
    · intro k _ hkj
      rw [gsCol_dotProduct_eq_zero K hkj.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hKcol : ∀ j : Fin d, gsCol K j ⬝ᵥ (K *ᵥ x) = gsCol K j ⬝ᵥ x := by
    intro j
    obtain ⟨y, hy⟩ := gsCol_mem_range K j
    calc gsCol K j ⬝ᵥ (K *ᵥ x)
        = (K *ᵥ y) ⬝ᵥ (K *ᵥ x) := by rw [← hy]; rfl
      _ = (y ᵥ* Kᵀ) ⬝ᵥ (K *ᵥ x) := by rw [Matrix.vecMul_transpose]
      _ = y ⬝ᵥ (Kᵀ *ᵥ (K *ᵥ x)) := by rw [← Matrix.dotProduct_mulVec]
      _ = y ⬝ᵥ ((K * K) *ᵥ x) := by rw [hKs, Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ (K *ᵥ x) := by rw [hKi]
      _ = (y ᵥ* K) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = (Kᵀ *ᵥ y) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = gsCol K j ⬝ᵥ x := by rw [hKs]; change (K.mulVecLin y) ⬝ᵥ x = _; rw [hy]
  have hsum_x : (∑ j : Fin d,
      (if gsCol K j ≠ 0 then Matrix.vecMulVec (gsCol K j) (gsCol K j) else 0)) *ᵥ x =
      ∑ j : Fin d, c j • gsCol K j := by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      have hl : (∑ l : Fin d, gsCol K j a * gsCol K j l * x l) =
          (gsCol K j ⬝ᵥ x) * gsCol K j a := by
        rw [dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hl, ← hKcol j, ← hc_dot j hj, mul_comm]
    · have h0 : gsCol K j = 0 := not_not.mp hj
      simp [h0]
  rw [hsum_x, hc]

end GramSchmidt

/-! ### 3. Explicit Measurable Polar-Factor Construction -/

section PolarOrth

/-- Active polar factor `M * (CFC.sqrt (Mᵀ * M))⁺`. -/
noncomputable def activePolarFactor {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  M * (CFC.sqrt (Mᵀ * M)).hermitianPseudoInverse

/-- Right kernel projector `1 - (Mᵀ * M) * (Mᵀ * M)⁺`. -/
noncomputable def rightKernelProj {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - (Mᵀ * M).hermitianRangeProj

/-- Left kernel projector `1 - (M * Mᵀ) * (M * Mᵀ)⁺`. -/
noncomputable def leftKernelProj {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  1 - (M * Mᵀ).hermitianRangeProj

/-- Running count of nonzero Gram–Schmidt columns strictly preceding index `j`. -/
noncomputable def gsRankIndex {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) : ℕ :=
  (Finset.univ.filter (fun l : Fin d ↦ l < j ∧ gsCol K l ≠ 0)).card

/-- Null-space completion matching nonzero Gram–Schmidt columns of `rightKernelProj M` with
those of `leftKernelProj M`. -/
noncomputable def nullPolarCompletion {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  ∑ j : Fin n, ∑ i : Fin m,
    if gsCol (rightKernelProj M) j ≠ 0 ∧ gsCol (leftKernelProj M) i ≠ 0 ∧
        gsRankIndex (rightKernelProj M) j = gsRankIndex (leftKernelProj M) i
    then Matrix.vecMulVec (gsCol (leftKernelProj M) i) (gsCol (rightKernelProj M) j)
    else 0

/-- Explicit Borel-measurable polar-factor orthogonalization operator `Orth(M)` on `m × n`
matrices, combining the active polar factor with a Gram–Schmidt null-space completion. -/
noncomputable def polarOrth {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  activePolarFactor M + nullPolarCompletion M

private lemma measurable_matrix_transpose {p q : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin p) (Fin q) ℝ → Matrix (Fin q) (Fin p) ℝ) :=
  Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_matrix_mul {p q r : ℕ} {α : Type*} [MeasurableSpace α]
    {A : α → Matrix (Fin p) (Fin q) ℝ} {B : α → Matrix (Fin q) (Fin r) ℝ}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x * B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
    change Measurable (fun x ↦ ∑ k : Fin q, A x i k * B x k j)
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hA)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hB))

private lemma measurable_matrix_add {p q : ℕ} {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Fin p) (Fin q) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x + B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).add
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))

private lemma measurable_matrix_sub {p q : ℕ} {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Fin p) (Fin q) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x - B x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))

private lemma measurable_matrix_sum {p q : ℕ} {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) {f : ι → α → Matrix (Fin p) (Fin q) ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x i j; simp [Finset.sum_insert ha]
    rw [hsum]
    exact measurable_matrix_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_activePolarFactor (m n : ℕ) :
    Measurable (activePolarFactor : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) := by
  have hgram : Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ Mᵀ * M) :=
    measurable_matrix_mul measurable_matrix_transpose measurable_id
  have hpinv : Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦
      (CFC.sqrt (Mᵀ * M)).hermitianPseudoInverse) :=
    (Matrix.measurable_hermitianPseudoInverse (𝕜 := ℝ) (ι := Fin n)).comp
      ((Matrix.measurable_cfc_sqrt (𝕜 := ℝ) (ι := Fin n)).comp hgram)
  exact measurable_matrix_mul measurable_id hpinv

private lemma measurable_rightKernelProj (m n : ℕ) :
    Measurable (rightKernelProj : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  have hgram : Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ Mᵀ * M) :=
    measurable_matrix_mul measurable_matrix_transpose measurable_id
  exact measurable_matrix_sub measurable_const
    ((Matrix.measurable_hermitianRangeProj (𝕜 := ℝ) (ι := Fin n)).comp hgram)

private lemma measurable_leftKernelProj (m n : ℕ) :
    Measurable (leftKernelProj : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin m) ℝ) := by
  have hgram : Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M * Mᵀ) :=
    measurable_matrix_mul measurable_id measurable_matrix_transpose
  exact measurable_matrix_sub measurable_const
    ((Matrix.measurable_hermitianRangeProj (𝕜 := ℝ) (ι := Fin m)).comp hgram)

private lemma measurableSet_gsCol_ne_zero {d : ℕ} {α : Type*} [MeasurableSpace α]
    (f : α → Matrix (Fin d) (Fin d) ℝ) (hf : Measurable f) (j : Fin d) :
    MeasurableSet {a | gsCol (f a) j ≠ 0} :=
  ((measurable_gsCol j).comp hf) isClosed_singleton.measurableSet.compl

private lemma measurable_gsRankIndex {d : ℕ} {α : Type*} [MeasurableSpace α]
    (f : α → Matrix (Fin d) (Fin d) ℝ) (hf : Measurable f) (j : Fin d) :
    Measurable (fun a ↦ gsRankIndex (f a) j) := by
  have hsum : (fun a ↦ gsRankIndex (f a) j) =
      fun a ↦ ∑ l : Fin d, if l < j ∧ gsCol (f a) l ≠ 0 then 1 else 0 := by
    ext a
    rw [gsRankIndex, Finset.card_filter]
  rw [hsum]
  refine Finset.measurable_sum _ fun l _ ↦ ?_
  by_cases hlj : l < j
  · simp only [hlj, true_and]
    exact Measurable.ite (measurableSet_gsCol_ne_zero f hf l) measurable_const measurable_const
  · simp [hlj]

private lemma measurable_nullPolarCompletion (m n : ℕ) :
    Measurable (nullPolarCompletion : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) := by
  refine measurable_matrix_sum _ fun j _ ↦ measurable_matrix_sum _ fun i _ ↦ ?_
  have hR := measurable_rightKernelProj m n
  have hL := measurable_leftKernelProj m n
  have hset1 : MeasurableSet {M : Matrix (Fin m) (Fin n) ℝ | gsCol (rightKernelProj M) j ≠ 0} :=
    measurableSet_gsCol_ne_zero rightKernelProj hR j
  have hset2 : MeasurableSet {M : Matrix (Fin m) (Fin n) ℝ | gsCol (leftKernelProj M) i ≠ 0} :=
    measurableSet_gsCol_ne_zero leftKernelProj hL i
  have hset3 : MeasurableSet {M : Matrix (Fin m) (Fin n) ℝ |
      gsRankIndex (rightKernelProj M) j = gsRankIndex (leftKernelProj M) i} := by
    have heq : {M : Matrix (Fin m) (Fin n) ℝ |
        gsRankIndex (rightKernelProj M) j = gsRankIndex (leftKernelProj M) i} =
        ⋃ k : Fin (n + 1),
          ({M | gsRankIndex (rightKernelProj M) j = k.1} ∩
            {M | gsRankIndex (leftKernelProj M) i = k.1}) := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun h ↦ ?_, fun ⟨k, h1, h2⟩ ↦ h1.trans h2.symm⟩
      have hlt : gsRankIndex (rightKernelProj M) j < n + 1 :=
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
      exact ⟨⟨_, hlt⟩, rfl, h.symm⟩
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter ?_ ?_
    · exact (measurable_gsRankIndex rightKernelProj hR j) (measurableSet_singleton k.1)
    · exact (measurable_gsRankIndex leftKernelProj hL i) (measurableSet_singleton k.1)
  have hvec : Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦
      Matrix.vecMulVec (gsCol (leftKernelProj M) i) (gsCol (rightKernelProj M) j)) := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    exact ((measurable_pi_apply a).comp ((measurable_gsCol i).comp hL)).mul
      ((measurable_pi_apply b).comp ((measurable_gsCol j).comp hR))
  exact Measurable.ite (hset1.inter (hset2.inter hset3)) hvec measurable_const

/-- `polarOrth` is Borel measurable on `Matrix (Fin m) (Fin n) ℝ`. -/
theorem measurable_polarOrth (m n : ℕ) :
    Measurable (polarOrth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  measurable_matrix_add (measurable_activePolarFactor m n) (measurable_nullPolarCompletion m n)

/-! ### 4. Verification of `(P1)`–`(P3)` for `polarOrth` -/

private lemma posSemidef_transpose_mul_self {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

private lemma rightKernelProj_isHermitian {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (rightKernelProj M).IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.isHermitian_hermitianRangeProj (Mᵀ * M))

private lemma rightKernelProj_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (rightKernelProj M)ᵀ = rightKernelProj M := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (rightKernelProj_isHermitian M).eq

private lemma rightKernelProj_mul_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    rightKernelProj M * rightKernelProj M = rightKernelProj M := by
  simp only [rightKernelProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.hermitianRangeProj_mul_self]
  abel

private lemma leftKernelProj_isHermitian {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (leftKernelProj M).IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.isHermitian_hermitianRangeProj (M * Mᵀ))

private lemma leftKernelProj_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (leftKernelProj M)ᵀ = leftKernelProj M := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (leftKernelProj_isHermitian M).eq

private lemma mul_rightKernelProj_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M * rightKernelProj M = 0 := by
  have hgram : (Mᵀ * M) * rightKernelProj M = 0 := by
    rw [rightKernelProj, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_hermitianRangeProj_eq (posSemidef_transpose_mul_self M).isHermitian, sub_self]
  have hsq : (M * rightKernelProj M)ᵀ * (M * rightKernelProj M) = 0 := by
    calc (M * rightKernelProj M)ᵀ * (M * rightKernelProj M)
        = (rightKernelProj M)ᵀ * (Mᵀ * M * rightKernelProj M) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hgram, Matrix.mul_zero]
  ext i j
  have hdiag := congrFun (congrFun hsq j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hdiag
  have hle : (M * rightKernelProj M) i j * (M * rightKernelProj M) i j ≤
      ∑ a : Fin m, (M * rightKernelProj M) a j * (M * rightKernelProj M) a j :=
    Finset.single_le_sum (f := fun a ↦ (M * rightKernelProj M) a j * (M * rightKernelProj M) a j)
      (fun a _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm (hdiag ▸ hle) (mul_self_nonneg _))

private lemma leftKernelProj_mul_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    leftKernelProj M * M = 0 := by
  have h : (Mᵀ * (leftKernelProj M)ᵀ)ᵀ = 0 := by
    rw [leftKernelProj_transpose, show leftKernelProj M = rightKernelProj Mᵀ by
      simp [leftKernelProj, rightKernelProj]]
    rw [mul_rightKernelProj_eq_zero Mᵀ, Matrix.transpose_zero]
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, leftKernelProj_transpose] using h

private lemma rank_transpose_mul_self {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    (Aᵀ * A).rank = A.rank := by
  have hker : LinearMap.ker (Aᵀ * A).mulVecLin = LinearMap.ker A.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      have hdot : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := by
        calc (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
            = (x ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ x) := by rw [Matrix.vecMul_transpose]
          _ = x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) := by rw [← Matrix.dotProduct_mulVec]
          _ = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h, dotProduct_zero]
      exact (dotProduct_self_eq_zero_iff (A *ᵥ x)).mp hdot
    · intro h
      rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Aᵀ * A).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hker] at h1
  change Module.finrank ℝ (LinearMap.range (Aᵀ * A).mulVecLin) =
    Module.finrank ℝ (LinearMap.range A.mulVecLin)
  omega

private lemma rank_one_sub_hermitianRangeProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : (1 - A.hermitianRangeProj).rank + A.rank = d := by
  have hker : LinearMap.ker (1 - A.hermitianRangeProj).toEuclideanLin =
      LinearMap.range A.toEuclideanLin := by
    ext x
    rw [LinearMap.mem_ker, map_sub, Matrix.toLpLin_one, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero, eq_comm,
      Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hA]
  have hrn := LinearMap.finrank_range_add_finrank_ker (1 - A.hermitianRangeProj).toEuclideanLin
  rw [hker, ← Matrix.rank_eq_finrank_range_toEuclideanLin,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin] at hrn
  exact hrn

private lemma rank_rightKernelProj_le_leftKernelProj {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    (rightKernelProj M).rank ≤ (leftKernelProj M).rank := by
  have hR := rank_one_sub_hermitianRangeProj (posSemidef_transpose_mul_self M).isHermitian
  have hL := rank_one_sub_hermitianRangeProj (posSemidef_transpose_mul_self Mᵀ).isHermitian
  rw [Matrix.transpose_transpose] at hL
  have hr1 : (Mᵀ * M).rank = M.rank := rank_transpose_mul_self M
  have hr2 : (M * Mᵀ).rank = M.rank := by
    have := rank_transpose_mul_self Mᵀ
    simpa only [Matrix.transpose_transpose, Matrix.rank_transpose] using this
  have hR' : (rightKernelProj M).rank + M.rank = n := by
    change (1 - (Mᵀ * M).hermitianRangeProj).rank + M.rank = n
    rw [← hr1]; exact hR
  have hL' : (leftKernelProj M).rank + M.rank = m := by
    change (1 - (M * Mᵀ).hermitianRangeProj).rank + M.rank = m
    rw [← hr2]; exact hL
  omega

private lemma gsRankIndex_lt_rank {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    {j : Fin d} (hj : gsCol K j ≠ 0) :
    gsRankIndex K j < K.rank := by
  rw [← card_gsCol_ne_zero_eq_rank K, gsRankIndex]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, ?_⟩
    simp [Finset.mem_filter]
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨_, _, hne⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩

private lemma gsRankIndex_strictMonoOn {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    StrictMonoOn (gsRankIndex K) {j : Fin d | gsCol K j ≠ 0} := by
  intro a ha b hb hab
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨_, hlt, hne⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt.trans hab, hne⟩
  · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, ha⟩, ?_⟩
    simp [Finset.mem_filter]

private lemma exists_unique_gsRankIndex {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    {k : ℕ} (hk : k < K.rank) :
    ∃! j : Fin d, gsCol K j ≠ 0 ∧ gsRankIndex K j = k := by
  let S := Finset.univ.filter (fun j : Fin d ↦ gsCol K j ≠ 0)
  have hcard : S.card = K.rank := card_gsCol_ne_zero_eq_rank K
  let f : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have hkS : k < S.card := hcard ▸ hk
  let j₀ : Fin d := (f ⟨k, hkS⟩).1
  have hj₀_mem : j₀ ∈ S := (f ⟨k, hkS⟩).2
  have hj₀_ne : gsCol K j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_rk : gsRankIndex K j₀ = k := by
    have hflt : Finset.univ.filter (fun l : Fin d ↦ l < j₀ ∧ gsCol K l ≠ 0) =
        Finset.image (fun m : Fin k ↦ (f ⟨m.1, m.2.trans hkS⟩).1) Finset.univ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hlj, hlne⟩
        let hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlne⟩
        obtain ⟨m, hm⟩ := f.surjective ⟨l, hlS⟩
        have hm_lt : m < ⟨k, hkS⟩ := f.lt_iff_lt.mp (by
          change (f m).1 < (f ⟨k, hkS⟩).1
          rw [hm]; exact hlj)
        exact ⟨⟨m.1, hm_lt⟩, congrArg Subtype.val hm⟩
      · rintro ⟨m, rfl⟩
        refine ⟨?_, (Finset.mem_filter.mp (f ⟨m.1, m.2.trans hkS⟩).2).2⟩
        exact f.lt_iff_lt.mpr m.2
    rw [gsRankIndex, hflt, Finset.card_image_of_injective _ (fun a b hab ↦ ?_), Finset.card_fin]
    have hsub : (⟨a.1, a.2.trans hkS⟩ : Fin S.card) = ⟨b.1, b.2.trans hkS⟩ :=
      f.injective (Subtype.ext hab)
    exact Fin.ext (Fin.mk.inj hsub)
  refine ⟨j₀, ⟨hj₀_ne, hj₀_rk⟩, ?_⟩
  rintro j ⟨hjne, hjrk⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := gsRankIndex_strictMonoOn K hjne hj₀_ne hlt
    omega
  · have := gsRankIndex_strictMonoOn K hj₀_ne hjne hgt
    omega

private lemma activePolarFactor_transpose_mul_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (activePolarFactor M)ᵀ * activePolarFactor M = (Mᵀ * M).hermitianRangeProj := by
  let S := CFC.sqrt (Mᵀ * M)
  have hG : (Mᵀ * M).PosSemidef := posSemidef_transpose_mul_self M
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Mᵀ * M))
  have hSh : S.IsHermitian := hS.isHermitian
  have hSpt : S.hermitianPseudoInverseᵀ = S.hermitianPseudoInverse := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_hermitianPseudoInverse S).eq
  have hSS : S * S = Mᵀ * M := CFC.sqrt_mul_sqrt_self (Mᵀ * M) hG.nonneg
  calc (M * S.hermitianPseudoInverse)ᵀ * (M * S.hermitianPseudoInverse)
      = S.hermitianPseudoInverseᵀ * (Mᵀ * M) * S.hermitianPseudoInverse := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = S.hermitianPseudoInverse * (S * S) * S.hermitianPseudoInverse := by
        rw [hSpt, hSS]
    _ = (S.hermitianPseudoInverse * S) * (S * S.hermitianPseudoInverse) := by
        simp only [Matrix.mul_assoc]
    _ = S.hermitianRangeProj * S.hermitianRangeProj := by
        rw [← (Matrix.commute_hermitianPseudoInverse S).eq, ← Matrix.hermitianRangeProj_def]
    _ = S.hermitianRangeProj := Matrix.hermitianRangeProj_mul_self S
    _ = (Mᵀ * M).hermitianRangeProj := Matrix.hermitianRangeProj_cfc_sqrt hG

private lemma transpose_mul_nullPolarCompletion {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Mᵀ * nullPolarCompletion M = 0 := by
  rw [nullPolarCompletion, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h
  · obtain ⟨v, hv⟩ := gsCol_mem_range (leftKernelProj M) i
    have hMv : Mᵀ *ᵥ gsCol (leftKernelProj M) i = 0 := by
      rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      have hMl : Mᵀ * leftKernelProj M = 0 := by
        have := congrArg Matrix.transpose (leftKernelProj_mul_eq_zero M)
        simpa only [Matrix.transpose_mul, leftKernelProj_transpose, Matrix.transpose_zero] using
          this
      rw [hMl, Matrix.zero_mulVec]
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hcol : ∑ x : Fin m, Mᵀ a x * (gsCol (leftKernelProj M) i x *
        gsCol (rightKernelProj M) j b) =
        (∑ x : Fin m, Mᵀ a x * gsCol (leftKernelProj M) i x) *
          gsCol (rightKernelProj M) j b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hcol]
    have hzero := congrFun hMv a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hzero
    rw [hzero, zero_mul]
  · simp

private lemma activePolarFactor_transpose_mul_null {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (activePolarFactor M)ᵀ * nullPolarCompletion M = 0 := by
  let S := CFC.sqrt (Mᵀ * M)
  have hSpt : S.hermitianPseudoInverseᵀ = S.hermitianPseudoInverse := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_hermitianPseudoInverse S).eq
  change (M * S.hermitianPseudoInverse)ᵀ * nullPolarCompletion M = 0
  calc (M * S.hermitianPseudoInverse)ᵀ * nullPolarCompletion M
      = S.hermitianPseudoInverseᵀ * (Mᵀ * nullPolarCompletion M) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hSpt, transpose_mul_nullPolarCompletion M, Matrix.mul_zero]

private lemma null_transpose_mul_null {m n : ℕ} (hnm : n ≤ m) (M : Matrix (Fin m) (Fin n) ℝ) :
    (nullPolarCompletion M)ᵀ * nullPolarCompletion M = rightKernelProj M := by
  let KR := rightKernelProj M
  let KL := leftKernelProj M
  have hvec_mul : ∀ {u₁ u₂ : Fin m → ℝ} {v₁ v₂ : Fin n → ℝ},
      (Matrix.vecMulVec u₁ v₁)ᵀ * Matrix.vecMulVec u₂ v₂ =
        (u₁ ⬝ᵥ u₂) • Matrix.vecMulVec v₁ v₂ := by
    intro u₁ u₂ v₁ v₂
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm : ∀ j : Fin n,
      (∑ i : Fin m, if gsCol KR j ≠ 0 ∧ gsCol KL i ≠ 0 ∧ gsRankIndex KR j = gsRankIndex KL i
        then Matrix.vecMulVec (gsCol KL i) (gsCol KR j) else 0)ᵀ * nullPolarCompletion M =
      if gsCol KR j ≠ 0 then Matrix.vecMulVec (gsCol KR j) (gsCol KR j) else 0 := by
    intro j
    by_cases hj : gsCol KR j ≠ 0
    · have hrank : gsRankIndex KR j < KL.rank :=
        (gsRankIndex_lt_rank KR hj).trans_le (rank_rightKernelProj_le_leftKernelProj hnm M)
      obtain ⟨i₀, ⟨hi₀_ne, hi₀_rk⟩, hi₀_uniq⟩ := exists_unique_gsRankIndex KL hrank
      have hLHS : (∑ i : Fin m,
          if gsCol KR j ≠ 0 ∧ gsCol KL i ≠ 0 ∧ gsRankIndex KR j = gsRankIndex KL i
          then Matrix.vecMulVec (gsCol KL i) (gsCol KR j) else 0) =
          Matrix.vecMulVec (gsCol KL i₀) (gsCol KR j) := by
        rw [Finset.sum_eq_single i₀]
        · split_ifs with h
          · rfl
          · exact absurd ⟨hj, hi₀_ne, hi₀_rk.symm⟩ h
        · intro i _ hne
          split_ifs with h
          · exact absurd (hi₀_uniq i ⟨h.2.1, h.2.2.symm⟩) hne
          · rfl
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hLHS, nullPolarCompletion, Matrix.mul_sum, Finset.sum_eq_single j]
      · rw [Matrix.mul_sum, Finset.sum_eq_single i₀]
        · have hcond : (if gsCol KR j ≠ 0 ∧ gsCol KL i₀ ≠ 0 ∧ gsRankIndex KR j = gsRankIndex KL i₀
              then Matrix.vecMulVec (gsCol KL i₀) (gsCol KR j) else 0) =
              Matrix.vecMulVec (gsCol KL i₀) (gsCol KR j) := by
            split_ifs with h
            · rfl
            · exact absurd ⟨hj, hi₀_ne, hi₀_rk.symm⟩ h
          rw [hcond, hvec_mul]
          rcases gsCol_dotProduct_self KL i₀ with h0 | h1
          · exact absurd h0 hi₀_ne
          · rw [h1, one_smul]
            symm
            rw [ite_eq_left_iff]
            intro hnot
            exact absurd hj hnot
        · intro i _ hne
          split_ifs with h
          · rw [hvec_mul, gsCol_dotProduct_eq_zero KL hne.symm, zero_smul]
          · simp
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · intro j' _ hj'
        rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with h
        · have hi_ne : i ≠ i₀ := by
            intro hEq
            subst hEq
            have heq_rk : gsRankIndex KR j' = gsRankIndex KR j := h.2.2.trans hi₀_rk
            have hinj := (gsRankIndex_strictMonoOn KR).injOn h.1 hj heq_rk
            exact hj' hinj
          rw [hvec_mul, gsCol_dotProduct_eq_zero KL hi_ne.symm, zero_smul]
        · simp
      · intro h; exact absurd (Finset.mem_univ j) h
    · simp only [hj, false_and, ↓reduceIte, Finset.sum_const_zero, Matrix.transpose_zero,
        Matrix.zero_mul]
  calc (nullPolarCompletion M)ᵀ * nullPolarCompletion M
      = ∑ j : Fin n,
          (∑ i : Fin m,
            if gsCol KR j ≠ 0 ∧ gsCol KL i ≠ 0 ∧ gsRankIndex KR j = gsRankIndex KL i
            then Matrix.vecMulVec (gsCol KL i) (gsCol KR j) else 0)ᵀ * nullPolarCompletion M := by
        rw [nullPolarCompletion, Matrix.transpose_sum, Matrix.sum_mul]
    _ = ∑ j : Fin n, if gsCol KR j ≠ 0 then Matrix.vecMulVec (gsCol KR j) (gsCol KR j) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = KR := sum_vecMulVec_gsCol_eq_of_proj (rightKernelProj_transpose M)
        (rightKernelProj_mul_self M)

private lemma polarOrth_transpose_mul_self {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    (polarOrth M)ᵀ * polarOrth M = 1 := by
  have h1 := activePolarFactor_transpose_mul_self M
  have h2 := activePolarFactor_transpose_mul_null M
  have h2t : (nullPolarCompletion M)ᵀ * activePolarFactor M = 0 := by
    have := congrArg Matrix.transpose h2
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using this
  have h3 := null_transpose_mul_null hnm M
  calc (polarOrth M)ᵀ * polarOrth M
      = (activePolarFactor M)ᵀ * activePolarFactor M +
          (activePolarFactor M)ᵀ * nullPolarCompletion M +
          (nullPolarCompletion M)ᵀ * activePolarFactor M +
          (nullPolarCompletion M)ᵀ * nullPolarCompletion M := by
        simp only [polarOrth, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        abel
    _ = (Mᵀ * M).hermitianRangeProj + rightKernelProj M := by
        rw [h1, h2, h2t, h3, add_zero, add_zero]
    _ = 1 := by simp [rightKernelProj]

private lemma polarOrth_l2_opNorm_eq_one {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    @Norm.norm (Matrix (Fin m) (Fin n) ℝ)
      Matrix.instL2OpNormedAddCommGroup.toNorm (polarOrth M) = 1 := by
  have hgram : (polarOrth M)ᵀ * polarOrth M = 1 := polarOrth_transpose_mul_self hnm M
  have hle : @Norm.norm (Matrix (Fin m) (Fin n) ℝ)
      Matrix.instL2OpNormedAddCommGroup.toNorm (polarOrth M) ≤ 1 := by
    rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, hgram, sub_self]
    exact Matrix.PosSemidef.zero
  have hge : 1 ≤ @Norm.norm (Matrix (Fin m) (Fin n) ℝ)
      Matrix.instL2OpNormedAddCommGroup.toNorm (polarOrth M) := by
    let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
    have hx : ‖x‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1 = 1 := by simp
    have hnorm := Matrix.norm_toEuclideanLin_eq_of_transpose_mul_self_eq (hgram.trans h1.symm) x
    rw [Matrix.toLpLin_one, LinearMap.id_apply, hx] at hnorm
    have hle_op := Matrix.l2_opNorm_mulVec (polarOrth M) x
    change ‖(polarOrth M).toEuclideanLin x‖ ≤ _ at hle_op
    rw [hnorm, hx, mul_one] at hle_op
    exact hle_op
  exact le_antisymm hle hge

private lemma polarOrth_frobenius_norm_sq_eq {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖polarOrth M‖ ^ 2 = (n : ℝ) := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    polarOrth_transpose_mul_self hnm M, Matrix.trace_one, Fintype.card_fin]

private lemma polarOrth_inner_eq_nuclearNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.frobeniusBilin (Fin m) (Fin n) (polarOrth M) M = Matrix.nuclearNorm M := by
  rw [Matrix.frobeniusBilin_eq_trace_transpose_mul,
    Matrix.nuclearNorm_eq_trace_sqrt_transpose_mul_self]
  let S := CFC.sqrt (Mᵀ * M)
  have hG : (Mᵀ * M).PosSemidef := posSemidef_transpose_mul_self M
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Mᵀ * M))
  have hSpt : S.hermitianPseudoInverseᵀ = S.hermitianPseudoInverse := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_hermitianPseudoInverse S).eq
  have hSS : S * S = Mᵀ * M := CFC.sqrt_mul_sqrt_self (Mᵀ * M) hG.nonneg
  have hP0 : (activePolarFactor M)ᵀ * M = S := by
    calc (M * S.hermitianPseudoInverse)ᵀ * M
        = S.hermitianPseudoInverseᵀ * (Mᵀ * M) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S.hermitianPseudoInverse * (S * S) := by rw [hSpt, hSS]
      _ = (S.hermitianPseudoInverse * S) * S := by simp only [Matrix.mul_assoc]
      _ = (S * S.hermitianPseudoInverse) * S := by
          rw [(Matrix.commute_hermitianPseudoInverse S).eq]
      _ = S := by
          rw [← Matrix.hermitianRangeProj_def]
          exact Matrix.hermitianRangeProj_mul_eq hS.isHermitian
  have hnullM : (nullPolarCompletion M)ᵀ * M = 0 := by
    have := congrArg Matrix.transpose (transpose_mul_nullPolarCompletion M)
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using this
  rw [polarOrth, Matrix.transpose_add, Matrix.add_mul, hP0, hnullM, add_zero]

/-- Whenever `1 ≤ n` and `n ≤ m`, `polarOrth` satisfies `IsPolarOrth`. -/
theorem isPolarOrth_polarOrth {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    IsPolarOrth (polarOrth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  ⟨measurable_polarOrth m n, polarOrth_l2_opNorm_eq_one hn hnm,
    polarOrth_frobenius_norm_sq_eq hnm, polarOrth_inner_eq_nuclearNorm⟩

end PolarOrth

end Papers.arxiv_2606_08783
