module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Rahuldev Ghorai, "A
   structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order
   PDEs", arXiv:2609.05939, https://arxiv.org/abs/2609.05939. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2609_05939.Defs

import Mathlib.Basic.Real.Basic

/-!
# Positivity and Nonnegativity Preservation (`arXiv:2609.05939`)

This module formalizes the corrector timestep restriction Eq. (3.51) (`main.tex:1327`,
`PositivityCfl`, `StrictPositivityCfl`) and the repaired nonnegativity and strict positivity
preservation results corresponding to Lemma 3.6 (`main.tex:1324-1438`) from Barthwal and Ghorai,
*"A structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order
PDEs"* (`arXiv:2609.05939`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_05939.PositivityCfl`,
  `Papers.arxiv_2609_05939.positivityCfl_def`,
  `Papers.arxiv_2609_05939.positivityCfl_iff`: non-strict CFL condition
  Eq. (3.51) (`main.tex:1327`).
* `Papers.arxiv_2609_05939.StrictPositivityCfl`,
  `Papers.arxiv_2609_05939.strictPositivityCfl_def`,
  `Papers.arxiv_2609_05939.strictPositivityCfl_iff`: strict `<` CFL variant yielding strict
  positivity `0 < Unext.u j`.
* `Papers.arxiv_2609_05939.corrector_u_nonneg_of_positivityCfl`,
  `Papers.arxiv_2609_05939.corrector_u_pos_of_strictPositivityCfl`,
  `Papers.arxiv_2609_05939.scheme_u_nonneg`,
  `Papers.arxiv_2609_05939.scheme_u_pos`: cellwise and global nonnegativity and strict
  positivity results.

## Source correspondence

* `main.tex` (`arXiv:2609.05939`):
  * Lemma 3.6, Eq. (3.51) (`main.tex:1324-1438`):
    `PositivityCfl`, `StrictPositivityCfl`, `scheme_u_nonneg`, `scheme_u_pos`.

## Formalization Notes

Lemma 3.6 (`main.tex:1324-1438`) states strict positivity
$u_{\mathbf{j}}^{n+1} > 0$ under the non-strict inequality Eq. (3.51)
($\le$), whereas the proof on `main.tex:1436` establishes only $u_{\mathbf{j}}^{n+1} \ge 0$
(`scheme_u_nonneg`). Strict positivity holds under the strict `<` condition
(`StrictPositivityCfl`, `scheme_u_pos`); see
`Papers.arxiv_2609_05939.positivity_strict_counterexample` in `ConcreteModels.lean` and
`README.md#formalization-notes`.
-/

public section

open scoped BigOperators
open NumericalAnalysis

namespace Papers.arxiv_2609_05939

/-! ### Positivity and Nonnegativity Preservation -/

section Positivity

/-- Sufficient CFL timestep condition at cell `j` for
nonnegativity of `Unext.u j`. -/
def PositivityCfl {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (j : Fin d → ZMod N) : Prop :=
  (S.dt / S.dx) * Finset.univ.sup' ⟨⟨0, S.dim_pos⟩, Finset.mem_univ _⟩ (fun α : Fin d ↦
      |Ustar.q j α| + |Ustar.q (gridShiftIdx j α (-1)) α| +
        Real.sqrt (2 * |P.pressure (Ustar.u (gridShiftIdx j α 1)) -
          2 * P.pressure (Ustar.u j) + P.pressure (Ustar.u (gridShiftIdx j α (-1)))|)) ≤
    (1 / (d : ℝ)) * min 1 (Ustar.u j)

/-- Explicit defining formula for `PositivityCfl`. -/
theorem positivityCfl_def {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (j : Fin d → ZMod N) :
    PositivityCfl P S Ustar j ↔
      (S.dt / S.dx) * Finset.univ.sup' ⟨⟨0, S.dim_pos⟩, Finset.mem_univ _⟩ (fun α : Fin d ↦
          |Ustar.q j α| + |Ustar.q (gridShiftIdx j α (-1)) α| +
            Real.sqrt (2 * |P.pressure (Ustar.u (gridShiftIdx j α 1)) -
              2 * P.pressure (Ustar.u j) + P.pressure (Ustar.u (gridShiftIdx j α (-1)))|)) ≤
        (1 / (d : ℝ)) * min 1 (Ustar.u j) := by rfl

private lemma mul_sup'_le_iff {d : ℕ} (hd : 0 < d) {c b : ℝ} (hc : 0 < c) (g : Fin d → ℝ) :
    c * Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ g ≤ b ↔ ∀ α : Fin d, c * g α ≤ b := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ⟨fun h α ↦ (mul_le_mul_of_nonneg_left (Finset.le_sup' g (Finset.mem_univ α)) hc.le).trans
    h, fun h ↦ ?_⟩
  have hs : Finset.univ.sup' hne g ≤ b / c :=
    Finset.sup'_le _ _ fun α _ ↦ by rw [le_div_iff₀ hc, mul_comm]; exact h α
  exact (mul_le_mul_of_nonneg_left hs hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')

private lemma mul_sup'_lt_iff {d : ℕ} (hd : 0 < d) {c b : ℝ} (hc : 0 < c) (g : Fin d → ℝ) :
    c * Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ g < b ↔ ∀ α : Fin d, c * g α < b := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ⟨fun h α ↦ (mul_le_mul_of_nonneg_left (Finset.le_sup' g (Finset.mem_univ α))
    hc.le).trans_lt h, fun h ↦ ?_⟩
  have hs : Finset.univ.sup' hne g < b / c :=
    (Finset.sup'_lt_iff hne).mpr fun α _ ↦ by rw [lt_div_iff₀ hc, mul_comm]; exact h α
  exact (mul_lt_mul_of_pos_left hs hc).trans_eq (mul_div_cancel₀ _ hc.ne')

/-- Characterization of `PositivityCfl` by universal quantification over directions `α`. -/
@[simp] theorem positivityCfl_iff {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (j : Fin d → ZMod N) :
    PositivityCfl P S Ustar j ↔ ∀ α : Fin d, (S.dt / S.dx) *
        (|Ustar.q j α| + |Ustar.q (gridShiftIdx j α (-1)) α| +
          Real.sqrt (2 * |P.pressure (Ustar.u (gridShiftIdx j α 1)) -
            2 * P.pressure (Ustar.u j) + P.pressure (Ustar.u (gridShiftIdx j α (-1)))|)) ≤
        (1 / (d : ℝ)) * min 1 (Ustar.u j) := by
  rw [positivityCfl_def P S Ustar j]
  exact mul_sup'_le_iff S.dim_pos (div_pos S.dt_pos S.dx_pos) _

/-- Strict positivity CFL condition at cell `j` (`<` in Eq. (3.51), `main.tex:1327`). -/
def StrictPositivityCfl {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (j : Fin d → ZMod N) : Prop :=
  (S.dt / S.dx) * Finset.univ.sup' ⟨⟨0, S.dim_pos⟩, Finset.mem_univ _⟩ (fun α : Fin d ↦
      |Ustar.q j α| + |Ustar.q (gridShiftIdx j α (-1)) α| +
        Real.sqrt (2 * |P.pressure (Ustar.u (gridShiftIdx j α 1)) -
          2 * P.pressure (Ustar.u j) + P.pressure (Ustar.u (gridShiftIdx j α (-1)))|)) <
    (1 / (d : ℝ)) * min 1 (Ustar.u j)

/-- Explicit defining formula for `StrictPositivityCfl`. -/
theorem strictPositivityCfl_def {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (j : Fin d → ZMod N) :
    StrictPositivityCfl P S Ustar j ↔
      (S.dt / S.dx) * Finset.univ.sup' ⟨⟨0, S.dim_pos⟩, Finset.mem_univ _⟩ (fun α : Fin d ↦
          |Ustar.q j α| + |Ustar.q (gridShiftIdx j α (-1)) α| +
            Real.sqrt (2 * |P.pressure (Ustar.u (gridShiftIdx j α 1)) -
              2 * P.pressure (Ustar.u j) + P.pressure (Ustar.u (gridShiftIdx j α (-1)))|)) <
        (1 / (d : ℝ)) * min 1 (Ustar.u j) := by rfl

/-- Characterization of `StrictPositivityCfl` by universal quantification over directions `α`. -/
@[simp] theorem strictPositivityCfl_iff {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (j : Fin d → ZMod N) :
    StrictPositivityCfl P S Ustar j ↔ ∀ α : Fin d, (S.dt / S.dx) *
        (|Ustar.q j α| + |Ustar.q (gridShiftIdx j α (-1)) α| +
          Real.sqrt (2 * |P.pressure (Ustar.u (gridShiftIdx j α 1)) -
            2 * P.pressure (Ustar.u j) + P.pressure (Ustar.u (gridShiftIdx j α (-1)))|)) <
        (1 / (d : ℝ)) * min 1 (Ustar.u j) := by
  rw [strictPositivityCfl_def P S Ustar j]
  exact mul_sup'_lt_iff S.dim_pos (div_pos S.dt_pos S.dx_pos) _

private lemma corrector_u_eq_sum {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar Unext : GridState d N) (hcorr : CorrectorStep P S Ustar Unext) (hcu : S.cu = 2)
    (j : Fin d → ZMod N) :
    Unext.u j = Ustar.u j - ∑ α : Fin d,
      ((S.dt / S.dx) * (Ustar.q j α - Ustar.q (gridShiftIdx j α (-1)) α) -
        (S.dt / S.dx) ^ 2 * 2 * S.eps * (P.pressure (Ustar.u (gridShiftIdx j α 1)) -
          2 * P.pressure (Ustar.u j) + P.pressure (Ustar.u (gridShiftIdx j α (-1))))) := by
  have h1 := hcorr.h_eq j
  have hu : Unext.u j = Ustar.u j - S.dt * divBwd S.dx Ustar.q j +
      S.dt * S.r1 * laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j := by
    field_simp [S.dt_pos.ne'] at h1 ⊢; linarith
  rw [hu, show S.r1 = 2 * S.eps * S.dt by rw [S.r1_def, hcu], divBwd_apply, laplacian_eq_stencil,
    Finset.mul_sum, Finset.mul_sum, sub_add, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [diffBwd_apply]; field_simp [S.dx_pos.ne']

private lemma cell_dir_le_of_le_one {lam eps q1 q2 d2pi : ℝ} (hlam : 0 < lam)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (h1 : lam * (|q1| + |q2| + Real.sqrt (2 * |d2pi|)) ≤ 1) :
    lam * (q1 - q2) - lam ^ 2 * 2 * eps * d2pi ≤
      lam * (|q1| + |q2| + Real.sqrt (2 * |d2pi|)) := by
  have hsqrt : Real.sqrt (2 * eps * |d2pi|) ≤ Real.sqrt (2 * |d2pi|) :=
    Real.sqrt_le_sqrt (by nlinarith [abs_nonneg d2pi])
  set a := lam * |q1 - q2|; set c := lam * Real.sqrt (2 * eps * |d2pi|)
  have ha : 0 ≤ a := mul_nonneg hlam.le (abs_nonneg _)
  have hc : 0 ≤ c := mul_nonneg hlam.le (Real.sqrt_nonneg _)
  have hcomb : a + c ≤ lam * (|q1| + |q2| + Real.sqrt (2 * |d2pi|)) :=
    (mul_add _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (add_le_add (abs_sub _ _) hsqrt) hlam.le)
  have hc_sq : c ^ 2 ≤ c := by nlinarith [show c ≤ 1 by linarith]
  have hc_eq : c ^ 2 = lam ^ 2 * 2 * eps * |d2pi| := by
    rw [show c = lam * Real.sqrt (2 * eps * |d2pi|) from rfl, mul_pow,
      Real.sq_sqrt (by positivity)]; ring
  have hq : lam * (q1 - q2) ≤ a := mul_le_mul_of_nonneg_left (le_abs_self _) hlam.le
  have hpi : -(lam ^ 2 * 2 * eps * d2pi) ≤ lam ^ 2 * 2 * eps * |d2pi| := by
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs d2pi) (by positivity : 0 ≤ lam ^ 2 * 2 * eps)]
  linarith

private lemma min_div_d_le_one {d : ℕ} (hd : 0 < d) (u : ℝ) : (1 / (d : ℝ)) * min 1 u ≤ 1 :=
  (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
    (by rw [mul_one, div_le_one (by exact_mod_cast hd)]; exact_mod_cast hd)

private lemma sum_const_div_d {d : ℕ} (hd : 0 < d) (u : ℝ) :
    (∑ _α : Fin d, (1 / (d : ℝ)) * u) = u := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hd_ne]

/-- Nonnegativity preservation (`0 ≤ Unext.u j`) under `PositivityCfl` when `S.cu = 2`. -/
theorem corrector_u_nonneg_of_positivityCfl {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar Unext : GridState d N) (hcorr : CorrectorStep P S Ustar Unext) (hcu : S.cu = 2)
    (j : Fin d → ZMod N) (hcfl : PositivityCfl P S Ustar j) : 0 ≤ Unext.u j := by
  rw [corrector_u_eq_sum P S Ustar Unext hcorr hcu j]
  have hm_le_u : (1 / (d : ℝ)) * min 1 (Ustar.u j) ≤ (1 / (d : ℝ)) * Ustar.u j :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun α _ ↦ by
    have hα := (positivityCfl_iff P S Ustar j).mp hcfl α
    exact (cell_dir_le_of_le_one (div_pos S.dt_pos S.dx_pos) S.eps_pos.le S.eps_le_one
      (hα.trans (min_div_d_le_one S.dim_pos (Ustar.u j)))).trans (hα.trans hm_le_u)
  linarith [sum_const_div_d S.dim_pos (Ustar.u j)]

/-- Strict positivity (`0 < Unext.u j`) under `StrictPositivityCfl`
when `S.cu = 2`. -/
theorem corrector_u_pos_of_strictPositivityCfl {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar Unext : GridState d N) (hcorr : CorrectorStep P S Ustar Unext) (hcu : S.cu = 2)
    (j : Fin d → ZMod N) (hcfl : StrictPositivityCfl P S Ustar j) : 0 < Unext.u j := by
  rw [corrector_u_eq_sum P S Ustar Unext hcorr hcu j]
  have hm_le_u : (1 / (d : ℝ)) * min 1 (Ustar.u j) ≤ (1 / (d : ℝ)) * Ustar.u j :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hsum := Finset.sum_lt_sum_of_nonempty
    (⟨⟨0, S.dim_pos⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d)).Nonempty)
    fun α _ ↦ by
      have hα := (strictPositivityCfl_iff P S Ustar j).mp hcfl α
      exact (cell_dir_le_of_le_one (div_pos S.dt_pos S.dx_pos) S.eps_pos.le S.eps_le_one
        (hα.le.trans (min_div_d_le_one S.dim_pos (Ustar.u j)))).trans_lt (hα.trans_le hm_le_u)
  linarith [sum_const_div_d S.dim_pos (Ustar.u j)]

/-- Global nonnegativity preservation for the canonical IMEX scheme under `PositivityCfl`. -/
theorem scheme_u_nonneg {d N : ℕ} (P : ModelParams) (G : PeriodicDiffGrid d N)
    {gamma dt eps : ℝ} (hg : 0 < gamma) (hdt : 0 < dt) (he : 0 < eps) (he1 : eps ≤ 1)
    (Un Ustar Unext : GridState d N)
    (hstep : ImexStep P (SchemeParams.canonical G gamma dt eps hg hdt he he1) Un Ustar Unext)
    (hcfl : ∀ j : Fin d → ZMod N,
      PositivityCfl P (SchemeParams.canonical G gamma dt eps hg hdt he he1) Ustar j) :
    ∀ j : Fin d → ZMod N, 0 ≤ Unext.u j := fun j ↦
  corrector_u_nonneg_of_positivityCfl P _ Ustar Unext hstep.corrector rfl j (hcfl j)

/-- Global strict positivity preservation for the canonical IMEX scheme under
`StrictPositivityCfl`. -/
theorem scheme_u_pos {d N : ℕ} (P : ModelParams) (G : PeriodicDiffGrid d N)
    {gamma dt eps : ℝ} (hg : 0 < gamma) (hdt : 0 < dt) (he : 0 < eps) (he1 : eps ≤ 1)
    (Un Ustar Unext : GridState d N)
    (hstep : ImexStep P (SchemeParams.canonical G gamma dt eps hg hdt he he1) Un Ustar Unext)
    (hcfl : ∀ j : Fin d → ZMod N,
      StrictPositivityCfl P (SchemeParams.canonical G gamma dt eps hg hdt he he1) Ustar j) :
    ∀ j : Fin d → ZMod N, 0 < Unext.u j := fun j ↦
  corrector_u_pos_of_strictPositivityCfl P _ Ustar Unext hstep.corrector rfl j (hcfl j)

end Positivity

end Papers.arxiv_2609_05939
