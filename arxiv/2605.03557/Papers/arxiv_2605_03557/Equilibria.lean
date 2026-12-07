module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Claire Postlethwaite, Jan
   Sieber, "Local interaction of two systems with saddle-node bifurcations: mutualistic and
   mixed cases", arXiv:2605.03557 (v1), https://arxiv.org/abs/2605.03557, DOI:
   https://doi.org/10.1088/1361-6544/ae788a. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2605_03557.NormalForm

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Topology.Algebra.Polynomial

/-!
# Quartic Equilibrium Reduction, Parity, and Parameter-Region Witnesses

Formalization of the univariate quartic equilibrium reduction, sharp cardinality bounds, even
parity off the saddle-node locus, and concrete intended-domain phase-portrait witnesses at
`(α, β) = (31/10, ±13/10)` from Sections 3–4 of `arXiv:2605.03557v1` (`main-new.tex`).

## Main declarations

- `Papers.arxiv_2605_03557.eqQuarticX`, `Papers.arxiv_2605_03557.eqQuarticY`,
  `Papers.arxiv_2605_03557.isEquilibrium_iff_eqQuarticX`,
  `Papers.arxiv_2605_03557.isEquilibrium_iff_eqQuarticY`,
  `Papers.arxiv_2605_03557.isEquilibrium_iff_of_zero_zero`,
  `Papers.arxiv_2605_03557.derivative_eqQuarticX_eval`,
  `Papers.arxiv_2605_03557.eval_derivative_eqQuarticX`: univariate quartic reductions and exact
  first, second, and third polynomial derivatives.
- `Papers.arxiv_2605_03557.finite_isEquilibrium`,
  `Papers.arxiv_2605_03557.ncard_isEquilibrium_le_four`,
  `Papers.arxiv_2605_03557.even_ncard_isEquilibrium_of_det_ne_zero`,
  `Papers.arxiv_2605_03557.ncard_isEquilibrium_mem_of_det_ne_zero`: finiteness, sharp upper
  bound `≤ 4`, and even parity `∈ {0, 2, 4}` off the saddle-node locus.
- `Papers.arxiv_2605_03557.isLocallyAsymptoticallyStable_of_hurwitz`,
  `Papers.arxiv_2605_03557.not_isLyapunovStable_of_det_neg`: nonlinear Hurwitz sink stability and
  saddle Lyapunov instability for `vectorField`.
- `Papers.arxiv_2605_03557.mutualistic_zero_equilibria_witness`,
  `Papers.arxiv_2605_03557.mutualistic_two_equilibria_witness`,
  `Papers.arxiv_2605_03557.mutualistic_four_equilibria_witness`,
  `Papers.arxiv_2605_03557.mixed_zero_equilibria_witness`,
  `Papers.arxiv_2605_03557.mixed_two_unstable_equilibria_witness`,
  `Papers.arxiv_2605_03557.mixed_two_sinks_equilibria_witness`: intended-domain phase-portrait
  witnesses at `(α, β) = (31/10, ±13/10)`.

## Source correspondence

- Section 3 (Fig. 1, `main-new.tex`, lines 292–326): mutualistic equilibrium
  counts (`0`, `2`, `4`) and sink/saddle stabilities at `(α, β) = (31/10, 13/10)`.
- Section 4 (Fig. 2 & Fig. 4, `main-new.tex`, lines 430–467): mixed-case
  equilibrium counts (`0`, `2` unstable without sink, `4` with two sinks and two saddles) at
  `(α, β) = (31/10, -13/10)`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Polynomial Set Topology

namespace Papers.arxiv_2605_03557

/-! ### 1. Quartic Equilibrium Reduction, Cardinality ≤ 4, and Even Parity -/

section QuarticReduction

/-- Univariate quartic polynomial in `x` obtained by eliminating `y` from `vectorField α β lam gam`
when `α ≠ 0`: `(X ^ 2 - C (lam + gam)) ^ 2 - C (4 * α ^ 2) * (C (lam - gam) - C (2 * β) * X)`. -/
noncomputable def eqQuarticX (α β lam gam : ℝ) : Polynomial ℝ :=
  (X ^ 2 - C (lam + gam)) ^ 2 - C (4 * α ^ 2) * (C (lam - gam) - C (2 * β) * X)

theorem eqQuarticX_def (α β lam gam : ℝ) :
    eqQuarticX α β lam gam =
      (X ^ 2 - C (lam + gam)) ^ 2 - C (4 * α ^ 2) * (C (lam - gam) - C (2 * β) * X) := by rfl

@[simp, grind =] theorem eqQuarticX_eval (α β lam gam x : ℝ) :
    (eqQuarticX α β lam gam).eval x =
      (x ^ 2 - (lam + gam)) ^ 2 - 4 * α ^ 2 * ((lam - gam) - 2 * β * x) := by
  rw [eqQuarticX_def]; simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul]

/-- Univariate quartic polynomial in `y` obtained by eliminating `x` from `vectorField α β lam gam`
when `β ≠ 0`. -/
noncomputable def eqQuarticY (α β lam gam : ℝ) : Polynomial ℝ :=
  (X ^ 2 - C (lam - gam)) ^ 2 - C (4 * β ^ 2) * (C (lam + gam) - C (2 * α) * X)

theorem eqQuarticY_def (α β lam gam : ℝ) :
    eqQuarticY α β lam gam =
      (X ^ 2 - C (lam - gam)) ^ 2 - C (4 * β ^ 2) * (C (lam + gam) - C (2 * α) * X) := by rfl

theorem eqQuarticY_eq_eqQuarticX (α β lam gam : ℝ) :
    eqQuarticY α β lam gam = eqQuarticX β α lam (-gam) := by
  rw [eqQuarticY_def, eqQuarticX_def, sub_neg_eq_add]; simp only [← sub_eq_add_neg]

@[simp, grind =] theorem eqQuarticY_eval (α β lam gam y : ℝ) :
    (eqQuarticY α β lam gam).eval y =
      (y ^ 2 - (lam - gam)) ^ 2 - 4 * β ^ 2 * ((lam + gam) - 2 * α * y) := by
  rw [eqQuarticY_def]; simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul]

/-- Exact closed-form evaluation of the first, second, and third polynomial derivatives of
`eqQuarticX α β lam gam` at `x : ℝ`. -/
theorem eval_derivative_eqQuarticX (α β lam gam x : ℝ) :
    (Polynomial.derivative (eqQuarticX α β lam gam)).eval x =
      4 * x ^ 3 - 4 * (lam + gam) * x + 8 * α ^ 2 * β ∧
    (Polynomial.derivative (Polynomial.derivative (eqQuarticX α β lam gam))).eval x =
      12 * x ^ 2 - 4 * (lam + gam) ∧
    (Polynomial.derivative (Polynomial.derivative
      (Polynomial.derivative (eqQuarticX α β lam gam)))).eval x = 24 * x := by
  have hp0 : eqQuarticX α β lam gam =
      X ^ 4 - C (2 * (lam + gam)) * X ^ 2 + C (8 * α ^ 2 * β) * X +
        C ((lam + gam) ^ 2 - 4 * α ^ 2 * (lam - gam)) := by
    rw [eqQuarticX_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hp1 : Polynomial.derivative (eqQuarticX α β lam gam) =
      C 4 * X ^ 3 - C (4 * (lam + gam)) * X + C (8 * α ^ 2 * β) := by
    rw [hp0]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_X_pow]
    simp only [Nat.cast_ofNat, map_add, map_mul, map_ofNat]
    ring
  have hp2 : Polynomial.derivative (Polynomial.derivative (eqQuarticX α β lam gam)) =
      C 12 * X ^ 2 - C (4 * (lam + gam)) := by
    rw [hp1]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_X_pow]
    simp only [Nat.cast_ofNat, map_add, map_mul, map_ofNat]
    ring
  have hp3 : Polynomial.derivative (Polynomial.derivative
      (Polynomial.derivative (eqQuarticX α β lam gam))) = C 24 * X := by
    rw [hp2]
    simp only [derivative_sub, derivative_mul, derivative_C, derivative_X_pow]
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hp1]; simp
  · rw [hp2]; simp
  · rw [hp3]; simp

private lemma monic_and_natDegree_eqQuarticX (α β lam gam : ℝ) :
    (eqQuarticX α β lam gam).Monic ∧ (eqQuarticX α β lam gam).natDegree = 4 := by
  let p : Polynomial ℝ := (X ^ 2 - C (lam + gam)) ^ 2
  let q : Polynomial ℝ := C (4 * α ^ 2) * (C (lam - gam) - C (2 * β) * X)
  have hp_monic : p.Monic := (monic_X_pow_sub_C (lam + gam) (by norm_num : (2 : ℕ) ≠ 0)).pow 2
  have hp_deg : p.natDegree = 4 := by dsimp [p]; rw [natDegree_pow, natDegree_X_pow_sub_C]
  have hq_deg : q.natDegree ≤ 1 := by
    dsimp [q]; refine (natDegree_mul_le).trans ?_; rw [natDegree_C, zero_add]
    exact (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_mul_le).trans (by rw [natDegree_C, natDegree_X])))
  have hlt : q.natDegree < p.natDegree := by omega
  rw [eqQuarticX_def]
  exact ⟨hp_monic.sub_of_left (degree_lt_degree hlt),
    (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hp_deg⟩

/-- `eqQuarticX α β lam gam` is always monic. -/
theorem monic_eqQuarticX (α β lam gam : ℝ) : (eqQuarticX α β lam gam).Monic :=
  (monic_and_natDegree_eqQuarticX α β lam gam).1

/-- `eqQuarticX α β lam gam` always has degree `4`. -/
theorem natDegree_eqQuarticX (α β lam gam : ℝ) : (eqQuarticX α β lam gam).natDegree = 4 :=
  (monic_and_natDegree_eqQuarticX α β lam gam).2

/-- `eqQuarticY α β lam gam` is always monic. -/
theorem monic_eqQuarticY (α β lam gam : ℝ) : (eqQuarticY α β lam gam).Monic := by
  rw [eqQuarticY_eq_eqQuarticX]; exact monic_eqQuarticX β α lam (-gam)

/-- `eqQuarticY α β lam gam` always has degree `4`. -/
theorem natDegree_eqQuarticY (α β lam gam : ℝ) : (eqQuarticY α β lam gam).natDegree = 4 := by
  rw [eqQuarticY_eq_eqQuarticX]; exact natDegree_eqQuarticX β α lam (-gam)

/-- When `α ≠ 0`, `p` is an equilibrium of `vectorField α β lam gam` if and only if `p.1` is a
root of `eqQuarticX α β lam gam` and `p.2 = (lam + gam - p.1 ^ 2) / (2 * α)`. -/
theorem isEquilibrium_iff_eqQuarticX {α : ℝ} (hα : α ≠ 0) (β lam gam : ℝ) (p : ℝ × ℝ) :
    IsEquilibrium α β lam gam p ↔
      (eqQuarticX α β lam gam).eval p.1 = 0 ∧ p.2 = (lam + gam - p.1 ^ 2) / (2 * α) := by
  rw [isEquilibrium_iff, eqQuarticX_eval]
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  constructor
  · rintro ⟨h1, h2⟩
    have hy : p.2 = (lam + gam - p.1 ^ 2) / (2 * α) :=
      (eq_div_iff h2α).mpr (by linear_combination h1)
    have h4 : (p.1 ^ 2 - (lam + gam)) ^ 2 - 4 * α ^ 2 * (lam - gam - 2 * β * p.1) =
        4 * α ^ 2 * (p.2 ^ 2 - lam + gam + 2 * β * p.1) := by rw [hy]; field_simp [hα]; ring
    exact ⟨by rw [h4, h2, mul_zero], hy⟩
  · rintro ⟨hx, hy⟩
    refine ⟨by rw [hy]; field_simp [hα]; ring, ?_⟩
    have h4 : 4 * α ^ 2 * (p.2 ^ 2 - lam + gam + 2 * β * p.1) =
        (p.1 ^ 2 - (lam + gam)) ^ 2 - 4 * α ^ 2 * (lam - gam - 2 * β * p.1) := by
      rw [hy]; field_simp [hα]; ring
    rw [hx] at h4
    exact (mul_eq_zero.mp h4).resolve_left (by positivity)

/-- When `β ≠ 0`, `p` is an equilibrium of `vectorField α β lam gam` if and only if `p.2` is a
root of `eqQuarticY α β lam gam` and `p.1 = (lam - gam - p.2 ^ 2) / (2 * β)`. -/
theorem isEquilibrium_iff_eqQuarticY (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (lam gam : ℝ) (p : ℝ × ℝ) :
    IsEquilibrium α β lam gam p ↔
      (eqQuarticY α β lam gam).eval p.2 = 0 ∧ p.1 = (lam - gam - p.2 ^ 2) / (2 * β) := by
  have hsym : IsEquilibrium α β lam gam p ↔ IsEquilibrium β α lam (-gam) (p.2, p.1) := by
    simp only [isEquilibrium_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hsym, isEquilibrium_iff_eqQuarticX hβ α lam (-gam) (p.2, p.1), eqQuarticY_eq_eqQuarticX]
  simp only [← sub_eq_add_neg]

/-- When `α = 0` and `β = 0`, the equilibrium condition decouples into the Cartesian product of two
univariate quadratics `x ^ 2 = lam + gam` and `y ^ 2 = lam - gam`. -/
theorem isEquilibrium_iff_of_zero_zero (lam gam : ℝ) (p : ℝ × ℝ) :
    IsEquilibrium 0 0 lam gam p ↔ p.1 ^ 2 = lam + gam ∧ p.2 ^ 2 = lam - gam := by
  rw [isEquilibrium_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Derivative identity relating `(eqQuarticX α β lam gam).derivative.eval x` to the Jacobian
determinant at an equilibrium `(x, y)`. -/
theorem derivative_eqQuarticX_eval {α β lam gam x y : ℝ}
    (heq : IsEquilibrium α β lam gam (x, y)) :
    (eqQuarticX α β lam gam).derivative.eval x = -2 * α * (jacobian α β x y).det := by
  rw [(eval_derivative_eqQuarticX α β lam gam x).1, jacobian_det]
  rw [isEquilibrium_iff] at heq
  linear_combination 4 * x * heq.1

/-- Derivative identity relating `(eqQuarticY α β lam gam).derivative.eval y` to the Jacobian
determinant at an equilibrium `(x, y)`. -/
theorem derivative_eqQuarticY_eval {α β lam gam x y : ℝ}
    (heq : IsEquilibrium α β lam gam (x, y)) :
    (eqQuarticY α β lam gam).derivative.eval y = -2 * β * (jacobian α β x y).det := by
  have heq' : IsEquilibrium β α lam (-gam) (y, x) := by
    rw [isEquilibrium_iff] at heq ⊢
    exact ⟨by linarith [heq.2], by linarith [heq.1]⟩
  rw [eqQuarticY_eq_eqQuarticX, derivative_eqQuarticX_eval heq']
  simp only [jacobian_det]
  ring

private lemma eq_roots_eqQuarticX_of_ne_zero {α : ℝ} (hα : α ≠ 0) (β lam gam : ℝ) :
    {p : ℝ × ℝ | IsEquilibrium α β lam gam p} =
      (fun x : ℝ ↦ (x, (lam + gam - x ^ 2) / (2 * α))) ''
        (eqQuarticX α β lam gam).roots.toFinset := by
  have hne : eqQuarticX α β lam gam ≠ 0 := (monic_eqQuarticX α β lam gam).ne_zero
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset,
    mem_roots hne, IsRoot.def, isEquilibrium_iff_eqQuarticX hα β lam gam p]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨p.1, hx, Prod.ext rfl hy.symm⟩, fun ⟨_, hx, hp⟩ ↦ hp ▸ ⟨hx, rfl⟩⟩

private lemma eq_roots_eqQuarticY_of_ne_zero (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (lam gam : ℝ) :
    {p : ℝ × ℝ | IsEquilibrium α β lam gam p} =
      (fun y : ℝ ↦ ((lam - gam - y ^ 2) / (2 * β), y)) ''
        (eqQuarticY α β lam gam).roots.toFinset := by
  have hne : eqQuarticY α β lam gam ≠ 0 := (monic_eqQuarticY α β lam gam).ne_zero
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset,
    mem_roots hne, IsRoot.def, isEquilibrium_iff_eqQuarticY α hβ lam gam p]
  exact ⟨fun ⟨hy, hx⟩ ↦ ⟨p.2, hy, Prod.ext hx.symm rfl⟩, fun ⟨_, hy, hp⟩ ↦ hp ▸ ⟨hy, rfl⟩⟩

private lemma eq_prod_of_zero_zero (lam gam : ℝ) :
    {p : ℝ × ℝ | IsEquilibrium 0 0 lam gam p} =
      {x : ℝ | x ^ 2 = lam + gam} ×ˢ {y : ℝ | y ^ 2 = lam - gam} := by
  ext p; exact isEquilibrium_iff_of_zero_zero lam gam p

private lemma sq_eq_set_finite_ncard_le (c : ℝ) :
    {x : ℝ | x ^ 2 = c}.Finite ∧ {x : ℝ | x ^ 2 = c}.ncard ≤ 2 := by
  have hsub : {x : ℝ | x ^ 2 = c} ⊆ ({Real.sqrt c, -Real.sqrt c} : Finset ℝ) := fun x hx ↦ by
    have : x = Real.sqrt c ∨ x = -Real.sqrt c :=
      (abs_eq (Real.sqrt_nonneg c)).mp (by rw [← Real.sqrt_sq_eq_abs, hx])
    rcases this with rfl | rfl <;> simp
  exact ⟨(Finset.finite_toSet _).subset hsub,
    (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
      ((Set.ncard_coe_finset _).le.trans Finset.card_le_two)⟩

/-- For all parameters `(α, β, lam, gam)`, the equilibrium set of `vectorField α β lam gam` is
finite. -/
theorem finite_isEquilibrium (α β lam gam : ℝ) :
    {p : ℝ × ℝ | IsEquilibrium α β lam gam p}.Finite := by
  by_cases hα : α ≠ 0
  · rw [eq_roots_eqQuarticX_of_ne_zero hα]; exact (Finset.finite_toSet _).image _
  · push Not at hα
    by_cases hβ : β ≠ 0
    · rw [eq_roots_eqQuarticY_of_ne_zero α hβ]; exact (Finset.finite_toSet _).image _
    · push Not at hβ; subst hα; subst hβ; rw [eq_prod_of_zero_zero]
      exact (sq_eq_set_finite_ncard_le _).1.prod (sq_eq_set_finite_ncard_le _).1

/-- For all parameters `(α, β, lam, gam)`, `vectorField α β lam gam` has at most `4` equilibria. -/
theorem ncard_isEquilibrium_le_four (α β lam gam : ℝ) :
    {p : ℝ × ℝ | IsEquilibrium α β lam gam p}.ncard ≤ 4 := by
  by_cases hα : α ≠ 0
  · rw [eq_roots_eqQuarticX_of_ne_zero hα]
    refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' (eqQuarticX α β lam gam)).trans_eq (natDegree_eqQuarticX ..))
  · push Not at hα
    by_cases hβ : β ≠ 0
    · rw [eq_roots_eqQuarticY_of_ne_zero α hβ]
      refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' (eqQuarticY α β lam gam)).trans_eq (natDegree_eqQuarticY ..))
    · push Not at hβ; subst hα; subst hβ
      rw [eq_prod_of_zero_zero, Set.ncard_prod]
      exact Nat.mul_le_mul (sq_eq_set_finite_ncard_le _).2 (sq_eq_set_finite_ncard_le _).2

private lemma even_card_roots_toFinset_of_monic_simple {P : Polynomial ℝ}
    (hmon : P.Monic) (hdeg : Even P.natDegree)
    (hsimple : ∀ x : ℝ, P.IsRoot x → P.derivative.eval x ≠ 0) :
    Even P.roots.toFinset.card := by
  have hnodup : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x; rw [Polynomial.count_roots]
    by_contra hgt; push Not at hgt
    have h1 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hmon.ne_zero).mp hgt
    exact hsimple x h1.1 h1.2
  rw [Multiset.toFinset_card_of_nodup hnodup]
  obtain ⟨q, hprod, hsum, hqroots⟩ := P.exists_prod_multiset_X_sub_C_mul
  have hmul_mon : ((P.roots.map fun a ↦ X - C a).prod * q).Monic := by rw [hprod]; exact hmon
  have hqmon : q.Monic := (monic_multisetProd_X_sub_C P.roots).of_mul_monic_left hmul_mon
  have hqno : ∀ y : ℝ, ¬ q.IsRoot y := fun y hy ↦ by
    have hmem : y ∈ q.roots := (mem_roots hqmon.ne_zero).mpr hy
    simp [hqroots] at hmem
  have hqlc : 0 ≤ q.leadingCoeff := by rw [hqmon.leadingCoeff]; exact zero_le_one
  have hpos := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    (P := q) (x := 0) (fun y hy ↦ (hqno y hy).elim) hqlc
  have hneg := Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
    (P := q) (x := 0) (fun y hy ↦ (hqno y hy).elim) hqlc
  have hpow : 0 < (Int.negOnePow q.natDegree : ℝ) := pos_of_mul_pos_left hneg hpos.le
  have hqeven : Even q.natDegree := by
    rcases q.natDegree.even_or_odd with he | ho
    · exact he
    · rw [Int.negOnePow_odd _ (by simpa using ho)] at hpow; norm_num at hpow
  rw [← hsum] at hdeg
  exact (Nat.even_add.mp hdeg).mpr hqeven

/-- When every equilibrium of `vectorField α β lam gam` is non-degenerate (`det J ≠ 0`), the total
number of equilibria is even. -/
theorem even_ncard_isEquilibrium_of_det_ne_zero {α β lam gam : ℝ}
    (hdet : ∀ p : ℝ × ℝ, IsEquilibrium α β lam gam p → (jacobian α β p.1 p.2).det ≠ 0) :
    Even {p : ℝ × ℝ | IsEquilibrium α β lam gam p}.ncard := by
  by_cases hα : α ≠ 0
  · rw [eq_roots_eqQuarticX_of_ne_zero hα]
    have hinj : Function.Injective (fun x : ℝ ↦ (x, (lam + gam - x ^ 2) / (2 * α))) :=
      fun _ _ h ↦ congrArg Prod.fst h
    rw [hinj.injOn.ncard_image, Set.ncard_coe_finset]
    refine even_card_roots_toFinset_of_monic_simple (monic_eqQuarticX α β lam gam)
      (by rw [natDegree_eqQuarticX]; exact ⟨2, rfl⟩) fun x hx ↦ ?_
    have heq : IsEquilibrium α β lam gam (x, (lam + gam - x ^ 2) / (2 * α)) :=
      (isEquilibrium_iff_eqQuarticX hα β lam gam _).mpr ⟨hx, rfl⟩
    have hdetx := hdet (x, (lam + gam - x ^ 2) / (2 * α)) heq
    dsimp only at hdetx
    rw [derivative_eqQuarticX_eval heq]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hα) hdetx
  · push Not at hα
    by_cases hβ : β ≠ 0
    · rw [eq_roots_eqQuarticY_of_ne_zero α hβ]
      have hinj : Function.Injective (fun y : ℝ ↦ ((lam - gam - y ^ 2) / (2 * β), y)) :=
        fun _ _ h ↦ congrArg Prod.snd h
      rw [hinj.injOn.ncard_image, Set.ncard_coe_finset]
      refine even_card_roots_toFinset_of_monic_simple (monic_eqQuarticY α β lam gam)
        (by rw [natDegree_eqQuarticY]; exact ⟨2, rfl⟩) fun y hy ↦ ?_
      have heq : IsEquilibrium α β lam gam ((lam - gam - y ^ 2) / (2 * β), y) :=
        (isEquilibrium_iff_eqQuarticY α hβ lam gam _).mpr ⟨hy, rfl⟩
      have hdety := hdet ((lam - gam - y ^ 2) / (2 * β), y) heq
      dsimp only at hdety
      rw [derivative_eqQuarticY_eval heq]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hβ) hdety
    · push Not at hβ; subst hα; subst hβ
      rw [eq_prod_of_zero_zero, Set.ncard_prod]
      by_cases hne : ({x : ℝ | x ^ 2 = lam + gam} ×ˢ {y : ℝ | y ^ 2 = lam - gam}).Nonempty
      · obtain ⟨⟨x₀, y₀⟩, hx₀, hy₀⟩ := hne
        have heq0 : IsEquilibrium 0 0 lam gam (x₀, y₀) :=
          (isEquilibrium_iff_of_zero_zero lam gam (x₀, y₀)).mpr ⟨hx₀, hy₀⟩
        have hdet0 := hdet (x₀, y₀) heq0
        rw [jacobian_det] at hdet0
        have hx₀_ne : x₀ ≠ 0 := fun h ↦ hdet0 (by simp [h])
        have ha_pos : 0 < lam + gam := by rw [← hx₀]; exact sq_pos_of_ne_zero hx₀_ne
        have hxa : {x : ℝ | x ^ 2 = lam + gam} = ({Real.sqrt (lam + gam),
            -Real.sqrt (lam + gam)} : Finset ℝ) := by
          ext x
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx; exact (abs_eq (Real.sqrt_nonneg _)).mp (by rw [← Real.sqrt_sq_eq_abs, hx])
          · rintro (rfl | rfl)
            · exact Real.sq_sqrt ha_pos.le
            · rw [neg_sq]; exact Real.sq_sqrt ha_pos.le
        have hxcard : {x : ℝ | x ^ 2 = lam + gam}.ncard = 2 := by
          rw [hxa, Set.ncard_coe_finset, Finset.card_pair]
          have hs : 0 < Real.sqrt (lam + gam) := Real.sqrt_pos.mpr ha_pos
          linarith
        rw [hxcard]; exact even_two.mul_right _
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [← Set.ncard_prod, hne, Set.ncard_empty]
        exact Even.zero

/-- Under `det J ≠ 0` at every equilibrium, the equilibrium cardinality lies in `{0, 2, 4}`. -/
theorem ncard_isEquilibrium_mem_of_det_ne_zero {α β lam gam : ℝ}
    (hdet : ∀ p : ℝ × ℝ, IsEquilibrium α β lam gam p → (jacobian α β p.1 p.2).det ≠ 0) :
    {p : ℝ × ℝ | IsEquilibrium α β lam gam p}.ncard ∈ ({0, 2, 4} : Set ℕ) := by
  have hle := ncard_isEquilibrium_le_four α β lam gam
  rcases even_ncard_isEquilibrium_of_det_ne_zero hdet with ⟨k, hk⟩
  rw [hk] at hle ⊢
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end QuarticReduction

/-! ### 2. Hurwitz Stability, Saddle Instability, and Intended-Domain Witnesses -/

section IntendedDomainWitnesses

/-- **Hurwitz asymptotic stability**: any equilibrium `p₀` of `vectorField α β lam gam` with
`(jacobian α β p₀.1 p₀.2).trace < 0` and `0 < (jacobian α β p₀.1 p₀.2).det` is locally
asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_of_hurwitz {α β lam gam : ℝ} {p₀ : ℝ × ℝ}
    (heq : IsEquilibrium α β lam gam p₀)
    (htr : (jacobian α β p₀.1 p₀.2).trace < 0)
    (hdet : 0 < (jacobian α β p₀.1 p₀.2).det) :
    ODE.IsLocallyAsymptoticallyStable (vectorField α β lam gam) p₀ :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    ((isEquilibrium_def α β lam gam p₀).mp heq)
    (hasFDerivAt_vectorField α β lam gam p₀) htr hdet

/-- **Hyperbolic saddle instability**: any equilibrium `p₀` of `vectorField α β lam gam` with
`(jacobian α β p₀.1 p₀.2).det < 0` is Lyapunov unstable. -/
theorem not_isLyapunovStable_of_det_neg {α β lam gam : ℝ} {p₀ : ℝ × ℝ}
    (heq : IsEquilibrium α β lam gam p₀)
    (hdet : (jacobian α β p₀.1 p₀.2).det < 0) :
    ¬ ODE.IsLyapunovStable (vectorField α β lam gam) p₀ :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    ((isEquilibrium_def α β lam gam p₀).mp heq)
    ((contDiff_vectorField α β lam gam).of_le le_top).contDiffAt
    (hasFDerivAt_vectorField α β lam gam p₀) hdet

private lemma exists_root_Ioo_of_pos_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hfa : 0 < f a) (hfb : f b < 0) :
    ∃ x ∈ Ioo a b, f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab.le hcont ⟨hfb.le, hfa.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 (fun h ↦ by rw [← h] at hfx; linarith),
    lt_of_le_of_ne hx.2 (fun h ↦ by rw [h] at hfx; linarith)⟩, hfx⟩

private lemma exists_root_Ioo_of_neg_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hfa : f a < 0) (hfb : 0 < f b) :
    ∃ x ∈ Ioo a b, f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hcont ⟨hfa.le, hfb.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 (fun h ↦ by rw [← h] at hfx; linarith),
    lt_of_le_of_ne hx.2 (fun h ↦ by rw [h] at hfx; linarith)⟩, hfx⟩

private lemma ybNeg {α L l u x : ℝ} (hα : 0 < α) (hu : u ≤ 0) (hx : x ∈ Ioo l u) :
    (L - l ^ 2) / (2 * α) < (L - x ^ 2) / (2 * α) ∧
      (L - x ^ 2) / (2 * α) < (L - u ^ 2) / (2 * α) := by
  have h2α : 0 < 2 * α := by positivity
  have hsq1 : x ^ 2 < l ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq2 : u ^ 2 < x ^ 2 := by nlinarith [hx.1, hx.2]
  exact ⟨div_lt_div_of_pos_right (by linarith) h2α, div_lt_div_of_pos_right (by linarith) h2α⟩

private lemma ybPos {α L l u x : ℝ} (hα : 0 < α) (hl : 0 ≤ l) (hx : x ∈ Ioo l u) :
    (L - u ^ 2) / (2 * α) < (L - x ^ 2) / (2 * α) ∧
      (L - x ^ 2) / (2 * α) < (L - l ^ 2) / (2 * α) := by
  have h2α : 0 < 2 * α := by positivity
  have hsq1 : x ^ 2 < u ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq2 : l ^ 2 < x ^ 2 := by nlinarith [hx.1, hx.2]
  exact ⟨div_lt_div_of_pos_right (by linarith) h2α, div_lt_div_of_pos_right (by linarith) h2α⟩

private lemma box10_int_Ioo {x y l u yl yu : ℝ} (hx : x ∈ Ioo l u)
    (hy1 : yl < y) (hy2 : y < yu) (hb : -10 ≤ l ∧ u ≤ 10 ∧ -10 ≤ yl ∧ yu ≤ 10) :
    (x, y) ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 :=
  ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩

private lemma four_roots_eqQuarticX {α β lam gam l₁ u₁ l₂ u₂ l₃ u₃ l₄ u₄ : ℝ}
    (hα : α ≠ 0)
    (hl₁ : l₁ < u₁) (hu₁₂ : u₁ ≤ l₂) (hl₂ : l₂ < u₂) (hu₂₃ : u₂ ≤ l₃)
    (hl₃ : l₃ < u₃) (hu₃₄ : u₃ ≤ l₄) (hl₄ : l₄ < u₄)
    (hp₁ : 0 < (eqQuarticX α β lam gam).eval l₁)
    (hn₁ : (eqQuarticX α β lam gam).eval u₁ < 0)
    (hn₂ : (eqQuarticX α β lam gam).eval l₂ < 0)
    (hp₂ : 0 < (eqQuarticX α β lam gam).eval u₂)
    (hp₃ : 0 < (eqQuarticX α β lam gam).eval l₃)
    (hn₃ : (eqQuarticX α β lam gam).eval u₃ < 0)
    (hn₄ : (eqQuarticX α β lam gam).eval l₄ < 0)
    (hp₄ : 0 < (eqQuarticX α β lam gam).eval u₄) :
    ∃ x₁ ∈ Ioo l₁ u₁, ∃ x₂ ∈ Ioo l₂ u₂, ∃ x₃ ∈ Ioo l₃ u₃, ∃ x₄ ∈ Ioo l₄ u₄,
      let f : ℝ → ℝ × ℝ := fun x ↦ (x, (lam + gam - x ^ 2) / (2 * α))
      IsEquilibrium α β lam gam (f x₁) ∧ IsEquilibrium α β lam gam (f x₂) ∧
      IsEquilibrium α β lam gam (f x₃) ∧ IsEquilibrium α β lam gam (f x₄) ∧
      {p : ℝ × ℝ | IsEquilibrium α β lam gam p} = {f x₁, f x₂, f x₃, f x₄} ∧
      {p : ℝ × ℝ | IsEquilibrium α β lam gam p}.ncard = 4 := by
  let P := eqQuarticX α β lam gam
  obtain ⟨x₁, hx₁, hfx₁⟩ := exists_root_Ioo_of_pos_neg hl₁ P.continuous.continuousOn hp₁ hn₁
  obtain ⟨x₂, hx₂, hfx₂⟩ := exists_root_Ioo_of_neg_pos hl₂ P.continuous.continuousOn hn₂ hp₂
  obtain ⟨x₃, hx₃, hfx₃⟩ := exists_root_Ioo_of_pos_neg hl₃ P.continuous.continuousOn hp₃ hn₃
  obtain ⟨x₄, hx₄, hfx₄⟩ := exists_root_Ioo_of_neg_pos hl₄ P.continuous.continuousOn hn₄ hp₄
  have h12 : x₁ < x₂ := hx₁.2.trans_le (hu₁₂.trans hx₂.1.le)
  have h23 : x₂ < x₃ := hx₂.2.trans_le (hu₂₃.trans hx₃.1.le)
  have h34 : x₃ < x₄ := hx₃.2.trans_le (hu₃₄.trans hx₄.1.le)
  let S : Finset ℝ := {x₁, x₂, x₃, x₄}
  have hsub : S ⊆ P.roots.toFinset := fun r hr ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Multiset.mem_toFinset, mem_roots (monic_eqQuarticX α β lam gam).ne_zero, IsRoot.def]
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  have hcardS : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h34.ne]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;> linarith
  have hcardP : P.roots.toFinset.card ≤ 4 := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' P).trans_eq (natDegree_eqQuarticX α β lam gam))
  have hroots_eq : P.roots.toFinset = S :=
    (Finset.eq_of_subset_of_card_le hsub (hcardP.trans_eq hcardS.symm)).symm
  let f : ℝ → ℝ × ℝ := fun x ↦ (x, (lam + gam - x ^ 2) / (2 * α))
  have hinj : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  refine ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, x₄, hx₄,
    (isEquilibrium_iff_eqQuarticX hα β lam gam (f x₁)).mpr ⟨hfx₁, rfl⟩,
    (isEquilibrium_iff_eqQuarticX hα β lam gam (f x₂)).mpr ⟨hfx₂, rfl⟩,
    (isEquilibrium_iff_eqQuarticX hα β lam gam (f x₃)).mpr ⟨hfx₃, rfl⟩,
    (isEquilibrium_iff_eqQuarticX hα β lam gam (f x₄)).mpr ⟨hfx₄, rfl⟩, ?_, ?_⟩
  · rw [eq_roots_eqQuarticX_of_ne_zero hα β lam gam, hroots_eq]; simp [S, Set.image_insert_eq]
  · rw [eq_roots_eqQuarticX_of_ne_zero hα β lam gam, hroots_eq, hinj.injOn.ncard_image,
      Set.ncard_coe_finset, hcardS]

/-- **Mutualistic zero-equilibria witness**: at `(α, β, lam, gam) = (31/10, 13/10, -20, 0)`,
`vectorField` has no equilibria. -/
theorem mutualistic_zero_equilibria_witness :
    IsExcitatory (31 / 10) (13 / 10) ∧
      (∀ p : ℝ × ℝ, ¬ IsEquilibrium (31 / 10) (13 / 10) (-20) 0 p) ∧
      {p : ℝ × ℝ | IsEquilibrium (31 / 10) (13 / 10) (-20) 0 p}.ncard = 0 := by
  have hno : ∀ p : ℝ × ℝ, ¬ IsEquilibrium (31 / 10) (13 / 10) (-20) 0 p := fun p hp ↦ by
    have hq := ((isEquilibrium_iff_eqQuarticX (by norm_num) (13 / 10) (-20) 0 p).mp hp).1
    rw [eqQuarticX_eval] at hq
    have hsos : (p.1 ^ 2 - (-20 + 0)) ^ 2 -
        4 * (31 / 10 : ℝ) ^ 2 * ((-20 - 0) - 2 * (13 / 10) * p.1) =
        p.1 ^ 4 + 40 * (p.1 + 12493 / 10000) ^ 2 + 2765924951 / 2500000 := by ring
    have hpos : 0 < p.1 ^ 4 + 40 * (p.1 + 12493 / 10000) ^ 2 + 2765924951 / 2500000 := by
      positivity
    linarith
  refine ⟨by rw [isExcitatory_iff]; norm_num, hno, ?_⟩
  rw [show {p : ℝ × ℝ | IsEquilibrium (31 / 10) (13 / 10) (-20) 0 p} = ∅ from
    Set.eq_empty_of_forall_notMem hno, Set.ncard_empty]

/-- **Mutualistic two-equilibria witness**: at `(α, β, lam, gam) = (31/10, 13/10, 0, 0)`,
`vectorField` has `2` equilibria, one sink (locally asymptotically stable) and one saddle
(`(0, 0)`, Lyapunov unstable), both inside `(-10, 10) × (-10, 10)`. -/
theorem mutualistic_two_equilibria_witness :
    IsExcitatory (31 / 10) (13 / 10) ∧
      {p : ℝ × ℝ | IsEquilibrium (31 / 10) (13 / 10) 0 0 p}.ncard = 2 ∧
      ∃ p₁ p₂ : ℝ × ℝ, p₁ ≠ p₂ ∧
        IsEquilibrium (31 / 10) (13 / 10) 0 0 p₁ ∧
        IsEquilibrium (31 / 10) (13 / 10) 0 0 p₂ ∧
        (jacobian (31 / 10) (13 / 10) p₁.1 p₁.2).trace < 0 ∧
        0 < (jacobian (31 / 10) (13 / 10) p₁.1 p₁.2).det ∧
        ODE.IsLocallyAsymptoticallyStable (vectorField (31 / 10) (13 / 10) 0 0) p₁ ∧
        (jacobian (31 / 10) (13 / 10) p₂.1 p₂.2).det < 0 ∧
        ¬ ODE.IsLyapunovStable (vectorField (31 / 10) (13 / 10) 0 0) p₂ ∧
        p₁ ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 ∧
        p₂ ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 3 + 12493 / 125
  have hg_mono : StrictMono g := (by decide : Odd 3).strictMono_pow.add_const _
  have hfac : ∀ x : ℝ, (eqQuarticX (31 / 10) (13 / 10) 0 0).eval x = x * g x := fun x ↦ by
    rw [eqQuarticX_eval]; dsimp [g]; ring
  obtain ⟨x₁, hx₁, hgx₁⟩ := exists_root_Ioo_of_neg_pos (by norm_num : (-5 : ℝ) < -4)
    (((continuous_pow 3).add continuous_const : Continuous g).continuousOn)
    (by dsimp [g]; norm_num) (by dsimp [g]; norm_num)
  change g x₁ = 0 at hgx₁
  let p₁ : ℝ × ℝ := (x₁, (0 + 0 - x₁ ^ 2) / (2 * (31 / 10)))
  let p₂ : ℝ × ℝ := (0, 0)
  have hp₁_eq : IsEquilibrium (31 / 10) (13 / 10) 0 0 p₁ :=
    (isEquilibrium_iff_eqQuarticX (by norm_num) _ _ _ _).mpr ⟨by rw [hfac, hgx₁, mul_zero], rfl⟩
  have hp₂_eq : IsEquilibrium (31 / 10) (13 / 10) 0 0 p₂ := by
    rw [isEquilibrium_iff]; norm_num [p₂]
  have hset : {p : ℝ × ℝ | IsEquilibrium (31 / 10) (13 / 10) 0 0 p} = {p₁, p₂} := by
    ext p
    rw [Set.mem_ofPred_eq,
      isEquilibrium_iff_eqQuarticX (α := 31 / 10) (by norm_num) (13 / 10) 0 0 p,
      hfac, mul_eq_zero]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
    constructor
    · rintro ⟨hx0 | hgx, hy⟩
      · right; exact ⟨hx0, by rw [hx0] at hy; norm_num at hy; exact hy⟩
      · left; have hx : p.1 = x₁ := hg_mono.injective (hgx.trans hgx₁.symm)
        exact ⟨hx, by rw [hx] at hy; exact hy⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · refine ⟨Or.inr (by rw [hx, hgx₁]), ?_⟩; dsimp [p₁] at hy; rw [hx]; exact hy
      · exact ⟨Or.inl hx, by rw [hx]; norm_num at hy ⊢; exact hy⟩
  have hne : p₁ ≠ p₂ := fun h ↦ by have : x₁ = 0 := congrArg Prod.fst h; linarith [hx₁.2]
  have hncard : {p : ℝ × ℝ | IsEquilibrium (31 / 10) (13 / 10) 0 0 p}.ncard = 2 := by
    rw [hset, Set.ncard_pair hne]
  obtain ⟨hy₁_lo, hy₁_hi⟩ := ybNeg (α := 31 / 10) (L := 0 + 0) (by norm_num) (by norm_num) hx₁
  have htr₁ : (jacobian (31 / 10) (13 / 10) p₁.1 p₁.2).trace < 0 := by
    rw [jacobian_trace]; dsimp [p₁] at hy₁_hi ⊢; linarith [hx₁.2]
  have hdet₁ : 0 < (jacobian (31 / 10) (13 / 10) p₁.1 p₁.2).det := by
    rw [jacobian_det]; dsimp [p₁] at hy₁_lo hy₁_hi ⊢; nlinarith [hx₁.1, hx₁.2]
  have hdet₂ : (jacobian (31 / 10) (13 / 10) p₂.1 p₂.2).det < 0 := by
    rw [jacobian_det]; norm_num [p₂]
  refine ⟨by rw [isExcitatory_iff]; norm_num, hncard, p₁, p₂, hne, hp₁_eq, hp₂_eq, htr₁, hdet₁,
    isLocallyAsymptoticallyStable_of_hurwitz hp₁_eq htr₁ hdet₁, hdet₂,
    not_isLyapunovStable_of_det_neg hp₂_eq hdet₂,
    box10_int_Ioo hx₁ hy₁_lo hy₁_hi (by norm_num),
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩

/-- **Mutualistic four-equilibria witness**: at `(α, β, lam, gam) = (31/10, 13/10, 20, 5)`,
`vectorField` has `4` distinct equilibria in `(-10, 10) × (-10, 10)`: one sink, two saddles, and
one source. -/
theorem mutualistic_four_equilibria_witness :
    IsExcitatory (31 / 10) (13 / 10) ∧
      {p : ℝ × ℝ | IsEquilibrium (31 / 10) (13 / 10) 20 5 p}.ncard = 4 ∧
      ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ,
        ({p₁, p₂, p₃, p₄} : Set (ℝ × ℝ)).ncard = 4 ∧
        IsEquilibrium (31 / 10) (13 / 10) 20 5 p₁ ∧
        IsEquilibrium (31 / 10) (13 / 10) 20 5 p₂ ∧
        IsEquilibrium (31 / 10) (13 / 10) 20 5 p₃ ∧
        IsEquilibrium (31 / 10) (13 / 10) 20 5 p₄ ∧
        ((jacobian (31 / 10) (13 / 10) p₁.1 p₁.2).trace < 0 ∧
          0 < (jacobian (31 / 10) (13 / 10) p₁.1 p₁.2).det ∧
          ODE.IsLocallyAsymptoticallyStable (vectorField (31 / 10) (13 / 10) 20 5) p₁) ∧
        ((jacobian (31 / 10) (13 / 10) p₂.1 p₂.2).det < 0 ∧
          ¬ ODE.IsLyapunovStable (vectorField (31 / 10) (13 / 10) 20 5) p₂) ∧
        (0 < (jacobian (31 / 10) (13 / 10) p₃.1 p₃.2).trace ∧
          0 < (jacobian (31 / 10) (13 / 10) p₃.1 p₃.2).det) ∧
        ((jacobian (31 / 10) (13 / 10) p₄.1 p₄.2).det < 0 ∧
          ¬ ODE.IsLyapunovStable (vectorField (31 / 10) (13 / 10) 20 5) p₄) ∧
        p₁ ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 ∧
        p₂ ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 ∧
        p₃ ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 ∧
        p₄ ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 := by
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, x₄, hx₄, heq₁, heq₂, heq₃, heq₄, hset, hncard⟩ :=
    four_roots_eqQuarticX (α := 31 / 10) (β := 13 / 10) (lam := 20) (gam := 5)
      (l₁ := -9) (u₁ := -7) (l₂ := -1) (u₂ := 0) (l₃ := 2) (u₃ := 3) (l₄ := 5) (u₄ := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [eqQuarticX_eval]; norm_num) (by rw [eqQuarticX_eval]; norm_num)
      (by rw [eqQuarticX_eval]; norm_num) (by rw [eqQuarticX_eval]; norm_num)
      (by rw [eqQuarticX_eval]; norm_num) (by rw [eqQuarticX_eval]; norm_num)
      (by rw [eqQuarticX_eval]; norm_num) (by rw [eqQuarticX_eval]; norm_num)
  let p₁ : ℝ × ℝ := (x₁, (20 + 5 - x₁ ^ 2) / (2 * (31 / 10)))
  let p₂ : ℝ × ℝ := (x₂, (20 + 5 - x₂ ^ 2) / (2 * (31 / 10)))
  let p₃ : ℝ × ℝ := (x₃, (20 + 5 - x₃ ^ 2) / (2 * (31 / 10)))
  let p₄ : ℝ × ℝ := (x₄, (20 + 5 - x₄ ^ 2) / (2 * (31 / 10)))
  obtain ⟨hy₁_lo, hy₁_hi⟩ := ybNeg (α := 31 / 10) (L := 20 + 5) (by norm_num) (by norm_num) hx₁
  obtain ⟨hy₂_lo, hy₂_hi⟩ := ybNeg (α := 31 / 10) (L := 20 + 5) (by norm_num) (by norm_num) hx₂
  obtain ⟨hy₃_lo, hy₃_hi⟩ := ybPos (α := 31 / 10) (L := 20 + 5) (by norm_num) (by norm_num) hx₃
  obtain ⟨hy₄_lo, hy₄_hi⟩ := ybPos (α := 31 / 10) (L := 20 + 5) (by norm_num) (by norm_num) hx₄
  have htr₁ : (jacobian (31 / 10) (13 / 10) p₁.1 p₁.2).trace < 0 := by
    rw [jacobian_trace]; dsimp [p₁] at hy₁_hi ⊢; linarith [hx₁.2]
  have hdet₁ : 0 < (jacobian (31 / 10) (13 / 10) p₁.1 p₁.2).det := by
    rw [jacobian_det]; dsimp [p₁] at hy₁_hi ⊢; nlinarith [hx₁.1, hx₁.2]
  have hdet₂ : (jacobian (31 / 10) (13 / 10) p₂.1 p₂.2).det < 0 := by
    rw [jacobian_det]; dsimp [p₂] at hy₂_lo ⊢; nlinarith [hx₂.1, hx₂.2]
  have htr₃ : 0 < (jacobian (31 / 10) (13 / 10) p₃.1 p₃.2).trace := by
    rw [jacobian_trace]; dsimp [p₃] at hy₃_lo ⊢; linarith [hx₃.1]
  have hdet₃ : 0 < (jacobian (31 / 10) (13 / 10) p₃.1 p₃.2).det := by
    rw [jacobian_det]; dsimp [p₃] at hy₃_lo ⊢; nlinarith [hx₃.1, hx₃.2]
  have hdet₄ : (jacobian (31 / 10) (13 / 10) p₄.1 p₄.2).det < 0 := by
    rw [jacobian_det]; dsimp [p₄] at hy₄_hi ⊢; nlinarith [hx₄.1, hx₄.2]
  refine ⟨by rw [isExcitatory_iff]; norm_num, hncard, p₁, p₂, p₃, p₄, hset ▸ hncard,
    heq₁, heq₂, heq₃, heq₄,
    ⟨htr₁, hdet₁, isLocallyAsymptoticallyStable_of_hurwitz heq₁ htr₁ hdet₁⟩,
    ⟨hdet₂, not_isLyapunovStable_of_det_neg heq₂ hdet₂⟩, ⟨htr₃, hdet₃⟩,
    ⟨hdet₄, not_isLyapunovStable_of_det_neg heq₄ hdet₄⟩,
    box10_int_Ioo hx₁ hy₁_lo hy₁_hi (by norm_num), box10_int_Ioo hx₂ hy₂_lo hy₂_hi (by norm_num),
    box10_int_Ioo hx₃ hy₃_lo hy₃_hi (by norm_num), box10_int_Ioo hx₄ hy₄_lo hy₄_hi (by norm_num)⟩

/-- **Mixed zero-equilibria witness**: at `(α, β, lam, gam) = (31/10, -13/10, -20, 0)`,
`vectorField` has no equilibria. -/
theorem mixed_zero_equilibria_witness :
    IsMixed (31 / 10) (-13 / 10) ∧
      (∀ p : ℝ × ℝ, ¬ IsEquilibrium (31 / 10) (-13 / 10) (-20) 0 p) ∧
      {p : ℝ × ℝ | IsEquilibrium (31 / 10) (-13 / 10) (-20) 0 p}.ncard = 0 := by
  have hno : ∀ p : ℝ × ℝ, ¬ IsEquilibrium (31 / 10) (-13 / 10) (-20) 0 p := fun p hp ↦ by
    have hq := ((isEquilibrium_iff_eqQuarticX (by norm_num) (-13 / 10) (-20) 0 p).mp hp).1
    rw [eqQuarticX_eval] at hq
    have hsos : (p.1 ^ 2 - (-20 + 0)) ^ 2 -
        4 * (31 / 10 : ℝ) ^ 2 * ((-20 - 0) - 2 * (-13 / 10) * p.1) =
        p.1 ^ 4 + 40 * (p.1 - 12493 / 10000) ^ 2 + 2765924951 / 2500000 := by ring
    have hpos : 0 < p.1 ^ 4 + 40 * (p.1 - 12493 / 10000) ^ 2 + 2765924951 / 2500000 := by
      positivity
    linarith
  refine ⟨by rw [isMixed_iff]; norm_num, hno, ?_⟩
  rw [show {p : ℝ × ℝ | IsEquilibrium (31 / 10) (-13 / 10) (-20) 0 p} = ∅ from
    Set.eq_empty_of_forall_notMem hno, Set.ncard_empty]

/-- **Mixed two-unstable-equilibria witness**: at `(α, β, lam, gam) = (31/10, -13/10, -3, 0)`,
`vectorField` has `2` equilibria in `(-10, 10) × (-10, 10)`: an exact source `(7/5, -4/5)`
(`0 < trace ∧ 0 < det`) and a saddle (`det < 0`, Lyapunov unstable), with no sink. -/
theorem mixed_two_unstable_equilibria_witness :
    IsMixed (31 / 10) (-13 / 10) ∧
      {p : ℝ × ℝ | IsEquilibrium (31 / 10) (-13 / 10) (-3) 0 p}.ncard = 2 ∧
      (∀ p : ℝ × ℝ, IsEquilibrium (31 / 10) (-13 / 10) (-3) 0 p →
        ¬ ((jacobian (31 / 10) (-13 / 10) p.1 p.2).trace < 0 ∧
          0 < (jacobian (31 / 10) (-13 / 10) p.1 p.2).det)) ∧
      ∃ p₂ : ℝ × ℝ, p₂ ≠ (7 / 5, -4 / 5) ∧
        IsEquilibrium (31 / 10) (-13 / 10) (-3) 0 (7 / 5, -4 / 5) ∧
        IsEquilibrium (31 / 10) (-13 / 10) (-3) 0 p₂ ∧
        0 < (jacobian (31 / 10) (-13 / 10) (7 / 5) (-4 / 5)).trace ∧
        0 < (jacobian (31 / 10) (-13 / 10) (7 / 5) (-4 / 5)).det ∧
        (jacobian (31 / 10) (-13 / 10) p₂.1 p₂.2).det < 0 ∧
        ¬ ODE.IsLyapunovStable (vectorField (31 / 10) (-13 / 10) (-3) 0) p₂ ∧
        p₂ ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 := by
  let Q : ℝ → ℝ := fun x ↦ x ^ 3 + (7 / 5) * x ^ 2 + (199 / 25) * x - 444 / 5
  have hQ_deriv : ∀ x : ℝ, HasDerivAt Q (3 * x ^ 2 + (14 / 5) * x + 199 / 25) x := fun x ↦ by
    refine ((((hasDerivAt_pow 3 x).add ((hasDerivAt_pow 2 x).const_mul (7 / 5 : ℝ))).add
      ((hasDerivAt_id x).const_mul (199 / 25 : ℝ))).sub_const (444 / 5 : ℝ)).congr_deriv (by ring)
  have hQ_mono : StrictMono Q := strictMono_of_deriv_pos fun x ↦ by
    rw [(hQ_deriv x).deriv]
    have hsos : 3 * x ^ 2 + (14 / 5) * x + 199 / 25 = 3 * (x + 7 / 15) ^ 2 + 548 / 75 := by ring
    rw [hsos]; positivity
  have hfac : ∀ x : ℝ, (eqQuarticX (31 / 10) (-13 / 10) (-3) 0).eval x = (x - 7 / 5) * Q x :=
    fun x ↦ by rw [eqQuarticX_eval]; dsimp [Q]; ring
  obtain ⟨x₂, hx₂, hQx₂⟩ := exists_root_Ioo_of_neg_pos (by norm_num : (3 : ℝ) < 4)
    (fun x _ ↦ (hQ_deriv x).continuousAt.continuousWithinAt)
    (by dsimp [Q]; norm_num) (by dsimp [Q]; norm_num)
  let p₁ : ℝ × ℝ := (7 / 5, -4 / 5)
  let p₂ : ℝ × ℝ := (x₂, (-3 + 0 - x₂ ^ 2) / (2 * (31 / 10)))
  have hp₁_eq : IsEquilibrium (31 / 10) (-13 / 10) (-3) 0 p₁ := by
    rw [isEquilibrium_iff]; norm_num [p₁]
  have hp₂_eq : IsEquilibrium (31 / 10) (-13 / 10) (-3) 0 p₂ :=
    (isEquilibrium_iff_eqQuarticX (by norm_num) _ _ _ _).mpr ⟨by rw [hfac, hQx₂, mul_zero], rfl⟩
  have hset : {p : ℝ × ℝ | IsEquilibrium (31 / 10) (-13 / 10) (-3) 0 p} = {p₁, p₂} := by
    ext p
    rw [Set.mem_ofPred_eq,
      isEquilibrium_iff_eqQuarticX (α := 31 / 10) (by norm_num) (-13 / 10) (-3) 0 p,
      hfac, mul_eq_zero, sub_eq_zero]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
    constructor
    · rintro ⟨hx1 | hQx, hy⟩
      · left; exact ⟨hx1, by rw [hx1] at hy; dsimp [p₁]; linarith⟩
      · right; have hx : p.1 = x₂ := hQ_mono.injective (hQx.trans hQx₂.symm)
        exact ⟨hx, by rw [hx] at hy; exact hy⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨Or.inl hx, by rw [hx]; dsimp [p₁]; norm_num at hy ⊢; linarith⟩
      · refine ⟨Or.inr (by rw [hx, hQx₂]), ?_⟩; dsimp [p₂] at hy; rw [hx]; exact hy
  have hne : p₂ ≠ p₁ := fun h ↦ by have : x₂ = 7 / 5 := congrArg Prod.fst h; linarith [hx₂.1]
  have hncard : {p : ℝ × ℝ | IsEquilibrium (31 / 10) (-13 / 10) (-3) 0 p}.ncard = 2 := by
    rw [hset, Set.ncard_pair hne.symm]
  obtain ⟨hy₂_lo, hy₂_hi⟩ := ybPos (α := 31 / 10) (L := -3 + 0) (by norm_num) (by norm_num) hx₂
  have htr₁ : 0 < (jacobian (31 / 10) (-13 / 10) p₁.1 p₁.2).trace := by
    rw [jacobian_trace]; norm_num [p₁]
  have hdet₁ : 0 < (jacobian (31 / 10) (-13 / 10) p₁.1 p₁.2).det := by
    rw [jacobian_det]; norm_num [p₁]
  have hdet₂ : (jacobian (31 / 10) (-13 / 10) p₂.1 p₂.2).det < 0 := by
    rw [jacobian_det]; dsimp [p₂] at hy₂_hi ⊢; nlinarith [hx₂.1, hx₂.2]
  have hno_sink : ∀ p : ℝ × ℝ, IsEquilibrium (31 / 10) (-13 / 10) (-3) 0 p →
      ¬ ((jacobian (31 / 10) (-13 / 10) p.1 p.2).trace < 0 ∧
        0 < (jacobian (31 / 10) (-13 / 10) p.1 p.2).det) := fun p hp ⟨htr, hdet⟩ ↦ by
    have hmem : p ∈ ({p₁, p₂} : Set (ℝ × ℝ)) := hset ▸ hp
    rcases hmem with rfl | rfl <;> linarith
  refine ⟨by rw [isMixed_iff]; norm_num, hncard, hno_sink, p₂, hne, hp₁_eq, hp₂_eq, htr₁, hdet₁,
    hdet₂, not_isLyapunovStable_of_det_neg hp₂_eq hdet₂,
    box10_int_Ioo hx₂ hy₂_lo hy₂_hi (by norm_num)⟩

/-- **Mixed two-sinks witness**: at `(α, β, lam, gam) = (31/10, -13/10, 1267/100, 357/100)`,
`vectorField` has `4` distinct equilibria in `(-10, 10) × (-10, 10)`: two distinct locally
asymptotically stable sinks and two distinct Lyapunov-unstable saddles. -/
theorem mixed_two_sinks_equilibria_witness :
    IsMixed (31 / 10) (-13 / 10) ∧
      {p : ℝ × ℝ | IsEquilibrium (31 / 10) (-13 / 10) (1267 / 100) (357 / 100) p}.ncard = 4 ∧
      ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ,
        ({p₁, p₂, p₃, p₄} : Set (ℝ × ℝ)).ncard = 4 ∧
        IsEquilibrium (31 / 10) (-13 / 10) (1267 / 100) (357 / 100) p₁ ∧
        IsEquilibrium (31 / 10) (-13 / 10) (1267 / 100) (357 / 100) p₂ ∧
        IsEquilibrium (31 / 10) (-13 / 10) (1267 / 100) (357 / 100) p₃ ∧
        IsEquilibrium (31 / 10) (-13 / 10) (1267 / 100) (357 / 100) p₄ ∧
        ((jacobian (31 / 10) (-13 / 10) p₁.1 p₁.2).trace < 0 ∧
          0 < (jacobian (31 / 10) (-13 / 10) p₁.1 p₁.2).det ∧
          ODE.IsLocallyAsymptoticallyStable
            (vectorField (31 / 10) (-13 / 10) (1267 / 100) (357 / 100)) p₁) ∧
        ((jacobian (31 / 10) (-13 / 10) p₂.1 p₂.2).det < 0 ∧
          ¬ ODE.IsLyapunovStable
            (vectorField (31 / 10) (-13 / 10) (1267 / 100) (357 / 100)) p₂) ∧
        ((jacobian (31 / 10) (-13 / 10) p₃.1 p₃.2).trace < 0 ∧
          0 < (jacobian (31 / 10) (-13 / 10) p₃.1 p₃.2).det ∧
          ODE.IsLocallyAsymptoticallyStable
            (vectorField (31 / 10) (-13 / 10) (1267 / 100) (357 / 100)) p₃) ∧
        ((jacobian (31 / 10) (-13 / 10) p₄.1 p₄.2).det < 0 ∧
          ¬ ODE.IsLyapunovStable
            (vectorField (31 / 10) (-13 / 10) (1267 / 100) (357 / 100)) p₄) ∧
        p₁ ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 ∧
        p₂ ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 ∧
        p₃ ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 ∧
        p₄ ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 := by
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, x₄, hx₄, heq₁, heq₂, heq₃, heq₄, hset, hncard⟩ :=
    four_roots_eqQuarticX (α := 31 / 10) (β := -13 / 10) (lam := 1267 / 100) (gam := 357 / 100)
      (l₁ := -133 / 50) (u₁ := -263 / 100) (l₂ := -453 / 200) (u₂ := -451 / 200)
      (l₃ := -207 / 100) (u₃ := -103 / 50) (l₄ := 6) (u₄ := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [eqQuarticX_eval]; norm_num) (by rw [eqQuarticX_eval]; norm_num)
      (by rw [eqQuarticX_eval]; norm_num) (by rw [eqQuarticX_eval]; norm_num)
      (by rw [eqQuarticX_eval]; norm_num) (by rw [eqQuarticX_eval]; norm_num)
      (by rw [eqQuarticX_eval]; norm_num) (by rw [eqQuarticX_eval]; norm_num)
  let L : ℝ := 1267 / 100 + 357 / 100
  let p₁ : ℝ × ℝ := (x₁, (L - x₁ ^ 2) / (2 * (31 / 10)))
  let p₂ : ℝ × ℝ := (x₂, (L - x₂ ^ 2) / (2 * (31 / 10)))
  let p₃ : ℝ × ℝ := (x₃, (L - x₃ ^ 2) / (2 * (31 / 10)))
  let p₄ : ℝ × ℝ := (x₄, (L - x₄ ^ 2) / (2 * (31 / 10)))
  obtain ⟨hy₁_lo, hy₁_hi⟩ := ybNeg (α := 31 / 10) (L := L) (by norm_num) (by norm_num) hx₁
  obtain ⟨hy₂_lo, hy₂_hi⟩ := ybNeg (α := 31 / 10) (L := L) (by norm_num) (by norm_num) hx₂
  obtain ⟨hy₃_lo, hy₃_hi⟩ := ybNeg (α := 31 / 10) (L := L) (by norm_num) (by norm_num) hx₃
  obtain ⟨hy₄_lo, hy₄_hi⟩ := ybPos (α := 31 / 10) (L := L) (by norm_num) (by norm_num) hx₄
  have htr₁ : (jacobian (31 / 10) (-13 / 10) p₁.1 p₁.2).trace < 0 := by
    rw [jacobian_trace]; dsimp [p₁, L] at hy₁_hi ⊢; linarith [hx₁.2]
  have hdet₁ : 0 < (jacobian (31 / 10) (-13 / 10) p₁.1 p₁.2).det := by
    rw [jacobian_det]; dsimp [p₁, L] at hy₁_hi ⊢; nlinarith [hx₁.1, hx₁.2]
  have hdet₂ : (jacobian (31 / 10) (-13 / 10) p₂.1 p₂.2).det < 0 := by
    rw [jacobian_det]; dsimp [p₂, L] at hy₂_lo ⊢; nlinarith [hx₂.1, hx₂.2]
  have htr₃ : (jacobian (31 / 10) (-13 / 10) p₃.1 p₃.2).trace < 0 := by
    rw [jacobian_trace]; dsimp [p₃, L] at hy₃_hi ⊢; linarith [hx₃.2]
  have hdet₃ : 0 < (jacobian (31 / 10) (-13 / 10) p₃.1 p₃.2).det := by
    rw [jacobian_det]; dsimp [p₃, L] at hy₃_hi ⊢; nlinarith [hx₃.1, hx₃.2]
  have hdet₄ : (jacobian (31 / 10) (-13 / 10) p₄.1 p₄.2).det < 0 := by
    rw [jacobian_det]; dsimp [p₄, L] at hy₄_hi ⊢; nlinarith [hx₄.1, hx₄.2]
  refine ⟨by rw [isMixed_iff]; norm_num, hncard, p₁, p₂, p₃, p₄, hset ▸ hncard,
    heq₁, heq₂, heq₃, heq₄,
    ⟨htr₁, hdet₁, isLocallyAsymptoticallyStable_of_hurwitz heq₁ htr₁ hdet₁⟩,
    ⟨hdet₂, not_isLyapunovStable_of_det_neg heq₂ hdet₂⟩,
    ⟨htr₃, hdet₃, isLocallyAsymptoticallyStable_of_hurwitz heq₃ htr₃ hdet₃⟩,
    ⟨hdet₄, not_isLyapunovStable_of_det_neg heq₄ hdet₄⟩,
    box10_int_Ioo hx₁ hy₁_lo hy₁_hi (by norm_num), box10_int_Ioo hx₂ hy₂_lo hy₂_hi (by norm_num),
    box10_int_Ioo hx₃ hy₃_lo hy₃_hi (by norm_num), box10_int_Ioo hx₄ hy₄_lo hy₄_hi (by norm_num)⟩

end IntendedDomainWitnesses

end Papers.arxiv_2605_03557

end
