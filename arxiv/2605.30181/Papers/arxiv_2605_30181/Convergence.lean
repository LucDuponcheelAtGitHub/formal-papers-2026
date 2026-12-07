module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Thomas Wang, Chi-Kwong Li,
   Lek-Heng Lim, "Generalized matrix nearness problems II", arXiv:2605.30181,
   https://arxiv.org/abs/2605.30181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30181.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Convergence Analysis for Dykstra Alternating-Direction Iteration

This module formalizes Section 5.1 of Wang, Li, and Lim,
"Generalized matrix nearness problems II" (`arXiv:2605.30181`), establishing first-order
optimality conditions, proximal subgradient characterizations, sufficient descent, and global
sublinear convergence for the Dykstra alternating-direction iteration (`IsDykstraSequence`).

## Main declarations

* `Papers.arxiv_2605_30181.isNearnessMinimizer_of_mem_matSubdiff` and
  `Papers.arxiv_2605_30181.isNearnessMinimizer_iff_mem_matSubdiff`: first-order variational
  optimality condition for `min_{X ∈ S} f (A - B * X * C)` (Lemma 5.1).
* `Papers.arxiv_2605_30181.frobenius_sq_factorization`: squared Frobenius norm identity
  `‖a - c‖ ^ 2 - ‖b - c‖ ^ 2 = 2 * ((a - c)ᵀ * (a - b)).trace - ‖a - b‖ ^ 2`.
* `Papers.arxiv_2605_30181.smul_delta_succ_mem_matSubdiff`: subgradient membership
  `μ • Δ (k + 1) ∈ matSubdiff f (Y (k + 1))` from the proximal `Y`-update.
* `Papers.arxiv_2605_30181.dykstra_x_step_trace_nonneg`: variational inequality for the
  Frobenius nearness `X`-update (`(5.11)`).
* `Papers.arxiv_2605_30181.sufficient_descent`: Fejér-type sufficient descent inequality
  for a dual-scaled saddle point `(Ystar, Deltastar)` (Lemma 5.2).
* `Papers.arxiv_2605_30181.dykstra_sublinear_ratio`,
  `Papers.arxiv_2605_30181.dykstra_tendsto`,
  `Papers.arxiv_2605_30181.dykstra_x_tendsto_of_injective`, and
  `Papers.arxiv_2605_30181.dykstra_convergence`: global convergence of `(Y k, Δ k)` to an
  optimal primal-dual pair, sublinear ratio bound (`(5.12)`), and primal convergence
  `X k → Xinf` under full column/row rank (Theorem 5.3).

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.30181`), Section 5.1
(lines 824–952): Lemma 5.1, Lemma 5.2, and Theorem 5.3.
-/

public section

namespace Papers.arxiv_2605_30181

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Frobenius Inner-Product and Trace Identities -/

section ContinuityHelpers

private lemma continuous_of_convexOn_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun _ ↦
    hf.continuousOn_interior.continuousAt (by rw [interior_univ]; exact Filter.univ_mem)

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have h1 : Continuous (g i) := hg i (Finset.mem_insert_self i s)
    have h2 : Continuous (fun a ↦ ∑ j ∈ s, g j a) :=
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact h1.add h2

private lemma continuous_matrix_entry_fst {m n : Type*} (i : m) (j : n) :
    Continuous (fun P : Matrix m n ℝ × Matrix m n ℝ ↦ P.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)

private lemma continuous_matrix_entry_snd {m n : Type*} (i : m) (j : n) :
    Continuous (fun P : Matrix m n ℝ × Matrix m n ℝ ↦ P.2 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)

end ContinuityHelpers

section FrobeniusIdentities

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma frobenius_inner_eq_trace_transpose_mul (U V : Matrix m n ℝ) :
    inner ℝ U V = (Uᵀ * V).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma trace_transpose_mul_comm (U V : Matrix m n ℝ) :
    (Uᵀ * V).trace = (Vᵀ * U).trace := by
  rw [← frobenius_inner_eq_trace_transpose_mul, ← frobenius_inner_eq_trace_transpose_mul,
    real_inner_comm]

private lemma norm_sq_eq_trace_transpose_mul_self (U : Matrix m n ℝ) :
    ‖U‖ ^ 2 = (Uᵀ * U).trace := by
  rw [← frobenius_inner_eq_trace_transpose_mul, real_inner_self_eq_norm_sq]

/-- Squared Frobenius norm polarization identity (`(5.10)` with corrected
sign on `‖b - c‖ ^ 2`): `‖a - c‖ ^ 2 - ‖b - c‖ ^ 2 = 2 * ((a - c)ᵀ * (a - b)).trace - ‖a - b‖ ^ 2`.
-/
theorem frobenius_sq_factorization (a b c : Matrix m n ℝ) :
    ‖a - c‖ ^ 2 - ‖b - c‖ ^ 2 = 2 * ((a - c)ᵀ * (a - b)).trace - ‖a - b‖ ^ 2 := by
  rw [norm_sq_eq_trace_transpose_mul_self (a - c), norm_sq_eq_trace_transpose_mul_self (b - c),
    norm_sq_eq_trace_transpose_mul_self (a - b)]
  have hbc : b - c = (a - c) - (a - b) := by abel
  have h1 : ((b - c)ᵀ * (b - c)).trace =
      ((a - c)ᵀ * (a - c)).trace - 2 * ((a - c)ᵀ * (a - b)).trace + ((a - b)ᵀ * (a - b)).trace := by
    rw [hbc, Matrix.transpose_sub, Matrix.sub_mul,
      Matrix.mul_sub (a - c)ᵀ (a - c) (a - b),
      Matrix.mul_sub (a - b)ᵀ (a - c) (a - b),
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      trace_transpose_mul_comm (a - b) (a - c)]
    ring
  linarith

private lemma frobenius_norm_sq_add_smul (M D : Matrix m n ℝ) (t : ℝ) :
    ‖M + t • D‖ ^ 2 = ‖M‖ ^ 2 + 2 * t * (Mᵀ * D).trace + t ^ 2 * ‖D‖ ^ 2 := by
  rw [norm_sq_eq_trace_transpose_mul_self (M + t • D), norm_sq_eq_trace_transpose_mul_self M,
    norm_sq_eq_trace_transpose_mul_self D, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, trace_transpose_mul_comm D M]
  ring

private lemma continuous_trace_transpose_mul :
    Continuous (fun P : Matrix m n ℝ × Matrix m n ℝ ↦ (P.1ᵀ * P.2).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine continuous_finset_sum' fun i _ ↦ continuous_finset_sum' fun j _ ↦ ?_
  exact (continuous_matrix_entry_fst j i).mul (continuous_matrix_entry_snd j i)

/-- Monotonicity of the Frobenius subdifferential `matSubdiff` (`(5.9)`): if
`G₁ ∈ matSubdiff f Y₁` and `G₂ ∈ matSubdiff f Y₂`, then `0 ≤ ((G₁ - G₂)ᵀ * (Y₁ - Y₂)).trace`. -/
theorem matSubdiff_trace_sub_nonneg {f : Matrix m n ℝ → ℝ} {Y₁ Y₂ G₁ G₂ : Matrix m n ℝ}
    (h₁ : G₁ ∈ matSubdiff f Y₁) (h₂ : G₂ ∈ matSubdiff f Y₂) :
    0 ≤ ((G₁ - G₂)ᵀ * (Y₁ - Y₂)).trace := by
  have h12 := mem_matSubdiff_iff.mp h₁ Y₂
  have h21 := mem_matSubdiff_iff.mp h₂ Y₁
  have htr1 : (G₁ᵀ * (Y₂ - Y₁)).trace = -(G₁ᵀ * (Y₁ - Y₂)).trace := by
    have : Y₂ - Y₁ = -(Y₁ - Y₂) := by abel
    rw [this, Matrix.mul_neg, Matrix.trace_neg]
  have htr : ((G₁ - G₂)ᵀ * (Y₁ - Y₂)).trace =
      (G₁ᵀ * (Y₁ - Y₂)).trace - (G₂ᵀ * (Y₁ - Y₂)).trace := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [htr1] at h12
  linarith

end FrobeniusIdentities

/-! ### 2. First-Order Optimality Condition (Lemma 5.1) -/

section Optimality

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- Sufficiency direction of Lemma 5.1: if `Xstar ∈ S` admits a subgradient
`Gstar ∈ matSubdiff f (A - B * Xstar * C)` with `0 ≤ (Gstarᵀ * (B * (Xstar - X) * C)).trace` for
all `X ∈ S`, then `Xstar` is a global nearness minimizer on `S`. -/
theorem isNearnessMinimizer_of_mem_matSubdiff
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {Xstar : Matrix p q ℝ}
    (hXstar : Xstar ∈ S)
    (hsub : ∃ Gstar ∈ matSubdiff f (A - B * Xstar * C),
      ∀ X ∈ S, 0 ≤ (Gstarᵀ * (B * (Xstar - X) * C)).trace) :
    IsNearnessMinimizer f A B C S Xstar := by
  rw [isNearnessMinimizer_iff]
  refine ⟨hXstar, fun X hX ↦ ?_⟩
  obtain ⟨Gstar, hG, htr⟩ := hsub
  have hle := mem_matSubdiff_iff.mp hG (A - B * X * C)
  have hdiff : (A - B * X * C) - (A - B * Xstar * C) = B * (Xstar - X) * C := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hdiff] at hle
  linarith [htr X hX]

/-- Repaired Lemma 5.1: when `S` is convex and `f` is convex on `Set.univ`,
`Xstar` is a nearness minimizer on `S` if and only if `Xstar ∈ S` and there exists
`Gstar ∈ matSubdiff f (A - B * Xstar * C)` with `0 ≤ (Gstarᵀ * (B * (Xstar - X) * C)).trace`
for all `X ∈ S`. -/
theorem isNearnessMinimizer_iff_mem_matSubdiff
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {Xstar : Matrix p q ℝ}
    (hS : Convex ℝ S) (hf : ConvexOn ℝ Set.univ f) :
    IsNearnessMinimizer f A B C S Xstar ↔
      Xstar ∈ S ∧ ∃ Gstar ∈ matSubdiff f (A - B * Xstar * C),
        ∀ X ∈ S, 0 ≤ (Gstarᵀ * (B * (Xstar - X) * C)).trace := by
  classical
  refine ⟨fun hmin ↦ ?_, fun ⟨hXstar, hsub⟩ ↦ isNearnessMinimizer_of_mem_matSubdiff hXstar hsub⟩
  rw [isNearnessMinimizer_iff] at hmin
  obtain ⟨hXstar, hopt⟩ := hmin
  refine ⟨hXstar, ?_⟩
  set Ystar : Matrix m n ℝ := A - B * Xstar * C
  set Shat : Set (Matrix m n ℝ) := (fun X ↦ A - B * X * C) '' S
  have hYstar_mem : Ystar ∈ Shat := ⟨Xstar, hXstar, rfl⟩
  have hShat_conv : Convex ℝ Shat := by
    rintro _ ⟨X₁, hX₁, rfl⟩ _ ⟨X₂, hX₂, rfl⟩ a b ha hb hab
    refine ⟨a • X₁ + b • X₂, hS hX₁ hX₂ ha hb hab, ?_⟩
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    calc A - (a • (B * X₁ * C) + b • (B * X₂ * C))
        = (a + b) • A - (a • (B * X₁ * C) + b • (B * X₂ * C)) := by rw [hab, one_smul]
      _ = a • (A - B * X₁ * C) + b • (A - B * X₂ * C) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  have hf_cont : Continuous f := continuous_of_convexOn_univ hf
  let Epi : Set (Matrix m n ℝ × ℝ) := {p | f p.1 < p.2}
  let Sub : Set (Matrix m n ℝ × ℝ) := Shat ×ˢ {f Ystar}
  have hEpi_open : IsOpen Epi := isOpen_lt (hf_cont.comp continuous_fst) continuous_snd
  have hEpi_conv : Convex ℝ Epi := by
    rintro ⟨Z₁, t₁⟩ (h₁ : f Z₁ < t₁) ⟨Z₂, t₂⟩ (h₂ : f Z₂ < t₂) a b ha hb hab
    change f (a • Z₁ + b • Z₂) < a * t₁ + b * t₂
    have hconv := hf.2 (Set.mem_univ Z₁) (Set.mem_univ Z₂) ha hb hab
    simp only [smul_eq_mul] at hconv
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      subst hab
      linarith
    · have h1 : a * f Z₁ < a * t₁ := mul_lt_mul_of_pos_left h₁ ha'
      have h2 : b * f Z₂ ≤ b * t₂ := mul_le_mul_of_nonneg_left h₂.le hb
      linarith
  have hSub_conv : Convex ℝ Sub := hShat_conv.prod (convex_singleton (f Ystar))
  have hdisj : Disjoint (interior Epi) Sub := by
    rw [hEpi_open.interior_eq, Set.disjoint_left]
    rintro ⟨Z, t⟩ (ht : f Z < t) ⟨⟨X, hX, rfl⟩, rfl : t = f Ystar⟩
    exact not_lt_of_ge (hopt X hX) ht
  have hEpi_int : (interior Epi).Nonempty := by
    rw [hEpi_open.interior_eq]
    refine ⟨(Ystar, f Ystar + 1), ?_⟩
    change f Ystar < f Ystar + 1
    linarith
  have hSub_ne : Sub.Nonempty := ⟨(Ystar, f Ystar), hYstar_mem, rfl⟩
  obtain ⟨L, u, hL_ne, hL_epi, hL_sub⟩ :=
    geometric_hahn_banach_of_nonempty_interior hEpi_conv hSub_conv hdisj hEpi_int hSub_ne
  let L₁ : StrongDual ℝ (Matrix m n ℝ) :=
    L.comp (ContinuousLinearMap.inl ℝ (Matrix m n ℝ) ℝ)
  set c : ℝ := L (0, 1)
  have hL_split (Z : Matrix m n ℝ) (t : ℝ) : L (Z, t) = L₁ Z + c * t := by
    have hp : (Z, t) = (Z, 0) + t • ((0 : Matrix m n ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hp, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hc_nonpos : c ≤ 0 := by
    by_contra hc
    push Not at hc
    have h1 := hL_sub (Ystar, f Ystar) ⟨hYstar_mem, rfl⟩
    have h2 : L (Ystar, f Ystar + 1) ≤ u := by
      refine hL_epi (Ystar, f Ystar + 1) ?_
      change f Ystar < f Ystar + 1
      linarith
    rw [hL_split] at h1 h2
    linarith
  have hc_neg : c < 0 := by
    refine lt_of_le_of_ne hc_nonpos fun hc0 ↦ hL_ne ?_
    have hL1_zero : ∀ W : Matrix m n ℝ, L₁ W = 0 := by
      have hub (Z : Matrix m n ℝ) : L₁ Z ≤ L₁ Ystar := by
        have h1 : L (Z, f Z + 1) ≤ u := by
          refine hL_epi (Z, f Z + 1) ?_
          change f Z < f Z + 1
          linarith
        have h2 := hL_sub (Ystar, f Ystar) ⟨hYstar_mem, rfl⟩
        rw [hL_split, hc0, zero_mul, add_zero] at h1 h2
        linarith
      intro W
      have hpos := hub (Ystar + W)
      have hneg := hub (Ystar - W)
      rw [map_add] at hpos
      rw [map_sub] at hneg
      linarith
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨Z, t⟩
    simp [hL_split, hc0, hL1_zero Z]
  have hpos_neg_c : 0 < -c := neg_pos.mpr hc_neg
  have hYstar_ub : L₁ Ystar + c * f Ystar ≤ u := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hepi : L (Ystar, f Ystar + ε / (-c)) ≤ u := by
      refine hL_epi (Ystar, f Ystar + ε / (-c)) ?_
      change f Ystar < f Ystar + ε / (-c)
      have : 0 < ε / (-c) := div_pos hε hpos_neg_c
      linarith
    rw [hL_split] at hepi
    have hmul : c * (ε / (-c)) = -ε := by
      calc c * (ε / (-c)) = -((-c) * (ε / (-c))) := by ring
        _ = -ε := by rw [mul_div_cancel₀ _ hpos_neg_c.ne']
    linarith
  let M : Matrix m n ℝ := Matrix.of fun i j ↦ L₁ (Matrix.single i j (1 : ℝ))
  have hM_apply (Z : Matrix m n ℝ) : (Mᵀ * Z).trace = L₁ Z := by
    have hdecomp : Z = ∑ i : m, ∑ j : n, Z i j • Matrix.single i j (1 : ℝ) := by
      simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single Z
    conv_rhs => rw [hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  refine ⟨(-c)⁻¹ • M, ?_, fun X hX ↦ ?_⟩
  · rw [mem_matSubdiff_iff]
    intro Z
    have hZ_le : L₁ Z + c * f Z ≤ L₁ Ystar + c * f Ystar := by
      have hsub_le := hL_sub (Ystar, f Ystar) ⟨hYstar_mem, rfl⟩
      rw [hL_split] at hsub_le
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hepi_le : L (Z, f Z + ε / (-c)) ≤ u := by
        refine hL_epi (Z, f Z + ε / (-c)) ?_
        change f Z < f Z + ε / (-c)
        have : 0 < ε / (-c) := div_pos hε hpos_neg_c
        linarith
      rw [hL_split] at hepi_le
      have hmul : c * (ε / (-c)) = -ε := by
        calc c * (ε / (-c)) = -((-c) * (ε / (-c))) := by ring
          _ = -ε := by rw [mul_div_cancel₀ _ hpos_neg_c.ne']
      linarith
    have hlin : ((-c)⁻¹ • M)ᵀ * (Z - Ystar) = (-c)⁻¹ • (Mᵀ * (Z - Ystar)) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul]
    rw [hlin, Matrix.trace_smul, smul_eq_mul, hM_apply, map_sub]
    have hscaled : (-c) * (f Ystar + (-c)⁻¹ * (L₁ Z - L₁ Ystar)) ≤ (-c) * f Z := by
      calc (-c) * (f Ystar + (-c)⁻¹ * (L₁ Z - L₁ Ystar))
          = (-c) * f Ystar + ((-c) * (-c)⁻¹) * (L₁ Z - L₁ Ystar) := by ring
        _ = (-c) * f Ystar + (L₁ Z - L₁ Ystar) := by rw [mul_inv_cancel₀ hpos_neg_c.ne', one_mul]
        _ ≤ (-c) * f Z := by linarith
    exact le_of_mul_le_mul_left hscaled hpos_neg_c
  · have hmem : (A - B * X * C, f Ystar) ∈ Sub := ⟨⟨X, hX, rfl⟩, rfl⟩
    have hle := hL_sub (A - B * X * C, f Ystar) hmem
    rw [hL_split] at hle
    have hdiff : (A - B * X * C) - Ystar = B * (Xstar - X) * C := by
      dsimp [Ystar]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hlin : ((-c)⁻¹ • M)ᵀ * (B * (Xstar - X) * C) =
        (-c)⁻¹ • (Mᵀ * ((A - B * X * C) - Ystar)) := by
      rw [hdiff, Matrix.transpose_smul, Matrix.smul_mul]
    rw [hlin, Matrix.trace_smul, smul_eq_mul, hM_apply, map_sub]
    exact mul_nonneg (inv_nonneg.mpr hpos_neg_c.le) (by linarith)

end Optimality

/-! ### 3. Proximal and Nearness Step Variational Inequalities -/

section StepInequalities

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- Proximal optimality of the `Y`-update (`(5.3)` and `(5.4)`):
for every `k : ℕ`, `μ • Δ (k + 1) ∈ matSubdiff f (Y (k + 1))`. -/
theorem smul_delta_succ_mem_matSubdiff
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    (hf : ConvexOn ℝ Set.univ f)
    (hdyk : IsDykstraSequence f A B C S μ X Y Δ) (k : ℕ) :
    μ • Δ (k + 1) ∈ matSubdiff f (Y (k + 1)) := by
  rw [mem_matSubdiff_iff]
  intro Z
  have hmin := isMinOn_iff.mp (hdyk.2.1 k)
  have hD := hdyk.2.2 k
  set D : Matrix m n ℝ := Z - Y (k + 1)
  have hbase : Y (k + 1) - A + B * X (k + 1) * C - Δ k = -Δ (k + 1) := by
    rw [hD]
    abel
  have hlim : Tendsto
      (fun t : ℝ ↦ (f Z - f (Y (k + 1))) + (μ / 2) * t * ‖D‖ ^ 2 -
        μ * ((Δ (k + 1))ᵀ * D).trace)
      (𝓝[>] 0) (nhds ((f Z - f (Y (k + 1))) - μ * ((Δ (k + 1))ᵀ * D).trace)) := by
    have hcont : Continuous
        (fun t : ℝ ↦ (f Z - f (Y (k + 1))) + (μ / 2) * t * ‖D‖ ^ 2 -
          μ * ((Δ (k + 1))ᵀ * D).trace) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ (f Z - f (Y (k + 1))) + (μ / 2) * t * ‖D‖ ^ 2 - μ * ((Δ (k + 1))ᵀ * D).trace := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    set Yt : Matrix m n ℝ := (1 - t) • Y (k + 1) + t • Z
    have hYt_eq : Yt = Y (k + 1) + t • D := by
      dsimp [Yt, D]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hopt := hmin Yt (Set.mem_univ Yt)
    have hshift : Yt - A + B * X (k + 1) * C - Δ k = -Δ (k + 1) + t • D := by
      rw [hYt_eq]
      calc Y (k + 1) + t • D - A + B * X (k + 1) * C - Δ k
          = (Y (k + 1) - A + B * X (k + 1) * C - Δ k) + t • D := by abel
        _ = -Δ (k + 1) + t • D := by rw [hbase]
    rw [hbase, hshift, norm_neg, frobenius_norm_sq_add_smul, norm_neg, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.trace_neg] at hopt
    have hconv := hf.2 (Set.mem_univ (Y (k + 1))) (Set.mem_univ Z)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    change f Yt ≤ (1 - t) * f (Y (k + 1)) + t * f Z at hconv
    have hquad : 0 ≤ t * ((f Z - f (Y (k + 1))) + (μ / 2) * t * ‖D‖ ^ 2 -
        μ * ((Δ (k + 1))ᵀ * D).trace) := by
      nlinarith
    exact nonneg_of_mul_nonneg_right hquad ht.1
  have hnonneg : 0 ≤ (f Z - f (Y (k + 1))) - μ * ((Δ (k + 1))ᵀ * D).trace :=
    ge_of_tendsto hlim hev
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  linarith

/-- First-order variational inequality for the Frobenius nearness `X`-update
(`(5.11)`): when `S` is convex,
`0 ≤ ((Y k - Y (k + 1) - Δ (k + 1))ᵀ * (B * (X' - X (k + 1)) * C)).trace` for all `X' ∈ S`. -/
theorem dykstra_x_step_trace_nonneg
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    (hS : Convex ℝ S)
    (hdyk : IsDykstraSequence f A B C S μ X Y Δ)
    (k : ℕ) {X' : Matrix p q ℝ} (hX' : X' ∈ S) :
    0 ≤ ((Y k - Y (k + 1) - Δ (k + 1))ᵀ * (B * (X' - X (k + 1)) * C)).trace := by
  have hX_mem : X (k + 1) ∈ S := (hdyk.1 k).1
  have hmin := isMinOn_iff.mp (hdyk.1 k).2
  have hD := hdyk.2.2 k
  set M : Matrix m n ℝ := Y k - A + B * X (k + 1) * C - Δ k
  set D : Matrix m n ℝ := B * (X' - X (k + 1)) * C
  have hM_eq : M = Y k - Y (k + 1) - Δ (k + 1) := by
    dsimp [M]
    rw [hD]
    abel
  have hlim : Tendsto (fun t : ℝ ↦ 2 * (Mᵀ * D).trace + t * ‖D‖ ^ 2)
      (𝓝[>] 0) (nhds (2 * (Mᵀ * D).trace)) := by
    have hcont : Continuous (fun t : ℝ ↦ 2 * (Mᵀ * D).trace + t * ‖D‖ ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ 2 * (Mᵀ * D).trace + t * ‖D‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    set Xt : Matrix p q ℝ := (1 - t) • X (k + 1) + t • X'
    have hXt_mem : Xt ∈ S := hS hX_mem hX' (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hXt_eq : Xt = X (k + 1) + t • (X' - X (k + 1)) := by
      dsimp [Xt]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hopt := hmin Xt hXt_mem
    have hshift : Y k - A + B * Xt * C - Δ k = M + t • D := by
      rw [hXt_eq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, M, D]
      abel
    rw [hshift, frobenius_norm_sq_add_smul] at hopt
    have hquad : 0 ≤ t * (2 * (Mᵀ * D).trace + t * ‖D‖ ^ 2) := by nlinarith
    exact nonneg_of_mul_nonneg_right hquad ht.1
  have htwo : 0 ≤ 2 * (Mᵀ * D).trace := ge_of_tendsto hlim hev
  rw [← hM_eq]
  linarith

end StepInequalities

/-! ### 4. Sufficient Descent (Lemma 5.2) -/

section SufficientDescent

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- Repaired Lemma 5.2: for a dual-scaled saddle point
`(Ystar, Deltastar)` (`Ystar = A - B * Xstar * C`, `μ • Deltastar ∈ matSubdiff f Ystar`, and
`0 ≤ (Deltastarᵀ * (B * (Xstar - X') * C)).trace` for all `X' ∈ S`), every iterate `k` with
`μ • Δ k ∈ matSubdiff f (Y k)` satisfies sufficient descent:
`‖Y (k + 1) - Ystar‖ ^ 2 + ‖Δ (k + 1) - Deltastar‖ ^ 2 + ‖Y k - Y (k + 1)‖ ^ 2 +`
`‖Δ k - Δ (k + 1)‖ ^ 2 ≤ ‖Y k - Ystar‖ ^ 2 + ‖Δ k - Deltastar‖ ^ 2`. -/
theorem sufficient_descent
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    {Xstar : Matrix p q ℝ} {Ystar Deltastar : Matrix m n ℝ}
    (hS : Convex ℝ S) (hf : ConvexOn ℝ Set.univ f) (hμ : 0 < μ)
    (hdyk : IsDykstraSequence f A B C S μ X Y Δ)
    (hXstar : Xstar ∈ S) (hYstar : Ystar = A - B * Xstar * C)
    (hDeltastar : μ • Deltastar ∈ matSubdiff f Ystar)
    (hopt : ∀ X' ∈ S, 0 ≤ (Deltastarᵀ * (B * (Xstar - X') * C)).trace)
    {k : ℕ} (hΔk : μ • Δ k ∈ matSubdiff f (Y k)) :
    ‖Y (k + 1) - Ystar‖ ^ 2 + ‖Δ (k + 1) - Deltastar‖ ^ 2 +
      (‖Y k - Y (k + 1)‖ ^ 2 + ‖Δ k - Δ (k + 1)‖ ^ 2) ≤
    ‖Y k - Ystar‖ ^ 2 + ‖Δ k - Deltastar‖ ^ 2 := by
  have hΔk1 : μ • Δ (k + 1) ∈ matSubdiff f (Y (k + 1)) :=
    smul_delta_succ_mem_matSubdiff hf hdyk k
  have hmono_step : 0 ≤ ((Δ k - Δ (k + 1))ᵀ * (Y k - Y (k + 1))).trace := by
    have h1 := matSubdiff_trace_sub_nonneg hΔk hΔk1
    have hlin : ((μ • Δ k - μ • Δ (k + 1))ᵀ * (Y k - Y (k + 1))).trace =
        μ * ((Δ k - Δ (k + 1))ᵀ * (Y k - Y (k + 1))).trace := by
      rw [← smul_sub, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hlin] at h1
    exact nonneg_of_mul_nonneg_right h1 hμ
  have hmono_star : 0 ≤ ((Δ (k + 1) - Deltastar)ᵀ * (Y (k + 1) - Ystar)).trace := by
    have h1 := matSubdiff_trace_sub_nonneg hΔk1 hDeltastar
    have hlin : ((μ • Δ (k + 1) - μ • Deltastar)ᵀ * (Y (k + 1) - Ystar)).trace =
        μ * ((Δ (k + 1) - Deltastar)ᵀ * (Y (k + 1) - Ystar)).trace := by
      rw [← smul_sub, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hlin] at h1
    exact nonneg_of_mul_nonneg_right h1 hμ
  have hx_step := dykstra_x_step_trace_nonneg hS hdyk k hXstar
  have hx_star := hopt (X (k + 1)) (hdyk.1 k).1
  set D : Matrix m n ℝ := B * (Xstar - X (k + 1)) * C
  have hD_eq : D = (Y (k + 1) - Ystar) - (Δ k - Δ (k + 1)) := by
    have hD := hdyk.2.2 k
    dsimp [D]
    rw [hYstar, hD, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hsum_nonneg : 0 ≤ (((Y k - Y (k + 1)) - (Δ (k + 1) - Deltastar))ᵀ * D).trace := by
    have hlin : (((Y k - Y (k + 1)) - (Δ (k + 1) - Deltastar))ᵀ * D).trace =
        ((Y k - Y (k + 1) - Δ (k + 1))ᵀ * D).trace + (Deltastarᵀ * D).trace := by
      have heq : (Y k - Y (k + 1)) - (Δ (k + 1) - Deltastar) =
          (Y k - Y (k + 1) - Δ (k + 1)) + Deltastar := by abel
      rw [heq, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
    rw [hlin]
    linarith
  have hexpand (a₁ b₁ a₂ b₂ : Matrix m n ℝ) : ((a₁ - b₂)ᵀ * (b₁ - a₂)).trace =
      (a₁ᵀ * b₁).trace + (b₂ᵀ * a₂).trace - (a₂ᵀ * a₁).trace - (b₂ᵀ * b₁).trace := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, trace_transpose_mul_comm a₁ a₂]
    ring
  rw [hD_eq, hexpand] at hsum_nonneg
  set u₁ : Matrix m n ℝ := Y k - Y (k + 1)
  set v₁ : Matrix m n ℝ := Y (k + 1) - Ystar
  set u₂ : Matrix m n ℝ := Δ k - Δ (k + 1)
  set v₂ : Matrix m n ℝ := Δ (k + 1) - Deltastar
  have hcross : 0 ≤ (u₁ᵀ * v₁).trace + (v₂ᵀ * u₂).trace := by linarith
  have hpol1 := frobenius_sq_factorization (Y k) (Y (k + 1)) Ystar
  have hpol2 := frobenius_sq_factorization (Δ k) (Δ (k + 1)) Deltastar
  have htr1 : ((Y k - Ystar)ᵀ * u₁).trace = ‖u₁‖ ^ 2 + (u₁ᵀ * v₁).trace := by
    have hsplit : Y k - Ystar = u₁ + v₁ := by dsimp [u₁, v₁]; abel
    rw [hsplit, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add,
      ← norm_sq_eq_trace_transpose_mul_self, trace_transpose_mul_comm v₁ u₁]
  have htr2 : ((Δ k - Deltastar)ᵀ * u₂).trace = ‖u₂‖ ^ 2 + (v₂ᵀ * u₂).trace := by
    have hsplit : Δ k - Deltastar = u₂ + v₂ := by dsimp [u₂, v₂]; abel
    rw [hsplit, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add,
      ← norm_sq_eq_trace_transpose_mul_self]
  change ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) ≤
    ‖Y k - Ystar‖ ^ 2 + ‖Δ k - Deltastar‖ ^ 2
  linarith

/-- Sufficient descent for every step `k + 1` (`k ≥ 0`), where `μ • Δ (k + 1) ∈ matSubdiff f`
holds automatically by `smul_delta_succ_mem_matSubdiff`. -/
theorem sufficient_descent_succ
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    {Xstar : Matrix p q ℝ} {Ystar Deltastar : Matrix m n ℝ}
    (hS : Convex ℝ S) (hf : ConvexOn ℝ Set.univ f) (hμ : 0 < μ)
    (hdyk : IsDykstraSequence f A B C S μ X Y Δ)
    (hXstar : Xstar ∈ S) (hYstar : Ystar = A - B * Xstar * C)
    (hDeltastar : μ • Deltastar ∈ matSubdiff f Ystar)
    (hopt : ∀ X' ∈ S, 0 ≤ (Deltastarᵀ * (B * (Xstar - X') * C)).trace)
    (k : ℕ) :
    ‖Y (k + 2) - Ystar‖ ^ 2 + ‖Δ (k + 2) - Deltastar‖ ^ 2 +
      (‖Y (k + 1) - Y (k + 2)‖ ^ 2 + ‖Δ (k + 1) - Δ (k + 2)‖ ^ 2) ≤
    ‖Y (k + 1) - Ystar‖ ^ 2 + ‖Δ (k + 1) - Deltastar‖ ^ 2 :=
  sufficient_descent hS hf hμ hdyk hXstar hYstar hDeltastar hopt
    (smul_delta_succ_mem_matSubdiff hf hdyk k)

end SufficientDescent

/-! ### 5. Global and Sublinear Convergence (Theorem 5.3) -/

section Injectivity

variable {m n p q : Type*} [Finite n] [Fintype p] [Fintype q]

/-- Injectivity of two-sided matrix multiplication `X ↦ B * X * C` when `B` has full column rank
(`Function.Injective B.mulVec`) and `C` has full row rank (`Function.Injective Cᵀ.mulVec`). -/
theorem mul_left_mul_right_injective
    {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    (hB : Function.Injective B.mulVec) (hC : Function.Injective Cᵀ.mulVec) :
    Function.Injective (fun X : Matrix p q ℝ ↦ B * X * C) := by
  classical
  have : Fintype n := Fintype.ofFinite n
  have hlin : ∀ X : Matrix p q ℝ, B * X * C = 0 → X = 0 := by
    intro X hX
    have hXC : ∀ v : n → ℝ, X *ᵥ (C *ᵥ v) = 0 := by
      intro v
      apply hB
      have hmul : (B * X * C) *ᵥ v = B *ᵥ (X *ᵥ (C *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [← hmul, hX, Matrix.zero_mulVec, Matrix.mulVec_zero]
    have hXT : ∀ u : p → ℝ, Xᵀ *ᵥ u = 0 := by
      intro u
      apply hC
      rw [Matrix.mulVec_zero]
      ext j
      have hdot : dotProduct u (X *ᵥ (C *ᵥ Pi.single j 1)) =
          dotProduct (Cᵀ *ᵥ (Xᵀ *ᵥ u)) (Pi.single j 1) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hXC (Pi.single j 1), dotProduct_zero, dotProduct_single, mul_one] at hdot
      simpa using hdot.symm
    have hXT_zero : Xᵀ = 0 := by
      ext j u
      have hju := congr_fun (hXT (Pi.single u 1)) j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hju ⊢
      rw [Finset.sum_eq_single u] at hju
      · simpa using hju
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro hu
        exact absurd (Finset.mem_univ u) hu
    simpa using congr_arg Matrix.transpose hXT_zero
  intro X₁ X₂ hX
  dsimp only at hX
  rw [← sub_eq_zero]
  apply hlin
  rw [Matrix.mul_sub, Matrix.sub_mul, hX, sub_self]

end Injectivity

section Convergence

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

private lemma tendsto_matrix_zero_of_norm_sq_tendsto_zero {M : ℕ → Matrix m n ℝ}
    (h : Tendsto (fun k ↦ ‖M k‖ ^ 2) atTop (nhds 0)) :
    Tendsto M atTop (nhds 0) := by
  change Tendsto (fun k (i : m) (j : n) ↦ M k i j) atTop (nhds fun _ _ ↦ 0)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_zero_iff_norm_tendsto_zero (E := ℝ)]
  have hsq : Tendsto (fun k ↦ ‖M k i j‖ ^ 2) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_frobenius_norm (M k) i j) 2)
      h
  simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt

private lemma dykstra_residual_eq
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    (hdyk : IsDykstraSequence f A B C S μ X Y Δ) (k : ℕ) :
    A - B * X (k + 1) * C = Y (k + 1) + Δ (k + 1) - Δ k := by
  have hD := hdyk.2.2 k
  rw [hD]
  abel

private lemma dykstra_step_tendsto_zero
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    {Xstar : Matrix p q ℝ} {Ystar Deltastar : Matrix m n ℝ}
    (hS : Convex ℝ S) (hf : ConvexOn ℝ Set.univ f) (hμ : 0 < μ)
    (hdyk : IsDykstraSequence f A B C S μ X Y Δ)
    (hXstar : Xstar ∈ S) (hYstar : Ystar = A - B * Xstar * C)
    (hDeltastar : μ • Deltastar ∈ matSubdiff f Ystar)
    (hopt : ∀ X' ∈ S, 0 ≤ (Deltastarᵀ * (B * (Xstar - X') * C)).trace) :
    Tendsto (fun k ↦ Y (k + 1) - Y (k + 2)) atTop (nhds 0) ∧
      Tendsto (fun k ↦ Δ (k + 1) - Δ (k + 2)) atTop (nhds 0) ∧
      ∃ R : ℝ, ∀ k : ℕ, (Y (k + 1), Δ (k + 1)) ∈ Metric.closedBall (Ystar, Deltastar) R := by
  let distSq (k : ℕ) : ℝ := ‖Y (k + 1) - Ystar‖ ^ 2 + ‖Δ (k + 1) - Deltastar‖ ^ 2
  let stepSq (k : ℕ) : ℝ := ‖Y (k + 1) - Y (k + 2)‖ ^ 2 + ‖Δ (k + 1) - Δ (k + 2)‖ ^ 2
  have hdesc (k : ℕ) : distSq (k + 1) + stepSq k ≤ distSq k :=
    sufficient_descent_succ hS hf hμ hdyk hXstar hYstar hDeltastar hopt k
  have hdist_anti : Antitone distSq :=
    antitone_nat_of_succ_le fun k ↦ by
      have : 0 ≤ stepSq k := by dsimp [stepSq]; positivity
      linarith [hdesc k]
  have hdist_bdd : BddBelow (Set.range distSq) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; dsimp [distSq]; positivity⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto distSq atTop (nhds L) :=
    ⟨⨅ k, distSq k, tendsto_atTop_ciInf hdist_anti hdist_bdd⟩
  have hstep_tendsto : Tendsto stepSq atTop (nhds 0) := by
    have hdiff : Tendsto (fun k ↦ distSq k - distSq (k + 1)) atTop (nhds (L - L)) :=
      hL.sub ((tendsto_add_atTop_iff_nat 1).mpr hL)
    rw [sub_self] at hdiff
    exact squeeze_zero (fun k ↦ by dsimp [stepSq]; positivity) (fun k ↦ by linarith [hdesc k]) hdiff
  refine ⟨?_, ?_, Real.sqrt (distSq 0), fun k ↦ ?_⟩
  · exact tendsto_matrix_zero_of_norm_sq_tendsto_zero
      (squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ le_add_of_nonneg_right (sq_nonneg _)) hstep_tendsto)
  · exact tendsto_matrix_zero_of_norm_sq_tendsto_zero
      (squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ le_add_of_nonneg_left (sq_nonneg _)) hstep_tendsto)
  · rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    have hle : distSq k ≤ distSq 0 := hdist_anti (Nat.zero_le k)
    constructor
    · rw [dist_eq_norm]
      exact Real.le_sqrt_of_sq_le (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hle)
    · rw [dist_eq_norm]
      exact Real.le_sqrt_of_sq_le (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hle)

private lemma dykstra_cluster_point_optimality
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    (hS : Convex ℝ S) (hdyk : IsDykstraSequence f A B C S μ X Y Δ)
    {Xinf : Matrix p q ℝ} {Yinf Deltainf : Matrix m n ℝ} {φ : ℕ → ℕ}
    (hYinf_eq : (fun X' ↦ A - B * X' * C) Xinf = Yinf)
    (hY_sub1 : Tendsto (fun j ↦ Y (φ j + 1)) atTop (nhds Yinf))
    (hY_sub2 : Tendsto (fun j ↦ Y (φ j + 2)) atTop (nhds Yinf))
    (hΔ_sub2 : Tendsto (fun j ↦ Δ (φ j + 2)) atTop (nhds Deltainf))
    (hImg_sub : Tendsto (fun j ↦ A - B * X (φ j + 2) * C) atTop (nhds Yinf)) :
    ∀ X' ∈ S, 0 ≤ (Deltainfᵀ * (B * (Xinf - X') * C)).trace := by
  intro X' hX'
  have hleft : Tendsto (fun j ↦ Y (φ j + 1) - Y (φ j + 2) - Δ (φ j + 2))
      atTop (nhds (-Deltainf)) := by
    simpa using (hY_sub1.sub hY_sub2).sub hΔ_sub2
  have hright : Tendsto (fun j ↦ B * (X' - X (φ j + 2)) * C)
      atTop (nhds (B * (X' - Xinf) * C)) := by
    have heq : (fun j ↦ B * (X' - X (φ j + 2)) * C) =
        fun j ↦ (A - B * X (φ j + 2) * C) - (A - B * X' * C) := by
      refine funext fun j ↦ ?_
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hlim_eq : Yinf - (A - B * X' * C) = B * (X' - Xinf) * C := by
      dsimp only at hYinf_eq
      rw [← hYinf_eq, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [heq, ← hlim_eq]
    exact hImg_sub.sub (tendsto_const_nhds (x := A - B * X' * C))
  have hpair := hleft.prodMk_nhds hright
  have hprod := (continuous_trace_transpose_mul.tendsto (-Deltainf, B * (X' - Xinf) * C)).comp
    hpair
  simp only [Function.comp_def] at hprod
  have hsign : ((-Deltainf)ᵀ * (B * (X' - Xinf) * C)).trace =
      (Deltainfᵀ * (B * (Xinf - X') * C)).trace := by
    have : X' - Xinf = -(Xinf - X') := by abel
    rw [this, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_neg, neg_neg]
  rw [hsign] at hprod
  refine ge_of_tendsto' hprod fun j ↦ ?_
  have hstep := dykstra_x_step_trace_nonneg hS hdyk (φ j + 1) hX'
  rwa [Nat.add_assoc] at hstep

private lemma dykstra_cluster_point_is_saddle
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    (hS : Convex ℝ S) (hS_hat : IsClosed ((fun X' ↦ A - B * X' * C) '' S))
    (hf : ConvexOn ℝ Set.univ f) (hμ : 0 < μ)
    (hdyk : IsDykstraSequence f A B C S μ X Y Δ)
    (hY_step : Tendsto (fun k ↦ Y (k + 1) - Y (k + 2)) atTop (nhds 0))
    (hΔ_step : Tendsto (fun k ↦ Δ (k + 1) - Δ (k + 2)) atTop (nhds 0))
    {Yinf Deltainf : Matrix m n ℝ} {φ : ℕ → ℕ}
    (hφ_mono : StrictMono φ)
    (hφ_tendsto : Tendsto (fun j ↦ (Y (φ j + 1), Δ (φ j + 1))) atTop (nhds (Yinf, Deltainf))) :
    ∃ Xinf : Matrix p q ℝ,
      IsNearnessMinimizer f A B C S Xinf ∧
      Yinf = A - B * Xinf * C ∧
      μ • Deltainf ∈ matSubdiff f Yinf ∧
      ∀ X' ∈ S, 0 ≤ (Deltainfᵀ * (B * (Xinf - X') * C)).trace := by
  have hY_sub1 : Tendsto (fun j ↦ Y (φ j + 1)) atTop (nhds Yinf) :=
    (continuous_fst.tendsto (Yinf, Deltainf)).comp hφ_tendsto
  have hΔ_sub1 : Tendsto (fun j ↦ Δ (φ j + 1)) atTop (nhds Deltainf) :=
    (continuous_snd.tendsto (Yinf, Deltainf)).comp hφ_tendsto
  have hY_sub2 : Tendsto (fun j ↦ Y (φ j + 2)) atTop (nhds Yinf) := by
    have hsub := hY_sub1.sub (hY_step.comp hφ_mono.tendsto_atTop)
    simpa [sub_sub_self] using hsub
  have hΔ_sub2 : Tendsto (fun j ↦ Δ (φ j + 2)) atTop (nhds Deltainf) := by
    have hsub := hΔ_sub1.sub (hΔ_step.comp hφ_mono.tendsto_atTop)
    simpa [sub_sub_self] using hsub
  have hImg_sub : Tendsto (fun j ↦ A - B * X (φ j + 2) * C) atTop (nhds Yinf) := by
    have heq : (fun j ↦ A - B * X (φ j + 2) * C) =
        fun j ↦ Y (φ j + 2) + Δ (φ j + 2) - Δ (φ j + 1) := by
      refine funext fun j ↦ ?_
      have hres := dykstra_residual_eq hdyk (φ j + 1)
      rwa [Nat.add_assoc] at hres
    rw [heq]
    simpa using (hY_sub2.add hΔ_sub2).sub hΔ_sub1
  have hYinf_mem : Yinf ∈ (fun X' ↦ A - B * X' * C) '' S :=
    hS_hat.mem_of_tendsto hImg_sub
      (Eventually.of_forall fun j ↦ ⟨X (φ j + 2), (hdyk.1 (φ j + 1)).1, rfl⟩)
  obtain ⟨Xinf, hXinf_mem, hYinf_eq⟩ := hYinf_mem
  dsimp only at hYinf_eq
  have hf_cont : Continuous f := continuous_of_convexOn_univ hf
  have hDeltainf_sub : μ • Deltainf ∈ matSubdiff f Yinf := by
    rw [mem_matSubdiff_iff]
    intro Z
    have hlim : Tendsto
        (fun j ↦ f (Y (φ j + 1)) + ((μ • Δ (φ j + 1))ᵀ * (Z - Y (φ j + 1))).trace)
        atTop (nhds (f Yinf + ((μ • Deltainf)ᵀ * (Z - Yinf)).trace)) := by
      have hleft : Tendsto (fun j ↦ μ • Δ (φ j + 1)) atTop (nhds (μ • Deltainf)) :=
        hΔ_sub1.const_smul μ
      have hright : Tendsto (fun j ↦ Z - Y (φ j + 1)) atTop (nhds (Z - Yinf)) :=
        (tendsto_const_nhds (x := Z)).sub hY_sub1
      have htr_lim :=
        (continuous_trace_transpose_mul.tendsto (μ • Deltainf, Z - Yinf)).comp
          (hleft.prodMk_nhds hright)
      exact ((hf_cont.tendsto Yinf).comp hY_sub1).add htr_lim
    exact le_of_tendsto' hlim fun j ↦
      mem_matSubdiff_iff.mp (smul_delta_succ_mem_matSubdiff hf hdyk (φ j)) Z
  have hopt_inf :=
    dykstra_cluster_point_optimality hS hdyk hYinf_eq hY_sub1 hY_sub2 hΔ_sub2 hImg_sub
  have hmin_inf : IsNearnessMinimizer f A B C S Xinf := by
    refine isNearnessMinimizer_of_mem_matSubdiff
      hXinf_mem ⟨μ • Deltainf, hYinf_eq.symm ▸ hDeltainf_sub, ?_⟩
    intro X' hX'
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    exact mul_nonneg hμ.le (hopt_inf X' hX')
  exact ⟨Xinf, hmin_inf, hYinf_eq.symm, hDeltainf_sub, hopt_inf⟩

/-- Sublinear ratio bound (`(5.12)`) from Lemma 5.2: for every iterate `k` with
`μ • Δ k ∈ matSubdiff f (Y k)` (in particular all `k ≥ 1`, and `k = 0` when
`μ • Δ 0 ∈ matSubdiff f (Y 0)`), the squared primal-dual distance ratio is at most `1`. -/
theorem dykstra_sublinear_ratio
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    {Xstar : Matrix p q ℝ} {Ystar Deltastar : Matrix m n ℝ}
    (hS : Convex ℝ S) (hf : ConvexOn ℝ Set.univ f) (hμ : 0 < μ)
    (hdyk : IsDykstraSequence f A B C S μ X Y Δ)
    (hXstar : Xstar ∈ S) (hYstar : Ystar = A - B * Xstar * C)
    (hDeltastar : μ • Deltastar ∈ matSubdiff f Ystar)
    (hopt : ∀ X' ∈ S, 0 ≤ (Deltastarᵀ * (B * (Xstar - X') * C)).trace)
    {k : ℕ} (hΔk : μ • Δ k ∈ matSubdiff f (Y k)) :
    (‖Y (k + 1) - Ystar‖ ^ 2 + ‖Δ (k + 1) - Deltastar‖ ^ 2) /
      (‖Y k - Ystar‖ ^ 2 + ‖Δ k - Deltastar‖ ^ 2) ≤ 1 := by
  have hdesc := sufficient_descent hS hf hμ hdyk hXstar hYstar hDeltastar hopt hΔk
  have hnonneg : 0 ≤ ‖Y k - Ystar‖ ^ 2 + ‖Δ k - Deltastar‖ ^ 2 := by positivity
  have hle : ‖Y (k + 1) - Ystar‖ ^ 2 + ‖Δ (k + 1) - Deltastar‖ ^ 2 ≤
      ‖Y k - Ystar‖ ^ 2 + ‖Δ k - Deltastar‖ ^ 2 := by
    have : 0 ≤ ‖Y k - Y (k + 1)‖ ^ 2 + ‖Δ k - Δ (k + 1)‖ ^ 2 := by positivity
    linarith
  exact div_le_one_of_le₀ hle hnonneg

/-- Global convergence of the dual-primal iterates `(Y k, Δ k)` in Theorem 5.3: when `S` is
convex, `(fun X ↦ A - B * X * C) '' S` is closed, `f` is convex on `Set.univ`, `0 < μ`, and
`f` attains its minimum on `(fun X ↦ A - B * X * C) '' S`, `(Y k, Δ k)` converges to
`(Yinf, Deltainf)` with `Yinf = A - B * Xinf * C` for an `IsNearnessMinimizer f A B C S Xinf`
and `μ • Deltainf ∈ matSubdiff f Yinf` satisfying the first-order optimality condition on `S`. -/
theorem dykstra_tendsto
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    (hS : Convex ℝ S) (hS_hat : IsClosed ((fun X' ↦ A - B * X' * C) '' S))
    (hf : ConvexOn ℝ Set.univ f) (hμ : 0 < μ)
    (hdyk : IsDykstraSequence f A B C S μ X Y Δ)
    (hmin : ∃ Xstar : Matrix p q ℝ, IsNearnessMinimizer f A B C S Xstar) :
    ∃ (Xinf : Matrix p q ℝ) (Yinf Deltainf : Matrix m n ℝ),
      IsNearnessMinimizer f A B C S Xinf ∧
      Yinf = A - B * Xinf * C ∧
      μ • Deltainf ∈ matSubdiff f Yinf ∧
      (∀ X' ∈ S, 0 ≤ (Deltainfᵀ * (B * (Xinf - X') * C)).trace) ∧
      Tendsto (fun k ↦ (Y k, Δ k)) atTop (nhds (Yinf, Deltainf)) := by
  obtain ⟨Xstar, hXstar_min⟩ := hmin
  obtain ⟨hXstar, Gstar, hGstar, hopt_G⟩ :=
    (isNearnessMinimizer_iff_mem_matSubdiff hS hf).mp hXstar_min
  let Deltastar : Matrix m n ℝ := μ⁻¹ • Gstar
  have hDeltastar : μ • Deltastar ∈ matSubdiff f (A - B * Xstar * C) := by
    dsimp [Deltastar]
    rwa [smul_inv_smul₀ hμ.ne']
  have hopt : ∀ X' ∈ S, 0 ≤ (Deltastarᵀ * (B * (Xstar - X') * C)).trace := by
    intro X' hX'
    dsimp [Deltastar]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hμ.le) (hopt_G X' hX')
  obtain ⟨hY_step, hΔ_step, R, hball⟩ :=
    dykstra_step_tendsto_zero hS hf hμ hdyk hXstar rfl hDeltastar hopt
  obtain ⟨⟨Yinf, Deltainf⟩, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall (A - B * Xstar * C, Deltastar) R).tendsto_subseq hball
  obtain ⟨Xinf, hmin_inf, hYinf_eq, hDeltainf_sub, hopt_inf⟩ :=
    dykstra_cluster_point_is_saddle hS hS_hat hf hμ hdyk hY_step hΔ_step hφ_mono hφ_tendsto
  let distInf (k : ℕ) : ℝ := ‖Y (k + 1) - Yinf‖ ^ 2 + ‖Δ (k + 1) - Deltainf‖ ^ 2
  let stepSq (k : ℕ) : ℝ := ‖Y (k + 1) - Y (k + 2)‖ ^ 2 + ‖Δ (k + 1) - Δ (k + 2)‖ ^ 2
  have hdesc_inf (k : ℕ) : distInf (k + 1) + stepSq k ≤ distInf k :=
    sufficient_descent_succ hS hf hμ hdyk hmin_inf.1 hYinf_eq hDeltainf_sub hopt_inf k
  have hdist_inf_anti : Antitone distInf :=
    antitone_nat_of_succ_le fun k ↦ by
      have : 0 ≤ stepSq k := by dsimp [stepSq]; positivity
      linarith [hdesc_inf k]
  have hdist_inf_bdd : BddBelow (Set.range distInf) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; dsimp [distInf]; positivity⟩
  obtain ⟨Linf, hLinf⟩ : ∃ Linf : ℝ, Tendsto distInf atTop (nhds Linf) :=
    ⟨⨅ k, distInf k, tendsto_atTop_ciInf hdist_inf_anti hdist_inf_bdd⟩
  have hLinf_sub : Tendsto (fun j ↦ distInf (φ j)) atTop (nhds 0) := by
    have hY_sub1 : Tendsto (fun j ↦ Y (φ j + 1)) atTop (nhds Yinf) :=
      (continuous_fst.tendsto (Yinf, Deltainf)).comp hφ_tendsto
    have hΔ_sub1 : Tendsto (fun j ↦ Δ (φ j + 1)) atTop (nhds Deltainf) :=
      (continuous_snd.tendsto (Yinf, Deltainf)).comp hφ_tendsto
    have hY0 : Tendsto (fun j ↦ ‖Y (φ j + 1) - Yinf‖ ^ 2) atTop (nhds 0) := by
      have hdiff : Tendsto (fun j ↦ Y (φ j + 1) - Yinf) atTop (nhds 0) := by
        simpa using hY_sub1.sub (tendsto_const_nhds (x := Yinf))
      simpa using ((tendsto_zero_iff_norm_tendsto_zero (E := Matrix m n ℝ)).mp hdiff).pow 2
    have hΔ0 : Tendsto (fun j ↦ ‖Δ (φ j + 1) - Deltainf‖ ^ 2) atTop (nhds 0) := by
      have hdiff : Tendsto (fun j ↦ Δ (φ j + 1) - Deltainf) atTop (nhds 0) := by
        simpa using hΔ_sub1.sub (tendsto_const_nhds (x := Deltainf))
      simpa using ((tendsto_zero_iff_norm_tendsto_zero (E := Matrix m n ℝ)).mp hdiff).pow 2
    simpa [distInf] using hY0.add hΔ0
  have hLinf_zero : Linf = 0 := tendsto_nhds_unique (hLinf.comp hφ_mono.tendsto_atTop) hLinf_sub
  have hLinf0 : Tendsto distInf atTop (nhds 0) := by
    rwa [hLinf_zero] at hLinf
  have hY_tendsto : Tendsto Y atTop (nhds Yinf) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hdiff := tendsto_matrix_zero_of_norm_sq_tendsto_zero
      (squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ le_add_of_nonneg_right (sq_nonneg _)) hLinf0)
    simpa using hdiff.add (tendsto_const_nhds (x := Yinf))
  have hΔ_tendsto : Tendsto Δ atTop (nhds Deltainf) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hdiff := tendsto_matrix_zero_of_norm_sq_tendsto_zero
      (squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ le_add_of_nonneg_left (sq_nonneg _)) hLinf0)
    simpa using hdiff.add (tendsto_const_nhds (x := Deltainf))
  exact ⟨Xinf, Yinf, Deltainf, hmin_inf, hYinf_eq, hDeltainf_sub, hopt_inf,
    hY_tendsto.prodMk_nhds hΔ_tendsto⟩

/-- Primal iterate convergence in Theorem 5.3: when `B` has full column rank,
`C` has full row rank, `(Y k, Δ k) → (Yinf, Deltainf)`, and `Yinf = A - B * Xinf * C`, the
solution `Xinf` is unique among matrices representing `Yinf` and `Tendsto X atTop (nhds Xinf)`. -/
theorem dykstra_x_tendsto_of_injective
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    {Xinf : Matrix p q ℝ} {Yinf Deltainf : Matrix m n ℝ}
    (hB : Function.Injective B.mulVec) (hC : Function.Injective Cᵀ.mulVec)
    (hdyk : IsDykstraSequence f A B C S μ X Y Δ)
    (hYinf : Yinf = A - B * Xinf * C)
    (hlim : Tendsto (fun k ↦ (Y k, Δ k)) atTop (nhds (Yinf, Deltainf))) :
    (∀ X' : Matrix p q ℝ, Yinf = A - B * X' * C → X' = Xinf) ∧
      Tendsto X atTop (nhds Xinf) := by
  have hinj := mul_left_mul_right_injective hB hC
  refine ⟨fun X' hX' ↦ hinj ?_, ?_⟩
  · have hsub : A - B * X' * C = A - B * Xinf * C := hX'.symm.trans hYinf
    have h1 := congr_arg (fun Z ↦ A - Z) hsub
    simpa using h1
  · let L : Matrix p q ℝ →ₗ[ℝ] Matrix m n ℝ :=
      { toFun := fun Z ↦ B * Z * C
        map_add' := fun Z₁ Z₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r Z ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
    have hL_inj : Function.Injective L := hinj
    let e : Matrix p q ℝ ≃ₗ[ℝ] LinearMap.range L := LinearEquiv.ofInjective L hL_inj
    have he_inv_cont : Continuous e.symm.toLinearMap :=
      e.symm.toLinearMap.continuous_of_finiteDimensional
    have hY_lim : Tendsto Y atTop (nhds Yinf) :=
      (continuous_fst.tendsto (Yinf, Deltainf)).comp hlim
    have hΔ_lim : Tendsto Δ atTop (nhds Deltainf) :=
      (continuous_snd.tendsto (Yinf, Deltainf)).comp hlim
    have hL_tendsto : Tendsto (fun k ↦ L (X (k + 1) - Xinf)) atTop (nhds 0) := by
      have heq : (fun k ↦ L (X (k + 1) - Xinf)) =
          fun k ↦ Yinf - (Y (k + 1) + Δ (k + 1) - Δ k) := by
        refine funext fun k ↦ ?_
        dsimp [L]
        calc B * (X (k + 1) - Xinf) * C
            = (A - B * Xinf * C) - (A - B * X (k + 1) * C) := by
                rw [Matrix.mul_sub, Matrix.sub_mul]
                abel
          _ = Yinf - (Y (k + 1) + Δ (k + 1) - Δ k) := by
                rw [hYinf, dykstra_residual_eq hdyk k]
      rw [heq]
      have h1 := ((tendsto_add_atTop_iff_nat 1).mpr hY_lim).add
        ((tendsto_add_atTop_iff_nat 1).mpr hΔ_lim)
      have h2 := (tendsto_const_nhds (x := Yinf)).sub (h1.sub hΔ_lim)
      simpa using h2
    have hrange_tendsto : Tendsto (fun k ↦ e (X (k + 1) - Xinf)) atTop (nhds 0) :=
      tendsto_subtype_rng.mpr hL_tendsto
    have hdiff_tendsto : Tendsto (fun k ↦ X (k + 1) - Xinf) atTop (nhds 0) := by
      have hback : Tendsto (fun k ↦ e.symm (e (X (k + 1) - Xinf))) atTop (nhds (e.symm 0)) :=
        (he_inv_cont.tendsto 0).comp hrange_tendsto
      simpa using hback
    rw [← tendsto_add_atTop_iff_nat 1]
    have hshift : Tendsto (fun k ↦ (X (k + 1) - Xinf) + Xinf) atTop (nhds (0 + Xinf)) :=
      hdiff_tendsto.add tendsto_const_nhds
    simpa using hshift

/-- Complete statement of Theorem 5.3 (Global, provable, and sublinear
convergence): combines primal-dual iterate convergence (`dykstra_tendsto`), the sublinear
ratio inequality (`dykstra_sublinear_ratio`), and primal iterate convergence under full column
and row rank (`dykstra_x_tendsto_of_injective`). -/
theorem dykstra_convergence
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {B : Matrix m p ℝ} {C : Matrix q n ℝ}
    {S : Set (Matrix p q ℝ)} {μ : ℝ}
    {X : ℕ → Matrix p q ℝ} {Y Δ : ℕ → Matrix m n ℝ}
    (hS : Convex ℝ S) (hS_hat : IsClosed ((fun X' ↦ A - B * X' * C) '' S))
    (hf : ConvexOn ℝ Set.univ f) (hμ : 0 < μ)
    (hdyk : IsDykstraSequence f A B C S μ X Y Δ)
    (hmin : ∃ Xstar : Matrix p q ℝ, IsNearnessMinimizer f A B C S Xstar) :
    ∃ (Xinf : Matrix p q ℝ) (Yinf Deltainf : Matrix m n ℝ),
      IsNearnessMinimizer f A B C S Xinf ∧
      Yinf = A - B * Xinf * C ∧
      μ • Deltainf ∈ matSubdiff f Yinf ∧
      (∀ X' ∈ S, 0 ≤ (Deltainfᵀ * (B * (Xinf - X') * C)).trace) ∧
      Tendsto (fun k ↦ (Y k, Δ k)) atTop (nhds (Yinf, Deltainf)) ∧
      (∀ k : ℕ, μ • Δ k ∈ matSubdiff f (Y k) →
        (‖Y (k + 1) - Yinf‖ ^ 2 + ‖Δ (k + 1) - Deltainf‖ ^ 2) /
          (‖Y k - Yinf‖ ^ 2 + ‖Δ k - Deltainf‖ ^ 2) ≤ 1) ∧
      (Function.Injective B.mulVec → Function.Injective Cᵀ.mulVec →
        (∀ X' : Matrix p q ℝ, Yinf = A - B * X' * C → X' = Xinf) ∧
          Tendsto X atTop (nhds Xinf)) := by
  obtain ⟨Xinf, Yinf, Deltainf, hmin_inf, hYinf, hDeltainf, hopt, hlim⟩ :=
    dykstra_tendsto hS hS_hat hf hμ hdyk hmin
  refine ⟨Xinf, Yinf, Deltainf, hmin_inf, hYinf, hDeltainf, hopt, hlim, ?_, ?_⟩
  · intro k hΔk
    exact dykstra_sublinear_ratio hS hf hμ hdyk hmin_inf.1 hYinf hDeltainf hopt hΔk
  · intro hB hC
    exact dykstra_x_tendsto_of_injective hB hC hdyk hYinf hlim

end Convergence

end Papers.arxiv_2605_30181
