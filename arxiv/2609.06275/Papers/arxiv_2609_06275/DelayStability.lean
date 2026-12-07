module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Humpherys, "Riccati Stability
   Without Auxiliary Matrices", arXiv:2609.06275, https://arxiv.org/abs/2609.06275v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linear Delay Systems and Delay-Independent Lyapunov–Krasovskii Stability

This module formalizes the time-domain linear delay system and Lyapunov–Krasovskii stability
framework from Section 1 (`\eqref{eq:delay}`–`\eqref{eq:lmi}`, lines 33–61) of Jeffrey Humpherys,
*Riccati Stability Without Auxiliary Matrices* (`arXiv:2609.06275v2`):

- `IsDelaySol`: forward classical solutions `x : ℝ → n → ℝ` of
  `x'(t) = A *ᵥ x t + B *ᵥ x (t - τ)` with continuous initial history on `[-τ, 0]` and right
  (two-sided for `t > 0`) derivative on `[0, ∞)`.
- `isDelaySol_of_forall_hasDerivAt`: bridge from globally differentiable solutions.
- `lyapunovKrasovskii`: the quadratic Lyapunov–Krasovskii functional
  `V(x_t) = x(t)ᵀ P x(t) + ∫_{t - τ}^t x(s)ᵀ Q x(s) ds`.
- `riccatiLMI`: the `2n × 2n` block LMI matrix
  `fromBlocks (Aᵀ P + P A + Q) (P B) (Bᵀ P) (-Q)`.
- `hasDerivAt_lyapunovKrasovskii` and `hasDerivAt_lyapunovKrasovskii_expanded`: differentiation
  of `V(x_t)` for `t > 0` along solutions of the delay system.
- `antitoneOn_lyapunovKrasovskii_of_riccatiLMI_neg` and `tendsto_zero_of_riccatiLMI_neg`:
  delay-independent monotonic decay and asymptotic convergence `x(t) → 0` as `t → ∞` for all
  delays `τ ≥ 0` whenever `P ≻ 0`, `Q ≻ 0`, and `-riccatiLMI A B P Q ≻ 0`.

## Main declarations

- `Papers.arxiv_2609_06275.IsDelaySol`, `isDelaySol_def`, `isDelaySol_iff`,
  `IsDelaySol.continuousOn`, `IsDelaySol.hasDerivWithinAt`, `IsDelaySol.hasDerivAt`,
  `isDelaySol_of_forall_hasDerivAt`, `isDelaySol_zero`.
- `Papers.arxiv_2609_06275.lyapunovKrasovskii`, `lyapunovKrasovskii_def`,
  `lyapunovKrasovskii_apply`, `quadForm_le_lyapunovKrasovskii`, `lyapunovKrasovskii_nonneg`,
  `continuousOn_lyapunovKrasovskii`.
- `Papers.arxiv_2609_06275.riccatiLMI`, `riccatiLMI_def`, `riccatiLMI_apply`,
  `sumElim_dotProduct_riccatiLMI_mulVec`, `hasDerivAt_lyapunovKrasovskii`,
  `hasDerivAt_lyapunovKrasovskii_expanded`, `antitoneOn_lyapunovKrasovskii_of_riccatiLMI_neg`,
  `tendsto_zero_of_riccatiLMI_neg`.

## Source correspondence

`arXiv:2609.06275v2`, Section 1 (lines 33–61 of `Riccati_final.tex`):
- `\label{eq:delay}`, `\label{eq:lmi}`: `IsDelaySol`, `lyapunovKrasovskii`,
  `riccatiLMI`, `hasDerivAt_lyapunovKrasovskii`,
  `antitoneOn_lyapunovKrasovskii_of_riccatiLMI_neg`, `tendsto_zero_of_riccatiLMI_neg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2609_06275

/-! ### 1. Linear Delay System and Lyapunov–Krasovskii Functional -/

section DelaySystemAndLK

variable {n : Type*} [Fintype n]

/-- A forward classical solution `x : ℝ → n → ℝ` of the linear delay differential equation
`x'(t) = A x(t) + B x(t - τ)` with continuous history on `[-τ, ∞)` and derivative within `[0, ∞)`
(`Riccati_final.tex`:40–46). -/
def IsDelaySol (A B : Matrix n n ℝ) (τ : ℝ) (x : ℝ → n → ℝ) : Prop :=
  ContinuousOn x (Set.Ici (-τ)) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (A *ᵥ x t + B *ᵥ x (t - τ)) (Set.Ici 0) t

/-- Definitional expansion of `IsDelaySol`. -/
theorem isDelaySol_def (A B : Matrix n n ℝ) (τ : ℝ) (x : ℝ → n → ℝ) :
    IsDelaySol A B τ x =
      (ContinuousOn x (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (A *ᵥ x t + B *ᵥ x (t - τ)) (Set.Ici 0) t) := by
  rfl

/-- Characterization of `IsDelaySol` via history continuity and forward derivatives. -/
@[simp, grind =]
theorem isDelaySol_iff (A B : Matrix n n ℝ) (τ : ℝ) (x : ℝ → n → ℝ) :
    IsDelaySol A B τ x ↔
      ContinuousOn x (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (A *ᵥ x t + B *ᵥ x (t - τ)) (Set.Ici 0) t := by
  rfl

/-- Continuity of a delay-system solution on `[-τ, ∞)`. -/
theorem IsDelaySol.continuousOn {A B : Matrix n n ℝ} {τ : ℝ} {x : ℝ → n → ℝ}
    (hx : IsDelaySol A B τ x) : ContinuousOn x (Set.Ici (-τ)) :=
  hx.1

/-- Forward derivative within `[0, ∞)` along a delay-system solution. -/
theorem IsDelaySol.hasDerivWithinAt {A B : Matrix n n ℝ} {τ : ℝ} {x : ℝ → n → ℝ}
    (hx : IsDelaySol A B τ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (A *ᵥ x t + B *ᵥ x (t - τ)) (Set.Ici 0) t :=
  hx.2 t ht

/-- Two-sided derivative at every positive time `t > 0` along a delay-system solution. -/
theorem IsDelaySol.hasDerivAt {A B : Matrix n n ℝ} {τ : ℝ} {x : ℝ → n → ℝ}
    (hx : IsDelaySol A B τ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (A *ᵥ x t + B *ᵥ x (t - τ)) t :=
  (hx.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Every globally differentiable solution of `x'(t) = A x(t) + B x(t - τ)` is a forward delay
solution. -/
theorem isDelaySol_of_forall_hasDerivAt {A B : Matrix n n ℝ} {τ : ℝ} {x : ℝ → n → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ x (t - τ)) t) :
    IsDelaySol A B τ x :=
  ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt).continuousOn,
    fun t _ ↦ (hx t).hasDerivWithinAt⟩

/-- The zero trajectory is a solution of every homogeneous linear delay system. -/
theorem isDelaySol_zero (A B : Matrix n n ℝ) (τ : ℝ) : IsDelaySol A B τ 0 :=
  ⟨continuousOn_const, fun t _ ↦ by
    have h0 : HasDerivWithinAt (0 : ℝ → n → ℝ) 0 (Set.Ici 0) t := by
      convert hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : n → ℝ)
    simpa only [Pi.zero_apply, Matrix.mulVec_zero, add_zero] using h0⟩

/-- The quadratic Lyapunov–Krasovskii functional
`V(x_t) = x(t)ᵀ P x(t) + ∫_{t - τ}^t x(s)ᵀ Q x(s) ds`. -/
def lyapunovKrasovskii (P Q : Matrix n n ℝ) (τ : ℝ) (x : ℝ → n → ℝ) (t : ℝ) : ℝ :=
  x t ⬝ᵥ (P *ᵥ x t) + ∫ s in (t - τ)..t, x s ⬝ᵥ (Q *ᵥ x s)

/-- Definitional expansion of `lyapunovKrasovskii`. -/
theorem lyapunovKrasovskii_def (P Q : Matrix n n ℝ) (τ : ℝ) (x : ℝ → n → ℝ) :
    lyapunovKrasovskii P Q τ x =
      fun t ↦ x t ⬝ᵥ (P *ᵥ x t) + ∫ s in (t - τ)..t, x s ⬝ᵥ (Q *ᵥ x s) := by
  rfl

/-- Pointwise evaluation of `lyapunovKrasovskii`. -/
@[simp, grind =]
theorem lyapunovKrasovskii_apply (P Q : Matrix n n ℝ) (τ : ℝ) (x : ℝ → n → ℝ) (t : ℝ) :
    lyapunovKrasovskii P Q τ x t =
      x t ⬝ᵥ (P *ᵥ x t) + ∫ s in (t - τ)..t, x s ⬝ᵥ (Q *ᵥ x s) := by
  rfl

/-- The `2n × 2n` block LMI matrix
`fromBlocks (Aᵀ P + P A + Q) (P B) (Bᵀ P) (-Q)` governing the Lyapunov–Krasovskii derivative. -/
def riccatiLMI (A B P Q : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (Aᵀ * P + P * A + Q) (P * B) (Bᵀ * P) (-Q)

/-- Definitional expansion of `riccatiLMI`. -/
theorem riccatiLMI_def (A B P Q : Matrix n n ℝ) :
    riccatiLMI A B P Q =
      Matrix.fromBlocks (Aᵀ * P + P * A + Q) (P * B) (Bᵀ * P) (-Q) := by
  rfl

/-- Entrywise evaluation of `riccatiLMI`. -/
@[simp, grind =]
theorem riccatiLMI_apply (A B P Q : Matrix n n ℝ) (i j : n ⊕ n) :
    riccatiLMI A B P Q i j =
      Matrix.fromBlocks (Aᵀ * P + P * A + Q) (P * B) (Bᵀ * P) (-Q) i j := by
  rfl

private lemma continuousOn_dotProduct_mulVec (M : Matrix n n ℝ) {s : Set ℝ} {x : ℝ → n → ℝ}
    (hx : ContinuousOn x s) : ContinuousOn (fun u ↦ x u ⬝ᵥ (M *ᵥ x u)) s := by
  simp only [dotProduct, mulVec]
  fun_prop

/-- For positive-semidefinite `Q` and `τ ≥ 0`, the instantaneous quadratic form `x(t)ᵀ P x(t)` is
bounded above by the Lyapunov–Krasovskii functional `V(x_t)`. -/
theorem quadForm_le_lyapunovKrasovskii (P : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ → n → ℝ) (t : ℝ) :
    x t ⬝ᵥ (P *ᵥ x t) ≤ lyapunovKrasovskii P Q τ x t := by
  rw [lyapunovKrasovskii_apply, le_add_iff_nonneg_right]
  refine intervalIntegral.integral_nonneg (sub_le_self t hτ) fun s _ ↦ ?_
  simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x s)

/-- Nonnegativity of the Lyapunov–Krasovskii functional for positive-semidefinite `P, Q` and
nonnegative delay `τ ≥ 0`. -/
theorem lyapunovKrasovskii_nonneg {P Q : Matrix n n ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ → n → ℝ) (t : ℝ) :
    0 ≤ lyapunovKrasovskii P Q τ x t := by
  have h1 : 0 ≤ x t ⬝ᵥ (P *ᵥ x t) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (x t)
  exact h1.trans (quadForm_le_lyapunovKrasovskii P hQ hτ x t)

private lemma continuousOn_primitive_Ici {g : ℝ → ℝ} {a : ℝ} (hg : ContinuousOn g (Set.Ici a)) :
    ContinuousOn (fun u ↦ ∫ s in a..u, g s) (Set.Ici a) := by
  intro v hv
  have hv1 : a ≤ v + 1 := by linarith [Set.mem_Ici.mp hv]
  have hint : IntervalIntegrable g volume a (v + 1) :=
    (hg.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hv1
  have hcont_uIcc : ContinuousOn (fun u ↦ ∫ s in a..u, g s) (Set.uIcc a (v + 1)) :=
    intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [Set.uIcc_of_le hv1] at hcont_uIcc
  have hsub : Set.Ici a ∩ Set.Iio (v + 1) ⊆ Set.Icc a (v + 1) :=
    fun w hw ↦ ⟨hw.1, hw.2.le⟩
  have hmem : Set.Ici a ∩ Set.Iio (v + 1) ∈ 𝓝[Set.Ici a] v :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one v))
  exact (hcont_uIcc.continuousWithinAt ⟨hv, le_of_lt (lt_add_one v)⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset hmem hsub)

private lemma intervalIntegral_sub_const_eq_primitive_sub {g : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hg : ContinuousOn g (Set.Ici (-τ))) {u : ℝ} (hu : 0 ≤ u) :
    ∫ s in (u - τ)..u, g s = (∫ s in (-τ)..u, g s) - ∫ s in (-τ)..(u - τ), g s := by
  have h1 : IntervalIntegrable g volume (-τ) (u - τ) :=
    (hg.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith)
  have h2 : IntervalIntegrable g volume (u - τ) u :=
    (hg.mono (t := Set.Icc (u - τ) u) fun s hs ↦ by
      change -τ ≤ s; linarith [hs.1]).intervalIntegrable_of_Icc (by linarith)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  linarith

/-- Continuity of the Lyapunov–Krasovskii functional on `[0, ∞)` for any trajectory continuous on
`[-τ, ∞)` and delay `τ ≥ 0`. -/
theorem continuousOn_lyapunovKrasovskii (P Q : Matrix n n ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → n → ℝ} (hx : ContinuousOn x (Set.Ici (-τ))) :
    ContinuousOn (lyapunovKrasovskii P Q τ x) (Set.Ici 0) := by
  have hP_cont : ContinuousOn (fun u ↦ x u ⬝ᵥ (P *ᵥ x u)) (Set.Ici 0) :=
    (continuousOn_dotProduct_mulVec P hx).mono (Set.Ici_subset_Ici.mpr (by linarith))
  have hg : ContinuousOn (fun s ↦ x s ⬝ᵥ (Q *ᵥ x s)) (Set.Ici (-τ)) :=
    continuousOn_dotProduct_mulVec Q hx
  have hF : ContinuousOn (fun u ↦ ∫ s in (-τ)..u, x s ⬝ᵥ (Q *ᵥ x s)) (Set.Ici (-τ)) :=
    continuousOn_primitive_Ici hg
  have hF1 : ContinuousOn (fun u ↦ ∫ s in (-τ)..u, x s ⬝ᵥ (Q *ᵥ x s)) (Set.Ici 0) :=
    hF.mono (Set.Ici_subset_Ici.mpr (by linarith))
  have hF2 : ContinuousOn (fun u ↦ ∫ s in (-τ)..(u - τ), x s ⬝ᵥ (Q *ᵥ x s)) (Set.Ici 0) :=
    hF.comp (continuous_id.sub continuous_const).continuousOn
      fun u hu ↦ by simp only [Set.mem_Ici] at hu ⊢; linarith
  have hint_cont : ContinuousOn (fun u ↦ ∫ s in (u - τ)..u, x s ⬝ᵥ (Q *ᵥ x s)) (Set.Ici 0) :=
    (hF1.sub hF2).congr fun u hu ↦ intervalIntegral_sub_const_eq_primitive_sub hτ hg hu
  exact hP_cont.add hint_cont

/-- Block quadratic-form expansion of `riccatiLMI` for symmetric `P`. -/
theorem sumElim_dotProduct_riccatiLMI_mulVec (A B : Matrix n n ℝ) {P : Matrix n n ℝ}
    (hP : P.IsSymm) (Q : Matrix n n ℝ) (u v : n → ℝ) :
    Sum.elim u v ⬝ᵥ (riccatiLMI A B P Q *ᵥ Sum.elim u v) =
      u ⬝ᵥ ((Aᵀ * P + P * A + Q) *ᵥ u) + 2 * (u ⬝ᵥ ((P * B) *ᵥ v)) - v ⬝ᵥ (Q *ᵥ v) := by
  have hcross : v ⬝ᵥ ((Bᵀ * P) *ᵥ u) = u ⬝ᵥ ((P * B) *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul, hP.eq,
      Matrix.transpose_transpose, dotProduct_comm]
  rw [riccatiLMI_def, Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_def,
    Matrix.add_mulVec, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, mul_add, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h1 : (∑ x : n, u x * ((Aᵀ * P + P * A + Q) *ᵥ u) x) =
      u ⬝ᵥ ((Aᵀ * P + P * A + Q) *ᵥ u) := rfl
  have h2 : (∑ x : n, u x * ((P * B) *ᵥ v) x) = u ⬝ᵥ ((P * B) *ᵥ v) := rfl
  have h3 : (∑ x : n, v x * ((Bᵀ * P) *ᵥ u) x) = v ⬝ᵥ ((Bᵀ * P) *ᵥ u) := rfl
  have h4 : (∑ x : n, v x * (Q *ᵥ v) x) = v ⬝ᵥ (Q *ᵥ v) := rfl
  simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib] at h1
  rw [h1, h2, h3, h4, hcross]
  ring

private lemma hasDerivAt_dotProduct_mulVec {P : Matrix n n ℝ} (hP : P.IsSymm)
    {x : ℝ → n → ℝ} {v : n → ℝ} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ x s ⬝ᵥ (P *ᵥ x s)) (2 * (x t ⬝ᵥ (P *ᵥ v))) t := by
  have hcomp : ∀ i : n, HasDerivAt (fun s ↦ x s i) (v i) t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hx
  have hmulVec : ∀ i : n, HasDerivAt (fun s ↦ (P *ᵥ x s) i) ((P *ᵥ v) i) t := by
    intro i
    simpa only [mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j _ ↦ (hcomp j).const_mul (P i j)
  have hdot : HasDerivAt (fun s ↦ x s ⬝ᵥ (P *ᵥ x s))
      (∑ i : n, (v i * (P *ᵥ x t) i + x t i * (P *ᵥ v) i)) t := by
    simpa only [dotProduct] using HasDerivAt.fun_sum fun i _ ↦ (hcomp i).fun_mul (hmulVec i)
  have hsym : v ⬝ᵥ (P *ᵥ x t) = x t ⬝ᵥ (P *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
  convert hdot using 1
  simp only [Finset.sum_add_distrib]
  have hsum1 : (∑ i : n, v i * (P *ᵥ x t) i) = v ⬝ᵥ (P *ᵥ x t) := rfl
  have hsum2 : (∑ i : n, x t i * (P *ᵥ v) i) = x t ⬝ᵥ (P *ᵥ v) := rfl
  rw [hsum1, hsum2, hsym]
  ring

private lemma hasDerivAt_intervalIntegral_sub_const {g : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hg : ContinuousOn g (Set.Ici (-τ))) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ ∫ s in (u - τ)..u, g s) (g t - g (t - τ)) t := by
  have hmeas : ∀ {w : ℝ}, -τ < w → StronglyMeasurableAtFilter g (𝓝 w) volume := by
    intro w hw
    exact (hg.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi w hw
  have h1 : HasDerivAt (fun u ↦ ∫ s in (-τ)..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hg.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith))
      (hmeas (by linarith))
      (hg.continuousAt (Ici_mem_nhds (by linarith)))
  have h2 : HasDerivAt (fun u ↦ ∫ s in (-τ)..(u - τ), g s) (g (t - τ)) t := by
    have h2' : HasDerivAt (fun v ↦ ∫ s in (-τ)..v, g s) (g (t - τ)) (t - τ) :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith))
        (hmeas (by linarith))
        (hg.continuousAt (Ici_mem_nhds (by linarith)))
    simpa [Function.comp_def] using h2'.comp t ((hasDerivAt_id t).sub_const τ)
  have hev : (fun u ↦ ∫ s in (u - τ)..u, g s) =ᶠ[𝓝 t]
      fun u ↦ (∫ s in (-τ)..u, g s) - ∫ s in (-τ)..(u - τ), g s := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact intervalIntegral_sub_const_eq_primitive_sub hτ hg hu.le
  exact (h1.sub h2).congr_of_eventuallyEq hev

/-- **Expanded Lyapunov–Krasovskii derivative along delay solutions**: for symmetric `P`,
delay `τ ≥ 0`, and any forward solution `x` of `x'(t) = A x(t) + B x(t - τ)`, at every `t > 0`,
`d/dt V(x_t) = x(t)ᵀ (Aᵀ P + P A + Q) x(t) + 2 x(t)ᵀ P B x(t - τ) - x(t - τ)ᵀ Q x(t - τ)`. -/
theorem hasDerivAt_lyapunovKrasovskii_expanded {A B P : Matrix n n ℝ} (hP : P.IsSymm)
    (Q : Matrix n n ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ → n → ℝ}
    (hx : IsDelaySol A B τ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lyapunovKrasovskii P Q τ x)
      (x t ⬝ᵥ ((Aᵀ * P + P * A + Q) *ᵥ x t) +
        2 * (x t ⬝ᵥ ((P * B) *ᵥ x (t - τ))) - x (t - τ) ⬝ᵥ (Q *ᵥ x (t - τ))) t := by
  have h1 := hasDerivAt_dotProduct_mulVec hP (hx.hasDerivAt ht)
  have h2 := hasDerivAt_intervalIntegral_sub_const hτ
    (continuousOn_dotProduct_mulVec Q hx.continuousOn) ht
  have hadd : HasDerivAt (lyapunovKrasovskii P Q τ x)
      (2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ x (t - τ)))) +
        (x t ⬝ᵥ (Q *ᵥ x t) - x (t - τ) ⬝ᵥ (Q *ᵥ x (t - τ)))) t :=
    h1.add h2
  convert hadd using 1
  have hPA : x t ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x t)) = x t ⬝ᵥ (P *ᵥ (A *ᵥ x t)) := by
    calc x t ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x t))
        = (x t ᵥ* Aᵀ) ⬝ᵥ (P *ᵥ x t) := Matrix.dotProduct_mulVec _ _ _
      _ = (P *ᵥ x t) ⬝ᵥ (A *ᵥ x t) := by rw [Matrix.vecMul_transpose, dotProduct_comm]
      _ = (x t ᵥ* P) ⬝ᵥ (A *ᵥ x t) := by rw [← Matrix.vecMul_transpose, hP.eq]
      _ = x t ⬝ᵥ (P *ᵥ (A *ᵥ x t)) := (Matrix.dotProduct_mulVec _ _ _).symm
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add, ← Matrix.mulVec_mulVec]
  rw [hPA]
  ring

/-- **Block-LMI Lyapunov–Krasovskii derivative along delay solutions**: along any forward
solution `x` of `x'(t) = A x(t) + B x(t - τ)` with `τ ≥ 0`, at every `t > 0` the derivative of
`V(x_t)` is the quadratic form of `riccatiLMI A B P Q` evaluated on `(x(t), x(t - τ))`. -/
theorem hasDerivAt_lyapunovKrasovskii {A B P : Matrix n n ℝ} (hP : P.IsSymm)
    (Q : Matrix n n ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ → n → ℝ}
    (hx : IsDelaySol A B τ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lyapunovKrasovskii P Q τ x)
      (Sum.elim (x t) (x (t - τ)) ⬝ᵥ
        (riccatiLMI A B P Q *ᵥ Sum.elim (x t) (x (t - τ)))) t := by
  rw [sumElim_dotProduct_riccatiLMI_mulVec A B hP Q]
  exact hasDerivAt_lyapunovKrasovskii_expanded hP Q hτ hx ht

/-- **Monotonic decay of the Lyapunov–Krasovskii functional**: when `P` is symmetric, `τ ≥ 0`,
and `-riccatiLMI A B P Q` is positive definite, `t ↦ V(x_t)` is nonincreasing on `[0, ∞)` along
every forward solution `x` of the delay system. -/
theorem antitoneOn_lyapunovKrasovskii_of_riccatiLMI_neg {A B P : Matrix n n ℝ}
    (hP : P.IsSymm) (Q : Matrix n n ℝ) (hLMI : (-riccatiLMI A B P Q).PosDef)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ → n → ℝ} (hx : IsDelaySol A B τ x) :
    AntitoneOn (lyapunovKrasovskii P Q τ x) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (f' := fun t ↦
      Sum.elim (x t) (x (t - τ)) ⬝ᵥ (riccatiLMI A B P Q *ᵥ Sum.elim (x t) (x (t - τ))))
    (continuousOn_lyapunovKrasovskii P Q hτ hx.continuousOn)
    (fun t ht ↦ ?_) fun t _ ↦ ?_
  · rw [interior_Ici] at ht
    exact (hasDerivAt_lyapunovKrasovskii hP Q hτ hx ht).hasDerivWithinAt
  · set w : n ⊕ n → ℝ := Sum.elim (x t) (x (t - τ))
    have hnn : 0 ≤ w ⬝ᵥ ((-riccatiLMI A B P Q) *ᵥ w) := by
      simpa only [star_trivial] using hLMI.posSemidef.dotProduct_mulVec_nonneg w
    rw [Matrix.neg_mulVec, dotProduct_neg] at hnn
    linarith

private lemma exists_pos_mul_norm_sq_le_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ι → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ (M *ᵥ v) := by
  rcases isEmpty_or_nonempty ι with hemp | hne_iota
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv : v = 0 := funext fun i ↦ IsEmpty.elim hemp i
    simp [hv]
  · have : Nonempty ι := hne_iota
    have hcomp : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := by
      refine ⟨fun _ : ι ↦ (1 : ℝ), ?_⟩
      rw [mem_sphere_iff_norm, sub_zero, pi_norm_const (1 : ℝ), norm_one]
    have hcont : Continuous fun v : ι → ℝ ↦ v ⬝ᵥ (M *ᵥ v) := by
      simp only [dotProduct, mulVec]
      fun_prop
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [mem_sphere_iff_norm, h0, sub_zero, norm_zero] at hu₀_mem
      norm_num at hu₀_mem
    have hc_pos : 0 < u₀ ⬝ᵥ (M *ᵥ u₀) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hu₀_ne
    refine ⟨u₀ ⬝ᵥ (M *ᵥ u₀), hc_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u : ι → ℝ := ‖v‖⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        rw [mem_sphere_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
      have hle : u₀ ⬝ᵥ (M *ᵥ u₀) ≤ u ⬝ᵥ (M *ᵥ u) := hu₀_min hu_mem
      have hquad : u ⬝ᵥ (M *ᵥ u) = (‖v‖ ^ 2)⁻¹ * (v ⬝ᵥ (M *ᵥ v)) := by
        simp only [u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [hquad] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
      rw [mul_inv_cancel_left₀ (sq_pos_of_pos hnv).ne', mul_comm] at hmul
      exact hmul

private lemma norm_mulVec_le_sum_abs (M : Matrix n n ℝ) (v : n → ℝ) :
    ‖M *ᵥ v‖ ≤ (∑ i : n, ∑ j : n, |M i j|) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc |∑ j : n, M i j * v j|
      ≤ ∑ j : n, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |M i j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ j : n, |M i j| * ‖v‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : n, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : n, ∑ j : n, |M i' j|) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i' j))
            (Finset.mem_univ i))
          (norm_nonneg v)

/-- **Delay-independent asymptotic stability (`\eqref{eq:lmi}`, line 61)**: if `P ≻ 0`, `Q ≻ 0`,
and `-riccatiLMI A B P Q ≻ 0`, then for every delay `τ ≥ 0`, every forward solution `x` of
`x'(t) = A x(t) + B x(t - τ)` converges to `0` as `t → ∞`. -/
theorem tendsto_zero_of_riccatiLMI_neg {A B P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hLMI : (-riccatiLMI A B P Q).PosDef)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ → n → ℝ} (hx : IsDelaySol A B τ x) :
    Tendsto x atTop (nhds 0) := by
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  obtain ⟨cP, hcP_pos, hcP⟩ := exists_pos_mul_norm_sq_le_dotProduct_mulVec hP
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_mul_norm_sq_le_dotProduct_mulVec hLMI
  have hV_anti : AntitoneOn (lyapunovKrasovskii P Q τ x) (Set.Ici 0) :=
    antitoneOn_lyapunovKrasovskii_of_riccatiLMI_neg hPsymm Q hLMI hτ hx
  have hV_cont : ContinuousOn (lyapunovKrasovskii P Q τ x) (Set.Ici 0) :=
    continuousOn_lyapunovKrasovskii P Q hτ hx.continuousOn
  set V0 : ℝ := lyapunovKrasovskii P Q τ x 0
  have hV0_nonneg : 0 ≤ V0 := lyapunovKrasovskii_nonneg hP.posSemidef hQ.posSemidef hτ x 0
  have hx_bound : ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ Real.sqrt (V0 / cP) + 1 := by
    intro t ht
    have hle1 : cP * ‖x t‖ ^ 2 ≤ x t ⬝ᵥ (P *ᵥ x t) := hcP (x t)
    have hle2 : x t ⬝ᵥ (P *ᵥ x t) ≤ lyapunovKrasovskii P Q τ x t :=
      quadForm_le_lyapunovKrasovskii P hQ.posSemidef hτ x t
    have hle3 : lyapunovKrasovskii P Q τ x t ≤ V0 := hV_anti (le_refl 0) ht ht
    have hsq : ‖x t‖ ^ 2 ≤ V0 / cP := (le_div_iff₀' hcP_pos).mpr (by linarith)
    have hroot : ‖x t‖ ≤ Real.sqrt (V0 / cP) := by
      simpa [Real.sqrt_sq (norm_nonneg (x t))] using Real.sqrt_le_sqrt hsq
    linarith
  set Mx : ℝ := Real.sqrt (V0 / cP) + 1
  set CA : ℝ := ∑ i : n, ∑ j : n, |A i j|
  set CB : ℝ := ∑ i : n, ∑ j : n, |B i j|
  set L : ℝ := (CA + CB) * Mx + 1
  have hL_pos : 0 < L := by
    have hMx : 0 ≤ Mx := by positivity
    have hCA : 0 ≤ CA := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hCB : 0 ≤ CB := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    positivity
  have hderiv_bound : ∀ t ∈ Set.Ici τ, ‖A *ᵥ x t + B *ᵥ x (t - τ)‖ ≤ L := by
    intro t ht
    have ht0 : 0 ≤ t := hτ.trans ht
    have htτ : 0 ≤ t - τ := sub_nonneg.mpr ht
    calc ‖A *ᵥ x t + B *ᵥ x (t - τ)‖
        ≤ ‖A *ᵥ x t‖ + ‖B *ᵥ x (t - τ)‖ := norm_add_le _ _
      _ ≤ CA * ‖x t‖ + CB * ‖x (t - τ)‖ :=
          add_le_add (norm_mulVec_le_sum_abs A (x t)) (norm_mulVec_le_sum_abs B (x (t - τ)))
      _ ≤ CA * Mx + CB * Mx := by
          have hCA : 0 ≤ CA :=
            Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
          have hCB : 0 ≤ CB :=
            Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
          exact add_le_add (mul_le_mul_of_nonneg_left (hx_bound t ht0) hCA)
            (mul_le_mul_of_nonneg_left (hx_bound (t - τ) htτ) hCB)
      _ ≤ L := by dsimp only [L]; linarith
  have hx_lip : ∀ s t : ℝ, τ ≤ s → τ ≤ t → ‖x s - x t‖ ≤ L * ‖s - t‖ := by
    intro s t hs ht
    exact (convex_Ici τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hx.hasDerivWithinAt (hτ.trans hu)).mono (Set.Ici_subset_Ici.mpr hτ))
      hderiv_bound ht hs
  have hcont_norm : ContinuousOn (fun t : ℝ ↦ ‖x t‖ ^ 2) (Set.Ici 0) :=
    ((hx.continuousOn.mono (Set.Ici_subset_Ici.mpr (by linarith))).norm).pow 2
  have hint_norm_Icc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ ‖x t‖ ^ 2) volume a b := fun ha hab ↦
    (hcont_norm.mono
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc hab
  have hint_bound : ∀ T : ℝ, 0 ≤ T → ∫ t in (0 : ℝ)..T, ‖x t‖ ^ 2 ≤ V0 / ε := by
    intro T hT
    have hcont_V' : ContinuousOn (fun t : ℝ ↦
        Sum.elim (x t) (x (t - τ)) ⬝ᵥ (riccatiLMI A B P Q *ᵥ Sum.elim (x t) (x (t - τ))))
        (Set.Ici 0) := by
      have hx0 : ContinuousOn x (Set.Ici 0) :=
        hx.continuousOn.mono (Set.Ici_subset_Ici.mpr (by linarith))
      have hx_del : ContinuousOn (fun t : ℝ ↦ x (t - τ)) (Set.Ici 0) :=
        hx.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ by simp only [Set.mem_Ici] at ht ⊢; linarith
      have hcont_w : ContinuousOn (fun t : ℝ ↦ Sum.elim (x t) (x (t - τ))) (Set.Ici 0) := by
        rw [continuousOn_pi]
        rintro (i | j)
        · exact (continuous_apply i).comp_continuousOn hx0
        · exact (continuous_apply j).comp_continuousOn hx_del
      exact continuousOn_dotProduct_mulVec (riccatiLMI A B P Q) hcont_w
    have hpoint : ∀ t : ℝ, ε * ‖x t‖ ^ 2 ≤
        -(Sum.elim (x t) (x (t - τ)) ⬝ᵥ (riccatiLMI A B P Q *ᵥ Sum.elim (x t) (x (t - τ)))) := by
      intro t
      set w : n ⊕ n → ℝ := Sum.elim (x t) (x (t - τ))
      have hxw : ‖x t‖ ≤ ‖w‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
        intro i
        simpa [w] using norm_le_pi_norm w (Sum.inl i)
      have h1 : ε * ‖x t‖ ^ 2 ≤ ε * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hxw)) hε_pos.le
      have h2 : ε * ‖w‖ ^ 2 ≤ w ⬝ᵥ ((-riccatiLMI A B P Q) *ᵥ w) := hε w
      rw [Matrix.neg_mulVec, dotProduct_neg] at h2
      exact h1.trans h2
    have hV'_int : IntervalIntegrable (fun t : ℝ ↦
        Sum.elim (x t) (x (t - τ)) ⬝ᵥ (riccatiLMI A B P Q *ᵥ Sum.elim (x t) (x (t - τ))))
        volume 0 T :=
      (hcont_V'.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
    have hftc : ∫ t in (0 : ℝ)..T,
        -(Sum.elim (x t) (x (t - τ)) ⬝ᵥ (riccatiLMI A B P Q *ᵥ Sum.elim (x t) (x (t - τ)))) =
        V0 - lyapunovKrasovskii P Q τ x T := by
      have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
        (hV_cont.mono Set.Icc_subset_Ici_self)
        (fun t ht ↦ hasDerivAt_lyapunovKrasovskii hPsymm Q hτ hx ht.1) hV'_int
      rw [intervalIntegral.integral_neg, hftc0]
      dsimp only [V0]
      ring
    have hVT_nonneg : 0 ≤ lyapunovKrasovskii P Q τ x T :=
      lyapunovKrasovskii_nonneg hP.posSemidef hQ.posSemidef hτ x T
    have hint_le : ∫ t in (0 : ℝ)..T, ε * ‖x t‖ ^ 2 ≤ V0 := by
      calc ∫ t in (0 : ℝ)..T, ε * ‖x t‖ ^ 2
          ≤ ∫ t in (0 : ℝ)..T,
              -(Sum.elim (x t) (x (t - τ)) ⬝ᵥ
                (riccatiLMI A B P Q *ᵥ Sum.elim (x t) (x (t - τ)))) :=
            intervalIntegral.integral_mono_on hT
              ((hint_norm_Icc le_rfl hT).const_mul ε) hV'_int.neg fun t _ ↦ hpoint t
        _ = V0 - lyapunovKrasovskii P Q τ x T := hftc
        _ ≤ V0 := by linarith
    rw [intervalIntegral.integral_const_mul] at hint_le
    exact (le_div_iff₀' hε_pos).mpr hint_le
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro η hη
  by_contra hnot
  push Not at hnot
  set δ : ℝ := min 1 (η / (2 * L))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hη (by linarith))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_eta : δ ≤ η / (2 * L) := min_le_right _ _
  set c0 : ℝ := (η / 2) ^ 2 * δ
  have hc0_pos : 0 < c0 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((V0 / ε) / c0)
  have hpick : ∀ Bnd : ℝ, ∃ t : ℝ, Bnd ≤ t ∧ η ≤ ‖x t‖ := by
    intro Bnd
    obtain ⟨t, ht_ge, ht_norm⟩ := hnot Bnd
    exact ⟨t, ht_ge, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using ht_norm⟩
  let t : ℕ → ℝ := Nat.rec (Classical.choose (hpick τ))
    fun _ prev ↦ Classical.choose (hpick (prev + 1))
  have ht0_ge : τ ≤ t 0 := (Classical.choose_spec (hpick τ)).1
  have htk_step : ∀ k : ℕ, t k + 1 ≤ t (k + 1) := fun k ↦
    (Classical.choose_spec (hpick (t k + 1))).1
  have htk_norm : ∀ k : ℕ, η ≤ ‖x (t k)‖ := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hpick τ)).2
    | succ k => exact (Classical.choose_spec (hpick (t k + 1))).2
  have htk_ge_tau : ∀ k : ℕ, τ ≤ t k := by
    intro k
    induction k with
    | zero => exact ht0_ge
    | succ k ih => linarith [htk_step k]
  have htk_nonneg : ∀ k : ℕ, 0 ≤ t k := fun k ↦ hτ.trans (htk_ge_tau k)
  have htk_mono : Monotone t := monotone_nat_of_le_succ fun k ↦ by linarith [htk_step k]
  have hpiece : ∀ k : ℕ, c0 ≤ ∫ s in (t k)..(t k + δ), ‖x s‖ ^ 2 := by
    intro k
    have hlow : ∀ s ∈ Set.Icc (t k) (t k + δ), (η / 2) ^ 2 ≤ ‖x s‖ ^ 2 := by
      intro s hs
      have hs_ge_tau : τ ≤ s := (htk_ge_tau k).trans hs.1
      have hdist : ‖s - t k‖ ≤ δ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2]
      have hdiff : ‖x s - x (t k)‖ ≤ η / 2 := by
        calc ‖x s - x (t k)‖ ≤ L * ‖s - t k‖ := hx_lip s (t k) hs_ge_tau (htk_ge_tau k)
          _ ≤ L * δ := mul_le_mul_of_nonneg_left hdist hL_pos.le
          _ ≤ L * (η / (2 * L)) := mul_le_mul_of_nonneg_left hδ_le_eta hL_pos.le
          _ = η / 2 := by field_simp [hL_pos.ne']
      have hnorm_s : η / 2 ≤ ‖x s‖ := by
        have htri : ‖x (t k)‖ ≤ ‖x s‖ + ‖x s - x (t k)‖ := by
          simpa [norm_sub_rev, add_comm] using norm_le_norm_sub_add (x (t k)) (x s)
        linarith [htk_norm k]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
        exact hnorm_s)
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_const (μ := volume))
      (hint_norm_Icc (htk_nonneg k) (by linarith)) hlow
    simpa [c0, mul_comm] using hmono
  have hsum_int : ∀ m : ℕ, (m : ℝ) * c0 ≤ ∫ s in (t 0)..(t m), ‖x s‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h0m : t 0 ≤ t m := htk_mono (Nat.zero_le m)
      have hmδ : t m ≤ t m + δ := by linarith
      have hδm1 : t m + δ ≤ t (m + 1) := by linarith [htk_step m]
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_norm_Icc (htk_nonneg 0) h0m)
        (hint_norm_Icc (htk_nonneg m) (by linarith))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_norm_Icc (htk_nonneg m) hmδ)
        (hint_norm_Icc (by linarith [htk_nonneg m]) hδm1)
      have htail : 0 ≤ ∫ s in (t m + δ)..(t (m + 1)), ‖x s‖ ^ 2 :=
        intervalIntegral.integral_nonneg hδm1 fun s _ ↦ sq_nonneg _
      push_cast
      linarith [hpiece m]
  have ht0_nonneg : 0 ≤ t 0 := htk_nonneg 0
  have htN_nonneg : 0 ≤ t N := htk_nonneg N
  have htotal : (N : ℝ) * c0 ≤ V0 / ε := by
    have hsplit0 := intervalIntegral.integral_add_adjacent_intervals
      (hint_norm_Icc le_rfl ht0_nonneg)
      (hint_norm_Icc ht0_nonneg (htk_mono (Nat.zero_le N)))
    have hhead : 0 ≤ ∫ s in (0 : ℝ)..(t 0), ‖x s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht0_nonneg fun s _ ↦ sq_nonneg _
    linarith [hsum_int N, hint_bound (t N) htN_nonneg]
  have hN_lt : (V0 / ε) / c0 < (N : ℝ) := hN
  rw [div_lt_iff₀ hc0_pos] at hN_lt
  linarith

end DelaySystemAndLK

end Papers.arxiv_2609_06275
