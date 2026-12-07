module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Semenov, Alexander Fradkov, "A
   Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order
   Interactions", arXiv:2607.00091, https://arxiv.org/abs/2607.00091. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00091.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Uniform Derivative Separation and Hyperplane Neighborhood Exit Time

This module formalizes Lemmas `lem:sep` (`lem:derivative_separation_2`) and `lem:exit`
(`lem:exit_time_2`) of `main_34_.tex`:

1. **Uniform separation of derivatives** (`uniform_derivative_separation`): for every $\delta > 0$,
   there exists $c_\delta > 0$ such that for every initial state $x_0 \in K \setminus W_\delta$ and
   every unit normal $a \in S^{n-1}$, at least one Lie derivative $a \cdot L_f^{k-1} f(x_0)$
   ($1 \le k \le n$) has modulus at least $c_\delta$.
2. **Uniform exit time from hyperplane neighborhoods** (`uniform_exit_time`): for every
   $\delta > 0$ and $T_* > 0$, there exists $\varepsilon_* > 0$ such that for all
   $\varepsilon \le \varepsilon_*$, no trajectory starting in $K \setminus W_\delta$ can remain
   inside $U_\varepsilon(H)$ on an interval $[0, L]$ with $L > T_*$.
3. **Time-shifted uniform exit time** (`uniform_exit_time_from`): if $\Phi^{t_{\mathrm{entry}}}(x)
   \in K \setminus W_\delta$, then the trajectory cannot remain in $U_\varepsilon(H)$ throughout
   $[t_{\mathrm{entry}}, t_{\mathrm{entry}} + L]$ for $L > T_*$ and $\varepsilon \le \varepsilon_*$.

## Main declarations

- `Papers.arxiv_2607_00091.uniform_derivative_separation`: uniform lower bound on
  $\max_{1 \le k \le n} |a \cdot L_f^{k-1} f(x_0)|$ for $x_0 \in K \setminus W_\delta$ and
  $\|a\|_2 = 1$.
- `Papers.arxiv_2607_00091.uniform_exit_time`: uniform upper bound $T_*$ on continuous
  residence time in $U_\varepsilon(H)$ starting outside $W_\delta$.
- `Papers.arxiv_2607_00091.uniform_exit_time_from`: time-shifted exit-time bound from an
  arbitrary entry time $t_{\mathrm{entry}}$ with $\Phi^{t_{\mathrm{entry}}}(x) \notin W_\delta$.

## Source correspondence

Corresponds to `main_34_.tex` (Subsection "Dynamics outside
$W_\delta$"):

- Lemma 9: `uniform_derivative_separation`.
- Lemma 10: `uniform_exit_time`, `uniform_exit_time_from`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2607_00091

section SmoothnessAndCompactness

variable {n : ℕ}

private lemma contDiff_mvPolynomial_eval (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hcoord : ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ x i) :=
      contDiff_pi.mp contDiff_id i
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

private lemma contDiff_polyVecFieldEval (P : Fin n → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (polyVecFieldEval P) :=
  contDiff_pi.mpr fun i ↦ contDiff_mvPolynomial_eval (P i)

private lemma continuous_autonomousJet_poly (P : Fin n → MvPolynomial (Fin n) ℝ) (k : ℕ) :
    Continuous (ODE.autonomousJet (polyVecFieldEval P) k) :=
  (ODE.contDiff_autonomousJet_top (contDiff_polyVecFieldEval P) k).continuous

private lemma continuous_observabilityDet (P : Fin n → MvPolynomial (Fin n) ℝ) :
    Continuous (observabilityDet P) := by
  have hmat : Continuous (observabilityMatrix P) := by
    refine continuous_matrix fun i k ↦ ?_
    exact (continuous_apply i).comp (continuous_autonomousJet_poly P (k.1 + 1))
  exact hmat.matrix_det

private lemma isCompact_domain_sdiff_singularSublevel
    (sys : ConservativePolyODESystem n) (δ : ℝ) :
    IsCompact (sys.domain \ singularSublevel sys.polyField sys.domain δ) := by
  have heq :
      sys.domain \ singularSublevel sys.polyField sys.domain δ =
        sys.domain ∩ {x : Fin n → ℝ | δ ≤ |observabilityDet sys.polyField x|} := by
    ext x
    simp only [Set.mem_sdiff, mem_singularSublevel_iff, mem_inter_iff, mem_ofPred_eq, not_and,
      not_lt]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩⟩
  rw [heq]
  exact sys.isCompact_domain.inter_right
    (isClosed_le continuous_const (continuous_abs.comp (continuous_observabilityDet sys.polyField)))

private lemma isCompact_unitSphere (n : ℕ) :
    IsCompact {a : Fin n → ℝ | (∑ i : Fin n, a i ^ 2) = 1} := by
  have hclosed : IsClosed {a : Fin n → ℝ | (∑ i : Fin n, a i ^ 2) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hsub :
      {a : Fin n → ℝ | (∑ i : Fin n, a i ^ 2) = 1} ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    intro a ha
    have ha_eq : (∑ j : Fin n, a j ^ 2) = 1 := ha
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : a i ^ 2 ≤ ∑ j : Fin n, a j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (a i)]
  exact (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hclosed hsub

end SmoothnessAndCompactness

section UniformSeparation

variable {n : ℕ}

/-- **Uniform separation of derivatives** (`lem:sep` / `lem:derivative_separation_2`):
for every $\delta > 0$, there exists $c_\delta > 0$ such that for all $x_0 \in K \setminus W_\delta$
and all unit vectors $a \in \mathbb{R}^n$ ($\sum_i a_i^2 = 1$), at least one directional
derivative $a \cdot L_f^{k-1} f(x_0)$ ($1 \le k \le n$) has absolute value at least $c_\delta$. -/
theorem uniform_derivative_separation (sys : ConservativePolyODESystem n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c_δ > 0, ∀ {x₀ : Fin n → ℝ},
      x₀ ∈ sys.domain \ singularSublevel sys.polyField sys.domain δ →
      ∀ {a : Fin n → ℝ}, (∑ i : Fin n, a i ^ 2) = 1 →
        ∃ k : Fin n,
          c_δ ≤ |dotProduct a
            (ODE.autonomousJet (polyVecFieldEval sys.polyField) (k.1 + 1) x₀)| := by
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (sys.domain \ singularSublevel sys.polyField sys.domain δ) ×ˢ
      {a : Fin n → ℝ | (∑ i : Fin n, a i ^ 2) = 1}
  have hS_compact : IsCompact S :=
    (isCompact_domain_sdiff_singularSublevel sys δ).prod (isCompact_unitSphere n)
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, zero_lt_one, fun {x₀} hx₀ {a} ha ↦ ?_⟩
    exfalso
    exact Set.notMem_empty (x₀, a) (hS_empty ▸ ⟨hx₀, ha⟩)
  · obtain ⟨p₀, hp₀⟩ := hS_ne
    have : Nonempty (Fin n) := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have h0 : (∑ i : Fin n, p₀.2 i ^ 2) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ (hemp.false i).elim
      have hp0_eq : (∑ i : Fin n, p₀.2 i ^ 2) = 1 := hp₀.2
      linarith
    let Ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
      Finset.sup' Finset.univ (Finset.univ_nonempty (α := Fin n)) fun k : Fin n ↦
        |dotProduct p.2 (ODE.autonomousJet (polyVecFieldEval sys.polyField) (k.1 + 1) p.1)|
    have hΨ_cont : Continuous Ψ := by
      have hΨ_eq :
          Ψ = Finset.univ.sup' (Finset.univ_nonempty (α := Fin n))
            (fun (k : Fin n) (p : (Fin n → ℝ) × (Fin n → ℝ)) ↦
              |dotProduct p.2
                (ODE.autonomousJet (polyVecFieldEval sys.polyField) (k.1 + 1) p.1)|) := by
        ext p
        simp [Ψ]
      rw [hΨ_eq]
      refine Continuous.finset_sup' (Finset.univ_nonempty (α := Fin n)) fun k _ ↦ ?_
      have hjet_cont := continuous_autonomousJet_poly sys.polyField (k.1 + 1)
      fun_prop
    obtain ⟨p, hpS, hp_min⟩ := hS_compact.exists_isMinOn ⟨p₀, hp₀⟩ hΨ_cont.continuousOn
    have hc_pos : 0 < Ψ p := by
      by_contra hc_le
      push Not at hc_le
      have hcol_zero : ∀ k : Fin n,
          dotProduct p.2
            (ODE.autonomousJet (polyVecFieldEval sys.polyField) (k.1 + 1) p.1) = 0 := by
        intro k
        have hle :
            |dotProduct p.2 (ODE.autonomousJet (polyVecFieldEval sys.polyField) (k.1 + 1) p.1)| ≤
              Ψ p :=
          Finset.le_sup' (fun j : Fin n ↦
            |dotProduct p.2 (ODE.autonomousJet (polyVecFieldEval sys.polyField) (j.1 + 1) p.1)|)
            (Finset.mem_univ k)
        exact abs_nonpos_iff.mp (hle.trans hc_le)
      have hmul : (observabilityMatrix sys.polyField p.1)ᵀ *ᵥ p.2 = 0 := by
        ext k
        simp only [Matrix.mulVec, Matrix.transpose_apply, observabilityMatrix_apply, Pi.zero_apply]
        simpa [dotProduct, mul_comm] using hcol_zero k
      have hdet_ne : observabilityDet sys.polyField p.1 ≠ 0 := by
        have hx_in : p.1 ∈ sys.domain := hpS.1.1
        have hx_not : p.1 ∉ singularSublevel sys.polyField sys.domain δ := hpS.1.2
        rw [mem_singularSublevel_iff, not_and, not_lt] at hx_not
        have hge : δ ≤ |observabilityDet sys.polyField p.1| := hx_not hx_in
        exact abs_pos.mp (hδ.trans_le hge)
      have hdetT_ne : (observabilityMatrix sys.polyField p.1)ᵀ.det ≠ 0 := by
        rw [Matrix.det_transpose]
        exact hdet_ne
      have hp2_zero : p.2 = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT_ne hmul
      have hsum_zero : (∑ i : Fin n, p.2 i ^ 2) = 0 := by simp [hp2_zero]
      have hpS_eq : (∑ i : Fin n, p.2 i ^ 2) = 1 := hpS.2
      linarith
    refine ⟨Ψ p, hc_pos, fun {x₀} hx₀ {a} ha ↦ ?_⟩
    have hle : Ψ p ≤ Ψ (x₀, a) := hp_min ⟨hx₀, ha⟩
    obtain ⟨k, _, hk⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp hle
    exact ⟨k, hk⟩

end UniformSeparation

section ExitTime

variable {n : ℕ}

private lemma abs_dotProduct_le_of_sum_sq_eq_one {a v : Fin n → ℝ}
    (ha : (∑ i : Fin n, a i ^ 2) = 1) :
    |dotProduct a v| ≤ (n : ℝ) * ‖v‖ := by
  have ha_le : ∀ i : Fin n, |a i| ≤ 1 := by
    intro i
    have hle : a i ^ 2 ≤ ∑ j : Fin n, a j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)
    nlinarith [sq_abs (a i)]
  calc
    |dotProduct a v| = |∑ i : Fin n, a i * v i| := rfl
    _ ≤ ∑ i : Fin n, |a i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |a i| * |v i| := by
      refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ _i : Fin n, 1 * ‖v‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul (ha_le i) ?_ (abs_nonneg _) zero_le_one
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm v i
    _ = (n : ℝ) * ‖v‖ := by simp

private lemma exists_uniform_jet_bound (sys : ConservativePolyODESystem n) :
    ∃ M > 0, ∀ m ≤ n, ∀ y ∈ sys.domain,
      ‖ODE.autonomousJet (polyVecFieldEval sys.polyField) (m + 1) y‖ ≤ M := by
  have hbdd : ∀ r : Fin (n + 1),
      ∃ b : ℝ, ∀ y ∈ sys.domain,
        ‖ODE.autonomousJet (polyVecFieldEval sys.polyField) (r.1 + 1) y‖ ≤ b := by
    intro r
    have hcont : Continuous fun y : Fin n → ℝ ↦
        ‖ODE.autonomousJet (polyVecFieldEval sys.polyField) (r.1 + 1) y‖ :=
      (continuous_autonomousJet_poly sys.polyField (r.1 + 1)).norm
    obtain ⟨b, hb⟩ := (sys.isCompact_domain.image hcont).bddAbove
    exact ⟨b, fun y hy ↦ hb (mem_image_of_mem _ hy)⟩
  choose b hb using hbdd
  let M : ℝ := max 1 (Finset.sup' Finset.univ Finset.univ_nonempty b)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m hm y hy ↦ ?_⟩
  let r : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  calc
    ‖ODE.autonomousJet (polyVecFieldEval sys.polyField) (m + 1) y‖
        ≤ b r := hb r y hy
    _ ≤ Finset.sup' Finset.univ Finset.univ_nonempty b :=
          Finset.le_sup' b (Finset.mem_univ r)
    _ ≤ M := le_max_right _ _

private noncomputable def dotLinearMap (a : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, a i • ContinuousLinearMap.proj (R := ℝ) i

private lemma dotLinearMap_apply (a v : Fin n → ℝ) :
    dotLinearMap a v = dotProduct a v := by
  simp [dotLinearMap, dotProduct]

private lemma iteratedDeriv_hyperplane_flow (sys : ConservativePolyODESystem n)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ sys.domain) (a : Fin n → ℝ) (b : ℝ) :
    ∀ (r : ℕ) (t : ℝ),
      iteratedDeriv (r + 1) (fun s ↦ dotProduct a (sys.flow s x₀) + b) t =
        dotProduct a (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 1) (sys.flow t x₀))
  | 0, t => by
    have hderiv :
        HasDerivAt (fun s ↦ dotLinearMap a (sys.flow s x₀) + b)
          (dotLinearMap a (polyVecFieldEval sys.polyField (sys.flow t x₀))) t :=
      ((dotLinearMap a).hasFDerivAt.comp_hasDerivAt t (sys.hasDerivAt_flow x₀ hx₀ t)).add_const b
    have hfun : (fun s ↦ dotProduct a (sys.flow s x₀) + b) =
        fun s ↦ dotLinearMap a (sys.flow s x₀) + b := by
      ext s
      rw [dotLinearMap_apply]
    rw [iteratedDeriv_one, hfun, hderiv.deriv, dotLinearMap_apply, ODE.autonomousJet_one]
  | r + 1, t => by
    have ih_fun :
        iteratedDeriv (r + 1) (fun s ↦ dotProduct a (sys.flow s x₀) + b) =
          fun s ↦ dotLinearMap a
            (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 1) (sys.flow s x₀)) := by
      ext s
      rw [iteratedDeriv_hyperplane_flow sys hx₀ a b r s, dotLinearMap_apply]
    have hcd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω) (polyVecFieldEval sys.polyField) :=
      (contDiff_polyVecFieldEval sys.polyField).of_le le_top
    have hdiff :
        DifferentiableAt ℝ (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 1))
          (sys.flow t x₀) :=
      (ODE.differentiable_autonomousJet hcd) (sys.flow t x₀)
    have hjet :
        HasDerivAt
          (fun s ↦ ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 1) (sys.flow s x₀))
          (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 2) (sys.flow t x₀)) t :=
      ODE.hasDerivAt_autonomousJet_comp (sys.hasDerivAt_flow x₀ hx₀ t) hdiff
    have hderiv :
        HasDerivAt
          (fun s ↦ dotLinearMap a
            (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 1) (sys.flow s x₀)))
          (dotLinearMap a
            (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 2) (sys.flow t x₀))) t :=
      (dotLinearMap a).hasFDerivAt.comp_hasDerivAt t hjet
    rw [iteratedDeriv_succ, ih_fun, hderiv.deriv, dotLinearMap_apply]

private lemma hasDerivAt_iteratedDeriv_hyperplane_flow (sys : ConservativePolyODESystem n)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ sys.domain) (a : Fin n → ℝ) (b : ℝ) :
    ∀ (m : ℕ) (t : ℝ),
      HasDerivAt (iteratedDeriv m (fun s ↦ dotProduct a (sys.flow s x₀) + b))
        (iteratedDeriv (m + 1) (fun s ↦ dotProduct a (sys.flow s x₀) + b) t) t
  | 0, t => by
    have hderiv :
        HasDerivAt (fun s ↦ dotLinearMap a (sys.flow s x₀) + b)
          (dotLinearMap a (polyVecFieldEval sys.polyField (sys.flow t x₀))) t :=
      ((dotLinearMap a).hasFDerivAt.comp_hasDerivAt t (sys.hasDerivAt_flow x₀ hx₀ t)).add_const b
    have hfun : (fun s ↦ dotProduct a (sys.flow s x₀) + b) =
        fun s ↦ dotLinearMap a (sys.flow s x₀) + b := by
      ext s
      rw [dotLinearMap_apply]
    rw [iteratedDeriv_zero, iteratedDeriv_hyperplane_flow sys hx₀ a b 0 t, hfun,
      ← dotLinearMap_apply, ODE.autonomousJet_one]
    exact hderiv
  | r + 1, t => by
    have ih_fun :
        iteratedDeriv (r + 1) (fun s ↦ dotProduct a (sys.flow s x₀) + b) =
          fun s ↦ dotLinearMap a
            (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 1) (sys.flow s x₀)) := by
      ext s
      rw [iteratedDeriv_hyperplane_flow sys hx₀ a b r s, dotLinearMap_apply]
    have hcd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω) (polyVecFieldEval sys.polyField) :=
      (contDiff_polyVecFieldEval sys.polyField).of_le le_top
    have hdiff :
        DifferentiableAt ℝ (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 1))
          (sys.flow t x₀) :=
      (ODE.differentiable_autonomousJet hcd) (sys.flow t x₀)
    have hjet :
        HasDerivAt
          (fun s ↦ ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 1) (sys.flow s x₀))
          (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 2) (sys.flow t x₀)) t :=
      ODE.hasDerivAt_autonomousJet_comp (sys.hasDerivAt_flow x₀ hx₀ t) hdiff
    have hderiv :
        HasDerivAt
          (fun s ↦ dotLinearMap a
            (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 1) (sys.flow s x₀)))
          (dotLinearMap a
            (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 2) (sys.flow t x₀))) t :=
      (dotLinearMap a).hasFDerivAt.comp_hasDerivAt t hjet
    rw [ih_fun, iteratedDeriv_hyperplane_flow sys hx₀ a b (r + 1) t, ← dotLinearMap_apply]
    exact hderiv

private lemma descent_step {f0 f1 f2 : ℝ → ℝ} {B C h t₁ : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hh_pos : 0 < h) (hh_le : h ≤ C / (2 * B))
    (hf0 : ∀ t, HasDerivAt f0 (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hf2 : ∀ t, |f2 t| ≤ B)
    (ht1 : C ≤ |f1 t₁|) :
    ∃ t₀ ∈ Icc t₁ (t₁ + h), (C * h) / 4 ≤ |f0 t₀| := by
  have hvar : ∀ s ∈ Icc t₁ (t₁ + h), |f1 s - f1 t₁| ≤ C / 2 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · simp only [sub_self, abs_zero]
      positivity
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f1 f2 hlt
        (fun x _ ↦ (hf1 x).continuousAt.continuousWithinAt) (fun x _ ↦ hf1 x)
      have hdiff_eq : f1 s - f1 t₁ = f2 c * (s - t₁) := by
        rw [hc]
        field_simp [(sub_pos.mpr hlt).ne']
      calc
        |f1 s - f1 t₁| = |f2 c| * (s - t₁) := by
          rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        _ ≤ B * h := mul_le_mul (hf2 c) (by linarith [hs.2]) (sub_nonneg.mpr hs.1) hB.le
        _ ≤ B * (C / (2 * B)) := mul_le_mul_of_nonneg_left hh_le hB.le
        _ = C / 2 := by field_simp [hB.ne']
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope f0 f1 (a := t₁) (b := t₁ + h) (by linarith)
      (fun x _ ↦ (hf0 x).continuousAt.continuousWithinAt) (fun x _ ↦ hf0 x)
  have hf0_diff : f0 (t₁ + h) - f0 t₁ = f1 ξ * h := by
    rw [hslope]
    field_simp [hh_pos.ne']
    ring
  have hξ_var : |f1 ξ - f1 t₁| ≤ C / 2 := hvar ξ ⟨hξ.1.le, hξ.2.le⟩
  rcases le_total 0 (f1 t₁) with hpos | hneg
  · have hf1_ge : C ≤ f1 t₁ := by rwa [abs_of_nonneg hpos] at ht1
    have hξ_ge : C / 2 ≤ f1 ξ := by
      have := (abs_le.mp hξ_var).1
      linarith
    have hinc : (C * h) / 2 ≤ f0 (t₁ + h) - f0 t₁ := by
      rw [hf0_diff]
      nlinarith
    rcases lt_or_ge |f0 t₁| ((C * h) / 4) with h0 | h0
    · refine ⟨t₁ + h, ⟨by linarith, le_rfl⟩, ?_⟩
      have hf0_gt : -((C * h) / 4) < f0 t₁ := (abs_lt.mp h0).1
      have hf0_hi : (C * h) / 4 ≤ f0 (t₁ + h) := by linarith
      exact hf0_hi.trans (le_abs_self _)
    · exact ⟨t₁, ⟨le_rfl, by linarith⟩, h0⟩
  · have hf1_le : f1 t₁ ≤ -C := by
      rw [abs_of_nonpos hneg] at ht1
      linarith
    have hξ_le : f1 ξ ≤ -(C / 2) := by
      have := (abs_le.mp hξ_var).2
      linarith
    have hdec : f0 (t₁ + h) - f0 t₁ ≤ -((C * h) / 2) := by
      rw [hf0_diff]
      nlinarith
    rcases lt_or_ge |f0 t₁| ((C * h) / 4) with h0 | h0
    · refine ⟨t₁ + h, ⟨by linarith, le_rfl⟩, ?_⟩
      have hf0_lt : f0 t₁ < (C * h) / 4 := (abs_lt.mp h0).2
      have hf0_lo : f0 (t₁ + h) ≤ -((C * h) / 4) := by linarith
      have habs : (C * h) / 4 ≤ -f0 (t₁ + h) := by linarith
      exact habs.trans (neg_le_abs _)
    · exact ⟨t₁, ⟨le_rfl, by linarith⟩, h0⟩

private noncomputable def descentAmp (B T_star c_δ : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => c_δ
  | j + 1 =>
    let d := descentAmp B T_star c_δ n j
    let h := min (d / (2 * B)) (T_star / ((max n 1 : ℕ) : ℝ))
    (d * h) / 4

private lemma descentAmp_pos {B T_star c_δ : ℝ} (hB : 0 < B) (hT : 0 < T_star) (hc : 0 < c_δ)
    (n j : ℕ) : 0 < descentAmp B T_star c_δ n j := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    dsimp only [descentAmp]
    have hmax : (0 : ℝ) < ((max n 1 : ℕ) : ℝ) := by positivity
    have hh : 0 < min (descentAmp B T_star c_δ n j / (2 * B))
        (T_star / ((max n 1 : ℕ) : ℝ)) :=
      lt_min (div_pos ih (by positivity)) (div_pos hT hmax)
    positivity

private lemma descent_induction {g : ℝ → ℝ} {B T_star c_δ : ℝ} {n : ℕ}
    (hB : 0 < B) (hT : 0 < T_star) (hc : 0 < c_δ)
    (hg_deriv : ∀ m t, HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g t) t)
    (hg_bound : ∀ r ≤ n, ∀ t, |iteratedDeriv (r + 1) g t| ≤ B) :
    ∀ (r m : ℕ), r ≤ n →
      (∃ t_r ∈ Icc (0 : ℝ) ((m : ℝ) * (T_star / ((max n 1 : ℕ) : ℝ))),
        descentAmp B T_star c_δ n m ≤ |iteratedDeriv r g t_r|) →
      ∃ t₀ ∈ Icc (0 : ℝ) (((m + r : ℕ) : ℝ) * (T_star / ((max n 1 : ℕ) : ℝ))),
        descentAmp B T_star c_δ n (m + r) ≤ |iteratedDeriv 0 g t₀|
  | 0, m, _, ⟨t_r, ht_r, hamp⟩ => by
    simpa only [add_zero] using ⟨t_r, ht_r, hamp⟩
  | r + 1, m, hrn, ⟨t_r, ht_r, hamp⟩ => by
    let τ : ℝ := T_star / ((max n 1 : ℕ) : ℝ)
    let d : ℝ := descentAmp B T_star c_δ n m
    let h : ℝ := min (d / (2 * B)) τ
    have hmax : (0 : ℝ) < ((max n 1 : ℕ) : ℝ) := by positivity
    have hτ_pos : 0 < τ := div_pos hT hmax
    have hd_pos : 0 < d := descentAmp_pos hB hT hc n m
    have hh_pos : 0 < h := lt_min (div_pos hd_pos (by positivity)) hτ_pos
    obtain ⟨t_next, ht_next, hamp_next⟩ :=
      descent_step hB hd_pos hh_pos (min_le_left _ _)
        (hg_deriv r) (hg_deriv (r + 1)) (hg_bound (r + 1) hrn) hamp
    have ht_next_mem : t_next ∈ Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * τ) := by
      refine ⟨ht_r.1.trans ht_next.1, ?_⟩
      calc
        t_next ≤ t_r + h := ht_next.2
        _ ≤ (m : ℝ) * τ + τ := add_le_add ht_r.2 (min_le_right _ _)
        _ = ((m + 1 : ℕ) : ℝ) * τ := by push_cast; ring
    have hrec := descent_induction hB hT hc hg_deriv hg_bound r (m + 1) (Nat.le_of_succ_le hrn)
      ⟨t_next, ht_next_mem, hamp_next⟩
    rwa [show m + 1 + r = m + (r + 1) by omega] at hrec

/-- **Uniform exit time from hyperplane neighborhoods** (`lem:exit` / `lem:exit_time_2`):
for every $\delta > 0$ and $T_* > 0$, there exists $\varepsilon_* > 0$ such that for all
$\varepsilon \le \varepsilon_*$, no trajectory starting at $x_0 \in K \setminus W_\delta$ can remain
continuously inside $U_\varepsilon(H)$ on an interval $[0, L]$ with $L > T_*$. -/
theorem uniform_exit_time (sys : ConservativePolyODESystem n)
    {δ : ℝ} (hδ : 0 < δ) {T_star : ℝ} (hT : 0 < T_star) :
    ∃ ε_star > 0, ∀ {ε : ℝ}, ε ≤ ε_star →
      ∀ {x₀ : Fin n → ℝ},
        x₀ ∈ sys.domain \ singularSublevel sys.polyField sys.domain δ →
        ∀ {a : Fin n → ℝ}, (∑ i : Fin n, a i ^ 2) = 1 → ∀ (b : ℝ) {L : ℝ}, T_star < L →
          ¬ ∀ t ∈ Icc (0 : ℝ) L, sys.flow t x₀ ∈ hyperplaneNbhd sys.domain a b ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun {ε} _ {x₀} _ {a} ha _ {L} _ _ ↦ ?_⟩
    simp at ha
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    obtain ⟨c_δ, hc_δ, hsep⟩ := uniform_derivative_separation sys hδ
    obtain ⟨M, hM_pos, hM_bound⟩ := exists_uniform_jet_bound sys
    let B : ℝ := (n : ℝ) * M + 1
    have hB : 0 < B := by positivity
    let ε_star : ℝ :=
      Finset.inf' Finset.univ Finset.univ_nonempty fun k : Fin n ↦
        descentAmp B T_star c_δ n (k.1 + 1)
    have hε_star : 0 < ε_star := by
      rw [Finset.lt_inf'_iff]
      intro k _
      exact descentAmp_pos hB hT hc_δ n (k.1 + 1)
    refine ⟨ε_star, hε_star, fun {ε} hε {x₀} hx₀ {a} ha b {L} hL hall ↦ ?_⟩
    obtain ⟨k, hk⟩ := hsep hx₀ ha
    let g : ℝ → ℝ := fun s ↦ dotProduct a (sys.flow s x₀) + b
    have hg_bound : ∀ r ≤ n, ∀ t : ℝ, |iteratedDeriv (r + 1) g t| ≤ B := by
      intro r hrn t
      rw [iteratedDeriv_hyperplane_flow sys hx₀.1 a b r t]
      have hflow_mem : sys.flow t x₀ ∈ sys.domain := sys.mapsTo_flow t hx₀.1
      calc
        |dotProduct a (ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 1)
            (sys.flow t x₀))|
            ≤ (n : ℝ) *
                ‖ODE.autonomousJet (polyVecFieldEval sys.polyField) (r + 1) (sys.flow t x₀)‖ :=
              abs_dotProduct_le_of_sum_sq_eq_one ha
        _ ≤ (n : ℝ) * M :=
              mul_le_mul_of_nonneg_left (hM_bound r hrn _ hflow_mem) (Nat.cast_nonneg n)
        _ ≤ B := by dsimp only [B]; linarith
    have hk_init :
        descentAmp B T_star c_δ n 0 ≤ |iteratedDeriv (k.1 + 1) g 0| := by
      dsimp only [descentAmp]
      rw [iteratedDeriv_hyperplane_flow sys hx₀.1 a b k.1 0, sys.flow_zero]
      exact hk
    have h0_mem :
        (0 : ℝ) ∈ Icc (0 : ℝ) ((0 : ℕ) * (T_star / ((max n 1 : ℕ) : ℝ))) := by
      simp
    obtain ⟨t₀, ht₀_mem, ht₀_amp⟩ :=
      descent_induction hB hT hc_δ (hasDerivAt_iteratedDeriv_hyperplane_flow sys hx₀.1 a b)
        hg_bound (k.1 + 1) 0 k.2 ⟨0, h0_mem, hk_init⟩
    have hmax_eq : max n 1 = n := Nat.max_eq_left hn
    have ht₀_le_T : t₀ ≤ T_star := by
      have h1 : t₀ ≤ (((0 + (k.1 + 1) : ℕ) : ℝ) * (T_star / ((max n 1 : ℕ) : ℝ))) := ht₀_mem.2
      rw [zero_add, hmax_eq] at h1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr k.2
      calc
        t₀ ≤ ((k.1 + 1 : ℕ) : ℝ) * (T_star / (n : ℝ)) := h1
        _ ≤ (n : ℝ) * (T_star / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hk_le (div_nonneg hT.le hn_pos.le)
        _ = T_star := mul_div_cancel₀ T_star hn_pos.ne'
    have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) L := ⟨ht₀_mem.1, ht₀_le_T.trans hL.le⟩
    have hnbhd := (mem_hyperplaneNbhd_iff sys.domain a b ε _).mp (hall t₀ ht₀_Icc)
    rw [zero_add, iteratedDeriv_zero] at ht₀_amp
    have hε_le : ε_star ≤ |g t₀| := by
      have hinf : ε_star ≤ descentAmp B T_star c_δ n (k.1 + 1) :=
        Finset.inf'_le (fun j : Fin n ↦ descentAmp B T_star c_δ n (j.1 + 1)) (Finset.mem_univ k)
      exact hinf.trans ht₀_amp
    linarith [hnbhd.2]

/-- **Time-shifted uniform exit time** (`lem:exit` / `lem:exit_time_2`):
if $\Phi^{t_{\mathrm{entry}}}(x) \in K \setminus W_\delta$, then for every $\varepsilon \le
\varepsilon_*$ and every $L > T_*$, the trajectory cannot remain inside $U_\varepsilon(H)$
throughout $[t_{\mathrm{entry}}, t_{\mathrm{entry}} + L]$. -/
theorem uniform_exit_time_from (sys : ConservativePolyODESystem n)
    {δ : ℝ} (hδ : 0 < δ) {T_star : ℝ} (hT : 0 < T_star) :
    ∃ ε_star > 0, ∀ {ε : ℝ}, ε ≤ ε_star →
      ∀ {x : Fin n → ℝ} {t_entry : ℝ},
        sys.flow t_entry x ∈ sys.domain \ singularSublevel sys.polyField sys.domain δ →
        ∀ {a : Fin n → ℝ}, (∑ i : Fin n, a i ^ 2) = 1 → ∀ (b : ℝ) {L : ℝ}, T_star < L →
          ¬ ∀ t ∈ Icc t_entry (t_entry + L), sys.flow t x ∈ hyperplaneNbhd sys.domain a b ε := by
  obtain ⟨ε_star, hε_star, hexit⟩ := uniform_exit_time sys hδ hT
  refine ⟨ε_star, hε_star, fun {ε} hε {x} {t_entry} hx_entry {a} ha b {L} hL hall ↦ ?_⟩
  apply hexit hε hx_entry ha b hL
  intro s hs
  have ht_mem : t_entry + s ∈ Icc t_entry (t_entry + L) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [← sys.flow_add t_entry s x]
  exact hall (t_entry + s) ht_mem

end ExitTime

end Papers.arxiv_2607_00091
