module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherwin Kouchekian, Razvan Teodorescu, "The
   Lagrangian and symplectic structures of the Kuramoto oscillator model", arXiv:2601.00113
   (v2), https://arxiv.org/abs/2601.00113. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.Kuramoto.Network
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Angular Kuramoto Model: Phase-Locking Bounds and Second-Order Potential

This module formalizes Sections 2.1 and 2.2.1 of Kouchekian and Teodorescu
(`arXiv:2601.00113v2`), covering the angular Kuramoto equations (`eq_1`), phase-locking
conditions (`eq_2`–`eq_4`), the critical and synchronization coupling thresholds (`lambdaC`,
`lambdaS`), the $N = 2$ reduction, and the variational analysis of the second-order
differentiated Kuramoto system (`eq_5`–`eq_8`).

## Main declarations

- `Papers.arxiv_2601_00113.kuramotoRHS`: angular Kuramoto right-hand side `F_j(θ)` bridged to
  `Dynamics.kuramotoNetworkRHS`.
- `Papers.arxiv_2601_00113.IsKuramotoSolution`: ODE trajectory satisfying `θ̇_j = F_j(θ)`.
- `Papers.arxiv_2601_00113.IsPhaseLockedAt`, `lambdaC`, `lambdaS`: phase-locking predicate and
  coupling thresholds.
- `Papers.arxiv_2601_00113.kuramotoSecondOrderRHS`, `kuramotoEnergyPotential`: second-order
  acceleration `eq_5` and its exact scalar potential `Φ(θ) = (1/2) ∑_k F_k(θ)^2`.
- `Papers.arxiv_2601_00113.partial_kuramotoEnergyPotential_eq_secondOrderRHS`: proof that
  `∂Φ/∂θ_j` equals `kuramotoSecondOrderRHS`, showing `eq_5` admits the exact potential `Φ` and
  symmetric mixed partials, contradicting `eq_8`.

## Source correspondence

- `eq_1`–`eq_4`: `Kuramoto_Lagrangian_ArXiv_upload_v_02.tex`, Section 2.1 (`L92`–`L148`).
- `eq_5`–`eq_8`: `Kuramoto_Lagrangian_ArXiv_upload_v_02.tex`, Section 2.2.1 (`L155`–`L226`).

## Formalization notes

In Section 2.2.1 (`eq_8`, `L185`–`L226`), the paper claims that the second-order differentiated
Kuramoto system `θ̈ = D F(θ) · F(θ)` fails integrability (`∂²Φ/∂θ_j∂θ_q ≠ ∂²Φ/∂θ_q∂θ_j`). In
fact, the Kuramoto vector field `F = ∇V` already has symmetric Jacobian
(`∂F_j/∂θ_k = ∂F_k/∂θ_j`), so `Φ(θ) = (1/2) ∑_k F_k(θ)^2` is globally $C^\infty$ with
`∇Φ = eq_7` and symmetric mixed partials; `eq_8` omits diagonal contributions when
differentiating `eq_7`.
-/

@[expose] public section

namespace Papers.arxiv_2601_00113

open Finset PaperLib

section AngularModel

/-- The angular Kuramoto vector field `F_j(θ) = ω_j + (λ / N) ∑_k sin(θ_k - θ_j)`. -/
noncomputable def kuramotoRHS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  ω j + (lam / N) * ∑ k : Fin N, Real.sin (θ k - θ j)

theorem kuramotoRHS_def (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : Fin N → ℝ) (j : Fin N) :
    kuramotoRHS N ω lam θ j = ω j + (lam / N) * ∑ k : Fin N, Real.sin (θ k - θ j) :=
  rfl

/-- Bridge between the all-to-all Kuramoto vector field and the canonical
`Dynamics.kuramotoNetworkRHS` carrier on the complete graph `⊤`. -/
theorem kuramotoRHS_eq_kuramotoNetworkRHS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    kuramotoRHS N ω lam θ j =
      Dynamics.kuramotoNetworkRHS (⊤ : SimpleGraph (Fin N)) ω (fun _ _ ↦ lam / N) θ j := by
  rw [kuramotoRHS_def, Dynamics.kuramotoNetworkRHS_eq_sum_adj]
  simp only [SimpleGraph.neighborFinset_def]
  have hsum : (∑ k : Fin N, Real.sin (θ k - θ j)) =
      -∑ k ∈ Finset.univ.filter (fun k ↦ j ≠ k), Real.sin (θ j - θ k) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ j ≠ k)]
    have hdiag : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬j ≠ k), Real.sin (θ k - θ j) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hk
      subst hk
      simp
    rw [hdiag, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.sin_neg, neg_sub]
  have hfin : ((⊤ : SimpleGraph (Fin N)).neighborSet j).toFinset =
      Finset.univ.filter (fun k ↦ j ≠ k) := by
    ext k
    simp [ne_comm]
  rw [hsum, hfin, ← Finset.mul_sum]
  ring

/-- A differentiable trajectory `θ : ℝ → Fin N → ℝ` solves the Kuramoto ODE (`eq_1`). -/
def IsKuramotoSolution (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t (j : Fin N), HasDerivAt (fun s ↦ θ s j) (kuramotoRHS N ω lam (θ t) j) t

@[simp]
theorem isKuramotoSolution_iff (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : ℝ → Fin N → ℝ) :
    IsKuramotoSolution N ω lam θ ↔
      ∀ t (j : Fin N), HasDerivAt (fun s ↦ θ s j) (kuramotoRHS N ω lam (θ t) j) t :=
  Iff.rfl

/-- Two oscillators `j` and `ℓ` are phase-locked when their instantaneous velocities coincide
(`eq_2`). -/
def IsPhaseLockedAt (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : Fin N → ℝ) (j l : Fin N) : Prop :=
  kuramotoRHS N ω lam θ j = kuramotoRHS N ω lam θ l

@[simp]
theorem isPhaseLockedAt_iff (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : Fin N → ℝ) (j l : Fin N) :
    IsPhaseLockedAt N ω lam θ j l ↔ kuramotoRHS N ω lam θ j = kuramotoRHS N ω lam θ l :=
  Iff.rfl

/-- Two oscillators on an ODE trajectory are phase-locked identically in time iff their phase
difference `Δ_{jℓ}(t) = θ_j(t) - θ_ℓ(t)` is constant (`eq_2` prose). -/
theorem phase_diff_const_iff_isPhaseLockedAt {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {θ : ℝ → Fin N → ℝ} (hθ : IsKuramotoSolution N ω lam θ) (j l : Fin N) :
    (∀ t₁ t₂ : ℝ, θ t₁ j - θ t₁ l = θ t₂ j - θ t₂ l) ↔
      ∀ t : ℝ, IsPhaseLockedAt N ω lam (θ t) j l := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ θ s j - θ s l)
      (kuramotoRHS N ω lam (θ t) j - kuramotoRHS N ω lam (θ t) l) t :=
    fun t ↦ (hθ t j).sub (hθ t l)
  constructor
  · intro hconst t
    have hfun : (fun s ↦ θ s j - θ s l) = fun _ ↦ θ 0 j - θ 0 l := by
      funext s
      exact hconst s 0
    have h0 : HasDerivAt (fun s ↦ θ s j - θ s l) 0 t := by
      rw [hfun]
      exact hasDerivAt_const t _
    exact sub_eq_zero.mp ((hderiv t).unique h0)
  · intro hlock t₁ t₂
    have hzero : ∀ t : ℝ, deriv (fun s ↦ θ s j - θ s l) t = 0 := fun t ↦ by
      rw [(hderiv t).deriv, sub_eq_zero.mpr (hlock t)]
    have hdiff : Differentiable ℝ (fun s ↦ θ s j - θ s l) :=
      fun t ↦ (hderiv t).differentiableAt
    exact is_const_of_deriv_eq_zero hdiff hzero t₁ t₂

/-- Two phase-locked oscillators with distinct natural frequencies (`ω j ≠ ω l`) cannot have
coincident phases (`eq_3`). -/
theorem phase_ne_of_isPhaseLockedAt {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ} {θ : Fin N → ℝ}
    {j l : Fin N} (hlock : IsPhaseLockedAt N ω lam θ j l) (hω : ω j ≠ ω l) :
    θ j ≠ θ l := by
  intro hEq
  apply hω
  have hrhs := hlock
  simp only [isPhaseLockedAt_iff, kuramotoRHS_def, hEq] at hrhs
  linarith

/-- Necessary algebraic identity for phase locking (`eq_4` LHS). -/
theorem freq_diff_eq_of_isPhaseLockedAt {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ} {θ : Fin N → ℝ}
    {j l : Fin N} (hlock : IsPhaseLockedAt N ω lam θ j l) :
    ω j - ω l =
      lam * ((∑ k : Fin N, (Real.sin (θ k - θ l) - Real.sin (θ k - θ j))) / N) := by
  have hrhs : ω j + (lam / N) * ∑ k : Fin N, Real.sin (θ k - θ j) =
      ω l + (lam / N) * ∑ k : Fin N, Real.sin (θ k - θ l) := hlock
  have hsub : ω j - ω l =
      (lam / N) * (∑ k : Fin N, Real.sin (θ k - θ l) - ∑ k : Fin N, Real.sin (θ k - θ j)) := by
    linarith
  rw [hsub, ← Finset.sum_sub_distrib]
  ring

/-- Necessary coupling bound for two distinct oscillators (`j ≠ l`) to phase-lock (`eq_4`).
When `N ≥ 2`, the `k = j` and `k = l` terms satisfy
`sin(θ_j - θ_l) - sin(0) + (sin(0) - sin(θ_l - θ_j)) = 2 sin(θ_j - θ_l)` with `|·| ≤ 2`,
while each of the remaining `N - 2` terms contributes at most `2`, giving total bound
`2 + 2(N - 2) = 2(N - 1)`. -/
theorem coupling_ge_of_isPhaseLockedAt {N : ℕ} (hN : 2 ≤ N) {ω : Fin N → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) {θ : Fin N → ℝ} {j l : Fin N} (hjl : j ≠ l)
    (hlock : IsPhaseLockedAt N ω lam θ j l) :
    (N : ℝ) * |ω j - ω l| / (2 * ((N : ℝ) - 1)) ≤ lam := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hN)
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hid := freq_diff_eq_of_isPhaseLockedAt hlock
  have hsum_bound : |∑ k : Fin N, (Real.sin (θ k - θ l) - Real.sin (θ k - θ j))| ≤
      2 * ((N : ℝ) - 1) := by
    let g : Fin N → ℝ := fun k ↦ Real.sin (θ k - θ l) - Real.sin (θ k - θ j)
    have hsplit : ∑ k : Fin N, g k =
        (g j + g l) + ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l), g k := by
      have hpair : ∑ k ∈ ({j, l} : Finset (Fin N)), g k = g j + g l := by
        rw [Finset.sum_pair hjl]
      rw [← hpair, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k = j ∨ k = l)]
      have hset : Finset.univ.filter (fun k ↦ k = j ∨ k = l) = {j, l} := by
        ext k; simp
      have hcomp : Finset.univ.filter (fun k ↦ ¬(k = j ∨ k = l)) =
          Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l) := by
        ext k; simp [not_or]
      rw [hset, hcomp]
    have hpair_abs : |g j + g l| ≤ 2 := by
      have hg : g j + g l = 2 * Real.sin (θ j - θ l) := by
        dsimp [g]
        have hsin : Real.sin (θ l - θ j) = -Real.sin (θ j - θ l) := by
          rw [← Real.sin_neg, neg_sub]
        simp only [sub_self, Real.sin_zero, hsin]
        ring
      rw [hg, abs_mul, abs_of_nonneg (by norm_num)]
      have := Real.abs_sin_le_one (θ j - θ l)
      linarith
    have hrest_abs : |∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l), g k| ≤
        2 * ((N : ℝ) - 2) := by
      have hcard : (Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l)).card = N - 2 := by
        have hc : (Finset.univ \ ({j, l} : Finset (Fin N))).card = N - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_fin, Finset.card_pair hjl]
        have heq : Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l) =
            Finset.univ \ ({j, l} : Finset (Fin N)) := by
          ext k; simp
        rw [heq, hc]
      have hterm : ∀ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l), |g k| ≤ 2 := fun k _ ↦ by
        calc
          |Real.sin (θ k - θ l) - Real.sin (θ k - θ j)|
              ≤ |Real.sin (θ k - θ l)| + |Real.sin (θ k - θ j)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num
      calc
        |∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l), g k|
            ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l), |g k| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l), (2 : ℝ) :=
              Finset.sum_le_sum hterm
        _ = ((Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l)).card : ℝ) * 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((N - 2 : ℕ) : ℝ) * 2 := by rw [hcard]
        _ = 2 * ((N : ℝ) - 2) := by
            rw [Nat.cast_sub hN]; norm_num; ring
    calc
      |∑ k : Fin N, g k|
          = |(g j + g l) + ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l), g k| := by
            rw [hsplit]
      _ ≤ |g j + g l| + |∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ l), g k| :=
            abs_add_le _ _
      _ ≤ 2 + 2 * ((N : ℝ) - 2) := add_le_add hpair_abs hrest_abs
      _ = 2 * ((N : ℝ) - 1) := by ring
  have hfreq : |ω j - ω l| ≤ lam * (2 * ((N : ℝ) - 1)) / N := by
    rw [hid, abs_mul, abs_of_nonneg hlam, abs_div, abs_of_pos hNpos]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_bound hlam) hNpos.le
  rw [div_le_iff₀ (by positivity)]
  have hfreq' : (N : ℝ) * |ω j - ω l| ≤ lam * (2 * ((N : ℝ) - 1)) := by
    rwa [le_div_iff₀ hNpos, mul_comm |ω j - ω l| _] at hfreq
  exact hfreq'

/-- Critical coupling constant `λ_c = N / (2(N - 1)) * min_{j ≠ l} |ω_j - ω_l|`.
Below `λ_c`, no pair of distinct oscillators can phase-lock. -/
noncomputable def lambdaC (N : ℕ) (ω : Fin N → ℝ) : ℝ :=
  if _h : 2 ≤ N then
    ((N : ℝ) / (2 * ((N : ℝ) - 1))) *
      Finset.inf' (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2))
        (by
          have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
            intro heq; simp only [Fin.mk.injEq] at heq; omega
          exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [h01]⟩)
        (fun p ↦ |ω p.1 - ω p.2|)
  else 0

/-- Synchronization coupling threshold `λ_s = N / (2(N - 1)) * max_{j ≠ l} |ω_j - ω_l|`. -/
noncomputable def lambdaS (N : ℕ) (ω : Fin N → ℝ) : ℝ :=
  if _h : 2 ≤ N then
    ((N : ℝ) / (2 * ((N : ℝ) - 1))) *
      Finset.sup' (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2))
        (by
          have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
            intro heq; simp only [Fin.mk.injEq] at heq; omega
          exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [h01]⟩)
        (fun p ↦ |ω p.1 - ω p.2|)
  else 0

/-- If `0 ≤ λ < λ_c`, no two distinct oscillators can be phase-locked. -/
theorem not_isPhaseLockedAt_of_lt_lambdaC {N : ℕ} (hN : 2 ≤ N) {ω : Fin N → ℝ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam < lambdaC N ω) (θ : Fin N → ℝ) {j l : Fin N}
    (hjl : j ≠ l) : ¬IsPhaseLockedAt N ω lam θ j l := by
  intro hlock
  have hbound := coupling_ge_of_isPhaseLockedAt hN hlam0 hjl hlock
  have hNm1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNpos : (0 : ℝ) ≤ (N : ℝ) / (2 * ((N : ℝ) - 1)) := by positivity
  have hmem : (j, l) ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2) := by
    simp [hjl]
  have hinf := Finset.inf'_le (fun p : Fin N × Fin N ↦ |ω p.1 - ω p.2|) hmem
  have hle : lambdaC N ω ≤ (N : ℝ) * |ω j - ω l| / (2 * ((N : ℝ) - 1)) := by
    unfold lambdaC
    split_ifs
    calc
      ((N : ℝ) / (2 * ((N : ℝ) - 1))) *
          Finset.inf' (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)) _
            (fun p ↦ |ω p.1 - ω p.2|)
          ≤ ((N : ℝ) / (2 * ((N : ℝ) - 1))) * |ω j - ω l| :=
            mul_le_mul_of_nonneg_left hinf hNpos
      _ = (N : ℝ) * |ω j - ω l| / (2 * ((N : ℝ) - 1)) := by ring
  linarith

/-- For identical frequencies `ω_j = Ω`, both `λ_c = 0` and `λ_s = 0`. -/
theorem lambdaC_const_eq_zero {N : ℕ} (hN : 2 ≤ N) (Ω : ℝ) :
    lambdaC N (fun _ ↦ Ω) = 0 := by
  unfold lambdaC
  split_ifs
  have h01 : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin N × Fin N) ∈
      Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2) := by
    simp [Fin.ext_iff]
  have hne : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)).Nonempty := ⟨_, h01⟩
  have hle : Finset.inf' (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)) hne
      (fun _ : Fin N × Fin N ↦ |(0 : ℝ)|) ≤ 0 :=
    (Finset.inf'_le (fun _ : Fin N × Fin N ↦ |(0 : ℝ)|) h01).trans_eq (abs_zero)
  have hge : 0 ≤ Finset.inf' (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)) hne
      (fun _ : Fin N × Fin N ↦ |(0 : ℝ)|) :=
    Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _
  have hzero : Finset.inf' (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)) hne
      (fun _ : Fin N × Fin N ↦ |(0 : ℝ)|) = 0 :=
    le_antisymm hle hge
  simp only [sub_self]
  rw [hzero, mul_zero]

theorem lambdaS_const_eq_zero {N : ℕ} (hN : 2 ≤ N) (Ω : ℝ) :
    lambdaS N (fun _ ↦ Ω) = 0 := by
  unfold lambdaS
  split_ifs
  have h01 : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin N × Fin N) ∈
      Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2) := by
    simp [Fin.ext_iff]
  have hne : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)).Nonempty := ⟨_, h01⟩
  have hzero : Finset.sup' (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)) hne
      (fun _ : Fin N × Fin N ↦ |(0 : ℝ)|) = 0 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun _ _ ↦ by simp
    · have h1 := Finset.le_sup' (fun _ : Fin N × Fin N ↦ |(0 : ℝ)|) h01
      simp only [abs_zero] at h1 ⊢
      exact h1
  simp only [sub_self]
  rw [hzero, mul_zero]

/-- Special case `N = 2` (`L136`–`L146`): `λ_c = λ_s = |ω 0 - ω 1|` and phase-locking is
equivalent to `sin(θ 0 - θ 1) = (ω 0 - ω 1) / λ` (when `λ ≠ 0`). -/
theorem lambdaC_two (ω : Fin 2 → ℝ) : lambdaC 2 ω = |ω 0 - ω 1| := by
  unfold lambdaC
  rw [dite_eq_left_of_eq_true (eq_true (le_refl 2))]
  have hset : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2) = {(0, 1), (1, 0)} := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  have hne : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2)).Nonempty :=
    ⟨(0, 1), by simp⟩
  have hinf : Finset.inf' (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2)) hne
      (fun p ↦ |ω p.1 - ω p.2|) = |ω 0 - ω 1| := by
    refine le_antisymm ?_ ?_
    · exact Finset.inf'_le (fun p : Fin 2 × Fin 2 ↦ |ω p.1 - ω p.2|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ((0, 1) : Fin 2 × Fin 2), by decide⟩)
    · refine Finset.le_inf' _ _ fun p hp ↦ ?_
      rw [hset] at hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact le_rfl
      · rw [Finset.mem_singleton] at hp'; subst hp'; rw [abs_sub_comm]
  rw [hinf]
  norm_num

theorem lambdaS_two (ω : Fin 2 → ℝ) : lambdaS 2 ω = |ω 0 - ω 1| := by
  unfold lambdaS
  rw [dite_eq_left_of_eq_true (eq_true (le_refl 2))]
  have hset : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2) = {(0, 1), (1, 0)} := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  have hne : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2)).Nonempty :=
    ⟨(0, 1), by simp⟩
  have hsup : Finset.sup' (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2)) hne
      (fun p ↦ |ω p.1 - ω p.2|) = |ω 0 - ω 1| := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun p hp ↦ ?_
      rw [hset] at hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact le_rfl
      · rw [Finset.mem_singleton] at hp'; subst hp'; rw [abs_sub_comm]
    · exact Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ |ω p.1 - ω p.2|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ((0, 1) : Fin 2 × Fin 2), by decide⟩)
  rw [hsup]
  norm_num

theorem isPhaseLockedAt_two_iff (ω : Fin 2 → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (θ : Fin 2 → ℝ) :
    IsPhaseLockedAt 2 ω lam θ 0 1 ↔ Real.sin (θ 0 - θ 1) = (ω 0 - ω 1) / lam := by
  simp only [isPhaseLockedAt_iff, kuramotoRHS_def, Fin.sum_univ_two, Fin.isValue]
  have hsin : Real.sin (θ 1 - θ 0) = -Real.sin (θ 0 - θ 1) := by
    rw [← Real.sin_neg, neg_sub]
  simp only [sub_self, Real.sin_zero, zero_add, add_zero, hsin]
  constructor <;> intro h
  · field_simp [hlam]
    linarith
  · have hmul : Real.sin (θ 0 - θ 1) * lam = ω 0 - ω 1 := (eq_div_iff hlam).mp h
    linarith

end AngularModel

section SecondOrderAndPotential

/-- The second-order Kuramoto acceleration right-hand side (`eq_5`):
`(λ / N) ∑_k cos(θ_k - θ_j) * (F_k(θ) - F_j(θ))`. -/
noncomputable def kuramotoSecondOrderRHS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  (lam / N) * ∑ k : Fin N, Real.cos (θ k - θ j) *
    (kuramotoRHS N ω lam θ k - kuramotoRHS N ω lam θ j)

theorem kuramotoSecondOrderRHS_def (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : Fin N → ℝ)
    (j : Fin N) :
    kuramotoSecondOrderRHS N ω lam θ j =
      (lam / N) * ∑ k : Fin N, Real.cos (θ k - θ j) *
        (kuramotoRHS N ω lam θ k - kuramotoRHS N ω lam θ j) :=
  rfl

/-- Differentiation of an ODE solution yields `eq_5`:
`d/dt (F_j(θ(t))) = kuramotoSecondOrderRHS N ω lam (θ t) j`. -/
theorem hasDerivAt_kuramotoRHS_of_solution {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {θ : ℝ → Fin N → ℝ} (hθ : IsKuramotoSolution N ω lam θ) (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s ↦ kuramotoRHS N ω lam (θ s) j)
      (kuramotoSecondOrderRHS N ω lam (θ t) j) t := by
  have hterm : ∀ k : Fin N, HasDerivAt (fun s ↦ Real.sin (θ s k - θ s j))
      (Real.cos (θ t k - θ t j) *
        (kuramotoRHS N ω lam (θ t) k - kuramotoRHS N ω lam (θ t) j)) t := fun k ↦ by
    simpa [mul_comm] using ((hθ t k).sub (hθ t j)).sin
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin N, Real.sin (θ s k - θ s j))
      (∑ k : Fin N, Real.cos (θ t k - θ t j) *
        (kuramotoRHS N ω lam (θ t) k - kuramotoRHS N ω lam (θ t) j)) t :=
    HasDerivAt.fun_sum fun k _ ↦ hterm k
  simpa [kuramotoRHS_def, kuramotoSecondOrderRHS_def] using
    (hsum.const_mul (lam / N)).const_add (ω j)

/-- Corollary for second derivatives: `θ''_j(t) = kuramotoSecondOrderRHS N ω lam (θ t) j`. -/
theorem hasDerivAt_deriv_of_solution {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {θ : ℝ → Fin N → ℝ} (hθ : IsKuramotoSolution N ω lam θ) (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ θ u j) s)
      (kuramotoSecondOrderRHS N ω lam (θ t) j) t := by
  have heq : (fun s ↦ deriv (fun u ↦ θ u j) s) = fun s ↦ kuramotoRHS N ω lam (θ s) j := by
    funext s
    exact (hθ s j).deriv
  rw [heq]
  exact hasDerivAt_kuramotoRHS_of_solution hθ t j

/-- The scalar energy potential `Φ(θ) = (1/2) ∑_k (F_k(θ))^2`.
Its gradient `∂Φ/∂θ_j` equals `kuramotoSecondOrderRHS` (`eq_7`), showing that `eq_5` is in fact
a conservative Euler–Lagrange equation for `L(θ, θ̇) = (1/2) ∑ θ̇_j^2 + Φ(θ)` (`eq_6`) and
refuting `eq_8`. -/
noncomputable def kuramotoEnergyPotential (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (θ : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin N, (kuramotoRHS N ω lam θ k) ^ 2

theorem kuramotoEnergyPotential_def (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : Fin N → ℝ) :
    kuramotoEnergyPotential N ω lam θ =
      (1 / 2 : ℝ) * ∑ k : Fin N, (kuramotoRHS N ω lam θ k) ^ 2 :=
  rfl

/-- Exact Fréchet derivative of `kuramotoRHS N ω lam · k` at `θ`. -/
theorem hasFDerivAt_kuramotoRHS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : Fin N → ℝ)
    (k : Fin N) :
    HasFDerivAt (fun φ ↦ kuramotoRHS N ω lam φ k)
      ((lam / N) • ∑ m : Fin N,
        Real.cos (θ m - θ k) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) m -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k))
      θ := by
  have hterm : ∀ m : Fin N,
      HasFDerivAt (fun φ : Fin N → ℝ ↦ Real.sin (φ m - φ k))
        (Real.cos (θ m - θ k) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) m -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k))
        θ := fun m ↦ by
    have hdiff : HasFDerivAt
        (fun φ : Fin N → ℝ ↦
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) m -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k) φ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) m -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k) θ :=
      ContinuousLinearMap.hasFDerivAt _
    have hcomp := HasDerivAt.comp_hasFDerivAt (E := Fin N → ℝ) θ
      (Real.hasDerivAt_sin (θ m - θ k)) hdiff
    simpa [Function.comp_def] using hcomp
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun m _ ↦ hterm m)
  simpa [kuramotoRHS_def] using (hsum.const_smul (lam / N)).const_add (ω k)

/-- Exact partial derivative `∂F_k / ∂θ_j` along the `j`-th standard basis vector `Pi.single j 1`.
Note the symmetry `∂F_k / ∂θ_j = ∂F_j / ∂θ_k` away from the diagonal. -/
theorem partial_kuramotoRHS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (θ : Fin N → ℝ) (k j : Fin N) :
    fderiv ℝ (fun φ ↦ kuramotoRHS N ω lam φ k) θ (Pi.single j (1 : ℝ)) =
      (lam / N) * (Real.cos (θ j - θ k) -
        if k = j then ∑ m : Fin N, Real.cos (θ m - θ k) else 0) := by
  rw [(hasFDerivAt_kuramotoRHS N ω lam θ k).fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hsum1 : (∑ m : Fin N, Real.cos (θ m - θ k) *
      (Pi.single (M := fun _ : Fin N ↦ ℝ) j (1 : ℝ) m)) = Real.cos (θ j - θ k) := by
    simp [Pi.single_apply]
  have hsum2 : (∑ m : Fin N, Real.cos (θ m - θ k) *
      (Pi.single (M := fun _ : Fin N ↦ ℝ) j (1 : ℝ) k)) =
      if k = j then ∑ m : Fin N, Real.cos (θ m - θ k) else 0 := by
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [hkj]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsum1, hsum2]

/-- Exact gradient theorem: the `j`-th partial derivative of `Φ(θ) = (1/2) ∑_k F_k(θ)^2` is
identically equal to `kuramotoSecondOrderRHS N ω lam θ j` (`eq_7`). -/
theorem partial_kuramotoEnergyPotential_eq_secondOrderRHS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    fderiv ℝ (kuramotoEnergyPotential N ω lam) θ (Pi.single j (1 : ℝ)) =
      kuramotoSecondOrderRHS N ω lam θ j := by
  have hsq : ∀ k : Fin N,
      HasFDerivAt (fun φ ↦ (kuramotoRHS N ω lam φ k) ^ 2)
        ((2 * kuramotoRHS N ω lam θ k) • fderiv ℝ (fun φ ↦ kuramotoRHS N ω lam φ k) θ) θ := by
    intro k
    have hk := hasFDerivAt_kuramotoRHS N ω lam θ k
    have hmul := hk.mul hk
    have hpow : (fun φ ↦ kuramotoRHS N ω lam φ k ^ 2) =
        fun φ ↦ kuramotoRHS N ω lam φ k * kuramotoRHS N ω lam φ k := by
      funext φ; ring
    rw [hpow, hk.fderiv]
    convert hmul using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hpot : HasFDerivAt (kuramotoEnergyPotential N ω lam)
      ((1 / 2 : ℝ) • ∑ k : Fin N,
        (2 * kuramotoRHS N ω lam θ k) • fderiv ℝ (fun φ ↦ kuramotoRHS N ω lam φ k) θ) θ :=
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ hsq k)).const_smul (1 / 2 : ℝ)
  rw [hpot.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ k : Fin N,
      2 * kuramotoRHS N ω lam θ k *
          fderiv ℝ (fun φ ↦ kuramotoRHS N ω lam φ k) θ (Pi.single j (1 : ℝ)) =
        2 * ((lam / N) * (Real.cos (θ k - θ j) * kuramotoRHS N ω lam θ k -
          (if k = j then ∑ m : Fin N, Real.cos (θ m - θ j) * kuramotoRHS N ω lam θ j else 0))) := by
    intro k
    rw [partial_kuramotoRHS]
    by_cases hkj : k = j
    · subst hkj
      simp only [ite_true]
      rw [← Finset.sum_mul]
      ring
    · simp only [hkj, ite_false, sub_zero]
      have hcos : Real.cos (θ j - θ k) = Real.cos (θ k - θ j) := by
        rw [← Real.cos_neg, neg_sub]
      rw [hcos]
      ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [kuramotoSecondOrderRHS_def]
  congr 1
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- The energy potential `Φ` is smooth (`C^∞`) on `ℝ^N`. -/
theorem contDiff_kuramotoEnergyPotential (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kuramotoEnergyPotential N ω lam) := by
  have hrhs : ∀ k : Fin N, ContDiff ℝ (⊤ : ℕ∞) (fun φ ↦ kuramotoRHS N ω lam φ k) := fun k ↦ by
    unfold kuramotoRHS
    refine contDiff_const.add (contDiff_const.mul (ContDiff.sum fun m _ ↦ ?_))
    have hdiff : ContDiff ℝ (⊤ : ℕ∞) (fun φ : Fin N → ℝ ↦ φ m - φ k) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) m -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).contDiff
    exact Real.contDiff_sin.comp hdiff
  unfold kuramotoEnergyPotential
  exact contDiff_const.mul (ContDiff.sum fun k _ ↦ (hrhs k).pow 2)

/-- Mixed second partial derivatives of the energy potential `Φ` commute everywhere on `ℝ^N`
(Schwarz's theorem via `ContDiff.isSymmSndFDerivAt`). This directly refutes the claim in `eq_8`
(`L185`–`L226`) that the second-order differentiated Kuramoto force field has non-symmetric mixed
partials: the exact RHS of `eq_7` is `∇Φ`, so its Jacobian is symmetric. -/
theorem symmetric_mixed_partials_kuramotoEnergyPotential (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (θ : Fin N → ℝ) (j q : Fin N) :
    fderiv ℝ (fun φ ↦ fderiv ℝ (kuramotoEnergyPotential N ω lam) φ (Pi.single q (1 : ℝ))) θ
        (Pi.single j (1 : ℝ)) =
      fderiv ℝ (fun φ ↦ fderiv ℝ (kuramotoEnergyPotential N ω lam) φ (Pi.single j (1 : ℝ))) θ
        (Pi.single q (1 : ℝ)) := by
  have hcdTop : ContDiffAt ℝ (⊤ : ℕ∞) (kuramotoEnergyPotential N ω lam) θ :=
    (contDiff_kuramotoEnergyPotential N ω lam).contDiffAt
  have hsymm : IsSymmSndFDerivAt ℝ (kuramotoEnergyPotential N ω lam) θ :=
    hcdTop.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (kuramotoEnergyPotential N ω lam)) θ :=
    (hcdTop.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have happly : ∀ w : Fin N → ℝ,
      fderiv ℝ (fun φ ↦ fderiv ℝ (kuramotoEnergyPotential N ω lam) φ w) θ =
        (fderiv ℝ (fderiv ℝ (kuramotoEnergyPotential N ω lam)) θ).flip w := fun w ↦ by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp θ hd.hasFDerivAt
    have heq : (fun φ ↦ fderiv ℝ (kuramotoEnergyPotential N ω lam) φ w) =
        ⇑(ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ (kuramotoEnergyPotential N ω lam) :=
      rfl
    rw [heq, hcomp.fderiv]
    ext v
    rfl
  rw [happly, happly]
  simpa using (hsymm.eq (Pi.single q (1 : ℝ)) (Pi.single j (1 : ℝ))).symm

/-- Corollary for `eq_7` / `eq_8` (`README.md#formalization-notes` Item 1): the second partial
derivatives of the
vector field on the right-hand side of `eq_7` (`kuramotoSecondOrderRHS`) ARE symmetric for all
`N`, `ω`, `λ`, `θ`, `j`, `q`. -/
theorem symmetric_partials_kuramotoSecondOrderRHS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (θ : Fin N → ℝ) (j q : Fin N) :
    fderiv ℝ (fun φ ↦ kuramotoSecondOrderRHS N ω lam φ q) θ (Pi.single j (1 : ℝ)) =
      fderiv ℝ (fun φ ↦ kuramotoSecondOrderRHS N ω lam φ j) θ (Pi.single q (1 : ℝ)) := by
  have heq : ∀ idx : Fin N,
      (fun φ ↦ kuramotoSecondOrderRHS N ω lam φ idx) =
        fun φ ↦ fderiv ℝ (kuramotoEnergyPotential N ω lam) φ (Pi.single idx (1 : ℝ)) := by
    intro idx
    funext φ
    exact (partial_kuramotoEnergyPotential_eq_secondOrderRHS N ω lam φ idx).symm
  rw [heq q, heq j]
  exact symmetric_mixed_partials_kuramotoEnergyPotential N ω lam θ j q

/-- Concrete non-degenerate counterexample to `eq_8` (`L217`–`L224`) at `N = 3`, `ω = ![0, 1, 2]`,
`λ = 1`, `θ = ![0, Real.pi / 3, 0]`, `j = 0`, `q = 1`: the paper's claimed non-zero difference
evaluates to `(1/9) * (1/2) * (1/2) = 1/36 ≠ 0`, whereas the actual difference of mixed partials
of `eq_7` is identically `0`. -/
theorem eq_8_counterexample :
    let ω : Fin 3 → ℝ := ![0, 1, 2]
    let θ : Fin 3 → ℝ := ![0, Real.pi / 3, 0]
    let j : Fin 3 := 0
    let q : Fin 3 := 1
    fderiv ℝ (fun φ ↦ kuramotoSecondOrderRHS 3 ω 1 φ j) θ (Pi.single q (1 : ℝ)) -
      fderiv ℝ (fun φ ↦ kuramotoSecondOrderRHS 3 ω 1 φ q) θ (Pi.single j (1 : ℝ)) = 0 ∧
    (1 / 3 : ℝ) ^ 2 * Real.cos (θ q - θ j) *
      ∑ k : Fin 3, (Real.cos (θ k - θ j) - Real.cos (θ k - θ q)) ≠ 0 := by
  dsimp only
  constructor
  · rw [symmetric_partials_kuramotoSecondOrderRHS 3 ![0, 1, 2] 1 ![0, Real.pi / 3, 0] 1 0]
    exact sub_self _
  · simp [Fin.sum_univ_three, Real.cos_pi_div_three]
    norm_num

/-- The second-order Kuramoto ODE `θ̈_j = kuramotoSecondOrderRHS N ω λ θ j` is the
Euler–Lagrange equation of `L(θ, θ̇) = (1/2) ∑ θ̇_j^2 + Φ(θ)` (`eq_6`) with
`Φ = kuramotoEnergyPotential`. -/
theorem eulerLagrange_kuramotoEnergyPotential_iff {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {θ : ℝ → Fin N → ℝ} :
    (∀ t j, deriv (fun s ↦ deriv (fun u ↦ θ u j) s) t =
        fderiv ℝ (kuramotoEnergyPotential N ω lam) (θ t) (Pi.single j (1 : ℝ))) ↔
      (∀ t j, deriv (fun s ↦ deriv (fun u ↦ θ u j) s) t =
        kuramotoSecondOrderRHS N ω lam (θ t) j) := by
  refine forall₂_congr fun t j ↦ ?_
  rw [partial_kuramotoEnergyPotential_eq_secondOrderRHS]

end SecondOrderAndPotential

end Papers.arxiv_2601_00113
