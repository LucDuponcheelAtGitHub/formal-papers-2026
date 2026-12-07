module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21139.MixedFidelityOracle
public import Papers.arxiv_2610_21139.ProjectedGradient

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Stochastic Gradient Extrapolation (Algorithm 2) and Proposition 4 Recursion

Recursive transition, feasibility, optimality, causal dependence, and measurability of Stochastic
Gradient Extrapolation (Algorithm 2), together with Step 1° (`Eq. (A.20)`),
Proposition 4, the tightened `t = 1, 2` recursion, and the
single-step `t = 1` bound for `arXiv:2610.21139v1` (`main_arXiv.tex`).

## Main declarations

- Algorithm 2: `sgeState`, `sgeXPrev`, `sgeX`, `sgeZ`, `sgeTildeG`, `@[simp]`/`_succ` equations,
  `sgeZ_succ_mem`, `sgeZ_mem`, `sgeX_mem`, `sgeXPrev_mem`, `sgeZ_isMinOn`,
  `sgeState_congr_lt`, `sgeXPrev_congr_lt`, `sgeX_congr_lt`, `sgeZ_congr_lt`,
  `measurable_sgeState_general`, `measurable_sgeState`, `measurable_sgeState_fin`,
  `measurable_sgeX`, `measurable_sgeZ`, `measurable_sgeXPrev`.
- Recursions: `sge_weighted_pre_bound`, `sge_general_recursion`, `sge_recursion_tight_init`,
  `sge_step_one_bound`.

## Formalization notes

Proposition 4 (lines 2363–2391) omits `α 1 = 0` (used at line
2665 to drop `(θ 1 * μ * α 1 / 2) * ‖x₀ - x‖ ^ 2`) and auxiliary positivity (`η t > 0`, `α t > 0`
for `2 ≤ t ≤ k`, `0 ≤ θ (k + 1)`). `sge_general_recursion` makes these hypotheses explicit.
-/

public section

namespace Papers.arxiv_2610_21139

open MeasureTheory Set

/-! ### 1. Algorithm 2 (Stochastic Gradient Extrapolation) -/

section Algorithm2

variable {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  (μ : ℝ) (α η τ : ℕ → ℝ)
  (G : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x₀ : EuclideanSpace ℝ (Fin d))

/-- Recursive state `(x_{t-1}, x_t, z_t)` of Stochastic Gradient Extrapolation (Algorithm 2). -/
noncomputable def sgeState :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (x₀, x₀, x₀)
  | t + 1 =>
      let (xp, xc, zc) := sgeState t
      let gTilde := G t xc + α (t + 1) • (G t xc - G t xp)
      let zNext := proxQuadStep X hXne hXclosed hXconv (μ * α (t + 1)) (η (t + 1)) gTilde xc zc
      let xNext := (1 / (1 + τ (t + 1))) • (zNext + τ (t + 1) • xc)
      (xc, xNext, zNext)

/-- Previous iterate `x_{t-1}` from `sgeState` (`x_{-1} = x₀` at `t = 0`). -/
@[expose]
noncomputable def sgeXPrev (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (sgeState X hXne hXclosed hXconv μ α η τ G x₀ t).1

/-- Current iterate `x_t` from `sgeState`. -/
@[expose]
noncomputable def sgeX (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (sgeState X hXne hXclosed hXconv μ α η τ G x₀ t).2.1

/-- Definitional unfolding of `sgeX`. -/
theorem sgeX_def (t : ℕ) :
    sgeX X hXne hXclosed hXconv μ α η τ G x₀ t =
      (sgeState X hXne hXclosed hXconv μ α η τ G x₀ t).2.1 := by rfl

/-- Proximal auxiliary iterate `z_t` from `sgeState`. -/
@[expose]
noncomputable def sgeZ (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (sgeState X hXne hXclosed hXconv μ α η τ G x₀ t).2.2

/-- Extrapolated gradient `G̃_t = G_{t-1}(x_{t-1}) + α_t (G_{t-1}(x_{t-1}) - G_{t-1}(x_{t-2}))`. -/
noncomputable def sgeTildeG (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  G (t - 1) (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) +
    α t • (G (t - 1) (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
      G (t - 1) (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)))

/-- Initial SGE state at `t = 0`. -/
@[simp] theorem sgeState_zero :
    sgeState X hXne hXclosed hXconv μ α η τ G x₀ 0 = (x₀, x₀, x₀) := by rfl

/-- Previous iterate at `t = 0` equals `x₀`. -/
@[simp] theorem sgeXPrev_zero : sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ 0 = x₀ := by rfl

/-- Previous iterate at `t + 1` equals `sgeX ... t`. -/
@[simp] theorem sgeXPrev_succ (t : ℕ) :
    sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t + 1) =
      sgeX X hXne hXclosed hXconv μ α η τ G x₀ t := by rfl

/-- Initial iterate `x_0` equals `x₀`. -/
@[simp] theorem sgeX_zero : sgeX X hXne hXclosed hXconv μ α η τ G x₀ 0 = x₀ := by rfl

/-- Initial proximal iterate `z_0` equals `x₀`. -/
@[simp] theorem sgeZ_zero : sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 0 = x₀ := by rfl

/-- Extrapolated gradient formula at step `t + 1`. -/
theorem sgeTildeG_succ (t : ℕ) :
    sgeTildeG X hXne hXclosed hXconv μ α η τ G x₀ (t + 1) =
      G t (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t) +
        α (t + 1) • (G t (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t) -
          G t (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ t)) := by rfl

/-- At `t = 1`, the extrapolated gradient reduces to `G 0 x₀`. -/
@[simp] theorem sgeTildeG_one :
    sgeTildeG X hXne hXclosed hXconv μ α η τ G x₀ 1 = G 0 x₀ := by simp [sgeTildeG]

/-- Proximal-quadratic update equation for `z_{t+1}` (Algorithm 2 Step 4). -/
theorem sgeZ_succ (t : ℕ) :
    sgeZ X hXne hXclosed hXconv μ α η τ G x₀ (t + 1) =
      proxQuadStep X hXne hXclosed hXconv (μ * α (t + 1)) (η (t + 1))
        (sgeTildeG X hXne hXclosed hXconv μ α η τ G x₀ (t + 1))
        (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t)
        (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ t) := by rfl

/-- Averaging update equation for `x_{t+1}` (Algorithm 2 Step 5). -/
theorem sgeX_succ (t : ℕ) :
    sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t + 1) =
      (1 / (1 + τ (t + 1))) • (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ (t + 1) +
        τ (t + 1) • sgeX X hXne hXclosed hXconv μ α η τ G x₀ t) := by rfl

/-- Recursive triple characterization of `sgeState ... (t + 1)`. -/
theorem sgeState_succ (t : ℕ) :
    sgeState X hXne hXclosed hXconv μ α η τ G x₀ (t + 1) =
      (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t,
        sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t + 1),
        sgeZ X hXne hXclosed hXconv μ α η τ G x₀ (t + 1)) := by rfl

/-- Every proximal iterate `z_{t+1}` (`t ≥ 0`) belongs to `X`. -/
theorem sgeZ_succ_mem (t : ℕ) : sgeZ X hXne hXclosed hXconv μ α η τ G x₀ (t + 1) ∈ X :=
  proxQuadStep_mem X hXne hXclosed hXconv _ _ _ _ _

/-- When `x₀ ∈ X`, every proximal iterate `z_t` belongs to `X`. -/
theorem sgeZ_mem (hx₀ : x₀ ∈ X) : ∀ t : ℕ, sgeZ X hXne hXclosed hXconv μ α η τ G x₀ t ∈ X
  | 0 => hx₀
  | t + 1 => sgeZ_succ_mem X hXne hXclosed hXconv μ α η τ G x₀ t

/-- When `x₀ ∈ X` and `0 ≤ τ j` for `1 ≤ j ≤ t`, the iterate `x_t` belongs to `X`. -/
theorem sgeX_mem (hx₀ : x₀ ∈ X) :
    ∀ (t : ℕ), (∀ j, 1 ≤ j → j ≤ t → 0 ≤ τ j) →
      sgeX X hXne hXclosed hXconv μ α η τ G x₀ t ∈ X
  | 0, _ => hx₀
  | t + 1, hτ => by
      have hxt := sgeX_mem hx₀ t fun j hj1 hjt ↦ hτ j hj1 (Nat.le_succ_of_le hjt)
      have hτt : 0 ≤ τ (t + 1) := hτ (t + 1) (Nat.succ_pos t) le_rfl
      have hden : 0 < 1 + τ (t + 1) := by linarith
      rw [sgeX_succ, smul_add, smul_smul, one_div_mul_eq_div]
      refine hXconv (sgeZ_succ_mem X hXne hXclosed hXconv μ α η τ G x₀ t) hxt
        (by positivity) (by positivity) ?_
      have := hden.ne'; field_simp

/-- When `x₀ ∈ X` and `0 ≤ τ j` for `1 ≤ j ≤ t - 1`, `sgeXPrev ... t` belongs to `X`. -/
theorem sgeXPrev_mem (hx₀ : x₀ ∈ X) :
    ∀ (t : ℕ), (∀ j, 1 ≤ j → j ≤ t - 1 → 0 ≤ τ j) →
      sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ t ∈ X
  | 0, _ => hx₀
  | t + 1, hτ => by rw [sgeXPrev_succ]; exact sgeX_mem X hXne hXclosed hXconv μ α η τ G x₀ hx₀ t hτ

/-- Algorithm 2 Step 4 variational optimality for `z_{t+1}` when `0 < μ * α (t + 1) + η (t + 1)`.
-/
theorem sgeZ_isMinOn {t : ℕ} (hpos : 0 < μ * α (t + 1) + η (t + 1)) :
    IsMinOn
      (fun z ↦ inner ℝ (sgeTildeG X hXne hXclosed hXconv μ α η τ G x₀ (t + 1)) z +
        (μ * α (t + 1)) / 2 * ‖sgeX X hXne hXclosed hXconv μ α η τ G x₀ t - z‖ ^ 2 +
        η (t + 1) / 2 * ‖sgeZ X hXne hXclosed hXconv μ α η τ G x₀ t - z‖ ^ 2)
      X (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ (t + 1)) :=
  proxQuadStep_isMinOn hXne hXclosed hXconv hpos _ _ _

private lemma sgeX_sub_eq (x : EuclideanSpace ℝ (Fin d)) {t : ℕ} (hτ : 1 + τ (t + 1) ≠ 0) :
    x - sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t + 1) =
      (x - sgeZ X hXne hXclosed hXconv μ α η τ G x₀ (t + 1)) -
        τ (t + 1) • (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t -
          sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t + 1)) := by
  set x1 := sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t + 1)
  set x0 := sgeX X hXne hXclosed hXconv μ α η τ G x₀ t
  set z1 := sgeZ X hXne hXclosed hXconv μ α η τ G x₀ (t + 1)
  have hx1 : (1 + τ (t + 1)) • x1 = z1 + τ (t + 1) • x0 := by
    rw [show x1 = (1 / (1 + τ (t + 1))) • (z1 + τ (t + 1) • x0) from
      sgeX_succ X hXne hXclosed hXconv μ α η τ G x₀ t, smul_smul, mul_one_div_cancel hτ, one_smul]
  have hz1 : z1 = x1 + τ (t + 1) • (x1 - x0) := by
    rw [add_smul, one_smul] at hx1; rw [smul_sub]
    calc z1 = (x1 + τ (t + 1) • x1) - τ (t + 1) • x0 := by rw [hx1]; abel
      _ = x1 + (τ (t + 1) • x1 - τ (t + 1) • x0) := by abel
  rw [hz1]; module

private lemma norm_sgeX_one_sub_le (hτ1 : 0 ≤ τ 1) :
    ‖sgeX X hXne hXclosed hXconv μ α η τ G x₀ 1 - x₀‖ ≤
      ‖sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 1 - x₀‖ := by
  have hden : 0 < 1 + τ 1 := by linarith
  have hdiff : sgeX X hXne hXclosed hXconv μ α η τ G x₀ 1 - x₀ =
      (1 / (1 + τ 1)) • (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 1 - x₀) := by
    rw [sgeX_succ X hXne hXclosed hXconv μ α η τ G x₀ 0, sgeX_zero, smul_add, smul_smul, smul_sub]
    have h1 : 1 / (1 + τ 1) * τ 1 - 1 = -(1 / (1 + τ 1)) := by have := hden.ne'; field_simp; ring
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]; congr 1
    calc (1 / (1 + τ 1) * τ 1) • x₀ + -x₀ = (1 / (1 + τ 1) * τ 1 - 1) • x₀ := by module
      _ = -((1 / (1 + τ 1)) • x₀) := by rw [h1, neg_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    ((div_le_one hden).mpr (by linarith)) (norm_nonneg _)

end Algorithm2

section CausalAndMeasurable

variable {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  (μ : ℝ) (α η τ : ℕ → ℝ)

/-- Exact causal dependence of `sgeState`: step `t` depends only on `G s` for `s < t`. -/
theorem sgeState_congr_lt {G₁ G₂ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ (t : ℕ), (∀ s < t, G₁ s = G₂ s) →
      sgeState X hXne hXclosed hXconv μ α η τ G₁ x₀ t =
        sgeState X hXne hXclosed hXconv μ α η τ G₂ x₀ t
  | 0, _ => rfl
  | t + 1, hG => by
      simp only [sgeState, sgeState_congr_lt x₀ t fun s hs ↦ hG s (Nat.lt_succ_of_lt hs),
        hG t (Nat.lt_succ_self t)]

/-- Causal dependence of `sgeXPrev`: depends only on `G s` for `s < t`. -/
theorem sgeXPrev_congr_lt {G₁ G₂ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (hG : ∀ s < t, G₁ s = G₂ s) :
    sgeXPrev X hXne hXclosed hXconv μ α η τ G₁ x₀ t =
      sgeXPrev X hXne hXclosed hXconv μ α η τ G₂ x₀ t :=
  congrArg Prod.fst (sgeState_congr_lt X hXne hXclosed hXconv μ α η τ x₀ t hG)

/-- Causal dependence of `sgeX`: depends only on `G s` for `s < t`. -/
theorem sgeX_congr_lt {G₁ G₂ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (hG : ∀ s < t, G₁ s = G₂ s) :
    sgeX X hXne hXclosed hXconv μ α η τ G₁ x₀ t =
      sgeX X hXne hXclosed hXconv μ α η τ G₂ x₀ t :=
  congrArg (fun s ↦ s.2.1) (sgeState_congr_lt X hXne hXclosed hXconv μ α η τ x₀ t hG)

/-- Causal dependence of `sgeZ`: depends only on `G s` for `s < t`. -/
theorem sgeZ_congr_lt {G₁ G₂ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (hG : ∀ s < t, G₁ s = G₂ s) :
    sgeZ X hXne hXclosed hXconv μ α η τ G₁ x₀ t =
      sgeZ X hXne hXclosed hXconv μ α η τ G₂ x₀ t :=
  congrArg (fun s ↦ s.2.2) (sgeState_congr_lt X hXne hXclosed hXconv μ α η τ x₀ t hG)

/-- General Borel measurability of `sgeState` for measurable `x₀` and jointly measurable
random gradient maps `G · s ·` (`s < t`). -/
theorem measurable_sgeState_general {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable x₀) :
    ∀ (t : ℕ),
      (∀ s < t, Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ G p.1 s p.2) →
      Measurable fun ω ↦ sgeState X hXne hXclosed hXconv μ α η τ (G ω) (x₀ ω) t
  | 0, _ => hx₀.prodMk (hx₀.prodMk hx₀)
  | t + 1, hG => by
      have hF := measurable_sgeState_general hx₀ t fun s hs ↦ hG s (Nat.lt_succ_of_lt hs)
      have hxp := measurable_fst.comp hF
      have hxc := measurable_fst.comp (measurable_snd.comp hF)
      have hzc := measurable_snd.comp (measurable_snd.comp hF)
      have hgxc := (hG t (Nat.lt_succ_self t)).comp (measurable_id.prodMk hxc)
      have hgT := hgxc.add ((hgxc.sub
        ((hG t (Nat.lt_succ_self t)).comp (measurable_id.prodMk hxp))).const_smul (α (t + 1)))
      have hzN := (measurable_euclidProj X hXne hXclosed hXconv).comp
        ((((hxc.const_smul (μ * α (t + 1))).add (hzc.const_smul (η (t + 1)))).sub
          hgT).const_smul (1 / (μ * α (t + 1) + η (t + 1))))
      exact hxc.prodMk (((hzN.add (hxc.const_smul (τ (t + 1)))).const_smul
        (1 / (1 + τ (t + 1)))).prodMk hzN)

/-- Joint measurability of `sgeState` in initial point and infinite seed sequence `ℕ → Ξ`. -/
theorem measurable_sgeState {Ξ : Type*} [MeasurableSpace Ξ]
    {query : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hq : Measurable (Function.uncurry query)) (t : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Ξ) ↦
      sgeState X hXne hXclosed hXconv μ α η τ (fun s x ↦ query x (p.2 s)) p.1 t :=
  measurable_sgeState_general X hXne hXclosed hXconv μ α η τ measurable_fst t fun s _ ↦
    hq.comp (measurable_snd.prodMk
      ((measurable_pi_apply s).comp (measurable_snd.comp measurable_fst)))

/-- Joint measurability of `sgeState` in initial point and finite seed sequence `Fin N → Ξ`
for `t ≤ N`. -/
theorem measurable_sgeState_fin {Ξ : Type*} [MeasurableSpace Ξ] {N : ℕ}
    {query : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hq : Measurable (Function.uncurry query)) {t : ℕ} (htN : t ≤ N) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin N → Ξ) ↦
      sgeState X hXne hXclosed hXconv μ α η τ
        (fun s x ↦ if h : s < N then query x (p.2 ⟨s, h⟩) else 0) p.1 t := by
  refine measurable_sgeState_general X hXne hXclosed hXconv μ α η τ measurable_fst t fun s hs ↦ ?_
  have hsN : s < N := lt_of_lt_of_le hs htN
  simp only [hsN, dite_true]
  exact hq.comp (measurable_snd.prodMk
    ((measurable_pi_apply (⟨s, hsN⟩ : Fin N)).comp (measurable_snd.comp measurable_fst)))

/-- Joint measurability of `sgeX` in initial point and oracle seed sequence `ℕ → Ξ`. -/
theorem measurable_sgeX {Ξ : Type*} [MeasurableSpace Ξ]
    {query : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hq : Measurable (Function.uncurry query)) (t : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Ξ) ↦
      sgeX X hXne hXclosed hXconv μ α η τ (fun s x ↦ query x (p.2 s)) p.1 t :=
  measurable_fst.comp
    (measurable_snd.comp (measurable_sgeState X hXne hXclosed hXconv μ α η τ hq t))

/-- Joint measurability of `sgeZ` in initial point and oracle seed sequence `ℕ → Ξ`. -/
theorem measurable_sgeZ {Ξ : Type*} [MeasurableSpace Ξ]
    {query : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hq : Measurable (Function.uncurry query)) (t : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Ξ) ↦
      sgeZ X hXne hXclosed hXconv μ α η τ (fun s x ↦ query x (p.2 s)) p.1 t :=
  measurable_snd.comp
    (measurable_snd.comp (measurable_sgeState X hXne hXclosed hXconv μ α η τ hq t))

/-- Joint measurability of `sgeXPrev` in initial point and oracle seed sequence `ℕ → Ξ`. -/
theorem measurable_sgeXPrev {Ξ : Type*} [MeasurableSpace Ξ]
    {query : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hq : Measurable (Function.uncurry query)) (t : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × (ℕ → Ξ) ↦
      sgeXPrev X hXne hXclosed hXconv μ α η τ (fun s x ↦ query x (p.2 s)) p.1 t :=
  measurable_fst.comp (measurable_sgeState X hXne hXclosed hXconv μ α η τ hq t)

end CausalAndMeasurable

/-! ### 2. Auxiliary Algebraic and Telescoping Helpers -/

section Helpers

variable {d : ℕ}

private lemma inner_le_young (u v : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    inner ℝ u v ≤ (1 / (4 * c)) * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 := by
  have hcs := real_inner_le_norm u v
  have hnn : 0 ≤ (‖u‖ - 2 * c * ‖v‖) ^ 2 / (4 * c) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : (1 / (4 * c)) * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 - ‖u‖ * ‖v‖ =
      (‖u‖ - 2 * c * ‖v‖) ^ 2 / (4 * c) := by have := hc.ne'; field_simp; ring
  linarith

private lemma neg_inner_le_young (u v : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    -inner ℝ u v ≤ (1 / (4 * c)) * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 := by
  simpa [inner_neg_left, norm_neg] using inner_le_young (-u) v hc

private lemma sum_Icc_telescope_le {k : ℕ} (hk : 1 ≤ k) (a b : ℕ → ℝ)
    (hstep : ∀ t ∈ Finset.Icc 2 k, a t ≤ b (t - 1)) :
    ∑ t ∈ Finset.Icc 1 k, (a t - b t) ≤ a 1 - b k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hih := ih fun t ht ↦ hstep t (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩)
      have hcur : a (m + 1) ≤ b m := by
        simpa [Nat.add_sub_cancel] using hstep (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      linarith

private lemma sum_Icc_three_sub_one {k : ℕ} (hk : 2 ≤ k) (a : ℕ → ℝ) :
    (∑ t ∈ Finset.Icc 3 k, a (t - 1)) - (∑ t ∈ Finset.Icc 1 k, a t) = -a 1 - a k := by
  induction k, hk using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty (by decide : ¬3 ≤ 2), Finset.sum_empty,
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 2)]; simp; ring
  | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]; linarith

private lemma sum_Icc_one_eq_one_two_add {k : ℕ} (hk : 2 ≤ k) (a : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 k, a t = a 1 + a 2 + ∑ t ∈ Finset.Icc 3 k, a t := by
  induction k, hk using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty (by decide : ¬3 ≤ 2), Finset.sum_empty,
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 2)]; simp
  | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
        Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 1), ih]; ring

private lemma sum_Icc_shift_one (m k : ℕ) (a : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc (m + 1) k, a t = ∑ t ∈ Finset.Ico m k, a (t + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
      by_cases h : m ≤ n
      · rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top h, ih]
      · rw [Finset.Icc_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]; simp

private lemma sum_Icc_shift_two_add {m k : ℕ} (hmk : m + 1 ≤ k) (a : ℕ → ℝ) :
    (∑ t ∈ Finset.Icc (m + 2) k, a t) + a (k + 1) = ∑ t ∈ Finset.Ico m k, a (t + 2) := by
  induction k, hmk using Nat.le_induction with
  | base =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_add,
        Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
  | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ← ih]

private lemma sge_terminal_cancel {L θk ηk τk : ℝ} (hL : 0 < L) (hθk : 0 ≤ θk) (hτk : 0 < τk)
    (hLip_end : 2 * L ≤ ηk * τk) (u v : EuclideanSpace ℝ (Fin d)) :
    θk * inner ℝ u v - θk * (τk / (2 * L)) * ‖u‖ ^ 2 ≤ θk * (ηk / 4) * ‖v‖ ^ 2 := by
  have hy := inner_le_young u v (by positivity : 0 < L / (2 * τk))
  rw [show 1 / (4 * (L / (2 * τk))) = τk / (2 * L) by
    have := hL.ne'; have := hτk.ne'; field_simp; ring] at hy
  have h2 : L / (2 * τk) ≤ ηk / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have := mul_le_mul_of_nonneg_left
    (show inner ℝ u v - τk / (2 * L) * ‖u‖ ^ 2 ≤ ηk / 4 * ‖v‖ ^ 2 by
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v‖); linarith) hθk
  linarith

private lemma sge_noise_step_le {θt ηt : ℝ} (αt : ℝ) (hθt : 0 ≤ θt) (hηt : 0 < ηt)
    (d1 d0 z1 z0 x : EuclideanSpace ℝ (Fin d)) :
    -θt * inner ℝ (d1 + αt • (d1 - d0)) (z1 - x) - (3 / 8) * (θt * ηt) * ‖z0 - z1‖ ^ 2 ≤
      2 * θt * (1 + αt ^ 2) / ηt * ‖d1‖ ^ 2 + 2 * θt * αt ^ 2 / ηt * ‖d0‖ ^ 2 +
        θt * inner ℝ (αt • d0 - (1 + αt) • d1) (z0 - x) := by
  have hinv : 1 / (4 * (ηt / 8)) = 2 / ηt := by have := hηt.ne'; field_simp; ring
  have hy1 := neg_inner_le_young d1 (z1 - z0) (by positivity : 0 < ηt / 8)
  have hy2 := neg_inner_le_young (αt • d1) (z1 - z0) (by positivity : 0 < ηt / 8)
  have hy3 := inner_le_young (αt • d0) (z1 - z0) (by positivity : 0 < ηt / 8)
  rw [hinv, norm_sub_rev z1 z0] at hy1 hy2 hy3
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left] at hy2 hy3
  have hdec : -inner ℝ (d1 + αt • (d1 - d0)) (z1 - x) =
      -inner ℝ d1 (z1 - z0) - αt * inner ℝ d1 (z1 - z0) + αt * inner ℝ d0 (z1 - z0) +
        inner ℝ (αt • d0 - (1 + αt) • d1) (z0 - x) := by
    rw [show z1 - x = (z1 - z0) + (z0 - x) by abel]
    simp only [inner_add_right, inner_add_left, inner_sub_left, real_inner_smul_left]; ring
  have hstep : -inner ℝ (d1 + αt • (d1 - d0)) (z1 - x) - (3 / 8) * ηt * ‖z0 - z1‖ ^ 2 ≤
      2 * (1 + αt ^ 2) / ηt * ‖d1‖ ^ 2 + 2 * αt ^ 2 / ηt * ‖d0‖ ^ 2 +
        inner ℝ (αt • d0 - (1 + αt) • d1) (z0 - x) := by
    rw [hdec]
    have : 2 / ηt * ‖d1‖ ^ 2 + 2 / ηt * (αt ^ 2 * ‖d1‖ ^ 2) = 2 * (1 + αt ^ 2) / ηt * ‖d1‖ ^ 2 := by
      ring
    have : 2 / ηt * (αt ^ 2 * ‖d0‖ ^ 2) = 2 * αt ^ 2 / ηt * ‖d0‖ ^ 2 := by ring
    linarith
  have := mul_le_mul_of_nonneg_left hstep hθt
  have : θt * (2 * (1 + αt ^ 2) / ηt * ‖d1‖ ^ 2) = 2 * θt * (1 + αt ^ 2) / ηt * ‖d1‖ ^ 2 := by ring
  have : θt * (2 * αt ^ 2 / ηt * ‖d0‖ ^ 2) = 2 * θt * αt ^ 2 / ηt * ‖d0‖ ^ 2 := by ring
  linarith

private lemma sge_delta_step_le {L θt θp αt ηt τp : ℝ} (hL : 0 < L) (hθt : 0 ≤ θt)
    (hθp : 0 ≤ θp) (hαt : 0 < αt) (hηt : 0 < ηt) (hτp : 0 < τp) (hrel : θp = αt * θt)
    (hLip : 4 * L ≤ ηt * τp / αt) (gdiff d1 d0 z1 z0 x : EuclideanSpace ℝ (Fin d)) :
    θt * (αt * inner ℝ gdiff (z0 - z1) -
        inner ℝ (d1 + αt • (d1 - d0)) (z1 - x) - ηt / 2 * ‖z0 - z1‖ ^ 2) ≤
      θp * (τp / (2 * L)) * ‖gdiff‖ ^ 2 + 2 * θt * (1 + αt ^ 2) / ηt * ‖d1‖ ^ 2 +
        2 * θt * αt ^ 2 / ηt * ‖d0‖ ^ 2 + θt * inner ℝ (αt • d0 - (1 + αt) • d1) (z0 - x) := by
  have hy := inner_le_young gdiff (z0 - z1) (by positivity : 0 < L / (2 * τp))
  rw [show 1 / (4 * (L / (2 * τp))) = τp / (2 * L) by
    have := hL.ne'; have := hτp.ne'; field_simp; ring] at hy
  have hgrad := mul_le_mul_of_nonneg_left hy hθp
  have hcoef : θp * (L / (2 * τp)) ≤ θt * ηt / 8 := by
    have hmul : 4 * L * αt ≤ ηt * τp := (le_div_iff₀ hαt).mp hLip
    have hbase : αt * (L / (2 * τp)) ≤ ηt / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    rw [hrel]; have := mul_le_mul_of_nonneg_left hbase hθt; linarith
  have : θt * (αt * inner ℝ gdiff (z0 - z1)) = θp * inner ℝ gdiff (z0 - z1) := by rw [hrel]; ring
  have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖z0 - z1‖)
  have := sge_noise_step_le αt hθt hηt d1 d0 z1 z0 x
  linarith

end Helpers

/-! ### 3. Shared Step 1° (`Eq. (A.20)`) and Proposition 4 -/

section SgeRecursions

variable {d : ℕ} {μ L : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
  (hXne : X.Nonempty) (hXclosed : IsClosed X) (hXconv : Convex ℝ X)
  {f : EuclideanSpace ℝ (Fin d) → ℝ} (α η τ : ℕ → ℝ)
  (G : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x₀ x : EuclideanSpace ℝ (Fin d))

private noncomputable def sgeD (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) (θ : ℕ → ℝ) (t : ℕ) :
    ℝ :=
  let xS := sgeX X hXne hXclosed hXconv μ α η τ G x₀
  let xpS := sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀
  let zS := sgeZ X hXne hXclosed hXconv μ α η τ G x₀
  let δ := fun r u ↦ G r u - g u
  θ t * (α t * inner ℝ (gradient f (xS (t - 1)) - gradient f (xpS (t - 1))) (zS (t - 1) - zS t) -
    inner ℝ (δ (t - 1) (xS (t - 1)) + α t • (δ (t - 1) (xS (t - 1)) - δ (t - 1) (xpS (t - 1))))
      (zS t - x) - η t / 2 * ‖zS (t - 1) - zS t‖ ^ 2)

private noncomputable def sgeM (μ : ℝ) (θ : ℕ → ℝ) (t : ℕ) : ℝ :=
  let xS := sgeX X hXne hXclosed hXconv μ α η τ G x₀
  let xpS := sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀
  let zS := sgeZ X hXne hXclosed hXconv μ α η τ G x₀
  let δ := fun r u ↦ G r u - g u
  θ t * inner ℝ (α t • δ (t - 1) (xpS (t - 1)) - (1 + α t) • δ (t - 1) (xS (t - 1)))
    (zS (t - 1) - x)

private lemma norm_grad_sgeX_one_sub_sq_le (hf : IsSmoothStronglyConvex μ L f) (hτ1 : 0 ≤ τ 1) :
    ‖gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ 1) - gradient f x₀‖ ^ 2 ≤
      L ^ 2 * ‖x₀ - sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 1‖ ^ 2 := by
  have h1 := (hf.hasLipschitzGrad.lipschitz _ x₀).trans (mul_le_mul_of_nonneg_left
    (norm_sgeX_one_sub_le X hXne hXclosed hXconv μ α η τ G x₀ hτ1) hf.L_pos.le)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hf.L_pos.le (norm_nonneg _))).mpr h1
  rwa [mul_pow, norm_sub_rev _ x₀] at hsq

private lemma sum_Icc_v2_le_Ico (μ : ℝ) (θ : ℕ → ℝ) {m k : ℕ} (hmk : m + 1 ≤ k)
    (hθk : 0 ≤ θ (k + 1)) (hηk : 0 < η (k + 1)) :
    ∑ t ∈ Finset.Icc (m + 2) k, 2 * θ t * α t ^ 2 / η t *
        ‖G (t - 1) (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
          g (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))‖ ^ 2 ≤
      ∑ t ∈ Finset.Ico m k, 2 * θ (t + 2) * α (t + 2) ^ 2 / η (t + 2) *
        ‖G (t + 1) (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t) -
          g (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t)‖ ^ 2 := by
  let V2 := fun t ↦ 2 * θ t * α t ^ 2 / η t *
    ‖G (t - 1) (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
      g (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))‖ ^ 2
  have hsh := sum_Icc_shift_two_add hmk V2
  have hlast : 0 ≤ V2 (k + 1) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hθk) (sq_nonneg _)) hηk.le)
      (sq_nonneg _)
  have hconv : ∑ t ∈ Finset.Ico m k, V2 (t + 2) = ∑ t ∈ Finset.Ico m k,
      2 * θ (t + 2) * α (t + 2) ^ 2 / η (t + 2) *
        ‖G (t + 1) (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t) -
          g (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t)‖ ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [V2]; simp only [show t + 2 - 1 = t + 1 by omega, sgeXPrev_succ]
  change ∑ t ∈ Finset.Icc (m + 2) k, V2 t ≤ _; rw [← hconv]; linarith

/-- Shared Step 1° weighted telescoping pre-bound (`Eq. (A.20)`) for Algorithm 2
over `k ≥ 1` steps, for any reference map `g` with `b u := g u - gradient f u` and
`δ t u := G t u - g u`. -/
theorem sge_weighted_pre_bound (hf : IsSmoothStronglyConvex μ L f) (hx : x ∈ X)
    (θ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hτ : ∀ t ∈ Finset.Icc 1 k, 0 ≤ τ t) (hθ : ∀ t ∈ Finset.Icc 1 k, 0 ≤ θ t)
    (hα : ∀ t ∈ Finset.Icc 1 k, 0 ≤ α t) (hη : ∀ t ∈ Finset.Icc 1 k, 0 < η t)
    (hη_rel : ∀ t ∈ Finset.Icc 2 k,
      θ (t - 1) = α t * θ t ∧ η t ≤ α t * (η (t - 1) + μ * α (t - 1))) :
    ∑ t ∈ Finset.Icc 1 k,
        θ t * (τ t * (f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t) -
            f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))) -
          (inner ℝ (gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t))
            (x - sgeX X hXne hXclosed hXconv μ α η τ G x₀ t) +
            μ / 2 * ‖sgeX X hXne hXclosed hXconv μ α η τ G x₀ t - x‖ ^ 2)) ≤
      (θ 1 * η 1) / 2 * ‖x₀ - x‖ ^ 2 -
        θ k * (η k + μ * α k) / 2 * ‖sgeZ X hXne hXclosed hXconv μ α η τ G x₀ k - x‖ ^ 2 -
        (∑ t ∈ Finset.Icc 1 k,
          θ t * inner ℝ ((g (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
              gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))) +
            α t • ((g (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
                gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))) -
              (g (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
                gradient f (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)))))
            (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ t - x)) +
        θ k * inner ℝ (gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ k) -
          gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (k - 1)))
          (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ k - x) -
        θ k * (μ / 2) * ‖sgeX X hXne hXclosed hXconv μ α η τ G x₀ k - x‖ ^ 2 +
        θ 1 * μ * α 1 / 2 * ‖x₀ - x‖ ^ 2 +
        ∑ t ∈ Finset.Icc 1 k,
          θ t * (α t * inner ℝ
              (gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
                gradient f (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)))
              (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ (t - 1) -
                sgeZ X hXne hXclosed hXconv μ α η τ G x₀ t) -
            τ t / (2 * L) * ‖gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t) -
              gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))‖ ^ 2 -
            inner ℝ ((G (t - 1) (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
                g (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))) +
              α t • ((G (t - 1) (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
                  g (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))) -
                (G (t - 1) (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
                  g (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)))))
              (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ t - x) -
            η t / 2 * ‖sgeZ X hXne hXclosed hXconv μ α η τ G x₀ (t - 1) -
              sgeZ X hXne hXclosed hXconv μ α η τ G x₀ t‖ ^ 2) := by
  set xSeq := sgeX X hXne hXclosed hXconv μ α η τ G x₀
  set xpSeq := sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀
  set zSeq := sgeZ X hXne hXclosed hXconv μ α η τ G x₀
  set b := fun u ↦ g u - gradient f u
  set δ := fun r u ↦ G r u - g u
  let az := fun t ↦ θ t * (η t / 2 * ‖zSeq (t - 1) - x‖ ^ 2)
  let bz := fun t ↦ θ t * ((η t + μ * α t) / 2 * ‖zSeq t - x‖ ^ 2)
  let ax := fun t ↦ θ t * (μ * α t / 2 * ‖xSeq (t - 1) - x‖ ^ 2)
  let bx := fun t ↦ θ t * (μ / 2 * ‖xSeq t - x‖ ^ 2)
  let ag := fun t ↦ -(θ t * (α t * inner ℝ (gradient f (xSeq (t - 1)) -
    gradient f (xpSeq (t - 1))) (zSeq (t - 1) - x)))
  let bg := fun t ↦ -(θ t * inner ℝ (gradient f (xSeq t) - gradient f (xSeq (t - 1))) (zSeq t - x))
  let biasT := fun t ↦
    θ t * inner ℝ (b (xSeq (t - 1)) + α t • (b (xSeq (t - 1)) - b (xpSeq (t - 1)))) (zSeq t - x)
  let remT := fun t ↦ θ t * (α t * inner ℝ (gradient f (xSeq (t - 1)) -
    gradient f (xpSeq (t - 1))) (zSeq (t - 1) - zSeq t) -
    τ t / (2 * L) * ‖gradient f (xSeq t) - gradient f (xSeq (t - 1))‖ ^ 2 -
    inner ℝ (δ (t - 1) (xSeq (t - 1)) +
      α t • (δ (t - 1) (xSeq (t - 1)) - δ (t - 1) (xpSeq (t - 1)))) (zSeq t - x) -
    η t / 2 * ‖zSeq (t - 1) - zSeq t‖ ^ 2)
  have hsum_le : ∑ t ∈ Finset.Icc 1 k, θ t * (τ t * (f (xSeq t) - f (xSeq (t - 1))) -
      (inner ℝ (gradient f (xSeq t)) (x - xSeq t) + μ / 2 * ‖xSeq t - x‖ ^ 2)) ≤
      ∑ t ∈ Finset.Icc 1 k, ((az t - bz t) + (ax t - bx t) + (ag t - bg t) - biasT t + remT t) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hτs := hτ (s + 1) ht; have hαs := hα (s + 1) ht; have hηs := hη (s + 1) ht
    have hbreg := mul_le_mul_of_nonneg_left (hf.bregman_grad_norm_sq_le (xSeq (s + 1)) (xSeq s)) hτs
    have hsp : inner ℝ (gradient f (xSeq (s + 1))) (x - xSeq (s + 1)) =
        -inner ℝ (gradient f (xSeq (s + 1))) (zSeq (s + 1) - x) -
          τ (s + 1) * inner ℝ (gradient f (xSeq (s + 1))) (xSeq s - xSeq (s + 1)) := by
      rw [sgeX_sub_eq X hXne hXclosed hXconv μ α η τ G x₀ x (by linarith : 1 + τ (s + 1) ≠ 0),
        inner_sub_right, real_inner_smul_right,
        show x - zSeq (s + 1) = -(zSeq (s + 1) - x) by abel, inner_neg_right]
    have hpos : 0 < μ * α (s + 1) + η (s + 1) := by
      have : 0 ≤ μ * α (s + 1) := mul_nonneg hf.mu_pos.le hαs; linarith
    have hprox := proxQuadStep_three_point_le hXne hXclosed hXconv hpos
      (sgeTildeG X hXne hXclosed hXconv μ α η τ G x₀ (s + 1)) (xSeq s) (zSeq s) hx
    dsimp only at hprox; rw [← sgeZ_succ] at hprox
    have hnn_p : 0 ≤ μ * α (s + 1) / 2 * ‖xSeq s - zSeq (s + 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hf.mu_pos.le hαs) zero_le_two) (sq_nonneg _)
    have hGd : gradient f (xSeq (s + 1)) -
        sgeTildeG X hXne hXclosed hXconv μ α η τ G x₀ (s + 1) =
          (gradient f (xSeq (s + 1)) - gradient f (xSeq s)) -
            α (s + 1) • (gradient f (xSeq s) - gradient f (xpSeq s)) -
            (b (xSeq s) + α (s + 1) • (b (xSeq s) - b (xpSeq s))) -
            (δ s (xSeq s) + α (s + 1) • (δ s (xSeq s) - δ s (xpSeq s))) := by
      rw [sgeTildeG_succ]; dsimp only [xSeq, xpSeq, b, δ]; module
    have hid : inner ℝ (gradient f (xSeq (s + 1))) (zSeq (s + 1) - x) -
        inner ℝ (sgeTildeG X hXne hXclosed hXconv μ α η τ G x₀ (s + 1)) (zSeq (s + 1) - x) =
          inner ℝ (gradient f (xSeq (s + 1)) - gradient f (xSeq s)) (zSeq (s + 1) - x) -
            α (s + 1) * inner ℝ (gradient f (xSeq s) - gradient f (xpSeq s)) (zSeq s - x) +
            α (s + 1) * inner ℝ (gradient f (xSeq s) - gradient f (xpSeq s))
              (zSeq s - zSeq (s + 1)) -
            inner ℝ (b (xSeq s) + α (s + 1) • (b (xSeq s) - b (xpSeq s))) (zSeq (s + 1) - x) -
            inner ℝ (δ s (xSeq s) + α (s + 1) • (δ s (xSeq s) - δ s (xpSeq s)))
              (zSeq (s + 1) - x) := by
      rw [← inner_sub_left, hGd, inner_sub_left, inner_sub_left, inner_sub_left,
        real_inner_smul_left]
      have hαsp : inner ℝ (gradient f (xSeq s) - gradient f (xpSeq s)) (zSeq (s + 1) - x) =
          inner ℝ (gradient f (xSeq s) - gradient f (xpSeq s)) (zSeq s - x) -
            inner ℝ (gradient f (xSeq s) - gradient f (xpSeq s)) (zSeq s - zSeq (s + 1)) := by
        conv_lhs => rw [show zSeq (s + 1) - x = (zSeq s - x) - (zSeq s - zSeq (s + 1)) by abel]
        rw [inner_sub_right]
      rw [hαsp]; ring
    have hstep : τ (s + 1) * (f (xSeq (s + 1)) - f (xSeq s)) -
        (inner ℝ (gradient f (xSeq (s + 1))) (x - xSeq (s + 1)) + μ / 2 * ‖xSeq (s + 1) - x‖ ^ 2) ≤
        (η (s + 1) / 2 * ‖zSeq s - x‖ ^ 2 -
            (η (s + 1) + μ * α (s + 1)) / 2 * ‖zSeq (s + 1) - x‖ ^ 2) +
          (μ * α (s + 1) / 2 * ‖xSeq s - x‖ ^ 2 - μ / 2 * ‖xSeq (s + 1) - x‖ ^ 2) +
          (inner ℝ (gradient f (xSeq (s + 1)) - gradient f (xSeq s)) (zSeq (s + 1) - x) -
            α (s + 1) * inner ℝ (gradient f (xSeq s) - gradient f (xpSeq s)) (zSeq s - x)) -
          inner ℝ (b (xSeq s) + α (s + 1) • (b (xSeq s) - b (xpSeq s))) (zSeq (s + 1) - x) +
          (α (s + 1) * inner ℝ (gradient f (xSeq s) - gradient f (xpSeq s))
              (zSeq s - zSeq (s + 1)) -
            τ (s + 1) / (2 * L) * ‖gradient f (xSeq (s + 1)) - gradient f (xSeq s)‖ ^ 2 -
            inner ℝ (δ s (xSeq s) + α (s + 1) • (δ s (xSeq s) - δ s (xpSeq s)))
              (zSeq (s + 1) - x) - η (s + 1) / 2 * ‖zSeq s - zSeq (s + 1)‖ ^ 2) := by
      have : τ (s + 1) * (1 / (2 * L) * ‖gradient f (xSeq (s + 1)) - gradient f (xSeq s)‖ ^ 2) =
          τ (s + 1) / (2 * L) * ‖gradient f (xSeq (s + 1)) - gradient f (xSeq s)‖ ^ 2 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left hstep (hθ (s + 1) ht)
    dsimp only [az, bz, ax, bx, ag, bg, biasT, remT]; simp only [Nat.add_sub_cancel]; linarith
  have htel_z := sum_Icc_telescope_le hk az bz fun t ht ↦ by
    have ht1 : t ∈ Finset.Icc 1 k :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega, (Finset.mem_Icc.mp ht).2⟩
    have hcoef : θ t * η t ≤ θ (t - 1) * (η (t - 1) + μ * α (t - 1)) := by
      have := mul_le_mul_of_nonneg_left (hη_rel t ht).2 (hθ t ht1)
      rw [(hη_rel t ht).1]; linarith
    dsimp only [az, bz]
    have := mul_le_mul_of_nonneg_right hcoef (div_nonneg (sq_nonneg ‖zSeq (t - 1) - x‖) zero_le_two)
    linarith
  have htel_x := sum_Icc_telescope_le hk ax bx fun t ht ↦
    le_of_eq (by dsimp only [ax, bx]; rw [(hη_rel t ht).1]; ring)
  have htel_g := sum_Icc_telescope_le hk ag bg fun t ht ↦ by
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨r, rfl⟩ : ∃ r, t = r + 2 := ⟨t - 2, by omega⟩
    have hrel : θ (r + 1) = α (r + 2) * θ (r + 2) := by
      simpa only [show r + 2 - 1 = r + 1 by omega] using (hη_rel (r + 2) ht).1
    dsimp only [ag, bg]
    simp only [show r + 2 - 1 = r + 1 by omega, Nat.add_sub_cancel,
      show xpSeq (r + 1) = xSeq r from sgeXPrev_succ X hXne hXclosed hXconv μ α η τ G x₀ r]
    exact le_of_eq (by rw [hrel]; ring)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hsum_le
  dsimp only [az, bz, ax, bx, ag, bg] at htel_z htel_x htel_g
  simp only [Nat.sub_self, show xSeq 0 = x₀ from rfl, show xpSeq 0 = x₀ from rfl,
    show zSeq 0 = x₀ from rfl, sub_self, inner_zero_left, mul_zero, neg_zero]
    at htel_z htel_x htel_g
  linarith

private lemma sge_assemble_recursion (hf : IsSmoothStronglyConvex μ L f) (hx : x ∈ X)
    (θ : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (hα1 : α 1 = 0) (hτ1 : 0 ≤ τ 1)
    (hτ_pos : ∀ t ∈ Finset.Icc 2 k, 0 < τ t) (hθη : ∀ t ∈ Finset.Icc 1 k, 0 ≤ θ t ∧ 0 < η t)
    (hα_pos : ∀ t ∈ Finset.Icc 2 k, 0 < α t)
    (hη_rel : ∀ t ∈ Finset.Icc 2 k,
      θ (t - 1) = α t * θ t ∧ η t ≤ α t * (η (t - 1) + μ * α (t - 1)))
    (hLip_rel : ∀ t ∈ Finset.Icc 3 k, 4 * L ≤ η t * τ (t - 1) / α t)
    (hLip_end : 2 * L ≤ η k * τ k) (R12 : ℝ)
    (hD12 : sgeD hXne hXclosed hXconv α η τ G g x₀ x f μ θ 1 +
        sgeD hXne hXclosed hXconv α η τ G g x₀ x f μ θ 2 ≤
      R12 + sgeM hXne hXclosed hXconv α η τ G g x₀ x μ θ 1 +
        sgeM hXne hXclosed hXconv α η τ G g x₀ x μ θ 2) :
    (∑ t ∈ Finset.Icc 1 k,
        θ t * (τ t * (f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t) -
            f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))) -
          (inner ℝ (gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t))
            (x - sgeX X hXne hXclosed hXconv μ α η τ G x₀ t) +
            μ / 2 * ‖sgeX X hXne hXclosed hXconv μ α η τ G x₀ t - x‖ ^ 2))) +
      (θ k / 2) * (η k / 2 + μ * α k) * ‖sgeZ X hXne hXclosed hXconv μ α η τ G x₀ k - x‖ ^ 2 ≤
    (θ 1 * η 1) / 2 * ‖x₀ - x‖ ^ 2 -
      (θ k * μ) / 2 * ‖sgeX X hXne hXclosed hXconv μ α η τ G x₀ k - x‖ ^ 2 -
      (∑ t ∈ Finset.Icc 1 k,
        θ t * inner ℝ ((g (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
            gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))) +
          α t • ((g (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
              gradient f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))) -
            (g (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
              gradient f (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)))))
          (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ t - x)) +
      (R12 + ∑ t ∈ Finset.Icc 3 k,
        (2 * θ t * (1 + α t ^ 2) / η t *
            ‖G (t - 1) (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
              g (sgeX X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))‖ ^ 2 +
          2 * θ t * α t ^ 2 / η t *
            ‖G (t - 1) (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1)) -
              g (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ (t - 1))‖ ^ 2)) +
      ∑ t ∈ Finset.range k,
        θ (t + 1) * inner ℝ (α (t + 1) •
            (G t (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ t) -
              g (sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀ t)) -
          (1 + α (t + 1)) • (G t (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t) -
            g (sgeX X hXne hXclosed hXconv μ α η τ G x₀ t)))
          (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ t - x) := by
  set xSeq := sgeX X hXne hXclosed hXconv μ α η τ G x₀
  set xpSeq := sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀
  set zSeq := sgeZ X hXne hXclosed hXconv μ α η τ G x₀
  set b := fun u ↦ g u - gradient f u
  set δ := fun r u ↦ G r u - g u
  have hpre := sge_weighted_pre_bound hXne hXclosed hXconv α η τ G g x₀ x hf hx θ (by omega)
    (fun t ht ↦ (eq_or_lt_of_le (Finset.mem_Icc.mp ht).1).elim (fun h ↦ h ▸ hτ1)
      fun h ↦ (hτ_pos t (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp ht).2⟩)).le)
    (fun t ht ↦ (hθη t ht).1)
    (fun t ht ↦ (eq_or_lt_of_le (Finset.mem_Icc.mp ht).1).elim (fun h ↦ by rw [← h, hα1])
      fun h ↦ (hα_pos t (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp ht).2⟩)).le)
    (fun t ht ↦ (hθη t ht).2) hη_rel
  let B := fun t ↦ θ t * (τ t / (2 * L)) * ‖gradient f (xSeq t) - gradient f (xSeq (t - 1))‖ ^ 2
  let D := sgeD hXne hXclosed hXconv α η τ G g x₀ x f μ θ
  let V := fun t ↦ 2 * θ t * (1 + α t ^ 2) / η t * ‖δ (t - 1) (xSeq (t - 1))‖ ^ 2 +
    2 * θ t * α t ^ 2 / η t * ‖δ (t - 1) (xpSeq (t - 1))‖ ^ 2
  let M := sgeM hXne hXclosed hXconv α η τ G g x₀ x μ θ
  have hΔ : (∑ t ∈ Finset.Icc 1 k, θ t * (α t * inner ℝ (gradient f (xSeq (t - 1)) -
      gradient f (xpSeq (t - 1))) (zSeq (t - 1) - zSeq t) -
      τ t / (2 * L) * ‖gradient f (xSeq t) - gradient f (xSeq (t - 1))‖ ^ 2 -
      inner ℝ (δ (t - 1) (xSeq (t - 1)) +
        α t • (δ (t - 1) (xSeq (t - 1)) - δ (t - 1) (xpSeq (t - 1)))) (zSeq t - x) -
      η t / 2 * ‖zSeq (t - 1) - zSeq t‖ ^ 2)) =
      (D 1 + D 2 + ∑ t ∈ Finset.Icc 3 k, D t) - ∑ t ∈ Finset.Icc 1 k, B t := by
    rw [← sum_Icc_one_eq_one_two_add hk D, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [D, sgeD, B]; ring
  have hD_ge3 : ∑ t ∈ Finset.Icc 3 k, D t ≤ ∑ t ∈ Finset.Icc 3 k, (B (t - 1) + V t + M t) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht3 := (Finset.mem_Icc.mp ht).1; have htk := (Finset.mem_Icc.mp ht).2
    have ht1 : t ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, htk⟩
    have ht2 : t ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨by omega, htk⟩
    have hxp : xpSeq (t - 1) = xSeq (t - 1 - 1) := by
      obtain ⟨r, rfl⟩ : ∃ r, t = r + 3 := ⟨t - 3, by omega⟩
      exact sgeXPrev_succ X hXne hXclosed hXconv μ α η τ G x₀ (r + 1)
    have hst := sge_delta_step_le hf.L_pos (hθη t ht1).1
      (hθη (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 (hα_pos t ht2) (hθη t ht1).2
      (hτ_pos (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (hη_rel t ht2).1 (hLip_rel t ht)
      (gradient f (xSeq (t - 1)) - gradient f (xpSeq (t - 1)))
      (δ (t - 1) (xSeq (t - 1))) (δ (t - 1) (xpSeq (t - 1))) (zSeq t) (zSeq (t - 1)) x
    dsimp only [D, sgeD, B, V, M, sgeM]; rw [← hxp]; linarith
  have hB1_nn : 0 ≤ B 1 := by
    have := (hθη 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).1; have := hf.L_pos
    dsimp only [B]; positivity
  simp only [Finset.sum_add_distrib] at hD_ge3
  have hBtel := sum_Icc_three_sub_one hk B; have hMall := sum_Icc_one_eq_one_two_add hk M
  have hsum_M : ∑ t ∈ Finset.Icc 1 k, M t = ∑ t ∈ Finset.range k,
      θ (t + 1) * inner ℝ (α (t + 1) • δ t (xpSeq t) -
        (1 + α (t + 1)) • δ t (xSeq t)) (zSeq t - x) := by
    rw [sum_Icc_shift_one 0 k M, Nat.Ico_zero_eq_range]
    exact Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [M, sgeM, xSeq, xpSeq, zSeq, δ]; simp only [Nat.add_sub_cancel]
  have hterm := sge_terminal_cancel hf.L_pos
    (hθη k (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
    (hτ_pos k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)) hLip_end
    (gradient f (xSeq k) - gradient f (xSeq (k - 1))) (zSeq k - x)
  have : θ 1 * μ * α 1 / 2 * ‖x₀ - x‖ ^ 2 = 0 := by rw [hα1]; ring
  dsimp only [B, V] at hΔ hD_ge3 hB1_nn hBtel; linarith

/-- Proposition 4 (`Eq. (A.5)`):
deterministic SGE recursion separating deterministic acceleration terms, persistent bias,
squared stochastic errors, and centered martingale inner products. -/
theorem sge_general_recursion (hf : IsSmoothStronglyConvex μ L f) (hx : x ∈ X)
    (θ : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (hα1 : α 1 = 0) (hτ1 : 0 ≤ τ 1)
    (hτ_pos : ∀ t ∈ Finset.Icc 2 k, 0 < τ t) (hθη : ∀ t ∈ Finset.Icc 1 (k + 1), 0 ≤ θ t ∧ 0 < η t)
    (hα_pos : ∀ t ∈ Finset.Icc 2 k, 0 < α t)
    (hη_rel : ∀ t ∈ Finset.Icc 2 k,
      θ (t - 1) = α t * θ t ∧ η t ≤ α t * (η (t - 1) + μ * α (t - 1)))
    (hLip_rel : ∀ t ∈ Finset.Icc 3 k, 4 * L ≤ η t * τ (t - 1) / α t)
    (hLip_init : 16 * L ^ 2 ≤ η 1 * η 2 / α 2) (hLip_end : 2 * L ≤ η k * τ k) :
    let xSeq := sgeX X hXne hXclosed hXconv μ α η τ G x₀
    let xpSeq := sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀
    let zSeq := sgeZ X hXne hXclosed hXconv μ α η τ G x₀
    let b := fun u ↦ g u - gradient f u
    let δ := fun r u ↦ G r u - g u
    (∑ t ∈ Finset.Icc 1 k,
        θ t * (τ t * (f (xSeq t) - f (xSeq (t - 1))) -
          (inner ℝ (gradient f (xSeq t)) (x - xSeq t) + μ / 2 * ‖xSeq t - x‖ ^ 2))) +
      (θ k / 2) * (η k / 2 + μ * α k) * ‖zSeq k - x‖ ^ 2 ≤
    (θ 1 * η 1) / 2 * ‖x₀ - x‖ ^ 2 - (θ k * μ) / 2 * ‖xSeq k - x‖ ^ 2 -
      (∑ t ∈ Finset.Icc 1 k,
        θ t * inner ℝ (b (xSeq (t - 1)) +
          α t • (b (xSeq (t - 1)) - b (xpSeq (t - 1)))) (zSeq t - x)) +
      (∑ t ∈ Finset.range k,
        (2 * θ (t + 1) * (1 + α (t + 1) ^ 2) / η (t + 1) * ‖δ t (xSeq t)‖ ^ 2 +
          2 * θ (t + 2) * α (t + 2) ^ 2 / η (t + 2) * ‖δ (t + 1) (xSeq t)‖ ^ 2)) +
      ∑ t ∈ Finset.range k,
        θ (t + 1) * inner ℝ (α (t + 1) • δ t (xpSeq t) -
          (1 + α (t + 1)) • δ t (xSeq t)) (zSeq t - x) := by
  intro xSeq xpSeq zSeq b δ
  have hθη_k : ∀ t ∈ Finset.Icc 1 k, 0 ≤ θ t ∧ 0 < η t := fun t ht ↦ hθη t
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩)
  let V1 := fun t ↦ 2 * θ t * (1 + α t ^ 2) / η t * ‖δ (t - 1) (xSeq (t - 1))‖ ^ 2
  let V2 := fun t ↦ 2 * θ t * α t ^ 2 / η t * ‖δ (t - 1) (xpSeq (t - 1))‖ ^ 2
  have h1 := hθη_k 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have h2 := hθη_k 2 (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
  have hα2 := hα_pos 2 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
  have hrel2 : θ 1 = α 2 * θ 2 := (hη_rel 2 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)).1
  have hD12 : sgeD hXne hXclosed hXconv α η τ G g x₀ x f μ θ 1 +
      sgeD hXne hXclosed hXconv α η τ G g x₀ x f μ θ 2 ≤
      (V1 1 + V2 1 + V1 2 + V2 2) + sgeM hXne hXclosed hXconv α η τ G g x₀ x μ θ 1 +
        sgeM hXne hXclosed hXconv α η τ G g x₀ x μ θ 2 := by
    have hn1 := sge_noise_step_le (α 1) h1.1 h1.2 (δ 0 x₀) (δ 0 x₀) (zSeq 1) x₀ x
    have hn2 := sge_noise_step_le (α 2) h2.1 h2.2 (δ 1 (xSeq 1)) (δ 1 x₀) (zSeq 2) (zSeq 1) x
    have hg2_y := inner_le_young (α 2 • (gradient f (xSeq 1) - gradient f x₀))
      (zSeq 1 - zSeq 2) (div_pos h2.2 (by norm_num : (0 : ℝ) < 8))
    rw [show 1 / (4 * (η 2 / 8)) = 2 / η 2 by have := h2.2.ne'; field_simp; ring,
      real_inner_smul_left, norm_smul, Real.norm_of_nonneg hα2.le, mul_pow] at hg2_y
    have hcoef12 : θ 2 * (2 / η 2 * (α 2 ^ 2 * L ^ 2)) ≤ (1 / 8) * (θ 1 * η 1) := by
      have hmul : 16 * L ^ 2 * α 2 ≤ η 1 * η 2 := (le_div_iff₀ hα2).mp hLip_init
      have hbase : 2 * α 2 * L ^ 2 / η 2 ≤ η 1 / 8 := by
        rw [div_le_div_iff₀ h2.2 (by positivity)]; linarith
      have := mul_le_mul_of_nonneg_left hbase h1.1
      have : θ 2 * (2 / η 2 * (α 2 ^ 2 * L ^ 2)) = θ 1 * (2 * α 2 * L ^ 2 / η 2) := by
        rw [hrel2]; ring
      linarith
    have hg2 : θ 2 * (α 2 * inner ℝ (gradient f (xSeq 1) - gradient f x₀) (zSeq 1 - zSeq 2)) ≤
        (1 / 8) * (θ 1 * η 1) * ‖x₀ - zSeq 1‖ ^ 2 +
          (1 / 8) * (θ 2 * η 2) * ‖zSeq 1 - zSeq 2‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hg2_y h2.1
      have := mul_le_mul_of_nonneg_left
        (norm_grad_sgeX_one_sub_sq_le hXne hXclosed hXconv α η τ G x₀ hf hτ1)
        (show 0 ≤ θ 2 * (2 / η 2 * α 2 ^ 2) by have := h2.1; have := h2.2; positivity)
      have := mul_le_mul_of_nonneg_right hcoef12 (sq_nonneg ‖x₀ - zSeq 1‖); linarith
    dsimp only [sgeD, sgeM, V1, V2, xSeq, xpSeq, zSeq, δ] at hn1 hn2 hg2 ⊢
    simp only [Nat.sub_self, show 2 - 1 = 1 by decide, sgeX_zero, sgeXPrev_zero, sgeZ_zero,
      sgeXPrev_succ, sub_self, inner_zero_left, mul_zero, zero_sub] at hn1 ⊢
    linarith
  have hass := sge_assemble_recursion hXne hXclosed hXconv α η τ G g x₀ x hf hx θ hk hα1 hτ1
    hτ_pos hθη_k hα_pos hη_rel hLip_rel hLip_end (V1 1 + V2 1 + V1 2 + V2 2) hD12
  have hsum_V1 : ∑ t ∈ Finset.Icc 1 k, V1 t = ∑ t ∈ Finset.range k,
      2 * θ (t + 1) * (1 + α (t + 1) ^ 2) / η (t + 1) * ‖δ t (xSeq t)‖ ^ 2 := by
    rw [sum_Icc_shift_one 0 k V1, Nat.Ico_zero_eq_range]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [V1]; simp
  have hsum_V2 : ∑ t ∈ Finset.Icc 1 k, V2 t ≤ ∑ t ∈ Finset.range k,
      2 * θ (t + 2) * α (t + 2) ^ 2 / η (t + 2) * ‖δ (t + 1) (xSeq t)‖ ^ 2 := by
    have hins : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hV2_1 : V2 1 = 0 := by dsimp only [V2]; rw [hα1]; ring
    have hkp1 := hθη (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [hins, Finset.sum_insert (by simp), hV2_1, zero_add, ← Nat.Ico_zero_eq_range]
    exact sum_Icc_v2_le_Ico hXne hXclosed hXconv α η τ G g x₀ μ θ (by omega) hkp1.1 hkp1.2
  have hVs : (V1 1 + V2 1 + V1 2 + V2 2) + ∑ t ∈ Finset.Icc 3 k, (V1 t + V2 t) =
      (∑ t ∈ Finset.Icc 1 k, V1 t) + ∑ t ∈ Finset.Icc 1 k, V2 t := by
    rw [Finset.sum_add_distrib, sum_Icc_one_eq_one_two_add hk V1,
      sum_Icc_one_eq_one_two_add hk V2]; ring
  rw [Finset.sum_add_distrib]; dsimp only [V1, V2] at hVs; linarith

/-! ### 4. Tightened `t = 1, 2` Recursion and Single-Step `t = 1` Bound -/

/-- Tightened `t = 1, 2` SGE recursion for `θ 1 = 1`, `θ 2 = 2`, `α 2 = 1 / 2`, `η 1 = η₀`,
`η 2 = η₀ / 2`, and `24 * L ≤ η₀`: replaces the `t = 0` variance term by
`(18 / (35 * η₀)) * ‖δ 0 x₀‖ ^ 2 + (40 / (39 * η₀)) * ‖δ 1 x₀‖ ^ 2` while keeping all `t ≥ 1`
terms in `Finset.Ico 1 k` identical to Proposition 4. -/
theorem sge_recursion_tight_init (hf : IsSmoothStronglyConvex μ L f) (hx : x ∈ X)
    {η₀ : ℝ} (θ : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) (hα1 : α 1 = 0) (hτ1 : 0 ≤ τ 1)
    (hτ_pos : ∀ t ∈ Finset.Icc 2 k, 0 < τ t) (hθη : ∀ t ∈ Finset.Icc 1 (k + 1), 0 ≤ θ t ∧ 0 < η t)
    (hα_pos : ∀ t ∈ Finset.Icc 2 k, 0 < α t)
    (hη_rel : ∀ t ∈ Finset.Icc 2 k,
      θ (t - 1) = α t * θ t ∧ η t ≤ α t * (η (t - 1) + μ * α (t - 1)))
    (hLip_rel : ∀ t ∈ Finset.Icc 3 k, 4 * L ≤ η t * τ (t - 1) / α t)
    (hLip_end : 2 * L ≤ η k * τ k)
    (hθ1 : θ 1 = 1) (hθ2 : θ 2 = 2) (hα2 : α 2 = 1 / 2)
    (hη1 : η 1 = η₀) (hη2 : η 2 = η₀ / 2) (hηL : 24 * L ≤ η₀) :
    let xSeq := sgeX X hXne hXclosed hXconv μ α η τ G x₀
    let xpSeq := sgeXPrev X hXne hXclosed hXconv μ α η τ G x₀
    let zSeq := sgeZ X hXne hXclosed hXconv μ α η τ G x₀
    let b := fun u ↦ g u - gradient f u
    let δ := fun r u ↦ G r u - g u
    (∑ t ∈ Finset.Icc 1 k,
        θ t * (τ t * (f (xSeq t) - f (xSeq (t - 1))) -
          (inner ℝ (gradient f (xSeq t)) (x - xSeq t) + μ / 2 * ‖xSeq t - x‖ ^ 2))) +
      (θ k / 2) * (η k / 2 + μ * α k) * ‖zSeq k - x‖ ^ 2 ≤
    (θ 1 * η 1) / 2 * ‖x₀ - x‖ ^ 2 - (θ k * μ) / 2 * ‖xSeq k - x‖ ^ 2 -
      (∑ t ∈ Finset.Icc 1 k,
        θ t * inner ℝ (b (xSeq (t - 1)) +
          α t • (b (xSeq (t - 1)) - b (xpSeq (t - 1)))) (zSeq t - x)) +
      (18 / (35 * η₀) * ‖δ 0 x₀‖ ^ 2 + 40 / (39 * η₀) * ‖δ 1 x₀‖ ^ 2) +
      (∑ t ∈ Finset.Ico 1 k,
        (2 * θ (t + 1) * (1 + α (t + 1) ^ 2) / η (t + 1) * ‖δ t (xSeq t)‖ ^ 2 +
          2 * θ (t + 2) * α (t + 2) ^ 2 / η (t + 2) * ‖δ (t + 1) (xSeq t)‖ ^ 2)) +
      ∑ t ∈ Finset.range k,
        θ (t + 1) * inner ℝ (α (t + 1) • δ t (xpSeq t) -
          (1 + α (t + 1)) • δ t (xSeq t)) (zSeq t - x) := by
  intro xSeq xpSeq zSeq b δ
  have hθη_k : ∀ t ∈ Finset.Icc 1 k, 0 ≤ θ t ∧ 0 < η t := fun t ht ↦ hθη t
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩)
  have hη₀_pos : 0 < η₀ := by linarith [hf.L_pos]
  have hη₀_ne : η₀ ≠ 0 := hη₀_pos.ne'
  let V1 := fun t ↦ 2 * θ t * (1 + α t ^ 2) / η t * ‖δ (t - 1) (xSeq (t - 1))‖ ^ 2
  let V2 := fun t ↦ 2 * θ t * α t ^ 2 / η t * ‖δ (t - 1) (xpSeq (t - 1))‖ ^ 2
  let R12 : ℝ := 18 / (35 * η₀) * ‖δ 0 x₀‖ ^ 2 + 40 / (39 * η₀) * ‖δ 1 x₀‖ ^ 2 + V1 2
  have hD12 : sgeD hXne hXclosed hXconv α η τ G g x₀ x f μ θ 1 +
      sgeD hXne hXclosed hXconv α η τ G g x₀ x f μ θ 2 ≤
      R12 + sgeM hXne hXclosed hXconv α η τ G g x₀ x μ θ 1 +
        sgeM hXne hXclosed hXconv α η τ G g x₀ x μ θ 2 := by
    have hLη : 8 / η₀ * L ^ 2 ≤ η₀ / 72 := by
      have hsq := (sq_le_sq₀ (by positivity [hf.L_pos]) hη₀_pos.le).mpr hηL
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hη₀_pos (by positivity)]; linarith
    have hy_g := inner_le_young (gradient f (xSeq 1) - gradient f x₀)
      (zSeq 1 - zSeq 2) (by positivity : 0 < η₀ / 32)
    rw [show 1 / (4 * (η₀ / 32)) = 8 / η₀ by field_simp; ring] at hy_g
    have hgrad2 : inner ℝ (gradient f (xSeq 1) - gradient f x₀) (zSeq 1 - zSeq 2) ≤
        η₀ / 72 * ‖x₀ - zSeq 1‖ ^ 2 + η₀ / 32 * ‖zSeq 1 - zSeq 2‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left
        (norm_grad_sgeX_one_sub_sq_le hXne hXclosed hXconv α η τ G x₀ hf hτ1)
        (by positivity : 0 ≤ 8 / η₀)
      have := mul_le_mul_of_nonneg_right hLη (sq_nonneg ‖x₀ - zSeq 1‖); linarith
    have hy_d1 := neg_inner_le_young ((3 : ℝ) • δ 1 (xSeq 1)) (zSeq 2 - zSeq 1)
      (by positivity : 0 < 9 * η₀ / 40)
    rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3),
      mul_pow, norm_sub_rev (zSeq 2) (zSeq 1), show (3 : ℝ) ^ 2 = 9 by norm_num, ← mul_assoc,
      show 1 / (4 * (9 * η₀ / 40)) * 9 = 10 / η₀ by field_simp; ring] at hy_d1
    have hy_d0 := inner_le_young (δ 1 x₀) (zSeq 2 - zSeq 1) (by positivity : 0 < 39 * η₀ / 160)
    rw [show 1 / (4 * (39 * η₀ / 160)) = 40 / (39 * η₀) by field_simp; ring,
      norm_sub_rev (zSeq 2) (zSeq 1)] at hy_d0
    have hy_0 := neg_inner_le_young (δ 0 x₀) (zSeq 1 - x₀) (by positivity : 0 < 35 * η₀ / 72)
    rw [show 1 / (4 * (35 * η₀ / 72)) = 18 / (35 * η₀) by field_simp; ring,
      norm_sub_rev (zSeq 1) x₀] at hy_0
    have hV1_2 : V1 2 = 10 / η₀ * ‖δ 1 (xSeq 1)‖ ^ 2 := by
      dsimp only [V1]; rw [hθ2, hα2, hη2, show 2 - 1 = 1 by decide]; field_simp; ring
    have hM1 : sgeM hXne hXclosed hXconv α η τ G g x₀ x μ θ 1 = -inner ℝ (δ 0 x₀) (x₀ - x) := by
      dsimp only [sgeM, δ]
      simp only [hθ1, hα1, Nat.sub_self, sgeX_zero, sgeZ_zero, zero_smul, zero_sub, add_zero,
        one_smul, inner_neg_left, one_mul]
    have hM2 : sgeM hXne hXclosed hXconv α η τ G g x₀ x μ θ 2 =
        inner ℝ (δ 1 x₀) (zSeq 1 - x) - 3 * inner ℝ (δ 1 (xSeq 1)) (zSeq 1 - x) := by
      dsimp only [sgeM, xSeq, zSeq, δ]
      simp only [hθ2, hα2, show 2 - 1 = 1 by decide, sgeXPrev_succ, sgeX_zero, inner_sub_left,
        real_inner_smul_left]; ring
    have hD1 : sgeD hXne hXclosed hXconv α η τ G g x₀ x f μ θ 1 =
        -inner ℝ (δ 0 x₀) (zSeq 1 - x₀) - inner ℝ (δ 0 x₀) (x₀ - x) -
          η₀ / 2 * ‖x₀ - zSeq 1‖ ^ 2 := by
      dsimp only [sgeD, zSeq, δ]
      simp only [hθ1, hα1, hη1, Nat.sub_self, sgeX_zero, sgeXPrev_zero, sgeZ_zero, zero_smul,
        add_zero, zero_mul, zero_sub]
      rw [show sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 1 - x =
        (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 1 - x₀) + (x₀ - x) by abel, inner_add_right]
      ring
    have hD2 : sgeD hXne hXclosed hXconv α η τ G g x₀ x f μ θ 2 =
        inner ℝ (gradient f (xSeq 1) - gradient f x₀) (zSeq 1 - zSeq 2) -
          3 * inner ℝ (δ 1 (xSeq 1)) (zSeq 2 - zSeq 1) + inner ℝ (δ 1 x₀) (zSeq 2 - zSeq 1) +
          (inner ℝ (δ 1 x₀) (zSeq 1 - x) - 3 * inner ℝ (δ 1 (xSeq 1)) (zSeq 1 - x)) -
          η₀ / 2 * ‖zSeq 1 - zSeq 2‖ ^ 2 := by
      dsimp only [sgeD, xSeq, zSeq, δ]
      simp only [hθ2, hα2, hη2, show 2 - 1 = 1 by decide, sgeXPrev_succ, sgeX_zero]
      rw [show sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 2 - x =
        (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 2 - sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 1) +
        (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 1 - x) by abel]
      simp only [inner_add_right, inner_add_left, inner_sub_left, real_inner_smul_left]; ring
    dsimp only [R12]; rw [hD1, hD2, hV1_2, hM1, hM2]; linarith
  have hass := sge_assemble_recursion hXne hXclosed hXconv α η τ G g x₀ x hf hx θ hk hα1 hτ1
    hτ_pos hθη_k hα_pos hη_rel hLip_rel hLip_end R12 hD12
  have hsum_V1 : V1 2 + ∑ t ∈ Finset.Icc 3 k, V1 t = ∑ t ∈ Finset.Ico 1 k,
      2 * θ (t + 1) * (1 + α (t + 1) ^ 2) / η (t + 1) * ‖δ t (xSeq t)‖ ^ 2 := by
    have h2 : Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [← Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 k), ← h2, sum_Icc_shift_one 1 k V1]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [V1]; simp
  have hkp1 := hθη (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hsum_V2 := sum_Icc_v2_le_Ico hXne hXclosed hXconv α η τ G g x₀ μ θ hk hkp1.1 hkp1.2
  have hsp : ∑ t ∈ Finset.Icc 3 k, (V1 t + V2 t) =
      (∑ t ∈ Finset.Icc 3 k, V1 t) + ∑ t ∈ Finset.Icc 3 k, V2 t := Finset.sum_add_distrib
  rw [Finset.sum_add_distrib]; dsimp only [R12, V1, V2] at hass hsp hsum_V1 hsum_V2; linarith

/-- Single-step `t = 1` SGE base-step bound when `α 1 = 0`, `τ 1 = 0`, `η 1 = η₀`, and
`24 * L ≤ η₀`: directly bounds `f x₁ - f x + (η₀ / 4) * ‖z₁ - x‖ ^ 2` for any `x ∈ X`. -/
theorem sge_step_one_bound (hf : IsSmoothStronglyConvex μ L f) (hx : x ∈ X) {η₀ : ℝ}
    (hα1 : α 1 = 0) (hτ1 : τ 1 = 0) (hη1 : η 1 = η₀) (hηL : 24 * L ≤ η₀) :
    let b := fun u ↦ g u - gradient f u
    let δ := fun r u ↦ G r u - g u
    f (sgeX X hXne hXclosed hXconv μ α η τ G x₀ 1) - f x +
        (η₀ / 4) * ‖sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 1 - x‖ ^ 2 ≤
      (η₀ / 2) * ‖x₀ - x‖ ^ 2 -
        inner ℝ (b x₀) (sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 1 - x) +
        (2 / η₀) * ‖δ 0 x₀‖ ^ 2 - inner ℝ (δ 0 x₀) (x₀ - x) := by
  intro b δ
  set z₁ := sgeZ X hXne hXclosed hXconv μ α η τ G x₀ 1
  have hx₁ : sgeX X hXne hXclosed hXconv μ α η τ G x₀ 1 = z₁ := by
    rw [sgeX_succ X hXne hXclosed hXconv μ α η τ G x₀ 0, hτ1]; simp [z₁]
  have hη₀_pos : 0 < η₀ := by linarith [hf.L_pos]
  have hprox := proxQuadStep_three_point_le hXne hXclosed hXconv
    (by rw [hα1, hη1]; linarith : 0 < μ * α 1 + η 1)
    (sgeTildeG X hXne hXclosed hXconv μ α η τ G x₀ 1) x₀ x₀ hx
  dsimp only at hprox
  rw [show proxQuadStep X hXne hXclosed hXconv (μ * α 1) (η 1)
    (sgeTildeG X hXne hXclosed hXconv μ α η τ G x₀ 1) x₀ x₀ = z₁ from rfl] at hprox
  simp only [sgeTildeG_one, hα1, hη1, mul_zero, zero_div, zero_mul, add_zero] at hprox
  rw [norm_sub_rev x₀ z₁] at hprox
  have hup := hf.quad_upper z₁ x₀; have hlo := hf.quad_lower x x₀
  have hmu_nn : 0 ≤ μ / 2 * ‖x - x₀‖ ^ 2 :=
    mul_nonneg (div_nonneg hf.mu_pos.le zero_le_two) (sq_nonneg _)
  have hgsp : inner ℝ (gradient f x₀) (z₁ - x₀) - inner ℝ (gradient f x₀) (x - x₀) =
      inner ℝ (G 0 x₀) (z₁ - x) - inner ℝ (b x₀) (z₁ - x) -
        inner ℝ (δ 0 x₀) (z₁ - x₀) - inner ℝ (δ 0 x₀) (x₀ - x) := by
    rw [← inner_sub_right, show (z₁ - x₀) - (x - x₀) = z₁ - x by abel,
      show gradient f x₀ = G 0 x₀ - b x₀ - δ 0 x₀ by dsimp only [b, δ]; abel,
      inner_sub_left, inner_sub_left]
    have hδ : inner ℝ (δ 0 x₀) (z₁ - x) =
        inner ℝ (δ 0 x₀) (z₁ - x₀) + inner ℝ (δ 0 x₀) (x₀ - x) := by
      conv_lhs => rw [show z₁ - x = (z₁ - x₀) + (x₀ - x) by abel]
      rw [inner_add_right]
    linarith
  have hy := neg_inner_le_young (δ 0 x₀) (z₁ - x₀) (by positivity : 0 < η₀ / 8)
  rw [show 1 / (4 * (η₀ / 8)) = 2 / η₀ by have := hη₀_pos.ne'; field_simp; ring] at hy
  have := mul_nonneg (by linarith [hf.L_pos] : 0 ≤ η₀ / 2 - L / 2 - η₀ / 8) (sq_nonneg ‖z₁ - x₀‖)
  have := mul_nonneg (by positivity : 0 ≤ η₀ / 4) (sq_nonneg ‖z₁ - x‖)
  rw [hx₁]; linarith

end SgeRecursions

end Papers.arxiv_2610_21139
