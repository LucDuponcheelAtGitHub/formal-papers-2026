module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Daniel Stilck França,
   "Hamiltonian dynamics from pure dissipation", arXiv:2604.18533,
   https://arxiv.org/abs/2604.18533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18533.UpperBound
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Uniqueness and Rigidity of Smooth Purely Dissipative Families (Propositions 1 & 2)

Formalizes Proposition 1 (`mainprop:rigidity`, `main.tex:107-132`) and Proposition 2
(`prop:rigidity`, `main.tex:564-623`, proof `main.tex:625-788`) of `arXiv:2604.18533`,
together with the exact impossibility of generating a non-scalar Hamiltonian by pure dissipation
(`main.tex:63-66`, Eq. `eqvi`) and a compiling counterexample showing that the first-order jump
constraint (Eq. `eq:rigidity_first_order_jump_constraint`, `main.tex:607-611`) holds up to an
additive real scalar multiple of the identity (`H + λ I`) rather than literal matrix equality.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `Papers.arxiv_2604_18533.prop_rigidity_generator`: **Proposition 1** (`mainprop:rigidity`)
  and Part 1 of **Proposition 2** (`prop:rigidity`): any `C²` family `ℒ_{D,δ}` uniformly
  approximating `e^{s ℒ_H}` at rescaled time `s/δ` satisfies `ℒ_{D,0} = 0` and
  `ℒ_{D,δ} = δ ℒ_H + O(δ²)` in diamond norm.
- `Papers.arxiv_2604_18533.prop_rigidity_uniqueness`: any two such smooth families agree up to
  `O(δ²)` in diamond norm (`main.tex:588-591`).
- `Papers.arxiv_2604_18533.pureDissipativeLindbladian_eq_zero_iff` &
  `Papers.arxiv_2604_18533.no_exact_purely_dissipative_hamiltonian`: zero-variance
  characterization and exact impossibility (Eq. `eqvi`, `main.tex:63-66`).
- `Papers.arxiv_2604_18533.prop_rigidity_jumps`: Part 2 of **Proposition 2** (`prop:rigidity`),
  proving `F_{j,0} = c_j I`, the sharp first-order jump constraint
  `∑_j (c_j G_jᴴ - c_j^* G_j)/(2i) = H + λ I`, the gauge-reduced normal form
  `u_j^* F_{j,δ} = √γ_j (I - δ A_j) + O(δ²)` (`c_j ≠ 0`), and `𝒟_{F_{j,δ}} = O(δ²)` (`c_j = 0`).
- `Papers.arxiv_2604_18533.prop_rigidity_jump_constraint_counterexample`: public counterexample
  for literal Eq. `eq:rigidity_first_order_jump_constraint` (`main.tex:607-611`).
-/

public section

namespace Papers.arxiv_2604_18533

open Matrix Complex Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

private lemma hasDerivWithinAt_exp_smul_zero {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (M : E) (t₀ : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) M (Set.Icc 0 t₀) 0 := by
  have h : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) (NormedSpace.exp ((0 : ℝ) • M) * M) 0 :=
    hasDerivAt_exp_smul_const M 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h.hasDerivWithinAt

private lemma eq_of_exp_smul_eq_on_Icc {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] {M₁ M₂ : E} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (heq : ∀ s ∈ Set.Icc (0 : ℝ) t₀, NormedSpace.exp (s • M₁) = NormedSpace.exp (s • M₂)) :
    M₁ = M₂ := by
  have hd1 : HasDerivWithinAt (fun s : ℝ ↦ NormedSpace.exp (s • M₁)) M₁ (Set.Icc 0 t₀) 0 :=
    hasDerivWithinAt_exp_smul_zero M₁ t₀
  have hd2 : HasDerivWithinAt (fun s : ℝ ↦ NormedSpace.exp (s • M₂)) M₂ (Set.Icc 0 t₀) 0 :=
    hasDerivWithinAt_exp_smul_zero M₂ t₀
  have hd1' : HasDerivWithinAt (fun s : ℝ ↦ NormedSpace.exp (s • M₁)) M₂ (Set.Icc 0 t₀) 0 :=
    hd2.congr heq (heq 0 ⟨le_rfl, ht₀.le⟩)
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) t₀) 0 :=
    uniqueDiffOn_Icc ht₀ 0 ⟨le_rfl, ht₀.le⟩
  exact (hd1.derivWithin huniq).symm.trans (hd1'.derivWithin huniq)

private lemma taylor_order_two_on_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hf : ContDiffOn ℝ 2 f (Set.Ico 0 δ₀)) :
    ∃ (M : E) (C : ℝ), 0 ≤ C ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) (δ₀ / 2), ‖f δ - (f 0 + δ • M)‖ ≤ C * δ ^ 2 := by
  have hsub : Set.Icc (0 : ℝ) (δ₀ / 2) ⊆ Set.Ico 0 δ₀ :=
    Set.Icc_subset_Ico_right (half_lt_self hδ₀)
  have hf_icc : ContDiffOn ℝ ((1 : ℕ) + 1) f (Set.Icc 0 (δ₀ / 2)) := by
    have h2 : ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 := by norm_num
    rw [h2]
    exact hf.mono hsub
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound hf_icc
  refine ⟨iteratedDerivWithin 1 f (Set.Icc 0 (δ₀ / 2)) 0, max C 0, le_max_right _ _,
    fun δ hδ ↦ ?_⟩
  have htaylor : taylorWithinEval f 1 (Set.Icc 0 (δ₀ / 2)) 0 δ =
      f 0 + δ • iteratedDerivWithin 1 f (Set.Icc 0 (δ₀ / 2)) 0 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp
  have hbound := hC δ hδ
  rw [htaylor, sub_zero] at hbound
  calc ‖f δ - (f 0 + δ • iteratedDerivWithin 1 f (Set.Icc 0 (δ₀ / 2)) 0)‖
      ≤ C * δ ^ 2 := hbound
    _ ≤ max C 0 * δ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg δ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[instance_reducible]
private noncomputable def superopNormedAlgebraRatR : NormedAlgebra ℚ (Superop ι) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Superop ι)

private lemma bddAbove_approx_set (L₁ L₂ : Superop ι) (t₀ : ℝ) :
    BddAbove { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t₀,
      r = diamondNorm (NormedSpace.exp (s • L₁) - NormedSpace.exp (s • L₂)) } := by
  let _ : NormedAlgebra ℚ (Superop ι) := superopNormedAlgebraRatR
  have hcont : Continuous
      (fun s : ℝ ↦ diamondNorm (NormedSpace.exp (s • L₁) - NormedSpace.exp (s • L₂))) :=
    continuous_diamondNorm.comp
      ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).sub
        (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)))
  have hcomp : IsCompact ((fun s : ℝ ↦
      diamondNorm (NormedSpace.exp (s • L₁) - NormedSpace.exp (s • L₂))) '' Set.Icc 0 t₀) :=
    isCompact_Icc.image hcont
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  refine ⟨M, ?_⟩
  rintro r ⟨s, hs, rfl⟩
  exact hM ⟨s, hs, rfl⟩

/-- **Proposition 1** (`mainprop:rigidity`, `main.tex:107-132`) and **Part 1 of
Proposition 2** (`prop:rigidity`, `main.tex:564-591`, proof `main.tex:625-703`):
for any `C²`-smooth family `ℒ_{D,δ}` on `[0, δ₀)` satisfying the uniform-in-time approximation
`sup_{0 ≤ s ≤ t₀} ‖e^{(s/δ) ℒ_{D,δ}} - e^{s ℒ_H}‖_◇ → 0` as `δ → 0⁺`, we have `ℒ_{D,0} = 0` and
`ℒ_{D,δ} = δ ℒ_H + O(δ²)` in diamond norm. -/
theorem prop_rigidity_generator {L : ℝ → Superop ι} {δ₀ t₀ : ℝ} (hδ₀ : 0 < δ₀) (ht₀ : 0 < t₀)
    (hSmooth : ContDiffOn ℝ 2 L (Set.Ico 0 δ₀)) (H : Matrix ι ι ℂ)
    (hApprox : Tendsto
      (fun δ : ℝ ↦ sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t₀,
        r = diamondNorm
          (NormedSpace.exp ((s / δ) • L δ) - NormedSpace.exp (s • hamiltonianSuperop H)) })
      (𝓝[>] 0) (𝓝 0)) :
    L 0 = 0 ∧
      ∃ (C : ℝ) (δ₁ : ℝ), 0 ≤ C ∧ 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧
        ∀ δ ∈ Set.Ico (0 : ℝ) δ₁,
          diamondNorm (L δ - δ • hamiltonianSuperop H) ≤ C * δ ^ 2 := by
  let _ : NormedAlgebra ℚ (Superop ι) := superopNormedAlgebraRatR
  let LH : Superop ι := hamiltonianSuperop H
  let ε : ℝ → ℝ := fun δ ↦ sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t₀,
    r = diamondNorm (NormedSpace.exp ((s / δ) • L δ) - NormedSpace.exp (s • LH)) }
  have hε_le : ∀ {δ s : ℝ}, 0 < δ → s ∈ Set.Icc (0 : ℝ) t₀ →
      diamondNorm (NormedSpace.exp ((s / δ) • L δ) - NormedSpace.exp (s • LH)) ≤ ε δ := by
    intro δ s _ hs
    have hbdd : BddAbove { r : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) t₀,
        r = diamondNorm (NormedSpace.exp ((u / δ) • L δ) - NormedSpace.exp (u • LH)) } := by
      have hrewrite :
          { r : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) t₀,
            r = diamondNorm (NormedSpace.exp ((u / δ) • L δ) - NormedSpace.exp (u • LH)) } =
          { r : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) t₀,
            r = diamondNorm (NormedSpace.exp (u • (δ⁻¹ • L δ)) - NormedSpace.exp (u • LH)) } := by
        ext r
        simp only [Set.mem_ofPred_eq, smul_smul, div_eq_mul_inv]
      rw [hrewrite]
      exact bddAbove_approx_set (δ⁻¹ • L δ) LH t₀
    exact le_csSup hbdd ⟨s, hs, rfl⟩
  have hL_cont : ContinuousWithinAt L (Set.Ioi 0) 0 := by
    have hc := hSmooth.continuousOn 0 ⟨le_rfl, hδ₀⟩
    exact hc.mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hδ₀)
  -- Step 1: Show L 0 = 0 by testing s = a * δ for arbitrary a > 0 (`main.tex:633-650`).
  have hexp_L0 : ∀ a ∈ Set.Icc (0 : ℝ) (1 : ℝ), NormedSpace.exp (a • L 0) = 1 := fun a ha ↦ by
    rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
    · simp
    have h_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        diamondNorm (NormedSpace.exp (a • L δ) - NormedSpace.exp ((a * δ) • LH)) ≤ ε δ := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos ht₀ ha_pos)] with δ hδ
      have had_mem : a * δ ∈ Set.Icc (0 : ℝ) t₀ := by
        refine ⟨mul_nonneg ha_pos.le hδ.1.le, ?_⟩
        have hlt : δ < t₀ / a := hδ.2
        exact ((lt_div_iff₀' ha_pos).mp hlt).le
      have hdiv : (a * δ) / δ = a := mul_div_cancel_right₀ a hδ.1.ne'
      simpa [hdiv] using hε_le hδ.1 had_mem
    have htend : Tendsto
        (fun δ : ℝ ↦ diamondNorm (NormedSpace.exp (a • L δ) - NormedSpace.exp ((a * δ) • LH)))
        (𝓝[>] 0) (𝓝 (diamondNorm (NormedSpace.exp (a • L 0) - 1))) := by
      have h1 : Tendsto (fun δ : ℝ ↦ NormedSpace.exp (a • L δ)) (𝓝[>] 0)
          (𝓝 (NormedSpace.exp (a • L 0))) :=
        (NormedSpace.exp_continuous.tendsto _).comp ((tendsto_const_nhds.smul hL_cont))
      have h2 : Tendsto (fun δ : ℝ ↦ NormedSpace.exp ((a * δ) • LH)) (𝓝[>] 0) (𝓝 1) := by
        have h2a : Tendsto (fun δ : ℝ ↦ (a * δ) • LH) (𝓝[>] 0) (𝓝 0) := by
          have hmul : Tendsto (fun δ : ℝ ↦ a * δ) (𝓝[>] 0) (𝓝 (a * 0)) :=
            tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
          simpa using hmul.smul (tendsto_const_nhds (x := LH))
        have h2b := (NormedSpace.exp_continuous.tendsto (0 : Superop ι)).comp h2a
        simpa [Function.comp_def, NormedSpace.exp_zero] using h2b
      exact (continuous_diamondNorm.tendsto _).comp (h1.sub h2)
    have hle0 : diamondNorm (NormedSpace.exp (a • L 0) - 1) ≤ 0 :=
      le_of_tendsto_of_tendsto htend hApprox h_ev
    have h0 : diamondNorm (NormedSpace.exp (a • L 0) - 1) = 0 :=
      le_antisymm hle0 (diamondNorm_nonneg _)
    exact sub_eq_zero.mp ((diamondNorm_eq_zero_iff _).mp h0)
  have hL0 : L 0 = 0 := by
    refine eq_of_exp_smul_eq_on_Icc zero_lt_one fun a ha ↦ ?_
    rw [hexp_L0 a ha, smul_zero, NormedSpace.exp_zero]
  -- Step 2: Second-order Taylor expansion L δ = δ • M + O(δ²) (`main.tex:652-661`).
  obtain ⟨M, C_op, hC_op, hTaylor⟩ := taylor_order_two_on_Ico hδ₀ hSmooth
  have hTaylor_dn : ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) (δ₀ / 2), diamondNorm (L δ - δ • M) ≤ C * δ ^ 2 := by
    let K : ℝ := (Fintype.card (ι × ι) : ℝ) * ‖stabilizeCLM (ι := ι)‖
    refine ⟨K * C_op, by positivity, fun δ hδ ↦ ?_⟩
    have h1 := hTaylor δ hδ
    rw [hL0, zero_add] at h1
    calc diamondNorm (L δ - δ • M)
        ≤ K * ‖L δ - δ • M‖ := diamondNorm_le_const_mul_opNorm _
      _ ≤ K * (C_op * δ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (K * C_op) * δ ^ 2 := by ring
  obtain ⟨C, hC, hL_M⟩ := hTaylor_dn
  -- Step 3: Show e^{s M} = e^{s LH} on [0, t₀], hence M = LH (`main.tex:662-703`).
  have hexp_eq : ∀ s ∈ Set.Icc (0 : ℝ) t₀,
      NormedSpace.exp (s • M) = NormedSpace.exp (s • LH) := fun s hs ↦ by
    have hA_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        diamondNorm (NormedSpace.exp (s • M) - NormedSpace.exp (s • LH)) ≤
          t₀ * Real.exp (t₀ * (2 * diamondNorm M + C * (δ₀ / 2))) * (C * δ) + ε δ := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀)] with δ hδ
      have hδ_pos : 0 < δ := hδ.1
      have hδ_icc : δ ∈ Set.Icc (0 : ℝ) (δ₀ / 2) := ⟨hδ_pos.le, hδ.2.le⟩
      let A : Superop ι := δ⁻¹ • L δ
      have hAM : diamondNorm (A - M) ≤ C * δ := by
        have hEq : A - M = δ⁻¹ • (L δ - δ • M) := by
          simp only [A, smul_sub, smul_smul, inv_mul_cancel₀ hδ_pos.ne', one_smul]
        rw [hEq, diamondNorm_real_smul, abs_of_pos (inv_pos.mpr hδ_pos)]
        calc δ⁻¹ * diamondNorm (L δ - δ • M)
            ≤ δ⁻¹ * (C * δ ^ 2) :=
              mul_le_mul_of_nonneg_left (hL_M δ hδ_icc) (inv_nonneg.mpr hδ_pos.le)
          _ = C * δ := by field_simp [hδ_pos.ne']
      have hA_bd : diamondNorm A ≤ diamondNorm M + C * (δ₀ / 2) := by
        have htri : diamondNorm A ≤ diamondNorm (A - M) + diamondNorm M := by
          have := diamondNorm_add_le (A - M) M
          rwa [sub_add_cancel] at this
        have hCδ : C * δ ≤ C * (δ₀ / 2) := mul_le_mul_of_nonneg_left hδ.2.le hC
        linarith
      have hDuh : diamondNorm (NormedSpace.exp (s • A) - NormedSpace.exp (s • M)) ≤
          t₀ * Real.exp (t₀ * (2 * diamondNorm M + C * (δ₀ / 2))) * (C * δ) := by
        have h1 := diamondNorm_exp_sub_exp_le A M hs.1
        have hsum_le : diamondNorm A + diamondNorm M ≤ 2 * diamondNorm M + C * (δ₀ / 2) := by
          linarith
        have hM_nn : 0 ≤ diamondNorm M := diamondNorm_nonneg M
        have hexp_mono : Real.exp (s * (diamondNorm A + diamondNorm M)) ≤
            Real.exp (t₀ * (2 * diamondNorm M + C * (δ₀ / 2))) := by
          refine Real.exp_le_exp.mpr ?_
          have hnn1 : 0 ≤ diamondNorm A + diamondNorm M := add_nonneg (diamondNorm_nonneg A) hM_nn
          have hnn2 : 0 ≤ 2 * diamondNorm M + C * (δ₀ / 2) := by positivity
          exact mul_le_mul hs.2 hsum_le hnn1 ht₀.le
        have hprod1 : s * Real.exp (s * (diamondNorm A + diamondNorm M)) ≤
            t₀ * Real.exp (t₀ * (2 * diamondNorm M + C * (δ₀ / 2))) :=
          mul_le_mul hs.2 hexp_mono (Real.exp_pos _).le ht₀.le
        calc diamondNorm (NormedSpace.exp (s • A) - NormedSpace.exp (s • M))
            ≤ s * Real.exp (s * (diamondNorm A + diamondNorm M)) * diamondNorm (A - M) := h1
          _ ≤ t₀ * Real.exp (t₀ * (2 * diamondNorm M + C * (δ₀ / 2))) * (C * δ) :=
              mul_le_mul hprod1 hAM (diamondNorm_nonneg _) (by positivity)
      have hsym : diamondNorm (NormedSpace.exp (s • M) - NormedSpace.exp (s • A)) =
          diamondNorm (NormedSpace.exp (s • A) - NormedSpace.exp (s • M)) := by
        rw [← diamondNorm_neg, neg_sub]
      have htime : s • A = (s / δ) • L δ := by
        simp only [A, smul_smul, div_eq_mul_inv]
      calc diamondNorm (NormedSpace.exp (s • M) - NormedSpace.exp (s • LH))
          ≤ diamondNorm (NormedSpace.exp (s • M) - NormedSpace.exp (s • A)) +
              diamondNorm (NormedSpace.exp (s • A) - NormedSpace.exp (s • LH)) :=
            diamondNorm_sub_triangle _ _ _
        _ = diamondNorm (NormedSpace.exp (s • A) - NormedSpace.exp (s • M)) +
              diamondNorm (NormedSpace.exp ((s / δ) • L δ) - NormedSpace.exp (s • LH)) := by
            rw [hsym, htime]
        _ ≤ t₀ * Real.exp (t₀ * (2 * diamondNorm M + C * (δ₀ / 2))) * (C * δ) + ε δ :=
            add_le_add hDuh (hε_le hδ_pos hs)
    have hrhs_tend : Tendsto
        (fun δ : ℝ ↦ t₀ * Real.exp (t₀ * (2 * diamondNorm M + C * (δ₀ / 2))) * (C * δ) + ε δ)
        (𝓝[>] 0) (𝓝 0) := by
      have hlin : Tendsto
          (fun δ : ℝ ↦ t₀ * Real.exp (t₀ * (2 * diamondNorm M + C * (δ₀ / 2))) * (C * δ))
          (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun δ : ℝ ↦ C * δ) (𝓝[>] 0) (𝓝 (C * 0)) :=
          tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        simpa using tendsto_const_nhds.mul h0
      have hApprox' : Tendsto ε (𝓝[>] 0) (𝓝 0) := hApprox
      simpa using hlin.add hApprox'
    have hle0 : diamondNorm (NormedSpace.exp (s • M) - NormedSpace.exp (s • LH)) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend hA_ev
    exact sub_eq_zero.mp ((diamondNorm_eq_zero_iff _).mp (le_antisymm hle0 (diamondNorm_nonneg _)))
  have hM_eq : M = LH := eq_of_exp_smul_eq_on_Icc ht₀ hexp_eq
  refine ⟨hL0, C, δ₀ / 2, hC, half_pos hδ₀, (half_lt_self hδ₀).le, fun δ hδ ↦ ?_⟩
  change diamondNorm (L δ - δ • LH) ≤ C * δ ^ 2
  rw [← hM_eq]
  exact hL_M δ ⟨hδ.1, hδ.2.le⟩

/-- Uniqueness up to `O(δ²)` (`main.tex:588-591`): any two `C²`-smooth families approximating the
same Hamiltonian dynamics `e^{s ℒ_H}` at rescaled time `s/δ` differ by `O(δ²)` in diamond norm. -/
theorem prop_rigidity_uniqueness {L₁ L₂ : ℝ → Superop ι} {δ₀ t₀ : ℝ} (hδ₀ : 0 < δ₀) (ht₀ : 0 < t₀)
    (hSmooth₁ : ContDiffOn ℝ 2 L₁ (Set.Ico 0 δ₀)) (hSmooth₂ : ContDiffOn ℝ 2 L₂ (Set.Ico 0 δ₀))
    (H : Matrix ι ι ℂ)
    (hApprox₁ : Tendsto
      (fun δ : ℝ ↦ sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t₀,
        r = diamondNorm
          (NormedSpace.exp ((s / δ) • L₁ δ) - NormedSpace.exp (s • hamiltonianSuperop H)) })
      (𝓝[>] 0) (𝓝 0))
    (hApprox₂ : Tendsto
      (fun δ : ℝ ↦ sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t₀,
        r = diamondNorm
          (NormedSpace.exp ((s / δ) • L₂ δ) - NormedSpace.exp (s • hamiltonianSuperop H)) })
      (𝓝[>] 0) (𝓝 0)) :
    ∃ (C : ℝ) (δ₁ : ℝ), 0 ≤ C ∧ 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧
      ∀ δ ∈ Set.Ico (0 : ℝ) δ₁, diamondNorm (L₁ δ - L₂ δ) ≤ C * δ ^ 2 := by
  obtain ⟨_, C₁, δ₁, hC₁, hδ₁, hδ₁_le, hbd₁⟩ :=
    prop_rigidity_generator hδ₀ ht₀ hSmooth₁ H hApprox₁
  obtain ⟨_, C₂, δ₂, hC₂, hδ₂, hδ₂_le, hbd₂⟩ :=
    prop_rigidity_generator hδ₀ ht₀ hSmooth₂ H hApprox₂
  refine ⟨C₁ + C₂, min δ₁ δ₂, add_nonneg hC₁ hC₂, lt_min hδ₁ hδ₂,
    (min_le_left _ _).trans hδ₁_le, fun δ hδ ↦ ?_⟩
  have h1 := hbd₁ δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
  have h2 := hbd₂ δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩
  have hsym : diamondNorm (δ • hamiltonianSuperop H - L₂ δ) =
      diamondNorm (L₂ δ - δ • hamiltonianSuperop H) := by
    rw [← diamondNorm_neg, neg_sub]
  calc diamondNorm (L₁ δ - L₂ δ)
      ≤ diamondNorm (L₁ δ - δ • hamiltonianSuperop H) +
          diamondNorm (δ • hamiltonianSuperop H - L₂ δ) := diamondNorm_sub_triangle _ _ _
    _ = diamondNorm (L₁ δ - δ • hamiltonianSuperop H) +
          diamondNorm (L₂ δ - δ • hamiltonianSuperop H) := by rw [hsym]
    _ ≤ C₁ * δ ^ 2 + C₂ * δ ^ 2 := add_le_add h1 h2
    _ = (C₁ + C₂) * δ ^ 2 := by ring

/-- Pure-state variance formula (`main.tex:715-727`): for any unit vector `ψ` and operator `F`,
`Tr(|ψ⟩⟨ψ| 𝒟_F(|ψ⟩⟨ψ|)) = -(‖F ψ‖² - |⟨ψ, F ψ⟩|²)`. -/
theorem trace_pureState_mul_dissipator (F : Matrix ι ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    (Cslib.Quantum.pureState ψ * dissipator F (Cslib.Quantum.pureState ψ)).trace =
      -(((‖Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ‖ ^ 2 -
        ‖@inner ℂ (EuclideanSpace ℂ ι) _ ψ
          (Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ)‖ ^ 2 : ℝ) : ℂ)) := by
  let ρ : Matrix ι ι ℂ := Cslib.Quantum.pureState ψ
  have hρ_mul_vec : ∀ A : Matrix ι ι ℂ,
      (ρ * A).trace = @inner ℂ (EuclideanSpace ℂ ι) _ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ) := by
    intro A
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ρ, Cslib.Quantum.pureState_apply,
      PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, RCLike.inner_apply, Matrix.mulVec, dotProduct]
    calc ∑ i : ι, ∑ j : ι, ψ.ofLp i * star (ψ.ofLp j) * A j i
        = ∑ j : ι, ∑ i : ι, A j i * ψ.ofLp i * (starRingEnd ℂ) (ψ.ofLp j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Complex.star_def]; ring
      _ = ∑ j : ι, (∑ i : ι, A j i * ψ.ofLp i) * (starRingEnd ℂ) (ψ.ofLp j) := by
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  have hρ_sq : ρ * ρ = ρ := by
    ext i j
    simp only [Matrix.mul_apply, ρ, Cslib.Quantum.pureState_apply]
    have hnorm : ∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k = 1 := by
      have hsq : (‖ψ‖ ^ 2 : ℝ) = 1 := by rw [hψ]; norm_num
      have hsum : ∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Complex.conj_mul', Complex.ofReal_pow]
      rw [hsum, hsq, Complex.ofReal_one]
    calc ∑ k : ι, ψ.ofLp i * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))
        = (ψ.ofLp i * star (ψ.ofLp j)) * ∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hnorm, mul_one]
  have hterm1 : (ρ * (F * ρ * Fᴴ)).trace =
      ((‖@inner ℂ (EuclideanSpace ℂ ι) _ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ)‖ ^ 2 : ℝ) : ℂ) := by
    have hρFρ : ρ * F * ρ = (ρ * F).trace • ρ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag, ρ,
        Cslib.Quantum.pureState_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have h1 : (ρ * (F * ρ * Fᴴ)).trace = (ρ * F).trace * (ρ * Fᴴ).trace := by
      have hassoc : ρ * (F * ρ * Fᴴ) = (ρ * F * ρ) * Fᴴ := by simp [Matrix.mul_assoc]
      rw [hassoc, hρFρ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h2 : (ρ * Fᴴ).trace = star ((ρ * F).trace) := by
      have hρh : ρᴴ = ρ := (Cslib.Quantum.posSemidef_pureState ψ).isHermitian.eq
      calc (ρ * Fᴴ).trace = ((F * ρ)ᴴ).trace := by rw [Matrix.conjTranspose_mul, hρh]
        _ = star ((F * ρ).trace) := Matrix.trace_conjTranspose _
        _ = star ((ρ * F).trace) := by rw [Matrix.trace_mul_comm]
    rw [h1, h2, hρ_mul_vec F, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hterm2 : (ρ * (Fᴴ * F * ρ)).trace =
      ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ‖ ^ 2 : ℝ) : ℂ) := by
    have hcyc : (ρ * (Fᴴ * F * ρ)).trace = (ρ * (Fᴴ * F)).trace := by
      calc (ρ * (Fᴴ * F * ρ)).trace = ((ρ * (Fᴴ * F)) * ρ).trace := by simp [Matrix.mul_assoc]
        _ = (ρ * (ρ * (Fᴴ * F))).trace := Matrix.trace_mul_comm _ _
        _ = ((ρ * ρ) * (Fᴴ * F)).trace := by simp [Matrix.mul_assoc]
        _ = (ρ * (Fᴴ * F)).trace := by rw [hρ_sq]
    rw [hcyc, hρ_mul_vec (Fᴴ * F)]
    have hinner :
        @inner ℂ (EuclideanSpace ℂ ι) _ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) (Fᴴ * F) ψ) =
        @inner ℂ (EuclideanSpace ℂ ι) _ (Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ) := by
      simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, RCLike.inner_apply]
      have hcomm : ∀ v w : ι → ℂ, (∑ i, w i * (starRingEnd ℂ) (v i)) = star v ⬝ᵥ w := fun v w ↦ by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm]
      rw [hcomm, hcomm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [hinner, inner_self_eq_norm_sq_to_K]
    simp
  have hterm3 : (ρ * (ρ * (Fᴴ * F))).trace =
      ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mul_assoc, hρ_sq]
    have hcyc : (ρ * (Fᴴ * F)).trace = (ρ * (Fᴴ * F * ρ)).trace := by
      calc (ρ * (Fᴴ * F)).trace = ((ρ * ρ) * (Fᴴ * F)).trace := by rw [hρ_sq]
        _ = (ρ * (ρ * (Fᴴ * F))).trace := by simp [Matrix.mul_assoc]
        _ = ((ρ * (Fᴴ * F)) * ρ).trace := Matrix.trace_mul_comm _ _
        _ = (ρ * (Fᴴ * F * ρ)).trace := by simp [Matrix.mul_assoc]
    rw [hcyc, hterm2]
  change (ρ * dissipator F ρ).trace = _
  simp only [dissipator_apply, mul_sub, Matrix.mul_smul, mul_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_add, hterm1, hterm2, hterm3, smul_eq_mul, Complex.ofReal_sub]
  ring

/-- Zero variance on all unit vectors forces a matrix to be a scalar multiple of the identity
(`main.tex:728-732`). -/
theorem eq_scalar_mul_one_of_zero_variance (F : Matrix ι ι ℂ)
    (hvar : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ‖ ^ 2 =
        ‖@inner ℂ (EuclideanSpace ℂ ι) _ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ)‖ ^ 2) :
    ∃ c : ℂ, F = c • (1 : Matrix ι ι ℂ) := by
  have heig : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
      Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ =
        (@inner ℂ (EuclideanSpace ℂ ι) _ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ)) • ψ := by
    intro ψ hψ
    let v : EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (𝕜 := ℂ) F ψ
    let α : ℂ := @inner ℂ (EuclideanSpace ℂ ι) _ ψ v
    have hnorm_sq : ‖v - α • ψ‖ ^ 2 = 0 := by
      have hexp : ‖v - α • ψ‖ ^ 2 = ‖v‖ ^ 2 - ‖α‖ ^ 2 := by
        have h1 : ‖v - α • ψ‖ ^ 2 = ‖v‖ ^ 2 - 2 * RCLike.re (@inner ℂ _ _ v (α • ψ)) +
            ‖α • ψ‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) v (α • ψ)
        rw [h1, norm_smul, hψ, mul_one, inner_smul_right]
        have hconj : @inner ℂ (EuclideanSpace ℂ ι) _ v ψ = star α :=
          (inner_conj_symm v ψ).symm
        rw [hconj, show α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) by
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]]
        simp only [RCLike.re_to_complex, Complex.ofReal_re]
        ring
      rw [hexp, hvar ψ hψ, sub_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    let e : ι → EuclideanSpace ℂ ι := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℂ))
    have he_norm : ∀ i : ι, ‖e i‖ = 1 := fun i ↦ by
      rw [EuclideanSpace.norm_eq]
      have hterm : ∀ x : ι, ‖(e i).ofLp x‖ ^ 2 = if x = i then (1 : ℝ) else 0 := fun x ↦ by
        by_cases hx : x = i <;> simp [e, hx]
      simp [hterm]
    have hFe : ∀ i : ι, ∃ lam_i : ℂ, Matrix.toEuclideanCLM (𝕜 := ℂ) F (e i) = lam_i • e i :=
      fun i ↦
        ⟨@inner ℂ _ _ (e i) (Matrix.toEuclideanCLM (𝕜 := ℂ) F (e i)), heig (e i) (he_norm i)⟩
    choose lam hlam using hFe
    have hlam_eq : ∀ i : ι, lam i = lam i₀ := fun i ↦ by
      by_cases hi : i = i₀
      · rw [hi]
      · let w : EuclideanSpace ℂ ι := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (e i + e i₀)
        have hw_norm : ‖w‖ = 1 := by
          have hsum_norm : ‖e i + e i₀‖ = Real.sqrt 2 := by
            have hsq : ‖e i + e i₀‖ ^ 2 = 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              have hterms : ∀ k : ι, ‖(e i + e i₀).ofLp k‖ ^ 2 =
                  (if k = i then (1 : ℝ) else 0) + (if k = i₀ then 1 else 0) := fun k ↦ by
                by_cases hki : k = i <;> by_cases hki0 : k = i₀
                · exact False.elim (hi (hki.symm.trans hki0))
                · simp [e, hki, hi]
                · simp [e, hki0, Ne.symm hi]
                · simp [e, hki, hki0]
              simp only [hterms, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte]
              norm_num
            rw [← Real.sqrt_sq (norm_nonneg _), hsq]
          rw [norm_smul, hsum_norm, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg 2),
            inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)]
        obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, Matrix.toEuclideanCLM (𝕜 := ℂ) F w = μ • w :=
          ⟨@inner ℂ _ _ w (Matrix.toEuclideanCLM (𝕜 := ℂ) F w), heig w hw_norm⟩
        have hFw : Matrix.toEuclideanCLM (𝕜 := ℂ) F (e i + e i₀) = μ • (e i + e i₀) := by
          have hscale : (Real.sqrt 2 : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) F w =
              Matrix.toEuclideanCLM (𝕜 := ℂ) F (e i + e i₀) := by
            rw [← map_smul]
            congr 1
            simp only [w, smul_smul]
            have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
            rw [mul_inv_cancel₀ hne2, one_smul]
          rw [← hscale, hμ, smul_comm]
          congr 1
          simp only [w, smul_smul]
          have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
          rw [mul_inv_cancel₀ hne2, one_smul]
        rw [map_add, hlam i, hlam i₀, smul_add] at hFw
        have hi_coord := congrFun (congrArg WithLp.ofLp hFw) i
        have hi0_coord := congrFun (congrArg WithLp.ofLp hFw) i₀
        have hi_ne : i₀ ≠ i := Ne.symm hi
        simp only [PiLp.add_apply, PiLp.smul_apply, e, Pi.single_eq_same,
          Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi_ne, smul_eq_mul, mul_one, mul_zero,
          add_zero, zero_add] at hi_coord hi0_coord
        exact hi_coord.trans hi0_coord.symm
    refine ⟨lam i₀, ?_⟩
    ext a b
    have hFb := congrFun (congrArg WithLp.ofLp (hlam b)) a
    rw [Matrix.ofLp_toEuclideanCLM] at hFb
    simp only [e, Matrix.mulVec_single, PiLp.smul_apply, smul_eq_mul,
      hlam_eq b, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] at hFb ⊢
    simpa [mul_ite] using hFb.symm
  · refine ⟨0, ?_⟩
    ext i; exact False.elim (hne ⟨i⟩)

/-- A purely dissipative Lindbladian vanishes iff every jump operator is a scalar multiple of the
identity (`main.tex:711-732`). -/
theorem pureDissipativeLindbladian_eq_zero_iff {m : ℕ} (F : Fin m → Matrix ι ι ℂ) :
    pureDissipativeLindbladian Finset.univ F = 0 ↔ ∀ j : Fin m, ∃ c : ℂ, F j = c • 1 := by
  constructor
  · intro hzero j
    refine eq_scalar_mul_one_of_zero_variance (F j) fun ψ hψ ↦ ?_
    have htr0 :
        (Cslib.Quantum.pureState ψ *
          pureDissipativeLindbladian Finset.univ F (Cslib.Quantum.pureState ψ)).trace = 0 := by
      rw [hzero]; simp
    rw [pureDissipativeLindbladian_apply, Finset.mul_sum, Matrix.trace_sum] at htr0
    have hsum :
        ∑ k : Fin m, (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (F k) ψ‖ ^ 2 -
          ‖@inner ℂ (EuclideanSpace ℂ ι) _ ψ
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (F k) ψ)‖ ^ 2) = 0 := by
      have hre := congrArg Complex.re htr0
      simp only [trace_pureState_mul_dissipator (hψ := hψ), Complex.re_sum, Complex.neg_re,
        Complex.ofReal_re, Complex.zero_re, Finset.sum_neg_distrib, neg_eq_zero] at hre
      exact hre
    have hnn : ∀ k : Fin m, 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (F k) ψ‖ ^ 2 -
        ‖@inner ℂ (EuclideanSpace ℂ ι) _ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) (F k) ψ)‖ ^ 2 := by
      intro k
      have hcs := @norm_inner_le_norm ℂ (EuclideanSpace ℂ ι) _ _ _ ψ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (F k) ψ)
      rw [hψ, one_mul] at hcs
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      linarith
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp hsum j (Finset.mem_univ j)
    linarith
  · intro hscalar
    rw [pureDissipativeLindbladian_eq_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨c, hc⟩ := hscalar j
    rw [hc, dissipator_scalar_mul_one]

/-- Characterization of equality of Hamiltonian generators: `ℒ_{H₁} = ℒ_{H₂}` iff `H₁` and `H₂`
differ by a scalar multiple of the identity (`main.tex:134`). -/
theorem hamiltonianSuperop_eq_iff (H₁ H₂ : Matrix ι ι ℂ) :
    hamiltonianSuperop H₁ = hamiltonianSuperop H₂ ↔ ∃ c : ℂ, H₁ = H₂ + c • (1 : Matrix ι ι ℂ) := by
  constructor
  · intro heq
    let D : Matrix ι ι ℂ := H₁ - H₂
    have hcomm : ∀ ρ : Matrix ι ι ℂ, D * ρ = ρ * D := fun ρ ↦ by
      have h0 : hamiltonianSuperop D ρ = 0 := by
        have hsub : hamiltonianSuperop D = hamiltonianSuperop H₁ - hamiltonianSuperop H₂ := by
          ext X a b
          simp [D, hamiltonianSuperop_apply, sub_mul, mul_sub]
          ring
        rw [hsub, heq, sub_self]; rfl
      rw [hamiltonianSuperop_apply, smul_eq_zero] at h0
      have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
      exact sub_eq_zero.mp (h0.resolve_left hI)
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      refine ⟨D i₀ i₀, ?_⟩
      have hD_eq : D = D i₀ i₀ • (1 : Matrix ι ι ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          have h := congrFun (congrFun (hcomm (Matrix.single i i₀ (1 : ℂ))) i) i₀
          simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply] using h
        · have h := congrFun (congrFun (hcomm (Matrix.single j j (1 : ℂ))) i) j
          simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, hij, Ne.symm hij] using h
      exact show H₁ = H₂ + D i₀ i₀ • 1 by rw [← hD_eq]; simp [D]
    · refine ⟨0, ?_⟩
      ext i; exact False.elim (hne ⟨i⟩)
  · rintro ⟨c, rfl⟩
    exact hamiltonianSuperop_add_smul_one H₂ c

/-- For Hermitian matrices, `ℒ_{H₁} = ℒ_{H₂}` iff `H₁ = H₂ + μ I` for a real scalar `μ`. -/
theorem hamiltonianSuperop_eq_iff_real {H₁ H₂ : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian)
    (hH₂ : H₂.IsHermitian) :
    hamiltonianSuperop H₁ = hamiltonianSuperop H₂ ↔
      ∃ μ : ℝ, H₁ = H₂ + (μ : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [hamiltonianSuperop_eq_iff]
  constructor
  · rintro ⟨c, hc⟩
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      have hconj : star c = c := by
        have h1 : (H₁ - H₂)ᴴ = H₁ - H₂ := by
          rw [Matrix.conjTranspose_sub, hH₁.eq, hH₂.eq]
        have h2 : H₁ - H₂ = c • (1 : Matrix ι ι ℂ) := by rw [hc]; abel
        rw [h2] at h1
        have hdiag := congrFun (congrFun h1 i₀) i₀
        simpa [Matrix.conjTranspose_apply, Matrix.one_apply] using hdiag
      refine ⟨c.re, ?_⟩
      have hc_real : (c.re : ℂ) = c :=
        Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hconj)
      rwa [hc_real]
    · refine ⟨0, ?_⟩
      ext i; exact False.elim (hne ⟨i⟩)
  · rintro ⟨μ, hμ⟩
    exact ⟨(μ : ℂ), hμ⟩

/-- Exact impossibility of generating a non-scalar Hamiltonian by pure dissipation
(`main.tex:63-66`, Eq. `eqvi`): if `∑_j 𝒟_{F_j} = ℒ_H`, then `ℒ_H = 0` and `H = c I`. -/
theorem no_exact_purely_dissipative_hamiltonian {m : ℕ} (F : Fin m → Matrix ι ι ℂ)
    (H : Matrix ι ι ℂ)
    (heq : pureDissipativeLindbladian Finset.univ F = hamiltonianSuperop H) :
    hamiltonianSuperop H = 0 ∧ ∃ c : ℂ, H = c • (1 : Matrix ι ι ℂ) := by
  have hL0 : pureDissipativeLindbladian Finset.univ F = 0 := by
    rw [pureDissipativeLindbladian_eq_zero_iff]
    intro j
    refine eq_scalar_mul_one_of_zero_variance (F j) fun ψ hψ ↦ ?_
    let ρ : Matrix ι ι ℂ := Cslib.Quantum.pureState ψ
    have htrH : (ρ * hamiltonianSuperop H ρ).trace = 0 := by
      rw [hamiltonianSuperop_apply, Matrix.mul_smul, mul_sub, Matrix.trace_smul, Matrix.trace_sub]
      have hcyc : (ρ * (H * ρ)).trace = (ρ * (ρ * H)).trace := by
        calc (ρ * (H * ρ)).trace = ((ρ * H) * ρ).trace := by simp [Matrix.mul_assoc]
          _ = (ρ * (ρ * H)).trace := Matrix.trace_mul_comm _ _
      rw [hcyc, sub_self, smul_zero]
    have htr0 : (ρ * pureDissipativeLindbladian Finset.univ F ρ).trace = 0 := by
      rw [heq]; exact htrH
    rw [pureDissipativeLindbladian_apply, Finset.mul_sum, Matrix.trace_sum] at htr0
    have hsum :
        ∑ k : Fin m, (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (F k) ψ‖ ^ 2 -
          ‖@inner ℂ (EuclideanSpace ℂ ι) _ ψ
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (F k) ψ)‖ ^ 2) = 0 := by
      have hre := congrArg Complex.re htr0
      simp only [ρ, trace_pureState_mul_dissipator (hψ := hψ), Complex.re_sum, Complex.neg_re,
        Complex.ofReal_re, Complex.zero_re, Finset.sum_neg_distrib, neg_eq_zero] at hre
      exact hre
    have hnn : ∀ k : Fin m, 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (F k) ψ‖ ^ 2 -
        ‖@inner ℂ (EuclideanSpace ℂ ι) _ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) (F k) ψ)‖ ^ 2 := by
      intro k
      have hcs := @norm_inner_le_norm ℂ (EuclideanSpace ℂ ι) _ _ _ ψ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (F k) ψ)
      rw [hψ, one_mul] at hcs
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      linarith
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp hsum j (Finset.mem_univ j)
    linarith
  have hLH0 : hamiltonianSuperop H = 0 := heq.symm.trans hL0
  have hH_sc : ∃ c : ℂ, H = c • (1 : Matrix ι ι ℂ) := by
    have h := (hamiltonianSuperop_eq_iff H 0).mp (by rw [hLH0, hamiltonianSuperop_zero])
    simpa using h
  exact ⟨hLH0, hH_sc⟩

/-- One-jump first-order expansion (`main.tex:738-757`): for `F = c I + δ G + R` with
`‖R‖ ≤ C_R δ²`, the dissipator satisfies
`𝒟_F = δ ℒ_{(c Gᴴ - c^* G)/(2i)} + O(δ²)` in diamond norm. -/
theorem dissipator_expansion_of_scalar_plus_linear (c : ℂ) (G R : Matrix ι ι ℂ) (δ : ℝ) :
    dissipator (c • (1 : Matrix ι ι ℂ) + (δ : ℂ) • G + R) -
      δ • hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c • Gᴴ - star c • G)) =
      (δ ^ 2) • dissipator G +
      hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c • Rᴴ - star c • R)) +
      (dissipator ((δ : ℂ) • G + R) - (δ ^ 2) • dissipator G) := by
  have hbase : ∀ (X : Matrix ι ι ℂ),
      dissipator (c • (1 : Matrix ι ι ℂ) + X) =
        hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c • Xᴴ - star c • X)) + dissipator X := fun X ↦ by
    ext ρ a b
    change dissipator (c • (1 : Matrix ι ι ℂ) + X) ρ a b =
      (hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c • Xᴴ - star c • X)) ρ + dissipator X ρ) a b
    simp only [dissipator_apply, hamiltonianSuperop_apply, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, add_mul, mul_add, sub_mul, mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI : ∀ z : ℂ, (-I : ℂ) * ((2 * I : ℂ)⁻¹ * z) = -(2⁻¹ : ℂ) * z := fun z ↦ by
      rw [← mul_assoc]
      have hne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hc : (-I : ℂ) * (2 * I)⁻¹ = -(2⁻¹ : ℂ) := by field_simp
      rw [hc]
    simp only [hI]
    ring
  rw [add_assoc (c • (1 : Matrix ι ι ℂ)), hbase ((δ : ℂ) • G + R)]
  have hlin :
      hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c • ((δ : ℂ) • G + R)ᴴ - star c • ((δ : ℂ) • G + R))) =
      δ • hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c • Gᴴ - star c • G)) +
      hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c • Rᴴ - star c • R)) := by
    have hmat :
        ((2 * I : ℂ)⁻¹) • (c • ((δ : ℂ) • G + R)ᴴ - star c • ((δ : ℂ) • G + R)) =
        (δ : ℂ) • (((2 * I : ℂ)⁻¹) • (c • Gᴴ - star c • G)) +
        ((2 * I : ℂ)⁻¹) • (c • Rᴴ - star c • R) := by
      ext a b
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmat, hamiltonianSuperop_add, hamiltonianSuperop_real_smul]
  rw [hlin]
  abel

private lemma diamondNorm_dissipator_sub_le (A B : Matrix ι ι ℂ) :
    diamondNorm (dissipator A - dissipator B) ≤ 2 * (‖A‖ + ‖B‖) * ‖A - B‖ := by
  refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
  have hX0 : 0 ≤ X.traceNorm := Matrix.traceNorm_nonneg X
  rw [stabilize_sub, stabilize_dissipator, stabilize_dissipator]
  change (dissipator (A ⊗ₖ (1 : Matrix ι ι ℂ)) X -
      dissipator (B ⊗ₖ (1 : Matrix ι ι ℂ)) X).traceNorm ≤ 2 * (‖A‖ + ‖B‖) * ‖A - B‖
  set P : Matrix (ι × ι) (ι × ι) ℂ := A ⊗ₖ (1 : Matrix ι ι ℂ)
  set Q : Matrix (ι × ι) (ι × ι) ℂ := B ⊗ₖ (1 : Matrix ι ι ℂ)
  have hP : ‖P‖ ≤ ‖A‖ := l2OpNorm_kronecker_one_le A
  have hQ : ‖Q‖ ≤ ‖B‖ := l2OpNorm_kronecker_one_le B
  have hPQ : ‖P - Q‖ ≤ ‖A - B‖ := by
    have hsub : P - Q = (A - B) ⊗ₖ (1 : Matrix ι ι ℂ) := by
      ext p q; simp [P, Q, Matrix.kroneckerMap_apply, sub_mul]
    rw [hsub]
    exact l2OpNorm_kronecker_one_le (A - B)
  have hsplit1 : P * X * Pᴴ - Q * X * Qᴴ = (P - Q) * X * Pᴴ + Q * X * (P - Q)ᴴ := by
    simp only [sub_mul, mul_sub, Matrix.conjTranspose_sub]; abel
  have hsplit2 : Pᴴ * P - Qᴴ * Q = (P - Q)ᴴ * P + Qᴴ * (P - Q) := by
    simp only [sub_mul, mul_sub, Matrix.conjTranspose_sub]; abel
  have hPQ_tr : (P * X * Pᴴ - Q * X * Qᴴ).traceNorm ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
    rw [hsplit1]
    have ht1 : ((P - Q) * X * Pᴴ).traceNorm ≤ ‖A - B‖ * ‖A‖ := by
      calc ((P - Q) * X * Pᴴ).traceNorm
          ≤ ((P - Q) * X).traceNorm * ‖Pᴴ‖ := traceNorm_mul_le_traceNorm_mul_l2OpNorm _ _
        _ ≤ (‖P - Q‖ * X.traceNorm) * ‖Pᴴ‖ :=
            mul_le_mul_of_nonneg_right (traceNorm_mul_le_l2OpNorm_mul_traceNorm _ _) (norm_nonneg _)
        _ ≤ (‖A - B‖ * 1) * ‖A‖ := by
            rw [Matrix.l2_opNorm_conjTranspose]; gcongr
        _ = ‖A - B‖ * ‖A‖ := by ring
    have ht2 : (Q * X * (P - Q)ᴴ).traceNorm ≤ ‖B‖ * ‖A - B‖ := by
      calc (Q * X * (P - Q)ᴴ).traceNorm
          ≤ (Q * X).traceNorm * ‖(P - Q)ᴴ‖ := traceNorm_mul_le_traceNorm_mul_l2OpNorm _ _
        _ ≤ (‖Q‖ * X.traceNorm) * ‖(P - Q)ᴴ‖ :=
            mul_le_mul_of_nonneg_right (traceNorm_mul_le_l2OpNorm_mul_traceNorm _ _) (norm_nonneg _)
        _ ≤ (‖B‖ * 1) * ‖A - B‖ := by
            rw [Matrix.l2_opNorm_conjTranspose]; gcongr
        _ = ‖B‖ * ‖A - B‖ := by ring
    calc ((P - Q) * X * Pᴴ + Q * X * (P - Q)ᴴ).traceNorm
        ≤ ((P - Q) * X * Pᴴ).traceNorm + (Q * X * (P - Q)ᴴ).traceNorm := Matrix.traceNorm_add_le _ _
      _ ≤ ‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖ := add_le_add ht1 ht2
      _ = (‖A‖ + ‖B‖) * ‖A - B‖ := by ring
  have hnorm_sq : ‖Pᴴ * P - Qᴴ * Q‖ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
    rw [hsplit2]
    calc ‖(P - Q)ᴴ * P + Qᴴ * (P - Q)‖
        ≤ ‖(P - Q)ᴴ * P‖ + ‖Qᴴ * (P - Q)‖ := norm_add_le _ _
      _ ≤ ‖(P - Q)ᴴ‖ * ‖P‖ + ‖Qᴴ‖ * ‖P - Q‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = ‖P - Q‖ * ‖P‖ + ‖Q‖ * ‖P - Q‖ := by
          rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
      _ ≤ ‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖ := by gcongr
      _ = (‖A‖ + ‖B‖) * ‖A - B‖ := by ring
  have hdiff_eq : dissipator P X - dissipator Q X =
      (P * X * Pᴴ - Q * X * Qᴴ) +
        -((2⁻¹ : ℂ) • ((Pᴴ * P - Qᴴ * Q) * X + X * (Pᴴ * P - Qᴴ * Q))) := by
    simp only [dissipator_apply, sub_mul, mul_sub, smul_add, smul_sub]
    abel
  rw [hdiff_eq]
  have hhalf : ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) := by simp
  calc ((P * X * Pᴴ - Q * X * Qᴴ) +
          -((2⁻¹ : ℂ) • ((Pᴴ * P - Qᴴ * Q) * X + X * (Pᴴ * P - Qᴴ * Q)))).traceNorm
      ≤ (P * X * Pᴴ - Q * X * Qᴴ).traceNorm +
          (-((2⁻¹ : ℂ) • ((Pᴴ * P - Qᴴ * Q) * X + X * (Pᴴ * P - Qᴴ * Q)))).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ = (P * X * Pᴴ - Q * X * Qᴴ).traceNorm +
          2⁻¹ * ((Pᴴ * P - Qᴴ * Q) * X + X * (Pᴴ * P - Qᴴ * Q)).traceNorm := by
        rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul, hhalf]
    _ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ +
          2⁻¹ * (((Pᴴ * P - Qᴴ * Q) * X).traceNorm + (X * (Pᴴ * P - Qᴴ * Q)).traceNorm) := by
        gcongr
        exact Matrix.traceNorm_add_le _ _
    _ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ +
          2⁻¹ * (‖Pᴴ * P - Qᴴ * Q‖ * X.traceNorm + X.traceNorm * ‖Pᴴ * P - Qᴴ * Q‖) := by
        gcongr
        · exact traceNorm_mul_le_l2OpNorm_mul_traceNorm _ _
        · exact traceNorm_mul_le_traceNorm_mul_l2OpNorm _ _
    _ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ +
          2⁻¹ * (((‖A‖ + ‖B‖) * ‖A - B‖) * 1 + 1 * ((‖A‖ + ‖B‖) * ‖A - B‖)) := by
        gcongr
    _ = 2 * (‖A‖ + ‖B‖) * ‖A - B‖ := by ring

/-- **Part 2 of Proposition 2** (`prop:rigidity`, `main.tex:593-623`, `main.tex:705-788`):
if the purely dissipative family admits smooth (`C²`) jump operators
`F_{j,δ} = F_{j,0} + δ G_j + O(δ²)` on `[0, δ₀)` and satisfies the uniform-in-time approximation
condition for a Hermitian Hamiltonian `H`, then:
1. `F_{j,0} = c_j I` for scalars `c_j : ℂ`;
2. `∑_j (c_j G_jᴴ - c_j^* G_j) / (2i) = H + λ I` for some `λ : ℝ` (sharp repair of
   Eq. `eq:rigidity_first_order_jump_constraint`, giving exact equality of `ℒ_H`);
3. for every `j` with `c_j ≠ 0`, setting `γ_j = |c_j|²`, unit phase `u_j = c_j / |c_j|`, and
   `A_j = -c_j⁻¹ G_j`, the phase-rotated jump satisfies
   `u_j^* F_{j,δ} = √γ_j (I - δ A_j) + O(δ²)` with
   `∑_{c_j ≠ 0} γ_j (A_j - A_jᴴ) / (2i) = H + λ I` (Eq. `eq:rigidity_jump_normal_form`);
4. for every `j` with `c_j = 0`, `𝒟_{F_{j,δ}} = O(δ²)` in diamond norm (`main.tex:622`). -/
theorem prop_rigidity_jumps {m : ℕ} {F : Fin m → ℝ → Matrix ι ι ℂ} {G : Fin m → Matrix ι ι ℂ}
    {δ₀ t₀ : ℝ} (hδ₀ : 0 < δ₀) (ht₀ : 0 < t₀)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hSmoothL : ContDiffOn ℝ 2
      (fun δ : ℝ ↦ pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) (Set.Ico 0 δ₀))
    (hExpand : ∀ j : Fin m, ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ δ ∈ Set.Ico (0 : ℝ) δ₀, ‖F j δ - (F j 0 + (δ : ℂ) • G j)‖ ≤ C_j * δ ^ 2)
    (hApprox : Tendsto
      (fun δ : ℝ ↦ sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t₀,
        r = diamondNorm
          (NormedSpace.exp
              ((s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) -
            NormedSpace.exp (s • hamiltonianSuperop H)) })
      (𝓝[>] 0) (𝓝 0)) :
    ∃ (c : Fin m → ℂ) (μ : ℝ),
      (∀ j, F j 0 = c j • (1 : Matrix ι ι ℂ)) ∧
      (∑ j : Fin m, ((2 * I : ℂ)⁻¹) • (c j • (G j)ᴴ - star (c j) • G j)) =
        H + (μ : ℂ) • (1 : Matrix ι ι ℂ) ∧
      hamiltonianSuperop (∑ j : Fin m, ((2 * I : ℂ)⁻¹) • (c j • (G j)ᴴ - star (c j) • G j)) =
        hamiltonianSuperop H ∧
      (∀ j : Fin m, c j ≠ 0 →
        let γ : ℝ := ‖c j‖ ^ 2
        let u : ℂ := c j / (‖c j‖ : ℂ)
        let A : Matrix ι ι ℂ := -(c j)⁻¹ • G j
        ‖u‖ = 1 ∧
        (∃ C_j ≥ 0, ∀ δ ∈ Set.Ico (0 : ℝ) δ₀,
          ‖star u • F j δ - (Real.sqrt γ : ℂ) • ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A)‖ ≤
            C_j * δ ^ 2)) ∧
      (∑ j : Fin m, if c j ≠ 0 then
          ((‖c j‖ ^ 2 : ℝ) : ℂ) •
            (((2 * I : ℂ)⁻¹) • ((-(c j)⁻¹ • G j) - (-(c j)⁻¹ • G j)ᴴ)) else 0) =
        H + (μ : ℂ) • (1 : Matrix ι ι ℂ) ∧
      (∀ j : Fin m, c j = 0 →
        ∃ C_j ≥ 0, ∀ δ ∈ Set.Ico (0 : ℝ) (min δ₀ 1),
          diamondNorm (dissipator (F j δ)) ≤ C_j * δ ^ 2) := by
  let L : ℝ → Superop ι := fun δ ↦ pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)
  obtain ⟨hL0, C_L, δ₁, hC_L, hδ₁, hδ₁_le, hL_bd⟩ :=
    prop_rigidity_generator hδ₀ ht₀ hSmoothL H hApprox
  have hscalar : ∀ j : Fin m, ∃ c : ℂ, F j 0 = c • (1 : Matrix ι ι ℂ) :=
    (pureDissipativeLindbladian_eq_zero_iff (fun j ↦ F j 0)).mp hL0
  choose c hc using hscalar
  choose C_R hC_R_nn hR_bd using hExpand
  let H_eff : Matrix ι ι ℂ := ∑ j : Fin m, ((2 * I : ℂ)⁻¹) • (c j • (G j)ᴴ - star (c j) • G j)
  have hH_eff_herm : H_eff.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, star_star, Complex.star_def,
      map_inv₀, map_mul, Complex.conj_ofNat, Complex.conj_I, mul_neg, inv_neg, neg_smul, ← smul_neg,
      neg_sub]
  -- Bound ‖L δ - δ • ℒ_{H_eff}‖_◇ ≤ C_eff * δ² on [0, min δ₀ 1).
  have hL_eff_bd : ∃ C_eff : ℝ, 0 ≤ C_eff ∧
      ∀ δ ∈ Set.Ico (0 : ℝ) (min δ₀ 1),
        diamondNorm (L δ - δ • hamiltonianSuperop H_eff) ≤ C_eff * δ ^ 2 := by
    let C_j_fn : Fin m → ℝ := fun j ↦
      2 * ‖G j‖ ^ 2 + 2 * (‖c j‖ * C_R j + ‖c j‖ * C_R j) +
        2 * (2 * ‖G j‖ + C_R j) * C_R j
    refine ⟨∑ j : Fin m, C_j_fn j,
      Finset.sum_nonneg fun j _ ↦ by have := hC_R_nn j; positivity, fun δ hδ ↦ ?_⟩
    have hδ_nn : 0 ≤ δ := hδ.1
    have hδ_lt0 : δ < δ₀ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_le1 : δ ≤ 1 := (lt_of_lt_of_le hδ.2 (min_le_right _ _)).le
    have hsplit : L δ - δ • hamiltonianSuperop H_eff =
        ∑ j : Fin m, (dissipator (F j δ) -
          δ • hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c j • (G j)ᴴ - star (c j) • G j))) := by
      simp only [L, pureDissipativeLindbladian_eq_sum, H_eff, hamiltonianSuperop_sum,
        Finset.smul_sum, Finset.sum_sub_distrib]
    rw [hsplit, Finset.sum_mul]
    refine (diamondNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    let Rj : Matrix ι ι ℂ := F j δ - (F j 0 + (δ : ℂ) • G j)
    have hFj : F j δ = c j • (1 : Matrix ι ι ℂ) + (δ : ℂ) • G j + Rj := by
      simp only [Rj, hc j]; abel
    have hRj_norm : ‖Rj‖ ≤ C_R j * δ ^ 2 := hR_bd j δ ⟨hδ_nn, hδ_lt0⟩
    rw [hFj, dissipator_expansion_of_scalar_plus_linear]
    have ht1 : diamondNorm ((δ ^ 2) • dissipator (G j)) ≤ (2 * ‖G j‖ ^ 2) * δ ^ 2 := by
      rw [diamondNorm_real_smul, abs_of_nonneg (sq_nonneg δ)]
      calc δ ^ 2 * diamondNorm (dissipator (G j))
          ≤ δ ^ 2 * (2 * ‖G j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (diamondNorm_dissipator_le _) (sq_nonneg δ)
        _ = (2 * ‖G j‖ ^ 2) * δ ^ 2 := mul_comm _ _
    have ht2 :
        diamondNorm (hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c j • Rjᴴ - star (c j) • Rj))) ≤
        (2 * (‖c j‖ * C_R j + ‖c j‖ * C_R j)) * δ ^ 2 := by
      have hnorm_half : ‖((2 * I : ℂ)⁻¹)‖ = 2⁻¹ := by simp
      have hmat : ‖((2 * I : ℂ)⁻¹) • (c j • Rjᴴ - star (c j) • Rj)‖ ≤
          (‖c j‖ * C_R j + ‖c j‖ * C_R j) * δ ^ 2 := by
        rw [norm_smul, hnorm_half]
        have hsub : ‖c j • Rjᴴ - star (c j) • Rj‖ ≤ 2 * (‖c j‖ * (C_R j * δ ^ 2)) := by
          calc ‖c j • Rjᴴ - star (c j) • Rj‖
              ≤ ‖c j • Rjᴴ‖ + ‖star (c j) • Rj‖ := norm_sub_le _ _
            _ = ‖c j‖ * ‖Rj‖ + ‖c j‖ * ‖Rj‖ := by
                rw [norm_smul, norm_smul, Matrix.l2_opNorm_conjTranspose, norm_star]
            _ ≤ ‖c j‖ * (C_R j * δ ^ 2) + ‖c j‖ * (C_R j * δ ^ 2) := by gcongr
            _ = 2 * (‖c j‖ * (C_R j * δ ^ 2)) := by ring
        calc 2⁻¹ * ‖c j • Rjᴴ - star (c j) • Rj‖
            ≤ 2⁻¹ * (2 * (‖c j‖ * (C_R j * δ ^ 2))) := by gcongr
          _ = ‖c j‖ * C_R j * δ ^ 2 := by ring
          _ ≤ (‖c j‖ * C_R j + ‖c j‖ * C_R j) * δ ^ 2 := by
              have h0 : 0 ≤ ‖c j‖ * C_R j := mul_nonneg (norm_nonneg _) (hC_R_nn j)
              nlinarith [sq_nonneg δ]
      calc diamondNorm (hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c j • Rjᴴ - star (c j) • Rj)))
          ≤ 2 * ‖((2 * I : ℂ)⁻¹) • (c j • Rjᴴ - star (c j) • Rj)‖ :=
            diamondNorm_hamiltonianSuperop_le _
        _ ≤ 2 * ((‖c j‖ * C_R j + ‖c j‖ * C_R j) * δ ^ 2) := by gcongr
        _ = (2 * (‖c j‖ * C_R j + ‖c j‖ * C_R j)) * δ ^ 2 := by ring
    have ht3 : diamondNorm (dissipator ((δ : ℂ) • G j + Rj) - (δ ^ 2) • dissipator (G j)) ≤
        (2 * (2 * ‖G j‖ + C_R j) * C_R j) * δ ^ 2 := by
      have hD_smul : (δ ^ 2) • dissipator (G j) = dissipator ((δ : ℂ) • G j) := by
        rw [dissipator_smul, Complex.norm_real, Real.norm_of_nonneg hδ_nn]
      rw [hD_smul]
      have hdiff : ((δ : ℂ) • G j + Rj) - (δ : ℂ) • G j = Rj := add_sub_cancel_left _ _
      have hsum_norm : ‖(δ : ℂ) • G j + Rj‖ + ‖(δ : ℂ) • G j‖ ≤ 2 * ‖G j‖ + C_R j := by
        have hδG : ‖(δ : ℂ) • G j‖ ≤ ‖G j‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_nn]
          exact mul_le_of_le_one_left (norm_nonneg _) hδ_le1
        have hRj1 : ‖Rj‖ ≤ C_R j := by
          have hsq : δ ^ 2 ≤ 1 := by nlinarith
          exact hRj_norm.trans (mul_le_of_le_one_right (hC_R_nn j) hsq)
        linarith [norm_add_le ((δ : ℂ) • G j) Rj]
      calc diamondNorm (dissipator ((δ : ℂ) • G j + Rj) - dissipator ((δ : ℂ) • G j))
          ≤ 2 * (‖(δ : ℂ) • G j + Rj‖ + ‖(δ : ℂ) • G j‖) * ‖((δ : ℂ) • G j + Rj) - (δ : ℂ) • G j‖ :=
            diamondNorm_dissipator_sub_le _ _
        _ = 2 * (‖(δ : ℂ) • G j + Rj‖ + ‖(δ : ℂ) • G j‖) * ‖Rj‖ := by rw [hdiff]
        _ ≤ 2 * (2 * ‖G j‖ + C_R j) * (C_R j * δ ^ 2) := by
            have := hC_R_nn j; gcongr
        _ = (2 * (2 * ‖G j‖ + C_R j) * C_R j) * δ ^ 2 := by ring
    calc diamondNorm
          ((δ ^ 2) • dissipator (G j) +
            hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c j • Rjᴴ - star (c j) • Rj)) +
            (dissipator ((δ : ℂ) • G j + Rj) - (δ ^ 2) • dissipator (G j)))
        ≤ diamondNorm ((δ ^ 2) • dissipator (G j) +
            hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c j • Rjᴴ - star (c j) • Rj))) +
          diamondNorm (dissipator ((δ : ℂ) • G j + Rj) - (δ ^ 2) • dissipator (G j)) :=
          diamondNorm_add_le _ _
      _ ≤ (diamondNorm ((δ ^ 2) • dissipator (G j)) +
            diamondNorm (hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (c j • Rjᴴ - star (c j) • Rj)))) +
          diamondNorm (dissipator ((δ : ℂ) • G j + Rj) - (δ ^ 2) • dissipator (G j)) := by
            gcongr; exact diamondNorm_add_le _ _
      _ ≤ ((2 * ‖G j‖ ^ 2) * δ ^ 2 + (2 * (‖c j‖ * C_R j + ‖c j‖ * C_R j)) * δ ^ 2) +
            (2 * (2 * ‖G j‖ + C_R j) * C_R j) * δ ^ 2 := by gcongr
      _ = C_j_fn j * δ ^ 2 := by simp only [C_j_fn]; ring
  obtain ⟨C_eff, hC_eff, hEff_bd⟩ := hL_eff_bd
  -- Compare δ • ℒ_{H_eff} with δ • ℒ_H as δ → 0⁺ to deduce ℒ_{H_eff} = ℒ_H.
  have hLH_eq : hamiltonianSuperop H_eff = hamiltonianSuperop H := by
    have hzero : diamondNorm (hamiltonianSuperop H_eff - hamiltonianSuperop H) = 0 := by
      refine le_antisymm ?_ (diamondNorm_nonneg _)
      by_contra hpos
      push Not at hpos
      let δ_min : ℝ := min δ₁ (min δ₀ 1)
      have hδ_min : 0 < δ_min := lt_min hδ₁ (lt_min hδ₀ zero_lt_one)
      let δ : ℝ := min (δ_min / 2)
        (diamondNorm (hamiltonianSuperop H_eff - hamiltonianSuperop H) / (2 * (C_L + C_eff + 1)))
      have hδ_pos : 0 < δ := lt_min (half_pos hδ_min) (by positivity)
      have hδ_lt1 : δ < δ₁ :=
        (min_le_left _ _).trans_lt ((half_lt_self hδ_min).trans_le (min_le_left _ _))
      have hδ_lt2 : δ < min δ₀ 1 :=
        (min_le_left _ _).trans_lt ((half_lt_self hδ_min).trans_le (min_le_right _ _))
      have h1 := hL_bd δ ⟨hδ_pos.le, hδ_lt1⟩
      have h2 := hEff_bd δ ⟨hδ_pos.le, hδ_lt2⟩
      have hsym : diamondNorm (δ • hamiltonianSuperop H_eff - L δ) =
          diamondNorm (L δ - δ • hamiltonianSuperop H_eff) := by
        rw [← diamondNorm_neg, neg_sub]
      have htri : δ * diamondNorm (hamiltonianSuperop H_eff - hamiltonianSuperop H) ≤
          (C_eff + C_L) * δ ^ 2 := by
        have hsmul : δ • (hamiltonianSuperop H_eff - hamiltonianSuperop H) =
            δ • hamiltonianSuperop H_eff - δ • hamiltonianSuperop H := smul_sub _ _ _
        calc δ * diamondNorm (hamiltonianSuperop H_eff - hamiltonianSuperop H)
            = diamondNorm (δ • hamiltonianSuperop H_eff - δ • hamiltonianSuperop H) := by
              rw [← hsmul, diamondNorm_real_smul, abs_of_pos hδ_pos]
          _ ≤ diamondNorm (δ • hamiltonianSuperop H_eff - L δ) +
                diamondNorm (L δ - δ • hamiltonianSuperop H) := diamondNorm_sub_triangle _ _ _
          _ ≤ C_eff * δ ^ 2 + C_L * δ ^ 2 := by rw [hsym]; exact add_le_add h2 h1
          _ = (C_eff + C_L) * δ ^ 2 := by ring
      have hdiv : diamondNorm (hamiltonianSuperop H_eff - hamiltonianSuperop H) ≤
          (C_eff + C_L) * δ := by
        nlinarith
      have hδ_le : δ ≤ diamondNorm (hamiltonianSuperop H_eff - hamiltonianSuperop H) /
          (2 * (C_L + C_eff + 1)) := min_le_right _ _
      have hcontra : (C_eff + C_L) * δ ≤
          diamondNorm (hamiltonianSuperop H_eff - hamiltonianSuperop H) / 2 := by
        have hden : 0 < C_L + C_eff + 1 := by positivity
        have hmul : (C_eff + C_L) * δ ≤
            (C_eff + C_L) *
              (diamondNorm (hamiltonianSuperop H_eff - hamiltonianSuperop H) /
                (2 * (C_L + C_eff + 1))) :=
          mul_le_mul_of_nonneg_left hδ_le (add_nonneg hC_eff hC_L)
        have hfrac : (C_eff + C_L) / (2 * (C_L + C_eff + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]
          linarith
        calc (C_eff + C_L) * δ
            ≤ ((C_eff + C_L) / (2 * (C_L + C_eff + 1))) *
                diamondNorm (hamiltonianSuperop H_eff - hamiltonianSuperop H) := by
              simpa [mul_div_assoc, div_mul_eq_mul_div] using hmul
          _ ≤ (1 / 2) * diamondNorm (hamiltonianSuperop H_eff - hamiltonianSuperop H) :=
              mul_le_mul_of_nonneg_right hfrac hpos.le
          _ = diamondNorm (hamiltonianSuperop H_eff - hamiltonianSuperop H) / 2 := by ring
      linarith
    exact sub_eq_zero.mp ((diamondNorm_eq_zero_iff _).mp hzero)
  obtain ⟨μ, hμ⟩ := (hamiltonianSuperop_eq_iff_real hH_eff_herm hH).mp hLH_eq
  refine ⟨c, μ, hc, hμ, hLH_eq, ?_, ?_, ?_⟩
  · -- Normal form for jumps with c j ≠ 0 (`main.tex:767-778`).
    intro j hcj
    have hnorm_pos : 0 < ‖c j‖ := norm_pos_iff.mpr hcj
    have hu_norm : ‖c j / (‖c j‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
        div_self hnorm_pos.ne']
    refine ⟨hu_norm, C_R j, hC_R_nn j, fun δ hδ ↦ ?_⟩
    have hsqrt : (Real.sqrt (‖c j‖ ^ 2) : ℂ) = (‖c j‖ : ℂ) := by
      rw [Real.sqrt_sq hnorm_pos.le]
    have hstar_u_mul_c : star (c j / (‖c j‖ : ℂ)) * c j = (‖c j‖ : ℂ) := by
      rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
    have hbase_eq :
        star (c j / (‖c j‖ : ℂ)) • (F j 0 + (δ : ℂ) • G j) =
        (Real.sqrt (‖c j‖ ^ 2) : ℂ) •
          ((1 : Matrix ι ι ℂ) - (δ : ℂ) • (-(c j)⁻¹ • G j)) := by
      rw [hc j, hsqrt, smul_add, smul_smul, smul_smul, hstar_u_mul_c, smul_sub, smul_smul,
        smul_smul, mul_neg, neg_smul, sub_neg_eq_add]
      congr 1
      have hcoeff : star (c j / (‖c j‖ : ℂ)) * (δ : ℂ) = (‖c j‖ : ℂ) * (δ : ℂ) * (c j)⁻¹ := by
        have hne : (‖c j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        have hcc : (starRingEnd ℂ) (c j) * c j = (‖c j‖ : ℂ) * (‖c j‖ : ℂ) := by
          rw [Complex.conj_mul', sq]
        rw [Complex.star_def, map_div₀, Complex.conj_ofReal]
        field_simp [hne, hcj]
        linear_combination (δ : ℂ) * hcc
      rw [hcoeff]
    calc ‖star (c j / (‖c j‖ : ℂ)) • F j δ -
            (Real.sqrt (‖c j‖ ^ 2) : ℂ) • ((1 : Matrix ι ι ℂ) - (δ : ℂ) • (-(c j)⁻¹ • G j))‖
        = ‖star (c j / (‖c j‖ : ℂ)) • (F j δ - (F j 0 + (δ : ℂ) • G j))‖ := by
          rw [← hbase_eq, smul_sub]
      _ = ‖star (c j / (‖c j‖ : ℂ))‖ * ‖F j δ - (F j 0 + (δ : ℂ) • G j)‖ := norm_smul _ _
      _ = ‖F j δ - (F j 0 + (δ : ℂ) • G j)‖ := by rw [norm_star, hu_norm, one_mul]
      _ ≤ C_R j * δ ^ 2 := hR_bd j δ hδ
  · -- Sum over nonzero c_j reproduces H_eff = H + λ I (`main.tex:779-782`).
    rw [← hμ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hcj : c j = 0
    · simp [hcj]
    · simp only [hcj, ne_eq, not_false_eq_true, ↓reduceIte]
      have hnorm_sq : ((‖c j‖ ^ 2 : ℝ) : ℂ) = c j * star (c j) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      ext a b
      simp only [Matrix.conjTranspose_smul, star_neg, star_inv₀,
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hnorm_sq]
      have hcs : star (c j) ≠ 0 := star_ne_zero.mpr hcj
      field_simp [hcj, hcs]
      ring
  · -- Jumps with c j = 0 contribute only O(δ²) (`main.tex:783-786`).
    intro j hcj
    refine ⟨2 * (‖G j‖ + C_R j) ^ 2, by positivity, fun δ hδ ↦ ?_⟩
    have hδ_nn : 0 ≤ δ := hδ.1
    have hδ_lt0 : δ < δ₀ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_le1 : δ ≤ 1 := (lt_of_lt_of_le hδ.2 (min_le_right _ _)).le
    have hFj0 : F j 0 = 0 := by simp [hc j, hcj]
    have hFj_norm : ‖F j δ‖ ≤ (‖G j‖ + C_R j) * δ := by
      have hR := hR_bd j δ ⟨hδ_nn, hδ_lt0⟩
      rw [hFj0, zero_add] at hR
      have hsplit : (δ : ℂ) • G j + (F j δ - (δ : ℂ) • G j) = F j δ := by abel
      calc ‖F j δ‖ = ‖(δ : ℂ) • G j + (F j δ - (δ : ℂ) • G j)‖ := by rw [hsplit]
        _ ≤ ‖(δ : ℂ) • G j‖ + ‖F j δ - (δ : ℂ) • G j‖ := norm_add_le _ _
        _ ≤ δ * ‖G j‖ + C_R j * δ ^ 2 := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_nn]
            linarith
        _ ≤ δ * ‖G j‖ + C_R j * δ := by
            have hsq : δ ^ 2 ≤ δ := by nlinarith
            nlinarith [hC_R_nn j]
        _ = (‖G j‖ + C_R j) * δ := by ring
    calc diamondNorm (dissipator (F j δ))
        ≤ 2 * ‖F j δ‖ ^ 2 := diamondNorm_dissipator_le _
      _ ≤ 2 * ((‖G j‖ + C_R j) * δ) ^ 2 := by
          gcongr
      _ = (2 * (‖G j‖ + C_R j) ^ 2) * δ ^ 2 := by ring

/-- **Counterexample for literal Eq. `eq:rigidity_first_order_jump_constraint`**
(`main.tex:607-611`): for the traceless Hermitian qubit Hamiltonian `H = σ_z` and the single smooth
jump `F_δ = I - i δ (H + I)` (with `c = 1 ≠ 0` and `G = -i (H + I)`), all hypotheses of
Proposition `prop:rigidity` hold (`ContDiffOn ℝ 2`, uniform diamond-norm convergence `→ 0`),
yet `(c Gᴴ - c^* G)/(2i) = H + I ≠ H`. This demonstrates that the first-order jump constraint
holds up to an additive real scalar multiple of the identity (`H + λ I`), as stated in
`prop_rigidity_jumps`. -/
theorem prop_rigidity_jump_constraint_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
    let G : Matrix (Fin 2) (Fin 2) ℂ := (-I) • (H + 1)
    let F : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ δ ↦ 1 + (δ : ℂ) • G
    H.IsHermitian ∧ H.trace = 0 ∧
      ContDiffOn ℝ 2
        (fun δ : ℝ ↦ pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) (Set.Ico 0 1) ∧
      Tendsto
        (fun δ : ℝ ↦ sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
          r = diamondNorm
            (NormedSpace.exp
                ((s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) -
              NormedSpace.exp (s • hamiltonianSuperop H)) })
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ j, F j 0 = (1 : ℂ) • 1) ∧
      (∑ _ : Fin 1, ((2 * I : ℂ)⁻¹) • ((1 : ℂ) • Gᴴ - star (1 : ℂ) • G)) ≠ H := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
  let G : Matrix (Fin 2) (Fin 2) ℂ := (-I) • (H + 1)
  let F : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ δ ↦ 1 + (δ : ℂ) • G
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hH_tr : H.trace = 0 := by
    simp [H, Matrix.trace, Matrix.diag]
  have hH1 : (H + 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH.eq]
  have hF_eq : ∀ δ : ℝ, F 0 δ = 1 - ((δ : ℂ) * I) • (H + 1) := fun δ ↦ by
    simp only [F, G, neg_smul, smul_neg, smul_smul, sub_eq_add_neg]
  have hL_eq : ∀ δ : ℝ, pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ) =
      δ • hamiltonianSuperop H + (δ ^ 2) • dissipator (H + 1) := fun δ ↦ by
    rw [pureDissipativeLindbladian_eq_sum, Fin.sum_univ_one, hF_eq δ,
      dissipator_one_sub_I_smul hH1 δ]
    have hshift : hamiltonianSuperop (H + 1) = hamiltonianSuperop H := by
      simpa using hamiltonianSuperop_add_smul_one H 1
    rw [hshift]
  have hSmooth : ContDiffOn ℝ 2
      (fun δ : ℝ ↦ pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) (Set.Ico 0 1) := by
    let LH0 : Superop (Fin 2) := hamiltonianSuperop H
    let D1 : Superop (Fin 2) := dissipator (H + 1)
    have hfun : (fun δ : ℝ ↦ pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) =
        fun δ : ℝ ↦ δ • LH0 + (δ ^ 2) • D1 := funext hL_eq
    rw [hfun]
    have h1 : ContDiff ℝ (2 : ℕ) (fun δ : ℝ ↦ δ • LH0) := contDiff_id.smul contDiff_const
    have hsq : ContDiff ℝ (2 : ℕ) (fun δ : ℝ ↦ δ ^ 2) := contDiff_id.pow 2
    have h2 : ContDiff ℝ (2 : ℕ) (fun δ : ℝ ↦ (δ ^ 2) • D1) := hsq.smul contDiff_const
    exact (h1.add h2).contDiffOn
  have hApprox : Tendsto
      (fun δ : ℝ ↦ sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
        r = diamondNorm
          (NormedSpace.exp
              ((s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) -
            NormedSpace.exp (s • hamiltonianSuperop H)) })
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun δ : ℝ ↦ δ * diamondNorm (dissipator (H + 1))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ_pos : 0 < δ := hδ
      have hnonneg : 0 ≤ sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
          r = diamondNorm
            (NormedSpace.exp
                ((s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) -
              NormedSpace.exp (s • hamiltonianSuperop H)) } := by
        have hbdd : BddAbove { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
            r = diamondNorm
              (NormedSpace.exp
                  ((s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) -
                NormedSpace.exp (s • hamiltonianSuperop H)) } := by
          have hr :
              { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
                r = diamondNorm
                  (NormedSpace.exp
                      ((s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ)) -
                    NormedSpace.exp (s • hamiltonianSuperop H)) } =
              { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1,
                r = diamondNorm
                  (NormedSpace.exp
                      (s • (δ⁻¹ • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ))) -
                    NormedSpace.exp (s • hamiltonianSuperop H)) } := by
            ext r; simp only [Set.mem_ofPred_eq, smul_smul, div_eq_mul_inv]
          rw [hr]
          exact bddAbove_approx_set _ _ 1
        exact le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [diamondNorm_zero]⟩
      rw [Real.norm_of_nonneg hnonneg]
      refine csSup_le ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [diamondNorm_zero]⟩⟩ ?_
      rintro r ⟨s, hs, rfl⟩
      have hstep :
          (s / δ) • pureDissipativeLindbladian Finset.univ (fun j ↦ F j δ) =
          (s / δ) • dissipator (1 - (δ : ℂ) • (I • (H + 1))) := by
        rw [pureDissipativeLindbladian_eq_sum, Fin.sum_univ_one, hF_eq δ, smul_smul]
      have hanti : ((2 * I : ℂ)⁻¹) • (I • (H + 1) - (I • (H + 1))ᴴ) = H + 1 := by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hH1.eq, neg_smul,
          sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
        have hc : (2 * I : ℂ)⁻¹ * 2 * I = 1 := by
          rw [mul_assoc]; exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero)
        rw [hc, one_smul]
      have hshift : hamiltonianSuperop (H + 1) = hamiltonianSuperop H := by
        simpa using hamiltonianSuperop_add_smul_one H 1
      have herr := general_jump_error_le (I • (H + 1)) hδ_pos hs.1
      rw [hanti, hshift, dissipator_smul_unit I Complex.norm_I] at herr
      rw [hstep]
      calc diamondNorm
            (NormedSpace.exp ((s / δ) • dissipator (1 - (δ : ℂ) • (I • (H + 1)))) -
              NormedSpace.exp (s • hamiltonianSuperop H))
          ≤ s * δ * diamondNorm (dissipator (H + 1)) := herr
        _ ≤ 1 * δ * diamondNorm (dissipator (H + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 hδ_pos.le)
              (diamondNorm_nonneg _)
        _ = δ * diamondNorm (dissipator (H + 1)) := by ring
    · have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hid.mul tendsto_const_nhds
  refine ⟨hH, hH_tr, hSmooth, hApprox, fun _ ↦ by simp, ?_⟩
  intro hbad
  have heval : (∑ _ : Fin 1, ((2 * I : ℂ)⁻¹) • ((1 : ℂ) • Gᴴ - star (1 : ℂ) • G)) = H + 1 := by
    rw [Fin.sum_univ_one]
    ext a b
    have hconj : Gᴴ = I • (H + 1) := by
      rw [show G = (-I) • (H + 1) from rfl, Matrix.conjTranspose_smul, Complex.star_def,
        map_neg, Complex.conj_I, neg_neg, hH1.eq]
    rw [hconj]
    simp only [G, one_smul, star_one, neg_smul, sub_neg_eq_add, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]
    have hne : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    field_simp [hne]
    ring
  rw [heval] at hbad
  have h00 := congrFun (congrFun hbad 0) 0
  simp [H] at h00

end Papers.arxiv_2604_18533
