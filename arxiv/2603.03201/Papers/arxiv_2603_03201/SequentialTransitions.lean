module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Betteti, Giacomo Baggio, Sandro
   Zampieri, "A Dynamical Theory of Sequential Retrieval in Input-Driven Hopfield Networks",
   arXiv:2603.03201 (v2), https://arxiv.org/abs/2603.03201v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03201.EquilibriaAndStability
public import Papers.arxiv_2603_03201.SaliencyMapDynamics
public import Papers.arxiv_2603_03201.SlowReasoning

import Mathlib.Analysis.Real.Sqrt

/-!
# End-to-End Sequential Retrieval Dynamics, Concrete Witnesses, and Errata Counterexamples

Synthesis of the fast equilibrium stability (`EquilibriaAndStability`), slow reasoning escape
dynamics (`SlowReasoning`), and discrete-time saliency map (`SaliencyMapDynamics`) for
*A Dynamical Theory of Sequential Retrieval in Input-Driven Hopfield Networks*
(`arXiv:2603.03201v2`).

## Main declarations

* `cyclic_sequential_retrieval_sustained`: end-to-end cyclic transition theorem for `κ ≥ 4` and
  `Z₀ > Z_-`, coupling fast equilibrium existence and local exponential stability, slow ODE
  escape times `T^t_{\mathrm{escape}} = \tau_z \log Z_t`, and convergence to the asymptotic
  period `\tau_z \log Z_+`.
* `cyclic_sequential_retrieval_collapse`: finite-step exit from the sustained memory regime for
  `0 < κ < 4` or `1 < Z₀ < Z_-`.
* `walsh4`, `isOrthogonalBipolarMemories_walsh4`, `walsh4_supercritical_sustained_witness`:
  concrete non-degenerate `N = 4, P = 4` Walsh–Hadamard orthogonal memory realization verifying
  joint satisfiability of all hypotheses.
* `walsh2`, `isOrthogonalBipolarMemories_walsh2`, `errata_cyclicMatrix_index_counterexample`,
  `errata_escapeTime_sign_counterexample`, `errata_subscript_z2_counterexample`,
  `errata_footnote2_limit_counterexample`: concrete counterexamples documenting the four
  compiled typographical discrepancies recorded in `README.md#formalization-notes`.

## Source correspondence

* Source file (`arXiv:2603.03201`):
  `A_dynamical_theory_of_sequential_retrieval_in_input-driven_Hopfield_networks.tex`
  (Section 3, Section 3.1, Figure 2, Figure 3, Appendix 5.1, Appendix 5.2).

## Formalization Notes

See `README.md#formalization-notes` and Section 3 below for the four compiled source typos
and their formal counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_03201

open scoped InnerProductSpace Matrix

/-! ### 1. End-to-End Cyclic Sequential Transition Theorems -/

section SequentialCycles

/-- In the supercritical/critical sustained regime (`κ ≥ 4` and `Z₀ > Z_-`), every step `t : ℕ`
along the memory cycle `ν_t = ν₀ + ↑t` admits a locally exponentially stable fast equilibrium
`x^\star_t = Z_t^2 \xi^{\nu_t}` with Jacobian `-I`, a reduced slow reasoning trajectory with
positive escape time `T^t_{\mathrm{escape}} = \tau_z \log Z_t` driving `ν_{t + 1}` to
`Z_{t + 1}`, and asymptotic period `\tau_z \log Z_+`. -/
theorem cyclic_sequential_retrieval_sustained {N P : ℕ} [NeZero P] (hN : 0 < N) (hP : 2 ≤ P)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    {τ_z κ Z₀ : ℝ} (hτ : 0 < τ_z) (hκ : 4 ≤ κ) (hZ₀ : saliencyFixedMinus κ < Z₀)
    (ν₀ : Fin P) :
    (∀ t : ℕ,
      let ν_t : Fin P := ν₀ + Fin.ofNat P t
      let Z_t : ℝ := saliencyOrbit κ Z₀ t
      let z_t : Fin P → ℝ := Pi.single ν_t Z_t
      let α_t : Fin P → ℝ := fun μ ↦ (z_t μ) ^ 2
      let xStar_t : EuclideanSpace ℝ (Fin N) := memoryEquilibrium ξ z_t ν_t
      1 < Z_t ∧
        1 < (z_t ν_t) ^ 2 ∧
        idpField (synapticMatrix ξ α_t) hardTanhVec xStar_t = 0 ∧
        HasFDerivAt (idpField (synapticMatrix ξ α_t) hardTanhVec)
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) xStar_t ∧
        (∀ x : ℝ → EuclideanSpace ℝ (Fin N),
          IsIntegralCurveOn x (fun _ y ↦ idpField (synapticMatrix ξ α_t) hardTanhVec y)
            (Set.Ici 0) →
          ‖x 0 - xStar_t‖ < (z_t ν_t) ^ 2 - 1 →
          Filter.Tendsto x Filter.atTop (nhds xStar_t)) ∧
        0 < escapeTime τ_z Z_t ∧
        slowTrajectoryFormula P ν_t τ_z κ Z_t (escapeTime τ_z Z_t) ν_t = 1 ∧
        slowTrajectoryFormula P ν_t τ_z κ Z_t (escapeTime τ_z Z_t) (ν_t + 1) =
          saliencyOrbit κ Z₀ (t + 1)) ∧
      Filter.Tendsto (fun t : ℕ ↦ escapeTime τ_z (saliencyOrbit κ Z₀ t))
        Filter.atTop (nhds (escapeTime τ_z (saliencyFixedPlus κ))) := by
  obtain ⟨hgt1, _, hlim⟩ := saliencyOrbit_tendsto_fixedPlus τ_z hκ hZ₀
  refine ⟨fun t ↦ ?_, ?_⟩
  · dsimp only
    set ν_t : Fin P := ν₀ + Fin.ofNat P t
    set Z_t : ℝ := saliencyOrbit κ Z₀ t
    set z_t : Fin P → ℝ := Pi.single ν_t Z_t
    set α_t : Fin P → ℝ := fun μ ↦ (z_t μ) ^ 2
    set xStar_t : EuclideanSpace ℝ (Fin N) := memoryEquilibrium ξ z_t ν_t
    have hZt : 1 < Z_t := hgt1 t
    have hz_val : z_t ν_t = Z_t := by simp [z_t]
    have hz_sq : 1 < (z_t ν_t) ^ 2 := by
      rw [hz_val]
      nlinarith
    have heq : idpField (synapticMatrix ξ α_t) hardTanhVec xStar_t = 0 :=
      idpField_memoryEquilibrium_eq_zero hN hξ (fun _ ↦ rfl) hz_sq
    have hfderiv : HasFDerivAt (idpField (synapticMatrix ξ α_t) hardTanhVec)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) xStar_t :=
      hasFDerivAt_idpField_at_memoryEquilibrium hξ (fun _ ↦ rfl) hz_sq
    have hstab : ∀ x : ℝ → EuclideanSpace ℝ (Fin N),
        IsIntegralCurveOn x (fun _ y ↦ idpField (synapticMatrix ξ α_t) hardTanhVec y)
          (Set.Ici 0) →
        ‖x 0 - xStar_t‖ < (z_t ν_t) ^ 2 - 1 →
        Filter.Tendsto x Filter.atTop (nhds xStar_t) := fun x hx hx0 ↦
      (localExpStability_at_memoryEquilibrium hξ (fun _ ↦ rfl) hz_sq hx hx0).2.2
    obtain ⟨hsol0, hsolODE⟩ := slowTrajectoryFormula_solves hP ν_t τ_z κ Z_t
    obtain ⟨hT_ν, _, _, hT_next⟩ :=
      slowTrajectory_at_escapeTime hP ν_t hτ hZt hsolODE hsol0
    rw [saliencyOrbit_succ]
    exact ⟨hZt, hz_sq, heq, hfderiv, hstab, escapeTime_pos hτ hZt, hT_ν, hT_next⟩
  · simpa only [escapeTime_apply] using hlim

/-- Collapse regime: whenever `0 < κ < 4` (`1 < Z₀`) or `4 ≤ κ` (`1 < Z₀ < Z_-`), the discrete
saliency sequence exits `(1, ∞)` at a finite step `T ≥ 1`, where the fast equilibrium along ray
`ν_T` ceases to exist (`Z_T < 1` or `Z_T = 0`) or loses isolated stability (`Z_T = 1`). -/
theorem cyclic_sequential_retrieval_collapse {N P : ℕ} [NeZero P] (hN : 0 < N)
    {ξ : Fin P → EuclideanSpace ℝ (Fin N)} (hξ : IsOrthogonalBipolarMemories ξ)
    {κ Z₀ : ℝ} (hZ₀ : 1 < Z₀)
    (hregime : (0 < κ ∧ κ < 4) ∨ (4 ≤ κ ∧ Z₀ < saliencyFixedMinus κ)) (ν₀ : Fin P) :
    ∃ T ≥ 1,
      let ν_T : Fin P := ν₀ + Fin.ofNat P T
      let Z_T : ℝ := saliencyOrbit κ Z₀ T
      let z_T : Fin P → ℝ := Pi.single ν_T Z_T
      let α_T : Fin P → ℝ := fun μ ↦ (z_T μ) ^ 2
      Z_T ≤ 1 ∧
        (∀ t < T, 1 < saliencyOrbit κ Z₀ t ∧
          saliencyOrbit κ Z₀ (t + 1) < saliencyOrbit κ Z₀ t) ∧
        (|Z_T| < 1 →
          ¬ ∃ γ : ℝ, 0 < γ ∧ idpField (synapticMatrix ξ α_T) hardTanhVec (γ • ξ ν_T) = 0) := by
  have hcol : ∃ T ≥ 1, saliencyOrbit κ Z₀ T ≤ 1 ∧
      ∀ t < T, 1 < saliencyOrbit κ Z₀ t ∧
        saliencyOrbit κ Z₀ (t + 1) < saliencyOrbit κ Z₀ t := by
    rcases hregime with ⟨hκ₀, hκ₄⟩ | ⟨hκ₄, hZ₂⟩
    · exact saliencyOrbit_collapse_of_lt_four hκ₀ hκ₄ hZ₀
    · exact saliencyOrbit_collapse_of_lt_fixedMinus hκ₄ hZ₀ hZ₂
  obtain ⟨T, hT1, hTle, hdec⟩ := hcol
  refine ⟨T, hT1, hTle, hdec, fun habs ↦ ?_⟩
  set ν_T : Fin P := ν₀ + Fin.ofNat P T
  set Z_T : ℝ := saliencyOrbit κ Z₀ T
  set z_T : Fin P → ℝ := Pi.single ν_T Z_T
  have hz_sq : (z_T ν_T) ^ 2 < 1 := by
    have hv : z_T ν_T = Z_T := by simp [z_T]
    rw [hv]
    nlinarith [abs_lt.mp habs]
  exact equilibrium_ray_lt_one hN hξ (fun _ ↦ rfl) hz_sq

end SequentialCycles

/-! ### 2. Concrete Non-Vacuity Witnesses (`walsh4` and `walsh2`) -/

section ConcreteWitnesses

/-- Four mutually orthogonal bipolar memories in `ℝ^4` (Walsh–Hadamard rows). -/
def walsh4 : Fin 4 → EuclideanSpace ℝ (Fin 4)
  | 0 => !₂[1, 1, 1, 1]
  | 1 => !₂[1, -1, 1, -1]
  | 2 => !₂[1, 1, -1, -1]
  | 3 => !₂[1, -1, -1, 1]

/-- `walsh4` satisfies Assumption `ass: W` (`IsOrthogonalBipolarMemories walsh4`). -/
theorem isOrthogonalBipolarMemories_walsh4 : IsOrthogonalBipolarMemories walsh4 := by
  rw [isOrthogonalBipolarMemories_iff]
  refine ⟨fun μ i ↦ ?_, fun μ ν ↦ ?_⟩
  · fin_cases μ <;> fin_cases i <;> simp [walsh4]
  · fin_cases μ <;> fin_cases ν <;>
      simp [walsh4, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.real_norm_sq_eq,
        dotProduct, Fin.sum_univ_four] <;>
      norm_num

/-- Joint non-vacuity witness on `walsh4` (`N = 4, P = 4`) with `τ_z = 1`, `κ = 5`, `Z₀ = 3`:
all standing assumptions and sequential retrieval conclusions hold simultaneously. -/
theorem walsh4_supercritical_sustained_witness :
    IsOrthogonalBipolarMemories walsh4 ∧
      (∀ t : ℕ, 1 < saliencyOrbit 5 3 t) ∧
      Filter.Tendsto (fun t : ℕ ↦ escapeTime 1 (saliencyOrbit 5 3 t))
        Filter.atTop (nhds (Real.log (saliencyFixedPlus 5))) := by
  have hdisc : (5 : ℝ) ^ 2 - 4 * 5 = 5 := by norm_num
  have hsqrt : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hm : saliencyFixedMinus 5 < 3 := by
    rw [saliencyFixedMinus_apply, hdisc]; linarith
  obtain ⟨hcyc, hlim⟩ := cyclic_sequential_retrieval_sustained
    (by norm_num) (by norm_num) isOrthogonalBipolarMemories_walsh4
    zero_lt_one (by norm_num) hm (0 : Fin 4)
  refine ⟨isOrthogonalBipolarMemories_walsh4, fun t ↦ (hcyc t).1, ?_⟩
  simpa only [escapeTime_apply, one_mul] using hlim

/-- Two mutually orthogonal bipolar memories in `ℝ^2` (`(1, 1)` and `(1, -1)`). -/
def walsh2 : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 1]
  | 1 => !₂[1, -1]

/-- `walsh2` satisfies Assumption `ass: W` (`IsOrthogonalBipolarMemories walsh2`). -/
theorem isOrthogonalBipolarMemories_walsh2 : IsOrthogonalBipolarMemories walsh2 := by
  rw [isOrthogonalBipolarMemories_iff]
  refine ⟨fun μ i ↦ ?_, fun μ ν ↦ ?_⟩
  · fin_cases μ <;> fin_cases i <;> simp [walsh2]
  · fin_cases μ <;> fin_cases ν <;>
      simp [walsh2, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.real_norm_sq_eq,
        dotProduct, Fin.sum_univ_two] <;>
      norm_num

end ConcreteWitnesses

/-! ### 3. Compiled Source Discrepancy Counterexamples (`README.md#formalization-notes`) -/

section ErrataCounterexamples

/-- Erratum 1 (line 255): the literal Kronecker delta `A'_{ν,μ} = δ_{ν+1, ν}` has `ν + 1 ≠ ν`
for `P = 2` and therefore defines the zero matrix, failing `Q = M A Mᵀ`, whereas
`cyclicShiftMatrix 2` reproduces `transitionMatrix walsh2`. -/
theorem errata_cyclicMatrix_index_counterexample :
    let A_literal : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun ν _ ↦ if ν + 1 = ν then 1 else 0
    A_literal = 0 ∧
      memoryMatrix walsh2 * A_literal * (memoryMatrix walsh2)ᵀ ≠ transitionMatrix walsh2 ∧
      memoryMatrix walsh2 * cyclicShiftMatrix 2 * (memoryMatrix walsh2)ᵀ =
        transitionMatrix walsh2 := by
  dsimp only
  have hA0 : (Matrix.of fun ν _ : Fin 2 ↦ if ν + 1 = ν then (1 : ℝ) else 0) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hQ00 : transitionMatrix walsh2 0 0 = 1 := by
    simp [transitionMatrix_apply, walsh2, Fin.sum_univ_two]
    norm_num
  have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hmul : memoryMatrix walsh2 * cyclicShiftMatrix 2 * (memoryMatrix walsh2)ᵀ =
      transitionMatrix walsh2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, memoryMatrix_apply, cyclicShiftMatrix_apply,
        transitionMatrix_apply, walsh2, Fin.sum_univ_two] <;>
      linarith
  refine ⟨hA0, fun heq ↦ ?_, hmul⟩
  have h00 := congrFun (congrFun heq 0) 0
  rw [hA0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, hQ00] at h00
  norm_num at h00

/-- Erratum 2 (line 294 vs. line 427): for `Z₀ = 2` and `T = Real.log 2`, the positive-exponent
formula `Z₀ e^{T}` evaluates to `4 ≠ 1`, whereas `Z₀ e^{-T} = 1`. -/
theorem errata_escapeTime_sign_counterexample :
    (2 : ℝ) * Real.exp (escapeTime 1 2) = 4 ∧
      (2 : ℝ) * Real.exp (-escapeTime 1 2) = 1 := by
  rw [escapeTime_apply, one_mul, Real.exp_log (by norm_num), Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

/-- Erratum 3 (line 403): for `P = 2`, `ν = 0`, and `z = ![2, 1/2]`, evaluating `ψ(z_2^2)`
(index `1` in `Fin 2`) gives `1 / 4 ≠ 1`, whereas `hardTanhVec ((z 0) ^ 2 • walsh2 0) =
walsh2 0`. -/
theorem errata_subscript_z2_counterexample :
    let z : Fin 2 → ℝ := ![2, 1 / 2]
    hardTanh ((z 1) ^ 2) = 1 / 4 ∧
      hardTanhVec ((z 0) ^ 2 • walsh2 0) = walsh2 0 := by
  dsimp only
  have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  refine ⟨?_, ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hardTanh_eq_self (by norm_num) (by norm_num)]
    norm_num
  · ext i
    fin_cases i <;>
      simp [hardTanhVec_apply, walsh2, h4, hardTanh_eq_one (by norm_num : (1 : ℝ) ≤ 4)]

/-- Erratum 4 (Footnote 2, line 307): for `κ = 5` and `Z₀ = 6 / 5 ∈ (1, Z_-)`, the discrete map
reaches `Z_1 = 5 / 6 < 1` at `t = 1` (triggering immediate collapse of the coupled system) and
the unconstrained iteration does not converge to `1` (`Z_t → Z_+(5) > 3`). -/
theorem errata_footnote2_limit_counterexample :
    1 < (6 / 5 : ℝ) ∧ (6 / 5 : ℝ) < saliencyFixedMinus 5 ∧
      saliencyOrbit 5 (6 / 5) 1 = 5 / 6 ∧
      ¬ Filter.Tendsto (saliencyOrbit 5 (6 / 5)) Filter.atTop (nhds 1) := by
  have hdisc : (5 : ℝ) ^ 2 - 4 * 5 = 5 := by norm_num
  have hsqrt : Real.sqrt 5 < 13 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt : (6 / 5 : ℝ) < saliencyFixedMinus 5 := by
    rw [saliencyFixedMinus_apply, hdisc]; linarith
  have hnot := not_tendsto_one_of_lt_fixedMinus (by norm_num) (by norm_num) hlt
  refine ⟨by norm_num, hlt, ?_, hnot.2⟩
  simp [saliencyOrbit_succ, saliencyStep_apply]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2603_03201
