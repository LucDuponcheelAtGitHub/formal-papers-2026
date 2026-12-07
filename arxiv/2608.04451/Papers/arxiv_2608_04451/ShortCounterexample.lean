module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.DeadAndRobust
public import Papers.arxiv_2608_04451.DeadNeuron
public import Papers.arxiv_2608_04451.DiscreteDescent
public import Papers.arxiv_2608_04451.MeasurableFlow
public import Papers.arxiv_2608_04451.PersistentSlideAsymptotics

/-!
# Main Counterexample Theorem and Problem Refutation (`arXiv:2608.04451`)

This module formalizes `introduction::main theorem` and refutes `intro:: the problem`
(`ProblemAssertion`) from `intro.tex` and `proof.tex`:

* `main_theorem`: for every prime `p ≥ 5`, patching the continuous dead-chamber stopped
  trajectory assignment `Φ_stop` on an open positive-probability subset `U ⊆ initActiveSet p`
  with a global measurable selection `Φ₁` produces a global measurable Clarke trajectory
  assignment `Φ` whose trajectories starting in `U` freeze in finite time at nonzero non-pure
  dead states, refuting `ProblemAssertion p Φ`.
* `not_problemAssertion_of_isMeasurableTrajAssignment`: by `thm_app_dead`, *every* measurable
  assignment of complete Clarke trajectories `Φ` fails `ProblemAssertion p Φ`.

## Source correspondence

* `intro.tex` (`\label{introduction::main theorem}`, `\label{intro:: the problem}`)
* `proof.tex` (`\label{short counterexample}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function MeasureTheory Metric Set
open scoped ProbabilityTheory Topology

public section

private lemma not_problemAssertion_of_nonpure_open {p : ℕ} [NeZero p] {U : Set (ParamSpace p)}
    (hpos : 0 < (stdGaussianParam p)[U | initActiveSet p]) {Φ : ParamSpace p → TrajSpace p}
    (hfail : ∀ θ₀ ∈ U, ∃ θhat : ParamSpace p,
      Tendsto (fun t : ℝ ↦ ‖trajExtend (Φ θ₀) t‖⁻¹ • trajExtend (Φ θ₀) t) atTop (𝓝 θhat) ∧
      ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat) :
    ¬ ProblemAssertion p Φ := by
  intro hprob
  rw [problemAssertion_iff, ae_iff] at hprob
  have hsub : U ⊆ {θ₀ : ParamSpace p | ¬ ∃ θhat : ParamSpace p,
      Tendsto (fun t : ℝ ↦ ‖trajExtend (Φ θ₀) t‖⁻¹ • trajExtend (Φ θ₀) t) atTop (𝓝 θhat) ∧
      ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat} := by
    intro θ₀ hθ₀ ⟨θhat', hlim', hpure'⟩
    obtain ⟨θhat, hlim, hnotpure⟩ := hfail θ₀ hθ₀
    have heq : θhat' = θhat := tendsto_nhds_unique hlim' hlim
    exact hnotpure (heq ▸ hpure')
  have hnull : (stdGaussianParam p)[|initActiveSet p] U = 0 := measure_mono_null hsub hprob
  exact hpos.ne' hnull

/-- **Main Theorem (`introduction::main theorem`)**: for every prime `p ≥ 5`, there exist a
nonempty open set `U ⊆ initActiveSet p` of strictly positive conditional Gaussian probability given
initial activity and a global measurable assignment `Φ` of complete Clarke trajectories such that
every trajectory starting in `U` reaches a nonzero stationary dead-neuron state at finite time
`T > 0` whose normalized limiting direction is not supported on any single nonzero real Fourier
class, and hence `¬ ProblemAssertion p Φ`. -/
theorem main_theorem (p : ℕ) [NeZero p] (_hp_prime : p.Prime) (hp5 : 5 ≤ p) :
    ∃ U : Set (ParamSpace p), ∃ Φ : ParamSpace p → TrajSpace p,
      IsOpen U ∧ U.Nonempty ∧ U ⊆ initActiveSet p ∧
      0 < (stdGaussianParam p)[U | initActiveSet p] ∧
      IsMeasurableTrajAssignment p Φ ∧
      (∀ θ₀ ∈ U,
        trajExtend (Φ θ₀) 0 = θ₀ ∧
        IsClarkeTrajectory p (trajExtend (Φ θ₀)) ∧
        ∃ T : ℝ, 0 < T ∧
          (∀ a b : ZMod p, preact p (trajExtend (Φ θ₀) T) a b ≤ 0) ∧
          (∀ t ≥ T, trajExtend (Φ θ₀) t = trajExtend (Φ θ₀) T) ∧
          trajExtend (Φ θ₀) T ≠ 0 ∧
          0 < centeredNormSq p (trajExtend (Φ θ₀) T) ∧
          ∃ θhat : ParamSpace p,
            Tendsto (fun t : ℝ ↦ ‖trajExtend (Φ θ₀) t‖⁻¹ • trajExtend (Φ θ₀) t) atTop (𝓝 θhat) ∧
            ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat) ∧
      ¬ ProblemAssertion p Φ := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  let δ₀ : ℝ := (1 - 2 / ((p : ℝ) - 1)) / 2
  have h2div : 2 / ((p : ℝ) - 1) < 1 := by
    rw [div_lt_one hp1_pos]
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr h2div)
  have hΓ_dead : ((p : ℝ) / (2 * ((p : ℝ) - 1))) * (1 : ℝ) ^ 2 < (p : ℝ) ^ 2 := by
    have h1 : (p : ℝ) / (2 * ((p : ℝ) - 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith
    have h2 : (1 : ℝ) < (p : ℝ) ^ 2 := by
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      nlinarith
    linarith [mul_one ((p : ℝ) / (2 * ((p : ℝ) - 1)))]
  have hB : (1 : ℝ) / 2 < (p : ℝ) := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  obtain ⟨θ_b0, T_b0, hTb0_pos, hθb0_init, hθb0_ode, hθb0_pos, hθb0_z, _, hcn0, hfrac0,
    _, _, _, _, _, _, _, _, _, _, _⟩ :=
    centralSmoothField_dead_chamber hp5 zero_lt_one hB hp_pos zero_lt_one hΓ_dead
  let θ_end : ParamSpace p := θ_b0 T_b0
  have hfrac_ev : ∀ᶠ θ in 𝓝 θ_end,
      0 < centeredNormSq p θ ∧
      ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 → fourierEnergyFrac p ζ θ < 1 - δ₀ :=
    eventually_centeredNormSq_pos_and_fourierEnergyFrac_lt hcn0 fun ζ h1 h2 ↦ by
      rw [hfrac0 ζ h1 h2]; dsimp only [δ₀]; linarith
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.mem_nhds_iff.mp hfrac_ev
  obtain ⟨θ_b, T_b, hTb_pos, hθb_init, hθb_ode, hθb_pos, hθb_z, _, _, _,
    U, t_max, T_hit, Φ_stop, _, hU_open, hbase_in_U, hU_sub, _, hΦ_cont, hU_prop⟩ :=
    centralSmoothField_dead_chamber hp5 zero_lt_one hB hp_pos hρ hΓ_dead
  have hθb_eqOn : ∀ t ≥ 0, θ_b t = θ_b0 t := fun t ht ↦
    eqOn_of_ode_closedBall (fun R _ ↦ lipschitzOnWith_closedBall_of_contDiff
      contDiff_centralSmoothField R) ht (fun s hs ↦ hθb_ode s hs.1)
      (fun s hs ↦ hθb0_ode s hs.1) (hθb_init.trans hθb0_init.symm) t ⟨ht, le_rfl⟩
  have hTb_eq : T_b = T_b0 := le_antisymm
    (by
      by_contra! hlt
      have hpos := hθb_pos T_b0 ⟨hTb0_pos.le, hlt⟩
      rw [hθb_eqOn T_b0 hTb0_pos.le, hθb0_z] at hpos
      exact lt_irrefl 0 hpos)
    (by
      by_contra! hlt
      have hpos := hθb0_pos T_b ⟨hTb_pos.le, hlt⟩
      rw [← hθb_eqOn T_b hTb_pos.le, hθb_z] at hpos
      exact lt_irrefl 0 hpos)
  have hθb_end_eq : θ_b T_b = θ_end := by rw [hTb_eq, hθb_eqOn T_b0 hTb0_pos.le]
  obtain ⟨Φ₁, hΦ₁⟩ := exists_measurableTrajAssignment (p := p)
  let Φ : ParamSpace p → TrajSpace p := fun θ₀ ↦ if θ₀ ∈ U then Φ_stop θ₀ else Φ₁ θ₀
  have hΦ_meas : IsMeasurableTrajAssignment p Φ :=
    patch_measurableTrajAssignment hU_open.measurableSet hΦ_cont
      (fun θ₀ hθ₀ ↦ ⟨(hU_prop θ₀ hθ₀).2.2.1, (hU_prop θ₀ hθ₀).2.2.2.1⟩) hΦ₁
  have hU_ne : U.Nonempty := ⟨_, hbase_in_U⟩
  have hU_pos : 0 < (stdGaussianParam p)[U | initActiveSet p] :=
    cond_stdGaussianParam_pos_of_open_subset hU_open hU_ne hU_sub
  have htraj : ∀ θ₀ ∈ U,
      trajExtend (Φ θ₀) 0 = θ₀ ∧
      IsClarkeTrajectory p (trajExtend (Φ θ₀)) ∧
      ∃ T : ℝ, 0 < T ∧
        (∀ a b : ZMod p, preact p (trajExtend (Φ θ₀) T) a b ≤ 0) ∧
        (∀ t ≥ T, trajExtend (Φ θ₀) t = trajExtend (Φ θ₀) T) ∧
        trajExtend (Φ θ₀) T ≠ 0 ∧
        0 < centeredNormSq p (trajExtend (Φ θ₀) T) ∧
        ∃ θhat : ParamSpace p,
          Tendsto (fun t : ℝ ↦ ‖trajExtend (Φ θ₀) t‖⁻¹ • trajExtend (Φ θ₀) t) atTop (𝓝 θhat) ∧
          ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat := by
    intro θ₀ hθ₀
    have hΦ_eq : Φ θ₀ = Φ_stop θ₀ := ite_eq_left hθ₀
    obtain ⟨hT_pos, _, hΦ0, hΦ_cl, _, _, h00_z, hoff, _, hstop, hball⟩ := hU_prop θ₀ hθ₀
    let T : ℝ := T_hit θ₀
    have hball_end : trajExtend (Φ θ₀) T ∈ ball θ_end ρ := by
      rw [hΦ_eq, ← hθb_end_eq]; exact hball
    obtain ⟨hcn, hfrac⟩ := hρ_ball hball_end
    have hne0 : trajExtend (Φ θ₀) T ≠ 0 := ne_zero_of_centeredNormSq_pos hcn
    have hdead : ∀ a b : ZMod p, preact p (trajExtend (Φ θ₀) T) a b ≤ 0 := fun a b ↦ by
      rw [hΦ_eq]
      by_cases hab : (a, b) = (0, 0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; exact h00_z.le
      · exact (hoff T ⟨hT_pos.le, le_rfl⟩ a b hab).le
    have hstop' : ∀ t ≥ T, trajExtend (Φ θ₀) t = trajExtend (Φ θ₀) T := fun t ht ↦ by
      rw [hΦ_eq]; exact hstop t ht
    let θhat : ParamSpace p := ‖trajExtend (Φ θ₀) T‖⁻¹ • trajExtend (Φ θ₀) T
    have htend : Tendsto (fun t : ℝ ↦ ‖trajExtend (Φ θ₀) t‖⁻¹ • trajExtend (Φ θ₀) t)
        atTop (𝓝 θhat) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      rw [hstop' t ht]
    have hnotpure : ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat :=
      not_exists_isFreqPure_of_fourierEnergyFrac_lt_sub hδ₀ fun ζ h1 h2 ↦ by
        dsimp only [θhat]
        rw [fourierEnergyFrac_smul (inv_ne_zero (norm_ne_zero_iff.mpr hne0))]
        exact hfrac ζ h1 h2
    refine ⟨by rw [trajExtend_of_nonneg _ le_rfl, hΦ_eq, hΦ0], hΦ_eq ▸ hΦ_cl,
      T, hT_pos, hdead, hstop', hne0, hcn, θhat, htend, hnotpure⟩
  refine ⟨U, Φ, hU_open, hU_ne, hU_sub, hU_pos, hΦ_meas, htraj, ?_⟩
  exact not_problemAssertion_of_nonpure_open hU_pos fun θ₀ hθ₀ ↦
    (htraj θ₀ hθ₀).2.2.choose_spec.2.2.2.2.2

/-- **Universal Refutation of Problem `intro:: the problem`**: for every prime `p ≥ 5` and
*every* global measurable assignment `Φ` of complete Clarke trajectories, `ProblemAssertion p Φ`
fails (`thm_app_dead` removes the Clarke selection freedom completely). -/
theorem not_problemAssertion_of_isMeasurableTrajAssignment (p : ℕ) [NeZero p]
    (hp_prime : p.Prime) (hp5 : 5 ≤ p) {Φ : ParamSpace p → TrajSpace p}
    (hΦ : IsMeasurableTrajAssignment p Φ) : ¬ ProblemAssertion p Φ := by
  obtain ⟨U, _, _, _, _, _, hU_pos, _, hU_prop⟩ := thm_app_dead p hp_prime hp5
  refine not_problemAssertion_of_nonpure_open hU_pos fun θ₀ hθ₀ ↦ ?_
  have hsol := (isMeasurableTrajAssignment_iff.mp hΦ).2 θ₀
  have h0 : trajExtend (Φ θ₀) 0 = θ₀ := by
    rw [trajExtend_of_nonneg _ le_rfl, hsol.1]
  obtain ⟨_, _, _, _, _, _, θhat, hlim, hnotpure⟩ :=
    (hU_prop θ₀ hθ₀).2.1 (trajExtend (Φ θ₀)) hsol.2 h0
  exact ⟨θhat, hlim, hnotpure⟩

end

end Papers.arxiv_2608_04451
