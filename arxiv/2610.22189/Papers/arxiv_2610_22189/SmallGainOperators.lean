module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22189.FrictionDissipation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Small-Gain Spatial Norms, Invariant Boxes, Area Gains, and Matrices

This module formalizes the functional norms, invariant boxes, hydraulic area-ratio gains, and
interconnection matrices from `arXiv:2610.22189v3` under standard
Lean axioms:

* Subsystem `C^0([0, 1]; ℓ^2(ℝ^2))` norms `riemannSubsysNorm`, full `C^0` Euclidean/`ℓ^1` norms
  `riemannFullL2Norm`, `riemannFullL1Norm`, `jointStateL1Norm`, and norm equivalences.
* Closed and strict invariant boxes `riemannBox` and `riemannStrictBox`.
* Hydraulic area-ratio functions `WellboreGeometry.alphaHyd`, gain constants
  `WellboreGeometry.paperK` and `repairedK`, and three-way convex partition predicate
  `IsEtaPartition`.
* Interconnection matrix `thetaMatrix`, diagonal decay matrix `aDecayMatrix`, and exogenous input
  gain matrices `bGainMatrix` and `paperBGainMatrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix MeasureTheory

/-! ### 1. Spatial norms, invariant boxes, area-ratio profiles, and gain matrices -/

/-- Spatial `C^0([0, 1]; ℓ^2(ℝ^2))` norm of the `i`-th Riemann subsystem pair `w_i(·)`. -/
def riemannSubsysNorm (w : ℝ → Fin 8 → ℝ) (i : Fin 4) : ℝ :=
  sSup ((fun z ↦ ‖riemannPair (w z) i‖) '' Icc (0 : ℝ) 1)

theorem riemannSubsysNorm_def (w : ℝ → Fin 8 → ℝ) (i : Fin 4) :
    riemannSubsysNorm w i = sSup ((fun z ↦ ‖riemannPair (w z) i‖) '' Icc (0 : ℝ) 1) := by rfl

/-- Full spatial `C^0([0, 1]; ℓ^2(ℝ^8))` norm of `w(·)`. -/
def riemannFullL2Norm (w : ℝ → Fin 8 → ℝ) : ℝ :=
  sSup ((fun z ↦ ‖WithLp.toLp 2 (w z)‖) '' Icc (0 : ℝ) 1)

theorem riemannFullL2Norm_def (w : ℝ → Fin 8 → ℝ) :
    riemannFullL2Norm w = sSup ((fun z ↦ ‖WithLp.toLp 2 (w z)‖) '' Icc (0 : ℝ) 1) := by rfl

/-- Full spatial `C^0([0, 1]; ℓ^1(ℝ^8))` norm of `w(·)`. -/
def riemannFullL1Norm (w : ℝ → Fin 8 → ℝ) : ℝ :=
  sSup ((fun z ↦ ∑ m : Fin 8, |w z m|) '' Icc (0 : ℝ) 1)

theorem riemannFullL1Norm_def (w : ℝ → Fin 8 → ℝ) :
    riemannFullL1Norm w = sSup ((fun z ↦ ∑ m : Fin 8, |w z m|) '' Icc (0 : ℝ) 1) := by rfl

/-- Full spatial `C^0([0, 1]; ℓ^1(ℝ^{n_X + 8}))` norm of the coupled state `(X(·), w(·))`. -/
def jointStateL1Norm {n₁ n₂ : ℕ} (X : ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → Fin 8 → ℝ) : ℝ :=
  sSup ((fun z ↦ (∑ k : FrBDIdx n₁ n₂, |X z k|) + ∑ m : Fin 8, |w z m|) '' Icc (0 : ℝ) 1)

theorem jointStateL1Norm_def {n₁ n₂ : ℕ} (X : ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → Fin 8 → ℝ) :
    jointStateL1Norm X w =
      sSup ((fun z ↦ (∑ k : FrBDIdx n₁ n₂, |X z k|) + ∑ m : Fin 8, |w z m|) '' Icc (0 : ℝ) 1) := by
  rfl

/-- Closed subsystem-norm box `\overline{\mathcal{B}}_w`. -/
def riemannBox (wBar : Fin 4 → ℝ) : Set (ℝ → Fin 8 → ℝ) :=
  {w | ContinuousOn w (Icc 0 1) ∧ ∀ i : Fin 4, riemannSubsysNorm w i ≤ wBar i}

@[simp]
theorem mem_riemannBox_iff {wBar : Fin 4 → ℝ} {w : ℝ → Fin 8 → ℝ} :
    w ∈ riemannBox wBar ↔
      ContinuousOn w (Icc 0 1) ∧ ∀ i : Fin 4, riemannSubsysNorm w i ≤ wBar i := by rfl

/-- Strict interior subsystem-norm box `\mathrm{int}\,\overline{\mathcal{B}}_w`. -/
def riemannStrictBox (wBar : Fin 4 → ℝ) : Set (ℝ → Fin 8 → ℝ) :=
  {w | ContinuousOn w (Icc 0 1) ∧ ∀ i : Fin 4, riemannSubsysNorm w i < wBar i}

@[simp]
theorem mem_riemannStrictBox_iff {wBar : Fin 4 → ℝ} {w : ℝ → Fin 8 → ℝ} :
    w ∈ riemannStrictBox wBar ↔
      ContinuousOn w (Icc 0 1) ∧ ∀ i : Fin 4, riemannSubsysNorm w i < wBar i := by rfl

/-- Inclusion of `riemannStrictBox wBar` into `riemannBox wBar`. -/
theorem riemannStrictBox_subset_riemannBox (wBar : Fin 4 → ℝ) :
    riemannStrictBox wBar ⊆ riemannBox wBar := by
  intro w hw
  rw [mem_riemannStrictBox_iff] at hw
  rw [mem_riemannBox_iff]
  exact ⟨hw.1, fun i ↦ (hw.2 i).le⟩

/-- Pointwise decomposition `‖w‖_{ℓ^2(ℝ^8)}^2 = ∑_{i=1}^4 ‖w_i‖_{ℓ^2(ℝ^2)}^2`. -/
theorem norm_toLp_fin8_sq_eq_sum_riemannPair_sq (v : Fin 8 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin 4, ‖riemannPair v i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_eight, Fin.sum_univ_four]
  simp only [norm_riemannPair_sq, Real.norm_eq_abs, sq_abs]
  change v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 =
    (v 0 ^ 2 + v 4 ^ 2) + (v 1 ^ 2 + v 5 ^ 2) + (v 2 ^ 2 + v 6 ^ 2) + (v 3 ^ 2 + v 7 ^ 2)
  ring

/-- Pointwise comparison between `‖riemannPair v i‖` and `‖WithLp.toLp 2 v‖`. -/
theorem norm_riemannPair_le_norm_toLp (v : Fin 8 → ℝ) (i : Fin 4) :
    ‖riemannPair v i‖ ≤ ‖WithLp.toLp 2 v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toLp_fin8_sq_eq_sum_riemannPair_sq]
  exact Finset.single_le_sum (f := fun j : Fin 4 ↦ ‖riemannPair v j‖ ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Pointwise bound `‖WithLp.toLp 2 v‖ ≤ ∑ i : Fin 4, ‖riemannPair v i‖`. -/
theorem norm_toLp_le_sum_norm_riemannPair (v : Fin 8 → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ i : Fin 4, ‖riemannPair v i‖ := by
  have h0 : 0 ≤ ∑ i : Fin 4, ‖riemannPair v i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) h0, norm_toLp_fin8_sq_eq_sum_riemannPair_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _

/-- Pointwise `ℓ^2`–`ℓ^1` equivalence `‖v‖_{ℓ^2} ≤ ∑ |v_m| ≤ 2 √2 ‖v‖_{ℓ^2}` on `ℝ^8`. -/
theorem norm_toLp_fin8_l1_equiv (v : Fin 8 → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ (∑ m : Fin 8, |v m|) ∧
      (∑ m : Fin 8, |v m|) ≤ 2 * √2 * ‖WithLp.toLp 2 v‖ := by
  have hsum0 : 0 ≤ ∑ m : Fin 8, |v m| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) hsum0, PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun m _ ↦ abs_nonneg (v m)
  · rw [← sq_le_sq₀ hsum0 (by positivity), mul_pow, mul_pow, sq_sqrt zero_le_two,
      PiLp.norm_sq_eq_of_L2]
    have hcs : (∑ m : Fin 8, |v m| * 1) ^ 2 ≤
        (∑ m : Fin 8, |v m| ^ 2) * (∑ _m : Fin 8, (1 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ |v m|) (fun _ ↦ 1)
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Real.norm_eq_abs, sq_abs] at hcs ⊢
    norm_num at hcs ⊢
    linarith

private theorem continuousOn_norm_riemannPair {w : ℝ → Fin 8 → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (i : Fin 4) :
    ContinuousOn (fun z ↦ ‖riemannPair (w z) i‖) (Icc 0 1) := by
  have hpi := continuousOn_pi.mp hw
  have h1 := ((hpi ⟨i.1, by omega⟩).pow 2).add ((hpi ⟨i.1 + 4, by omega⟩).pow 2)
  exact h1.sqrt.congr fun z _ ↦ by
    rw [← sqrt_sq (norm_nonneg _), norm_riemannPair_sq]; rfl

private theorem continuousOn_norm_toLp_fin8 {w : ℝ → Fin 8 → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) :
    ContinuousOn (fun z ↦ ‖WithLp.toLp 2 (w z)‖) (Icc 0 1) := by
  have hpi := continuousOn_pi.mp hw
  have h1 : ContinuousOn (fun z ↦ ∑ m : Fin 8, w z m ^ 2) (Icc 0 1) :=
    continuousOn_finsetSum _ fun m _ ↦ (hpi m).pow 2
  exact h1.sqrt.congr fun z _ ↦ by
    rw [← sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `riemannSubsysNorm`. -/
theorem riemannSubsysNorm_nonneg (w : ℝ → Fin 8 → ℝ) (i : Fin 4) :
    0 ≤ riemannSubsysNorm w i :=
  Real.sSup_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ norm_nonneg _

/-- Pointwise domination of `‖riemannPair (w z) i‖` by `riemannSubsysNorm w i` on `[0, 1]`. -/
theorem norm_riemannPair_le_riemannSubsysNorm {w : ℝ → Fin 8 → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (i : Fin 4) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ‖riemannPair (w z) i‖ ≤ riemannSubsysNorm w i :=
  le_csSup (isCompact_Icc.image_of_continuousOn (continuousOn_norm_riemannPair hw i)).bddAbove
    ⟨z, hz, rfl⟩

/-- Pointwise domination of `‖WithLp.toLp 2 (w z)‖` by `riemannFullL2Norm w` on `[0, 1]`. -/
theorem norm_toLp_le_riemannFullL2Norm {w : ℝ → Fin 8 → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ‖WithLp.toLp 2 (w z)‖ ≤ riemannFullL2Norm w :=
  le_csSup (isCompact_Icc.image_of_continuousOn (continuousOn_norm_toLp_fin8 hw)).bddAbove
    ⟨z, hz, rfl⟩

/-- Equivalence of `riemannFullL2Norm`, `∑ i, riemannSubsysNorm w i`, and `riemannFullL1Norm` on
`C^0([0, 1]; ℝ^8)`. -/
theorem riemannNorms_equiv {w : ℝ → Fin 8 → ℝ} (hw : ContinuousOn w (Icc 0 1)) :
    (∀ i : Fin 4, riemannSubsysNorm w i ≤ riemannFullL2Norm w) ∧
    riemannFullL2Norm w ≤ (∑ i : Fin 4, riemannSubsysNorm w i) ∧
    riemannFullL2Norm w ≤ riemannFullL1Norm w ∧
    riemannFullL1Norm w ≤ 2 * √2 * riemannFullL2Norm w := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpi := continuousOn_pi.mp hw
  have hl1_cont : ContinuousOn (fun z ↦ ∑ m : Fin 8, |w z m|) (Icc 0 1) :=
    continuousOn_finsetSum _ fun m _ ↦ (hpi m).abs
  have hl1_bdd := (isCompact_Icc.image_of_continuousOn hl1_cont).bddAbove
  refine ⟨fun i ↦ csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ fun _ ⟨z, hz, hze⟩ ↦ hze ▸
      (norm_riemannPair_le_norm_toLp (w z) i).trans (norm_toLp_le_riemannFullL2Norm hw hz),
    csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ fun _ ⟨z, hz, hze⟩ ↦ hze ▸
      (norm_toLp_le_sum_norm_riemannPair (w z)).trans
        (Finset.sum_le_sum fun i _ ↦ norm_riemannPair_le_riemannSubsysNorm hw i hz),
    csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ fun _ ⟨z, hz, hze⟩ ↦ hze ▸
      (norm_toLp_fin8_l1_equiv (w z)).1.trans (le_csSup hl1_bdd ⟨z, hz, rfl⟩),
    csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ fun _ ⟨z, hz, hze⟩ ↦ hze ▸
      (norm_toLp_fin8_l1_equiv (w z)).2.trans
        (mul_le_mul_of_nonneg_left (norm_toLp_le_riemannFullL2Norm hw hz) (by positivity))⟩

/-- Scalar transition-norm profile `a ↦ √(1 + a^2) + |a|` appearing in . -/
def areaGainProfile (a : ℝ) : ℝ := √(1 + a ^ 2) + |a|

theorem areaGainProfile_def (a : ℝ) : areaGainProfile a = √(1 + a ^ 2) + |a| := by rfl

@[simp]
theorem areaGainProfile_zero : areaGainProfile 0 = 1 := by
  simp [areaGainProfile]

theorem one_le_areaGainProfile (a : ℝ) : 1 ≤ areaGainProfile a := by
  rw [areaGainProfile]
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + a ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])
  linarith [abs_nonneg a]

/-- Hydraulic logarithmic area-ratio functions `α_i(z, z') = (1/2) ln(A_k(z) / A_k(z'))` for
`A_p, A_a, A_b`. -/
def WellboreGeometry.alphaHyd (G : WellboreGeometry) (i : Fin 3) (z z' : ℝ) : ℝ :=
  match i with
  | 0 => 1 / 2 * Real.log (G.Ap z / G.Ap z')
  | 1 => 1 / 2 * Real.log (G.Aa z / G.Aa z')
  | 2 => 1 / 2 * Real.log (G.Ab z / G.Ab z')

theorem WellboreGeometry.alphaHyd_def (G : WellboreGeometry) (i : Fin 3) (z z' : ℝ) :
    G.alphaHyd i z z' =
      match i with
      | 0 => 1 / 2 * Real.log (G.Ap z / G.Ap z')
      | 1 => 1 / 2 * Real.log (G.Aa z / G.Aa z')
      | 2 => 1 / 2 * Real.log (G.Ab z / G.Ab z') := by rfl

/-- Spatial-transition gain constants `K_{ij}` defined directly from
`G.alphaHyd` and `G.waveSpeed`. -/
def WellboreGeometry.paperK (G : WellboreGeometry) (i : Fin 4) (j : Fin 3) : ℝ :=
  if h : i.1 < 3 then
    let i3 : Fin 3 := ⟨i.1, h⟩
    match j with
    | 0 => sSup ((fun p : ℝ × ℝ ↦ areaGainProfile (G.alphaHyd i3 p.1 p.2)) ''
        {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1})
    | 1 => sSup ((fun z : ℝ ↦ areaGainProfile (G.alphaHyd i3 z 0)) '' Icc (0 : ℝ) 1)
    | 2 => (G.waveSpeed i)⁻¹ * sSup ((fun z : ℝ ↦
        ∫ z' in (0 : ℝ)..z, areaGainProfile (G.alphaHyd i3 z z')) '' Icc (0 : ℝ) 1)
  else
    match j with
    | 0 => 1
    | 1 => 1
    | 2 => (G.waveSpeed 3)⁻¹

theorem WellboreGeometry.paperK_def (G : WellboreGeometry) (i : Fin 4) (j : Fin 3) :
    G.paperK i j =
      if h : i.1 < 3 then
        let i3 : Fin 3 := ⟨i.1, h⟩
        match j with
        | 0 => sSup ((fun p : ℝ × ℝ ↦ areaGainProfile (G.alphaHyd i3 p.1 p.2)) ''
            {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1})
        | 1 => sSup ((fun z : ℝ ↦ areaGainProfile (G.alphaHyd i3 z 0)) '' Icc (0 : ℝ) 1)
        | 2 => (G.waveSpeed i)⁻¹ * sSup ((fun z : ℝ ↦
            ∫ z' in (0 : ℝ)..z, areaGainProfile (G.alphaHyd i3 z z')) '' Icc (0 : ℝ) 1)
      else
        match j with
        | 0 => 1
        | 1 => 1
        | 2 => (G.waveSpeed 3)⁻¹ := by
  unfold WellboreGeometry.paperK
  split_ifs <;> rfl

/-- Repaired `ℓ^2(ℝ^2)` characteristic gain constants `K_{i1} = √2`, `K_{i2} = √2`,
`K_{i3} = λ_i⁻¹` accounting for counter-propagating wave superposition in `ℓ^2(ℝ^2)` while
preserving `K_{i3} = λ_i⁻¹` under symmetric source pairs `G_i^+ = G_i^-`. -/
def repairedK (lam : Fin 4 → ℝ) (i : Fin 4) : Fin 3 → ℝ
  | 0 => √2
  | 1 => √2
  | 2 => (lam i)⁻¹

@[simp]
theorem repairedK_zero (lam : Fin 4 → ℝ) (i : Fin 4) : repairedK lam i 0 = √2 := by rfl

@[simp]
theorem repairedK_one (lam : Fin 4 → ℝ) (i : Fin 4) : repairedK lam i 1 = √2 := by rfl

@[simp]
theorem repairedK_two (lam : Fin 4 → ℝ) (i : Fin 4) : repairedK lam i 2 = (lam i)⁻¹ := by rfl

/-- When `A_p, A_a, A_b` are constant on `[0, 1]`, `G.paperK i 0 = 1`, `G.paperK i 1 = 1`, and
`G.paperK i 2 = (G.waveSpeed i)⁻¹` for every `i : Fin 4`. -/
theorem WellboreGeometry.paperK_of_const_areas (G : WellboreGeometry)
    (hAp : ∀ z ∈ Icc (0 : ℝ) 1, G.Ap z = G.Ap 0)
    (hAa : ∀ z ∈ Icc (0 : ℝ) 1, G.Aa z = G.Aa 0)
    (hAb : ∀ z ∈ Icc (0 : ℝ) 1, G.Ab z = G.Ab 0) (i : Fin 4) :
    G.paperK i 0 = 1 ∧ G.paperK i 1 = 1 ∧ G.paperK i 2 = (G.waveSpeed i)⁻¹ := by
  have hα_zero : ∀ (i3 : Fin 3) {z z' : ℝ}, z ∈ Icc (0 : ℝ) 1 → z' ∈ Icc (0 : ℝ) 1 →
      G.alphaHyd i3 z z' = 0 := by
    intro i3 z z' hz hz'
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    fin_cases i3 <;> simp only [WellboreGeometry.alphaHyd]
    · rw [hAp z hz, hAp z' hz', div_self (G.hAp_pos h0).ne', Real.log_one, mul_zero]
    · rw [hAa z hz, hAa z' hz', div_self (G.hAa_pos 0 h0).ne', Real.log_one, mul_zero]
    · rw [hAb z hz, hAb z' hz', div_self (G.hAb_pos 0 h0).ne', Real.log_one, mul_zero]
  by_cases hi : i.1 < 3
  · set i3 : Fin 3 := ⟨i.1, hi⟩
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} :=
      ⟨le_rfl, le_rfl, zero_le_one⟩
    have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hs0 : ((fun p : ℝ × ℝ ↦ areaGainProfile (G.alphaHyd i3 p.1 p.2)) ''
        {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}) = {1} := Set.ext fun y ↦
      ⟨by rintro ⟨⟨z, z'⟩, ⟨hz'0, hz'z, hz1⟩, rfl⟩
          simp [hα_zero i3 ⟨hz'0.trans hz'z, hz1⟩ ⟨hz'0, hz'z.trans hz1⟩],
       by rintro rfl; exact ⟨(0, 0), h0_mem, by simp [hα_zero i3 h0_Icc h0_Icc]⟩⟩
    have hs1 : ((fun z : ℝ ↦ areaGainProfile (G.alphaHyd i3 z 0)) '' Icc (0 : ℝ) 1) = {1} :=
      Set.ext fun y ↦
        ⟨by rintro ⟨z, hz, rfl⟩; simp [hα_zero i3 hz h0_Icc],
         by rintro rfl; exact ⟨0, h0_Icc, by simp [hα_zero i3 h0_Icc h0_Icc]⟩⟩
    have hint_eq : ∀ z ∈ Icc (0 : ℝ) 1,
        (∫ z' in (0 : ℝ)..z, areaGainProfile (G.alphaHyd i3 z z')) = z := fun z hz ↦ by
      have hcongr : EqOn (fun z' ↦ areaGainProfile (G.alphaHyd i3 z z')) (fun _ ↦ (1 : ℝ))
          (uIcc 0 z) := fun z' hz' ↦ by
        rw [uIcc_of_le hz.1] at hz'; simp [hα_zero i3 hz ⟨hz'.1, hz'.2.trans hz.2⟩]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_one]
    have hs2 : sSup ((fun z : ℝ ↦ ∫ z' in (0 : ℝ)..z, areaGainProfile (G.alphaHyd i3 z z')) ''
        Icc (0 : ℝ) 1) = 1 := le_antisymm
      (csSup_le ⟨_, ⟨0, h0_Icc, rfl⟩⟩ fun _ ⟨z, hz, hze⟩ ↦ hze ▸ (hint_eq z hz).trans_le hz.2)
      ((hint_eq 1 h1_Icc).symm.trans_le (le_csSup
        ⟨1, fun _ ⟨z, hz, hze⟩ ↦ hze ▸ (hint_eq z hz).trans_le hz.2⟩ ⟨1, h1_Icc, rfl⟩))
    simp [WellboreGeometry.paperK, hi, i3, hs0, hs1, hs2]
  · obtain rfl : i = 3 := by ext; omega
    simp [WellboreGeometry.paperK]

/-- Three-way reciprocal convex partition `η_{i1}⁻¹ + η_{i2}⁻¹ + η_{i3}⁻¹ = 1` with `η_{ij} > 0`. -/
def IsEtaPartition (η : Fin 4 → Fin 3 → ℝ) : Prop :=
  (∀ i j, 0 < η i j) ∧ ∀ i, ∑ j : Fin 3, (η i j)⁻¹ = 1

theorem isEtaPartition_iff {η : Fin 4 → Fin 3 → ℝ} :
    IsEtaPartition η ↔ (∀ i j, 0 < η i j) ∧ ∀ i, ∑ j : Fin 3, (η i j)⁻¹ = 1 := by rfl

/-- Elementary three-term convex-partition bound: if `η₁, η₂, η₃ > 0` satisfy
`η₁⁻¹ + η₂⁻¹ + η₃⁻¹ = 1`, then `A + B + C ≤ max (η₁ * A) (max (η₂ * B) (η₃ * C))`. -/
theorem add_three_le_max_of_inv_sum_eq_one {η₁ η₂ η₃ A B C : ℝ}
    (h₁ : 0 < η₁) (h₂ : 0 < η₂) (h₃ : 0 < η₃) (hsum : η₁⁻¹ + η₂⁻¹ + η₃⁻¹ = 1) :
    A + B + C ≤ max (η₁ * A) (max (η₂ * B) (η₃ * C)) := by
  set M := max (η₁ * A) (max (η₂ * B) (η₃ * C))
  have step {x η : ℝ} (hη : 0 < η) (h : η * x ≤ M) : x ≤ η⁻¹ * M := by
    simpa [inv_mul_cancel_left₀ hη.ne'] using mul_le_mul_of_nonneg_left h (inv_pos.mpr hη).le
  have hA := step h₁ (le_max_left _ _)
  have hB := step h₂ ((le_max_left _ _).trans (le_max_right _ _))
  have hC := step h₃ ((le_max_right _ _).trans (le_max_right _ _))
  linarith [show η₁⁻¹ * M + η₂⁻¹ * M + η₃⁻¹ * M = M by
    rw [← add_mul, ← add_mul, hsum, one_mul]]

/-- Three-term supremum convex-partition inequality: for
nonnegative bounded functions `f₁, f₂, f₃` on a nonempty set `S` and `η₁⁻¹ + η₂⁻¹ + η₃⁻¹ = 1`,
`sSup (f₁ '' S) + sSup (f₂ '' S) + sSup (f₃ '' S) ≤ sSup ((η₁ • f₁ + η₂ • f₂ + η₃ • f₃) '' S)`. -/
theorem sSup_add_three_le_of_inv_sum_eq_one {α : Type*} {S : Set α} (hne : S.Nonempty)
    {f₁ f₂ f₃ : α → ℝ} {η₁ η₂ η₃ : ℝ}
    (h₁ : 0 < η₁) (h₂ : 0 < η₂) (h₃ : 0 < η₃) (hsum : η₁⁻¹ + η₂⁻¹ + η₃⁻¹ = 1)
    (hf₁ : ∀ x ∈ S, 0 ≤ f₁ x) (hf₂ : ∀ x ∈ S, 0 ≤ f₂ x) (hf₃ : ∀ x ∈ S, 0 ≤ f₃ x)
    (hb₁ : BddAbove (f₁ '' S)) (hb₂ : BddAbove (f₂ '' S)) (hb₃ : BddAbove (f₃ '' S)) :
    sSup (f₁ '' S) + sSup (f₂ '' S) + sSup (f₃ '' S) ≤
      sSup ((fun x ↦ η₁ * f₁ x + η₂ * f₂ x + η₃ * f₃ x) '' S) := by
  obtain ⟨M₁, hM₁⟩ := hb₁; obtain ⟨M₂, hM₂⟩ := hb₂; obtain ⟨M₃, hM₃⟩ := hb₃
  have hcomb_bdd : BddAbove ((fun x ↦ η₁ * f₁ x + η₂ * f₂ x + η₃ * f₃ x) '' S) :=
    ⟨η₁ * M₁ + η₂ * M₂ + η₃ * M₃, fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ by
      linarith [mul_le_mul_of_nonneg_left (hM₁ ⟨x, hx, rfl⟩) h₁.le,
        mul_le_mul_of_nonneg_left (hM₂ ⟨x, hx, rfl⟩) h₂.le,
        mul_le_mul_of_nonneg_left (hM₃ ⟨x, hx, rfl⟩) h₃.le]⟩
  set U := sSup ((fun x ↦ η₁ * f₁ x + η₂ * f₂ x + η₃ * f₃ x) '' S)
  have hpart {f : α → ℝ} {η : ℝ} (hη : 0 < η)
      (hpt : ∀ x ∈ S, η * f x ≤ η₁ * f₁ x + η₂ * f₂ x + η₃ * f₃ x) :
      η * sSup (f '' S) ≤ U := by
    have hle : sSup (f '' S) ≤ η⁻¹ * U := csSup_le (hne.image _) fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ by
      have hp := (hpt x hx).trans (le_csSup hcomb_bdd ⟨x, hx, rfl⟩)
      simpa [inv_mul_cancel_left₀ hη.ne'] using mul_le_mul_of_nonneg_left hp (inv_pos.mpr hη).le
    simpa [mul_inv_cancel_left₀ hη.ne'] using mul_le_mul_of_nonneg_left hle hη.le
  exact (add_three_le_max_of_inv_sum_eq_one h₁ h₂ h₃ hsum).trans (max_le
    (hpart h₁ fun x hx ↦ by linarith [mul_nonneg h₂.le (hf₂ x hx), mul_nonneg h₃.le (hf₃ x hx)])
    (max_le
      (hpart h₂ fun x hx ↦ by linarith [mul_nonneg h₁.le (hf₁ x hx), mul_nonneg h₃.le (hf₃ x hx)])
      (hpart h₃ fun x hx ↦ by linarith [mul_nonneg h₁.le (hf₁ x hx), mul_nonneg h₂.le (hf₂ x hx)])))

/-- `4 × 4` small-gain interconnection matrix `Θ`, with `riemannVelCoeff = 1 / √2` in the fourth
column. -/
def thetaMatrix (K : Fin 4 → Fin 3 → ℝ) (ψ φ : Fin 4 → Fin 4 → ℝ) (φf : Fin 4 → ℝ)
    (η : Fin 4 → Fin 3 → ℝ) (Cf2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    η i 0 * K i 1 * ψ i j + η i 1 * K i 2 * φ i j +
      if j = 3 then η i 2 * K i 2 * φf i * Cf2 * riemannVelCoeff else 0

@[simp]
theorem thetaMatrix_apply (K : Fin 4 → Fin 3 → ℝ) (ψ φ : Fin 4 → Fin 4 → ℝ) (φf : Fin 4 → ℝ)
    (η : Fin 4 → Fin 3 → ℝ) (Cf2 : ℝ) (i j : Fin 4) :
    thetaMatrix K ψ φ φf η Cf2 i j =
      η i 0 * K i 1 * ψ i j + η i 1 * K i 2 * φ i j +
        if j = 3 then η i 2 * K i 2 * φf i * Cf2 * riemannVelCoeff else 0 := by rfl

/-- Componentwise nonnegativity of `thetaMatrix` when all gain rates are nonnegative. -/
theorem thetaMatrix_nonneg {K : Fin 4 → Fin 3 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {φf : Fin 4 → ℝ}
    {η : Fin 4 → Fin 3 → ℝ} {Cf2 : ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hψ : ∀ i j, 0 ≤ ψ i j) (hφ : ∀ i j, 0 ≤ φ i j)
    (hφf : ∀ i, 0 ≤ φf i) (hη : ∀ i j, 0 ≤ η i j) (hCf2 : 0 ≤ Cf2) (i j : Fin 4) :
    0 ≤ thetaMatrix K ψ φ φf η Cf2 i j := by
  rw [thetaMatrix_apply]
  have hCv : 0 ≤ riemannVelCoeff := div_nonneg zero_le_one (sqrt_nonneg 2)
  split_ifs
  · exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hη i 0) (hK i 1)) (hψ i j))
      (mul_nonneg (mul_nonneg (hη i 1) (hK i 2)) (hφ i j)))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hη i 2) (hK i 2)) (hφf i)) hCf2) hCv)
  · exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hη i 0) (hK i 1)) (hψ i j))
      (mul_nonneg (mul_nonneg (hη i 1) (hK i 2)) (hφ i j))) le_rfl

/-- `4 × 4` diagonal initial-decay matrix `A(ϱ) = diag(K_{i1} exp(ϱ / λ_i))`. -/
def aDecayMatrix (K1 : Fin 4 → ℝ) (lam : Fin 4 → ℝ) (ϱ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun i ↦ K1 i * Real.exp (ϱ / lam i)

@[simp]
theorem aDecayMatrix_mulVec_apply (K1 : Fin 4 → ℝ) (lam : Fin 4 → ℝ) (ϱ : ℝ)
    (v : Fin 4 → ℝ) (i : Fin 4) :
    (aDecayMatrix K1 lam ϱ *ᵥ v) i = K1 i * Real.exp (ϱ / lam i) * v i := by
  simp [aDecayMatrix, Matrix.mulVec_diagonal]

/-- Repaired `4 × 3` exogenous input-gain matrix `B(φ_f, η, w̄)` matching the proof equations in
 (`b_{i,0} = η_{i3} K_{i3} φ_{if}`, `b_{i,1} = η_{i2} K_{i3} φ_{i0}`,
`b_{i,2} = η_{i1} K_{i2} ψ_{i0}`). -/
def bGainMatrix (K : Fin 4 → Fin 3 → ℝ) (ψ0 φ0 φf : Fin 4 → ℝ)
    (η : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i c ↦
    match c with
    | 0 => η i 2 * K i 2 * φf i
    | 1 => η i 1 * K i 2 * φ0 i
    | 2 => η i 0 * K i 1 * ψ0 i

@[simp]
theorem bGainMatrix_apply (K : Fin 4 → Fin 3 → ℝ) (ψ0 φ0 φf : Fin 4 → ℝ)
    (η : Fin 4 → Fin 3 → ℝ) (i : Fin 4) (c : Fin 3) :
    bGainMatrix K ψ0 φ0 φf η i c =
      match c with
      | 0 => η i 2 * K i 2 * φf i
      | 1 => η i 1 * K i 2 * φ0 i
      | 2 => η i 0 * K i 1 * ψ0 i := by rfl

/-- Literal `4 × 3` matrix formula written in  using a scalar vector
`ηScalar : Fin 4 → ℝ` (`1 + (ηScalar i)⁻¹` and `1 + ηScalar i` in columns 2 and 3). -/
def paperBGainMatrix (K : Fin 4 → Fin 3 → ℝ) (ψ0 φ0 φf : Fin 4 → ℝ)
    (η : Fin 4 → Fin 3 → ℝ) (ηScalar : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i c ↦
    match c with
    | 0 => η i 2 * K i 2 * φf i
    | 1 => (1 + (ηScalar i)⁻¹) * K i 2 * φ0 i
    | 2 => (1 + ηScalar i) * K i 1 * ψ0 i

@[simp]
theorem paperBGainMatrix_apply (K : Fin 4 → Fin 3 → ℝ) (ψ0 φ0 φf : Fin 4 → ℝ)
    (η : Fin 4 → Fin 3 → ℝ) (ηScalar : Fin 4 → ℝ) (i : Fin 4) (c : Fin 3) :
    paperBGainMatrix K ψ0 φ0 φf η ηScalar i c =
      match c with
      | 0 => η i 2 * K i 2 * φf i
      | 1 => (1 + (ηScalar i)⁻¹) * K i 2 * φ0 i
      | 2 => (1 + ηScalar i) * K i 1 * ψ0 i := by rfl

end Papers.arxiv_2610_22189
