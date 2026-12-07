module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00193.Defs
public import Papers.arxiv_2601_00193.GridLemmas
public import Papers.arxiv_2601_00193.Stability

/-!
# Stencil and Inverse Helmholtz Estimates for the Step I $L^2$-RHS Counterexample

Establishes uniform inverse-Helmholtz bounds `(I - K)⁻¹` on periodic grid functions and their
first/second discrete derivatives, together with the explicit pure-rational family `(v, ψ₁, ψ₂)`
and left-boundary stencil estimates used by `Step1L2Counterexample.lean`.

## Source correspondence

- `V2.tex` (`arXiv:2601.00193`), Section 5.4.
- `README.md#formalization-notes`, Item 4.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2601_00193

private lemma h1Seminorm_eq_bwd (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridH1Seminorm h w = gridL2Norm h (backwardDiffX h w) := by
  simp only [gridH1Seminorm_apply, gridL2Norm_apply, gridH1Inner_apply, gridInner_apply]

private lemma padeOperator_compactSecondDiff {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (g : ZMod M → ℝ) :
    compactSecondDiff L hL M (padeOperator (spatialStep L M) g) =
      secondDiffX (spatialStep L M) g := by
  rw [eq_comm, eq_compactSecondDiff_iff hL]; intro p
  simp only [padeOperator_apply, secondDiffX_eq_threePoint]; ring

private lemma helmholtz_energy_identity (M : ℕ) [NeZero M] (z : ZMod M → ℝ) :
    let h := spatialStep 1 M
    let y := (helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one M).symm z
    let Ky := compactSecondDiff 1 zero_lt_one M y
    y - Ky = z ∧ gridL2Norm h y ^ 2 + compactSliceEnergy h y Ky = gridInner h z y := by
  intro h y Ky
  have hh := spatialStep_pos zero_lt_one M
  have hy_eq : y - Ky = z := by
    simpa only [helmholtzCompactEquiv_apply, one_smul] using
      (helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one M).apply_symm_apply z
  have hS : ∀ p : ZMod M, Ky p = secondDiffX h y p - (h ^ 2 / 12) * secondDiffX h Ky p +
      (0 : ZMod M → ℝ) p := fun p ↦ by
    rw [Pi.zero_apply, add_zero]; exact (eq_compactSecondDiff_iff zero_lt_one y _).mp rfl p
  have hKy_y := gridInner_eq_of_compactAux hh hS
  simp only [gridInner_zero_right, gridInner_zero_left, mul_zero, add_zero] at hKy_y
  have he : gridInner h z y = gridInner h y y - gridInner h Ky y := by
    rw [← hy_eq, gridInner_sub_left]
  rw [← gridL2Norm_sq hh.le y, hKy_y] at he
  exact ⟨hy_eq, by rw [compactSliceEnergy_apply]; linarith⟩

/-- Uniform $L^2$ contraction `(I - K)⁻¹` on the unit-length periodic grid (`L = μ = 1`). -/
lemma helmholtz_symm_l2_le (M : ℕ) [NeZero M] (z : ZMod M → ℝ) :
    gridL2Norm (spatialStep 1 M)
      ((helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one M).symm z) ≤
      gridL2Norm (spatialStep 1 M) z := by
  set h := spatialStep 1 M; have hh := spatialStep_pos zero_lt_one M
  set y := (helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one M).symm z
  obtain ⟨_, hid⟩ := helmholtz_energy_identity M z
  have hcs := (le_abs_self (gridInner h z y)).trans (abs_gridInner_le hh.le z y)
  have hc := compactSliceEnergy_nonneg hh y (compactSecondDiff 1 zero_lt_one M y)
  rcases eq_or_lt_of_le (gridL2Norm_nonneg h y) with hy0 | hy_pos
  · rw [← hy0]; exact gridL2Norm_nonneg h z
  · nlinarith only [hid, hcs, hc, hy_pos]

private lemma gridInner_forwardDiffX_eq_neg_backwardDiffX {h : ℝ} (hh : h ≠ 0)
    {M : ℕ} [NeZero M] (ψ y : ZMod M → ℝ) :
    gridInner h (forwardDiffX h ψ) y = -gridInner h ψ (backwardDiffX h y) := by
  have hsh : ∑ p : ZMod M, ψ (p + 1) * y p = ∑ p : ZMod M, ψ p * y (p - 1) := by
    simpa only [Equiv.subRight_apply, sub_add_cancel] using
      (Equiv.sum_comp (Equiv.subRight (1 : ZMod M)) (fun p ↦ ψ (p + 1) * y p)).symm
  rw [gridInner_apply, gridInner_apply, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∀ p : ZMod M, h * (forwardDiffX h ψ p * y p) = ψ (p + 1) * y p - ψ p * y p := by
    intro p; rw [forwardDiffX_apply]; field_simp
  have h2 : ∀ p : ZMod M, h * (ψ p * backwardDiffX h y p) = ψ p * y p - ψ p * y (p - 1) := by
    intro p; rw [backwardDiffX_apply]; field_simp
  simp_rw [h1, h2, Finset.sum_sub_distrib, hsh]; ring

/-- Uniform $L^2$ smoothing bound `‖(I - K)⁻¹ δₓ⁺ ψ‖ ≤ (1/2) ‖ψ‖`. -/
lemma helmholtz_symm_forwardDiffX_le (M : ℕ) [NeZero M] (ψ : ZMod M → ℝ) :
    let h := spatialStep 1 M
    gridL2Norm h ((helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one M).symm
      (forwardDiffX h ψ)) ≤ (1 / 2 : ℝ) * gridL2Norm h ψ := by
  intro h; have hh := spatialStep_pos zero_lt_one M
  set y := (helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one M).symm (forwardDiffX h ψ)
  obtain ⟨_, hid⟩ := helmholtz_energy_identity M (forwardDiffX h ψ)
  have hc := compactSliceEnergy_ge hh y (compactSecondDiff 1 zero_lt_one M y)
  rw [gridInner_forwardDiffX_eq_neg_backwardDiffX hh.ne' ψ y] at hid
  have hcs := (le_abs_self (-gridInner h ψ (backwardDiffX h y))).trans
    (by simpa only [abs_neg] using abs_gridInner_le hh.le ψ (backwardDiffX h y))
  rw [← h1Seminorm_eq_bwd] at hcs
  have hsq : gridL2Norm h y ^ 2 ≤ ((1 / 2 : ℝ) * gridL2Norm h ψ) ^ 2 := by
    have h1 : 0 ≤ (gridL2Norm h ψ / 2 - gridH1Seminorm h y) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (h ^ 2 / 18) * gridL2Norm h (compactSecondDiff 1 zero_lt_one M y) ^ 2 := by
      positivity
    nlinarith only [hid, hc, hcs, h1, h2]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) (gridL2Norm_nonneg h ψ)))

private lemma gridL2Norm_padeOperator_le (M : ℕ) [NeZero M] (ψ : ZMod M → ℝ) :
    gridL2Norm (spatialStep 1 M) (padeOperator (spatialStep 1 M) ψ) ≤
      gridL2Norm (spatialStep 1 M) ψ := by
  set h := spatialStep 1 M; have hh := spatialStep_pos zero_lt_one M
  have hp : padeOperator h ψ = ψ + (h ^ 2 / 12) • secondDiffX h ψ := funext fun p ↦ by
    simp [padeOperator_apply]
  have hsd_norm : gridL2Norm h (secondDiffX h ψ) ≤ (2 / h) * gridH1Seminorm h ψ := by
    have hs : secondDiffX h ψ = (1 / h) • (forwardDiffX h ψ + (-1 : ℝ) • backwardDiffX h ψ) :=
      funext fun p ↦ by
        simp only [secondDiffX_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [hs, gridL2Norm_smul, abs_of_pos (one_div_pos.mpr hh)]
    have htri := gridL2Norm_add_le hh.le (forwardDiffX h ψ) ((-1 : ℝ) • backwardDiffX h ψ)
    rw [gridL2Norm_smul, abs_neg, abs_one, one_mul, gridL2Norm_forwardDiffX_eq_gridH1Seminorm,
      ← h1Seminorm_eq_bwd] at htri
    exact (mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr hh.le)).trans_eq (by ring)
  have hsq : gridL2Norm h (padeOperator h ψ) ^ 2 ≤ gridL2Norm h ψ ^ 2 := by
    rw [gridL2Norm_sq hh.le, hp]
    simp only [gridInner_add_left, gridInner_add_right, gridInner_smul_left,
      gridInner_smul_right]
    rw [← gridL2Norm_sq hh.le (secondDiffX h ψ), ← gridL2Norm_sq hh.le ψ,
      gridInner_secondDiffX_left hh.ne', gridInner_secondDiffX_right hh.ne']
    simp only [← gridH1Seminorm_sq hh.le ψ]
    have hm := pow_le_pow_left₀ (gridL2Norm_nonneg h _) hsd_norm 2
    have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ h ^ 4 / 144)
    have hh_ne := hh.ne'
    have heq : (h ^ 4 / 144) * ((2 / h) * gridH1Seminorm h ψ) ^ 2 =
        (h ^ 2 / 36) * gridH1Seminorm h ψ ^ 2 := by field_simp; ring
    rw [heq] at hmul
    have hh1_nn : 0 ≤ gridH1Seminorm h ψ ^ 2 := sq_nonneg _
    nlinarith only [hmul, hh1_nn, show 0 ≤ h ^ 2 by positivity]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (gridL2Norm_nonneg h ψ))

/-- Uniform $L^2$ smoothing bound `‖(I - K)⁻¹ δₓₓ ψ‖ ≤ 2 ‖ψ‖`. -/
lemma helmholtz_symm_secondDiffX_le (M : ℕ) [NeZero M] (ψ : ZMod M → ℝ) :
    let h := spatialStep 1 M
    gridL2Norm h ((helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one M).symm
      (secondDiffX h ψ)) ≤ 2 * gridL2Norm h ψ := by
  intro h; have hh := spatialStep_pos zero_lt_one M
  let E := helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one M
  set p := padeOperator h ψ
  set y := E.symm (secondDiffX h ψ)
  have hEp : E p = p - secondDiffX h ψ := by
    rw [helmholtzCompactEquiv_apply, one_smul, padeOperator_compactSecondDiff zero_lt_one ψ]
  have hy_add : y + p = E.symm p := by
    apply E.injective; rw [map_add, E.apply_symm_apply, E.apply_symm_apply, hEp]; abel
  have htri : gridL2Norm h y ≤ gridL2Norm h (y + p) + gridL2Norm h p := by
    have hsub := gridL2Norm_add_le hh.le (y + p) ((-1 : ℝ) • p)
    rw [gridL2Norm_smul, abs_neg, abs_one, one_mul,
      show y + p + (-1 : ℝ) • p = y from funext fun _ ↦ by simp] at hsub
    exact hsub
  have h1 : gridL2Norm h (y + p) ≤ gridL2Norm h p := hy_add ▸ helmholtz_symm_l2_le M p
  linarith [htri, h1, gridL2Norm_padeOperator_le M ψ]

private noncomputable def step1CexRhs (M : ℕ) [NeZero M] (v : ZMod M → ℝ) : ZMod M → ℝ :=
  let h := spatialStep 1 M
  let Kv := compactSecondDiff 1 zero_lt_one M v
  advectionPsi h v v - (h ^ 2 / 2) • advectionPsi h Kv v + centerDiffX h v -
    (h ^ 2 / 6) • centerDiffX h Kv - Kv

/-- Inverse-Helmholtz image `(I - K) ζ` yielding midpoint `v = (ε_c^0 + ε_c^1) / 2` in Step I. -/
noncomputable def step1CexZ (M : ℕ) [NeZero M] (v : ZMod M → ℝ) : ZMod M → ℝ :=
  v - compactSecondDiff 1 zero_lt_one M v + (1 / 20 : ℝ) • step1CexRhs M v

/-- Any grid profile `v` induces a valid 1-step Step I perturbation solution around `φ = 0` with
midpoint `(ε_c^0 + ε_c^1) / 2 = v` and zero source perturbation `r = 0`. -/
lemma step1_perturbation_from_midpoint (M : ℕ) [NeZero M] (v : ZMod M → ℝ) :
    let ζ := (helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one M).symm (step1CexZ M v)
    let ε_c : ℕ → ZMod M → ℝ := fun q ↦ if q = 0 then ζ else (2 : ℝ) • v - ζ
    let σ_c : ℕ → ZMod M → ℝ := fun q ↦ compactSecondDiff 1 zero_lt_one M (ε_c q)
    IsStep1PerturbationDiff 1 1 1 (1 / 10) M 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0) ζ
      (fun _ _ ↦ 0) ε_c σ_c := by
  intro ζ ε_c σ_c
  have hτ : coarseTimeStep (1 / 10 : ℝ) 1 = 1 / 10 := by simp [coarseTimeStep_apply]
  have hz_eq : ζ - compactSecondDiff 1 zero_lt_one M ζ = step1CexZ M v := by
    simpa only [helmholtzCompactEquiv_apply, one_smul] using
      (helmholtzCompactEquiv 1 1 zero_le_one zero_lt_one M).apply_symm_apply (step1CexZ M v)
  rw [isStep1PerturbationDiff_iff, hτ]
  refine ⟨fun q hq p ↦ ?_, fun q _ p ↦ (eq_compactSecondDiff_iff zero_lt_one _ _).mp rfl p,
    fun p ↦ by simp [ε_c]⟩
  have hq1 : q = 1 := by rw [Finset.mem_Icc] at hq; omega
  subst hq1
  have havg_e : timeAvg ε_c 1 = v := funext fun j ↦ by simp [timeAvg_apply, ε_c]
  have havg_s : timeAvg σ_c 1 = compactSecondDiff 1 zero_lt_one M v := by
    have hsm : σ_c 1 + σ_c 0 = (2 : ℝ) • compactSecondDiff 1 zero_lt_one M v := by
      rw [show σ_c 1 = compactSecondDiff 1 zero_lt_one M ((2 : ℝ) • v - ζ) from rfl,
        show σ_c 0 = compactSecondDiff 1 zero_lt_one M ζ from rfl, map_sub, map_smul]; abel
    ext j; rw [timeAvg_apply, ← Pi.add_apply, hsm]; simp [smul_eq_mul]
  have hdt_e : timeDiff (1 / 10 : ℝ) ε_c 1 = (20 : ℝ) • (v - ζ) := funext fun j ↦ by
    simp [timeDiff_apply, ε_c]; ring
  have hdt_s : timeDiff (1 / 10 : ℝ) σ_c 1 =
      (20 : ℝ) • (compactSecondDiff 1 zero_lt_one M v - compactSecondDiff 1 zero_lt_one M ζ) := by
    have hsub : σ_c 1 - σ_c 0 =
        (2 : ℝ) • (compactSecondDiff 1 zero_lt_one M v - compactSecondDiff 1 zero_lt_one M ζ) := by
      rw [show σ_c 1 = compactSecondDiff 1 zero_lt_one M ((2 : ℝ) • v - ζ) from rfl,
        show σ_c 0 = compactSecondDiff 1 zero_lt_one M ζ from rfl, map_sub, map_smul]; module
    ext j; rw [timeDiff_apply, ← Pi.sub_apply, hsub]; simp [smul_eq_mul]; ring
  have h0e : timeAvg (fun n j ↦ (0 : ℝ) + ε_c n j) 1 = v := by
    simpa only [zero_add] using havg_e
  have h0s : timeAvg (fun n j ↦ (0 : ℝ) + σ_c n j) 1 = compactSecondDiff 1 zero_lt_one M v := by
    simpa only [zero_add] using havg_s
  have h00 : timeAvg (fun (_ : ℕ) (_ : ZMod M) ↦ (0 : ℝ)) 1 = 0 := by ext j; simp [timeAvg_apply]
  have hadv0 : advectionPsi (spatialStep 1 M) (0 : ZMod M → ℝ) 0 p = 0 := by
    simp [advectionPsi_apply, centerDiffX_apply]
  rw [h0e, h0s, havg_e, havg_s, h00, hadv0, hdt_e, hdt_s]
  have hzp := congrFun hz_eq p
  simp only [step1CexZ, step1CexRhs, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hzp
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, sub_zero]
  linarith

private def IsOddRefl (M : ℕ) (f : ZMod M → ℝ) : Prop :=
  ∀ p : ZMod M, f (1 - p) = -f p

private lemma oddRefl_secondDiffX (h : ℝ) {M : ℕ} {f : ZMod M → ℝ} (hf : IsOddRefl M f) :
    IsOddRefl M (secondDiffX h f) := fun p ↦ by
  simp only [secondDiffX_eq_threePoint]
  rw [show (1 - p) + 1 = 1 - (p - 1) by ring, show (1 - p) - 1 = 1 - (p + 1) by ring,
    hf (p - 1), hf p, hf (p + 1)]
  ring

private lemma oddRefl_padeOperator (h : ℝ) {M : ℕ} {f : ZMod M → ℝ} (hf : IsOddRefl M f) :
    IsOddRefl M (padeOperator h f) := fun p ↦ by
  simp only [padeOperator_apply, hf p, oddRefl_secondDiffX h hf p]; ring

private lemma oddRefl_advectionPsi (h : ℝ) {M : ℕ} {a b : ZMod M → ℝ}
    (ha : IsOddRefl M a) (hb : IsOddRefl M b) :
    IsOddRefl M (advectionPsi h a b) := fun p ↦ by
  simp only [advectionPsi_apply, centerDiffX_apply]
  rw [show (1 - p) + 1 = 1 - (p - 1) by ring, show (1 - p) - 1 = 1 - (p + 1) by ring,
    ha p, ha (p - 1), ha (p + 1), hb (p - 1), hb (p + 1)]
  ring

private lemma oddRefl_forwardDiffX_of_symm {h : ℝ} {M : ℕ} {f : ZMod M → ℝ}
    (hf : ∀ q : ZMod M, f (2 - q) = f q) (p : ZMod M) :
    forwardDiffX h f (1 - p) = -forwardDiffX h f p := by
  simp only [forwardDiffX_apply]
  rw [show (1 - p) + 1 = 2 - p by ring, hf p, ← hf (p + 1),
    show 2 - (p + 1) = 1 - p by ring]
  ring

private lemma step1CexZ_sub_one_eq (M : ℕ) [NeZero M] (g : ZMod M → ℝ) (p : ZMod M) :
    step1CexZ M (fun q ↦ padeOperator (spatialStep 1 M) g q - 1) p + 1 =
      padeOperator (spatialStep 1 M) g p - secondDiffX (spatialStep 1 M) g p + (1 / 20 : ℝ) *
        (advectionPsi (spatialStep 1 M) (padeOperator (spatialStep 1 M) g)
          (padeOperator (spatialStep 1 M) g) p -
          (spatialStep 1 M ^ 2 / 2) * advectionPsi (spatialStep 1 M)
            (secondDiffX (spatialStep 1 M) g) (padeOperator (spatialStep 1 M) g) p -
          secondDiffX (spatialStep 1 M) g p) := by
  set h := spatialStep 1 M; set u := padeOperator h g; set w := secondDiffX h g
  have hKu : compactSecondDiff 1 zero_lt_one M (fun q ↦ u q - 1) = w := by
    rw [show (fun q ↦ u q - 1) = u - (fun _ ↦ 1) from rfl, map_sub,
      padeOperator_compactSecondDiff zero_lt_one g]
    have hc : compactSecondDiff 1 zero_lt_one M (fun _ : ZMod M ↦ (1 : ℝ)) = 0 :=
      ((eq_compactSecondDiff_iff zero_lt_one _ _).mpr fun q ↦ by
        simp [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply]).symm
    rw [hc, sub_zero]
  have h1 : advectionPsi h (fun q ↦ u q - 1) (fun q ↦ u q - 1) p +
      centerDiffX h (fun q ↦ u q - 1) p = advectionPsi h u u p := by
    simp only [advectionPsi_apply, centerDiffX_apply]; ring
  have h2 : -(h ^ 2 / 2) * advectionPsi h w (fun q ↦ u q - 1) p -
      (h ^ 2 / 6) * centerDiffX h w p = -(h ^ 2 / 2) * advectionPsi h w u p := by
    simp only [advectionPsi_apply, centerDiffX_apply]; ring
  simp only [step1CexZ, step1CexRhs, hKu, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (1 / 20 : ℝ) * (h1 + h2)

private lemma step1CexZ_sub_one_odd (M : ℕ) [NeZero M] {g : ZMod M → ℝ} (hg : IsOddRefl M g) :
    IsOddRefl M (fun p ↦ step1CexZ M (fun q ↦ padeOperator (spatialStep 1 M) g q - 1) p + 1) := by
  intro p
  change step1CexZ M (fun q ↦ padeOperator (spatialStep 1 M) g q - 1) (1 - p) + 1 =
    -(step1CexZ M (fun q ↦ padeOperator (spatialStep 1 M) g q - 1) p + 1)
  rw [step1CexZ_sub_one_eq M g (1 - p), step1CexZ_sub_one_eq M g p]
  set h := spatialStep 1 M
  have hu := oddRefl_padeOperator h hg p
  have hw := oddRefl_secondDiffX h hg p
  have hψ1 := oddRefl_advectionPsi h (oddRefl_padeOperator h hg) (oddRefl_padeOperator h hg) p
  have hψ2 := oddRefl_advectionPsi h (oddRefl_secondDiffX h hg) (oddRefl_padeOperator h hg) p
  rw [hu, hw, hψ1, hψ2]; ring

/-- Bulk constant `c = 90828 / 1235` for the counterexample preimage `gOdd`. -/
noncomputable def step1CexC : ℝ := 90828 / 1235

/-- Unfolding identity for `step1CexC`. -/
lemma step1CexC_def : step1CexC = 90828 / 1235 := by rfl

private noncomputable def step1CexA : ℝ := 134676 / 1235

/-- Midpoint boundary constant `d = 72036 / 1235` for the counterexample preimage `gOdd`. -/
noncomputable def step1CexD : ℝ := 72036 / 1235

/-- Unfolding identity for `step1CexD`. -/
lemma step1CexD_def : step1CexD = 72036 / 1235 := by rfl

/-- Odd-reflection piecewise-linear Padé preimage `gOdd` on `ZMod (2 * k)`. -/
noncomputable def step1CexGOdd (k : ℕ) (p : ZMod (2 * k)) : ℝ :=
  let j := p.val
  let M : ℝ := ((2 * k : ℕ) : ℝ)
  if j = 0 then -step1CexA * M
  else if j = 1 then step1CexA * M
  else if j < k then step1CexC * M - (20 * (j : ℝ) - 10) / M
  else if j = k then step1CexD * M
  else if j = k + 1 then -step1CexD * M
  else -step1CexC * M + 20 - (20 * (j : ℝ) - 10) / M

/-- Localized symmetric first-difference gauge `ψ₁` supported near `j = k`. -/
noncomputable def step1CexPsi1 (k : ℕ) (p : ZMod (2 * k)) : ℝ :=
  let j := p.val
  let M : ℝ := ((2 * k : ℕ) : ℝ)
  if j = k - 1 ∨ j = k + 3 then -(435 / 247 : ℝ) * M
  else if j = k ∨ j = k + 2 then (98071 / 9880 : ℝ) * M
  else if j = k + 1 then (99383 / 2470 : ℝ) * M
  else 0

/-- Pointwise unfolding formula for `step1CexPsi1`. -/
lemma step1CexPsi1_apply (k : ℕ) (p : ZMod (2 * k)) :
    step1CexPsi1 k p =
      if p.val = k - 1 ∨ p.val = k + 3 then -(435 / 247 : ℝ) * ((2 * k : ℕ) : ℝ)
      else if p.val = k ∨ p.val = k + 2 then (98071 / 9880 : ℝ) * ((2 * k : ℕ) : ℝ)
      else if p.val = k + 1 then (99383 / 2470 : ℝ) * ((2 * k : ℕ) : ℝ)
      else 0 := by rfl

/-- Localized odd-reflection second-difference gauge `ψ₂` supported near `0` and `k`. -/
noncomputable def step1CexPsi2 (k : ℕ) (p : ZMod (2 * k)) : ℝ :=
  let j := p.val
  let M : ℝ := ((2 * k : ℕ) : ℝ)
  if j = 0 then (1105339176 / 7626125 : ℝ) * M
  else if j = 1 then -(1105339176 / 7626125 : ℝ) * M
  else if j = 2 then (88534593 / 15252250 : ℝ) * M
  else if j = k - 1 then (204363 / 90250 : ℝ) * M
  else if j = k then (11327661 / 7626125 : ℝ) * M
  else if j = k + 1 then -(11327661 / 7626125 : ℝ) * M
  else if j = k + 2 then -(204363 / 90250 : ℝ) * M
  else if j = 2 * k - 1 then -(88534593 / 15252250 : ℝ) * M
  else 0

/-- Pointwise unfolding formula for `step1CexPsi2`. -/
lemma step1CexPsi2_apply (k : ℕ) (p : ZMod (2 * k)) :
    step1CexPsi2 k p =
      if p.val = 0 then (1105339176 / 7626125 : ℝ) * ((2 * k : ℕ) : ℝ)
      else if p.val = 1 then -(1105339176 / 7626125 : ℝ) * ((2 * k : ℕ) : ℝ)
      else if p.val = 2 then (88534593 / 15252250 : ℝ) * ((2 * k : ℕ) : ℝ)
      else if p.val = k - 1 then (204363 / 90250 : ℝ) * ((2 * k : ℕ) : ℝ)
      else if p.val = k then (11327661 / 7626125 : ℝ) * ((2 * k : ℕ) : ℝ)
      else if p.val = k + 1 then -(11327661 / 7626125 : ℝ) * ((2 * k : ℕ) : ℝ)
      else if p.val = k + 2 then -(204363 / 90250 : ℝ) * ((2 * k : ℕ) : ℝ)
      else if p.val = 2 * k - 1 then -(88534593 / 15252250 : ℝ) * ((2 * k : ℕ) : ℝ)
      else 0 := by rfl

/-- Residual `z₀ = step1CexZ v - δₓ⁺ ψ₁ - δₓₓ ψ₂` bounded by `O(1)` in the bulk. -/
noncomputable def step1CexZ0 (k : ℕ) [NeZero (2 * k)] (p : ZMod (2 * k)) : ℝ :=
  let h := spatialStep 1 (2 * k)
  let v := fun q ↦ padeOperator h (step1CexGOdd k) q - 1
  step1CexZ (2 * k) v p - forwardDiffX h (step1CexPsi1 k) p -
    secondDiffX h (step1CexPsi2 k) p

/-- Equational unfolding lemma for `step1CexZ0`. -/
lemma step1CexZ0_apply (k : ℕ) [NeZero (2 * k)] (p : ZMod (2 * k)) :
    step1CexZ0 k p =
      step1CexZ (2 * k)
        (fun q ↦ padeOperator (spatialStep 1 (2 * k)) (step1CexGOdd k) q - 1) p -
        forwardDiffX (spatialStep 1 (2 * k)) (step1CexPsi1 k) p -
        secondDiffX (spatialStep 1 (2 * k)) (step1CexPsi2 k) p := by rfl

private lemma zmod_val_eq_of_cast {M : ℕ} {x : ZMod M} {b : ℕ} (hb : b < M)
    (heq : (b : ZMod M) = x) : x.val = b := by
  rw [← heq, ZMod.val_natCast, Nat.mod_eq_of_lt hb]

private lemma zmod_val_one_sub {M : ℕ} (hM : 2 ≤ M) (p : ZMod M) :
    (1 - p).val = if p.val ≤ 1 then 1 - p.val else M + 1 - p.val := by
  have : NeZero M := ⟨by omega⟩
  have hlt := ZMod.val_lt p
  split_ifs with hp
  · apply zmod_val_eq_of_cast (by omega)
    rw [Nat.cast_sub hp, Nat.cast_one, ZMod.natCast_zmod_val]
  · apply zmod_val_eq_of_cast (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one,
      ZMod.natCast_zmod_val]

private lemma zmod_val_two_sub {M : ℕ} (hM : 3 ≤ M) (p : ZMod M) :
    (2 - p).val = if p.val ≤ 2 then 2 - p.val else M + 2 - p.val := by
  have : NeZero M := ⟨by omega⟩
  have hlt := ZMod.val_lt p
  split_ifs with hp
  · apply zmod_val_eq_of_cast (by omega)
    rw [Nat.cast_sub hp, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  · apply zmod_val_eq_of_cast (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_ofNat,
      ZMod.natCast_zmod_val]

private lemma step1CexGOdd_odd {k : ℕ} (hk : 2 ≤ k) :
    IsOddRefl (2 * k) (step1CexGOdd k) := by
  intro p; have : NeZero (2 * k) := ⟨by omega⟩
  have hlt := ZMod.val_lt p
  have hv := zmod_val_one_sub (by omega : 2 ≤ 2 * k) p
  have hM : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [step1CexGOdd]
  rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ (2 ≤ p.val ∧ p.val < k) ∨ p.val = k ∨
      p.val = k + 1 ∨ k + 2 ≤ p.val) with
    h0 | h1 | ⟨h2l, h2r⟩ | hk0 | hk1 | hk2
  · rw [hv, h0]; simp
  · rw [hv, h1]; simp
  · have hv' : (1 - p).val = 2 * k + 1 - p.val := by
      rw [hv]; simp only [show ¬ (p.val ≤ 1) by omega, ↓reduceIte]
    rw [hv']
    simp only [show 2 * k + 1 - p.val ≠ 0 by omega, show 2 * k + 1 - p.val ≠ 1 by omega,
      show ¬ (2 * k + 1 - p.val < k) by omega, show 2 * k + 1 - p.val ≠ k by omega,
      show 2 * k + 1 - p.val ≠ k + 1 by omega, show p.val ≠ 0 by omega, show p.val ≠ 1 by omega,
      h2r, ↓reduceIte]
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  · have hv' : (1 - p).val = k + 1 := by
      rw [hv, hk0]; simp only [show ¬ (k ≤ 1) by omega, ↓reduceIte]; omega
    rw [hv', hk0]
    simp only [show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega, show ¬ (k + 1 < k) by omega,
      show k + 1 ≠ k by omega, show k ≠ 0 by omega, show k ≠ 1 by omega, lt_irrefl k, ↓reduceIte]
    ring
  · have hv' : (1 - p).val = k := by
      rw [hv, hk1]; simp only [show ¬ (k + 1 ≤ 1) by omega, ↓reduceIte]; omega
    rw [hv', hk1]
    simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, lt_irrefl k,
      show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega, show ¬ (k + 1 < k) by omega,
      show k + 1 ≠ k by omega, ↓reduceIte]
    ring
  · have hv' : (1 - p).val = 2 * k + 1 - p.val := by
      rw [hv]; simp only [show ¬ (p.val ≤ 1) by omega, ↓reduceIte]
    rw [hv']
    simp only [show 2 * k + 1 - p.val ≠ 0 by omega, show 2 * k + 1 - p.val ≠ 1 by omega,
      show 2 * k + 1 - p.val < k by omega, show p.val ≠ 0 by omega, show p.val ≠ 1 by omega,
      show ¬ (p.val < k) by omega, show p.val ≠ k by omega, show p.val ≠ k + 1 by omega, ↓reduceIte]
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring

private lemma step1CexPsi1_symm {k : ℕ} (hk : 8 ≤ k) (p : ZMod (2 * k)) :
    step1CexPsi1 k (2 - p) = step1CexPsi1 k p := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hlt := ZMod.val_lt p
  have hv := zmod_val_two_sub (by omega : 3 ≤ 2 * k) p
  dsimp only [step1CexPsi1]
  by_cases hp : p.val ≤ 2
  · have hv' : (2 - p).val = 2 - p.val := by rw [hv]; simp [hp]
    rw [hv']
    simp only [show ¬ (2 - p.val = k - 1 ∨ 2 - p.val = k + 3) by omega,
      show ¬ (2 - p.val = k ∨ 2 - p.val = k + 2) by omega, show 2 - p.val ≠ k + 1 by omega,
      show ¬ (p.val = k - 1 ∨ p.val = k + 3) by omega,
      show ¬ (p.val = k ∨ p.val = k + 2) by omega, show p.val ≠ k + 1 by omega, ↓reduceIte]
  · have hv' : (2 - p).val = 2 * k + 2 - p.val := by rw [hv]; simp [hp]
    rw [hv']
    by_cases h1 : p.val = k - 1 ∨ p.val = k + 3
    · have h2 : 2 * k + 2 - p.val = k - 1 ∨ 2 * k + 2 - p.val = k + 3 := by omega
      simp [h1, h2]
    · have hn2 : ¬ (2 * k + 2 - p.val = k - 1 ∨ 2 * k + 2 - p.val = k + 3) := by omega
      simp only [h1, hn2, ↓reduceIte]
      by_cases h3 : p.val = k ∨ p.val = k + 2
      · have h4 : 2 * k + 2 - p.val = k ∨ 2 * k + 2 - p.val = k + 2 := by omega
        simp [h3, h4]
      · have hn4 : ¬ (2 * k + 2 - p.val = k ∨ 2 * k + 2 - p.val = k + 2) := by omega
        simp only [h3, hn4, ↓reduceIte]
        by_cases h5 : p.val = k + 1
        · have h6 : 2 * k + 2 - p.val = k + 1 := by omega
          rw [h5] at h6 ⊢; rw [h6]
        · have hn6 : 2 * k + 2 - p.val ≠ k + 1 := by omega
          simp [h5, hn6]

private lemma step1CexPsi2_odd {k : ℕ} (hk : 8 ≤ k) :
    IsOddRefl (2 * k) (step1CexPsi2 k) := by
  intro p; have : NeZero (2 * k) := ⟨by omega⟩
  have hlt := ZMod.val_lt p
  have hv := zmod_val_one_sub (by omega : 2 ≤ 2 * k) p
  dsimp only [step1CexPsi2]
  rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = k - 1 ∨ p.val = k ∨
      p.val = k + 1 ∨ p.val = k + 2 ∨ p.val = 2 * k - 1 ∨
      (p.val ≠ 0 ∧ p.val ≠ 1 ∧ p.val ≠ 2 ∧ p.val ≠ k - 1 ∧ p.val ≠ k ∧
       p.val ≠ k + 1 ∧ p.val ≠ k + 2 ∧ p.val ≠ 2 * k - 1)) with
    h | h | h | h | h | h | h | h | h
  · rw [hv, h]; simp
  · rw [hv, h]; simp
  · have hv' : (1 - p).val = 2 * k - 1 := by
      rw [hv, h]; simp only [show ¬ ((2 : ℕ) ≤ 1) by omega, ↓reduceIte]; omega
    rw [hv', h]
    simp only [show 2 * k - 1 ≠ 0 by omega, show 2 * k - 1 ≠ 1 by omega,
      show 2 * k - 1 ≠ 2 by omega, show 2 * k - 1 ≠ k - 1 by omega,
      show 2 * k - 1 ≠ k by omega, show 2 * k - 1 ≠ k + 1 by omega,
      show 2 * k - 1 ≠ k + 2 by omega, ↓reduceIte]; norm_num
  · have hv' : (1 - p).val = k + 2 := by
      rw [hv, h]; simp only [show ¬ (k - 1 ≤ 1) by omega, ↓reduceIte]; omega
    rw [hv', h]
    simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, show k + 2 ≠ 2 by omega,
      show k + 2 ≠ k - 1 by omega, show k + 2 ≠ k by omega, show k + 2 ≠ k + 1 by omega,
      show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega, ↓reduceIte]; ring
  · have hv' : (1 - p).val = k + 1 := by
      rw [hv, h]; simp only [show ¬ (k ≤ 1) by omega, ↓reduceIte]; omega
    rw [hv', h]
    simp only [show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega, show k + 1 ≠ 2 by omega,
      show k + 1 ≠ k - 1 by omega, show k + 1 ≠ k by omega, show k ≠ 0 by omega,
      show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ k - 1 by omega, ↓reduceIte]; ring
  · have hv' : (1 - p).val = k := by
      rw [hv, h]; simp only [show ¬ (k + 1 ≤ 1) by omega, ↓reduceIte]; omega
    rw [hv', h]
    simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
      show k ≠ k - 1 by omega, show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega,
      show k + 1 ≠ 2 by omega, show k + 1 ≠ k - 1 by omega, show k + 1 ≠ k by omega, ↓reduceIte]
    ring
  · have hv' : (1 - p).val = k - 1 := by
      rw [hv, h]; simp only [show ¬ (k + 2 ≤ 1) by omega, ↓reduceIte]; omega
    rw [hv', h]
    simp only [show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega,
      show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, show k + 2 ≠ 2 by omega,
      show k + 2 ≠ k - 1 by omega, show k + 2 ≠ k by omega, show k + 2 ≠ k + 1 by omega, ↓reduceIte]
    ring
  · have hv' : (1 - p).val = 2 := by
      rw [hv, h]; simp only [show ¬ (2 * k - 1 ≤ 1) by omega, ↓reduceIte]; omega
    rw [hv', h]
    simp only [show 2 * k - 1 ≠ 0 by omega, show 2 * k - 1 ≠ 1 by omega,
      show 2 * k - 1 ≠ 2 by omega, show 2 * k - 1 ≠ k - 1 by omega,
      show 2 * k - 1 ≠ k by omega, show 2 * k - 1 ≠ k + 1 by omega,
      show 2 * k - 1 ≠ k + 2 by omega, ↓reduceIte]; norm_num
  · have hv' : (1 - p).val = 2 * k + 1 - p.val := by
      rw [hv]; simp only [show ¬ (p.val ≤ 1) by omega, ↓reduceIte]
    rw [hv']
    simp [show 2 * k + 1 - p.val ≠ 0 by omega, show 2 * k + 1 - p.val ≠ 1 by omega,
      show 2 * k + 1 - p.val ≠ 2 by omega, show 2 * k + 1 - p.val ≠ k - 1 by omega,
      show 2 * k + 1 - p.val ≠ k by omega, show 2 * k + 1 - p.val ≠ k + 1 by omega,
      show 2 * k + 1 - p.val ≠ k + 2 by omega, show 2 * k + 1 - p.val ≠ 2 * k - 1 by omega,
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2]

/-- Antisymmetric reflection relation `z₀(1 - p) = -2 - z₀(p)`. -/
lemma step1CexZ0_odd {k : ℕ} [NeZero (2 * k)] (hk : 8 ≤ k) (p : ZMod (2 * k)) :
    step1CexZ0 k (1 - p) = -2 - step1CexZ0 k p := by
  have hz := step1CexZ_sub_one_odd (2 * k) (step1CexGOdd_odd (by omega : 2 ≤ k)) p
  have h1 := oddRefl_forwardDiffX_of_symm (h := spatialStep 1 (2 * k)) (step1CexPsi1_symm hk) p
  have h2 := oddRefl_secondDiffX (spatialStep 1 (2 * k)) (step1CexPsi2_odd hk) p
  simp only [step1CexZ0] at hz ⊢
  linarith

/-- Local five-point stencil expression for `step1CexZ0`. -/
noncomputable def stencilZ0
    (h gm2 gm1 g0 gp1 gp2 a0 a1 bm b0 bp : ℝ) : ℝ :=
  let u_m1 := gm2 / 12 + (5 / 6 : ℝ) * gm1 + g0 / 12;
  let u_0 := gm1 / 12 + (5 / 6 : ℝ) * g0 + gp1 / 12;
  let u_p1 := g0 / 12 + (5 / 6 : ℝ) * gp1 + gp2 / 12;
  let w_m1 := (gm2 - 2 * gm1 + g0) / h ^ 2;
  let w_0 := (gm1 - 2 * g0 + gp1) / h ^ 2;
  let w_p1 := (g0 - 2 * gp1 + gp2) / h ^ 2;
  let adv_uu := (u_0 * (u_p1 - u_m1) + (u_p1 ^ 2 - u_m1 ^ 2)) / (6 * h);
  let adv_wu := (w_0 * (u_p1 - u_m1) + (w_p1 * u_p1 - w_m1 * u_m1)) / (6 * h);
  (-1 : ℝ) + u_0 - w_0 + (1 / 20 : ℝ) * (adv_uu - (h ^ 2 / 2) * adv_wu - w_0) -
    (a1 - a0) / h - (bm - 2 * b0 + bp) / h ^ 2

/-- Unfolding identity for `stencilZ0`. -/
lemma stencilZ0_apply (h gm2 gm1 g0 gp1 gp2 a0 a1 bm b0 bp : ℝ) :
    stencilZ0 h gm2 gm1 g0 gp1 gp2 a0 a1 bm b0 bp =
      let u_m1 := gm2 / 12 + (5 / 6 : ℝ) * gm1 + g0 / 12;
      let u_0 := gm1 / 12 + (5 / 6 : ℝ) * g0 + gp1 / 12;
      let u_p1 := g0 / 12 + (5 / 6 : ℝ) * gp1 + gp2 / 12;
      let w_m1 := (gm2 - 2 * gm1 + g0) / h ^ 2;
      let w_0 := (gm1 - 2 * g0 + gp1) / h ^ 2;
      let w_p1 := (g0 - 2 * gp1 + gp2) / h ^ 2;
      let adv_uu := (u_0 * (u_p1 - u_m1) + (u_p1 ^ 2 - u_m1 ^ 2)) / (6 * h);
      let adv_wu := (w_0 * (u_p1 - u_m1) + (w_p1 * u_p1 - w_m1 * u_m1)) / (6 * h);
      (-1 : ℝ) + u_0 - w_0 + (1 / 20 : ℝ) * (adv_uu - (h ^ 2 / 2) * adv_wu - w_0) -
        (a1 - a0) / h - (bm - 2 * b0 + bp) / h ^ 2 := by rfl

/-- Expresses `step1CexZ0 k p` via `stencilZ0`. -/
lemma step1CexZ0_eq_stencilZ0 (k : ℕ) [NeZero (2 * k)] (p : ZMod (2 * k)) :
    let h := spatialStep 1 (2 * k)
    let g := step1CexGOdd k
    let ψ₁ := step1CexPsi1 k
    let ψ₂ := step1CexPsi2 k
    step1CexZ0 k p =
      stencilZ0 h (g (p - 2)) (g (p - 1)) (g p) (g (p + 1)) (g (p + 2))
        (ψ₁ p) (ψ₁ (p + 1)) (ψ₂ (p - 1)) (ψ₂ p) (ψ₂ (p + 1)) := by
  intro h g ψ₁ ψ₂
  dsimp only [h, g, ψ₁, ψ₂]
  have hh_ne : spatialStep 1 (2 * k) ≠ 0 := (spatialStep_pos zero_lt_one (2 * k)).ne'
  have hz := step1CexZ_sub_one_eq (2 * k) (step1CexGOdd k) p
  have hz' := eq_sub_iff_add_eq.mpr hz
  have hpade : ∀ q : ZMod (2 * k),
      padeOperator (spatialStep 1 (2 * k)) (step1CexGOdd k) q =
        step1CexGOdd k (q - 1) / 12 + (5 / 6 : ℝ) * step1CexGOdd k q +
          step1CexGOdd k (q + 1) / 12 := fun q ↦ by
    simp only [padeOperator_apply, secondDiffX_eq_threePoint]; field_simp; ring
  have h1m1 : p - 1 + 1 = p := sub_add_cancel p 1
  have h1m2 : p - 1 - 1 = p - 2 := by ring
  have h1p1 : p + 1 - 1 = p := add_sub_cancel_right p 1
  have h1p2 : p + 1 + 1 = p + 2 := by ring
  rw [step1CexZ0_apply, hz']
  simp only [stencilZ0, advectionPsi_apply, centerDiffX_apply, forwardDiffX_apply,
    secondDiffX_eq_threePoint, hpade, h1m1, h1m2, h1p1, h1p2]
  field_simp; ring

/-- Evaluation of `step1CexGOdd` in the interior range `2 ≤ p.val < k`. -/
lemma step1CexGOdd_eval_val {k : ℕ} (p : ZMod (2 * k))
    (hp1 : 2 ≤ p.val) (hp2 : p.val < k) :
    step1CexGOdd k p =
      step1CexC * ((2 * k : ℕ) : ℝ) - (20 * (p.val : ℝ) - 10) / ((2 * k : ℕ) : ℝ) := by
  dsimp only [step1CexGOdd]
  simp only [show p.val ≠ 0 by omega, show p.val ≠ 1 by omega, hp2, ↓reduceIte]

/-- Evaluation of `step1CexGOdd` at an interior natural index `2 ≤ m < k`. -/
lemma step1CexGOdd_eval_nat {k : ℕ} (hk : 8 ≤ k) (m : ℕ) (hm1 : 2 ≤ m) (hm2 : m < k) :
    step1CexGOdd k (m : ZMod (2 * k)) =
      step1CexC * ((2 * k : ℕ) : ℝ) - (20 * (m : ℝ) - 10) / ((2 * k : ℕ) : ℝ) := by
  have hv : ((m : ZMod (2 * k))).val = m := zmod_val_eq_of_cast (by omega) rfl
  rw [step1CexGOdd_eval_val _ (by omega) (by omega), hv]

private lemma step1CexGOdd_eval_zero (k : ℕ) :
    step1CexGOdd k 0 = -step1CexA * ((2 * k : ℕ) : ℝ) := by
  simp [step1CexGOdd]

private lemma step1CexGOdd_eval_one {k : ℕ} (hk : 8 ≤ k) :
    step1CexGOdd k 1 = step1CexA * ((2 * k : ℕ) : ℝ) := by
  have hv : (1 : ZMod (2 * k)).val = 1 := zmod_val_eq_of_cast (by omega) (by push_cast; rfl)
  dsimp only [step1CexGOdd]; rw [hv]; simp

/-- Evaluation of `step1CexGOdd` at the midpoint index `k`. -/
lemma step1CexGOdd_eval_k {k : ℕ} (hk : 8 ≤ k) :
    step1CexGOdd k (k : ZMod (2 * k)) = step1CexD * ((2 * k : ℕ) : ℝ) := by
  have hv : ((k : ZMod (2 * k))).val = k := zmod_val_eq_of_cast (by omega) rfl
  dsimp only [step1CexGOdd]; rw [hv]
  simp [show k ≠ 0 by omega, show k ≠ 1 by omega]

private lemma step1CexGOdd_neg_nat {k : ℕ} (hk : 8 ≤ k) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m + 1 < k) :
    step1CexGOdd k (-(m : ZMod (2 * k))) =
      -step1CexC * ((2 * k : ℕ) : ℝ) + (20 * ((m + 1 : ℕ) : ℝ) - 10) / ((2 * k : ℕ) : ℝ) := by
  rw [show -(m : ZMod (2 * k)) = 1 - ((m + 1 : ℕ) : ZMod (2 * k)) by push_cast; ring,
    step1CexGOdd_odd (by omega), step1CexGOdd_eval_nat hk (m + 1) (by omega) hm2]
  ring

/-- Evaluation of `step1CexGOdd` at `k + 1`. -/
lemma step1CexGOdd_k_add_one {k : ℕ} (hk : 8 ≤ k) :
    step1CexGOdd k ((k : ZMod (2 * k)) + 1) = -step1CexD * ((2 * k : ℕ) : ℝ) := by
  have h1 : (k : ZMod (2 * k)) + 1 = 1 - (k : ZMod (2 * k)) := by
    have hz : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self (2 * k)
    push_cast at hz; linear_combination hz
  rw [h1, step1CexGOdd_odd (by omega), step1CexGOdd_eval_k hk]; ring

/-- Evaluation of `step1CexGOdd` at `k + 2`. -/
lemma step1CexGOdd_k_add_two {k : ℕ} (hk : 8 ≤ k) :
    step1CexGOdd k ((k : ZMod (2 * k)) + 2) =
      -step1CexC * ((2 * k : ℕ) : ℝ) + (20 * ((k - 1 : ℕ) : ℝ) - 10) / ((2 * k : ℕ) : ℝ) := by
  have h1 : (k : ZMod (2 * k)) + 2 = 1 - ((k - 1 : ℕ) : ZMod (2 * k)) := by
    have hz : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self (2 * k)
    rw [Nat.cast_sub (by omega), Nat.cast_one]; push_cast at hz; linear_combination hz
  rw [h1, step1CexGOdd_odd (by omega), step1CexGOdd_eval_nat hk (k - 1) (by omega) (by omega)]
  ring

/-- Vanishing criterion for `step1CexPsi1` away from `{k - 1, ..., k + 3}`. -/
lemma step1CexPsi1_zero_of {k : ℕ} {p : ZMod (2 * k)}
    (h1 : p.val ≠ k - 1) (h2 : p.val ≠ k) (h3 : p.val ≠ k + 1)
    (h4 : p.val ≠ k + 2) (h5 : p.val ≠ k + 3) :
    step1CexPsi1 k p = 0 := by
  dsimp only [step1CexPsi1]; simp [h1, h2, h3, h4, h5]

/-- Vanishing criterion for `step1CexPsi2` away from its 8-point support. -/
lemma step1CexPsi2_zero_of {k : ℕ} {p : ZMod (2 * k)}
    (h1 : p.val ≠ 0) (h2 : p.val ≠ 1) (h3 : p.val ≠ 2) (h4 : p.val ≠ k - 1)
    (h5 : p.val ≠ k) (h6 : p.val ≠ k + 1) (h7 : p.val ≠ k + 2) (h8 : p.val ≠ 2 * k - 1) :
    step1CexPsi2 k p = 0 := by
  dsimp only [step1CexPsi2]; simp [h1, h2, h3, h4, h5, h6, h7, h8]

/-- Exact bulk identity `step1CexZ0 k p = -1` for `4 ≤ p.val ≤ k - 3`. -/
lemma step1CexZ0_bulk {k : ℕ} [NeZero (2 * k)] (hk : 8 ≤ k) {p : ZMod (2 * k)}
    (hp1 : 4 ≤ p.val) (hp2 : p.val ≤ k - 3) :
    step1CexZ0 k p = -1 := by
  have hM : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh : spatialStep 1 (2 * k) = 1 / ((2 * k : ℕ) : ℝ) := spatialStep_apply 1 (2 * k)
  have hvm2 : (p - 2).val = p.val - 2 := zmod_val_eq_of_cast (by omega) (by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat, ZMod.natCast_zmod_val])
  have hvm1 : (p - 1).val = p.val - 1 := zmod_val_eq_of_cast (by omega) (by
    rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_zmod_val])
  have hvp1 : (p + 1).val = p.val + 1 := zmod_val_eq_of_cast (by omega) (by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val])
  have hvp2 : (p + 2).val = p.val + 2 := zmod_val_eq_of_cast (by omega) (by
    rw [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_zmod_val])
  have hψ1_0 : step1CexPsi1 k p = 0 :=
    step1CexPsi1_zero_of (by omega) (by omega) (by omega) (by omega) (by omega)
  have hψ1_1 : step1CexPsi1 k (p + 1) = 0 :=
    step1CexPsi1_zero_of (by omega) (by omega) (by omega) (by omega) (by omega)
  have hψ2_m : step1CexPsi2 k (p - 1) = 0 :=
    step1CexPsi2_zero_of (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hψ2_0 : step1CexPsi2 k p = 0 :=
    step1CexPsi2_zero_of (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hψ2_p : step1CexPsi2 k (p + 1) = 0 :=
    step1CexPsi2_zero_of (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  rw [step1CexZ0_eq_stencilZ0, hh, hψ1_0, hψ1_1, hψ2_m, hψ2_0, hψ2_p,
    step1CexGOdd_eval_val (p - 2) (by rw [hvm2]; omega) (by rw [hvm2]; omega),
    step1CexGOdd_eval_val (p - 1) (by rw [hvm1]; omega) (by rw [hvm1]; omega),
    step1CexGOdd_eval_val p (by omega) (by omega),
    step1CexGOdd_eval_val (p + 1) (by rw [hvp1]; omega) (by rw [hvp1]; omega),
    step1CexGOdd_eval_val (p + 2) (by rw [hvp2]; omega) (by rw [hvp2]; omega),
    hvm2, hvm1, hvp1, hvp2, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  dsimp only [stencilZ0]
  field_simp; ring

/-- Exact reflected bulk identity `step1CexZ0 k p = -1` for `k + 4 ≤ p.val ≤ 2 * k - 3`. -/
lemma step1CexZ0_reflected_bulk {k : ℕ} [NeZero (2 * k)] (hk : 8 ≤ k) {p : ZMod (2 * k)}
    (hp1 : k + 4 ≤ p.val) (hp2 : p.val ≤ 2 * k - 3) :
    step1CexZ0 k p = -1 := by
  have hv := zmod_val_one_sub (by omega : 2 ≤ 2 * k) p
  have hv' : (1 - p).val = 2 * k + 1 - p.val := by
    rw [hv]; simp only [show ¬ (p.val ≤ 1) by omega, ↓reduceIte]
  have hb := step1CexZ0_bulk hk (p := 1 - p) (by omega) (by omega)
  have hodd := step1CexZ0_odd hk (1 - p)
  rw [sub_sub_cancel] at hodd
  linarith

private lemma zmod_neg_val {k : ℕ} (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m < 2 * k) :
    (-(m : ZMod (2 * k))).val = 2 * k - m := by
  apply zmod_val_eq_of_cast (by omega)
  rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]

private lemma step1CexPsi2_neg_one {k : ℕ} (hk : 8 ≤ k) :
    step1CexPsi2 k (-((1 : ℕ) : ZMod (2 * k))) =
      -(88534593 / 15252250 : ℝ) * ((2 * k : ℕ) : ℝ) := by
  have hm1 : (-((1 : ℕ) : ZMod (2 * k))).val = 2 * k - 1 := zmod_neg_val 1 (by omega) (by omega)
  dsimp only [step1CexPsi2]; rw [hm1]
  simp [show 2 * k - 1 ≠ 0 by omega, show 2 * k - 1 ≠ 1 by omega,
    show 2 * k - 1 ≠ 2 by omega, show 2 * k - 1 ≠ k - 1 by omega,
    show 2 * k - 1 ≠ k by omega, show 2 * k - 1 ≠ k + 1 by omega,
    show 2 * k - 1 ≠ k + 2 by omega]

private lemma exists_nonneg_two_mul_sub_1000 {k : ℕ} (hk : 500 ≤ k) :
    ∃ t : ℝ, 0 ≤ t ∧ ((2 * k : ℕ) : ℝ) = t + 1000 :=
  ⟨((2 * k : ℕ) : ℝ) - 1000,
    sub_nonneg.mpr (by exact_mod_cast (by omega : 1000 ≤ 2 * k)), by ring⟩

/-- Left-patch residual bound `|z₀(-2)| ≤ M`. -/
lemma step1CexZ0_patch_m2 {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k) :
    |step1CexZ0 k (-2 : ZMod (2 * k))| ≤ 1 * ((2 * k : ℕ) : ℝ) := by
  have hh : spatialStep 1 (2 * k) = 1 / ((2 * k : ℕ) : ℝ) := spatialStep_apply 1 (2 * k)
  have hM_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := hM_pos.ne'
  rw [step1CexZ0_eq_stencilZ0, hh]
  rw [show (-2 : ZMod (2 * k)) - 2 = -((4 : ℕ) : ZMod (2 * k)) by push_cast; ring,
    show (-2 : ZMod (2 * k)) - 1 = -((3 : ℕ) : ZMod (2 * k)) by push_cast; ring,
    show (-2 : ZMod (2 * k)) = -((2 : ℕ) : ZMod (2 * k)) by push_cast; ring,
    show -((2 : ℕ) : ZMod (2 * k)) + 1 = -((1 : ℕ) : ZMod (2 * k)) by push_cast; ring,
    show -((2 : ℕ) : ZMod (2 * k)) + 2 = (0 : ZMod (2 * k)) by push_cast; ring]
  rw [step1CexGOdd_neg_nat (by omega) 4 (by omega) (by omega),
    step1CexGOdd_neg_nat (by omega) 3 (by omega) (by omega),
    step1CexGOdd_neg_nat (by omega) 2 (by omega) (by omega),
    step1CexGOdd_neg_nat (by omega) 1 (by omega) (by omega),
    step1CexGOdd_eval_zero k]
  have hm2 : (-((2 : ℕ) : ZMod (2 * k))).val = 2 * k - 2 := zmod_neg_val 2 (by omega) (by omega)
  have hm1 : (-((1 : ℕ) : ZMod (2 * k))).val = 2 * k - 1 := zmod_neg_val 1 (by omega) (by omega)
  have hm3 : (-((3 : ℕ) : ZMod (2 * k))).val = 2 * k - 3 := zmod_neg_val 3 (by omega) (by omega)
  have hψ1_m2 : step1CexPsi1 k (-((2 : ℕ) : ZMod (2 * k))) = 0 :=
    step1CexPsi1_zero_of (by omega) (by omega) (by omega) (by omega) (by omega)
  have hψ1_m1 : step1CexPsi1 k (-((1 : ℕ) : ZMod (2 * k))) = 0 :=
    step1CexPsi1_zero_of (by omega) (by omega) (by omega) (by omega) (by omega)
  have hψ2_m3 : step1CexPsi2 k (-((3 : ℕ) : ZMod (2 * k))) = 0 :=
    step1CexPsi2_zero_of (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hψ2_m2 : step1CexPsi2 k (-((2 : ℕ) : ZMod (2 * k))) = 0 :=
    step1CexPsi2_zero_of (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  rw [hψ1_m2, hψ1_m1, hψ2_m3, hψ2_m2, step1CexPsi2_neg_one (by omega)]
  simp only [Nat.reduceAdd, Nat.cast_ofNat]
  dsimp only [stencilZ0, step1CexC, step1CexA]
  obtain ⟨t, ht, hm⟩ := exists_nonneg_two_mul_sub_1000 hk
  rw [abs_le]
  constructor <;> · rw [← sub_nonneg]; field_simp [hM_ne]; rw [hm]; ring_nf; positivity

/-- Left-patch residual bound `|z₀(-1)| ≤ 20 M`. -/
lemma step1CexZ0_patch_m1 {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k) :
    |step1CexZ0 k (-1 : ZMod (2 * k))| ≤ 20 * ((2 * k : ℕ) : ℝ) := by
  have hh : spatialStep 1 (2 * k) = 1 / ((2 * k : ℕ) : ℝ) := spatialStep_apply 1 (2 * k)
  have hM_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := hM_pos.ne'
  rw [step1CexZ0_eq_stencilZ0, hh]
  rw [show (-1 : ZMod (2 * k)) - 2 = -((3 : ℕ) : ZMod (2 * k)) by push_cast; ring,
    show (-1 : ZMod (2 * k)) - 1 = -((2 : ℕ) : ZMod (2 * k)) by push_cast; ring,
    show (-1 : ZMod (2 * k)) = -((1 : ℕ) : ZMod (2 * k)) by push_cast; ring,
    show -((1 : ℕ) : ZMod (2 * k)) + 1 = (0 : ZMod (2 * k)) by push_cast; ring,
    show -((1 : ℕ) : ZMod (2 * k)) + 2 = (1 : ZMod (2 * k)) by push_cast; ring]
  rw [step1CexGOdd_neg_nat (by omega) 3 (by omega) (by omega),
    step1CexGOdd_neg_nat (by omega) 2 (by omega) (by omega),
    step1CexGOdd_neg_nat (by omega) 1 (by omega) (by omega),
    step1CexGOdd_eval_zero k, step1CexGOdd_eval_one (by omega)]
  have hm2 : (-((2 : ℕ) : ZMod (2 * k))).val = 2 * k - 2 := zmod_neg_val 2 (by omega) (by omega)
  have hm1 : (-((1 : ℕ) : ZMod (2 * k))).val = 2 * k - 1 := zmod_neg_val 1 (by omega) (by omega)
  have hψ1_m1 : step1CexPsi1 k (-((1 : ℕ) : ZMod (2 * k))) = 0 :=
    step1CexPsi1_zero_of (by omega) (by omega) (by omega) (by omega) (by omega)
  have hψ1_0 : step1CexPsi1 k 0 = 0 := by
    dsimp only [step1CexPsi1]; simp [show 0 ≠ k - 1 by omega, show 0 ≠ k by omega]
  have hψ2_m2 : step1CexPsi2 k (-((2 : ℕ) : ZMod (2 * k))) = 0 :=
    step1CexPsi2_zero_of (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hψ2_0 : step1CexPsi2 k 0 = (1105339176 / 7626125 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    simp [step1CexPsi2]
  rw [hψ1_m1, hψ1_0, hψ2_m2, step1CexPsi2_neg_one (by omega), hψ2_0]
  simp only [Nat.reduceAdd, Nat.cast_ofNat]
  dsimp only [stencilZ0, step1CexC, step1CexA]
  obtain ⟨t, ht, hm⟩ := exists_nonneg_two_mul_sub_1000 hk
  rw [abs_le]
  constructor <;> · rw [← sub_nonneg]; field_simp [hM_ne]; rw [hm]; ring_nf; positivity

/-- Left-patch residual bound `|z₀(0)| ≤ 40 M`. -/
lemma step1CexZ0_patch_0 {k : ℕ} [NeZero (2 * k)] (hk : 500 ≤ k) :
    |step1CexZ0 k (0 : ZMod (2 * k))| ≤ 40 * ((2 * k : ℕ) : ℝ) := by
  have hh : spatialStep 1 (2 * k) = 1 / ((2 * k : ℕ) : ℝ) := spatialStep_apply 1 (2 * k)
  have hM_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := hM_pos.ne'
  rw [step1CexZ0_eq_stencilZ0, hh]
  rw [show (0 : ZMod (2 * k)) - 2 = -((2 : ℕ) : ZMod (2 * k)) by push_cast; ring,
    show (0 : ZMod (2 * k)) - 1 = -((1 : ℕ) : ZMod (2 * k)) by push_cast; ring,
    show (0 : ZMod (2 * k)) + 1 = (1 : ZMod (2 * k)) by ring,
    show (0 : ZMod (2 * k)) + 2 = ((2 : ℕ) : ZMod (2 * k)) by push_cast; ring]
  rw [step1CexGOdd_neg_nat (by omega) 2 (by omega) (by omega),
    step1CexGOdd_neg_nat (by omega) 1 (by omega) (by omega),
    step1CexGOdd_eval_zero k, step1CexGOdd_eval_one (by omega),
    step1CexGOdd_eval_nat (by omega) 2 (by omega) (by omega)]
  have h1 : (1 : ZMod (2 * k)).val = 1 := zmod_val_eq_of_cast (by omega) (by push_cast; rfl)
  have hψ1_0 : step1CexPsi1 k 0 = 0 := by
    dsimp only [step1CexPsi1]; simp [show 0 ≠ k - 1 by omega, show 0 ≠ k by omega]
  have hψ1_1 : step1CexPsi1 k 1 = 0 :=
    step1CexPsi1_zero_of (by omega) (by omega) (by omega) (by omega) (by omega)
  have hψ2_0 : step1CexPsi2 k 0 = (1105339176 / 7626125 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    simp [step1CexPsi2]
  have hψ2_1 : step1CexPsi2 k 1 = -(1105339176 / 7626125 : ℝ) * ((2 * k : ℕ) : ℝ) := by
    dsimp only [step1CexPsi2]; rw [h1]; simp
  rw [hψ1_0, hψ1_1, step1CexPsi2_neg_one (by omega), hψ2_0, hψ2_1]
  simp only [Nat.reduceAdd, Nat.cast_ofNat]
  dsimp only [stencilZ0, step1CexC, step1CexA]
  obtain ⟨t, ht, hm⟩ := exists_nonneg_two_mul_sub_1000 hk
  rw [abs_le]
  constructor <;> · rw [← sub_nonneg]; field_simp [hM_ne]; rw [hm]; ring_nf; positivity

end Papers.arxiv_2601_00193
