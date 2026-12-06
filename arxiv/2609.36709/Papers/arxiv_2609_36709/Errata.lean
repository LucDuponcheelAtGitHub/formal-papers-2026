module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.CauchyLegendreBounds

import Mathlib.Analysis.Normed.Module.Completion

/-!
# Source Discrepancy Counterexamples and Repaired Witnesses (`arXiv:2609.36709v2`)

Provides a self-contained Lean 4 counterexample on genuine canonical carriers satisfying all
standing and local paper hypotheses (including `ExtrapCondMonotone`, `UnitHoloBall b ε ℝ`, and
`IsAdmissibleRho b ε ρ`) refuting the intermediate Legendre coefficient bound `Eq. Leg-coeffics-bd`
(`arXiv_supplement_renamed.tex:408`), together with verification
that the repaired bound (`norm_legCoeff_le_of_mem_UnitHoloBall`) holds on the same witness.

## Main declarations

- `counterexample_legCoeff_bound`: explicit `UnitHoloBall` witness where
  `‖legCoeff f n‖ = 1 / (17 * √3) > 2 / 225`, refuting `Eq. Leg-coeffics-bd`.
- `repaired_legCoeff_bound_on_witness`: verifies `norm_legCoeff_le_of_mem_UnitHoloBall` on the
  same witness (`1 / (17 * √3) ≤ 2 / 15`).

## Source correspondence

Corresponds to `arXiv_supplement_renamed.tex` (`§A.2`, Eq.
`Leg-coeffics-bd` at line 408) in `arXiv:2609.36709v2`.
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

@[expose] public section

private lemma joukowsky_norm_le_semiMajor {r : ℝ} (hr : 1 < r) {z : ℂ}
    (hz1 : r⁻¹ < ‖z‖) (hz2 : ‖z‖ < r) :
    ‖Complex.joukowsky z‖ ≤ (r + r⁻¹) / 2 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hz0 : 0 < ‖z‖ := (inv_pos.mpr hr0).trans hz1
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz0.ne'
  rw [Complex.joukowsky_def, norm_div, Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have htri : ‖z + z⁻¹‖ ≤ ‖z‖ + ‖z‖⁻¹ := by
    simpa only [norm_inv] using norm_add_le z z⁻¹
  have h1 : 1 < ‖z‖ * r := by
    calc (1 : ℝ) = r⁻¹ * r := (inv_mul_cancel₀ hr0.ne').symm
      _ < ‖z‖ * r := mul_lt_mul_of_pos_right hz1 hr0
  have hdiff : (r + r⁻¹) - (‖z‖ + ‖z‖⁻¹) = (r - ‖z‖) * (1 - 1 / (‖z‖ * r)) := by
    field_simp [hr0.ne', hz0.ne']
    ring
  have hdiff_nn : 0 ≤ (r - ‖z‖) * (1 - 1 / (‖z‖ * r)) := by
    refine mul_nonneg (sub_nonneg.mpr hz2.le) ?_
    rw [sub_nonneg, div_le_one (mul_pos hz0 hr0)]
    exact h1.le
  linarith

private lemma norm_le_semiMajor_of_mem_bernsteinSlice {ρ : ℝ} (hρ : 1 ≤ ρ) {w : ℂ}
    (hw : w ∈ bernsteinSlice ρ) : ‖w‖ ≤ (ρ + ρ⁻¹) / 2 := by
  rw [bernsteinSlice_def] at hw
  split_ifs at hw with hρ1
  · rw [Complex.bernsteinEllipse_def] at hw
    obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hw
    exact joukowsky_norm_le_semiMajor hρ1 hz1 hz2
  · have hρeq : ρ = 1 := le_antisymm (not_lt.mp hρ1) hρ
    obtain ⟨x, hx, rfl⟩ := hw
    rw [hρeq, inv_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_le.mpr hx

private noncomputable def errataB (i : ℕ) : ℝ := if i = 0 then (1 / 16 : ℝ) else 0

private noncomputable def errataRho (i : ℕ) : ℝ := if i = 0 then (16 : ℝ) else 1

private noncomputable def errataFReal (x : ℕ → ℝ) : ℝ := x 0 / 17

private noncomputable def errataFExt (z : ℕ → ℂ) : TauCeti.Complexification ℝ :=
  (z 0 / (17 : ℂ)) • TauCeti.Complexification.ofReal (1 : ℝ)

private lemma errata_b_single : ∀ i, 0 ≤ errataB i := fun i ↦ by
  dsimp only [errataB]; split_ifs <;> norm_num

private lemma errata_omega_single : ∀ i, 1 ≤ (fun _ : ℕ ↦ (1 : ℝ)) i := fun _ ↦ le_rfl

private lemma errata_rho_admissible : IsAdmissibleRho errataB 1 errataRho := by
  rw [isAdmissibleRho_iff]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · dsimp only [errataRho]; split_ifs <;> norm_num
  · refine summable_of_ne_finset_zero (s := {0}) fun i hi ↦ ?_
    simp only [Finset.mem_singleton] at hi
    simp [errataB, hi]
  · rw [tsum_eq_single 0]
    · simp only [errataRho, errataB, ↓reduceIte]
      norm_num
    · intro i hi
      simp [errataB, hi]

private lemma errata_extrapCondMonotone :
    ExtrapCondMonotone errataB (fun _ ↦ 1) 1 (1 / 2) := by
  rw [extrapCondMonotone_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, errata_b_single, errata_omega_single, ?_, ?_, ?_⟩
  · have hz_eq : (fun i : ℕ ↦ errataB i * extrapScale (fun _ ↦ 1) (1 / 2) i) = errataB := by
      ext i; simp [extrapScale_def]
    rw [hz_eq, inMonotoneLp_iff]
    have hbdd : BddAbove (Set.range fun i : ℕ ↦ |errataB i|) := by
      refine ⟨1 / 16, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only [errataB]; split_ifs <;> norm_num
    have hmaj : ∀ i : ℕ, monotoneMajorant errataB i = errataB i := fun i ↦
      monotoneMajorant_eq_self_of_antitone errata_b_single
        (fun i₁ i₂ hle ↦ by
          dsimp only [errataB]
          by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
          · simp [h1, h2]
          · simp [h1, h2]
          · exact False.elim (h1 (Nat.eq_zero_of_le_zero (h2 ▸ hle)))
          · simp [h1, h2])
        i
    refine ⟨hbdd, ?_⟩
    simp_rw [hmaj]
    refine summable_of_ne_finset_zero (s := {0}) fun i hi ↦ ?_
    simp only [Finset.mem_singleton] at hi
    simp [errataB, hi]
  · simp [extrapScale_def, summable_zero]
  · simp [extrapScale_def]

private lemma errata_mem_UnitHoloBall : errataFReal ∈ UnitHoloBall errataB 1 ℝ := by
  rw [mem_unitHoloBall_iff]
  refine ⟨errataFExt, ?_, ?_⟩
  · rw [isBEpsHolomorphicExt_iff]
    refine ⟨fun x _ ↦ ?_, fun ρ _ ↦ ⟨?_, fun z _ j _ ↦ ?_⟩⟩
    · dsimp only [errataFExt, errataFReal]
      rw [show (x 0 : ℂ) / (17 : ℂ) = (((x 0 / 17 : ℝ)) : ℂ) by push_cast; rfl]
      ext <;> simp
    · have hcont : Continuous errataFExt := by
        refine ((continuous_apply 0 : Continuous fun z : ℕ → ℂ ↦ z 0).div_const (17 : ℂ)).smul
          continuous_const
      exact hcont.continuousOn
    · have hdiff : Differentiable ℂ (fun w ↦ errataFExt (Function.update z j w)) := by
        dsimp only [errataFExt]
        by_cases hj : j = 0
        · subst hj
          simp_rw [Function.update_self]
          exact ((differentiable_id.div_const (17 : ℂ)).smul_const _)
        · simp_rw [Function.update_of_ne (Ne.symm hj)]
          exact differentiable_const _
      exact hdiff.differentiableOn
  · intro z hz
    rw [mem_holoDomain_iff] at hz
    obtain ⟨ρ', hρ', hz_poly⟩ := hz
    rw [isAdmissibleRho_iff] at hρ'
    have h0_mem : z 0 ∈ bernsteinSlice (ρ' 0) :=
      (mem_bernsteinPolyEllipse_iff.mp hz_poly) 0
    have hterm_le : ((ρ' 0 + (ρ' 0)⁻¹) / 2 - 1) * errataB 0 ≤ 1 := by
      have hnn : ∀ i : ℕ, 0 ≤ ((ρ' i + (ρ' i)⁻¹) / 2 - 1) * errataB i := fun i ↦ by
        have hr1 : 1 ≤ ρ' i := hρ'.1 i
        have hr0 : 0 < ρ' i := zero_lt_one.trans_le hr1
        have hsum : 2 ≤ ρ' i + (ρ' i)⁻¹ := by
          have : 0 ≤ (ρ' i - 1) ^ 2 / ρ' i := by positivity
          have heq : (ρ' i + (ρ' i)⁻¹) - 2 = (ρ' i - 1) ^ 2 / ρ' i := by
            field_simp [hr0.ne']; ring
          linarith
        exact mul_nonneg (by linarith) (errata_b_single i)
      exact (hρ'.2.1.le_tsum 0 fun i _ ↦ hnn i).trans hρ'.2.2
    have hsemi_le : (ρ' 0 + (ρ' 0)⁻¹) / 2 ≤ 17 := by
      dsimp only [errataB] at hterm_le
      simp only [↓reduceIte] at hterm_le
      linarith
    have hz0_norm : ‖z 0‖ ≤ 17 :=
      (norm_le_semiMajor_of_mem_bernsteinSlice (hρ'.1 0) h0_mem).trans hsemi_le
    dsimp only [errataFExt]
    rw [norm_smul, TauCeti.Complexification.norm_ofReal, Real.norm_eq_abs, abs_one, mul_one,
      norm_div, Complex.norm_ofNat]
    exact div_le_one_of_le₀ hz0_norm (by norm_num)

private lemma errata_legCoeff_val :
    legCoeff errataFReal (Finsupp.single 0 1) = 1 / (17 * Real.sqrt 3) := by
  let n0 : ℕ →₀ ℕ := Finsupp.single 0 1
  have hsupp : n0.support = {0} := by
    ext i; simp [n0]
  have hfun : errataFReal = fun x : ℕ → ℝ ↦
      ∑ n ∈ ({n0} : Finset (ℕ →₀ ℕ)), tensorLegPoly n x • (1 / (17 * Real.sqrt 3) : ℝ) := by
    ext x
    rw [Finset.sum_singleton, smul_eq_mul, tensorLegPoly_def,
      show (n0.support : Finset ℕ) = {0} from hsupp, Finset.prod_singleton,
      show n0 0 = 1 from Finsupp.single_eq_same, univLegPoly_one]
    dsimp only [errataFReal]
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hs]
  rw [hfun, legCoeff_sum_tensorLegPoly {n0} (fun _ ↦ 1 / (17 * Real.sqrt 3)) n0]
  simp

/-- **Counterexample to `Eq. Leg-coeffics-bd`** (`arXiv_supplement_renamed.tex:408`,
`arXiv:2609.36709v2`): there exist `b, ω, ε, p` satisfying `ExtrapCondMonotone b ω ε p`,
`f ∈ UnitHoloBall b ε ℝ`, `n ≠ 0`, and `IsAdmissibleRho b ε ρ` with `∀ k ∈ n.support, 1 < ρ k`,
such that `‖legCoeff f n‖` strictly exceeds
`∏ k ∈ n.support, (ρ k ^ (-(n k : ℤ) + 1) / (ρ k - 1) ^ 2) * (n k + 1)`.
Specifically, with `b = (1/16, 0, ...)`, `ε = 1`, `ω ≡ 1`, `p = 1/2`, `f(x) = x₀ / 17`,
`n = e₀`, and `ρ₀ = 16`, we have `‖legCoeff f n‖ = 1 / (17 √3) > 2 / 225`. -/
theorem counterexample_legCoeff_bound :
    ∃ (b ω : ℕ → ℝ) (ε p : ℝ) (f : (ℕ → ℝ) → ℝ) (n : ℕ →₀ ℕ) (ρ : ℕ → ℝ),
      ExtrapCondMonotone b ω ε p ∧
      f ∈ UnitHoloBall b ε ℝ ∧
      n ≠ 0 ∧
      IsAdmissibleRho b ε ρ ∧
      (∀ k ∈ n.support, 1 < ρ k) ∧
      (∏ k ∈ n.support, (ρ k ^ (-(n k : ℤ) + 1) / (ρ k - 1) ^ 2) * ((n k : ℝ) + 1)) <
        ‖legCoeff f n‖ := by
  refine ⟨errataB, fun _ ↦ 1, 1, 1 / 2, errataFReal, Finsupp.single 0 1, errataRho,
    errata_extrapCondMonotone, errata_mem_UnitHoloBall, Finsupp.single_ne_zero.mpr one_ne_zero,
    errata_rho_admissible, ?_, ?_⟩
  · intro k hk
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hk
    split_ifs at hk with h0
    · subst h0; norm_num [errataRho]
    · exact absurd rfl hk
  · have hsupp : (Finsupp.single 0 1 : ℕ →₀ ℕ).support = {0} := by
      ext i; simp
    rw [hsupp, Finset.prod_singleton,
      Finsupp.single_eq_same, errata_legCoeff_val, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    simp only [errataRho, ↓reduceIte, Nat.cast_one, neg_add_cancel, zpow_zero]
    norm_num
    have hsq : (34 * Real.sqrt 3) ^ 2 < 225 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hlt : 34 * Real.sqrt 3 < 225 := by nlinarith [Real.sqrt_nonneg 3]
    have hs_pos : 0 < Real.sqrt 3 := by positivity
    calc (2 / 225 : ℝ)
      _ = (2 * (17 * Real.sqrt 3)) / (225 * (17 * Real.sqrt 3)) := by
          field_simp [hs_pos.ne']
      _ < 225 / (225 * (17 * Real.sqrt 3)) := by
          gcongr; linarith
      _ = (Real.sqrt 3)⁻¹ * (1 / 17) := by
          field_simp [hs_pos.ne']

/-- Verification that the repaired Cauchy bound (`norm_legCoeff_le_of_mem_UnitHoloBall`) holds on
the counterexample witness (`1 / (17 √3) ≤ 2 / 15`). -/
theorem repaired_legCoeff_bound_on_witness :
    ‖legCoeff (fun x : ℕ → ℝ ↦ x 0 / 17) (Finsupp.single 0 1)‖ ≤
      ∏ k ∈ (Finsupp.single 0 1 : ℕ →₀ ℕ).support,
        (2 * (if k = 0 then (16 : ℝ) else 1) / ((if k = 0 then (16 : ℝ) else 1) - 1)) *
          (if k = 0 then (16 : ℝ) else 1) ^ (-((Finsupp.single 0 1) k : ℤ)) := by
  have h := norm_legCoeff_le_of_mem_UnitHoloBall errata_mem_UnitHoloBall errata_rho_admissible
    (Finsupp.single 0 1) fun k hk ↦ by
      rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hk
      split_ifs at hk with h0
      · subst h0; norm_num [errataRho]
      · exact absurd rfl hk
  have hsupp : (Finsupp.single 0 1 : ℕ →₀ ℕ).support = {0} := by ext i; simp
  rw [hsupp, Finset.prod_singleton, Finsupp.single_eq_same] at h ⊢
  dsimp only [errataRho] at h
  simp only [↓reduceIte, Int.natCast_one] at h
  change ‖legCoeff errataFReal (Finsupp.single 0 1)‖ ≤ _
  exact h

end

end Papers.arxiv_2609_36709
