module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mild Solutions, Weak Formulation, Mass Conservation, and Counterexample

This module develops the mild-solution theory for the two-component Becker--Döring system defined
in `Papers.arxiv_2609_29891.Defs`:

1. **Integrability of weighted flux series**: under non-negative reaction rates, any weighted sum of
   fluxes with bounded weights is almost everywhere summable and locally integrable
   (`IsMildSolution.integrableOn_weighted_flux_tsum`,
   `IsMildSolution.integrableOn_fluxR_tsum`,
   `IsMildSolution.integrableOn_fluxS_tsum`).
2. **Counterexample to the literal `mcBDSolutions` transition condition**: for pure fragmentation
   ($a = \dot{a} = \dot{b} = 0$) with $b_{r,0} = 2^{r^2}$ (`pureFragB`) and initial
   data $c^0_{r,0} = (r 2^r)^{-1}$, $c^0_{0,1} = 1$ (`pureFragInit`), every standing
   hypothesis of Theorem 1.2 holds (`inXPlus_pureFragInit`), yet no function on
   $[0, T)$ satisfies the printed condition
   (`not_exists_isLiteralMildSolution_pureFrag`).
3. **Weak formulation and mass conservation**: test sequences with bounded discrete first
   differences grow at most linearly (`linear_growth_of_bounded_diff`) and satisfy
   the weak integral identity `(1.6)` (`mcBD_weak_form`), yielding
   conservation of Type I and Type II monomer masses
   (`typeIMass_eq_of_isMildSolution`,
   `typeIIMass_eq_of_isMildSolution`).

## Main declarations

* `IsMildSolution.integrableOn_weighted_flux_tsum`,
  `IsMildSolution.integrableOn_fluxR_tsum`,
  `IsMildSolution.integrableOn_fluxS_tsum`: flux-series integrability.
* `pureFragB`, `pureFragInit`, `inXPlus_pureFragInit`,
  `not_exists_isLiteralMildSolution_pureFrag`: pure-fragmentation counterexample to
  the literal transition sum in `mcBDSolutions`.
* `linear_growth_of_bounded_diff`, `mcBD_weak_form`,
  `typeIMass_eq_of_isMildSolution`,
  `typeIIMass_eq_of_isMildSolution`: weak formulation and mass conservation.

## Source correspondence

* Weak formulation `(1.6)`: `Introduction.tex` §1.2–1.3.
* Mild solutions (`mcBDSolutions`, Definition 1.1) and mass conservation (`mcBDCauchy`,
  Theorem 1.2, second part): `definitions/mcBDSolutions.tex`, `Introduction.tex` §1.3.

## Formalization Notes

* **Statement discrepancy in Definition 1.1 (`definitions/mcBDSolutions.tex`, line 6,
  `arXiv:2609.29891v2`)**: `not_exists_isLiteralMildSolution_pureFrag` refutes the
  literal transition sum $\sum_{r+s\ge 1}(a_{r,s}+\dot{a}_{r,s}+b_{r+1,s}+\dot{b}_{r,s+1})c_{r,s}$
  on $[0, T)$ for any $T > 0$ using the valid pure-fragmentation datum
  `(pureFragB, pureFragInit)`.
-/

public section

open scoped ENNReal Interval

namespace Papers.arxiv_2609_29891

/-! ### Flux Continuity, Bounds, and Integrability -/

private lemma continuousOn_fluxR (a b : ℕ × ℕ → ℝ) {T : ℝ≥0∞} {c : ℝ → ℕ × ℕ → ℝ}
    (hCont : ∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) (timeDom T)) {p : ℕ × ℕ} (hp : p ∈ Omega) :
    ContinuousOn (fun τ ↦ fluxR a b (c τ) p) (timeDom T) :=
  ((continuousOn_const.mul (hCont (1, 0) one_zero_mem_Omega)).mul (hCont p hp)).sub
    (continuousOn_const.mul (hCont (p.1 + 1, p.2) (succ_fst_mem_Omega p)))

private lemma continuousOn_fluxS (aDot bDot : ℕ × ℕ → ℝ) {T : ℝ≥0∞} {c : ℝ → ℕ × ℕ → ℝ}
    (hCont : ∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) (timeDom T)) {p : ℕ × ℕ} (hp : p ∈ Omega) :
    ContinuousOn (fun τ ↦ fluxS aDot bDot (c τ) p) (timeDom T) :=
  ((continuousOn_const.mul (hCont (0, 1) zero_one_mem_Omega)).mul (hCont p hp)).sub
    (continuousOn_const.mul (hCont (p.1, p.2 + 1) (succ_snd_mem_Omega p)))

private lemma flux_abs_bound {a aDot b bDot c : ℕ × ℕ → ℝ} {B : ℝ}
    (hc : InXPlus c) (hB : bdNorm c ≤ B)
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    {p : ℕ × ℕ} (hp : p ∈ Omega) :
    |fluxR a b c p| + |fluxS aDot bDot c p| ≤ 2 * max B 1 * ((a p + aDot p) * c p +
      b (p.1 + 1, p.2) * c (p.1 + 1, p.2) + bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1)) := by
  obtain ⟨ha, haDot, hb, hbDot⟩ := hRates p hp
  have hc_p := hc.nonneg hp
  have hc10_le : c (1, 0) ≤ max B 1 := ((monomer_fst_le_typeIMass hc).trans
    (by linarith [bdNorm_eq_add_masses hc, typeIIMass_nonneg hc])).trans (le_max_left B 1)
  have hc01_le : c (0, 1) ≤ max B 1 := ((monomer_snd_le_typeIIMass hc).trans
    (by linarith [bdNorm_eq_add_masses hc, typeIMass_nonneg hc])).trans (le_max_left B 1)
  have hK1 : (1 : ℝ) ≤ max B 1 := le_max_right B 1
  have hR : |fluxR a b c p| ≤ max B 1 * (a p * c p + b (p.1 + 1, p.2) * c (p.1 + 1, p.2)) := by
    have h1 : 0 ≤ a p * c (1, 0) * c p :=
      mul_nonneg (mul_nonneg ha (hc.nonneg one_zero_mem_Omega)) hc_p
    have h2 : 0 ≤ b (p.1 + 1, p.2) * c (p.1 + 1, p.2) :=
      mul_nonneg hb (hc.nonneg (succ_fst_mem_Omega p))
    have hsub := abs_sub (a p * c (1, 0) * c p) (b (p.1 + 1, p.2) * c (p.1 + 1, p.2))
    rw [abs_of_nonneg h1, abs_of_nonneg h2] at hsub
    have hmul1 := mul_le_mul_of_nonneg_right hc10_le (mul_nonneg ha hc_p)
    have hmul2 := le_mul_of_one_le_left h2 hK1
    rw [fluxR_apply]; linarith
  have hS : |fluxS aDot bDot c p| ≤
      max B 1 * (aDot p * c p + bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1)) := by
    have h1 : 0 ≤ aDot p * c (0, 1) * c p :=
      mul_nonneg (mul_nonneg haDot (hc.nonneg zero_one_mem_Omega)) hc_p
    have h2 : 0 ≤ bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1) :=
      mul_nonneg hbDot (hc.nonneg (succ_snd_mem_Omega p))
    have hsub := abs_sub (aDot p * c (0, 1) * c p) (bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1))
    rw [abs_of_nonneg h1, abs_of_nonneg h2] at hsub
    have hmul1 := mul_le_mul_of_nonneg_right hc01_le (mul_nonneg haDot hc_p)
    have hmul2 := le_mul_of_one_le_left h2 hK1
    rw [fluxS_apply]; linarith
  have hW_nn : 0 ≤ max B 1 * ((a p + aDot p) * c p + b (p.1 + 1, p.2) * c (p.1 + 1, p.2) +
      bDot (p.1, p.2 + 1) * c (p.1, p.2 + 1)) :=
    mul_nonneg (by linarith) (add_nonneg (add_nonneg (mul_nonneg (add_nonneg ha haDot) hc_p)
      (mul_nonneg hb (hc.nonneg (succ_fst_mem_Omega p))))
      (mul_nonneg hbDot (hc.nonneg (succ_snd_mem_Omega p))))
  linarith

/-- Under non-negative reaction rates, any weighted flux series with bounded weights is
almost everywhere summable and integrable on $[0, t]$ for every $t \in [0, T)$. -/
theorem IsMildSolution.integrableOn_weighted_flux_tsum
    {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞} {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ}
    (hSol : IsMildSolution a aDot b bDot T c0 c)
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    {wR wS : ℕ × ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hw : ∀ p ∈ Omega, |wR p| ≤ M ∧ |wS p| ≤ M)
    {t : ℝ} (ht : t ∈ timeDom T) :
    (∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)),
      Summable (fun p : Omega ↦
        wR p.1 * fluxR a b (c τ) p.1 + wS p.1 * fluxS aDot bDot (c τ) p.1)) ∧
    MeasureTheory.IntegrableOn
      (fun τ ↦ ∑' p : Omega, (wR p.1 * fluxR a b (c τ) p.1 + wS p.1 * fluxS aDot bDot (c τ) p.1))
      (Set.Icc 0 t) MeasureTheory.volume := by
  obtain ⟨B, hB⟩ := hSol.2.2.2.2.1
  obtain ⟨haeSum, hIntW⟩ := hSol.2.2.2.2.2.1 t ht
  have hsub := Icc_subset_timeDom ht
  have hmem_Icc := MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
    (measurableSet_Icc (a := (0 : ℝ)) (b := t))
  have htb : ∀ τ ∈ Set.Icc 0 t, ∀ p : Omega,
      ‖wR p.1 * fluxR a b (c τ) p.1 + wS p.1 * fluxS aDot bDot (c τ) p.1‖ ≤ M * (2 * max B 1) *
        ((a p.1 + aDot p.1) * c τ p.1 + b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
          bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1)) := by
    intro τ hτ p
    have hf := flux_abs_bound (hSol.2.1 τ (hsub hτ)) (hB τ (hsub hτ)) hRates p.2
    obtain ⟨hwR, hwS⟩ := hw p.1 p.2
    rw [Real.norm_eq_abs]
    have htri := abs_add_le (wR p.1 * fluxR a b (c τ) p.1) (wS p.1 * fluxS aDot bDot (c τ) p.1)
    rw [abs_mul, abs_mul] at htri
    have h1 : |wR p.1| * |fluxR a b (c τ) p.1| + |wS p.1| * |fluxS aDot bDot (c τ) p.1| ≤
        M * (|fluxR a b (c τ) p.1| + |fluxS aDot bDot (c τ) p.1|) := by
      nlinarith [abs_nonneg (fluxR a b (c τ) p.1), abs_nonneg (fluxS aDot bDot (c τ) p.1)]
    linarith [mul_le_mul_of_nonneg_left hf hM]
  refine ⟨by filter_upwards [haeSum, hmem_Icc] with τ hsum hτ using
      Summable.of_norm_bounded (hsum.mul_left (M * (2 * max B 1))) (htb τ hτ), ?_⟩
  have hMeas : MeasureTheory.AEStronglyMeasurable
      (fun τ ↦ ∑' p : Omega, (wR p.1 * fluxR a b (c τ) p.1 + wS p.1 * fluxS aDot bDot (c τ) p.1))
      (MeasureTheory.volume.restrict (Set.Icc 0 t)) :=
    MeasureTheory.AEStronglyMeasurable.tsum fun p ↦
      (((continuousOn_const.mul (continuousOn_fluxR a b hSol.2.2.2.1 p.2)).add
        (continuousOn_const.mul (continuousOn_fluxS aDot bDot hSol.2.2.2.1 p.2))).mono
          hsub).aestronglyMeasurable measurableSet_Icc
  refine (hIntW.const_mul (M * (2 * max B 1))).mono' hMeas ?_
  filter_upwards [haeSum, hmem_Icc] with τ hsum hτ
  have hsn : Summable (fun p : Omega ↦
      ‖wR p.1 * fluxR a b (c τ) p.1 + wS p.1 * fluxS aDot bDot (c τ) p.1‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (htb τ hτ) (hsum.mul_left (M * (2 * max B 1)))
  exact (norm_tsum_le_tsum_norm hsn).trans
    ((hsn.tsum_le_tsum (htb τ hτ) (hsum.mul_left (M * (2 * max B 1)))).trans_eq tsum_mul_left)

/-- Under non-negative reaction rates, $\sum_{p \in \Omega} J_p(c(\tau))$ is integrable on
$[0, t]$ for every $t \in [0, T)$. -/
theorem IsMildSolution.integrableOn_fluxR_tsum
    {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞} {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ}
    (hSol : IsMildSolution a aDot b bDot T c0 c)
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    {t : ℝ} (ht : t ∈ timeDom T) :
    MeasureTheory.IntegrableOn (fun τ ↦ ∑' p : Omega, fluxR a b (c τ) p.1)
      (Set.Icc 0 t) MeasureTheory.volume := by
  simpa using (hSol.integrableOn_weighted_flux_tsum hRates zero_le_one
    (wR := fun _ ↦ 1) (wS := fun _ ↦ 0) (fun _ _ ↦ by simp) ht).2

/-- Under non-negative reaction rates, $\sum_{p \in \Omega} \dot{J}_p(c(\tau))$ is integrable on
$[0, t]$ for every $t \in [0, T)$. -/
theorem IsMildSolution.integrableOn_fluxS_tsum
    {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞} {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ}
    (hSol : IsMildSolution a aDot b bDot T c0 c)
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    {t : ℝ} (ht : t ∈ timeDom T) :
    MeasureTheory.IntegrableOn (fun τ ↦ ∑' p : Omega, fluxS aDot bDot (c τ) p.1)
      (Set.Icc 0 t) MeasureTheory.volume := by
  simpa using (hSol.integrableOn_weighted_flux_tsum hRates zero_le_one
    (wR := fun _ ↦ 0) (wS := fun _ ↦ 1) (fun _ _ ↦ by simp) ht).2

private lemma continuousOn_cluster_rhs (a aDot b bDot : ℕ × ℕ → ℝ) {T : ℝ≥0∞} {c : ℝ → ℕ × ℕ → ℝ}
    (hCont : ∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) (timeDom T)) (p : ℕ × ℕ) :
    ContinuousOn (fun τ ↦ delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p)
      (timeDom T) := by
  have hExt : ∀ F : ℝ → ℕ × ℕ → ℝ, (∀ q ∈ Omega, ContinuousOn (fun τ ↦ F τ q) (timeDom T)) →
      ∀ q : ℕ × ℕ, ContinuousOn (fun τ ↦ extOmega (F τ) q) (timeDom T) := fun F hF q ↦ by
    by_cases hq : 1 ≤ q.1 + q.2
    · simpa only [extOmega_of_mem hq] using hF q hq
    · have h0 : (fun τ ↦ extOmega (F τ) q) = fun _ ↦ 0 := funext fun τ ↦ by
        rw [extOmega_def, ite_eq_right_iff]; exact fun h ↦ absurd h hq
      rw [h0]; exact continuousOn_const
  have hR := hExt (fun τ ↦ fluxR a b (c τ)) (fun _ hq ↦ continuousOn_fluxR a b hCont hq)
  have hS := hExt (fun τ ↦ fluxS aDot bDot (c τ)) (fun _ hq ↦ continuousOn_fluxS aDot bDot hCont hq)
  have hR_del : ContinuousOn (fun τ ↦ delr (fluxR a b (c τ)) p) (timeDom T) := by
    by_cases hp1 : p.1 = 0
    · exact (hR p).congr fun τ _ ↦ by
        rw [delr_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h), sub_zero]
    · exact ((hR p).sub (hR (p.1 - 1, p.2))).congr fun τ _ ↦ by
        rw [delr_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp1)]; rfl
  have hS_del : ContinuousOn (fun τ ↦ dels (fluxS aDot bDot (c τ)) p) (timeDom T) := by
    by_cases hp2 : p.2 = 0
    · exact (hS p).congr fun τ _ ↦ by
        rw [dels_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h), sub_zero]
    · exact ((hS p).sub (hS (p.1, p.2 - 1))).congr fun τ _ ↦ by
        rw [dels_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)]; rfl
  exact hR_del.add hS_del

/-! ### Counterexample to Literal `mcBDSolutions` -/

/-- Pure-fragmentation counterexample fragmentation kernel: $b_{r,0} = 2^{r^2}$ ($r \ge 2$). -/
@[expose]
def pureFragB (p : ℕ × ℕ) : ℝ := if p.2 = 0 ∧ 2 ≤ p.1 then (2 : ℝ) ^ (p.1 ^ 2) else 0
lemma pureFragB_def (p : ℕ × ℕ) :
    pureFragB p = if p.2 = 0 ∧ 2 ≤ p.1 then (2 : ℝ) ^ (p.1 ^ 2) else 0 := rfl

/-- Pure-fragmentation counterexample initial state: $c^0_{r,0} = (r 2^r)^{-1}$ ($r \ge 1$),
$c^0_{0,1} = 1$. -/
@[expose]
noncomputable def pureFragInit (p : ℕ × ℕ) : ℝ :=
  if p.2 = 0 ∧ 1 ≤ p.1 then 1 / ((p.1 : ℝ) * (2 : ℝ) ^ p.1)
  else if p.1 = 0 ∧ p.2 = 1 then 1 else 0

lemma pureFragInit_def (p : ℕ × ℕ) : pureFragInit p =
    if p.2 = 0 ∧ 1 ≤ p.1 then 1 / ((p.1 : ℝ) * (2 : ℝ) ^ p.1)
    else if p.1 = 0 ∧ p.2 = 1 then 1 else 0 := rfl

/-- The initial datum `pureFragInit` belongs to $X^+$, has strictly positive Type I and Type II
masses, and pairs with zero coagulation and non-negative fragmentation kernels. -/
theorem inXPlus_pureFragInit :
    InXPlus pureFragInit ∧ 0 < typeIMass pureFragInit ∧ 0 < typeIIMass pureFragInit ∧
      HasSublinearCoag 0 0 ∧ ∀ p : ℕ × ℕ, 0 ≤ pureFragB p ∧ 0 ≤ (0 : ℕ × ℕ → ℝ) p := by
  have hc0_nonneg : ∀ p ∈ Omega, 0 ≤ pureFragInit p := fun p _ ↦ by
    rw [pureFragInit]; split_ifs <;> positivity
  have hsumI : Summable (fun p : Omega ↦ (p.1.1 : ℝ) * pureFragInit p.1) := by
    let e : ℕ → Omega := fun r ↦ ⟨(r + 1, 0), by simp⟩
    have he_inj : Function.Injective e := fun _ _ h ↦ by
      have := congrArg (fun q : Omega ↦ q.1.1) h; dsimp [e] at this; omega
    rw [← he_inj.summable_iff]
    · have hgeom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1)) :=
        (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp_injective
          (fun _ _ h ↦ Nat.succ.inj h)
      refine hgeom.congr fun r ↦ ?_
      have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
      have h2r : (2 : ℝ) ^ (r + 1) ≠ 0 := by positivity
      simp only [Function.comp_apply, e, pureFragInit, true_and, Nat.le_add_left, ↓reduceIte,
        Nat.cast_add, Nat.cast_one, one_div, inv_pow]; field_simp [hr1, h2r]
    · rintro ⟨⟨r, s⟩, hrs⟩ hp
      by_cases hs0 : s = 0
      · subst hs0
        have hr1 : 1 ≤ r := by simpa using hrs
        exact False.elim (hp ⟨r - 1, by ext <;> simp [e]; omega⟩)
      · by_cases hr0 : r = 0
        · simp [hr0]
        · simp [pureFragInit, hs0, hr0]
  have hsumII : Summable (fun p : Omega ↦ (p.1.2 : ℝ) * pureFragInit p.1) := by
    refine summable_of_ne_finset_zero (s := {⟨(0, 1), zero_one_mem_Omega⟩}) fun p hp ↦ ?_
    rcases p with ⟨⟨r, s⟩, hrs⟩
    simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff] at hp
    by_cases h1 : s = 0 ∧ 1 ≤ r
    · simp [h1.1]
    · simp [pureFragInit, h1, hp]
  have hX : InXPlus pureFragInit := ⟨hc0_nonneg, hsumI, hsumII⟩
  exact ⟨hX, (by norm_num [pureFragInit] : (0 : ℝ) < pureFragInit (1, 0)).trans_le
      (monomer_fst_le_typeIMass hX),
    (by norm_num [pureFragInit] : (0 : ℝ) < pureFragInit (0, 1)).trans_le
      (monomer_snd_le_typeIIMass hX),
    ⟨fun _ _ ↦ ⟨le_rfl, le_rfl⟩, 0, fun _ _ ↦ by simp⟩,
    fun p ↦ ⟨by rw [pureFragB]; split_ifs <;> positivity, le_rfl⟩⟩

private lemma sq_le_two_pow_succ {r : ℕ} (hr : 2 ≤ r) : (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ (r + 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    by_cases hk2 : k = 2
    · subst hk2; norm_num
    · have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
      calc
        ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by push_cast; nlinarith
        _ ≤ 2 * (2 : ℝ) ^ (k + 1) := by linarith
        _ = (2 : ℝ) ^ (k + 2) := by ring

/-- **Counterexample to the literal $L^1_{\mathrm{loc}}$ transition condition in `mcBDSolutions`**:
for pure fragmentation ($a = \dot{a} = \dot{b} = 0$) with $b = \mathrm{pureFragB}$ and initial data
$\mathrm{pureFragInit} \in X^+$, no function $c$ satisfies `IsLiteralMildSolution` on any
$[0, T)$. -/
theorem not_exists_isLiteralMildSolution_pureFrag {T : ℝ≥0∞} (hT : 0 < T) :
    ¬ ∃ c, IsLiteralMildSolution 0 0 pureFragB 0 T pureFragInit c := by
  rintro ⟨c, hLit⟩
  obtain ⟨t, ht_pos, ht_dom⟩ : ∃ t : ℝ, 0 < t ∧ t ∈ timeDom T := by
    by_cases htop : T = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · have hpos : 0 < T.toReal := ENNReal.toReal_pos hT.ne' htop
      refine ⟨T.toReal / 2, div_pos hpos two_pos, by positivity, ?_⟩
      exact ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)).trans_eq
        (ENNReal.ofReal_toReal htop)
  have hsub := Icc_subset_timeDom ht_dom
  obtain ⟨haeSum, hIntL⟩ := hLit.2.2.2.2.2.1 t ht_dom
  have hlower_int : ∀ r : ℕ, 2 ≤ r →
      (pureFragInit (r, 0) / pureFragB (r, 0)) * (1 - Real.exp (-pureFragB (r, 0) * t)) ≤
        ∫ u in Set.Icc 0 t, c u (r, 0) := by
    intro r hr
    have hr_om : (r, 0) ∈ Omega := by simp; omega
    set β : ℝ := pureFragB (r, 0)
    have hβ_pos : 0 < β := by simp only [β, pureFragB, true_and, hr, ↓reduceIte]; positivity
    have hstep : ∀ τ ∈ Set.Icc 0 t,
        pureFragInit (r, 0) - β * (∫ u in (0 : ℝ)..τ, c u (r, 0)) ≤ c τ (r, 0) := by
      intro τ hτ
      have hmild := (hLit.2.2.2.2.2.2 τ (hsub hτ)).2.2 (r, 0) (by simpa using hr)
      have hsub_τ : Set.Icc 0 τ ⊆ timeDom T := (Set.Icc_subset_Icc_right hτ.2).trans hsub
      have hmono : ∫ u in (0 : ℝ)..τ,
          (delr (fluxR 0 pureFragB (c u)) (r, 0) + dels (fluxS 0 0 (c u)) (r, 0)) ≤
            ∫ u in (0 : ℝ)..τ, β * c u (r, 0) := by
        refine intervalIntegral.integral_mono_on hτ.1
          (((continuousOn_cluster_rhs 0 0 pureFragB 0 hLit.2.2.2.1 (r, 0)).mono
            hsub_τ).intervalIntegrable_of_Icc hτ.1)
          ((continuousOn_const.mul ((hLit.2.2.2.1 (r, 0) hr_om).mono
            hsub_τ)).intervalIntegrable_of_Icc hτ.1) fun u hu ↦ ?_
        have hr1_om : (r + 1, 0) ∈ Omega := by simp
        have hc_r1 := (hLit.2.1 u (hsub ⟨hu.1, hu.2.trans hτ.2⟩)).nonneg hr1_om
        have hb_r1 := (inXPlus_pureFragInit.2.2.2.2 (r + 1, 0)).1
        have hdel : delr (fluxR 0 pureFragB (c u)) (r, 0) =
            β * c u (r, 0) - pureFragB (r + 1, 0) * c u (r + 1, 0) := by
          have := delr_succ_fst (fluxR 0 pureFragB (c u)) (r := r - 1) (s := 0) (by omega)
          rw [show (r - 1 + 1, 0) = (r, 0) by ext <;> simp; omega] at this
          rw [this, fluxR_apply, fluxR_apply]
          simp only [Pi.zero_apply, zero_mul, zero_sub, β, show r - 1 + 1 = r by omega]; ring
        have hdels0 : dels (fluxS 0 0 (c u)) (r, 0) = 0 := by
          rw [dels_zero_snd, extOmega_of_mem (p := (r, 0)) (by omega), fluxS_apply]
          simp
        rw [hdel, hdels0, add_zero]
        nlinarith
      rw [intervalIntegral.integral_const_mul] at hmono; linarith
    let g : ℝ → ℝ := fun u ↦ c (max 0 (min u t)) (r, 0)
    have hg_cont : Continuous g := (continuousOn_iff_continuous_domRestrict.mp
      ((hLit.2.2.2.1 (r, 0) hr_om).mono hsub)).comp
      (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) fun _ ↦
        ⟨le_max_left _ _, max_le ht_pos.le (min_le_right _ _)⟩)
    let G : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..τ, g u
    let H : ℝ → ℝ := fun τ ↦
      Real.exp (β * τ) * G τ - (pureFragInit (r, 0) / β) * (Real.exp (β * τ) - 1)
    have hH_deriv : ∀ τ : ℝ, HasDerivAt H
        (Real.exp (β * τ) * (g τ + β * G τ - pureFragInit (r, 0))) τ := fun τ ↦ by
      have hG : HasDerivAt G (g τ) τ :=
        (intervalIntegral.integral_hasStrictDerivAt_right (hg_cont.intervalIntegrable 0 τ)
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).hasDerivAt
      have hexp : HasDerivAt (fun x ↦ Real.exp (β * x)) (Real.exp (β * τ) * β) τ := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_exp (β * τ)).comp τ (by simpa using (hasDerivAt_id τ).const_mul β)
      convert (hexp.mul hG).sub ((hexp.sub_const 1).const_mul (pureFragInit (r, 0) / β)) using 1
      field_simp [hβ_pos.ne']; ring
    have hH_mono : MonotoneOn H (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun τ _ ↦ (hH_deriv τ).continuousAt.continuousWithinAt)
        (fun τ _ ↦ (hH_deriv τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
      rw [interior_Icc] at hτ
      have hτ_Icc : τ ∈ Set.Icc 0 t := ⟨hτ.1.le, hτ.2.le⟩
      have hg_eq : g τ = c τ (r, 0) := by simp [g, min_eq_left hτ_Icc.2, max_eq_right hτ_Icc.1]
      have hG_eq : G τ = ∫ u in (0 : ℝ)..τ, c u (r, 0) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hτ_Icc.1] at hu
          simp [g, min_eq_left (hu.2.trans hτ_Icc.2), max_eq_right hu.1]
      rw [(hH_deriv τ).deriv, hg_eq, hG_eq]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hstep τ hτ_Icc])
    have hHt : 0 ≤ H t :=
      (by simp [H, G] : H 0 = 0) ▸ hH_mono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    have hGt : G t = ∫ u in Set.Icc 0 t, c u (r, 0) := by
      have hcongr : ∫ u in (0 : ℝ)..t, g u = ∫ u in (0 : ℝ)..t, c u (r, 0) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le ht_pos.le] at hu; simp [g, min_eq_left hu.2, max_eq_right hu.1]
      dsimp only [G]
      rw [hcongr, intervalIntegral.integral_of_le ht_pos.le,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hexp_mul : Real.exp (-β * t) * Real.exp (β * t) = 1 := by rw [← Real.exp_add]; simp
    have hmul := mul_nonneg (Real.exp_pos (-β * t)).le hHt
    dsimp [H] at hmul; rw [hGt] at hmul
    have hid : (pureFragInit (r, 0) / β) * (1 - Real.exp (-β * t)) =
        Real.exp (-β * t) * ((pureFragInit (r, 0) / β) * (Real.exp (β * t) - 1)) := by
      have h1 : Real.exp (-β * t) * (Real.exp (β * t) - 1) = 1 - Real.exp (-β * t) := by
        rw [mul_sub, hexp_mul, mul_one]
      rw [mul_left_comm, h1]
    calc
      (pureFragInit (r, 0) / β) * (1 - Real.exp (-β * t))
          = Real.exp (-β * t) * ((pureFragInit (r, 0) / β) * (Real.exp (β * t) - 1)) := hid
      _ ≤ Real.exp (-β * t) * (Real.exp (β * t) * ∫ u in Set.Icc 0 t, c u (r, 0)) := by linarith
      _ = ∫ u in Set.Icc 0 t, c u (r, 0) := by rw [← mul_assoc, hexp_mul, one_mul]
  let I : ℝ := ∫ τ in Set.Icc 0 t,
    ∑' p : Omega, (0 + 0 + pureFragB (p.1.1 + 1, p.1.2) + 0) * c τ p.1
  have hct_pos : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    linarith [Real.exp_zero]
  have hub : ∀ r : ℕ, 2 ≤ r → (r : ℝ) * (1 - Real.exp (-t)) ≤ I := by
    intro r hr
    have hr_om : (r, 0) ∈ Omega := by simp; omega
    have hae_le : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)),
        pureFragB (r + 1, 0) * c τ (r, 0) ≤
          ∑' p : Omega, (0 + 0 + pureFragB (p.1.1 + 1, p.1.2) + 0) * c τ p.1 := by
      filter_upwards [haeSum, MeasureTheory.ae_restrict_mem measurableSet_Icc] with τ hsum hτ
      simpa using hsum.le_tsum (⟨(r, 0), hr_om⟩ : Omega) fun q _ ↦
        mul_nonneg (by simpa using (inXPlus_pureFragInit.2.2.2.2 (q.1.1 + 1, q.1.2)).1)
          ((hLit.2.1 τ (hsub hτ)).nonneg q.2)
    have hint_le : pureFragB (r + 1, 0) * (∫ τ in Set.Icc 0 t, c τ (r, 0)) ≤ I := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono_ae
        ((continuousOn_const.mul ((hLit.2.2.2.1 (r, 0) hr_om).mono hsub)).integrableOn_Icc)
        hIntL hae_le
    have hlow := mul_le_mul_of_nonneg_left (hlower_int r hr)
      (inXPlus_pureFragInit.2.2.2.2 (r + 1, 0)).1
    have hexp_le : 1 - Real.exp (-t) ≤ 1 - Real.exp (-pureFragB (r, 0) * t) := by
      have hβ1 : (1 : ℝ) ≤ pureFragB (r, 0) := by
        simp only [pureFragB, true_and, hr, ↓reduceIte]; exact one_le_pow₀ (by norm_num)
      linarith [Real.exp_le_exp.mpr (show -pureFragB (r, 0) * t ≤ -t by nlinarith)]
    have hratio : (r : ℝ) ≤ pureFragB (r + 1, 0) * (pureFragInit (r, 0) / pureFragB (r, 0)) := by
      simp only [pureFragB, pureFragInit, true_and, hr, show 1 ≤ r by omega,
        show 2 ≤ r + 1 by omega, ↓reduceIte]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hexp_eq : (2 : ℝ) ^ ((r + 1) ^ 2) =
          (2 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ r * (2 : ℝ) ^ (r ^ 2)) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rw [hexp_eq, show (2 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ r * (2 : ℝ) ^ (r ^ 2)) *
          (1 / ((r : ℝ) * (2 : ℝ) ^ r) / (2 : ℝ) ^ (r ^ 2)) = (2 : ℝ) ^ (r + 1) / (r : ℝ) by
        field_simp [hr_pos.ne'], le_div_iff₀ hr_pos, ← sq]
      exact sq_le_two_pow_succ hr
    have hprod := mul_le_mul hratio hexp_le hct_pos.le (le_trans (by positivity) hratio)
    rw [mul_assoc] at hprod; linarith
  let R : ℕ := max 2 (Nat.ceil (I / (1 - Real.exp (-t))) + 1)
  have hRI := hub R (le_max_left _ _)
  have hR_gt : I / (1 - Real.exp (-t)) < (R : ℝ) := by
    have h3 : (Nat.ceil (I / (1 - Real.exp (-t))) : ℝ) + 1 ≤ (R : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (I / (1 - Real.exp (-t))) + 1)
    linarith [Nat.le_ceil (I / (1 - Real.exp (-t)))]
  rw [div_lt_iff₀ hct_pos] at hR_gt; linarith

/-! ### Weak Formulation and Mass Conservation -/

/-- Bounded discrete first differences on $\Omega$ imply at most linear growth in $r + s$. -/
theorem linear_growth_of_bounded_diff {g : ℕ × ℕ → ℝ}
    (hg : ∃ C : ℝ, ∀ p ∈ Omega, |delr g (p.1 + 1, p.2)| ≤ C ∧ |dels g (p.1, p.2 + 1)| ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ p ∈ Omega, |g p| ≤ C' * ((p.1 + p.2 : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := hg
  let M : ℝ := max (max C 0) (max |g (1, 0)| |g (0, 1)|)
  refine ⟨M, le_trans (le_max_right C 0) (le_max_left _ _), ?_⟩
  have hind : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ × ℕ, p.1 + p.2 = n → |g p| ≤ M * (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rintro ⟨r, s⟩ hrs
      rcases (show (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : |g (1, 0)| ≤ M :=
          le_trans (le_max_left |g (1, 0)| |g (0, 1)|) (le_max_right (max C 0) _)
        simpa using h1
      · have h2 : |g (0, 1)| ≤ M :=
          le_trans (le_max_right |g (1, 0)| |g (0, 1)|) (le_max_right (max C 0) _)
        simpa using h2
    | succ k hk ih =>
      rintro ⟨r, s⟩ hrs
      have hCM : C ≤ M := le_trans (le_max_left C 0) (le_max_left _ _)
      by_cases hr : 1 ≤ r
      · have hprev_om : (r - 1, s) ∈ Omega := by simp; omega
        have hstep := (hC (r - 1, s) hprev_om).1
        rw [delr_succ_fst g hprev_om, show (r - 1 + 1, s) = (r, s) by ext <;> simp; omega]
          at hstep
        have htri : |g (r, s)| ≤ |g (r - 1, s)| + |g (r, s) - g (r - 1, s)| := by
          simpa using abs_add_le (g (r - 1, s)) (g (r, s) - g (r - 1, s))
        have hih := ih (r - 1, s) (by omega)
        push_cast; linarith
      · have hr0 : r = 0 := by omega
        subst hr0
        have hprev_om : (0, s - 1) ∈ Omega := by simp; omega
        have hstep := (hC (0, s - 1) hprev_om).2
        rw [dels_succ_snd g hprev_om, show (0, s - 1 + 1) = (0, s) by ext <;> simp; omega]
          at hstep
        have htri : |g (0, s)| ≤ |g (0, s - 1)| + |g (0, s) - g (0, s - 1)| := by
          simpa using abs_add_le (g (0, s - 1)) (g (0, s) - g (0, s - 1))
        have hih := ih (0, s - 1) (by omega)
        push_cast; linarith
  exact fun p hp ↦ hind (p.1 + p.2) hp p rfl

private lemma summable_mul_of_linear_growth {g c : ℕ × ℕ → ℝ} (hc : InXPlus c)
    {C : ℝ} (hg : ∀ p ∈ Omega, |g p| ≤ C * ((p.1 + p.2 : ℕ) : ℝ)) :
    Summable (fun p : Omega ↦ g p.1 * c p.1) :=
  Summable.of_norm_bounded (hc.summable_weighted.mul_left C) fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc.nonneg p.2)]
    linarith [mul_le_mul_of_nonneg_right (hg p.1 p.2) (hc.nonneg p.2)]

private lemma tendsto_sum_omegaLe_of_summable (F : ℕ × ℕ → ℝ)
    (hF : Summable (fun p : Omega ↦ F p.1)) :
    Filter.Tendsto (fun N ↦ ∑ p ∈ omegaLe N, F p) Filter.atTop (nhds (∑' p : Omega, F p.1)) :=
  (hF.hasSum.comp (Filter.tendsto_atTop_finset_of_monotone
    (fun _ _ hMN _ hp ↦ by simp only [mem_omegaSubFinset_iff] at hp ⊢; exact hp.trans hMN)
    fun p ↦ ⟨p.1.1 + p.1.2, by simp⟩)).congr fun N ↦ sum_omegaSubFinset N F

private lemma sum_omegaLe_delr_parts (g J : ℕ × ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    -(∑ p ∈ omegaLe N, g p * delr J p) =
      (∑ q ∈ omegaLe (N - 1), delr g (q.1 + 1, q.2) * J q) - ∑ p ∈ omegaEq N, g p * J p := by
  have hsplit_N : omegaLe N = omegaLe (N - 1) ∪ omegaEq N := by
    ext p; simp only [mem_omegaLe_iff, Finset.mem_union, mem_omegaEq_iff]; omega
  have hdisj : Disjoint (omegaLe (N - 1)) (omegaEq N) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rw [mem_omegaLe_iff] at h1; rw [mem_omegaEq_iff] at h2; omega
  have hexp : ∑ p ∈ omegaLe N, g p * delr J p = (∑ p ∈ omegaLe N, g p * J p) -
      ∑ p ∈ omegaLe N, g p * (if p.1 = 0 then 0 else extOmega J (p.1 - 1, p.2)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [delr_def, extOmega_of_mem (mem_omegaLe_iff.mp hp).1]; ring
  have hshift : ∑ p ∈ omegaLe N, g p * (if p.1 = 0 then 0 else extOmega J (p.1 - 1, p.2)) =
      ∑ q ∈ omegaLe (N - 1), g (q.1 + 1, q.2) * J q := by
    have hzero : ∑ p ∈ omegaLe N, g p * (if p.1 = 0 then 0 else extOmega J (p.1 - 1, p.2)) =
        ∑ p ∈ (omegaLe N).filter (fun p ↦ p.1 ≠ 0 ∧ 1 ≤ p.1 - 1 + p.2), g p * J (p.1 - 1, p.2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : p.1 = 0
      · simp [h1]
      · by_cases h2 : 1 ≤ p.1 - 1 + p.2
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), extOmega_of_mem (p := (p.1 - 1, p.2)) h2,
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, h2⟩ h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), extOmega_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2 h2)]
    rw [hzero]; symm
    exact Finset.sum_bij' (fun q _ ↦ (q.1 + 1, q.2)) (fun p _ ↦ (p.1 - 1, p.2))
      (fun q hq ↦ by
        rw [mem_omegaLe_iff] at hq; simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq]; omega)
      (fun p hp ↦ by simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp ⊢; omega)
      (fun _ _ ↦ by ext <;> simp)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp; ext <;> simp; omega)
      (fun _ _ ↦ rfl)
  have hsum_N : ∑ p ∈ omegaLe N, g p * J p =
      (∑ q ∈ omegaLe (N - 1), g q * J q) + ∑ p ∈ omegaEq N, g p * J p := by
    rw [hsplit_N, Finset.sum_union hdisj]
  have hdiff : ∑ q ∈ omegaLe (N - 1), g (q.1 + 1, q.2) * J q - ∑ q ∈ omegaLe (N - 1), g q * J q =
      ∑ q ∈ omegaLe (N - 1), delr g (q.1 + 1, q.2) * J q := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q hq ↦ by rw [delr_succ_fst g (mem_omegaLe_iff.mp hq).1]; ring
  linarith

private lemma sum_omegaLe_dels_parts (g J : ℕ × ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    -(∑ p ∈ omegaLe N, g p * dels J p) =
      (∑ q ∈ omegaLe (N - 1), dels g (q.1, q.2 + 1) * J q) - ∑ p ∈ omegaEq N, g p * J p := by
  have hsplit_N : omegaLe N = omegaLe (N - 1) ∪ omegaEq N := by
    ext p; simp only [mem_omegaLe_iff, Finset.mem_union, mem_omegaEq_iff]; omega
  have hdisj : Disjoint (omegaLe (N - 1)) (omegaEq N) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rw [mem_omegaLe_iff] at h1; rw [mem_omegaEq_iff] at h2; omega
  have hexp : ∑ p ∈ omegaLe N, g p * dels J p = (∑ p ∈ omegaLe N, g p * J p) -
      ∑ p ∈ omegaLe N, g p * (if p.2 = 0 then 0 else extOmega J (p.1, p.2 - 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [dels_def, extOmega_of_mem (mem_omegaLe_iff.mp hp).1]; ring
  have hshift : ∑ p ∈ omegaLe N, g p * (if p.2 = 0 then 0 else extOmega J (p.1, p.2 - 1)) =
      ∑ q ∈ omegaLe (N - 1), g (q.1, q.2 + 1) * J q := by
    have hzero : ∑ p ∈ omegaLe N, g p * (if p.2 = 0 then 0 else extOmega J (p.1, p.2 - 1)) =
        ∑ p ∈ (omegaLe N).filter (fun p ↦ p.2 ≠ 0 ∧ 1 ≤ p.1 + (p.2 - 1)),
          g p * J (p.1, p.2 - 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : p.2 = 0
      · simp [h1]
      · by_cases h2 : 1 ≤ p.1 + (p.2 - 1)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), extOmega_of_mem (p := (p.1, p.2 - 1)) h2,
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, h2⟩ h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), extOmega_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2 h2)]
    rw [hzero]; symm
    exact Finset.sum_bij' (fun q _ ↦ (q.1, q.2 + 1)) (fun p _ ↦ (p.1, p.2 - 1))
      (fun q hq ↦ by
        rw [mem_omegaLe_iff] at hq; simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq]; omega)
      (fun p hp ↦ by simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp ⊢; omega)
      (fun _ _ ↦ by ext <;> simp)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp; ext <;> simp; omega)
      (fun _ _ ↦ rfl)
  have hsum_N : ∑ p ∈ omegaLe N, g p * J p =
      (∑ q ∈ omegaLe (N - 1), g q * J q) + ∑ p ∈ omegaEq N, g p * J p := by
    rw [hsplit_N, Finset.sum_union hdisj]
  have hdiff : ∑ q ∈ omegaLe (N - 1), g (q.1, q.2 + 1) * J q - ∑ q ∈ omegaLe (N - 1), g q * J q =
      ∑ q ∈ omegaLe (N - 1), dels g (q.1, q.2 + 1) * J q := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q hq ↦ by rw [dels_succ_snd g (mem_omegaLe_iff.mp hq).1]; ring
  linarith

private lemma tendsto_dyadic_avg {u : ℕ → ℝ} {L : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds L)) :
    Filter.Tendsto (fun M : ℕ ↦ (∑ N ∈ Finset.Ico M (2 * M), u N) / (M : ℝ))
      Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε; obtain ⟨K, hK⟩ := hu (ε / 2) (by positivity)
  refine ⟨max K 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hMK : K ≤ M := le_trans (le_max_left _ _) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hcard : (Finset.Ico M (2 * M)).card = M := by simp; omega
  have hsub : (∑ N ∈ Finset.Ico M (2 * M), u N) / (M : ℝ) - L =
      (∑ N ∈ Finset.Ico M (2 * M), (u N - L)) / (M : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, sub_div,
      mul_div_cancel_left₀ L hM_pos.ne']
  rw [Real.dist_eq, hsub, abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]
  calc
    |∑ N ∈ Finset.Ico M (2 * M), (u N - L)|
        ≤ ∑ N ∈ Finset.Ico M (2 * M), |u N - L| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _N ∈ Finset.Ico M (2 * M), (ε / 2) := Finset.sum_le_sum fun N hN ↦
          le_of_lt (by simpa [Real.dist_eq] using hK N (le_trans hMK (Finset.mem_Ico.mp hN).1))
    _ = (M : ℝ) * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ < ε * (M : ℝ) := by nlinarith

private lemma dyadic_weighted_tail_tendsto_zero {W : ℕ × ℕ → ℝ} (hW : ∀ p ∈ Omega, 0 ≤ W p)
    (hsum : Summable (fun p : Omega ↦ W p.1)) :
    Filter.Tendsto (fun M : ℕ ↦ (∑ N ∈ Finset.Ico M (2 * M), (N : ℝ) * ∑ p ∈ omegaEq N, W p) /
      (M : ℝ)) Filter.atTop (nhds 0) := by
  let f : ℕ → ℝ := fun N ↦ if 1 ≤ N then ∑ p ∈ omegaEq N, W p else 0
  have hf_nn : ∀ N, 0 ≤ f N := fun N ↦ by
    dsimp [f]; split_ifs with hN
    · exact Finset.sum_nonneg fun p hp ↦
        hW p (by simp only [mem_Omega_iff]; rw [mem_omegaEq_iff.mp hp]; exact hN)
    · exact le_rfl
  have hsum_f : Summable f := by
    let g : (Σ N : ℕ, {p : ℕ × ℕ // p ∈ omegaEq (N + 1)}) → Omega :=
      fun ⟨_, p⟩ ↦ ⟨p.1, by simp only [mem_Omega_iff]; rw [mem_omegaEq_iff.mp p.2]; omega⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨N₁, p₁⟩ ⟨N₂, p₂⟩ h
      have hp_eq : p₁.1 = p₂.1 := congrArg (fun q : Omega ↦ q.1) h
      have hN1 := mem_omegaEq_iff.mp p₁.2; have hN2 := mem_omegaEq_iff.mp p₂.2
      rw [hp_eq] at hN1; have hN : N₁ = N₂ := by omega
      subst hN; congr 1; exact Subtype.ext hp_eq
    have hsum_succ : Summable (fun N : ℕ ↦ ∑ p ∈ omegaEq (N + 1), W p) :=
      ((hsum.comp_injective hg_inj).sigma).congr fun N ↦ by
        rw [tsum_fintype]
        exact Finset.sum_coe_sort (omegaEq (N + 1)) W
    rw [← summable_nat_add_iff 1]
    exact hsum_succ.congr fun N ↦ by simp [f]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hsum_f.hasSum.tendsto_sum_nat) (ε / 4) (by positivity)
  refine ⟨max K 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hMK : K ≤ M := le_trans (le_max_left _ _) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hcongr : ∑ N ∈ Finset.Ico M (2 * M), (N : ℝ) * ∑ p ∈ omegaEq N, W p =
      ∑ N ∈ Finset.Ico M (2 * M), (N : ℝ) * f N :=
    Finset.sum_congr rfl fun N hN ↦ by simp [f, le_trans hM1 (Finset.mem_Ico.mp hN).1]
  have hle_sum : ∑ N ∈ Finset.Ico M (2 * M), (N : ℝ) * f N ≤
      (2 * (M : ℝ)) * ∑ N ∈ Finset.Ico M (2 * M), f N := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun N hN ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hN).2.le) (hf_nn N)
  have htail_bd : ∑ N ∈ Finset.Ico M (2 * M), f N < ε / 2 := by
    have h1 := hK M hMK; have h2 := hK (2 * M) (by omega)
    rw [Real.dist_eq, abs_lt] at h1 h2
    linarith [Finset.sum_range_add_sum_Ico f (show M ≤ 2 * M by omega)]
  have hnn : 0 ≤ (∑ N ∈ Finset.Ico M (2 * M), (N : ℝ) * f N) / (M : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun N _ ↦ mul_nonneg (Nat.cast_nonneg _) (hf_nn N)) hM_pos.le
  rw [hcongr, Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hsimp : (2 * (M : ℝ) * ∑ N ∈ Finset.Ico M (2 * M), f N) / (M : ℝ) =
      2 * ∑ N ∈ Finset.Ico M (2 * M), f N := by
    field_simp [hM_pos.ne']
  calc
    (∑ N ∈ Finset.Ico M (2 * M), (N : ℝ) * f N) / (M : ℝ)
        ≤ (2 * (M : ℝ) * ∑ N ∈ Finset.Ico M (2 * M), f N) / (M : ℝ) :=
          div_le_div_of_nonneg_right hle_sum hM_pos.le
    _ = 2 * ∑ N ∈ Finset.Ico M (2 * M), f N := hsimp
    _ < ε := by linarith

private lemma tsum_finset_le_tsum_omega {W : ℕ × ℕ → ℝ} (hW : ∀ p ∈ Omega, 0 ≤ W p)
    (hsumW : Summable (fun p : Omega ↦ W p.1)) (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p ∈ Omega) :
    ∑ p ∈ S, W p ≤ ∑' p : Omega, W p.1 := by
  let S' : Finset Omega := S.attach.map ⟨fun q ↦ ⟨q.1, hS q.1 q.2⟩,
    by rintro ⟨p, _⟩ ⟨q, _⟩ h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h⟩
  have heq : ∑ p ∈ S, W p = ∑ p ∈ S', W p.1 := by
    simp only [S', Finset.sum_map]; exact (Finset.sum_attach S W).symm
  rw [heq]; exact hsumW.sum_le_tsum S' fun p _ ↦ hW p.1 p.2

private lemma weak_form_dyadic_step_bound {W JR JS g : ℕ × ℕ → ℝ} {K M_bd C' : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M_bd) (hC' : 0 ≤ C') (hW : ∀ p ∈ Omega, 0 ≤ W p)
    (hsumW : Summable (fun p : Omega ↦ W p.1)) (hflux : ∀ p ∈ Omega, |JR p| + |JS p| ≤ K * W p)
    (hw : ∀ p ∈ Omega, |delr g (p.1 + 1, p.2) - g (1, 0)| ≤ M_bd ∧
      |dels g (p.1, p.2 + 1) - g (0, 1)| ≤ M_bd)
    (hg : ∀ p ∈ Omega, |g p| ≤ C' * ((p.1 + p.2 : ℕ) : ℝ)) (M : ℕ) :
    |(∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
      (∑ q ∈ omegaLe (N - 1),
        ((delr g (q.1 + 1, q.2) - g (1, 0)) * JR q + (dels g (q.1, q.2 + 1) - g (0, 1)) * JS q) -
      g (1, 0) * ((∑' p : Omega, JR p.1) - ∑ q ∈ omegaLe (N - 1), JR q) -
      g (0, 1) * ((∑' p : Omega, JS p.1) - ∑ q ∈ omegaLe (N - 1), JS q) -
      ∑ p ∈ omegaEq N, g p * (JR p + JS p))) / ((M + 1 : ℕ) : ℝ)| ≤
      (M_bd + 2 * |g (1, 0)| + 2 * |g (0, 1)| + 2 * C') * K * ∑' p : Omega, W p.1 := by
  have hsum_abs_le : ∀ J : ℕ × ℕ → ℝ, (∀ p ∈ Omega, |J p| ≤ K * W p) →
      |∑' p : Omega, J p.1| ≤ K * ∑' p : Omega, W p.1 := fun J hJ ↦ by
    have hsn : Summable (fun p : Omega ↦ ‖J p.1‖) := Summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun p ↦ by rw [Real.norm_eq_abs]; exact hJ p.1 p.2)
      (hsumW.mul_left K)
    exact (norm_tsum_le_tsum_norm hsn).trans
      ((hsn.tsum_le_tsum (fun p ↦ by rw [Real.norm_eq_abs]; exact hJ p.1 p.2)
        (hsumW.mul_left K)).trans_eq tsum_mul_left)
  have hfin_abs_le : ∀ (J : ℕ × ℕ → ℝ) (k : ℕ), (∀ p ∈ Omega, |J p| ≤ K * W p) →
      |∑ q ∈ omegaLe k, J q| ≤ K * ∑' p : Omega, W p.1 := by
    intro J k hJ
    calc
      |∑ q ∈ omegaLe k, J q| ≤ ∑ q ∈ omegaLe k, |J q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ omegaLe k, K * W q :=
            Finset.sum_le_sum fun q hq ↦ hJ q (mem_Omega_of_mem_omegaLe hq)
      _ = K * ∑ q ∈ omegaLe k, W q := by rw [← Finset.mul_sum]
      _ ≤ K * ∑' p : Omega, W p.1 := mul_le_mul_of_nonneg_left
            (tsum_finset_le_tsum_omega hW hsumW _ fun _ hq ↦ mem_Omega_of_mem_omegaLe hq) hK
  have hJR_le : ∀ p ∈ Omega, |JR p| ≤ K * W p := fun p hp ↦ by
    linarith [hflux p hp, abs_nonneg (JS p)]
  have hJS_le : ∀ p ∈ Omega, |JS p| ≤ K * W p := fun p hp ↦ by
    linarith [hflux p hp, abs_nonneg (JR p)]
  have hN_bd : ∀ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
      |∑ q ∈ omegaLe (N - 1),
          ((delr g (q.1 + 1, q.2) - g (1, 0)) * JR q + (dels g (q.1, q.2 + 1) - g (0, 1)) * JS q) -
        g (1, 0) * ((∑' p : Omega, JR p.1) - ∑ q ∈ omegaLe (N - 1), JR q) -
        g (0, 1) * ((∑' p : Omega, JS p.1) - ∑ q ∈ omegaLe (N - 1), JS q) -
        ∑ p ∈ omegaEq N, g p * (JR p + JS p)| ≤
        (M_bd + 2 * |g (1, 0)| + 2 * |g (0, 1)|) * K * ∑' p : Omega, W p.1 +
          C' * (N : ℝ) * K * ∑ p ∈ omegaEq N, W p := by
    intro N hN
    have hN1 : 1 ≤ N := le_trans (Nat.succ_pos M) (Finset.mem_Ico.mp hN).1
    have h1 : |∑ q ∈ omegaLe (N - 1), ((delr g (q.1 + 1, q.2) - g (1, 0)) * JR q +
          (dels g (q.1, q.2 + 1) - g (0, 1)) * JS q)| ≤ M_bd * K * ∑' p : Omega, W p.1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun q ↦ M_bd * K * W q) fun q hq ↦ ?_).trans ?_)
      · have hq_om := mem_Omega_of_mem_omegaLe hq
        obtain ⟨hwR, hwS⟩ := hw q hq_om
        have htri := abs_add_le ((delr g (q.1 + 1, q.2) - g (1, 0)) * JR q)
          ((dels g (q.1, q.2 + 1) - g (0, 1)) * JS q)
        rw [abs_mul, abs_mul] at htri
        have hmul := mul_le_mul_of_nonneg_left (hflux q hq_om) hM
        nlinarith [abs_nonneg (JR q), abs_nonneg (JS q)]
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (tsum_finset_le_tsum_omega hW hsumW _ fun _ hq ↦ mem_Omega_of_mem_omegaLe hq)
          (mul_nonneg hM hK)
    have h2 : |g (1, 0) * ((∑' p : Omega, JR p.1) - ∑ q ∈ omegaLe (N - 1), JR q)| ≤
        2 * |g (1, 0)| * K * ∑' p : Omega, W p.1 := by
      rw [abs_mul]
      have hsub := (abs_sub (∑' p : Omega, JR p.1) (∑ q ∈ omegaLe (N - 1), JR q)).trans
        (add_le_add (hsum_abs_le JR hJR_le) (hfin_abs_le JR (N - 1) hJR_le))
      have := mul_le_mul_of_nonneg_left hsub (abs_nonneg (g (1, 0)))
      linarith
    have h3 : |g (0, 1) * ((∑' p : Omega, JS p.1) - ∑ q ∈ omegaLe (N - 1), JS q)| ≤
        2 * |g (0, 1)| * K * ∑' p : Omega, W p.1 := by
      rw [abs_mul]
      have hsub := (abs_sub (∑' p : Omega, JS p.1) (∑ q ∈ omegaLe (N - 1), JS q)).trans
        (add_le_add (hsum_abs_le JS hJS_le) (hfin_abs_le JS (N - 1) hJS_le))
      have := mul_le_mul_of_nonneg_left hsub (abs_nonneg (g (0, 1)))
      linarith
    have h4 : |∑ p ∈ omegaEq N, g p * (JR p + JS p)| ≤ C' * (N : ℝ) * K * ∑ p ∈ omegaEq N, W p := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun p ↦ C' * (N : ℝ) * K * W p) fun p hp ↦ ?_).trans
          (by rw [← Finset.mul_sum]))
      have hp_eq := mem_omegaEq_iff.mp hp
      have hp_om : p ∈ Omega := by rw [mem_Omega_iff, hp_eq]; exact hN1
      rw [abs_mul]
      have hprod := mul_le_mul (by simpa [hp_eq] using hg p hp_om)
        ((abs_add_le (JR p) (JS p)).trans (hflux p hp_om))
        (abs_nonneg _) (mul_nonneg hC' (Nat.cast_nonneg _))
      linarith
    have ha1 := abs_sub
      (∑ q ∈ omegaLe (N - 1), ((delr g (q.1 + 1, q.2) - g (1, 0)) * JR q +
          (dels g (q.1, q.2 + 1) - g (0, 1)) * JS q) -
        g (1, 0) * ((∑' p : Omega, JR p.1) - ∑ q ∈ omegaLe (N - 1), JR q) -
        g (0, 1) * ((∑' p : Omega, JS p.1) - ∑ q ∈ omegaLe (N - 1), JS q))
      (∑ p ∈ omegaEq N, g p * (JR p + JS p))
    have ha2 := abs_sub
      (∑ q ∈ omegaLe (N - 1), ((delr g (q.1 + 1, q.2) - g (1, 0)) * JR q +
          (dels g (q.1, q.2 + 1) - g (0, 1)) * JS q) -
        g (1, 0) * ((∑' p : Omega, JR p.1) - ∑ q ∈ omegaLe (N - 1), JR q))
      (g (0, 1) * ((∑' p : Omega, JS p.1) - ∑ q ∈ omegaLe (N - 1), JS q))
    have ha3 := abs_sub
      (∑ q ∈ omegaLe (N - 1), ((delr g (q.1 + 1, q.2) - g (1, 0)) * JR q +
          (dels g (q.1, q.2 + 1) - g (0, 1)) * JS q))
      (g (1, 0) * ((∑' p : Omega, JR p.1) - ∑ q ∈ omegaLe (N - 1), JR q))
    linarith
  have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hcard : (Finset.Ico (M + 1) (2 * (M + 1))).card = M + 1 := by simp; omega
  have hdisj_eq : ∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)), ∑ p ∈ omegaEq N, W p ≤
      ∑' p : Omega, W p.1 := by
    have hbi : ∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)), ∑ p ∈ omegaEq N, W p =
        ∑ p ∈ (Finset.Ico (M + 1) (2 * (M + 1))).biUnion omegaEq, W p :=
      (Finset.sum_biUnion fun N₁ _ N₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
        hne ((mem_omegaEq_iff.mp h1).symm.trans (mem_omegaEq_iff.mp h2))).symm
    rw [hbi]
    refine tsum_finset_le_tsum_omega hW hsumW _ fun p hp ↦ ?_
    obtain ⟨N, hN, hpN⟩ := Finset.mem_biUnion.mp hp
    rw [mem_Omega_iff, mem_omegaEq_iff.mp hpN]
    exact le_trans (Nat.succ_pos M) (Finset.mem_Ico.mp hN).1
  have htail_avg : (∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
      C' * (N : ℝ) * K * ∑ p ∈ omegaEq N, W p) / ((M + 1 : ℕ) : ℝ) ≤
        2 * C' * K * ∑' p : Omega, W p.1 := by
    have hle : ∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)), C' * (N : ℝ) * K * ∑ p ∈ omegaEq N, W p ≤
        (2 * ((M + 1 : ℕ) : ℝ)) * (C' * K *
          ∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)), ∑ p ∈ omegaEq N, W p) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun N hN ↦ ?_
      have hN_le : (N : ℝ) ≤ 2 * ((M + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp hN).2.le
      have hsn : 0 ≤ ∑ p ∈ omegaEq N, W p := Finset.sum_nonneg fun p hp ↦
        hW p (by rw [mem_Omega_iff, mem_omegaEq_iff.mp hp]
                 exact le_trans (Nat.succ_pos M) (Finset.mem_Ico.mp hN).1)
      have hmul := mul_le_mul_of_nonneg_right hN_le (mul_nonneg (mul_nonneg hC' hK) hsn)
      nlinarith
    have hdiv_eq : (2 * ((M + 1 : ℕ) : ℝ) * (C' * K * ∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
        ∑ p ∈ omegaEq N, W p)) / ((M + 1 : ℕ) : ℝ) = 2 * C' * K *
        ∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)), ∑ p ∈ omegaEq N, W p := by
      field_simp [hM_pos.ne']
    exact (div_le_div_of_nonneg_right hle hM_pos.le).trans
      (hdiv_eq ▸ mul_le_mul_of_nonneg_left hdisj_eq (by positivity))
  rw [abs_div, abs_of_pos hM_pos]
  calc
    _ ≤ (∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
          ((M_bd + 2 * |g (1, 0)| + 2 * |g (0, 1)|) * K * ∑' p : Omega, W p.1 +
            C' * (N : ℝ) * K * ∑ p ∈ omegaEq N, W p)) / ((M + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hN_bd)) hM_pos.le
    _ = (M_bd + 2 * |g (1, 0)| + 2 * |g (0, 1)|) * K * ∑' p : Omega, W p.1 +
          (∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
            C' * (N : ℝ) * K * ∑ p ∈ omegaEq N, W p) / ((M + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, add_div,
          mul_div_cancel_left₀ _ hM_pos.ne']
    _ ≤ (M_bd + 2 * |g (1, 0)| + 2 * |g (0, 1)| + 2 * C') * K * ∑' p : Omega, W p.1 := by linarith

private lemma weak_form_dyadic_lim {W JR JS g : ℕ × ℕ → ℝ} {K M_bd C' : ℝ}
    (hM : 0 ≤ M_bd) (hC' : 0 ≤ C') (hW : ∀ p ∈ Omega, 0 ≤ W p)
    (hsumW : Summable (fun p : Omega ↦ W p.1)) (hflux : ∀ p ∈ Omega, |JR p| + |JS p| ≤ K * W p)
    (hw : ∀ p ∈ Omega, |delr g (p.1 + 1, p.2) - g (1, 0)| ≤ M_bd ∧
      |dels g (p.1, p.2 + 1) - g (0, 1)| ≤ M_bd)
    (hg : ∀ p ∈ Omega, |g p| ≤ C' * ((p.1 + p.2 : ℕ) : ℝ)) :
    Filter.Tendsto (fun M : ℕ ↦ (∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
      (∑ q ∈ omegaLe (N - 1),
        ((delr g (q.1 + 1, q.2) - g (1, 0)) * JR q + (dels g (q.1, q.2 + 1) - g (0, 1)) * JS q) -
      g (1, 0) * ((∑' p : Omega, JR p.1) - ∑ q ∈ omegaLe (N - 1), JR q) -
      g (0, 1) * ((∑' p : Omega, JS p.1) - ∑ q ∈ omegaLe (N - 1), JS q) -
      ∑ p ∈ omegaEq N, g p * (JR p + JS p))) / ((M + 1 : ℕ) : ℝ)) Filter.atTop
      (nhds (∑' p : Omega, ((delr g (p.1.1 + 1, p.1.2) - g (1, 0)) * JR p.1 +
        (dels g (p.1.1, p.1.2 + 1) - g (0, 1)) * JS p.1))) := by
  have hsum_R : Summable (fun p : Omega ↦ JR p.1) := Summable.of_norm_bounded (hsumW.mul_left K)
    fun p ↦ by rw [Real.norm_eq_abs]; linarith [hflux p.1 p.2, abs_nonneg (JS p.1)]
  have hsum_S : Summable (fun p : Omega ↦ JS p.1) := Summable.of_norm_bounded (hsumW.mul_left K)
    fun p ↦ by rw [Real.norm_eq_abs]; linarith [hflux p.1 p.2, abs_nonneg (JR p.1)]
  let mainF : ℕ × ℕ → ℝ := fun q ↦
    (delr g (q.1 + 1, q.2) - g (1, 0)) * JR q + (dels g (q.1, q.2 + 1) - g (0, 1)) * JS q
  have hsum_main : Summable (fun p : Omega ↦ mainF p.1) :=
    Summable.of_norm_bounded (hsumW.mul_left (M_bd * K)) fun p ↦ by
      obtain ⟨hwR, hwS⟩ := hw p.1 p.2
      rw [Real.norm_eq_abs]
      have htri := abs_add_le ((delr g (p.1.1 + 1, p.1.2) - g (1, 0)) * JR p.1)
        ((dels g (p.1.1, p.1.2 + 1) - g (0, 1)) * JS p.1)
      rw [abs_mul, abs_mul] at htri
      have hmul := mul_le_mul_of_nonneg_left (hflux p.1 p.2) hM
      nlinarith [abs_nonneg (JR p.1), abs_nonneg (JS p.1)]
  have hshift : Filter.Tendsto (fun N : ℕ ↦ N - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ ha ↦ by omega⟩
  have hR_tail : Filter.Tendsto
      (fun N : ℕ ↦ g (1, 0) * ((∑' p : Omega, JR p.1) - ∑ q ∈ omegaLe (N - 1), JR q))
      Filter.atTop (nhds 0) := by
    have h1 := ((tendsto_const_nhds (x := ∑' p : Omega, JR p.1)).sub
      ((tendsto_sum_omegaLe_of_summable JR hsum_R).comp hshift)).const_mul (g (1, 0))
    simpa [sub_self, mul_zero] using h1
  have hS_tail : Filter.Tendsto
      (fun N : ℕ ↦ g (0, 1) * ((∑' p : Omega, JS p.1) - ∑ q ∈ omegaLe (N - 1), JS q))
      Filter.atTop (nhds 0) := by
    have h1 := ((tendsto_const_nhds (x := ∑' p : Omega, JS p.1)).sub
      ((tendsto_sum_omegaLe_of_summable JS hsum_S).comp hshift)).const_mul (g (0, 1))
    simpa [sub_self, mul_zero] using h1
  have hA_lim := (((tendsto_sum_omegaLe_of_summable mainF hsum_main).comp hshift).sub hR_tail).sub
    hS_tail
  simp only [sub_zero] at hA_lim
  have hE_avg : Filter.Tendsto (fun M : ℕ ↦
      (∑ N ∈ Finset.Ico M (2 * M), ∑ p ∈ omegaEq N, g p * (JR p + JS p)) / (M : ℝ))
      Filter.atTop (nhds 0) := by
    have hdom := (dyadic_weighted_tail_tendsto_zero hW hsumW).const_mul (C' * K)
    rw [mul_zero] at hdom
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM'
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hM_pos, ← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun N hN ↦ ?_)) hM_pos.le
    have hN1 : 1 ≤ N := le_trans hM' (Finset.mem_Ico.mp hN).1
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p hp ↦ ?_).trans
      (by rw [← Finset.mul_sum, ← Finset.mul_sum]))
    have hp_eq := mem_omegaEq_iff.mp hp
    have hp_om : p ∈ Omega := by rw [mem_Omega_iff, hp_eq]; exact hN1
    rw [abs_mul]
    have hprod := mul_le_mul (by simpa [hp_eq] using hg p hp_om)
      ((abs_add_le (JR p) (JS p)).trans (hflux p hp_om))
      (abs_nonneg _) (mul_nonneg hC' (Nat.cast_nonneg _))
    linarith
  have hfull := (tendsto_dyadic_avg hA_lim).sub hE_avg
  rw [sub_zero] at hfull
  exact (hfull.comp (Filter.tendsto_add_atTop_nat 1)).congr fun M ↦ by
    simp only [Function.comp_apply, mainF, Finset.sum_sub_distrib, sub_div]

/-- Weak integral formulation for any mild solution and any test sequence $g$ with
bounded discrete first differences $\Delta_r g_{r+1,s}$ and $\Delta_s g_{r,s+1}$. -/
theorem mcBD_weak_form {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞}
    {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ}
    (hSol : IsMildSolution a aDot b bDot T c0 c)
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    {g : ℕ × ℕ → ℝ}
    (hg : ∃ C : ℝ, ∀ p ∈ Omega, |delr g (p.1 + 1, p.2)| ≤ C ∧ |dels g (p.1, p.2 + 1)| ≤ C)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ∈ timeDom T) :
    ∑' p : Omega, g p.1 * c t₂ p.1 - ∑' p : Omega, g p.1 * c t₁ p.1 =
      ∫ τ in t₁..t₂, ∑' p : Omega,
        ((delr g (p.1.1 + 1, p.1.2) - g (1, 0)) * fluxR a b (c τ) p.1 +
          (dels g (p.1.1, p.1.2 + 1) - g (0, 1)) * fluxS aDot bDot (c τ) p.1) := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨C', hC'0, hC'⟩ := linear_growth_of_bounded_diff ⟨C, hC⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (1, 0) one_zero_mem_Omega).1
  let M_bd : ℝ := max (C + |g (1, 0)|) (C + |g (0, 1)|)
  have hM0 : 0 ≤ M_bd := le_trans (add_nonneg hC0 (abs_nonneg _)) (le_max_left _ _)
  have hw : ∀ p ∈ Omega,
      |delr g (p.1 + 1, p.2) - g (1, 0)| ≤ M_bd ∧ |dels g (p.1, p.2 + 1) - g (0, 1)| ≤ M_bd :=
    fun p hp ↦ ⟨((abs_sub _ _).trans (by linarith [(hC p hp).1])).trans (le_max_left _ _),
      ((abs_sub _ _).trans (by linarith [(hC p hp).2])).trans (le_max_right _ _)⟩
  have ht₁_dom : t₁ ∈ timeDom T := Icc_subset_timeDom ht₂ ⟨ht₁, ht₁₂⟩
  have hsub2 := Icc_subset_timeDom ht₂
  have hsub12 : Set.Icc t₁ t₂ ⊆ timeDom T := (Set.Icc_subset_Icc_left ht₁).trans hsub2
  have hlim_lhs := tendsto_dyadic_avg ((tendsto_sum_omegaLe_of_summable (fun p ↦ g p * c t₂ p)
    (summable_mul_of_linear_growth (hSol.2.1 t₂ ht₂) hC')).sub
    (tendsto_sum_omegaLe_of_summable (fun p ↦ g p * c t₁ p)
      (summable_mul_of_linear_growth (hSol.2.1 t₁ ht₁_dom) hC')))
  have hIntR := hSol.integrableOn_fluxR_tsum hRates ht₂
  have hIntS := hSol.integrableOn_fluxS_tsum hRates ht₂
  have hdiff_sub : ∀ f : ℝ → ℝ, MeasureTheory.IntegrableOn f (Set.Icc 0 t₂) MeasureTheory.volume →
      (∫ τ in (0 : ℝ)..t₂, f τ) - ∫ τ in (0 : ℝ)..t₁, f τ = ∫ τ in t₁..t₂, f τ := fun f hf ↦
    intervalIntegral.integral_interval_sub_left
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₂.1).mpr hf)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₁).mpr
        (hf.mono_set (Set.Icc_subset_Icc_right ht₁₂)))
  have hmild_t₁ := hSol.2.2.2.2.2.2 t₁ ht₁_dom
  have hmild_t₂ := hSol.2.2.2.2.2.2 t₂ ht₂
  have hdiff_10 : c t₂ (1, 0) - c t₁ (1, 0) =
      -∫ τ in t₁..t₂, (fluxR a b (c τ) (1, 0) + fluxS aDot bDot (c τ) (1, 0) +
        ∑' p : Omega, fluxR a b (c τ) p.1) := by
    have hI : MeasureTheory.IntegrableOn
        (fun τ ↦ fluxR a b (c τ) (1, 0) + fluxS aDot bDot (c τ) (1, 0) +
          ∑' p : Omega, fluxR a b (c τ) p.1) (Set.Icc 0 t₂) MeasureTheory.volume :=
      (((continuousOn_fluxR a b hSol.2.2.2.1 one_zero_mem_Omega).mono hsub2).integrableOn_Icc.add
        (((continuousOn_fluxS aDot bDot hSol.2.2.2.1 one_zero_mem_Omega).mono
          hsub2).integrableOn_Icc)).add hIntR
    have hs := hdiff_sub _ hI
    rw [hmild_t₂.1, hmild_t₁.1]
    linarith [hs]
  have hdiff_01 : c t₂ (0, 1) - c t₁ (0, 1) =
      -∫ τ in t₁..t₂, (fluxR a b (c τ) (0, 1) + fluxS aDot bDot (c τ) (0, 1) +
        ∑' p : Omega, fluxS aDot bDot (c τ) p.1) := by
    have hI : MeasureTheory.IntegrableOn
        (fun τ ↦ fluxR a b (c τ) (0, 1) + fluxS aDot bDot (c τ) (0, 1) +
          ∑' p : Omega, fluxS aDot bDot (c τ) p.1) (Set.Icc 0 t₂) MeasureTheory.volume :=
      (((continuousOn_fluxR a b hSol.2.2.2.1 zero_one_mem_Omega).mono hsub2).integrableOn_Icc.add
        (((continuousOn_fluxS aDot bDot hSol.2.2.2.1 zero_one_mem_Omega).mono
          hsub2).integrableOn_Icc)).add hIntS
    have hs := hdiff_sub _ hI
    rw [hmild_t₂.2.1, hmild_t₁.2.1]
    linarith [hs]
  have hdiff_ge2 : ∀ p : ℕ × ℕ, 2 ≤ p.1 + p.2 → c t₂ p - c t₁ p =
      -∫ τ in t₁..t₂, (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p) := fun p hp ↦ by
    have hI : MeasureTheory.IntegrableOn
        (fun τ ↦ delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p)
        (Set.Icc 0 t₂) MeasureTheory.volume :=
      ((continuousOn_cluster_rhs a aDot b bDot hSol.2.2.2.1 p).mono hsub2).integrableOn_Icc
    have hs := hdiff_sub _ hI
    rw [hmild_t₂.2.2 p hp, hmild_t₁.2.2 p hp]
    linarith [hs]
  have hInt_fluxR_12 : IntervalIntegrable (fun τ ↦ ∑' p : Omega, fluxR a b (c τ) p.1)
      MeasureTheory.volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂).mpr
      (hIntR.mono_set (Set.Icc_subset_Icc_left ht₁))
  have hInt_fluxS_12 : IntervalIntegrable (fun τ ↦ ∑' p : Omega, fluxS aDot bDot (c τ) p.1)
      MeasureTheory.volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂).mpr
      (hIntS.mono_set (Set.Icc_subset_Icc_left ht₁))
  let F : ℕ → ℝ → ℝ := fun N τ ↦
    ∑ q ∈ omegaLe (N - 1),
      ((delr g (q.1 + 1, q.2) - g (1, 0)) * fluxR a b (c τ) q +
        (dels g (q.1, q.2 + 1) - g (0, 1)) * fluxS aDot bDot (c τ) q) -
    g (1, 0) * ((∑' p : Omega, fluxR a b (c τ) p.1) - ∑ q ∈ omegaLe (N - 1), fluxR a b (c τ) q) -
    g (0, 1) * ((∑' p : Omega, fluxS aDot bDot (c τ) p.1) -
      ∑ q ∈ omegaLe (N - 1), fluxS aDot bDot (c τ) q) -
    ∑ p ∈ omegaEq N, g p * (fluxR a b (c τ) p + fluxS aDot bDot (c τ) p)
  have h_finite_id : ∀ N : ℕ, 1 ≤ N →
      ∑ p ∈ omegaLe N, g p * c t₂ p - ∑ p ∈ omegaLe N, g p * c t₁ p = ∫ τ in t₁..t₂, F N τ := by
    intro N hN
    rw [← Finset.sum_sub_distrib]
    have hterm_eq : ∀ p ∈ omegaLe N, g p * c t₂ p - g p * c t₁ p =
        -∫ τ in t₁..t₂, (g p * (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p) +
            (if p = (1, 0) then g (1, 0) * ∑' q : Omega, fluxR a b (c τ) q.1 else 0) +
            (if p = (0, 1) then g (0, 1) * ∑' q : Omega, fluxS aDot bDot (c τ) q.1 else 0)) := by
      intro p hp; rw [← mul_sub]
      by_cases hp10 : p = (1, 0)
      · subst hp10
        simp only [↓reduceIte, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_self, add_zero]
        rw [hdiff_10, mul_neg, ← intervalIntegral.integral_const_mul]
        congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [delr_one_zero, dels_zero_snd_of_pos _ (by omega)]; ring
      · by_cases hp01 : p = (0, 1)
        · subst hp01
          simp only [↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, add_zero]
          rw [hdiff_01, mul_neg, ← intervalIntegral.integral_const_mul]
          congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [delr_zero_fst_of_pos _ (by omega), dels_zero_one]; ring
        · have hp2 : 2 ≤ p.1 + p.2 := by
            have := (mem_omegaLe_iff.mp hp).1
            by_contra hlt
            rcases (show (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 1) by omega) with
              ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact hp10 (Prod.ext h1' h2')
            · exact hp01 (Prod.ext h1' h2')
          simp only [hp10, hp01, ↓reduceIte, add_zero]
          rw [hdiff_ge2 p hp2, mul_neg, ← intervalIntegral.integral_const_mul]
    have hInt_term : ∀ p ∈ omegaLe N, IntervalIntegrable (fun τ ↦
        g p * (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p) +
          (if p = (1, 0) then g (1, 0) * ∑' q : Omega, fluxR a b (c τ) q.1 else 0) +
          (if p = (0, 1) then g (0, 1) * ∑' q : Omega, fluxS aDot bDot (c τ) q.1 else 0))
        MeasureTheory.volume t₁ t₂ := fun p _ ↦
      ((((continuousOn_cluster_rhs a aDot b bDot hSol.2.2.2.1 p).mono
          hsub12).intervalIntegrable_of_Icc ht₁₂).const_mul (g p) |>.add
        (by
          by_cases h : p = (1, 0)
          · simp only [h, ↓reduceIte]; exact hInt_fluxR_12.const_mul _
          · simp only [h, ↓reduceIte]; exact intervalIntegrable_const)).add
        (by
          by_cases h : p = (0, 1)
          · simp only [h, ↓reduceIte]; exact hInt_fluxS_12.const_mul _
          · simp only [h, ↓reduceIte]; exact intervalIntegrable_const)
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_neg_distrib,
      ← intervalIntegral.integral_finsetSum hInt_term, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have h10_mem : (1, 0) ∈ omegaLe N := by simp [hN]
    have h01_mem : (0, 1) ∈ omegaLe N := by simp [hN]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd h10_mem h), Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd h01_mem h)]
    have hsplit_del :
        ∑ p ∈ omegaLe N, g p * (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p) =
          ∑ p ∈ omegaLe N, g p * delr (fluxR a b (c τ)) p +
            ∑ p ∈ omegaLe N, g p * dels (fluxS aDot bDot (c τ)) p := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [neg_add, neg_add, hsplit_del, neg_add, sum_omegaLe_delr_parts g _ N hN,
      sum_omegaLe_dels_parts g _ N hN]
    dsimp only [F]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_mul, mul_add, ← Finset.mul_sum]
    ring
  have hF_int : ∀ N : ℕ, 1 ≤ N → IntervalIntegrable (F N) MeasureTheory.volume t₁ t₂ := by
    intro N hN
    have hcont_sum : ∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, p ∈ Omega) →
        ∀ w1 w2 : ℕ × ℕ → ℝ, IntervalIntegrable
          (fun τ ↦ ∑ p ∈ S, (w1 p * fluxR a b (c τ) p + w2 p * fluxS aDot bDot (c τ) p))
          MeasureTheory.volume t₁ t₂ := fun S hS w1 w2 ↦
      (continuousOn_finsetSum S fun p hp ↦
        (continuousOn_const.mul (continuousOn_fluxR a b hSol.2.2.2.1 (hS p hp))).add
          (continuousOn_const.mul (continuousOn_fluxS aDot bDot hSol.2.2.2.1 (hS p hp)))).mono
        hsub12 |>.intervalIntegrable_of_Icc ht₁₂
    have h1 := hcont_sum (omegaLe (N - 1)) (fun _ hp ↦ mem_Omega_of_mem_omegaLe hp)
      (fun q ↦ delr g (q.1 + 1, q.2) - g (1, 0)) (fun q ↦ dels g (q.1, q.2 + 1) - g (0, 1))
    have h2 : IntervalIntegrable (fun τ ↦ ∑ q ∈ omegaLe (N - 1), fluxR a b (c τ) q)
        MeasureTheory.volume t₁ t₂ := by
      simpa using hcont_sum (omegaLe (N - 1)) (fun _ hp ↦ mem_Omega_of_mem_omegaLe hp)
        (fun _ ↦ 1) (fun _ ↦ 0)
    have h3 : IntervalIntegrable (fun τ ↦ ∑ q ∈ omegaLe (N - 1), fluxS aDot bDot (c τ) q)
        MeasureTheory.volume t₁ t₂ := by
      simpa using hcont_sum (omegaLe (N - 1)) (fun _ hp ↦ mem_Omega_of_mem_omegaLe hp)
        (fun _ ↦ 0) (fun _ ↦ 1)
    have h4 : IntervalIntegrable (fun τ ↦ ∑ p ∈ omegaEq N, g p * (fluxR a b (c τ) p +
        fluxS aDot bDot (c τ) p)) MeasureTheory.volume t₁ t₂ := by
      simpa [mul_add] using hcont_sum (omegaEq N)
        (fun p hp ↦ by rw [mem_Omega_iff, mem_omegaEq_iff.mp hp]; exact hN) g g
    exact ((h1.sub ((hInt_fluxR_12.sub h2).const_mul _)).sub
      ((hInt_fluxS_12.sub h3).const_mul _)).sub h4
  let G_avg : ℕ → ℝ → ℝ := fun M τ ↦ (∑ N ∈ Finset.Ico M (2 * M), F N τ) / (M : ℝ)
  have h_avg_eq : ∀ M : ℕ, 1 ≤ M → (∑ N ∈ Finset.Ico M (2 * M),
      (∑ p ∈ omegaLe N, g p * c t₂ p - ∑ p ∈ omegaLe N, g p * c t₁ p)) / (M : ℝ) =
        ∫ τ in t₁..t₂, G_avg M τ := fun M hM ↦ by
    rw [Finset.sum_congr rfl fun N hN ↦ h_finite_id N (le_trans hM (Finset.mem_Ico.mp hN).1),
      ← intervalIntegral.integral_finsetSum (fun N hN ↦
        hF_int N (le_trans hM (Finset.mem_Ico.mp hN).1)), ← intervalIntegral.integral_div]
  obtain ⟨B, hB⟩ := hSol.2.2.2.2.1
  obtain ⟨haeSumW2, hIntW2⟩ := hSol.2.2.2.2.2.1 t₂ ht₂
  let W : ℝ → ℕ × ℕ → ℝ := fun τ p ↦
    (a p + aDot p) * c τ p + b (p.1 + 1, p.2) * c τ (p.1 + 1, p.2) +
      bDot (p.1, p.2 + 1) * c τ (p.1, p.2 + 1)
  have hW_nn : ∀ τ ∈ Set.Icc t₁ t₂, ∀ p ∈ Omega, 0 ≤ W τ p := fun τ hτ p hp ↦ by
    obtain ⟨ha, haDot, hb, hbDot⟩ := hRates p hp
    have hcτ := hSol.2.1 τ (hsub12 hτ)
    exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg ha haDot) (hcτ.nonneg hp))
      (mul_nonneg hb (hcτ.nonneg (succ_fst_mem_Omega p))))
      (mul_nonneg hbDot (hcτ.nonneg (succ_snd_mem_Omega p)))
  let bound : ℝ → ℝ := fun τ ↦
    (M_bd + 2 * |g (1, 0)| + 2 * |g (0, 1)| + 2 * C') * (2 * max B 1) * ∑' p : Omega, W τ p.1
  have h_Ioc_sub : Set.Ioc t₁ t₂ ⊆ Set.Icc t₁ t₂ := Set.Ioc_subset_Icc_self
  have haeSumW_oc : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Ioc t₁ t₂)),
      Summable (fun p : Omega ↦ W τ p.1) :=
    MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono
      (h_Ioc_sub.trans (Set.Icc_subset_Icc_left ht₁)) le_rfl) haeSumW2
  have hmem_Ioc : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Ioc t₁ t₂)), τ ∈ Set.Ioc t₁ t₂ :=
    MeasureTheory.ae_restrict_mem measurableSet_Ioc
  have hF_meas : ∀ M : ℕ, MeasureTheory.AEStronglyMeasurable (G_avg (M + 1))
      (MeasureTheory.volume.restrict (Set.Ioc t₁ t₂)) := fun M ↦ by
    have hI : IntervalIntegrable (G_avg (M + 1)) MeasureTheory.volume t₁ t₂ :=
      ((IntervalIntegrable.sum (Finset.Ico (M + 1) (2 * (M + 1))) fun N hN ↦
        hF_int N (le_trans (Nat.succ_pos M) (Finset.mem_Ico.mp hN).1)).div_const
        ((M + 1 : ℕ) : ℝ)).congr fun τ _ ↦ by simp [G_avg]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁₂).mp hI |>.1
  have hF_bound : ∀ M : ℕ, ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Ioc t₁ t₂)),
      ‖G_avg (M + 1) τ‖ ≤ bound τ := fun M ↦ by
    filter_upwards [haeSumW_oc, hmem_Ioc] with τ hsumW hτ
    have hτ_cc := h_Ioc_sub hτ; rw [Real.norm_eq_abs]
    exact weak_form_dyadic_step_bound (by positivity) hM0 hC'0 (hW_nn τ hτ_cc) hsumW
      (fun _ hp ↦ flux_abs_bound (hSol.2.1 τ (hsub12 hτ_cc)) (hB τ (hsub12 hτ_cc)) hRates hp)
      hw hC' M
  have hF_lim : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Ioc t₁ t₂)),
      Filter.Tendsto (fun M : ℕ ↦ G_avg (M + 1) τ) Filter.atTop
        (nhds (∑' p : Omega, ((delr g (p.1.1 + 1, p.1.2) - g (1, 0)) * fluxR a b (c τ) p.1 +
            (dels g (p.1.1, p.1.2 + 1) - g (0, 1)) * fluxS aDot bDot (c τ) p.1))) := by
    filter_upwards [haeSumW_oc, hmem_Ioc] with τ hsumW hτ
    have hτ_cc := h_Ioc_sub hτ
    exact weak_form_dyadic_lim hM0 hC'0 (hW_nn τ hτ_cc) hsumW
      (fun _ hp ↦ flux_abs_bound (hSol.2.1 τ (hsub12 hτ_cc)) (hB τ (hsub12 hτ_cc)) hRates hp)
      hw hC'
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas
    ((hIntW2.mono_set (h_Ioc_sub.trans (Set.Icc_subset_Icc_left ht₁))).const_mul _) hF_bound hF_lim
  have hRHS_lim : Filter.Tendsto (fun M : ℕ ↦ ∫ τ in t₁..t₂, G_avg (M + 1) τ) Filter.atTop
      (nhds (∫ τ in t₁..t₂, ∑' p : Omega,
        ((delr g (p.1.1 + 1, p.1.2) - g (1, 0)) * fluxR a b (c τ) p.1 +
          (dels g (p.1.1, p.1.2 + 1) - g (0, 1)) * fluxS aDot bDot (c τ) p.1))) := by
    simpa only [intervalIntegral.integral_of_le ht₁₂] using hdct
  exact tendsto_nhds_unique ((hlim_lhs.comp (Filter.tendsto_add_atTop_nat 1)).congr fun M ↦
    h_avg_eq (M + 1) (Nat.succ_pos M)) hRHS_lim

/-- **Type I mass conservation**: every mild solution with non-negative reaction rates conserves
Type I mass $\rho(c(t)) = \rho(c^0)$ for all $t \in [0, T)$. -/
theorem typeIMass_eq_of_isMildSolution {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞}
    {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ} (hSol : IsMildSolution a aDot b bDot T c0 c)
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    {t : ℝ} (ht : t ∈ timeDom T) : typeIMass (c t) = typeIMass c0 := by
  have hg : ∃ C : ℝ, ∀ p ∈ Omega,
      |delr (fun q : ℕ × ℕ ↦ (q.1 : ℝ)) (p.1 + 1, p.2)| ≤ C ∧
      |dels (fun q : ℕ × ℕ ↦ (q.1 : ℝ)) (p.1, p.2 + 1)| ≤ C :=
    ⟨1, fun p hp ↦ by rw [delr_succ_fst _ hp, dels_succ_snd _ hp]; push_cast; norm_num⟩
  have hweak := mcBD_weak_form hSol hRates hg le_rfl ht.1 ht
  have h0 : ∀ τ, ∑' p : Omega,
      ((delr (fun q : ℕ × ℕ ↦ (q.1 : ℝ)) (p.1.1 + 1, p.1.2) -
          ((fun q : ℕ × ℕ ↦ (q.1 : ℝ)) (1, 0))) * fluxR a b (c τ) p.1 +
        (dels (fun q : ℕ × ℕ ↦ (q.1 : ℝ)) (p.1.1, p.1.2 + 1) -
          ((fun q : ℕ × ℕ ↦ (q.1 : ℝ)) (0, 1))) * fluxS aDot bDot (c τ) p.1) = 0 := fun τ ↦
    (tsum_congr fun p ↦ by rw [delr_succ_fst _ p.2, dels_succ_snd _ p.2]; push_cast; ring).trans
      tsum_zero
  have hinit : ∑' p : Omega, (p.1.1 : ℝ) * c 0 p.1 = typeIMass c0 :=
    tsum_congr fun p ↦ by rw [hSol.2.2.1 p.1 p.2]
  simp_rw [h0, intervalIntegral.integral_zero] at hweak
  rw [hinit] at hweak
  exact sub_eq_zero.mp hweak

/-- **Type II mass conservation**: every mild solution with non-negative reaction rates conserves
Type II mass $\sigma(c(t)) = \sigma(c^0)$ for all $t \in [0, T)$. -/
theorem typeIIMass_eq_of_isMildSolution {a aDot b bDot : ℕ × ℕ → ℝ} {T : ℝ≥0∞}
    {c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ} (hSol : IsMildSolution a aDot b bDot T c0 c)
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    {t : ℝ} (ht : t ∈ timeDom T) : typeIIMass (c t) = typeIIMass c0 := by
  have hg : ∃ C : ℝ, ∀ p ∈ Omega,
      |delr (fun q : ℕ × ℕ ↦ (q.2 : ℝ)) (p.1 + 1, p.2)| ≤ C ∧
      |dels (fun q : ℕ × ℕ ↦ (q.2 : ℝ)) (p.1, p.2 + 1)| ≤ C :=
    ⟨1, fun p hp ↦ by rw [delr_succ_fst _ hp, dels_succ_snd _ hp]; push_cast; norm_num⟩
  have hweak := mcBD_weak_form hSol hRates hg le_rfl ht.1 ht
  have h0 : ∀ τ, ∑' p : Omega,
      ((delr (fun q : ℕ × ℕ ↦ (q.2 : ℝ)) (p.1.1 + 1, p.1.2) -
          ((fun q : ℕ × ℕ ↦ (q.2 : ℝ)) (1, 0))) * fluxR a b (c τ) p.1 +
        (dels (fun q : ℕ × ℕ ↦ (q.2 : ℝ)) (p.1.1, p.1.2 + 1) -
          ((fun q : ℕ × ℕ ↦ (q.2 : ℝ)) (0, 1))) * fluxS aDot bDot (c τ) p.1) = 0 := fun τ ↦
    (tsum_congr fun p ↦ by rw [delr_succ_fst _ p.2, dels_succ_snd _ p.2]; push_cast; ring).trans
      tsum_zero
  have hinit : ∑' p : Omega, (p.1.2 : ℝ) * c 0 p.1 = typeIIMass c0 :=
    tsum_congr fun p ↦ by rw [hSol.2.2.1 p.1 p.2]
  simp_rw [h0, intervalIntegral.integral_zero] at hweak
  rw [hinit] at hweak
  exact sub_eq_zero.mp hweak

end Papers.arxiv_2609_29891
