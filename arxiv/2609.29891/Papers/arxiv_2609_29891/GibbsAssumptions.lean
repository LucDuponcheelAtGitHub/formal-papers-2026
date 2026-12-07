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

public import Papers.arxiv_2609_29891.LaplaceMethod

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Composition, Asymptotic Rate, and Localization for Gibbs Potentials

This module defines the critical composition $\xi_{\mathrm{crit}}(z, w)$ maximizing the binding
energy $G_{z,w}(\xi) = \xi \ln z + (1 - \xi) \ln w + \Phi(\xi)$ on $[0, 1]$, defines the
asymptotic level growth rate $m_\infty(z, w)$, establishes the equivalence with the linear Gibbs
formula $z \xi_{\mathrm{crit}} \varphi(\xi_{\mathrm{crit}}) + w (1 - \xi_{\mathrm{crit}})
\psi(\xi_{\mathrm{crit}})$ (Claim 5 of Proposition 3.5), and proves the uniform localization of
level maximizers $r_m(n), r^m(n)$ around $\xi_{\mathrm{crit}}(z, w)$ (Claim 4 of Proposition 3.5)
for Jens Scholten, *Long Time Behaviour of the Two-Component Becker--Döring System*,
`arXiv:2609.29891v2`.

## Main declarations

* `xiCrit`, `xiCrit_def`, `xiCrit_spec`: critical composition $\xi_{\mathrm{crit}}(z, w) \in [0, 1]$
  and its three-case and unique binding-energy maximizer characterization.
* `gibbsRateLimit`, `gibbsRateLimit_def`, `gibbsRateLimit_eq_exp_bindingEnergy`,
  `gibbsRateLimit_eq_linear`, `gibbsRateLimit_pos`, `exists_bounds_gibbsRateLimit`: asymptotic
  growth rate $m_\infty(z, w)$ and its binding-energy and linear Gibbs representations.
* `rMax_localization_uniform`, `rMax_localization`, `rMaxRight_localization_uniform`: uniform
  quantitative localization of $r_m(n), r^m(n)$ around $\xi_{\mathrm{crit}}(z, w)$.

## Source correspondence

* Critical composition $\xi_{\mathrm{crit}}$ and binding-energy maximization:
  `propositions/mainAssumptions.tex`, `proofs/mainAssumptions.tex` lines 63--64 and 122--130.
* Localization of $r_m(n)$ and $r^m(n)$ around $\xi_{\mathrm{crit}}$:
  `proofs/mainAssumptions.tex` lines 102--118, 144--145, cited in
  `proofs/massConcentrationOnCritDirection.tex` lines 3--6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29891

/-! ### Critical Composition and Binding-Energy Maximization -/

/-- Critical composition $\xi_{\mathrm{crit}}(z, w) \in [0, 1]$ maximizing the binding energy
$G_{z,w}(\xi) = \xi \ln z + (1 - \xi) \ln w + \Phi(\xi)$ on $[0, 1]$. -/
@[expose]
noncomputable def xiCrit (Φ : ℝ → ℝ) (z w : ℝ) : ℝ :=
  if z ≤ 0 then 0
  else if w ≤ 0 then 1
  else @ite ℝ (∀ ξ ∈ Set.Ioo (0 : ℝ) 1, w * psiGibbs Φ ξ ≤ z * phiGibbs Φ ξ)
    (Classical.propDecidable _) 1
    (@ite ℝ (∀ ξ ∈ Set.Ioo (0 : ℝ) 1, z * phiGibbs Φ ξ ≤ w * psiGibbs Φ ξ)
      (Classical.propDecidable _) 0
      (@dite ℝ (∃ ξ ∈ Set.Ioo (0 : ℝ) 1, z * phiGibbs Φ ξ = w * psiGibbs Φ ξ)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)))

lemma xiCrit_def (Φ : ℝ → ℝ) (z w : ℝ) :
    xiCrit Φ z w =
      if z ≤ 0 then 0
      else if w ≤ 0 then 1
      else @ite ℝ (∀ ξ ∈ Set.Ioo (0 : ℝ) 1, w * psiGibbs Φ ξ ≤ z * phiGibbs Φ ξ)
        (Classical.propDecidable _) 1
        (@ite ℝ (∀ ξ ∈ Set.Ioo (0 : ℝ) 1, z * phiGibbs Φ ξ ≤ w * psiGibbs Φ ξ)
          (Classical.propDecidable _) 0
          (@dite ℝ (∃ ξ ∈ Set.Ioo (0 : ℝ) 1, z * phiGibbs Φ ξ = w * psiGibbs Φ ξ)
            (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0))) := rfl

lemma xiCrit_of_z_nonpos (Φ : ℝ → ℝ) {z w : ℝ} (hz : z ≤ 0) : xiCrit Φ z w = 0 := by
  rw [xiCrit_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]

lemma xiCrit_of_w_nonpos (Φ : ℝ → ℝ) {z w : ℝ} (hz : 0 < z) (hw : w ≤ 0) : xiCrit Φ z w = 1 := by
  rw [xiCrit_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz),
    ite_eq_left_iff.mpr fun h ↦ absurd hw h]

private lemma bindingEnergy_hasDerivAt {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (bindingEnergy Φ z w) (Real.log z - Real.log w + deriv Φ ξ) ξ := by
  obtain ⟨_, hC2, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have hΦ := ((hC2.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt (by norm_num)).hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log z) (1 * Real.log z) ξ :=
    (hasDerivAt_id ξ).mul_const (Real.log z)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log w) ((-1) * Real.log w) ξ := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) ξ := by
      have h := (hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id ξ)
      rw [zero_sub] at h; exact h
    exact hsub.mul_const (Real.log w)
  have htot := (h1.add h2).add hΦ
  convert htot using 1
  · ext t; simp [bindingEnergy_apply]
  · ring

private lemma bindingEnergy_continuousOn {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) (z w : ℝ) :
    ContinuousOn (bindingEnergy Φ z w) (Set.Icc 0 1) := by
  obtain ⟨_, _, hCont, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  have heq : bindingEnergy Φ z w = fun ξ ↦ ξ * Real.log z + (1 - ξ) * Real.log w + Φ ξ := by
    ext ξ; exact bindingEnergy_apply Φ z w ξ
  rw [heq]
  exact ((continuousOn_id.mul continuousOn_const).add
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).add hCont

private lemma bindingEnergy_deriv_eq_log_ratio {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w ξ : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (bindingEnergy Φ z w) ξ = Real.log (z * phiGibbs Φ ξ / (w * psiGibbs Φ ξ)) := by
  rw [(bindingEnergy_hasDerivAt hG hξ).deriv]
  have hratio : z * phiGibbs Φ ξ / (w * psiGibbs Φ ξ) = (z / w) * Real.exp (deriv Φ ξ) := by
    rw [← phiGibbs_div_psiGibbs Φ hξ]; ring
  rw [hratio, Real.log_mul (div_pos hz hw).ne' (Real.exp_pos _).ne',
    Real.log_div hz.ne' hw.ne', Real.log_exp]

private lemma strictMonoOn_bindingEnergy_of_ge {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (hge : ∀ ξ ∈ Set.Ioo a b, 0 < deriv (bindingEnergy Φ z w) ξ) :
    StrictMonoOn (bindingEnergy Φ z w) (Set.Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    ((bindingEnergy_continuousOn hG z w).mono fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans hb⟩) ?_
  intro x hx
  rw [interior_Icc] at hx
  exact hge x hx

private lemma strictAntiOn_bindingEnergy_of_le {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (hle : ∀ ξ ∈ Set.Ioo a b, deriv (bindingEnergy Φ z w) ξ < 0) :
    StrictAntiOn (bindingEnergy Φ z w) (Set.Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    ((bindingEnergy_continuousOn hG z w).mono fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans hb⟩) ?_
  intro x hx
  rw [interior_Icc] at hx
  exact hle x hx

/-- Characterization of `xiCrit Φ z w` for $z > 0, w > 0$: it lies in $[0, 1]$, uniquely maximizes
$G_{z,w}$ on $[0, 1]$, and satisfies the three-case chemical-potential sign conditions. -/
theorem xiCrit_spec {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    let ξc := xiCrit Φ z w
    ξc ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, ξ ≠ ξc → bindingEnergy Φ z w ξ < bindingEnergy Φ z w ξc) ∧
      (ξc = 1 → ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, w * psiGibbs Φ ξ ≤ z * phiGibbs Φ ξ) ∧
      (ξc = 0 → ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, z * phiGibbs Φ ξ ≤ w * psiGibbs Φ ξ) ∧
      (ξc ∈ Set.Ioo (0 : ℝ) 1 → z * phiGibbs Φ ξc = w * psiGibbs Φ ξc) := by
  intro ξc
  obtain ⟨hφ_anti, hψ_mono⟩ := hG.strictAntiOn_phiGibbs_and_strictMonoOn_psiGibbs
  have hF_anti : StrictAntiOn (fun ξ ↦ z * phiGibbs Φ ξ - w * psiGibbs Φ ξ) (Set.Ioo 0 1) := by
    intro a ha b hb hab
    have h1 : phiGibbs Φ b < phiGibbs Φ a := hφ_anti ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ hab
    have h2 : psiGibbs Φ a < psiGibbs Φ b := hψ_mono ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab
    nlinarith
  have hF_cont : ContinuousOn (fun ξ ↦ z * phiGibbs Φ ξ - w * psiGibbs Φ ξ) (Set.Ioo 0 1) :=
    (continuousOn_const.mul (hG.continuousOn_phiGibbs.mono Set.Ioo_subset_Ioc_self)).sub
      (continuousOn_const.mul (hG.continuousOn_psiGibbs.mono Set.Ioo_subset_Ico_self))
  by_cases hCase1 : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, w * psiGibbs Φ ξ ≤ z * phiGibbs Φ ξ
  · have hξc : ξc = 1 := by
      simp only [ξc, xiCrit_def, not_le.mpr hz, not_le.mpr hw, ↓reduceIte]
      exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hCase1 h
    rw [hξc]
    have hstrict : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, w * psiGibbs Φ ξ < z * phiGibbs Φ ξ := by
      intro ξ hξ
      have hmid : (ξ + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hlt := hF_anti hξ hmid (by linarith [hξ.2])
      linarith [hCase1 ((ξ + 1) / 2) hmid]
    have hmono : StrictMonoOn (bindingEnergy Φ z w) (Set.Icc 0 1) := by
      refine strictMonoOn_bindingEnergy_of_ge hG le_rfl le_rfl fun ξ hξ ↦ ?_
      rw [bindingEnergy_deriv_eq_log_ratio hG hz hw hξ]
      exact Real.log_pos ((one_lt_div (mul_pos hw (psiGibbs_pos Φ ξ))).mpr (hstrict ξ hξ))
    refine ⟨⟨zero_le_one, le_rfl⟩, fun ξ hξ hne ↦ hmono hξ ⟨zero_le_one, le_rfl⟩
      (lt_of_le_of_ne hξ.2 hne), fun _ ↦ hCase1, fun h0 ↦ absurd h0 one_ne_zero,
      fun hI ↦ absurd rfl hI.2.ne⟩
  · by_cases hCase0 : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, z * phiGibbs Φ ξ ≤ w * psiGibbs Φ ξ
    · have hξc : ξc = 0 := by
        simp only [ξc, xiCrit_def, not_le.mpr hz, not_le.mpr hw, ↓reduceIte]
        rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hCase1]
        exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hCase0 h
      rw [hξc]
      have hstrict : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, z * phiGibbs Φ ξ < w * psiGibbs Φ ξ := by
        intro ξ hξ
        have hmid : ξ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        have hlt := hF_anti hmid hξ (by linarith [hξ.1])
        linarith [hCase0 (ξ / 2) hmid]
      have hanti : StrictAntiOn (bindingEnergy Φ z w) (Set.Icc 0 1) := by
        refine strictAntiOn_bindingEnergy_of_le hG le_rfl le_rfl fun ξ hξ ↦ ?_
        rw [bindingEnergy_deriv_eq_log_ratio hG hz hw hξ]
        exact Real.log_neg (div_pos (mul_pos hz (phiGibbs_pos Φ ξ)) (mul_pos hw (psiGibbs_pos Φ ξ)))
          ((div_lt_one (mul_pos hw (psiGibbs_pos Φ ξ))).mpr (hstrict ξ hξ))
      refine ⟨⟨le_rfl, zero_le_one⟩, fun ξ hξ hne ↦ hanti ⟨le_rfl, zero_le_one⟩ hξ
        (lt_of_le_of_ne hξ.1 hne.symm), fun h1 ↦ absurd h1 zero_ne_one, fun _ ↦ hCase0,
        fun hI ↦ absurd rfl hI.1.ne⟩
    · push Not at hCase1 hCase0
      obtain ⟨b, hb_Ioo, hb_lt⟩ := hCase1
      obtain ⟨a, ha_Ioo, ha_gt⟩ := hCase0
      have hab : a < b := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hba
        · linarith
        · have := hF_anti hb_Ioo ha_Ioo hba; linarith
      have hex : ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, z * phiGibbs Φ ξ = w * psiGibbs Φ ξ := by
        have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 :=
          fun t ht ↦ ⟨lt_of_lt_of_le ha_Ioo.1 ht.1, lt_of_le_of_lt ht.2 hb_Ioo.2⟩
        have h0_mem : (0 : ℝ) ∈ Set.Icc (z * phiGibbs Φ b - w * psiGibbs Φ b)
            (z * phiGibbs Φ a - w * psiGibbs Φ a) := ⟨by linarith, by linarith⟩
        obtain ⟨ξ, hξ_Icc, hξ_eq⟩ := intermediate_value_Icc' hab.le (hF_cont.mono hsub) h0_mem
        exact ⟨ξ, hsub hξ_Icc, sub_eq_zero.mp hξ_eq⟩
      have hξc_eq : ξc = Classical.choose hex := by
        have hnc1 : ¬ ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, w * psiGibbs Φ ξ ≤ z * phiGibbs Φ ξ := by
          push Not; exact ⟨b, hb_Ioo, hb_lt⟩
        have hnc0 : ¬ ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, z * phiGibbs Φ ξ ≤ w * psiGibbs Φ ξ := by
          push Not; exact ⟨a, ha_Ioo, ha_gt⟩
        simp only [ξc, xiCrit_def, not_le.mpr hz, not_le.mpr hw, ↓reduceIte]
        rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hnc1,
          (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hnc0]
        split_ifs
        rfl
      have hspec := Classical.choose_spec hex
      rw [← hξc_eq] at hspec
      obtain ⟨hξc_Ioo, hξc_bal⟩ := hspec
      have hmono_L : StrictMonoOn (bindingEnergy Φ z w) (Set.Icc 0 ξc) := by
        refine strictMonoOn_bindingEnergy_of_ge hG le_rfl hξc_Ioo.2.le fun ξ hξ ↦ ?_
        have hξ_Ioo : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξ.1, hξ.2.trans hξc_Ioo.2⟩
        rw [bindingEnergy_deriv_eq_log_ratio hG hz hw hξ_Ioo]
        have hgt := hF_anti hξ_Ioo hξc_Ioo hξ.2
        exact Real.log_pos ((one_lt_div (mul_pos hw (psiGibbs_pos Φ ξ))).mpr (by linarith))
      have hanti_R : StrictAntiOn (bindingEnergy Φ z w) (Set.Icc ξc 1) := by
        refine strictAntiOn_bindingEnergy_of_le hG hξc_Ioo.1.le le_rfl fun ξ hξ ↦ ?_
        have hξ_Ioo : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξc_Ioo.1.trans hξ.1, hξ.2⟩
        rw [bindingEnergy_deriv_eq_log_ratio hG hz hw hξ_Ioo]
        have hlt := hF_anti hξc_Ioo hξ_Ioo hξ.1
        exact Real.log_neg (div_pos (mul_pos hz (phiGibbs_pos Φ ξ)) (mul_pos hw (psiGibbs_pos Φ ξ)))
          ((div_lt_one (mul_pos hw (psiGibbs_pos Φ ξ))).mpr (by linarith))
      refine ⟨Set.Ioo_subset_Icc_self hξc_Ioo, fun ξ hξ hne ↦ ?_,
        fun h1 ↦ absurd h1 hξc_Ioo.2.ne, fun h0 ↦ absurd h0 hξc_Ioo.1.ne', fun _ ↦ hξc_bal⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmono_L ⟨hξ.1, hlt.le⟩ ⟨hξc_Ioo.1.le, le_rfl⟩ hlt
      · exact hanti_R ⟨le_rfl, hξc_Ioo.2.le⟩ ⟨hgt.le, hξ.2⟩ hgt

/-- Asymptotic level growth rate $m_\infty(z, w)$ associated with the Gibbs potential $\Phi$. -/
@[expose]
noncomputable def gibbsRateLimit (Φ : ℝ → ℝ) (z w : ℝ) : ℝ :=
  if z ≤ 0 then w * Real.exp (Φ 0)
  else if w ≤ 0 then z * Real.exp (Φ 1)
  else Real.exp (sSup (bindingEnergy Φ z w '' Set.Icc 0 1))

lemma gibbsRateLimit_def (Φ : ℝ → ℝ) (z w : ℝ) :
    gibbsRateLimit Φ z w =
      if z ≤ 0 then w * Real.exp (Φ 0)
      else if w ≤ 0 then z * Real.exp (Φ 1)
      else Real.exp (sSup (bindingEnergy Φ z w '' Set.Icc 0 1)) := rfl

lemma gibbsRateLimit_of_z_zero (Φ : ℝ → ℝ) (w : ℝ) :
    gibbsRateLimit Φ 0 w = w * Real.exp (Φ 0) := by
  simp [gibbsRateLimit_def]

lemma gibbsRateLimit_of_w_zero (Φ : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    gibbsRateLimit Φ z 0 = z * Real.exp (Φ 1) := by
  simp [gibbsRateLimit_def, not_le.mpr hz]

lemma gibbsRateLimit_of_pos (Φ : ℝ → ℝ) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    gibbsRateLimit Φ z w = Real.exp (sSup (bindingEnergy Φ z w '' Set.Icc 0 1)) := by
  simp [gibbsRateLimit_def, not_le.mpr hz, not_le.mpr hw]

/-- For $z > 0, w > 0$, the supremum of the binding energy on $[0, 1]$ is achieved at
`xiCrit Φ z w`, so `gibbsRateLimit Φ z w = exp (bindingEnergy Φ z w (xiCrit Φ z w))`. -/
theorem gibbsRateLimit_eq_exp_bindingEnergy {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    gibbsRateLimit Φ z w = Real.exp (bindingEnergy Φ z w (xiCrit Φ z w)) := by
  rw [gibbsRateLimit_of_pos Φ hz hw]
  congr 1
  obtain ⟨hmem, hmax, _⟩ := xiCrit_spec hG hz hw
  refine IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hmem, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  by_cases hne : ξ = xiCrit Φ z w
  · rw [hne]
  · exact (hmax ξ hξ hne).le

/-- Linear Gibbs identity (Claim 5 of Proposition 3.5): for $z \ge 0, w \ge 0$,
$m_\infty(z, w) = z \, \xi_{\mathrm{crit}} \varphi(\xi_{\mathrm{crit}}) + w \,
(1 - \xi_{\mathrm{crit}}) \psi(\xi_{\mathrm{crit}})$ (using the continuous boundary extensions
`xiPhiGibbs` and `oneSubPsiGibbs`). -/
theorem gibbsRateLimit_eq_linear {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    gibbsRateLimit Φ z w =
      z * xiPhiGibbs Φ (xiCrit Φ z w) + w * oneSubPsiGibbs Φ (xiCrit Φ z w) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [gibbsRateLimit_of_z_zero, xiCrit_of_z_nonpos Φ le_rfl, zero_mul, zero_add,
      oneSubPsiGibbs_zero]
  · rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [gibbsRateLimit_of_w_zero Φ hz_pos, xiCrit_of_w_nonpos Φ hz_pos le_rfl, zero_mul,
        add_zero, xiPhiGibbs_one]
    · rw [gibbsRateLimit_eq_exp_bindingEnergy hG hz_pos hw_pos]
      set ξc := xiCrit Φ z w
      obtain ⟨hmem, _, hCase1, hCase0, hCaseMid⟩ := xiCrit_spec hG hz_pos hw_pos
      rcases eq_or_lt_of_le hmem.2 with h1 | hlt1
      · have hlim0 : oneSubPsiGibbs Φ 1 = 0 := by
          have hle : oneSubPsiGibbs Φ 1 ≤ 0 := by
            have hbound : Filter.Tendsto (fun ξ : ℝ ↦ (1 - ξ) * (z / w * phiGibbs Φ ξ))
                (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
              have h1' :
                  Filter.Tendsto (fun ξ : ℝ ↦ 1 - ξ) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
                have h0 : Filter.Tendsto (fun ξ : ℝ ↦ 1 - ξ) (nhds 1) (nhds (1 - 1)) :=
                  (continuous_const.sub continuous_id).tendsto 1
                rw [sub_self] at h0
                exact h0.mono_left nhdsWithin_le_nhds
              have h2' : Filter.Tendsto (fun ξ : ℝ ↦ z / w * phiGibbs Φ ξ)
                  (nhdsWithin 1 (Set.Iio 1)) (nhds (z / w * phiGibbs Φ 1)) := by
                have hc := (hG.continuousOn_phiGibbs 1 ⟨zero_lt_one, le_rfl⟩).mono
                  (show Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 1 from Set.Ioo_subset_Ioc_self)
                have hnh : nhdsWithin (1 : ℝ) (Set.Iio 1) = nhdsWithin 1 (Set.Ioo 0 1) :=
                  nhdsWithin_eq_nhdsWithin' (isOpen_Ioi.mem_nhds zero_lt_one) (by
                    ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_Ioo]
                    exact ⟨fun ⟨h2, h1⟩ ↦ ⟨⟨h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h2, h1⟩⟩)
                rw [hnh]
                exact (hc.tendsto).const_mul (z / w)
              simpa using h1'.mul h2'
            refine le_of_tendsto_of_tendsto hG.tendsto_oneSubPsiGibbs_one hbound ?_
            have hev : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
              mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ h ↦ h⟩
            filter_upwards [hev] with ξ hξ
            have hcmp := hCase1 h1 ξ hξ
            have h1sub : 0 ≤ 1 - ξ := by linarith [hξ.2]
            have hle' : psiGibbs Φ ξ ≤ z / w * phiGibbs Φ ξ := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hw_pos]; linarith
            exact mul_le_mul_of_nonneg_left hle' h1sub
          have hge : 0 ≤ oneSubPsiGibbs Φ 1 :=
            (hG.exists_bound_boundary_gibbs.1 1 ⟨zero_le_one, le_rfl⟩).2
          linarith
        have h1' : ξc = 1 := h1
        rw [h1', xiPhiGibbs_one, hlim0, mul_zero, add_zero, bindingEnergy_apply, one_mul, sub_self,
          zero_mul, add_zero, Real.exp_add, Real.exp_log hz_pos]
      · rcases eq_or_lt_of_le hmem.1 with h0 | hgt0
        · have h0' : ξc = 0 := h0.symm
          have hlim0 : xiPhiGibbs Φ 0 = 0 := by
            have hle : xiPhiGibbs Φ 0 ≤ 0 := by
              have hbound : Filter.Tendsto (fun ξ : ℝ ↦ ξ * (w / z * psiGibbs Φ ξ))
                  (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
                have h1' : Filter.Tendsto (fun ξ : ℝ ↦ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
                  (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
                have h2' : Filter.Tendsto (fun ξ : ℝ ↦ w / z * psiGibbs Φ ξ)
                    (nhdsWithin 0 (Set.Ioi 0)) (nhds (w / z * psiGibbs Φ 0)) := by
                  have hc := (hG.continuousOn_psiGibbs 0 ⟨le_rfl, zero_lt_one⟩).mono
                    (show Set.Ioo (0 : ℝ) 1 ⊆ Set.Ico 0 1 from Set.Ioo_subset_Ico_self)
                  have hnh : nhdsWithin (0 : ℝ) (Set.Ioi 0) = nhdsWithin 0 (Set.Ioo 0 1) :=
                    nhdsWithin_eq_nhdsWithin' (isOpen_Iio.mem_nhds zero_lt_one) (by
                      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo]
                      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩)
                  rw [hnh]
                  exact (hc.tendsto).const_mul (w / z)
                simpa using h1'.mul h2'
              refine le_of_tendsto_of_tendsto hG.tendsto_xiPhiGibbs_zero hbound ?_
              have hev : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
                mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ h ↦ ⟨h.2, h.1⟩⟩
              filter_upwards [hev] with ξ hξ
              have hcmp := hCase0 h0' ξ hξ
              have hle' : phiGibbs Φ ξ ≤ w / z * psiGibbs Φ ξ := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hz_pos]; linarith
              exact mul_le_mul_of_nonneg_left hle' hξ.1.le
            have hge : 0 ≤ xiPhiGibbs Φ 0 :=
              (hG.exists_bound_boundary_gibbs.1 0 ⟨le_rfl, zero_le_one⟩).1
            linarith
          rw [h0', hlim0, mul_zero, zero_add, oneSubPsiGibbs_zero, bindingEnergy_apply, zero_mul,
            zero_add, sub_zero, one_mul, Real.exp_add, Real.exp_log hw_pos]
        · have hIoo : ξc ∈ Set.Ioo (0 : ℝ) 1 := ⟨hgt0, hlt1⟩
          have hbal : z * phiGibbs Φ ξc = w * psiGibbs Φ ξc := hCaseMid hIoo
          rw [xiPhiGibbs_of_ne_zero Φ hgt0.ne', oneSubPsiGibbs_of_ne_one Φ hlt1.ne]
          have hsum : z * (ξc * phiGibbs Φ ξc) + w * ((1 - ξc) * psiGibbs Φ ξc) =
              w * psiGibbs Φ ξc := by
            calc z * (ξc * phiGibbs Φ ξc) + w * ((1 - ξc) * psiGibbs Φ ξc)
                = ξc * (z * phiGibbs Φ ξc) + (1 - ξc) * (w * psiGibbs Φ ξc) := by ring
              _ = ξc * (w * psiGibbs Φ ξc) + (1 - ξc) * (w * psiGibbs Φ ξc) := by rw [hbal]
              _ = w * psiGibbs Φ ξc := by ring
          rw [hsum]
          have hderiv_eq : deriv Φ ξc = Real.log w - Real.log z := by
            have hrat : phiGibbs Φ ξc / psiGibbs Φ ξc = w / z := by
              rw [div_eq_div_iff (psiGibbs_pos Φ ξc).ne' hz_pos.ne']; linarith
            rw [phiGibbs_div_psiGibbs Φ hIoo] at hrat
            have hlog := congr_arg Real.log hrat
            rwa [Real.log_exp, Real.log_div hw_pos.ne' hz_pos.ne'] at hlog
          rw [psiGibbs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hgt0.ne',
            show w * Real.exp (Φ ξc - ξc * deriv Φ ξc) =
              Real.exp (Real.log w + (Φ ξc - ξc * deriv Φ ξc)) by
                rw [Real.exp_add, Real.exp_log hw_pos],
            bindingEnergy_apply, hderiv_eq]
          congr 1; ring

/-- Strict positivity of `gibbsRateLimit Φ z w` whenever $z \ge 0, w \ge 0$ and $\max(z, w) > 0$. -/
theorem gibbsRateLimit_pos (Φ : ℝ → ℝ) {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hzw : 0 < max z w) : 0 < gibbsRateLimit Φ z w := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [gibbsRateLimit_of_z_zero]
    exact mul_pos (by simpa using hzw) (Real.exp_pos _)
  · rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [gibbsRateLimit_of_w_zero Φ hz_pos]
      exact mul_pos hz_pos (Real.exp_pos _)
    · rw [gibbsRateLimit_of_pos Φ hz_pos hw_pos]
      exact Real.exp_pos _

/-- Uniform positive lower and upper bounds on `gibbsRateLimit Φ z w` on compact monomer-density
annuli $\eta \le \max(z, w) \le R$. -/
theorem exists_bounds_gibbsRateLimit {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {η R : ℝ} (hη : 0 < η) (hR : 0 < R) :
    ∃ mLo mHi : ℝ, 0 < mLo ∧ 0 < mHi ∧
      ∀ z w : ℝ, 0 ≤ z → 0 ≤ w → η ≤ max z w → max z w ≤ R →
        mLo ≤ gibbsRateLimit Φ z w ∧ gibbsRateLimit Φ z w ≤ mHi := by
  obtain ⟨_, _, hCont, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  obtain ⟨MΦ, hMΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  have hMΦ_nn : 0 ≤ MΦ := (abs_nonneg _).trans (hMΦ 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨η * Real.exp (-MΦ), R * Real.exp MΦ, by positivity, by positivity,
    fun z w hz hw hlo hhi ↦ ?_⟩
  have hΦ_lo : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, -MΦ ≤ Φ ξ := fun ξ hξ ↦ (abs_le.mp (hMΦ ξ hξ)).1
  have hΦ_hi : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, Φ ξ ≤ MΦ := fun ξ hξ ↦ (abs_le.mp (hMΦ ξ hξ)).2
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [gibbsRateLimit_of_z_zero]
    have hw_eq : max (0 : ℝ) w = w := max_eq_right hw
    rw [hw_eq] at hlo hhi
    exact ⟨mul_le_mul hlo (Real.exp_le_exp.mpr (hΦ_lo 0 ⟨le_rfl, zero_le_one⟩))
      (Real.exp_pos _).le hw,
      mul_le_mul hhi (Real.exp_le_exp.mpr (hΦ_hi 0 ⟨le_rfl, zero_le_one⟩))
      (Real.exp_pos _).le hR.le⟩
  · rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [gibbsRateLimit_of_w_zero Φ hz_pos]
      have hz_eq : max z (0 : ℝ) = z := max_eq_left hz
      rw [hz_eq] at hlo hhi
      exact ⟨mul_le_mul hlo (Real.exp_le_exp.mpr (hΦ_lo 1 ⟨zero_le_one, le_rfl⟩))
        (Real.exp_pos _).le hz,
        mul_le_mul hhi (Real.exp_le_exp.mpr (hΦ_hi 1 ⟨zero_le_one, le_rfl⟩))
        (Real.exp_pos _).le hR.le⟩
    · rw [gibbsRateLimit_eq_exp_bindingEnergy hG hz_pos hw_pos]
      set ξc := xiCrit Φ z w
      obtain ⟨hξc_mem, hmax, _⟩ := xiCrit_spec hG hz_pos hw_pos
      have hge0 : bindingEnergy Φ z w 0 ≤ bindingEnergy Φ z w ξc := by
        by_cases h : (0 : ℝ) = ξc
        · rw [h]
        · exact (hmax 0 ⟨le_rfl, zero_le_one⟩ h).le
      have hge1 : bindingEnergy Φ z w 1 ≤ bindingEnergy Φ z w ξc := by
        by_cases h : (1 : ℝ) = ξc
        · rw [h]
        · exact (hmax 1 ⟨zero_le_one, le_rfl⟩ h).le
      constructor
      · rcases le_total z w with hzw | hwz
        · have hw_ge : η ≤ w := by rwa [max_eq_right hzw] at hlo
          calc η * Real.exp (-MΦ) ≤ w * Real.exp (Φ 0) :=
                mul_le_mul hw_ge (Real.exp_le_exp.mpr (hΦ_lo 0 ⟨le_rfl, zero_le_one⟩))
                  (Real.exp_pos _).le hw
            _ = Real.exp (bindingEnergy Φ z w 0) := by
                rw [bindingEnergy_apply, zero_mul, zero_add, sub_zero, one_mul,
                  Real.exp_add, Real.exp_log hw_pos]
            _ ≤ Real.exp (bindingEnergy Φ z w ξc) := Real.exp_le_exp.mpr hge0
        · have hz_ge : η ≤ z := by rwa [max_eq_left hwz] at hlo
          calc η * Real.exp (-MΦ) ≤ z * Real.exp (Φ 1) :=
                mul_le_mul hz_ge (Real.exp_le_exp.mpr (hΦ_lo 1 ⟨zero_le_one, le_rfl⟩))
                  (Real.exp_pos _).le hz
            _ = Real.exp (bindingEnergy Φ z w 1) := by
                rw [bindingEnergy_apply, one_mul, sub_self, zero_mul, add_zero,
                  Real.exp_add, Real.exp_log hz_pos]
            _ ≤ Real.exp (bindingEnergy Φ z w ξc) := Real.exp_le_exp.mpr hge1
      · have hz_le : z ≤ R := (le_max_left z w).trans hhi
        have hw_le : w ≤ R := (le_max_right z w).trans hhi
        have hlogz : Real.log z ≤ Real.log R := Real.log_le_log hz_pos hz_le
        have hlogw : Real.log w ≤ Real.log R := Real.log_le_log hw_pos hw_le
        have hG_le : bindingEnergy Φ z w ξc ≤ Real.log R + MΦ := by
          rw [bindingEnergy_apply]
          have h1 : ξc * Real.log z ≤ ξc * Real.log R :=
            mul_le_mul_of_nonneg_left hlogz hξc_mem.1
          have h2 : (1 - ξc) * Real.log w ≤ (1 - ξc) * Real.log R :=
            mul_le_mul_of_nonneg_left hlogw (by linarith [hξc_mem.2])
          have h3 : Φ ξc ≤ MΦ := hΦ_hi ξc hξc_mem
          linarith
        calc Real.exp (bindingEnergy Φ z w ξc) ≤ Real.exp (Real.log R + MΦ) :=
              Real.exp_le_exp.mpr hG_le
          _ = R * Real.exp MΦ := by rw [Real.exp_add, Real.exp_log hR]

/-! ### Uniform Localization of Level Maximizers Around `xiCrit` -/

/-- Auxiliary monotonicity step for the ratio $\bar c_{r+1, n-r-1} / \bar c_{r, n-r}$ past
$\xi_{\mathrm{crit}} + \delta$. -/
private lemma equil_ratio_right_lt_one {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {γ : ℝ} (hγ : 0 < γ)
    (hphi_exp : ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ b ∈ Set.Ioc (0 : ℝ) 1, a ≤ b →
      phiGibbs Φ b ≤ Real.exp (-γ * (b - a)) * phiGibbs Φ a)
    (hpsi_exp : ∀ a ∈ Set.Ico (0 : ℝ) 1, ∀ b ∈ Set.Ico (0 : ℝ) 1, a ≤ b →
      Real.exp (γ * (b - a)) * psiGibbs Φ a ≤ psiGibbs Φ b)
    {δ : ℝ} (hδ : 0 < δ) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) {n r : ℕ} (hrn : r < n)
    (hxi_lt : xiCrit Φ z w < 1)
    (hstep_ge : xiCrit Φ z w + δ ≤ ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
    (hf_le : f (r, n - r) / g (r + 1, n - r - 1) < Real.exp (2 * γ * δ))
    (hgp_pos : 0 < g (r + 1, n - r - 1)) :
    equil Q z w (r + 1, n - r - 1) < equil Q z w (r, n - r) := by
  obtain ⟨hQ, _, _, _, _, hRatio, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  set ξc := xiCrit Φ z w
  set ξr : ℝ := ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hξr_Ioo : ξr ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
      (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))⟩
  have hr1 := (hRatio (r, n - r) (mem_Omega_iff.mpr (by omega))).1
  have hr2 := (hRatio (r + 1, n - r - 1) (mem_Omega_iff.mpr (by omega))).2
  simp only [show r + (n - r) + 1 = n + 1 by omega, show (r + 1) + (n - r - 1) + 1 = n + 1 by omega,
    show n - r - 1 + 1 = n - r by omega] at hr1 hr2
  have hQ0 : 0 < Q (r, n - r) := hQ (r, n - r) (mem_Omega_iff.mpr (by omega))
  have hQp : 0 < Q (r + 1, n - r - 1) := hQ (r + 1, n - r - 1) (mem_Omega_iff.mpr (by omega))
  have hQrp : 0 < Q (r + 1, n - r) := hQ (r + 1, n - r) (mem_Omega_iff.mpr (by omega))
  have hRatio_equil : equil Q z w (r + 1, n - r - 1) / equil Q z w (r, n - r) =
      (z * phiGibbs Φ ξr / (w * psiGibbs Φ ξr)) * (f (r, n - r) / g (r + 1, n - r - 1)) := by
    have hQ_eq : Q (r + 1, n - r - 1) / Q (r, n - r) =
        (Q (r + 1, n - r) / Q (r, n - r)) / (Q (r + 1, n - r) / Q (r + 1, n - r - 1)) := by
      field_simp
    have hpow : z ^ (r + 1) * w ^ (n - r - 1) / (z ^ r * w ^ (n - r)) = z / w := by
      have hw_eq : w ^ (n - r) = w ^ (n - r - 1) * w := by
        rw [← pow_succ]; congr 1; omega
      rw [pow_succ, hw_eq]; field_simp
    simp only [equil_apply]
    calc z ^ (r + 1) * w ^ (n - r - 1) * Q (r + 1, n - r - 1) /
          (z ^ r * w ^ (n - r) * Q (r, n - r))
        = (z ^ (r + 1) * w ^ (n - r - 1) / (z ^ r * w ^ (n - r))) *
            (Q (r + 1, n - r - 1) / Q (r, n - r)) := by ring
      _ = (z / w) * ((phiGibbs Φ ξr * f (r, n - r)) /
            (psiGibbs Φ ξr * g (r + 1, n - r - 1))) := by rw [hpow, hQ_eq, hr1, hr2]
      _ = (z * phiGibbs Φ ξr / (w * psiGibbs Φ ξr)) *
            (f (r, n - r) / g (r + 1, n - r - 1)) := by ring
  have hmain_bound : z * phiGibbs Φ ξr / (w * psiGibbs Φ ξr) ≤ Real.exp (-(2 * γ * δ)) := by
    obtain ⟨hξc_mem, _, _, hCase0, hCaseMid⟩ := xiCrit_spec hG hz hw
    rcases eq_or_lt_of_le hξc_mem.1 with h0 | hgt0
    · have h0' : ξc = 0 := h0.symm
      have hξr_ge : δ ≤ ξr := by linarith
      have hlim_le : ∀ ε' > 0, z * phiGibbs Φ ξr / (w * psiGibbs Φ ξr) ≤
          Real.exp (-(2 * γ * (ξr - ε'))) := by
        intro ε' hε'
        by_cases hsm : ε' < ξr
        · have hε_Ioo : ε' ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε', hsm.trans hξr_Ioo.2⟩
          have hbal := hCase0 h0' ε' hε_Ioo
          have h1 := hphi_exp ε' ⟨hε_Ioo.1, hε_Ioo.2.le⟩ ξr ⟨hξr_Ioo.1, hξr_Ioo.2.le⟩ hsm.le
          have h2 := hpsi_exp ε' ⟨hε_Ioo.1.le, hε_Ioo.2⟩ ξr ⟨hξr_Ioo.1.le, hξr_Ioo.2⟩ hsm.le
          have hrat : z * phiGibbs Φ ε' / (w * psiGibbs Φ ε') ≤ 1 :=
            (div_le_one (mul_pos hw (psiGibbs_pos Φ ε'))).mpr hbal
          have hnum : z * phiGibbs Φ ξr ≤ Real.exp (-γ * (ξr - ε')) * (z * phiGibbs Φ ε') := by
            have := mul_le_mul_of_nonneg_left h1 hz.le; linarith
          have hden : Real.exp (γ * (ξr - ε')) * (w * psiGibbs Φ ε') ≤ w * psiGibbs Φ ξr := by
            have := mul_le_mul_of_nonneg_left h2 hw.le; linarith
          have hφ_pos := phiGibbs_pos Φ ε'
          have hψ_pos := psiGibbs_pos Φ ε'
          calc z * phiGibbs Φ ξr / (w * psiGibbs Φ ξr)
              ≤ (Real.exp (-γ * (ξr - ε')) * (z * phiGibbs Φ ε')) /
                  (Real.exp (γ * (ξr - ε')) * (w * psiGibbs Φ ε')) :=
                div_le_div₀ (by positivity) hnum (by positivity) hden
            _ = (Real.exp (-γ * (ξr - ε')) / Real.exp (γ * (ξr - ε'))) *
                  (z * phiGibbs Φ ε' / (w * psiGibbs Φ ε')) := by ring
            _ ≤ (Real.exp (-γ * (ξr - ε')) / Real.exp (γ * (ξr - ε'))) * 1 :=
                mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = Real.exp (-(2 * γ * (ξr - ε'))) := by
                rw [mul_one, ← Real.exp_sub]; congr 1; ring
        · push Not at hsm
          have hbal := hCase0 h0' ξr hξr_Ioo
          calc z * phiGibbs Φ ξr / (w * psiGibbs Φ ξr) ≤ 1 :=
                (div_le_one (mul_pos hw (psiGibbs_pos Φ ξr))).mpr hbal
            _ ≤ Real.exp (-(2 * γ * (ξr - ε'))) :=
                Real.one_le_exp (by nlinarith)
      have htend : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(2 * γ * (ξr - t))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-(2 * γ * ξr)))) := by
        have hcont : Continuous fun t : ℝ ↦ Real.exp (-(2 * γ * (ξr - t))) :=
          Real.continuous_exp.comp ((continuous_const.mul
            (continuous_const.sub continuous_id)).neg)
        have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa [sub_zero] using h0
      have hge := ge_of_tendsto htend (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hlim_le t ht)
      exact hge.trans (Real.exp_le_exp.mpr (by nlinarith))
    · have hξc_Ioo : ξc ∈ Set.Ioo (0 : ℝ) 1 := ⟨hgt0, hxi_lt⟩
      have hbal := hCaseMid hξc_Ioo
      have hle : ξc ≤ ξr := by linarith
      have h1 := hphi_exp ξc ⟨hξc_Ioo.1, hξc_Ioo.2.le⟩ ξr ⟨hξr_Ioo.1, hξr_Ioo.2.le⟩ hle
      have h2 := hpsi_exp ξc ⟨hξc_Ioo.1.le, hξc_Ioo.2⟩ ξr ⟨hξr_Ioo.1.le, hξr_Ioo.2⟩ hle
      have hnum : z * phiGibbs Φ ξr ≤ Real.exp (-γ * (ξr - ξc)) * (z * phiGibbs Φ ξc) := by
        have := mul_le_mul_of_nonneg_left h1 hz.le; linarith
      have hden : Real.exp (γ * (ξr - ξc)) * (w * psiGibbs Φ ξc) ≤ w * psiGibbs Φ ξr := by
        have := mul_le_mul_of_nonneg_left h2 hw.le; linarith
      have hφ_pos := phiGibbs_pos Φ ξc
      have hψ_pos := psiGibbs_pos Φ ξc
      calc z * phiGibbs Φ ξr / (w * psiGibbs Φ ξr)
          ≤ (Real.exp (-γ * (ξr - ξc)) * (z * phiGibbs Φ ξc)) /
              (Real.exp (γ * (ξr - ξc)) * (w * psiGibbs Φ ξc)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (Real.exp (-γ * (ξr - ξc)) / Real.exp (γ * (ξr - ξc))) *
              (z * phiGibbs Φ ξc / (w * psiGibbs Φ ξc)) := by ring
        _ = Real.exp (-(2 * γ * (ξr - ξc))) := by
            rw [hbal, div_self (mul_pos hw hψ_pos).ne', mul_one, ← Real.exp_sub]; congr 1; ring
        _ ≤ Real.exp (-(2 * γ * δ)) := Real.exp_le_exp.mpr (by nlinarith)
  have hd0_pos : 0 < equil Q z w (r, n - r) := by
    rw [equil_apply]; positivity
  have hfr_pos : 0 < f (r, n - r) := by
    have h1 : 0 < Q (r + 1, n - r) / Q (r, n - r) := div_pos hQrp hQ0
    rw [hr1] at h1
    exact pos_of_mul_pos_right h1 (phiGibbs_pos Φ ξr).le
  have hlt1 : equil Q z w (r + 1, n - r - 1) / equil Q z w (r, n - r) < 1 := by
    rw [hRatio_equil]
    calc (z * phiGibbs Φ ξr / (w * psiGibbs Φ ξr)) * (f (r, n - r) / g (r + 1, n - r - 1))
        ≤ Real.exp (-(2 * γ * δ)) * (f (r, n - r) / g (r + 1, n - r - 1)) :=
          mul_le_mul_of_nonneg_right hmain_bound (div_pos hfr_pos hgp_pos).le
      _ < Real.exp (-(2 * γ * δ)) * Real.exp (2 * γ * δ) :=
          mul_lt_mul_of_pos_left hf_le (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact (div_lt_one hd0_pos).mp hlt1

/-- Auxiliary monotonicity step for the ratio $\bar c_{r-1, n-r+1} / \bar c_{r, n-r}$ below
$\xi_{\mathrm{crit}} - \delta$. -/
private lemma equil_ratio_left_lt_one {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {γ : ℝ} (hγ : 0 < γ)
    (hphi_exp : ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ b ∈ Set.Ioc (0 : ℝ) 1, a ≤ b →
      phiGibbs Φ b ≤ Real.exp (-γ * (b - a)) * phiGibbs Φ a)
    (hpsi_exp : ∀ a ∈ Set.Ico (0 : ℝ) 1, ∀ b ∈ Set.Ico (0 : ℝ) 1, a ≤ b →
      Real.exp (γ * (b - a)) * psiGibbs Φ a ≤ psiGibbs Φ b)
    {δ : ℝ} (hδ : 0 < δ) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) {n r : ℕ} (hr0 : 0 < r)
    (hrn : r ≤ n) (hxi_gt : 0 < xiCrit Φ z w)
    (hstep_le : (r : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ xiCrit Φ z w - δ)
    (hg_le : g (r, n - r) / f (r - 1, n - r + 1) < Real.exp (2 * γ * δ))
    (hfm_pos : 0 < f (r - 1, n - r + 1)) :
    equil Q z w (r - 1, n - r + 1) < equil Q z w (r, n - r) := by
  obtain ⟨hQ, _, _, _, _, hRatio, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  set ξc := xiCrit Φ z w
  set ξr : ℝ := (r : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hξr_Ioo : ξr ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr hr0) (Nat.cast_pos.mpr (by omega)),
      (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))⟩
  have hr1 := (hRatio (r, n - r) (mem_Omega_iff.mpr (by omega))).2
  have hr2 := (hRatio (r - 1, n - r + 1) (mem_Omega_iff.mpr (by omega))).1
  simp only [show r + (n - r) + 1 = n + 1 by omega, show (r - 1) + 1 = r by omega,
    show (r - 1) + (n - r + 1) + 1 = n + 1 by omega] at hr1 hr2
  have hQ0 : 0 < Q (r, n - r) := hQ (r, n - r) (mem_Omega_iff.mpr (by omega))
  have hQm : 0 < Q (r - 1, n - r + 1) := hQ (r - 1, n - r + 1) (mem_Omega_iff.mpr (by omega))
  have hQsp : 0 < Q (r, n - r + 1) := hQ (r, n - r + 1) (mem_Omega_iff.mpr (by omega))
  have hRatio_equil : equil Q z w (r - 1, n - r + 1) / equil Q z w (r, n - r) =
      (w * psiGibbs Φ ξr / (z * phiGibbs Φ ξr)) * (g (r, n - r) / f (r - 1, n - r + 1)) := by
    have hQ_eq : Q (r - 1, n - r + 1) / Q (r, n - r) =
        (Q (r, n - r + 1) / Q (r, n - r)) / (Q (r, n - r + 1) / Q (r - 1, n - r + 1)) := by
      field_simp
    have hpow : z ^ (r - 1) * w ^ (n - r + 1) / (z ^ r * w ^ (n - r)) = w / z := by
      have hz_eq : z ^ r = z ^ (r - 1) * z := by
        rw [← pow_succ]; congr 1; omega
      rw [pow_succ, hz_eq]; field_simp
    simp only [equil_apply]
    calc z ^ (r - 1) * w ^ (n - r + 1) * Q (r - 1, n - r + 1) /
          (z ^ r * w ^ (n - r) * Q (r, n - r))
        = (z ^ (r - 1) * w ^ (n - r + 1) / (z ^ r * w ^ (n - r))) *
            (Q (r - 1, n - r + 1) / Q (r, n - r)) := by ring
      _ = (w / z) * ((psiGibbs Φ ξr * g (r, n - r)) /
            (phiGibbs Φ ξr * f (r - 1, n - r + 1))) := by rw [hpow, hQ_eq, hr1, hr2]
      _ = (w * psiGibbs Φ ξr / (z * phiGibbs Φ ξr)) *
            (g (r, n - r) / f (r - 1, n - r + 1)) := by ring
  have hmain_bound : w * psiGibbs Φ ξr / (z * phiGibbs Φ ξr) ≤ Real.exp (-(2 * γ * δ)) := by
    obtain ⟨hξc_mem, _, hCase1, _, hCaseMid⟩ := xiCrit_spec hG hz hw
    rcases eq_or_lt_of_le hξc_mem.2 with h1 | hlt1
    · have hξr_le : ξr ≤ 1 - δ := by linarith
      have hlim_le : ∀ t : ℝ, t < 1 → w * psiGibbs Φ ξr / (z * phiGibbs Φ ξr) ≤
          Real.exp (-(2 * γ * (t - ξr))) := by
        intro t ht
        by_cases hgt : ξr < t
        · have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξr_Ioo.1.trans hgt, ht⟩
          have hbal := hCase1 h1 t ht_Ioo
          have h1' := hphi_exp ξr ⟨hξr_Ioo.1, hξr_Ioo.2.le⟩ t ⟨ht_Ioo.1, ht_Ioo.2.le⟩ hgt.le
          have h2' := hpsi_exp ξr ⟨hξr_Ioo.1.le, hξr_Ioo.2⟩ t ⟨ht_Ioo.1.le, ht_Ioo.2⟩ hgt.le
          have hrat : w * psiGibbs Φ t / (z * phiGibbs Φ t) ≤ 1 :=
            (div_le_one (mul_pos hz (phiGibbs_pos Φ t))).mpr hbal
          have hnum : w * psiGibbs Φ ξr ≤ Real.exp (-γ * (t - ξr)) * (w * psiGibbs Φ t) := by
            have h2m := mul_le_mul_of_nonneg_left h2' (Real.exp_pos (-γ * (t - ξr))).le
            rw [← mul_assoc, ← Real.exp_add, show -γ * (t - ξr) + γ * (t - ξr) = 0 by ring,
              Real.exp_zero, one_mul] at h2m
            have := mul_le_mul_of_nonneg_left h2m hw.le; linarith
          have hden : Real.exp (γ * (t - ξr)) * (z * phiGibbs Φ t) ≤ z * phiGibbs Φ ξr := by
            have h1m := mul_le_mul_of_nonneg_left h1' (Real.exp_pos (γ * (t - ξr))).le
            rw [← mul_assoc, ← Real.exp_add, show γ * (t - ξr) + -γ * (t - ξr) = 0 by ring,
              Real.exp_zero, one_mul] at h1m
            have := mul_le_mul_of_nonneg_left h1m hz.le; linarith
          have hφ_pos := phiGibbs_pos Φ t
          have hψ_pos := psiGibbs_pos Φ t
          calc w * psiGibbs Φ ξr / (z * phiGibbs Φ ξr)
              ≤ (Real.exp (-γ * (t - ξr)) * (w * psiGibbs Φ t)) /
                  (Real.exp (γ * (t - ξr)) * (z * phiGibbs Φ t)) :=
                div_le_div₀ (by positivity) hnum (by positivity) hden
            _ = (Real.exp (-γ * (t - ξr)) / Real.exp (γ * (t - ξr))) *
                  (w * psiGibbs Φ t / (z * phiGibbs Φ t)) := by ring
            _ ≤ (Real.exp (-γ * (t - ξr)) / Real.exp (γ * (t - ξr))) * 1 :=
                mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = Real.exp (-(2 * γ * (t - ξr))) := by
                rw [mul_one, ← Real.exp_sub]; congr 1; ring
        · push Not at hgt
          have hbal := hCase1 h1 ξr hξr_Ioo
          calc w * psiGibbs Φ ξr / (z * phiGibbs Φ ξr) ≤ 1 :=
                (div_le_one (mul_pos hz (phiGibbs_pos Φ ξr))).mpr hbal
            _ ≤ Real.exp (-(2 * γ * (t - ξr))) := Real.one_le_exp (by nlinarith)
      have htend : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(2 * γ * (t - ξr))))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.exp (-(2 * γ * (1 - ξr))))) := by
        have hcont : Continuous fun t : ℝ ↦ Real.exp (-(2 * γ * (t - ξr))) :=
          Real.continuous_exp.comp ((continuous_const.mul
            (continuous_id.sub continuous_const)).neg)
        exact (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      have hge := ge_of_tendsto htend (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hlim_le t ht)
      exact hge.trans (Real.exp_le_exp.mpr (by nlinarith))
    · have hξc_Ioo : ξc ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxi_gt, hlt1⟩
      have hbal := hCaseMid hξc_Ioo
      have hle : ξr ≤ ξc := by linarith
      have h1' := hphi_exp ξr ⟨hξr_Ioo.1, hξr_Ioo.2.le⟩ ξc ⟨hξc_Ioo.1, hξc_Ioo.2.le⟩ hle
      have h2' := hpsi_exp ξr ⟨hξr_Ioo.1.le, hξr_Ioo.2⟩ ξc ⟨hξc_Ioo.1.le, hξc_Ioo.2⟩ hle
      have hnum : w * psiGibbs Φ ξr ≤ Real.exp (-γ * (ξc - ξr)) * (w * psiGibbs Φ ξc) := by
        have h2m := mul_le_mul_of_nonneg_left h2' (Real.exp_pos (-γ * (ξc - ξr))).le
        rw [← mul_assoc, ← Real.exp_add, show -γ * (ξc - ξr) + γ * (ξc - ξr) = 0 by ring,
          Real.exp_zero, one_mul] at h2m
        have := mul_le_mul_of_nonneg_left h2m hw.le; linarith
      have hden : Real.exp (γ * (ξc - ξr)) * (z * phiGibbs Φ ξc) ≤ z * phiGibbs Φ ξr := by
        have h1m := mul_le_mul_of_nonneg_left h1' (Real.exp_pos (γ * (ξc - ξr))).le
        rw [← mul_assoc, ← Real.exp_add, show γ * (ξc - ξr) + -γ * (ξc - ξr) = 0 by ring,
          Real.exp_zero, one_mul] at h1m
        have := mul_le_mul_of_nonneg_left h1m hz.le; linarith
      have hφ_pos := phiGibbs_pos Φ ξc
      have hψ_pos := psiGibbs_pos Φ ξc
      calc w * psiGibbs Φ ξr / (z * phiGibbs Φ ξr)
          ≤ (Real.exp (-γ * (ξc - ξr)) * (w * psiGibbs Φ ξc)) /
              (Real.exp (γ * (ξc - ξr)) * (z * phiGibbs Φ ξc)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (Real.exp (-γ * (ξc - ξr)) / Real.exp (γ * (ξc - ξr))) *
              (w * psiGibbs Φ ξc / (z * phiGibbs Φ ξc)) := by ring
        _ = Real.exp (-(2 * γ * (ξc - ξr))) := by
            rw [hbal, div_self (mul_pos hw hψ_pos).ne', mul_one, ← Real.exp_sub]; congr 1; ring
        _ ≤ Real.exp (-(2 * γ * δ)) := Real.exp_le_exp.mpr (by nlinarith)
  have hd0_pos : 0 < equil Q z w (r, n - r) := by
    rw [equil_apply]; positivity
  have hgr_pos : 0 < g (r, n - r) := by
    have h1 : 0 < Q (r, n - r + 1) / Q (r, n - r) := div_pos hQsp hQ0
    rw [hr1] at h1
    exact pos_of_mul_pos_right h1 (psiGibbs_pos Φ ξr).le
  have hlt1 : equil Q z w (r - 1, n - r + 1) / equil Q z w (r, n - r) < 1 := by
    rw [hRatio_equil]
    calc (w * psiGibbs Φ ξr / (z * phiGibbs Φ ξr)) * (g (r, n - r) / f (r - 1, n - r + 1))
        ≤ Real.exp (-(2 * γ * δ)) * (g (r, n - r) / f (r - 1, n - r + 1)) :=
          mul_le_mul_of_nonneg_right hmain_bound (div_pos hgr_pos hfm_pos).le
      _ < Real.exp (-(2 * γ * δ)) * Real.exp (2 * γ * δ) :=
          mul_lt_mul_of_pos_left hg_le (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact (div_lt_one hd0_pos).mp hlt1

/-- Uniform localization of `rMaxLeft` and `rMaxRight` around `xiCrit Φ z w` (Claim 4 of
Proposition 3.5): for every $\delta > 0$, there exists $N_0 \ge 1$ independent of $(z, w)$ such
that for all $n \ge N_0$ and all $z > 0, w > 0$,
$\xi_{\mathrm{crit}} - \delta \le (r_m(n) + 1) / (n + 1)$ and
$r^m(n) / (n + 1) \le \xi_{\mathrm{crit}} + \delta$. -/
theorem rMax_bounds_uniform {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ z w : ℝ, 0 < z → 0 < w →
      let d := equil Q z w
      (rMaxRight d n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ xiCrit Φ z w + δ ∧
      xiCrit Φ z w - δ ≤ ((rMaxLeft d n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨hQ, _, _, _, _, _, hfg_lim, _⟩ := hasGibbsFreeEnergyDecomp_def.mp hG
  obtain ⟨γ, hγ, hphi_exp, hpsi_exp, _⟩ := hG.exists_gibbs_exp_bounds
  obtain ⟨c, hc, N_sec, hN_sec1, hSec⟩ := hG.exists_qSecondDeriv
  have hE_gt1 : 1 < Real.exp (2 * γ * δ) := Real.one_lt_exp_iff.mpr (by positivity)
  set ε₀ : ℝ := min (1 / 2) ((Real.exp (2 * γ * δ) - 1) / (Real.exp (2 * γ * δ) + 1))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos (sub_pos.mpr hE_gt1) (by linarith))
  obtain ⟨N_fg, hN_fg⟩ := hfg_lim ε₀ hε₀_pos
  have hquot_lt : ∀ x y : ℝ, |1 - x| < ε₀ → |1 - y| < ε₀ → 0 < y ∧ x / y < Real.exp (2 * γ * δ) :=
    fun x y hx hy ↦ by
      have hε_le1 : ε₀ ≤ 1 / 2 := min_le_left _ _
      have hε_le2 : ε₀ ≤ (Real.exp (2 * γ * δ) - 1) / (Real.exp (2 * γ * δ) + 1) :=
        min_le_right _ _
      have hx_hi : x < 1 + ε₀ := by linarith [(abs_lt.mp hx).1]
      have hy_lo : 1 - ε₀ < y := by linarith [(abs_lt.mp hy).2]
      have hy_pos : 0 < y := by linarith
      refine ⟨hy_pos, (div_lt_iff₀ hy_pos).mpr ?_⟩
      have hE_pos : 0 < Real.exp (2 * γ * δ) + 1 := by linarith
      have h1 : ε₀ * (Real.exp (2 * γ * δ) + 1) ≤ Real.exp (2 * γ * δ) - 1 :=
        (le_div_iff₀ hE_pos).mp hε_le2
      have h2 : 1 + ε₀ ≤ Real.exp (2 * γ * δ) * (1 - ε₀) := by linarith
      nlinarith [Real.exp_pos (2 * γ * δ)]
  refine ⟨max 1 (max N_sec N_fg), le_max_left _ _, fun n hn z w hz hw ↦ ?_⟩
  intro d
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_sec : N_sec ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_fg : N_fg ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hξc_mem, _⟩ := xiCrit_spec hG hz hw
  have hlogc_step : ∀ k : ℕ, 0 < k → k < n →
      d (k + 1, n - k - 1) * d (k - 1, n - k + 1) < d (k, n - k) * d (k, n - k) := by
    intro k hk0 hkn
    have hsec := hSec n hn_sec k hk0 hkn
    have hQ0 : 0 < Q (k, n - k) := hQ (k, n - k) (mem_Omega_iff.mpr (by omega))
    have hQp : 0 < Q (k + 1, n - k - 1) := hQ (k + 1, n - k - 1) (mem_Omega_iff.mpr (by omega))
    have hQm : 0 < Q (k - 1, n - k + 1) := hQ (k - 1, n - k + 1) (mem_Omega_iff.mpr (by omega))
    have h1lt :
        1 < Q (k, n - k) * Q (k, n - k) / (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1)) := by
      by_contra hle; push Not at hle
      have hpow_le : (Q (k, n - k) * Q (k, n - k) /
          (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1))) ^ n ≤ 1 :=
        pow_le_one₀ (by positivity) hle
      linarith
    have hQlt : Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1) < Q (k, n - k) * Q (k, n - k) :=
      (one_lt_div (mul_pos hQp hQm)).mp h1lt
    simp only [d, equil_apply]
    have hz_pow : z ^ (k + 1) * z ^ (k - 1) = z ^ k * z ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hw_pow : w ^ (n - k - 1) * w ^ (n - k + 1) = w ^ (n - k) * w ^ (n - k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hL : z ^ (k + 1) * w ^ (n - k - 1) * Q (k + 1, n - k - 1) *
        (z ^ (k - 1) * w ^ (n - k + 1) * Q (k - 1, n - k + 1)) =
        (z ^ k * z ^ k * (w ^ (n - k) * w ^ (n - k))) *
          (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1)) := by
      calc _ = (z ^ (k + 1) * z ^ (k - 1)) * (w ^ (n - k - 1) * w ^ (n - k + 1)) *
              (Q (k + 1, n - k - 1) * Q (k - 1, n - k + 1)) := by ring
        _ = _ := by rw [hz_pow, hw_pow]
    have hR : z ^ k * w ^ (n - k) * Q (k, n - k) * (z ^ k * w ^ (n - k) * Q (k, n - k)) =
        (z ^ k * z ^ k * (w ^ (n - k) * w ^ (n - k))) * (Q (k, n - k) * Q (k, n - k)) := by ring
    rw [hL, hR]
    exact mul_lt_mul_of_pos_left hQlt (by positivity)
  have hd_pos : ∀ k ≤ n, 0 < d (k, n - k) := fun k hk ↦ by
    simp only [d, equil_apply]; exact mul_pos (mul_pos (pow_pos hz _) (pow_pos hw _))
      (hQ (k, n - k) (mem_Omega_iff.mpr (by omega)))
  constructor
  · set r₀ : ℕ := Nat.floor ((xiCrit Φ z w + δ) * ((n + 1 : ℕ) : ℝ))
    have hr₀_le : (r₀ : ℝ) ≤ (xiCrit Φ z w + δ) * ((n + 1 : ℕ) : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith [hξc_mem.1]) hn1_pos.le)
    suffices hrM_le : rMaxRight d n ≤ r₀ by
      rw [div_le_iff₀ hn1_pos]
      exact (Nat.cast_le.mpr hrM_le).trans hr₀_le
    by_cases hge : n ≤ r₀
    · exact (rMaxRight_le d n).trans hge
    · push Not at hge
      have hξc_lt1 : xiCrit Φ z w < 1 := by
        by_contra h1; push Not at h1
        have hge_n1 : ((n + 1 : ℕ) : ℝ) ≤ (xiCrit Φ z w + δ) * ((n + 1 : ℕ) : ℝ) := by
          nlinarith
        have hfloor_ge : n + 1 ≤ r₀ := Nat.le_floor hge_n1
        omega
      have hstep_ge : xiCrit Φ z w + δ ≤ ((r₀ + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hn1_pos]
        have h := (Nat.lt_floor_add_one ((xiCrit Φ z w + δ) * ((n + 1 : ℕ) : ℝ))).le
        simpa [r₀, Nat.cast_add, Nat.cast_one] using h
      obtain ⟨hgp_pos, hfg_lt⟩ := hquot_lt (f (r₀, n - r₀)) (g (r₀ + 1, n - r₀ - 1))
        (hN_fg (r₀, n - r₀) (mem_Omega_iff.mpr (by omega)) (by omega)).1
        (hN_fg (r₀ + 1, n - r₀ - 1) (mem_Omega_iff.mpr (by omega)) (by omega)).2
      have hdec0 : d (r₀ + 1, n - (r₀ + 1)) < d (r₀, n - r₀) := by
        rw [show n - (r₀ + 1) = n - r₀ - 1 by omega]
        exact equil_ratio_right_lt_one hG hγ hphi_exp hpsi_exp hδ hz hw hge hξc_lt1 hstep_ge
          hfg_lt hgp_pos
      have hstep_down : ∀ u : ℕ, r₀ + u + 1 ≤ n →
          d (r₀ + u + 1, n - (r₀ + u + 1)) < d (r₀ + u, n - (r₀ + u)) := by
        intro u hu
        induction u with
        | zero => simpa using hdec0
        | succ u ih =>
          have hprev := ih (by omega)
          have hlc := hlogc_step (r₀ + u + 1) (by omega) (by omega)
          have p0 : 0 < d (r₀ + u, n - (r₀ + u)) := hd_pos _ (by omega)
          have p1 : 0 < d (r₀ + u + 1, n - (r₀ + u + 1)) := hd_pos _ (by omega)
          rw [show r₀ + u + 1 - 1 = r₀ + u by omega,
            show n - (r₀ + u + 1) - 1 = n - (r₀ + u + 1 + 1) by omega,
            show n - (r₀ + u + 1) + 1 = n - (r₀ + u) by omega] at hlc
          rw [show r₀ + (u + 1) = r₀ + u + 1 by omega]
          nlinarith
      have hchain : ∀ t : ℕ, r₀ + t + 1 ≤ n →
          d (r₀ + t + 1, n - (r₀ + t + 1)) < d (r₀, n - r₀) := by
        intro t ht
        induction t with
        | zero => simpa using hdec0
        | succ t ih =>
          have h1 := ih (by omega)
          have h2 := hstep_down (t + 1) ht
          rw [show r₀ + (t + 1) = r₀ + t + 1 by omega] at h2
          exact h2.trans h1
      by_contra hgt; push Not at hgt
      have hlt_rM := hchain (rMaxRight d n - r₀ - 1) (by have := rMaxRight_le d n; omega)
      rw [show r₀ + (rMaxRight d n - r₀ - 1) + 1 = rMaxRight d n by omega] at hlt_rM
      linarith [le_at_rMaxRight d (show r₀ ≤ n by omega)]
  · by_cases hneg : xiCrit Φ z w - δ ≤ 0
    · exact hneg.trans (by positivity)
    · push Not at hneg
      set r₀ : ℕ := Nat.floor ((xiCrit Φ z w - δ) * ((n + 1 : ℕ) : ℝ))
      have hr₀_le : (r₀ : ℝ) ≤ (xiCrit Φ z w - δ) * ((n + 1 : ℕ) : ℝ) :=
        Nat.floor_le (by positivity)
      have hr₀_lt_add : (xiCrit Φ z w - δ) * ((n + 1 : ℕ) : ℝ) < ((r₀ + 1 : ℕ) : ℝ) := by
        have h := Nat.lt_floor_add_one ((xiCrit Φ z w - δ) * ((n + 1 : ℕ) : ℝ))
        simpa [r₀, Nat.cast_add, Nat.cast_one] using h
      suffices hr₀_le_rm : r₀ ≤ rMaxLeft d n by
        rw [le_div_iff₀ hn1_pos]
        exact hr₀_lt_add.le.trans (Nat.cast_le.mpr (by omega))
      by_cases hzero : r₀ = 0
      · rw [hzero]; exact Nat.zero_le _
      · have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero hzero
        have hr₀_lt_n : r₀ < n + 1 := by
          have : (r₀ : ℝ) < ((n + 1 : ℕ) : ℝ) := by
            have h1 : xiCrit Φ z w - δ < 1 := by linarith [hξc_mem.2]
            nlinarith
          exact Nat.cast_lt.mp this
        have hr₀_le_n : r₀ ≤ n := by omega
        have hstep_le : (r₀ : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ xiCrit Φ z w - δ :=
          (div_le_iff₀ hn1_pos).mpr hr₀_le
        obtain ⟨hfm_pos, hgf_lt⟩ := hquot_lt (g (r₀, n - r₀)) (f (r₀ - 1, n - r₀ + 1))
          (hN_fg (r₀, n - r₀) (mem_Omega_iff.mpr (by omega)) (by omega)).2
          (hN_fg (r₀ - 1, n - r₀ + 1) (mem_Omega_iff.mpr (by omega)) (by omega)).1
        have hdec0 : d (r₀ - 1, n - (r₀ - 1)) < d (r₀, n - r₀) := by
          rw [show n - (r₀ - 1) = n - r₀ + 1 by omega]
          exact equil_ratio_left_lt_one hG hγ hphi_exp hpsi_exp hδ hz hw hr₀_pos hr₀_le_n
            (by linarith) hstep_le hgf_lt hfm_pos
        have hdec_all : ∀ k : ℕ, k < r₀ → d (k, n - k) < d (r₀, n - r₀) := by
          intro k hk
          obtain ⟨t, ht⟩ : ∃ t, k + t + 1 = r₀ := ⟨r₀ - 1 - k, by omega⟩
          have hstep_up : ∀ u : ℕ, u + 1 ≤ r₀ →
              d (r₀ - (u + 1), n - (r₀ - (u + 1))) < d (r₀ - u, n - (r₀ - u)) := by
            intro u hu
            induction u with
            | zero => simpa using hdec0
            | succ u ih =>
              have hprev := ih (by omega)
              have hlc := hlogc_step (r₀ - (u + 1)) (by omega) (by omega)
              have p0 : 0 < d (r₀ - u, n - (r₀ - u)) := hd_pos _ (by omega)
              have p1 : 0 < d (r₀ - (u + 1), n - (r₀ - (u + 1))) := hd_pos _ (by omega)
              rw [show r₀ - (u + 1) + 1 = r₀ - u by omega,
                show n - (r₀ - (u + 1)) - 1 = n - (r₀ - u) by omega,
                show r₀ - (u + 1) - 1 = r₀ - (u + 2) by omega,
                show n - (r₀ - (u + 1)) + 1 = n - (r₀ - (u + 2)) by omega] at hlc
              nlinarith
          have hchain : ∀ u : ℕ, u + 1 ≤ r₀ →
              d (r₀ - (u + 1), n - (r₀ - (u + 1))) < d (r₀, n - r₀) := by
            intro u hu
            induction u with
            | zero => simpa using hdec0
            | succ u ih => exact (hstep_up (u + 1) hu).trans (ih (by omega))
          have hk_eq : k = r₀ - (t + 1) := by omega
          rw [hk_eq]
          exact hchain t (by omega)
        by_contra hlt; push Not at hlt
        linarith [hdec_all (rMaxLeft d n) hlt, le_at_rMaxLeft d hr₀_le_n]

/-- Uniform window localization around `xiCrit Φ z w` (Claim 4 of Proposition 3.5, also used in
`massConcentrationOnCritDirection`): for every $\delta_1 > 0$, there exists $N_0 \ge 1$ independent
of $(z, w)$ such that for all $n \ge N_0$, all $z > 0, w > 0$, and all $r \le n$ with
$r_m(n) - \delta_1 n \le r \le r^m(n) + \delta_1 n$,
$|(r + 1)/(n + 1) - \xi_{\mathrm{crit}}(z, w)| \le 3 \delta_1$. -/
theorem rMax_localization_uniform {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ z w : ℝ, 0 < z → 0 < w →
      let d := equil Q z w
      (∀ r : ℕ, r ≤ n →
        (rMaxLeft d n : ℝ) - δ₁ * (n : ℝ) ≤ (r : ℝ) →
        (r : ℝ) ≤ (rMaxRight d n : ℝ) + δ₁ * (n : ℝ) →
        |((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - xiCrit Φ z w| ≤ 3 * δ₁) ∧
      |((rMaxRight d n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - xiCrit Φ z w| ≤ 2 * δ₁ ∧
      |(rMaxRight d n : ℝ) / ((n + 1 : ℕ) : ℝ) - xiCrit Φ z w| ≤ 2 * δ₁ := by
  obtain ⟨N₁, hN₁_pos, hN₁⟩ := rMax_bounds_uniform hG hδ₁
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ₁)
  refine ⟨max N₁ N₂, hN₁_pos.trans (le_max_left _ _), fun n hn z w hz hw ↦ ?_⟩
  intro d
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hhi, hlo⟩ := hN₁ n hn1 z w hz hw
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_le : 1 / ((n + 1 : ℕ) : ℝ) ≤ δ₁ := by
    rw [div_le_iff₀ hn1_pos]
    have hgt : 1 / δ₁ < ((n + 1 : ℕ) : ℝ) := by
      have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
      push_cast; linarith
    have := (div_lt_iff₀ hδ₁).mp hgt
    linarith
  have hfrac_le : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hn1_pos).mpr (Nat.cast_le.mpr (by omega))
  have hrm_le_rM : (rMaxLeft d n : ℝ) ≤ (rMaxRight d n : ℝ) :=
    Nat.cast_le.mpr (rMaxLeft_le_rMaxRight d n)
  have hrM_plus : ((rMaxRight d n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) =
      (rMaxRight d n : ℝ) / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [← add_div]; push_cast; rfl
  have hrM_up : ((rMaxRight d n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - xiCrit Φ z w ≤ 2 * δ₁ := by
    rw [hrM_plus]; linarith
  have hrM_dn : xiCrit Φ z w - ((rMaxRight d n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ δ₁ := by
    have h1 : ((rMaxLeft d n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        ((rMaxRight d n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (by linarith [rMaxLeft_le_rMaxRight d n]))
        hn1_pos.le
    linarith
  refine ⟨fun r _ hlow hhigh ↦ ?_, abs_le.mpr ⟨by linarith, hrM_up⟩, ?_⟩
  · rw [abs_le]
    have h1 : ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        ((rMaxRight d n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) + δ₁ * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      have hadd : ((r + 1 : ℕ) : ℝ) ≤ ((rMaxRight d n + 1 : ℕ) : ℝ) + δ₁ * (n : ℝ) := by
        push_cast; linarith
      calc ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
          ≤ (((rMaxRight d n + 1 : ℕ) : ℝ) + δ₁ * (n : ℝ)) / ((n + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hadd hn1_pos.le
        _ = ((rMaxRight d n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) +
              δ₁ * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by ring
    have h2 : ((rMaxLeft d n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) -
        δ₁ * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      have hsub : ((rMaxLeft d n + 1 : ℕ) : ℝ) - δ₁ * (n : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      calc ((rMaxLeft d n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) -
            δ₁ * ((n : ℝ) / ((n + 1 : ℕ) : ℝ))
          = (((rMaxLeft d n + 1 : ℕ) : ℝ) - δ₁ * (n : ℝ)) / ((n + 1 : ℕ) : ℝ) := by ring
        _ ≤ ((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hsub hn1_pos.le
    have hδ_le : δ₁ * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ δ₁ := by nlinarith
    exact ⟨by linarith, by linarith⟩
  · rw [abs_le]
    exact ⟨by linarith [hrM_plus, hrM_dn, hinv_le], by linarith⟩

/-- Pointwise form of `rMax_localization_uniform` for a fixed pair $z > 0, w > 0$, directly matching
Equation (1) of `proofs/massConcentrationOnCritDirection.tex`. -/
theorem rMax_localization {Q : ℕ × ℕ → ℝ} {Φ : ℝ → ℝ} {f g : ℕ × ℕ → ℝ}
    (hG : HasGibbsFreeEnergyDecomp Q Φ f g) {z w δ₁ : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hδ₁ : 0 < δ₁) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ r : ℕ, r ≤ n →
      (rMaxLeft (equil Q z w) n : ℝ) - δ₁ * (n : ℝ) ≤ (r : ℝ) →
      (r : ℝ) ≤ (rMaxRight (equil Q z w) n : ℝ) + δ₁ * (n : ℝ) →
      |((r + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - xiCrit Φ z w| ≤ 3 * δ₁ := by
  obtain ⟨N₀, _, hN₀⟩ := rMax_localization_uniform hG hδ₁
  exact ⟨N₀, fun n hn ↦ (hN₀ n hn z w hz hw).1⟩

end Papers.arxiv_2609_29891
