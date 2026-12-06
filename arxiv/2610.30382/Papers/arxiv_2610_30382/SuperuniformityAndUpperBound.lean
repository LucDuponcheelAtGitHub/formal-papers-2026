module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.IncreasingSubsequence.Asymptotics
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2610_30382.Defs
import all Papers.arxiv_2610_30382.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Superuniformity, Density Upper Bounds, Uniform LIS Moments, and McDiarmid's Inequality

This module formalizes core probabilistic results of Borga and Dubach, *The longest increasing
subsequences of Luce permutations and permutons* (`arXiv:2610.30382`):

- **Lemma 2.12** (`monotoneOn_exp_ratio`, `monotoneOn_one_sub_exp`): monotonicity of
  $\theta \mapsto (1 - e^{-\theta u}) / (1 - e^{-\theta v})$ and $\theta \mapsto 1 - e^{-\theta u}$.
- **Proposition 2.13** (`superuniformity_finite`, `superuniformity_top`,
  `superuniformity_expMeasure`, and expectation corollaries): superuniformity of the LIS of
  independent (possibly conditioned) exponential variables with non-increasing rates.
- **Lemma 2.15** (`lis_tail_le_of_density_le`, `lis_expectation_le_of_density_le`): exponential
  tail and expectation upper bounds on the LIS under uniform density domination $g_i \le R g$.
- **Lemma 3.9** (`lis_high_exponentials_tail_le`, `lis_high_exponentials_expectation_le`): upper
  bounds for independent exponentials conditioned to exceed $A > 0$.
- **Theorem 1.1** (`uniform_lis_tendstoInProb`, `uniform_lis_tendsto_moments`,
  `uniformExpectedLis_div_sqrt_tendsto`): convergence in probability and of all positive moments
  of $\mathrm{LIS}(\sigma_n) / \sqrt{n}$ to $2$ for uniform permutations.
- **Theorem 2.16** (`mcdiarmid_inequality`): McDiarmid's bounded-differences inequality.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators ProbabilityTheory

/-! ### Shared Product-Measure and Rank-Symmetry Helpers -/

private lemma ae_injective_pi_of_nullSingleton {k : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ y : Fin k → ℝ ∂(Measure.pi fun _ : Fin k ↦ ν), Function.Injective y := by
  let P : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ ν
  have hpair : ∀ i j : Fin k, i ≠ j → ∀ᵐ y ∂P, y i ≠ y j := by
    intro i j hij
    have hind : IndepFun (Function.eval i) (Function.eval j) P :=
      (iIndepFun_pi (μ := fun _ : Fin k ↦ ν) (fun _ ↦ aemeasurable_id)).indepFun hij
    have hmap : P.map (fun y : Fin k → ℝ ↦ (y i, y j)) = ν.prod ν := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable] at hind
      rw [hind, (measurePreserving_eval (fun _ : Fin k ↦ ν) i).map_eq,
        (measurePreserving_eval (fun _ : Fin k ↦ ν) j).map_eq]
    have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hdiag_zero : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply hdiag_meas]
      have hsec : ∀ x : ℝ, ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
        have heq : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext z; simp [eq_comm]
        rw [heq, measure_singleton]
      simp_rw [hsec]; simp
    rw [ae_iff]
    have hpre : {y : Fin k → ℝ | ¬ y i ≠ y j} =
        (fun y : Fin k → ℝ ↦ (y i, y j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by ext y; simp
    rw [hpre, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
      hdiag_meas, hmap, hdiag_zero]
  have hall : ∀ᵐ y ∂P, ∀ i j : Fin k, i ≠ j → y i ≠ y j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      if hij : i = j then ae_of_all _ fun _ h ↦ absurd hij h
      else (hpair i j hij).mono fun _ hy _ ↦ hy
  filter_upwards [hall] with y hy i j hij
  by_contra hne
  exact hy i j hne hij

private lemma map_inducedPerm_pi_eq_uniformMeasure {k : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    @Measure.map _ _ _ ⊤ inducedPerm (Measure.pi fun _ : Fin k ↦ ν) =
      @Equiv.Perm.uniformMeasure (Fin k) ⊤ := by
  let _ : MeasurableSpace (Equiv.Perm (Fin k)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin k)) := ⟨fun _ ↦ trivial⟩
  let P : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ ν
  have hconst : ∀ σ : Equiv.Perm (Fin k),
      (P.map inducedPerm) {σ} = (P.map inducedPerm) {1} := by
    intro σ
    rw [Measure.map_apply measurable_inducedPerm (measurableSet_singleton σ),
      Measure.map_apply measurable_inducedPerm (measurableSet_singleton 1)]
    let φ : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm
    have hmp : MeasurePreserving φ P P :=
      measurePreserving_piCongrLeft (fun _ : Fin k ↦ ν) σ.symm
    have hφ_apply : ∀ (y : Fin k → ℝ) (i : Fin k), φ y i = y (σ i) := fun y i ↦ by
      change Equiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm y i = y (σ i)
      simp [Equiv.piCongrLeft_apply]
    have hpre_eq : φ ⁻¹' (inducedPerm ⁻¹' {σ}) =ᵐ[P] inducedPerm ⁻¹' {1} := by
      filter_upwards [ae_injective_pi_of_nullSingleton (k := k) (ν := ν)] with y hy
      have hyσ : Function.Injective (φ y) := fun a b hab ↦
        σ.injective (hy (by simpa [hφ_apply] using hab))
      have hiff : inducedPerm (φ y) = σ ↔ inducedPerm y = 1 := by
        rw [inducedPerm_eq_iff hyσ σ, inducedPerm_eq_iff hy 1]
        have hfun : (fun j ↦ φ y (σ⁻¹ j)) = fun j ↦ y ((1 : Equiv.Perm (Fin k))⁻¹ j) :=
          funext fun j ↦ by rw [hφ_apply]; simp
        rw [hfun]
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using hiff
    have hms : NullMeasurableSet (inducedPerm ⁻¹' {σ}) P :=
      (measurable_inducedPerm (measurableSet_singleton σ)).nullMeasurableSet
    rw [← hmp.measure_preimage hms, measure_congr hpre_eq]
  have _ : IsProbabilityMeasure (P.map inducedPerm) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inducedPerm.aemeasurable).mpr inferInstance
  have hdisj_all : Set.PairwiseDisjoint ((Finset.univ : Finset (Equiv.Perm (Fin k))) : Set _)
      (fun σ : Equiv.Perm (Fin k) ↦ ({σ} : Set (Equiv.Perm (Fin k)))) := fun _ _ _ _ hne ↦
    Set.disjoint_singleton.mpr hne
  have hsum : ∑ σ : Equiv.Perm (Fin k), (P.map inducedPerm) {σ} = 1 := by
    have huniv : (Set.univ : Set (Equiv.Perm (Fin k))) =
        ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), {σ} := by ext σ; simp
    rw [← measure_biUnion_finset hdisj_all (fun _ _ ↦ measurableSet_singleton _), ← huniv,
      measure_univ]
  have hc : (k.factorial : ℝ≥0∞) * (P.map inducedPerm) {1} = 1 := by
    calc
      (k.factorial : ℝ≥0∞) * (P.map inducedPerm) {1}
        = ∑ _σ : Equiv.Perm (Fin k), (P.map inducedPerm) {1} := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin k), (P.map inducedPerm) {σ} :=
            Finset.sum_congr rfl fun σ _ ↦ (hconst σ).symm
      _ = 1 := hsum
  have hval : ∀ σ : Equiv.Perm (Fin k), (P.map inducedPerm) {σ} = (k.factorial : ℝ≥0∞)⁻¹ := by
    intro σ
    rw [hconst σ]
    have hfac0 : (k.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc
      (P.map inducedPerm) {1}
        = (k.factorial : ℝ≥0∞)⁻¹ * ((k.factorial : ℝ≥0∞) * (P.map inducedPerm) {1}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hfac0 (ENNReal.natCast_ne_top _), one_mul]
      _ = (k.factorial : ℝ≥0∞)⁻¹ := by rw [hc, mul_one]
  ext s _
  have hs_eq : s = ⋃ σ ∈ s.toFinite.toFinset, ({σ} : Set (Equiv.Perm (Fin k))) := by ext σ; simp
  have hdisj : Set.PairwiseDisjoint (s.toFinite.toFinset : Set (Equiv.Perm (Fin k)))
      (fun σ : Equiv.Perm (Fin k) ↦ ({σ} : Set (Equiv.Perm (Fin k)))) := fun _ _ _ _ hne ↦
    Set.disjoint_singleton.mpr hne
  conv_lhs => rw [hs_eq]
  conv_rhs => rw [hs_eq]
  rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [hval σ, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]

private lemma pi_strictMono_eq_inv_factorial {ℓ : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (Measure.pi fun _ : Fin ℓ ↦ ν) {y : Fin ℓ → ℝ | StrictMono y} = (ℓ.factorial : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace (Equiv.Perm (Fin ℓ)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin ℓ)) := ⟨fun _ ↦ trivial⟩
  let P : Measure (Fin ℓ → ℝ) := Measure.pi fun _ : Fin ℓ ↦ ν
  have hcongr :
      {y : Fin ℓ → ℝ | StrictMono y} =ᵐ[P] inducedPerm ⁻¹' {(1 : Equiv.Perm (Fin ℓ))} := by
    filter_upwards [ae_injective_pi_of_nullSingleton (k := ℓ) (ν := ν)] with y hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff, inducedPerm_eq_iff hy 1,
      inv_one, Equiv.Perm.coe_one, id_eq]
  rw [measure_congr hcongr, ← Measure.map_apply measurable_inducedPerm (measurableSet_singleton 1),
    map_inducedPerm_pi_eq_uniformMeasure, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]

/-! ### 1. Lemma 2.12: Monotonicity of Exponential Ratios -/

/-- **Lemma 2.12 (infinite case)**: for $u \ge 0$, $\theta \mapsto 1 - e^{-\theta u}$ is
non-decreasing on $[0, \infty)$. -/
theorem monotoneOn_one_sub_exp {u : ℝ} (hu : 0 ≤ u) :
    MonotoneOn (fun θ : ℝ ↦ 1 - Real.exp (-θ * u)) (Ici 0) := by
  intro θ₁ _ θ₂ _ hle
  linarith [Real.exp_le_exp.mpr (show -θ₂ * u ≤ -θ₁ * u by nlinarith)]

/-- **Lemma 2.12 (`lem: increasing ratio of exponentials`)**: for $0 \le u \le v$ with $v > 0$,
the ratio $\theta \mapsto \frac{1 - e^{-\theta u}}{1 - e^{-\theta v}}$ is non-decreasing on
$(0, \infty)$. -/
theorem monotoneOn_exp_ratio {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) :
    MonotoneOn (fun θ : ℝ ↦ (1 - Real.exp (-θ * u)) / (1 - Real.exp (-θ * v))) (Ioi 0) := by
  let h : ℝ → ℝ := fun θ ↦ u * Real.exp (θ * v) - v * Real.exp (θ * u) + (v - u)
  have hh_deriv : ∀ θ : ℝ,
      HasDerivAt h (u * v * (Real.exp (θ * v) - Real.exp (θ * u))) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun x ↦ u * Real.exp (x * v)) (u * (Real.exp (θ * v) * v)) θ := by
      simpa using ((hasDerivAt_id θ).mul_const v).exp.const_mul u
    have h2 : HasDerivAt (fun x ↦ v * Real.exp (x * u)) (v * (Real.exp (θ * u) * u)) θ := by
      simpa using ((hasDerivAt_id θ).mul_const u).exp.const_mul v
    convert (h1.sub h2).add_const (v - u) using 1; ring
  have hh_mono : MonotoneOn h (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun θ _ ↦ (hh_deriv θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hh_deriv θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ by
        rw [interior_Ici] at hθ
        rw [(hh_deriv θ).deriv]
        exact mul_nonneg (mul_nonneg hu hv.le)
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hθ.le))))
  have hh_nonneg : ∀ θ : ℝ, 0 ≤ θ → 0 ≤ h θ := fun θ hθ ↦ by
    have h0 : h 0 = 0 := by simp [h]
    exact h0 ▸ hh_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hθ hθ
  let f : ℝ → ℝ := fun θ ↦ (1 - Real.exp (-θ * u)) / (1 - Real.exp (-θ * v))
  have hf_denom_pos : ∀ θ ∈ Ioi (0 : ℝ), 0 < 1 - Real.exp (-θ * v) := fun θ hθ ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hθ]))
  have hf_deriv : ∀ θ ∈ Ioi (0 : ℝ),
      HasDerivAt f
        ((u * Real.exp (-θ * u) * (1 - Real.exp (-θ * v)) -
          (1 - Real.exp (-θ * u)) * (v * Real.exp (-θ * v))) /
          (1 - Real.exp (-θ * v)) ^ 2) θ := fun θ hθ ↦ by
    have hnum : HasDerivAt (fun x ↦ 1 - Real.exp (-x * u)) (u * Real.exp (-θ * u)) θ := by
      have ha : HasDerivAt (fun x ↦ -x * u) (-u) θ := by
        simpa using (hasDerivAt_id θ).neg.mul_const u
      convert (hasDerivAt_const θ (1 : ℝ)).sub ha.exp using 1; ring
    have hden : HasDerivAt (fun x ↦ 1 - Real.exp (-x * v)) (v * Real.exp (-θ * v)) θ := by
      have ha : HasDerivAt (fun x ↦ -x * v) (-v) θ := by
        simpa using (hasDerivAt_id θ).neg.mul_const v
      convert (hasDerivAt_const θ (1 : ℝ)).sub ha.exp using 1; ring
    exact hnum.div hden (hf_denom_pos θ hθ).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun θ hθ ↦ (hf_deriv θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ ↦
      (hf_deriv θ (by simpa [interior_Ioi] using hθ)).differentiableAt.differentiableWithinAt)
    ?_
  intro θ hθ
  rw [interior_Ioi] at hθ
  rw [(hf_deriv θ hθ).deriv]
  refine div_nonneg ?_ (sq_nonneg _)
  have he1 : Real.exp (θ * (u + v)) * Real.exp (-θ * u) = Real.exp (θ * v) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (θ * (u + v)) * Real.exp (-θ * v) = Real.exp (θ * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : Real.exp (θ * (u + v)) *
      (u * Real.exp (-θ * u) * (1 - Real.exp (-θ * v)) -
        (1 - Real.exp (-θ * u)) * (v * Real.exp (-θ * v))) = h θ := by
    dsimp only [h]
    calc
      Real.exp (θ * (u + v)) *
          (u * Real.exp (-θ * u) * (1 - Real.exp (-θ * v)) -
            (1 - Real.exp (-θ * u)) * (v * Real.exp (-θ * v)))
        = u * (Real.exp (θ * (u + v)) * Real.exp (-θ * u)) -
            u * (Real.exp (θ * (u + v)) * Real.exp (-θ * u) * Real.exp (-θ * v)) -
            v * (Real.exp (θ * (u + v)) * Real.exp (-θ * v)) +
            v * (Real.exp (θ * (u + v)) * Real.exp (-θ * u) * Real.exp (-θ * v)) := by ring
      _ = u * Real.exp (θ * v) - v * Real.exp (θ * u) + (v - u) := by
            rw [he1, he2, ← Real.exp_add, show θ * v + -θ * v = 0 by ring, Real.exp_zero]; ring
  exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hh_nonneg θ (Set.mem_Ioi.mp hθ).le)
    (Real.exp_pos _)

/-! ### 2. Proposition 2.13: Superuniformity of Conditioned Exponentials -/

private lemma expMeasure_Iic {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (Iic x) = ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iic,
    lintegral_exponentialPDF_eq_antiDeriv hr x]

private lemma expMeasure_Icc {r c d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hcd : c ≤ d) :
    expMeasure r (Icc c d) = ENNReal.ofReal (Real.exp (-(r * c)) - Real.exp (-(r * d))) := by
  have _ := isProbabilityMeasure_expMeasure hr
  have hIoc : expMeasure r (Icc c d) = expMeasure r (Ioc c d) := by
    have hdiff : Icc c d = {c} ∪ Ioc c d := by
      ext x; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm)
        (fun h ↦ Or.inr ⟨h, h2⟩), fun h ↦ h.elim (fun h ↦ ⟨h.symm.le, h ▸ hcd⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩
    rw [hdiff]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [measure_singleton, zero_add]))
      (measure_mono Set.subset_union_right)
  have hsub : Ioc c d = Iic d \ Iic c := by ext x; simp
  rw [hIoc, hsub, measure_sdiff (Set.Iic_subset_Iic.mpr hcd) measurableSet_Iic.nullMeasurableSet
    (measure_ne_top _ _), expMeasure_Iic hr d, expMeasure_Iic hr c,
    ite_eq_left (hc.trans hcd), ite_eq_left hc,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  congr 1; ring

private lemma expMeasure_Ici {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    expMeasure r (Ici c) = ENNReal.ofReal (Real.exp (-(r * c))) := by
  have _ := isProbabilityMeasure_expMeasure hr
  have hIoi : expMeasure r (Ici c) = expMeasure r (Ioi c) := by
    have hdiff : Ici c = {c} ∪ Ioi c := by
      ext x; simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
      exact ⟨fun h ↦ (eq_or_lt_of_le h).elim (fun e ↦ Or.inl e.symm) Or.inr,
        fun h ↦ h.elim (fun e ↦ e.symm.le) le_of_lt⟩
    rw [hdiff]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [measure_singleton, zero_add]))
      (measure_mono Set.subset_union_right)
  rw [hIoi, ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, expMeasure_Iic hr c,
    ite_eq_left hc, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  congr 1; ring

private lemma expMeasure_Icc_ne_zero {r c d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hcd : c < d) :
    expMeasure r (Icc c d) ≠ 0 := by
  rw [expMeasure_Icc hr hc hcd.le, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))

private lemma expMeasure_Ici_ne_zero {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    expMeasure r (Ici c) ≠ 0 := by
  rw [expMeasure_Ici hr hc, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact Real.exp_pos _

private noncomputable def expCondFiniteQuantile (r c d u : ℝ) : ℝ :=
  c - (1 / r) * Real.log (1 - u * (1 - Real.exp (-r * (d - c))))

private noncomputable def expCondTopQuantile (r c u : ℝ) : ℝ :=
  c - (1 / r) * Real.log (1 - u)

private lemma expCondFiniteQuantile_le_iff {r c d u t : ℝ} (hr : 0 < r) (hcd : c < d)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    expCondFiniteQuantile r c d u ≤ t ↔
      u ≤ (1 - Real.exp (-r * (t - c))) / (1 - Real.exp (-r * (d - c))) := by
  have hden : 0 < 1 - Real.exp (-r * (d - c)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have harg : 0 < 1 - u * (1 - Real.exp (-r * (d - c))) := by
    nlinarith [mul_lt_mul_of_pos_right hu.2 hden, Real.exp_pos (-r * (d - c))]
  rw [expCondFiniteQuantile, sub_le_iff_le_add, ← sub_le_iff_le_add', one_div,
    ← div_eq_inv_mul, le_div_iff₀ hr, show (c - t) * r = -r * (t - c) by ring,
    Real.le_log_iff_exp_le harg, le_div_iff₀ hden]
  constructor <;> intro h <;> linarith

private lemma expCondFiniteQuantile_lt_iff {r c d u t : ℝ} (hr : 0 < r) (hcd : c < d)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    expCondFiniteQuantile r c d u < t ↔
      u < (1 - Real.exp (-r * (t - c))) / (1 - Real.exp (-r * (d - c))) := by
  have hden : 0 < 1 - Real.exp (-r * (d - c)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have harg : 0 < 1 - u * (1 - Real.exp (-r * (d - c))) := by
    nlinarith [mul_lt_mul_of_pos_right hu.2 hden, Real.exp_pos (-r * (d - c))]
  rw [expCondFiniteQuantile, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', one_div,
    ← div_eq_inv_mul, lt_div_iff₀ hr, show (c - t) * r = -r * (t - c) by ring,
    Real.lt_log_iff_exp_lt harg, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

private lemma expCondFiniteQuantile_mem_Ioo {r c d u : ℝ} (hr : 0 < r) (hcd : c < d)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    expCondFiniteQuantile r c d u ∈ Ioo c d := by
  have hden : 0 < 1 - Real.exp (-r * (d - c)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  exact ⟨lt_of_not_ge ((expCondFiniteQuantile_le_iff hr hcd hu).not.mpr (by simp [hu.1.not_ge])),
    (expCondFiniteQuantile_lt_iff hr hcd hu).mpr (by rw [div_self hden.ne']; exact hu.2)⟩

private lemma expCondTopQuantile_le_iff {r c u t : ℝ} (hr : 0 < r) (hu : u ∈ Ioo (0 : ℝ) 1) :
    expCondTopQuantile r c u ≤ t ↔ u ≤ 1 - Real.exp (-r * (t - c)) := by
  have harg : 0 < 1 - u := sub_pos.mpr hu.2
  rw [expCondTopQuantile, sub_le_iff_le_add, ← sub_le_iff_le_add', one_div,
    ← div_eq_inv_mul, le_div_iff₀ hr, show (c - t) * r = -r * (t - c) by ring,
    Real.le_log_iff_exp_le harg]
  constructor <;> intro h <;> linarith

private lemma expCondTopQuantile_lt_iff {r c u t : ℝ} (hr : 0 < r) (hu : u ∈ Ioo (0 : ℝ) 1) :
    expCondTopQuantile r c u < t ↔ u < 1 - Real.exp (-r * (t - c)) := by
  have harg : 0 < 1 - u := sub_pos.mpr hu.2
  rw [expCondTopQuantile, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', one_div,
    ← div_eq_inv_mul, lt_div_iff₀ hr, show (c - t) * r = -r * (t - c) by ring,
    Real.lt_log_iff_exp_lt harg]
  constructor <;> intro h <;> linarith

private lemma unitUniformMeasure_map_expCondFiniteQuantile {r c d : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hcd : c < d) :
    unitUniformMeasure.map (expCondFiniteQuantile r c d) = (expMeasure r)[| Icc c d] := by
  have _ := isProbabilityMeasure_expMeasure hr
  have _ : IsProbabilityMeasure ((expMeasure r)[| Icc c d]) :=
    cond_isProbabilityMeasure (expMeasure_Icc_ne_zero hr hc hcd)
  have hmeas : Measurable (expCondFiniteQuantile r c d) :=
    measurable_const.sub (measurable_const.mul (Real.measurable_log.comp
      (measurable_const.sub (measurable_id.mul measurable_const))))
  have _ : IsProbabilityMeasure (unitUniformMeasure.map (expCondFiniteQuantile r c d)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic, cond_apply measurableSet_Icc]
  by_cases htc : t < c
  · have hleft : expCondFiniteQuantile r c d ⁻¹' Iic t =ᵐ[unitUniformMeasure] (∅ : Set ℝ) := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
      simp [not_le.mpr (htc.trans (expCondFiniteQuantile_mem_Ioo hr hcd hu).1)]
    have hinter : Icc c d ∩ Iic t = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_empty_iff_false, iff_false]
      intro ⟨⟨h1, _⟩, h2⟩; linarith
    rw [measure_congr hleft, hinter, measure_empty, measure_empty, mul_zero]
  · push Not at htc
    by_cases htd : t ≤ d
    · let g : ℝ := (1 - Real.exp (-r * (t - c))) / (1 - Real.exp (-r * (d - c)))
      have hg_mem : g ∈ Icc (0 : ℝ) 1 := by
        have hden : 0 < 1 - Real.exp (-r * (d - c)) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
        exact ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hden.le,
          (div_le_one hden).mpr (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1)⟩
      have hleft : expCondFiniteQuantile r c d ⁻¹' Iic t =ᵐ[unitUniformMeasure] Iic g := by
        filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
        exact expCondFiniteQuantile_le_iff hr hcd hu
      have hL : unitUniformMeasure (Iic g) = ENNReal.ofReal g := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top unitUniformMeasure (Iic g)),
          ← measureReal_def, measureReal_Iic_unitUniformMeasure_of_mem_Icc hg_mem]
      have hinter : Icc c d ∩ Iic t = Icc c t := by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans htd⟩, h2⟩⟩
      rw [measure_congr hleft, hL, hinter, expMeasure_Icc hr hc hcd.le, expMeasure_Icc hr hc htc]
      have hpos_d : 0 < Real.exp (-(r * c)) - Real.exp (-(r * d)) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
      rw [← ENNReal.ofReal_inv_of_pos hpos_d, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos_d.le)]
      congr 1
      have hfac_d : Real.exp (-(r * c)) - Real.exp (-(r * d)) =
          Real.exp (-(r * c)) * (1 - Real.exp (-r * (d - c))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have hfac_t : Real.exp (-(r * c)) - Real.exp (-(r * t)) =
          Real.exp (-(r * c)) * (1 - Real.exp (-r * (t - c))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [hfac_d, hfac_t, inv_mul_eq_div, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    · push Not at htd
      have hleft : expCondFiniteQuantile r c d ⁻¹' Iic t =ᵐ[unitUniformMeasure] Set.univ := by
        filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
        simp [((expCondFiniteQuantile_mem_Ioo hr hcd hu).2.trans htd).le]
      have hinter : Icc c d ∩ Iic t = Icc c d :=
        Set.inter_eq_left.mpr fun _ hx ↦ hx.2.trans htd.le
      rw [measure_congr hleft, hinter, measure_univ,
        ENNReal.inv_mul_cancel (expMeasure_Icc_ne_zero hr hc hcd) (measure_ne_top _ _)]

private lemma unitUniformMeasure_map_expCondTopQuantile {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    unitUniformMeasure.map (expCondTopQuantile r c) = (expMeasure r)[| Ici c] := by
  have _ := isProbabilityMeasure_expMeasure hr
  have _ : IsProbabilityMeasure ((expMeasure r)[| Ici c]) :=
    cond_isProbabilityMeasure (expMeasure_Ici_ne_zero hr hc)
  have hmeas : Measurable (expCondTopQuantile r c) :=
    measurable_const.sub (measurable_const.mul (Real.measurable_log.comp
      (measurable_const.sub measurable_id)))
  have _ : IsProbabilityMeasure (unitUniformMeasure.map (expCondTopQuantile r c)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic, cond_apply measurableSet_Ici]
  by_cases htc : t < c
  · have hleft : expCondTopQuantile r c ⁻¹' Iic t =ᵐ[unitUniformMeasure] (∅ : Set ℝ) := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
      have hgt : c < expCondTopQuantile r c u :=
        lt_of_not_ge ((expCondTopQuantile_le_iff hr hu).not.mpr (by simp [hu.1.not_ge]))
      simp [not_le.mpr (htc.trans hgt)]
    have hinter : Ici c ∩ Iic t = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Iic, mem_empty_iff_false, iff_false]
      intro ⟨h1, h2⟩; linarith
    rw [measure_congr hleft, hinter, measure_empty, measure_empty, mul_zero]
  · push Not at htc
    let g : ℝ := 1 - Real.exp (-r * (t - c))
    have hg_mem : g ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)),
        sub_le_self 1 (Real.exp_nonneg _)⟩
    have hleft : expCondTopQuantile r c ⁻¹' Iic t =ᵐ[unitUniformMeasure] Iic g := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
      exact expCondTopQuantile_le_iff hr hu
    have hL : unitUniformMeasure (Iic g) = ENNReal.ofReal g := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top unitUniformMeasure (Iic g)),
        ← measureReal_def, measureReal_Iic_unitUniformMeasure_of_mem_Icc hg_mem]
    have hinter : Ici c ∩ Iic t = Icc c t := rfl
    rw [measure_congr hleft, hL, hinter, expMeasure_Ici hr hc, expMeasure_Icc hr hc htc,
      ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_nonneg _))]
    congr 1
    have hfac : Real.exp (-(r * c)) - Real.exp (-(r * t)) =
        Real.exp (-(r * c)) * (1 - Real.exp (-r * (t - c))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hfac, inv_mul_cancel_left₀ (Real.exp_pos _).ne']

private lemma stochDom_of_quantile_coupling {k : ℕ} (μ : Fin k → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (Q : Fin k → ℝ → ℝ)
    (hmeas : ∀ i, Measurable (Q i))
    (hmap : ∀ i, unitUniformMeasure.map (Q i) = μ i)
    (hord : ∀ i j : Fin k, i < j → ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      u < v → Q i u < Q j v) :
    @StochDom _ _ _ ⊤ (Measure.pi μ) (fun z ↦ (seqLIS z : ℝ))
      (@Equiv.Perm.uniformMeasure (Fin k) ⊤) (fun σ ↦ (σ.lis : ℝ)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin k)) := ⊤
  let P_U : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ unitUniformMeasure
  let Φ : (Fin k → ℝ) → (Fin k → ℝ) := fun u i ↦ Q i (u i)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun i ↦ (hmeas i).comp (measurable_pi_apply i)
  have hΦ_map : P_U.map Φ = Measure.pi μ := by
    have _ : ∀ i : Fin k, SigmaFinite (unitUniformMeasure.map (Q i)) := fun i ↦ by
      rw [hmap i]; infer_instance
    rw [Measure.pi_map_pi (fun i ↦ (hmeas i).aemeasurable)]
    simp_rw [hmap]
  have hae_Ioo : ∀ᵐ u ∂P_U, ∀ i : Fin k, u i ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin k ↦ unitUniformMeasure) i).quasiMeasurePreserving.ae
        ae_mem_Ioo_unitUniformMeasure
  have hae_le : ∀ᵐ u ∂P_U, (seqLIS u : ℝ) ≤ (seqLIS (Φ u) : ℝ) := by
    filter_upwards [hae_Ioo] with u hu
    refine Nat.cast_le.mpr ?_
    obtain ⟨s, hs, hcard⟩ := exists_card_eq_seqLIS u
    exact hcard ▸ card_le_seqLIS fun a ha b hb hab ↦
      hord a b hab (u a) (hu a) (u b) (hu b) (hs ha hb hab)
  have hae_perm : ∀ᵐ u ∂P_U, (seqLIS u : ℝ) = ((inducedPerm u).lis : ℝ) := by
    filter_upwards [ae_injective_pi_of_nullSingleton (k := k) (ν := unitUniformMeasure)] with u hu
    rw [seqLIS_eq_lis_inducedPerm hu]
  rw [stochDom_def]
  intro t
  have h1 : (@Measure.real (Equiv.Perm (Fin k)) ⊤ (@Equiv.Perm.uniformMeasure (Fin k) ⊤))
      {σ | t ≤ (σ.lis : ℝ)} =
      P_U.real {u | t ≤ ((inducedPerm u).lis : ℝ)} := by
    have hms : @MeasurableSet (Equiv.Perm (Fin k)) ⊤ {σ | t ≤ (σ.lis : ℝ)} := trivial
    rw [← map_inducedPerm_pi_eq_uniformMeasure (k := k) (ν := unitUniformMeasure),
      map_measureReal_apply measurable_inducedPerm hms]
    rfl
  have h2 : P_U.real {u | t ≤ ((inducedPerm u).lis : ℝ)} = P_U.real {u | t ≤ (seqLIS u : ℝ)} := by
    refine measureReal_congr ?_
    filter_upwards [hae_perm] with u hu
    simp [hu]
  have h3 : P_U.real {u | t ≤ (seqLIS u : ℝ)} ≤ P_U.real {u | t ≤ (seqLIS (Φ u) : ℝ)} :=
    (stochDom_def ..).mp (StochDom.of_le_ae hae_le) t
  have h4 : P_U.real {u | t ≤ (seqLIS (Φ u) : ℝ)} =
      (Measure.pi μ).real {z | t ≤ (seqLIS z : ℝ)} := by
    have hms : MeasurableSet {z : Fin k → ℝ | t ≤ (seqLIS z : ℝ)} :=
      measurableSet_le measurable_const (measurable_from_top.comp measurable_seqLIS)
    rw [← hΦ_map, map_measureReal_apply hΦ_meas hms]
    rfl
  linarith

/-- **Proposition 2.13 (`prop: superuniformity property`, finite interval $[c, d]$)**:
if $\theta_0 \ge \dots \ge \theta_{k-1} > 0$ and $0 \le c < d$, then the LIS of independent
$\mathrm{Exp}(\theta_i)$ variables conditioned on $[c, d]$ stochastically dominates the LIS of a
uniform permutation in $\mathfrak{S}_k$. -/
theorem superuniformity_finite {k : ℕ} {θ : Fin k → ℝ} (hθ_anti : Antitone θ)
    (hθ_pos : ∀ i, 0 < θ i) {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) :
    @StochDom _ _ _ ⊤ (Measure.pi fun i : Fin k ↦ (expMeasure (θ i))[| Icc c d])
      (fun z ↦ (seqLIS z : ℝ)) (@Equiv.Perm.uniformMeasure (Fin k) ⊤) (fun σ ↦ (σ.lis : ℝ)) := by
  have _ : ∀ i : Fin k, IsProbabilityMeasure ((expMeasure (θ i))[| Icc c d]) := fun i ↦ by
    have _ := isProbabilityMeasure_expMeasure (hθ_pos i)
    exact cond_isProbabilityMeasure (expMeasure_Icc_ne_zero (hθ_pos i) hc hcd)
  refine stochDom_of_quantile_coupling (fun i ↦ (expMeasure (θ i))[| Icc c d])
    (fun i u ↦ expCondFiniteQuantile (θ i) c d u)
    (fun i ↦ measurable_const.sub (measurable_const.mul (Real.measurable_log.comp
      (measurable_const.sub (measurable_id.mul measurable_const)))))
    (fun i ↦ unitUniformMeasure_map_expCondFiniteQuantile (hθ_pos i) hc hcd) ?_
  intro i j hij u hu v hv huv
  let t : ℝ := expCondFiniteQuantile (θ j) c d v
  have ht_Ioo : t ∈ Ioo c d := expCondFiniteQuantile_mem_Ioo (hθ_pos j) hcd hv
  have hGt : (1 - Real.exp (-θ j * (t - c))) / (1 - Real.exp (-θ j * (d - c))) = v :=
    le_antisymm (not_lt.mp ((expCondFiniteQuantile_lt_iff (hθ_pos j) hcd hv).not.mp (lt_irrefl t)))
      ((expCondFiniteQuantile_le_iff (hθ_pos j) hcd hv).mp le_rfl)
  have hmono := monotoneOn_exp_ratio (sub_nonneg.mpr ht_Ioo.1.le)
    (sub_le_sub_right ht_Ioo.2.le c) (sub_pos.mpr hcd) (hθ_pos j) (hθ_pos i) (hθ_anti hij.le)
  exact (expCondFiniteQuantile_lt_iff (hθ_pos i) hcd hu).mpr
    (huv.trans_le (hGt.symm.trans_le hmono))

/-- **Proposition 2.13 (`prop: superuniformity property`, half-line $[c, \infty)$)**:
if $\theta_0 \ge \dots \ge \theta_{k-1} > 0$ and $0 \le c$, then the LIS of independent
$\mathrm{Exp}(\theta_i)$ variables conditioned on $[c, \infty)$ stochastically dominates the LIS
of a uniform permutation in $\mathfrak{S}_k$. -/
theorem superuniformity_top {k : ℕ} {θ : Fin k → ℝ} (hθ_anti : Antitone θ)
    (hθ_pos : ∀ i, 0 < θ i) {c : ℝ} (hc : 0 ≤ c) :
    @StochDom _ _ _ ⊤ (Measure.pi fun i : Fin k ↦ (expMeasure (θ i))[| Ici c])
      (fun z ↦ (seqLIS z : ℝ)) (@Equiv.Perm.uniformMeasure (Fin k) ⊤) (fun σ ↦ (σ.lis : ℝ)) := by
  have _ : ∀ i : Fin k, IsProbabilityMeasure ((expMeasure (θ i))[| Ici c]) := fun i ↦ by
    have _ := isProbabilityMeasure_expMeasure (hθ_pos i)
    exact cond_isProbabilityMeasure (expMeasure_Ici_ne_zero (hθ_pos i) hc)
  refine stochDom_of_quantile_coupling (fun i ↦ (expMeasure (θ i))[| Ici c])
    (fun i u ↦ expCondTopQuantile (θ i) c u)
    (fun i ↦ measurable_const.sub (measurable_const.mul (Real.measurable_log.comp
      (measurable_const.sub measurable_id))))
    (fun i ↦ unitUniformMeasure_map_expCondTopQuantile (hθ_pos i) hc) ?_
  intro i j hij u hu v hv huv
  let t : ℝ := expCondTopQuantile (θ j) c v
  have ht_ge : c ≤ t :=
    (lt_of_not_ge ((expCondTopQuantile_le_iff (hθ_pos j) hv).not.mpr (by simp [hv.1.not_ge]))).le
  have hGt : 1 - Real.exp (-θ j * (t - c)) = v :=
    le_antisymm (not_lt.mp ((expCondTopQuantile_lt_iff (hθ_pos j) hv).not.mp (lt_irrefl t)))
      ((expCondTopQuantile_le_iff (hθ_pos j) hv).mp le_rfl)
  have hmono := monotoneOn_one_sub_exp (sub_nonneg.mpr ht_ge)
    (hθ_pos j).le (hθ_pos i).le (hθ_anti hij.le)
  exact (expCondTopQuantile_lt_iff (hθ_pos i) hu).mpr (huv.trans_le (hGt.symm.trans_le hmono))

private lemma expMeasure_cond_Ici_zero {r : ℝ} (hr : 0 < r) :
    (expMeasure r)[| Ici (0 : ℝ)] = expMeasure r := by
  have _ := isProbabilityMeasure_expMeasure hr
  have hone : expMeasure r (Ici (0 : ℝ)) = 1 := by rw [expMeasure_Ici hr le_rfl]; simp
  rw [ProbabilityTheory.cond, hone, inv_one, one_smul]
  exact Measure.restrict_eq_self_of_ae_mem
    ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx ↦ hx.le)

/-- **Proposition 2.13 (`prop: superuniformity property`, unconditioned exponentials)**:
if $\theta_0 \ge \dots \ge \theta_{k-1} > 0$, then the LIS of independent $\mathrm{Exp}(\theta_i)$
variables stochastically dominates the LIS of a uniform permutation in $\mathfrak{S}_k$. -/
theorem superuniformity_expMeasure {k : ℕ} {θ : Fin k → ℝ} (hθ_anti : Antitone θ)
    (hθ_pos : ∀ i, 0 < θ i) :
    @StochDom _ _ _ ⊤ (Measure.pi fun i : Fin k ↦ expMeasure (θ i))
      (fun z ↦ (seqLIS z : ℝ)) (@Equiv.Perm.uniformMeasure (Fin k) ⊤) (fun σ ↦ (σ.lis : ℝ)) := by
  simpa only [expMeasure_cond_Ici_zero (hθ_pos _)] using
    superuniformity_top hθ_anti hθ_pos (c := 0) le_rfl

/-- Expectation corollary of Proposition 2.13 on a finite interval $[c, d]$. -/
theorem integral_seqLIS_ge_uniformExpectedLis_finite {k : ℕ} {θ : Fin k → ℝ}
    (hθ_anti : Antitone θ) (hθ_pos : ∀ i, 0 < θ i) {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) :
    Equiv.Perm.uniformExpectedLis k ≤
      ∫ z, (seqLIS z : ℝ) ∂(Measure.pi fun i : Fin k ↦ (expMeasure (θ i))[| Icc c d]) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin k)) := ⊤
  have _ : ∀ i : Fin k, IsProbabilityMeasure ((expMeasure (θ i))[| Icc c d]) := fun i ↦ by
    have _ := isProbabilityMeasure_expMeasure (hθ_pos i)
    exact cond_isProbabilityMeasure (expMeasure_Icc_ne_zero (hθ_pos i) hc hcd)
  rw [Equiv.Perm.uniformExpectedLis_def]
  exact (superuniformity_finite hθ_anti hθ_pos hc hcd).integral_nat_le
    measurable_seqLIS measurable_from_top seqLIS_le_card Equiv.Perm.lis_le_card

/-- Expectation corollary of Proposition 2.13 on a half-line $[c, \infty)$. -/
theorem integral_seqLIS_ge_uniformExpectedLis_top {k : ℕ} {θ : Fin k → ℝ}
    (hθ_anti : Antitone θ) (hθ_pos : ∀ i, 0 < θ i) {c : ℝ} (hc : 0 ≤ c) :
    Equiv.Perm.uniformExpectedLis k ≤
      ∫ z, (seqLIS z : ℝ) ∂(Measure.pi fun i : Fin k ↦ (expMeasure (θ i))[| Ici c]) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin k)) := ⊤
  have _ : ∀ i : Fin k, IsProbabilityMeasure ((expMeasure (θ i))[| Ici c]) := fun i ↦ by
    have _ := isProbabilityMeasure_expMeasure (hθ_pos i)
    exact cond_isProbabilityMeasure (expMeasure_Ici_ne_zero (hθ_pos i) hc)
  rw [Equiv.Perm.uniformExpectedLis_def]
  exact (superuniformity_top hθ_anti hθ_pos hc).integral_nat_le
    measurable_seqLIS measurable_from_top seqLIS_le_card Equiv.Perm.lis_le_card

/-- Expectation corollary of Proposition 2.13 for unconditioned exponentials. -/
theorem integral_seqLIS_ge_uniformExpectedLis_expMeasure {k : ℕ} {θ : Fin k → ℝ}
    (hθ_anti : Antitone θ) (hθ_pos : ∀ i, 0 < θ i) :
    Equiv.Perm.uniformExpectedLis k ≤
      ∫ z, (seqLIS z : ℝ) ∂(Measure.pi fun i : Fin k ↦ expMeasure (θ i)) := by
  simpa only [expMeasure_cond_Ici_zero (hθ_pos _)] using
    integral_seqLIS_ge_uniformExpectedLis_top hθ_anti hθ_pos (c := 0) le_rfl

/-! ### 3. Lemma 2.15: Upper Bounds from Density Domination -/

private lemma isProbabilityMeasure_withDensity_of_integral_eq_one {g : ℝ → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : ∫ x, g x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  have hint : Integrable g volume := by
    by_contra hnot
    linarith [integral_undef hnot]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg_nonneg), hg_int, ENNReal.ofReal_one]

private lemma pi_le_smul_pi_fin :
    ∀ {ℓ : ℕ} {μ₁ μ₂ : Fin ℓ → Measure ℝ} [∀ k, IsProbabilityMeasure (μ₁ k)]
      [∀ k, IsProbabilityMeasure (μ₂ k)] {c : ℝ≥0∞}, c ≠ ⊤ →
      (∀ k, μ₁ k ≤ c • μ₂ k) → Measure.pi μ₁ ≤ c ^ ℓ • Measure.pi μ₂
  | 0, μ₁, μ₂, _, _, c, _, _ => by
      rw [Measure.pi_of_empty μ₁, Measure.pi_of_empty μ₂]; simp
  | ℓ + 1, μ₁, μ₂, _, _, c, hc, hle => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (ℓ + 1) ↦ ℝ) 0
      have hmp1 := measurePreserving_piFinSuccAbove μ₁ 0
      have hmp2 := measurePreserving_piFinSuccAbove μ₂ 0
      have hprod : (μ₁ 0).prod (Measure.pi fun j : Fin ℓ ↦ μ₁ (Fin.succAbove 0 j)) ≤
          c ^ (ℓ + 1) • ((μ₂ 0).prod (Measure.pi fun j : Fin ℓ ↦ μ₂ (Fin.succAbove 0 j))) := by
        calc
          (μ₁ 0).prod (Measure.pi fun j : Fin ℓ ↦ μ₁ (Fin.succAbove 0 j))
            ≤ (c • μ₂ 0).prod (c ^ ℓ • Measure.pi fun j : Fin ℓ ↦ μ₂ (Fin.succAbove 0 j)) :=
                Measure.prod_mono (hle 0)
                  (pi_le_smul_pi_fin hc fun j ↦ hle (Fin.succAbove 0 j))
          _ = c ^ (ℓ + 1) • ((μ₂ 0).prod (Measure.pi fun j : Fin ℓ ↦ μ₂ (Fin.succAbove 0 j))) := by
                rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_succ']
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      have hes : MeasurableSet (e '' s) := e.measurableEmbedding.measurableSet_image.mpr hs
      have h1s : Measure.pi μ₁ s =
          ((μ₁ 0).prod (Measure.pi fun j : Fin ℓ ↦ μ₁ (Fin.succAbove 0 j))) (e '' s) := by
        rw [← hmp1.measure_preimage hes.nullMeasurableSet]
        congr 1; exact (Equiv.preimage_image e.toEquiv s).symm
      have h2s : Measure.pi μ₂ s =
          ((μ₂ 0).prod (Measure.pi fun j : Fin ℓ ↦ μ₂ (Fin.succAbove 0 j))) (e '' s) := by
        rw [← hmp2.measure_preimage hes.nullMeasurableSet]
        congr 1; exact (Equiv.preimage_image e.toEquiv s).symm
      rw [h1s, smul_apply, h2s, ← smul_apply]
      exact hprod (e '' s)

private lemma seqLIS_tail_stirling_bound {m ℓ : ℕ} (hℓ_pos : 1 ≤ ℓ) (_hℓm : ℓ ≤ m) {R : ℝ}
    (hR : 1 ≤ R) {g_i : Fin m → ℝ → ℝ} (hgi_nonneg : ∀ i x, 0 ≤ g_i i x)
    (hgi_int : ∀ i, ∫ x, g_i i x = 1) {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : ∫ x, g x = 1) (hdom : ∀ i x, g_i i x ≤ R * g x) :
    (Measure.pi fun i : Fin m ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (g_i i x))).real
        {y : Fin m → ℝ | ℓ ≤ seqLIS y} ≤
      ((Real.exp 1 ^ 2 * R * (m : ℝ)) / (ℓ : ℝ) ^ 2) ^ ℓ * (1 / (2 * Real.pi * (ℓ : ℝ))) := by
  classical
  let μ_i : Fin m → Measure ℝ := fun i ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (g_i i x))
  let μ_g : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have _ : ∀ i, IsProbabilityMeasure (μ_i i) := fun i ↦
    isProbabilityMeasure_withDensity_of_integral_eq_one (hgi_nonneg i) (hgi_int i)
  have _ : IsProbabilityMeasure μ_g :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hg_nonneg hg_int
  have _ : NullSingletonClass μ_g := ⟨fun x ↦ by
    rw [withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]⟩
  have hμ_le : ∀ i, μ_i i ≤ ENNReal.ofReal R • μ_g := fun i ↦
    Measure.le_iff.mpr fun s hs ↦ by
      rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (zero_le_one.trans hR)]
      exact ENNReal.ofReal_le_ofReal (hdom i x)
  let P : Measure (Fin m → ℝ) := Measure.pi μ_i
  have _ : IsProbabilityMeasure P := inferInstance
  have hsub_le : ∀ s ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
      P.real {y : Fin m → ℝ | StrictMonoOn y (s : Set (Fin m))} ≤
        R ^ ℓ / (ℓ.factorial : ℝ) := by
    intro s hs
    have hcard : s.card = ℓ := (Finset.mem_powersetCard.mp hs).2
    let idx : Fin ℓ → Fin m := fun k ↦ s.orderEmbOfFin hcard k
    have hidx_sm : StrictMono idx := (s.orderEmbOfFin hcard).strictMono
    let proj : (Fin m → ℝ) → (Fin ℓ → ℝ) := fun y k ↦ y (idx k)
    have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (idx k)
    have hproj_law : P.map proj = Measure.pi (fun k : Fin ℓ ↦ μ_i (idx k)) :=
      (((iIndepFun_pi (μ := μ_i) (fun _ ↦ aemeasurable_id)).precomp hidx_sm.injective).hasLaw_pi
        (fun k ↦ (measurePreserving_eval μ_i (idx k)).hasLaw)).map_eq
    have hset_eq : {y : Fin m → ℝ | StrictMonoOn y (s : Set (Fin m))} =
        proj ⁻¹' {z : Fin ℓ → ℝ | StrictMono z} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      refine ⟨fun h a b hab ↦ h (Finset.orderEmbOfFin_mem s hcard a)
        (Finset.orderEmbOfFin_mem s hcard b) (hidx_sm hab), fun h a ha b hb hab ↦ ?_⟩
      let e := s.orderIsoOfFin hcard
      have ha' : idx (e.symm ⟨a, ha⟩) = a := by change ((e (e.symm ⟨a, ha⟩)) : Fin m) = a; simp
      have hb' : idx (e.symm ⟨b, hb⟩) = b := by change ((e (e.symm ⟨b, hb⟩)) : Fin m) = b; simp
      simpa [proj, ha', hb'] using
        h (e.symm.strictMono (show (⟨a, ha⟩ : {x // x ∈ s}) < ⟨b, hb⟩ from hab))
    have hcone_meas : MeasurableSet {z : Fin ℓ → ℝ | StrictMono z} := by
      rw [show {z : Fin ℓ → ℝ | StrictMono z} =
          ⋂ a : Fin ℓ, ⋂ b : Fin ℓ, ⋂ (_ : a < b), {z : Fin ℓ → ℝ | z a < z b} by
        ext z; simp [StrictMono]]
      exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
        MeasurableSet.iInter fun _ ↦
          measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
    have hmeas_le : P {y | StrictMonoOn y (s : Set (Fin m))} ≤
        ENNReal.ofReal (R ^ ℓ) * (ℓ.factorial : ℝ≥0∞)⁻¹ := by
      rw [hset_eq, ← Measure.map_apply hproj_meas hcone_meas, hproj_law]
      calc
        (Measure.pi fun k : Fin ℓ ↦ μ_i (idx k)) {z | StrictMono z}
          ≤ (ENNReal.ofReal R ^ ℓ • Measure.pi fun _ : Fin ℓ ↦ μ_g) {z | StrictMono z} :=
              pi_le_smul_pi_fin ENNReal.ofReal_ne_top (fun k ↦ hμ_le (idx k)) _
        _ = ENNReal.ofReal (R ^ ℓ) * (ℓ.factorial : ℝ≥0∞)⁻¹ := by
              rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_pow (zero_le_one.trans hR),
                pi_strictMono_eq_inv_factorial]
    have hne_top : ENNReal.ofReal (R ^ ℓ) * (ℓ.factorial : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)))
    calc
      P.real {y | StrictMonoOn y (s : Set (Fin m))}
        ≤ (ENNReal.ofReal (R ^ ℓ) * (ℓ.factorial : ℝ≥0∞)⁻¹).toReal :=
            ENNReal.toReal_mono hne_top hmeas_le
      _ = R ^ ℓ / (ℓ.factorial : ℝ) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (zero_le_one.trans hR) ℓ),
              ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
  have hcover : {y : Fin m → ℝ | ℓ ≤ seqLIS y} ⊆
      ⋃ s ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
        {y : Fin m → ℝ | StrictMonoOn y (s : Set (Fin m))} := by
    intro y hy
    obtain ⟨t, ht, hcard⟩ := exists_card_eq_seqLIS y
    obtain ⟨s, hst, hsc⟩ := Finset.exists_subset_card_eq (show ℓ ≤ t.card by rw [hcard]; exact hy)
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hsc⟩)
      (ht.mono (Finset.coe_subset.mpr hst))
  have hunion : P.real {y : Fin m → ℝ | ℓ ≤ seqLIS y} ≤
      (m.choose ℓ : ℝ) * (R ^ ℓ / (ℓ.factorial : ℝ)) := by
    calc
      P.real {y : Fin m → ℝ | ℓ ≤ seqLIS y}
        ≤ P.real (⋃ s ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
            {y : Fin m → ℝ | StrictMonoOn y (s : Set (Fin m))}) :=
            measureReal_mono hcover (measure_ne_top P _)
      _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
            P.real {y : Fin m → ℝ | StrictMonoOn y (s : Set (Fin m))} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
            (R ^ ℓ / (ℓ.factorial : ℝ)) := Finset.sum_le_sum hsub_le
      _ = (m.choose ℓ : ℝ) * (R ^ ℓ / (ℓ.factorial : ℝ)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
  have hchoose : (m.choose ℓ : ℝ) ≤ (m : ℝ) ^ ℓ / (ℓ.factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))]
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m ℓ)
  have hstirling : (2 * Real.pi * (ℓ : ℝ)) * ((ℓ : ℝ) / Real.exp 1) ^ (2 * ℓ) ≤
      (ℓ.factorial : ℝ) ^ 2 := by
    have hsq' := mul_self_le_mul_self (by positivity) (Stirling.le_factorial_stirling ℓ)
    have hsqrt_sq : Real.sqrt (2 * Real.pi * (ℓ : ℝ)) * Real.sqrt (2 * Real.pi * (ℓ : ℝ)) =
        2 * Real.pi * (ℓ : ℝ) := Real.mul_self_sqrt (by positivity)
    calc
      (2 * Real.pi * (ℓ : ℝ)) * ((ℓ : ℝ) / Real.exp 1) ^ (2 * ℓ)
        = (Real.sqrt (2 * Real.pi * (ℓ : ℝ)) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ) *
            (Real.sqrt (2 * Real.pi * (ℓ : ℝ)) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ) := by
            rw [mul_mul_mul_comm, hsqrt_sq, ← pow_add, ← two_mul]
      _ ≤ (ℓ.factorial : ℝ) ^ 2 := by simpa [sq] using hsq'
  have hℓ_pos' : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
  have hden_pos : 0 < (2 * Real.pi * (ℓ : ℝ)) * ((ℓ : ℝ) / Real.exp 1) ^ (2 * ℓ) := by positivity
  calc
    P.real {y : Fin m → ℝ | ℓ ≤ seqLIS y}
      ≤ ((m : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * (R ^ ℓ / (ℓ.factorial : ℝ)) :=
          hunion.trans (mul_le_mul_of_nonneg_right hchoose (by positivity))
    _ = (R * (m : ℝ)) ^ ℓ / ((ℓ.factorial : ℝ) ^ 2) := by rw [mul_pow]; ring
    _ ≤ (R * (m : ℝ)) ^ ℓ / ((2 * Real.pi * (ℓ : ℝ)) * ((ℓ : ℝ) / Real.exp 1) ^ (2 * ℓ)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hstirling
    _ = ((Real.exp 1 ^ 2 * R * (m : ℝ)) / (ℓ : ℝ) ^ 2) ^ ℓ * (1 / (2 * Real.pi * (ℓ : ℝ))) := by
        rw [div_pow, div_pow, pow_mul, pow_mul, mul_pow, mul_pow, mul_pow]
        field_simp [hℓ_pos'.ne', (Real.exp_pos 1).ne', Real.pi_pos.ne']

/-- **Lemma 2.15 (tail bound, `lem: upper bound on density gives upper bound on LIS`)**:
if independent random variables $Y_1, \dots, Y_m$ have densities $g_i \le R g$ for a density $g$
and $R \ge 1$, then for every $\delta > 0$,
$\mathbb{P}(\mathrm{LIS}(Y_1, \dots, Y_m) \ge (1 + \delta) e \sqrt{Rm}) \le
(1 + \delta)^{-\sqrt{Rm}}$. -/
theorem lis_tail_le_of_density_le {m : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {g_i : Fin m → ℝ → ℝ} (_hgi_meas : ∀ i, Measurable (g_i i))
    (hgi_nonneg : ∀ i x, 0 ≤ g_i i x) (hgi_int : ∀ i, ∫ x, g_i i x = 1)
    {g : ℝ → ℝ} (_hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : ∫ x, g x = 1)
    (hdom : ∀ i x, g_i i x ≤ R * g x) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun i : Fin m ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (g_i i x))).real
        {y : Fin m → ℝ | (1 + δ) * Real.exp 1 * Real.sqrt (R * (m : ℝ)) ≤ (seqLIS y : ℝ)} ≤
      (1 / (1 + δ)) ^ (Real.sqrt (R * (m : ℝ))) := by
  let P : Measure (Fin m → ℝ) :=
    Measure.pi fun i : Fin m ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (g_i i x))
  have _ : ∀ i, IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (g_i i x))) :=
    fun i ↦ isProbabilityMeasure_withDensity_of_integral_eq_one (hgi_nonneg i) (hgi_int i)
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, Real.rpow_zero]
    exact measureReal_le_one
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let A : ℝ := Real.sqrt (R * (m : ℝ))
    have hA1 : 1 ≤ A := by
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      exact Real.sqrt_one ▸ Real.sqrt_le_sqrt (by nlinarith)
    let ℓ : ℕ := Nat.ceil ((1 + δ) * Real.exp 1 * A)
    have hset : {y : Fin m → ℝ | (1 + δ) * Real.exp 1 * A ≤ (seqLIS y : ℝ)} =
        {y : Fin m → ℝ | ℓ ≤ seqLIS y} := by ext y; simp [ℓ, Nat.ceil_le]
    rw [hset]
    by_cases hℓm : ℓ ≤ m
    · have hℓ_ge : (1 + δ) * Real.exp 1 * A ≤ (ℓ : ℝ) := Nat.le_ceil _
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hA_le_ℓ : A ≤ (ℓ : ℝ) := by
        have h1 : 1 ≤ (1 + δ) * Real.exp 1 := by nlinarith
        have h2 : A ≤ (1 + δ) * Real.exp 1 * A := by nlinarith
        exact h2.trans hℓ_ge
      have hℓ_pos : 1 ≤ ℓ := Nat.one_le_cast.mp (hA1.trans hA_le_ℓ)
      have hst := seqLIS_tail_stirling_bound hℓ_pos hℓm hR hgi_nonneg hgi_int
        hg_nonneg hg_int hdom
      have hratio : (Real.exp 1 ^ 2 * R * (m : ℝ)) / (ℓ : ℝ) ^ 2 ≤ (1 / (1 + δ)) ^ 2 := by
        have hRm : R * (m : ℝ) = A ^ 2 := (Real.sq_sqrt (by positivity)).symm
        rw [mul_assoc, hRm, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq := pow_le_pow_left₀ (by positivity) hℓ_ge 2
        nlinarith
      have hpi_le : 1 / (2 * Real.pi * (ℓ : ℝ)) ≤ 1 := by
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ_pos
        exact (div_le_one (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
      calc
        P.real {y | ℓ ≤ seqLIS y}
          ≤ ((Real.exp 1 ^ 2 * R * (m : ℝ)) / (ℓ : ℝ) ^ 2) ^ ℓ * 1 :=
              hst.trans (mul_le_mul_of_nonneg_left hpi_le (by positivity))
        _ ≤ ((1 / (1 + δ)) ^ 2) ^ ℓ := by
              simpa using pow_le_pow_left₀ (by positivity) hratio ℓ
        _ = (1 / (1 + δ)) ^ ((2 * ℓ : ℕ) : ℝ) := by rw [← pow_mul, Real.rpow_natCast]
        _ ≤ (1 / (1 + δ)) ^ A :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity)
                ((div_le_one (by linarith)).mpr (by linarith)) (by push_cast; linarith)
    · push Not at hℓm
      have hemp : {y : Fin m → ℝ | ℓ ≤ seqLIS y} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact (seqLIS_le_card y).trans_lt hℓm
      rw [hemp, measureReal_empty]; positivity

/-- **Lemma 2.15 (expectation bound, `lem: upper bound on density gives upper bound on LIS`)**:
under the hypotheses of `lis_tail_le_of_density_le`,
$\mathbb{E}[\mathrm{LIS}(Y_1, \dots, Y_m)] \le 2 e \sqrt{Rm}$. -/
theorem lis_expectation_le_of_density_le {m : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {g_i : Fin m → ℝ → ℝ} (_hgi_meas : ∀ i, Measurable (g_i i))
    (hgi_nonneg : ∀ i x, 0 ≤ g_i i x) (hgi_int : ∀ i, ∫ x, g_i i x = 1)
    {g : ℝ → ℝ} (_hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : ∫ x, g x = 1)
    (hdom : ∀ i x, g_i i x ≤ R * g x) :
    ∫ y, (seqLIS y : ℝ)
        ∂(Measure.pi fun i : Fin m ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (g_i i x))) ≤
      2 * Real.exp 1 * Real.sqrt (R * (m : ℝ)) := by
  let P : Measure (Fin m → ℝ) :=
    Measure.pi fun i : Fin m ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (g_i i x))
  have _ : ∀ i, IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (g_i i x))) :=
    fun i ↦ isProbabilityMeasure_withDensity_of_integral_eq_one (hgi_nonneg i) (hgi_int i)
  rcases eq_or_ne m 0 with rfl | hm0
  · have hzero : (fun y : Fin 0 → ℝ ↦ (seqLIS y : ℝ)) = fun _ ↦ 0 := funext fun y ↦ by
      simp [Nat.eq_zero_of_le_zero (seqLIS_le_card y)]
    rw [hzero, integral_zero]; simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let A : ℝ := Real.sqrt (R * (m : ℝ))
    have hA1 : 1 ≤ A := by
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      exact Real.sqrt_one ▸ Real.sqrt_le_sqrt (by nlinarith)
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    let k₀ : ℕ := Nat.ceil (Real.exp 1 * A)
    have hk₀_pos : 1 ≤ k₀ :=
      Nat.one_le_cast.mp ((by nlinarith : (1 : ℝ) ≤ Real.exp 1 * A).trans (Nat.le_ceil _))
    have hk₀_pred : ((k₀ - 1 : ℕ) : ℝ) ≤ Real.exp 1 * A := by
      rw [Nat.cast_sub hk₀_pos, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.exp 1 * A by positivity)]
    have hpt : ∀ y : Fin m → ℝ, (seqLIS y : ℝ) ≤ ((k₀ - 1 : ℕ) : ℝ) +
        ∑ ℓ ∈ Finset.Icc k₀ m,
          Set.indicator {y' : Fin m → ℝ | ℓ ≤ seqLIS y'} (fun _ ↦ (1 : ℝ)) y := by
      intro y; classical
      have hsum_nat : ∑ ℓ ∈ Finset.Icc k₀ m,
          Set.indicator {y' : Fin m → ℝ | ℓ ≤ seqLIS y'} (fun _ ↦ (1 : ℝ)) y =
          (((Finset.Icc k₀ m).filter (fun ℓ ↦ ℓ ≤ seqLIS y)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        by_cases h : ℓ ≤ seqLIS y <;> simp [h]
      rw [hsum_nat]
      exact_mod_cast (show seqLIS y ≤ (k₀ - 1) +
          ((Finset.Icc k₀ m).filter (fun ℓ ↦ ℓ ≤ seqLIS y)).card from by
        by_cases hle : seqLIS y < k₀
        · omega
        · push Not at hle
          have hfilt : (Finset.Icc k₀ m).filter (fun ℓ ↦ ℓ ≤ seqLIS y) =
              Finset.Icc k₀ (seqLIS y) := by
            ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]
            have := seqLIS_le_card y; omega
          rw [hfilt, Nat.card_Icc]; omega)
    have hint_lis : Integrable (fun y : Fin m → ℝ ↦ (seqLIS y : ℝ)) P :=
      (integrable_const (m : ℝ)).mono'
        (measurable_from_top.comp measurable_seqLIS).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.mpr (seqLIS_le_card y))
    have hint_sum : ∀ s : Finset ℕ, Integrable (fun y : Fin m → ℝ ↦
        ∑ ℓ ∈ s, Set.indicator {y' : Fin m → ℝ | ℓ ≤ seqLIS y'} (fun _ ↦ (1 : ℝ)) y) P ∧
        ∫ y, (∑ ℓ ∈ s, Set.indicator {y' : Fin m → ℝ | ℓ ≤ seqLIS y'} (fun _ ↦ (1 : ℝ)) y) ∂P =
          ∑ ℓ ∈ s, P.real {y : Fin m → ℝ | ℓ ≤ seqLIS y} := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hma : MeasurableSet {y' : Fin m → ℝ | a ≤ seqLIS y'} :=
          measurableSet_le measurable_const measurable_seqLIS
        have hia :
            Integrable (Set.indicator {y' : Fin m → ℝ | a ≤ seqLIS y'} (fun _ ↦ (1 : ℝ))) P :=
          (integrable_const (1 : ℝ)).indicator hma
        simp_rw [Finset.sum_insert ha]
        refine ⟨hia.add ih.1, ?_⟩
        rw [integral_add hia ih.1, integral_indicator_const (1 : ℝ) hma, smul_eq_mul, mul_one, ih.2]
    have hint_bound : ∫ y, (seqLIS y : ℝ) ∂P ≤ ((k₀ - 1 : ℕ) : ℝ) +
        ∑ ℓ ∈ Finset.Icc k₀ m, P.real {y : Fin m → ℝ | ℓ ≤ seqLIS y} := by
      calc
        ∫ y, (seqLIS y : ℝ) ∂P
          ≤ ∫ y, (((k₀ - 1 : ℕ) : ℝ) +
              ∑ ℓ ∈ Finset.Icc k₀ m,
                Set.indicator {y' : Fin m → ℝ | ℓ ≤ seqLIS y'} (fun _ ↦ (1 : ℝ)) y) ∂P :=
              integral_mono hint_lis ((integrable_const _).add (hint_sum _).1) hpt
        _ = ((k₀ - 1 : ℕ) : ℝ) + ∑ ℓ ∈ Finset.Icc k₀ m, P.real {y : Fin m → ℝ | ℓ ≤ seqLIS y} := by
              rw [integral_add (integrable_const _) (hint_sum _).1, integral_const,
                probReal_univ, one_smul, (hint_sum _).2]
    have hterm_le : ∀ ℓ ∈ Finset.Icc k₀ m,
        P.real {y : Fin m → ℝ | ℓ ≤ seqLIS y} ≤ 1 / (2 * Real.pi * (Real.exp 1 * A)) := by
      intro ℓ hℓ
      have hℓ_lo : k₀ ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hℓ_hi : ℓ ≤ m := (Finset.mem_Icc.mp hℓ).2
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (hk₀_pos.trans hℓ_lo)
      have hℓ_ge : Real.exp 1 * A ≤ (ℓ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hℓ_lo)
      have hratio : (Real.exp 1 ^ 2 * R * (m : ℝ)) / (ℓ : ℝ) ^ 2 ≤ 1 := by
        have hRm : R * (m : ℝ) = A ^ 2 := (Real.sq_sqrt (by positivity)).symm
        rw [mul_assoc, hRm, div_le_one (by positivity)]
        have hsq := pow_le_pow_left₀ (by positivity) hℓ_ge 2
        nlinarith
      calc
        P.real {y : Fin m → ℝ | ℓ ≤ seqLIS y}
          ≤ ((Real.exp 1 ^ 2 * R * (m : ℝ)) / (ℓ : ℝ) ^ 2) ^ ℓ *
              (1 / (2 * Real.pi * (ℓ : ℝ))) :=
              seqLIS_tail_stirling_bound (hk₀_pos.trans hℓ_lo) hℓ_hi hR hgi_nonneg hgi_int
                hg_nonneg hg_int hdom
        _ ≤ 1 * (1 / (2 * Real.pi * (ℓ : ℝ))) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hratio) (by positivity)
        _ ≤ 1 / (2 * Real.pi * (Real.exp 1 * A)) := by
              rw [one_mul]
              exact one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left hℓ_ge (by positivity))
    have hcard_le : ((Finset.Icc k₀ m).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast ((Finset.card_le_card (Finset.Icc_subset_Icc_left hk₀_pos)).trans
        (by rw [Nat.card_Icc]; omega))
    have hm_le_A2 : (m : ℝ) ≤ A ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith
    have hsum_le : ∑ ℓ ∈ Finset.Icc k₀ m, P.real {y : Fin m → ℝ | ℓ ≤ seqLIS y} ≤
        Real.exp 1 * A := by
      calc
        ∑ ℓ ∈ Finset.Icc k₀ m, P.real {y : Fin m → ℝ | ℓ ≤ seqLIS y}
          ≤ ∑ _ℓ ∈ Finset.Icc k₀ m, (1 / (2 * Real.pi * (Real.exp 1 * A))) :=
              Finset.sum_le_sum hterm_le
        _ = ((Finset.Icc k₀ m).card : ℝ) / (2 * Real.pi * (Real.exp 1 * A)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ A ^ 2 / (2 * Real.pi * (Real.exp 1 * A)) :=
              div_le_div_of_nonneg_right (hcard_le.trans hm_le_A2) (by positivity)
        _ ≤ Real.exp 1 * A := by
              rw [div_le_iff₀ (by positivity)]
              have he2 : (1 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
              have hpi : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 ^ 2 := by nlinarith [Real.pi_gt_three]
              nlinarith [sq_nonneg A]
    linarith

/-! ### 4. Lemma 3.9: LIS of High Exponentials -/

private lemma expMeasure_cond_Ici_eq_withDensity {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) :
    (expMeasure r)[| Ici A] =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (if A ≤ x then r * Real.exp (-r * (x - A)) else 0)) := by
  ext s hs
  rw [cond_apply measurableSet_Ici, expMeasure_Ici hr hA,
    TauCeti.Probability.expMeasure_eq_withDensity,
    withDensity_apply _ (measurableSet_Ici.inter hs), withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))),
    ← lintegral_indicator (measurableSet_Ici.inter hs), ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxs : x ∈ s
  · by_cases hxA : A ≤ x
    · have hmem : x ∈ Ici A ∩ s := ⟨hxA, hxs⟩
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hxs, ite_eq_left hxA,
        exponentialPDF_of_nonneg (hA.trans hxA), ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_nonneg _))]
      congr 1
      rw [← Real.exp_neg, neg_neg, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    · simp [Set.indicator_of_mem hxs, hxA]
  · simp [Set.indicator_of_notMem (show x ∉ Ici A ∩ s from fun h ↦ hxs h.2),
      Set.indicator_of_notMem hxs]

private lemma shifted_exp_density_props {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) :
    let g : ℝ → ℝ := fun x ↦ if A ≤ x then r * Real.exp (-r * (x - A)) else 0
    Measurable g ∧ (∀ x, 0 ≤ g x) ∧ ∫ x, g x = 1 := by
  intro g
  have hmeas : Measurable g :=
    Measurable.ite measurableSet_Ici
      (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul (measurable_id.sub measurable_const))))
      measurable_const
  have hnn : ∀ x, 0 ≤ g x := fun x ↦ by dsimp only [g]; split_ifs <;> positivity
  have _ := isProbabilityMeasure_expMeasure hr
  have hprob : IsProbabilityMeasure ((expMeasure r)[| Ici A]) :=
    cond_isProbabilityMeasure (expMeasure_Ici_ne_zero hr hA)
  have hlint : ∫⁻ x, ENNReal.ofReal (g x) = 1 := by
    have hu := hprob.measure_univ
    rwa [expMeasure_cond_Ici_eq_withDensity hr hA, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
  exact ⟨hmeas, hnn, by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas.aestronglyMeasurable,
      hlint, ENNReal.toReal_one]⟩

private lemma shifted_exp_density_dom {A a b r : ℝ} (ha : 0 < a) (hr : r ∈ Icc a b) (x : ℝ) :
    (if A ≤ x then r * Real.exp (-r * (x - A)) else 0) ≤
      (b / a) * (if A ≤ x then a * Real.exp (-a * (x - A)) else 0) := by
  split_ifs with hx
  · have hexp : Real.exp (-r * (x - A)) ≤ Real.exp (-a * (x - A)) :=
      Real.exp_le_exp.mpr (by nlinarith [hr.1])
    calc
      r * Real.exp (-r * (x - A))
        ≤ b * Real.exp (-a * (x - A)) :=
            mul_le_mul hr.2 hexp (Real.exp_nonneg _) (ha.le.trans (hr.1.trans hr.2))
      _ = (b / a) * (a * Real.exp (-a * (x - A))) := by
            rw [← mul_assoc, div_mul_cancel₀ b ha.ne']
  · simp

/-- **Lemma 3.9 (tail bound, `lem: LIS of high exponentials`)**:
for $A > 0$, $0 < a < b$, and $\theta_i \in [a, b]$, independent $\mathrm{Exp}(\theta_i)$
variables conditioned on $[A, \infty)$ satisfy
$\mathbb{P}(\mathrm{LIS}(E_1, \dots, E_m) \ge 2e \sqrt{b/a} \sqrt{m}) \le 1 / 2^{\sqrt{m}}$. -/
theorem lis_high_exponentials_tail_le {A : ℝ} (hA : 0 < A) {m : ℕ} {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {θ : Fin m → ℝ} (hθ : ∀ i, θ i ∈ Icc a b) :
    (Measure.pi fun i : Fin m ↦ (expMeasure (θ i))[| Ici A]).real
        {y : Fin m → ℝ | 2 * Real.exp 1 * Real.sqrt (b / a) * Real.sqrt (m : ℝ) ≤ (seqLIS y : ℝ)} ≤
      1 / (2 : ℝ) ^ Real.sqrt (m : ℝ) := by
  let g_i : Fin m → ℝ → ℝ := fun i x ↦ if A ≤ x then θ i * Real.exp (-θ i * (x - A)) else 0
  let g : ℝ → ℝ := fun x ↦ if A ≤ x then a * Real.exp (-a * (x - A)) else 0
  have hR : 1 ≤ b / a := (one_le_div ha).mpr hab.le
  have hθ_pos : ∀ i, 0 < θ i := fun i ↦ ha.trans_le (hθ i).1
  have hP_eq : (Measure.pi fun i : Fin m ↦ (expMeasure (θ i))[| Ici A]) =
      Measure.pi fun i : Fin m ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (g_i i x)) := by
    congr 1; funext i; exact expMeasure_cond_Ici_eq_withDensity (hθ_pos i) hA.le
  have htail := lis_tail_le_of_density_le (m := m) hR
    (fun i ↦ (shifted_exp_density_props (hθ_pos i) hA.le).1)
    (fun i ↦ (shifted_exp_density_props (hθ_pos i) hA.le).2.1)
    (fun i ↦ (shifted_exp_density_props (hθ_pos i) hA.le).2.2)
    (shifted_exp_density_props ha hA.le).1
    (shifted_exp_density_props ha hA.le).2.1
    (shifted_exp_density_props ha hA.le).2.2
    (fun i x ↦ shifted_exp_density_dom ha (hθ i) x) (δ := 1) zero_lt_one
  have hthresh : (1 + (1 : ℝ)) * Real.exp 1 * Real.sqrt (b / a * (m : ℝ)) =
      2 * Real.exp 1 * Real.sqrt (b / a) * Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_mul (div_nonneg (ha.trans hab).le ha.le)]; ring
  rw [hP_eq, ← hthresh]
  refine htail.trans ?_
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (b / a * (m : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  calc
    (1 / (1 + (1 : ℝ))) ^ Real.sqrt (b / a * (m : ℝ))
      = (1 / (2 : ℝ)) ^ Real.sqrt (b / a * (m : ℝ)) := by norm_num
    _ ≤ (1 / (2 : ℝ)) ^ Real.sqrt (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hsqrt_le
    _ = 1 / (2 : ℝ) ^ Real.sqrt (m : ℝ) := by
        rw [Real.div_rpow zero_le_one zero_le_two, Real.one_rpow]

/-- **Lemma 3.9 (expectation bound, `lem: LIS of high exponentials`)**:
under the hypotheses of `lis_high_exponentials_tail_le`,
$\mathbb{E}[\mathrm{LIS}(E_1, \dots, E_m)] \le 2e \sqrt{b/a} \sqrt{m}$. -/
theorem lis_high_exponentials_expectation_le {A : ℝ} (hA : 0 < A) {m : ℕ} {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {θ : Fin m → ℝ} (hθ : ∀ i, θ i ∈ Icc a b) :
    ∫ y, (seqLIS y : ℝ) ∂(Measure.pi fun i : Fin m ↦ (expMeasure (θ i))[| Ici A]) ≤
      2 * Real.exp 1 * Real.sqrt (b / a) * Real.sqrt (m : ℝ) := by
  let g_i : Fin m → ℝ → ℝ := fun i x ↦ if A ≤ x then θ i * Real.exp (-θ i * (x - A)) else 0
  have hR : 1 ≤ b / a := (one_le_div ha).mpr hab.le
  have hθ_pos : ∀ i, 0 < θ i := fun i ↦ ha.trans_le (hθ i).1
  have hP_eq : (Measure.pi fun i : Fin m ↦ (expMeasure (θ i))[| Ici A]) =
      Measure.pi fun i : Fin m ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (g_i i x)) := by
    congr 1; funext i; exact expMeasure_cond_Ici_eq_withDensity (hθ_pos i) hA.le
  have hexp := lis_expectation_le_of_density_le (m := m) hR
    (fun i ↦ (shifted_exp_density_props (hθ_pos i) hA.le).1)
    (fun i ↦ (shifted_exp_density_props (hθ_pos i) hA.le).2.1)
    (fun i ↦ (shifted_exp_density_props (hθ_pos i) hA.le).2.2)
    (shifted_exp_density_props ha hA.le).1
    (shifted_exp_density_props ha hA.le).2.1
    (shifted_exp_density_props ha hA.le).2.2
    (fun i x ↦ shifted_exp_density_dom ha (hθ i) x)
  rw [hP_eq]
  exact hexp.trans_eq (by rw [Real.sqrt_mul (div_nonneg (ha.trans hab).le ha.le)]; ring)

/-! ### 5. Theorem 1.1: Uniform Permutation LIS Convergence in Probability and Moments -/

/-- **Theorem 1.1 (convergence in probability, `th: LIS uniform 2sqrt n`)**:
for $\sigma_n \sim \mathrm{Unif}(\mathfrak{S}_n)$, $\mathrm{LIS}(\sigma_n) / \sqrt{n} \to 2$
in probability as $n \to \infty$. -/
theorem uniform_lis_tendstoInProb :
    @TendstoInProbConst _ (fun _ ↦ ⊤) (fun n ↦ @Equiv.Perm.uniformMeasure (Fin n) ⊤)
      (fun n σ ↦ (σ.lis : ℝ) / Real.sqrt (n : ℝ)) 2 :=
  fun _ hδ ↦ ProbabilityTheory.uniformPerm_lis_div_sqrt_tendstoInProb
    (fun _ ↦ ⊤) (fun _ ↦ @MeasurableSingletonClass.mk _ ⊤ fun _ ↦ trivial) hδ

/-- **Theorem 1.1 (expectation limit, `th: LIS uniform 2sqrt n`)**:
$\ell_n / \sqrt{n} \to 2$ as $n \to \infty$. -/
theorem uniformExpectedLis_div_sqrt_tendsto :
    Tendsto (fun n : ℕ ↦ Equiv.Perm.uniformExpectedLis n / Real.sqrt (n : ℝ)) atTop (𝓝 2) :=
  Equiv.Perm.tendsto_uniformExpectedLis_div_sqrt

private lemma uniform_lis_upper_tail (n : ℕ) :
    (@Measure.real (Equiv.Perm (Fin n)) ⊤ (@Equiv.Perm.uniformMeasure (Fin n) ⊤))
        {σ : Equiv.Perm (Fin n) | 2 * Real.exp 1 * Real.sqrt (n : ℝ) ≤ (σ.lis : ℝ)} ≤
      (1 / 2 : ℝ) ^ Real.sqrt (n : ℝ) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let g : ℝ → ℝ := Set.indicator (Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Icc
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hg_int : ∫ x, g x = 1 := by
    rw [integral_indicator_const (1 : ℝ) measurableSet_Icc, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  have hwd : volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) = unitUniformMeasure := by
    rw [unitUniformMeasure_def]
    ext s hs
    rw [withDensity_apply _ hs, Measure.restrict_apply hs,
      ← lintegral_indicator_one (hs.inter measurableSet_Icc), ← lintegral_indicator hs]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx1 : x ∈ s
    · by_cases hx2 : x ∈ Icc (0 : ℝ) 1
      · simp [g, Set.indicator_of_mem hx1, Set.indicator_of_mem hx2,
          Set.indicator_of_mem (show x ∈ s ∩ Icc (0 : ℝ) 1 from ⟨hx1, hx2⟩)]
      · simp [g, Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2,
          Set.indicator_of_notMem (show x ∉ s ∩ Icc (0 : ℝ) 1 from fun h ↦ hx2 h.2)]
    · simp [Set.indicator_of_notMem hx1,
        Set.indicator_of_notMem (show x ∉ s ∩ Icc (0 : ℝ) 1 from fun h ↦ hx1 h.1)]
  let P_U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ unitUniformMeasure
  have htail := lis_tail_le_of_density_le (m := n) (R := 1) le_rfl
    (fun _ ↦ hg_meas) (fun _ ↦ hg_nn) (fun _ ↦ hg_int) hg_meas hg_nn hg_int
    (fun _ _ ↦ by rw [one_mul]) (δ := 1) zero_lt_one
  simp_rw [hwd, one_mul] at htail
  have hmap : (@Measure.real (Equiv.Perm (Fin n)) ⊤ (@Equiv.Perm.uniformMeasure (Fin n) ⊤))
      {σ | 2 * Real.exp 1 * Real.sqrt (n : ℝ) ≤ (σ.lis : ℝ)} =
      P_U.real {y | 2 * Real.exp 1 * Real.sqrt (n : ℝ) ≤ (seqLIS y : ℝ)} := by
    have hms : @MeasurableSet (Equiv.Perm (Fin n)) ⊤
        {σ | 2 * Real.exp 1 * Real.sqrt (n : ℝ) ≤ (σ.lis : ℝ)} := trivial
    rw [← map_inducedPerm_pi_eq_uniformMeasure (k := n) (ν := unitUniformMeasure),
      map_measureReal_apply measurable_inducedPerm hms]
    refine measureReal_congr ?_
    filter_upwards [ae_injective_pi_of_nullSingleton (k := n) (ν := unitUniformMeasure)] with y hy
    simp [seqLIS_eq_lis_inducedPerm hy]
  rw [hmap]
  simpa only [show (1 + (1 : ℝ)) = 2 by norm_num] using htail

/-- **Theorem 1.1 (convergence of all positive moments, `th: LIS uniform 2sqrt n`)**:
for every $p > 0$, $\mathbb{E}[(\mathrm{LIS}(\sigma_n) / \sqrt{n})^p] \to 2^p$ as $n \to \infty$. -/
theorem uniform_lis_tendsto_moments {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      ∫ σ, ((σ.lis : ℝ) / Real.sqrt (n : ℝ)) ^ p ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤))
      atTop (𝓝 ((2 : ℝ) ^ p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_rpow_const 2 p (Or.inl two_ne_zero)) (ε / 2) (half_pos hε)
  let M : ℝ := 2 * Real.exp 1
  have hprob := uniform_lis_tendstoInProb δ hδ_pos
  have htail_lim : Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ)) ^ p + (2 : ℝ) ^ p) * (1 / 2 : ℝ) ^ Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hrpow : ∀ t : ℝ, (1 / 2 : ℝ) ^ t = Real.exp (-Real.log 2 * t) := fun t ↦ by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (Real.log 2) hlog2
    have h2 : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ p * Real.exp (-Real.log 2 * t)) atTop (𝓝 0) := by
      have h0 : (2 : ℝ) ^ p * 0 = 0 := mul_zero _
      rw [← h0]
      exact tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlog2)))
    have hsum : Tendsto (fun t : ℝ ↦ (t ^ p + (2 : ℝ) ^ p) * Real.exp (-Real.log 2 * t))
        atTop (𝓝 0) := by
      have heq : (fun t : ℝ ↦ (t ^ p + (2 : ℝ) ^ p) * Real.exp (-Real.log 2 * t)) =
          fun t : ℝ ↦ t ^ p * Real.exp (-Real.log 2 * t) +
            (2 : ℝ) ^ p * Real.exp (-Real.log 2 * t) := funext fun t ↦ add_mul _ _ _
      rw [heq]; simpa using h1.add h2
    refine (hsum.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr fun n ↦ ?_
    dsimp [Function.comp]
    rw [hrpow]
  have hcomb : Tendsto (fun n : ℕ ↦
      (M ^ p + (2 : ℝ) ^ p) *
        @Measure.real (Equiv.Perm (Fin n)) ⊤ (@Equiv.Perm.uniformMeasure (Fin n) ⊤)
          {σ : Equiv.Perm (Fin n) | δ ≤ |(σ.lis : ℝ) / Real.sqrt (n : ℝ) - 2|} +
      ((Real.sqrt (n : ℝ)) ^ p + (2 : ℝ) ^ p) * (1 / 2 : ℝ) ^ Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    have h0 : (M ^ p + (2 : ℝ) ^ p) * 0 + 0 = 0 := by ring
    rw [← h0]
    exact (tendsto_const_nhds.mul hprob).add htail_lim
  have hev := (hcomb.eventually (gt_mem_nhds (half_pos hε))).and
    (Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩)
  refine hev.mono fun n ⟨hlt, hn1⟩ ↦ ?_
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  let μ := @Equiv.Perm.uniformMeasure (Fin n) ⊤
  let X : Equiv.Perm (Fin n) → ℝ := fun σ ↦ (σ.lis : ℝ) / Real.sqrt (n : ℝ)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      |(X σ) ^ p - (2 : ℝ) ^ p| ≤
        ε / 2 +
          (M ^ p + (2 : ℝ) ^ p) * Set.indicator {τ | δ ≤ |X τ - 2|} (fun _ ↦ (1 : ℝ)) σ +
          ((Real.sqrt (n : ℝ)) ^ p + (2 : ℝ) ^ p) *
            Set.indicator {τ | M ≤ X τ} (fun _ ↦ (1 : ℝ)) σ := by
    intro σ
    have hX_nn : 0 ≤ X σ := div_nonneg (Nat.cast_nonneg _) hsqrt_pos.le
    have hX_le : X σ ≤ Real.sqrt (n : ℝ) := by
      rw [div_le_iff₀ hsqrt_pos, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      exact Nat.cast_le.mpr σ.lis_le_card
    have h1nn : 0 ≤ (M ^ p + (2 : ℝ) ^ p) *
        Set.indicator {τ | δ ≤ |X τ - 2|} (fun _ ↦ (1 : ℝ)) σ :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) σ)
    have h2nn : 0 ≤ ((Real.sqrt (n : ℝ)) ^ p + (2 : ℝ) ^ p) *
        Set.indicator {τ | M ≤ X τ} (fun _ ↦ (1 : ℝ)) σ :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) σ)
    by_cases hgood : |X σ - 2| < δ
    · have hball := hδ_ball (show dist (X σ) 2 < δ by simpa [Real.dist_eq] using hgood)
      rw [Real.dist_eq] at hball; linarith
    · push Not at hgood
      by_cases hbig : M ≤ X σ
      · have habs : |(X σ) ^ p - (2 : ℝ) ^ p| ≤ (Real.sqrt (n : ℝ)) ^ p + (2 : ℝ) ^ p :=
          (abs_sub _ _).trans (by
            rw [abs_of_nonneg (Real.rpow_nonneg hX_nn p), abs_of_nonneg (by positivity)]
            linarith [Real.rpow_le_rpow hX_nn hX_le hp.le])
        have hind : Set.indicator {τ | M ≤ X τ} (fun _ ↦ (1 : ℝ)) σ = 1 :=
          Set.indicator_of_mem hbig _
        rw [hind, mul_one]; linarith
      · push Not at hbig
        have habs : |(X σ) ^ p - (2 : ℝ) ^ p| ≤ M ^ p + (2 : ℝ) ^ p :=
          (abs_sub _ _).trans (by
            rw [abs_of_nonneg (Real.rpow_nonneg hX_nn p), abs_of_nonneg (by positivity)]
            linarith [Real.rpow_le_rpow hX_nn hbig.le hp.le])
        have hind : Set.indicator {τ | δ ≤ |X τ - 2|} (fun _ ↦ (1 : ℝ)) σ = 1 :=
          Set.indicator_of_mem hgood _
        rw [hind, mul_one]; linarith
  have hsub_int : (∫ σ, (X σ) ^ p ∂μ) - (2 : ℝ) ^ p = ∫ σ, ((X σ) ^ p - (2 : ℝ) ^ p) ∂μ := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ, one_smul]
  have htail_eq : {τ : Equiv.Perm (Fin n) | M ≤ X τ} =
      {τ : Equiv.Perm (Fin n) | 2 * Real.exp 1 * Real.sqrt (n : ℝ) ≤ (τ.lis : ℝ)} := by
    ext τ; simp only [Set.mem_ofPred_eq, X, M, le_div_iff₀ hsqrt_pos]
  have hms1 : MeasurableSet {τ : Equiv.Perm (Fin n) | δ ≤ |X τ - 2|} := trivial
  have hms2 : MeasurableSet {τ : Equiv.Perm (Fin n) | M ≤ X τ} := trivial
  have hbound : |(∫ σ, (X σ) ^ p ∂μ) - (2 : ℝ) ^ p| ≤
      ε / 2 + (M ^ p + (2 : ℝ) ^ p) * μ.real {τ | δ ≤ |X τ - 2|} +
        ((Real.sqrt (n : ℝ)) ^ p + (2 : ℝ) ^ p) * (1 / 2 : ℝ) ^ Real.sqrt (n : ℝ) := by
    calc
      |(∫ σ, (X σ) ^ p ∂μ) - (2 : ℝ) ^ p|
        = |∫ σ, ((X σ) ^ p - (2 : ℝ) ^ p) ∂μ| := by rw [hsub_int]
      _ ≤ ∫ σ, |(X σ) ^ p - (2 : ℝ) ^ p| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ σ, (ε / 2 +
            (M ^ p + (2 : ℝ) ^ p) * Set.indicator {τ | δ ≤ |X τ - 2|} (fun _ ↦ (1 : ℝ)) σ +
            ((Real.sqrt (n : ℝ)) ^ p + (2 : ℝ) ^ p) *
              Set.indicator {τ | M ≤ X τ} (fun _ ↦ (1 : ℝ)) σ) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = ε / 2 + (M ^ p + (2 : ℝ) ^ p) * μ.real {τ | δ ≤ |X τ - 2|} +
            ((Real.sqrt (n : ℝ)) ^ p + (2 : ℝ) ^ p) * μ.real {τ | M ≤ X τ} := by
          rw [integral_add Integrable.of_finite Integrable.of_finite,
            integral_add Integrable.of_finite Integrable.of_finite,
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
            integral_indicator_const (1 : ℝ) hms1, integral_indicator_const (1 : ℝ) hms2,
            smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      _ ≤ ε / 2 + (M ^ p + (2 : ℝ) ^ p) * μ.real {τ | δ ≤ |X τ - 2|} +
            ((Real.sqrt (n : ℝ)) ^ p + (2 : ℝ) ^ p) * (1 / 2 : ℝ) ^ Real.sqrt (n : ℝ) := by
          rw [htail_eq]; gcongr; exact uniform_lis_upper_tail n
  rw [Real.dist_eq]; linarith

/-! ### 6. Theorem 2.16: McDiarmid's Bounded-Differences Inequality -/

/-- **Theorem 2.16 (`th: McDiarmid general`)**:
for $n \ge 1$, independent random variables $Z_1, \dots, Z_n$ with values in $\alpha$, a
measurable observable $h : (\mathrm{Fin}\, n \to \alpha) \to \mathbb{R}$ with uniform bounded
difference $c > 0$, and any $t > 0$,
$\mathbb{P}(|h(Z) - \mathbb{E}[h(Z)]| > t) \le 2 \exp(-2 t^2 / (n c^2))$. -/
theorem mcdiarmid_inequality {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (_hn : 1 ≤ n)
    {Z : Fin n → Ω → α} (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    {h : (Fin n → α) → ℝ} (hh_meas : Measurable h)
    {c : ℝ} (_hc : 0 < c)
    (hbd : ∀ (i : Fin n) (z : Fin n → α) (w : α), |h z - h (Function.update z i w)| ≤ c)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < |h (fun i ↦ Z i ω) - ∫ ω', h (fun i ↦ Z i ω') ∂P|} ≤
      2 * Real.exp (-2 * t ^ 2 / ((n : ℝ) * c ^ 2)) := by
  let μ : Fin n → Measure α := fun i ↦ P.map (Z i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hZ_meas i).aemeasurable).mpr inferInstance
  let Φ : Ω → (Fin n → α) := fun ω i ↦ Z i ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hZ_meas
  have hlaw : HasLaw Φ (Measure.pi μ) P :=
    hZ_indep.hasLaw_pi fun i ↦ ⟨(hZ_meas i).aemeasurable, rfl⟩
  have hint_eq : ∫ ω', h (Φ ω') ∂P = ∫ z, h z ∂(Measure.pi μ) := by
    rw [← hlaw.map_eq, integral_map hΦ_meas.aemeasurable hh_meas.aestronglyMeasurable]
  have hbd' : HasBoundedDifferences h (fun _ : Fin n ↦ c) := by
    rw [hasBoundedDifferences_iff_update]
    intro i z w; rw [abs_sub_comm]; exact hbd i z w
  have hset_meas : MeasurableSet {z : Fin n → α | t ≤ |h z - ∫ z', h z' ∂(Measure.pi μ)|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hh_meas.sub measurable_const))
  have hsum : ∑ _i : Fin n, c ^ 2 = (n : ℝ) * c ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hpush : P.real {ω | t ≤ |h (Φ ω) - ∫ ω', h (Φ ω') ∂P|} =
      (Measure.pi μ).real {z | t ≤ |h z - ∫ z', h z' ∂(Measure.pi μ)|} := by
    rw [hint_eq]
    have hmap := map_measureReal_apply hΦ_meas hset_meas (μ := P)
    rw [hlaw.map_eq] at hmap
    exact hmap.symm
  calc
    P.real {ω | t < |h (Φ ω) - ∫ ω', h (Φ ω') ∂P|}
      ≤ P.real {ω | t ≤ |h (Φ ω) - ∫ ω', h (Φ ω') ∂P|} :=
          measureReal_mono fun _ (hω : t < _) ↦ le_of_lt hω
    _ = (Measure.pi μ).real {z | t ≤ |h z - ∫ z', h z' ∂(Measure.pi μ)|} := hpush
    _ ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ _i : Fin n, c ^ 2) :=
          hbd'.measureReal_abs_sub_integral_ge_le μ hh_meas ht.le
    _ = 2 * Real.exp (-2 * t ^ 2 / ((n : ℝ) * c ^ 2)) := by rw [hsum]

end Papers.arxiv_2610_30382
