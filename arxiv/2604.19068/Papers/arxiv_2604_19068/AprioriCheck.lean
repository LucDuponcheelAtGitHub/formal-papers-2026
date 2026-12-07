module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingwei Zhang and Chee Yap,
   "Taylor Tube Method for Validated IVP", arXiv:2604.19068v1 (2026-04-21, pap3-arxiv.tex),
   https://arxiv.org/abs/2604.19068v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_19068.LogNormTube

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# A Priori Step-Image Inclusion Check (Section 4)

Formalization of the single-step a priori step-image inclusion check (Section 4,
`inc/4-algo.tex`) in three complementary forms:

1. **Symmetric norm-box check** (`imageSet_subset_of_taylorApriori`): topological connectedness
   bootstrap requiring only `ContDiff ℝ (p : ℕ∞ω) f`, closed `F₁`, `0 < Mbar`, and
   `{T^p_{qᵢ}(s)} + IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar) ⊆ F₁` on `[0, hbar]`.
2. **Arbitrary interval-box remainder check** (`imageSet_subset_of_taylorApriori_box`): Volterra
   fixed-point and Grönwall argument handling any `R : IntervalBox n` enclosing
   `[0, hbar]^{p+1} f^{[p+1]}(F₁)` without requiring `0 < Mbar` or symmetric norm boxes.
3. **Exact set-valued check** (`imageSet_subset_of_taylorApriori_exact`): literal 1-to-1
   formalization of `T_{qᵢ, hbar}([0, hbar]) + [0, hbar]^{p+1} f^{[p+1]}(F₁) ⊆ F₁` for any
   nonempty compact convex set `F₁`.

## Main declarations

* `Papers.«arxiv-2604.19068».taylorCurve_eq_taylorPoly_of_mem_Icc`.
* `Papers.«arxiv-2604.19068».imageSet_subset_of_taylorApriori`.
* `Papers.«arxiv-2604.19068».imageSet_subset_of_taylorApriori_box`.
* `Papers.«arxiv-2604.19068».imageSet_subset_of_taylorApriori_exact`.

## Source correspondence

* `inc/4-algo.tex` (Section 4, step-image check) -> `imageSet_subset_of_taylorApriori`,
  `imageSet_subset_of_taylorApriori_box`, `imageSet_subset_of_taylorApriori_exact`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Pointwise

namespace Papers.arxiv_2604_19068

noncomputable section

section AprioriCheck

private lemma continuous_taylorPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (p : ℕ) (q : E) : Continuous (taylorPoly f p q) := by
  have hfun : taylorPoly f p q =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (p + 1), t ^ i • normalizedTaylorCoeff f i q := by
    ext t
    exact taylorPoly_eq_sum_normalizedTaylorCoeff f p q t
  rw [hfun]
  induction (Finset.range (p + 1)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((continuous_pow a).smul continuous_const).add ih

/-- On the single step `[0, hbar]` with `0 < hbar`, the piecewise Taylor curve
`taylorCurve f p q hbar t` agrees with the single-step polynomial `taylorPoly f p q t`. -/
theorem taylorCurve_eq_taylorPoly_of_mem_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (p : ℕ) (q : E) {hbar t : ℝ} (hhbar : 0 < hbar) (ht : t ∈ Set.Icc 0 hbar) :
    taylorCurve f p q hbar t = taylorPoly f p q t := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · have heq : taylorCurve f p q t t = taylorCurve f p q t ((1 : ℕ) * t) := by simp
    rw [heq, taylorCurve_nat_mul hhbar 1]
    rfl
  · have hfloor : Nat.floor (t / hbar) = 0 :=
      Nat.floor_eq_zero.mpr ((div_lt_one hhbar).mpr hlt)
    simp [taylorCurve_def, hfloor]

/-- **A Priori Step-Image Check (Section 4, symmetric norm-box specialization)**:
if `F₁` is closed, `‖f^{[p+1]}(y)‖ ≤ Mbar` on `F₁` with `0 < Mbar`, `f ∈ C^p`, and for every
`s ∈ [0, hbar]` the single-step Taylor box `{taylorPoly f p qᵢ s} + Box(hbar ^ (p + 1) * Mbar)`
is contained in `F₁`, then `imageSet f {qᵢ} hbar ⊆ F₁`. -/
theorem imageSet_subset_of_taylorApriori {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {qᵢ : EuclideanSpace ℝ (Fin n)} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {hbar Mbar : ℝ}
    (hhbar : 0 < hbar) (hM_pos : 0 < Mbar)
    (hf : ContDiff ℝ (p : ℕ∞ω) f)
    (hF₁_closed : IsClosed F₁)
    (hwp : IsIVPWellPosed f {qᵢ} hbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hapriori : ∀ s ∈ Set.Icc 0 hbar,
      (({taylorPoly f p qᵢ s} : Set (EuclideanSpace ℝ (Fin n))) +
        ((IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n)))) ⊆ F₁) :
    imageSet f {qᵢ} hbar ⊆ F₁ := by
  have hjetM : ∀ y ∈ F₁, ‖ODE.autonomousJet f (p + 1) y‖ ≤ Mbar * ((p + 1).factorial : ℝ) := by
    intro y hy
    have h1 := hM y hy
    rw [norm_normalizedTaylorCoeff_eq, div_le_iff₀ (by positivity)] at h1
    exact h1
  have hqᵢ_F₁ : qᵢ ∈ F₁ := by
    have h0 : taylorPoly f p qᵢ 0 = qᵢ := by
      simp [taylorPoly_def, ODE.autonomousTaylorStep_zero_dt]
    have hbox0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
        ((IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n))) :=
      IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n)) _
        (Metric.mem_closedBall_self (by positivity))
    have hm : qᵢ + 0 ∈ (({taylorPoly f p qᵢ 0} : Set (EuclideanSpace ℝ (Fin n))) +
        ((IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n)))) :=
      ⟨taylorPoly f p qᵢ 0, by simp [h0], 0, hbox0, by simp [h0]⟩
    simpa using hapriori 0 ⟨le_rfl, hhbar.le⟩ hm
  rintro z ⟨x, hx, t, ht, rfl⟩
  let S : Set ℝ := {s ∈ Set.Icc 0 hbar | ∀ u ∈ Set.Icc 0 s, x u ∈ F₁}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hhbar.le⟩, fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0
    have hx0 : x 0 = qᵢ := hx.1
    rw [hx0]
    exact hqᵢ_F₁⟩
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro s hs
    have hs_icc : s ∈ Set.Icc 0 hbar :=
      isClosed_Icc.closure_subset_iff.mpr (fun y (hy : y ∈ S) ↦ hy.1) hs
    refine ⟨hs_icc, fun u hu ↦ ?_⟩
    rcases hu.2.eq_or_lt with rfl | hu_lt
    · rcases hu.1.eq_or_lt with rfl | hu_pos
      · have hx0 : x 0 = qᵢ := hx.1
        rw [hx0]
        exact hqᵢ_F₁
      · have hico_sub : Set.Ico 0 u ⊆ S := by
          intro v hv
          refine ⟨⟨hv.1, hv.2.le.trans hs_icc.2⟩, fun w hw ↦ ?_⟩
          have hw_lt : w < u := lt_of_le_of_lt hw.2 hv.2
          rw [mem_closure_iff_nhds] at hs
          obtain ⟨s', hs'_nhds, hs'_S⟩ := hs (Set.Ioi w) (Ioi_mem_nhds hw_lt)
          exact hs'_S.2 w ⟨hw.1, le_of_lt hs'_nhds⟩
        have hu_clos : u ∈ closure (Set.Ico 0 u) := by
          rw [closure_Ico hu_pos.ne]
          exact ⟨hu.1, le_rfl⟩
        have hx_cont_clos : ContinuousOn x (closure (Set.Ico 0 u)) := by
          rw [closure_Ico hu_pos.ne]
          exact hx.continuousOn.mono (Icc_subset_Icc_right hs_icc.2)
        have hx_clos : x u ∈ closure (x '' Set.Ico 0 u) :=
          hx_cont_clos.image_closure ⟨u, hu_clos, rfl⟩
        exact hF₁_closed.closure_subset_iff.mpr
          (Set.image_subset_iff.mpr fun v hv ↦ (hico_sub hv).2 v ⟨hv.1, le_rfl⟩) hx_clos
    · rw [mem_closure_iff_nhds] at hs
      obtain ⟨s', hs'_nhds, hs'_S⟩ := hs (Set.Ioi u) (Ioi_mem_nhds hu_lt)
      exact hs'_S.2 u ⟨hu.1, le_of_lt hs'_nhds⟩
  have hS_open : IsOpen ((Subtype.val : Set.Icc 0 hbar → ℝ) ⁻¹' S) := by
    rw [Metric.isOpen_iff]
    rintro ⟨s, hs⟩ hsS
    rcases hs.2.eq_or_lt with rfl | hs_lt
    · refine ⟨1, zero_lt_one, fun ⟨u, hu⟩ _ ↦ ?_⟩
      exact ⟨hu, fun v hv ↦ hsS.2 v ⟨hv.1, hv.2.trans hu.2⟩⟩
    · have hx0 : x 0 = qᵢ := hx.1
      have hb := norm_sub_autonomousTaylorStep_le_of_isIVPSolution hx hf le_rfl hs.1
        (by linarith [hs.2]) (fun u hu ↦ hjetM (x u) (hsS.2 u (by simpa using hu)))
      rw [hx0, zero_add] at hb
      have hfac_ne : (((p + 1).factorial : ℝ)) ≠ 0 := by positivity
      have hrem_s : ‖x s - taylorPoly f p qᵢ s‖ ≤ s ^ (p + 1) * Mbar := by
        calc ‖x s - taylorPoly f p qᵢ s‖
            ≤ Mbar * ((p + 1).factorial : ℝ) * s ^ (p + 1) / ((p + 1).factorial : ℝ) := hb
          _ = s ^ (p + 1) * Mbar := by field_simp [hfac_ne]
      have hpow_lt : s ^ (p + 1) * Mbar < hbar ^ (p + 1) * Mbar :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hs_lt hs.1 (Nat.succ_ne_zero p)) hM_pos
      have hlt_s : ‖x s - taylorPoly f p qᵢ s‖ < hbar ^ (p + 1) * Mbar :=
        lt_of_le_of_lt hrem_s hpow_lt
      let d : ℝ → ℝ := fun u ↦ ‖x u - taylorPoly f p qᵢ u‖
      have hd_cont : ContinuousOn d (Set.Icc 0 hbar) :=
        (hx.continuousOn.sub (continuous_taylorPoly f p qᵢ).continuousOn).norm
      have hd_tendsto : ContinuousWithinAt d (Set.Icc 0 hbar) s := hd_cont s hs
      have hev := hd_tendsto.eventually (Iio_mem_nhds hlt_s)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
      refine ⟨δ, hδ_pos, fun ⟨u, hu⟩ hdist ↦ ?_⟩
      refine ⟨hu, fun v hv ↦ ?_⟩
      by_cases hvs : v ≤ s
      · exact hsS.2 v ⟨hv.1, hvs⟩
      · push Not at hvs
        have hv_mem : v ∈ Set.Icc 0 hbar := ⟨hv.1, hv.2.trans hu.2⟩
        have hvu : v ≤ u := hv.2
        have hv_dist : dist v s < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hvs)]
          have hu_dist : dist u s < δ := hdist
          rw [Real.dist_eq] at hu_dist
          linarith [le_abs_self (u - s), hvu]
        have hv_norm : ‖x v - taylorPoly f p qᵢ v‖ ≤ hbar ^ (p + 1) * Mbar :=
          (hδ_ball ⟨Metric.mem_ball.mpr hv_dist, hv_mem⟩).le
        have hbox_v : x v - taylorPoly f p qᵢ v ∈
            ((IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar) : IntervalBox n) :
              Set (EuclideanSpace ℝ (Fin n))) := by
          apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n))
            (hbar ^ (p + 1) * Mbar)
          simpa [Metric.mem_closedBall, dist_eq_norm] using hv_norm
        have hsum_v : x v ∈ (({taylorPoly f p qᵢ v} : Set (EuclideanSpace ℝ (Fin n))) +
            ((IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar) : IntervalBox n) :
              Set (EuclideanSpace ℝ (Fin n)))) := by
          refine ⟨taylorPoly f p qᵢ v, Set.mem_singleton _,
            x v - taylorPoly f p qᵢ v, hbox_v, ?_⟩
          abel_nf
        exact hapriori v hv_mem hsum_v
  have : ConnectedSpace (Set.Icc (0 : ℝ) hbar) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc hhbar.le)
  have hpre_eq : ((Subtype.val : Set.Icc 0 hbar → ℝ) ⁻¹' S) = Set.univ := by
    refine IsClopen.eq_univ ⟨?_, hS_open⟩ ?_
    · exact hS_closed.preimage continuous_subtype_val
    · obtain ⟨s₀, hs₀⟩ := hS_ne
      exact ⟨⟨s₀, hs₀.1⟩, hs₀⟩
  have ht_in : (⟨t, ht⟩ : Set.Icc 0 hbar) ∈ ((Subtype.val : Set.Icc 0 hbar → ℝ) ⁻¹' S) := by
    rw [hpre_eq]
    trivial
  exact ht_in.2 t ⟨ht.1, le_rfl⟩

private def iterInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → (ℝ → E) → (ℝ → E)
  | 0, h => h
  | m + 1, h => fun t ↦ ∫ s in (0 : ℝ)..t, iterInt m h s

private lemma continuous_iterInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h : ℝ → E} (hh : Continuous h) : ∀ m : ℕ, Continuous (iterInt m h)
  | 0 => hh
  | m + 1 => intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_iterInt hh m).intervalIntegrable a b) 0

private lemma hasDerivAt_iterInt_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h : ℝ → E} (hh : Continuous h) (m : ℕ) (t : ℝ) :
    HasDerivAt (iterInt (m + 1) h) (iterInt m h t) t := by
  have hc := continuous_iterInt hh m
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

private lemma iterInt_zero_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) (m : ℕ) : iterInt (m + 1) h 0 = 0 := by
  simp [iterInt]

private lemma iterInt_succ_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h : ℝ → E} (hh : Continuous h) (m : ℕ) (t : ℝ) :
    iterInt (m + 1) h t = ∫ u in (0 : ℝ)..t, ((t - u) ^ m / (m.factorial : ℝ)) • h u := by
  let P : ℝ → E := fun s ↦
    ∑ j ∈ Finset.range (m + 1), ((t - s) ^ j / (j.factorial : ℝ)) • iterInt (m + 1 - j) h s
  have hP_t : P t = iterInt (m + 1) h t := by
    dsimp [P]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      simp [zero_pow hj0]
    · simp
  have hP_0 : P 0 = 0 := by
    dsimp [P]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hpos : 0 < m + 1 - j := by
      have hj_lt := Finset.mem_range.mp hj
      omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hr, iterInt_zero_at_zero, smul_zero]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt P (((t - s) ^ m / (m.factorial : ℝ)) • h s) s := by
    intro s _
    let T : ℕ → E := fun r ↦ ((t - s) ^ r / (r.factorial : ℝ)) • iterInt (m - r) h s
    let U : ℕ → E := fun r ↦ if r = 0 then 0 else T (r - 1)
    have hterm : ∀ j ∈ Finset.range (m + 1),
        HasDerivAt (fun s' ↦ ((t - s') ^ j / (j.factorial : ℝ)) • iterInt (m + 1 - j) h s')
          (U (j + 1) - U j) s := by
      intro j hj
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have hU : U 1 - U 0 = iterInt m h s := by simp [U, T]
        rw [hU]
        simpa using hasDerivAt_iterInt_succ hh m s
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
        have hm1 : m + 1 - (k + 1) = (m - (k + 1)) + 1 := by omega
        have hm2 : m - (k + 1) + 1 = m - k := by omega
        have ha : HasDerivAt (fun s' ↦ (t - s') ^ (k + 1) / ((k + 1).factorial : ℝ))
            (-((t - s) ^ k / (k.factorial : ℝ))) s := by
          have hsub : HasDerivAt (fun s' ↦ t - s') (-1) s := by
            simpa [Pi.sub_def] using (hasDerivAt_const s t).sub (hasDerivAt_id s)
          have hpow := (hsub.pow (k + 1)).div_const ((k + 1).factorial : ℝ)
          convert hpow using 1
          rw [Nat.factorial_succ]
          push_cast
          field_simp
        have hb : HasDerivAt (iterInt (m + 1 - (k + 1)) h) (iterInt (m - (k + 1)) h s) s := by
          rw [hm1]
          exact hasDerivAt_iterInt_succ hh (m - (k + 1)) s
        have hsm := ha.smul hb
        have hU : U (k + 2) - U (k + 1) =
            ((t - s) ^ (k + 1) / ((k + 1).factorial : ℝ)) • iterInt (m - (k + 1)) h s +
              (-((t - s) ^ k / (k.factorial : ℝ))) • iterInt (m - k) h s := by
          dsimp only [U, T]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel,
            show k + 2 - 1 = k + 1 by omega, sub_eq_add_neg, neg_smul]
        rw [hU]
        convert hsm using 1
        simp only [hm1, hm2]
    have hsum := HasDerivAt.fun_sum fun j hj ↦ hterm j hj
    have htele : ∑ j ∈ Finset.range (m + 1), (U (j + 1) - U j) =
        ((t - s) ^ m / (m.factorial : ℝ)) • h s := by
      rw [Finset.sum_range_sub (fun j ↦ U j) (m + 1)]
      simp [U, T, iterInt]
    simpa [P, htele] using hsum
  have hint_cont : Continuous fun u : ℝ ↦ ((t - u) ^ m / (m.factorial : ℝ)) • h u :=
    (((continuous_const.sub continuous_id).pow m).div_const _).smul hh
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hint_cont.intervalIntegrable 0 t)
  rw [heq, hP_t, hP_0, sub_zero]

private lemma taylorApriori_fixedPoint {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {qᵢ : EuclideanSpace ℝ (Fin n)} {F₁ K_err : Set (EuclideanSpace ℝ (Fin n))}
    {hbar : ℝ}
    (hhbar : 0 < hbar)
    (hf : ContDiff ℝ ((p + 1 : ℕ) : ℕ∞ω) f)
    (hKc : Convex ℝ K_err) (hKcl : IsClosed K_err) (hK_cpt : IsCompact K_err)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin n)) ∈ K_err)
    (hK_enc : ∀ s ∈ Set.Icc 0 hbar, ∀ y ∈ F₁,
      s ^ (p + 1) • normalizedTaylorCoeff f (p + 1) y ∈ K_err)
    (hapriori : (taylorPoly f p qᵢ '' Set.Icc 0 hbar) + K_err ⊆ F₁) :
    ∃ z_star : C(Set.Icc (0 : ℝ) hbar, EuclideanSpace ℝ (Fin n)),
      (∀ t : Set.Icc (0 : ℝ) hbar, z_star t ∈ (taylorPoly f p qᵢ '' Set.Icc 0 hbar) + K_err) ∧
      ∀ t : Set.Icc (0 : ℝ) hbar, z_star t =
        taylorPoly f p qᵢ t.1 +
          iterInt (p + 1) (fun u ↦ ODE.autonomousJet f (p + 1)
            (z_star (Set.projIcc 0 hbar hhbar.le u))) t.1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let K₀ : Set E := (taylorPoly f p qᵢ '' Set.Icc 0 hbar) + K_err
  have hK₀_cpt : IsCompact K₀ :=
    (isCompact_Icc.image (continuous_taylorPoly f p qᵢ)).add hK_cpt
  have hK₀_closed : IsClosed K₀ := hK₀_cpt.isClosed
  obtain ⟨M_B, hK₀_ball⟩ := hK₀_cpt.isBounded.subset_closedBall (0 : E)
  have hf_jet : ContDiff ℝ 1 (ODE.autonomousJet f (p + 1)) := by
    apply ODE.contDiff_autonomousJet hf
    rw [add_comm]
  obtain ⟨C_J, hC_J⟩ :=
    (hf_jet.contDiffOn).exists_lipschitzOnWith one_ne_zero
      (convex_closedBall (0 : E) M_B) (isCompact_closedBall (0 : E) M_B)
  let proj : ℝ → Set.Icc (0 : ℝ) hbar := Set.projIcc 0 hbar hhbar.le
  let Φ_raw : C(Set.Icc (0 : ℝ) hbar, E) → ℝ → E := fun z t ↦
    taylorPoly f p qᵢ t +
      iterInt (p + 1) (fun u ↦ ODE.autonomousJet f (p + 1) (z (proj u))) t
  have hΦ_cont : ∀ z : C(Set.Icc (0 : ℝ) hbar, E), Continuous (Φ_raw z) := fun z ↦ by
    refine (continuous_taylorPoly f p qᵢ).add ?_
    refine continuous_iterInt ?_ (p + 1)
    exact (hf_jet.continuous.comp (z.continuous.comp continuous_projIcc))
  let Φ : C(Set.Icc (0 : ℝ) hbar, E) → C(Set.Icc (0 : ℝ) hbar, E) := fun z ↦
    ⟨fun t ↦ Φ_raw z t.1, (hΦ_cont z).comp continuous_subtype_val⟩
  let S_fun : Set C(Set.Icc (0 : ℝ) hbar, E) := {z | ∀ t : Set.Icc (0 : ℝ) hbar, z t ∈ K₀}
  have hS_closed : IsClosed S_fun := by
    have hEq : S_fun =
        ⋂ t : Set.Icc (0 : ℝ) hbar, (fun z : C(Set.Icc (0 : ℝ) hbar, E) ↦ z t) ⁻¹' K₀ := by
      ext z; simp [S_fun]
    rw [hEq]
    refine isClosed_iInter fun t ↦ hK₀_closed.preimage ?_
    exact continuous_eval.comp (continuous_id.prodMk continuous_const)
  have hΦ_mem : ∀ {z : C(Set.Icc (0 : ℝ) hbar, E)}, z ∈ S_fun → Φ z ∈ S_fun := by
    intro z hz ⟨t, ht⟩
    change taylorPoly f p qᵢ t +
        iterInt (p + 1) (fun u ↦ ODE.autonomousJet f (p + 1) (z (proj u))) t ∈ K₀
    have hint_mem :
        iterInt (p + 1) (fun u ↦ ODE.autonomousJet f (p + 1) (z (proj u))) t ∈ K_err := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simpa [iterInt_zero_at_zero] using hK_zero
      · let g : ℝ → E := fun u ↦ ODE.autonomousJet f (p + 1) (z (proj u))
        have hg_cont : Continuous g := hf_jet.continuous.comp (z.continuous.comp continuous_projIcc)
        rw [iterInt_succ_eq_integral hg_cont p t]
        have hcomp : ∫ u in (0 : ℝ)..t, ((t - u) ^ p / (p.factorial : ℝ)) • g u =
            t • ∫ v in (0 : ℝ)..1, ((t - t * v) ^ p / (p.factorial : ℝ)) • g (t * v) := by
          have h := intervalIntegral.integral_comp_mul_left
            (fun u ↦ ((t - u) ^ p / (p.factorial : ℝ)) • g u) ht_pos.ne' (a := 0) (b := 1)
          simp only [mul_zero, mul_one] at h
          have h2 := congrArg (t • ·) h
          rw [smul_inv_smul₀ ht_pos.ne'] at h2
          exact h2.symm
        rw [hcomp, ← intervalIntegral.integral_smul]
        have hrew : (fun v : ℝ ↦ t • (((t - t * v) ^ p / (p.factorial : ℝ)) • g (t * v))) =
            fun v : ℝ ↦ ((p + 1 : ℝ) * (1 - v) ^ p) •
              (t ^ (p + 1) • normalizedTaylorCoeff f (p + 1) (z (proj (t * v)))) := by
          funext v
          have hsub : t - t * v = t * (1 - v) := by ring
          dsimp only [g]
          rw [hsub, mul_pow, normalizedTaylorCoeff_def, smul_smul, smul_smul, smul_smul]
          refine congrArg
            (fun c : ℝ ↦ c • ODE.autonomousJet f (p + 1) (z (proj (t * v)))) ?_
          have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
          have hfac : (p.factorial : ℝ) ≠ 0 := by positivity
          rw [pow_succ, Nat.factorial_succ]
          push_cast
          field_simp [hp1, hfac]
        rw [hrew]
        refine closedConvex_integral_mem hKc hKcl ?_ ?_ ?_ ?_ ?_
        · exact (continuous_const.mul ((continuous_const.sub continuous_id).pow p)).continuousOn
        · intro v hv
          exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hv.2) p)
        · have h_anti : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun r : ℝ ↦ -((1 - r) ^ (p + 1))) ((p + 1 : ℝ) * (1 - v) ^ p) v := by
            intro v _
            have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) v := by
              simpa [Pi.sub_def] using (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)
            convert (h1.pow (p + 1)).neg using 1
            push_cast
            ring
          have hc : Continuous (fun v : ℝ ↦ (p + 1 : ℝ) * (1 - v) ^ p) :=
            continuous_const.mul ((continuous_const.sub continuous_id).pow p)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_anti (hc.intervalIntegrable 0 1)]
          simp
        · have hnorm_cont : Continuous (fun v : ℝ ↦
              t ^ (p + 1) • normalizedTaylorCoeff f (p + 1) (z (proj (t * v)))) := by
            refine (continuous_const (y := t ^ (p + 1))).smul ?_
            have hnc : Continuous (normalizedTaylorCoeff f (p + 1)) := by
              change Continuous (fun y : E ↦
                (((p + 1).factorial : ℝ))⁻¹ • ODE.autonomousJet f (p + 1) y)
              exact (continuous_const (y := (((p + 1).factorial : ℝ))⁻¹)).smul hf_jet.continuous
            exact hnc.comp
              (z.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id)))
          exact hnorm_cont.continuousOn
        · intro v hv
          have hz_F₁ : z (proj (t * v)) ∈ F₁ := hapriori (hz (proj (t * v)))
          exact hK_enc t ht (z (proj (t * v))) hz_F₁
    exact ⟨taylorPoly f p qᵢ t, ⟨t, ht, rfl⟩, _, hint_mem, rfl⟩
  have hΦ_iter_mem : ∀ k : ℕ, ∀ z : C(Set.Icc (0 : ℝ) hbar, E),
      z ∈ S_fun → Φ^[k] z ∈ S_fun := fun k z hz ↦ by
    induction k with
    | zero => exact hz
    | succ k ih => rw [Function.iterate_succ_apply']; exact hΦ_mem ih
  let z₀ : C(Set.Icc (0 : ℝ) hbar, E) :=
    ⟨fun t ↦ taylorPoly f p qᵢ t.1, (continuous_taylorPoly f p qᵢ).comp continuous_subtype_val⟩
  have hz₀_mem : z₀ ∈ S_fun := fun ⟨t, ht⟩ ↦
    ⟨taylorPoly f p qᵢ t, ⟨t, ht, rfl⟩, 0, hK_zero, by simp [z₀]⟩
  let K_lip : ℝ := (C_J : ℝ) * hbar ^ p / (p.factorial : ℝ)
  have hK_lip_nonneg : 0 ≤ K_lip := by positivity
  have hΦ_lip : ∀ m : ℕ, ∀ {z₁ z₂ : C(Set.Icc (0 : ℝ) hbar, E)},
      z₁ ∈ S_fun → z₂ ∈ S_fun → ∀ t : Set.Icc (0 : ℝ) hbar,
        ‖(Φ^[m] z₁) t - (Φ^[m] z₂) t‖ ≤
          (K_lip * t.1) ^ m / (m.factorial : ℝ) * dist z₁ z₂ := by
    intro m
    induction m with
    | zero =>
      intro z₁ z₂ _ _ t
      simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul]
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist t
    | succ m ih =>
      intro z₁ z₂ hz₁ hz₂ ⟨t, ht⟩
      have hm_mem1 : (Φ^[m] z₁) ∈ S_fun := hΦ_iter_mem m z₁ hz₁
      have hm_mem2 : (Φ^[m] z₂) ∈ S_fun := hΦ_iter_mem m z₂ hz₂
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      let g₁ : ℝ → E := fun u ↦ ODE.autonomousJet f (p + 1) ((Φ^[m] z₁) (proj u))
      let g₂ : ℝ → E := fun u ↦ ODE.autonomousJet f (p + 1) ((Φ^[m] z₂) (proj u))
      have hg₁_cont : Continuous g₁ :=
        hf_jet.continuous.comp ((Φ^[m] z₁).continuous.comp continuous_projIcc)
      have hg₂_cont : Continuous g₂ :=
        hf_jet.continuous.comp ((Φ^[m] z₂).continuous.comp continuous_projIcc)
      have hdiff : (Φ (Φ^[m] z₁)) ⟨t, ht⟩ - (Φ (Φ^[m] z₂)) ⟨t, ht⟩ =
          ∫ u in (0 : ℝ)..t, ((t - u) ^ p / (p.factorial : ℝ)) • (g₁ u - g₂ u) := by
        change (taylorPoly f p qᵢ t + iterInt (p + 1) g₁ t) -
            (taylorPoly f p qᵢ t + iterInt (p + 1) g₂ t) = _
        rw [add_sub_add_left_eq_sub,
          iterInt_succ_eq_integral hg₁_cont p t, iterInt_succ_eq_integral hg₂_cont p t]
        have hc1 : Continuous fun u : ℝ ↦ ((t - u) ^ p / (p.factorial : ℝ)) • g₁ u :=
          (((continuous_const.sub continuous_id).pow p).div_const _).smul hg₁_cont
        have hc2 : Continuous fun u : ℝ ↦ ((t - u) ^ p / (p.factorial : ℝ)) • g₂ u :=
          (((continuous_const.sub continuous_id).pow p).div_const _).smul hg₂_cont
        rw [← intervalIntegral.integral_sub
          (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]
        congr 1
        ext u
        rw [smul_sub]
      rw [hdiff]
      have hbound_integrand : ∀ u ∈ Set.Icc 0 t,
          ‖((t - u) ^ p / (p.factorial : ℝ)) • (g₁ u - g₂ u)‖ ≤
            (K_lip * (K_lip * u) ^ m / (m.factorial : ℝ) * dist z₁ z₂) := by
        intro u hu
        have hu_icc : u ∈ Set.Icc 0 hbar := ⟨hu.1, hu.2.trans ht.2⟩
        have hproj_u : proj u = ⟨u, hu_icc⟩ := Set.projIcc_of_mem hhbar.le hu_icc
        have hz1_ball : (Φ^[m] z₁) (proj u) ∈ Metric.closedBall (0 : E) M_B :=
          hK₀_ball (hm_mem1 (proj u))
        have hz2_ball : (Φ^[m] z₂) (proj u) ∈ Metric.closedBall (0 : E) M_B :=
          hK₀_ball (hm_mem2 (proj u))
        have hlip_u : ‖g₁ u - g₂ u‖ ≤
            (C_J : ℝ) * ‖(Φ^[m] z₁) (proj u) - (Φ^[m] z₂) (proj u)‖ := by
          simpa [g₁, g₂, dist_eq_norm] using hC_J.dist_le_mul _ hz1_ball _ hz2_ball
        have hih_u : ‖(Φ^[m] z₁) (proj u) - (Φ^[m] z₂) (proj u)‖ ≤
            (K_lip * u) ^ m / (m.factorial : ℝ) * dist z₁ z₂ := by
          simpa [hproj_u] using ih hz₁ hz₂ ⟨u, hu_icc⟩
        have hpow_le : (t - u) ^ p / (p.factorial : ℝ) ≤ hbar ^ p / (p.factorial : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_left₀ (sub_nonneg.mpr hu.2) (by linarith [hu.1, ht.2]) p
        have htu_nonneg : 0 ≤ (t - u) ^ p / (p.factorial : ℝ) :=
          div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) p) (by positivity)
        rw [norm_smul, Real.norm_of_nonneg htu_nonneg]
        calc ((t - u) ^ p / (p.factorial : ℝ)) * ‖g₁ u - g₂ u‖
            ≤ (hbar ^ p / (p.factorial : ℝ)) *
                ((C_J : ℝ) * ‖(Φ^[m] z₁) (proj u) - (Φ^[m] z₂) (proj u)‖) :=
              mul_le_mul hpow_le hlip_u (norm_nonneg _) (by positivity)
          _ = K_lip * ‖(Φ^[m] z₁) (proj u) - (Φ^[m] z₂) (proj u)‖ := by simp only [K_lip]; ring
          _ ≤ K_lip * ((K_lip * u) ^ m / (m.factorial : ℝ) * dist z₁ z₂) :=
              mul_le_mul_of_nonneg_left hih_u hK_lip_nonneg
          _ = K_lip * (K_lip * u) ^ m / (m.factorial : ℝ) * dist z₁ z₂ := by ring
      have hc_rhs : Continuous (fun u : ℝ ↦
          K_lip * (K_lip * u) ^ m / (m.factorial : ℝ) * dist z₁ z₂) := by fun_prop
      have hnorm_le : ‖∫ u in (0 : ℝ)..t, ((t - u) ^ p / (p.factorial : ℝ)) • (g₁ u - g₂ u)‖ ≤
          ∫ u in (0 : ℝ)..t, K_lip * (K_lip * u) ^ m / (m.factorial : ℝ) * dist z₁ z₂ := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ (hc_rhs.intervalIntegrable 0 t)
        filter_upwards with u hu
        exact hbound_integrand u ⟨hu.1.le, hu.2⟩
      have h_eval : ∫ u in (0 : ℝ)..t, K_lip * (K_lip * u) ^ m / (m.factorial : ℝ) * dist z₁ z₂ =
          (K_lip * t) ^ (m + 1) / ((m + 1).factorial : ℝ) * dist z₁ z₂ := by
        have hderiv_r : ∀ u ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt
              (fun r : ℝ ↦ (K_lip * r) ^ (m + 1) / ((m + 1).factorial : ℝ) * dist z₁ z₂)
              (K_lip * (K_lip * u) ^ m / (m.factorial : ℝ) * dist z₁ z₂) u := by
          intro u _
          have h1 : HasDerivAt (fun r : ℝ ↦ K_lip * r) K_lip u := by
            simpa using (hasDerivAt_id u).const_mul K_lip
          have h2 := ((h1.pow (m + 1)).div_const ((m + 1).factorial : ℝ)).mul_const
            (dist z₁ z₂)
          convert h2 using 1
          rw [Nat.factorial_succ]
          push_cast
          have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hfac, hm1]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r (hc_rhs.intervalIntegrable 0 t)]
        simp
      exact hnorm_le.trans_eq h_eval
  let z_seq : ℕ → C(Set.Icc (0 : ℝ) hbar, E) := fun m ↦ Φ^[m] z₀
  have hz_seq_mem : ∀ m, z_seq m ∈ S_fun := fun m ↦ hΦ_iter_mem m z₀ hz₀_mem
  have hdist_seq : ∀ m, dist (z_seq m) (z_seq (m + 1)) ≤
      (K_lip * hbar) ^ m / (m.factorial : ℝ) * dist (Φ z₀) z₀ := fun m ↦ by
    rw [dist_comm, ContinuousMap.dist_le (by positivity)]
    intro ⟨t, ht⟩
    rw [dist_eq_norm]
    have hstep : z_seq (m + 1) = Φ^[m] (Φ z₀) := by
      simp [z_seq, Function.iterate_succ_apply]
    have h0 : z_seq m = Φ^[m] z₀ := rfl
    rw [hstep, h0]
    refine (hΦ_lip m (hΦ_mem hz₀_mem) hz₀_mem ⟨t, ht⟩).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (mul_nonneg hK_lip_nonneg ht.1)
      (mul_le_mul_of_nonneg_left ht.2 hK_lip_nonneg) m
  have hsumm : Summable fun m : ℕ ↦ (K_lip * hbar) ^ m / (m.factorial : ℝ) * dist (Φ z₀) z₀ :=
    (Real.summable_pow_div_factorial (K_lip * hbar)).mul_right _
  have hcauchy : CauchySeq z_seq := cauchySeq_of_summable_dist (hsumm.of_nonneg_of_le
    (fun _ ↦ dist_nonneg) hdist_seq)
  obtain ⟨z_star, hz_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_star_mem : z_star ∈ S_fun :=
    hS_closed.mem_of_tendsto hz_tendsto (Eventually.of_forall hz_seq_mem)
  have hΦ_cont_S : ContinuousOn Φ S_fun := by
    rw [Metric.continuousOn_iff]
    intro z₁ hz₁ ε hε
    refine ⟨ε / (K_lip * hbar + 1), div_pos hε (by positivity), fun z₂ hz₂ hdist ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro ⟨t, ht⟩
    rw [dist_eq_norm]
    have h1 := hΦ_lip 1 hz₂ hz₁ ⟨t, ht⟩
    simp only [Function.iterate_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    have hle : K_lip * t * dist z₂ z₁ ≤ K_lip * hbar * dist z₂ z₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hK_lip_nonneg) dist_nonneg
    have hlt_eps : K_lip * hbar * dist z₂ z₁ < ε := by
      have hdm : dist z₂ z₁ < ε / (K_lip * hbar + 1) := hdist
      calc K_lip * hbar * dist z₂ z₁
          ≤ (K_lip * hbar + 1) * dist z₂ z₁ := by
            nlinarith [dist_nonneg (x := z₂) (y := z₁)]
        _ < (K_lip * hbar + 1) * (ε / (K_lip * hbar + 1)) :=
            mul_lt_mul_of_pos_left hdm (by positivity)
        _ = ε := by field_simp
    exact lt_of_le_of_lt (h1.trans hle) hlt_eps
  have hΦ_tendsto : Tendsto (fun m ↦ Φ (z_seq m)) atTop (𝓝 (Φ z_star)) :=
    (hΦ_cont_S z_star hz_star_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tendsto
        (Eventually.of_forall hz_seq_mem))
  have hz_succ_tendsto : Tendsto (fun m ↦ z_seq (m + 1)) atTop (𝓝 z_star) :=
    hz_tendsto.comp (tendsto_add_atTop_nat 1)
  have hz_fix : Φ z_star = z_star := by
    refine tendsto_nhds_unique (hΦ_tendsto.congr fun m ↦ ?_) hz_succ_tendsto
    simp [z_seq, Function.iterate_succ_apply']
  refine ⟨z_star, hz_star_mem, fun t ↦ ?_⟩
  exact (congrFun (congrArg DFunLike.coe hz_fix) t).symm

private lemma taylorApriori_sol_of_fixedPoint {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {qᵢ : EuclideanSpace ℝ (Fin n)} {K_err : Set (EuclideanSpace ℝ (Fin n))}
    {hbar : ℝ}
    (hp : 1 ≤ p) (hhbar : 0 < hbar)
    (hf : ContDiff ℝ ((p + 1 : ℕ) : ℕ∞ω) f)
    (hK_cpt : IsCompact K_err)
    (z_star : C(Set.Icc (0 : ℝ) hbar, EuclideanSpace ℝ (Fin n)))
    (hz_star_mem : ∀ t : Set.Icc (0 : ℝ) hbar,
      z_star t ∈ (taylorPoly f p qᵢ '' Set.Icc 0 hbar) + K_err)
    (hz_fix : ∀ t : Set.Icc (0 : ℝ) hbar, z_star t =
      taylorPoly f p qᵢ t.1 +
        iterInt (p + 1) (fun u ↦ ODE.autonomousJet f (p + 1)
          (z_star (Set.projIcc 0 hbar hhbar.le u))) t.1) :
    let x_star : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
      taylorPoly f p qᵢ t +
        iterInt (p + 1) (fun u ↦ ODE.autonomousJet f (p + 1)
          (z_star (Set.projIcc 0 hbar hhbar.le u))) t
    IsIVPSolution f {qᵢ} hbar x_star ∧
      ∀ t ∈ Set.Icc 0 hbar, x_star t ∈ (taylorPoly f p qᵢ '' Set.Icc 0 hbar) + K_err := by
  let E := EuclideanSpace ℝ (Fin n)
  let K₀ : Set E := (taylorPoly f p qᵢ '' Set.Icc 0 hbar) + K_err
  have hK₀_cpt : IsCompact K₀ :=
    (isCompact_Icc.image (continuous_taylorPoly f p qᵢ)).add hK_cpt
  have hf_jet : ContDiff ℝ 1 (ODE.autonomousJet f (p + 1)) := by
    apply ODE.contDiff_autonomousJet hf
    rw [add_comm]
  let proj : ℝ → Set.Icc (0 : ℝ) hbar := Set.projIcc 0 hbar hhbar.le
  let g_star : ℝ → E := fun u ↦ ODE.autonomousJet f (p + 1) (z_star (proj u))
  have hg_star_cont : Continuous g_star :=
    hf_jet.continuous.comp (z_star.continuous.comp continuous_projIcc)
  let x_star : ℝ → E := fun t ↦ taylorPoly f p qᵢ t + iterInt (p + 1) g_star t
  have hx_star_eq : ∀ {t : ℝ} (ht : t ∈ Set.Icc 0 hbar), x_star t = z_star ⟨t, ht⟩ :=
    fun {t} ht ↦ (hz_fix ⟨t, ht⟩).symm
  have hx_star_mem_K₀ : ∀ {t : ℝ}, t ∈ Set.Icc 0 hbar → x_star t ∈ K₀ := fun {t} ht ↦ by
    rw [hx_star_eq ht]
    exact hz_star_mem ⟨t, ht⟩
  let y : ℕ → ℝ → E := fun j t ↦
    (∑ k ∈ Finset.range (p + 1 - j), (t ^ k / (k.factorial : ℝ)) • ODE.autonomousJet f (j + k) qᵢ) +
      iterInt (p + 1 - j) g_star t
  have hy_zero_eq : ∀ t, y 0 t = x_star t := fun t ↦ by
    dsimp [y, x_star]
    congr 1
    rw [taylorPoly_eq_sum_normalizedTaylorCoeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [normalizedTaylorCoeff_def, smul_smul, div_eq_mul_inv]
  have hy_succ_eq : ∀ {t : ℝ}, t ∈ Set.Icc 0 hbar →
      y (p + 1) t = ODE.autonomousJet f (p + 1) (x_star t) := fun {t} ht ↦ by
    dsimp [y]
    simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_add, iterInt]
    dsimp [g_star]
    have hproj : proj t = ⟨t, ht⟩ := Set.projIcc_of_mem hhbar.le ht
    rw [hproj, hx_star_eq ht]
  have hy_at_zero : ∀ j ≤ p, y j 0 = ODE.autonomousJet f j qᵢ := fun j hj ↦ by
    dsimp [y]
    have hpos : 0 < p + 1 - j := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hint0 : iterInt (p + 1 - j) g_star 0 = 0 := by rw [hr, iterInt_zero_at_zero]
    rw [hint0, add_zero, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [zero_pow hk0]
    · intro hk0; exact absurd (Finset.mem_range.mpr hpos) hk0
  have hy_deriv : ∀ j ≤ p, ∀ t : ℝ, HasDerivAt (y j) (y (j + 1) t) t := fun j hj t ↦ by
    dsimp [y]
    have hdiff_j : p + 1 - j = (p - j) + 1 := by omega
    have hdiff_j1 : p + 1 - (j + 1) = p - j := by omega
    have hint_d :
        HasDerivAt (iterInt (p + 1 - j) g_star) (iterInt (p + 1 - (j + 1)) g_star t) t := by
      rw [hdiff_j, hdiff_j1]
      exact hasDerivAt_iterInt_succ hg_star_cont (p - j) t
    have hsum_d : HasDerivAt
        (fun s ↦ ∑ k ∈ Finset.range (p + 1 - j),
          (s ^ k / (k.factorial : ℝ)) • ODE.autonomousJet f (j + k) qᵢ)
        (∑ k ∈ Finset.range (p + 1 - (j + 1)),
          (t ^ k / (k.factorial : ℝ)) • ODE.autonomousJet f (j + 1 + k) qᵢ) t := by
      rw [hdiff_j, hdiff_j1]
      have hfun_eq : (fun s : ℝ ↦ ∑ k ∈ Finset.range ((p - j) + 1),
          (s ^ k / (k.factorial : ℝ)) • ODE.autonomousJet f (j + k) qᵢ) =
          fun s : ℝ ↦ ODE.autonomousJet f j qᵢ + ∑ k ∈ Finset.range (p - j),
            (s ^ (k + 1) / ((k + 1).factorial : ℝ)) • ODE.autonomousJet f (j + (k + 1)) qᵢ := by
        ext s
        rw [Finset.sum_range_succ']
        simp [add_comm]
      rw [hfun_eq]
      have hsum_each : HasDerivAt
          (fun s : ℝ ↦ ∑ k ∈ Finset.range (p - j),
            (s ^ (k + 1) / ((k + 1).factorial : ℝ)) • ODE.autonomousJet f (j + (k + 1)) qᵢ)
          (∑ k ∈ Finset.range (p - j),
            (t ^ k / (k.factorial : ℝ)) • ODE.autonomousJet f (j + 1 + k) qᵢ) t := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / ((k + 1).factorial : ℝ))
            (t ^ k / (k.factorial : ℝ)) t := by
          have hp_d := (hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)
          convert hp_d using 1
          rw [Nat.factorial_succ]
          push_cast
          have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hfac, hk1]
        simpa [show j + 1 + k = j + (k + 1) by omega] using
          hpow.smul_const (ODE.autonomousJet f (j + (k + 1)) qᵢ)
      exact hsum_each.const_add (ODE.autonomousJet f j qᵢ)
    exact hsum_d.add hint_d
  have hy0_fun : y 0 = x_star := funext hy_zero_eq
  have hjet_c1 : ∀ k : Fin p, ContDiff ℝ 1 (ODE.autonomousJet f (k.1 + 1)) := fun k ↦ by
    apply ODE.contDiff_autonomousJet hf
    exact_mod_cast (by omega : 1 + (k.1 + 1) ≤ (p + 1) + 1)
  have hC_fn : ∀ k : Fin p, ∃ Ck : ℝ, ∀ u ∈ K₀,
      ‖fderiv ℝ (ODE.autonomousJet f (k.1 + 1)) u‖ ≤ Ck := fun k ↦ by
    have hcont_f : Continuous (fderiv ℝ (ODE.autonomousJet f (k.1 + 1))) :=
      (hjet_c1 k).continuous_fderiv one_ne_zero
    exact hK₀_cpt.exists_bound_of_continuousOn hcont_f.continuousOn
  choose C_fn hC_fn using hC_fn
  let C_D : ℝ := max 0 (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ C_fn)
  have hC_D : ∀ k : Fin p, ∀ u ∈ K₀,
      ‖fderiv ℝ (ODE.autonomousJet f (k.1 + 1)) u‖ ≤ C_D := fun k u hu ↦
    (hC_fn k u hu).trans ((Finset.le_sup' C_fn (Finset.mem_univ k)).trans (le_max_right _ _))
  let w : ℝ → (Fin p → E) := fun t k ↦ y (k.1 + 1) t - ODE.autonomousJet f (k.1 + 1) (x_star t)
  let w' : ℝ → (Fin p → E) := fun t k ↦
    y (k.1 + 2) t - fderiv ℝ (ODE.autonomousJet f (k.1 + 1)) (x_star t) (y 1 t)
  have hw_coord : ∀ (t : ℝ) (k : Fin p), HasDerivAt (fun s ↦ w s k) (w' t k) t := fun t k ↦ by
    have hk_le : k.1 + 1 ≤ p := k.2
    have hd1 : HasDerivAt (y (k.1 + 1)) (y (k.1 + 2) t) t := hy_deriv (k.1 + 1) hk_le t
    have hx_d : HasDerivAt x_star (y 1 t) t := by
      have h0 := hy_deriv 0 (Nat.zero_le p) t
      rwa [← hy0_fun]
    have hjet_d : DifferentiableAt ℝ (ODE.autonomousJet f (k.1 + 1)) (x_star t) :=
      (hjet_c1 k).differentiable one_ne_zero (x_star t)
    have hd2 : HasDerivAt (fun s ↦ ODE.autonomousJet f (k.1 + 1) (x_star s))
        (fderiv ℝ (ODE.autonomousJet f (k.1 + 1)) (x_star t) (y 1 t)) t :=
      hjet_d.hasFDerivAt.comp_hasDerivAt t hx_d
    exact hd1.sub hd2
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (w' t) t := fun t ↦ by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi := hasFDerivAt_pi.mpr fun k ↦ (hw_coord t k).hasFDerivAt
    convert hpi using 1
    ext c k
    simp
  have hw_zero : w 0 = 0 := by
    ext k
    have hx0 : x_star 0 = qᵢ := by
      rw [← hy_zero_eq 0, hy_at_zero 0 (Nat.zero_le p), ODE.autonomousJet_zero]
    simp [w, hy_at_zero (k.1 + 1) k.2, hx0]
  have hw_bound : ∀ t ∈ Set.Ico 0 hbar, ‖w' t‖ ≤ (1 + C_D) * ‖w t‖ := fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc 0 hbar := Ico_subset_Icc_self ht
    have hCD0 : 0 ≤ C_D := le_max_left _ _
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))]
    intro k
    have hrewrite : w' t k =
        (y (k.1 + 2) t - ODE.autonomousJet f (k.1 + 2) (x_star t)) -
          fderiv ℝ (ODE.autonomousJet f (k.1 + 1)) (x_star t)
            (y 1 t - ODE.autonomousJet f 1 (x_star t)) := by
      dsimp [w']
      rw [map_sub, ODE.autonomousJet_succ, ODE.autonomousJet_one]
      abel
    rw [hrewrite]
    have hterm1 : ‖y (k.1 + 2) t - ODE.autonomousJet f (k.1 + 2) (x_star t)‖ ≤ ‖w t‖ := by
      by_cases hlt : k.1 + 1 < p
      · exact norm_le_pi_norm (w t) ⟨k.1 + 1, hlt⟩
      · have heq : k.1 + 2 = p + 1 := by omega
        rw [heq, hy_succ_eq ht_icc, sub_self, norm_zero]
        exact norm_nonneg _
    have hterm2 : ‖fderiv ℝ (ODE.autonomousJet f (k.1 + 1)) (x_star t)
        (y 1 t - ODE.autonomousJet f 1 (x_star t))‖ ≤ C_D * ‖w t‖ := by
      have hfd_le : ‖fderiv ℝ (ODE.autonomousJet f (k.1 + 1)) (x_star t)‖ ≤ C_D :=
        hC_D k (x_star t) (hx_star_mem_K₀ ht_icc)
      have hw0_le : ‖y 1 t - ODE.autonomousJet f 1 (x_star t)‖ ≤ ‖w t‖ :=
        norm_le_pi_norm (w t) ⟨0, hp⟩
      calc ‖fderiv ℝ (ODE.autonomousJet f (k.1 + 1)) (x_star t)
              (y 1 t - ODE.autonomousJet f 1 (x_star t))‖
          ≤ ‖fderiv ℝ (ODE.autonomousJet f (k.1 + 1)) (x_star t)‖ *
              ‖y 1 t - ODE.autonomousJet f 1 (x_star t)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C_D * ‖w t‖ := mul_le_mul hfd_le hw0_le (norm_nonneg _) hCD0
    calc ‖(y (k.1 + 2) t - ODE.autonomousJet f (k.1 + 2) (x_star t)) -
            fderiv ℝ (ODE.autonomousJet f (k.1 + 1)) (x_star t)
              (y 1 t - ODE.autonomousJet f 1 (x_star t))‖
        ≤ ‖y (k.1 + 2) t - ODE.autonomousJet f (k.1 + 2) (x_star t)‖ +
            ‖fderiv ℝ (ODE.autonomousJet f (k.1 + 1)) (x_star t)
              (y 1 t - ODE.autonomousJet f 1 (x_star t))‖ := norm_sub_le _ _
      _ ≤ ‖w t‖ + C_D * ‖w t‖ := add_le_add hterm1 hterm2
      _ = (1 + C_D) * ‖w t‖ := by ring
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw_deriv t).continuousAt
  have hw_zero_Icc : ∀ t ∈ Set.Icc 0 hbar, w t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hw_cont.continuousOn
      (fun t _ ↦ (hw_deriv t).hasDerivWithinAt) hw_zero hw_bound
  refine ⟨⟨?_, fun t ht ↦ ?_⟩, fun t ht ↦ hx_star_mem_K₀ ht⟩
  · change x_star 0 ∈ ({qᵢ} : Set E)
    rw [Set.mem_singleton_iff, ← hy_zero_eq 0, hy_at_zero 0 (Nat.zero_le p),
      ODE.autonomousJet_zero]
  · have hw0 : w t ⟨0, hp⟩ = 0 := by rw [hw_zero_Icc t ht]; rfl
    have hy1 : y 1 t = f (x_star t) := by
      have hsub : y 1 t - ODE.autonomousJet f 1 (x_star t) = 0 := hw0
      rw [ODE.autonomousJet_one] at hsub
      exact sub_eq_zero.mp hsub
    have hd : HasDerivWithinAt (y 0) (f (x_star t)) (Set.Icc 0 hbar) t := by
      have h0 := (hy_deriv 0 (Nat.zero_le p) t).hasDerivWithinAt (s := Set.Icc 0 hbar)
      rwa [hy1] at h0
    change HasDerivWithinAt x_star (f (x_star t)) (Set.Icc 0 hbar) t
    rwa [hy0_fun] at hd

private lemma taylorApriori_closedConvexError {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {qᵢ : EuclideanSpace ℝ (Fin n)} {F₁ K_err : Set (EuclideanSpace ℝ (Fin n))}
    {hbar : ℝ}
    (hp : 1 ≤ p) (hhbar : 0 < hbar)
    (hf : ContDiff ℝ ((p + 1 : ℕ) : ℕ∞ω) f)
    (hKc : Convex ℝ K_err) (hKcl : IsClosed K_err) (hK_cpt : IsCompact K_err)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin n)) ∈ K_err)
    (hK_enc : ∀ s ∈ Set.Icc 0 hbar, ∀ y ∈ F₁,
      s ^ (p + 1) • normalizedTaylorCoeff f (p + 1) y ∈ K_err)
    (hapriori : (taylorPoly f p qᵢ '' Set.Icc 0 hbar) + K_err ⊆ F₁) :
    imageSet f {qᵢ} hbar ⊆ F₁ := by
  obtain ⟨z_star, hz_mem, hz_fix⟩ :=
    taylorApriori_fixedPoint hhbar hf hKc hKcl hK_cpt hK_zero hK_enc hapriori
  obtain ⟨hx_star_sol, hx_star_mem⟩ :=
    taylorApriori_sol_of_fixedPoint hp hhbar hf hK_cpt z_star hz_mem hz_fix
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 p)
  rintro z ⟨x, hx, t, ht, rfl⟩
  have heq : x t = _ := eqOn_of_isIVPSolution hf1.locallyLipschitz hx hx_star_sol ht
  rw [heq]
  exact hapriori (hx_star_mem t ht)

/-- **A Priori Step-Image Check (Section 4, arbitrary interval-box remainder)**:
for `p ≥ 1`, `0 < hbar`, `f ∈ C^{p+1}`, and any `IntervalBox n` `R` enclosing
`{s ^ (p + 1) • f^{[p+1]}(y) | s ∈ [0, hbar], y ∈ F₁}`, if
`T_{qᵢ, hbar}([0, hbar]) + R ⊆ F₁`, then `imageSet f {qᵢ} hbar ⊆ F₁`. -/
theorem imageSet_subset_of_taylorApriori_box {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {qᵢ : EuclideanSpace ℝ (Fin n)} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {R : IntervalBox n} {hbar : ℝ}
    (hp : 1 ≤ p) (hhbar : 0 < hbar)
    (hf : ContDiff ℝ ((p + 1 : ℕ) : ℕ∞ω) f)
    (hR_enc : ∀ s ∈ Set.Icc 0 hbar, ∀ y ∈ F₁,
      s ^ (p + 1) • normalizedTaylorCoeff f (p + 1) y ∈
        (R : Set (EuclideanSpace ℝ (Fin n))))
    (hapriori : ((taylorCurve f p qᵢ hbar '' Set.Icc 0 hbar) +
      (R : Set (EuclideanSpace ℝ (Fin n)))) ⊆ F₁) :
    imageSet f {qᵢ} hbar ⊆ F₁ := by
  have himg_eq :
      taylorCurve f p qᵢ hbar '' Set.Icc 0 hbar = taylorPoly f p qᵢ '' Set.Icc 0 hbar := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (taylorCurve_eq_taylorPoly_of_mem_Icc f p qᵢ hhbar ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, taylorCurve_eq_taylorPoly_of_mem_Icc f p qᵢ hhbar ht⟩
  rw [himg_eq] at hapriori
  obtain ⟨r₀, hr₀⟩ := R.coe_nonempty
  have hF₁_ne : F₁.Nonempty := ⟨taylorPoly f p qᵢ 0 + r₀,
    hapriori ⟨taylorPoly f p qᵢ 0, ⟨0, ⟨le_rfl, hhbar.le⟩, rfl⟩, r₀, hr₀, rfl⟩⟩
  obtain ⟨y₀, hy₀⟩ := hF₁_ne
  have h0_R : (0 : EuclideanSpace ℝ (Fin n)) ∈ (R : Set (EuclideanSpace ℝ (Fin n))) := by
    have hmem := hR_enc 0 ⟨le_rfl, hhbar.le⟩ y₀ hy₀
    simpa [zero_pow (Nat.succ_ne_zero p)] using hmem
  exact taylorApriori_closedConvexError hp hhbar hf R.convex_coe R.isClosed_coe R.isCompact_coe
    h0_R hR_enc hapriori

/-- **A Priori Step-Image Check (Section 4, exact set-valued criterion)**:
for `p ≥ 1`, `0 < hbar`, `f ∈ C^{p+1}`, and any nonempty compact convex set `F₁`, if
`T_{qᵢ, hbar}([0, hbar]) + [0, hbar]^{p+1} f^{[p+1]}(F₁) ⊆ F₁`, then
`imageSet f {qᵢ} hbar ⊆ F₁`. -/
theorem imageSet_subset_of_taylorApriori_exact {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {qᵢ : EuclideanSpace ℝ (Fin n)} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {hbar : ℝ}
    (hp : 1 ≤ p) (hhbar : 0 < hbar)
    (hf : ContDiff ℝ ((p + 1 : ℕ) : ℕ∞ω) f)
    (hF₁_ne : F₁.Nonempty) (hF₁_cpt : IsCompact F₁) (hF₁_conv : Convex ℝ F₁)
    (hapriori : ((taylorCurve f p qᵢ hbar '' Set.Icc 0 hbar) +
      {v : EuclideanSpace ℝ (Fin n) | ∃ s ∈ Set.Icc 0 hbar, ∃ y ∈ F₁,
        v = s ^ (p + 1) • normalizedTaylorCoeff f (p + 1) y}) ⊆ F₁) :
    imageSet f {qᵢ} hbar ⊆ F₁ := by
  let E := EuclideanSpace ℝ (Fin n)
  let S_err : Set E :=
    {v | ∃ s ∈ Set.Icc 0 hbar, ∃ y ∈ F₁, v = s ^ (p + 1) • normalizedTaylorCoeff f (p + 1) y}
  have hf_jet : ContDiff ℝ 1 (ODE.autonomousJet f (p + 1)) := by
    apply ODE.contDiff_autonomousJet hf
    rw [add_comm]
  have hnc : Continuous (normalizedTaylorCoeff f (p + 1)) := by
    change Continuous (fun y : E ↦ (((p + 1).factorial : ℝ))⁻¹ • ODE.autonomousJet f (p + 1) y)
    exact (continuous_const (y := (((p + 1).factorial : ℝ))⁻¹)).smul hf_jet.continuous
  have hS_cpt : IsCompact S_err := by
    have hS_eq : S_err =
        (fun sy : ℝ × E ↦ sy.1 ^ (p + 1) • normalizedTaylorCoeff f (p + 1) sy.2) ''
          (Set.Icc 0 hbar ×ˢ F₁) := by
      ext v
      simp only [S_err, Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_ofPred_eq]
      exact ⟨fun ⟨s, hs, y, hy, hv⟩ ↦ ⟨s, y, ⟨hs, hy⟩, hv.symm⟩,
        fun ⟨s, y, ⟨hs, hy⟩, hv⟩ ↦ ⟨s, hs, y, hy, hv.symm⟩⟩
    rw [hS_eq]
    refine (isCompact_Icc.prod hF₁_cpt).image ?_
    exact Continuous.smul ((continuous_pow (p + 1)).comp continuous_fst)
      (hnc.comp continuous_snd)
  let K_err : Set E := closedConvexHull ℝ S_err
  have hKc : Convex ℝ K_err := convex_closedConvexHull
  have hKcl : IsClosed K_err := isClosed_closedConvexHull
  have hK_cpt : IsCompact K_err := by
    obtain ⟨M_R, hS_ball⟩ := hS_cpt.isBounded.subset_closedBall (0 : E)
    have hK_ball : K_err ⊆ Metric.closedBall (0 : E) M_R := by
      dsimp only [K_err]
      rw [closedConvexHull_eq_closure_convexHull]
      exact (Metric.isClosed_closedBall).closure_subset_iff.mpr
        (convexHull_min hS_ball (convex_closedBall (0 : E) M_R))
    exact (isCompact_closedBall (0 : E) M_R).of_isClosed_subset hKcl hK_ball
  obtain ⟨y₀, hy₀⟩ := hF₁_ne
  have h0_K : (0 : E) ∈ K_err := by
    refine subset_closedConvexHull ?_
    exact ⟨0, ⟨le_rfl, hhbar.le⟩, y₀, hy₀, by simp [zero_pow (Nat.succ_ne_zero p)]⟩
  have hK_enc : ∀ s ∈ Set.Icc 0 hbar, ∀ y ∈ F₁,
      s ^ (p + 1) • normalizedTaylorCoeff f (p + 1) y ∈ K_err := fun s hs y hy ↦
    subset_closedConvexHull ⟨s, hs, y, hy, rfl⟩
  have hapriori' : (taylorPoly f p qᵢ '' Set.Icc 0 hbar) + K_err ⊆ F₁ := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, u, hu, rfl⟩
    let F₁_shift : Set E := (fun w : E ↦ taylorPoly f p qᵢ s + w) ⁻¹' F₁
    have hshift_cl : IsClosed F₁_shift :=
      hF₁_cpt.isClosed.preimage (continuous_const.add continuous_id)
    have hshift_conv : Convex ℝ F₁_shift := by
      intro a ha b hb x y hx hy hxy
      change taylorPoly f p qᵢ s + (x • a + y • b) ∈ F₁
      have hconv_eq : taylorPoly f p qᵢ s + (x • a + y • b) =
          x • (taylorPoly f p qᵢ s + a) + y • (taylorPoly f p qᵢ s + b) := by
        have hx1 : x • taylorPoly f p qᵢ s + y • taylorPoly f p qᵢ s = taylorPoly f p qᵢ s := by
          rw [← add_smul, hxy, one_smul]
        symm
        calc x • (taylorPoly f p qᵢ s + a) + y • (taylorPoly f p qᵢ s + b)
            = (x • taylorPoly f p qᵢ s + y • taylorPoly f p qᵢ s) + (x • a + y • b) := by
              rw [smul_add, smul_add]; abel
          _ = taylorPoly f p qᵢ s + (x • a + y • b) := by rw [hx1]
      rw [hconv_eq]
      exact hF₁_conv ha hb hx hy hxy
    have hS_shift : S_err ⊆ F₁_shift := by
      rintro w ⟨t, ht, y, hy, rfl⟩
      change taylorPoly f p qᵢ s + t ^ (p + 1) • normalizedTaylorCoeff f (p + 1) y ∈ F₁
      rw [← taylorCurve_eq_taylorPoly_of_mem_Icc f p qᵢ hhbar hs]
      exact hapriori ⟨taylorCurve f p qᵢ hbar s, ⟨s, hs, rfl⟩,
        t ^ (p + 1) • normalizedTaylorCoeff f (p + 1) y, ⟨t, ht, y, hy, rfl⟩, rfl⟩
    have hK_shift : K_err ⊆ F₁_shift := by
      dsimp only [K_err]
      rw [closedConvexHull_eq_closure_convexHull]
      exact hshift_cl.closure_subset_iff.mpr (convexHull_min hS_shift hshift_conv)
    exact hK_shift hu
  exact taylorApriori_closedConvexError hp hhbar hf hKc hKcl hK_cpt h0_K hK_enc hapriori'

end AprioriCheck

end

end Papers.arxiv_2604_19068
