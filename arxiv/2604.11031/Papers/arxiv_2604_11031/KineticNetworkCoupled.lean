module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.KineticNetworkCoupledSemigroup

import Papers.arxiv_2604_11031.MainWellPosednessISS

/-!
# Kinetic Transport Networks: Spectral Equivalence, Coupled Control, and $L^1$-Admissibility

This module establishes the spectral equivalence $s(\mathcal{A}) < \mu \iff r(P D_\mu) < 1$
and $\omega_0(\mathcal{T}) < 0 \iff r(\Lambda) < 1$, constructs the coupled Greiner boundary
control operator `networkBoundaryControlB` for $(\tilde{A}, G - P)$, proves its positivity into
`ExtrapolationSpace.nonnegCone`, and derives Weiss $L^1$-, zero-class $L^p$-, and
$L^p$-admissibility directly from the uniform $O(1/\lambda)$ Dirichlet bound without relying on
Appendix Lemma A.1, under standard Lean axioms for `Papers/arxiv_2604_11031`.

## Main declarations

* `Papers.arxiv_2604_11031.spectralBound_kineticCoupledOp_lt_iff`
* `Papers.arxiv_2604_11031.networkCoupledSemigroup_growthBound_lt_zero_iff_transmissionOp`
* `Papers.arxiv_2604_11031.networkCoupledTrace_surjective`
* `Papers.arxiv_2604_11031.networkBoundaryControlB`
* `Papers.arxiv_2604_11031.resolventEquiv_comp_networkBoundaryControlB`
* `Papers.arxiv_2604_11031.networkBoundaryControlB_mem_nonnegCone`
* `Papers.arxiv_2604_11031.embed_networkMaxOp_eq_add_networkBoundaryControlB`
* `Papers.arxiv_2604_11031.embed_networkMaxOp_eq_of_boundaryEq`
* `Papers.arxiv_2604_11031.isLpAdmissible_one_networkBoundaryControlB`
* `Papers.arxiv_2604_11031.isLpAdmissible_networkBoundaryControlB`
* `Papers.arxiv_2604_11031.isZeroClassLpAdmissible_networkBoundaryControlB`
* `Papers.arxiv_2604_11031.isLpAdmissible_networkBoundaryControlB_comp`
* `Papers.arxiv_2604_11031.isZeroClassLpAdmissible_networkBoundaryControlB_comp`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 (Proof of Theorem 5.1, eq. `(5.14)`).

## Formalization notes

* Rather than using the refuted cone resolvent lower bound
  `counterexample_appendix_resolvent_lower_bound` (`KineticNetworkAppendix.lean`), Weiss
  $L^1$-admissibility of `(networkCoupledSemigroup, networkBoundaryControlB)` is deduced from the
  uniform large-$\lambda$ resolvent estimate `norm_dirichletNetworkCLM_le_of_gt` via
  `isLpAdmissible_one_of_resolvent_mul_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap TauCeti.Semigroups
open scoped ENNReal NNReal Papers.arxiv_2604_11031

namespace Papers.arxiv_2604_11031

/-! ### 1. Spectral Equivalence $s(\mathcal{A}) < \mu \iff r(P D_\mu) < 1$ -/

private lemma pow_nonneg_of_nonneg_op {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] {T : X →L[ℝ] X} (hT : ∀ x : X, 0 ≤ x → 0 ≤ T x) :
    ∀ (k : ℕ) {x : X}, 0 ≤ x → 0 ≤ (T ^ k) x := fun k ↦ by
  induction k with
  | zero => intro x hx; simpa [ContinuousLinearMap.one_def] using hx
  | succ k ih =>
    intro x hx; rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hT _ (ih hx)

private lemma resolvent_eq_of_sub_eigen {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X →ₗ.[ℝ] X} {μ ν : ℝ} (hμ : μ ∈ A.resolventSet) {x_z x_u : X}
    {w : A.domain} (hw : (w : X) = x_z - x_u) (hAw : A w = μ • x_z - ν • x_u) :
    x_z = x_u + (ν - μ) • A.resolvent μ x_u := by
  have h1 : μ • (w : X) - A w = (ν - μ) • x_u := by
    rw [hw, hAw, smul_sub, sub_smul]; abel
  have h2 := LinearPMap.resolvent_smul_sub_apply hμ w
  rw [h1, map_smul, hw] at h2
  exact eq_add_of_sub_eq' h2.symm

private lemma sub_resolvent_linear_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : Y →ₗ[ℝ] X) (R : X →L[ℝ] X) (c : ℝ) (y t : Y) :
    (u y + c • R (u y)) - (u (y - t) + c • R (u (y - t))) = u t + c • R (u t) := by
  rw [u.map_sub, R.map_sub, smul_sub]
  abel

private lemma sum_pow_apply_eq_add_sum_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : Y →L[ℝ] Y) (m : ℕ) (y p : Y)
    (hp : p = ∑ k ∈ Finset.range m, T ((T ^ k) y)) :
    (∑ k ∈ Finset.range (m + 1), T ^ k) y = y + p := by
  rw [hp, sum_apply, Finset.sum_range_succ', pow_zero, one_apply_eq_self, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ', mul_apply_eq_comp]

private lemma succ_partialSum_norm_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y]
    (hsmul_nn : ∀ {c : ℝ} {x : X}, 0 ≤ c → 0 ≤ x → 0 ≤ c • x)
    {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (hsurj : Function.Surjective G)
    (hP_nn : ∀ w : tildeA.domain, 0 ≤ (w : X) → 0 ≤ P w)
    {AC : X →ₗ.[ℝ] X}
    (hAC_dom : ∀ w : tildeA.domain, G w - P w = 0 → (w : X) ∈ AC.domain)
    (hAC_apply : ∀ (w : tildeA.domain) (hw : (w : X) ∈ AC.domain),
      AC ⟨w.1, hw⟩ = tildeA w)
    {μ ν : ℝ} (hμ_lt_ν : μ < ν)
    (hμ_resA : μ ∈ (kerOp tildeA G).resolventSet) (hμ_resC : μ ∈ AC.resolventSet)
    (hRμ_nn : ∀ x : X, 0 ≤ x → 0 ≤ AC.resolvent μ x)
    (T_op : Y →L[ℝ] Y) (hT_nn : ∀ y : Y, 0 ≤ y → 0 ≤ T_op y)
    (hP_dir : ∀ v : Y, P (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_resA v) = T_op v)
    (u_ν : Y →ₗ[ℝ] tildeA.domain) (hu_ν_nn : ∀ v : Y, 0 ≤ v → 0 ≤ (u_ν v : X))
    (hu_ν_GP : ∀ v : Y, G (u_ν v) - P (u_ν v) = v)
    (hu_ν_tildeA : ∀ v : Y, tildeA (u_ν v) = ν • (u_ν v : X))
    (M0_dom : Y →ₗ[ℝ] tildeA.domain)
    (hM0_coe : ∀ y : Y, (M0_dom y : X) = (u_ν y : X) + (ν - μ) • AC.resolvent μ (u_ν y : X))
    {C_L : ℝ} (hC_L : ∀ y : Y, 0 ≤ y → ‖P (M0_dom y)‖ ≤ C_L * ‖y‖)
    (m : ℕ) {y : Y} (hy : 0 ≤ y) :
    ‖(∑ k ∈ Finset.range (m + 1), T_op ^ k) y‖ ≤ (1 + C_L) * ‖y‖ := by
  let z_m : tildeA.domain := ∑ k ∈ Finset.range m,
    dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_resA ((T_op ^ k) y)
  have hz_m_GP : G z_m - P z_m = y - (T_op ^ m) y := by
    have htele : ∀ k : ℕ, G (∑ j ∈ Finset.range k,
        dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_resA ((T_op ^ j) y)) -
        P (∑ j ∈ Finset.range k,
          dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_resA ((T_op ^ j) y)) =
        y - (T_op ^ k) y := fun k ↦ by
      induction k with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ k ih =>
        rw [Finset.sum_range_succ, G.map_add, P.map_add, gamma_dirichletLinearMapOfResolvent]
        have hP_term : P (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_resA ((T_op ^ k) y)) =
            (T_op ^ (k + 1)) y := by
          rw [pow_succ', mul_apply_eq_comp]
          exact hP_dir ((T_op ^ k) y)
        rw [hP_term,
          show (G (∑ j ∈ Finset.range k, _) + (T_op ^ k) y) -
              (P (∑ j ∈ Finset.range k, _) + (T_op ^ (k + 1)) y) =
            (G (∑ j ∈ Finset.range k, _) - P (∑ j ∈ Finset.range k, _)) +
              ((T_op ^ k) y - (T_op ^ (k + 1)) y) by abel,
          ih]
        abel
    exact htele m
  have hz_m_tildeA : tildeA z_m = μ • (z_m : X) := by
    dsimp [z_m]
    rw [show tildeA (∑ k ∈ Finset.range m, _) = ∑ k ∈ Finset.range m, tildeA _ from
      map_sum tildeA.toFun _ _, Submodule.coe_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      tildeA_dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_resA ((T_op ^ k) y)
  let diff_v : Y := y - (T_op ^ m) y
  let w_m : tildeA.domain := z_m - u_ν diff_v
  have hw_m_GP : G w_m - P w_m = 0 := by
    change G (z_m - u_ν diff_v) - P (z_m - u_ν diff_v) = 0
    rw [G.map_sub, P.map_sub,
      show (G z_m - G (u_ν diff_v)) - (P z_m - P (u_ν diff_v)) =
        (G z_m - P z_m) - (G (u_ν diff_v) - P (u_ν diff_v)) by abel,
      hz_m_GP, hu_ν_GP diff_v, sub_self]
  have hw_m_domC : (w_m : X) ∈ AC.domain := hAC_dom w_m hw_m_GP
  have hact : AC ⟨w_m.1, hw_m_domC⟩ = μ • (z_m : X) - ν • (u_ν diff_v : X) := by
    rw [hAC_apply w_m hw_m_domC]
    change tildeA (z_m - u_ν diff_v) = _
    rw [tildeA.map_sub, hz_m_tildeA, hu_ν_tildeA diff_v]
  have hz_eq : (z_m : X) = (u_ν diff_v : X) + (ν - μ) • AC.resolvent μ (u_ν diff_v : X) :=
    resolvent_eq_of_sub_eigen hμ_resC (w := ⟨w_m.1, hw_m_domC⟩) rfl hact
  have hM0_sub_z : 0 ≤ (M0_dom y : X) - (z_m : X) := by
    let uX : Y →ₗ[ℝ] X := tildeA.domain.subtype.comp u_ν
    have heq_sub : (M0_dom y : X) - (z_m : X) =
        uX ((T_op ^ m) y) + (ν - μ) • AC.resolvent μ (uX ((T_op ^ m) y)) := by
      rw [hM0_coe y, hz_eq]
      exact sub_resolvent_linear_eq uX (AC.resolvent μ) (ν - μ) y ((T_op ^ m) y)
    rw [heq_sub]
    have hTm_nn : 0 ≤ (T_op ^ m) y := pow_nonneg_of_nonneg_op hT_nn m hy
    exact add_nonneg (hu_ν_nn _ hTm_nn)
      (hsmul_nn (sub_nonneg.mpr hμ_lt_ν.le) (hRμ_nn _ (hu_ν_nn _ hTm_nn)))
  have hP_z_le : P z_m ≤ P (M0_dom y) := by
    rw [← sub_nonneg, show P (M0_dom y) - P z_m = P (M0_dom y - z_m) from (P.map_sub _ _).symm]
    exact hP_nn (M0_dom y - z_m) hM0_sub_z
  have hsum_eq : (∑ k ∈ Finset.range (m + 1), T_op ^ k) y = y + P z_m := by
    refine sum_pow_apply_eq_add_sum_map T_op m y (P z_m) ?_
    dsimp [z_m]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hP_dir ((T_op ^ k) y)
  have hsum_nn : 0 ≤ (∑ k ∈ Finset.range (m + 1), T_op ^ k) y := by
    rw [sum_apply]; exact Finset.sum_nonneg fun k _ ↦ pow_nonneg_of_nonneg_op hT_nn k hy
  have hsum_le : (∑ k ∈ Finset.range (m + 1), T_op ^ k) y ≤ y + P (M0_dom y) := by
    rw [hsum_eq]
    exact add_le_add le_rfl hP_z_le
  calc ‖(∑ k ∈ Finset.range (m + 1), T_op ^ k) y‖
      ≤ ‖y + P (M0_dom y)‖ := norm_le_norm_of_nonneg_of_le hsum_nn hsum_le
    _ ≤ ‖y‖ + ‖P (M0_dom y)‖ := norm_add_le _ _
    _ ≤ ‖y‖ + C_L * ‖y‖ := add_le_add le_rfl (hC_L y hy)
    _ = (1 + C_L) * ‖y‖ := by ring

private lemma norm_boundaryFeedbackCLM_sub_le {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    {μ₁ μ ν : ℝ} (hμ₁ν : μ₁ ≤ ν) :
    ‖boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM ν -
        boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ‖ ≤
      |μ - ν| *
        ‖prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ‖ *
        ‖dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
          hcoeff μ₁‖ := by
  let tildeA := networkMaxOp hl hr hcoeff
  let G := networkTraceG hl hr hcoeff
  let P := networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM
  let hsurj := networkTraceG_surjective hvmin hl hl_bdd hr hr_bdd hcoeff
  let A₀ := kerOp tildeA G
  let hμ_res := mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff μ
  let hν_res := mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff ν
  let D_op : ℝ → NetworkBoundarySpace J vmin vmax →L[ℝ] NetworkStateSpace J l r vmin vmax :=
    fun s ↦ dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
      hcoeff s
  let PD_op : ℝ → NetworkBoundarySpace J vmin vmax →L[ℝ] NetworkBoundarySpace J vmin vmax :=
    boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM
  let PRμ := prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ
  have hDν_norm : ‖D_op ν‖ ≤ ‖D_op μ₁‖ :=
    opNorm_mono_of_nonneg
      (fun _ hy ↦ dirichletNetworkCLM_nonneg hvmin (fun j ↦ (hl j).le) hl_bdd
        (fun j ↦ (hr j).le) hr_bdd hcoeff ν hy)
      fun _ hy ↦ dirichletNetworkCLM_antitone hvmin hl hl_bdd hr hr_bdd hcoeff hμ₁ν hy
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [sub_apply,
    ← networkCouplingP_dirichletNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM ν y,
    ← networkCouplingP_dirichletNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM μ y,
    ← P.map_sub]
  have hdir := dirichletLinearMapOfResolvent_sub tildeA G hsurj hμ_res hν_res y
  rw [dirichletNetworkCLM_eq_dirichletLinearMapOfResolvent hvmin hl hl_bdd hr hr_bdd hcoeff μ y,
    dirichletNetworkCLM_eq_dirichletLinearMapOfResolvent
      hvmin hl hl_bdd hr hr_bdd hcoeff ν y] at hdir
  have hdiff_dom :
      (⟨D_op ν y, dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff ν y⟩ :
          tildeA.domain) -
        ⟨D_op μ y, dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff μ y⟩ =
      (μ - ν) •
        ⟨A₀.resolvent μ (D_op ν y),
          ((mem_kerOp_domain_iff tildeA G).mp
            (LinearPMap.resolvent_mem_domain hμ_res (D_op ν y))).1⟩ := by
    refine Subtype.ext ?_
    change D_op ν y - D_op μ y = (μ - ν) • A₀.resolvent μ (D_op ν y)
    rw [show D_op ν y - D_op μ y = -(D_op μ y - D_op ν y) from (neg_sub _ _).symm,
      hdir, ← neg_smul, neg_sub]
  rw [hdiff_dom, P.map_smul, ← prNetworkCLM_apply hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
    hvar_bdd hM μ (D_op ν y), norm_smul, Real.norm_eq_abs]
  calc |μ - ν| * ‖PRμ (D_op ν y)‖
      ≤ |μ - ν| * (‖PRμ‖ * (‖D_op ν‖ * ‖y‖)) := by
        gcongr
        exact (PRμ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((D_op ν).le_opNorm y) (norm_nonneg _))
    _ ≤ |μ - ν| * (‖PRμ‖ * (‖D_op μ₁‖ * ‖y‖)) := by gcongr
    _ = |μ - ν| * ‖PRμ‖ * ‖D_op μ₁‖ * ‖y‖ := by ring

private lemma exists_lt_gelfandRadius_boundaryFeedbackCLM_lt_one {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) {μ : ℝ}
    (hr_lt : gelfandRadius
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ) < 1) :
    ∃ μ' : ℝ, μ' < μ ∧ gelfandRadius
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ') < 1 := by
  let PD_op : ℝ → NetworkBoundarySpace J vmin vmax →L[ℝ] NetworkBoundarySpace J vmin vmax :=
    boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM
  have hlt_pow : ∀ᶠ n : ℕ in atTop, ‖PD_op μ ^ n‖ ^ (n : ℝ)⁻¹ < 1 :=
    (tendsto_gelfandRadius (PD_op μ)).eventually_lt_const hr_lt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlt_pow.and (eventually_ge_atTop 1))
  obtain ⟨hN_lt, hN_ge⟩ := hN N le_rfl
  have hN_ne : N ≠ 0 := Nat.pos_iff_ne_zero.mp hN_ge
  have hnorm_lt : ‖PD_op μ ^ N‖ < 1 := by
    have hpow := Real.rpow_lt_rpow (by positivity) hN_lt (Nat.cast_pos.mpr hN_ge)
    rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_ne),
      Real.rpow_one, Real.one_rpow] at hpow
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((continuous_pow N).norm.continuousAt (x := PD_op μ)) (1 - ‖PD_op μ ^ N‖)
    (sub_pos.mpr hnorm_lt)
  let μ₁ : ℝ := μ - 1
  let D₁ := dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
    hcoeff μ₁
  let PRμ := prNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ
  let K : ℝ := ‖PRμ‖ * ‖D₁‖ + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let ε : ℝ := min (1 / 2) (δ / (2 * K))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  let μ' : ℝ := μ - ε
  have hμ₁_le_μ' : μ₁ ≤ μ' := by
    dsimp [μ₁, μ', ε]; linarith [min_le_left (1 / 2 : ℝ) (δ / (2 * K))]
  refine ⟨μ', by dsimp [μ']; linarith, ?_⟩
  have hdist_lt : dist (PD_op μ') (PD_op μ) < δ := by
    rw [dist_eq_norm]
    refine (norm_boundaryFeedbackCLM_sub_le hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM hμ₁_le_μ').trans_lt ?_
    rw [show |μ - μ'| = ε by dsimp [μ']; rw [sub_sub_cancel, abs_of_pos hε_pos]]
    calc ε * ‖PRμ‖ * ‖D₁‖
        ≤ ε * K := by dsimp [K]; nlinarith [hε_pos.le]
      _ ≤ (δ / (2 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK_pos.le
      _ = δ / 2 := by field_simp [hK_pos.ne']
      _ < δ := half_lt_self hδ_pos
  have hnorm_N : ‖PD_op μ' ^ N‖ < 1 := by
    have h := hδ hdist_lt
    rw [Real.dist_eq] at h
    linarith [le_abs_self (‖PD_op μ' ^ N‖ - ‖PD_op μ ^ N‖)]
  exact (gelfandRadius_le_norm_pow (PD_op μ') hN_ne).trans_lt
    (Real.rpow_lt_one (norm_nonneg _) hnorm_N (inv_pos.mpr (Nat.cast_pos.mpr hN_ge)))

private lemma gelfandRadius_boundaryFeedbackCLM_lt_one_of_spectralBound_lt {J : Type*}
    {l r : J → ℝ} {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j) {μ : ℝ}
    (hμ_C : spectralBound (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM) <
      (μ : EReal)) :
    gelfandRadius
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ) < 1 := by
  let X := NetworkStateSpace J l r vmin vmax
  let Y := NetworkBoundarySpace J vmin vmax
  let tildeA := networkMaxOp hl hr hcoeff
  let G := networkTraceG hl hr hcoeff
  let P := networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM
  let hsurj := networkTraceG_surjective hvmin hl hl_bdd hr hr_bdd hcoeff
  let AC := kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM
  let PD_op : ℝ → Y →L[ℝ] Y :=
    boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM
  let T_op : Y →L[ℝ] Y := PD_op μ
  have hT_nn : ∀ y : Y, 0 ≤ y → 0 ≤ T_op y := fun _ hy ↦
    boundaryFeedbackCLM_nonneg hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos μ hy
  obtain ⟨lam₁, _, _, _, hlam₁_spec⟩ :=
    exists_gelfandRadius_boundaryFeedbackCLM_lt_one hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hvar_bdd hM
  let ν : ℝ := max (μ + 1) lam₁
  have hμ_lt_ν : μ < ν := by dsimp [ν]; linarith [le_max_left (μ + 1) lam₁]
  have hν_lt : gelfandRadius (PD_op ν) < 1 := (hlam₁_spec ν (le_max_right _ _)).2.1
  have hμ_resA := mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff μ
  have hν_resA := mem_resolventSet_uncoupledNetworkOp hvmin hl hl_bdd hr hr_bdd hcoeff ν
  have hμ_resC := (kineticCoupledOp_isResolventPositive hvmin hv hl hl_inf hl_bdd hr hr_bdd
    hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos).mem_resolventSet_and_resolvent_nonneg hμ_C |>.1
  have hRμ_nn := (kineticCoupledOp_isResolventPositive hvmin hv hl hl_inf hl_bdd hr hr_bdd
    hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos).mem_resolventSet_and_resolvent_nonneg hμ_C |>.2
  let invν : Y →L[ℝ] Y := invOneSub (PD_op ν)
  have hinvν_nn : ∀ y : Y, 0 ≤ y → 0 ≤ invν y := fun _ hy ↦
    invOneSub_nonneg_of_gelfandRadius_lt_one (fun _ hv' ↦
      boundaryFeedbackCLM_nonneg hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos ν hv') hν_lt _ hy
  have hinvν_id : ∀ y : Y, invν y - PD_op ν (invν y) = y := fun y ↦
    congrArg (fun L : Y →L[ℝ] Y ↦ L y) (id_sub_comp_invOneSub hν_lt)
  let u_ν_dom : Y →ₗ[ℝ] tildeA.domain :=
    (dirichletLinearMapOfResolvent tildeA G hsurj ν hν_resA).comp invν.toLinearMap
  have hu_ν_nn : ∀ v : Y, 0 ≤ v → 0 ≤ (u_ν_dom v : X) := fun v hv' ↦ by
    change 0 ≤ (dirichletLinearMapOfResolvent tildeA G hsurj ν hν_resA (invν v) : X)
    rw [dirichletNetworkCLM_eq_dirichletLinearMapOfResolvent hvmin hl hl_bdd hr hr_bdd hcoeff]
    exact dirichletNetworkCLM_nonneg hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le)
      hr_bdd hcoeff ν (hinvν_nn v hv')
  have hu_ν_GP : ∀ v : Y, G (u_ν_dom v) - P (u_ν_dom v) = v := fun v ↦ by
    change G (dirichletLinearMapOfResolvent tildeA G hsurj ν hν_resA (invν v)) -
      P (dirichletLinearMapOfResolvent tildeA G hsurj ν hν_resA (invν v)) = v
    rw [gamma_dirichletLinearMapOfResolvent]
    have hP_eq : P (dirichletLinearMapOfResolvent tildeA G hsurj ν hν_resA (invν v)) =
        PD_op ν (invν v) := by
      have hsub : dirichletLinearMapOfResolvent tildeA G hsurj ν hν_resA (invν v) =
          ⟨dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
            hcoeff ν (invν v),
           dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff ν (invν v)⟩ :=
        Subtype.ext (dirichletNetworkCLM_eq_dirichletLinearMapOfResolvent hvmin hl hl_bdd hr hr_bdd
          hcoeff ν (invν v))
      rw [hsub]
      exact networkCouplingP_dirichletNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
        hvar_bdd hM ν (invν v)
    rw [hP_eq]
    exact hinvν_id v
  let RμC_dom : X →ₗ[ℝ] tildeA.domain :=
    { toFun := fun x ↦ ⟨AC.resolvent μ x,
        (mem_kineticCoupledOp_domain_iff hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM).mp
          (LinearPMap.resolvent_mem_domain hμ_resC x) |>.1⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext ((AC.resolvent μ).map_add x₁ x₂)
      map_smul' := fun c x ↦ Subtype.ext ((AC.resolvent μ).map_smul c x) }
  let M0_dom : Y →ₗ[ℝ] tildeA.domain :=
    u_ν_dom + (ν - μ) • (RμC_dom.comp (tildeA.domain.subtype.comp u_ν_dom))
  let L_pos : Y →ₗ[ℝ] Y := P.comp M0_dom
  obtain ⟨C_L, hC_L_nn, hC_L⟩ := LinearMap.exists_norm_apply_le_of_nonneg L_pos fun y hy ↦
    networkCouplingP_nonneg hvmin hv hl hr hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos
      (add_nonneg (hu_ν_nn y hy)
        (smul_nonneg (sub_nonneg.mpr hμ_lt_ν.le) (hRμ_nn _ (hu_ν_nn y hy))))
  refine gelfandRadius_lt_one_of_partialSums_bdd hT_nn ⟨1 + C_L, fun N ↦ ?_⟩
  refine opNorm_le_of_nonneg (∑ k ∈ Finset.range N, T_op ^ k)
    (fun y hy ↦ by
      rw [sum_apply]
      exact Finset.sum_nonneg fun k _ ↦ pow_nonneg_of_nonneg_op hT_nn k hy)
    (by linarith) fun y hy ↦ ?_
  cases N with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_apply, norm_zero]
      exact mul_nonneg (by linarith) (norm_nonneg y)
  | succ m =>
    exact succ_partialSum_norm_le (fun hc hx ↦ smul_nonneg hc hx) hsurj
      (fun w hw ↦ networkCouplingP_nonneg hvmin hv hl hr hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos hw)
      (fun w hw ↦ (mem_kineticCoupledOp_domain_iff hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd
        hM).mpr ⟨w.2, sub_eq_zero.mp hw⟩)
      (fun w hw ↦ by
        have hw_sub : (⟨w.1, ((mem_kineticCoupledOp_domain_iff hvmin hv hl hr hcoeff hβ_bdd hη
            hvar_bdd hM).mp hw).1⟩ : tildeA.domain) = w := Subtype.ext rfl
        rw [kineticCoupledOp_apply, hw_sub])
      hμ_lt_ν hμ_resA hμ_resC hRμ_nn T_op hT_nn
      (fun v ↦ by
        have hsub : dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_resA v =
            ⟨dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
              hcoeff μ v,
             dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff μ v⟩ :=
          Subtype.ext (dirichletNetworkCLM_eq_dirichletLinearMapOfResolvent hvmin hl hl_bdd hr
            hr_bdd hcoeff μ v)
        rw [hsub]
        exact networkCouplingP_dirichletNetworkCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
          hvar_bdd hM μ v)
      u_ν_dom hu_ν_nn hu_ν_GP
      (fun v ↦ tildeA_dirichletLinearMapOfResolvent tildeA G hsurj ν hν_resA (invν v))
      M0_dom (fun _ ↦ rfl) (fun y _ ↦ hC_L y) m hy

/-- **Coupled kinetic network spectral equivalence (El Gantouh 2024, Theorem 1)**:
for every $\mu \in \mathbb{R}$,
$$s(\mathcal{A}) < \mu \iff r(P D_\mu) < 1.$$ -/
theorem spectralBound_kineticCoupledOp_lt_iff {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j) (μ : ℝ) :
    spectralBound (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM) < (μ : EReal) ↔
      gelfandRadius
        (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ) < 1 := by
  refine ⟨fun hμ_C ↦ gelfandRadius_boundaryFeedbackCLM_lt_one_of_spectralBound_lt hvmin hv hl
    hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hμ_C, fun hr_lt ↦ ?_⟩
  obtain ⟨μ', hμ'_lt, hr'⟩ := exists_lt_gelfandRadius_boundaryFeedbackCLM_lt_one hvmin hv hl
    hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM hr_lt
  have hle_μ' :
      spectralBound (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM) ≤
        (μ' : EReal) := by
    rw [spectralBound_def, sSup_le_iff]
    rintro _ ⟨ν, hν_spec, rfl⟩
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hrν : gelfandRadius
        (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM ν) < 1 :=
      (gelfandRadius_mono_of_nonneg
        (fun _ hy ↦ boundaryFeedbackCLM_nonneg hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
          hη hη_pos hvar_bdd hM hM_pos ν hy)
        fun _ hy ↦ boundaryFeedbackCLM_antitone hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
          hvar_bdd hM hM_pos hη_pos hlt.le hy).trans_lt hr'
    exact (LinearPMap.mem_spectrum_iff _ ν).mp hν_spec
      (mem_resolventSet_kineticCoupledOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd
        hM hrν)
  exact lt_of_le_of_lt hle_μ' (EReal.coe_lt_coe_iff.mpr hμ'_lt)

/-- **Stability equivalence for `networkCoupledSemigroup`**:
$$\omega_0(\mathcal{T}) < 0 \iff r(\Lambda) < 1.$$ -/
theorem networkCoupledSemigroup_growthBound_lt_zero_iff_transmissionOp {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j) :
    (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos).growthBound < 0 ↔
      gelfandRadius
        (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM) < 1 := by
  have h1 : (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos).growthBound < 0 ↔
      spectralBound (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM) <
        ((0 : ℝ) : EReal) := by
    rw [← EReal.coe_zero,
      ← networkCoupledSemigroup_growthBound hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
        hη hη_pos hvar_bdd hM hM_pos]
  exact h1.trans <|
    (spectralBound_kineticCoupledOp_lt_iff hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
      hη hη_pos hvar_bdd hM hM_pos 0).trans
    (gelfandRadius_boundaryFeedbackCLM_zero_lt_one_iff hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
      hη hvar_bdd hM)

/-! ### 2. Coupled Greiner Boundary Control Operator and Positivity -/

/-- Surjectivity of the coupled trace $G - P : D(\tilde{A}) \to Y$. -/
theorem networkCoupledTrace_surjective {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) :
    Function.Surjective
      ⇑(networkTraceG hl hr hcoeff -
        networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM :
          (networkMaxOp hl hr hcoeff).domain →ₗ[ℝ] NetworkBoundarySpace J vmin vmax) := by
  obtain ⟨lam₁, _, _, _, hlam₁_spec⟩ :=
    exists_gelfandRadius_boundaryFeedbackCLM_lt_one hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hvar_bdd hM
  have hr_lt := (hlam₁_spec lam₁ le_rfl).2.1
  intro y
  let w : NetworkBoundarySpace J vmin vmax :=
    invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM
      lam₁) y
  let d : (networkMaxOp hl hr hcoeff).domain :=
    ⟨dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd hcoeff
      lam₁ w,
     dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff lam₁ w⟩
  refine ⟨d, ?_⟩
  change networkTraceG hl hr hcoeff d -
    networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM d = y
  rw [networkTraceG_dirichletNetworkCLM, networkCouplingP_dirichletNetworkCLM]
  exact congrArg (fun L : NetworkBoundarySpace J vmin vmax →L[ℝ] _ ↦ L y)
    (id_sub_comp_invOneSub hr_lt)

private def networkShift {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) : ℝ :=
  (exists_gelfandRadius_boundaryFeedbackCLM_lt_one hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
    hβ_bdd hη hvar_bdd hM).choose

private lemma gelfandRadius_boundaryFeedbackCLM_networkShift_lt_one {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) :
    gelfandRadius (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM
      (networkShift hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM)) < 1 :=
  ((exists_gelfandRadius_boundaryFeedbackCLM_lt_one hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
    hβ_bdd hη hvar_bdd hM).choose_spec.choose_spec.2.2 _ le_rfl).2.1

private lemma ncGenKerOp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    {hvmin : 0 < vmin} {hv : vmin ≤ vmax}
    {hl : ∀ j : J, 0 < l j} {hl_inf : 0 < lInf l} {hl_bdd : BddAbove (Set.range l)}
    {hr : ∀ j : J, 0 < r j} {hr_bdd : BddAbove (Set.range r)}
    {q β : J → ℝ × ℝ → ℝ} {hcoeff : KineticCoeffAssumptions l vmin vmax q β}
    {hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal)}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {hη : DelayMeasureAssumptions r vmin vmax η} {hη_pos : IsPositiveStieltjesFamily η r}
    {hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal)}
    {M : J → J → ℝ} {hM : HasColumnL1Bound M} {hM_pos : ∀ i j : J, 0 ≤ M i j} :
    (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos).generator =
      kerOp (networkMaxOp hl hr hcoeff)
        (networkTraceG hl hr hcoeff -
          networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM) :=
  (networkCoupledSemigroup_generator hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
    hη_pos hvar_bdd hM hM_pos).trans
    ((kineticCoupledOp_def _ _ _ _ _ _ _ _ _).trans (coupledOp_def _ _ _))

private lemma ncTraceSurj {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    {hvmin : 0 < vmin} {hv : vmin ≤ vmax}
    {hl : ∀ j : J, 0 < l j} (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    {hr : ∀ j : J, 0 < r j} (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} {hcoeff : KineticCoeffAssumptions l vmin vmax q β}
    {hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal)}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {hη : DelayMeasureAssumptions r vmin vmax η}
    {hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal)}
    {M : J → J → ℝ} {hM : HasColumnL1Bound M} :
    Function.Surjective
      ⇑(networkTraceG hl hr hcoeff -
        networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM :
          (networkMaxOp hl hr hcoeff).domain →ₗ[ℝ] NetworkBoundarySpace J vmin vmax) :=
  networkCoupledTrace_surjective hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
    hvar_bdd hM

private lemma coupledDirichletLinearMap_eq_comp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {μ : ℝ}
    (hr_lt : gelfandRadius
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ) < 1)
    (hμ : μ ∈ (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos).generator.resolventSet)
    (y : NetworkBoundarySpace J vmin vmax) :
    (dirichletLinearMap (networkMaxOp hl hr hcoeff)
        (networkTraceG hl hr hcoeff -
          networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM)
        ncGenKerOp (ncTraceSurj hl_inf hl_bdd hr_bdd) μ hμ y :
        NetworkStateSpace J l r vmin vmax) =
      ((dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd hcoeff
        μ).comp
        (invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
          hvar_bdd hM μ))) y := by
  let w : NetworkBoundarySpace J vmin vmax :=
    invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ) y
  let d : (networkMaxOp hl hr hcoeff).domain :=
    ⟨dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd hcoeff μ w,
     dirichletNetworkCLM_mem_domain hvmin hl hl_bdd hr hr_bdd hcoeff μ w⟩
  have heq := eq_dirichletLinearMap_of_tildeA_eq_of_gamma_eq (networkMaxOp hl hr hcoeff)
    (networkTraceG hl hr hcoeff - networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM)
    ncGenKerOp (ncTraceSurj hl_inf hl_bdd hr_bdd) hμ (z := d) (y := y)
    (networkMaxOp_dirichletNetworkCLM hvmin hl hl_bdd hr hr_bdd hcoeff μ w)
    (by
      change networkTraceG hl hr hcoeff d -
        networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM d = y
      rw [networkTraceG_dirichletNetworkCLM, networkCouplingP_dirichletNetworkCLM]
      exact congrArg (fun L : NetworkBoundarySpace J vmin vmax →L[ℝ] _ ↦ L y)
        (id_sub_comp_invOneSub hr_lt))
  exact (congrArg Subtype.val heq).symm

private lemma ncContShift {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    {hvmin : 0 < vmin} {hv : vmin ≤ vmax}
    {hl : ∀ j : J, 0 < l j} {hl_inf : 0 < lInf l} {hl_bdd : BddAbove (Set.range l)}
    {hr : ∀ j : J, 0 < r j} {hr_bdd : BddAbove (Set.range r)}
    {q β : J → ℝ × ℝ → ℝ} {hcoeff : KineticCoeffAssumptions l vmin vmax q β}
    {hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal)}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {hη : DelayMeasureAssumptions r vmin vmax η} {hη_pos : IsPositiveStieltjesFamily η r}
    {hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal)}
    {M : J → J → ℝ} {hM : HasColumnL1Bound M} {hM_pos : ∀ i j : J, 0 ≤ M i j} :
    let lam₁ := networkShift hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM
    let hr_lt := gelfandRadius_boundaryFeedbackCLM_networkShift_lt_one hvmin hv hl hl_inf hl_bdd
      hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM
    let hμ := (networkCoupledSemigroup_generator hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
      hη hη_pos hvar_bdd hM hM_pos).symm ▸
      mem_resolventSet_kineticCoupledOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd
        hM hr_lt
    Continuous fun y : NetworkBoundarySpace J vmin vmax ↦
      (dirichletLinearMap (networkMaxOp hl hr hcoeff)
        (networkTraceG hl hr hcoeff -
          networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM)
        ncGenKerOp (ncTraceSurj hl_inf hl_bdd hr_bdd) lam₁ hμ y :
        NetworkStateSpace J l r vmin vmax) := by
  intro lam₁ hr_lt hμ
  have heq : (fun y : NetworkBoundarySpace J vmin vmax ↦
      (dirichletLinearMap (networkMaxOp hl hr hcoeff)
        (networkTraceG hl hr hcoeff -
          networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM)
        ncGenKerOp (ncTraceSurj hl_inf hl_bdd hr_bdd) lam₁ hμ y :
        NetworkStateSpace J l r vmin vmax)) =
      ((dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd hcoeff
        lam₁).comp
        (invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
          hvar_bdd hM lam₁))) :=
    funext fun y ↦ coupledDirichletLinearMap_eq_comp hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hη_pos hvar_bdd hM hM_pos hr_lt hμ y
  rw [heq]
  exact ContinuousLinearMap.continuous _

/-- Coupled Greiner boundary control operator $B_{\mathcal{A}} : Y \toL[\mathbb{R}]
X_{-1, \mathcal{A}}$ for $(\tilde{A}, G - P)$ on `NetworkStateSpace`. -/
def networkBoundaryControlB {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j) :
    NetworkBoundarySpace J vmin vmax →L[ℝ]
      ExtrapolationSpace (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
        hβ_bdd hη hη_pos hvar_bdd hM hM_pos) :=
  let hr_lt := gelfandRadius_boundaryFeedbackCLM_networkShift_lt_one hvmin hv hl hl_inf hl_bdd hr
    hr_bdd hcoeff hβ_bdd hη hvar_bdd hM
  let hμ := (networkCoupledSemigroup_generator hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
    hη_pos hvar_bdd hM hM_pos).symm ▸
    mem_resolventSet_kineticCoupledOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM
      hr_lt
  boundaryControlOp (networkMaxOp hl hr hcoeff)
    (networkTraceG hl hr hcoeff - networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM)
    ncGenKerOp (ncTraceSurj hl_inf hl_bdd hr_bdd) hμ ncContShift

/-- Explicit resolvent factorization
$R(\mu, \mathcal{A}_{-1}) B_{\mathcal{A}} = D_\mu (I - P D_\mu)^{-1}$ whenever $r(P D_\mu) < 1$. -/
theorem resolventEquiv_comp_networkBoundaryControlB {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {μ : ℝ}
    (hr_lt : gelfandRadius
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ) < 1)
    (hμ : μ ∈ (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos).generator.resolventSet) :
    (ExtrapolationSpace.resolventEquiv
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        μ hμ).toContinuousLinearMap.comp
      (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos) =
      (dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd hcoeff
        μ).comp
        (invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
          hvar_bdd hM μ)) := by
  ext y
  dsimp only [networkBoundaryControlB, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  have hgre := congrArg (fun L : NetworkBoundarySpace J vmin vmax →L[ℝ] _ ↦ L y)
    (resolventEquiv_comp_boundaryControlOp _ _ ncGenKerOp (ncTraceSurj hl_inf hl_bdd hr_bdd) _
      ncContShift μ hμ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    dirichletCLM_apply] at hgre
  rw [hgre]
  exact coupledDirichletLinearMap_eq_comp hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
    hη_pos hvar_bdd hM hM_pos hr_lt hμ y

/-- Positivity of `R(μ, A_{-1}) B_A y` for `0 ≤ y` whenever `r(P D_μ) < 1`. -/
theorem resolventEquiv_networkBoundaryControlB_nonneg {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {μ : ℝ}
    (hr_lt : gelfandRadius
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM μ) < 1)
    (hμ : μ ∈ (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos).generator.resolventSet)
    {y : NetworkBoundarySpace J vmin vmax} (hy : 0 ≤ y) :
    0 ≤ ExtrapolationSpace.resolventEquiv
      (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos)
      μ hμ (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos y) := by
  have hres := DFunLike.congr_fun
    (resolventEquiv_comp_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hη_pos hvar_bdd hM hM_pos hr_lt hμ) y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hres
  rw [hres]
  exact dirichletNetworkCLM_nonneg hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
    hcoeff μ (invOneSub_nonneg_of_gelfandRadius_lt_one (fun _ hv' ↦
      boundaryFeedbackCLM_nonneg hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos μ hv') hr_lt _ hy)

/-- Positivity of `networkBoundaryControlB` into `ExtrapolationSpace.nonnegCone`. -/
theorem networkBoundaryControlB_mem_nonnegCone {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {y : NetworkBoundarySpace J vmin vmax} (hy : 0 ≤ y) :
    networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos y ∈
      ExtrapolationSpace.nonnegCone
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos) := by
  let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos
  rw [ExtrapolationSpace.mem_nonnegCone_iff_forall_resolventEquiv_nonneg T isClosed_Ici
    (networkCoupledSemigroup_isPositive hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar_bdd hM hM_pos)
    T.canonicalGrowthBound]
  intro μ hμ
  have hω : spectralBound (kineticCoupledOp hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM) <
      (μ : EReal) := by
    have h1 : (T.growthBound : EReal) ≤ (T.canonicalGrowthOmega : EReal) :=
      StronglyContinuousSemigroup.growthBound_le_of_hasGrowthBound T.canonicalGrowthBound
    rw [networkCoupledSemigroup_growthBound] at h1
    exact lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr hμ)
  have hr_lt := (spectralBound_kineticCoupledOp_lt_iff hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
    hβ_bdd hη hη_pos hvar_bdd hM hM_pos μ).mp hω
  exact resolventEquiv_networkBoundaryControlB_nonneg hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
    hβ_bdd hη hη_pos hvar_bdd hM hM_pos hr_lt
    (T.mem_resolventSet_generator T.canonicalGrowthBound hμ) hy

/-- Coupled representation formula on $D(\tilde{A})$:
$\mathrm{embed}(\tilde{A} z) = \mathcal{A}_{-1} z + B_{\mathcal{A}} (G z - P z)$. -/
theorem embed_networkMaxOp_eq_add_networkBoundaryControlB {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (ζ : (networkMaxOp hl hr hcoeff).domain) :
    ExtrapolationSpace.embed
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkMaxOp hl hr hcoeff ζ) =
      extrapolatedGeneratorCLM
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (ζ : NetworkStateSpace J l r vmin vmax) +
      networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos
        (networkTraceG hl hr hcoeff ζ -
          networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM ζ) :=
  embed_tildeA_eq_add_boundaryControlOp
    (networkMaxOp hl hr hcoeff)
    (networkTraceG hl hr hcoeff - networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM)
    ncGenKerOp (ncTraceSurj hl_inf hl_bdd hr_bdd) _ ncContShift ζ

/-- Boundary-control reformulation: if $z \in D(\tilde{A})$ satisfies $G z = P z + K u$, then
$\mathrm{embed}(\tilde{A} z) = \mathcal{A}_{-1} z + (B_{\mathcal{A}} \circ K) u$. -/
theorem embed_networkMaxOp_eq_of_boundaryEq {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {ζ : (networkMaxOp hl hr hcoeff).domain} {u : JunctionSpace J vmin vmax}
    (hbc : networkTraceG hl hr hcoeff ζ =
      networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM ζ +
        networkInputK vmin vmax M hM u) :
    ExtrapolationSpace.embed
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkMaxOp hl hr hcoeff ζ) =
      extrapolatedGeneratorCLM
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (ζ : NetworkStateSpace J l r vmin vmax) +
      ((networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos).comp (networkInputK vmin vmax M hM)) u := by
  rw [embed_networkMaxOp_eq_add_networkBoundaryControlB (hcoeff := hcoeff), hbc,
    add_sub_cancel_left, ContinuousLinearMap.comp_apply]

/-! ### 3. Weiss $L^1$-, Zero-Class $L^p$-, and $L^p$-Admissibility for Coupled Network Controls -/

/-- Explicit large-$\lambda$ $O(1/\lambda)$ resolvent bound on
`R(lam, A_{-1}) ∘ networkBoundaryControlB`. -/
theorem norm_resolventEquiv_comp_networkBoundaryControlB_le {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j) :
    ∃ (lam₀ K_B : ℝ), 0 ≤ K_B ∧ ∀ lam : ℝ, lam₀ ≤ lam → 0 < lam →
      ∃ hlam : lam ∈ (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
        hη hη_pos hvar_bdd hM hM_pos).generator.resolventSet,
        ‖(ExtrapolationSpace.resolventEquiv
            (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
              hvar_bdd hM hM_pos)
            lam hlam).toContinuousLinearMap.comp
          (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar_bdd hM hM_pos)‖ ≤ K_B / lam := by
  let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos
  let B := networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos
  obtain ⟨lam₁, C_inv, _, hC_inv_nn, hlam₁_spec⟩ :=
    exists_gelfandRadius_boundaryFeedbackCLM_lt_one hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hvar_bdd hM
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let γbar : ℝ := max |γ₁| |γ₂|
  have hγbar_nn : 0 ≤ γbar := le_max_of_le_left (abs_nonneg γ₁)
  let lam₀ : ℝ := max lam₁ (max (2 * γbar + 1) 1)
  let K_B : ℝ := max (2 * vmax) 1 * C_inv
  have hvmax_nn : 0 ≤ vmax := hvmin.le.trans hv
  refine ⟨lam₀, K_B, by dsimp [K_B]; positivity, fun lam hlam_ge hlam_pos ↦ ?_⟩
  have hlam_ge_lam₁ : lam₁ ≤ lam := (le_max_left _ _).trans hlam_ge
  have h2g : 2 * γbar < lam := by
    have h1 : 2 * γbar + 1 ≤ lam :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlam_ge
    linarith
  have hlam_gt : max 0 γbar < lam := max_lt hlam_pos (by linarith)
  obtain ⟨_, hr_lt, hinv_le⟩ := hlam₁_spec lam hlam_ge_lam₁
  have hlam_res : lam ∈ T.generator.resolventSet := by
    rw [networkCoupledSemigroup_generator]
    exact mem_resolventSet_kineticCoupledOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM hr_lt
  refine ⟨hlam_res, ?_⟩
  rw [resolventEquiv_comp_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
    hη hη_pos hvar_bdd hM hM_pos hr_lt hlam_res]
  have hD_le : ‖dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
      hcoeff lam‖ ≤ max (2 * vmax) 1 / lam := by
    refine (norm_dirichletNetworkCLM_le_of_gt hvmin hv hl hl_bdd hr hr_bdd hcoeff hlam_gt).trans ?_
    refine max_le ?_ (div_le_div_of_nonneg_right (le_max_right _ _) hlam_pos.le)
    calc vmax / (lam - γbar)
        ≤ (2 * vmax) / lam := by
          have hsub_pos : 0 < lam - γbar := by linarith
          rw [div_le_div_iff₀ hsub_pos hlam_pos]
          nlinarith
      _ ≤ max (2 * vmax) 1 / lam :=
          div_le_div_of_nonneg_right (le_max_left _ _) hlam_pos.le
  calc ‖(dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
          hcoeff lam).comp
          (invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
            hvar_bdd hM lam))‖
      ≤ ‖dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
            hcoeff lam‖ *
          ‖invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
            hvar_bdd hM lam)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (max (2 * vmax) 1 / lam) * C_inv := mul_le_mul hD_le hinv_le (norm_nonneg _) (by positivity)
    _ = K_B / lam := by dsimp [K_B]; ring

/-- Weiss $L^1$-admissibility of `(networkCoupledSemigroup, networkBoundaryControlB)` without any
cone resolvent lower bound. -/
theorem isLpAdmissible_one_networkBoundaryControlB {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j) :
    IsLpAdmissible
      (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos)
      (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos)
      1 := by
  obtain ⟨_, _, hKB, hres⟩ := norm_resolventEquiv_comp_networkBoundaryControlB_le hvmin hv hl
    hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos
  exact isLpAdmissible_one_of_resolvent_mul_le _ _ hKB hres

/-- Weiss $L^p$-admissibility of `(networkCoupledSemigroup, networkBoundaryControlB)` for all
$1 \le p \le \infty$. -/
theorem isLpAdmissible_networkBoundaryControlB {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsLpAdmissible
      (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos)
      (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos)
      p := by
  have hadm₁ := isLpAdmissible_one_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd
    hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
  · exact hadm₁
  · exact (hadm₁.isZeroClassLpAdmissible_of_lt hp1).isLpAdmissible

/-- Zero-class $L^p$-admissibility of `(networkCoupledSemigroup, networkBoundaryControlB)` for
every $1 < p \le \infty$. -/
theorem isZeroClassLpAdmissible_networkBoundaryControlB {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsZeroClassLpAdmissible
      (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos)
      (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos)
      p :=
  (isLpAdmissible_one_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
    hη hη_pos hvar_bdd hM hM_pos).isZeroClassLpAdmissible_of_lt hp

/-- Weiss $L^p$-admissibility of `(networkCoupledSemigroup, networkBoundaryControlB.comp
(networkInputK ...))` for all $1 \le p \le \infty$. -/
theorem isLpAdmissible_networkBoundaryControlB_comp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsLpAdmissible
      (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos)
      ((networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos).comp (networkInputK vmin vmax M hM))
      p :=
  isLpAdmissible_comp_right
    (isLpAdmissible_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar_bdd hM hM_pos p)
    (networkInputK vmin vmax M hM)

/-- Zero-class $L^p$-admissibility of `(networkCoupledSemigroup, networkBoundaryControlB.comp
(networkInputK ...))` for every $1 < p \le \infty$. -/
theorem isZeroClassLpAdmissible_networkBoundaryControlB_comp {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    IsZeroClassLpAdmissible
      (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos)
      ((networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos).comp (networkInputK vmin vmax M hM))
      p :=
  (isLpAdmissible_networkBoundaryControlB_comp hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
    hη_pos hvar_bdd hM hM_pos 1).isZeroClassLpAdmissible_of_lt hp

end Papers.arxiv_2604_11031

end
