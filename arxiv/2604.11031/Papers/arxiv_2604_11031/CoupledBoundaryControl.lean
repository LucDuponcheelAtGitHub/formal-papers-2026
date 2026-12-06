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

public import Papers.arxiv_2604_11031.ExtrapolatedCouplingSpaces

/-!
# Identification Operators $J^A, J^{\mathcal{A}}$ and Coupled Boundary Control Operator

Formalization of the second half of Section 4 of `arXiv:2604.11031v1` (eqs. `(4.3a)`–`(4.16)`,
Lemmas 4.2–4.5): the Yosida identification operators $J^A$ and $J^{\mathcal{A}}$
between $X_{-1, A}$ and $X_{-1, \mathcal{A}}$, their boundedness on $Z_{-1}$ (Lemmas 4.2–4.3) and
isomorphism on both $Z_{-1}$ (`jaZEquiv`) and $W_{-1}$ (`jaWEquiv`, Lemma 4.4), the
counterexample refuting the literal inclusion $\mathrm{ran}\, B \subseteq W_{-1, A}$ in `(4.16)`,
and the repaired coupled boundary control operator $B_{\mathcal{A}} := J^A B \in \mathcal{L}(Y,
X_{-1, \mathcal{A}})$ factoring through $Z_{-1, \mathcal{A}}$ and coinciding with the canonical
Greiner boundary control operator for $(\tilde{A}, G - P)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11031.opJA`, `Papers.arxiv_2604_11031.resolventEquiv_opJA`,
  `Papers.arxiv_2604_11031.jaZCLM`
* `Papers.arxiv_2604_11031.tendsto_P_mul_coupledResolvent`,
  `Papers.arxiv_2604_11031.opJCoupled`, `Papers.arxiv_2604_11031.resolventEquiv_opJCoupled`,
  `Papers.arxiv_2604_11031.jCoupledZCLM`
* `Papers.arxiv_2604_11031.jaZEquiv`, `Papers.arxiv_2604_11031.W1Closure`,
  `Papers.arxiv_2604_11031.WExtrapolatedUncoupled`,
  `Papers.arxiv_2604_11031.WExtrapolatedCoupled`, `Papers.arxiv_2604_11031.jaWEquiv`
* `Papers.arxiv_2604_11031.not_range_boundaryControlOp_subset_WExtrapolatedUncoupled`
* `Papers.arxiv_2604_11031.boundaryControlToZCLM`,
  `Papers.arxiv_2604_11031.BoundaryCouplingAssumptions.coupledBoundaryControlOp`,
  `Papers.arxiv_2604_11031.coupledBoundaryControlOp_eq_greiner`,
  `Papers.arxiv_2604_11031.resolventEquiv_comp_coupledBoundaryControlOp`,
  `Papers.arxiv_2604_11031.embed_tildeA_eq_add_coupledBoundaryControlOp`

## Source correspondence

* `Yassine_ISS.tex`, Section 4 (eqs. `(4.3a)`–`(4.16)`, Lemmas 4.2–4.5).

## Formalization notes

* In `arXiv:2604.11031v1` (`(4.15)`–`(4.16)`), $W_1$ is defined as the closure of $D(A) = \ker G$
  in $Z$. Because $G : Z \to Y$ is continuous, $\ker G$ is closed in $Z$, so $W_1 = D(A)$ and
  $W_{-1, A} = \mathrm{ran}(\mathrm{embed}_A)$. Thus $\mathrm{ran}\, B \not\subseteq W_{-1, A}$
  whenever $Y$ is nontrivial (`not_range_boundaryControlOp_subset_WExtrapolatedUncoupled`). The
  repaired statement holds globally on $Z_{-1, A} \cong Z_{-1, \mathcal{A}}$ (`jaZEquiv`), giving
  $J^A B \in \mathcal{L}(Y, Z_{-1, \mathcal{A}})$ equal to `boundaryControlOp` for
  $(\tilde{A}, G - P)$.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory TauCeti.Semigroups
open scoped NNReal ENNReal

namespace Papers.arxiv_2604_11031

section CoupledBoundaryControl

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}

/-! ### 1. Operators $J^A$ and $J^{\mathcal{A}}$, Lemmas 4.2 & 4.3 -/

/-- Approximant $\lambda \mapsto \mathrm{embed}_{\mathcal{A}}(\lambda R(\lambda, A_{-1}) z)$
defining $J^A$ as $\lambda \to +\infty$. -/
abbrev opJAApprox (hca : BoundaryCouplingAssumptions tildeA G P) :=
  extrapLimitApprox hca.uncoupledSemigroup hca.coupledSemigroup (spectralBound (kerOp tildeA G))
    (fun h ↦ hca.mem_resolventSet_uncoupled h)

/-- **Identification operator $J^A : D(J^A) \subset X_{-1, A} \to X_{-1, \mathcal{A}}$
(eqs. `(4.3a)`–`(4.3b)`)**:
$J^A z := \lim_{\lambda \to +\infty} \mathrm{embed}_{\mathcal{A}}(\lambda R(\lambda, A_{-1}) z)$
in $X_{-1, \mathcal{A}}$. -/
def opJA (hca : BoundaryCouplingAssumptions tildeA G P) :
    ExtrapolationSpace hca.uncoupledSemigroup →ₗ.[ℝ] ExtrapolationSpace hca.coupledSemigroup :=
  extrapLimitOp hca.uncoupledSemigroup hca.coupledSemigroup (spectralBound (kerOp tildeA G))
    (fun h ↦ hca.mem_resolventSet_uncoupled h)

theorem opJA_tendsto (hca : BoundaryCouplingAssumptions tildeA G P) (z : (opJA hca).domain) :
    Tendsto (opJAApprox hca z.1) atTop (𝓝 (opJA hca z)) :=
  (extrapLimitOp_tendsto z : Tendsto (opJAApprox hca z.1) atTop (𝓝 (opJA hca z)))

theorem opJA_eq_of_tendsto (hca : BoundaryCouplingAssumptions tildeA G P)
    {z : ExtrapolationSpace hca.uncoupledSemigroup} {w : ExtrapolationSpace hca.coupledSemigroup}
    (hw : Tendsto (opJAApprox hca z) atTop (𝓝 w)) :
    ∃ hz : z ∈ (opJA hca).domain, opJA hca ⟨z, hz⟩ = w :=
  (extrapLimitOp_eq_of_tendsto hw : ∃ hz : z ∈ (opJA hca).domain, opJA hca ⟨z, hz⟩ = w)

/-- Identity `(4.4)`: $J^A(\mathrm{embed}_A x) = \mathrm{embed}_{\mathcal{A}} x$
for every $x \in X$. -/
theorem opJA_embed (hca : BoundaryCouplingAssumptions tildeA G P) (x : X) :
    ∃ hx : ExtrapolationSpace.embed hca.uncoupledSemigroup x ∈ (opJA hca).domain,
      opJA hca ⟨ExtrapolationSpace.embed hca.uncoupledSemigroup x, hx⟩ =
        ExtrapolationSpace.embed hca.coupledSemigroup x :=
  extrapLimitOp_embed (by
    filter_upwards [eventually_gt_atTop hca.lambda0] with lam hlam
    exact lt_trans hca.spectralBound_lt_lambda0 (EReal.coe_lt_coe_iff.mpr hlam)) x

/-- **Lemma 4.2 — explicit resolvent formula `(4.10)`**: every $z \in Z_{-1, A}$ lies in
$D(J^A)$, and for every
$s > s(\mathcal{A})$,
$R(s, \mathcal{A}_{-1})(J^A z) = R(s, A_{-1}) z + D_s (I - P D_s)^{-1} P R(s, A_{-1}) z$. -/
theorem resolventEquiv_opJA (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : ZExtrapolatedUncoupled hca) {s : ℝ}
    (hs : spectralBound (coupledOp tildeA G P) < (s : EReal)) :
    ∃ hz : z.val ∈ (opJA hca).domain,
      ExtrapolationSpace.resolventEquiv hca.coupledSemigroup s
          (hca.mem_resolventSet_coupled hs) (opJA hca ⟨z.val, hz⟩) =
        ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup s
          (hca.mem_resolventSet_uncoupled ((hca.spectralBound_coupledOp_lt_iff s).mp hs).1) z.val +
        hca.dirichletCLM s ((hca.spectralBound_coupledOp_lt_iff s).mp hs).1
          (invOneSub (hca.pdCLM s ((hca.spectralBound_coupledOp_lt_iff s).mp hs).1)
            (P ⟨ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup s
                (hca.mem_resolventSet_uncoupled ((hca.spectralBound_coupledOp_lt_iff s).mp hs).1)
                z.val,
              (mem_ZExtrapolatedUncoupled_iff hca
                ((hca.spectralBound_coupledOp_lt_iff s).mp hs).1 z.val).mp z.mem_domain⟩)) := by
  obtain ⟨hs_A, hr_s⟩ := (hca.spectralBound_coupledOp_lt_iff s).mp hs
  have hs_C := hca.mem_resolventSet_coupled hs
  have hs_U := hca.mem_resolventSet_uncoupled hs_A
  let x : tildeA.domain :=
    ⟨ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup s hs_U z.val,
      (mem_ZExtrapolatedUncoupled_iff hca hs_A z.val).mp z.mem_domain⟩
  let rhs : X := (x : X) + hca.dirichletCLM s hs_A (invOneSub (hca.pdCLM s hs_A) (P x))
  let e_s := ExtrapolationSpace.resolventEquiv hca.coupledSemigroup s hs_C
  have htend_X : Tendsto (fun lam : ℝ ↦ e_s (opJAApprox hca z.val lam)) atTop (𝓝 rhs) := by
    let L_s : Y →L[ℝ] X := (hca.dirichletCLM s hs_A).comp (invOneSub (hca.pdCLM s hs_A))
    refine ((tendsto_smul_resolvent_atTop_base hca.uncoupledSemigroup (x : X)).add
      ((L_s.continuous.tendsto (P x)).comp (hca.tendsto_P_mul_resolvent x))).congr' ?_
    filter_upwards [eventually_gt_atTop hca.lambda0] with lam hlam
    have hlam_A := lt_trans hca.spectralBound_lt_lambda0 (EReal.coe_lt_coe_iff.mpr hlam)
    have hlam_U := hca.mem_resolventSet_uncoupled hlam_A
    classical dsimp [opJAApprox, L_s, Function.comp_def]
    rw [extrapLimitApprox_of_lt _ _ _ _ _ hlam_A, dite_eq_left hlam_A,
      ExtrapolationSpace.resolventEquiv_embed,
      hca.coupledSemigroup_generator, hca.resolvent_coupledOp hs_A hr_s, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hcomm : (kerOp tildeA G).resolvent s
          (ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup lam hlam_U z.val) =
        (kerOp tildeA G).resolvent lam (x : X) := by
      have hc := resolvent_comm_resolventEquiv hca.uncoupledSemigroup hs_U hlam_U z.val
      rwa [hca.uncoupledSemigroup_generator] at hc
    simp only [map_smul]
    rw [hcomm, hca.uncoupledSemigroup_generator]; congr 2
    change hca.dirichletCLM s hs_A (invOneSub (hca.pdCLM s hs_A) (hca.prCLM lam hlam_A (x : X))) =
      hca.dirichletCLM s hs_A (invOneSub (hca.pdCLM s hs_A) (hca.prCLM s hs_A _))
    congr 2
    rw [BoundaryCouplingAssumptions.prCLM_apply, BoundaryCouplingAssumptions.prCLM_apply]
    congr 1; exact Subtype.ext hcomm.symm
  obtain ⟨hz, hval⟩ := opJA_eq_of_tendsto hca <|
    ((e_s.symm.continuous.tendsto rhs).comp htend_X).congr fun _ ↦ e_s.symm_apply_apply _
  exact ⟨hz, by rw [hval]; exact e_s.apply_symm_apply rhs⟩

/-- **Lemma 4.2 (eq. `(4.9)`)**:
bounded linear operator $J^A \in \mathcal{L}(Z_{-1, A}, Z_{-1, \mathcal{A}})$ induced by `opJA`. -/
def jaZCLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    ZExtrapolatedUncoupled hca →L[ℝ] ZExtrapolatedCoupled hca :=
  let s := coupledShift hca
  let hs_A := spectralBound_kerOp_lt_coupledShift hca
  let corrZ : GreinerDomain hca →L[ℝ] GreinerDomain hca :=
    ContinuousLinearMap.id ℝ (GreinerDomain hca) +
      (dirichletToGreinerCLM hca s hs_A).comp
        ((invOneSub (hca.pdCLM s hs_A)).comp (greinerCouplingPCLM hca))
  ((ZExtrapolated.resolventToGreinerLi hca hca.coupledSemigroup s
    (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca))).symm
    |>.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (corrZ.comp ((ZExtrapolated.resolventToGreinerLi hca hca.uncoupledSemigroup s
        (hca.mem_resolventSet_uncoupled hs_A)).toContinuousLinearEquiv.toContinuousLinearMap))

theorem jaZCLM_val (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : ZExtrapolatedUncoupled hca) :
    ∃ hz : z.val ∈ (opJA hca).domain, (jaZCLM hca z).val = opJA hca ⟨z.val, hz⟩ := by
  have hs := spectralBound_coupledOp_lt_coupledShift hca
  obtain ⟨hz, hres⟩ := resolventEquiv_opJA hca z hs
  refine ⟨hz, ?_⟩
  apply (ExtrapolationSpace.resolventEquiv hca.coupledSemigroup (coupledShift hca)
    (hca.mem_resolventSet_coupled hs)).injective
  rw [hres]
  simp only [jaZCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ZExtrapolated.val_resolventToGreinerLi_symm,
    add_apply, ContinuousLinearMap.id_apply, GreinerDomain.toDomain_add, Submodule.coe_add,
    ← greinerToBaseCLM_apply, greinerToBaseCLM_dirichletToGreinerCLM, greinerCouplingPCLM_apply]
  rw [greinerToBaseCLM_apply, ZExtrapolated.resolventToGreinerLi_toDomain_val]
  congr 4

/-- **Regularity `(4.14)`**: for every $z \in D(\tilde{A})$,
$\lim_{\lambda \to +\infty} \lambda P R(\lambda, \mathcal{A}) z = P z$ in norm in $Y$. -/
theorem tendsto_P_mul_coupledResolvent (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : tildeA.domain) :
    Tendsto (fun lam : ℝ ↦ if hlam : spectralBound (coupledOp tildeA G P) < (lam : EReal) then
        lam • P ⟨(coupledOp tildeA G P).resolvent lam (z : X),
          (mem_coupledOp_domain_iff tildeA G P).mp
            (LinearPMap.resolvent_mem_domain
              ((hca.coupledOp_isResolventPositive.mem_resolventSet_and_resolvent_nonneg hlam).1)
              (z : X)) |>.1⟩
      else 0) atTop (𝓝 (P z)) := by
  let s₁ := coupledShift hca
  have hs₁_A := spectralBound_kerOp_lt_coupledShift hca
  have hs₁_C := spectralBound_coupledOp_lt_coupledShift hca
  have hr_s₁ := gelfandRadius_pdCLM_coupledShift_lt_one hca
  let v : ℝ → Y := fun lam ↦
    if hlam : spectralBound (kerOp tildeA G) < (lam : EReal)
      then lam • hca.prCLM lam hlam (z : X) else 0
  have hv_tend : Tendsto v atTop (𝓝 (P z)) := hca.tendsto_P_mul_resolvent z
  have hterm_nn : ∀ w : Y, 0 ≤ w →
      Tendsto (fun lam : ℝ ↦ if hlam : s₁ ≤ lam then
          let hlam_A := lt_of_lt_of_le hs₁_A (EReal.coe_le_coe_iff.mpr hlam)
          hca.pdCLM lam hlam_A (invOneSub (hca.pdCLM lam hlam_A) w)
        else 0) atTop (𝓝 0) := fun w hw ↦ by
    let u : Y := invOneSub (hca.pdCLM s₁ hs₁_A) w
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [norm_zero] using (hca.tendsto_pdCLM_zero u).norm)
    filter_upwards [eventually_ge_atTop s₁] with lam hlam
    have hlam_A := lt_of_lt_of_le hs₁_A (EReal.coe_le_coe_iff.mpr hlam)
    rw [dite_eq_left hlam, sub_zero, dite_eq_left hlam_A]
    have hinv_mono := (norm_invOneSub_mono_of_nonneg (fun _ hy ↦ hca.pdCLM_nonneg hlam_A hy)
      (fun _ hy ↦ (hca.pdCLM_antitone hs₁_A hlam hy).2) hr_s₁).1 w hw
    have hr_lam := hca.gelfandRadius_pdCLM_lt_one_of_le ((lambda1_le_coupledShift hca).trans hlam)
    have hinv_nn := invOneSub_nonneg_of_gelfandRadius_lt_one
      (fun _ hy ↦ hca.pdCLM_nonneg hlam_A hy) hr_lam w hw
    exact norm_le_norm_of_nonneg_of_le (hca.pdCLM_nonneg hlam_A hinv_nn) <|
      sub_nonneg.mp (by rw [← map_sub]; exact hca.pdCLM_nonneg hlam_A (sub_nonneg.mpr hinv_mono))
  have hterm_Pz : Tendsto (fun lam : ℝ ↦ if hlam : s₁ ≤ lam then
      let hlam_A := lt_of_lt_of_le hs₁_A (EReal.coe_le_coe_iff.mpr hlam)
      hca.pdCLM lam hlam_A (invOneSub (hca.pdCLM lam hlam_A) (P z))
    else 0) atTop (𝓝 0) := by
    simpa only [sub_zero] using
      ((hterm_nn (P z)⁺ (posPart_nonneg _)).sub (hterm_nn (P z)⁻ (negPart_nonneg _))).congr
        fun lam ↦ by
          by_cases hlam : s₁ ≤ lam
          · rw [dite_eq_left hlam, dite_eq_left hlam, dite_eq_left hlam,
              ← map_sub, ← map_sub, posPart_sub_negPart]
          · simp [hlam]
  have hterm_diff : Tendsto (fun lam : ℝ ↦ if hlam : s₁ ≤ lam then
      let hlam_A := lt_of_lt_of_le hs₁_A (EReal.coe_le_coe_iff.mpr hlam)
      hca.pdCLM lam hlam_A (invOneSub (hca.pdCLM lam hlam_A) (v lam - P z))
    else 0) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let K : ℝ := ‖hca.pdCLM s₁ hs₁_A‖ * ‖invOneSub (hca.pdCLM s₁ hs₁_A)‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using
        tendsto_const_nhds (x := K) |>.mul (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend))
    filter_upwards [eventually_ge_atTop s₁] with lam hlam
    have hlam_A := lt_of_lt_of_le hs₁_A (EReal.coe_le_coe_iff.mpr hlam)
    rw [dite_eq_left hlam, sub_zero]
    have hpd_norm := opNorm_mono_of_nonneg (fun _ hy ↦ hca.pdCLM_nonneg hlam_A hy)
      fun _ hy ↦ (hca.pdCLM_antitone hs₁_A hlam hy).2
    have hinv_norm := (norm_invOneSub_mono_of_nonneg (fun _ hy ↦ hca.pdCLM_nonneg hlam_A hy)
      (fun _ hy ↦ (hca.pdCLM_antitone hs₁_A hlam hy).2) hr_s₁).2
    calc ‖hca.pdCLM lam hlam_A (invOneSub (hca.pdCLM lam hlam_A) (v lam - P z))‖
        ≤ ‖hca.pdCLM lam hlam_A‖ * (‖invOneSub (hca.pdCLM lam hlam_A)‖ * ‖v lam - P z‖) :=
          ((hca.pdCLM lam hlam_A).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((invOneSub _).le_opNorm _) (norm_nonneg _))
      _ ≤ ‖hca.pdCLM s₁ hs₁_A‖ * (‖invOneSub (hca.pdCLM s₁ hs₁_A)‖ * ‖v lam - P z‖) := by gcongr
      _ = K * ‖v lam - P z‖ := by dsimp [K]; ring
  have hsum := hv_tend.add (hterm_diff.add hterm_Pz)
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop s₁] with lam hlam
  have hlam_A := lt_of_lt_of_le hs₁_A (EReal.coe_le_coe_iff.mpr hlam)
  have hlam_C := lt_of_lt_of_le hs₁_C (EReal.coe_le_coe_iff.mpr hlam)
  rw [dite_eq_left hlam, dite_eq_left hlam, dite_eq_left hlam_C, ← map_add, ← map_add,
    sub_add_cancel, show v lam = lam • hca.prCLM lam hlam_A (z : X) by
      dsimp [v]; rw [dite_eq_left hlam_A],
    coupledResolvent_toDomain_eq hca hlam_C (z : X), P.map_add, smul_add, map_smul, map_smul]
  rfl

/-- Approximant $\lambda \mapsto \mathrm{embed}_A(\lambda R(\lambda, \mathcal{A}_{-1}) z)$
defining $J^{\mathcal{A}}$ as $\lambda \to +\infty$. -/
abbrev opJCoupledApprox (hca : BoundaryCouplingAssumptions tildeA G P) :=
  extrapLimitApprox hca.coupledSemigroup hca.uncoupledSemigroup
    (spectralBound (coupledOp tildeA G P)) (fun h ↦ hca.mem_resolventSet_coupled h)

/-- **Inverse identification operator $J^{\mathcal{A}} : D(J^{\mathcal{A}}) \subset
X_{-1, \mathcal{A}} \to X_{-1, A}$ (eq. `(4.11)`)**:
$J^{\mathcal{A}} z := \lim_{\lambda \to +\infty} \mathrm{embed}_A(\lambda
R(\lambda, \mathcal{A}_{-1}) z)$ in $X_{-1, A}$. -/
def opJCoupled (hca : BoundaryCouplingAssumptions tildeA G P) :
    ExtrapolationSpace hca.coupledSemigroup →ₗ.[ℝ] ExtrapolationSpace hca.uncoupledSemigroup :=
  extrapLimitOp hca.coupledSemigroup hca.uncoupledSemigroup
    (spectralBound (coupledOp tildeA G P)) (fun h ↦ hca.mem_resolventSet_coupled h)

theorem opJCoupled_tendsto (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : (opJCoupled hca).domain) :
    Tendsto (opJCoupledApprox hca z.1) atTop (𝓝 (opJCoupled hca z)) :=
  (extrapLimitOp_tendsto z : Tendsto (opJCoupledApprox hca z.1) atTop (𝓝 (opJCoupled hca z)))

theorem opJCoupled_eq_of_tendsto (hca : BoundaryCouplingAssumptions tildeA G P)
    {z : ExtrapolationSpace hca.coupledSemigroup} {w : ExtrapolationSpace hca.uncoupledSemigroup}
    (hw : Tendsto (opJCoupledApprox hca z) atTop (𝓝 w)) :
    ∃ hz : z ∈ (opJCoupled hca).domain, opJCoupled hca ⟨z, hz⟩ = w :=
  (extrapLimitOp_eq_of_tendsto hw : ∃ hz : z ∈ (opJCoupled hca).domain, opJCoupled hca ⟨z, hz⟩ = w)

/-- Identity `(4.12)`:
$J^{\mathcal{A}}(\mathrm{embed}_{\mathcal{A}} x) = \mathrm{embed}_A x$ for every $x \in X$. -/
theorem opJCoupled_embed (hca : BoundaryCouplingAssumptions tildeA G P) (x : X) :
    ∃ hx : ExtrapolationSpace.embed hca.coupledSemigroup x ∈ (opJCoupled hca).domain,
      opJCoupled hca ⟨ExtrapolationSpace.embed hca.coupledSemigroup x, hx⟩ =
        ExtrapolationSpace.embed hca.uncoupledSemigroup x :=
  extrapLimitOp_embed (by
    filter_upwards [eventually_ge_atTop (coupledShift hca)] with lam hlam
    exact lt_of_lt_of_le (spectralBound_coupledOp_lt_coupledShift hca)
      (EReal.coe_le_coe_iff.mpr hlam)) x

private lemma resolvent_kerOp_eq_coupled_sub (hca : BoundaryCouplingAssumptions tildeA G P) {s : ℝ}
    (hs : spectralBound (coupledOp tildeA G P) < (s : EReal)) (x : X) :
    (kerOp tildeA G).resolvent s x =
      (coupledOp tildeA G P).resolvent s x -
        hca.dirichletCLM s ((hca.spectralBound_coupledOp_lt_iff s).mp hs).1
          (P ⟨(coupledOp tildeA G P).resolvent s x,
            (mem_coupledOp_domain_iff tildeA G P).mp
              (LinearPMap.resolvent_mem_domain
                ((hca.coupledOp_isResolventPositive.mem_resolventSet_and_resolvent_nonneg hs).1)
                x) |>.1⟩) := by
  obtain ⟨hs_A, hr_s⟩ := (hca.spectralBound_coupledOp_lt_iff s).mp hs
  have hP_coupled : P ⟨(coupledOp tildeA G P).resolvent s x,
      (mem_coupledOp_domain_iff tildeA G P).mp
        (LinearPMap.resolvent_mem_domain
          ((hca.coupledOp_isResolventPositive.mem_resolventSet_and_resolvent_nonneg hs).1)
          x) |>.1⟩ =
      invOneSub (hca.pdCLM s hs_A) (hca.prCLM s hs_A x) := by
    rw [coupledResolvent_toDomain_eq hca hs x, P.map_add]
    exact (invOneSub_pdCLM_identities hca hs_A hr_s (hca.prCLM s hs_A x)).2.2.1
  rw [hP_coupled, hca.resolvent_coupledOp hs_A hr_s, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, add_sub_cancel_right]

/-- **Lemma 4.3 — explicit resolvent formula**:
every $z \in Z_{-1, \mathcal{A}}$ lies in $D(J^{\mathcal{A}})$, and for every
$s > s(\mathcal{A})$,
$R(s, A_{-1})(J^{\mathcal{A}} z) = R(s, \mathcal{A}_{-1}) z - D_s P R(s, \mathcal{A}_{-1}) z$. -/
theorem resolventEquiv_opJCoupled (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : ZExtrapolatedCoupled hca) {s : ℝ}
    (hs : spectralBound (coupledOp tildeA G P) < (s : EReal)) :
    ∃ hz : z.val ∈ (opJCoupled hca).domain,
      ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup s
          (hca.mem_resolventSet_uncoupled ((hca.spectralBound_coupledOp_lt_iff s).mp hs).1)
          (opJCoupled hca ⟨z.val, hz⟩) =
        ExtrapolationSpace.resolventEquiv hca.coupledSemigroup s
          (hca.mem_resolventSet_coupled hs) z.val -
        hca.dirichletCLM s ((hca.spectralBound_coupledOp_lt_iff s).mp hs).1
          (P ⟨ExtrapolationSpace.resolventEquiv hca.coupledSemigroup s
                (hca.mem_resolventSet_coupled hs) z.val,
              (mem_ZExtrapolatedCoupled_iff hca hs z.val).mp z.mem_domain⟩) := by
  obtain ⟨hs_A, _⟩ := (hca.spectralBound_coupledOp_lt_iff s).mp hs
  have hs_U := hca.mem_resolventSet_uncoupled hs_A
  have hs_C := hca.mem_resolventSet_coupled hs
  let x : tildeA.domain :=
    ⟨ExtrapolationSpace.resolventEquiv hca.coupledSemigroup s hs_C z.val,
      (mem_ZExtrapolatedCoupled_iff hca hs z.val).mp z.mem_domain⟩
  let rhs : X := (x : X) - hca.dirichletCLM s hs_A (P x)
  let e_s := ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup s hs_U
  have htend_X : Tendsto (fun lam : ℝ ↦ e_s (opJCoupledApprox hca z.val lam)) atTop (𝓝 rhs) := by
    refine ((tendsto_smul_resolvent_atTop_base hca.coupledSemigroup (x : X)).sub
      (((hca.dirichletCLM s hs_A).continuous.tendsto (P x)).comp
        (tendsto_P_mul_coupledResolvent hca x))).congr' ?_
    filter_upwards [eventually_ge_atTop (coupledShift hca)] with lam hlam
    have hlam_C := lt_of_lt_of_le (spectralBound_coupledOp_lt_coupledShift hca)
      (EReal.coe_le_coe_iff.mpr hlam)
    have hlam_C' := hca.mem_resolventSet_coupled hlam_C
    classical dsimp [opJCoupledApprox, Function.comp_def]
    rw [extrapLimitApprox_of_lt _ _ _ _ _ hlam_C, dite_eq_left hlam_C,
      ExtrapolationSpace.resolventEquiv_embed,
      hca.uncoupledSemigroup_generator, resolvent_kerOp_eq_coupled_sub hca hs,
      hca.coupledSemigroup_generator]
    have hcomm : (coupledOp tildeA G P).resolvent s
          (ExtrapolationSpace.resolventEquiv hca.coupledSemigroup lam hlam_C' z.val) =
        (coupledOp tildeA G P).resolvent lam (x : X) := by
      have hc := resolvent_comm_resolventEquiv hca.coupledSemigroup hs_C hlam_C' z.val
      rwa [hca.coupledSemigroup_generator] at hc
    have hsub_dom : (⟨(coupledOp tildeA G P).resolvent s
          (lam • ExtrapolationSpace.resolventEquiv hca.coupledSemigroup lam hlam_C' z.val),
        (mem_coupledOp_domain_iff tildeA G P).mp
          (LinearPMap.resolvent_mem_domain
            ((hca.coupledOp_isResolventPositive.mem_resolventSet_and_resolvent_nonneg hs).1)
            _) |>.1⟩ : tildeA.domain) =
        lam • ⟨(coupledOp tildeA G P).resolvent lam (x : X),
          (mem_coupledOp_domain_iff tildeA G P).mp
            (LinearPMap.resolvent_mem_domain
              ((hca.coupledOp_isResolventPositive.mem_resolventSet_and_resolvent_nonneg hlam_C).1)
              (x : X)) |>.1⟩ :=
      Subtype.ext (by
        change (coupledOp tildeA G P).resolvent s
          (lam • ExtrapolationSpace.resolventEquiv hca.coupledSemigroup lam hlam_C' z.val) = _
        rw [map_smul, hcomm]; rfl)
    rw [hsub_dom]; simp only [map_smul]; rw [hcomm]
  obtain ⟨hz, hval⟩ := opJCoupled_eq_of_tendsto hca <|
    ((e_s.symm.continuous.tendsto rhs).comp htend_X).congr fun _ ↦ e_s.symm_apply_apply _
  exact ⟨hz, by rw [hval]; exact e_s.apply_symm_apply rhs⟩

/-- **Lemma 4.3 (eq. `(4.13)`)**:
bounded linear operator $J^{\mathcal{A}} \in \mathcal{L}(Z_{-1, \mathcal{A}}, Z_{-1, A})$
induced by `opJCoupled`. -/
def jCoupledZCLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    ZExtrapolatedCoupled hca →L[ℝ] ZExtrapolatedUncoupled hca :=
  let s := coupledShift hca
  let hs_A := spectralBound_kerOp_lt_coupledShift hca
  let corrZ : GreinerDomain hca →L[ℝ] GreinerDomain hca :=
    ContinuousLinearMap.id ℝ (GreinerDomain hca) -
      (dirichletToGreinerCLM hca s hs_A).comp (greinerCouplingPCLM hca)
  ((ZExtrapolated.resolventToGreinerLi hca hca.uncoupledSemigroup s
    (hca.mem_resolventSet_uncoupled hs_A)).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap).comp
      (corrZ.comp ((ZExtrapolated.resolventToGreinerLi hca hca.coupledSemigroup s
        (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca)))
        |>.toContinuousLinearEquiv.toContinuousLinearMap))

theorem jCoupledZCLM_val (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : ZExtrapolatedCoupled hca) :
    ∃ hz : z.val ∈ (opJCoupled hca).domain,
      (jCoupledZCLM hca z).val = opJCoupled hca ⟨z.val, hz⟩ := by
  have hs := spectralBound_coupledOp_lt_coupledShift hca
  obtain ⟨hz, hres⟩ := resolventEquiv_opJCoupled hca z hs
  refine ⟨hz, ?_⟩
  apply (ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup (coupledShift hca)
    (hca.mem_resolventSet_uncoupled (spectralBound_kerOp_lt_coupledShift hca))).injective
  rw [hres]
  simp only [jCoupledZCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ZExtrapolated.val_resolventToGreinerLi_symm,
    sub_apply, ContinuousLinearMap.id_apply, GreinerDomain.toDomain_sub, Submodule.coe_sub,
    ← greinerToBaseCLM_apply, greinerToBaseCLM_dirichletToGreinerCLM, greinerCouplingPCLM_apply]
  rw [greinerToBaseCLM_apply, ZExtrapolated.resolventToGreinerLi_toDomain_val]
  congr 2

/-! ### 2. Isomorphism on $Z_{-1}$ and $W_{-1}$, Counterexample, and Repaired Lemma 4.5 -/

/-- Left-inverse identity $J^{\mathcal{A}} J^A = I$ on $Z_{-1, A}$. -/
theorem jCoupledZCLM_comp_jaZCLM (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : ZExtrapolatedUncoupled hca) : jCoupledZCLM hca (jaZCLM hca z) = z := by
  have hs_A := spectralBound_kerOp_lt_coupledShift hca
  have hs_U := hca.mem_resolventSet_uncoupled hs_A
  apply (ZExtrapolated.resolventToGreinerLi hca hca.uncoupledSemigroup
    (coupledShift hca) hs_U).injective
  let w : GreinerDomain hca :=
    ZExtrapolated.resolventToGreinerLi hca hca.uncoupledSemigroup (coupledShift hca) hs_U z
  let u : GreinerDomain hca :=
    w + dirichletToGreinerCLM hca (coupledShift hca) hs_A
      (invOneSub (hca.pdCLM (coupledShift hca) hs_A) (greinerCouplingPCLM hca w))
  have hPu : greinerCouplingPCLM hca u =
      invOneSub (hca.pdCLM (coupledShift hca) hs_A) (greinerCouplingPCLM hca w) := by
    dsimp [u]
    rw [map_add, greinerCouplingPCLM_apply, greinerCouplingPCLM_apply,
      dirichletToGreinerCLM_toDomain]
    exact (invOneSub_pdCLM_identities hca hs_A
      (gelfandRadius_pdCLM_coupledShift_lt_one hca) (P w.toDomain)).2.2.1
  have hstep : ZExtrapolated.resolventToGreinerLi hca hca.uncoupledSemigroup (coupledShift hca) hs_U
        (jCoupledZCLM hca (jaZCLM hca z)) =
      u - dirichletToGreinerCLM hca (coupledShift hca) hs_A (greinerCouplingPCLM hca u) := by
    simp only [jCoupledZCLM, jaZCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
      sub_apply, add_apply, ContinuousLinearMap.id_apply, u, w]
  rw [hstep, hPu]; exact add_sub_cancel_right w _

/-- Right-inverse identity $J^A J^{\mathcal{A}} = I$ on $Z_{-1, \mathcal{A}}$. -/
theorem jaZCLM_comp_jCoupledZCLM (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : ZExtrapolatedCoupled hca) : jaZCLM hca (jCoupledZCLM hca z) = z := by
  have hs_A := spectralBound_kerOp_lt_coupledShift hca
  have hs_C := hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca)
  apply (ZExtrapolated.resolventToGreinerLi hca hca.coupledSemigroup
    (coupledShift hca) hs_C).injective
  let w : GreinerDomain hca :=
    ZExtrapolated.resolventToGreinerLi hca hca.coupledSemigroup (coupledShift hca) hs_C z
  let u : GreinerDomain hca :=
    w - dirichletToGreinerCLM hca (coupledShift hca) hs_A (greinerCouplingPCLM hca w)
  have hPu : greinerCouplingPCLM hca u =
      greinerCouplingPCLM hca w - hca.pdCLM (coupledShift hca) hs_A (greinerCouplingPCLM hca w) :=
    by
      dsimp [u]
      rw [map_sub, greinerCouplingPCLM_apply, greinerCouplingPCLM_apply,
        dirichletToGreinerCLM_toDomain, hca.pdCLM_apply]
  have hstep : ZExtrapolated.resolventToGreinerLi hca hca.coupledSemigroup (coupledShift hca) hs_C
        (jaZCLM hca (jCoupledZCLM hca z)) =
      u + dirichletToGreinerCLM hca (coupledShift hca) hs_A
        (invOneSub (hca.pdCLM (coupledShift hca) hs_A) (greinerCouplingPCLM hca u)) := by
    simp only [jCoupledZCLM, jaZCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
      sub_apply, add_apply, ContinuousLinearMap.id_apply, u, w]
  rw [hstep, hPu,
    (invOneSub_pdCLM_identities hca hs_A
      (gelfandRadius_pdCLM_coupledShift_lt_one hca) (greinerCouplingPCLM hca w)).2.1]
  exact sub_add_cancel w _

/-- Global continuous linear isomorphism $J^A : Z_{-1, A} \simeqL[\mathbb{R}] Z_{-1, \mathcal{A}}$
with inverse $J^{\mathcal{A}}$. -/
def jaZEquiv (hca : BoundaryCouplingAssumptions tildeA G P) :
    ZExtrapolatedUncoupled hca ≃L[ℝ] ZExtrapolatedCoupled hca where
  toFun := jaZCLM hca
  invFun := jCoupledZCLM hca
  map_add' := (jaZCLM hca).map_add
  map_smul' := (jaZCLM hca).map_smul
  left_inv := jCoupledZCLM_comp_jaZCLM hca
  right_inv := jaZCLM_comp_jCoupledZCLM hca
  continuous_toFun := (jaZCLM hca).continuous
  continuous_invFun := (jCoupledZCLM hca).continuous

@[simp]
theorem jaZEquiv_apply (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : ZExtrapolatedUncoupled hca) : jaZEquiv hca z = jaZCLM hca z := by rfl

@[simp]
theorem jaZEquiv_symm_apply (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : ZExtrapolatedCoupled hca) : (jaZEquiv hca).symm z = jCoupledZCLM hca z := by rfl

@[simp]
theorem jaZCLM_embed (hca : BoundaryCouplingAssumptions tildeA G P) (x : X) :
    jaZCLM hca (embedToZExtrapolatedUncoupledCLM hca x) =
      embedToZExtrapolatedCoupledCLM hca x := by
  apply ZExtrapolated.ext
  obtain ⟨hz, hval⟩ := jaZCLM_val hca (embedToZExtrapolatedUncoupledCLM hca x)
  obtain ⟨hx, hem⟩ := opJA_embed hca x
  rw [hval, embedToZExtrapolatedCoupledCLM_val]
  have hsub : (⟨(embedToZExtrapolatedUncoupledCLM hca x).val, hz⟩ : (opJA hca).domain) =
      ⟨ExtrapolationSpace.embed hca.uncoupledSemigroup x, hx⟩ :=
    Subtype.ext (embedToZExtrapolatedUncoupledCLM_val hca x)
  rw [hsub, hem]

theorem jaZEquiv_embed (hca : BoundaryCouplingAssumptions tildeA G P) (x : X) :
    jaZEquiv hca (embedToZExtrapolatedUncoupledCLM hca x) =
      embedToZExtrapolatedCoupledCLM hca x :=
  jaZCLM_embed hca x

/-- The subspace $W_1 := \overline{D(A)}^Z \le Z$. -/
def W1Closure (hca : BoundaryCouplingAssumptions tildeA G P) : Submodule ℝ (GreinerDomain hca) :=
  (LinearMap.ker (greinerTraceGCLM hca).toLinearMap).topologicalClosure

/-- The subspace $W_{-1, A} := \overline{X}^{Z_{-1, A}} \le Z_{-1, A}$. -/
def WExtrapolatedUncoupled (hca : BoundaryCouplingAssumptions tildeA G P) :
    Submodule ℝ (ZExtrapolatedUncoupled hca) :=
  (LinearMap.range (embedToZExtrapolatedUncoupledCLM hca).toLinearMap).topologicalClosure

/-- The subspace $W_{-1, \mathcal{A}} := \overline{X}^{Z_{-1, \mathcal{A}}} \le
Z_{-1, \mathcal{A}}$. -/
def WExtrapolatedCoupled (hca : BoundaryCouplingAssumptions tildeA G P) :
    Submodule ℝ (ZExtrapolatedCoupled hca) :=
  (LinearMap.range (embedToZExtrapolatedCoupledCLM hca).toLinearMap).topologicalClosure

/-- `jaZEquiv hca` maps $W_{-1, A}$ into $W_{-1, \mathcal{A}}$. -/
theorem jaZEquiv_mapsTo_W (hca : BoundaryCouplingAssumptions tildeA G P) :
    ∀ z ∈ WExtrapolatedUncoupled hca, jaZEquiv hca z ∈ WExtrapolatedCoupled hca := fun z hz ↦ by
  refine closure_minimal (by
    rintro _ ⟨x, rfl⟩
    change jaZEquiv hca (embedToZExtrapolatedUncoupledCLM hca x) ∈ WExtrapolatedCoupled hca
    rw [jaZEquiv_embed]; exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
    ((Submodule.isClosed_topologicalClosure _).preimage (jaZEquiv hca).continuous) hz

/-- `(jaZEquiv hca).symm` maps $W_{-1, \mathcal{A}}$ into $W_{-1, A}$. -/
theorem jaZEquiv_symm_mapsTo_W (hca : BoundaryCouplingAssumptions tildeA G P) :
    ∀ z ∈ WExtrapolatedCoupled hca, (jaZEquiv hca).symm z ∈ WExtrapolatedUncoupled hca :=
  fun z hz ↦ by
    refine closure_minimal (by
      rintro _ ⟨x, rfl⟩
      change (jaZEquiv hca).symm (embedToZExtrapolatedCoupledCLM hca x) ∈
        WExtrapolatedUncoupled hca
      rw [← jaZEquiv_embed, (jaZEquiv hca).symm_apply_apply]
      exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
      ((Submodule.isClosed_topologicalClosure _).preimage (jaZEquiv hca).symm.continuous) hz

/-- **Lemma 4.4**: $J^A$ restricts to a continuous linear isomorphism
$W_{-1, A} \simeqL[\mathbb{R}] W_{-1, \mathcal{A}}$ with inverse $J^{\mathcal{A}}$. -/
def jaWEquiv (hca : BoundaryCouplingAssumptions tildeA G P) :
    WExtrapolatedUncoupled hca ≃L[ℝ] WExtrapolatedCoupled hca where
  toFun z := ⟨jaZEquiv hca z.1, jaZEquiv_mapsTo_W hca z.1 z.2⟩
  invFun z := ⟨(jaZEquiv hca).symm z.1, jaZEquiv_symm_mapsTo_W hca z.1 z.2⟩
  map_add' z₁ z₂ := Subtype.ext ((jaZEquiv hca).map_add z₁.1 z₂.1)
  map_smul' c z := Subtype.ext ((jaZEquiv hca).map_smul c z.1)
  left_inv z := Subtype.ext ((jaZEquiv hca).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((jaZEquiv hca).apply_symm_apply z.1)
  continuous_toFun := ((jaZEquiv hca).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((jaZEquiv hca).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Because $G : Z \toL[\mathbb{R}] Y$ is continuous, $D(A) = \ker G$ is already closed in $Z$,
so $W_1 = \ker G$. -/
theorem W1Closure_eq_ker (hca : BoundaryCouplingAssumptions tildeA G P) :
    W1Closure hca = LinearMap.ker (greinerTraceGCLM hca).toLinearMap :=
  SetLike.coe_injective (isClosed_singleton.preimage (greinerTraceGCLM hca).continuous).closure_eq

/-- Exact characterization of $W_{-1, A}$: every element of $W_{-1, A}$ already lies in
`Set.range (ExtrapolationSpace.embed hca.uncoupledSemigroup)`. -/
theorem WExtrapolatedUncoupled_subset_range_embed (hca : BoundaryCouplingAssumptions tildeA G P) :
    ∀ z ∈ WExtrapolatedUncoupled hca,
      z.val ∈ Set.range (ExtrapolationSpace.embed hca.uncoupledSemigroup) := by
  have hs_A := spectralBound_kerOp_lt_coupledShift hca
  have hs_U := hca.mem_resolventSet_uncoupled hs_A
  let li := ZExtrapolated.resolventToGreinerLi hca hca.uncoupledSemigroup (coupledShift hca) hs_U
  let G_ext : ZExtrapolatedUncoupled hca →L[ℝ] Y :=
    (greinerTraceGCLM hca).comp li.toContinuousLinearEquiv.toContinuousLinearMap
  have hker_sub : (LinearMap.range (embedToZExtrapolatedUncoupledCLM hca).toLinearMap :
        Set (ZExtrapolatedUncoupled hca)) ⊆ G_ext ⁻¹' {0} := by
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    dsimp only [G_ext]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, greinerTraceGCLM_apply,
      ContinuousLinearMap.coe_coe]
    have hmem := (mem_kerOp_domain_iff tildeA G).mp
      (LinearPMap.resolvent_mem_domain (hca.mem_resolventSet_kerOp hs_A) x)
    have hdom_eq : (li (embedToZExtrapolatedUncoupledCLM hca x)).toDomain =
        ⟨(kerOp tildeA G).resolvent (coupledShift hca) x, hmem.1⟩ := by
      apply Subtype.ext
      rw [ZExtrapolated.resolventToGreinerLi_toDomain_val, embedToZExtrapolatedUncoupledCLM_val,
        ExtrapolationSpace.resolventEquiv_embed, hca.uncoupledSemigroup_generator]
    rw [hdom_eq]; exact hmem.2
  intro z hz
  have hGz : G (li z).toDomain = 0 := by
    have hGext : G_ext z = 0 :=
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp
        (closure_minimal hker_sub (isClosed_singleton.preimage G_ext.continuous) hz))
    dsimp only [G_ext] at hGext
    rwa [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, greinerTraceGCLM_apply] at hGext
  have hdomA : ((li z).toDomain : X) ∈ (kerOp tildeA G).domain :=
    (mem_kerOp_domain_iff tildeA G).mpr ⟨_, hGz⟩
  let w : hca.uncoupledSemigroup.generator.domain :=
    ⟨((li z).toDomain : X), hca.uncoupledSemigroup_generator.symm ▸ hdomA⟩
  refine ⟨coupledShift hca • (w : X) - hca.uncoupledSemigroup.generator w, ?_⟩
  apply (ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup (coupledShift hca) hs_U).injective
  rw [ExtrapolationSpace.resolventEquiv_embed, LinearPMap.resolvent_smul_sub_apply hs_U w]
  exact ZExtrapolated.resolventToGreinerLi_toDomain_val z

/-- **Counterexample to literal `(4.16)`**: whenever $Y$ is nontrivial,
there exists $y \in Y$ such that $B y \notin W_{-1, A}$ (viewed inside $X_{-1, A}$). -/
theorem not_range_boundaryControlOp_subset_WExtrapolatedUncoupled [Nontrivial Y]
    (hca : BoundaryCouplingAssumptions tildeA G P) :
    ∃ y : Y, ¬ ∃ z : WExtrapolatedUncoupled hca, z.1.val = hca.boundaryControlOp y := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  refine ⟨y, fun ⟨z, hz⟩ ↦ hy ?_⟩
  have hmem := WExtrapolatedUncoupled_subset_range_embed hca z.1 z.2
  rw [hz] at hmem
  exact eq_zero_of_boundaryControlOp_mem_range_embed tildeA G hca.uncoupledSemigroup_generator
    hca.surjective_G (hca.mem_resolventSet_uncoupled hca.spectralBound_lt_lambda0)
    hca.cont_dirichlet_lambda0 hmem

/-- **Repaired Lemma 4.5 (part 1)**: the boundary control operator
$B$ factors continuously through $Z_{-1, A}$, i.e., $B \in \mathcal{L}(Y, Z_{-1, A})$. -/
def boundaryControlToZCLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    Y →L[ℝ] ZExtrapolatedUncoupled hca :=
  (ZExtrapolated.resolventToGreinerLi hca hca.uncoupledSemigroup (coupledShift hca)
    (hca.mem_resolventSet_uncoupled (spectralBound_kerOp_lt_coupledShift hca))).symm
    |>.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (dirichletToGreinerCLM hca (coupledShift hca) (spectralBound_kerOp_lt_coupledShift hca))

@[simp, grind =]
theorem boundaryControlToZCLM_val (hca : BoundaryCouplingAssumptions tildeA G P) (y : Y) :
    (boundaryControlToZCLM hca y).val = hca.boundaryControlOp y := by
  have hs_A := spectralBound_kerOp_lt_coupledShift hca
  have hs_U := hca.mem_resolventSet_uncoupled hs_A
  apply (ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup (coupledShift hca) hs_U).injective
  have hres := congrArg (fun L : Y →L[ℝ] X ↦ L y)
    (hca.resolventEquiv_comp_boundaryControlOp (coupledShift hca) hs_A)
  rw [boundaryControlToZCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ZExtrapolated.val_resolventToGreinerLi_symm,
    ← greinerToBaseCLM_apply, greinerToBaseCLM_dirichletToGreinerCLM]
  exact hres.symm

/-- **Repaired Lemma 4.5 (part 2)**: coupled boundary control operator
$B_{\mathcal{A}} := J^A B \in \mathcal{L}(Y, X_{-1, \mathcal{A}})$, factoring continuously
through $Z_{-1, \mathcal{A}}$. -/
def BoundaryCouplingAssumptions.coupledBoundaryControlOp
    (hca : BoundaryCouplingAssumptions tildeA G P) :
    Y →L[ℝ] ExtrapolationSpace hca.coupledSemigroup :=
  (zExtrapolatedCoupledToBaseCLM hca).comp
    ((jaZEquiv hca).toContinuousLinearMap.comp (boundaryControlToZCLM hca))

theorem coupledBoundaryControlOp_eq_opJA (hca : BoundaryCouplingAssumptions tildeA G P) (y : Y) :
    ∃ hy : hca.boundaryControlOp y ∈ (opJA hca).domain,
      hca.coupledBoundaryControlOp y = opJA hca ⟨hca.boundaryControlOp y, hy⟩ := by
  obtain ⟨hz, hval⟩ := jaZCLM_val hca (boundaryControlToZCLM hca y)
  have hby := boundaryControlToZCLM_val hca y
  refine ⟨hby ▸ hz, ?_⟩
  simp only [BoundaryCouplingAssumptions.coupledBoundaryControlOp, ContinuousLinearMap.comp_apply,
    zExtrapolatedCoupledToBaseCLM_apply, ContinuousLinearEquiv.coe_coe, jaZEquiv_apply]
  rw [hval]; congr 1; exact Subtype.ext hby

/-- Surjectivity of the coupled boundary trace $G - P : D(\tilde{A}) \to Y$. -/
theorem coupledTrace_surjective (hca : BoundaryCouplingAssumptions tildeA G P) :
    Function.Surjective (G - P) := fun y ↦ by
  have hs_A := spectralBound_kerOp_lt_coupledShift hca
  refine ⟨dirichletLinearMapOfResolvent tildeA G hca.surjective_G (coupledShift hca)
    (hca.mem_resolventSet_kerOp hs_A) (invOneSub (hca.pdCLM (coupledShift hca) hs_A) y), ?_⟩
  change G _ - P _ = y; rw [gamma_dirichletLinearMapOfResolvent]
  exact (invOneSub_pdCLM_identities hca hs_A (gelfandRadius_pdCLM_coupledShift_lt_one hca) y).1

/-- Explicit coupled Dirichlet operator $D_\mu^{\mathcal{A}} = D_\mu (I - P D_\mu)^{-1}$ for
every $\mu > s(\mathcal{A})$. -/
theorem coupledDirichletLinearMap_eq (hca : BoundaryCouplingAssumptions tildeA G P) {μ : ℝ}
    (hμ : spectralBound (coupledOp tildeA G P) < (μ : EReal)) (y : Y) :
    dirichletLinearMap tildeA (G - P) (coupledSemigroup_generator_eq_kerOp hca)
        (coupledTrace_surjective hca) μ (hca.mem_resolventSet_coupled hμ) y =
      dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ
        (hca.mem_resolventSet_kerOp ((hca.spectralBound_coupledOp_lt_iff μ).mp hμ).1)
        (invOneSub (hca.pdCLM μ ((hca.spectralBound_coupledOp_lt_iff μ).mp hμ).1) y) := by
  obtain ⟨hμ_A, hr⟩ := (hca.spectralBound_coupledOp_lt_iff μ).mp hμ
  refine (eq_dirichletLinearMap_of_tildeA_eq_of_gamma_eq tildeA (G - P)
    (coupledSemigroup_generator_eq_kerOp hca) (coupledTrace_surjective hca)
    (hca.mem_resolventSet_coupled hμ) ?_ ?_).symm
  · exact tildeA_dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ
      (hca.mem_resolventSet_kerOp hμ_A) _
  · change G _ - P _ = y; rw [gamma_dirichletLinearMapOfResolvent]
    exact (invOneSub_pdCLM_identities hca hμ_A hr y).1

/-- Continuity of the coupled Dirichlet map at $s = \max(\lambda_0, \lambda_1) + 1$. -/
theorem cont_coupledDirichlet_shift (hca : BoundaryCouplingAssumptions tildeA G P) :
    Continuous (fun y : Y ↦ (dirichletLinearMap tildeA (G - P)
      (coupledSemigroup_generator_eq_kerOp hca) (coupledTrace_surjective hca) (coupledShift hca)
      (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca)) y : X)) := by
  have heq : (fun y : Y ↦ (dirichletLinearMap tildeA (G - P)
        (coupledSemigroup_generator_eq_kerOp hca) (coupledTrace_surjective hca) (coupledShift hca)
        (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca)) y : X)) =
      (hca.dirichletCLM (coupledShift hca) (spectralBound_kerOp_lt_coupledShift hca)).comp
        (invOneSub (hca.pdCLM (coupledShift hca) (spectralBound_kerOp_lt_coupledShift hca))) := by
    ext y
    rw [coupledDirichletLinearMap_eq hca (spectralBound_coupledOp_lt_coupledShift hca) y]; rfl
  rw [heq]; exact ContinuousLinearMap.continuous _

/-- **Identification with the canonical Greiner boundary control operator**:
`hca.coupledBoundaryControlOp` equals `boundaryControlOp` for $(\tilde{A}, G - P)$. -/
theorem coupledBoundaryControlOp_eq_greiner (hca : BoundaryCouplingAssumptions tildeA G P) :
    hca.coupledBoundaryControlOp =
      boundaryControlOp tildeA (G - P) (coupledSemigroup_generator_eq_kerOp hca)
        (coupledTrace_surjective hca)
        (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca))
        (cont_coupledDirichlet_shift hca) := by
  have hs_A := spectralBound_kerOp_lt_coupledShift hca
  have hs_C := spectralBound_coupledOp_lt_coupledShift hca
  have hs_resC := hca.mem_resolventSet_coupled hs_C
  ext y
  apply (ExtrapolationSpace.resolventEquiv hca.coupledSemigroup
    (coupledShift hca) hs_resC).injective
  have hrhs := congrArg (fun L : Y →L[ℝ] X ↦ L y)
    (resolventEquiv_comp_boundaryControlOp tildeA (G - P) (coupledSemigroup_generator_eq_kerOp hca)
      (coupledTrace_surjective hca) hs_resC (cont_coupledDirichlet_shift hca)
      (coupledShift hca) hs_resC)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hrhs
  rw [hrhs, dirichletCLM_apply, coupledDirichletLinearMap_eq hca hs_C y]
  simp only [BoundaryCouplingAssumptions.coupledBoundaryControlOp, ContinuousLinearMap.comp_apply,
    zExtrapolatedCoupledToBaseCLM_apply, ContinuousLinearEquiv.coe_coe, jaZEquiv_apply, jaZCLM,
    boundaryControlToZCLM, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, ZExtrapolated.val_resolventToGreinerLi_symm,
    add_apply, ContinuousLinearMap.id_apply, GreinerDomain.toDomain_add, Submodule.coe_add,
    greinerCouplingPCLM_apply, dirichletToGreinerCLM_toDomain]
  change hca.dirichletCLM (coupledShift hca) hs_A y +
      hca.dirichletCLM (coupledShift hca) hs_A
        (invOneSub (hca.pdCLM (coupledShift hca) hs_A) (hca.pdCLM (coupledShift hca) hs_A y)) =
    hca.dirichletCLM (coupledShift hca) hs_A (invOneSub (hca.pdCLM (coupledShift hca) hs_A) y)
  rw [← map_add,
    (invOneSub_pdCLM_identities hca hs_A (gelfandRadius_pdCLM_coupledShift_lt_one hca) y).2.2.2]

/-- Resolvent formula for `coupledBoundaryControlOp` at every $\mu > s(\mathcal{A})$:
$R(\mu, \mathcal{A}_{-1}) B_{\mathcal{A}} = D_\mu (I - P D_\mu)^{-1}$. -/
theorem resolventEquiv_comp_coupledBoundaryControlOp
    (hca : BoundaryCouplingAssumptions tildeA G P) (μ : ℝ)
    (hμ : spectralBound (coupledOp tildeA G P) < (μ : EReal)) :
    (ExtrapolationSpace.resolventEquiv hca.coupledSemigroup μ
        (hca.mem_resolventSet_coupled hμ)).toContinuousLinearMap.comp
      hca.coupledBoundaryControlOp =
      (hca.dirichletCLM μ ((hca.spectralBound_coupledOp_lt_iff μ).mp hμ).1).comp
        (invOneSub (hca.pdCLM μ ((hca.spectralBound_coupledOp_lt_iff μ).mp hμ).1)) := by
  rw [coupledBoundaryControlOp_eq_greiner hca,
    resolventEquiv_comp_boundaryControlOp tildeA (G - P) (coupledSemigroup_generator_eq_kerOp hca)
      (coupledTrace_surjective hca)
      (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca))
      (cont_coupledDirichlet_shift hca) μ (hca.mem_resolventSet_coupled hμ)]
  ext y; rw [dirichletCLM_apply, coupledDirichletLinearMap_eq hca hμ y]; rfl

/-- Coupled Greiner representation formula for every $z \in D(\tilde{A})$:
$\mathrm{embed}_{\mathcal{A}}(\tilde{A} z) = \mathcal{A}_{-1} z + B_{\mathcal{A}}(G z - P z)$. -/
theorem embed_tildeA_eq_add_coupledBoundaryControlOp
    (hca : BoundaryCouplingAssumptions tildeA G P) (z : tildeA.domain) :
    ExtrapolationSpace.embed hca.coupledSemigroup (tildeA z) =
      extrapolatedGeneratorCLM hca.coupledSemigroup (z : X) +
        hca.coupledBoundaryControlOp (G z - P z) := by
  rw [coupledBoundaryControlOp_eq_greiner hca]
  exact embed_tildeA_eq_add_boundaryControlOp tildeA (G - P)
    (coupledSemigroup_generator_eq_kerOp hca) (coupledTrace_surjective hca)
    (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca))
    (cont_coupledDirichlet_shift hca) z

end CoupledBoundaryControl

end Papers.arxiv_2604_11031

end
